module

public import NatDed.nkLiteNorm

/-!
# Normalization for NK with only imp and bot.
-/

@[expose] public section

set_option linter.style.setOption false
set_option linter.flexible false
set_option linter.style.whitespace false
set_option linter.unusedVariables false
set_option linter.style.lambdaSyntax false
set_option linter.style.longLine false
set_option linter.style.multiGoal false
set_option linter.style.setOption false
set_option maxHeartbeats 0

namespace nkLiteNormAlg

open Rank
open nk
open nk.propform
open nk.nkprf
open nk.proofrule
open nkNorm
open nkNorm.isCut
open nkNorm.isNormal
open nkNorm.graft
open nkNorm.contract
open nkNorm.oneStep

def graftFn {φ ψ} (ρ : nkprf φ) (π: nkprf ψ) : nkprf ψ :=
  match h: π with
  | .ax α => if g: α = φ then (by subst_vars; exact ρ) else ax α
  | .raa α μ => raa α (graftFn ρ μ)
  | .abs α β μ => abs α β (graftFn ρ μ)
  | .app α β μ ν => app α β (graftFn ρ μ) (graftFn ρ ν)

def elimBotFn {σ : propform} : nkprf σ → nkprf σ
  | ax α =>
      if f : α = impl bot bot
      then (by rw [f]; exact abs bot bot (ax bot))
      else ax α
  | raa α μ => raa α (elimBotFn μ)
  | .abs α β μ => abs α β (elimBotFn μ)
  | app α β μ ν =>
      if f1 : α = bot
      then
        if f2 : β = bot
        then
          if f3 : lrof μ = prax
          then
            if g : lrof ν = prraa
            then by {
              cases h : ν <;>
              simp [h, lrof] at g
              rename_i ν'; rw [f2]
              exact elimBotFn ν'
            }
            else by {
              rw [f2, ←f1]
              exact elimBotFn ν
            }
          else app α β (elimBotFn μ) (elimBotFn ν)
        else app α β (elimBotFn μ) (elimBotFn ν)
      else app α β (elimBotFn μ) (elimBotFn ν)
  termination_by prf => prfsize prf
  decreasing_by
    all_goals (subst_vars; simp [prfsize])
    all_goals grind

def elimNegFn {σ : propform} (φ : propform)  : nkprf σ → nkprf σ
  | ax α =>
      if f : α = impl (impl φ bot) bot
      then by {
        rw [f]
        exact (abs (neg φ) bot (app _ _ (ax (neg φ)) (ax φ)))
      }
      else ax α
  | raa α μ => raa α (elimNegFn φ μ)
  | .abs α β μ => abs α β (elimNegFn φ μ)
  | app α β μ ν =>
      if f1 : α = impl φ bot
      then
        if f2 : β = bot
        then
          if f3 : lrof μ = prax
          then
            if g : lrof ν = prraa
            then by {
              cases h : ν <;> simp [h, lrof] at g
              rename_i ν'; rw [f2]; exact elimNegFn φ ν'
            }
            else by {
              rw [f1] at ν; rw [f2]
              exact (app _ _ (elimNegFn φ ν) (ax φ))
            }
          else app α β (elimNegFn φ μ) (elimNegFn φ ν)
        else app α β (elimNegFn φ μ) (elimNegFn φ ν)
      else app α β (elimNegFn φ μ) (elimNegFn φ ν)
  termination_by prf => prfsize prf
  decreasing_by
    all_goals (subst_vars; simp [prfsize])
    all_goals grind

def elimAppFn {σ : propform} (φ ψ : propform) (υ : nkprf φ) : nkprf σ → nkprf σ
  | ax α =>
      if f : α = impl (impl φ ψ) bot
      then by {
        rw [f]
        exact abs (φ.impl ψ) bot (app ψ bot (ax (neg ψ))
                  (app φ ψ (ax (φ.impl ψ)) υ))
      }
      else ax α
  | raa α μ => raa α (elimAppFn φ ψ υ μ)
  | .abs α β μ => abs α β (elimAppFn φ ψ υ μ)
  | app α β μ ν =>
      if f1 : α = impl φ ψ
      then
        if f2 : β = bot
        then
          if f3 : lrof μ = prax
          then
            if g : lrof ν = prraa
            then by {
              cases h : ν <;> simp [h, lrof] at g
              rename_i ν'; rw [f2]; exact elimAppFn φ ψ υ ν'
            }
            else by {
              rw [f1] at ν
              exact (app _ _ (ax (impl ψ β))
                    (app _ _ (elimAppFn φ ψ υ ν) υ))
            }
          else app α β (elimAppFn φ ψ υ μ) (elimAppFn φ ψ υ ν)
        else app α β (elimAppFn φ ψ υ μ) (elimAppFn φ ψ υ ν)
      else app α β (elimAppFn φ ψ υ μ) (elimAppFn φ ψ υ ν)
  termination_by prf => prfsize prf
  decreasing_by
    all_goals (subst_vars; simp [prfsize])
    all_goals grind

def contractFn {φ} (π: nkprf φ) : nkprf φ :=
  match h: π with
  | .raa bot μ => elimBotFn μ
  | .raa (impl α bot) μ => abs α bot (elimNegFn α μ)
  | .app α β (.abs _ _ μ) ν => graftFn ν μ
  | .app α β (.raa _ μ) ν => raa β (elimAppFn α β ν μ)
  | ϖ@_ => ϖ

def stepOne {φ} (π : nkprf φ) : nkprf φ :=
  match π with
  | .ax α => ax α
  | .raa α μ => if maxDeg μ = maxDeg π
                then raa α (stepOne μ)
                else contractFn (raa α μ)
  | .abs α β μ => abs α β (stepOne μ)
  | .app α β μ ν => if maxDeg ν = maxDeg π
                    then app α β μ (stepOne ν)
                    else if maxDeg μ = maxDeg π
                          then app α β (stepOne μ) ν
                          else contractFn (app α β μ ν)

lemma graft_graftFn : ∀ ψ φ (ρ : nkprf ψ) (π ϖ : nkprf φ),
      graft ρ π ϖ ↔ ϖ = graftFn ρ π := by
  intro ψ φ ρ π ϖ; constructor <;> intro A
  · induction A <;> simp [graftFn] <;> grind
  · subst_vars; induction π <;> simp [graftFn] <;>
      try (constructor <;> grind)
    · rename_i α; by_cases H : α = ψ
      · rw [H]; simp; constructor
      · simp [H]; constructor; grind

lemma elimBot_elimBotFn : ∀ σ (π π' : nkprf σ),
  elimBot π π' ↔ elimBotFn π = π' := by
  intro σ π π'
  constructor <;> intro H
  · induction H
    all_goals try (simp [elimBotFn]; grind)
    · simp [neg, elimBotFn]
    · rename_i α G; simp [neg] at G;
      unfold elimBotFn; simp [G]
    · rename_i μ μ' F ih; simp [neg, elimBotFn, lrof, ih]
    · rename_i μ μ' F G H; simp [neg]
      unfold elimBotFn; simp [F];
      split_ifs <;> simp [lrof] at * ; grind
    · rename_i α β μ ν μ' ν' F Gμ Gν Hμ Hν
      rcases F with F | F
      · unfold elimBotFn; simp [F]; grind
      · simp [neg] at *
        have G : ¬ α = bot ∨ ¬ β = bot := by {
          by_cases G1 : α = bot
          · simp [conc] at F; grind
          · grind
        }
        rcases G with G | G <;>
          (unfold elimBotFn; simp [G]; grind)
  · subst H
    induction π
    · rename_i α
      by_cases A : α = bot.impl bot
      · subst_vars; simp [elimBotFn]; apply elimBot.ax1_eb
      · simp [elimBotFn, A]; apply elimBot.ax2_eb ; simp [neg]; grind
    · rename_i α μ ih
      simp [elimBotFn]
      exact elimBot.raa_eb α μ (elimBotFn μ) ih
    · rename_i α β μ ih
      simp [elimBotFn]
      exact elimBot.abs_eb α β μ (elimBotFn μ) ih
    · rename_i α β μ ν ihμ ihν
      by_cases A : α = bot ∧ β = bot ∧ μ = ax (α.impl β)
      · rcases A with ⟨A1,A2,A3⟩;
        subst_vars
        cases ν <;> simp [elimBotFn] at * <;>
          constructor! <;> simp [lrof] at *
        all_goals try assumption
        · cases ihν; assumption
      · have B : ¬α = bot ∨ ¬β = bot ∨ ¬μ = ax (α.impl β) := by grind
        rcases B with B | B | B <;> unfold elimBotFn <;> simp [B]
        · apply elimBot.app_eb <;> try assumption
          simp [neg, conc]; grind
        · apply elimBot.app_eb <;> try assumption
          simp [neg, conc]; grind
        · cases μ <;> simp [lrof] at * <;> try grind
          all_goals
            (simp [elimBotFn] at * ; constructor <;>
              try (simp [lrof])) <;> grind

lemma elimNeg_elimNegFn : ∀ φ σ (π π' : nkprf σ),
  elimNeg φ π π' ↔ elimNegFn φ π = π' := by
  intro φ σ π π'
  constructor <;> intro H
  · induction H
    all_goals try (simp [elimNegFn]; grind)
    · simp [neg, elimNegFn]
    · rename_i α G; simp [neg] at G;
      unfold elimNegFn; simp [G]
    · rename_i μ μ' F ih; simp [neg, elimNegFn, lrof, ih]
    · rename_i μ μ' F G H; simp [neg]
      unfold elimNegFn; simp [F];
      split_ifs <;> simp [lrof] at * ; grind
    · rename_i α β μ ν μ' ν' F Gμ Gν Hμ Hν
      rcases F with F | F
      · unfold elimNegFn; simp [F]; grind
      · simp [neg] at *
        have G : ¬ α = φ.impl bot ∨ ¬ β = bot := by {
          by_cases G1 : α = φ.impl bot
          · simp [conc] at F; grind
          · grind
        }
        rcases G with G | G <;>
          (unfold elimNegFn; simp [G]; grind)
  · subst H
    induction π
    · rename_i α
      by_cases A : α = (φ.impl bot).impl bot
      · subst_vars; simp [elimNegFn]; apply elimNeg.ax1_en
      · simp [elimNegFn, A]; apply elimNeg.ax2_en; simp [neg]; grind
    · rename_i α μ ih
      simp [elimNegFn]
      exact elimNeg.raa_en α μ (elimNegFn φ μ) ih
    · rename_i α β μ ih
      simp [elimNegFn]
      exact elimNeg.abs_en α β μ (elimNegFn φ μ) ih
    · rename_i α β μ ν ihμ ihν
      by_cases A : α = φ.impl bot ∧ β = bot ∧ μ = ax (α.impl β)
      · rcases A with ⟨A1,A2,A3⟩;
        subst_vars
        cases ν <;> simp [elimNegFn] at * <;>
          constructor <;> try simp [lrof] at *
        all_goals try assumption
        · cases ihν; assumption
      · have B : ¬α = φ.impl bot ∨ ¬β = bot ∨ ¬μ = ax (α.impl β) := by grind
        rcases B with B | B | B <;> unfold elimNegFn <;> simp [B]
        · apply elimNeg.app_en <;> try assumption
          simp [neg, conc]; grind
        · apply elimNeg.app_en <;> try assumption
          simp [neg, conc]; grind
        · cases μ <;> simp [lrof] at * <;> try grind
          all_goals
            (simp [elimNegFn] at * ; constructor <;>
              try (simp [lrof])) <;> grind

lemma elimApp_elimAppFn : ∀ φ ψ υ σ (π π' : nkprf σ),
  elimApp φ ψ υ π π' ↔ elimAppFn φ ψ υ π = π' := by
  intro φ ψ υ σ π π'
  constructor <;> intro H
  · induction H
    all_goals try (simp [elimAppFn]; grind)
    · simp [neg, elimAppFn]
    · rename_i α G; simp [neg] at G;
      unfold elimAppFn; simp [G]
    · rename_i μ μ' F ih; simp [neg, elimAppFn, lrof, ih]
    · rename_i μ μ' F G H; simp [neg]
      unfold elimAppFn; simp [F];
      split_ifs <;> simp [lrof] at * ; grind
    · rename_i α β μ ν μ' ν' F Gμ Gν Hμ Hν
      rcases F with F | F
      · unfold elimAppFn; simp [F]; grind
      · simp [neg] at *
        have G : ¬ α = φ.impl ψ ∨ ¬ β = bot := by {
          by_cases G1 : α = φ.impl ψ
          · simp [conc] at F; grind
          · grind
        }
        rcases G with G | G <;>
          (unfold elimAppFn; simp [G]; grind)
  · subst H
    induction π
    · rename_i α
      by_cases A : α = (φ.impl ψ).impl bot
      · subst_vars; simp [elimAppFn]; apply elimApp.ax1_ea
      · simp [elimAppFn, A]; apply elimApp.ax2_ea ; simp [neg]; grind
    · rename_i α μ ih
      simp [elimAppFn]
      exact elimApp.raa_ea α μ (elimAppFn φ ψ υ μ) ih
    · rename_i α β μ ih
      simp [elimAppFn]
      exact elimApp.abs_ea α β μ (elimAppFn φ ψ υ μ) ih
    · rename_i α β μ ν ihμ ihν
      by_cases A : α = φ.impl ψ ∧ β = bot ∧ μ = ax (α.impl β)
      · rcases A with ⟨A1,A2,A3⟩;
        subst_vars
        cases ν <;> simp [elimAppFn] at * <;>
          constructor <;> try simp [lrof] at *
        all_goals try assumption
        · cases ihν; assumption
      · have B : ¬α = φ.impl ψ ∨ ¬β = bot ∨ ¬μ = ax (α.impl β) := by grind
        rcases B with B | B | B <;> unfold elimAppFn <;> simp [B]
        · apply elimApp.app_ea <;> try assumption
          simp [neg, conc]; grind
        · apply elimApp.app_ea <;> try assumption
          simp [neg, conc]; grind
        · cases μ <;> simp [lrof] at * <;> try grind
          all_goals
            (simp [elimAppFn] at * ; constructor <;>
              try (simp [lrof])) <;> grind

lemma contract_contractFn : ∀ φ (π: nkprf φ), isCut π →
    contract π (contractFn π) := by
  intro φ π A; cases A <;>
    simp [contractFn]
  · apply contract.appAbsContract; rw [graft_graftFn]
  · apply contract.raaBotContract; rw [elimBot_elimBotFn]
  · apply contract.raaNegContract; rw [elimNeg_elimNegFn]
  · apply contract.appRaaContract; rw [elimApp_elimAppFn]

lemma oneStep_stepOne : ∀ φ (π : nkprf φ),
  maxDeg π > 0 → oneStep φ π (stepOne π) := by
  intro φ π Hmd; fun_induction stepOne
  · -- ax
    rename_i α; simp [maxDeg, cutrank, degwt] at Hmd
  · -- empStep
    rename_i α μ A ihμ; simp [A]; apply oneStep.raaStep
    rfl; grind; grind
  · -- empCrit
    rename_i α μ A;
    have B1 : maxDeg μ < maxDeg (raa α μ) := by
      apply raaCritCondition; rfl; grind
    simp [A]; apply oneStep.raaCrit
    rfl; apply contract_contractFn;
    simp [maxDeg, cutrank, pairAdd_fst] at B1
    simp [degreeOfCut, degree]; grind
    assumption
  · -- absStep
    rename_i α β μ ihμ
    have B0 : maxDeg μ = maxDeg (abs α β μ) := by simp [maxDeg, cutrank]
    apply oneStep.absStep
    rfl; grind; grind
  · -- app2Step
    rename_i β α μ ν A ihν
    simp [A]; apply oneStep.app2Step
    rfl; grind; grind
  · -- app1Step
    rename_i β α μ ν A B ihμ
    simp [A, B]
    have A' : maxDeg ν < maxDeg (app α β μ ν) := by
      apply app1StepCondition; rfl; grind
    apply oneStep.app1Step
    rfl; grind; grind; grind
  · -- appCrit
    rename_i β α μ ν A B
    simp [A,B]
    have A' : maxDeg ν < maxDeg (app α β μ ν) := by
      apply app1StepCondition; rfl; grind
    apply appCritCondition at A; apply A at B
    rcases B with ⟨B1, B2⟩
    rw [←B1] at Hmd; simp [←degreeOfCut] at Hmd
    apply oneStep.appCrit
    rfl; apply contract_contractFn
    assumption; assumption; assumption; assumption; rfl

lemma stepOne_dec : ∀ φ (π : nkprf φ), maxDeg π ≠ 0 →
  cutrank (stepOne π) < cutrank π := by
  intro φ π A
  have B : oneStep φ π (stepOne π) := by apply oneStep_stepOne; grind
  apply oneStepCutRank; assumption

def normalize {φ} (π : nkprf φ) : nkprf φ :=
  if maxDeg π = 0 then π else
    normalize (stepOne π)
    termination_by cutrank π
    decreasing_by apply stepOne_dec; assumption

theorem norm_normal : ∀ φ (π : nkprf φ), isNormal (normalize π) := by
  intro φ π; fun_induction normalize
  · rename_i μ A;
    rw [normal_cutrank]; simp [maxDeg] at A;
    rcases cutrank_goodRank _ μ with B | B <;> try grind
    ext <;> grind
  · grind

theorem norm_concAss : ∀ φ (π : nkprf φ),
  hypos (normalize π) ⊆ hypos π ∧ conc (normalize π) = conc π := by
  intro φ π; fun_induction normalize
  · grind
  · rename_i μ Hmd ih
    have B : oneStep φ μ (stepOne μ) := by apply oneStep_stepOne; grind
    have C : hypos (stepOne μ) ⊆ hypos μ ∧ conc (stepOne μ) = conc μ := by
        apply oneStepConcAss; exact B
    grind

end nkLiteNormAlg
