module

public import NatDed.nkLite
public import NatDed.Rank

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

namespace nkNorm
open Rank
open nk
open nk.propform
open nk.nkprf
open nk.proofrule

inductive isCut : {φ : propform} → nkprf φ → Prop where
| appAbs : ∀ α β μ ν, isCut (app α β (abs α β μ) ν)
| raaBot : ∀ μ, isCut (raa bot μ)
| raaNeg : ∀ α μ, isCut (raa (neg α) μ)
| appRaa : ∀ α β μ ν, isCut (app α β (raa (impl α β) μ) ν)

inductive isNormal : {φ : propform} → nkprf φ → Prop where
| axNorm : ∀ α π, π = ax α → isNormal π
| raaNorm : ∀ α μ π, π = raa α μ → isNormal μ → ¬isCut π → isNormal π
| absNorm : ∀ α β μ π, π = abs α β μ → isNormal μ → isNormal π
| appNorm : ∀ α β μ ν π, π = app α β μ ν → isNormal μ → isNormal ν →
                                      ¬isCut π → isNormal π

def degwt {φ} (π: nkprf φ) : Rank :=
  match π with
  | app α β (nkprf.abs _ _ _) _                   => ⟨sz α + sz β + 1, 1⟩
  | raa bot _                                     => ⟨2, 1⟩
  | raa (impl α bot) _                            => ⟨sz α + 4, 1⟩
  | app α β (raa _ _) _                           => ⟨sz α + sz β + 2, 1⟩
  | _                                             => ⟨0,0⟩

def cutrank {φ} (π: nkprf φ) : Rank :=
  match π with
  | .ax _ => degwt π
  | .raa _ μ => cutrank μ * degwt π
  | .abs _ _ μ => cutrank μ
  | .app _ _ μ ν => cutrank μ * cutrank ν * degwt π

def degree {φ} (π: nkprf φ) : ℕ := (degwt π).1
def weight {φ} (π: nkprf φ) : ℕ := (degwt π).2
def maxDeg {φ} (π: nkprf φ) : ℕ := (cutrank π).1

@[simp]
lemma isNormal_iff : ∀ φ (π : nkprf φ), isNormal π ↔ ∀ ψ ϖ, ⟨ψ, ϖ⟩ ∈ subproofs π → isNormal ϖ := by
  intro φ π; constructor <;> intro H
  · induction H <;> intro ψ ϖ G <;> subst_vars <;>
      simp [subproofs] at G
    · cases G; constructor!; rfl
    · rcases G with (G | G); rcases G; apply isNormal.raaNorm
      rfl; assumption; assumption; grind
    · rcases G with (G | G); rcases G; apply isNormal.absNorm
      rfl; assumption; grind
    · rcases G with ((G | G) | G); rcases G; apply isNormal.appNorm;
      rfl; assumption; assumption; assumption; grind; grind
  · cases π <;> apply H <;> simp [subproofs] <;> grind

@[simp]
lemma degwt_goodRank : ∀ φ (π : nkprf φ), goodRank (degwt π) := by
  intro φ π; cases π <;> simp [goodRank, degwt] <;> split <;>  grind

@[simp]
lemma cutrank_goodRank : ∀ φ (π : nkprf φ), goodRank (cutrank π) := by
  intro φ π; induction π <;> simp [cutrank]
  · apply goodRank_pairAdd; assumption; simp [degwt_goodRank]
  · assumption
  · apply goodRank_pairAdd;
    apply goodRank_pairAdd <;> assumption
    simp [degwt_goodRank]

lemma cutrank_sp : ∀ φ ψ (π : nkprf φ) (μ : nkprf ψ),
  ⟨ψ, μ⟩ ∈ subproofs π → cutrank μ ≤ cutrank π := by
  intro φ ψ π μ H
  induction π <;> simp [subproofs] at H <;> try grind
  · rename_i α π1 ih; rcases H with H | H
    · cases H; grind
    · simp [cutrank]; apply rank_le_rank_mul; grind
  · rename_i α β π1 ih; rcases H with H | H
    · cases H; grind
    · simp [cutrank]; grind
  · rename_i α β π1 π2 ih1 ih2; rcases H with (H | H )| H
    · cases H; grind
    · simp [cutrank]; apply rank_le_rank_mul;
        apply rank_le_rank_mul; grind
    · simp [cutrank]; apply rank_le_rank_mul;
        apply rank_le_mul_rank; grind

lemma degwt_le_cutrank : ∀ φ (π : nkprf φ), degwt π ≤ cutrank π := by
  intro φ π; cases π <;> simp [cutrank, degwt]

lemma deg_le_maxDeg : ∀ φ (π : nkprf φ), degree π ≤ maxDeg π := by
  intros; simp [degree, maxDeg];
  apply rank_le_proj; apply degwt_le_cutrank

lemma maxDeg_sp : ∀ φ ψ (π : nkprf φ) (μ : nkprf ψ),
  ⟨ψ, μ⟩ ∈ subproofs π → maxDeg μ ≤ maxDeg π := by
  intros; simp [maxDeg]; apply rank_le_proj
  apply cutrank_sp; assumption

lemma deg_degwt_0 : ∀ φ (π : nkprf φ), degree π = 0 ↔ degwt π = ⟨0,0⟩ := by
  intros φ π;
  rcases E : degwt π with ⟨d,w⟩
  have H : goodRank ⟨d,w⟩ := by (rw [←E]; apply degwt_goodRank)
  simp [degree, goodRank, E] at *; grind

lemma degreeOfCut : ∀ φ (π : nkprf φ), isCut π ↔ degree π > 0 := by
  intros φ π; constructor
  · intro H; cases H <;> simp [degree, degwt, neg]
  · intro E; cases π <;> unfold degree at E <;> simp [degwt] at E <;>
      split at E <;> try grind
    all_goals
      rename_i eq; rw [eq]; constructor

lemma normal_cutrank : ∀ φ (π : nkprf φ), isNormal π ↔ cutrank π = ⟨0,0⟩ := by
  intro φ π; constructor <;> intro H
  · induction H <;> subst_vars <;> simp [cutrank] <;> try grind
    · simp [degwt]
    · rename_i α μ E ih F; simp [ih];
      rw [←deg_degwt_0]; rw [degreeOfCut] at F; grind
    · rename_i α β μ ν E F ih1 ih2 G; simp [ih1,ih2];
      rw [←deg_degwt_0]; rw [degreeOfCut] at G; grind
  · induction π
    · apply isNormal.axNorm; rfl
    · rename_i α μ ihμ; simp [cutrank] at H
      rcases H with ⟨H1,H2⟩
      apply ihμ at H1
      simp [←deg_degwt_0] at H2
      apply isNormal.raaNorm; rfl; assumption;
      intro A; rw [degreeOfCut] at A; grind
    · rename_i α β μ ihμ; simp [cutrank] at H
      apply ihμ at H
      apply isNormal.absNorm; rfl; assumption
    · rename_i α β μ ν ihμ ihν; simp [cutrank] at H
      rcases H with ⟨⟨H1,H2⟩,H3⟩
      apply ihμ at H1; apply ihν at H2
      simp [←deg_degwt_0] at H3
      apply isNormal.appNorm; rfl; assumption; assumption
      intro A; rw [degreeOfCut] at A; grind

inductive graft {φ} (ρ : nkprf φ) : {ψ : propform} → nkprf ψ → nkprf ψ → Prop
  | axgraft_same : graft ρ (ax φ) ρ
  | axgraft_diff : ∀ ψ, ψ ≠ φ → graft ρ (ax ψ) (ax ψ)
  | raagraft : ∀ α μ μ', graft ρ μ μ' → graft ρ (raa α μ) (raa α μ')
  | absgraft : ∀ α β μ μ', graft ρ μ μ' → graft ρ (abs α β μ) (abs α β μ')
  | appgraft : ∀ α β μ μ' ν ν', graft ρ μ μ' → graft ρ ν ν' →
                            graft ρ (app α β μ ν) (app α β μ' ν')

inductive elimBot : {σ : propform} →  nkprf σ → nkprf σ → Prop
| ax1_eb        : elimBot (ax (neg bot)) (abs bot _ (ax bot))
| ax2_eb        : ∀ α, α ≠ neg bot → elimBot (ax α) (ax α)
| raa_eb        : ∀ α μ μ', elimBot μ μ' → elimBot (raa α μ) (raa α μ')
| abs_eb        : ∀ α β μ μ', elimBot μ μ' → elimBot (abs α β μ) (abs α β μ')
| app_axraa_eb  : ∀ μ μ', elimBot μ μ' → elimBot
                              (app _ _ (ax (neg bot)) (raa _ μ)) μ'
| app_ax_eb     : ∀ μ μ', lrof μ ≠ prraa → elimBot μ μ' → elimBot
                              (app _ _ (ax (neg bot)) μ) μ'
| app_eb        : ∀ α β μ ν μ' ν', lrof μ ≠ prax ∨ conc μ ≠ neg bot →
                              elimBot μ μ' → elimBot ν ν' →
                              elimBot (app α β μ ν) (app α β μ' ν')

inductive elimNeg (φ : propform): {σ : propform} →  nkprf σ → nkprf σ → Prop
| ax1_en        : elimNeg φ (ax (neg (φ.impl bot)))
                          (abs (neg φ) bot (app _ _ (ax (neg φ)) (ax φ)))
| ax2_en        : ∀ α, α ≠ neg (φ.impl bot) → elimNeg φ (ax α) (ax α)
| raa_en        : ∀ α μ μ', elimNeg φ μ μ' → elimNeg φ (raa α μ) (raa α μ')
| abs_en        : ∀ α β μ μ', elimNeg φ μ μ' → elimNeg φ (abs α β μ) (abs α β μ')
| app_axraa_en  : ∀ μ μ', elimNeg φ μ μ' → elimNeg φ
                              (app _ _ (ax (neg (φ.impl bot))) (raa _ μ)) μ'
| app_ax_en     : ∀ μ μ', lrof μ ≠ prraa → elimNeg φ μ μ' → elimNeg φ
                              (app _ _ (ax (neg (φ.impl bot))) μ)
                              (app _ _ μ' (ax φ))
| app_en        : ∀ α β μ ν μ' ν', lrof μ ≠ prax ∨ conc μ ≠ neg (φ.impl bot) →
                              elimNeg φ μ μ' → elimNeg φ ν ν' →
                              elimNeg φ (app α β μ ν) (app α β μ' ν')

inductive elimApp (φ ψ : propform) (υ : nkprf φ) :
                              {σ : propform} →  nkprf σ → nkprf σ → Prop
| ax1_ea        : elimApp φ ψ υ (ax (neg (φ.impl ψ)))
                          (abs (φ.impl ψ) _ (app _ _ (ax (neg ψ))
                                    (app _ _ (ax (φ.impl ψ)) υ)))
| ax2_ea        : ∀ α, α ≠ neg (φ.impl ψ) → elimApp φ ψ υ (ax α) (ax α)
| raa_ea        : ∀ α μ μ', elimApp φ ψ υ μ μ' →
                                elimApp φ ψ υ (raa α μ) (raa α μ')
| abs_ea        : ∀ α β μ μ', elimApp φ ψ υ μ μ' →
                                elimApp φ ψ υ (abs α β μ) (abs α β μ')
| app_axraa_ea  : ∀ μ μ', elimApp φ ψ υ μ μ' →
                                elimApp φ ψ υ
                                (app _ _ (ax (neg (φ.impl ψ))) (raa _ μ))
                                μ'
| app_ax_ea     : ∀ μ μ', lrof μ ≠ prraa → elimApp φ ψ υ μ μ' →
                                elimApp φ ψ υ
                                (app _ _ (ax (neg (φ.impl ψ))) μ)
                                (app _ _ (ax (neg ψ)) (app _ _ μ' υ))
| app_ea        : ∀ α β μ ν μ' ν', lrof μ ≠ prax ∨ conc μ ≠ neg (φ.impl ψ) →
                              elimApp φ ψ υ μ μ' → elimApp φ ψ υ ν ν' →
                              elimApp φ ψ υ (app α β μ ν) (app α β μ' ν')

inductive contract : {φ : propform} → nkprf φ → nkprf φ → Prop
  | appAbsContract : ∀ α β μ μ' ν, graft ν μ μ' →
                          contract (app α β (abs α β μ) ν) μ'
  | raaBotContract : ∀ μ μ', elimBot μ μ' → contract (raa bot μ) μ'
  | raaNegContract : ∀ α μ μ', elimNeg α μ μ' →
                          contract (raa (neg α) μ) (abs α bot μ')
  | appRaaContract : ∀ α β μ ν μ', elimApp α β ν μ μ' →
                          contract ((app α β (raa (impl α β) μ)) ν) (raa β μ')

inductive oneStep: (φ : propform) → nkprf φ → nkprf φ → Prop where
| raaCrit : ∀ α π ϖ μ, π = raa α μ → contract π ϖ →
                    maxDeg μ < maxDeg π →
                    oneStep α π ϖ
| raaStep : ∀ α π μ μ', π = raa α μ →
                    maxDeg μ = maxDeg π →
                    oneStep bot μ μ' → oneStep α π (raa α μ')
| absStep : ∀ α β π μ μ', π = abs α β μ →
                    maxDeg μ = maxDeg π →
                    oneStep β μ μ' → oneStep (impl α β) π (abs α β μ')
| appCrit : ∀ α β π ϖ μ ν, π = app α β μ ν → contract π ϖ →
                    degree π = maxDeg π → maxDeg μ < maxDeg π →
                    maxDeg ν < maxDeg π → oneStep β π ϖ
| app1Step : ∀ α β π μ μ' ν, π = app α β μ ν →
                    maxDeg ν < maxDeg π → maxDeg μ = maxDeg π →
                    oneStep (impl α β) μ μ' → oneStep β π (app α β μ' ν)
| app2Step : ∀ α β π μ ν ν', π = app α β μ ν → maxDeg ν = maxDeg π →
                    oneStep α ν ν' → oneStep β π (app α β μ ν')

lemma lrofGraft : ∀ φ ψ (ρ : nkprf φ) (π ϖ : nkprf ψ),
      graft ρ π ϖ → lrof ϖ = lrof π ∨
      (lrof π = prax ∧ φ = ψ ∧ lrof ϖ = lrof ρ):= by
  intro φ ψ ρ π ϖ Hgraft; induction Hgraft <;> simp [lrof]

lemma graftAssConc : ∀ φ ψ (ρ : nkprf φ) (π : nkprf ψ) ϖ, graft ρ π ϖ →
            hypos ϖ ⊆ (hypos π \ {φ}) ∪ hypos ρ ∧ conc ϖ = conc π := by
  intro φ ψ ρ π ϖ Hgraft; constructor
  · induction Hgraft <;> simp_all [hypos] <;> grind
  · simp [conc]

lemma graftCutRank : ∀ d φ ψ (ρ : nkprf φ) (π ϖ : nkprf ψ), graft ρ π ϖ →
          maxDeg ρ < d → maxDeg π < d → sz φ + 2 ≤ d → maxDeg ϖ < d := by
  intro d φ ψ ρ π ϖ Hgraft H1 H2 H3
  induction Hgraft <;> clear ψ π ϖ <;>
    simp_all [maxDeg, cutrank] <;> try grind
  · rename_i α μ μ' Hgraft ih
    simp [pairAdd_fst] at H2; simp [pairAdd_fst]
    rcases H2 with ⟨H21, H22⟩
    cases Hgraft <;> try (simp [degwt]; grind)
    · cases A : α <;> try (simp [degwt]; grind)
      · simp [H1,degwt]; simp [sz] at *
        rw [A] at H22; simp [degwt] at H22; grind
      · rename_i β γ; cases G : γ <;> try (simp [degwt]; grind)
        · rw [A,G] at H22;
          simp [degwt] at H22; simp [degwt]; grind
    · simp [H21]; simp [degwt] at *; split <;> grind
    · simp [ih H21]; by_cases A : α = bot
      · rw [A]; simp [degwt];
        have B : sz φ > 0 := by apply sz_gt_0
        grind
      · simp [degwt] at *; split <;> grind
    · simp [ih H21]; by_cases F : α = bot
      · rw [F]; simp [degwt]
        have B : sz φ > 0 := by apply sz_gt_0
        grind
      · simp [degwt] at *; split <;> grind
  · rename_i α β μ μ' ν ν' F1 F2 F3 F4
    cases F1 <;> simp_all [degwt, pairAdd_fst]; try grind
    split <;> simp [sz] at * <;> grind

lemma lrofelimBot : ∀ σ (π π' : nkprf σ), elimBot π π' →
  lrof π' = lrof π ∨
  σ = neg bot ∧ lrof π = prax ∧ lrof π' = prabs ∨
  σ = bot := by
  intro α π π' Helim; induction Helim <;> simp [lrof, neg]

lemma elimBotConc : ∀ σ (π π': nkprf σ), elimBot π π' →
  conc π' = conc π := by simp [conc];

lemma elimBotAss : ∀ σ (π π' : nkprf σ), elimBot π π' →
  hypos π' ⊆ hypos π \ {neg bot} := by
  intro σ π π' Helim; induction Helim <;> simp [hypos] <;>
    simp [neg] at * <;> grind

lemma elimBotCutRank : ∀ σ (π π' : nkprf σ), elimBot π π' →
  maxDeg π < 2 → maxDeg π' < 2 := by
  intro σ π π' Helim Hdegπ
  induction Helim
  · simp [maxDeg, cutrank, degwt] at *
  · simp [maxDeg, cutrank, degwt]
  · rename_i α μ μ' G ih; simp [maxDeg, cutrank] at *
    cases α <;> simp [degwt, pairAdd_fst] at * <;> try grind
    · rename_i β γ; cases γ <;> grind
  · simp [maxDeg, cutrank] at *; grind
  · rename_i μ μ' G ih; simp [maxDeg, cutrank] at *
    simp [degwt, G, pairAdd_fst] at *
  · rename_i μ μ' G H ih; simp [maxDeg, cutrank] at *
    cases H <;> simp [degwt, pairAdd_fst] at * <;> grind
  · rename_i α β μ ν μ' ν' F G H ihμ ihν;
    simp [maxDeg, cutrank] at *
    simp [pairAdd_fst] at *; simp [ihμ Hdegπ.1, ihν Hdegπ.2.1]
    cases G <;> simp [degwt] at * <;> try grind
    simp [lrof, conc, neg] at F

lemma lrofelimNeg : ∀ φ σ (π π' : nkprf σ), elimNeg φ π π' →
  lrof π' = lrof π ∨
  σ = neg (φ.impl bot) ∧ lrof π = prax ∧ lrof π' = prabs ∨
  σ = bot := by
  intro φ σ π π' Helim; induction Helim <;> simp [lrof]

lemma elimNegConc : ∀ φ σ (π π': nkprf σ), elimNeg φ π π' →
  conc π' = conc π := by simp [conc]

lemma elimNegAss : ∀ φ σ (π π' : nkprf σ), elimNeg φ π π' →
    hypos π' ⊆ (hypos π \ {neg (neg φ)}) ∪ {φ} := by
  intro φ σ π π' Helim
  induction Helim <;> simp [hypos] <;> simp [neg] at *
      <;> grind

lemma elimNegCutRank : ∀ d φ σ (π π' : nkprf σ), elimNeg φ π π' →
  maxDeg π < d → sz (φ.impl bot) < d → maxDeg π' < d := by
  intro d φ σ π π' Helim Hdegπ Hsz; simp [sz] at Hsz
  induction Helim
  · simp [maxDeg, cutrank, degwt] at *; grind
  · simp [maxDeg, cutrank, degwt]; grind
  · rename_i α μ μ' G ih; simp [maxDeg, cutrank] at *
    cases α <;> simp [degwt, pairAdd_fst] at * <;> try grind
    · rename_i β γ; cases γ <;> grind
  · simp [maxDeg, cutrank] at *; grind
  · rename_i μ μ' G ih; simp [maxDeg, cutrank] at *
    simp [degwt, G, pairAdd_fst] at *; grind
  · rename_i μ μ' G H ih; simp [maxDeg, cutrank] at *
    cases H <;> simp [degwt, pairAdd_fst, sz] at * <;> try grind
    simp [lrof] at G
  · rename_i α β μ ν μ' ν' F G H ihμ ihν;
    simp [maxDeg, cutrank] at *
    simp [pairAdd_fst] at *; simp [ihμ Hdegπ.1, ihν Hdegπ.2.1]
    cases G <;> simp [degwt] at * <;> try grind
    simp [lrof, conc, neg] at F

lemma lrofelimApp : ∀ φ ψ υ σ (π π' : nkprf σ), elimApp φ ψ υ π π' →
  lrof π' = lrof π ∨
  σ = neg (impl φ ψ) ∧ lrof π = prax ∧ lrof π' = prabs ∨
  σ = bot := by
  intro φ ψ υ σ π π' Helim; induction Helim <;> simp [lrof]

lemma elimAppConc : ∀ φ ψ υ σ (π π': nkprf σ), elimApp φ ψ υ π π' →
  conc π' = conc π := by simp [conc]

lemma elimAppAss : ∀ φ ψ υ σ (π π' : nkprf σ), elimApp φ ψ υ π π' →
    hypos π' ⊆ (hypos π \ {neg (φ.impl ψ)}) ∪ hypos υ ∪ {neg ψ} := by
  intro φ ψ υ σ π π' Helim
  induction Helim <;> simp [hypos] <;> simp [neg] at *
      <;> try grind
  · rename_i α μ μ' G ih; intro x F; apply ih at F
    simp at *; grind
  · rename_i α β μ μ' ν ih; intro x F; apply ih at F;
    simp at *; grind

lemma elimAppCutRank : ∀ d φ ψ υ σ (π π' : nkprf σ), elimApp φ ψ υ π π' →
  maxDeg υ < d → maxDeg π < d → sz (φ.impl ψ) < d → maxDeg π' < d := by
  intro d φ ψ υ σ π π' Helim Hdegυ Hdegπ Hsz; simp [sz] at Hsz
  induction Helim
  · simp [maxDeg, cutrank, degwt, pairAdd_fst] at *; grind
  · simp [maxDeg, cutrank, degwt]; grind
  · rename_i α μ μ' G ih; simp [maxDeg, cutrank] at *
    cases α <;> simp [degwt, pairAdd_fst] at * <;> try grind
    · rename_i β γ; cases γ <;> grind
  · simp [maxDeg, cutrank] at *; grind
  · rename_i μ μ' G ih; simp [maxDeg, cutrank] at *
    simp [degwt, G, pairAdd_fst] at *; grind
  · rename_i μ μ' G H ih; simp [maxDeg, cutrank] at *
    cases H <;> simp [degwt, pairAdd_fst] at * <;> try grind
    simp [lrof] at G
  · rename_i α β μ ν μ' ν' F G H ihμ ihν;
    simp [maxDeg, cutrank] at *
    simp [pairAdd_fst] at *; simp [ihμ Hdegπ.1, ihν Hdegπ.2.1]
    cases G <;> simp [degwt] at * <;> try grind
    simp [lrof, conc, neg] at F

lemma contractAssConc : ∀ φ (π ϖ : nkprf φ),
  contract π ϖ → hypos ϖ ⊆ hypos π ∧ conc ϖ = conc π := by
  intro φ π ϖ Hcontract
  constructor
  · induction Hcontract <;> simp_all [hypos, graftAssConc] <;> try grind
    · rename_i μ μ' H
      apply elimBotAss; assumption
    · rename_i α μ μ' H; apply elimNegAss at H;
      intro x hx; apply H at hx;
      rcases hx with hx | hx <;> grind
    · rename_i α β μ ν μ' H; apply elimAppAss at H;
      intro x hx; apply H at hx;
      rcases hx with (hx | hx) | hx <;> grind
  · simp [conc]

lemma oneStepConcAss : ∀ φ (π π' : nkprf φ),
  oneStep _ π π' → hypos π' ⊆ hypos π ∧ conc π' = conc π := by
  intro φ ϖ ϖ' hos
  induction hos <;> clear ϖ ϖ' <;>
    subst_vars <;> simp_all [hypos, conc] <;> try grind
  · rename_i μ μ' f1 f2
    apply contractAssConc at f1
    simp [hypos, conc] at f1; assumption
  · rename_i α β π' μ ν f1 f2 f3 f4
    apply contractAssConc at f1;
    simp [hypos, conc] at f1; assumption

lemma lrofOneStep : ∀ φ (π π' : nkprf φ),
  oneStep φ π π' → sz (conc π) + 1 < degree π ∨
            lrof π = lrof π' ∨ lrof π = prraa := by
  intro φ π π' H
  cases H
  · rename_i μ eq A B; subst_vars; cases B
    right; right; simp [lrof]
    right; right; simp [lrof]
  · subst_vars; simp [lrof]
  · subst_vars; simp [lrof]
  · rename_i α ν μ eq E F G H
    subst_vars; simp [lrof]; left
    cases μ <;> simp [←E, degree, degwt] at F <;>
    simp [conc, degree, degwt, sz_gt_0]
  · right; left; cases π <;> try grind
    simp [lrof]
  · right; left; cases π <;> try grind
    simp [lrof]

lemma appAbsCutRank : ∀ α β π ϖ μ ν,
  π = app α β (abs α β μ) ν → contract π ϖ →
  degree π = maxDeg π → maxDeg μ < maxDeg π → maxDeg ν < maxDeg π →
  cutrank ϖ < cutrank π := by
  intro α β π ϖ μ ν eq Hcontract
  subst_vars; cases Hcontract
  simp [degree, maxDeg, cutrank, degwt]
  rename_i Hgraft
  intro E F G; simp [rank_lt_rank_iff]; rw [←E] at *; clear E; left
  apply graftCutRank (sz α + sz β + 1) α β at Hgraft
  simp [maxDeg] at Hgraft;
  have E : sz β > 0 := by apply sz_gt_0
  grind

lemma raaBotCutRank : ∀ α π ϖ μ,
  π = raa α μ → contract π ϖ →
  maxDeg μ < maxDeg π → cutrank ϖ < cutrank π := by
  intro α π ϖ μ eq Hcontract
  subst_vars; cases Hcontract
  · rename_i μ' H;
    simp [maxDeg, cutrank, degwt]
    intro A;
    apply elimBotCutRank at H
    simp [rank_lt_rank_iff]; left
    simp [maxDeg, pairAdd_fst] at *; right; grind
  · rename_i α μ' H
    simp [maxDeg, cutrank]
    intro A; apply elimNegCutRank (d := sz α + 4) at H
    simp [sz] at *
    simp [neg, degwt] at *; simp [rank_lt_rank_iff]; left
    simp [maxDeg, pairAdd_fst] at *; right; grind

lemma raaNegCutRank : ∀ α π ϖ μ,
  π = raa (neg α) μ → contract π ϖ →
  maxDeg μ < maxDeg π → cutrank ϖ < cutrank π := by
  intro α π ϖ μ eq Hcontract
  subst_vars; cases Hcontract
  rename_i μ' H; simp [maxDeg, cutrank]
  intro A; apply elimNegCutRank (d := sz α + 4) at H
  simp [sz] at *; simp [neg, degwt] at *
  simp [rank_lt_rank_iff]; left
  simp [maxDeg, pairAdd_fst] at *; right; grind

lemma appRaaCutRank : ∀ α β π ϖ μ ν,
  π = app α β (raa _ μ) ν → contract π ϖ →
  maxDeg μ < maxDeg π → maxDeg ν < maxDeg π →
  cutrank ϖ < cutrank π := by
  intro α β π ϖ μ ν eq Hcontract
  subst_vars; cases Hcontract; rename_i μ' D;
  intro E F
  cases A : β
  · subst_vars; apply elimAppCutRank (d := sz α + 4) at D;
    simp [maxDeg, cutrank, degwt, sz, rank_lt_rank_iff] at *; left
    simp [pairAdd_fst] at *; grind
  · subst_vars; apply elimAppCutRank (d := sz α + 3) at D;
    simp [maxDeg, cutrank, degwt, sz, rank_lt_rank_iff] at *; left
    simp [pairAdd_fst] at *; grind
  · rename_i γ δ; cases B : δ
    · subst_vars; apply elimAppCutRank (d := sz α + sz γ + 4) at D
      simp [maxDeg, cutrank, degwt, sz, rank_lt_rank_iff] at *; left
      simp [pairAdd_fst] at *; try grind
      constructor
      · by_cases X : (cutrank μ).1 ≤ (cutrank ν).1
        · rcases F with F | F <;> grind
        · have E1 : (cutrank ν).1 < (cutrank μ).1 := by grind
          have E2 : (cutrank μ).1 < sz α + sz γ + 4 := by grind
          have E3 : (cutrank ν).1 < sz α + sz γ + 4 := by grind
          apply D at E3; apply E3 at E2; right; right; grind
      · have X : sz α > 0 := by apply sz_gt_0
        grind
    · subst_vars; apply elimAppCutRank (d := sz α + sz γ + 4) at D
      simp [maxDeg, cutrank, degwt, sz, rank_lt_rank_iff] at *; left
      simp [pairAdd_fst] at *; grind
    · rename_i δ1 δ2; subst_vars;
      apply elimAppCutRank (d := sz α + sz γ + sz δ1 + sz δ2 + 4) at D
      simp [maxDeg, cutrank, degwt, sz, rank_lt_rank_iff] at *; left
      simp [pairAdd_fst] at *; grind

lemma raaCritCutRank : ∀ α π ϖ μ, π = raa α μ → contract π ϖ →
  maxDeg μ < maxDeg π → cutrank ϖ < cutrank π := by
  apply raaBotCutRank

lemma raaStepCutRank : ∀ α π μ μ', π = raa α μ →
  maxDeg μ = maxDeg π →
  oneStep _ μ μ' → cutrank μ' < cutrank μ →
  cutrank (raa α μ') < cutrank π := by
  intro α π μ μ' eq E F G; subst_vars
  have Hμ : 1 ≤ (cutrank μ).1 ∧ 1 ≤ (cutrank μ).2 := by {
    have A : goodRank (cutrank μ) := by apply cutrank_goodRank
    rcases A with ⟨A1,A2⟩ | A <;> try grind
    simp [rank_lt_rank_iff] at G; simp [A1,A2] at G
  }
  simp [cutrank]; cases A : α
  · subst_vars; simp [degwt];
    rw [←pairAdd_lt_left_preserved] <;> try grind
    simp [maxDeg, cutrank, degwt] at E
    simp [pairAdd_fst] at *; assumption
  · subst_vars; simp [degwt];
    rwa [←pairAdd_left_monotone_strict]
    simp [cutrank_goodRank]; simp
  · rename_i β γ; cases B : γ
    · subst_vars; simp [degwt];
      rwa [←pairAdd_left_monotone_strict]
      simp [cutrank_goodRank]; simp
      simp [maxDeg, cutrank, degwt, pairAdd_fst] at E; grind
    · subst_vars; simp [degwt];
      rwa [←pairAdd_left_monotone_strict]
      simp [cutrank_goodRank]; simp
    · subst_vars; simp [degwt];
      rwa [←pairAdd_left_monotone_strict]
      simp [cutrank_goodRank]; simp

lemma absStepCutRank : ∀ α β π μ μ', π = abs α β μ →
  maxDeg μ = maxDeg π → oneStep _ μ μ' → cutrank μ' < cutrank μ →
  cutrank (abs α β μ') < cutrank π := by
  intro α β π μ μ' eq A1 A2 A3
  simp [eq, cutrank, A3]

lemma appCritCutRank : ∀ α β π ϖ μ ν,
  π = app α β μ ν → contract π ϖ →
  degree π = maxDeg π → maxDeg μ < maxDeg π →
  maxDeg ν < maxDeg π → cutrank ϖ < cutrank π := by
  intro α β π ϖ μ ν eq Hcontract; subst_vars
  cases Hcontract
  · apply appAbsCutRank; rfl; constructor; assumption
  · intro A B C; apply appRaaCutRank; rfl; constructor; assumption
    apply lt_of_lt_of_le'; exact B;
    apply maxDeg_sp; simp [subproofs]; right; simp [self_sp]
    assumption

lemma app1StepCutRank : ∀ α β π μ μ' ν, π = app _ _ μ ν →
  maxDeg ν < maxDeg π →
  maxDeg μ = maxDeg π → oneStep _ μ μ' →
  cutrank μ' < cutrank μ → cutrank (app α β μ' ν) < cutrank π := by
  intro α β π μ μ' ν eq A2 A3 A4 A5; subst_vars
  set A6 := lrofOneStep _ _ _ A4
  have Hμ : 0 < (cutrank μ).1 ∧ 0 < (cutrank μ).2 := by {
    have B : goodRank (cutrank μ) := by apply cutrank_goodRank
    simp [goodRank] at B; rcases B with ⟨B1,B2⟩ | ⟨B1,B2⟩
    simp [rank_lt_rank_iff] at A5; grind; grind
  }
  have Hν : (cutrank ν).1 < (cutrank μ).1 := by {
    simp [maxDeg,cutrank] at A2
    simp [maxDeg,cutrank] at A3; rw [←A3] at A2; assumption
  }
  have A7 : cutrank ν * cutrank μ' < cutrank ν * cutrank μ := by
    rwa [←pairAdd_lt_right_preserved]; grind; grind
  have A8 : degwt (app α β μ' ν) ≤ degwt (app α β μ ν) ∨
            (degwt (app α β μ' ν)).1 < (cutrank μ).1 := by {
    rcases A6 with A6 | A6 | A6
    · right; have B : conc μ' = conc μ := by apply oneStepConcAss at A4; simp [A4]
      rw [←B] at A6; apply lt_of_lt_of_le (b := degree μ)
      · cases μ' <;> simp [degwt] <;> simp [conc,sz] at A6 <;> grind
      · apply rank_le_proj; apply degwt_le_cutrank
    · left; cases μ <;>
        cases μ' <;> simp [lrof] at A6 <;> simp [degwt]
    · left; cases μ <;> cases μ' <;> simp [lrof] at A6 <;>
        simp [degwt]; try grind
      left; left; grind
  }
  have A9 : (degwt (app α β μ ν)).1 ≤ (cutrank μ).1 := by
    simp [maxDeg, cutrank] at A3; rw [A3]; simp [pairAdd_fst]
  simp [cutrank]; rcases A8 with A8 | A8
  · calc
      cutrank μ' * cutrank ν * degwt (app α β μ' ν)
      ≤ cutrank μ' * cutrank ν * degwt (app α β μ ν) := by
                              apply pairAdd_right_monotone; assumption
      _ < cutrank μ * cutrank ν * degwt (app α β μ ν) := by
                              rw [←pairAdd_left_monotone_strict];
                              rwa [←pairAdd_left_monotone_strict]
                              apply cutrank_goodRank; grind;
                              apply goodRank_pairAdd <;> apply cutrank_goodRank
                              simp [pairAdd_fst]; grind
  · calc
      cutrank μ' * cutrank ν * degwt (app α β μ' ν) <
      cutrank μ * cutrank ν * degwt (app α β μ' ν) := by
                            rw [mul_assoc, mul_assoc]
                            rwa [←pairAdd_left_monotone_strict]
                            apply cutrank_goodRank; simp [pairAdd_fst]; grind
      _ ≤ cutrank μ * cutrank ν := by apply pairAdd_right_smallerd;
                                      simp [pairAdd_fst]; grind; grind
      _ ≤ cutrank μ * cutrank ν * degwt (app α β μ ν) := by apply le_self_mul

lemma app2StepCutRank : ∀ α β π (μ : nkprf (impl α β)) ν ν',
  π = app _ _ μ ν → maxDeg ν = maxDeg π →
  oneStep _ ν ν' → cutrank ν' < cutrank ν →
  cutrank (app α β μ ν') < cutrank π := by
  intro α β π μ ν ν' eq A1 A2 A3; subst_vars
  have B : (cutrank μ).1 ≤ (cutrank ν).1 := by {
    simp [maxDeg, cutrank] at A1;
    by_cases (cutrank μ).1 ≤ (cutrank ν).1 <;> try assumption
    rw [A1]; simp [pairAdd_fst]
  }
  have C1 : degwt (app α β μ ν) = degwt (app α β μ ν') := by
                                      cases μ <;> simp [degwt]
  have C2 : (degwt (app α β μ ν)).1 ≤ (cutrank ν).1 := by {
    simp [maxDeg, cutrank] at A1; rw [A1]; simp [pairAdd_fst]
  }
  simp [cutrank, C1];
  calc
    cutrank μ * cutrank ν' * degwt (app α β μ ν') <
    cutrank μ * cutrank ν * degwt (app α β μ ν') := by
      rw [← pairAdd_left_monotone_strict];
      rwa [← pairAdd_right_monotone_strict]
      apply cutrank_goodRank;
      apply goodRank_pairAdd <;> apply cutrank_goodRank
      simp_all [pairAdd_fst]

lemma oneStepCutRank : ∀ φ (π π' : nkprf φ),
  oneStep _ π π' → cutrank π' < cutrank π := by
  intro φ π π' Hone
  induction Hone
  · apply raaCritCutRank <;> assumption
  · apply raaStepCutRank <;> assumption
  · apply absStepCutRank <;> assumption
  · apply appCritCutRank <;> assumption
  · apply app1StepCutRank <;> assumption
  · apply app2StepCutRank <;> assumption

lemma elimBotExists : ∀ φ (π : nkprf φ), ∃ π', elimBot π π' := by
  have X : ∀ d φ (π : nkprf φ), prfsize π < d → ∃ π', elimBot π π' := by {
  intro d; induction d
  · intros ; grind
  · rename_i n ihn; intro α π Hn; cases π
    · by_cases A : α = neg bot
      · subst_vars; exists abs bot bot (ax bot); apply elimBot.ax1_eb
      · exists ax α; apply elimBot.ax2_eb; exact A
    · rename_i μ;
      have A : ∃ μ', elimBot μ μ' := by apply ihn; simp [prfsize] at *; grind
      rcases A with ⟨μ', A⟩
      exists raa α μ'; apply elimBot.raa_eb; assumption
    · rename_i α β μ;
      have A : ∃ μ', elimBot μ μ' := by apply ihn; simp [prfsize] at *; grind
      rcases A with ⟨μ', A⟩
      exists abs α β μ'; apply elimBot.abs_eb; assumption
    · rename_i β ν μ
      by_cases A : lrof μ = prax ∧ α = bot ∧ β = bot
      · rcases A with ⟨A,A1,A2⟩; subst_vars
        cases μ <;> simp [lrof] at A; try grind
        clear A; by_cases B : lrof ν = prraa
        · cases ν <;> simp [lrof] at B
          clear B; rename_i μ
          have B : ∃ μ', elimBot μ μ' := by apply ihn; simp [prfsize] at *; grind
          rcases B with ⟨μ', B⟩
          exists μ'; apply elimBot.app_axraa_eb; grind
        · have C : ∃ ν', elimBot ν ν' := by apply ihn; simp [prfsize] at *; grind
          rcases C with ⟨ν', C⟩
          exists ν'; apply elimBot.app_ax_eb <;> grind
      · have B : ∃ μ', elimBot μ μ' := by apply ihn; simp [prfsize] at *; grind
        rcases B with ⟨μ', B⟩
        have C : ∃ ν', elimBot ν ν' := by apply ihn; simp [prfsize] at *; grind
        rcases C with ⟨ν', C⟩
        exists app β α μ' ν'; apply elimBot.app_eb <;> try grind
        by_cases D : lrof μ = prax <;> try grind
        simp [D] at A; simp [conc,neg]; grind
  }
  intro φ π; apply X (prfsize π + 1) φ π; grind

lemma elimNegExists : ∀ φ σ (π : nkprf σ), ∃ π', elimNeg φ π π' := by
  intro φ
  have X : ∀ d σ (π : nkprf σ), prfsize π < d → ∃ π', elimNeg φ π π' := by {
  intro d; induction d
  · intros ; grind
  · rename_i n ihn; intro σ π Hn; cases π
    · by_cases A : σ = neg (impl φ bot)
      · subst_vars;
        exists abs (neg φ) _ (app _ _ (ax (neg φ)) (ax φ));
        apply elimNeg.ax1_en
      · exists ax σ; apply elimNeg.ax2_en; exact A
    · rename_i μ;
      have A : ∃ μ', elimNeg φ μ μ' := by apply ihn; simp [prfsize] at *; grind
      rcases A with ⟨μ', A⟩
      exists raa σ μ'; apply elimNeg.raa_en; assumption
    · rename_i α β μ;
      have A : ∃ μ', elimNeg φ μ μ' := by apply ihn; simp [prfsize] at *; grind
      rcases A with ⟨μ', A⟩
      exists abs α β μ'; apply elimNeg.abs_en; assumption
    · rename_i β ν μ
      by_cases A : lrof μ = prax ∧ β = neg φ ∧ σ = bot
      · rcases A with ⟨A,A1,A2⟩; subst_vars
        cases μ <;> simp [lrof] at A; try grind
        clear A; by_cases B : lrof ν = prraa
        · cases ν <;> simp [lrof] at B
          clear B; rename_i μ
          have B : ∃ μ', elimNeg φ μ μ' := by apply ihn; simp [prfsize] at *; grind
          rcases B with ⟨μ', B⟩
          exists μ'; apply elimNeg.app_axraa_en; grind
        · have C : ∃ ν', elimNeg φ ν ν' := by apply ihn; simp [prfsize] at *; grind
          rcases C with ⟨ν', C⟩
          exists (app _ _ ν' (ax φ));
          apply elimNeg.app_ax_en <;> try grind
          assumption; assumption
      · have B : ∃ μ', elimNeg φ μ μ' := by apply ihn; simp [prfsize] at *; grind
        rcases B with ⟨μ', B⟩
        have C : ∃ ν', elimNeg φ ν ν' := by apply ihn; simp [prfsize] at *; grind
        rcases C with ⟨ν', C⟩
        exists app β σ μ' ν'; apply elimNeg.app_en <;> try grind
        by_cases D : lrof μ = prax <;> try grind
        simp [D] at A; simp [conc,neg] at *; grind
  }
  intro σ π; apply X (prfsize π + 1) σ π; grind

lemma elimAppExists : ∀ φ ψ υ σ (π : nkprf σ), ∃ π', elimApp φ ψ υ π π' := by
  have X : ∀ d φ ψ υ σ (π : nkprf σ), prfsize π < d → ∃ π', elimApp φ ψ υ π π' := by {
  intro d φ ψ υ; induction d
  · intros ; grind
  · rename_i n ihn; intro σ π Hn; cases π
    · by_cases A : σ = neg (impl φ  ψ)
      · subst_vars;
        exists abs (φ.impl ψ) _ (app _ _ (ax (neg ψ)) (app _ _ (ax (φ.impl ψ)) υ));
        apply elimApp.ax1_ea
      · exists ax σ; apply elimApp.ax2_ea; exact A
    · rename_i μ;
      have A : ∃ μ', elimApp φ ψ υ μ μ' := by apply ihn; simp [prfsize] at *; grind
      rcases A with ⟨μ', A⟩
      exists raa σ μ'; apply elimApp.raa_ea; assumption
    · rename_i α β μ;
      have A : ∃ μ', elimApp φ ψ υ μ μ' := by apply ihn; simp [prfsize] at *; grind
      rcases A with ⟨μ', A⟩
      exists abs α β μ'; apply elimApp.abs_ea; assumption
    · rename_i β ν μ
      by_cases A : lrof μ = prax ∧ β = φ.impl ψ ∧ σ = bot
      · rcases A with ⟨A,A1,A2⟩; subst_vars
        cases μ <;> simp [lrof] at A; try grind
        clear A; by_cases B : lrof ν = prraa
        · cases ν <;> simp [lrof] at B
          clear B; rename_i μ
          have B : ∃ μ', elimApp φ ψ υ μ μ' := by apply ihn; simp [prfsize] at *; grind
          rcases B with ⟨μ', B⟩
          exists μ'; apply elimApp.app_axraa_ea; grind
        · have C : ∃ ν', elimApp φ ψ υ ν ν' := by apply ihn; simp [prfsize] at *; grind
          rcases C with ⟨ν', C⟩
          exists (app _ _ (ax (neg ψ)) (app _ _ ν' υ));
          apply elimApp.app_ax_ea <;> grind
      · have B : ∃ μ', elimApp φ ψ υ μ μ' := by apply ihn; simp [prfsize] at *; grind
        rcases B with ⟨μ', B⟩
        have C : ∃ ν', elimApp φ ψ υ ν ν' := by apply ihn; simp [prfsize] at *; grind
        rcases C with ⟨ν', C⟩
        exists app β σ μ' ν'; apply elimApp.app_ea <;> try grind
        by_cases D : lrof μ = prax <;> try grind
        simp [D] at A; simp [conc,neg]; grind
  }
  intro φ ψ υ σ π; apply X (prfsize π + 1) φ ψ υ σ π; grind

lemma graftExists : ∀ ψ (ρ : nkprf ψ) φ (π : nkprf φ), ∃ π', graft ρ π π' := by
  intro ψ ρ φ π; induction π
  · rename_i α; by_cases A : α = ψ
    · subst_vars; exists ρ; apply graft.axgraft_same
    · exists (ax α); apply graft.axgraft_diff; grind
  · rename_i α μ ihμ; rcases ihμ with ⟨μ', ihμ⟩
    exists (raa α μ'); apply graft.raagraft; assumption
  · rename_i α β μ ihμ; rcases ihμ with ⟨μ', ihμ⟩
    exists (abs α β μ'); apply graft.absgraft; assumption
  · rename_i α β μ ν ihμ ihν;
    rcases ihμ with ⟨μ', ihμ⟩; rcases ihν with ⟨ν',ihν⟩
    exists (app α β μ' ν'); apply graft.appgraft <;> assumption

lemma raaCritExists : ∀ α π μ, π = raa α μ →
  maxDeg μ < maxDeg π → exists ϖ, contract π ϖ := by
  intro α π μ eq A; subst_vars
  cases B : α
  · subst_vars; rcases elimBotExists _ μ with ⟨μ',C⟩;
    exists μ'; apply contract.raaBotContract; assumption
  · subst_vars; simp [maxDeg, cutrank, pairAdd_fst, degwt] at A
  · rename_i β γ; cases C : γ
    · subst_vars; rcases elimNegExists β _ μ with ⟨μ',C⟩
      exists abs β bot μ'; apply contract.raaNegContract; assumption
    · subst_vars; simp [maxDeg, cutrank, pairAdd_fst, degwt] at A
    · subst_vars; simp [maxDeg, cutrank, pairAdd_fst, degwt] at A

lemma raaCritCondition : ∀ α μ π, π = raa α μ →
  maxDeg μ ≠ maxDeg π → maxDeg μ < maxDeg π := by
  intro α μ π eq A
  have B : maxDeg μ ≤ maxDeg π := by
    apply maxDeg_sp; simp [eq, subproofs]; right; simp [self_sp]
  grind

lemma appCritExists : ∀ α β π μ ν, π = app α β μ ν →
  maxDeg μ < maxDeg π → maxDeg ν < maxDeg π → exists ϖ, contract π ϖ := by
  intro α β π μ ν eq A B; subst_vars
  cases μ
  · simp [maxDeg, cutrank, degwt, pairAdd_fst] at B
  · rename_i μ; rcases elimAppExists α β ν _ μ with ⟨μ',C⟩;
    exists (raa β μ'); apply contract.appRaaContract; assumption
  · rename_i μ; set G := graftExists _ ν _ μ;
    rcases G with ⟨μ', G⟩;
    exists μ'; apply contract.appAbsContract; assumption
  · rename_i γ χ ρ
    have X : maxDeg (app α β (app γ (α.impl β) ρ χ) ν) =
        max (maxDeg ν) (maxDeg (app γ (α.impl β) ρ χ)) := by
        simp [maxDeg,cutrank,pairAdd_fst,degwt]; grind
    have Y : maxDeg ν ≤ maxDeg (app γ (α.impl β) ρ χ) := by grind
    grind

lemma app1StepCondition : ∀ α β μ ν π, π = app α β μ ν →
  maxDeg ν ≠ maxDeg π → maxDeg ν < maxDeg π := by
  intro α β μ ν π eq A
  have B : maxDeg ν ≤ maxDeg π := by
    apply maxDeg_sp; simp [eq, subproofs]; right; simp [self_sp]
  grind

lemma appCritCondition : ∀ α β μ ν π, π = app α β μ ν →
  maxDeg ν ≠ maxDeg π → maxDeg μ ≠ maxDeg π →
  degree π = maxDeg π ∧ maxDeg μ < maxDeg π := by
  intro α β μ ν π eq A B
  have C : maxDeg ν < maxDeg π := by apply app1StepCondition <;> assumption
  have D : maxDeg μ ≤ maxDeg π := by
    apply maxDeg_sp; simp [eq, subproofs]; left; right; simp [self_sp]
  have E : degree π ≤ maxDeg π := by apply deg_le_maxDeg
  by_cases F : degree π < maxDeg π
  · simp [eq, degree, maxDeg, cutrank, pairAdd_fst] at F
    simp [eq, maxDeg, cutrank, pairAdd_fst] at C
    exfalso; apply B; simp [eq, maxDeg, cutrank, pairAdd_fst]
    rcases C with C | C <;> rcases F with F | F <;> grind
  · constructor <;> grind

lemma oneStepExists : ∀ φ (π : nkprf φ),
  maxDeg π > 0 → ∃ π', oneStep _ π π' := by
  intro φ π
  induction π <;> clear φ <;> intro Hmd
  · -- ax
    rename_i α; simp [maxDeg, cutrank, degwt] at Hmd
  · -- raa
    rename_i α μ ihμ
    by_cases B0 : maxDeg μ = maxDeg (raa α μ)
    · rw [←B0] at Hmd; rcases ihμ Hmd with ⟨μ', Hstep⟩
      exists (raa α μ'); apply oneStep.raaStep
      rfl; grind; grind
    · have B1 : maxDeg μ < maxDeg (raa α μ) := by
        apply raaCritCondition; rfl; grind
      have B2 : ∃ ϖ, contract (raa α μ) ϖ := by
        apply raaCritExists; rfl; exact B1
      rcases B2 with ⟨ϖ, cont⟩
      exists ϖ; apply oneStep.raaCrit; rfl; exact cont; assumption
  · -- abs
    rename_i α β μ ihμ
    have B0 : maxDeg μ = maxDeg (abs α β μ) := by simp [maxDeg, cutrank]
    rcases ihμ Hmd with ⟨μ', step⟩
    exists (abs α β μ'); apply oneStep.absStep
    rfl; grind; grind
  · -- app
    rename_i α β μ ν ihμ ihν
    by_cases B0 : maxDeg ν = maxDeg (app α β μ ν)
    · rw [←B0] at Hmd; rcases ihν Hmd with ⟨ν', step⟩
      exists (app α β μ ν'); apply oneStep.app2Step
      rfl; assumption; assumption
    · have B1 : maxDeg ν < maxDeg (app α β μ ν) := by
        apply app1StepCondition; rfl; grind
      by_cases B2 : maxDeg μ = maxDeg (app α β μ ν)
      · rw [←B2] at Hmd; rcases ihμ Hmd with ⟨μ', step⟩
        exists (app α β μ' ν); apply oneStep.app1Step
        rfl; grind; grind; grind
      · have B3 : maxDeg μ < maxDeg (app α β μ ν) := by
          apply And.right; apply appCritCondition; rfl; grind; grind
        have B4 : degree (app α β μ ν) = maxDeg (app α β μ ν) := by
          simp [degree, maxDeg, cutrank, pairAdd_fst] at *;
          grind
        have cont : ∃ ϖ, contract (app α β μ ν) ϖ := by
            apply appCritExists; rfl; grind; grind
        rcases cont with ⟨ϖ, cont⟩; exists ϖ; apply oneStep.appCrit
        rfl; assumption; grind; grind; grind

lemma cr_wf {φ : propform} : WellFounded
  (fun (ϖ π : nkprf φ) ↦ cutrank ϖ < cutrank π) := by
  exact InvImage.wf cutrank (WellFoundedRelation.wf)

theorem normalization : ∀ φ (π : nkprf φ), ∃ (ϖ : nkprf φ),
  isNormal ϖ ∧ hypos ϖ ⊆ hypos π ∧ conc ϖ = conc π := by
  intro φ υ
  apply WellFounded.induction (cr_wf)
    (C := fun π : nkprf φ => ∃ (ϖ : nkprf φ),
        isNormal ϖ ∧ hypos ϖ ⊆ hypos π ∧ conc ϖ = conc π)
  clear υ; intro π
  by_cases d : isNormal π
  · intros; exists π
  · have e : maxDeg π > 0  := by {
      rw [normal_cutrank] at d
      have e : ¬maxDeg π = 0 := by
        simp [maxDeg]; intro A; apply d;
        rcases cutrank_goodRank _ π with f | f
        · ext <;> grind
        · grind
      grind
    }
    have g : ∃ χ, oneStep _ π χ := by {
      exact oneStepExists _ π e
    }
    rcases g with ⟨χ, g⟩
    let f := oneStepConcAss _ π χ g
    rcases f with ⟨f1, f2⟩
    let e := oneStepCutRank _ π χ g
    intro ih; apply ih χ at e
    rcases e with ⟨ϖ, e1, e2, e3⟩
    exists ϖ; grind

end nkNorm
