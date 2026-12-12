module

public import NatDed.nkLite
public import NatDed.Rank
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

namespace subform
open Rank
open nk
open nk.propform
open nk.nkprf
open nk.proofrule
open nkNorm

inductive isNeutral : {φ : propform} → nkprf φ → Prop where
| axNeut : ∀ α π, π = ax α → isNeutral π
| appNeut : ∀ α β μ ν π, π = app α β μ ν → isNormal π → isNeutral π

lemma neutral_normal : ∀ φ (π : nkprf φ), isNeutral π → isNormal π := by
  intro φ π Hneut; cases Hneut <;> subst_vars <;> try grind
  apply isNormal.axNorm; rfl

lemma normal_sp : ∀ φ ψ (π : nkprf φ) (π' : nkprf ψ),
  ⟨ψ, π'⟩ ∈ subproofs π → isNormal π → isNormal π' := by
  unhygienic
  intro φ ψ π π' Hsp Hnorm; induction Hnorm <;>
    subst_vars <;> simp [subproofs] at Hsp <;> try grind
  · cases Hsp; apply isNormal.axNorm; rfl
  · cases Hsp <;> try grind
    cases h; by_cases  ψ = bot
    subst_vars; exfalso; apply a_2; apply isCut.raaBot
    apply isNormal.raaNorm; rfl; grind; grind
  · cases Hsp <;> try grind
    cases h; apply isNormal.absNorm; rfl; grind
  · cases Hsp <;> try grind
    cases h <;> try grind
    cases h_1; apply isNormal.appNorm; rfl; grind; grind; grind

lemma raaNormal_msp : ∀ α μ, isNormal (raa α μ) → isNeutral μ := by
  intro α μ Hnorm; cases Hnorm <;> try grind
  rename_i ν A B C; cases B
  by_cases X:  α = bot
  · subst_vars; exfalso; apply C; apply isCut.raaBot
  · clear X; cases μ
    · apply isNeutral.axNeut; rfl
    · exfalso; cases A <;> try grind
      rename_i D; apply D; apply isCut.raaBot
    · apply isNeutral.appNeut; rfl; assumption

lemma appNormal_msp : ∀ α β μ ν, isNormal (app α β μ ν) → isNeutral μ := by
  intro α β μ ν Hnorm; cases Hnorm <;> try grind
  rename_i σ υ A ρ B C D; cases C
  cases μ
  · apply isNeutral.axNeut; rfl
  · exfalso; apply D; apply isCut.appRaa
  · exfalso; apply D; apply isCut.appAbs
  · apply isNeutral.appNeut; rfl; assumption

def bar : propform → propform
  | impl α bot => α
  | α => impl α bot

def cl : propform → Set propform
| .bot => {bot, bar bot}
| .letter n => {bot, bar bot, letter n, bar (letter n)}
| .impl α β => {impl α β, bar (impl α β)} ∪ cl α ∪ cl β

lemma self_cl : ∀ α, α ∈ cl α := by
  intro α; cases α <;> simp [cl]

lemma bot_cl : ∀ α, bot ∈ cl α := by
  intro α; induction α <;> simp [cl]; grind

lemma barbot_cl : ∀ α, bot.impl bot ∈ cl α := by
  intro α; induction α <;> simp [cl, bar]; grind

lemma cl_neg : ∀ α μ, isNormal (raa α μ) → cl (neg α) = cl α := by
  intro α μ Hnorm; cases Hnorm <;> try grind
  rename_i ν G eq F; cases eq
  have X : ∀ β, α ≠ impl β bot := by
    intro β Y; subst_vars;
    set F' := isCut.raaNeg β μ; exact F F'
  cases α <;> simp [neg, cl, bar] <;> try grind
  rename_i γ δ; simp [bot_cl, barbot_cl]; grind

def CL (X : Set propform) : Set propform := {α | ∃ φ ∈ X, α ∈ cl φ}

lemma cl_trans : ∀ θ ψ φ : propform, θ ∈ cl ψ → ψ ∈ cl φ → θ ∈ cl φ := by
    intro θ ψ φ; induction φ generalizing ψ
    · simp [cl]; intro f g; simp [bar] at *;
      rcases g with g | g <;> subst_vars <;> simp [cl, bar] at * <;> grind
    · simp [cl]; intro f g; simp [bar] at *;
      rcases g with g | g | g | g <;> subst_vars <;>
        simp [cl,bar] at * <;> grind
    · rename_i α β ihα ihβ; intro A;
      set Hα := ihα _ A; set Hβ := ihβ _ A;
      intro F; simp [cl] at F
      rcases F with (((F | F | F | F) | F) | F) <;> subst_vars
      · simp [cl, bar] at A; simp [cl, bar]; grind
      · by_cases B : β = bot
        · subst_vars
          simp [bar] at A; simp [cl]; simp [bar]; grind
        · simp [bar, B, cl] at A
          rcases A with A | A | A <;> subst_vars
          · simp [bot_cl]
          · simp [barbot_cl]
          · simp [cl, bar, B]; grind
      · simp [cl]; grind
      · simp [cl]; grind

lemma CL_cong : ∀ X Y : Set propform, X ⊆ Y → CL X ⊆ CL Y := by
    intro X Y hss
    simp [CL]; intro a x xinX aincl
    exists x; grind

lemma formsin_normal : ∀ φ (π : nkprf φ),
  (isNormal π → formsin π ⊆ CL (hypos π ∪ {conc π})) ∧
  (isNeutral π → formsin π ⊆ CL (hypos π)) := by
  intro φ π
  induction π
  · -- ax
    constructor <;> intro H <;> simp [formsin, conc, hypos, CL, self_cl]
  · -- raa
    rename_i α μ ihμ
    constructor
    · intro Hnorm x H; simp [formsin] at H; rcases H with H | H
      · simp [H, CL, conc, self_cl]
      · apply ihμ.2 (raaNormal_msp _ _ Hnorm) at H
        simp [CL, hypos, conc]; simp [CL] at H;
        rcases H with ⟨φ, H1, H2⟩
        by_cases A : φ = neg α
        · subst_vars; rw [cl_neg α μ] at H2 <;> grind
        · right; exists φ
    · intro H; cases H <;> grind
  · -- abs
    rename_i α β μ ihμ
    constructor
    · intro Hnorm x H; simp [formsin] at H; rcases H with H | H
      · simp [H, CL, conc, self_cl]
      · apply ihμ.1 at H
        · simp [CL, conc] at H; simp [CL]; rcases H with H | ⟨σ, H⟩
          · simp [conc, cl, H]
          · simp [hypos]
            by_cases G : x ∈ cl α
            · simp [conc, cl, G]
            · right; exists σ; simp [H]; intro C; subst_vars; grind
        · apply normal_sp _ _ (abs α β μ);
          simp [subproofs]; right; simp [self_sp]; assumption
    · intro H; cases H <;> grind
  · -- app
    rename_i α β μ ν ihμ ihν
    have A :  isNormal (app α β μ ν) →
          formsin (app α β μ ν) ⊆ CL (hypos (app α β μ ν)) := by {
      intro Hnorm x H;
      have F : α.impl β ∈ CL (hypos μ) := by {
        have F : α.impl β ∈ formsin μ := by apply conc_in_forms
        apply ihμ.2 (appNormal_msp _ _ _ _ Hnorm) at F; assumption
      }
      simp [formsin] at H; rcases H with (H | H) | H
      · simp [H, CL, hypos]; simp [CL] at F; rcases F with ⟨τ, ⟨F1,F2⟩⟩
        exists τ; simp [F1]; apply cl_trans (ψ := α.impl β)
        simp [cl, self_cl]; exact F2
      · apply ihμ.1 at H
        · simp [CL, conc] at H; simp [CL]; rcases H with H | ⟨σ, ⟨H1,H2⟩⟩
          · simp [CL] at F; rcases F with ⟨τ,⟨F1,F2⟩⟩
            set X := cl_trans _ _ _ H F2;
            exists τ; simp [X]; simp [hypos, F1]
          · exists σ; simp [H2]; simp [hypos,H1]
        · cases Hnorm <;> grind
      · apply ihν.1 at H
        · simp [CL, conc] at H; simp [CL]; rcases H with H | ⟨σ, ⟨H1,H2⟩⟩
          · simp [CL] at F; rcases F with ⟨τ,⟨F1,F2⟩⟩
            have X : x ∈ cl τ := by {
              apply cl_trans (ψ := α.impl β);
              apply cl_trans; exact H; simp [cl, self_cl]; exact F2
            }
            exists τ; simp [X]; simp [hypos, F1]
          · exists σ; simp [H2]; simp [hypos,H1]
        · cases Hnorm <;> grind
    }
    constructor
    · intro H x G; apply A H at G; simp [CL]; simp [CL] at G; simp [G]
    · intro H; apply A; apply neutral_normal; assumption

theorem subformula : ∀ φ (π : nkprf φ), ∃ (ϖ : nkprf φ),
  hypos ϖ ⊆ hypos π ∧ conc ϖ = conc π
      ∧ formsin ϖ ⊆ CL (hypos ϖ ∪ {conc ϖ}) := by
  intro φ π
  let h := normalization _ π
  rcases h with ⟨ϖ, h1, h2, h3⟩
  exists ϖ; simp [h2, h3]; apply (formsin_normal _ ϖ).1 at h1
  rw [← h3]; simp at h1; assumption

end subform
