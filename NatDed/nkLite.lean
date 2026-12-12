module

public import Mathlib

/-!
# Natural deduction in NK, with only implies and bottom.
This file formalises the natural deduction system NK for classical
propositional logic.
-/

@[expose] public section

set_option linter.style.setOption false
set_option linter.flexible false
set_option linter.style.whitespace false
set_option linter.unusedVariables false
set_option linter.style.lambdaSyntax false
set_option linter.style.longLine false
set_option linter.style.multiGoal false

namespace nk
-- Syntax of classical propositional logic

inductive propform where
| bot : propform
| letter : ℕ → propform
| impl : propform → propform → propform
deriving Repr, DecidableEq

def neg (α : propform) : propform := .impl α .bot

open propform

def sz : propform → ℕ
| .bot => 1
| .letter _ => 1
| .impl α β => sz α + sz β + 1

lemma sz_gt_0 : ∀ α, sz α > 0 := by
  intro α; cases α <;> simp [sz]

def sf : propform → Set propform
| .bot => {bot}
| .letter n => {letter n}
| .impl α β => {impl α β} ∪ sf α ∪ sf β

lemma self_sf : ∀ α, α ∈ sf α := by
  intro α; cases α <;> simp [sf]

def SF (X: Set propform) : Set propform := {α | ∃ φ ∈ X, α ∈ sf φ}

lemma sf_trans : ∀ θ ψ φ : propform, θ ∈ sf ψ → ψ ∈ sf φ → θ ∈ sf φ := by
    intro θ ψ φ; induction φ generalizing ψ
    · simp [sf]; intro f g; subst_vars; rfl
    · simp [sf]; intro f g; subst_vars; rfl
    · rename_i α β ihα ihβ; simp [sf]
      rintro f ((g|g)|g)
      · subst_vars; simp [sf] at f; assumption
      · left; right; apply ihα ψ f g
      · right; apply ihβ ψ f g

lemma SF_cong : ∀ X Y : Set propform, X ⊆ Y → SF X ⊆ SF Y := by
    intro X Y hss
    simp [SF]; intro a x xinX ainsf
    exists x; grind

-- Defining Natural Deduction proofs for classical propositional logic
-- The System NK

inductive nkprf : propform → Type
| ax :  ∀ α, nkprf α
| raa : ∀ α , nkprf bot → nkprf α
| abs : ∀ α β, nkprf β → nkprf (impl α β)
| app: ∀ α β, nkprf (impl α β) → nkprf α → nkprf β
deriving Repr, DecidableEq

def hypos {α : propform} : (π: nkprf α) → Set propform
| .ax β =>  {β}
| .raa α μ => hypos μ \ {neg α}
| .abs α _ μ =>  hypos μ \ {α}
| .app _ _ μ ν => hypos μ ∪ hypos ν

def conc {α : propform} (π: nkprf α) : propform := α

def NKPrf := Σ (α : propform), nkprf α

def Conc (prf: NKPrf) : propform := prf.1

def Hypos (prf: NKPrf) : Set propform := hypos prf.2

inductive proofrule where
| prax
| prraa
| prabs
| prapp
deriving Repr , DecidableEq

open nkprf
open proofrule

def lrof {α} (π : nkprf α) : proofrule :=
match π with
| .ax _ =>  prax
| .raa _ _ => prraa
| .abs _ _ _ =>  prabs
| .app _ _ _ _ => prapp

def formsin {α} (π: nkprf α) : Set propform :=
  match π with
  | .ax α => {α}
  | .raa α μ => {α} ∪ formsin μ
  | .abs α β μ =>  {impl α β} ∪ formsin μ
  | .app _ β μ ν => {β} ∪ formsin μ ∪ formsin ν

lemma conc_in_forms : ∀ φ (π : nkprf φ), φ ∈ formsin π := by
    intro φ π; induction  π <;> simp [formsin]

def prfsize {α} (π: nkprf α) : ℕ :=
  match π with
  | .ax _ => 1
  | .raa _ μ => 1 + prfsize μ
  | .abs _ _ μ =>  1 + prfsize μ
  | .app _ _ μ ν => 1 + prfsize μ + prfsize ν

lemma prfsize_gt_0 : ∀ φ (π : nkprf φ), prfsize π > 0 := by
  intro φ π; cases π <;> simp [prfsize]

def subproofs {α} (π: nkprf α) : Set NKPrf :=
  match π with
  | .ax _ => {⟨_,π⟩}
  | .raa _ μ => {⟨_, π⟩} ∪ subproofs μ
  | .abs _ _ μ =>  {⟨_, π⟩} ∪ subproofs μ
  | .app _ _ μ ν => {⟨_, π⟩} ∪ subproofs μ ∪ subproofs ν

@[simp]
lemma self_sp : ∀ φ (π : nkprf φ), ⟨φ,π⟩ ∈ subproofs π := by
  intro φ π; rcases π <;> simp [subproofs] <;> grind

lemma sp_trans : ∀ φ ψ θ (π : nkprf φ) (ϖ : nkprf ψ) (υ : nkprf θ),
  ⟨ψ, ϖ⟩ ∈ subproofs π → ⟨θ, υ⟩ ∈ subproofs ϖ →
  ⟨θ, υ⟩ ∈ subproofs π := by
  intro φ ψ θ π ϖ υ
  induction π generalizing ψ ϖ <;>
    intro fsp gsp <;> simp [subproofs] at *
  · cases fsp; simp [subproofs] at *; assumption
  · rename_i α μ ihμ
    rcases fsp with fsp | fsp
    · cases fsp; simp [subproofs] at *; assumption
    · right; apply ihμ; exact fsp; exact gsp
  · rename_i α β μ ihμ
    rcases fsp with fsp | fsp
    · cases fsp; simp [subproofs] at *; assumption
    · right; apply ihμ; exact fsp; exact gsp
  · rename_i α β μ ν ihμ ihν
    rcases fsp with (fsp | fsp) | fsp
    · cases fsp; simp [subproofs] at *; assumption
    · left; right; apply ihμ; exact fsp; exact gsp
    · right; apply ihν; exact fsp; exact gsp

def Deducible (X : Set propform) (α : propform) : Prop :=
  ∃ (π: nkprf α), hypos π ⊆ X

def Provable (α : propform) : Prop := Deducible ∅ α

theorem ex1 : ∀ (α β : propform),
  Provable (impl α (impl (impl α β) β)) := by
  intro α β
  exists (abs _ _ (abs _ _ (app _ _ (ax (impl α β)) (ax α))))
  simp [hypos]; grind

end nk
