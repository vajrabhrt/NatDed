module

public import Mathlib

/-!
# Natural deduction in NK
This file formalises the natural deduction system NK for classical
propositional logic.
-/

@[expose] public section

set_option linter.privateModule false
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
| conj : propform → propform → propform
| disj : propform → propform → propform
deriving Repr, DecidableEq

def neg (α : propform) : propform := .impl α .bot

open propform

def sz : propform → ℕ
| .bot => 1
| .letter _ => 1
| .impl α β => sz α + sz β + 1
| .conj α β => sz α + sz β + 1
| .disj α β => sz α + sz β + 1

lemma sz_gt_0 : ∀ α, sz α > 0 := by
  intro α; cases α <;> simp [sz]

-- Defining Natural Deduction proofs for classical propositional logic
-- The System NK (this is restricted,
-- in that the `case` rule always has conclusion `bot`)

inductive nkprf : propform → Type
| ax :  ∀ α, nkprf α
| raa : ∀ α , nkprf bot → nkprf α
| abs : ∀ α β, nkprf β → nkprf (impl α β)
| app: ∀ α β, nkprf (impl α β) → nkprf α → nkprf β
| pair : ∀ α β, nkprf α → nkprf β → nkprf (conj α β)
| fst : ∀ α β, nkprf (conj α β) → nkprf α
| snd : ∀ α β, nkprf (conj α β) → nkprf β
| left : ∀ α β, nkprf α → nkprf (disj α β)
| right : ∀ α β, nkprf β → nkprf (disj α β)
| case : ∀ α β, nkprf (disj α β) → nkprf bot → nkprf bot → nkprf bot
deriving Repr, DecidableEq

def hypos {α : propform} : (π: nkprf α) → Set propform
| .ax β =>  {β}
| .raa α μ => hypos μ \ {neg α}
| .abs α _ μ =>  hypos μ \ {α}
| .app _ _ μ ν => hypos μ ∪ hypos ν
| .pair _ _ μ ν => hypos μ ∪ hypos ν
| .fst _ _ μ =>  hypos μ
| .snd _ _ μ =>  hypos μ
| .left _ _ μ => hypos μ
| .right _ _ μ => hypos μ
| .case α β χ μ ν => hypos χ ∪ (hypos μ \ {α}) ∪ (hypos ν \ {β})

def conc {α : propform} (π: nkprf α) : propform := α

def NKPrf := Σ (α : propform), nkprf α

def Conc (prf: NKPrf) : propform := prf.1

def Hypos (prf: NKPrf) : Set propform := hypos prf.2

inductive proofrule where
| prax
| prraa
| prabs
| prapp
| prpair
| prfst
| prsnd
| prleft
| prright
| prcase
deriving Repr , DecidableEq

open nkprf
open proofrule

def lrof {α} (π : nkprf α) : proofrule :=
match π with
| .ax _ =>  prax
| .raa _ _ => prraa
| .abs _ _ _ =>  prabs
| .app _ _ _ _ => prapp
| .pair _ _ _ _ => prpair
| .fst _ _ _ =>  prfst
| .snd _ _ _ =>  prsnd
| .left _ _ _ => prleft
| .right _ _ _ => prright
| .case _ _ _ _ _ => prcase

def formsin {α} (π: nkprf α) : Set propform :=
  match π with
  | .ax α => {α}
  | .raa α μ => {α} ∪ formsin μ
  | .abs α β μ =>  {impl α β} ∪ formsin μ
  | .app _ β μ ν => {β} ∪ formsin μ ∪ formsin ν
  | .pair α β μ ν => {conj α β} ∪ formsin μ  ∪ formsin ν
  | .fst α _ μ =>  {α} ∪ formsin μ
  | .snd _ β μ =>  {β} ∪ formsin μ
  | .left α β μ => {disj α β} ∪ formsin μ
  | .right α β μ => {disj α β} ∪ formsin μ
  | .case _ _ χ μ ν => formsin χ ∪ formsin μ ∪ formsin ν

lemma conc_in_forms : ∀ φ (π : nkprf φ), φ ∈ formsin π := by
    intro φ π; induction  π <;> simp [formsin]; grind

def prfsize {α} (π: nkprf α) : ℕ :=
  match π with
  | .ax _ => 1
  | .raa _ μ => 1 + prfsize μ
  | .abs _ _ μ =>  1 + prfsize μ
  | .app _ _ μ ν => 1 + prfsize μ + prfsize ν
  | .pair _ _ μ ν => 1 + prfsize μ + prfsize ν
  | .fst _ _ μ =>  1 + prfsize μ
  | .snd _ _ μ =>  1 + prfsize μ
  | .left _ _ μ => 1 + prfsize μ
  | .right _ _ μ => 1 + prfsize μ
  | .case α β χ μ ν => 1 + prfsize χ + prfsize μ + prfsize ν

lemma prfsize_gt_0 : ∀ φ (π : nkprf φ), prfsize π > 0 := by
  intro φ π; cases π <;> simp [prfsize]

def subproofs {α} (π: nkprf α) : Set NKPrf :=
  match π with
  | .ax _ => {⟨_,π⟩}
  | .raa _ μ => {⟨_, π⟩} ∪ subproofs μ
  | .abs _ _ μ =>  {⟨_, π⟩} ∪ subproofs μ
  | .app _ _ μ ν => {⟨_, π⟩} ∪ subproofs μ ∪ subproofs ν
  | .pair _ _ μ ν => {⟨_, π⟩} ∪ subproofs μ  ∪ subproofs ν
  | .fst _ _ μ =>  {⟨_, π⟩} ∪ subproofs μ
  | .snd _ _ μ =>  {⟨_, π⟩} ∪ subproofs μ
  | .left _ _ μ => {⟨_, π⟩} ∪ subproofs μ
  | .right _ _ μ => {⟨_, π⟩} ∪ subproofs μ
  | .case α β χ μ ν => {⟨_, π⟩} ∪ subproofs χ ∪ subproofs μ ∪ subproofs ν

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
  · rename_i α β μ ν ihμ ihν
    rcases fsp with (fsp | fsp) | fsp
    · cases fsp; simp [subproofs] at *; assumption
    · left; right; apply ihμ; exact fsp; exact gsp
    · right; apply ihν; exact fsp; exact gsp
  · rename_i α β μ ihμ
    rcases fsp with fsp | fsp
    · cases fsp; simp [subproofs] at *; assumption
    · right; apply ihμ; exact fsp; exact gsp
  · rename_i α β μ ihμ
    rcases fsp with fsp | fsp
    · cases fsp; simp [subproofs] at *; assumption
    · right; apply ihμ; exact fsp; exact gsp
  · rename_i α β μ ihμ
    rcases fsp with fsp | fsp
    · cases fsp; simp [subproofs] at *; assumption
    · right; apply ihμ; exact fsp; exact gsp
  · rename_i α β μ ihμ
    rcases fsp with fsp | fsp
    · cases fsp; simp [subproofs] at *; assumption
    · right; apply ihμ; exact fsp; exact gsp
  · rename_i α β χ μ ν ihχ ihμ ihν
    rcases fsp with ((fsp | fsp) | fsp) | fsp
    · cases fsp; simp [subproofs] at *; assumption
    · left; left; right; apply ihχ; exact fsp; exact gsp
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

theorem ex2 : ∀ (α : propform),
  Provable (neg (neg (disj α (neg α)))) := by
  intro α
  exists (abs _ _
            (app _ _ (ax (neg (disj α (neg α))))
                (right _ _ (abs _ _
                              (app _ _ (ax (neg (disj α (neg α))))
                                  (left _ _ (ax α))
                              )
                            )
                )
            )
          )
  simp [hypos, neg]

end nk


namespace classical
-- Syntax of classical propositional logic

open nk
open propform
open nkprf

-- nkxprf has arbitrary conclusion for the case rule

inductive nkxprf : propform → Type
| ax :  ∀ α, nkxprf α
| raa : ∀ α , nkxprf bot → nkxprf α
| abs : ∀ α β, nkxprf β → nkxprf (impl α β)
| app: ∀ α β, nkxprf (impl α β) → nkxprf α → nkxprf β
| pair : ∀ α β, nkxprf α → nkxprf β → nkxprf (conj α β)
| fst : ∀ α β, nkxprf (conj α β) → nkxprf α
| snd : ∀ α β, nkxprf (conj α β) → nkxprf β
| left : ∀ α β, nkxprf α → nkxprf (disj α β)
| right : ∀ α β, nkxprf β → nkxprf (disj α β)
| case : ∀ α β δ, nkxprf (disj α β) → nkxprf δ → nkxprf δ → nkxprf δ
deriving Repr, DecidableEq

def xHypos {α : propform} : (π: nkxprf α) → Set propform
| .ax β =>  {β}
| .raa α μ => xHypos μ \ {neg α}
| .abs α _ μ =>  xHypos μ \ {α}
| .app _ _ μ ν => xHypos μ ∪ xHypos ν
| .pair _ _ μ ν => xHypos μ ∪ xHypos ν
| .fst _ _ μ =>  xHypos μ
| .snd _ _ μ =>  xHypos μ
| .left _ _ μ => xHypos μ
| .right _ _ μ => xHypos μ
| .case α β δ χ μ ν => xHypos χ ∪ (xHypos μ \ {α}) ∪ (xHypos ν \ {β})

def xConc {α : propform} (π: nkxprf α) : propform := α

def xFormsIn {α} (π: nkxprf α) : Set propform :=
  match π with
  | .ax α => {α}
  | .raa α μ => {α} ∪ xFormsIn μ
  | .abs α β μ =>  {impl α β} ∪ xFormsIn μ
  | .app _ β μ ν => {β} ∪ xFormsIn μ ∪ xFormsIn ν
  | .pair α β μ ν => {conj α β} ∪ xFormsIn μ  ∪ xFormsIn ν
  | .fst α _ μ =>  {α} ∪ xFormsIn μ
  | .snd _ β μ =>  {β} ∪ xFormsIn μ
  | .left α β μ => {disj α β} ∪ xFormsIn μ
  | .right α β μ => {disj α β} ∪ xFormsIn μ
  | .case _ _ _ χ μ ν => xFormsIn χ ∪ xFormsIn μ ∪ xFormsIn ν

def xDeducible (X : Set propform) (α : propform) : Prop :=
  ∃ (π: nkxprf α), xHypos π ⊆ X

def xProvable (α : propform) : Prop := xDeducible ∅ α

def sanitize {α : propform} : nkxprf α → nkprf α
| .ax α =>  .ax α
| .raa α μ => .raa α (sanitize μ)
| .abs α β μ =>  .abs α β (sanitize μ)
| .app α β μ ν => .app α β (sanitize μ) (sanitize ν)
| .pair α β μ ν => .pair α β (sanitize μ) (sanitize ν)
| .fst α β μ  => .fst α β (sanitize μ)
| .snd α β μ => .snd α β (sanitize μ)
| .left α β μ => .left α β (sanitize μ)
| .right α β μ => .right α β (sanitize μ)
| .case α β δ χ μ ν => .raa δ
        (.case α β (sanitize χ) (.app _ _ (.ax (neg δ)) (sanitize μ))
                                (.app _ _ (.ax (neg δ)) (sanitize ν))
        )

lemma sanitizeAssConc : ∀ (α : propform) (π : nkxprf α),
  hypos (sanitize π) ⊆ xHypos π ∧ conc (sanitize π) = xConc π := by
  intro α π; constructor
  · induction π <;> clear α
    · rename_i α; simp [sanitize, hypos, xHypos]
    · rename_i α μ ih; simp [sanitize, hypos, xHypos]; grind
    · rename_i α β μ ih; simp [sanitize, hypos, xHypos]; grind
    · rename_i α β μ ν ih1 ih2; simp [sanitize, hypos, xHypos]; grind
    · rename_i α β μ ν ih1 ih2; simp [sanitize, hypos, xHypos]; grind
    · rename_i α β μ ih; simp [sanitize, hypos, xHypos, ih]
    · rename_i α β μ ih; simp [sanitize, hypos, xHypos, ih]
    · rename_i α β μ ih; simp [sanitize, hypos, xHypos, ih]
    · rename_i α β μ ih; simp [sanitize, hypos, xHypos, ih]
    · rename_i α β δ χ μ ν ih1 ih2 ih3
      simp [sanitize, hypos, xHypos, neg]; grind
  · simp [conc, xConc]

def promote {α : propform} : nkprf α → nkxprf α
| .ax α => .ax α
| .raa α μ => .raa α (promote μ)
| .abs α β μ => .abs α β (promote μ)
| .app α β μ ν => .app α β (promote μ) (promote ν)
| .pair α β μ ν => .pair α β (promote μ) (promote ν)
| .fst α β μ => .fst α β (promote μ)
| .snd α β μ => .snd α β (promote μ)
| .left α β μ => .left α β (promote μ)
| .right α β μ => .right α β (promote μ)
| .case α β χ μ ν => .case α β bot (promote χ) (promote μ) (promote ν)

lemma promoteAssConc : ∀ (α : propform) (π : nkprf α),
    xHypos (promote π) = hypos π ∧ xConc (promote π) = conc π := by
  intro α π
  induction π <;> simp_all [promote, hypos, xHypos, conc, xConc]

end classical
