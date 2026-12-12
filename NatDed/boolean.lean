module

public import NatDed.nk

/-!
# Truth-valued semantics, and soundness & completeness for NK.
-/

@[expose] public section

set_option linter.style.setOption false
set_option linter.flexible false
set_option linter.style.whitespace false
set_option linter.unusedVariables false
set_option linter.style.lambdaSyntax false

-- Boolean semantics for classical logic and soundness + completeness of NK
namespace Boolean
open nk
open nk.propform
open nk.nkprf

def valuation := ℕ → Prop

def Forces (v : valuation) : propform → Prop
| .bot        => False
| .letter n   => v n
| .impl α β   => Forces v α → Forces v β
| .conj α β   => Forces v α ∧ Forces v β
| .disj α β   => Forces v α ∨ Forces v β

def Entails (X: Set propform) (α : propform) : Prop :=
  ∀ (v : valuation), (∀ β, β ∈ X → Forces v β) → Forces v α

lemma soundness' : ∀ (α : propform) (π: nkprf α), Entails (hypos π) α := by
  intro φ π
  induction π <;> intro v fhπ
  · rename_i α
    simp [hypos] at fhπ; grind
  · rename_i α μ ihμ
    simp [hypos] at fhπ
    by_cases A : Forces v α <;> try assumption
    have T : ¬ Forces v bot := by simp [Forces]
    exfalso; apply T; apply ihμ
    intro β H; by_cases B : β = neg α
    · simp [B, neg, Forces, A]
    · grind
  · rename_i α β μ ihμ; simp [Forces]; intro hfα
    simp [hypos] at fhπ
    apply ihμ; intro γ hγ
    by_cases H : γ = α
    · grind
    · apply fhπ <;> assumption
  · rename_i α β μ ν ihμ ihν
    simp [hypos] at fhπ
    have himp : Forces v (α.impl β) := by
      apply ihμ; intro γ hγ; apply fhπ; grind
    have hα : Forces v α := by
      apply ihν; intro γ hγ; apply fhπ; grind
    apply himp; apply hα
  · rename_i α β μ ν ihμ ihν
    have hα : Forces v α := by
      apply ihμ; intro γ hγ; apply fhπ; simp [hypos]; grind
    have hβ : Forces v β := by
      apply ihν; intro γ hγ; apply fhπ; simp [hypos]; grind
    constructor <;> assumption
  · rename_i α β μ ihμ
    let fαβ := ihμ v fhπ
    cases fαβ; grind
  · rename_i α β μ ihμ
    let fαβ := ihμ v fhπ
    cases fαβ; grind
  · rename_i α β μ ihμ
    let fα := ihμ v fhπ
    left; grind
  · rename_i α β μ ihμ
    let fβ := ihμ v fhπ
    right; grind
  · rename_i α β χ μ ν ihχ ihμ ihν
    simp [hypos] at fhπ
    have hdisj : Forces v (disj α β) := by
      apply ihχ; intro γ hγ; apply fhπ; grind
    rcases hdisj with (H | H)
    · apply ihμ; intro γ hγ
      by_cases G : γ = α <;> grind
    · apply ihν; intro γ hγ
      by_cases G : γ = β <;> grind

lemma Ded_ax : ∀ X α, α ∈ X → Deducible X α := by
  intro X α H; exists (ax α); simp [hypos]; grind

theorem Ded_mono : ∀ X Y φ, X ⊆ Y → Deducible X φ → Deducible Y φ := by
  unfold Deducible
  rintro X Y φ H1 ⟨π,H2⟩
  exists π; grind

theorem hyp_Fin : ∀ X φ (π : nkprf φ), X = hypos π → X.Finite := by
  intro X φ π
  induction π generalizing X <;>
    simp [hypos] <;> intro F <;> subst_vars <;> try grind
  · apply Set.finite_singleton
  · rename_i α μ ih
    apply Set.Finite.sdiff; grind
  · rename_i α β μ ih
    apply Set.Finite.sdiff; grind
  · rename_i α β μ ν ihμ ihν
    apply Set.Finite.union <;> grind
  · rename_i α β μ ν ihμ ihν
    apply Set.Finite.union <;> grind
  · rename_i α β χ μ ν ihχ ihμ ihν
    apply Set.Finite.union
    · apply Set.Finite.union <;> try grind
      apply Set.Finite.sdiff; grind
    · apply Set.Finite.sdiff; grind

theorem Ded_compact : ∀ X φ, Deducible X φ → ∃ Y,
    Y.Finite ∧ Y ⊆ X ∧ Deducible Y φ := by
  unfold Deducible
  rintro X φ ⟨μ, F⟩
  exists hypos μ; constructor
  · apply hyp_Fin; rfl
  · constructor
    · assumption
    · exists μ

lemma fin_in_chain : ∀ (X : Set propform) (c : Set (Set propform)),
  X.Finite → (c.Pairwise fun x y ↦ x ⊆ y ∨ y ⊆ x) → (∃ Z, Z ∈ c) →
  X ⊆ {α | ∃ Y ∈ c, α ∈ Y} → ∃ Y ∈ c, X ⊆ Y := by
  rintro X c Hfin Hpw ⟨Z,Helem⟩ Hsub
  rcases Hfin.exists_finset_coe with ⟨X0, h⟩
  subst_vars
  induction X0 using Finset.induction_on
  · exists Z; grind
  · rename_i α s F G
    have A : ∃ U ∈ c, α ∈ U := by {
      have A' : α ∈ {α | ∃ Y ∈ c, α ∈ Y} := by apply Hsub; simp
      simp at A'; assumption
    }
    rcases A with ⟨U, h1, h2⟩
    have B : ∃ V ∈ c, ↑s ⊆ V := by {
      apply G
      · simp
      · intro x A; apply Hsub; simp [A]
    }
    rcases B with ⟨V, g1, g2⟩
    have C : U ⊆ V ∨ V ⊆ U := by {
      by_cases f : U = V
      · grind
      · apply Hpw <;> assumption
    }
    rcases C with C | C
    · exists V; simp [g1]
      intro x A; simp at A
      rcases A with A | A <;> grind
    · exists U; simp [h1]
      intro x A; simp at A
      rcases A with A | A <;> grind

def MCS (X : Set propform) := (∀ α, α ∈ X ∨ neg α ∈ X) ∧ ¬ Deducible X bot

lemma MCS_closed : ∀ X, MCS X → ∀ α, Deducible X α → α ∈ X := by
  intro X ⟨H1, H2⟩ α ⟨μ, H3⟩
  by_cases A : α ∈ X <;> try assumption
  have B : neg α ∈ X := by rcases H1 α with H | H <;> grind
  exfalso; apply H2; exists app _ _ (ax (neg α)) μ
  simp [hypos]; simp [neg] at *; grind

lemma MCS_nonbot : ∀ X, MCS X → bot ∉ X := by
  intro X ⟨H1, H2⟩ C; apply H2
  exists ax bot; simp [hypos]; assumption

lemma MCS_impl : ∀ X α β, MCS X →
        ((α ∈ X → β ∈ X) ↔ α.impl β ∈ X) := by
  intro X α β HmcsX
  set xclosed := MCS_closed X HmcsX
  constructor
  · intro H; by_cases F : α ∈ X
    · apply H at F; apply Ded_ax at F
      rcases F with ⟨μ, F⟩
      apply xclosed; exists abs α _ μ; simp [hypos]; grind
    · rcases HmcsX.1 α with G | G <;> try grind
      apply xclosed
      exists abs α _ (raa β (app _ _ (ax (neg α)) (ax α)))
      simp [hypos]; simp [neg] at *
      rintro x (G' | G') <;> grind
  · intro F G
    rcases Ded_ax _ _ F with ⟨μ, F⟩
    rcases Ded_ax _ _ G with ⟨ν, G⟩
    apply xclosed; exists app _ _ μ ν; simp [hypos]; grind

lemma MCS_conj : ∀ X α β, MCS X →
        ((α ∈ X ∧ β ∈ X) ↔ α.conj β ∈ X) := by
  intro X α β HmcsX
  set xclosed := MCS_closed X HmcsX
  constructor
  · rintro ⟨F,G⟩
    rcases Ded_ax _ _ F with ⟨μ, F⟩
    rcases Ded_ax _ _ G with ⟨ν, G⟩
    apply xclosed; exists pair _ _ μ ν; simp [hypos]; grind
  · intro H; rcases Ded_ax _ _ H with ⟨μ, H⟩
    constructor
    · apply xclosed; exists fst _ _ μ
    · apply xclosed; exists snd _ _ μ

lemma MCS_disj : ∀ X α β, MCS X →
        ((α ∈ X ∨ β ∈ X) ↔ α.disj β ∈ X) := by
  intro X α β HmcsX
  set xclosed := MCS_closed X HmcsX
  constructor
  · intro F; apply xclosed
    rcases F with F | F
    · rcases Ded_ax _ _ F with ⟨μ, F⟩; exists left _ _ μ
    · rcases Ded_ax _ _ F with ⟨μ, F⟩; exists right _ _ μ
  · intro F; rcases Ded_ax _ _ F with ⟨χ, F⟩
    by_cases G : α ∈ X <;> try grind
    right; apply xclosed
    rcases HmcsX.1 α with H | H <;> try grind
    rcases Ded_ax _ _ H with ⟨μ, H⟩
    exists raa β (case α β χ (app _ _ μ (ax α)) (app _ _ (ax (neg β)) (ax β)))
    simp [hypos]; simp [neg] at *; grind

lemma Lindenbaum : ∀ X, ¬ Deducible X bot → ∃ A, MCS A ∧ X ⊆ A := by
  intro X H1
  let S : Set (Set propform) := {Y | X ⊆ Y ∧ ¬ Deducible Y bot}
  have hS : ∀ Y, Y ∈ S ↔ (X ⊆ Y ∧ ¬ Deducible Y bot) := fun Y => Iff.rfl
  -- chains in S have an upper bound in S (their union)
  have hub : ∀ c ⊆ S, IsChain (· ⊆ ·) c → c.Nonempty →
      ∃ ub ∈ S, ∀ s ∈ c, s ⊆ ub := by {
    intro c hcS hchain hne
    exists {α | ∃ Y ∈ c, α ∈ Y}; constructor
    · rw [hS]
      constructor
      · rcases hne with ⟨Y, hY⟩
        intro a ha
        exact ⟨Y, hY, ((hS Y).1 (hcS hY)).1 ha⟩
      · intro hd
        rcases Ded_compact _ _ hd with ⟨Z, hZfin, hZsub, hZd⟩
        rcases fin_in_chain Z c hZfin hchain hne hZsub with ⟨Y, hY, hZY⟩
        exact ((hS Y).1 (hcS hY)).2 (Ded_mono Z Y bot hZY hZd)
    · intro s hs a ha
      exact ⟨s, hs, ha⟩
  }
  have H2 : ∃ m, X ⊆ m ∧ Maximal (· ∈ S) m :=
    zorn_subset_nonempty S hub X ((hS X).2 ⟨subset_rfl, H1⟩)
  obtain ⟨m, hXm, hmS, hmax⟩ := H2
  have hm : X ⊆ m ∧ ¬ Deducible m bot := (hS m).1 hmS
  -- if α ∉ m then m ∪ {α} derives φ (else m ∪ {α} ∈ S would contradict maximality)
  have key : ∀ α, α ∉ m → Deducible (m ∪ {α}) bot := by {
    intro α hα
    by_contra hd
    apply hα
    have hle : m ∪ {α} ⊆ m :=
      hmax ((hS _).2 ⟨fun a ha => Set.mem_union_left _ (hm.1 ha), hd⟩)
        (fun a ha => Set.mem_union_left _ ha)
    exact hle (Set.mem_union_right _ (Set.mem_singleton α))
  }
  exists m; constructor
  · constructor
    · intro α; by_cases G : α ∈ m <;>
                by_cases H : neg α ∈ m <;> try grind
      exfalso; apply hm.2; apply key at G; apply key at H
      rcases G with ⟨μ, G⟩; rcases H with ⟨ν, H⟩
      exists app _ _ (abs (neg α) _ ν) (abs α _ μ)
      simp [hypos]; grind
    · exact hm.2
  · exact hm.1

def valOf (X : Set propform) : valuation :=
    λ n ↦ letter n ∈ X

lemma Truth : ∀ X α, MCS X → (Forces (valOf X) α ↔ α ∈ X) := by
  intro X α Hmcsx
  induction α <;> simp [valOf, Forces]
  · apply MCS_nonbot; assumption
  · rename_i α β ih1 ih2; rw [ih1, ih2]; apply MCS_impl; assumption
  · rename_i α β ih1 ih2; rw [ih1, ih2]; apply MCS_conj; assumption
  · rename_i α β ih1 ih2; rw [ih1, ih2]; apply MCS_disj; assumption

theorem soundness : ∀ X α, Deducible X α → Entails X α := by
  rintro X φ ⟨π, hπ⟩
  intro v H
  apply soundness' _ π; grind

theorem completeness : ∀ X α, Entails X α → Deducible X α := by
  intro X α H; by_contra Hnd
  have A : ¬ Deducible (X ∪ {neg α}) bot := by {
    rintro ⟨μ, H⟩; apply Hnd; exists raa α μ
    simp [hypos]; grind
  }
  rcases Lindenbaum _ A with ⟨Z, B, C⟩
  have D : α ∉ Z := by {
    intro E; rcases Ded_ax _ _ E with ⟨μ, E⟩
    apply B.2; exists app _ _ (ax (neg α)) μ
    simp [hypos]; simp [neg] at *; grind
  }
  apply D; rw [←Truth]
  · apply H; intro β G; rw [Truth]
    · grind
    · assumption
  · assumption

end Boolean
