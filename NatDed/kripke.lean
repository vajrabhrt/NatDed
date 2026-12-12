module

public import NatDed.nj

/-!
# Kripke semantics, and soundness & completeness for NJ.
-/

@[expose] public section

set_option linter.style.setOption false
set_option linter.flexible false
set_option linter.style.whitespace false
set_option linter.unusedVariables false
set_option linter.style.lambdaSyntax false

-- Kripke semantics for intuitionistic logic and soundness + completeness of NJ
namespace Kripke
open nj
open nj.propform
open nj.njprf

structure KripkeModel where
  C     : Type
  R     : C → C → Prop
  refl  : ∀ c, R c c
  trans : ∀ {c d e}, R c d → R d e → R c e
  Val   : ℕ → C → Prop
  mono  : ∀ n c c', R c c' → Val n c → Val n c'

def Forces {M : KripkeModel} :
    M.C → propform → Prop
| c, .bot       => False
| c, .letter n  => M.Val n c
| c, .impl α β  => ∀ d, M.R c d →
                  Forces d α → Forces d β
| c, .conj α β  => Forces c α ∧ Forces c β
| c, .disj α β  => Forces c α ∨ Forces c β

def Entails (X: Set propform) (α : propform) : Prop :=
  ∀ (M : KripkeModel) (c : M.C), (∀ β, β ∈ X → Forces c β) → Forces c α

lemma forces_monotone : ∀ (M : KripkeModel)
    (c c' : M.C) (α : propform),
    M.R c c' → Forces c α → Forces c' α := by
  intro M c c' α h
  induction α generalizing c c'
  · intro hbot
    cases hbot
  · rename_i x
    intro hx; unfold Forces at *
    exact M.mono x c c' h hx
  · rename_i α β ihα ihβ
    intro hImp d hc'd hdα
    unfold Forces at hImp
    apply hImp
    · apply M.trans
      · exact h
      · exact hc'd
    · assumption
  · rename_i α β ihα ihβ
    rintro ⟨hα,hβ⟩
    constructor
    · apply ihα c c' h hα
    · apply ihβ c c' h hβ
  · rename_i α β ihα ihβ
    rintro (hα | hβ)
    · left; apply ihα c c' h hα
    · right; apply ihβ c c' h hβ

lemma soundness' : ∀ (α : propform) (π: njprf α), Entails (hypos π) α := by
  intro φ π
  induction π <;> intro M c fhπ
  · rename_i α
    simp [hypos] at fhπ; grind
  · rename_i α μ ihμ
    simp [hypos] at fhπ; apply ihμ at fhπ
    cases fhπ
  · rename_i α β μ ihμ
    intro d cled fdα
    simp [hypos] at fhπ;
    apply ihμ; intro γ hγ
    have H: γ = α ∨ ¬γ = α := by grind
    rcases H with (H | H)
    · grind
    · apply forces_monotone (c := c)
      · assumption
      · grind
  · rename_i α β μ ν ihμ ihν
    have himp : Forces c (α.impl β) := by {
      apply ihμ; intro γ hγ; apply fhπ
      simp [hypos]; grind
    }
    have hα : Forces c α := by {
      apply ihν; intro γ hγ; apply fhπ
      simp [hypos]; grind
    }
    apply himp
    · apply M.refl
    · exact hα
  · rename_i α β μ ν ihμ ihν
    have hα : Forces c α := by {
      apply ihμ; intro γ hγ; apply fhπ
      simp [hypos]; grind
    }
    have hβ : Forces c β := by {
      apply ihν; intro γ hγ; apply fhπ
      simp [hypos]; grind
    }
    constructor <;> assumption
  · rename_i α β μ ihμ
    let fαβ := ihμ M c fhπ
    cases fαβ; grind
  · rename_i α β μ ihμ
    let fαβ := ihμ M c fhπ
    cases fαβ; grind
  · rename_i α β μ ihμ
    let fα := ihμ M c fhπ
    left; assumption
  · rename_i α β μ ihμ
    let fβ := ihμ M c fhπ
    right; assumption
  · rename_i α β δ χ μ ν ihχ ihμ ihν
    simp [hypos] at fhπ
    have hdisj : Forces c (disj α β) := by {
      apply ihχ; intro γ hγ
      apply fhπ; grind
    }
    rcases hdisj with (H | H)
    · apply ihμ; intro γ hγ
      have G : γ = α ∨ ¬γ = α := by grind
      rcases G with (G | G)
      · grind
      · apply fhπ; grind
    · apply ihν; intro γ hγ
      have G : γ = β ∨ ¬γ = β := by grind
      rcases G with (G | G)
      · grind
      · apply fhπ; grind

lemma Ded_ax : ∀ X α, α ∈ X → Deducible X α := by
  intro X α H; exists (ax α); simp [hypos]; grind

theorem Ded_mono : ∀ X Y φ, X ⊆ Y → Deducible X φ → Deducible Y φ := by
  unfold Deducible
  rintro X Y φ H1 ⟨π,H2⟩
  exists π; grind

theorem hyp_Fin : ∀ X φ (π : njprf φ), X = hypos π → X.Finite := by
  intro X φ π
  induction π generalizing X <;>
    simp [hypos] <;> intro F <;> subst_vars <;> try grind
  · apply Set.finite_singleton
  · rename_i α β μ ih
    apply Set.Finite.sdiff; grind
  · rename_i α β μ ν ihμ ihν
    apply Set.Finite.union <;> grind
  · rename_i α β μ ν ihμ ihν
    apply Set.Finite.union <;> grind
  · rename_i α β δ χ μ ν ihχ ihμ ihν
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

lemma Ded_bot : ∀ X α, Deducible X .bot → Deducible X α := by
  rintro X α ⟨μ, H⟩; exists emp α μ

lemma Ded_impl : ∀ X φ ψ,
      Deducible X (φ.impl ψ) ↔ Deducible (X ∪ {φ}) ψ := by
  intro X φ ψ; unfold Deducible; constructor
  · rintro ⟨π, H⟩
    exists (app _ _ π (ax φ)); simp [hypos]; grind
  · rintro ⟨π, H⟩
    exists (abs φ _ π); simp [hypos]; grind

lemma Ded_app : ∀ X φ ψ, Deducible X (φ.impl ψ) →
                    Deducible X φ → Deducible X ψ := by
  rintro X φ ψ ⟨μ, G⟩ ⟨ν, H⟩; exists app _ _ μ ν;
  simp [hypos]; grind

lemma Ded_cut : ∀ X φ ψ, Deducible (X ∪ {φ}) ψ → Deducible X φ → Deducible X ψ := by
  rintro X φ ψ ⟨μ, G⟩ ⟨ν, H⟩
  exists app _ _ (abs φ _ μ) ν; simp [hypos]; grind

lemma Ded_disj : ∀ X φ ψ δ, Deducible X (φ.disj ψ) →
  Deducible (X ∪ {φ}) δ → Deducible (X ∪ {ψ}) δ → Deducible X δ := by
  rintro X φ ψ δ ⟨χ, F⟩ ⟨μ, G⟩ ⟨ν, H⟩
  exists case _ _ _ χ μ ν; simp [hypos]; grind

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

def PrimeSet (X : Set propform) : Prop :=
  (∀ α, Deducible X α → α ∈ X) ∧ .bot ∉ X ∧ (∀ α β, .disj α β ∈ X → α ∈ X ∨ β ∈ X)

lemma PrimeExt : ∀ X φ, ¬ Deducible X φ → ∃ A,
                        PrimeSet A ∧ X ⊆ A ∧ φ ∉ A := by
  intro X φ H1
  let S : Set (Set propform) := {Y | X ⊆ Y ∧ ¬ Deducible Y φ}
  have hS : ∀ Y, Y ∈ S ↔ (X ⊆ Y ∧ ¬ Deducible Y φ) := fun Y => Iff.rfl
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
        exact ((hS Y).1 (hcS hY)).2 (Ded_mono Z Y φ hZY hZd)
    · intro s hs a ha
      exact ⟨s, hs, ha⟩
  }
  have H2 : ∃ m, X ⊆ m ∧ Maximal (· ∈ S) m :=
    zorn_subset_nonempty S hub X ((hS X).2 ⟨subset_rfl, H1⟩)
  obtain ⟨m, hXm, hmS, hmax⟩ := H2
  have hm : X ⊆ m ∧ ¬ Deducible m φ := (hS m).1 hmS
  -- if α ∉ m then m ∪ {α} derives φ (else m ∪ {α} ∈ S would contradict maximality)
  have key : ∀ α, α ∉ m → Deducible (m ∪ {α}) φ := by {
    intro α hα
    by_contra hd
    apply hα
    have hle : m ∪ {α} ⊆ m :=
      hmax ((hS _).2 ⟨fun a ha => Set.mem_union_left _ (hm.1 ha), hd⟩)
        (fun a ha => Set.mem_union_left _ ha)
    exact hle (Set.mem_union_right _ (Set.mem_singleton α))
  }
  have mclosed :  ∀α, Deducible m α → α ∈ m := by {
    intro α Hα; by_cases Gα : α ∈ m <;> try assumption
    exfalso; apply hm.2
    rcases key _ Gα with ⟨μ, key⟩
    rcases Hα with ⟨ν, Hα⟩
    exists app _ _ (abs α _ μ) ν; simp [hypos]; grind
  }
  exists m; constructor
  · constructor
    · exact mclosed
    · constructor
      · intro Gbot
        apply Ded_ax at Gbot; apply Ded_bot (α := φ) at Gbot
        apply hm.2 Gbot
      · intro α β D; apply Ded_ax at D;
        by_cases Cα : α ∈ m <;> by_cases Cβ : β ∈ m <;> try grind
        apply key at Cα; apply key at Cβ; exfalso
        apply hm.2; apply Ded_disj <;> assumption
  · simp [hm.1]; intro Hφ; apply Ded_ax at Hφ
    apply hm.2; assumption

lemma Prime_bot : ∀ X, PrimeSet X → ¬ Deducible X bot := by
  rintro X ⟨H1, H2, H3⟩ C; apply H2; apply H1; exact C

lemma Prime_conj : ∀ X, PrimeSet X → ∀ α β, α ∈ X ∧ β ∈ X ↔ α.conj β ∈ X := by
  intro X HpX α β; constructor
  · rintro ⟨A, B⟩; apply HpX.1
    exists (pair _ _ (ax α) (ax β)); simp [hypos]; grind
  · intro A; constructor
    · apply HpX.1; exists fst _ _ (ax (α.conj β)); simp [hypos]; grind
    · apply HpX.1; exists snd _ _ (ax (α.conj β)); simp [hypos]; grind

lemma Prime_disj : ∀ X, PrimeSet X → ∀ α β, α ∈ X ∨ β ∈ X ↔ α.disj β ∈ X := by
  intro X HpX α β; constructor
  · rintro (A | A)
    · apply HpX.1; exists left _ _ (ax α); simp [hypos]; grind
    · apply HpX.1; exists right _ _ (ax β); simp [hypos]; grind
  · apply HpX.2.2

def canonR (Y Z : {Y : Set propform | PrimeSet Y}) : Prop := Y.val ⊆ Z.val
@[reducible]
def canon : KripkeModel := {
  C     := {Y : Set propform | PrimeSet Y}
  R     := canonR
  refl  := by unfold canonR; intro w; grind
  trans := by unfold canonR; intro u v w f g; grind
  Val   := λ i c ↦ letter i ∈ c.val
  mono  := by unfold canonR; intro n c c' f g; grind
}

lemma Truth : ∀ (α : propform) (c : canon.C),
  Forces c α ↔ α ∈ c.val := by
  intro α
  induction α <;> intro c <;> simp [Forces]
  · exact c.property.2.1
  · rename_i α β ih1 ih2; constructor
    · intro F; apply c.property.1; rw [Ded_impl];
      unfold Deducible
      by_contra
      rcases PrimeExt _ _ this with ⟨A, G1, G2, G3⟩
      set H := ih2 ⟨A, G1⟩; simp at H;
      rw [←H] at G3
      apply G3; apply F
      · unfold canonR; grind
      · rw [ih1]; grind
    · intro H1 d H2 H3 H4; unfold canonR at H3;
      set I := ih1 ⟨d, H2⟩; simp at I; rw [I] at H4;
      rw [ih2]; apply H2.1; unfold Deducible
      exists (app _ _ (ax (α.impl β)) (ax α)); simp [hypos]
      grind
  · rename_i α β ih1 ih2; rw [ih1, ih2]; apply Prime_conj; grind
  · rename_i α β ih1 ih2; rw [ih1, ih2]; apply Prime_disj; grind

theorem soundness : ∀ X α, Deducible X α → Entails X α := by
  rintro X φ ⟨π, hπ⟩
  intro M c fX
  apply soundness' _ π
  intro δ δinhπ
  apply fX; grind

theorem completeness : ∀ X α, Entails X α → Deducible X α := by
  intro X α H; by_contra Hnd
  rcases PrimeExt X α Hnd with ⟨W, A, B, C⟩
  apply C
  have hForce : Forces (M := canon) (⟨W,A⟩ : canon.C) α := by
    apply H; intro β G; simp [Truth]; grind
  apply (Truth α ⟨W,A⟩).1; assumption

end Kripke
