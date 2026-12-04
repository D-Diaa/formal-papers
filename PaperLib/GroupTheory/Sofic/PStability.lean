module

public import PaperLib.GroupTheory.Sofic.Defs
public import Mathlib.GroupTheory.FinitelyPresentedGroup
public import Mathlib.GroupTheory.FreeGroup.IsFreeGroup
public import Mathlib.GroupTheory.FreeGroup.Reduce
public import Mathlib.GroupTheory.ResiduallyFinite

/-!
# Permutation Stability, Free-Cover Criteria, and Residual Finiteness

This module develops permutation stability (P-stability) and linear P-stability for discrete
groups, establishing:

1. **Hamming sum distance, relator defect, P-stability, and linear P-stability**
   (`Equiv.Perm.hammingSumDist`, `Group.relatorDefect`, `Group.IsPStable`,
   `Group.IsLinearlyPStableWith`, `Group.IsLinearlyPStable`).
2. **Equivalent formulations and residual finiteness of sofic P-stable groups**
   (`Group.isPStable_iff_forall_fintype`, `Group.IsPStable.of_mulEquiv`, `MulEquiv.isPStable_iff`,
   `Group.isPStable_iff_freeGroup_surjective`, `Group.isPStable_iff_freeGroup_normalClosure`,
   `Group.IsLinearlyPStableWith.of_normalClosure_eq`, `Group.IsLinearlyPStable.isPStable`,
   `Group.IsPStable.residuallyFinite_of_isSofic`).
3. **Free-group P-stability** (`Group.isLinearlyPStable_freeGroup`, `Group.isPStable_freeGroup`,
   `Group.isPStable_multiplicative_int`).

## Main declarations

- `Equiv.Perm.hammingSumDist`, `Group.relatorDefect`, `Group.IsPStable`,
  `Group.IsLinearlyPStableWith`, `Group.IsLinearlyPStable`.
- `Group.isPStable_iff_forall_fintype`, `Group.IsPStable.of_mulEquiv`, `MulEquiv.isPStable_iff`,
  `Group.isPStable_iff_freeGroup_surjective`, `Group.isPStable_iff_freeGroup_normalClosure`,
  `Group.IsLinearlyPStableWith.of_normalClosure_eq`, `Group.IsLinearlyPStable.isPStable`,
  `Group.IsPStable.residuallyFinite_of_isSofic`.
- `Group.isLinearlyPStable_freeGroup`, `Group.isPStable_freeGroup`,
  `Group.isPStable_multiplicative_int`.
-/

@[expose] public section

namespace Equiv.Perm

/-- The $S$-summed normalized Hamming distance
$d_{X, S}(f_1, f_2) = \sum_{s \in S} d_H(f_1(s), f_2(s))$ between maps into $\mathrm{Sym}(\alpha)$
over a finite subset $S \subseteq G$. -/
noncomputable def hammingSumDist {G α : Type*} [Fintype α] (S : Finset G)
    (f₁ f₂ : G → Equiv.Perm α) : ℝ :=
  ∑ s ∈ S, (f₁ s).normHammingDist (f₂ s)

/-- Definitional unfolding of `Equiv.Perm.hammingSumDist`. -/
theorem hammingSumDist_def {G α : Type*} [Fintype α] (S : Finset G)
    (f₁ f₂ : G → Equiv.Perm α) :
    hammingSumDist S f₁ f₂ = ∑ s ∈ S, (f₁ s).normHammingDist (f₂ s) := rfl

/-- Over an empty subset, `Equiv.Perm.hammingSumDist` is `0`. -/
@[simp] theorem hammingSumDist_empty {G α : Type*} [Fintype α]
    (f₁ f₂ : G → Equiv.Perm α) :
    hammingSumDist ∅ f₁ f₂ = 0 := by
  simp [hammingSumDist_def]

/-- Over a singleton `{s}`, `Equiv.Perm.hammingSumDist` reduces to `normHammingDist`. -/
@[simp] theorem hammingSumDist_singleton {G α : Type*} [Fintype α] (s : G)
    (f₁ f₂ : G → Equiv.Perm α) :
    hammingSumDist {s} f₁ f₂ = (f₁ s).normHammingDist (f₂ s) := by
  simp [hammingSumDist_def]

/-- Distance from a map to itself under `Equiv.Perm.hammingSumDist` is `0`. -/
@[simp] theorem hammingSumDist_self {G α : Type*} [Fintype α] (S : Finset G)
    (f : G → Equiv.Perm α) :
    hammingSumDist S f f = 0 := by
  simp [hammingSumDist_def]

/-- Nonnegativity of `Equiv.Perm.hammingSumDist`. -/
theorem hammingSumDist_nonneg {G α : Type*} [Fintype α] (S : Finset G)
    (f₁ f₂ : G → Equiv.Perm α) :
    0 ≤ hammingSumDist S f₁ f₂ :=
  Finset.sum_nonneg fun s _ ↦ normHammingDist_nonneg (f₁ s) (f₂ s)

/-- Symmetry of `Equiv.Perm.hammingSumDist`. -/
theorem hammingSumDist_comm {G α : Type*} [Fintype α] (S : Finset G)
    (f₁ f₂ : G → Equiv.Perm α) :
    hammingSumDist S f₁ f₂ = hammingSumDist S f₂ f₁ :=
  Finset.sum_congr rfl fun s _ ↦ normHammingDist_comm (f₁ s) (f₂ s)

/-- Triangle inequality for `Equiv.Perm.hammingSumDist`. -/
theorem hammingSumDist_triangle {G α : Type*} [Fintype α] (S : Finset G)
    (f₁ f₂ f₃ : G → Equiv.Perm α) :
    hammingSumDist S f₁ f₃ ≤ hammingSumDist S f₁ f₂ + hammingSumDist S f₂ f₃ := by
  simp only [hammingSumDist_def, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun s _ ↦ normHammingDist_triangle (f₁ s) (f₂ s) (f₃ s)

/-- On an empty finite type, `Equiv.Perm.hammingSumDist` vanishes. -/
theorem hammingSumDist_of_isEmpty {G α : Type*} [Fintype α] [IsEmpty α] (S : Finset G)
    (f₁ f₂ : G → Equiv.Perm α) :
    hammingSumDist S f₁ f₂ = 0 := by
  simp [hammingSumDist_def, normHammingDist_of_isEmpty]

end Equiv.Perm

namespace Group

open Equiv.Perm

section Defs

/-- The $R$-relator defect $\mathrm{def}_X(R, \rho) = \sum_{r \in R} d_H(\rho(r), 1)$ of a
homomorphism $\rho : \Gamma \to \mathrm{Sym}(X)$ with respect to a finite relator set
$R \subseteq \Gamma$. -/
noncomputable def relatorDefect {Γ α : Type*} [Group Γ] [Fintype α] (R : Finset Γ)
    (ρ : Γ →* Equiv.Perm α) : ℝ :=
  ∑ r ∈ R, (ρ r).normHammingDist 1

/-- Definitional unfolding of `Group.relatorDefect`. -/
theorem relatorDefect_def {Γ α : Type*} [Group Γ] [Fintype α] (R : Finset Γ)
    (ρ : Γ →* Equiv.Perm α) :
    relatorDefect R ρ = ∑ r ∈ R, (ρ r).normHammingDist 1 := rfl

/-- Over an empty relator set, `Group.relatorDefect` is `0`. -/
@[simp] theorem relatorDefect_empty {Γ α : Type*} [Group Γ] [Fintype α]
    (ρ : Γ →* Equiv.Perm α) :
    relatorDefect ∅ ρ = 0 := by
  simp [relatorDefect_def]

/-- Over a singleton relator `{r}`, `Group.relatorDefect` is `d_H(ρ(r), 1)`. -/
@[simp] theorem relatorDefect_singleton {Γ α : Type*} [Group Γ] [Fintype α] (r : Γ)
    (ρ : Γ →* Equiv.Perm α) :
    relatorDefect {r} ρ = (ρ r).normHammingDist 1 := by
  simp [relatorDefect_def]

/-- For the trivial homomorphism, `Group.relatorDefect` is `0`. -/
@[simp] theorem relatorDefect_one {Γ α : Type*} [Group Γ] [Fintype α] (R : Finset Γ) :
    relatorDefect R (1 : Γ →* Equiv.Perm α) = 0 := by
  simp [relatorDefect_def]

/-- Nonnegativity of `Group.relatorDefect`. -/
theorem relatorDefect_nonneg {Γ α : Type*} [Group Γ] [Fintype α] (R : Finset Γ)
    (ρ : Γ →* Equiv.Perm α) :
    0 ≤ relatorDefect R ρ :=
  Finset.sum_nonneg fun r _ ↦ normHammingDist_nonneg (ρ r) 1

/-- On an empty finite type, `Group.relatorDefect` vanishes. -/
theorem relatorDefect_of_isEmpty {Γ α : Type*} [Group Γ] [Fintype α] [IsEmpty α] (R : Finset Γ)
    (ρ : Γ →* Equiv.Perm α) :
    relatorDefect R ρ = 0 := by
  simp [relatorDefect_def, normHammingDist_of_isEmpty]

/-- A group $G$ is *stable in permutations* (`Group.IsPStable`) if for every finite subset
$S \subseteq G$ and every $\varepsilon > 0$, there exist a finite subset $E \subseteq G$ and
$\delta > 0$ such that every map $f : G \to \mathrm{Sym}(X)$ on a finite set $X$ with
$d_H(f(gh), f(g)f(h)) < \delta$ on $E \times E$ lies within $\varepsilon$ on $S$ of a genuine
homomorphism $\rho' : G \to \mathrm{Sym}(X)$. -/
def IsPStable (G : Type*) [Group G] : Prop :=
  ∀ (S : Finset G) (ε : ℝ), 0 < ε →
    ∃ (E : Finset G) (δ : ℝ), 0 < δ ∧
      ∀ (X : Type) [Fintype X] (f : G → Equiv.Perm X),
        (∀ g ∈ E, ∀ h ∈ E, (f (g * h)).normHammingDist (f g * f h) < δ) →
        ∃ ρ' : G →* Equiv.Perm X, ∀ s ∈ S, (f s).normHammingDist (ρ' s) < ε

/-- A group $G$ is *linearly P-stable* with respect to a finite-rank free presentation
$(\pi : \mathrm{FreeGroup}(I) \twoheadrightarrow G, R)$ with
$\ker(\pi) = \langle\langle R \rangle\rangle$ if there exists $C > 0$ such that every
$\rho : \mathrm{FreeGroup}(I) \to \mathrm{Sym}(X)$ lies within
$C \cdot \mathrm{def}_X(R, \rho)$ on $I$ of $\rho' \circ \pi$ for some
$\rho' : G \to \mathrm{Sym}(X)$. -/
def IsLinearlyPStableWith {I G : Type*} [Group G] [Fintype I]
    (π : FreeGroup I →* G) (R : Finset (FreeGroup I)) : Prop :=
  Function.Surjective π ∧
    Subgroup.normalClosure (R : Set (FreeGroup I)) = MonoidHom.ker π ∧
    ∃ C : ℝ, 0 < C ∧
      ∀ (X : Type) [Fintype X] (ρ : FreeGroup I →* Equiv.Perm X),
        ∃ ρ' : G →* Equiv.Perm X,
          ∑ i : I, (ρ (FreeGroup.of i)).normHammingDist (ρ' (π (FreeGroup.of i))) ≤
            C * relatorDefect R ρ

/-- A group $G$ is *linearly P-stable* (`Group.IsLinearlyPStable`) if it admits a finite-rank
free presentation with respect to which it is linearly P-stable. -/
def IsLinearlyPStable (G : Type*) [Group G] : Prop :=
  ∃ (I : Type) (_ : Fintype I) (π : FreeGroup I →* G) (R : Finset (FreeGroup I)),
    IsLinearlyPStableWith π R

end Defs

section Equivalences

universe u v

/-- Universe-polymorphic and nonempty-carrier equivalence for `Group.IsPStable`. -/
theorem isPStable_iff_forall_fintype (G : Type*) [Group G] :
    IsPStable G ↔
      ∀ (S : Finset G) (ε : ℝ), 0 < ε →
        ∃ (E : Finset G) (δ : ℝ), 0 < δ ∧
          ∀ (X : Type u) [Fintype X] [Nonempty X] (f : G → Equiv.Perm X),
            (∀ g ∈ E, ∀ h ∈ E, (f (g * h)).normHammingDist (f g * f h) < δ) →
            ∃ ρ' : G →* Equiv.Perm X, ∀ s ∈ S, (f s).normHammingDist (ρ' s) < ε := by
  constructor
  · intro hG S ε hε
    obtain ⟨E, δ, hδ, hE⟩ := hG S ε hε
    refine ⟨E, δ, hδ, fun X _ _ f hf ↦ ?_⟩
    let e : X ≃ Fin (Fintype.card X) := Fintype.equivFin X
    let f₀ : G → Equiv.Perm (Fin (Fintype.card X)) := fun g ↦ e.permCongr (f g)
    have hf₀ : ∀ g ∈ E, ∀ h ∈ E, (f₀ (g * h)).normHammingDist (f₀ g * f₀ h) < δ := by
      intro g hg h hh
      have hmul : f₀ g * f₀ h = e.permCongr (f g * f h) := by
        ext y; simp [f₀, Equiv.permCongr_apply]
      rw [hmul, normHammingDist_permCongr]
      exact hf g hg h hh
    obtain ⟨ρ₀, hρ₀⟩ := hE (Fin (Fintype.card X)) f₀ hf₀
    refine ⟨{ toFun := fun g ↦ e.symm.permCongr (ρ₀ g),
              map_one' := by ext x; simp,
              map_mul' := fun g₁ g₂ ↦ by ext x; simp [Equiv.permCongr_apply] }, fun s hs ↦ ?_⟩
    have hdist : (f s).normHammingDist (e.symm.permCongr (ρ₀ s)) =
        (f₀ s).normHammingDist (ρ₀ s) := by
      have h1 : e.permCongr (e.symm.permCongr (ρ₀ s)) = ρ₀ s := by
        ext y; simp [Equiv.permCongr_apply]
      calc (f s).normHammingDist (e.symm.permCongr (ρ₀ s))
        _ = (e.permCongr (f s)).normHammingDist (e.permCongr (e.symm.permCongr (ρ₀ s))) :=
          (normHammingDist_permCongr e _ _).symm
        _ = (f₀ s).normHammingDist (ρ₀ s) := by rw [h1]
    exact hdist.trans_lt (hρ₀ s hs)
  · intro hG S ε hε
    obtain ⟨E, δ, hδ, hE⟩ := hG S ε hε
    refine ⟨E, δ, hδ, fun X _ f hf ↦ ?_⟩
    rcases isEmpty_or_nonempty X with hempty | hne
    · refine ⟨1, fun s _ ↦ ?_⟩
      rw [normHammingDist_of_isEmpty]
      exact hε
    · let e : X ≃ ULift.{u} X := Equiv.ulift.symm
      let fᵤ : G → Equiv.Perm (ULift.{u} X) := fun g ↦ e.permCongr (f g)
      have hfᵤ : ∀ g ∈ E, ∀ h ∈ E, (fᵤ (g * h)).normHammingDist (fᵤ g * fᵤ h) < δ := by
        intro g hg h hh
        have hmul : fᵤ g * fᵤ h = e.permCongr (f g * f h) := by
          ext y; simp [fᵤ, Equiv.permCongr_apply]
        rw [hmul, normHammingDist_permCongr]
        exact hf g hg h hh
      obtain ⟨ρᵤ, hρᵤ⟩ := hE (ULift.{u} X) fᵤ hfᵤ
      refine ⟨{ toFun := fun g ↦ e.symm.permCongr (ρᵤ g),
                map_one' := by ext x; simp,
                map_mul' := fun g₁ g₂ ↦ by ext x; simp [Equiv.permCongr_apply] }, fun s hs ↦ ?_⟩
      have hdist : (f s).normHammingDist (e.symm.permCongr (ρᵤ s)) =
          (fᵤ s).normHammingDist (ρᵤ s) := by
        have h1 : e.permCongr (e.symm.permCongr (ρᵤ s)) = ρᵤ s := by
          ext y; simp [Equiv.permCongr_apply]
        calc (f s).normHammingDist (e.symm.permCongr (ρᵤ s))
          _ = (e.permCongr (f s)).normHammingDist (e.permCongr (e.symm.permCongr (ρᵤ s))) :=
            (normHammingDist_permCongr e _ _).symm
          _ = (fᵤ s).normHammingDist (ρᵤ s) := by rw [h1]
      exact hdist.trans_lt (hρᵤ s hs)

/-- Transport of `Group.IsPStable` along a group isomorphism. -/
theorem IsPStable.of_mulEquiv {G₁ : Type u} {G₂ : Type v} [Group G₁] [Group G₂]
    (e : G₁ ≃* G₂) (h₁ : IsPStable G₁) : IsPStable G₂ := by
  classical
  intro S ε hε
  obtain ⟨E₁, δ, hδ, hE₁⟩ := h₁ (S.image e.symm) ε hε
  refine ⟨E₁.image e, δ, hδ, fun X _ f hf ↦ ?_⟩
  obtain ⟨ρ₁, hρ₁⟩ := hE₁ X (fun g ↦ f (e g)) fun g hg h hh ↦ by
    simpa only [map_mul] using
      hf (e g) (Finset.mem_image_of_mem e hg) (e h) (Finset.mem_image_of_mem e hh)
  refine ⟨ρ₁.comp e.symm.toMonoidHom, fun s hs ↦ ?_⟩
  simpa using hρ₁ (e.symm s) (Finset.mem_image_of_mem e.symm hs)

end Equivalences

end Group

namespace MulEquiv

/-- Group isomorphism invariance of `Group.IsPStable`. -/
theorem isPStable_iff {G₁ G₂ : Type*} [Group G₁] [Group G₂] (e : G₁ ≃* G₂) :
    Group.IsPStable G₁ ↔ Group.IsPStable G₂ :=
  ⟨Group.IsPStable.of_mulEquiv e, Group.IsPStable.of_mulEquiv e.symm⟩

end MulEquiv

namespace Group

open Equiv.Perm

section FreeCoverCriteria

private lemma normHammingDist_lift_word_le {I X : Type*} [DecidableEq I] [Fintype X]
    (ρ₁ ρ₂ : FreeGroup I →* Equiv.Perm X) (w : FreeGroup I) :
    (ρ₁ w).normHammingDist (ρ₂ w) ≤
      (w.toWord.length : ℝ) * ∑ i ∈ (w.toWord.map Prod.fst).toFinset,
        (ρ₁ (FreeGroup.of i)).normHammingDist (ρ₂ (FreeGroup.of i)) := by
  classical
  have hlen : ∀ (l : List (I × Bool)),
      (ρ₁ (FreeGroup.mk l)).normHammingDist (ρ₂ (FreeGroup.mk l)) ≤
        (l.length : ℝ) * ∑ i ∈ (l.map Prod.fst).toFinset,
          (ρ₁ (FreeGroup.of i)).normHammingDist (ρ₂ (FreeGroup.of i)) := by
    intro l
    induction l with
    | nil =>
      have hmk0 : (FreeGroup.mk ([] : List (I × Bool))) = 1 := rfl
      rw [hmk0, map_one, map_one, normHammingDist_self]
      simp
    | cons head tail ih =>
      rcases head with ⟨j, b⟩
      have hmk : FreeGroup.mk ((j, b) :: tail) =
          (if b then FreeGroup.of j else (FreeGroup.of j)⁻¹) * FreeGroup.mk tail := by
        cases b <;> rfl
      rw [hmk, map_mul, map_mul]
      have hhead : (ρ₁ (if b then FreeGroup.of j else (FreeGroup.of j)⁻¹)).normHammingDist
          (ρ₂ (if b then FreeGroup.of j else (FreeGroup.of j)⁻¹)) =
          (ρ₁ (FreeGroup.of j)).normHammingDist (ρ₂ (FreeGroup.of j)) := by
        cases b
        · simp [normHammingDist_inv]
        · rfl
      let S_cons := (((j, b) :: tail).map Prod.fst).toFinset
      have hj_mem : j ∈ S_cons := by simp [S_cons]
      have hsub : (tail.map Prod.fst).toFinset ⊆ S_cons := by
        intro i hi
        simp only [S_cons, List.map_cons, List.toFinset_cons, Finset.mem_insert] at hi ⊢
        exact Or.inr hi
      have h1 : (ρ₁ (FreeGroup.of j)).normHammingDist (ρ₂ (FreeGroup.of j)) ≤
          ∑ i ∈ S_cons, (ρ₁ (FreeGroup.of i)).normHammingDist (ρ₂ (FreeGroup.of i)) :=
        Finset.single_le_sum
          (fun i _ ↦ normHammingDist_nonneg (ρ₁ (FreeGroup.of i)) (ρ₂ (FreeGroup.of i))) hj_mem
      have h2 : ∑ i ∈ (tail.map Prod.fst).toFinset,
            (ρ₁ (FreeGroup.of i)).normHammingDist (ρ₂ (FreeGroup.of i)) ≤
          ∑ i ∈ S_cons, (ρ₁ (FreeGroup.of i)).normHammingDist (ρ₂ (FreeGroup.of i)) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun i _ _ ↦ normHammingDist_nonneg _ _
      calc (ρ₁ (if b then FreeGroup.of j else (FreeGroup.of j)⁻¹) *
              ρ₁ (FreeGroup.mk tail)).normHammingDist
            (ρ₂ (if b then FreeGroup.of j else (FreeGroup.of j)⁻¹) *
              ρ₂ (FreeGroup.mk tail))
        _ ≤ (ρ₁ (FreeGroup.of j)).normHammingDist (ρ₂ (FreeGroup.of j)) +
              (ρ₁ (FreeGroup.mk tail)).normHammingDist (ρ₂ (FreeGroup.mk tail)) :=
          (normHammingDist_mul_le_add _ _ _ _).trans_eq (by rw [hhead])
        _ ≤ (∑ i ∈ S_cons, (ρ₁ (FreeGroup.of i)).normHammingDist (ρ₂ (FreeGroup.of i))) +
              (tail.length : ℝ) *
                ∑ i ∈ S_cons, (ρ₁ (FreeGroup.of i)).normHammingDist (ρ₂ (FreeGroup.of i)) := by
          refine add_le_add h1 (ih.trans ?_)
          exact mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _)
        _ = (((j, b) :: tail).length : ℝ) *
              ∑ i ∈ S_cons, (ρ₁ (FreeGroup.of i)).normHammingDist (ρ₂ (FreeGroup.of i)) := by
          simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
          ring
  simpa only [FreeGroup.mk_toWord] using hlen w.toWord

private def relatorBoundedSubgroup {Γ : Type*} [Group Γ] (R : Finset Γ) : Subgroup Γ where
  carrier := {w : Γ | ∃ M : ℕ, ∀ (X : Type) [Fintype X] (ρ : Γ →* Equiv.Perm X),
    (ρ w).normHammingDist 1 ≤ (M : ℝ) * relatorDefect R ρ}
  one_mem' := ⟨0, fun X _ ρ ↦ by simp⟩
  mul_mem' := by
    rintro a b ⟨M₁, h₁⟩ ⟨M₂, h₂⟩
    refine ⟨M₁ + M₂, fun X _ ρ ↦ ?_⟩
    rw [map_mul, Nat.cast_add, add_mul]
    calc (ρ a * ρ b).normHammingDist 1
      _ = (ρ a * ρ b).normHammingDist (1 * 1) := by rw [mul_one]
      _ ≤ (ρ a).normHammingDist 1 + (ρ b).normHammingDist 1 := normHammingDist_mul_le_add _ _ _ _
      _ ≤ (M₁ : ℝ) * relatorDefect R ρ + (M₂ : ℝ) * relatorDefect R ρ :=
        add_le_add (h₁ X ρ) (h₂ X ρ)
  inv_mem' := by
    rintro a ⟨M, h⟩
    refine ⟨M, fun X _ ρ ↦ ?_⟩
    rw [map_inv, ← inv_one, normHammingDist_inv]
    exact h X ρ

private theorem relatorBoundedSubgroup_normal {Γ : Type*} [Group Γ] (R : Finset Γ) :
    (relatorBoundedSubgroup R).Normal where
  conj_mem := by
    rintro w ⟨M, h⟩ g
    refine ⟨M, fun X _ ρ ↦ ?_⟩
    have hconj : ρ (g * w * g⁻¹) = ρ g * ρ w * (ρ g)⁻¹ := by simp [map_mul, map_inv]
    have hone : (1 : Equiv.Perm X) = ρ g * 1 * (ρ g)⁻¹ := by simp
    rw [hconj, hone, normHammingDist_conj]
    exact h X ρ

private theorem normalClosure_le_relatorBoundedSubgroup {Γ : Type*} [Group Γ] (R : Finset Γ) :
    Subgroup.normalClosure (R : Set Γ) ≤ relatorBoundedSubgroup R := by
  have : (relatorBoundedSubgroup R).Normal := relatorBoundedSubgroup_normal R
  refine Subgroup.normalClosure_le_normal fun r hr ↦ ⟨1, fun X _ ρ ↦ ?_⟩
  rw [Nat.cast_one, one_mul, relatorDefect_def]
  exact Finset.single_le_sum (fun r' _ ↦ normHammingDist_nonneg (ρ r') 1) hr

/-- For any finite subset `R` and element `w ∈ Subgroup.normalClosure R`, there is a constant
`M : ℕ` bounding `d_H(ρ(w), 1) ≤ M · relatorDefect R ρ` uniformly over all finite-set
representations `ρ`. -/
theorem exists_nat_normHammingDist_le_mul_relatorDefect {Γ : Type*} [Group Γ] (R : Finset Γ)
    {w : Γ} (hw : w ∈ Subgroup.normalClosure (R : Set Γ)) :
    ∃ M : ℕ, ∀ (X : Type) [Fintype X] (ρ : Γ →* Equiv.Perm X),
      (ρ w).normHammingDist 1 ≤ (M : ℝ) * relatorDefect R ρ :=
  normalClosure_le_relatorBoundedSubgroup R hw

private lemma map_word_hamming_error_le {I G X : Type*} [Group G] [Fintype X]
    (π : FreeGroup I →* G) (f : G → Equiv.Perm X) (hf1 : f 1 = 1)
    {E : Finset G} {δ : ℝ} (hδ : 0 < δ)
    (hfE : ∀ g ∈ E, ∀ h ∈ E, (f (g * h)).normHammingDist (f g * f h) < δ)
    (l : List (I × Bool))
    (hpref : ∀ k ≤ l.length, π (FreeGroup.mk (l.drop k)) ∈ E)
    (hgen : ∀ p : I × Bool, p ∈ l → π (FreeGroup.of p.1) ∈ E ∧ π (FreeGroup.of p.1)⁻¹ ∈ E) :
    (FreeGroup.lift (fun i ↦ f (π (FreeGroup.of i))) (FreeGroup.mk l)).normHammingDist
      (f (π (FreeGroup.mk l))) ≤ 2 * (l.length : ℝ) * δ := by
  induction l with
  | nil =>
    have hmk0 : (FreeGroup.mk ([] : List (I × Bool))) = 1 := rfl
    rw [hmk0, map_one, map_one, hf1, normHammingDist_self]
    simp
  | cons head tail ih =>
    rcases head with ⟨j, b⟩
    have hmk : FreeGroup.mk ((j, b) :: tail) =
        (if b then FreeGroup.of j else (FreeGroup.of j)⁻¹) * FreeGroup.mk tail := by
      cases b <;> rfl
    rw [hmk, map_mul, map_mul]
    set ρ := FreeGroup.lift (fun i ↦ f (π (FreeGroup.of i)))
    let a : G := π (if b then FreeGroup.of j else (FreeGroup.of j)⁻¹)
    let c : G := π (FreeGroup.mk tail)
    have ha_mem : a ∈ E := by
      cases b
      · exact (hgen (j, false) (List.mem_cons_self ..)).2
      · exact (hgen (j, true) (List.mem_cons_self ..)).1
    have hc_mem : c ∈ E := by
      have h1 := hpref 1 (Nat.le_add_left 1 tail.length)
      simpa [c] using h1
    have hhead_le :
        (ρ (if b then FreeGroup.of j else (FreeGroup.of j)⁻¹)).normHammingDist (f a) ≤ δ := by
      cases b
      · have ha_eq : (if false = true then FreeGroup.of j else (FreeGroup.of j)⁻¹) =
            (FreeGroup.of j)⁻¹ := rfl
        rw [ha_eq, map_inv]
        have hmem_inv : π (FreeGroup.of j)⁻¹ ∈ E :=
          (hgen (j, false) (List.mem_cons_self ..)).2
        have hmem_pos : π (FreeGroup.of j) ∈ E :=
          (hgen (j, false) (List.mem_cons_self ..)).1
        have hprod : (f (π (FreeGroup.of j)⁻¹ * π (FreeGroup.of j))).normHammingDist
            (f (π (FreeGroup.of j)⁻¹) * f (π (FreeGroup.of j))) < δ :=
          hfE _ hmem_inv _ hmem_pos
        have h1 : ((f (π (FreeGroup.of j)))⁻¹).normHammingDist (f (π (FreeGroup.of j)⁻¹)) =
            (1 : Equiv.Perm X).normHammingDist
              (f (π (FreeGroup.of j)⁻¹) * f (π (FreeGroup.of j))) := by
          rw [← normHammingDist_mul_right _ _ (f (π (FreeGroup.of j))), inv_mul_cancel]
        have hprod1 : (1 : Equiv.Perm X).normHammingDist
            (f (π (FreeGroup.of j)⁻¹) * f (π (FreeGroup.of j))) < δ := by
          simpa only [map_inv, inv_mul_cancel, hf1] using hprod
        have hρj : ρ (FreeGroup.of j) = f (π (FreeGroup.of j)) := FreeGroup.lift_apply_of
        rw [hρj]
        exact h1.trans_le hprod1.le
      · simpa [ρ, a] using hδ.le
    have htail_le : (ρ (FreeGroup.mk tail)).normHammingDist (f c) ≤ 2 * (tail.length : ℝ) * δ :=
      ih (fun k hk ↦ hpref (k + 1) (Nat.succ_le_succ hk))
        (fun p hp ↦ hgen p (List.mem_cons_of_mem _ hp))
    have hprod_ac : (f (a * c)).normHammingDist (f a * f c) < δ := hfE a ha_mem c hc_mem
    calc (ρ (if b then FreeGroup.of j else (FreeGroup.of j)⁻¹) *
            ρ (FreeGroup.mk tail)).normHammingDist (f (a * c))
      _ ≤ (ρ (if b then FreeGroup.of j else (FreeGroup.of j)⁻¹) *
              ρ (FreeGroup.mk tail)).normHammingDist (f a * f c) +
            (f a * f c).normHammingDist (f (a * c)) :=
        normHammingDist_triangle _ _ _
      _ ≤ ((ρ (if b then FreeGroup.of j else (FreeGroup.of j)⁻¹)).normHammingDist (f a) +
            (ρ (FreeGroup.mk tail)).normHammingDist (f c)) +
          (f (a * c)).normHammingDist (f a * f c) :=
        add_le_add (normHammingDist_mul_le_add _ _ _ _) (normHammingDist_comm _ _).le
      _ ≤ (δ + 2 * (tail.length : ℝ) * δ) + δ :=
        add_le_add (add_le_add hhead_le htail_le) hprod_ac.le
      _ = 2 * (((j, b) :: tail).length : ℝ) * δ := by
        simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
        ring

/-- Free-cover characterization of `Group.IsPStable` for finitely generated groups. -/
theorem isPStable_iff_freeGroup_surjective {I G : Type*} [Group G] [Fintype I]
    {π : FreeGroup I →* G} (hπ : Function.Surjective π) :
    IsPStable G ↔
      ∀ ε : ℝ, 0 < ε →
        ∃ (R : Finset (FreeGroup I)) (δ : ℝ),
          (∀ r ∈ R, π r = 1) ∧ 0 < δ ∧
            ∀ (X : Type) [Fintype X] (ρ : FreeGroup I →* Equiv.Perm X),
              relatorDefect R ρ < δ →
              ∃ ρ' : G →* Equiv.Perm X,
                ∑ i : I, (ρ (FreeGroup.of i)).normHammingDist (ρ' (π (FreeGroup.of i))) < ε := by
  classical
  constructor
  · intro hG ε hε
    let σ : G → FreeGroup I := Function.surjInv hπ
    have hσ : ∀ g : G, π (σ g) = g := Function.surjInv_eq hπ
    let S₀ : Finset G := Finset.univ.image (fun i : I ↦ π (FreeGroup.of i))
    let ε₀ : ℝ := ε / (2 * ((Fintype.card I : ℝ) + 1))
    have hε₀ : 0 < ε₀ := by positivity
    obtain ⟨E, δ₀, hδ₀, hE⟩ := hG S₀ ε₀ hε₀
    let R_mul : Finset (FreeGroup I) :=
      (E ×ˢ E).image fun p : G × G ↦ σ p.1 * σ p.2 * (σ (p.1 * p.2))⁻¹
    let R_gen : Finset (FreeGroup I) :=
      Finset.univ.image fun i : I ↦ (FreeGroup.of i)⁻¹ * σ (π (FreeGroup.of i))
    let R : Finset (FreeGroup I) := insert (σ 1) (R_mul ∪ R_gen)
    let δ : ℝ := min δ₀ (ε / (2 * ((Fintype.card I : ℝ) + 1)))
    have hδ : 0 < δ := lt_min hδ₀ (by positivity)
    refine ⟨R, δ, ?_, hδ, fun X _ ρ hρ ↦ ?_⟩
    · intro r hr
      simp only [R, Finset.mem_insert, Finset.mem_union, R_mul, R_gen, Finset.mem_image,
        Finset.mem_product, Finset.mem_univ, true_and] at hr
      rcases hr with rfl | ⟨⟨g, h⟩, _, rfl⟩ | ⟨i, rfl⟩
      · simp [hσ]
      · simp [hσ]
      · simp [hσ]
    · let f : G → Equiv.Perm X := fun g ↦ ρ (σ g)
      have hfE : ∀ g ∈ E, ∀ h ∈ E, (f (g * h)).normHammingDist (f g * f h) < δ₀ := by
        intro g hg h hh
        have hmem : σ g * σ h * (σ (g * h))⁻¹ ∈ R := by
          simp only [R, Finset.mem_insert, Finset.mem_union, R_mul, Finset.mem_image,
            Finset.mem_product]
          exact Or.inr (Or.inl ⟨(g, h), ⟨hg, hh⟩, rfl⟩)
        have hle : (ρ (σ g * σ h * (σ (g * h))⁻¹)).normHammingDist 1 ≤ relatorDefect R ρ :=
          Finset.single_le_sum (fun r _ ↦ normHammingDist_nonneg (ρ r) 1) hmem
        have heq : (f (g * h)).normHammingDist (f g * f h) =
            (ρ (σ g * σ h * (σ (g * h))⁻¹)).normHammingDist 1 := by
          simp only [f, map_mul, map_inv]
          rw [← normHammingDist_mul_right _ _ (ρ (σ (g * h)))⁻¹, mul_assoc, mul_inv_cancel,
            normHammingDist_comm]
        rw [heq]
        exact hle.trans_lt (hρ.trans_le (min_le_left _ _))
      obtain ⟨ρ', hρ'⟩ := hE X f hfE
      refine ⟨ρ', ?_⟩
      have hterm : ∀ i : I,
          (ρ (FreeGroup.of i)).normHammingDist (ρ' (π (FreeGroup.of i))) <
            ε / ((Fintype.card I : ℝ) + 1) := by
        intro i
        have hmem_gen : (FreeGroup.of i)⁻¹ * σ (π (FreeGroup.of i)) ∈ R := by
          simp only [R, Finset.mem_insert, Finset.mem_union, R_gen, Finset.mem_image,
            Finset.mem_univ, true_and]
          exact Or.inr (Or.inr ⟨i, rfl⟩)
        have hgen_le : (ρ (FreeGroup.of i)).normHammingDist (f (π (FreeGroup.of i))) <
            ε / (2 * ((Fintype.card I : ℝ) + 1)) := by
          have h1 : (ρ (FreeGroup.of i)).normHammingDist (ρ (σ (π (FreeGroup.of i)))) =
              (ρ ((FreeGroup.of i)⁻¹ * σ (π (FreeGroup.of i)))).normHammingDist 1 := by
            simp only [map_mul, map_inv]
            rw [← normHammingDist_mul_left (ρ (FreeGroup.of i))⁻¹, inv_mul_cancel,
              normHammingDist_comm]
          rw [show f (π (FreeGroup.of i)) = ρ (σ (π (FreeGroup.of i))) from rfl, h1]
          exact (Finset.single_le_sum (fun r _ ↦ normHammingDist_nonneg (ρ r) 1) hmem_gen).trans_lt
            (hρ.trans_le (min_le_right _ _))
        have hmem_S₀ : π (FreeGroup.of i) ∈ S₀ :=
          Finset.mem_image_of_mem _ (Finset.mem_univ i)
        calc (ρ (FreeGroup.of i)).normHammingDist (ρ' (π (FreeGroup.of i)))
          _ ≤ (ρ (FreeGroup.of i)).normHammingDist (f (π (FreeGroup.of i))) +
                (f (π (FreeGroup.of i))).normHammingDist (ρ' (π (FreeGroup.of i))) :=
            normHammingDist_triangle _ _ _
          _ < ε / (2 * ((Fintype.card I : ℝ) + 1)) + ε₀ := add_lt_add hgen_le (hρ' _ hmem_S₀)
          _ = ε / ((Fintype.card I : ℝ) + 1) := by
            dsimp only [ε₀]
            field_simp
            norm_num
      calc ∑ i : I, (ρ (FreeGroup.of i)).normHammingDist (ρ' (π (FreeGroup.of i)))
        _ ≤ ∑ _i : I, (ε / ((Fintype.card I : ℝ) + 1)) :=
          Finset.sum_le_sum fun i _ ↦ (hterm i).le
        _ = (Fintype.card I : ℝ) * (ε / ((Fintype.card I : ℝ) + 1)) := by simp
        _ < ε := by
          have hpos : (0 : ℝ) < (Fintype.card I : ℝ) + 1 := by positivity
          rw [mul_div_assoc', div_lt_iff₀ hpos]
          nlinarith
  · intro hFree S ε hε
    let w : G → FreeGroup I := Function.surjInv hπ
    have hw : ∀ g : G, π (w g) = g := Function.surjInv_eq hπ
    let L : ℕ := S.sup fun s : G ↦ (w s).toWord.length
    let ε₀ : ℝ := ε / (2 * ((L : ℝ) + 1))
    have hε₀ : 0 < ε₀ := by positivity
    obtain ⟨R, δ₀, hRker, hδ₀, hR⟩ := hFree ε₀ hε₀
    let M : ℕ := R.sup fun r : FreeGroup I ↦ r.toWord.length
    let W_all : Finset (FreeGroup I) := R ∪ S.image w
    let E_prefs : Finset G := W_all.biUnion fun u ↦
      (Finset.range (u.toWord.length + 1)).image fun k ↦ π (FreeGroup.mk (u.toWord.drop k))
    let E_gens : Finset G := Finset.univ.biUnion fun i : I ↦
      {π (FreeGroup.of i), π (FreeGroup.of i)⁻¹}
    let E : Finset G := insert 1 (E_prefs ∪ E_gens)
    let δ : ℝ := min (δ₀ / (8 * (((R.card : ℝ) * (M : ℝ)) + 1))) (ε / (16 * ((L : ℝ) + 1)))
    have hδ : 0 < δ := lt_min (by positivity) (by positivity)
    refine ⟨E, δ, hδ, fun X _ f hfE ↦ ?_⟩
    let f₀ : G → Equiv.Perm X := fun g ↦ if g = 1 then 1 else f g
    have hf₀1 : f₀ 1 = 1 := by simp [f₀]
    have hf₀_dist : ∀ g : G, (f g).normHammingDist (f₀ g) ≤ δ := by
      intro g
      by_cases hg1 : g = 1
      · subst hg1
        simp only [f₀, ↓reduceIte]
        have h11 : (f (1 * 1)).normHammingDist (f 1 * f 1) < δ :=
          hfE 1 (Finset.mem_insert_self _ _) 1 (Finset.mem_insert_self _ _)
        rw [mul_one, ← normHammingDist_mul_right _ _ (f 1)⁻¹, mul_assoc, mul_inv_cancel,
          mul_one, normHammingDist_comm] at h11
        exact h11.le
      · simpa [f₀, hg1] using hδ.le
    have hf₀E : ∀ g ∈ E, ∀ h ∈ E, (f₀ (g * h)).normHammingDist (f₀ g * f₀ h) < 4 * δ := by
      intro g hg h hh
      calc (f₀ (g * h)).normHammingDist (f₀ g * f₀ h)
        _ ≤ (f₀ (g * h)).normHammingDist (f (g * h)) +
              (f (g * h)).normHammingDist (f₀ g * f₀ h) := normHammingDist_triangle _ _ _
        _ ≤ (f (g * h)).normHammingDist (f₀ (g * h)) +
              ((f (g * h)).normHammingDist (f g * f h) +
                (f g * f h).normHammingDist (f₀ g * f₀ h)) := by
          rw [normHammingDist_comm (f₀ (g * h))]
          exact add_le_add_right (normHammingDist_triangle _ _ _) _
        _ < δ + (δ + (δ + δ)) := by
          refine add_lt_add_of_le_of_lt (hf₀_dist _) (add_lt_add_of_lt_of_le (hfE g hg h hh) ?_)
          exact le_trans (normHammingDist_mul_le_add (f g) (f h) (f₀ g) (f₀ h))
            (add_le_add (hf₀_dist g) (hf₀_dist h))
        _ = 4 * δ := by ring
    let ρ : FreeGroup I →* Equiv.Perm X := FreeGroup.lift fun i ↦ f₀ (π (FreeGroup.of i))
    have hword_err : ∀ u ∈ W_all,
        (ρ u).normHammingDist (f₀ (π u)) ≤ 2 * (u.toWord.length : ℝ) * (4 * δ) := by
      intro u hu
      have hsub := map_word_hamming_error_le π f₀ hf₀1 (by positivity) hf₀E u.toWord
        (fun k hk ↦ by
          apply Finset.mem_insert_of_mem
          apply Finset.mem_union_left
          rw [Finset.mem_biUnion]
          refine ⟨u, hu, Finset.mem_image.mpr
            ⟨k, Finset.mem_range.mpr (Nat.lt_succ_of_le hk), rfl⟩⟩)
        (fun p _ ↦ by
          refine ⟨?_, ?_⟩ <;>
          · apply Finset.mem_insert_of_mem
            apply Finset.mem_union_right
            rw [Finset.mem_biUnion]
            refine ⟨p.1, Finset.mem_univ _, ?_⟩
            simp)
      simpa only [FreeGroup.mk_toWord, ρ] using hsub
    have hdef : relatorDefect R ρ < δ₀ := by
      calc relatorDefect R ρ
        _ ≤ ∑ r ∈ R, (2 * (r.toWord.length : ℝ) * (4 * δ)) := by
          refine Finset.sum_le_sum fun r hr ↦ ?_
          have hr1 : π r = 1 := hRker r hr
          have hrW : r ∈ W_all := Finset.mem_union_left _ hr
          have h1 := hword_err r hrW
          rwa [hr1, hf₀1] at h1
        _ ≤ ∑ _r ∈ R, (8 * (M : ℝ) * δ) := by
          refine Finset.sum_le_sum fun r hr ↦ ?_
          have hrM : (r.toWord.length : ℝ) ≤ M :=
            Nat.cast_le.mpr (Finset.le_sup (f := fun r : FreeGroup I ↦ r.toWord.length) hr)
          nlinarith [hδ.le]
        _ = 8 * (((R.card : ℝ) * (M : ℝ)) * δ) := by
          simp only [Finset.sum_const, nsmul_eq_mul]
          ring
        _ < δ₀ := by
          have h1 : δ ≤ δ₀ / (8 * (((R.card : ℝ) * (M : ℝ)) + 1)) := min_le_left _ _
          have hpos : (0 : ℝ) < 8 * (((R.card : ℝ) * (M : ℝ)) + 1) := by positivity
          have h2 : 8 * (((R.card : ℝ) * (M : ℝ)) + 1) * δ ≤ δ₀ := by
            linarith [(le_div_iff₀ hpos).mp h1]
          have hnonneg : 0 ≤ (R.card : ℝ) * (M : ℝ) := by positivity
          nlinarith
    obtain ⟨ρ', hρ'⟩ := hR X ρ hdef
    refine ⟨ρ', fun s hs ↦ ?_⟩
    have hsW : w s ∈ W_all := Finset.mem_union_right _ (Finset.mem_image_of_mem w hs)
    have hws_len : ((w s).toWord.length : ℝ) ≤ L :=
      Nat.cast_le.mpr (Finset.le_sup (f := fun s : G ↦ (w s).toWord.length) hs)
    have h1 : (f s).normHammingDist (f₀ (π (w s))) ≤ δ := by
      rw [hw s]
      exact hf₀_dist s
    have h2 : (f₀ (π (w s))).normHammingDist (ρ (w s)) ≤ 2 * (L : ℝ) * (4 * δ) := by
      rw [normHammingDist_comm]
      exact (hword_err (w s) hsW).trans (by nlinarith [hδ.le])
    have h3 : (ρ (w s)).normHammingDist (ρ' (π (w s))) ≤ (L : ℝ) * ε₀ := by
      calc (ρ (w s)).normHammingDist (ρ' (π (w s)))
        _ = (ρ (w s)).normHammingDist ((ρ'.comp π) (w s)) := rfl
        _ ≤ ((w s).toWord.length : ℝ) * ∑ i ∈ ((w s).toWord.map Prod.fst).toFinset,
              (ρ (FreeGroup.of i)).normHammingDist ((ρ'.comp π) (FreeGroup.of i)) :=
          normHammingDist_lift_word_le ρ (ρ'.comp π) (w s)
        _ ≤ (L : ℝ) * ∑ i : I,
              (ρ (FreeGroup.of i)).normHammingDist (ρ' (π (FreeGroup.of i))) := by
          refine mul_le_mul hws_len (Finset.sum_le_univ_sum_of_nonneg fun i ↦
            normHammingDist_nonneg _ _) (Finset.sum_nonneg fun i _ ↦ normHammingDist_nonneg _ _)
            (Nat.cast_nonneg L)
        _ ≤ (L : ℝ) * ε₀ := mul_le_mul_of_nonneg_left hρ'.le (Nat.cast_nonneg L)
    rw [hw s] at h3
    have hδ_eps : δ ≤ ε / (16 * ((L : ℝ) + 1)) := min_le_right _ _
    have hposL : (0 : ℝ) < (L : ℝ) + 1 := by positivity
    have hL_eps0 : (L : ℝ) * ε₀ < ε / 2 := by
      dsimp only [ε₀]
      rw [mul_div_assoc', div_lt_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    have h4 : δ + 2 * (L : ℝ) * (4 * δ) < ε / 2 := by
      have hbound : (16 * ((L : ℝ) + 1)) * δ ≤ ε := by
        linarith [(le_div_iff₀ (by positivity)).mp hδ_eps]
      nlinarith [hδ.le]
    calc (f s).normHammingDist (ρ' s)
      _ ≤ (f s).normHammingDist (f₀ (π (w s))) + (f₀ (π (w s))).normHammingDist (ρ' s) :=
        normHammingDist_triangle _ _ _
      _ ≤ (f s).normHammingDist (f₀ (π (w s))) +
            ((f₀ (π (w s))).normHammingDist (ρ (w s)) + (ρ (w s)).normHammingDist (ρ' s)) :=
        add_le_add_right (normHammingDist_triangle _ _ _) _
      _ ≤ δ + (2 * (L : ℝ) * (4 * δ) + (L : ℝ) * ε₀) :=
        add_le_add h1 (add_le_add h2 h3)
      _ < ε / 2 + ε / 2 := by linarith
      _ = ε := add_halves ε

/-- Fixed-relator free-cover characterization of `Group.IsPStable` when `ker π` is normally
generated by a finite subset `R₀`. -/
theorem isPStable_iff_freeGroup_normalClosure {I G : Type*} [Group G] [Fintype I]
    {π : FreeGroup I →* G} (hπ : Function.Surjective π) {R₀ : Finset (FreeGroup I)}
    (hR₀ : Subgroup.normalClosure (R₀ : Set (FreeGroup I)) = MonoidHom.ker π) :
    IsPStable G ↔
      ∀ ε : ℝ, 0 < ε →
        ∃ δ : ℝ, 0 < δ ∧
          ∀ (X : Type) [Fintype X] (ρ : FreeGroup I →* Equiv.Perm X),
            relatorDefect R₀ ρ < δ →
            ∃ ρ' : G →* Equiv.Perm X,
              ∑ i : I,
                (ρ (FreeGroup.of i)).normHammingDist (ρ' (π (FreeGroup.of i))) < ε := by
  classical
  rw [isPStable_iff_freeGroup_surjective hπ]
  constructor
  · intro hFree ε hε
    obtain ⟨R, δ₁, hRker, hδ₁, hR⟩ := hFree ε hε
    have hR_mem : ∀ r ∈ R, r ∈ Subgroup.normalClosure (R₀ : Set (FreeGroup I)) := fun r hr ↦ by
      rw [hR₀, MonoidHom.mem_ker]
      exact hRker r hr
    choose M hM using fun r : R ↦
      exists_nat_normHammingDist_le_mul_relatorDefect R₀ (hR_mem r.1 r.2)
    let M_tot : ℕ := ∑ r : R, M r
    let δ : ℝ := δ₁ / ((M_tot : ℝ) + 1)
    have hδ : 0 < δ := by positivity
    refine ⟨δ, hδ, fun X _ ρ hρ ↦ hR X ρ ?_⟩
    calc relatorDefect R ρ
      _ = ∑ r : R, (ρ r.1).normHammingDist 1 := (Finset.sum_coe_sort R _).symm
      _ ≤ ∑ r : R, (M r : ℝ) * relatorDefect R₀ ρ :=
        Finset.sum_le_sum fun r _ ↦ hM r X ρ
      _ = (M_tot : ℝ) * relatorDefect R₀ ρ := by
        simp only [M_tot, Nat.cast_sum, Finset.sum_mul]
      _ ≤ (M_tot : ℝ) * δ :=
        mul_le_mul_of_nonneg_left hρ.le (Nat.cast_nonneg _)
      _ < δ₁ := by
        dsimp only [δ]
        rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
        nlinarith [relatorDefect_nonneg R₀ ρ]
  · intro hFixed ε hε
    obtain ⟨δ, hδ, h⟩ := hFixed ε hε
    refine ⟨R₀, δ, fun r hr ↦ ?_, hδ, h⟩
    rw [← MonoidHom.mem_ker, ← hR₀]
    exact Subgroup.subset_normalClosure hr

/-- Presentation invariance of linear P-stability across two finite relator sets normally
generating `ker π`. -/
theorem IsLinearlyPStableWith.of_normalClosure_eq {I G : Type*} [Group G] [Fintype I]
    {π : FreeGroup I →* G} {R₁ R₂ : Finset (FreeGroup I)}
    (h₁ : IsLinearlyPStableWith π R₁)
    (hR₂ : Subgroup.normalClosure (R₂ : Set (FreeGroup I)) = MonoidHom.ker π) :
    IsLinearlyPStableWith π R₂ := by
  classical
  rcases h₁ with ⟨hπ, hR₁, C, hC, hLin⟩
  have hmem : ∀ r ∈ R₁, r ∈ Subgroup.normalClosure (R₂ : Set (FreeGroup I)) := fun r hr ↦ by
    rw [hR₂, ← hR₁]
    exact Subgroup.subset_normalClosure hr
  choose M hM using fun r : R₁ ↦ exists_nat_normHammingDist_le_mul_relatorDefect R₂ (hmem r.1 r.2)
  let M_tot : ℕ := ∑ r : R₁, M r
  refine ⟨hπ, hR₂, C * ((M_tot : ℝ) + 1), by positivity, fun X _ ρ ↦ ?_⟩
  obtain ⟨ρ', hρ'⟩ := hLin X ρ
  refine ⟨ρ', hρ'.trans ?_⟩
  have hdef : relatorDefect R₁ ρ ≤ ((M_tot : ℝ) + 1) * relatorDefect R₂ ρ := by
    calc relatorDefect R₁ ρ
      _ = ∑ r : R₁, (ρ r.1).normHammingDist 1 := (Finset.sum_coe_sort R₁ _).symm
      _ ≤ ∑ r : R₁, (M r : ℝ) * relatorDefect R₂ ρ := Finset.sum_le_sum fun r _ ↦ hM r X ρ
      _ = (M_tot : ℝ) * relatorDefect R₂ ρ := by
        simp only [M_tot, Nat.cast_sum, Finset.sum_mul]
      _ ≤ ((M_tot : ℝ) + 1) * relatorDefect R₂ ρ := by
        nlinarith [relatorDefect_nonneg R₂ ρ]
  calc C * relatorDefect R₁ ρ
    _ ≤ C * (((M_tot : ℝ) + 1) * relatorDefect R₂ ρ) :=
      mul_le_mul_of_nonneg_left hdef hC.le
    _ = C * ((M_tot : ℝ) + 1) * relatorDefect R₂ ρ := by ring

/-- Every linearly P-stable group is P-stable. -/
theorem IsLinearlyPStable.isPStable {G : Type*} [Group G] (h : IsLinearlyPStable G) :
    IsPStable G := by
  rcases h with ⟨I, hI, π, R, hπ, hR, C, hC, hLin⟩
  rw [isPStable_iff_freeGroup_normalClosure hπ hR]
  intro ε hε
  refine ⟨ε / (C + 1), by positivity, fun X _ ρ hρ ↦ ?_⟩
  obtain ⟨ρ', hρ'⟩ := hLin X ρ
  refine ⟨ρ', hρ'.trans_lt ?_⟩
  calc C * relatorDefect R ρ
    _ ≤ C * (ε / (C + 1)) := mul_le_mul_of_nonneg_left hρ.le hC.le
    _ < ε := by
      rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
      nlinarith

/-- Every P-stable sofic group is residually finite (`Group.ResiduallyFinite`). -/
theorem IsPStable.residuallyFinite_of_isSofic {G : Type*} [Group G]
    (hP : IsPStable G) (hS : Group.IsSofic G) :
    Group.ResiduallyFinite G := by
  classical
  rw [Group.residuallyFinite_iff_exists_finiteIndexNormalSubgroup]
  intro g hg
  obtain ⟨E, δ, hδ, hE⟩ := hP {g} (1 / 3) (by norm_num)
  let F : Finset G := insert 1 (insert g E)
  let η : ℝ := min δ (1 / 3)
  have hη : 0 < η := lt_min hδ (by norm_num)
  obtain ⟨n, σ, hσ⟩ := hS.exists_isSoficApprox F hη
  have : NeZero n := ⟨Nat.ne_of_gt hσ.1⟩
  let f : G → Equiv.Perm (Fin n) := fun x ↦ σ x
  have hfE : ∀ a ∈ E, ∀ b ∈ E, (f (a * b)).normHammingDist (f a * f b) < δ := by
    intro a ha b hb
    have h1 := hσ.normHammingDist_lt (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem ha))
      (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hb))
    rw [normHammingDist_comm] at h1
    exact h1.trans_le (min_le_left _ _)
  obtain ⟨φ, hφ⟩ := hE (Fin n) f hfE
  have hφg : φ g ≠ 1 := by
    intro hφg1
    have hfg_dist : (f g).normHammingDist 1 > 2 / 3 := by
      have h2 := hσ.2.2.2 g (Finset.mem_insert_of_mem (Finset.mem_insert_self g E)) hg
      rw [permTrace_def] at h2
      have hη_le : η ≤ 1 / 3 := min_le_right _ _
      linarith
    have hclose : (f g).normHammingDist 1 < 1 / 3 := by
      have h3 := hφ g (Finset.mem_singleton_self g)
      rw [hφg1] at h3
      exact h3
    linarith
  have : (MonoidHom.ker φ).Normal := MonoidHom.normal_ker φ
  have : Finite (G ⧸ MonoidHom.ker φ) :=
    Finite.of_injective _ (QuotientGroup.kerLift_injective φ)
  have : (MonoidHom.ker φ).FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  exact ⟨⟨MonoidHom.ker φ, inferInstance, inferInstance⟩, fun hmem ↦ hφg hmem⟩

end FreeCoverCriteria

section FreeFiniteAndFreeProduct

/-- Every finitely generated free group `FreeGroup I` (`[Finite I]`) is linearly P-stable. -/
theorem isLinearlyPStable_freeGroup (I : Type*) [Finite I] :
    IsLinearlyPStable (FreeGroup I) := by
  have : Fintype I := Fintype.ofFinite I
  let e : I ≃ Fin (Fintype.card I) := Fintype.equivFin I
  let π : FreeGroup (Fin (Fintype.card I)) →* FreeGroup I :=
    (FreeGroup.freeGroupCongr e.symm).toMonoidHom
  refine ⟨Fin (Fintype.card I), inferInstance, π, ∅,
    (FreeGroup.freeGroupCongr e.symm).surjective, ?_, 1, zero_lt_one, fun X _ ρ ↦ ?_⟩
  · rw [Finset.coe_empty, Subgroup.normalClosure_empty, eq_comm, MonoidHom.ker_eq_bot_iff]
    exact (FreeGroup.freeGroupCongr e.symm).injective
  · refine ⟨ρ.comp (FreeGroup.freeGroupCongr e).toMonoidHom, ?_⟩
    simp [π, relatorDefect_def]

/-- Every finitely generated free group `FreeGroup I` (`[Finite I]`) is P-stable. -/
theorem isPStable_freeGroup (I : Type*) [Finite I] :
    IsPStable (FreeGroup I) :=
  (isLinearlyPStable_freeGroup I).isPStable

/-- The infinite cyclic group `Multiplicative ℤ` is P-stable. -/
theorem isPStable_multiplicative_int :
    IsPStable (Multiplicative ℤ) :=
  (isPStable_freeGroup Unit).of_mulEquiv FreeGroup.mulEquivIntOfUnique


end FreeFiniteAndFreeProduct

end Group
