module

public import PaperLib.Geometry.Metric.Diversity.Basic

import Mathlib.Data.Fin.Tuple.Sort

/-!
# Diversities of Negative Type, Möbius Characterization, and `δ_neg` Embeddings

This module develops the Wu–Bryant–Tupper theory of finite diversities and semidiversities of
negative type (`Metric.Semidiversity.IsNegativeType`, `Metric.Diversity.IsNegativeType`). On a
finite type `X`, a semidiversity `δ` has negative type if
`∑_{A ≠ ∅} ∑_{B ≠ ∅} x_A x_B δ(A ∪ B) ≤ 0` for every zero-sum vector `x` indexed by nonempty
subsets of `X`.

We prove closure of the negative-type cone under addition, nonnegative scaling, and pullbacks along
arbitrary maps between finite types; establish the supremum-functional negative-type inequality for
`(A, B) ↦ sSup (h '' (A ∪ B))`; construct the canonical negative-type model diversity
`Metric.negTypeModelDiversity` on `EuclideanSpace ℝ (Fin d)`; prove the Wu–Bryant–Tupper upward
Boolean Möbius characterization and isometric embedding characterization into
`negTypeModelDiversity`; deduce that every diversity on at most three points and every finite
`ℓ¹`-embeddable diversity has negative type; and construct an explicit symmetric four-point
diversity failing negative type.

## Main declarations

- `Metric.Semidiversity.IsNegativeType`, `Metric.Diversity.IsNegativeType`,
  `Metric.Semidiversity.isNegativeType_iff_finset`,
  `Metric.Diversity.isNegativeType_iff_finset`: negative-type predicates and `Finset` equivalences.
- `Metric.Semidiversity.IsNegativeType.add`, `Metric.Semidiversity.IsNegativeType.smul`,
  `Metric.Semidiversity.IsNegativeType.comap`,
  `Metric.finsum_mul_sSup_image_union_nonpos`: conic closure, pullback permanence, and the
  supremum-functional negative-type lemma.
- `Metric.negTypeModelDiversity`, `Metric.negTypeModelDiversity_eq_sum_sSup_add_sSup`,
  `Metric.Semidiversity.isNegativeType_comap_negTypeModelDiversity`,
  `Metric.Diversity.isNegativeType_of_isometricEmbedding_negTypeModelDiversity`:
  the canonical `δ_neg` model diversity on `EuclideanSpace ℝ (Fin d)` and negative type of its
  finite pullbacks.
- `Metric.Semidiversity.isNegativeType_iff_mobius`,
  `Metric.Diversity.isNegativeType_iff_mobius`: Wu–Bryant–Tupper Möbius subset-sum
  characterization.
- `Metric.Semidiversity.isNegativeType_iff_exists_isometricEmbedding`,
  `Metric.Diversity.isNegativeType_iff_exists_isometricEmbedding`: Wu–Bryant–Tupper isometric
  embedding characterization into `negTypeModelDiversity`.
- `Metric.Semidiversity.isNegativeType_of_natCard_le_three`,
  `Metric.Diversity.isNegativeType_of_natCard_le_three`,
  `Metric.l1ToNegTypeEmbedding`, `Metric.isIsometricEmbedding_l1ToNegTypeEmbedding`,
  `Metric.Diversity.isNegativeType_of_exists_isometricEmbedding_l1Diversity`,
  `Metric.fourPointNonNegTypeDiversity`, `Metric.isSymmetric_fourPointNonNegTypeDiversity`,
  `Metric.not_isNegativeType_fourPointNonNegTypeDiversity`: corollaries and four-point sharpness
  witness.
-/

@[expose] public section

open scoped NNReal

namespace Metric

/-! ### Negative-Type Definitions and `Finset` Equivalence -/

/-- A semidiversity `δ` on a type `X` is of *negative type* (Wu–Bryant–Tupper) if for every
finitely-supported zero-sum weight `x` on finite nonempty subsets of `X`,
`∑_{A ≠ ∅} ∑_{B ≠ ∅} x_A x_B δ(A ∪ B) ≤ 0`. -/
def Semidiversity.IsNegativeType {X : Type*} (δ : Semidiversity X) : Prop :=
  ∀ x : {A : Set X // A.Finite ∧ A.Nonempty} → ℝ,
    (Function.support x).Finite →
      (∑ᶠ A, x A) = 0 → (∑ᶠ A, ∑ᶠ B, x A * x B * δ (A.1 ∪ B.1)) ≤ 0

theorem Semidiversity.isNegativeType_def {X : Type*} (δ : Semidiversity X) :
    δ.IsNegativeType =
      (∀ x : {A : Set X // A.Finite ∧ A.Nonempty} → ℝ,
        (Function.support x).Finite →
          (∑ᶠ A, x A) = 0 → (∑ᶠ A, ∑ᶠ B, x A * x B * δ (A.1 ∪ B.1)) ≤ 0) := rfl

@[simp, grind =]
theorem Semidiversity.isNegativeType_iff {X : Type*} {δ : Semidiversity X} :
    δ.IsNegativeType ↔
      ∀ x : {A : Set X // A.Finite ∧ A.Nonempty} → ℝ,
        (Function.support x).Finite →
          (∑ᶠ A, x A) = 0 → (∑ᶠ A, ∑ᶠ B, x A * x B * δ (A.1 ∪ B.1)) ≤ 0 := Iff.rfl

/-- A diversity `δ` on a type `X` is of *negative type* if its underlying semidiversity is
of negative type. -/
def Diversity.IsNegativeType {X : Type*} (δ : Diversity X) : Prop :=
  δ.toSemidiversity.IsNegativeType

theorem Diversity.isNegativeType_def {X : Type*} (δ : Diversity X) :
    δ.IsNegativeType = δ.toSemidiversity.IsNegativeType := rfl

@[simp, grind =]
theorem Diversity.isNegativeType_iff {X : Type*} {δ : Diversity X} :
    δ.IsNegativeType ↔ δ.toSemidiversity.IsNegativeType := Iff.rfl

/-- On a finite type `X`, `Semidiversity.IsNegativeType` is equivalent to nonpositivity of the
union quadratic form over all zero-sum vectors indexed by nonempty subsets of `X`. -/
theorem Semidiversity.isNegativeType_iff_of_finite {X : Type*} [Finite X]
    {δ : Semidiversity X} :
    δ.IsNegativeType ↔
      ∀ x : {A : Set X // A.Nonempty} → ℝ,
        (∑ᶠ A, x A) = 0 → (∑ᶠ A, ∑ᶠ B, x A * x B * δ (A.1 ∪ B.1)) ≤ 0 := by
  let e : {A : Set X // A.Finite ∧ A.Nonempty} ≃ {A : Set X // A.Nonempty} :=
    { toFun := fun A ↦ ⟨A.1, A.2.2⟩
      invFun := fun A ↦ ⟨A.1, A.1.toFinite, A.2⟩
      left_inv := fun A ↦ Subtype.ext rfl
      right_inv := fun A ↦ Subtype.ext rfl }
  rw [Semidiversity.isNegativeType_iff]
  constructor
  · intro h x hx
    have hx' : (∑ᶠ A, x (e A)) = 0 := by rwa [finsum_comp_equiv e]
    have hq := h (fun A ↦ x (e A)) (Set.toFinite _) hx'
    have heq : (∑ᶠ A, ∑ᶠ B, x (e A) * x (e B) * δ (A.1 ∪ B.1)) =
        ∑ᶠ A : {A : Set X // A.Nonempty}, ∑ᶠ B : {A : Set X // A.Nonempty},
          x A * x B * δ (A.1 ∪ B.1) := by
      have h1 : (fun A : {A : Set X // A.Finite ∧ A.Nonempty} ↦
          ∑ᶠ B : {B : Set X // B.Finite ∧ B.Nonempty}, x (e A) * x (e B) * δ (A.1 ∪ B.1)) =
          fun A ↦ ∑ᶠ B : {B : Set X // B.Nonempty}, x (e A) * x B * δ ((e A).1 ∪ B.1) := by
        ext A
        exact finsum_comp_equiv e (f := fun B ↦ x (e A) * x B * δ ((e A).1 ∪ B.1))
      rw [h1]
      exact finsum_comp_equiv e (f := fun A ↦ ∑ᶠ B, x A * x B * δ (A.1 ∪ B.1))
    rwa [← heq]
  · intro h x _ hx
    have hx' : (∑ᶠ A, x (e.symm A)) = 0 := by rwa [finsum_comp_equiv e.symm]
    have hq := h (fun A ↦ x (e.symm A)) hx'
    have heq : (∑ᶠ A : {A : Set X // A.Nonempty}, ∑ᶠ B : {B : Set X // B.Nonempty},
        x (e.symm A) * x (e.symm B) * δ (A.1 ∪ B.1)) =
        ∑ᶠ A, ∑ᶠ B, x A * x B * δ (A.1 ∪ B.1) := by
      have h1 : (fun A : {A : Set X // A.Nonempty} ↦
          ∑ᶠ B : {B : Set X // B.Nonempty}, x (e.symm A) * x (e.symm B) * δ (A.1 ∪ B.1)) =
          fun A ↦ ∑ᶠ B, x (e.symm A) * x B * δ ((e.symm A).1 ∪ B.1) := by
        ext A
        exact finsum_comp_equiv e.symm (f := fun B ↦ x (e.symm A) * x B * δ ((e.symm A).1 ∪ B.1))
      rw [h1]
      exact finsum_comp_equiv e.symm (f := fun A ↦ ∑ᶠ B, x A * x B * δ (A.1 ∪ B.1))
    rwa [← heq]

section FintypeEquiv

private noncomputable def nonemptyFinsetEquivSet (X : Type*) [Finite X] :
    {A : Finset X // A.Nonempty} ≃ {A : Set X // A.Nonempty} where
  toFun A := ⟨(A.1 : Set X), Finset.coe_nonempty.mpr A.2⟩
  invFun A := ⟨(Set.toFinite A.1).toFinset, (Set.toFinite A.1).toFinset_nonempty.mpr A.2⟩
  left_inv A := Subtype.ext (by ext u; simp)
  right_inv A := Subtype.ext (Set.Finite.coe_toFinset _)

private lemma finsum_nonemptySet_eq_sum {X : Type*} [Fintype X]
    (f : {A : Set X // A.Nonempty} → ℝ) :
    (∑ᶠ A, f A) = ∑ A : {A : Finset X // A.Nonempty}, f (nonemptyFinsetEquivSet X A) := by
  rw [← finsum_comp_equiv (nonemptyFinsetEquivSet X), finsum_eq_sum_of_fintype]

private lemma finsum_nonemptySet_quad_eq_sum {X : Type*} [Fintype X] (K : Set X → Set X → ℝ)
    (x : {A : Set X // A.Nonempty} → ℝ) :
    (∑ᶠ A, ∑ᶠ B, x A * x B * K A.1 B.1) =
      ∑ A : {A : Finset X // A.Nonempty}, ∑ B : {A : Finset X // A.Nonempty},
        x (nonemptyFinsetEquivSet X A) * x (nonemptyFinsetEquivSet X B) *
          K (A.1 : Set X) (B.1 : Set X) := by
  rw [finsum_nonemptySet_eq_sum]
  refine Finset.sum_congr rfl fun A _ ↦ ?_
  rw [finsum_nonemptySet_eq_sum]; rfl

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- Equivalence of `Semidiversity.IsNegativeType` with finite sums over nonempty `Finset X`
subsets. -/
theorem Semidiversity.isNegativeType_iff_finset (δ : Semidiversity X) :
    δ.IsNegativeType ↔
      ∀ x : {A : Finset X // A.Nonempty} → ℝ,
        (∑ A, x A) = 0 →
          (∑ A, ∑ B, x A * x B * δ ((A.1 ∪ B.1 : Finset X) : Set X)) ≤ 0 := by
  rw [Semidiversity.isNegativeType_iff_of_finite]
  constructor
  · intro h x hx
    let x' : {A : Set X // A.Nonempty} → ℝ := fun A ↦ x ((nonemptyFinsetEquivSet X).symm A)
    have hx' : (∑ᶠ A, x' A) = 0 := by
      rw [finsum_nonemptySet_eq_sum]
      simpa only [x', Equiv.symm_apply_apply] using hx
    have hq := h x' hx'
    rw [finsum_nonemptySet_quad_eq_sum (fun S T ↦ δ (S ∪ T)) x'] at hq
    refine le_trans (le_of_eq ?_) hq
    exact Finset.sum_congr rfl fun A _ ↦ Finset.sum_congr rfl fun B _ ↦ by
      simp only [x', Equiv.symm_apply_apply, Finset.coe_union]
  · intro h x hx
    let y : {A : Finset X // A.Nonempty} → ℝ := fun A ↦ x (nonemptyFinsetEquivSet X A)
    have hy : (∑ A, y A) = 0 := by rw [← finsum_nonemptySet_eq_sum]; exact hx
    rw [finsum_nonemptySet_quad_eq_sum (fun S T ↦ δ (S ∪ T)) x]
    refine le_trans (le_of_eq ?_) (h y hy)
    exact Finset.sum_congr rfl fun A _ ↦ Finset.sum_congr rfl fun B _ ↦ by
      simp only [y, Finset.coe_union]

/-- Equivalence of `Diversity.IsNegativeType` with finite sums over nonempty `Finset X` subsets. -/
theorem Diversity.isNegativeType_iff_finset (δ : Diversity X) :
    δ.IsNegativeType ↔
      ∀ x : {A : Finset X // A.Nonempty} → ℝ,
        (∑ A, x A) = 0 →
          (∑ A, ∑ B, x A * x B * δ ((A.1 ∪ B.1 : Finset X) : Set X)) ≤ 0 :=
  δ.toSemidiversity.isNegativeType_iff_finset

end FintypeEquiv

/-! ### Conic Closure and Pullback Invariance -/

section ConeClosure

variable {X Y : Type*} [Finite X] [Finite Y]

/-- The zero semidiversity on a finite type has negative type. -/
theorem Semidiversity.IsNegativeType.zero : (0 : Semidiversity X).IsNegativeType := by
  cases nonempty_fintype X; classical
  rw [Semidiversity.isNegativeType_iff_finset]; intro _ _; simp

/-- Negative-type semidiversities are closed under addition. -/
theorem Semidiversity.IsNegativeType.add {δ₁ δ₂ : Semidiversity X}
    (h₁ : δ₁.IsNegativeType) (h₂ : δ₂.IsNegativeType) : (δ₁ + δ₂).IsNegativeType := by
  cases nonempty_fintype X; classical
  rw [Semidiversity.isNegativeType_iff_finset] at h₁ h₂ ⊢
  intro x hx
  have hsplit : (∑ A : {A : Finset X // A.Nonempty}, ∑ B : {A : Finset X // A.Nonempty},
      x A * x B * (δ₁ + δ₂) ((A.1 ∪ B.1 : Finset X) : Set X)) =
      (∑ A, ∑ B, x A * x B * δ₁ ((A.1 ∪ B.1 : Finset X) : Set X)) +
      (∑ A, ∑ B, x A * x B * δ₂ ((A.1 ∪ B.1 : Finset X) : Set X)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun A _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun B _ ↦ by rw [Semidiversity.add_apply]; ring
  rw [hsplit]; exact add_nonpos (h₁ x hx) (h₂ x hx)

/-- Negative-type semidiversities are closed under nonnegative scalar multiplication. -/
theorem Semidiversity.IsNegativeType.smul (c : ℝ≥0) {δ : Semidiversity X}
    (hδ : δ.IsNegativeType) : (c • δ).IsNegativeType := by
  cases nonempty_fintype X; classical
  rw [Semidiversity.isNegativeType_iff_finset] at hδ ⊢
  intro x hx
  have hfactor : (∑ A : {A : Finset X // A.Nonempty}, ∑ B : {A : Finset X // A.Nonempty},
      x A * x B * (c • δ) ((A.1 ∪ B.1 : Finset X) : Set X)) =
      (c : ℝ) * (∑ A, ∑ B, x A * x B * δ ((A.1 ∪ B.1 : Finset X) : Set X)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun A _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun B _ ↦ by rw [Semidiversity.smul_apply]; ring
  rw [hfactor]; exact mul_nonpos_of_nonneg_of_nonpos c.coe_nonneg (hδ x hx)

/-- Pullback of a negative-type semidiversity along ANY map `φ : X → Y` between finite types has
negative type. -/
theorem Semidiversity.IsNegativeType.comap (φ : X → Y) {δ : Semidiversity Y}
    (hδ : δ.IsNegativeType) : (δ.comap φ).IsNegativeType := by
  cases nonempty_fintype X; cases nonempty_fintype Y; classical
  rw [Semidiversity.isNegativeType_iff_finset] at hδ ⊢
  intro x hx
  let img : {A : Finset X // A.Nonempty} → {C : Finset Y // C.Nonempty} :=
    fun A ↦ ⟨A.1.image φ, A.2.image φ⟩
  let y : {C : Finset Y // C.Nonempty} → ℝ :=
    fun C ↦ ∑ A ∈ Finset.univ.filter (fun A ↦ img A = C), x A
  have hy : (∑ C, y C) = 0 := by
    dsimp only [y]; rw [Finset.sum_fiberwise Finset.univ img x]; exact hx
  have hquad : (∑ A, ∑ B, x A * x B * (δ.comap φ) ((A.1 ∪ B.1 : Finset X) : Set X)) =
      ∑ C, ∑ D, y C * y D * δ ((C.1 ∪ D.1 : Finset Y) : Set Y) := by
    calc (∑ A, ∑ B, x A * x B * (δ.comap φ) ((A.1 ∪ B.1 : Finset X) : Set X))
        = ∑ A, ∑ B, x A * x B * δ (((img A).1 ∪ (img B).1 : Finset Y) : Set Y) :=
          Finset.sum_congr rfl fun A _ ↦ Finset.sum_congr rfl fun B _ ↦ by
            rw [Semidiversity.comap_apply_of_finite _ _ (Set.toFinite _), Finset.coe_union,
              Set.image_union]; simp [img]
      _ = ∑ C, ∑ A ∈ Finset.univ.filter (fun A ↦ img A = C),
            ∑ B, x A * x B * δ (((img A).1 ∪ (img B).1 : Finset Y) : Set Y) := by
          rw [← Finset.sum_fiberwise Finset.univ img]
      _ = ∑ C, ∑ D, y C * y D * δ ((C.1 ∪ D.1 : Finset Y) : Set Y) := by
          refine Finset.sum_congr rfl fun C _ ↦ ?_
          calc ∑ A ∈ Finset.univ.filter (fun A ↦ img A = C),
                ∑ B, x A * x B * δ (((img A).1 ∪ (img B).1 : Finset Y) : Set Y)
              = ∑ A ∈ Finset.univ.filter (fun A ↦ img A = C),
                  ∑ D, ∑ B ∈ Finset.univ.filter (fun B ↦ img B = D),
                    x A * x B * δ ((C.1 ∪ D.1 : Finset Y) : Set Y) :=
                Finset.sum_congr rfl fun A hA ↦ by
                  rw [← Finset.sum_fiberwise Finset.univ img]
                  exact Finset.sum_congr rfl fun D _ ↦ Finset.sum_congr rfl fun B hB ↦ by
                    rw [(Finset.mem_filter.mp hA).2, (Finset.mem_filter.mp hB).2]
            _ = ∑ D, ∑ A ∈ Finset.univ.filter (fun A ↦ img A = C),
                  ∑ B ∈ Finset.univ.filter (fun B ↦ img B = D),
                    x A * x B * δ ((C.1 ∪ D.1 : Finset Y) : Set Y) := Finset.sum_comm
            _ = ∑ D, y C * y D * δ ((C.1 ∪ D.1 : Finset Y) : Set Y) :=
                Finset.sum_congr rfl fun D _ ↦ by
                  dsimp only [y]; rw [Finset.sum_mul, Finset.sum_mul]
                  refine Finset.sum_congr rfl fun A _ ↦ ?_
                  rw [Finset.mul_sum, Finset.sum_mul]
  rw [hquad]; exact hδ y hy

/-- Isometric embeddings between finite semidiversities pull back negative type. -/
theorem Semidiversity.IsNegativeType.of_isIsometricEmbedding {φ : X → Y}
    {δ₁ : Semidiversity X} {δ₂ : Semidiversity Y}
    (hφ : Semidiversity.IsIsometricEmbedding φ δ₁ δ₂) (hδ₂ : δ₂.IsNegativeType) :
    δ₁.IsNegativeType := by
  rw [Semidiversity.isIsometricEmbedding_iff_eq_comap.mp hφ]; exact hδ₂.comap φ

/-- Negative-type diversities are closed under addition. -/
theorem Diversity.IsNegativeType.add {δ₁ δ₂ : Diversity X}
    (h₁ : δ₁.IsNegativeType) (h₂ : δ₂.IsNegativeType) : (δ₁ + δ₂).IsNegativeType :=
  Semidiversity.IsNegativeType.add h₁ h₂

/-- Negative-type diversities are closed under positive scaling. -/
theorem Diversity.IsNegativeType.scalePos {δ : Diversity X} (c : ℝ) (hc : 0 < c)
    (hδ : δ.IsNegativeType) : (δ.scalePos c hc).IsNegativeType := by
  rw [Diversity.isNegativeType_iff, Diversity.scalePos_def]; exact hδ.smul (NNReal.mk c hc.le)

/-- Isometric embeddings between finite diversities pull back negative type. -/
theorem Diversity.IsNegativeType.of_isIsometricEmbedding {φ : X → Y}
    {δ₁ : Diversity X} {δ₂ : Diversity Y}
    (hφ : Diversity.IsIsometricEmbedding φ δ₁ δ₂) (hδ₂ : δ₂.IsNegativeType) :
    δ₁.IsNegativeType :=
  Semidiversity.IsNegativeType.of_isIsometricEmbedding hφ hδ₂

end ConeClosure

/-! ### Supremum-Functional Negative-Type Lemma -/

section MaxFunctional

private lemma fin_telescope : ∀ {m : ℕ} (v : Fin (m + 1) → ℝ) (r : Fin (m + 1)),
    v r = v (Fin.last m) -
      ∑ k : Fin m, (v k.succ - v k.castSucc) * (if r ≤ k.castSucc then 1 else 0)
  | 0, v, r => by
    have hr : r = Fin.last 0 := Fin.eq_zero r; subst hr; simp
  | m + 1, v, r => by
    rcases Fin.lastCases (motive := fun x ↦
      x = Fin.last (m + 1) ∨ ∃ r' : Fin (m + 1), x = r'.castSucc)
      (Or.inl rfl) (fun r' ↦ Or.inr ⟨r', rfl⟩) r with rfl | ⟨r', rfl⟩
    · have hfalse : ∀ k : Fin (m + 1), ¬ Fin.last (m + 1) ≤ k.castSucc := fun k hk ↦
        not_lt_of_ge hk (Fin.castSucc_lt_last k)
      simp [hfalse]
    · rw [Fin.sum_univ_castSucc]
      have hlast : r'.castSucc ≤ (Fin.last m).castSucc :=
        Fin.castSucc_le_castSucc_iff.mpr (Fin.le_last r')
      have ih := fin_telescope (v ∘ Fin.castSucc) r'
      simp only [Function.comp_apply] at ih
      have hcongr : (∑ i : Fin m, (v i.castSucc.succ - v i.castSucc.castSucc) *
          (if r'.castSucc ≤ i.castSucc.castSucc then (1 : ℝ) else 0)) =
          ∑ i : Fin m, (v i.succ.castSucc - v i.castSucc.castSucc) *
            (if r' ≤ i.castSucc then (1 : ℝ) else 0) :=
        Finset.sum_congr rfl fun i _ ↦ by
          rw [Fin.succ_castSucc, if_congr Fin.castSucc_le_castSucc_iff rfl rfl]
      rw [hcongr, ite_eq_left hlast, mul_one, Fin.succ_last]; linarith

private lemma sum_mul_sSup_fin_nonpos {m : ℕ} (v : Fin (m + 1) → ℝ) (hv : Monotone v)
    (y : {S : Finset (Fin (m + 1)) // S.Nonempty} → ℝ) (hy : (∑ S, y S) = 0) :
    (∑ S, ∑ T, y S * y T * sSup (v '' ((S.1 ∪ T.1 : Finset (Fin (m + 1))) :
      Set (Fin (m + 1))))) ≤ 0 := by
  have hsSup : ∀ U : Finset (Fin (m + 1)), ∀ hU : U.Nonempty,
      sSup (v '' (U : Set (Fin (m + 1)))) = v (U.max' hU) := fun U hU ↦ by
    refine le_antisymm ?_
      (le_csSup (U.finite_toSet.image v).bddAbove ⟨U.max' hU, Finset.max'_mem U hU, rfl⟩)
    refine csSup_le ((Finset.coe_nonempty.mpr hU).image v) ?_
    rintro r ⟨j, hj, rfl⟩; exact hv (Finset.le_max' U j hj)
  have hmax_union : ∀ (S T : {S : Finset (Fin (m + 1)) // S.Nonempty}) (c : Fin (m + 1)),
      ((S.1 ∪ T.1).max' (S.2.mono Finset.subset_union_left) ≤ c) ↔
        (S.1.max' S.2 ≤ c ∧ T.1.max' T.2 ≤ c) := fun S T c ↦ by
    simp only [Finset.max'_le_iff, Finset.mem_union]
    exact ⟨fun h ↦ ⟨fun a ha ↦ h a (Or.inl ha), fun b hb ↦ h b (Or.inr hb)⟩,
      fun ⟨h₁, h₂⟩ x hx ↦ hx.elim (h₁ x) (h₂ x)⟩
  have hid : (∑ S, ∑ T, y S * y T *
      sSup (v '' ((S.1 ∪ T.1 : Finset (Fin (m + 1))) : Set (Fin (m + 1))))) =
      - ∑ k : Fin m, (v k.succ - v k.castSucc) *
        (∑ S, if S.1.max' S.2 ≤ k.castSucc then y S else 0) ^ 2 := by
    have h1 : ∀ S T : {S : Finset (Fin (m + 1)) // S.Nonempty},
        y S * y T * sSup (v '' ((S.1 ∪ T.1 : Finset (Fin (m + 1))) : Set (Fin (m + 1)))) =
        y S * y T * v (Fin.last m) -
          ∑ k : Fin m, (v k.succ - v k.castSucc) *
            ((if S.1.max' S.2 ≤ k.castSucc then y S else 0) *
             (if T.1.max' T.2 ≤ k.castSucc then y T else 0)) := fun S T ↦ by
      rw [hsSup (S.1 ∪ T.1) (S.2.mono Finset.subset_union_left),
        fin_telescope v ((S.1 ∪ T.1).max' (S.2.mono Finset.subset_union_left)),
        mul_sub, Finset.mul_sum]
      congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [if_congr (hmax_union S T k.castSucc) rfl rfl]
      by_cases hS : S.1.max' S.2 ≤ k.castSucc <;> by_cases hT : T.1.max' T.2 ≤ k.castSucc <;>
        simp [hS, hT]; ring
    simp_rw [h1, Finset.sum_sub_distrib]
    have hfirst : (∑ S, ∑ T, y S * y T * v (Fin.last m)) = 0 := by
      have : (∑ S, ∑ T, y S * y T * v (Fin.last m)) =
          (∑ S, y S) * (∑ T, y T) * v (Fin.last m) := by
        rw [Finset.sum_mul, Finset.sum_mul]
        exact Finset.sum_congr rfl fun S _ ↦ by rw [Finset.mul_sum, Finset.sum_mul]
      rw [this, hy, zero_mul, zero_mul]
    rw [hfirst, zero_sub]; congr 1
    calc (∑ S, ∑ T, ∑ k : Fin m, (v k.succ - v k.castSucc) *
            ((if S.1.max' S.2 ≤ k.castSucc then y S else 0) *
             (if T.1.max' T.2 ≤ k.castSucc then y T else 0)))
        = ∑ k : Fin m, ∑ S, ∑ T, (v k.succ - v k.castSucc) *
            ((if S.1.max' S.2 ≤ k.castSucc then y S else 0) *
             (if T.1.max' T.2 ≤ k.castSucc then y T else 0)) :=
          (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm).trans Finset.sum_comm
      _ = ∑ k : Fin m, (v k.succ - v k.castSucc) *
            (∑ S, if S.1.max' S.2 ≤ k.castSucc then y S else 0) ^ 2 :=
          Finset.sum_congr rfl fun k _ ↦ by
            rw [sq, Finset.sum_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun S _ ↦ ?_
            rw [Finset.mul_sum, Finset.mul_sum]
  rw [hid, neg_nonpos]
  exact Finset.sum_nonneg fun k _ ↦ mul_nonneg (sub_nonneg.mpr (hv (Fin.castSucc_le_succ k)))
    (sq_nonneg _)

/-- **Supremum-functional negative-type inequality**: on any finite type `X`, for any `h : X → ℝ`
and any zero-sum vector `x` indexed by nonempty subsets of `X`,
`∑_{A ≠ ∅} ∑_{B ≠ ∅} x_A x_B sSup (h '' (A ∪ B)) ≤ 0`. -/
theorem finsum_mul_sSup_image_union_nonpos {X : Type*} [Finite X] (h : X → ℝ)
    {x : {A : Set X // A.Nonempty} → ℝ} (hx : (∑ᶠ A, x A) = 0) :
    (∑ᶠ A, ∑ᶠ B, x A * x B * sSup (h '' (A.1 ∪ B.1))) ≤ 0 := by
  cases nonempty_fintype X; classical
  rw [finsum_nonemptySet_eq_sum] at hx
  rw [finsum_nonemptySet_quad_eq_sum (fun S T ↦ sSup (h '' (S ∪ T))) x]
  by_cases hemp : IsEmpty X
  · have : IsEmpty {A : Finset X // A.Nonempty} := ⟨fun ⟨_, a, _⟩ ↦ hemp.false a⟩
    simp
  · rw [not_isEmpty_iff] at hemp
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (@Fintype.card_ne_zero X _ hemp)
    let e₀ : Fin (m + 1) ≃ X := (Fintype.equivFinOfCardEq hm).symm
    let e : Fin (m + 1) ≃ X := (Tuple.sort (h ∘ e₀)).trans e₀
    have hv : Monotone (h ∘ e) := Tuple.monotone_sort (h ∘ e₀)
    let fe : {S : Finset (Fin (m + 1)) // S.Nonempty} ≃ {A : Finset X // A.Nonempty} :=
      { toFun := fun S ↦ ⟨S.1.map e.toEmbedding, S.2.map⟩
        invFun := fun A ↦ ⟨A.1.map e.symm.toEmbedding, A.2.map⟩
        left_inv := fun S ↦ Subtype.ext (by ext j; simp)
        right_inv := fun A ↦ Subtype.ext (by ext u; simp) }
    let y : {S : Finset (Fin (m + 1)) // S.Nonempty} → ℝ :=
      fun S ↦ x (nonemptyFinsetEquivSet X (fe S))
    have hy : (∑ S, y S) = 0 := by rw [← hx]; exact Fintype.sum_equiv fe y _ fun _ ↦ rfl
    have heq : (∑ A : {A : Finset X // A.Nonempty}, ∑ B : {A : Finset X // A.Nonempty},
        x (nonemptyFinsetEquivSet X A) * x (nonemptyFinsetEquivSet X B) *
          sSup (h '' ((A.1 : Set X) ∪ (B.1 : Set X)))) =
        ∑ S, ∑ T, y S * y T *
          sSup ((h ∘ e) '' ((S.1 ∪ T.1 : Finset (Fin (m + 1))) : Set (Fin (m + 1)))) := by
      rw [← fe.sum_comp]
      refine Finset.sum_congr rfl fun S _ ↦ ?_
      rw [← fe.sum_comp]
      refine Finset.sum_congr rfl fun T _ ↦ ?_
      have himg : h '' (((fe S).1 : Set X) ∪ ((fe T).1 : Set X)) =
          (h ∘ e) '' ((S.1 ∪ T.1 : Finset (Fin (m + 1))) : Set (Fin (m + 1))) := by
        have hS : ((fe S).1 : Set X) = e '' (S.1 : Set (Fin (m + 1))) :=
          Finset.coe_map e.toEmbedding S.1
        have hT : ((fe T).1 : Set X) = e '' (T.1 : Set (Fin (m + 1))) :=
          Finset.coe_map e.toEmbedding T.1
        rw [hS, hT, ← Set.image_union, Set.image_image, Finset.coe_union]; rfl
      rw [himg]
    rw [heq]; exact sum_mul_sSup_fin_nonpos (h ∘ e) hv y hy

end MaxFunctional

/-! ### Canonical Negative-Type Model Diversity `δ_neg` -/

section NegTypeModel

private lemma neg_sInf_image_eq_sSup_neg {Y : Type*} (g : Y → ℝ) {A : Set Y}
    (hA : A.Finite) (hAne : A.Nonempty) :
    - sInf (g '' A) = sSup ((fun a ↦ - g a) '' A) := by
  classical
  have hSfin : (g '' A).Finite := hA.image g
  have hSne : (g '' A).Nonempty := hAne.image g
  let F := hSfin.toFinset
  have hFne : F.Nonempty := hSfin.toFinset_nonempty.mpr hSne
  have hmin_mem : F.min' hFne ∈ g '' A := hSfin.mem_toFinset.mp (Finset.min'_mem F hFne)
  rw [le_antisymm (csInf_le hSfin.bddBelow hmin_mem)
    (le_csInf hSne fun x hx ↦ Finset.min'_le F x (hSfin.mem_toFinset.mpr hx))]
  rcases hmin_mem with ⟨amin, hamin, hgmin⟩
  refine le_antisymm
    (le_csSup (hA.image _).bddAbove ⟨amin, hamin, by dsimp; rw [hgmin]⟩) ?_
  refine csSup_le (hAne.image _) ?_
  rintro r ⟨a, ha, rfl⟩
  linarith [Finset.min'_le F (g a) (hSfin.mem_toFinset.mpr ⟨a, ha, rfl⟩)]

private lemma sSup_image_union_sub_le {Y : Type*} (g : Y → ℝ) {A B : Set Y}
    (hA : A.Finite) (hB : B.Finite) {x₀ : Y} (hx₀A : x₀ ∈ A) (hx₀B : x₀ ∈ B) :
    sSup (g '' (A ∪ B)) - g x₀ ≤ (sSup (g '' A) - g x₀) + (sSup (g '' B) - g x₀) := by
  have hA0 : 0 ≤ sSup (g '' A) - g x₀ :=
    sub_nonneg.mpr (le_csSup (hA.image g).bddAbove ⟨x₀, hx₀A, rfl⟩)
  have hB0 : 0 ≤ sSup (g '' B) - g x₀ :=
    sub_nonneg.mpr (le_csSup (hB.image g).bddAbove ⟨x₀, hx₀B, rfl⟩)
  have hub : sSup (g '' (A ∪ B)) ≤ max (sSup (g '' A)) (sSup (g '' B)) := by
    refine csSup_le ⟨g x₀, ⟨x₀, Or.inl hx₀A, rfl⟩⟩ ?_
    rintro r ⟨x, hxA | hxB, rfl⟩
    · exact (le_csSup (hA.image g).bddAbove ⟨x, hxA, rfl⟩).trans (le_max_left _ _)
    · exact (le_csSup (hB.image g).bddAbove ⟨x, hxB, rfl⟩).trans (le_max_right _ _)
  rcases max_choice (sSup (g '' A)) (sSup (g '' B)) with hmax | hmax <;> linarith [hub, hmax]

/-- The *negative-type model diversity* `δ_neg` on `EuclideanSpace ℝ (Fin d)`, defined on nonempty
finite subsets `A` by
`(∑ i : Fin d, sSup ((fun a ↦ a i) '' A)) - sInf ((fun a ↦ ∑ i : Fin d, a i) '' A)` and `0`
otherwise. -/
noncomputable def negTypeModelDiversity (d : ℕ) : Diversity (EuclideanSpace ℝ (Fin d)) :=
  Diversity.ofMonoInterSubadd
    (fun A ↦ @ite _ (A.Finite ∧ A.Nonempty) (Classical.propDecidable _)
      ((∑ i : Fin d, sSup ((fun a : EuclideanSpace ℝ (Fin d) ↦ a i) '' A)) -
        sInf ((fun a : EuclideanSpace ℝ (Fin d) ↦ ∑ i : Fin d, a i) '' A)) 0)
    (fun A ↦ by
      classical split_ifs with h
      · rcases h.2 with ⟨a₀, ha₀⟩
        have h1 : ∑ i : Fin d, a₀ i ≤
            ∑ i : Fin d, sSup ((fun a : EuclideanSpace ℝ (Fin d) ↦ a i) '' A) :=
          Finset.sum_le_sum fun i _ ↦ le_csSup (h.1.image _).bddAbove ⟨a₀, ha₀, rfl⟩
        have h2 : sInf ((fun a : EuclideanSpace ℝ (Fin d) ↦ ∑ i : Fin d, a i) '' A) ≤
            ∑ i : Fin d, a₀ i := csInf_le (h.1.image _).bddBelow ⟨a₀, ha₀, rfl⟩
        linarith
      · exact le_rfl)
    (fun _ hA ↦ by classical exact ite_eq_right fun h ↦ hA h.1)
    (fun A hA ↦ by
      classical rcases A.eq_empty_or_nonempty with rfl | hAne
      · simp [Set.subsingleton_empty]
      · rw [ite_eq_left ⟨hA, hAne⟩]
        refine ⟨fun hzero x hx y hy ↦ ?_, fun hsub ↦ ?_⟩
        · have coord_eq : ∀ z ∈ A, ∀ i : Fin d,
              z i = sSup ((fun a : EuclideanSpace ℝ (Fin d) ↦ a i) '' A) := fun z hz ↦ by
            have hlo : sInf ((fun a : EuclideanSpace ℝ (Fin d) ↦ ∑ i : Fin d, a i) '' A) ≤
                ∑ i : Fin d, z i := csInf_le (hA.image _).bddBelow ⟨z, hz, rfl⟩
            have hle_i : ∀ i : Fin d,
                0 ≤ sSup ((fun a : EuclideanSpace ℝ (Fin d) ↦ a i) '' A) - z i := fun i ↦
              sub_nonneg.mpr (le_csSup (hA.image _).bddAbove ⟨z, hz, rfl⟩)
            have hsum0 : ∑ i : Fin d,
                (sSup ((fun a : EuclideanSpace ℝ (Fin d) ↦ a i) '' A) - z i) = 0 := by
              rw [Finset.sum_sub_distrib]
              have hhi : ∑ i : Fin d, z i ≤
                  ∑ i : Fin d, sSup ((fun a : EuclideanSpace ℝ (Fin d) ↦ a i) '' A) :=
                Finset.sum_le_sum fun i _ ↦ le_csSup (hA.image _).bddAbove ⟨z, hz, rfl⟩
              linarith
            intro i
            linarith [(Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ hle_i j).mp hsum0 i
              (Finset.mem_univ i)]
          ext i; rw [coord_eq x hx i, coord_eq y hy i]
        · rcases hAne with ⟨a₀, ha₀⟩
          rw [Set.eq_singleton_iff_unique_mem.mpr ⟨ha₀, fun z hz ↦ hsub hz ha₀⟩]; simp)
    (fun A B hAB hB ↦ by
      classical rcases A.eq_empty_or_nonempty with rfl | ⟨a₀, ha₀⟩
      · rw [ite_eq_right (by simp)]; split_ifs with h
        · rcases h.2 with ⟨b₀, hb₀⟩
          have h1 : ∑ i : Fin d, b₀ i ≤
              ∑ i : Fin d, sSup ((fun a : EuclideanSpace ℝ (Fin d) ↦ a i) '' B) :=
            Finset.sum_le_sum fun i _ ↦ le_csSup (h.1.image _).bddAbove ⟨b₀, hb₀, rfl⟩
          have h2 : sInf ((fun a : EuclideanSpace ℝ (Fin d) ↦ ∑ i : Fin d, a i) '' B) ≤
              ∑ i : Fin d, b₀ i := csInf_le (h.1.image _).bddBelow ⟨b₀, hb₀, rfl⟩
          linarith
        · exact le_rfl
      · rw [ite_eq_left ⟨hB.subset hAB, ⟨a₀, ha₀⟩⟩, ite_eq_left ⟨hB, ⟨a₀, hAB ha₀⟩⟩]
        have h1 : ∑ i : Fin d, sSup ((fun a : EuclideanSpace ℝ (Fin d) ↦ a i) '' A) ≤
            ∑ i : Fin d, sSup ((fun a : EuclideanSpace ℝ (Fin d) ↦ a i) '' B) := by
          refine Finset.sum_le_sum fun i _ ↦ csSup_le ⟨a₀ i, a₀, ha₀, rfl⟩ ?_
          rintro r ⟨a, ha, rfl⟩; exact le_csSup (hB.image _).bddAbove ⟨a, hAB ha, rfl⟩
        have h2 : sInf ((fun a : EuclideanSpace ℝ (Fin d) ↦ ∑ i : Fin d, a i) '' B) ≤
            sInf ((fun a : EuclideanSpace ℝ (Fin d) ↦ ∑ i : Fin d, a i) '' A) := by
          refine le_csInf ⟨∑ i : Fin d, a₀ i, a₀, ha₀, rfl⟩ ?_
          rintro r ⟨a, ha, rfl⟩; exact csInf_le (hB.image _).bddBelow ⟨a, hAB ha, rfl⟩
        linarith)
    (fun A B hA hB ⟨x₀, hx₀A, hx₀B⟩ ↦ by
      classical
      have hAne : A.Nonempty := ⟨x₀, hx₀A⟩
      have hBne : B.Nonempty := ⟨x₀, hx₀B⟩
      rw [ite_eq_left ⟨hA.union hB, ⟨x₀, Or.inl hx₀A⟩⟩, ite_eq_left ⟨hA, hAne⟩,
        ite_eq_left ⟨hB, hBne⟩, sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg,
        neg_sInf_image_eq_sSup_neg _ (hA.union hB) ⟨x₀, Or.inl hx₀A⟩,
        neg_sInf_image_eq_sSup_neg _ hA hAne, neg_sInf_image_eq_sSup_neg _ hB hBne]
      have hcoords : ∑ i : Fin d, (sSup ((fun a : EuclideanSpace ℝ (Fin d) ↦ a i) '' (A ∪ B)) -
          x₀ i) ≤
          ∑ i : Fin d, ((sSup ((fun a : EuclideanSpace ℝ (Fin d) ↦ a i) '' A) - x₀ i) +
            (sSup ((fun a : EuclideanSpace ℝ (Fin d) ↦ a i) '' B) - x₀ i)) :=
        Finset.sum_le_sum fun i _ ↦ sSup_image_union_sub_le (fun a ↦ a i) hA hB hx₀A hx₀B
      have hsum_term := sSup_image_union_sub_le
        (fun a : EuclideanSpace ℝ (Fin d) ↦ - ∑ i : Fin d, a i) hA hB hx₀A hx₀B
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib] at hcoords; linarith)

@[simp, grind =]
theorem negTypeModelDiversity_apply_of_nonempty {d : ℕ} {A : Set (EuclideanSpace ℝ (Fin d))}
    (hA : A.Finite) (hAne : A.Nonempty) :
    negTypeModelDiversity d A =
      (∑ i : Fin d, sSup ((fun a : EuclideanSpace ℝ (Fin d) ↦ a i) '' A)) -
        sInf ((fun a : EuclideanSpace ℝ (Fin d) ↦ ∑ i : Fin d, a i) '' A) := by
  classical exact ite_eq_left ⟨hA, hAne⟩

/-- Representation of `negTypeModelDiversity` on nonempty finite sets as a sum of `d + 1`
coordinate and linear-functional suprema. -/
theorem negTypeModelDiversity_eq_sum_sSup_add_sSup {d : ℕ} {A : Set (EuclideanSpace ℝ (Fin d))}
    (hA : A.Finite) (hAne : A.Nonempty) :
    negTypeModelDiversity d A =
      (∑ i : Fin d, sSup ((fun a : EuclideanSpace ℝ (Fin d) ↦ a i) '' A)) +
        sSup ((fun a : EuclideanSpace ℝ (Fin d) ↦ - ∑ i : Fin d, a i) '' A) := by
  rw [negTypeModelDiversity_apply_of_nonempty hA hAne, sub_eq_add_neg,
    neg_sInf_image_eq_sSup_neg _ hA hAne]

/-- Pulling `negTypeModelDiversity d` back along any map from a finite type yields a semidiversity
of negative type. -/
theorem Semidiversity.isNegativeType_comap_negTypeModelDiversity {X : Type*} [Finite X]
    (d : ℕ) (φ : X → EuclideanSpace ℝ (Fin d)) :
    ((negTypeModelDiversity d).toSemidiversity.comap φ).IsNegativeType := by
  cases nonempty_fintype X; classical
  rw [Semidiversity.isNegativeType_iff_finset]
  intro x hx
  let x' : {A : Set X // A.Nonempty} → ℝ := fun A ↦ x ((nonemptyFinsetEquivSet X).symm A)
  have hx' : (∑ᶠ A, x' A) = 0 := by
    rw [finsum_nonemptySet_eq_sum]
    simpa only [x', Equiv.symm_apply_apply] using hx
  have hcoord : ∀ i : Fin d,
      (∑ A : {A : Finset X // A.Nonempty}, ∑ B : {A : Finset X // A.Nonempty},
        x A * x B * sSup ((fun u : X ↦ (φ u) i) '' ((A.1 : Set X) ∪ (B.1 : Set X)))) ≤ 0 := by
    intro i
    have hi := finsum_mul_sSup_image_union_nonpos (fun u : X ↦ (φ u) i) hx'
    rw [finsum_nonemptySet_quad_eq_sum (fun S T ↦ sSup ((fun u : X ↦ (φ u) i) '' (S ∪ T))) x']
      at hi
    simpa only [x', Equiv.symm_apply_apply] using hi
  have hsum : (∑ A : {A : Finset X // A.Nonempty}, ∑ B : {A : Finset X // A.Nonempty},
      x A * x B * sSup ((fun u : X ↦ - ∑ i : Fin d, (φ u) i) ''
        ((A.1 : Set X) ∪ (B.1 : Set X)))) ≤ 0 := by
    have hs := finsum_mul_sSup_image_union_nonpos (fun u : X ↦ - ∑ i : Fin d, (φ u) i) hx'
    rw [finsum_nonemptySet_quad_eq_sum
      (fun S T ↦ sSup ((fun u : X ↦ - ∑ i : Fin d, (φ u) i) '' (S ∪ T))) x'] at hs
    simpa only [x', Equiv.symm_apply_apply] using hs
  have hsplit : (∑ A : {A : Finset X // A.Nonempty}, ∑ B : {A : Finset X // A.Nonempty},
      x A * x B * ((negTypeModelDiversity d).toSemidiversity.comap φ)
        ((A.1 ∪ B.1 : Finset X) : Set X)) =
      (∑ i : Fin d, ∑ A, ∑ B,
        x A * x B * sSup ((fun u : X ↦ (φ u) i) '' ((A.1 : Set X) ∪ (B.1 : Set X)))) +
      (∑ A, ∑ B, x A * x B *
        sSup ((fun u : X ↦ - ∑ i : Fin d, (φ u) i) '' ((A.1 : Set X) ∪ (B.1 : Set X)))) := by
    calc _ = ∑ A, ∑ B,
            ((∑ i : Fin d, x A * x B * sSup ((fun u : X ↦ (φ u) i) ''
              ((A.1 : Set X) ∪ (B.1 : Set X)))) +
            x A * x B * sSup ((fun u : X ↦ - ∑ i : Fin d, (φ u) i) ''
              ((A.1 : Set X) ∪ (B.1 : Set X)))) :=
          Finset.sum_congr rfl fun A _ ↦ Finset.sum_congr rfl fun B _ ↦ by
            have hunion_ne : (((A.1 ∪ B.1 : Finset X) : Set X)).Nonempty :=
              Finset.coe_nonempty.mpr (A.2.mono Finset.subset_union_left)
            have hunion_fin : (((A.1 ∪ B.1 : Finset X) : Set X)).Finite := Set.toFinite _
            rw [Semidiversity.comap_apply_of_finite _ _ hunion_fin, Diversity.coe_toSemidiversity,
              negTypeModelDiversity_eq_sum_sSup_add_sSup (hunion_fin.image φ) (hunion_ne.image φ),
              mul_add, Finset.mul_sum]
            congr 1
            · exact Finset.sum_congr rfl fun i _ ↦ by rw [Set.image_image, Finset.coe_union]
            · rw [Set.image_image, Finset.coe_union]
      _ = (∑ A, ∑ B, ∑ i : Fin d, x A * x B * sSup ((fun u : X ↦ (φ u) i) ''
            ((A.1 : Set X) ∪ (B.1 : Set X)))) +
          (∑ A, ∑ B, x A * x B * sSup ((fun u : X ↦ - ∑ i : Fin d, (φ u) i) ''
            ((A.1 : Set X) ∪ (B.1 : Set X)))) := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun A _ ↦ Finset.sum_add_distrib
      _ = _ := by
          congr 1
          exact (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm).trans Finset.sum_comm
  rw [hsplit]; exact add_nonpos (Finset.sum_nonpos fun i _ ↦ hcoord i) hsum

/-- Any semidiversity on a finite type isometrically embedded into `negTypeModelDiversity d` has
negative type. -/
theorem Semidiversity.isNegativeType_of_isometricEmbedding_negTypeModelDiversity
    {X : Type*} [Finite X] {d : ℕ} {φ : X → EuclideanSpace ℝ (Fin d)} {δ : Semidiversity X}
    (hφ : Semidiversity.IsIsometricEmbedding φ δ (negTypeModelDiversity d).toSemidiversity) :
    δ.IsNegativeType := by
  rw [Semidiversity.isIsometricEmbedding_iff_eq_comap.mp hφ]
  exact Semidiversity.isNegativeType_comap_negTypeModelDiversity d φ

/-- Any diversity on a finite type isometrically embedded into `negTypeModelDiversity d` has
negative type. -/
theorem Diversity.isNegativeType_of_isometricEmbedding_negTypeModelDiversity
    {X : Type*} [Finite X] {d : ℕ} {φ : X → EuclideanSpace ℝ (Fin d)} {δ : Diversity X}
    (hφ : Diversity.IsIsometricEmbedding φ δ (negTypeModelDiversity d)) :
    δ.IsNegativeType :=
  Semidiversity.isNegativeType_of_isometricEmbedding_negTypeModelDiversity hφ

end NegTypeModel

/-! ### Boolean Möbius Inversion and Wu–Bryant–Tupper Subset-Sum Criterion -/

section Mobius

private lemma sum_powerset_neg_one_pow {X : Type*} [DecidableEq X] (S : Finset X) :
    (∑ T ∈ S.powerset, (-1 : ℝ) ^ T.card) = if S = ∅ then 1 else 0 := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha _ =>
    rw [Finset.powerset_insert, Finset.sum_union, Finset.sum_image]
    · have hneg : (∑ T ∈ s.powerset, (-1 : ℝ) ^ (insert a T).card) =
          - ∑ T ∈ s.powerset, (-1 : ℝ) ^ T.card := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun T hT ↦ ?_
        have haT : a ∉ T := fun h ↦ ha (Finset.mem_powerset.mp hT h)
        rw [Finset.card_insert_of_notMem haT, pow_succ, mul_neg_one]
      rw [hneg, add_neg_cancel, ite_eq_right (Finset.insert_ne_empty a s)]
    · intro T₁ hT₁ T₂ hT₂ heq
      have ha₁ : a ∉ T₁ := fun h ↦ ha (Finset.mem_powerset.mp hT₁ h)
      have ha₂ : a ∉ T₂ := fun h ↦ ha (Finset.mem_powerset.mp hT₂ h)
      have := congr_arg (fun U ↦ U.erase a) heq
      simpa [Finset.erase_insert ha₁, Finset.erase_insert ha₂] using this
    · refine Finset.disjoint_left.mpr fun U hU₁ hU₂ ↦ ?_
      rcases Finset.mem_image.mp hU₂ with ⟨T, _, rfl⟩
      exact ha (Finset.mem_powerset.mp hU₁ (Finset.mem_insert_self a T))

section FinsetMobius

variable {X : Type*} [Fintype X] [DecidableEq X]

private lemma sum_interval_neg_one_pow (A B : Finset X) :
    (∑ W ∈ Finset.univ.filter (fun W ↦ A ⊆ W ∧ W ⊆ B), (-1 : ℝ) ^ (A.card + W.card)) =
      if A = B then 1 else 0 := by
  by_cases hAB : A ⊆ B
  · have hbij : (∑ W ∈ Finset.univ.filter (fun W ↦ A ⊆ W ∧ W ⊆ B),
        (-1 : ℝ) ^ (A.card + W.card)) = ∑ T ∈ (B \ A).powerset, (-1 : ℝ) ^ T.card := by
      symm
      refine Finset.sum_bij (fun T _ ↦ A ∪ T) ?_ ?_ ?_ ?_
      · intro T hT
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.subset_union_left,
          Finset.union_subset hAB ((Finset.mem_powerset.mp hT).trans Finset.sdiff_subset)⟩
      · intro T₁ hT₁ T₂ hT₂ heq
        have hd₁ := Disjoint.mono_right (Finset.mem_powerset.mp hT₁) disjoint_sdiff_self_right
        have hd₂ := Disjoint.mono_right (Finset.mem_powerset.mp hT₂) disjoint_sdiff_self_right
        have := congr_arg (· \ A) heq
        simpa [Finset.union_sdiff_cancel_left hd₁, Finset.union_sdiff_cancel_left hd₂] using this
      · intro W hW
        rcases (Finset.mem_filter.mp hW).2 with ⟨hAW, hWB⟩
        exact ⟨W \ A, Finset.mem_powerset.mpr (Finset.sdiff_subset_sdiff hWB subset_rfl),
          Finset.union_sdiff_of_subset hAW⟩
      · intro T hT
        have hd := Disjoint.mono_right (Finset.mem_powerset.mp hT) disjoint_sdiff_self_right
        rw [Finset.card_union_of_disjoint hd, ← add_assoc, ← two_mul, pow_add, pow_mul]; norm_num
    rw [hbij, sum_powerset_neg_one_pow]
    exact if_congr (Finset.sdiff_eq_empty_iff_subset.trans
      ⟨fun hBA ↦ Finset.Subset.antisymm hAB hBA, fun h ↦ h ▸ subset_rfl⟩) rfl rfl
  · have hemp : Finset.univ.filter (fun W ↦ A ⊆ W ∧ W ⊆ B) = ∅ := by
      ext W; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
        iff_false, not_and]
      exact fun hAW hWB ↦ hAB (hAW.trans hWB)
    rw [hemp, Finset.sum_empty, ite_eq_right (fun (h : A = B) ↦ hAB (h ▸ subset_rfl))]

private def mobiusCoeff (f : Finset X → ℝ) (U : Finset X) : ℝ :=
  ∑ V ∈ Finset.univ.filter (fun V ↦ U ⊆ V), (-1 : ℝ) ^ (U.card + V.card + 1) * f V

private lemma eq_neg_sum_mobiusCoeff (f : Finset X → ℝ) (C : Finset X) :
    f C = - ∑ U ∈ Finset.univ.filter (fun U ↦ C ⊆ U), mobiusCoeff f U := by
  dsimp only [mobiusCoeff]
  rw [← Finset.sum_neg_distrib]
  have hsign : ∀ U V : Finset X,
      - ((-1 : ℝ) ^ (U.card + V.card + 1) * f V) =
        (-1 : ℝ) ^ (C.card + U.card) * ((-1 : ℝ) ^ (C.card + V.card) * f V) := fun U V ↦ by
    have hpow : (-1 : ℝ) ^ (C.card + U.card) * (-1 : ℝ) ^ (C.card + V.card) =
        (-1 : ℝ) ^ (U.card + V.card) := by
      rw [← pow_add]
      have : C.card + U.card + (C.card + V.card) = 2 * C.card + (U.card + V.card) := by omega
      rw [this, pow_add, pow_mul]; norm_num
    rw [← mul_assoc, hpow, pow_succ, mul_neg_one, neg_mul, neg_neg]
  calc f C
      = ∑ V : Finset X, (if C ⊆ V then (if C = V then 1 else 0) *
          ((-1 : ℝ) ^ (C.card + V.card) * f V) else 0) := by
        rw [Finset.sum_eq_single C]
        · rw [ite_eq_left subset_rfl, ite_eq_left rfl, one_mul, ← two_mul, pow_mul]; norm_num
        · intro V _ hVC; split_ifs with h₁ h₂
          · exact False.elim (hVC h₂.symm)
          · simp
          · rfl
        · intro hC; exact False.elim (hC (Finset.mem_univ C))
    _ = ∑ V : Finset X, ∑ U : Finset X,
          (if C ⊆ U ∧ U ⊆ V then (-1 : ℝ) ^ (C.card + U.card) *
            ((-1 : ℝ) ^ (C.card + V.card) * f V) else 0) := by
        refine Finset.sum_congr rfl fun V _ ↦ ?_
        rw [← sum_interval_neg_one_pow C V, Finset.sum_mul, Finset.sum_filter]
        by_cases hCV : C ⊆ V
        · rw [ite_eq_left hCV]
        · rw [ite_eq_right hCV]
          symm
          exact Finset.sum_eq_zero fun U _ ↦ ite_eq_right fun ⟨hCU, hUV⟩ ↦ hCV (hCU.trans hUV)
    _ = ∑ U ∈ Finset.univ.filter (fun U ↦ C ⊆ U),
          - ∑ V ∈ Finset.univ.filter (fun V ↦ U ⊆ V), (-1 : ℝ) ^ (U.card + V.card + 1) * f V := by
        rw [Finset.sum_comm, Finset.sum_filter]
        refine Finset.sum_congr rfl fun U _ ↦ ?_
        by_cases hCU : C ⊆ U
        · rw [ite_eq_left hCU, ← Finset.sum_neg_distrib, Finset.sum_filter]
          refine Finset.sum_congr rfl fun V _ ↦ ?_
          by_cases hUV : U ⊆ V <;> simp [hCU, hUV, hsign]
        · rw [ite_eq_right hCU]
          exact Finset.sum_eq_zero fun V _ ↦ by simp [hCU]

private noncomputable def supersetFinsetEquivSet (U : Finset X) :
    {V : Finset X // U ⊆ V} ≃ {V : Set X // (U : Set X) ⊆ V} where
  toFun V := ⟨(V.1 : Set X), Finset.coe_subset.mpr V.2⟩
  invFun V := ⟨(Set.toFinite V.1).toFinset, by
    rw [← Finset.coe_subset, Set.Finite.coe_toFinset]; exact V.2⟩
  left_inv V := Subtype.ext (by ext u; simp)
  right_inv V := Subtype.ext (Set.Finite.coe_toFinset _)

private lemma finsum_superset_eq_mobiusCoeff (δ : Semidiversity X) (U : Finset X) :
    (∑ᶠ V : {V : Set X // (U : Set X) ⊆ V},
      (-1 : ℝ) ^ ((U : Set X).ncard + V.1.ncard + 1) * δ V.1) =
      mobiusCoeff (fun V ↦ δ (V : Set X)) U := by
  rw [← finsum_comp_equiv (supersetFinsetEquivSet U), finsum_eq_sum_of_fintype]
  change (∑ V : {V : Finset X // U ⊆ V},
      (-1 : ℝ) ^ ((U : Set X).ncard + (V.1 : Set X).ncard + 1) * δ (V.1 : Set X)) =
    ∑ V ∈ Finset.univ.filter (fun V ↦ U ⊆ V), (-1 : ℝ) ^ (U.card + V.card + 1) * δ (V : Set X)
  rw [← Finset.sum_subtype (Finset.univ.filter fun V ↦ U ⊆ V) (fun _ ↦ by simp)
    (fun V : Finset X ↦ (-1 : ℝ) ^ ((U : Set X).ncard + (V : Set X).ncard + 1) * δ (V : Set X))]
  refine Finset.sum_congr rfl fun V _ ↦ ?_
  rw [Set.ncard_coe_finset, Set.ncard_coe_finset]

private lemma quad_eq_neg_sum_proper_mobius (δ : Semidiversity X)
    {x : {A : Finset X // A.Nonempty} → ℝ} (hx : (∑ A, x A) = 0) :
    (∑ A, ∑ B, x A * x B * δ ((A.1 ∪ B.1 : Finset X) : Set X)) =
      - ∑ U ∈ Finset.univ.filter (fun U : Finset X ↦ U.Nonempty ∧ U ≠ Finset.univ),
          mobiusCoeff (fun V ↦ δ (V : Set X)) U *
            (∑ A : {A : Finset X // A.Nonempty}, if A.1 ⊆ U then x A else 0) ^ 2 := by
  let s : Finset X → ℝ := mobiusCoeff (fun V : Finset X ↦ δ (V : Set X))
  have hexp : ∀ A B : {A : Finset X // A.Nonempty},
      x A * x B * δ ((A.1 ∪ B.1 : Finset X) : Set X) =
        - ∑ U : Finset X, s U *
          ((if A.1 ⊆ U then x A else 0) * (if B.1 ⊆ U then x B else 0)) := fun A B ↦ by
    rw [eq_neg_sum_mobiusCoeff (fun V : Finset X ↦ δ (V : Set X)) (A.1 ∪ B.1), mul_neg, ← neg_inj,
      neg_neg, neg_neg, Finset.mul_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun U _ ↦ ?_
    rw [if_congr Finset.union_subset_iff rfl rfl]
    by_cases hA : A.1 ⊆ U <;> by_cases hB : B.1 ⊆ U <;> simp [hA, hB]; ring
  simp_rw [hexp, Finset.sum_neg_distrib]
  rw [neg_inj]
  have hcomm : (∑ A : {A : Finset X // A.Nonempty}, ∑ B : {A : Finset X // A.Nonempty},
      ∑ U : Finset X, s U *
        ((if A.1 ⊆ U then x A else 0) * (if B.1 ⊆ U then x B else 0))) =
      ∑ U : Finset X, s U *
        (∑ A : {A : Finset X // A.Nonempty}, if A.1 ⊆ U then x A else 0) ^ 2 := by
    calc _ = ∑ U : Finset X, ∑ A, ∑ B, s U *
            ((if A.1 ⊆ U then x A else 0) * (if B.1 ⊆ U then x B else 0)) :=
          (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm).trans Finset.sum_comm
      _ = _ := Finset.sum_congr rfl fun U _ ↦ by
          rw [sq, Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun A _ ↦ ?_
          rw [Finset.mul_sum, Finset.mul_sum]
  rw [hcomm, Finset.sum_filter]
  refine Finset.sum_congr rfl fun U _ ↦ ?_
  by_cases hUne : U.Nonempty
  · by_cases hUuniv : U = Finset.univ
    · subst hUuniv
      have hall : (∑ A : {A : Finset X // A.Nonempty},
          if A.1 ⊆ Finset.univ then x A else 0) = 0 := by simpa [Finset.subset_univ] using hx
      rw [hall, sq, zero_mul, mul_zero, ite_eq_right (by simp)]
    · rw [ite_eq_left ⟨hUne, hUuniv⟩]
  · rw [Finset.not_nonempty_iff_eq_empty] at hUne; subst hUne
    have hemp : (∑ A : {A : Finset X // A.Nonempty}, if A.1 ⊆ (∅ : Finset X) then x A else 0) =
        0 := Finset.sum_eq_zero fun A _ ↦ ite_eq_right fun hsub ↦
          A.2.ne_empty (Finset.subset_empty.mp hsub)
    rw [hemp, sq, zero_mul, mul_zero, ite_eq_right (by simp)]

end FinsetMobius

/-- **Wu–Bryant–Tupper Möbius characterization of negative-type semidiversities**:
a semidiversity `δ` on a finite type `X` has negative type if and only if for every nonempty
proper subset `U ⊂ Set.univ`, `0 ≤ ∑_{U ⊆ V} (-1)^{|U| + |V| + 1} δ(V)`. -/
theorem Semidiversity.isNegativeType_iff_mobius {X : Type*} [Finite X] (δ : Semidiversity X) :
    δ.IsNegativeType ↔
      ∀ U : Set X, U.Nonempty → U ≠ Set.univ →
        0 ≤ ∑ᶠ V : {V : Set X // U ⊆ V}, (-1 : ℝ) ^ (U.ncard + V.1.ncard + 1) * δ V.1 := by
  cases nonempty_fintype X; classical
  rw [Semidiversity.isNegativeType_iff_finset]
  constructor
  · intro hneg U hUne hUuniv
    let Uf : Finset X := (Set.toFinite U).toFinset
    have hUf_coe : (Uf : Set X) = U := Set.Finite.coe_toFinset _
    have hUf_ne : Uf.Nonempty := (Set.toFinite U).toFinset_nonempty.mpr hUne
    have hUf_univ : Uf ≠ Finset.univ := fun h ↦ hUuniv (by rw [← hUf_coe, h, Finset.coe_univ])
    rw [← hUf_coe, finsum_superset_eq_mobiusCoeff δ Uf]
    let x : {A : Finset X // A.Nonempty} → ℝ :=
      fun A ↦ if Uf ⊆ A.1 then (-1 : ℝ) ^ (Uf.card + A.1.card) else 0
    have hsum_sub : ∀ W : Finset X,
        (∑ A : {A : Finset X // A.Nonempty}, if A.1 ⊆ W then x A else 0) =
          if Uf = W then 1 else 0 := fun W ↦ by
      rw [← sum_interval_neg_one_pow Uf W]
      have hfilter : (∑ A : {A : Finset X // A.Nonempty}, if A.1 ⊆ W then x A else 0) =
          ∑ A ∈ Finset.univ.filter (fun A : {A : Finset X // A.Nonempty} ↦ Uf ⊆ A.1 ∧ A.1 ⊆ W),
            (-1 : ℝ) ^ (Uf.card + A.1.card) := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun A _ ↦ ?_
        dsimp only [x]
        by_cases h₁ : Uf ⊆ A.1 <;> by_cases h₂ : A.1 ⊆ W <;> simp [h₁, h₂]
      rw [hfilter]
      refine Finset.sum_bij (fun A _ ↦ A.1) ?_ ?_ ?_ (fun _ _ ↦ rfl)
      · intro A hA; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hA).2⟩
      · intro _ _ _ _ h; exact Subtype.ext h
      · intro V hV
        rcases (Finset.mem_filter.mp hV).2 with ⟨h₁, h₂⟩
        exact ⟨⟨V, hUf_ne.mono h₁⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h₁, h₂⟩, rfl⟩
    have hx : (∑ A, x A) = 0 := by simpa [Finset.subset_univ, hUf_univ] using hsum_sub Finset.univ
    have hquad := hneg x hx
    rw [quad_eq_neg_sum_proper_mobius δ hx] at hquad
    have hsingle : (∑ W ∈ Finset.univ.filter (fun W : Finset X ↦ W.Nonempty ∧ W ≠ Finset.univ),
        mobiusCoeff (fun V ↦ δ (V : Set X)) W *
          (∑ A : {A : Finset X // A.Nonempty}, if A.1 ⊆ W then x A else 0) ^ 2) =
        mobiusCoeff (fun V ↦ δ (V : Set X)) Uf := by
      rw [Finset.sum_eq_single Uf]
      · rw [hsum_sub Uf, ite_eq_left rfl, one_pow, mul_one]
      · intro W _ hWUf; rw [hsum_sub W, ite_eq_right (Ne.symm hWUf), sq, zero_mul, mul_zero]
      · intro hnot
        exact False.elim (hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hUf_ne, hUf_univ⟩))
    rw [hsingle] at hquad; linarith
  · intro hmob x hx
    rw [quad_eq_neg_sum_proper_mobius δ hx, neg_nonpos]
    refine Finset.sum_nonneg fun U hU ↦ mul_nonneg ?_ (sq_nonneg _)
    rcases (Finset.mem_filter.mp hU).2 with ⟨hUne, hUuniv⟩
    have hm := hmob (U : Set X) (Finset.coe_nonempty.mpr hUne)
      (fun h ↦ hUuniv (Finset.coe_inj.mp (by rw [h, Finset.coe_univ])))
    rwa [finsum_superset_eq_mobiusCoeff δ U] at hm

/-- **Wu–Bryant–Tupper Möbius characterization of negative-type diversities**:
a diversity `δ` on a finite type `X` has negative type if and only if for every nonempty proper
subset `U ⊂ Set.univ`, `0 ≤ ∑_{U ⊆ V} (-1)^{|U| + |V| + 1} δ(V)`. -/
theorem Diversity.isNegativeType_iff_mobius {X : Type*} [Finite X] (δ : Diversity X) :
    δ.IsNegativeType ↔
      ∀ U : Set X, U.Nonempty → U ≠ Set.univ →
        0 ≤ ∑ᶠ V : {V : Set X // U ⊆ V}, (-1 : ℝ) ^ (U.ncard + V.1.ncard + 1) * δ V.1 :=
  δ.toSemidiversity.isNegativeType_iff_mobius

end Mobius

/-! ### Wu–Bryant–Tupper `δ_neg` Isometric Embedding Characterization -/

section EmbeddingCharacterization

private lemma exists_embedding_of_isNegativeType {X : Type*} [Finite X]
    (δ : Semidiversity X) (hδ : δ.IsNegativeType) :
    ∃ (d : ℕ) (φ : X → EuclideanSpace ℝ (Fin d)),
      Semidiversity.IsIsometricEmbedding φ δ (negTypeModelDiversity d).toSemidiversity := by
  cases nonempty_fintype X; classical
  by_cases hsubX : Subsingleton X
  · refine ⟨0, fun _ ↦ 0, fun A _ ↦ ?_⟩
    have hsubA : A.Subsingleton := fun x _ y _ ↦ Subsingleton.elim x y
    rw [δ.apply_of_subsingleton hsubA, Diversity.coe_toSemidiversity,
      (negTypeModelDiversity 0).apply_of_subsingleton (hsubA.image _)]
  · let P : Finset (Finset X) :=
      Finset.univ.filter fun U : Finset X ↦ U.Nonempty ∧ U ≠ Finset.univ
    let s : Finset X → ℝ := mobiusCoeff (fun V ↦ δ (V : Set X))
    have hs_nonneg : ∀ U ∈ P, 0 ≤ s U := by
      intro U hU
      rcases (Finset.mem_filter.mp hU).2 with ⟨hUne, hUuniv⟩
      have hm := (Semidiversity.isNegativeType_iff_mobius δ).mp hδ (U : Set X)
        (Finset.coe_nonempty.mpr hUne)
        (fun h ↦ hUuniv (Finset.coe_inj.mp (by rw [h, Finset.coe_univ])))
      rwa [finsum_superset_eq_mobiusCoeff δ U] at hm
    have hs_univ : mobiusCoeff (fun V : Finset X ↦ δ (V : Set X)) Finset.univ = - δ Set.univ := by
      dsimp only [mobiusCoeff]
      have hfilt : Finset.univ.filter (fun V : Finset X ↦ Finset.univ ⊆ V) = {Finset.univ} := by
        ext V; simp [Finset.univ_subset_iff]
      rw [hfilt, Finset.sum_singleton, ← two_mul, pow_succ, pow_mul, Finset.coe_univ]; norm_num
    have hdelta_nonempty : ∀ C : Finset X, C.Nonempty →
        δ (C : Set X) = δ Set.univ - ∑ U ∈ P.filter (fun U ↦ C ⊆ U), s U := fun C hCne ↦ by
      have hinv := eq_neg_sum_mobiusCoeff (fun V ↦ δ (V : Set X)) C
      have hpart : Finset.univ.filter (fun U : Finset X ↦ C ⊆ U) =
          insert Finset.univ (P.filter fun U ↦ C ⊆ U) := by
        ext U; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, P]
        exact ⟨fun hCU ↦
            if hU : U = Finset.univ then Or.inl hU else Or.inr ⟨⟨hCne.mono hCU, hU⟩, hCU⟩,
          fun h ↦ h.elim (fun hU ↦ hU ▸ Finset.subset_univ C) And.right⟩
      have hnotMem : Finset.univ ∉ P.filter (fun U ↦ C ⊆ U) := by simp [P]
      rw [hinv, hpart, Finset.sum_insert hnotMem, hs_univ]; dsimp only [s]; ring
    have hpoint : ∀ a : X, ∑ U ∈ P.filter (fun U ↦ a ∈ U), s U = δ Set.univ := fun a ↦ by
      have ha := hdelta_nonempty {a} (Finset.singleton_nonempty a)
      simp only [Finset.coe_singleton, Semidiversity.apply_singleton, Finset.singleton_subset_iff]
        at ha
      linarith
    have hcompl_mem : ∀ W : Finset X, W ∈ P ↔ Wᶜ ∈ P := fun W ↦ by
      simp only [P, Finset.mem_filter, Finset.mem_univ, true_and, Finset.nonempty_iff_ne_empty]
      constructor <;> rintro ⟨h₁, h₂⟩ <;> refine ⟨fun hc ↦ h₂ ?_, fun hc ↦ h₁ ?_⟩
      · exact compl_inj_iff.mp (by simp [hc])
      · exact compl_inj_iff.mp (by simp [hc])
      · exact compl_inj_iff.mp (by simpa using hc)
      · exact compl_inj_iff.mp (by simpa using hc)
    let d : ℕ := P.card
    let e : Fin d ≃ {W : Finset X // W ∈ P} :=
      (Fintype.equivFinOfCardEq (Fintype.card_coe P)).symm
    let φ : X → EuclideanSpace ℝ (Fin d) :=
      fun a ↦ WithLp.toLp 2 (fun i : Fin d ↦ if a ∈ (e i).1 then s (e i).1ᶜ else 0)
    refine ⟨d, φ, fun A hA ↦ ?_⟩
    rcases A.eq_empty_or_nonempty with rfl | hAne
    · simp
    · let C : Finset X := hA.toFinset
      have hC_coe : (C : Set X) = A := hA.coe_toFinset
      have hCne : C.Nonempty := hA.toFinset_nonempty.mpr hAne
      rw [Diversity.coe_toSemidiversity, ← hC_coe,
        negTypeModelDiversity_apply_of_nonempty ((C.finite_toSet).image φ)
          ((Finset.coe_nonempty.mpr hCne).image φ)]
      have hcoord_sup : ∀ i : Fin d,
          sSup ((fun y : EuclideanSpace ℝ (Fin d) ↦ y i) '' (φ '' (C : Set X))) =
            if C ⊆ (e i).1ᶜ then 0 else s (e i).1ᶜ := fun i ↦ by
        rw [Set.image_image]
        have hw_nn : 0 ≤ s (e i).1ᶜ := hs_nonneg _ ((hcompl_mem (e i).1).mp (e i).2)
        by_cases hsub : C ⊆ (e i).1ᶜ
        · rw [ite_eq_left hsub]
          rcases hCne with ⟨c₀, hc₀⟩
          refine le_antisymm ?_ (le_csSup ((C.finite_toSet).image _).bddAbove
            ⟨c₀, hc₀, by simp [φ, Finset.mem_compl.mp (hsub hc₀)]⟩)
          refine csSup_le ⟨_, c₀, hc₀, rfl⟩ ?_
          rintro r ⟨a, haC, rfl⟩; simp [φ, Finset.mem_compl.mp (hsub haC)]
        · rw [ite_eq_right hsub]
          have hex : ∃ a₀ ∈ C, a₀ ∈ (e i).1 := by
            by_contra! hall; exact hsub fun a haC ↦ Finset.mem_compl.mpr (hall a haC)
          rcases hex with ⟨a₀, ha₀C, ha₀W⟩
          refine le_antisymm ?_ (le_csSup ((C.finite_toSet).image _).bddAbove
            ⟨a₀, ha₀C, by simp [φ, ha₀W]⟩)
          refine csSup_le ⟨_, a₀, ha₀C, rfl⟩ ?_
          rintro r ⟨a, _, rfl⟩; dsimp only [φ, PiLp.toLp_apply]
          split_ifs; exacts [le_rfl, hw_nn]
      have hsum_sup : (∑ i : Fin d,
          sSup ((fun y : EuclideanSpace ℝ (Fin d) ↦ y i) '' (φ '' (C : Set X)))) =
          (∑ U ∈ P, s U) - ∑ U ∈ P.filter (fun U ↦ C ⊆ U), s U := by
        simp_rw [hcoord_sup]
        rw [e.sum_comp (fun W : {W : Finset X // W ∈ P} ↦ if C ⊆ W.1ᶜ then (0 : ℝ) else s W.1ᶜ),
          ← Finset.sum_subtype P (fun _ ↦ Iff.rfl)
            (fun W : Finset X ↦ if C ⊆ Wᶜ then (0 : ℝ) else s Wᶜ)]
        have hbij : (∑ W ∈ P, if C ⊆ Wᶜ then (0 : ℝ) else s Wᶜ) =
            ∑ U ∈ P, if C ⊆ U then (0 : ℝ) else s U :=
          Finset.sum_bij (fun W _ ↦ Wᶜ) (fun W hW ↦ (hcompl_mem W).mp hW)
            (fun _ _ _ _ h ↦ compl_inj_iff.mp h)
            (fun U hU ↦ ⟨Uᶜ, (hcompl_mem U).mp hU, compl_compl U⟩) (fun _ _ ↦ rfl)
        rw [hbij, Finset.sum_filter (p := fun U ↦ C ⊆ U), ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun U _ ↦ by split_ifs <;> ring
      have hconst_sum : ∀ a : X, (∑ i : Fin d, (φ a) i) = (∑ U ∈ P, s U) - δ Set.univ := fun a ↦ by
        rw [e.sum_comp (fun W : {W : Finset X // W ∈ P} ↦ if a ∈ W.1 then s W.1ᶜ else 0),
          ← Finset.sum_subtype P (fun _ ↦ Iff.rfl)
            (fun W : Finset X ↦ if a ∈ W then s Wᶜ else 0)]
        have hbij : (∑ W ∈ P, if a ∈ W then s Wᶜ else 0) =
            ∑ U ∈ P, if a ∉ U then s U else 0 :=
          Finset.sum_bij (fun W _ ↦ Wᶜ) (fun W hW ↦ (hcompl_mem W).mp hW)
            (fun _ _ _ _ h ↦ compl_inj_iff.mp h)
            (fun U hU ↦ ⟨Uᶜ, (hcompl_mem U).mp hU, compl_compl U⟩)
            (fun _ _ ↦ by simp [Finset.mem_compl])
        rw [hbij, ← hpoint a, Finset.sum_filter (p := fun U ↦ a ∈ U), ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun U _ ↦ by by_cases haU : a ∈ U <;> simp [haU]
      have hsum_inf : sInf ((fun y : EuclideanSpace ℝ (Fin d) ↦ ∑ i : Fin d, y i) ''
          (φ '' (C : Set X))) = (∑ U ∈ P, s U) - δ Set.univ := by
        rw [Set.image_image]
        rcases hCne with ⟨c₀, hc₀⟩
        have himg : ((fun a : X ↦ ∑ i : Fin d, (φ a) i) '' (C : Set X)) =
            {(∑ U ∈ P, s U) - δ Set.univ} := by
          ext r; simp only [Set.mem_image, Finset.mem_coe, Set.mem_singleton_iff, hconst_sum]
          exact ⟨fun ⟨_, _, hr⟩ ↦ hr.symm, fun hr ↦ ⟨c₀, hc₀, hr.symm⟩⟩
        rw [himg, csInf_singleton]
      rw [hsum_sup, hsum_inf, hdelta_nonempty C hCne]; ring

/-- **Wu–Bryant–Tupper embedding characterization for semidiversities**:
a semidiversity `δ` on a finite type `X` has negative type if and only if it embeds isometrically
into `negTypeModelDiversity d` for some `d : ℕ`. -/
theorem Semidiversity.isNegativeType_iff_exists_isometricEmbedding {X : Type*} [Finite X]
    (δ : Semidiversity X) :
    δ.IsNegativeType ↔
      ∃ (d : ℕ) (φ : X → EuclideanSpace ℝ (Fin d)),
        Semidiversity.IsIsometricEmbedding φ δ (negTypeModelDiversity d).toSemidiversity :=
  ⟨exists_embedding_of_isNegativeType δ,
    fun ⟨_, _, hφ⟩ ↦ Semidiversity.isNegativeType_of_isometricEmbedding_negTypeModelDiversity hφ⟩

/-- **Wu–Bryant–Tupper embedding characterization for diversities**:
a diversity `δ` on a finite type `X` has negative type if and only if it embeds isometrically into
`negTypeModelDiversity d` for some `d : ℕ`. -/
theorem Diversity.isNegativeType_iff_exists_isometricEmbedding {X : Type*} [Finite X]
    (δ : Diversity X) :
    δ.IsNegativeType ↔
      ∃ (d : ℕ) (φ : X → EuclideanSpace ℝ (Fin d)),
        Diversity.IsIsometricEmbedding φ δ (negTypeModelDiversity d) :=
  δ.toSemidiversity.isNegativeType_iff_exists_isometricEmbedding

end EmbeddingCharacterization

/-! ### Corollaries and Four-Point Sharpness Witness -/

section CorollariesAndCounterexample

private lemma isNegativeType_fin_three (δ : Semidiversity (Fin 3)) : δ.IsNegativeType := by
  rw [Semidiversity.isNegativeType_iff_mobius]
  intro U hUne hUuniv
  obtain ⟨Uf, rfl⟩ := (Set.toFinite U).exists_finset_coe
  have hUf_ne : Uf.Nonempty := Finset.coe_nonempty.mp hUne
  have hUf_univ : Uf ≠ Finset.univ := fun h ↦ hUuniv (by rw [h, Finset.coe_univ])
  rw [finsum_superset_eq_mobiusCoeff δ Uf]
  have hall_cases : ∀ W : Finset (Fin 3), W.Nonempty → W ≠ Finset.univ →
      W ∈ ({{0}, {1}, {2}, {0, 1}, {0, 2}, {1, 2}} : Finset (Finset (Fin 3))) := by decide
  have hmem := hall_cases Uf hUf_ne hUf_univ
  have hsingleton : ∀ (a b c : Fin 3), a ≠ b → a ≠ c → b ≠ c →
      Finset.univ.filter (fun V : Finset (Fin 3) ↦ ({a} : Finset (Fin 3)) ⊆ V) =
        {{a}, {a, b}, {a, c}, {a, b, c}} →
      ({a} : Finset (Fin 3)) ∉ ({{a, b}, {a, c}, {a, b, c}} : Finset (Finset (Fin 3))) →
      ({a, b} : Finset (Fin 3)) ∉ ({{a, c}, {a, b, c}} : Finset (Finset (Fin 3))) →
      ({a, c} : Finset (Fin 3)) ≠ {a, b, c} →
      ({a, b, c} : Finset (Fin 3)).card = 3 →
      0 ≤ mobiusCoeff (fun V ↦ δ (V : Set (Fin 3))) {a} := by
    intro a b c hab hac _ hfilt hne1 hne2 hne3 hc4
    dsimp only [mobiusCoeff]
    rw [hfilt, Finset.sum_insert hne1, Finset.sum_insert hne2, Finset.sum_pair hne3,
      Finset.card_singleton, Finset.card_pair hab, Finset.card_pair hac, hc4]
    simp only [Finset.coe_singleton, Semidiversity.apply_singleton, mul_zero]
    have hunion : (({a, b} : Finset (Fin 3)) : Set (Fin 3)) ∪
        (({a, c} : Finset (Fin 3)) : Set (Fin 3)) =
        (({a, b, c} : Finset (Fin 3)) : Set (Fin 3)) := by ext x; simp; tauto
    have hinter : ((({a, b} : Finset (Fin 3)) : Set (Fin 3)) ∩
        (({a, c} : Finset (Fin 3)) : Set (Fin 3))).Nonempty := ⟨a, by simp⟩
    have hsub := δ.union_le_add_of_inter_nonempty (Set.toFinite _) (Set.toFinite _) hinter
    rw [hunion] at hsub; norm_num at hsub ⊢; linarith
  have hpair : ∀ W : Finset (Fin 3), W.card = 2 →
      Finset.univ.filter (fun V : Finset (Fin 3) ↦ W ⊆ V) = {W, Finset.univ} →
      0 ≤ mobiusCoeff (fun V ↦ δ (V : Set (Fin 3))) W := by
    intro W hW hfilt
    have hne : W ≠ Finset.univ := fun h ↦ by rw [h] at hW; norm_num at hW
    dsimp only [mobiusCoeff]
    rw [hfilt, Finset.sum_pair hne, hW, Finset.card_fin]
    have hm := δ.mono (Set.subset_univ (W : Set (Fin 3))) Set.finite_univ
    norm_num; linarith
  simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl
  · exact hsingleton 0 1 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide)
  · exact hsingleton 1 0 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide)
  · exact hsingleton 2 0 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide)
  · exact hpair {0, 1} (by decide) (by decide)
  · exact hpair {0, 2} (by decide) (by decide)
  · exact hpair {1, 2} (by decide) (by decide)

/-- Every semidiversity on a finite type of cardinality at most `3` has negative type. -/
theorem Semidiversity.isNegativeType_of_natCard_le_three {X : Type*} [Finite X]
    (hX : Nat.card X ≤ 3) (δ : Semidiversity X) : δ.IsNegativeType := by
  cases nonempty_fintype X; classical
  rw [Nat.card_eq_fintype_card] at hX
  by_cases hemp : IsEmpty X
  · rw [Semidiversity.isNegativeType_iff_finset]
    have : IsEmpty {A : Finset X // A.Nonempty} := ⟨fun ⟨_, a, _⟩ ↦ hemp.false a⟩
    intro _ _; simp
  · rw [not_isEmpty_iff] at hemp
    let e : X ≃ Fin (Fintype.card X) := Fintype.equivFin X
    let ι : Fin (Fintype.card X) → Fin 3 := Fin.castLE hX
    have hι : Function.Injective ι := Fin.castLE_injective hX
    let φ : X → Fin 3 := ι ∘ e
    have hφ : Function.Injective φ := hι.comp e.injective
    let x₀ : X := Classical.arbitrary X
    let ψ : Fin 3 → X := fun j ↦ if h : ∃ x : X, φ x = j then Classical.choose h else x₀
    have hψφ : ∀ x : X, ψ (φ x) = x := fun x ↦ by
      have hex : ∃ y : X, φ y = φ x := ⟨x, rfl⟩
      dsimp only [ψ]
      rw [dite_eq_left hex]
      exact hφ (Classical.choose_spec hex)
    have hpull : δ = (δ.comap ψ).comap φ := by
      rw [← Semidiversity.comap_comp]
      have : ψ ∘ φ = id := funext hψφ
      rw [this, Semidiversity.comap_id]
    rw [hpull]
    exact (isNegativeType_fin_three (δ.comap ψ)).comap φ

/-- Every diversity on a finite type of cardinality at most `3` has negative type. -/
theorem Diversity.isNegativeType_of_natCard_le_three {X : Type*} [Finite X]
    (hX : Nat.card X ≤ 3) (δ : Diversity X) : δ.IsNegativeType :=
  δ.toSemidiversity.isNegativeType_of_natCard_le_three hX

/-- Canonical isometric embedding `x ↦ (x, -x)` from `l1Diversity d` on `EuclideanSpace ℝ (Fin d)`
into `negTypeModelDiversity (2 * d)` on `EuclideanSpace ℝ (Fin (2 * d))`. -/
noncomputable def l1ToNegTypeEmbedding (d : ℕ) :
    EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin (2 * d)) :=
  fun x ↦ WithLp.toLp 2 fun j : Fin (2 * d) ↦
    if h : j.1 < d then x ⟨j.1, h⟩ else - x ⟨j.1 - d, by omega⟩

/-- `l1ToNegTypeEmbedding d` is an isometric embedding from `l1Diversity d` into
`negTypeModelDiversity (2 * d)`. -/
theorem isIsometricEmbedding_l1ToNegTypeEmbedding (d : ℕ) :
    Diversity.IsIsometricEmbedding (l1ToNegTypeEmbedding d)
      (l1Diversity d) (negTypeModelDiversity (2 * d)) := by
  intro A hA
  rcases A.eq_empty_or_nonempty with rfl | hAne
  · simp
  · rw [l1Diversity_eq_sum_sSup_sub_sInf hA hAne,
      negTypeModelDiversity_apply_of_nonempty (hA.image _) (hAne.image _)]
    let e : Fin d ⊕ Fin d ≃ Fin (2 * d) := finSumFinEquiv.trans (finCongr (two_mul d).symm)
    have he_inl : ∀ i : Fin d, (e (Sum.inl i)).1 = i.1 := fun _ ↦ rfl
    have he_inr : ∀ i : Fin d, (e (Sum.inr i)).1 = d + i.1 := fun _ ↦ rfl
    have hval_inl : ∀ (x : EuclideanSpace ℝ (Fin d)) (i : Fin d),
        (l1ToNegTypeEmbedding d x) (e (Sum.inl i)) = x i := fun x i ↦ by
      dsimp only [l1ToNegTypeEmbedding, PiLp.toLp_apply]
      rw [dite_eq_left (by rw [he_inl]; exact i.2)]; rfl
    have hval_inr : ∀ (x : EuclideanSpace ℝ (Fin d)) (i : Fin d),
        (l1ToNegTypeEmbedding d x) (e (Sum.inr i)) = - x i := fun x i ↦ by
      dsimp only [l1ToNegTypeEmbedding, PiLp.toLp_apply]
      rw [dite_eq_right (by rw [he_inr]; omega)]
      have hidx : (⟨(e (Sum.inr i)).1 - d, by omega⟩ : Fin d) = i := by
        ext; dsimp; rw [he_inr]; omega
      rw [hidx]
    have hzero_sum : ∀ x : EuclideanSpace ℝ (Fin d),
        (∑ j : Fin (2 * d), (l1ToNegTypeEmbedding d x) j) = 0 := fun x ↦ by
      rw [← e.sum_comp, Fintype.sum_sum_type]
      simp_rw [hval_inl, hval_inr, Finset.sum_neg_distrib, add_neg_cancel]
    have hinf : sInf ((fun y : EuclideanSpace ℝ (Fin (2 * d)) ↦ ∑ j : Fin (2 * d), y j) ''
        (l1ToNegTypeEmbedding d '' A)) = 0 := by
      rw [Set.image_image]
      rcases hAne with ⟨a₀, ha₀⟩
      have himg : ((fun x : EuclideanSpace ℝ (Fin d) ↦
          ∑ j : Fin (2 * d), (l1ToNegTypeEmbedding d x) j) '' A) = {0} := by
        ext r; simp only [Set.mem_image, Set.mem_singleton_iff, hzero_sum]
        exact ⟨fun ⟨_, _, hr⟩ ↦ hr.symm, fun hr ↦ ⟨a₀, ha₀, hr.symm⟩⟩
      rw [himg, csInf_singleton]
    rw [hinf, sub_zero, ← e.sum_comp, Fintype.sum_sum_type]
    have hsup1 : (∑ i : Fin d, sSup ((fun y : EuclideanSpace ℝ (Fin (2 * d)) ↦
        y (e (Sum.inl i))) '' (l1ToNegTypeEmbedding d '' A))) =
        ∑ i : Fin d, sSup ((fun a : EuclideanSpace ℝ (Fin d) ↦ a i) '' A) :=
      Finset.sum_congr rfl fun i _ ↦ by
        rw [Set.image_image]; congr 1; ext r
        simp only [Set.mem_image, hval_inl]
    have hsup2 : (∑ i : Fin d, sSup ((fun y : EuclideanSpace ℝ (Fin (2 * d)) ↦
        y (e (Sum.inr i))) '' (l1ToNegTypeEmbedding d '' A))) =
        ∑ i : Fin d, - sInf ((fun a : EuclideanSpace ℝ (Fin d) ↦ a i) '' A) :=
      Finset.sum_congr rfl fun i _ ↦ by
        rw [Set.image_image, neg_sInf_image_eq_sSup_neg _ hA hAne]; congr 1; ext r
        simp only [Set.mem_image, hval_inr]
    rw [hsup1, hsup2, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ (sub_eq_add_neg _ _).symm

/-- Every finite diversity admitting an isometric embedding into an `ℓ¹` diversity `l1Diversity d`
has negative type. -/
theorem Diversity.isNegativeType_of_exists_isometricEmbedding_l1Diversity
    {X : Type*} [Finite X] {δ : Diversity X}
    (h : ∃ (d : ℕ) (φ : X → EuclideanSpace ℝ (Fin d)),
      Diversity.IsIsometricEmbedding φ δ (l1Diversity d)) :
    δ.IsNegativeType := by
  rcases h with ⟨d, φ, hφ⟩
  exact Diversity.isNegativeType_of_isometricEmbedding_negTypeModelDiversity
    ((isIsometricEmbedding_l1ToNegTypeEmbedding d).comp hφ)

/-- Explicit symmetric diversity on `Fin 4` taking value `2` on cardinality `4`, `1` on
cardinalities `2` and `3`, and `0` on cardinalities `0` and `1`. -/
noncomputable def fourPointNonNegTypeDiversity : Diversity (Fin 4) :=
  Diversity.ofMonoInterSubadd
    (fun A ↦ if 4 ≤ A.ncard then 2 else if 2 ≤ A.ncard then 1 else 0)
    (fun _ ↦ by split_ifs <;> norm_num)
    (fun A hA ↦ False.elim (hA (Set.toFinite A)))
    (fun A hA ↦ by
      refine Iff.trans ?_ (Set.ncard_le_one hA)
      constructor
      · intro h; split_ifs at h <;> first | (norm_num at h; done) | omega
      · intro h; rw [ite_eq_right (by omega), ite_eq_right (by omega)])
    (fun A B hAB hB ↦ by
      have hle : A.ncard ≤ B.ncard := Set.ncard_le_ncard hAB hB
      split_ifs <;> first | (norm_num; done) | (exfalso; omega))
    (fun A B hA hB hAB ↦ by
      have hu : (A ∪ B).ncard + 1 ≤ A.ncard + B.ncard := by
        have := hAB.ncard_pos (hA.inter_of_left B)
        have := Set.ncard_union_add_ncard_inter A B hA hB; omega
      have hA4 : A.ncard ≤ 4 := by
        have := Set.ncard_le_ncard (Set.subset_univ A) Set.finite_univ
        rwa [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin] at this
      have hB4 : B.ncard ≤ 4 := by
        have := Set.ncard_le_ncard (Set.subset_univ B) Set.finite_univ
        rwa [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin] at this
      split_ifs <;> first | (norm_num; done) | (exfalso; omega))

@[simp, grind =]
theorem fourPointNonNegTypeDiversity_apply (A : Set (Fin 4)) :
    fourPointNonNegTypeDiversity A =
      if 4 ≤ A.ncard then 2 else if 2 ≤ A.ncard then 1 else 0 := rfl

/-- `fourPointNonNegTypeDiversity` is a symmetric diversity on `Fin 4`. -/
theorem isSymmetric_fourPointNonNegTypeDiversity :
    fourPointNonNegTypeDiversity.IsSymmetric := by
  intro A B _ _ hcard
  simp [hcard]

/-- `fourPointNonNegTypeDiversity` does *not* have negative type, witnessing sharpness of the
three-point threshold `Diversity.isNegativeType_of_natCard_le_three`. -/
theorem not_isNegativeType_fourPointNonNegTypeDiversity :
    ¬ fourPointNonNegTypeDiversity.IsNegativeType := by
  rw [Diversity.isNegativeType_iff, Semidiversity.isNegativeType_iff_mobius]
  intro h
  let Uf : Finset (Fin 4) := {0, 1}
  have hUne : (Uf : Set (Fin 4)).Nonempty := ⟨0, by simp [Uf]⟩
  have hUuniv : (Uf : Set (Fin 4)) ≠ Set.univ := by
    intro heq
    have hmem : (2 : Fin 4) ∈ (Uf : Set (Fin 4)) := heq ▸ Set.mem_univ _
    simp [Uf] at hmem
  have hm := h (Uf : Set (Fin 4)) hUne hUuniv
  rw [finsum_superset_eq_mobiusCoeff fourPointNonNegTypeDiversity.toSemidiversity Uf] at hm
  dsimp only [mobiusCoeff] at hm
  have hfilt : Finset.univ.filter (fun V : Finset (Fin 4) ↦ Uf ⊆ V) =
      {{0, 1}, {0, 1, 2}, {0, 1, 3}, {0, 1, 2, 3}} := by decide
  rw [hfilt, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_pair (by decide)] at hm
  simp only [Diversity.coe_toSemidiversity, fourPointNonNegTypeDiversity_apply,
    Set.ncard_coe_finset] at hm
  have hc1 : ({0, 1} : Finset (Fin 4)).card = 2 := by decide
  have hc2 : ({0, 1, 2} : Finset (Fin 4)).card = 3 := by decide
  have hc3 : ({0, 1, 3} : Finset (Fin 4)).card = 3 := by decide
  have hc4 : ({0, 1, 2, 3} : Finset (Fin 4)).card = 4 := by decide
  dsimp only [Uf] at hm
  rw [hc1, hc2, hc3, hc4] at hm
  norm_num at hm

end CorollariesAndCounterexample

end Metric
