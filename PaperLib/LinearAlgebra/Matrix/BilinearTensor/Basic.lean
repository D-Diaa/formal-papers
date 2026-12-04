/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Dual.Defs

/-!
# Bilinear Tensor Rank, Rank-One Decompositions, and Matrix Multiplication

Coordinate-free foundations for rank-one decompositions and tensor rank of `R`-bilinear maps
`B : M₁ →ₗ[R] M₂ →ₗ[R] M₃` over a commutative semiring `R`, together with column-major matrix
vectorization, vectorized rank-one maps, and rank bounds for matrix multiplication `(A, B) ↦ A * B`
and transpose-left matrix multiplication `(A, B) ↦ Aᵀ * B`. All results are proved unconditionally
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `PaperLib.LinearMap.BilinMap.rankOne`: rank-one bilinear map `(x, y) ↦ (u x * v y) • w` for dual
  functionals `u : Module.Dual R M₁`, `v : Module.Dual R M₂`, and `w : M₃`.
- `PaperLib.LinearMap.BilinMap.sumRankOne`: finite `Fin T` sum of rank-one bilinear maps.
- `PaperLib.LinearMap.BilinMap.HasRankDecomp`: existential predicate asserting
  `sumRankOne u v w = B`, with `hasRankDecomp_def`, `hasRankDecomp_iff`,
  `hasRankDecomp_iff_forall_apply`, `hasRankDecomp_zero`, `HasRankDecomp.mono`,
  `HasRankDecomp.compLeft`, `HasRankDecomp.compRight`, and `HasRankDecomp.postcomp`.
- `PaperLib.LinearMap.BilinMap.tensorRank`: minimal rank `sInf {T : ℕ | HasRankDecomp B T}`, with
  `tensorRank_def`, `tensorRank_zero`, `tensorRank_le_of_hasRankDecomp`,
  `hasRankDecomp_tensorRank`, `tensorRank_compLeft_le`, `tensorRank_compRight_le`, and
  `tensorRank_postcomp_le`.
- `PaperLib.LinearMap.BilinMap.eval_sum_pow_smul`,
  `PaperLib.LinearMap.BilinMap.eval_sum_pow_smul_congr`: expansion and congruence invariance of
  bilinear maps evaluated on power-weighted finite linear combinations.
- `PaperLib.Matrix.vecEquiv`, `PaperLib.Matrix.dotDual`, `PaperLib.Matrix.vecRankOne`:
  column-major matrix vectorization, dot-product dual functionals, and vectorized rank-one bilinear
  maps on matrices, together with `PaperLib.Matrix.sum_vecRankOne_eq_sumRankOne` and
  `PaperLib.Matrix.hasRankDecomp_of_sum_vecRankOne`.
- `PaperLib.Matrix.mulBilin`, `PaperLib.Matrix.transposeMulBilin`: bundled bilinear maps for
  `(A, B) ↦ A * B` and `(A, B) ↦ Aᵀ * B`, with `transposeMulBilin_eq_mulBilin_transpose`,
  `hasRankDecomp_mulBilin`, `tensorRank_mulBilin_le`,
  `hasRankDecomp_transposeMulBilin_of_mulBilin`, `hasRankDecomp_transposeMulBilin`, and
  `tensorRank_transposeMulBilin_le`.

## References

- J. M. Landsberg, *Tensors: Geometry and Applications*, Graduate Studies in Mathematics,
  Vol. 128, American Mathematical Society, 2012.
- V. Strassen, *Gaussian elimination is not optimal*, Numerische Mathematik 13 (1969), 354–356.
- R. A. Horn and C. R. Johnson, *Matrix Analysis*, 2nd ed., Cambridge University Press, 2013.
- N. Bourbaki, *Algebra I: Chapters 1–3*, Elements of Mathematics, Springer, 1989.
-/

public section

namespace PaperLib.LinearMap.BilinMap

section RankOne

variable {R M₁ M₂ M₃ : Type*} [CommSemiring R]
  [AddCommMonoid M₁] [AddCommMonoid M₂] [AddCommMonoid M₃]
  [Module R M₁] [Module R M₂] [Module R M₃]

/-- Rank-one `R`-bilinear map `(x, y) ↦ (u x * v y) • w` determined by dual functionals
`u : Module.Dual R M₁`, `v : Module.Dual R M₂`, and target vector `w : M₃`. -/
@[expose]
def rankOne (u : Module.Dual R M₁) (v : Module.Dual R M₂) (w : M₃) :
    M₁ →ₗ[R] M₂ →ₗ[R] M₃ :=
  _root_.LinearMap.mk₂ R (fun x y ↦ (u x * v y) • w)
    (fun x₁ x₂ y ↦ by simp [add_mul, add_smul])
    (fun c x y ↦ by simp [smul_eq_mul, mul_assoc, mul_smul])
    (fun x y₁ y₂ ↦ by simp [mul_add, add_smul])
    (fun c x y ↦ by simp [smul_eq_mul, mul_left_comm, mul_smul])

/-- Definitional characterization of `PaperLib.LinearMap.BilinMap.rankOne`. -/
theorem rankOne_def (u : Module.Dual R M₁) (v : Module.Dual R M₂) (w : M₃) :
    rankOne u v w = _root_.LinearMap.mk₂ R (fun x y ↦ (u x * v y) • w)
      (fun x₁ x₂ y ↦ by simp [add_mul, add_smul])
      (fun c x y ↦ by simp [smul_eq_mul, mul_assoc, mul_smul])
      (fun x y₁ y₂ ↦ by simp [mul_add, add_smul])
      (fun c x y ↦ by simp [smul_eq_mul, mul_left_comm, mul_smul]) := rfl

/-- Pointwise evaluation of `rankOne u v w` at `(x, y)`. -/
@[simp, grind =]
theorem rankOne_apply (u : Module.Dual R M₁) (v : Module.Dual R M₂) (w : M₃)
    (x : M₁) (y : M₂) :
    rankOne u v w x y = (u x * v y) • w := rfl

/-- A rank-one bilinear map with zero left functional vanishes. -/
@[simp]
theorem rankOne_zero_left (v : Module.Dual R M₂) (w : M₃) :
    rankOne (0 : Module.Dual R M₁) v w = 0 := by
  ext x y
  simp

/-- A rank-one bilinear map with zero right functional vanishes. -/
@[simp]
theorem rankOne_zero_right (u : Module.Dual R M₁) (w : M₃) :
    rankOne u (0 : Module.Dual R M₂) w = 0 := by
  ext x y
  simp

/-- A rank-one bilinear map with zero target vector vanishes. -/
@[simp]
theorem rankOne_zero_vec (u : Module.Dual R M₁) (v : Module.Dual R M₂) :
    rankOne u v (0 : M₃) = 0 := by
  ext x y
  simp

/-- Precomposing the first argument of `rankOne u v w` with `f` pulls `f` into `u`. -/
@[simp]
theorem rankOne_comp {N₁ : Type*} [AddCommMonoid N₁] [Module R N₁]
    (u : Module.Dual R M₁) (v : Module.Dual R M₂) (w : M₃) (f : N₁ →ₗ[R] M₁) :
    (rankOne u v w).comp f = rankOne (u ∘ₗ f) v w := by
  ext x y
  simp

/-- Precomposing the second argument of `rankOne u v w` with `g` pulls `g` into `v`. -/
@[simp]
theorem rankOne_compl₂ {N₂ : Type*} [AddCommMonoid N₂] [Module R N₂]
    (u : Module.Dual R M₁) (v : Module.Dual R M₂) (w : M₃) (g : N₂ →ₗ[R] M₂) :
    (rankOne u v w).compl₂ g = rankOne u (v ∘ₗ g) w := by
  ext x y
  simp

/-- Postcomposing the output of `rankOne u v w` with `h` applies `h` to `w`. -/
@[simp]
theorem rankOne_compr₂ {N₃ : Type*} [AddCommMonoid N₃] [Module R N₃]
    (u : Module.Dual R M₁) (v : Module.Dual R M₂) (w : M₃) (h : M₃ →ₗ[R] N₃) :
    (rankOne u v w).compr₂ h = rankOne u v (h w) := by
  ext x y
  simp

/-- Finite sum `∑ r : Fin T, rankOne (u r) (v r) (w r)` of `T` rank-one `R`-bilinear maps. -/
@[expose]
def sumRankOne {T : ℕ} (u : Fin T → Module.Dual R M₁) (v : Fin T → Module.Dual R M₂)
    (w : Fin T → M₃) : M₁ →ₗ[R] M₂ →ₗ[R] M₃ :=
  ∑ r : Fin T, rankOne (u r) (v r) (w r)

/-- Definitional characterization of `PaperLib.LinearMap.BilinMap.sumRankOne`. -/
theorem sumRankOne_def {T : ℕ} (u : Fin T → Module.Dual R M₁) (v : Fin T → Module.Dual R M₂)
    (w : Fin T → M₃) :
    sumRankOne u v w = ∑ r : Fin T, rankOne (u r) (v r) (w r) := rfl

/-- Pointwise evaluation of `sumRankOne u v w` at `(x, y)`. -/
@[simp, grind =]
theorem sumRankOne_apply {T : ℕ} (u : Fin T → Module.Dual R M₁) (v : Fin T → Module.Dual R M₂)
    (w : Fin T → M₃) (x : M₁) (y : M₂) :
    sumRankOne u v w x y = ∑ r : Fin T, (u r x * v r y) • w r := by
  rw [sumRankOne_def, _root_.LinearMap.sum_apply, _root_.LinearMap.sum_apply]
  simp

/-- Precomposing the first argument of `sumRankOne u v w` with `f` pulls `f` into each `u r`. -/
@[simp]
theorem sumRankOne_comp {N₁ : Type*} [AddCommMonoid N₁] [Module R N₁] {T : ℕ}
    (u : Fin T → Module.Dual R M₁) (v : Fin T → Module.Dual R M₂) (w : Fin T → M₃)
    (f : N₁ →ₗ[R] M₁) :
    (sumRankOne u v w).comp f = sumRankOne (fun r ↦ u r ∘ₗ f) v w := by
  ext x y
  simp

/-- Precomposing the second argument of `sumRankOne u v w` with `g` pulls `g` into each `v r`. -/
@[simp]
theorem sumRankOne_compl₂ {N₂ : Type*} [AddCommMonoid N₂] [Module R N₂] {T : ℕ}
    (u : Fin T → Module.Dual R M₁) (v : Fin T → Module.Dual R M₂) (w : Fin T → M₃)
    (g : N₂ →ₗ[R] M₂) :
    (sumRankOne u v w).compl₂ g = sumRankOne u (fun r ↦ v r ∘ₗ g) w := by
  ext x y
  simp

/-- Postcomposing the output of `sumRankOne u v w` with `h` applies `h` to each `w r`. -/
@[simp]
theorem sumRankOne_compr₂ {N₃ : Type*} [AddCommMonoid N₃] [Module R N₃] {T : ℕ}
    (u : Fin T → Module.Dual R M₁) (v : Fin T → Module.Dual R M₂) (w : Fin T → M₃)
    (h : M₃ →ₗ[R] N₃) :
    (sumRankOne u v w).compr₂ h = sumRankOne u v (fun r ↦ h (w r)) := by
  ext x y
  simp [map_sum]

end RankOne

section RankDecomp

variable {R M₁ M₂ M₃ : Type*} [CommSemiring R]
  [AddCommMonoid M₁] [AddCommMonoid M₂] [AddCommMonoid M₃]
  [Module R M₁] [Module R M₂] [Module R M₃]

/-- Predicate asserting that an `R`-bilinear map `B` admits a rank-`T` decomposition as a sum of
`T` rank-one bilinear maps `sumRankOne u v w = B`. -/
@[expose]
def HasRankDecomp (B : M₁ →ₗ[R] M₂ →ₗ[R] M₃) (T : ℕ) : Prop :=
  ∃ (u : Fin T → Module.Dual R M₁) (v : Fin T → Module.Dual R M₂) (w : Fin T → M₃),
    sumRankOne u v w = B

/-- Definitional equality for `PaperLib.LinearMap.BilinMap.HasRankDecomp`. -/
theorem hasRankDecomp_def (B : M₁ →ₗ[R] M₂ →ₗ[R] M₃) (T : ℕ) :
    HasRankDecomp B T =
      (∃ (u : Fin T → Module.Dual R M₁) (v : Fin T → Module.Dual R M₂) (w : Fin T → M₃),
        sumRankOne u v w = B) := rfl

/-- Characterization of `HasRankDecomp B T` by existence of rank-one factors summing to `B`. -/
theorem hasRankDecomp_iff (B : M₁ →ₗ[R] M₂ →ₗ[R] M₃) (T : ℕ) :
    HasRankDecomp B T ↔
      ∃ (u : Fin T → Module.Dual R M₁) (v : Fin T → Module.Dual R M₂) (w : Fin T → M₃),
        sumRankOne u v w = B := Iff.rfl

/-- Pointwise characterization of `HasRankDecomp B T` on all pairs `(x, y)`. -/
theorem hasRankDecomp_iff_forall_apply (B : M₁ →ₗ[R] M₂ →ₗ[R] M₃) (T : ℕ) :
    HasRankDecomp B T ↔
      ∃ (u : Fin T → Module.Dual R M₁) (v : Fin T → Module.Dual R M₂) (w : Fin T → M₃),
        ∀ x y, ∑ r : Fin T, (u r x * v r y) • w r = B x y := by
  simp only [hasRankDecomp_iff, _root_.LinearMap.ext_iff₂, sumRankOne_apply]

/-- The zero bilinear map admits a rank-`0` decomposition. -/
@[simp]
theorem hasRankDecomp_zero : HasRankDecomp (0 : M₁ →ₗ[R] M₂ →ₗ[R] M₃) 0 :=
  ⟨0, 0, 0, by ext x y; simp⟩

/-- Monotonicity of rank decompositions: any rank-`T₁` decomposition yields a rank-`T₂`
decomposition for `T₁ ≤ T₂` by zero-padding. -/
theorem HasRankDecomp.mono {B : M₁ →ₗ[R] M₂ →ₗ[R] M₃} {T₁ T₂ : ℕ}
    (h : HasRankDecomp B T₁) (hT : T₁ ≤ T₂) : HasRankDecomp B T₂ := by
  obtain ⟨u, v, w, rfl⟩ := h
  let e : Fin T₁ ↪ Fin T₂ := Fin.castLEEmb hT
  let u' : Fin T₂ → Module.Dual R M₁ := fun j ↦ if hj : (j : ℕ) < T₁ then u ⟨j, hj⟩ else 0
  let v' : Fin T₂ → Module.Dual R M₂ := fun j ↦ if hj : (j : ℕ) < T₁ then v ⟨j, hj⟩ else 0
  let w' : Fin T₂ → M₃ := fun j ↦ if hj : (j : ℕ) < T₁ then w ⟨j, hj⟩ else 0
  refine ⟨u', v', w', ?_⟩
  rw [sumRankOne_def, sumRankOne_def]
  have hmap :
      ∑ j ∈ Finset.univ.map e, rankOne (u' j) (v' j) (w' j) =
        ∑ i : Fin T₁, rankOne (u' (e i)) (v' (e i)) (w' (e i)) :=
    Finset.sum_map Finset.univ e fun j ↦ rankOne (u' j) (v' j) (w' j)
  symm
  calc ∑ i : Fin T₁, rankOne (u i) (v i) (w i)
      = ∑ i : Fin T₁, rankOne (u' (e i)) (v' (e i)) (w' (e i)) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          simp [u', v', w', e, i.isLt]
    _ = ∑ j ∈ Finset.univ.map e, rankOne (u' j) (v' j) (w' j) := hmap.symm
    _ = ∑ j : Fin T₂, rankOne (u' j) (v' j) (w' j) := by
          refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ ?_
          have hnot : ¬ (j : ℕ) < T₁ := fun hlt ↦
            hj (Finset.mem_map.mpr ⟨⟨j, hlt⟩, Finset.mem_univ _, rfl⟩)
          have hw : w' j = 0 := by simp [w', hnot]
          rw [hw, rankOne_zero_vec]

/-- Precomposing the first argument of `B` with a linear map preserves `HasRankDecomp · T`. -/
theorem HasRankDecomp.compLeft {N₁ : Type*} [AddCommMonoid N₁] [Module R N₁]
    {B : M₁ →ₗ[R] M₂ →ₗ[R] M₃} {T : ℕ} (h : HasRankDecomp B T) (f : N₁ →ₗ[R] M₁) :
    HasRankDecomp (B.comp f) T := by
  obtain ⟨u, v, w, rfl⟩ := h
  exact ⟨fun r ↦ u r ∘ₗ f, v, w, (sumRankOne_comp u v w f).symm⟩

/-- Precomposing the second argument of `B` with a linear map preserves `HasRankDecomp · T`. -/
theorem HasRankDecomp.compRight {N₂ : Type*} [AddCommMonoid N₂] [Module R N₂]
    {B : M₁ →ₗ[R] M₂ →ₗ[R] M₃} {T : ℕ} (h : HasRankDecomp B T) (g : N₂ →ₗ[R] M₂) :
    HasRankDecomp (B.compl₂ g) T := by
  obtain ⟨u, v, w, rfl⟩ := h
  exact ⟨u, fun r ↦ v r ∘ₗ g, w, (sumRankOne_compl₂ u v w g).symm⟩

/-- Postcomposing the output of `B` with a linear map preserves `HasRankDecomp · T`. -/
theorem HasRankDecomp.postcomp {N₃ : Type*} [AddCommMonoid N₃] [Module R N₃]
    {B : M₁ →ₗ[R] M₂ →ₗ[R] M₃} {T : ℕ} (h : HasRankDecomp B T) (f : M₃ →ₗ[R] N₃) :
    HasRankDecomp (B.compr₂ f) T := by
  obtain ⟨u, v, w, rfl⟩ := h
  exact ⟨u, v, fun r ↦ f (w r), (sumRankOne_compr₂ u v w f).symm⟩

/-- Bilinear tensor rank of `B : M₁ →ₗ[R] M₂ →ₗ[R] M₃`, defined as the least `T : ℕ` admitting
a rank-`T` decomposition `HasRankDecomp B T` (totalized to `0` when no finite rank decomposition
exists). -/
@[expose]
noncomputable def tensorRank (B : M₁ →ₗ[R] M₂ →ₗ[R] M₃) : ℕ :=
  sInf {T : ℕ | HasRankDecomp B T}

/-- Definitional equality for `PaperLib.LinearMap.BilinMap.tensorRank`. -/
theorem tensorRank_def (B : M₁ →ₗ[R] M₂ →ₗ[R] M₃) :
    tensorRank B = sInf {T : ℕ | HasRankDecomp B T} := rfl

/-- The tensor rank of the zero bilinear map is `0`. -/
@[simp]
theorem tensorRank_zero : tensorRank (0 : M₁ →ₗ[R] M₂ →ₗ[R] M₃) = 0 := by
  rw [tensorRank_def, Nat.sInf_eq_zero]
  exact Or.inl hasRankDecomp_zero

/-- Any rank-`T` decomposition of `B` bounds `tensorRank B` above by `T`. -/
theorem tensorRank_le_of_hasRankDecomp {B : M₁ →ₗ[R] M₂ →ₗ[R] M₃} {T : ℕ}
    (h : HasRankDecomp B T) : tensorRank B ≤ T :=
  Nat.sInf_le h

/-- When `B` admits at least one finite rank decomposition, `tensorRank B` is achieved by a
rank decomposition of `B`. -/
theorem hasRankDecomp_tensorRank {B : M₁ →ₗ[R] M₂ →ₗ[R] M₃}
    (h : ∃ T, HasRankDecomp B T) : HasRankDecomp B (tensorRank B) :=
  Nat.sInf_mem (s := {T : ℕ | HasRankDecomp B T}) h

/-- Precomposing the first argument of `B` with a linear map does not increase `tensorRank`
(assuming `B` has finite tensor rank). -/
theorem tensorRank_compLeft_le {N₁ : Type*} [AddCommMonoid N₁] [Module R N₁]
    {B : M₁ →ₗ[R] M₂ →ₗ[R] M₃} (h : ∃ T, HasRankDecomp B T) (f : N₁ →ₗ[R] M₁) :
    tensorRank (B.comp f) ≤ tensorRank B :=
  tensorRank_le_of_hasRankDecomp ((hasRankDecomp_tensorRank h).compLeft f)

/-- Precomposing the second argument of `B` with a linear map does not increase `tensorRank`
(assuming `B` has finite tensor rank). -/
theorem tensorRank_compRight_le {N₂ : Type*} [AddCommMonoid N₂] [Module R N₂]
    {B : M₁ →ₗ[R] M₂ →ₗ[R] M₃} (h : ∃ T, HasRankDecomp B T) (g : N₂ →ₗ[R] M₂) :
    tensorRank (B.compl₂ g) ≤ tensorRank B :=
  tensorRank_le_of_hasRankDecomp ((hasRankDecomp_tensorRank h).compRight g)

/-- Postcomposing the output of `B` with a linear map does not increase `tensorRank`
(assuming `B` has finite tensor rank). -/
theorem tensorRank_postcomp_le {N₃ : Type*} [AddCommMonoid N₃] [Module R N₃]
    {B : M₁ →ₗ[R] M₂ →ₗ[R] M₃} (h : ∃ T, HasRankDecomp B T) (f : M₃ →ₗ[R] N₃) :
    tensorRank (B.compr₂ f) ≤ tensorRank B :=
  tensorRank_le_of_hasRankDecomp ((hasRankDecomp_tensorRank h).postcomp f)

end RankDecomp

section PowerSumEval

variable {R M₁ M₂ M₃ : Type*} [CommSemiring R]
  [AddCommMonoid M₁] [AddCommMonoid M₂] [AddCommMonoid M₃]
  [Module R M₁] [Module R M₂] [Module R M₃]

/-- Evaluating an `R`-bilinear map `B` on two power-weighted finite linear combinations
`∑ i ∈ s₁, (x ^ e₁ i) • A i` and `∑ j ∈ s₂, (x ^ e₂ j) • C j` expands as the double sum
`∑ i ∈ s₁, ∑ j ∈ s₂, (x ^ (e₁ i + e₂ j)) • B (A i) (C j)`. -/
theorem eval_sum_pow_smul {ι₁ ι₂ : Type*} (B : M₁ →ₗ[R] M₂ →ₗ[R] M₃)
    (s₁ : Finset ι₁) (s₂ : Finset ι₂) (e₁ : ι₁ → ℕ) (e₂ : ι₂ → ℕ)
    (A : ι₁ → M₁) (C : ι₂ → M₂) (x : R) :
    B (∑ i ∈ s₁, (x ^ e₁ i) • A i) (∑ j ∈ s₂, (x ^ e₂ j) • C j) =
      ∑ i ∈ s₁, ∑ j ∈ s₂, (x ^ (e₁ i + e₂ j)) • B (A i) (C j) := by
  rw [_root_.LinearMap.map_sum₂]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [_root_.LinearMap.map_smul₂, map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_smul, smul_smul, ← pow_add]

/-- If two `R`-bilinear maps `B₁` and `B₂` agree (`B₁ = B₂`, for instance `sumRankOne u v w = B`),
then their evaluations on any power-weighted finite linear combinations agree for every `x : R`
and every summand `B₁ (A i) (C j)` agrees with `B₂ (A i) (C j)`. -/
theorem eval_sum_pow_smul_congr {ι₁ ι₂ : Type*} {B₁ B₂ : M₁ →ₗ[R] M₂ →ₗ[R] M₃}
    (hB : B₁ = B₂) (s₁ : Finset ι₁) (s₂ : Finset ι₂) (e₁ : ι₁ → ℕ) (e₂ : ι₂ → ℕ)
    (A : ι₁ → M₁) (C : ι₂ → M₂) :
    (∀ x : R,
      B₁ (∑ i ∈ s₁, (x ^ e₁ i) • A i) (∑ j ∈ s₂, (x ^ e₂ j) • C j) =
        B₂ (∑ i ∈ s₁, (x ^ e₁ i) • A i) (∑ j ∈ s₂, (x ^ e₂ j) • C j)) ∧
      (∀ i j, B₁ (A i) (C j) = B₂ (A i) (C j)) := by
  subst hB
  exact ⟨fun _ ↦ rfl, fun _ _ ↦ rfl⟩

end PowerSumEval

end PaperLib.LinearMap.BilinMap

namespace PaperLib.Matrix

open _root_.Matrix

/-- Column-major vectorization linear equivalence `Matrix m n R ≃ₗ[R] (n × m → R)`, sending
`A` to `fun (j, i) ↦ A i j`. -/
@[expose]
def vecEquiv (m n R : Type*) [Semiring R] : Matrix m n R ≃ₗ[R] (n × m → R) where
  toFun A p := A p.2 p.1
  invFun v := _root_.Matrix.of fun i j ↦ v (j, i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := by ext i j; rfl
  right_inv _ := by ext ⟨j, i⟩; rfl

/-- Evaluation of column-major vectorization `vecEquiv m n R A` at `(j, i)` is `A i j`. -/
@[simp, grind =]
theorem vecEquiv_apply (m n R : Type*) [Semiring R] (A : Matrix m n R) (j : n) (i : m) :
    vecEquiv m n R A (j, i) = A i j := rfl

/-- Evaluation of inverse vectorization `(vecEquiv m n R).symm v` at `(i, j)` is `v (j, i)`. -/
@[simp, grind =]
theorem vecEquiv_symm_apply (m n R : Type*) [Semiring R] (v : n × m → R) (i : m) (j : n) :
    (vecEquiv m n R).symm v i j = v (j, i) := rfl

/-- The dot-product linear functional `v ↦ ∑ i, u i * v i` on `ι → R`. -/
@[expose]
def dotDual {ι R : Type*} [Fintype ι] [CommSemiring R] (u : ι → R) : Module.Dual R (ι → R) where
  toFun v := ∑ i, u i * v i
  map_add' v₁ v₂ := by simp [mul_add, Finset.sum_add_distrib]
  map_smul' c v := by simp [Finset.mul_sum, mul_left_comm]

/-- Evaluation of `PaperLib.Matrix.dotDual u` on `v : ι → R`. -/
@[simp, grind =]
theorem dotDual_apply {ι R : Type*} [Fintype ι] [CommSemiring R] (u v : ι → R) :
    dotDual u v = ∑ i, u i * v i := rfl

/-- Rank-one `R`-bilinear map on matrices induced by column-major vectorization `vecEquiv` and
dot-product functionals `dotDual u`, `dotDual v`, and reshaped target vector `w`. -/
@[expose]
def vecRankOne {m₁ n₁ m₂ n₂ m₃ n₃ R : Type*}
    [Fintype m₁] [Fintype n₁] [Fintype m₂] [Fintype n₂] [CommSemiring R]
    (u : n₁ × m₁ → R) (v : n₂ × m₂ → R) (w : n₃ × m₃ → R) :
    Matrix m₁ n₁ R →ₗ[R] Matrix m₂ n₂ R →ₗ[R] Matrix m₃ n₃ R :=
  LinearMap.BilinMap.rankOne
    (dotDual u ∘ₗ (vecEquiv m₁ n₁ R).toLinearMap)
    (dotDual v ∘ₗ (vecEquiv m₂ n₂ R).toLinearMap)
    ((vecEquiv m₃ n₃ R).symm w)

/-- Evaluation of `PaperLib.Matrix.vecRankOne u v w` on matrices `A` and `B`. -/
@[simp, grind =]
theorem vecRankOne_apply {m₁ n₁ m₂ n₂ m₃ n₃ R : Type*}
    [Fintype m₁] [Fintype n₁] [Fintype m₂] [Fintype n₂] [CommSemiring R]
    (u : n₁ × m₁ → R) (v : n₂ × m₂ → R) (w : n₃ × m₃ → R)
    (A : Matrix m₁ n₁ R) (B : Matrix m₂ n₂ R) :
    vecRankOne u v w A B =
      ((∑ p : n₁ × m₁, u p * A p.2 p.1) * (∑ q : n₂ × m₂, v q * B q.2 q.1)) •
        (vecEquiv m₃ n₃ R).symm w := rfl

/-- A finite sum of `vecRankOne` terms equals `PaperLib.LinearMap.BilinMap.sumRankOne` of the
corresponding vectorized dual functionals and reshaped target matrices. -/
theorem sum_vecRankOne_eq_sumRankOne {m₁ n₁ m₂ n₂ m₃ n₃ R : Type*}
    [Fintype m₁] [Fintype n₁] [Fintype m₂] [Fintype n₂] [CommSemiring R] {T : ℕ}
    (u : Fin T → n₁ × m₁ → R) (v : Fin T → n₂ × m₂ → R) (w : Fin T → n₃ × m₃ → R) :
    ∑ r : Fin T, vecRankOne (u r) (v r) (w r) =
      LinearMap.BilinMap.sumRankOne
        (fun r ↦ dotDual (u r) ∘ₗ (vecEquiv m₁ n₁ R).toLinearMap)
        (fun r ↦ dotDual (v r) ∘ₗ (vecEquiv m₂ n₂ R).toLinearMap)
        (fun r ↦ (vecEquiv m₃ n₃ R).symm (w r)) := rfl

/-- Any bilinear map on matrices realized as a `Fin T` sum of `vecRankOne` maps admits a
rank-`T` decomposition. -/
theorem hasRankDecomp_of_sum_vecRankOne {m₁ n₁ m₂ n₂ m₃ n₃ R : Type*}
    [Fintype m₁] [Fintype n₁] [Fintype m₂] [Fintype n₂] [CommSemiring R]
    {B : Matrix m₁ n₁ R →ₗ[R] Matrix m₂ n₂ R →ₗ[R] Matrix m₃ n₃ R} {T : ℕ}
    (u : Fin T → n₁ × m₁ → R) (v : Fin T → n₂ × m₂ → R) (w : Fin T → n₃ × m₃ → R)
    (h : ∑ r : Fin T, vecRankOne (u r) (v r) (w r) = B) :
    LinearMap.BilinMap.HasRankDecomp B T :=
  ⟨_, _, _, h⟩

/-- Matrix multiplication `(A, B) ↦ A * B` bundled as an `R`-bilinear map. -/
@[expose]
def mulBilin (a b c R : Type*) [Fintype b] [CommSemiring R] :
    Matrix a b R →ₗ[R] Matrix b c R →ₗ[R] Matrix a c R :=
  _root_.LinearMap.mk₂ R (· * ·)
    _root_.Matrix.add_mul _root_.Matrix.smul_mul _root_.Matrix.mul_add
    (fun r A B ↦ _root_.Matrix.mul_smul A r B)

/-- Evaluation of `PaperLib.Matrix.mulBilin` on `(A, B)` is `A * B`. -/
@[simp, grind =]
theorem mulBilin_apply (a b c R : Type*) [Fintype b] [CommSemiring R]
    (A : Matrix a b R) (B : Matrix b c R) :
    mulBilin a b c R A B = A * B := rfl

/-- Transpose-left matrix multiplication `(A, B) ↦ Aᵀ * B` bundled as an `R`-bilinear map. -/
@[expose]
def transposeMulBilin (a b c R : Type*) [Fintype a] [CommSemiring R] :
    Matrix a b R →ₗ[R] Matrix a c R →ₗ[R] Matrix b c R :=
  (mulBilin b a c R).comp (transposeLinearEquiv a b R R).toLinearMap

/-- Evaluation of `PaperLib.Matrix.transposeMulBilin` on `(A, B)` is `Aᵀ * B`. -/
@[simp, grind =]
theorem transposeMulBilin_apply (a b c R : Type*) [Fintype a] [CommSemiring R]
    (A : Matrix a b R) (B : Matrix a c R) :
    transposeMulBilin a b c R A B = Aᵀ * B := rfl

/-- `transposeMulBilin a b c R` factors as `mulBilin b a c R` precomposed on the left with
matrix transposition `transposeLinearEquiv a b R R`. -/
theorem transposeMulBilin_eq_mulBilin_transpose (a b c R : Type*) [Fintype a] [CommSemiring R] :
    transposeMulBilin a b c R =
      (mulBilin b a c R).comp (transposeLinearEquiv a b R R).toLinearMap := rfl

private def entryDual (m n R : Type*) [Semiring R] (i : m) (j : n) :
    Module.Dual R (Matrix m n R) where
  toFun A := A i j
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Standard triple-sum rank-`(a * b * c)` decomposition of `(a, b, c)` matrix multiplication
over any commutative semiring `R`. -/
theorem hasRankDecomp_mulBilin (a b c : ℕ) (R : Type*) [CommSemiring R] :
    LinearMap.BilinMap.HasRankDecomp (mulBilin (Fin a) (Fin b) (Fin c) R) (a * b * c) := by
  let e : (Fin a × Fin b) × Fin c ≃ Fin (a * b * c) :=
    (finProdFinEquiv.prodCongr (Equiv.refl (Fin c))).trans finProdFinEquiv
  let u : Fin (a * b * c) → Module.Dual R (Matrix (Fin a) (Fin b) R) := fun r ↦
    entryDual (Fin a) (Fin b) R (e.symm r).1.1 (e.symm r).1.2
  let v : Fin (a * b * c) → Module.Dual R (Matrix (Fin b) (Fin c) R) := fun r ↦
    entryDual (Fin b) (Fin c) R (e.symm r).1.2 (e.symm r).2
  let w : Fin (a * b * c) → Matrix (Fin a) (Fin c) R := fun r ↦
    _root_.Matrix.of fun i' k' ↦ if i' = (e.symm r).1.1 ∧ k' = (e.symm r).2 then 1 else 0
  refine ⟨u, v, w, ?_⟩
  ext A B i₀ k₀
  rw [LinearMap.BilinMap.sumRankOne_apply, mulBilin_apply, _root_.Matrix.mul_apply,
    _root_.Matrix.sum_apply]
  let f : (Fin a × Fin b) × Fin c → R := fun p ↦
    (A p.1.1 p.1.2 * B p.1.2 p.2) * (if i₀ = p.1.1 ∧ k₀ = p.2 then 1 else 0)
  have hsum :
      (∑ x : Fin (a * b * c), ((u x A * v x B) • w x) i₀ k₀) =
        ∑ x : Fin (a * b * c), f (e.symm x) :=
    Finset.sum_congr rfl fun _ _ ↦ rfl
  rw [hsum, e.symm.sum_comp f, Fintype.sum_prod_type f,
    Fintype.sum_prod_type (fun ab : Fin a × Fin b ↦ ∑ k : Fin c, f (ab, k))]
  dsimp only [f]
  rw [Finset.sum_eq_single i₀]
  · rw [Finset.sum_comm, Finset.sum_eq_single k₀]
    · simp
    · intro k _ hk
      exact Finset.sum_eq_zero fun j _ ↦ by simp [hk.symm]
    · intro hk
      exact absurd (Finset.mem_univ k₀) hk
  · intro i _ hi
    exact Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun k _ ↦ by simp [hi.symm]
  · intro hi
    exact absurd (Finset.mem_univ i₀) hi

/-- The tensor rank of `(a, b, c)` matrix multiplication over any commutative semiring `R` is at
most `a * b * c`. -/
theorem tensorRank_mulBilin_le (a b c : ℕ) (R : Type*) [CommSemiring R] :
    LinearMap.BilinMap.tensorRank (mulBilin (Fin a) (Fin b) (Fin c) R) ≤ a * b * c :=
  LinearMap.BilinMap.tensorRank_le_of_hasRankDecomp (hasRankDecomp_mulBilin a b c R)

/-- Any rank-`T` decomposition of `(b, a, c)` matrix multiplication induces a rank-`T`
decomposition of `(a, b, c)` transpose-left matrix multiplication `(A, B) ↦ Aᵀ * B`. -/
theorem hasRankDecomp_transposeMulBilin_of_mulBilin {a b c : Type*}
    [Fintype a] {R : Type*} [CommSemiring R] {T : ℕ}
    (h : LinearMap.BilinMap.HasRankDecomp (mulBilin b a c R) T) :
    LinearMap.BilinMap.HasRankDecomp (transposeMulBilin a b c R) T := by
  rw [transposeMulBilin_eq_mulBilin_transpose]
  exact h.compLeft (transposeLinearEquiv a b R R).toLinearMap

/-- Standard rank-`(b * a * c)` decomposition of `(a, b, c)` transpose-left matrix
multiplication `(A, B) ↦ Aᵀ * B` over any commutative semiring `R`. -/
theorem hasRankDecomp_transposeMulBilin (a b c : ℕ) (R : Type*) [CommSemiring R] :
    LinearMap.BilinMap.HasRankDecomp (transposeMulBilin (Fin a) (Fin b) (Fin c) R)
      (b * a * c) :=
  hasRankDecomp_transposeMulBilin_of_mulBilin (hasRankDecomp_mulBilin b a c R)

/-- The tensor rank of `(a, b, c)` transpose-left matrix multiplication `(A, B) ↦ Aᵀ * B` over any
commutative semiring `R` is at most `b * a * c`. -/
theorem tensorRank_transposeMulBilin_le (a b c : ℕ) (R : Type*) [CommSemiring R] :
    LinearMap.BilinMap.tensorRank (transposeMulBilin (Fin a) (Fin b) (Fin c) R) ≤
      b * a * c :=
  LinearMap.BilinMap.tensorRank_le_of_hasRankDecomp (hasRankDecomp_transposeMulBilin a b c R)

end PaperLib.Matrix
