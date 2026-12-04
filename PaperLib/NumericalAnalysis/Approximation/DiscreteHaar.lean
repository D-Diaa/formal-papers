module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Discrete Orthogonal Haar Wavelet Transforms in 1D and 2D

This module develops finite-dimensional discrete orthogonal Haar wavelet transforms on dyadic grids
of sizes `2 ^ L` and `2 ^ L × 2 ^ L` inside `namespace DiscreteHaar`:

1. **1D Haar index set and single-step filter bank**: `DiscreteHaar.HaarIndex1D`
   (`|I₁(L)| = 2 ^ L`), the single-step linear isometry equivalence `DiscreteHaar.haarStepEquiv`
   mapping `x ∈ ℝ^{2n}` to `((x_{2j} + x_{2j+1}) / √2, (x_{2j} - x_{2j+1}) / √2)`, its explicit
   inverse, orthogonal matrix representation `DiscreteHaar.haarStepMatrix`, and Lebesgue volume
   preservation.
2. **Iterated 1D multiresolution Haar transform**: `DiscreteHaar.haarTransform1D L` as a
   `LinearIsometryEquiv` `EuclideanSpace ℝ (Fin (2 ^ L)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (HaarIndex1D L)`,
   step recurrences, closed-form global scaling average
   `haarTransform1D L x none = (∑ i, x i) / √(2 ^ L)`, `L = 1` closed form, Parseval and
   inner-product preservation, orthogonal matrix `DiscreteHaar.haarMatrix1D`, and Lebesgue volume
   preservation.
3. **Separable 2D discrete Haar transform**: `DiscreteHaar.DetailSubband2D` (`lh`, `hl`, `hh`),
   `DiscreteHaar.HaarIndex2D` (`|I₂(L)| = 2 ^ (2 * L)`), horizontal and vertical single-step filters
   `DiscreteHaar.haarStepHoriz` and `DiscreteHaar.haarStepVert`, their commutation
   `DiscreteHaar.haarStep2DEquiv_comm`, closed-form four-subband formulas, the iterated 2D linear
   isometry `DiscreteHaar.haarTransform2D L`, closed-form coarsest average
   `(∑ i, ∑ j, x (i, j)) / 2 ^ L`, and Lebesgue volume preservation.
4. **Concrete evaluations and sharpness**: exact `L = 2` 1D evaluation on `(1, 3, 5, 7)`, exact
   `L = 1` 2D evaluation on `((1, 2), (3, 4))`, and a normalization sharpness counterexample
   showing that omitting `1 / √2` breaks Euclidean isometry.

## Main declarations

* `DiscreteHaar.HaarIndex1D`, `DiscreteHaar.card_haarIndex1D`, `DiscreteHaar.haarStepEquiv`,
  `DiscreteHaar.haarStepMatrix`, `DiscreteHaar.haarStepMatrix_mul_transpose`,
  `DiscreteHaar.haarStepMatrix_transpose_mul`, `DiscreteHaar.measurePreserving_haarStepEquiv`.
* `DiscreteHaar.haarTransform1D`, `DiscreteHaar.haarTransform1D_apply_none_eq_sum`,
  `DiscreteHaar.haarTransform1D_one_apply_none`, `DiscreteHaar.haarTransform1D_one_apply_detail`,
  `DiscreteHaar.haarTransform1D_norm_sq`, `DiscreteHaar.haarMatrix1D`,
  `DiscreteHaar.haarMatrix1D_mul_transpose`, `DiscreteHaar.haarMatrix1D_transpose_mul`,
  `DiscreteHaar.measurePreserving_haarTransform1D`.
* `DiscreteHaar.DetailSubband2D`, `DiscreteHaar.HaarIndex2D`, `DiscreteHaar.card_haarIndex2D`,
  `DiscreteHaar.haarStepHoriz`, `DiscreteHaar.haarStepVert`, `DiscreteHaar.haarStep2DEquiv`,
  `DiscreteHaar.haarStep2DEquiv_comm`, `DiscreteHaar.haarTransform2D`,
  `DiscreteHaar.haarTransform2D_apply_none_eq_sum`,
  `DiscreteHaar.measurePreserving_haarTransform2D`.
* `DiscreteHaar.haarTransform1D_two_witness`, `DiscreteHaar.haarTransform2D_one_witness`,
  `DiscreteHaar.unnormalized_haar_not_isometry`.
-/

@[expose] public section

open scoped BigOperators Matrix RealInnerProductSpace

namespace DiscreteHaar

/-! ### Euclidean Reindexing, Direct-Sum Isometries, and Matrix Helpers -/

section Helpers

private lemma sqrt_two_ne_zero : Real.sqrt 2 ≠ 0 := by positivity

private lemma sq_sqrt_two : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)

private lemma mul_self_sqrt_two : Real.sqrt 2 * Real.sqrt 2 = 2 :=
  Real.mul_self_sqrt (by norm_num)

private lemma sum_fin_two_mul {M : Type*} [AddCommMonoid M] (n : ℕ) (f : Fin (2 * n) → M) :
    ∑ i : Fin (2 * n), f i =
      ∑ j : Fin n, (f ⟨2 * j.1, by omega⟩ + f ⟨2 * j.1 + 1, by omega⟩) := by
  let e : Fin n ⊕ Fin n ≃ Fin (2 * n) :=
    { toFun := Sum.elim (fun j ↦ ⟨2 * j.1, by omega⟩) (fun j ↦ ⟨2 * j.1 + 1, by omega⟩)
      invFun := fun i ↦ if i.1 % 2 = 0 then Sum.inl ⟨i.1 / 2, by omega⟩
        else Sum.inr ⟨i.1 / 2, by omega⟩
      left_inv := fun s ↦ by
        cases s with
        | inl j =>
          have h1 : (2 * j.1) % 2 = 0 := by omega
          have h2 : (2 * j.1) / 2 = j.1 := by omega
          simp [h1, h2]
        | inr j =>
          have h2 : (2 * j.1 + 1) / 2 = j.1 := by omega
          simp [h2]
      right_inv := fun i ↦ by
        by_cases h : i.1 % 2 = 0
        · simp only [h, ↓reduceIte, Sum.elim_inl]
          exact Fin.ext (by dsimp; omega)
        · simp only [h, ↓reduceIte, Sum.elim_inr]
          exact Fin.ext (by dsimp; omega) }
  rw [← Fintype.sum_equiv e (fun s ↦ f (e s)) f (fun _ ↦ rfl), Fintype.sum_sum_type,
    ← Finset.sum_add_distrib]
  rfl

/-- Coordinate reindexing as a linear isometry equivalence `EuclideanSpace ℝ α ≃ₗᵢ ℝ^β`. -/
noncomputable def reindexEquiv {α β : Type*} [Fintype α] [Fintype β] (e : α ≃ β) :
    EuclideanSpace ℝ α ≃ₗᵢ[ℝ] EuclideanSpace ℝ β where
  toFun x := WithLp.toLp 2 fun b ↦ x (e.symm b)
  invFun y := WithLp.toLp 2 fun a ↦ y (e a)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv x := by ext a; simp
  right_inv y := by ext b; simp
  norm_map' x := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    congr 1
    exact Fintype.sum_equiv e.symm _ _ fun b ↦ rfl

/-- Coordinate formula for `DiscreteHaar.reindexEquiv`. -/
@[simp, grind =]
theorem reindexEquiv_apply {α β : Type*} [Fintype α] [Fintype β] (e : α ≃ β)
    (x : EuclideanSpace ℝ α) (b : β) : reindexEquiv e x b = x (e.symm b) := rfl

/-- Coordinate formula for `(DiscreteHaar.reindexEquiv e).symm`. -/
@[simp, grind =]
theorem reindexEquiv_symm_apply {α β : Type*} [Fintype α] [Fintype β] (e : α ≃ β)
    (y : EuclideanSpace ℝ β) (a : α) : (reindexEquiv e).symm y a = y (e a) := rfl

/-- Block-diagonal direct sum of two linear isometry equivalences on Euclidean spaces. -/
noncomputable def sumCongrEquiv {α β γ δ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    [Fintype δ] (f : EuclideanSpace ℝ α ≃ₗᵢ[ℝ] EuclideanSpace ℝ β)
    (g : EuclideanSpace ℝ γ ≃ₗᵢ[ℝ] EuclideanSpace ℝ δ) :
    EuclideanSpace ℝ (α ⊕ γ) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (β ⊕ δ) where
  toFun x := WithLp.toLp 2 <| Sum.elim
    (fun b ↦ f (WithLp.toLp 2 fun a ↦ x (Sum.inl a)) b)
    (fun d ↦ g (WithLp.toLp 2 fun c ↦ x (Sum.inr c)) d)
  invFun y := WithLp.toLp 2 <| Sum.elim
    (fun a ↦ f.symm (WithLp.toLp 2 fun b ↦ y (Sum.inl b)) a)
    (fun c ↦ g.symm (WithLp.toLp 2 fun d ↦ y (Sum.inr d)) c)
  map_add' x₁ x₂ := by
    ext s
    cases s with
    | inl b =>
      have hadd : (WithLp.toLp 2 fun a ↦ x₁ (Sum.inl a) + x₂ (Sum.inl a)) =
          (WithLp.toLp 2 fun a ↦ x₁ (Sum.inl a)) + (WithLp.toLp 2 fun a ↦ x₂ (Sum.inl a)) := rfl
      change f (WithLp.toLp 2 fun a ↦ x₁ (Sum.inl a) + x₂ (Sum.inl a)) b =
        f (WithLp.toLp 2 fun a ↦ x₁ (Sum.inl a)) b + f (WithLp.toLp 2 fun a ↦ x₂ (Sum.inl a)) b
      rw [hadd, map_add]; rfl
    | inr d =>
      have hadd : (WithLp.toLp 2 fun c ↦ x₁ (Sum.inr c) + x₂ (Sum.inr c)) =
          (WithLp.toLp 2 fun c ↦ x₁ (Sum.inr c)) + (WithLp.toLp 2 fun c ↦ x₂ (Sum.inr c)) := rfl
      change g (WithLp.toLp 2 fun c ↦ x₁ (Sum.inr c) + x₂ (Sum.inr c)) d =
        g (WithLp.toLp 2 fun c ↦ x₁ (Sum.inr c)) d + g (WithLp.toLp 2 fun c ↦ x₂ (Sum.inr c)) d
      rw [hadd, map_add]; rfl
  map_smul' r x := by
    ext s
    cases s with
    | inl b =>
      have hsm : (WithLp.toLp 2 fun a ↦ r * x (Sum.inl a)) =
          r • (WithLp.toLp 2 fun a ↦ x (Sum.inl a)) := rfl
      change f (WithLp.toLp 2 fun a ↦ r * x (Sum.inl a)) b =
        r * f (WithLp.toLp 2 fun a ↦ x (Sum.inl a)) b
      rw [hsm, map_smul]; rfl
    | inr d =>
      have hsm : (WithLp.toLp 2 fun c ↦ r * x (Sum.inr c)) =
          r • (WithLp.toLp 2 fun c ↦ x (Sum.inr c)) := rfl
      change g (WithLp.toLp 2 fun c ↦ r * x (Sum.inr c)) d =
        r * g (WithLp.toLp 2 fun c ↦ x (Sum.inr c)) d
      rw [hsm, map_smul]; rfl
  left_inv x := by
    ext s
    cases s with
    | inl a =>
      have heq : (WithLp.toLp 2 fun b ↦ f (WithLp.toLp 2 fun a' ↦ x (Sum.inl a')) b) =
          f (WithLp.toLp 2 fun a' ↦ x (Sum.inl a')) := by ext b; rfl
      change f.symm (WithLp.toLp 2 fun b ↦ f (WithLp.toLp 2 fun a' ↦ x (Sum.inl a')) b) a = _
      rw [heq, LinearIsometryEquiv.symm_apply_apply]
    | inr c =>
      have heq : (WithLp.toLp 2 fun d ↦ g (WithLp.toLp 2 fun c' ↦ x (Sum.inr c')) d) =
          g (WithLp.toLp 2 fun c' ↦ x (Sum.inr c')) := by ext d; rfl
      change g.symm (WithLp.toLp 2 fun d ↦ g (WithLp.toLp 2 fun c' ↦ x (Sum.inr c')) d) c = _
      rw [heq, LinearIsometryEquiv.symm_apply_apply]
  right_inv y := by
    ext s
    cases s with
    | inl b =>
      have heq : (WithLp.toLp 2 fun a ↦ f.symm (WithLp.toLp 2 fun b' ↦ y (Sum.inl b')) a) =
          f.symm (WithLp.toLp 2 fun b' ↦ y (Sum.inl b')) := by ext a; rfl
      change f (WithLp.toLp 2 fun a ↦ f.symm (WithLp.toLp 2 fun b' ↦ y (Sum.inl b')) a) b = _
      rw [heq, LinearIsometryEquiv.apply_symm_apply]
    | inr d =>
      have heq : (WithLp.toLp 2 fun c ↦ g.symm (WithLp.toLp 2 fun d' ↦ y (Sum.inr d')) c) =
          g.symm (WithLp.toLp 2 fun d' ↦ y (Sum.inr d')) := by ext c; rfl
      change g (WithLp.toLp 2 fun c ↦ g.symm (WithLp.toLp 2 fun d' ↦ y (Sum.inr d')) c) d = _
      rw [heq, LinearIsometryEquiv.apply_symm_apply]
  norm_map' x := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    congr 1
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
    have hL : ∑ b : β, ‖f (WithLp.toLp 2 fun a ↦ x (Sum.inl a)) b‖ ^ 2 =
        ∑ a : α, ‖x (Sum.inl a)‖ ^ 2 := by
      have h := congrArg (fun r : ℝ ↦ r ^ 2) (f.norm_map (WithLp.toLp 2 fun a ↦ x (Sum.inl a)))
      simpa only [EuclideanSpace.norm_sq_eq] using h
    have hR : ∑ d : δ, ‖g (WithLp.toLp 2 fun c ↦ x (Sum.inr c)) d‖ ^ 2 =
        ∑ c : γ, ‖x (Sum.inr c)‖ ^ 2 := by
      have h := congrArg (fun r : ℝ ↦ r ^ 2) (g.norm_map (WithLp.toLp 2 fun c ↦ x (Sum.inr c)))
      simpa only [EuclideanSpace.norm_sq_eq] using h
    exact congrArg₂ (· + ·) hL hR

/-- Left-summand coordinate formula for `DiscreteHaar.sumCongrEquiv`. -/
@[simp, grind =]
theorem sumCongrEquiv_apply_inl {α β γ δ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    [Fintype δ] (f : EuclideanSpace ℝ α ≃ₗᵢ[ℝ] EuclideanSpace ℝ β)
    (g : EuclideanSpace ℝ γ ≃ₗᵢ[ℝ] EuclideanSpace ℝ δ)
    (x : EuclideanSpace ℝ (α ⊕ γ)) (b : β) :
    sumCongrEquiv f g x (Sum.inl b) = f (WithLp.toLp 2 fun a ↦ x (Sum.inl a)) b := rfl

/-- Right-summand coordinate formula for `DiscreteHaar.sumCongrEquiv`. -/
@[simp, grind =]
theorem sumCongrEquiv_apply_inr {α β γ δ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    [Fintype δ] (f : EuclideanSpace ℝ α ≃ₗᵢ[ℝ] EuclideanSpace ℝ β)
    (g : EuclideanSpace ℝ γ ≃ₗᵢ[ℝ] EuclideanSpace ℝ δ)
    (x : EuclideanSpace ℝ (α ⊕ γ)) (d : δ) :
    sumCongrEquiv f g x (Sum.inr d) = g (WithLp.toLp 2 fun c ↦ x (Sum.inr c)) d := rfl

/-- Standard-basis matrix representation of a linear isometry equivalence on `EuclideanSpace`. -/
noncomputable def toOrthogonalMatrix {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α]
    (f : EuclideanSpace ℝ α ≃ₗᵢ[ℝ] EuclideanSpace ℝ β) : Matrix β α ℝ :=
  Matrix.of fun b a ↦ f (EuclideanSpace.single a 1) b

private lemma toOrthogonalMatrix_mulVec {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α]
    (f : EuclideanSpace ℝ α ≃ₗᵢ[ℝ] EuclideanSpace ℝ β) (x : EuclideanSpace ℝ α) :
    toOrthogonalMatrix f *ᵥ x.ofLp = (f x).ofLp := by
  have hx : x = ∑ a : α, x a • EuclideanSpace.single a (1 : ℝ) := by
    ext a
    simp [Pi.single_apply]
  ext b
  conv_rhs => rw [hx, map_sum]
  simp only [toOrthogonalMatrix, Matrix.mulVec, dotProduct, Matrix.of_apply, map_smul,
    WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, mul_comm]

private lemma toOrthogonalMatrix_transpose_mulVec {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] (f : EuclideanSpace ℝ α ≃ₗᵢ[ℝ] EuclideanSpace ℝ β) (y : EuclideanSpace ℝ β) :
    (toOrthogonalMatrix f)ᵀ *ᵥ y.ofLp = (f.symm y).ofLp := by
  ext a
  have h1 : inner ℝ (f (EuclideanSpace.single a 1)) y =
      inner ℝ (EuclideanSpace.single a (1 : ℝ)) (f.symm y) := by
    simpa [LinearIsometryEquiv.apply_symm_apply] using
      f.inner_map_map (EuclideanSpace.single a 1) (f.symm y)
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial] at h1
  have hrhs : ∑ i : α, (f.symm y) i * (EuclideanSpace.single a (1 : ℝ)) i = (f.symm y) a := by
    simp
  rw [hrhs] at h1
  simp only [toOrthogonalMatrix, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.of_apply]
  simpa [mul_comm] using h1

private lemma toOrthogonalMatrix_mul_transpose {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β]
    (f : EuclideanSpace ℝ α ≃ₗᵢ[ℝ] EuclideanSpace ℝ β) :
    toOrthogonalMatrix f * (toOrthogonalMatrix f)ᵀ = 1 := by
  ext b₁ b₂
  have hv := congrFun (by
    rw [← Matrix.mulVec_mulVec, toOrthogonalMatrix_transpose_mulVec f (EuclideanSpace.single b₂ 1),
      toOrthogonalMatrix_mulVec f, LinearIsometryEquiv.apply_symm_apply] :
    (toOrthogonalMatrix f * (toOrthogonalMatrix f)ᵀ) *ᵥ
      (EuclideanSpace.single b₂ (1 : ℝ)).ofLp = (EuclideanSpace.single b₂ (1 : ℝ)).ofLp) b₁
  have hsingle : (EuclideanSpace.single b₂ (1 : ℝ)).ofLp = Pi.single b₂ 1 := by
    ext b; simp [PiLp.single_apply, Pi.single_apply]
  rw [hsingle, Matrix.mulVec_single_one] at hv
  simpa [Matrix.one_apply, Pi.single_apply, eq_comm] using hv

private lemma toOrthogonalMatrix_transpose_mul {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] (f : EuclideanSpace ℝ α ≃ₗᵢ[ℝ] EuclideanSpace ℝ β) :
    (toOrthogonalMatrix f)ᵀ * toOrthogonalMatrix f = 1 := by
  ext a₁ a₂
  have hv := congrFun (by
    rw [← Matrix.mulVec_mulVec, toOrthogonalMatrix_mulVec f (EuclideanSpace.single a₂ 1),
      toOrthogonalMatrix_transpose_mulVec f, LinearIsometryEquiv.symm_apply_apply] :
    ((toOrthogonalMatrix f)ᵀ * toOrthogonalMatrix f) *ᵥ
      (EuclideanSpace.single a₂ (1 : ℝ)).ofLp = (EuclideanSpace.single a₂ (1 : ℝ)).ofLp) a₁
  have hsingle : (EuclideanSpace.single a₂ (1 : ℝ)).ofLp = Pi.single a₂ 1 := by
    ext a; simp [PiLp.single_apply, Pi.single_apply]
  rw [hsingle, Matrix.mulVec_single_one] at hv
  simpa [Matrix.one_apply, Pi.single_apply, eq_comm] using hv

end Helpers

/-! ### 1. 1D Haar Index Set and Single-Step Filter Bank -/

section Haar1D

/-- The 1D `L`-level Haar index set: `none` indexes the coarsest scaling coefficient `c_{-1} = y_0`,
and `some ⟨l, k⟩` indexes the `k`-th detail coefficient at resolution level `l ∈ Fin L`. -/
abbrev HaarIndex1D (L : ℕ) : Type := Option (Σ l : Fin L, Fin (2 ^ l.1))

/-- Cardinality of the 1D `L`-level Haar index set: `|HaarIndex1D L| = 2 ^ L`. -/
theorem card_haarIndex1D (L : ℕ) : Fintype.card (HaarIndex1D L) = 2 ^ L := by
  rw [Fintype.card_option, Fintype.card_sigma]
  simp only [Fintype.card_fin]
  induction L with
  | zero => simp
  | succ L ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    omega

/-- The single-step 1D orthogonal Haar filter bank `ℝ^{2n} ≃ₗᵢ ℝ^n ⊕ ℝ^n`, sending `x` to the
scaling coefficients `(x_{2j} + x_{2j+1}) / √2` on `Sum.inl j` and detail coefficients
`(x_{2j} - x_{2j+1}) / √2` on `Sum.inr j`. -/
noncomputable def haarStepEquiv (n : ℕ) :
    EuclideanSpace ℝ (Fin (2 * n)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n ⊕ Fin n) where
  toFun x := WithLp.toLp 2 <| Sum.elim
    (fun j ↦ (x ⟨2 * j.1, by omega⟩ + x ⟨2 * j.1 + 1, by omega⟩) / Real.sqrt 2)
    (fun j ↦ (x ⟨2 * j.1, by omega⟩ - x ⟨2 * j.1 + 1, by omega⟩) / Real.sqrt 2)
  invFun y := WithLp.toLp 2 fun i ↦
    let q : Fin n := ⟨i.1 / 2, by omega⟩
    if i.1 % 2 = 0 then (y (Sum.inl q) + y (Sum.inr q)) / Real.sqrt 2
    else (y (Sum.inl q) - y (Sum.inr q)) / Real.sqrt 2
  map_add' x₁ x₂ := by
    ext s; cases s with
    | inl j => simp only [Sum.elim_inl, PiLp.add_apply]; ring
    | inr j => simp only [Sum.elim_inr, PiLp.add_apply]; ring
  map_smul' r x := by
    ext s; cases s with
    | inl j =>
      simp only [Sum.elim_inl, PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]
      ring
    | inr j =>
      simp only [Sum.elim_inr, PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]
      ring
  left_inv x := by
    ext i
    have hs := sqrt_two_ne_zero
    by_cases hmod : i.1 % 2 = 0
    · have h0 : (⟨2 * (i.1 / 2), by omega⟩ : Fin (2 * n)) = i := Fin.ext (by dsimp; omega)
      simp only [hmod, ↓reduceIte, Sum.elim_inl, Sum.elim_inr, h0]
      field_simp [hs]
      rw [sq_sqrt_two]
      ring
    · have h1 : (⟨2 * (i.1 / 2) + 1, by omega⟩ : Fin (2 * n)) = i := Fin.ext (by dsimp; omega)
      simp only [hmod, ↓reduceIte, Sum.elim_inl, Sum.elim_inr, h1]
      field_simp [hs]
      rw [sq_sqrt_two]
      ring
  right_inv y := by
    ext s
    have hs := sqrt_two_ne_zero
    cases s with
    | inl j =>
      have h0 : (2 * j.1) % 2 = 0 := by omega
      have h1 : (2 * j.1 + 1) % 2 ≠ 0 := by omega
      have hd0 : (⟨(2 * j.1) / 2, by omega⟩ : Fin n) = j := Fin.ext (by dsimp; omega)
      have hd1 : (⟨(2 * j.1 + 1) / 2, by omega⟩ : Fin n) = j := Fin.ext (by dsimp; omega)
      simp only [Sum.elim_inl, h0, h1, ↓reduceIte, hd0, hd1]
      field_simp [hs]
      rw [sq_sqrt_two]
      ring
    | inr j =>
      have h0 : (2 * j.1) % 2 = 0 := by omega
      have h1 : (2 * j.1 + 1) % 2 ≠ 0 := by omega
      have hd0 : (⟨(2 * j.1) / 2, by omega⟩ : Fin n) = j := Fin.ext (by dsimp; omega)
      have hd1 : (⟨(2 * j.1 + 1) / 2, by omega⟩ : Fin n) = j := Fin.ext (by dsimp; omega)
      simp only [Sum.elim_inr, h0, h1, ↓reduceIte, hd0, hd1]
      field_simp [hs]
      rw [sq_sqrt_two]
      ring
  norm_map' x := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    congr 1
    rw [Fintype.sum_sum_type, ← Finset.sum_add_distrib, sum_fin_two_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    change ‖(x ⟨2 * j.1, by omega⟩ + x ⟨2 * j.1 + 1, by omega⟩) / Real.sqrt 2‖ ^ 2 +
        ‖(x ⟨2 * j.1, by omega⟩ - x ⟨2 * j.1 + 1, by omega⟩) / Real.sqrt 2‖ ^ 2 =
      ‖x ⟨2 * j.1, by omega⟩‖ ^ 2 + ‖x ⟨2 * j.1 + 1, by omega⟩‖ ^ 2
    simp only [Real.norm_eq_abs, sq_abs, div_pow, sq_sqrt_two]
    ring

/-- Scaling-subband coordinate of `DiscreteHaar.haarStepEquiv`. -/
@[simp, grind =]
theorem haarStepEquiv_apply_inl (n : ℕ) (x : EuclideanSpace ℝ (Fin (2 * n))) (j : Fin n) :
    haarStepEquiv n x (Sum.inl j) =
      (x ⟨2 * j.1, by omega⟩ + x ⟨2 * j.1 + 1, by omega⟩) / Real.sqrt 2 := rfl

/-- Detail-subband coordinate of `DiscreteHaar.haarStepEquiv`. -/
@[simp, grind =]
theorem haarStepEquiv_apply_inr (n : ℕ) (x : EuclideanSpace ℝ (Fin (2 * n))) (j : Fin n) :
    haarStepEquiv n x (Sum.inr j) =
      (x ⟨2 * j.1, by omega⟩ - x ⟨2 * j.1 + 1, by omega⟩) / Real.sqrt 2 := rfl

/-- Even-index coordinate of `(DiscreteHaar.haarStepEquiv n).symm`. -/
@[simp, grind =]
theorem haarStepEquiv_symm_apply_even (n : ℕ) (y : EuclideanSpace ℝ (Fin n ⊕ Fin n)) (j : Fin n) :
    (haarStepEquiv n).symm y ⟨2 * j.1, by omega⟩ =
      (y (Sum.inl j) + y (Sum.inr j)) / Real.sqrt 2 := by
  have h0 : (2 * j.1) % 2 = 0 := by omega
  have hd : (⟨(2 * j.1) / 2, by omega⟩ : Fin n) = j := Fin.ext (by simp)
  change (if (2 * j.1) % 2 = 0 then
      (y (Sum.inl ⟨(2 * j.1) / 2, by omega⟩) + y (Sum.inr ⟨(2 * j.1) / 2, by omega⟩)) / Real.sqrt 2
    else _) = _
  simp only [h0, ↓reduceIte, hd]

/-- Odd-index coordinate of `(DiscreteHaar.haarStepEquiv n).symm`. -/
@[simp, grind =]
theorem haarStepEquiv_symm_apply_odd (n : ℕ) (y : EuclideanSpace ℝ (Fin n ⊕ Fin n)) (j : Fin n) :
    (haarStepEquiv n).symm y ⟨2 * j.1 + 1, by omega⟩ =
      (y (Sum.inl j) - y (Sum.inr j)) / Real.sqrt 2 := by
  have h1 : (2 * j.1 + 1) % 2 ≠ 0 := by omega
  have hd : (⟨(2 * j.1 + 1) / 2, by omega⟩ : Fin n) = j := Fin.ext (by dsimp; omega)
  change (if (2 * j.1 + 1) % 2 = 0 then _
    else (y (Sum.inl ⟨(2 * j.1 + 1) / 2, by omega⟩) -
      y (Sum.inr ⟨(2 * j.1 + 1) / 2, by omega⟩)) / Real.sqrt 2) = _
  simp only [h1, ↓reduceIte, hd]

/-- Orthogonal matrix representation of the single-step 1D Haar filter bank. -/
noncomputable def haarStepMatrix (n : ℕ) : Matrix (Fin n ⊕ Fin n) (Fin (2 * n)) ℝ :=
  toOrthogonalMatrix (haarStepEquiv n)

/-- Definitional expansion of `DiscreteHaar.haarStepMatrix`. -/
theorem haarStepMatrix_def (n : ℕ) :
    haarStepMatrix n = Matrix.of fun s j ↦ haarStepEquiv n (EuclideanSpace.single j 1) s := rfl

/-- Action of `DiscreteHaar.haarStepMatrix` on coordinate vectors coincides with
`DiscreteHaar.haarStepEquiv`. -/
theorem haarStepMatrix_mulVec (n : ℕ) (x : EuclideanSpace ℝ (Fin (2 * n))) :
    haarStepMatrix n *ᵥ x.ofLp = (haarStepEquiv n x).ofLp :=
  toOrthogonalMatrix_mulVec (haarStepEquiv n) x

/-- Row orthonormality of `DiscreteHaar.haarStepMatrix`: `M * Mᵀ = 1`. -/
@[simp, grind =]
theorem haarStepMatrix_mul_transpose (n : ℕ) :
    haarStepMatrix n * (haarStepMatrix n)ᵀ = 1 :=
  toOrthogonalMatrix_mul_transpose (haarStepEquiv n)

/-- Column orthonormality of `DiscreteHaar.haarStepMatrix`: `Mᵀ * M = 1`. -/
@[simp, grind =]
theorem haarStepMatrix_transpose_mul (n : ℕ) :
    (haarStepMatrix n)ᵀ * haarStepMatrix n = 1 :=
  toOrthogonalMatrix_transpose_mul (haarStepEquiv n)

/-- The single-step 1D Haar transform preserves Lebesgue volume measure. -/
theorem measurePreserving_haarStepEquiv (n : ℕ) :
    MeasureTheory.MeasurePreserving (haarStepEquiv n)
      MeasureTheory.volume MeasureTheory.volume :=
  (haarStepEquiv n).measurePreserving

/-! ### 2. Iterated 1D Multiresolution Haar Wavelet Transform -/

/-- Index bijection `Fin 1 ≃ HaarIndex1D 0`. -/
def haarIndex1DZeroEquiv : Fin 1 ≃ HaarIndex1D 0 where
  toFun _ := none
  invFun _ := 0
  left_inv _ := Subsingleton.elim _ _
  right_inv s := by
    cases s with
    | none => rfl
    | some p => exact Fin.elim0 p.1

/-- Inductive index bijection `HaarIndex1D L ⊕ Fin (2 ^ L) ≃ HaarIndex1D (L + 1)`. -/
def haarIndex1DSuccEquiv (L : ℕ) : HaarIndex1D L ⊕ Fin (2 ^ L) ≃ HaarIndex1D (L + 1) where
  toFun
    | Sum.inl none => none
    | Sum.inl (some ⟨l, k⟩) => some ⟨l.castSucc, k⟩
    | Sum.inr k => some ⟨Fin.last L, k⟩
  invFun
    | none => Sum.inl none
    | some ⟨l, k⟩ =>
      if h : l.1 < L then Sum.inl (some ⟨⟨l.1, h⟩, k⟩)
      else Sum.inr (Fin.cast (by congr 1; omega) k)
  left_inv s := by
    cases s with
    | inl t =>
      cases t with
      | none => rfl
      | some p => simp [p.1.2]
    | inr k => simp
  right_inv s := by
    cases s with
    | none => rfl
    | some p =>
      rcases p with ⟨l, k⟩
      by_cases h : l.1 < L
      · simp [h]
      · have hl : l = Fin.last L := Fin.ext (by simp [Fin.val_last]; omega)
        subst hl
        simp

/-- The iterated `L`-level 1D discrete orthogonal Haar wavelet transform as a linear isometry
equivalence `ℝ^{2^L} ≃ₗᵢ ℝ^{HaarIndex1D L}`. -/
noncomputable def haarTransform1D :
    (L : ℕ) → EuclideanSpace ℝ (Fin (2 ^ L)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (HaarIndex1D L)
  | 0 => reindexEquiv haarIndex1DZeroEquiv
  | L + 1 =>
      (reindexEquiv (finCongr (pow_succ' 2 L))).trans <|
        (haarStepEquiv (2 ^ L)).trans <|
          (sumCongrEquiv (haarTransform1D L) (LinearIsometryEquiv.refl ℝ _)).trans <|
            reindexEquiv (haarIndex1DSuccEquiv L)

/-- Base case `L = 0`: `haarTransform1D 0 x none = x 0`. -/
theorem haarTransform1D_zero_apply_none (x : EuclideanSpace ℝ (Fin (2 ^ 0))) :
    haarTransform1D 0 x none = x 0 := rfl

/-- Scaling-subband vector extracted by the first single-step Haar filter at level `L + 1`. -/
noncomputable def haarCoarseStep (L : ℕ) (x : EuclideanSpace ℝ (Fin (2 ^ (L + 1)))) :
    EuclideanSpace ℝ (Fin (2 ^ L)) :=
  WithLp.toLp 2 fun j ↦
    (x ⟨2 * j.1, by rw [pow_succ']; omega⟩ +
      x ⟨2 * j.1 + 1, by rw [pow_succ']; omega⟩) / Real.sqrt 2

/-- Coordinate formula for `DiscreteHaar.haarCoarseStep`. -/
@[simp, grind =]
theorem haarCoarseStep_apply (L : ℕ) (x : EuclideanSpace ℝ (Fin (2 ^ (L + 1))))
    (j : Fin (2 ^ L)) :
    haarCoarseStep L x j =
      (x ⟨2 * j.1, by rw [pow_succ']; omega⟩ +
        x ⟨2 * j.1 + 1, by rw [pow_succ']; omega⟩) / Real.sqrt 2 := rfl

/-- Finest-level detail coefficient at `L + 1`:
`haarTransform1D (L + 1) x (some ⟨Fin.last L, k⟩) = (x_{2k} - x_{2k+1}) / √2`. -/
@[simp, grind =]
theorem haarTransform1D_succ_apply_last (L : ℕ) (x : EuclideanSpace ℝ (Fin (2 ^ (L + 1))))
    (k : Fin (2 ^ L)) :
    haarTransform1D (L + 1) x (some ⟨Fin.last L, k⟩) =
      (x ⟨2 * k.1, by rw [pow_succ']; omega⟩ -
        x ⟨2 * k.1 + 1, by rw [pow_succ']; omega⟩) / Real.sqrt 2 := by
  have hsymm : (haarIndex1DSuccEquiv L).symm (some ⟨Fin.last L, k⟩) = Sum.inr k := by
    simp [haarIndex1DSuccEquiv]
  simp only [haarTransform1D, LinearIsometryEquiv.trans_apply, reindexEquiv_apply, hsymm,
    sumCongrEquiv_apply_inr, LinearIsometryEquiv.coe_refl, id_eq, haarStepEquiv_apply_inr]
  rfl

/-- Recursive scaling-coefficient identity for `haarTransform1D (L + 1)` at `none`. -/
theorem haarTransform1D_succ_apply_none (L : ℕ) (x : EuclideanSpace ℝ (Fin (2 ^ (L + 1)))) :
    haarTransform1D (L + 1) x none = haarTransform1D L (haarCoarseStep L x) none := by
  have hsymm : (haarIndex1DSuccEquiv L).symm none = Sum.inl none := rfl
  simp only [haarTransform1D, LinearIsometryEquiv.trans_apply, reindexEquiv_apply, hsymm,
    sumCongrEquiv_apply_inl]
  refine congrArg (fun v ↦ haarTransform1D L v none) ?_
  ext j
  simp [haarStepEquiv_apply_inl, reindexEquiv_apply, haarCoarseStep_apply]

/-- Recursive coarser-detail identity for `haarTransform1D (L + 1)` at `l.castSucc`. -/
theorem haarTransform1D_succ_apply_castSucc (L : ℕ) (x : EuclideanSpace ℝ (Fin (2 ^ (L + 1))))
    (l : Fin L) (k : Fin (2 ^ l.1)) :
    haarTransform1D (L + 1) x (some ⟨l.castSucc, k⟩) =
      haarTransform1D L (haarCoarseStep L x) (some ⟨l, k⟩) := by
  have hsymm : (haarIndex1DSuccEquiv L).symm (some ⟨l.castSucc, k⟩) = Sum.inl (some ⟨l, k⟩) := by
    simp [haarIndex1DSuccEquiv, l.2]
  simp only [haarTransform1D, LinearIsometryEquiv.trans_apply, reindexEquiv_apply, hsymm,
    sumCongrEquiv_apply_inl]
  refine congrArg (fun v ↦ haarTransform1D L v (some ⟨l, k⟩)) ?_
  ext j
  simp [haarStepEquiv_apply_inl, reindexEquiv_apply, haarCoarseStep_apply]

/-- Closed-form global scaling coefficient of the `L`-level 1D Haar transform:
`haarTransform1D L x none = (∑ i, x i) / √(2 ^ L)`. -/
theorem haarTransform1D_apply_none_eq_sum (L : ℕ) (x : EuclideanSpace ℝ (Fin (2 ^ L))) :
    haarTransform1D L x none = (∑ i : Fin (2 ^ L), x i) / Real.sqrt ((2 ^ L : ℕ) : ℝ) := by
  induction L with
  | zero =>
    rw [haarTransform1D_zero_apply_none]
    simp
  | succ L ih =>
    rw [haarTransform1D_succ_apply_none, ih]
    have hsum : ∑ j : Fin (2 ^ L), haarCoarseStep L x j =
        (∑ i : Fin (2 ^ (L + 1)), x i) / Real.sqrt 2 := by
      simp only [haarCoarseStep_apply, ← Finset.sum_div]
      congr 1
      have hcast := Fintype.sum_equiv (finCongr (pow_succ' 2 L))
        (fun i : Fin (2 ^ (L + 1)) ↦ x i)
        (fun i : Fin (2 * 2 ^ L) ↦ x (Fin.cast (pow_succ' 2 L).symm i))
        (fun i ↦ by simp)
      rw [hcast, sum_fin_two_mul]
      rfl
    rw [hsum, div_div, ← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), mul_comm 2]
    congr 2
    push_cast
    ring

/-- Explicit scaling coefficient for `L = 1` (`d = 2`): `(x 0 + x 1) / √2`. -/
theorem haarTransform1D_one_apply_none (x : EuclideanSpace ℝ (Fin (2 ^ 1))) :
    haarTransform1D 1 x none = (x 0 + x 1) / Real.sqrt 2 := by
  rw [haarTransform1D_apply_none_eq_sum]
  simp [Fin.sum_univ_two]

/-- Explicit detail coefficient for `L = 1` (`d = 2`): `(x 0 - x 1) / √2`. -/
theorem haarTransform1D_one_apply_detail (x : EuclideanSpace ℝ (Fin (2 ^ 1))) :
    haarTransform1D 1 x (some ⟨0, 0⟩) = (x 0 - x 1) / Real.sqrt 2 := by
  simpa using haarTransform1D_succ_apply_last 0 x 0

/-- Parseval identity for the `L`-level 1D discrete Haar transform:
`∑ idx, (haarTransform1D L x idx) ^ 2 = ∑ i, (x i) ^ 2`. -/
theorem haarTransform1D_norm_sq (L : ℕ) (x : EuclideanSpace ℝ (Fin (2 ^ L))) :
    ∑ idx : HaarIndex1D L, (haarTransform1D L x idx) ^ 2 = ∑ i : Fin (2 ^ L), (x i) ^ 2 := by
  have h := congrArg (fun r : ℝ ↦ r ^ 2) ((haarTransform1D L).norm_map x)
  simpa only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs] using h

/-- Inner-product preservation for `DiscreteHaar.haarTransform1D`. -/
theorem haarTransform1D_inner (L : ℕ) (x y : EuclideanSpace ℝ (Fin (2 ^ L))) :
    inner ℝ (haarTransform1D L x) (haarTransform1D L y) = inner ℝ x y :=
  (haarTransform1D L).inner_map_map x y

/-- Orthogonal matrix representation of the `L`-level 1D discrete Haar transform. -/
noncomputable def haarMatrix1D (L : ℕ) : Matrix (HaarIndex1D L) (Fin (2 ^ L)) ℝ :=
  toOrthogonalMatrix (haarTransform1D L)

/-- Definitional expansion of `DiscreteHaar.haarMatrix1D`. -/
theorem haarMatrix1D_def (L : ℕ) :
    haarMatrix1D L = Matrix.of fun idx j ↦ haarTransform1D L (EuclideanSpace.single j 1) idx := rfl

/-- Action of `DiscreteHaar.haarMatrix1D` agrees with `DiscreteHaar.haarTransform1D`. -/
theorem haarMatrix1D_mulVec (L : ℕ) (x : EuclideanSpace ℝ (Fin (2 ^ L))) :
    haarMatrix1D L *ᵥ x.ofLp = (haarTransform1D L x).ofLp :=
  toOrthogonalMatrix_mulVec (haarTransform1D L) x

/-- Row orthonormality of `DiscreteHaar.haarMatrix1D`: `W * Wᵀ = 1`. -/
@[simp, grind =]
theorem haarMatrix1D_mul_transpose (L : ℕ) : haarMatrix1D L * (haarMatrix1D L)ᵀ = 1 :=
  toOrthogonalMatrix_mul_transpose (haarTransform1D L)

/-- Column orthonormality of `DiscreteHaar.haarMatrix1D`: `Wᵀ * W = 1`. -/
@[simp, grind =]
theorem haarMatrix1D_transpose_mul (L : ℕ) : (haarMatrix1D L)ᵀ * haarMatrix1D L = 1 :=
  toOrthogonalMatrix_transpose_mul (haarTransform1D L)

/-- The `L`-level 1D discrete Haar transform preserves Lebesgue volume measure. -/
theorem measurePreserving_haarTransform1D (L : ℕ) :
    MeasureTheory.MeasurePreserving (haarTransform1D L)
      MeasureTheory.volume MeasureTheory.volume :=
  (haarTransform1D L).measurePreserving

end Haar1D

/-! ### 3. Separable 2D Discrete Haar Wavelet Transform -/

section Haar2D

/-- The three detail subbands of a 2D separable wavelet decomposition: low-high (`lh`),
high-low (`hl`), and high-high (`hh`). -/
inductive DetailSubband2D : Type
  | lh
  | hl
  | hh
  deriving DecidableEq

instance : Fintype DetailSubband2D where
  elems := {.lh, .hl, .hh}
  complete := fun s ↦ by cases s <;> simp

/-- Cardinality of `DiscreteHaar.DetailSubband2D` is `3`. -/
@[simp, grind =]
theorem card_detailSubband2D : Fintype.card DetailSubband2D = 3 := rfl

/-- The 2D `L`-level Haar index set: `none` indexes the coarsest 2D scaling coefficient `y_0`, and
`some ⟨q, sb, i, j⟩` indexes the `(i, j)` detail coefficient in subband `sb` at scale `q`. -/
abbrev HaarIndex2D (L : ℕ) : Type :=
  Option (Σ q : Fin L, DetailSubband2D × Fin (2 ^ q.1) × Fin (2 ^ q.1))

/-- Cardinality of the 2D `L`-level Haar index set: `|HaarIndex2D L| = 2 ^ (2 * L)`. -/
theorem card_haarIndex2D (L : ℕ) : Fintype.card (HaarIndex2D L) = 2 ^ (2 * L) := by
  rw [Fintype.card_option, Fintype.card_sigma]
  simp only [Fintype.card_prod, card_detailSubband2D, Fintype.card_fin]
  induction L with
  | zero => simp
  | succ L ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    have hpow : 2 ^ (2 * (L + 1)) = 4 * 2 ^ (2 * L) := by ring
    have hsq : 2 ^ L * 2 ^ L = 2 ^ (2 * L) := by rw [← pow_add, two_mul]
    omega

/-- Horizontal single-step 2D Haar filter applying `haarStepEquiv n` along the first coordinate
for every fixed second coordinate `j : β`. -/
noncomputable def haarStepHoriz (n : ℕ) (β : Type*) [Fintype β] :
    EuclideanSpace ℝ (Fin (2 * n) × β) ≃ₗᵢ[ℝ] EuclideanSpace ℝ ((Fin n ⊕ Fin n) × β) where
  toFun x := WithLp.toLp 2 fun p ↦ haarStepEquiv n (WithLp.toLp 2 fun i ↦ x (i, p.2)) p.1
  invFun y := WithLp.toLp 2 fun p ↦ (haarStepEquiv n).symm (WithLp.toLp 2 fun s ↦ y (s, p.2)) p.1
  map_add' x₁ x₂ := by
    ext ⟨s, b⟩
    have hadd : (WithLp.toLp 2 fun i ↦ x₁ (i, b) + x₂ (i, b)) =
        (WithLp.toLp 2 fun i ↦ x₁ (i, b)) + (WithLp.toLp 2 fun i ↦ x₂ (i, b)) := rfl
    change haarStepEquiv n (WithLp.toLp 2 fun i ↦ x₁ (i, b) + x₂ (i, b)) s =
      haarStepEquiv n (WithLp.toLp 2 fun i ↦ x₁ (i, b)) s +
        haarStepEquiv n (WithLp.toLp 2 fun i ↦ x₂ (i, b)) s
    rw [hadd, map_add]; rfl
  map_smul' r x := by
    ext ⟨s, b⟩
    have hsm : (WithLp.toLp 2 fun i ↦ r * x (i, b)) =
        r • (WithLp.toLp 2 fun i ↦ x (i, b)) := rfl
    change haarStepEquiv n (WithLp.toLp 2 fun i ↦ r * x (i, b)) s =
      r * haarStepEquiv n (WithLp.toLp 2 fun i ↦ x (i, b)) s
    rw [hsm, map_smul]; rfl
  left_inv x := by
    ext ⟨i, b⟩
    have heq : (WithLp.toLp 2 fun s ↦ haarStepEquiv n (WithLp.toLp 2 fun i' ↦ x (i', b)) s) =
        haarStepEquiv n (WithLp.toLp 2 fun i' ↦ x (i', b)) := by ext s; rfl
    change (haarStepEquiv n).symm
      (WithLp.toLp 2 fun s ↦ haarStepEquiv n (WithLp.toLp 2 fun i' ↦ x (i', b)) s) i = x (i, b)
    rw [heq, LinearIsometryEquiv.symm_apply_apply]
  right_inv y := by
    ext ⟨s, b⟩
    have heq : (WithLp.toLp 2 fun i ↦ (haarStepEquiv n).symm
        (WithLp.toLp 2 fun s' ↦ y (s', b)) i) =
        (haarStepEquiv n).symm (WithLp.toLp 2 fun s' ↦ y (s', b)) := by ext i; rfl
    change haarStepEquiv n (WithLp.toLp 2 fun i ↦ (haarStepEquiv n).symm
      (WithLp.toLp 2 fun s' ↦ y (s', b)) i) s = y (s, b)
    rw [heq, LinearIsometryEquiv.apply_symm_apply]
  norm_map' x := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    congr 1
    rw [Fintype.sum_prod_type_right, Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    have h := congrArg (fun r : ℝ ↦ r ^ 2)
      ((haarStepEquiv n).norm_map (WithLp.toLp 2 fun i ↦ x (i, b)))
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq] at h
    exact h

/-- Coordinate formula for `DiscreteHaar.haarStepHoriz`. -/
@[simp, grind =]
theorem haarStepHoriz_apply (n : ℕ) {β : Type*} [Fintype β]
    (x : EuclideanSpace ℝ (Fin (2 * n) × β)) (s : Fin n ⊕ Fin n) (b : β) :
    haarStepHoriz n β x (s, b) = haarStepEquiv n (WithLp.toLp 2 fun i ↦ x (i, b)) s := rfl

/-- Vertical single-step 2D Haar filter applying `haarStepEquiv n` along the second coordinate
for every fixed first coordinate `i : α`. -/
noncomputable def haarStepVert (α : Type*) [Fintype α] (n : ℕ) :
    EuclideanSpace ℝ (α × Fin (2 * n)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (α × (Fin n ⊕ Fin n)) :=
  (reindexEquiv (Equiv.prodComm α (Fin (2 * n)))).trans <|
    (haarStepHoriz n α).trans <|
      reindexEquiv (Equiv.prodComm (Fin n ⊕ Fin n) α)

/-- Coordinate formula for `DiscreteHaar.haarStepVert`. -/
@[simp, grind =]
theorem haarStepVert_apply {α : Type*} [Fintype α] (n : ℕ)
    (x : EuclideanSpace ℝ (α × Fin (2 * n))) (a : α) (s : Fin n ⊕ Fin n) :
    haarStepVert α n x (a, s) = haarStepEquiv n (WithLp.toLp 2 fun j ↦ x (a, j)) s := rfl

/-- Single-step separable 2D orthogonal Haar transform (horizontal filter followed by vertical
filter). -/
noncomputable def haarStep2DEquiv (n : ℕ) :
    EuclideanSpace ℝ (Fin (2 * n) × Fin (2 * n)) ≃ₗᵢ[ℝ]
      EuclideanSpace ℝ ((Fin n ⊕ Fin n) × (Fin n ⊕ Fin n)) :=
  (haarStepHoriz n (Fin (2 * n))).trans (haarStepVert (Fin n ⊕ Fin n) n)

/-- Low-low (`ll`) subband formula for `DiscreteHaar.haarStep2DEquiv`. -/
@[simp, grind =]
theorem haarStep2DEquiv_apply_ll (n : ℕ) (x : EuclideanSpace ℝ (Fin (2 * n) × Fin (2 * n)))
    (i j : Fin n) :
    haarStep2DEquiv n x (Sum.inl i, Sum.inl j) =
      (x (⟨2 * i.1, by omega⟩, ⟨2 * j.1, by omega⟩) +
        x (⟨2 * i.1 + 1, by omega⟩, ⟨2 * j.1, by omega⟩) +
        x (⟨2 * i.1, by omega⟩, ⟨2 * j.1 + 1, by omega⟩) +
        x (⟨2 * i.1 + 1, by omega⟩, ⟨2 * j.1 + 1, by omega⟩)) / 2 := by
  have hs := sqrt_two_ne_zero
  simp only [haarStep2DEquiv, LinearIsometryEquiv.trans_apply, haarStepVert_apply,
    haarStepEquiv_apply_inl, haarStepHoriz_apply]
  field_simp [hs]; rw [sq_sqrt_two]; ring

/-- Low-high (`lh`) subband formula for `DiscreteHaar.haarStep2DEquiv`. -/
@[simp, grind =]
theorem haarStep2DEquiv_apply_lh (n : ℕ) (x : EuclideanSpace ℝ (Fin (2 * n) × Fin (2 * n)))
    (i j : Fin n) :
    haarStep2DEquiv n x (Sum.inl i, Sum.inr j) =
      (x (⟨2 * i.1, by omega⟩, ⟨2 * j.1, by omega⟩) +
        x (⟨2 * i.1 + 1, by omega⟩, ⟨2 * j.1, by omega⟩) -
        x (⟨2 * i.1, by omega⟩, ⟨2 * j.1 + 1, by omega⟩) -
        x (⟨2 * i.1 + 1, by omega⟩, ⟨2 * j.1 + 1, by omega⟩)) / 2 := by
  have hs := sqrt_two_ne_zero
  simp only [haarStep2DEquiv, LinearIsometryEquiv.trans_apply, haarStepVert_apply,
    haarStepEquiv_apply_inr, haarStepEquiv_apply_inl, haarStepHoriz_apply]
  field_simp [hs]; rw [sq_sqrt_two]; ring

/-- High-low (`hl`) subband formula for `DiscreteHaar.haarStep2DEquiv`. -/
@[simp, grind =]
theorem haarStep2DEquiv_apply_hl (n : ℕ) (x : EuclideanSpace ℝ (Fin (2 * n) × Fin (2 * n)))
    (i j : Fin n) :
    haarStep2DEquiv n x (Sum.inr i, Sum.inl j) =
      (x (⟨2 * i.1, by omega⟩, ⟨2 * j.1, by omega⟩) -
        x (⟨2 * i.1 + 1, by omega⟩, ⟨2 * j.1, by omega⟩) +
        x (⟨2 * i.1, by omega⟩, ⟨2 * j.1 + 1, by omega⟩) -
        x (⟨2 * i.1 + 1, by omega⟩, ⟨2 * j.1 + 1, by omega⟩)) / 2 := by
  have hs := sqrt_two_ne_zero
  simp only [haarStep2DEquiv, LinearIsometryEquiv.trans_apply, haarStepVert_apply,
    haarStepEquiv_apply_inl, haarStepEquiv_apply_inr, haarStepHoriz_apply]
  field_simp [hs]; rw [sq_sqrt_two]; ring

/-- High-high (`hh`) subband formula for `DiscreteHaar.haarStep2DEquiv`. -/
@[simp, grind =]
theorem haarStep2DEquiv_apply_hh (n : ℕ) (x : EuclideanSpace ℝ (Fin (2 * n) × Fin (2 * n)))
    (i j : Fin n) :
    haarStep2DEquiv n x (Sum.inr i, Sum.inr j) =
      (x (⟨2 * i.1, by omega⟩, ⟨2 * j.1, by omega⟩) -
        x (⟨2 * i.1 + 1, by omega⟩, ⟨2 * j.1, by omega⟩) -
        x (⟨2 * i.1, by omega⟩, ⟨2 * j.1 + 1, by omega⟩) +
        x (⟨2 * i.1 + 1, by omega⟩, ⟨2 * j.1 + 1, by omega⟩)) / 2 := by
  have hs := sqrt_two_ne_zero
  simp only [haarStep2DEquiv, LinearIsometryEquiv.trans_apply, haarStepVert_apply,
    haarStepEquiv_apply_inr, haarStepHoriz_apply]
  field_simp [hs]; rw [sq_sqrt_two]; ring

/-- Commutativity of horizontal and vertical 1D Haar filters on `ℝ^{2n × 2n}`. -/
theorem haarStep2DEquiv_comm (n : ℕ) :
    haarStep2DEquiv n =
      (haarStepVert (Fin (2 * n)) n).trans (haarStepHoriz n (Fin n ⊕ Fin n)) := by
  ext x ⟨s₁, s₂⟩
  have hs := sqrt_two_ne_zero
  cases s₁ with
  | inl i =>
    cases s₂ with
    | inl j =>
      simp only [haarStep2DEquiv_apply_ll, LinearIsometryEquiv.trans_apply, haarStepHoriz_apply,
        haarStepEquiv_apply_inl, haarStepVert_apply]
      field_simp [hs]; rw [sq_sqrt_two]; ring
    | inr j =>
      simp only [haarStep2DEquiv_apply_lh, LinearIsometryEquiv.trans_apply, haarStepHoriz_apply,
        haarStepEquiv_apply_inl, haarStepEquiv_apply_inr, haarStepVert_apply]
      field_simp [hs]; rw [sq_sqrt_two]; ring
  | inr i =>
    cases s₂ with
    | inl j =>
      simp only [haarStep2DEquiv_apply_hl, LinearIsometryEquiv.trans_apply, haarStepHoriz_apply,
        haarStepEquiv_apply_inr, haarStepEquiv_apply_inl, haarStepVert_apply]
      field_simp [hs]; rw [sq_sqrt_two]; ring
    | inr j =>
      simp only [haarStep2DEquiv_apply_hh, LinearIsometryEquiv.trans_apply, haarStepHoriz_apply,
        haarStepEquiv_apply_inr, haarStepVert_apply]
      field_simp [hs]; rw [sq_sqrt_two]; ring

/-- The single-step separable 2D Haar transform preserves Lebesgue volume measure. -/
theorem measurePreserving_haarStep2DEquiv (n : ℕ) :
    MeasureTheory.MeasurePreserving (haarStep2DEquiv n)
      MeasureTheory.volume MeasureTheory.volume :=
  (haarStep2DEquiv n).measurePreserving

/-- Index bijection splitting `(Fin n ⊕ Fin n)²` into the low-low block and the three detail
subbands. -/
def splitSubbands2DEquiv (n : ℕ) :
    (Fin n ⊕ Fin n) × (Fin n ⊕ Fin n) ≃
      (Fin n × Fin n) ⊕ (DetailSubband2D × Fin n × Fin n) where
  toFun
    | (Sum.inl i, Sum.inl j) => Sum.inl (i, j)
    | (Sum.inl i, Sum.inr j) => Sum.inr (.lh, i, j)
    | (Sum.inr i, Sum.inl j) => Sum.inr (.hl, i, j)
    | (Sum.inr i, Sum.inr j) => Sum.inr (.hh, i, j)
  invFun
    | Sum.inl (i, j) => (Sum.inl i, Sum.inl j)
    | Sum.inr (.lh, i, j) => (Sum.inl i, Sum.inr j)
    | Sum.inr (.hl, i, j) => (Sum.inr i, Sum.inl j)
    | Sum.inr (.hh, i, j) => (Sum.inr i, Sum.inr j)
  left_inv := fun ⟨a, b⟩ ↦ by cases a <;> cases b <;> rfl
  right_inv := fun s ↦ by
    cases s with
    | inl p => rfl
    | inr q => rcases q with ⟨sb, i, j⟩; cases sb <;> rfl

/-- Base-level index bijection `Fin 1 × Fin 1 ≃ HaarIndex2D 0`. -/
def haarIndex2DZeroEquiv : Fin 1 × Fin 1 ≃ HaarIndex2D 0 where
  toFun _ := none
  invFun _ := (0, 0)
  left_inv _ := Subsingleton.elim _ _
  right_inv s := by
    cases s with
    | none => rfl
    | some p => exact Fin.elim0 p.1

/-- Inductive index bijection for 2D Haar transforms. -/
def haarIndex2DSuccEquiv (L : ℕ) :
    HaarIndex2D L ⊕ (DetailSubband2D × Fin (2 ^ L) × Fin (2 ^ L)) ≃ HaarIndex2D (L + 1) where
  toFun
    | Sum.inl none => none
    | Sum.inl (some ⟨q, sb, i, j⟩) => some ⟨q.castSucc, sb, i, j⟩
    | Sum.inr (sb, i, j) => some ⟨Fin.last L, sb, i, j⟩
  invFun
    | none => Sum.inl none
    | some ⟨q, sb, i, j⟩ =>
      if h : q.1 < L then Sum.inl (some ⟨⟨q.1, h⟩, sb, i, j⟩)
      else Sum.inr (sb, Fin.cast (by congr 1; omega) i, Fin.cast (by congr 1; omega) j)
  left_inv s := by
    cases s with
    | inl t =>
      cases t with
      | none => rfl
      | some p => simp [p.1.2]
    | inr p => rcases p with ⟨sb, i, j⟩; simp
  right_inv s := by
    cases s with
    | none => rfl
    | some p =>
      rcases p with ⟨q, sb, i, j⟩
      by_cases h : q.1 < L
      · simp [h]
      · have hq : q = Fin.last L := Fin.ext (by simp [Fin.val_last]; omega)
        subst hq
        simp

/-- The iterated `L`-level 2D separable discrete orthogonal Haar transform as a linear isometry
equivalence `ℝ^{2^L × 2^L} ≃ₗᵢ ℝ^{HaarIndex2D L}`. -/
noncomputable def haarTransform2D :
    (L : ℕ) →
      EuclideanSpace ℝ (Fin (2 ^ L) × Fin (2 ^ L)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (HaarIndex2D L)
  | 0 => reindexEquiv haarIndex2DZeroEquiv
  | L + 1 =>
      (reindexEquiv ((finCongr (pow_succ' 2 L)).prodCongr (finCongr (pow_succ' 2 L)))).trans <|
        (haarStep2DEquiv (2 ^ L)).trans <|
          (reindexEquiv (splitSubbands2DEquiv (2 ^ L))).trans <|
            (sumCongrEquiv (haarTransform2D L) (LinearIsometryEquiv.refl ℝ _)).trans <|
              reindexEquiv (haarIndex2DSuccEquiv L)

/-- Base case `L = 0`: `haarTransform2D 0 x none = x (0, 0)`. -/
theorem haarTransform2D_zero_apply_none (x : EuclideanSpace ℝ (Fin (2 ^ 0) × Fin (2 ^ 0))) :
    haarTransform2D 0 x none = x (0, 0) := rfl

/-- Low-low scaling subband extracted by the first 2D Haar step at level `L + 1`. -/
noncomputable def haarCoarseStep2D (L : ℕ)
    (x : EuclideanSpace ℝ (Fin (2 ^ (L + 1)) × Fin (2 ^ (L + 1)))) :
    EuclideanSpace ℝ (Fin (2 ^ L) × Fin (2 ^ L)) :=
  WithLp.toLp 2 fun p ↦
    (x (⟨2 * p.1.1, by rw [pow_succ']; omega⟩, ⟨2 * p.2.1, by rw [pow_succ']; omega⟩) +
      x (⟨2 * p.1.1 + 1, by rw [pow_succ']; omega⟩, ⟨2 * p.2.1, by rw [pow_succ']; omega⟩) +
      x (⟨2 * p.1.1, by rw [pow_succ']; omega⟩, ⟨2 * p.2.1 + 1, by rw [pow_succ']; omega⟩) +
      x (⟨2 * p.1.1 + 1, by rw [pow_succ']; omega⟩, ⟨2 * p.2.1 + 1, by rw [pow_succ']; omega⟩)) / 2

/-- Coordinate formula for `DiscreteHaar.haarCoarseStep2D`. -/
@[simp, grind =]
theorem haarCoarseStep2D_apply (L : ℕ)
    (x : EuclideanSpace ℝ (Fin (2 ^ (L + 1)) × Fin (2 ^ (L + 1)))) (i j : Fin (2 ^ L)) :
    haarCoarseStep2D L x (i, j) =
      (x (⟨2 * i.1, by rw [pow_succ']; omega⟩, ⟨2 * j.1, by rw [pow_succ']; omega⟩) +
        x (⟨2 * i.1 + 1, by rw [pow_succ']; omega⟩, ⟨2 * j.1, by rw [pow_succ']; omega⟩) +
        x (⟨2 * i.1, by rw [pow_succ']; omega⟩, ⟨2 * j.1 + 1, by rw [pow_succ']; omega⟩) +
        x (⟨2 * i.1 + 1, by rw [pow_succ']; omega⟩, ⟨2 * j.1 + 1, by rw [pow_succ']; omega⟩)) / 2 :=
  rfl

/-- Recursive scaling-coefficient identity for `haarTransform2D (L + 1)` at `none`. -/
theorem haarTransform2D_succ_apply_none (L : ℕ)
    (x : EuclideanSpace ℝ (Fin (2 ^ (L + 1)) × Fin (2 ^ (L + 1)))) :
    haarTransform2D (L + 1) x none = haarTransform2D L (haarCoarseStep2D L x) none := by
  have hsymm : (haarIndex2DSuccEquiv L).symm none = Sum.inl none := rfl
  simp only [haarTransform2D, LinearIsometryEquiv.trans_apply, reindexEquiv_apply, hsymm,
    sumCongrEquiv_apply_inl]
  refine congrArg (fun v ↦ haarTransform2D L v none) ?_
  ext ⟨i, j⟩
  have hsp : (splitSubbands2DEquiv (2 ^ L)).symm (Sum.inl (i, j)) = (Sum.inl i, Sum.inl j) := rfl
  simp only [reindexEquiv_apply, hsp, haarStep2DEquiv_apply_ll, haarCoarseStep2D_apply]
  rfl

/-- Finest-level `lh` detail coefficient of `haarTransform2D (L + 1)`. -/
theorem haarTransform2D_succ_apply_last_lh (L : ℕ)
    (x : EuclideanSpace ℝ (Fin (2 ^ (L + 1)) × Fin (2 ^ (L + 1)))) (i j : Fin (2 ^ L)) :
    haarTransform2D (L + 1) x (some ⟨Fin.last L, .lh, i, j⟩) =
      (x (⟨2 * i.1, by rw [pow_succ']; omega⟩, ⟨2 * j.1, by rw [pow_succ']; omega⟩) +
        x (⟨2 * i.1 + 1, by rw [pow_succ']; omega⟩, ⟨2 * j.1, by rw [pow_succ']; omega⟩) -
        x (⟨2 * i.1, by rw [pow_succ']; omega⟩, ⟨2 * j.1 + 1, by rw [pow_succ']; omega⟩) -
        x (⟨2 * i.1 + 1, by rw [pow_succ']; omega⟩,
          ⟨2 * j.1 + 1, by rw [pow_succ']; omega⟩)) / 2 := by
  have hsymm : (haarIndex2DSuccEquiv L).symm (some ⟨Fin.last L, .lh, i, j⟩) =
      Sum.inr (.lh, i, j) := by simp [haarIndex2DSuccEquiv]
  have hsp : (splitSubbands2DEquiv (2 ^ L)).symm (Sum.inr (.lh, i, j)) =
      (Sum.inl i, Sum.inr j) := rfl
  simp only [haarTransform2D, LinearIsometryEquiv.trans_apply, reindexEquiv_apply, hsymm,
    sumCongrEquiv_apply_inr, LinearIsometryEquiv.coe_refl, id_eq, hsp,
    haarStep2DEquiv_apply_lh]
  rfl

/-- Finest-level `hl` detail coefficient of `haarTransform2D (L + 1)`. -/
theorem haarTransform2D_succ_apply_last_hl (L : ℕ)
    (x : EuclideanSpace ℝ (Fin (2 ^ (L + 1)) × Fin (2 ^ (L + 1)))) (i j : Fin (2 ^ L)) :
    haarTransform2D (L + 1) x (some ⟨Fin.last L, .hl, i, j⟩) =
      (x (⟨2 * i.1, by rw [pow_succ']; omega⟩, ⟨2 * j.1, by rw [pow_succ']; omega⟩) -
        x (⟨2 * i.1 + 1, by rw [pow_succ']; omega⟩, ⟨2 * j.1, by rw [pow_succ']; omega⟩) +
        x (⟨2 * i.1, by rw [pow_succ']; omega⟩, ⟨2 * j.1 + 1, by rw [pow_succ']; omega⟩) -
        x (⟨2 * i.1 + 1, by rw [pow_succ']; omega⟩,
          ⟨2 * j.1 + 1, by rw [pow_succ']; omega⟩)) / 2 := by
  have hsymm : (haarIndex2DSuccEquiv L).symm (some ⟨Fin.last L, .hl, i, j⟩) =
      Sum.inr (.hl, i, j) := by simp [haarIndex2DSuccEquiv]
  have hsp : (splitSubbands2DEquiv (2 ^ L)).symm (Sum.inr (.hl, i, j)) =
      (Sum.inr i, Sum.inl j) := rfl
  simp only [haarTransform2D, LinearIsometryEquiv.trans_apply, reindexEquiv_apply, hsymm,
    sumCongrEquiv_apply_inr, LinearIsometryEquiv.coe_refl, id_eq, hsp,
    haarStep2DEquiv_apply_hl]
  rfl

/-- Finest-level `hh` detail coefficient of `haarTransform2D (L + 1)`. -/
theorem haarTransform2D_succ_apply_last_hh (L : ℕ)
    (x : EuclideanSpace ℝ (Fin (2 ^ (L + 1)) × Fin (2 ^ (L + 1)))) (i j : Fin (2 ^ L)) :
    haarTransform2D (L + 1) x (some ⟨Fin.last L, .hh, i, j⟩) =
      (x (⟨2 * i.1, by rw [pow_succ']; omega⟩, ⟨2 * j.1, by rw [pow_succ']; omega⟩) -
        x (⟨2 * i.1 + 1, by rw [pow_succ']; omega⟩, ⟨2 * j.1, by rw [pow_succ']; omega⟩) -
        x (⟨2 * i.1, by rw [pow_succ']; omega⟩, ⟨2 * j.1 + 1, by rw [pow_succ']; omega⟩) +
        x (⟨2 * i.1 + 1, by rw [pow_succ']; omega⟩,
          ⟨2 * j.1 + 1, by rw [pow_succ']; omega⟩)) / 2 := by
  have hsymm : (haarIndex2DSuccEquiv L).symm (some ⟨Fin.last L, .hh, i, j⟩) =
      Sum.inr (.hh, i, j) := by simp [haarIndex2DSuccEquiv]
  have hsp : (splitSubbands2DEquiv (2 ^ L)).symm (Sum.inr (.hh, i, j)) =
      (Sum.inr i, Sum.inr j) := rfl
  simp only [haarTransform2D, LinearIsometryEquiv.trans_apply, reindexEquiv_apply, hsymm,
    sumCongrEquiv_apply_inr, LinearIsometryEquiv.coe_refl, id_eq, hsp,
    haarStep2DEquiv_apply_hh]
  rfl

/-- Closed-form global scaling coefficient of the `L`-level 2D Haar transform:
`haarTransform2D L x none = (∑ i, ∑ j, x (i, j)) / 2 ^ L`. -/
theorem haarTransform2D_apply_none_eq_sum (L : ℕ)
    (x : EuclideanSpace ℝ (Fin (2 ^ L) × Fin (2 ^ L))) :
    haarTransform2D L x none =
      (∑ i : Fin (2 ^ L), ∑ j : Fin (2 ^ L), x (i, j)) / (2 : ℝ) ^ L := by
  induction L with
  | zero =>
    rw [haarTransform2D_zero_apply_none]
    simp
  | succ L ih =>
    rw [haarTransform2D_succ_apply_none, ih]
    have hsum : ∑ i : Fin (2 ^ L), ∑ j : Fin (2 ^ L), haarCoarseStep2D L x (i, j) =
        (∑ r : Fin (2 ^ (L + 1)), ∑ s : Fin (2 ^ (L + 1)), x (r, s)) / 2 := by
      simp only [haarCoarseStep2D_apply, ← Finset.sum_div]
      congr 1
      have hcast_r (s : Fin (2 ^ (L + 1))) :
          ∑ r : Fin (2 ^ (L + 1)), x (r, s) =
            ∑ i : Fin (2 ^ L),
              (x (⟨2 * i.1, by rw [pow_succ']; omega⟩, s) +
                x (⟨2 * i.1 + 1, by rw [pow_succ']; omega⟩, s)) := by
        have hc := Fintype.sum_equiv (finCongr (pow_succ' 2 L))
          (fun r : Fin (2 ^ (L + 1)) ↦ x (r, s))
          (fun r : Fin (2 * 2 ^ L) ↦ x (Fin.cast (pow_succ' 2 L).symm r, s))
          (fun _ ↦ by simp)
        rw [hc, sum_fin_two_mul]; rfl
      have hcast_s (i : Fin (2 ^ L)) :
          ∑ s : Fin (2 ^ (L + 1)),
              (x (⟨2 * i.1, by rw [pow_succ']; omega⟩, s) +
                x (⟨2 * i.1 + 1, by rw [pow_succ']; omega⟩, s)) =
            ∑ j : Fin (2 ^ L),
              (x (⟨2 * i.1, by rw [pow_succ']; omega⟩, ⟨2 * j.1, by rw [pow_succ']; omega⟩) +
                x (⟨2 * i.1 + 1, by rw [pow_succ']; omega⟩, ⟨2 * j.1, by rw [pow_succ']; omega⟩) +
                x (⟨2 * i.1, by rw [pow_succ']; omega⟩, ⟨2 * j.1 + 1, by rw [pow_succ']; omega⟩) +
                x (⟨2 * i.1 + 1, by rw [pow_succ']; omega⟩,
                  ⟨2 * j.1 + 1, by rw [pow_succ']; omega⟩)) := by
        have hc := Fintype.sum_equiv (finCongr (pow_succ' 2 L))
          (fun s : Fin (2 ^ (L + 1)) ↦
            x (⟨2 * i.1, by rw [pow_succ']; omega⟩, s) +
              x (⟨2 * i.1 + 1, by rw [pow_succ']; omega⟩, s))
          (fun s : Fin (2 * 2 ^ L) ↦
            x (⟨2 * i.1, by rw [pow_succ']; omega⟩, Fin.cast (pow_succ' 2 L).symm s) +
              x (⟨2 * i.1 + 1, by rw [pow_succ']; omega⟩, Fin.cast (pow_succ' 2 L).symm s))
          (fun _ ↦ by simp)
        rw [hc, sum_fin_two_mul]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have h0 : Fin.cast (pow_succ' 2 L).symm ⟨2 * j.1, by omega⟩ =
            (⟨2 * j.1, by rw [pow_succ']; omega⟩ : Fin (2 ^ (L + 1))) := rfl
        have h1 : Fin.cast (pow_succ' 2 L).symm ⟨2 * j.1 + 1, by omega⟩ =
            (⟨2 * j.1 + 1, by rw [pow_succ']; omega⟩ : Fin (2 ^ (L + 1))) := rfl
        rw [h0, h1]
        ring
      symm
      rw [Finset.sum_comm]
      calc
        ∑ s : Fin (2 ^ (L + 1)), ∑ r : Fin (2 ^ (L + 1)), x (r, s)
            = ∑ s : Fin (2 ^ (L + 1)), ∑ i : Fin (2 ^ L),
                (x (⟨2 * i.1, by rw [pow_succ']; omega⟩, s) +
                  x (⟨2 * i.1 + 1, by rw [pow_succ']; omega⟩, s)) :=
              Finset.sum_congr rfl fun s _ ↦ hcast_r s
        _ = ∑ i : Fin (2 ^ L), ∑ s : Fin (2 ^ (L + 1)),
                (x (⟨2 * i.1, by rw [pow_succ']; omega⟩, s) +
                  x (⟨2 * i.1 + 1, by rw [pow_succ']; omega⟩, s)) :=
              Finset.sum_comm
        _ = _ := Finset.sum_congr rfl fun i _ ↦ hcast_s i
    rw [hsum, div_div, ← pow_succ']

/-- Parseval identity for the `L`-level 2D discrete Haar transform. -/
theorem haarTransform2D_norm_sq (L : ℕ)
    (x : EuclideanSpace ℝ (Fin (2 ^ L) × Fin (2 ^ L))) :
    ∑ idx : HaarIndex2D L, (haarTransform2D L x idx) ^ 2 =
      ∑ p : Fin (2 ^ L) × Fin (2 ^ L), (x p) ^ 2 := by
  have h := congrArg (fun r : ℝ ↦ r ^ 2) ((haarTransform2D L).norm_map x)
  simpa only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs] using h

/-- The `L`-level 2D discrete Haar transform preserves Lebesgue volume measure. -/
theorem measurePreserving_haarTransform2D (L : ℕ) :
    MeasureTheory.MeasurePreserving (haarTransform2D L)
      MeasureTheory.volume MeasureTheory.volume :=
  (haarTransform2D L).measurePreserving

end Haar2D

/-! ### 4. Concrete Evaluations and Normalization Sharpness -/

section Witnesses

/-- Exact `L = 2` (`Fin 4`) evaluation of `DiscreteHaar.haarTransform1D 2` on
`x = (1, 3, 5, 7)`: `c_{-1} = 8`, `c_{0, 0} = -4`, and `c_{1, 0} = c_{1, 1} = -√2`. -/
theorem haarTransform1D_two_witness :
    let x : EuclideanSpace ℝ (Fin (2 ^ 2)) := WithLp.toLp 2 ![1, 3, 5, 7]
    haarTransform1D 2 x none = 8 ∧
      haarTransform1D 2 x (some ⟨0, 0⟩) = -4 ∧
      haarTransform1D 2 x (some ⟨1, 0⟩) = -Real.sqrt 2 ∧
      haarTransform1D 2 x (some ⟨1, 1⟩) = -Real.sqrt 2 := by
  intro x
  have hs := sqrt_two_ne_zero
  have hsq := mul_self_sqrt_two
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [haarTransform1D_apply_none_eq_sum]
    have hsum : ∑ i : Fin (2 ^ 2), x i = 16 := by
      simp [x, Fin.sum_univ_four]; norm_num
    rw [hsum]
    have h4 : Real.sqrt ((2 ^ 2 : ℕ) : ℝ) = 2 := by
      rw [show ((2 ^ 2 : ℕ) : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [h4]; norm_num
  · have hstep := haarTransform1D_succ_apply_castSucc (L := 1) x 0 0
    have hidx : (some ⟨(0 : Fin 1).castSucc, (0 : Fin (2 ^ 0))⟩ : HaarIndex1D 2) =
        some ⟨0, 0⟩ := rfl
    rw [← hidx, hstep, haarTransform1D_one_apply_detail]
    simp only [haarCoarseStep_apply, x]
    norm_num
    field_simp [hs]
    nlinarith
  · have hstep := haarTransform1D_succ_apply_last (L := 1) x 0
    have hidx : (some ⟨Fin.last 1, (0 : Fin (2 ^ 1))⟩ : HaarIndex1D 2) = some ⟨1, 0⟩ := rfl
    rw [← hidx, hstep]
    simp only [x]
    norm_num
    field_simp [hs]
    nlinarith
  · have hstep := haarTransform1D_succ_apply_last (L := 1) x 1
    have hidx : (some ⟨Fin.last 1, (1 : Fin (2 ^ 1))⟩ : HaarIndex1D 2) = some ⟨1, 1⟩ := rfl
    rw [← hidx, hstep]
    simp only [x]
    norm_num
    field_simp [hs]
    nlinarith

/-- Concrete `L = 1` (`Fin 2 × Fin 2`) witness evaluating `DiscreteHaar.haarTransform2D 1` on
`[[1, 2], [3, 4]]`: `ll = 5`, `lh = -1`, `hl = -2`, and `hh = 0`. -/
theorem haarTransform2D_one_witness :
    let x : EuclideanSpace ℝ (Fin (2 ^ 1) × Fin (2 ^ 1)) :=
      WithLp.toLp 2 fun p ↦
        if p.1 = 0 then (if p.2 = 0 then 1 else 2) else (if p.2 = 0 then 3 else 4)
    haarTransform2D 1 x none = 5 ∧
      haarTransform2D 1 x (some ⟨0, .lh, 0, 0⟩) = -1 ∧
      haarTransform2D 1 x (some ⟨0, .hl, 0, 0⟩) = -2 ∧
      haarTransform2D 1 x (some ⟨0, .hh, 0, 0⟩) = 0 := by
  intro x
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [haarTransform2D_apply_none_eq_sum]
    have hsum : ∑ i : Fin (2 ^ 1), ∑ j : Fin (2 ^ 1), x (i, j) = 10 := by
      simp [x, Fin.sum_univ_two]; norm_num
    rw [hsum]; norm_num
  · have hstep := haarTransform2D_succ_apply_last_lh (L := 0) x 0 0
    have hidx : (some ⟨Fin.last 0, .lh, (0 : Fin (2 ^ 0)), 0⟩ : HaarIndex2D 1) =
        some ⟨0, .lh, 0, 0⟩ := rfl
    rw [← hidx, hstep]
    simp only [x]; norm_num
  · have hstep := haarTransform2D_succ_apply_last_hl (L := 0) x 0 0
    have hidx : (some ⟨Fin.last 0, .hl, (0 : Fin (2 ^ 0)), 0⟩ : HaarIndex2D 1) =
        some ⟨0, .hl, 0, 0⟩ := rfl
    rw [← hidx, hstep]
    simp only [x]; norm_num
  · have hstep := haarTransform2D_succ_apply_last_hh (L := 0) x 0 0
    have hidx : (some ⟨Fin.last 0, .hh, (0 : Fin (2 ^ 0)), 0⟩ : HaarIndex2D 1) =
        some ⟨0, .hh, 0, 0⟩ := rfl
    rw [← hidx, hstep]
    simp only [x]; norm_num

/-- Sharpness counterexample: omitting the `1 / √2` normalization breaks Euclidean isometry, as
`(x₀, x₁) ↦ (x₀ + x₁, x₀ - x₁)` sends `(1, 0)` (squared norm `1`) to `(1, 1)` (squared norm `2`). -/
theorem unnormalized_haar_not_isometry :
    let f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun x ↦ WithLp.toLp 2 ![x 0 + x 1, x 0 - x 1]
    ∃ x : EuclideanSpace ℝ (Fin 2), ‖f x‖ ^ 2 ≠ ‖x‖ ^ 2 := by
  intro f
  refine ⟨WithLp.toLp 2 ![1, 0], ?_⟩
  simp only [f, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  norm_num

end Witnesses

end DiscreteHaar
