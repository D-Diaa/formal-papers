module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Outer Products and Tensor Powers on Finite-Dimensional Euclidean Spaces

This module develops finite-dimensional outer products and iterated tensor powers on
`EuclideanSpace` over any `RCLike` scalar field `𝕜`, both over arbitrary finite index types
(`ι₁ × ι₂` and `Fin r → ι`) and over canonical `Fin`-indexed spaces (`Fin (n * p)` via
`finProdFinEquiv` and `Fin (N ^ r)` via `finFunctionFinEquiv`), under standard Lean axioms.

## Main declarations

* `EuclideanSpace.outerProd`, `EuclideanSpace.outerProd_def`, `EuclideanSpace.outerProd_apply`,
  `EuclideanSpace.outerProd_zero_left`, `EuclideanSpace.outerProd_zero_right`,
  `EuclideanSpace.outerProd_smul_left`, `EuclideanSpace.outerProd_smul_right`,
  `EuclideanSpace.inner_outerProd`, `EuclideanSpace.norm_outerProd`,
  `EuclideanSpace.continuous_outerProd`, `EuclideanSpace.measurable_outerProd`:
  outer product on `EuclideanSpace 𝕜 ι₁ × EuclideanSpace 𝕜 ι₂` into `EuclideanSpace 𝕜 (ι₁ × ι₂)`,
  scalar and zero laws, multiplicative inner product and norm identities, continuity, and
  measurability.
* `EuclideanSpace.outerProdVec`, `EuclideanSpace.outerProdVec_def`,
  `EuclideanSpace.outerProdVec_apply`, `EuclideanSpace.inner_outerProdVec`,
  `EuclideanSpace.norm_outerProdVec`, `EuclideanSpace.continuous_outerProdVec`,
  `EuclideanSpace.measurable_outerProdVec`:
  flattened `Fin`-indexed outer product into `EuclideanSpace 𝕜 (Fin (n * p))`.
* `EuclideanSpace.tensorPow`, `EuclideanSpace.tensorPow_def`, `EuclideanSpace.tensorPow_apply`,
  `EuclideanSpace.tensorPow_zero`, `EuclideanSpace.tensorPow_one`, `EuclideanSpace.tensorPow_smul`,
  `EuclideanSpace.inner_tensorPow`, `EuclideanSpace.norm_tensorPow`,
  `EuclideanSpace.continuous_tensorPow`, `EuclideanSpace.measurable_tensorPow`,
  `EuclideanSpace.norm_tensorPow_sub_le`:
  order-`r` tensor power `EuclideanSpace 𝕜 ι → EuclideanSpace 𝕜 (Fin r → ι)`, inner-product and
  norm power laws, continuity, measurability, and Lipschitz bound on bounded balls.
* `EuclideanSpace.tensorPowVec`, `EuclideanSpace.tensorPowVec_def`,
  `EuclideanSpace.tensorPowVec_apply`, `EuclideanSpace.tensorPowVec_zero`,
  `EuclideanSpace.tensorPowVec_smul`, `EuclideanSpace.inner_tensorPowVec`,
  `EuclideanSpace.norm_tensorPowVec`, `EuclideanSpace.norm_tensorPowVec_sub_le`,
  `EuclideanSpace.continuous_tensorPowVec`, `EuclideanSpace.measurable_tensorPowVec`:
  flattened `Fin`-indexed order-`r` tensor power into `EuclideanSpace 𝕜 (Fin (N ^ r))`.
* `EuclideanSpace.inner_outerProdVec_fin2_fin2`, `EuclideanSpace.inner_tensorPowVec_fin2_three`,
  `EuclideanSpace.exists_tensorPowVec_ne_and_norm_sub_pos`:
  concrete non-degenerate witnesses on `ℝ²`.
-/

public section

open scoped InnerProductSpace

namespace EuclideanSpace

private lemma norm_eq_mul_of_inner_self_eq {𝕜 E₁ E₂ E₃ : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E₁] [InnerProductSpace 𝕜 E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace 𝕜 E₂]
    [NormedAddCommGroup E₃] [InnerProductSpace 𝕜 E₃]
    {z : E₁} {x : E₂} {y : E₃} (h : ⟪z, z⟫_𝕜 = ⟪x, x⟫_𝕜 * ⟪y, y⟫_𝕜) :
    ‖z‖ = ‖x‖ * ‖y‖ := by
  have hz : ⟪z, z⟫_𝕜 = ((‖z‖ ^ 2 : ℝ) : 𝕜) := by
    simp [RCLike.ofReal_pow]
  have hx : ⟪x, x⟫_𝕜 = ((‖x‖ ^ 2 : ℝ) : 𝕜) := by
    simp [RCLike.ofReal_pow]
  have hy : ⟪y, y⟫_𝕜 = ((‖y‖ ^ 2 : ℝ) : 𝕜) := by
    simp [RCLike.ofReal_pow]
  have hsq : ((‖z‖ ^ 2 : ℝ) : 𝕜) = (((‖x‖ * ‖y‖) ^ 2 : ℝ) : 𝕜) := by
    rw [← hz, h, hx, hy]
    push_cast
    ring
  have hreal : ‖z‖ ^ 2 = (‖x‖ * ‖y‖) ^ 2 := RCLike.ofReal_injective hsq
  exact (sq_eq_sq₀ (norm_nonneg z) (mul_nonneg (norm_nonneg x) (norm_nonneg y))).mp hreal

private lemma measurable_piLpCongrLeft {𝕜 ι ι' : Type*} [RCLike 𝕜]
    [Fintype ι] [Fintype ι'] [MeasurableSpace 𝕜] (e : ι ≃ ι') :
    Measurable
      (LinearIsometryEquiv.piLpCongrLeft 2 𝕜 𝕜 e :
        EuclideanSpace 𝕜 ι → EuclideanSpace 𝕜 ι') := by
  refine (WithLp.measurable_toLp 2 (ι' → 𝕜)).comp (Measurable.of_eval fun j ↦ ?_)
  exact (measurable_pi_apply (e.symm j)).comp (WithLp.measurable_ofLp 2 (ι → 𝕜))

/-! ### 1. Outer Product on Finite Index Types -/

section OuterProd

variable {𝕜 ι₁ ι₂ : Type*} [RCLike 𝕜]

/-- The outer product `x ⊗ y` of two Euclidean vectors `x : EuclideanSpace 𝕜 ι₁` and
`y : EuclideanSpace 𝕜 ι₂`, represented in `EuclideanSpace 𝕜 (ι₁ × ι₂)` with coordinates
`(i, j) ↦ x i * y j`. -/
def outerProd (x : EuclideanSpace 𝕜 ι₁) (y : EuclideanSpace 𝕜 ι₂) :
    EuclideanSpace 𝕜 (ι₁ × ι₂) :=
  WithLp.toLp 2 fun p ↦ x p.1 * y p.2

/-- Definitional unfolding of `EuclideanSpace.outerProd`. -/
theorem outerProd_def (x : EuclideanSpace 𝕜 ι₁) (y : EuclideanSpace 𝕜 ι₂) :
    outerProd x y = WithLp.toLp 2 fun p ↦ x p.1 * y p.2 := by
  rfl

/-- Coordinate evaluation of `EuclideanSpace.outerProd`. -/
@[simp]
theorem outerProd_apply (x : EuclideanSpace 𝕜 ι₁) (y : EuclideanSpace 𝕜 ι₂) (p : ι₁ × ι₂) :
    outerProd x y p = x p.1 * y p.2 := by
  rfl

/-- Left zero absorption for `EuclideanSpace.outerProd`. -/
@[simp]
theorem outerProd_zero_left (y : EuclideanSpace 𝕜 ι₂) :
    outerProd (0 : EuclideanSpace 𝕜 ι₁) y = 0 := by
  ext p
  simp

/-- Right zero absorption for `EuclideanSpace.outerProd`. -/
@[simp]
theorem outerProd_zero_right (x : EuclideanSpace 𝕜 ι₁) :
    outerProd x (0 : EuclideanSpace 𝕜 ι₂) = 0 := by
  ext p
  simp

/-- Left scalar compatibility for `EuclideanSpace.outerProd`. -/
theorem outerProd_smul_left (c : 𝕜) (x : EuclideanSpace 𝕜 ι₁) (y : EuclideanSpace 𝕜 ι₂) :
    outerProd (c • x) y = c • outerProd x y := by
  ext p
  simp [mul_assoc]

/-- Right scalar compatibility for `EuclideanSpace.outerProd`. -/
theorem outerProd_smul_right (c : 𝕜) (x : EuclideanSpace 𝕜 ι₁) (y : EuclideanSpace 𝕜 ι₂) :
    outerProd x (c • y) = c • outerProd x y := by
  ext p
  simp [mul_left_comm]

private lemma outerProd_sub_left (x₁ x₂ : EuclideanSpace 𝕜 ι₁) (y : EuclideanSpace 𝕜 ι₂) :
    outerProd (x₁ - x₂) y = outerProd x₁ y - outerProd x₂ y := by
  ext p
  simp [sub_mul]

private lemma outerProd_sub_right (x : EuclideanSpace 𝕜 ι₁) (y₁ y₂ : EuclideanSpace 𝕜 ι₂) :
    outerProd x (y₁ - y₂) = outerProd x y₁ - outerProd x y₂ := by
  ext p
  simp [mul_sub]

/-- Continuity of `EuclideanSpace.outerProd` on the product space. -/
theorem continuous_outerProd :
    Continuous fun p : EuclideanSpace 𝕜 ι₁ × EuclideanSpace 𝕜 ι₂ ↦ outerProd p.1 p.2 := by
  have h :
      (fun p : EuclideanSpace 𝕜 ι₁ × EuclideanSpace 𝕜 ι₂ ↦ outerProd p.1 p.2) =
        WithLp.toLp 2 ∘ (fun p q ↦ p.1 q.1 * p.2 q.2) := by
    ext p q
    rfl
  rw [h]
  refine (PiLp.continuous_toLp 2 fun _ : ι₁ × ι₂ ↦ 𝕜).comp (continuous_pi fun q ↦ ?_)
  exact ((PiLp.continuous_apply 2 _ q.1).comp continuous_fst).mul
    ((PiLp.continuous_apply 2 _ q.2).comp continuous_snd)

/-- Measurability of `EuclideanSpace.outerProd` on the product space. -/
theorem measurable_outerProd [MeasurableSpace 𝕜] [MeasurableMul₂ 𝕜] :
    Measurable fun p : EuclideanSpace 𝕜 ι₁ × EuclideanSpace 𝕜 ι₂ ↦ outerProd p.1 p.2 := by
  have h :
      (fun p : EuclideanSpace 𝕜 ι₁ × EuclideanSpace 𝕜 ι₂ ↦ outerProd p.1 p.2) =
        WithLp.toLp 2 ∘ (fun p q ↦ p.1 q.1 * p.2 q.2) := by
    ext p q
    rfl
  rw [h]
  refine (WithLp.measurable_toLp 2 (ι₁ × ι₂ → 𝕜)).comp (Measurable.of_eval fun q ↦ ?_)
  exact ((measurable_pi_apply q.1).comp ((WithLp.measurable_ofLp 2 _).comp measurable_fst)).mul
    ((measurable_pi_apply q.2).comp ((WithLp.measurable_ofLp 2 _).comp measurable_snd))

variable [Fintype ι₁] [Fintype ι₂]

/-- Multiplicativity of the inner product under `EuclideanSpace.outerProd`. -/
theorem inner_outerProd (x₁ x₂ : EuclideanSpace 𝕜 ι₁) (y₁ y₂ : EuclideanSpace 𝕜 ι₂) :
    ⟪outerProd x₁ y₁, outerProd x₂ y₂⟫_𝕜 = ⟪x₁, x₂⟫_𝕜 * ⟪y₁, y₂⟫_𝕜 := by
  simp only [PiLp.inner_apply, outerProd_apply, RCLike.inner_apply, map_mul,
    Fintype.sum_prod_type, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Multiplicativity of the Euclidean norm under `EuclideanSpace.outerProd`. -/
theorem norm_outerProd (x : EuclideanSpace 𝕜 ι₁) (y : EuclideanSpace 𝕜 ι₂) :
    ‖outerProd x y‖ = ‖x‖ * ‖y‖ :=
  norm_eq_mul_of_inner_self_eq (inner_outerProd x x y y)

end OuterProd

/-! ### 2. Flattened Outer Product on `Fin`-Indexed Euclidean Spaces -/

section OuterProdVec

variable {𝕜 : Type*} [RCLike 𝕜] {n p : ℕ}

/-- The flattened outer product of `x : EuclideanSpace 𝕜 (Fin n)` and
`y : EuclideanSpace 𝕜 (Fin p)` as a vector in `EuclideanSpace 𝕜 (Fin (n * p))` via
`finProdFinEquiv.symm`. -/
def outerProdVec (x : EuclideanSpace 𝕜 (Fin n)) (y : EuclideanSpace 𝕜 (Fin p)) :
    EuclideanSpace 𝕜 (Fin (n * p)) :=
  WithLp.toLp 2 fun k ↦
    let ij := finProdFinEquiv.symm k
    x ij.1 * y ij.2

/-- Definitional unfolding of `EuclideanSpace.outerProdVec`. -/
theorem outerProdVec_def (x : EuclideanSpace 𝕜 (Fin n)) (y : EuclideanSpace 𝕜 (Fin p)) :
    outerProdVec x y =
      WithLp.toLp 2 fun k ↦
        let ij := finProdFinEquiv.symm k
        x ij.1 * y ij.2 := by
  rfl

/-- Coordinate evaluation of `EuclideanSpace.outerProdVec`. -/
@[simp]
theorem outerProdVec_apply (x : EuclideanSpace 𝕜 (Fin n)) (y : EuclideanSpace 𝕜 (Fin p))
    (k : Fin (n * p)) :
    outerProdVec x y k = x (finProdFinEquiv.symm k).1 * y (finProdFinEquiv.symm k).2 := by
  rfl

private lemma outerProdVec_eq_piLpCongrLeft (x : EuclideanSpace 𝕜 (Fin n))
    (y : EuclideanSpace 𝕜 (Fin p)) :
    outerProdVec x y =
      LinearIsometryEquiv.piLpCongrLeft 2 𝕜 𝕜 finProdFinEquiv (outerProd x y) := by
  ext k
  simp [outerProdVec_apply]

/-- Multiplicativity of the inner product under `EuclideanSpace.outerProdVec`. -/
theorem inner_outerProdVec (x₁ x₂ : EuclideanSpace 𝕜 (Fin n))
    (y₁ y₂ : EuclideanSpace 𝕜 (Fin p)) :
    ⟪outerProdVec x₁ y₁, outerProdVec x₂ y₂⟫_𝕜 = ⟪x₁, x₂⟫_𝕜 * ⟪y₁, y₂⟫_𝕜 := by
  rw [outerProdVec_eq_piLpCongrLeft, outerProdVec_eq_piLpCongrLeft,
    LinearIsometryEquiv.inner_map_map, inner_outerProd]

/-- Multiplicativity of the Euclidean norm under `EuclideanSpace.outerProdVec`. -/
theorem norm_outerProdVec (x : EuclideanSpace 𝕜 (Fin n)) (y : EuclideanSpace 𝕜 (Fin p)) :
    ‖outerProdVec x y‖ = ‖x‖ * ‖y‖ := by
  rw [outerProdVec_eq_piLpCongrLeft, LinearIsometryEquiv.norm_map, norm_outerProd]

/-- Continuity of `EuclideanSpace.outerProdVec` on the product space. -/
theorem continuous_outerProdVec :
    Continuous fun q : EuclideanSpace 𝕜 (Fin n) × EuclideanSpace 𝕜 (Fin p) ↦
      outerProdVec q.1 q.2 := by
  have h :
      (fun q : EuclideanSpace 𝕜 (Fin n) × EuclideanSpace 𝕜 (Fin p) ↦ outerProdVec q.1 q.2) =
        LinearIsometryEquiv.piLpCongrLeft 2 𝕜 𝕜 finProdFinEquiv ∘
          fun q ↦ outerProd q.1 q.2 := by
    ext q k
    simp [outerProdVec_apply]
  rw [h]
  exact (LinearIsometryEquiv.piLpCongrLeft 2 𝕜 𝕜 finProdFinEquiv).continuous.comp
    continuous_outerProd

/-- Measurability of `EuclideanSpace.outerProdVec` on the product space. -/
theorem measurable_outerProdVec [MeasurableSpace 𝕜] [MeasurableMul₂ 𝕜] :
    Measurable fun q : EuclideanSpace 𝕜 (Fin n) × EuclideanSpace 𝕜 (Fin p) ↦
      outerProdVec q.1 q.2 := by
  have h :
      (fun q : EuclideanSpace 𝕜 (Fin n) × EuclideanSpace 𝕜 (Fin p) ↦ outerProdVec q.1 q.2) =
        LinearIsometryEquiv.piLpCongrLeft 2 𝕜 𝕜 finProdFinEquiv ∘
          fun q ↦ outerProd q.1 q.2 := by
    ext q k
    simp [outerProdVec_apply]
  rw [h]
  exact (measurable_piLpCongrLeft finProdFinEquiv).comp measurable_outerProd

end OuterProdVec

/-! ### 3. Iterated Tensor Powers on Finite Index Types -/

section TensorPow

variable {𝕜 ι : Type*} [RCLike 𝕜]

/-- The `r`-fold Euclidean tensor power `v^{\otimes r}` in `EuclideanSpace 𝕜 (Fin r → ι)`, whose
`idx`-th coordinate is `∏ k : Fin r, v (idx k)`. -/
def tensorPow (r : ℕ) (v : EuclideanSpace 𝕜 ι) : EuclideanSpace 𝕜 (Fin r → ι) :=
  WithLp.toLp 2 fun idx ↦ ∏ k : Fin r, v (idx k)

/-- Definitional unfolding of `EuclideanSpace.tensorPow`. -/
theorem tensorPow_def (r : ℕ) (v : EuclideanSpace 𝕜 ι) :
    tensorPow r v = WithLp.toLp 2 fun idx ↦ ∏ k : Fin r, v (idx k) := by
  rfl

/-- Coordinate evaluation of `EuclideanSpace.tensorPow`. -/
@[simp]
theorem tensorPow_apply (r : ℕ) (v : EuclideanSpace 𝕜 ι) (idx : Fin r → ι) :
    tensorPow r v idx = ∏ k : Fin r, v (idx k) := by
  rfl

/-- The zeroth tensor power is the all-ones vector on the singleton domain `Fin 0 → ι`. -/
theorem tensorPow_zero (v : EuclideanSpace 𝕜 ι) :
    tensorPow 0 v = WithLp.toLp 2 fun _ : Fin 0 → ι ↦ (1 : 𝕜) := by
  ext idx
  simp

/-- Coordinate description of the first tensor power `EuclideanSpace.tensorPow 1`. -/
theorem tensorPow_one (v : EuclideanSpace 𝕜 ι) :
    tensorPow 1 v = WithLp.toLp 2 fun idx : Fin 1 → ι ↦ v (idx 0) := by
  ext idx
  simp

/-- Homogeneous scaling of `EuclideanSpace.tensorPow` of degree `r`. -/
theorem tensorPow_smul (r : ℕ) (c : 𝕜) (v : EuclideanSpace 𝕜 ι) :
    tensorPow r (c • v) = c ^ r • tensorPow r v := by
  ext idx
  simp [Finset.prod_mul_distrib]

/-- Continuity of `EuclideanSpace.tensorPow r`. -/
theorem continuous_tensorPow (r : ℕ) :
    Continuous (tensorPow r : EuclideanSpace 𝕜 ι → EuclideanSpace 𝕜 (Fin r → ι)) := by
  have h :
      (tensorPow r : EuclideanSpace 𝕜 ι → EuclideanSpace 𝕜 (Fin r → ι)) =
        WithLp.toLp 2 ∘ fun v idx ↦ ∏ k : Fin r, v (idx k) := by
    ext v idx
    rfl
  rw [h]
  refine (PiLp.continuous_toLp 2 fun _ : Fin r → ι ↦ 𝕜).comp (continuous_pi fun idx ↦ ?_)
  fun_prop

/-- Measurability of `EuclideanSpace.tensorPow r`. -/
theorem measurable_tensorPow (r : ℕ) [MeasurableSpace 𝕜] [MeasurableMul₂ 𝕜] :
    Measurable (tensorPow r : EuclideanSpace 𝕜 ι → EuclideanSpace 𝕜 (Fin r → ι)) := by
  have h :
      (tensorPow r : EuclideanSpace 𝕜 ι → EuclideanSpace 𝕜 (Fin r → ι)) =
        WithLp.toLp 2 ∘ fun v idx ↦ ∏ k : Fin r, v (idx k) := by
    ext v idx
    rfl
  rw [h]
  refine (WithLp.measurable_toLp 2 ((Fin r → ι) → 𝕜)).comp (Measurable.of_eval fun idx ↦ ?_)
  exact Finset.measurable_prod Finset.univ fun k _ ↦
    (measurable_pi_apply (idx k)).comp (WithLp.measurable_ofLp 2 (ι → 𝕜))

private def consIndexEquiv (ι : Type*) (m : ℕ) : (ι × (Fin m → ι)) ≃ (Fin (m + 1) → ι) where
  toFun p := Fin.cons p.1 p.2
  invFun idx := (idx 0, Fin.tail idx)
  left_inv p := by
    ext
    · rfl
    · simp [Fin.tail]
  right_inv idx := by
    ext k
    refine Fin.cases rfl (fun j ↦ rfl) k

variable [Fintype ι]

private lemma tensorPow_succ_eq_piLpCongrLeft (m : ℕ) (v : EuclideanSpace 𝕜 ι) :
    tensorPow (m + 1) v =
      LinearIsometryEquiv.piLpCongrLeft 2 𝕜 𝕜 (consIndexEquiv ι m)
        (outerProd v (tensorPow m v)) := by
  ext idx
  simp [LinearIsometryEquiv.piLpCongrLeft_apply, consIndexEquiv, Fin.prod_univ_succ, Fin.tail]

/-- Inner product of two `r`-fold Euclidean tensor powers equals the `r`-th power of the inner
product. -/
theorem inner_tensorPow (r : ℕ) (v w : EuclideanSpace 𝕜 ι) :
    ⟪tensorPow r v, tensorPow r w⟫_𝕜 = (⟪v, w⟫_𝕜) ^ r := by
  induction r with
  | zero =>
    rw [tensorPow_zero, tensorPow_zero, PiLp.inner_apply]
    simp
  | succ m ih =>
    rw [tensorPow_succ_eq_piLpCongrLeft, tensorPow_succ_eq_piLpCongrLeft,
      LinearIsometryEquiv.inner_map_map, inner_outerProd, ih, pow_succ']

/-- Euclidean norm of the `r`-fold tensor power `‖v^{\otimes r}‖ = ‖v‖^r`. -/
theorem norm_tensorPow (r : ℕ) (v : EuclideanSpace 𝕜 ι) :
    ‖tensorPow r v‖ = ‖v‖ ^ r := by
  induction r with
  | zero =>
    rw [tensorPow_zero, PiLp.norm_eq_of_L2]
    simp
  | succ m ih =>
    rw [tensorPow_succ_eq_piLpCongrLeft, LinearIsometryEquiv.norm_map, norm_outerProd, ih,
      pow_succ']

/-- Telescoping Lipschitz bound on bounded balls for `EuclideanSpace.tensorPow r`:
`‖tensorPow r v - tensorPow r w‖ ≤ r * (max ‖v‖ ‖w‖) ^ (r - 1) * ‖v - w‖`. -/
theorem norm_tensorPow_sub_le (r : ℕ) (v w : EuclideanSpace 𝕜 ι) :
    ‖tensorPow r v - tensorPow r w‖ ≤ (r : ℝ) * (max ‖v‖ ‖w‖) ^ (r - 1) * ‖v - w‖ := by
  induction r with
  | zero =>
    rw [tensorPow_zero, tensorPow_zero, sub_self, norm_zero]
    simp
  | succ m ih =>
    rw [tensorPow_succ_eq_piLpCongrLeft, tensorPow_succ_eq_piLpCongrLeft, ← map_sub,
      LinearIsometryEquiv.norm_map]
    have hsplit :
        outerProd v (tensorPow m v) - outerProd w (tensorPow m w) =
          outerProd v (tensorPow m v - tensorPow m w) +
            outerProd (v - w) (tensorPow m w) := by
      rw [outerProd_sub_right, outerProd_sub_left]
      abel
    rw [hsplit]
    refine (norm_add_le _ _).trans ?_
    rw [norm_outerProd, norm_outerProd, norm_tensorPow]
    set M : ℝ := max ‖v‖ ‖w‖
    have hM0 : 0 ≤ M := le_trans (norm_nonneg v) (le_max_left _ _)
    have hvM : ‖v‖ ≤ M := le_max_left _ _
    have hwM : ‖w‖ ≤ M := le_max_right _ _
    have h1 : ‖v‖ * ‖tensorPow m v - tensorPow m w‖ ≤
        M * ((m : ℝ) * M ^ (m - 1) * ‖v - w‖) :=
      mul_le_mul hvM ih (norm_nonneg _) hM0
    have h2 : ‖v - w‖ * ‖w‖ ^ m ≤ ‖v - w‖ * M ^ m :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg w) hwM m) (norm_nonneg _)
    refine (add_le_add h1 h2).trans_eq ?_
    cases m with
    | zero =>
      simp
    | succ k =>
      simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
      have hpow : M * M ^ k = M ^ (k + 1) := (pow_succ' M k).symm
      calc
        M * (((k : ℝ) + 1) * M ^ k * ‖v - w‖) + ‖v - w‖ * M ^ (k + 1)
            = ((k : ℝ) + 1) * (M * M ^ k) * ‖v - w‖ + M ^ (k + 1) * ‖v - w‖ := by ring
        _ = ((k : ℝ) + 1) * M ^ (k + 1) * ‖v - w‖ + M ^ (k + 1) * ‖v - w‖ := by rw [hpow]
        _ = ((k : ℝ) + 1 + 1) * M ^ (k + 1) * ‖v - w‖ := by ring

end TensorPow

/-! ### 4. Flattened Tensor Powers on `Fin`-Indexed Euclidean Spaces -/

section TensorPowVec

variable {𝕜 : Type*} [RCLike 𝕜]

/-- The flattened `r`-fold Euclidean tensor power of `v : EuclideanSpace 𝕜 (Fin N)` in
`EuclideanSpace 𝕜 (Fin (N ^ r))` via `finFunctionFinEquiv.symm`. -/
def tensorPowVec (N r : ℕ) (v : EuclideanSpace 𝕜 (Fin N)) : EuclideanSpace 𝕜 (Fin (N ^ r)) :=
  WithLp.toLp 2 fun k ↦ ∏ j : Fin r, v (finFunctionFinEquiv.symm k j)

/-- Definitional unfolding of `EuclideanSpace.tensorPowVec`. -/
theorem tensorPowVec_def (N r : ℕ) (v : EuclideanSpace 𝕜 (Fin N)) :
    tensorPowVec N r v = WithLp.toLp 2 fun k ↦ ∏ j : Fin r, v (finFunctionFinEquiv.symm k j) := by
  rfl

/-- Coordinate evaluation of `EuclideanSpace.tensorPowVec`. -/
@[simp]
theorem tensorPowVec_apply (N r : ℕ) (v : EuclideanSpace 𝕜 (Fin N)) (k : Fin (N ^ r)) :
    tensorPowVec N r v k = ∏ j : Fin r, v (finFunctionFinEquiv.symm k j) := by
  rfl

private lemma tensorPowVec_eq_piLpCongrLeft (N r : ℕ) (v : EuclideanSpace 𝕜 (Fin N)) :
    tensorPowVec N r v =
      LinearIsometryEquiv.piLpCongrLeft 2 𝕜 𝕜 finFunctionFinEquiv (tensorPow r v) := by
  ext k
  simp [tensorPowVec_apply]

/-- The flattened zeroth tensor power is the all-ones vector in `EuclideanSpace 𝕜 (Fin (N ^ 0))`.
-/
theorem tensorPowVec_zero (N : ℕ) (v : EuclideanSpace 𝕜 (Fin N)) :
    tensorPowVec N 0 v = WithLp.toLp 2 fun _ : Fin (N ^ 0) ↦ (1 : 𝕜) := by
  ext k
  simp

/-- Homogeneous scaling of `EuclideanSpace.tensorPowVec` of degree `r`. -/
theorem tensorPowVec_smul (N r : ℕ) (c : 𝕜) (v : EuclideanSpace 𝕜 (Fin N)) :
    tensorPowVec N r (c • v) = c ^ r • tensorPowVec N r v := by
  rw [tensorPowVec_eq_piLpCongrLeft, tensorPowVec_eq_piLpCongrLeft, tensorPow_smul, map_smul]

/-- Inner product of two flattened `r`-fold Euclidean tensor powers equals the `r`-th power of the
inner product. -/
theorem inner_tensorPowVec (N r : ℕ) (v w : EuclideanSpace 𝕜 (Fin N)) :
    ⟪tensorPowVec N r v, tensorPowVec N r w⟫_𝕜 = (⟪v, w⟫_𝕜) ^ r := by
  rw [tensorPowVec_eq_piLpCongrLeft, tensorPowVec_eq_piLpCongrLeft,
    LinearIsometryEquiv.inner_map_map, inner_tensorPow]

/-- Euclidean norm of the flattened `r`-fold tensor power `‖tensorPowVec N r v‖ = ‖v‖^r`. -/
theorem norm_tensorPowVec (N r : ℕ) (v : EuclideanSpace 𝕜 (Fin N)) :
    ‖tensorPowVec N r v‖ = ‖v‖ ^ r := by
  rw [tensorPowVec_eq_piLpCongrLeft, LinearIsometryEquiv.norm_map, norm_tensorPow]

/-- Telescoping Lipschitz bound on bounded balls for `EuclideanSpace.tensorPowVec N r`:
`‖tensorPowVec N r v - tensorPowVec N r w‖ ≤ r * (max ‖v‖ ‖w‖) ^ (r - 1) * ‖v - w‖`. -/
theorem norm_tensorPowVec_sub_le (N r : ℕ) (v w : EuclideanSpace 𝕜 (Fin N)) :
    ‖tensorPowVec N r v - tensorPowVec N r w‖ ≤
      (r : ℝ) * (max ‖v‖ ‖w‖) ^ (r - 1) * ‖v - w‖ := by
  rw [tensorPowVec_eq_piLpCongrLeft, tensorPowVec_eq_piLpCongrLeft, ← map_sub,
    LinearIsometryEquiv.norm_map]
  exact norm_tensorPow_sub_le r v w

/-- Continuity of `EuclideanSpace.tensorPowVec N r`. -/
theorem continuous_tensorPowVec (N r : ℕ) :
    Continuous (tensorPowVec N r : EuclideanSpace 𝕜 (Fin N) → EuclideanSpace 𝕜 (Fin (N ^ r))) := by
  have h :
      (tensorPowVec N r : EuclideanSpace 𝕜 (Fin N) → EuclideanSpace 𝕜 (Fin (N ^ r))) =
        LinearIsometryEquiv.piLpCongrLeft 2 𝕜 𝕜 finFunctionFinEquiv ∘ tensorPow r := by
    ext v k
    simp [tensorPowVec_apply]
  rw [h]
  exact (LinearIsometryEquiv.piLpCongrLeft 2 𝕜 𝕜 finFunctionFinEquiv).continuous.comp
    (continuous_tensorPow r)

/-- Measurability of `EuclideanSpace.tensorPowVec N r`. -/
theorem measurable_tensorPowVec (N r : ℕ) [MeasurableSpace 𝕜] [MeasurableMul₂ 𝕜] :
    Measurable (tensorPowVec N r : EuclideanSpace 𝕜 (Fin N) → EuclideanSpace 𝕜 (Fin (N ^ r))) := by
  have h :
      (tensorPowVec N r : EuclideanSpace 𝕜 (Fin N) → EuclideanSpace 𝕜 (Fin (N ^ r))) =
        LinearIsometryEquiv.piLpCongrLeft 2 𝕜 𝕜 finFunctionFinEquiv ∘ tensorPow r := by
    ext v k
    simp [tensorPowVec_apply]
  rw [h]
  exact (measurable_piLpCongrLeft finFunctionFinEquiv).comp (measurable_tensorPow r)

end TensorPowVec

/-! ### 5. Concrete Non-Degenerate Witnesses -/

section Witnesses

/-- Concrete `ℝ² × ℝ²` witness showing exact multiplicativity of the inner product under
`EuclideanSpace.outerProdVec`. -/
theorem inner_outerProdVec_fin2_fin2 :
    let x₁ : EuclideanSpace ℝ (Fin 2) := !₂[1, 2]
    let x₂ : EuclideanSpace ℝ (Fin 2) := !₂[3, 4]
    let y₁ : EuclideanSpace ℝ (Fin 2) := !₂[2, -1]
    let y₂ : EuclideanSpace ℝ (Fin 2) := !₂[5, 1]
    ⟪outerProdVec x₁ y₁, outerProdVec x₂ y₂⟫_ℝ = 99 := by
  dsimp only
  rw [inner_outerProdVec]
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_two]
  norm_num

/-- Concrete `ℝ²` witness showing exact cubic power of the inner product for
`EuclideanSpace.tensorPowVec 2 3`. -/
theorem inner_tensorPowVec_fin2_three :
    let v : EuclideanSpace ℝ (Fin 2) := !₂[1, 2]
    let w : EuclideanSpace ℝ (Fin 2) := !₂[2, 1]
    ⟪tensorPowVec 2 3 v, tensorPowVec 2 3 w⟫_ℝ = 64 := by
  dsimp only
  rw [inner_tensorPowVec]
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_two]
  norm_num

/-- Non-degeneracy witness: there exist vectors `v, w : EuclideanSpace ℝ (Fin 2)` whose third
flattened tensor powers are distinct with strictly positive Euclidean distance. -/
theorem exists_tensorPowVec_ne_and_norm_sub_pos :
    ∃ v w : EuclideanSpace ℝ (Fin 2),
      tensorPowVec 2 3 v ≠ tensorPowVec 2 3 w ∧
        0 < ‖tensorPowVec 2 3 v - tensorPowVec 2 3 w‖ := by
  refine ⟨!₂[1, 2], !₂[2, 1], ?_, ?_⟩
  · intro h
    have hinner :
        ⟪tensorPowVec 2 3 !₂[(1 : ℝ), 2], tensorPowVec 2 3 !₂[(1 : ℝ), 2]⟫_ℝ =
          ⟪tensorPowVec 2 3 !₂[(1 : ℝ), 2], tensorPowVec 2 3 !₂[(2 : ℝ), 1]⟫_ℝ := by
      rw [h]
    rw [inner_tensorPowVec, inner_tensorPowVec] at hinner
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_two] at hinner
    norm_num at hinner
  · rw [norm_sub_pos_iff]
    intro h
    have hinner :
        ⟪tensorPowVec 2 3 !₂[(1 : ℝ), 2], tensorPowVec 2 3 !₂[(1 : ℝ), 2]⟫_ℝ =
          ⟪tensorPowVec 2 3 !₂[(1 : ℝ), 2], tensorPowVec 2 3 !₂[(2 : ℝ), 1]⟫_ℝ := by
      rw [h]
    rw [inner_tensorPowVec, inner_tensorPowVec] at hinner
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_two] at hinner
    norm_num at hinner

end Witnesses

end EuclideanSpace
