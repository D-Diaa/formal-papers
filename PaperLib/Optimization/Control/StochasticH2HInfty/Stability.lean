module

public import PaperLib.Optimization.Control.StochasticH2HInfty.Basic

import Mathlib.Analysis.Matrix.Order
import TauCeti.Analysis.Matrix.QuadraticBounds

/-!
# Infinite-Horizon Stochastic $H_2/H_\infty$ Control: ASMS, Observability, and $H_\infty$ Norm

Foundational definitions and theorems for mean-square asymptotic stability (ASMS), admissible linear
state-feedback control, exact stochastic observability, and the induced $l_\omega^2$ perturbation
operator norm on discrete-time stochastic linear time-invariant (SDLTI) systems in Lean with
standard Lean axioms:

1. **ASMS and admissibility**: `Matrix.IsASMS`, `Matrix.IsAdmissibleCtrl`, and measure-theoretic
   equivalence `Matrix.isASMS_iff_tendsto_integral`.
2. **Exact observability**: `Matrix.IsExactObservable`, measure-theoretic characterization
   `Matrix.isExactObservable_iff_ae_eq_zero`, and full-rank state-cost observability
   `Matrix.isExactObservable_of_posDef_transpose_mul_self` ($C^\top C > 0$).
3. **Stochastic Lyapunov equivalence**: `Matrix.isASMS_iff_exists_posDef_lyapunov`.
4. **Perturbation operator norm**: `Matrix.perturbationOutEnergySq`, `Matrix.perturbationOpNorm`,
   `Matrix.PerturbationNormLt`, and `Matrix.perturbationOpNorm_lt_of_perturbationNormLt`.

## Main declarations

- `Matrix.IsASMS`, `Matrix.IsAdmissibleCtrl`, `Matrix.isASMS_iff_tendsto_integral`.
- `Matrix.IsExactObservable`, `Matrix.isExactObservable_iff_ae_eq_zero`,
  `Matrix.isExactObservable_of_posDef_transpose_mul_self`.
- `Matrix.isASMS_iff_exists_posDef_lyapunov`.
- `Matrix.perturbationOutEnergySq`, `Matrix.perturbationOpNorm`, `Matrix.PerturbationNormLt`,
  `Matrix.perturbationOpNorm_lt_of_perturbationNormLt`.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped Topology Matrix ENNReal

namespace Matrix

section PrivateHelpers

private lemma posSemidef_of_isSymm_of_forall_nonneg {n : Type*} [Fintype n]
    {S : Matrix n n ℝ} (hS : S.IsSymm) (h : ∀ x : n → ℝ, 0 ≤ x ⬝ᵥ (S *ᵥ x)) :
    S.PosSemidef :=
  PosSemidef.of_dotProduct_mulVec_nonneg (isHermitian_iff_isSymm.mpr hS) fun x ↦ by
    simpa using h x

private lemma posSemidef_quad_nonneg {m : Type*} [Fintype m] {S : Matrix m m ℝ}
    (hS : S.PosSemidef) (v : m → ℝ) : 0 ≤ v ⬝ᵥ (S *ᵥ v) := by
  simpa only [star_trivial] using hS.dotProduct_mulVec_nonneg v

private lemma posDef_quad_pos {m : Type*} [Fintype m] {S : Matrix m m ℝ}
    (hS : S.PosDef) {v : m → ℝ} (hv : v ≠ 0) : 0 < v ⬝ᵥ (S *ᵥ v) := by
  simpa only [star_trivial] using hS.dotProduct_mulVec_pos hv

private lemma dotProduct_mulVec_self_eq {n p : Type*} [Fintype n] [Fintype p]
    (C : Matrix p n ℝ) (x : n → ℝ) :
    (C *ᵥ x) ⬝ᵥ (C *ᵥ x) = x ⬝ᵥ ((Cᵀ * C) *ᵥ x) := by
  rw [← mulVec_mulVec, dotProduct_mulVec x Cᵀ (C *ᵥ x), vecMul_transpose]

private lemma memLp_finset_sum_const_mul {Ω ι : Type*} [MeasurableSpace Ω] (s : Finset ι)
    {μ : Measure Ω} (c : ι → ℝ) {f : ι → Ω → ℝ} (hf : ∀ j ∈ s, MemLp (f j) 2 μ) :
    MemLp (fun a ↦ ∑ j ∈ s, c j * f j a) 2 μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    simp_rw [Finset.sum_insert hj]
    exact ((hf j (Finset.mem_insert_self j s)).const_mul (c j)).add
      (ih fun k hk ↦ hf k (Finset.mem_insert_of_mem hk))

private lemma integrable_closedLoopOutSq {Ω n m₁ m₂ p : Type*} [MeasurableSpace Ω]
    [Fintype n] [Fintype m₁] [Fintype m₂] [Fintype p]
    {A₁ A₂ : Matrix n n ℝ} {B₁ : Matrix n m₁ ℝ} {C₁ C₂ : Matrix n m₂ ℝ}
    (C : Matrix p n ℝ) (K₂ : Matrix m₁ n ℝ) {μ : Measure Ω} {ω : ℕ → Ω → ℝ}
    (hω : IsIndependentWhiteNoise μ ω) {v : ℕ → Ω → m₂ → ℝ} (hv : IsL2Process μ ω v)
    (k : ℕ) :
    let x := closedLoopDistTraj A₁ A₂ B₁ C₁ C₂ ω K₂ 0 v
    Integrable (fun a ↦
      (C *ᵥ x k a) ⬝ᵥ (C *ᵥ x k a) + (K₂ *ᵥ x k a) ⬝ᵥ (K₂ *ᵥ x k a)) μ := by
  intro x
  have hx_lp := memLp_closedLoopDistTraj A₁ A₂ B₁ C₁ C₂ hω K₂ 0 hv.1 hv.2.1 k
  have hCx : ∀ i : p, MemLp (fun a ↦ (C *ᵥ x k a) i) 2 μ := fun i ↦ by
    simp_rw [Matrix.mulVec, dotProduct]
    exact memLp_finset_sum_const_mul Finset.univ (fun j ↦ C i j) fun j _ ↦ hx_lp j
  have hKx : ∀ i : m₁, MemLp (fun a ↦ (K₂ *ᵥ x k a) i) 2 μ := fun i ↦ by
    simp_rw [Matrix.mulVec, dotProduct]
    exact memLp_finset_sum_const_mul Finset.univ (fun j ↦ K₂ i j) fun j _ ↦ hx_lp j
  have h1 : Integrable (fun a ↦ (C *ᵥ x k a) ⬝ᵥ (C *ᵥ x k a)) μ := by
    simp_rw [dotProduct]
    exact integrable_finsetSum Finset.univ fun i _ ↦ (hCx i).integrable_mul (hCx i)
  have h2 : Integrable (fun a ↦ (K₂ *ᵥ x k a) ⬝ᵥ (K₂ *ᵥ x k a)) μ := by
    simp_rw [dotProduct]
    exact integrable_finsetSum Finset.univ fun i _ ↦ (hKx i).integrable_mul (hKx i)
  exact h1.add h2

private lemma exists_quadratic_bounds_of_posDef {n : Type*} [Fintype n]
    {P : Matrix n n ℝ} (hP : P.PosDef) :
    ∃ μmin μmax : ℝ, 0 < μmin ∧ 0 < μmax ∧
      ∀ x : n → ℝ, μmin * (x ⬝ᵥ x) ≤ x ⬝ᵥ (P *ᵥ x) ∧ x ⬝ᵥ (P *ᵥ x) ≤ μmax * (x ⬝ᵥ x) := by
  classical
  obtain ⟨μmin, μmax, hmin, hmax, hbds⟩ :=
    TauCeti.exists_uniform_quadratic_bounds (X := Unit) (fun _ ↦ P) continuous_const fun _ ↦ hP
  refine ⟨μmin, μmax, hmin, hmax, fun x ↦ ?_⟩
  have hnorm_sq : ‖(WithLp.toLp 2 x : EuclideanSpace ℝ n)‖ ^ 2 = x ⬝ᵥ x := by
    simpa [dotProduct, sq] using EuclideanSpace.real_norm_sq_eq (WithLp.toLp 2 x)
  simpa [hnorm_sq, Matrix.toQuadraticForm'_apply] using hbds () (WithLp.toLp 2 x)

private lemma dotProduct_single_add_single_mulVec {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n ℝ) (i j : n) :
    (Pi.single i (1 : ℝ) + Pi.single j 1) ⬝ᵥ (M *ᵥ (Pi.single i (1 : ℝ) + Pi.single j 1)) =
      M i i + M i j + M j i + M j j := by
  simp only [mulVec_add, mulVec_single, MulOpposite.op_one, one_smul, dotProduct_add,
    add_dotProduct, single_dotProduct, one_mul, col_apply]
  ring

end PrivateHelpers

/-! ### Exact observability and perturbation operator norm -/

section ObservabilityAndPerturbation

variable {n m₁ m₂ p : Type*} [Fintype n]

/-- **Exact observability** of the stochastic output pair `(A₁, A₂; C)`:
whenever $y_k = C x_k = 0$ almost surely for all $k \in \mathbb{N}$ along
$x_{k+1} = A_1 x_k + A_2 x_k \omega_k$, the initial state satisfies $x_0 = 0$. -/
def IsExactObservable [Fintype p] (A₁ A₂ : Matrix n n ℝ) (C : Matrix p n ℝ) : Prop :=
  ∀ x₀ : n → ℝ,
    (∀ k : ℕ, x₀ ⬝ᵥ ((stochLyapunovMap A₁ A₂)^[k] (Cᵀ * C) *ᵥ x₀) = 0) → x₀ = 0

/-- Definitional formula for `Matrix.IsExactObservable`. -/
theorem isExactObservable_def [Fintype p] (A₁ A₂ : Matrix n n ℝ) (C : Matrix p n ℝ) :
    IsExactObservable A₁ A₂ C = ∀ x₀ : n → ℝ,
      (∀ k : ℕ, x₀ ⬝ᵥ ((stochLyapunovMap A₁ A₂)^[k] (Cᵀ * C) *ᵥ x₀) = 0) → x₀ = 0 := rfl

/-- Measure-theoretic equivalence of `Matrix.IsExactObservable` with $y_k = C x_k \equiv 0$ a.s. -/
theorem isExactObservable_iff_ae_eq_zero [Fintype p] {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {ω : ℕ → Ω → ℝ} (hω : IsIndependentWhiteNoise μ ω)
    (A₁ A₂ : Matrix n n ℝ) (C : Matrix p n ℝ) :
    IsExactObservable A₁ A₂ C ↔
      ∀ x₀ : n → ℝ, (∀ k : ℕ, ∀ᵐ a ∂μ, C *ᵥ stochAutTrajectory A₁ A₂ ω x₀ k a = 0) → x₀ = 0 := by
  have := hω.1
  refine forall_congr' fun x₀ ↦ imp_congr (forall_congr' fun k ↦ ?_) Iff.rfl
  let xk := stochAutTrajectory A₁ A₂ ω x₀ k
  have hxk_lp : ∀ j, MemLp (fun a ↦ xk a j) 2 μ := by
    intro j
    have hmem := memLp_stochStateTrajectory A₁ A₂
      (0 : Matrix n Empty ℝ) (0 : Matrix n Empty ℝ) (0 : Matrix n Empty ℝ) hω x₀
      (isNoiseNonAnticipative_const ω 0) (isNoiseNonAnticipative_const ω 0)
      (fun _ _ ↦ MemLp.zero) (fun _ _ ↦ MemLp.zero) k j
    exact hmem.ae_eq (ae_of_all μ fun a ↦ (congrFun (congrFun (congrFun
      (stochAutTrajectory_eq_stochStateTrajectory (m₁ := Empty) (m₂ := Empty)
        A₁ A₂ 0 0 0 ω x₀) k) a) j).symm)
  have hy_lp : ∀ i : p, MemLp (fun a ↦ (C *ᵥ xk a) i) 2 μ := fun i ↦
    memLp_finset_sum_const_mul Finset.univ (fun j ↦ C i j) fun j _ ↦ hxk_lp j
  have hy_int : Integrable (fun a ↦ (C *ᵥ xk a) ⬝ᵥ (C *ᵥ xk a)) μ := by
    simp_rw [dotProduct]
    exact integrable_finsetSum Finset.univ fun i _ ↦ (hy_lp i).integrable_mul (hy_lp i)
  have hmom : ∫ a, (C *ᵥ xk a) ⬝ᵥ (C *ᵥ xk a) ∂μ =
      x₀ ⬝ᵥ ((stochLyapunovMap A₁ A₂)^[k] (Cᵀ * C) *ᵥ x₀) := by
    have hpt : (fun a ↦ (C *ᵥ xk a) ⬝ᵥ (C *ᵥ xk a)) =
        fun a ↦ xk a ⬝ᵥ ((Cᵀ * C) *ᵥ xk a) := by
      ext a; exact dotProduct_mulVec_self_eq C (xk a)
    rw [hpt]
    exact integral_dotProduct_mulVec_stochAutTrajectory A₁ A₂ hω x₀ (Cᵀ * C) k
  rw [← hmom, integral_eq_zero_iff_of_nonneg
    (fun a ↦ show 0 ≤ (C *ᵥ xk a) ⬝ᵥ (C *ᵥ xk a) from
      Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _) hy_int]
  refine ⟨fun hae ↦ ?_, fun hae ↦ ?_⟩
  · filter_upwards [hae] with a ha
    change (C *ᵥ xk a) ⬝ᵥ (C *ᵥ xk a) = 0 at ha
    ext i
    exact mul_self_eq_zero.mp (le_antisymm
      (ha ▸ Finset.single_le_sum (f := fun j ↦ (C *ᵥ xk a) j * (C *ᵥ xk a) j)
        (fun j _ ↦ mul_self_nonneg _) (Finset.mem_univ i))
      (mul_self_nonneg _))
  · filter_upwards [hae] with a ha
    change C *ᵥ xk a = 0 at ha
    change (C *ᵥ xk a) ⬝ᵥ (C *ᵥ xk a) = 0
    rw [ha, dotProduct_zero]

/-- If $C^\top C > 0$, then `(A₁, A₂; C)` is automatically exactly observable. -/
theorem isExactObservable_of_posDef_transpose_mul_self [Fintype p]
    (A₁ A₂ : Matrix n n ℝ) {C : Matrix p n ℝ} (hC : (Cᵀ * C).PosDef) :
    IsExactObservable A₁ A₂ C := by
  intro x₀ hx
  have h0 := hx 0
  simp only [Function.iterate_zero, id_eq] at h0
  by_contra hx0
  exact (posDef_quad_pos hC hx0).ne' h0

/-- Squared $l_\omega^2$ output energy $\sum_{k=0}^\infty \mathbb{E}[\|C x_k\|^2 + \|K_2 x_k\|^2]
\in [0, \infty]$ of the perturbation operator $\mathcal{L}(v)$ from zero initial state $x_0 = 0$. -/
noncomputable def perturbationOutEnergySq [Fintype m₁] [Fintype m₂] [Fintype p]
    (A₁ A₂ : Matrix n n ℝ) (B₁ : Matrix n m₁ ℝ) (C₁ C₂ : Matrix n m₂ ℝ)
    (C : Matrix p n ℝ) {Ω : Type*} [MeasurableSpace Ω] (ω : ℕ → Ω → ℝ)
    (K₂ : Matrix m₁ n ℝ) (μ : Measure Ω) (v : ℕ → Ω → m₂ → ℝ) : ℝ≥0∞ :=
  let x := closedLoopDistTraj A₁ A₂ B₁ C₁ C₂ ω K₂ 0 v
  ∑' k : ℕ, ∫⁻ a, ENNReal.ofReal
    ((C *ᵥ x k a) ⬝ᵥ (C *ᵥ x k a) + (K₂ *ᵥ x k a) ⬝ᵥ (K₂ *ᵥ x k a)) ∂μ

/-- Definitional formula for `Matrix.perturbationOutEnergySq`. -/
theorem perturbationOutEnergySq_def [Fintype m₁] [Fintype m₂] [Fintype p]
    (A₁ A₂ : Matrix n n ℝ) (B₁ : Matrix n m₁ ℝ) (C₁ C₂ : Matrix n m₂ ℝ)
    (C : Matrix p n ℝ) {Ω : Type*} [MeasurableSpace Ω] (ω : ℕ → Ω → ℝ)
    (K₂ : Matrix m₁ n ℝ) (μ : Measure Ω) (v : ℕ → Ω → m₂ → ℝ) :
    perturbationOutEnergySq A₁ A₂ B₁ C₁ C₂ C ω K₂ μ v =
      let x := closedLoopDistTraj A₁ A₂ B₁ C₁ C₂ ω K₂ 0 v
      ∑' k : ℕ, ∫⁻ a, ENNReal.ofReal
        ((C *ᵥ x k a) ⬝ᵥ (C *ᵥ x k a) + (K₂ *ᵥ x k a) ⬝ᵥ (K₂ *ᵥ x k a)) ∂μ := rfl

/-- Non-negativity of `Matrix.perturbationOutEnergySq`. -/
theorem perturbationOutEnergySq_nonneg [Fintype m₁] [Fintype m₂] [Fintype p]
    (A₁ A₂ : Matrix n n ℝ) (B₁ : Matrix n m₁ ℝ) (C₁ C₂ : Matrix n m₂ ℝ)
    (C : Matrix p n ℝ) {Ω : Type*} [MeasurableSpace Ω] (ω : ℕ → Ω → ℝ)
    (K₂ : Matrix m₁ n ℝ) (μ : Measure Ω) (v : ℕ → Ω → m₂ → ℝ) :
    0 ≤ perturbationOutEnergySq A₁ A₂ B₁ C₁ C₂ C ω K₂ μ v :=
  zero_le

/-- For an $l_\omega^2$ disturbance under independent normalized white noise,
`perturbationOutEnergySq` agrees termwise with the `ENNReal.ofReal` series of stage expectations. -/
theorem perturbationOutEnergySq_eq_tsum_ofReal [Fintype m₁] [Fintype m₂] [Fintype p]
    {A₁ A₂ : Matrix n n ℝ} {B₁ : Matrix n m₁ ℝ} {C₁ C₂ : Matrix n m₂ ℝ}
    {C : Matrix p n ℝ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {ω : ℕ → Ω → ℝ}
    (hω : IsIndependentWhiteNoise μ ω) {K₂ : Matrix m₁ n ℝ}
    {v : ℕ → Ω → m₂ → ℝ} (hv : IsL2Process μ ω v) :
    perturbationOutEnergySq A₁ A₂ B₁ C₁ C₂ C ω K₂ μ v =
      let x := closedLoopDistTraj A₁ A₂ B₁ C₁ C₂ ω K₂ 0 v
      ∑' k : ℕ, ENNReal.ofReal
        (∫ a, (C *ᵥ x k a) ⬝ᵥ (C *ᵥ x k a) + (K₂ *ᵥ x k a) ⬝ᵥ (K₂ *ᵥ x k a) ∂μ) := by
  rw [perturbationOutEnergySq_def]
  refine tsum_congr fun k ↦ ?_
  exact (ofReal_integral_eq_lintegral_ofReal
    (integrable_closedLoopOutSq C K₂ hω hv k)
    (ae_of_all μ fun _ ↦ add_nonneg
      (Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _)
      (Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _))).symm

/-- Equivalence between `perturbationOutEnergySq ≤ ENNReal.ofReal M` (`0 ≤ M`) and summability
together with the real-valued `tsum` bound. -/
theorem perturbationOutEnergySq_le_ofReal_iff [Fintype m₁] [Fintype m₂] [Fintype p]
    {A₁ A₂ : Matrix n n ℝ} {B₁ : Matrix n m₁ ℝ} {C₁ C₂ : Matrix n m₂ ℝ}
    {C : Matrix p n ℝ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {ω : ℕ → Ω → ℝ}
    (hω : IsIndependentWhiteNoise μ ω) {K₂ : Matrix m₁ n ℝ}
    {v : ℕ → Ω → m₂ → ℝ} (hv : IsL2Process μ ω v) {M : ℝ} (hM : 0 ≤ M) :
    let x := closedLoopDistTraj A₁ A₂ B₁ C₁ C₂ ω K₂ 0 v
    let g := fun k : ℕ ↦
      ∫ a, (C *ᵥ x k a) ⬝ᵥ (C *ᵥ x k a) + (K₂ *ᵥ x k a) ⬝ᵥ (K₂ *ᵥ x k a) ∂μ
    perturbationOutEnergySq A₁ A₂ B₁ C₁ C₂ C ω K₂ μ v ≤ ENNReal.ofReal M ↔
      Summable g ∧ (∑' k : ℕ, g k) ≤ M := by
  intro x g
  have hg_nn : ∀ k : ℕ, 0 ≤ g k := fun k ↦ integral_nonneg fun _ ↦ add_nonneg
    (Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _)
    (Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _)
  rw [perturbationOutEnergySq_eq_tsum_ofReal hω hv]
  constructor
  · intro hle
    have hpart : ∀ N : ℕ, ∑ k ∈ Finset.range N, g k ≤ M := fun N ↦ by
      have h1 : ENNReal.ofReal (∑ k ∈ Finset.range N, g k) ≤ ENNReal.ofReal M := by
        rw [ENNReal.ofReal_sum_of_nonneg (fun k _ ↦ hg_nn k)]
        exact (sum_le_tsum (Finset.range N)).trans hle
      exact (ENNReal.ofReal_le_ofReal_iff hM).mp h1
    have hsumm : Summable g := summable_of_sum_range_le hg_nn hpart
    exact ⟨hsumm, hsumm.tsum_le_of_sum_range_le hpart⟩
  · rintro ⟨hsumm, htsum⟩
    rw [← ENNReal.ofReal_tsum_of_nonneg hg_nn hsumm]
    exact ENNReal.ofReal_le_ofReal htsum

/-- Uniform finite partial-sum upper bounds (`0 ≤ M`) yield both summability of stage output
energies and `perturbationOutEnergySq ≤ ENNReal.ofReal M`. -/
theorem perturbationOutEnergySq_le_ofReal_of_sum_range_le [Fintype m₁] [Fintype m₂] [Fintype p]
    {A₁ A₂ : Matrix n n ℝ} {B₁ : Matrix n m₁ ℝ} {C₁ C₂ : Matrix n m₂ ℝ}
    {C : Matrix p n ℝ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {ω : ℕ → Ω → ℝ}
    (hω : IsIndependentWhiteNoise μ ω) {K₂ : Matrix m₁ n ℝ}
    {v : ℕ → Ω → m₂ → ℝ} (hv : IsL2Process μ ω v) {M : ℝ} (hM : 0 ≤ M)
    (hpart : ∀ N : ℕ,
      let x := closedLoopDistTraj A₁ A₂ B₁ C₁ C₂ ω K₂ 0 v
      (∑ k ∈ Finset.range N,
        ∫ a, (C *ᵥ x k a) ⬝ᵥ (C *ᵥ x k a) + (K₂ *ᵥ x k a) ⬝ᵥ (K₂ *ᵥ x k a) ∂μ) ≤ M) :
    let x := closedLoopDistTraj A₁ A₂ B₁ C₁ C₂ ω K₂ 0 v
    Summable (fun k : ℕ ↦
      ∫ a, (C *ᵥ x k a) ⬝ᵥ (C *ᵥ x k a) + (K₂ *ᵥ x k a) ⬝ᵥ (K₂ *ᵥ x k a) ∂μ) ∧
      perturbationOutEnergySq A₁ A₂ B₁ C₁ C₂ C ω K₂ μ v ≤ ENNReal.ofReal M := by
  have hg_nn : ∀ k : ℕ, 0 ≤
      ∫ a, (C *ᵥ closedLoopDistTraj A₁ A₂ B₁ C₁ C₂ ω K₂ 0 v k a) ⬝ᵥ
          (C *ᵥ closedLoopDistTraj A₁ A₂ B₁ C₁ C₂ ω K₂ 0 v k a) +
        (K₂ *ᵥ closedLoopDistTraj A₁ A₂ B₁ C₁ C₂ ω K₂ 0 v k a) ⬝ᵥ
          (K₂ *ᵥ closedLoopDistTraj A₁ A₂ B₁ C₁ C₂ ω K₂ 0 v k a) ∂μ := fun k ↦
    integral_nonneg fun _ ↦ add_nonneg
      (Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _)
      (Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _)
  have hsumm := summable_of_sum_range_le hg_nn hpart
  exact ⟨hsumm, (perturbationOutEnergySq_le_ofReal_iff hω hv hM).mpr
    ⟨hsumm, hsumm.tsum_le_of_sum_range_le hpart⟩⟩

/-- Induced $l_\omega^2$ operator norm $\|\mathcal{L}\| \in [0, \infty]$ of the perturbation
operator on `(Ω, μ, ω)` under linear feedback $u_k = K_2 x_k$. -/
noncomputable def perturbationOpNorm [Fintype m₁] [Fintype m₂] [Fintype p]
    (A₁ A₂ : Matrix n n ℝ) (B₁ : Matrix n m₁ ℝ) (C₁ C₂ : Matrix n m₂ ℝ)
    (C : Matrix p n ℝ) {Ω : Type*} [MeasurableSpace Ω] (ω : ℕ → Ω → ℝ)
    (K₂ : Matrix m₁ n ℝ) (μ : Measure Ω) : ℝ≥0∞ :=
  ⨆ (v : ℕ → Ω → m₂ → ℝ) (_ : IsL2Process μ ω v) (_ : l2ProcessNormSq μ v ≠ 0),
    (perturbationOutEnergySq A₁ A₂ B₁ C₁ C₂ C ω K₂ μ v) ^ (1 / 2 : ℝ) /
      (ENNReal.ofReal (l2ProcessNormSq μ v)) ^ (1 / 2 : ℝ)

/-- Definitional formula for `Matrix.perturbationOpNorm`. -/
theorem perturbationOpNorm_def [Fintype m₁] [Fintype m₂] [Fintype p]
    (A₁ A₂ : Matrix n n ℝ) (B₁ : Matrix n m₁ ℝ) (C₁ C₂ : Matrix n m₂ ℝ)
    (C : Matrix p n ℝ) {Ω : Type*} [MeasurableSpace Ω] (ω : ℕ → Ω → ℝ)
    (K₂ : Matrix m₁ n ℝ) (μ : Measure Ω) :
    perturbationOpNorm A₁ A₂ B₁ C₁ C₂ C ω K₂ μ =
      ⨆ (v : ℕ → Ω → m₂ → ℝ) (_ : IsL2Process μ ω v) (_ : l2ProcessNormSq μ v ≠ 0),
        (perturbationOutEnergySq A₁ A₂ B₁ C₁ C₂ C ω K₂ μ v) ^ (1 / 2 : ℝ) /
          (ENNReal.ofReal (l2ProcessNormSq μ v)) ^ (1 / 2 : ℝ) := rfl

end ObservabilityAndPerturbation

section PerturbationNorm

/-- Strict disturbance attenuation condition $\|\mathcal{L}\| < \gamma$: there exists a strict
contraction factor $\eta \in [0, \gamma)$ such that for every white-noise probability space in
universe `u` and every $v \in l_\omega^2$, the output energy series from $x_0 = 0$ is summable
and bounded by $\eta^2 \|v\|_{l_\omega^2}^2$. -/
def PerturbationNormLt.{u₁, u₂, u₃, u₄, u}
    {n : Type u₁} {m₁ : Type u₂} {m₂ : Type u₃} {p : Type u₄}
    [Fintype n] [Fintype m₁] [Fintype m₂] [Fintype p]
    (A₁ A₂ : Matrix n n ℝ) (B₁ : Matrix n m₁ ℝ) (C₁ C₂ : Matrix n m₂ ℝ)
    (C : Matrix p n ℝ) (K₂ : Matrix m₁ n ℝ) (γ : ℝ) : Prop :=
  ∃ η ∈ Set.Ico (0 : ℝ) γ,
    ∀ {Ω : Type u} [MeasurableSpace Ω] (μ : Measure Ω) (ω : ℕ → Ω → ℝ),
      IsIndependentWhiteNoise μ ω →
      ∀ v : ℕ → Ω → m₂ → ℝ, IsL2Process μ ω v →
        let x := closedLoopDistTraj A₁ A₂ B₁ C₁ C₂ ω K₂ 0 v
        Summable (fun k : ℕ ↦
          ∫ a, (C *ᵥ x k a) ⬝ᵥ (C *ᵥ x k a) + (K₂ *ᵥ x k a) ⬝ᵥ (K₂ *ᵥ x k a) ∂μ) ∧
        perturbationOutEnergySq A₁ A₂ B₁ C₁ C₂ C ω K₂ μ v ≤
          ENNReal.ofReal (η ^ 2 * l2ProcessNormSq μ v)

/-- Definitional formula for `Matrix.PerturbationNormLt`. -/
theorem perturbationNormLt_def.{u₁, u₂, u₃, u₄, u}
    {n : Type u₁} {m₁ : Type u₂} {m₂ : Type u₃} {p : Type u₄}
    [Fintype n] [Fintype m₁] [Fintype m₂] [Fintype p]
    (A₁ A₂ : Matrix n n ℝ) (B₁ : Matrix n m₁ ℝ) (C₁ C₂ : Matrix n m₂ ℝ)
    (C : Matrix p n ℝ) (K₂ : Matrix m₁ n ℝ) (γ : ℝ) :
    PerturbationNormLt.{u₁, u₂, u₃, u₄, u} A₁ A₂ B₁ C₁ C₂ C K₂ γ =
      ∃ η ∈ Set.Ico (0 : ℝ) γ,
        ∀ {Ω : Type u} [MeasurableSpace Ω] (μ : Measure Ω) (ω : ℕ → Ω → ℝ),
          IsIndependentWhiteNoise μ ω →
          ∀ v : ℕ → Ω → m₂ → ℝ, IsL2Process μ ω v →
            let x := closedLoopDistTraj A₁ A₂ B₁ C₁ C₂ ω K₂ 0 v
            Summable (fun k : ℕ ↦
              ∫ a, (C *ᵥ x k a) ⬝ᵥ (C *ᵥ x k a) + (K₂ *ᵥ x k a) ⬝ᵥ (K₂ *ᵥ x k a) ∂μ) ∧
            perturbationOutEnergySq A₁ A₂ B₁ C₁ C₂ C ω K₂ μ v ≤
              ENNReal.ofReal (η ^ 2 * l2ProcessNormSq μ v) := rfl

/-- Whenever `PerturbationNormLt A₁ A₂ B₁ C₁ C₂ C K₂ γ` holds, the operator norm
`perturbationOpNorm A₁ A₂ B₁ C₁ C₂ C ω K₂ μ` is strictly less than `ENNReal.ofReal γ` on every
white-noise probability space in universe `u`. -/
theorem perturbationOpNorm_lt_of_perturbationNormLt.{u₁, u₂, u₃, u₄, u}
    {n : Type u₁} {m₁ : Type u₂} {m₂ : Type u₃} {p : Type u₄}
    [Fintype n] [Fintype m₁] [Fintype m₂] [Fintype p]
    {A₁ A₂ : Matrix n n ℝ} {B₁ : Matrix n m₁ ℝ} {C₁ C₂ : Matrix n m₂ ℝ}
    {C : Matrix p n ℝ} {K₂ : Matrix m₁ n ℝ} {γ : ℝ}
    (hlt : PerturbationNormLt.{u₁, u₂, u₃, u₄, u} A₁ A₂ B₁ C₁ C₂ C K₂ γ)
    {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} {ω : ℕ → Ω → ℝ}
    (hω : IsIndependentWhiteNoise μ ω) :
    perturbationOpNorm A₁ A₂ B₁ C₁ C₂ C ω K₂ μ < ENNReal.ofReal γ := by
  obtain ⟨η, ⟨hη0, hηγ⟩, hbound⟩ := hlt
  rw [perturbationOpNorm_def]
  refine lt_of_le_of_lt (iSup_le fun v ↦ iSup_le fun hv ↦ iSup_le fun _ ↦ ?_)
    ((ENNReal.ofReal_lt_ofReal_iff (lt_of_le_of_lt hη0 hηγ)).mpr hηγ)
  have hE_le : perturbationOutEnergySq A₁ A₂ B₁ C₁ C₂ C ω K₂ μ v ≤
      ENNReal.ofReal η ^ 2 * ENNReal.ofReal (l2ProcessNormSq μ v) := by
    rw [← ENNReal.ofReal_pow hη0 2, ← ENNReal.ofReal_mul (sq_nonneg η)]
    exact (hbound μ ω hω v hv).2
  have hrpow :
      (perturbationOutEnergySq A₁ A₂ B₁ C₁ C₂ C ω K₂ μ v) ^ (1 / 2 : ℝ) ≤
        ENNReal.ofReal η * (ENNReal.ofReal (l2ProcessNormSq μ v)) ^ (1 / 2 : ℝ) := by
    calc (perturbationOutEnergySq A₁ A₂ B₁ C₁ C₂ C ω K₂ μ v) ^ (1 / 2 : ℝ)
        ≤ (ENNReal.ofReal η ^ 2 * ENNReal.ofReal (l2ProcessNormSq μ v)) ^ (1 / 2 : ℝ) :=
          ENNReal.rpow_le_rpow hE_le (by norm_num)
      _ = (ENNReal.ofReal η ^ 2) ^ (1 / 2 : ℝ) *
            (ENNReal.ofReal (l2ProcessNormSq μ v)) ^ (1 / 2 : ℝ) :=
          ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)
      _ = ENNReal.ofReal η * (ENNReal.ofReal (l2ProcessNormSq μ v)) ^ (1 / 2 : ℝ) := by
          rw [← ENNReal.rpow_natCast, show (1 / 2 : ℝ) = ((2 : ℕ) : ℝ)⁻¹ by norm_num,
            ENNReal.rpow_rpow_inv (by norm_num)]
  exact ENNReal.div_le_of_le_mul hrpow

end PerturbationNorm

/-! ### Mean-square asymptotic stability (ASMS) and Lyapunov characterization -/

section ASMSAndLyapunov

variable {n m₁ : Type*} [Fintype n] [DecidableEq n]

/-- **Mean-square asymptotic stability (ASMS)**: the autonomous SDLTI system
$x_{k+1} = A_1 x_k + A_2 x_k \omega_k$ is ASMS if $\lim_{k \to \infty} \mathbb{E}[x_k^\top x_k] = 0$
for every deterministic initial state $x_0 \in \mathbb{R}^n$. -/
def IsASMS (A₁ A₂ : Matrix n n ℝ) : Prop :=
  ∀ x₀ : n → ℝ, Tendsto (fun k : ℕ ↦ x₀ ⬝ᵥ ((stochLyapunovMap A₁ A₂)^[k] 1 *ᵥ x₀)) atTop (𝓝 0)

/-- Definitional formula for `Matrix.IsASMS`. -/
theorem isASMS_def (A₁ A₂ : Matrix n n ℝ) :
    IsASMS A₁ A₂ = ∀ x₀ : n → ℝ,
      Tendsto (fun k : ℕ ↦ x₀ ⬝ᵥ ((stochLyapunovMap A₁ A₂)^[k] 1 *ᵥ x₀)) atTop (𝓝 0) := rfl

/-- Measure-theoretic characterization of `Matrix.IsASMS` on any white-noise probability space. -/
theorem isASMS_iff_tendsto_integral {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {ω : ℕ → Ω → ℝ} (hω : IsIndependentWhiteNoise μ ω) (A₁ A₂ : Matrix n n ℝ) :
    IsASMS A₁ A₂ ↔
      ∀ x₀ : n → ℝ, Tendsto
        (fun k : ℕ ↦ ∫ a, stochAutTrajectory A₁ A₂ ω x₀ k a ⬝ᵥ
          stochAutTrajectory A₁ A₂ ω x₀ k a ∂μ)
        atTop (𝓝 0) := by
  refine forall_congr' fun x₀ ↦ ?_
  have heq : (fun k : ℕ ↦ ∫ a, stochAutTrajectory A₁ A₂ ω x₀ k a ⬝ᵥ
      stochAutTrajectory A₁ A₂ ω x₀ k a ∂μ) =
      fun k : ℕ ↦ x₀ ⬝ᵥ ((stochLyapunovMap A₁ A₂)^[k] 1 *ᵥ x₀) := by
    ext k
    simpa only [one_mulVec] using
      integral_dotProduct_mulVec_stochAutTrajectory A₁ A₂ hω x₀ 1 k
  rw [heq]

/-- **Admissible linear state-feedback policy**: `K₂ : Matrix m₁ n ℝ` is admissible for
`(A₁, A₂, B₁)` if the closed-loop SDLTI system `(A₁ + B₁ * K₂, A₂)` is ASMS. -/
def IsAdmissibleCtrl [Fintype m₁] (A₁ A₂ : Matrix n n ℝ) (B₁ : Matrix n m₁ ℝ)
    (K₂ : Matrix m₁ n ℝ) : Prop :=
  IsASMS (A₁ + B₁ * K₂) A₂

/-- Definitional formula for `Matrix.IsAdmissibleCtrl`. -/
theorem isAdmissibleCtrl_def [Fintype m₁] (A₁ A₂ : Matrix n n ℝ) (B₁ : Matrix n m₁ ℝ)
    (K₂ : Matrix m₁ n ℝ) :
    IsAdmissibleCtrl A₁ A₂ B₁ K₂ = IsASMS (A₁ + B₁ * K₂) A₂ := rfl

/-- Unfolding equivalence for `Matrix.IsAdmissibleCtrl`. -/
@[simp, grind =]
theorem isAdmissibleCtrl_iff [Fintype m₁] (A₁ A₂ : Matrix n n ℝ) (B₁ : Matrix n m₁ ℝ)
    (K₂ : Matrix m₁ n ℝ) :
    IsAdmissibleCtrl A₁ A₂ B₁ K₂ ↔ IsASMS (A₁ + B₁ * K₂) A₂ := Iff.rfl

/-- **Lyapunov characterization of ASMS**: an SDLTI system $x_{k+1} = A_1 x_k + A_2 x_k \omega_k$
is asymptotically stable in the mean square sense if and only if there exists $P > 0$ such that
$P - (A_1^\top P A_1 + A_2^\top P A_2) > 0$. -/
theorem isASMS_iff_exists_posDef_lyapunov (A₁ A₂ : Matrix n n ℝ) :
    IsASMS A₁ A₂ ↔
      ∃ P : Matrix n n ℝ, P.PosDef ∧ (P - stochLyapunovMap A₁ A₂ P).PosDef := by
  constructor
  · intro hasms
    refine posDef_lyapunov_of_tendsto_zero A₁ A₂ (tendsto_pi_nhds.mpr fun i ↦
      tendsto_pi_nhds.mpr fun j ↦ ?_)
    let Tk : ℕ → Matrix n n ℝ := fun k ↦ (stochLyapunovMap A₁ A₂)^[k] 1
    have hdiag : ∀ r : n, Tendsto (fun k ↦ Tk k r r) atTop (𝓝 0) := fun r ↦ by
      have h := hasms (Pi.single r 1)
      refine h.congr fun k ↦ ?_
      simp [Tk, dotProduct, Matrix.mulVec, Pi.single_apply]
    have hquad : Tendsto (fun k ↦ Tk k i i + 2 * Tk k i j + Tk k j j) atTop (𝓝 0) := by
      have h := hasms (Pi.single i 1 + Pi.single j 1)
      have hsymm : ∀ k, (stochLyapunovMap A₁ A₂)^[k] 1 j i =
          (stochLyapunovMap A₁ A₂)^[k] 1 i j := fun k ↦
        (isSymm_iterate_stochLyapunovMap A₁ A₂ isSymm_one k).apply i j
      refine h.congr fun k ↦ ?_
      dsimp [Tk]
      rw [dotProduct_single_add_single_mulVec, hsymm k]
      ring
    have hlim : Tendsto (fun k ↦
        ((Tk k i i + 2 * Tk k i j + Tk k j j) - Tk k i i - Tk k j j) / 2) atTop
        (𝓝 (((0 - 0 - 0) : ℝ) / 2)) :=
      ((hquad.sub (hdiag i)).sub (hdiag j)).div_const 2
    rw [show ((0 - 0 - 0 : ℝ) / 2) = 0 by norm_num] at hlim
    exact hlim.congr fun k ↦ by dsimp [Tk]; ring
  · rintro ⟨P, hP, hS⟩ x₀
    let S := P - stochLyapunovMap A₁ A₂ P
    obtain ⟨μP_min, μP_max, hPmin, hPmax, hPbds⟩ := exists_quadratic_bounds_of_posDef hP
    obtain ⟨μS_min, _, hSmin, _, hSbds⟩ := exists_quadratic_bounds_of_posDef hS
    let c : ℝ := min (μS_min / μP_max) 1
    have hc_pos : 0 < c := lt_min (div_pos hSmin hPmax) zero_lt_one
    have hc_le : c ≤ 1 := min_le_right _ _
    have h1mc_nonneg : 0 ≤ 1 - c := sub_nonneg.mpr hc_le
    have h1mc_lt : 1 - c < 1 := sub_lt_self 1 hc_pos
    have hstep_le : ∀ z : n → ℝ,
        z ⬝ᵥ (stochLyapunovMap A₁ A₂ P *ᵥ z) ≤ (1 - c) * (z ⬝ᵥ (P *ᵥ z)) := fun z ↦ by
      have hsub : z ⬝ᵥ (stochLyapunovMap A₁ A₂ P *ᵥ z) =
          z ⬝ᵥ (P *ᵥ z) - z ⬝ᵥ (S *ᵥ z) := by
        simp only [S, sub_mulVec, dotProduct_sub]; ring
      have hc1 : c * (z ⬝ᵥ (P *ᵥ z)) ≤ μS_min * (z ⬝ᵥ z) := by
        calc c * (z ⬝ᵥ (P *ᵥ z))
            ≤ (μS_min / μP_max) * (μP_max * (z ⬝ᵥ z)) :=
                mul_le_mul (min_le_left _ _) (hPbds z).2 (posSemidef_quad_nonneg hP.posSemidef z)
                  (by positivity)
          _ = μS_min * (z ⬝ᵥ z) := by field_simp
      linarith [(hSbds z).1]
    have hpow_le : ∀ k : ℕ,
        x₀ ⬝ᵥ ((stochLyapunovMap A₁ A₂)^[k] P *ᵥ x₀) ≤
          (1 - c) ^ k * (x₀ ⬝ᵥ (P *ᵥ x₀)) := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Function.iterate_succ_apply]
        have hstep_pos : ∀ z : n → ℝ,
            z ⬝ᵥ ((stochLyapunovMap A₁ A₂)^[k] (stochLyapunovMap A₁ A₂ P) *ᵥ z) ≤
              (1 - c) * (z ⬝ᵥ ((stochLyapunovMap A₁ A₂)^[k] P *ᵥ z)) := by
          clear ih x₀
          induction k with
          | zero => exact hstep_le
          | succ k ihk =>
            intro z
            simp only [Function.iterate_succ_apply', dotProduct_stochLyapunovMap_mulVec]
            have h1 := ihk (A₁ *ᵥ z)
            have h2 := ihk (A₂ *ᵥ z)
            linarith
        calc x₀ ⬝ᵥ ((stochLyapunovMap A₁ A₂)^[k] (stochLyapunovMap A₁ A₂ P) *ᵥ x₀)
            ≤ (1 - c) * (x₀ ⬝ᵥ ((stochLyapunovMap A₁ A₂)^[k] P *ᵥ x₀)) := hstep_pos x₀
          _ ≤ (1 - c) * ((1 - c) ^ k * (x₀ ⬝ᵥ (P *ᵥ x₀))) :=
              mul_le_mul_of_nonneg_left ih h1mc_nonneg
          _ = (1 - c) ^ (k + 1) * (x₀ ⬝ᵥ (P *ᵥ x₀)) := by ring
    have hdom : ((1 / μP_min) • P - 1).PosSemidef := by
      refine posSemidef_of_isSymm_of_forall_nonneg
        ((hP.isHermitian.isSymm.smul _).sub isSymm_one) fun z ↦ ?_
      rw [sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul,
        sub_nonneg]
      have hz : (z ⬝ᵥ z) * μP_min ≤ z ⬝ᵥ (P *ᵥ z) := by
        rw [mul_comm]; exact (hPbds z).1
      rw [← le_div_iff₀ hPmin] at hz
      simpa [div_eq_inv_mul] using hz
    have hlow : ∀ k : ℕ, 0 ≤ x₀ ⬝ᵥ ((stochLyapunovMap A₁ A₂)^[k] 1 *ᵥ x₀) := fun k ↦
      posSemidef_quad_nonneg (posSemidef_iterate_stochLyapunovMap A₁ A₂ PosDef.one.posSemidef k) x₀
    have hupp : ∀ k : ℕ,
        x₀ ⬝ᵥ ((stochLyapunovMap A₁ A₂)^[k] 1 *ᵥ x₀) ≤
          ((1 / μP_min) * (x₀ ⬝ᵥ (P *ᵥ x₀))) * (1 - c) ^ k := fun k ↦ by
      have hk := posSemidef_quad_nonneg (posSemidef_iterate_stochLyapunovMap_sub A₁ A₂ hdom k) x₀
      rw [iterate_stochLyapunovMap_smul, sub_mulVec, smul_mulVec, dotProduct_sub, dotProduct_smul,
        smul_eq_mul, sub_nonneg] at hk
      have hp := hpow_le k
      calc x₀ ⬝ᵥ ((stochLyapunovMap A₁ A₂)^[k] 1 *ᵥ x₀)
          ≤ (1 / μP_min) * (x₀ ⬝ᵥ ((stochLyapunovMap A₁ A₂)^[k] P *ᵥ x₀)) := hk
        _ ≤ (1 / μP_min) * ((1 - c) ^ k * (x₀ ⬝ᵥ (P *ᵥ x₀))) :=
            mul_le_mul_of_nonneg_left hp (by positivity)
        _ = ((1 / μP_min) * (x₀ ⬝ᵥ (P *ᵥ x₀))) * (1 - c) ^ k := by ring
    have hlim_rhs : Tendsto
        (fun k : ℕ ↦ ((1 / μP_min) * (x₀ ⬝ᵥ (P *ᵥ x₀))) * (1 - c) ^ k) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one h1mc_nonneg h1mc_lt).const_mul
        ((1 / μP_min) * (x₀ ⬝ᵥ (P *ᵥ x₀)))
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim_rhs hlow hupp

end ASMSAndLyapunov

end Matrix
