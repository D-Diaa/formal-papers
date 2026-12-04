module

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import PaperLib.Analysis.Spectral.JacobiOperator.Basic
public import PaperLib.Dynamics.Torus.KroneckerClosure

import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Analysis.InnerProductSpace.ContinuousFunctionalCalculus
import TauCeti.Analysis.Normed.Lp.Basic
import TauCeti.Analysis.Normed.Lp.Diagonal.Positive
import TauCeti.Analysis.Normed.Lp.Reindex

/-!
# Long-Range Quasi-Periodic Schrödinger Operators, Unitary Dynamics, and Position Moments

Foundations for bounded long-range quasi-periodic discrete Schrödinger operators on
$\ell^2(\mathbb{Z}; \mathbb{C})$ with exponentially decaying translation-invariant Hermitian
hopping kernels and continuous or real-analytic potentials on `UnitAddTorus d`: bounded operator
realization, self-adjointness, uniform phase-independent norm and spectral bounds, nearest-neighbor
reduction, unitary dynamics $\exp(-i t H)$, exponential spatial localization, summability and
uniform boundedness of $p$-th position moments, and Bessel unitarity lower bounds.

All results are proved under standard Lean axioms.

## Main declarations

- `PaperLib.UnitAddTorus.IsRealAnalytic`, `PaperLib.UnitAddTorus.IsRealAnalytic.continuous`,
  `PaperLib.UnitAddTorus.isRealAnalytic_const`, `PaperLib.UnitAddTorus.IsRealAnalytic.add`,
  `PaperLib.UnitAddTorus.IsRealAnalytic.smul`, `PaperLib.UnitAddTorus.cosPotential`,
  `PaperLib.UnitAddTorus.isRealAnalytic_cosPotential`,
  `PaperLib.UnitAddTorus.exists_ne_cosPotential`.
- `PaperLib.LongRangeSchrodinger.IsHoppingKernel`, `PaperLib.LongRangeSchrodinger.zeroKernel`,
  `PaperLib.LongRangeSchrodinger.discreteLaplacianKernel`,
  `PaperLib.LongRangeSchrodinger.sampledPotential`, `PaperLib.LongRangeSchrodinger.operator`,
  `PaperLib.LongRangeSchrodinger.summable_hopping_row`,
  `PaperLib.LongRangeSchrodinger.tsum_norm_hopping_row_le`,
  `PaperLib.LongRangeSchrodinger.summable_hopping_mul_lp`,
  `PaperLib.LongRangeSchrodinger.isSelfAdjoint_operator`,
  `PaperLib.LongRangeSchrodinger.exists_norm_operator_le`,
  `PaperLib.LongRangeSchrodinger.spectrum_real_operator_subset_Icc`,
  `PaperLib.LongRangeSchrodinger.exists_uniform_spectral_bound_operator`,
  `PaperLib.LongRangeSchrodinger.operator_discreteLaplacianKernel_apply`,
  `PaperLib.LongRangeSchrodinger.operator_discreteLaplacianKernel_eq_discreteSchrodinger`.
- `PaperLib.LongRangeSchrodinger.propagator`, `PaperLib.LongRangeSchrodinger.evolvedState`,
  `PaperLib.LongRangeSchrodinger.positionMoment`,
  `PaperLib.LongRangeSchrodinger.star_propagator`,
  `PaperLib.LongRangeSchrodinger.propagator_neg_mul`,
  `PaperLib.LongRangeSchrodinger.propagator_mul_neg`,
  `PaperLib.LongRangeSchrodinger.inner_propagator_apply`,
  `PaperLib.LongRangeSchrodinger.norm_propagator_apply`,
  `PaperLib.LongRangeSchrodinger.norm_inner_propagator_single_sq`,
  `PaperLib.LongRangeSchrodinger.norm_inner_evolvedState_single_sq`,
  `PaperLib.LongRangeSchrodinger.exists_norm_evolvedState_apply_le`,
  `PaperLib.LongRangeSchrodinger.summable_positionMoment_evolvedState`,
  `PaperLib.LongRangeSchrodinger.bddAbove_range_positionMoment_evolvedState`,
  `PaperLib.LongRangeSchrodinger.one_le_add_positionMoment_propagator_single_one_two`,
  `PaperLib.LongRangeSchrodinger.one_le_add_positionMoment_evolvedState_single_one_two`.

## References

- J. Bourgain and M. Goldstein, *On Nonperturbative Localization with Quasi-Periodic Potential*,
  The Annals of Mathematics **152** (2000), no. 3, 835, `doi:10.2307/2661356`.
- J. Bourgain and S. Jitomirskaya, *Continuity of the Lyapunov Exponent for Quasiperiodic
  Operators with Analytic Potential*, Journal of Statistical Physics **108** (2002), no. 5–6,
  1203–1218, `doi:10.1023/a:1019751801035`.
- J. M. Combes and L. Thomas, *Asymptotic behaviour of eigenfunctions for multiparticle
  Schrödinger operators*, Communications in Mathematical Physics **34** (1973), no. 4, 251–270,
  `doi:10.1007/bf01646473`.
-/

public section

noncomputable section

open scoped ENNReal InnerProductSpace

namespace PaperLib.UnitAddTorus

/-! ### Real-Analytic Potentials on `UnitAddTorus d` -/

/-- A function $V : \mathbb{T}^d \to \mathbb{R}$ on `UnitAddTorus d` is real-analytic if its lift
$V \circ \pi : \mathbb{R}^d \to \mathbb{R}$ along `UnitAddTorus.torusMk` is real-analytic on a
neighborhood of every point in $\mathbb{R}^d$. -/
def IsRealAnalytic {d : Type*} [Fintype d] (V : UnitAddTorus d → ℝ) : Prop :=
  AnalyticOnNhd ℝ (V ∘ _root_.UnitAddTorus.torusMk) Set.univ

theorem isRealAnalytic_def {d : Type*} [Fintype d] (V : UnitAddTorus d → ℝ) :
    IsRealAnalytic V = AnalyticOnNhd ℝ (V ∘ _root_.UnitAddTorus.torusMk) Set.univ := by rfl

@[grind =]
theorem isRealAnalytic_iff {d : Type*} [Fintype d] {V : UnitAddTorus d → ℝ} :
    IsRealAnalytic V ↔ AnalyticOnNhd ℝ (V ∘ _root_.UnitAddTorus.torusMk) Set.univ := by
  exact Iff.rfl

/-- Every real-analytic function on `UnitAddTorus d` is continuous. -/
theorem IsRealAnalytic.continuous {d : Type*} [Fintype d] {V : UnitAddTorus d → ℝ}
    (hV : IsRealAnalytic V) : Continuous V :=
  _root_.UnitAddTorus.isOpenQuotientMap_torusMk.isQuotientMap.continuous_iff.mpr
    (continuousOn_univ.mp (isRealAnalytic_iff.mp hV).continuousOn)

/-- Constant functions on `UnitAddTorus d` are real-analytic. -/
theorem isRealAnalytic_const {d : Type*} [Fintype d] (c : ℝ) :
    IsRealAnalytic (fun _ : UnitAddTorus d ↦ c) :=
  isRealAnalytic_iff.mpr analyticOnNhd_const

/-- Real-analytic functions on `UnitAddTorus d` are closed under pointwise addition. -/
theorem IsRealAnalytic.add {d : Type*} [Fintype d] {V W : UnitAddTorus d → ℝ}
    (hV : IsRealAnalytic V) (hW : IsRealAnalytic W) : IsRealAnalytic (V + W) := by
  rw [isRealAnalytic_iff] at hV hW ⊢
  exact AnalyticOnNhd.add hV hW

/-- Real-analytic functions on `UnitAddTorus d` are closed under real scalar multiplication. -/
theorem IsRealAnalytic.smul {d : Type*} [Fintype d] {V : UnitAddTorus d → ℝ}
    (c : ℝ) (hV : IsRealAnalytic V) : IsRealAnalytic (c • V) := by
  rw [isRealAnalytic_iff] at hV ⊢
  exact (analyticOnNhd_const (v := c)).smul hV

/-- The single-mode cosine potential $\theta \mapsto \mathrm{Re}(e^{2\pi i \theta_i}) =
\cos(2\pi \theta_i)$ along coordinate $i : d$ on `UnitAddTorus d`. -/
def cosPotential {d : Type*} (i : d) : UnitAddTorus d → ℝ :=
  fun θ ↦ (fourier (T := (1 : ℝ)) 1 (θ i)).re

theorem cosPotential_def {d : Type*} (i : d) :
    cosPotential i = fun θ ↦ (fourier (T := (1 : ℝ)) 1 (θ i)).re := by rfl

theorem cosPotential_apply {d : Type*} (i : d) (θ : UnitAddTorus d) :
    cosPotential i θ = (fourier (T := (1 : ℝ)) 1 (θ i)).re := by rfl

@[simp, grind =]
theorem cosPotential_torusMk {d : Type*} (i : d) (x : d → ℝ) :
    cosPotential i (_root_.UnitAddTorus.torusMk x) = Real.cos (2 * Real.pi * x i) := by
  rw [cosPotential_apply, _root_.UnitAddTorus.torusMk_apply, fourier_coe_apply]
  have hexp : 2 * ↑Real.pi * Complex.I * (1 : ℤ) * ↑(x i) / (1 : ℝ) =
      ((2 * Real.pi * x i : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [hexp, Complex.exp_ofReal_mul_I_re]

/-- The cosine potential `cosPotential i` is real-analytic on `UnitAddTorus d`. -/
theorem isRealAnalytic_cosPotential {d : Type*} [Fintype d] (i : d) :
    IsRealAnalytic (cosPotential i) := by
  let L : (d → ℝ) →L[ℝ] ℝ := (2 * Real.pi) • ContinuousLinearMap.proj (R := ℝ) i
  have heq : cosPotential i ∘ _root_.UnitAddTorus.torusMk = Real.cos ∘ L := by
    ext x; simp [L, cosPotential_torusMk, mul_assoc]
  rw [isRealAnalytic_iff, heq]
  exact Real.analyticOnNhd_cos.comp (L.analyticOnNhd Set.univ) (Set.mapsTo_univ _ _)

/-- Evaluation of `cosPotential i` at the origin $0 \in \mathbb{T}^d$ equals $1$. -/
@[simp]
theorem cosPotential_zero {d : Type*} (i : d) : cosPotential i 0 = 1 := by
  rw [← _root_.UnitAddTorus.torusMk_zero, cosPotential_torusMk]; simp

/-- Evaluation of `cosPotential i` at the half-period point $(1/2, \dots, 1/2) \in \mathbb{T}^d$
equals $-1$. -/
theorem cosPotential_half {d : Type*} (i : d) :
    cosPotential i (_root_.UnitAddTorus.torusMk fun _ ↦ (2 : ℝ)⁻¹) = -1 := by
  rw [cosPotential_torusMk, show 2 * Real.pi * (2 : ℝ)⁻¹ = Real.pi by ring, Real.cos_pi]

/-- `cosPotential i` is non-constant on `UnitAddTorus d`. -/
theorem exists_ne_cosPotential {d : Type*} (i : d) :
    ∃ θ₁ θ₂ : UnitAddTorus d, cosPotential i θ₁ ≠ cosPotential i θ₂ :=
  ⟨0, _root_.UnitAddTorus.torusMk fun _ ↦ (2 : ℝ)⁻¹, by
    rw [cosPotential_zero, cosPotential_half]; norm_num⟩

end PaperLib.UnitAddTorus

namespace PaperLib.LongRangeSchrodinger

/-! ### Exponentially Decaying Hopping Kernels -/

/-- A kernel $A : \mathbb{Z} \times \mathbb{Z} \to \mathbb{C}$ is an exponentially decaying
translation-invariant Hermitian hopping kernel with parameters $C_1, c_1 > 0$ if
$A(n, m) = \overline{A(m, n)}$, $|A(n, m)| \le C_1 \exp(-c_1 |n - m|)$, and
$A(n, m) = A(n + k, m + k)$ for all $n, m, k \in \mathbb{Z}$. -/
def IsHoppingKernel (A : ℤ → ℤ → ℂ) (C₁ c₁ : ℝ) : Prop :=
  0 < C₁ ∧ 0 < c₁ ∧
    (∀ n m : ℤ, A n m = starRingEnd ℂ (A m n)) ∧
    (∀ n m : ℤ, ‖A n m‖ ≤ C₁ * Real.exp (-c₁ * |(n - m : ℝ)|)) ∧
    (∀ n m k : ℤ, A n m = A (n + k) (m + k))

theorem isHoppingKernel_def (A : ℤ → ℤ → ℂ) (C₁ c₁ : ℝ) :
    IsHoppingKernel A C₁ c₁ =
      (0 < C₁ ∧ 0 < c₁ ∧
        (∀ n m : ℤ, A n m = starRingEnd ℂ (A m n)) ∧
        (∀ n m : ℤ, ‖A n m‖ ≤ C₁ * Real.exp (-c₁ * |(n - m : ℝ)|)) ∧
        (∀ n m k : ℤ, A n m = A (n + k) (m + k))) := by rfl

@[grind =]
theorem isHoppingKernel_iff {A : ℤ → ℤ → ℂ} {C₁ c₁ : ℝ} :
    IsHoppingKernel A C₁ c₁ ↔
      0 < C₁ ∧ 0 < c₁ ∧
        (∀ n m : ℤ, A n m = starRingEnd ℂ (A m n)) ∧
        (∀ n m : ℤ, ‖A n m‖ ≤ C₁ * Real.exp (-c₁ * |(n - m : ℝ)|)) ∧
        (∀ n m k : ℤ, A n m = A (n + k) (m + k)) := by exact Iff.rfl

/-- The identically zero hopping kernel $A(n, m) = 0$. -/
def zeroKernel : ℤ → ℤ → ℂ := fun _ _ ↦ 0

theorem zeroKernel_def : zeroKernel = fun _ _ ↦ 0 := by rfl

@[grind =]
theorem zeroKernel_apply (n m : ℤ) : zeroKernel n m = 0 := by rfl

/-- `zeroKernel` is a valid hopping kernel with parameters $C_1 = 1$ and $c_1 = 1$. -/
theorem isHoppingKernel_zeroKernel : IsHoppingKernel zeroKernel 1 1 :=
  ⟨zero_lt_one, zero_lt_one, fun _ _ ↦ by simp [zeroKernel_apply],
    fun _ _ ↦ by simp only [zeroKernel_apply, norm_zero]; positivity, fun _ _ _ ↦ rfl⟩

/-- The nearest-neighbor discrete Laplacian hopping kernel $A(n, m) = \mathbf{1}_{|n - m| = 1}$. -/
def discreteLaplacianKernel : ℤ → ℤ → ℂ :=
  fun n m ↦ if |n - m| = 1 then 1 else 0

theorem discreteLaplacianKernel_def :
    discreteLaplacianKernel = fun n m ↦ if |n - m| = 1 then 1 else 0 := by rfl

@[grind =]
theorem discreteLaplacianKernel_apply (n m : ℤ) :
    discreteLaplacianKernel n m = if |n - m| = 1 then 1 else 0 := by rfl

/-- `discreteLaplacianKernel` is a valid hopping kernel with $C_1 = e$ and $c_1 = 1$. -/
theorem isHoppingKernel_discreteLaplacianKernel :
    IsHoppingKernel discreteLaplacianKernel (Real.exp 1) 1 := by
  refine ⟨Real.exp_pos 1, zero_lt_one, fun n m ↦ ?_, fun n m ↦ ?_, fun n m k ↦ ?_⟩
  · simp only [discreteLaplacianKernel_apply, abs_sub_comm n m]
    split_ifs <;> simp
  · simp only [discreteLaplacianKernel_apply]
    split_ifs with h
    · have habs : |(n - m : ℝ)| = 1 := by exact_mod_cast h
      rw [norm_one, habs, ← Real.exp_add]; norm_num
    · rw [norm_zero]; positivity
  · simp only [discreteLaplacianKernel_apply, add_sub_add_right_eq_sub]

private lemma summable_exp_neg_mul_abs {c : ℝ} (hc : 0 < c) :
    Summable fun k : ℤ ↦ Real.exp (-c * |(k : ℝ)|) := by
  have hr0 : 0 ≤ Real.exp (-c) := (Real.exp_pos _).le
  have hr1 : Real.exp (-c) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hc)
  have hnat : Summable fun n : ℕ ↦ (Real.exp (-c)) ^ n := summable_geometric_of_lt_one hr0 hr1
  refine Summable.of_nat_of_neg (hnat.congr fun n ↦ ?_) (hnat.congr fun n ↦ ?_)
  · rw [← Real.exp_nat_mul]; congr 1
    rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n), mul_comm]
  · rw [← Real.exp_nat_mul]; congr 1
    rw [Int.cast_neg, Int.cast_natCast, abs_neg, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n),
      mul_comm]

/-- Every row of an exponentially decaying hopping kernel is absolutely summable. -/
theorem summable_hopping_row {A : ℤ → ℤ → ℂ} {C₁ c₁ : ℝ} (hA : IsHoppingKernel A C₁ c₁)
    (n : ℤ) : Summable fun m : ℤ ↦ ‖A n m‖ := by
  rcases isHoppingKernel_iff.mp hA with ⟨_, hc₁, _, hbd, _⟩
  have hdom : Summable fun m : ℤ ↦ C₁ * Real.exp (-c₁ * |(n - m : ℝ)|) := by
    have heq : (fun m : ℤ ↦ C₁ * Real.exp (-c₁ * |(n - m : ℝ)|)) =
        (fun k : ℤ ↦ C₁ * Real.exp (-c₁ * |(k : ℝ)|)) ∘ Equiv.subLeft n := by
      ext m; simp [Equiv.subLeft_apply]
    rw [heq]
    exact ((summable_exp_neg_mul_abs hc₁).mul_left C₁).comp_injective (Equiv.subLeft n).injective
  exact Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (hbd n) hdom

/-- Uniform $\ell^1$ row-norm bound $\sum_{m \in \mathbb{Z}} \|A(n, m)\| \le
C_1 \sum_{k \in \mathbb{Z}} \exp(-c_1 |k|)$ for any hopping kernel. -/
theorem tsum_norm_hopping_row_le {A : ℤ → ℤ → ℂ} {C₁ c₁ : ℝ} (hA : IsHoppingKernel A C₁ c₁)
    (n : ℤ) :
    (∑' m : ℤ, ‖A n m‖) ≤ C₁ * ∑' k : ℤ, Real.exp (-c₁ * |(k : ℝ)|) := by
  have hrow := summable_hopping_row hA n
  rcases isHoppingKernel_iff.mp hA with ⟨_, hc₁, _, hbd, _⟩
  have hdom : Summable fun m : ℤ ↦ C₁ * Real.exp (-c₁ * |(n - m : ℝ)|) := by
    have heq : (fun m : ℤ ↦ C₁ * Real.exp (-c₁ * |(n - m : ℝ)|)) =
        (fun k : ℤ ↦ C₁ * Real.exp (-c₁ * |(k : ℝ)|)) ∘ Equiv.subLeft n := by
      ext m; simp [Equiv.subLeft_apply]
    rw [heq]
    exact ((summable_exp_neg_mul_abs hc₁).mul_left C₁).comp_injective (Equiv.subLeft n).injective
  have heq_tsum : (∑' m : ℤ, C₁ * Real.exp (-c₁ * |(n - m : ℝ)|)) =
      ∑' k : ℤ, C₁ * Real.exp (-c₁ * |(k : ℝ)|) := by
    rw [← Equiv.tsum_eq (Equiv.subLeft n)]
    exact tsum_congr fun m ↦ by simp [Equiv.subLeft_apply]
  calc (∑' m : ℤ, ‖A n m‖)
      ≤ ∑' m : ℤ, C₁ * Real.exp (-c₁ * |(n - m : ℝ)|) := hrow.tsum_le_tsum (hbd n) hdom
    _ = C₁ * ∑' k : ℤ, Real.exp (-c₁ * |(k : ℝ)|) := by rw [heq_tsum, tsum_mul_left]

/-- For every $\psi \in \ell^2(\mathbb{Z}; \mathbb{C})$ and hopping kernel $A$, the convolution
series $m \mapsto A(n, m) \psi_m$ is summable. -/
theorem summable_hopping_mul_lp {A : ℤ → ℤ → ℂ} {C₁ c₁ : ℝ} (hA : IsHoppingKernel A C₁ c₁)
    (ψ : lp (fun _ : ℤ ↦ ℂ) 2) (n : ℤ) :
    Summable fun m : ℤ ↦ A n m * ψ m := by
  have hp2 : (2 : ℝ≥0∞) ≠ 0 := by norm_num
  refine Summable.of_norm_bounded ((summable_hopping_row hA n).mul_right ‖ψ‖) fun m ↦ ?_
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (lp.norm_apply_le_norm hp2 ψ m) (norm_nonneg _)

/-! ### Bounded Long-Range Quasi-Periodic Schrödinger Operators -/

private lemma memℓp_shift_int (ψ : lp (fun _ : ℤ ↦ ℂ) 2) (k : ℤ) :
    Memℓp (fun n : ℤ ↦ ψ (n + k)) 2 := by
  have h := (lp.memℓp ψ).indicator_comp (s := Set.univ) (g := fun n : ℤ ↦ n + k)
    fun _ _ _ _ h ↦ add_right_cancel h
  rwa [Set.indicator_univ] at h

private def intShift (k : ℤ) : lp (fun _ : ℤ ↦ ℂ) 2 ≃ₗᵢ[ℂ] lp (fun _ : ℤ ↦ ℂ) 2 :=
  LinearIsometryEquiv.ofBounds
    { toFun := fun ψ ↦ ⟨fun n ↦ ψ (n + k), memℓp_shift_int ψ k⟩
      invFun := fun ψ ↦ ⟨fun n ↦ ψ (n + (-k)), memℓp_shift_int ψ (-k)⟩
      left_inv := fun ψ ↦ by ext n; simp
      right_inv := fun ψ ↦ by ext n; simp
      map_add' := fun ϕ ψ ↦ by ext n; rfl
      map_smul' := fun c ψ ↦ by ext n; rfl }
    (fun ψ ↦ lp.norm_le_of_forall_eq_indicator_comp
      (s := Set.univ) (g := fun n : ℤ ↦ n + k) (fun _ _ _ _ h ↦ add_right_cancel h)
      fun n ↦ by simp)
    (fun ψ ↦ lp.norm_le_of_forall_eq_indicator_comp
      (s := Set.univ) (g := fun n : ℤ ↦ n + (-k)) (fun _ _ _ _ h ↦ add_right_cancel h)
      fun n ↦ by simp)

private abbrev intShiftCLM (k : ℤ) : lp (fun _ : ℤ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℤ ↦ ℂ) 2 :=
  (intShift k).toLinearIsometry.toContinuousLinearMap

private lemma intShiftCLM_apply (k : ℤ) (ψ : lp (fun _ : ℤ ↦ ℂ) 2) (n : ℤ) :
    intShiftCLM k ψ n = ψ (n + k) := rfl

private lemma adjoint_intShiftCLM (k : ℤ) :
    ContinuousLinearMap.adjoint (intShiftCLM k) = intShiftCLM (-k) := by
  refine ((ContinuousLinearMap.eq_adjoint_iff _ _).2 fun ϕ ψ ↦ ?_).symm
  have hsymm : intShift (-k) = (intShift k).symm := by ext x n; rfl
  change ⟪intShift (-k) ϕ, ψ⟫_ℂ = ⟪ϕ, intShift k ψ⟫_ℂ
  rw [hsymm, ← inner_conj_symm, ← (intShift k).inner_map_eq_flip ψ ϕ, inner_conj_symm]

private lemma summable_norm_hopping_shift (A : ℤ → ℤ → ℂ) {C₁ c₁ : ℝ}
    (hA : IsHoppingKernel A C₁ c₁) :
    Summable fun k : ℤ ↦ ‖A 0 k • intShiftCLM k‖ :=
  Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ by
    rw [norm_smul]
    exact mul_le_of_le_one_right (norm_nonneg _)
      (intShift k).toLinearIsometry.norm_toContinuousLinearMap_le)
    (summable_hopping_row hA 0)

private lemma summable_hopping_shift (A : ℤ → ℤ → ℂ) {C₁ c₁ : ℝ}
    (hA : IsHoppingKernel A C₁ c₁) :
    Summable fun k : ℤ ↦ A 0 k • intShiftCLM k :=
  (summable_norm_hopping_shift A hA).of_norm

private def hoppingCLM (A : ℤ → ℤ → ℂ) {C₁ c₁ : ℝ} (_hA : IsHoppingKernel A C₁ c₁) :
    lp (fun _ : ℤ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℤ ↦ ℂ) 2 :=
  ∑' k : ℤ, A 0 k • intShiftCLM k

private lemma hoppingCLM_apply (A : ℤ → ℤ → ℂ) {C₁ c₁ : ℝ} (hA : IsHoppingKernel A C₁ c₁)
    (ψ : lp (fun _ : ℤ ↦ ℂ) 2) (n : ℤ) :
    hoppingCLM A hA ψ n = ∑' m : ℤ, A n m * ψ m := by
  let ev : (lp (fun _ : ℤ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℤ ↦ ℂ) 2) →L[ℂ] ℂ :=
    (lp.evalCLM ℂ (fun _ : ℤ ↦ ℂ) 2 n).comp
      (ContinuousLinearMap.apply ℂ (lp (fun _ : ℤ ↦ ℂ) 2) ψ)
  have hev : ev (hoppingCLM A hA) = ∑' k : ℤ, ev (A 0 k • intShiftCLM k) :=
    ev.map_tsum (summable_hopping_shift A hA)
  change ev (hoppingCLM A hA) = _
  rw [hev]
  have htr_all : ∀ k : ℤ, ev (A 0 k • intShiftCLM k) = A n (n + k) * ψ (n + k) := by
    intro k
    have htr : A 0 k = A n (n + k) := by
      simpa [zero_add, add_comm n k] using (isHoppingKernel_iff.mp hA).2.2.2.2 0 k n
    simp only [ev, ContinuousLinearMap.comp_apply, map_smul, ContinuousLinearMap.apply_apply,
      lp.evalCLM_apply, intShiftCLM_apply, smul_eq_mul, htr]
  rw [tsum_congr htr_all]
  exact Equiv.tsum_eq (Equiv.addLeft n) fun m ↦ A n m * ψ m

private lemma norm_hoppingCLM_le (A : ℤ → ℤ → ℂ) {C₁ c₁ : ℝ} (hA : IsHoppingKernel A C₁ c₁) :
    ‖hoppingCLM A hA‖ ≤ C₁ * ∑' k : ℤ, Real.exp (-c₁ * |(k : ℝ)|) := by
  have hsum := summable_norm_hopping_shift A hA
  calc ‖hoppingCLM A hA‖
      ≤ ∑' k : ℤ, ‖A 0 k • intShiftCLM k‖ := norm_tsum_le_tsum_norm hsum
    _ ≤ ∑' k : ℤ, ‖A 0 k‖ := hsum.tsum_le_tsum (fun k ↦ by
        rw [norm_smul]
        exact mul_le_of_le_one_right (norm_nonneg _)
          (intShift k).toLinearIsometry.norm_toContinuousLinearMap_le)
        (summable_hopping_row hA 0)
    _ ≤ C₁ * ∑' k : ℤ, Real.exp (-c₁ * |(k : ℝ)|) := tsum_norm_hopping_row_le hA 0

private lemma isSelfAdjoint_hoppingCLM (A : ℤ → ℤ → ℂ) {C₁ c₁ : ℝ}
    (hA : IsHoppingKernel A C₁ c₁) : IsSelfAdjoint (hoppingCLM A hA) := by
  rw [isSelfAdjoint_iff]
  have hstar : HasSum (fun k : ℤ ↦ star (A 0 k • intShiftCLM k)) (star (hoppingCLM A hA)) :=
    (summable_hopping_shift A hA).hasSum.star
  rw [← hstar.tsum_eq]
  have hterm : ∀ k : ℤ, star (A 0 k • intShiftCLM k) = A 0 (-k) • intShiftCLM (-k) := by
    intro k
    rcases isHoppingKernel_iff.mp hA with ⟨_, _, hsym, _, htr⟩
    rw [star_smul, Complex.star_def, ContinuousLinearMap.star_eq_adjoint, adjoint_intShiftCLM,
      ← hsym k 0]
    have h2 : A k 0 = A 0 (-k) := by simpa using htr k 0 (-k)
    rw [h2]
  rw [tsum_congr hterm]
  exact Equiv.tsum_eq (Equiv.neg ℤ) fun j : ℤ ↦ A 0 j • intShiftCLM j

private lemma exists_uniform_bound_torus {d : Type*} (V : UnitAddTorus d → ℝ) (hV : Continuous V) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ θ : UnitAddTorus d, |V θ| ≤ M := by
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hV.continuousOn
  exact ⟨max 0 C, le_max_left 0 C, fun θ ↦
    (Real.norm_eq_abs (V θ) ▸ hC θ trivial).trans (le_max_right 0 C)⟩

/-- The bounded sequence $n \mapsto \lambda V(\theta + n \alpha)$ in
$\ell^\infty(\mathbb{Z}; \mathbb{R})$ associated with a continuous potential $V$ on
`UnitAddTorus d`, coupling $\lambda \in \mathbb{R}$, phase $\theta$, and frequency $\alpha$. -/
def sampledPotential {d : Type*} (V : UnitAddTorus d → ℝ) (hV : Continuous V)
    (lam : ℝ) (θ α : UnitAddTorus d) : lp (fun _ : ℤ ↦ ℝ) ⊤ :=
  ⟨fun n : ℤ ↦ lam * V (θ + n • α), by
    obtain ⟨M, _, hM⟩ := exists_uniform_bound_torus V hV
    refine memℓp_infty ⟨|lam| * M, ?_⟩
    rintro _ ⟨n, rfl⟩
    dsimp only
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_left (hM (θ + n • α)) (abs_nonneg lam)⟩

theorem sampledPotential_def {d : Type*} (V : UnitAddTorus d → ℝ) (hV : Continuous V)
    (lam : ℝ) (θ α : UnitAddTorus d) (n : ℤ) :
    sampledPotential V hV lam θ α n = lam * V (θ + n • α) := by rfl

@[grind =]
theorem sampledPotential_apply {d : Type*} (V : UnitAddTorus d → ℝ) (hV : Continuous V)
    (lam : ℝ) (θ α : UnitAddTorus d) (n : ℤ) :
    sampledPotential V hV lam θ α n = lam * V (θ + n • α) := by rfl

private def realSeqToComplexLpInfty (c : lp (fun _ : ℤ ↦ ℝ) ⊤) : lp (fun _ : ℤ ↦ ℂ) ⊤ :=
  ⟨fun n ↦ (c n : ℂ), memℓp_infty ⟨‖c‖, by
    rintro _ ⟨n, rfl⟩; simpa using lp.norm_apply_le_norm ENNReal.top_ne_zero c n⟩⟩

@[simp]
private lemma realSeqToComplexLpInfty_apply (c : lp (fun _ : ℤ ↦ ℝ) ⊤) (n : ℤ) :
    realSeqToComplexLpInfty c n = (c n : ℂ) := rfl

private lemma norm_realSeqToComplexLpInfty_le {c : lp (fun _ : ℤ ↦ ℝ) ⊤} {B : ℝ} (hB : 0 ≤ B)
    (hc : ∀ n : ℤ, |c n| ≤ B) : ‖realSeqToComplexLpInfty c‖ ≤ B :=
  lp.norm_le_of_forall_le hB fun n ↦ by simpa [Complex.norm_real] using hc n

/-- The bounded long-range quasi-periodic discrete Schrödinger operator
$(H_{A, \lambda V, \alpha}(\theta)\psi)_n = \sum_{m \in \mathbb{Z}} A(n, m)\psi_m +
\lambda V(\theta + n\alpha)\psi_n$ acting on $\ell^2(\mathbb{Z}; \mathbb{C})$. -/
def operator {d : Type*} (A : ℤ → ℤ → ℂ) {C₁ c₁ : ℝ} (hA : IsHoppingKernel A C₁ c₁)
    (V : UnitAddTorus d → ℝ) (hV : Continuous V) (lam : ℝ) (θ α : UnitAddTorus d) :
    lp (fun _ : ℤ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℤ ↦ ℂ) 2 :=
  hoppingCLM A hA +
    lp.diagonalCLM (p := 2) (realSeqToComplexLpInfty (sampledPotential V hV lam θ α))

@[simp, grind =]
theorem operator_apply {d : Type*} (A : ℤ → ℤ → ℂ) {C₁ c₁ : ℝ} (hA : IsHoppingKernel A C₁ c₁)
    (V : UnitAddTorus d → ℝ) (hV : Continuous V) (lam : ℝ) (θ α : UnitAddTorus d)
    (ψ : lp (fun _ : ℤ ↦ ℂ) 2) (n : ℤ) :
    operator A hA V hV lam θ α ψ n =
      (∑' m : ℤ, A n m * ψ m) + (lam : ℂ) * (V (θ + n • α) : ℂ) * ψ n := by
  simp only [operator, add_apply, lp.coeFn_add, Pi.add_apply, hoppingCLM_apply A hA ψ n,
    lp.diagonalCLM_apply, realSeqToComplexLpInfty_apply, sampledPotential_apply,
    Complex.ofReal_mul, mul_assoc]

/-- Coordinate characterization of `PaperLib.LongRangeSchrodinger.operator`. -/
theorem operator_def {d : Type*} (A : ℤ → ℤ → ℂ) {C₁ c₁ : ℝ} (hA : IsHoppingKernel A C₁ c₁)
    (V : UnitAddTorus d → ℝ) (hV : Continuous V) (lam : ℝ) (θ α : UnitAddTorus d)
    (ψ : lp (fun _ : ℤ ↦ ℂ) 2) (n : ℤ) :
    operator A hA V hV lam θ α ψ n =
      (∑' m : ℤ, A n m * ψ m) + (lam : ℂ) * (V (θ + n • α) : ℂ) * ψ n :=
  operator_apply A hA V hV lam θ α ψ n

/-- Every long-range quasi-periodic Schrödinger operator `operator A hA V hV lam θ α` is
self-adjoint on $\ell^2(\mathbb{Z}; \mathbb{C})$. -/
theorem isSelfAdjoint_operator {d : Type*} (A : ℤ → ℤ → ℂ) {C₁ c₁ : ℝ}
    (hA : IsHoppingKernel A C₁ c₁) (V : UnitAddTorus d → ℝ) (hV : Continuous V)
    (lam : ℝ) (θ α : UnitAddTorus d) :
    IsSelfAdjoint (operator A hA V hV lam θ α) := by
  unfold operator
  refine IsSelfAdjoint.add (R := lp (fun _ : ℤ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℤ ↦ ℂ) 2)
    (isSelfAdjoint_hoppingCLM A hA) ?_
  exact (lp.isSelfAdjoint_diagonalCLM_iff _).2 fun _ ↦ by simp

/-- Uniform phase-independent operator-norm bound: there exists $M \ge 0$ such that
$\|H_{A, \lambda V, \alpha}(\theta)\| \le M$ for all $\theta \in \mathbb{T}^d$. -/
theorem exists_norm_operator_le {d : Type*} (A : ℤ → ℤ → ℂ) {C₁ c₁ : ℝ}
    (hA : IsHoppingKernel A C₁ c₁) (V : UnitAddTorus d → ℝ) (hV : Continuous V)
    (lam : ℝ) (α : UnitAddTorus d) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ θ : UnitAddTorus d, ‖operator A hA V hV lam θ α‖ ≤ M := by
  obtain ⟨MV, hMV0, hMV⟩ := exists_uniform_bound_torus V hV
  have hC₁ : 0 < C₁ := (isHoppingKernel_iff.mp hA).1
  let S := C₁ * ∑' k : ℤ, Real.exp (-c₁ * |(k : ℝ)|)
  have hS0 : 0 ≤ S := mul_nonneg hC₁.le (tsum_nonneg fun _ ↦ (Real.exp_pos _).le)
  refine ⟨S + |lam| * MV, add_nonneg hS0 (mul_nonneg (abs_nonneg lam) hMV0), fun θ ↦ ?_⟩
  refine (norm_add_le _ _).trans (add_le_add (norm_hoppingCLM_le A hA) ?_)
  rw [lp.norm_diagonalCLM]
  exact norm_realSeqToComplexLpInfty_le (mul_nonneg (abs_nonneg lam) hMV0) fun n ↦ by
    rw [sampledPotential_apply, abs_mul]
    exact mul_le_mul_of_nonneg_left (hMV (θ + n • α)) (abs_nonneg lam)

private lemma nontrivial_l2_int : Nontrivial (lp (fun _ : ℤ ↦ ℂ) 2) :=
  ⟨⟨lp.single (E := fun _ : ℤ ↦ ℂ) 2 (0 : ℤ) (1 : ℂ), 0, fun h ↦ by
    have h0 : lp.single (E := fun _ : ℤ ↦ ℂ) 2 (0 : ℤ) (1 : ℂ) 0 = 0 := congr($h 0)
    simp at h0⟩⟩

/-- If $\|H_{A, \lambda V, \alpha}(\theta)\| \le r$, then its real spectrum lies in $[-r, r]$. -/
theorem spectrum_real_operator_subset_Icc {d : Type*} (A : ℤ → ℤ → ℂ) {C₁ c₁ : ℝ}
    (hA : IsHoppingKernel A C₁ c₁) (V : UnitAddTorus d → ℝ) (hV : Continuous V)
    (lam : ℝ) (θ α : UnitAddTorus d) {r : ℝ}
    (hr : ‖operator A hA V hV lam θ α‖ ≤ r) :
    spectrum ℝ (operator A hA V hV lam θ α) ⊆ Set.Icc (-r) r := fun x hx ↦ by
  have : Nontrivial (lp (fun _ : ℤ ↦ ℂ) 2) := nontrivial_l2_int
  have hSA := isSelfAdjoint_operator A hA V hV lam θ α
  have hxC : (x : ℂ) ∈ spectrum ℂ (operator A hA V hV lam θ α) :=
    (IsSelfAdjoint.spectrumRestricts
      (A := lp (fun _ : ℤ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℤ ↦ ℂ) 2) hSA).algebraMap_image ▸
      ⟨x, hx, rfl⟩
  exact Set.mem_Icc.mpr (abs_le.mp (by
    simpa [Complex.norm_real] using (spectrum.norm_le_norm_of_mem hxC).trans hr))

/-- Uniform spectral enclosure: there exists $K > 1$ such that for all $\theta \in \mathbb{T}^d$,
$\|H_{A, \lambda V, \alpha}(\theta)\| \le K - 1$ and
$\sigma_{\mathbb{R}}(H_{A, \lambda V, \alpha}(\theta)) \subseteq [-K + 1, K - 1]$. -/
theorem exists_uniform_spectral_bound_operator {d : Type*} (A : ℤ → ℤ → ℂ) {C₁ c₁ : ℝ}
    (hA : IsHoppingKernel A C₁ c₁) (V : UnitAddTorus d → ℝ) (hV : Continuous V)
    (lam : ℝ) (α : UnitAddTorus d) :
    ∃ K : ℝ, 1 < K ∧
      (∀ θ : UnitAddTorus d, ‖operator A hA V hV lam θ α‖ ≤ K - 1) ∧
      (∀ θ : UnitAddTorus d,
        spectrum ℝ (operator A hA V hV lam θ α) ⊆ Set.Icc (-K + 1) (K - 1)) := by
  obtain ⟨M, hM0, hM⟩ := exists_norm_operator_le A hA V hV lam α
  refine ⟨M + 2, by linarith, fun θ ↦ (hM θ).trans (by linarith), fun θ ↦ ?_⟩
  have hsub := spectrum_real_operator_subset_Icc A hA V hV lam θ α
    ((hM θ).trans (by linarith : M ≤ (M + 2) - 1))
  rwa [show -((M + 2) - 1) = -(M + 2) + 1 by ring] at hsub

/-- Coordinate formula for `operator` when $A$ is `discreteLaplacianKernel`. -/
theorem operator_discreteLaplacianKernel_apply {d : Type*}
    (V : UnitAddTorus d → ℝ) (hV : Continuous V) (lam : ℝ) (θ α : UnitAddTorus d)
    (ψ : lp (fun _ : ℤ ↦ ℂ) 2) (n : ℤ) :
    operator discreteLaplacianKernel isHoppingKernel_discreteLaplacianKernel V hV lam θ α ψ n =
      ψ (n + 1) + (lam : ℂ) * (V (θ + n • α) : ℂ) * ψ n + ψ (n - 1) := by
  rw [operator_apply]
  have hsum : (∑' m : ℤ, discreteLaplacianKernel n m * ψ m) = ψ (n + 1) + ψ (n - 1) := by
    rw [tsum_eq_sum (s := ({n + 1, n - 1} : Finset ℤ))]
    · rw [Finset.sum_pair (by omega)]
      have h1 : |n - (n + 1)| = 1 := by rw [show n - (n + 1) = -1 by ring]; norm_num
      have h2 : |n - (n - 1)| = 1 := by rw [show n - (n - 1) = 1 by ring]; norm_num
      simp only [discreteLaplacianKernel_apply, h1, h2, ↓reduceIte, one_mul]
    · intro m hm
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hm
      have hne : |n - m| ≠ 1 := fun h ↦ by
        rcases eq_or_eq_neg_of_abs_eq h with h' | h' <;> omega
      simp [discreteLaplacianKernel_apply, hne]
  rw [hsum]; ring

/-- When $A$ is `discreteLaplacianKernel`, `PaperLib.LongRangeSchrodinger.operator` coincides
identically with `JacobiOperator.discreteSchrodinger` for `sampledPotential V hV lam θ α`. -/
theorem operator_discreteLaplacianKernel_eq_discreteSchrodinger {d : Type*}
    (V : UnitAddTorus d → ℝ) (hV : Continuous V) (lam : ℝ) (θ α : UnitAddTorus d) :
    operator discreteLaplacianKernel isHoppingKernel_discreteLaplacianKernel V hV lam θ α =
      JacobiOperator.discreteSchrodinger (sampledPotential V hV lam θ α) := by
  ext ψ n
  rw [operator_discreteLaplacianKernel_apply, JacobiOperator.discreteSchrodinger_apply,
    sampledPotential_apply, Complex.ofReal_mul, mul_assoc]

/-! ### Unitary Schrödinger Propagator and Position Moments -/

/-- The unitary Schrödinger time-evolution operator $U_H(t) := \exp(-i t H)$ generated by a
bounded linear operator $H \in \mathcal{B}(\ell^2(\mathbb{Z}; \mathbb{C}))$. -/
def propagator (H : lp (fun _ : ℤ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℤ ↦ ℂ) 2) (t : ℝ) :
    lp (fun _ : ℤ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℤ ↦ ℂ) 2 :=
  NormedSpace.exp ((-Complex.I * (t : ℂ)) • H)

theorem propagator_def (H : lp (fun _ : ℤ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℤ ↦ ℂ) 2) (t : ℝ) :
    propagator H t = NormedSpace.exp ((-Complex.I * (t : ℂ)) • H) := by rfl

@[simp]
theorem propagator_zero (H : lp (fun _ : ℤ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℤ ↦ ℂ) 2) :
    propagator H 0 = 1 := by
  rw [propagator_def, Complex.ofReal_zero, mul_zero, zero_smul ℂ H, NormedSpace.exp_zero]

/-- Group law $U_H(s + t) = U_H(s) U_H(t)$ for `propagator`. -/
theorem propagator_add (H : lp (fun _ : ℤ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℤ ↦ ℂ) 2) (s t : ℝ) :
    propagator H (s + t) = propagator H s * propagator H t := by
  rw [propagator_def, propagator_def, propagator_def, Complex.ofReal_add, mul_add, add_smul _ _ H]
  have hrad := NormedSpace.expSeries_radius_eq_top ℂ
    (lp (fun _ : ℤ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℤ ↦ ℂ) 2)
  have hcomm : Commute ((-Complex.I * (s : ℂ)) • H) ((-Complex.I * (t : ℂ)) • H) :=
    ((Commute.refl H).smul_left (-Complex.I * (s : ℂ))).smul_right (-Complex.I * (t : ℂ))
  exact NormedSpace.exp_add_of_commute_of_mem_ball (𝕂 := ℂ)
    (𝔸 := lp (fun _ : ℤ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℤ ↦ ℂ) 2) hcomm
    (hrad.symm ▸ edist_lt_top _ _) (hrad.symm ▸ edist_lt_top _ _)

/-- Left inverse identity $U_H(-t) U_H(t) = I$ for `propagator`. -/
@[simp]
theorem propagator_neg_mul (H : lp (fun _ : ℤ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℤ ↦ ℂ) 2) (t : ℝ) :
    propagator H (-t) * propagator H t = 1 := by
  rw [← propagator_add, neg_add_cancel, propagator_zero]

/-- Right inverse identity $U_H(t) U_H(-t) = I$ for `propagator`. -/
@[simp]
theorem propagator_mul_neg (H : lp (fun _ : ℤ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℤ ↦ ℂ) 2) (t : ℝ) :
    propagator H t * propagator H (-t) = 1 := by
  rw [← propagator_add, add_neg_cancel, propagator_zero]

/-- For self-adjoint $H$, the C*-algebraic adjoint of $U_H(t)$ is $U_H(-t)$. -/
theorem star_propagator {H : lp (fun _ : ℤ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℤ ↦ ℂ) 2}
    (hH : IsSelfAdjoint H) (t : ℝ) :
    star (propagator H t) = propagator H (-t) := by
  rw [propagator_def, propagator_def, NormedSpace.star_exp, star_smul, hH.star_eq]
  congr 1; simp

/-- For self-adjoint $H$, `propagator H t` preserves inner products on
$\ell^2(\mathbb{Z}; \mathbb{C})$. -/
theorem inner_propagator_apply {H : lp (fun _ : ℤ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℤ ↦ ℂ) 2}
    (hH : IsSelfAdjoint H) (t : ℝ) (u v : lp (fun _ : ℤ ↦ ℂ) 2) :
    ⟪propagator H t u, propagator H t v⟫_ℂ = ⟪u, v⟫_ℂ := by
  rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint,
    star_propagator hH t]
  change ⟪u, (propagator H (-t) * propagator H t) v⟫_ℂ = ⟪u, v⟫_ℂ
  rw [propagator_neg_mul, one_apply_eq_self]

/-- For self-adjoint $H$, `propagator H t` preserves norms on $\ell^2(\mathbb{Z}; \mathbb{C})$. -/
@[simp]
theorem norm_propagator_apply {H : lp (fun _ : ℤ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℤ ↦ ℂ) 2}
    (hH : IsSelfAdjoint H) (t : ℝ) (ψ : lp (fun _ : ℤ ↦ ℂ) 2) :
    ‖propagator H t ψ‖ = ‖ψ‖ := by
  have hsq : ‖propagator H t ψ‖ ^ 2 = ‖ψ‖ ^ 2 := by
    rw [norm_sq_eq_re_inner (𝕜 := ℂ), norm_sq_eq_re_inner (𝕜 := ℂ),
      inner_propagator_apply hH t ψ ψ]
  exact sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _) |>.mp hsq

/-- The time-evolved state $\psi(t) := \exp(-i t H_{A, \lambda V, \alpha}(\theta))\psi$ under a
long-range quasi-periodic Schrödinger operator. -/
def evolvedState {d : Type*} (A : ℤ → ℤ → ℂ) {C₁ c₁ : ℝ} (hA : IsHoppingKernel A C₁ c₁)
    (V : UnitAddTorus d → ℝ) (hV : Continuous V) (lam : ℝ) (θ α : UnitAddTorus d)
    (ψ : lp (fun _ : ℤ ↦ ℂ) 2) (t : ℝ) : lp (fun _ : ℤ ↦ ℂ) 2 :=
  propagator (operator A hA V hV lam θ α) t ψ

theorem evolvedState_def {d : Type*} (A : ℤ → ℤ → ℂ) {C₁ c₁ : ℝ} (hA : IsHoppingKernel A C₁ c₁)
    (V : UnitAddTorus d → ℝ) (hV : Continuous V) (lam : ℝ) (θ α : UnitAddTorus d)
    (ψ : lp (fun _ : ℤ ↦ ℂ) 2) (t : ℝ) :
    evolvedState A hA V hV lam θ α ψ t = propagator (operator A hA V hV lam θ α) t ψ := by rfl

theorem evolvedState_apply_def {d : Type*} (A : ℤ → ℤ → ℂ) {C₁ c₁ : ℝ}
    (hA : IsHoppingKernel A C₁ c₁) (V : UnitAddTorus d → ℝ) (hV : Continuous V)
    (lam : ℝ) (θ α : UnitAddTorus d) (ψ : lp (fun _ : ℤ ↦ ℂ) 2) (t : ℝ) (n : ℤ) :
    evolvedState A hA V hV lam θ α ψ t n = propagator (operator A hA V hV lam θ α) t ψ n := by rfl

@[simp]
theorem evolvedState_zero {d : Type*} (A : ℤ → ℤ → ℂ) {C₁ c₁ : ℝ} (hA : IsHoppingKernel A C₁ c₁)
    (V : UnitAddTorus d → ℝ) (hV : Continuous V) (lam : ℝ) (θ α : UnitAddTorus d)
    (ψ : lp (fun _ : ℤ ↦ ℂ) 2) :
    evolvedState A hA V hV lam θ α ψ 0 = ψ := by simp [evolvedState_def]

/-- Norm conservation $\|\psi(t)\|_{\ell^2} = \|\psi\|_{\ell^2}$ for `evolvedState`. -/
@[simp]
theorem norm_evolvedState {d : Type*} (A : ℤ → ℤ → ℂ) {C₁ c₁ : ℝ} (hA : IsHoppingKernel A C₁ c₁)
    (V : UnitAddTorus d → ℝ) (hV : Continuous V) (lam : ℝ) (θ α : UnitAddTorus d)
    (ψ : lp (fun _ : ℤ ↦ ℂ) 2) (t : ℝ) :
    ‖evolvedState A hA V hV lam θ α ψ t‖ = ‖ψ‖ :=
  norm_propagator_apply (isSelfAdjoint_operator A hA V hV lam θ α) t ψ

/-- The $p$-th spatial position moment $\sum_{n \in \mathbb{Z}} |n|^p |\psi_n|^2$ of a lattice
profile $\psi : \mathbb{Z} \to \mathbb{C}$. -/
def positionMoment (ψ : ℤ → ℂ) (p : ℝ) : ℝ :=
  ∑' n : ℤ, |(n : ℝ)| ^ p * ‖ψ n‖ ^ 2

theorem positionMoment_def (ψ : ℤ → ℂ) (p : ℝ) :
    positionMoment ψ p = ∑' n : ℤ, |(n : ℝ)| ^ p * ‖ψ n‖ ^ 2 := by rfl

/-- Every $p$-th position moment is nonnegative. -/
theorem positionMoment_nonneg (ψ : ℤ → ℂ) (p : ℝ) : 0 ≤ positionMoment ψ p := by
  rw [positionMoment_def]
  exact tsum_nonneg fun _ ↦ mul_nonneg (Real.rpow_nonneg (abs_nonneg _) p) (sq_nonneg _)

private lemma norm_inner_single_sq (ϕ : lp (fun _ : ℤ ↦ ℂ) 2) (n : ℤ) :
    ‖⟪ϕ, lp.single 2 n (1 : ℂ)⟫_ℂ‖ ^ 2 = ‖ϕ n‖ ^ 2 := by simp [lp.inner_single_right]

/-- Site transition probability $|\langle U_H(t)\psi, \delta_n \rangle|^2$ equals
$\|(U_H(t)\psi)_n\|^2$. -/
@[simp]
theorem norm_inner_propagator_single_sq
    (H : lp (fun _ : ℤ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℤ ↦ ℂ) 2) (t : ℝ)
    (ψ : lp (fun _ : ℤ ↦ ℂ) 2) (n : ℤ) :
    ‖⟪propagator H t ψ, lp.single 2 n (1 : ℂ)⟫_ℂ‖ ^ 2 = ‖propagator H t ψ n‖ ^ 2 :=
  norm_inner_single_sq (propagator H t ψ) n

/-- Site transition probability $|\langle \psi_\theta(t), \delta_n \rangle|^2$ equals
$\|\psi_\theta(t)_n\|^2$. -/
@[simp]
theorem norm_inner_evolvedState_single_sq {d : Type*}
    (A : ℤ → ℤ → ℂ) {C₁ c₁ : ℝ} (hA : IsHoppingKernel A C₁ c₁)
    (V : UnitAddTorus d → ℝ) (hV : Continuous V)
    (lam : ℝ) (θ α : UnitAddTorus d) (ψ : lp (fun _ : ℤ ↦ ℂ) 2) (t : ℝ) (n : ℤ) :
    ‖⟪evolvedState A hA V hV lam θ α ψ t, lp.single 2 n (1 : ℂ)⟫_ℂ‖ ^ 2 =
      ‖evolvedState A hA V hV lam θ α ψ t n‖ ^ 2 :=
  norm_inner_single_sq (evolvedState A hA V hV lam θ α ψ t) n

/-! ### Exponential Spatial Localization and Moment Bounds -/

private lemma norm_operator_apply_exp_decay {d : Type*} (A : ℤ → ℤ → ℂ) {C₁ c₁ : ℝ}
    (hA : IsHoppingKernel A C₁ c₁) (V : UnitAddTorus d → ℝ) (hV : Continuous V)
    (lam : ℝ) (θ α : UnitAddTorus d) {MV : ℝ} (hMV : ∀ θ' : UnitAddTorus d, |V θ'| ≤ MV)
    {ϕ : lp (fun _ : ℤ ↦ ℂ) 2} {B : ℝ} (hB0 : 0 ≤ B)
    (hϕ : ∀ m : ℤ, ‖ϕ m‖ ≤ B * Real.exp (-(c₁ / 2) * |(m : ℝ)|)) (n : ℤ) :
    ‖operator A hA V hV lam θ α ϕ n‖ ≤
      B * (C₁ * (∑' k : ℤ, Real.exp (-(c₁ / 2) * |(k : ℝ)|)) + |lam| * MV) *
        Real.exp (-(c₁ / 2) * |(n : ℝ)|) := by
  rcases isHoppingKernel_iff.mp hA with ⟨hC₁, hc₁, _, hbd, _⟩
  have hγ : 0 < c₁ / 2 := half_pos hc₁
  have hexp_γ := summable_exp_neg_mul_abs hγ
  have hshift_sum : Summable fun m : ℤ ↦ Real.exp (-(c₁ / 2) * |(n - m : ℝ)|) := by
    have heq : (fun m : ℤ ↦ Real.exp (-(c₁ / 2) * |(n - m : ℝ)|)) =
        (fun k : ℤ ↦ Real.exp (-(c₁ / 2) * |(k : ℝ)|)) ∘ Equiv.subLeft n := by
      ext m; simp [Equiv.subLeft_apply]
    rw [heq]; exact hexp_γ.comp_injective (Equiv.subLeft n).injective
  have hshift_tsum : (∑' m : ℤ, Real.exp (-(c₁ / 2) * |(n - m : ℝ)|)) =
      ∑' k : ℤ, Real.exp (-(c₁ / 2) * |(k : ℝ)|) := by
    rw [← Equiv.tsum_eq (Equiv.subLeft n)]
    exact tsum_congr fun m ↦ by simp [Equiv.subLeft_apply]
  have hpt : ∀ m : ℤ, ‖A n m * ϕ m‖ ≤
      C₁ * B * Real.exp (-(c₁ / 2) * |(n : ℝ)|) * Real.exp (-(c₁ / 2) * |(n - m : ℝ)|) := by
    intro m
    have htri : |(n : ℝ)| ≤ |(n - m : ℝ)| + |(m : ℝ)| := by
      simpa using abs_add_le ((n : ℝ) - (m : ℝ)) (m : ℝ)
    have hexp_le : -c₁ * |(n - m : ℝ)| + -(c₁ / 2) * |(m : ℝ)| ≤
        -(c₁ / 2) * |(n : ℝ)| + -(c₁ / 2) * |(n - m : ℝ)| := by
      have hmul := mul_le_mul_of_nonneg_left htri hγ.le
      linarith
    rw [norm_mul]
    calc ‖A n m‖ * ‖ϕ m‖
        ≤ (C₁ * Real.exp (-c₁ * |(n - m : ℝ)|)) * (B * Real.exp (-(c₁ / 2) * |(m : ℝ)|)) :=
          mul_le_mul (hbd n m) (hϕ m) (norm_nonneg _) (mul_nonneg hC₁.le (Real.exp_pos _).le)
      _ = C₁ * B * Real.exp (-c₁ * |(n - m : ℝ)| + -(c₁ / 2) * |(m : ℝ)|) := by
          rw [Real.exp_add]; ring
      _ ≤ C₁ * B * Real.exp (-(c₁ / 2) * |(n : ℝ)| + -(c₁ / 2) * |(n - m : ℝ)|) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_le) (mul_nonneg hC₁.le hB0)
      _ = C₁ * B * Real.exp (-(c₁ / 2) * |(n : ℝ)|) * Real.exp (-(c₁ / 2) * |(n - m : ℝ)|) := by
          rw [Real.exp_add]; ring
  have hmul_norm : Summable fun m : ℤ ↦ ‖A n m * ϕ m‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hpt (hshift_sum.mul_left _)
  have hhop_norm : ‖∑' m : ℤ, A n m * ϕ m‖ ≤
      C₁ * B * Real.exp (-(c₁ / 2) * |(n : ℝ)|) *
        ∑' k : ℤ, Real.exp (-(c₁ / 2) * |(k : ℝ)|) := by
    calc ‖∑' m : ℤ, A n m * ϕ m‖
        ≤ ∑' m : ℤ, ‖A n m * ϕ m‖ := norm_tsum_le_tsum_norm hmul_norm
      _ ≤ ∑' m : ℤ, C₁ * B * Real.exp (-(c₁ / 2) * |(n : ℝ)|) *
            Real.exp (-(c₁ / 2) * |(n - m : ℝ)|) :=
          hmul_norm.tsum_le_tsum hpt (hshift_sum.mul_left _)
      _ = C₁ * B * Real.exp (-(c₁ / 2) * |(n : ℝ)|) *
            ∑' k : ℤ, Real.exp (-(c₁ / 2) * |(k : ℝ)|) := by rw [tsum_mul_left, hshift_tsum]
  have hpot_norm : ‖(lam : ℂ) * (V (θ + n • α) : ℂ) * ϕ n‖ ≤
      |lam| * MV * (B * Real.exp (-(c₁ / 2) * |(n : ℝ)|)) := by
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (hMV (θ + n • α)) (abs_nonneg lam))
      (hϕ n) (norm_nonneg _) (mul_nonneg (abs_nonneg lam) ((abs_nonneg _).trans (hMV θ)))
  rw [operator_apply]
  calc ‖(∑' m : ℤ, A n m * ϕ m) + (lam : ℂ) * (V (θ + n • α) : ℂ) * ϕ n‖
      ≤ ‖∑' m : ℤ, A n m * ϕ m‖ + ‖(lam : ℂ) * (V (θ + n • α) : ℂ) * ϕ n‖ := norm_add_le _ _
    _ ≤ C₁ * B * Real.exp (-(c₁ / 2) * |(n : ℝ)|) *
          (∑' k : ℤ, Real.exp (-(c₁ / 2) * |(k : ℝ)|)) +
          |lam| * MV * (B * Real.exp (-(c₁ / 2) * |(n : ℝ)|)) := add_le_add hhop_norm hpot_norm
    _ = B * (C₁ * (∑' k : ℤ, Real.exp (-(c₁ / 2) * |(k : ℝ)|)) + |lam| * MV) *
          Real.exp (-(c₁ / 2) * |(n : ℝ)|) := by ring

private lemma exists_initial_exp_bound {ψ : lp (fun _ : ℤ ↦ ℂ) 2}
    (hψ : HasCompactSupport (ψ : ℤ → ℂ)) (γ : ℝ) :
    ∃ Kψ : ℝ, 0 ≤ Kψ ∧ ∀ n : ℤ, ‖ψ n‖ ≤ Kψ * Real.exp (-γ * |(n : ℝ)|) := by
  classical
  have hfin : (tsupport (ψ : ℤ → ℂ)).Finite := hψ.finite_of_discrete
  let S : Finset ℤ := hfin.toFinset
  let f : ℤ → ℝ := fun m ↦ ‖ψ m‖ * Real.exp (γ * |(m : ℝ)|)
  have hf0 : ∀ m ∈ S, 0 ≤ f m := fun m _ ↦ mul_nonneg (norm_nonneg _) (Real.exp_pos _).le
  have hKψ0 : 0 ≤ ∑ m ∈ S, f m := Finset.sum_nonneg hf0
  refine ⟨∑ m ∈ S, f m, hKψ0, fun n ↦ ?_⟩
  by_cases hn : n ∈ S
  · calc ‖ψ n‖
        = f n * Real.exp (-γ * |(n : ℝ)|) := by
          dsimp [f]; rw [mul_assoc, ← Real.exp_add]; simp
      _ ≤ (∑ m ∈ S, f m) * Real.exp (-γ * |(n : ℝ)|) :=
          mul_le_mul_of_nonneg_right (Finset.single_le_sum hf0 hn) (Real.exp_pos _).le
  · have hzero : ψ n = 0 := by
      by_contra hne
      exact hn (hfin.mem_toFinset.mpr (subset_tsupport (ψ : ℤ → ℂ) hne))
    rw [hzero, norm_zero]
    exact mul_nonneg hKψ0 (Real.exp_pos _).le

/-- Uniform exponential spatial localization of `evolvedState` for compactly supported initial data:
there exists $C \ge 0$ independent of $\theta \in \mathbb{T}^d$ and $n \in \mathbb{Z}$ such that
$\|\psi(t)_n\| \le C \exp(-(c_1 / 2)|n|)$. -/
theorem exists_norm_evolvedState_apply_le {d : Type*} (A : ℤ → ℤ → ℂ) {C₁ c₁ : ℝ}
    (hA : IsHoppingKernel A C₁ c₁) (V : UnitAddTorus d → ℝ) (hV : Continuous V)
    (lam : ℝ) (α : UnitAddTorus d) {ψ : lp (fun _ : ℤ ↦ ℂ) 2}
    (hψ : HasCompactSupport (ψ : ℤ → ℂ)) (t : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (θ : UnitAddTorus d) (n : ℤ),
      ‖evolvedState A hA V hV lam θ α ψ t n‖ ≤ C * Real.exp (-(c₁ / 2) * |(n : ℝ)|) := by
  obtain ⟨MV, hMV0, hMV⟩ := exists_uniform_bound_torus V hV
  obtain ⟨Kψ, hKψ0, hKψ⟩ := exists_initial_exp_bound hψ (c₁ / 2)
  have hC₁ : 0 < C₁ := (isHoppingKernel_iff.mp hA).1
  let L : ℝ := C₁ * (∑' k : ℤ, Real.exp (-(c₁ / 2) * |(k : ℝ)|)) + |lam| * MV
  have hL0 : 0 ≤ L := add_nonneg
    (mul_nonneg hC₁.le (tsum_nonneg fun _ ↦ (Real.exp_pos _).le))
    (mul_nonneg (abs_nonneg lam) hMV0)
  have hpow : ∀ (k : ℕ) (θ : UnitAddTorus d) (n : ℤ),
      ‖((operator A hA V hV lam θ α ^ k) ψ) n‖ ≤
        (Kψ * L ^ k) * Real.exp (-(c₁ / 2) * |(n : ℝ)|) := by
    intro k; induction k with
    | zero => intro θ n; simpa using hKψ n
    | succ k ih =>
      intro θ n
      rw [pow_succ']
      change ‖operator A hA V hV lam θ α ((operator A hA V hV lam θ α ^ k) ψ) n‖ ≤ _
      simpa [L, pow_succ, mul_assoc] using norm_operator_apply_exp_decay A hA V hV lam θ α hMV
        (mul_nonneg hKψ0 (pow_nonneg hL0 k)) (ih θ) n
  refine ⟨Kψ * Real.exp (|t| * L), mul_nonneg hKψ0 (Real.exp_pos _).le, fun θ n ↦ ?_⟩
  let H := operator A hA V hV lam θ α
  let X := (-Complex.I * (t : ℂ)) • H
  let ev : (lp (fun _ : ℤ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℤ ↦ ℂ) 2) →L[ℂ] ℂ :=
    (lp.evalCLM ℂ (fun _ : ℤ ↦ ℂ) 2 n).comp
      (ContinuousLinearMap.apply ℂ (lp (fun _ : ℤ ↦ ℂ) 2) ψ)
  have hexp_sum : Summable fun k : ℕ ↦ (k.factorial⁻¹ : ℂ) • X ^ k :=
    NormedSpace.expSeries_summable' (𝕂 := ℂ) X
  have heval : evolvedState A hA V hV lam θ α ψ t n =
      ∑' k : ℕ, ev ((k.factorial⁻¹ : ℂ) • X ^ k) := by
    rw [evolvedState_apply_def, propagator_def]
    change ev (NormedSpace.exp X) = _
    rw [NormedSpace.exp_eq_tsum ℂ, ev.map_tsum hexp_sum]
  have hmaj_sum : Summable fun k : ℕ ↦
      ((|t| * L) ^ k / (k.factorial : ℝ)) * (Kψ * Real.exp (-(c₁ / 2) * |(n : ℝ)|)) :=
    (Real.summable_pow_div_factorial (|t| * L)).mul_right _
  have hterm_le : ∀ k : ℕ, ‖ev ((k.factorial⁻¹ : ℂ) • X ^ k)‖ ≤
      ((|t| * L) ^ k / (k.factorial : ℝ)) * (Kψ * Real.exp (-(c₁ / 2) * |(n : ℝ)|)) := by
    intro k
    have hXk : X ^ k = ((-Complex.I * (t : ℂ)) ^ k) • (H ^ k) := smul_pow _ H k
    have hevk : ev ((k.factorial⁻¹ : ℂ) • X ^ k) =
        (k.factorial⁻¹ : ℂ) * ((-Complex.I * (t : ℂ)) ^ k * ((H ^ k) ψ) n) := by
      rw [hXk]
      simp only [ev, ContinuousLinearMap.comp_apply, map_smul, ContinuousLinearMap.apply_apply,
        lp.evalCLM_apply, smul_eq_mul]
    rw [hevk, norm_mul, norm_mul, norm_pow, norm_mul, norm_neg, Complex.norm_I, one_mul,
      Complex.norm_real, Real.norm_eq_abs, norm_inv, Complex.norm_natCast]
    calc (k.factorial : ℝ)⁻¹ * (|t| ^ k * ‖((H ^ k) ψ) n‖)
        ≤ (k.factorial : ℝ)⁻¹ * (|t| ^ k * ((Kψ * L ^ k) * Real.exp (-(c₁ / 2) * |(n : ℝ)|))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (hpow k θ n) (pow_nonneg (abs_nonneg t) k))
            (inv_nonneg.mpr (Nat.cast_nonneg _))
      _ = ((|t| * L) ^ k / (k.factorial : ℝ)) * (Kψ * Real.exp (-(c₁ / 2) * |(n : ℝ)|)) := by
          rw [mul_pow, div_eq_inv_mul]; ring
  have hnorm_sum : Summable fun k : ℕ ↦ ‖ev ((k.factorial⁻¹ : ℂ) • X ^ k)‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_le hmaj_sum
  have hexp_real : (∑' k : ℕ, (|t| * L) ^ k / (k.factorial : ℝ)) = Real.exp (|t| * L) := by
    rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  rw [heval]
  calc ‖∑' k : ℕ, ev ((k.factorial⁻¹ : ℂ) • X ^ k)‖
      ≤ ∑' k : ℕ, ‖ev ((k.factorial⁻¹ : ℂ) • X ^ k)‖ := norm_tsum_le_tsum_norm hnorm_sum
    _ ≤ ∑' k : ℕ,
          ((|t| * L) ^ k / (k.factorial : ℝ)) * (Kψ * Real.exp (-(c₁ / 2) * |(n : ℝ)|)) :=
        hnorm_sum.tsum_le_tsum hterm_le hmaj_sum
    _ = Kψ * Real.exp (|t| * L) * Real.exp (-(c₁ / 2) * |(n : ℝ)|) := by
        rw [tsum_mul_right, hexp_real]; ring

private lemma summable_rpow_abs_mul_exp_neg {p c : ℝ} (hp : 0 ≤ p) (hc : 0 < c) :
    Summable fun n : ℤ ↦ |(n : ℝ)| ^ p * Real.exp (-c * |(n : ℝ)|) := by
  obtain ⟨m, hm⟩ := exists_nat_ge p
  have hc2 : 0 < c / 2 := half_pos hc
  let B : ℝ := max 1 ((m.factorial : ℝ) / (c / 2) ^ m)
  have hpt : ∀ n : ℤ, |(n : ℝ)| ^ p * Real.exp (-c * |(n : ℝ)|) ≤
      B * Real.exp (-(c / 2) * |(n : ℝ)|) := by
    intro n
    by_cases hn0 : n = 0
    · subst hn0
      have h0 : (0 : ℝ) ^ p ≤ 1 := by
        rcases eq_or_lt_of_le hp with rfl | hp_pos
        · simp
        · simp [Real.zero_rpow hp_pos.ne']
      simpa only [Int.cast_zero, abs_zero, mul_zero, Real.exp_zero, mul_one] using
        h0.trans (le_max_left _ _)
    · have h1 : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hn0
      have hrpow : |(n : ℝ)| ^ p ≤ |(n : ℝ)| ^ m := by
        rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le h1 hm
      have hfac := Real.pow_div_factorial_le_exp (c / 2 * |(n : ℝ)|) (by positivity) m
      have hpow_le : |(n : ℝ)| ^ m ≤
          ((m.factorial : ℝ) / (c / 2) ^ m) * Real.exp (c / 2 * |(n : ℝ)|) := by
        have hpos : 0 < (c / 2) ^ m := pow_pos hc2 m
        have hfac_pos : 0 < (m.factorial : ℝ) := Nat.cast_pos.mpr m.factorial_pos
        rw [mul_pow, div_le_iff₀ hfac_pos] at hfac
        rw [div_mul_eq_mul_div, le_div_iff₀ hpos, mul_comm (|(n : ℝ)| ^ m)]
        linarith
      calc |(n : ℝ)| ^ p * Real.exp (-c * |(n : ℝ)|)
          ≤ |(n : ℝ)| ^ m * Real.exp (-c * |(n : ℝ)|) :=
            mul_le_mul_of_nonneg_right hrpow (Real.exp_pos _).le
        _ ≤ (((m.factorial : ℝ) / (c / 2) ^ m) * Real.exp (c / 2 * |(n : ℝ)|)) *
              Real.exp (-c * |(n : ℝ)|) :=
            mul_le_mul_of_nonneg_right hpow_le (Real.exp_pos _).le
        _ ≤ B * Real.exp (-(c / 2) * |(n : ℝ)|) := by
            rw [mul_assoc, ← Real.exp_add,
              show c / 2 * |(n : ℝ)| + -c * |(n : ℝ)| = -(c / 2) * |(n : ℝ)| by ring]
            exact mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le
  exact Summable.of_nonneg_of_le
    (fun n ↦ mul_nonneg (Real.rpow_nonneg (abs_nonneg _) p) (Real.exp_pos _).le)
    hpt ((summable_exp_neg_mul_abs hc2).mul_left B)

private lemma rpow_mul_norm_sq_le_of_exp_decay {z : ℂ} {C c₁ p : ℝ} (n : ℤ)
    (hz : ‖z‖ ≤ C * Real.exp (-(c₁ / 2) * |(n : ℝ)|)) :
    |(n : ℝ)| ^ p * ‖z‖ ^ 2 ≤ C ^ 2 * (|(n : ℝ)| ^ p * Real.exp (-c₁ * |(n : ℝ)|)) := by
  have hsq : ‖z‖ ^ 2 ≤ C ^ 2 * Real.exp (-c₁ * |(n : ℝ)|) := by
    calc ‖z‖ ^ 2
        ≤ (C * Real.exp (-(c₁ / 2) * |(n : ℝ)|)) ^ 2 := pow_le_pow_left₀ (norm_nonneg z) hz 2
      _ = C ^ 2 * Real.exp (-c₁ * |(n : ℝ)|) := by
        rw [mul_pow, ← Real.exp_nat_mul]; congr 2; push_cast; ring
  calc |(n : ℝ)| ^ p * ‖z‖ ^ 2
      ≤ |(n : ℝ)| ^ p * (C ^ 2 * Real.exp (-c₁ * |(n : ℝ)|)) :=
        mul_le_mul_of_nonneg_left hsq (Real.rpow_nonneg (abs_nonneg _) p)
    _ = C ^ 2 * (|(n : ℝ)| ^ p * Real.exp (-c₁ * |(n : ℝ)|)) := by ring

/-- For $p \ge 0$ and compactly supported initial state $\psi \in \ell^2(\mathbb{Z}; \mathbb{C})$,
the $p$-th position-moment series of `evolvedState A hA V hV lam θ α ψ t` is summable. -/
theorem summable_positionMoment_evolvedState {d : Type*} (A : ℤ → ℤ → ℂ) {C₁ c₁ : ℝ}
    (hA : IsHoppingKernel A C₁ c₁) (V : UnitAddTorus d → ℝ) (hV : Continuous V)
    (lam : ℝ) (θ α : UnitAddTorus d) {ψ : lp (fun _ : ℤ ↦ ℂ) 2} {p : ℝ} (hp : 0 ≤ p)
    (hψ : HasCompactSupport (ψ : ℤ → ℂ)) (t : ℝ) :
    Summable fun n : ℤ ↦ |(n : ℝ)| ^ p * ‖evolvedState A hA V hV lam θ α ψ t n‖ ^ 2 := by
  obtain ⟨C, _, hC⟩ := exists_norm_evolvedState_apply_le A hA V hV lam α hψ t
  have hc₁ : 0 < c₁ := (isHoppingKernel_iff.mp hA).2.1
  exact Summable.of_nonneg_of_le
    (fun _ ↦ mul_nonneg (Real.rpow_nonneg (abs_nonneg _) p) (sq_nonneg _))
    (fun n ↦ rpow_mul_norm_sq_le_of_exp_decay n (hC θ n))
    ((summable_rpow_abs_mul_exp_neg hp hc₁).mul_left (C ^ 2))

/-- For $p \ge 0$ and compactly supported initial state $\psi \in \ell^2(\mathbb{Z}; \mathbb{C})$,
the phase family $\theta \mapsto \mathrm{positionMoment}(\psi_\theta(t), p)$ is bounded above on
`UnitAddTorus d`. -/
theorem bddAbove_range_positionMoment_evolvedState {d : Type*} (A : ℤ → ℤ → ℂ) {C₁ c₁ : ℝ}
    (hA : IsHoppingKernel A C₁ c₁) (V : UnitAddTorus d → ℝ) (hV : Continuous V)
    (lam : ℝ) (α : UnitAddTorus d) {ψ : lp (fun _ : ℤ ↦ ℂ) 2} {p : ℝ} (hp : 0 ≤ p)
    (hψ : HasCompactSupport (ψ : ℤ → ℂ)) (t : ℝ) :
    BddAbove (Set.range fun θ : UnitAddTorus d ↦
      positionMoment (evolvedState A hA V hV lam θ α ψ t) p) := by
  obtain ⟨C, _, hC⟩ := exists_norm_evolvedState_apply_le A hA V hV lam α hψ t
  have hc₁ : 0 < c₁ := (isHoppingKernel_iff.mp hA).2.1
  have hdom := (summable_rpow_abs_mul_exp_neg hp hc₁).mul_left (C ^ 2)
  refine ⟨∑' n : ℤ, C ^ 2 * (|(n : ℝ)| ^ p * Real.exp (-c₁ * |(n : ℝ)|)), ?_⟩
  rintro _ ⟨θ, rfl⟩
  dsimp only
  rw [positionMoment_def]
  exact (summable_positionMoment_evolvedState A hA V hV lam θ α hp hψ t).tsum_le_tsum
    (fun n ↦ rpow_mul_norm_sq_le_of_exp_decay n (hC θ n)) hdom

/-! ### Bessel Unitarity Lower Bounds on Position Moments -/

private lemma norm_sq_sub_origin_le_positionMoment {ϕ : lp (fun _ : ℤ ↦ ℂ) 2} {p : ℝ}
    (hp : 0 ≤ p) (hsum : Summable fun n : ℤ ↦ |(n : ℝ)| ^ p * ‖ϕ n‖ ^ 2) :
    ‖ϕ‖ ^ 2 - ‖ϕ 0‖ ^ 2 ≤ positionMoment ϕ p := by
  have hp2 : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
  have hhas : HasSum (fun n : ℤ ↦ ‖ϕ n‖ ^ 2) (‖ϕ‖ ^ 2) := by simpa using lp.hasSum_norm hp2 ϕ
  let g : ℤ → ℝ := fun n ↦ if n = 0 then 0 else ‖ϕ n‖ ^ 2
  have hg_sum : Summable g :=
    Summable.of_nonneg_of_le (fun n ↦ by dsimp [g]; split_ifs <;> positivity)
      (fun n ↦ by dsimp [g]; split_ifs <;> simp) hhas.summable
  have htsum_eq : ‖ϕ‖ ^ 2 = ‖ϕ 0‖ ^ 2 + ∑' n : ℤ, g n := by
    rw [← hhas.tsum_eq]
    have h0 := (hasSum_ite_eq (0 : ℤ) (‖ϕ 0‖ ^ 2)).summable
    calc (∑' n : ℤ, ‖ϕ n‖ ^ 2)
        = ∑' n : ℤ, ((if n = 0 then ‖ϕ 0‖ ^ 2 else 0) + g n) :=
          tsum_congr fun n ↦ by dsimp [g]; split_ifs with hn <;> [subst hn; skip] <;> simp
      _ = ‖ϕ 0‖ ^ 2 + ∑' n : ℤ, g n := by rw [h0.tsum_add hg_sum, tsum_ite_eq]
  rw [positionMoment_def]
  calc ‖ϕ‖ ^ 2 - ‖ϕ 0‖ ^ 2
      = ∑' n : ℤ, g n := by linarith
    _ ≤ ∑' n : ℤ, |(n : ℝ)| ^ p * ‖ϕ n‖ ^ 2 := hg_sum.tsum_le_tsum (fun n ↦ by
        dsimp [g]; split_ifs with hn
        · positivity
        · have h1 : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hn
          simpa using mul_le_mul_of_nonneg_right (Real.one_le_rpow h1 hp) (sq_nonneg ‖ϕ n‖)) hsum

private lemma bessel_two_orthonormal_origin {ϕ₁ ϕ₂ : lp (fun _ : ℤ ↦ ℂ) 2}
    (h1 : ‖ϕ₁‖ = 1) (h2 : ‖ϕ₂‖ = 1) (horth : ⟪ϕ₁, ϕ₂⟫_ℂ = 0) :
    ‖ϕ₁ 0‖ ^ 2 + ‖ϕ₂ 0‖ ^ 2 ≤ 1 := by
  let e₀ : lp (fun _ : ℤ ↦ ℂ) 2 := lp.single 2 (0 : ℤ) (1 : ℂ)
  have he₀ : ‖e₀‖ = 1 := by
    have hp2 : (0 : ℝ≥0∞) < 2 := by norm_num
    simp [e₀, lp.norm_single hp2]
  let c₁ : ℂ := ⟪ϕ₁, e₀⟫_ℂ
  let c₂ : ℂ := ⟪ϕ₂, e₀⟫_ℂ
  let w : lp (fun _ : ℤ ↦ ℂ) 2 := e₀ - c₁ • ϕ₁ - c₂ • ϕ₂
  have horth' : ⟪ϕ₂, ϕ₁⟫_ℂ = 0 := by rw [← inner_conj_symm, horth, map_zero]
  have hself₁ : ⟪ϕ₁, ϕ₁⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, h1]; simp
  have hself₂ : ⟪ϕ₂, ϕ₂⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, h2]; simp
  have hself₀ : ⟪e₀, e₀⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, he₀]; simp
  have he₀_ϕ₁ : ⟪e₀, ϕ₁⟫_ℂ = starRingEnd ℂ c₁ := by rw [← inner_conj_symm]
  have he₀_ϕ₂ : ⟪e₀, ϕ₂⟫_ℂ = starRingEnd ℂ c₂ := by rw [← inner_conj_symm]
  have hww : ⟪w, w⟫_ℂ = ((1 - ‖c₁‖ ^ 2 - ‖c₂‖ ^ 2 : ℝ) : ℂ) := by
    simp only [w, inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
      hself₀, hself₁, hself₂, horth, horth', he₀_ϕ₁, he₀_ϕ₂, mul_zero, mul_one, sub_zero]
    have hc₁ : starRingEnd ℂ c₁ * c₁ = (‖c₁‖ ^ 2 : ℂ) := Complex.conj_mul' c₁
    have hc₂ : starRingEnd ℂ c₂ * c₂ = (‖c₂‖ ^ 2 : ℂ) := Complex.conj_mul' c₂
    push_cast
    linear_combination -hc₁ - hc₂
  have hre : 0 ≤ RCLike.re ⟪w, w⟫_ℂ := inner_self_nonneg
  rw [hww, RCLike.re_to_complex, Complex.ofReal_re] at hre
  have hn1 := norm_inner_single_sq ϕ₁ 0
  have hn2 := norm_inner_single_sq ϕ₂ 0
  linarith

/-- **Bessel unitarity lower bound for `propagator`.** For any self-adjoint bounded operator
$H \in \mathcal{B}(\ell^2(\mathbb{Z}; \mathbb{C}))$, $p \ge 0$, and $t \in \mathbb{R}$, whenever
the $p$-th position-moment series of $U_H(t)\delta_1$ and $U_H(t)\delta_2$ are summable, their sum
is at least $1$. -/
theorem one_le_add_positionMoment_propagator_single_one_two
    {H : lp (fun _ : ℤ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℤ ↦ ℂ) 2} (hH : IsSelfAdjoint H)
    {p : ℝ} (hp : 0 ≤ p) (t : ℝ)
    (hsum₁ : Summable fun n : ℤ ↦ |(n : ℝ)| ^ p * ‖propagator H t (lp.single 2 1 1) n‖ ^ 2)
    (hsum₂ : Summable fun n : ℤ ↦ |(n : ℝ)| ^ p * ‖propagator H t (lp.single 2 2 1) n‖ ^ 2) :
    1 ≤ positionMoment (propagator H t (lp.single 2 1 1)) p +
      positionMoment (propagator H t (lp.single 2 2 1)) p := by
  have hp2 : (0 : ℝ≥0∞) < 2 := by norm_num
  let ϕ₁ := propagator H t (lp.single 2 1 1)
  let ϕ₂ := propagator H t (lp.single 2 2 1)
  have hnorm₁ : ‖ϕ₁‖ = 1 := by rw [norm_propagator_apply hH]; simp [lp.norm_single hp2]
  have hnorm₂ : ‖ϕ₂‖ = 1 := by rw [norm_propagator_apply hH]; simp [lp.norm_single hp2]
  have horth : ⟪ϕ₁, ϕ₂⟫_ℂ = 0 := by
    rw [inner_propagator_apply hH, lp.inner_single_left,
      lp.single_apply_ne (E := fun _ : ℤ ↦ ℂ) 2 2 1 (by omega)]
    simp
  have hbessel := bessel_two_orthonormal_origin hnorm₁ hnorm₂ horth
  have hm₁ := norm_sq_sub_origin_le_positionMoment hp hsum₁
  have hm₂ := norm_sq_sub_origin_le_positionMoment hp hsum₂
  rw [hnorm₁, one_pow] at hm₁
  rw [hnorm₂, one_pow] at hm₂
  linarith

private lemma hasCompactSupport_lp_single (k : ℤ) (c : ℂ) :
    HasCompactSupport ((lp.single 2 k c : lp (fun _ : ℤ ↦ ℂ) 2) : ℤ → ℂ) := by
  refine HasCompactSupport.intro (K := {k}) isCompact_singleton fun n hn ↦ ?_
  rw [Set.mem_singleton_iff] at hn
  exact lp.single_apply_ne (E := fun _ : ℤ ↦ ℂ) 2 k c hn

/-- **Unconditional Bessel unitarity lower bound for `evolvedState`.** For every long-range
quasi-periodic Schrödinger operator, $p \ge 0$, and $t \in \mathbb{R}$,
$\mathrm{positionMoment}(\psi_{\delta_1}(t), p) +
\mathrm{positionMoment}(\psi_{\delta_2}(t), p) \ge 1$. -/
theorem one_le_add_positionMoment_evolvedState_single_one_two {d : Type*}
    (A : ℤ → ℤ → ℂ) {C₁ c₁ : ℝ} (hA : IsHoppingKernel A C₁ c₁)
    (V : UnitAddTorus d → ℝ) (hV : Continuous V) (lam : ℝ) (θ α : UnitAddTorus d)
    {p : ℝ} (hp : 0 ≤ p) (t : ℝ) :
    1 ≤ positionMoment (evolvedState A hA V hV lam θ α (lp.single 2 1 1) t) p +
      positionMoment (evolvedState A hA V hV lam θ α (lp.single 2 2 1) t) p :=
  one_le_add_positionMoment_propagator_single_one_two
    (isSelfAdjoint_operator A hA V hV lam θ α) hp t
    (summable_positionMoment_evolvedState A hA V hV lam θ α hp (hasCompactSupport_lp_single 1 1) t)
    (summable_positionMoment_evolvedState A hA V hV lam θ α hp (hasCompactSupport_lp_single 2 1) t)

end PaperLib.LongRangeSchrodinger
