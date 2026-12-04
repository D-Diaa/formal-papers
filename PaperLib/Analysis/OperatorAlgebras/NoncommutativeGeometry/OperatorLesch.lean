module

public import PaperLib.Analysis.OperatorAlgebras.NoncommutativeGeometry.LeschIntegral
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import TauCeti.Analysis.Normed.Algebra.HolomorphicFunctionalCalculus.Basic

import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Analysis.Contour.Cycle.Fubini

/-!
# Operator-Valued Lesch Integrals via Holomorphic Functional Calculus

Lifts the scalar Lesch rearrangement integral theory to complex Banach algebras and coercive
self-adjoint Hilbert-space operators whose spectrum lies in `openRightSector`.

## Main declarations

- `NoncommutativeGeometry.openRightSector`, `spectrum_subset_openRightSector_of_coercive`.
- `NoncommutativeGeometry.b0Op`, `invOneAddSq`, `continuous_b0Op_cos_sin`, `b0Op_cos_sin_eq_tan`,
  `pow_mul_invOneAddSq_pow_eq_holomorphicCalculusOn`.
- `NoncommutativeGeometry.leschIntegral3`, `integrableOn_leschIntegrand3`,
  `continuousOn_leschIntegral3`, `leschIntegral3_base_{1,2,3}`,
  `leschIntegral3_succ_beta_{1,2,3}`, `leschIntegral3_pf_{12,13,23}`, `leschIntegral3_zero_right`.
- `NoncommutativeGeometry.eq_zero_on_openRightSector_of_eq_zero_on_Ioi`,
  `differentiableOn_integral_mul_div_one_add_sq`, `integral_b0Op_eq_two_pi_mul_inv`,
  `LeschTerm{1,2,3}`, and `operator_lesch_{one,two,three}_vanish`.
-/

@[expose] public section

open Filter MeasureTheory Real Set TopologicalSpace
open scoped InnerProductSpace Interval Topology
namespace NoncommutativeGeometry

/-! ### Open right sector and coercive Hilbert-space spectra -/

section OpenRightSector
/-- The open right quarter-plane sector `{w : ℂ | 0 < w.re ∧ |w.im| < w.re}`. -/
def openRightSector : Opens ℂ :=
  ⟨{w : ℂ | 0 < w.re ∧ |w.im| < w.re},
    (isOpen_lt continuous_const Complex.continuous_re).inter
      (isOpen_lt (continuous_abs.comp Complex.continuous_im) Complex.continuous_re)⟩

/-- Membership characterization for `openRightSector`. -/
@[simp]
theorem mem_openRightSector {w : ℂ} : w ∈ openRightSector ↔ 0 < w.re ∧ |w.im| < w.re := Iff.rfl
/-- `openRightSector` is preconnected (being convex in `ℂ`). -/
theorem isPreconnected_openRightSector : IsPreconnected (openRightSector : Set ℂ) := by
  refine Convex.isPreconnected (show Convex ℝ (openRightSector : Set ℂ) from
    fun w₁ hw₁ w₂ hw₂ a b ha hb hab ↦ ?_)
  have h1 : 0 < a * w₁.re + b * w₂.re := by
    rcases eq_or_lt_of_le ha with rfl | _ <;> nlinarith [hw₁.1, hw₂.1]
  have h2 : |a * w₁.im + b * w₂.im| < a * w₁.re + b * w₂.re := by
    calc |a * w₁.im + b * w₂.im| ≤ |a * w₁.im| + |b * w₂.im| := abs_add_le _ _
      _ = a * |w₁.im| + b * |w₂.im| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
      _ < a * w₁.re + b * w₂.re := by
        rcases eq_or_lt_of_le ha with rfl | _ <;> nlinarith [hw₁.2, hw₂.2]
  exact ⟨by simpa [Complex.add_re, Complex.real_smul] using h1,
    by simpa [Complex.add_re, Complex.add_im, Complex.real_smul] using h2⟩
/-- Every strictly positive real number lies in `openRightSector`. -/
theorem ofReal_mem_openRightSector {x : ℝ} (hx : 0 < x) : (x : ℂ) ∈ openRightSector :=
  ⟨by simpa using hx, by simpa [abs_zero] using hx⟩
/-- Every element of `openRightSector` is nonzero. -/
theorem ne_zero_of_mem_openRightSector {w : ℂ} (hw : w ∈ openRightSector) : w ≠ 0 :=
  fun h ↦ by have := hw.1; simp [h] at this
/-- For `w ∈ openRightSector`, the square `w ^ 2` has strictly positive real part. -/
theorem sq_re_pos_of_mem_openRightSector {w : ℂ} (hw : w ∈ openRightSector) : 0 < (w ^ 2).re := by
  rw [show (w ^ 2).re = w.re ^ 2 - w.im ^ 2 by simp [sq, Complex.mul_re] ]
  nlinarith [abs_lt.mp hw.2]

/-- Lower bound `1 + z ^ 2 * (w ^ 2).re ≤ ‖1 + (z : ℂ) ^ 2 * w ^ 2‖` for `z : ℝ` and `w : ℂ`. -/
theorem one_add_sq_mul_sq_re_le_norm (z : ℝ) (w : ℂ) :
    1 + z ^ 2 * (w ^ 2).re ≤ ‖1 + (z : ℂ) ^ 2 * w ^ 2‖ :=
  (by rw [show (z : ℂ) ^ 2 = ((z ^ 2 : ℝ) : ℂ) by push_cast; rfl, Complex.add_re,
    Complex.one_re, Complex.re_ofReal_mul] : (1 + (z : ℂ) ^ 2 * w ^ 2).re = _) ▸
      Complex.re_le_norm _

/-- For any `z : ℝ` and `w ∈ openRightSector`, `1 + (z : ℂ) ^ 2 * w ^ 2 ≠ 0`. -/
theorem one_add_sq_mul_sq_ne_zero (z : ℝ) {w : ℂ} (hw : w ∈ openRightSector) :
    1 + (z : ℂ) ^ 2 * w ^ 2 ≠ 0 :=
  norm_pos_iff.mp ((by have := sq_re_pos_of_mem_openRightSector hw; positivity :
    0 < 1 + z ^ 2 * (w ^ 2).re).trans_le (one_add_sq_mul_sq_re_le_norm z w))
private lemma isUnit_of_numerical_range_bound {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (T : H →L[ℂ] H) {δ : ℝ} (hδ : 0 < δ)
    (hbound : ∀ x : H, δ * ‖x‖ ^ 2 ≤ ‖⟪x, T x⟫_ℂ‖) : IsUnit T := by
  have hnorm : ∀ x : H, δ * ‖x‖ ≤ ‖T x‖ := fun x ↦ by
    by_cases hx : x = 0
    · simp [hx]
    · have := (hbound x).trans (norm_inner_le_norm x (T x))
      have : 0 < ‖x‖ := norm_pos_iff.mpr hx; nlinarith
  have hinj : LinearMap.ker (T : H →ₗ[ℂ] H) = ⊥ :=
    LinearMap.ker_eq_bot'.mpr fun x hx ↦ norm_eq_zero.mp (le_antisymm (by
      change T x = 0 at hx; have := hnorm x; simp [hx] at this; nlinarith) (norm_nonneg x))
  have hclosed : IsClosed (LinearMap.range (T : H →ₗ[ℂ] H) : Set H) := by
    rw [← isSeqClosed_iff_isClosed]; intro u y hu hy; choose x hx using hu
    have hx' : ∀ n, T (x n) = u n := hx
    have hcauchy : CauchySeq x := Metric.cauchySeq_iff.mpr fun ε hε ↦ by
      obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hy.cauchySeq (δ * ε) (mul_pos hδ hε)
      refine ⟨N, fun m hm n hn ↦ ?_⟩
      have hd : ‖T (x m - x n)‖ < δ * ε := by
        rw [map_sub, hx' m, hx' n, ← dist_eq_norm]; exact hN m hm n hn
      have := hnorm (x m - x n); rw [dist_eq_norm]; nlinarith
    obtain ⟨x₀, hx₀⟩ := cauchySeq_tendsto_of_complete hcauchy
    have hTx : Tendsto u atTop (𝓝 (T x₀)) := by
      simpa only [Function.comp_def, hx'] using (T.continuous.tendsto x₀).comp hx₀
    exact ⟨x₀, tendsto_nhds_unique hTx hy⟩
  have hbot : (LinearMap.range (T : H →ₗ[ℂ] H))ᗮ = ⊥ := le_antisymm (fun y hy ↦ by
    have h0 : ⟪y, T y⟫_ℂ = 0 := by rw [← inner_conj_symm, hy (T y) ⟨y, rfl⟩, map_zero]
    have hle : δ * ‖y‖ ^ 2 ≤ 0 := by simpa [h0] using hbound y
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm (by nlinarith) (sq_nonneg _)))) bot_le
  let : CompleteSpace (LinearMap.range (T : H →ₗ[ℂ] H)) := hclosed.completeSpace_coe
  have hsurj : LinearMap.range (T : H →ₗ[ℂ] H) = ⊤ :=
    (Submodule.orthogonal_eq_bot_iff (K := LinearMap.range (T : H →ₗ[ℂ] H))).mp hbot
  let e := ContinuousLinearEquiv.ofBijective T hinj hsurj
  exact isUnit_iff_exists.mpr ⟨e.symm.toContinuousLinearMap,
    by ext x; exact ContinuousLinearEquiv.ofBijective_apply_symm_apply T hinj hsurj x,
    by ext x; exact ContinuousLinearEquiv.ofBijective_symm_apply_apply T hinj hsurj x⟩

/-- Every coercive self-adjoint bounded linear operator on a complex Hilbert space has spectrum
contained in `openRightSector`. -/
theorem spectrum_subset_openRightSector_of_coercive {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {k : H →L[ℂ] H} (hk : IsSelfAdjoint k)
    (hcoerc : ∃ c : ℝ, 0 < c ∧ ∀ x : H, c * ‖x‖ ^ 2 ≤ (⟪x, k x⟫_ℂ).re) :
    spectrum ℂ k ⊆ (openRightSector : Set ℂ) := by
  obtain ⟨c, hc, hle⟩ := hcoerc; intro z hz
  have him_k : ∀ x : H, (⟪x, k x⟫_ℂ).im = 0 := fun x ↦ Complex.conj_eq_iff_im.mp <| by
    rw [inner_conj_symm]; simpa [show ContinuousLinearMap.adjoint k = k from hk] using
      (ContinuousLinearMap.adjoint_inner_right k x x).symm
  by_contra hnot
  have hunit : IsUnit (k - z • (1 : H →L[ℂ] H)) := by
    by_cases him : z.im = 0
    · have hre : z.re ≤ 0 := by
        by_contra hpos; push Not at hpos; exact hnot ⟨hpos, by simp [him, hpos]⟩
      refine isUnit_of_numerical_range_bound (k - z • 1) hc fun x ↦ ?_
      have h1 : (⟪x, (k - z • (1 : H →L[ℂ] H)) x⟫_ℂ).re = (⟪x, k x⟫_ℂ).re - z.re * ‖x‖ ^ 2 := by
        simp [inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K, Complex.mul_re,
          ← Complex.ofReal_pow]
      exact (by nlinarith [hle x, sq_nonneg ‖x‖] : c * ‖x‖ ^ 2 ≤ _).trans
        (h1 ▸ Complex.re_le_norm _)
    · refine isUnit_of_numerical_range_bound (k - z • 1) (abs_pos.mpr him) fun x ↦ ?_
      have h1 : (⟪x, (k - z • (1 : H →L[ℂ] H)) x⟫_ℂ).im = -(z.im * ‖x‖ ^ 2) := by
        simp [inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K, Complex.mul_im,
          him_k x, ← Complex.ofReal_pow]
      exact (by rw [h1, abs_neg, abs_mul, abs_of_nonneg (sq_nonneg ‖x‖)] :
        |z.im| * ‖x‖ ^ 2 = |(⟪x, (k - z • (1 : H →L[ℂ] H)) x⟫_ℂ).im|).trans_le
          (Complex.abs_im_le_norm _)
  have hsub : algebraMap ℂ (H →L[ℂ] H) z - k = -(k - z • 1) := by
    rw [Algebra.algebraMap_eq_smul_one, neg_sub]
  exact spectrum.mem_iff.mp hz (hsub ▸ hunit.neg)
end OpenRightSector

/-! ### Positive-spectrum resolvents and holomorphic functional calculus -/

section BanachResolventsBasic
variable {B : Type*} [NormedRing B] [NormedAlgebra ℂ B]

/-- The anisotropic resolvent `b0Op k ξ₁ ξ₂ = (ξ₁² • 1 + ξ₂² • k²)⁻¹`. -/
noncomputable def b0Op (k : B) (ξ₁ ξ₂ : ℝ) : B :=
  Ring.inverse (((ξ₁ ^ 2 : ℝ) : ℂ) • (1 : B) + ((ξ₂ ^ 2 : ℝ) : ℂ) • k ^ 2)

/-- Unfolding lemma for `b0Op`. -/
theorem b0Op_def (k : B) (ξ₁ ξ₂ : ℝ) : b0Op k ξ₁ ξ₂ =
    Ring.inverse (((ξ₁ ^ 2 : ℝ) : ℂ) • (1 : B) + ((ξ₂ ^ 2 : ℝ) : ℂ) • k ^ 2) := rfl

/-- The half-line resolvent `invOneAddSq k z = (1 + z² • k²)⁻¹`. -/
noncomputable def invOneAddSq (k : B) (z : ℝ) : B :=
  Ring.inverse (1 + ((z ^ 2 : ℝ) : ℂ) • k ^ 2)

/-- Unfolding lemma for `invOneAddSq`. -/
theorem invOneAddSq_def (k : B) (z : ℝ) :
    invOneAddSq k z = Ring.inverse (1 + ((z ^ 2 : ℝ) : ℂ) • k ^ 2) := rfl

/-- An element whose spectrum lies in `openRightSector` is a unit. -/
theorem isUnit_of_spectrum_subset_openRightSector {k : B}
    (hk : spectrum ℂ k ⊆ (openRightSector : Set ℂ)) : IsUnit k := by
  have h0 : (0 : ℂ) ∉ spectrum ℂ k := fun h ↦ by have := (hk h).1; simp at this
  simpa using (spectrum.notMem_iff.mp h0).neg

/-- `k` commutes with `b0Op k ξ₁ ξ₂` for all `ξ₁, ξ₂ : ℝ`. -/
theorem commute_k_b0Op (k : B) (ξ₁ ξ₂ : ℝ) : Commute k (b0Op k ξ₁ ξ₂) := by
  let d : B := ((ξ₁ ^ 2 : ℝ) : ℂ) • (1 : B) + ((ξ₂ ^ 2 : ℝ) : ℂ) • k ^ 2
  have hcd : Commute k d := by
    simp only [Commute, SemiconjBy, d, mul_add, add_mul, mul_smul_comm, smul_mul_assoc,
      mul_one, one_mul, ← pow_succ, ← pow_succ']
  change Commute k (Ring.inverse d)
  by_cases hd : IsUnit d
  · rw [Commute, SemiconjBy]
    calc k * Ring.inverse d
        = Ring.inverse d * d * (k * Ring.inverse d) := by rw [Ring.inverse_mul_cancel d hd, one_mul]
      _ = Ring.inverse d * (d * k) * Ring.inverse d := by simp only [mul_assoc]
      _ = Ring.inverse d * (k * d) * Ring.inverse d := by rw [hcd.eq]
      _ = Ring.inverse d * k := by simp only [mul_assoc, Ring.mul_inverse_cancel d hd, mul_one]
  · rw [Ring.inverse_non_unit d hd]; exact Commute.zero_right k
end BanachResolventsBasic

section BanachResolventsComplete
variable {B : Type*} [NormedRing B] [NormedAlgebra ℂ B] [CompleteSpace B]
private lemma sq_add_sq_mul_sq_ne_zero {ξ₁ ξ₂ : ℝ} (hξ : (ξ₁, ξ₂) ≠ (0, 0)) {w : ℂ}
    (hw : w ∈ openRightSector) : ((ξ₁ ^ 2 : ℝ) : ℂ) + ((ξ₂ ^ 2 : ℝ) : ℂ) * w ^ 2 ≠ 0 := by
  have hre : (((ξ₁ ^ 2 : ℝ) : ℂ) + ((ξ₂ ^ 2 : ℝ) : ℂ) * w ^ 2).re =
      ξ₁ ^ 2 + ξ₂ ^ 2 * (w ^ 2).re := by
    rw [Complex.add_re, Complex.ofReal_re, Complex.re_ofReal_mul]
  have hpos : 0 < ξ₁ ^ 2 + ξ₂ ^ 2 * (w ^ 2).re := by
    have := sq_re_pos_of_mem_openRightSector hw
    by_cases h1 : ξ₁ = 0
    · have : 0 < ξ₂ ^ 2 := sq_pos_of_ne_zero fun h2 ↦ hξ (Prod.ext h1 h2); nlinarith
    · have : 0 < ξ₁ ^ 2 := sq_pos_of_ne_zero h1; nlinarith [sq_nonneg ξ₂]
  exact norm_pos_iff.mp (hpos.trans_le (hre ▸ Complex.re_le_norm _))
private lemma hfc_eval_quad (k : B) (hk : spectrum ℂ k ⊆ (openRightSector : Set ℂ)) (c₁ c₂ : ℂ) :
    TauCeti.holomorphicCalculusOn k openRightSector hk
      (TauCeti.HolomorphicFunctions.of openRightSector (fun w ↦ c₁ + c₂ * w ^ 2)
        ((differentiableOn_const c₁).add
          ((differentiableOn_const c₂).mul (differentiableOn_id.pow 2)))) =
      c₁ • (1 : B) + c₂ • k ^ 2 := by
  let p : Polynomial ℂ := Polynomial.C c₁ + Polynomial.C c₂ * Polynomial.X ^ 2
  have hp : TauCeti.HolomorphicFunctions.of openRightSector (fun w ↦ c₁ + c₂ * w ^ 2)
      ((differentiableOn_const c₁).add
        ((differentiableOn_const c₂).mul (differentiableOn_id.pow 2))) =
      TauCeti.HolomorphicFunctions.of openRightSector (fun w ↦ p.eval w)
        p.differentiable.differentiableOn := by apply Subtype.ext; ext w; simp [p]
  rw [hp, TauCeti.holomorphicCalculusOn_polynomial]; simp [p, Algebra.algebraMap_eq_smul_one]

/-- For `(ξ₁, ξ₂) ≠ (0, 0)` and `spectrum ℂ k ⊆ openRightSector`, `ξ₁² • 1 + ξ₂² • k²` is a
unit. -/
theorem isUnit_sq_smul_one_add_sq_smul_sq {k : B}
    (hk : spectrum ℂ k ⊆ (openRightSector : Set ℂ)) {ξ₁ ξ₂ : ℝ} (hξ : (ξ₁, ξ₂) ≠ (0, 0)) :
    IsUnit (((ξ₁ ^ 2 : ℝ) : ℂ) • (1 : B) + ((ξ₂ ^ 2 : ℝ) : ℂ) • k ^ 2) := by
  let d : ℂ → ℂ := fun w ↦ ((ξ₁ ^ 2 : ℝ) : ℂ) + ((ξ₂ ^ 2 : ℝ) : ℂ) * w ^ 2
  have hd : DifferentiableOn ℂ d openRightSector :=
    (differentiableOn_const _).add ((differentiableOn_const _).mul (differentiableOn_id.pow 2))
  let fd := TauCeti.HolomorphicFunctions.of openRightSector d hd
  let fi := TauCeti.HolomorphicFunctions.of openRightSector (fun w ↦ (d w)⁻¹)
    (hd.inv fun _ hw ↦ sq_add_sq_mul_sq_ne_zero hξ hw)
  have hmul : fd * fi = 1 := by
    apply Subtype.ext; ext w
    simp only [Subalgebra.coe_mul, Subalgebra.coe_one, ContinuousMap.coe_mul, ContinuousMap.coe_one,
      Pi.mul_apply, Pi.one_apply, TauCeti.HolomorphicFunctions.of_apply, fd, fi]
    exact mul_inv_cancel₀ (sq_add_sq_mul_sq_ne_zero hξ w.property)
  refine isUnit_iff_exists.mpr ⟨TauCeti.holomorphicCalculusOn k openRightSector hk fi, ?_, ?_⟩
  · rw [← hfc_eval_quad k hk, ← map_mul, hmul, map_one]
  · rw [← hfc_eval_quad k hk, ← map_mul, mul_comm, hmul, map_one]

/-- For every `z : ℝ` and `spectrum ℂ k ⊆ openRightSector`, `1 + z² • k²` is a unit. -/
theorem isUnit_one_add_sq_smul_sq {k : B}
    (hk : spectrum ℂ k ⊆ (openRightSector : Set ℂ)) (z : ℝ) :
    IsUnit (1 + ((z ^ 2 : ℝ) : ℂ) • k ^ 2) := by
  simpa using isUnit_sq_smul_one_add_sq_smul_sq hk
    (show ((1 : ℝ), z) ≠ (0, 0) from fun h ↦ one_ne_zero (congrArg Prod.fst h))

/-- For every `φ : ℝ` and `spectrum ℂ k ⊆ openRightSector`, `cos² φ • 1 + sin² φ • k²` is a
unit. -/
theorem isUnit_cos_sq_add_sin_sq_mul_sq {k : B}
    (hk : spectrum ℂ k ⊆ (openRightSector : Set ℂ)) (φ : ℝ) :
    IsUnit (((Real.cos φ ^ 2 : ℝ) : ℂ) • (1 : B) + ((Real.sin φ ^ 2 : ℝ) : ℂ) • k ^ 2) :=
  isUnit_sq_smul_one_add_sq_smul_sq hk fun h ↦ by
    have h1 := Real.cos_sq_add_sin_sq φ
    have hc : Real.cos φ = 0 := congrArg Prod.fst h
    have hs : Real.sin φ = 0 := congrArg Prod.snd h
    rw [hc, hs] at h1; norm_num at h1
/-- Left-inverse identity for `b0Op k ξ₁ ξ₂` when `(ξ₁, ξ₂) ≠ (0, 0)`. -/
theorem b0Op_mul_denom {k : B} (hk : spectrum ℂ k ⊆ (openRightSector : Set ℂ))
    {ξ₁ ξ₂ : ℝ} (hξ : (ξ₁, ξ₂) ≠ (0, 0)) :
    b0Op k ξ₁ ξ₂ * (((ξ₁ ^ 2 : ℝ) : ℂ) • (1 : B) + ((ξ₂ ^ 2 : ℝ) : ℂ) • k ^ 2) = 1 :=
  Ring.inverse_mul_cancel _ (isUnit_sq_smul_one_add_sq_smul_sq hk hξ)
/-- Right-inverse identity for `b0Op k ξ₁ ξ₂` when `(ξ₁, ξ₂) ≠ (0, 0)`. -/
theorem denom_mul_b0Op {k : B} (hk : spectrum ℂ k ⊆ (openRightSector : Set ℂ))
    {ξ₁ ξ₂ : ℝ} (hξ : (ξ₁, ξ₂) ≠ (0, 0)) :
    (((ξ₁ ^ 2 : ℝ) : ℂ) • (1 : B) + ((ξ₂ ^ 2 : ℝ) : ℂ) • k ^ 2) * b0Op k ξ₁ ξ₂ = 1 :=
  Ring.mul_inverse_cancel _ (isUnit_sq_smul_one_add_sq_smul_sq hk hξ)
/-- Continuity of `φ ↦ b0Op k (cos φ) (sin φ)` for `spectrum ℂ k ⊆ openRightSector`. -/
theorem continuous_b0Op_cos_sin {k : B} (hk : spectrum ℂ k ⊆ (openRightSector : Set ℂ)) :
    Continuous fun φ : ℝ ↦ b0Op k (Real.cos φ) (Real.sin φ) :=
  continuous_iff_continuousAt.mpr fun φ ↦ ContinuousAt.comp (g := Ring.inverse)
    (by simpa using NormedRing.inverse_continuousAt (isUnit_cos_sq_add_sin_sq_mul_sq hk φ).unit)
    (by fun_prop : Continuous fun θ : ℝ ↦
      ((Real.cos θ ^ 2 : ℝ) : ℂ) • (1 : B) + ((Real.sin θ ^ 2 : ℝ) : ℂ) • k ^ 2).continuousAt
/-- Tangent-substitution identity for `b0Op k (cos φ) (sin φ)` on `(0, π / 2)`. -/
theorem b0Op_cos_sin_eq_tan {k : B} (hk : spectrum ℂ k ⊆ (openRightSector : Set ℂ))
    {φ : ℝ} (hφ : φ ∈ Ioo 0 (π / 2)) :
    b0Op k (Real.cos φ) (Real.sin φ) =
      ((1 + Real.tan φ ^ 2 : ℝ) : ℂ) • invOneAddSq k (Real.tan φ) := by
  have hc : Real.cos φ ≠ 0 :=
    (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, hφ.1], hφ.2⟩).ne'
  have h1tan : 1 + Real.tan φ ^ 2 = (Real.cos φ ^ 2)⁻¹ := by
    rw [Real.tan_eq_sin_div_cos, div_pow, one_add_div (pow_ne_zero 2 hc),
      Real.cos_sq_add_sin_sq, inv_eq_one_div]
  have hfac : ((Real.cos φ ^ 2 : ℝ) : ℂ) • (1 : B) + ((Real.sin φ ^ 2 : ℝ) : ℂ) • k ^ 2 =
      ((Real.cos φ ^ 2 : ℝ) : ℂ) • (1 + ((Real.tan φ ^ 2 : ℝ) : ℂ) • k ^ 2) := by
    rw [smul_add, smul_smul]; congr 2
    rw [← Complex.ofReal_mul, Real.tan_eq_sin_div_cos, div_pow,
      mul_div_cancel₀ _ (pow_ne_zero 2 hc)]
  have hu := isUnit_cos_sq_add_sin_sq_mul_sq hk φ
  refine hu.mul_right_cancel ?_
  rw [b0Op_def, Ring.inverse_mul_cancel _ hu, hfac, smul_mul_smul_comm, invOneAddSq_def,
    Ring.inverse_mul_cancel _ (isUnit_one_add_sq_smul_sq hk _), ← Complex.ofReal_mul, h1tan,
    inv_mul_cancel₀ (pow_ne_zero 2 hc), Complex.ofReal_one, one_smul]

/-- The rational function `w ↦ w ^ a / (1 + z² w²) ^ m` is holomorphic on `openRightSector`. -/
theorem differentiableOn_pow_div_one_add_sq_pow (a m : ℕ) (z : ℝ) :
    DifferentiableOn ℂ (fun w : ℂ ↦ w ^ a / (1 + (z : ℂ) ^ 2 * w ^ 2) ^ m) openRightSector :=
  (differentiableOn_id.pow a).div
    (((differentiableOn_const 1).add
      ((differentiableOn_const ((z : ℂ) ^ 2)).mul (differentiableOn_id.pow 2))).pow m)
    fun _ hw ↦ pow_ne_zero m (one_add_sq_mul_sq_ne_zero z hw)

/-- Holomorphic functional calculus representation of `k ^ a * invOneAddSq k z ^ m`. -/
theorem pow_mul_invOneAddSq_pow_eq_holomorphicCalculusOn {k : B}
    (hk : spectrum ℂ k ⊆ (openRightSector : Set ℂ)) (a m : ℕ) (z : ℝ) :
    k ^ a * invOneAddSq k z ^ m =
      TauCeti.holomorphicCalculusOn k openRightSector hk
        (TauCeti.HolomorphicFunctions.of openRightSector
          (fun w ↦ w ^ a / (1 + (z : ℂ) ^ 2 * w ^ 2) ^ m)
          (differentiableOn_pow_div_one_add_sq_pow a m z)) := by
  let fd := TauCeti.HolomorphicFunctions.of openRightSector (fun w ↦ (1 : ℂ) + (z : ℂ) ^ 2 * w ^ 2)
    ((differentiableOn_const 1).add ((differentiableOn_const _).mul (differentiableOn_id.pow 2)))
  let f := TauCeti.HolomorphicFunctions.of openRightSector
    (fun w ↦ w ^ a / (1 + (z : ℂ) ^ 2 * w ^ 2) ^ m) (differentiableOn_pow_div_one_add_sq_pow a m z)
  let fid := TauCeti.HolomorphicFunctions.of openRightSector id differentiableOn_id
  have hmul : fd ^ m * f = fid ^ a := by
    apply Subtype.ext; ext w
    simp [fd, f, fid, mul_div_cancel₀ _ (pow_ne_zero m (one_add_sq_mul_sq_ne_zero z w.property))]
  have heq : (1 + ((z ^ 2 : ℝ) : ℂ) • k ^ 2) ^ m *
      TauCeti.holomorphicCalculusOn k openRightSector hk f = k ^ a := by
    have hd : TauCeti.holomorphicCalculusOn k openRightSector hk fd =
        1 + ((z ^ 2 : ℝ) : ℂ) • k ^ 2 := by
      simpa [fd, Complex.ofReal_pow] using hfc_eval_quad k hk 1 ((z : ℂ) ^ 2)
    rw [← hd, ← map_pow, ← map_mul, hmul, map_pow, TauCeti.holomorphicCalculusOn_id]
  have hu := isUnit_one_add_sq_smul_sq hk z
  have hinv : invOneAddSq k z ^ m * (1 + ((z ^ 2 : ℝ) : ℂ) • k ^ 2) ^ m = 1 := by
    have hc : Commute (invOneAddSq k z) (1 + ((z ^ 2 : ℝ) : ℂ) • k ^ 2) := by
      rw [Commute, SemiconjBy, invOneAddSq_def, Ring.inverse_mul_cancel _ hu,
        Ring.mul_inverse_cancel _ hu]
    rw [← hc.mul_pow, invOneAddSq_def, Ring.inverse_mul_cancel _ hu, one_pow]
  have hck : Commute (k ^ a) (invOneAddSq k z ^ m) := by
    have hb : invOneAddSq k z = b0Op k 1 z := by simp [invOneAddSq_def, b0Op_def]
    rw [hb]; exact ((commute_k_b0Op k 1 z).pow_left a).pow_right m
  rw [hck.eq, ← heq, ← mul_assoc, hinv, one_mul]
end BanachResolventsComplete

/-! ### Scalar three-factor Lesch integrals, continuity, and recurrences -/

section LeschIntegral3
/-- The scalar three-factor Lesch integral
`4 * ∫ z in Ioi 0, z ^ (2 * β) / ((1 + z² w₁²) ^ m₁ * (1 + z² w₂²) ^ m₂ * (1 + z² w₃²) ^ m₃)`. -/
noncomputable def leschIntegral3 (m₁ m₂ m₃ β : ℕ) (w₁ w₂ w₃ : ℝ) : ℝ :=
  4 * ∫ z in Ioi (0 : ℝ), z ^ (2 * β) /
    ((1 + z ^ 2 * w₁ ^ 2) ^ m₁ * (1 + z ^ 2 * w₂ ^ 2) ^ m₂ * (1 + z ^ 2 * w₃ ^ 2) ^ m₃)

/-- Unfolding lemma for `leschIntegral3`. -/
theorem leschIntegral3_def (m₁ m₂ m₃ β : ℕ) (w₁ w₂ w₃ : ℝ) :
    leschIntegral3 m₁ m₂ m₃ β w₁ w₂ w₃ = 4 * ∫ z in Ioi (0 : ℝ), z ^ (2 * β) /
      ((1 + z ^ 2 * w₁ ^ 2) ^ m₁ * (1 + z ^ 2 * w₂ ^ 2) ^ m₂ * (1 + z ^ 2 * w₃ ^ 2) ^ m₃) := rfl
private lemma pow_two_mul_nonneg (z : ℝ) (β : ℕ) : 0 ≤ z ^ (2 * β) := by rw [pow_mul]; positivity
private lemma integrableOn_inv_one_add_sq_Ioi :
    IntegrableOn (fun z : ℝ ↦ (1 + z ^ 2)⁻¹) (Ioi 0) := by
  simpa using integrableOn_leschIntegrand 1 0 0 one_pos zero_lt_one
private lemma lesch_dom_bound {m₁ m₂ m₃ β : ℕ} (hβ : β < m₁ + m₂ + m₃)
    {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) {z d₁ d₂ d₃ : ℝ}
    (h1 : 1 + z ^ 2 * δ ≤ d₁) (h2 : 1 + z ^ 2 * δ ≤ d₂) (h3 : 1 + z ^ 2 * δ ≤ d₃) :
    z ^ (2 * β) / (d₁ ^ m₁ * d₂ ^ m₂ * d₃ ^ m₃) ≤ (δ ^ (m₁ + m₂ + m₃))⁻¹ * (1 + z ^ 2)⁻¹ := by
  have hd : 0 < δ * (1 + z ^ 2) := by positivity
  have hle : δ * (1 + z ^ 2) ≤ 1 + z ^ 2 * δ := by nlinarith [sq_nonneg z]
  have hden : δ ^ (m₁ + m₂ + m₃) * (1 + z ^ 2) ^ (m₁ + m₂ + m₃) ≤ d₁ ^ m₁ * d₂ ^ m₂ * d₃ ^ m₃ := by
    rw [← mul_pow, pow_add, pow_add]
    have : 0 ≤ d₁ := hd.le.trans (hle.trans h1); have : 0 ≤ d₂ := hd.le.trans (hle.trans h2)
    have := pow_le_pow_left₀ hd.le (hle.trans h1) m₁
    have := pow_le_pow_left₀ hd.le (hle.trans h2) m₂
    have := pow_le_pow_left₀ hd.le (hle.trans h3) m₃; gcongr
  have hnum : z ^ (2 * β) * (1 + z ^ 2) ≤ (1 + z ^ 2) ^ (m₁ + m₂ + m₃) := by
    calc z ^ (2 * β) * (1 + z ^ 2) = (z ^ 2) ^ β * (1 + z ^ 2) := by rw [pow_mul]
      _ ≤ (1 + z ^ 2) ^ β * (1 + z ^ 2) := by gcongr; linarith
      _ = (1 + z ^ 2) ^ (β + 1) := (pow_succ _ β).symm
      _ ≤ (1 + z ^ 2) ^ (m₁ + m₂ + m₃) := pow_le_pow_right₀ (by linarith [sq_nonneg z]) hβ
  have hp : 0 < d₁ ^ m₁ * d₂ ^ m₂ * d₃ ^ m₃ :=
    (by positivity : 0 < δ ^ (m₁ + m₂ + m₃) * (1 + z ^ 2) ^ (m₁ + m₂ + m₃)).trans_le hden
  rw [← mul_inv, ← one_div, div_le_div_iff₀ hp (by positivity), one_mul]
  exact ((mul_le_mul_of_nonneg_left hnum (pow_nonneg hδ.le _)).trans hden).trans_eq' (by ring)

/-- Integrability of the three-factor Lesch integrand on `(0, ∞)` whenever `w₁, w₂, w₃ > 0` and
`β < m₁ + m₂ + m₃`. -/
theorem integrableOn_leschIntegrand3 (m₁ m₂ m₃ β : ℕ) {w₁ w₂ w₃ : ℝ}
    (hw₁ : 0 < w₁) (hw₂ : 0 < w₂) (hw₃ : 0 < w₃) (hβ : β < m₁ + m₂ + m₃) :
    IntegrableOn (fun z : ℝ ↦ z ^ (2 * β) /
      ((1 + z ^ 2 * w₁ ^ 2) ^ m₁ * (1 + z ^ 2 * w₂ ^ 2) ^ m₂ * (1 + z ^ 2 * w₃ ^ 2) ^ m₃))
      (Ioi 0) := by
  let δ : ℝ := min 1 (min (w₁ ^ 2) (min (w₂ ^ 2) (w₃ ^ 2)))
  have hδ : 0 < δ := lt_min one_pos (lt_min (sq_pos_of_pos hw₁)
    (lt_min (sq_pos_of_pos hw₂) (sq_pos_of_pos hw₃)))
  refine (integrableOn_inv_one_add_sq_Ioi.const_mul (δ ^ (m₁ + m₂ + m₃))⁻¹).mono'
    (Continuous.div (by fun_prop) (by fun_prop) fun z ↦ by positivity).aestronglyMeasurable
    (ae_of_all _ fun z ↦ ?_)
  rw [Real.norm_of_nonneg (div_nonneg (pow_two_mul_nonneg z β) (by positivity))]
  have h1 : δ ≤ w₁ ^ 2 := (min_le_right 1 _).trans (min_le_left _ _)
  have h2 : δ ≤ w₂ ^ 2 := (min_le_right 1 _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have h3 : δ ≤ w₃ ^ 2 := (min_le_right 1 _).trans ((min_le_right _ _).trans (min_le_right _ _))
  exact lesch_dom_bound hβ hδ (min_le_left _ _) (by nlinarith [sq_nonneg z])
    (by nlinarith [sq_nonneg z]) (by nlinarith [sq_nonneg z])

/-- Joint continuity of `leschIntegral3 m₁ m₂ m₃ β` on `(0, ∞)³` for `β < m₁ + m₂ + m₃`. -/
theorem continuousOn_leschIntegral3 (m₁ m₂ m₃ β : ℕ) (hβ : β < m₁ + m₂ + m₃) :
    ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ leschIntegral3 m₁ m₂ m₃ β p.1 p.2.1 p.2.2)
      (Ioi 0 ×ˢ Ioi 0 ×ˢ Ioi 0) := by
  rw [(isOpen_Ioi.prod (isOpen_Ioi.prod isOpen_Ioi)).continuousOn_iff]
  rintro ⟨w₁, w₂, w₃⟩ ⟨hw₁, hw₂, hw₃⟩
  dsimp only [leschIntegral3]; refine ContinuousAt.const_smul ?_ (4 : ℝ)
  let r : ℝ := min (w₁ / 2) (min (w₂ / 2) (w₃ / 2))
  have hr : 0 < r := lt_min (half_pos hw₁) (lt_min (half_pos hw₂) (half_pos hw₃))
  let δ : ℝ := min 1 (r ^ 2)
  have hδ : 0 < δ := lt_min one_pos (sq_pos_of_pos hr)
  have hU : Ioi r ×ˢ Ioi r ×ˢ Ioi r ∈ 𝓝 (w₁, w₂, w₃) :=
    (isOpen_Ioi.prod (isOpen_Ioi.prod isOpen_Ioi)).mem_nhds
      ⟨lt_of_le_of_lt (min_le_left _ _) (half_lt_self hw₁),
       lt_of_le_of_lt ((min_le_right _ _).trans (min_le_left _ _)) (half_lt_self hw₂),
       lt_of_le_of_lt ((min_le_right _ _).trans (min_le_right _ _)) (half_lt_self hw₃)⟩
  refine MeasureTheory.continuousAt_of_dominated
    (bound := fun z : ℝ ↦ (δ ^ (m₁ + m₂ + m₃))⁻¹ * (1 + z ^ 2)⁻¹)
    (Filter.eventually_of_mem hU fun _ _ ↦
      (Continuous.div (by fun_prop) (by fun_prop) fun _ ↦ by positivity).aestronglyMeasurable)
    ?_ (integrableOn_inv_one_add_sq_Ioi.const_mul _)
    (ae_of_all _ fun _ ↦ (Continuous.div (by fun_prop) (by fun_prop)
      fun _ : ℝ × ℝ × ℝ ↦ by positivity).continuousAt)
  filter_upwards [hU] with p hp; refine ae_of_all _ fun z ↦ ?_
  rw [Real.norm_of_nonneg (div_nonneg (pow_two_mul_nonneg z β) (by positivity))]
  have hb : ∀ {x : ℝ}, r < x → 1 + z ^ 2 * δ ≤ 1 + z ^ 2 * x ^ 2 := fun hx ↦ by
    nlinarith [(min_le_right 1 (r ^ 2)).trans (pow_le_pow_left₀ hr.le hx.le 2), sq_nonneg z]
  exact lesch_dom_bound hβ hδ (min_le_left _ _) (hb hp.1) (hb hp.2.1) (hb hp.2.2)
private lemma leschIntegral3_swap_12 (m₁ m₂ m₃ β : ℕ) (w₁ w₂ w₃ : ℝ) :
    leschIntegral3 m₁ m₂ m₃ β w₁ w₂ w₃ = leschIntegral3 m₂ m₁ m₃ β w₂ w₁ w₃ := by
  simp only [leschIntegral3_def]; congr 1
  exact setIntegral_congr_fun measurableSet_Ioi fun z _ ↦ by
    rw [mul_comm ((1 + z ^ 2 * w₁ ^ 2) ^ m₁)]
private lemma leschIntegral3_swap_23 (m₁ m₂ m₃ β : ℕ) (w₁ w₂ w₃ : ℝ) :
    leschIntegral3 m₁ m₂ m₃ β w₁ w₂ w₃ = leschIntegral3 m₁ m₃ m₂ β w₁ w₃ w₂ := by
  simp only [leschIntegral3_def]; congr 1
  exact setIntegral_congr_fun measurableSet_Ioi fun z _ ↦ by
    rw [mul_assoc, mul_comm ((1 + z ^ 2 * w₂ ^ 2) ^ m₂), ← mul_assoc]

/-- First-slot base evaluation `leschIntegral3 m 0 0 0 w₁ w₂ w₃ = leschIntegral m 0 0 1 / w₁`. -/
theorem leschIntegral3_base_1 (m : ℕ) {w₁ : ℝ} (hw₁ : 0 < w₁) (w₂ w₃ : ℝ) :
    leschIntegral3 m 0 0 0 w₁ w₂ w₃ = leschIntegral m 0 0 1 / w₁ := by
  rw [leschIntegral3_def, leschIntegral_def]
  have h1 : (fun z : ℝ ↦ z ^ (2 * 0) /
      ((1 + z ^ 2 * w₁ ^ 2) ^ m * (1 + z ^ 2 * w₂ ^ 2) ^ 0 * (1 + z ^ 2 * w₃ ^ 2) ^ 0)) =
      fun z : ℝ ↦ (1 + (w₁ * z) ^ 2)⁻¹ ^ m := by ext z; simp [mul_pow, mul_comm (w₁ ^ 2), inv_pow]
  have h2 : (fun u : ℝ ↦ u ^ (2 * 0) / ((1 + u ^ 2) ^ m * (1 + 1 ^ 2 * u ^ 2) ^ 0)) =
      fun u : ℝ ↦ (1 + u ^ 2)⁻¹ ^ m := by ext u; simp [inv_pow]
  rw [h1, h2, integral_comp_mul_left_Ioi (fun u : ℝ ↦ (1 + u ^ 2)⁻¹ ^ m) 0 hw₁,
    mul_zero, smul_eq_mul]; ring

/-- Second-slot base evaluation `leschIntegral3 0 m 0 0 w₁ w₂ w₃ = leschIntegral m 0 0 1 / w₂`. -/
theorem leschIntegral3_base_2 (m : ℕ) (w₁ : ℝ) {w₂ : ℝ} (hw₂ : 0 < w₂) (w₃ : ℝ) :
    leschIntegral3 0 m 0 0 w₁ w₂ w₃ = leschIntegral m 0 0 1 / w₂ := by
  rw [leschIntegral3_swap_12, leschIntegral3_base_1 m hw₂]

/-- Third-slot base evaluation `leschIntegral3 0 0 m 0 w₁ w₂ w₃ = leschIntegral m 0 0 1 / w₃`. -/
theorem leschIntegral3_base_3 (m : ℕ) (w₁ w₂ : ℝ) {w₃ : ℝ} (hw₃ : 0 < w₃) :
    leschIntegral3 0 0 m 0 w₁ w₂ w₃ = leschIntegral m 0 0 1 / w₃ := by
  rw [leschIntegral3_swap_23, leschIntegral3_base_2 m w₁ hw₃]

/-- First-slot beta-shift recurrence for `leschIntegral3`. -/
theorem leschIntegral3_succ_beta_1 (m₁ m₂ m₃ β : ℕ) {w₁ w₂ w₃ : ℝ}
    (hw₁ : 0 < w₁) (hw₂ : 0 < w₂) (hw₃ : 0 < w₃) (hβ : β < m₁ + m₂ + m₃) :
    w₁ ^ 2 * leschIntegral3 (m₁ + 1) m₂ m₃ (β + 1) w₁ w₂ w₃ =
      leschIntegral3 m₁ m₂ m₃ β w₁ w₂ w₃ - leschIntegral3 (m₁ + 1) m₂ m₃ β w₁ w₂ w₃ := by
  rw [leschIntegral3_def, leschIntegral3_def, leschIntegral3_def, ← mul_assoc,
    mul_comm (w₁ ^ 2) 4, mul_assoc, ← integral_const_mul]
  have hsp : ∀ z : ℝ, w₁ ^ 2 * (z ^ (2 * (β + 1)) / ((1 + z ^ 2 * w₁ ^ 2) ^ (m₁ + 1) *
      (1 + z ^ 2 * w₂ ^ 2) ^ m₂ * (1 + z ^ 2 * w₃ ^ 2) ^ m₃)) =
      z ^ (2 * β) / ((1 + z ^ 2 * w₁ ^ 2) ^ m₁ * (1 + z ^ 2 * w₂ ^ 2) ^ m₂ *
        (1 + z ^ 2 * w₃ ^ 2) ^ m₃) -
      z ^ (2 * β) / ((1 + z ^ 2 * w₁ ^ 2) ^ (m₁ + 1) * (1 + z ^ 2 * w₂ ^ 2) ^ m₂ *
        (1 + z ^ 2 * w₃ ^ 2) ^ m₃) := fun z ↦ by
    have ⟨_, _, _⟩ : (1 + z ^ 2 * w₁ ^ 2 : ℝ) ≠ 0 ∧ (1 + z ^ 2 * w₂ ^ 2 : ℝ) ≠ 0 ∧
        (1 + z ^ 2 * w₃ ^ 2 : ℝ) ≠ 0 := ⟨by positivity, by positivity, by positivity⟩
    rw [pow_succ _ m₁, show 2 * (β + 1) = 2 * β + 2 by ring, pow_add]; field_simp; ring
  simp_rw [hsp]
  rw [integral_sub (integrableOn_leschIntegrand3 m₁ m₂ m₃ β hw₁ hw₂ hw₃ hβ)
    (integrableOn_leschIntegrand3 (m₁ + 1) m₂ m₃ β hw₁ hw₂ hw₃ (by omega))]; ring

/-- Second-slot beta-shift recurrence for `leschIntegral3`. -/
theorem leschIntegral3_succ_beta_2 (m₁ m₂ m₃ β : ℕ) {w₁ w₂ w₃ : ℝ}
    (hw₁ : 0 < w₁) (hw₂ : 0 < w₂) (hw₃ : 0 < w₃) (hβ : β < m₁ + m₂ + m₃) :
    w₂ ^ 2 * leschIntegral3 m₁ (m₂ + 1) m₃ (β + 1) w₁ w₂ w₃ =
      leschIntegral3 m₁ m₂ m₃ β w₁ w₂ w₃ - leschIntegral3 m₁ (m₂ + 1) m₃ β w₁ w₂ w₃ := by
  rw [leschIntegral3_swap_12 m₁ (m₂ + 1), leschIntegral3_swap_12 m₁ m₂,
    leschIntegral3_swap_12 m₁ (m₂ + 1)]
  exact leschIntegral3_succ_beta_1 m₂ m₁ m₃ β hw₂ hw₁ hw₃ (by omega)

/-- Third-slot beta-shift recurrence for `leschIntegral3`. -/
theorem leschIntegral3_succ_beta_3 (m₁ m₂ m₃ β : ℕ) {w₁ w₂ w₃ : ℝ}
    (hw₁ : 0 < w₁) (hw₂ : 0 < w₂) (hw₃ : 0 < w₃) (hβ : β < m₁ + m₂ + m₃) :
    w₃ ^ 2 * leschIntegral3 m₁ m₂ (m₃ + 1) (β + 1) w₁ w₂ w₃ =
      leschIntegral3 m₁ m₂ m₃ β w₁ w₂ w₃ - leschIntegral3 m₁ m₂ (m₃ + 1) β w₁ w₂ w₃ := by
  rw [leschIntegral3_swap_23 m₁ m₂ (m₃ + 1), leschIntegral3_swap_23 m₁ m₂ m₃,
    leschIntegral3_swap_23 m₁ m₂ (m₃ + 1)]
  exact leschIntegral3_succ_beta_2 m₁ m₃ m₂ β hw₁ hw₃ hw₂ (by omega)

/-- Partial-fraction identity in slots 1 and 2 for `leschIntegral3` at `β = 0`. -/
theorem leschIntegral3_pf_12 (m₁ m₂ m₃ : ℕ) {w₁ w₂ w₃ : ℝ}
    (hw₁ : 0 < w₁) (hw₂ : 0 < w₂) (hw₃ : 0 < w₃) :
    (w₁ ^ 2 - w₂ ^ 2) * leschIntegral3 (m₁ + 1) (m₂ + 1) m₃ 0 w₁ w₂ w₃ =
      w₁ ^ 2 * leschIntegral3 (m₁ + 1) m₂ m₃ 0 w₁ w₂ w₃ -
        w₂ ^ 2 * leschIntegral3 m₁ (m₂ + 1) m₃ 0 w₁ w₂ w₃ := by
  rw [leschIntegral3_def, leschIntegral3_def, leschIntegral3_def, ← mul_assoc,
    mul_comm (w₁ ^ 2 - w₂ ^ 2) 4, mul_assoc, ← integral_const_mul]
  have hsp : ∀ z : ℝ, (w₁ ^ 2 - w₂ ^ 2) * (z ^ (2 * 0) / ((1 + z ^ 2 * w₁ ^ 2) ^ (m₁ + 1) *
      (1 + z ^ 2 * w₂ ^ 2) ^ (m₂ + 1) * (1 + z ^ 2 * w₃ ^ 2) ^ m₃)) =
      w₁ ^ 2 * (z ^ (2 * 0) / ((1 + z ^ 2 * w₁ ^ 2) ^ (m₁ + 1) * (1 + z ^ 2 * w₂ ^ 2) ^ m₂ *
        (1 + z ^ 2 * w₃ ^ 2) ^ m₃)) -
      w₂ ^ 2 * (z ^ (2 * 0) / ((1 + z ^ 2 * w₁ ^ 2) ^ m₁ * (1 + z ^ 2 * w₂ ^ 2) ^ (m₂ + 1) *
        (1 + z ^ 2 * w₃ ^ 2) ^ m₃)) := fun z ↦ by
    have ⟨_, _, _⟩ : (1 + z ^ 2 * w₁ ^ 2 : ℝ) ≠ 0 ∧ (1 + z ^ 2 * w₂ ^ 2 : ℝ) ≠ 0 ∧
        (1 + z ^ 2 * w₃ ^ 2 : ℝ) ≠ 0 := ⟨by positivity, by positivity, by positivity⟩
    rw [pow_succ _ m₁, pow_succ _ m₂]; field_simp; ring
  simp_rw [hsp]
  rw [integral_sub ((integrableOn_leschIntegrand3 (m₁ + 1) m₂ m₃ 0 hw₁ hw₂ hw₃ (by omega)).const_mul
      _) ((integrableOn_leschIntegrand3 m₁ (m₂ + 1) m₃ 0 hw₁ hw₂ hw₃ (by omega)).const_mul _),
    integral_const_mul, integral_const_mul]; ring

/-- Partial-fraction identity in slots 1 and 3 for `leschIntegral3` at `β = 0`. -/
theorem leschIntegral3_pf_13 (m₁ m₂ m₃ : ℕ) {w₁ w₂ w₃ : ℝ}
    (hw₁ : 0 < w₁) (hw₂ : 0 < w₂) (hw₃ : 0 < w₃) :
    (w₁ ^ 2 - w₃ ^ 2) * leschIntegral3 (m₁ + 1) m₂ (m₃ + 1) 0 w₁ w₂ w₃ =
      w₁ ^ 2 * leschIntegral3 (m₁ + 1) m₂ m₃ 0 w₁ w₂ w₃ -
        w₃ ^ 2 * leschIntegral3 m₁ m₂ (m₃ + 1) 0 w₁ w₂ w₃ := by
  rw [leschIntegral3_swap_23 (m₁ + 1) m₂ (m₃ + 1), leschIntegral3_swap_23 (m₁ + 1) m₂ m₃,
    leschIntegral3_swap_23 m₁ m₂ (m₃ + 1)]
  exact leschIntegral3_pf_12 m₁ m₃ m₂ hw₁ hw₃ hw₂

/-- Partial-fraction identity in slots 2 and 3 for `leschIntegral3` at `β = 0`. -/
theorem leschIntegral3_pf_23 (m₁ m₂ m₃ : ℕ) {w₁ w₂ w₃ : ℝ}
    (hw₁ : 0 < w₁) (hw₂ : 0 < w₂) (hw₃ : 0 < w₃) :
    (w₂ ^ 2 - w₃ ^ 2) * leschIntegral3 m₁ (m₂ + 1) (m₃ + 1) 0 w₁ w₂ w₃ =
      w₂ ^ 2 * leschIntegral3 m₁ (m₂ + 1) m₃ 0 w₁ w₂ w₃ -
        w₃ ^ 2 * leschIntegral3 m₁ m₂ (m₃ + 1) 0 w₁ w₂ w₃ := by
  rw [leschIntegral3_swap_12 m₁ (m₂ + 1) (m₃ + 1), leschIntegral3_swap_12 m₁ (m₂ + 1) m₃,
    leschIntegral3_swap_12 m₁ m₂ (m₃ + 1)]
  exact leschIntegral3_pf_13 m₂ m₁ m₃ hw₂ hw₁ hw₃

/-- Reduction of `leschIntegral3 m₁ m₂ 0 β w₁ w₂ w₃` to the two-factor `leschIntegral`. -/
theorem leschIntegral3_zero_right (m₁ m₂ β : ℕ) {w₁ : ℝ} (hw₁ : 0 < w₁) (w₂ w₃ : ℝ) :
    leschIntegral3 m₁ m₂ 0 β w₁ w₂ w₃ =
      w₁ ^ (-(2 * β + 1 : ℤ)) * leschIntegral m₁ m₂ β (w₂ / w₁) := by
  rw [leschIntegral3_def, leschIntegral_def]
  have heq : (fun z : ℝ ↦ z ^ (2 * β) /
      ((1 + z ^ 2 * w₁ ^ 2) ^ m₁ * (1 + z ^ 2 * w₂ ^ 2) ^ m₂ * (1 + z ^ 2 * w₃ ^ 2) ^ 0)) =
      fun z : ℝ ↦ w₁ ^ (-(2 * β : ℤ)) * ((w₁ * z) ^ (2 * β) /
        ((1 + (w₁ * z) ^ 2) ^ m₁ * (1 + (w₂ / w₁) ^ 2 * (w₁ * z) ^ 2) ^ m₂)) := by
    ext z
    have hnum : w₁ ^ (-(2 * β : ℤ)) * (w₁ * z) ^ (2 * β) = z ^ (2 * β) := by
      rw [mul_pow, show -(2 * β : ℤ) = -((2 * β : ℕ) : ℤ) by push_cast; rfl,
        zpow_neg, zpow_natCast, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hw₁.ne'), one_mul]
    have h2 : (w₂ / w₁) ^ 2 * (w₁ * z) ^ 2 = z ^ 2 * w₂ ^ 2 := by field_simp [hw₁.ne']
    rw [pow_zero, mul_one, mul_div_assoc', hnum, show z ^ 2 * w₁ ^ 2 = (w₁ * z) ^ 2 by ring, h2]
  rw [heq, integral_const_mul, integral_comp_mul_left_Ioi (fun u : ℝ ↦ u ^ (2 * β) /
      ((1 + u ^ 2) ^ m₁ * (1 + (w₂ / w₁) ^ 2 * u ^ 2) ^ m₂)) 0 hw₁, mul_zero, smul_eq_mul]
  have hpow : w₁ ^ (-(2 * β : ℤ)) * w₁⁻¹ = w₁ ^ (-(2 * β + 1 : ℤ)) := by
    rw [← zpow_neg_one, ← zpow_add₀ hw₁.ne']; congr 1; omega
  rw [← hpow]; ring
end LeschIntegral3

/-! ### Analytic continuation, contour Fubini, and operator Lesch theorems -/

section OperatorLesch
open TauCeti.Contour
private lemma real_smul_eq_ofReal_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (r : ℝ) (x : E) : r • x = (r : ℂ) • x := by
  rw [RCLike.real_smul_eq_coe_smul (K := ℂ), RCLike.ofReal_eq_complex_ofReal]
private lemma eq_zero_on_openRightSector_of_eq_zero_on_Ioi_gt {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f openRightSector) {M : ℝ} (hM : 0 ≤ M)
    (hreal : ∀ x : ℝ, M < x → f x = 0) : ∀ w ∈ openRightSector, f w = 0 := by
  let a : ℝ := M + 1
  have ha : (a : ℂ) ∈ openRightSector := ofReal_mem_openRightSector (by linarith)
  have hcl : (a : ℂ) ∈ closure ({z : ℂ | f z = 0} \ {(a : ℂ)}) :=
    Metric.mem_closure_iff.mpr fun ε hε ↦
      ⟨((a + ε / 2 : ℝ) : ℂ), ⟨hreal (a + ε / 2) (by dsimp [a]; linarith),
        fun h ↦ by linarith [Complex.ofReal_injective h]⟩, by
          rw [dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
            show a - (a + ε / 2) = -(ε / 2) by ring, abs_neg, abs_of_pos (half_pos hε)]
          linarith⟩
  exact fun w hw ↦
    (hf.analyticOnNhd openRightSector.isOpen).eqOn_zero_of_preconnected_of_mem_closure
      isPreconnected_openRightSector ha hcl hw

/-- One-dimensional complex identity theorem on `openRightSector`: a holomorphic function on
`openRightSector` vanishing on `(0, ∞)` vanishes identically on `openRightSector`. -/
theorem eq_zero_on_openRightSector_of_eq_zero_on_Ioi {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f openRightSector) (hreal : ∀ x : ℝ, 0 < x → f x = 0) :
    ∀ w ∈ openRightSector, f w = 0 :=
  eq_zero_on_openRightSector_of_eq_zero_on_Ioi_gt hf le_rfl hreal

/-- Holomorphy under the half-line integral sign on `openRightSector` for the kernel
`w ↦ w ^ a / (1 + z² w²) ^ m`. -/
theorem differentiableOn_integral_mul_div_one_add_sq (a m : ℕ) {g : ℝ → ℂ}
    (hg_meas : AEStronglyMeasurable g (volume.restrict (Ioi (0 : ℝ))))
    (hg_int : IntegrableOn (fun z : ℝ ↦ ‖g z‖ / (1 + z ^ 2) ^ m) (Ioi 0)) :
    DifferentiableOn ℂ
      (fun w : ℂ ↦ ∫ z in Ioi (0 : ℝ), g z * (w ^ a / (1 + (z : ℂ) ^ 2 * w ^ 2) ^ m))
      openRightSector := by
  intro w₀ hw₀
  have hre0 := sq_re_pos_of_mem_openRightSector hw₀
  let δ : ℝ := min 1 ((w₀ ^ 2).re / 2)
  have hδ : 0 < δ := lt_min one_pos (half_pos hre0)
  have hδ1 : δ ≤ 1 := min_le_left _ _
  have hnhds : (openRightSector : Set ℂ) ∩ {w : ℂ | δ < (w ^ 2).re} ∈ 𝓝 w₀ :=
    (openRightSector.isOpen.inter (isOpen_lt continuous_const
      (Complex.continuous_re.comp (continuous_pow 2)))).mem_nhds
      ⟨hw₀, lt_of_le_of_lt (min_le_right _ _) (half_lt_self hre0)⟩
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hnhds
  let R : ℝ := ‖w₀‖ + r
  have hbn : ∀ w ∈ Metric.ball w₀ r, ‖w‖ ≤ R := fun w hw ↦ by
    have : ‖w - w₀‖ < r := dist_eq_norm w w₀ ▸ Metric.mem_ball.mp hw
    linarith [norm_le_norm_sub_add w w₀]
  have hbd : ∀ w ∈ Metric.ball w₀ r, ∀ z : ℝ, δ * (1 + z ^ 2) ≤ ‖1 + (z : ℂ) ^ 2 * w ^ 2‖ :=
    fun w hw z ↦ by
      have hrew : δ < (w ^ 2).re := (hball hw).2
      exact (by nlinarith [sq_nonneg z] : δ * (1 + z ^ 2) ≤ 1 + z ^ 2 * (w ^ 2).re).trans
        (one_add_sq_mul_sq_re_le_norm z w)
  let F : ℂ → ℝ → ℂ := fun w z ↦ g z * (w ^ a / (1 + (z : ℂ) ^ 2 * w ^ 2) ^ m)
  let F' : ℂ → ℝ → ℂ := fun w z ↦ g z * ((a : ℂ) * w ^ (a - 1) / (1 + (z : ℂ) ^ 2 * w ^ 2) ^ m -
    2 * (m : ℂ) * w ^ (a + 1) * (z : ℂ) ^ 2 / (1 + (z : ℂ) ^ 2 * w ^ 2) ^ (m + 1))
  let C : ℝ := ((a : ℝ) * R ^ (a - 1) + 2 * (m : ℝ) * R ^ (a + 1) * δ⁻¹) / δ ^ m
  have hFm : ∀ w ∈ Metric.ball w₀ r, AEStronglyMeasurable (F w) (volume.restrict (Ioi 0)) :=
    fun w hw ↦ hg_meas.mul (Continuous.div continuous_const (by fun_prop) fun z ↦
      pow_ne_zero m (one_add_sq_mul_sq_ne_zero z (hball hw).1)).aestronglyMeasurable
  have hF0 : Integrable (F w₀) (volume.restrict (Ioi 0)) := by
    refine (hg_int.const_mul (R ^ a / δ ^ m)).mono' (hFm w₀ (Metric.mem_ball_self hr))
      (ae_of_all _ fun z ↦ ?_)
    have hdp : δ ^ m * (1 + z ^ 2) ^ m ≤ ‖(1 + (z : ℂ) ^ 2 * w₀ ^ 2) ^ m‖ := by
      rw [norm_pow, ← mul_pow]
      exact pow_le_pow_left₀ (by positivity) (hbd _ (Metric.mem_ball_self hr) z) m
    have hwR : ‖w₀ ^ a‖ ≤ R ^ a :=
      norm_pow w₀ a ▸ pow_le_pow_left₀ (norm_nonneg _) (hbn _ (Metric.mem_ball_self hr)) a
    rw [norm_mul, norm_div]
    calc ‖g z‖ * (‖w₀ ^ a‖ / ‖(1 + (z : ℂ) ^ 2 * w₀ ^ 2) ^ m‖)
        ≤ ‖g z‖ * (R ^ a / (δ ^ m * (1 + z ^ 2) ^ m)) := by gcongr
      _ = R ^ a / δ ^ m * (‖g z‖ / (1 + z ^ 2) ^ m) := by ring
  have hF'm : AEStronglyMeasurable (F' w₀) (volume.restrict (Ioi 0)) := hg_meas.mul
    ((Continuous.div continuous_const (by fun_prop) fun z ↦
        pow_ne_zero m (one_add_sq_mul_sq_ne_zero z hw₀)).sub
      (Continuous.div (by fun_prop) (by fun_prop) fun z ↦
        pow_ne_zero (m + 1) (one_add_sq_mul_sq_ne_zero z hw₀))).aestronglyMeasurable
  have hdiff : ∀ z : ℝ, ∀ w ∈ Metric.ball w₀ r, HasDerivAt (F · z) (F' w z) w := fun z w hw ↦ by
    have hd_ne := one_add_sq_mul_sq_ne_zero z (hball hw).1
    have hdm : HasDerivAt (fun u : ℂ ↦ (1 + (z : ℂ) ^ 2 * u ^ 2) ^ m)
        ((m : ℂ) * (1 + (z : ℂ) ^ 2 * w ^ 2) ^ (m - 1) * ((z : ℂ) ^ 2 * (2 * w))) w := by
      simpa only [Function.comp_def] using (hasDerivAt_pow m _).comp w
        (by simpa using ((hasDerivAt_pow 2 w).const_mul ((z : ℂ) ^ 2)).const_add (1 : ℂ))
    refine (((hasDerivAt_pow a w).div hdm (pow_ne_zero m hd_ne)).const_mul (g z)).congr_deriv ?_
    dsimp only [F']; congr 1; cases m with
    | zero => simp
    | succ m' =>
      simp only [Nat.add_sub_cancel]; field_simp [hd_ne]
      rw [pow_succ (1 + (z : ℂ) ^ 2 * w ^ 2) m', pow_succ w a]; ring
  have hbound : ∀ z : ℝ, ∀ w ∈ Metric.ball w₀ r, ‖F' w z‖ ≤ C * (‖g z‖ / (1 + z ^ 2) ^ m) :=
    fun z w hw ↦ by
      have hdw := hbd w hw z
      have hdp : δ ^ m * (1 + z ^ 2) ^ m ≤ ‖(1 + (z : ℂ) ^ 2 * w ^ 2) ^ m‖ := by
        rw [norm_pow, ← mul_pow]; exact pow_le_pow_left₀ (by positivity) hdw m
      have hrat : ‖(z : ℂ) ^ 2‖ / ‖1 + (z : ℂ) ^ 2 * w ^ 2‖ ≤ δ⁻¹ := by
        have hrew : δ < (w ^ 2).re := (hball hw).2
        rw [norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs,
          div_le_iff₀ ((by positivity : 0 < δ * (1 + z ^ 2)).trans_le hdw),
          inv_mul_eq_div, le_div_iff₀ hδ]
        exact (by nlinarith [sq_nonneg z] : z ^ 2 * δ ≤ 1 + z ^ 2 * (w ^ 2).re).trans
          (one_add_sq_mul_sq_re_le_norm z w)
      have hw1 : ‖w ^ (a - 1)‖ ≤ R ^ (a - 1) :=
        norm_pow w _ ▸ pow_le_pow_left₀ (norm_nonneg _) (hbn w hw) _
      have hw2 : ‖w ^ (a + 1)‖ ≤ R ^ (a + 1) :=
        norm_pow w _ ▸ pow_le_pow_left₀ (norm_nonneg _) (hbn w hw) _
      have ht1 : ‖(a : ℂ) * w ^ (a - 1) / (1 + (z : ℂ) ^ 2 * w ^ 2) ^ m‖ ≤
          (a : ℝ) * R ^ (a - 1) / (δ ^ m * (1 + z ^ 2) ^ m) := by
        rw [norm_div, norm_mul, Complex.norm_natCast]; gcongr
      have ht2 : ‖2 * (m : ℂ) * w ^ (a + 1) * (z : ℂ) ^ 2 /
            (1 + (z : ℂ) ^ 2 * w ^ 2) ^ (m + 1)‖ ≤
          2 * (m : ℝ) * R ^ (a + 1) * δ⁻¹ / (δ ^ m * (1 + z ^ 2) ^ m) := by
        rw [pow_succ _ m, norm_div, norm_mul, norm_mul, norm_mul, norm_mul,
          show ‖(2 : ℂ)‖ = 2 by norm_num, Complex.norm_natCast]
        calc 2 * (m : ℝ) * ‖w ^ (a + 1)‖ * ‖(z : ℂ) ^ 2‖ /
              (‖(1 + (z : ℂ) ^ 2 * w ^ 2) ^ m‖ * ‖1 + (z : ℂ) ^ 2 * w ^ 2‖)
            = (2 * (m : ℝ) * ‖w ^ (a + 1)‖) * (‖(z : ℂ) ^ 2‖ / ‖1 + (z : ℂ) ^ 2 * w ^ 2‖) /
                ‖(1 + (z : ℂ) ^ 2 * w ^ 2) ^ m‖ := by ring
          _ ≤ (2 * (m : ℝ) * R ^ (a + 1)) * δ⁻¹ / (δ ^ m * (1 + z ^ 2) ^ m) := by gcongr
          _ = _ := by ring
      rw [norm_mul]
      calc ‖g z‖ * ‖_ - _‖
          ≤ ‖g z‖ * ((a : ℝ) * R ^ (a - 1) / (δ ^ m * (1 + z ^ 2) ^ m) +
              2 * (m : ℝ) * R ^ (a + 1) * δ⁻¹ / (δ ^ m * (1 + z ^ 2) ^ m)) := by
              gcongr; exact (norm_sub_le _ _).trans (add_le_add ht1 ht2)
        _ = C * (‖g z‖ / (1 + z ^ 2) ^ m) := by dsimp only [C]; ring
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds w₀ hr)
    (Filter.eventually_of_mem (Metric.ball_mem_nhds w₀ hr) hFm) hF0 hF'm
    (ae_of_all _ hbound) (hg_int.const_mul C) (ae_of_all _ hdiff)).2.differentiableAt
    |>.differentiableWithinAt
private lemma continuousOn_cycle_integral_of_bound {X E : Type*} [TopologicalSpace X]
    [FirstCountableTopology X] [NormedAddCommGroup E] [NormedSpace ℂ E]
    {S : Set X} {C : Cycle} {H : X → ℂ → E} {M : ℝ}
    (hH : ContinuousOn (fun p : X × ℂ ↦ H p.1 p.2) (S ×ˢ Cycle.trace C))
    (hM : ∀ x ∈ S, ∀ w ∈ Cycle.trace C, ‖H x w‖ ≤ M) :
    ContinuousOn (fun x ↦ Cycle.integral (H x) C) S := by
  simp_rw [Cycle.integral_eq_sum_support]
  refine continuousOn_finsetSum _ fun γ hγ ↦ ContinuousOn.zsmul (fun x₀ hx₀ ↦ ?_) _
  have hcomp : ContinuousOn (fun p : X × ℝ ↦ H p.1 (γ p.2)) (S ×ˢ uIcc γ.a γ.b) :=
    hH.comp (continuousOn_fst.prodMk (γ.continuousOn.comp continuousOn_snd
      fun _ hp ↦ (mem_prod.mp hp).2))
      fun p hp ↦ ⟨(mem_prod.mp hp).1, Cycle.mem_trace_iff.mpr ⟨γ, hγ, p.2, (mem_prod.mp hp).2, rfl⟩⟩
  refine intervalIntegral.continuousWithinAt_of_dominated_interval
    (bound := fun t ↦ ‖deriv γ t‖ * M)
    (Filter.eventually_of_mem self_mem_nhdsWithin fun x hx ↦
      γ.intervalIntegrable_deriv.def'.aestronglyMeasurable.smul
        (((hcomp.comp (continuousOn_const.prodMk continuousOn_id) fun t ht ↦ ⟨hx, ht⟩).mono
          uIoc_subset_uIcc).aestronglyMeasurable measurableSet_uIoc))
    (Filter.eventually_of_mem self_mem_nhdsWithin fun x hx ↦ ae_of_all _ fun t ht ↦ by
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_left
        (hM x hx (γ t) (Cycle.mem_trace_iff.mpr ⟨γ, hγ, t, uIoc_subset_uIcc ht, rfl⟩))
        (norm_nonneg _))
    (γ.intervalIntegrable_deriv.norm.mul_const M)
    (ae_of_all _ fun t ht ↦ continuousWithinAt_const.smul
      ((hcomp.comp (continuous_id.prodMk continuous_const).continuousOn
        fun x hx ↦ ⟨hx, uIoc_subset_uIcc ht⟩).continuousWithinAt hx₀))
private lemma integral_Ioi_cycle_swap {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {C : Cycle} {G : ℝ → ℂ → E}
    (hcont : ContinuousOn (fun p : ℝ × ℂ ↦ G p.1 p.2) (Ioi (0 : ℝ) ×ˢ Cycle.trace C))
    (hdom : ∃ g : ℝ → ℝ, IntegrableOn g (Ioi 0) ∧
      ∀ z ∈ Ioi (0 : ℝ), ∀ w ∈ Cycle.trace C, ‖G z w‖ ≤ g z) :
    ∫ z in Ioi (0 : ℝ), Cycle.integral (G z) C =
      Cycle.integral (fun w ↦ ∫ z in Ioi (0 : ℝ), G z w) C := by
  obtain ⟨g, hg_int, hg_bound⟩ := hdom
  have hprod : ∀ γ ∈ FreeAbelianGroup.support C,
      Integrable (Function.uncurry fun t z ↦ deriv γ t • G z (γ t))
        ((volume.restrict (Ι γ.a γ.b)).prod (volume.restrict (Ioi 0))) := fun γ hγ ↦ by
    have hG_cont : ContinuousOn (fun p : ℝ × ℝ ↦ G p.2 (γ p.1)) (uIcc γ.a γ.b ×ˢ Ioi 0) :=
      hcont.comp (continuousOn_snd.prodMk (γ.continuousOn.comp continuousOn_fst
        fun _ hp ↦ (mem_prod.mp hp).1)) fun p hp ↦
          ⟨(mem_prod.mp hp).2, Cycle.mem_trace_iff.mpr ⟨γ, hγ, p.1, (mem_prod.mp hp).1, rfl⟩⟩
    have hG_meas : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ G p.2 (γ p.1))
        ((volume.restrict (Ι γ.a γ.b)).prod (volume.restrict (Ioi 0))) := by
      rw [Measure.prod_restrict]
      exact (hG_cont.mono (prod_mono uIoc_subset_uIcc Subset.rfl)).aestronglyMeasurable
        (measurableSet_uIoc.prod measurableSet_Ioi)
    refine (γ.intervalIntegrable_deriv.norm.def'.mul_prod hg_int).mono'
      (γ.intervalIntegrable_deriv.def'.aestronglyMeasurable.comp_fst.smul hG_meas) ?_
    rw [Measure.prod_restrict]
    filter_upwards [ae_restrict_mem (measurableSet_uIoc.prod measurableSet_Ioi)] with p hp
    rw [Function.uncurry_apply_pair, norm_smul]
    exact mul_le_mul_of_nonneg_left
      (hg_bound p.2 hp.2 (γ p.1) (Cycle.mem_trace_iff.mpr ⟨γ, hγ, p.1, uIoc_subset_uIcc hp.1, rfl⟩))
      (norm_nonneg _)
  have hint_z : ∀ γ ∈ FreeAbelianGroup.support C, IntegrableOn (fun z ↦ FreeAbelianGroup.coeff γ C •
      ∫ t in γ.a..γ.b, deriv γ t • G z (γ t)) (Ioi 0) := fun γ hγ ↦ by
    have h2 : IntegrableOn (fun z ↦ ∫ t in γ.a..γ.b, deriv γ t • G z (γ t)) (Ioi 0) :=
      (((hprod γ hγ).integral_prod_right).smul (if γ.a ≤ γ.b then (1 : ℝ) else -1)).congr
        (ae_of_all _ fun z ↦ by simp [intervalIntegral.intervalIntegral_eq_integral_uIoc])
    have h3 : IntegrableOn (fun z ↦ (FreeAbelianGroup.coeff γ C : ℂ) •
        ∫ t in γ.a..γ.b, deriv γ t • G z (γ t)) (Ioi 0) := h2.smul _
    simpa only [Int.cast_smul_eq_zsmul] using h3
  simp_rw [Cycle.integral_eq_sum_support]; rw [MeasureTheory.integral_finsetSum _ hint_z]
  refine Finset.sum_congr rfl fun γ hγ ↦ ?_
  simp_rw [← Int.cast_smul_eq_zsmul ℂ]
  rw [MeasureTheory.integral_smul, ← MeasureTheory.intervalIntegral_integral_swap (hprod γ hγ)]
  congr 1; exact intervalIntegral.integral_congr fun t _ ↦ MeasureTheory.integral_smul _ _
private lemma integral_Ioi_cycle3_eq_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {C : Cycle} {K : ℝ → ℂ → ℂ → ℂ → E} {M : ℝ} (hM : 0 ≤ M)
    (hK : ContinuousOn (fun p : (ℝ × ℂ × ℂ) × ℂ ↦ K p.1.1 p.1.2.1 p.1.2.2 p.2)
      ((Ioi 0 ×ˢ Cycle.trace C ×ˢ Cycle.trace C) ×ˢ Cycle.trace C))
    (hb : ∀ z ∈ Ioi (0 : ℝ), ∀ w₁ ∈ Cycle.trace C, ∀ w₂ ∈ Cycle.trace C,
      ∀ w₃ ∈ Cycle.trace C, ‖K z w₁ w₂ w₃‖ ≤ M * (1 + z ^ 2)⁻¹)
    (hzero : ∀ w₁ ∈ Cycle.trace C, ∀ w₂ ∈ Cycle.trace C, ∀ w₃ ∈ Cycle.trace C,
      ∫ z in Ioi (0 : ℝ), K z w₁ w₂ w₃ = 0) :
    ∫ z in Ioi (0 : ℝ), Cycle.integral (fun w₁ ↦ Cycle.integral (fun w₂ ↦
      Cycle.integral (fun w₃ ↦ K z w₁ w₂ w₃) C) C) C = 0 := by
  let len : ℝ := ∑ γ ∈ FreeAbelianGroup.support C,
    |(FreeAbelianGroup.coeff γ C : ℝ)| * ∫ s in Ι γ.a γ.b, ‖deriv γ s‖
  have hinv1 : ∀ z : ℝ, (1 + z ^ 2)⁻¹ ≤ 1 := fun z ↦
    inv_le_one_of_one_le₀ (by linarith [sq_nonneg z])
  have hG2_raw : ContinuousOn (fun p : ℝ × ℂ × ℂ ↦ Cycle.integral (fun w₃ ↦ K p.1 p.2.1 p.2.2 w₃) C)
      (Ioi 0 ×ˢ Cycle.trace C ×ˢ Cycle.trace C) :=
    continuousOn_cycle_integral_of_bound hK (M := M) fun p hp w₃ hw₃ ↦
      (hb p.1 hp.1 p.2.1 hp.2.1 p.2.2 hp.2.2 w₃ hw₃).trans (by nlinarith [hinv1 p.1])
  have hG2 : ContinuousOn (fun p : (ℝ × ℂ) × ℂ ↦ Cycle.integral (fun w₃ ↦ K p.1.1 p.1.2 p.2 w₃) C)
      ((Ioi 0 ×ˢ Cycle.trace C) ×ˢ Cycle.trace C) :=
    hG2_raw.comp (by fun_prop : Continuous fun p : (ℝ × ℂ) × ℂ ↦ (p.1.1, p.1.2, p.2)).continuousOn
      fun p hp ↦ ⟨hp.1.1, hp.1.2, hp.2⟩
  have hG2b : ∀ z ∈ Ioi (0 : ℝ), ∀ w₁ ∈ Cycle.trace C, ∀ w₂ ∈ Cycle.trace C,
      ‖Cycle.integral (fun w₃ ↦ K z w₁ w₂ w₃) C‖ ≤ len * M * (1 + z ^ 2)⁻¹ :=
    fun z hz w₁ hw₁ w₂ hw₂ ↦
      (Cycle.norm_integral_le_of_norm_le_const fun w₃ hw₃ ↦ hb z hz w₁ hw₁ w₂ hw₂ w₃ hw₃).trans_eq
        (by dsimp only [len]; ring)
  have hG1 : ContinuousOn (fun p : ℝ × ℂ ↦ Cycle.integral (fun w₂ ↦ Cycle.integral (fun w₃ ↦
      K p.1 p.2 w₂ w₃) C) C) (Ioi 0 ×ˢ Cycle.trace C) :=
    continuousOn_cycle_integral_of_bound hG2 (M := len * M) fun p hp w₂ hw₂ ↦
      (hG2b p.1 hp.1 p.2 hp.2 w₂ hw₂).trans
        (mul_le_of_le_one_right (by dsimp [len]; positivity) (hinv1 p.1))
  rw [integral_Ioi_cycle_swap hG1 ⟨fun z ↦ (len * (len * M)) * (1 + z ^ 2)⁻¹,
    integrableOn_inv_one_add_sq_Ioi.const_mul _, fun z hz w₁ hw₁ ↦
      (Cycle.norm_integral_le_of_norm_le_const fun w₂ hw₂ ↦ hG2b z hz w₁ hw₁ w₂ hw₂).trans_eq
        (by dsimp only [len]; ring)⟩]
  have hz0 : Cycle.integral (fun _ ↦ (0 : E)) C = 0 := by simp [Cycle.integral_eq_sum_support]
  refine (Cycle.integral_congr fun w₁ hw₁ ↦ ?_).trans hz0
  have hG2' : ContinuousOn (fun p : ℝ × ℂ ↦ Cycle.integral (fun w₃ ↦ K p.1 w₁ p.2 w₃) C)
      (Ioi 0 ×ˢ Cycle.trace C) :=
    hG2.comp (by fun_prop : Continuous fun p : ℝ × ℂ ↦ ((p.1, w₁), p.2)).continuousOn
      fun p hp ↦ ⟨⟨hp.1, hw₁⟩, hp.2⟩
  rw [integral_Ioi_cycle_swap hG2' ⟨fun z ↦ (len * M) * (1 + z ^ 2)⁻¹,
    integrableOn_inv_one_add_sq_Ioi.const_mul _, fun z hz w₂ hw₂ ↦ hG2b z hz w₁ hw₁ w₂ hw₂⟩]
  refine (Cycle.integral_congr fun w₂ hw₂ ↦ ?_).trans hz0
  have hK' : ContinuousOn (fun p : ℝ × ℂ ↦ K p.1 w₁ w₂ p.2) (Ioi 0 ×ˢ Cycle.trace C) :=
    hK.comp (by fun_prop : Continuous fun p : ℝ × ℂ ↦ ((p.1, w₁, w₂), p.2)).continuousOn
      fun p hp ↦ ⟨⟨hp.1, hw₁, hw₂⟩, hp.2⟩
  rw [integral_Ioi_cycle_swap hK' ⟨fun z ↦ M * (1 + z ^ 2)⁻¹,
    integrableOn_inv_one_add_sq_Ioi.const_mul _, fun z hz w₃ hw₃ ↦ hb z hz w₁ hw₁ w₂ hw₂ w₃ hw₃⟩]
  exact (Cycle.integral_congr fun w₃ hw₃ ↦ hzero w₁ hw₁ w₂ hw₂ w₃ hw₃).trans hz0
private noncomputable def leschIntegral3C (m₁ m₂ m₃ β : ℕ) (w₁ w₂ w₃ : ℂ) : ℂ :=
  4 * ∫ z in Ioi (0 : ℝ), ((z ^ (2 * β) : ℝ) : ℂ) /
    ((1 + (z : ℂ) ^ 2 * w₁ ^ 2) ^ m₁ * (1 + (z : ℂ) ^ 2 * w₂ ^ 2) ^ m₂ *
      (1 + (z : ℂ) ^ 2 * w₃ ^ 2) ^ m₃)
private lemma leschIntegral3C_ofReal (m₁ m₂ m₃ β : ℕ) (w₁ w₂ w₃ : ℝ) :
    leschIntegral3C m₁ m₂ m₃ β w₁ w₂ w₃ = (leschIntegral3 m₁ m₂ m₃ β w₁ w₂ w₃ : ℂ) := by
  rw [leschIntegral3C, leschIntegral3_def, Complex.ofReal_mul, Complex.ofReal_ofNat]; congr 1
  exact (setIntegral_congr_fun measurableSet_Ioi fun z _ ↦ by push_cast; rfl).trans integral_ofReal
private lemma leschIntegral3C_swap_12 (m₁ m₂ m₃ β : ℕ) (w₁ w₂ w₃ : ℂ) :
    leschIntegral3C m₁ m₂ m₃ β w₁ w₂ w₃ = leschIntegral3C m₂ m₁ m₃ β w₂ w₁ w₃ := by
  simp only [leschIntegral3C]; congr 1
  exact setIntegral_congr_fun measurableSet_Ioi fun z _ ↦ by
    rw [mul_comm ((1 + (z : ℂ) ^ 2 * w₁ ^ 2) ^ m₁)]
private lemma leschIntegral3C_swap_23 (m₁ m₂ m₃ β : ℕ) (w₁ w₂ w₃ : ℂ) :
    leschIntegral3C m₁ m₂ m₃ β w₁ w₂ w₃ = leschIntegral3C m₁ m₃ m₂ β w₁ w₃ w₂ := by
  simp only [leschIntegral3C]; congr 1
  exact setIntegral_congr_fun measurableSet_Ioi fun z _ ↦ by
    rw [mul_assoc, mul_comm ((1 + (z : ℂ) ^ 2 * w₂ ^ 2) ^ m₂), ← mul_assoc]
private lemma differentiableOn_leschIntegral3C_first (m₁ m₂ m₃ β : ℕ)
    (hβ : β < m₁ + m₂ + m₃) {w₂ w₃ : ℂ} (hw₂ : w₂ ∈ openRightSector)
    (hw₃ : w₃ ∈ openRightSector) :
    DifferentiableOn ℂ (fun w₁ ↦ leschIntegral3C m₁ m₂ m₃ β w₁ w₂ w₃) openRightSector := by
  let g : ℝ → ℂ := fun z ↦ ((z ^ (2 * β) : ℝ) : ℂ) /
    ((1 + (z : ℂ) ^ 2 * w₂ ^ 2) ^ m₂ * (1 + (z : ℂ) ^ 2 * w₃ ^ 2) ^ m₃)
  have heq : (fun w₁ ↦ leschIntegral3C m₁ m₂ m₃ β w₁ w₂ w₃) =
      fun w₁ ↦ 4 * ∫ z in Ioi (0 : ℝ), g z * (w₁ ^ 0 / (1 + (z : ℂ) ^ 2 * w₁ ^ 2) ^ m₁) := by
    ext w₁; simp only [leschIntegral3C, g, pow_zero, one_div]; congr 1
    exact setIntegral_congr_fun measurableSet_Ioi fun z _ ↦ by ring
  rw [heq]
  have hgc : Continuous g := Continuous.div (by fun_prop) (by fun_prop) fun z ↦
    mul_ne_zero (pow_ne_zero m₂ (one_add_sq_mul_sq_ne_zero z hw₂))
      (pow_ne_zero m₃ (one_add_sq_mul_sq_ne_zero z hw₃))
  refine (differentiableOn_const 4).mul (differentiableOn_integral_mul_div_one_add_sq 0 m₁
    hgc.aestronglyMeasurable ?_)
  let δ : ℝ := min 1 (min (w₂ ^ 2).re (w₃ ^ 2).re)
  have hδ : 0 < δ := lt_min one_pos (lt_min (sq_re_pos_of_mem_openRightSector hw₂)
    (sq_re_pos_of_mem_openRightSector hw₃))
  refine (integrableOn_inv_one_add_sq_Ioi.const_mul (δ ^ (m₁ + m₂ + m₃))⁻¹).mono'
    (Continuous.div hgc.norm (by fun_prop) fun _ ↦ by positivity).aestronglyMeasurable
    (ae_of_all _ fun z ↦ ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  have hgn : ‖g z‖ / (1 + z ^ 2) ^ m₁ = z ^ (2 * β) / ((1 + z ^ 2) ^ m₁ *
      ‖1 + (z : ℂ) ^ 2 * w₂ ^ 2‖ ^ m₂ * ‖1 + (z : ℂ) ^ 2 * w₃ ^ 2‖ ^ m₃) := by
    simp only [g, norm_div, norm_mul, norm_pow, Complex.norm_real,
      Real.norm_of_nonneg (pow_two_mul_nonneg z β)]; ring
  rw [hgn]
  have hδ2 : δ ≤ (w₂ ^ 2).re := (min_le_right 1 _).trans (min_le_left _ _)
  have hδ3 : δ ≤ (w₃ ^ 2).re := (min_le_right 1 _).trans (min_le_right _ _)
  exact lesch_dom_bound hβ hδ (min_le_left _ _)
    (by nlinarith [min_le_left (1 : ℝ) (min (w₂ ^ 2).re (w₃ ^ 2).re), sq_nonneg z])
    ((by nlinarith [sq_nonneg z] : 1 + z ^ 2 * δ ≤ 1 + z ^ 2 * (w₂ ^ 2).re).trans
      (one_add_sq_mul_sq_re_le_norm z w₂))
    ((by nlinarith [sq_nonneg z] : 1 + z ^ 2 * δ ≤ 1 + z ^ 2 * (w₃ ^ 2).re).trans
      (one_add_sq_mul_sq_re_le_norm z w₃))
private lemma exists_sq_re_lower_bound_on_trace {C : Cycle}
    (hC : C.IsIn (openRightSector : Set ℂ)) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ w ∈ Cycle.trace C, δ ≤ (w ^ 2).re := by
  rcases (Cycle.trace C).eq_empty_or_nonempty with hemp | hne
  · exact ⟨1, one_pos, le_rfl, fun w hw ↦ by simp [hemp] at hw⟩
  · obtain ⟨w₀, hw₀, hmin⟩ := (Cycle.isCompact_trace C).exists_isMinOn hne
      (Complex.continuous_re.comp (continuous_pow 2)).continuousOn
    exact ⟨min 1 (w₀ ^ 2).re, lt_min one_pos (sq_re_pos_of_mem_openRightSector
      (Cycle.isIn_iff.mp hC hw₀)), min_le_left _ _, fun w hw ↦ (min_le_right _ _).trans (hmin hw)⟩
private lemma b0Op_tan_pow_cancel {B : Type*} [NormedRing B] [NormedAlgebra ℂ B] [CompleteSpace B]
    {k : B} (hk : spectrum ℂ k ⊆ (openRightSector : Set ℂ)) (z : ℝ) :
    Ring.inverse (((1 / (1 + z ^ 2) : ℝ) : ℂ) • (1 : B) +
        ((z ^ 2 / (1 + z ^ 2) : ℝ) : ℂ) • k ^ 2) =
      (1 + z ^ 2 : ℝ) • invOneAddSq k z := by
  have hz : (1 + z ^ 2 : ℝ) ≠ 0 := by positivity
  have hu := isUnit_one_add_sq_smul_sq hk z
  have hfac : ((1 / (1 + z ^ 2) : ℝ) : ℂ) • (1 : B) + ((z ^ 2 / (1 + z ^ 2) : ℝ) : ℂ) • k ^ 2 =
      (((1 + z ^ 2)⁻¹ : ℝ) : ℂ) • (1 + ((z ^ 2 : ℝ) : ℂ) • k ^ 2) := by
    rw [smul_add, smul_smul, ← Complex.ofReal_mul]; simp [div_eq_inv_mul]
  have hu' : IsUnit (((1 / (1 + z ^ 2) : ℝ) : ℂ) • (1 : B) +
      ((z ^ 2 / (1 + z ^ 2) : ℝ) : ℂ) • k ^ 2) := by
    rw [hfac]
    exact isUnit_iff_exists.mpr ⟨(1 + z ^ 2 : ℝ) • invOneAddSq k z,
      by rw [real_smul_eq_ofReal_smul, smul_mul_smul_comm, invOneAddSq_def,
        Ring.mul_inverse_cancel _ hu, ← Complex.ofReal_mul, inv_mul_cancel₀ hz,
        Complex.ofReal_one, one_smul],
      by rw [real_smul_eq_ofReal_smul, smul_mul_smul_comm, invOneAddSq_def,
        Ring.inverse_mul_cancel _ hu, ← Complex.ofReal_mul, mul_inv_cancel₀ hz,
        Complex.ofReal_one, one_smul]⟩
  refine hu'.mul_right_cancel ?_
  rw [Ring.inverse_mul_cancel _ hu', hfac, real_smul_eq_ofReal_smul, smul_mul_smul_comm,
    invOneAddSq_def, Ring.inverse_mul_cancel _ hu, ← Complex.ofReal_mul, mul_inv_cancel₀ hz,
    Complex.ofReal_one, one_smul]
private lemma pow_mul_invOneAddSq_pow_eq_cycle {B : Type*} [NormedRing B] [NormedAlgebra ℂ B]
    [CompleteSpace B] {k : B} (hk : spectrum ℂ k ⊆ (openRightSector : Set ℂ))
    {Γ : Cycle} (hΓ : Γ.IsIn ((openRightSector : Set ℂ) \ spectrum ℂ k))
    (hn : Γ.IsNullHomologous openRightSector)
    (hw : ∀ z ∈ spectrum ℂ k, Cycle.windingNumber z Γ = 1) (a m : ℕ) (z : ℝ) :
    k ^ a * invOneAddSq k z ^ m = (2 * π * Complex.I)⁻¹ • Cycle.integral
        (fun w ↦ (w ^ a / (1 + (z : ℂ) ^ 2 * w ^ 2) ^ m) • resolvent k w) Γ := by
  rw [pow_mul_invOneAddSq_pow_eq_holomorphicCalculusOn hk a m z,
    TauCeti.holomorphicCalculusOn_eq_integral k openRightSector hk _ Γ hΓ hn hw]
  congr 1; exact Cycle.integral_congr fun w hw_tr ↦ by
    rw [TauCeti.HolomorphicFunctions.extend_apply _ ⟨w, (Cycle.isIn_iff.mp hΓ hw_tr).1⟩,
      TauCeti.HolomorphicFunctions.of_apply]

/-- Exact angular evaluation of `b0Op k (cos φ) (sin φ)` over `[0, 2π]`:
`∫ φ in 0..2π, b0Op k (cos φ) (sin φ) = (2 * π : ℂ) • Ring.inverse k`. -/
theorem integral_b0Op_eq_two_pi_mul_inv {B : Type*} [NormedRing B] [NormedAlgebra ℂ B]
    [CompleteSpace B] {k : B} (hk : spectrum ℂ k ⊆ (openRightSector : Set ℂ)) :
    ∫ φ in (0 : ℝ)..(2 * π), b0Op k (Real.cos φ) (Real.sin φ) =
      (2 * π : ℂ) • Ring.inverse k := by
  let b0Lin : ℝ → ℝ → B := fun x y ↦ Ring.inverse ((x : ℂ) • (1 : B) + (y : ℂ) • k ^ 2)
  have hstep1 : ∫ φ in (0 : ℝ)..(2 * π), b0Op k (Real.cos φ) (Real.sin φ) =
      (4 : ℝ) • ∫ z in Ioi (0 : ℝ), invOneAddSq k z := by
    have h0 := intervalIntegral_cos_sin_even_eq_integral_Ioi 0 0 b0Lin
    simp only [mul_zero, pow_zero, mul_one, one_smul, zero_add, pow_one] at h0
    change ∫ φ in (0 : ℝ)..(2 * π), b0Lin (Real.cos φ ^ 2) (Real.sin φ ^ 2) = _
    rw [h0]; congr 1
    exact setIntegral_congr_fun measurableSet_Ioi fun z _ ↦ by
      dsimp only [b0Lin]; rw [b0Op_tan_pow_cancel hk z, smul_smul, one_div,
        inv_mul_cancel₀ (by positivity : (1 + z ^ 2 : ℝ) ≠ 0), one_smul]
  obtain ⟨Γ, hΓ, hn, hw⟩ :=
    (spectrum.isCompact k).exists_cycle_windingNumber_eq_one openRightSector.isOpen hk
  have hΓ_in : Γ.IsIn (openRightSector : Set ℂ) :=
    Cycle.isIn_iff.mpr fun _ hz ↦ (Cycle.isIn_iff.mp hΓ hz).1
  have hΓ_res : Γ.IsIn (resolventSet ℂ k) :=
    Cycle.isIn_iff.mpr fun _ hz ↦ spectrum.notMem_iff.mp (Cycle.isIn_iff.mp hΓ hz).2
  obtain ⟨δ, hδ, _, hδ_le⟩ := exists_sq_re_lower_bound_on_trace hΓ_in
  obtain ⟨Rres, hRres⟩ := (Cycle.isCompact_trace Γ).exists_bound_of_continuousOn
    (Cycle.continuousOn_resolvent hΓ_res)
  have hinv_eq : ∀ z : ℝ, invOneAddSq k z = (2 * π * Complex.I)⁻¹ •
      Cycle.integral (fun w ↦ (1 + (z : ℂ) ^ 2 * w ^ 2)⁻¹ • resolvent k w) Γ := fun z ↦ by
    simpa only [pow_zero, one_mul, pow_one, one_div] using
      pow_mul_invOneAddSq_pow_eq_cycle hk hΓ hn hw 0 1 z
  have hcont : ContinuousOn (fun p : ℝ × ℂ ↦ (1 + (p.1 : ℂ) ^ 2 * p.2 ^ 2)⁻¹ • resolvent k p.2)
      (Ioi 0 ×ˢ Cycle.trace Γ) :=
    (ContinuousOn.inv₀ (by fun_prop) fun p hp ↦
      one_add_sq_mul_sq_ne_zero p.1 (Cycle.isIn_iff.mp hΓ_in (mem_prod.mp hp).2)).smul
      ((Cycle.continuousOn_resolvent hΓ_res).comp continuousOn_snd fun _ hp ↦ (mem_prod.mp hp).2)
  have hdom : ∃ g : ℝ → ℝ, IntegrableOn g (Ioi 0) ∧ ∀ z ∈ Ioi (0 : ℝ), ∀ w ∈ Cycle.trace Γ,
      ‖(1 + (z : ℂ) ^ 2 * w ^ 2)⁻¹ • resolvent k w‖ ≤ g z :=
    ⟨fun z ↦ (max Rres 0 * δ⁻¹) * (1 + z ^ 2)⁻¹, integrableOn_inv_one_add_sq_Ioi.const_mul _,
      fun z _ w hw_tr ↦ by
        have hdw : δ * (1 + z ^ 2) ≤ ‖1 + (z : ℂ) ^ 2 * w ^ 2‖ :=
          (by nlinarith [hδ_le w hw_tr, sq_nonneg z] : δ * (1 + z ^ 2) ≤ 1 + z ^ 2 * (w ^ 2).re)
            |>.trans (one_add_sq_mul_sq_re_le_norm z w)
        rw [norm_smul, norm_inv]
        calc ‖1 + (z : ℂ) ^ 2 * w ^ 2‖⁻¹ * ‖resolvent k w‖
            ≤ (δ * (1 + z ^ 2))⁻¹ * max Rres 0 :=
              mul_le_mul (inv_anti₀ (by positivity) hdw) ((hRres w hw_tr).trans (le_max_left _ _))
                (norm_nonneg _) (by positivity)
          _ = max Rres 0 * δ⁻¹ * (1 + z ^ 2)⁻¹ := by rw [mul_inv]; ring⟩
  have hscalar : ∀ w ∈ openRightSector, leschIntegral3C 1 0 0 0 w 1 1 = (2 * π : ℂ) * w⁻¹ :=
    fun w hw ↦ sub_eq_zero.mp (eq_zero_on_openRightSector_of_eq_zero_on_Ioi
      ((differentiableOn_leschIntegral3C_first 1 0 0 0 zero_lt_one
        (ofReal_mem_openRightSector one_pos) (ofReal_mem_openRightSector one_pos)).sub
        ((differentiableOn_const _).mul
          (differentiableOn_id.inv fun _ hw' ↦ ne_zero_of_mem_openRightSector hw')))
      (fun x hx ↦ by
        dsimp only [Pi.sub_apply, Pi.mul_apply, Pi.inv_apply, id]
        rw [leschIntegral3C_ofReal, leschIntegral3_base_1 1 hx 1 1, leschIntegral_one_zero_zero,
          sub_eq_zero]
        push_cast; rw [div_eq_mul_inv]) w hw)
  have hk_inv : TauCeti.holomorphicCalculusOn k openRightSector hk
      (TauCeti.HolomorphicFunctions.of openRightSector (fun w ↦ w⁻¹)
        (differentiableOn_id.inv fun _ hw ↦ ne_zero_of_mem_openRightSector hw)) =
      Ring.inverse k := by
    let fi := TauCeti.HolomorphicFunctions.of openRightSector (fun w ↦ w⁻¹)
      (differentiableOn_id.inv fun _ hw ↦ ne_zero_of_mem_openRightSector hw)
    let fid := TauCeti.HolomorphicFunctions.of openRightSector id differentiableOn_id
    have hm : fi * fid = 1 := by
      apply Subtype.ext; ext w
      simpa [fi, fid] using inv_mul_cancel₀ (ne_zero_of_mem_openRightSector w.2)
    have h1 := map_mul (TauCeti.holomorphicCalculusOn k openRightSector hk) fi fid
    rw [hm, map_one, TauCeti.holomorphicCalculusOn_id] at h1
    have hu := isUnit_of_spectrum_subset_openRightSector hk
    exact hu.mul_right_cancel (by rw [Ring.inverse_mul_cancel k hu, ← h1])
  rw [hstep1, show (fun z : ℝ ↦ invOneAddSq k z) = fun z : ℝ ↦ (2 * π * Complex.I)⁻¹ •
      Cycle.integral (fun w ↦ (1 + (z : ℂ) ^ 2 * w ^ 2)⁻¹ • resolvent k w) Γ from funext hinv_eq,
    MeasureTheory.integral_smul, integral_Ioi_cycle_swap hcont hdom, real_smul_eq_ofReal_smul,
    Complex.ofReal_ofNat, smul_comm, ← Cycle.integral_smul]
  have hcongr : Cycle.integral (fun w ↦ (4 : ℂ) • ∫ z in Ioi (0 : ℝ),
        (1 + (z : ℂ) ^ 2 * w ^ 2)⁻¹ • resolvent k w) Γ =
      (2 * π : ℂ) • Cycle.integral (fun w ↦ w⁻¹ • resolvent k w) Γ := by
    rw [← Cycle.integral_smul]; refine Cycle.integral_congr fun w hw_tr ↦ ?_
    rw [integral_smul_const, smul_smul, smul_smul]; congr 1
    simpa [leschIntegral3C] using hscalar w (Cycle.isIn_iff.mp hΓ_in hw_tr)
  rw [hcongr, smul_comm]; congr 1
  rw [← hk_inv, TauCeti.holomorphicCalculusOn_eq_integral k openRightSector hk _ Γ hΓ hn hw]
  congr 1; exact Cycle.integral_congr fun w hw_tr ↦ by
    rw [TauCeti.HolomorphicFunctions.extend_apply _ ⟨w, Cycle.isIn_iff.mp hΓ_in hw_tr⟩,
      TauCeti.HolomorphicFunctions.of_apply]

/-- A single term in a one-factor operator Lesch sum. -/
@[ext]
structure LeschTerm1 where
  /-- Complex scalar coefficient. -/ coeff : ℂ
  /-- Half-exponent of `cos φ`. -/ α : ℕ
  /-- Half-exponent of `sin φ`. -/ β : ℕ
  /-- Power of `k`. -/ a : ℕ
  /-- Power of `b0Op k (cos φ) (sin φ)`. -/ m : ℕ

/-- A single term in a two-factor operator Lesch sum. -/
@[ext]
structure LeschTerm2 where
  /-- Complex scalar coefficient. -/ coeff : ℂ
  /-- Half-exponent of `cos φ`. -/ α : ℕ
  /-- Half-exponent of `sin φ`. -/ β : ℕ
  /-- First power of `k`. -/ a₁ : ℕ
  /-- First power of `b0Op k (cos φ) (sin φ)`. -/ m₁ : ℕ
  /-- Second power of `k`. -/ a₂ : ℕ
  /-- Second power of `b0Op k (cos φ) (sin φ)`. -/ m₂ : ℕ

/-- A single term in a three-factor operator Lesch sum. -/
@[ext]
structure LeschTerm3 where
  /-- Complex scalar coefficient. -/ coeff : ℂ
  /-- Half-exponent of `cos φ`. -/ α : ℕ
  /-- Half-exponent of `sin φ`. -/ β : ℕ
  /-- First power of `k`. -/ a₁ : ℕ
  /-- First power of `b0Op k (cos φ) (sin φ)`. -/ m₁ : ℕ
  /-- Second power of `k`. -/ a₂ : ℕ
  /-- Second power of `b0Op k (cos φ) (sin φ)`. -/ m₂ : ℕ
  /-- Third power of `k`. -/ a₃ : ℕ
  /-- Third power of `b0Op k (cos φ) (sin φ)`. -/ m₃ : ℕ
private lemma list_map_sum_eq_fin {α M : Type*} [AddCommMonoid M] (L : List α) (f : α → M) :
    (L.map f).sum = ∑ i : Fin L.length, f L[i] := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    rw [List.map_cons, List.sum_cons, ih]
    exact (Fin.sum_univ_succ fun i : Fin (xs.length + 1) ↦ f (x :: xs)[i]).symm
private lemma cycle_integral_finsetSum {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (s : Finset ι) (f : ι → ℂ → E) (C : Cycle)
    (hf : ∀ i ∈ s, ContinuousOn (f i) (Cycle.trace C)) :
    Cycle.integral (fun w ↦ ∑ i ∈ s, f i w) C = ∑ i ∈ s, Cycle.integral (f i) C := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Cycle.integral_eq_sum_support]
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [Cycle.integral_add (hf a (Finset.mem_insert_self a s))
      (continuousOn_finsetSum s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]
private lemma cycle3_integral_finsetSum {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (s : Finset ι) {C : Cycle} {f : ι → ℂ → ℂ → ℂ → E}
    (hf : ∀ i ∈ s, ContinuousOn (fun p : (ℂ × ℂ) × ℂ ↦ f i p.1.1 p.1.2 p.2)
      ((Cycle.trace C ×ˢ Cycle.trace C) ×ˢ Cycle.trace C)) :
    ∑ i ∈ s, Cycle.integral (fun w₁ ↦ Cycle.integral (fun w₂ ↦ Cycle.integral (fun w₃ ↦
        f i w₁ w₂ w₃) C) C) C =
      Cycle.integral (fun w₁ ↦ Cycle.integral (fun w₂ ↦ Cycle.integral (fun w₃ ↦
        ∑ i ∈ s, f i w₁ w₂ w₃) C) C) C := by
  have hc2 : ∀ i ∈ s, ContinuousOn (fun p : ℂ × ℂ ↦ Cycle.integral (fun w₃ ↦ f i p.1 p.2 w₃) C)
      (Cycle.trace C ×ˢ Cycle.trace C) := fun i hi ↦ by
    obtain ⟨M, hM⟩ := (((Cycle.isCompact_trace C).prod (Cycle.isCompact_trace C)).prod
      (Cycle.isCompact_trace C)).exists_bound_of_continuousOn (hf i hi)
    exact continuousOn_cycle_integral_of_bound (hf i hi) fun p hp w₃ hw₃ ↦ hM (p, w₃) ⟨hp, hw₃⟩
  have hc1 : ∀ i ∈ s, ContinuousOn (fun w₁ ↦ Cycle.integral (fun w₂ ↦ Cycle.integral (fun w₃ ↦
      f i w₁ w₂ w₃) C) C) (Cycle.trace C) := fun i hi ↦ by
    obtain ⟨M, hM⟩ := ((Cycle.isCompact_trace C).prod
      (Cycle.isCompact_trace C)).exists_bound_of_continuousOn (hc2 i hi)
    exact continuousOn_cycle_integral_of_bound (hc2 i hi) fun w₁ hw₁ w₂ hw₂ ↦ hM (w₁, w₂) ⟨hw₁, hw₂⟩
  rw [← cycle_integral_finsetSum s _ C hc1]
  refine Cycle.integral_congr fun w₁ hw₁ ↦ ?_
  have h2 : ∀ i ∈ s, ContinuousOn (fun w₂ ↦ Cycle.integral (fun w₃ ↦ f i w₁ w₂ w₃) C)
      (Cycle.trace C) := fun i hi ↦ (hc2 i hi).comp
    (continuous_const.prodMk continuous_id).continuousOn fun _ hw₂ ↦ ⟨hw₁, hw₂⟩
  rw [← cycle_integral_finsetSum s _ C h2]
  refine Cycle.integral_congr fun w₂ hw₂ ↦ ?_
  have h3 : ∀ i ∈ s, ContinuousOn (fun w₃ ↦ f i w₁ w₂ w₃) (Cycle.trace C) := fun i hi ↦
    (hf i hi).comp (by fun_prop : Continuous fun w₃ : ℂ ↦ ((w₁, w₂), w₃)).continuousOn
      fun _ hw₃ ↦ ⟨⟨hw₁, hw₂⟩, hw₃⟩
  rw [← cycle_integral_finsetSum s _ C h3]
private lemma cycle_integral_triple_mul {B : Type*} [NormedRing B] [NormedAlgebra ℂ B]
    [CompleteSpace B] {C : Cycle} {f₁ f₂ f₃ : ℂ → B}
    (h₁ : ContinuousOn f₁ (Cycle.trace C)) (h₂ : ContinuousOn f₂ (Cycle.trace C))
    (h₃ : ContinuousOn f₃ (Cycle.trace C)) (X Y : B) :
    Cycle.integral f₁ C * X * Cycle.integral f₂ C * Y * Cycle.integral f₃ C =
      Cycle.integral (fun w₁ ↦ Cycle.integral (fun w₂ ↦ Cycle.integral (fun w₃ ↦
        f₁ w₁ * X * f₂ w₂ * Y * f₃ w₃) C) C) C := by
  have hr : ∀ {g : ℂ → B}, ContinuousOn g (Cycle.trace C) → ∀ v : B,
      Cycle.integral g C * v = Cycle.integral (fun w ↦ g w * v) C := fun hg v ↦
    (Cycle.integral_comp_comm (fun _ ↦ Cycle.intervalIntegrable_of_mem_support hg)
      ((ContinuousLinearMap.mul ℂ B).flip v)).symm
  have hl : ∀ {g : ℂ → B}, ContinuousOn g (Cycle.trace C) → ∀ u : B,
      u * Cycle.integral g C = Cycle.integral (fun w ↦ u * g w) C := fun hg u ↦
    (Cycle.integral_comp_comm (fun _ ↦ Cycle.intervalIntegrable_of_mem_support hg)
      (ContinuousLinearMap.mul ℂ B u)).symm
  rw [hr h₁ X, hr (show ContinuousOn (fun w ↦ f₁ w * X) _ from h₁.mul continuousOn_const),
    hr (show ContinuousOn (fun w ↦ f₁ w * X * Cycle.integral f₂ C) _ from
      (h₁.mul continuousOn_const).mul continuousOn_const),
    hr (show ContinuousOn (fun w ↦ f₁ w * X * Cycle.integral f₂ C * Y) _ from
      ((h₁.mul continuousOn_const).mul continuousOn_const).mul continuousOn_const)]
  refine Cycle.integral_congr fun w₁ _ ↦ ?_
  rw [mul_assoc (f₁ w₁ * X), mul_assoc (f₁ w₁ * X), hr h₂ Y,
    hr (show ContinuousOn (fun w₂ ↦ f₂ w₂ * Y) _ from h₂.mul continuousOn_const),
    hl (show ContinuousOn (fun w₂ ↦ f₂ w₂ * Y * Cycle.integral f₃ C) _ from
      (h₂.mul continuousOn_const).mul continuousOn_const)]
  refine Cycle.integral_congr fun w₂ _ ↦ ?_
  rw [hl h₃, hl (show ContinuousOn (fun w₃ ↦ f₂ w₂ * Y * f₃ w₃) _ from continuousOn_const.mul h₃)]
  exact Cycle.integral_congr fun w₃ _ ↦ by simp only [mul_assoc]
private lemma lesch3C_sum_eq_zero_on_sector (L : List LeschTerm3)
    (hdeg : ∀ t ∈ L, t.m₁ + t.m₂ + t.m₃ = t.α + t.β + 1)
    (hvanish : ∀ w₁ w₂ w₃ : ℝ, 0 < w₁ → 0 < w₂ → 0 < w₃ → w₁ ≠ w₂ → w₁ ≠ w₃ → w₂ ≠ w₃ →
      (L.map fun t ↦ t.coeff * ((w₁ ^ t.a₁ * w₂ ^ t.a₂ * w₃ ^ t.a₃ *
        leschIntegral3 t.m₁ t.m₂ t.m₃ t.β w₁ w₂ w₃ : ℝ) : ℂ)).sum = 0)
    {w₁ w₂ w₃ : ℂ} (hw₁ : w₁ ∈ openRightSector) (hw₂ : w₂ ∈ openRightSector)
    (hw₃ : w₃ ∈ openRightSector) :
    ∑ i : Fin L.length, L[i].coeff * (w₁ ^ L[i].a₁ * w₂ ^ L[i].a₂ * w₃ ^ L[i].a₃ *
      leschIntegral3C L[i].m₁ L[i].m₂ L[i].m₃ L[i].β w₁ w₂ w₃) = 0 := by
  let F : ℂ → ℂ → ℂ → ℂ := fun u₁ u₂ u₃ ↦ ∑ i : Fin L.length, L[i].coeff *
    (u₁ ^ L[i].a₁ * u₂ ^ L[i].a₂ * u₃ ^ L[i].a₃ *
      leschIntegral3C L[i].m₁ L[i].m₂ L[i].m₃ L[i].β u₁ u₂ u₃)
  have hF1 : ∀ u₂ ∈ openRightSector, ∀ u₃ ∈ openRightSector,
      DifferentiableOn ℂ (fun u₁ ↦ F u₁ u₂ u₃) openRightSector := fun u₂ hu₂ u₃ hu₃ ↦
    DifferentiableOn.fun_sum fun i _ ↦ (differentiableOn_const _).mul
      ((((differentiableOn_id.pow _).mul (differentiableOn_const _)).mul
        (differentiableOn_const _)).mul (differentiableOn_leschIntegral3C_first _ _ _ _
        (by have := hdeg L[i] (List.getElem_mem _); omega) hu₂ hu₃))
  have hF2 : ∀ u₁ ∈ openRightSector, ∀ u₃ ∈ openRightSector,
      DifferentiableOn ℂ (fun u₂ ↦ F u₁ u₂ u₃) openRightSector := fun u₁ hu₁ u₃ hu₃ ↦
    DifferentiableOn.fun_sum fun i _ ↦ (differentiableOn_const _).mul
      ((((differentiableOn_const _).mul (differentiableOn_id.pow _)).mul
        (differentiableOn_const _)).mul (by
          have hsw : (fun u₂ ↦ leschIntegral3C L[i].m₁ L[i].m₂ L[i].m₃ L[i].β u₁ u₂ u₃) =
              fun u₂ ↦ leschIntegral3C L[i].m₂ L[i].m₁ L[i].m₃ L[i].β u₂ u₁ u₃ :=
            funext fun u₂ ↦ leschIntegral3C_swap_12 ..
          change DifferentiableOn ℂ (fun u₂ ↦ _) _; rw [hsw]
          exact differentiableOn_leschIntegral3C_first L[i].m₂ L[i].m₁ L[i].m₃ L[i].β
            (by have := hdeg L[i] (List.getElem_mem _); omega) hu₁ hu₃))
  have hF3 : ∀ u₁ ∈ openRightSector, ∀ u₂ ∈ openRightSector,
      DifferentiableOn ℂ (fun u₃ ↦ F u₁ u₂ u₃) openRightSector := fun u₁ hu₁ u₂ hu₂ ↦
    DifferentiableOn.fun_sum fun i _ ↦ (differentiableOn_const _).mul
      (((differentiableOn_const _).mul (differentiableOn_id.pow _)).mul (by
        have hsw : (fun u₃ ↦ leschIntegral3C L[i].m₁ L[i].m₂ L[i].m₃ L[i].β u₁ u₂ u₃) =
            fun u₃ ↦ leschIntegral3C L[i].m₃ L[i].m₂ L[i].m₁ L[i].β u₃ u₂ u₁ := funext fun u₃ ↦ by
          rw [leschIntegral3C_swap_23, leschIntegral3C_swap_12, leschIntegral3C_swap_23]
        change DifferentiableOn ℂ (fun u₃ ↦ _) _; rw [hsw]
        exact differentiableOn_leschIntegral3C_first L[i].m₃ L[i].m₂ L[i].m₁ L[i].β
          (by have := hdeg L[i] (List.getElem_mem _); omega) hu₂ hu₁))
  have hA : ∀ u₁ ∈ openRightSector, ∀ x₂ x₃ : ℝ, 0 < x₂ → 0 < x₃ → x₂ ≠ x₃ → F u₁ x₂ x₃ = 0 :=
    fun u₁ hu₁ x₂ x₃ hx₂ hx₃ h23 ↦ eq_zero_on_openRightSector_of_eq_zero_on_Ioi_gt
      (hF1 x₂ (ofReal_mem_openRightSector hx₂) x₃ (ofReal_mem_openRightSector hx₃))
      (le_max_of_le_left hx₂.le) (fun x₁ hx₁ ↦ by
        have hv := hvanish x₁ x₂ x₃ ((lt_of_lt_of_le hx₂ (le_max_left _ _)).trans hx₁) hx₂ hx₃
          (ne_of_gt ((le_max_left x₂ x₃).trans_lt hx₁))
          (ne_of_gt ((le_max_right x₂ x₃).trans_lt hx₁)) h23
        rw [list_map_sum_eq_fin] at hv
        simpa only [F, leschIntegral3C_ofReal, Complex.ofReal_mul, Complex.ofReal_pow] using hv)
      u₁ hu₁
  have hB : ∀ u₁ ∈ openRightSector, ∀ u₂ ∈ openRightSector, ∀ x₃ : ℝ, 0 < x₃ → F u₁ u₂ x₃ = 0 :=
    fun u₁ hu₁ u₂ hu₂ x₃ hx₃ ↦ eq_zero_on_openRightSector_of_eq_zero_on_Ioi_gt
      (hF2 u₁ hu₁ x₃ (ofReal_mem_openRightSector hx₃)) hx₃.le
      (fun x₂ hx₂ ↦ hA u₁ hu₁ x₂ x₃ (hx₃.trans hx₂) hx₃ (ne_of_gt hx₂)) u₂ hu₂
  exact eq_zero_on_openRightSector_of_eq_zero_on_Ioi (hF3 w₁ hw₁ w₂ hw₂)
    (fun x₃ hx₃ ↦ hB w₁ hw₁ w₂ hw₂ x₃ hx₃) w₃ hw₃
private lemma angular_term3_eq_Ioi {B : Type*} [NormedRing B] [NormedAlgebra ℂ B] [CompleteSpace B]
    {k : B} (hk : spectrum ℂ k ⊆ (openRightSector : Set ℂ)) (X Y : B) (t : LeschTerm3)
    (hdeg : t.m₁ + t.m₂ + t.m₃ = t.α + t.β + 1) :
    ∫ φ in (0 : ℝ)..(2 * π),
      t.coeff • ((Real.cos φ ^ (2 * t.α) * Real.sin φ ^ (2 * t.β)) •
        (k ^ t.a₁ * b0Op k (Real.cos φ) (Real.sin φ) ^ t.m₁ * X *
         k ^ t.a₂ * b0Op k (Real.cos φ) (Real.sin φ) ^ t.m₂ * Y *
         k ^ t.a₃ * b0Op k (Real.cos φ) (Real.sin φ) ^ t.m₃)) =
      ∫ z in Ioi (0 : ℝ), (t.coeff * 4) • ((z ^ (2 * t.β) : ℝ) •
        (k ^ t.a₁ * invOneAddSq k z ^ t.m₁ * X * k ^ t.a₂ * invOneAddSq k z ^ t.m₂ * Y *
         k ^ t.a₃ * invOneAddSq k z ^ t.m₃)) := by
  let b0Lin : ℝ → ℝ → B := fun x y ↦ Ring.inverse ((x : ℂ) • (1 : B) + (y : ℂ) • k ^ 2)
  change ∫ φ in (0 : ℝ)..(2 * π), t.coeff • ((Real.cos φ ^ (2 * t.α) * Real.sin φ ^ (2 * t.β)) •
      (k ^ t.a₁ * b0Lin (Real.cos φ ^ 2) (Real.sin φ ^ 2) ^ t.m₁ * X *
       k ^ t.a₂ * b0Lin (Real.cos φ ^ 2) (Real.sin φ ^ 2) ^ t.m₂ * Y *
       k ^ t.a₃ * b0Lin (Real.cos φ ^ 2) (Real.sin φ ^ 2) ^ t.m₃)) = _
  rw [intervalIntegral.integral_smul, intervalIntegral_cos_sin_even_eq_integral_Ioi t.α t.β
    (fun x y ↦ k ^ t.a₁ * b0Lin x y ^ t.m₁ * X * k ^ t.a₂ * b0Lin x y ^ t.m₂ * Y *
      k ^ t.a₃ * b0Lin x y ^ t.m₃), real_smul_eq_ofReal_smul, Complex.ofReal_ofNat,
    smul_smul, ← MeasureTheory.integral_smul]
  refine setIntegral_congr_fun measurableSet_Ioi fun z _ ↦ ?_
  dsimp only [b0Lin]; congr 1
  simp_rw [b0Op_tan_pow_cancel hk z, smul_pow, mul_smul_comm, smul_mul_assoc, smul_smul]; congr 1
  have h1 : (1 + z ^ 2 : ℝ) ^ t.m₃ * ((1 + z ^ 2) ^ t.m₂ * (1 + z ^ 2) ^ t.m₁) =
      (1 + z ^ 2) ^ (t.α + t.β + 1) := by
    rw [← pow_add, ← pow_add, show t.m₃ + (t.m₂ + t.m₁) = t.α + t.β + 1 by omega]
  rw [h1, div_mul_cancel₀ _ (pow_ne_zero _ (by positivity))]
private lemma lesch3C_eq_Ioi_sTerm (t : LeschTerm3) (w₁ w₂ w₃ : ℂ) :
    ∫ z in Ioi (0 : ℝ), t.coeff * 4 * ((z ^ (2 * t.β) : ℝ) : ℂ) *
        ((w₁ ^ t.a₁ / (1 + (z : ℂ) ^ 2 * w₁ ^ 2) ^ t.m₁) *
         (w₂ ^ t.a₂ / (1 + (z : ℂ) ^ 2 * w₂ ^ 2) ^ t.m₂) *
         (w₃ ^ t.a₃ / (1 + (z : ℂ) ^ 2 * w₃ ^ 2) ^ t.m₃)) =
      t.coeff * (w₁ ^ t.a₁ * w₂ ^ t.a₂ * w₃ ^ t.a₃ *
        leschIntegral3C t.m₁ t.m₂ t.m₃ t.β w₁ w₂ w₃) := by
  simp only [leschIntegral3C]
  rw [← mul_assoc, ← mul_assoc, ← mul_assoc, ← integral_const_mul]
  exact setIntegral_congr_fun measurableSet_Ioi fun z _ ↦ by ring

private noncomputable def leschPhi (a m : ℕ) (z : ℝ) (w : ℂ) : ℂ :=
  w ^ a / (1 + (z : ℂ) ^ 2 * w ^ 2) ^ m
private noncomputable def leschSTerm3 (t : LeschTerm3) (z : ℝ) (w₁ w₂ w₃ : ℂ) : ℂ :=
  t.coeff * 4 * ((z ^ (2 * t.β) : ℝ) : ℂ) *
    (leschPhi t.a₁ t.m₁ z w₁ * leschPhi t.a₂ t.m₂ z w₂ * leschPhi t.a₃ t.m₃ z w₃)
private noncomputable def leschRop3 {B : Type*} [NormedRing B] [NormedAlgebra ℂ B]
    (k X Y : B) (w₁ w₂ w₃ : ℂ) : B :=
  resolvent k w₁ * X * resolvent k w₂ * Y * resolvent k w₃
private noncomputable def leschAterm3 {B : Type*} [NormedRing B] [NormedAlgebra ℂ B]
    (k X Y : B) (t : LeschTerm3) (z : ℝ) : B :=
  (t.coeff * 4) • ((z ^ (2 * t.β) : ℝ) •
    (k ^ t.a₁ * invOneAddSq k z ^ t.m₁ * X * k ^ t.a₂ * invOneAddSq k z ^ t.m₂ * Y *
     k ^ t.a₃ * invOneAddSq k z ^ t.m₃))
private noncomputable def leschCTerm3 (Rw δ : ℝ) (t : LeschTerm3) : ℝ :=
  ‖t.coeff * 4‖ * max Rw 0 ^ (t.a₁ + t.a₂ + t.a₃) * (δ ^ (t.m₁ + t.m₂ + t.m₃))⁻¹

private noncomputable def leschDom4 (Γ : Cycle) : Set ((ℝ × ℂ × ℂ) × ℂ) :=
  (Ioi 0 ×ˢ Cycle.trace Γ ×ˢ Cycle.trace Γ) ×ˢ Cycle.trace Γ
private noncomputable def cycleLength (Γ : Cycle) : ℝ :=
  ∑ γ ∈ FreeAbelianGroup.support Γ,
    |(FreeAbelianGroup.coeff γ Γ : ℝ)| * ∫ s in Ι γ.a γ.b, ‖deriv γ s‖

/-- **Three-factor operator Lesch vanishing theorem.** In any complex Banach algebra `B`, if `k` has
spectrum inside `openRightSector` and a homogeneous finite linear combination of three-factor scalar
Lesch integrals vanishes for all distinct positive `w₁, w₂, w₃`, then the corresponding angular
operator integral with arbitrary middle elements `X, Y : B` vanishes. -/
theorem operator_lesch_three_vanish {B : Type*} [NormedRing B] [NormedAlgebra ℂ B]
    [CompleteSpace B] {k : B} (hk : spectrum ℂ k ⊆ (openRightSector : Set ℂ))
    (X Y : B) (L : List LeschTerm3)
    (hdeg : ∀ t ∈ L, t.m₁ + t.m₂ + t.m₃ = t.α + t.β + 1)
    (hvanish : ∀ w₁ w₂ w₃ : ℝ, 0 < w₁ → 0 < w₂ → 0 < w₃ → w₁ ≠ w₂ → w₁ ≠ w₃ → w₂ ≠ w₃ →
      (L.map fun t ↦ t.coeff * ((w₁ ^ t.a₁ * w₂ ^ t.a₂ * w₃ ^ t.a₃ *
        leschIntegral3 t.m₁ t.m₂ t.m₃ t.β w₁ w₂ w₃ : ℝ) : ℂ)).sum = 0) :
    ∫ φ in (0 : ℝ)..(2 * π),
      (L.map fun t ↦ t.coeff • ((Real.cos φ ^ (2 * t.α) * Real.sin φ ^ (2 * t.β)) •
        (k ^ t.a₁ * b0Op k (Real.cos φ) (Real.sin φ) ^ t.m₁ * X *
         k ^ t.a₂ * b0Op k (Real.cos φ) (Real.sin φ) ^ t.m₂ * Y *
         k ^ t.a₃ * b0Op k (Real.cos φ) (Real.sin φ) ^ t.m₃))).sum = 0 := by
  obtain ⟨Γ, hΓ, hn, hw⟩ :=
    (spectrum.isCompact k).exists_cycle_windingNumber_eq_one openRightSector.isOpen hk
  have hΓ_in : Γ.IsIn (openRightSector : Set ℂ) :=
    Cycle.isIn_iff.mpr fun _ hz ↦ (Cycle.isIn_iff.mp hΓ hz).1
  have hΓ_res : Γ.IsIn (resolventSet ℂ k) :=
    Cycle.isIn_iff.mpr fun _ hz ↦ spectrum.notMem_iff.mp (Cycle.isIn_iff.mp hΓ hz).2
  obtain ⟨δ, hδ, hδ1, hδ_le⟩ := exists_sq_re_lower_bound_on_trace hΓ_in
  obtain ⟨Rres, hRres⟩ := (Cycle.isCompact_trace Γ).exists_bound_of_continuousOn
    (Cycle.continuousOn_resolvent hΓ_res)
  obtain ⟨Rw, hRw⟩ := (Cycle.isCompact_trace Γ).exists_bound_of_continuousOn continuousOn_id
  have hphi_cont : ∀ a m,
      ContinuousOn (fun p : ℝ × ℂ ↦ leschPhi a m p.1 p.2) (Ioi 0 ×ˢ Cycle.trace Γ) :=
    fun a m ↦ ContinuousOn.div (by fun_prop) (by fun_prop) fun p hp ↦
      pow_ne_zero m (one_add_sq_mul_sq_ne_zero p.1 (Cycle.isIn_iff.mp hΓ_in (mem_prod.mp hp).2))
  have hres_proj : ∀ proj : (ℝ × ℂ × ℂ) × ℂ → ℂ, Continuous proj →
      (∀ p ∈ leschDom4 Γ, proj p ∈ Cycle.trace Γ) →
      ContinuousOn (fun p ↦ resolvent k (proj p)) (leschDom4 Γ) :=
    fun proj hc hmem ↦ (Cycle.continuousOn_resolvent hΓ_res).comp hc.continuousOn hmem
  have hR_cont : ContinuousOn
      (fun p : (ℝ × ℂ × ℂ) × ℂ ↦ leschRop3 k X Y p.1.2.1 p.1.2.2 p.2) (leschDom4 Γ) :=
    ((((hres_proj _ (by fun_prop) fun _ hp ↦ hp.1.2.1).mul continuousOn_const).mul
      (hres_proj _ (by fun_prop) fun _ hp ↦ hp.1.2.2)).mul continuousOn_const).mul
      (hres_proj _ (by fun_prop) fun _ hp ↦ hp.2)
  have hphi_proj : ∀ a m (proj : (ℝ × ℂ × ℂ) × ℂ → ℝ × ℂ), Continuous proj →
      (∀ p ∈ leschDom4 Γ, proj p ∈ Ioi 0 ×ˢ Cycle.trace Γ) →
      ContinuousOn (fun p ↦ leschPhi a m (proj p).1 (proj p).2) (leschDom4 Γ) :=
    fun a m proj hc hmem ↦ (hphi_cont a m).comp hc.continuousOn hmem
  have hs_cont : ∀ t : LeschTerm3, ContinuousOn
      (fun p : (ℝ × ℂ × ℂ) × ℂ ↦ leschSTerm3 t p.1.1 p.1.2.1 p.1.2.2 p.2) (leschDom4 Γ) :=
    fun t ↦ ContinuousOn.mul (by fun_prop)
      (((hphi_proj t.a₁ t.m₁ (fun p ↦ (p.1.1, p.1.2.1)) (by fun_prop)
          fun _ hp ↦ ⟨hp.1.1, hp.1.2.1⟩).mul
        (hphi_proj t.a₂ t.m₂ (fun p ↦ (p.1.1, p.1.2.2)) (by fun_prop)
          fun _ hp ↦ ⟨hp.1.1, hp.1.2.2⟩)).mul
        (hphi_proj t.a₃ t.m₃ (fun p ↦ (p.1.1, p.2)) (by fun_prop) fun _ hp ↦ ⟨hp.1.1, hp.2⟩))
  have hc_nn : ∀ t : LeschTerm3, 0 ≤ leschCTerm3 Rw δ t := fun t ↦ by
    dsimp [leschCTerm3]; positivity
  have hs_bound : ∀ t ∈ L, ∀ z : ℝ, ∀ w₁ ∈ Cycle.trace Γ, ∀ w₂ ∈ Cycle.trace Γ,
      ∀ w₃ ∈ Cycle.trace Γ, ‖leschSTerm3 t z w₁ w₂ w₃‖ ≤ leschCTerm3 Rw δ t * (1 + z ^ 2)⁻¹ :=
    fun t ht z w₁ hw₁ w₂ hw₂ w₃ hw₃ ↦ by
      have hden : ∀ w ∈ Cycle.trace Γ, 1 + z ^ 2 * δ ≤ ‖1 + (z : ℂ) ^ 2 * w ^ 2‖ := fun w hw_tr ↦
        (by nlinarith [hδ_le w hw_tr, sq_nonneg z] : 1 + z ^ 2 * δ ≤ 1 + z ^ 2 * (w ^ 2).re).trans
          (one_add_sq_mul_sq_re_le_norm z w)
      have hdz := lesch_dom_bound (by have := hdeg t ht; omega : t.β < t.m₁ + t.m₂ + t.m₃) hδ hδ1
        (hden w₁ hw₁) (hden w₂ hw₂) (hden w₃ hw₃)
      have hpw : ‖w₁ ^ t.a₁ * w₂ ^ t.a₂ * w₃ ^ t.a₃‖ ≤ max Rw 0 ^ (t.a₁ + t.a₂ + t.a₃) := by
        have hw0 : ∀ w ∈ Cycle.trace Γ, ‖w‖ ≤ max Rw 0 :=
          fun w hw ↦ (hRw w hw).trans (le_max_left Rw 0)
        have := hw0 w₁ hw₁; have := hw0 w₂ hw₂; have := hw0 w₃ hw₃
        simp only [norm_mul, norm_pow, pow_add]; gcongr
      have hfn : ‖leschPhi t.a₁ t.m₁ z w₁ * leschPhi t.a₂ t.m₂ z w₂ * leschPhi t.a₃ t.m₃ z w₃‖ =
          ‖w₁ ^ t.a₁ * w₂ ^ t.a₂ * w₃ ^ t.a₃‖ / (‖1 + (z : ℂ) ^ 2 * w₁ ^ 2‖ ^ t.m₁ *
            ‖1 + (z : ℂ) ^ 2 * w₂ ^ 2‖ ^ t.m₂ * ‖1 + (z : ℂ) ^ 2 * w₃ ^ 2‖ ^ t.m₃) := by
        simp only [leschPhi, norm_mul, norm_div, norm_pow]; ring
      dsimp only [leschSTerm3, leschCTerm3]
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (pow_two_mul_nonneg z t.β),
        hfn]
      have hmul := mul_le_mul (mul_le_mul_of_nonneg_left hpw (norm_nonneg _)) hdz
        (div_nonneg (pow_two_mul_nonneg z t.β) (by positivity))
        (mul_nonneg (norm_nonneg (t.coeff * 4)) (pow_nonneg (le_max_right Rw 0) _))
      calc ‖t.coeff * 4‖ * z ^ (2 * t.β) * (‖w₁ ^ t.a₁ * w₂ ^ t.a₂ * w₃ ^ t.a₃‖ /
              (‖1 + (z : ℂ) ^ 2 * w₁ ^ 2‖ ^ t.m₁ * ‖1 + (z : ℂ) ^ 2 * w₂ ^ 2‖ ^ t.m₂ *
                ‖1 + (z : ℂ) ^ 2 * w₃ ^ 2‖ ^ t.m₃))
          = (‖t.coeff * 4‖ * ‖w₁ ^ t.a₁ * w₂ ^ t.a₂ * w₃ ^ t.a₃‖) * (z ^ (2 * t.β) /
              (‖1 + (z : ℂ) ^ 2 * w₁ ^ 2‖ ^ t.m₁ * ‖1 + (z : ℂ) ^ 2 * w₂ ^ 2‖ ^ t.m₂ *
                ‖1 + (z : ℂ) ^ 2 * w₃ ^ 2‖ ^ t.m₃)) := by ring
        _ ≤ _ := hmul
        _ = _ := by ring
  have hR_bound : ∀ w₁ ∈ Cycle.trace Γ, ∀ w₂ ∈ Cycle.trace Γ, ∀ w₃ ∈ Cycle.trace Γ,
      ‖leschRop3 k X Y w₁ w₂ w₃‖ ≤ max Rres 0 ^ 3 * (‖X‖ * ‖Y‖) := fun w₁ hw₁ w₂ hw₂ w₃ hw₃ ↦ by
    have hr : ∀ w ∈ Cycle.trace Γ, ‖resolvent k w‖ ≤ max Rres 0 :=
      fun w hw ↦ (hRres w hw).trans (le_max_left Rres 0)
    have := hr w₁ hw₁; have := hr w₂ hw₂; have := hr w₃ hw₃
    calc ‖resolvent k w₁ * X * resolvent k w₂ * Y * resolvent k w₃‖
        ≤ ‖resolvent k w₁‖ * ‖X‖ * ‖resolvent k w₂‖ * ‖Y‖ * ‖resolvent k w₃‖ :=
          (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right ((norm_mul_le _ _).trans
            (mul_le_mul_of_nonneg_right ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right
              (norm_mul_le _ _) (norm_nonneg _))) (norm_nonneg _))) (norm_nonneg _))
      _ ≤ max Rres 0 * ‖X‖ * max Rres 0 * ‖Y‖ * max Rres 0 := by gcongr
      _ = max Rres 0 ^ 3 * (‖X‖ * ‖Y‖) := by ring
  have hA_eq : ∀ t : LeschTerm3, ∀ z : ℝ, leschAterm3 k X Y t z = ((2 * π * Complex.I)⁻¹) ^ 3 •
      Cycle.integral (fun w₁ ↦ Cycle.integral (fun w₂ ↦ Cycle.integral (fun w₃ ↦
        leschSTerm3 t z w₁ w₂ w₃ • leschRop3 k X Y w₁ w₂ w₃) Γ) Γ) Γ := fun t z ↦ by
    have hcj : ∀ a m, ContinuousOn (fun w ↦ leschPhi a m z w • resolvent k w) (Cycle.trace Γ) :=
      fun a m ↦ (ContinuousOn.div (by fun_prop) (by fun_prop) fun w hw_tr ↦
        pow_ne_zero m (one_add_sq_mul_sq_ne_zero z (Cycle.isIn_iff.mp hΓ_in hw_tr))).smul
        (Cycle.continuousOn_resolvent hΓ_res)
    have hrhs : Cycle.integral (fun w₁ ↦ Cycle.integral (fun w₂ ↦ Cycle.integral (fun w₃ ↦
        leschSTerm3 t z w₁ w₂ w₃ • leschRop3 k X Y w₁ w₂ w₃) Γ) Γ) Γ =
        (t.coeff * 4 * ((z ^ (2 * t.β) : ℝ) : ℂ)) •
          Cycle.integral (fun w₁ ↦ Cycle.integral (fun w₂ ↦ Cycle.integral (fun w₃ ↦
            (leschPhi t.a₁ t.m₁ z w₁ * leschPhi t.a₂ t.m₂ z w₂ * leschPhi t.a₃ t.m₃ z w₃) •
              leschRop3 k X Y w₁ w₂ w₃) Γ) Γ) Γ := by
      rw [← Cycle.integral_smul]; refine Cycle.integral_congr fun w₁ _ ↦ ?_
      rw [← Cycle.integral_smul]; refine Cycle.integral_congr fun w₂ _ ↦ ?_
      rw [← Cycle.integral_smul]; refine Cycle.integral_congr fun w₃ _ ↦ ?_
      simp only [leschSTerm3, smul_smul]
    dsimp only [leschAterm3]
    rw [hrhs, show k ^ t.a₁ * invOneAddSq k z ^ t.m₁ * X * k ^ t.a₂ * invOneAddSq k z ^ t.m₂ * Y *
        k ^ t.a₃ * invOneAddSq k z ^ t.m₃ = (k ^ t.a₁ * invOneAddSq k z ^ t.m₁) * X *
        (k ^ t.a₂ * invOneAddSq k z ^ t.m₂) * Y * (k ^ t.a₃ * invOneAddSq k z ^ t.m₃) by
        simp only [mul_assoc],
      pow_mul_invOneAddSq_pow_eq_cycle hk hΓ hn hw t.a₁ t.m₁ z,
      pow_mul_invOneAddSq_pow_eq_cycle hk hΓ hn hw t.a₂ t.m₂ z,
      pow_mul_invOneAddSq_pow_eq_cycle hk hΓ hn hw t.a₃ t.m₃ z, real_smul_eq_ofReal_smul]
    simp only [smul_mul_assoc, mul_smul_comm, smul_smul]
    rw [show t.coeff * 4 * (((z ^ (2 * t.β) : ℝ) : ℂ) * ((2 * π * Complex.I)⁻¹ *
        ((2 * π * Complex.I)⁻¹ * (2 * π * Complex.I)⁻¹))) =
        ((2 * π * Complex.I)⁻¹) ^ 3 * (t.coeff * 4 * ((z ^ (2 * t.β) : ℝ) : ℂ)) by ring]
    refine congrArg (fun x : B ↦ (((2 * π * Complex.I)⁻¹) ^ 3 *
      (t.coeff * 4 * ((z ^ (2 * t.β) : ℝ) : ℂ))) • x) ?_
    change Cycle.integral (fun w ↦ leschPhi t.a₁ t.m₁ z w • resolvent k w) Γ * X *
      Cycle.integral (fun w ↦ leschPhi t.a₂ t.m₂ z w • resolvent k w) Γ * Y *
      Cycle.integral (fun w ↦ leschPhi t.a₃ t.m₃ z w • resolvent k w) Γ = _
    rw [cycle_integral_triple_mul (hcj t.a₁ t.m₁) (hcj t.a₂ t.m₂) (hcj t.a₃ t.m₃) X Y]
    refine Cycle.integral_congr fun w₁ _ ↦ Cycle.integral_congr fun w₂ _ ↦
      Cycle.integral_congr fun w₃ _ ↦ ?_
    simp only [leschRop3, leschPhi, smul_mul_assoc, mul_smul_comm, smul_smul, mul_assoc]
    congr 1; ring
  have hcont_inv : Continuous (invOneAddSq k) := continuous_iff_continuousAt.mpr fun z ↦
    ContinuousAt.comp (g := Ring.inverse)
      (by simpa using NormedRing.inverse_continuousAt (isUnit_one_add_sq_smul_sq hk z).unit)
      (by fun_prop : Continuous fun u : ℝ ↦ (1 : B) + ((u ^ 2 : ℝ) : ℂ) • k ^ 2).continuousAt
  have hcont_prod : ∀ {f : ℝ → B}, Continuous f → ∀ t : LeschTerm3,
      Continuous fun u : ℝ ↦ k ^ t.a₁ * f u ^ t.m₁ * X * k ^ t.a₂ * f u ^ t.m₂ * Y *
        k ^ t.a₃ * f u ^ t.m₃ := fun hf t ↦
    ((((((continuous_const.mul (hf.pow _)).mul continuous_const).mul continuous_const).mul
      (hf.pow _)).mul continuous_const).mul continuous_const).mul (hf.pow _)
  have hR_nn : 0 ≤ max Rres 0 ^ 3 * (‖X‖ * ‖Y‖) := by positivity
  have hA_int : ∀ i : Fin L.length, IntegrableOn (leschAterm3 k X Y L[i]) (Ioi 0) := fun i ↦ by
    refine (integrableOn_inv_one_add_sq_Ioi.const_mul (‖((2 * π * Complex.I)⁻¹) ^ 3‖ *
      (cycleLength Γ ^ 3 * (leschCTerm3 Rw δ L[i] * (max Rres 0 ^ 3 * (‖X‖ * ‖Y‖)))))).mono'
      (continuous_const.smul ((continuous_pow _).smul
        (hcont_prod hcont_inv L[i]))).aestronglyMeasurable
      (ae_of_all _ fun z ↦ ?_)
    rw [hA_eq L[i] z, norm_smul]
    have hcb : ‖Cycle.integral (fun w₁ ↦ Cycle.integral (fun w₂ ↦ Cycle.integral (fun w₃ ↦
        leschSTerm3 L[i] z w₁ w₂ w₃ • leschRop3 k X Y w₁ w₂ w₃) Γ) Γ) Γ‖ ≤
        cycleLength Γ * (cycleLength Γ * (cycleLength Γ *
          (leschCTerm3 Rw δ L[i] * (max Rres 0 ^ 3 * (‖X‖ * ‖Y‖)) * (1 + z ^ 2)⁻¹))) :=
      Cycle.norm_integral_le_of_norm_le_const fun w₁ hw₁ ↦
        Cycle.norm_integral_le_of_norm_le_const fun w₂ hw₂ ↦
          Cycle.norm_integral_le_of_norm_le_const fun w₃ hw₃ ↦ by
            rw [norm_smul]
            have hnn : 0 ≤ leschCTerm3 Rw δ L[i] * (1 + z ^ 2)⁻¹ :=
              mul_nonneg (hc_nn _) (inv_nonneg.mpr (by positivity))
            exact (mul_le_mul (hs_bound L[i] (List.getElem_mem _) z w₁ hw₁ w₂ hw₂ w₃ hw₃)
              (hR_bound w₁ hw₁ w₂ hw₂ w₃ hw₃) (norm_nonneg _) hnn).trans_eq (by ring)
    exact (mul_le_mul_of_nonneg_left hcb (norm_nonneg _)).trans_eq (by ring)
  have hcont_b0 := continuous_b0Op_cos_sin hk
  simp_rw [list_map_sum_eq_fin]
  rw [intervalIntegral.integral_finsetSum fun i _ ↦
    (continuous_const.smul (((Real.continuous_cos.pow _).mul (Real.continuous_sin.pow _)).smul
      (hcont_prod hcont_b0 L[i]))).intervalIntegrable _ _]
  have hstep1 : ∀ i : Fin L.length, _ = ∫ z in Ioi (0 : ℝ), leschAterm3 k X Y L[i] z :=
    fun i ↦ angular_term3_eq_Ioi hk X Y L[i] (hdeg L[i] (List.getElem_mem _))
  simp_rw [hstep1]; rw [← MeasureTheory.integral_finsetSum Finset.univ fun i _ ↦ hA_int i]
  have hK_cont : ContinuousOn (fun p : (ℝ × ℂ × ℂ) × ℂ ↦
      (∑ i : Fin L.length, leschSTerm3 L[i] p.1.1 p.1.2.1 p.1.2.2 p.2) •
        leschRop3 k X Y p.1.2.1 p.1.2.2 p.2) (leschDom4 Γ) :=
    (continuousOn_finsetSum _ fun i _ ↦ hs_cont L[i]).smul hR_cont
  have hsum_eq : ∀ z ∈ Ioi (0 : ℝ), ∑ i : Fin L.length, leschAterm3 k X Y L[i] z =
      ((2 * π * Complex.I)⁻¹) ^ 3 • Cycle.integral (fun w₁ ↦ Cycle.integral (fun w₂ ↦
        Cycle.integral (fun w₃ ↦ (∑ i : Fin L.length, leschSTerm3 L[i] z w₁ w₂ w₃) •
          leschRop3 k X Y w₁ w₂ w₃) Γ) Γ) Γ := fun z hz ↦ by
    simp_rw [hA_eq]; rw [← Finset.smul_sum]; congr 1
    rw [cycle3_integral_finsetSum Finset.univ fun i _ ↦ ((hs_cont L[i]).smul hR_cont).comp
      (by fun_prop : Continuous fun p : (ℂ × ℂ) × ℂ ↦ ((z, p.1.1, p.1.2), p.2)).continuousOn
      fun p hp ↦ ⟨⟨hz, (mem_prod.mp (mem_prod.mp hp).1).1, (mem_prod.mp (mem_prod.mp hp).1).2⟩,
        (mem_prod.mp hp).2⟩]
    exact Cycle.integral_congr fun _ _ ↦ Cycle.integral_congr fun _ _ ↦
      Cycle.integral_congr fun _ _ ↦ by simp only [Finset.sum_smul]
  rw [setIntegral_congr_fun measurableSet_Ioi hsum_eq, MeasureTheory.integral_smul]
  have hc_sum_nn : 0 ≤ ∑ i : Fin L.length, leschCTerm3 Rw δ L[i] :=
    Finset.sum_nonneg fun i _ ↦ hc_nn L[i]
  have hFubini : ∫ z in Ioi (0 : ℝ), Cycle.integral (fun w₁ ↦ Cycle.integral (fun w₂ ↦
      Cycle.integral (fun w₃ ↦ (∑ i : Fin L.length, leschSTerm3 L[i] z w₁ w₂ w₃) •
        leschRop3 k X Y w₁ w₂ w₃) Γ) Γ) Γ = 0 := by
    refine integral_Ioi_cycle3_eq_zero (mul_nonneg hc_sum_nn hR_nn) hK_cont
      (fun z _ w₁ hw₁ w₂ hw₂ w₃ hw₃ ↦ ?_) (fun w₁ hw₁ w₂ hw₂ w₃ hw₃ ↦ ?_)
    · have hSb : ‖∑ i : Fin L.length, leschSTerm3 L[i] z w₁ w₂ w₃‖ ≤
          (∑ i : Fin L.length, leschCTerm3 Rw δ L[i]) * (1 + z ^ 2)⁻¹ :=
        (norm_sum_le _ _).trans ((Finset.sum_le_sum (s := (Finset.univ : Finset (Fin L.length)))
          fun i _ ↦ hs_bound L[i] (List.getElem_mem _) z w₁ hw₁ w₂ hw₂ w₃ hw₃).trans_eq
            (Finset.sum_mul ..).symm)
      rw [norm_smul]
      exact (mul_le_mul hSb (hR_bound w₁ hw₁ w₂ hw₂ w₃ hw₃) (norm_nonneg _)
        (mul_nonneg hc_sum_nn (inv_nonneg.mpr (by positivity : (0 : ℝ) ≤ 1 + z ^ 2)))).trans_eq
          (by ring)
    · rw [integral_smul_const]
      have hS_int : ∫ z in Ioi (0 : ℝ), ∑ i : Fin L.length, leschSTerm3 L[i] z w₁ w₂ w₃ =
          ∑ i : Fin L.length, ∫ z in Ioi (0 : ℝ), leschSTerm3 L[i] z w₁ w₂ w₃ :=
        MeasureTheory.integral_finsetSum Finset.univ fun i _ ↦
          (integrableOn_inv_one_add_sq_Ioi.const_mul (leschCTerm3 Rw δ L[i])).mono'
            (((hs_cont L[i]).comp (by fun_prop : Continuous fun z : ℝ ↦
              ((z, w₁, w₂), w₃)).continuousOn fun _ hz ↦ ⟨⟨hz, hw₁, hw₂⟩, hw₃⟩)
              |>.aestronglyMeasurable measurableSet_Ioi)
            (ae_of_all _ fun z ↦ hs_bound L[i] (List.getElem_mem _) z w₁ hw₁ w₂ hw₂ w₃ hw₃)
      rw [hS_int, Finset.sum_congr rfl fun i _ ↦ lesch3C_eq_Ioi_sTerm L[i] w₁ w₂ w₃,
        lesch3C_sum_eq_zero_on_sector L hdeg hvanish (Cycle.isIn_iff.mp hΓ_in hw₁)
        (Cycle.isIn_iff.mp hΓ_in hw₂) (Cycle.isIn_iff.mp hΓ_in hw₃), zero_smul]
  rw [hFubini, smul_zero]

/-- **Two-factor operator Lesch vanishing theorem.** Specialized corollary of
`operator_lesch_three_vanish` with a single middle element `X : B`. -/
theorem operator_lesch_two_vanish {B : Type*} [NormedRing B] [NormedAlgebra ℂ B]
    [CompleteSpace B] {k : B} (hk : spectrum ℂ k ⊆ (openRightSector : Set ℂ))
    (X : B) (L : List LeschTerm2) (hdeg : ∀ t ∈ L, t.m₁ + t.m₂ = t.α + t.β + 1)
    (hvanish : ∀ w₁ w₂ : ℝ, 0 < w₁ → 0 < w₂ → w₁ ≠ w₂ → (L.map fun t ↦ t.coeff *
      ((w₁ ^ t.a₁ * w₂ ^ t.a₂ * leschIntegral3 t.m₁ t.m₂ 0 t.β w₁ w₂ 1 : ℝ) : ℂ)).sum = 0) :
    ∫ φ in (0 : ℝ)..(2 * π), (L.map fun t ↦ t.coeff •
      ((Real.cos φ ^ (2 * t.α) * Real.sin φ ^ (2 * t.β)) •
        (k ^ t.a₁ * b0Op k (Real.cos φ) (Real.sin φ) ^ t.m₁ * X *
         k ^ t.a₂ * b0Op k (Real.cos φ) (Real.sin φ) ^ t.m₂))).sum = 0 := by
  let L3 : List LeschTerm3 := L.map fun t ↦ ⟨t.coeff, t.α, t.β, t.a₁, t.m₁, t.a₂, t.m₂, 0, 0⟩
  simpa only [L3, List.map_map, Function.comp_def, pow_zero, mul_one] using
    operator_lesch_three_vanish hk X 1 L3
      (fun s hs ↦ by obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hs; simpa using hdeg t ht)
      (fun w₁ w₂ w₃ hw₁ hw₂ _ h12 _ _ ↦ by
        simp only [L3, List.map_map]
        rw [List.map_congr_left (g := fun t ↦ t.coeff * ((w₁ ^ t.a₁ * w₂ ^ t.a₂ *
          leschIntegral3 t.m₁ t.m₂ 0 t.β w₁ w₂ 1 : ℝ) : ℂ)) fun t _ ↦ by simp [leschIntegral3_def] ]
        exact hvanish w₁ w₂ hw₁ hw₂ h12)

/-- **One-factor operator Lesch vanishing theorem.** Specialized corollary of
`operator_lesch_three_vanish` for single-factor operator integrals. -/
theorem operator_lesch_one_vanish {B : Type*} [NormedRing B] [NormedAlgebra ℂ B]
    [CompleteSpace B] {k : B} (hk : spectrum ℂ k ⊆ (openRightSector : Set ℂ))
    (L : List LeschTerm1) (hdeg : ∀ t ∈ L, t.m = t.α + t.β + 1)
    (hvanish : ∀ w : ℝ, 0 < w →
      (L.map fun t ↦ t.coeff * ((w ^ t.a * leschIntegral3 t.m 0 0 t.β w 1 1 : ℝ) : ℂ)).sum = 0) :
    ∫ φ in (0 : ℝ)..(2 * π), (L.map fun t ↦ t.coeff •
      ((Real.cos φ ^ (2 * t.α) * Real.sin φ ^ (2 * t.β)) •
        (k ^ t.a * b0Op k (Real.cos φ) (Real.sin φ) ^ t.m))).sum = 0 := by
  let L3 : List LeschTerm3 := L.map fun t ↦ ⟨t.coeff, t.α, t.β, t.a, t.m, 0, 0, 0, 0⟩
  simpa only [L3, List.map_map, Function.comp_def, pow_zero, mul_one] using
    operator_lesch_three_vanish hk 1 1 L3
      (fun s hs ↦ by obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hs; simpa using hdeg t ht)
      (fun w₁ w₂ w₃ hw₁ _ _ _ _ _ ↦ by
        simp only [L3, List.map_map]
        rw [List.map_congr_left (g := fun t ↦ t.coeff * ((w₁ ^ t.a *
          leschIntegral3 t.m 0 0 t.β w₁ 1 1 : ℝ) : ℂ)) fun t _ ↦ by simp [leschIntegral3_def] ]
        exact hvanish w₁ hw₁)
end OperatorLesch
end NoncommutativeGeometry
