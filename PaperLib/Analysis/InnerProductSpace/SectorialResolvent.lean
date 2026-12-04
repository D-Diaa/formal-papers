module

public import PaperLib.Analysis.InnerProductSpace.NumericalRange
public import PaperLib.Analysis.SectorialCalculus.Sector
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Topology.Algebra.Module.LinearPMap
public import TauCeti.Analysis.Normed.Lp.Diagonal.Basic
public import TauCeti.LinearAlgebra.LinearPMap.DomainPow
public import TauCeti.Topology.Algebra.Module.LinearPMap.Resolvent.Basic

import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Normed.Operator.Compact.FredholmAlternative
import TauCeti.Analysis.Normed.Operator.Basic

/-!
# Sectorial Resolvent Estimates, Dense Ranges, and Closed Unbounded Inverses

Numerical-range sectorial resolvent bounds in Hilbert spaces, range density for injective operators
whose numerical range lies in an acute closed sector, closed unbounded inverses via
`LinearPMap.ofInjectiveCLM` and iterated applications `LinearPMap.powApply`, and
infinite-dimensional $\ell^2(\mathbb{N}, \mathbb{C})$ non-vacuity and sharpness witnesses.

## Main declarations

- **Vertex-shifted closed sectors (`Complex`)**:
  `Complex.closedSectorFrom`, `Complex.closedSectorFrom_def`,
  `Complex.mem_closedSectorFrom_iff`, `Complex.mem_closedSectorFrom_iff_sub_mem`,
  `Complex.closedSectorFrom_zero`, `Complex.self_mem_closedSectorFrom`,
  `Complex.isClosed_closedSectorFrom`, `Complex.closedSectorFrom_mono`.
- **Numerical-range sector resolvent bounds (`ContinuousLinearMap`)**:
  `ContinuousLinearMap.sin_min_mul_norm_le_norm_one_sub_smul_apply`,
  `ContinuousLinearMap.isUnit_one_sub_smul_of_numericalRange_subset_closedSector`,
  `ContinuousLinearMap.isUnit_one_sub_smul_of_isCompactOperator_numericalRange_subset_closedSector`,
  `ContinuousLinearMap.norm_ringInverse_one_sub_smul_le_of_numericalRange`,
  `ContinuousLinearMap.norm_units_inv_one_sub_smul_le_of_numericalRange`,
  `ContinuousLinearMap.comp_ringInverse_one_sub_smul`,
  `ContinuousLinearMap.ringInverse_one_sub_smul_comp`,
  `ContinuousLinearMap.ringInverse_one_sub_smul_comm_self`,
  `ContinuousLinearMap.ringInverse_one_sub_smul_comm`,
  `ContinuousLinearMap.analyticOnNhd_ringInverse_one_sub_smul`.
- **Range density and closed unbounded inverse (`LinearPMap`, `ContinuousLinearMap`)**:
  `ContinuousLinearMap.denseRange_of_injective_re_inner_nonneg`,
  `ContinuousLinearMap.denseRange_of_injective_numericalRange_subset_closedSector`,
  `LinearPMap.ofInjectiveCLM`, `LinearPMap.ofInjectiveCLM_domain`,
  `LinearPMap.mem_ofInjectiveCLM_domain_iff`, `LinearPMap.apply_ofInjectiveCLM`,
  `LinearPMap.ofInjectiveCLM_apply_eq`, `LinearPMap.ofInjectiveCLM_apply_map`,
  `LinearPMap.ker_ofInjectiveCLM`, `LinearPMap.ofInjectiveCLM_injective`,
  `LinearPMap.graph_ofInjectiveCLM`, `LinearPMap.isClosed_ofInjectiveCLM`,
  `LinearPMap.domainPow_ofInjectiveCLM_eq_range_pow`, `LinearPMap.powApply`,
  `LinearPMap.powApply_zero`, `LinearPMap.powApply_succ`, `LinearPMap.powApply_one`,
  `LinearPMap.pow_powApply_ofInjectiveCLM`, `LinearPMap.ofInjectiveCLM_powApply_eq`,
  `LinearPMap.ofInjectiveCLM_powApply_map`,
  `LinearPMap.dense_domain_ofInjectiveCLM`,
  `LinearPMap.dense_domain_ofInjectiveCLM_of_numericalRange`,
  `LinearPMap.dense_domainPow_ofInjectiveCLM`,
  `LinearPMap.isResolventAt_ofInjectiveCLM`,
  `LinearPMap.mem_resolventSet_ofInjectiveCLM_iff`,
  `LinearPMap.resolvent_ofInjectiveCLM_eq`.
- **Infinite-dimensional $\ell^2(\mathbb{N}, \mathbb{C})$ witnesses (`ContinuousLinearMap`)**:
  `ContinuousLinearMap.diagSectorialSeq`, `ContinuousLinearMap.diagSectorialOp`,
  `ContinuousLinearMap.isCompactOperator_diagSectorialOp`,
  `ContinuousLinearMap.injective_diagSectorialOp`,
  `ContinuousLinearMap.numericalRange_diagSectorialOp_subset`,
  `ContinuousLinearMap.denseRange_diagSectorialOp`,
  `ContinuousLinearMap.dense_domain_ofInjectiveCLM_diagSectorialOp`,
  `ContinuousLinearMap.isClosed_ofInjectiveCLM_diagSectorialOp`,
  `ContinuousLinearMap.isUnit_one_sub_I_smul_diagSectorialOp`,
  `ContinuousLinearMap.I_mem_resolventSet_ofInjectiveCLM_diagSectorialOp`,
  `ContinuousLinearMap.norm_ringInverse_one_sub_I_smul_diagSectorialOp_le`,
  `ContinuousLinearMap.inv_one_add_I_mem_closedSector`,
  `ContinuousLinearMap.not_isUnit_one_sub_inv_one_add_I_smul_diagSectorialOp`,
  `ContinuousLinearMap.inv_one_add_I_notMem_resolventSet_ofInjectiveCLM_diagSectorialOp`.
-/

@[expose] public section

open Filter Topology
open scoped InnerProductSpace ENNReal lp ComplexConjugate

/-! ### Vertex-Shifted Closed Sectors -/

namespace Complex

/-- The closed sector with vertex $\iota \in \mathbb{C}$ and half-opening angle
$\theta \in \mathbb{R}$, consisting of $\iota$ together with all $\zeta \in \mathbb{C}$
satisfying $|\mathrm{arg}(\zeta - \iota)| \le \theta$. -/
def closedSectorFrom (ι : ℂ) (θ : ℝ) : Set ℂ :=
  {ζ : ℂ | ζ = ι ∨ |Complex.arg (ζ - ι)| ≤ θ}

/-- Definitional unfolding of `Complex.closedSectorFrom`. -/
lemma closedSectorFrom_def (ι : ℂ) (θ : ℝ) :
    closedSectorFrom ι θ = {ζ : ℂ | ζ = ι ∨ |Complex.arg (ζ - ι)| ≤ θ} := rfl

@[simp, grind =]
lemma mem_closedSectorFrom_iff {ι : ℂ} {θ : ℝ} {ζ : ℂ} :
    ζ ∈ closedSectorFrom ι θ ↔ ζ = ι ∨ |Complex.arg (ζ - ι)| ≤ θ := Iff.rfl

/-- Membership in `closedSectorFrom ι θ` reduces by translation to `closedSector θ`. -/
lemma mem_closedSectorFrom_iff_sub_mem {ι : ℂ} {θ : ℝ} {ζ : ℂ} :
    ζ ∈ closedSectorFrom ι θ ↔ ζ - ι ∈ closedSector θ := by
  simp [mem_closedSectorFrom_iff, mem_closedSector_iff, sub_eq_zero]

/-- At the origin vertex `ι = 0`, `closedSectorFrom 0 θ` coincides with `closedSector θ`. -/
@[simp]
lemma closedSectorFrom_zero (θ : ℝ) : closedSectorFrom 0 θ = closedSector θ := by
  ext ζ
  simp

/-- Every vertex-shifted closed sector contains its vertex. -/
lemma self_mem_closedSectorFrom (ι : ℂ) (θ : ℝ) : ι ∈ closedSectorFrom ι θ := Or.inl rfl

/-- Every vertex-shifted closed sector `closedSectorFrom ι θ` is closed in `ℂ`. -/
theorem isClosed_closedSectorFrom (ι : ℂ) (θ : ℝ) : IsClosed (closedSectorFrom ι θ) := by
  have hpre : closedSectorFrom ι θ = (fun ζ : ℂ ↦ ζ - ι) ⁻¹' closedSector θ := by
    ext ζ
    exact mem_closedSectorFrom_iff_sub_mem
  rw [hpre]
  exact (isClosed_closedSector θ).preimage (continuous_id.sub continuous_const)

/-- Monotonicity of `closedSectorFrom` in the opening angle `θ`. -/
lemma closedSectorFrom_mono {ι : ℂ} {θ₁ θ₂ : ℝ} (h : θ₁ ≤ θ₂) :
    closedSectorFrom ι θ₁ ⊆ closedSectorFrom ι θ₂ :=
  fun _ hζ ↦ hζ.imp_right fun harg ↦ harg.trans h

end Complex

/-! ### Elementary Complex-Sector Geometry -/

section ComplexGeometry

private lemma min_abs_sub_add_eq {α θ : ℝ} (hθ0 : 0 ≤ θ) (hα : θ < |α|) :
    min |α - θ| |α + θ| = |α| - θ := by
  rcases le_or_gt 0 α with h0 | h0
  · rw [abs_of_nonneg h0] at hα ⊢
    rw [abs_of_pos (sub_pos.mpr hα), abs_of_nonneg (show 0 ≤ α + θ by linarith)]
    exact min_eq_left (by linarith)
  · rw [abs_of_neg h0] at hα ⊢
    rw [abs_of_neg (show α - θ < 0 by linarith), abs_of_neg (show α + θ < 0 by linarith)]
    rw [min_eq_right (show -(α + θ) ≤ -(α - θ) by linarith)]
    ring

private lemma sin_sq_le_one_sub_two_mul_cos {δ r ψ : ℝ} (hδ0 : 0 < δ) (hδπ : δ < Real.pi)
    (hr : 0 ≤ r) (h1 : δ ≤ ψ) (h2 : ψ ≤ 2 * Real.pi - δ) :
    Real.sin δ ^ 2 ≤ 1 - 2 * r * Real.cos ψ + r ^ 2 := by
  rcases le_total ψ (Real.pi / 2) with hψ1 | hψ1
  · have hsin : Real.sin δ ≤ Real.sin ψ :=
      Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) hψ1 h1
    have hsin0 : 0 ≤ Real.sin δ := (Real.sin_pos_of_pos_of_lt_pi hδ0 hδπ).le
    have hsq : Real.sin δ ^ 2 ≤ Real.sin ψ ^ 2 := pow_le_pow_left₀ hsin0 hsin 2
    have hid : 1 - 2 * r * Real.cos ψ + r ^ 2 = (r - Real.cos ψ) ^ 2 + Real.sin ψ ^ 2 := by
      nlinarith [Real.sin_sq_add_cos_sq ψ]
    nlinarith [sq_nonneg (r - Real.cos ψ)]
  · rcases le_total ψ (3 * Real.pi / 2) with hψ2 | hψ2
    · have hcos_le : Real.cos ψ ≤ 0 := by
        have hmem : ψ - Real.pi ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) :=
          ⟨by linarith, by linarith⟩
        have hnonneg := Real.cos_nonneg_of_mem_Icc hmem
        rw [Real.cos_sub_pi] at hnonneg
        linarith
      have hsin_sq : Real.sin δ ^ 2 ≤ 1 := by
        nlinarith [Real.sin_sq_add_cos_sq δ, sq_nonneg (Real.cos δ)]
      have hmul : 0 ≤ -(2 * r * Real.cos ψ) := by nlinarith
      nlinarith [sq_nonneg r]
    · set ψ' : ℝ := 2 * Real.pi - ψ
      have hψ'1 : δ ≤ ψ' := by dsimp only [ψ']; linarith
      have hψ'2 : ψ' ≤ Real.pi / 2 := by dsimp only [ψ']; linarith
      have hsin : Real.sin δ ≤ Real.sin ψ' :=
        Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) hψ'2 hψ'1
      have hsin0 : 0 ≤ Real.sin δ := (Real.sin_pos_of_pos_of_lt_pi hδ0 hδπ).le
      have hsin_eq : Real.sin ψ' = -Real.sin ψ := by
        dsimp only [ψ']
        rw [Real.sin_two_pi_sub]
      have hsq : Real.sin δ ^ 2 ≤ Real.sin ψ ^ 2 := by
        have hsq' : Real.sin δ ^ 2 ≤ Real.sin ψ' ^ 2 := pow_le_pow_left₀ hsin0 hsin 2
        rwa [hsin_eq, neg_sq] at hsq'
      have hid : 1 - 2 * r * Real.cos ψ + r ^ 2 = (r - Real.cos ψ) ^ 2 + Real.sin ψ ^ 2 := by
        nlinarith [Real.sin_sq_add_cos_sq ψ]
      nlinarith [sq_nonneg (r - Real.cos ψ)]

private lemma sin_min_pos {θ α : ℝ} (hθ0 : 0 ≤ θ) (hα0 : θ < |α|) (hαπ : |α| < Real.pi) :
    0 < Real.sin (min |α - θ| |α + θ|) := by
  rw [min_abs_sub_add_eq hθ0 hα0]
  exact Real.sin_pos_of_pos_of_lt_pi (sub_pos.mpr hα0) (by linarith)

private lemma sin_min_le_norm_one_sub_mul {θ : ℝ} (hθ0 : 0 ≤ θ) {lam z : ℂ}
    (hlam0 : θ < |lam.arg|) (hlamπ : |lam.arg| < Real.pi) (hz : z ∈ Complex.closedSector θ) :
    Real.sin (min |lam.arg - θ| |lam.arg + θ|) ≤ ‖1 - lam * z‖ := by
  have hδpos : 0 < Real.sin (min |lam.arg - θ| |lam.arg + θ|) :=
    sin_min_pos hθ0 hlam0 hlamπ
  rcases Complex.mem_closedSector_iff.mp hz with rfl | hzarg
  · simpa using Real.sin_le_one _
  · set δ : ℝ := min |lam.arg - θ| |lam.arg + θ|
    have hδ_eq : δ = |lam.arg| - θ := min_abs_sub_add_eq hθ0 hlam0
    have hδ0 : 0 < δ := hδ_eq ▸ sub_pos.mpr hlam0
    have hδπ : δ < Real.pi := by rw [hδ_eq]; linarith
    set α : ℝ := lam.arg
    set φ : ℝ := z.arg
    set r : ℝ := ‖lam‖ * ‖z‖
    have hprod_eq : lam * z = (r : ℂ) * Complex.exp (((α + φ : ℝ) : ℂ) * Complex.I) := by
      have hlam_eq : (‖lam‖ : ℂ) * Complex.exp ((α : ℂ) * Complex.I) = lam :=
        Complex.norm_mul_exp_arg_mul_I lam
      have hz_eq : (‖z‖ : ℂ) * Complex.exp ((φ : ℂ) * Complex.I) = z :=
        Complex.norm_mul_exp_arg_mul_I z
      calc lam * z
          = ((‖lam‖ : ℂ) * Complex.exp ((α : ℂ) * Complex.I)) *
              ((‖z‖ : ℂ) * Complex.exp ((φ : ℂ) * Complex.I)) := by rw [hlam_eq, hz_eq]
        _ = (r : ℂ) * (Complex.exp ((α : ℂ) * Complex.I) *
              Complex.exp ((φ : ℂ) * Complex.I)) := by
            simp only [r, Complex.ofReal_mul]; ring
        _ = (r : ℂ) * Complex.exp (((α + φ : ℝ) : ℂ) * Complex.I) := by
            rw [← Complex.exp_add, ← add_mul, ← Complex.ofReal_add]
    have hprod_re : (lam * z).re = r * Real.cos (α + φ) := by
      rw [hprod_eq, Complex.re_ofReal_mul, Complex.exp_mul_I, ← Complex.ofReal_cos,
        ← Complex.ofReal_sin, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im]
      ring
    have hprod_norm : ‖lam * z‖ = r := norm_mul lam z
    have hnorm_sq : ‖1 - lam * z‖ ^ 2 = 1 - 2 * r * Real.cos (α + φ) + r ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.one_re,
        Complex.one_im, zero_sub]
      have hsq : (lam * z).re ^ 2 + (lam * z).im ^ 2 = r ^ 2 := by
        rw [← hprod_norm, Complex.sq_norm, Complex.normSq_apply, ← sq, ← sq]
      nlinarith [hprod_re]
    have hsq_le : Real.sin δ ^ 2 ≤ ‖1 - lam * z‖ ^ 2 := by
      rw [hnorm_sq]
      rcases le_or_gt 0 α with hα | hα
      · have hα_gt : θ < α := by simpa [α, abs_of_nonneg hα] using hlam0
        have hα_lt : α < Real.pi := by simpa [α, abs_of_nonneg hα] using hlamπ
        have hφ_le := abs_le.mp hzarg
        have h1 : δ ≤ α + φ := by rw [hδ_eq, abs_of_nonneg hα]; linarith
        have h2 : α + φ ≤ 2 * Real.pi - δ := by rw [hδ_eq, abs_of_nonneg hα]; linarith
        exact sin_sq_le_one_sub_two_mul_cos hδ0 hδπ (by positivity) h1 h2
      · have hα_gt : θ < -α := by simpa [α, abs_of_neg hα] using hlam0
        have hα_lt : -α < Real.pi := by simpa [α, abs_of_neg hα] using hlamπ
        have hφ_le := abs_le.mp hzarg
        have h1 : δ ≤ -(α + φ) := by rw [hδ_eq, abs_of_neg hα]; linarith
        have h2 : -(α + φ) ≤ 2 * Real.pi - δ := by rw [hδ_eq, abs_of_neg hα]; linarith
        simpa only [Real.cos_neg] using
          sin_sq_le_one_sub_two_mul_cos hδ0 hδπ (by positivity) h1 h2
    nlinarith [norm_nonneg (1 - lam * z), hδpos]

end ComplexGeometry

/-! ### Numerical-Range Sector Resolvent Bounds and Algebraic Identities -/

namespace ContinuousLinearMap

section SectorResolvent

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Pointwise lower bound for `1 - lam • B` when `B.numericalRange ⊆ Complex.closedSector θ`
and `θ < |lam.arg| < π`. -/
theorem sin_min_mul_norm_le_norm_one_sub_smul_apply {B : H →L[ℂ] H} {θ : ℝ} (hθ0 : 0 ≤ θ)
    (hB : B.numericalRange ⊆ Complex.closedSector θ) {lam : ℂ} (hlam0 : θ < |lam.arg|)
    (hlamπ : |lam.arg| < Real.pi) (x : H) :
    Real.sin (min |lam.arg - θ| |lam.arg + θ|) * ‖x‖ ≤ ‖(1 - lam • B) x‖ := by
  by_cases hx : x = 0
  · simp [hx]
  · have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
    set u : H := ((‖x‖ : ℂ)⁻¹) • x
    have hu_norm : ‖u‖ = 1 := by
      rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_norm,
        inv_mul_cancel₀ hx_pos.ne']
    have hu_mem : ⟪u, B u⟫_ℂ ∈ Complex.closedSector θ :=
      hB (B.inner_apply_self_mem_numericalRange hu_norm)
    have hinner : ⟪u, (1 - lam • B) u⟫_ℂ = 1 - lam * ⟪u, B u⟫_ℂ := by
      have h1 : (1 - lam • B) u = u - lam • B u := rfl
      rw [h1, inner_sub_right, inner_self_eq_norm_sq_to_K, hu_norm, RCLike.ofReal_one, one_pow,
        inner_smul_right]
    have hcs : ‖1 - lam * ⟪u, B u⟫_ℂ‖ ≤ ‖(1 - lam • B) u‖ := by
      rw [← hinner]
      calc ‖⟪u, (1 - lam • B) u⟫_ℂ‖ ≤ ‖u‖ * ‖(1 - lam • B) u‖ := norm_inner_le_norm _ _
        _ = ‖(1 - lam • B) u‖ := by rw [hu_norm, one_mul]
    have hsin_u : Real.sin (min |lam.arg - θ| |lam.arg + θ|) ≤ ‖(1 - lam • B) u‖ :=
      (sin_min_le_norm_one_sub_mul hθ0 hlam0 hlamπ hu_mem).trans hcs
    have hmap_u : ‖(1 - lam • B) u‖ = ‖x‖⁻¹ * ‖(1 - lam • B) x‖ := by
      rw [show u = ((‖x‖ : ℂ)⁻¹) • x from rfl, map_smul, norm_smul, norm_inv,
        Complex.norm_real, Real.norm_eq_abs, abs_norm]
    rw [hmap_u, le_inv_mul_iff₀ hx_pos] at hsin_u
    linarith

/-- Uniform norm bound on `Ring.inverse (1 - lam • B)` when
`B.numericalRange ⊆ Complex.closedSector θ` and `θ < |lam.arg| < π`. -/
theorem norm_ringInverse_one_sub_smul_le_of_numericalRange {B : H →L[ℂ] H} {θ : ℝ}
    (hθ0 : 0 ≤ θ) (hB : B.numericalRange ⊆ Complex.closedSector θ) {lam : ℂ}
    (hlam0 : θ < |lam.arg|) (hlamπ : |lam.arg| < Real.pi) :
    ‖Ring.inverse (1 - lam • B)‖ ≤ (Real.sin (min |lam.arg - θ| |lam.arg + θ|))⁻¹ := by
  have hsin_pos : 0 < Real.sin (min |lam.arg - θ| |lam.arg + θ|) :=
    sin_min_pos hθ0 hlam0 hlamπ
  refine norm_ringInverse_le_of_forall_norm_le (inv_nonneg.mpr hsin_pos.le) fun x ↦ ?_
  rw [inv_mul_eq_div, le_div_iff₀ hsin_pos, mul_comm]
  exact sin_min_mul_norm_le_norm_one_sub_smul_apply hθ0 hB hlam0 hlamπ x

/-- Unit-inverse variant of `norm_ringInverse_one_sub_smul_le_of_numericalRange`. -/
theorem norm_units_inv_one_sub_smul_le_of_numericalRange {B : H →L[ℂ] H} {θ : ℝ}
    (hθ0 : 0 ≤ θ) (hB : B.numericalRange ⊆ Complex.closedSector θ) {lam : ℂ}
    (hlam0 : θ < |lam.arg|) (hlamπ : |lam.arg| < Real.pi) {u : (H →L[ℂ] H)ˣ}
    (hu : (u : H →L[ℂ] H) = 1 - lam • B) :
    ‖u.inv‖ ≤ (Real.sin (min |lam.arg - θ| |lam.arg + θ|))⁻¹ := by
  change ‖(↑u⁻¹ : H →L[ℂ] H)‖ ≤ _
  rw [← Ring.inverse_unit u, hu]
  exact norm_ringInverse_one_sub_smul_le_of_numericalRange hθ0 hB hlam0 hlamπ

private lemma lam_ne_zero_of_abs_arg_gt {θ : ℝ} (hθ0 : 0 ≤ θ) {lam : ℂ} (hlam0 : θ < |lam.arg|) :
    lam ≠ 0 := by
  intro h0
  rw [h0, Complex.arg_zero, abs_zero] at hlam0
  linarith

private lemma isUnit_one_sub_smul_of_mem_resolventSet {B : H →L[ℂ] H} {lam : ℂ}
    (hlam : lam ≠ 0) (hres : lam⁻¹ ∈ resolventSet ℂ B) : IsUnit (1 - lam • B) := by
  rw [spectrum.mem_resolventSet_iff, Algebra.algebraMap_eq_smul_one] at hres
  obtain ⟨S, hSL, hSR⟩ := isUnit_iff_exists.mp hres
  have hfactor : lam • (lam⁻¹ • (1 : H →L[ℂ] H) - B) = 1 - lam • B := by
    rw [smul_sub, smul_smul, mul_inv_cancel₀ hlam, one_smul]
  refine isUnit_iff_exists.mpr ⟨lam⁻¹ • S, ?_, ?_⟩
  · calc (1 - lam • B) * (lam⁻¹ • S)
        = (lam • (lam⁻¹ • (1 : H →L[ℂ] H) - B)) * (lam⁻¹ • S) := by rw [hfactor]
      _ = (lam * lam⁻¹) • ((lam⁻¹ • (1 : H →L[ℂ] H) - B) * S) := by
          rw [smul_mul_assoc, mul_smul_comm, smul_smul]
      _ = 1 := by rw [hSL, mul_inv_cancel₀ hlam, one_smul]
  · calc (lam⁻¹ • S) * (1 - lam • B)
        = (lam⁻¹ • S) * (lam • (lam⁻¹ • (1 : H →L[ℂ] H) - B)) := by rw [hfactor]
      _ = (lam⁻¹ * lam) • (S * (lam⁻¹ • (1 : H →L[ℂ] H) - B)) := by
          rw [smul_mul_assoc, mul_smul_comm, smul_smul]
      _ = 1 := by rw [hSR, inv_mul_cancel₀ hlam, one_smul]

/-- Invertibility of `1 - lam • B` for any bounded operator `B` on a complex Hilbert space whose
numerical range lies in `Complex.closedSector θ`, whenever `θ < |lam.arg|`. -/
theorem isUnit_one_sub_smul_of_numericalRange_subset_closedSector [CompleteSpace H]
    {B : H →L[ℂ] H} {θ : ℝ} (hθ0 : 0 ≤ θ) (hB : B.numericalRange ⊆ Complex.closedSector θ)
    {lam : ℂ} (hlam0 : θ < |lam.arg|) : IsUnit (1 - lam • B) := by
  have hlam : lam ≠ 0 := lam_ne_zero_of_abs_arg_gt hθ0 hlam0
  refine isUnit_one_sub_smul_of_mem_resolventSet hlam ?_
  by_contra hspec
  have hmem : lam⁻¹ ∈ spectrum ℂ B := hspec
  have hcl : lam⁻¹ ∈ Complex.closedSector θ :=
    closure_minimal hB (Complex.isClosed_closedSector θ)
      (B.spectrum_subset_closure_numericalRange hmem)
  rcases Complex.mem_closedSector_iff.mp hcl with hinv0 | harg
  · exact inv_ne_zero hlam hinv0
  · rw [Complex.abs_arg_inv] at harg
    linarith

/-- Invertibility of `1 - lam • B` via the compact-operator Fredholm alternative when `B` is
compact, `B.numericalRange ⊆ Complex.closedSector θ`, and `θ < |lam.arg|`. -/
theorem isUnit_one_sub_smul_of_isCompactOperator_numericalRange_subset_closedSector
    [CompleteSpace H] {B : H →L[ℂ] H} (hBc : IsCompactOperator B) {θ : ℝ} (hθ0 : 0 ≤ θ)
    (hB : B.numericalRange ⊆ Complex.closedSector θ) {lam : ℂ} (hlam0 : θ < |lam.arg|) :
    IsUnit (1 - lam • B) := by
  have hlam : lam ≠ 0 := lam_ne_zero_of_abs_arg_gt hθ0 hlam0
  refine isUnit_one_sub_smul_of_mem_resolventSet hlam ?_
  rcases hBc.hasEigenvalue_or_mem_resolventSet (inv_ne_zero hlam) with hEig | hres
  · exfalso
    obtain ⟨v, hv⟩ := hEig.exists_hasEigenvector
    have hv0 : v ≠ 0 := hv.right
    have hv_norm_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv0
    set u : H := ((‖v‖ : ℂ)⁻¹) • v
    have hu_norm : ‖u‖ = 1 := by
      rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_norm,
        inv_mul_cancel₀ hv_norm_pos.ne']
    have hBu : B u = lam⁻¹ • u := by
      have hBv : B v = lam⁻¹ • v := (Module.End.mem_genEigenspace_one.mp hv.left)
      calc B u = ((‖v‖ : ℂ)⁻¹) • B v := B.map_smul _ _
        _ = ((‖v‖ : ℂ)⁻¹) • (lam⁻¹ • v) := by rw [hBv]
        _ = lam⁻¹ • u := smul_comm _ _ _
    have hmem : lam⁻¹ ∈ Complex.closedSector θ := by
      have hinner : ⟪u, B u⟫_ℂ = lam⁻¹ := by
        rw [hBu, inner_smul_right, inner_self_eq_norm_sq_to_K, hu_norm, RCLike.ofReal_one,
          one_pow, mul_one]
      rw [← hinner]
      exact hB (B.inner_apply_self_mem_numericalRange hu_norm)
    rcases Complex.mem_closedSector_iff.mp hmem with hinv0 | harg
    · exact inv_ne_zero hlam hinv0
    · rw [Complex.abs_arg_inv] at harg
      linarith
  · exact hres

end SectorResolvent

section AlgebraicAndAnalytic

variable {𝕜 E : Type*}

/-- Left-multiplication identity for `B` and `Ring.inverse (1 - lam • B)`. -/
theorem comp_ringInverse_one_sub_smul [Field 𝕜] [AddCommGroup E] [TopologicalSpace E] [Module 𝕜 E]
    [IsTopologicalAddGroup E] [ContinuousConstSMul 𝕜 E] (B : E →L[𝕜] E) {lam : 𝕜}
    (hlam : lam ≠ 0) (hu : IsUnit (1 - lam • B)) :
    B ∘L Ring.inverse (1 - lam • B) = lam⁻¹ • (Ring.inverse (1 - lam • B) - 1) := by
  set R : E →L[𝕜] E := Ring.inverse (1 - lam • B)
  have hmul : (1 - lam • B) * R = 1 := Ring.mul_inverse_cancel _ hu
  rw [sub_mul, one_mul, smul_mul_assoc, mul_def] at hmul
  have hlamBR : lam • (B ∘L R) = R - 1 := by
    rw [← hmul]
    abel
  calc B ∘L R = lam⁻¹ • (lam • (B ∘L R)) := (inv_smul_smul₀ hlam _).symm
    _ = lam⁻¹ • (R - 1) := by rw [hlamBR]

/-- Every resolvent `Ring.inverse (1 - lam • B)` commutes with `B`. -/
theorem ringInverse_one_sub_smul_comm_self [CommRing 𝕜] [AddCommGroup E] [TopologicalSpace E]
    [Module 𝕜 E] [IsTopologicalAddGroup E] [ContinuousConstSMul 𝕜 E] (B : E →L[𝕜] E) (lam : 𝕜) :
    Ring.inverse (1 - lam • B) ∘L B = B ∘L Ring.inverse (1 - lam • B) := by
  by_cases hu : IsUnit (1 - lam • B)
  · set R : E →L[𝕜] E := Ring.inverse (1 - lam • B)
    have hL : R * (1 - lam • B) = 1 := Ring.inverse_mul_cancel _ hu
    have hR : (1 - lam • B) * R = 1 := Ring.mul_inverse_cancel _ hu
    have hcomm : B * (1 - lam • B) = (1 - lam • B) * B := by
      rw [mul_sub, sub_mul, mul_one, one_mul, mul_smul_comm, smul_mul_assoc]
    rw [← mul_def, ← mul_def]
    calc R * B = (R * B) * ((1 - lam • B) * R) := by rw [hR, mul_one]
      _ = R * (B * (1 - lam • B)) * R := by simp only [mul_assoc]
      _ = R * ((1 - lam • B) * B) * R := by rw [hcomm]
      _ = (R * (1 - lam • B)) * (B * R) := by simp only [mul_assoc]
      _ = B * R := by rw [hL, one_mul]
  · rw [Ring.inverse_non_unit _ hu, zero_comp, comp_zero]

/-- Right-multiplication identity for `Ring.inverse (1 - lam • B)` and `B`. -/
theorem ringInverse_one_sub_smul_comp [Field 𝕜] [AddCommGroup E] [TopologicalSpace E] [Module 𝕜 E]
    [IsTopologicalAddGroup E] [ContinuousConstSMul 𝕜 E] (B : E →L[𝕜] E) {lam : 𝕜}
    (hlam : lam ≠ 0) (hu : IsUnit (1 - lam • B)) :
    Ring.inverse (1 - lam • B) ∘L B = lam⁻¹ • (Ring.inverse (1 - lam • B) - 1) :=
  (ringInverse_one_sub_smul_comm_self B lam).trans (comp_ringInverse_one_sub_smul B hlam hu)

/-- Resolvents `Ring.inverse (1 - lam • B)` and `Ring.inverse (1 - mu • B)` commute. -/
theorem ringInverse_one_sub_smul_comm [CommRing 𝕜] [AddCommGroup E] [TopologicalSpace E]
    [Module 𝕜 E] [IsTopologicalAddGroup E] [ContinuousConstSMul 𝕜 E] (B : E →L[𝕜] E)
    (lam mu : 𝕜) :
    Ring.inverse (1 - lam • B) ∘L Ring.inverse (1 - mu • B) =
      Ring.inverse (1 - mu • B) ∘L Ring.inverse (1 - lam • B) := by
  by_cases hlam : IsUnit (1 - lam • B)
  · by_cases hmu : IsUnit (1 - mu • B)
    · set R₁ : E →L[𝕜] E := Ring.inverse (1 - lam • B)
      set R₂ : E →L[𝕜] E := Ring.inverse (1 - mu • B)
      have hL1 : R₁ * (1 - lam • B) = 1 := Ring.inverse_mul_cancel _ hlam
      have hR1 : (1 - lam • B) * R₁ = 1 := Ring.mul_inverse_cancel _ hlam
      have hL2 : R₂ * (1 - mu • B) = 1 := Ring.inverse_mul_cancel _ hmu
      have hR2 : (1 - mu • B) * R₂ = 1 := Ring.mul_inverse_cancel _ hmu
      have hcomm12 : (1 - mu • B) * (1 - lam • B) = (1 - lam • B) * (1 - mu • B) := by
        simp only [sub_mul, mul_sub, one_mul, mul_one, smul_mul_assoc, mul_smul_comm, smul_sub,
          smul_smul]
        rw [mul_comm mu lam]
        abel
      have hcommR1 : R₁ * (1 - mu • B) = (1 - mu • B) * R₁ := by
        calc R₁ * (1 - mu • B)
            = R₁ * (1 - mu • B) * ((1 - lam • B) * R₁) := by rw [hR1, mul_one]
          _ = R₁ * ((1 - mu • B) * (1 - lam • B)) * R₁ := by simp only [mul_assoc]
          _ = R₁ * ((1 - lam • B) * (1 - mu • B)) * R₁ := by rw [hcomm12]
          _ = (R₁ * (1 - lam • B)) * ((1 - mu • B) * R₁) := by simp only [mul_assoc]
          _ = (1 - mu • B) * R₁ := by rw [hL1, one_mul]
      rw [← mul_def, ← mul_def]
      calc R₁ * R₂
          = (R₂ * (1 - mu • B)) * (R₁ * R₂) := by rw [hL2, one_mul]
        _ = R₂ * ((1 - mu • B) * R₁) * R₂ := by simp only [mul_assoc]
        _ = R₂ * (R₁ * (1 - mu • B)) * R₂ := by rw [hcommR1]
        _ = (R₂ * R₁) * ((1 - mu • B) * R₂) := by simp only [mul_assoc]
        _ = R₂ * R₁ := by rw [hR2, mul_one]
    · rw [Ring.inverse_non_unit _ hmu, comp_zero, zero_comp]
  · rw [Ring.inverse_non_unit _ hlam, zero_comp, comp_zero]

/-- Operator-norm analyticity of `lam ↦ Ring.inverse (1 - lam • B)` on the unit locus
`{lam | IsUnit (1 - lam • B)}`. -/
theorem analyticOnNhd_ringInverse_one_sub_smul [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [HasSummableGeomSeries (E →L[𝕜] E)]
    (B : E →L[𝕜] E) :
    AnalyticOnNhd 𝕜 (fun lam : 𝕜 ↦ Ring.inverse (1 - lam • B))
      {lam : 𝕜 | IsUnit (1 - lam • B)} := by
  intro lam hlam
  have hinner : AnalyticAt 𝕜 (fun z : 𝕜 ↦ 1 - z • B) lam :=
    analyticAt_const.sub (analyticAt_id.smul analyticAt_const)
  exact (analyticAt_inverse (𝕜 := 𝕜) hlam.unit).comp_of_eq hinner rfl

end AlgebraicAndAnalytic

/-! ### Range Density for Injective Sectorial Bounded Operators -/

section DenseRange

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- An injective bounded operator on a complex Hilbert space whose quadratic form has nonnegative
real part has dense range. -/
theorem denseRange_of_injective_re_inner_nonneg [CompleteSpace H] (B : H →L[ℂ] H)
    (hB : Function.Injective B) (hre : ∀ x : H, 0 ≤ (⟪x, B x⟫_ℂ).re) : DenseRange B := by
  have hrange_eq : Set.range B = ((LinearMap.range B.toLinearMap : Submodule ℂ H) : Set H) := by
    ext x
    simp
  rw [DenseRange, hrange_eq, Submodule.dense_iff_topologicalClosure_eq_top,
    Submodule.topologicalClosure_eq_top_iff, orthogonal_range, Submodule.eq_bot_iff]
  intro x hx
  have hBx_zero : ∀ y : H, ⟪x, B y⟫_ℂ = 0 := fun y ↦ by
    rw [← adjoint_inner_left]
    simp only [LinearMap.mem_ker, coe_coe] at hx
    rw [hx, inner_zero_left]
  have hquad_nonneg : ∀ (y : H) (t : ℝ),
      0 ≤ t * (⟪y, B x⟫_ℂ).re + t ^ 2 * (⟪y, B y⟫_ℂ).re := fun y t ↦ by
    have hpos := hre (x + (t : ℂ) • y)
    have hexp : ⟪x + (t : ℂ) • y, B (x + (t : ℂ) • y)⟫_ℂ =
        (t : ℂ) * ⟪y, B x⟫_ℂ + ((t : ℂ) ^ 2) * ⟪y, B y⟫_ℂ := by
      rw [map_add, map_smul, inner_add_left, inner_add_right, inner_add_right, inner_smul_left,
        inner_smul_left, inner_smul_right, inner_smul_right, Complex.conj_ofReal, hBx_zero x,
        hBx_zero y, mul_zero, zero_add, zero_add]
      ring
    rw [hexp, Complex.add_re, Complex.re_ofReal_mul, ← Complex.ofReal_pow,
      Complex.re_ofReal_mul] at hpos
    exact hpos
  have hre_zero : ∀ y : H, (⟪y, B x⟫_ℂ).re = 0 := fun y ↦ by
    by_contra hne
    set b : ℝ := (⟪y, B y⟫_ℂ).re
    have hb : 0 ≤ b := hre y
    set t : ℝ := -(⟪y, B x⟫_ℂ).re / (2 * (b + 1))
    have hden : 0 < 2 * (b + 1) := by linarith
    have hneg : t * (⟪y, B x⟫_ℂ).re + t ^ 2 * b < 0 := by
      have hsq : t * (⟪y, B x⟫_ℂ).re + t ^ 2 * (b + 1) =
          -(⟪y, B x⟫_ℂ).re ^ 2 / (4 * (b + 1)) := by
        dsimp only [t]
        field_simp [hden.ne']
        ring
      have hnum : 0 < (⟪y, B x⟫_ℂ).re ^ 2 := sq_pos_iff.mpr hne
      have hlt : -(⟪y, B x⟫_ℂ).re ^ 2 / (4 * (b + 1)) < 0 :=
        div_neg_of_neg_of_pos (neg_lt_zero.mpr hnum) (by linarith)
      nlinarith [sq_nonneg t]
    exact hneg.not_ge (hquad_nonneg y t)
  have him_zero : ∀ y : H, (⟪y, B x⟫_ℂ).im = 0 := fun y ↦ by
    have h := hre_zero (Complex.I • y)
    rw [inner_smul_left, Complex.conj_I, neg_mul, Complex.neg_re, Complex.I_mul_re,
      neg_neg] at h
    exact h
  have hinner0 : ∀ y : H, ⟪y, B x⟫_ℂ = 0 := fun y ↦
    Complex.ext (hre_zero y) (him_zero y)
  have hBx : B x = 0 := ext_inner_left ℂ fun y ↦ by rw [hinner0 y, inner_zero_right]
  exact hB (hBx.trans B.map_zero.symm)

/-- An injective bounded operator on a complex Hilbert space whose numerical range is contained in
`Complex.closedSector θ` (`0 ≤ θ < π / 2`) has dense range. -/
theorem denseRange_of_injective_numericalRange_subset_closedSector [CompleteSpace H]
    (B : H →L[ℂ] H) (hB : Function.Injective B) {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ : θ < Real.pi / 2)
    (hBnr : B.numericalRange ⊆ Complex.closedSector θ) : DenseRange B := by
  refine denseRange_of_injective_re_inner_nonneg B hB fun x ↦ ?_
  by_cases hx : x = 0
  · simp [hx]
  · have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
    set u : H := ((‖x‖ : ℂ)⁻¹) • x
    have hu_norm : ‖u‖ = 1 := by
      rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_norm,
        inv_mul_cancel₀ hx_pos.ne']
    have hu_mem : ⟪u, B u⟫_ℂ ∈ Complex.closedSector θ :=
      hBnr (B.inner_apply_self_mem_numericalRange hu_norm)
    have hre_u : 0 ≤ (⟪u, B u⟫_ℂ).re := by
      rcases Complex.mem_closedSector_iff.mp hu_mem with h0 | harg
      · simp [h0]
      · have hcos_pos : 0 < Real.cos θ :=
          Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, hθ0], hθ⟩
        have hcos_le : Real.cos θ ≤ Real.cos (⟪u, B u⟫_ℂ).arg := by
          rw [← Real.cos_abs (⟪u, B u⟫_ℂ).arg]
          exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _)
            (by linarith [Real.pi_pos]) harg
        rw [← Complex.norm_mul_cos_arg ⟪u, B u⟫_ℂ]
        exact mul_nonneg (norm_nonneg _) (hcos_pos.le.trans hcos_le)
    have hquad : ⟪x, B x⟫_ℂ = ((‖x‖ ^ 2 : ℝ) : ℂ) * ⟪u, B u⟫_ℂ := by
      have hxu : x = (‖x‖ : ℂ) • u := by
        rw [show u = ((‖x‖ : ℂ)⁻¹) • x from rfl, smul_smul,
          mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hx_pos.ne'), one_smul]
      conv_lhs => rw [hxu]
      rw [map_smul, inner_smul_left, inner_smul_right, Complex.conj_ofReal, Complex.ofReal_pow]
      ring
    rw [hquad, Complex.re_ofReal_mul]
    exact mul_nonneg (sq_nonneg ‖x‖) hre_u

end DenseRange

end ContinuousLinearMap

/-! ### Closed Unbounded Inverse `LinearPMap.ofInjectiveCLM` and Iterated Application -/

namespace LinearPMap

section OfInjectiveCLM

variable {𝕜 H : Type*} [Ring 𝕜] [AddCommGroup H] [TopologicalSpace H] [Module 𝕜 H]

/-- The unbounded inverse of an injective continuous linear operator `B : H →L[𝕜] H`, defined on
`LinearMap.range B.toLinearMap` by choosing the unique preimage of each range element. -/
noncomputable def ofInjectiveCLM (B : H →L[𝕜] H) (hB : Function.Injective B) : H →ₗ.[𝕜] H where
  domain := LinearMap.range B.toLinearMap
  toFun :=
    { toFun := fun y ↦ (LinearMap.mem_range.mp y.2).choose
      map_add' := fun x y ↦ hB <| by
        have h1 : B (LinearMap.mem_range.mp (x + y).2).choose = (x : H) + (y : H) :=
          (LinearMap.mem_range.mp (x + y).2).choose_spec
        have h2 : B (LinearMap.mem_range.mp x.2).choose = (x : H) :=
          (LinearMap.mem_range.mp x.2).choose_spec
        have h3 : B (LinearMap.mem_range.mp y.2).choose = (y : H) :=
          (LinearMap.mem_range.mp y.2).choose_spec
        change B (LinearMap.mem_range.mp (x + y).2).choose =
          B ((LinearMap.mem_range.mp x.2).choose + (LinearMap.mem_range.mp y.2).choose)
        rw [h1, B.map_add, h2, h3]
      map_smul' := fun c x ↦ hB <| by
        have h1 : B (LinearMap.mem_range.mp (c • x).2).choose = c • (x : H) :=
          (LinearMap.mem_range.mp (c • x).2).choose_spec
        have h2 : B (LinearMap.mem_range.mp x.2).choose = (x : H) :=
          (LinearMap.mem_range.mp x.2).choose_spec
        change B (LinearMap.mem_range.mp (c • x).2).choose =
          B (c • (LinearMap.mem_range.mp x.2).choose)
        rw [h1, B.map_smul, h2] }

/-- The domain of `ofInjectiveCLM B hB` is the range of `B`. -/
lemma ofInjectiveCLM_domain (B : H →L[𝕜] H) (hB : Function.Injective B) :
    (ofInjectiveCLM B hB).domain = LinearMap.range B.toLinearMap := rfl

/-- Membership in `(ofInjectiveCLM B hB).domain` means lying in the range of `B`. -/
lemma mem_ofInjectiveCLM_domain_iff (B : H →L[𝕜] H) (hB : Function.Injective B) {y : H} :
    y ∈ (ofInjectiveCLM B hB).domain ↔ ∃ x : H, B x = y := Iff.rfl

/-- Applying `B` to `(ofInjectiveCLM B hB) y` recovers `y`. -/
@[simp, grind =]
lemma apply_ofInjectiveCLM (B : H →L[𝕜] H) (hB : Function.Injective B)
    (y : (ofInjectiveCLM B hB).domain) :
    B (ofInjectiveCLM B hB y) = (y : H) :=
  (LinearMap.mem_range.mp y.2).choose_spec

/-- Evaluation of `ofInjectiveCLM B hB` from an explicit preimage equation `B x = y`. -/
theorem ofInjectiveCLM_apply_eq (B : H →L[𝕜] H) (hB : Function.Injective B)
    {y : (ofInjectiveCLM B hB).domain} {x : H} (hxy : B x = (y : H)) :
    ofInjectiveCLM B hB y = x :=
  hB ((apply_ofInjectiveCLM B hB y).trans hxy.symm)

@[simp, grind =]
lemma ofInjectiveCLM_apply_map (B : H →L[𝕜] H) (hB : Function.Injective B) (x : H)
    (hx : B x ∈ (ofInjectiveCLM B hB).domain := ⟨x, rfl⟩) :
    ofInjectiveCLM B hB ⟨B x, hx⟩ = x :=
  ofInjectiveCLM_apply_eq B hB rfl

/-- The unbounded inverse `ofInjectiveCLM B hB` has trivial kernel. -/
@[simp]
theorem ker_ofInjectiveCLM (B : H →L[𝕜] H) (hB : Function.Injective B) :
    (ofInjectiveCLM B hB).ker = ⊥ := by
  rw [ker_eq_bot']
  intro y hy
  exact Subtype.ext (by rw [← apply_ofInjectiveCLM B hB y, hy, B.map_zero]; rfl)

/-- The unbounded inverse `ofInjectiveCLM B hB` is injective on its domain. -/
theorem ofInjectiveCLM_injective (B : H →L[𝕜] H) (hB : Function.Injective B) :
    Function.Injective (ofInjectiveCLM B hB) :=
  ker_eq_bot.mp (ker_ofInjectiveCLM B hB)

end OfInjectiveCLM

section ClosedGraph

variable {𝕜 H : Type*} [CommRing 𝕜] [AddCommGroup H] [TopologicalSpace H] [Module 𝕜 H]

/-- Explicit characterization of the graph of `ofInjectiveCLM B hB`. -/
theorem graph_ofInjectiveCLM (B : H →L[𝕜] H) (hB : Function.Injective B) :
    ((ofInjectiveCLM B hB).graph : Set (H × H)) = {p : H × H | B p.2 = p.1} := by
  ext ⟨y, x⟩
  rw [SetLike.mem_coe, mem_graph_iff, Set.mem_ofPred_eq]
  refine ⟨?_, fun h ↦ ⟨⟨y, x, h⟩, rfl, ofInjectiveCLM_apply_eq B hB h⟩⟩
  rintro ⟨u, rfl, rfl⟩
  exact apply_ofInjectiveCLM B hB u

/-- On any Hausdorff topological module, `ofInjectiveCLM B hB` is a closed operator. -/
theorem isClosed_ofInjectiveCLM [T2Space H] (B : H →L[𝕜] H) (hB : Function.Injective B) :
    (ofInjectiveCLM B hB).IsClosed := by
  rw [LinearPMap.IsClosed, graph_ofInjectiveCLM B hB]
  exact isClosed_eq (B.continuous.comp continuous_snd) continuous_fst

end ClosedGraph

section DomainPowAndPowApply

variable {R E : Type*} [Ring R] [AddCommGroup E] [Module R E]

/-- Iterated application `W^n x` of a partial linear map `W` to a vector `x ∈ W.domainPow n`. -/
def powApply (W : E →ₗ.[R] E) : (n : ℕ) → ∀ x : E, x ∈ W.domainPow n → E
  | 0, x, _ => x
  | n + 1, x, hx =>
    W.powApply n (W ⟨x, domainPow_succ_le_domain W n hx⟩) (apply_mem_domainPow hx)

@[simp, grind =]
lemma powApply_zero (W : E →ₗ.[R] E) (x : E) (hx : x ∈ W.domainPow 0) :
    W.powApply 0 x hx = x := rfl

lemma powApply_succ (W : E →ₗ.[R] E) (n : ℕ) (x : E) (hx : x ∈ W.domainPow (n + 1)) :
    W.powApply (n + 1) x hx =
      W.powApply n (W ⟨x, domainPow_succ_le_domain W n hx⟩) (apply_mem_domainPow hx) := rfl

@[simp]
lemma powApply_one (W : E →ₗ.[R] E) (x : E) (hx : x ∈ W.domainPow 1) :
    W.powApply 1 x hx = W ⟨x, domainPow_one W ▸ hx⟩ := rfl

/-- `powApply` depends only on the vector value, not on the membership proof. -/
lemma powApply_congr (W : E →ₗ.[R] E) {n : ℕ} {x y : E} (hxy : x = y)
    (hx : x ∈ W.domainPow n) (hy : y ∈ W.domainPow n) :
    W.powApply n x hx = W.powApply n y hy := by
  subst hxy
  rfl

/-- `W.powApply n` maps `0` to `0`. -/
@[simp]
lemma powApply_zero_arg (W : E →ₗ.[R] E) (n : ℕ)
    (hx : (0 : E) ∈ W.domainPow n := (W.domainPow n).zero_mem) :
    W.powApply n 0 hx = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [powApply_succ]
    refine (powApply_congr W ?_ _ ((W.domainPow n).zero_mem)).trans (ih _)
    change W (0 : W.domain) = 0
    exact W.map_zero

/-- Additivity of `W.powApply n`. -/
lemma powApply_add (W : E →ₗ.[R] E) (n : ℕ) {x y : E}
    (hx : x ∈ W.domainPow n) (hy : y ∈ W.domainPow n) :
    W.powApply n (x + y) ((W.domainPow n).add_mem hx hy) =
      W.powApply n x hx + W.powApply n y hy := by
  induction n generalizing x y with
  | zero => rfl
  | succ n ih =>
    rw [powApply_succ, powApply_succ, powApply_succ]
    have hadd : W ⟨x + y, domainPow_succ_le_domain W n ((W.domainPow (n + 1)).add_mem hx hy)⟩ =
        W ⟨x, domainPow_succ_le_domain W n hx⟩ + W ⟨y, domainPow_succ_le_domain W n hy⟩ := by
      rw [← W.map_add]
      rfl
    exact (powApply_congr W hadd _ _).trans (ih _ _)

/-- Homogeneity of `W.powApply n`. -/
lemma powApply_smul (W : E →ₗ.[R] E) (n : ℕ) (c : R) {x : E} (hx : x ∈ W.domainPow n) :
    W.powApply n (c • x) ((W.domainPow n).smul_mem c hx) = c • W.powApply n x hx := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [powApply_succ, powApply_succ]
    have hsmul : W ⟨c • x, domainPow_succ_le_domain W n ((W.domainPow (n + 1)).smul_mem c hx)⟩ =
        c • W ⟨x, domainPow_succ_le_domain W n hx⟩ := by
      rw [← W.map_smul]
      rfl
    exact (powApply_congr W hsmul _ _).trans (ih _)

/-- If `x ∈ W.domainPow (n + 1)`, then `W^n x` lies in `W.domain`. -/
lemma powApply_mem_domain_of_mem_domainPow_succ (W : E →ₗ.[R] E) (n : ℕ) {x : E}
    (hx : x ∈ W.domainPow (n + 1)) :
    W.powApply n x (domainPow_succ_le W n hx) ∈ W.domain := by
  induction n generalizing x with
  | zero =>
    rw [powApply_zero, ← domainPow_one W]
    exact hx
  | succ n ih =>
    rw [powApply_succ]
    exact ih (apply_mem_domainPow hx)

/-- Right-recursion for `powApply`: `W^(n + 1) x = W (W^n x)`. -/
lemma powApply_succ_right (W : E →ₗ.[R] E) (n : ℕ) {x : E} (hx : x ∈ W.domainPow (n + 1)) :
    W.powApply (n + 1) x hx =
      W ⟨W.powApply n x (domainPow_succ_le W n hx),
        powApply_mem_domain_of_mem_domainPow_succ W n hx⟩ := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [powApply_succ, ih (apply_mem_domainPow hx)]
    rfl

end DomainPowAndPowApply

section OfInjectiveCLMPow

variable {𝕜 H : Type*} [Ring 𝕜] [AddCommGroup H] [TopologicalSpace H] [Module 𝕜 H]
  [IsTopologicalAddGroup H]

private lemma injective_pow (B : H →L[𝕜] H) (hB : Function.Injective B) (n : ℕ) :
    Function.Injective (B ^ n) := by
  induction n with
  | zero => simpa using Function.injective_id
  | succ n ih =>
    intro a b hab
    rw [pow_succ', mul_apply_eq_comp, mul_apply_eq_comp] at hab
    exact ih (hB hab)

/-- The `n`-th iterated domain of `ofInjectiveCLM B hB` equals the range of `B ^ n`. -/
theorem domainPow_ofInjectiveCLM_eq_range_pow (B : H →L[𝕜] H) (hB : Function.Injective B)
    (n : ℕ) :
    (ofInjectiveCLM B hB).domainPow n = LinearMap.range (B ^ n).toLinearMap := by
  induction n with
  | zero =>
    rw [domainPow_zero, pow_zero]
    ext x
    simp
  | succ n ih =>
    ext x
    rw [mem_domainPow_succ, ih]
    constructor
    · rintro ⟨hx, y, hy⟩
      refine ⟨y, ?_⟩
      change (B ^ (n + 1)) y = x
      rw [pow_succ', mul_apply_eq_comp]
      change B ((B ^ n).toLinearMap y) = x
      rw [hy]
      exact apply_ofInjectiveCLM B hB ⟨x, hx⟩
    · rintro ⟨y, hy⟩
      change (B ^ (n + 1)) y = x at hy
      rw [pow_succ', mul_apply_eq_comp] at hy
      have hx : x ∈ (ofInjectiveCLM B hB).domain := ⟨(B ^ n) y, hy⟩
      refine ⟨hx, y, ?_⟩
      change (B ^ n) y = ofInjectiveCLM B hB ⟨x, hx⟩
      exact (ofInjectiveCLM_apply_eq B hB hy).symm

/-- Applying `B ^ n` to `(ofInjectiveCLM B hB).powApply n x hx` recovers `x`. -/
theorem pow_powApply_ofInjectiveCLM (B : H →L[𝕜] H) (hB : Function.Injective B) (n : ℕ)
    {x : H} (hx : x ∈ (ofInjectiveCLM B hB).domainPow n) :
    (B ^ n) ((ofInjectiveCLM B hB).powApply n x hx) = x := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [powApply_succ, pow_succ', mul_apply_eq_comp, ih]
    exact apply_ofInjectiveCLM B hB ⟨x, domainPow_succ_le_domain _ n hx⟩

/-- Uniqueness characterization of `(ofInjectiveCLM B hB).powApply n` from `(B ^ n) y = x`. -/
theorem ofInjectiveCLM_powApply_eq (B : H →L[𝕜] H) (hB : Function.Injective B) {n : ℕ}
    {x y : H} (hx : x ∈ (ofInjectiveCLM B hB).domainPow n) (hxy : (B ^ n) y = x) :
    (ofInjectiveCLM B hB).powApply n x hx = y :=
  injective_pow B hB n ((pow_powApply_ofInjectiveCLM B hB n hx).trans hxy.symm)

@[simp, grind =]
lemma ofInjectiveCLM_powApply_map (B : H →L[𝕜] H) (hB : Function.Injective B) (n : ℕ)
    (y : H) (hy : (B ^ n) y ∈ (ofInjectiveCLM B hB).domainPow n) :
    (ofInjectiveCLM B hB).powApply n ((B ^ n) y) hy = y :=
  ofInjectiveCLM_powApply_eq B hB hy rfl

end OfInjectiveCLMPow

section DenseDomainAndResolvent

/-- If `B` is injective and has dense range, then `ofInjectiveCLM B hB` is densely defined. -/
theorem dense_domain_ofInjectiveCLM {𝕜 H : Type*} [Ring 𝕜] [AddCommGroup H]
    [TopologicalSpace H] [Module 𝕜 H] (B : H →L[𝕜] H) (hB : Function.Injective B)
    (hd : DenseRange B) : Dense ((ofInjectiveCLM B hB).domain : Set H) := by
  rw [DenseRange] at hd
  simpa only [ofInjectiveCLM_domain, LinearMap.coe_range, ContinuousLinearMap.coe_coe] using hd

/-- If `B` on a complex Hilbert space is injective with `B.numericalRange ⊆ Complex.closedSector θ`
(`0 ≤ θ < π / 2`), then `ofInjectiveCLM B hB` is densely defined. -/
theorem dense_domain_ofInjectiveCLM_of_numericalRange {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (B : H →L[ℂ] H) (hB : Function.Injective B)
    {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ : θ < Real.pi / 2)
    (hBnr : B.numericalRange ⊆ Complex.closedSector θ) :
    Dense ((ofInjectiveCLM B hB).domain : Set H) :=
  dense_domain_ofInjectiveCLM B hB
    (B.denseRange_of_injective_numericalRange_subset_closedSector hB hθ0 hθ hBnr)

/-- Every iterated domain `(ofInjectiveCLM B hB).domainPow n` is dense whenever `B` has dense
range. -/
theorem dense_domainPow_ofInjectiveCLM {𝕜 H : Type*} [Ring 𝕜] [AddCommGroup H]
    [TopologicalSpace H] [Module 𝕜 H] [IsTopologicalAddGroup H]
    (B : H →L[𝕜] H) (hB : Function.Injective B) (hd : DenseRange B) (n : ℕ) :
    Dense ((ofInjectiveCLM B hB).domainPow n : Set H) := by
  rw [domainPow_ofInjectiveCLM_eq_range_pow]
  change Dense (Set.range (B ^ n))
  induction n with
  | zero =>
    rw [pow_zero]
    exact Function.Surjective.denseRange Function.surjective_id
  | succ n ih =>
    rw [pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.coe_comp]
    exact DenseRange.comp hd ih B.continuous

variable {𝕜 H : Type*} [CommRing 𝕜] [AddCommGroup H] [TopologicalSpace H] [Module 𝕜 H]
  [IsTopologicalAddGroup H] [ContinuousConstSMul 𝕜 H]

/-- When `1 - lam • B` is a unit, `-B ∘L Ring.inverse (1 - lam • B)` inverts
`lam • I - ofInjectiveCLM B hB`. -/
theorem isResolventAt_ofInjectiveCLM (B : H →L[𝕜] H) (hB : Function.Injective B) {lam : 𝕜}
    (hu : IsUnit (1 - lam • B)) :
    IsResolventAt (ofInjectiveCLM B hB) lam (-B ∘L Ring.inverse (1 - lam • B)) := by
  set R : H →L[𝕜] H := Ring.inverse (1 - lam • B)
  have hmulR : (1 - lam • B) * R = 1 := Ring.mul_inverse_cancel _ hu
  have hmulL : R * (1 - lam • B) = 1 := Ring.inverse_mul_cancel _ hu
  refine ⟨fun y ↦ ⟨-R y, ?_⟩, fun y ↦ ?_, fun x ↦ ?_⟩
  · change B (-R y) = (-B ∘L R) y
    simp
  · have hmem : (-B ∘L R) y ∈ (ofInjectiveCLM B hB).domain := ⟨-R y, by simp⟩
    have hev : ofInjectiveCLM B hB ⟨(-B ∘L R) y, hmem⟩ = -R y :=
      ofInjectiveCLM_apply_eq B hB (by simp)
    rw [hev]
    have hy := congrArg (fun T : H →L[𝕜] H ↦ T y) hmulR
    simp only [mul_apply_eq_comp, _root_.sub_apply, one_apply_eq_self, _root_.smul_apply] at hy
    calc lam • ((-B ∘L R) y) - (-R y) = R y - lam • B (R y) := by simp; abel
      _ = y := hy
  · have hBx : B (ofInjectiveCLM B hB x) = (x : H) := apply_ofInjectiveCLM B hB x
    have h1 := congrArg (fun T : H →L[𝕜] H ↦ T (ofInjectiveCLM B hB x)) hmulL
    simp only [mul_apply_eq_comp, _root_.sub_apply, one_apply_eq_self, _root_.smul_apply, hBx] at h1
    calc (-B ∘L R) (lam • (x : H) - ofInjectiveCLM B hB x)
        = -B (R (lam • (x : H) - ofInjectiveCLM B hB x)) := rfl
      _ = B (-R (lam • (x : H) - ofInjectiveCLM B hB x)) := (B.map_neg _).symm
      _ = B (R (ofInjectiveCLM B hB x - lam • (x : H))) := by rw [← R.map_neg, neg_sub]
      _ = B (ofInjectiveCLM B hB x) := by rw [h1]
      _ = (x : H) := hBx

/-- Equivalence between resolvent membership for `ofInjectiveCLM B hB` and unit invertibility of
`1 - lam • B`. -/
theorem mem_resolventSet_ofInjectiveCLM_iff (B : H →L[𝕜] H) (hB : Function.Injective B)
    (lam : 𝕜) :
    lam ∈ (ofInjectiveCLM B hB).resolventSet ↔ IsUnit (1 - lam • B) := by
  refine ⟨fun hlam ↦ ?_, fun hu ↦ (isResolventAt_ofInjectiveCLM B hB hu).mem_resolventSet⟩
  set R : H →L[𝕜] H := (ofInjectiveCLM B hB).resolvent lam
  refine isUnit_iff_exists.mpr ⟨1 - lam • R, ?_, ?_⟩
  · ext y
    have hmem : R y ∈ (ofInjectiveCLM B hB).domain := resolvent_mem_domain hlam y
    have hBy : B (ofInjectiveCLM B hB ⟨R y, hmem⟩) = R y := apply_ofInjectiveCLM B hB ⟨R y, hmem⟩
    rw [apply_resolvent hlam y] at hBy
    have hBy' : B (y - lam • R y) = -R y := by
      rw [← neg_sub (lam • R y) y, B.map_neg, hBy]
    rw [mul_apply_eq_comp]
    calc (1 - lam • B) ((1 - lam • R) y)
        = (1 - lam • R) y - lam • B ((1 - lam • R) y) := rfl
      _ = (y - lam • R y) - lam • B (y - lam • R y) := rfl
      _ = (y - lam • R y) - lam • (-R y) := by rw [hBy']
      _ = y := by rw [smul_neg, sub_neg_eq_add, sub_add_cancel]
  · ext x
    have hxmem : B x ∈ (ofInjectiveCLM B hB).domain := ⟨x, rfl⟩
    have hleft := resolvent_smul_sub_apply hlam ⟨B x, hxmem⟩
    rw [ofInjectiveCLM_apply_map] at hleft
    have hR : R ((1 - lam • B) x) = -B x := by
      calc R ((1 - lam • B) x) = R (-(lam • B x - x)) := by simp [neg_sub]
        _ = -R (lam • B x - x) := R.map_neg _
        _ = -B x := by rw [hleft]
    rw [mul_apply_eq_comp]
    calc (1 - lam • R) ((1 - lam • B) x)
        = (1 - lam • B) x - lam • R ((1 - lam • B) x) := rfl
      _ = (x - lam • B x) - lam • (-B x) := by rw [hR]; rfl
      _ = x := by rw [smul_neg, sub_neg_eq_add, sub_add_cancel]

/-- Explicit formula for the resolvent of `ofInjectiveCLM B hB` in terms of
`Ring.inverse (1 - lam • B)`. -/
theorem resolvent_ofInjectiveCLM_eq (B : H →L[𝕜] H) (hB : Function.Injective B) {lam : 𝕜}
    (hu : IsUnit (1 - lam • B)) :
    (ofInjectiveCLM B hB).resolvent lam = -B ∘L Ring.inverse (1 - lam • B) :=
  resolvent_eq_of_isResolventAt (isResolventAt_ofInjectiveCLM B hB hu)

end DenseDomainAndResolvent

end LinearPMap

/-! ### Infinite-Dimensional $\ell^2(\mathbb{N}, \mathbb{C})$ Non-Vacuity and Sharpness Witnesses -/

namespace ContinuousLinearMap

section L2Witness

/-- Coefficient sequence `(1 + i) / (n + 1)` in `ℓ^∞(ℕ, ℂ)`. -/
noncomputable def diagSectorialSeq : ℓ^∞(ℕ, ℂ) :=
  ⟨fun n : ℕ ↦ (1 + Complex.I) / ((n : ℂ) + 1),
    memℓp_infty ⟨‖1 + Complex.I‖, by
      rintro _ ⟨n, rfl⟩
      dsimp only
      have hden : ‖(n : ℂ) + 1‖ = (n : ℝ) + 1 := by
        have hcast : ((n : ℂ) + 1) = (((n : ℝ) + 1 : ℝ) : ℂ) := by push_cast; rfl
        rw [hcast, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      rw [norm_div, hden]
      exact div_le_self (norm_nonneg _) (by linarith [Nat.cast_nonneg (α := ℝ) n])⟩⟩

lemma diagSectorialSeq_def (n : ℕ) :
    diagSectorialSeq n = (1 + Complex.I) / ((n : ℂ) + 1) := rfl

/-- Concrete compact injective sectorial diagonal operator on `lp (fun _ : ℕ ↦ ℂ) 2` with entries
`(1 + i) / (n + 1)`. -/
noncomputable def diagSectorialOp : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 :=
  lp.diagonalCLM (p := 2) diagSectorialSeq

lemma diagSectorialOp_def :
    diagSectorialOp = lp.diagonalCLM (p := 2) diagSectorialSeq := rfl

@[simp, grind =]
lemma diagSectorialOp_apply (x : lp (fun _ : ℕ ↦ ℂ) 2) (n : ℕ) :
    diagSectorialOp x n = ((1 + Complex.I) / ((n : ℂ) + 1)) * x n := by
  rw [diagSectorialOp_def, lp.diagonalCLM_apply, diagSectorialSeq_def]

private lemma one_add_I_ne_zero : (1 + Complex.I : ℂ) ≠ 0 := by
  intro h
  have := congrArg Complex.re h
  norm_num at this

private lemma arg_one_add_I : Complex.arg (1 + Complex.I) = Real.pi / 4 := by
  have hsq : Real.sqrt 2 * (Real.sqrt 2 / 2) = 1 := by
    calc Real.sqrt 2 * (Real.sqrt 2 / 2) = (Real.sqrt 2 * Real.sqrt 2) / 2 := by ring
      _ = 2 / 2 := by rw [Real.mul_self_sqrt (by norm_num)]
      _ = 1 := by norm_num
  have hre : (1 + Complex.I : ℂ) =
      (Real.sqrt 2 : ℂ) *
        (Complex.cos (Real.pi / 4 : ℝ) + Complex.sin (Real.pi / 4 : ℝ) * Complex.I) := by
    rw [← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_div_four, Real.sin_pi_div_four]
    apply Complex.ext <;> simp [hsq]
  rw [hre]
  exact Complex.arg_mul_cos_add_sin_mul_I (Real.sqrt_pos.mpr (by norm_num))
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩

/-- The diagonal witness operator `diagSectorialOp` is compact. -/
theorem isCompactOperator_diagSectorialOp : IsCompactOperator diagSectorialOp := by
  rw [diagSectorialOp_def]
  refine lp.isCompactOperator_diagonalCLM diagSectorialSeq ?_
  rw [Nat.cofinite_eq_atTop]
  have hlim : Tendsto (fun n : ℕ ↦ ‖1 + Complex.I‖ * (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      tendsto_const_nhds.mul (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  refine hlim.congr fun n ↦ ?_
  have hden : ‖(n : ℂ) + 1‖ = (n : ℝ) + 1 := by
    have hcast : ((n : ℂ) + 1) = (((n : ℝ) + 1 : ℝ) : ℂ) := by push_cast; rfl
    rw [hcast, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  rw [diagSectorialSeq_def, norm_div, hden]
  ring

/-- The diagonal witness operator `diagSectorialOp` is injective. -/
theorem injective_diagSectorialOp : Function.Injective diagSectorialOp := by
  intro x y hxy
  ext n
  have hn := congrArg (fun v : lp (fun _ : ℕ ↦ ℂ) 2 ↦ v n) hxy
  rw [diagSectorialOp_apply, diagSectorialOp_apply] at hn
  have hne : (1 + Complex.I) / ((n : ℂ) + 1) ≠ 0 :=
    div_ne_zero one_add_I_ne_zero (by exact_mod_cast Nat.succ_ne_zero n)
  exact mul_left_cancel₀ hne hn

/-- The numerical range of `diagSectorialOp` lies in `Complex.closedSector (Real.pi / 4)`. -/
theorem numericalRange_diagSectorialOp_subset :
    diagSectorialOp.numericalRange ⊆ Complex.closedSector (Real.pi / 4) := by
  intro z hz
  obtain ⟨x, _, rfl⟩ := mem_numericalRange_iff.mp hz
  have hinner : ⟪x, diagSectorialOp x⟫_ℂ =
      (1 + Complex.I) * ((∑' n : ℕ, ‖x n‖ ^ 2 / ((n : ℝ) + 1) : ℝ) : ℂ) := by
    rw [lp.inner_eq_tsum]
    have hterm : ∀ n : ℕ, ⟪x n, diagSectorialOp x n⟫_ℂ =
        (1 + Complex.I) * (((‖x n‖ ^ 2 / ((n : ℝ) + 1) : ℝ) : ℂ)) := fun n ↦ by
      rw [diagSectorialOp_apply, ← smul_eq_mul, inner_smul_right, inner_self_eq_norm_sq_to_K,
        RCLike.ofReal_eq_complex_ofReal]
      push_cast
      ring
    simp_rw [hterm]
    have hsum : Summable fun n : ℕ ↦ ‖x n‖ ^ 2 / ((n : ℝ) + 1) := by
      have hxx : Summable fun n : ℕ ↦ ‖x n‖ ^ 2 := by
        simpa only [Complex.reCLM_apply, ← RCLike.re_to_complex, inner_self_eq_norm_sq] using
          Complex.reCLM.summable (lp.summable_inner (𝕜 := ℂ) x x)
      refine Summable.of_nonneg_of_le (fun n ↦ by positivity) (fun n ↦ ?_) hxx
      exact div_le_self (sq_nonneg _) (by linarith [Nat.cast_nonneg (α := ℝ) n])
    rw [Complex.ofReal_tsum, tsum_mul_left]
  set c : ℝ := ∑' n : ℕ, ‖x n‖ ^ 2 / ((n : ℝ) + 1)
  have hc : 0 ≤ c := tsum_nonneg fun n ↦ by positivity
  rw [hinner]
  rcases eq_or_lt_of_le hc with h0 | hpos
  · simp [← h0]
  · rw [Complex.mem_closedSector_iff]
    right
    rw [Complex.arg_mul_real hpos, arg_one_add_I, abs_of_pos (by positivity)]

/-- The diagonal witness operator `diagSectorialOp` has dense range in `ℓ²(ℕ, ℂ)`. -/
theorem denseRange_diagSectorialOp : DenseRange diagSectorialOp :=
  denseRange_of_injective_numericalRange_subset_closedSector diagSectorialOp
    injective_diagSectorialOp (by positivity) (by linarith [Real.pi_pos])
    numericalRange_diagSectorialOp_subset

/-- The unbounded inverse `LinearPMap.ofInjectiveCLM diagSectorialOp` has dense domain in
`ℓ²(ℕ, ℂ)`. -/
theorem dense_domain_ofInjectiveCLM_diagSectorialOp :
    Dense ((LinearPMap.ofInjectiveCLM diagSectorialOp injective_diagSectorialOp).domain :
      Set (lp (fun _ : ℕ ↦ ℂ) 2)) :=
  LinearPMap.dense_domain_ofInjectiveCLM_of_numericalRange diagSectorialOp
    injective_diagSectorialOp (by positivity) (by linarith [Real.pi_pos])
    numericalRange_diagSectorialOp_subset

/-- At `lam = Complex.I`, `1 - I • diagSectorialOp` is invertible in `B(ℓ²(ℕ, ℂ))`. -/
theorem isUnit_one_sub_I_smul_diagSectorialOp :
    IsUnit (1 - Complex.I • diagSectorialOp) :=
  isUnit_one_sub_smul_of_isCompactOperator_numericalRange_subset_closedSector
    isCompactOperator_diagSectorialOp (by positivity) numericalRange_diagSectorialOp_subset
    (by rw [Complex.arg_I, abs_of_pos (by positivity)]; linarith [Real.pi_pos])

/-- At `lam = Complex.I`, the inverse norm satisfies `‖(1 - I • diagSectorialOp)⁻¹‖ ≤ √2`. -/
theorem norm_ringInverse_one_sub_I_smul_diagSectorialOp_le :
    ‖Ring.inverse (1 - Complex.I • diagSectorialOp)‖ ≤ Real.sqrt 2 := by
  have hbound := norm_ringInverse_one_sub_smul_le_of_numericalRange (B := diagSectorialOp)
    (θ := Real.pi / 4) (by positivity) numericalRange_diagSectorialOp_subset
    (lam := Complex.I) (by rw [Complex.arg_I, abs_of_pos (by positivity)]; linarith [Real.pi_pos])
    (by rw [Complex.arg_I, abs_of_pos (by positivity)]; linarith [Real.pi_pos])
  have hsin_eq :
      (Real.sin (min |Complex.I.arg - Real.pi / 4| |Complex.I.arg + Real.pi / 4|))⁻¹ =
        Real.sqrt 2 := by
    rw [Complex.arg_I, min_abs_sub_add_eq (by positivity)
      (by rw [abs_of_pos (by positivity)]; linarith [Real.pi_pos]),
      abs_of_pos (by positivity), show Real.pi / 2 - Real.pi / 4 = Real.pi / 4 by ring,
      Real.sin_pi_div_four]
    have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    field_simp
    linarith
  exact hbound.trans_eq hsin_eq

/-- Sharpness witness (sector membership): `(1 + Complex.I)⁻¹` lies on the boundary of
`Complex.closedSector (Real.pi / 4)`. -/
theorem inv_one_add_I_mem_closedSector :
    (1 + Complex.I)⁻¹ ∈ Complex.closedSector (Real.pi / 4) := by
  rw [Complex.mem_closedSector_iff]
  right
  rw [Complex.abs_arg_inv, arg_one_add_I, abs_of_pos (by positivity)]

/-- Sharpness witness (pole failure): for `lam = (1 + Complex.I)⁻¹ ∈ closedSector (π / 4)`,
`1 - lam • diagSectorialOp` fails to be invertible. -/
theorem not_isUnit_one_sub_inv_one_add_I_smul_diagSectorialOp :
    ¬ IsUnit (1 - (1 + Complex.I)⁻¹ • diagSectorialOp) := by
  intro hu
  set e0 : lp (fun _ : ℕ ↦ ℂ) 2 := lp.single 2 0 (1 : ℂ)
  have he0_ne : e0 ≠ 0 := by
    intro h0
    have hnorm : ‖e0‖ = 1 := by
      simp [e0, lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 2)]
    rw [h0, norm_zero] at hnorm
    exact zero_ne_one hnorm
  have hkill : (1 - (1 + Complex.I)⁻¹ • diagSectorialOp) e0 = 0 := by
    ext n
    rw [sub_apply, one_apply_eq_self, smul_apply, lp.coeFn_sub, Pi.sub_apply, lp.coeFn_smul,
      Pi.smul_apply, smul_eq_mul, diagSectorialOp_apply, lp.coeFn_zero, Pi.zero_apply]
    rcases eq_or_ne n 0 with rfl | hn
    · simp only [e0, lp.coeFn_single, Pi.single_eq_same, Nat.cast_zero, zero_add, div_one,
        mul_one]
      rw [inv_mul_cancel₀ one_add_I_ne_zero, sub_self]
    · simp [e0, Pi.single_eq_of_ne hn]
  have hzero := (isUnit_iff_bijective.mp hu).injective (hkill.trans (map_zero _).symm)
  exact he0_ne hzero

/-- The unbounded inverse `LinearPMap.ofInjectiveCLM diagSectorialOp` is closed on `ℓ²(ℕ, ℂ)`. -/
theorem isClosed_ofInjectiveCLM_diagSectorialOp :
    (LinearPMap.ofInjectiveCLM diagSectorialOp injective_diagSectorialOp).IsClosed :=
  LinearPMap.isClosed_ofInjectiveCLM diagSectorialOp injective_diagSectorialOp

/-- `Complex.I` lies in the unbounded resolvent set of
`LinearPMap.ofInjectiveCLM diagSectorialOp`. -/
theorem I_mem_resolventSet_ofInjectiveCLM_diagSectorialOp :
    Complex.I ∈
      (LinearPMap.ofInjectiveCLM diagSectorialOp injective_diagSectorialOp).resolventSet :=
  (LinearPMap.mem_resolventSet_ofInjectiveCLM_iff diagSectorialOp
    injective_diagSectorialOp Complex.I).mpr isUnit_one_sub_I_smul_diagSectorialOp

/-- `(1 + Complex.I)⁻¹` fails to lie in the unbounded resolvent set of
`LinearPMap.ofInjectiveCLM diagSectorialOp`. -/
theorem inv_one_add_I_notMem_resolventSet_ofInjectiveCLM_diagSectorialOp :
    (1 + Complex.I)⁻¹ ∉
      (LinearPMap.ofInjectiveCLM diagSectorialOp injective_diagSectorialOp).resolventSet := by
  rw [LinearPMap.mem_resolventSet_ofInjectiveCLM_iff]
  exact not_isUnit_one_sub_inv_one_add_I_smul_diagSectorialOp

end L2Witness

end ContinuousLinearMap
