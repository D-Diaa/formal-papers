module

public import PaperLib.Analysis.CoronaCauchyBeltrami.BeltramiPullback.Quasiconformal
public import PaperLib.Analysis.CoronaCauchyBeltrami.MeasurableRiemann.Basic
public import PaperLib.Analysis.Quasiconformal.DiskSchwarzPick.LandenAGM
public import PaperLib.Analysis.Quasiconformal.DiskSchwarzPick.SymmetricBeltrami
public import TauCeti.Analysis.Complex.Conformal.Hyperbolic.ClosedForm
public import Mathlib.Topology.Compactification.OnePoint.Basic

import PaperLib.Analysis.Quasiconformal.DiskSchwarzPick.LandenDoubling
import PaperLib.Analysis.CoronaCauchyBeltrami.AhlforsBersBeurling
import PaperLib.Analysis.CoronaCauchyBeltrami.AhlforsBersCont
import PaperLib.Analysis.CoronaCauchyBeltrami.AhlforsBersFactor
import PaperLib.Analysis.CoronaCauchyBeltrami.AhlforsBersHomeo
import PaperLib.Analysis.CoronaCauchyBeltrami.AhlforsBersStoilow
import PaperLib.Analysis.CoronaCauchyBeltrami.BeltramiExists
import TauCeti.Analysis.Complex.Conformal.Hyperbolic.Distance
import TauCeti.Analysis.Complex.Conformal.LocalDegree
import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft
import Mathlib.MeasureTheory.Measure.Haar.OfBasis

/-!
# Hersch–Pfluger–Vuorinen Quasiregular Hyperbolic Schwarz–Pick Theorem

This module completes the direct proof under standard Lean axioms of the sharp
**Hersch–Pfluger–Vuorinen hyperbolic Schwarz–Pick distortion theorem** on the open unit disk
$B(0, 1) \subseteq \mathbb{C}$:
\[
  \tanh\!\left(\frac{\rho_{\mathrm{hyp}}(f(a), f(b))}{2}\right)
  \le 2^{1 - 1 / K} \tanh\!\left(\frac{\rho_{\mathrm{hyp}}(a, b)}{2}\right)^{1 / K}
\]
for every analytic $K$-quasiregular self-mapping $f : B(0, 1) \to B(0, 1)$.

## Main results

- `PaperLib.Complex.grotzschMod_compl_le_of_isSymmetricBeltrami`:
  complementary Grötzsch modulus inequality $\mu(\sqrt{1 - r^2}) \le K\,\mu(\sqrt{1 - |w(r)|^2})$
  by iterating Landen doubling (`exists_symmetric_beltrami_landenUp`) into the annular bound
  (`log_div_one_sub_sq_le_of_symmetric_beltrami`).
- `PaperLib.Complex.tanh_half_artanh_norm_le_of_isSymmetricBeltrami`:
  sharp radial Hersch–Pfluger bound for normalized Schwarz-symmetric $k$-Beltrami solutions.
- `PaperLib.Complex.tanh_half_hyperbolicDist_apply_le_of_isSymmetricBeltrami`:
  two-point hyperbolic Schwarz–Pick distortion for Schwarz-symmetric $k$-Beltrami solutions.
- `PaperLib.Complex.tanh_half_hyperbolicDist_apply_le_of_isKQuasiregularOn_proof`:
  full Hersch–Pfluger–Vuorinen theorem for arbitrary $K$-quasiregular self-mappings of $B(0, 1)$
  via Schwarz reflection of the Beltrami coefficient and local Stoïlow factorization.

## References

- J. Hersch and A. Pfluger, *C. R. Acad. Sci. Paris* **234** (1952), 43–45.
- O. Lehto and K. I. Virtanen, *Quasiconformal Mappings in the Plane*, 2nd ed., Springer, 1973,
  Ch. II §6 & Ch. VI, `doi:10.1007/978-3-642-65513-5`.
- M. Vuorinen, *Conformal Geometry and Quasiregular Mappings*, LNM **1319**, Springer, 1988,
  Ch. III, `doi:10.1007/bfb0077904`.
- K. Astala, T. Iwaniec, and G. Martin, *Elliptic Partial Differential Equations and Quasiconformal
  Mappings in the Plane*, Princeton Univ. Press, 2009, Ch. 5, `ISBN 978-0-691-13777-3`.
- R. Klén, H. Lindén, M. Vuorinen, and G. Wang, *J. Math. Anal. Appl.* **413** (2014), 248–260,
  Thm. 1.1.
- P. Hariri, R. Klén, and M. Vuorinen, *Conformally Invariant Metrics and Quasiconformal
  Mappings*, Springer, 2020, Ch. 16, Thm. 16.2, `doi:10.1007/978-3-030-32068-3`.

## Tags

quasiconformal, quasiregular, schwarz-pick, hersch-pfluger, hyperbolic metric, grotzsch
-/

public section

namespace PaperLib.Complex

open Filter Function MeasureTheory Metric Set Topology
open _root_.Complex _root_.Complex.AhlforsBers
open PaperLib.Complex.DiskSchwarzPick
open scoped ContDiff ENNReal NNReal

local notation "conj" => starRingEnd ℂ

/-! ### 1. Inverse Beltrami symmetry for `C¹` Schwarz-symmetric diffeomorphisms -/

/-- A `C¹` global Schwarz-symmetric `k`-Beltrami diffeomorphism `w` sending `r ∈ (0, 1)` to
`w r` (with `r' := ‖w r‖ ∈ (0, 1)`) admits an inverted normalized Schwarz-symmetric `k`-Beltrami
solution `(μ_inv, Φ_inv)` with `‖planarRestriction Φ_inv r'‖ = r`. -/
private theorem c1_beltrami_symm_normalized {K r : ℝ} (hK : 1 ≤ K) (hr : r ∈ Ioo (0 : ℝ) 1)
    {μ a : ℂ → ℂ} {w : ℂ ≃ₜ ℂ}
    (ha_cont : Continuous a) (ha_ne : ∀ z, a z ≠ 0)
    (hμ_cont : Continuous μ) (hμ_le : ∀ z, ‖μ z‖ ≤ (K - 1) / (K + 1))
    (hw_cd : ContDiff ℝ 1 w)
    (hw_deriv : ∀ z, HasFDerivAt w (wirtingerCLM (a z) (μ z * a z)) z)
    (hw0 : w 0 = 0)
    (hw_inv : ∀ z : ℂ, z ≠ 0 → w (1 / conj z) = 1 / conj (w z))
    (hw_ball : w '' ball (0 : ℂ) 1 = ball (0 : ℂ) 1) :
    ‖w (r : ℂ)‖ ∈ Ioo (0 : ℝ) 1 ∧
      ∃ (μ_inv : ℂ → ℂ) (Φ_inv : OnePoint ℂ ≃ₜ OnePoint ℂ),
        IsSymmetricBeltrami ((K - 1) / (K + 1)) μ_inv ∧
        IsNormalizedSphericalBeltramiSolution ((K - 1) / (K + 1)) μ_inv Φ_inv ∧
        ‖planarRestriction Φ_inv (‖w (r : ℂ)‖ : ℂ)‖ = r := by
  set k : ℝ := (K - 1) / (K + 1)
  have hk : IsBeltramiCoeff k := ⟨by positivity, by
    rw [div_lt_one (by linarith)]; linarith⟩
  have hμ_lt1 : ∀ z, ‖μ z‖ < 1 := fun z ↦ (hμ_le z).trans_lt hk.lt_one
  set r' : ℝ := ‖w (r : ℂ)‖
  have hr_ball : (r : ℂ) ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg hr.1.le]; exact hr.2
  have hr'_lt : r' < 1 := by
    have hmem : w (r : ℂ) ∈ ball (0 : ℂ) 1 := hw_ball ▸ mem_image_of_mem w hr_ball
    exact mem_ball_zero_iff.1 hmem
  have hr'_pos : 0 < r' := by
    refine norm_pos_iff.2 fun h0 ↦ ?_
    have := w.injective (h0.trans hw0.symm)
    exact hr.1.ne' (Complex.ofReal_eq_zero.1 this)
  refine ⟨⟨hr'_pos, hr'_lt⟩, ?_⟩
  -- Rotate codomain so `r ↦ r'`, preserving symmetry and Beltrami coefficient.
  set u : ℂ := w (r : ℂ) / (r' : ℂ)
  have hu_norm : ‖u‖ = 1 := by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hr'_pos.le, div_self hr'_pos.ne']
  have hu_ne : u ≠ 0 := norm_ne_zero_iff.1 (by linarith)
  have hinv_u_conj : (1 : ℂ) / conj u⁻¹ = u⁻¹ := by
    have hmul : u * conj u = 1 := by
      rw [Complex.mul_conj]
      exact_mod_cast (by rw [Complex.normSq_eq_norm_sq, hu_norm]; norm_num)
    rw [map_inv₀, one_div, inv_inv]
    exact eq_inv_of_mul_eq_one_right hmul
  let wRot : ℂ ≃ₜ ℂ := w.trans (Homeomorph.mulLeft₀ u⁻¹ (inv_ne_zero hu_ne))
  have hwRot_apply : ∀ z, wRot z = u⁻¹ * w z := fun _ ↦ rfl
  have hwRot_0 : wRot 0 = 0 := by simp [hwRot_apply, hw0]
  have hwRot_r : wRot (r : ℂ) = (r' : ℂ) := by
    simp only [hwRot_apply, u]
    have hwr_ne : w (r : ℂ) ≠ 0 := norm_ne_zero_iff.1 hr'_pos.ne'
    have hr'_ne : (r' : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr'_pos.ne'
    field_simp [hwr_ne, hr'_ne]
  have hwRot_inv : ∀ z : ℂ, z ≠ 0 → wRot (1 / conj z) = 1 / conj (wRot z) := by
    intro z hz
    simp only [hwRot_apply, hw_inv z hz]
    calc u⁻¹ * (1 / conj (w z))
        = (1 / conj u⁻¹) * (1 / conj (w z)) := by rw [hinv_u_conj]
      _ = 1 / conj (u⁻¹ * w z) := by rw [map_mul]; ring
  have hwRot_cd : ContDiff ℝ 1 wRot := (contDiff_const.mul hw_cd)
  let aRot : ℂ → ℂ := fun z ↦ u⁻¹ * a z
  have haRot_cont : Continuous aRot := continuous_const.mul ha_cont
  have haRot_ne : ∀ z, aRot z ≠ 0 := fun z ↦ mul_ne_zero (inv_ne_zero hu_ne) (ha_ne z)
  have hwRot_deriv : ∀ z, HasFDerivAt wRot (wirtingerCLM (aRot z) (μ z * aRot z)) z := by
    intro z
    have h2 : HasFDerivAt (fun x : ℂ ↦ u⁻¹ * x) (wirtingerCLM u⁻¹ 0) (w z) := by
      simpa using hasFDerivAt_wirtingerCLM_zero_of_hasDerivAt
        ((hasDerivAt_id (w z)).const_mul u⁻¹)
    have hcomp := h2.comp z (hw_deriv z)
    rw [wirtingerCLM_comp] at hcomp
    have hclm : wirtingerCLM (u⁻¹ * a z + 0 * conj (μ z * a z))
        (u⁻¹ * (μ z * a z) + 0 * conj (a z)) = wirtingerCLM (aRot z) (μ z * aRot z) := by
      congr 1
      · simp [aRot]
      · simp [aRot]; ring
    rwa [hclm] at hcomp
  -- Invert `wRot` to `g := wRot.symm`, a global `C¹` symmetric diffeomorphism sending `r' ↦ r`.
  let g : ℂ ≃ₜ ℂ := wRot.symm
  have hg_cd := (c1_homeomorph_symm_of_wirtingerCLM hwRot_cd haRot_ne hμ_lt1 hwRot_deriv).1
  have hg_deriv_raw := (c1_homeomorph_symm_of_wirtingerCLM hwRot_cd haRot_ne hμ_lt1 hwRot_deriv).2
  have hJ_pos : ∀ z : ℂ, 0 < (1 - ‖μ z‖ ^ 2) * ‖aRot z‖ ^ 2 := fun z ↦
    mul_pos (by nlinarith [hμ_lt1 z, norm_nonneg (μ z)])
      (sq_pos_of_pos (norm_pos_iff.2 (haRot_ne z)))
  let aG : ℂ → ℂ := fun ζ ↦
    conj (aRot (g ζ)) / (((1 - ‖μ (g ζ)‖ ^ 2) * ‖aRot (g ζ)‖ ^ 2 : ℝ) : ℂ)
  let μG : ℂ → ℂ := fun ζ ↦ -(μ (g ζ) * aRot (g ζ)) / conj (aRot (g ζ))
  have haG_ne : ∀ ζ, aG ζ ≠ 0 := fun ζ ↦
    div_ne_zero (by simpa using haRot_ne (g ζ))
      (Complex.ofReal_ne_zero.2 (hJ_pos (g ζ)).ne')
  have haG_cont : Continuous aG :=
    (Complex.continuous_conj.comp (haRot_cont.comp g.continuous)).div
      (Complex.continuous_ofReal.comp
        ((continuous_const.sub ((hμ_cont.comp g.continuous).norm.pow 2)).mul
          ((haRot_cont.comp g.continuous).norm.pow 2)))
      (fun ζ ↦ Complex.ofReal_ne_zero.2 (hJ_pos (g ζ)).ne')
  have hμG_cont : Continuous μG :=
    (((hμ_cont.comp g.continuous).mul (haRot_cont.comp g.continuous)).neg).div
      (Complex.continuous_conj.comp (haRot_cont.comp g.continuous))
      (fun ζ ↦ by simpa using haRot_ne (g ζ))
  have hμG_le : ∀ ζ, ‖μG ζ‖ ≤ k := fun ζ ↦ by
    simp only [μG, norm_div, norm_neg, norm_mul, Complex.norm_conj]
    rw [mul_div_cancel_right₀ _ (norm_ne_zero_iff.2 (haRot_ne (g ζ)))]
    exact hμ_le (g ζ)
  have hg_deriv : ∀ ζ, HasFDerivAt g (wirtingerCLM (aG ζ) (μG ζ * aG ζ)) ζ := fun ζ ↦ by
    have h0 := hg_deriv_raw ζ
    rw [wirtingerCLE_symm_toContinuousLinearMap] at h0
    have hmul : μG ζ * aG ζ =
        -(μ (g ζ) * aRot (g ζ)) / (((1 - ‖μ (g ζ)‖ ^ 2) * ‖aRot (g ζ)‖ ^ 2 : ℝ) : ℂ) := by
      dsimp only [μG, aG]
      have hca : conj (aRot (g ζ)) ≠ 0 := by simpa using haRot_ne (g ζ)
      have hJne : (((1 - ‖μ (g ζ)‖ ^ 2) * ‖aRot (g ζ)‖ ^ 2 : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.2 (hJ_pos (g ζ)).ne'
      field_simp [hca, hJne]
    rwa [← hmul] at h0
  have hg0 : g 0 = 0 := wRot.injective (by rw [wRot.apply_symm_apply, hwRot_0])
  have hg_r' : g (r' : ℂ) = (r : ℂ) := wRot.injective (by rw [wRot.apply_symm_apply, hwRot_r])
  have hg_inv : ∀ ζ : ℂ, ζ ≠ 0 → g (1 / conj ζ) = 1 / conj (g ζ) := fun ζ hζ ↦ by
    have hgz_ne : g ζ ≠ 0 := fun h ↦ hζ (by
      have := congrArg wRot h; rw [wRot.apply_symm_apply, hwRot_0] at this; exact this)
    have h1 := hwRot_inv (g ζ) hgz_ne
    rw [wRot.apply_symm_apply] at h1
    have h2 := congrArg g h1
    rw [wRot.symm_apply_apply] at h2
    exact h2.symm
  -- Differentiate `g (1 / conj ζ) = 1 / conj (g ζ)` to prove `μG` is Schwarz-symmetric.
  have hμG_sym : ∀ ζ : ℂ, ζ ≠ 0 → μG ζ = conj (μG (1 / conj ζ)) * (ζ ^ 2 / conj ζ ^ 2) := by
    intro ζ hζ
    have hcζ : conj ζ ≠ 0 := by simpa using hζ
    have hgz_ne : g ζ ≠ 0 := fun h ↦ hζ (by
      have := congrArg wRot h; rw [wRot.apply_symm_apply, hwRot_0] at this; exact this)
    have hcgz : conj (g ζ) ≠ 0 := by simpa using hgz_ne
    have hinv_conj_deriv : ∀ w : ℂ, w ≠ 0 →
        HasFDerivAt (fun x : ℂ ↦ (1 : ℂ) / conj x) (wirtingerCLM 0 (-(conj w ^ 2)⁻¹)) w := by
      intro w hw
      have hcw : conj w ≠ 0 := by simpa using hw
      have h1 : HasFDerivAt (fun x : ℂ ↦ (1 : ℂ) / x) (wirtingerCLM (-(conj w ^ 2)⁻¹) 0)
          (conj w) := by
        have hd : HasDerivAt (fun x : ℂ ↦ (1 : ℂ) / x) (-((conj w) ^ 2)⁻¹) (conj w) := by
          simpa [one_div] using hasDerivAt_inv hcw
        exact hasFDerivAt_wirtingerCLM_zero_of_hasDerivAt hd
      have hconj : HasFDerivAt (fun x : ℂ ↦ conj x) (wirtingerCLM 0 1) w := by
        have heq : (Complex.conjCLE : ℂ →L[ℝ] ℂ) = wirtingerCLM 0 1 := by
          ext v; simp [wirtingerCLM_apply]
        exact heq ▸ Complex.conjCLE.hasFDerivAt (x := w)
      have hcomp := h1.comp w hconj
      rw [wirtingerCLM_comp] at hcomp
      have hclm : wirtingerCLM (-(conj w ^ 2)⁻¹ * 0 + 0 * conj 1)
          (-(conj w ^ 2)⁻¹ * 1 + 0 * conj 0) = wirtingerCLM 0 (-(conj w ^ 2)⁻¹) := by
        congr 1 <;> simp
      rwa [hclm] at hcomp
    have hLHS := (hg_deriv (1 / conj ζ)).comp ζ (hinv_conj_deriv ζ hζ)
    rw [wirtingerCLM_comp] at hLHS
    have hRHS := (hinv_conj_deriv (g ζ) hgz_ne).comp ζ (hg_deriv ζ)
    rw [wirtingerCLM_comp] at hRHS
    have hev : (fun x : ℂ ↦ g (1 / conj x)) =ᶠ[𝓝 ζ] (fun x : ℂ ↦ 1 / conj (g x)) := by
      filter_upwards [isOpen_ne.mem_nhds hζ] with x hx
      exact hg_inv x hx
    have hRHS' : HasFDerivAt (fun x : ℂ ↦ g (1 / conj x)) _ ζ := hRHS.congr_of_eventuallyEq hev
    have hL_eq := hLHS.unique hRHS'
    -- Extract the `∂` and `∂̄` coefficients from `hL_eq`.
    have h1eq : (wirtingerCLM (aG (1 / conj ζ) * 0 + μG (1 / conj ζ) * aG (1 / conj ζ) *
          conj (-(conj ζ ^ 2)⁻¹))
        (aG (1 / conj ζ) * -(conj ζ ^ 2)⁻¹ + μG (1 / conj ζ) * aG (1 / conj ζ) * conj 0)) 1 =
      (wirtingerCLM (0 * aG ζ + -(conj (g ζ) ^ 2)⁻¹ * conj (μG ζ * aG ζ))
        (0 * (μG ζ * aG ζ) + -(conj (g ζ) ^ 2)⁻¹ * conj (aG ζ))) 1 :=
      congrArg (fun L : ℂ →L[ℝ] ℂ ↦ L 1) hL_eq
    have hIeq : (wirtingerCLM (aG (1 / conj ζ) * 0 + μG (1 / conj ζ) * aG (1 / conj ζ) *
          conj (-(conj ζ ^ 2)⁻¹))
        (aG (1 / conj ζ) * -(conj ζ ^ 2)⁻¹ + μG (1 / conj ζ) * aG (1 / conj ζ) * conj 0)) I =
      (wirtingerCLM (0 * aG ζ + -(conj (g ζ) ^ 2)⁻¹ * conj (μG ζ * aG ζ))
        (0 * (μG ζ * aG ζ) + -(conj (g ζ) ^ 2)⁻¹ * conj (aG ζ))) I :=
      congrArg (fun L : ℂ →L[ℝ] ℂ ↦ L I) hL_eq
    simp only [wirtingerCLM_apply, mul_zero, zero_add, map_zero, zero_mul, map_neg, map_inv₀,
      map_pow, Complex.conj_conj, map_one, mul_one, Complex.conj_I, mul_neg] at h1eq hIeq
    have hIeq' :
        μG (1 / conj ζ) * aG (1 / conj ζ) * -(ζ ^ 2)⁻¹ - aG (1 / conj ζ) * -(conj ζ ^ 2)⁻¹ =
        -(conj (g ζ) ^ 2)⁻¹ * conj (μG ζ * aG ζ) - -(conj (g ζ) ^ 2)⁻¹ * conj (aG ζ) := by
      have hmul := congrArg (fun x : ℂ ↦ -I * x) hIeq
      simp only [mul_add, mul_neg, neg_mul] at hmul
      linear_combination hmul + (μG (1 / conj ζ) * aG (1 / conj ζ) * -(ζ ^ 2)⁻¹ -
        aG (1 / conj ζ) * -(conj ζ ^ 2)⁻¹ - (-(conj (g ζ) ^ 2)⁻¹ * conj (μG ζ * aG ζ) -
        -(conj (g ζ) ^ 2)⁻¹ * conj (aG ζ))) * Complex.I_sq
    have hdz : μG (1 / conj ζ) * aG (1 / conj ζ) * -(ζ ^ 2)⁻¹ =
        -(conj (g ζ) ^ 2)⁻¹ * conj (μG ζ * aG ζ) := by
      linear_combination (1 / 2 : ℂ) * h1eq + (1 / 2 : ℂ) * hIeq'
    have hdzb : aG (1 / conj ζ) * -(conj ζ ^ 2)⁻¹ =
        -(conj (g ζ) ^ 2)⁻¹ * conj (aG ζ) := by
      linear_combination (1 / 2 : ℂ) * h1eq - (1 / 2 : ℂ) * hIeq'
    -- Substitute `hdzb` into `hdz` and cancel `aG (1 / conj ζ) ≠ 0`.
    rw [map_mul] at hdz
    have hsub_eq : μG (1 / conj ζ) * aG (1 / conj ζ) * -(ζ ^ 2)⁻¹ =
        (aG (1 / conj ζ) * -(conj ζ ^ 2)⁻¹) * conj (μG ζ) := by
      rw [hdzb]; linear_combination hdz
    have ha_inv_ne : aG (1 / conj ζ) ≠ 0 := haG_ne (1 / conj ζ)
    have hstep : μG (1 / conj ζ) * (ζ ^ 2)⁻¹ = (conj ζ ^ 2)⁻¹ * conj (μG ζ) := by
      apply mul_left_cancel₀ ha_inv_ne
      linear_combination -hsub_eq
    have hconj_step := congrArg conj hstep
    simp only [map_mul, map_inv₀, map_pow, Complex.conj_conj] at hconj_step
    have hz2 : ζ ^ 2 ≠ 0 := pow_ne_zero 2 hζ
    have hcz2 : conj ζ ^ 2 ≠ 0 := pow_ne_zero 2 hcζ
    calc μG ζ = ζ ^ 2 * ((ζ ^ 2)⁻¹ * μG ζ) := by
            rw [← mul_assoc, mul_inv_cancel₀ hz2, one_mul]
      _ = ζ ^ 2 * (conj (μG (1 / conj ζ)) * (conj ζ ^ 2)⁻¹) := by rw [← hconj_step]
      _ = conj (μG (1 / conj ζ)) * (ζ ^ 2 / conj ζ ^ 2) := by rw [div_eq_mul_inv]; ring
  -- Normalize `g` at `1` by unimodular scalar `(g 1)⁻¹`.
  have hg1_norm : ‖g 1‖ = 1 := by
    have h1 := hg_inv 1 one_ne_zero
    simp only [map_one, div_one] at h1
    have hg1_ne : g 1 ≠ 0 := fun h ↦ one_ne_zero (g.injective (h.trans hg0.symm))
    have hmul : g 1 * conj (g 1) = 1 := by
      calc g 1 * conj (g 1) = (1 / conj (g 1)) * conj (g 1) := by rw [← h1]
        _ = 1 := one_div_mul_cancel (by simpa using hg1_ne)
    have hsq : ‖g 1‖ ^ 2 = 1 := by
      have hre := congrArg Complex.re hmul
      rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq, Complex.one_re] at hre
      exact hre
    nlinarith [norm_nonneg (g 1)]
  have hg1_ne : g 1 ≠ 0 := norm_ne_zero_iff.1 (by linarith)
  let gNorm : ℂ ≃ₜ ℂ := g.trans (Homeomorph.mulLeft₀ (g 1)⁻¹ (inv_ne_zero hg1_ne))
  have hgNorm_apply : ∀ ζ, gNorm ζ = (g 1)⁻¹ * g ζ := fun _ ↦ rfl
  have hgNorm_0 : gNorm 0 = 0 := by simp [hgNorm_apply, hg0]
  have hgNorm_1 : gNorm 1 = 1 := by simp [hgNorm_apply, inv_mul_cancel₀ hg1_ne]
  have hgNorm_cd : ContDiff ℝ 1 gNorm := contDiff_const.mul hg_cd
  have hgNorm_deriv : ∀ ζ,
      HasFDerivAt gNorm (wirtingerCLM ((g 1)⁻¹ * aG ζ) (μG ζ * ((g 1)⁻¹ * aG ζ))) ζ := by
    intro ζ
    have h2 : HasFDerivAt (fun x : ℂ ↦ (g 1)⁻¹ * x) (wirtingerCLM (g 1)⁻¹ 0) (g ζ) := by
      simpa using hasFDerivAt_wirtingerCLM_zero_of_hasDerivAt
        ((hasDerivAt_id (g ζ)).const_mul (g 1)⁻¹)
    have hcomp := h2.comp ζ (hg_deriv ζ)
    rw [wirtingerCLM_comp] at hcomp
    have hclm : wirtingerCLM ((g 1)⁻¹ * aG ζ + 0 * conj (μG ζ * aG ζ))
        ((g 1)⁻¹ * (μG ζ * aG ζ) + 0 * conj (aG ζ)) =
        wirtingerCLM ((g 1)⁻¹ * aG ζ) (μG ζ * ((g 1)⁻¹ * aG ζ)) := by
      congr 1
      · simp
      · simp; ring
    rwa [hclm] at hcomp
  have hμG_bel : IsGlobalBeltramiCoeff k μG :=
    ⟨hk, hμG_cont.aestronglyMeasurable, Eventually.of_forall hμG_le⟩
  have hμG_isSym : IsSymmetricBeltrami k μG :=
    isSymmetricBeltrami_iff.2 ⟨hμG_bel, Eventually.of_forall hμG_sym⟩
  have hΦ_inv : IsNormalizedSphericalBeltramiSolution k μG (onePointHomeomorph gNorm) :=
    isNormalizedSphericalBeltramiSolution_of_c1 hk hgNorm_cd
      (fun ζ ↦ mul_ne_zero (inv_ne_zero hg1_ne) (haG_ne ζ))
      hgNorm_deriv (Eventually.of_forall hμG_le) hgNorm_0 hgNorm_1
  refine ⟨μG, onePointHomeomorph gNorm, hμG_isSym, hΦ_inv, ?_⟩
  rw [planarRestriction_onePointHomeomorph, hgNorm_apply, hg_r', norm_mul, norm_inv, hg1_norm,
    inv_one, one_mul, Complex.norm_real, Real.norm_of_nonneg hr.1.le]

/-! ### 2. Complementary Grötzsch modulus inequality via Landen iteration -/

/-- **Complementary Grötzsch modulus distortion for Schwarz-symmetric Beltrami solutions**:
for `1 ≤ K`, `k = (K - 1) / (K + 1)`, a Schwarz-symmetric `k`-Beltrami solution `(μ, Φ)`, and
`r ∈ (0, 1)`, writing `r' := ‖planarRestriction Φ r‖`, we have `r' ∈ (0, 1)` and
`grotzschMod √(1 - r²) ≤ K * grotzschMod √(1 - r'²)`. -/
theorem grotzschMod_compl_le_of_isSymmetricBeltrami {K r : ℝ} (hK : 1 ≤ K)
    (hr : r ∈ Ioo (0 : ℝ) 1) {μ : ℂ → ℂ} {Φ : OnePoint ℂ ≃ₜ OnePoint ℂ}
    (hμ : IsSymmetricBeltrami ((K - 1) / (K + 1)) μ)
    (hΦ : IsNormalizedSphericalBeltramiSolution ((K - 1) / (K + 1)) μ Φ) :
    ‖planarRestriction Φ (r : ℂ)‖ ∈ Ioo (0 : ℝ) 1 ∧
      grotzschMod (Real.sqrt (1 - r ^ 2)) ≤
        K * grotzschMod (Real.sqrt (1 - ‖planarRestriction Φ (r : ℂ)‖ ^ 2)) := by
  set k : ℝ := (K - 1) / (K + 1)
  have hk : k ∈ Ico (0 : ℝ) 1 :=
    ⟨by positivity, (div_lt_one (by linarith)).2 (by linarith)⟩
  set r' : ℝ := ‖planarRestriction Φ (r : ℂ)‖
  let fe := planarHomeomorphOfFixInfty Φ hΦ.map_infty
  have hball : planarRestriction Φ '' ball (0 : ℂ) 1 = ball (0 : ℂ) 1 :=
    planarRestriction_image_ball_of_isSymmetricBeltrami hμ hΦ
  have hr_mem : (r : ℂ) ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg hr.1.le]; exact hr.2
  have hr'_pos : 0 < r' := by
    refine norm_pos_iff.2 fun h0 ↦ hr.1.ne' ?_
    have hfe0 : fe (r : ℂ) = fe 0 := h0.trans hΦ.planarRestriction_zero.symm
    exact Complex.ofReal_eq_zero.1 (fe.injective hfe0)
  have hr'_lt : r' < 1 := by
    have hmem : planarRestriction Φ (r : ℂ) ∈ ball (0 : ℂ) 1 :=
      hball ▸ mem_image_of_mem _ hr_mem
    exact mem_ball_zero_iff.1 hmem
  have hr' : r' ∈ Ioo (0 : ℝ) 1 := ⟨hr'_pos, hr'_lt⟩
  refine ⟨hr', ?_⟩
  -- Iterate `exists_symmetric_beltrami_landenUp` `n` times.
  have hiter : ∀ n : ℕ, ∃ (μn : ℂ → ℂ) (Φn : OnePoint ℂ ≃ₜ OnePoint ℂ),
      IsSymmetricBeltrami k μn ∧
      IsNormalizedSphericalBeltramiSolution k μn Φn ∧
      ‖planarRestriction Φn (landenUp^[n] r : ℂ)‖ = landenUp^[n] r' := by
    intro n
    induction n with
    | zero => exact ⟨μ, Φ, hμ, hΦ, rfl⟩
    | succ n ih =>
      obtain ⟨μn, Φn, hμn, hΦn, hval⟩ := ih
      obtain ⟨μ₁, Φ₁, hμ₁, hΦ₁, hstep⟩ :=
        exists_symmetric_beltrami_landenUp hk hμn hΦn (landenUp_iter_mem_Ioo hr n)
      refine ⟨μ₁, Φ₁, hμ₁, hΦ₁, ?_⟩
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', hstep, hval]
  -- Apply `log_div_one_sub_sq_le_of_symmetric_beltrami` for all sufficiently large `n`.
  have hhalf_lt : 1 / Real.sqrt 2 < 1 := by
    rw [div_lt_one (Real.sqrt_pos.2 two_pos)]
    exact (Real.lt_sqrt zero_le_one).2 (by norm_num)
  have hev_r : ∀ᶠ n : ℕ in atTop, 1 / Real.sqrt 2 < landenUp^[n] r :=
    (tendsto_landenUp_iter_one hr).eventually (Ioi_mem_nhds hhalf_lt)
  have hev_r' : ∀ᶠ n : ℕ in atTop, 1 / Real.sqrt 2 < landenUp^[n] r' :=
    (tendsto_landenUp_iter_one hr').eventually (Ioi_mem_nhds hhalf_lt)
  set t := Real.sqrt (1 - r ^ 2)
  set t' := Real.sqrt (1 - r' ^ 2)
  have ht : t ∈ Ioo (0 : ℝ) 1 := sqrt_one_sub_sq_mem_Ioo hr
  have ht' : t' ∈ Ioo (0 : ℝ) 1 := sqrt_one_sub_sq_mem_Ioo hr'
  have hev_ineq : ∀ᶠ n : ℕ in atTop,
      (1 / K) * (Real.log (landenUp^[n] r) / (2 : ℝ) ^ n +
        Real.log (1 / landenDown^[n] t) / (2 : ℝ) ^ n) ≤
      (Real.log 2 + 2 * Real.log (landenUp^[n] r') + 4 * Real.pi ^ 2) / (2 : ℝ) ^ (n + 1) +
        Real.log (1 / landenDown^[n] t') / (2 : ℝ) ^ n := by
    filter_upwards [hev_r, hev_r'] with n hRn_lo hR'n_lo
    obtain ⟨μn, Φn, hμn, hΦn, hval⟩ := hiter n
    set Rn := landenUp^[n] r
    set R'n := landenUp^[n] r'
    have hRn : Rn ∈ Ioo (0 : ℝ) 1 := landenUp_iter_mem_Ioo hr n
    have hR'n : R'n ∈ Ioo (0 : ℝ) 1 := landenUp_iter_mem_Ioo hr' n
    have hbound := log_div_one_sub_sq_le_of_symmetric_beltrami hK hμn hΦn hRn_lo hRn.2
      (by rwa [hval])
    rw [hval] at hbound
    have htn_eq : 1 - Rn ^ 2 = (landenDown^[n] t) ^ 2 := by
      rw [← sqrt_one_sub_sq_landenUp_iter hr n, Real.sq_sqrt (by nlinarith [hRn.1, hRn.2])]
    have ht'n_eq : 1 - R'n ^ 2 = (landenDown^[n] t') ^ 2 := by
      rw [← sqrt_one_sub_sq_landenUp_iter hr' n, Real.sq_sqrt (by nlinarith [hR'n.1, hR'n.2])]
    have htn_pos : 0 < landenDown^[n] t := (landenDown_iter_mem_Ioo ht n).1
    have ht'n_pos : 0 < landenDown^[n] t' := (landenDown_iter_mem_Ioo ht' n).1
    have hlhs_log : Real.log (Rn ^ 2 / (1 - Rn ^ 2)) =
        2 * (Real.log Rn + Real.log (1 / landenDown^[n] t)) := by
      rw [htn_eq, show Rn ^ 2 / (landenDown^[n] t) ^ 2 = (Rn * (1 / landenDown^[n] t)) ^ 2 by ring,
        Real.log_pow, Nat.cast_ofNat, Real.log_mul hRn.1.ne' (div_pos one_pos htn_pos).ne']
    have hrhs_log : Real.log (2 * R'n ^ 2 / (1 - R'n ^ 2)) =
        Real.log 2 + 2 * Real.log R'n + 2 * Real.log (1 / landenDown^[n] t') := by
      rw [ht'n_eq, show 2 * R'n ^ 2 / (landenDown^[n] t') ^ 2 =
          2 * (R'n * (1 / landenDown^[n] t')) ^ 2 by ring,
        Real.log_mul two_ne_zero (pow_ne_zero 2 (mul_pos hR'n.1 (div_pos one_pos ht'n_pos)).ne'),
        Real.log_pow, Nat.cast_ofNat, Real.log_mul hR'n.1.ne' (div_pos one_pos ht'n_pos).ne']
      ring
    rw [hlhs_log, hrhs_log] at hbound
    have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ (n + 1) := by positivity
    have hdiv := div_le_div_of_nonneg_right hbound hpow_pos.le
    have hpow_eq : (2 : ℝ) ^ (n + 1) = 2 * (2 : ℝ) ^ n := by rw [pow_succ, mul_comm]
    have hlhs_eq : (1 / K) * (2 * (Real.log Rn + Real.log (1 / landenDown^[n] t))) /
        (2 : ℝ) ^ (n + 1) =
        (1 / K) * (Real.log Rn / (2 : ℝ) ^ n + Real.log (1 / landenDown^[n] t) / (2 : ℝ) ^ n) := by
      rw [hpow_eq]; field_simp [(by positivity : (2 : ℝ) ^ n ≠ 0)]
    have hrhs_eq : (Real.log 2 + 2 * Real.log R'n + 2 * Real.log (1 / landenDown^[n] t') +
        4 * Real.pi ^ 2) / (2 : ℝ) ^ (n + 1) =
        (Real.log 2 + 2 * Real.log R'n + 4 * Real.pi ^ 2) / (2 : ℝ) ^ (n + 1) +
          Real.log (1 / landenDown^[n] t') / (2 : ℝ) ^ n := by
      rw [hpow_eq]; field_simp [(by positivity : (2 : ℝ) ^ n ≠ 0)]; ring
    rwa [hlhs_eq, hrhs_eq] at hdiv
  -- Pass to the limit `n → ∞`.
  have hinv2_lim : Tendsto (fun n : ℕ ↦ ((2 : ℝ) ^ n)⁻¹) atTop (𝓝 0) := by
    simpa [inv_pow] using tendsto_pow_atTop_nhds_zero_of_lt_one (r := (2 : ℝ)⁻¹)
      (by norm_num) (by norm_num)
  have hlogR_lim : Tendsto (fun n : ℕ ↦ Real.log (landenUp^[n] r) / (2 : ℝ) ^ n) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ ↦ Real.log (landenUp^[n] r)) atTop (𝓝 (Real.log 1)) :=
      (Real.continuousAt_log one_ne_zero).tendsto.comp (tendsto_landenUp_iter_one hr)
    rw [Real.log_one] at h1
    simpa [div_eq_mul_inv] using h1.mul hinv2_lim
  have hlhs_lim : Tendsto (fun n : ℕ ↦ (1 / K) *
      (Real.log (landenUp^[n] r) / (2 : ℝ) ^ n +
        Real.log (1 / landenDown^[n] t) / (2 : ℝ) ^ n)) atTop (𝓝 ((1 / K) * grotzschMod t)) := by
    have hsum := hlogR_lim.add (tendsto_log_inv_landenDown_iter ht)
    rw [zero_add] at hsum
    exact tendsto_const_nhds.mul hsum
  have hconst_lim : Tendsto (fun n : ℕ ↦
      (Real.log 2 + 2 * Real.log (landenUp^[n] r') + 4 * Real.pi ^ 2) / (2 : ℝ) ^ (n + 1))
      atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ ↦ Real.log (landenUp^[n] r')) atTop (𝓝 0) := by
      simpa [Function.comp_def, Real.log_one] using
        (Real.continuousAt_log one_ne_zero).tendsto.comp (tendsto_landenUp_iter_one hr')
    have hnum : Tendsto (fun n : ℕ ↦ Real.log 2 + 2 * Real.log (landenUp^[n] r') + 4 * Real.pi ^ 2)
        atTop (𝓝 (Real.log 2 + 2 * 0 + 4 * Real.pi ^ 2)) :=
      (tendsto_const_nhds.add (tendsto_const_nhds.mul h1)).add tendsto_const_nhds
    have hden : Tendsto (fun n : ℕ ↦ ((2 : ℝ) ^ (n + 1))⁻¹) atTop (𝓝 0) := by
      have := hinv2_lim.comp (tendsto_add_atTop_nat 1)
      simpa [Function.comp_def] using this
    simpa [div_eq_mul_inv] using hnum.mul hden
  have hrhs_lim : Tendsto (fun n : ℕ ↦
      (Real.log 2 + 2 * Real.log (landenUp^[n] r') + 4 * Real.pi ^ 2) / (2 : ℝ) ^ (n + 1) +
        Real.log (1 / landenDown^[n] t') / (2 : ℝ) ^ n) atTop (𝓝 (grotzschMod t')) := by
    simpa [zero_add] using hconst_lim.add (tendsto_log_inv_landenDown_iter ht')
  have hle : (1 / K) * grotzschMod t ≤ grotzschMod t' :=
    le_of_tendsto_of_tendsto hlhs_lim hrhs_lim hev_ineq
  have hK_pos : 0 < K := zero_lt_one.trans_le hK
  have := mul_le_mul_of_nonneg_left hle hK_pos.le
  rwa [← mul_assoc, mul_one_div_cancel hK_pos.ne', one_mul] at this

/-! ### 3. Sharp radial Hersch–Pfluger distortion for Schwarz-symmetric Beltrami solutions -/

private theorem tanh_half_artanh_norm_le_of_c1_symmetric {K r : ℝ} (hK : 1 ≤ K)
    (hr : r ∈ Ioo (0 : ℝ) 1) {μ a : ℂ → ℂ} {w : ℂ ≃ₜ ℂ}
    (ha_cont : Continuous a) (ha_ne : ∀ z, a z ≠ 0)
    (hμ_cont : Continuous μ) (hμ_le : ∀ z, ‖μ z‖ ≤ (K - 1) / (K + 1))
    (hw_cd : ContDiff ℝ 1 w)
    (hw_deriv : ∀ z, HasFDerivAt w (wirtingerCLM (a z) (μ z * a z)) z)
    (hw0 : w 0 = 0)
    (hw_inv : ∀ z : ℂ, z ≠ 0 → w (1 / conj z) = 1 / conj (w z))
    (hw_ball : w '' ball (0 : ℂ) 1 = ball (0 : ℂ) 1) :
    Real.tanh (Real.artanh ‖w (r : ℂ)‖ / 2) ≤
      (2 : ℝ) ^ (1 - 1 / K) * Real.tanh (Real.artanh r / 2) ^ (1 / K) := by
  obtain ⟨hr', μ_inv, Φ_inv, hμ_inv, hΦ_inv, hval⟩ :=
    c1_beltrami_symm_normalized hK hr ha_cont ha_ne hμ_cont hμ_le hw_cd hw_deriv hw0 hw_inv hw_ball
  obtain ⟨_, hM⟩ := grotzschMod_compl_le_of_isSymmetricBeltrami hK hr' hμ_inv hΦ_inv
  rw [hval] at hM
  exact tanh_half_artanh_le_of_grotzschMod_compl_le hK hr hr' hM

private lemma continuousAt_artanh_of_mem_Ioo {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) :
    ContinuousAt Real.artanh x := by
  have hev : Real.artanh =ᶠ[𝓝 x] fun y ↦ (1 / 2 : ℝ) * Real.log ((1 + y) / (1 - y)) := by
    filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
    exact Real.artanh_eq_half_log ⟨hy.1.le, hy.2.le⟩
  have h1 : 1 - x ≠ 0 := (sub_pos.2 hx.2).ne'
  have hpos : (1 + x) / (1 - x) ≠ 0 :=
    (div_pos (by linarith [hx.1]) (sub_pos.2 hx.2)).ne'
  have hc : ContinuousAt (fun y : ℝ ↦ (1 / 2 : ℝ) * Real.log ((1 + y) / (1 - y))) x :=
    continuousAt_const.mul
      ((Real.continuousAt_log hpos).comp (f := fun y : ℝ ↦ (1 + y) / (1 - y))
        ((continuousAt_const.add continuousAt_id).div (continuousAt_const.sub continuousAt_id) h1))
  exact hc.congr hev.symm

/-- **Sharp radial Hersch–Pfluger distortion for Schwarz-symmetric Beltrami solutions**:
for `1 ≤ K`, `k = (K - 1) / (K + 1)`, a Schwarz-symmetric `k`-Beltrami solution `(μ, Φ)`, and
any `z ∈ ball 0 1`,
`tanh (artanh ‖planarRestriction Φ z‖ / 2) ≤ 2 ^ (1 - 1 / K) * tanh (artanh ‖z‖ / 2) ^ (1 / K)`. -/
theorem tanh_half_artanh_norm_le_of_isSymmetricBeltrami {K : ℝ} (hK : 1 ≤ K)
    {μ : ℂ → ℂ} {Φ : OnePoint ℂ ≃ₜ OnePoint ℂ}
    (hμ : IsSymmetricBeltrami ((K - 1) / (K + 1)) μ)
    (hΦ : IsNormalizedSphericalBeltramiSolution ((K - 1) / (K + 1)) μ Φ)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    Real.tanh (Real.artanh ‖planarRestriction Φ z‖ / 2) ≤
      (2 : ℝ) ^ (1 - 1 / K) * Real.tanh (Real.artanh ‖z‖ / 2) ^ (1 / K) := by
  have hK_pos : 0 < K := zero_lt_one.trans_le hK
  by_cases hz0 : z = 0
  · subst hz0
    rw [hΦ.planarRestriction_zero, norm_zero, Real.artanh_zero, zero_div, Real.tanh_zero,
      Real.zero_rpow (div_pos one_pos hK_pos).ne', mul_zero]
  · set r : ℝ := ‖z‖
    have hr : r ∈ Ioo (0 : ℝ) 1 := ⟨norm_pos_iff.2 hz0, mem_ball_zero_iff.1 hz⟩
    set u : ℂ := z / (r : ℂ)
    have hu_norm : ‖u‖ = 1 := by
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hr.1.le, div_self hr.1.ne']
    have hu_ne : u ≠ 0 := norm_ne_zero_iff.1 (by linarith)
    have huz : u * (r : ℂ) = z := div_mul_cancel₀ z (Complex.ofReal_ne_zero.2 hr.1.ne')
    have hu_conj : u * conj u = 1 := by
      rw [Complex.mul_conj]; exact_mod_cast (by rw [Complex.normSq_eq_norm_sq, hu_norm]; norm_num)
    have hconj_u : conj u = u⁻¹ := eq_inv_of_mul_eq_one_right hu_conj
    obtain ⟨μn, _, wn, an, _, hμn_cd, _, hμn_le, _, _, _, _, _, hwn_c1, hwn_lim, _⟩ :=
      exists_smooth_symmetric_approx hμ hΦ
    have hbound_n : ∀ n : ℕ,
        Real.tanh (Real.artanh ‖wn n z‖ / 2) ≤
          (2 : ℝ) ^ (1 - 1 / K) * Real.tanh (Real.artanh r / 2) ^ (1 / K) := fun n ↦ by
      obtain ⟨ha_c, ha_ne, hw_cd, _, hw_d, hw0, _, hw_inv, hw_ball⟩ := hwn_c1 n
      let wRot : ℂ ≃ₜ ℂ := (Homeomorph.mulLeft₀ u hu_ne).trans (wn n)
      let aRot : ℂ → ℂ := fun ζ ↦ an n (u * ζ) * u
      let μRot : ℂ → ℂ := fun ζ ↦ μn n (u * ζ) * (conj u / u)
      have hwRot_apply : ∀ ζ, wRot ζ = wn n (u * ζ) := fun _ ↦ rfl
      have hwRot_cd : ContDiff ℝ 1 wRot :=
        hw_cd.comp (contDiff_const.mul contDiff_id)
      have hwRot_d : ∀ ζ, HasFDerivAt wRot
          (wirtingerCLM (aRot ζ) (μRot ζ * aRot ζ)) ζ := fun ζ ↦ by
        have h1 : HasFDerivAt (fun x : ℂ ↦ u * x) (wirtingerCLM u 0) ζ := by
          simpa using hasFDerivAt_wirtingerCLM_zero_of_hasDerivAt ((hasDerivAt_id ζ).const_mul u)
        have hcomp := (hw_d (u * ζ)).comp ζ h1
        rw [wirtingerCLM_comp] at hcomp
        have hclm : wirtingerCLM (an n (u * ζ) * u + μn n (u * ζ) * an n (u * ζ) * conj 0)
            (an n (u * ζ) * 0 + μn n (u * ζ) * an n (u * ζ) * conj u) =
            wirtingerCLM (aRot ζ) (μRot ζ * aRot ζ) := by
          congr 1
          · simp [aRot]
          · simp only [aRot, μRot, mul_zero, zero_add]; field_simp [hu_ne]
        rwa [hclm] at hcomp
      have hwRot_inv : ∀ ζ ≠ 0, wRot (1 / conj ζ) = 1 / conj (wRot ζ) := fun ζ hζ ↦ by
        have h1 : u * (1 / conj ζ) = 1 / conj (u * ζ) := by
          rw [map_mul, hconj_u]; field_simp [hu_ne, (map_ne_zero conj).2 hζ]
        rw [hwRot_apply, hwRot_apply, h1, hw_inv (u * ζ) (mul_ne_zero hu_ne hζ)]
      have hwRot_ball : wRot '' ball (0 : ℂ) 1 = ball (0 : ℂ) 1 := by
        calc wRot '' ball (0 : ℂ) 1 = wn n '' ((fun ζ ↦ u * ζ) '' ball (0 : ℂ) 1) := by
                rw [← Set.image_comp]; rfl
          _ = wn n '' ball (0 : ℂ) 1 := by
                congr 1; ext y; constructor
                · rintro ⟨ζ, hζ, rfl⟩
                  rw [mem_ball_zero_iff, norm_mul, hu_norm, one_mul]; exact mem_ball_zero_iff.1 hζ
                · intro hy
                  refine ⟨u⁻¹ * y, ?_, by simp [← mul_assoc, mul_inv_cancel₀ hu_ne]⟩
                  rw [mem_ball_zero_iff, norm_mul, norm_inv, hu_norm, inv_one, one_mul]
                  exact mem_ball_zero_iff.1 hy
          _ = ball (0 : ℂ) 1 := hw_ball
      have hμRot_le : ∀ ζ, ‖μRot ζ‖ ≤ (K - 1) / (K + 1) := fun ζ ↦ by
        simp only [μRot, norm_mul, norm_div, Complex.norm_conj, hu_norm, div_one, mul_one]
        exact hμn_le n (u * ζ)
      have h := tanh_half_artanh_norm_le_of_c1_symmetric hK hr
        ((ha_c.comp (continuous_const.mul continuous_id)).mul continuous_const)
        (fun ζ ↦ mul_ne_zero (ha_ne (u * ζ)) hu_ne)
        (((hμn_cd n).continuous.comp (continuous_const.mul continuous_id)).mul continuous_const)
        hμRot_le hwRot_cd hwRot_d (by simp [hwRot_apply, hw0]) hwRot_inv hwRot_ball
      simpa [hwRot_apply, huz] using h
    have hpt : Tendsto (fun n ↦ wn n z) atTop (𝓝 (planarRestriction Φ z)) :=
      (hwn_lim {z} isCompact_singleton).tendsto_at (mem_singleton z)
    have hnorm_lim : Tendsto (fun n ↦ ‖wn n z‖) atTop (𝓝 ‖planarRestriction Φ z‖) := hpt.norm
    have hΦz_lt : ‖planarRestriction Φ z‖ < 1 := by
      have hball := planarRestriction_image_ball_of_isSymmetricBeltrami hμ hΦ
      exact mem_ball_zero_iff.1 (hball ▸ mem_image_of_mem _ hz)
    have hmem_Ioo : ‖planarRestriction Φ z‖ ∈ Ioo (-1 : ℝ) 1 :=
      ⟨by linarith [norm_nonneg (planarRestriction Φ z)], hΦz_lt⟩
    have htanh_cont : Continuous Real.tanh := by
      have heq : Real.tanh = fun x ↦ Real.sinh x / Real.cosh x := funext Real.tanh_eq_sinh_div_cosh
      rw [heq]; exact Real.continuous_sinh.div Real.continuous_cosh (fun x ↦ (Real.cosh_pos x).ne')
    have hlim : Tendsto (fun n ↦ Real.tanh (Real.artanh ‖wn n z‖ / 2)) atTop
        (𝓝 (Real.tanh (Real.artanh ‖planarRestriction Φ z‖ / 2))) :=
      htanh_cont.continuousAt.tendsto.comp
        (((continuousAt_artanh_of_mem_Ioo hmem_Ioo).tendsto.comp hnorm_lim).div_const 2)
    exact le_of_tendsto hlim (Eventually.of_forall hbound_n)

/-! ### 4. Stoïlow factorization on `ball 0 1` relative to a symmetric Beltrami solution -/

private lemma stoilow_ball_aux {p : ℝ≥0} (hp2 : (2 : ℝ≥0) < p) [Fact (1 ≤ (p : ℝ≥0∞))]
    {k : ℝ} {μ : ℂ → ℂ} {Φ : OnePoint ℂ ≃ₜ OnePoint ℂ}
    (hμ : IsGlobalBeltramiCoeff k μ)
    (hΦ : IsNormalizedSphericalBeltramiSolution k μ Φ)
    (hball : planarRestriction Φ '' ball (0 : ℂ) 1 = ball (0 : ℂ) 1)
    (hcontr : k * ‖TauCeti.beurlingLp (F := ℂ) (p : ℝ≥0∞)
      (one_lt_coe_of_two_lt hp2) ENNReal.coe_ne_top‖ < 1)
    {g : ℂ → ℂ} (hg_cont : ContinuousOn g (ball (0 : ℂ) 1))
    (hg_acl : IsACLOn (ball (0 : ℂ) 1) g)
    (hg_loc : LocallyIntegrableOn (fun z : ℂ ↦ ‖fderiv ℝ g z‖ ^ 2) (ball (0 : ℂ) 1) volume)
    (hg_ae : ∀ᵐ z : ℂ ∂volume.restrict (ball (0 : ℂ) 1), DifferentiableAt ℝ g z)
    (hbel : ∀ᵐ z : ℂ ∂volume.restrict (ball (0 : ℂ) 1),
      planarWirtingerDerivBar g z = μ z * planarWirtingerDeriv g z) :
    DifferentiableOn ℂ (g ∘ (planarHomeomorphOfFixInfty Φ hΦ.map_infty).symm) (ball (0 : ℂ) 1) := by
  let ν : ℂ → ℂ := (closedBall (0 : ℂ) 1).indicator μ
  have hν_meas : AEStronglyMeasurable ν volume := hμ.2.1.indicator isClosed_closedBall.measurableSet
  have hν_bound : ∀ᵐ z : ℂ ∂volume, ‖ν z‖ ≤ k := by
    filter_upwards [hμ.2.2] with z hz
    by_cases hmem : z ∈ closedBall (0 : ℂ) 1
    · simp [ν, hmem, hz]
    · simp [ν, hmem, hμ.1.1]
  have hν : IsGlobalBeltramiCoeff k ν := ⟨hμ.1, hν_meas, hν_bound⟩
  have hsupp : support ν ⊆ closedBall (0 : ℂ) 1 := fun z hz ↦ by
    by_contra hnot; exact hz (indicator_of_notMem hnot μ)
  let F := principalBeltramiHomeomorph hp2 zero_le_one hν hsupp hcontr
  let Ω : TopologicalSpace.Opens ℂ := ⟨ball (0 : ℂ) 1, isOpen_ball⟩
  have hν_eq : ∀ z ∈ (Ω : Set ℂ), ν z = μ z := fun z hz ↦
    indicator_of_mem (ball_subset_closedBall hz) μ
  have hg_bel_ν : ∀ᵐ z : ℂ ∂volume.restrict Ω,
      planarWirtingerDerivBar g z = ν z * planarWirtingerDeriv g z := by
    filter_upwards [hbel, ae_restrict_mem isOpen_ball.measurableSet] with z hz hmem
    rw [hν_eq z hmem, hz]
  have hg_diff : DifferentiableOn ℂ (g ∘ F.symm) (F '' (Ω : Set ℂ)) :=
    stoilow_local_differentiableOn_comp_symm hp2 zero_le_one hν hsupp hcontr
      hg_cont hg_acl hg_loc hg_ae hg_bel_ν
  let fe := planarHomeomorphOfFixInfty Φ hΦ.map_infty
  have hdom_eq : {z : ℂ | Φ z ≠ OnePoint.infty} = Set.univ := by
    ext z; simp only [mem_ofPred_eq, mem_univ, iff_true]
    exact fun h ↦ OnePoint.coe_ne_infty z (Φ.injective (h.trans hΦ.map_infty.symm))
  obtain ⟨_, hqc, hbel_Φ⟩ :=
    (isSphericalBeltramiSolution_def k μ Φ).mp hΦ.isSphericalBeltramiSolution
  rw [hdom_eq] at hqc hbel_Φ
  rw [Measure.restrict_univ] at hbel_Φ
  obtain ⟨_, hfe_cont, hfe_acl, hfe_loc, hfe_ae, _, _⟩ :=
    isKQuasiregularOn_iff.1 hqc.isKQuasiregularOn
  rw [Measure.restrict_univ] at hfe_ae
  have hfe_bel : ∀ᵐ z : ℂ ∂volume.restrict Ω,
      planarWirtingerDerivBar fe z = ν z * planarWirtingerDeriv fe z := by
    have h2 : ∀ᵐ z : ℂ ∂volume.restrict Ω,
        planarWirtingerDerivBar (planarRestriction Φ) z =
          μ z * planarWirtingerDeriv (planarRestriction Φ) z :=
      ae_restrict_of_ae hbel_Φ
    filter_upwards [h2, ae_restrict_mem isOpen_ball.measurableSet] with z hz hmem
    change planarWirtingerDerivBar (planarRestriction Φ) z =
      ν z * planarWirtingerDeriv (planarRestriction Φ) z
    rw [hν_eq z hmem, hz]
  have hfe_diff : DifferentiableOn ℂ (fe ∘ F.symm) (F '' (Ω : Set ℂ)) :=
    stoilow_local_differentiableOn_comp_symm hp2 zero_le_one hν hsupp hcontr
      (hfe_cont.mono (subset_univ _)) (hfe_acl.mono (subset_univ _))
      (hfe_loc.mono_set (subset_univ _)) (ae_restrict_of_ae hfe_ae) hfe_bel
  have hopen : IsOpen (F '' (Ω : Set ℂ)) := F.isOpenMap Ω isOpen_ball
  have hinj : InjOn (fe ∘ F.symm) (F '' (Ω : Set ℂ)) :=
    (fe.injective.comp F.symm.injective).injOn
  intro ζ hζ
  have hfe_symm_mem : fe.symm ζ ∈ (Ω : Set ℂ) := by
    have hmem : ζ ∈ fe '' ball (0 : ℂ) 1 := hball.symm ▸ hζ
    rcases hmem with ⟨x, hx, rfl⟩
    rw [Homeomorph.symm_apply_apply]
    exact hx
  set w := F (fe.symm ζ)
  have hw : w ∈ F '' (Ω : Set ℂ) := ⟨fe.symm ζ, hfe_symm_mem, rfl⟩
  have hd_ne : deriv (fe ∘ F.symm) w ≠ 0 :=
    TauCeti.deriv_ne_zero_of_injOn hfe_diff hopen hinj hw
  have hd : HasDerivAt (fe ∘ F.symm) (deriv (fe ∘ F.symm) w) w :=
    (hfe_diff.differentiableAt (hopen.mem_nhds hw)).hasDerivAt
  set d := deriv (fe ∘ F.symm) w
  let e : ℂ ≃L[ℂ] ℂ :=
    { toLinearEquiv := LinearEquiv.ofLinearMap (d • LinearMap.id) (d⁻¹ • LinearMap.id)
        (by ext; simp [mul_inv_cancel₀ hd_ne])
        (by ext; simp [inv_mul_cancel₀ hd_ne])
      continuous_toFun := continuous_const.mul continuous_id
      continuous_invFun := continuous_const.mul continuous_id }
  have hfe_fd : HasFDerivAt (fe ∘ F.symm) (e : ℂ →L[ℂ] ℂ) w := by
    have h1 := hd.hasFDerivAt
    have hclm : ContinuousLinearMap.toSpanSingleton ℂ d = (e : ℂ →L[ℂ] ℂ) := by
      ext
      rw [ContinuousLinearMap.toSpanSingleton_apply]
      change (1 : ℂ) • d = (d • LinearMap.id) (1 : ℂ)
      simp
    rwa [hclm] at h1
  have hinv_fd : HasFDerivAt (F ∘ fe.symm) (e.symm : ℂ →L[ℂ] ℂ) ζ :=
    HasFDerivAt.of_local_left_inverse
      (F.continuous.comp fe.symm.continuous).continuousAt hfe_fd
      (Eventually.of_forall fun x ↦ by simp)
  have hg_at : DifferentiableAt ℂ (g ∘ F.symm) ((F ∘ fe.symm) ζ) :=
    hg_diff.differentiableAt (hopen.mem_nhds hw)
  have hcomp : DifferentiableAt ℂ ((g ∘ F.symm) ∘ (F ∘ fe.symm)) ζ :=
    hg_at.comp ζ hinv_fd.differentiableAt
  have hfun : (g ∘ F.symm) ∘ (F ∘ fe.symm) = g ∘ fe.symm := by ext x; simp
  rw [hfun] at hcomp
  exact hcomp.differentiableWithinAt

private lemma differentiableOn_comp_symm_ball_of_beltrami_eq {k : ℝ} {μ : ℂ → ℂ}
    {Φ : OnePoint ℂ ≃ₜ OnePoint ℂ} (hμ : IsGlobalBeltramiCoeff k μ)
    (hΦ : IsNormalizedSphericalBeltramiSolution k μ Φ)
    (hball : planarRestriction Φ '' ball (0 : ℂ) 1 = ball (0 : ℂ) 1)
    {g : ℂ → ℂ} (hg_cont : ContinuousOn g (ball (0 : ℂ) 1))
    (hg_acl : IsACLOn (ball (0 : ℂ) 1) g)
    (hg_loc : LocallyIntegrableOn (fun z : ℂ ↦ ‖fderiv ℝ g z‖ ^ 2) (ball (0 : ℂ) 1) volume)
    (hg_ae : ∀ᵐ z : ℂ ∂volume.restrict (ball (0 : ℂ) 1), DifferentiableAt ℝ g z)
    (hbel : ∀ᵐ z : ℂ ∂volume.restrict (ball (0 : ℂ) 1),
      planarWirtingerDerivBar g z = μ z * planarWirtingerDeriv g z) :
    DifferentiableOn ℂ (g ∘ (planarHomeomorphOfFixInfty Φ hΦ.map_infty).symm) (ball (0 : ℂ) 1) := by
  obtain ⟨p, hp2, _, hcontr⟩ := exists_beurlingLp_exponent_mul_norm_lt_one hμ.1
  have hfact : Fact (1 ≤ (p : ℝ≥0∞)) := ⟨(one_lt_coe_of_two_lt hp2).le⟩
  exact @stoilow_ball_aux p hp2 hfact k μ Φ hμ hΦ hball (@hcontr hfact)
    g hg_cont hg_acl hg_loc hg_ae hbel

/-! ### 5. Schwarz reflection, two-point symmetric bound, and quasiregular Schwarz–Pick -/

private noncomputable def schwarzReflectBeltrami (μ₀ : ℂ → ℂ) (z : ℂ) : ℂ :=
  if ‖z‖ < 1 then μ₀ z else
    if 1 < ‖z‖ then conj (μ₀ (1 / conj z)) * (z ^ 2 / conj z ^ 2) else 0

private lemma isSymmetricBeltrami_schwarzReflect {k : ℝ} (hk : k ∈ Ico (0 : ℝ) 1)
    {μ₀ : ℂ → ℂ} (hmeas : AEStronglyMeasurable μ₀ (volume.restrict (ball (0 : ℂ) 1)))
    (hbound : ∀ᵐ z : ℂ ∂volume.restrict (ball (0 : ℂ) 1), ‖μ₀ z‖ ≤ k) :
    IsSymmetricBeltrami k (schwarzReflectBeltrami μ₀) := by
  let μ_ext : ℂ → ℂ := (ball (0 : ℂ) 1).indicator μ₀
  have hμ_ext_meas : AEStronglyMeasurable μ_ext volume :=
    (aestronglyMeasurable_indicator_iff isOpen_ball.measurableSet).2 hmeas
  have hμ_ext_inv : AEStronglyMeasurable (fun z ↦ conj (μ_ext (1 / conj z))) volume :=
    Complex.continuous_conj.comp_aestronglyMeasurable
      (aestronglyMeasurable_comp_inv_conj hμ_ext_meas)
  have hfac_meas : Measurable (fun z : ℂ ↦ z ^ 2 / conj z ^ 2) :=
    (measurable_id.pow_const 2).div ((Complex.continuous_conj.measurable).pow_const 2)
  have hopen_out : IsOpen {z : ℂ | 1 < ‖z‖} := isOpen_lt continuous_const continuous_norm
  have hmeas_all : AEStronglyMeasurable (schwarzReflectBeltrami μ₀) volume := by
    let f2 : ℂ → ℂ := ({z : ℂ | 1 < ‖z‖}).indicator
      (fun z ↦ conj (μ_ext (1 / conj z)) * (z ^ 2 / conj z ^ 2))
    have hf2_meas : AEStronglyMeasurable f2 volume :=
      (hμ_ext_inv.mul hfac_meas.aestronglyMeasurable).indicator hopen_out.measurableSet
    have hf_all : AEStronglyMeasurable (fun z ↦ μ_ext z + f2 z) volume :=
      hμ_ext_meas.add hf2_meas
    refine hf_all.congr (Eventually.of_forall fun z ↦ ?_)
    by_cases h1 : ‖z‖ < 1
    · have hm : z ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.2 h1
      have h2 : ¬ (1 < ‖z‖) := not_lt.2 h1.le
      simp only [schwarzReflectBeltrami, h1, ↓reduceIte, μ_ext, f2, indicator_of_mem hm,
        indicator_of_notMem (show z ∉ {w : ℂ | 1 < ‖w‖} from h2), add_zero]
    · have hnm : z ∉ ball (0 : ℂ) 1 := fun hm ↦ h1 (mem_ball_zero_iff.1 hm)
      by_cases h2 : 1 < ‖z‖
      · have hinv_mem : 1 / conj z ∈ ball (0 : ℂ) 1 := by
          rw [mem_ball_zero_iff, norm_div, norm_one, Complex.norm_conj]
          exact (div_lt_one (by linarith)).2 h2
        simp only [schwarzReflectBeltrami, h1, h2, ↓reduceIte, μ_ext, f2, indicator_of_notMem hnm,
          indicator_of_mem (show z ∈ {w : ℂ | 1 < ‖w‖} from h2), indicator_of_mem hinv_mem,
          zero_add]
      · simp only [schwarzReflectBeltrami, h1, h2, ↓reduceIte, μ_ext, f2, indicator_of_notMem hnm,
          indicator_of_notMem (show z ∉ {w : ℂ | 1 < ‖w‖} from h2), add_zero]
  have hμ_ext_bound : ∀ᵐ z : ℂ ∂volume, ‖μ_ext z‖ ≤ k := by
    have h1 : ∀ᵐ z : ℂ ∂volume, z ∈ ball (0 : ℂ) 1 → ‖μ₀ z‖ ≤ k :=
      (ae_restrict_iff' isOpen_ball.measurableSet).1 hbound
    filter_upwards [h1] with z hz
    by_cases hm : z ∈ ball (0 : ℂ) 1
    · simp [μ_ext, hm, hz hm]
    · simp [μ_ext, hm, hk.1]
  have hbound_all : ∀ᵐ z : ℂ ∂volume, ‖schwarzReflectBeltrami μ₀ z‖ ≤ k := by
    filter_upwards [hμ_ext_bound, ae_comp_inv_conj hμ_ext_bound] with z hz hzi
    by_cases h1 : ‖z‖ < 1
    · have hm : z ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.2 h1
      simpa [schwarzReflectBeltrami, h1, μ_ext, hm] using hz
    · by_cases h2 : 1 < ‖z‖
      · have hz0 : z ≠ 0 := norm_pos_iff.1 (by linarith)
        have hinv_mem : 1 / conj z ∈ ball (0 : ℂ) 1 := by
          rw [mem_ball_zero_iff, norm_div, norm_one, Complex.norm_conj]
          exact (div_lt_one (by linarith)).2 h2
        have hzi' : ‖μ_ext (1 / conj z)‖ ≤ k := hzi hz0
        rw [show μ_ext (1 / conj z) = μ₀ (1 / conj z) from indicator_of_mem hinv_mem μ₀] at hzi'
        simpa only [schwarzReflectBeltrami, h1, h2, ↓reduceIte, norm_mul, norm_div, norm_pow,
          Complex.norm_conj, div_self (pow_ne_zero 2 (norm_ne_zero_iff.2 hz0)), mul_one] using hzi'
      · simp [schwarzReflectBeltrami, h1, h2, hk.1]
  have hae_not_sphere : ∀ᵐ z : ℂ ∂volume, ‖z‖ ≠ 1 := by
    rw [ae_iff]
    have heq : {z : ℂ | ¬ ‖z‖ ≠ 1} = sphere (0 : ℂ) 1 := by
      ext z; simp
    rw [heq]; exact MeasureTheory.Measure.addHaar_sphere volume (0 : ℂ) 1
  have hsym : ∀ᵐ z : ℂ ∂volume,
      z ≠ 0 → schwarzReflectBeltrami μ₀ z =
        conj (schwarzReflectBeltrami μ₀ (1 / conj z)) * (z ^ 2 / conj z ^ 2) := by
    filter_upwards [hae_not_sphere] with z hne1 hz0
    have hcz : conj z ≠ 0 := (map_ne_zero conj).2 hz0
    have hz_pos : 0 < ‖z‖ := norm_pos_iff.2 hz0
    have hnorm_inv : ‖1 / conj z‖ = 1 / ‖z‖ := by rw [norm_div, norm_one, Complex.norm_conj]
    have hinv_inv : 1 / conj (1 / conj z) = z := by
      rw [map_div₀, map_one, Complex.conj_conj, one_div_one_div]
    rcases lt_or_gt_of_ne hne1 with hlt | hgt
    · have hgt' : 1 < ‖1 / conj z‖ := by rw [hnorm_inv, one_lt_div hz_pos]; exact hlt
      have hnot_lt' : ¬ ‖1 / conj z‖ < 1 := not_lt.2 hgt'.le
      simp only [schwarzReflectBeltrami, hlt, hnot_lt', hgt', ↓reduceIte, map_mul, map_div₀,
        map_pow, Complex.conj_conj, map_one]
      have hfac : (1 / z) ^ 2 / (1 / conj z) ^ 2 * (z ^ 2 / conj z ^ 2) = 1 := by
        field_simp [hz0, hcz]
      rw [one_div_one_div, mul_assoc, hfac, mul_one]
    · have hlt' : ‖1 / conj z‖ < 1 := by rw [hnorm_inv, div_lt_one hz_pos]; exact hgt
      have hnot_lt : ¬ ‖z‖ < 1 := not_lt.2 hgt.le
      simp only [schwarzReflectBeltrami, hnot_lt, hgt, hlt', ↓reduceIte]
  exact isSymmetricBeltrami_iff.2 ⟨⟨hk, hmeas_all, hbound_all⟩, hsym⟩

private lemma strictMono_tanh_aux : StrictMono Real.tanh := by
  intro x y hxy
  have hdiff : Real.tanh y - Real.tanh x = Real.sinh (y - x) / (Real.cosh y * Real.cosh x) := by
    rw [Real.tanh_eq_sinh_div_cosh, Real.tanh_eq_sinh_div_cosh,
      div_sub_div _ _ (Real.cosh_pos y).ne' (Real.cosh_pos x).ne', Real.sinh_sub]
  linarith [div_pos (Real.sinh_pos_iff.mpr (sub_pos.mpr hxy))
    (mul_pos (Real.cosh_pos y) (Real.cosh_pos x))]

private lemma tanh_half_hyperbolicDist_le_of_c1_symmetric {K : ℝ} (hK : 1 ≤ K)
    {μ a_fn : ℂ → ℂ} {w : ℂ ≃ₜ ℂ}
    (hμ_cd : ContDiff ℝ ∞ μ) (hμ_le : ∀ z, ‖μ z‖ ≤ (K - 1) / (K + 1))
    (hw_cd : ContDiff ℝ 1 w)
    (hw_d : ∀ z, HasFDerivAt w (wirtingerCLM (a_fn z) (μ z * a_fn z)) z)
    (hw_ball : w '' ball (0 : ℂ) 1 = ball (0 : ℂ) 1)
    {a b : ℂ} (ha : a ∈ ball (0 : ℂ) 1) (hb : b ∈ ball (0 : ℂ) 1) :
    Real.tanh (TauCeti.hyperbolicDist (w a) (w b) / 2) ≤
      (2 : ℝ) ^ (1 - 1 / K) * Real.tanh (TauCeti.hyperbolicDist a b / 2) ^ (1 / K) := by
  set k : ℝ := (K - 1) / (K + 1)
  have hk : k ∈ Ico (0 : ℝ) 1 := ⟨by positivity, (div_lt_one (by linarith)).2 (by linarith)⟩
  have ha_lt : ‖a‖ < 1 := mem_ball_zero_iff.1 ha
  have hb_lt : ‖b‖ < 1 := mem_ball_zero_iff.1 hb
  have hwa : w a ∈ ball (0 : ℂ) 1 := hw_ball ▸ mem_image_of_mem w ha
  have hwb : w b ∈ ball (0 : ℂ) 1 := hw_ball ▸ mem_image_of_mem w hb
  have hwa_lt : ‖w a‖ < 1 := mem_ball_zero_iff.1 hwa
  have hwb_lt : ‖w b‖ < 1 := mem_ball_zero_iff.1 hwb
  -- Disk Möbius maps `φ₁(ζ) = (ζ + a) / (1 + conj a * ζ)` and
  -- `φ₂(y) = (y - w a) / (1 - conj (w a) * y)`.
  let φ₁ : ℂ → ℂ := fun ζ ↦ (ζ + a) / (1 + conj a * ζ)
  let φ₂ : ℂ → ℂ := fun y ↦ (y - w a) / (1 - conj (w a) * y)
  let g : ℂ → ℂ := fun ζ ↦ φ₂ (w (φ₁ ζ))
  have hden1_ne : ∀ ζ ∈ ball (0 : ℂ) 1, (1 : ℂ) + conj a * ζ ≠ 0 := fun ζ hζ ↦ by
    have hlt := mem_ball_zero_iff.1 hζ
    have hpos := TauCeti.norm_one_sub_conj_mul_pos_of_norm_le_one_of_norm_lt_one
      (show ‖-ζ‖ ≤ 1 by simpa using hlt.le) ha_lt
    have heq : (1 : ℂ) + conj a * ζ = 1 - conj a * (-ζ) := by ring
    exact norm_pos_iff.1 (by rwa [heq])
  have hden2_ne : ∀ y ∈ ball (0 : ℂ) 1, (1 : ℂ) - conj (w a) * y ≠ 0 := fun y hy ↦
    norm_pos_iff.1 (TauCeti.norm_one_sub_conj_mul_pos_of_norm_le_one_of_norm_lt_one
      (mem_ball_zero_iff.1 hy).le hwa_lt)
  have hφ₁_maps : MapsTo φ₁ (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) := fun ζ hζ ↦ by
    rw [mem_ball_zero_iff] at hζ ⊢
    have hneg_a : ‖-a‖ < 1 := by simpa using ha_lt
    have hpos := TauCeti.norm_one_sub_conj_mul_pos_of_norm_le_one_of_norm_lt_one hζ.le hneg_a
    have hlt := TauCeti.norm_sub_lt_norm_one_sub_conj_mul_of_norm_lt_one hζ hneg_a
    have hnum : ζ + a = ζ - (-a) := by ring
    have hden : 1 + conj a * ζ = 1 - conj (-a) * ζ := by simp [sub_eq_add_neg]
    rw [show φ₁ ζ = (ζ + a) / (1 + conj a * ζ) from rfl, hnum, hden, norm_div, div_lt_one hpos]
    exact hlt
  have hφ₂_maps : MapsTo φ₂ (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) := fun y hy ↦ by
    rw [mem_ball_zero_iff] at hy ⊢
    have hpos := TauCeti.norm_one_sub_conj_mul_pos_of_norm_le_one_of_norm_lt_one hy.le hwa_lt
    rw [show φ₂ y = (y - w a) / (1 - conj (w a) * y) from rfl, norm_div, div_lt_one hpos]
    exact TauCeti.norm_sub_lt_norm_one_sub_conj_mul_of_norm_lt_one hy hwa_lt
  have hg_maps : MapsTo g (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) := fun ζ hζ ↦
    hφ₂_maps (hw_ball ▸ mem_image_of_mem w (hφ₁_maps hζ))
  have hφ₁_cd : ContDiffOn ℝ 1 φ₁ (ball (0 : ℂ) 1) :=
    (((contDiffOn_id (𝕜 := ℂ)).add contDiffOn_const).div
      (contDiffOn_const.add (contDiffOn_const.mul contDiffOn_id))
      hden1_ne).restrict_scalars ℝ
  have hφ₂_cd : ContDiffOn ℝ 1 φ₂ (ball (0 : ℂ) 1) :=
    (((contDiffOn_id (𝕜 := ℂ)).sub contDiffOn_const).div
      (contDiffOn_const.sub (contDiffOn_const.mul contDiffOn_id))
      hden2_ne).restrict_scalars ℝ
  have hg_cd : ContDiffOn ℝ 1 g (ball (0 : ℂ) 1) :=
    hφ₂_cd.comp (hw_cd.contDiffOn.comp hφ₁_cd (mapsTo_univ _ _))
      (fun ζ hζ ↦ hw_ball ▸ mem_image_of_mem w (hφ₁_maps hζ))
  have hg_loc : LocallyIntegrableOn (fun ζ : ℂ ↦ ‖fderiv ℝ g ζ‖ ^ 2) (ball (0 : ℂ) 1) volume :=
    ((hg_cd.continuousOn_fderivWithin isOpen_ball.uniqueDiffOn le_rfl).congr
      (fun ζ hζ ↦ (fderivWithin_of_isOpen isOpen_ball hζ).symm)).norm.pow 2
      |>.locallyIntegrableOn isOpen_ball.measurableSet
  -- Derivatives of `φ₁` and `φ₂` on `ball 0 1`.
  have h1a : (1 : ℂ) - a * conj a ≠ 0 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    exact_mod_cast (show (1 : ℝ) - ‖a‖ ^ 2 ≠ 0 by nlinarith [norm_nonneg a, ha_lt])
  let d₁ : ℂ → ℂ := fun ζ ↦ (1 - a * conj a) / (1 + conj a * ζ) ^ 2
  let d₂ : ℂ → ℂ := fun y ↦ (1 - w a * conj (w a)) / (1 - conj (w a) * y) ^ 2
  have hd₁ : ∀ ζ ∈ ball (0 : ℂ) 1, HasDerivAt φ₁ (d₁ ζ) ζ := fun ζ hζ ↦ by
    have h1 : HasDerivAt (fun x : ℂ ↦ x + a) 1 ζ := (hasDerivAt_id ζ).add_const a
    have h2 : HasDerivAt (fun x : ℂ ↦ (1 : ℂ) + conj a * x) (conj a) ζ := by
      simpa [mul_one] using ((hasDerivAt_id ζ).const_mul (conj a)).const_add (1 : ℂ)
    have hdiv : HasDerivAt φ₁
        ((1 * (1 + conj a * ζ) - (ζ + a) * conj a) / (1 + conj a * ζ) ^ 2) ζ :=
      h1.div h2 (hden1_ne ζ hζ)
    have heq : (1 * (1 + conj a * ζ) - (ζ + a) * conj a) / (1 + conj a * ζ) ^ 2 = d₁ ζ := by
      simp only [d₁]; ring
    exact heq ▸ hdiv
  have hd₂ : ∀ y ∈ ball (0 : ℂ) 1, HasDerivAt φ₂ (d₂ y) y := fun y hy ↦ by
    have h1 : HasDerivAt (fun x : ℂ ↦ x - w a) 1 y := (hasDerivAt_id y).sub_const (w a)
    have h2 : HasDerivAt (fun x : ℂ ↦ (1 : ℂ) - conj (w a) * x) (-conj (w a)) y := by
      simpa [mul_one] using ((hasDerivAt_id y).const_mul (conj (w a))).const_sub (1 : ℂ)
    have hdiv : HasDerivAt φ₂
        ((1 * (1 - conj (w a) * y) - (y - w a) * (-conj (w a))) /
          (1 - conj (w a) * y) ^ 2) y := h1.div h2 (hden2_ne y hy)
    have heq : (1 * (1 - conj (w a) * y) - (y - w a) * (-conj (w a))) /
        (1 - conj (w a) * y) ^ 2 = d₂ y := by simp only [d₂]; ring
    exact heq ▸ hdiv
  -- Pullback Beltrami coefficient `ν₀` of `g` on `ball 0 1`, extended by Schwarz reflection.
  let ν₀ : ℂ → ℂ := fun ζ ↦ μ (φ₁ ζ) * (conj (d₁ ζ) / d₁ ζ)
  have hν₀_meas : AEStronglyMeasurable ν₀ (volume.restrict (ball (0 : ℂ) 1)) := by
    have hφ₁_cont : ContinuousOn φ₁ (ball (0 : ℂ) 1) := hφ₁_cd.continuousOn
    have hd₁_cont : ContinuousOn d₁ (ball (0 : ℂ) 1) :=
      continuousOn_const.div ((continuousOn_const.add
        (continuousOn_const.mul continuousOn_id)).pow 2)
        (fun ζ hζ ↦ pow_ne_zero 2 (hden1_ne ζ hζ))
    have hcont : ContinuousOn ν₀ (ball (0 : ℂ) 1) :=
      (hμ_cd.continuous.comp_continuousOn hφ₁_cont).mul
        ((Complex.continuous_conj.comp_continuousOn hd₁_cont).div hd₁_cont
          (fun ζ hζ ↦ div_ne_zero h1a (pow_ne_zero 2 (hden1_ne ζ hζ))))
    exact hcont.aestronglyMeasurable isOpen_ball.measurableSet
  have hν₀_bound : ∀ᵐ ζ : ℂ ∂volume.restrict (ball (0 : ℂ) 1), ‖ν₀ ζ‖ ≤ k := by
    filter_upwards [ae_restrict_mem isOpen_ball.measurableSet] with ζ hζ
    have hd1_ne : d₁ ζ ≠ 0 := div_ne_zero h1a (pow_ne_zero 2 (hden1_ne ζ hζ))
    simp only [ν₀, norm_mul, norm_div, Complex.norm_conj,
      div_self (norm_ne_zero_iff.2 hd1_ne), mul_one]
    exact hμ_le (φ₁ ζ)
  let νSym := schwarzReflectBeltrami ν₀
  have hνSym_sym : IsSymmetricBeltrami k νSym :=
    isSymmetricBeltrami_schwarzReflect hk hν₀_meas hν₀_bound
  have hνSym_bel : IsGlobalBeltramiCoeff k νSym := (isSymmetricBeltrami_iff.1 hνSym_sym).1
  obtain ⟨Ψ, hΨ, _⟩ := ahlforsBersMorrey_measurableRiemann_exists_proof hνSym_bel
  let H := planarHomeomorphOfFixInfty Ψ hΨ.map_infty
  have hH_ball : planarRestriction Ψ '' ball (0 : ℂ) 1 = ball (0 : ℂ) 1 :=
    planarRestriction_image_ball_of_isSymmetricBeltrami hνSym_sym hΨ
  have hg_bel : ∀ᵐ ζ : ℂ ∂volume.restrict (ball (0 : ℂ) 1),
      planarWirtingerDerivBar g ζ = νSym ζ * planarWirtingerDeriv g ζ := by
    filter_upwards [ae_restrict_mem isOpen_ball.measurableSet] with ζ hζ
    have hmem1 : φ₁ ζ ∈ ball (0 : ℂ) 1 := hφ₁_maps hζ
    have hmem2 : w (φ₁ ζ) ∈ ball (0 : ℂ) 1 := hw_ball ▸ mem_image_of_mem w hmem1
    have hcomp := (hasFDerivAt_wirtingerCLM_zero_of_hasDerivAt (hd₂ _ hmem2)).comp ζ
      ((hw_d (φ₁ ζ)).comp ζ (hasFDerivAt_wirtingerCLM_zero_of_hasDerivAt (hd₁ ζ hζ)))
    rw [wirtingerCLM_comp, wirtingerCLM_comp] at hcomp
    have hbar := planarWirtingerDerivBar_of_hasFDerivAt_wirtingerCLM hcomp
    have hdz := planarWirtingerDeriv_of_hasFDerivAt_wirtingerCLM hcomp
    change planarWirtingerDerivBar g ζ = νSym ζ * planarWirtingerDeriv g ζ
    have hfun : (φ₂ ∘ w ∘ φ₁) = g := rfl
    rw [hfun] at hbar hdz
    rw [hbar, hdz]
    have hνSym_eq : νSym ζ = ν₀ ζ := by simp [νSym, schwarzReflectBeltrami, mem_ball_zero_iff.1 hζ]
    rw [hνSym_eq]
    have hd1_ne : d₁ ζ ≠ 0 := div_ne_zero h1a (pow_ne_zero 2 (hden1_ne ζ hζ))
    simp only [ν₀, map_zero, mul_zero, zero_mul, add_zero, zero_add]
    field_simp [hd1_ne]
  have hg_ae : ∀ᵐ ζ : ℂ ∂volume.restrict (ball (0 : ℂ) 1), DifferentiableAt ℝ g ζ := by
    filter_upwards [ae_restrict_mem isOpen_ball.measurableSet] with ζ hζ
    exact (hg_cd.differentiableOn one_ne_zero).differentiableAt (isOpen_ball.mem_nhds hζ)
  have hholo : DifferentiableOn ℂ (g ∘ H.symm) (ball (0 : ℂ) 1) :=
    differentiableOn_comp_symm_ball_of_beltrami_eq hνSym_bel hΨ hH_ball
      hg_cd.continuousOn (isACLOn_of_contDiffOn hg_cd) hg_loc hg_ae hg_bel
  have hholo_maps : MapsTo (g ∘ H.symm) (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) := fun y hy ↦ by
    have hmem : y ∈ H '' ball (0 : ℂ) 1 := hH_ball.symm ▸ hy
    rcases hmem with ⟨ζ, hζ, rfl⟩
    simpa using hg_maps hζ
  -- Evaluate the Schwarz–Pick bound at `0` and `H (M_a b)`.
  let z₀ : ℂ := (b - a) / (1 - conj a * b)
  have hz₀_mem : z₀ ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff]
    have hpos := TauCeti.norm_one_sub_conj_mul_pos_of_norm_le_one_of_norm_lt_one hb_lt.le ha_lt
    rw [show z₀ = (b - a) / (1 - conj a * b) from rfl, norm_div, div_lt_one hpos]
    exact TauCeti.norm_sub_lt_norm_one_sub_conj_mul_of_norm_lt_one hb_lt ha_lt
  have hφ₁_z₀ : φ₁ z₀ = b := by
    have hden_ab : (1 : ℂ) - conj a * b ≠ 0 := norm_pos_iff.1
      (TauCeti.norm_one_sub_conj_mul_pos_of_norm_le_one_of_norm_lt_one hb_lt.le ha_lt)
    have hnum : z₀ + a = b * (1 - a * conj a) / (1 - conj a * b) := by
      simp only [z₀]; rw [div_add' _ _ _ hden_ab]; congr 1; ring
    have hden : 1 + conj a * z₀ = (1 - a * conj a) / (1 - conj a * b) := by
      simp only [z₀]; rw [mul_div_assoc', one_add_div hden_ab]; congr 1; ring
    rw [show φ₁ z₀ = (z₀ + a) / (1 + conj a * z₀) from rfl, hnum, hden,
      div_div_div_cancel_right₀ hden_ab, mul_div_cancel_right₀ _ h1a]
  have hg0 : g 0 = 0 := by simp [g, φ₁, φ₂]
  have hH0 : H 0 = 0 := hΨ.planarRestriction_zero
  have hHz₀_mem : H z₀ ∈ ball (0 : ℂ) 1 := hH_ball ▸ mem_image_of_mem _ hz₀_mem
  have hsp := TauCeti.hyperbolicDist_map_le hholo hholo_maps
    (mem_ball_self zero_lt_one) hHz₀_mem
  have h0_eq : (g ∘ H.symm) 0 = 0 := by
    simp only [Function.comp_apply, show H.symm 0 = 0 from H.injective (by simp [hH0]), hg0]
  have hHz₀_eq : (g ∘ H.symm) (H z₀) = φ₂ (w b) := by
    simp [Function.comp_apply, g, hφ₁_z₀]
  rw [h0_eq, hHz₀_eq] at hsp
  have hdist_lhs : TauCeti.hyperbolicDist 0 (φ₂ (w b)) = TauCeti.hyperbolicDist (w a) (w b) := by
    have h1 := TauCeti.hyperbolicDist_unitDiscMoebius
      (Complex.UnitDisc.mk (w a) hwa_lt)
      (Complex.UnitDisc.mk (w a) hwa_lt)
      (Complex.UnitDisc.mk (w b) hwb_lt)
    simpa [φ₂, Complex.UnitDisc.coe_mk] using h1
  have hdist_rhs : TauCeti.hyperbolicDist 0 (H z₀) = Real.artanh ‖planarRestriction Ψ z₀‖ := by
    rw [TauCeti.hyperbolicDist_comm, TauCeti.hyperbolicDist_zero_right]; rfl
  have hdist_ab : Real.artanh ‖z₀‖ = TauCeti.hyperbolicDist a b := by
    rw [← TauCeti.hyperbolicDist_zero_right, TauCeti.hyperbolicDist_comm]
    have h1 := TauCeti.hyperbolicDist_unitDiscMoebius
      (Complex.UnitDisc.mk a ha_lt)
      (Complex.UnitDisc.mk a ha_lt)
      (Complex.UnitDisc.mk b hb_lt)
    simpa [z₀, Complex.UnitDisc.coe_mk] using h1
  rw [hdist_lhs, hdist_rhs] at hsp
  have htanh1 : Real.tanh (TauCeti.hyperbolicDist (w a) (w b) / 2) ≤
      Real.tanh (Real.artanh ‖planarRestriction Ψ z₀‖ / 2) :=
    strictMono_tanh_aux.monotone (by linarith)
  have hrad := tanh_half_artanh_norm_le_of_isSymmetricBeltrami hK hνSym_sym hΨ hz₀_mem
  rw [hdist_ab] at hrad
  exact htanh1.trans hrad

/-- **Two-point hyperbolic Schwarz–Pick distortion for Schwarz-symmetric Beltrami solutions**. -/
theorem tanh_half_hyperbolicDist_apply_le_of_isSymmetricBeltrami {K : ℝ} (hK : 1 ≤ K)
    {μ : ℂ → ℂ} {Φ : OnePoint ℂ ≃ₜ OnePoint ℂ}
    (hμ : IsSymmetricBeltrami ((K - 1) / (K + 1)) μ)
    (hΦ : IsNormalizedSphericalBeltramiSolution ((K - 1) / (K + 1)) μ Φ)
    {a b : ℂ} (ha : a ∈ ball (0 : ℂ) 1) (hb : b ∈ ball (0 : ℂ) 1) :
    Real.tanh (TauCeti.hyperbolicDist (planarRestriction Φ a) (planarRestriction Φ b) / 2) ≤
      (2 : ℝ) ^ (1 - 1 / K) * Real.tanh (TauCeti.hyperbolicDist a b / 2) ^ (1 / K) := by
  obtain ⟨μn, _, wn, an, _, hμn_cd, _, hμn_le, _, _, _, _, _, hwn_c1, hwn_lim, _⟩ :=
    exists_smooth_symmetric_approx hμ hΦ
  have hbound_n : ∀ n : ℕ,
      Real.tanh (TauCeti.hyperbolicDist (wn n a) (wn n b) / 2) ≤
        (2 : ℝ) ^ (1 - 1 / K) * Real.tanh (TauCeti.hyperbolicDist a b / 2) ^ (1 / K) := fun n ↦ by
    obtain ⟨_, _, hw_cd, _, hw_d, _, _, _, hw_ball⟩ := hwn_c1 n
    exact tanh_half_hyperbolicDist_le_of_c1_symmetric hK (hμn_cd n) (hμn_le n) hw_cd hw_d
      hw_ball ha hb
  have ha_lim : Tendsto (fun n ↦ wn n a) atTop (𝓝 (planarRestriction Φ a)) :=
    (hwn_lim {a} isCompact_singleton).tendsto_at (mem_singleton a)
  have hb_lim : Tendsto (fun n ↦ wn n b) atTop (𝓝 (planarRestriction Φ b)) :=
    (hwn_lim {b} isCompact_singleton).tendsto_at (mem_singleton b)
  have hball := planarRestriction_image_ball_of_isSymmetricBeltrami hμ hΦ
  have hΦa : ‖planarRestriction Φ a‖ < 1 := mem_ball_zero_iff.1 (hball ▸ mem_image_of_mem _ ha)
  have hΦb : ‖planarRestriction Φ b‖ < 1 := mem_ball_zero_iff.1 (hball ▸ mem_image_of_mem _ hb)
  have hdist_lim : Tendsto (fun n ↦ TauCeti.hyperbolicDist (wn n a) (wn n b)) atTop
      (𝓝 (TauCeti.hyperbolicDist (planarRestriction Φ a) (planarRestriction Φ b))) := by
    have heq_n : ∀ n, TauCeti.hyperbolicDist (wn n a) (wn n b) =
        1 / 2 * Real.log
          ((‖1 - conj (wn n b) * wn n a‖ + ‖wn n a - wn n b‖) /
            (‖1 - conj (wn n b) * wn n a‖ - ‖wn n a - wn n b‖)) := fun n ↦ by
      obtain ⟨_, _, _, _, _, _, _, _, hw_ball⟩ := hwn_c1 n
      exact TauCeti.hyperbolicDist_eq_half_log
        (mem_ball_zero_iff.1 (hw_ball ▸ mem_image_of_mem _ ha))
        (mem_ball_zero_iff.1 (hw_ball ▸ mem_image_of_mem _ hb))
    rw [TauCeti.hyperbolicDist_eq_half_log hΦa hΦb]
    simp_rw [heq_n]
    have hD_lim : Tendsto (fun n ↦ ‖1 - conj (wn n b) * wn n a‖) atTop
        (𝓝 ‖1 - conj (planarRestriction Φ b) * planarRestriction Φ a‖) :=
      ((tendsto_const_nhds.sub
        ((Complex.continuous_conj.continuousAt.tendsto.comp hb_lim).mul ha_lim))).norm
    have hN_lim : Tendsto (fun n ↦ ‖wn n a - wn n b‖) atTop
        (𝓝 ‖planarRestriction Φ a - planarRestriction Φ b‖) := (ha_lim.sub hb_lim).norm
    have hD_pos : 0 < ‖1 - conj (planarRestriction Φ b) * planarRestriction Φ a‖ :=
      TauCeti.norm_one_sub_conj_mul_pos_of_norm_le_one_of_norm_lt_one hΦa.le hΦb
    have hDN_pos : 0 < ‖1 - conj (planarRestriction Φ b) * planarRestriction Φ a‖ -
        ‖planarRestriction Φ a - planarRestriction Φ b‖ :=
      sub_pos.2 (TauCeti.norm_sub_lt_norm_one_sub_conj_mul_of_norm_lt_one hΦa hΦb)
    have hrat_pos : 0 < (‖1 - conj (planarRestriction Φ b) * planarRestriction Φ a‖ +
        ‖planarRestriction Φ a - planarRestriction Φ b‖) /
        (‖1 - conj (planarRestriction Φ b) * planarRestriction Φ a‖ -
        ‖planarRestriction Φ a - planarRestriction Φ b‖) :=
      div_pos (by linarith [norm_nonneg (planarRestriction Φ a - planarRestriction Φ b)]) hDN_pos
    exact tendsto_const_nhds.mul
      ((Real.continuousAt_log hrat_pos.ne').tendsto.comp
        ((hD_lim.add hN_lim).div (hD_lim.sub hN_lim) hDN_pos.ne'))
  have htanh_cont : Continuous Real.tanh := by
    have heq : Real.tanh = fun x ↦ Real.sinh x / Real.cosh x := funext Real.tanh_eq_sinh_div_cosh
    rw [heq]; exact Real.continuous_sinh.div Real.continuous_cosh (fun x ↦ (Real.cosh_pos x).ne')
  have hlim := htanh_cont.continuousAt.tendsto.comp (hdist_lim.div_const 2)
  exact le_of_tendsto hlim (Eventually.of_forall hbound_n)

/-- **Hersch–Pfluger–Vuorinen quasiregular hyperbolic Schwarz–Pick theorem (direct proof under
standard Lean axioms)**: if `f : ℂ → ℂ` is `K`-quasiregular on `ball 0 1` and maps `ball 0 1`
into `ball 0 1`, then for all `a, b ∈ ball 0 1`,
`tanh (hyperbolicDist (f a) (f b) / 2) ≤ 2 ^ (1 - 1 / K) * tanh (hyperbolicDist a b / 2) ^ (1 / K)`.
-/
theorem tanh_half_hyperbolicDist_apply_le_of_isKQuasiregularOn_proof
    {K : ℝ} {f : ℂ → ℂ} (hf : IsKQuasiregularOn K f (ball (0 : ℂ) 1))
    (hmaps : MapsTo f (ball (0 : ℂ) 1) (ball (0 : ℂ) 1))
    {a b : ℂ} (ha : a ∈ ball (0 : ℂ) 1) (hb : b ∈ ball (0 : ℂ) 1) :
    Real.tanh (TauCeti.hyperbolicDist (f a) (f b) / 2) ≤
      (2 : ℝ) ^ (1 - 1 / K) * Real.tanh (TauCeti.hyperbolicDist a b / 2) ^ (1 / K) := by
  obtain ⟨hK, hf_cont, hf_acl, hf_loc, hf_ae, _, hf_dil⟩ := isKQuasiregularOn_iff.1 hf
  set k : ℝ := (K - 1) / (K + 1)
  have hk : k ∈ Ico (0 : ℝ) 1 := ⟨by positivity, (div_lt_one (by linarith)).2 (by linarith)⟩
  let S : Set ℂ := {z : ℂ | planarWirtingerDeriv f z ≠ 0}
  let μ₀ : ℂ → ℂ := S.indicator (fun z ↦ planarWirtingerDerivBar f z / planarWirtingerDeriv f z)
  have hμ₀_meas : AEStronglyMeasurable μ₀ (volume.restrict (ball (0 : ℂ) 1)) := by
    have hdz_m : Measurable (planarWirtingerDeriv f) := measurable_planarWirtingerDeriv f
    have hdbar_m : Measurable (planarWirtingerDerivBar f) := measurable_planarWirtingerDerivBar f
    have hS : MeasurableSet S := (hdz_m (measurableSet_singleton 0)).compl
    exact ((hdbar_m.div hdz_m).indicator hS).aestronglyMeasurable
  have hμ₀_bound : ∀ᵐ z : ℂ ∂volume.restrict (ball (0 : ℂ) 1), ‖μ₀ z‖ ≤ k := by
    filter_upwards [hf_dil] with z hz
    rw [beltramiEccentricity_def] at hz
    by_cases h0 : planarWirtingerDeriv f z = 0
    · have hnot : z ∉ S := fun h ↦ h h0
      simp only [μ₀, indicator_of_notMem hnot, norm_zero]
      exact hk.1
    · have hmem : z ∈ S := h0
      simp only [μ₀, indicator_of_mem hmem, norm_div]
      exact (div_le_iff₀ (norm_pos_iff.2 h0)).2 hz
  let μSym := schwarzReflectBeltrami μ₀
  have hμSym_sym : IsSymmetricBeltrami k μSym :=
    isSymmetricBeltrami_schwarzReflect hk hμ₀_meas hμ₀_bound
  have hμSym_bel : IsGlobalBeltramiCoeff k μSym := (isSymmetricBeltrami_iff.1 hμSym_sym).1
  obtain ⟨Φ, hΦ, _⟩ := ahlforsBersMorrey_measurableRiemann_exists_proof hμSym_bel
  let fe := planarHomeomorphOfFixInfty Φ hΦ.map_infty
  have hball : planarRestriction Φ '' ball (0 : ℂ) 1 = ball (0 : ℂ) 1 :=
    planarRestriction_image_ball_of_isSymmetricBeltrami hμSym_sym hΦ
  have hf_bel : ∀ᵐ z : ℂ ∂volume.restrict (ball (0 : ℂ) 1),
      planarWirtingerDerivBar f z = μSym z * planarWirtingerDeriv f z := by
    filter_upwards [hf_dil, ae_restrict_mem isOpen_ball.measurableSet] with z hz hmem
    have hμSym_eq : μSym z = μ₀ z := by
      simp [μSym, schwarzReflectBeltrami, mem_ball_zero_iff.1 hmem]
    rw [hμSym_eq]
    by_cases h0 : planarWirtingerDeriv f z = 0
    · rw [h0, norm_zero, mul_zero] at hz
      have hbar0 : planarWirtingerDerivBar f z = 0 := norm_le_zero_iff.1 hz
      have hnot : z ∉ S := fun h ↦ h h0
      simp only [μ₀, indicator_of_notMem hnot, hbar0, h0, mul_zero]
    · have hmemS : z ∈ S := h0
      simp only [μ₀, indicator_of_mem hmemS]
      exact (div_mul_cancel₀ _ h0).symm
  have hholo : DifferentiableOn ℂ (f ∘ fe.symm) (ball (0 : ℂ) 1) :=
    differentiableOn_comp_symm_ball_of_beltrami_eq hμSym_bel hΦ hball
      hf_cont hf_acl hf_loc hf_ae hf_bel
  have hholo_maps : MapsTo (f ∘ fe.symm) (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) := fun y hy ↦ by
    have hmem : y ∈ fe '' ball (0 : ℂ) 1 := hball.symm ▸ hy
    rcases hmem with ⟨z, hz, rfl⟩
    simpa using hmaps hz
  have hfea : fe a ∈ ball (0 : ℂ) 1 := hball ▸ mem_image_of_mem _ ha
  have hfeb : fe b ∈ ball (0 : ℂ) 1 := hball ▸ mem_image_of_mem _ hb
  have hsp : TauCeti.hyperbolicDist (f a) (f b) ≤
      TauCeti.hyperbolicDist (planarRestriction Φ a) (planarRestriction Φ b) := by
    have h1 := TauCeti.hyperbolicDist_map_le hholo hholo_maps hfea hfeb
    simp only [Function.comp_apply, Homeomorph.symm_apply_apply] at h1
    exact h1
  have htanh1 : Real.tanh (TauCeti.hyperbolicDist (f a) (f b) / 2) ≤
      Real.tanh (TauCeti.hyperbolicDist (planarRestriction Φ a) (planarRestriction Φ b) / 2) :=
    strictMono_tanh_aux.monotone (by linarith)
  exact htanh1.trans
    (tanh_half_hyperbolicDist_apply_le_of_isSymmetricBeltrami hK hμSym_sym hΦ ha hb)

end PaperLib.Complex
