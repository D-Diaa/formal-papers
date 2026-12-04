module

public import PaperLib.Probability.Moments.DenjoyCarleman
public import Mathlib.LinearAlgebra.Complex.Module
public import Mathlib.RingTheory.TensorProduct.Basic
public import Mathlib.RingTheory.TensorProduct.Maps

import PaperLib.Probability.Moments.Hamburger
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic

/-!
# Carleman Quasi-Analyticity and Complex $(1 + b^2)$-Multiplier Approximation

Builds on `PaperLib.Probability.Moments.DenjoyCarleman` (re-exported publicly) to establish
polynomial $L^2$-density under Carleman's condition, $L^2$ approximation of nonnegative functions
by sums of two polynomial squares, the complexification norm-square API on
$\mathbb{C} \otimes_{\mathbb{R}} A$, and the Carleman-to-complex-multiplier bridge
(`ProbabilityTheory.hasComplexInvMultiplier_of_isQuasianalyticCarleman_sqrt`).
-/

@[expose] public section

open Filter Set Topology

namespace ProbabilityTheory

/-! ### Section 1: Polynomial $L^2$-Density and Sum-of-Two-Squares Cone Approximation -/

section PolynomialLp2Density

open MeasureTheory
open scoped ENNReal RealInnerProductSpace

private lemma antitone_geom_mean_of_logConvex {M : ℕ → ℝ} (hlog : IsLogConvexSeq M)
    (hpos : ∀ n : ℕ, 0 < M n) :
    Antitone (fun n : ℕ ↦ (M 0 / M (n + 1)) ^ ((1 : ℝ) / ((n : ℝ) + 1))) := by
  let a : ℕ → ℝ := fun n ↦ M n / M (n + 1)
  have ha_pos : ∀ n, 0 < a n := fun n ↦ div_pos (hpos n) (hpos (n + 1))
  have hprod : ∀ n, ∏ k ∈ Finset.range (n + 1), a k = M 0 / M (n + 1) := by
    intro n; induction n with
    | zero => simp [a]
    | succ n ih => rw [Finset.prod_range_succ, ih]; dsimp only [a]; field_simp [(hpos _).ne']
  refine antitone_nat_of_succ_le fun n ↦ ?_
  have hP : 0 < M 0 / M (n + 1) := div_pos (hpos 0) (hpos (n + 1))
  have hQ : 0 < M 0 / M (n + 2) := div_pos (hpos 0) (hpos (n + 2))
  have hQ_eq : M 0 / M (n + 2) = (M 0 / M (n + 1)) * a (n + 1) := by
    rw [← hprod (n + 1), Finset.prod_range_succ, hprod n]
  have ha_le : a (n + 1) ^ (n + 1) ≤ M 0 / M (n + 1) := by
    rw [← hprod n, show a (n + 1) ^ (n + 1) = ∏ _k ∈ Finset.range (n + 1), a (n + 1) by simp]
    gcongr with k hk
    · exact fun _ _ ↦ (ha_pos (n + 1)).le
    · exact hlog.antitone_ratio hpos (Finset.mem_range.mp hk).le
  have hpow : (M 0 / M (n + 2)) ^ (n + 1) ≤ (M 0 / M (n + 1)) ^ (n + 2) := by
    rw [hQ_eq, mul_pow, pow_succ]
    exact mul_le_mul_of_nonneg_left ha_le (pow_nonneg hP.le (n + 1))
  have hrp := Real.rpow_le_rpow (pow_nonneg hQ.le _) hpow
    (by positivity : (0 : ℝ) ≤ 1 / (((n : ℝ) + 1) * ((n : ℝ) + 2)))
  rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul hQ.le, ← Real.rpow_mul hP.le] at hrp
  have he1 : ((n + 1 : ℕ) : ℝ) * (1 / (((n : ℝ) + 1) * ((n : ℝ) + 2))) =
      1 / (((n + 1 : ℕ) : ℝ) + 1) := by push_cast; field_simp; ring
  have he2 : ((n + 2 : ℕ) : ℝ) * (1 / (((n : ℝ) + 1) * ((n : ℝ) + 2))) =
      1 / ((n : ℝ) + 1) := by push_cast; field_simp
  rwa [he1, he2] at hrp

private lemma not_summable_step_four {u : ℕ → ℝ} (hu_nn : ∀ n, 0 ≤ u n) (hu_anti : Antitone u)
    (hdiv : ¬ Summable u) : ¬ Summable (fun n : ℕ ↦ u (4 * n + 3)) := by
  intro hsum
  refine hdiv ((summable_nat_add_iff 3).mp (summable_of_sum_range_le (fun k ↦ hu_nn (k + 3))
    (c := 4 * ∑' n, u (4 * n + 3)) fun N ↦ ?_))
  calc ∑ k ∈ Finset.range N, u (k + 3)
      ≤ ∑ k ∈ Finset.range (4 * N), u (k + 3) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega)) (fun _ _ _ ↦ hu_nn _)
    _ = ∑ n ∈ Finset.range N, ∑ r ∈ Finset.range 4, u (4 * n + r + 3) := by
        clear hsum hdiv; induction N with
        | zero => simp
        | succ N ih =>
          rw [Finset.sum_range_succ, ← ih, mul_add, mul_one]
          simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]; ring_nf
    _ ≤ ∑ n ∈ Finset.range N, (4 : ℝ) * u (4 * n + 3) := Finset.sum_le_sum fun n _ ↦ by
        rw [show (4 : ℝ) * u (4 * n + 3) = ∑ _r ∈ Finset.range 4, u (4 * n + 3) by simp]
        exact Finset.sum_le_sum fun r _ ↦ hu_anti (by omega)
    _ = 4 * ∑ n ∈ Finset.range N, u (4 * n + 3) := by rw [← Finset.mul_sum]
    _ ≤ 4 * ∑' n, u (4 * n + 3) :=
        mul_le_mul_of_nonneg_left (hsum.sum_le_tsum _ fun _ _ ↦ hu_nn _) (by norm_num)

private lemma trigInt_hasDerivAt {ν : Measure ℝ} {w : ℝ → ℝ} (hw_meas : AEStronglyMeasurable w ν)
    (hw : ∀ n : ℕ, Integrable (fun x : ℝ ↦ |x| ^ n * |w x|) ν) (θ : ℝ) (n : ℕ) (t₀ : ℝ) :
    HasDerivAt (fun t : ℝ ↦ ∫ x : ℝ, x ^ n * Real.cos (t * x + θ) * w x ∂ν)
      (∫ x : ℝ, x ^ (n + 1) * Real.cos (t₀ * x + (θ + Real.pi / 2)) * w x ∂ν) t₀ := by
  let F : ℝ → ℝ → ℝ := fun t x ↦ x ^ n * Real.cos (t * x + θ) * w x
  let F' : ℝ → ℝ → ℝ := fun t x ↦ x ^ (n + 1) * Real.cos (t * x + (θ + Real.pi / 2)) * w x
  have hcos : ∀ t c : ℝ, Continuous fun x : ℝ ↦ Real.cos (t * x + c) := fun t c ↦
    Real.continuous_cos.comp ((continuous_const.mul continuous_id).add continuous_const)
  have hmeas_F : ∀ t, AEStronglyMeasurable (F t) ν := fun t ↦
    ((continuous_pow n).mul (hcos t θ)).aestronglyMeasurable.mul hw_meas
  have hbd : ∀ (m : ℕ) (t c x : ℝ), ‖x ^ m * Real.cos (t * x + c) * w x‖ ≤ |x| ^ m * |w x| :=
    fun m t c x ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow]
      calc |x| ^ m * |Real.cos (t * x + c)| * |w x| ≤ |x| ^ m * 1 * |w x| := by
            gcongr; exact Real.abs_cos_le_one _
        _ = |x| ^ m * |w x| := by ring
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (s := Set.univ) Filter.univ_mem
    (Eventually.of_forall hmeas_F)
    ((hw n).mono' (hmeas_F t₀) (Eventually.of_forall fun x ↦ hbd n t₀ θ x))
    (((continuous_pow (n + 1)).mul (hcos t₀ (θ + Real.pi / 2))).aestronglyMeasurable.mul hw_meas)
    (Eventually.of_forall fun x t _ ↦ hbd (n + 1) t (θ + Real.pi / 2) x) (hw (n + 1))
    (Eventually.of_forall fun x t _ ↦ ?_)).2
  have h1 : HasDerivAt (fun s : ℝ ↦ s * x + θ) x t := by
    simpa using ((hasDerivAt_id t).mul_const x).add_const θ
  have h3 := (((Real.hasDerivAt_cos (t * x + θ)).comp t h1).const_mul (x ^ n)).mul_const (w x)
  rwa [show x ^ n * (-Real.sin (t * x + θ) * x) * w x = F' t x by
    dsimp only [F']; rw [← add_assoc, Real.cos_add_pi_div_two, pow_succ]; ring] at h3

private lemma ae_zero_of_trig_integral_zero {ν : Measure ℝ} {w : ℝ → ℝ}
    (hw_meas : Measurable w) (hw_int : Integrable w ν)
    (htrig : ∀ θ t : ℝ, ∫ x : ℝ, Real.cos (t * x + θ) * w x ∂ν = 0) : w =ᵐ[ν] 0 := by
  let wPos : ℝ → ℝ := fun x ↦ max (w x) 0
  let wNeg : ℝ → ℝ := fun x ↦ max (-w x) 0
  have hwPos_m : Measurable wPos := hw_meas.max measurable_const
  have hwNeg_m : Measurable wNeg := hw_meas.neg.max measurable_const
  let νPos : Measure ℝ := ν.withDensity fun x ↦ ENNReal.ofReal (wPos x)
  let νNeg : Measure ℝ := ν.withDensity fun x ↦ ENNReal.ofReal (wNeg x)
  have hPos_int : Integrable wPos ν := hw_int.norm.mono' hwPos_m.aestronglyMeasurable
    (Eventually.of_forall fun x ↦ by
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
      exact max_le (le_abs_self _) (abs_nonneg _))
  have hNeg_int : Integrable wNeg ν := hw_int.norm.mono' hwNeg_m.aestronglyMeasurable
    (Eventually.of_forall fun x ↦ by
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
      exact max_le (neg_le_abs _) (abs_nonneg _))
  have : IsFiniteMeasure νPos := isFiniteMeasure_withDensity_ofReal hPos_int.2
  have : IsFiniteMeasure νNeg := isFiniteMeasure_withDensity_ofReal hNeg_int.2
  have hchar : charFun νPos = charFun νNeg := by
    ext t; rw [charFun_apply_real, charFun_apply_real]
    have hwd : ∀ (g : ℝ → ℝ), Measurable g → (∀ x, 0 ≤ g x) →
        ∫ x : ℝ, Complex.exp (↑t * ↑x * Complex.I) ∂(ν.withDensity fun x ↦ ENNReal.ofReal (g x)) =
          ∫ x : ℝ, g x • Complex.exp (↑t * ↑x * Complex.I) ∂ν := fun g hgm hg0 ↦ by
      rw [integral_withDensity_eq_integral_toReal_smul hgm.ennreal_ofReal
        (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
      congr 1; ext x; rw [ENNReal.toReal_ofReal (hg0 x)]
    rw [hwd wPos hwPos_m (fun _ ↦ le_max_right _ _), hwd wNeg hwNeg_m (fun _ ↦ le_max_right _ _)]
    have hexp : ∀ (g : ℝ → ℝ), Integrable g ν →
        Integrable (fun x : ℝ ↦ g x • Complex.exp (↑t * ↑x * Complex.I)) ν := fun g hg ↦
      hg.norm.mono' (hg.aestronglyMeasurable.smul (Continuous.aestronglyMeasurable (by fun_prop)))
        (Eventually.of_forall fun x ↦ by
          rw [norm_smul, show (t : ℂ) * (x : ℂ) * Complex.I = ((t * x : ℝ) : ℂ) * Complex.I by
            push_cast; rfl, Complex.norm_exp_ofReal_mul_I, mul_one])
    refine sub_eq_zero.mp ?_; rw [← integral_sub (hexp _ hPos_int) (hexp _ hNeg_int)]
    have hcomb : (fun x : ℝ ↦ wPos x • Complex.exp (↑t * ↑x * Complex.I) -
          wNeg x • Complex.exp (↑t * ↑x * Complex.I)) =
        fun x ↦ Complex.ofRealCLM (Real.cos (t * x) * w x) +
          Complex.ofRealCLM (Real.sin (t * x) * w x) * Complex.I := by
      ext x; rw [← sub_smul, show wPos x - wNeg x = w x by
          dsimp only [wPos, wNeg]
          rcases le_total 0 (w x) with h | h <;> simp [h, neg_nonpos.mpr, neg_nonneg.mpr],
        show (t : ℂ) * (x : ℂ) * Complex.I = ((t * x : ℝ) : ℂ) * Complex.I by push_cast; rfl,
        Complex.exp_mul_I, Complex.real_smul, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
      simp [Complex.ofRealCLM_apply]; ring
    have htrig_int : ∀ (f : ℝ → ℝ), Continuous f → (∀ x, |f x| ≤ 1) →
        Integrable (fun x : ℝ ↦ f x * w x) ν := fun f hf hfb ↦
      hw_int.norm.mono' (hf.aestronglyMeasurable.mul hw_int.aestronglyMeasurable)
        (Eventually.of_forall fun x ↦ by
          rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
          exact mul_le_of_le_one_left (abs_nonneg _) (hfb x))
    have hc_int := htrig_int (fun x ↦ Real.cos (t * x)) (by fun_prop) fun _ ↦ Real.abs_cos_le_one _
    have hs_int := htrig_int (fun x ↦ Real.sin (t * x)) (by fun_prop) fun _ ↦ Real.abs_sin_le_one _
    rw [hcomb, integral_add (Complex.ofRealCLM.integrable_comp hc_int)
        ((Complex.ofRealCLM.integrable_comp hs_int).mul_const Complex.I), integral_mul_const,
      Complex.ofRealCLM.integral_comp_comm hc_int, Complex.ofRealCLM.integral_comp_comm hs_int,
      show ∫ x : ℝ, Real.cos (t * x) * w x ∂ν = 0 by simpa using htrig 0 t,
      show ∫ x : ℝ, Real.sin (t * x) * w x ∂ν = 0 by
        have h := htrig (-Real.pi / 2) t
        rwa [show (fun x : ℝ ↦ Real.cos (t * x + -Real.pi / 2) * w x) =
          fun x ↦ Real.sin (t * x) * w x by
            ext x; rw [show t * x + -Real.pi / 2 = t * x - Real.pi / 2 by ring,
              Real.cos_sub_pi_div_two]] at h]
    simp
  have hmeas_eq : νPos = νNeg := Measure.ext_of_charFun hchar
  have hpos_zero : νPos Set.univ = 0 := by
    let s : Set ℝ := {x | 0 ≤ w x}
    have hs : MeasurableSet s := measurableSet_le measurable_const hw_meas
    rw [← Set.union_compl_self s, measure_union disjoint_compl_right hs.compl, hmeas_eq,
      withDensity_apply _ hs, setLIntegral_eq_zero hs fun x (hx : 0 ≤ w x) ↦ by
        simp [wNeg, max_eq_right (neg_nonpos.mpr hx)],
      ← hmeas_eq, withDensity_apply _ hs.compl, setLIntegral_eq_zero hs.compl
        fun x (hx : ¬ 0 ≤ w x) ↦ by simp [wPos, max_eq_right (le_of_not_ge hx)], zero_add]
  have hzero_all : ∀ g : ℝ → ℝ, Measurable g → (∀ x, 0 ≤ g x) →
      (ν.withDensity fun x ↦ ENNReal.ofReal (g x)) Set.univ = 0 → ∀ᵐ x ∂ν, g x = 0 :=
    fun g hgm hg0 h0 ↦ by
      rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
        lintegral_eq_zero_iff hgm.ennreal_ofReal] at h0
      filter_upwards [h0] with x hx
      exact le_antisymm (ENNReal.ofReal_eq_zero.mp hx) (hg0 x)
  filter_upwards [hzero_all wPos hwPos_m (fun _ ↦ le_max_right _ _) hpos_zero,
    hzero_all wNeg hwNeg_m (fun _ ↦ le_max_right _ _)
      (by change νNeg Set.univ = 0; rwa [← hmeas_eq])] with x h1 h2
  dsimp only [wPos, wNeg] at h1 h2
  have h1' : w x ≤ 0 := (le_max_left (w x) 0).trans_eq h1
  have h2' : -w x ≤ 0 := (le_max_left (-w x) 0).trans_eq h2
  change w x = 0; linarith

private lemma lp2_norm_sq {ν : Measure ℝ} {f : ℝ → ℝ} (hf : MemLp f 2 ν) :
    ‖hf.toLp f‖ ^ 2 = ∫ x : ℝ, f x ^ 2 ∂ν := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hf.coeFn_toLp] with x hx
  rw [hx, RCLike.inner_apply, conj_trivial, sq]

private lemma lp2_poly_dense_of_carleman {ρ : Measure ℝ} [IsFiniteMeasure ρ]
    (hmom : ∀ n : ℕ, Integrable (fun x : ℝ ↦ x ^ n) ρ)
    (hcarl : SatisfiesCarlemanSeries (fun n : ℕ ↦ Real.sqrt (∫ x : ℝ, x ^ (2 * n) ∂ρ)))
    {f : ℝ → ℝ} (hf : MemLp f 2 ρ) {ε : ℝ} (hε : 0 < ε) :
    ∃ P : Polynomial ℝ, ∫ x : ℝ, (f x - P.eval x) ^ 2 ∂ρ < ε := by
  have hpow_mem : ∀ n : ℕ, MemLp (fun x : ℝ ↦ x ^ n) 2 ρ := fun n ↦
    (memLp_two_iff_integrable_sq (continuous_pow n).aestronglyMeasurable).mpr
      ((hmom (2 * n)).congr (Eventually.of_forall fun x ↦ by dsimp only; rw [← pow_mul, mul_comm]))
  let K : ℕ → ℝ := fun n ↦ Real.sqrt (∫ x : ℝ, x ^ (2 * n) ∂ρ)
  have hlogK : IsLogConvexSeq K := ⟨fun _ ↦ Real.sqrt_nonneg _, fun n ↦ by
    have hev : ∀ k, 0 ≤ ∫ x : ℝ, x ^ (2 * k) ∂ρ := fun k ↦
      integral_nonneg fun x ↦ by rw [mul_comm, pow_mul]; positivity
    rw [Real.sq_sqrt (hev (n + 1)), ← Real.sqrt_mul (hev n)]
    refine Real.le_sqrt_of_sq_le ?_
    have h1 := real_inner_le_norm ((hpow_mem n).toLp _) ((hpow_mem (n + 2)).toLp _)
    have h2 : ⟪(hpow_mem n).toLp (fun x ↦ x ^ n), (hpow_mem (n + 2)).toLp (fun x ↦ x ^ (n + 2))⟫ =
        ∫ x : ℝ, x ^ (2 * (n + 1)) ∂ρ := by
      rw [L2.inner_def]; refine integral_congr_ae ?_
      filter_upwards [(hpow_mem n).coeFn_toLp, (hpow_mem (n + 2)).coeFn_toLp] with x hx1 hx2
      rw [hx1, hx2, RCLike.inner_apply, conj_trivial, ← pow_add]; congr 1; omega
    rw [h2] at h1
    have hsq := pow_le_pow_left₀ (hev (n + 1)) h1 2
    rwa [mul_pow, lp2_norm_sq, lp2_norm_sq,
      show (fun x : ℝ ↦ (x ^ n) ^ 2) = fun x ↦ x ^ (2 * n) by ext x; rw [← pow_mul, mul_comm],
      show (fun x : ℝ ↦ (x ^ (n + 2)) ^ 2) = fun x ↦ x ^ (2 * (n + 2)) by
        ext x; rw [← pow_mul, mul_comm]] at hsq⟩
  let S : Submodule ℝ (Lp ℝ 2 ρ) :=
    Submodule.span ℝ (Set.range fun n : ℕ ↦ (hpow_mem n).toLp (fun x ↦ x ^ n))
  have hf_cl : hf.toLp f ∈ S.topologicalClosure := by
    by_contra hnot
    obtain ⟨Λ, u, hΛ_lt, hu_lt⟩ := geometric_hahn_banach_closed_point
      S.topologicalClosure.convex (isClosed_closure (s := (S : Set (Lp ℝ 2 ρ)))) hnot
    let g : Lp ℝ 2 ρ := (InnerProductSpace.toDual ℝ (Lp ℝ 2 ρ)).symm Λ
    have hg_Λ : ∀ y : Lp ℝ 2 ρ, ⟪g, y⟫ = Λ y := fun _ ↦ InnerProductSpace.toDual_symm_apply
    have hg_pow : ∀ n : ℕ, ⟪g, (hpow_mem n).toLp (fun x ↦ x ^ n)⟫ = 0 := fun n ↦ by
      rw [hg_Λ]; by_contra hne
      have h1 := hΛ_lt ((u / Λ ((hpow_mem n).toLp (fun x ↦ x ^ n))) •
        (hpow_mem n).toLp (fun x ↦ x ^ n))
        (S.topologicalClosure.smul_mem _ (Submodule.le_topologicalClosure S
          (Submodule.subset_span ⟨n, rfl⟩)))
      rw [map_smul, smul_eq_mul, div_mul_cancel₀ u hne] at h1; exact lt_irrefl u h1
    let w : ℝ → ℝ := (Lp.aestronglyMeasurable g).mk (g : ℝ → ℝ)
    have hw_meas : Measurable w := (Lp.aestronglyMeasurable g).stronglyMeasurable_mk.measurable
    have hgw : (g : ℝ → ℝ) =ᵐ[ρ] w := (Lp.aestronglyMeasurable g).ae_eq_mk
    have hw_mem : MemLp w 2 ρ := (Lp.memLp g).ae_eq hgw
    have hw_int : Integrable w ρ := hw_mem.integrable one_le_two
    have hw_mom : ∀ n : ℕ, Integrable (fun x : ℝ ↦ |x| ^ n * |w x|) ρ ∧
        ∫ x : ℝ, |x| ^ n * |w x| ∂ρ ≤ ‖g‖ * K n := fun n ↦ by
      have hxm : MemLp (fun x : ℝ ↦ |x| ^ n) 2 ρ :=
        (memLp_two_iff_integrable_sq ((continuous_abs.pow n).aestronglyMeasurable)).mpr
          ((hmom (2 * n)).congr (Eventually.of_forall fun x ↦ by
            change x ^ (2 * n) = (|x| ^ n) ^ 2
            rw [pow_mul, ← sq_abs, ← pow_mul, mul_comm 2 n, pow_mul]))
      have hwm : MemLp (fun x : ℝ ↦ |w x|) 2 ρ :=
        (memLp_two_iff_integrable_sq
          (continuous_abs.measurable.comp hw_meas).aestronglyMeasurable).mpr
          (((memLp_two_iff_integrable_sq hw_meas.aestronglyMeasurable).mp hw_mem).congr
            (Eventually.of_forall fun x ↦ by simp [sq_abs]))
      refine ⟨hxm.integrable_mul hwm, ?_⟩
      have hcs := real_inner_le_norm (hxm.toLp _) (hwm.toLp _)
      have hin : ⟪hxm.toLp (fun x ↦ |x| ^ n), hwm.toLp (fun x ↦ |w x|)⟫ =
          ∫ x : ℝ, |x| ^ n * |w x| ∂ρ := by
        rw [L2.inner_def]; refine integral_congr_ae ?_
        filter_upwards [hxm.coeFn_toLp, hwm.coeFn_toLp] with x h1 h2
        rw [h1, h2, RCLike.inner_apply, conj_trivial, mul_comm]
      have hnx : ‖hxm.toLp (fun x ↦ |x| ^ n)‖ = K n := by
        rw [← Real.sqrt_sq (norm_nonneg _), lp2_norm_sq]
        congr 1; refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
        dsimp only; rw [← pow_mul, mul_comm n 2, pow_mul, sq_abs, ← pow_mul]
      have hnw : ‖hwm.toLp (fun x ↦ |w x|)‖ = ‖g‖ := by
        rw [← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq (norm_nonneg g), lp2_norm_sq,
          ← real_inner_self_eq_norm_sq, L2.inner_def]
        congr 1; refine integral_congr_ae ?_
        filter_upwards [hgw] with x hx; rw [hx, RCLike.inner_apply, conj_trivial, sq_abs, sq]
      rw [hin, hnx, hnw, mul_comm] at hcs; exact hcs
    have hw_zero : ∀ n : ℕ, ∫ x : ℝ, x ^ n * w x ∂ρ = 0 := fun n ↦ by
      have h := hg_pow n; rw [L2.inner_def] at h; rw [← h]; refine integral_congr_ae ?_
      filter_upwards [hgw, (hpow_mem n).coeFn_toLp] with x hx1 hx2
      rw [hx1, hx2, RCLike.inner_apply, conj_trivial]
    have htrig : ∀ θ t : ℝ, ∫ x : ℝ, Real.cos (t * x + θ) * w x ∂ρ = 0 := fun θ ↦ by
      let F : ℝ → ℝ := fun t ↦ ∫ x : ℝ, Real.cos (t * x + θ) * w x ∂ρ
      have hiter : ∀ n : ℕ, iteratedDeriv n F = fun t ↦
          ∫ x : ℝ, x ^ n * Real.cos (t * x + (θ + n * (Real.pi / 2))) * w x ∂ρ := by
        intro n; induction n with
        | zero => ext t; simp [F]
        | succ n ih =>
          ext t; rw [iteratedDeriv_succ, ih, (trigInt_hasDerivAt hw_int.aestronglyMeasurable
            (fun m ↦ (hw_mom m).1) (θ + n * (Real.pi / 2)) n t).deriv]
          simp_rw [show θ + (n : ℝ) * (Real.pi / 2) + Real.pi / 2 =
            θ + ((n + 1 : ℕ) : ℝ) * (Real.pi / 2) by push_cast; ring]
      have hF_mem : F ∈ CarlemanClass K :=
        ⟨contDiff_infty.mpr fun n ↦ contDiff_of_differentiable_iteratedDeriv (fun k _ u ↦ by
            rw [hiter k]; exact (trigInt_hasDerivAt hw_int.aestronglyMeasurable
              (fun m ↦ (hw_mom m).1) (θ + k * (Real.pi / 2)) k u).differentiableAt),
          max ‖g‖ 1, 1, lt_of_lt_of_le one_pos (le_max_right _ _), one_pos, fun n t ↦ by
            rw [hiter n, one_pow, mul_one]
            refine (abs_integral_le_integral_abs.trans (integral_mono_of_nonneg
              (Eventually.of_forall fun _ ↦ abs_nonneg _) (hw_mom n).1
              (Eventually.of_forall fun x ↦ by
                dsimp only; rw [abs_mul, abs_mul, abs_pow]
                calc |x| ^ n * |Real.cos (t * x + (θ + n * (Real.pi / 2)))| * |w x|
                    ≤ |x| ^ n * 1 * |w x| := by gcongr; exact Real.abs_cos_le_one _
                  _ = |x| ^ n * |w x| := by ring))).trans
              ((hw_mom n).2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
                (Real.sqrt_nonneg _)))⟩
      exact fun t ↦ congr_fun (isQuasianalyticCarleman_of_satisfiesCarlemanSeries hlogK hcarl
        F hF_mem fun n ↦ by
          rw [hiter n]; dsimp only
          rw [show (fun x : ℝ ↦ x ^ n * Real.cos (0 * x + (θ + n * (Real.pi / 2))) * w x) =
            fun x ↦ Real.cos (θ + n * (Real.pi / 2)) * (x ^ n * w x) by ext x; simp; ring,
            integral_const_mul, hw_zero n, mul_zero]) t
    have hg0 : g = 0 := Lp.ext ((hgw.trans
      (ae_zero_of_trig_integral_zero hw_meas hw_int htrig)).trans (Lp.coeFn_zero ℝ 2 ρ).symm)
    have h0u := hΛ_lt 0 S.topologicalClosure.zero_mem
    rw [← hg_Λ, hg0, inner_zero_left] at h0u hu_lt; linarith
  have hmem_S : ∀ q ∈ S, ∃ P : Polynomial ℝ, ∃ hP : MemLp (fun x ↦ P.eval x) 2 ρ,
      q = hP.toLp (fun x ↦ P.eval x) := fun q hq ↦ by
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hq
    · rintro _ ⟨n, rfl⟩
      have hXn : MemLp (fun x : ℝ ↦ (Polynomial.X ^ n).eval x) 2 ρ := by simpa using hpow_mem n
      exact ⟨Polynomial.X ^ n, hXn, Lp.ext (by
        filter_upwards [(hpow_mem n).coeFn_toLp, hXn.coeFn_toLp] with x h1 h2; rw [h1, h2]; simp)⟩
    · have h0 : MemLp (fun x : ℝ ↦ (0 : Polynomial ℝ).eval x) 2 ρ := by simp
      exact ⟨0, h0, Lp.ext (by
        filter_upwards [Lp.coeFn_zero ℝ 2 ρ, h0.coeFn_toLp] with x h1 h2; rw [h1, h2]; simp)⟩
    · rintro _ _ _ _ ⟨P₁, hP₁, rfl⟩ ⟨P₂, hP₂, rfl⟩
      have hadd : MemLp (fun x : ℝ ↦ (P₁ + P₂).eval x) 2 ρ :=
        (hP₁.add hP₂).ae_eq (Eventually.of_forall fun x ↦ by simp)
      exact ⟨P₁ + P₂, hadd, Lp.ext (by
        filter_upwards [Lp.coeFn_add (hP₁.toLp _) (hP₂.toLp _), hP₁.coeFn_toLp, hP₂.coeFn_toLp,
          hadd.coeFn_toLp] with x ha h1 h2 h3
        rw [ha, Pi.add_apply, h1, h2, h3, Polynomial.eval_add])⟩
    · rintro r _ _ ⟨P, hP, rfl⟩
      have hsm : MemLp (fun x : ℝ ↦ (Polynomial.C r * P).eval x) 2 ρ :=
        (hP.const_smul r).ae_eq (Eventually.of_forall fun x ↦ by simp)
      exact ⟨Polynomial.C r * P, hsm, Lp.ext (by
        filter_upwards [Lp.coeFn_smul r (hP.toLp _), hP.coeFn_toLp, hsm.coeFn_toLp]
          with x hs h1 h2; rw [hs, Pi.smul_apply, smul_eq_mul, h1, h2, Polynomial.eval_mul,
            Polynomial.eval_C])⟩
  obtain ⟨q, hqS, hqdist⟩ := Metric.mem_closure_iff.mp hf_cl (Real.sqrt ε) (Real.sqrt_pos.mpr hε)
  obtain ⟨P, hP, rfl⟩ := hmem_S q hqS
  refine ⟨P, ?_⟩
  have hsub : MemLp (fun x : ℝ ↦ f x - P.eval x) 2 ρ := hf.sub hP
  have hsq := pow_lt_pow_left₀ (by simpa [dist_eq_norm] using hqdist) (norm_nonneg _)
    (by norm_num : 2 ≠ 0)
  rw [Real.sq_sqrt hε.le, show hf.toLp f - hP.toLp _ = hsub.toLp (fun x ↦ f x - P.eval x) by
    apply Lp.ext
    filter_upwards [Lp.coeFn_sub (hf.toLp f) (hP.toLp (fun x ↦ P.eval x)), hf.coeFn_toLp,
      hP.coeFn_toLp, hsub.coeFn_toLp] with x hs h1 h2 h3
    rw [hs, Pi.sub_apply, h1, h2, h3], lp2_norm_sq hsub] at hsq
  exact hsq

private lemma exists_sq_add_sq_of_nonneg_poly :
    ∀ n : ℕ, ∀ R : Polynomial ℝ, R.natDegree ≤ n → (∀ x : ℝ, 0 ≤ R.eval x) →
      ∃ U V : Polynomial ℝ, R = U ^ 2 + V ^ 2 := by
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro R hdeg hR
    by_cases hR0 : R = 0
    · exact ⟨0, 0, by simp [hR0]⟩
    by_cases hd0 : R.natDegree = 0
    · rw [Polynomial.eq_C_of_natDegree_eq_zero hd0]
      refine ⟨Polynomial.C (Real.sqrt (R.coeff 0)), 0, ?_⟩
      have hc0 : 0 ≤ R.coeff 0 := by
        have h0 := hR 0; rwa [Polynomial.eq_C_of_natDegree_eq_zero hd0, Polynomial.eval_C] at h0
      simp [← map_pow, Real.sq_sqrt hc0]
    · have hRc_deg : 0 < (R.map (algebraMap ℝ ℂ)).degree := by
        rw [Polynomial.degree_eq_natDegree (Polynomial.map_ne_zero hR0),
          Polynomial.natDegree_map_eq_of_injective (algebraMap ℝ ℂ).injective]
        exact_mod_cast Nat.pos_of_ne_zero hd0
      obtain ⟨z, hz⟩ := Complex.exists_root hRc_deg
      by_cases hzim : z.im = 0
      · let r : ℝ := z.re
        have hzr : z = algebraMap ℝ ℂ r := Complex.ext rfl (by simp [hzim])
        have hr_root : R.IsRoot r := by
          apply Complex.ofReal_injective
          have h1 : Polynomial.eval₂ (algebraMap ℝ ℂ) (algebraMap ℝ ℂ r) R =
              algebraMap ℝ ℂ (R.eval r) := by
            rw [Polynomial.eval, Polynomial.hom_eval₂]; rfl
          rw [Polynomial.IsRoot, Polynomial.eval_map, hzr, h1] at hz
          simpa [Polynomial.IsRoot] using hz
        obtain ⟨Q₁, hQ₁⟩ := Polynomial.dvd_iff_isRoot.mpr hr_root
        have hQ₁_root : Q₁.IsRoot r := by
          by_contra hne
          let s : ℝ := if Q₁.eval r < 0 then 1 else -1
          have hs_neg : s * Q₁.eval r < 0 := by
            dsimp only [s]; split_ifs with h
            · linarith
            · have hpos : 0 < Q₁.eval r := lt_of_le_of_ne (not_lt.mp h) (Ne.symm hne)
              linarith
          have hcont : Continuous fun x : ℝ ↦ s * Q₁.eval x :=
            continuous_const.mul (Polynomial.continuous Q₁)
          obtain ⟨δ, hδ, hδ_lt⟩ := Metric.continuousAt_iff.mp hcont.continuousAt
            (-(s * Q₁.eval r)) (neg_pos.mpr hs_neg)
          let x : ℝ := r + s * (δ / 2)
          have hdist : dist x r < δ := by
            rw [Real.dist_eq, show x - r = s * (δ / 2) by ring, abs_mul,
              show |s| = 1 by dsimp only [s]; split_ifs <;> norm_num, one_mul,
              abs_of_pos (half_pos hδ)]
            linarith
          have hval : s * Q₁.eval x < 0 := by
            have := hδ_lt hdist; rw [Real.dist_eq] at this; linarith [(abs_lt.mp this).2]
          have hRx : R.eval x = (δ / 2) * (s * Q₁.eval x) := by
            rw [hQ₁]; simp [x]; ring
          linarith [hR x, mul_neg_of_pos_of_neg (half_pos hδ) hval]
        obtain ⟨Q, hQ⟩ := Polynomial.dvd_iff_isRoot.mpr hQ₁_root
        have hRQ : R = (Polynomial.X - Polynomial.C r) ^ 2 * Q := by
          rw [hQ₁, hQ, sq, mul_assoc]
        have hQ0 : Q ≠ 0 := fun h ↦ hR0 (by simp [hRQ, h])
        have hQ_nn : ∀ x : ℝ, 0 ≤ Q.eval x := fun x ↦ by
          by_cases hxr : x = r
          · subst hxr
            have ht := (Polynomial.continuous Q).continuousAt.tendsto.comp
              (show Tendsto (fun k : ℕ ↦ r + ((k : ℝ) + 1)⁻¹) atTop (𝓝 r) by
                simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_add r)
            exact ge_of_tendsto ht (Eventually.of_forall fun k ↦ by
              have hne : r + ((k : ℝ) + 1)⁻¹ - r ≠ 0 := by
                simp only [add_sub_cancel_left, ne_eq, inv_eq_zero]; positivity
              have h1 : 0 ≤ (r + ((k : ℝ) + 1)⁻¹ - r) ^ 2 * Q.eval (r + ((k : ℝ) + 1)⁻¹) := by
                simpa [hRQ] using hR (r + ((k : ℝ) + 1)⁻¹)
              exact nonneg_of_mul_nonneg_right h1 (sq_pos_of_ne_zero hne))
          · exact nonneg_of_mul_nonneg_right (by simpa [hRQ] using hR x)
              (sq_pos_of_ne_zero (sub_ne_zero.mpr hxr))
        have hQ_deg : Q.natDegree < n := by
          have hmon : ((Polynomial.X - Polynomial.C r) ^ 2).Monic :=
            (Polynomial.monic_X_sub_C r).pow 2
          have h1 : R.natDegree = 2 + Q.natDegree := by
            rw [hRQ, hmon.natDegree_mul' hQ0, Polynomial.natDegree_pow,
              Polynomial.natDegree_X_sub_C]
          omega
        obtain ⟨U, V, rfl⟩ := ih Q.natDegree hQ_deg Q le_rfl hQ_nn
        exact ⟨(Polynomial.X - Polynomial.C r) * U, (Polynomial.X - Polynomial.C r) * V, by
          rw [hRQ]; ring⟩
      · let q : Polynomial ℝ := (Polynomial.X - Polynomial.C z.re) ^ 2 + Polynomial.C (z.im ^ 2)
        have hq_map : q.map (algebraMap ℝ ℂ) =
            (Polynomial.X - Polynomial.C z) * (Polynomial.X - Polynomial.C (starRingEnd ℂ z)) := by
          have h1 : algebraMap ℝ ℂ (2 * z.re) = z + starRingEnd ℂ z := by
            apply Complex.ext <;> simp [two_mul]
          have h2 : algebraMap ℝ ℂ (z.re ^ 2 + z.im ^ 2) = z * starRingEnd ℂ z := by
            apply Complex.ext <;> simp [sq]; ring
          have hq_exp : q = Polynomial.X ^ 2 - Polynomial.C (2 * z.re) * Polynomial.X +
              Polynomial.C (z.re ^ 2 + z.im ^ 2) := by
            dsimp only [q]; simp only [map_add, map_mul, map_pow, map_ofNat]; ring
          rw [hq_exp, Polynomial.map_add, Polynomial.map_sub, Polynomial.map_pow,
            Polynomial.map_mul, Polynomial.map_X, Polynomial.map_C, Polynomial.map_C, h1, h2,
            map_add, map_mul]
          ring
        have hq_mon : q.Monic := by
          rw [← Polynomial.monic_map_iff (f := algebraMap ℝ ℂ), hq_map]
          exact (Polynomial.monic_X_sub_C z).mul (Polynomial.monic_X_sub_C _)
        have hq_deg : q.natDegree = 2 := by
          rw [← Polynomial.natDegree_map_eq_of_injective (algebraMap ℝ ℂ).injective, hq_map,
            (Polynomial.monic_X_sub_C z).natDegree_mul (Polynomial.monic_X_sub_C _),
            Polynomial.natDegree_X_sub_C, Polynomial.natDegree_X_sub_C]
        have hz_conj : (R.map (algebraMap ℝ ℂ)).IsRoot (starRingEnd ℂ z) := by
          rw [Polynomial.IsRoot, Polynomial.eval_map]
          have h1 : Polynomial.eval₂ (algebraMap ℝ ℂ) (starRingEnd ℂ z) R =
              starRingEnd ℂ (Polynomial.eval₂ (algebraMap ℝ ℂ) z R) := by
            rw [Polynomial.hom_eval₂]; congr 1; ext r; simp
          rw [h1, show Polynomial.eval₂ (algebraMap ℝ ℂ) z R = 0 by
            simpa [Polynomial.IsRoot, Polynomial.eval_map] using hz, map_zero]
        have hdvd_c : q.map (algebraMap ℝ ℂ) ∣ R.map (algebraMap ℝ ℂ) := by
          obtain ⟨S, hS⟩ := Polynomial.dvd_iff_isRoot.mpr hz
          have hS_root : S.IsRoot (starRingEnd ℂ z) := by
            have h0 : (starRingEnd ℂ z - z) * S.eval (starRingEnd ℂ z) = 0 := by
              simpa [hS, Polynomial.IsRoot] using hz_conj
            have hne : starRingEnd ℂ z - z ≠ 0 := by
              intro heq; apply hzim
              have := congr_arg Complex.im (sub_eq_zero.mp heq); simp at this; linarith
            exact (mul_eq_zero.mp h0).resolve_left hne
          obtain ⟨T, hT⟩ := Polynomial.dvd_iff_isRoot.mpr hS_root
          exact ⟨T, by rw [hS, hT, hq_map, mul_assoc]⟩
        have hdvd : q ∣ R := by
          rw [← Polynomial.modByMonic_eq_zero_iff_dvd hq_mon]
          apply Polynomial.map_injective (algebraMap ℝ ℂ) (algebraMap ℝ ℂ).injective
          rw [Polynomial.map_modByMonic _ hq_mon, Polynomial.map_zero,
            Polynomial.modByMonic_eq_zero_iff_dvd (hq_mon.map _)]
          exact hdvd_c
        obtain ⟨Q, hRQ⟩ := hdvd
        have hQ0 : Q ≠ 0 := fun h ↦ hR0 (by simp [hRQ, h])
        have hQ_nn : ∀ x : ℝ, 0 ≤ Q.eval x := fun x ↦
          nonneg_of_mul_nonneg_right (by simpa [hRQ] using hR x)
            (by dsimp only [q]
                simp only [Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_sub,
                  Polynomial.eval_X, Polynomial.eval_C]
                positivity)
        have hQ_deg : Q.natDegree < n := by
          have h1 : R.natDegree = 2 + Q.natDegree := by
            rw [hRQ, hq_mon.natDegree_mul' hQ0, hq_deg]
          omega
        obtain ⟨U, V, rfl⟩ := ih Q.natDegree hQ_deg Q le_rfl hQ_nn
        exact ⟨(Polynomial.X - Polynomial.C z.re) * U - Polynomial.C z.im * V,
          (Polynomial.X - Polynomial.C z.re) * V + Polynomial.C z.im * U, by
            rw [hRQ]; dsimp only [q]; rw [map_pow]; ring⟩

private lemma carleman_withDensity_abs {ν : Measure ℝ}
    (hmom : ∀ n : ℕ, Integrable (fun x : ℝ ↦ x ^ n) ν)
    (hcarl4 : SatisfiesCarlemanSeries (fun n : ℕ ↦ (∫ x : ℝ, x ^ (4 * n) ∂ν) ^ ((1 : ℝ) / 4)))
    {v : ℝ → ℝ} (hv_meas : Measurable v) (hv_mem : MemLp v 2 ν) :
    let ρ : Measure ℝ := ν.withDensity fun x ↦ ENNReal.ofReal |v x|
    (∀ n : ℕ, Integrable (fun x : ℝ ↦ x ^ n) ρ) ∧
      SatisfiesCarlemanSeries (fun n : ℕ ↦ Real.sqrt (∫ x : ℝ, x ^ (2 * n) ∂ρ)) := by
  intro ρ
  have hv_abs_mem : MemLp (fun x ↦ |v x|) 2 ν :=
    (memLp_two_iff_integrable_sq
      (continuous_abs.measurable.comp hv_meas).aestronglyMeasurable).mpr
      (((memLp_two_iff_integrable_sq hv_meas.aestronglyMeasurable).mp hv_mem).congr
        (Eventually.of_forall fun x ↦ by simp [sq_abs]))
  let nv : ℝ := ‖hv_abs_mem.toLp (fun x ↦ |v x|)‖
  have hρ_mom : ∀ n : ℕ, Integrable (fun x : ℝ ↦ x ^ n) ρ ∧
      ∫ x : ℝ, x ^ (2 * n) ∂ρ ≤ (∫ x : ℝ, x ^ (4 * n) ∂ν) ^ ((1 : ℝ) / 2) * nv := fun n ↦ by
    have hxm : MemLp (fun x : ℝ ↦ x ^ n) 2 ν :=
      (memLp_two_iff_integrable_sq (continuous_pow n).aestronglyMeasurable).mpr
        ((hmom (2 * n)).congr (Eventually.of_forall fun x ↦ by
          dsimp only; rw [← pow_mul, mul_comm]))
    have hint_ρ : Integrable (fun x : ℝ ↦ x ^ n) ρ :=
      (integrable_withDensity_iff_integrable_smul'
        (continuous_abs.measurable.comp hv_meas).ennreal_ofReal
        (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)).mpr
        ((hv_abs_mem.integrable_mul hxm).congr (Eventually.of_forall fun x ↦ by
          simp [ENNReal.toReal_ofReal (abs_nonneg _)]))
    refine ⟨hint_ρ, ?_⟩
    dsimp only [ρ]
    rw [integral_withDensity_eq_integral_toReal_smul
      (by fun_prop : Measurable fun x ↦ ENNReal.ofReal |v x|)
      (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    have h2m : MemLp (fun x : ℝ ↦ x ^ (2 * n)) 2 ν :=
      (memLp_two_iff_integrable_sq (continuous_pow (2 * n)).aestronglyMeasurable).mpr
        ((hmom (4 * n)).congr (Eventually.of_forall fun x ↦ by
          dsimp only; rw [← pow_mul]; congr 1; omega))
    have hcs := real_inner_le_norm (h2m.toLp _) (hv_abs_mem.toLp _)
    have hin : ⟪h2m.toLp (fun x ↦ x ^ (2 * n)), hv_abs_mem.toLp (fun x ↦ |v x|)⟫ =
        ∫ x : ℝ, (ENNReal.ofReal |v x|).toReal • x ^ (2 * n) ∂ν := by
      rw [L2.inner_def]; refine integral_congr_ae ?_
      filter_upwards [h2m.coeFn_toLp, hv_abs_mem.coeFn_toLp] with x h1 h2
      rw [h1, h2, RCLike.inner_apply, conj_trivial, ENNReal.toReal_ofReal (abs_nonneg _),
        smul_eq_mul]
    have hn1 : ‖h2m.toLp (fun x ↦ x ^ (2 * n))‖ = (∫ x : ℝ, x ^ (4 * n) ∂ν) ^ ((1 : ℝ) / 2) := by
      rw [← Real.sqrt_sq (norm_nonneg _), lp2_norm_sq, Real.sqrt_eq_rpow]
      congr 2; ext x; rw [← pow_mul]; congr 1; omega
    rwa [hin, hn1] at hcs
  refine ⟨fun n ↦ (hρ_mom n).1, ?_⟩
  by_cases hpos : ∀ n : ℕ, 0 < Real.sqrt (∫ x : ℝ, x ^ (2 * (n + 1)) ∂ρ)
  · rw [satisfiesCarlemanSeries_iff_not_summable hpos]
    have hnv_pos : 0 < nv := by
      by_contra h0; push Not at h0
      have hnv0 : nv = 0 := le_antisymm h0 (norm_nonneg _)
      have h := (hρ_mom 1).2; rw [hnv0, mul_zero] at h
      exact (hpos 0).not_ge (Real.sqrt_eq_zero_of_nonpos h ▸ le_rfl)
    have hK4_pos : ∀ n : ℕ, 0 < (∫ x : ℝ, x ^ (4 * (n + 1)) ∂ν) ^ ((1 : ℝ) / 4) := fun n ↦ by
      by_contra h0; push Not at h0
      have hnn : 0 ≤ ∫ x : ℝ, x ^ (4 * (n + 1)) ∂ν := integral_nonneg fun x ↦ by
        rw [show 4 * (n + 1) = 2 * (2 * (n + 1)) by omega, pow_mul]; positivity
      have heq0 : ∫ x : ℝ, x ^ (4 * (n + 1)) ∂ν = 0 := by
        have := Real.rpow_eq_zero hnn (by norm_num : (1 : ℝ) / 4 ≠ 0)
        exact this.mp (le_antisymm h0 (Real.rpow_nonneg hnn _))
      have h := (hρ_mom (n + 1)).2; rw [heq0, Real.zero_rpow (by norm_num), zero_mul] at h
      exact (hpos n).not_ge (Real.sqrt_eq_zero_of_nonpos h ▸ le_rfl)
    rw [satisfiesCarlemanSeries_iff_not_summable hK4_pos] at hcarl4
    intro hsum; refine hcarl4 ((hsum.mul_left (max (Real.sqrt nv) 1)).of_nonneg_of_le
      (fun _ ↦ Real.rpow_nonneg (hK4_pos _).le _) fun n ↦ ?_)
    have hnn : 0 ≤ ∫ x : ℝ, x ^ (4 * (n + 1)) ∂ν := integral_nonneg fun x ↦ by
      rw [show 4 * (n + 1) = 2 * (2 * (n + 1)) by omega, pow_mul]; positivity
    have hle_sqrt : Real.sqrt (∫ x : ℝ, x ^ (2 * (n + 1)) ∂ρ) ≤
        Real.sqrt nv * (∫ x : ℝ, x ^ (4 * (n + 1)) ∂ν) ^ ((1 : ℝ) / 4) := by
      have h1 := Real.sqrt_le_sqrt (hρ_mom (n + 1)).2
      rw [Real.sqrt_mul (Real.rpow_nonneg hnn _), mul_comm _ (Real.sqrt nv),
        Real.sqrt_eq_rpow ((∫ x : ℝ, x ^ (4 * (n + 1)) ∂ν) ^ ((1 : ℝ) / 2)),
        ← Real.rpow_mul hnn, show (1 : ℝ) / 2 * (1 / 2) = 1 / 4 by norm_num] at h1
      exact h1
    have h2 := Real.rpow_le_rpow_of_nonpos (hpos n) hle_sqrt
      (div_nonpos_of_nonpos_of_nonneg (by norm_num) (by positivity) :
        -(1 : ℝ) / ((n : ℝ) + 1) ≤ 0)
    rw [Real.mul_rpow (Real.sqrt_nonneg _) (hK4_pos n).le] at h2
    have hsw : 0 < Real.sqrt nv := Real.sqrt_pos.mpr hnv_pos
    have h3 := mul_le_mul_of_nonneg_left h2 (Real.rpow_nonneg hsw.le ((1 : ℝ) / ((n : ℝ) + 1)))
    rw [← mul_assoc, ← Real.rpow_add hsw, show (1 : ℝ) / ((n : ℝ) + 1) +
      -(1 : ℝ) / ((n : ℝ) + 1) = 0 by ring, Real.rpow_zero, one_mul] at h3
    refine h3.trans (mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (hpos n).le _))
    by_cases h1 : 1 ≤ Real.sqrt nv
    · exact (Real.rpow_le_rpow_of_exponent_le h1 (div_le_one_of_le₀
        (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by positivity))).trans
          (by rw [Real.rpow_one]; exact le_max_left _ _)
    · push Not at h1
      exact (Real.rpow_le_one hsw.le h1.le (by positivity)).trans (le_max_right _ _)
  · push Not at hpos; exact satisfiesCarlemanSeries_of_exists_nonpos hpos

private lemma ae_nonneg_of_poly_sq_integral_nonneg {ν : Measure ℝ} [IsFiniteMeasure ν]
    (hpoly_mem : ∀ P : Polynomial ℝ, MemLp (fun x : ℝ ↦ P.eval x) 2 ν)
    {v : ℝ → ℝ} (hv_meas : Measurable v) (hv_mem : MemLp v 2 ν)
    (hv_sq_nn : ∀ P : Polynomial ℝ, 0 ≤ ∫ x : ℝ, P.eval x ^ 2 * v x ∂ν)
    (hρ_mom : ∀ n : ℕ, Integrable (fun x : ℝ ↦ x ^ n)
      (ν.withDensity fun x ↦ ENNReal.ofReal |v x|))
    (hcarl_ρ : SatisfiesCarlemanSeries (fun n : ℕ ↦ Real.sqrt
      (∫ x : ℝ, x ^ (2 * n) ∂(ν.withDensity fun x ↦ ENNReal.ofReal |v x|)))) :
    ∀ᵐ x ∂ν, 0 ≤ v x := by
  let ρ : Measure ℝ := ν.withDensity fun x ↦ ENNReal.ofReal |v x|
  have : IsFiniteMeasure ρ := isFiniteMeasure_withDensity_ofReal
    ((hv_mem.integrable one_le_two).norm).2
  let sNeg : Set ℝ := {x | v x < 0}
  have hsNeg : MeasurableSet sNeg := measurableSet_lt hv_meas measurable_const
  let g : ℝ → ℝ := sNeg.indicator (fun _ ↦ (1 : ℝ))
  have hg_mem : MemLp g 2 ρ := MemLp.of_bound
    ((measurable_const.indicator hsNeg).aestronglyMeasurable) 1 (Eventually.of_forall fun x ↦ by
      dsimp only [g]; by_cases hx : x ∈ sNeg <;> simp [hx])
  have hP_ex : ∀ k : ℕ, ∃ P : Polynomial ℝ,
      ∫ x : ℝ, (g x - P.eval x) ^ 2 ∂ρ < ((k : ℝ) + 1)⁻¹ := fun k ↦
    lp2_poly_dense_of_carleman hρ_mom hcarl_ρ hg_mem (by positivity)
  choose P hP using hP_ex
  have hρ_poly_int : ∀ Q : Polynomial ℝ, Integrable (fun x : ℝ ↦ Q.eval x) ρ := fun Q ↦ by
    induction Q using Polynomial.induction_on' with
    | add p q ihp ihq => exact (ihp.add ihq).congr (Eventually.of_forall fun x ↦ by simp)
    | monomial n a =>
      exact ((hρ_mom n).const_mul a).congr (Eventually.of_forall fun x ↦ by
        simp [Polynomial.eval_monomial])
  have hv_neg_ge0 : 0 ≤ ∫ x : ℝ, g x ^ 2 * v x ∂ν := by
    have ht0 : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    let B : ℝ := Real.sqrt (2 + 8 * ∫ x : ℝ, g x ^ 2 ∂ρ)
    have hB_tend : Tendsto (fun k : ℕ ↦ Real.sqrt (((k : ℝ) + 1)⁻¹) * B) atTop (𝓝 0) := by
      simpa using ht0.sqrt.mul_const B
    have hdiff_tend : Tendsto (fun k : ℕ ↦ ∫ x : ℝ, (P k).eval x ^ 2 * v x ∂ν) atTop
        (𝓝 (∫ x : ℝ, g x ^ 2 * v x ∂ν)) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) hB_tend
      have hP_m : MemLp (fun x ↦ (P k).eval x) 2 ρ :=
        (memLp_two_iff_integrable_sq (Polynomial.continuous _).aestronglyMeasurable).mpr
          ((hρ_poly_int (P k ^ 2)).congr (Eventually.of_forall fun x ↦ by simp))
      have hd_m : MemLp (fun x ↦ |(P k).eval x - g x|) 2 ρ := (hP_m.sub hg_mem).norm
      have hs_m : MemLp (fun x ↦ |(P k).eval x + g x|) 2 ρ := (hP_m.add hg_mem).norm
      have hPv_int : Integrable (fun x ↦ (P k).eval x ^ 2 * v x) ν :=
        ((hpoly_mem (P k ^ 2)).integrable_mul hv_mem).congr
          (Eventually.of_forall fun x ↦ by simp)
      have hgv_int : Integrable (fun x ↦ g x ^ 2 * v x) ν :=
        (hv_mem.integrable one_le_two).norm.mono'
          (((measurable_const.indicator hsNeg).pow_const 2).mul hv_meas).aestronglyMeasurable
          (Eventually.of_forall fun x ↦ by
            dsimp only [g]; by_cases hx : v x < 0 <;> simp [sNeg, hx])
      have hsub_eq : (∫ x, (P k).eval x ^ 2 * v x ∂ν) - (∫ x, g x ^ 2 * v x ∂ν) =
          ∫ x, ((P k).eval x ^ 2 - g x ^ 2) * v x ∂ν := by
        rw [← integral_sub hPv_int hgv_int]; congr 1; ext x; ring
      have hstep1 : ‖(∫ x, (P k).eval x ^ 2 * v x ∂ν) - (∫ x, g x ^ 2 * v x ∂ν)‖ ≤
          ∫ x, |(P k).eval x - g x| * |(P k).eval x + g x| ∂ρ := by
        dsimp only [ρ]
        rw [hsub_eq, Real.norm_eq_abs, integral_withDensity_eq_integral_toReal_smul
          (by fun_prop : Measurable fun x ↦ ENNReal.ofReal |v x|)
          (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
        refine (abs_integral_le_integral_abs).trans_eq (integral_congr_ae (Eventually.of_forall
          fun x ↦ ?_))
        dsimp only
        rw [ENNReal.toReal_ofReal (abs_nonneg _), smul_eq_mul, abs_mul,
          show (P k).eval x ^ 2 - g x ^ 2 = ((P k).eval x - g x) * ((P k).eval x + g x) by ring,
          abs_mul, mul_comm _ |v x|]
      have hcs : ∫ x, |(P k).eval x - g x| * |(P k).eval x + g x| ∂ρ ≤
          ‖hd_m.toLp _‖ * ‖hs_m.toLp _‖ := by
        have hin := real_inner_le_norm (hd_m.toLp (fun x ↦ |(P k).eval x - g x|))
          (hs_m.toLp (fun x ↦ |(P k).eval x + g x|))
        rw [L2.inner_def] at hin
        refine (integral_congr_ae ?_).trans_le hin
        filter_upwards [hd_m.coeFn_toLp, hs_m.coeFn_toLp] with x h1 h2
        rw [h1, h2, RCLike.inner_apply, conj_trivial, mul_comm]
      have hnd : ‖hd_m.toLp (fun x ↦ |(P k).eval x - g x|)‖ ≤ Real.sqrt (((k : ℝ) + 1)⁻¹) := by
        rw [← Real.sqrt_sq (norm_nonneg _), lp2_norm_sq]
        refine Real.sqrt_le_sqrt (le_of_lt ?_)
        simpa [sq_abs, sub_sq] using by
          convert hP k using 2; ext x; ring
      have hns : ‖hs_m.toLp (fun x ↦ |(P k).eval x + g x|)‖ ≤ B := by
        rw [← Real.sqrt_sq (norm_nonneg _), lp2_norm_sq]
        refine Real.sqrt_le_sqrt ?_
        have hsub_int : Integrable (fun x ↦ (g x - (P k).eval x) ^ 2) ρ :=
          (memLp_two_iff_integrable_sq
            (hg_mem.sub hP_m).aestronglyMeasurable).mp (hg_mem.sub hP_m)
        have hg2_int : Integrable (fun x ↦ g x ^ 2) ρ :=
          (memLp_two_iff_integrable_sq hg_mem.aestronglyMeasurable).mp hg_mem
        have h1 : ∫ x, |(P k).eval x + g x| ^ 2 ∂ρ ≤
            ∫ x, (2 * (g x - (P k).eval x) ^ 2 + 8 * g x ^ 2) ∂ρ :=
          integral_mono ((memLp_two_iff_integrable_sq hs_m.aestronglyMeasurable).mp hs_m)
            ((hsub_int.const_mul 2).add (hg2_int.const_mul 8))
            fun x ↦ by rw [sq_abs]; nlinarith [sq_nonneg ((P k).eval x - 3 * g x)]
        rw [integral_add (hsub_int.const_mul 2) (hg2_int.const_mul 8),
          integral_const_mul, integral_const_mul] at h1
        have hinv : ((k : ℝ) + 1)⁻¹ ≤ 1 :=
          inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) k])
        linarith [hP k]
      exact hstep1.trans (hcs.trans (mul_le_mul hnd hns (norm_nonneg _) (Real.sqrt_nonneg _)))
    exact ge_of_tendsto hdiff_tend (Eventually.of_forall fun k ↦ hv_sq_nn (P k))
  have hneg_zero : ∫ x : ℝ, (-g x ^ 2 * v x) ∂ν = 0 := by
    have h1 : 0 ≤ ∫ x : ℝ, (-g x ^ 2 * v x) ∂ν := integral_nonneg fun x ↦ by
      dsimp only [g]; by_cases hx : v x < 0
      · simp [sNeg, hx]; linarith
      · simp [sNeg, hx]
    have h2 : ∫ x : ℝ, (-g x ^ 2 * v x) ∂ν = -(∫ x : ℝ, g x ^ 2 * v x ∂ν) := by
      rw [← integral_neg]; congr 1; ext x; ring
    linarith
  have hneg_int : Integrable (fun x : ℝ ↦ -g x ^ 2 * v x) ν :=
    (hv_mem.integrable one_le_two).norm.mono'
      (((measurable_const.indicator hsNeg).pow_const 2).neg.mul hv_meas).aestronglyMeasurable
      (Eventually.of_forall fun x ↦ by
        dsimp only [g]; by_cases hx : v x < 0 <;> simp [sNeg, hx])
  have hae := (integral_eq_zero_iff_of_nonneg (fun x ↦ by
    dsimp only [g]; by_cases hx : v x < 0 <;> simp [sNeg, hx]; linarith) hneg_int).mp hneg_zero
  filter_upwards [hae] with x hx
  by_contra hlt; push Not at hlt
  simp [g, sNeg, hlt] at hx; linarith

private lemma exists_sq_add_sq_approx_Lp2 {ν : Measure ℝ} [IsFiniteMeasure ν]
    (hmom : ∀ n : ℕ, Integrable (fun x : ℝ ↦ x ^ n) ν)
    (hcarl4 : SatisfiesCarlemanSeries (fun n : ℕ ↦ (∫ x : ℝ, x ^ (4 * n) ∂ν) ^ ((1 : ℝ) / 4)))
    {f : ℝ → ℝ} (hf : MemLp f 2 ν) (hf0 : ∀ x : ℝ, 0 ≤ f x) {ε : ℝ} (hε : 0 < ε) :
    ∃ U V : Polynomial ℝ, ∫ x : ℝ, (f x - (U.eval x ^ 2 + V.eval x ^ 2)) ^ 2 ∂ν < ε := by
  have hpoly_int : ∀ P : Polynomial ℝ, Integrable (fun x : ℝ ↦ P.eval x) ν := fun P ↦ by
    induction P using Polynomial.induction_on' with
    | add p q ihp ihq => exact (ihp.add ihq).congr (Eventually.of_forall fun x ↦ by simp)
    | monomial n a => exact ((hmom n).const_mul a).congr (Eventually.of_forall fun x ↦ by
        simp [Polynomial.eval_monomial])
  have hpoly_mem : ∀ P : Polynomial ℝ, MemLp (fun x : ℝ ↦ P.eval x) 2 ν := fun P ↦
    (memLp_two_iff_integrable_sq (Polynomial.continuous P).aestronglyMeasurable).mpr
      ((hpoly_int (P ^ 2)).congr (Eventually.of_forall fun x ↦ by simp))
  let C : Set (Lp ℝ 2 ν) :=
    {q | ∃ U V : Polynomial ℝ,
      q = (hpoly_mem (U ^ 2 + V ^ 2)).toLp (fun x ↦ (U ^ 2 + V ^ 2).eval x)}
  have hC0 : (0 : Lp ℝ 2 ν) ∈ C := ⟨0, 0, Lp.ext (by
    filter_upwards [Lp.coeFn_zero ℝ 2 ν, (hpoly_mem (0 ^ 2 + 0 ^ 2)).coeFn_toLp] with x h1 h2
    rw [h1, h2]; simp)⟩
  have hC_smul : ∀ (t : ℝ), 0 ≤ t → ∀ q ∈ C, t • q ∈ C := by
    rintro t ht _ ⟨U, V, rfl⟩
    refine ⟨Polynomial.C (Real.sqrt t) * U, Polynomial.C (Real.sqrt t) * V, Lp.ext ?_⟩
    filter_upwards [Lp.coeFn_smul t ((hpoly_mem (U ^ 2 + V ^ 2)).toLp _),
      (hpoly_mem _).coeFn_toLp, (hpoly_mem _).coeFn_toLp]
      with x h1 h2 h3
    rw [h1, Pi.smul_apply, smul_eq_mul, h2, h3]; simp [mul_pow, Real.sq_sqrt ht]; ring
  have hC_conv : Convex ℝ C := by
    rintro _ ⟨U₁, V₁, rfl⟩ _ ⟨U₂, V₂, rfl⟩ a b ha hb _
    let R : Polynomial ℝ := Polynomial.C a * (U₁ ^ 2 + V₁ ^ 2) + Polynomial.C b * (U₂ ^ 2 + V₂ ^ 2)
    have hR0 : ∀ x : ℝ, 0 ≤ R.eval x := fun x ↦ by
      dsimp only [R]
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow]
      positivity
    obtain ⟨U, V, hUV⟩ := exists_sq_add_sq_of_nonneg_poly R.natDegree R le_rfl hR0
    refine ⟨U, V, Lp.ext ?_⟩
    filter_upwards [Lp.coeFn_add (a • (hpoly_mem _).toLp _) (b • (hpoly_mem _).toLp _),
      Lp.coeFn_smul a ((hpoly_mem (U₁ ^ 2 + V₁ ^ 2)).toLp _),
      Lp.coeFn_smul b ((hpoly_mem (U₂ ^ 2 + V₂ ^ 2)).toLp _),
      (hpoly_mem _).coeFn_toLp, (hpoly_mem _).coeFn_toLp, (hpoly_mem _).coeFn_toLp]
      with x hadd hs1 hs2 h1 h2 h3
    rw [hadd, Pi.add_apply, hs1, hs2, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
      h1, h2, h3, ← hUV]; simp [R]
  have hf_cl : hf.toLp f ∈ closure C := by
    by_contra hnot
    obtain ⟨Λ, u, hΛ_lt, hu_lt⟩ :=
      geometric_hahn_banach_closed_point hC_conv.closure isClosed_closure hnot
    let w : Lp ℝ 2 ν := (InnerProductSpace.toDual ℝ (Lp ℝ 2 ν)).symm Λ
    have hw_Λ : ∀ y : Lp ℝ 2 ν, ⟪w, y⟫ = Λ y := fun _ ↦ InnerProductSpace.toDual_symm_apply
    have hC_le0 : ∀ q ∈ C, ⟪w, q⟫ ≤ 0 := fun q hq ↦ by
      by_contra hpos; push Not at hpos
      have h1 := hΛ_lt (((max u 0 + 1) / Λ q) • q)
        (subset_closure (hC_smul _ (by rw [← hw_Λ]; positivity) q hq))
      rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ (by rw [← hw_Λ]; exact hpos.ne')] at h1
      linarith [le_max_left u 0]
    let v : ℝ → ℝ := fun x ↦ -((Lp.aestronglyMeasurable w).mk (w : ℝ → ℝ) x)
    have hv_meas : Measurable v := (Lp.aestronglyMeasurable w).stronglyMeasurable_mk.measurable.neg
    have hvw : (fun x ↦ -(w : ℝ → ℝ) x) =ᵐ[ν] v :=
      (Lp.aestronglyMeasurable w).ae_eq_mk.mono fun x hx ↦ by simp [v, hx]
    have hv_mem : MemLp v 2 ν := ((Lp.memLp w).neg).ae_eq hvw
    have hv_sq_nn : ∀ P : Polynomial ℝ, 0 ≤ ∫ x : ℝ, P.eval x ^ 2 * v x ∂ν := fun P ↦ by
      have h1 := hC_le0 _ ⟨P, 0, rfl⟩
      rw [L2.inner_def] at h1
      have heq : ∫ x : ℝ, P.eval x ^ 2 * v x ∂ν = -∫ a : ℝ, ⟪(w : ℝ → ℝ) a,
          ((hpoly_mem (P ^ 2 + 0 ^ 2)).toLp _ : ℝ → ℝ) a⟫ ∂ν := by
        rw [← integral_neg]; refine integral_congr_ae ?_
        filter_upwards [hvw, (hpoly_mem (P ^ 2 + 0 ^ 2)).coeFn_toLp] with x h1 h2
        rw [← h1, h2, RCLike.inner_apply, conj_trivial]; simp
      linarith
    have hfv_neg : ∫ x : ℝ, f x * v x ∂ν < 0 := by
      have h0u := hΛ_lt 0 (subset_closure hC0)
      rw [map_zero] at h0u
      have h1 : 0 < ⟪w, hf.toLp f⟫ := by rw [hw_Λ]; linarith
      rw [L2.inner_def] at h1
      have heq : ∫ x : ℝ, f x * v x ∂ν =
          -∫ a : ℝ, ⟪(w : ℝ → ℝ) a, (hf.toLp f : ℝ → ℝ) a⟫ ∂ν := by
        rw [← integral_neg]; refine integral_congr_ae ?_
        filter_upwards [hvw, hf.coeFn_toLp] with x h1 h2
        rw [← h1, h2, RCLike.inner_apply, conj_trivial]; ring
      linarith
    obtain ⟨hρ_mom, hcarl_ρ⟩ := carleman_withDensity_abs hmom hcarl4 hv_meas hv_mem
    have hv_ae_nn := ae_nonneg_of_poly_sq_integral_nonneg hpoly_mem hv_meas hv_mem hv_sq_nn
      hρ_mom hcarl_ρ
    have hfv_ge0 : 0 ≤ ∫ x : ℝ, f x * v x ∂ν :=
      integral_nonneg_of_ae (hv_ae_nn.mono fun x hx ↦ mul_nonneg (hf0 x) hx)
    linarith
  obtain ⟨q, ⟨U, V, rfl⟩, hqdist⟩ :=
    Metric.mem_closure_iff.mp hf_cl (Real.sqrt ε) (Real.sqrt_pos.mpr hε)
  refine ⟨U, V, ?_⟩
  have hsub : MemLp (fun x : ℝ ↦ f x - (U.eval x ^ 2 + V.eval x ^ 2)) 2 ν :=
    (hf.sub (hpoly_mem (U ^ 2 + V ^ 2))).ae_eq (Eventually.of_forall fun x ↦ by simp)
  have hnorm_lt : ‖hf.toLp f - (hpoly_mem (U ^ 2 + V ^ 2)).toLp _‖ < Real.sqrt ε := by
    rwa [dist_eq_norm] at hqdist
  have hsq := pow_lt_pow_left₀ hnorm_lt (norm_nonneg _) (by norm_num : 2 ≠ 0)
  rw [Real.sq_sqrt hε.le, show hf.toLp f - (hpoly_mem (U ^ 2 + V ^ 2)).toLp _ = hsub.toLp _ by
    apply Lp.ext
    filter_upwards [Lp.coeFn_sub (hf.toLp f) ((hpoly_mem (U ^ 2 + V ^ 2)).toLp _),
      hf.coeFn_toLp, (hpoly_mem (U ^ 2 + V ^ 2)).coeFn_toLp, hsub.coeFn_toLp] with x hs h1 h2 h3
    rw [hs, Pi.sub_apply, h1, h2, h3]; simp, lp2_norm_sq hsub] at hsq
  exact hsq

end PolynomialLp2Density

/-! ### Section 2: Complex Tensor Norm-Square and $(1 + b^2)$-Multiplier Approximation -/

section ComplexInvMultiplier

open MeasureTheory
open scoped ENNReal TensorProduct

section ComplexTensorAPI

variable {A : Type*} [CommRing A] [Algebra ℝ A]

/-- Real part projection $\mathbb{C} \otimes_{\mathbb{R}} A \to_{\mathbb{R}} A$, sending
$z \otimes a \mapsto (\mathrm{Re}\, z) \cdot a$. -/
noncomputable def complexTensorRe : ℂ ⊗[ℝ] A →ₗ[ℝ] A :=
  TensorProduct.lift ((LinearMap.lsmul ℝ A).comp Complex.reLm)

/-- Imaginary part projection $\mathbb{C} \otimes_{\mathbb{R}} A \to_{\mathbb{R}} A$, sending
$z \otimes a \mapsto (\mathrm{Im}\, z) \cdot a$. -/
noncomputable def complexTensorIm : ℂ ⊗[ℝ] A →ₗ[ℝ] A :=
  TensorProduct.lift ((LinearMap.lsmul ℝ A).comp Complex.imLm)

/-- Complex conjugation $\mathbb{R}$-algebra endomorphism on $\mathbb{C} \otimes_{\mathbb{R}} A$,
sending $z \otimes a \mapsto \overline{z} \otimes a$. -/
noncomputable def complexTensorConj : (ℂ ⊗[ℝ] A) →ₐ[ℝ] (ℂ ⊗[ℝ] A) :=
  Algebra.TensorProduct.map Complex.conjAe.toAlgHom (AlgHom.id ℝ A)

/-- Squared modulus $c \mapsto (\mathrm{Re}\, c)^2 + (\mathrm{Im}\, c)^2 \in A$ for
$c \in \mathbb{C} \otimes_{\mathbb{R}} A$, representing $c \overline{c}$ inside $A$. -/
noncomputable def complexTensorNormSq (c : ℂ ⊗[ℝ] A) : A :=
  complexTensorRe c ^ 2 + complexTensorIm c ^ 2

@[simp, grind =]
lemma complexTensorRe_tmul (z : ℂ) (a : A) :
    complexTensorRe (z ⊗ₜ[ℝ] a) = z.re • a := rfl

@[simp, grind =]
lemma complexTensorIm_tmul (z : ℂ) (a : A) :
    complexTensorIm (z ⊗ₜ[ℝ] a) = z.im • a := rfl

/-- Definitional unfolding of `ProbabilityTheory.complexTensorNormSq`. -/
lemma complexTensorNormSq_def (c : ℂ ⊗[ℝ] A) :
    complexTensorNormSq c = complexTensorRe c ^ 2 + complexTensorIm c ^ 2 := rfl

@[simp, grind =]
lemma complexTensorNormSq_one_tmul_add_I_tmul (x y : A) :
    complexTensorNormSq ((1 : ℂ) ⊗ₜ[ℝ] x + Complex.I ⊗ₜ[ℝ] y) = x ^ 2 + y ^ 2 := by
  simp [complexTensorNormSq_def]

lemma complexTensorNormSq_tmul (z : ℂ) (a : A) :
    complexTensorNormSq (z ⊗ₜ[ℝ] a) = Complex.normSq z • a ^ 2 := by
  rw [complexTensorNormSq_def, complexTensorRe_tmul, complexTensorIm_tmul,
    smul_pow, smul_pow, ← add_smul, Complex.normSq_apply, sq, sq]

lemma eq_one_tmul_re_add_I_tmul_im (c : ℂ ⊗[ℝ] A) :
    c = (1 : ℂ) ⊗ₜ[ℝ] complexTensorRe c + Complex.I ⊗ₜ[ℝ] complexTensorIm c := by
  induction c using TensorProduct.inductionOn with
  | tmul z a =>
    rw [complexTensorRe_tmul, complexTensorIm_tmul,
      ← TensorProduct.smul_tmul, ← TensorProduct.smul_tmul, ← TensorProduct.add_tmul]
    congr 1
    simp [Complex.real_smul]
  | add c₁ c₂ ih₁ ih₂ =>
    rw [map_add, map_add, TensorProduct.tmul_add, TensorProduct.tmul_add]
    nth_rw 1 [ih₁, ih₂]; abel

/-- In $\mathbb{C} \otimes_{\mathbb{R}} A$, the product $c \cdot \overline{c}$ coincides with
$1 \otimes \mathrm{complexTensorNormSq}(c)$. -/
theorem one_tmul_complexTensorNormSq (c : ℂ ⊗[ℝ] A) :
    (1 : ℂ) ⊗ₜ[ℝ] complexTensorNormSq c = c * complexTensorConj c := by
  have hc := eq_one_tmul_re_add_I_tmul_im c
  set x := complexTensorRe c
  set y := complexTensorIm c
  have hconj : complexTensorConj c = (1 : ℂ) ⊗ₜ[ℝ] x + (-Complex.I) ⊗ₜ[ℝ] y := by
    conv_lhs => rw [hc]
    simp [complexTensorConj]
  rw [complexTensorNormSq_def, hconj]
  conv_rhs => rw [hc]
  simp only [add_mul, mul_add, Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one,
    mul_neg, Complex.I_mul_I, TensorProduct.neg_tmul]
  rw [TensorProduct.tmul_add, sq, sq, mul_comm y x]
  abel

end ComplexTensorAPI

/-- Complex $(1 + b^2)$-multiplier approximability for a linear functional
$L : A \to_{\mathbb{R}} \mathbb{R}$ and element $b \in A$: there exists a sequence
$(c_k)_{k \in \mathbb{N}} \subseteq \mathbb{C} \otimes_{\mathbb{R}} A$ such that
$L((1 - (1 + b^2) c_k \overline{c_k})^2) \to 0$. -/
def HasComplexInvMultiplier {A : Type*} [CommRing A] [Algebra ℝ A]
    (L : A →ₗ[ℝ] ℝ) (b : A) : Prop :=
  ∃ c : ℕ → ℂ ⊗[ℝ] A,
    Tendsto (fun k ↦ L ((1 - (1 + b ^ 2) * complexTensorNormSq (c k)) ^ 2)) atTop (𝓝 0)

/-- Definitional unfolding of `ProbabilityTheory.HasComplexInvMultiplier`. -/
lemma hasComplexInvMultiplier_def {A : Type*} [CommRing A] [Algebra ℝ A]
    (L : A →ₗ[ℝ] ℝ) (b : A) :
    HasComplexInvMultiplier L b =
      (∃ c : ℕ → ℂ ⊗[ℝ] A,
        Tendsto (fun k ↦ L ((1 - (1 + b ^ 2) * complexTensorNormSq (c k)) ^ 2)) atTop (𝓝 0)) :=
  rfl

@[simp, grind =]
lemma hasComplexInvMultiplier_iff {A : Type*} [CommRing A] [Algebra ℝ A]
    {L : A →ₗ[ℝ] ℝ} {b : A} :
    HasComplexInvMultiplier L b ↔
      ∃ c : ℕ → ℂ ⊗[ℝ] A,
        Tendsto (fun k ↦ L ((1 - (1 + b ^ 2) * complexTensorNormSq (c k)) ^ 2)) atTop (𝓝 0) :=
  Iff.rfl

/-- Sum-of-two-squares characterization of `HasComplexInvMultiplier`: $c_k \overline{c_k}$ ranges
precisely over sums of two squares $x_k^2 + y_k^2$ in $A$. -/
theorem hasComplexInvMultiplier_iff_exists_sq_add_sq {A : Type*} [CommRing A] [Algebra ℝ A]
    {L : A →ₗ[ℝ] ℝ} {b : A} :
    HasComplexInvMultiplier L b ↔
      ∃ x y : ℕ → A,
        Tendsto (fun k ↦ L ((1 - (1 + b ^ 2) * (x k ^ 2 + y k ^ 2)) ^ 2)) atTop (𝓝 0) := by
  refine ⟨fun ⟨c, hc⟩ ↦ ⟨fun k ↦ complexTensorRe (c k), fun k ↦ complexTensorIm (c k), hc⟩,
    fun ⟨x, y, hxy⟩ ↦ ⟨fun k ↦ (1 : ℂ) ⊗ₜ[ℝ] x k + Complex.I ⊗ₜ[ℝ] y k, by simpa using hxy⟩⟩

/-- Cauchy–Schwarz consequence of `HasComplexInvMultiplier`: for any square-positive $L$ and any
$a \in A$, $L((1 + b^2) c_k \overline{c_k} a) \to L(a)$. -/
theorem HasComplexInvMultiplier.tendsto_mul_eq {A : Type*} [CommRing A] [Algebra ℝ A]
    {L : A →ₗ[ℝ] ℝ} (hL : ∀ x : A, 0 ≤ L (x ^ 2)) {b : A} (hb : HasComplexInvMultiplier L b) :
    ∃ c : ℕ → ℂ ⊗[ℝ] A, ∀ a : A,
      Tendsto (fun k ↦ L ((1 + b ^ 2) * complexTensorNormSq (c k) * a)) atTop (𝓝 (L a)) := by
  obtain ⟨c, hc⟩ := hb
  refine ⟨c, fun a ↦ ?_⟩
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) (by
    simpa using ((hc.const_mul (L (a ^ 2))).sqrt))
  rw [Real.norm_eq_abs, ← map_sub]
  refine Real.abs_le_sqrt ?_
  have heq : (1 + b ^ 2) * complexTensorNormSq (c k) * a - a =
      -a * (1 - (1 + b ^ 2) * complexTensorNormSq (c k)) := by ring
  rw [heq]
  have hcs := sq_linearMap_mul_le_mul_sq hL (-a) (1 - (1 + b ^ 2) * complexTensorNormSq (c k))
  simpa [neg_sq] using hcs

private lemma satisfiesCarlemanSeries_weight_sq_add_one {A : Type*} [CommRing A] [Algebra ℝ A]
    {L : A →ₗ[ℝ] ℝ} (hL : ∀ x : A, 0 ≤ L (x ^ 2)) {b : A} {ν : Measure ℝ}
    (hcarl_M : SatisfiesCarlemanSeries (fun n : ℕ ↦ Real.sqrt (L (b ^ (2 * n)))))
    (hν_mom4 : ∀ n : ℕ, ∫ x : ℝ, x ^ (4 * n) ∂ν = L (b ^ (4 * n) * (1 + b ^ 2) ^ 2)) :
    SatisfiesCarlemanSeries (fun n : ℕ ↦ (∫ x : ℝ, x ^ (4 * n) ∂ν) ^ ((1 : ℝ) / 4)) := by
  let M : ℕ → ℝ := fun n ↦ Real.sqrt (L (b ^ (2 * n)))
  let K : ℕ → ℝ := fun n ↦ (∫ x : ℝ, x ^ (4 * n) ∂ν) ^ ((1 : ℝ) / 4)
  by_cases hMpos : ∀ n : ℕ, 0 < M (n + 1)
  · by_cases hKpos : ∀ n : ℕ, 0 < K (n + 1)
    · rw [satisfiesCarlemanSeries_iff_not_summable hKpos]
      rw [satisfiesCarlemanSeries_iff_not_summable hMpos] at hcarl_M
      have hlogM := isLogConvexSeq_sqrt_linearMap_pow hL b
      have hM0 : 0 < M 0 := hlogM.pos_of_forall_succ_pos hMpos 0
      have hrat : ∀ n : ℕ, (M 0 / M (n + 1)) ^ ((1 : ℝ) / ((n : ℝ) + 1)) =
          (M (n + 1) / M 0) ^ (-(1 : ℝ) / ((n : ℝ) + 1)) := fun n ↦ by
        rw [neg_div, Real.rpow_neg (div_nonneg (hMpos n).le hM0.le),
          ← Real.inv_rpow (div_nonneg (hMpos n).le hM0.le), inv_div]
      have hdiv4 := not_summable_step_four (fun n ↦ Real.rpow_nonneg
        (div_nonneg hM0.le (hMpos n).le) _)
        (antitone_geom_mean_of_logConvex hlogM fun n ↦ hlogM.pos_of_forall_succ_pos hMpos n)
        fun hsum ↦ hcarl_M ((hsum.mul_left (max (M 0)⁻¹ 1)).of_nonneg_of_le
          (fun _ ↦ Real.rpow_nonneg (hMpos _).le _) fun n ↦ by
            have heq : M (n + 1) ^ (-(1 : ℝ) / ((n : ℝ) + 1)) =
                M 0 ^ (-(1 : ℝ) / ((n : ℝ) + 1)) *
                  (M 0 / M (n + 1)) ^ ((1 : ℝ) / ((n : ℝ) + 1)) := by
              rw [hrat n, ← Real.mul_rpow hM0.le (div_nonneg (hMpos n).le hM0.le),
                mul_div_cancel₀ _ hM0.ne']
            rw [heq]; refine mul_le_mul_of_nonneg_right ?_
              (Real.rpow_nonneg (div_nonneg hM0.le (hMpos n).le) _)
            by_cases h1 : 1 ≤ M 0
            · exact (Real.rpow_le_one_of_one_le_of_nonpos h1
                (div_nonpos_of_nonpos_of_nonneg (by norm_num) (by positivity))).trans
                (le_max_right _ _)
            · push Not at h1
              have hle1 : M 0 ^ (-(1 : ℝ) / ((n : ℝ) + 1)) ≤ M 0 ^ (-1 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_ge hM0 h1.le (by
                  rw [neg_div, neg_le_neg_iff]
                  exact div_le_one_of_le₀
                    (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by positivity))
              rw [Real.rpow_neg_one] at hle1; exact hle1.trans (le_max_left _ _))
      intro hKsum
      let Cw : ℝ := Real.sqrt (L ((1 + b ^ 2) ^ 4))
      have hK_le : ∀ n : ℕ, K (n + 1) ^ 4 ≤ Cw * M (4 * (n + 1)) := fun n ↦ by
        have hint_nn : 0 ≤ ∫ x : ℝ, x ^ (4 * (n + 1)) ∂ν := integral_nonneg fun x ↦ by
          rw [show 4 * (n + 1) = 2 * (2 * (n + 1)) by omega, pow_mul]; positivity
        rw [show K (n + 1) ^ 4 = ∫ x : ℝ, x ^ (4 * (n + 1)) ∂ν by
          dsimp only [K]; rw [← Real.rpow_natCast, ← Real.rpow_mul hint_nn]; norm_num,
          hν_mom4 (n + 1)]
        have hcs := sq_linearMap_mul_le_mul_sq hL ((1 + b ^ 2) ^ 2) (b ^ (4 * (n + 1)))
        rw [mul_comm, ← pow_mul, ← pow_mul] at hcs
        have hsq : L (b ^ (4 * (n + 1)) * (1 + b ^ 2) ^ 2) ≤
            Real.sqrt (L ((1 + b ^ 2) ^ 4) * L (b ^ (2 * (4 * (n + 1))))) := by
          rw [show 2 * (4 * (n + 1)) = 4 * (n + 1) * 2 by omega]
          exact Real.le_sqrt_of_sq_le (by simpa [show (2 : ℕ) * 2 = 4 by norm_num] using hcs)
        have h4nn : 0 ≤ L ((1 + b ^ 2) ^ 4) := by
          rw [show (1 + b ^ 2) ^ 4 = ((1 + b ^ 2) ^ 2) ^ 2 by ring]; exact hL _
        rwa [Real.sqrt_mul h4nn] at hsq
      have hCw_pos : 0 < Cw := by
        by_contra hle; push Not at hle
        have hK0 := hK_le 0; rw [le_antisymm hle (Real.sqrt_nonneg _), zero_mul] at hK0
        exact absurd (pow_pos (hKpos 0) 4) (not_lt.mpr hK0)
      refine hdiv4 ((hKsum.mul_left (((Cw * M 0) ^ ((1 : ℝ) / 4)) ⊔ 1)).of_nonneg_of_le
        (fun _ ↦ Real.rpow_nonneg (div_nonneg hM0.le (hMpos _).le) _) fun n ↦ ?_)
      have h1 : K (n + 1) ≤ (Cw * M 0) ^ ((1 : ℝ) / 4) * (M (4 * n + 4) / M 0) ^ ((1 : ℝ) / 4) := by
        have hle' := Real.rpow_le_rpow (pow_nonneg (hKpos n).le 4) (hK_le n)
          (by norm_num : (0 : ℝ) ≤ 1 / 4)
        rw [← Real.rpow_natCast, ← Real.rpow_mul (hKpos n).le] at hle'
        simp only [Nat.cast_ofNat, show (4 : ℝ) * (1 / 4) = 1 by norm_num, Real.rpow_one] at hle'
        rwa [show Cw * M (4 * (n + 1)) = (Cw * M 0) * (M (4 * n + 4) / M 0) by
          rw [show 4 * (n + 1) = 4 * n + 4 by omega, mul_assoc, mul_div_cancel₀ _ hM0.ne'],
          Real.mul_rpow (mul_nonneg hCw_pos.le hM0.le)
            (div_nonneg (hMpos (4 * n + 3)).le hM0.le)] at hle'
      have h2 := Real.rpow_le_rpow_of_nonpos (hKpos n) h1
        (div_nonpos_of_nonpos_of_nonneg (by norm_num) (by positivity) :
          -(1 : ℝ) / ((n : ℝ) + 1) ≤ 0)
      have hexp : ((1 : ℝ) / 4) * (-(1 : ℝ) / ((n : ℝ) + 1)) =
          -(1 : ℝ) / ((4 * n + 4 : ℕ) : ℝ) := by
        have h4n : ((4 * n + 4 : ℕ) : ℝ) = 4 * ((n : ℝ) + 1) := by push_cast; ring
        rw [h4n]; field_simp
      rw [Real.mul_rpow (Real.rpow_nonneg (mul_nonneg hCw_pos.le hM0.le) _)
        (Real.rpow_nonneg (div_nonneg (hMpos (4 * n + 3)).le hM0.le) _),
        ← Real.rpow_mul (div_nonneg (hMpos (4 * n + 3)).le hM0.le), hexp] at h2
      have hposA : 0 < (Cw * M 0) ^ ((1 : ℝ) / 4) := Real.rpow_pos_of_pos (mul_pos hCw_pos hM0) _
      have h4e : ((4 * n + 3 : ℕ) : ℝ) + 1 = ((4 * n + 4 : ℕ) : ℝ) := by push_cast; ring
      rw [show 4 * n + 3 + 1 = 4 * n + 4 by omega, h4e]
      have h3 : (M 0 / M (4 * n + 4)) ^ ((1 : ℝ) / ((4 * n + 4 : ℕ) : ℝ)) ≤
          ((Cw * M 0) ^ ((1 : ℝ) / 4)) ^ ((1 : ℝ) / ((n : ℝ) + 1)) *
            K (n + 1) ^ (-(1 : ℝ) / ((n : ℝ) + 1)) := by
        rw [show (M 0 / M (4 * n + 4)) ^ ((1 : ℝ) / ((4 * n + 4 : ℕ) : ℝ)) =
          (M (4 * n + 4) / M 0) ^ (-(1 : ℝ) / ((4 * n + 4 : ℕ) : ℝ)) by
            have hr := hrat (4 * n + 3); rwa [show 4 * n + 3 + 1 = 4 * n + 4 by omega, h4e] at hr]
        have := mul_le_mul_of_nonneg_left h2 (Real.rpow_nonneg hposA.le ((1 : ℝ) / ((n : ℝ) + 1)))
        rwa [← mul_assoc, ← Real.rpow_add hposA, show (1 : ℝ) / ((n : ℝ) + 1) +
          -(1 : ℝ) / ((n : ℝ) + 1) = 0 by ring, Real.rpow_zero, one_mul] at this
      refine h3.trans (mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (hKpos n).le _))
      by_cases hA1 : 1 ≤ (Cw * M 0) ^ ((1 : ℝ) / 4)
      · exact (Real.rpow_le_rpow_of_exponent_le hA1
          (div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
            (by positivity))).trans (by rw [Real.rpow_one]; exact le_sup_left)
      · push Not at hA1; exact (Real.rpow_le_one hposA.le hA1.le (by positivity)).trans le_sup_right
    · push Not at hKpos; exact satisfiesCarlemanSeries_of_exists_nonpos hKpos
  · push Not at hMpos; obtain ⟨n, hn⟩ := hMpos
    dsimp only [M] at hn
    have hL0 : L (b ^ (2 * (n + 1))) = 0 := by
      have hsq := Real.sq_sqrt (show 0 ≤ L (b ^ (2 * (n + 1))) by
        rw [show 2 * (n + 1) = (n + 1) * 2 by omega, pow_mul]; exact hL _)
      rw [← hsq, le_antisymm hn (Real.sqrt_nonneg _), zero_pow (by norm_num)]
    refine satisfiesCarlemanSeries_of_exists_nonpos ⟨n, ?_⟩
    have hint0 : ∫ x : ℝ, x ^ (4 * (n + 1)) ∂ν = 0 := by
      rw [hν_mom4 (n + 1)]
      have hcs := sq_linearMap_mul_le_mul_sq hL (b ^ (n + 1))
        (b ^ (3 * (n + 1)) * (1 + b ^ 2) ^ 2)
      rw [show (b ^ (n + 1)) ^ 2 = b ^ (2 * (n + 1)) by rw [← pow_mul]; congr 1; omega,
        show b ^ (n + 1) * (b ^ (3 * (n + 1)) * (1 + b ^ 2) ^ 2) =
          b ^ (4 * (n + 1)) * (1 + b ^ 2) ^ 2 by rw [← mul_assoc, ← pow_add]; congr 2; omega,
        hL0, zero_mul] at hcs
      exact sq_eq_zero_iff.mp (le_antisymm hcs (sq_nonneg _))
    simp [hint0]

/-- Bridge from Carleman quasi-analyticity to complex $(1 + b^2)$-multiplier approximability:
if $L : A \to_{\mathbb{R}} \mathbb{R}$ is square-positive and the Carleman class
$\mathcal{C}\{\sqrt{L(b^{2n})}\}$ is quasi-analytic, then $b$ admits approximate complex inverse
multipliers for $1 + b^2$. -/
theorem hasComplexInvMultiplier_of_isQuasianalyticCarleman_sqrt
    {A : Type*} [CommRing A] [Algebra ℝ A] {L : A →ₗ[ℝ] ℝ}
    (hL : ∀ x : A, 0 ≤ L (x ^ 2)) {b : A}
    (hqa : IsQuasianalyticCarleman (CarlemanClass (fun n : ℕ ↦ Real.sqrt (L (b ^ (2 * n)))))) :
    HasComplexInvMultiplier L b := by
  let s : ℕ → ℝ := fun n ↦ L (b ^ n)
  have hmom_aeval : ∀ P : Polynomial ℝ, momentLinearMap s P = L (Polynomial.aeval b P) := fun P ↦ by
    induction P using Polynomial.induction_on' with
    | add p q ihp ihq => simp [map_add, ihp, ihq]
    | monomial n a =>
      rw [← Polynomial.smul_X_eq_monomial, map_smul, map_smul, map_smul, momentLinearMap_X_pow]
      simp [s]
  have hhank : IsHankelPosSemidef s := by
    rw [isHankelPosSemidef_iff_momentLinearMap_sq_nonneg]
    intro P; rw [hmom_aeval, map_pow]; exact hL _
  obtain ⟨μ, hμ_fin, hμ_rep⟩ := exists_representsHamburgerMoment_of_isHankelPosSemidef hhank
  have hμ_int_poly : ∀ P : Polynomial ℝ, Integrable (fun x : ℝ ↦ P.eval x) μ ∧
      ∫ x : ℝ, P.eval x ∂μ = L (Polynomial.aeval b P) := fun P ↦ by
    induction P using Polynomial.induction_on' with
    | add p q ihp ihq =>
      exact ⟨(ihp.1.add ihq.1).congr (Eventually.of_forall fun x ↦ by simp), by
        simpa [Polynomial.eval_add, map_add, integral_add ihp.1 ihq.1] using
          congr_arg₂ (· + ·) ihp.2 ihq.2⟩
    | monomial n a =>
      exact ⟨((hμ_rep n).1.const_mul a).congr (Eventually.of_forall fun x ↦ by
          simp [Polynomial.eval_monomial]), by
        simp [Polynomial.eval_monomial, integral_const_mul, (hμ_rep n).2, s,
          Algebra.algebraMap_eq_smul_one]⟩
  let w : ℝ → ℝ := fun x ↦ (1 + x ^ 2) ^ 2
  have hw_nn : ∀ x : ℝ, 0 ≤ w x := fun x ↦ sq_nonneg _
  have hw_int : Integrable w μ := (hμ_int_poly ((1 + Polynomial.X ^ 2) ^ 2)).1.congr
    (Eventually.of_forall fun x ↦ by simp [w])
  let ν : Measure ℝ := μ.withDensity fun x ↦ ENNReal.ofReal (w x)
  have : IsFiniteMeasure ν := isFiniteMeasure_withDensity_ofReal hw_int.2
  have hν_int_poly : ∀ P : Polynomial ℝ, Integrable (fun x : ℝ ↦ P.eval x) ν ∧
      ∫ x : ℝ, P.eval x ∂ν = L (Polynomial.aeval b (P * (1 + Polynomial.X ^ 2) ^ 2)) := fun P ↦ by
    have hP_w : Integrable (fun x : ℝ ↦ w x * P.eval x) μ :=
      (hμ_int_poly (P * (1 + Polynomial.X ^ 2) ^ 2)).1.congr
        (Eventually.of_forall fun x ↦ by simp [w]; ring)
    refine ⟨(integrable_withDensity_iff_integrable_smul' (by fun_prop)
        (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)).mpr (hP_w.congr
          (Eventually.of_forall fun x ↦ by simp [ENNReal.toReal_ofReal (hw_nn x)])), ?_⟩
    rw [integral_withDensity_eq_integral_toReal_smul (by fun_prop)
      (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top),
      show (fun x : ℝ ↦ (ENNReal.ofReal (w x)).toReal • P.eval x) =
        fun x ↦ (P * (1 + Polynomial.X ^ 2) ^ 2).eval x by
          ext x; simp [ENNReal.toReal_ofReal (hw_nn x), w]; ring]
    exact (hμ_int_poly _).2
  have hcarl_ν := satisfiesCarlemanSeries_weight_sq_add_one hL
    ((isQuasianalyticCarleman_sqrt_linearMap_pow_iff hL b).mp hqa) fun n ↦ by
      simpa [map_mul, map_pow] using (hν_int_poly (Polynomial.X ^ (4 * n))).2
  let f : ℝ → ℝ := fun x ↦ (1 + x ^ 2)⁻¹
  have hf_cont : Continuous f := Continuous.inv₀ (continuous_const.add (continuous_pow 2))
    fun x ↦ by positivity
  have hf_mem : MemLp f 2 ν := MemLp.of_bound hf_cont.aestronglyMeasurable 1
    (Eventually.of_forall fun x ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact inv_le_one_of_one_le₀ (by linarith [sq_nonneg x]))
  have hUV_ex : ∀ k : ℕ, ∃ U V : Polynomial ℝ,
      ∫ x : ℝ, (f x - (U.eval x ^ 2 + V.eval x ^ 2)) ^ 2 ∂ν < ((k : ℝ) + 1)⁻¹ := fun k ↦
    exists_sq_add_sq_approx_Lp2 (fun n ↦ by simpa using (hν_int_poly (Polynomial.X ^ n)).1)
      hcarl_ν hf_mem (fun x ↦ by positivity) (by positivity)
  choose U V hUV using hUV_ex
  rw [hasComplexInvMultiplier_iff_exists_sq_add_sq]
  refine ⟨fun k ↦ Polynomial.aeval b (U k), fun k ↦ Polynomial.aeval b (V k), ?_⟩
  have hbound : ∀ k : ℕ,
      L ((1 - (1 + b ^ 2) * (Polynomial.aeval b (U k) ^ 2 + Polynomial.aeval b (V k) ^ 2)) ^ 2) ≤
        ((k : ℝ) + 1)⁻¹ := fun k ↦ by
    let Q : Polynomial ℝ := (1 - (1 + Polynomial.X ^ 2) * (U k ^ 2 + V k ^ 2)) ^ 2
    have hL_eq : L ((1 - (1 + b ^ 2) *
          (Polynomial.aeval b (U k) ^ 2 + Polynomial.aeval b (V k) ^ 2)) ^ 2) =
        ∫ x : ℝ, (f x - ((U k).eval x ^ 2 + (V k).eval x ^ 2)) ^ 2 ∂ν := by
      rw [show L ((1 - (1 + b ^ 2) *
          (Polynomial.aeval b (U k) ^ 2 + Polynomial.aeval b (V k) ^ 2)) ^ 2) =
          ∫ x : ℝ, (1 - (1 + x ^ 2) * ((U k).eval x ^ 2 + (V k).eval x ^ 2)) ^ 2 ∂μ by
            simpa [Q, map_pow, map_sub, map_add, map_mul, map_one] using (hμ_int_poly Q).2.symm,
        integral_withDensity_eq_integral_toReal_smul (by fun_prop)
          (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
      congr 1; ext x
      rw [ENNReal.toReal_ofReal (hw_nn x), smul_eq_mul]
      dsimp only [w, f]
      have hpos : (1 + x ^ 2 : ℝ) ≠ 0 := by positivity
      field_simp
    exact hL_eq ▸ (hUV k).le
  exact squeeze_zero (fun k ↦ hL _) hbound
    (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))

/-- Positive nontrivial witness for `HasComplexInvMultiplier` on $\mathbb{R}$ with
$L = \mathrm{id}$: every $b \in \mathbb{R}$ admits the exact inverse multiplier
$(1 + b^2)^{-1/2}$. -/
theorem hasComplexInvMultiplier_id_real (b : ℝ) :
    HasComplexInvMultiplier (LinearMap.id : ℝ →ₗ[ℝ] ℝ) b := by
  rw [hasComplexInvMultiplier_iff_exists_sq_add_sq]
  refine ⟨fun _ ↦ (Real.sqrt (1 + b ^ 2))⁻¹, fun _ ↦ 0, ?_⟩
  have hpos : 0 < 1 + b ^ 2 := by positivity
  have h1 : (1 + b ^ 2) * (((Real.sqrt (1 + b ^ 2))⁻¹) ^ 2 + 0 ^ 2) = 1 := by
    rw [zero_pow (by norm_num), add_zero, inv_pow, Real.sq_sqrt hpos.le,
      mul_inv_cancel₀ hpos.ne']
  have hconst : (fun _ : ℕ ↦ (1 - (1 + b ^ 2) * (((Real.sqrt (1 + b ^ 2))⁻¹) ^ 2 + 0 ^ 2)) ^ 2) =
      fun _ ↦ 0 := by ext _; rw [h1]; ring
  simpa using (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ (0 : ℝ)) atTop (𝓝 0)).congr
    fun k ↦ (congr_fun hconst k).symm

/-- Negative nontrivial witness for `HasComplexInvMultiplier`: on the commutative
$\mathbb{R}$-algebra $\mathbb{C}$ with $L = \mathrm{Re}$ and $b = i$, $1 + i^2 = 0$, so
$L((1 - (1 + i^2) c\bar c)^2) = 1$ cannot tend to $0$. -/
theorem not_hasComplexInvMultiplier_complex_I :
    ¬ HasComplexInvMultiplier Complex.reLm Complex.I := by
  rintro ⟨c, hc⟩
  have hconst : (fun k ↦ Complex.reLm ((1 - (1 + Complex.I ^ 2) * complexTensorNormSq (c k)) ^ 2)) =
      fun _ ↦ (1 : ℝ) := by
    ext k; simp [Complex.I_sq]
  rw [hconst] at hc
  have h10 : (1 : ℝ) = 0 := tendsto_nhds_unique tendsto_const_nhds hc
  norm_num at h10

end ComplexInvMultiplier

end ProbabilityTheory
