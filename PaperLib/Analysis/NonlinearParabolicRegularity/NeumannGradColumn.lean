module

public import PaperLib.Analysis.NonlinearParabolicRegularity.NeumannGradEstimates
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Short-Time `L¹` Column Gradient Bound for the Neumann Heat Kernel

This module establishes the short-time `L¹` column estimate for the spatial gradient of the
homogeneous Neumann heat kernel on a smooth bounded connected domain `Ω ⊆ ℝⁿ` (`n ≥ 2`):

* `exists_integral_norm_gradient_neumannHeatKernel_col_bound`: there exists `C_col > 0` such that
  `∫_Ω ‖∇_x p(t, x, y)‖ dx ≤ C_col t^{-1/2}` for all `0 < t ≤ 1` and `y ∈ closure Ω`.

The proof combines:
1. Weighted `L²` energy dissipation with `φ(x) = √(‖x - y‖² + t) / √t` and the Mean Value Theorem
   on `[t/2, 3t/4]` to produce a time slice `s₀ ∈ (t/2, 3t/4)` with weighted gradient `L²` bound
   `∫_Ω e^{2φ} ‖∇p(s₀, ·, y)‖² ≤ 8 C_E t^{-1 - n/2}`.
2. Pointwise Bochner parabolic comparison (`bochner_barrier_parabolic_le`) from `s₀` to `t`.
3. Fubini's theorem combined with `exists_integral_exp_dist_neumannHeatKernel_le` to propagate the
   weighted `L²` gradient bound to time `t`.
4. Cauchy–Schwarz with the Euclidean exponential integral `∫_{ℝⁿ} exp(-2 ‖x - y‖ / √t) dx`.
-/

public section

noncomputable section

open MeasureTheory Set Filter TopologicalSpace Topology Real
open scoped ENNReal ContDiff InnerProductSpace BigOperators

namespace TauCeti.PDE

section ColumnGradientBound

variable {n : ℕ}

private lemma integrable_and_integral_exp_neg_abs_real {a : ℝ} (ha : 0 < a) :
    Integrable (fun r : ℝ ↦ Real.exp (-a * |r|)) ∧
      ∫ r : ℝ, Real.exp (-a * |r|) = 2 / a := by
  have h1 : IntegrableOn (fun r : ℝ ↦ Real.exp (-a * |r|)) (Iic 0) :=
    (integrableOn_exp_mul_Iic ha 0).congr_fun
      (fun r hr ↦ by rw [abs_of_nonpos hr]; ring_nf) measurableSet_Iic
  have h2 : IntegrableOn (fun r : ℝ ↦ Real.exp (-a * |r|)) (Ioi 0) :=
    (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr ha) 0).congr_fun
      (fun r hr ↦ by rw [abs_of_pos hr]) measurableSet_Ioi
  have hunion : (Iic (0 : ℝ)) ∪ Ioi 0 = Set.univ := Set.Iic_union_Ioi
  have hint : Integrable (fun r : ℝ ↦ Real.exp (-a * |r|)) := by
    rw [← integrableOn_univ, ← hunion]
    exact h1.union h2
  refine ⟨hint, ?_⟩
  have hval1 : ∫ r in Iic (0 : ℝ), Real.exp (-a * |r|) = 1 / a := by
    have heq : ∫ r in Iic (0 : ℝ), Real.exp (-a * |r|) = ∫ r in Iic (0 : ℝ), Real.exp (a * r) :=
      setIntegral_congr_fun measurableSet_Iic fun r hr ↦ by rw [abs_of_nonpos hr]; ring_nf
    rw [heq, integral_exp_mul_Iic ha 0, mul_zero, Real.exp_zero]
  have hval2 : ∫ r in Ioi (0 : ℝ), Real.exp (-a * |r|) = 1 / a := by
    have heq : ∫ r in Ioi (0 : ℝ), Real.exp (-a * |r|) = ∫ r in Ioi (0 : ℝ), Real.exp (-a * r) :=
      setIntegral_congr_fun measurableSet_Ioi fun r hr ↦ by rw [abs_of_pos hr]
    rw [heq, integral_exp_mul_Ioi (neg_lt_zero.mpr ha) 0, mul_zero, Real.exp_zero, neg_div_neg_eq]
  have hsplit := setIntegral_union (Set.Iic_disjoint_Ioi le_rfl) measurableSet_Ioi h1 h2
  rw [hunion, setIntegral_univ] at hsplit
  rw [hsplit, hval1, hval2]; ring

private lemma integral_exp_neg_dist_le (n : ℕ) (hn : 2 ≤ n) {t : ℝ} (ht : 0 < t)
    (y : EuclideanSpace ℝ (Fin n)) (Ω : Set (EuclideanSpace ℝ (Fin n))) :
    ∫ x in Ω, Real.exp (-2 * ‖x - y‖ / Real.sqrt t) ≤
      (Real.sqrt (n : ℝ)) ^ n * t ^ ((n : ℝ) / 2) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  let a : ℝ := 2 / Real.sqrt ((n : ℝ) * t)
  have ha_pos : 0 < a := by dsimp only [a]; positivity
  obtain ⟨h1_int, h1_val⟩ := integrable_and_integral_exp_neg_abs_real ha_pos
  have hmp : MeasurePreserving (MeasurableEquiv.toLp 2 (Fin n → ℝ)) volume volume :=
    PiLp.volume_preserving_toLp (Fin n)
  let G : EuclideanSpace ℝ (Fin n) → ℝ := fun z ↦ ∏ i : Fin n, Real.exp (-a * |z i|)
  have hG_pi : Integrable (fun w : Fin n → ℝ ↦ ∏ i : Fin n, Real.exp (-a * |w i|)) :=
    Integrable.fintype_prod fun _ ↦ h1_int
  have hG_int : Integrable G := by
    rw [← hmp.integrable_comp_emb (MeasurableEquiv.toLp 2 (Fin n → ℝ)).measurableEmbedding]
    exact hG_pi
  have hG_val : ∫ z : EuclideanSpace ℝ (Fin n), G z = (2 / a) ^ n := by
    rw [← hmp.integral_comp' (g := G)]
    change ∫ w : Fin n → ℝ, ∏ i : Fin n, Real.exp (-a * |w i|) = _
    rw [integral_fintype_prod_volume_eq_pow (f := fun r : ℝ ↦ Real.exp (-a * |r|)),
      Fintype.card_fin, h1_val]
  have hshift_int : Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦ G (x - y)) :=
    hG_int.comp_sub_right y
  have hpt : ∀ x : EuclideanSpace ℝ (Fin n),
      Real.exp (-2 * ‖x - y‖ / Real.sqrt t) ≤ G (x - y) := fun x ↦ by
    dsimp only [G]
    rw [← Real.exp_sum]
    refine Real.exp_le_exp.mpr ?_
    have hcs : ∑ i : Fin n, |(x - y) i| ≤ Real.sqrt (n : ℝ) * ‖x - y‖ := by
      let u : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun i : Fin n ↦ |(x - y) i|)
      let v : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun _ : Fin n ↦ (1 : ℝ))
      have hinner : ⟪u, v⟫_ℝ = ∑ i : Fin n, |(x - y) i| := by
        simp [u, v, EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
      have hu_norm : ‖u‖ = ‖x - y‖ := by
        have hsq : ‖u‖ ^ 2 = ‖x - y‖ ^ 2 := by
          simp only [u, EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]
        nlinarith [norm_nonneg u, norm_nonneg (x - y)]
      have hv_norm : ‖v‖ = Real.sqrt (n : ℝ) := by
        have hsq : ‖v‖ ^ 2 = (n : ℝ) := by
          simp [v, EuclideanSpace.norm_sq_eq]
        rw [← hsq, Real.sqrt_sq (norm_nonneg v)]
      calc ∑ i : Fin n, |(x - y) i| = ⟪u, v⟫_ℝ := hinner.symm
        _ ≤ ‖u‖ * ‖v‖ := real_inner_le_norm u v
        _ = Real.sqrt (n : ℝ) * ‖x - y‖ := by rw [hu_norm, hv_norm, mul_comm]
    have hrew : ∑ i : Fin n, -a * |(x - y) i| = -a * ∑ i : Fin n, |(x - y) i| := by
      rw [← Finset.mul_sum]
    rw [hrew]
    have hmul := mul_le_mul_of_nonneg_left hcs ha_pos.le
    have hid : a * (Real.sqrt (n : ℝ) * ‖x - y‖) = 2 * ‖x - y‖ / Real.sqrt t := by
      dsimp only [a]
      rw [Real.sqrt_mul hn_pos.le]
      field_simp [(Real.sqrt_pos.mpr hn_pos).ne', (Real.sqrt_pos.mpr ht).ne']
    have hneg_div : -2 * ‖x - y‖ / Real.sqrt t = -(2 * ‖x - y‖ / Real.sqrt t) := by ring
    linarith
  have hc_exp : Continuous (fun x : EuclideanSpace ℝ (Fin n) ↦
      Real.exp (-2 * ‖x - y‖ / Real.sqrt t)) :=
    Real.continuous_exp.comp
      ((continuous_const.mul (continuous_id.sub continuous_const).norm).div_const _)
  have hlhs_int : IntegrableOn (fun x ↦ Real.exp (-2 * ‖x - y‖ / Real.sqrt t)) Ω :=
    hshift_int.integrableOn.mono' hc_exp.aestronglyMeasurable
      (ae_of_all _ fun x ↦ by
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        exact hpt x)
  calc ∫ x in Ω, Real.exp (-2 * ‖x - y‖ / Real.sqrt t)
      ≤ ∫ x in Ω, G (x - y) :=
        integral_mono hlhs_int hshift_int.integrableOn hpt
    _ ≤ ∫ x : EuclideanSpace ℝ (Fin n), G (x - y) :=
        setIntegral_le_integral hshift_int
          (ae_of_all _ fun x ↦ Finset.prod_nonneg fun _ _ ↦ (Real.exp_pos _).le)
    _ = (2 / a) ^ n := by rw [integral_sub_right_eq_self G y, hG_val]
    _ = (Real.sqrt (n : ℝ)) ^ n * t ^ ((n : ℝ) / 2) := by
        have h2a : 2 / a = Real.sqrt (n : ℝ) * Real.sqrt t := by
          dsimp only [a]; rw [Real.sqrt_mul hn_pos.le]
          field_simp [(Real.sqrt_pos.mpr hn_pos).ne', (Real.sqrt_pos.mpr ht).ne']
        rw [h2a, mul_pow, Real.sqrt_eq_rpow t, ← Real.rpow_natCast (t ^ _),
          ← Real.rpow_mul ht.le]
        congr 2; ring

private lemma regDistWeight_props {t : ℝ} (ht : 0 < t) (y : EuclideanSpace ℝ (Fin n)) :
    let φ : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ Real.sqrt (‖x - y‖ ^ 2 + t) / Real.sqrt t
    ContDiff ℝ ∞ φ ∧
      (∀ x, ‖gradient φ x‖ ≤ 1 / Real.sqrt t) ∧
      (∀ x, ‖x - y‖ / Real.sqrt t ≤ φ x) ∧
      (∀ x, φ x ≤ ‖x - y‖ / Real.sqrt t + 1) ∧
      (∀ x z, φ x - φ z ≤ ‖x - z‖ / Real.sqrt t) := by
  let φ : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ Real.sqrt (‖x - y‖ ^ 2 + t) / Real.sqrt t
  refine ⟨((((contDiff_id.sub contDiff_const).norm_sq ℝ).add contDiff_const).sqrt
      fun x ↦ by positivity).div_const (Real.sqrt t), ?_, ?_, ?_, ?_⟩
  · intro x
    let g : EuclideanSpace ℝ (Fin n) → ℝ := fun z ↦ ‖z - y‖ ^ 2 + t
    have hg_pos : 0 < g x := by dsimp only [g]; positivity
    have hg_at : HasGradientAt g ((2 : ℝ) • (x - y)) x := by
      have hsub : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin n) ↦ w - y)
          (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))) x :=
        (hasFDerivAt_id (𝕜 := ℝ) x).sub_const y
      have h1 : HasFDerivAt (fun w ↦ ‖w - y‖ ^ 2)
          ((2 : ℝ) • InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) (x - y)) x := by
        have hd := hsub.inner ℝ hsub
        have heq : (fun w : EuclideanSpace ℝ (Fin n) ↦ ⟪w - y, w - y⟫_ℝ) =
            fun w ↦ ‖w - y‖ ^ 2 := funext fun w ↦ real_inner_self_eq_norm_sq (w - y)
        rw [heq] at hd
        convert hd using 1; ext v
        simp only [FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.comp_apply,
          ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply,
          InnerProductSpace.toDual_apply_apply, fderivInnerCLM_apply, smul_eq_mul]
        rw [real_inner_comm v (x - y)]; ring
      rw [hasGradientAt_iff_hasFDerivAt, map_smul]
      convert h1.add (hasFDerivAt_const t x) using 1
      ext v; simp
    have hφ_at : HasGradientAt φ ((1 / (Real.sqrt (g x) * Real.sqrt t)) • (x - y)) x := by
      have hd1 := (hasDerivAt_sqrt hg_pos.ne').comp_hasFDerivAt x
        (hasGradientAt_iff_hasFDerivAt.mp hg_at)
      have hφ_eq : φ = fun z ↦ (Real.sqrt t)⁻¹ * (Real.sqrt ∘ g) z := funext fun z ↦ by
        dsimp only [φ, g, Function.comp_def]; rw [div_eq_inv_mul]
      rw [hasGradientAt_iff_hasFDerivAt, hφ_eq]
      refine (hd1.const_mul (Real.sqrt t)⁻¹).congr_fderiv ?_
      rw [map_smul, map_smul, smul_smul, smul_smul]; congr 1
      field_simp [(Real.sqrt_pos.mpr hg_pos).ne', (Real.sqrt_pos.mpr ht).ne']
    rw [hφ_at.gradient, norm_smul, Real.norm_eq_abs,
      abs_of_pos (by positivity), one_div_mul_eq_div]
    rw [div_le_div_iff₀ (by positivity) (Real.sqrt_pos.mpr ht)]
    have hle : ‖x - y‖ ≤ Real.sqrt (g x) := by
      calc ‖x - y‖ = Real.sqrt (‖x - y‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
        _ ≤ Real.sqrt (g x) := Real.sqrt_le_sqrt (by dsimp only [g]; linarith)
    nlinarith [Real.sqrt_pos.mpr ht]
  · intro x
    dsimp only [φ]
    refine div_le_div_of_nonneg_right ?_ (Real.sqrt_pos.mpr ht).le
    calc ‖x - y‖ = Real.sqrt (‖x - y‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
      _ ≤ Real.sqrt (‖x - y‖ ^ 2 + t) := Real.sqrt_le_sqrt (by linarith)
  · intro x
    dsimp only [φ]
    have h1 : Real.sqrt (‖x - y‖ ^ 2 + t) ≤ ‖x - y‖ + Real.sqrt t := by
      have hsq : ‖x - y‖ ^ 2 + t ≤ (‖x - y‖ + Real.sqrt t) ^ 2 := by
        rw [add_sq, Real.sq_sqrt ht.le]; nlinarith [norm_nonneg (x - y), Real.sqrt_pos.mpr ht]
      exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (by positivity))
    have h2 := div_le_div_of_nonneg_right h1 (Real.sqrt_pos.mpr ht).le
    rwa [add_div, div_self (Real.sqrt_pos.mpr ht).ne'] at h2
  · intro x z
    dsimp only [φ]
    rw [← sub_div]
    refine div_le_div_of_nonneg_right ?_ (Real.sqrt_pos.mpr ht).le
    have h1 : Real.sqrt (‖x - y‖ ^ 2 + t) ≤ Real.sqrt (‖z - y‖ ^ 2 + t) + ‖x - z‖ := by
      have htri : ‖x - y‖ ≤ ‖z - y‖ + ‖x - z‖ := by
        have heq : x - y = (z - y) + (x - z) := by abel
        rw [heq]; exact norm_add_le _ _
      have hzy : ‖z - y‖ ≤ Real.sqrt (‖z - y‖ ^ 2 + t) := by
        calc ‖z - y‖ = Real.sqrt (‖z - y‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
          _ ≤ Real.sqrt (‖z - y‖ ^ 2 + t) := Real.sqrt_le_sqrt (by linarith)
      have hsq : ‖x - y‖ ^ 2 + t ≤ (Real.sqrt (‖z - y‖ ^ 2 + t) + ‖x - z‖) ^ 2 := by
        have hnsq : ‖x - y‖ ^ 2 ≤ (‖z - y‖ + ‖x - z‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) htri 2
        rw [add_sq, Real.sq_sqrt (by positivity)]
        nlinarith [norm_nonneg (x - z), norm_nonneg (z - y)]
      exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (by positivity))
    linarith

variable {hn : 2 ≤ n} {Ω : Opens (EuclideanSpace ℝ (Fin n))}
  {hΩ : IsSmoothConnectedDomain (Ω : Set (EuclideanSpace ℝ (Fin n)))}
  {ρ : EuclideanSpace ℝ (Fin n) → ℝ}

private lemma hasDerivAt_weighted_energy (S : NeumannEigenbasis hn Ω hΩ ρ)
    (h_q0 : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))))
    {φ : EuclideanSpace ℝ (Fin n) → ℝ} (hφ_cd : ContDiff ℝ ∞ φ)
    {t4 s δ : ℝ} (hδ_pos : 0 < δ) (hsδ : t4 < s - δ) :
    HasDerivAt
      (fun r ↦ ∫ x in (Ω : Set _),
        Real.exp (2 * φ x) * (neumannHeatSemigroup S h_q0 (r - t4) x) ^ 2)
      (∫ x in (Ω : Set _), 2 * Real.exp (2 * φ x) * neumannHeatSemigroup S h_q0 (s - t4) x *
        Laplacian.laplacian (neumannHeatSemigroup S h_q0 (s - t4)) x) s := by
  let F : ℝ → EuclideanSpace ℝ (Fin n) → ℝ :=
    fun r x ↦ Real.exp (2 * φ x) * (neumannHeatSemigroup S h_q0 (r - t4) x) ^ 2
  let F' : ℝ → EuclideanSpace ℝ (Fin n) → ℝ :=
    fun r x ↦ 2 * Real.exp (2 * φ x) * neumannHeatSemigroup S h_q0 (r - t4) x *
      deriv (fun r' ↦ neumannHeatSemigroup S h_q0 (r' - t4) x) r
  let ev01 : ((EuclideanSpace ℝ (Fin n) × ℝ) →L[ℝ] ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.apply ℝ ℝ ((0 : EuclideanSpace ℝ (Fin n)), (1 : ℝ))
  let G : EuclideanSpace ℝ (Fin n) × ℝ → ℝ := fun z ↦
    2 * Real.exp (2 * φ z.1) * neumannHeatSemigroup S h_q0 (z.2 - t4) z.1 *
      fderiv ℝ (fun w : EuclideanSpace ℝ (Fin n) × ℝ ↦ neumannHeatSemigroup S h_q0 w.2 w.1)
        (z.1, z.2 - t4) (0, (1 : ℝ))
  have hcd_un : ContinuousOn
      (fun z : EuclideanSpace ℝ (Fin n) × ℝ ↦
        fderiv ℝ (fun w : EuclideanSpace ℝ (Fin n) × ℝ ↦ neumannHeatSemigroup S h_q0 w.2 w.1)
          (z.1, z.2 - t4) (0, (1 : ℝ)))
      (closure (Ω : Set _) ×ˢ Icc (s - δ) (s + δ)) := by
    intro p hp
    have hpr : 0 < p.2 - t4 := by linarith [hp.2.1]
    have h1 := ((contDiffAt_neumannHeatSemigroup_uncurry S h_q0 hpr p.1).fderiv_right
      (m := ∞) (by simp)).continuousAt
    have h3 : ContinuousAt (fun z : EuclideanSpace ℝ (Fin n) × ℝ ↦ (z.1, z.2 - t4)) p :=
      continuousAt_fst.prodMk (continuousAt_snd.sub continuousAt_const)
    exact (ContinuousAt.comp (g := fun w ↦ ev01 (fderiv ℝ
        (fun u : EuclideanSpace ℝ (Fin n) × ℝ ↦ neumannHeatSemigroup S h_q0 u.2 u.1) w))
      (f := fun z : EuclideanSpace ℝ (Fin n) × ℝ ↦ (z.1, z.2 - t4))
      (ev01.continuous.continuousAt.comp h1) h3).continuousWithinAt
  have hu_un : ContinuousOn
      (fun z : EuclideanSpace ℝ (Fin n) × ℝ ↦ neumannHeatSemigroup S h_q0 (z.2 - t4) z.1)
      (closure (Ω : Set _) ×ˢ Icc (s - δ) (s + δ)) := by
    intro p hp
    have hpr : 0 < p.2 - t4 := by linarith [hp.2.1]
    have h1 := (contDiffAt_neumannHeatSemigroup_uncurry S h_q0 hpr p.1).continuousAt
    have h3 : ContinuousAt (fun z : EuclideanSpace ℝ (Fin n) × ℝ ↦ (z.1, z.2 - t4)) p :=
      continuousAt_fst.prodMk (continuousAt_snd.sub continuousAt_const)
    exact (ContinuousAt.comp
      (g := fun w : EuclideanSpace ℝ (Fin n) × ℝ ↦ neumannHeatSemigroup S h_q0 w.2 w.1)
      (f := fun z : EuclideanSpace ℝ (Fin n) × ℝ ↦ (z.1, z.2 - t4)) h1 h3).continuousWithinAt
  have hG_cont : ContinuousOn G (closure (Ω : Set _) ×ˢ Icc (s - δ) (s + δ)) :=
    ((continuousOn_const.mul
      (((contDiff_const (c := (2 : ℝ))).mul hφ_cd).exp.continuous.comp
        continuous_fst).continuousOn).mul hu_un).mul hcd_un
  have hK_cpt : IsCompact (closure (Ω : Set (EuclideanSpace ℝ (Fin n))) ×ˢ Icc (s - δ) (s + δ)) :=
    hΩ.isBounded.isCompact_closure.prod isCompact_Icc
  obtain ⟨B, hB⟩ := hK_cpt.exists_bound_of_continuousOn hG_cont
  have hderiv_eq : ∀ r ∈ Metric.ball s δ, ∀ x : EuclideanSpace ℝ (Fin n),
      HasDerivAt (fun r' ↦ neumannHeatSemigroup S h_q0 (r' - t4) x)
        (fderiv ℝ (fun w : EuclideanSpace ℝ (Fin n) × ℝ ↦ neumannHeatSemigroup S h_q0 w.2 w.1)
          (x, r - t4) (0, (1 : ℝ))) r := fun r hr x ↦ by
    have hr_dist : |r - s| < δ := by simpa [Real.dist_eq] using Metric.mem_ball.mp hr
    have hr4 : 0 < r - t4 := by linarith [(abs_lt.mp hr_dist).1]
    have hFz : DifferentiableAt ℝ
        (fun w : EuclideanSpace ℝ (Fin n) × ℝ ↦ neumannHeatSemigroup S h_q0 w.2 w.1)
        (x, r - t4) :=
      (contDiffAt_neumannHeatSemigroup_uncurry S h_q0 hr4 x).differentiableAt (by simp)
    have hinr : HasDerivAt (fun r' : ℝ ↦ (x, r' - t4)) (0, (1 : ℝ)) r :=
      (hasDerivAt_const r x).prodMk ((hasDerivAt_id r).sub_const t4)
    exact hFz.hasFDerivAt.comp_hasDerivAt r hinr
  have hd_E := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (Metric.ball_mem_nhds s hδ_pos)
    (F := F) (F' := F') (bound := fun _ ↦ max 0 B)
    (Filter.eventually_of_mem (Metric.ball_mem_nhds s hδ_pos) fun r hr ↦ by
      have hr_dist : |r - s| < δ := by simpa [Real.dist_eq] using Metric.mem_ball.mp hr
      have hr4 : 0 < r - t4 := by linarith [(abs_lt.mp hr_dist).1]
      have hc_r : Continuous (F r) :=
        ((contDiff_const (c := (2 : ℝ))).mul hφ_cd).exp.continuous.mul
          ((contDiff_neumannHeatSemigroup_space S h_q0 hr4).continuous.pow 2)
      exact hc_r.aestronglyMeasurable)
    (by
      have hs4 : 0 < s - t4 := by linarith
      exact (((((contDiff_const (c := (2 : ℝ))).mul hφ_cd).exp.continuous.mul
        ((contDiff_neumannHeatSemigroup_space S h_q0 hs4).continuous.pow 2)).continuousOn
          |>.integrableOn_compact hΩ.isBounded.isCompact_closure)).mono_set subset_closure)
    (by
      have hF's : F' s = fun x ↦ G (x, s) := funext fun x ↦ by
        dsimp only [F', G]; rw [(hderiv_eq s (Metric.mem_ball_self hδ_pos) x).deriv]
      rw [hF's]
      have hc : ContinuousOn (fun x : EuclideanSpace ℝ (Fin n) ↦ G (x, s))
          (closure (Ω : Set _)) :=
        ContinuousOn.comp (g := G) (f := fun x : EuclideanSpace ℝ (Fin n) ↦ (x, s))
          hG_cont (continuousOn_id.prodMk continuousOn_const)
          fun x hx ↦ ⟨hx, ⟨by linarith, by linarith⟩⟩
      exact (hc.mono subset_closure).aestronglyMeasurable Ω.isOpen.measurableSet)
    (by
      filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx r hr
      have hr_dist : |r - s| < δ := by simpa [Real.dist_eq] using Metric.mem_ball.mp hr
      have hmem : (x, r) ∈ closure (Ω : Set _) ×ˢ Icc (s - δ) (s + δ) :=
        ⟨subset_closure hx, ⟨by linarith [(abs_lt.mp hr_dist).1],
          by linarith [(abs_lt.mp hr_dist).2]⟩⟩
      dsimp only [F']
      rw [(hderiv_eq r hr x).deriv]
      exact (hB (x, r) hmem).trans (le_max_right 0 B))
    (integrableOn_const hΩ.isBounded.measure_lt_top.ne)
    (by
      filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x _ r hr
      have hd1 := hderiv_eq r hr x
      have hd2 := (hd1.pow 2).const_mul (Real.exp (2 * φ x))
      refine hd2.congr_deriv ?_
      dsimp only [F']; rw [hd1.deriv]; ring)).2
  refine hd_E.congr_deriv ?_
  refine setIntegral_congr_fun Ω.isOpen.measurableSet fun x hx ↦ ?_
  dsimp only [F']
  have hs4 : 0 < s - t4 := by linarith
  have hcomp : deriv (fun r' ↦ neumannHeatSemigroup S h_q0 (r' - t4) x) s =
      deriv (fun r' ↦ neumannHeatSemigroup S h_q0 r' x) (s - t4) := by
    have hd := (hasDerivAt_neumannHeatSemigroup S h_q0 hs4 x).comp s
      ((hasDerivAt_id s).sub_const t4)
    have hfun : (fun r' ↦ neumannHeatSemigroup S h_q0 (r' - t4) x) =
        (fun r' ↦ neumannHeatSemigroup S h_q0 r' x) ∘ (fun r' ↦ id r' - t4) := rfl
    rw [hfun, hd.deriv, (hasDerivAt_neumannHeatSemigroup S h_q0 hs4 x).deriv]; ring
  rw [hcomp, deriv_neumannHeatSemigroup_eq_laplacian S h_q0 hs4 (subset_closure hx)]

private lemma exists_weighted_grad_energy_slice (S : NeumannEigenbasis hn Ω hΩ ρ)
    (hρ_cd : ContDiff ℝ ∞ ρ) (hρ_pos : ∀ x ∈ (Ω : Set _), 0 < ρ x)
    (hρ_zero : ∀ x ∈ frontier (Ω : Set _), ρ x = 0)
    (hρ_neg : ∀ x ∈ (closure (Ω : Set _))ᶜ, ρ x < 0)
    (hρ_norm : ∀ x ∈ frontier (Ω : Set _), ‖gradient ρ x‖ = 1)
    {C_G C_exp : ℝ} (hCG_pos : 0 < C_G)
    (hG : ∀ {s : ℝ}, 0 < s → s ≤ 1 →
      ∀ x ∈ closure (Ω : Set (EuclideanSpace ℝ (Fin n))),
      ∀ z ∈ closure (Ω : Set (EuclideanSpace ℝ (Fin n))),
        neumannHeatKernel S s x z ≤ C_G * s ^ (-(n : ℝ) / 2) * Real.exp (-‖x - z‖ ^ 2 / (16 * s)))
    (hExp : ∀ {s : ℝ}, 0 < s → s ≤ 1 → ∀ z ∈ closure (Ω : Set (EuclideanSpace ℝ (Fin n))),
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
        Real.exp (2 * ‖x - z‖ / Real.sqrt s) * neumannHeatKernel S s x z ≤ C_exp)
    {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1)
    {y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ closure (Ω : Set _)) :
    let φ : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ Real.sqrt (‖x - y‖ ^ 2 + t) / Real.sqrt t
    let C_E : ℝ := C_G * (2 : ℝ) ^ ((n : ℝ) / 2) * Real.exp 2 * C_exp
    ∃ s₀ ∈ Ioo (t / 2) (3 * t / 4),
      ∫ x in (Ω : Set _),
        Real.exp (2 * φ x) * ‖gradient (fun z ↦ neumannHeatKernel S s₀ z y) x‖ ^ 2 ≤
          (8 * C_E) * t ^ (-1 - (n : ℝ) / 2) := by
  let φ : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ Real.sqrt (‖x - y‖ ^ 2 + t) / Real.sqrt t
  let C_E : ℝ := C_G * (2 : ℝ) ^ ((n : ℝ) / 2) * Real.exp 2 * C_exp
  obtain ⟨hφ_cd, hφ_grad, _, hφ_le, _⟩ := regDistWeight_props ht y
  have hfin : IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) :=
    isFiniteMeasure_restrict.mpr hΩ.isBounded.measure_lt_top.ne
  let t4 : ℝ := t / 4
  have ht4_pos : 0 < t4 := by positivity
  let q0 : EuclideanSpace ℝ (Fin n) → ℝ := fun z ↦ neumannHeatKernel S t4 z y
  have hq0_mem : MemLp q0 2 (volume.restrict (Ω : Set _)) := by
    have hc : Continuous q0 := (contDiff_neumannHeatKernel_left S ht4_pos y).continuous
    obtain ⟨M0, hM0⟩ := hΩ.isBounded.isCompact_closure.exists_bound_of_continuousOn hc.continuousOn
    exact MemLp.of_bound hc.aestronglyMeasurable M0
      ((ae_restrict_mem Ω.isOpen.measurableSet).mono fun z hz ↦ hM0 z (subset_closure hz))
  let h_q0 : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) := hq0_mem.toLp q0
  have hq_rep : ∀ {s : ℝ}, t4 < s →
      neumannHeatSemigroup S h_q0 (s - t4) = fun x ↦ neumannHeatKernel S s x y := fun {s} hs ↦
    funext fun x ↦ by
      rw [neumannHeatSemigroup_eq_integral S h_q0 (by linarith) x]
      have h1 : ∫ w in (Ω : Set _), neumannHeatKernel S (s - t4) x w * h_q0 w =
          ∫ w in (Ω : Set _), neumannHeatKernel S (s - t4) x w * q0 w :=
        integral_congr_ae (hq0_mem.coeFn_toLp.mono fun w hw ↦ by dsimp only; rw [hw])
      rw [h1]
      have hsum : (s - t4) + t4 = s := by ring
      simpa only [q0, hsum] using chapmanKolmogorov_neumannHeatKernel S (sub_pos.mpr hs) ht4_pos x y
  let E : ℝ → ℝ := fun s ↦ ∫ x in (Ω : Set _),
    Real.exp (2 * φ x) * (neumannHeatSemigroup S h_q0 (s - t4) x) ^ 2
  have hE_bd : ∀ s ∈ Icc (t / 2) (3 * t / 4), E s ≤ C_E * t ^ (-(n : ℝ) / 2) := fun s hs ↦ by
    have hs_pos : 0 < s := by linarith [hs.1]
    have hs_le1 : s ≤ 1 := by linarith [hs.2]
    have hs_gt : t4 < s := by dsimp only [t4]; linarith [hs.1]
    have hE_eq : E s = ∫ x in (Ω : Set _),
        Real.exp (2 * φ x) * (neumannHeatKernel S s x y) ^ 2 := by
      dsimp only [E]; rw [hq_rep hs_gt]
    rw [hE_eq]
    have hp_cont : Continuous (fun x ↦ neumannHeatKernel S s x y) :=
      (contDiff_neumannHeatKernel_left S hs_pos y).continuous
    have hlhs_int : IntegrableOn (fun x ↦ Real.exp (2 * φ x) * (neumannHeatKernel S s x y) ^ 2)
        (Ω : Set _) :=
      ((((contDiff_const (c := (2 : ℝ))).mul hφ_cd).exp.continuous.mul
        (hp_cont.pow 2)).continuousOn.integrableOn_compact
          hΩ.isBounded.isCompact_closure).mono_set subset_closure
    have hrhs_int : IntegrableOn
        (fun x ↦ Real.exp (2 * ‖x - y‖ / Real.sqrt s) * neumannHeatKernel S s x y) (Ω : Set _) :=
      (((Real.continuous_exp.comp
        ((continuous_const.mul (continuous_id.sub continuous_const).norm).div_const _)).mul
          hp_cont).continuousOn.integrableOn_compact hΩ.isBounded.isCompact_closure).mono_set
        subset_closure
    have hpt : ∀ x ∈ (Ω : Set _),
        Real.exp (2 * φ x) * (neumannHeatKernel S s x y) ^ 2 ≤
          (C_G * (2 : ℝ) ^ ((n : ℝ) / 2) * Real.exp 2 * t ^ (-(n : ℝ) / 2)) *
            (Real.exp (2 * ‖x - y‖ / Real.sqrt s) * neumannHeatKernel S s x y) := fun x hx ↦ by
      have hp_nn := neumannHeatKernel_nonneg S hρ_cd hρ_pos hρ_zero hρ_neg hρ_norm hs_pos
        (subset_closure hx) hy
      have hp_ub : neumannHeatKernel S s x y ≤
          C_G * (2 : ℝ) ^ ((n : ℝ) / 2) * t ^ (-(n : ℝ) / 2) := by
        have h1 := hG hs_pos hs_le1 x (subset_closure hx) y hy
        have hexp1 : Real.exp (-‖x - y‖ ^ 2 / (16 * s)) ≤ 1 := by
          rw [← Real.exp_zero]
          exact Real.exp_le_exp.mpr
            (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity))
        have hs_pow : s ^ (-(n : ℝ) / 2) ≤ (2 : ℝ) ^ ((n : ℝ) / 2) * t ^ (-(n : ℝ) / 2) := by
          have h2 : s ^ (-(n : ℝ) / 2) ≤ (t / 2) ^ (-(n : ℝ) / 2) :=
            Real.rpow_le_rpow_of_nonpos (by positivity) hs.1
              (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg n)) zero_le_two)
          refine h2.trans_eq ?_
          rw [Real.div_rpow ht.le zero_le_two, div_eq_mul_inv,
            show (2 : ℝ) ^ (-(n : ℝ) / 2) = (2 : ℝ) ^ (-((n : ℝ) / 2)) by congr 1; ring,
            Real.rpow_neg zero_le_two, inv_inv, mul_comm]
        calc neumannHeatKernel S s x y
            ≤ C_G * s ^ (-(n : ℝ) / 2) * Real.exp (-‖x - y‖ ^ 2 / (16 * s)) := h1
          _ ≤ C_G * s ^ (-(n : ℝ) / 2) * 1 := mul_le_mul_of_nonneg_left hexp1 (by positivity)
          _ ≤ C_G * ((2 : ℝ) ^ ((n : ℝ) / 2) * t ^ (-(n : ℝ) / 2)) := by
              rw [mul_one]; exact mul_le_mul_of_nonneg_left hs_pow hCG_pos.le
          _ = C_G * (2 : ℝ) ^ ((n : ℝ) / 2) * t ^ (-(n : ℝ) / 2) := by ring
      have hφ_exp : Real.exp (2 * φ x) ≤ Real.exp 2 * Real.exp (2 * ‖x - y‖ / Real.sqrt s) := by
        rw [← Real.exp_add]
        refine Real.exp_le_exp.mpr ?_
        have hsr : Real.sqrt s ≤ Real.sqrt t := Real.sqrt_le_sqrt (by linarith [hs.2])
        have hdiv : 2 * ‖x - y‖ / Real.sqrt t ≤ 2 * ‖x - y‖ / Real.sqrt s :=
          div_le_div_of_nonneg_left (by positivity) (Real.sqrt_pos.mpr hs_pos) hsr
        have hrew_m : 2 * (‖x - y‖ / Real.sqrt t) = 2 * ‖x - y‖ / Real.sqrt t := by ring
        linarith [hφ_le x]
      calc Real.exp (2 * φ x) * (neumannHeatKernel S s x y) ^ 2
          = (Real.exp (2 * φ x) * neumannHeatKernel S s x y) * neumannHeatKernel S s x y := by ring
        _ ≤ (Real.exp 2 * Real.exp (2 * ‖x - y‖ / Real.sqrt s) * neumannHeatKernel S s x y) *
              (C_G * (2 : ℝ) ^ ((n : ℝ) / 2) * t ^ (-(n : ℝ) / 2)) :=
            mul_le_mul (mul_le_mul_of_nonneg_right hφ_exp hp_nn) hp_ub hp_nn (by positivity)
        _ = (C_G * (2 : ℝ) ^ ((n : ℝ) / 2) * Real.exp 2 * t ^ (-(n : ℝ) / 2)) *
              (Real.exp (2 * ‖x - y‖ / Real.sqrt s) * neumannHeatKernel S s x y) := by ring
    calc ∫ x in (Ω : Set _), Real.exp (2 * φ x) * (neumannHeatKernel S s x y) ^ 2
        ≤ ∫ x in (Ω : Set _),
            (C_G * (2 : ℝ) ^ ((n : ℝ) / 2) * Real.exp 2 * t ^ (-(n : ℝ) / 2)) *
              (Real.exp (2 * ‖x - y‖ / Real.sqrt s) * neumannHeatKernel S s x y) :=
          setIntegral_mono_on hlhs_int (hrhs_int.const_mul _) Ω.isOpen.measurableSet hpt
      _ = (C_G * (2 : ℝ) ^ ((n : ℝ) / 2) * Real.exp 2 * t ^ (-(n : ℝ) / 2)) *
            ∫ x in (Ω : Set _),
              Real.exp (2 * ‖x - y‖ / Real.sqrt s) * neumannHeatKernel S s x y :=
          integral_const_mul _ _
      _ ≤ (C_G * (2 : ℝ) ^ ((n : ℝ) / 2) * Real.exp 2 * t ^ (-(n : ℝ) / 2)) * C_exp :=
          mul_le_mul_of_nonneg_left (hExp hs_pos hs_le1 y hy) (by positivity)
      _ = C_E * t ^ (-(n : ℝ) / 2) := by dsimp only [C_E]; ring
  have hE_deriv : ∀ s ∈ Icc (t / 2) (3 * t / 4),
      HasDerivAt E
        (∫ x in (Ω : Set _), 2 * Real.exp (2 * φ x) * neumannHeatSemigroup S h_q0 (s - t4) x *
          Laplacian.laplacian (neumannHeatSemigroup S h_q0 (s - t4)) x) s := fun s hs ↦
    hasDerivAt_weighted_energy S h_q0 hφ_cd (δ := t / 8) (by positivity)
      (by dsimp only [t4]; linarith [hs.1])
  have hE_cont : ContinuousOn E (Icc (t / 2) (3 * t / 4)) :=
    fun s hs ↦ (hE_deriv s hs).continuousAt.continuousWithinAt
  obtain ⟨s₀, hs₀_mem, hs₀_slope⟩ := exists_hasDerivAt_eq_slope E
    (fun s ↦ ∫ x in (Ω : Set _), 2 * Real.exp (2 * φ x) * neumannHeatSemigroup S h_q0 (s - t4) x *
      Laplacian.laplacian (neumannHeatSemigroup S h_q0 (s - t4)) x)
    (show t / 2 < 3 * t / 4 by linarith) hE_cont
    (fun s hs ↦ hE_deriv s (Ioo_subset_Icc_self hs))
  refine ⟨s₀, hs₀_mem, ?_⟩
  have hs₀4 : 0 < s₀ - t4 := by dsimp only [t4]; linarith [hs₀_mem.1]
  let u0 : EuclideanSpace ℝ (Fin n) → ℝ := neumannHeatSemigroup S h_q0 (s₀ - t4)
  have hu0_eq : u0 = fun z ↦ neumannHeatKernel S s₀ z y :=
    hq_rep (by dsimp only [t4]; linarith [hs₀_mem.1])
  have hu0_cd : ContDiff ℝ ∞ u0 := contDiff_neumannHeatSemigroup_space S h_q0 hs₀4
  let v0 : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ Real.exp (2 * φ x) * u0 x
  have hv0_cd : ContDiff ℝ ∞ v0 := ((contDiff_const (c := (2 : ℝ))).mul hφ_cd).exp.mul hu0_cd
  have hgreen := greenFirstIdentity_zeroNeumann hn hΩ.isSmoothBoundedDomain hρ_cd hρ_pos hρ_zero
    hρ_norm (hu0_cd.of_le (by simp)) (hv0_cd.of_le (by simp))
    (fun x hx ↦ neumann_neumannHeatSemigroup S h_q0 hs₀4 hx)
  have hd_val : ∫ x in (Ω : Set _), 2 * Real.exp (2 * φ x) * u0 x * Laplacian.laplacian u0 x =
      -2 * ∫ x in (Ω : Set _), ⟪gradient u0 x, gradient v0 x⟫_ℝ := by
    have h1 : (fun x ↦ 2 * Real.exp (2 * φ x) * u0 x * Laplacian.laplacian u0 x) =
        fun x ↦ 2 * (Laplacian.laplacian u0 x * v0 x) := funext fun x ↦ by dsimp only [v0]; ring
    rw [h1, integral_const_mul, hgreen]; ring
  have hgrad_v0 : ∀ x, ⟪gradient u0 x, gradient v0 x⟫_ℝ =
      Real.exp (2 * φ x) * (‖gradient u0 x‖ ^ 2 +
        2 * u0 x * ⟪gradient u0 x, gradient φ x⟫_ℝ) := fun x ↦ by
    have htoDual_grad : ∀ {f : EuclideanSpace ℝ (Fin n) → ℝ},
        InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) (gradient f x) = fderiv ℝ f x :=
      fun {_} ↦ (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).apply_symm_apply _
    have he_grad : HasGradientAt (fun z ↦ Real.exp (2 * φ z))
        ((2 * Real.exp (2 * φ x)) • gradient φ x) x := by
      have hd1 := (hφ_cd.differentiable (by simp) x).hasFDerivAt.const_mul (2 : ℝ)
      have hd2 := (Real.hasDerivAt_exp (2 * φ x)).comp_hasFDerivAt x hd1
      rw [hasGradientAt_iff_hasFDerivAt]
      refine hd2.congr_fderiv ?_
      ext w
      simp [map_smul, htoDual_grad, smul_eq_mul]
      ring
    have hv_grad : HasGradientAt v0
        (Real.exp (2 * φ x) • gradient u0 x +
          (2 * Real.exp (2 * φ x) * u0 x) • gradient φ x) x := by
      have hd_e := hasGradientAt_iff_hasFDerivAt.mp he_grad
      have hd_u := (hu0_cd.differentiable (by simp) x).hasFDerivAt
      rw [hasGradientAt_iff_hasFDerivAt]
      refine (hd_e.mul hd_u).congr_fderiv ?_
      ext w
      have hfd_u : fderiv ℝ u0 x w = ⟪gradient u0 x, w⟫_ℝ := by
        rw [← InnerProductSpace.toDual_apply_apply (𝕜 := ℝ), htoDual_grad]
      change Real.exp (2 * φ x) * fderiv ℝ u0 x w +
          u0 x * InnerProductSpace.toDual ℝ _ ((2 * Real.exp (2 * φ x)) • gradient φ x) w =
        InnerProductSpace.toDual ℝ _
          (Real.exp (2 * φ x) • gradient u0 x +
            (2 * Real.exp (2 * φ x) * u0 x) • gradient φ x) w
      simp only [hfd_u, map_add, map_smul, add_apply, FunLike.coe_smul, Pi.smul_apply,
        InnerProductSpace.toDual_apply_apply, smul_eq_mul]
      ring
    rw [hv_grad.gradient, inner_add_right, real_inner_smul_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq]
    ring
  have hpt_amgm : ∀ x ∈ (Ω : Set _),
      Real.exp (2 * φ x) * ((1 / 2) * ‖gradient u0 x‖ ^ 2 - (2 / t) * (u0 x) ^ 2) ≤
        ⟪gradient u0 x, gradient v0 x⟫_ℝ := fun x _ ↦ by
    rw [hgrad_v0 x]
    refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
    have hcs : |⟪gradient u0 x, gradient φ x⟫_ℝ| ≤ ‖gradient u0 x‖ * (1 / Real.sqrt t) :=
      (abs_real_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_left (hφ_grad x) (norm_nonneg _))
    have hamgm : 2 * |u0 x| * (‖gradient u0 x‖ * (1 / Real.sqrt t)) ≤
        (1 / 2) * ‖gradient u0 x‖ ^ 2 + (2 / t) * (u0 x) ^ 2 := by
      have hsq : 0 ≤ (‖gradient u0 x‖ / Real.sqrt 2 - Real.sqrt 2 * |u0 x| / Real.sqrt t) ^ 2 :=
        sq_nonneg _
      have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
      have hsq4 : Real.sqrt 2 ^ 4 = 4 := by
        rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hsq2]; norm_num
      have hsqt : Real.sqrt t ^ 2 = t := Real.sq_sqrt ht.le
      have h2pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr zero_lt_two
      have htpos : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
      have hid : (‖gradient u0 x‖ / Real.sqrt 2 - Real.sqrt 2 * |u0 x| / Real.sqrt t) ^ 2 =
          (1 / 2) * ‖gradient u0 x‖ ^ 2 + (2 / t) * (u0 x) ^ 2 -
            2 * |u0 x| * (‖gradient u0 x‖ * (1 / Real.sqrt t)) := by
        field_simp [h2pos.ne', htpos.ne']
        ring_nf
        rw [hsq2, hsq4, hsqt, sq_abs]
        ring
      linarith
    have habs : |2 * u0 x * ⟪gradient u0 x, gradient φ x⟫_ℝ| ≤
        2 * |u0 x| * (‖gradient u0 x‖ * (1 / Real.sqrt t)) := by
      rw [abs_mul, abs_mul, abs_of_pos two_pos]
      exact mul_le_mul_of_nonneg_left hcs (by positivity)
    linarith [(abs_le.mp (habs.trans hamgm)).1]
  have hgrad_u0_cont : Continuous (gradient u0) :=
    (InnerProductSpace.toDual ℝ _).symm.continuous.comp (hu0_cd.continuous_fderiv (by simp))
  have hgrad_v0_cont : Continuous (gradient v0) :=
    (InnerProductSpace.toDual ℝ _).symm.continuous.comp (hv0_cd.continuous_fderiv (by simp))
  have hint_g : IntegrableOn (fun x ↦ Real.exp (2 * φ x) * ‖gradient u0 x‖ ^ 2) (Ω : Set _) :=
    ((((contDiff_const (c := (2 : ℝ))).mul hφ_cd).exp.continuous.mul
      (hgrad_u0_cont.norm.pow 2)).continuousOn.integrableOn_compact
        hΩ.isBounded.isCompact_closure).mono_set subset_closure
  have hint_u : IntegrableOn (fun x ↦ Real.exp (2 * φ x) * (u0 x) ^ 2) (Ω : Set _) :=
    ((((contDiff_const (c := (2 : ℝ))).mul hφ_cd).exp.continuous.mul
      (hu0_cd.continuous.pow 2)).continuousOn.integrableOn_compact
        hΩ.isBounded.isCompact_closure).mono_set subset_closure
  have hint_gv : IntegrableOn (fun x ↦ ⟪gradient u0 x, gradient v0 x⟫_ℝ) (Ω : Set _) :=
    ((hgrad_u0_cont.inner hgrad_v0_cont).continuousOn.integrableOn_compact
      hΩ.isBounded.isCompact_closure).mono_set subset_closure
  have hint_lb : (1 / 2) * (∫ x in (Ω : Set _), Real.exp (2 * φ x) * ‖gradient u0 x‖ ^ 2) -
        (2 / t) * E s₀ ≤ ∫ x in (Ω : Set _), ⟪gradient u0 x, gradient v0 x⟫_ℝ := by
    have hl : (1 / 2) * (∫ x in (Ω : Set _), Real.exp (2 * φ x) * ‖gradient u0 x‖ ^ 2) -
          (2 / t) * E s₀ = ∫ x in (Ω : Set _),
            Real.exp (2 * φ x) * ((1 / 2) * ‖gradient u0 x‖ ^ 2 - (2 / t) * (u0 x) ^ 2) := by
      dsimp only [E, u0]
      rw [← integral_const_mul, ← integral_const_mul,
        ← integral_sub (hint_g.const_mul (1 / 2)) (hint_u.const_mul (2 / t))]
      exact setIntegral_congr_fun Ω.isOpen.measurableSet fun x _ ↦ by ring
    rw [hl]
    exact setIntegral_mono_on
      (((hint_g.const_mul (1 / 2)).sub (hint_u.const_mul (2 / t))).congr
        (Filter.Eventually.of_forall fun x ↦ by dsimp only [Pi.sub_apply]; ring))
      hint_gv Ω.isOpen.measurableSet hpt_amgm
  have hE34_nn : 0 ≤ E (3 * t / 4) := integral_nonneg fun _ ↦ by positivity
  have hslope_ge : -(4 * C_E) * t ^ (-1 - (n : ℝ) / 2) ≤
      (E (3 * t / 4) - E (t / 2)) / (3 * t / 4 - t / 2) := by
    have hE12 := hE_bd (t / 2) ⟨le_rfl, by linarith⟩
    have hden : 3 * t / 4 - t / 2 = t / 4 := by ring
    rw [hden]
    have h1 : -E (t / 2) / (t / 4) ≤ (E (3 * t / 4) - E (t / 2)) / (t / 4) :=
      div_le_div_of_nonneg_right (by linarith) (by positivity)
    have h2 : -(4 * C_E) * t ^ (-1 - (n : ℝ) / 2) = -(C_E * t ^ (-(n : ℝ) / 2)) / (t / 4) := by
      rw [show (-1 : ℝ) - (n : ℝ) / 2 = (-1 : ℝ) + (-(n : ℝ) / 2) by ring,
        Real.rpow_add ht, Real.rpow_neg_one]
      field_simp [ht.ne']
    rw [h2]
    exact (div_le_div_of_nonneg_right (by linarith) (by positivity)).trans h1
  have hEs0_bd : (4 / t) * E s₀ ≤ (4 * C_E) * t ^ (-1 - (n : ℝ) / 2) := by
    have h1 := hE_bd s₀ (Ioo_subset_Icc_self hs₀_mem)
    have h2 : (4 / t) * (C_E * t ^ (-(n : ℝ) / 2)) = (4 * C_E) * t ^ (-1 - (n : ℝ) / 2) := by
      rw [show (-1 : ℝ) - (n : ℝ) / 2 = (-1 : ℝ) + (-(n : ℝ) / 2) by ring,
        Real.rpow_add ht, Real.rpow_neg_one]
      field_simp [ht.ne']
    rw [← h2]; exact mul_le_mul_of_nonneg_left h1 (by positivity)
  rw [← hu0_eq]
  have hd_val' : (E (3 * t / 4) - E (t / 2)) / (3 * t / 4 - t / 2) =
      -2 * ∫ x in (Ω : Set _), ⟪gradient u0 x, gradient v0 x⟫_ℝ := by
    rw [← hs₀_slope]; exact hd_val
  have h2t : 2 * ((2 / t) * E s₀) = (4 / t) * E s₀ := by ring
  linarith

private lemma norm_sq_gradient_kernel_le_bochner (S : NeumannEigenbasis hn Ω hΩ ρ)
    (hρ_cd : ContDiff ℝ ∞ ρ) (hρ_pos : ∀ x ∈ (Ω : Set _), 0 < ρ x)
    (hρ_zero : ∀ x ∈ frontier (Ω : Set _), ρ x = 0)
    (hρ_neg : ∀ x ∈ (closure (Ω : Set _))ᶜ, ρ x < 0)
    (hρ_norm : ∀ x ∈ frontier (Ω : Set _), ‖gradient ρ x‖ = 1)
    {κ M_ψ α : ℝ} {ψ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hMψ_ge1 : 1 ≤ M_ψ) (hα_nn : 0 ≤ α) (hψ_cd : ContDiff ℝ ∞ ψ)
    (hκ_bd : ∀ x ∈ closure (Ω : Set _), ‖fderiv ℝ (gradient ρ) x‖ ≤ κ)
    (hψ_bd : ∀ x ∈ closure (Ω : Set _), 1 ≤ ψ x ∧ ψ x ≤ M_ψ)
    (hψ_bc : ∀ x ∈ frontier (Ω : Set _), ⟪gradient ψ x, gradient ρ x⟫_ℝ = (2 * κ + 1) * ψ x)
    (hα_bd : ∀ x ∈ closure (Ω : Set _), |Laplacian.laplacian ψ x| + 2 * ‖gradient ψ x‖ ^ 2 ≤ α)
    {s₀ t : ℝ} (hs₀ : 0 < s₀) (hlt : s₀ < t) (hτ_le1 : t - s₀ ≤ 1)
    (y : EuclideanSpace ℝ (Fin n)) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ closure (Ω : Set _)) :
    ‖gradient (fun w ↦ neumannHeatKernel S t w y) x‖ ^ 2 ≤
      M_ψ * Real.exp α *
        ∫ z in (Ω : Set _), neumannHeatKernel S (t - s₀) x z *
          ‖gradient (fun w ↦ neumannHeatKernel S s₀ w y) z‖ ^ 2 := by
  have hfin : IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) :=
    isFiniteMeasure_restrict.mpr hΩ.isBounded.measure_lt_top.ne
  let t4 : ℝ := s₀ / 2
  have ht4_pos : 0 < t4 := by positivity
  let q0 : EuclideanSpace ℝ (Fin n) → ℝ := fun z ↦ neumannHeatKernel S t4 z y
  have hq0_mem : MemLp q0 2 (volume.restrict (Ω : Set _)) := by
    have hc : Continuous q0 := (contDiff_neumannHeatKernel_left S ht4_pos y).continuous
    obtain ⟨M0, hM0⟩ := hΩ.isBounded.isCompact_closure.exists_bound_of_continuousOn hc.continuousOn
    exact MemLp.of_bound hc.aestronglyMeasurable M0
      ((ae_restrict_mem Ω.isOpen.measurableSet).mono fun z hz ↦ hM0 z (subset_closure hz))
  let h_q0 : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) := hq0_mem.toLp q0
  have hq_rep : ∀ {s : ℝ}, t4 < s →
      neumannHeatSemigroup S h_q0 (s - t4) = fun z ↦ neumannHeatKernel S s z y := fun {s} hs ↦
    funext fun z ↦ by
      rw [neumannHeatSemigroup_eq_integral S h_q0 (by linarith) z]
      have h1 : ∫ w in (Ω : Set _), neumannHeatKernel S (s - t4) z w * h_q0 w =
          ∫ w in (Ω : Set _), neumannHeatKernel S (s - t4) z w * q0 w :=
        integral_congr_ae (hq0_mem.coeFn_toLp.mono fun w hw ↦ by dsimp only; rw [hw])
      rw [h1]
      have hsum : (s - t4) + t4 = s := by ring
      simpa only [q0, hsum] using chapmanKolmogorov_neumannHeatKernel S (sub_pos.mpr hs) ht4_pos z y
  let τ : ℝ := t - s₀
  have hτ_pos : 0 < τ := by dsimp only [τ]; linarith
  have hs₀4 : 0 < s₀ - t4 := by dsimp only [t4]; linarith
  let f₀ : EuclideanSpace ℝ (Fin n) → ℝ :=
    fun z ↦ ψ z * ‖gradient (fun w ↦ neumannHeatKernel S s₀ w y) z‖ ^ 2
  have hf0_cont : Continuous f₀ :=
    hψ_cd.continuous.mul
      (((InnerProductSpace.toDual ℝ _).symm.continuous.comp
        ((contDiff_neumannHeatKernel_left S hs₀ y).continuous_fderiv (by simp))).norm.pow 2)
  have hf0_mem : MemLp f₀ 2 (volume.restrict (Ω : Set _)) := by
    obtain ⟨M0, hM0⟩ :=
      hΩ.isBounded.isCompact_closure.exists_bound_of_continuousOn hf0_cont.continuousOn
    exact MemLp.of_bound hf0_cont.aestronglyMeasurable M0
      ((ae_restrict_mem Ω.isOpen.measurableSet).mono fun z hz ↦ hM0 z (subset_closure hz))
  let h_f0 : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) := hf0_mem.toLp f₀
  let V : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n) :=
    fun z r ↦ gradient (neumannHeatSemigroup S h_q0 (s₀ - t4 + r)) z
  let u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ :=
    fun z r ↦ if 0 < r then neumannHeatSemigroup S h_f0 r z else f₀ z
  have hcomp := bochner_barrier_parabolic_le hn hΩ.isSmoothBoundedDomain hρ_cd hρ_pos hρ_zero
    hρ_neg hρ_norm hψ_cd hκ_bd (fun z hz ↦ (hψ_bd z hz).1) hψ_bc hα_bd hτ_pos (V := V) (u := u)
    (by
      intro p hp
      have hpr : 0 < s₀ - t4 + p.2 := by linarith [hp.2.1]
      have h1 := (contDiffAt_gradient_neumannHeatSemigroup_uncurry S h_q0 hpr p.1).continuousAt
      have h2 : ContinuousAt (fun q : EuclideanSpace ℝ (Fin n) × ℝ ↦ (q.1, s₀ - t4 + q.2)) p :=
        continuousAt_fst.prodMk (continuousAt_const.add continuousAt_snd)
      exact (ContinuousAt.comp
        (g := fun z : EuclideanSpace ℝ (Fin n) × ℝ ↦
          gradient (neumannHeatSemigroup S h_q0 z.2) z.1)
        (f := fun q : EuclideanSpace ℝ (Fin n) × ℝ ↦ (q.1, s₀ - t4 + q.2))
        h1 h2).continuousWithinAt)
    ((continuousOn_neumannHeatSemigroup_closure S hρ_cd hρ_pos hρ_zero hρ_neg hρ_norm
      hf0_cont.continuousOn hf0_mem.coeFn_toLp).mono (prod_mono Subset.rfl Icc_subset_Ici_self))
    (fun z _ r hr ↦ by
      have hr' : 0 < s₀ - t4 + r := by linarith [hr.1]
      exact DifferentiableAt.comp
        (g := fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦
          gradient (neumannHeatSemigroup S h_q0 p.2) p.1)
        (f := fun r' ↦ (z, s₀ - t4 + r')) r
        ((contDiffAt_gradient_neumannHeatSemigroup_uncurry S h_q0 hr' z).differentiableAt
          (by simp))
        ((differentiableAt_const z).prodMk ((differentiableAt_const _).add differentiableAt_id)))
    (fun z _ r hr ↦ by
      have hd : DifferentiableAt ℝ (fun r' ↦ neumannHeatSemigroup S h_f0 r' z) r :=
        (hasDerivAt_neumannHeatSemigroup S h_f0 hr.1 z).differentiableAt
      exact hd.congr_of_eventuallyEq (Filter.mem_of_superset (isOpen_Ioi.mem_nhds hr.1)
        fun r' (hr' : 0 < r') ↦ by
          change u z r' = neumannHeatSemigroup S h_f0 r' z
          simp only [u, hr', ↓reduceIte]))
    (fun r hr z _ ↦
      (((InnerProductSpace.toDual ℝ _).symm.contDiff.comp
        ((contDiff_neumannHeatSemigroup_space S h_q0 (by linarith [hr.1])).fderiv_right
          (m := ∞) (by simp))).contDiffAt).of_le (by simp))
    (fun r hr z _ ↦ by
      have heq : (fun w ↦ u w r) = neumannHeatSemigroup S h_f0 r :=
        funext fun w ↦ by simp only [u, hr.1, ↓reduceIte]
      rw [heq]
      exact (contDiff_neumannHeatSemigroup_space S h_f0 hr.1).contDiffAt.of_le (by simp))
    (fun r hr z _ ↦
      (((InnerProductSpace.toDual ℝ _).symm.contDiff.comp
        ((contDiff_neumannHeatSemigroup_space S h_q0 (by linarith [hr.1])).fderiv_right
          (m := ∞) (by simp))).differentiable (by simp)) z)
    (fun r hr z _ ↦ by
      have heq : (fun w ↦ u w r) = neumannHeatSemigroup S h_f0 r :=
        funext fun w ↦ by simp only [u, hr.1, ↓reduceIte]
      rw [heq]
      exact (contDiff_neumannHeatSemigroup_space S h_f0 hr.1).differentiable (by simp) z)
    (fun z hz r hr ↦ by
      have hr' : 0 < s₀ - t4 + r := by linarith [hr.1]
      have hd0 : DifferentiableAt ℝ (fun s' ↦ gradient (neumannHeatSemigroup S h_q0 s') z)
          (s₀ - t4 + r) :=
        DifferentiableAt.comp
          (g := fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦
            gradient (neumannHeatSemigroup S h_q0 p.2) p.1)
          (f := fun s' ↦ (z, s')) (s₀ - t4 + r)
          ((contDiffAt_gradient_neumannHeatSemigroup_uncurry S h_q0 hr' z).differentiableAt
            (by simp))
          ((differentiableAt_const z).prodMk differentiableAt_id)
      have hcomp_d := (hd0.hasDerivAt.scomp r ((hasDerivAt_id r).const_add (s₀ - t4))).deriv
      have hfun : V z =
          (fun s' ↦ gradient (neumannHeatSemigroup S h_q0 s') z) ∘ (fun r' ↦ s₀ - t4 + r') := rfl
      rw [hfun, hcomp_d, one_smul]
      exact deriv_gradient_neumannHeatSemigroup_eq_laplacian S h_q0 hr' hz)
    (fun z hz r hr ↦ by
      have heq_x : (fun w ↦ u w r) = neumannHeatSemigroup S h_f0 r :=
        funext fun w ↦ by simp only [u, hr.1, ↓reduceIte]
      have hev_t : u z =ᶠ[𝓝 r] fun r' ↦ neumannHeatSemigroup S h_f0 r' z :=
        Filter.mem_of_superset (isOpen_Ioi.mem_nhds hr.1) fun r' (hr' : 0 < r') ↦ by
          change u z r' = neumannHeatSemigroup S h_f0 r' z
          simp only [u, hr', ↓reduceIte]
      rw [heq_x, hev_t.deriv_eq,
        deriv_neumannHeatSemigroup_eq_laplacian S h_f0 hr.1 (subset_closure hz)])
    (fun z hz r hr ↦ neumann_neumannHeatSemigroup S h_q0 (by linarith [hr.1]) hz)
    (fun z _ r hr ↦ hessian_symm_neumannHeatSemigroup S h_q0 (by linarith [hr.1]) z)
    (fun z hz r hr ↦ by
      have heq_x : (fun w ↦ u w r) = neumannHeatSemigroup S h_f0 r :=
        funext fun w ↦ by simp only [u, hr.1, ↓reduceIte]
      rw [heq_x, neumann_neumannHeatSemigroup S h_f0 hr.1 hz])
    (fun z _ ↦ by
      have hV0 : V z 0 = gradient (fun w ↦ neumannHeatKernel S s₀ w y) z := by
        dsimp only [V]; rw [add_zero, hq_rep (by dsimp only [t4]; linarith)]
      have hu0 : u z 0 = f₀ z := by simp only [u, lt_irrefl, ↓reduceIte]
      rw [hV0, hu0])
  have hxτ := hcomp x hx τ ⟨hτ_pos.le, le_rfl⟩
  have hVτ : V x τ = gradient (fun w ↦ neumannHeatKernel S t w y) x := by
    dsimp only [V, τ]
    rw [show s₀ - t4 + (t - s₀) = t - t4 by ring, hq_rep (by dsimp only [t4]; linarith)]
  have huτ : u x τ = ∫ z in (Ω : Set _), neumannHeatKernel S τ x z * f₀ z := by
    simp only [u, hτ_pos, ↓reduceIte]
    rw [neumannHeatSemigroup_eq_integral S h_f0 hτ_pos x]
    exact integral_congr_ae (hf0_mem.coeFn_toLp.mono fun z hz ↦ by dsimp only; rw [hz])
  rw [hVτ, huτ] at hxτ
  have hp_cont : Continuous (fun z ↦ neumannHeatKernel S τ x z) :=
    (contDiff_neumannHeatKernel_uncurry_space S hτ_pos).continuous.comp
      (continuous_const.prodMk continuous_id)
  have hgn_cont : Continuous (fun z ↦ ‖gradient (fun w ↦ neumannHeatKernel S s₀ w y) z‖ ^ 2) :=
    ((InnerProductSpace.toDual ℝ _).symm.continuous.comp
      ((contDiff_neumannHeatKernel_left S hs₀ y).continuous_fderiv (by simp))).norm.pow 2
  have hle_int : ∫ z in (Ω : Set _), neumannHeatKernel S τ x z * f₀ z ≤
      M_ψ * ∫ z in (Ω : Set _), neumannHeatKernel S τ x z *
        ‖gradient (fun w ↦ neumannHeatKernel S s₀ w y) z‖ ^ 2 := by
    rw [← integral_const_mul]
    refine setIntegral_mono_on
      (((hp_cont.mul hf0_cont).continuousOn.integrableOn_compact
        hΩ.isBounded.isCompact_closure).mono_set subset_closure)
      ((((hp_cont.mul hgn_cont).continuousOn.integrableOn_compact
        hΩ.isBounded.isCompact_closure).mono_set subset_closure).const_mul M_ψ)
      Ω.isOpen.measurableSet fun z hz ↦ ?_
    have hp_nn := neumannHeatKernel_nonneg S hρ_cd hρ_pos hρ_zero hρ_neg hρ_norm hτ_pos hx
      (subset_closure hz)
    have hψ_z := (hψ_bd z (subset_closure hz)).2
    dsimp only [f₀]
    calc neumannHeatKernel S τ x z *
          (ψ z * ‖gradient (fun w ↦ neumannHeatKernel S s₀ w y) z‖ ^ 2)
        ≤ neumannHeatKernel S τ x z *
            (M_ψ * ‖gradient (fun w ↦ neumannHeatKernel S s₀ w y) z‖ ^ 2) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hψ_z (sq_nonneg _)) hp_nn
      _ = M_ψ * (neumannHeatKernel S τ x z *
            ‖gradient (fun w ↦ neumannHeatKernel S s₀ w y) z‖ ^ 2) := by ring
  have hexp_pos : 0 < Real.exp (-α * τ) := Real.exp_pos _
  have hexp_α : Real.exp (α * τ) ≤ Real.exp α := Real.exp_le_exp.mpr (by nlinarith)
  have hstep : Real.exp (-α * τ) * ‖gradient (fun w ↦ neumannHeatKernel S t w y) x‖ ^ 2 ≤
      M_ψ * ∫ z in (Ω : Set _), neumannHeatKernel S τ x z *
        ‖gradient (fun w ↦ neumannHeatKernel S s₀ w y) z‖ ^ 2 := by
    have hψx := (hψ_bd x hx).1
    have h1 : Real.exp (-α * τ) * ‖gradient (fun w ↦ neumannHeatKernel S t w y) x‖ ^ 2 ≤
        Real.exp (-α * τ) * ψ x * ‖gradient (fun w ↦ neumannHeatKernel S t w y) x‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hexp_pos.le hψx) (sq_nonneg _)
    exact h1.trans (hxτ.trans hle_int)
  have hmul := mul_le_mul_of_nonneg_left hstep (Real.exp_pos (α * τ)).le
  have hl : Real.exp (α * τ) *
      (Real.exp (-α * τ) * ‖gradient (fun w ↦ neumannHeatKernel S t w y) x‖ ^ 2) =
      ‖gradient (fun w ↦ neumannHeatKernel S t w y) x‖ ^ 2 := by
    rw [← mul_assoc, ← Real.exp_add, show α * τ + -α * τ = 0 by ring, Real.exp_zero, one_mul]
  rw [hl] at hmul
  have hint_nn : 0 ≤ ∫ z in (Ω : Set _), neumannHeatKernel S τ x z *
      ‖gradient (fun w ↦ neumannHeatKernel S s₀ w y) z‖ ^ 2 :=
    setIntegral_nonneg Ω.isOpen.measurableSet fun z hz ↦
      mul_nonneg (neumannHeatKernel_nonneg S hρ_cd hρ_pos hρ_zero hρ_neg hρ_norm hτ_pos hx
        (subset_closure hz)) (sq_nonneg _)
  calc ‖gradient (fun w ↦ neumannHeatKernel S t w y) x‖ ^ 2
      ≤ Real.exp (α * τ) * (M_ψ * ∫ z in (Ω : Set _), neumannHeatKernel S τ x z *
          ‖gradient (fun w ↦ neumannHeatKernel S s₀ w y) z‖ ^ 2) := hmul
    _ ≤ Real.exp α * (M_ψ * ∫ z in (Ω : Set _), neumannHeatKernel S τ x z *
          ‖gradient (fun w ↦ neumannHeatKernel S s₀ w y) z‖ ^ 2) :=
        mul_le_mul_of_nonneg_right hexp_α (by positivity)
    _ = M_ψ * Real.exp α * ∫ z in (Ω : Set _), neumannHeatKernel S τ x z *
          ‖gradient (fun w ↦ neumannHeatKernel S s₀ w y) z‖ ^ 2 := by ring

/-- **Small-time `L¹` column bound for `∇_x p(t, x, y)`** (`0 < t ≤ 1`):
`∫_Ω ‖∇_x p(t, x, y)‖ dx ≤ C_col t^{-1/2}` uniformly for `y ∈ closure Ω`. -/
theorem exists_integral_norm_gradient_neumannHeatKernel_col_bound (S : NeumannEigenbasis hn Ω hΩ ρ)
    (hρ_cd : ContDiff ℝ ∞ ρ) (hρ_pos : ∀ x ∈ (Ω : Set _), 0 < ρ x)
    (hρ_zero : ∀ x ∈ frontier (Ω : Set _), ρ x = 0)
    (hρ_neg : ∀ x ∈ (closure (Ω : Set _))ᶜ, ρ x < 0)
    (hρ_norm : ∀ x ∈ frontier (Ω : Set _), ‖gradient ρ x‖ = 1) :
    ∃ C_col : ℝ, 0 < C_col ∧
      ∀ {t : ℝ}, 0 < t → t ≤ 1 → ∀ y ∈ closure (Ω : Set (EuclideanSpace ℝ (Fin n))),
        ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
            ‖gradient (fun z ↦ neumannHeatKernel S t z y) x‖ ≤
          C_col * t ^ (-(1 : ℝ) / 2) := by
  obtain ⟨κ, ψ, M_ψ, α, _, hMψ_ge1, hα_nn, hψ_cd, hκ_bd, hψ_bd, hψ_bc, hα_bd⟩ :=
    exists_bochner_barrier hΩ.isSmoothBoundedDomain hρ_cd hρ_pos hρ_zero hρ_norm
  obtain ⟨C_G, hCG_pos, hG⟩ := exists_neumannHeatKernel_gaussian_bound S hρ_cd hρ_pos hρ_zero
    hρ_neg hρ_norm
  obtain ⟨C_exp, hCexp_pos, hExp⟩ := exists_integral_exp_dist_neumannHeatKernel_le S hρ_cd hρ_pos
    hρ_zero hρ_neg hρ_norm 2
  let C_E : ℝ := C_G * (2 : ℝ) ^ ((n : ℝ) / 2) * Real.exp 2 * C_exp
  have hCE_pos : 0 < C_E := by dsimp only [C_E]; positivity
  let C_W : ℝ := M_ψ * Real.exp α * C_exp * (8 * C_E)
  have hCW_pos : 0 < C_W := by dsimp only [C_W]; positivity
  let C_col : ℝ := Real.sqrt (C_W * (Real.sqrt (n : ℝ)) ^ n)
  have hCcol_pos : 0 < C_col := by dsimp only [C_col]; positivity
  refine ⟨C_col, hCcol_pos, fun {t} ht ht1 y hy ↦ ?_⟩
  let φ : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ Real.sqrt (‖x - y‖ ^ 2 + t) / Real.sqrt t
  obtain ⟨hφ_cd, _, hφ_ge, _, hφ_lip⟩ := regDistWeight_props ht y
  obtain ⟨s₀, hs₀_mem, hgrad_s0⟩ := exists_weighted_grad_energy_slice S hρ_cd hρ_pos hρ_zero
    hρ_neg hρ_norm hCG_pos hG hExp ht ht1 hy
  have hs₀_pos : 0 < s₀ := by linarith [hs₀_mem.1]
  have hs₀_lt_t : s₀ < t := by linarith [hs₀_mem.2]
  let τ : ℝ := t - s₀
  have hτ_pos : 0 < τ := by dsimp only [τ]; linarith
  have hτ_le1 : τ ≤ 1 := by dsimp only [τ]; linarith [hs₀_mem.1]
  have hτ_lt_t : τ < t := by dsimp only [τ]; linarith [hs₀_mem.1]
  have hboch_pt : ∀ x ∈ closure (Ω : Set _),
      ‖gradient (fun w ↦ neumannHeatKernel S t w y) x‖ ^ 2 ≤
        M_ψ * Real.exp α *
          ∫ z in (Ω : Set _), neumannHeatKernel S τ x z *
            ‖gradient (fun w ↦ neumannHeatKernel S s₀ w y) z‖ ^ 2 := fun x hx ↦
    norm_sq_gradient_kernel_le_bochner S hρ_cd hρ_pos hρ_zero hρ_neg hρ_norm hMψ_ge1 hα_nn
      hψ_cd hκ_bd hψ_bd hψ_bc hα_bd hs₀_pos hs₀_lt_t hτ_le1 y hx
  let μ : Measure (EuclideanSpace ℝ (Fin n)) := volume.restrict (Ω : Set _)
  have hfin : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hΩ.isBounded.measure_lt_top.ne
  -- Propagate weighted `L²` gradient bound from `s₀` to `t` via Fubini.
  have hweighted_t : ∫ x in (Ω : Set _),
      Real.exp (2 * φ x) * ‖gradient (fun w ↦ neumannHeatKernel S t w y) x‖ ^ 2 ≤
        C_W * t ^ (-1 - (n : ℝ) / 2) := by
    let K : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ := fun x z ↦
      Real.exp (2 * ‖x - z‖ / Real.sqrt τ) * neumannHeatKernel S τ x z *
        (Real.exp (2 * φ z) * ‖gradient (fun w ↦ neumannHeatKernel S s₀ w y) z‖ ^ 2)
    have hK_cont : Continuous (Function.uncurry K) := by
      have hc1 : Continuous (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
          Real.exp (2 * ‖p.1 - p.2‖ / Real.sqrt τ)) :=
        Real.continuous_exp.comp
          ((continuous_const.mul (continuous_fst.sub continuous_snd).norm).div_const _)
      have hc2 : Continuous (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
          neumannHeatKernel S τ p.1 p.2) :=
        (contDiff_neumannHeatKernel_uncurry_space S hτ_pos).continuous
      have hc3 : Continuous (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
          Real.exp (2 * φ p.2) * ‖gradient (fun w ↦ neumannHeatKernel S s₀ w y) p.2‖ ^ 2) :=
        ((((contDiff_const (c := (2 : ℝ))).mul hφ_cd).exp.continuous.comp continuous_snd).mul
          ((((InnerProductSpace.toDual ℝ _).symm.continuous.comp
            ((contDiff_neumannHeatKernel_left S hs₀_pos y).continuous_fderiv
              (by simp))).norm.pow 2).comp continuous_snd))
      exact (hc1.mul hc2).mul hc3
    have hK_int : Integrable (Function.uncurry K) (μ.prod μ) := by
      have hK_cpt : IsCompact
          (closure (Ω : Set (EuclideanSpace ℝ (Fin n))) ×ˢ
            closure (Ω : Set (EuclideanSpace ℝ (Fin n)))) :=
        hΩ.isBounded.isCompact_closure.prod hΩ.isBounded.isCompact_closure
      obtain ⟨MK, hMK⟩ := hK_cpt.exists_bound_of_continuousOn hK_cont.continuousOn
      refine Integrable.of_bound hK_cont.aestronglyMeasurable MK ?_
      have hmem : ∀ᵐ p ∂(μ.prod μ), p ∈ (Ω : Set _) ×ˢ (Ω : Set _) :=
        (Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem Ω.isOpen.measurableSet)).and
          (Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem Ω.isOpen.measurableSet))
      filter_upwards [hmem] with p hp
      exact hMK p ⟨subset_closure hp.1, subset_closure hp.2⟩
    have hgnt_cont : Continuous (fun x ↦
        Real.exp (2 * φ x) * ‖gradient (fun w ↦ neumannHeatKernel S t w y) x‖ ^ 2) :=
      ((contDiff_const (c := (2 : ℝ))).mul hφ_cd).exp.continuous.mul
        (((InnerProductSpace.toDual ℝ _).symm.continuous.comp
          ((contDiff_neumannHeatKernel_left S ht y).continuous_fderiv (by simp))).norm.pow 2)
    have hlhs_int : IntegrableOn
        (fun x ↦ Real.exp (2 * φ x) * ‖gradient (fun w ↦ neumannHeatKernel S t w y) x‖ ^ 2)
        (Ω : Set _) :=
      (hgnt_cont.continuousOn.integrableOn_compact hΩ.isBounded.isCompact_closure).mono_set
        subset_closure
    have hpt_x : ∀ x ∈ (Ω : Set _),
        Real.exp (2 * φ x) * ‖gradient (fun w ↦ neumannHeatKernel S t w y) x‖ ^ 2 ≤
          M_ψ * Real.exp α * ∫ z in (Ω : Set _), K x z := fun x hx ↦ by
      have h1 := mul_le_mul_of_nonneg_left (hboch_pt x (subset_closure hx))
        (Real.exp_pos (2 * φ x)).le
      refine h1.trans ?_
      have hrewI : Real.exp (2 * φ x) * (M_ψ * Real.exp α *
            ∫ z in (Ω : Set _), neumannHeatKernel S τ x z *
              ‖gradient (fun w ↦ neumannHeatKernel S s₀ w y) z‖ ^ 2) =
          M_ψ * Real.exp α * (Real.exp (2 * φ x) *
            ∫ z in (Ω : Set _), neumannHeatKernel S τ x z *
              ‖gradient (fun w ↦ neumannHeatKernel S s₀ w y) z‖ ^ 2) := by ring
      rw [hrewI, ← integral_const_mul]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have hsub1 : IntegrableOn (fun z ↦ Real.exp (2 * φ x) *
            (neumannHeatKernel S τ x z * ‖gradient (fun w ↦ neumannHeatKernel S s₀ w y) z‖ ^ 2))
          (Ω : Set _) :=
        (((((contDiff_neumannHeatKernel_uncurry_space S hτ_pos).continuous.comp
          (continuous_const.prodMk continuous_id)).mul
          (((InnerProductSpace.toDual ℝ _).symm.continuous.comp
            ((contDiff_neumannHeatKernel_left S hs₀_pos y).continuous_fderiv
              (by simp))).norm.pow 2)).continuousOn.integrableOn_compact
          hΩ.isBounded.isCompact_closure).mono_set subset_closure).const_mul _
      have hsub2 : IntegrableOn (fun z ↦ K x z) (Ω : Set _) :=
        ((hK_cont.comp (continuous_const.prodMk continuous_id)).continuousOn.integrableOn_compact
          hΩ.isBounded.isCompact_closure).mono_set subset_closure
      refine setIntegral_mono_on hsub1 hsub2 Ω.isOpen.measurableSet fun z hz ↦ ?_
      have hp_nn := neumannHeatKernel_nonneg S hρ_cd hρ_pos hρ_zero hρ_neg hρ_norm hτ_pos
        (subset_closure hx) (subset_closure hz)
      have hexp_tri : Real.exp (2 * φ x) ≤
          Real.exp (2 * ‖x - z‖ / Real.sqrt τ) * Real.exp (2 * φ z) := by
        rw [← Real.exp_add]
        refine Real.exp_le_exp.mpr ?_
        have hsr : Real.sqrt τ ≤ Real.sqrt t := Real.sqrt_le_sqrt hτ_lt_t.le
        have hdiv : 2 * ‖x - z‖ / Real.sqrt t ≤ 2 * ‖x - z‖ / Real.sqrt τ :=
          div_le_div_of_nonneg_left (by positivity) (Real.sqrt_pos.mpr hτ_pos) hsr
        have hrew_m : 2 * (‖x - z‖ / Real.sqrt t) = 2 * ‖x - z‖ / Real.sqrt t := by ring
        linarith [hφ_lip x z]
      dsimp only [K]
      calc Real.exp (2 * φ x) *
            (neumannHeatKernel S τ x z * ‖gradient (fun w ↦ neumannHeatKernel S s₀ w y) z‖ ^ 2)
          ≤ (Real.exp (2 * ‖x - z‖ / Real.sqrt τ) * Real.exp (2 * φ z)) *
              (neumannHeatKernel S τ x z * ‖gradient (fun w ↦ neumannHeatKernel S s₀ w y) z‖ ^ 2) :=
            mul_le_mul_of_nonneg_right hexp_tri (mul_nonneg hp_nn (sq_nonneg _))
        _ = Real.exp (2 * ‖x - z‖ / Real.sqrt τ) * neumannHeatKernel S τ x z *
              (Real.exp (2 * φ z) *
                ‖gradient (fun w ↦ neumannHeatKernel S s₀ w y) z‖ ^ 2) := by ring
    have houter_int : Integrable (fun x ↦ ∫ z, K x z ∂μ) μ := hK_int.integral_prod_left
    have hswap : ∫ x, (∫ z, K x z ∂μ) ∂μ = ∫ z, (∫ x, K x z ∂μ) ∂μ :=
      integral_integral_swap hK_int
    have hinner_le : ∫ z, (∫ x, K x z ∂μ) ∂μ ≤
        C_exp * ∫ z in (Ω : Set _),
          Real.exp (2 * φ z) * ‖gradient (fun w ↦ neumannHeatKernel S s₀ w y) z‖ ^ 2 := by
      rw [← integral_const_mul]
      refine setIntegral_mono_on hK_int.integral_prod_right
        ((((((contDiff_const (c := (2 : ℝ))).mul hφ_cd).exp.continuous.mul
          (((InnerProductSpace.toDual ℝ _).symm.continuous.comp
            ((contDiff_neumannHeatKernel_left S hs₀_pos y).continuous_fderiv
              (by simp))).norm.pow 2)).continuousOn.integrableOn_compact
          hΩ.isBounded.isCompact_closure).mono_set subset_closure).const_mul C_exp)
        Ω.isOpen.measurableSet fun z hz ↦ ?_
      have hfac : ∫ x, K x z ∂μ =
          (∫ x in (Ω : Set _), Real.exp (2 * ‖x - z‖ / Real.sqrt τ) * neumannHeatKernel S τ x z) *
            (Real.exp (2 * φ z) * ‖gradient (fun w ↦ neumannHeatKernel S s₀ w y) z‖ ^ 2) := by
        dsimp only [K, μ]; rw [integral_mul_const]
      rw [hfac]
      exact mul_le_mul_of_nonneg_right (hExp hτ_pos hτ_le1 z (subset_closure hz)) (by positivity)
    calc ∫ x in (Ω : Set _),
          Real.exp (2 * φ x) * ‖gradient (fun w ↦ neumannHeatKernel S t w y) x‖ ^ 2
        ≤ ∫ x in (Ω : Set _), M_ψ * Real.exp α * ∫ z in (Ω : Set _), K x z :=
          setIntegral_mono_on hlhs_int (houter_int.const_mul _) Ω.isOpen.measurableSet hpt_x
      _ = M_ψ * Real.exp α * ∫ x, (∫ z, K x z ∂μ) ∂μ := integral_const_mul _ _
      _ = M_ψ * Real.exp α * ∫ z, (∫ x, K x z ∂μ) ∂μ := by rw [hswap]
      _ ≤ M_ψ * Real.exp α * (C_exp * ∫ z in (Ω : Set _),
            Real.exp (2 * φ z) * ‖gradient (fun w ↦ neumannHeatKernel S s₀ w y) z‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hinner_le (by positivity)
      _ ≤ M_ψ * Real.exp α * (C_exp * ((8 * C_E) * t ^ (-1 - (n : ℝ) / 2))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hgrad_s0 hCexp_pos.le)
            (by positivity)
      _ = C_W * t ^ (-1 - (n : ℝ) / 2) := by dsimp only [C_W]; ring
  -- Cauchy–Schwarz on `Ω` combined with `integral_exp_neg_dist_le`.
  let f1 : EuclideanSpace ℝ (Fin n) → ℝ :=
    fun x ↦ Real.exp (φ x) * ‖gradient (fun w ↦ neumannHeatKernel S t w y) x‖
  let f2 : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ Real.exp (-φ x)
  have hf1_cont : Continuous f1 :=
    (Real.continuous_exp.comp hφ_cd.continuous).mul
      ((InnerProductSpace.toDual ℝ _).symm.continuous.comp
        ((contDiff_neumannHeatKernel_left S ht y).continuous_fderiv (by simp))).norm
  have hf2_cont : Continuous f2 := Real.continuous_exp.comp hφ_cd.continuous.neg
  have hf1_mem : MemLp f1 2 μ := by
    obtain ⟨M1, hM1⟩ :=
      hΩ.isBounded.isCompact_closure.exists_bound_of_continuousOn hf1_cont.continuousOn
    exact MemLp.of_bound hf1_cont.aestronglyMeasurable M1
      ((ae_restrict_mem Ω.isOpen.measurableSet).mono fun x hx ↦ hM1 x (subset_closure hx))
  have hf2_mem : MemLp f2 2 μ := by
    obtain ⟨M2, hM2⟩ :=
      hΩ.isBounded.isCompact_closure.exists_bound_of_continuousOn hf2_cont.continuousOn
    exact MemLp.of_bound hf2_cont.aestronglyMeasurable M2
      ((ae_restrict_mem Ω.isOpen.measurableSet).mono fun x hx ↦ hM2 x (subset_closure hx))
  have hcs : ∫ x in (Ω : Set _), ‖gradient (fun w ↦ neumannHeatKernel S t w y) x‖ ≤
      Real.sqrt (∫ x in (Ω : Set _), (f1 x) ^ 2) * Real.sqrt (∫ x in (Ω : Set _), (f2 x) ^ 2) := by
    have hprod : (fun x ↦ ‖gradient (fun w ↦ neumannHeatKernel S t w y) x‖) =
        fun x ↦ f1 x * f2 x := funext fun x ↦ by
      dsimp only [f1, f2]
      calc ‖gradient (fun w ↦ neumannHeatKernel S t w y) x‖
          = (Real.exp (φ x) * Real.exp (-φ x)) *
              ‖gradient (fun w ↦ neumannHeatKernel S t w y) x‖ := by
            rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
        _ = Real.exp (φ x) * ‖gradient (fun w ↦ neumannHeatKernel S t w y) x‖ *
              Real.exp (-φ x) := by ring
    rw [hprod]
    have hinner := abs_real_inner_le_norm (hf1_mem.toLp f1) (hf2_mem.toLp f2)
    have hl : ⟪hf1_mem.toLp f1, hf2_mem.toLp f2⟫_ℝ = ∫ x in (Ω : Set _), f1 x * f2 x := by
      rw [L2.inner_def]
      refine integral_congr_ae ((hf1_mem.coeFn_toLp.and hf2_mem.coeFn_toLp).mono fun x hx ↦ ?_)
      dsimp only; rw [hx.1, hx.2]; simp [RCLike.inner_apply, mul_comm]
    have hn1 : ‖hf1_mem.toLp f1‖ = Real.sqrt (∫ x in (Ω : Set _), (f1 x) ^ 2) := by
      rw [← Real.sqrt_sq (norm_nonneg _), ← real_inner_self_eq_norm_sq, L2.inner_def]
      congr 1
      refine integral_congr_ae (hf1_mem.coeFn_toLp.mono fun x hx ↦ ?_)
      dsimp only; rw [hx, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
    have hn2 : ‖hf2_mem.toLp f2‖ = Real.sqrt (∫ x in (Ω : Set _), (f2 x) ^ 2) := by
      rw [← Real.sqrt_sq (norm_nonneg _), ← real_inner_self_eq_norm_sq, L2.inner_def]
      congr 1
      refine integral_congr_ae (hf2_mem.coeFn_toLp.mono fun x hx ↦ ?_)
      dsimp only; rw [hx, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
    rw [hl, hn1, hn2] at hinner
    exact (le_abs_self _).trans hinner
  have hf1_sq : ∫ x in (Ω : Set _), (f1 x) ^ 2 ≤ C_W * t ^ (-1 - (n : ℝ) / 2) := by
    have heq : (fun x ↦ (f1 x) ^ 2) =
        fun x ↦ Real.exp (2 * φ x) * ‖gradient (fun w ↦ neumannHeatKernel S t w y) x‖ ^ 2 :=
      funext fun x ↦ by
        dsimp only [f1]; rw [mul_pow, ← Real.exp_nat_mul]; push_cast; rfl
    rw [heq]; exact hweighted_t
  have hf2_sq : ∫ x in (Ω : Set _), (f2 x) ^ 2 ≤ (Real.sqrt (n : ℝ)) ^ n * t ^ ((n : ℝ) / 2) := by
    have hpt : ∀ x ∈ (Ω : Set _), (f2 x) ^ 2 ≤ Real.exp (-2 * ‖x - y‖ / Real.sqrt t) := fun x _ ↦ by
      dsimp only [f2]
      rw [← Real.exp_nat_mul]
      refine Real.exp_le_exp.mpr ?_
      push_cast
      have hrew : -2 * ‖x - y‖ / Real.sqrt t = -(2 * (‖x - y‖ / Real.sqrt t)) := by ring
      linarith [hφ_ge x]
    have hint2 : IntegrableOn (fun x ↦ (f2 x) ^ 2) (Ω : Set _) :=
      ((hf2_cont.pow 2).continuousOn.integrableOn_compact hΩ.isBounded.isCompact_closure).mono_set
        subset_closure
    have hint_e : IntegrableOn (fun x ↦ Real.exp (-2 * ‖x - y‖ / Real.sqrt t)) (Ω : Set _) :=
      ((Real.continuous_exp.comp
        ((continuous_const.mul (continuous_id.sub continuous_const).norm).div_const _)).continuousOn
        |>.integrableOn_compact hΩ.isBounded.isCompact_closure).mono_set subset_closure
    exact (setIntegral_mono_on hint2 hint_e Ω.isOpen.measurableSet hpt).trans
      (integral_exp_neg_dist_le n hn ht y (Ω : Set _))
  calc ∫ x in (Ω : Set _), ‖gradient (fun w ↦ neumannHeatKernel S t w y) x‖
      ≤ Real.sqrt (∫ x in (Ω : Set _), (f1 x) ^ 2) *
          Real.sqrt (∫ x in (Ω : Set _), (f2 x) ^ 2) := hcs
    _ ≤ Real.sqrt (C_W * t ^ (-1 - (n : ℝ) / 2)) *
          Real.sqrt ((Real.sqrt (n : ℝ)) ^ n * t ^ ((n : ℝ) / 2)) :=
        mul_le_mul (Real.sqrt_le_sqrt hf1_sq) (Real.sqrt_le_sqrt hf2_sq)
          (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    _ = Real.sqrt ((C_W * t ^ (-1 - (n : ℝ) / 2)) *
          ((Real.sqrt (n : ℝ)) ^ n * t ^ ((n : ℝ) / 2))) :=
        (Real.sqrt_mul (by positivity) _).symm
    _ = C_col * t ^ (-(1 : ℝ) / 2) := by
        have ht_comb : t ^ (-1 - (n : ℝ) / 2) * t ^ ((n : ℝ) / 2) = t ^ (-1 : ℝ) := by
          rw [← Real.rpow_add ht]; congr 1; ring
        have hinner_eq : (C_W * t ^ (-1 - (n : ℝ) / 2)) *
            ((Real.sqrt (n : ℝ)) ^ n * t ^ ((n : ℝ) / 2)) =
            (C_W * (Real.sqrt (n : ℝ)) ^ n) * t ^ (-1 : ℝ) := by
          calc (C_W * t ^ (-1 - (n : ℝ) / 2)) * ((Real.sqrt (n : ℝ)) ^ n * t ^ ((n : ℝ) / 2))
              = (C_W * (Real.sqrt (n : ℝ)) ^ n) * (t ^ (-1 - (n : ℝ) / 2) * t ^ ((n : ℝ) / 2)) := by
                ring
            _ = (C_W * (Real.sqrt (n : ℝ)) ^ n) * t ^ (-1 : ℝ) := by rw [ht_comb]
        rw [hinner_eq, Real.sqrt_mul (by positivity)]
        dsimp only [C_col]
        congr 1
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul ht.le]
        congr 1; ring

end ColumnGradientBound

end TauCeti.PDE
end
end
