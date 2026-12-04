module

public import PaperLib.Analysis.PDE.ParabolicBMO.UnitCylinderEstimate

import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.MeasureTheory.Integral.Average

/-!
# Scale-Invariant Interior $L^p \to L^\infty$ Parabolic Estimates

For classical $C^{2,1}$ solutions $w$ of $\partial_t w - \kappa \Delta w = f$ ($\kappa > 0$) on a
backward parabolic cylinder $Q_r^-(t_0, x_0) = (t_0 - r^2, t_0) \times B_r(x_0)$ in
$\mathbb{R} \times \mathbb{R}^d$ ($d \ge 1$) with $p > (d + 2) / 2$, this module proves the
scale-invariant interior $L^p \to L^\infty$ estimates (pointwise and essential-supremum forms),
caloric specializations, universal constant lower bound `1 ≤ interiorHeatConst d p κ`, and concrete
non-constant quadratic caloric polynomial benchmark `quadraticCaloric`.

## Main declarations

* `PaperLib.ParabolicBMO.abs_le_interiorHeatConst_mul_of_isParabolicC21On`: pointwise interior
  $L^p \to L^\infty$ estimate on $Q_{r/2}^-(t_0, x_0)$.
* `PaperLib.ParabolicBMO.eLpNorm_top_le_interiorHeatConst_mul_of_isParabolicC21On`:
  essential-supremum (`eLpNorm · ⊤`) interior $L^p \to L^\infty$ estimate on $Q_{r/2}^-(t_0, x_0)$.
* `PaperLib.ParabolicBMO.abs_le_interiorHeatConst_mul_of_caloric`,
  `PaperLib.ParabolicBMO.eLpNorm_top_le_interiorHeatConst_mul_of_caloric`: homogeneous caloric
  ($f = 0$) interior $L^p$ mean-value bounds.
* `PaperLib.ParabolicBMO.one_le_interiorHeatConst`: universal sharpness lower bound
  `1 ≤ interiorHeatConst d p κ`.
* `PaperLib.ParabolicBMO.quadraticCaloric`,
  `PaperLib.ParabolicBMO.abs_quadraticCaloric_le_interiorHeatConst_mul`: non-constant quadratic
  caloric polynomial benchmark.
-/

public section

noncomputable section

namespace PaperLib.ParabolicBMO

open Filter InnerProductSpace Laplacian MeasureTheory Metric Module Real Set Topology
open scoped ContDiff Nat NNReal RealInnerProductSpace

private abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin d)

private abbrev unitCyl (d : ℕ) : Set (ℝ × Space d) := Set.Ioo (-1) 0 ×ˢ Metric.ball 0 1

private lemma setAverage_nonneg_of_nonneg {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {s : Set X} {f : X → ℝ} (hf : ∀ x, 0 ≤ f x) :
    0 ≤ ⨍ x in s, f x ∂μ := by
  rw [setAverage_eq]; exact smul_nonneg (by positivity) (integral_nonneg hf)


private lemma volume_unitCylinder (d : ℕ) :
    volume (unitCyl d) = volume (Metric.ball (0 : Space d) 1) := by
  rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo]; norm_num


section GeneralCylinderEstimate

private lemma memLp_comp_preimage_of_map_eq_smul {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] {μ : Measure X} {ν : Measure Y}
    {e : X ≃ᵐ Y} {a : ENNReal} (he : μ.map e = a • ν) (ha' : a ≠ ⊤)
    {p : ℝ} (hp0 : 0 < p) {g : Y → ℝ} {S : Set Y}
    (hg : MemLp g (ENNReal.ofReal p) (ν.restrict S)) :
    MemLp (g ∘ e) (ENNReal.ofReal p) (μ.restrict (e ⁻¹' S)) := by
  have hmap : (μ.restrict (e ⁻¹' S)).map e = a • ν.restrict S := by
    rw [← e.measurableEmbedding.restrict_map, he, Measure.restrict_smul]
  have haem : AEStronglyMeasurable (g ∘ e) (μ.restrict (e ⁻¹' S)) :=
    hg.aestronglyMeasurable.comp_quasiMeasurePreserving
      ⟨e.measurable.aemeasurable, by rw [hmap]; exact Measure.smul_absolutelyContinuous⟩
  have hp_ne0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp0).ne'
  rw [MemLp, eLpNorm_eq_lintegral_rpow_eNorm_toReal hp_ne0 ENNReal.ofReal_ne_top haem,
    ENNReal.toReal_ofReal hp0.le]
  change (∫⁻ x in e ⁻¹' S, ‖g (e x)‖ₑ ^ p ∂μ) ^ (1 / p) < ⊤
  rw [TauCeti.setLIntegral_comp_preimage_of_map_eq_smul he (fun w ↦ ‖g w‖ₑ ^ p) S]
  have hlt : ∫⁻ w in S, ‖g w‖ₑ ^ p ∂ν < ⊤ := by
    have heq := eLpNorm_eq_lintegral_rpow_eNorm_toReal hp_ne0 ENNReal.ofReal_ne_top
      hg.aestronglyMeasurable
    rw [ENNReal.toReal_ofReal hp0.le] at heq
    exact (ENNReal.rpow_lt_top_iff_of_pos (one_div_pos.mpr hp0)).mp (heq ▸ hg.eLpNorm_lt_top)
  exact ENNReal.rpow_lt_top_of_nonneg (one_div_nonneg.mpr hp0.le) (ENNReal.mul_ne_top ha' hlt.ne)

/-- **Interior $L^p \to L^\infty$ Heat Estimate** (pointwise form): if $p > (d + 2) / 2$,
$\kappa > 0$, $r > 0$, and $w \in C^{2,1}(Q_r^-(t_0, x_0))$ solves
$\partial_t w - \kappa \Delta w = f$ on $Q_r^-(t_0, x_0) = (t_0 - r^2, t_0) \times B_r(x_0)$
with $w, f \in L^p(Q_r^-(t_0, x_0))$, then every $(t, x) \in Q_{r/2}^-(t_0, x_0)$ satisfies
$$|w(t, x)| \le C(d, p, \kappa)\left[
  \left(\fint_{Q_r^-(t_0, x_0)} |w|^p\right)^{1/p}
  + r^2 \left(\fint_{Q_r^-(t_0, x_0)} |f|^p\right)^{1/p}\right].$$ -/
theorem abs_le_interiorHeatConst_mul_of_isParabolicC21On
    {d : ℕ} [NeZero d] {p κ r t₀ : ℝ} {x₀ : EuclideanSpace ℝ (Fin d)}
    (hp : ((d : ℝ) + 2) / 2 < p) (hκ : 0 < κ) (hr : 0 < r)
    {w f : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hw_reg : IsParabolicC21On w (Set.Ioo (t₀ - r ^ 2) t₀ ×ˢ Metric.ball x₀ r))
    (hpde : ∀ t ∈ Set.Ioo (t₀ - r ^ 2) t₀, ∀ x ∈ Metric.ball x₀ r,
      deriv (fun s ↦ w s x) t - κ * (Δ (w t)) x = f t x)
    (hw_lp : MemLp (Function.uncurry w) (ENNReal.ofReal p)
      (volume.restrict (Set.Ioo (t₀ - r ^ 2) t₀ ×ˢ Metric.ball x₀ r)))
    (hf_lp : MemLp (Function.uncurry f) (ENNReal.ofReal p)
      (volume.restrict (Set.Ioo (t₀ - r ^ 2) t₀ ×ˢ Metric.ball x₀ r)))
    {t : ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (ht : t ∈ Set.Ioo (t₀ - (r / 2) ^ 2) t₀) (hx : x ∈ Metric.ball x₀ (r / 2)) :
    |w t x| ≤ interiorHeatConst d p κ *
      ((⨍ z in Set.Ioo (t₀ - r ^ 2) t₀ ×ˢ Metric.ball x₀ r, |w z.1 z.2| ^ p) ^ (1 / p) +
        r ^ 2 *
          (⨍ z in Set.Ioo (t₀ - r ^ 2) t₀ ×ˢ Metric.ball x₀ r, |f z.1 z.2| ^ p) ^ (1 / p)) := by
  let Q_r : Set (ℝ × Space d) := Set.Ioo (t₀ - r ^ 2) t₀ ×ˢ Metric.ball x₀ r
  have hr2 : 0 < r ^ 2 := sq_pos_of_pos hr
  have hd1 : 1 ≤ d := Nat.one_le_iff_ne_zero.mpr (NeZero.ne d)
  have hd_real : (1 : ℝ) ≤ d := by exact_mod_cast hd1
  have hp0 : 0 < p := by linarith
  let e_t : ℝ ≃ᵐ ℝ :=
    (MeasurableEquiv.smul₀ (r ^ 2) hr2.ne').trans (MeasurableEquiv.addLeft t₀)
  let e_x : Space d ≃ᵐ Space d :=
    (MeasurableEquiv.smul₀ r hr.ne').trans (MeasurableEquiv.addLeft x₀)
  let e : ℝ × Space d ≃ᵐ ℝ × Space d := e_t.prodCongr e_x
  have he_apply : ∀ z : ℝ × Space d, e z = (t₀ + r ^ 2 * z.1, x₀ + r • z.2) := fun _ ↦ rfl
  have hpre : e ⁻¹' Q_r = unitCyl d := by
    ext ⟨s, y⟩
    simp only [mem_preimage, he_apply, Q_r, unitCyl, mem_prod, mem_Ioo, mem_ball,
      dist_self_add_left, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos hr]
    exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ ↦ ⟨⟨by nlinarith, by nlinarith⟩, by nlinarith⟩,
      fun ⟨⟨h1, h2⟩, h3⟩ ↦ ⟨⟨by nlinarith, by nlinarith⟩, by nlinarith⟩⟩
  let a_t : ENNReal := ENNReal.ofReal |((r ^ 2) ^ finrank ℝ ℝ)⁻¹|
  let a_x : ENNReal := ENNReal.ofReal |(r ^ finrank ℝ (Space d))⁻¹|
  have het : (volume : Measure ℝ).map e_t = a_t • volume := by
    have hm := Measure.map_map (MeasurableEquiv.addLeft t₀).measurable
      (MeasurableEquiv.smul₀ (r ^ 2) hr2.ne').measurable (μ := (volume : Measure ℝ))
    dsimp only [e_t, a_t]
    rw [MeasurableEquiv.coe_trans, ← hm, MeasurableEquiv.coe_smul₀,
      Measure.map_addHaar_smul volume hr2.ne']
    simp [map_add_left_eq_self]
  have hex : (volume : Measure (Space d)).map e_x = a_x • volume := by
    have hm := Measure.map_map (MeasurableEquiv.addLeft x₀).measurable
      (MeasurableEquiv.smul₀ r hr.ne').measurable (μ := (volume : Measure (Space d)))
    dsimp only [e_x, a_x]
    rw [MeasurableEquiv.coe_trans, ← hm, MeasurableEquiv.coe_smul₀,
      Measure.map_addHaar_smul volume hr.ne']
    simp [map_add_left_eq_self]
  have he_map : (volume : Measure (ℝ × Space d)).map e = (a_t * a_x) • volume := by
    have hcoe : (e : ℝ × Space d → ℝ × Space d) = Prod.map e_t e_x := rfl
    have hprod_smul : (a_t • (volume : Measure ℝ)).prod (a_x • (volume : Measure (Space d))) =
        (a_t * a_x) • ((volume : Measure ℝ).prod (volume : Measure (Space d))) := by
      ext S hS
      rw [Measure.prod_apply hS, smul_apply, Measure.prod_apply hS]
      simp only [smul_apply, smul_eq_mul, lintegral_smul_measure]
      rw [lintegral_const_mul _ (measurable_measure_prodMk_left hS), mul_assoc]
    rw [hcoe, Measure.volume_eq_prod, ← Measure.map_prod_map _ _ e_t.measurable e_x.measurable,
      het, hex, hprod_smul, ← Measure.volume_eq_prod]
  have ha_ne0 : a_t * a_x ≠ 0 :=
    mul_ne_zero
      (ENNReal.ofReal_pos.mpr (abs_pos.mpr (inv_ne_zero (pow_ne_zero _ hr2.ne')))).ne'
      (ENNReal.ofReal_pos.mpr (abs_pos.mpr (inv_ne_zero (pow_ne_zero _ hr.ne')))).ne'
  have ha_top : a_t * a_x ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  let W : ℝ → Space d → ℝ := fun s y ↦ w (t₀ + r ^ 2 * s) (x₀ + r • y)
  let F : ℝ → Space d → ℝ := fun s y ↦ r ^ 2 * f (t₀ + r ^ 2 * s) (x₀ + r • y)
  have hQ₁_maps : ∀ z ∈ unitCyl d, (t₀ + r ^ 2 * z.1, x₀ + r • z.2) ∈ Q_r := by
    intro z hz; rw [← hpre] at hz; exact hz
  have hW_reg : IsParabolicC21On W (unitCyl d) := hw_reg.comp_parabolicScale t₀ r x₀ hQ₁_maps
  have hW_pde : ∀ s ∈ Set.Ioo (-1) 0, ∀ y ∈ Metric.ball (0 : Space d) 1,
      deriv (fun τ ↦ W τ y) s - κ * (Δ (W s)) y = F s y := by
    intro s hs y hy
    have hz_in : (t₀ + r ^ 2 * s, x₀ + r • y) ∈ Q_r := hQ₁_maps (s, y) ⟨hs, hy⟩
    have h1 := (hw_reg.differentiableAt_time hz_in).hasDerivAt
    have h2 : HasDerivAt (fun τ : ℝ ↦ t₀ + r ^ 2 * τ) (r ^ 2) s := by
      simpa using (hasDerivAt_const s t₀).fun_add ((hasDerivAt_id s).const_mul (r ^ 2))
    have hdt : deriv (fun τ ↦ W τ y) s =
        r ^ 2 * deriv (fun τ ↦ w τ (x₀ + r • y)) (t₀ + r ^ 2 * s) := by
      simpa [W, Function.comp_def, mul_comm] using (h1.comp s h2).deriv
    have hlap : (Δ (W s)) y = r ^ 2 * (Δ (w (t₀ + r ^ 2 * s))) (x₀ + r • y) := by
      have hfun : W s = fun y' : Space d ↦ (fun z ↦ w (t₀ + r ^ 2 * s) (z + x₀)) (r • y') := by
        funext y'; simp [W, add_comm]
      rw [hfun, congr_fun (TauCeti.laplacian_comp_smul_right r
        (fun z ↦ w (t₀ + r ^ 2 * s) (z + x₀))) y,
        congr_fun (TauCeti.laplacian_comp_add_right (w (t₀ + r ^ 2 * s)) x₀) (r • y)]
      simp [smul_eq_mul, add_comm]
    rw [hdt, hlap, show κ * (r ^ 2 * (Δ (w (t₀ + r ^ 2 * s))) (x₀ + r • y)) =
        r ^ 2 * (κ * (Δ (w (t₀ + r ^ 2 * s))) (x₀ + r • y)) by ring,
      ← mul_sub (r ^ 2), hpde _ hz_in.1 _ hz_in.2]
  have hW_lp : MemLp (Function.uncurry W) (ENNReal.ofReal p) (volume.restrict (unitCyl d)) := by
    rw [← hpre]; exact memLp_comp_preimage_of_map_eq_smul he_map ha_top hp0 hw_lp
  have hF_lp : MemLp (Function.uncurry F) (ENNReal.ofReal p) (volume.restrict (unitCyl d)) := by
    have hf_comp : MemLp ((Function.uncurry f) ∘ e) (ENNReal.ofReal p)
        (volume.restrict (unitCyl d)) := by
      rw [← hpre]; exact memLp_comp_preimage_of_map_eq_smul he_map ha_top hp0 hf_lp
    exact hf_comp.const_mul (r ^ 2)
  let s_star : ℝ := (t - t₀) / r ^ 2
  let y_star : Space d := r⁻¹ • (x - x₀)
  have hs_star : s_star ∈ Set.Ioo (-1 / 2) 0 :=
    ⟨(lt_div_iff₀ hr2).mpr (by nlinarith [ht.1]), div_neg_of_neg_of_pos (by linarith [ht.2]) hr2⟩
  have hy_star : y_star ∈ Metric.ball (0 : Space d) (1 / 2) := by
    rw [mem_ball_zero_iff]; dsimp only [y_star]
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hr, inv_mul_lt_iff₀ hr, ← dist_eq_norm]
    linarith [mem_ball.mp hx]
  have hunit := abs_le_interiorHeatConst_mul_unit hp hκ hW_reg hW_pde hW_lp hF_lp hs_star hy_star
  have hW_eval : W s_star y_star = w t x := by
    dsimp only [W, s_star, y_star]
    rw [mul_div_cancel₀ _ hr2.ne', add_sub_cancel, smul_inv_smul₀ hr.ne', add_sub_cancel]
  have havg_W : ⨍ z in unitCyl d, |W z.1 z.2| ^ p = ⨍ z in Q_r, |w z.1 z.2| ^ p := by
    rw [← hpre]
    exact TauCeti.setAverage_comp_preimage_of_map_eq_smul he_map ha_ne0 ha_top
      (fun z : ℝ × Space d ↦ |w z.1 z.2| ^ p) Q_r
  have havg_F : (⨍ z in unitCyl d, |F z.1 z.2| ^ p) ^ (1 / p) =
      r ^ 2 * (⨍ z in Q_r, |f z.1 z.2| ^ p) ^ (1 / p) := by
    have hpull : ⨍ z in unitCyl d, |f (e z).1 (e z).2| ^ p = ⨍ z in Q_r, |f z.1 z.2| ^ p := by
      rw [← hpre]
      exact TauCeti.setAverage_comp_preimage_of_map_eq_smul he_map ha_ne0 ha_top
        (fun z : ℝ × Space d ↦ |f z.1 z.2| ^ p) Q_r
    have hcongr : (fun z : ℝ × Space d ↦ |F z.1 z.2| ^ p) =
        fun z ↦ (r ^ 2) ^ p * |f (e z).1 (e z).2| ^ p := by
      funext z; dsimp only [F, e]
      rw [abs_mul, abs_of_pos hr2, mul_rpow hr2.le (abs_nonneg _)]; rfl
    rw [hcongr, average_const_mul, hpull,
      mul_rpow (by positivity) (setAverage_nonneg_of_nonneg fun _ ↦ by positivity),
      ← rpow_mul hr2.le, mul_one_div_cancel hp0.ne', rpow_one]
  rwa [hW_eval, havg_W, havg_F] at hunit

/-- **Interior $L^p \to L^\infty$ Heat Estimate** (`eLpNorm · ⊤` essential-supremum form): on
$Q_{r/2}^-(t_0, x_0) = (t_0 - (r/2)^2, t_0) \times B_{r/2}(x_0)$, the $L^\infty$ norm of a
$C^{2,1}$ solution of $\partial_t w - \kappa \Delta w = f$ is bounded by `interiorHeatConst d p κ`
times the scale-invariant sum of $L^p$ averages on $Q_r^-(t_0, x_0)$. -/
theorem eLpNorm_top_le_interiorHeatConst_mul_of_isParabolicC21On
    {d : ℕ} [NeZero d] {p κ r t₀ : ℝ} {x₀ : EuclideanSpace ℝ (Fin d)}
    (hp : ((d : ℝ) + 2) / 2 < p) (hκ : 0 < κ) (hr : 0 < r)
    {w f : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hw_reg : IsParabolicC21On w (Set.Ioo (t₀ - r ^ 2) t₀ ×ˢ Metric.ball x₀ r))
    (hpde : ∀ t ∈ Set.Ioo (t₀ - r ^ 2) t₀, ∀ x ∈ Metric.ball x₀ r,
      deriv (fun s ↦ w s x) t - κ * (Δ (w t)) x = f t x)
    (hw_lp : MemLp (Function.uncurry w) (ENNReal.ofReal p)
      (volume.restrict (Set.Ioo (t₀ - r ^ 2) t₀ ×ˢ Metric.ball x₀ r)))
    (hf_lp : MemLp (Function.uncurry f) (ENNReal.ofReal p)
      (volume.restrict (Set.Ioo (t₀ - r ^ 2) t₀ ×ˢ Metric.ball x₀ r))) :
    eLpNorm (Function.uncurry w) ⊤
      (volume.restrict (Set.Ioo (t₀ - (r / 2) ^ 2) t₀ ×ˢ Metric.ball x₀ (r / 2))) ≤
      ENNReal.ofReal (interiorHeatConst d p κ *
        ((⨍ z in Set.Ioo (t₀ - r ^ 2) t₀ ×ˢ Metric.ball x₀ r, |w z.1 z.2| ^ p) ^ (1 / p) +
          r ^ 2 *
            (⨍ z in Set.Ioo (t₀ - r ^ 2) t₀ ×ˢ Metric.ball x₀ r, |f z.1 z.2| ^ p) ^ (1 / p))) := by
  have hsub : Set.Ioo (t₀ - (r / 2) ^ 2) t₀ ×ˢ Metric.ball x₀ (r / 2) ⊆
      Set.Ioo (t₀ - r ^ 2) t₀ ×ˢ Metric.ball x₀ r :=
    Set.prod_mono (fun _ ht ↦ ⟨by nlinarith [ht.1], ht.2⟩) (Metric.ball_subset_ball (by linarith))
  have haem := (hw_reg.continuousOn.mono hsub).aestronglyMeasurable (μ := volume)
    (isOpen_Ioo.measurableSet.prod isOpen_ball.measurableSet)
  rw [eLpNorm_exponent_top haem]
  refine eLpNormEssSup_le_of_ae_bound ?_
  filter_upwards [ae_restrict_mem (isOpen_Ioo.measurableSet.prod isOpen_ball.measurableSet)]
    with z hz
  rw [Function.uncurry_apply_pair, Real.norm_eq_abs]
  exact abs_le_interiorHeatConst_mul_of_isParabolicC21On hp hκ hr hw_reg hpde hw_lp hf_lp hz.1 hz.2

end GeneralCylinderEstimate

section CaloricAndBenchmarks

/-- **Interior $L^p$ Mean-Value Estimate for Caloric Functions** (pointwise form): when
$\partial_t w - \kappa \Delta w = 0$ on $Q_r^-(t_0, x_0)$ and $p > (d + 2) / 2$, every
$(t, x) \in Q_{r/2}^-(t_0, x_0)$ satisfies
$$|w(t, x)| \le C(d, p, \kappa) \left(\fint_{Q_r^-(t_0, x_0)} |w|^p\right)^{1/p}.$$ -/
theorem abs_le_interiorHeatConst_mul_of_caloric
    {d : ℕ} [NeZero d] {p κ r t₀ : ℝ} {x₀ : EuclideanSpace ℝ (Fin d)}
    (hp : ((d : ℝ) + 2) / 2 < p) (hκ : 0 < κ) (hr : 0 < r)
    {w : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hw_reg : IsParabolicC21On w (Set.Ioo (t₀ - r ^ 2) t₀ ×ˢ Metric.ball x₀ r))
    (hcal : ∀ t ∈ Set.Ioo (t₀ - r ^ 2) t₀, ∀ x ∈ Metric.ball x₀ r,
      deriv (fun s ↦ w s x) t - κ * (Δ (w t)) x = 0)
    (hw_lp : MemLp (Function.uncurry w) (ENNReal.ofReal p)
      (volume.restrict (Set.Ioo (t₀ - r ^ 2) t₀ ×ˢ Metric.ball x₀ r)))
    {t : ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (ht : t ∈ Set.Ioo (t₀ - (r / 2) ^ 2) t₀) (hx : x ∈ Metric.ball x₀ (r / 2)) :
    |w t x| ≤ interiorHeatConst d p κ *
      (⨍ z in Set.Ioo (t₀ - r ^ 2) t₀ ×ˢ Metric.ball x₀ r, |w z.1 z.2| ^ p) ^ (1 / p) := by
  have hd1 : 1 ≤ d := Nat.one_le_iff_ne_zero.mpr (NeZero.ne d)
  have hd_real : (1 : ℝ) ≤ d := by exact_mod_cast hd1
  have hp0 : 0 < p := by linarith
  have h := abs_le_interiorHeatConst_mul_of_isParabolicC21On hp hκ hr hw_reg
    (f := fun _ _ ↦ 0) hcal hw_lp MemLp.zero ht hx
  simpa [abs_zero, zero_rpow hp0.ne', zero_rpow (inv_pos.mpr hp0).ne'] using h

/-- **Interior $L^p$ Mean-Value Estimate for Caloric Functions** (`eLpNorm · ⊤` form). -/
theorem eLpNorm_top_le_interiorHeatConst_mul_of_caloric
    {d : ℕ} [NeZero d] {p κ r t₀ : ℝ} {x₀ : EuclideanSpace ℝ (Fin d)}
    (hp : ((d : ℝ) + 2) / 2 < p) (hκ : 0 < κ) (hr : 0 < r)
    {w : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hw_reg : IsParabolicC21On w (Set.Ioo (t₀ - r ^ 2) t₀ ×ˢ Metric.ball x₀ r))
    (hcal : ∀ t ∈ Set.Ioo (t₀ - r ^ 2) t₀, ∀ x ∈ Metric.ball x₀ r,
      deriv (fun s ↦ w s x) t - κ * (Δ (w t)) x = 0)
    (hw_lp : MemLp (Function.uncurry w) (ENNReal.ofReal p)
      (volume.restrict (Set.Ioo (t₀ - r ^ 2) t₀ ×ˢ Metric.ball x₀ r))) :
    eLpNorm (Function.uncurry w) ⊤
      (volume.restrict (Set.Ioo (t₀ - (r / 2) ^ 2) t₀ ×ˢ Metric.ball x₀ (r / 2))) ≤
      ENNReal.ofReal (interiorHeatConst d p κ *
        (⨍ z in Set.Ioo (t₀ - r ^ 2) t₀ ×ˢ Metric.ball x₀ r, |w z.1 z.2| ^ p) ^ (1 / p)) := by
  have hsub : Set.Ioo (t₀ - (r / 2) ^ 2) t₀ ×ˢ Metric.ball x₀ (r / 2) ⊆
      Set.Ioo (t₀ - r ^ 2) t₀ ×ˢ Metric.ball x₀ r :=
    Set.prod_mono (fun _ ht ↦ ⟨by nlinarith [ht.1], ht.2⟩) (Metric.ball_subset_ball (by linarith))
  have haem := (hw_reg.continuousOn.mono hsub).aestronglyMeasurable (μ := volume)
    (isOpen_Ioo.measurableSet.prod isOpen_ball.measurableSet)
  rw [eLpNorm_exponent_top haem]
  refine eLpNormEssSup_le_of_ae_bound ?_
  filter_upwards [ae_restrict_mem (isOpen_Ioo.measurableSet.prod isOpen_ball.measurableSet)]
    with z hz
  rw [Function.uncurry_apply_pair, Real.norm_eq_abs]
  exact abs_le_interiorHeatConst_mul_of_caloric hp hκ hr hw_reg hcal hw_lp hz.1 hz.2

/-- Testing `abs_le_interiorHeatConst_mul_of_caloric` on the constant caloric solution $w \equiv 1$
yields the universal lower bound `1 ≤ interiorHeatConst d p κ` whenever `1 ≤ d`,
`(d + 2) / 2 < p`, and `0 < κ`. -/
theorem one_le_interiorHeatConst {d : ℕ} {p κ : ℝ}
    (hd : 1 ≤ d) (hp : ((d : ℝ) + 2) / 2 < p) (hκ : 0 < κ) :
    1 ≤ interiorHeatConst d p κ := by
  have : NeZero d := ⟨Nat.ne_zero_of_lt hd⟩
  let Q₁ : Set (ℝ × Space d) := Set.Ioo (0 - 1 ^ 2) 0 ×ˢ Metric.ball 0 1
  have hQ₁_eq : Q₁ = unitCyl d := by norm_num [Q₁, unitCyl]
  have hQ₁_pos : volume Q₁ ≠ 0 := by
    rw [hQ₁_eq, volume_unitCylinder]; exact (measure_ball_pos volume _ zero_lt_one).ne'
  have hQ₁_top : volume Q₁ ≠ ⊤ := by
    rw [hQ₁_eq, volume_unitCylinder]; exact measure_ball_lt_top.ne
  have : IsFiniteMeasure (volume.restrict Q₁) := isFiniteMeasure_restrict.mpr hQ₁_top
  have h := abs_le_interiorHeatConst_mul_of_caloric (d := d) (t₀ := 0) (x₀ := 0) (r := 1)
    hp hκ zero_lt_one (w := fun _ _ ↦ 1) (isParabolicC21On_const 1 Q₁)
    (fun _ _ _ _ ↦ by simp [laplacian_const]) (memLp_const 1)
    (t := -1 / 8) (x := 0) ⟨by norm_num, by norm_num⟩ (by simp)
  have havg : (⨍ _ in Q₁, |(1 : ℝ)| ^ p) = 1 := by
    simpa using setAverage_const (μ := volume) (s := Q₁) hQ₁_pos hQ₁_top (1 : ℝ)
  change |(1 : ℝ)| ≤ interiorHeatConst d p κ * (⨍ _ in Q₁, |(1 : ℝ)| ^ p) ^ (1 / p) at h
  rwa [havg, one_rpow, mul_one, abs_one] at h

/-- Concrete non-constant quadratic caloric polynomial
$$w(t, x) = c + \langle a, x \rangle + b\bigl(\|x\|^2 + 2 d \kappa t\bigr),$$
which solves the homogeneous heat equation $\partial_t w - \kappa \Delta w = 0$ on all of
$\mathbb{R} \times \mathbb{R}^d$. -/
def quadraticCaloric {d : ℕ} (κ c b : ℝ) (a : EuclideanSpace ℝ (Fin d))
    (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  c + ⟪a, x⟫_ℝ + b * (‖x‖ ^ 2 + 2 * (d : ℝ) * κ * t)

/-- Definitional unfolding of `quadraticCaloric`. -/
theorem quadraticCaloric_def {d : ℕ} (κ c b : ℝ) (a : EuclideanSpace ℝ (Fin d))
    (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    quadraticCaloric κ c b a t x = c + ⟪a, x⟫_ℝ + b * (‖x‖ ^ 2 + 2 * (d : ℝ) * κ * t) :=
  by rfl

@[simp, grind =]
theorem quadraticCaloric_apply {d : ℕ} (κ c b : ℝ) (a : EuclideanSpace ℝ (Fin d))
    (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    quadraticCaloric κ c b a t x = c + ⟪a, x⟫_ℝ + b * (‖x‖ ^ 2 + 2 * (d : ℝ) * κ * t) :=
  by rw [quadraticCaloric_def]

/-- `quadraticCaloric` satisfies `IsParabolicC21On` on every spacetime subset `U`. -/
theorem isParabolicC21On_quadraticCaloric {d : ℕ} (κ c b : ℝ) (a : EuclideanSpace ℝ (Fin d))
    (U : Set (ℝ × EuclideanSpace ℝ (Fin d))) :
    IsParabolicC21On (quadraticCaloric κ c b a) U := by
  have hcd : ContDiff ℝ 2 (Function.uncurry (quadraticCaloric κ c b a)) := by
    change ContDiff ℝ 2 (fun z : ℝ × Space d ↦
      c + ⟪a, z.2⟫_ℝ + b * (‖z.2‖ ^ 2 + 2 * (d : ℝ) * κ * z.1))
    exact (contDiff_const.add ((innerSL ℝ a).contDiff.comp contDiff_snd)).add
      (contDiff_const.mul (((contDiff_norm_sq ℝ).comp contDiff_snd).add
        (contDiff_const.mul contDiff_fst)))
  exact isParabolicC21On_of_contDiff hcd U

/-- `quadraticCaloric` solves the homogeneous heat equation $\partial_t w - \kappa \Delta w = 0$
everywhere on $\mathbb{R} \times \mathbb{R}^d$. -/
theorem quadraticCaloric_pde {d : ℕ} (κ c b : ℝ) (a : EuclideanSpace ℝ (Fin d))
    (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    deriv (fun s ↦ quadraticCaloric κ c b a s x) t -
      κ * (Δ (quadraticCaloric κ c b a t)) x = 0 := by
  have hdt : HasDerivAt (fun s ↦ quadraticCaloric κ c b a s x) (b * (2 * (d : ℝ) * κ)) t := by
    have h1 : HasDerivAt (fun s : ℝ ↦ ‖x‖ ^ 2 + 2 * (d : ℝ) * κ * s) (2 * (d : ℝ) * κ) t := by
      simpa using (hasDerivAt_const t (‖x‖ ^ 2)).fun_add
        ((hasDerivAt_id t).const_mul (2 * (d : ℝ) * κ))
    simpa [quadraticCaloric_def] using
      (hasDerivAt_const t (c + ⟪a, x⟫_ℝ)).fun_add (h1.const_mul b)
  let g_c : Space d → ℝ := fun _ ↦ c
  let g_lin : Space d → ℝ := fun y ↦ ⟪a, y⟫_ℝ
  let g_nsq : Space d → ℝ := fun y ↦ ‖y‖ ^ 2
  let g_t : Space d → ℝ := fun _ ↦ 2 * (d : ℝ) * κ * t
  have hcd_c : ContDiffAt ℝ 2 g_c x := contDiffAt_const
  have hcd_lin : ContDiffAt ℝ 2 g_lin x := (innerSL ℝ a).contDiff.contDiffAt
  have hcd_nsq : ContDiffAt ℝ 2 g_nsq x := (contDiff_norm_sq ℝ).contDiffAt
  have hcd_t : ContDiffAt ℝ 2 g_t x := contDiffAt_const
  have hcd_b : ContDiffAt ℝ 2 (b • (g_nsq + g_t)) x := (hcd_nsq.add hcd_t).const_smul b
  have hlap_lin : (Δ g_lin) x = 0 := by
    have hl : g_lin = ⇑(innerSL ℝ a) := rfl
    have hfd : fderiv ℝ (⇑(innerSL ℝ a)) = fun _ ↦ innerSL ℝ a :=
      funext fun _ ↦ (innerSL ℝ a).fderiv
    rw [hl, TauCeti.laplacian_eq_traceL, hfd, fderiv_const_apply, map_zero]
  have hlap_aff : (Δ (g_c + g_lin)) x = 0 := by
    rw [ContDiffAt.laplacian_add hcd_c hcd_lin, laplacian_const, Pi.zero_apply, zero_add, hlap_lin]
  have hlap_q : (Δ (b • (g_nsq + g_t))) x = b * (2 * (d : ℝ)) := by
    rw [InnerProductSpace.laplacian_smul (f := g_nsq + g_t) b (hcd_nsq.add hcd_t),
      ContDiffAt.laplacian_add hcd_nsq hcd_t, TauCeti.laplacian_norm_sq,
      finrank_euclideanSpace_fin, laplacian_const, Pi.zero_apply, add_zero, smul_eq_mul]
  have hfun : quadraticCaloric κ c b a t = (g_c + g_lin) + b • (g_nsq + g_t) := by
    funext y; simp [g_c, g_lin, g_nsq, g_t, Pi.add_apply, Pi.smul_apply, mul_add]
  have hlap_tot : (Δ (quadraticCaloric κ c b a t)) x = b * (2 * (d : ℝ)) := by
    rw [hfun, ContDiffAt.laplacian_add (f₁ := g_c + g_lin) (f₂ := b • (g_nsq + g_t))
      (hcd_c.add hcd_lin) hcd_b, hlap_aff, hlap_q, zero_add]
  rw [hdt.deriv, hlap_tot]; ring

/-- Concrete non-vacuity benchmark: the non-constant quadratic caloric solution
`quadraticCaloric κ c b a` jointly inhabits all hypotheses of
`abs_le_interiorHeatConst_mul_of_isParabolicC21On` on every backward parabolic cylinder
$Q_r^-(t_0, x_0)$ and satisfies the interior $L^p \to L^\infty$ bound. -/
theorem abs_quadraticCaloric_le_interiorHeatConst_mul
    {d : ℕ} [NeZero d] {p κ r t₀ : ℝ} {x₀ a : EuclideanSpace ℝ (Fin d)} (c b : ℝ)
    (hp : ((d : ℝ) + 2) / 2 < p) (hκ : 0 < κ) (hr : 0 < r)
    {t : ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (ht : t ∈ Set.Ioo (t₀ - (r / 2) ^ 2) t₀) (hx : x ∈ Metric.ball x₀ (r / 2)) :
    |quadraticCaloric κ c b a t x| ≤ interiorHeatConst d p κ *
      (⨍ z in Set.Ioo (t₀ - r ^ 2) t₀ ×ˢ Metric.ball x₀ r,
        |quadraticCaloric κ c b a z.1 z.2| ^ p) ^ (1 / p) := by
  let Q_r : Set (ℝ × Space d) := Set.Ioo (t₀ - r ^ 2) t₀ ×ˢ Metric.ball x₀ r
  let Q_cl : Set (ℝ × Space d) := Set.Icc (t₀ - r ^ 2) t₀ ×ˢ Metric.closedBall x₀ r
  have hsub : Q_r ⊆ Q_cl := Set.prod_mono Ioo_subset_Icc_self ball_subset_closedBall
  have hQ_top : volume Q_r ≠ ⊤ := by
    rw [Measure.volume_eq_prod, Measure.prod_prod]
    exact ENNReal.mul_ne_top (by simp [Real.volume_Ioo]) measure_ball_lt_top.ne
  have : IsFiniteMeasure (volume.restrict Q_r) := isFiniteMeasure_restrict.mpr hQ_top
  have hcont : Continuous (Function.uncurry (quadraticCaloric κ c b a)) :=
    continuousOn_univ.mp (isParabolicC21On_quadraticCaloric κ c b a Set.univ).continuousOn
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod (isCompact_closedBall x₀ r)).exists_bound_of_continuousOn
    hcont.continuousOn
  have hw_lp : MemLp (Function.uncurry (quadraticCaloric κ c b a))
      (ENNReal.ofReal p) (volume.restrict Q_r) := by
    refine (memLp_top_of_bound hcont.aestronglyMeasurable M ?_).mono_exponent le_top
    filter_upwards [ae_restrict_mem (isOpen_Ioo.measurableSet.prod isOpen_ball.measurableSet)]
      with z hz
    exact hM z (hsub hz)
  exact abs_le_interiorHeatConst_mul_of_caloric hp hκ hr
    (isParabolicC21On_quadraticCaloric κ c b a Q_r)
    (fun s _ y _ ↦ quadraticCaloric_pde κ c b a s y) hw_lp ht hx

end CaloricAndBenchmarks

end PaperLib.ParabolicBMO
