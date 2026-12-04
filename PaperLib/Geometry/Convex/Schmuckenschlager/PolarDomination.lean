module

public import PaperLib.Geometry.Convex.Autoconvolution
public import PaperLib.Geometry.Convex.Schmuckenschlager.SphereTail

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.Analysis.Convex.Measure
import TauCeti.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Polar Representation and Uniform Inner-Ball Domination for Sublevel Autoconvolutions

This module develops the sublevel-radius function `Convex.sublevelRadius` for convex bodies
containing a ball around the origin, expresses the sublevel measure
`volume.real {x ∈ K + K | autoconvolution K x < t}` as an integral over `sphere (0 : E) 1`,
establishes the cone and inner-ball lower bounds yielding uniform integrable domination by
`r_in(K, ρ_K(u) u)^(-(n-1)/(n+1))`, and packages the translation-and-closure reduction
`Convex.volume_real_sublevel_eq_reduced`.

## Main declarations

- **Sublevel-radius API**: `Convex.sublevelRadius`, `Convex.sublevelRadius_def`,
  `Convex.sublevelRadius_nonneg`, `Convex.sublevelRadius_props`, `Convex.measurable_sublevelRadius`.
- **Polar representation & domination**: `Convex.autoconvolution_zero_pos`,
  `Convex.volume_real_sublevel_autoconvolution_eq_integral_toSphere`,
  `Convex.autoconvolution_two_smul_ge_cone`, `Convex.sublevel_radial_integrand_le_innerBallRadius`,
  `Convex.volume_real_sublevel_eq_reduced`.
-/

@[expose] public section

open MeasureTheory Metric Module Set Filter
open scoped ENNReal NNReal Pointwise RealInnerProductSpace Topology

namespace Convex

section PolarAndDomination

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private lemma add_pow_sub_pow_le {a b R : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b ≤ R)
    (d : ℕ) : (a + b) ^ d - a ^ d ≤ (d : ℝ) * R ^ (d - 1) * b := by
  have hR : 0 ≤ R := by linarith
  have hdiff : (a + b) ^ d - a ^ d = b * ∑ k ∈ Finset.range d, (a + b) ^ k * a ^ (d - 1 - k) := by
    have h := geom_sum₂_mul (a + b) a d; rw [add_sub_cancel_left] at h; linarith
  have hterm : ∀ k ∈ Finset.range d, (a + b) ^ k * a ^ (d - 1 - k) ≤ R ^ (d - 1) := fun k hk ↦ by
    have hk_lt : k < d := Finset.mem_range.mp hk
    calc (a + b) ^ k * a ^ (d - 1 - k) ≤ R ^ k * R ^ (d - 1 - k) :=
          mul_le_mul (pow_le_pow_left₀ (by positivity) hab k)
            (pow_le_pow_left₀ ha (by linarith) _) (by positivity) (by positivity)
      _ = R ^ (d - 1) := by rw [← pow_add, show k + (d - 1 - k) = d - 1 by omega]
  calc (a + b) ^ d - a ^ d
      ≤ b * ∑ _k ∈ Finset.range d, R ^ (d - 1) :=
        hdiff ▸ mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm) hb
    _ = (d : ℝ) * R ^ (d - 1) * b := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring

/-- For a bounded convex set `K` containing a ball `ball 0 r₀` (`0 < r₀`), `autoconvolution K 0`
is strictly positive. -/
theorem autoconvolution_zero_pos {K : Set E} (hK_conv : Convex ℝ K)
    (hK_bdd : Bornology.IsBounded K) {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hball : ball (0 : E) r₀ ⊆ K) : 0 < autoconvolution K 0 := by
  have h0 : (0 : E) ∈ interior K := interior_maximal hball isOpen_ball (mem_ball_self hr₀)
  have hfin : volume (interior K) ≠ ⊤ :=
    ne_top_of_le_ne_top hK_bdd.measure_lt_top.ne (measure_mono interior_subset)
  rw [← autoconvolution_interior_eq hK_conv]
  exact autoconvolution_pos_of_mem_add isOpen_interior hfin (by simpa using add_mem_add h0 h0)

private lemma autoconvolution_two_smul_radialRadius_eq_zero {K : Set E} (hK_conv : Convex ℝ K)
    {r₀ R₀ : ℝ} (hr₀ : 0 < r₀) (hball : ball (0 : E) r₀ ⊆ K) (hK_bdd : K ⊆ closedBall (0 : E) R₀)
    {u : E} (hu : u ∈ sphere (0 : E) 1) :
    autoconvolution K ((2 * radialRadius K u) • u) = 0 := by
  by_contra hne
  have hpos : 0 < autoconvolution (interior K) ((2 * radialRadius K u) • u) := by
    rw [autoconvolution_interior_eq hK_conv]
    exact lt_of_le_of_ne (autoconvolution_nonneg _ _) (Ne.symm hne)
  rw [autoconvolution_def, measureReal_def] at hpos
  obtain ⟨y, hy1, hy2⟩ := by_contra fun hemp : ¬ (interior K ∩
      {y : E | (2 * radialRadius K u) • u - y ∈ interior K}).Nonempty ↦ by
    simp [not_nonempty_iff_eq_empty.mp hemp] at hpos
  have hmid := hK_conv.interior (a := 1 / 2) (b := 1 / 2) hy1 hy2 (by norm_num) (by norm_num)
    (by norm_num)
  have heq : (1 / 2 : ℝ) • y + (1 / 2 : ℝ) • ((2 * radialRadius K u) • u - y) =
      radialRadius K u • u := by module
  exact radialRadius_smul_notMem_interior hr₀ hball hK_bdd hu (heq ▸ hmid)

/-- The **autoconvolution sublevel radius** of `K` at threshold `t` in direction `u`:
the infimum of `r ∈ [0, radialRadius K u]` satisfying `autoconvolution K ((2 * r) • u) ≤ t`. -/
noncomputable def sublevelRadius (K : Set E) (t : ℝ) (u : E) : ℝ :=
  sInf {r : ℝ | 0 ≤ r ∧ r ≤ radialRadius K u ∧ autoconvolution K ((2 * r) • u) ≤ t}

theorem sublevelRadius_def (K : Set E) (t : ℝ) (u : E) :
    sublevelRadius K t u =
      sInf {r : ℝ | 0 ≤ r ∧ r ≤ radialRadius K u ∧ autoconvolution K ((2 * r) • u) ≤ t} :=
  rfl

/-- `sublevelRadius K t u` is always nonnegative. -/
theorem sublevelRadius_nonneg (K : Set E) (t : ℝ) (u : E) : 0 ≤ sublevelRadius K t u :=
  Real.sInf_nonneg fun _ h ↦ h.1

/-- Basic bounds, level-set attainment, and strict monotonicity characterization of
`sublevelRadius K t u` for `0 < t < autoconvolution K 0`. -/
theorem sublevelRadius_props {K : Set E} (hK_conv : Convex ℝ K) (hK_closed : IsClosed K)
    {r₀ R₀ : ℝ} (hr₀ : 0 < r₀) (hball : ball (0 : E) r₀ ⊆ K) (hK_bdd : K ⊆ closedBall (0 : E) R₀)
    [Nontrivial E] {t : ℝ} (ht0 : 0 < t) (ht1 : t < autoconvolution K 0)
    {u : E} (hu : u ∈ sphere (0 : E) 1) :
    let r_t := sublevelRadius K t u
    0 < r_t ∧ r_t < radialRadius K u ∧ autoconvolution K ((2 * r_t) • u) = t ∧
      ∀ r ∈ Ioc 0 (radialRadius K u),
        autoconvolution K ((2 * r) • u) < t ↔ r ∈ Ioc r_t (radialRadius K u) := by
  intro r_t
  have hK_bd : Bornology.IsBounded K := isBounded_closedBall.subset hK_bdd
  have hcont : Continuous (fun r : ℝ ↦ autoconvolution K ((2 * r) • u)) :=
    (continuous_autoconvolution hK_closed.nullMeasurableSet hK_bd.measure_lt_top.ne).comp
      ((continuous_const.mul continuous_id).smul continuous_const)
  let S : Set ℝ := {r : ℝ | 0 ≤ r ∧ r ≤ radialRadius K u ∧ autoconvolution K ((2 * r) • u) ≤ t}
  have hS_ne : S.Nonempty := ⟨radialRadius K u,
    (hr₀.trans_le (radialRadius_bounds hr₀ hball hK_bdd hu).1).le, le_rfl,
    by rw [autoconvolution_two_smul_radialRadius_eq_zero hK_conv hr₀ hball hK_bdd hu]; exact ht0.le⟩
  have hS_closed : IsClosed S := by
    rw [show S = (Ici (0 : ℝ) ∩ Iic (radialRadius K u)) ∩
        {r | autoconvolution K ((2 * r) • u) ≤ t} by ext r; simp [S, and_assoc]]
    exact (isClosed_Ici.inter isClosed_Iic).inter (isClosed_le hcont continuous_const)
  have hS_bdd : BddBelow S := ⟨0, fun _ hr ↦ hr.1⟩
  have hr_mem : r_t ∈ S := hS_closed.csInf_mem hS_ne hS_bdd
  have hr_pos : 0 < r_t := lt_of_le_of_ne hr_mem.1 fun h0 ↦ by
    have hle := hr_mem.2.2; rw [← h0, mul_zero, zero_smul] at hle; linarith
  have hr_eq : autoconvolution K ((2 * r_t) • u) = t := by
    refine le_antisymm hr_mem.2.2 (by_contra fun hlt ↦ ?_)
    push Not at hlt
    obtain ⟨δ, hδ, hδ_lt⟩ := Metric.continuousAt_iff.mp hcont.continuousAt _ (sub_pos.mpr hlt)
    let r' : ℝ := max (r_t / 2) (r_t - δ / 2)
    have hr'_lt : r' < r_t := max_lt (half_lt_self hr_pos) (by linarith)
    have hdist : dist r' r_t < δ := by
      rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hr'_lt), neg_sub]
      linarith [le_max_right (r_t / 2) (r_t - δ / 2)]
    have hle : r_t ≤ r' := csInf_le hS_bdd ⟨le_trans (by positivity) (le_max_left _ _),
      hr'_lt.le.trans hr_mem.2.1,
      by have h1 := (abs_lt.mp (Real.dist_eq _ _ ▸ hδ_lt hdist)).2; linarith⟩
    linarith
  have hr_lt : r_t < radialRadius K u := lt_of_le_of_ne hr_mem.2.1 fun h ↦ by
    rw [h, autoconvolution_two_smul_radialRadius_eq_zero hK_conv hr₀ hball hK_bdd hu] at hr_eq
    linarith
  refine ⟨hr_pos, hr_lt, hr_eq, fun r hr ↦ ⟨fun hlt ↦ ⟨?_, hr.2⟩, fun hIoc ↦ ?_⟩⟩
  · refine lt_of_le_of_ne (csInf_le hS_bdd ⟨hr.1.le, hr.2, hlt.le⟩) fun h ↦ ?_
    rw [← h, hr_eq] at hlt; exact hlt.false
  · have hconc := concaveOn_autoconvolution_rpow hK_conv hK_bd.isLineFree
    have h0_mem : (0 : E) ∈ K + K :=
      ⟨0, hball (mem_ball_self hr₀), 0, hball (mem_ball_self hr₀), add_zero 0⟩
    have hr_u_mem : r • u ∈ K := hIoc.2.eq_or_lt.elim
      (fun h ↦ h ▸ radialRadius_smul_mem hK_closed hr₀ hball hK_bdd hu)
      (fun hlt ↦ interior_subset (smul_mem_interior_of_lt_radialRadius hK_conv hr₀ hball hK_bdd
        hK_closed hu hr.1.le hlt))
    have h2r_mem : (2 * r) • u ∈ K + K := ⟨r • u, hr_u_mem, r • u, hr_u_mem, by
      change r • u + r • u = (2 * r) • u; rw [← add_smul]; ring_nf⟩
    let θ : ℝ := r_t / r
    have hcomb : (1 - θ) • (0 : E) + θ • ((2 * r) • u) = (2 * r_t) • u := by
      rw [smul_zero, zero_add, smul_smul]; dsimp [θ]; field_simp [(hr_pos.trans hIoc.1).ne']
    have h1θ_pos : 0 < 1 - r_t / r :=
      sub_pos.mpr ((div_lt_one (hr_pos.trans hIoc.1)).mpr hIoc.1)
    have hθ_pos : 0 < r_t / r := div_pos hr_pos (hr_pos.trans hIoc.1)
    have hineq := hconc.2 h0_mem h2r_mem h1θ_pos.le hθ_pos.le (sub_add_cancel 1 θ)
    dsimp only [smul_eq_mul] at hineq; rw [hcomb, hr_eq] at hineq
    have hn_pos : (0 : ℝ) < (Module.finrank ℝ E : ℝ) := Nat.cast_pos.mpr Module.finrank_pos
    have ht_pow := Real.rpow_lt_rpow ht0.le ht1 (one_div_pos.mpr hn_pos)
    have hpow_lt : (autoconvolution K ((2 * r) • u)) ^ (1 / (Module.finrank ℝ E : ℝ)) <
        t ^ (1 / (Module.finrank ℝ E : ℝ)) := by nlinarith
    by_contra hle; push Not at hle
    exact hpow_lt.not_ge (Real.rpow_le_rpow ht0.le hle (one_div_pos.mpr hn_pos).le)

/-- Measurability of `u ↦ sublevelRadius K t u` on `sphere (0 : E) 1` for
`0 < t < autoconvolution K 0`. -/
theorem measurable_sublevelRadius {K : Set E} (hK_conv : Convex ℝ K)
    (hK_closed : IsClosed K) {r₀ R₀ : ℝ} (hr₀ : 0 < r₀) (hball : ball (0 : E) r₀ ⊆ K)
    (hK_bdd : K ⊆ closedBall (0 : E) R₀) [Nontrivial E] {t : ℝ} (ht0 : 0 < t)
    (ht1 : t < autoconvolution K 0) :
    Measurable (fun u : sphere (0 : E) 1 ↦ sublevelRadius K t u) := by
  refine measurable_of_Iio fun r ↦ ?_
  have hK_bd : Bornology.IsBounded K := isBounded_closedBall.subset hK_bdd
  have hcont_ρ : Continuous (fun u : sphere (0 : E) 1 ↦ radialRadius K u) :=
    continuousOn_iff_continuous_domRestrict.mp
      (continuousOn_radialRadius hK_conv hK_closed hr₀ hball hK_bdd)
  have hcont_ω (q : ℚ) :
      Continuous (fun u : sphere (0 : E) 1 ↦ autoconvolution K ((2 * (q : ℝ)) • (u : E))) :=
    (continuous_autoconvolution hK_closed.nullMeasurableSet hK_bd.measure_lt_top.ne).comp
      (continuous_const.smul continuous_subtype_val)
  have h_eq : {u : sphere (0 : E) 1 | sublevelRadius K t u < r} =
      {u : sphere (0 : E) 1 | radialRadius K u < r} ∪
        ⋃ (q : ℚ) (_ : (0 : ℝ) < q ∧ (q : ℝ) < r),
          {u : sphere (0 : E) 1 | (q : ℝ) ≤ radialRadius K u ∧
            autoconvolution K ((2 * (q : ℝ)) • (u : E)) < t} := by
    ext u; have hp := sublevelRadius_props hK_conv hK_closed hr₀ hball hK_bdd ht0 ht1 u.2
    simp only [mem_ofPred_eq, mem_union, mem_iUnion]
    refine ⟨fun hlt ↦ (lt_or_ge (radialRadius K u) r).elim Or.inl fun hρ ↦ ?_,
      fun h ↦ h.elim (fun hρ ↦ hp.2.1.trans hρ) fun ⟨q, ⟨hq0, hqr⟩, hqρ, hω⟩ ↦
        ((hp.2.2.2 (q : ℝ) ⟨hq0, hqρ⟩).mp hω).1.trans hqr⟩
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hlt
    exact Or.inr ⟨q, ⟨hp.1.trans hq1, hq2⟩, hq2.le.trans hρ,
      (hp.2.2.2 (q : ℝ) ⟨hp.1.trans hq1, hq2.le.trans hρ⟩).mpr ⟨hq1, hq2.le.trans hρ⟩⟩
  change MeasurableSet {u : sphere (0 : E) 1 | sublevelRadius K t u < r}; rw [h_eq]
  exact (isOpen_lt hcont_ρ continuous_const).measurableSet.union
    (MeasurableSet.iUnion fun q ↦ MeasurableSet.iUnion fun _ ↦
      (isClosed_le continuous_const hcont_ρ).measurableSet.inter
        (isOpen_lt (hcont_ω q) continuous_const).measurableSet)

/-- Polar-coordinate formula expressing the sublevel measure of `autoconvolution K` on `K + K`
as a spherical integral of `(radialRadius K u ^ n - sublevelRadius K t u ^ n) / n`. -/
theorem volume_real_sublevel_autoconvolution_eq_integral_toSphere {K : Set E}
    (hK_conv : Convex ℝ K) (hK_closed : IsClosed K) {r₀ R₀ : ℝ} (hr₀ : 0 < r₀)
    (hball : ball (0 : E) r₀ ⊆ K) (hK_bdd : K ⊆ closedBall (0 : E) R₀) [Nontrivial E]
    {t : ℝ} (ht0 : 0 < t) (ht1 : t < autoconvolution K 0) :
    volume.real {x : E | x ∈ K + K ∧ autoconvolution K x < t} =
      (2 : ℝ) ^ Module.finrank ℝ E *
        ∫ u : sphere (0 : E) 1,
          (radialRadius K u ^ Module.finrank ℝ E - sublevelRadius K t u ^ Module.finrank ℝ E) /
            (Module.finrank ℝ E : ℝ) ∂volume.toSphere := by
  set n : ℕ := Module.finrank ℝ E; have hn_pos : 0 < n := Module.finrank_pos
  let B_sub : Set E := {y : E | y ∈ K ∧ autoconvolution K ((2 : ℝ) • y) < t}
  have hK_add : K + K = (2 : ℝ) • K := Set.ext fun x ↦
    ⟨fun ⟨y₁, hy₁, y₂, hy₂, hxy⟩ ↦ ⟨(1 / 2 : ℝ) • y₁ + (1 / 2 : ℝ) • y₂,
      hK_conv hy₁ hy₂ (by norm_num) (by norm_num) (by norm_num),
      by change (2 : ℝ) • ((1 / 2 : ℝ) • y₁ + (1 / 2 : ℝ) • y₂) = x
         rw [← hxy, smul_add, smul_smul, smul_smul]; norm_num⟩,
     fun ⟨y, hy, hyx⟩ ↦ ⟨y, hy, y, hy, by change y + y = x; rw [← hyx, ← two_smul ℝ y]⟩⟩
  have hset_eq : {x : E | x ∈ K + K ∧ autoconvolution K x < t} = (2 : ℝ) • B_sub := by
    ext x; simp only [mem_ofPred_eq, hK_add, mem_smul_set, B_sub]
    exact ⟨fun ⟨⟨y, hy, hyx⟩, hx⟩ ↦ ⟨y, ⟨hy, by rwa [hyx]⟩, hyx⟩,
      fun ⟨y, ⟨hy, hy2⟩, hyx⟩ ↦ ⟨⟨y, hy, hyx⟩, by rwa [← hyx]⟩⟩
  have hK_bd_top : volume K ≠ ⊤ := (isBounded_closedBall.subset hK_bdd).measure_lt_top.ne
  have hB_meas : MeasurableSet B_sub := hK_closed.measurableSet.inter <|
    ((continuous_autoconvolution hK_closed.nullMeasurableSet hK_bd_top).comp
      (continuous_const_smul (2 : ℝ))).measurable measurableSet_Iio
  have hscale : volume.real ((2 : ℝ) • B_sub) = (2 : ℝ) ^ n * volume.real B_sub := by
    rw [measureReal_def, measureReal_def, Measure.addHaar_smul_of_nonneg volume (by norm_num) B_sub,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
  rw [hset_eq, hscale]; congr 1
  have hint : Integrable (B_sub.indicator (1 : E → ℝ)) volume :=
    (integrable_indicator_iff hB_meas).mpr
      (integrableOn_const (ne_top_of_le_ne_top hK_bd_top (measure_mono fun _ h ↦ h.1)))
  rw [show volume.real B_sub = ∫ y, B_sub.indicator (1 : E → ℝ) y by
    rw [show B_sub.indicator (1 : E → ℝ) = B_sub.indicator (fun _ ↦ (1 : ℝ)) from rfl,
      integral_indicator_const _ hB_meas, smul_eq_mul, mul_one, measureReal_def],
    TauCeti.integral_eq_integral_toSphere_integral_Ioi _ hint]
  refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
  have hp := sublevelRadius_props hK_conv hK_closed hr₀ hball hK_bdd ht0 ht1 u.2
  have hcongr : EqOn (fun r : ℝ ↦ r ^ (n - 1) • B_sub.indicator (1 : E → ℝ) (r • (u : E)))
      ((Ioc (sublevelRadius K t u) (radialRadius K u)).indicator (fun r ↦ r ^ (n - 1)))
      (Ioi 0) := fun r hr ↦ by
    have hmem_K : r • (u : E) ∈ K ↔ r ≤ radialRadius K u := by
      refine ⟨fun hru ↦ ?_, fun hle ↦ hle.eq_or_lt.elim
        (fun h ↦ h ▸ radialRadius_smul_mem hK_closed hr₀ hball hK_bdd u.2)
        (fun hlt ↦ interior_subset (smul_mem_interior_of_lt_radialRadius hK_conv hr₀ hball hK_bdd
          hK_closed u.2 (le_of_lt hr) hlt))⟩
      rw [radialRadius_def]
      exact le_csSup ⟨R₀, fun s ⟨hs0, hsu⟩ ↦ by
        have := mem_closedBall_zero_iff.mp (hK_bdd hsu)
        rwa [norm_smul, norm_eq_of_mem_sphere u, mul_one, Real.norm_of_nonneg hs0] at this⟩
        ⟨(hr : 0 < r).le, hru⟩
    have hiff : r • (u : E) ∈ B_sub ↔ r ∈ Ioc (sublevelRadius K t u) (radialRadius K u) := by
      change r • (u : E) ∈ K ∧ autoconvolution K ((2 : ℝ) • (r • (u : E))) < t ↔ _
      rw [hmem_K, smul_smul]
      by_cases hle : r ≤ radialRadius K u
      · exact (and_iff_right hle).trans (hp.2.2.2 r ⟨hr, hle⟩)
      · exact ⟨fun h ↦ (hle h.1).elim, fun h ↦ (hle h.2).elim⟩
    by_cases hIoc : r ∈ Ioc (sublevelRadius K t u) (radialRadius K u)
    · simp [hiff.mpr hIoc, hIoc]
    · simp [mt hiff.mp hIoc, hIoc]
  dsimp only
  rw [show Module.finrank ℝ E = n from rfl, setIntegral_congr_fun measurableSet_Ioi hcongr,
    setIntegral_indicator measurableSet_Ioc,
    show Ioi (0 : ℝ) ∩ Ioc (sublevelRadius K t u) (radialRadius K u) =
      Ioc (sublevelRadius K t u) (radialRadius K u) from
      inter_eq_right.mpr (fun _ hx ↦ hp.1.trans hx.1),
    ← intervalIntegral.integral_of_le hp.2.1.le, integral_pow, Nat.sub_add_cancel hn_pos,
    Nat.cast_sub hn_pos, Nat.cast_one, sub_add_cancel]

/-- Cone lower bound on `autoconvolution K` along a ray slightly inside the radial boundary. -/
theorem autoconvolution_two_smul_ge_cone {K : Set E} (hK_conv : Convex ℝ K)
    {r₀ R₀ : ℝ} (hr₀ : 0 < r₀) (hball : ball (0 : E) r₀ ⊆ K) (hK_bdd : K ⊆ closedBall (0 : E) R₀)
    (hK_closed : IsClosed K) {u : E} (hu : u ∈ sphere (0 : E) 1)
    {s : ℝ} (hs0 : 0 < s) (hs_lt : s < radialRadius K u) :
    volume.real (ball (0 : E) 1) * (r₀ / R₀) ^ Module.finrank ℝ E * s ^ Module.finrank ℝ E ≤
      autoconvolution K ((2 * (radialRadius K u - s)) • u) := by
  have hρ := radialRadius_bounds hr₀ hball hK_bdd hu
  have hρ_pos : 0 < radialRadius K u := lt_of_lt_of_le hr₀ hρ.1
  have hR₀ : 0 < R₀ := hρ_pos.trans_le hρ.2
  let p : E := (radialRadius K u - s) • u; let rad : ℝ := (s / radialRadius K u) * r₀
  have hrad_pos : 0 < rad := by positivity
  have hsub : ball p rad ⊆ K ∩ {y : E | (2 * (radialRadius K u - s)) • u - y ∈ K} := by
    intro y hy; let w : E := y - p; let θ : ℝ := s / radialRadius K u
    have hθ0 : 0 < θ := div_pos hs0 hρ_pos; have hθ1 : θ < 1 := (div_lt_one hρ_pos).mpr hs_lt
    have hθ_inv : θ * θ⁻¹ = 1 := mul_inv_cancel₀ hθ0.ne'
    have hθ_rad : θ * radialRadius K u = s := by dsimp [θ]; field_simp [hρ_pos.ne']
    have hp_comb (z : E) (hz : z ∈ ball (0 : E) r₀) :
        (1 - θ) • (radialRadius K u • u) + θ • z ∈ K :=
      hK_conv (radialRadius_smul_mem hK_closed hr₀ hball hK_bdd hu) (hball hz)
        (sub_nonneg.mpr hθ1.le) hθ0.le (sub_add_cancel 1 θ)
    have hθw : θ⁻¹ • w ∈ ball (0 : E) r₀ := by
      rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hθ0.le),
        inv_mul_lt_iff₀ hθ0]; exact mem_ball_iff_norm.mp hy
    have hy_eq : y = (1 - θ) • (radialRadius K u • u) + θ • (θ⁻¹ • w) := by
      calc y = p + w := by dsimp [w]; abel
        _ = _ := by dsimp [p]; rw [smul_smul (1 - θ), sub_mul, one_mul, hθ_rad, smul_smul θ,
          hθ_inv, one_smul, sub_smul]
    have hy2_eq : (2 * (radialRadius K u - s)) • u - y =
        (1 - θ) • (radialRadius K u • u) + θ • (θ⁻¹ • (-w)) := by
      calc (2 * (radialRadius K u - s)) • u - y = (2 * (radialRadius K u - s)) • u - (p + w) := by
            dsimp [w]; abel
        _ = _ := by
            dsimp [p]; rw [smul_smul (1 - θ), sub_mul, one_mul, hθ_rad, smul_smul θ, hθ_inv,
              one_smul, sub_smul, show (2 * (radialRadius K u - s)) • u =
                (2 : ℝ) • ((radialRadius K u - s) • u) by rw [smul_smul]]
            module
    refine ⟨hy_eq ▸ hp_comb _ hθw, ?_⟩
    change (2 * (radialRadius K u - s)) • u - y ∈ K
    exact hy2_eq ▸ hp_comb _ (by simpa [mem_ball_zero_iff, norm_neg] using hθw)
  have hrad_ge : (r₀ / R₀) * s ≤ rad := by
    rw [show (r₀ / R₀) * s = (s * r₀) * R₀⁻¹ by ring,
      show rad = (s * r₀) * (radialRadius K u)⁻¹ by dsimp [rad]; ring]
    exact mul_le_mul_of_nonneg_left (inv_anti₀ hρ_pos hρ.2) (by positivity)
  have hfin : volume (K ∩ {y : E | (2 * (radialRadius K u - s)) • u - y ∈ K}) ≠ ⊤ :=
    ne_top_of_le_ne_top (isBounded_closedBall.subset hK_bdd).measure_lt_top.ne
      (measure_mono inter_subset_left)
  calc volume.real (ball (0 : E) 1) * (r₀ / R₀) ^ Module.finrank ℝ E * s ^ Module.finrank ℝ E
      = ((r₀ / R₀) * s) ^ Module.finrank ℝ E * volume.real (ball (0 : E) 1) := by rw [mul_pow]; ring
    _ ≤ volume.real (ball p rad) := by
        rw [measureReal_def, measureReal_def, Measure.addHaar_ball_of_pos volume p hrad_pos,
          ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hrad_ge _)
          ENNReal.toReal_nonneg
    _ ≤ autoconvolution K ((2 * (radialRadius K u - s)) • u) := measureReal_mono hsub hfin

private lemma autoconvolution_two_smul_ge_innerBall {K : Set E} (hK_conv : Convex ℝ K)
    (hK_closed : IsClosed K) {r₀ R₀ : ℝ} (hr₀ : 0 < r₀) (hball : ball (0 : E) r₀ ⊆ K)
    (hK_bdd : K ⊆ closedBall (0 : E) R₀) [Nontrivial E] :
    ∃ c_ball > 0, ∀ {u : E}, u ∈ sphere (0 : E) 1 →
      let r_in := innerBallRadius K (radialRadius K u • u)
      0 < r_in → ∀ {s : ℝ}, 0 < s → s ≤ (r₀ / (4 * R₀)) * r_in →
      c_ball * r_in ^ (((Module.finrank ℝ E : ℝ) - 1) / 2) *
          s ^ (((Module.finrank ℝ E : ℝ) + 1) / 2) ≤
        autoconvolution K ((2 * (radialRadius K u - s)) • u) := by
  obtain ⟨c₁, _, hc₁_pos, _, hbounds⟩ := autoconvolution_ball_zero_one_bounds (E := E)
  obtain ⟨u₁, hu₁⟩ := (NormedSpace.sphere_nonempty (x := (0 : E)) (r := (1 : ℝ))).mpr zero_le_one
  have hρ₁ := radialRadius_bounds hr₀ hball hK_bdd hu₁
  have hR₀ : 0 < R₀ := hr₀.trans_le (hρ₁.1.trans hρ₁.2)
  have hK_comp := isCompact_of_isClosed_isBounded hK_closed (isBounded_closedBall.subset hK_bdd)
  set n : ℕ := Module.finrank ℝ E; let α₀ : ℝ := r₀ / (2 * R₀)
  refine ⟨c₁ * α₀ ^ (((n : ℝ) + 1) / 2), by positivity, fun {u} hu hr_pos {s} hs0 hs_le ↦ ?_⟩
  set r_in := innerBallRadius K (radialRadius K u • u)
  have hρ := radialRadius_bounds hr₀ hball hK_bdd hu
  have hα₀_pos : 0 < α₀ := by positivity
  set x_u : E := radialRadius K u • u
  obtain ⟨c, hc_sub, hxc⟩ :=
    exists_closedBall_innerBallRadius hK_comp (radialRadius_smul_mem hK_closed hr₀ hball hK_bdd hu)
  change closedBall c r_in ⊆ K at hc_sub; change x_u ∈ closedBall c r_in at hxc
  let ν : E := r_in⁻¹ • (x_u - c)
  have hν_norm : ‖ν‖ = 1 := by
    have hxn : ‖x_u - c‖ = r_in := le_antisymm (mem_closedBall_iff_norm.mp hxc) <| by
      by_contra hlt; push Not at hlt
      exact radialRadius_smul_notMem_interior hr₀ hball hK_bdd hu
        (interior_maximal (ball_subset_closedBall.trans hc_sub) isOpen_ball
          (mem_ball_iff_norm.mpr hlt))
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr_pos.le), hxn, inv_mul_cancel₀ hr_pos.ne']
  have hdot_ge : α₀ ≤ ⟪u, ν⟫ := by
    have hmem_ball : (r₀ / 2) • ν ∈ ball (0 : E) r₀ := by
      rw [mem_ball_zero_iff, norm_smul, hν_norm, mul_one, Real.norm_of_nonneg (by positivity)]
      linarith
    have hout := inner_sub_le_zero_of_closedBall_subset hK_conv hr_pos hc_sub hxc
      (radialRadius_smul_notMem_interior hr₀ hball hK_bdd hu) ((r₀ / 2) • ν) (hball hmem_ball)
    rw [inner_sub_left, inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq,
      hν_norm, one_pow, mul_one] at hout
    have hxu_dot : r₀ / 2 ≤ radialRadius K u * ⟪u, ν⟫ := by
      have : ⟪x_u, ν⟫ = radialRadius K u * ⟪u, ν⟫ := by
        dsimp [x_u]; rw [inner_smul_left, RCLike.conj_to_real]
      linarith
    have h_pos : 0 < ⟪u, ν⟫ := by
      by_contra hle; push Not at hle
      linarith [mul_nonpos_of_nonneg_of_nonpos (hr₀.le.trans hρ.1) hle]
    dsimp [α₀]; rw [div_le_iff₀ (by positivity)]
    calc r₀ ≤ 2 * (radialRadius K u * ⟪u, ν⟫) := by linarith
      _ ≤ ⟪u, ν⟫ * (2 * R₀) := by nlinarith [hρ.2]
  let p : E := x_u - s • u
  have hp_eq : p = (radialRadius K u - s) • u := by dsimp [p, x_u]; rw [sub_smul]
  have hs_le' : s ≤ (α₀ / 2) * r_in := by
    rwa [show α₀ / 2 = r₀ / (4 * R₀) by dsimp [α₀]; ring]
  have hα₀_le : α₀ ≤ 1 / 2 := by
    dsimp [α₀]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [hρ.1, hρ.2]
  have hpc_le : ‖p - c‖ ≤ r_in - (α₀ / 2) * s := by
    refine le_of_pow_le_pow_left₀ two_ne_zero (by nlinarith) ?_
    have hxc_eq : x_u - c = r_in • ν := by
      dsimp [ν]; rw [smul_smul, mul_inv_cancel₀ hr_pos.ne', one_smul]
    have hpc_eq : p - c = r_in • ν - s • u := by dsimp [p]; rw [← hxc_eq]; abel
    rw [hpc_eq, @norm_sub_sq_real, norm_smul r_in ν, norm_smul s u, hν_norm,
      norm_eq_of_mem_sphere ⟨u, hu⟩, mul_one, mul_one, Real.norm_of_nonneg hr_pos.le,
      Real.norm_of_nonneg hs0.le, inner_smul_left, RCLike.conj_to_real, inner_smul_right,
      real_inner_comm u ν]
    have hcross : α₀ * (r_in * s) ≤ ⟪u, ν⟫ * (r_in * s) :=
      mul_le_mul_of_nonneg_right hdot_ge (by positivity)
    nlinarith [sq_nonneg ((α₀ / 2) * s)]
  have h2p_eq : (2 : ℕ) • p = (2 * (radialRadius K u - s)) • u := by
    rw [hp_eq, two_smul, ← add_smul, ← two_mul]
  have hnorm_2pc : ‖(2 • p) - 2 • c‖ = 2 * ‖p - c‖ := by
    rw [show (2 • p) - 2 • c = (2 : ℝ) • (p - c) by rw [two_smul, two_smul]; module,
      norm_smul, Real.norm_of_nonneg (by norm_num)]
  have h2p_lt : ‖r_in⁻¹ • ((2 • p) - 2 • c)‖ < 2 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr_pos.le), hnorm_2pc]
    calc r_in⁻¹ * (2 * ‖p - c‖) ≤ r_in⁻¹ * (2 * (r_in - (α₀ / 2) * s)) := by gcongr
      _ < r_in⁻¹ * (2 * r_in) := by gcongr; linarith [mul_pos hα₀_pos hs0]
      _ = 2 := by field_simp [hr_pos.ne']
  have h_diff_ge : α₀ * s ≤ 2 * r_in - ‖(2 • p) - 2 • c‖ := by linarith
  have hmono : autoconvolution (ball c r_in) ((2 * (radialRadius K u - s)) • u) ≤
      autoconvolution K ((2 * (radialRadius K u - s)) • u) := h2p_eq ▸
    autoconvolution_mono (ball_subset_closedBall.trans hc_sub)
      (ne_top_of_le_ne_top (isBounded_closedBall.subset hK_bdd).measure_lt_top.ne
        (measure_mono inter_subset_left))
  have h2_eq : 2 - ‖r_in⁻¹ • ((2 • p) - 2 • c)‖ = (2 * r_in - ‖(2 • p) - 2 • c‖) / r_in := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr_pos.le)]; field_simp [hr_pos.ne']
  calc c₁ * α₀ ^ (((n : ℝ) + 1) / 2) * r_in ^ (((n : ℝ) - 1) / 2) * s ^ (((n : ℝ) + 1) / 2)
      = c₁ * r_in ^ (((n : ℝ) - 1) / 2) * (α₀ * s) ^ (((n : ℝ) + 1) / 2) := by
        rw [Real.mul_rpow hα₀_pos.le hs0.le]; ring
    _ ≤ c₁ * r_in ^ (((n : ℝ) - 1) / 2) * (2 * r_in - ‖(2 • p) - 2 • c‖) ^ (((n : ℝ) + 1) / 2) := by
        gcongr
    _ = r_in ^ n * (c₁ * (2 - ‖r_in⁻¹ • ((2 • p) - 2 • c)‖) ^ (((n : ℝ) + 1) / 2)) := by
        rw [h2_eq, Real.div_rpow (le_trans (mul_pos hα₀_pos hs0).le h_diff_ge) hr_pos.le,
          ← Real.rpow_natCast r_in n]
        have hexp : (n : ℝ) - (((n : ℝ) + 1) / 2) = (((n : ℝ) - 1) / 2) := by ring
        rw [← hexp, Real.rpow_sub hr_pos]; ring
    _ ≤ r_in ^ n * autoconvolution (ball (0 : E) 1) (r_in⁻¹ • ((2 • p) - 2 • c)) := by
        have := ((hbounds (r_in⁻¹ • ((2 • p) - 2 • c))).1 h2p_lt).1; gcongr
    _ = autoconvolution (ball c r_in) ((2 * (radialRadius K u - s)) • u) := by
        rw [← autoconvolution_ball_eq c hr_pos (2 • p), h2p_eq]
    _ ≤ autoconvolution K ((2 * (radialRadius K u - s)) • u) := hmono

/-- Uniform integrable domination of the rescaled radial sublevel integrand by a constant
multiple of `innerBallRadius K (radialRadius K u • u) ^ (-((n - 1) / (n + 1)))`. -/
theorem sublevel_radial_integrand_le_innerBallRadius (hdim : 2 ≤ Module.finrank ℝ E)
    {K : Set E} (hK_conv : Convex ℝ K) (hK_closed : IsClosed K) {r₀ R₀ : ℝ} (hr₀ : 0 < r₀)
    (hball : ball (0 : E) r₀ ⊆ K) (hK_bdd : K ⊆ closedBall (0 : E) R₀) :
    ∃ C_dom > 0, ∀ {t : ℝ}, 0 < t → t < autoconvolution K 0 → ∀ u : sphere (0 : E) 1,
      0 < innerBallRadius K (radialRadius K u • (u : E)) →
      t ^ (-(2 / ((Module.finrank ℝ E : ℝ) + 1))) *
          ((radialRadius K u ^ Module.finrank ℝ E - sublevelRadius K t u ^ Module.finrank ℝ E) /
            (Module.finrank ℝ E : ℝ)) ≤
        C_dom * (innerBallRadius K (radialRadius K u • (u : E))) ^
          (-(((Module.finrank ℝ E : ℝ) - 1) / ((Module.finrank ℝ E : ℝ) + 1))) := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (Nat.lt_of_lt_of_le (by norm_num) hdim)
  obtain ⟨u₁, hu₁⟩ := (NormedSpace.sphere_nonempty (x := (0 : E)) (r := (1 : ℝ))).mpr zero_le_one
  have hρ₁ := radialRadius_bounds hr₀ hball hK_bdd hu₁
  have hR₀ : 0 < R₀ := hr₀.trans_le (hρ₁.1.trans hρ₁.2)
  obtain ⟨c_ball, hc_ball_pos, h_inner_lb⟩ :=
    autoconvolution_two_smul_ge_innerBall hK_conv hK_closed hr₀ hball hK_bdd
  set n : ℕ := Module.finrank ℝ E; let α₁ : ℝ := r₀ / (4 * R₀)
  let c_cone : ℝ := volume.real (ball (0 : E) 1) * (r₀ / R₀) ^ n
  have hc_cone_pos : 0 < c_cone :=
    mul_pos (ENNReal.toReal_pos (measure_ball_pos volume 0 zero_lt_one).ne' measure_ball_ne_top)
      (by positivity)
  let e2 : ℝ := 2 / ((n : ℝ) + 1); let ep : ℝ := ((n : ℝ) - 1) / ((n : ℝ) + 1)
  let K1 : ℝ := c_ball ^ (-e2); let K2 : ℝ := c_cone ^ (-e2) * α₁ ^ (-ep)
  let C_dom : ℝ := R₀ ^ (n - 1) * max K1 K2
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hdim
  refine ⟨C_dom, by positivity, fun {t} ht0 ht1 u hr_pos ↦ ?_⟩
  have hp := sublevelRadius_props hK_conv hK_closed hr₀ hball hK_bdd ht0 ht1 u.2
  set ρ := radialRadius K u; set r_t := sublevelRadius K t u; set s := ρ - r_t
  set r_in := innerBallRadius K (ρ • (u : E))
  have hs_pos : 0 < s := sub_pos.mpr hp.2.1
  have hs_lt : s < ρ := by dsimp [s]; linarith [hp.1]
  have hpow_le : (ρ ^ n - r_t ^ n) / (n : ℝ) ≤ R₀ ^ (n - 1) * s := by
    have h1 : ρ ^ n - r_t ^ n ≤ (n : ℝ) * ρ ^ (n - 1) * s := by
      have := add_pow_sub_pow_le hp.1.le hs_pos.le (by dsimp [s]; linarith : r_t + s ≤ ρ) n
      rwa [show r_t + s = ρ by dsimp [s]; ring] at this
    have h2 : ρ ^ (n - 1) ≤ R₀ ^ (n - 1) := pow_le_pow_left₀
      (hr₀.le.trans (radialRadius_bounds hr₀ hball hK_bdd u.2).1)
      (radialRadius_bounds hr₀ hball hK_bdd u.2).2 _
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < (n : ℝ))]
    calc ρ ^ n - r_t ^ n ≤ (n : ℝ) * ρ ^ (n - 1) * s := h1
      _ ≤ (n : ℝ) * R₀ ^ (n - 1) * s := by gcongr
      _ = R₀ ^ (n - 1) * s * (n : ℝ) := by ring
  have ht_eq : t = autoconvolution K ((2 * (ρ - s)) • (u : E)) := by
    rw [show ρ - s = r_t by dsimp [s]; ring, hp.2.2.1]
  have hs_bound : t ^ (-e2) * s ≤ max K1 K2 * r_in ^ (-ep) := by
    by_cases hs_small : s ≤ α₁ * r_in
    · have hlb := h_inner_lb u.2 hr_pos hs_pos hs_small; rw [← ht_eq] at hlb
      have ht_neg := Real.rpow_le_rpow_of_nonpos (by positivity) hlb
        (neg_nonpos.mpr (by positivity) : -e2 ≤ 0)
      have hpow_eq : (c_ball * r_in ^ (((n : ℝ) - 1) / 2) * s ^ (((n : ℝ) + 1) / 2)) ^ (-e2) =
          K1 * r_in ^ (-ep) * s⁻¹ := by
        rw [Real.mul_rpow (by positivity) (by positivity),
          Real.mul_rpow hc_ball_pos.le (Real.rpow_nonneg hr_pos.le _),
          ← Real.rpow_mul hr_pos.le, ← Real.rpow_mul hs_pos.le,
          show (((n : ℝ) - 1) / 2) * (-e2) = -ep by dsimp [e2, ep]; field_simp,
          show (((n : ℝ) + 1) / 2) * (-e2) = -1 by dsimp [e2]; field_simp, Real.rpow_neg_one]
      calc t ^ (-e2) * s ≤ (K1 * r_in ^ (-ep) * s⁻¹) * s :=
            mul_le_mul_of_nonneg_right (ht_neg.trans_eq hpow_eq) hs_pos.le
        _ = K1 * r_in ^ (-ep) := by field_simp [hs_pos.ne']
        _ ≤ max K1 K2 * r_in ^ (-ep) := by gcongr; exact le_max_left _ _
    · push Not at hs_small
      have hlb :=
        autoconvolution_two_smul_ge_cone hK_conv hr₀ hball hK_bdd hK_closed u.2 hs_pos hs_lt
      change c_cone * s ^ n ≤ autoconvolution K ((2 * (ρ - s)) • (u : E)) at hlb
      rw [← ht_eq] at hlb
      have ht_neg := Real.rpow_le_rpow_of_nonpos (by positivity) hlb
        (neg_nonpos.mpr (by positivity) : -e2 ≤ 0)
      have hpow_eq : (c_cone * s ^ n) ^ (-e2) * s = c_cone ^ (-e2) * s ^ (-ep) := by
        rw [Real.mul_rpow hc_cone_pos.le (pow_nonneg hs_pos.le _), ← Real.rpow_natCast s n,
          ← Real.rpow_mul hs_pos.le, mul_assoc, ← Real.rpow_add_one hs_pos.ne',
          show (n : ℝ) * (-e2) + 1 = -ep by dsimp [e2, ep]; field_simp; ring]
      have hs_pow := Real.rpow_le_rpow_of_nonpos (by positivity) hs_small.le
        (neg_nonpos.mpr (div_nonneg (by linarith) (by linarith)) : -ep ≤ 0)
      calc t ^ (-e2) * s ≤ c_cone ^ (-e2) * s ^ (-ep) :=
            (mul_le_mul_of_nonneg_right ht_neg hs_pos.le).trans_eq hpow_eq
        _ ≤ c_cone ^ (-e2) * (α₁ * r_in) ^ (-ep) := by gcongr
        _ = K2 * r_in ^ (-ep) := by rw [Real.mul_rpow (by positivity) hr_pos.le]; dsimp [K2]; ring
        _ ≤ max K1 K2 * r_in ^ (-ep) := by gcongr; exact le_max_right _ _
  calc t ^ (-e2) * ((ρ ^ n - r_t ^ n) / (n : ℝ))
      ≤ t ^ (-e2) * (R₀ ^ (n - 1) * s) :=
        mul_le_mul_of_nonneg_left hpow_le (Real.rpow_nonneg ht0.le _)
    _ = R₀ ^ (n - 1) * (t ^ (-e2) * s) := by ring
    _ ≤ R₀ ^ (n - 1) * (max K1 K2 * r_in ^ (-ep)) := by gcongr
    _ = C_dom * r_in ^ (-ep) := by dsimp [C_dom]; ring

/-- Reduction of the autoconvolution sublevel measure of a bounded convex set `Ω` with interior
point `c` to the translated closed bounded convex body `(-c) +ᵥ closure Ω` containing a ball
around the origin. -/
theorem volume_real_sublevel_eq_reduced {Ω : Set E} (hΩ_conv : Convex ℝ Ω)
    (hΩ_bdd : Bornology.IsBounded Ω) {c : E} (hc : c ∈ interior Ω) :
    let K : Set E := (-c) +ᵥ closure Ω
    Convex ℝ K ∧ IsClosed K ∧
      (∃ r₀ R₀ : ℝ, 0 < r₀ ∧ ball (0 : E) r₀ ⊆ K ∧ K ⊆ closedBall (0 : E) R₀) ∧
      ∀ t : ℝ, volume.real {x ∈ Ω + Ω | autoconvolution Ω x < t} =
        volume.real {y ∈ K + K | autoconvolution K y < t} := by
  intro K
  have hK_closed : IsClosed K := by
    rw [show K = (fun x : E ↦ c + x) ⁻¹' closure Ω by
      ext x; simp [K, mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add]]
    exact isClosed_closure.preimage (continuous_const.add continuous_id)
  obtain ⟨r₀, hr₀, hball_c⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hc)
  have hball : ball (0 : E) r₀ ⊆ K := fun x hx ↦
    ⟨c + x, subset_closure (hball_c (by simpa [mem_ball, dist_eq_norm] using hx)),
      by simp [vadd_eq_add]⟩
  obtain ⟨R₀, _, hR₀⟩ := (hΩ_bdd.closure.vadd (-c)).exists_pos_norm_le
  have hae_add : Ω + Ω =ᵐ[volume] closure Ω + closure Ω := by
    have h1 : Ω + Ω ⊆ closure Ω + closure Ω := add_subset_add subset_closure subset_closure
    have h2 : closure Ω + closure Ω ⊆ closure (Ω + Ω) := by
      rintro _ ⟨x, hx, y, hy, rfl⟩
      have hsub_img : (fun p : E × E ↦ p.1 + p.2) '' (Ω ×ˢ Ω) ⊆ Ω + Ω := by
        rintro _ ⟨⟨a, b⟩, ⟨ha, hb⟩, rfl⟩; exact ⟨a, ha, b, hb, rfl⟩
      have hmem : (x, y) ∈ closure (Ω ×ˢ Ω) := by rw [closure_prod_eq]; exact ⟨hx, hy⟩
      exact closure_mono hsub_img
        (image_closure_subset_closure_image continuous_add ⟨(x, y), hmem, rfl⟩)
    have hae_cl : Ω + Ω =ᵐ[volume] closure (Ω + Ω) :=
      (closure_ae_eq_of_null_frontier ((hΩ_conv.add hΩ_conv).addHaar_frontier volume)).symm
    exact ae_eq_set.mpr
      ⟨by rw [sdiff_eq_empty.mpr h1, measure_empty],
       measure_mono_null (sdiff_subset_sdiff_left h2) (ae_eq_set.mp hae_cl).2⟩
  refine ⟨hΩ_conv.closure.vadd (-c), hK_closed,
    ⟨r₀, R₀, hr₀, hball, fun x hx ↦ mem_closedBall_zero_iff.mpr (hR₀ x hx)⟩, fun t ↦ ?_⟩
  have hsub_ae : {x ∈ Ω + Ω | autoconvolution Ω x < t} =ᵐ[volume]
      {x ∈ closure Ω + closure Ω | autoconvolution (closure Ω) x < t} := by
    filter_upwards [hae_add] with x hx; simp only [autoconvolution_closure_eq hΩ_conv, hx]
  have hpre : {y ∈ K + K | autoconvolution K y < t} = (fun y : E ↦ (2 • c) + y) ⁻¹'
      {x ∈ closure Ω + closure Ω | autoconvolution (closure Ω) x < t} := by
    ext y; simp only [mem_ofPred_eq, mem_preimage]
    have hadd : y ∈ K + K ↔ (2 • c) + y ∈ closure Ω + closure Ω := by
      constructor
      · rintro ⟨_, ⟨x₁, hx₁, rfl⟩, _, ⟨x₂, hx₂, rfl⟩, rfl⟩
        exact ⟨x₁, hx₁, x₂, hx₂, by simp [vadd_eq_add, two_nsmul]; abel⟩
      · rintro ⟨x₁, hx₁, x₂, hx₂, hxy⟩
        refine ⟨-c +ᵥ x₁, ⟨x₁, hx₁, rfl⟩, -c +ᵥ x₂, ⟨x₂, hx₂, rfl⟩, ?_⟩
        change (-c +ᵥ x₁) + (-c +ᵥ x₂) = y
        change x₁ + x₂ = (2 • c) + y at hxy
        calc (-c +ᵥ x₁) + (-c +ᵥ x₂) = (x₁ + x₂) - (c + c) := by simp [vadd_eq_add]; abel
          _ = y := by rw [hxy, two_smul]; abel
    have hω : autoconvolution K y = autoconvolution (closure Ω) ((2 • c) + y) := by
      dsimp [K]; rw [autoconvolution_vadd_apply,
        show y - 2 • (-c) = (2 • c) + y by rw [smul_neg, sub_neg_eq_add, add_comm]]
    rw [hadd, hω]
  rw [measureReal_def, measureReal_def, measure_congr hsub_ae, ← measure_preimage_add _ (2 • c),
    ← hpre]

end PolarAndDomination

end Convex
