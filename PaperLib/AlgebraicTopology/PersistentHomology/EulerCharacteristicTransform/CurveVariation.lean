module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.ContDiff
import Mathlib.Order.Interval.Set.Union
import TauCeti.Topology.EMetricSpace.CurveLength

/-!
# Curve Variation, Regular Sublevel Decomposition, and Curvature-Chord Bounds

Analytic and geometric curve-variation pillars underlying one-dimensional Euler characteristic
transform stability:
1. One-dimensional Sard's theorem on compact intervals (`volume_image_derivWithin_eq_zero`),
   showing that the critical values of a $C^1$ function on `[a, b]` have Lebesgue measure zero.
2. Regular sublevel thresholds (`IsRegularSublevelVal`), full-measure regularity, finiteness of
   regular level sets, and canonical decomposition of `{u ∈ [a, b] | f u ≤ t}` into finitely many
   pairwise disjoint nondegenerate closed intervals together with the boundary-adjusted Euler count
   identity `2 * k = #{f = t} + 1_{f a ≤ t} + 1_{f b ≤ t}`.
3. Banach indicatrix integrability of level-set multiplicities and the sharp chord-excess $L^1$
   bound (`integrable_ncard_levelSet_of_contDiffOn`, `integral_ncard_levelSet_le_of_contDiffOn`,
   `integral_abs_ncard_sub_chord_indicator_le`).
4. Directional Cauchy–Schwarz curve-chord variation bound (`integral_abs_inner_derivWithin_sub_le`
   and `integral_abs_inner_derivWithin_sub_le_of_norm_le`) controlling directional total variation
   minus chord displacement in terms of `ℓ - ‖γ u₂ - γ u₁‖`.
5. Midpoint curvature-chord inequality (`arclength_sub_chord_le_of_second_derivWithin_le`) bounding
   `ℓ - ‖γ u₂ - γ u₁‖ ≤ M^2 * ℓ^3 / 24` for constant-speed $C^2$ curves of curvature at most `M`,
   instantiated on constant-speed circular arcs in `ℝ²` (`constSpeedCircleArc`,
   `arclength_sub_chord_constSpeedCircleArc_le`,
   `arclength_sub_chord_constSpeedCircleArc_pi_div_two`).

## Main declarations

- `PaperLib.AlgebraicTopology.volume_image_derivWithin_eq_zero`
- `PaperLib.AlgebraicTopology.IsRegularSublevelVal`,
  `PaperLib.AlgebraicTopology.isRegularSublevelVal_def`,
  `PaperLib.AlgebraicTopology.isRegularSublevelVal_iff`,
  `PaperLib.AlgebraicTopology.IsRegularSublevelVal.eventually_ae`,
  `PaperLib.AlgebraicTopology.IsRegularSublevelVal.finite_levelSet`,
  `PaperLib.AlgebraicTopology.IsRegularSublevelVal.exists_disjoint_Icc_decomposition`
- `PaperLib.AlgebraicTopology.integrable_ncard_levelSet_of_contDiffOn`,
  `PaperLib.AlgebraicTopology.integral_ncard_levelSet_le_of_contDiffOn`,
  `PaperLib.AlgebraicTopology.integral_abs_ncard_sub_chord_indicator_le`
- `PaperLib.AlgebraicTopology.integral_abs_inner_derivWithin_sub_le_of_norm_le`,
  `PaperLib.AlgebraicTopology.integral_abs_inner_derivWithin_sub_le`
- `PaperLib.AlgebraicTopology.arclength_sub_chord_le_of_second_derivWithin_le`,
  `PaperLib.AlgebraicTopology.constSpeedCircleArc`,
  `PaperLib.AlgebraicTopology.constSpeedCircleArc_def`,
  `PaperLib.AlgebraicTopology.constSpeedCircleArc_apply`,
  `PaperLib.AlgebraicTopology.arclength_sub_chord_constSpeedCircleArc_le`,
  `PaperLib.AlgebraicTopology.arclength_sub_chord_constSpeedCircleArc_pi_div_two`
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace PaperLib.AlgebraicTopology

/-! ### 1. One-Dimensional Sard's Theorem -/

private lemma image_Icc_subset_of_norm_derivWithin_le {f : ℝ → ℝ} {a b x₁ x₂ c η : ℝ}
    (hf : DifferentiableOn ℝ f (Icc a b)) (hsub : Icc x₁ x₂ ⊆ Icc a b)
    (hc : c ∈ Icc x₁ x₂) (hη : 0 ≤ η)
    (hbound : ∀ u ∈ Icc x₁ x₂, ‖derivWithin f (Icc a b) u‖ ≤ η) :
    f '' Icc x₁ x₂ ⊆ Icc (f c - η * (x₂ - x₁)) (f c + η * (x₂ - x₁)) := by
  rintro _ ⟨u, hu, rfl⟩
  have hderiv : ∀ v ∈ Icc x₁ x₂, HasDerivWithinAt f (derivWithin f (Icc a b) v) (Icc x₁ x₂) v :=
    fun v hv ↦ (hf v (hsub hv)).hasDerivWithinAt.mono hsub
  have hlip := (convex_Icc x₁ x₂).norm_image_sub_le_of_norm_hasDerivWithin_le
    hderiv hbound hc hu
  rw [Real.norm_eq_abs, Real.norm_eq_abs] at hlip
  have hdist : |u - c| ≤ x₂ - x₁ := abs_sub_le_iff.mpr ⟨by linarith [hu.2, hc.1],
    by linarith [hc.2, hu.1]⟩
  have hmul : |f u - f c| ≤ η * (x₂ - x₁) :=
    hlip.trans (mul_le_mul_of_nonneg_left hdist hη)
  obtain ⟨hl, hr⟩ := abs_sub_le_iff.mp hmul
  exact ⟨by linarith, by linarith⟩

/-- **One-dimensional Sard's theorem on a compact interval.** For any $C^1$ function
`f : ℝ → ℝ` on `[a, b]`, the image of the set of critical points
`{u ∈ [a, b] | derivWithin f [a, b] u = 0}` has Lebesgue measure zero. -/
theorem volume_image_derivWithin_eq_zero {f : ℝ → ℝ} {a b : ℝ}
    (hf : ContDiffOn ℝ 1 f (Icc a b)) :
    volume (f '' {u ∈ Icc a b | derivWithin f (Icc a b) u = 0}) = 0 := by
  rcases le_or_gt b a with hab | hab
  · have hsub : ({u ∈ Icc a b | derivWithin f (Icc a b) u = 0}).Subsingleton :=
      fun x hx y hy ↦ le_antisymm (hx.1.2.trans (hab.trans hy.1.1))
        (hy.1.2.trans (hab.trans hx.1.1))
    exact (hsub.image f).finite.measure_zero volume
  set C := {u ∈ Icc a b | derivWithin f (Icc a b) u = 0}
  obtain ⟨hdiff, hcont'⟩ := (contDiffOn_one_iff_derivWithin (uniqueDiffOn_Icc hab)).mp hf
  have huc := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hcont')
  suffices hle : ∀ ε : ℝ, 0 < ε → volume (f '' C) ≤ ENNReal.ofReal ε by
    refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun r hr _ ↦ ?_) bot_le
    simpa [ENNReal.ofReal_coe_nnreal] using hle r (NNReal.coe_pos.mpr hr)
  intro ε hε
  have _hba : 0 < b - a := sub_pos.mpr hab
  let η : ℝ := ε / (2 * (b - a))
  have hη : 0 < η := div_pos hε (by positivity)
  obtain ⟨δ, hδ, hmod⟩ := huc η hη
  obtain ⟨n, hn⟩ := exists_nat_gt ((b - a) / δ)
  let N : ℕ := n + 1
  have hN_pos : (0 : ℝ) < N := by positivity
  have hmesh : (b - a) / N < δ := by
    rw [div_lt_iff₀ hN_pos]
    have hn' : (b - a) / δ < N := hn.trans (by exact_mod_cast Nat.lt_succ_self n)
    linarith [(div_lt_iff₀ hδ).mp hn']
  let x (k : ℕ) : ℝ := a + k * ((b - a) / N)
  have hx0 : x 0 = a := by simp [x]
  have hxN : x N = b := by simp only [x]; field_simp; ring
  have hmono : Monotone x := fun i j hij ↦ by
    dsimp [x]
    gcongr
  have hcov : C ⊆ ⋃ k ∈ Finset.range N, C ∩ Icc (x k) (x (k + 1)) := by
    intro u hu
    rcases hu.1.1.eq_or_lt with rfl | hau
    · exact mem_biUnion (Finset.mem_range.mpr (Nat.succ_pos n))
        ⟨hu, hx0.le, hx0 ▸ hmono (Nat.zero_le 1)⟩
    · have hu_ioc : u ∈ Ioc (x 0) (x N) := ⟨hx0.symm ▸ hau, hxN.symm ▸ hu.1.2⟩
      obtain ⟨k, hk, huk⟩ := mem_iUnion₂.mp (Ioc_subset_biUnion_Ioc N x hu_ioc)
      exact mem_biUnion hk ⟨hu, Ioc_subset_Icc_self huk⟩
  have himg : f '' C ⊆ ⋃ k ∈ Finset.range N, f '' (C ∩ Icc (x k) (x (k + 1))) := by
    rintro _ ⟨u, hu, rfl⟩
    obtain ⟨k, hk, huk⟩ := mem_iUnion₂.mp (hcov hu)
    exact mem_biUnion hk ⟨u, huk, rfl⟩
  refine (measure_mono himg).trans ((measure_biUnion_finset_le _ _).trans ?_)
  have hterm : ∀ k ∈ Finset.range N,
      volume (f '' (C ∩ Icc (x k) (x (k + 1)))) ≤ ENNReal.ofReal (ε / N) := by
    intro k hk
    have hk' : k < N := Finset.mem_range.mp hk
    rcases (C ∩ Icc (x k) (x (k + 1))).eq_empty_or_nonempty with hemp | ⟨c, hcC, hcI⟩
    · simp [hemp]
    have hsub_k : Icc (x k) (x (k + 1)) ⊆ Icc a b :=
      Icc_subset_Icc (hx0 ▸ hmono k.zero_le) (hxN ▸ hmono hk')
    have hlen_k : x (k + 1) - x k = (b - a) / N := by simp only [x]; push_cast; ring
    have hbound_k : ∀ u ∈ Icc (x k) (x (k + 1)), ‖derivWithin f (Icc a b) u‖ ≤ η := by
      intro u hu
      have hdist_uc : dist u c < δ := by
        rw [Real.dist_eq]
        refine (abs_sub_le_iff.mpr ⟨?_, ?_⟩).trans_lt (hlen_k ▸ hmesh)
        · linarith [hu.2, hcI.1]
        · linarith [hcI.2, hu.1]
      have hlt := hmod u (hsub_k hu) c hcC.1 hdist_uc
      rw [Real.dist_eq, hcC.2, sub_zero, ← Real.norm_eq_abs] at hlt
      exact hlt.le
    have hinc : f '' (C ∩ Icc (x k) (x (k + 1))) ⊆
        Icc (f c - η * (x (k + 1) - x k)) (f c + η * (x (k + 1) - x k)) :=
      (image_mono inter_subset_right).trans
        (image_Icc_subset_of_norm_derivWithin_le hdiff hsub_k hcI hη.le hbound_k)
    refine (measure_mono hinc).trans ?_
    rw [Real.volume_Icc]
    refine ENNReal.ofReal_le_ofReal ?_
    have heq : (f c + η * (x (k + 1) - x k)) - (f c - η * (x (k + 1) - x k)) = ε / N := by
      rw [hlen_k]
      dsimp [η]
      field_simp
      ring
    exact heq.le
  calc
    ∑ k ∈ Finset.range N, volume (f '' (C ∩ Icc (x k) (x (k + 1))))
      ≤ ∑ _k ∈ Finset.range N, ENNReal.ofReal (ε / N) := Finset.sum_le_sum hterm
    _ = N * ENNReal.ofReal (ε / N) := by simp
    _ = ENNReal.ofReal ε := by
      rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg N),
        mul_div_cancel₀ ε hN_pos.ne']

/-! ### 2. Regular Sublevel Interval Decomposition -/

/-- A threshold `t : ℝ` is a regular sublevel value of `f : ℝ → ℝ` on `[a, b]` when `a < b`,
`f` is $C^1$ on `[a, b]`, neither endpoint value equals `t`, and `derivWithin f [a, b]` is
nonzero at every point of `[a, b]` where `f u = t`. -/
def IsRegularSublevelVal (f : ℝ → ℝ) (a b t : ℝ) : Prop :=
  a < b ∧ ContDiffOn ℝ 1 f (Icc a b) ∧ f a ≠ t ∧ f b ≠ t ∧
    ∀ u ∈ Icc a b, f u = t → derivWithin f (Icc a b) u ≠ 0

/-- Definitional unfolding of `IsRegularSublevelVal`. -/
theorem isRegularSublevelVal_def (f : ℝ → ℝ) (a b t : ℝ) :
    IsRegularSublevelVal f a b t ↔
      a < b ∧ ContDiffOn ℝ 1 f (Icc a b) ∧ f a ≠ t ∧ f b ≠ t ∧
        ∀ u ∈ Icc a b, f u = t → derivWithin f (Icc a b) u ≠ 0 :=
  Iff.rfl

/-- Characterization of `IsRegularSublevelVal`. -/
@[grind =]
theorem isRegularSublevelVal_iff {f : ℝ → ℝ} {a b t : ℝ} :
    IsRegularSublevelVal f a b t ↔
      a < b ∧ ContDiffOn ℝ 1 f (Icc a b) ∧ f a ≠ t ∧ f b ≠ t ∧
        ∀ u ∈ Icc a b, f u = t → derivWithin f (Icc a b) u ≠ 0 :=
  Iff.rfl

/-- Almost every real threshold `t` is a regular sublevel value of a $C^1$ function `f` on a
nondegenerate compact interval `[a, b]`. -/
theorem IsRegularSublevelVal.eventually_ae {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hf : ContDiffOn ℝ 1 f (Icc a b)) :
    ∀ᵐ t : ℝ, IsRegularSublevelVal f a b t := by
  have hcrit := measure_eq_zero_iff_ae_notMem.mp (volume_image_derivWithin_eq_zero hf)
  have hend := measure_eq_zero_iff_ae_notMem.mp ((Set.toFinite {f a, f b}).measure_zero volume)
  filter_upwards [hcrit, hend] with t ht_crit ht_end
  refine ⟨hab, hf, ?_, ?_, ?_⟩
  · intro hfa
    exact ht_end (by simp [hfa])
  · intro hfb
    exact ht_end (by simp [hfb])
  · intro u hu hfu hdu
    exact ht_crit ⟨u, ⟨hu, hdu⟩, hfu⟩

/-- The level set `{u ∈ [a, b] | f u = t}` at a regular sublevel value `t` is finite. -/
theorem IsRegularSublevelVal.finite_levelSet {f : ℝ → ℝ} {a b t : ℝ}
    (h : IsRegularSublevelVal f a b t) :
    {u ∈ Icc a b | f u = t}.Finite := by
  obtain ⟨hab, hf, -, -, hreg⟩ := h
  obtain ⟨hdiff, -⟩ := (contDiffOn_one_iff_derivWithin (uniqueDiffOn_Icc hab)).mp hf
  set R := {u ∈ Icc a b | f u = t}
  have hR_closed : IsClosed R := by
    have hpre : R = Icc a b ∩ f ⁻¹' {t} := rfl
    rw [hpre]
    exact hf.continuousOn.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
  have hR_compact : IsCompact R := isCompact_Icc.of_isClosed_subset hR_closed fun _ hx ↦ hx.1
  have hiso : ∀ x ∈ R, ∃ V : Set ℝ, IsOpen V ∧ x ∈ V ∧ R ∩ V ⊆ {x} := by
    intro x hx
    have hd : derivWithin f (Icc a b) x ≠ 0 := hreg x hx.1 hx.2
    have hslope := hasDerivWithinAt_iff_tendsto_slope.mp (hdiff x hx.1).hasDerivWithinAt
    have hev : ∀ᶠ u in 𝓝[Icc a b \ {x}] x, slope f x u ≠ 0 :=
      hslope.eventually (isOpen_ne.mem_nhds hd)
    obtain ⟨V, hV_mem, hV_open, hV_sub⟩ := eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp hev)
    refine ⟨V, hV_open, hV_sub, ?_⟩
    rintro u ⟨huR, huV⟩
    by_contra hux
    have hsl : slope f x u ≠ 0 := hV_mem u huV ⟨huR.1, hux⟩
    apply hsl
    simp [slope_def_field, huR.2, hx.2]
  choose V hV_open hxV hRV using hiso
  obtain ⟨s, hs_cov⟩ := hR_compact.elim_finite_subcover (fun x : R ↦ V x x.2)
    (fun x ↦ hV_open x x.2) (fun x hx ↦ mem_iUnion.mpr ⟨⟨x, hx⟩, hxV x hx⟩)
  have hsub : R ⊆ ⋃ x ∈ s, {(x : ℝ)} := by
    intro u hu
    obtain ⟨x, hxs, huV⟩ := mem_iUnion₂.mp (hs_cov hu)
    exact mem_biUnion hxs (hRV x x.2 ⟨hu, huV⟩)
  exact (s.finite_toSet.biUnion fun x _ ↦ finite_singleton (x : ℝ)).subset hsub

private lemma slot_sign_const {f : ℝ → ℝ} {p q t : ℝ} (hpq : p < q)
    (hf : ContinuousOn f (Icc p q)) (hnoroot : ∀ u ∈ Ioo p q, f u ≠ t) :
    (f ((p + q) / 2) < t → ∀ u ∈ Ioo p q, f u < t) ∧
      (¬ f ((p + q) / 2) < t → ∀ u ∈ Ioo p q, t < f u) := by
  let m : ℝ := (p + q) / 2
  have hmid : m ∈ Ioo p q := ⟨by dsimp [m]; linarith, by dsimp [m]; linarith⟩
  constructor
  · intro hlt u hu
    by_contra hge
    have hgt : t < f u := lt_of_le_of_ne (not_lt.mp hge) (hnoroot u hu).symm
    rcases le_total m u with hmu | hum
    · have hsub : Icc m u ⊆ Ioo p q := fun x hx ↦ ⟨hmid.1.trans_le hx.1, hx.2.trans_lt hu.2⟩
      obtain ⟨w, hw, hfw⟩ := intermediate_value_Icc hmu
        (hf.mono (hsub.trans Ioo_subset_Icc_self)) ⟨hlt.le, hgt.le⟩
      exact hnoroot w (hsub hw) hfw
    · have hsub : Icc u m ⊆ Ioo p q := fun x hx ↦ ⟨hu.1.trans_le hx.1, hx.2.trans_lt hmid.2⟩
      obtain ⟨w, hw, hfw⟩ := intermediate_value_Icc' hum
        (hf.mono (hsub.trans Ioo_subset_Icc_self)) ⟨hlt.le, hgt.le⟩
      exact hnoroot w (hsub hw) hfw
  · intro hge u hu
    have hmid_gt : t < f m := lt_of_le_of_ne (not_lt.mp hge) (hnoroot m hmid).symm
    by_contra hle
    have hlt : f u < t := lt_of_le_of_ne (not_lt.mp hle) (hnoroot u hu)
    rcases le_total u m with hum | hmu
    · have hsub : Icc u m ⊆ Ioo p q := fun x hx ↦ ⟨hu.1.trans_le hx.1, hx.2.trans_lt hmid.2⟩
      obtain ⟨w, hw, hfw⟩ := intermediate_value_Icc hum
        (hf.mono (hsub.trans Ioo_subset_Icc_self)) ⟨hlt.le, hmid_gt.le⟩
      exact hnoroot w (hsub hw) hfw
    · have hsub : Icc m u ⊆ Ioo p q := fun x hx ↦ ⟨hmid.1.trans_le hx.1, hx.2.trans_lt hu.2⟩
      obtain ⟨w, hw, hfw⟩ := intermediate_value_Icc' hmu
        (hf.mono (hsub.trans Ioo_subset_Icc_self)) ⟨hlt.le, hmid_gt.le⟩
      exact hnoroot w (hsub hw) hfw

private lemma endpoint_lt_iff_slot_lt_left {f : ℝ → ℝ} {p q t : ℝ} (hpq : p < q)
    (hf : ContinuousOn f (Icc p q)) (hfp : f p ≠ t) (hnoroot : ∀ u ∈ Ioo p q, f u ≠ t) :
    f p < t ↔ f ((p + q) / 2) < t := by
  have hmid_mem : (p + q) / 2 ∈ Ioo p q := ⟨by linarith, by linarith⟩
  have hsub : Icc p ((p + q) / 2) ⊆ Icc p q := Icc_subset_Icc_right hmid_mem.2.le
  constructor
  · intro hlt
    by_contra hge
    have hgt : t < f ((p + q) / 2) :=
      lt_of_le_of_ne (not_lt.mp hge) (hnoroot _ hmid_mem).symm
    obtain ⟨w, hw, hfw⟩ := intermediate_value_Icc hmid_mem.1.le (hf.mono hsub) ⟨hlt.le, hgt.le⟩
    have hw_open : w ∈ Ioo p q :=
      ⟨lt_of_le_of_ne hw.1 fun h ↦ hfp (h ▸ hfw), hw.2.trans_lt hmid_mem.2⟩
    exact hnoroot w hw_open hfw
  · intro hlt
    by_contra hge
    have hgt : t < f p := lt_of_le_of_ne (not_lt.mp hge) hfp.symm
    obtain ⟨w, hw, hfw⟩ := intermediate_value_Icc' hmid_mem.1.le (hf.mono hsub) ⟨hlt.le, hgt.le⟩
    have hw_open : w ∈ Ioo p q :=
      ⟨lt_of_le_of_ne hw.1 fun h ↦ hfp (h ▸ hfw),
        (lt_of_le_of_ne hw.2 fun h ↦ hnoroot _ hmid_mem (h ▸ hfw)).trans hmid_mem.2⟩
    exact hnoroot w hw_open hfw

private lemma endpoint_lt_iff_slot_lt_right {f : ℝ → ℝ} {p q t : ℝ} (hpq : p < q)
    (hf : ContinuousOn f (Icc p q)) (hfq : f q ≠ t) (hnoroot : ∀ u ∈ Ioo p q, f u ≠ t) :
    f q < t ↔ f ((p + q) / 2) < t := by
  have hmid_mem : (p + q) / 2 ∈ Ioo p q := ⟨by linarith, by linarith⟩
  have hsub : Icc ((p + q) / 2) q ⊆ Icc p q := Icc_subset_Icc_left hmid_mem.1.le
  constructor
  · intro hlt
    by_contra hge
    have hgt : t < f ((p + q) / 2) :=
      lt_of_le_of_ne (not_lt.mp hge) (hnoroot _ hmid_mem).symm
    obtain ⟨w, hw, hfw⟩ := intermediate_value_Icc' hmid_mem.2.le (hf.mono hsub) ⟨hlt.le, hgt.le⟩
    have hw_open : w ∈ Ioo p q :=
      ⟨hmid_mem.1.trans_le hw.1, lt_of_le_of_ne hw.2 fun h ↦ hfq (h.symm ▸ hfw)⟩
    exact hnoroot w hw_open hfw
  · intro hlt
    by_contra hge
    have hgt : t < f q := lt_of_le_of_ne (not_lt.mp hge) hfq.symm
    obtain ⟨w, hw, hfw⟩ := intermediate_value_Icc hmid_mem.2.le (hf.mono hsub) ⟨hlt.le, hgt.le⟩
    have hw_open : w ∈ Ioo p q :=
      ⟨hmid_mem.1.trans_le hw.1, lt_of_le_of_ne hw.2 fun h ↦ hfq (h.symm ▸ hfw)⟩
    exact hnoroot w hw_open hfw

private lemma sign_change_across_interior_root {f : ℝ → ℝ} {a b p x q t : ℝ}
    (hf : ContDiffOn ℝ 1 f (Icc a b)) (hp : a ≤ p) (hpx : p < x) (hxq : x < q) (hq : q ≤ b)
    (hfx : f x = t) (hdx : derivWithin f (Icc a b) x ≠ 0)
    (hnoroot_l : ∀ u ∈ Ioo p x, f u ≠ t) (hnoroot_r : ∀ u ∈ Ioo x q, f u ≠ t) :
    (f ((p + x) / 2) < t) ↔ ¬ (f ((x + q) / 2) < t) := by
  have hx_ioo : x ∈ Ioo a b := ⟨hp.trans_lt hpx, hxq.trans_le hq⟩
  have hab : a < b := hx_ioo.1.trans hx_ioo.2
  obtain ⟨hdiff, -⟩ := (contDiffOn_one_iff_derivWithin (uniqueDiffOn_Icc hab)).mp hf
  have hd : HasDerivAt f (derivWithin f (Icc a b) x) x :=
    (hdiff x ⟨hx_ioo.1.le, hx_ioo.2.le⟩).hasDerivWithinAt.hasDerivAt
      (Icc_mem_nhds hx_ioo.1 hx_ioo.2)
  obtain ⟨ht_left, ht_right⟩ := hasDerivAt_iff_tendsto_slope_left_right.mp hd
  have hcont_l : ContinuousOn f (Icc p x) := hf.continuousOn.mono (Icc_subset_Icc hp hx_ioo.2.le)
  have hcont_r : ContinuousOn f (Icc x q) := hf.continuousOn.mono (Icc_subset_Icc hx_ioo.1.le hq)
  obtain ⟨hl_neg, hl_pos⟩ := slot_sign_const hpx hcont_l hnoroot_l
  obtain ⟨hr_neg, hr_pos⟩ := slot_sign_const hxq hcont_r hnoroot_r
  constructor
  · intro hln hrn
    have hd_nonneg : 0 ≤ derivWithin f (Icc a b) x := by
      refine ge_of_tendsto ht_left ?_
      filter_upwards [Ioo_mem_nhdsLT hpx] with u hu
      rw [slope_def_field, hfx]
      exact div_nonneg_of_nonpos (sub_nonpos.mpr (hl_neg hln u hu).le) (sub_nonpos.mpr hu.2.le)
    have hd_nonpos : derivWithin f (Icc a b) x ≤ 0 := by
      refine le_of_tendsto ht_right ?_
      filter_upwards [Ioo_mem_nhdsGT hxq] with u hu
      rw [slope_def_field, hfx]
      exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hr_neg hrn u hu).le)
        (sub_nonneg.mpr hu.1.le)
    exact hdx (le_antisymm hd_nonpos hd_nonneg)
  · intro hnot_rn
    by_contra hnot_ln
    have hd_nonpos : derivWithin f (Icc a b) x ≤ 0 := by
      refine le_of_tendsto ht_left ?_
      filter_upwards [Ioo_mem_nhdsLT hpx] with u hu
      rw [slope_def_field, hfx]
      exact div_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (hl_pos hnot_ln u hu).le)
        (sub_nonpos.mpr hu.2.le)
    have hd_nonneg : 0 ≤ derivWithin f (Icc a b) x := by
      refine ge_of_tendsto ht_right ?_
      filter_upwards [Ioo_mem_nhdsGT hxq] with u hu
      rw [slope_def_field, hfx]
      exact div_nonneg (sub_nonneg.mpr (hr_pos hnot_rn u hu).le) (sub_nonneg.mpr hu.1.le)
    exact hdx (le_antisymm hd_nonpos hd_nonneg)

private lemma two_mul_sum_range_succ (g : ℕ → ℕ) :
    ∀ r : ℕ, 2 * ∑ j ∈ Finset.range (r + 1), g j =
      (∑ j ∈ Finset.range r, (g j + g (j + 1))) + g 0 + g r
  | 0 => by simp; omega
  | r + 1 => by
    rw [Finset.sum_range_succ, Nat.mul_add, two_mul_sum_range_succ g r,
      Finset.sum_range_succ (fun j ↦ g j + g (j + 1)) r]
    omega

private lemma two_mul_card_filter_neg_slots {r : ℕ} {f : ℝ → ℝ} {a b t : ℝ}
    (hfa : f a ≠ t) (hfb : f b ≠ t) (mid : Fin (r + 1) → ℝ)
    (hfa_slot : f a < t ↔ f (mid ⟨0, Nat.succ_pos r⟩) < t)
    (hfb_slot : f b < t ↔ f (mid ⟨r, Nat.lt_succ_self r⟩) < t)
    (halt : ∀ (j j' : Fin (r + 1)), j.val + 1 = j'.val → (f (mid j) < t ↔ ¬ f (mid j') < t))
    [DecidablePred fun j : Fin (r + 1) ↦ f (mid j) < t] :
    2 * (Finset.univ.filter fun j : Fin (r + 1) ↦ f (mid j) < t).card =
      r + (if f a ≤ t then 1 else 0) + (if f b ≤ t then 1 else 0) := by
  let g (n : ℕ) : ℕ := if hn : n < r + 1 then (if f (mid ⟨n, hn⟩) < t then 1 else 0) else 0
  have hsum_g : ∑ n ∈ Finset.range (r + 1), g n =
      (Finset.univ.filter fun j : Fin (r + 1) ↦ f (mid j) < t).card := by
    rw [← Fin.sum_univ_eq_sum_range]
    simp only [g, Fin.is_lt, ↓reduceDIte, Finset.sum_boole]
    rfl
  have hpair : ∀ n ∈ Finset.range r, g n + g (n + 1) = 1 := by
    intro n hn
    have hn' : n < r := Finset.mem_range.mp hn
    have hn1 : n < r + 1 := by omega
    have hn2 : n + 1 < r + 1 := by omega
    have hiff := halt ⟨n, hn1⟩ ⟨n + 1, hn2⟩ rfl
    simp only [g, hn1, hn2, ↓reduceDIte]
    by_cases hlt : f (mid ⟨n, hn1⟩) < t
    · simp [hlt, hiff.mp hlt]
    · have hlt2 : f (mid ⟨n + 1, hn2⟩) < t := by
        by_contra h2
        exact hlt (hiff.mpr h2)
      simp [hlt, hlt2]
  have hg0 : g 0 = if f a ≤ t then 1 else 0 := by
    have hle_iff : f a ≤ t ↔ f a < t := ⟨fun hle ↦ lt_of_le_of_ne hle hfa, le_of_lt⟩
    simp only [g, Nat.succ_pos r, ↓reduceDIte, hle_iff, hfa_slot]
  have hgm : g r = if f b ≤ t then 1 else 0 := by
    have hle_iff : f b ≤ t ↔ f b < t := ⟨fun hle ↦ lt_of_le_of_ne hle hfb, le_of_lt⟩
    simp only [g, Nat.lt_succ_self r, ↓reduceDIte, hle_iff, hfb_slot]
  rw [← hsum_g, ← hg0, ← hgm, two_mul_sum_range_succ g r, Finset.sum_congr rfl hpair]
  simp

/-- **Canonical interval decomposition of regular sublevel sets.** At any regular sublevel value
`t` of `f` on `[a, b]`, the sublevel set `{u ∈ [a, b] | f u ≤ t}` decomposes into `k` pairwise
disjoint nondegenerate closed intervals `[l i, r i] ⊆ [a, b]` on whose open interiors `f < t`,
with each endpoint either an interval boundary point where `f < t` or an interior root of `f = t`,
satisfying `2 * k = #{u ∈ [a, b] | f u = t} + 1_{f a ≤ t} + 1_{f b ≤ t}`. -/
theorem IsRegularSublevelVal.exists_disjoint_Icc_decomposition {f : ℝ → ℝ} {a b t : ℝ}
    (h : IsRegularSublevelVal f a b t) :
    ∃ (k : ℕ) (l r : Fin k → ℝ),
      (∀ i, a ≤ l i ∧ l i < r i ∧ r i ≤ b) ∧
      (Pairwise fun i j ↦ Disjoint (Icc (l i) (r i)) (Icc (l j) (r j))) ∧
      ({u ∈ Icc a b | f u ≤ t} = ⋃ i : Fin k, Icc (l i) (r i)) ∧
      (∀ i, ∀ u ∈ Ioo (l i) (r i), f u < t) ∧
      (∀ i, (l i = a ∧ f a < t) ∨ (l i ∈ Ioo a b ∧ f (l i) = t)) ∧
      (∀ i, (r i = b ∧ f b < t) ∨ (r i ∈ Ioo a b ∧ f (r i) = t)) ∧
      2 * k = {u ∈ Icc a b | f u = t}.ncard +
        (if f a ≤ t then 1 else 0) + (if f b ≤ t then 1 else 0) := by
  classical
  have hfin := h.finite_levelSet
  obtain ⟨hab, hf, hfa, hfb, hreg⟩ := h
  let RF : Finset ℝ := hfin.toFinset
  have ha_notMem : a ∉ RF := by simp [RF, hfa]
  have hb_notMem : b ∉ RF := by simp [RF, hfb]
  have hRF_ioo : ∀ x ∈ RF, x ∈ Ioo a b ∧ f x = t := by
    intro x hx
    obtain ⟨hx_ab, hfx⟩ := hfin.mem_toFinset.mp hx
    exact ⟨⟨lt_of_le_of_ne hx_ab.1 fun heq ↦ hfa (heq ▸ hfx),
      lt_of_le_of_ne hx_ab.2 fun heq ↦ hfb (heq.symm ▸ hfx)⟩, hfx⟩
  let S : Finset ℝ := insert a (insert b RF)
  let m : ℕ := RF.card + 1
  have hm_pos : 0 < m := Nat.succ_pos _
  have hS_card : S.card = m + 1 := by
    have ha_nb : a ∉ insert b RF := by
      simp only [Finset.mem_insert, not_or]
      exact ⟨hab.ne, ha_notMem⟩
    rw [Finset.card_insert_of_notMem ha_nb, Finset.card_insert_of_notMem hb_notMem]
  let z : Fin (m + 1) ↪o ℝ := S.orderEmbOfFin hS_card
  have hS_sub : (S : Set ℝ) ⊆ Icc a b := by
    intro x hx
    simp only [S, Finset.coe_insert, mem_insert_iff, Finset.mem_coe] at hx
    rcases hx with rfl | rfl | hxR
    · exact left_mem_Icc.mpr hab.le
    · exact right_mem_Icc.mpr hab.le
    · exact ⟨(hRF_ioo x hxR).1.1.le, (hRF_ioo x hxR).1.2.le⟩
  have hz0 : z 0 = a := by
    have h0 : z ⟨0, Nat.succ_pos m⟩ = S.min' ⟨a, by simp [S]⟩ :=
      Finset.orderEmbOfFin_zero hS_card (Nat.succ_pos m)
    exact h0.trans (le_antisymm (Finset.min'_le S a (by simp [S]))
      (Finset.le_min' S _ _ fun y hy ↦ (hS_sub hy).1))
  have hzm : z (Fin.last m) = b := by
    have hlast : z ⟨m, Nat.lt_succ_self m⟩ = S.max' ⟨b, by simp [S]⟩ :=
      Finset.orderEmbOfFin_last hS_card (Nat.succ_pos m)
    exact hlast.trans (le_antisymm (Finset.max'_le S _ _ fun y hy ↦ (hS_sub hy).2)
      (Finset.le_max' S b (by simp [S])))
  have hz_int : ∀ p : Fin (m + 1), 0 < p.val → p.val < m → z p ∈ Ioo a b ∧ f (z p) = t := by
    intro p hp0 hpm
    have hmem : z p ∈ S := Finset.orderEmbOfFin_mem S hS_card p
    have hza : z p ≠ a := by
      rw [← hz0]
      exact (z.strictMono (show (0 : Fin (m + 1)) < p from hp0)).ne'
    have hzb : z p ≠ b := by
      rw [← hzm]
      exact (z.strictMono (show p < Fin.last m from hpm)).ne
    simp only [S, Finset.mem_insert] at hmem
    rcases hmem with h1 | h2 | hR
    · exact absurd h1 hza
    · exact absurd h2 hzb
    · exact hRF_ioo (z p) hR
  have hz_lt : ∀ j : Fin m, z j.castSucc < z j.succ :=
    fun j ↦ z.strictMono j.castSucc_lt_succ
  have hz_bounds : ∀ j : Fin m, a ≤ z j.castSucc ∧ z j.succ ≤ b :=
    fun j ↦ ⟨(hS_sub (Finset.orderEmbOfFin_mem S hS_card j.castSucc)).1,
      (hS_sub (Finset.orderEmbOfFin_mem S hS_card j.succ)).2⟩
  have hz_ab : ∀ j : Fin m, Icc (z j.castSucc) (z j.succ) ⊆ Icc a b :=
    fun j ↦ Icc_subset_Icc (hz_bounds j).1 (hz_bounds j).2
  have hslot_noroot : ∀ j : Fin m, ∀ u ∈ Ioo (z j.castSucc) (z j.succ), f u ≠ t := by
    intro j u hu hfu
    have huS : u ∈ (S : Set ℝ) := by
      have huR : u ∈ RF := hfin.mem_toFinset.mpr ⟨hz_ab j (Ioo_subset_Icc_self hu), hfu⟩
      simp [S, huR]
    rw [← Finset.range_orderEmbOfFin S hS_card] at huS
    obtain ⟨p, rfl⟩ := huS
    have h1 : j.val < p.val := by
      simpa [Fin.lt_def] using z.lt_iff_lt.mp hu.1
    have h2 : p.val < j.val + 1 := by
      simpa [Fin.lt_def] using z.lt_iff_lt.mp hu.2
    omega
  let mid (j : Fin m) : ℝ := (z j.castSucc + z j.succ) / 2
  have hfa_slot : ∀ j : Fin m, j.val = 0 → (f a < t ↔ f (mid j) < t) := by
    intro j hj0
    have hjeq : z j.castSucc = a := by
      rw [show j.castSucc = 0 from Fin.ext (by simpa using hj0), hz0]
    have hlt := hz_lt j
    have hcont := hf.continuousOn.mono (hz_ab j)
    have hnr := hslot_noroot j
    dsimp [mid]
    rw [hjeq] at hlt hcont hnr ⊢
    exact endpoint_lt_iff_slot_lt_left hlt hcont hfa hnr
  have hfb_slot : ∀ j : Fin m, j.val + 1 = m → (f b < t ↔ f (mid j) < t) := by
    intro j hjm
    have hjeq : z j.succ = b := by
      rw [show j.succ = Fin.last m from Fin.ext (by simpa using hjm), hzm]
    have hlt := hz_lt j
    have hcont := hf.continuousOn.mono (hz_ab j)
    have hnr := hslot_noroot j
    dsimp [mid]
    rw [hjeq] at hlt hcont hnr ⊢
    exact endpoint_lt_iff_slot_lt_right hlt hcont hfb hnr
  have halt : ∀ (j j' : Fin m), j.val + 1 = j'.val → (f (mid j) < t ↔ ¬ f (mid j') < t) := by
    intro j j' hjj'
    have hxeq : z j.succ = z j'.castSucc := by
      congr 1
      ext
      simpa using hjj'
    have hp_int := hz_int j.succ (by simp) (by simp; omega)
    have hlt_j := hz_lt j
    have hnr_j := hslot_noroot j
    dsimp [mid]
    rw [hxeq] at hp_int hlt_j hnr_j ⊢
    exact sign_change_across_interior_root hf (hz_bounds j).1 hlt_j (hz_lt j')
      (hz_bounds j').2 hp_int.2 (hreg _ ⟨hp_int.1.1.le, hp_int.1.2.le⟩ hp_int.2)
      hnr_j (hslot_noroot j')
  let Nslots : Finset (Fin m) := Finset.univ.filter fun j ↦ f (mid j) < t
  let k : ℕ := Nslots.card
  let e : Fin k ↪o Fin m := Nslots.orderEmbOfFin rfl
  let l (i : Fin k) : ℝ := z (e i).castSucc
  let r (i : Fin k) : ℝ := z (e i).succ
  have he_neg : ∀ i : Fin k, f (mid (e i)) < t :=
    fun i ↦ (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem Nslots rfl i)).2
  have hslot_le : ∀ j ∈ Nslots, ∀ u ∈ Icc (z j.castSucc) (z j.succ), f u ≤ t := by
    intro j hj u hu
    have hj_neg : f (mid j) < t := (Finset.mem_filter.mp hj).2
    rcases eq_or_lt_of_le hu.1 with rfl | hlu
    · by_cases hj0 : j.val = 0
      · have hjeq : z j.castSucc = a := by
          rw [show j.castSucc = 0 from Fin.ext (by simpa using hj0), hz0]
        rw [hjeq]
        exact ((hfa_slot j hj0).mpr hj_neg).le
      · exact (hz_int j.castSucc (Nat.pos_of_ne_zero hj0) (by simp [j.isLt])).2.le
    · rcases eq_or_lt_of_le hu.2 with rfl | hur
      · by_cases hjm : j.val + 1 = m
        · have hjeq : z j.succ = b := by
            rw [show j.succ = Fin.last m from Fin.ext (by simpa using hjm), hzm]
          rw [hjeq]
          exact ((hfb_slot j hjm).mpr hj_neg).le
        · exact (hz_int j.succ (by simp) (by simp; omega)).2.le
      · exact ((slot_sign_const (hz_lt j) (hf.continuousOn.mono (hz_ab j))
          (hslot_noroot j)).1 hj_neg u ⟨hlu, hur⟩).le
  refine ⟨k, l, r, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    exact ⟨(hz_bounds (e i)).1, hz_lt (e i), (hz_bounds (e i)).2⟩
  · intro i i' hii'
    wlog hlt_ii' : i < i' generalizing i i'
    · exact (this hii'.symm (lt_of_le_of_ne (not_lt.mp hlt_ii') hii'.symm)).symm
    have he_lt : (e i).val < (e i').val := e.strictMono hlt_ii'
    have hnot_adj : (e i).val + 1 ≠ (e i').val :=
      fun hadj ↦ (halt (e i) (e i') hadj).mp (he_neg i) (he_neg i')
    have hsep : r i < l i' := z.strictMono (show (e i).succ < (e i').castSucc by
      change (e i).val + 1 < (e i').val
      omega)
    exact disjoint_left.mpr fun u hu hu' ↦ by linarith [hu.2, hu'.1]
  · apply Subset.antisymm
    · intro u ⟨hu_ab, hfu⟩
      have hcov_ab : u ∈ ⋃ j : Fin m, Icc (z j.castSucc) (z j.succ) := by
        let uz (n : ℕ) : ℝ := if hn : n < m + 1 then z ⟨n, hn⟩ else b
        rcases hu_ab.1.eq_or_lt with rfl | hau
        · refine mem_iUnion.mpr ⟨⟨0, hm_pos⟩, ?_⟩
          have h0eq : (⟨0, hm_pos⟩ : Fin m).castSucc = 0 := rfl
          rw [h0eq, hz0]
          exact left_mem_Icc.mpr (hz0 ▸ h0eq ▸ (hz_lt ⟨0, hm_pos⟩).le)
        · have huz0 : uz 0 = a := by simp [uz, hz0]
          have huzm : uz m = b := by simp [uz, ← hzm, Fin.last]
          obtain ⟨n, hn, hun⟩ := mem_iUnion₂.mp (Ioc_subset_biUnion_Ioc m uz
            ⟨huz0.symm ▸ hau, huzm.symm ▸ hu_ab.2⟩)
          have hn' : n < m := Finset.mem_range.mp hn
          have hn1 : n < m + 1 := by omega
          have hn2 : n + 1 < m + 1 := by omega
          have hsub_u : u ∈ Icc (z ⟨n, hn1⟩) (z ⟨n + 1, hn2⟩) := by
            have hun' := Ioc_subset_Icc_self hun
            simpa only [uz, hn1, hn2, ↓reduceDIte] using hun'
          exact mem_iUnion.mpr ⟨⟨n, hn'⟩, hsub_u⟩
      obtain ⟨j, huj⟩ := mem_iUnion.mp hcov_ab
      suffices ∃ j' ∈ Nslots, u ∈ Icc (z j'.castSucc) (z j'.succ) by
        obtain ⟨j', hj', huj'⟩ := this
        have hj'_rng : j' ∈ Set.range e := by
          rw [Finset.range_orderEmbOfFin Nslots rfl]
          exact hj'
        obtain ⟨i, rfl⟩ := hj'_rng
        exact mem_iUnion.mpr ⟨i, huj'⟩
      by_cases hjN : j ∈ Nslots
      · exact ⟨j, hjN, huj⟩
      have hj_pos_sign : ¬ f (mid j) < t := by simpa [Nslots] using hjN
      rcases eq_or_lt_of_le huj.1 with rfl | hlu
      · by_cases hj0 : j.val = 0
        · exfalso
          have hjeq : z j.castSucc = a := by
            rw [show j.castSucc = 0 from Fin.ext (by simpa using hj0), hz0]
          have hfa_lt : f a < t := lt_of_le_of_ne (hjeq ▸ hfu) hfa
          exact hj_pos_sign ((hfa_slot j hj0).mp hfa_lt)
        · let j_prev : Fin m := ⟨j.val - 1, by omega⟩
          have hadj : j_prev.val + 1 = j.val := by simp [j_prev]; omega
          have hj_prev_neg : f (mid j_prev) < t := (halt j_prev j hadj).mpr hj_pos_sign
          have hzeq : z j.castSucc = z j_prev.succ := by congr 1; ext; simp [j_prev]; omega
          exact ⟨j_prev, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj_prev_neg⟩,
            hzeq.symm ▸ right_mem_Icc.mpr (hz_lt j_prev).le⟩
      · rcases eq_or_lt_of_le huj.2 with rfl | hur
        · by_cases hjm : j.val + 1 = m
          · exfalso
            have hjeq : z j.succ = b := by
              rw [show j.succ = Fin.last m from Fin.ext (by simpa using hjm), hzm]
            have hfb_lt : f b < t := lt_of_le_of_ne (hjeq ▸ hfu) hfb
            exact hj_pos_sign ((hfb_slot j hjm).mp hfb_lt)
          · let j_next : Fin m := ⟨j.val + 1, by omega⟩
            have hj_next_neg : f (mid j_next) < t := by
              by_contra hnot
              exact hj_pos_sign ((halt j j_next rfl).mpr hnot)
            have hzeq : z j.succ = z j_next.castSucc := rfl
            exact ⟨j_next, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj_next_neg⟩,
              hzeq.symm ▸ left_mem_Icc.mpr (hz_lt j_next).le⟩
        · exfalso
          have hgt := (slot_sign_const (hz_lt j) (hf.continuousOn.mono (hz_ab j))
            (hslot_noroot j)).2 hj_pos_sign u ⟨hlu, hur⟩
          linarith
    · refine iUnion_subset fun i u hu ↦ ⟨hz_ab (e i) hu, ?_⟩
      exact hslot_le (e i) (Finset.orderEmbOfFin_mem Nslots rfl i) u hu
  · intro i u hu
    exact (slot_sign_const (hz_lt (e i)) (hf.continuousOn.mono (hz_ab (e i)))
      (hslot_noroot (e i))).1 (he_neg i) u hu
  · intro i
    by_cases hi0 : (e i).val = 0
    · left
      have hjeq : (e i).castSucc = 0 := Fin.ext (by simpa using hi0)
      exact ⟨by simp [l, hjeq, hz0], (hfa_slot (e i) hi0).mpr (he_neg i)⟩
    · right
      exact hz_int (e i).castSucc (Nat.pos_of_ne_zero hi0) (by simp [(e i).isLt])
  · intro i
    by_cases him : (e i).val + 1 = m
    · left
      have hjeq : (e i).succ = Fin.last m := Fin.ext (by simpa using him)
      exact ⟨by simp [r, hjeq, hzm], (hfb_slot (e i) him).mpr (he_neg i)⟩
    · right
      exact hz_int (e i).succ (by simp) (by simp; omega)
  · rw [Set.ncard_eq_toFinset_card _ hfin]
    exact two_mul_card_filter_neg_slots hfa hfb mid (hfa_slot ⟨0, hm_pos⟩ rfl)
      (hfb_slot ⟨RF.card, Nat.lt_succ_self _⟩ rfl) halt

/-! ### 3. Banach Indicatrix & Chord-Excess Inequality -/

private lemma eVariationOn_le_lintegral_enorm_derivWithin {f : ℝ → ℝ} {u₁ u₂ : ℝ}
    (hf : ContDiffOn ℝ 1 f (Icc u₁ u₂)) :
    eVariationOn f (Icc u₁ u₂) ≤ ∫⁻ u in Icc u₁ u₂, ‖derivWithin f (Icc u₁ u₂) u‖ₑ := by
  rw [eVariationOn.eVariationOn_eq_strictMonoOn]
  refine iSup_le ?_
  rintro ⟨n, v, hv, hvs⟩
  have hsub (i : ℕ) (hi : i < n) : Icc (v i) (v (i + 1)) ⊆ Icc u₁ u₂ :=
    Icc_subset_Icc (hvs i (by simp; omega)).1 (hvs (i + 1) (by simp; omega)).2
  have hvlt (i : ℕ) (hi : i < n) : v i < v (i + 1) :=
    hv (by simp; omega) (by simp; omega) (by omega)
  have hterm (i : ℕ) (hi : i ∈ Finset.range n) :
      edist (f (v (i + 1))) (f (v i)) ≤
        ∫⁻ u in Ioc (v i) (v (i + 1)), ‖derivWithin f (Icc u₁ u₂) u‖ₑ := by
    have hi' : i < n := Finset.mem_range.mp hi
    rw [eDist_eq_eNorm_sub]
    refine (eNorm_sub_le_lintegral_derivWithin_Icc_of_contDiffOn_Icc
      (hf.mono (hsub i hi')) (hvlt i hi').le).trans_eq ?_
    rw [← restrict_Ioo_eq_restrict_Icc, ← restrict_Ioo_eq_restrict_Ioc]
    refine lintegral_congr_ae ?_
    filter_upwards [self_mem_ae_restrict measurableSet_Ioo] with u hu
    have hu_big : u ∈ Ioo u₁ u₂ :=
      ⟨(hvs i (by simp; omega)).1.trans_lt hu.1, hu.2.trans_le (hvs (i + 1) (by simp; omega)).2⟩
    rw [derivWithin_of_mem_nhds (Icc_mem_nhds hu.1 hu.2),
      derivWithin_of_mem_nhds (Icc_mem_nhds hu_big.1 hu_big.2)]
  have hdisj : (Finset.range n : Set ℕ).PairwiseDisjoint fun i ↦ Ioc (v i) (v (i + 1)) := by
    intro i hi j hj hij
    wlog hlt : i < j generalizing i j
    · exact (this hj hi hij.symm (lt_of_le_of_ne (not_lt.mp hlt) hij.symm)).symm
    have hj' : j < n := Finset.mem_range.mp hj
    have hvij : v (i + 1) ≤ v j :=
      hv.monotoneOn (by simp; omega) (by simp; omega) (by omega)
    exact disjoint_left.mpr fun u hui huj ↦ by linarith [hui.2, huj.1, hvij]
  have hunion_sub : (⋃ i ∈ Finset.range n, Ioc (v i) (v (i + 1))) ⊆ Icc u₁ u₂ :=
    iUnion₂_subset fun i hi ↦ Ioc_subset_Icc_self.trans (hsub i (Finset.mem_range.mp hi))
  calc
    ∑ i ∈ Finset.range n, edist (f (v (i + 1))) (f (v i))
      ≤ ∑ i ∈ Finset.range n, ∫⁻ u in Ioc (v i) (v (i + 1)), ‖derivWithin f (Icc u₁ u₂) u‖ₑ :=
        Finset.sum_le_sum hterm
    _ = ∫⁻ u in ⋃ i ∈ Finset.range n, Ioc (v i) (v (i + 1)), ‖derivWithin f (Icc u₁ u₂) u‖ₑ :=
      (lintegral_biUnion_finset hdisj (fun _ _ ↦ measurableSet_Ioc) _).symm
    _ ≤ ∫⁻ u in Icc u₁ u₂, ‖derivWithin f (Icc u₁ u₂) u‖ₑ :=
      lintegral_mono_set hunion_sub

private lemma aestronglyMeasurable_ncard_levelSet {f : ℝ → ℝ} {u₁ u₂ : ℝ}
    (hf : ContDiffOn ℝ 1 f (Icc u₁ u₂)) :
    AEStronglyMeasurable (fun t : ℝ ↦ ((Icc u₁ u₂ ∩ f ⁻¹' {t}).ncard : ℝ)) volume := by
  classical
  rcases le_or_gt u₂ u₁ with hu | hu
  · have hsub : (Icc u₁ u₂).Subsingleton :=
      fun x hx y hy ↦ le_antisymm (hx.2.trans (hu.trans hy.1)) (hy.2.trans (hu.trans hx.1))
    have hae : (fun t : ℝ ↦ ((Icc u₁ u₂ ∩ f ⁻¹' {t}).ncard : ℝ)) =ᵐ[volume] 0 := by
      have hnull : volume (f '' Icc u₁ u₂) = 0 := (hsub.image f).finite.measure_zero volume
      filter_upwards [measure_eq_zero_iff_ae_notMem.mp hnull] with t ht
      have hemp : Icc u₁ u₂ ∩ f ⁻¹' {t} = ∅ :=
        eq_empty_of_forall_notMem fun x hx ↦ ht ⟨x, hx.1, hx.2⟩
      simp [hemp]
    exact aestronglyMeasurable_zero.congr hae.symm
  let δ (n : ℕ) : ℝ := (u₂ - u₁) / (n + 1 : ℕ)
  let v (n i : ℕ) : ℝ := u₁ + i * δ n
  have hv0 (n : ℕ) : v n 0 = u₁ := by simp [v]
  have hvn (n : ℕ) : v n (n + 1) = u₂ := by simp only [v, δ]; field_simp; ring
  have hv_strict (n : ℕ) : StrictMono (v n) := fun i j hij ↦ by
    dsimp [v, δ]
    have hpos : 0 < (u₂ - u₁) / (n + 1 : ℕ) := div_pos (sub_pos.mpr hu) (by positivity)
    have hij' : (i : ℝ) < (j : ℝ) := Nat.cast_lt.mpr hij
    linarith [mul_lt_mul_of_pos_right hij' hpos]
  have hmesh (n i : ℕ) : v n (i + 1) - v n i = δ n := by simp only [v]; push_cast; ring
  have hδ_lim : Tendsto δ atTop (𝓝 0) :=
    (tendsto_const_div_atTop_nhds_zero_nat (u₂ - u₁)).comp (tendsto_add_atTop_nat 1)
  have hsub (n i : ℕ) (hi : i < n + 1) : Icc (v n i) (v n (i + 1)) ⊆ Icc u₁ u₂ :=
    Icc_subset_Icc (hv0 n ▸ (hv_strict n).monotone i.zero_le)
      (hvn n ▸ (hv_strict n).monotone hi)
  let N (n : ℕ) (t : ℝ) : ℝ :=
    ∑ i ∈ Finset.range (n + 1), (f '' Icc (v n i) (v n (i + 1))).indicator 1 t
  have hN_meas (n : ℕ) : Measurable (N n) :=
    Finset.measurable_sum _ fun i hi ↦ measurable_const.indicator
      (isCompact_Icc.image_of_continuousOn
        (hf.continuousOn.mono (hsub n i (Finset.mem_range.mp hi)))).measurableSet
  let P : Set ℝ := ⋃ n : ℕ, (fun i ↦ f (v n i)) '' Iic (n + 1)
  have hP_null : volume P = 0 :=
    (countable_iUnion fun n ↦ ((finite_Iic (n + 1)).image _).countable).measure_zero volume
  refine aestronglyMeasurable_of_tendsto_ae atTop (fun n ↦ (hN_meas n).aestronglyMeasurable) ?_
  filter_upwards [IsRegularSublevelVal.eventually_ae hu hf,
    measure_eq_zero_iff_ae_notMem.mp hP_null] with t ht_reg ht_notP
  apply tendsto_nhds_of_eventually_eq
  have hfin_t := ht_reg.finite_levelSet
  let F := hfin_t.toFinset
  have hsep : ∀ᶠ n in atTop, ∀ s ∈ F, ∀ s' ∈ F, s ≠ s' → δ n < |s - s'| := by
    simp only [Finset.eventually_all]
    intro s _ s' _
    by_cases hss' : s = s'
    · exact .of_forall fun _ hne ↦ absurd hss' hne
    · exact (hδ_lim.eventually (gt_mem_nhds (abs_pos.mpr (sub_ne_zero.mpr hss')))).mono
        fun _ hlt _ ↦ hlt
  filter_upwards [hsep] with n hn_sep
  have ht_nv : ∀ i ≤ n + 1, f (v n i) ≠ t := fun i hi heq ↦
    ht_notP (mem_iUnion.mpr ⟨n, i, hi, heq⟩)
  let I : Finset ℕ := (Finset.range (n + 1)).filter fun i ↦ t ∈ f '' Icc (v n i) (v n (i + 1))
  have hN_card : N n t = I.card := by
    simp [N, I, Set.indicator_apply, Finset.sum_boole]
  have hF_ncard : (Icc u₁ u₂ ∩ f ⁻¹' {t}).ncard = F.card :=
    Set.ncard_eq_toFinset_card _ hfin_t
  rw [hN_card, hF_ncard]
  norm_cast
  have hcov_s : ∀ s : ℝ, s ∈ F → ∃ i ∈ I, s ∈ Icc (v n i) (v n (i + 1)) := by
    intro s hs
    obtain ⟨hs_ab, hfs⟩ := hfin_t.mem_toFinset.mp hs
    have hs_gt : v n 0 < s := lt_of_le_of_ne (hv0 n ▸ hs_ab.1) fun h ↦
      ht_nv 0 (Nat.zero_le _) (h ▸ hfs)
    obtain ⟨i, hi_rng, hsi⟩ := mem_iUnion₂.mp
      (Ioc_subset_biUnion_Ioc (n + 1) (v n) ⟨hs_gt, hvn n ▸ hs_ab.2⟩)
    exact ⟨i, Finset.mem_filter.mpr ⟨hi_rng, s, Ioc_subset_Icc_self hsi, hfs⟩,
      Ioc_subset_Icc_self hsi⟩
  choose! idx hidx_mem hidx_icc using hcov_s
  refine le_antisymm ?_ ?_
  · have hpt : ∀ i : ℕ, i ∈ I → ∃ s ∈ F, s ∈ Ioo (v n i) (v n (i + 1)) := by
      intro i hi
      obtain ⟨hi_rng, s, hs_icc, hfs⟩ := Finset.mem_filter.mp hi
      have hi_lt : i < n + 1 := Finset.mem_range.mp hi_rng
      refine ⟨s, hfin_t.mem_toFinset.mpr ⟨hsub n i hi_lt hs_icc, hfs⟩,
        lt_of_le_of_ne hs_icc.1 fun h ↦ ht_nv i (by omega) (h ▸ hfs),
        lt_of_le_of_ne hs_icc.2 fun h ↦ ht_nv (i + 1) (by omega) (h.symm ▸ hfs)⟩
    choose! pt hpt_F hpt_ioo using hpt
    refine Finset.card_le_card_of_injOn pt (fun i hi ↦ hpt_F i hi) fun i hi j hj hij ↦ ?_
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have h1 := (hpt_ioo i hi).2
      have h2 : v n (i + 1) ≤ v n j := (hv_strict n).monotone (by omega)
      have h3 := (hpt_ioo j hj).1
      linarith [hij]
    · have h1 := (hpt_ioo j hj).2
      have h2 : v n (j + 1) ≤ v n i := (hv_strict n).monotone (by omega)
      have h3 := (hpt_ioo i hi).1
      linarith [hij]
  · refine Finset.card_le_card_of_injOn idx (fun s hs ↦ hidx_mem s hs) fun s hs s' hs' heq ↦ ?_
    by_contra hne
    have hs1 := hidx_icc s hs
    have hs2 := hidx_icc s' hs'
    rw [heq] at hs1
    have hle : |s - s'| ≤ δ n := by
      rw [← hmesh n (idx s')]
      exact abs_sub_le_iff.mpr ⟨by linarith [hs1.2, hs2.1], by linarith [hs2.2, hs1.1]⟩
    exact (hn_sep s hs s' hs' hne).not_ge hle

/-- **Banach indicatrix integrability.** For any $C^1$ function `f : ℝ → ℝ` on `[u₁, u₂]`, the
level-set multiplicity `t ↦ #{u ∈ [u₁, u₂] | f u = t}` is Lebesgue integrable on `ℝ`. -/
theorem integrable_ncard_levelSet_of_contDiffOn {f : ℝ → ℝ} {u₁ u₂ : ℝ}
    (hf : ContDiffOn ℝ 1 f (Icc u₁ u₂)) :
    Integrable (fun t : ℝ ↦ ((Icc u₁ u₂ ∩ f ⁻¹' {t}).ncard : ℝ)) volume := by
  refine ⟨aestronglyMeasurable_ncard_levelSet hf, ?_⟩
  rcases le_or_gt u₂ u₁ with hu | hu
  · have hsub : (Icc u₁ u₂).Subsingleton :=
      fun x hx y hy ↦ le_antisymm (hx.2.trans (hu.trans hy.1)) (hy.2.trans (hu.trans hx.1))
    have hnull : volume (f '' Icc u₁ u₂) = 0 := (hsub.image f).finite.measure_zero volume
    have hae : (fun t : ℝ ↦ ‖((Icc u₁ u₂ ∩ f ⁻¹' {t}).ncard : ℝ)‖ₑ) =ᵐ[volume] 0 := by
      filter_upwards [measure_eq_zero_iff_ae_notMem.mp hnull] with t ht
      have hemp : Icc u₁ u₂ ∩ f ⁻¹' {t} = ∅ :=
        eq_empty_of_forall_notMem fun x hx ↦ ht ⟨x, hx.1, hx.2⟩
      simp [hemp]
    rw [HasFiniteIntegral, lintegral_congr_ae hae]
    simp
  obtain ⟨-, hcont'⟩ := (contDiffOn_one_iff_derivWithin (uniqueDiffOn_Icc hu)).mp hf
  have hint_deriv : IntegrableOn (derivWithin f (Icc u₁ u₂)) (Icc u₁ u₂) volume :=
    hcont'.integrableOn_Icc
  have hae_eq : (fun t : ℝ ↦ ‖((Icc u₁ u₂ ∩ f ⁻¹' {t}).ncard : ℝ)‖ₑ) =ᵐ[volume]
      fun t : ℝ ↦ ((Icc u₁ u₂ ∩ f ⁻¹' {t}).encard : ℝ≥0∞) := by
    filter_upwards [IsRegularSublevelVal.eventually_ae hu hf] with t ht
    have hfin : (Icc u₁ u₂ ∩ f ⁻¹' {t}).Finite := ht.finite_levelSet
    rw [Real.eNorm_of_nonneg (Nat.cast_nonneg _), ENNReal.ofReal_natCast,
      ← hfin.cast_ncard_eq, ENat.toENNReal_coe]
  rw [HasFiniteIntegral, lintegral_congr_ae hae_eq, ← hausdorffMeasure_real,
    ← hf.continuousOn.eVariationOn_eq_lintegral_encard]
  exact (eVariationOn_le_lintegral_enorm_derivWithin hf).trans_lt hint_deriv.2

/-- **Banach indicatrix variation bound.** For any $C^1$ function `f : ℝ → ℝ` on `[u₁, u₂]`, the
integral of the level-set multiplicity over `ℝ` is bounded by `∫ u in [u₁, u₂], |derivWithin f|`. -/
theorem integral_ncard_levelSet_le_of_contDiffOn {f : ℝ → ℝ} {u₁ u₂ : ℝ}
    (hf : ContDiffOn ℝ 1 f (Icc u₁ u₂)) :
    ∫ t : ℝ, ((Icc u₁ u₂ ∩ f ⁻¹' {t}).ncard : ℝ) ≤
      ∫ u in Icc u₁ u₂, |derivWithin f (Icc u₁ u₂) u| := by
  rcases le_or_gt u₂ u₁ with hu | hu
  · rcases eq_or_lt_of_le hu with rfl | hlt
    · have hae : (fun t : ℝ ↦ ((Icc u₂ u₂ ∩ f ⁻¹' {t}).ncard : ℝ)) =ᵐ[volume] 0 := by
        have hnull : volume ({f u₂} : Set ℝ) = 0 := measure_singleton (f u₂)
        filter_upwards [measure_eq_zero_iff_ae_notMem.mp hnull] with t ht
        have ht' : t ≠ f u₂ := by simpa using ht
        have hemp : Icc u₂ u₂ ∩ f ⁻¹' {t} = ∅ :=
          eq_empty_of_forall_notMem fun x hx ↦ ht' ((mem_Icc.mp hx.1).1.antisymm
            (mem_Icc.mp hx.1).2 ▸ hx.2.symm)
        rw [hemp]
        simp
      rw [integral_congr_ae hae]
      simp [Measure.restrict_singleton]
    · simp [Icc_eq_empty_of_lt hlt]
  obtain ⟨-, hcont'⟩ := (contDiffOn_one_iff_derivWithin (uniqueDiffOn_Icc hu)).mp hf
  have hint_abs : IntegrableOn (fun u ↦ |derivWithin f (Icc u₁ u₂) u|) (Icc u₁ u₂) volume :=
    hcont'.norm.integrableOn_Icc
  have hae_eq : (fun t : ℝ ↦ ENNReal.ofReal ((Icc u₁ u₂ ∩ f ⁻¹' {t}).ncard : ℝ)) =ᵐ[volume]
      fun t : ℝ ↦ ((Icc u₁ u₂ ∩ f ⁻¹' {t}).encard : ℝ≥0∞) := by
    filter_upwards [IsRegularSublevelVal.eventually_ae hu hf] with t ht
    have hfin : (Icc u₁ u₂ ∩ f ⁻¹' {t}).Finite := ht.finite_levelSet
    rw [ENNReal.ofReal_natCast, ← hfin.cast_ncard_eq, ENat.toENNReal_coe]
  rw [integral_eq_lintegral_of_nonneg_ae (.of_forall fun _ ↦ Nat.cast_nonneg _)
      (aestronglyMeasurable_ncard_levelSet hf),
    integral_eq_lintegral_of_nonneg_ae (.of_forall fun _ ↦ abs_nonneg _)
      hint_abs.aestronglyMeasurable,
    lintegral_congr_ae hae_eq]
  have hvar_eq : ∫⁻ t : ℝ, ((Icc u₁ u₂ ∩ f ⁻¹' {t}).encard : ℝ≥0∞) =
      eVariationOn f (Icc u₁ u₂) := by
    rw [← hausdorffMeasure_real, hf.continuousOn.eVariationOn_eq_lintegral_encard]
  rw [hvar_eq]
  have hle : eVariationOn f (Icc u₁ u₂) ≤
      ∫⁻ u in Icc u₁ u₂, ENNReal.ofReal |derivWithin f (Icc u₁ u₂) u| := by
    refine (eVariationOn_le_lintegral_enorm_derivWithin hf).trans_eq (lintegral_congr fun u ↦ ?_)
    rw [Real.eNorm_eq_ofReal_abs]
  have hfin_rhs : (∫⁻ u in Icc u₁ u₂, ENNReal.ofReal |derivWithin f (Icc u₁ u₂) u|) ≠ ∞ := by
    refine ne_of_lt (lt_of_eq_of_lt ?_ hint_abs.2)
    refine lintegral_congr fun u ↦ ?_
    rw [Real.eNorm_of_nonneg (abs_nonneg _)]
  exact ENNReal.toReal_mono hfin_rhs hle

/-- **Banach indicatrix chord-excess inequality.** On a compact interval `[u₁, u₂]` (`u₁ ≤ u₂`),
for any $C^1$ function `f : ℝ → ℝ`, the $L^1$ norm of the difference between the level-set
multiplicity of `f` and the indicator of the endpoint chord interval
`[min (f u₁) (f u₂), max (f u₁) (f u₂)]` is at most
`(∫ u in [u₁, u₂], |derivWithin f [u₁, u₂] u|) - |f u₂ - f u₁|`. -/
theorem integral_abs_ncard_sub_chord_indicator_le {f : ℝ → ℝ} {u₁ u₂ : ℝ}
    (hu : u₁ ≤ u₂) (hf : ContDiffOn ℝ 1 f (Icc u₁ u₂)) :
    ∫ t : ℝ, |((Icc u₁ u₂ ∩ f ⁻¹' {t}).ncard : ℝ) -
        (Icc (min (f u₁) (f u₂)) (max (f u₁) (f u₂))).indicator 1 t| ≤
      (∫ u in Icc u₁ u₂, |derivWithin f (Icc u₁ u₂) u|) - |f u₂ - f u₁| := by
  let Ichord : Set ℝ := Icc (min (f u₁) (f u₂)) (max (f u₁) (f u₂))
  rcases eq_or_lt_of_le hu with rfl | hlt
  · have hae : (fun t : ℝ ↦ |((Icc u₁ u₁ ∩ f ⁻¹' {t}).ncard : ℝ) -
        Ichord.indicator 1 t|) =ᵐ[volume] 0 := by
      have hnull : volume ({f u₁} : Set ℝ) = 0 := measure_singleton (f u₁)
      filter_upwards [measure_eq_zero_iff_ae_notMem.mp hnull] with t ht
      have ht' : t ≠ f u₁ := by simpa using ht
      have hemp : Icc u₁ u₁ ∩ f ⁻¹' {t} = ∅ :=
        eq_empty_of_forall_notMem fun x hx ↦ ht' ((mem_Icc.mp hx.1).1.antisymm
          (mem_Icc.mp hx.1).2 ▸ hx.2.symm)
      have ht_nc : t ∉ Ichord := by simp [Ichord, ht']
      rw [hemp, indicator_of_notMem ht_nc]
      simp
    rw [integral_congr_ae hae]
    simp [Measure.restrict_singleton]
  have hae_nonneg : (fun t : ℝ ↦ |((Icc u₁ u₂ ∩ f ⁻¹' {t}).ncard : ℝ) - Ichord.indicator 1 t|)
      =ᵐ[volume] fun t : ℝ ↦ ((Icc u₁ u₂ ∩ f ⁻¹' {t}).ncard : ℝ) - Ichord.indicator 1 t := by
    filter_upwards [IsRegularSublevelVal.eventually_ae hlt hf] with t ht
    apply abs_of_nonneg (sub_nonneg.mpr _)
    by_cases htI : t ∈ Ichord
    · have hne_pts : Icc (min (f u₁) (f u₂)) (max (f u₁) (f u₂)) ⊆ f '' Icc u₁ u₂ := by
        rcases le_total (f u₁) (f u₂) with hle | hle
        · simpa [min_eq_left hle, max_eq_right hle] using
            intermediate_value_Icc hu hf.continuousOn
        · simpa [min_eq_right hle, max_eq_left hle] using
            intermediate_value_Icc' hu hf.continuousOn
      obtain ⟨x, hx_ab, hfx⟩ := hne_pts htI
      have hpos : 0 < (Icc u₁ u₂ ∩ f ⁻¹' {t}).ncard :=
        Set.ncard_pos ht.finite_levelSet |>.mpr ⟨x, hx_ab, hfx⟩
      rw [indicator_of_mem htI, Pi.one_apply]
      exact_mod_cast hpos
    · rw [indicator_of_notMem htI]
      exact Nat.cast_nonneg _
  have hint_ind : Integrable (Ichord.indicator (1 : ℝ → ℝ)) volume :=
    (integrableOn_const isCompact_Icc.measure_ne_top).integrable_indicator measurableSet_Icc
  have hint_ncard := integrable_ncard_levelSet_of_contDiffOn hf
  rw [integral_congr_ae hae_nonneg, integral_sub hint_ncard hint_ind]
  have hind_val : ∫ t : ℝ, Ichord.indicator (1 : ℝ → ℝ) t = |f u₂ - f u₁| := by
    change ∫ t : ℝ, Ichord.indicator (fun _ ↦ (1 : ℝ)) t = |f u₂ - f u₁|
    rw [integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul, mul_one,
      Measure.real, Real.volume_Icc,
      ENNReal.toReal_ofReal (sub_nonneg.mpr (min_le_max))]
    rcases le_total (f u₁) (f u₂) with hle | hle
    · rw [min_eq_left hle, max_eq_right hle, abs_of_nonneg (sub_nonneg.mpr hle)]
    · rw [min_eq_right hle, max_eq_left hle, abs_of_nonpos (sub_nonpos.mpr hle), neg_sub]
  rw [hind_val]
  linarith [integral_ncard_levelSet_le_of_contDiffOn hf]

/-! ### 4. Cauchy–Schwarz Curve-Chord Variation Inequality -/

private lemma setIntegral_le_sqrt_mul_sqrt_integral_sq {g : ℝ → ℝ} {u₁ u₂ : ℝ} (hu : u₁ < u₂)
    (hg_cont : ContinuousOn g (Icc u₁ u₂)) (hg_nonneg : ∀ u ∈ Icc u₁ u₂, 0 ≤ g u) :
    ∫ u in Icc u₁ u₂, g u ≤
      Real.sqrt (u₂ - u₁) * Real.sqrt (∫ u in Icc u₁ u₂, (g u) ^ 2) := by
  set A : ℝ := u₂ - u₁
  have hA : 0 < A := sub_pos.mpr hu
  set B : ℝ := ∫ u in Icc u₁ u₂, (g u) ^ 2
  have hg_int : IntegrableOn g (Icc u₁ u₂) volume := hg_cont.integrableOn_Icc
  have hg2_int : IntegrableOn (fun u ↦ (g u) ^ 2) (Icc u₁ u₂) volume :=
    (hg_cont.pow 2).integrableOn_Icc
  have hB_nonneg : 0 ≤ B := setIntegral_nonneg measurableSet_Icc fun u _ ↦ sq_nonneg (g u)
  have hquad : ∀ c : ℝ, 0 < c → ∫ u in Icc u₁ u₂, g u ≤ (c / 2) * A + B / (2 * c) := by
    intro c hc
    have hpt : ∀ u ∈ Icc u₁ u₂, g u ≤ c / 2 + (g u) ^ 2 / (2 * c) := by
      intro u _
      have hc2 : 0 < 2 * c := by positivity
      have hdiv : 0 ≤ (g u - c) ^ 2 / (2 * c) := div_nonneg (sq_nonneg (g u - c)) hc2.le
      have hident : c / 2 + (g u) ^ 2 / (2 * c) - g u = (g u - c) ^ 2 / (2 * c) := by
        field_simp
        ring
      linarith
    have hrhs_int : IntegrableOn (fun u ↦ c / 2 + (g u) ^ 2 / (2 * c)) (Icc u₁ u₂) volume :=
      (integrableOn_const isCompact_Icc.measure_ne_top).add (hg2_int.div_const (2 * c))
    have hmono := setIntegral_mono_on hg_int hrhs_int measurableSet_Icc hpt
    rw [integral_add (integrableOn_const isCompact_Icc.measure_ne_top)
      (hg2_int.div_const (2 * c)), setIntegral_const, smul_eq_mul, Measure.real,
      Real.volume_Icc, ENNReal.toReal_ofReal hA.le, integral_div] at hmono
    linarith
  rcases hB_nonneg.eq_or_lt with hB0 | hB_pos
  · have hint_nonneg : 0 ≤ ∫ u in Icc u₁ u₂, g u :=
      setIntegral_nonneg measurableSet_Icc hg_nonneg
    have hint_zero : ∫ u in Icc u₁ u₂, g u = 0 := by
      by_contra hne
      have hpos : 0 < ∫ u in Icc u₁ u₂, g u := lt_of_le_of_ne hint_nonneg (Ne.symm hne)
      have hstep := hquad ((∫ u in Icc u₁ u₂, g u) / A) (div_pos hpos hA)
      rw [← hB0, zero_div, add_zero, div_right_comm, div_mul_cancel₀ _ hA.ne'] at hstep
      linarith
    rw [hint_zero, ← hB0, Real.sqrt_zero, mul_zero]
  · set c : ℝ := Real.sqrt (B / A)
    have hc : 0 < c := Real.sqrt_pos.mpr (div_pos hB_pos hA)
    refine (hquad c hc).trans_eq ?_
    have hc_sq : c ^ 2 = B / A := Real.sq_sqrt (div_nonneg hB_pos.le hA.le)
    have halg : (c / 2) * A + B / (2 * c) = c * A := by
      have hB_eq : B = c ^ 2 * A := by rw [hc_sq, div_mul_cancel₀ _ hA.ne']
      rw [hB_eq]
      field_simp
      ring
    rw [halg]
    dsimp [c]
    rw [Real.sqrt_div hB_pos.le]
    have hsqrtA : Real.sqrt A ≠ 0 := (Real.sqrt_pos.mpr hA).ne'
    calc
      Real.sqrt B / Real.sqrt A * A
        = Real.sqrt B / Real.sqrt A * (Real.sqrt A * Real.sqrt A) := by
          rw [Real.mul_self_sqrt hA.le]
      _ = Real.sqrt A * Real.sqrt B := by field_simp [hsqrtA]

private lemma abs_inner_le_of_unit_decomp {d : ℕ} {x w_hat v : EuclideanSpace ℝ (Fin d)} {L : ℝ}
    (hL : 0 ≤ L) (hx : ‖x‖ ≤ L) (hw : ‖w_hat‖ = 1) (hv : ‖v‖ = 1) :
    |inner ℝ x v| ≤
      |inner ℝ v w_hat| * |inner ℝ x w_hat| + Real.sqrt (L ^ 2 - (inner ℝ x w_hat) ^ 2) := by
  set α : ℝ := inner ℝ x w_hat
  set c : ℝ := inner ℝ v w_hat
  have horth : inner ℝ (x - α • w_hat) (v - c • w_hat) = inner ℝ x v - c * α := by
    rw [inner_sub_left, inner_sub_right, inner_sub_right, inner_smul_left, inner_smul_right,
      inner_smul_left, inner_smul_right, real_inner_self_eq_norm_sq, hw, real_inner_comm v w_hat]
    simp only [conj_trivial, one_pow, mul_one]
    change inner ℝ x v - c * α - (α * c - α * c) = inner ℝ x v - c * α
    ring
  have hx_perp : ‖x - α • w_hat‖ ^ 2 = ‖x‖ ^ 2 - α ^ 2 := by
    rw [norm_sub_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs, hw, mul_one, sq_abs]
    change ‖x‖ ^ 2 - 2 * (α * α) + α ^ 2 = ‖x‖ ^ 2 - α ^ 2
    ring
  have hv_perp : ‖v - c • w_hat‖ ^ 2 = 1 - c ^ 2 := by
    rw [norm_sub_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs, hw, hv, mul_one, sq_abs]
    change 1 ^ 2 - 2 * (c * c) + c ^ 2 = 1 - c ^ 2
    ring
  have hv_le : ‖v - c • w_hat‖ ≤ 1 := by
    have _hsq_le : ‖v - c • w_hat‖ ^ 2 ≤ 1 ^ 2 := by linarith [hv_perp, sq_nonneg c]
    nlinarith [norm_nonneg (v - c • w_hat)]
  have hx_le : ‖x - α • w_hat‖ ≤ Real.sqrt (L ^ 2 - α ^ 2) := by
    rw [← Real.sqrt_sq (norm_nonneg _)]
    refine Real.sqrt_le_sqrt ?_
    have hnorm_sq : ‖x‖ ^ 2 ≤ L ^ 2 := sq_le_sq' (by linarith [norm_nonneg x, hL]) hx
    linarith [hx_perp]
  have hcs : |inner ℝ x v - c * α| ≤ ‖x - α • w_hat‖ * ‖v - c • w_hat‖ := by
    rw [← horth]
    exact abs_real_inner_le_norm _ _
  calc
    |inner ℝ x v| = |(inner ℝ x v - c * α) + c * α| := by ring_nf
    _ ≤ |inner ℝ x v - c * α| + |c * α| := abs_add_le _ _
    _ ≤ ‖x - α • w_hat‖ * ‖v - c • w_hat‖ + |c| * |α| := by
      rw [abs_mul]
      gcongr
    _ ≤ ‖x - α • w_hat‖ * 1 + |c| * |α| := by gcongr
    _ ≤ |c| * |α| + Real.sqrt (L ^ 2 - α ^ 2) := by linarith [hx_le]

/-- **Directional Cauchy–Schwarz curve-chord variation inequality (speed-bounded form).** For a
$C^1$ curve `γ : ℝ → ℝ^d` on `[u₁, u₂]` (`u₁ ≤ u₂`) with speed bounded by `0 ≤ L` and a unit
direction `v`, setting `ℓ := L * (u₂ - u₁)`, the directional total variation minus the chord
projection satisfies `(∫ u in [u₁, u₂], |⟨γ'(u), v⟩|) - |⟨γ(u₂) - γ(u₁), v⟩| ≤`
`(ℓ - ‖γ u₂ - γ u₁‖) + √(2 ℓ (ℓ - ‖γ u₂ - γ u₁‖))`. -/
theorem integral_abs_inner_derivWithin_sub_le_of_norm_le {d : ℕ}
    {γ : ℝ → EuclideanSpace ℝ (Fin d)} {u₁ u₂ L : ℝ} {v : EuclideanSpace ℝ (Fin d)}
    (hu : u₁ ≤ u₂) (hγ : ContDiffOn ℝ 1 γ (Icc u₁ u₂)) (hL : 0 ≤ L)
    (hspeed : ∀ u ∈ Icc u₁ u₂, ‖derivWithin γ (Icc u₁ u₂) u‖ ≤ L) (hv : ‖v‖ = 1) :
    (∫ u in Icc u₁ u₂, |inner ℝ (derivWithin γ (Icc u₁ u₂) u) v|) -
        |inner ℝ (γ u₂ - γ u₁) v| ≤
      (L * (u₂ - u₁) - ‖γ u₂ - γ u₁‖) +
        Real.sqrt (2 * (L * (u₂ - u₁)) * (L * (u₂ - u₁) - ‖γ u₂ - γ u₁‖)) := by
  set ℓ : ℝ := L * (u₂ - u₁)
  rcases eq_or_lt_of_le hu with rfl | hlt
  · simp [ℓ, Measure.restrict_singleton]
  let g : ℝ → EuclideanSpace ℝ (Fin d) := derivWithin γ (Icc u₁ u₂)
  obtain ⟨-, hg_cont⟩ := (contDiffOn_one_iff_derivWithin (uniqueDiffOn_Icc hlt)).mp hγ
  have _hℓ_nonneg : 0 ≤ ℓ := mul_nonneg hL (sub_nonneg.mpr hu)
  set w : EuclideanSpace ℝ (Fin d) := γ u₂ - γ u₁
  by_cases hw0 : w = 0
  · have hpt : ∀ u ∈ Icc u₁ u₂, |inner ℝ (g u) v| ≤ L := fun u hu_mem ↦
      (abs_real_inner_le_norm (g u) v).trans (by rw [hv, mul_one]; exact hspeed u hu_mem)
    have hint_lhs : IntegrableOn (fun u ↦ |inner ℝ (g u) v|) (Icc u₁ u₂) volume :=
      (hg_cont.inner continuousOn_const).abs.integrableOn_Icc
    have hle_ℓ : ∫ u in Icc u₁ u₂, |inner ℝ (g u) v| ≤ ℓ := by
      refine (setIntegral_mono_on hint_lhs (integrableOn_const isCompact_Icc.measure_ne_top)
        measurableSet_Icc hpt).trans_eq ?_
      rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Icc,
        ENNReal.toReal_ofReal (sub_nonneg.mpr hu), mul_comm]
    have hsqrt_nonneg : 0 ≤ Real.sqrt (2 * ℓ * ℓ) := Real.sqrt_nonneg _
    change (∫ u in Icc u₁ u₂, |inner ℝ (g u) v|) - |inner ℝ w v| ≤
      (ℓ - ‖w‖) + Real.sqrt (2 * ℓ * (ℓ - ‖w‖))
    rw [hw0, inner_zero_left, abs_zero, norm_zero, sub_zero, sub_zero]
    linarith
  have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw0
  let w_hat : EuclideanSpace ℝ (Fin d) := ‖w‖⁻¹ • w
  have hw_hat : ‖w_hat‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hw_pos), inv_mul_cancel₀ hw_pos.ne']
  set c : ℝ := inner ℝ v w_hat
  have hc_le : |c| ≤ 1 := by
    simpa [c, hv, hw_hat] using abs_real_inner_le_norm v w_hat
  let α (u : ℝ) : ℝ := inner ℝ (g u) w_hat
  have hα_cont : ContinuousOn α (Icc u₁ u₂) := hg_cont.inner continuousOn_const
  have hα_int : IntegrableOn α (Icc u₁ u₂) volume := hα_cont.integrableOn_Icc
  have hα_abs_int : IntegrableOn (fun u ↦ |α u|) (Icc u₁ u₂) volume := hα_cont.abs.integrableOn_Icc
  have hα_le : ∀ u ∈ Icc u₁ u₂, |α u| ≤ L := fun u hu_mem ↦
    (abs_real_inner_le_norm (g u) w_hat).trans (by rw [hw_hat, mul_one]; exact hspeed u hu_mem)
  have hftc_g : ∫ u in Icc u₁ u₂, g u = w := by
    have h1 := intervalIntegral.integral_derivWithin_Icc_of_contDiffOn_Icc hγ hu
    rwa [intervalIntegral.integral_of_le hu, restrict_Ioc_eq_restrict_Icc] at h1
  have hint_α_eq : ∫ u in Icc u₁ u₂, α u = ‖w‖ := by
    have hg_int : IntegrableOn g (Icc u₁ u₂) volume := hg_cont.integrableOn_Icc
    have hclm := (innerSL ℝ w_hat).integral_comp_comm hg_int
    simp only [innerSL_apply_apply] at hclm
    have hcomm : ∫ u in Icc u₁ u₂, α u = ∫ u in Icc u₁ u₂, inner ℝ w_hat (g u) :=
      setIntegral_congr_fun measurableSet_Icc fun u _ ↦ real_inner_comm w_hat (g u)
    rw [hcomm, hclm, hftc_g]
    simp only [w_hat, inner_smul_left, conj_trivial, real_inner_self_eq_norm_sq]
    field_simp [hw_pos.ne']
  have hint_abs_α_le : ∫ u in Icc u₁ u₂, |α u| ≤ ℓ := by
    refine (setIntegral_mono_on hα_abs_int (integrableOn_const isCompact_Icc.measure_ne_top)
      measurableSet_Icc hα_le).trans_eq ?_
    rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Icc,
      ENNReal.toReal_ofReal (sub_nonneg.mpr hu), mul_comm]
  have hw_le_abs_α : ‖w‖ ≤ ∫ u in Icc u₁ u₂, |α u| := by
    rw [← hint_α_eq]
    exact setIntegral_mono_on hα_int hα_abs_int measurableSet_Icc fun u _ ↦ le_abs_self (α u)
  have hw_v_eq : |inner ℝ w v| = |c| * ‖w‖ := by
    have hw_decomp : w = ‖w‖ • w_hat := by simp [w_hat, smul_smul, hw_pos.ne']
    nth_rw 1 [hw_decomp]
    rw [inner_smul_left, conj_trivial, abs_mul, abs_of_pos hw_pos, real_inner_comm v w_hat]
    change ‖w‖ * |c| = |c| * ‖w‖
    ring
  let rem (u : ℝ) : ℝ := Real.sqrt (L ^ 2 - (α u) ^ 2)
  have hrem_cont : ContinuousOn rem (Icc u₁ u₂) :=
    Real.continuous_sqrt.comp_continuousOn (continuousOn_const.sub (hα_cont.pow 2))
  have hrem_int : IntegrableOn rem (Icc u₁ u₂) volume := hrem_cont.integrableOn_Icc
  have hpt_main : ∀ u ∈ Icc u₁ u₂, |inner ℝ (g u) v| ≤ |c| * |α u| + rem u :=
    fun u hu_mem ↦ abs_inner_le_of_unit_decomp hL (hspeed u hu_mem) hw_hat hv
  have hint_lhs : IntegrableOn (fun u ↦ |inner ℝ (g u) v|) (Icc u₁ u₂) volume :=
    (hg_cont.inner continuousOn_const).abs.integrableOn_Icc
  have hlhs_le : ∫ u in Icc u₁ u₂, |inner ℝ (g u) v| ≤
      |c| * (∫ u in Icc u₁ u₂, |α u|) + ∫ u in Icc u₁ u₂, rem u := by
    have hrhs_int : IntegrableOn (fun u ↦ |c| * |α u| + rem u) (Icc u₁ u₂) volume :=
      (hα_abs_int.const_mul |c|).add hrem_int
    refine (setIntegral_mono_on hint_lhs hrhs_int measurableSet_Icc hpt_main).trans_eq ?_
    change (∫ u in Icc u₁ u₂, (|c| * |α u| + rem u)) = _
    rw [integral_add (hα_abs_int.const_mul |c|) hrem_int, integral_const_mul]
  have hrem_sq_le : ∫ u in Icc u₁ u₂, (rem u) ^ 2 ≤ 2 * L * (ℓ - ‖w‖) := by
    have hpt_sq : ∀ u ∈ Icc u₁ u₂, (rem u) ^ 2 ≤ 2 * L * (L - α u) := by
      intro u hu_mem
      have habs := hα_le u hu_mem
      have hnonneg : 0 ≤ L ^ 2 - (α u) ^ 2 := by
        have hsq : (α u) ^ 2 ≤ L ^ 2 := sq_le_sq.mpr (by rwa [abs_of_nonneg hL])
        linarith
      rw [Real.sq_sqrt hnonneg]
      obtain ⟨_hl_a, hr_a⟩ := abs_le.mp habs
      nlinarith
    have hint_rhs : IntegrableOn (fun u ↦ 2 * L * (L - α u)) (Icc u₁ u₂) volume :=
      ((integrableOn_const isCompact_Icc.measure_ne_top).sub hα_int).const_mul (2 * L)
    refine (setIntegral_mono_on (hrem_cont.pow 2).integrableOn_Icc hint_rhs
      measurableSet_Icc hpt_sq).trans_eq ?_
    rw [integral_const_mul, integral_sub (integrableOn_const isCompact_Icc.measure_ne_top) hα_int,
      setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Icc,
      ENNReal.toReal_ofReal (sub_nonneg.mpr hu), hint_α_eq]
    dsimp [ℓ]
    ring
  have hrem_bound : ∫ u in Icc u₁ u₂, rem u ≤ Real.sqrt (2 * ℓ * (ℓ - ‖w‖)) := by
    refine (setIntegral_le_sqrt_mul_sqrt_integral_sq hlt hrem_cont
      (fun u _ ↦ Real.sqrt_nonneg _)).trans ?_
    refine (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hrem_sq_le)
      (Real.sqrt_nonneg _)).trans_eq ?_
    rw [← Real.sqrt_mul (sub_nonneg.mpr hu)]
    congr 1
    dsimp [ℓ]
    ring
  have hpart1 : |c| * (∫ u in Icc u₁ u₂, |α u|) - |inner ℝ w v| ≤ ℓ - ‖w‖ := by
    rw [hw_v_eq]
    have hdiff_nonneg : 0 ≤ (∫ u in Icc u₁ u₂, |α u|) - ‖w‖ := sub_nonneg.mpr hw_le_abs_α
    have h1 : |c| * ((∫ u in Icc u₁ u₂, |α u|) - ‖w‖) ≤ 1 * ((∫ u in Icc u₁ u₂, |α u|) - ‖w‖) :=
      mul_le_mul_of_nonneg_right hc_le hdiff_nonneg
    linarith [hint_abs_α_le]
  linarith [hlhs_le, hpart1, hrem_bound]

/-- **Directional Cauchy–Schwarz curve-chord variation inequality.** For a constant-speed $C^1$
curve `γ : ℝ → ℝ^d` of speed `0 ≤ L` on `[u₁, u₂]` (`u₁ ≤ u₂`) and a unit vector `v`, setting
`ℓ := L * (u₂ - u₁)`, the directional total variation minus the chord projection is at most
`(ℓ - ‖γ u₂ - γ u₁‖) + √(2 ℓ (ℓ - ‖γ u₂ - γ u₁‖))`. -/
theorem integral_abs_inner_derivWithin_sub_le {d : ℕ}
    {γ : ℝ → EuclideanSpace ℝ (Fin d)} {u₁ u₂ L : ℝ} {v : EuclideanSpace ℝ (Fin d)}
    (hu : u₁ ≤ u₂) (hγ : ContDiffOn ℝ 1 γ (Icc u₁ u₂)) (hL : 0 ≤ L)
    (hspeed : u₁ < u₂ → ∀ u ∈ Icc u₁ u₂, ‖derivWithin γ (Icc u₁ u₂) u‖ = L) (hv : ‖v‖ = 1) :
    (∫ u in Icc u₁ u₂, |inner ℝ (derivWithin γ (Icc u₁ u₂) u) v|) -
        |inner ℝ (γ u₂ - γ u₁) v| ≤
      (L * (u₂ - u₁) - ‖γ u₂ - γ u₁‖) +
        Real.sqrt (2 * (L * (u₂ - u₁)) * (L * (u₂ - u₁) - ‖γ u₂ - γ u₁‖)) := by
  rcases eq_or_lt_of_le hu with rfl | hlt
  · simp [Measure.restrict_singleton]
  · exact integral_abs_inner_derivWithin_sub_le_of_norm_le hu hγ hL
      (fun u hu_mem ↦ (hspeed hlt u hu_mem).le) hv

/-! ### 5. Midpoint Curvature-Chord Inequality & Circular-Arc Witness -/

/-- **Midpoint curvature-chord inequality.** For a $C^2$ curve `γ : ℝ → ℝ^d` on `[u₁, u₂]`
(`u₁ < u₂`) parameterized at constant speed `0 < L` whose second derivative on `[u₁, u₂]` satisfies
`‖derivWithin (derivWithin γ [u₁, u₂]) [u₁, u₂] u‖ ≤ L^2 * M` (`0 ≤ M`), the arclength-chord excess
satisfies `ℓ - ‖γ u₂ - γ u₁‖ ≤ M^2 * ℓ^3 / 24`, where `ℓ := L * (u₂ - u₁)`. -/
theorem arclength_sub_chord_le_of_second_derivWithin_le {d : ℕ}
    {γ : ℝ → EuclideanSpace ℝ (Fin d)} {u₁ u₂ L M : ℝ}
    (hu : u₁ < u₂) (hγ : ContDiffOn ℝ 2 γ (Icc u₁ u₂)) (hL : 0 < L)
    (hspeed : ∀ u ∈ Icc u₁ u₂, ‖derivWithin γ (Icc u₁ u₂) u‖ = L) (hM : 0 ≤ M)
    (hcurv : ∀ u ∈ Icc u₁ u₂,
      ‖derivWithin (derivWithin γ (Icc u₁ u₂)) (Icc u₁ u₂) u‖ ≤ L ^ 2 * M) :
    L * (u₂ - u₁) - ‖γ u₂ - γ u₁‖ ≤ M ^ 2 * (L * (u₂ - u₁)) ^ 3 / 24 := by
  let g : ℝ → EuclideanSpace ℝ (Fin d) := derivWithin γ (Icc u₁ u₂)
  have hg_c1 : ContDiffOn ℝ 1 g (Icc u₁ u₂) :=
    hγ.derivWithin (uniqueDiffOn_Icc hu) le_rfl
  obtain ⟨hg_diff, -⟩ := (contDiffOn_one_iff_derivWithin (uniqueDiffOn_Icc hu)).mp hg_c1
  have hg_cont : ContinuousOn g (Icc u₁ u₂) := hg_c1.continuousOn
  let m : ℝ := (u₁ + u₂) / 2
  have hm_mem : m ∈ Icc u₁ u₂ := ⟨by dsimp [m]; linarith, by dsimp [m]; linarith⟩
  let τ (u : ℝ) : EuclideanSpace ℝ (Fin d) := L⁻¹ • g u
  let w₀ : EuclideanSpace ℝ (Fin d) := τ m
  have hτ_unit : ∀ u ∈ Icc u₁ u₂, ‖τ u‖ = 1 := by
    intro u hu_mem
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hL), hspeed u hu_mem,
      inv_mul_cancel₀ hL.ne']
  have hw₀_unit : ‖w₀‖ = 1 := hτ_unit m hm_mem
  have hpt : ∀ u ∈ Icc u₁ u₂, L - inner ℝ (g u) w₀ ≤ (L ^ 3 * M ^ 2 / 2) * (u - m) ^ 2 := by
    intro u hu_mem
    have hlip_g := (convex_Icc u₁ u₂).norm_image_sub_le_of_norm_derivWithin_le
      hg_diff hcurv hm_mem hu_mem
    rw [Real.norm_eq_abs] at hlip_g
    have hlip_τ : ‖τ u - w₀‖ ≤ L * M * |u - m| := by
      have hsub : τ u - w₀ = L⁻¹ • (g u - g m) := (smul_sub L⁻¹ (g u) (g m)).symm
      rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hL)]
      calc
        L⁻¹ * ‖g u - g m‖ ≤ L⁻¹ * (L ^ 2 * M * |u - m|) :=
          mul_le_mul_of_nonneg_left hlip_g (inv_nonneg.mpr hL.le)
        _ = L * M * |u - m| := by field_simp [hL.ne']
    have hsq_le : ‖τ u - w₀‖ ^ 2 ≤ (L * M * |u - m|) ^ 2 := by
      have hrhs_nn : 0 ≤ L * M * |u - m| :=
        mul_nonneg (mul_nonneg hL.le hM) (abs_nonneg (u - m))
      exact sq_le_sq' (by linarith [norm_nonneg (τ u - w₀), hrhs_nn]) hlip_τ
    have hnorm_id : ‖τ u - w₀‖ ^ 2 = 2 - 2 * inner ℝ (τ u) w₀ := by
      rw [norm_sub_sq_real, hτ_unit u hu_mem, hw₀_unit]
      ring
    have hinner_τ : inner ℝ (τ u) w₀ = L⁻¹ * inner ℝ (g u) w₀ := by
      simp [τ, inner_smul_left]
    have hident : L - inner ℝ (g u) w₀ = (L / 2) * ‖τ u - w₀‖ ^ 2 := by
      rw [hnorm_id, hinner_τ]
      field_simp [hL.ne']
    calc
      L - inner ℝ (g u) w₀ = (L / 2) * ‖τ u - w₀‖ ^ 2 := hident
      _ ≤ (L / 2) * (L * M * |u - m|) ^ 2 :=
        mul_le_mul_of_nonneg_left hsq_le (by positivity)
      _ = (L ^ 3 * M ^ 2 / 2) * (u - m) ^ 2 := by
        rw [mul_pow, sq_abs]
        ring
  have hint_lhs : IntegrableOn (fun u ↦ L - inner ℝ (g u) w₀) (Icc u₁ u₂) volume :=
    (integrableOn_const isCompact_Icc.measure_ne_top).sub
      (hg_cont.inner continuousOn_const).integrableOn_Icc
  have hint_rhs : IntegrableOn (fun u ↦ (L ^ 3 * M ^ 2 / 2) * (u - m) ^ 2) (Icc u₁ u₂) volume :=
    (((continuous_id.sub continuous_const).pow 2).const_mul _).integrableOn_Icc
  have hint_le := setIntegral_mono_on hint_lhs hint_rhs measurableSet_Icc hpt
  have hftc_γ : ∫ u in Icc u₁ u₂, g u = γ u₂ - γ u₁ := by
    have h1 := intervalIntegral.integral_derivWithin_Icc_of_contDiffOn_Icc
      (hγ.of_le one_le_two) hu.le
    rwa [intervalIntegral.integral_of_le hu.le, restrict_Ioc_eq_restrict_Icc] at h1
  have hlhs_val : ∫ u in Icc u₁ u₂, (L - inner ℝ (g u) w₀) =
      L * (u₂ - u₁) - inner ℝ (γ u₂ - γ u₁) w₀ := by
    rw [integral_sub (integrableOn_const isCompact_Icc.measure_ne_top)
      (hg_cont.inner continuousOn_const).integrableOn_Icc, setIntegral_const, smul_eq_mul,
      Measure.real, Real.volume_Icc, ENNReal.toReal_ofReal (sub_nonneg.mpr hu.le)]
    have hg_int : IntegrableOn g (Icc u₁ u₂) volume := hg_cont.integrableOn_Icc
    have hclm := (innerSL ℝ w₀).integral_comp_comm hg_int
    simp only [innerSL_apply_apply] at hclm
    have hcomm : (∫ u in Icc u₁ u₂, inner ℝ (g u) w₀) = ∫ u in Icc u₁ u₂, inner ℝ w₀ (g u) :=
      setIntegral_congr_fun measurableSet_Icc fun u _ ↦ real_inner_comm w₀ (g u)
    change (u₂ - u₁) * L - ∫ u in Icc u₁ u₂, inner ℝ (g u) w₀ = _
    rw [hcomm, hclm, hftc_γ, real_inner_comm (γ u₂ - γ u₁) w₀]
    ring
  have hcubic : ∫ u in Icc u₁ u₂, (u - m) ^ 2 = (u₂ - u₁) ^ 3 / 12 := by
    let P (u : ℝ) : ℝ := (u - m) ^ 3 / 3
    have hP_c1 : ContDiffOn ℝ 1 P (Icc u₁ u₂) := by
      refine ContDiff.contDiffOn ?_
      dsimp [P]
      fun_prop
    have hP_deriv : ∀ u ∈ Icc u₁ u₂, derivWithin P (Icc u₁ u₂) u = (u - m) ^ 2 := by
      intro u hu_mem
      have hd : HasDerivAt P ((u - m) ^ 2) u := by
        have h1 : HasDerivAt (fun x : ℝ ↦ x - m) 1 u := (hasDerivAt_id u).sub_const m
        have h2 := (h1.pow 3).div_const 3
        convert h2 using 1
        ring
      exact hd.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hu u hu_mem)
    have hftc_P := intervalIntegral.integral_derivWithin_Icc_of_contDiffOn_Icc hP_c1 hu.le
    rw [intervalIntegral.integral_of_le hu.le, restrict_Ioc_eq_restrict_Icc] at hftc_P
    rw [← setIntegral_congr_fun measurableSet_Icc hP_deriv, hftc_P]
    dsimp [P, m]
    ring
  have hrhs_val : ∫ u in Icc u₁ u₂, (L ^ 3 * M ^ 2 / 2) * (u - m) ^ 2 =
      M ^ 2 * (L * (u₂ - u₁)) ^ 3 / 24 := by
    rw [integral_const_mul, hcubic]
    ring
  have hproj_le : inner ℝ (γ u₂ - γ u₁) w₀ ≤ ‖γ u₂ - γ u₁‖ :=
    (le_abs_self _).trans ((abs_real_inner_le_norm _ _).trans (by rw [hw₀_unit, mul_one]))
  linarith [hint_le, hlhs_val, hrhs_val, hproj_le]

/-- Constant-speed circular arc of radius `R` and speed `L` in `ℝ²`, given by
`u ↦ (R cos(L u / R), R sin(L u / R))`. -/
noncomputable def constSpeedCircleArc (R L u : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).symm
    (fun i : Fin 2 ↦ if i = 0 then R * Real.cos (L / R * u) else R * Real.sin (L / R * u))

/-- Definitional unfolding of `constSpeedCircleArc`. -/
theorem constSpeedCircleArc_def (R L u : ℝ) :
    constSpeedCircleArc R L u =
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).symm
        (fun i : Fin 2 ↦ if i = 0 then R * Real.cos (L / R * u) else R * Real.sin (L / R * u)) := by
  rfl

/-- Coordinate evaluation of `constSpeedCircleArc`. -/
@[simp, grind =]
theorem constSpeedCircleArc_apply (R L u : ℝ) (i : Fin 2) :
    constSpeedCircleArc R L u i =
      if i = 0 then R * Real.cos (L / R * u) else R * Real.sin (L / R * u) := by
  rfl

private lemma hasDerivAt_constSpeedCircleArc (R L u : ℝ) :
    HasDerivAt (constSpeedCircleArc R L)
      ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).symm
        (fun i : Fin 2 ↦ if i = 0 then -(R * (L / R) * Real.sin (L / R * u))
          else R * (L / R) * Real.cos (L / R * u))) u := by
  let E := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).symm
  have h1 : HasDerivAt (fun t : ℝ ↦ L / R * t) (L / R) u := by
    simpa using (hasDerivAt_id u).const_mul (L / R)
  have hpi : HasDerivAt (fun t : ℝ ↦ (fun i : Fin 2 ↦
      if i = 0 then R * Real.cos (L / R * t) else R * Real.sin (L / R * t)))
      (fun i : Fin 2 ↦ if i = 0 then -(R * (L / R) * Real.sin (L / R * u))
        else R * (L / R) * Real.cos (L / R * u)) u := by
    rw [hasDerivAt_pi]
    intro i
    fin_cases i
    · change HasDerivAt (fun t : ℝ ↦ R * Real.cos (L / R * t))
        (-(R * (L / R) * Real.sin (L / R * u))) u
      have hd := h1.cos.const_mul R
      have heq : R * (-Real.sin (L / R * u) * (L / R)) =
          -(R * (L / R) * Real.sin (L / R * u)) := by ring
      rwa [heq] at hd
    · change HasDerivAt (fun t : ℝ ↦ R * Real.sin (L / R * t))
        (R * (L / R) * Real.cos (L / R * u)) u
      have hd := h1.sin.const_mul R
      have heq : R * (Real.cos (L / R * u) * (L / R)) =
          R * (L / R) * Real.cos (L / R * u) := by ring
      rwa [heq] at hd
  exact E.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt u hpi

/-- Every constant-speed circular arc `constSpeedCircleArc R L` (`0 < R`, `0 < L`) satisfies all
hypotheses of `arclength_sub_chord_le_of_second_derivWithin_le` on `[u₁, u₂]` (`u₁ < u₂`) with
strictly positive curvature `M = R⁻¹ > 0`, yielding
`L * (u₂ - u₁) - ‖constSpeedCircleArc R L u₂ - constSpeedCircleArc R L u₁‖ ≤
  R⁻¹ ^ 2 * (L * (u₂ - u₁)) ^ 3 / 24`. -/
theorem arclength_sub_chord_constSpeedCircleArc_le {R L u₁ u₂ : ℝ}
    (hR : 0 < R) (hL : 0 < L) (hu : u₁ < u₂) :
    ContDiffOn ℝ 2 (constSpeedCircleArc R L) (Icc u₁ u₂) ∧
      (∀ u ∈ Icc u₁ u₂, ‖derivWithin (constSpeedCircleArc R L) (Icc u₁ u₂) u‖ = L) ∧
      (∀ u ∈ Icc u₁ u₂,
        ‖derivWithin (derivWithin (constSpeedCircleArc R L) (Icc u₁ u₂)) (Icc u₁ u₂) u‖ =
          L ^ 2 * R⁻¹) ∧
      L * (u₂ - u₁) - ‖constSpeedCircleArc R L u₂ - constSpeedCircleArc R L u₁‖ ≤
        R⁻¹ ^ 2 * (L * (u₂ - u₁)) ^ 3 / 24 := by
  let E := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).symm
  have hc2 : ContDiffOn ℝ 2 (constSpeedCircleArc R L) (Icc u₁ u₂) := by
    refine (E.contDiff.comp (contDiff_pi.mpr fun i ↦ ?_)).contDiffOn
    fin_cases i
    · dsimp
      fun_prop
    · change ContDiff ℝ 2 fun u ↦ R * Real.sin (L / R * u)
      fun_prop
  let d1 (u : ℝ) : EuclideanSpace ℝ (Fin 2) :=
    E (fun i : Fin 2 ↦ if i = 0 then -L * Real.sin (L / R * u) else L * Real.cos (L / R * u))
  have hd1_at : ∀ u : ℝ, HasDerivAt (constSpeedCircleArc R L) (d1 u) u := by
    intro u
    have hd := hasDerivAt_constSpeedCircleArc R L u
    have heq : E (fun i : Fin 2 ↦ if i = 0 then -(R * (L / R) * Real.sin (L / R * u))
        else R * (L / R) * Real.cos (L / R * u)) = d1 u := by
      apply congrArg E
      funext i
      fin_cases i
      · change -(R * (L / R) * Real.sin (L / R * u)) = -L * Real.sin (L / R * u)
        field_simp [hR.ne']
      · change R * (L / R) * Real.cos (L / R * u) = L * Real.cos (L / R * u)
        field_simp [hR.ne']
    rwa [heq] at hd
  have hd1_within : ∀ u ∈ Icc u₁ u₂, derivWithin (constSpeedCircleArc R L) (Icc u₁ u₂) u = d1 u :=
    fun u hu_mem ↦ (hd1_at u).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hu u hu_mem)
  have hspeed : ∀ u ∈ Icc u₁ u₂, ‖derivWithin (constSpeedCircleArc R L) (Icc u₁ u₂) u‖ = L := by
    intro u hu_mem
    rw [hd1_within u hu_mem]
    have hsq : ‖d1 u‖ ^ 2 = L ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
      simp only [d1, E, PiLp.coe_symm_continuousLinearEquiv, WithLp.ofLp_toLp,
        ↓reduceIte, Fin.one_eq_zero_iff, Real.norm_eq_abs, sq_abs]
      calc
        (-L * Real.sin (L / R * u)) ^ 2 + (L * Real.cos (L / R * u)) ^ 2
          = L ^ 2 * (Real.sin (L / R * u) ^ 2 + Real.cos (L / R * u) ^ 2) := by ring
        _ = L ^ 2 := by rw [Real.sin_sq_add_cos_sq, mul_one]
    nlinarith [norm_nonneg (d1 u), hL]
  let d2 (u : ℝ) : EuclideanSpace ℝ (Fin 2) :=
    E (fun i : Fin 2 ↦ if i = 0 then -(L ^ 2 * R⁻¹) * Real.cos (L / R * u)
      else -(L ^ 2 * R⁻¹) * Real.sin (L / R * u))
  have hd2_at : ∀ u : ℝ, HasDerivAt d1 (d2 u) u := by
    intro u
    have h1 : HasDerivAt (fun t : ℝ ↦ L / R * t) (L / R) u := by
      simpa using (hasDerivAt_id u).const_mul (L / R)
    have hpi : HasDerivAt (fun t : ℝ ↦ (fun i : Fin 2 ↦
        if i = 0 then -L * Real.sin (L / R * t) else L * Real.cos (L / R * t)))
        (fun i : Fin 2 ↦ if i = 0 then -(L ^ 2 * R⁻¹) * Real.cos (L / R * u)
          else -(L ^ 2 * R⁻¹) * Real.sin (L / R * u)) u := by
      rw [hasDerivAt_pi]
      intro i
      fin_cases i
      · change HasDerivAt (fun t : ℝ ↦ -L * Real.sin (L / R * t))
          (-(L ^ 2 * R⁻¹) * Real.cos (L / R * u)) u
        have hd := h1.sin.const_mul (-L)
        have heq : -L * (Real.cos (L / R * u) * (L / R)) =
            -(L ^ 2 * R⁻¹) * Real.cos (L / R * u) := by
          field_simp [hR.ne']
        rwa [heq] at hd
      · change HasDerivAt (fun t : ℝ ↦ L * Real.cos (L / R * t))
          (-(L ^ 2 * R⁻¹) * Real.sin (L / R * u)) u
        have hd := h1.cos.const_mul L
        have heq : L * (-Real.sin (L / R * u) * (L / R)) =
            -(L ^ 2 * R⁻¹) * Real.sin (L / R * u) := by
          field_simp [hR.ne']
        rwa [heq] at hd
    exact E.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt u hpi
  have hd2_norm : ∀ u ∈ Icc u₁ u₂,
      ‖derivWithin (derivWithin (constSpeedCircleArc R L) (Icc u₁ u₂)) (Icc u₁ u₂) u‖ =
        L ^ 2 * R⁻¹ := by
    intro u hu_mem
    rw [derivWithin_congr hd1_within (hd1_within u hu_mem),
      (hd2_at u).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hu u hu_mem)]
    have hsq : ‖d2 u‖ ^ 2 = (L ^ 2 * R⁻¹) ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
      simp only [d2, E, PiLp.coe_symm_continuousLinearEquiv, WithLp.ofLp_toLp,
        ↓reduceIte, Fin.one_eq_zero_iff, Real.norm_eq_abs, sq_abs]
      calc
        (-(L ^ 2 * R⁻¹) * Real.cos (L / R * u)) ^ 2 +
            (-(L ^ 2 * R⁻¹) * Real.sin (L / R * u)) ^ 2
          = (L ^ 2 * R⁻¹) ^ 2 * (Real.cos (L / R * u) ^ 2 + Real.sin (L / R * u) ^ 2) := by ring
        _ = (L ^ 2 * R⁻¹) ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]
    have hpos : 0 < L ^ 2 * R⁻¹ := by positivity
    nlinarith [norm_nonneg (d2 u), hpos]
  refine ⟨hc2, hspeed, hd2_norm, ?_⟩
  exact arclength_sub_chord_le_of_second_derivWithin_le hu hc2 hL hspeed (inv_nonneg.mpr hR.le)
    fun u hu_mem ↦ (hd2_norm u hu_mem).le

/-- Non-vacuity benchmark on the unit quarter-circle `constSpeedCircleArc 1 1` over `[0, π / 2]`:
the arclength-chord excess `π / 2 - √2` is strictly positive and at most `(π / 2)^3 / 24`. -/
theorem arclength_sub_chord_constSpeedCircleArc_pi_div_two :
    0 < Real.pi / 2 - ‖constSpeedCircleArc 1 1 (Real.pi / 2) - constSpeedCircleArc 1 1 0‖ ∧
      Real.pi / 2 - ‖constSpeedCircleArc 1 1 (Real.pi / 2) - constSpeedCircleArc 1 1 0‖ ≤
        (Real.pi / 2) ^ 3 / 24 := by
  have hmain :=
    (arclength_sub_chord_constSpeedCircleArc_le one_pos one_pos (half_pos Real.pi_pos)).2.2.2
  have hchord : ‖constSpeedCircleArc 1 1 (Real.pi / 2) - constSpeedCircleArc 1 1 0‖ =
      Real.sqrt 2 := by
    have hsq : ‖constSpeedCircleArc 1 1 (Real.pi / 2) - constSpeedCircleArc 1 1 0‖ ^ 2 = 2 := by
      rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
      simp only [WithLp.ofLp_sub, Pi.sub_apply, constSpeedCircleArc_apply, ↓reduceIte,
        Fin.one_eq_zero_iff, div_one, one_mul, mul_zero,
        Real.cos_pi_div_two, Real.cos_zero, Real.sin_pi_div_two, Real.sin_zero]
      norm_num
    rw [← Real.sqrt_sq (norm_nonneg _), hsq]
  refine ⟨?_, by simpa using hmain⟩
  rw [hchord, sub_pos]
  have hsq_lt : (Real.sqrt 2) ^ 2 < (Real.pi / 2) ^ 2 := by
    rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; nlinarith [Real.pi_gt_three]
  nlinarith [Real.sqrt_nonneg 2, Real.pi_pos]

end PaperLib.AlgebraicTopology
