module

public import PaperLib.Geometry.Metric.Alexandrov.LocalCompactness
public import PaperLib.Geometry.Metric.CATKappa.TangentCone

import Mathlib.Analysis.Real.Pi.Bounds

/-!
# $\mathrm{CBB}(0)$ Structure and Hausdorff Dimension of Tangent Cones

This module proves that for any metric space $(X, d)$ satisfying both an upper curvature bound
`Metric.IsCATKappaSpace κ X` ($\kappa \in \mathbb{R}$) and a lower Alexandrov curvature bound
`Metric.IsCBB k X` ($k \in \mathbb{R}$):

1. **Tangent cone $\mathrm{CBB}(0)$ inheritance**: every tangent cone `Metric.TangentCone κ h x`
   inherits `Metric.IsCBB 0` (`Metric.isCBB_zero_tangentCone`) and hence
   `TauCeti.IsCBBZeroSpace` (`Metric.tangentCone_isCBBZeroSpace`), via rescaled geodesic blow-ups
   on `Metric.PreTangentCone` and metric completion.
2. **Hausdorff dimension invariance (Burago–Gromov–Perelman Corollary 7.11)**: when $X$ is
   moreover geodesic (`TauCeti.IsGeodesicSpace X`), every tangent cone has the same Hausdorff
   dimension as $X$: $\dim_{\mathrm{H}}(C_x X) = \dim_{\mathrm{H}}(X)$
   (`Metric.dimH_tangentCone_eq`), and is proper whenever $\dim_{\mathrm{H}}(X) < \infty$
   (`Metric.properSpace_tangentCone_of_dimH_lt_top`).
3. **Unconditional base case and geodesic-sharpness counterexample**:
   $\dim_{\mathrm{H}}(C_0 \mathbb{R}) = 1$ (`Metric.dimH_tangentCone_zero_real`), whereas the
   disconnected complete $\mathrm{CAT}(1)$, $\mathrm{CBB}(0)$ subspace
   $\{0\} \cup [5, 6] \subset \mathbb{R}$ fails `TauCeti.IsGeodesicSpace` and satisfies
   $\dim_{\mathrm{H}}(C_0 S) = 0 \ne 1 = \dim_{\mathrm{H}}(S)$
   (`Metric.not_isGeodesicSpace_zero_union_Icc`).

## Main declarations

- `Metric.isCBB_zero_tangentCone`, `Metric.tangentCone_isCBBZeroSpace`.
- `Metric.dimH_tangentCone_eq`, `Metric.properSpace_tangentCone_of_dimH_lt_top`.
- `Metric.dimH_tangentCone_zero_real`, `Metric.not_isGeodesicSpace_zero_union_Icc`.

## References

- Yu. Burago, M. Gromov, and G. Perelman, *A. D. Alexandrov spaces with curvatures bounded below*,
  Russian Math. Surveys **47** (1992), no. 2, 1–58, Corollary 7.11.
- S. Alexander, V. Kapovitch, and A. Petrunin, *Alexandrov Geometry: Foundations*, Graduate Studies
  in Mathematics, vol. 236, AMS, 2024, Theorem 8.14 and Corollary 15.16.
-/

public section

open Filter Set
open scoped Topology ENNReal NNReal

namespace Metric

/-! ### Part 1: Rescaled Blow-Ups and $\mathrm{CBB}(0)$ Inheritance on Tangent Cones -/

section TangentConeCBB

private noncomputable def blowUpPt {κ : ℝ} {X : Type*} [MetricSpace X] {h : IsCATKappaSpace κ X}
    {p : X} (u : PreTangentCone κ h p) (ε : ℝ) : X :=
  match u with
  | .vertex => p
  | .ray d r _ => d.out (ε * r)

private noncomputable def blowUpLen {κ : ℝ} {X : Type*} [MetricSpace X] {h : IsCATKappaSpace κ X}
    {p : X} : PreTangentCone κ h p → ℝ
  | .vertex => 1
  | .ray d r _ => d.out.len / r

private lemma blowUpLen_pos {κ : ℝ} {X : Type*} [MetricSpace X] {h : IsCATKappaSpace κ X} {p : X}
    (u : PreTangentCone κ h p) : 0 < blowUpLen u := by
  cases u with
  | vertex => exact zero_lt_one
  | ray d r hr => exact div_pos d.out.len_pos hr

private lemma dist_p_blowUpPt {κ : ℝ} {X : Type*} [MetricSpace X] {h : IsCATKappaSpace κ X} {p : X}
    (u : PreTangentCone κ h p) {ε : ℝ} (hε : ε ∈ Ioc 0 (blowUpLen u)) :
    dist p (blowUpPt u ε) = ε * u.rad := by
  cases u with
  | vertex => simp [blowUpPt]
  | ray d r hr =>
    simp only [blowUpPt, blowUpLen] at hε ⊢
    have hmem : ε * r ∈ Icc 0 d.out.len :=
      ⟨mul_nonneg hε.1.le hr.le, (le_div_iff₀ hr).1 hε.2⟩
    simpa [MetricCone.rad_ray] using d.out.dist_zero_apply hmem

private lemma tendsto_nhdsWithin_Ioi_mul {r : ℝ} (hr : 0 < r) :
    Tendsto (fun ε : ℝ ↦ ε * r) (𝓝[>] 0) (𝓝[>] 0) :=
  tendsto_nhdsWithin_iff.2
    ⟨(continuous_id.mul continuous_const).tendsto' 0 0 (zero_mul r) |>.mono_left
        nhdsWithin_le_nhds,
      eventually_mem_nhdsWithin.mono fun _ hε ↦ mul_pos hε hr⟩

private lemma tendsto_div_dist_blowUpPt {κ : ℝ} {X : Type*} [MetricSpace X]
    {h : IsCATKappaSpace κ X} {p : X} (u₁ u₂ : PreTangentCone κ h p) :
    Tendsto (fun ε : ℝ ↦ dist (blowUpPt u₁ ε) (blowUpPt u₂ ε) / ε) (𝓝[>] 0) (𝓝 (dist u₁ u₂)) := by
  cases u₁ with
  | vertex =>
    cases u₂ with
    | vertex => simp [blowUpPt]
    | ray d₂ r₂ h₂ =>
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Ioc_mem_nhdsGT (blowUpLen_pos (.ray d₂ r₂ h₂))] with ε hε
      rw [blowUpPt, dist_p_blowUpPt (.ray d₂ r₂ h₂) hε, MetricCone.rad_ray,
        mul_div_cancel_left₀ _ hε.1.ne', MetricCone.dist_vertex_ray]
  | ray d₁ r₁ h₁ =>
    cases u₂ with
    | vertex =>
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Ioc_mem_nhdsGT (blowUpLen_pos (.ray d₁ r₁ h₁))] with ε hε
      have hv : blowUpPt (.vertex : PreTangentCone κ h p) ε = p := rfl
      rw [hv, dist_comm (blowUpPt (.ray d₁ r₁ h₁) ε) p, dist_p_blowUpPt (.ray d₁ r₁ h₁) hε,
        MetricCone.rad_ray, mul_div_cancel_left₀ _ hε.1.ne', MetricCone.dist_ray_vertex]
    | ray d₂ r₂ h₂ =>
      let γ₁ := d₁.out; let γ₂ := d₂.out
      have hang :=
        (UnitGeodesicGerm.hasAlexandrovAngle_of_isCATKappaSpace h γ₁ γ₂).tendsto_alexandrovAngle
      have hcos_prod : Tendsto (fun q : ℝ × ℝ ↦ comparisonCos p (γ₁ q.1) (γ₂ q.2))
          (𝓝[>] 0 ×ˢ 𝓝[>] 0) (𝓝 (Real.cos (alexandrovAngle γ₁ γ₂))) := by
        have hc := (Real.continuous_cos.tendsto _).comp hang
        exact hc.congr fun q ↦ by rw [Function.comp_apply, γ₁.apply_zero, cos_comparisonAngle]
      have hpair : Tendsto (fun ε : ℝ ↦ (ε * r₁, ε * r₂)) (𝓝[>] 0) (𝓝[>] 0 ×ˢ 𝓝[>] 0) :=
        (tendsto_nhdsWithin_Ioi_mul h₁).prodMk (tendsto_nhdsWithin_Ioi_mul h₂)
      have hcos_ε : Tendsto (fun ε : ℝ ↦ comparisonCos p (γ₁ (ε * r₁)) (γ₂ (ε * r₂)))
          (𝓝[>] 0) (𝓝 (Real.cos (coneAngle d₁ d₂))) := by
        have h1 : CATKappaSpaceOfDirections.mk h γ₁ = d₁ := Quotient.out_eq d₁
        have h2 : CATKappaSpaceOfDirections.mk h γ₂ = d₂ := Quotient.out_eq d₂
        have hd_eq : alexandrovAngle (γ₁ : ℝ → X) γ₂ = coneAngle d₁ d₂ := by
          rw [← h1, ← h2, coneAngle_def, min_eq_left (CATKappaSpaceOfDirections.dist_le_pi _ _),
            CATKappaSpaceOfDirections.dist_mk]
        rw [← hd_eq]; exact hcos_prod.comp hpair
      have hlim : Tendsto (fun ε : ℝ ↦ Real.sqrt (r₁ ^ 2 + r₂ ^ 2 -
            2 * r₁ * r₂ * comparisonCos p (γ₁ (ε * r₁)) (γ₂ (ε * r₂))))
          (𝓝[>] 0) (𝓝 (dist (MetricCone.ray d₁ r₁ h₁) (.ray d₂ r₂ h₂))) := by
        rw [MetricCone.dist_ray_ray]
        exact Real.continuous_sqrt.continuousAt.tendsto.comp
          (tendsto_const_nhds.sub (tendsto_const_nhds.mul hcos_ε))
      refine hlim.congr' ?_
      filter_upwards [Ioc_mem_nhdsGT
          (lt_min (blowUpLen_pos (.ray d₁ r₁ h₁)) (blowUpLen_pos (.ray d₂ r₂ h₂)))] with ε hε
      have hd1 : dist p (γ₁ (ε * r₁)) = ε * r₁ := by
        simpa [blowUpPt, MetricCone.rad_ray] using
          dist_p_blowUpPt (.ray d₁ r₁ h₁) ⟨hε.1, hε.2.trans (min_le_left _ _)⟩
      have hd2 : dist p (γ₂ (ε * r₂)) = ε * r₂ := by
        simpa [blowUpPt, MetricCone.rad_ray] using
          dist_p_blowUpPt (.ray d₂ r₂ h₂) ⟨hε.1, hε.2.trans (min_le_right _ _)⟩
      have hsq : r₁ ^ 2 + r₂ ^ 2 - 2 * r₁ * r₂ * comparisonCos p (γ₁ (ε * r₁)) (γ₂ (ε * r₂)) =
          (dist (γ₁ (ε * r₁)) (γ₂ (ε * r₂)) / ε) ^ 2 := by
        rw [comparisonCos_def, hd1, hd2]; field_simp [hε.1.ne', h₁.ne', h₂.ne']; ring
      rw [hsq, Real.sqrt_sq (div_nonneg dist_nonneg hε.1.le)]; rfl

private lemma tendsto_blowUpPt_dist_zero {κ : ℝ} {X : Type*} [MetricSpace X]
    {h : IsCATKappaSpace κ X} {p : X} (u₁ u₂ : PreTangentCone κ h p) :
    Tendsto (fun ε : ℝ ↦ dist (blowUpPt u₁ ε) (blowUpPt u₂ ε)) (𝓝[>] 0) (𝓝 0) := by
  have hid : Tendsto (fun ε : ℝ ↦ ε) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hmul := (tendsto_div_dist_blowUpPt u₁ u₂).mul hid
  rw [mul_zero] at hmul
  refine hmul.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  exact div_mul_cancel₀ _ hε.ne'

private lemma tendsto_comparisonAngleK_blowUpPt {κ k : ℝ} {X : Type*} [MetricSpace X]
    {h : IsCATKappaSpace κ X} {p : X} {q u v : PreTangentCone κ h p}
    (hu : u ≠ q) (hv : v ≠ q) :
    Tendsto (fun ε : ℝ ↦ comparisonAngleK k (blowUpPt q ε) (blowUpPt u ε) (blowUpPt v ε))
      (𝓝[>] 0) (𝓝 (comparisonAngle q u v)) := by
  have hqu_pos : 0 < dist q u := dist_pos.2 hu.symm
  have hqv_pos : 0 < dist q v := dist_pos.2 hv.symm
  have hqu_lim := tendsto_div_dist_blowUpPt q u
  have hqv_lim := tendsto_div_dist_blowUpPt q v
  have huv_lim := tendsto_div_dist_blowUpPt u v
  have hcos0_lim : Tendsto (fun ε : ℝ ↦ comparisonCos (blowUpPt q ε) (blowUpPt u ε) (blowUpPt v ε))
      (𝓝[>] 0) (𝓝 (comparisonCos q u v)) := by
    have hlim : Tendsto (fun ε : ℝ ↦
        ((dist (blowUpPt q ε) (blowUpPt u ε) / ε) ^ 2 +
          (dist (blowUpPt q ε) (blowUpPt v ε) / ε) ^ 2 -
          (dist (blowUpPt u ε) (blowUpPt v ε) / ε) ^ 2) /
          (2 * (dist (blowUpPt q ε) (blowUpPt u ε) / ε) *
            (dist (blowUpPt q ε) (blowUpPt v ε) / ε)))
        (𝓝[>] 0) (𝓝 ((dist q u ^ 2 + dist q v ^ 2 - dist u v ^ 2) /
          (2 * dist q u * dist q v))) :=
      (((hqu_lim.pow 2).add (hqv_lim.pow 2)).sub (huv_lim.pow 2)).div
        ((tendsto_const_nhds.mul hqu_lim).mul hqv_lim) (by positivity)
    rw [comparisonCos_def] at *
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin,
      hqu_lim.eventually (lt_mem_nhds (half_lt_self hqu_pos)),
      hqv_lim.eventually (lt_mem_nhds (half_lt_self hqv_pos))] with ε (hε : 0 < ε) hqu' hqv'
    have hdu : dist (blowUpPt q ε) (blowUpPt u ε) / ε ≠ 0 :=
      ((half_pos hqu_pos).trans hqu').ne'
    have hdv : dist (blowUpPt q ε) (blowUpPt v ε) / ε ≠ 0 :=
      ((half_pos hqv_pos).trans hqv').ne'
    rw [comparisonCos_def]
    field_simp [hε.ne', hdu, hdv]
  have hdiff_lim : Tendsto (fun ε : ℝ ↦
      comparisonCosK k (blowUpPt q ε) (blowUpPt u ε) (blowUpPt v ε) -
      comparisonCos (blowUpPt q ε) (blowUpPt u ε) (blowUpPt v ε)) (𝓝[>] 0) (𝓝 0) := by
    let C := (4 + Real.cosh 1 ^ 2 + 4 * Real.cosh 1) * Real.sqrt |k|
    have hbd_lim : Tendsto (fun ε : ℝ ↦
        C * max (dist (blowUpPt q ε) (blowUpPt u ε)) (dist (blowUpPt q ε) (blowUpPt v ε)))
        (𝓝[>] 0) (𝓝 0) := by
      simpa [mul_zero, max_self] using tendsto_const_nhds.mul
        ((tendsto_blowUpPt_dist_zero q u).max (tendsto_blowUpPt_dist_zero q v))
    refine squeeze_zero_norm' ?_ hbd_lim
    have h0_lt : Real.sqrt |k| * 0 < 1 / 2 := by simp
    have hqu_small : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
        Real.sqrt |k| * dist (blowUpPt q ε) (blowUpPt u ε) ≤ 1 / 2 :=
      ((tendsto_const_nhds.mul (tendsto_blowUpPt_dist_zero q u)).eventually
        (gt_mem_nhds h0_lt)).mono fun _ h ↦ h.le
    have hqv_small : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
        Real.sqrt |k| * dist (blowUpPt q ε) (blowUpPt v ε) ≤ 1 / 2 :=
      ((tendsto_const_nhds.mul (tendsto_blowUpPt_dist_zero q v)).eventually
        (gt_mem_nhds h0_lt)).mono fun _ h ↦ h.le
    filter_upwards [self_mem_nhdsWithin,
      hqu_lim.eventually (lt_mem_nhds (half_lt_self hqu_pos)),
      hqv_lim.eventually (lt_mem_nhds (half_lt_self hqv_pos)),
      hqu_small, hqv_small] with ε (hε : 0 < ε) hqu' hqv' hsu hsv
    have hpos1 : 0 < dist (blowUpPt q ε) (blowUpPt u ε) :=
      (div_pos_iff_of_pos_right hε).1 ((half_pos hqu_pos).trans hqu')
    have hpos2 : 0 < dist (blowUpPt q ε) (blowUpPt v ε) :=
      (div_pos_iff_of_pos_right hε).1 ((half_pos hqv_pos).trans hqv')
    rw [Real.norm_eq_abs, abs_sub_comm]
    exact comparisonCos_sub_comparisonCosK_bound k hpos1 hpos2 hsu hsv
  have hcosK_lim : Tendsto (fun ε : ℝ ↦
      comparisonCosK k (blowUpPt q ε) (blowUpPt u ε) (blowUpPt v ε))
      (𝓝[>] 0) (𝓝 (comparisonCos q u v)) := by
    have hadd := hdiff_lim.add hcos0_lim
    rw [zero_add] at hadd
    exact hadd.congr fun ε ↦ sub_add_cancel _ _
  have harc := (Real.continuous_arccos.tendsto (comparisonCos q u v)).comp hcosK_lim
  rw [← comparisonAngle_def] at harc
  exact harc.congr fun ε ↦ by rw [Function.comp_apply, comparisonAngleK_def]

private lemma isCBB_zero_preTangentCone {κ k : ℝ} {X : Type*} [MetricSpace X]
    (h : IsCATKappaSpace κ X) (hcbb : IsCBB k X) (p : X) :
    IsCBB 0 (PreTangentCone κ h p) := by
  have hcbb' := isCBB_iff.1 hcbb
  rw [isCBB_zero_iff]
  intro m a b c ha hb hc
  have _ : Filter.NeBot (𝓝[>] (0 : ℝ)) := nhdsWithin_Ioi_neBot le_rfl
  have hlim : Tendsto (fun ε : ℝ ↦
      comparisonAngleK k (blowUpPt m ε) (blowUpPt a ε) (blowUpPt b ε) +
      comparisonAngleK k (blowUpPt m ε) (blowUpPt b ε) (blowUpPt c ε) +
      comparisonAngleK k (blowUpPt m ε) (blowUpPt c ε) (blowUpPt a ε))
      (𝓝[>] 0)
      (𝓝 (comparisonAngle m a b + comparisonAngle m b c + comparisonAngle m c a)) :=
    ((tendsto_comparisonAngleK_blowUpPt ha hb).add (tendsto_comparisonAngleK_blowUpPt hb hc)).add
      (tendsto_comparisonAngleK_blowUpPt hc ha)
  refine le_of_tendsto hlim ?_
  have hne {u : PreTangentCone κ h p} (hu : u ≠ m) :
      ∀ᶠ ε in 𝓝[>] (0 : ℝ), blowUpPt u ε ≠ blowUpPt m ε := by
    have hpos : 0 < dist m u := dist_pos.2 hu.symm
    filter_upwards [self_mem_nhdsWithin,
      (tendsto_div_dist_blowUpPt m u).eventually (lt_mem_nhds (half_lt_self hpos))] with
      ε (hε : 0 < ε) hlt e
    rw [e, dist_self, zero_div] at hlt; linarith
  have hdom {u : PreTangentCone κ h p} :
      ∀ᶠ ε in 𝓝[>] (0 : ℝ),
        0 < k → dist (blowUpPt m ε) (blowUpPt u ε) < Real.pi / Real.sqrt k := by
    rcases le_or_gt k 0 with hk | hk
    · exact Eventually.of_forall fun _ hpos ↦ absurd hpos (not_lt.2 hk)
    · filter_upwards [(tendsto_blowUpPt_dist_zero m u).eventually
        (gt_mem_nhds (div_pos Real.pi_pos (Real.sqrt_pos.2 hk)))] with ε h _
      exact h
  filter_upwards [hne ha, hne hb, hne hc, hdom (u := a), hdom (u := b), hdom (u := c)] with
    ε haε hbε hcε hda hdb hdc
  exact hcbb'.2 (blowUpPt m ε) (blowUpPt a ε) (blowUpPt b ε) (blowUpPt c ε) haε hbε hcε
    fun hk ↦ ⟨hda hk, hdb hk, hdc hk⟩

/-- **Inheritance of $\mathrm{CBB}(0)$ by tangent cones**: if $(X, d)$ is both
$\mathrm{CAT}(\kappa)$ and $\mathrm{CBB}(k)$ ($\kappa, k \in \mathbb{R}$), then for every $x \in X$
the tangent cone `Metric.TangentCone κ h x` satisfies `Metric.IsCBB 0`. -/
theorem isCBB_zero_tangentCone {X : Type*} [MetricSpace X] {κ k : ℝ}
    (h : IsCATKappaSpace κ X) (hcbb : IsCBB k X) (p : X) :
    IsCBB 0 (TangentCone κ h p) := by
  have hcbb_pre := (isCBB_zero_iff).1 (isCBB_zero_preTangentCone h hcbb p)
  rw [isCBB_zero_iff]
  intro m a b c ha hb hc
  choose mₙ hmₙ using fun n : ℕ ↦
    TangentCone.denseRange_ofPre.exists_dist_lt m (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1))
  choose aₙ haₙ using fun n : ℕ ↦
    TangentCone.denseRange_ofPre.exists_dist_lt a (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1))
  choose bₙ hbₙ using fun n : ℕ ↦
    TangentCone.denseRange_ofPre.exists_dist_lt b (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1))
  choose cₙ hcₙ using fun n : ℕ ↦
    TangentCone.denseRange_ofPre.exists_dist_lt c (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1))
  have htend {u : TangentCone κ h p} {uₙ : ℕ → PreTangentCone κ h p}
      (hu : ∀ n, dist u (TangentCone.ofPre (uₙ n)) < 1 / ((n : ℝ) + 1)) :
      Tendsto (fun n ↦ TangentCone.ofPre (uₙ n)) atTop (𝓝 u) :=
    tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ ↦ dist_nonneg)
      (fun n ↦ by rw [dist_comm]; exact (hu n).le) tendsto_one_div_add_atTop_nhds_zero_nat)
  have hm_lim := htend hmₙ
  have ha_lim := htend haₙ
  have hb_lim := htend hbₙ
  have hc_lim := htend hcₙ
  have hang {u v : TangentCone κ h p} {uₙ vₙ : ℕ → PreTangentCone κ h p}
      (hu : u ≠ m) (hv : v ≠ m)
      (hu_lim : Tendsto (fun n ↦ TangentCone.ofPre (uₙ n)) atTop (𝓝 u))
      (hv_lim : Tendsto (fun n ↦ TangentCone.ofPre (vₙ n)) atTop (𝓝 v)) :
      Tendsto (fun n ↦ comparisonAngle (mₙ n) (uₙ n) (vₙ n))
        atTop (𝓝 (comparisonAngle m u v)) := by
    have hcont : ContinuousAt
        (fun q : TangentCone κ h p × TangentCone κ h p × TangentCone κ h p ↦
          comparisonAngle q.1 q.2.1 q.2.2) (m, u, v) :=
      continuousAt_comparisonAngle hu hv
    have hpair : Tendsto (fun n ↦ (TangentCone.ofPre (mₙ n),
        TangentCone.ofPre (uₙ n), TangentCone.ofPre (vₙ n))) atTop (𝓝 (m, u, v)) :=
      hm_lim.prodMk_nhds (hu_lim.prodMk_nhds hv_lim)
    refine (hcont.tendsto.comp hpair).congr fun n ↦ ?_
    simp only [Function.comp_def, comparisonAngle_def, comparisonCos_def, TangentCone.dist_ofPre]
  have hsum_lim : Tendsto (fun n ↦
      comparisonAngle (mₙ n) (aₙ n) (bₙ n) +
      comparisonAngle (mₙ n) (bₙ n) (cₙ n) +
      comparisonAngle (mₙ n) (cₙ n) (aₙ n))
      atTop (𝓝 (comparisonAngle m a b + comparisonAngle m b c + comparisonAngle m c a)) :=
    ((hang ha hb ha_lim hb_lim).add (hang hb hc hb_lim hc_lim)).add (hang hc ha hc_lim ha_lim)
  have hne_lim {u : TangentCone κ h p} {uₙ : ℕ → PreTangentCone κ h p} (hu : u ≠ m)
      (hu_lim : Tendsto (fun n ↦ TangentCone.ofPre (uₙ n)) atTop (𝓝 u)) :
      ∀ᶠ n in atTop, uₙ n ≠ mₙ n := by
    have hpos : 0 < dist m u := dist_pos.2 hu.symm
    filter_upwards [(hm_lim.dist hu_lim).eventually (lt_mem_nhds (half_lt_self hpos))] with n hn e
    rw [e, dist_self] at hn; linarith
  refine le_of_tendsto hsum_lim ?_
  filter_upwards [hne_lim ha ha_lim, hne_lim hb hb_lim, hne_lim hc hc_lim] with n ha' hb' hc'
  exact hcbb_pre (mₙ n) (aₙ n) (bₙ n) (cₙ n) ha' hb' hc'

/-- **$\mathrm{CBB}(0)$ space structure on tangent cones**: if $(X, d)$ is $\mathrm{CAT}(\kappa)$
and $\mathrm{CBB}(k)$, then `Metric.TangentCone κ h x` is a `TauCeti.IsCBBZeroSpace`. -/
theorem tangentCone_isCBBZeroSpace {X : Type*} [MetricSpace X] {κ k : ℝ}
    (h : IsCATKappaSpace κ X) (hcbb : IsCBB k X) (p : X) :
    TauCeti.IsCBBZeroSpace (TangentCone κ h p) :=
  (isCBB_zero_iff_isCBBZeroSpace).1 (isCBB_zero_tangentCone h hcbb p)

end TangentConeCBB

/-! ### Part 2: Hausdorff Dimension Invariance of Tangent Cones -/

section TangentConeDimension

private lemma mono_Icc_td {f f' : ℝ → ℝ} (a b : ℝ) (hd : ∀ t, HasDerivAt f (f' t) t)
    (hp : ∀ t ∈ Ioo a b, 0 ≤ f' t) : MonotoneOn f (Icc a b) :=
  monotoneOn_of_deriv_nonneg (convex_Icc a b) (fun t _ ↦ (hd t).continuousAt.continuousWithinAt)
    (fun t _ ↦ (hd t).differentiableAt.differentiableWithinAt)
    fun t ht ↦ (hd t).deriv.symm ▸ hp t (by rwa [interior_Icc] at ht)

private lemma sinh_div_self_mono {u v : ℝ} (hu : 0 < u) (huv : u ≤ v) :
    Real.sinh u / u ≤ Real.sinh v / v := by
  let g : ℝ → ℝ := fun t ↦ Real.cosh t * t - Real.sinh t
  have hgd t : HasDerivAt g (t * Real.sinh t) t := by
    convert ((Real.hasDerivAt_cosh t).fun_mul (hasDerivAt_id' t)).fun_sub
      (Real.hasDerivAt_sinh t) using 1
    ring
  let q : ℝ → ℝ := fun t ↦ Real.sinh t / t
  have hqd {t : ℝ} (ht : 0 < t) : HasDerivAt q (g t / t ^ 2) t := by
    simpa [q, g] using (Real.hasDerivAt_sinh t).fun_div (hasDerivAt_id' t) ht.ne'
  have h_mono : MonotoneOn q (Icc u v) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc u v)
      (fun t ht ↦ (hqd (hu.trans_le ht.1)).continuousAt.continuousWithinAt)
      (fun t ht ↦
        (hqd (hu.trans_le (interior_subset ht).1)).differentiableAt.differentiableWithinAt)
      fun t ht ↦ ?_
    have ht0 : 0 < t := hu.trans_le (interior_subset ht).1
    rw [(hqd ht0).deriv]
    refine div_nonneg ?_ (sq_nonneg t)
    have h0 : g 0 = 0 := by simp [g]
    have hg_mono := mono_Icc_td 0 t hgd fun s hs ↦
      mul_nonneg hs.1.le (Real.sinh_nonneg_iff.2 hs.1.le)
    linarith [hg_mono (left_mem_Icc.2 ht0.le) (right_mem_Icc.2 ht0.le) ht0.le]
  exact h_mono (left_mem_Icc.2 huv) (right_mem_Icc.2 huv) huv

private lemma tangentLog_antilipschitz_ball {X : Type*} [MetricSpace X] [TauCeti.IsGeodesicSpace X]
    {κ k : ℝ} (h : IsCATKappaSpace κ X) (hcbb : IsCBB k X) (p : X) :
    ∃ r > 0, (0 < κ → r < Real.pi / (2 * Real.sqrt κ)) ∧
      ∃ c : ℝ≥0, 0 < c ∧ ∀ y ∈ ball p r, ∀ z ∈ ball p r,
        (c : ℝ≥0∞) * edist y z ≤ edist (tangentLog κ h p y) (tangentLog κ h p z) := by
  set k' := min k 0
  have hk' : k' ≤ 0 := min_le_right k 0
  have hcbb' : IsCBB k' X := hcbb.mono (min_le_left k 0)
  set r : ℝ := if hk : 0 < κ then min 1 (Real.pi / (4 * Real.sqrt κ)) else 1
  have hr : 0 < r := by
    dsimp only [r]; split_ifs with hκ
    · exact lt_min one_pos (div_pos Real.pi_pos (mul_pos (by norm_num) (Real.sqrt_pos.2 hκ)))
    · exact one_pos
  have hr_dom : 0 < κ → r < Real.pi / (2 * Real.sqrt κ) := fun hκ ↦ by
    have hle : r ≤ Real.pi / (4 * Real.sqrt κ) := by simp [r, hκ]
    have hsr : 0 < Real.sqrt κ := Real.sqrt_pos.2 hκ
    refine hle.trans_lt ?_
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith [Real.pi_pos, hsr]
  have h_ed {w : X} (hw : w ∈ ball p r) : edist p w < catKappaDiameter κ := by
    rcases le_or_gt κ 0 with hκ | hκ
    · rw [catKappaDiameter_of_nonpos hκ]; exact edist_lt_top _ _
    · rw [catKappaDiameter_of_pos hκ, edist_dist]
      refine (ENNReal.ofReal_lt_ofReal_iff (div_pos Real.pi_pos (Real.sqrt_pos.2 hκ))).2 ?_
      have hsr := Real.sqrt_pos.2 hκ
      have hpi : Real.pi / (2 * Real.sqrt κ) < Real.pi / Real.sqrt κ := by
        rw [div_lt_div_iff₀ (by positivity) hsr]; nlinarith [Real.pi_pos, hsr]
      rw [mem_ball, dist_comm] at hw
      exact hw.trans ((hr_dom hκ).trans hpi)
  let K : ℝ :=
    if hneg : k' < 0 then Real.sinh (Real.sqrt (-k') * r) / (Real.sqrt (-k') * r) else 1
  have hK1 : 1 ≤ K := by
    dsimp only [K]; split_ifs with hneg
    · have hsr := Real.sqrt_pos.2 (neg_pos.2 hneg)
      rw [one_le_div (mul_pos hsr hr)]
      simpa [Real.sinh_zero] using Real.sinh_sub_id_strictMono.monotone (mul_pos hsr hr).le
    · exact le_rfl
  have hK0 : 0 < K := zero_lt_one.trans_le hK1
  let c₀ : ℝ≥0 := ⟨K⁻¹, inv_nonneg.2 hK0.le⟩
  refine ⟨r, hr, hr_dom, c₀, inv_pos.2 hK0, fun y hy z hz ↦ ?_⟩
  suffices hreal : dist y z ≤ K * dist (tangentLog κ h p y) (tangentLog κ h p z) by
    have hc_eq : (c₀ : ℝ≥0∞) = ENNReal.ofReal K⁻¹ :=
      (ENNReal.ofReal_eq_coe_nnreal (inv_nonneg.2 hK0.le)).symm
    rw [edist_dist, edist_dist, hc_eq, ← ENNReal.ofReal_mul (inv_nonneg.2 hK0.le)]
    refine ENNReal.ofReal_le_ofReal ?_
    exact (mul_le_mul_of_nonneg_left hreal (inv_nonneg.2 hK0.le)).trans_eq
      (by rw [← mul_assoc, inv_mul_cancel₀ hK0.ne', one_mul])
  have hsq_le : dist y z ^ 2 ≤ K ^ 2 * dist (tangentLog κ h p y) (tangentLog κ h p z) ^ 2 →
      dist y z ≤ K * dist (tangentLog κ h p y) (tangentLog κ h p z) := fun hsq ↦
    (sq_le_sq₀ dist_nonneg (mul_nonneg hK0.le dist_nonneg)).1 (by rwa [mul_pow])
  by_cases hyp : y = p
  · subst hyp
    rw [tangentLog_self, dist_comm 0, ← TangentCone.norm_def, norm_tangentLog h (h_ed hz)]
    exact le_mul_of_one_le_left dist_nonneg hK1
  by_cases hzp : z = p
  · subst hzp
    rw [tangentLog_self, ← TangentCone.norm_def, norm_tangentLog h (h_ed hy), dist_comm y z]
    exact le_mul_of_one_le_left dist_nonneg hK1
  obtain ⟨γ, hγ⟩ := h.2.1 p y (h_ed hy)
  obtain ⟨σ, hσ⟩ := h.2.1 p z (h_ed hz)
  set γu := UnitGeodesicGerm.ofIsGeodesicSegment hyp hγ
  set σu := UnitGeodesicGerm.ofIsGeodesicSegment hzp hσ
  set θ := alexandrovAngle γu σu
  have hdist_log : dist (tangentLog κ h p y) (tangentLog κ h p z) ^ 2 =
      dist p y ^ 2 + dist p z ^ 2 - 2 * dist p y * dist p z * Real.cos θ := by
    rw [tangentLog_eq_mk h hyp (h_ed hy) hγ, tangentLog_eq_mk h hzp (h_ed hz) hσ,
      TangentCone.dist_mk_sq h _ _ dist_nonneg dist_nonneg]
  have hcos_le : Real.cos θ ≤ comparisonCosK k' p y z := by
    have hang :=
      (UnitGeodesicGerm.hasAlexandrovAngle_of_isCATKappaSpace h γu σu).tendsto_alexandrovAngle
    have hcos_prod : Tendsto (fun q : ℝ × ℝ ↦ comparisonCos p (γu q.1) (σu q.2))
        (𝓝[>] 0 ×ˢ 𝓝[>] 0) (𝓝 (Real.cos θ)) := by
      have hc := (Real.continuous_cos.tendsto θ).comp hang
      exact hc.congr fun q ↦ by rw [Function.comp_apply, γu.apply_zero, cos_comparisonAngle]
    have hdiff_lim : Tendsto (fun q : ℝ × ℝ ↦
        comparisonCosK k' p (γu q.1) (σu q.2) - comparisonCos p (γu q.1) (σu q.2))
        (𝓝[>] 0 ×ˢ 𝓝[>] 0) (𝓝 0) := by
      let C := (4 + Real.cosh 1 ^ 2 + 4 * Real.cosh 1) * Real.sqrt |k'|
      have h_id1 : Tendsto (fun q : ℝ × ℝ ↦ q.1) (𝓝[>] 0 ×ˢ 𝓝[>] 0) (𝓝 0) :=
        tendsto_fst.mono_left (Filter.prod_mono nhdsWithin_le_nhds nhdsWithin_le_nhds)
      have h_id2 : Tendsto (fun q : ℝ × ℝ ↦ q.2) (𝓝[>] 0 ×ˢ 𝓝[>] 0) (𝓝 0) :=
        tendsto_snd.mono_left (Filter.prod_mono nhdsWithin_le_nhds nhdsWithin_le_nhds)
      have hbd_lim : Tendsto (fun q : ℝ × ℝ ↦ C * max q.1 q.2) (𝓝[>] 0 ×ˢ 𝓝[>] 0) (𝓝 0) := by
        simpa [mul_zero, max_self] using tendsto_const_nhds.mul (h_id1.max h_id2)
      refine squeeze_zero_norm' ?_ hbd_lim
      have hk_rad : 0 < if hk'' : k' = 0 then (1 : ℝ) else 1 / (2 * Real.sqrt |k'|) := by
        split_ifs with hk''
        · exact one_pos
        · exact div_pos one_pos (mul_pos two_pos (Real.sqrt_pos.2 (abs_pos.2 hk'')))
      have ha_small := Ioc_mem_nhdsGT (lt_min γu.len_pos hk_rad)
      have hb_small := Ioc_mem_nhdsGT (lt_min σu.len_pos hk_rad)
      filter_upwards [Filter.prod_mem_prod ha_small hb_small] with ⟨s, t⟩ ⟨hs, ht⟩
      have hs_len : s ∈ Icc 0 γu.len := ⟨hs.1.le, hs.2.trans (min_le_left _ _)⟩
      have ht_len : t ∈ Icc 0 σu.len := ⟨ht.1.le, ht.2.trans (min_le_left _ _)⟩
      have hds : dist p (γu s) = s := γu.dist_zero_apply hs_len
      have hdt : dist p (σu t) = t := σu.dist_zero_apply ht_len
      have hsk : Real.sqrt |k'| * dist p (γu s) ≤ 1 / 2 := by
        rw [hds]; by_cases hk'' : k' = 0
        · simp [hk'']
        · have hsr : 0 < Real.sqrt |k'| := Real.sqrt_pos.2 (abs_pos.2 hk'')
          have hs' : s ≤ 1 / (2 * Real.sqrt |k'|) := by
            have := hs.2.trans (min_le_right _ _); simpa [hk''] using this
          calc Real.sqrt |k'| * s ≤ Real.sqrt |k'| * (1 / (2 * Real.sqrt |k'|)) :=
                mul_le_mul_of_nonneg_left hs' hsr.le
            _ = 1 / 2 := by field_simp [hsr.ne']
      have htk : Real.sqrt |k'| * dist p (σu t) ≤ 1 / 2 := by
        rw [hdt]; by_cases hk'' : k' = 0
        · simp [hk'']
        · have hsr : 0 < Real.sqrt |k'| := Real.sqrt_pos.2 (abs_pos.2 hk'')
          have ht' : t ≤ 1 / (2 * Real.sqrt |k'|) := by
            have := ht.2.trans (min_le_right _ _); simpa [hk''] using this
          calc Real.sqrt |k'| * t ≤ Real.sqrt |k'| * (1 / (2 * Real.sqrt |k'|)) :=
                mul_le_mul_of_nonneg_left ht' hsr.le
            _ = 1 / 2 := by field_simp [hsr.ne']
      dsimp only
      rw [Real.norm_eq_abs, abs_sub_comm]
      exact (comparisonCos_sub_comparisonCosK_bound k' (by rw [hds]; exact hs.1)
        (by rw [hdt]; exact ht.1) hsk htk).trans_eq (by rw [hds, hdt])
    have hcosK_lim : Tendsto (fun q : ℝ × ℝ ↦ comparisonCosK k' p (γu q.1) (σu q.2))
        (𝓝[>] 0 ×ˢ 𝓝[>] 0) (𝓝 (Real.cos θ)) := by
      have hadd := hdiff_lim.add hcos_prod
      rw [zero_add] at hadd
      exact hadd.congr fun q ↦ sub_add_cancel _ _
    have h_nebot : Filter.NeBot (𝓝[>] (0 : ℝ) ×ˢ 𝓝[>] (0 : ℝ)) :=
      Filter.prod_neBot.2 ⟨nhdsWithin_Ioi_neBot le_rfl, nhdsWithin_Ioi_neBot le_rfl⟩
    refine le_of_tendsto hcosK_lim ?_
    filter_upwards [Filter.prod_mem_prod (Ioc_mem_nhdsGT γu.len_pos) (Ioc_mem_nhdsGT σu.len_pos)]
      with ⟨s, t⟩ ⟨hs, ht⟩
    have ha_pos : 0 < dist p y := dist_pos.2 (Ne.symm hyp)
    have hb_pos : 0 < dist p z := dist_pos.2 (Ne.symm hzp)
    have hs1 : s / dist p y ∈ Ioc (0 : ℝ) 1 := ⟨div_pos hs.1 ha_pos, (div_le_one ha_pos).2 hs.2⟩
    have ht1 : t / dist p z ∈ Ioc (0 : ℝ) 1 := ⟨div_pos ht.1 hb_pos, (div_le_one hb_pos).2 ht.2⟩
    have h_mono := hcbb'.comparisonCosK_mono hk' hyp hzp hγ hσ hs1 ⟨zero_lt_one, le_rfl⟩
      ht1 ⟨zero_lt_one, le_rfl⟩ hs1.2 ht1.2
    simpa only [γu, σu, UnitGeodesicGerm.ofIsGeodesicSegment_apply, hγ.target, hσ.target] using
      h_mono
  refine hsq_le ?_
  rcases eq_or_lt_of_le hk' with hk0 | hneg
  · have hK_one : K = 1 := by simp [K, hk0]
    rw [hk0, comparisonCosK_zero, comparisonCos_def] at hcos_le
    rw [hK_one, one_pow, one_mul, hdist_log]
    have hden : 0 < 2 * dist p y * dist p z :=
      mul_pos (mul_pos two_pos (dist_pos.2 (Ne.symm hyp))) (dist_pos.2 (Ne.symm hzp))
    have hnum := (le_div_iff₀ hden).1 hcos_le
    linarith
  · have hK_eq : K = Real.sinh (Real.sqrt (-k') * r) / (Real.sqrt (-k') * r) := by
      simp [K, hneg]
    set ρ := Real.sqrt (-k'); have hρ : 0 < ρ := Real.sqrt_pos.2 (neg_pos.2 hneg)
    set a := dist p y; set b := dist p z; set d := dist y z
    have ha0 : 0 < a := dist_pos.2 (Ne.symm hyp)
    have hb0 : 0 < b := dist_pos.2 (Ne.symm hzp)
    have ha_r : a < r := by simpa [a, mem_ball, dist_comm] using hy
    have hb_r : b < r := by simpa [b, mem_ball, dist_comm] using hz
    have hsh_den : 0 < Real.sinh (ρ * a) * Real.sinh (ρ * b) :=
      mul_pos (Real.sinh_pos_iff.2 (mul_pos hρ ha0)) (Real.sinh_pos_iff.2 (mul_pos hρ hb0))
    rw [comparisonCosK_of_neg hneg] at hcos_le
    have h_ch := (le_div_iff₀ hsh_den).1 hcos_le
    have h_cos_sin : 1 - Real.cos θ = 2 * Real.sin (θ / 2) ^ 2 := by
      have := Real.cos_two_mul' (θ / 2); rw [mul_div_cancel₀ _ two_ne_zero] at this
      linarith [Real.sin_sq_add_cos_sq (θ / 2)]
    have h_ch_mul : Real.cosh (ρ * a) * Real.cosh (ρ * b) -
        Real.sinh (ρ * a) * Real.sinh (ρ * b) * Real.cos θ =
        Real.cosh (ρ * (a - b)) +
          2 * Real.sinh (ρ * a) * Real.sinh (ρ * b) * Real.sin (θ / 2) ^ 2 := by
      calc Real.cosh (ρ * a) * Real.cosh (ρ * b) -
            Real.sinh (ρ * a) * Real.sinh (ρ * b) * Real.cos θ
          = (Real.cosh (ρ * a) * Real.cosh (ρ * b) - Real.sinh (ρ * a) * Real.sinh (ρ * b)) +
              Real.sinh (ρ * a) * Real.sinh (ρ * b) * (1 - Real.cos θ) := by ring
        _ = Real.cosh (ρ * a - ρ * b) +
              2 * Real.sinh (ρ * a) * Real.sinh (ρ * b) * Real.sin (θ / 2) ^ 2 := by
            rw [← Real.cosh_sub, h_cos_sin]; ring
        _ = Real.cosh (ρ * (a - b)) +
              2 * Real.sinh (ρ * a) * Real.sinh (ρ * b) * Real.sin (θ / 2) ^ 2 := by
            rw [mul_sub]
    have h_half_sq (t : ℝ) : Real.cosh t = 1 + 2 * Real.sinh (t / 2) ^ 2 := by
      have := Real.cosh_two_mul (t / 2); rw [mul_div_cancel₀ _ two_ne_zero] at this
      linarith [Real.cosh_sq_sub_sinh_sq (t / 2)]
    have h_sinh_ineq : Real.sinh (ρ * d / 2) ^ 2 ≤
        Real.sinh (ρ * (a - b) / 2) ^ 2 +
          Real.sinh (ρ * a) * Real.sinh (ρ * b) * Real.sin (θ / 2) ^ 2 := by
      have h1 : Real.cosh (ρ * d) ≤ Real.cosh (ρ * (a - b)) +
          2 * Real.sinh (ρ * a) * Real.sinh (ρ * b) * Real.sin (θ / 2) ^ 2 := by linarith
      rw [h_half_sq (ρ * d), h_half_sq (ρ * (a - b))] at h1
      linarith
    have h_abs_sinh_ab : |Real.sinh (ρ * (a - b) / 2)| ≤ K * (ρ * |a - b| / 2) := by
      have h_ab_lt : |a - b| < r := abs_sub_lt_iff.2 ⟨by linarith, by linarith⟩
      rcases eq_or_lt_of_le (abs_nonneg (a - b)) with h0 | hpos
      · have he : a - b = 0 := abs_eq_zero.1 h0.symm
        simp [he]
      · have h_abs_eq : |Real.sinh (ρ * (a - b) / 2)| = Real.sinh (ρ * |a - b| / 2) := by
          rcases le_total (a - b) 0 with hle | hle
          · rw [abs_of_nonpos hle, show ρ * (-(a - b)) / 2 = -(ρ * (a - b) / 2) by ring,
              Real.sinh_neg, abs_of_nonpos (Real.sinh_nonpos_iff.2 (by nlinarith))]
          · rw [abs_of_nonneg hle, abs_of_nonneg (Real.sinh_nonneg_iff.2 (by nlinarith))]
        rw [h_abs_eq]
        have hu : 0 < ρ * |a - b| / 2 := by positivity
        have huv : ρ * |a - b| / 2 ≤ ρ * r := by nlinarith
        have hm := sinh_div_self_mono hu huv
        rw [← hK_eq] at hm
        exact (div_le_iff₀ hu).1 hm
    have h_sinh_ab_sq : Real.sinh (ρ * (a - b) / 2) ^ 2 ≤ K ^ 2 * (ρ ^ 2 * (a - b) ^ 2 / 4) := by
      have hsq := pow_le_pow_left₀ (abs_nonneg _) h_abs_sinh_ab 2
      rw [sq_abs, mul_pow, div_pow, mul_pow, sq_abs] at hsq
      linarith
    have h_sinh_a : Real.sinh (ρ * a) ≤ K * (ρ * a) := by
      have hu : 0 < ρ * a := mul_pos hρ ha0
      have hm := sinh_div_self_mono hu (mul_le_mul_of_nonneg_left ha_r.le hρ.le)
      rw [← hK_eq] at hm; exact (div_le_iff₀ hu).1 hm
    have h_sinh_b : Real.sinh (ρ * b) ≤ K * (ρ * b) := by
      have hu : 0 < ρ * b := mul_pos hρ hb0
      have hm := sinh_div_self_mono hu (mul_le_mul_of_nonneg_left hb_r.le hρ.le)
      rw [← hK_eq] at hm; exact (div_le_iff₀ hu).1 hm
    have h_sin_prod : Real.sinh (ρ * a) * Real.sinh (ρ * b) * Real.sin (θ / 2) ^ 2 ≤
        K ^ 2 * (ρ ^ 2 * a * b * Real.sin (θ / 2) ^ 2) := by
      have h1 := mul_le_mul h_sinh_a h_sinh_b (Real.sinh_pos_iff.2 (mul_pos hρ hb0)).le
        (mul_nonneg hK0.le (by positivity))
      have h2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg (Real.sin (θ / 2)))
      nlinarith
    have h_lhs : (ρ * d / 2) ^ 2 ≤ Real.sinh (ρ * d / 2) ^ 2 := by
      have h_id : ρ * d / 2 ≤ Real.sinh (ρ * d / 2) := by
        simpa [Real.sinh_zero] using Real.sinh_sub_id_strictMono.monotone (by positivity :
          0 ≤ ρ * d / 2)
      exact pow_le_pow_left₀ (by positivity) h_id 2
    have h_alg : ρ ^ 2 * (a - b) ^ 2 / 4 + ρ ^ 2 * a * b * Real.sin (θ / 2) ^ 2 =
        (ρ ^ 2 / 4) * (a ^ 2 + b ^ 2 - 2 * a * b * Real.cos θ) := by
      have h2s : 2 * Real.sin (θ / 2) ^ 2 = 1 - Real.cos θ := by linarith
      linear_combination (ρ ^ 2 * a * b / 2) * h2s
    have h_tot : (ρ ^ 2 / 4) * d ^ 2 ≤
        (ρ ^ 2 / 4) * (K ^ 2 * (a ^ 2 + b ^ 2 - 2 * a * b * Real.cos θ)) := by
      nlinarith
    have h_rho4 : 0 < ρ ^ 2 / 4 := by positivity
    rw [hdist_log]
    exact le_of_mul_le_mul_left h_tot h_rho4

private lemma not_hasStrainer_succ_tangentCone_of_isAlexandrovSpaceOfDim {X : Type*}
    [MetricSpace X] {κ k : ℝ} (h : IsCATKappaSpace κ X) {d : ℕ} (hk : k ≤ 0)
    (halex : IsAlexandrovSpaceOfDim k d X) (p : X) :
    let δ₁ : ℝ := 1 / (16 * (((d + 1 : ℕ) : ℝ) + 1))
    ∀ q : TangentCone κ h p, ¬ HasStrainer 0 (d + 1) δ₁ q := by
  intro δ₁ q hstr_ex
  obtain ⟨a, b, hstr_raw⟩ := hasStrainer_iff.1 hstr_ex
  have hstr := isStrainer_iff.1 hstr_raw
  have hδ₁_pos : 0 < δ₁ := by positivity
  choose qₙ hqₙ using fun n : ℕ ↦
    TangentCone.denseRange_ofPre.exists_dist_lt q (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1))
  choose aₙ haₙ using fun (i : Fin (d + 1)) (n : ℕ) ↦
    TangentCone.denseRange_ofPre.exists_dist_lt (a i)
      (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1))
  choose bₙ hbₙ using fun (i : Fin (d + 1)) (n : ℕ) ↦
    TangentCone.denseRange_ofPre.exists_dist_lt (b i)
      (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1))
  have htend {u : TangentCone κ h p} {uₙ : ℕ → PreTangentCone κ h p}
      (hu : ∀ n, dist u (TangentCone.ofPre (uₙ n)) < 1 / ((n : ℝ) + 1)) :
      Tendsto (fun n ↦ TangentCone.ofPre (uₙ n)) atTop (𝓝 u) :=
    tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ ↦ dist_nonneg)
      (fun n ↦ by rw [dist_comm]; exact (hu n).le) tendsto_one_div_add_atTop_nhds_zero_nat)
  have hq_lim := htend hqₙ
  have ha_lim (i : Fin (d + 1)) := htend (haₙ i)
  have hb_lim (i : Fin (d + 1)) := htend (hbₙ i)
  have hne_ev {u : TangentCone κ h p} {uₙ : ℕ → PreTangentCone κ h p} (hu : u ≠ q)
      (hu_lim : Tendsto (fun n ↦ TangentCone.ofPre (uₙ n)) atTop (𝓝 u)) :
      ∀ᶠ n in atTop, uₙ n ≠ qₙ n := by
    have hpos : 0 < dist q u := dist_pos.2 hu.symm
    filter_upwards [(hq_lim.dist hu_lim).eventually (lt_mem_nhds (half_lt_self hpos))] with n hn e
    rw [e, dist_self] at hn; linarith
  have hang_ev {u v : TangentCone κ h p} {uₙ vₙ : ℕ → PreTangentCone κ h p}
      (hu : u ≠ q) (hv : v ≠ q)
      (hu_lim : Tendsto (fun n ↦ TangentCone.ofPre (uₙ n)) atTop (𝓝 u))
      (hv_lim : Tendsto (fun n ↦ TangentCone.ofPre (vₙ n)) atTop (𝓝 v)) :
      Tendsto (fun n ↦ comparisonAngle (qₙ n) (uₙ n) (vₙ n)) atTop
        (𝓝 (comparisonAngle q u v)) := by
    have hcont := (continuousAt_comparisonAngle hu hv).tendsto.comp
      (hq_lim.prodMk_nhds (hu_lim.prodMk_nhds hv_lim))
    refine hcont.congr fun n ↦ ?_
    simp only [Function.comp_def, comparisonAngle_def, comparisonCos_def, TangentCone.dist_ofPre]
  have hev_ne : ∀ᶠ n in atTop, ∀ i : Fin (d + 1), aₙ i n ≠ qₙ n ∧ bₙ i n ≠ qₙ n :=
    eventually_all.2 fun i ↦ (hne_ev (hstr.1 i).1 (ha_lim i)).and
      (hne_ev (hstr.1 i).2 (hb_lim i))
  have hev_opp : ∀ᶠ n in atTop, ∀ i : Fin (d + 1),
      Real.pi - 3 / 2 * δ₁ < comparisonAngle (qₙ n) (aₙ i n) (bₙ i n) := by
    refine eventually_all.2 fun i ↦ ?_
    have hlt := hstr.2.1 i
    exact (hang_ev (hstr.1 i).1 (hstr.1 i).2 (ha_lim i) (hb_lim i)).eventually
      (lt_mem_nhds (by simp only [comparisonAngleK_zero] at hlt; linarith))
  have hev_cross : ∀ᶠ n in atTop, ∀ i j : Fin (d + 1), i ≠ j →
      |comparisonAngle (qₙ n) (aₙ i n) (aₙ j n) - Real.pi / 2| < 3 / 2 * δ₁ ∧
      |comparisonAngle (qₙ n) (bₙ i n) (bₙ j n) - Real.pi / 2| < 3 / 2 * δ₁ ∧
      |comparisonAngle (qₙ n) (aₙ i n) (bₙ j n) - Real.pi / 2| < 3 / 2 * δ₁ := by
    refine eventually_all.2 fun i ↦ eventually_all.2 fun j ↦ ?_
    by_cases hij : i = j
    · exact Eventually.of_forall fun _ hne ↦ absurd hij hne
    · have hc := hstr.2.2 i j hij
      simp only [comparisonAngleK_zero] at hc
      have h1 : ∀ᶠ n in atTop,
          |comparisonAngle (qₙ n) (aₙ i n) (aₙ j n) - Real.pi / 2| < 3 / 2 * δ₁ :=
        ((hang_ev (hstr.1 i).1 (hstr.1 j).1 (ha_lim i) (ha_lim j)).sub
          tendsto_const_nhds).abs.eventually (gt_mem_nhds (by linarith [hc.1]))
      have h2 : ∀ᶠ n in atTop,
          |comparisonAngle (qₙ n) (bₙ i n) (bₙ j n) - Real.pi / 2| < 3 / 2 * δ₁ :=
        ((hang_ev (hstr.1 i).2 (hstr.1 j).2 (hb_lim i) (hb_lim j)).sub
          tendsto_const_nhds).abs.eventually (gt_mem_nhds (by linarith [hc.2.1]))
      have h3 : ∀ᶠ n in atTop,
          |comparisonAngle (qₙ n) (aₙ i n) (bₙ j n) - Real.pi / 2| < 3 / 2 * δ₁ :=
        ((hang_ev (hstr.1 i).1 (hstr.1 j).2 (ha_lim i) (hb_lim j)).sub
          tendsto_const_nhds).abs.eventually (gt_mem_nhds (by linarith [hc.2.2]))
      filter_upwards [h1, h2, h3] with n h1' h2' h3' _
      exact ⟨h1', h2', h3'⟩
  obtain ⟨n, hn_ne, hn_opp, hn_cross⟩ := (hev_ne.and (hev_opp.and hev_cross)).exists
  let q' := qₙ n; let a' := fun i ↦ aₙ i n; let b' := fun i ↦ bₙ i n
  have hpre_ne : ∀ i, a' i ≠ q' ∧ b' i ≠ q' := hn_ne
  have _ : Filter.NeBot (𝓝[>] (0 : ℝ)) := nhdsWithin_Ioi_neBot le_rfl
  have hε_ne : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ i : Fin (d + 1),
      blowUpPt (a' i) ε ≠ blowUpPt q' ε ∧ blowUpPt (b' i) ε ≠ blowUpPt q' ε := by
    refine eventually_all.2 fun i ↦ ?_
    have hna : ∀ᶠ ε in 𝓝[>] (0 : ℝ), blowUpPt (a' i) ε ≠ blowUpPt q' ε := by
      have hpos : 0 < dist q' (a' i) := dist_pos.2 (hpre_ne i).1.symm
      filter_upwards [self_mem_nhdsWithin,
        (tendsto_div_dist_blowUpPt q' (a' i)).eventually (lt_mem_nhds (half_lt_self hpos))] with
        ε (hε : 0 < ε) hlt e
      rw [e, dist_self, zero_div] at hlt; linarith
    have hnb : ∀ᶠ ε in 𝓝[>] (0 : ℝ), blowUpPt (b' i) ε ≠ blowUpPt q' ε := by
      have hpos : 0 < dist q' (b' i) := dist_pos.2 (hpre_ne i).2.symm
      filter_upwards [self_mem_nhdsWithin,
        (tendsto_div_dist_blowUpPt q' (b' i)).eventually (lt_mem_nhds (half_lt_self hpos))] with
        ε (hε : 0 < ε) hlt e
      rw [e, dist_self, zero_div] at hlt; linarith
    exact hna.and hnb
  have hε_opp : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ i : Fin (d + 1),
      Real.pi - 7 / 4 * δ₁ <
        comparisonAngleK k (blowUpPt q' ε) (blowUpPt (a' i) ε) (blowUpPt (b' i) ε) := by
    refine eventually_all.2 fun i ↦ ?_
    exact (tendsto_comparisonAngleK_blowUpPt (hpre_ne i).1 (hpre_ne i).2).eventually
      (lt_mem_nhds (by linarith [hn_opp i]))
  have hε_cross : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ i j : Fin (d + 1), i ≠ j →
      |comparisonAngleK k (blowUpPt q' ε) (blowUpPt (a' i) ε) (blowUpPt (a' j) ε) -
        Real.pi / 2| < 7 / 4 * δ₁ ∧
      |comparisonAngleK k (blowUpPt q' ε) (blowUpPt (b' i) ε) (blowUpPt (b' j) ε) -
        Real.pi / 2| < 7 / 4 * δ₁ ∧
      |comparisonAngleK k (blowUpPt q' ε) (blowUpPt (a' i) ε) (blowUpPt (b' j) ε) -
        Real.pi / 2| < 7 / 4 * δ₁ := by
    refine eventually_all.2 fun i ↦ eventually_all.2 fun j ↦ ?_
    by_cases hij : i = j
    · exact Eventually.of_forall fun _ hne ↦ absurd hij hne
    · have hc := hn_cross i j hij
      have h1 : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
          |comparisonAngleK k (blowUpPt q' ε) (blowUpPt (a' i) ε) (blowUpPt (a' j) ε) -
            Real.pi / 2| < 7 / 4 * δ₁ :=
        ((tendsto_comparisonAngleK_blowUpPt (hpre_ne i).1 (hpre_ne j).1).sub
          tendsto_const_nhds).abs.eventually (gt_mem_nhds (by linarith [hc.1]))
      have h2 : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
          |comparisonAngleK k (blowUpPt q' ε) (blowUpPt (b' i) ε) (blowUpPt (b' j) ε) -
            Real.pi / 2| < 7 / 4 * δ₁ :=
        ((tendsto_comparisonAngleK_blowUpPt (hpre_ne i).2 (hpre_ne j).2).sub
          tendsto_const_nhds).abs.eventually (gt_mem_nhds (by linarith [hc.2.1]))
      have h3 : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
          |comparisonAngleK k (blowUpPt q' ε) (blowUpPt (a' i) ε) (blowUpPt (b' j) ε) -
            Real.pi / 2| < 7 / 4 * δ₁ :=
        ((tendsto_comparisonAngleK_blowUpPt (hpre_ne i).1 (hpre_ne j).2).sub
          tendsto_const_nhds).abs.eventually (gt_mem_nhds (by linarith [hc.2.2]))
      filter_upwards [h1, h2, h3] with ε h1' h2' h3' _
      exact ⟨h1', h2', h3'⟩
  obtain ⟨ε, hε_ne', hε_opp', hε_cross'⟩ := (hε_ne.and (hε_opp.and hε_cross)).exists
  have hδ'_lt : 7 / 4 * δ₁ < 1 / (8 * (((d + 1 : ℕ) : ℝ) + 1)) := by
    dsimp only [δ₁]
    set D : ℝ := ((d + 1 : ℕ) : ℝ) + 1
    have hD : 0 < D := by positivity
    have heq : 7 / 4 * (1 / (16 * D)) = 7 / (64 * D) := by
      field_simp [hD.ne']; ring
    rw [heq, div_lt_div_iff₀ (by positivity) (by positivity)]
    linarith
  exact not_hasStrainer_succ_of_isAlexandrovSpaceOfDim hk halex hδ'_lt (blowUpPt q' ε)
    (hasStrainer_iff.2 ⟨fun i ↦ blowUpPt (a' i) ε, fun i ↦ blowUpPt (b' i) ε,
      isStrainer_iff.2 ⟨hε_ne', hε_opp', hε_cross'⟩⟩)

/-- **Burago–Gromov–Perelman tangent cone dimension invariance**: if $(X, d)$ is a geodesic
$\mathrm{CAT}(\kappa)$ space ($\kappa \in \mathbb{R}$) with Alexandrov curvature bounded below by
$k \in \mathbb{R}$, then for every $x \in X$ the tangent cone `Metric.TangentCone κ h x` has the
same Hausdorff dimension as $X$: $\dim_{\mathrm{H}}(C_x X) = \dim_{\mathrm{H}}(X)$. -/
theorem dimH_tangentCone_eq {X : Type*} [MetricSpace X] [TauCeti.IsGeodesicSpace X] {κ k : ℝ}
    (h : IsCATKappaSpace κ X) (hcbb : IsCBB k X) (p : X) :
    dimH (Set.univ : Set (TangentCone κ h p)) = dimH (Set.univ : Set X) := by
  set k' := min k 0
  have hk' : k' ≤ 0 := min_le_right k 0
  have hcbb' : IsCBB k' X := hcbb.mono (min_le_left k 0)
  have h_le : dimH (Set.univ : Set X) ≤ dimH (Set.univ : Set (TangentCone κ h p)) := by
    obtain ⟨r, hr, _, c, hc, hanti⟩ := tangentLog_antilipschitz_ball h hcbb p
    have hlog_sub : AntilipschitzWith c⁻¹ (fun y : ball p r ↦ tangentLog κ h p y.1) := by
      refine fun y z ↦ ?_
      have hyz := hanti y.1 y.2 z.1 z.2
      rw [ENNReal.coe_inv hc.ne']
      have hle := mul_le_mul_of_nonneg_left hyz (zero_le : 0 ≤ (c : ℝ≥0∞)⁻¹)
      have hcancel : (c : ℝ≥0∞)⁻¹ * (c : ℝ≥0∞) = 1 := by
        rw [← ENNReal.coe_inv hc.ne', ← ENNReal.coe_mul, inv_mul_cancel₀ hc.ne', ENNReal.coe_one]
      rwa [← mul_assoc, hcancel, one_mul] at hle
    have hdim_ball_cone : dimH (ball p r) ≤ dimH (Set.univ : Set (TangentCone κ h p)) := by
      have hiso : Isometry (Subtype.val : ball p r → X) := isometry_subtype_coe
      have h1 : dimH (ball p r) = dimH (univ : Set (ball p r)) := by
        rw [← hiso.dimH_image univ, Subtype.coe_image_univ]
      rw [h1]
      exact (hlog_sub.le_dimH_image univ).trans (dimH_mono (subset_univ _))
    have hdim_R (R : ℝ) (hRr : r ≤ R) : dimH (ball p R) ≤ dimH (ball p r) := by
      obtain ⟨ρ, -, hmaps, hρ_anti⟩ := exists_radial_contraction_ball_of_isCBB hk' hcbb' p hr hRr
      set c₀ : ℝ := (r / R) * cbbRadialFactor k' R
      have hc₀ : 0 < c₀ := mul_pos (div_pos hr (hr.trans_le hRr))
        (cbbRadialFactor_pos (hr.trans_le hRr))
      let c_nn : ℝ≥0 := ⟨c₀⁻¹, inv_nonneg.2 hc₀.le⟩
      have hanti_R : AntilipschitzWith c_nn (fun y : ball p R ↦ ρ y.1) := by
        refine fun y z ↦ ?_
        have hyz := hρ_anti y.1 y.2 z.1 z.2
        have h_ed : ENNReal.ofReal c₀ * edist y.1 z.1 ≤ edist (ρ y.1) (ρ z.1) := by
          rw [edist_dist, edist_dist, ← ENNReal.ofReal_mul hc₀.le]
          exact ENNReal.ofReal_le_ofReal hyz
        have hle := mul_le_mul_of_nonneg_left h_ed (zero_le : 0 ≤ (ENNReal.ofReal c₀)⁻¹)
        rw [← mul_assoc, ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.2 hc₀).ne'
          ENNReal.ofReal_ne_top, one_mul] at hle
        have hc_coe : (c_nn : ℝ≥0∞) = (ENNReal.ofReal c₀)⁻¹ := by
          rw [← ENNReal.ofReal_inv_of_pos hc₀, ENNReal.ofReal_eq_coe_nnreal (inv_nonneg.2 hc₀.le)]
          rfl
        rwa [hc_coe]
      have hiso : Isometry (Subtype.val : ball p R → X) := isometry_subtype_coe
      have h1 : dimH (ball p R) = dimH (univ : Set (ball p R)) := by
        rw [← hiso.dimH_image univ, Subtype.coe_image_univ]
      rw [h1]
      refine (hanti_R.le_dimH_image univ).trans (dimH_mono ?_)
      rintro _ ⟨y, _, rfl⟩
      exact hmaps y.1 y.2
    have h_univ : (Set.univ : Set X) = ⋃ n : ℕ, ball p (r + (n : ℝ)) := by
      ext y; simp only [mem_univ, mem_iUnion, mem_ball, true_iff]
      obtain ⟨n, hn⟩ := exists_nat_gt (dist y p)
      exact ⟨n, by linarith [hr]⟩
    calc dimH (Set.univ : Set X)
        = ⨆ n : ℕ, dimH (ball p (r + (n : ℝ))) := by rw [h_univ, dimH_iUnion]
      _ ≤ dimH (ball p r) := iSup_le fun n ↦
          hdim_R (r + (n : ℝ)) (le_add_of_nonneg_right (Nat.cast_nonneg n))
      _ ≤ dimH (Set.univ : Set (TangentCone κ h p)) := hdim_ball_cone
  rcases eq_or_lt_of_le (le_top : dimH (Set.univ : Set X) ≤ ⊤) with htop | hfin
  · rw [htop] at h_le ⊢
    exact top_le_iff.1 h_le
  · have _ : CompleteSpace X := h.1
    obtain ⟨d, halex⟩ := isAlexandrovSpaceOfDim_of_isCBB_of_dimH_lt_top hcbb' hfin
    have hdimX : dimH (Set.univ : Set X) = (d : ℝ≥0∞) := (isAlexandrovSpaceOfDim_iff.1 halex).2
    have hno := not_hasStrainer_succ_tangentCone_of_isAlexandrovSpaceOfDim h hk' halex p
    have hcbb_cone := isCBB_zero_tangentCone h hcbb p
    set δ₁ : ℝ := 1 / (16 * (((d + 1 : ℕ) : ℝ) + 1))
    obtain ⟨m, hm_le, hμ⟩ := hasPosFiniteBallHausdorffMeasure_le_of_not_hasStrainer le_rfl
      hcbb_cone (by positivity : 0 < δ₁) hno
    have hdimC : dimH (Set.univ : Set (TangentCone κ h p)) = (m : ℝ≥0∞) := hμ.dimH_univ_eq
    have hd_le_m : (d : ℝ≥0∞) ≤ (m : ℝ≥0∞) := by simpa [hdimX, hdimC] using h_le
    have hm_le' : (m : ℝ≥0∞) ≤ (d : ℝ≥0∞) := Nat.cast_le.2 hm_le
    rw [hdimC, hdimX]
    exact le_antisymm hm_le' hd_le_m

/-- In finite Hausdorff dimension, every tangent cone `Metric.TangentCone κ h x` of a geodesic
$\mathrm{CAT}(\kappa)$ and $\mathrm{CBB}(k)$ space is proper. -/
theorem properSpace_tangentCone_of_dimH_lt_top {X : Type*} [MetricSpace X]
    [TauCeti.IsGeodesicSpace X] {κ k : ℝ} (h : IsCATKappaSpace κ X) (hcbb : IsCBB k X)
    (hdim : dimH (Set.univ : Set X) < ⊤) (p : X) :
    ProperSpace (TangentCone κ h p) :=
  properSpace_of_isCBB_of_dimH_lt_top (isCBB_zero_tangentCone h hcbb p)
    ((dimH_tangentCone_eq h hcbb p).trans_lt hdim)

end TangentConeDimension

/-! ### Part 3: Unconditional Base Case and Geodesic-Hypothesis Sharpness Witness -/

section Witnesses

/-- Unconditional base case on $\mathbb{R}$: for every $\kappa \in \mathbb{R}$,
$\dim_{\mathrm{H}}(C_0 \mathbb{R}) = 1 = \dim_{\mathrm{H}}(\mathbb{R})$. -/
theorem dimH_tangentCone_zero_real (κ : ℝ) :
    dimH (Set.univ : Set (TangentCone κ (isCATKappaSpace_real κ) (0 : ℝ))) = 1 := by
  have hcbb : IsCBB 0 ℝ := (isAlexandrovSpace_iff.1
    (isAlexandrovSpaceOfDim_iff.1 (isAlexandrovSpaceOfDim_real_of_nonpos le_rfl)).1).2.2.2
  rw [dimH_tangentCone_eq (isCATKappaSpace_real κ) hcbb 0, Real.dimH_univ]

/-- Sharpness witness for the geodesic hypothesis in `Metric.dimH_tangentCone_eq`: the subspace
$S \coloneqq \{0\} \cup [5, 6] \subset \mathbb{R}$ is complete, $\mathrm{CAT}(1)$,
$\mathrm{CBB}(0)$, and satisfies $\dim_{\mathrm{H}}(S) = 1$, yet fails `TauCeti.IsGeodesicSpace`
and has trivial tangent cone at $0$ with
$\dim_{\mathrm{H}}(C_0 S) = 0 \ne 1 = \dim_{\mathrm{H}}(S)$. -/
theorem not_isGeodesicSpace_zero_union_Icc :
    let S : Set ℝ := ({(0 : ℝ)} ∪ Icc 5 6 : Set ℝ)
    CompleteSpace S ∧
    ∃ h : IsCATKappaSpace 1 S,
      IsCBB 0 S ∧
      ¬ TauCeti.IsGeodesicSpace S ∧
      dimH (Set.univ : Set S) = 1 ∧
      dimH (Set.univ : Set (TangentCone 1 h ⟨(0 : ℝ), Or.inl rfl⟩)) = 0 := by
  intro S
  have hS_cl : IsClosed S := isClosed_singleton.union isClosed_Icc
  have hcomp : CompleteSpace S := hS_cl.completeSpace_coe
  have hcat1 : IsCATKappaSpace 1 S := by
    have hdiam : catKappaDiameter 1 = ENNReal.ofReal Real.pi := by
      simp [catKappaDiameter_of_pos one_pos]
    have hsplit {x y : S} (hxy : edist x y < catKappaDiameter 1) :
        (x.1 = 0 ∧ y.1 = 0) ∨ (x.1 ∈ Icc (5 : ℝ) 6 ∧ y.1 ∈ Icc (5 : ℝ) 6) := by
      rw [hdiam, edist_dist] at hxy
      have hdist : dist x.1 y.1 < Real.pi :=
        (ENNReal.ofReal_lt_ofReal_iff Real.pi_pos).1 hxy
      have hpi4 : Real.pi < 4 := Real.pi_lt_four
      rcases x.2 with hx0 | hxI <;> rcases y.2 with hy0 | hyI
      · exact Or.inl ⟨hx0, hy0⟩
      · exfalso; rw [Set.mem_singleton_iff] at hx0; rw [hx0, Real.dist_eq, zero_sub, abs_neg,
          abs_of_nonneg (by linarith [hyI.1])] at hdist; linarith [hyI.1]
      · exfalso; rw [Set.mem_singleton_iff] at hy0; rw [hy0, Real.dist_eq, sub_zero,
          abs_of_nonneg (by linarith [hxI.1])] at hdist; linarith [hxI.1]
      · exact Or.inr ⟨hxI, hyI⟩
    refine ⟨hcomp, fun x y hxy ↦ ?_, fun p x y γ σ hxp hyp hγ hσ hperim s hs t ht ↦ ?_⟩
    · rcases hsplit hxy with ⟨hx0, hy0⟩ | ⟨hxI, hyI⟩
      · have heq : x = y := Subtype.ext (hx0.trans hy0.symm)
        subst heq; exact ⟨fun _ ↦ x, TauCeti.isGeodesicSegment_const x⟩
      · refine ⟨fun t ↦ ⟨(1 - (projIcc 0 1 zero_le_one t : ℝ)) * x.1 +
            (projIcc 0 1 zero_le_one t : ℝ) * y.1, Or.inr ⟨?_, ?_⟩⟩, ?_⟩
        · have hu := (projIcc 0 1 zero_le_one t).2
          nlinarith [hu.1, hu.2, hxI.1, hyI.1]
        · have hu := (projIcc 0 1 zero_le_one t).2
          nlinarith [hu.1, hu.2, hxI.2, hyI.2]
        · refine ⟨by simp, by simp, fun s hs t ht ↦ ?_⟩
          rw [projIcc_of_mem zero_le_one hs, projIcc_of_mem zero_le_one ht]
          simp only [Subtype.dist_eq, Real.dist_eq]
          rw [show ((1 - s) * x.1 + s * y.1) - ((1 - t) * x.1 + t * y.1) =
              (t - s) * (x.1 - y.1) by ring, abs_mul, abs_sub_comm s t]
    · have hγ_real : TauCeti.IsGeodesicSegment (fun u ↦ (γ u).1) p.1 x.1 :=
        ⟨congrArg Subtype.val hγ.source, congrArg Subtype.val hγ.target, hγ.dist_eq⟩
      have hσ_real : TauCeti.IsGeodesicSegment (fun u ↦ (σ u).1) p.1 y.1 :=
        ⟨congrArg Subtype.val hσ.source, congrArg Subtype.val hσ.target, hσ.dist_eq⟩
      have hcat1_real : IsCATKappaSpace 1 ℝ := isCATKappaSpace_real 1
      have hpx_ne : x.1 ≠ p.1 := fun e ↦ hxp (Subtype.ext e)
      have hpy_ne : y.1 ≠ p.1 := fun e ↦ hyp (Subtype.ext e)
      have hperim_real : edist p.1 x.1 + edist p.1 y.1 + edist x.1 y.1 < 2 * catKappaDiameter 1 :=
        by simpa [Subtype.edist_eq] using hperim
      have hcomp_real := hcat1_real.2.2 p.1 x.1 y.1 (fun u ↦ (γ u).1) (fun u ↦ (σ u).1)
        hpx_ne hpy_ne hγ_real hσ_real hperim_real s hs t ht
      simpa [comparisonAngleK_def, comparisonCosK_def, Subtype.dist_eq] using hcomp_real
  have hcbb0 : IsCBB 0 S := by
    have hcbb_real : IsCBB 0 ℝ := (isAlexandrovSpace_iff.1
      (isAlexandrovSpaceOfDim_iff.1 (isAlexandrovSpaceOfDim_real_of_nonpos le_rfl)).1).2.2.2
    rw [isCBB_zero_iff] at hcbb_real ⊢
    intro p a b c ha hb hc
    have h1 := hcbb_real p.1 a.1 b.1 c.1 (fun e ↦ ha (Subtype.ext e))
      (fun e ↦ hb (Subtype.ext e)) (fun e ↦ hc (Subtype.ext e))
    simpa [comparisonAngle_def, comparisonCos_def, Subtype.dist_eq] using h1
  have hnot_geo : ¬ TauCeti.IsGeodesicSpace S := by
    intro hgeo
    obtain ⟨γ, hγ⟩ := TauCeti.IsGeodesicSpace.exists_isGeodesicSegment
      (⟨(0 : ℝ), Or.inl rfl⟩ : S) ⟨(5 : ℝ), Or.inr ⟨le_rfl, by norm_num⟩⟩
    have hm_dist : |(γ (1 / 2)).1| = 5 / 2 := by
      have h1 := hγ.dist_source_apply (show (1 / 2 : ℝ) ∈ Icc 0 1 by norm_num)
      change dist (0 : ℝ) (γ (1 / 2)).1 = 1 / 2 * dist (0 : ℝ) 5 at h1
      rw [Real.dist_eq, Real.dist_eq, zero_sub, zero_sub, abs_neg, abs_neg,
        abs_of_pos (by norm_num : (0 : ℝ) < 5)] at h1
      linarith
    have hm_val : (γ (1 / 2)).1 = 5 / 2 ∨ (γ (1 / 2)).1 = -(5 / 2) :=
      abs_eq (by norm_num) |>.1 hm_dist
    rcases (γ (1 / 2)).2 with h0 | hI
    · rw [Set.mem_singleton_iff] at h0; rcases hm_val with h1 | h1 <;> linarith
    · rcases hm_val with h1 | h1 <;> linarith [hI.1]
  have hdim_S : dimH (Set.univ : Set S) = 1 := by
    have hiso : Isometry (Subtype.val : S → ℝ) := isometry_subtype_coe
    have h1 : dimH (Set.univ : Set S) = dimH S := by
      rw [← hiso.dimH_image Set.univ, Subtype.coe_image_univ]
    rw [h1, show S = ({(0 : ℝ)} : Set ℝ) ∪ Icc (5 : ℝ) 6 from rfl, dimH_union, dimH_singleton,
      zero_max]
    have hsub1 : dimH (Icc (5 : ℝ) 6) ≤ 1 := (dimH_mono (subset_univ _)).trans Real.dimH_univ.le
    have hsub2 : 1 ≤ dimH (Icc (5 : ℝ) 6) := by
      have h_sub : ball ((11 / 2 : ℝ)) (1 / 4) ⊆ Icc (5 : ℝ) 6 := by
        intro y hy
        rw [mem_ball, Real.dist_eq] at hy
        exact ⟨by linarith [(abs_lt.1 hy).1], by linarith [(abs_lt.1 hy).2]⟩
      have hball_h : 0 < MeasureTheory.Measure.hausdorffMeasure ((1 : ℝ≥0) : ℝ)
          (ball ((11 / 2 : ℝ)) (1 / 4)) := by
        simp [MeasureTheory.hausdorffMeasure_real]
      exact (le_dimH_of_hausdorffMeasure_ne_zero hball_h.ne').trans (dimH_mono h_sub)
    exact le_antisymm hsub1 hsub2
  let x₀ : S := ⟨(0 : ℝ), Or.inl rfl⟩
  have hno_germ : IsEmpty (UnitGeodesicGerm S x₀) := by
    refine ⟨fun γ ↦ ?_⟩
    set s := min γ.len (1 : ℝ)
    have hs : 0 < s := lt_min γ.len_pos one_pos
    have hs_mem : s ∈ Icc 0 γ.len := ⟨hs.le, min_le_left _ _⟩
    have hds : |(γ s).1| = s := by
      have h0 := γ.dist_zero_apply hs_mem
      rw [Subtype.dist_eq] at h0
      simpa [x₀, Real.dist_eq] using h0
    have hs_le1 : s ≤ 1 := min_le_right _ _
    rcases (γ s).2 with h0 | hI
    · rw [Set.mem_singleton_iff] at h0; rw [h0, abs_zero] at hds; linarith
    · have hge : (5 : ℝ) ≤ |(γ s).1| :=
        le_trans hI.1 (le_abs_self _)
      linarith
  have hsub_cone : Subsingleton (TangentCone 1 hcat1 x₀) := by
    have hsub_pre : Subsingleton (PreTangentCone 1 hcat1 x₀) := by
      refine ⟨fun u v ↦ ?_⟩
      cases u with
      | vertex =>
        cases v with
        | vertex => rfl
        | ray d _ _ => exact Quotient.inductionOn d fun γ ↦ (hno_germ.false γ).elim
      | ray d _ _ => exact Quotient.inductionOn d fun γ ↦ (hno_germ.false γ).elim
    refine ⟨fun u v ↦ ?_⟩
    have h_eq : {q : TangentCone 1 hcat1 x₀ × TangentCone 1 hcat1 x₀ | q.1 = q.2} =
        {q | dist q.1 q.2 = 0} := by ext ⟨u, v⟩; simp [dist_eq_zero]
    exact TangentCone.induction_on₂ u v (by
      have hcl : IsClosed {q : TangentCone 1 hcat1 x₀ × TangentCone 1 hcat1 x₀ |
          dist q.1 q.2 = 0} := isClosed_eq (by fun_prop) continuous_const
      simpa [← h_eq] using hcl) fun a b ↦ by rw [hsub_pre.elim a b]
  have hdim_cone : dimH (Set.univ : Set (TangentCone 1 hcat1 x₀)) = 0 :=
    (Set.subsingleton_of_subsingleton (s := Set.univ)).dimH_zero
  exact ⟨hcomp, hcat1, hcbb0, hnot_geo, hdim_S, hdim_cone⟩

end Witnesses

end Metric

end
