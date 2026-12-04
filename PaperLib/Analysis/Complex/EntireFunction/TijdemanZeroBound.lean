module

public import PaperLib.Analysis.Complex.EntireFunction.Basic
public import Mathlib.Analysis.Complex.Basic
public import TauCeti.Analysis.Meromorphic.Counting.Jensen

import Mathlib.Analysis.Normed.Field.Basic

/-!
# Tijdeman's Number of Zeros Lemma

This module formalizes Tijdeman's number-of-zeros lemma for holomorphic functions on concentric
complex disks and for nonzero entire functions in `Complex.EntireFunction`, building on Jensen's
bound `AnalyticOnNhd.zeroCount_le` in `TauCeti.Analysis.Meromorphic.Counting.Jensen`.

Given concentric disks $\overline{B}(z_0, R)$, $\overline{B}(z_0, tR)$, and
$\overline{B}(z_0, (st + s + t)R)$ with $R > 0$, $s > 1$, and $t > 0$, both the
multiplicity-weighted divisor count `TauCeti.zeroCount f U (Metric.closedBall z₀ R)` and the
distinct zero cardinality `({z ∈ Metric.closedBall z₀ R | f z = 0}).ncard` are finite and bounded
above by
$$\frac{1}{\log s} \left(\log \sup_{|z - z_0| \le (st + s + t)R} \|f(z)\| -
  \log \sup_{|z - z_0| \le tR} \|f(z)\|\right).$$
A second variant relaxes analyticity on the closed outer disk to analyticity on the open disk
$B(z_0, (st + s + t)R)$ together with continuity on its closure, via a limiting argument
$s' \uparrow s$. We also provide specializations for `Complex.EntireFunction` and a concrete
witness on `Complex.EntireFunction.sinePi`.

## Main declarations

* `Complex.finite_zeroSet_closedBall`
* `Complex.zeroSet_closedBall_ncard_le_zeroCount`
* `Complex.tijdeman_zeroCount_le`
* `Complex.tijdeman_zeroSet_ncard_le`
* `Complex.tijdeman_zeroCount_le_ball`
* `Complex.tijdeman_zeroSet_ncard_le_ball`
* `Complex.EntireFunction.tijdeman_zeroCount_le`
* `Complex.EntireFunction.tijdeman_zeroSet_ncard_le`
* `Complex.EntireFunction.tijdeman_sinePi_witness`
-/

public section

open Filter Metric Real Set Topology

namespace Complex

private lemma one_le_divisor_of_isPreconnected {U : Set ℂ} {f : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f U) (hU : IsPreconnected U)
    {c₀ : ℂ} (hc₀_mem : c₀ ∈ U) (hc₀_ne : f c₀ ≠ 0)
    {u : ℂ} (hu_mem : u ∈ U) (hu_zero : f u = 0) :
    1 ≤ MeromorphicOn.divisor f U u := by
  have hc₀_ord : meromorphicOrderAt f c₀ = 0 := by
    rw [(hf c₀ hc₀_mem).meromorphicOrderAt_eq,
      (hf c₀ hc₀_mem).analyticOrderAt_eq_zero.mpr hc₀_ne,
      ENat.map_zero, CharP.cast_eq_zero, WithTop.coe_zero]
  have hu_ne_top : meromorphicOrderAt f u ≠ ⊤ :=
    hf.meromorphicOn.meromorphicOrderAt_ne_top_of_isPreconnected hU hc₀_mem hu_mem
      (by simp [hc₀_ord])
  have hu_an_ne_zero : analyticOrderAt f u ≠ 0 :=
    (hf u hu_mem).analyticOrderAt_eq_zero.not.mpr (not_not.mpr hu_zero)
  have hu_an_ne_top : analyticOrderAt f u ≠ ⊤ := fun htop ↦
    hu_ne_top (by rw [(hf u hu_mem).meromorphicOrderAt_eq, htop, ENat.map_top])
  lift analyticOrderAt f u to ℕ using hu_an_ne_top with k hk
  have hk_pos : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr fun hk0 ↦ hu_an_ne_zero (by simp [hk0])
  rw [MeromorphicOn.AnalyticOnNhd.divisor_apply hf hu_mem, ← hk, ENat.map_natCast,
    WithTop.untop₀_coe]
  exact_mod_cast hk_pos

/-- If `f : ℂ → ℂ` is analytic on a preconnected neighborhood `U` of `Metric.closedBall z₀ R` and
does not vanish at some point of `U`, then `{z ∈ Metric.closedBall z₀ R | f z = 0}` is finite. -/
theorem finite_zeroSet_closedBall {z₀ : ℂ} {R : ℝ} {U : Set ℂ} {f : ℂ → ℂ}
    (hsub : Metric.closedBall z₀ R ⊆ U) (hU : IsPreconnected U)
    (hf : AnalyticOnNhd ℂ f U) (hne : ∃ c ∈ U, f c ≠ 0) :
    {z ∈ Metric.closedBall z₀ R | f z = 0}.Finite := by
  obtain ⟨c, hc_mem, hc_ne⟩ := hne
  have hfin : (Metric.closedBall z₀ R ∩
      Function.support (fun z ↦ (MeromorphicOn.divisor f U z).toNat)).Finite :=
    TauCeti.zeroCount_support_finite
      (MeromorphicOn.divisor_finite_inter_support_of_isCompact (f := f) (U := U)
        (isCompact_closedBall z₀ R) hsub subset_rfl)
  refine hfin.subset fun u hu ↦ ⟨hu.1, ?_⟩
  have h1 : 1 ≤ MeromorphicOn.divisor f U u :=
    one_le_divisor_of_isPreconnected hf hU hc_mem hc_ne (hsub hu.1) hu.2
  rw [Function.mem_support]
  omega

/-- Under the hypotheses of `Complex.finite_zeroSet_closedBall`, the number of distinct zeros of
`f` in `Metric.closedBall z₀ R` is bounded above by the multiplicity-weighted count
`TauCeti.zeroCount f U (Metric.closedBall z₀ R)`. -/
theorem zeroSet_closedBall_ncard_le_zeroCount {z₀ : ℂ} {R : ℝ} {U : Set ℂ} {f : ℂ → ℂ}
    (hsub : Metric.closedBall z₀ R ⊆ U) (hU : IsPreconnected U)
    (hf : AnalyticOnNhd ℂ f U) (hne : ∃ c ∈ U, f c ≠ 0) :
    {z ∈ Metric.closedBall z₀ R | f z = 0}.ncard ≤
      TauCeti.zeroCount f U (Metric.closedBall z₀ R) := by
  obtain ⟨c, hc_mem, hc_ne⟩ := hne
  have hfin_zero : {z ∈ Metric.closedBall z₀ R | f z = 0}.Finite :=
    finite_zeroSet_closedBall hsub hU hf ⟨c, hc_mem, hc_ne⟩
  have hfin_supp : (Metric.closedBall z₀ R ∩
      Function.support (fun z ↦ (MeromorphicOn.divisor f U z).toNat)).Finite :=
    TauCeti.zeroCount_support_finite
      (MeromorphicOn.divisor_finite_inter_support_of_isCompact (f := f) (U := U)
        (isCompact_closedBall z₀ R) hsub subset_rfl)
  have hsub_fin : hfin_zero.toFinset ⊆ hfin_supp.toFinset := fun u hu ↦ by
    rw [Set.Finite.mem_toFinset] at hu ⊢
    refine ⟨hu.1, ?_⟩
    have h1 : 1 ≤ MeromorphicOn.divisor f U u :=
      one_le_divisor_of_isPreconnected hf hU hc_mem hc_ne (hsub hu.1) hu.2
    rw [Function.mem_support]
    omega
  rw [Set.ncard_eq_toFinset_card _ hfin_zero, TauCeti.zeroCount_def,
    finsum_mem_eq_sum _ hfin_supp]
  calc hfin_zero.toFinset.card
      = ∑ _u ∈ hfin_zero.toFinset, 1 := by simp
    _ ≤ ∑ u ∈ hfin_zero.toFinset, (MeromorphicOn.divisor f U u).toNat := by
        refine Finset.sum_le_sum fun u hu ↦ ?_
        have huZ := (hfin_zero.mem_toFinset).mp hu
        have h1 : 1 ≤ MeromorphicOn.divisor f U u :=
          one_le_divisor_of_isPreconnected hf hU hc_mem hc_ne (hsub huZ.1) huZ.2
        omega
    _ ≤ ∑ u ∈ hfin_supp.toFinset, (MeromorphicOn.divisor f U u).toNat :=
        Finset.sum_le_sum_of_subset hsub_fin

private lemma tijdeman_zeroCount_closed_aux {z₀ : ℂ} {R s t : ℝ}
    (hR : 0 < R) (hs : 1 < s) (ht : 0 < t) {f : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f (Metric.closedBall z₀ ((s * t + s + t) * R)))
    (hne : ∃ z ∈ Metric.closedBall z₀ (t * R), f z ≠ 0) (U : Set ℂ) :
    (TauCeti.zeroCount f U (Metric.closedBall z₀ R) : ℝ) ≤
      (1 / Real.log s) *
        (Real.log (sSup ((fun z ↦ ‖f z‖) '' Metric.closedBall z₀ ((s * t + s + t) * R))) -
          Real.log (sSup ((fun z ↦ ‖f z‖) '' Metric.closedBall z₀ (t * R)))) := by
  let R_big : ℝ := (s * t + s + t) * R
  let D_tR : Set ℂ := Metric.closedBall z₀ (t * R)
  let D_big : Set ℂ := Metric.closedBall z₀ R_big
  have htR_le_big : t * R ≤ R_big :=
    mul_le_mul_of_nonneg_right (by nlinarith) hR.le
  have hDtR_sub : D_tR ⊆ D_big := Metric.closedBall_subset_closedBall htR_le_big
  obtain ⟨z₁, hz₁_mem, hz₁_ne⟩ := hne
  have hcont_norm : ContinuousOn (fun z ↦ ‖f z‖) D_big := hf.continuousOn.norm
  obtain ⟨c, hc_mem, hc_max⟩ :=
    (isCompact_closedBall z₀ (t * R)).exists_isMaxOn ⟨z₁, hz₁_mem⟩ (hcont_norm.mono hDtR_sub)
  have hfc_le : ∀ z ∈ D_tR, ‖f z‖ ≤ ‖f c‖ := isMaxOn_iff.mp hc_max
  have hfc_pos : 0 < ‖f c‖ := lt_of_lt_of_le (norm_pos_iff.mpr hz₁_ne) (hfc_le z₁ hz₁_mem)
  have hfc_ne : f c ≠ 0 := norm_ne_zero_iff.mp hfc_pos.ne'
  have hm₀_eq : sSup ((fun z ↦ ‖f z‖) '' D_tR) = ‖f c‖ :=
    le_antisymm
      (csSup_le ⟨‖f c‖, ⟨c, hc_mem, rfl⟩⟩ (by rintro _ ⟨z, hz, rfl⟩; exact hfc_le z hz))
      (le_csSup ⟨‖f c‖, by rintro _ ⟨z, hz, rfl⟩; exact hfc_le z hz⟩ ⟨c, hc_mem, rfl⟩)
  let M₀ : ℝ := sSup ((fun z ↦ ‖f z‖) '' D_big)
  have hbdd_big : BddAbove ((fun z ↦ ‖f z‖) '' D_big) :=
    ((isCompact_closedBall z₀ R_big).image_of_continuousOn hcont_norm).bddAbove
  have hle_M₀ : ∀ z ∈ D_big, ‖f z‖ ≤ M₀ := fun z hz ↦ le_csSup hbdd_big ⟨z, hz, rfl⟩
  have hfc_le_M₀ : ‖f c‖ ≤ M₀ := hle_M₀ c (hDtR_sub hc_mem)
  let r₁ : ℝ := (t + 1) * R
  let R₁ : ℝ := s * ((t + 1) * R)
  have hr₁_pos : 0 < r₁ := by dsimp [r₁]; positivity
  have hr₁_lt_R₁ : r₁ < R₁ := by dsimp [r₁, R₁]; nlinarith
  have hdist_c : ‖c - z₀‖ ≤ t * R := by
    simpa [D_tR, Metric.mem_closedBall, dist_eq_norm] using hc_mem
  have hDR_sub_Cr₁ : Metric.closedBall z₀ R ⊆ Metric.closedBall c r₁ := fun z hz ↦ by
    rw [Metric.mem_closedBall, dist_eq_norm] at hz ⊢
    calc ‖z - c‖ = ‖(z - z₀) - (c - z₀)‖ := by ring_nf
      _ ≤ ‖z - z₀‖ + ‖c - z₀‖ := norm_sub_le _ _
      _ ≤ R + t * R := add_le_add hz hdist_c
      _ = r₁ := by dsimp [r₁]; ring
  have hCR₁_sub_Dbig : Metric.closedBall c R₁ ⊆ D_big := fun z hz ↦ by
    rw [Metric.mem_closedBall, dist_eq_norm] at hz ⊢
    calc ‖z - z₀‖ = ‖(z - c) + (c - z₀)‖ := by ring_nf
      _ ≤ ‖z - c‖ + ‖c - z₀‖ := norm_add_le _ _
      _ ≤ R₁ + t * R := add_le_add hz hdist_c
      _ = R_big := by dsimp [R₁, R_big]; ring
  let s_scale : ℂ := ((‖f c‖ : ℂ))⁻¹
  have hs_scale_ne : s_scale ≠ 0 := inv_ne_zero (Complex.ofReal_ne_zero.mpr hfc_pos.ne')
  let g : ℂ → ℂ := fun z ↦ s_scale * f z
  have hg_an : AnalyticOnNhd ℂ g (Metric.closedBall c R₁) :=
    analyticOnNhd_const.mul (hf.mono hCR₁_sub_Dbig)
  have hgc_norm : ‖g c‖ = 1 := by
    simp only [g, s_scale, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hfc_pos.le]
    exact inv_mul_cancel₀ hfc_pos.ne'
  have hgc_ne : g c ≠ 0 := norm_ne_zero_iff.mp (hgc_norm.symm ▸ one_ne_zero)
  let M : ℝ := M₀ / ‖f c‖
  have hM_ge_one : 1 ≤ M := (one_le_div hfc_pos).mpr hfc_le_M₀
  have hg_bound : ∀ z ∈ Metric.sphere c R₁, ‖g z‖ ≤ M := fun z hz ↦ by
    have hz_big : z ∈ D_big := hCR₁_sub_Dbig (Metric.sphere_subset_closedBall hz)
    simp only [g, s_scale, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hfc_pos.le,
      M, div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left (hle_M₀ z hz_big) (inv_nonneg.mpr hfc_pos.le)
  have hjensen := hg_an.zeroCount_le hr₁_pos hr₁_lt_R₁ hM_ge_one hgc_ne hg_bound
    (Metric.closedBall c r₁) hDR_sub_Cr₁
  rw [hgc_norm, div_one, show R₁ / r₁ = s by
    dsimp [R₁, r₁]; exact mul_div_cancel_right₀ s hr₁_pos.ne'] at hjensen
  have hdiv_eq : MeromorphicOn.divisor g (Metric.closedBall c r₁) =
      MeromorphicOn.divisor f (Metric.closedBall c r₁) := by
    change MeromorphicOn.divisor (s_scale • f) (Metric.closedBall c r₁) = _
    exact MeromorphicOn.divisor_const_smul hs_scale_ne
  have hcount_g_eq : TauCeti.zeroCount g (Metric.closedBall c r₁) (Metric.closedBall z₀ R) =
      TauCeti.zeroCount f (Metric.closedBall c r₁) (Metric.closedBall z₀ R) := by
    simp only [TauCeti.zeroCount_def, hdiv_eq]
  have hf_Cr₁ : AnalyticOnNhd ℂ f (Metric.closedBall c r₁) :=
    hf.mono ((Metric.closedBall_subset_closedBall hr₁_lt_R₁.le).trans hCR₁_sub_Dbig)
  have hfin_Cr₁ :
      (Metric.closedBall z₀ R ∩ Function.support
        (fun z ↦ (MeromorphicOn.divisor f (Metric.closedBall c r₁) z).toNat)).Finite :=
    TauCeti.zeroCount_support_finite
      (MeromorphicOn.divisor_finite_inter_support_of_isCompact
        (f := f) (U := Metric.closedBall c r₁)
        (isCompact_closedBall z₀ R) hDR_sub_Cr₁ subset_rfl)
  have hmono : TauCeti.zeroCount f U (Metric.closedBall z₀ R) ≤
      TauCeti.zeroCount f (Metric.closedBall c r₁) (Metric.closedBall z₀ R) :=
    TauCeti.zeroCount_le_zeroCount_of_subset hf_Cr₁.meromorphicOn Subset.rfl hDR_sub_Cr₁ hfin_Cr₁
  have hcount_le : (TauCeti.zeroCount f U (Metric.closedBall z₀ R) : ℝ) ≤
      Real.log M / Real.log s := by
    refine le_trans ?_ hjensen
    exact_mod_cast hcount_g_eq ▸ hmono
  have hlog_eq : Real.log M / Real.log s =
      (1 / Real.log s) * (Real.log M₀ - Real.log (sSup ((fun z ↦ ‖f z‖) '' D_tR))) := by
    rw [hm₀_eq, ← Real.log_div (hfc_pos.trans_le hfc_le_M₀).ne' hfc_pos.ne']
    dsimp [M]
    ring
  exact hcount_le.trans_eq hlog_eq

/-- **Tijdeman's Number of Zeros Lemma (multiplicity count, closed disk)**:
for $R > 0$, $s > 1$, $t > 0$, if $f$ is analytic on $\overline{B}(z_0, (st + s + t)R)$ and not
identically zero on $\overline{B}(z_0, tR)$, then the multiplicity-weighted zero count
`TauCeti.zeroCount f U (Metric.closedBall z₀ R)` (for any domain `U`) is bounded by
$$\frac{1}{\log s} \left(\log \sup_{|z - z_0| \le (st + s + t)R} \|f(z)\| -
  \log \sup_{|z - z_0| \le tR} \|f(z)\|\right).$$ -/
theorem tijdeman_zeroCount_le {z₀ : ℂ} {R s t : ℝ}
    (hR : 0 < R) (hs : 1 < s) (ht : 0 < t) {f : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f (Metric.closedBall z₀ ((s * t + s + t) * R)))
    (hne : ∃ z ∈ Metric.closedBall z₀ (t * R), f z ≠ 0) (U : Set ℂ) :
    (TauCeti.zeroCount f U (Metric.closedBall z₀ R) : ℝ) ≤
      (1 / Real.log s) *
        (Real.log (sSup ((fun z ↦ ‖f z‖) '' Metric.closedBall z₀ ((s * t + s + t) * R))) -
          Real.log (sSup ((fun z ↦ ‖f z‖) '' Metric.closedBall z₀ (t * R)))) :=
  tijdeman_zeroCount_closed_aux hR hs ht hf hne U

/-- **Tijdeman's Number of Zeros Lemma (distinct zeros, closed disk)**:
under the hypotheses of `Complex.tijdeman_zeroCount_le`, `{z ∈ Metric.closedBall z₀ R | f z = 0}`
is finite and its cardinality obeys Tijdeman's bound. -/
theorem tijdeman_zeroSet_ncard_le {z₀ : ℂ} {R s t : ℝ}
    (hR : 0 < R) (hs : 1 < s) (ht : 0 < t) {f : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f (Metric.closedBall z₀ ((s * t + s + t) * R)))
    (hne : ∃ z ∈ Metric.closedBall z₀ (t * R), f z ≠ 0) :
    {z ∈ Metric.closedBall z₀ R | f z = 0}.Finite ∧
      ({z ∈ Metric.closedBall z₀ R | f z = 0}.ncard : ℝ) ≤
        (1 / Real.log s) *
          (Real.log (sSup ((fun z ↦ ‖f z‖) '' Metric.closedBall z₀ ((s * t + s + t) * R))) -
            Real.log (sSup ((fun z ↦ ‖f z‖) '' Metric.closedBall z₀ (t * R)))) := by
  let R_big : ℝ := (s * t + s + t) * R
  have hR_le_big : R ≤ R_big := le_mul_of_one_le_left hR.le (by nlinarith)
  have htR_le_big : t * R ≤ R_big := mul_le_mul_of_nonneg_right (by nlinarith) hR.le
  obtain ⟨z₁, hz₁_mem, hz₁_ne⟩ := hne
  have hsub : Metric.closedBall z₀ R ⊆ Metric.closedBall z₀ R_big :=
    Metric.closedBall_subset_closedBall hR_le_big
  have hne_big : ∃ c ∈ Metric.closedBall z₀ R_big, f c ≠ 0 :=
    ⟨z₁, Metric.closedBall_subset_closedBall htR_le_big hz₁_mem, hz₁_ne⟩
  refine ⟨finite_zeroSet_closedBall hsub (convex_closedBall z₀ R_big).isPreconnected hf hne_big, ?_⟩
  have hcard : ({z ∈ Metric.closedBall z₀ R | f z = 0}.ncard : ℝ) ≤
      (TauCeti.zeroCount f (Metric.closedBall z₀ R_big) (Metric.closedBall z₀ R) : ℝ) := by
    exact_mod_cast zeroSet_closedBall_ncard_le_zeroCount hsub
      (convex_closedBall z₀ R_big).isPreconnected hf hne_big
  exact hcard.trans (tijdeman_zeroCount_le hR hs ht hf ⟨z₁, hz₁_mem, hz₁_ne⟩ _)

private lemma exists_ne_zero_closedBall_of_ball {z₀ : ℂ} {R s t : ℝ}
    (hR : 0 < R) (hs : 1 < s) (ht : 0 < t) {f : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f (Metric.ball z₀ ((s * t + s + t) * R)))
    (hne : ∃ z ∈ Metric.ball z₀ ((s * t + s + t) * R), f z ≠ 0) :
    ∃ z ∈ Metric.closedBall z₀ (t * R), f z ≠ 0 := by
  let R_big : ℝ := (s * t + s + t) * R
  have htR_pos : 0 < t * R := mul_pos ht hR
  have hR_big_pos : 0 < R_big := by dsimp [R_big]; nlinarith
  by_contra h_all
  have h_zero : ∀ z ∈ Metric.closedBall z₀ (t * R), f z = 0 :=
    fun z hz ↦ not_ne_iff.mp fun hne' ↦ h_all ⟨z, hz, hne'⟩
  obtain ⟨z₁, hz₁_mem, hz₁_ne⟩ := hne
  have hz₀_mem : z₀ ∈ Metric.ball z₀ R_big := Metric.mem_ball_self hR_big_pos
  have hz₁_ord : meromorphicOrderAt f z₁ = 0 := by
    rw [(hf z₁ hz₁_mem).meromorphicOrderAt_eq,
      (hf z₁ hz₁_mem).analyticOrderAt_eq_zero.mpr hz₁_ne,
      ENat.map_zero, CharP.cast_eq_zero, WithTop.coe_zero]
  have hz₀_ne_top : meromorphicOrderAt f z₀ ≠ ⊤ :=
    hf.meromorphicOn.meromorphicOrderAt_ne_top_of_isPreconnected
      (convex_ball z₀ R_big).isPreconnected hz₁_mem hz₀_mem (by simp [hz₁_ord])
  have hev : f =ᶠ[𝓝 z₀] 0 :=
    Filter.mem_of_superset (Metric.closedBall_mem_nhds z₀ htR_pos) fun z hz ↦ h_zero z hz
  refine hz₀_ne_top ?_
  rw [(hf z₀ hz₀_mem).meromorphicOrderAt_eq, analyticOrderAt_eq_top.mpr hev, ENat.map_top]

/-- **Tijdeman's Number of Zeros Lemma (multiplicity count, open disk + continuous closure)**:
if $f$ is analytic on $B(z_0, (st + s + t)R)$, continuous on $\overline{B}(z_0, (st + s + t)R)$,
and not identically zero on $B(z_0, (st + s + t)R)$, then `TauCeti.zeroCount f U (closedBall z₀ R)`
obeys Tijdeman's bound. -/
theorem tijdeman_zeroCount_le_ball {z₀ : ℂ} {R s t : ℝ}
    (hR : 0 < R) (hs : 1 < s) (ht : 0 < t) {f : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f (Metric.ball z₀ ((s * t + s + t) * R)))
    (hcont : ContinuousOn f (Metric.closedBall z₀ ((s * t + s + t) * R)))
    (hne : ∃ z ∈ Metric.ball z₀ ((s * t + s + t) * R), f z ≠ 0) (U : Set ℂ) :
    (TauCeti.zeroCount f U (Metric.closedBall z₀ R) : ℝ) ≤
      (1 / Real.log s) *
        (Real.log (sSup ((fun z ↦ ‖f z‖) '' Metric.closedBall z₀ ((s * t + s + t) * R))) -
          Real.log (sSup ((fun z ↦ ‖f z‖) '' Metric.closedBall z₀ (t * R)))) := by
  let R_big : ℝ := (s * t + s + t) * R
  obtain ⟨w₀, hw₀_mem, hw₀_ne⟩ := exists_ne_zero_closedBall_of_ball hR hs ht hf hne
  have hw₀_pos : 0 < ‖f w₀‖ := norm_pos_iff.mpr hw₀_ne
  let M₀ : ℝ := sSup ((fun z ↦ ‖f z‖) '' Metric.closedBall z₀ R_big)
  let m₀ : ℝ := sSup ((fun z ↦ ‖f z‖) '' Metric.closedBall z₀ (t * R))
  have hbdd_big : BddAbove ((fun z ↦ ‖f z‖) '' Metric.closedBall z₀ R_big) :=
    ((isCompact_closedBall z₀ R_big).image_of_continuousOn hcont.norm).bddAbove
  have hsub_s' : ∀ s' ∈ Set.Ioo 1 s,
      Metric.closedBall z₀ ((s' * t + s' + t) * R) ⊆ Metric.ball z₀ R_big :=
    fun s' hs' z hz ↦ by
      rw [Metric.mem_closedBall] at hz
      rw [Metric.mem_ball]
      exact hz.trans_lt (mul_lt_mul_of_pos_right (by nlinarith [hs'.2]) hR)
  have h_step : ∀ s' ∈ Set.Ioo 1 s,
      (TauCeti.zeroCount f U (Metric.closedBall z₀ R) : ℝ) * Real.log s' ≤
        Real.log M₀ - Real.log m₀ := fun s' hs' ↦ by
    have hs'_log : 0 < Real.log s' := Real.log_pos hs'.1
    have htij := tijdeman_zeroCount_le hR hs'.1 ht
      (hf.mono (hsub_s' s' hs')) ⟨w₀, hw₀_mem, hw₀_ne⟩ U
    have hsub_closed : Metric.closedBall z₀ ((s' * t + s' + t) * R) ⊆
        Metric.closedBall z₀ R_big :=
      Metric.closedBall_subset_closedBall (mul_le_mul_of_nonneg_right (by nlinarith [hs'.2]) hR.le)
    have hw₀_s' : w₀ ∈ Metric.closedBall z₀ ((s' * t + s' + t) * R) :=
      Metric.closedBall_subset_closedBall
        (mul_le_mul_of_nonneg_right (by nlinarith [hs'.1]) hR.le) hw₀_mem
    have hMs'_pos : 0 < sSup ((fun z ↦ ‖f z‖) ''
        Metric.closedBall z₀ ((s' * t + s' + t) * R)) :=
      hw₀_pos.trans_le (le_csSup (hbdd_big.mono (Set.image_mono hsub_closed)) ⟨w₀, hw₀_s', rfl⟩)
    have hMs'_le : sSup ((fun z ↦ ‖f z‖) ''
        Metric.closedBall z₀ ((s' * t + s' + t) * R)) ≤ M₀ :=
      csSup_le_csSup hbdd_big ⟨‖f w₀‖, ⟨w₀, hw₀_s', rfl⟩⟩ (Set.image_mono hsub_closed)
    have hlog_le : Real.log (sSup ((fun z ↦ ‖f z‖) ''
        Metric.closedBall z₀ ((s' * t + s' + t) * R))) ≤ Real.log M₀ :=
      Real.log_le_log hMs'_pos hMs'_le
    have hmul := mul_le_mul_of_nonneg_right htij hs'_log.le
    rw [one_div_mul_eq_div, div_mul_cancel₀ _ hs'_log.ne'] at hmul
    linarith
  let seq : ℕ → ℝ := fun n ↦ s - (s - 1) / ((n : ℝ) + 2)
  have hseq_mem : ∀ n : ℕ, seq n ∈ Set.Ioo 1 s := fun n ↦ by
    have hn : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    refine ⟨?_, ?_⟩ <;> dsimp [seq]
    · have hlt : (s - 1) / ((n : ℝ) + 2) < s - 1 :=
        div_lt_self (sub_pos.mpr hs) (by linarith)
      linarith
    · linarith [div_pos (sub_pos.mpr hs) hn]
  have htend_seq : Filter.Tendsto seq Filter.atTop (𝓝 s) := by
    have h0 : Filter.Tendsto (fun n : ℕ ↦ (s - 1) / ((n : ℝ) + 2)) Filter.atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (Filter.tendsto_atTop_add_const_right Filter.atTop 2 tendsto_natCast_atTop_atTop)
    simpa [seq] using Filter.Tendsto.sub tendsto_const_nhds h0
  have htend_lhs : Filter.Tendsto
      (fun n : ℕ ↦ (TauCeti.zeroCount f U (Metric.closedBall z₀ R) : ℝ) * Real.log (seq n))
      Filter.atTop (𝓝 ((TauCeti.zeroCount f U (Metric.closedBall z₀ R) : ℝ) * Real.log s)) :=
    Filter.Tendsto.const_mul _
      ((Real.continuousAt_log (by linarith : s ≠ 0)).tendsto.comp htend_seq)
  have hlim : (TauCeti.zeroCount f U (Metric.closedBall z₀ R) : ℝ) * Real.log s ≤
      Real.log M₀ - Real.log m₀ :=
    le_of_tendsto htend_lhs (Filter.Eventually.of_forall fun n ↦ h_step (seq n) (hseq_mem n))
  have hs_log : 0 < Real.log s := Real.log_pos hs
  rw [one_div_mul_eq_div, le_div_iff₀ hs_log]
  exact hlim

/-- **Tijdeman's Number of Zeros Lemma (distinct zeros, open disk + continuous closure)**:
if $f$ is analytic on $B(z_0, (st + s + t)R)$, continuous on $\overline{B}(z_0, (st + s + t)R)$,
and not identically zero on $B(z_0, (st + s + t)R)$, then `{z ∈ Metric.closedBall z₀ R | f z = 0}`
is finite and obeys Tijdeman's bound. -/
theorem tijdeman_zeroSet_ncard_le_ball {z₀ : ℂ} {R s t : ℝ}
    (hR : 0 < R) (hs : 1 < s) (ht : 0 < t) {f : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f (Metric.ball z₀ ((s * t + s + t) * R)))
    (hcont : ContinuousOn f (Metric.closedBall z₀ ((s * t + s + t) * R)))
    (hne : ∃ z ∈ Metric.ball z₀ ((s * t + s + t) * R), f z ≠ 0) :
    {z ∈ Metric.closedBall z₀ R | f z = 0}.Finite ∧
      ({z ∈ Metric.closedBall z₀ R | f z = 0}.ncard : ℝ) ≤
        (1 / Real.log s) *
          (Real.log (sSup ((fun z ↦ ‖f z‖) '' Metric.closedBall z₀ ((s * t + s + t) * R))) -
            Real.log (sSup ((fun z ↦ ‖f z‖) '' Metric.closedBall z₀ (t * R)))) := by
  let R_big : ℝ := (s * t + s + t) * R
  have hsub : Metric.closedBall z₀ R ⊆ Metric.ball z₀ R_big := fun z hz ↦ by
    rw [Metric.mem_closedBall] at hz
    rw [Metric.mem_ball]
    have h1_lt : (1 : ℝ) < s * t + s + t := by nlinarith
    exact hz.trans_lt (by simpa [one_mul, R_big] using mul_lt_mul_of_pos_right h1_lt hR)
  refine ⟨finite_zeroSet_closedBall hsub (convex_ball z₀ R_big).isPreconnected hf hne, ?_⟩
  have hcard : ({z ∈ Metric.closedBall z₀ R | f z = 0}.ncard : ℝ) ≤
      (TauCeti.zeroCount f (Metric.ball z₀ R_big) (Metric.closedBall z₀ R) : ℝ) := by
    exact_mod_cast zeroSet_closedBall_ncard_le_zeroCount hsub
      (convex_ball z₀ R_big).isPreconnected hf hne
  exact hcard.trans (tijdeman_zeroCount_le_ball hR hs ht hf hcont hne _)

namespace EntireFunction

/-- **Tijdeman's Number of Zeros Lemma for nonzero entire functions (multiplicity count)**:
bounds `TauCeti.zeroCount f Set.univ (Metric.closedBall z₀ R)` for any `f ≠ 0` in
`Complex.EntireFunction`. -/
theorem tijdeman_zeroCount_le {f : EntireFunction} (hf : f ≠ 0)
    {z₀ : ℂ} {R s t : ℝ} (hR : 0 < R) (hs : 1 < s) (ht : 0 < t) :
    (TauCeti.zeroCount f Set.univ (Metric.closedBall z₀ R) : ℝ) ≤
      (1 / Real.log s) *
        (Real.log (sSup ((fun z ↦ ‖f z‖) '' Metric.closedBall z₀ ((s * t + s + t) * R))) -
          Real.log (sSup ((fun z ↦ ‖f z‖) '' Metric.closedBall z₀ (t * R)))) := by
  have hne : ∃ z ∈ Metric.closedBall z₀ (t * R), (f : ℂ → ℂ) z ≠ 0 := by
    by_contra h_all
    push Not at h_all
    exact hf (eq_zero_of_eqOn_ball (mul_pos ht hR) fun z hz ↦
      h_all z (Metric.ball_subset_closedBall hz))
  exact Complex.tijdeman_zeroCount_le hR hs ht (f.analyticOnNhd _) hne Set.univ

/-- **Tijdeman's Number of Zeros Lemma for nonzero entire functions (distinct zero set)**:
`f.zeroSet ∩ Metric.closedBall z₀ R` is finite and obeys Tijdeman's bound for any `f ≠ 0` in
`Complex.EntireFunction`. -/
theorem tijdeman_zeroSet_ncard_le {f : EntireFunction} (hf : f ≠ 0)
    {z₀ : ℂ} {R s t : ℝ} (hR : 0 < R) (hs : 1 < s) (ht : 0 < t) :
    (f.zeroSet ∩ Metric.closedBall z₀ R).Finite ∧
      ((f.zeroSet ∩ Metric.closedBall z₀ R).ncard : ℝ) ≤
        (1 / Real.log s) *
          (Real.log (sSup ((fun z ↦ ‖f z‖) '' Metric.closedBall z₀ ((s * t + s + t) * R))) -
            Real.log (sSup ((fun z ↦ ‖f z‖) '' Metric.closedBall z₀ (t * R)))) := by
  have hne : ∃ z ∈ Metric.closedBall z₀ (t * R), (f : ℂ → ℂ) z ≠ 0 := by
    by_contra h_all
    push Not at h_all
    exact hf (eq_zero_of_eqOn_ball (mul_pos ht hR) fun z hz ↦
      h_all z (Metric.ball_subset_closedBall hz))
  have heq : f.zeroSet ∩ Metric.closedBall z₀ R =
      {z ∈ Metric.closedBall z₀ R | (f : ℂ → ℂ) z = 0} := by
    ext z
    simp [Complex.EntireFunction.mem_zeroSet_iff, and_comm]
  rw [heq]
  exact Complex.tijdeman_zeroSet_ncard_le hR hs ht (f.analyticOnNhd _) hne

private lemma sinePi_one_half : sinePi (1 / 2 : ℂ) = 1 := by
  rw [sinePi_apply,
    show (Real.pi : ℂ) * (1 / 2 : ℂ) = ((Real.pi / 2 : ℝ) : ℂ) by push_cast; ring,
    ← Complex.ofReal_sin, Real.sin_pi_div_two]
  norm_num

/-- Non-degenerate witness on `Complex.EntireFunction.sinePi`: `sinePi` is nonzero, has
`{-1, 0, 1} ⊆ sinePi.zeroSet ∩ Metric.closedBall 0 1` (at least `3` simple zeros), and satisfies
both `Complex.EntireFunction.tijdeman_zeroCount_le` and
`Complex.EntireFunction.tijdeman_zeroSet_ncard_le` on `Metric.closedBall 0 1` with `s = 2`,
`t = 1`. -/
theorem tijdeman_sinePi_witness :
    sinePi ≠ 0 ∧
      ({(-1 : ℂ), (0 : ℂ), (1 : ℂ)} ⊆ sinePi.zeroSet ∩ Metric.closedBall 0 1) ∧
      3 ≤ (sinePi.zeroSet ∩ Metric.closedBall 0 1).ncard ∧
      (3 : ℝ) ≤ (TauCeti.zeroCount sinePi Set.univ (Metric.closedBall 0 1) : ℝ) ∧
      (TauCeti.zeroCount sinePi Set.univ (Metric.closedBall 0 1) : ℝ) ≤
        (1 / Real.log 2) *
          (Real.log (sSup ((fun z ↦ ‖sinePi z‖) '' Metric.closedBall 0 5)) -
            Real.log (sSup ((fun z ↦ ‖sinePi z‖) '' Metric.closedBall 0 1))) := by
  have hne : sinePi ≠ 0 := by
    intro h0
    have hval := congrArg (fun g : EntireFunction ↦ g (1 / 2 : ℂ)) h0
    rw [sinePi_one_half, zero_apply] at hval
    exact one_ne_zero hval
  have hsub : {(-1 : ℂ), (0 : ℂ), (1 : ℂ)} ⊆ sinePi.zeroSet ∩ Metric.closedBall 0 1 := by
    intro z hz
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl | rfl
    · refine ⟨mem_zeroSet_iff.mpr (sinePi_eq_zero_iff.mpr ⟨-1, by norm_num⟩), ?_⟩
      simp [Metric.mem_closedBall]
    · refine ⟨mem_zeroSet_iff.mpr (sinePi_eq_zero_iff.mpr ⟨0, by norm_num⟩), ?_⟩
      simp [Metric.mem_closedBall]
    · refine ⟨mem_zeroSet_iff.mpr (sinePi_eq_zero_iff.mpr ⟨1, by norm_num⟩), ?_⟩
      simp [Metric.mem_closedBall]
  have hfin : (sinePi.zeroSet ∩ Metric.closedBall 0 1).Finite :=
    (tijdeman_zeroSet_ncard_le hne (z₀ := 0) (R := 1) (s := 2) (t := 1)
      zero_lt_one one_lt_two zero_lt_one).1
  have h3_le : 3 ≤ (sinePi.zeroSet ∩ Metric.closedBall 0 1).ncard := by
    have hcard_tri : ({(-1 : ℂ), (0 : ℂ), (1 : ℂ)} : Set ℂ).ncard = 3 := by
      rw [Set.ncard_insert_of_notMem (by norm_num),
        Set.ncard_insert_of_notMem (by norm_num), Set.ncard_singleton]
    exact hcard_tri ▸ Set.ncard_le_ncard hsub hfin
  have hle_zc : (sinePi.zeroSet ∩ Metric.closedBall 0 1).ncard ≤
      TauCeti.zeroCount sinePi Set.univ (Metric.closedBall 0 1) := by
    have hset : sinePi.zeroSet ∩ Metric.closedBall 0 1 =
        {z ∈ Metric.closedBall 0 1 | (sinePi : ℂ → ℂ) z = 0} := by
      ext z
      simp only [Set.mem_inter_iff, mem_zeroSet_iff, Set.mem_ofPred_eq, and_comm]
    rw [hset]
    exact zeroSet_closedBall_ncard_le_zeroCount (Set.subset_univ _)
      isPreconnected_univ (sinePi.analyticOnNhd _) ⟨(1 / 2 : ℂ), Set.mem_univ _, by
        rw [sinePi_one_half]; exact one_ne_zero⟩
  have h3_zc : (3 : ℝ) ≤ (TauCeti.zeroCount sinePi Set.univ (Metric.closedBall 0 1) : ℝ) := by
    exact_mod_cast h3_le.trans hle_zc
  have htij := tijdeman_zeroCount_le hne (z₀ := 0) (R := 1) (s := 2) (t := 1)
    zero_lt_one one_lt_two zero_lt_one
  rw [show ((2 : ℝ) * 1 + 2 + 1) * 1 = 5 by norm_num,
    show 1 * (1 : ℝ) = 1 by norm_num] at htij
  exact ⟨hne, hsub, h3_le, h3_zc, htij⟩

end EntireFunction

end Complex
