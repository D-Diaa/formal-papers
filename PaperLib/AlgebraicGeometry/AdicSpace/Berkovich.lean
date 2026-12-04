module

public import PaperLib.AlgebraicGeometry.AdicSpace.RankOne
public import TauCeti.AlgebraicGeometry.AdicSpace.Spa.Polydisc.Basic
public import TauCeti.RingTheory.Huber.WeightedRestrictedSeries.PairOfDefinition

import TauCeti.AlgebraicGeometry.AdicSpace.Spa.Polydisc.Rank

/-!
# Closed-Disc Subspace Strictness and Banach Berkovich Spectrum Homeomorphisms

This module completes the topological and Berkovich-analytic comparison theory of maximal-point
Hausdorff quotients `SpaSep hAplus` (`Spa(A, A⁺)ₛₑₚ`) developed in
`PaperLib.AlgebraicGeometry.AdicSpace.RankOne`:

1. **Strictness of the subspace topology on the closed unit disc
   (`exists_mem_and_notMem_spaRankLeOne_closedPolydisc`,
   `not_continuous_spaMaximalGen_closedPolydisc`,
   `not_isHomeomorph_spaRankLeOneToSpaSep_closedPolydisc`)**: over any complete nontrivially
   normed ultrametric field `K`, on the closed unit disc `closedPolydisc 1 K`, `spaRankLeOne` is a
   proper nonempty subset (containing the Gauss disc points `η_{0, ‖c‖}` while excluding the
   rank-two specializations `η_{0, ‖c‖⁺}`), and right-hand convergence of Gauss disc points
   `η_{0, s} → η_{0, ‖c‖⁺}` shows that `spaMaximalGen` is discontinuous for the subspace topology
   on `spaRankLeOne` and `spaRankLeOneToSpaSep` is not a homeomorphism.
2. **Comparison with the bounded Berkovich spectrum (`berkovichSpectrumToSpaRankLeOne`,
   `spaSepToBerkovichSpectrum`, `berkovichSpectrumToSpaSep`,
   `spaSepHomeomorphBerkovichSpectrum`, `spaSepHomeomorphBerkovichSpectrum_indep`,
   `spaSepHomeomorphBerkovichSpectrumOfNormedAlgebra`, `nonempty_berkovichSpectrum_padic`)**: for
   any ultrametric commutative seminormed ring `A` admitting a multiplicative pseudouniformizer
   `u : Aˣ` (`‖(u : A)‖ < 1` and `‖(u : A)‖ * ‖(↑u⁻¹ : A)‖ = 1`), normalizing at `(u, ‖u‖)`
   identifies `SpaSep (le_refl (Huber.powerBoundedSubring A))` homeomorphically with
   `BerkovichSpectrum A`, independently of the choice of `u`.

## Main declarations

- `TauCeti.ValuationSpectrum.exists_mem_and_notMem_spaRankLeOne_closedPolydisc`: non-vacuity and
  properness witness for `spaRankLeOne` on the closed unit disc.
- `TauCeti.ValuationSpectrum.not_continuous_spaMaximalGen_closedPolydisc`,
  `TauCeti.ValuationSpectrum.not_isHomeomorph_spaRankLeOneToSpaSep_closedPolydisc`: failure of
  continuity of `spaMaximalGen` and failure of `spaRankLeOneToSpaSep` to be a homeomorphism on the
  closed unit disc.
- `TauCeti.ValuationSpectrum.berkovichSpectrumToSpaRankLeOne`,
  `TauCeti.ValuationSpectrum.spaSepToBerkovichSpectrum`,
  `TauCeti.ValuationSpectrum.berkovichSpectrumToSpaSep`,
  `TauCeti.ValuationSpectrum.spaSepHomeomorphBerkovichSpectrum`,
  `TauCeti.ValuationSpectrum.spaSepHomeomorphBerkovichSpectrum_indep`,
  `TauCeti.ValuationSpectrum.spaSepHomeomorphBerkovichSpectrumOfNormedAlgebra`: canonical
  homeomorphism `Spa(A, A°)ₛₑₚ ≃ₜ BerkovichSpectrum A` and its unit-independence and normed
  algebra specialization.
- `TauCeti.ValuationSpectrum.nonempty_berkovichSpectrum_padic`: concrete non-vacuity witness on
  `ℚ_[p]`.
-/

public section

universe u

namespace TauCeti.ValuationSpectrum

open TauCeti TauCeti.Huber Filter
open scoped NNReal Topology

/-! ### Strictness of the Subspace Topology on the Closed Unit Disc -/

section ClosedUnitDiscStrictness

private theorem gaussNorm_le_of_isDistinguished_eventually {R : Type*} [NormedRing R]
    {r : ℝ} (hr₀ : 0 < r)
    {F G : PowerSeries R} (hF : F.IsRestricted 1) (hG : G.IsRestricted 1)
    {dF dG : ℕ} (hdF : TauCeti.PowerSeries.IsDistinguished r dF F)
    (hdG : TauCeti.PowerSeries.IsDistinguished r dG G)
    (heq : F.gaussNorm norm r = G.gaussNorm norm r) (hdeg : dF ≤ dG)
    {s : ℕ → ℝ} (hrs : ∀ n, r ≤ s n) (hs₁ : ∀ n, s n ≤ 1)
    (hs : Tendsto s atTop (𝓝 r)) :
    ∀ᶠ n in atTop, F.gaussNorm norm (s n) ≤ G.gaussNorm norm (s n) := by
  have hMr_pos : 0 < F.gaussNorm norm r := hdF.gaussNorm_pos
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    (((PowerSeries.isRestricted_iff' 1 F).mp hF).eventually (gt_mem_nhds (half_pos hMr_pos)))
  let N' := max N (dF + 1)
  have hlim_sub : ∀ᶠ n in atTop, ∀ m ∈ Finset.Ico (dF + 1) N',
      ‖F.coeff m‖ * (s n) ^ m ≤ F.gaussNorm norm r := by
    refine (Finset.eventually_all (Finset.Ico (dF + 1) N')).mpr fun m hm ↦ ?_
    have hlt_m : ‖F.coeff m‖ * r ^ m < F.gaussNorm norm r :=
      hdF.norm_coeff_mul_pow_lt m (Finset.mem_Ico.mp hm).1
    have hcont_m : Tendsto (fun n ↦ ‖F.coeff m‖ * (s n) ^ m) atTop (𝓝 (‖F.coeff m‖ * r ^ m)) :=
      (hs.pow m).const_mul _
    exact (hcont_m.eventually (gt_mem_nhds hlt_m)).mono fun n hn ↦ hn.le
  filter_upwards [hlim_sub] with n hn
  have hG_bdd : G.HasGaussNorm norm (s n) :=
    TauCeti.PowerSeries.hasGaussNorm_of_isRestricted
      (TauCeti.PowerSeries.isRestricted_of_abs_le hG
        (by rw [abs_of_nonneg (hr₀.le.trans (hrs n)), abs_one]; exact hs₁ n))
  have hsn_pos : 0 < s n := hr₀.trans_le (hrs n)
  have hG_lower : F.gaussNorm norm r * (s n / r) ^ dF ≤ G.gaussNorm norm (s n) := by
    calc F.gaussNorm norm r * (s n / r) ^ dF
        ≤ G.gaussNorm norm r * (s n / r) ^ dG := by
          rw [← heq]
          exact mul_le_mul_of_nonneg_left
            (pow_le_pow_right₀ ((one_le_div hr₀).mpr (hrs n)) hdeg) hMr_pos.le
      _ = ‖G.coeff dG‖ * r ^ dG * (s n / r) ^ dG := by rw [← hdG.norm_coeff_mul_pow_eq]
      _ = ‖G.coeff dG‖ * (s n) ^ dG := by rw [div_pow]; field_simp
      _ ≤ G.gaussNorm norm (s n) := PowerSeries.le_gaussNorm norm (s n) G hG_bdd dG
  have hMr_le_G : F.gaussNorm norm r ≤ G.gaussNorm norm (s n) :=
    (le_mul_of_one_le_right hMr_pos.le (one_le_pow₀ ((one_le_div hr₀).mpr (hrs n)))).trans hG_lower
  rw [PowerSeries.gaussNorm_eq]
  refine ciSup_le fun m ↦ ?_
  by_cases hm1 : m ≤ dF
  · calc ‖F.coeff m‖ * (s n) ^ m
        = ‖F.coeff m‖ * r ^ m * (s n / r) ^ m := by rw [div_pow]; field_simp
      _ ≤ F.gaussNorm norm r * (s n / r) ^ dF :=
          mul_le_mul (PowerSeries.le_gaussNorm norm r F hdF.hasGaussNorm m)
            (pow_le_pow_right₀ ((one_le_div hr₀).mpr (hrs n)) hm1)
            (pow_nonneg (div_nonneg hsn_pos.le hr₀.le) m) hMr_pos.le
      _ ≤ G.gaussNorm norm (s n) := hG_lower
  · by_cases hm2 : m < N'
    · exact (hn m (Finset.mem_Ico.mpr ⟨by omega, hm2⟩)).trans hMr_le_G
    · have hmN : N ≤ m := le_trans (le_max_left N (dF + 1)) (not_lt.mp hm2)
      have hNm : ‖F.coeff m‖ ≤ F.gaussNorm norm r / 2 := by
        simpa only [one_pow, mul_one] using (hN m hmN).le
      calc ‖F.coeff m‖ * (s n) ^ m
          ≤ (F.gaussNorm norm r / 2) * 1 :=
            mul_le_mul hNm (pow_le_one₀ hsn_pos.le (hs₁ n))
              (pow_nonneg hsn_pos.le m) (by linarith)
        _ ≤ F.gaussNorm norm r := by linarith
        _ ≤ G.gaussNorm norm (s n) := hMr_le_G

private theorem coe_closedDiscGaussValuation_eq_gaussNorm {K : Type*}
    [NontriviallyNormedField K] [IsUltrametricDist K]
    {t : ℝ} (ht₀ : 0 < t) (ht₁ : t ≤ 1)
    (h : weightedRestrictedSubring (fun _ : Fin 1 ↦ ({1} : Set K)) isWeightFamily_one_weight) :
    (closedDiscGaussValuation ht₀ ht₁ h : ℝ) =
      (((weightedRestrictedSubringOneEquiv h : PowerSeries.IsRestricted.subring (R := K) 1) :
        PowerSeries K)).gaussNorm norm t := by
  rw [coe_closedDiscGaussValuation, PowerSeries.gaussNorm_eq]
  congr 1; ext n; rw [coeff_weightedRestrictedSubringOneEquiv]

private theorem weightedC_ne_zero {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]
    {c : K} (hc : c ≠ 0) :
    weightedC (fun _ : Fin 1 ↦ ({1} : Set K)) isWeightFamily_one_weight c ≠ 0 := by
  intro h0
  have h2 := coeff_eval₂_weightedC_weightedX (T := fun _ : Fin 1 ↦ ({1} : Set K))
    isWeightFamily_one_weight (Polynomial.C c) 0
  simp only [Polynomial.eval₂_C] at h2
  rw [h0, ZeroMemClass.coe_zero, map_zero, Polynomial.coeff_C_zero] at h2
  exact hc h2.symm

private theorem deg_le_of_closedDiscGaussValuationAbove_le {K : Type*}
    [NontriviallyNormedField K] [IsUltrametricDist K]
    {c : K} (hc₀ : 0 < ‖c‖) (hc₁ : ‖c‖ < 1)
    {f g : weightedRestrictedSubring (fun _ : Fin 1 ↦ ({1} : Set K)) isWeightFamily_one_weight}
    {dF dG : ℕ}
    (hdF : TauCeti.PowerSeries.IsDistinguished ‖c‖ dF
      ((weightedRestrictedSubringOneEquiv f : PowerSeries.IsRestricted.subring (R := K) 1) :
        PowerSeries K))
    (hdG : TauCeti.PowerSeries.IsDistinguished ‖c‖ dG
      ((weightedRestrictedSubringOneEquiv g : PowerSeries.IsRestricted.subring (R := K) 1) :
        PowerSeries K))
    (heq : closedDiscGaussValuation hc₀ hc₁.le f = closedDiscGaussValuation hc₀ hc₁.le g)
    (hle : closedDiscGaussValuationAbove hc₀ hc₁.le f ≤
      closedDiscGaussValuationAbove hc₀ hc₁.le g) :
    dF ≤ dG := by
  by_contra! hlt_deg
  let 𝒯 := weightedRestrictedSubring (fun _ : Fin 1 ↦ ({1} : Set K)) isWeightFamily_one_weight
  let C := weightedC (fun _ : Fin 1 ↦ ({1} : Set K)) isWeightFamily_one_weight
  let X := weightedX (fun _ : Fin 1 ↦ ({1} : Set K)) isWeightFamily_one_weight 0
  let v := closedDiscGaussValuationAbove (R := K) hc₀ hc₁.le
  let F : PowerSeries K :=
    ((weightedRestrictedSubringOneEquiv f : PowerSeries.IsRestricted.subring (R := K) 1) :
      PowerSeries K)
  let G : PowerSeries K :=
    ((weightedRestrictedSubringOneEquiv g : PowerSeries.IsRestricted.subring (R := K) 1) :
      PowerSeries K)
  have hGr : G.IsRestricted ‖c‖ :=
    TauCeti.PowerSeries.isRestricted_of_abs_le (weightedRestrictedSubringOneEquiv g).2
      (by rw [abs_of_pos hc₀, abs_one]; exact hc₁.le)
  let g_le : 𝒯 := Polynomial.eval₂ C X (G.trunc (dG + 1))
  let g_gt : 𝒯 := g - g_le
  have hg_le_eq :
      ((weightedRestrictedSubringOneEquiv g_le : PowerSeries.IsRestricted.subring (R := K) 1) :
        PowerSeries K) = ((G.trunc (dG + 1) : Polynomial K) : PowerSeries K) := by
    ext n
    rw [coeff_weightedRestrictedSubringOneEquiv, coeff_eval₂_weightedC_weightedX,
      Polynomial.coeff_coe]
  have hg_gt_eq :
      ((weightedRestrictedSubringOneEquiv g_gt : PowerSeries.IsRestricted.subring (R := K) 1) :
        PowerSeries K) = G - ((G.trunc (dG + 1) : Polynomial K) : PowerSeries K) := by
    ext n
    rw [map_sub, AddSubgroupClass.coe_sub, map_sub, map_sub, hg_le_eq]
  have hgt_lt :
      closedDiscGaussValuation hc₀ hc₁.le g_gt < closedDiscGaussValuation hc₀ hc₁.le g := by
    rw [← NNReal.coe_lt_coe, coe_closedDiscGaussValuation_eq_gaussNorm hc₀ hc₁.le g_gt,
      coe_closedDiscGaussValuation_eq_gaussNorm hc₀ hc₁.le g, hg_gt_eq]
    exact hdG.gaussNorm_sub_trunc_lt hc₀ hGr
  have hv_g_eq : v g = v g_le := by
    have hsplit : g = g_gt + g_le := (sub_add_cancel g g_le).symm
    have hlt_above : v g_gt < v g := closedDiscGaussValuationAbove_lt_of_lt hc₀ hc₁.le hgt_lt
    have h1 : v g ≤ max (v g_gt) (v g_le) := by
      conv_lhs => rw [hsplit]
      exact v.map_add g_gt g_le
    refine le_antisymm ((le_max_iff.mp h1).resolve_left hlt_above.not_ge) ?_
    have hsub : g_le = g - g_gt := by simp [g_gt]
    rw [hsub]
    exact (v.map_sub g g_gt).trans (max_le le_rfl hlt_above.le)
  have hdeg_poly : ∀ n ≥ dG + 1, (G.trunc (dG + 1)).coeff n = 0 := fun n hn ↦ by
    rw [PowerSeries.coeff_trunc, ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)]
  have hg_le_sum : g_le = ∑ n ∈ Finset.range (dG + 1), C ((G.trunc (dG + 1)).coeff n) * X ^ n := by
    dsimp [g_le]
    rw [Polynomial.eval₂_eq_sum, Polynomial.sum_over_range' _ _ (dG + 1) _]
    · intro n; simp
    · by_cases h0 : G.trunc (dG + 1) = 0
      · simp [h0]
      · exact lt_of_not_ge fun hge ↦
          (Polynomial.leadingCoeff_ne_zero.mpr h0) (hdeg_poly _ hge)
  have hmono_f : v (C (F.coeff dF) * X ^ dF) ≤ v f := by
    have hm := closedDiscGaussValuationAbove_weightedC_mul_weightedX_pow_le hc₀ hc₁.le f dF
    rwa [← coeff_weightedRestrictedSubringOneEquiv] at hm
  have ha_ne0 : F.coeff dF ≠ 0 := hdF.coeff_ne_zero
  have hv_mono_ne0 (m : ℕ) : v (C (F.coeff dF) * X ^ m) ≠ 0 := by
    rw [ne_eq, closedDiscGaussValuationAbove_eq_zero_iff]
    intro h0
    have h1 : C (F.coeff dF) * X ^ m =
        Polynomial.eval₂ C X (Polynomial.monomial m (F.coeff dF)) := by simp
    rw [h1] at h0
    have h2 := coeff_eval₂_weightedC_weightedX (T := fun _ : Fin 1 ↦ ({1} : Set K))
      isWeightFamily_one_weight (Polynomial.monomial m (F.coeff dF)) m
    rw [h0, ZeroMemClass.coe_zero, map_zero, Polynomial.coeff_monomial_same] at h2
    exact ha_ne0 h2.symm
  have hterm_lt : ∀ n ∈ Finset.range (dG + 1),
      v (C ((G.trunc (dG + 1)).coeff n) * X ^ n) < v (C (F.coeff dF) * X ^ dF) := by
    intro n hn
    have hn_le : n ≤ dG := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
    have hn_lt : n < dF := hn_le.trans_lt hlt_deg
    have htrunc_n : (G.trunc (dG + 1)).coeff n = G.coeff n := by
      rw [PowerSeries.coeff_trunc, ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_range.mp hn) h]
    rw [htrunc_n]
    have hnorm_le : ‖G.coeff n‖ * ‖c‖ ^ n ≤ ‖F.coeff dF‖ * ‖c‖ ^ dF := by
      calc ‖G.coeff n‖ * ‖c‖ ^ n ≤ G.gaussNorm norm ‖c‖ :=
            PowerSeries.le_gaussNorm norm ‖c‖ G hdG.hasGaussNorm n
        _ = F.gaussNorm norm ‖c‖ := by
            rw [← coe_closedDiscGaussValuation_eq_gaussNorm hc₀ hc₁.le f,
              ← coe_closedDiscGaussValuation_eq_gaussNorm hc₀ hc₁.le g, heq]
        _ = ‖F.coeff dF‖ * ‖c‖ ^ dF := hdF.norm_coeff_mul_pow_eq.symm
    have hcn_pos : 0 < ‖c‖ ^ n := pow_pos hc₀ n
    have hb_norm : ‖G.coeff n / (F.coeff dF * c ^ (dF - n))‖ ≤ 1 := by
      rw [norm_div, norm_mul, norm_pow]
      have hden_pos : 0 < ‖F.coeff dF‖ * ‖c‖ ^ (dF - n) :=
        mul_pos (norm_pos_iff.mpr ha_ne0) (pow_pos hc₀ _)
      rw [div_le_one hden_pos]
      have hmul : ‖F.coeff dF‖ * ‖c‖ ^ (dF - n) * ‖c‖ ^ n = ‖F.coeff dF‖ * ‖c‖ ^ dF := by
        rw [mul_assoc, ← pow_add, Nat.sub_add_cancel hn_lt.le]
      exact le_of_mul_le_mul_right (hnorm_le.trans_eq hmul.symm) hcn_pos
    let b : K := G.coeff n / (F.coeff dF * c ^ (dF - n))
    have hne_den : F.coeff dF * c ^ (dF - n) ≠ 0 :=
      mul_ne_zero ha_ne0 (pow_ne_zero _ (norm_pos_iff.mp hc₀))
    have hgn_eq : G.coeff n = F.coeff dF * b * c ^ (dF - n) := by
      dsimp [b]
      calc G.coeff n = G.coeff n / (F.coeff dF * c ^ (dF - n)) * (F.coeff dF * c ^ (dF - n)) :=
            (div_mul_cancel₀ _ hne_den).symm
        _ = _ := by ring
    have hlt_Xc : v (C c) < v X :=
      lt_of_not_ge (not_closedDiscGaussValuationAbove_weightedX_le hc₀ hc₁.le rfl)
    have hCc_pos : 0 < v (C c) := by
      rw [pos_iff_ne_zero, ne_eq, closedDiscGaussValuationAbove_eq_zero_iff]
      exact weightedC_ne_zero (norm_pos_iff.mp hc₀)
    have hlt_pow : v (C c) ^ (dF - n) < v X ^ (dF - n) :=
      pow_lt_pow_left₀ hlt_Xc hCc_pos.le (Nat.sub_ne_zero_of_lt hn_lt)
    have hCb_le : v (C b) ≤ 1 := by
      simpa only [map_one] using
        (closedDiscGaussValuationAbove_weightedC_le_weightedC_iff hc₀ hc₁.le b 1).mpr
          (by simpa only [norm_one] using hb_norm)
    have hCa_pos : 0 < v (C (F.coeff dF) * X ^ n) := pos_iff_ne_zero.mpr (hv_mono_ne0 n)
    calc v (C (G.coeff n) * X ^ n)
        = v ((C (F.coeff dF) * X ^ n) * C b * C c ^ (dF - n)) := by
          congr 1; rw [hgn_eq, map_mul, map_mul, map_pow]; ring
      _ = v (C (F.coeff dF) * X ^ n) * v (C b) * v (C c) ^ (dF - n) := by
          rw [map_mul, map_mul, map_pow]
      _ ≤ v (C (F.coeff dF) * X ^ n) * 1 * v (C c) ^ (dF - n) := by
          gcongr
      _ = v (C (F.coeff dF) * X ^ n) * v (C c) ^ (dF - n) := by rw [mul_one]
      _ < v (C (F.coeff dF) * X ^ n) * v X ^ (dF - n) :=
          mul_lt_mul_of_pos_left hlt_pow hCa_pos
      _ = v (C (F.coeff dF) * X ^ dF) := by
          rw [← map_pow, ← map_mul, mul_assoc, ← pow_add, Nat.add_sub_of_le hn_lt.le]
  have hsum_lt : v g_le < v (C (F.coeff dF) * X ^ dF) := by
    rw [hg_le_sum]
    exact v.map_sum_lt (hv_mono_ne0 dF) hterm_lt
  exact (hmono_f.trans (hle.trans_eq hv_g_eq)).not_gt hsum_lt

private theorem tendsto_gaussPoint_gaussPointAbove_of_norm {K : Type*} [NontriviallyNormedField K]
    [IsUltrametricDist K] {c : K} (hc₀ : 0 < ‖c‖) (hc₁ : ‖c‖ < 1)
    {s : ℕ → ℝ} (hrs : ∀ n, ‖c‖ ≤ s n) (hs₁ : ∀ n, s n ≤ 1)
    (hs : Tendsto s atTop (𝓝 ‖c‖)) :
    Tendsto (fun n ↦ gaussPoint (K := K) (hc₀.trans_le (hrs n)) (hs₁ n))
      atTop (𝓝 (gaussPointAbove (K := K) hc₀ hc₁)) := by
  rw [Topology.IsInducing.subtypeVal.tendsto_nhds_iff]
  change Tendsto (fun n ↦ (gaussPoint (K := K) (hc₀.trans_le (hrs n)) (hs₁ n)).1)
    atTop (𝓝 (gaussPointAbove (K := K) hc₀ hc₁).1)
  rw [instTopologicalSpace_eq_generateFrom, TopologicalSpace.tendsto_nhds_generateFrom_iff]
  rintro _ ⟨f, g, rfl⟩ hmem
  rw [mem_basicOpen_iff, gaussPointAbove_vle_iff, gaussPointAbove_vle_iff] at hmem
  obtain ⟨hfg, hg0⟩ := hmem
  have hg_ne0 : g ≠ 0 := fun h0 ↦ hg0 (by simp [h0])
  have hmem_n (n : ℕ)
      (hle : closedDiscGaussValuation (hc₀.trans_le (hrs n)) (hs₁ n) f ≤
        closedDiscGaussValuation (hc₀.trans_le (hrs n)) (hs₁ n) g) :
      (gaussPoint (hc₀.trans_le (hrs n)) (hs₁ n)).1 ∈ basicOpen f g := by
    rw [mem_basicOpen_iff, gaussPoint_vle_iff, gaussPoint_vle_zero_iff]
    exact ⟨hle, hg_ne0⟩
  rcases eq_or_ne f 0 with rfl | hf_ne0
  · exact Eventually.of_forall fun n ↦ hmem_n n (by simp)
  rcases lt_trichotomy (closedDiscGaussValuation hc₀ hc₁.le f)
      (closedDiscGaussValuation hc₀ hc₁.le g) with hlt | heq | hgt
  · have hlim_f := NNReal.tendsto_coe.mpr (tendsto_closedDiscGaussValuation hc₀ hrs hs₁ hs f)
    have hlim_g := NNReal.tendsto_coe.mpr (tendsto_closedDiscGaussValuation hc₀ hrs hs₁ hs g)
    have hlt_r : (closedDiscGaussValuation hc₀ ((hrs 0).trans (hs₁ 0)) f : ℝ) <
        (closedDiscGaussValuation hc₀ ((hrs 0).trans (hs₁ 0)) g : ℝ) := NNReal.coe_lt_coe.mpr hlt
    have hmid1 : (closedDiscGaussValuation hc₀ ((hrs 0).trans (hs₁ 0)) f : ℝ) <
        ((closedDiscGaussValuation hc₀ ((hrs 0).trans (hs₁ 0)) f : ℝ) +
          (closedDiscGaussValuation hc₀ ((hrs 0).trans (hs₁ 0)) g : ℝ)) / 2 := by linarith
    have hmid2 : ((closedDiscGaussValuation hc₀ ((hrs 0).trans (hs₁ 0)) f : ℝ) +
        (closedDiscGaussValuation hc₀ ((hrs 0).trans (hs₁ 0)) g : ℝ)) / 2 <
        (closedDiscGaussValuation hc₀ ((hrs 0).trans (hs₁ 0)) g : ℝ) := by linarith
    have hev := (hlim_f.eventually (gt_mem_nhds hmid1)).and
      (hlim_g.eventually (lt_mem_nhds hmid2))
    exact hev.mono fun n ⟨hnf, hng⟩ ↦ hmem_n n (NNReal.coe_le_coe.mp (hnf.le.trans hng.le))
  · let e := weightedRestrictedSubringOneEquiv (R := K)
    let F : PowerSeries K := (e f : PowerSeries K)
    let G : PowerSeries K := (e g : PowerSeries K)
    have hF1 : F.IsRestricted 1 := (e f).2
    have hG1 : G.IsRestricted 1 := (e g).2
    have hFr : F.IsRestricted ‖c‖ :=
      TauCeti.PowerSeries.isRestricted_of_abs_le hF1 (by rw [abs_of_pos hc₀, abs_one]; exact hc₁.le)
    have hGr : G.IsRestricted ‖c‖ :=
      TauCeti.PowerSeries.isRestricted_of_abs_le hG1 (by rw [abs_of_pos hc₀, abs_one]; exact hc₁.le)
    obtain ⟨dF, hdF⟩ := TauCeti.PowerSeries.exists_isDistinguished hc₀ hFr fun h0 ↦ hf_ne0
      (e.injective (Subtype.ext (by rw [map_zero, ZeroMemClass.coe_zero]; exact h0)))
    obtain ⟨dG, hdG⟩ := TauCeti.PowerSeries.exists_isDistinguished hc₀ hGr fun h0 ↦ hg_ne0
      (e.injective (Subtype.ext (by rw [map_zero, ZeroMemClass.coe_zero]; exact h0)))
    have hdeg := deg_le_of_closedDiscGaussValuationAbove_le hc₀ hc₁ hdF hdG heq hfg
    have heq_r : F.gaussNorm norm ‖c‖ = G.gaussNorm norm ‖c‖ := by
      rw [← coe_closedDiscGaussValuation_eq_gaussNorm hc₀ hc₁.le f,
        ← coe_closedDiscGaussValuation_eq_gaussNorm hc₀ hc₁.le g, heq]
    refine (gaussNorm_le_of_isDistinguished_eventually hc₀ hF1 hG1 hdF hdG heq_r hdeg
      hrs hs₁ hs).mono fun n hn ↦ hmem_n n (NNReal.coe_le_coe.mp ?_)
    rw [coe_closedDiscGaussValuation_eq_gaussNorm _ _ f,
      coe_closedDiscGaussValuation_eq_gaussNorm _ _ g]
    exact hn
  · exact absurd hfg (not_le_of_gt (closedDiscGaussValuationAbove_lt_of_lt hc₀ hc₁.le hgt))

/-- Non-vacuity witness on the closed unit disc over a complete nontrivially normed ultrametric
field `K`: `spaRankLeOne` is a proper nonempty subset of `closedPolydisc 1 K`, containing the
Gauss disc points `η_{0, ‖c‖}` while excluding the rank-two specializations `η_{0, ‖c‖⁺}`. -/
theorem exists_mem_and_notMem_spaRankLeOne_closedPolydisc
    (K : Type u) [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K] :
    let 𝒯 := weightedRestrictedSubring (fun _ : Fin 1 ↦ ({1} : Set K)) isWeightFamily_one_weight
    (∃ y : spa (powerBoundedSubring 𝒯), y ∈ spaRankLeOne (powerBoundedSubring 𝒯)) ∧
      (∃ z : spa (powerBoundedSubring 𝒯), z ∉ spaRankLeOne (powerBoundedSubring 𝒯)) := by
  dsimp only
  let 𝒯 := weightedRestrictedSubring (fun _ : Fin 1 ↦ ({1} : Set K)) isWeightFamily_one_weight
  let e := Homeomorph.setCongr (closedPolydisc_def 1 K)
  obtain ⟨c, hc₀, hc₁⟩ := NormedField.exists_norm_lt_one K
  refine ⟨⟨e (discPoint 0 (by simp) hc₀ hc₁.le), ?_⟩,
    ⟨e (discPointAbove 0 (by simp) hc₀ hc₁), ?_⟩⟩
  · rw [mem_spaRankLeOne_iff]
    exact isRankLeOne_discPoint 0 (by simp) hc₀ hc₁.le
  · rw [mem_spaRankLeOne_iff]
    exact not_isRankLeOne_discPointAbove 0 (by simp) hc₀ hc₁ ⟨c, rfl⟩

/-- On the closed unit disc `Spa(K⟨T⟩, K⟨T⟩°)` over any complete nontrivially normed ultrametric
field `K`, the maximal-point retraction `spaMaximalGen` is **not** continuous for the subspace
topology on `spaRankLeOne (powerBoundedSubring K⟨T⟩)`. -/
theorem not_continuous_spaMaximalGen_closedPolydisc
    (K : Type u) [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K] :
    ¬ Continuous (spaMaximalGen
      (le_refl (powerBoundedSubring
        (weightedRestrictedSubring (fun _ : Fin 1 ↦ ({1} : Set K))
          isWeightFamily_one_weight)))) := by
  let 𝒯 := weightedRestrictedSubring (fun _ : Fin 1 ↦ ({1} : Set K)) isWeightFamily_one_weight
  let C := weightedC (fun _ : Fin 1 ↦ ({1} : Set K)) isWeightFamily_one_weight
  let X := weightedX (fun _ : Fin 1 ↦ ({1} : Set K)) isWeightFamily_one_weight 0
  let hAplus := le_refl (powerBoundedSubring 𝒯)
  let e : closedPolydisc 1 K ≃ₜ spa (powerBoundedSubring 𝒯) :=
    Homeomorph.setCongr (closedPolydisc_def 1 K)
  intro hcont
  obtain ⟨c, hc₀, hc₁⟩ := NormedField.exists_norm_lt_one K
  let s : ℕ → ℝ := fun n ↦ ‖c‖ + (1 - ‖c‖) / ((n : ℝ) + 2)
  have hs_gt (n : ℕ) : ‖c‖ < s n := by
    dsimp [s]
    exact lt_add_of_pos_right ‖c‖ (div_pos (by linarith) (by positivity))
  have hs_le (n : ℕ) : s n ≤ 1 := by
    dsimp [s]
    have hdiv : (1 - ‖c‖) / ((n : ℝ) + 2) ≤ 1 - ‖c‖ :=
      div_le_self (by linarith) (by linarith [Nat.cast_nonneg (α := ℝ) n])
    linarith
  have hs_tendsto : Tendsto s atTop (𝓝 ‖c‖) := by
    have h0 : Tendsto (fun n : ℕ ↦ (1 - ‖c‖) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds)
    simpa only [add_zero] using h0.const_add ‖c‖
  let y₀ : spa (powerBoundedSubring 𝒯) := e (discPoint 0 (by simp) hc₀ hc₁.le)
  let z₀ : spa (powerBoundedSubring 𝒯) := e (discPointAbove 0 (by simp) hc₀ hc₁)
  let yn : ℕ → spa (powerBoundedSubring 𝒯) :=
    fun n ↦ e (discPoint 0 (by simp) (hc₀.trans (hs_gt n)) (hs_le n))
  have hyn_tendsto : Tendsto yn atTop (𝓝 z₀) := by
    have hg := e.continuous.continuousAt.tendsto.comp
      (tendsto_gaussPoint_gaussPointAbove_of_norm (K := K) hc₀ hc₁
        (fun n ↦ (hs_gt n).le) hs_le hs_tendsto)
    simpa only [Function.comp_def, yn, z₀, discPoint_zero, discPointAbove_zero] using hg
  have hy₀_rk : y₀ ∈ spaRankLeOne (powerBoundedSubring 𝒯) :=
    (mem_spaRankLeOne_iff).mpr (isRankLeOne_discPoint 0 (by simp) hc₀ hc₁.le)
  have hyn_rk (n : ℕ) : yn n ∈ spaRankLeOne (powerBoundedSubring 𝒯) :=
    (mem_spaRankLeOne_iff).mpr (isRankLeOne_discPoint 0 (by simp) (hc₀.trans (hs_gt n)) (hs_le n))
  have hspec : y₀ ⤳ z₀ :=
    (discPoint_specializes_discPointAbove 0 (by simp) hc₀ hc₁).map e.continuous
  have hgen_z₀ : spaMaximalGen hAplus z₀ = ⟨y₀, hy₀_rk⟩ := by
    rw [← spaMaximalGen_eq_of_specializes hAplus hspec]
    exact spaMaximalGen_coe hAplus ⟨y₀, hy₀_rk⟩
  have hgen_yn (n : ℕ) : spaMaximalGen hAplus (yn n) = ⟨yn n, hyn_rk n⟩ :=
    spaMaximalGen_coe hAplus ⟨yn n, hyn_rk n⟩
  let W : Set ↥(spaRankLeOne (powerBoundedSubring 𝒯)) :=
    Subtype.val ⁻¹' (Subtype.val ⁻¹' basicOpen X (C c))
  have hW_open : IsOpen W :=
    ((isOpen_basicOpen X (C c)).preimage continuous_subtype_val).preimage continuous_subtype_val
  have hy₀_val : (y₀ : Spv 𝒯) = (gaussPoint hc₀ hc₁.le).1 := by
    change (discPoint 0 (by simp) hc₀ hc₁.le).1 = _
    rw [discPoint_zero]
  have hy₀_mem_W : (⟨y₀, hy₀_rk⟩ : spaRankLeOne (powerBoundedSubring 𝒯)) ∈ W := by
    change (y₀ : Spv 𝒯) ∈ basicOpen X (C c)
    rw [hy₀_val, mem_basicOpen_iff, gaussPoint_vle_iff, gaussPoint_vle_zero_iff,
      closedDiscGaussValuation_weightedX_eq_weightedC hc₀ hc₁.le rfl]
    exact ⟨le_rfl, weightedC_ne_zero (norm_pos_iff.mp hc₀)⟩
  have hyn_notMem_W (n : ℕ) : (⟨yn n, hyn_rk n⟩ : spaRankLeOne (powerBoundedSubring 𝒯)) ∉ W := by
    have hyn_val : (yn n : Spv 𝒯) = (gaussPoint (hc₀.trans (hs_gt n)) (hs_le n)).1 := by
      change (discPoint 0 (by simp) (hc₀.trans (hs_gt n)) (hs_le n)).1 = _
      rw [discPoint_zero]
    change (yn n : Spv 𝒯) ∉ basicOpen X (C c)
    rw [hyn_val, mem_basicOpen_iff, gaussPoint_vle_iff, ← NNReal.coe_le_coe,
      coe_closedDiscGaussValuation_weightedX, closedDiscGaussValuation_weightedC, coe_nnNorm]
    exact fun h ↦ (hs_gt n).not_ge h.1
  have hev : ∀ᶠ n in atTop, spaMaximalGen hAplus (yn n) ∈ W :=
    (hcont.continuousAt.tendsto.comp hyn_tendsto).eventually
      (hW_open.mem_nhds (hgen_z₀.symm ▸ hy₀_mem_W))
  obtain ⟨n, hn⟩ := hev.exists
  exact hyn_notMem_W n (hgen_yn n ▸ hn)

/-- On the closed unit disc `Spa(K⟨T⟩, K⟨T⟩°)` over any complete nontrivially normed ultrametric
field `K`, the continuous bijection `spaRankLeOneToSpaSep` is **not** a homeomorphism. -/
theorem not_isHomeomorph_spaRankLeOneToSpaSep_closedPolydisc
    (K : Type u) [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K] :
    ¬ IsHomeomorph (spaRankLeOneToSpaSep
      (le_refl (powerBoundedSubring
        (weightedRestrictedSubring (fun _ : Fin 1 ↦ ({1} : Set K))
          isWeightFamily_one_weight)))) := by
  let 𝒯 := weightedRestrictedSubring (fun _ : Fin 1 ↦ ({1} : Set K)) isWeightFamily_one_weight
  let hAplus := le_refl (powerBoundedSubring 𝒯)
  intro hhomeo
  let h := hhomeo.homeomorph
  have hcomp : (spaMaximalGen hAplus : spa (powerBoundedSubring 𝒯) → _) =
      h.symm ∘ toSpaSep hAplus := by
    funext x
    apply h.injective
    have hh : ∀ y, h y = spaRankLeOneToSpaSep hAplus y :=
      IsHomeomorph.homeomorph_apply _ hhomeo
    rw [Function.comp_apply, h.apply_symm_apply, hh, spaRankLeOneToSpaSep_apply,
      toSpaSep_coe_spaMaximalGen]
  have hcont : Continuous (spaMaximalGen hAplus) := by
    rw [hcomp]
    exact h.symm.continuous.comp (continuous_toSpaSep hAplus)
  exact not_continuous_spaMaximalGen_closedPolydisc K hcont

end ClosedUnitDiscStrictness

/-! ### Homeomorphism with the Bounded Berkovich Spectrum -/

section BerkovichSpectrumComparison

section SeminormedPrelims

variable {A : Type u} [SeminormedCommRing A]

/-- If `u : Aˣ` satisfies `‖(u : A)‖ * ‖(↑u⁻¹ : A)‖ = 1`, then `0 < ‖(u : A)‖`. -/
theorem norm_pos_of_mul_inv_norm_eq_one {u : Aˣ} (hu_mul : ‖(u : A)‖ * ‖(↑u⁻¹ : A)‖ = 1) :
    0 < ‖(u : A)‖ :=
  lt_of_le_of_ne (norm_nonneg _) fun h0 ↦ by
    rw [← h0, zero_mul] at hu_mul
    exact zero_ne_one hu_mul

/-- Any unit `u : Aˣ` with `‖(u : A)‖ < 1` in a seminormed commutative ring is a
pseudouniformizer. -/
theorem isPseudoUniformizer_of_norm_lt_one {u : Aˣ} (hu₁ : ‖(u : A)‖ < 1) :
    IsPseudoUniformizer (u : A) :=
  IsPseudoUniformizer.of_norm_lt_one u.isUnit hu₁

/-- Every bounded Berkovich multiplicative seminorm `v : BerkovichSpectrum A` evaluates to
`‖(u : A)‖` on any unit `u : Aˣ` satisfying `‖(u : A)‖ * ‖(↑u⁻¹ : A)‖ = 1`. -/
theorem berkovichSpectrum_apply_unit_of_mul_inv_norm_eq_one {u : Aˣ}
    (hu_mul : ‖(u : A)‖ * ‖(↑u⁻¹ : A)‖ = 1) (v : BerkovichSpectrum A) :
    v (u : A) = ‖(u : A)‖ := by
  have hv_mul : v (u : A) * v (↑u⁻¹ : A) = 1 := by
    rw [← map_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, map_one]
  refine le_antisymm (v.le_norm (u : A)) ?_
  by_contra! hlt
  have hprod_lt : v (u : A) * v (↑u⁻¹ : A) < ‖(u : A)‖ * ‖(↑u⁻¹ : A)‖ := by
    have hinv_pos : 0 < ‖(↑u⁻¹ : A)‖ :=
      lt_of_le_of_ne (norm_nonneg _) fun h0 ↦
        zero_ne_one (by rw [← h0, mul_zero] at hu_mul; exact hu_mul)
    calc v (u : A) * v (↑u⁻¹ : A)
        ≤ v (u : A) * ‖(↑u⁻¹ : A)‖ := mul_le_mul_of_nonneg_left (v.le_norm _) (v.apply_nonneg _)
      _ < ‖(u : A)‖ * ‖(↑u⁻¹ : A)‖ := mul_lt_mul_of_pos_right hlt hinv_pos
  rw [hv_mul, hu_mul] at hprod_lt
  exact lt_irrefl 1 hprod_lt

/-- For every `v : BerkovichSpectrum A`, the associated `ℝ≥0`-valuation
`v.toBerkovichSeminorm.toValuation` is continuous on `A`. -/
theorem isContinuous_toValuation_of_berkovichSpectrum (v : BerkovichSpectrum A) :
    v.toBerkovichSeminorm.toValuation.IsContinuous := by
  refine Valuation.isContinuous_of_forall_isOpen_lt fun γ ↦ ?_
  rcases eq_or_ne γ 0 with rfl | hγ
  · simp
  · rw [Metric.isOpen_iff]
    intro x hx
    have hx_lt : v x < (γ : ℝ) := NNReal.coe_lt_coe.mpr hx
    refine ⟨(γ : ℝ) - v x, sub_pos.mpr hx_lt, fun y hy ↦ ?_⟩
    rw [Metric.mem_ball, dist_eq_norm] at hy
    rw [Set.mem_ofPred_eq, ← NNReal.coe_lt_coe, BerkovichSeminorm.coe_toValuation_apply]
    have hy_lt : ‖y - x‖ < (γ : ℝ) := hy.trans_le (sub_le_self _ (v.apply_nonneg x))
    have hsplit : y = (y - x) + x := (sub_add_cancel y x).symm
    calc v y = v ((y - x) + x) := congrArg v hsplit
      _ ≤ max (v (y - x)) (v x) := v.toBerkovichSeminorm.map_add_le_max _ _
      _ ≤ max ‖y - x‖ (v x) := max_le_max (v.le_norm _) le_rfl
      _ < (γ : ℝ) := max_lt hy_lt hx_lt

end SeminormedPrelims

section UnitPseudoUniformizer

variable {A : Type u} [SeminormedCommRing A] [IsUltrametricDist A]

/-- Any ultrametric commutative seminormed ring admitting a unit `u : Aˣ` with `‖(u : A)‖ < 1` is a
Tate ring. -/
theorem isTateRing_of_mul_inv_norm_eq_one {u : Aˣ} (hu₁ : ‖(u : A)‖ < 1) :
    IsTateRing A :=
  IsTateRing.of_isUnit_norm_lt_one u.isUnit hu₁

/-- Over an ultrametric commutative seminormed ring `A` with a pseudouniformizer `ϖ : A`, every
`v : BerkovichSpectrum A` induces a point of `spa (powerBoundedSubring A)`. -/
theorem toValuationSpectrum_mem_spa_powerBoundedSubring {ϖ : A} (hϖ : IsPseudoUniformizer ϖ)
    (v : BerkovichSpectrum A) :
    v.toBerkovichSeminorm.toValuationSpectrum ∈ spa (powerBoundedSubring A) := by
  rw [mem_spa_iff]
  refine ⟨(isContinuous_ofValuation_iff _).mpr (isContinuous_toValuation_of_berkovichSpectrum v),
    fun a ha ↦ ?_⟩
  rw [BerkovichSeminorm.vle_toValuationSpectrum_iff, map_one]
  obtain ⟨C, hC⟩ := hϖ.isBounded_iff_forall_norm_le.mp
    (isPowerBounded_iff.mp (mem_powerBoundedSubring.mp ha))
  by_contra! hgt1
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt C hgt1
  have hvn : v a ^ (n + 1) ≤ C := by
    rw [← map_pow]
    exact (v.le_norm (a ^ (n + 1))).trans (hC _ ⟨n + 1, rfl⟩)
  exact (hn.trans_le (pow_le_pow_right₀ hgt1.le n.le_succ)).not_ge hvn

/-- For every Berkovich multiplicative seminorm `w : BerkovichSeminorm R` on a commutative ring
`R`, `w.toValuationSpectrum` has rank at most one (`ValuativeRel.IsRankLeOne`). -/
theorem isRankLeOne_toValuationSpectrum {R : Type*} [CommRing R] (w : BerkovichSeminorm R) :
    @ValuativeRel.IsRankLeOne R _ w.toValuationSpectrum.toValuativeRel :=
  let _ : ValuativeRel R := w.toValuationSpectrum.toValuativeRel
  have _ : w.toValuation.Compatible :=
    ⟨fun x y ↦ by
      rw [BerkovichSeminorm.vle_toValuationSpectrum_iff, ← NNReal.coe_le_coe,
        BerkovichSeminorm.coe_toValuation_apply, BerkovichSeminorm.coe_toValuation_apply]⟩
  ValuativeRel.IsRankLeOne.of_compatible_mulArchimedean w.toValuation

/-- Canonical map `BerkovichSpectrum A → spaRankLeOne (powerBoundedSubring A)` sending a bounded
Berkovich multiplicative seminorm `v` to its valuation class in `spa (powerBoundedSubring A)`. -/
noncomputable def berkovichSpectrumToSpaRankLeOne {ϖ : A} (hϖ : IsPseudoUniformizer ϖ)
    (v : BerkovichSpectrum A) : spaRankLeOne (powerBoundedSubring A) :=
  ⟨⟨v.toBerkovichSeminorm.toValuationSpectrum,
      toValuationSpectrum_mem_spa_powerBoundedSubring hϖ v⟩,
    (mem_spaRankLeOne_iff).mpr (isRankLeOne_toValuationSpectrum v.toBerkovichSeminorm)⟩

@[simp, grind =]
theorem coe_berkovichSpectrumToSpaRankLeOne {ϖ : A} (hϖ : IsPseudoUniformizer ϖ)
    (v : BerkovichSpectrum A) :
    ((berkovichSpectrumToSpaRankLeOne hϖ v : spa (powerBoundedSubring A)) : Spv A) =
      v.toBerkovichSeminorm.toValuationSpectrum :=
  (rfl)

private theorem exists_int_nat_pow_btwn_zpow {r b w₀ : ℝ}
    (hr₀ : 0 < r) (hr₁ : r < 1) (hb : 0 ≤ b) (hbw : b < w₀) :
    ∃ (k : ℤ) (m : ℕ), 0 < m ∧ b ^ m < r ^ k ∧ r ^ k < w₀ ^ m := by
  have hw₀ : 0 < w₀ := hb.trans_lt hbw
  rcases eq_or_lt_of_le hb with rfl | hb_pos
  · obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hw₀ hr₁
    refine ⟨(N : ℤ), 1, Nat.one_pos, ?_, ?_⟩
    · simp only [zero_pow (Nat.one_ne_zero), zpow_natCast]
      exact pow_pos hr₀ N
    · simpa only [zpow_natCast, pow_one] using hN
  · obtain ⟨M, hM⟩ := pow_unbounded_of_one_lt (1 / r) ((one_lt_div hb_pos).mpr hbw)
    have hm : 0 < M + 1 := Nat.succ_pos M
    have hM' : 1 / r < (w₀ / b) ^ (M + 1) :=
      hM.trans_le (pow_le_pow_right₀ ((one_le_div hb_pos).mpr hbw.le) M.le_succ)
    have hgap : b ^ (M + 1) / r < w₀ ^ (M + 1) := by
      rw [div_pow, div_lt_div_iff₀ hr₀ (pow_pos hb_pos _), one_mul] at hM'
      exact (div_lt_iff₀ hr₀).mpr hM'
    obtain ⟨n₁, hn₁⟩ := exists_pow_lt_of_lt_one (pow_pos hb_pos (M + 1)) hr₁
    obtain ⟨n₂, hn₂⟩ := pow_unbounded_of_one_lt (w₀ ^ (M + 1)) ((one_lt_inv₀ hr₀).mpr hr₁)
    have hn₂' : w₀ ^ (M + 1) < r ^ (-(n₂ : ℤ)) := by
      rw [zpow_neg, zpow_natCast, ← inv_pow]
      exact hn₂
    let P : ℕ → Prop := fun j ↦ r ^ ((n₁ : ℤ) - (j : ℤ)) < w₀ ^ (M + 1)
    have hP0 : P 0 := by
      change r ^ ((n₁ : ℤ) - ((0 : ℕ) : ℤ)) < w₀ ^ (M + 1)
      rw [Nat.cast_zero, sub_zero, zpow_natCast]
      exact hn₁.trans (pow_lt_pow_left₀ hbw hb_pos.le hm.ne')
    have hPn : ¬ P (n₁ + n₂) := by
      change ¬ (r ^ ((n₁ : ℤ) - ((n₁ + n₂ : ℕ) : ℤ)) < w₀ ^ (M + 1))
      push Not
      have hsub : (n₁ : ℤ) - ((n₁ + n₂ : ℕ) : ℤ) = -(n₂ : ℤ) := by omega
      rw [hsub]
      exact hn₂'.le
    classical
    let j₀ := Nat.find (⟨n₁ + n₂, hPn⟩ : ∃ j, ¬ P j)
    have hj₀_spec : ¬ P j₀ := Nat.find_spec (⟨n₁ + n₂, hPn⟩ : ∃ j, ¬ P j)
    have hj₀_pos : 0 < j₀ := Nat.pos_of_ne_zero fun h0 ↦ hj₀_spec (h0 ▸ hP0)
    have hj_prev : P (j₀ - 1) :=
      of_not_not (Nat.find_min (⟨n₁ + n₂, hPn⟩ : ∃ j, ¬ P j) (Nat.sub_lt hj₀_pos Nat.one_pos))
    let k : ℤ := (n₁ : ℤ) - ((j₀ - 1 : ℕ) : ℤ)
    have hk_lt : r ^ k < w₀ ^ (M + 1) := hj_prev
    have hk_sub_ge : w₀ ^ (M + 1) ≤ r ^ (k - 1) := by
      have hstep : (n₁ : ℤ) - (j₀ : ℤ) = k - 1 := by
        dsimp [k]; omega
      change ¬ (r ^ ((n₁ : ℤ) - (j₀ : ℤ)) < w₀ ^ (M + 1)) at hj₀_spec
      rw [hstep] at hj₀_spec
      exact not_lt.mp hj₀_spec
    have hbk : b ^ (M + 1) < r ^ k := by
      have hrk1 : r ^ (k - 1) = r ^ k / r := zpow_sub_one₀ hr₀.ne' k
      have hlt_div : b ^ (M + 1) / r < r ^ k / r :=
        hgap.trans_le (hk_sub_ge.trans_eq hrk1)
      exact (div_lt_div_iff_of_pos_right hr₀).mp hlt_div
    exact ⟨k, M + 1, hm, hbk, hk_lt⟩

/-- If `u : Aˣ` satisfies `‖(u : A)‖ < 1` and `‖(u : A)‖ * ‖(↑u⁻¹ : A)‖ = 1`, then for every
`x : spa (powerBoundedSubring A)`, the `(u, ‖u‖)`-normalized Berkovich seminorm is bounded by the
ambient seminorm `‖·‖`. -/
theorem isBounded_spaNormalizedSeminorm_of_mul_inv_norm_eq_one {u : Aˣ}
    (hu₁ : ‖(u : A)‖ < 1) (hu_mul : ‖(u : A)‖ * ‖(↑u⁻¹ : A)‖ = 1)
    (x : spa (powerBoundedSubring A)) :
    have : IsTateRing A := isTateRing_of_mul_inv_norm_eq_one hu₁
    (spaNormalizedSeminorm (le_refl (powerBoundedSubring A))
      (isPseudoUniformizer_of_norm_lt_one hu₁)
      (norm_pos_of_mul_inv_norm_eq_one hu_mul) hu₁ x).IsBounded := by
  have : IsTateRing A := isTateRing_of_mul_inv_norm_eq_one hu₁
  dsimp only
  have hu₀ : 0 < ‖(u : A)‖ := norm_pos_of_mul_inv_norm_eq_one hu_mul
  have hpu : IsPseudoUniformizer (u : A) := isPseudoUniformizer_of_norm_lt_one hu₁
  let w := spaNormalizedSeminorm (le_refl (powerBoundedSubring A)) hpu hu₀ hu₁ x
  rw [BerkovichSeminorm.isBounded_iff]
  intro a
  by_contra! hgt
  obtain ⟨k, m, hm, hpow_lt, hw_pow⟩ :=
    exists_int_nat_pow_btwn_zpow hu₀ hu₁ (norm_nonneg a) hgt
  have hu_inv_norm : ‖(↑u⁻¹ : A)‖ = ‖(u : A)‖⁻¹ :=
    eq_inv_of_mul_eq_one_right hu_mul
  let z : A := ((u ^ (-k) : Aˣ) : A) * a ^ m
  have hz_norm : ‖z‖ ≤ 1 := le_of_lt <| by
    cases k with
    | ofNat n =>
      rcases eq_or_ne n 0 with rfl | hn
      · have hz_eq : z = a ^ m := by simp [z]
        rw [hz_eq]
        exact (norm_pow_le' a hm).trans_lt (by simpa using hpow_lt)
      · have hz_eq : z = (↑u⁻¹ : A) ^ n * a ^ m := by
          simp [z, Int.ofNat_eq_natCast, ← inv_pow, Units.val_pow_eq_pow_val]
        rw [hz_eq]
        have hpow_lt' : ‖a‖ ^ m < ‖(u : A)‖ ^ n := by
          simpa [Int.ofNat_eq_natCast] using hpow_lt
        calc ‖(↑u⁻¹ : A) ^ n * a ^ m‖
            ≤ ‖(↑u⁻¹ : A) ^ n‖ * ‖a ^ m‖ := norm_mul_le _ _
          _ ≤ ‖(↑u⁻¹ : A)‖ ^ n * ‖a‖ ^ m :=
              mul_le_mul (norm_pow_le' _ (Nat.pos_of_ne_zero hn)) (norm_pow_le' a hm)
                (norm_nonneg _) (pow_nonneg (norm_nonneg _) _)
          _ = (‖(u : A)‖ ^ n)⁻¹ * ‖a‖ ^ m := by rw [hu_inv_norm, inv_pow]
          _ < (‖(u : A)‖ ^ n)⁻¹ * ‖(u : A)‖ ^ n :=
              mul_lt_mul_of_pos_left hpow_lt' (inv_pos.mpr (pow_pos hu₀ n))
          _ = 1 := inv_mul_cancel₀ (pow_ne_zero n hu₀.ne')
    | negSucc n =>
      have hz_eq : z = (u : A) ^ (n + 1) * a ^ m := by
        dsimp only [z]
        rw [Int.neg_negSucc, zpow_natCast, Units.val_pow_eq_pow_val]
      rw [hz_eq]
      have hpow_lt' : ‖a‖ ^ m < (‖(u : A)‖ ^ (n + 1))⁻¹ := by
        simpa [zpow_negSucc] using hpow_lt
      calc ‖(u : A) ^ (n + 1) * a ^ m‖
          ≤ ‖(u : A) ^ (n + 1)‖ * ‖a ^ m‖ := norm_mul_le _ _
        _ ≤ ‖(u : A)‖ ^ (n + 1) * ‖a‖ ^ m :=
            mul_le_mul (norm_pow_le' _ (Nat.succ_pos n)) (norm_pow_le' a hm)
              (norm_nonneg _) (pow_nonneg hu₀.le _)
        _ < ‖(u : A)‖ ^ (n + 1) * (‖(u : A)‖ ^ (n + 1))⁻¹ :=
            mul_lt_mul_of_pos_left hpow_lt' (pow_pos hu₀ (n + 1))
        _ = 1 := mul_inv_cancel₀ (pow_ne_zero (n + 1) hu₀.ne')
  have hz_pb : z ∈ powerBoundedSubring A :=
    mem_powerBoundedSubring.mpr (IsPowerBounded.of_norm_le_one hz_norm)
  have hz_w_le1 : w z ≤ 1 := by
    have hvle := ((mem_spa_iff (powerBoundedSubring A) _).mp
      (spaMaximalGen (le_refl (powerBoundedSubring A)) x).1.2).2 z hz_pb
    rw [← toValuationSpectrum_spaNormalizedSeminorm (le_refl _) hpu hu₀ hu₁ x,
      BerkovichSeminorm.vle_toValuationSpectrum_iff, map_one] at hvle
    exact hvle
  have hw_u : w (u : A) = ‖(u : A)‖ :=
    spaNormalizedSeminorm_apply_pseudoUniformizer (le_refl _) hpu hu₀ hu₁ x
  have hw_z : 1 < w z := by
    dsimp only [z, w]
    rw [map_mul, map_pow, spaNormalizedSeminorm_apply_units_zpow (le_refl _) hpu hu₀ hu₁ x u (-k),
      hw_u]
    calc 1 = ‖(u : A)‖ ^ (-k) * ‖(u : A)‖ ^ k := by
          rw [← zpow_add₀ hu₀.ne', neg_add_cancel, zpow_zero]
      _ < ‖(u : A)‖ ^ (-k) * w a ^ m := mul_lt_mul_of_pos_left hw_pow (zpow_pos hu₀ (-k))
  exact hz_w_le1.not_gt hw_z

/-- Forward map `SpaSep (le_refl (powerBoundedSubring A)) → BerkovichSpectrum A` induced by
`(u, ‖u‖)`-normalization. -/
noncomputable def spaSepToBerkovichSpectrum {u : Aˣ}
    (hu₁ : ‖(u : A)‖ < 1) (hu_mul : ‖(u : A)‖ * ‖(↑u⁻¹ : A)‖ = 1) :
    have : IsTateRing A := isTateRing_of_mul_inv_norm_eq_one hu₁
    SpaSep (le_refl (powerBoundedSubring A)) → BerkovichSpectrum A :=
  have : IsTateRing A := isTateRing_of_mul_inv_norm_eq_one hu₁
  fun q ↦ ⟨spaSepToBerkovichSeminorm (le_refl (powerBoundedSubring A))
      (isPseudoUniformizer_of_norm_lt_one hu₁)
      (norm_pos_of_mul_inv_norm_eq_one hu_mul) hu₁ q,
    SpaSep.inductionOn q fun x ↦ by
      rw [spaSepToBerkovichSeminorm_toSpaSep]
      exact isBounded_spaNormalizedSeminorm_of_mul_inv_norm_eq_one hu₁ hu_mul x⟩

@[simp, grind =]
theorem toBerkovichSeminorm_spaSepToBerkovichSpectrum {u : Aˣ}
    (hu₁ : ‖(u : A)‖ < 1) (hu_mul : ‖(u : A)‖ * ‖(↑u⁻¹ : A)‖ = 1) :
    have : IsTateRing A := isTateRing_of_mul_inv_norm_eq_one hu₁
    ∀ q : SpaSep (le_refl (powerBoundedSubring A)),
      (spaSepToBerkovichSpectrum hu₁ hu_mul q).toBerkovichSeminorm =
        spaSepToBerkovichSeminorm (le_refl (powerBoundedSubring A))
          (isPseudoUniformizer_of_norm_lt_one hu₁)
          (norm_pos_of_mul_inv_norm_eq_one hu_mul) hu₁ q :=
  have : IsTateRing A := isTateRing_of_mul_inv_norm_eq_one hu₁
  fun _ ↦ (rfl)

/-- Canonical map `BerkovichSpectrum A → SpaSep (le_refl (powerBoundedSubring A))` sending a
bounded Berkovich multiplicative seminorm `v` to the co-generization class of
`v.toBerkovichSeminorm.toValuationSpectrum`, requiring only `[IsTateRing A]` (with no chosen
unit). -/
noncomputable def berkovichSpectrumToSpaSep [IsTateRing A] (v : BerkovichSpectrum A) :
    SpaSep (le_refl (powerBoundedSubring A)) :=
  toSpaSep (le_refl (powerBoundedSubring A))
    (berkovichSpectrumToSpaRankLeOne
      (IsTateRing.exists_isPseudoUniformizer (A := A)).choose_spec v :
      spa (powerBoundedSubring A))

/-- Explicit `toSpaSep` formula for `berkovichSpectrumToSpaSep` using any pseudouniformizer `ϖ`. -/
theorem berkovichSpectrumToSpaSep_def [IsTateRing A] {ϖ : A}
    (hϖ : IsPseudoUniformizer ϖ) (v : BerkovichSpectrum A) :
    berkovichSpectrumToSpaSep v =
      toSpaSep (le_refl (powerBoundedSubring A))
        ⟨v.toBerkovichSeminorm.toValuationSpectrum,
          toValuationSpectrum_mem_spa_powerBoundedSubring hϖ v⟩ :=
  (rfl)

/-- **Homeomorphism `Spa(A, A°)ₛₑₚ ≃ₜ BerkovichSpectrum A`**: for any ultrametric commutative
seminormed ring `A` admitting a unit `u : Aˣ` with `‖(u : A)‖ < 1` and
`‖(u : A)‖ * ‖(↑u⁻¹ : A)‖ = 1`, `(u, ‖u‖)`-normalization identifies the maximal-point Hausdorff
quotient `SpaSep (le_refl (powerBoundedSubring A))` homeomorphically with the bounded Berkovich
spectrum `BerkovichSpectrum A`. -/
noncomputable def spaSepHomeomorphBerkovichSpectrum {u : Aˣ}
    (hu₁ : ‖(u : A)‖ < 1) (hu_mul : ‖(u : A)‖ * ‖(↑u⁻¹ : A)‖ = 1) :
    have : IsTateRing A := isTateRing_of_mul_inv_norm_eq_one hu₁
    SpaSep (le_refl (powerBoundedSubring A)) ≃ₜ BerkovichSpectrum A := by
  have : IsTateRing A := isTateRing_of_mul_inv_norm_eq_one hu₁
  have hpu : IsPseudoUniformizer (u : A) := isPseudoUniformizer_of_norm_lt_one hu₁
  have hu₀ : 0 < ‖(u : A)‖ := norm_pos_of_mul_inv_norm_eq_one hu_mul
  have hleft : Function.LeftInverse berkovichSpectrumToSpaSep
      (spaSepToBerkovichSpectrum hu₁ hu_mul) := by
    intro q
    induction q using SpaSep.inductionOn with | h x =>
    rw [berkovichSpectrumToSpaSep_def hpu]
    refine (toSpaSep_eq_iff (le_refl _)).mpr ?_
    let w := (spaSepToBerkovichSpectrum hu₁ hu_mul (toSpaSep (le_refl _) x)).toBerkovichSeminorm
    have hspv : w.toValuationSpectrum =
        ((spaMaximalGen (le_refl (powerBoundedSubring A)) x :
          spa (powerBoundedSubring A)) : Spv A) := by
      dsimp only [w]
      rw [toBerkovichSeminorm_spaSepToBerkovichSpectrum, spaSepToBerkovichSeminorm_toSpaSep,
        toValuationSpectrum_spaNormalizedSeminorm]
    have hpt : (⟨w.toValuationSpectrum,
        toValuationSpectrum_mem_spa_powerBoundedSubring hpu _⟩ : spa (powerBoundedSubring A)) =
        (spaMaximalGen (le_refl (powerBoundedSubring A)) x : spa (powerBoundedSubring A)) :=
      Subtype.ext hspv
    rw [hpt, spaMaximalGen_idem]
  have hright : Function.RightInverse berkovichSpectrumToSpaSep
      (spaSepToBerkovichSpectrum hu₁ hu_mul) := by
    intro v
    apply BerkovichSpectrum.isClosedEmbedding_toBerkovichSeminorm.injective
    rw [toBerkovichSeminorm_spaSepToBerkovichSpectrum, berkovichSpectrumToSpaSep_def hpu,
      spaSepToBerkovichSeminorm_toSpaSep]
    symm
    refine eq_spaNormalizedSeminorm_of_toValuationSpectrum_eq (le_refl _) hpu hu₀ hu₁ ?_
      (berkovichSpectrum_apply_unit_of_mul_inv_norm_eq_one hu_mul v)
    have hcoe := spaMaximalGen_coe (le_refl (powerBoundedSubring A))
      (berkovichSpectrumToSpaRankLeOne hpu v)
    exact (congrArg (fun y : spaRankLeOne (powerBoundedSubring A) ↦
      ((y : spa (powerBoundedSubring A)) : Spv A)) hcoe).symm
  have hcont : Continuous (spaSepToBerkovichSpectrum hu₁ hu_mul) :=
    BerkovichSpectrum.isClosedEmbedding_toBerkovichSeminorm.isInducing.continuous_iff.mpr <| by
      have heq : BerkovichSpectrum.toBerkovichSeminorm ∘ spaSepToBerkovichSpectrum hu₁ hu_mul =
          spaSepToBerkovichSeminorm (le_refl (powerBoundedSubring A)) hpu hu₀ hu₁ :=
        funext (toBerkovichSeminorm_spaSepToBerkovichSpectrum hu₁ hu_mul)
      rw [heq]
      exact continuous_spaSepToBerkovichSeminorm (le_refl _) hpu hu₀ hu₁
  exact hcont.homeoOfEquivCompactToT2
    (f := ⟨spaSepToBerkovichSpectrum hu₁ hu_mul, berkovichSpectrumToSpaSep, hleft, hright⟩)

@[simp, grind =]
theorem spaSepHomeomorphBerkovichSpectrum_apply {u : Aˣ}
    (hu₁ : ‖(u : A)‖ < 1) (hu_mul : ‖(u : A)‖ * ‖(↑u⁻¹ : A)‖ = 1) :
    have : IsTateRing A := isTateRing_of_mul_inv_norm_eq_one hu₁
    ∀ q : SpaSep (le_refl (powerBoundedSubring A)),
      spaSepHomeomorphBerkovichSpectrum hu₁ hu_mul q = spaSepToBerkovichSpectrum hu₁ hu_mul q :=
  fun _ ↦ rfl

/-- The inverse of `spaSepHomeomorphBerkovichSpectrum hu₁ hu_mul` equals
`berkovichSpectrumToSpaSep`, which makes no reference to `u`. -/
@[simp, grind =]
theorem spaSepHomeomorphBerkovichSpectrum_symm_eq {u : Aˣ}
    (hu₁ : ‖(u : A)‖ < 1) (hu_mul : ‖(u : A)‖ * ‖(↑u⁻¹ : A)‖ = 1) :
    have : IsTateRing A := isTateRing_of_mul_inv_norm_eq_one hu₁
    ∀ v : BerkovichSpectrum A,
      (spaSepHomeomorphBerkovichSpectrum hu₁ hu_mul).symm v = berkovichSpectrumToSpaSep v :=
  fun _ ↦ rfl

/-- `spaSepHomeomorphBerkovichSpectrum` is independent of the choice of multiplicative
pseudouniformizer `u : Aˣ`. -/
theorem spaSepHomeomorphBerkovichSpectrum_indep {u₁ u₂ : Aˣ}
    (hu₁_lt : ‖(u₁ : A)‖ < 1) (hu₁_mul : ‖(u₁ : A)‖ * ‖(↑u₁⁻¹ : A)‖ = 1)
    (hu₂_lt : ‖(u₂ : A)‖ < 1) (hu₂_mul : ‖(u₂ : A)‖ * ‖(↑u₂⁻¹ : A)‖ = 1) :
    have : IsTateRing A := isTateRing_of_mul_inv_norm_eq_one hu₁_lt
    spaSepHomeomorphBerkovichSpectrum hu₁_lt hu₁_mul =
      spaSepHomeomorphBerkovichSpectrum hu₂_lt hu₂_mul := by
  have : IsTateRing A := isTateRing_of_mul_inv_norm_eq_one hu₁_lt
  exact Homeomorph.symm_bijective.injective (Homeomorph.ext fun _ ↦ rfl)

end UnitPseudoUniformizer

section NormedAlgebraSpecialization

/-- Over a nontrivially normed field `K`, every nontrivial ultrametric commutative seminormed
`K`-algebra `A` with `‖(1 : A)‖ = 1` satisfies
`SpaSep (le_refl (powerBoundedSubring A)) ≃ₜ BerkovichSpectrum A`. -/
noncomputable def spaSepHomeomorphBerkovichSpectrumOfNormedAlgebra
    (K : Type*) [NontriviallyNormedField K]
    (A : Type u) [SeminormedCommRing A] [IsUltrametricDist A] [NormedAlgebra K A] [NormOneClass A] :
    have : IsTateRing A := IsTateRing.of_normedAlgebra K A
    SpaSep (le_refl (powerBoundedSubring A)) ≃ₜ BerkovichSpectrum A := by
  have : IsTateRing A := IsTateRing.of_normedAlgebra K A
  have hc_ex : ∃ c : K, 0 < ‖c‖ ∧ ‖c‖ < 1 := NormedField.exists_norm_lt_one K
  let c : K := hc_ex.choose
  have hc₀ : 0 < ‖c‖ := hc_ex.choose_spec.1
  have hc₁ : ‖c‖ < 1 := hc_ex.choose_spec.2
  let u_K : Kˣ := Units.mk0 c (norm_pos_iff.mp hc₀)
  let u : Aˣ := Units.map (algebraMap K A).toMonoidHom u_K
  have hu_norm : ‖(u : A)‖ = ‖c‖ := by
    change ‖algebraMap K A c‖ = ‖c‖
    rw [Algebra.algebraMap_eq_smul_one, norm_smul, norm_one, mul_one]
  have hu_inv_norm : ‖(↑u⁻¹ : A)‖ = ‖c⁻¹‖ := by
    change ‖algebraMap K A c⁻¹‖ = ‖c⁻¹‖
    rw [Algebra.algebraMap_eq_smul_one, norm_smul, norm_one, mul_one]
  have hu₁ : ‖(u : A)‖ < 1 := hu_norm.trans_lt hc₁
  have hu_mul : ‖(u : A)‖ * ‖(↑u⁻¹ : A)‖ = 1 := by
    rw [hu_norm, hu_inv_norm, norm_inv, mul_inv_cancel₀ hc₀.ne']
  exact spaSepHomeomorphBerkovichSpectrum hu₁ hu_mul

/-- The inverse of `spaSepHomeomorphBerkovichSpectrumOfNormedAlgebra K A` equals
`berkovichSpectrumToSpaSep`. -/
@[simp, grind =]
theorem spaSepHomeomorphBerkovichSpectrumOfNormedAlgebra_symm_apply
    (K : Type*) [NontriviallyNormedField K]
    (A : Type u) [SeminormedCommRing A] [IsUltrametricDist A] [NormedAlgebra K A] [NormOneClass A] :
    have : IsTateRing A := IsTateRing.of_normedAlgebra K A
    ∀ v : BerkovichSpectrum A,
      (spaSepHomeomorphBerkovichSpectrumOfNormedAlgebra K A).symm v =
        berkovichSpectrumToSpaSep v :=
  fun _ ↦ rfl

/-- `spaSepHomeomorphBerkovichSpectrumOfNormedAlgebra K A` agrees with
`spaSepHomeomorphBerkovichSpectrum hu₁ hu_mul` for any unit `u : Aˣ` satisfying `‖(u : A)‖ < 1` and
`‖(u : A)‖ * ‖(↑u⁻¹ : A)‖ = 1`. -/
theorem spaSepHomeomorphBerkovichSpectrumOfNormedAlgebra_eq
    (K : Type*) [NontriviallyNormedField K]
    (A : Type u) [SeminormedCommRing A] [IsUltrametricDist A] [NormedAlgebra K A] [NormOneClass A]
    {u : Aˣ} (hu₁ : ‖(u : A)‖ < 1) (hu_mul : ‖(u : A)‖ * ‖(↑u⁻¹ : A)‖ = 1) :
    have : IsTateRing A := IsTateRing.of_normedAlgebra K A
    spaSepHomeomorphBerkovichSpectrumOfNormedAlgebra K A =
      spaSepHomeomorphBerkovichSpectrum hu₁ hu_mul := by
  have : IsTateRing A := IsTateRing.of_normedAlgebra K A
  exact Homeomorph.symm_bijective.injective (Homeomorph.ext fun _ ↦ rfl)

/-- Concrete non-vacuity witness on `ℚ_[p]`: `Spa(ℚ_[p], ℚ_[p]°)ₛₑₚ` and `BerkovichSpectrum ℚ_[p]`
are both nonempty and canonically homeomorphic. -/
theorem nonempty_berkovichSpectrum_padic (p : ℕ) [Fact p.Prime] :
    Nonempty (SpaSep (le_refl (powerBoundedSubring ℚ_[p]))) ∧
      Nonempty (BerkovichSpectrum ℚ_[p]) :=
  ⟨⟨(spaSepHomeomorphBerkovichSpectrumOfNormedAlgebra ℚ_[p] ℚ_[p]).symm BerkovichSpectrum.ofNorm⟩,
    ⟨BerkovichSpectrum.ofNorm⟩⟩

end NormedAlgebraSpecialization

end BerkovichSpectrumComparison

end TauCeti.ValuationSpectrum
