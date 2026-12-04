module

public import PaperLib.Geometry.MeanCurvatureBernstein.FlatteningMap
import PaperLib.Geometry.MeasureTheory.ReducedBoundary.Equivariance
import Mathlib.MeasureTheory.Integral.IntervalIntegral.DerivIntegrable
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.Analysis.BoundedVariation.Hyperplane
import TauCeti.Geometry.Euclidean.Volume.Measure

/-!
# De Giorgi Tilt-Excess Caccioppoli Inequality

This module proves the reverse Poincaré (Caccioppoli) inequality controlling the tilt-excess of a
global perimeter minimizer in `ℝ^{n+1}` (`n ≥ 1`) by its `L²` height-excess:

- `exists_caccioppoli_tiltExcess`: for any center `x₀ ∈ perimeterSupport ⊤ s`, scale `r > 0`
  with `tiltExcess s x₀ (2 * r) (eLast n) ≤ e₁(n)`, and any height shift `c ∈ ℝ`,
  `tiltExcess s x₀ ((3 / 8) * r) (eLast n) ≤
    C(n) r^{-(n + 2)} ∫_{∂*s ∩ B(x₀, r)} ((z - x₀)_n - c)²`.
-/

public section

open Filter Function MeasureTheory Metric Module Set Topology TopologicalSpace TestFunction
open scoped ContDiff ENNReal NNReal RealInnerProductSpace symmDiff

namespace TauCeti

open PaperLib.Geometry.MeanCurvatureBernstein

section CaccioppoliInequality

private lemma eLast_last {n : ℕ} : (eLast n) (Fin.last n) = 1 := by
  rw [← inner_eLast_right, real_inner_self_eq_norm_sq, norm_eLast, one_pow]

private lemma mem_openCylinder_iff {n : ℕ} {ρ H : ℝ}
    {z : EuclideanSpace ℝ (Fin (n + 1))} :
    z ∈ openCylinder ρ H ↔ ‖projInit n z‖ < ρ ∧ |z (Fin.last n)| < H := by
  conv_lhs => rw [← graphSplitCLE_projInit_last z]
  rw [graphSplitCLE_mem_openCylinder_iff, mem_ball_zero_iff, mem_Ioo, abs_lt]

private lemma mem_openSlab_iff {n : ℕ} {ρ a b : ℝ}
    {z : EuclideanSpace ℝ (Fin (n + 1))} :
    z ∈ openSlab ρ a b ↔
      ‖projInit n z‖ < ρ ∧ a < z (Fin.last n) ∧ z (Fin.last n) < b := by
  conv_lhs => rw [← graphSplitCLE_projInit_last z]
  rw [graphSplitCLE_mem_openSlab_iff, mem_ball_zero_iff, mem_Ioo]

private lemma volume_ball_eq_ofReal_pow_mul {n : ℕ} (hn : 1 ≤ n) {ρ : ℝ} :
    volume (ball (0 : EuclideanSpace ℝ (Fin n)) ρ) =
      ENNReal.ofReal ρ ^ n * volume (ball (0 : EuclideanSpace ℝ (Fin n)) 1) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  rw [EuclideanSpace.volume_ball, EuclideanSpace.volume_ball]
  simp only [Fintype.card_fin, ENNReal.ofReal_one, one_pow, one_mul]

/-- Good cutting radius lemma for a single flattening parameter `σ ∈ (0, 1)`: compares `s`
against `(Hc ∩ B(c e_n, ρ)) ∪ (flattenMap σ c '' s \ B(c e_n, ρ))` inside
`openCylinder (3/4) (21/32)`. -/
private lemma caccioppoli_good_radius {n : ℕ} (hn : 1 ≤ n)
    {s : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    (hs : IsPerimeterMinimizerOn (⊤ : Opens _) s)
    {h : ℝ} (hh8 : h < 1 / 8)
    (hheight : ∀ z ∈ perimeterSupport (⊤ : Opens _) s ∩ ball 0 1, |z (Fin.last n)| ≤ h)
    (hslab12 : volume (s ∩ openSlab (n := n) (1 / 2) h (21 / 32)) = 0 ∧
      volume (openSlab (n := n) (1 / 2) (-(21 / 32)) (-h) \ s) = 0)
    {c σ : ℝ} (hc : |c| ≤ 1 / 8) (hσ0 : 0 < σ) (hσ1 : σ < 1) :
    let Ω : Opens (EuclideanSpace ℝ (Fin (n + 1))) :=
      ⟨openCylinder (3 / 4) (21 / 32), isOpen_openCylinder (3 / 4) (21 / 32)⟩
    ∃ ρ ∈ Ioo (7 / 16 : ℝ) (1 / 2),
      μHE[n] (reducedBoundary volume (⊤ : Opens _) s ∩ (Ω : Set _) ∩
          flattenMap σ c ⁻¹' closedBall (c • eLast n) ρ) ≤
        volume (ball (0 : EuclideanSpace ℝ (Fin n)) ρ) +
          (∫⁻ z in reducedBoundary volume (⊤ : Opens _) s ∩ (Ω : Set _),
            ENNReal.ofReal (2 * flattenGradBound ^ 2 * (z (Fin.last n) - c) ^ 2) ∂μHE[n]) +
          ENNReal.ofReal
            ((16 * volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 2)) / 2 + 1) *
              (1 - σ)) := by
  intro Ω
  have hΩ_sub : (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))) ⊆ ball 0 1 :=
    openCylinder_subset_ball zero_le_one (by norm_num)
  set K : Set (EuclideanSpace ℝ (Fin (n + 1))) :=
    graphSplitCLE n '' (closedBall (0 : EuclideanSpace ℝ (Fin n)) (11 / 16) ×ˢ
      Icc (-(5 / 8 : ℝ)) (5 / 8))
  have hK_cpt : IsCompact K :=
    ((isCompact_closedBall 0 (11 / 16)).prod isCompact_Icc).image (graphSplitCLE n).continuous
  have hK_sub : K ⊆ (Ω : Set _) := by
    rintro _ ⟨⟨x', t⟩, ⟨hx', ht⟩, rfl⟩
    refine graphSplitCLE_mem_openCylinder_iff.mpr ⟨?_, ?_⟩
    · rw [mem_ball_zero_iff]; rw [mem_closedBall_zero_iff] at hx'; linarith
    · exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  set zc : EuclideanSpace ℝ (Fin (n + 1)) := c • eLast n
  set Hc : Set (EuclideanSpace ℝ (Fin (n + 1))) := {z | ⟪z, eLast n⟫ < c}
  have hzc_inner : ⟪zc, eLast n⟫ = c := by
    rw [real_inner_smul_left, real_inner_self_eq_norm_sq, norm_eLast]; ring
  have hHc_nm : NullMeasurableSet Hc volume :=
    (measurableSet_lt (by fun_prop) measurable_const).nullMeasurableSet
  have hball_K {ρ : ℝ} (hρ : ρ ≤ 1 / 2) : ball zc ρ ⊆ K := by
    intro z hz
    rw [mem_ball, dist_eq_norm] at hz
    have hlt : ‖z - zc‖ < 1 / 2 := hz.trans_le hρ
    have hx' : ‖projInit n z‖ < 1 / 2 := by
      have h1 : projInit n (z - zc) = projInit n z := by simp [zc, projInit_eLast]
      rw [← h1]
      exact (norm_projInit_le _).trans_lt hlt
    have ht : |z (Fin.last n) - c| < 1 / 2 := by
      have hsq := norm_sq_eq_projInit_add_last (z - zc)
      have hlast : (z - zc) (Fin.last n) = z (Fin.last n) - c := by
        simp [zc, eLast_last]
      rw [hlast] at hsq
      have h1 : (z (Fin.last n) - c) ^ 2 < (1 / 2 : ℝ) ^ 2 := by
        nlinarith [sq_nonneg ‖projInit n (z - zc)‖, norm_nonneg (z - zc)]
      rw [← sq_abs] at h1
      nlinarith [abs_nonneg (z (Fin.last n) - c)]
    refine ⟨(projInit n z, z (Fin.last n)), ⟨?_, ?_⟩, graphSplitCLE_projInit_last z⟩
    · rw [mem_closedBall_zero_iff]; linarith
    · have h2 : |z (Fin.last n)| ≤ 5 / 8 := by
        have := abs_sub_abs_le_abs_sub (z (Fin.last n)) c
        linarith
      exact abs_le.mp h2
  have hs_nm : NullMeasurableSet s volume := by simpa using hs.1.nullMeasurableSet_inter
  have hR_Ω_fin :
      μHE[n] (reducedBoundary volume (⊤ : Opens _) s ∩ (Ω : Set _)) < (∞ : ℝ≥0∞) := by
    have hfd : finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) - 1 = n := by simp
    have hlt := euclideanHausdorffMeasure_reducedBoundary_inter_lt_top (Ω := (⊤ : Opens _)) s
      (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) (subset_univ _)
    rw [hfd] at hlt
    exact lt_of_le_of_lt
      (measure_mono (inter_subset_inter_right _ (hΩ_sub.trans ball_subset_closedBall))) hlt
  have hP_Ω_eq : perimeter volume Ω s =
      μHE[n] (reducedBoundary volume (⊤ : Opens _) s ∩ (Ω : Set _)) := by
    have hfd : finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) - 1 = n := by simp
    have hmap := congrArg (fun ν : Measure (EuclideanSpace ℝ (Fin (n + 1))) ↦ ν (Ω : Set _))
      (map_variationMeasure_eq_restrict_reducedBoundary (⊤ : Opens _) s)
    rw [Measure.map_apply measurable_subtype_coe Ω.isOpen.measurableSet,
      Measure.restrict_apply Ω.isOpen.measurableSet, inter_comm, hfd] at hmap
    rw [perimeter_def,
      ← variationMeasure_preimage_coe hs.1.locallyIntegrableOn
        (fun _ hL hLΩ ↦ hs.1.exists_opens_totalVariationOn_ne_top hL hLΩ) (subset_univ _),
      hmap]
  let Φ := flattenMap (n := n) σ c
  obtain ⟨Ψ, hleft, hright, hΨ⟩ := exists_inverse_flattenMap hσ0.le hσ1 c
  have hΦ_cd : ContDiff ℝ 2 Φ := contDiff_flattenMap σ c
  have hΦ_det : ∀ z, 0 < (fderiv ℝ Φ z).det := det_fderiv_flattenMap_pos hσ0.le hσ1 c
  have hΦs_nm : NullMeasurableSet (Φ '' s) volume :=
    nullMeasurableSet_image_of_diffeo hleft hright (hΦ_cd.of_le (by norm_num)) hΨ hs_nm
  -- Bound `volume.real ((Hc ∆ (Φ '' s)) ∩ ball zc (1/2)) ≤ vol(B'_{1/2}) * ((1 - σ) / 2)`.
  have hV_half : volume.real ((Hc ∆ (Φ '' s)) ∩ ball zc (1 / 2)) ≤
      volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 2)) * ((1 - σ) / 2) := by
    set N₁ := Φ '' (s ∩ openSlab (n := n) (1 / 2) h (21 / 32))
    set N₂ := Φ '' (openSlab (n := n) (1 / 2) (-(21 / 32)) (-h) \ s)
    set S := {y : EuclideanSpace ℝ (Fin (n + 1)) |
      ‖projInit n y‖ < 1 / 2 ∧ |y (Fin.last n) - c| ≤ (1 - σ) / 4}
    have hN₁ : volume N₁ = 0 :=
      volume_image_eq_zero_of_volume_eq_zero (hΦ_cd.of_le (by norm_num)) hleft.injective
        hslab12.1
    have hN₂ : volume N₂ = 0 :=
      volume_image_eq_zero_of_volume_eq_zero (hΦ_cd.of_le (by norm_num)) hleft.injective
        hslab12.2
    have hcov : (Hc ∆ (Φ '' s)) ∩ ball zc (1 / 2) ⊆ S ∪ N₁ ∪ N₂ := by
      intro y ⟨hsym, hyb⟩
      rw [mem_ball, dist_eq_norm] at hyb
      have hyx' : ‖projInit n y‖ < 1 / 2 := by
        have h1 : projInit n (y - zc) = projInit n y := by simp [zc, projInit_eLast]
        rw [← h1]; exact (norm_projInit_le _).trans_lt hyb
      have hylast : |y (Fin.last n) - c| < 1 / 2 := by
        have hsq := norm_sq_eq_projInit_add_last (y - zc)
        have hlast : (y - zc) (Fin.last n) = y (Fin.last n) - c := by
          simp [zc, eLast_last]
        rw [hlast] at hsq
        have h1 : (y (Fin.last n) - c) ^ 2 < (1 / 2 : ℝ) ^ 2 := by
          nlinarith [sq_nonneg ‖projInit n (y - zc)‖, norm_nonneg (y - zc)]
        rw [← sq_abs] at h1
        nlinarith [abs_nonneg (y (Fin.last n) - c)]
      rcases le_or_gt |y (Fin.last n) - c| ((1 - σ) / 4) with hle | hgt
      · exact Or.inl (Or.inl ⟨hyx', hle⟩)
      · set z := Ψ y
        have hΦz : flattenMap σ c z = y := hright y
        have hzx' : ‖projInit n z‖ < 1 / 2 := by
          have : projInit n y = projInit n z := by
            rw [← hΦz]; exact projInit_flattenMap σ c z
          rwa [← this]
        rw [lt_abs] at hgt
        rcases hgt with hpos | hneg
        · have hz_bds := flattenMap_last_pos_preimage hσ0.le hσ1 hzx'.le
            (hΦz.symm ▸ hpos) (hΦz.symm ▸ (abs_lt.mp hylast).2)
          have hz_slab : z ∈ openSlab (n := n) (1 / 2) h (21 / 32) :=
            mem_openSlab_iff.mpr ⟨hzx', by linarith [(abs_le.mp hc).1, hz_bds.1],
              by linarith [(abs_le.mp hc).2, hz_bds.2]⟩
          have hynHc : y ∉ Hc := by
            simp only [Hc, mem_ofPred_eq, inner_eLast_right, not_lt]
            linarith
          have hyΦs : y ∈ Φ '' s := by
            rcases hsym with ⟨h1, _⟩ | ⟨h1, _⟩
            · exact absurd h1 hynHc
            · exact h1
          obtain ⟨z', hz's, hΦz'⟩ := hyΦs
          have hzz' : z = z' := hleft.injective (hΦz.trans hΦz'.symm)
          exact Or.inl (Or.inr ⟨z, ⟨hzz' ▸ hz's, hz_slab⟩, hΦz⟩)
        · have hz_bds := flattenMap_last_neg_preimage hσ0.le hσ1 hzx'.le
            (hΦz.symm ▸ (abs_lt.mp hylast).1) (by rw [hΦz]; linarith)
          have hz_slab : z ∈ openSlab (n := n) (1 / 2) (-(21 / 32)) (-h) :=
            mem_openSlab_iff.mpr ⟨hzx', by linarith [(abs_le.mp hc).1, hz_bds.1],
              by linarith [(abs_le.mp hc).2, hz_bds.2]⟩
          have hyHc : y ∈ Hc := by
            simp only [Hc, mem_ofPred_eq, inner_eLast_right]
            linarith
          have hynΦs : y ∉ Φ '' s := by
            rcases hsym with ⟨_, h2⟩ | ⟨_, h2⟩
            · exact h2
            · exact absurd hyHc h2
          have hzns : z ∉ s := fun hzs ↦ hynΦs ⟨z, hzs, hΦz⟩
          exact Or.inr ⟨z, ⟨hz_slab, hzns⟩, hΦz⟩
    have hvol_S : volume S =
        volume (ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 2)) *
          ENNReal.ofReal ((1 - σ) / 2) := by
      have hpre : graphSplitCLE n ⁻¹' S =
          ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 2) ×ˢ
            Icc (c - (1 - σ) / 4) (c + (1 - σ) / 4) := by
        ext ⟨x', t⟩
        simp only [S, mem_preimage, mem_ofPred_eq, projInit_graphSplitCLE, graphSplitCLE_last,
          mem_prod, mem_ball_zero_iff, mem_Icc, abs_le]
        constructor <;> intro ⟨h1, h2⟩ <;> exact ⟨h1, by linarith, by linarith⟩
      rw [← (measurePreserving_graphSplitCLE n).measure_preimage_emb
          (graphSplitCLE n).toHomeomorph.measurableEmbedding,
        hpre, Measure.prod_prod, Real.volume_Icc]
      congr 2; ring
    have hvol_le : volume ((Hc ∆ (Φ '' s)) ∩ ball zc (1 / 2)) ≤
        volume (ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 2)) *
          ENNReal.ofReal ((1 - σ) / 2) := by
      calc volume ((Hc ∆ (Φ '' s)) ∩ ball zc (1 / 2))
          ≤ volume (S ∪ N₁) + volume N₂ :=
            (measure_mono hcov).trans (measure_union_le _ _)
        _ ≤ (volume S + volume N₁) + volume N₂ := add_le_add (measure_union_le _ _) le_rfl
        _ = volume (ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 2)) *
              ENNReal.ofReal ((1 - σ) / 2) := by
            rw [hvol_S, hN₁, hN₂, add_zero, add_zero]
    have hreal := ENNReal.toReal_mono
      (ENNReal.mul_ne_top measure_ball_lt_top.ne ENNReal.ofReal_ne_top) hvol_le
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by linarith)] at hreal
  -- Pick a good radius `ρ ∈ Ioo (7/16) (1/2)` via `ae_perimeter_union_sdiff_ball_le` and MVT.
  let V : ℝ → ℝ := fun ρ ↦ volume.real ((Hc ∆ (Φ '' s)) ∩ ball zc ρ)
  have hV_mono : Monotone V := fun r₁ r₂ hr ↦
    ENNReal.toReal_mono
      ((measure_mono inter_subset_right).trans_lt measure_ball_lt_top).ne
      (measure_mono (inter_subset_inter_right _ (ball_subset_ball hr)))
  have hV_int_le : ∫ ρ in Ioo (7 / 16 : ℝ) (1 / 2), deriv V ρ ≤ V (1 / 2) := by
    rw [← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (by norm_num : (7 / 16 : ℝ) ≤ 1 / 2)]
    have hmem :=
      (hV_mono.monotoneOn (uIcc (7 / 16 : ℝ) (1 / 2))).intervalIntegral_deriv_mem_uIcc
    rw [uIcc_of_le (sub_nonneg.mpr (hV_mono (by norm_num : (7 / 16 : ℝ) ≤ 1 / 2)))] at hmem
    have hV7_nn : 0 ≤ V (7 / 16) := ENNReal.toReal_nonneg
    linarith [hmem.2]
  set M := (16 * volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 2)) / 2 + 1) * (1 - σ)
  have hcut_ae := ae_perimeter_union_sdiff_ball_le (μ := volume) (Ω := Ω) hΦs_nm hHc_nm zc
  have hex_ρ : ∃ ρ ∈ Ioo (7 / 16 : ℝ) (1 / 2),
      (perimeter volume Ω ((Hc ∩ ball zc ρ) ∪ (Φ '' s \ ball zc ρ)) ≤
        perimeter volume ⟨ball zc ρ, isOpen_ball⟩ Hc +
          perimeter volume ⟨(Ω : Set _) \ closedBall zc ρ,
            Ω.isOpen.sdiff isClosed_closedBall⟩ (Φ '' s) +
          ENNReal.ofReal (deriv V ρ)) ∧
      deriv V ρ ≤ M := by
    by_contra hnot
    push Not at hnot
    have hae_gt : ∀ᵐ ρ ∂volume.restrict (Ioo (7 / 16 : ℝ) (1 / 2)), M < deriv V ρ := by
      rw [ae_restrict_iff' measurableSet_Ioo]
      filter_upwards [hcut_ae] with ρ hcut hρ_mem
      exact hnot ρ hρ_mem (hcut (by linarith [hρ_mem.1]))
    have hint_V : IntegrableOn (deriv V) (Ioo (7 / 16 : ℝ) (1 / 2)) volume := by
      rw [← integrableOn_Ioc_iff_integrableOn_Ioo]
      exact (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)).mp
        (hV_mono.monotoneOn _).intervalIntegrable_deriv
    have hvol_Ioo : volume (Ioo (7 / 16 : ℝ) (1 / 2)) = ENNReal.ofReal (1 / 16) := by
      rw [Real.volume_Ioo]; norm_num
    have hge : M * (1 / 16) ≤ ∫ ρ in Ioo (7 / 16 : ℝ) (1 / 2), deriv V ρ := by
      calc M * (1 / 16)
          = ∫ _ in Ioo (7 / 16 : ℝ) (1 / 2), M := by
            rw [setIntegral_const, smul_eq_mul, measureReal_def, hvol_Ioo,
              ENNReal.toReal_ofReal (by norm_num), mul_comm]
        _ ≤ ∫ ρ in Ioo (7 / 16 : ℝ) (1 / 2), deriv V ρ :=
            integral_mono_ae
              (integrableOn_const (by rw [hvol_Ioo]; exact ENNReal.ofReal_ne_top))
              hint_V (hae_gt.mono fun _ h ↦ h.le)
    have hlt_M : V (1 / 2) < M * (1 / 16) := by
      dsimp only [M]
      have : V (1 / 2) ≤
          volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 2)) * ((1 - σ) / 2) := hV_half
      linarith
    linarith
  obtain ⟨ρ, hρ_mem, hcut, hderiv_le⟩ := hex_ρ
  refine ⟨ρ, hρ_mem, ?_⟩
  set w : Set (EuclideanSpace ℝ (Fin (n + 1))) := (Hc ∩ ball zc ρ) ∪ (Φ '' s \ ball zc ρ)
  have hw_nm : NullMeasurableSet w volume :=
    (hHc_nm.inter isOpen_ball.measurableSet.nullMeasurableSet).union
      (hΦs_nm.diff isOpen_ball.measurableSet.nullMeasurableSet)
  have hdiff0 : volume ((s ∆ w) ∩
      (((⊤ : Opens (EuclideanSpace ℝ (Fin (n + 1)))) : Set _) \ K)) = 0 := by
    have hempty_diff : (s ∆ w) ∩
        (((⊤ : Opens (EuclideanSpace ℝ (Fin (n + 1)))) : Set _) \ K) = ∅ := by
      ext z
      simp only [mem_inter_iff, mem_symmDiff, Opens.coe_top, Set.mem_sdiff, mem_univ, true_and,
        mem_empty_iff_false, iff_false]
      rintro ⟨hsym, hzK⟩
      have hznb : z ∉ ball zc ρ := fun hb ↦ hzK (hball_K hρ_mem.2.le hb)
      have hfix : Φ z = z := flattenMap_eq_id_of_notMem σ hc hzK
      have hz_iff : z ∈ w ↔ z ∈ s := by
        simp only [w, mem_union, mem_inter_iff, Set.mem_sdiff, hznb, and_false, false_or,
          not_false_eq_true, and_true]
        exact ⟨fun ⟨x, hxs, hΦx⟩ ↦ (hleft.injective (hΦx.trans hfix.symm)) ▸ hxs,
          fun hzs ↦ ⟨z, hzs, hfix⟩⟩
      rcases hsym with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact h2 (hz_iff.mpr h1)
      · exact h2 (hz_iff.mp h1)
    rw [hempty_diff, measure_empty]
  have hmin_Ω : perimeter volume Ω s ≤ perimeter volume Ω w :=
    hs.2 w K hw_nm hK_cpt (subset_univ _) hdiff0 Ω hK_sub (subset_univ _)
  -- Term 1: perimeter of `Hc` in `ball zc ρ` equals `volume (ball 0 ρ)`.
  have hterm1 : perimeter volume ⟨ball zc ρ, isOpen_ball⟩ Hc =
      volume (ball (0 : EuclideanSpace ℝ (Fin n)) ρ) := by
    have hρ_pos : 0 < ρ := by linarith [hρ_mem.1]
    have h1 := perimeter_ball_setOf_inner_lt (norm_eLast n) zc hρ_pos
    rw [hzc_inner] at h1
    have hdim : finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) - 1 = n := by simp
    let e : EuclideanSpace ℝ (Fin (finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) - 1)) ≃ₗᵢ[ℝ]
        EuclideanSpace ℝ (Fin n) :=
      LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (finCongr hdim)
    have hvol1 :
        volume (ball (0 : EuclideanSpace ℝ (Fin (finrank ℝ
            (EuclideanSpace ℝ (Fin (n + 1))) - 1))) 1) =
          volume (ball (0 : EuclideanSpace ℝ (Fin n)) 1) := by
      rw [← e.measurePreserving.measure_preimage_emb e.toHomeomorph.measurableEmbedding]
      congr 1; ext x; simp
    rw [h1, hvol1, hdim, ← volume_ball_eq_ofReal_pow_mul hn]
  -- Term 2: diffeomorphism cofactor bound on `Ω \ closedBall zc ρ`.
  set Uout : Opens (EuclideanSpace ℝ (Fin (n + 1))) :=
    ⟨(Ω : Set _) \ closedBall zc ρ, Ω.isOpen.sdiff isClosed_closedBall⟩
  have hpre_Ω : Φ ⁻¹' (Ω : Set _) = (Ω : Set _) := by
    ext z
    constructor
    · intro hΦz
      by_cases hzK : z ∈ K
      · exact hK_sub hzK
      · have hfix : Φ z = z := flattenMap_eq_id_of_notMem σ hc hzK
        rwa [mem_preimage, hfix] at hΦz
    · intro hzΩ
      by_cases hzK : z ∈ K
      · by_cases hΦK : Φ z ∈ K
        · exact hK_sub hΦK
        · exfalso
          have h1 : Φ (Φ z) = Φ z := flattenMap_eq_id_of_notMem σ hc hΦK
          exact hΦK ((hleft.injective h1).symm ▸ hzK)
      · have hfix : Φ z = z := flattenMap_eq_id_of_notMem σ hc hzK
        rw [mem_preimage, hfix]; exact hzΩ
  have hpre_Uout : Φ ⁻¹' (Uout : Set _) = (Ω : Set _) \ Φ ⁻¹' closedBall zc ρ := by
    change Φ ⁻¹' ((Ω : Set _) \ closedBall zc ρ) = _
    rw [preimage_sdiff, hpre_Ω]
  have hterm2_raw := hs.1.perimeter_image_le_lintegral_cofactor_preimage
    hleft hright hΦ_cd hΨ hΦ_det Uout
  have hfd : finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) - 1 = n := by simp
  rw [hfd, hpre_Uout] at hterm2_raw
  have hterm2 : perimeter volume Uout (Φ '' s) ≤
      μHE[n] (reducedBoundary volume (⊤ : Opens _) s ∩
          ((Ω : Set _) \ Φ ⁻¹' closedBall zc ρ)) +
        ∫⁻ z in reducedBoundary volume (⊤ : Opens _) s ∩ (Ω : Set _),
          ENNReal.ofReal (2 * flattenGradBound ^ 2 * (z (Fin.last n) - c) ^ 2) ∂μHE[n] := by
    set A := reducedBoundary volume (⊤ : Opens _) s ∩
      ((Ω : Set _) \ Φ ⁻¹' closedBall zc ρ)
    have hA_meas : MeasurableSet A :=
      measurableSet_reducedBoundary_measurability.inter
        (Ω.isOpen.measurableSet.diff
          (isClosed_closedBall.preimage hΦ_cd.continuous).measurableSet)
    have hA_sub : A ⊆ reducedBoundary volume (⊤ : Opens _) s ∩ (Ω : Set _) :=
      inter_subset_inter_right _ sdiff_subset
    refine hterm2_raw.trans ?_
    have hpt : ∀ z ∈ A,
        ‖(fderiv ℝ Φ z).det •
          (Ring.inverse (fderiv ℝ Φ z)).adjoint
            (outerNormal volume (⊤ : Opens _) s z)‖ₑ ≤
        1 + ENNReal.ofReal (2 * flattenGradBound ^ 2 * (z (Fin.last n) - c) ^ 2) := by
      intro z hz
      have hzn : |z (Fin.last n)| ≤ h :=
        hheight z ⟨reducedBoundary_subset_perimeterSupport hz.1, hΩ_sub hz.2.1⟩
      have hzc_lt : |z (Fin.last n) - c| < 1 / 4 := by
        have := abs_sub (z (Fin.last n)) c
        linarith
      have hbd := norm_cofactor_flattenMap_le hσ0.le hσ1 hzc_lt (norm_outerNormal hz.1)
      rw [← ofReal_norm, ← ENNReal.ofReal_one,
        ← ENNReal.ofReal_add zero_le_one (by positivity)]
      exact ENNReal.ofReal_le_ofReal hbd
    calc ∫⁻ z in A, ‖(fderiv ℝ Φ z).det •
            (Ring.inverse (fderiv ℝ Φ z)).adjoint
              (outerNormal volume (⊤ : Opens _) s z)‖ₑ ∂μHE[n]
        ≤ ∫⁻ z in A,
            (1 + ENNReal.ofReal (2 * flattenGradBound ^ 2 * (z (Fin.last n) - c) ^ 2))
            ∂μHE[n] := setLIntegral_mono' hA_meas hpt
      _ = (∫⁻ _ in A, (1 : ℝ≥0∞) ∂μHE[n]) +
            ∫⁻ z in A,
              ENNReal.ofReal
                (2 * flattenGradBound ^ 2 * (z (Fin.last n) - c) ^ 2) ∂μHE[n] := by
          refine lintegral_add_left measurable_const _
      _ ≤ μHE[n] A +
            ∫⁻ z in reducedBoundary volume (⊤ : Opens _) s ∩ (Ω : Set _),
              ENNReal.ofReal
                (2 * flattenGradBound ^ 2 * (z (Fin.last n) - c) ^ 2) ∂μHE[n] := by
          rw [setLIntegral_one]
          exact add_le_add le_rfl (lintegral_mono_set hA_sub)
  -- Split LHS `μHE[n] (∂*s ∩ Ω)` and cancel the outer part.
  set B := Φ ⁻¹' closedBall zc ρ
  have hB_meas : MeasurableSet B := (isClosed_closedBall.preimage hΦ_cd.continuous).measurableSet
  have hsplit : μHE[n] (reducedBoundary volume (⊤ : Opens _) s ∩ (Ω : Set _)) =
      μHE[n] (reducedBoundary volume (⊤ : Opens _) s ∩ (Ω : Set _) ∩ B) +
        μHE[n] (reducedBoundary volume (⊤ : Opens _) s ∩ ((Ω : Set _) \ B)) := by
    have h1 := measure_inter_add_sdiff (reducedBoundary volume (⊤ : Opens _) s ∩ (Ω : Set _))
      hB_meas (μ := μHE[n])
    have heq : (reducedBoundary volume (⊤ : Opens _) s ∩ (Ω : Set _)) \ B =
        reducedBoundary volume (⊤ : Opens _) s ∩ ((Ω : Set _) \ B) := by
      ext z; simp [and_assoc]
    rw [heq] at h1
    exact h1.symm
  have houter_fin :
      μHE[n] (reducedBoundary volume (⊤ : Opens _) s ∩ ((Ω : Set _) \ B)) ≠
        (∞ : ℝ≥0∞) :=
    (lt_of_le_of_lt (measure_mono (inter_subset_inter_right _ sdiff_subset)) hR_Ω_fin).ne
  have hcomb : μHE[n] (reducedBoundary volume (⊤ : Opens _) s ∩ (Ω : Set _) ∩ B) +
        μHE[n] (reducedBoundary volume (⊤ : Opens _) s ∩ ((Ω : Set _) \ B)) ≤
      (volume (ball (0 : EuclideanSpace ℝ (Fin n)) ρ) +
        (∫⁻ z in reducedBoundary volume (⊤ : Opens _) s ∩ (Ω : Set _),
          ENNReal.ofReal (2 * flattenGradBound ^ 2 * (z (Fin.last n) - c) ^ 2) ∂μHE[n]) +
        ENNReal.ofReal M) +
      μHE[n] (reducedBoundary volume (⊤ : Opens _) s ∩ ((Ω : Set _) \ B)) := by
    have hchain : perimeter volume Ω s ≤
        volume (ball (0 : EuclideanSpace ℝ (Fin n)) ρ) +
          (μHE[n] (reducedBoundary volume (⊤ : Opens _) s ∩ ((Ω : Set _) \ B)) +
            ∫⁻ z in reducedBoundary volume (⊤ : Opens _) s ∩ (Ω : Set _),
              ENNReal.ofReal (2 * flattenGradBound ^ 2 * (z (Fin.last n) - c) ^ 2) ∂μHE[n]) +
          ENNReal.ofReal M := by
      calc perimeter volume Ω s
          ≤ perimeter volume Ω w := hmin_Ω
        _ ≤ perimeter volume ⟨ball zc ρ, isOpen_ball⟩ Hc +
              perimeter volume Uout (Φ '' s) + ENNReal.ofReal (deriv V ρ) := hcut
        _ ≤ volume (ball (0 : EuclideanSpace ℝ (Fin n)) ρ) +
              (μHE[n] (reducedBoundary volume (⊤ : Opens _) s ∩ ((Ω : Set _) \ B)) +
                ∫⁻ z in reducedBoundary volume (⊤ : Opens _) s ∩ (Ω : Set _),
                  ENNReal.ofReal (2 * flattenGradBound ^ 2 * (z (Fin.last n) - c) ^ 2)
                  ∂μHE[n]) +
              ENNReal.ofReal M := by
            rw [hterm1]
            exact add_le_add (add_le_add le_rfl hterm2) (ENNReal.ofReal_le_ofReal hderiv_le)
    rw [hP_Ω_eq, hsplit] at hchain
    refine hchain.trans_eq ?_
    ac_rfl
  exact (ENNReal.add_le_add_iff_right houter_fin).mp hcomb

/-- Unit-ball Caccioppoli inequality for height shifts `|c| ≤ 1/8`. -/
private lemma caccioppoli_unit_ball_of_abs_le {n : ℕ} (hn : 1 ≤ n)
    {s : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    (hs : IsPerimeterMinimizerOn (⊤ : Opens _) s)
    {h : ℝ} (hh0 : 0 ≤ h) (hh8 : h < 1 / 8)
    (hheight : ∀ z ∈ perimeterSupport (⊤ : Opens _) s ∩ ball 0 1, |z (Fin.last n)| ≤ h)
    (hslab : ∀ {ρ H : ℝ}, 0 < ρ → h < H → ρ ^ 2 + H ^ 2 ≤ 1 →
      volume (s ∩ openSlab (n := n) ρ h H) = 0 ∧
        volume (openSlab (n := n) ρ (-H) (-h) \ s) = 0)
    {c : ℝ} (hc : |c| ≤ 1 / 8) :
    ∫ z in reducedBoundary volume (⊤ : Opens _) s ∩ ball 0 (3 / 8),
        (1 - ⟪outerNormal volume (⊤ : Opens _) s z, eLast n⟫) ∂μHE[n] ≤
      2 * flattenGradBound ^ 2 *
        ∫ z in reducedBoundary volume (⊤ : Opens _) s ∩ ball 0 1,
          (z (Fin.last n) - c) ^ 2 ∂μHE[n] := by
  set Ω : Opens (EuclideanSpace ℝ (Fin (n + 1))) :=
    ⟨openCylinder (3 / 4) (21 / 32), isOpen_openCylinder (3 / 4) (21 / 32)⟩
  have hΩ_sub : (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))) ⊆ ball 0 1 :=
    openCylinder_subset_ball zero_le_one (by norm_num)
  set zc : EuclideanSpace ℝ (Fin (n + 1)) := c • eLast n
  have hR_Ω_fin :
      μHE[n] (reducedBoundary volume (⊤ : Opens _) s ∩ (Ω : Set _)) < (∞ : ℝ≥0∞) := by
    have hfd : finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) - 1 = n := by simp
    have hlt := euclideanHausdorffMeasure_reducedBoundary_inter_lt_top (Ω := (⊤ : Opens _)) s
      (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) (subset_univ _)
    rw [hfd] at hlt
    exact lt_of_le_of_lt
      (measure_mono (inter_subset_inter_right _ (hΩ_sub.trans ball_subset_closedBall))) hlt
  have hslab12 := hslab (ρ := 1 / 2) (H := 21 / 32) (by norm_num) (by linarith) (by norm_num)
  let σseq : ℕ → ℝ := fun k ↦ 1 - 1 / (k + 2 : ℝ)
  have hσ_mem (k : ℕ) : 0 < σseq k ∧ σseq k < 1 := by
    have hk : (0 : ℝ) < k + 2 := by positivity
    have h1 : 1 / (k + 2 : ℝ) < 1 := by rw [div_lt_one hk]; linarith
    exact ⟨by dsimp [σseq]; linarith, by dsimp [σseq]; linarith [one_div_pos.mpr hk]⟩
  have hgood (k : ℕ) := caccioppoli_good_radius hn hs hh8 hheight hslab12 hc
    (hσ_mem k).1 (hσ_mem k).2
  -- Extract a convergent subsequence `ρ (φ j) → ρ₀ ∈ [7/16, 1/2]`.
  choose ρseq hρ_mem hρ_bd using hgood
  obtain ⟨ρ₀, hρ₀_mem, φ, hφ_mono, hρ_lim⟩ :=
    isCompact_Icc.tendsto_subseq (fun k ↦ Ioo_subset_Icc_self (hρ_mem k))
  have hσ_lim : Tendsto (fun j ↦ 1 - σseq (φ j)) atTop (𝓝 0) := by
    have h1 : (fun j ↦ 1 - σseq (φ j)) =
        (fun m : ℕ ↦ 1 / ((m : ℝ) + 1)) ∘ (fun m ↦ m + 1) ∘ φ := by
      ext j; dsimp [σseq]; push_cast; ring
    rw [h1]
    exact tendsto_one_div_add_atTop_nhds_zero_nat.comp
      ((tendsto_add_atTop_nat 1).comp hφ_mono.tendsto_atTop)
  set I_rhs : ℝ≥0∞ :=
    ∫⁻ z in reducedBoundary volume (⊤ : Opens _) s ∩ (Ω : Set _),
      ENNReal.ofReal (2 * flattenGradBound ^ 2 * (z (Fin.last n) - c) ^ 2) ∂μHE[n]
  -- For every `r ∈ (0, ρ₀)`, pass `j → ∞` to bound `μHE[n] (∂*s ∩ C(r, 21/32))`.
  have hbound_r {r : ℝ} (hr0 : 0 < r) (hr : r < ρ₀) :
      μHE[n] (reducedBoundary volume (⊤ : Opens _) s ∩ openCylinder r (21 / 32)) ≤
        volume (ball (0 : EuclideanSpace ℝ (Fin n)) ρ₀) + I_rhs := by
    have hr_sq_lt : r ^ 2 < ρ₀ ^ 2 := by nlinarith
    have hev_sq : ∀ᶠ j in atTop, r ^ 2 + (1 - σseq (φ j)) ^ 2 / 16 ≤ ρseq (φ j) ^ 2 := by
      have hlim : Tendsto (fun j ↦ ρseq (φ j) ^ 2 - (1 - σseq (φ j)) ^ 2 / 16) atTop
          (𝓝 (ρ₀ ^ 2 - 0 ^ 2 / 16)) :=
        (hρ_lim.pow 2).sub ((hσ_lim.pow 2).div_const 16)
      rw [zero_pow two_ne_zero, zero_div, sub_zero] at hlim
      filter_upwards [hlim.eventually (Ioi_mem_nhds hr_sq_lt)] with j hj
      linarith [mem_Ioi.mp hj]
    have hsub_ev : ∀ᶠ j in atTop,
        μHE[n] (reducedBoundary volume (⊤ : Opens _) s ∩ openCylinder r (21 / 32)) ≤
          volume (ball (0 : EuclideanSpace ℝ (Fin n)) (ρseq (φ j))) + I_rhs +
            ENNReal.ofReal
              ((16 * volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 2)) / 2 + 1) *
                (1 - σseq (φ j))) := by
      filter_upwards [hev_sq] with j hj
      refine (measure_mono ?_).trans (hρ_bd (φ j))
      intro z ⟨hzR, hzcyl⟩
      have hzcyl' := mem_openCylinder_iff.mp hzcyl
      have hz_Ω : z ∈ (Ω : Set _) :=
        mem_openCylinder_iff.mpr ⟨hzcyl'.1.trans (by linarith [hρ₀_mem.2]), hzcyl'.2⟩
      refine ⟨⟨hzR, hz_Ω⟩, ?_⟩
      rw [mem_preimage, mem_closedBall, dist_eq_norm]
      have hzx' : ‖projInit n z‖ < 1 / 2 := hzcyl'.1.trans (by linarith [hρ₀_mem.2])
      have hzn : |z (Fin.last n)| ≤ h :=
        hheight z ⟨reducedBoundary_subset_perimeterSupport hzR, hΩ_sub hz_Ω⟩
      have hzc_lt : |z (Fin.last n) - c| < 1 / 4 := by
        have := abs_sub (z (Fin.last n)) c
        linarith
      have hdiff_x' : projInit n (flattenMap (σseq (φ j)) c z - zc) = projInit n z := by
        simp [zc, projInit_eLast]
      have hdiff_last : (flattenMap (σseq (φ j)) c z - zc) (Fin.last n) =
          (1 - σseq (φ j)) * (z (Fin.last n) - c) := by
        have h1 := flattenMap_last_of_mem (σ := σseq (φ j)) hzx'.le hzc_lt.le
        simp only [PiLp.sub_apply, h1, zc, PiLp.smul_apply, smul_eq_mul, eLast_last,
          mul_one]
        ring
      have hnorm_sq : ‖flattenMap (σseq (φ j)) c z - zc‖ ^ 2 ≤ ρseq (φ j) ^ 2 := by
        rw [norm_sq_eq_projInit_add_last, hdiff_x', hdiff_last, mul_pow]
        have h1 : ‖projInit n z‖ ^ 2 < r ^ 2 := by
          have := hzcyl'.1; nlinarith [norm_nonneg (projInit n z)]
        have h2 : (z (Fin.last n) - c) ^ 2 < 1 / 16 := by
          rw [← sq_abs]
          nlinarith [abs_nonneg (z (Fin.last n) - c)]
        have h3 : (1 - σseq (φ j)) ^ 2 * (z (Fin.last n) - c) ^ 2 ≤
            (1 - σseq (φ j)) ^ 2 / 16 := by
          have : (1 - σseq (φ j)) ^ 2 / 16 = (1 - σseq (φ j)) ^ 2 * (1 / 16) := by ring
          rw [this]
          exact mul_le_mul_of_nonneg_left h2.le (sq_nonneg _)
        linarith
      have hρj_pos : 0 < ρseq (φ j) := by linarith [(hρ_mem (φ j)).1]
      nlinarith [norm_nonneg (flattenMap (σseq (φ j)) c z - zc)]
    have hvol_lim : Tendsto
        (fun j ↦ volume (ball (0 : EuclideanSpace ℝ (Fin n)) (ρseq (φ j)))) atTop
        (𝓝 (volume (ball (0 : EuclideanSpace ℝ (Fin n)) ρ₀))) := by
      rw [volume_ball_eq_ofReal_pow_mul hn]
      have hcongr : (fun j ↦ volume (ball (0 : EuclideanSpace ℝ (Fin n)) (ρseq (φ j)))) =
          fun j ↦ ENNReal.ofReal (ρseq (φ j)) ^ n *
            volume (ball (0 : EuclideanSpace ℝ (Fin n)) 1) :=
        funext fun j ↦ volume_ball_eq_ofReal_pow_mul hn
      rw [hcongr]
      exact ENNReal.Tendsto.mul_const
        (ENNReal.Tendsto.pow ((ENNReal.continuous_ofReal.tendsto ρ₀).comp hρ_lim))
        (Or.inr measure_ball_lt_top.ne)
    have herr_lim : Tendsto
        (fun j ↦ ENNReal.ofReal
          ((16 * volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 2)) / 2 + 1) *
            (1 - σseq (φ j)))) atTop (𝓝 0) := by
      have h0 : Tendsto
          (fun j ↦ (16 * volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 2)) / 2 + 1) *
            (1 - σseq (φ j))) atTop (𝓝 0) := by
        simpa [mul_zero] using hσ_lim.const_mul
          (16 * volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 2)) / 2 + 1)
      have h1 := (ENNReal.continuous_ofReal.tendsto 0).comp h0
      rw [ENNReal.ofReal_zero] at h1
      exact h1
    have hrhs_lim := (hvol_lim.add_const I_rhs).add herr_lim
    rw [add_zero] at hrhs_lim
    exact ge_of_tendsto hrhs_lim hsub_ev
  -- Take `r ↑ ρ₀` to bound `μHE[n] (∂*s ∩ openCylinder ρ₀ (21/32))`.
  have hbound_ρ₀ :
      μHE[n] (reducedBoundary volume (⊤ : Opens _) s ∩ openCylinder ρ₀ (21 / 32)) ≤
        volume (ball (0 : EuclideanSpace ℝ (Fin n)) ρ₀) + I_rhs := by
    have hρ₀_pos : 0 < ρ₀ := by linarith [hρ₀_mem.1]
    let rseq : ℕ → ℝ := fun m ↦ ρ₀ * (1 - 1 / (m + 2 : ℝ))
    have hmono_set : Monotone fun m : ℕ ↦
        reducedBoundary volume (⊤ : Opens _) s ∩ openCylinder (rseq m) (21 / 32) := by
      intro m₁ m₂ hm
      refine inter_subset_inter_right _ fun z hz ↦ ?_
      have ⟨hx, ht⟩ := mem_openCylinder_iff.mp hz
      refine mem_openCylinder_iff.mpr ⟨hx.trans_le ?_, ht⟩
      have h1 : (m₁ + 2 : ℝ) ≤ m₂ + 2 := by exact_mod_cast Nat.add_le_add_right hm 2
      have h2 : 1 / (m₂ + 2 : ℝ) ≤ 1 / (m₁ + 2 : ℝ) :=
        one_div_le_one_div_of_le (by positivity) h1
      exact mul_le_mul_of_nonneg_left (by linarith) hρ₀_pos.le
    have hunion : reducedBoundary volume (⊤ : Opens _) s ∩ openCylinder ρ₀ (21 / 32) =
        ⋃ m : ℕ,
          reducedBoundary volume (⊤ : Opens _) s ∩ openCylinder (rseq m) (21 / 32) := by
      ext z
      simp only [mem_iUnion, mem_inter_iff, mem_openCylinder_iff]
      constructor
      · rintro ⟨hzR, hx, ht⟩
        obtain ⟨m, hm⟩ := exists_nat_gt (ρ₀ / (ρ₀ - ‖projInit n z‖))
        refine ⟨m, hzR, ?_, ht⟩
        have h1 : ρ₀ / (m + 2 : ℝ) < ρ₀ - ‖projInit n z‖ := by
          have hm' : ρ₀ / (ρ₀ - ‖projInit n z‖) < m + 2 := hm.trans (by linarith)
          exact (div_lt_iff₀ (by positivity)).mpr (by
            have h2 := (div_lt_iff₀ (show 0 < ρ₀ - ‖projInit n z‖ by linarith)).mp hm'
            linarith)
        have : rseq m = ρ₀ - ρ₀ / (m + 2 : ℝ) := by dsimp [rseq]; ring
        linarith
      · rintro ⟨m, hzR, hx, ht⟩
        have hrm_lt : rseq m < ρ₀ := by
          have : (0 : ℝ) < 1 / (m + 2 : ℝ) := by positivity
          dsimp [rseq]; nlinarith
        exact ⟨hzR, hx.trans hrm_lt, ht⟩
    rw [hunion, hmono_set.measure_iUnion]
    refine iSup_le fun m ↦ hbound_r ?_ ?_
    · have : 1 / (m + 2 : ℝ) < 1 := by rw [div_lt_one (by positivity)]; linarith
      exact mul_pos hρ₀_pos (by linarith)
    · have : (0 : ℝ) < 1 / (m + 2 : ℝ) := by positivity
      dsimp [rseq]; nlinarith
  -- Convert to `ℝ` and subtract `projection_identity_cylinder`.
  have hsq_aesm (A : Set (EuclideanSpace ℝ (Fin (n + 1)))) :
      AEStronglyMeasurable (fun z : EuclideanSpace ℝ (Fin (n + 1)) ↦ (z (Fin.last n) - c) ^ 2)
        (μHE[n].restrict A) :=
    (((EuclideanSpace.proj (Fin.last n) :
      EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] ℝ).continuous.sub continuous_const).pow 2
      |>.aestronglyMeasurable)
  have hI_int_Ω : IntegrableOn (fun z : EuclideanSpace ℝ (Fin (n + 1)) ↦
      (z (Fin.last n) - c) ^ 2)
      (reducedBoundary volume (⊤ : Opens _) s ∩ (Ω : Set _)) μHE[n] := by
    refine Integrable.mono' (integrableOn_const hR_Ω_fin.ne (C := 1)) (hsq_aesm _) ?_
    filter_upwards [ae_restrict_mem
      (measurableSet_reducedBoundary_measurability.inter Ω.isOpen.measurableSet)] with z ⟨hzR, hzΩ⟩
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have hzn : |z (Fin.last n)| ≤ h :=
      hheight z ⟨reducedBoundary_subset_perimeterSupport hzR, hΩ_sub hzΩ⟩
    have hzc_lt : |z (Fin.last n) - c| < 1 / 4 := by
      have := abs_sub (z (Fin.last n)) c; linarith
    rw [← sq_abs]; nlinarith [abs_nonneg (z (Fin.last n) - c)]
  have hI_eq : I_rhs = ENNReal.ofReal (2 * flattenGradBound ^ 2 *
      ∫ z in reducedBoundary volume (⊤ : Opens _) s ∩ (Ω : Set _),
        (z (Fin.last n) - c) ^ 2 ∂μHE[n]) := by
    rw [← integral_const_mul,
      ofReal_integral_eq_lintegral_ofReal (hI_int_Ω.const_mul _)
        (Eventually.of_forall fun _ ↦ by positivity)]
  have hCyl_sub_Ω : openCylinder (n := n) ρ₀ (21 / 32) ⊆ (Ω : Set _) := by
    intro z hz
    have ⟨hx, ht⟩ := mem_openCylinder_iff.mp hz
    exact mem_openCylinder_iff.mpr ⟨hx.trans_le (by linarith [hρ₀_mem.2]), ht⟩
  have hR_cyl_fin :
      μHE[n] (reducedBoundary volume (⊤ : Opens _) s ∩ openCylinder ρ₀ (21 / 32)) <
        (∞ : ℝ≥0∞) :=
    lt_of_le_of_lt (measure_mono (inter_subset_inter_right _ hCyl_sub_Ω)) hR_Ω_fin
  have hreal_bd :
      μHE[n].real (reducedBoundary volume (⊤ : Opens _) s ∩ openCylinder ρ₀ (21 / 32)) ≤
        volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) ρ₀) +
          2 * flattenGradBound ^ 2 *
            ∫ z in reducedBoundary volume (⊤ : Opens _) s ∩ (Ω : Set _),
              (z (Fin.last n) - c) ^ 2 ∂μHE[n] := by
    rw [hI_eq] at hbound_ρ₀
    have h1 := ENNReal.toReal_mono
      (ENNReal.add_ne_top.mpr ⟨measure_ball_lt_top.ne, ENNReal.ofReal_ne_top⟩) hbound_ρ₀
    rw [ENNReal.toReal_add measure_ball_lt_top.ne ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal (mul_nonneg (by positivity)
        (setIntegral_nonneg
          (measurableSet_reducedBoundary_measurability.inter Ω.isOpen.measurableSet)
          fun _ _ ↦ sq_nonneg _))] at h1
    exact h1
  have hproj : ∫ z in reducedBoundary volume (⊤ : Opens _) s ∩ openCylinder ρ₀ (21 / 32),
      ⟪outerNormal volume (⊤ : Opens _) s z, eLast n⟫ ∂μHE[n] =
      volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) ρ₀) := by
    have hρ₀_pos : 0 < ρ₀ := by linarith [hρ₀_mem.1]
    have hslab_ρ₀ := hslab hρ₀_pos (H := 21 / 32) (by linarith) (by
      have h1 : ρ₀ ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by nlinarith [hρ₀_mem.1, hρ₀_mem.2]
      linarith)
    exact projection_identity_cylinder hs.1 hρ₀_pos hh0 (by linarith)
      (fun z hz ↦ hheight z ⟨reducedBoundary_subset_perimeterSupport hz.1,
        hΩ_sub (hCyl_sub_Ω hz.2)⟩)
      hslab_ρ₀.1 hslab_ρ₀.2
  have hcyl_int_inner :
      IntegrableOn (fun z ↦ ⟪outerNormal volume (⊤ : Opens _) s z, eLast n⟫)
        (reducedBoundary volume (⊤ : Opens _) s ∩ openCylinder ρ₀ (21 / 32)) μHE[n] := by
    have hmeas_set :
        MeasurableSet (reducedBoundary volume (⊤ : Opens _) s ∩ openCylinder ρ₀ (21 / 32)) :=
      measurableSet_reducedBoundary_measurability.inter
        (isOpen_openCylinder ρ₀ (21 / 32)).measurableSet
    refine Integrable.mono' (integrableOn_const hR_cyl_fin.ne (C := 1)) ?_ ?_
    · refine (((Continuous.inner (f := id) (g := fun _ ↦ eLast n)
        continuous_id continuous_const).measurable).comp
        (measurable_outerNormalBorel (μ := volume) (Ω := (⊤ : Opens _))
          (s := s))).aestronglyMeasurable.congr ?_
      filter_upwards [ae_restrict_mem hmeas_set] with z hz
      simp [outerNormalBorel_of_mem hz.1]
    · filter_upwards [ae_restrict_mem hmeas_set] with z hz
      rw [Real.norm_eq_abs]
      calc |⟪outerNormal volume (⊤ : Opens _) s z, eLast n⟫|
          ≤ ‖outerNormal volume (⊤ : Opens _) s z‖ * ‖eLast n‖ :=
            abs_real_inner_le_norm _ _
        _ = 1 := by rw [norm_outerNormal hz.1, norm_eLast, mul_one]
  have hdiff_cyl :
      ∫ z in reducedBoundary volume (⊤ : Opens _) s ∩ openCylinder ρ₀ (21 / 32),
        (1 - ⟪outerNormal volume (⊤ : Opens _) s z, eLast n⟫) ∂μHE[n] ≤
      2 * flattenGradBound ^ 2 *
        ∫ z in reducedBoundary volume (⊤ : Opens _) s ∩ (Ω : Set _),
          (z (Fin.last n) - c) ^ 2 ∂μHE[n] := by
    rw [integral_sub (integrableOn_const hR_cyl_fin.ne) hcyl_int_inner,
      setIntegral_const, smul_eq_mul, mul_one, hproj]
    linarith
  have hball38_sub : ball (0 : EuclideanSpace ℝ (Fin (n + 1))) (3 / 8) ⊆
      openCylinder ρ₀ (21 / 32) :=
    ball_subset_openCylinder (by linarith [hρ₀_mem.1]) (by norm_num)
  have hI_int_ball : IntegrableOn (fun z : EuclideanSpace ℝ (Fin (n + 1)) ↦
      (z (Fin.last n) - c) ^ 2)
      (reducedBoundary volume (⊤ : Opens _) s ∩ ball 0 1) μHE[n] := by
    have hR1_fin :
        μHE[n] (reducedBoundary volume (⊤ : Opens _) s ∩ ball 0 1) < (∞ : ℝ≥0∞) := by
      have hfd : finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) - 1 = n := by simp
      have hlt := euclideanHausdorffMeasure_reducedBoundary_inter_lt_top (Ω := (⊤ : Opens _)) s
        (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) (subset_univ _)
      rw [hfd] at hlt
      exact lt_of_le_of_lt
        (measure_mono (inter_subset_inter_right _ ball_subset_closedBall)) hlt
    refine Integrable.mono' (integrableOn_const hR1_fin.ne (C := 1)) (hsq_aesm _) ?_
    filter_upwards [ae_restrict_mem
      (measurableSet_reducedBoundary_measurability.inter measurableSet_ball)] with z ⟨hzR, hzb⟩
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have hzn : |z (Fin.last n)| ≤ h :=
      hheight z ⟨reducedBoundary_subset_perimeterSupport hzR, hzb⟩
    have hzc_lt : |z (Fin.last n) - c| < 1 / 4 := by
      have := abs_sub (z (Fin.last n)) c; linarith
    rw [← sq_abs]; nlinarith [abs_nonneg (z (Fin.last n) - c)]
  have hLHS_mono :
      ∫ z in reducedBoundary volume (⊤ : Opens _) s ∩ ball 0 (3 / 8),
        (1 - ⟪outerNormal volume (⊤ : Opens _) s z, eLast n⟫) ∂μHE[n] ≤
      ∫ z in reducedBoundary volume (⊤ : Opens _) s ∩ openCylinder ρ₀ (21 / 32),
        (1 - ⟪outerNormal volume (⊤ : Opens _) s z, eLast n⟫) ∂μHE[n] := by
    refine setIntegral_mono_set
      ((integrableOn_const hR_cyl_fin.ne).sub hcyl_int_inner) ?_
      (Eventually.of_forall (inter_subset_inter_right _ hball38_sub))
    filter_upwards [ae_restrict_mem
      (measurableSet_reducedBoundary_measurability.inter
        (isOpen_openCylinder ρ₀ (21 / 32)).measurableSet)]
      with z hz
    exact one_sub_inner_outerNormal_nonneg hz.1 (norm_eLast n)
  have hRHS_mono :
      ∫ z in reducedBoundary volume (⊤ : Opens _) s ∩ (Ω : Set _),
        (z (Fin.last n) - c) ^ 2 ∂μHE[n] ≤
      ∫ z in reducedBoundary volume (⊤ : Opens _) s ∩ ball 0 1,
        (z (Fin.last n) - c) ^ 2 ∂μHE[n] :=
    setIntegral_mono_set hI_int_ball (Eventually.of_forall fun _ ↦ sq_nonneg _)
      (Eventually.of_forall (inter_subset_inter_right _ hΩ_sub))
  calc ∫ z in reducedBoundary volume (⊤ : Opens _) s ∩ ball 0 (3 / 8),
          (1 - ⟪outerNormal volume (⊤ : Opens _) s z, eLast n⟫) ∂μHE[n]
      ≤ ∫ z in reducedBoundary volume (⊤ : Opens _) s ∩ openCylinder ρ₀ (21 / 32),
          (1 - ⟪outerNormal volume (⊤ : Opens _) s z, eLast n⟫) ∂μHE[n] := hLHS_mono
    _ ≤ 2 * flattenGradBound ^ 2 *
          ∫ z in reducedBoundary volume (⊤ : Opens _) s ∩ (Ω : Set _),
            (z (Fin.last n) - c) ^ 2 ∂μHE[n] := hdiff_cyl
    _ ≤ 2 * flattenGradBound ^ 2 *
          ∫ z in reducedBoundary volume (⊤ : Opens _) s ∩ ball 0 1,
            (z (Fin.last n) - c) ^ 2 ∂μHE[n] :=
        mul_le_mul_of_nonneg_left hRHS_mono (by positivity)

/-- **De Giorgi tilt-excess Caccioppoli inequality** (scaled & translated, arbitrary shift `c`):
for `n ≥ 1`, there exist universal constants `e₁(n) > 0` and `C(n) > 0` such that if
`s ⊆ ℝ^{n+1}` is a global perimeter minimizer with `x₀ ∈ perimeterSupport ⊤ s`, `r > 0`,
and `tiltExcess s x₀ (2 * r) (eLast n) ≤ e₁`, then for every `c ∈ ℝ`,
`tiltExcess s x₀ ((3 / 8) * r) (eLast n) ≤
  C r^{-(n + 2)} ∫_{∂*s ∩ B(x₀, r)} ((z - x₀)_n - c)²`. -/
theorem exists_caccioppoli_tiltExcess {n : ℕ} (hn : 1 ≤ n) :
    ∃ e₁ > (0 : ℝ), ∃ C > (0 : ℝ),
      ∀ {s : Set (EuclideanSpace ℝ (Fin (n + 1)))}
        {x₀ : EuclideanSpace ℝ (Fin (n + 1))} {r : ℝ},
        0 < r →
        IsPerimeterMinimizerOn (⊤ : Opens _) s →
        x₀ ∈ perimeterSupport (⊤ : Opens _) s →
        tiltExcess s x₀ (2 * r) (eLast n) ≤ e₁ →
        ∀ c : ℝ,
          tiltExcess s x₀ ((3 / 8) * r) (eLast n) ≤
            C * r ^ (-(n + 2 : ℤ)) *
              ∫ z in reducedBoundary volume (⊤ : Opens _) s ∩ ball x₀ r,
                ((z - x₀) (Fin.last n) - c) ^ 2 ∂μHE[n] := by
  obtain ⟨e₁, he₁, C_h, _, hheight_main⟩ := exists_heightBound_of_tiltExcess hn
  set C : ℝ := ((3 / 8 : ℝ) ^ n)⁻¹ * (2 * flattenGradBound ^ 2)
  have hC_pos : 0 < C := by have := flattenGradBound_pos; positivity
  refine ⟨e₁, he₁, C, hC_pos, ?_⟩
  intro s x₀ r hr hs hx₀ he_le c
  -- Rescale `s' = (r • ·)⁻¹ ((· + x₀)⁻¹ s)` to the unit ball around `0`.
  set s' : Set (EuclideanSpace ℝ (Fin (n + 1))) := (r • ·) ⁻¹' ((· + x₀) ⁻¹' s)
  have hs'_min : IsPerimeterMinimizerOn (⊤ : Opens _) s' := by
    have h1 := hs.preimage_addRight x₀
    have hΩ1 : (⟨(· + x₀) ⁻¹' ((⊤ : Opens (EuclideanSpace ℝ (Fin (n + 1)))) : Set _),
        (⊤ : Opens (EuclideanSpace ℝ (Fin (n + 1)))).isOpen.preimage
          (continuous_add_const x₀)⟩ : Opens (EuclideanSpace ℝ (Fin (n + 1)))) = ⊤ := by
      ext x; simp
    rw [hΩ1] at h1
    have h2 := h1.preimage_smul hr
    have hΩ2 : (⟨(r • ·) ⁻¹' ((⊤ : Opens (EuclideanSpace ℝ (Fin (n + 1)))) : Set _),
        (⊤ : Opens (EuclideanSpace ℝ (Fin (n + 1)))).isOpen.preimage
          (continuous_const_smul r)⟩ : Opens (EuclideanSpace ℝ (Fin (n + 1)))) = ⊤ := by
      ext x; simp
    rwa [hΩ2] at h2
  have h0' : (0 : EuclideanSpace ℝ (Fin (n + 1))) ∈ perimeterSupport (⊤ : Opens _) s' := by
    rw [mem_perimeterSupport_preimage_smul hr, smul_zero, mem_perimeterSupport_preimage_addRight,
      zero_add]
    exact hx₀
  have hex' : tiltExcess s' 0 2 (eLast n) = tiltExcess s x₀ (2 * r) (eLast n) := by
    rw [tiltExcess_preimage_smul _ hr, smul_zero, tiltExcess_preimage_addRight, zero_add,
      mul_comm r 2]
  obtain ⟨⟨hh0, hh8⟩, hheight', hslab'⟩ := hheight_main hs'_min h0' (hex'.le.trans he_le)
  -- Clamp `c / r` to `[-1/8, 1/8]`: since `|w_n| < 1/8` on `∂*s' ∩ B_1`, clamping decreases
  -- `(w_n - ·)²`.
  set c' : ℝ := max (-(1 / 8 : ℝ)) (min (1 / 8) (c / r))
  have hc' : |c'| ≤ 1 / 8 := by
    rw [abs_le]
    exact ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
  have hcac := caccioppoli_unit_ball_of_abs_le hn hs'_min hh0 hh8 hheight' hslab' hc'
  -- Upgrade `c'` to `c / r`.
  have hR1'_fin :
      μHE[n] (reducedBoundary volume (⊤ : Opens _) s' ∩ ball 0 1) < (∞ : ℝ≥0∞) := by
    have hfd : finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) - 1 = n := by simp
    have hlt := euclideanHausdorffMeasure_reducedBoundary_inter_lt_top (Ω := (⊤ : Opens _)) s'
      (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) (subset_univ _)
    rw [hfd] at hlt
    exact lt_of_le_of_lt (measure_mono (inter_subset_inter_right _ ball_subset_closedBall)) hlt
  have hsq_int (a : ℝ) : IntegrableOn (fun w : EuclideanSpace ℝ (Fin (n + 1)) ↦
      (w (Fin.last n) - a) ^ 2)
      (reducedBoundary volume (⊤ : Opens _) s' ∩ ball 0 1) μHE[n] := by
    refine Integrable.mono' (integrableOn_const hR1'_fin.ne (C := (1 + |a|) ^ 2))
      (((EuclideanSpace.proj (Fin.last n) :
        EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] ℝ).continuous.sub continuous_const).pow 2
        |>.aestronglyMeasurable)
      ?_
    filter_upwards [ae_restrict_mem
      (measurableSet_reducedBoundary_measurability.inter measurableSet_ball)] with w ⟨_, hwb⟩
    rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
    have hwn : |w (Fin.last n)| ≤ 1 := by
      have hsq := norm_sq_eq_projInit_add_last w
      have hw1 : ‖w‖ < 1 := mem_ball_zero_iff.mp hwb
      have h1 : (w (Fin.last n)) ^ 2 ≤ 1 := by
        nlinarith [sq_nonneg ‖projInit n w‖, norm_nonneg w]
      rw [← sq_abs] at h1
      nlinarith [abs_nonneg (w (Fin.last n))]
    have hsub : |w (Fin.last n) - a| ≤ 1 + |a| := (abs_sub _ _).trans (by linarith)
    nlinarith [abs_nonneg (w (Fin.last n) - a), abs_nonneg a]
  have hclamp :
      ∫ w in reducedBoundary volume (⊤ : Opens _) s' ∩ ball 0 1,
        (w (Fin.last n) - c') ^ 2 ∂μHE[n] ≤
      ∫ w in reducedBoundary volume (⊤ : Opens _) s' ∩ ball 0 1,
        (w (Fin.last n) - c / r) ^ 2 ∂μHE[n] := by
    refine setIntegral_mono_on (hsq_int c') (hsq_int (c / r))
      (measurableSet_reducedBoundary_measurability.inter measurableSet_ball) fun w hw ↦ ?_
    have hwn : |w (Fin.last n)| ≤ 1 / 8 :=
      (hheight' w ⟨reducedBoundary_subset_perimeterSupport hw.1, hw.2⟩).trans hh8.le
    rcases le_or_gt (c / r) (-(1 / 8 : ℝ)) with hlo | hnotlo
    · have hc'_eq : c' = -(1 / 8) := by
        dsimp [c']; rw [min_eq_right (by linarith), max_eq_left hlo]
      rw [hc'_eq]; nlinarith [(abs_le.mp hwn).1]
    · rcases le_or_gt (1 / 8 : ℝ) (c / r) with hhi | hnothi
      · have hc'_eq : c' = 1 / 8 := by
          dsimp [c']; rw [min_eq_left hhi, max_eq_right (by norm_num)]
        rw [hc'_eq]; nlinarith [(abs_le.mp hwn).2]
      · have hc'_eq : c' = c / r := by
          dsimp [c']; rw [min_eq_right hnothi.le, max_eq_right hnotlo.le]
        rw [hc'_eq]
  -- Change variables `z = r • w + x₀` in the `L²` height integral.
  have hT_eq : ∫ w in reducedBoundary volume (⊤ : Opens _) s' ∩ ball 0 1,
      (w (Fin.last n) - c / r) ^ 2 ∂μHE[n] =
      r ^ (-(n + 2 : ℤ)) *
        ∫ z in reducedBoundary volume (⊤ : Opens _) s ∩ ball x₀ r,
          ((z - x₀) (Fin.last n) - c) ^ 2 ∂μHE[n] := by
    let T : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1)) :=
      fun w ↦ r • w + x₀
    have hT_map : Measure.map T (μHE[n] : Measure (EuclideanSpace ℝ (Fin (n + 1)))) =
        ENNReal.ofReal (r ^ n)⁻¹ • (μHE[n] : Measure (EuclideanSpace ℝ (Fin (n + 1)))) := by
      have hT_meas : Measurable T :=
        (continuous_const_smul r).add continuous_const |>.measurable
      ext A hA
      rw [Measure.map_apply hT_meas hA, smul_apply, smul_eq_mul]
      have hT_surj : Function.Surjective T := fun y ↦
        ⟨r⁻¹ • (y - x₀), by simp [T, smul_inv_smul₀ hr.ne']⟩
      have himg : T '' (T ⁻¹' A) = A := image_preimage_eq A hT_surj
      have hsm : μHE[n] (T '' (T ⁻¹' A)) =
          ENNReal.ofReal (r ^ n) * μHE[n] (T ⁻¹' A) := by
        have hcomp : T '' (T ⁻¹' A) = (· + x₀) '' ((r • ·) '' (T ⁻¹' A)) := by
          rw [← image_comp]; rfl
        rw [hcomp, (isometry_add_right x₀).euclideanHausdorffMeasure_image]
        have h := Measure.euclideanHausdorffMeasure_smul₀
          (E := EuclideanSpace ℝ (Fin (n + 1))) n hr.ne' (T ⁻¹' A)
        rw [← Set.image_smul] at h
        rw [h, ENNReal.smul_def, smul_eq_mul, ← Real.toNNReal_eq_nnNorm_of_nonneg hr.le,
          ← Real.toNNReal_pow hr.le, ENNReal.ofReal]
      rw [himg] at hsm
      rw [ENNReal.ofReal_inv_of_pos (pow_pos hr n), hsm, ← mul_assoc,
        ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr (pow_pos hr n)).ne'
          ENNReal.ofReal_ne_top,
        one_mul]
    have hpre_dom : T ⁻¹' (reducedBoundary volume (⊤ : Opens _) s ∩ ball x₀ r) =
        reducedBoundary volume (⊤ : Opens _) s' ∩ ball 0 1 := by
      ext w
      simp only [mem_preimage, mem_inter_iff, T, mem_ball, dist_eq_norm, add_sub_cancel_right,
        sub_zero, norm_smul, Real.norm_of_nonneg hr.le]
      have hmem1 := mem_reducedBoundary_preimage_addRight (μ := volume) x₀
        (Ω := (⊤ : Opens _)) (s := s) (x := r • w)
      rw [show Opens.comap (ContinuousMap.addRight x₀) (⊤ : Opens _) = ⊤ from rfl] at hmem1
      have hmem2 := mem_reducedBoundary_preimage_smul (E := EuclideanSpace ℝ (Fin (n + 1)))
        hr (s := (· + x₀) ⁻¹' s) (x := w)
      have hrb : r • w + x₀ ∈ reducedBoundary volume (⊤ : Opens _) s ↔
          w ∈ reducedBoundary volume (⊤ : Opens _) s' := hmem1.symm.trans hmem2.symm
      rw [hrb]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, by nlinarith⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, by nlinarith⟩⟩
    have hT_emb : MeasurableEmbedding T :=
      ((Homeomorph.smulOfNeZero r hr.ne').trans (Homeomorph.addRight x₀)).measurableEmbedding
    have hint_chg := hT_emb.setIntegral_map
      (μ := (μHE[n] : Measure (EuclideanSpace ℝ (Fin (n + 1)))))
      (s := reducedBoundary volume (⊤ : Opens _) s ∩ ball x₀ r)
      (g := fun z : EuclideanSpace ℝ (Fin (n + 1)) ↦ ((z - x₀) (Fin.last n) - c) ^ 2)
    rw [hpre_dom, hT_map, Measure.restrict_smul, integral_smul_measure,
      ENNReal.toReal_ofReal (by positivity), smul_eq_mul] at hint_chg
    have hpt_eq : ∀ w : EuclideanSpace ℝ (Fin (n + 1)),
        ((T w - x₀) (Fin.last n) - c) ^ 2 = r ^ 2 * (w (Fin.last n) - c / r) ^ 2 := fun w ↦ by
      have h1 : (T w - x₀) (Fin.last n) = r * w (Fin.last n) := by simp [T]
      rw [h1]; field_simp [hr.ne']
    have hLHS_chg : ∫ w in reducedBoundary volume (⊤ : Opens _) s' ∩ ball 0 1,
        ((T w - x₀) (Fin.last n) - c) ^ 2 ∂μHE[n] =
        r ^ 2 * ∫ w in reducedBoundary volume (⊤ : Opens _) s' ∩ ball 0 1,
          (w (Fin.last n) - c / r) ^ 2 ∂μHE[n] := by
      simp_rw [hpt_eq, integral_const_mul]
    rw [hLHS_chg] at hint_chg
    have hpow : r ^ (-(n + 2 : ℤ)) = (r ^ 2)⁻¹ * (r ^ n)⁻¹ := by
      rw [zpow_neg, zpow_add₀ hr.ne', mul_inv, zpow_natCast,
        show (r : ℝ) ^ (2 : ℤ) = r ^ 2 from zpow_ofNat r 2, mul_comm]
    rw [hpow, mul_assoc, hint_chg, inv_mul_cancel_left₀ (by positivity)]
  -- Assemble the final inequality using scale invariance of `tiltExcess`.
  have hLHS_ex : tiltExcess s x₀ ((3 / 8) * r) (eLast n) =
      ((3 / 8 : ℝ) ^ n)⁻¹ *
        ∫ w in reducedBoundary volume (⊤ : Opens _) s' ∩ ball 0 (3 / 8),
          (1 - ⟪outerNormal volume (⊤ : Opens _) s' w, eLast n⟫) ∂μHE[n] := by
    have h1 : tiltExcess s' 0 (3 / 8) (eLast n) =
        tiltExcess s x₀ ((3 / 8) * r) (eLast n) := by
      rw [tiltExcess_preimage_smul _ hr, smul_zero, tiltExcess_preimage_addRight, zero_add,
        mul_comm r (3 / 8)]
    rw [← h1, tiltExcess_eq]
    simp
  rw [hLHS_ex, mul_assoc, ← hT_eq]
  calc ((3 / 8 : ℝ) ^ n)⁻¹ *
          ∫ w in reducedBoundary volume (⊤ : Opens _) s' ∩ ball 0 (3 / 8),
            (1 - ⟪outerNormal volume (⊤ : Opens _) s' w, eLast n⟫) ∂μHE[n]
      ≤ ((3 / 8 : ℝ) ^ n)⁻¹ * (2 * flattenGradBound ^ 2 *
          ∫ w in reducedBoundary volume (⊤ : Opens _) s' ∩ ball 0 1,
            (w (Fin.last n) - c') ^ 2 ∂μHE[n]) :=
        mul_le_mul_of_nonneg_left hcac (by positivity)
    _ ≤ ((3 / 8 : ℝ) ^ n)⁻¹ * (2 * flattenGradBound ^ 2 *
          ∫ w in reducedBoundary volume (⊤ : Opens _) s' ∩ ball 0 1,
            (w (Fin.last n) - c / r) ^ 2 ∂μHE[n]) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hclamp (by positivity))
          (by positivity)
    _ = C * ∫ w in reducedBoundary volume (⊤ : Opens _) s' ∩ ball 0 1,
          (w (Fin.last n) - c / r) ^ 2 ∂μHE[n] := by dsimp [C]; ring

end CaccioppoliInequality

end TauCeti
