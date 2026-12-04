module

public import PaperLib.Geometry.StrebelDessinModuli.ConeQuadInverse

/-!
# Radial Function and Canonical Local Disk Charts of a Normalized Slit-Plane Atlas

For an all-anti-diagonal normalized `SlitDevAtlas g`, defines the global continuous radial function
`B.rad : OnePoint ℂ → ℝ` taking values in `[0, 1]`, proves that its sublevel set
`B.radOmega = {x | B.rad x < 1}` is open and dense in `OnePoint ℂ` with `B.rad x = 0 ↔ B.IsPolar x`,
and constructs canonical biholomorphic local disk charts `LocalDiskChart B y` at every
`y ∈ B.radOmega` together with the rigidity lemma `holo_eq_const_mul_id_of_norm_eq_norm`.
-/

public noncomputable section

open Complex Filter Function IsManifold Matrix Metric OnePoint Set Topology
open scoped Manifold MatrixGroups
open PaperLib.Geometry.StrebelDessinModuli

namespace TauCeti.RiemannSurface

/-! ### 1. Radial Valuation `radVal` and Folded Unit-Disk Coordinate `foldUnit` -/

/-- Canonical spherical radial coordinate `w ↦ min ‖w‖ ‖w‖⁻¹` on `OnePoint ℂ` (`0` at `0` and `∞`,
`1` on the unit equator). -/
@[expose] def radVal (w : OnePoint ℂ) : ℝ :=
  OnePoint.rec 0 (fun z : ℂ ↦ min ‖z‖ ‖z‖⁻¹) w

@[simp] lemma radVal_infty : radVal ∞ = 0 := rfl

@[simp] lemma radVal_coe (z : ℂ) : radVal (z : OnePoint ℂ) = min ‖z‖ ‖z‖⁻¹ := rfl

lemma radVal_zero : radVal ((0 : ℂ) : OnePoint ℂ) = 0 := by simp

lemma radVal_nonneg (w : OnePoint ℂ) : 0 ≤ radVal w := by
  cases w with
  | infty => exact le_refl 0
  | coe z => exact le_min (norm_nonneg z) (inv_nonneg.mpr (norm_nonneg z))

lemma radVal_le_one (w : OnePoint ℂ) : radVal w ≤ 1 := by
  cases w with
  | infty => exact zero_le_one
  | coe z =>
    rcases le_or_gt ‖z‖ 1 with h | h
    · exact (min_le_left _ _).trans h
    · exact (min_le_right _ _).trans (inv_le_one_of_one_le₀ h.le)

lemma radVal_coe_of_lt_one {z : ℂ} (hz : ‖z‖ < 1) : radVal (z : OnePoint ℂ) = ‖z‖ := by
  rcases eq_or_ne z 0 with rfl | hne
  · simp
  · have hpos : 0 < ‖z‖ := norm_pos_iff.mpr hne
    have hlt : ‖z‖ < ‖z‖⁻¹ := lt_trans hz ((one_lt_inv₀ hpos).mpr hz)
    exact min_eq_left hlt.le

lemma radVal_coe_of_gt_one {z : ℂ} (hz : 1 < ‖z‖) : radVal (z : OnePoint ℂ) = ‖z‖⁻¹ := by
  have hlt : ‖z‖⁻¹ < ‖z‖ := lt_trans (inv_lt_one_of_one_lt₀ hz) hz
  exact min_eq_right hlt.le

lemma radVal_eq_zero_iff (w : OnePoint ℂ) :
    radVal w = 0 ↔ w = ((0 : ℂ) : OnePoint ℂ) ∨ w = ∞ := by
  cases w with
  | infty => simp
  | coe z =>
    simp only [radVal_coe, OnePoint.coe_eq_coe, OnePoint.coe_ne_infty, or_false]
    constructor
    · intro h
      rcases min_choice ‖z‖ ‖z‖⁻¹ with h1 | h2
      · rw [h1] at h; exact norm_eq_zero.mp h
      · rw [h2] at h; exact norm_eq_zero.mp (inv_eq_zero.mp h)
    · rintro rfl; simp

lemma radVal_lt_one_iff (w : OnePoint ℂ) :
    radVal w < 1 ↔ w = ∞ ∨ ∃ z : ℂ, w = (z : OnePoint ℂ) ∧ (‖z‖ < 1 ∨ 1 < ‖z‖) := by
  cases w with
  | infty => simp
  | coe z =>
    simp only [radVal_coe, OnePoint.coe_ne_infty, false_or, OnePoint.coe_eq_coe, exists_eq_left']
    constructor
    · intro h
      by_contra hnot
      push Not at hnot
      have h1 : ‖z‖ = 1 := le_antisymm hnot.2 hnot.1
      rw [h1, inv_one, min_self] at h
      exact lt_irrefl 1 h
    · rintro (hlt | hgt)
      · exact (min_le_left _ _).trans_lt hlt
      · exact (min_le_right _ _).trans_lt (inv_lt_one_of_one_lt₀ hgt)

lemma radVal_eq_one_iff (w : OnePoint ℂ) :
    radVal w = 1 ↔ ∃ z : ℂ, w = (z : OnePoint ℂ) ∧ ‖z‖ = 1 := by
  cases w with
  | infty => simp
  | coe z =>
    simp only [OnePoint.coe_eq_coe, exists_eq_left']
    constructor
    · intro h
      have hnot : ¬ radVal (z : OnePoint ℂ) < 1 := by linarith
      rw [radVal_lt_one_iff] at hnot
      push Not at hnot
      have hz := hnot.2 z rfl
      exact le_antisymm hz.2 hz.1
    · intro h; simp [h]

/-- Diagonal and anti-diagonal `SU(2)` Möbius transformations preserve `radVal`. -/
lemma radVal_smul_of_diagOrAntiDiag {M : GL (Fin 2) ℂ} (hM : IsDiagOrAntiDiagSU2 M)
    (w : OnePoint ℂ) : radVal (M • w) = radVal w := by
  obtain ⟨a, b, hab, rfl, h0⟩ := isDiagOrAntiDiagSU2_iff_su2GL.mp hM
  rcases h0 with rfl | rfl
  · have hb1 : ‖b‖ = 1 := by
      have : ‖b‖ ^ 2 = 1 := by simpa using hab
      nlinarith [norm_nonneg b]
    have hb0 : b ≠ 0 := by intro h; rw [h, norm_zero] at hb1; norm_num at hb1
    cases w with
    | infty =>
      have hsm : su2GL 0 b hab • (∞ : OnePoint ℂ) = ((0 : ℂ) : OnePoint ℂ) := by
        rw [OnePoint.smul_infty_eq_ite]; simp [hb0]
      rw [hsm, radVal_zero, radVal_infty]
    | coe z =>
      by_cases hz : z = 0
      · subst hz
        have hsm : su2GL 0 b hab • ((0 : ℂ) : OnePoint ℂ) = ∞ := by
          rw [OnePoint.smul_some_eq_infty_iff]; simp
        rw [hsm, radVal_infty, radVal_zero]
      · have hsm : su2GL 0 b hab • (z : OnePoint ℂ) =
            ((b / (-(star b) * z) : ℂ) : OnePoint ℂ) := by
          rw [OnePoint.smul_some_eq_ite]; simp [hb0, hz]
        rw [hsm, radVal_coe, radVal_coe]
        have hn : ‖b / (-(star b) * z)‖ = ‖z‖⁻¹ := by
          rw [norm_div, norm_mul, norm_neg, norm_star, hb1, one_mul, one_div]
        rw [hn, inv_inv, min_comm]
  · have ha1 : ‖a‖ = 1 := by
      have : ‖a‖ ^ 2 = 1 := by simpa using hab
      nlinarith [norm_nonneg a]
    have ha0 : a ≠ 0 := by intro h; rw [h, norm_zero] at ha1; norm_num at ha1
    cases w with
    | infty =>
      have hsm : su2GL a 0 hab • (∞ : OnePoint ℂ) = ∞ := by
        rw [OnePoint.smul_infty_eq_ite]; simp
      rw [hsm]
    | coe z =>
      have hsm : su2GL a 0 hab • (z : OnePoint ℂ) = ((a * z / star a : ℂ) : OnePoint ℂ) := by
        rw [OnePoint.smul_some_eq_ite]; simp [ha0]
      rw [hsm, radVal_coe, radVal_coe]
      have hn : ‖a * z / star a‖ = ‖z‖ := by
        rw [norm_div, norm_mul, norm_star, ha1, one_mul, div_one]
      rw [hn]

/-- `radVal` is continuous on `OnePoint ℂ`. -/
lemma continuous_radVal : Continuous radVal := by
  rw [continuous_iff_continuousAt]
  intro w
  cases w with
  | infty =>
    have hcont_inv : ContinuousAt (fun x : OnePoint ℂ ↦ ‖invChart x‖) ∞ := by
      have h1 : ContinuousAt (invChart : OnePoint ℂ → ℂ) ∞ :=
        invChart.continuousOn.continuousAt
          (invChart.open_source.mem_nhds
            (by rw [OnePoint.invChart_source]; exact (OnePoint.coe_ne_infty 0).symm))
      exact continuous_norm.continuousAt.comp h1
    refine hcont_inv.congr ?_
    have hopen : IsOpen (invChart.source ∩ invChart ⁻¹' ball (0 : ℂ) 1) :=
      invChart.continuousOn.isOpen_inter_preimage invChart.open_source isOpen_ball
    have hmem : (∞ : OnePoint ℂ) ∈ invChart.source ∩ invChart ⁻¹' ball (0 : ℂ) 1 :=
      ⟨by rw [OnePoint.invChart_source]; exact (OnePoint.coe_ne_infty 0).symm,
        by simp [OnePoint.invChart_infty]⟩
    filter_upwards [hopen.mem_nhds hmem] with x hx
    cases x with
    | infty => simp [OnePoint.invChart_infty]
    | coe z =>
      have hz0 : z ≠ 0 := by
        intro h; subst h; rw [OnePoint.invChart_source] at hx; exact hx.1 rfl
      have hinv_lt : ‖z⁻¹‖ < 1 := by
        simpa [OnePoint.invChart_coe, Metric.mem_ball] using hx.2
      have hz_gt : 1 < ‖z‖ := by
        rw [norm_inv] at hinv_lt
        exact (inv_lt_one_iff₀.mp hinv_lt).resolve_left (not_le.mpr (norm_pos_iff.mpr hz0))
      rw [radVal_coe_of_gt_one hz_gt, OnePoint.invChart_coe, norm_inv]
  | coe z =>
    have haff : ContinuousAt (affineChart : OnePoint ℂ → ℂ) (z : OnePoint ℂ) :=
      affineChart.continuousOn.continuousAt
        (affineChart.open_source.mem_nhds
          (by rw [OnePoint.affineChart_source]; exact OnePoint.coe_ne_infty z))
    by_cases hz0 : z = 0
    · subst hz0
      have hcont : ContinuousAt (fun x : OnePoint ℂ ↦ ‖affineChart x‖) ((0 : ℂ) : OnePoint ℂ) :=
        continuous_norm.continuousAt.comp haff
      refine hcont.congr ?_
      have hopen : IsOpen (affineChart.source ∩ affineChart ⁻¹' ball (0 : ℂ) 1) :=
        affineChart.continuousOn.isOpen_inter_preimage affineChart.open_source isOpen_ball
      have hmem : ((0 : ℂ) : OnePoint ℂ) ∈ affineChart.source ∩ affineChart ⁻¹' ball (0 : ℂ) 1 :=
        ⟨by rw [OnePoint.affineChart_source]; exact OnePoint.coe_ne_infty 0,
          by simp [OnePoint.affineChart_coe]⟩
      filter_upwards [hopen.mem_nhds hmem] with x hx
      cases x with
      | infty =>
        rw [OnePoint.affineChart_source] at hx
        exact absurd rfl hx.1
      | coe u =>
        have hu : ‖u‖ < 1 := by simpa [OnePoint.affineChart_coe, Metric.mem_ball] using hx.2
        rw [radVal_coe_of_lt_one hu, OnePoint.affineChart_coe]
    · have hcont_min : ContinuousAt (fun u : ℂ ↦ min ‖u‖ ‖u‖⁻¹) (affineChart (z : OnePoint ℂ)) := by
        rw [OnePoint.affineChart_coe]
        exact continuous_norm.continuousAt.min
          (continuous_norm.continuousAt.inv₀ (norm_ne_zero_iff.mpr hz0))
      refine (hcont_min.comp haff).congr ?_
      filter_upwards [affineChart.open_source.mem_nhds
        (by rw [OnePoint.affineChart_source]; exact OnePoint.coe_ne_infty z)] with x hx
      cases x with
      | infty =>
        rw [OnePoint.affineChart_source] at hx
        exact absurd rfl hx
      | coe u => simp [OnePoint.affineChart_coe]

/-- Folded holomorphic unit-disk coordinate on `{w : OnePoint ℂ | radVal w < 1}`: agrees with
`affineChart` on the open southern hemisphere `{‖z‖ < 1}` and with `invChart` on the open northern
hemisphere `{∞} ∪ {1 < ‖z‖}`. -/
@[expose] def foldUnit (w : OnePoint ℂ) : ℂ :=
  OnePoint.rec 0 (fun z : ℂ ↦ if ‖z‖ < 1 then z else if 1 < ‖z‖ then z⁻¹ else 0) w

@[simp] lemma foldUnit_infty : foldUnit ∞ = 0 := rfl

lemma foldUnit_coe_of_lt_one {z : ℂ} (hz : ‖z‖ < 1) : foldUnit (z : OnePoint ℂ) = z := by
  change (if ‖z‖ < 1 then z else if 1 < ‖z‖ then z⁻¹ else 0) = z
  simp [hz]

lemma foldUnit_coe_of_gt_one {z : ℂ} (hz : 1 < ‖z‖) : foldUnit (z : OnePoint ℂ) = z⁻¹ := by
  change (if ‖z‖ < 1 then z else if 1 < ‖z‖ then z⁻¹ else 0) = z⁻¹
  have hnot : ¬ ‖z‖ < 1 := not_lt.mpr hz.le
  simp [hnot, hz]

lemma norm_foldUnit_of_radVal_lt_one {w : OnePoint ℂ} (hw : radVal w < 1) :
    ‖foldUnit w‖ = radVal w := by
  rcases (radVal_lt_one_iff w).mp hw with rfl | ⟨z, rfl, hlt | hgt⟩
  · simp
  · rw [foldUnit_coe_of_lt_one hlt, radVal_coe_of_lt_one hlt]
  · rw [foldUnit_coe_of_gt_one hgt, radVal_coe_of_gt_one hgt, norm_inv]

lemma foldUnit_eq_zero_iff_of_radVal_lt_one {w : OnePoint ℂ} (hw : radVal w < 1) :
    foldUnit w = 0 ↔ w = ((0 : ℂ) : OnePoint ℂ) ∨ w = ∞ := by
  rw [← norm_eq_zero, norm_foldUnit_of_radVal_lt_one hw, radVal_eq_zero_iff]

lemma foldUnit_eventuallyEq_affineChart {z : ℂ} (hz : ‖z‖ < 1) :
    foldUnit =ᶠ[𝓝 (z : OnePoint ℂ)] affineChart := by
  have hopen : IsOpen (affineChart.source ∩ affineChart ⁻¹' ball (0 : ℂ) 1) :=
    affineChart.continuousOn.isOpen_inter_preimage affineChart.open_source isOpen_ball
  have hmem : (z : OnePoint ℂ) ∈ affineChart.source ∩ affineChart ⁻¹' ball (0 : ℂ) 1 :=
    ⟨by rw [OnePoint.affineChart_source]; exact OnePoint.coe_ne_infty z,
      by simpa [OnePoint.affineChart_coe, Metric.mem_ball] using hz⟩
  filter_upwards [hopen.mem_nhds hmem] with x hx
  cases x with
  | infty =>
    rw [OnePoint.affineChart_source] at hx
    exact absurd rfl hx.1
  | coe u =>
    have hu : ‖u‖ < 1 := by simpa [OnePoint.affineChart_coe, Metric.mem_ball] using hx.2
    rw [foldUnit_coe_of_lt_one hu, OnePoint.affineChart_coe]

lemma foldUnit_eventuallyEq_invChart {w : OnePoint ℂ}
    (hw : w = ∞ ∨ ∃ z : ℂ, w = (z : OnePoint ℂ) ∧ 1 < ‖z‖) :
    foldUnit =ᶠ[𝓝 w] invChart := by
  have hopen : IsOpen (invChart.source ∩ invChart ⁻¹' ball (0 : ℂ) 1) :=
    invChart.continuousOn.isOpen_inter_preimage invChart.open_source isOpen_ball
  have hmem : w ∈ invChart.source ∩ invChart ⁻¹' ball (0 : ℂ) 1 := by
    rcases hw with rfl | ⟨z, rfl, hgt⟩
    · exact ⟨by rw [OnePoint.invChart_source]; exact (OnePoint.coe_ne_infty 0).symm,
        by simp [OnePoint.invChart_infty]⟩
    · have hz0 : z ≠ 0 := by intro h; subst h; rw [norm_zero] at hgt; linarith
      exact ⟨by rw [OnePoint.invChart_source]; exact fun h ↦ hz0 (OnePoint.coe_injective h),
        by simpa [OnePoint.invChart_coe, Metric.mem_ball, norm_inv] using inv_lt_one_of_one_lt₀ hgt⟩
  filter_upwards [hopen.mem_nhds hmem] with x hx
  cases x with
  | infty => simp [OnePoint.invChart_infty]
  | coe u =>
    have hu0 : u ≠ 0 := by
      intro h; subst h; rw [OnePoint.invChart_source] at hx; exact hx.1 rfl
    have huinv : ‖u⁻¹‖ < 1 := by simpa [OnePoint.invChart_coe, Metric.mem_ball] using hx.2
    have hu_gt : 1 < ‖u‖ := by
      rw [norm_inv] at huinv
      exact (inv_lt_one_iff₀.mp huinv).resolve_left (not_le.mpr (norm_pos_iff.mpr hu0))
    rw [foldUnit_coe_of_gt_one hu_gt, OnePoint.invChart_coe]

/-- On `{z ∈ U | radVal (f z) < 1}`, any spherical developing map `IsSphericalDevMap ρ f U`
composes with `foldUnit` to a holomorphic map reproducing both the spherical metric density `ρ` and
the quadratic differential `quadDiffOfDev f`. -/
lemma IsSphericalDevMap.foldUnit_spec {ρ : ℂ → ℝ} {f : ℂ → OnePoint ℂ} {U : Set ℂ} {z : ℂ}
    (hUo : IsOpen U) (hf : IsSphericalDevMap ρ f U) (hz : z ∈ U) (hr : radVal (f z) < 1) :
    DifferentiableAt ℂ (foldUnit ∘ f) z ∧
    roundSphereDensity (foldUnit (f z)) * ‖deriv (foldUnit ∘ f) z‖ ^ 2 = ρ z ∧
    (0 < ρ z → deriv (foldUnit ∘ f) z ≠ 0) ∧
    (foldUnit (f z) ≠ 0 →
      quadDiffOfDev f z = -(1 / (4 * (Real.pi : ℂ) ^ 2)) *
        (deriv (foldUnit ∘ f) z / foldUnit (f z)) ^ 2) := by
  have hcont : ContinuousAt f z := (hf.1.mdifferentiableAt (hUo.mem_nhds hz)).continuousAt
  rcases (radVal_lt_one_iff (f z)).mp hr with hinf | ⟨w, hfw, hlt | hgt⟩
  · -- `f z = ∞`: `foldUnit ∘ f =ᶠ[𝓝 z] invChart ∘ f`.
    have hev : (foldUnit ∘ f) =ᶠ[𝓝 z] (invChart ∘ f) :=
      hcont.eventually (foldUnit_eventuallyEq_invChart (Or.inl hinf))
    have hd_inv : DifferentiableAt ℂ (invChart ∘ f) z := hf.differentiableAt_inv hUo hz hinf
    have hd : DifferentiableAt ℂ (foldUnit ∘ f) z := hd_inv.congr_of_eventuallyEq hev
    have hdens : roundSphereDensity (foldUnit (f z)) * ‖deriv (foldUnit ∘ f) z‖ ^ 2 = ρ z := by
      rw [hev.deriv_eq, hinf, foldUnit_infty, roundSphereDensity_def]
      simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero,
        one_pow, div_one]
      exact hf.2.2 z hz hinf
    refine ⟨hd, hdens, fun hρ h0 ↦ ?_, fun hne ↦ absurd (by rw [hinf, foldUnit_infty]) hne⟩
    rw [h0, norm_zero, zero_pow two_ne_zero, mul_zero] at hdens
    linarith
  · -- `f z = coe w` with `‖w‖ < 1`: `foldUnit ∘ f =ᶠ[𝓝 z] affineChart ∘ f`.
    have hne_inf : f z ≠ ∞ := by rw [hfw]; exact OnePoint.coe_ne_infty w
    have hfe : foldUnit =ᶠ[𝓝 (f z)] affineChart := by
      rw [hfw]; exact foldUnit_eventuallyEq_affineChart hlt
    have hev : (foldUnit ∘ f) =ᶠ[𝓝 z] (affineChart ∘ f) := hcont.eventually hfe
    have hd_aff : DifferentiableAt ℂ (affineChart ∘ f) z :=
      hf.differentiableAt_affine hUo hz hne_inf
    have hd : DifferentiableAt ℂ (foldUnit ∘ f) z := hd_aff.congr_of_eventuallyEq hev
    have hval : foldUnit (f z) = affineChart (f z) := hev.self_of_nhds
    have hdens : roundSphereDensity (foldUnit (f z)) * ‖deriv (foldUnit ∘ f) z‖ ^ 2 = ρ z := by
      rw [hval, hev.deriv_eq]; exact hf.2.1 z hz hne_inf
    refine ⟨hd, hdens, fun hρ h0 ↦ ?_, fun _ ↦ ?_⟩
    · rw [h0, norm_zero, zero_pow two_ne_zero, mul_zero] at hdens; linarith
    · change -(1 / (4 * (Real.pi : ℂ) ^ 2)) *
          (deriv (affineChart ∘ f) z / affineChart (f z)) ^ 2 =
        -(1 / (4 * (Real.pi : ℂ) ^ 2)) * (deriv (foldUnit ∘ f) z / foldUnit (f z)) ^ 2
      rw [hval, hev.deriv_eq]
  · -- `f z = coe w` with `1 < ‖w‖`: `foldUnit ∘ f =ᶠ[𝓝 z] invChart ∘ f`.
    have hw0 : w ≠ 0 := by intro h; subst h; rw [norm_zero] at hgt; linarith
    have hne_inf : f z ≠ ∞ := by rw [hfw]; exact OnePoint.coe_ne_infty w
    have hne_zero : f z ≠ ((0 : ℂ) : OnePoint ℂ) := by
      rw [hfw]; exact fun h ↦ hw0 (OnePoint.coe_injective h)
    have hev : (foldUnit ∘ f) =ᶠ[𝓝 z] (invChart ∘ f) :=
      hcont.eventually (foldUnit_eventuallyEq_invChart (Or.inr ⟨w, hfw, hgt⟩))
    have hd_aff : DifferentiableAt ℂ (affineChart ∘ f) z :=
      hf.differentiableAt_affine hUo hz hne_inf
    have haff_z : (affineChart ∘ f) z = w := by simp [hfw]
    have hev_inv : (invChart ∘ f) =ᶠ[𝓝 z] fun t ↦ ((affineChart ∘ f) t)⁻¹ := by
      filter_upwards [hcont.eventually (isOpen_ne.mem_nhds hne_inf),
        hcont.eventually (isOpen_ne.mem_nhds hne_zero)] with t htinf ht0
      cases hft : f t with
      | infty => exact absurd hft htinf
      | coe u => simp [hft, OnePoint.invChart_coe, OnePoint.affineChart_coe]
    have hinv_has : HasDerivAt (fun t ↦ ((affineChart ∘ f) t)⁻¹)
        (-(deriv (affineChart ∘ f) z) / w ^ 2) z := by
      have h1 := hd_aff.hasDerivAt.inv (by rw [haff_z]; exact hw0)
      rw [haff_z] at h1
      exact h1
    have hder_eq : deriv (foldUnit ∘ f) z = -(deriv (affineChart ∘ f) z) / w ^ 2 := by
      rw [hev.deriv_eq, hev_inv.deriv_eq, hinv_has.deriv]
    have hd : DifferentiableAt ℂ (foldUnit ∘ f) z :=
      hinv_has.differentiableAt.congr_of_eventuallyEq (hev.trans hev_inv)
    have hval : foldUnit (f z) = w⁻¹ := by rw [hfw, foldUnit_coe_of_gt_one hgt]
    have hdens : roundSphereDensity (foldUnit (f z)) * ‖deriv (foldUnit ∘ f) z‖ ^ 2 = ρ z := by
      rw [hval, ← hf.2.1 z hz hne_inf, hfw, OnePoint.affineChart_coe, hder_eq,
        roundSphereDensity_def, roundSphereDensity_def, norm_div, norm_neg, norm_pow, norm_inv]
      have hnw : ‖w‖ ≠ 0 := norm_ne_zero_iff.mpr hw0
      have hden1 : 1 + ‖w‖ ^ 2 ≠ 0 := by positivity
      have hden2 : 1 + (‖w‖⁻¹) ^ 2 ≠ 0 := by positivity
      field_simp [hnw, hden1, hden2]
      ring
    refine ⟨hd, hdens, fun hρ h0 ↦ ?_, fun _ ↦ ?_⟩
    · rw [h0, norm_zero, zero_pow two_ne_zero, mul_zero] at hdens; linarith
    · change -(1 / (4 * (Real.pi : ℂ) ^ 2)) *
          (deriv (affineChart ∘ f) z / affineChart (f z)) ^ 2 =
        -(1 / (4 * (Real.pi : ℂ) ^ 2)) * (deriv (foldUnit ∘ f) z / foldUnit (f z)) ^ 2
      rw [hval, hfw, OnePoint.affineChart_coe, hder_eq]
      congr 1
      have hquot : (-(deriv (affineChart ∘ f) z) / w ^ 2) / w⁻¹ =
          -(deriv (affineChart ∘ f) z / w) := by field_simp [hw0]
      rw [hquot, neg_sq]

/-! ### 2. Complex Rigidity and Local Holomorphic Inverse Lemmas -/

/-- A holomorphic function on an open set `U ⊆ ℂ` with constant modulus `1` has identically zero
derivative on `U`. -/
lemma deriv_eq_zero_of_norm_const {U : Set ℂ} (hUo : IsOpen U) {k : ℂ → ℂ}
    (hk : DifferentiableOn ℂ k U) (hnorm : ∀ z ∈ U, ‖k z‖ = 1) :
    ∀ z ∈ U, deriv k z = 0 := by
  intro z hz
  have hkd : DifferentiableAt ℂ k z := hk.differentiableAt (hUo.mem_nhds hz)
  set d := deriv k z
  have hre_dir (v : ℂ) : (k z).re * (v * d).re + (k z).im * (v * d).im = 0 := by
    let γ : ℝ → ℂ := fun t ↦ z + (t : ℂ) * v
    have hγ_d : HasDerivAt γ v 0 := by
      have h1 := ((Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).mul_const v).const_add z
      simpa [γ, Complex.ofRealCLM_apply] using h1
    have hγ0 : γ 0 = z := by simp [γ]
    have hkγ : HasDerivAt (k ∘ γ) (v * d) 0 := by
      have hf : HasFDerivAt k
          (((1 : ℂ →L[ℂ] ℂ).smulRight d).restrictScalars ℝ) (γ 0) := by
        rw [hγ0]; exact hkd.hasDerivAt.hasFDerivAt.restrictScalars ℝ
      have hcomp := hf.comp_hasDerivAt (0 : ℝ) hγ_d
      simpa [ContinuousLinearMap.smulRight_apply] using hcomp
    have hre_d : HasDerivAt (fun t : ℝ ↦ (k (γ t)).re) (v * d).re 0 :=
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 hkγ
    have him_d : HasDerivAt (fun t : ℝ ↦ (k (γ t)).im) (v * d).im 0 :=
      Complex.imCLM.hasFDerivAt.comp_hasDerivAt 0 hkγ
    have hsq_d : HasDerivAt (fun t : ℝ ↦ (k (γ t)).re ^ 2 + (k (γ t)).im ^ 2)
        (2 * (k z).re * (v * d).re + 2 * (k z).im * (v * d).im) 0 := by
      have h1 := (hre_d.pow 2).add (him_d.pow 2)
      simp only [hγ0] at h1
      convert h1 using 1; ring
    have hev : (fun t : ℝ ↦ (k (γ t)).re ^ 2 + (k (γ t)).im ^ 2) =ᶠ[𝓝 (0 : ℝ)] fun _ ↦ (1 : ℝ) := by
      have hcontγ : ContinuousAt γ 0 := hγ_d.continuousAt
      filter_upwards [hcontγ.preimage_mem_nhds (hUo.mem_nhds (by rwa [hγ0]))] with t ht
      have h1 := hnorm (γ t) ht
      have h2 : (k (γ t)).re ^ 2 + (k (γ t)).im ^ 2 = ‖k (γ t)‖ ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]; ring
      rw [h2, h1, one_pow]
    have h0 : HasDerivAt (fun t : ℝ ↦ (k (γ t)).re ^ 2 + (k (γ t)).im ^ 2) 0 0 :=
      (hasDerivAt_const (0 : ℝ) (1 : ℝ)).congr_of_eventuallyEq hev
    have heq := hsq_d.unique h0
    linarith
  have h1 := hre_dir 1
  have h2 := hre_dir I
  simp only [one_mul, Complex.I_mul_re, Complex.I_mul_im] at h1 h2
  have hn1 : (k z).re ^ 2 + (k z).im ^ 2 = 1 := by
    have h := hnorm z hz
    rw [sq, sq, ← Complex.normSq_apply, ← Complex.sq_norm, h, one_pow]
  have hd_re : d.re = 0 := by
    linear_combination -d.re * hn1 + (k z).re * h1 + (k z).im * h2
  have hd_im : d.im = 0 := by
    linear_combination -d.im * hn1 + (k z).im * h1 - (k z).re * h2
  exact Complex.ext hd_re hd_im

/-- Rigidity on a disk: if `h` is holomorphic on `ball w₀ δ` (`δ > 0`) and satisfies
`‖h w‖ = ‖w‖` everywhere on `ball w₀ δ`, then `h w = c * w` for a constant `c` with `‖c‖ = 1`. -/
lemma holo_eq_const_mul_id_of_norm_eq_norm {w₀ : ℂ} {δ : ℝ} (hδ : 0 < δ) {h : ℂ → ℂ}
    (hh : DifferentiableOn ℂ h (ball w₀ δ)) (hnorm : ∀ w ∈ ball w₀ δ, ‖h w‖ = ‖w‖) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ w ∈ ball w₀ δ, h w = c * w := by
  by_cases hw₀ : w₀ = 0
  · subst hw₀
    have hh0 : h 0 = 0 := by
      have := hnorm 0 (mem_ball_self hδ)
      simpa using this
    let k : ℂ → ℂ := dslope h 0
    have hk_diff : DifferentiableOn ℂ k (ball 0 δ) :=
      (Complex.differentiableOn_dslope (Metric.ball_mem_nhds 0 hδ)).mpr hh
    have hk_norm_ne : ∀ w ∈ ball (0 : ℂ) δ, w ≠ 0 → ‖k w‖ = 1 := by
      intro w hw hw0
      have hkw : k w = h w / w := by
        simp [k, dslope_of_ne _ hw0, slope_def_field, hh0]
      rw [hkw, norm_div, hnorm w hw, div_self (norm_ne_zero_iff.mpr hw0)]
    have hk_norm : ∀ w ∈ ball (0 : ℂ) δ, ‖k w‖ = 1 := by
      intro w hw
      by_cases hw0 : w = 0
      · subst hw0
        have hcont : ContinuousAt (fun t : ℂ ↦ ‖k t‖) 0 :=
          continuous_norm.continuousAt.comp
            (hk_diff.differentiableAt (Metric.ball_mem_nhds 0 hδ)).continuousAt
        have hev : (fun t : ℂ ↦ ‖k t‖) =ᶠ[𝓝[≠] (0 : ℂ)] fun _ ↦ (1 : ℝ) := by
          filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds 0 hδ), self_mem_nhdsWithin]
            with t ht ht0
          exact hk_norm_ne t ht ht0
        exact tendsto_nhds_unique (hcont.tendsto.mono_left nhdsWithin_le_nhds)
          (tendsto_const_nhds.congr' hev.symm)
      · exact hk_norm_ne w hw hw0
    have hder0 : ∀ w ∈ ball (0 : ℂ) δ, deriv k w = 0 :=
      deriv_eq_zero_of_norm_const isOpen_ball hk_diff hk_norm
    refine ⟨k 0, hk_norm 0 (mem_ball_self hδ), fun w hw ↦ ?_⟩
    have hkw_eq : k w = k 0 :=
      isOpen_ball.is_const_of_deriv_eq_zero (convex_ball (0 : ℂ) δ).isPreconnected
        hk_diff hder0 hw (mem_ball_self hδ)
    have h1 := sub_smul_dslope h 0 w
    simp only [sub_zero, hh0, smul_eq_mul] at h1
    change w * k w = h w at h1
    rw [← h1, hkw_eq, mul_comm]
  · let r : ℝ := min δ ‖w₀‖
    have hr : 0 < r := lt_min hδ (norm_pos_iff.mpr hw₀)
    have hr_sub : ball w₀ r ⊆ ball w₀ δ := Metric.ball_subset_ball (min_le_left _ _)
    have hne_ball : ∀ w ∈ ball w₀ r, w ≠ 0 := by
      intro w hw h0
      subst h0
      have hdist : ‖w₀‖ < r := by simpa [Metric.mem_ball, dist_eq_norm] using hw
      linarith [min_le_right δ ‖w₀‖]
    let k : ℂ → ℂ := fun w ↦ h w / w
    have hk_diff : DifferentiableOn ℂ k (ball w₀ r) :=
      (hh.mono hr_sub).div differentiableOn_id hne_ball
    have hk_norm : ∀ w ∈ ball w₀ r, ‖k w‖ = 1 := by
      intro w hw
      rw [show k w = h w / w from rfl, norm_div, hnorm w (hr_sub hw),
        div_self (norm_ne_zero_iff.mpr (hne_ball w hw))]
    have hder0 : ∀ w ∈ ball w₀ r, deriv k w = 0 :=
      deriv_eq_zero_of_norm_const isOpen_ball hk_diff hk_norm
    refine ⟨k w₀, hk_norm w₀ (mem_ball_self hr), fun w hw ↦ ?_⟩
    have hev : h =ᶠ[𝓝 w₀] fun t ↦ k w₀ * t := by
      filter_upwards [Metric.ball_mem_nhds w₀ hr] with t ht
      have hkt : k t = k w₀ :=
        isOpen_ball.is_const_of_deriv_eq_zero (convex_ball w₀ r).isPreconnected
          hk_diff hder0 ht (mem_ball_self hr)
      have h1 : h t / t = k w₀ := hkt
      exact (div_eq_iff (hne_ball t ht)).mp h1
    have hhan : AnalyticOnNhd ℂ h (ball w₀ δ) := hh.analyticOnNhd isOpen_ball
    have hlin : AnalyticOnNhd ℂ (fun t ↦ k w₀ * t) (ball w₀ δ) :=
      fun _ _ ↦ analyticAt_const.mul analyticAt_id
    exact hhan.eqOn_of_preconnected_of_eventuallyEq hlin (convex_ball w₀ δ).isPreconnected
      (mem_ball_self hδ) hev hw

/-- Local holomorphic inverse theorem packaged for open subsets of `ℂ`. -/
lemma exists_holo_local_inv {U : Set ℂ} (hUo : IsOpen U) {z₀ : ℂ} (hz₀ : z₀ ∈ U) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f U) (hder : deriv f z₀ ≠ 0) :
    ∃ (V : Set ℂ) (δ : ℝ) (g : ℂ → ℂ),
      IsOpen V ∧ z₀ ∈ V ∧ V ⊆ U ∧ 0 < δ ∧
      MapsTo f V (ball (f z₀) δ) ∧ MapsTo g (ball (f z₀) δ) V ∧
      LeftInvOn g f V ∧ RightInvOn g f (ball (f z₀) δ) ∧
      DifferentiableOn ℂ g (ball (f z₀) δ) := by
  have hf_an : AnalyticAt ℂ f z₀ := (hf.analyticOnNhd hUo) z₀ hz₀
  have hf_strict : HasStrictDerivAt f (deriv f z₀) z₀ := hf_an.hasStrictDerivAt
  let L : ℂ ≃L[ℂ] ℂ := ContinuousLinearEquiv.unitsEquivAut ℂ (Units.mk0 (deriv f z₀) hder)
  have hstrictF : HasStrictFDerivAt f (L : ℂ →L[ℂ] ℂ) z₀ := by
    convert hf_strict.hasStrictFDerivAt using 1
    exact ContinuousLinearMap.ext fun x ↦ by simp [L]
  let e := hstrictF.toOpenPartialHomeomorph f
  have hz0_src : z₀ ∈ e.source := hstrictF.mem_toOpenPartialHomeomorph_source
  have hfz0_tgt : f z₀ ∈ e.target := hstrictF.image_mem_toOpenPartialHomeomorph_target
  have he_symm_z0 : e.symm (f z₀) = z₀ := e.left_inv hz0_src
  have hU_der : IsOpen (U ∩ {z : ℂ | deriv f z ≠ 0}) :=
    (hf.deriv hUo).continuousOn.isOpen_inter_preimage hUo isOpen_ne
  have htgt_nhds : e.target ∩ e.symm ⁻¹' (e.source ∩ (U ∩ {z : ℂ | deriv f z ≠ 0})) ∈ 𝓝 (f z₀) := by
    refine Filter.inter_mem (e.open_target.mem_nhds hfz0_tgt) ?_
    exact (e.continuousAt_symm hfz0_tgt).preimage_mem_nhds
      ((e.open_source.inter hU_der).mem_nhds
        ⟨by rw [he_symm_z0]; exact hz0_src, by rw [he_symm_z0]; exact ⟨hz₀, hder⟩⟩)
  obtain ⟨δ, hδ, hballδ⟩ := Metric.mem_nhds_iff.mp htgt_nhds
  let V : Set ℂ := e.symm '' ball (f z₀) δ
  have hV_eq : V = e.source ∩ f ⁻¹' ball (f z₀) δ := by
    ext z
    simp only [V, mem_image, mem_inter_iff, mem_preimage]
    constructor
    · rintro ⟨u, hu, rfl⟩
      refine ⟨(hballδ hu).2.1, ?_⟩
      change e (e.symm u) ∈ ball (f z₀) δ
      rw [e.right_inv (hballδ hu).1]; exact hu
    · rintro ⟨hzs, hzf⟩
      exact ⟨f z, hzf, by change e.symm (e z) = z; exact e.left_inv hzs⟩
  have hV_open : IsOpen V := by
    rw [hV_eq]; exact e.continuousOn.isOpen_inter_preimage e.open_source isOpen_ball
  have hV_sub_U : V ⊆ U := by
    rintro z ⟨u, hu, rfl⟩; exact (hballδ hu).2.2.1
  have hV_sub_src : V ⊆ e.source := by
    rintro z ⟨u, hu, rfl⟩; exact (hballδ hu).2.1
  have hz0_V : z₀ ∈ V := by
    rw [hV_eq]; exact ⟨hz0_src, mem_ball_self hδ⟩
  have hg_diff : DifferentiableOn ℂ e.symm (ball (f z₀) δ) := by
    intro u hu
    have hvu_U : e.symm u ∈ U := (hballδ hu).2.2.1
    have hvu_der : deriv f (e.symm u) ≠ 0 := (hballδ hu).2.2.2
    have hfd_u : HasDerivAt f (deriv f (e.symm u)) (e.symm u) :=
      (hf.differentiableAt (hUo.mem_nhds hvu_U)).hasDerivAt
    have hev_r : f ∘ e.symm =ᶠ[𝓝 u] id :=
      Filter.mem_of_superset (e.open_target.mem_nhds (hballδ hu).1) fun t ht ↦ e.right_inv ht
    have hcont_symm : ContinuousAt e.symm u := e.continuousAt_symm (hballδ hu).1
    exact (hfd_u.of_local_left_inverse hcont_symm hvu_der
      hev_r).differentiableAt.differentiableWithinAt
  refine ⟨V, δ, e.symm, hV_open, hz0_V, hV_sub_U, hδ, ?_, ?_, ?_, ?_, hg_diff⟩
  · intro z hz; rw [hV_eq] at hz; exact hz.2
  · intro u hu; exact ⟨u, hu, rfl⟩
  · intro z hz; exact e.left_inv (hV_sub_src hz)
  · intro u hu; exact e.right_inv (hballδ hu).1

/-! ### 3. Global Continuous Radial Function `SlitDevAtlas.rad` and Dense Open `radOmega` -/

namespace SlitDevAtlas

variable {g : FourThreePiConeMetric} (B : SlitDevAtlas g)

/-- Global radial coordinate `B.rad : OnePoint ℂ → ℝ` of a normalized `SlitDevAtlas g`. -/
@[expose] def rad (x : OnePoint ℂ) : ℝ := by
  classical
  exact OnePoint.rec (radVal (B.gInf 0))
    (fun z : ℂ ↦
      if z ∈ slitPlaneOf B.s B.u then radVal (B.f z)
      else if h : ∃ i : Fin 4, z ∈ coneHalfStrip (B.s i) (B.u i) B.ε then
        radVal (B.H (Classical.choose h) z)
      else 1) x

lemma rad_infty : B.rad ∞ = radVal (B.gInf 0) := rfl

lemma rad_coe_of_mem_slitPlane {z : ℂ} (hz : z ∈ slitPlaneOf B.s B.u) :
    B.rad (z : OnePoint ℂ) = radVal (B.f z) := by
  classical
  change (if z ∈ slitPlaneOf B.s B.u then radVal (B.f z) else _) = _
  simp [hz]

lemma rad_coe_of_mem_halfStrip (hR : ∀ i, IsDiagOrAntiDiagSU2 (B.R i))
    {i : Fin 4} {z : ℂ} (hz : z ∈ coneHalfStrip (B.s i) (B.u i) B.ε) :
    B.rad (z : OnePoint ℂ) = radVal (B.H i z) := by
  classical
  by_cases hsl : z ∈ slitPlaneOf B.s B.u
  · rw [B.rad_coe_of_mem_slitPlane hsl]
    rcases B.halfStrip_inter_slitPlane_eq i hz hsl with hpos | hneg
    · rw [B.H_eq_f_pos i z hpos]
    · rw [B.f_eq_R_H_neg i z hneg, radVal_smul_of_diagOrAntiDiag (hR i)]
  · have hex : ∃ j : Fin 4, z ∈ coneHalfStrip (B.s j) (B.u j) B.ε := ⟨i, hz⟩
    change (if z ∈ slitPlaneOf B.s B.u then radVal (B.f z)
      else if h : ∃ j : Fin 4, z ∈ coneHalfStrip (B.s j) (B.u j) B.ε then
        radVal (B.H (Classical.choose h) z) else 1) = radVal (B.H i z)
    simp only [hsl, hex, ↓reduceIte, ↓reduceDIte]
    have hch : Classical.choose hex = i := by
      by_contra hne
      exact Set.disjoint_left.mp (B.disjoint_coneHalfStrip hne) (Classical.choose_spec hex) hz
    rw [hch]

lemma rad_s (i : Fin 4) : B.rad (B.s i : OnePoint ℂ) = 1 := by
  classical
  have hnotH : ¬ ∃ j : Fin 4, B.s i ∈ coneHalfStrip (B.s j) (B.u j) B.ε := by
    rintro ⟨j, hj⟩; exact B.s_notMem_coneHalfStrip i j hj
  change (if B.s i ∈ slitPlaneOf B.s B.u then _
    else if h : ∃ j : Fin 4, B.s i ∈ coneHalfStrip (B.s j) (B.u j) B.ε then _ else 1) = 1
  simp [B.s_notMem_slitPlane i, hnotH]

lemma rad_nonneg (x : OnePoint ℂ) : 0 ≤ B.rad x := by
  classical
  cases x with
  | infty => exact radVal_nonneg _
  | coe z =>
    change 0 ≤ if z ∈ slitPlaneOf B.s B.u then radVal (B.f z)
      else if h : ∃ j : Fin 4, z ∈ coneHalfStrip (B.s j) (B.u j) B.ε then
        radVal (B.H (Classical.choose h) z) else 1
    split_ifs
    · exact radVal_nonneg _
    · exact radVal_nonneg _
    · exact zero_le_one

lemma rad_le_one (x : OnePoint ℂ) : B.rad x ≤ 1 := by
  classical
  cases x with
  | infty => exact radVal_le_one _
  | coe z =>
    change (if z ∈ slitPlaneOf B.s B.u then radVal (B.f z)
      else if h : ∃ j : Fin 4, z ∈ coneHalfStrip (B.s j) (B.u j) B.ε then
        radVal (B.H (Classical.choose h) z) else 1) ≤ 1
    split_ifs
    · exact radVal_le_one _
    · exact radVal_le_one _
    · exact le_refl 1

lemma rad_eq_zero_iff (hR : ∀ i, IsDiagOrAntiDiagSU2 (B.R i)) (x : OnePoint ℂ) :
    B.rad x = 0 ↔ B.IsPolar x := by
  cases x with
  | infty => rw [B.rad_infty, radVal_eq_zero_iff, B.isPolar_infty_iff]
  | coe z =>
    rcases B.mem_slitPlane_or_halfStrip_or_s z with hsl | ⟨i, hzH⟩ | ⟨i, rfl⟩
    · rw [B.rad_coe_of_mem_slitPlane hsl, radVal_eq_zero_iff, B.isPolar_coe_of_mem_slitPlane hsl]
    · rw [B.rad_coe_of_mem_halfStrip hR hzH, radVal_eq_zero_iff,
        B.isPolar_coe_of_mem_halfStrip hR hzH]
    · rw [B.rad_s i]
      exact ⟨fun h ↦ absurd h one_ne_zero, fun h ↦ absurd h (B.not_isPolar_s i)⟩

/-- Near `∞`, `B.rad (invChart.symm w) = radVal (B.gInf w)`. -/
lemma rad_invChart_symm_far (h0 : B.aInf 0 = 1) (hR : ∀ i, IsDiagOrAntiDiagSU2 (B.R i))
    {w : ℂ} (hw : ‖w‖ < B.effRadius⁻¹) :
    B.rad (invChart.symm w) = radVal (B.gInf w) := by
  by_cases hw0 : w = 0
  · subst hw0; rw [OnePoint.invChart_symm_zero, B.rad_infty]
  · rw [OnePoint.invChart_symm_of_ne_zero hw0]
    have hAinf := B.isDiagOrAntiDiag_A_inf h0 hR
    have hnorm_inv : B.effRadius < ‖w⁻¹‖ := by
      rw [norm_inv]
      have hnw : 0 < ‖w‖ := norm_pos_iff.mpr hw0
      calc B.effRadius = (B.effRadius⁻¹)⁻¹ := (inv_inv _).symm
        _ < ‖w‖⁻¹ := (inv_lt_inv₀ (inv_pos.mpr B.effRadius_pos) hnw).mpr hw
    obtain ⟨_, _, hchart⟩ := B.far_field_chart_eq hnorm_inv
    rcases hchart with ⟨hsl, k, hev⟩ | ⟨i, hzH, hev⟩
    · have hself : B.f w⁻¹ = B.aInf k • B.gInf w := by simpa using hev.self_of_nhds
      rw [B.rad_coe_of_mem_slitPlane hsl, hself, radVal_smul_of_diagOrAntiDiag (hAinf k)]
    · have hself : B.H i w⁻¹ = B.aInf i • B.gInf w := by simpa using hev.self_of_nhds
      rw [B.rad_coe_of_mem_halfStrip hR hzH, hself, radVal_smul_of_diagOrAntiDiag (hAinf i)]

/-- On a punctured ball around `B.s i`, `B.rad (B.s i + exp w) = radVal (B.fLoc i w)`. -/
private lemma rad_at_add_exp (hR : ∀ i, IsDiagOrAntiDiagSU2 (B.R i)) (i : Fin 4)
    {w : ℂ} (hre : w.re < Real.log B.ε) (hlo : B.θ i ≤ w.im) (hhi : w.im < B.θ i + 2 * Real.pi) :
    B.rad ((B.s i + Complex.exp w : ℂ) : OnePoint ℂ) = radVal (B.fLoc i w) := by
  rcases eq_or_lt_of_le hlo with hθeq | hθlt
  · have hzH : B.s i + Complex.exp w ∈ coneHalfStrip (B.s i) (B.u i) B.ε := by
      have hexp : (B.s i + Complex.exp w - B.s i) * star (B.u i) = (Real.exp w.re : ℂ) := by
        rw [add_sub_cancel_left, B.u_eq i, Complex.star_def, ← Complex.exp_conj]
        simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, ← Complex.exp_add]
        rw [Complex.ofReal_exp]
        congr 1; apply Complex.ext <;> simp [hθeq]
      change 0 < ((B.s i + Complex.exp w - B.s i) * star (B.u i)).re ∧
        |((B.s i + Complex.exp w - B.s i) * star (B.u i)).im| < B.ε
      rw [hexp]
      exact ⟨by simpa only [Complex.ofReal_re] using Real.exp_pos w.re,
        by simpa only [Complex.ofReal_im, abs_zero] using B.ε_pos⟩
    have hF_eq : B.fLoc i w = B.H i (B.s i + Complex.exp w) :=
      B.F_loc_eq_H i w hre (by rw [← hθeq, sub_self, abs_zero]; positivity)
    rw [B.rad_coe_of_mem_halfStrip hR hzH, hF_eq]
  · have hzS : B.s i + Complex.exp w ∈ slitPlaneOf B.s B.u := B.add_exp_mem_slitPlane hre hθlt hhi
    have hF_eq : B.fLoc i w = B.f (B.s i + Complex.exp w) := B.F_loc_eq_f i w hre hθlt hhi
    rw [B.rad_coe_of_mem_slitPlane hzS, hF_eq]

/-- Helper: every `z ∈ ball (B.s i) r \ {B.s i}` can be written as `B.s i + exp w` with
`w.re < log r` and `B.θ i ≤ w.im < B.θ i + 2π`. -/
private lemma exists_log_cone (i : Fin 4) {r : ℝ} {z : ℂ} (hz : z ∈ ball (B.s i) r)
    (hne : z ≠ B.s i) :
    ∃ w : ℂ, B.s i + Complex.exp w = z ∧ w.re < Real.log r ∧
      B.θ i ≤ w.im ∧ w.im < B.θ i + 2 * Real.pi := by
  have hsub : z - B.s i ≠ 0 := sub_ne_zero.mpr hne
  have hnorm_pos : 0 < ‖z - B.s i‖ := norm_pos_iff.mpr hsub
  have hnorm_lt : ‖z - B.s i‖ < r := by simpa [Metric.mem_ball, dist_eq_norm] using hz
  let α₀ : ℝ := Complex.arg (z - B.s i)
  let α : ℝ := if B.θ i ≤ α₀ then α₀ else α₀ + 2 * Real.pi
  have hα_lo : B.θ i ≤ α := by
    by_cases h : B.θ i ≤ α₀
    · simp [α, h]
    · simp only [α, h, ↓reduceIte]
      linarith [Complex.neg_pi_lt_arg (z - B.s i), (B.θ_mem i).2]
  have hα_hi : α < B.θ i + 2 * Real.pi := by
    by_cases h : B.θ i ≤ α₀
    · simp only [α, h, ↓reduceIte]
      linarith [Complex.arg_le_pi (z - B.s i), (B.θ_mem i).1]
    · simp only [α, h, ↓reduceIte]; push Not at h; linarith
  refine ⟨(Real.log ‖z - B.s i‖ : ℂ) + (α : ℂ) * I, ?_, ?_, ?_, ?_⟩
  · rw [Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log hnorm_pos]
    have hexp : Complex.exp ((α : ℂ) * I) = Complex.exp ((α₀ : ℂ) * I) := by
      by_cases h : B.θ i ≤ α₀
      · simp [α, h]
      · simp only [α, h, ↓reduceIte]; push_cast
        rw [add_mul, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
    rw [hexp, Complex.norm_mul_exp_arg_mul_I (z - B.s i)]; ring
  · simpa using Real.log_lt_log hnorm_pos hnorm_lt
  · simpa using hα_lo
  · simpa using hα_hi

/-- For an all-anti-diagonal normalized `SlitDevAtlas g`, `B.rad` is continuous everywhere on
`OnePoint ℂ` (including at the four cone points `B.s i` and at `∞`). -/
theorem continuous_rad (h0 : B.aInf 0 = 1) (hanti : ∀ i : Fin 4, IsAntiDiagSU2 (B.R i)) :
    Continuous B.rad := by
  have hR : ∀ i : Fin 4, IsDiagOrAntiDiagSU2 (B.R i) := fun i ↦ Or.inr (hanti i)
  rw [continuous_iff_continuousAt]
  intro x
  cases x with
  | infty =>
    let r_inf : ℝ := min B.δInf B.effRadius⁻¹
    have hr_inf : 0 < r_inf := lt_min B.δ_inf_pos (inv_pos.mpr B.effRadius_pos)
    have hcont_inv : ContinuousAt (invChart : OnePoint ℂ → ℂ) ∞ :=
      invChart.continuousOn.continuousAt
        (invChart.open_source.mem_nhds
          (by rw [OnePoint.invChart_source]; exact (OnePoint.coe_ne_infty 0).symm))
    have hcont_G : ContinuousAt B.gInf (invChart (∞ : OnePoint ℂ)) := by
      rw [OnePoint.invChart_infty]
      exact (B.G_inf_dev.1.mdifferentiableAt (Metric.ball_mem_nhds 0 B.δ_inf_pos)).continuousAt
    have hcont : ContinuousAt (fun y : OnePoint ℂ ↦ radVal (B.gInf (invChart y))) ∞ :=
      (continuous_radVal.continuousAt.comp hcont_G).comp hcont_inv
    refine hcont.congr ?_
    have hopen : IsOpen (invChart.source ∩ invChart ⁻¹' ball (0 : ℂ) r_inf) :=
      invChart.continuousOn.isOpen_inter_preimage invChart.open_source isOpen_ball
    have hmem : (∞ : OnePoint ℂ) ∈ invChart.source ∩ invChart ⁻¹' ball (0 : ℂ) r_inf :=
      ⟨by rw [OnePoint.invChart_source]; exact (OnePoint.coe_ne_infty 0).symm,
        by simp [OnePoint.invChart_infty, hr_inf]⟩
    filter_upwards [hopen.mem_nhds hmem] with y hy
    have hlt : ‖invChart y‖ < B.effRadius⁻¹ :=
      lt_of_lt_of_le (by simpa [Metric.mem_ball] using hy.2) (show r_inf ≤ _ from min_le_right _ _)
    rw [← B.rad_invChart_symm_far h0 hR hlt, invChart.left_inv hy.1]
  | coe z =>
    have hcont_aff : ContinuousAt (affineChart : OnePoint ℂ → ℂ) (z : OnePoint ℂ) :=
      affineChart.continuousOn.continuousAt
        (affineChart.open_source.mem_nhds
          (by rw [OnePoint.affineChart_source]; exact OnePoint.coe_ne_infty z))
    rcases B.mem_slitPlane_or_halfStrip_or_s z with hsl | ⟨i, hzH⟩ | ⟨i, rfl⟩
    · have hcf : ContinuousAt B.f (affineChart (z : OnePoint ℂ)) := by
        rw [OnePoint.affineChart_coe]
        exact (B.f_dev.1.mdifferentiableAt
          ((isOpen_slitPlaneOf B.s B.u).mem_nhds hsl)).continuousAt
      refine ((continuous_radVal.continuousAt.comp hcf).comp hcont_aff).congr ?_
      have hopen : IsOpen (affineChart.source ∩ affineChart ⁻¹' slitPlaneOf B.s B.u) :=
        affineChart.continuousOn.isOpen_inter_preimage affineChart.open_source
          (isOpen_slitPlaneOf B.s B.u)
      have hmem : (z : OnePoint ℂ) ∈ affineChart.source ∩ affineChart ⁻¹' slitPlaneOf B.s B.u :=
        ⟨by rw [OnePoint.affineChart_source]; exact OnePoint.coe_ne_infty z,
          by simpa [OnePoint.affineChart_coe] using hsl⟩
      filter_upwards [hopen.mem_nhds hmem] with y hy
      cases y with
      | infty =>
        rw [OnePoint.affineChart_source] at hy
        exact absurd rfl hy.1
      | coe u =>
        have hu : u ∈ slitPlaneOf B.s B.u := by simpa [OnePoint.affineChart_coe] using hy.2
        simp only [Function.comp_apply, OnePoint.affineChart_coe, B.rad_coe_of_mem_slitPlane hu]
    · have hcH : ContinuousAt (B.H i) (affineChart (z : OnePoint ℂ)) := by
        rw [OnePoint.affineChart_coe]
        exact ((B.H_dev i).1.mdifferentiableAt
          ((isOpen_coneHalfStrip (B.s i) (B.u i) B.ε).mem_nhds hzH)).continuousAt
      refine ((continuous_radVal.continuousAt.comp hcH).comp hcont_aff).congr ?_
      have hopen : IsOpen (affineChart.source ∩
          affineChart ⁻¹' coneHalfStrip (B.s i) (B.u i) B.ε) :=
        affineChart.continuousOn.isOpen_inter_preimage affineChart.open_source
          (isOpen_coneHalfStrip (B.s i) (B.u i) B.ε)
      have hmem : (z : OnePoint ℂ) ∈
          affineChart.source ∩ affineChart ⁻¹' coneHalfStrip (B.s i) (B.u i) B.ε :=
        ⟨by rw [OnePoint.affineChart_source]; exact OnePoint.coe_ne_infty z,
          by simpa [OnePoint.affineChart_coe] using hzH⟩
      filter_upwards [hopen.mem_nhds hmem] with y hy
      cases y with
      | infty =>
        rw [OnePoint.affineChart_source] at hy
        exact absurd rfl hy.1
      | coe u =>
        have hu : u ∈ coneHalfStrip (B.s i) (B.u i) B.ε := by
          simpa [OnePoint.affineChart_coe] using hy.2
        simp only [Function.comp_apply, OnePoint.affineChart_coe,
          B.rad_coe_of_mem_halfStrip hR hu]
    · -- Cone point `B.s i`: `su2GL a b hab` with `‖a‖ = ‖b‖` sends `0` to `b / star a` on `S¹`.
      obtain ⟨a, b, hab, hUinv, hnorm_eq⟩ := su2_norm_eq_of_conj_antiDiag (B.U_su2 i) isSU2_one
        (B.U_diag i).1 (B.U_diag i).2.1 (B.U_diag i).2.2 (by simpa using hanti i)
      have ha_ne : a ≠ 0 := by
        intro ha0; rw [ha0, norm_zero, zero_pow two_ne_zero] at hnorm_eq hab; linarith
      have hnorm_ab : ‖a‖ = ‖b‖ := by nlinarith [norm_nonneg a, norm_nonneg b]
      have hlim_val : radVal (su2GL a b hab • ((0 : ℂ) : OnePoint ℂ)) = 1 := by
        have hsm : su2GL a b hab • ((0 : ℂ) : OnePoint ℂ) = ((b / star a : ℂ) : OnePoint ℂ) := by
          rw [OnePoint.smul_some_eq_ite]; simp [ha_ne]
        rw [hsm, radVal_eq_one_iff]
        exact ⟨b / star a, rfl, by rw [norm_div, norm_star, ← hnorm_ab,
          div_self (norm_ne_zero_iff.mpr ha_ne)]⟩
      have hcont_smul : ContinuousAt (fun u : ℂ ↦ radVal (su2GL a b hab • (u : OnePoint ℂ))) 0 :=
        continuous_radVal.continuousAt.comp
          (((continuous_const_smul (su2GL a b hab)).comp OnePoint.continuous_coe).continuousAt)
      rw [ContinuousAt, B.rad_s i, Metric.tendsto_nhds]
      intro η hη
      obtain ⟨δu, hδu_pos, hδu⟩ := Metric.continuousAt_iff.mp hcont_smul η hη
      have hK_cont : ContinuousAt (B.K i) (B.s i) :=
        ((B.K_diff i).differentiableAt (Metric.ball_mem_nhds (B.s i) (B.r₂_pos i))).continuousAt
      obtain ⟨δK, hδK_pos, hδK⟩ := Metric.continuousAt_iff.mp hK_cont 1 one_pos
      let M : ℝ := ‖B.K i (B.s i)‖ + 1
      have hM_pos : 0 < M := by positivity
      let ρ : ℝ := min (min (B.r₂ i) δK) (min 1 (δu / M))
      have hρ_pos : 0 < ρ :=
        lt_min (lt_min (B.r₂_pos i) hδK_pos) (lt_min one_pos (div_pos hδu_pos hM_pos))
      have hopen : IsOpen (affineChart.source ∩ affineChart ⁻¹' ball (B.s i) ρ) :=
        affineChart.continuousOn.isOpen_inter_preimage affineChart.open_source isOpen_ball
      have hmem : (B.s i : OnePoint ℂ) ∈ affineChart.source ∩ affineChart ⁻¹' ball (B.s i) ρ :=
        ⟨by rw [OnePoint.affineChart_source]; exact OnePoint.coe_ne_infty _,
          by rw [mem_preimage, OnePoint.affineChart_coe]; exact mem_ball_self hρ_pos⟩
      filter_upwards [hopen.mem_nhds hmem] with y hy
      cases y with
      | infty =>
        rw [OnePoint.affineChart_source] at hy
        exact absurd rfl hy.1
      | coe u =>
        have hu_ρ : u ∈ ball (B.s i) ρ := by simpa [OnePoint.affineChart_coe] using hy.2
        by_cases hus : u = B.s i
        · subst hus; simp [B.rad_s i, hη]
        · have hu_r2 : u ∈ ball (B.s i) (B.r₂ i) :=
            Metric.ball_subset_ball ((min_le_left _ _).trans (min_le_left _ _)) hu_ρ
          obtain ⟨w, hw_eq, hw_re, hw_lo, hw_hi⟩ := B.exists_log_cone i hu_r2 hus
          have hre_ε : w.re < Real.log B.ε :=
            lt_of_lt_of_le hw_re (Real.log_le_log (B.r₂_pos i) (B.r₂_le i))
          have hF_eq : B.fLoc i w = su2GL a b hab •
              ((Complex.exp ((3 / 2 : ℂ) * w) * B.K i u : ℂ) : OnePoint ℂ) := by
            have h1 : (1 : GL (Fin 2) ℂ) * (B.U i)⁻¹ = su2GL a b hab := hUinv
            rw [one_mul] at h1
            rw [← h1, ← hw_eq, ← B.U_F_loc_eq i w hw_re, inv_smul_smul]
          rw [← hw_eq, B.rad_at_add_exp hR i hre_ε hw_lo hw_hi, hF_eq]
          have hdist_u : ‖u - B.s i‖ < ρ := by simpa [Metric.mem_ball, dist_eq_norm] using hu_ρ
          have hKu_le : ‖B.K i u‖ ≤ M := by
            have hdK : dist (B.K i u) (B.K i (B.s i)) < 1 := by
              refine hδK ?_
              rw [dist_eq_norm]
              exact lt_of_lt_of_le hdist_u
                (show ρ ≤ δK from (min_le_left _ _).trans (min_le_right _ _))
            have htri : ‖B.K i u‖ - ‖B.K i (B.s i)‖ ≤ ‖B.K i u - B.K i (B.s i)‖ :=
              norm_sub_norm_le _ _
            rw [dist_eq_norm] at hdK
            linarith
          have hexp_norm : ‖Complex.exp ((3 / 2 : ℂ) * w)‖ ≤ ‖u - B.s i‖ := by
            have hexp_w : ‖Complex.exp w‖ = ‖u - B.s i‖ := by
              rw [← hw_eq, add_sub_cancel_left]
            have hre_le : w.re ≤ 0 := by
              have h1 : Real.exp w.re < 1 := by
                rw [← Complex.norm_exp, hexp_w]
                exact lt_of_lt_of_le hdist_u
                  (show ρ ≤ 1 from (min_le_right _ _).trans (min_le_left _ _))
              exact (Real.exp_lt_one_iff.mp h1).le
            rw [Complex.norm_exp, ← hexp_w, Complex.norm_exp]
            have hre32 : ((3 / 2 : ℂ) * w).re = (3 / 2 : ℝ) * w.re := by simp
            rw [hre32]
            exact Real.exp_le_exp.mpr (by linarith)
          have harg_lt : dist (Complex.exp ((3 / 2 : ℂ) * w) * B.K i u) 0 < δu := by
            rw [dist_zero_right, norm_mul]
            have hlt_div : ‖u - B.s i‖ < δu / M :=
              lt_of_lt_of_le hdist_u
                (show ρ ≤ δu / M from (min_le_right _ _).trans (min_le_right _ _))
            have hprod : ‖u - B.s i‖ * M < δu := (lt_div_iff₀ hM_pos).mp hlt_div
            calc ‖Complex.exp ((3 / 2 : ℂ) * w)‖ * ‖B.K i u‖
                ≤ ‖u - B.s i‖ * M := mul_le_mul hexp_norm hKu_le (norm_nonneg _) (norm_nonneg _)
              _ < δu := hprod
          simpa [hlim_val] using hδu harg_lt

/-- The open radial sublevel set `Ω = {x : OnePoint ℂ | B.rad x < 1}`. -/
@[expose] def radOmega : Set (OnePoint ℂ) :=
  {x : OnePoint ℂ | B.rad x < 1}

lemma isOpen_radOmega (h0 : B.aInf 0 = 1) (hanti : ∀ i : Fin 4, IsAntiDiagSU2 (B.R i)) :
    IsOpen B.radOmega :=
  isOpen_lt (B.continuous_rad h0 hanti) continuous_const

lemma s_notMem_radOmega (i : Fin 4) : (B.s i : OnePoint ℂ) ∉ B.radOmega := by
  intro h; change B.rad (B.s i : OnePoint ℂ) < 1 at h
  rw [B.rad_s i] at h; exact lt_irrefl 1 h

lemma isPolar_mem_radOmega (hR : ∀ i, IsDiagOrAntiDiagSU2 (B.R i)) {x : OnePoint ℂ}
    (hx : B.IsPolar x) : x ∈ B.radOmega := by
  change B.rad x < 1
  rw [(B.rad_eq_zero_iff hR x).mpr hx]
  exact zero_lt_one

/-- `B.radOmega` is dense in `OnePoint ℂ`: at any smooth point with `B.rad (coe z₀) = 1`, the local
developing map has nonzero derivative so moving radially inward decreases `radVal` below `1`. -/
theorem dense_radOmega (hR : ∀ i : Fin 4, IsDiagOrAntiDiagSU2 (B.R i)) : Dense B.radOmega := by
  rw [dense_iff_inter_open]
  intro V hVo hVne
  -- Pick a finite non-cone point `z₀` in the open set `V`.
  obtain ⟨y₀, hy₀⟩ := hVne
  let bad : Set (OnePoint ℂ) := {∞} ∪ ⋃ i : Fin 4, {(B.s i : OnePoint ℂ)}
  have hbad_fin : bad.Finite :=
    (Set.finite_singleton ∞).union (Set.finite_iUnion fun _ ↦ Set.finite_singleton _)
  have hV_diff_ne : (V \ bad).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hemp
    have hV_fin : V.Finite := hbad_fin.subset hemp
    -- `V` contains an open ball in `chartAt ℂ y₀`, which is infinite.
    let e := chartAt ℂ y₀
    have hopen_chart : IsOpen (e.target ∩ e.symm ⁻¹' V) :=
      e.continuousOn_symm.isOpen_inter_preimage e.open_target hVo
    have hmem_chart : e y₀ ∈ e.target ∩ e.symm ⁻¹' V :=
      ⟨e.map_source (mem_chart_source ℂ y₀),
        by simpa [e.left_inv (mem_chart_source ℂ y₀)] using hy₀⟩
    obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hopen_chart (e y₀) hmem_chart
    have hinf_ball : (ball (e y₀) r).Infinite := by
      have hinj : Function.Injective (fun n : ℕ ↦ e y₀ + ((r / ((n : ℝ) + 2) : ℝ) : ℂ)) := by
        intro m n hmn
        have h1 : (r / ((m : ℝ) + 2) : ℝ) = r / ((n : ℝ) + 2) := by
          exact_mod_cast add_left_cancel hmn
        have hm0 : ((m : ℝ) + 2) ≠ 0 := by positivity
        have hn0 : ((n : ℝ) + 2) ≠ 0 := by positivity
        have h2 : (m : ℝ) + 2 = (n : ℝ) + 2 := by
          have := (div_eq_div_iff hm0 hn0).mp h1
          exact mul_left_cancel₀ hr_pos.ne' (by linarith)
        exact_mod_cast (by linarith : (m : ℝ) = (n : ℝ))
      refine Set.infinite_of_injective_forall_mem hinj fun n ↦ ?_
      simp only [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, Complex.norm_real]
      rw [Real.norm_of_nonneg (div_nonneg hr_pos.le (by positivity))]
      exact div_lt_self hr_pos (by linarith [Nat.cast_nonneg (α := ℝ) n])
    have himg_inf : (e.symm '' ball (e y₀) r).Infinite :=
      hinf_ball.image (e.symm.injOn.mono fun u hu ↦ (hr_sub hu).1)
    have himg_sub : e.symm '' ball (e y₀) r ⊆ V := by
      rintro _ ⟨u, hu, rfl⟩; exact (hr_sub hu).2
    exact himg_inf (hV_fin.subset himg_sub)
  obtain ⟨x₀, hx₀V, hx₀not⟩ := hV_diff_ne
  cases x₀ with
  | infty => exact absurd (Or.inl rfl) hx₀not
  | coe z₀ =>
    have hz₀_ne_s : ∀ i : Fin 4, z₀ ≠ B.s i := fun i hi ↦
      hx₀not (Or.inr (Set.mem_iUnion.mpr ⟨i, by simp [hi]⟩))
    by_cases hlt : B.rad (z₀ : OnePoint ℂ) < 1
    · exact ⟨(z₀ : OnePoint ℂ), hx₀V, hlt⟩
    · have hrad1 : B.rad (z₀ : OnePoint ℂ) = 1 := le_antisymm (B.rad_le_one _) (not_lt.mp hlt)
      have hnot_supp : (z₀ : OnePoint ℂ) ∉ g.1.divisor.support := by
        rw [B.support_eq]; rintro ⟨i, hi⟩; exact hz₀_ne_s i hi
      have hρz : 0 < g.1.density z₀ := g.1.density_pos z₀ hnot_supp
      have hchart : ∃ (U : Set ℂ) (dev : ℂ → OnePoint ℂ),
          IsOpen U ∧ z₀ ∈ U ∧ IsSphericalDevMap g.1.density dev U ∧
          ∀ t ∈ U, B.rad (t : OnePoint ℂ) = radVal (dev t) := by
        rcases B.mem_slitPlane_or_halfStrip_or_s z₀ with hsl | ⟨i, hzH⟩ | ⟨i, hi⟩
        · exact ⟨slitPlaneOf B.s B.u, B.f, isOpen_slitPlaneOf B.s B.u, hsl, B.f_dev,
            fun _ ht ↦ B.rad_coe_of_mem_slitPlane ht⟩
        · exact ⟨coneHalfStrip (B.s i) (B.u i) B.ε, B.H i,
            isOpen_coneHalfStrip (B.s i) (B.u i) B.ε, hzH, B.H_dev i,
            fun _ ht ↦ B.rad_coe_of_mem_halfStrip hR ht⟩
        · exact absurd hi (hz₀_ne_s i)
      obtain ⟨U, dev, hUo, hz₀U, hdev, hrad_eq⟩ := hchart
      have hrad_dev : radVal (dev z₀) = 1 := by rw [← hrad_eq z₀ hz₀U, hrad1]
      obtain ⟨w₀, hdev0, hw₀1⟩ := (radVal_eq_one_iff (dev z₀)).mp hrad_dev
      have hdev0_inf : dev z₀ ≠ ∞ := by rw [hdev0]; exact OnePoint.coe_ne_infty w₀
      have haff_d : DifferentiableAt ℂ (affineChart ∘ dev) z₀ :=
        hdev.differentiableAt_affine hUo hz₀U hdev0_inf
      set d := deriv (affineChart ∘ dev) z₀
      have hd_ne : d ≠ 0 := by
        intro hd0
        have heq := hdev.2.1 z₀ hz₀U hdev0_inf
        rw [show deriv (affineChart ∘ dev) z₀ = 0 from hd0, norm_zero, zero_pow two_ne_zero,
          mul_zero] at heq
        linarith
      let v : ℂ := -w₀ / d
      let γ : ℝ → ℂ := fun t ↦ z₀ + (t : ℂ) * v
      have hγ0 : γ 0 = z₀ := by simp [γ]
      have hγ_d : HasDerivAt γ v 0 := by
        have h1 := ((Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).mul_const v).const_add z₀
        simpa [γ, Complex.ofRealCLM_apply] using h1
      have hcomp_d : HasDerivAt ((affineChart ∘ dev) ∘ γ) (-w₀) 0 := by
        have hf : HasFDerivAt (affineChart ∘ dev)
            (((1 : ℂ →L[ℂ] ℂ).smulRight d).restrictScalars ℝ) (γ 0) := by
          rw [hγ0]; exact haff_d.hasDerivAt.hasFDerivAt.restrictScalars ℝ
        have h1 := hf.comp_hasDerivAt (0 : ℝ) hγ_d
        have hv_mul : v * d = -w₀ := by simp only [v]; field_simp [hd_ne]
        simpa [ContinuousLinearMap.smulRight_apply, hv_mul] using h1
      have hre_d : HasDerivAt (fun t : ℝ ↦ (affineChart (dev (γ t))).re) (-w₀).re 0 :=
        Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 hcomp_d
      have him_d : HasDerivAt (fun t : ℝ ↦ (affineChart (dev (γ t))).im) (-w₀).im 0 :=
        Complex.imCLM.hasFDerivAt.comp_hasDerivAt 0 hcomp_d
      let φ : ℝ → ℝ := fun t ↦ (affineChart (dev (γ t))).re ^ 2 + (affineChart (dev (γ t))).im ^ 2
      have hφ0 : φ 0 = 1 := by
        simp only [φ, hγ0, hdev0, OnePoint.affineChart_coe]
        rw [sq, sq, ← Complex.normSq_apply, ← Complex.sq_norm, hw₀1, one_pow]
      have hφ_d : HasDerivAt φ (-2) 0 := by
        have h1 := (hre_d.pow 2).add (him_d.pow 2)
        simp only [hγ0, hdev0, OnePoint.affineChart_coe, Complex.neg_re, Complex.neg_im] at h1
        have hnsq : w₀.re ^ 2 + w₀.im ^ 2 = 1 := by
          rw [sq, sq, ← Complex.normSq_apply, ← Complex.sq_norm, hw₀1, one_pow]
        convert h1 using 1; norm_num; linarith
      have hslope_lt : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), φ t < 1 := by
        have hlim := (hasDerivAt_iff_tendsto_slope.mp hφ_d).mono_left
          (nhdsWithin_mono (0 : ℝ) (show Ioi (0 : ℝ) ⊆ {0}ᶜ from fun t ht ↦ ne_of_gt ht))
        have hev := hlim.eventually (gt_mem_nhds (show (-2 : ℝ) < -1 by norm_num))
        filter_upwards [hev, self_mem_nhdsWithin] with t ht htpos
        have ht0 : 0 < t := htpos
        rw [slope_def_field, sub_zero, hφ0, div_lt_iff₀ ht0] at ht
        linarith
      have hcont_dev : ContinuousAt dev z₀ :=
        (hdev.1.mdifferentiableAt (hUo.mem_nhds hz₀U)).continuousAt
      have hcontγ : ContinuousAt γ 0 := hγ_d.continuousAt
      have hcont_dγ : ContinuousAt (dev ∘ γ) 0 :=
        ContinuousAt.comp (g := dev) (by rw [hγ0]; exact hcont_dev) hcontγ
      have hopen_V_coe : IsOpen (((↑) : ℂ → OnePoint ℂ) ⁻¹' V) :=
        hVo.preimage OnePoint.continuous_coe
      have hev_good : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ),
          γ t ∈ U ∧ (γ t : OnePoint ℂ) ∈ V ∧ dev (γ t) ≠ ∞ ∧ φ t < 1 := by
        filter_upwards
          [nhdsWithin_le_nhds (hcontγ.preimage_mem_nhds (hUo.mem_nhds (by rwa [hγ0]))),
           nhdsWithin_le_nhds (hcontγ.preimage_mem_nhds
             (hopen_V_coe.mem_nhds (by simpa [hγ0] using hx₀V))),
           nhdsWithin_le_nhds (hcont_dγ.eventually
             (isOpen_ne.mem_nhds (by simpa [hγ0] using hdev0_inf))),
           hslope_lt] with t htU htV htinf htφ
        exact ⟨htU, htV, htinf, htφ⟩
      obtain ⟨t, htU, htV, htinf, htφ⟩ := hev_good.exists
      refine ⟨(γ t : OnePoint ℂ), htV, ?_⟩
      change B.rad (γ t : OnePoint ℂ) < 1
      rw [hrad_eq (γ t) htU]
      cases hdt : dev (γ t) with
      | infty => exact absurd hdt htinf
      | coe u =>
        have hnorm_sq : ‖u‖ ^ 2 < 1 := by
          have : ‖u‖ ^ 2 = φ t := by
            simp only [φ, hdt, OnePoint.affineChart_coe, Complex.sq_norm, Complex.normSq_apply]
            ring
          rw [this]; exact htφ
        have hnorm_lt : ‖u‖ < 1 := by nlinarith [norm_nonneg u]
        rw [radVal_coe_of_lt_one hnorm_lt]
        exact hnorm_lt

/-! ### 4. Canonical Local Disk Charts on `B.radOmega` -/

/-- A canonical biholomorphic local disk chart `(V, η, τ)` around a point `y ∈ B.radOmega`
flattening `B.rad` to `‖η ·‖`, pulling back `B.quadDiff` to `-((1/(2π))²)/w² dw²`, and pulling back
the spherical metric `g.1.density` to `roundSphereDensity (η z) * ‖(η ∘ coe)' z‖²`. -/
structure LocalDiskChart (y : OnePoint ℂ) where
  /-- Open neighborhood of `y` inside `B.radOmega`. -/
  V : Set (OnePoint ℂ)
  /-- Radius of the image disk `ball (η y) δ`. -/
  δ : ℝ
  /-- Forward holomorphic chart coordinate flattening `B.rad` to `‖η ·‖`. -/
  η : OnePoint ℂ → ℂ
  /-- Inverse holomorphic chart from `ball (η y) δ` to `V`. -/
  τ : ℂ → OnePoint ℂ
  isOpen_V : IsOpen V
  mem_V : y ∈ V
  V_sub_omega : V ⊆ B.radOmega
  δ_pos : 0 < δ
  mapsTo_η : MapsTo η V (ball (η y) δ)
  mapsTo_τ : MapsTo τ (ball (η y) δ) V
  leftInvOn : LeftInvOn τ η V
  rightInvOn : RightInvOn τ η (ball (η y) δ)
  mdiff_η : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) η V
  mdiff_τ : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) τ (ball (η y) δ)
  norm_η : ∀ x ∈ V, ‖η x‖ = B.rad x
  pullback_quadDiff : ∀ w ∈ ball (η y) δ, w ≠ 0 →
    (B.quadDiff.pullback τ).coeff (OpenPartialHomeomorph.refl ℂ) w =
      -(((1 : ℂ) / (2 * Real.pi)) ^ 2) / w ^ 2
  density_eq : ∀ z : ℂ, (z : OnePoint ℂ) ∈ V →
    g.1.density z = roundSphereDensity (η (z : OnePoint ℂ)) *
      ‖deriv (fun u : ℂ ↦ η (u : OnePoint ℂ)) z‖ ^ 2

/-- Existence of a canonical `LocalDiskChart B y` at every point `y ∈ B.radOmega`. -/
theorem exists_localDiskChart (h0 : B.aInf 0 = 1) (hanti : ∀ i : Fin 4, IsAntiDiagSU2 (B.R i))
    {y : OnePoint ℂ} (hy : y ∈ B.radOmega) : Nonempty (B.LocalDiskChart y) := by
  have hR : ∀ i : Fin 4, IsDiagOrAntiDiagSU2 (B.R i) := fun i ↦ Or.inr (hanti i)
  cases y with
  | infty =>
    let r_inf : ℝ := min B.δInf B.effRadius⁻¹
    have hr_inf : 0 < r_inf := lt_min B.δ_inf_pos (inv_pos.mpr B.effRadius_pos)
    have hcont_G : ContinuousOn B.gInf (ball 0 r_inf) :=
      (B.G_inf_dev.1.mono (Metric.ball_subset_ball (min_le_left _ _))).continuousOn
    let U : Set ℂ := ball (0 : ℂ) r_inf ∩ ((radVal ∘ B.gInf) ⁻¹' Iio 1)
    have hUo : IsOpen U :=
      (continuous_radVal.comp_continuousOn hcont_G).isOpen_inter_preimage isOpen_ball isOpen_Iio
    have h0U : (0 : ℂ) ∈ U := ⟨mem_ball_self hr_inf, by simpa [radOmega, rad_infty] using hy⟩
    have hU_sub : U ⊆ ball (0 : ℂ) B.δInf := fun u hu ↦
      Metric.ball_subset_ball (min_le_left _ _) hu.1
    have hG_dev_U : IsSphericalDevMap B.ρInf B.gInf U := B.G_inf_dev.mono hU_sub
    let η₀ : ℂ → ℂ := foldUnit ∘ B.gInf
    have hη₀_diff : DifferentiableOn ℂ η₀ U := fun u hu ↦
      (hG_dev_U.foldUnit_spec hUo hu hu.2).1.differentiableWithinAt
    have hη₀_der0 : deriv η₀ 0 ≠ 0 :=
      (hG_dev_U.foldUnit_spec hUo h0U h0U.2).2.2.1 (B.ρ_inf_pos 0 (mem_ball_self B.δ_inf_pos))
    obtain ⟨W, δ, σ, hWo, h0W, hWU, hδ_pos, hmaps_η₀, hmaps_σ, hleft_σ, hright_σ, hσ_diff⟩ :=
      exists_holo_local_inv hUo h0U hη₀_diff hη₀_der0
    let V : Set (OnePoint ℂ) := invChart.symm '' W
    have hmem_inv (u : ℂ) : u ∈ invChart.target := by
      rw [OnePoint.invChart_target]; exact mem_univ u
    have hV_eq : V = invChart.source ∩ invChart ⁻¹' W := by
      ext x
      simp only [V, mem_image, mem_inter_iff, mem_preimage]
      constructor
      · rintro ⟨u, hu, rfl⟩
        exact ⟨invChart.map_target (hmem_inv u),
          by simpa [invChart.right_inv (hmem_inv u)] using hu⟩
      · rintro ⟨hxs, hxW⟩
        exact ⟨invChart x, hxW, invChart.left_inv hxs⟩
    have hVo : IsOpen V := by
      rw [hV_eq]; exact invChart.continuousOn.isOpen_inter_preimage invChart.open_source hWo
    have hinfV : (∞ : OnePoint ℂ) ∈ V := ⟨0, h0W, OnePoint.invChart_symm_zero⟩
    let η : OnePoint ℂ → ℂ := η₀ ∘ invChart
    let τ : ℂ → OnePoint ℂ := invChart.symm ∘ σ
    have hη_inf : η ∞ = η₀ 0 := by simp [η, OnePoint.invChart_infty]
    refine ⟨{
      V := V
      δ := δ
      η := η
      τ := τ
      isOpen_V := hVo
      mem_V := hinfV
      V_sub_omega := by
        rintro _ ⟨u, huW, rfl⟩
        have hu_lt : ‖u‖ < B.effRadius⁻¹ :=
          lt_of_lt_of_le (by simpa [Metric.mem_ball] using (hWU huW).1)
            (show r_inf ≤ _ from min_le_right _ _)
        change B.rad (invChart.symm u) < 1
        rw [B.rad_invChart_symm_far h0 hR hu_lt]
        exact (hWU huW).2
      δ_pos := hδ_pos
      mapsTo_η := by
        rintro _ ⟨u, huW, rfl⟩
        rw [hη_inf]; simp only [η, Function.comp_apply, invChart.right_inv (hmem_inv u)]
        exact hmaps_η₀ huW
      mapsTo_τ := by
        intro w hw
        rw [hη_inf] at hw
        exact ⟨σ w, hmaps_σ hw, rfl⟩
      leftInvOn := by
        rintro _ ⟨u, huW, rfl⟩
        simp only [τ, η, Function.comp_apply, invChart.right_inv (hmem_inv u), hleft_σ huW]
      rightInvOn := by
        intro w hw
        rw [hη_inf] at hw
        simp only [η, τ, Function.comp_apply, invChart.right_inv (hmem_inv _), hright_σ hw]
      mdiff_η := by
        intro x hx
        rw [hV_eq] at hx
        have hinv_md : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) invChart x :=
          mdifferentiableAt_of_mem_maximalAtlas invChart_mem_maxAtlas hx.1
        have hη₀_md : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) η₀ (invChart x) :=
          (hη₀_diff.differentiableAt (hUo.mem_nhds (hWU hx.2))).mdifferentiableAt
        exact (hη₀_md.comp x hinv_md).mdifferentiableWithinAt
      mdiff_τ := by
        intro w hw
        rw [hη_inf] at hw
        have hσ_md : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) σ w :=
          (hσ_diff.differentiableAt (isOpen_ball.mem_nhds hw)).mdifferentiableAt
        have his_md : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) invChart.symm (σ w) :=
          OnePoint.contMDiff_invChart_symm.mdifferentiable (by simp) _
        exact (his_md.comp w hσ_md).mdifferentiableWithinAt
      norm_η := by
        rintro _ ⟨u, huW, rfl⟩
        have hu_lt : ‖u‖ < B.effRadius⁻¹ :=
          lt_of_lt_of_le (by simpa [Metric.mem_ball] using (hWU huW).1)
            (show r_inf ≤ _ from min_le_right _ _)
        rw [B.rad_invChart_symm_far h0 hR hu_lt]
        simp only [η, η₀, Function.comp_apply, invChart.right_inv (hmem_inv u)]
        exact norm_foldUnit_of_radVal_lt_one (hWU huW).2
      pullback_quadDiff := by
        intro w hw hw0
        rw [hη_inf] at hw
        set u := σ w
        have huW : u ∈ W := hmaps_σ hw
        have huU : u ∈ U := hWU huW
        have hη₀u : η₀ u = w := hright_σ hw
        have hG_ne : B.gInf u ≠ ((0 : ℂ) : OnePoint ℂ) ∧ B.gInf u ≠ ∞ := by
          have hnot := (foldUnit_eq_zero_iff_of_radVal_lt_one huU.2).not.mp
            (by rw [← hη₀u] at hw0; exact hw0)
          exact ⟨fun h ↦ hnot (Or.inl h), fun h ↦ hnot (Or.inr h)⟩
        have hq_inv : B.quadDiff.coeff invChart u = quadDiffOfDev B.gInf u := by
          by_cases hu0 : u = 0
          · rw [hu0] at hG_ne ⊢
            have hnp : ¬ B.IsPolar ∞ := fun h ↦ h.elim hG_ne.1 hG_ne.2
            exact B.quadDiff_coeff_invChart_zero_of_not_polar hnp
          · have hu_lt : ‖u‖ < B.effRadius⁻¹ :=
              lt_of_lt_of_le (by simpa [Metric.mem_ball] using huU.1)
                (show r_inf ≤ _ from min_le_right _ _)
            exact (B.quadDiff_coeff_invChart_far h0 hR hu0 hu_lt).2.2 hG_ne.1 hG_ne.2
        have hq_fold := (hG_dev_U.foldUnit_spec hUo huU huU.2).2.2.2
          (by rwa [show foldUnit (B.gInf u) = w from hη₀u])
        have hτ_md : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) τ w :=
          (OnePoint.contMDiff_invChart_symm.mdifferentiable (by simp) _).comp w
            (hσ_diff.differentiableAt (isOpen_ball.mem_nhds hw)).mdifferentiableAt
        have hpb := B.quadDiff.coeff_pullback (φ := τ) (x := w)
          (e := chartAt ℂ w) (d := invChart) (chart_mem_maximalAtlas w) invChart_mem_maxAtlas
          (mem_chart_source ℂ w) (invChart.map_target (hmem_inv u)) hτ_md
        simp only [chartAt_self_eq, OpenPartialHomeomorph.refl_apply,
          OpenPartialHomeomorph.refl_symm, id_eq, comp_id] at hpb
        have hinv_τ : invChart ∘ τ = σ := funext fun t ↦ invChart.right_inv (hmem_inv (σ t))
        have hinv_τ_w : invChart (τ w) = u := invChart.right_inv (hmem_inv u)
        rw [hinv_τ, hinv_τ_w, hq_inv, hq_fold] at hpb
        have hchain : deriv η₀ u * deriv σ w = 1 := by
          have hev : (η₀ ∘ σ) =ᶠ[𝓝 w] id :=
            Filter.mem_of_superset (isOpen_ball.mem_nhds hw) fun t ht ↦ hright_σ ht
          have h1 := hev.deriv_eq
          rw [deriv_id, deriv_comp w (hη₀_diff.differentiableAt (hUo.mem_nhds huU))
            (hσ_diff.differentiableAt (isOpen_ball.mem_nhds hw))] at h1
          exact h1
        rw [hpb, show foldUnit (B.gInf u) = w from hη₀u]
        have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
        have hmul_sq : (deriv η₀ u / w) ^ 2 * (deriv σ w) ^ 2 = 1 / w ^ 2 := by
          calc (deriv η₀ u / w) ^ 2 * (deriv σ w) ^ 2
              = ((deriv η₀ u * deriv σ w) / w) ^ 2 := by ring
            _ = (1 / w) ^ 2 := by rw [hchain]
            _ = 1 / w ^ 2 := by ring
        calc -(1 / (4 * (Real.pi : ℂ) ^ 2)) * (deriv η₀ u / w) ^ 2 * deriv σ w ^ 2
            = -(1 / (4 * (Real.pi : ℂ) ^ 2)) * ((deriv η₀ u / w) ^ 2 * deriv σ w ^ 2) := by ring
          _ = -(1 / (4 * (Real.pi : ℂ) ^ 2)) * (1 / w ^ 2) := by rw [hmul_sq]
          _ = -(((1 : ℂ) / (2 * Real.pi)) ^ 2) / w ^ 2 := by field_simp [hpi, hw0]; ring
      density_eq := by
        intro z hzV
        rw [hV_eq] at hzV
        have hz0 : z ≠ 0 := by
          intro h; subst h; rw [OnePoint.invChart_source] at hzV; exact hzV.1 rfl
        have hinv_mem : z⁻¹ ∈ W := by simpa [OnePoint.invChart_coe] using hzV.2
        have hinv_U : z⁻¹ ∈ U := hWU hinv_mem
        have hρ_eq := (B.ρ_inf_eq z⁻¹ (hU_sub hinv_U) (inv_ne_zero hz0)).2
        rw [inv_inv] at hρ_eq
        have hspec := (hG_dev_U.foldUnit_spec hUo hinv_U hinv_U.2).2.1
        have hev : (fun t : ℂ ↦ η (t : OnePoint ℂ)) =ᶠ[𝓝 z] fun t ↦ η₀ t⁻¹ := by
          filter_upwards [isOpen_ne.mem_nhds hz0] with t ht
          simp [η, OnePoint.invChart_coe]
        have hder : HasDerivAt (fun t : ℂ ↦ η₀ t⁻¹) (deriv η₀ z⁻¹ * -(z ^ 2)⁻¹) z :=
          (hη₀_diff.differentiableAt (hUo.mem_nhds hinv_U)).hasDerivAt.comp z (hasDerivAt_inv hz0)
        have hηz : η (z : OnePoint ℂ) = η₀ z⁻¹ := by simp [η, OnePoint.invChart_coe]
        rw [hev.deriv_eq, hder.deriv, hηz]
        rw [norm_mul, norm_neg, norm_inv, norm_pow, mul_pow, ← mul_assoc]
        have h1 : roundSphereDensity (η₀ z⁻¹) * ‖deriv η₀ z⁻¹‖ ^ 2 =
            ‖z⁻¹‖ ^ (-4 : ℝ) * g.1.density z := by
          simpa [η₀, hρ_eq] using hspec
        rw [h1, norm_inv]
        have hnz : 0 < ‖z‖ := norm_pos_iff.mpr hz0
        have hrpow : (‖z‖⁻¹) ^ (-4 : ℝ) = ‖z‖ ^ (4 : ℕ) := by
          rw [show (-4 : ℝ) = -((4 : ℕ) : ℝ) by norm_num,
            Real.rpow_neg (inv_nonneg.mpr hnz.le), Real.rpow_natCast, inv_pow, inv_inv]
        rw [hrpow]
        have hnz0 : ‖z‖ ≠ 0 := hnz.ne'
        field_simp [hnz0]
    }⟩
  | coe z₀ =>
    have hz₀_ne_s : ∀ i : Fin 4, z₀ ≠ B.s i := fun i hi ↦
      B.s_notMem_radOmega i (hi ▸ hy)
    have hnot_supp : (z₀ : OnePoint ℂ) ∉ g.1.divisor.support := by
      rw [B.support_eq]; rintro ⟨i, hi⟩; exact hz₀_ne_s i hi
    have hchart : ∃ (U₀ : Set ℂ) (dev : ℂ → OnePoint ℂ),
        IsOpen U₀ ∧ z₀ ∈ U₀ ∧ IsSphericalDevMap g.1.density dev U₀ ∧
        (∀ t ∈ U₀, B.rad (t : OnePoint ℂ) = radVal (dev t)) ∧
        (∀ t ∈ U₀, ¬ B.IsPolar (t : OnePoint ℂ) →
          B.quadDiff.coeff affineChart t = quadDiffOfDev dev t) := by
      rcases B.mem_slitPlane_or_halfStrip_or_s z₀ with hsl | ⟨i, hzH⟩ | ⟨i, hi⟩
      · exact ⟨slitPlaneOf B.s B.u, B.f, isOpen_slitPlaneOf B.s B.u, hsl, B.f_dev,
          fun _ ht ↦ B.rad_coe_of_mem_slitPlane ht,
          fun _ ht hnp ↦ B.quadDiff_coeff_eq_f ht hnp⟩
      · exact ⟨coneHalfStrip (B.s i) (B.u i) B.ε, B.H i,
          isOpen_coneHalfStrip (B.s i) (B.u i) B.ε, hzH, B.H_dev i,
          fun _ ht ↦ B.rad_coe_of_mem_halfStrip hR ht,
          fun _ ht hnp ↦ B.quadDiff_coeff_eq_H hR ht hnp⟩
      · exact absurd hi (hz₀_ne_s i)
    obtain ⟨U₀, dev, hU₀o, hz₀U₀, hdev, hrad_eq, hq_eq⟩ := hchart
    let U : Set ℂ := U₀ ∩ ((radVal ∘ dev) ⁻¹' Iio 1)
    have hUo : IsOpen U :=
      (continuous_radVal.comp_continuousOn hdev.1.continuousOn).isOpen_inter_preimage
        hU₀o isOpen_Iio
    have hz₀U : z₀ ∈ U := ⟨hz₀U₀, by
      change radVal (dev z₀) < 1; rw [← hrad_eq z₀ hz₀U₀]; exact hy⟩
    have hdev_U : IsSphericalDevMap g.1.density dev U := hdev.mono inter_subset_left
    let η₀ : ℂ → ℂ := foldUnit ∘ dev
    have hη₀_diff : DifferentiableOn ℂ η₀ U := fun t ht ↦
      (hdev_U.foldUnit_spec hUo ht ht.2).1.differentiableWithinAt
    have hη₀_der0 : deriv η₀ z₀ ≠ 0 :=
      (hdev_U.foldUnit_spec hUo hz₀U hz₀U.2).2.2.1 (g.1.density_pos z₀ hnot_supp)
    obtain ⟨W, δ, σ, hWo, hz₀W, hWU, hδ_pos, hmaps_η₀, hmaps_σ, hleft_σ, hright_σ, hσ_diff⟩ :=
      exists_holo_local_inv hUo hz₀U hη₀_diff hη₀_der0
    let V : Set (OnePoint ℂ) := ((↑) : ℂ → OnePoint ℂ) '' W
    have hV_eq : V = affineChart.source ∩ affineChart ⁻¹' W := by
      ext x
      simp only [V, mem_image, mem_inter_iff, mem_preimage]
      constructor
      · rintro ⟨u, hu, rfl⟩
        exact ⟨by rw [OnePoint.affineChart_source]; exact OnePoint.coe_ne_infty u,
          by simpa [OnePoint.affineChart_coe] using hu⟩
      · rintro ⟨hxs, hxW⟩
        cases x with
        | infty =>
          rw [OnePoint.affineChart_source] at hxs
          exact absurd rfl hxs
        | coe u => exact ⟨u, by simpa [OnePoint.affineChart_coe] using hxW, rfl⟩
    have hVo : IsOpen V := by
      rw [hV_eq]; exact affineChart.continuousOn.isOpen_inter_preimage affineChart.open_source hWo
    let η : OnePoint ℂ → ℂ := η₀ ∘ affineChart
    let τ : ℂ → OnePoint ℂ := ((↑) : ℂ → OnePoint ℂ) ∘ σ
    have hη_z0 : η (z₀ : OnePoint ℂ) = η₀ z₀ := by simp [η, OnePoint.affineChart_coe]
    refine ⟨{
      V := V
      δ := δ
      η := η
      τ := τ
      isOpen_V := hVo
      mem_V := ⟨z₀, hz₀W, rfl⟩
      V_sub_omega := by
        rintro _ ⟨u, huW, rfl⟩
        change B.rad (u : OnePoint ℂ) < 1
        rw [hrad_eq u (hWU huW).1]; exact (hWU huW).2
      δ_pos := hδ_pos
      mapsTo_η := by
        rintro _ ⟨u, huW, rfl⟩
        rw [hη_z0]; simp only [η, Function.comp_apply, OnePoint.affineChart_coe]
        exact hmaps_η₀ huW
      mapsTo_τ := by
        intro w hw; rw [hη_z0] at hw; exact ⟨σ w, hmaps_σ hw, rfl⟩
      leftInvOn := by
        rintro _ ⟨u, huW, rfl⟩
        simp only [τ, η, Function.comp_apply, OnePoint.affineChart_coe, hleft_σ huW]
      rightInvOn := by
        intro w hw; rw [hη_z0] at hw
        simp only [η, τ, Function.comp_apply, OnePoint.affineChart_coe, hright_σ hw]
      mdiff_η := by
        intro x hx
        rw [hV_eq] at hx
        have haff_md : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) affineChart x :=
          mdifferentiableAt_of_mem_maximalAtlas affineChart_mem_maxAtlas hx.1
        have hη₀_md : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) η₀ (affineChart x) :=
          (hη₀_diff.differentiableAt (hUo.mem_nhds (hWU hx.2))).mdifferentiableAt
        exact (hη₀_md.comp x haff_md).mdifferentiableWithinAt
      mdiff_τ := by
        intro w hw; rw [hη_z0] at hw
        have hσ_md : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) σ w :=
          (hσ_diff.differentiableAt (isOpen_ball.mem_nhds hw)).mdifferentiableAt
        have hcoe_md : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) ((↑) : ℂ → OnePoint ℂ) (σ w) :=
          (OnePoint.contMDiff_coe (𝕜 := ℂ) (σ w)).mdifferentiableAt (by simp)
        exact (hcoe_md.comp w hσ_md).mdifferentiableWithinAt
      norm_η := by
        rintro _ ⟨u, huW, rfl⟩
        rw [hrad_eq u (hWU huW).1]
        simp only [η, η₀, Function.comp_apply, OnePoint.affineChart_coe]
        exact norm_foldUnit_of_radVal_lt_one (hWU huW).2
      pullback_quadDiff := by
        intro w hw hw0
        rw [hη_z0] at hw
        set u := σ w
        have huW : u ∈ W := hmaps_σ hw
        have huU : u ∈ U := hWU huW
        have hη₀u : η₀ u = w := hright_σ hw
        have hnp : ¬ B.IsPolar (u : OnePoint ℂ) := by
          rw [← B.rad_eq_zero_iff hR, hrad_eq u huU.1, ← norm_foldUnit_of_radVal_lt_one huU.2]
          exact norm_ne_zero_iff.mpr (by rw [show foldUnit (dev u) = w from hη₀u]; exact hw0)
        have hq_u := hq_eq u huU.1 hnp
        have hq_fold := (hdev_U.foldUnit_spec hUo huU huU.2).2.2.2
          (by rw [show foldUnit (dev u) = w from hη₀u]; exact hw0)
        have hτ_md : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) τ w :=
          ((OnePoint.contMDiff_coe (𝕜 := ℂ) u).mdifferentiableAt (by simp)).comp w
            (hσ_diff.differentiableAt (isOpen_ball.mem_nhds hw)).mdifferentiableAt
        have hpb := B.quadDiff.coeff_pullback (φ := τ) (x := w)
          (e := chartAt ℂ w) (d := affineChart) (chart_mem_maximalAtlas w) affineChart_mem_maxAtlas
          (mem_chart_source ℂ w)
          (by rw [OnePoint.affineChart_source]; exact OnePoint.coe_ne_infty u) hτ_md
        simp only [chartAt_self_eq, OpenPartialHomeomorph.refl_apply,
          OpenPartialHomeomorph.refl_symm, id_eq, comp_id] at hpb
        have haff_τ : affineChart ∘ τ = σ := funext fun t ↦ OnePoint.affineChart_coe (σ t)
        have haff_τ_w : affineChart (τ w) = u := OnePoint.affineChart_coe u
        rw [haff_τ, haff_τ_w, hq_u, hq_fold] at hpb
        have hchain : deriv η₀ u * deriv σ w = 1 := by
          have hev : (η₀ ∘ σ) =ᶠ[𝓝 w] id :=
            Filter.mem_of_superset (isOpen_ball.mem_nhds hw) fun t ht ↦ hright_σ ht
          have h1 := hev.deriv_eq
          rw [deriv_id, deriv_comp w (hη₀_diff.differentiableAt (hUo.mem_nhds huU))
            (hσ_diff.differentiableAt (isOpen_ball.mem_nhds hw))] at h1
          exact h1
        rw [hpb, show foldUnit (dev u) = w from hη₀u]
        have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
        have hmul_sq : (deriv η₀ u / w) ^ 2 * (deriv σ w) ^ 2 = 1 / w ^ 2 := by
          calc (deriv η₀ u / w) ^ 2 * (deriv σ w) ^ 2
              = ((deriv η₀ u * deriv σ w) / w) ^ 2 := by ring
            _ = (1 / w) ^ 2 := by rw [hchain]
            _ = 1 / w ^ 2 := by ring
        calc -(1 / (4 * (Real.pi : ℂ) ^ 2)) * (deriv η₀ u / w) ^ 2 * deriv σ w ^ 2
            = -(1 / (4 * (Real.pi : ℂ) ^ 2)) * ((deriv η₀ u / w) ^ 2 * deriv σ w ^ 2) := by ring
          _ = -(1 / (4 * (Real.pi : ℂ) ^ 2)) * (1 / w ^ 2) := by rw [hmul_sq]
          _ = -(((1 : ℂ) / (2 * Real.pi)) ^ 2) / w ^ 2 := by field_simp [hpi, hw0]; ring
      density_eq := by
        intro z hzV
        rw [hV_eq] at hzV
        have hzW : z ∈ W := by simpa [OnePoint.affineChart_coe] using hzV.2
        have hspec := (hdev_U.foldUnit_spec hUo (hWU hzW) (hWU hzW).2).2.1
        have heq_fn : (fun u : ℂ ↦ η (u : OnePoint ℂ)) = η₀ :=
          funext fun u ↦ by simp [η, OnePoint.affineChart_coe]
        rw [heq_fn, show η (z : OnePoint ℂ) = η₀ z by simp [η, OnePoint.affineChart_coe]]
        exact hspec.symm
    }⟩

end SlitDevAtlas

end TauCeti.RiemannSurface
