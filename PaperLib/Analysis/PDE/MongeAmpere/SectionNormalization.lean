module

public import PaperLib.Analysis.PDE.MongeAmpere.SectionGeometry

import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import TauCeti.Analysis.Convex.AffineNormalization
import TauCeti.Analysis.Convex.MongeAmpere.Engulfing
import TauCeti.Analysis.Convex.MongeAmpere.Section

/-!
# Unimodular Section Normalization and Rescaled Drift Bounds

Under standard Lean axioms, unimodular (`det A = 1`) normalization of arbitrary compactly
contained sections
`S_u(x, h)` of convex `C²` Monge–Ampère potentials `u` satisfying `lam ≤ det D²u ≤ Lam`:

* `TauCeti.PDE.exists_unimodular_section_normalization`: combines John's affine normalization,
  chord symmetry around `x`, orientation adjustment by a coordinate reflection, and two-sided
  section volume bounds to construct `A : ℝⁿ ≃L[ℝ] ℝⁿ` with `det A = 1` such that
  `T z = x + √h • A⁻¹ z` satisfies `ball 0 ρ₁ ⊆ T⁻¹ S_u(x, h) ⊆ ball 0 ρ₂` with universal radii
  `0 < ρ₁ ≤ ρ₂` depending only on `(n, lam, Lam)`, together with the operator-norm bound
  `‖A‖ ≤ ρ₂ √h / r_in` whenever `ball x r_in ⊆ S_u(x, h)`.
-/

public section

noncomputable section

open PaperLib.PDE (mongeAmpereDet)
namespace TauCeti.PDE

open Filter InnerProductSpace Matrix MeasureTheory Metric Module Set Topology
open scoped ENNReal Gradient NNReal RealInnerProductSpace

section UnimodularNormalization

/-- Coordinate reflection in the `0`-th slot on `EuclideanSpace ℝ (Fin n)` (`n ≥ 1`): an isometry
with determinant `-1`. -/
private def coordReflection {n : ℕ} (hn : 0 < n) :
    EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) where
  toFun v := WithLp.toLp 2 (fun i ↦ if i = ⟨0, hn⟩ then -v i else v i)
  invFun v := WithLp.toLp 2 (fun i ↦ if i = ⟨0, hn⟩ then -v i else v i)
  left_inv v := by ext i; by_cases h : i = ⟨0, hn⟩ <;> simp [h]
  right_inv v := by ext i; by_cases h : i = ⟨0, hn⟩ <;> simp [h]
  map_add' v w := by ext i; by_cases h : i = ⟨0, hn⟩ <;> simp [h]; ring
  map_smul' c v := by ext i; by_cases h : i = ⟨0, hn⟩ <;> simp [h]
  norm_map' v := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases h : i = ⟨0, hn⟩ <;> simp [h]

private lemma det_coordReflection {n : ℕ} (hn : 0 < n) :
    (coordReflection hn).toLinearMap.det = -1 := by
  let b := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  rw [← LinearMap.det_toMatrix b]
  have hmat : LinearMap.toMatrix b b (coordReflection hn).toLinearMap =
      Matrix.diagonal (fun i : Fin n ↦ if i = ⟨0, hn⟩ then (-1 : ℝ) else 1) := by
    ext i j
    simp only [LinearMap.toMatrix_apply, b, OrthonormalBasis.coe_toBasis,
      OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_apply,
      EuclideanSpace.basisFun_repr, Matrix.diagonal_apply]
    change (coordReflection hn (EuclideanSpace.single j 1)) i = _
    simp only [coordReflection, LinearIsometryEquiv.coe_mk, LinearEquiv.coe_mk, LinearMap.coe_mk,
      AddHom.coe_mk, WithLp.ofLp_toLp, EuclideanSpace.single]
    change (if i = ⟨0, hn⟩ then -(Pi.single (M := fun _ ↦ ℝ) j (1 : ℝ) i)
      else Pi.single (M := fun _ ↦ ℝ) j (1 : ℝ) i) = _
    by_cases hij : i = j
    · subst hij; by_cases h0 : i = ⟨0, hn⟩ <;> simp [h0]
    · by_cases h0 : i = ⟨0, hn⟩
      · subst h0; simp [hij]
      · simp [h0, hij]
  rw [hmat, Matrix.det_diagonal]
  rw [Finset.prod_eq_single ⟨0, hn⟩ (fun j _ hj ↦ by simp [hj]) (by simp)]
  simp

/-- **Unimodular normalization of compactly contained sections.** Given `n ≥ 1` and `0 < lam ≤ Lam`,
there exist universal radii `0 < ρ₁ ≤ ρ₂` such that every bounded section `S = S_u(x, h)` (`h > 0`,
`closure S ⊆ Ω`) of a convex `C²` potential `u` with `lam ≤ det D²u ≤ Lam` admits a continuous
linear equivalence `A` with `det A = 1` such that `T z = x + √h • A⁻¹ z` satisfies
`ball 0 ρ₁ ⊆ T⁻¹ S ⊆ ball 0 ρ₂`. Moreover, if `ball x r_in ⊆ S`, then `‖A‖ ≤ ρ₂ √h / r_in`. -/
theorem exists_unimodular_section_normalization {n : ℕ} (hn : 0 < n)
    {lam Lam : ℝ} (hlam : 0 < lam) (hlamLam : lam ≤ Lam) :
    ∃ (ρ₁ ρ₂ : ℝ), 0 < ρ₁ ∧ ρ₁ ≤ ρ₂ ∧
      ∀ {Ω : Set (EuclideanSpace ℝ (Fin n))} {u : EuclideanSpace ℝ (Fin n) → ℝ}
        {x : EuclideanSpace ℝ (Fin n)} {h : ℝ},
        IsOpen Ω → ContDiffOn ℝ 2 u Ω → ConvexOn ℝ Ω u →
        (∀ p ∈ Ω, lam ≤ mongeAmpereDet u p ∧ mongeAmpereDet u p ≤ Lam) →
        x ∈ Ω → 0 < h →
        let S := TauCeti.convexSection Ω u x (innerₗ _ (∇ u x)) h
        Bornology.IsBounded S → closure S ⊆ Ω →
        ∃ A : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n),
          A.toLinearMap.det = 1 ∧
          ball (0 : EuclideanSpace ℝ (Fin n)) ρ₁ ⊆ mongeAmpereSectionMap x h A ⁻¹' S ∧
          mongeAmpereSectionMap x h A ⁻¹' S ⊆ ball (0 : EuclideanSpace ℝ (Fin n)) ρ₂ ∧
          ∀ {r_in : ℝ}, 0 < r_in → ball x r_in ⊆ S →
            ‖(A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))‖ ≤
              ρ₂ * Real.sqrt h / r_in := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  have hLam : 0 < Lam := hlam.trans_le hlamLam
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  obtain ⟨r_J, hr_J, hJohn⟩ :=
    TauCeti.exists_affineEquiv_ball_subset_image_subset_ball (EuclideanSpace ℝ (Fin n))
  obtain ⟨C_ch, hC_ch⟩ :=
    TauCeti.exists_add_smul_sub_mem_of_mongeAmpereMeasure_le volume (E := EuclideanSpace ℝ (Fin n))
  obtain ⟨C_lo, hVol_lo⟩ :=
    TauCeti.exists_ofReal_pow_le_mul_measure_convexSection_mul_mongeAmpereMeasure volume
      (E := EuclideanSpace ℝ (Fin n))
  obtain ⟨C_hi, hVol_hi⟩ :=
    TauCeti.exists_mul_measure_convexSection_sq_le_mul_ofReal_pow volume
      (E := EuclideanSpace ℝ (Fin n))
  set ω : ℝ := volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1)
  have hω : 0 < ω := ENNReal.toReal_pos (measure_ball_pos volume _ one_pos).ne'
    measure_ball_lt_top.ne
  set τ₁ : ℝ := lam / (2 * ((C_ch : ℝ) + 1) * Lam)
  have hτ₁ : 0 < τ₁ := by positivity
  set c_J : ℝ := τ₁ / (1 + τ₁) * r_J
  have hc_J : 0 < c_J := by positivity
  set K_lo : ℝ := ω * c_J ^ n / Real.sqrt (((C_hi : ℝ) + 1) / lam)
  set K_hi : ℝ := ω * (2 : ℝ) ^ n * Real.sqrt (((C_lo : ℝ) + 1) * Lam)
  have hK_lo : 0 < K_lo := by positivity
  have hK_hi : 0 < K_hi := by positivity
  set ρ₁ : ℝ := K_hi ^ (-(n : ℝ)⁻¹) * c_J
  set ρ₂ : ℝ := max ρ₁ (K_lo ^ (-(n : ℝ)⁻¹) * 2)
  have hρ₁ : 0 < ρ₁ := by positivity
  refine ⟨ρ₁, ρ₂, hρ₁, le_max_left _ _, fun {Ω u x h} hΩ hu_cd hu_conv hdet hx hh hSb hScl ↦ ?_⟩
  classical
  set S := TauCeti.convexSection Ω u x (innerₗ _ (∇ u x)) h
  have hℓ : Continuous (innerₗ (EuclideanSpace ℝ (Fin n)) (∇ u x)) :=
    (innerₗ _ (∇ u x)).continuous_of_finiteDimensional
  have hSo : IsOpen S := TauCeti.isOpen_convexSection hΩ hu_cd.continuousOn hℓ
  have hSc : Convex ℝ S := TauCeti.convex_convexSection hu_conv
  have hxS : x ∈ S := TauCeti.mem_convexSection_iff.mpr ⟨hx, by simp [hh]⟩
  obtain ⟨Φ, hΦ_in, hΦ_out⟩ := hJohn S hSc hSb (by rw [hSo.interior_eq]; exact ⟨x, hxS⟩)
  have hchord_S : ∀ z ∈ S, x + τ₁ • (x - z) ∈ S := fun z hz ↦ by
    have hlt_ch : (C_ch : ℝ) * Lam * h ^ n * τ₁ < lam * h ^ n := by
      have hrew : (C_ch : ℝ) * Lam * h ^ n * τ₁ =
          ((C_ch : ℝ) / (2 * ((C_ch : ℝ) + 1))) * (lam * h ^ n) := by
        simp only [τ₁]; field_simp [hLam.ne', (by positivity : (C_ch : ℝ) + 1 ≠ 0)]
      rw [hrew]
      exact mul_lt_of_lt_one_left (by positivity)
        (by rw [div_lt_one (by positivity)]; linarith [C_ch.coe_nonneg])
    exact chord_mem_of_convexSection hC_ch hlam hlamLam hΩ hu_cd hu_conv hdet hx hSb hScl
      hxS hh.le (by simp) hz hτ₁.le hlt_ch
  set L₀ : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n) :=
    Φ.linear.toContinuousLinearEquiv
  have hΦ_sub : ∀ z, Φ z - Φ x = L₀ (z - x) := fun z ↦ by
    have h := Φ.map_vadd x (z - x)
    simp only [vadd_eq_add, sub_add_cancel] at h
    rw [h]; simp [L₀]
  have hL₀_in : ball (0 : EuclideanSpace ℝ (Fin n)) c_J ⊆ (fun z ↦ L₀ (z - x)) '' S := by
    intro e he
    rw [mem_ball_zero_iff] at he
    set w := -(((1 + τ₁) / τ₁) • e)
    have hw_mem : w ∈ Φ '' S := hΦ_in (by
      rw [mem_ball_zero_iff, show ‖w‖ = (1 + τ₁) / τ₁ * ‖e‖ by
        rw [show w = -(((1 + τ₁) / τ₁) • e) from rfl, norm_neg, norm_smul,
          Real.norm_of_nonneg (by positivity)]]
      calc (1 + τ₁) / τ₁ * ‖e‖ < (1 + τ₁) / τ₁ * c_J :=
            mul_lt_mul_of_pos_left he (by positivity)
        _ = r_J := by simp only [c_J]; field_simp [hτ₁.ne', (by linarith : 1 + τ₁ ≠ 0)])
    obtain ⟨z, hzS, hwz⟩ := hw_mem
    have hpS : x + τ₁ • (x - z) ∈ S := hchord_S z hzS
    have h0_mem : (0 : EuclideanSpace ℝ (Fin n)) ∈ Φ '' S := hΦ_in (mem_ball_self hr_J)
    obtain ⟨z₀, hz₀S, hz₀_eq⟩ := h0_mem
    have hab : (1 + τ₁)⁻¹ + τ₁ / (1 + τ₁) = 1 := by
      field_simp [(by linarith : 1 + τ₁ ≠ 0)]
    have hcomb_S : (1 + τ₁)⁻¹ • (x + τ₁ • (x - z)) + (τ₁ / (1 + τ₁)) • z₀ ∈ S :=
      hSc hpS hz₀S (by positivity) (by positivity) hab
    refine ⟨(1 + τ₁)⁻¹ • (x + τ₁ • (x - z)) + (τ₁ / (1 + τ₁)) • z₀, hcomb_S, ?_⟩
    have hΦ_comb : Φ ((1 + τ₁)⁻¹ • (x + τ₁ • (x - z)) + (τ₁ / (1 + τ₁)) • z₀) =
        (1 + τ₁)⁻¹ • Φ (x + τ₁ • (x - z)) + (τ₁ / (1 + τ₁)) • Φ z₀ := by
      have h1t : (1 + τ₁)⁻¹ = 1 - τ₁ / (1 + τ₁) := by
        field_simp [(by linarith : 1 + τ₁ ≠ 0)]; ring
      have hline : ∀ a b : EuclideanSpace ℝ (Fin n),
          (1 + τ₁)⁻¹ • a + (τ₁ / (1 + τ₁)) • b =
            AffineMap.lineMap a b (τ₁ / (1 + τ₁)) := fun a b ↦ by
        rw [AffineMap.lineMap_apply_module', h1t]; module
      rw [hline, hline, Φ.apply_lineMap]
    have hΦ_p : Φ (x + τ₁ • (x - z)) = Φ x + τ₁ • (Φ x - Φ z) := by
      have hline : ∀ a b : EuclideanSpace ℝ (Fin n),
          a + τ₁ • (a - b) = AffineMap.lineMap a b (-τ₁) := fun a b ↦ by
        rw [AffineMap.lineMap_apply_module']; module
      rw [hline, hline, Φ.apply_lineMap]
    dsimp only
    rw [← hΦ_sub, hΦ_comb, hΦ_p, hz₀_eq, smul_zero, add_zero]
    have hτw : -(τ₁ • Φ z) = (1 + τ₁) • e := by
      rw [hwz, show w = -(((1 + τ₁) / τ₁) • e) from rfl, smul_neg, neg_neg, smul_smul]
      congr 1; field_simp [hτ₁.ne']
    have hp_eq : Φ x + τ₁ • (Φ x - Φ z) = (1 + τ₁) • (Φ x + e) := by
      calc Φ x + τ₁ • (Φ x - Φ z) = Φ x + τ₁ • Φ x + (-(τ₁ • Φ z)) := by module
        _ = (1 + τ₁) • Φ x + (1 + τ₁) • e := by rw [hτw]; module
        _ = (1 + τ₁) • (Φ x + e) := by module
    rw [hp_eq, smul_smul, inv_mul_cancel₀ (by linarith : 1 + τ₁ ≠ 0), one_smul, add_sub_cancel_left]
  have hL₀_out : (fun z ↦ L₀ (z - x)) '' S ⊆ ball (0 : EuclideanSpace ℝ (Fin n)) 2 := by
    rintro _ ⟨z, hzS, rfl⟩
    dsimp only
    rw [← hΦ_sub, mem_ball_zero_iff]
    have h1 : ‖Φ z‖ < 1 := by simpa [mem_ball_zero_iff] using hΦ_out ⟨z, hzS, rfl⟩
    have h2 : ‖Φ x‖ < 1 := by simpa [mem_ball_zero_iff] using hΦ_out ⟨x, hxS, rfl⟩
    exact (norm_sub_le (Φ z) (Φ x)).trans_lt (by linarith)
  have hdet0_ne : L₀.toLinearMap.det ≠ 0 := (LinearEquiv.isUnit_det' L₀.toLinearEquiv).ne_zero
  obtain ⟨L₁, hdet1_pos, hL₁_in, hL₁_out⟩ :
      ∃ L₁ : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n),
        0 < L₁.toLinearMap.det ∧
        ball (0 : EuclideanSpace ℝ (Fin n)) c_J ⊆ (fun z ↦ L₁ (z - x)) '' S ∧
        (fun z ↦ L₁ (z - x)) '' S ⊆ ball (0 : EuclideanSpace ℝ (Fin n)) 2 := by
    rcases lt_or_gt_of_ne hdet0_ne with hneg | hpos
    · let R := (coordReflection hn).toContinuousLinearEquiv
      let L₁ : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n) := L₀.trans R
      have hdet1 : L₁.toLinearMap.det = -L₀.toLinearMap.det := by
        change (R.toLinearMap.comp L₀.toLinearMap).det = -L₀.toLinearMap.det
        rw [LinearMap.det_comp, show R.toLinearMap = (coordReflection hn).toLinearMap from rfl,
          det_coordReflection hn, neg_one_mul]
      refine ⟨L₁, by linarith, fun e he ↦ ?_, fun _ ⟨z, hzS, hze⟩ ↦ ?_⟩
      · have hRe : R.symm e ∈ ball (0 : EuclideanSpace ℝ (Fin n)) c_J := by
          rw [mem_ball_zero_iff] at he ⊢
          simpa [R, LinearIsometryEquiv.norm_map] using he
        obtain ⟨z, hzS, hze⟩ := hL₀_in hRe
        exact ⟨z, hzS, by simp [L₁, hze]⟩
      · rw [← hze, mem_ball_zero_iff]
        have h1 : ‖L₀ (z - x)‖ < 2 := by
          simpa [mem_ball_zero_iff] using hL₀_out ⟨z, hzS, rfl⟩
        simpa only [L₁, R, ContinuousLinearEquiv.trans_apply,
          LinearIsometryEquiv.coe_toContinuousLinearEquiv, LinearIsometryEquiv.norm_map] using h1
    · exact ⟨L₀, hpos, hL₀_in, hL₀_out⟩
  set d := L₁.toLinearMap.det
  set s := d ^ (-(n : ℝ)⁻¹)
  have hs_pos : 0 < s := Real.rpow_pos_of_pos hdet1_pos _
  let A : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n) :=
    L₁.trans (ContinuousLinearEquiv.smulLeft (Units.mk0 s hs_pos.ne'))
  have hA_apply : ∀ v, A v = s • L₁ v := fun _ ↦ rfl
  have hdetA : A.toLinearMap.det = 1 := by
    have hsmul : A.toLinearMap = s • L₁.toLinearMap := by ext v; simp [hA_apply]
    rw [hsmul, LinearMap.det_smul, finrank_euclideanSpace, Fintype.card_fin]
    have hsn : s ^ n = d⁻¹ := by
      rw [← Real.rpow_natCast, show s = d ^ (-(n : ℝ)⁻¹) from rfl,
        ← Real.rpow_mul hdet1_pos.le, neg_mul, inv_mul_cancel₀ hn_pos.ne', Real.rpow_neg_one]
    rw [hsn, inv_mul_cancel₀ hdet1_pos.ne']
  have hMA := mongeAmpereMeasure_bounds_of_contDiffOn hΩ hu_cd hu_conv hdet
  have hvol_S_fin : volume S ≠ ∞ := hSb.measure_lt_top.ne
  have hvol_S_pos : 0 < volume.real S :=
    ENNReal.toReal_pos (hSo.measure_pos volume ⟨x, hxS⟩).ne' hvol_S_fin
  have hvol_lo : h ^ n ≤ ((C_lo : ℝ) + 1) * Lam * (volume.real S) ^ 2 := by
    have h1 := hVol_lo Ω u x (innerₗ _ (∇ u x)) h hΩ hu_conv hx hSb hScl
    rw [finrank_euclideanSpace, Fintype.card_fin] at h1
    have hSΩ : S ∩ Ω = S := inter_eq_left.mpr TauCeti.convexSection_subset
    have hMA_S : TauCeti.mongeAmpereMeasure volume
        (fun y ↦ if y ∈ Ω then (u y : EReal) else ⊤) S ≤ (Lam.toNNReal : ℝ≥0) * volume S := by
      have hle := Measure.le_iff'.mp hMA.2 S
      simpa [Measure.restrict_apply hSo.measurableSet, hSΩ] using hle
    have h2 : ENNReal.ofReal (h ^ n) ≤
        ENNReal.ofReal (((C_lo : ℝ) + 1) * Lam * (volume.real S) ^ 2) := by
      rw [ENNReal.ofReal_pow hh.le]
      refine h1.trans ((mul_le_mul_of_nonneg_left hMA_S zero_le).trans ?_)
      have hvol_eq : volume S = ENNReal.ofReal (volume.real S) :=
        (ENNReal.ofReal_toReal hvol_S_fin).symm
      rw [hvol_eq, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_coe_nnreal,
        Real.coe_toNNReal _ hLam.le]
      calc ENNReal.ofReal C_lo * ENNReal.ofReal (volume.real S) *
              (ENNReal.ofReal Lam * ENNReal.ofReal (volume.real S))
          = ENNReal.ofReal ((C_lo : ℝ) * Lam * (volume.real S) ^ 2) := by
            rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
              ← ENNReal.ofReal_mul (by positivity)]
            congr 1; ring
        _ ≤ ENNReal.ofReal (((C_lo : ℝ) + 1) * Lam * (volume.real S) ^ 2) :=
            ENNReal.ofReal_le_ofReal (by nlinarith [sq_nonneg (volume.real S)])
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h2
  have hvol_hi : lam * (volume.real S) ^ 2 ≤ ((C_hi : ℝ) + 1) * h ^ n := by
    have hsup : ∀ y ∈ Ω, u x + ((innerₗ _ (∇ u x)) y - (innerₗ _ (∇ u x)) x) ≤ u y := fun y hy ↦ by
      rw [← map_sub, innerₗ_apply_apply]; exact convexOn_tangent_plane_le hΩ hu_cd hu_conv hx hy
    have h1 := hVol_hi Ω u x (innerₗ _ (∇ u x)) h lam.toNNReal hΩ hu_conv hsup hSb hScl hMA.1
    rw [finrank_euclideanSpace, Fintype.card_fin] at h1
    have hvol_eq : volume S = ENNReal.ofReal (volume.real S) :=
      (ENNReal.ofReal_toReal hvol_S_fin).symm
    rw [hvol_eq, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_coe_nnreal,
      Real.coe_toNNReal _ hlam.le, ← ENNReal.ofReal_pow hvol_S_pos.le,
      ← ENNReal.ofReal_mul hlam.le, ← ENNReal.ofReal_pow hh.le,
      ← ENNReal.ofReal_mul C_hi.coe_nonneg] at h1
    have hreal := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h1
    nlinarith [pow_nonneg hh.le n]
  have himg_vol : volume.real ((fun z ↦ L₁ (z - x)) '' S) = d * volume.real S := by
    have heq_set : (fun z ↦ L₁ (z - x)) '' S = L₁.toLinearMap '' ((fun z ↦ z + (-x)) '' S) := by
      ext w
      constructor
      · rintro ⟨z, hz, rfl⟩; exact ⟨z + (-x), ⟨z, hz, rfl⟩, by simp [sub_eq_add_neg]⟩
      · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩; exact ⟨z, hz, by simp [sub_eq_add_neg]⟩
    rw [heq_set, Measure.real, Measure.addHaar_image_linearMap, abs_of_pos hdet1_pos,
      image_add_right, measure_preimage_add_right, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal hdet1_pos.le]
    rfl
  have hball_vol : ∀ r : ℝ, 0 < r →
      volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) r) = r ^ n * ω := fun r hr ↦ by
    rw [Measure.real, Measure.addHaar_ball_of_pos volume 0 hr, finrank_euclideanSpace,
      Fintype.card_fin, ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hr.le n)]
    rfl
  have hdvol_lo : ω * c_J ^ n ≤ d * volume.real S := by
    have h := measureReal_mono hL₁_in
      ((measure_mono hL₁_out).trans_lt (measure_ball_lt_top (μ := volume))).ne
    rw [himg_vol, hball_vol c_J hc_J] at h; linarith
  have hdvol_hi : d * volume.real S ≤ ω * (2 : ℝ) ^ n := by
    have h := measureReal_mono hL₁_out (measure_ball_lt_top (μ := volume)).ne
    rw [himg_vol, hball_vol 2 two_pos] at h; linarith
  have hsh_n : (Real.sqrt h) ^ n = Real.sqrt (h ^ n) := by
    rw [← Real.sqrt_sq (pow_nonneg (Real.sqrt_nonneg h) n), ← pow_mul, mul_comm, pow_mul,
      Real.sq_sqrt hh.le]
  have hvol_S_upper : volume.real S ≤ Real.sqrt (((C_hi : ℝ) + 1) / lam) * Real.sqrt (h ^ n) := by
    rw [← Real.sqrt_mul (by positivity), ← Real.sqrt_sq hvol_S_pos.le]
    exact Real.sqrt_le_sqrt (by rw [div_mul_eq_mul_div, le_div_iff₀ hlam]; linarith)
  have hvol_S_lower : Real.sqrt (h ^ n) / Real.sqrt (((C_lo : ℝ) + 1) * Lam) ≤ volume.real S := by
    rw [div_le_iff₀ (Real.sqrt_pos.mpr (by positivity)), ← Real.sqrt_sq hvol_S_pos.le,
      ← Real.sqrt_mul (by positivity)]
    exact Real.sqrt_le_sqrt (by linarith)
  have hdh_lo : K_lo ≤ d * (Real.sqrt h) ^ n := by
    rw [hsh_n, show K_lo = ω * c_J ^ n / Real.sqrt (((C_hi : ℝ) + 1) / lam) from rfl,
      div_le_iff₀ (Real.sqrt_pos.mpr (by positivity))]
    have h1 := mul_le_mul_of_nonneg_left hvol_S_upper hdet1_pos.le
    linarith
  have hdh_hi : d * (Real.sqrt h) ^ n ≤ K_hi := by
    rw [hsh_n]
    have h1 := mul_le_mul_of_nonneg_left hvol_S_lower hdet1_pos.le
    rw [mul_div_assoc', div_le_iff₀ (Real.sqrt_pos.mpr (by positivity))] at h1
    calc d * Real.sqrt (h ^ n) ≤ d * volume.real S * Real.sqrt (((C_lo : ℝ) + 1) * Lam) := h1
      _ ≤ ω * (2 : ℝ) ^ n * Real.sqrt (((C_lo : ℝ) + 1) * Lam) :=
          mul_le_mul_of_nonneg_right hdvol_hi (Real.sqrt_nonneg _)
  have hs_div_eq : s / Real.sqrt h = (d * (Real.sqrt h) ^ n) ^ (-(n : ℝ)⁻¹) := by
    have hsh_pos : 0 < Real.sqrt h := Real.sqrt_pos.mpr hh
    rw [Real.mul_rpow hdet1_pos.le (pow_nonneg hsh_pos.le n), ← Real.rpow_natCast (Real.sqrt h) n,
      ← Real.rpow_mul hsh_pos.le, mul_neg, mul_inv_cancel₀ hn_pos.ne', Real.rpow_neg_one,
      div_eq_mul_inv]
  have hs_div_lo : K_hi ^ (-(n : ℝ)⁻¹) ≤ s / Real.sqrt h := by
    rw [hs_div_eq, Real.rpow_neg hK_hi.le, Real.rpow_neg (by positivity)]
    exact inv_anti₀ (Real.rpow_pos_of_pos (by positivity) _)
      (Real.rpow_le_rpow (by positivity) hdh_hi (by positivity))
  have hs_div_hi : s / Real.sqrt h ≤ K_lo ^ (-(n : ℝ)⁻¹) := by
    rw [hs_div_eq, Real.rpow_neg (by positivity), Real.rpow_neg hK_lo.le]
    exact inv_anti₀ (Real.rpow_pos_of_pos hK_lo _)
      (Real.rpow_le_rpow hK_lo.le hdh_lo (by positivity))
  have hpre_eq : mongeAmpereSectionMap x h A ⁻¹' S =
      (fun z ↦ (s / Real.sqrt h) • L₁ (z - x)) '' S := by
    rw [← image_normalizingMap_eq_preimage_sectionMap x hh A S]
    ext w; simp [hA_apply, smul_smul, div_eq_mul_inv, mul_comm]
  have hT_in : ball (0 : EuclideanSpace ℝ (Fin n)) ρ₁ ⊆ mongeAmpereSectionMap x h A ⁻¹' S := by
    rw [hpre_eq]; intro w hw
    rw [mem_ball_zero_iff] at hw
    have hs_div_pos : 0 < s / Real.sqrt h := div_pos hs_pos (Real.sqrt_pos.mpr hh)
    have hw' : (s / Real.sqrt h)⁻¹ • w ∈ ball (0 : EuclideanSpace ℝ (Fin n)) c_J := by
      rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hs_div_pos.le)]
      calc (s / Real.sqrt h)⁻¹ * ‖w‖ < (s / Real.sqrt h)⁻¹ * ρ₁ :=
            mul_lt_mul_of_pos_left hw (inv_pos.mpr hs_div_pos)
        _ ≤ (K_hi ^ (-(n : ℝ)⁻¹))⁻¹ * (K_hi ^ (-(n : ℝ)⁻¹) * c_J) := by gcongr
        _ = c_J := by rw [← mul_assoc, inv_mul_cancel₀ (Real.rpow_pos_of_pos hK_hi _).ne', one_mul]
    obtain ⟨z, hzS, hze⟩ := hL₁_in hw'
    dsimp only at hze
    exact ⟨z, hzS, by dsimp only; rw [hze, smul_smul, mul_inv_cancel₀ hs_div_pos.ne', one_smul]⟩
  have hT_out : mongeAmpereSectionMap x h A ⁻¹' S ⊆ ball (0 : EuclideanSpace ℝ (Fin n)) ρ₂ := by
    rw [hpre_eq]; rintro _ ⟨z, hzS, rfl⟩
    rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg (by positivity)]
    have h1 : ‖L₁ (z - x)‖ < 2 := by simpa [mem_ball_zero_iff] using hL₁_out ⟨z, hzS, rfl⟩
    calc s / Real.sqrt h * ‖L₁ (z - x)‖ < s / Real.sqrt h * 2 :=
          mul_lt_mul_of_pos_left h1 (div_pos hs_pos (Real.sqrt_pos.mpr hh))
      _ ≤ K_lo ^ (-(n : ℝ)⁻¹) * 2 := mul_le_mul_of_nonneg_right hs_div_hi zero_le_two
      _ ≤ ρ₂ := le_max_right _ _
  refine ⟨A, hdetA, hT_in, hT_out, fun {r_in} hr_in hball_in ↦ ?_⟩
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  by_cases hv : v = 0
  · simp [hv]
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
  have hlim : Tendsto (fun t : ℝ ↦ (ρ₂ * Real.sqrt h / (t * r_in)) * ‖v‖) (𝓝[<] 1)
      (𝓝 ((ρ₂ * Real.sqrt h / r_in) * ‖v‖)) := by
    have hcont : ContinuousAt (fun t : ℝ ↦ (ρ₂ * Real.sqrt h / (t * r_in)) * ‖v‖) 1 :=
      (continuousAt_const.div (continuousAt_id.mul continuousAt_const)
        (by simp [hr_in.ne'])).mul continuousAt_const
    simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
  have hmem : ∀ᶠ t : ℝ in 𝓝[<] 1, t ∈ Ioo (0 : ℝ) 1 ∧
      (ρ₂ * Real.sqrt h / (t * r_in)) * ‖v‖ < (ρ₂ * Real.sqrt h / r_in) * ‖v‖ + ε := by
    filter_upwards [hlim.eventually (Iio_mem_nhds (lt_add_of_pos_right _ hε)),
      nhdsWithin_le_nhds (Ioi_mem_nhds zero_lt_one), self_mem_nhdsWithin] with t hbd h0 h1
    exact ⟨⟨h0, h1⟩, hbd⟩
  obtain ⟨t, ⟨ht_pos, ht_lt1⟩, ht_bd⟩ := hmem.exists
  set z := x + (t * r_in / ‖v‖) • v
  have hzS : z ∈ S := hball_in (by
    rw [mem_ball, dist_eq_norm, show z - x = (t * r_in / ‖v‖) • v by simp [z],
      norm_smul, Real.norm_of_nonneg (by positivity),
      div_mul_cancel₀ _ hv_pos.ne']
    exact mul_lt_of_lt_one_left hr_in ht_lt1)
  have hAw : (Real.sqrt h)⁻¹ • A (z - x) ∈ ball (0 : EuclideanSpace ℝ (Fin n)) ρ₂ :=
    hT_out (by
      rw [← image_normalizingMap_eq_preimage_sectionMap x hh A S]
      exact ⟨z, hzS, rfl⟩)
  rw [mem_ball_zero_iff, show z - x = (t * r_in / ‖v‖) • v by simp [z], map_smul, smul_smul,
    norm_smul, Real.norm_of_nonneg (by positivity)] at hAw
  have hnorm_Av : ‖A v‖ < (ρ₂ * Real.sqrt h / (t * r_in)) * ‖v‖ := by
    have hfac : 0 < (Real.sqrt h)⁻¹ * (t * r_in / ‖v‖) := by positivity
    calc ‖A v‖ = ((Real.sqrt h)⁻¹ * (t * r_in / ‖v‖))⁻¹ *
            ((Real.sqrt h)⁻¹ * (t * r_in / ‖v‖) * ‖A v‖) := by
          rw [← mul_assoc, inv_mul_cancel₀ hfac.ne', one_mul]
      _ < ((Real.sqrt h)⁻¹ * (t * r_in / ‖v‖))⁻¹ * ρ₂ :=
          mul_lt_mul_of_pos_left hAw (inv_pos.mpr hfac)
      _ = (ρ₂ * Real.sqrt h / (t * r_in)) * ‖v‖ := by
          field_simp [(Real.sqrt_pos.mpr hh).ne', ht_pos.ne', hr_in.ne', hv_pos.ne']
  exact hnorm_Av.trans ht_bd

end UnimodularNormalization

end TauCeti.PDE
