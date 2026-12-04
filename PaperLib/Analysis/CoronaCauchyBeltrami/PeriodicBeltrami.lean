module

public import PaperLib.Analysis.CoronaCauchyBeltrami.MeasurableRiemann.Basic

import PaperLib.Analysis.CoronaCauchyBeltrami.MeasurableRiemann
import PaperLib.Meta.Megatheorem

/-!
# Doubly Periodic Beltrami Torus Descent and Parameter Bundle Homeomorphisms

This module develops the doubly periodic torus descent and parameter-family continuity consequences
of the global measurable Riemann mapping theorem:

1. **Under standard Lean axioms, doubly periodic `ℤ + i ℤ` lattice equivariance, marked torus
   descent, and spherical
   family continuity** (`Complex.latticeShift_eq_add`,
   `Complex.markedComplexTorusHomeomorphOfShifts`,
   `Complex.continuous_uncurry_sphere_of_chordalDist_bound`): integer-lattice shift linearity,
   quotient torus homeomorphisms `MarkedComplexTorus UpperHalfPlane.I ≃ₜ MarkedComplexTorus τ`, and
   joint continuity on `X × OnePoint ℂ` from locally uniform `sphericalChordalDist` convergence.
2. **`@[megatheorem_corollary]` periodic Beltrami torus descent and modulus continuity**
   (`Complex.planarRestriction_add_one_and_I_of_periodic`,
   `Complex.markedComplexTorusHomeomorphOfPeriodicBeltrami`,
   `Complex.exists_markedComplexTorusHomeomorph_of_periodicBeltrami`,
   `Complex.continuous_period_of_doublyPeriodic_beltramiFamily`): automatic shift equations,
   homotopy positivity `0 < Im(f_Φ(i))` for `(ℤ + i ℤ)`-periodic global `k`-Beltrami coefficients,
   existence of induced marked torus homeomorphisms, and continuity of the torus modulus map
   `X → ℍ`.
3. **`@[megatheorem_corollary]` joint parameter continuity and spherical bundle homeomorphisms**
   (`Complex.continuous_uncurry_planarRestriction_of_beltramiFamily`,
   `Complex.continuous_uncurry_spherical_of_beltramiFamily`,
   `Complex.continuous_prod_sphere_of_beltramiFamily`,
   `Complex.prodOnePointHomeomorphOfBeltramiFamily`): joint continuity of `(x, z) ↦ f_{Φ_x}(z)`,
   `(x, p) ↦ Φ_x(p)`, and the fiberwise skew-product `(x, p) ↦ (x, Φ_x(p))` for `L^∞`-continuous
   Beltrami families, and bundled product homeomorphisms `(X × OnePoint ℂ) ≃ₜ (X × OnePoint ℂ)`
   over compact Hausdorff parameter spaces `X`.

## Main declarations

- Under standard Lean axioms: `Complex.latticeShift_eq_add`,
  `Complex.markedComplexTorusHomeomorphOfShifts`,
  `Complex.markedComplexTorusHomeomorphOfShifts_mk`,
  `Complex.markedComplexTorusHomeomorphOfShifts_symm_mk`,
  `Complex.continuous_uncurry_sphere_of_chordalDist_bound`.
- `@[megatheorem_corollary]`: `Complex.planarRestriction_add_one_and_I_of_periodic`,
  `Complex.markedComplexTorusHomeomorphOfPeriodicBeltrami`,
  `Complex.exists_markedComplexTorusHomeomorph_of_periodicBeltrami`,
  `Complex.continuous_uncurry_planarRestriction_of_beltramiFamily`,
  `Complex.continuous_period_of_doublyPeriodic_beltramiFamily`,
  `Complex.continuous_uncurry_spherical_of_beltramiFamily`,
  `Complex.continuous_prod_sphere_of_beltramiFamily`,
  `Complex.prodOnePointHomeomorphOfBeltramiFamily`,
  `Complex.prodOnePointHomeomorphOfBeltramiFamily_apply`,
  `Complex.prodOnePointHomeomorphOfBeltramiFamily_symm_apply`.
-/

@[expose] public section

namespace Complex

open Set Metric Filter MeasureTheory OnePoint
open scoped ComplexConjugate Topology UpperHalfPlane

section DoublyPeriodicTorusDescentAndBundleHomeomorphisms

/-- Unconditional `ℤ + i ℤ` lattice equivariance: if `w (z + 1) = w z + 1` and
`w (z + I) = w z + τ` for all `z ∈ ℂ`, then `w (z + m + n * I) = w z + m + n * τ` for all
`z ∈ ℂ` and `m, n : ℤ`. -/
theorem latticeShift_eq_add {w : ℂ → ℂ} {τ : ℂ}
    (h1 : ∀ z : ℂ, w (z + 1) = w z + 1) (hI : ∀ z : ℂ, w (z + I) = w z + τ)
    (z : ℂ) (m n : ℤ) :
    w (z + (m : ℂ) + (n : ℂ) * I) = w z + (m : ℂ) + (n : ℂ) * τ := by
  have hnat : ∀ {c d : ℂ}, (∀ u : ℂ, w (u + c) = w u + d) →
      ∀ (u : ℂ) (k : ℕ), w (u + (k : ℂ) * c) = w u + (k : ℂ) * d := by
    intro c d hcd u k
    induction k with
    | zero => simp
    | succ k ih =>
      push_cast
      rw [show u + ((k : ℂ) + 1) * c = u + (k : ℂ) * c + c by ring, hcd, ih]
      ring
  have hint : ∀ {c d : ℂ}, (∀ u : ℂ, w (u + c) = w u + d) →
      ∀ (u : ℂ) (k : ℤ), w (u + (k : ℂ) * c) = w u + (k : ℂ) * d := by
    intro c d hcd u k
    rcases Int.eq_nat_or_neg k with ⟨a, rfl | rfl⟩
    · simpa using hnat hcd u a
    · have ha := hnat hcd (u - (a : ℂ) * c) a
      rw [sub_add_cancel] at ha
      push_cast
      rw [neg_mul, ← sub_eq_add_neg]
      linear_combination -ha
  have hm := hint (c := 1) (d := 1) (by simpa using h1) z m
  simp only [mul_one] at hm
  rw [hint (c := I) (d := τ) hI (z + (m : ℂ)) n, hm]

/-- Induced homeomorphism `MarkedComplexTorus UpperHalfPlane.I ≃ₜ MarkedComplexTorus τ` (`τ : ℍ`)
associated with any planar homeomorphism `w : ℂ ≃ₜ ℂ` satisfying `w (z + 1) = w z + 1` and
`w (z + I) = w z + τ`. -/
noncomputable def markedComplexTorusHomeomorphOfShifts {τ : ℍ} (w : ℂ ≃ₜ ℂ)
    (h1 : ∀ z : ℂ, w (z + 1) = w z + 1) (hI : ∀ z : ℂ, w (z + I) = w z + τ) :
    MarkedComplexTorus UpperHalfPlane.I ≃ₜ MarkedComplexTorus τ := by
  have hlattice_symm : ∀ u : ℂ, ∀ m n : ℤ,
      w.symm (u + (m : ℂ) + (n : ℂ) * (τ : ℂ)) = w.symm u + (m : ℂ) + (n : ℂ) * I := fun u m n ↦
    w.injective <| by rw [w.apply_symm_apply, latticeShift_eq_add h1 hI (w.symm u) m n,
      w.apply_symm_apply]
  have hmk_eq : ∀ (σ : ℍ) (z : ℂ), markedComplexTorusMk σ z = Quotient.mk _ z :=
    markedComplexTorusMk_apply
  let toFun : MarkedComplexTorus UpperHalfPlane.I → MarkedComplexTorus τ :=
    Quotient.lift (fun z ↦ markedComplexTorusMk τ (w z)) fun z₁ z₂ hrel ↦ by
      have hmem : z₁ - z₂ ∈ periodLattice UpperHalfPlane.I := by
        rw [← markedComplexTorusMk_eq_iff, hmk_eq, hmk_eq]; exact Quotient.sound hrel
      obtain ⟨m, n, hmn⟩ := mem_periodLattice_iff.mp hmem
      have hz₁ : z₁ = z₂ + (m : ℂ) + (n : ℂ) * I := by
        have hI_coe : ((UpperHalfPlane.I : ℍ) : ℂ) = I := rfl
        rw [hI_coe] at hmn; linear_combination -hmn
      rw [hz₁, latticeShift_eq_add h1 hI z₂ m n, markedComplexTorusMk_eq_iff,
        mem_periodLattice_iff]
      exact ⟨m, n, by ring⟩
  let invFun : MarkedComplexTorus τ → MarkedComplexTorus UpperHalfPlane.I :=
    Quotient.lift (fun u ↦ markedComplexTorusMk UpperHalfPlane.I (w.symm u)) fun u₁ u₂ hrel ↦ by
      have hmem : u₁ - u₂ ∈ periodLattice τ := by
        rw [← markedComplexTorusMk_eq_iff, hmk_eq, hmk_eq]; exact Quotient.sound hrel
      obtain ⟨m, n, hmn⟩ := mem_periodLattice_iff.mp hmem
      have hu₁ : u₁ = u₂ + (m : ℂ) + (n : ℂ) * (τ : ℂ) := by linear_combination -hmn
      rw [hu₁, hlattice_symm u₂ m n, markedComplexTorusMk_eq_iff, mem_periodLattice_iff]
      have hI_coe : ((UpperHalfPlane.I : ℍ) : ℂ) = I := rfl
      exact ⟨m, n, by rw [hI_coe]; ring⟩
  exact
    { toFun := toFun
      invFun := invFun
      left_inv := Quotient.ind fun z ↦ by
        change invFun (markedComplexTorusMk τ (w z)) = Quotient.mk _ z
        rw [hmk_eq]
        change markedComplexTorusMk UpperHalfPlane.I (w.symm (w z)) = Quotient.mk _ z
        rw [w.symm_apply_apply, hmk_eq]
      right_inv := Quotient.ind fun u ↦ by
        change toFun (markedComplexTorusMk UpperHalfPlane.I (w.symm u)) = Quotient.mk _ u
        rw [hmk_eq]
        change markedComplexTorusMk τ (w (w.symm u)) = Quotient.mk _ u
        rw [w.apply_symm_apply, hmk_eq]
      continuous_toFun := continuous_coinduced_dom.mpr
        ((contMDiff_markedComplexTorusMk τ 0).continuous.comp w.continuous)
      continuous_invFun := continuous_coinduced_dom.mpr
        ((contMDiff_markedComplexTorusMk UpperHalfPlane.I 0).continuous.comp w.symm.continuous) }

/-- Evaluation of `markedComplexTorusHomeomorphOfShifts` on torus equivalence classes. -/
@[simp, grind =]
lemma markedComplexTorusHomeomorphOfShifts_mk {τ : ℍ} (w : ℂ ≃ₜ ℂ)
    (h1 : ∀ z : ℂ, w (z + 1) = w z + 1) (hI : ∀ z : ℂ, w (z + I) = w z + τ) (z : ℂ) :
    markedComplexTorusHomeomorphOfShifts w h1 hI (markedComplexTorusMk UpperHalfPlane.I z) =
      markedComplexTorusMk τ (w z) := by
  rw [markedComplexTorusMk_apply]; rfl

/-- Evaluation of the inverse of `markedComplexTorusHomeomorphOfShifts` on torus classes. -/
@[simp, grind =]
lemma markedComplexTorusHomeomorphOfShifts_symm_mk {τ : ℍ} (w : ℂ ≃ₜ ℂ)
    (h1 : ∀ z : ℂ, w (z + 1) = w z + 1) (hI : ∀ z : ℂ, w (z + I) = w z + τ) (u : ℂ) :
    (markedComplexTorusHomeomorphOfShifts w h1 hI).symm (markedComplexTorusMk τ u) =
      markedComplexTorusMk UpperHalfPlane.I (w.symm u) := by
  rw [markedComplexTorusMk_apply]; rfl

private lemma isNormalizedPlanarBeltramiSolution_shift_renormalized {k : ℝ} {μ : ℂ → ℂ}
    {w : ℂ ≃ₜ ℂ} (hw : IsPlanarBeltramiSolution k μ w) {c : ℂ}
    (hper : ∀ᵐ z : ℂ ∂volume, μ (z + c) = μ z) :
    let α : ℂ := w (1 + c) - w c
    let w_c : ℂ ≃ₜ ℂ :=
      (Homeomorph.addRight c).trans
        (w.trans ((Homeomorph.addRight (-w c)).trans
          (Homeomorph.mulRight₀ α⁻¹ (inv_ne_zero (sub_ne_zero.mpr (w.injective.ne
            (by intro h; exact one_ne_zero (add_right_cancel (h.trans (zero_add c).symm)))))))))
    IsNormalizedPlanarBeltramiSolution k μ w_c := by
  intro α w_c
  obtain ⟨hk, hw_qc, hw_bel⟩ := isPlanarBeltramiSolution_iff_univ.mp hw
  have hα_ne : α ≠ 0 := sub_ne_zero.mpr (w.injective.ne fun h ↦
    one_ne_zero (add_right_cancel (h.trans (zero_add c).symm)))
  have hw_c_apply : ∀ z : ℂ, w_c z = α⁻¹ * (w (z + c) - w c) := fun z ↦ by
    simp [w_c, sub_eq_add_neg, mul_comm]
  let L : ℂ →L[ℝ] ℂ := ContinuousLinearMap.mulLeftRight ℝ ℂ α⁻¹ 1
  have hL_apply : ∀ u : ℂ, L u = α⁻¹ * u := fun u ↦ by simp [L]
  have hw_c_eq : (w_c : ℂ → ℂ) = ⇑L ∘ (fun z ↦ w (z + c) - w c) := funext fun z ↦ by
    rw [Function.comp_apply, hw_c_apply, hL_apply]
  have h_fderiv : ∀ z : ℂ, DifferentiableAt ℝ w (z + c) →
      DifferentiableAt ℝ w_c z ∧ fderiv ℝ w_c z = L.comp (fderiv ℝ w (z + c)) := by
    intro z hdw
    have hd_sub : DifferentiableAt ℝ (fun u ↦ w (u + c) - w c) z :=
      ((differentiableAt_comp_add_right c).mpr hdw).sub_const (w c)
    rw [hw_c_eq]
    refine ⟨L.differentiableAt.comp z hd_sub, ?_⟩
    rw [fderiv_comp z L.differentiableAt hd_sub, L.fderiv, fderiv_sub_const, fderiv_comp_add_right]
  have h_wirt : ∀ z : ℂ, DifferentiableAt ℝ w (z + c) →
      planarWirtingerDeriv w_c z = α⁻¹ * planarWirtingerDeriv w (z + c) ∧
      planarWirtingerDerivBar w_c z = α⁻¹ * planarWirtingerDerivBar w (z + c) := by
    intro z hdw
    obtain ⟨_, hfd⟩ := h_fderiv z hdw
    exact ⟨by rw [planarWirtingerDeriv_eq_fderiv, planarWirtingerDeriv_eq_fderiv, hfd];
                simp only [ContinuousLinearMap.comp_apply, hL_apply]; ring,
           by rw [planarWirtingerDerivBar_eq_fderiv, planarWirtingerDerivBar_eq_fderiv, hfd];
                simp only [ContinuousLinearMap.comp_apply, hL_apply]; ring⟩
  have hmp : MeasurePreserving (fun z : ℂ ↦ z + c) volume volume :=
    measurePreserving_add_right volume c
  have h_ae_shift : ∀ {P : ℂ → Prop}, (∀ᵐ z ∂volume, P z) → ∀ᵐ z ∂volume, P (z + c) :=
    fun hP ↦ hmp.quasiMeasurePreserving.ae hP
  have hdf_ae : ∀ᵐ z ∂volume, DifferentiableAt ℝ w (z + c) :=
    h_ae_shift (by simpa only [Measure.restrict_univ] using hw_qc.ae_differentiableAt)
  rw [isNormalizedPlanarBeltramiSolution_iff_map_zero_one, isPlanarBeltramiSolution_iff_univ]
  have hacl_wc : IsACLOn Set.univ w_c := by
    rw [hw_c_eq]
    have hshift : IsACLOn Set.univ (fun z : ℂ ↦ w (z + c) - w c) :=
      (isACLOn_comp_add_right hw_qc.isACLOn c).sub_const (w c)
    exact isACLOn_comp_left_contDiffOn hshift
      ((w.continuous.comp (continuous_id.add continuous_const)).sub continuous_const).continuousOn
      (Set.mapsTo_univ _ _) L.contDiff.contDiffOn isOpen_univ
  refine ⟨⟨hk, ⟨hw_qc.one_le,
    ⟨(Homeomorph.Set.univ ℂ).trans (w_c.trans (Homeomorph.Set.univ ℂ).symm), fun _ ↦ rfl⟩,
    hacl_wc, ?_, ?_, ?_, ?_⟩, ?_⟩, by rw [hw_c_apply, zero_add, sub_self, mul_zero],
    by rw [hw_c_apply]; exact inv_mul_cancel₀ hα_ne⟩
  · intro z₀ _
    obtain ⟨V, hV_nhds, hV_int⟩ := hw_qc.locallyIntegrableOn (z₀ + c) trivial
    rw [nhdsWithin_univ] at hV_nhds ⊢
    let W := (fun z ↦ z + c) ⁻¹' V
    have hcomp_int : IntegrableOn (fun z ↦ ‖L‖ ^ 2 * ‖fderiv ℝ w (z + c)‖ ^ 2) W volume :=
      ((hmp.integrableOn_comp_preimage (Homeomorph.addRight c).measurableEmbedding).mpr
        hV_int).const_mul (‖L‖ ^ 2)
    refine ⟨W, (continuous_id.add continuous_const).continuousAt.preimage_mem_nhds hV_nhds,
      Integrable.mono hcomp_int
        (((measurable_fderiv ℝ w_c).norm.pow_const 2).aestronglyMeasurable.restrict) ?_⟩
    filter_upwards [ae_restrict_of_ae hdf_ae] with z hdz
    change ‖‖fderiv ℝ w_c z‖ ^ 2‖ ≤ ‖‖L‖ ^ 2 * ‖fderiv ℝ w (z + c)‖ ^ 2‖
    rw [(h_fderiv z hdz).2, Real.norm_of_nonneg (sq_nonneg _),
      Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)), ← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (ContinuousLinearMap.opNorm_comp_le _ _) 2
  · rw [Measure.restrict_univ]
    filter_upwards [hdf_ae] with z hdz using (h_fderiv z hdz).1
  · rw [Measure.restrict_univ]
    filter_upwards [hdf_ae,
      h_ae_shift (by simpa only [Measure.restrict_univ] using hw_qc.ae_complexJacobian_pos)]
      with z hdz hJ
    obtain ⟨hw1, hw2⟩ := h_wirt z hdz
    rw [complexJacobian_apply, hw1, hw2, norm_mul, norm_mul, mul_pow, mul_pow, ← mul_sub]
    exact mul_pos (sq_pos_of_pos (norm_pos_iff.mpr (inv_ne_zero hα_ne))) hJ
  · rw [Measure.restrict_univ]
    filter_upwards [hdf_ae,
      h_ae_shift (by simpa only [Measure.restrict_univ] using
        hw_qc.ae_norm_planarWirtingerDerivBar_le)] with z hdz hle
    obtain ⟨hw1, hw2⟩ := h_wirt z hdz
    rw [hw1, hw2, norm_mul, norm_mul]
    exact (mul_le_mul_of_nonneg_left hle (norm_nonneg _)).trans_eq (by ring)
  · filter_upwards [hdf_ae, h_ae_shift hw_bel, hper] with z hdz hbel hp
    obtain ⟨hw1, hw2⟩ := h_wirt z hdz
    rw [hw2, hw1, hbel, hp]
    ring

@[megatheorem_corollary]
private lemma shift_eq_add_of_periodic_beltrami
    {k : ℝ} {μ : ℂ → ℂ} (hμ : IsGlobalBeltramiCoeff k μ) {Φ : OnePoint ℂ ≃ₜ OnePoint ℂ}
    (hΦ : IsNormalizedSphericalBeltramiSolution k μ Φ) {c : ℂ} (hc_ne : c ≠ 0)
    (hper : ∀ᵐ z : ℂ ∂volume, μ (z + c) = μ z) :
    ∀ z : ℂ, planarRestriction Φ (z + c) = planarRestriction Φ z + planarRestriction Φ c := by
  let w : ℂ ≃ₜ ℂ := planarHomeomorphOfFixInfty Φ hΦ.map_infty
  have hw_norm : IsNormalizedPlanarBeltramiSolution k μ w := by
    rw [isNormalizedPlanarBeltramiSolution_iff,
      onePointHomeomorph_planarHomeomorphOfFixInfty Φ hΦ.map_infty]
    exact hΦ
  have hw_sol : IsPlanarBeltramiSolution k μ w :=
    (isNormalizedPlanarBeltramiSolution_iff_map_zero_one.mp hw_norm).1
  let α : ℂ := w (1 + c) - w c
  have hα_ne : α ≠ 0 := sub_ne_zero.mpr (w.injective.ne fun h ↦
    one_ne_zero (add_right_cancel (h.trans (zero_add c).symm)))
  let w_c : ℂ ≃ₜ ℂ :=
    (Homeomorph.addRight c).trans
      (w.trans ((Homeomorph.addRight (-w c)).trans
        (Homeomorph.mulRight₀ α⁻¹ (inv_ne_zero hα_ne))))
  have hw_uniq := (existsUnique_isNormalizedPlanarBeltramiSolution hμ).unique
    (isNormalizedPlanarBeltramiSolution_shift_renormalized hw_sol hper) hw_norm
  have h_aff : ∀ z : ℂ, w (z + c) = α * w z + w c := fun z ↦ by
    have hz : w_c z = w z := congrArg (fun f : ℂ ≃ₜ ℂ ↦ f z) hw_uniq
    have hw_c_z : w_c z = α⁻¹ * (w (z + c) - w c) := by simp [w_c, sub_eq_add_neg, mul_comm]
    rw [hw_c_z] at hz
    have hmul : α * (α⁻¹ * (w (z + c) - w c)) = α * w z := congrArg (α * ·) hz
    rw [mul_inv_cancel_left₀ hα_ne] at hmul
    linear_combination hmul
  have hα_one : α = 1 := by
    by_contra hα1
    have h1α_ne : 1 - α ≠ 0 := sub_ne_zero.mpr (Ne.symm hα1)
    let w₀ : ℂ := w c / (1 - α)
    let z₀ : ℂ := w.symm w₀
    have hw_step : w (z₀ + c) = w z₀ := by
      rw [h_aff z₀, w.apply_symm_apply w₀]; dsimp [w₀]; field_simp [h1α_ne]; ring
    exact hc_ne (add_left_cancel ((w.injective hw_step).trans (add_zero z₀).symm))
  intro z
  change w (z + c) = w z + w c
  rw [h_aff z, hα_one, one_mul]

private lemma shift_im_ne_zero (w : ℂ ≃ₜ ℂ) (τ : ℂ)
    (h1 : ∀ z : ℂ, w (z + 1) = w z + 1) (hI : ∀ z : ℂ, w (z + I) = w z + τ) :
    τ.im ≠ 0 := by
  intro hτ_im
  have hτ_real : τ = (τ.re : ℂ) := Complex.ext rfl hτ_im
  let K : Set ℂ := (fun t : ℝ ↦ w 0 + (t : ℂ)) '' Set.Icc (0 : ℝ) 1
  have hK_comp : IsCompact (w.symm '' K) :=
    (isCompact_Icc.image (continuous_const.add continuous_ofReal)).image w.symm.continuous
  obtain ⟨R, hR⟩ := Metric.isBounded_iff_subset_closedBall (0 : ℂ) |>.mp hK_comp.isBounded
  obtain ⟨N, hN⟩ := exists_nat_gt (max R 0)
  let m : ℤ := -⌊(N : ℝ) * τ.re⌋
  let z_N : ℂ := (m : ℂ) + ((N : ℤ) : ℂ) * I
  let t : ℝ := Int.fract ((N : ℝ) * τ.re)
  have ht_mem : t ∈ Set.Icc (0 : ℝ) 1 := ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
  have hw_N : w z_N = w 0 + (t : ℂ) := by
    have hl := latticeShift_eq_add h1 hI 0 m (N : ℤ)
    rw [zero_add, hτ_real] at hl
    rw [show z_N = (m : ℂ) + ((N : ℤ) : ℂ) * I from rfl, hl]
    have ht_eq : (t : ℂ) = ((N : ℝ) : ℂ) * (τ.re : ℂ) - ((⌊(N : ℝ) * τ.re⌋ : ℤ) : ℂ) := by
      change ((Int.fract ((N : ℝ) * τ.re) : ℝ) : ℂ) = _
      rw [Int.fract, ofReal_sub, ofReal_mul, ofReal_intCast]
    have hm_eq : (m : ℂ) = -((⌊(N : ℝ) * τ.re⌋ : ℤ) : ℂ) := Int.cast_neg _
    have hN_eq : (((N : ℤ) : ℂ) : ℂ) = ((N : ℝ) : ℂ) := by norm_cast
    rw [ht_eq, hm_eq, hN_eq]; ring
  have hz_le : ‖z_N‖ ≤ R :=
    mem_closedBall_zero_iff.mp (hR ⟨w z_N, ⟨t, ht_mem, hw_N.symm⟩, w.symm_apply_apply z_N⟩)
  have hz_im : z_N.im = (N : ℝ) := by dsimp [z_N]; simp
  have hN_le : (N : ℝ) ≤ ‖z_N‖ :=
    (hz_im.symm.le.trans (le_abs_self _)).trans (Complex.abs_im_le_norm z_N)
  linarith [le_max_left R 0]

/-- If `μ` is a global `k`-Beltrami coefficient periodic under `1` and `I` almost everywhere, then
every `(0, 1, ∞)`-normalized spherical `k`-Beltrami solution `Φ` for `μ` satisfies
`planarRestriction Φ (z + 1) = planarRestriction Φ z + 1`,
`planarRestriction Φ (z + I) = planarRestriction Φ z + planarRestriction Φ I`, and
`0 < (planarRestriction Φ I).im`. -/
@[megatheorem_corollary]
theorem planarRestriction_add_one_and_I_of_periodic
    {k : ℝ} {μ : ℂ → ℂ} (hμ : IsGlobalBeltramiCoeff k μ)
    (hper1 : ∀ᵐ z : ℂ ∂volume, μ (z + 1) = μ z)
    (hperI : ∀ᵐ z : ℂ ∂volume, μ (z + I) = μ z)
    {Φ : OnePoint ℂ ≃ₜ OnePoint ℂ} (hΦ : IsNormalizedSphericalBeltramiSolution k μ Φ) :
    (∀ z : ℂ, planarRestriction Φ (z + 1) = planarRestriction Φ z + 1) ∧
    (∀ z : ℂ, planarRestriction Φ (z + I) = planarRestriction Φ z + planarRestriction Φ I) ∧
    0 < (planarRestriction Φ I).im := by
  have hshift1_raw := shift_eq_add_of_periodic_beltrami hμ hΦ one_ne_zero hper1
  have hshift1 : ∀ z : ℂ, planarRestriction Φ (z + 1) = planarRestriction Φ z + 1 := fun z ↦ by
    rw [hshift1_raw z, hΦ.planarRestriction_one]
  have hshiftI := shift_eq_add_of_periodic_beltrami hμ hΦ I_ne_zero hperI
  refine ⟨hshift1, hshiftI, ?_⟩
  classical
  have hex : ∀ t : ℝ, ∃ Ψ : OnePoint ℂ ≃ₜ OnePoint ℂ,
      t ∈ Set.Icc (0 : ℝ) 1 → IsNormalizedSphericalBeltramiSolution k (t • μ) Ψ := fun t ↦ by
    by_cases ht : t ∈ Set.Icc (0 : ℝ) 1
    · obtain ⟨Ψ, hΨ, _⟩ := ahlforsBersMorrey_measurableRiemann_exists
        (hμ.smul_real ((abs_of_nonneg ht.1).trans_le ht.2))
      exact ⟨Ψ, fun _ ↦ hΨ⟩
    · exact ⟨Homeomorph.refl (OnePoint ℂ), fun h ↦ (ht h).elim⟩
  choose Ψ hΨ using hex
  obtain ⟨C_I, hC_I_pos, hC_I_lip⟩ :=
    ahlforsBers_beltrami_compact_lipschitz hμ.isBeltramiCoeff isCompact_singleton (K := {I})
  let g : ℝ → ℝ := fun t ↦ (planarRestriction (Ψ t) I).im
  have hg_cont : ContinuousOn g (Set.Icc (0 : ℝ) 1) := by
    refine continuous_im.comp_continuousOn ?_
    rw [Metric.continuousOn_iff]
    intro t₀ ht₀ ε hε
    refine ⟨ε / (2 * C_I), div_pos hε (by linarith), fun t ht hdist ↦ ?_⟩
    have ht₀_glob : IsGlobalBeltramiCoeff k (t₀ • μ) :=
      hμ.smul_real ((abs_of_nonneg ht₀.1).trans_le ht₀.2)
    have ht_glob : IsGlobalBeltramiCoeff k (t • μ) :=
      hμ.smul_real ((abs_of_nonneg ht.1).trans_le ht.2)
    have hnorm_diff : eLpNorm (t • μ - t₀ • μ) ⊤ volume ≤ ENNReal.ofReal |t - t₀| := by
      rw [eLpNorm_exponent_top (ht_glob.aestronglyMeasurable.sub ht₀_glob.aestronglyMeasurable)]
      refine eLpNormEssSup_le_of_ae_bound ?_
      filter_upwards [hμ.ae_norm_le] with z hz
      have hsub : (t • μ - t₀ • μ) z = (t - t₀) • μ z := by simp [sub_smul]
      rw [hsub, norm_smul, Real.norm_eq_abs]
      exact (mul_le_mul_of_nonneg_left (hz.trans hμ.isBeltramiCoeff.lt_one.le)
        (abs_nonneg _)).trans_eq (mul_one _)
    have hbound := hC_I_lip (t • μ) (t₀ • μ) (Ψ t) (Ψ t₀) |t - t₀| (abs_nonneg _)
      ht_glob ht₀_glob (hΨ t ht) (hΨ t₀ ht₀) hnorm_diff I rfl
    rw [Real.dist_eq] at hdist
    rw [dist_eq_norm]
    calc ‖planarRestriction (Ψ t) I - planarRestriction (Ψ t₀) I‖
        ≤ C_I * |t - t₀| := hbound
      _ < C_I * (ε / (2 * C_I)) := mul_lt_mul_of_pos_left hdist hC_I_pos
      _ = ε / 2 := by field_simp [hC_I_pos.ne']
      _ < ε := half_lt_self hε
  have hg_ne : ∀ t ∈ Set.Icc (0 : ℝ) 1, g t ≠ 0 := by
    intro t ht
    have ht_glob : IsGlobalBeltramiCoeff k (t • μ) :=
      hμ.smul_real ((abs_of_nonneg ht.1).trans_le ht.2)
    have ht_per1 : ∀ᵐ z : ℂ ∂volume, (t • μ) (z + 1) = (t • μ) z := by
      filter_upwards [hper1] with z hz using congrArg (t • ·) hz
    have ht_perI : ∀ᵐ z : ℂ ∂volume, (t • μ) (z + I) = (t • μ) z := by
      filter_upwards [hperI] with z hz using congrArg (t • ·) hz
    have hs1 : ∀ z : ℂ, planarRestriction (Ψ t) (z + 1) = planarRestriction (Ψ t) z + 1 :=
      fun z ↦ by
        rw [shift_eq_add_of_periodic_beltrami ht_glob (hΨ t ht) one_ne_zero ht_per1 z,
          (hΨ t ht).planarRestriction_one]
    have hsI := shift_eq_add_of_periodic_beltrami ht_glob (hΨ t ht) I_ne_zero ht_perI
    exact shift_im_ne_zero (planarHomeomorphOfFixInfty (Ψ t) (hΨ t ht).map_infty)
      (planarRestriction (Ψ t) I) hs1 hsI
  have hΨ0 : Ψ 0 = Homeomorph.refl (OnePoint ℂ) := by
    have h0_sol : IsNormalizedSphericalBeltramiSolution k 0 (Ψ 0) :=
      zero_smul ℝ μ ▸ hΨ 0 ⟨le_rfl, zero_le_one⟩
    exact (ahlforsBersMorrey_measurableRiemann_unique isGlobalBeltramiCoeff_zero
      isSphericalBeltramiSolution_refl h0_sol).symm
  have hΨ1 : Ψ 1 = Φ := by
    have h1_sol : IsNormalizedSphericalBeltramiSolution k μ (Ψ 1) :=
      one_smul ℝ μ ▸ hΨ 1 ⟨zero_le_one, le_rfl⟩
    exact ahlforsBersMorrey_measurableRiemann_unique hμ h1_sol hΦ
  have hg0 : g 0 = 1 := by dsimp [g]; rw [hΨ0, planarRestriction_refl, I_im]
  have hg1_eq : g 1 = (planarRestriction Φ I).im := by dsimp [g]; rw [hΨ1]
  rw [← hg1_eq]
  rcases lt_trichotomy (g 1) 0 with hlt | heq | hgt
  · obtain ⟨t, ht, hgt0⟩ := intermediate_value_Icc' zero_le_one hg_cont ⟨hlt.le, hg0 ▸ zero_le_one⟩
    exact (hg_ne t ht hgt0).elim
  · exact (hg_ne 1 ⟨zero_le_one, le_rfl⟩ heq).elim
  · exact hgt

/-- Every `(ℤ + i ℤ)`-periodic global `k`-Beltrami coefficient `μ` induces a marked complex torus
homeomorphism `MarkedComplexTorus UpperHalfPlane.I ≃ₜ MarkedComplexTorus τ`. -/
@[megatheorem_corollary]
noncomputable def markedComplexTorusHomeomorphOfPeriodicBeltrami
    {k : ℝ} {μ : ℂ → ℂ} (hμ : IsGlobalBeltramiCoeff k μ)
    (hper1 : ∀ᵐ z : ℂ ∂volume, μ (z + 1) = μ z)
    (hperI : ∀ᵐ z : ℂ ∂volume, μ (z + I) = μ z)
    {Φ : OnePoint ℂ ≃ₜ OnePoint ℂ} (hΦ : IsNormalizedSphericalBeltramiSolution k μ Φ) :
    MarkedComplexTorus UpperHalfPlane.I ≃ₜ
      MarkedComplexTorus ⟨planarRestriction Φ I,
        (planarRestriction_add_one_and_I_of_periodic hμ hper1 hperI hΦ).2.2⟩ :=
  let hper := planarRestriction_add_one_and_I_of_periodic hμ hper1 hperI hΦ
  markedComplexTorusHomeomorphOfShifts (planarHomeomorphOfFixInfty Φ hΦ.map_infty) hper.1 hper.2.1

/-- Every `(ℤ + i ℤ)`-periodic (a.e.) global `k`-Beltrami coefficient `μ` admits a
`(0, 1, ∞)`-normalized spherical `k`-Beltrami solution `Φ` and a torus modulus `τ ∈ ℍ` with
`(τ : ℂ) = planarRestriction Φ I` together with a marked complex torus homeomorphism
`MarkedComplexTorus UpperHalfPlane.I ≃ₜ MarkedComplexTorus τ`. -/
@[megatheorem_corollary]
theorem exists_markedComplexTorusHomeomorph_of_periodicBeltrami
    {k : ℝ} {μ : ℂ → ℂ} (hμ : IsGlobalBeltramiCoeff k μ)
    (hper1 : ∀ᵐ z : ℂ ∂volume, μ (z + 1) = μ z)
    (hperI : ∀ᵐ z : ℂ ∂volume, μ (z + I) = μ z) :
    ∃ (Φ : OnePoint ℂ ≃ₜ OnePoint ℂ) (τ : ℍ),
      IsNormalizedSphericalBeltramiSolution k μ Φ ∧
      (τ : ℂ) = planarRestriction Φ I ∧
      Nonempty (MarkedComplexTorus UpperHalfPlane.I ≃ₜ MarkedComplexTorus τ) := by
  obtain ⟨Φ, hΦ, _⟩ := ahlforsBersMorrey_measurableRiemann_exists hμ
  exact ⟨Φ, ⟨planarRestriction Φ I,
    (planarRestriction_add_one_and_I_of_periodic hμ hper1 hperI hΦ).2.2⟩, hΦ, rfl,
    ⟨markedComplexTorusHomeomorphOfPeriodicBeltrami hμ hper1 hperI hΦ⟩⟩

/-- Joint parameter continuity of planar restrictions `(x, z) ↦ planarRestriction (Φ x) z` on
`X × ℂ` for any `L^∞`-continuous family `x ↦ μ x` of global `k`-Beltrami coefficients over `X`. -/
theorem continuous_uncurry_planarRestriction_of_beltramiFamily
    {X : Type*} [TopologicalSpace X] {k : ℝ}
    {μ : X → ℂ → ℂ} {Φ : X → OnePoint ℂ ≃ₜ OnePoint ℂ}
    (hμ : ∀ x : X, IsGlobalBeltramiCoeff k (μ x))
    (hΦ : ∀ x : X, IsNormalizedSphericalBeltramiSolution k (μ x) (Φ x))
    (hcts : ∀ x₀ : X, ∀ ε > 0, ∀ᶠ x in 𝓝 x₀,
      eLpNorm (μ x - μ x₀) ⊤ volume ≤ ENNReal.ofReal ε) :
    Continuous (fun xz : X × ℂ ↦ planarRestriction (Φ xz.1) xz.2) := by
  rw [continuous_iff_continuousAt]
  rintro ⟨x₀, z₀⟩
  rw [Metric.continuousAt_iff']
  intro ε hε
  rw [nhds_prod_eq]
  obtain ⟨C_K, hC_K_pos, hC_K_lip⟩ := ahlforsBers_beltrami_compact_lipschitz
    (hμ x₀).isBeltramiCoeff (isCompact_closedBall z₀ 1)
  have hδ : 0 < ε / (4 * C_K) := div_pos hε (by linarith)
  have hx_ev := hcts x₀ (ε / (4 * C_K)) hδ
  have hz_cont : Continuous (planarRestriction (Φ x₀)) :=
    (planarHomeomorphOfFixInfty (Φ x₀) (hΦ x₀).map_infty).continuous
  have hz_ev : ∀ᶠ z in 𝓝 z₀,
      z ∈ Metric.closedBall z₀ 1 ∧
        ‖planarRestriction (Φ x₀) z - planarRestriction (Φ x₀) z₀‖ < ε / 2 := by
    filter_upwards [Metric.closedBall_mem_nhds z₀ one_pos,
      hz_cont.continuousAt.eventually (Metric.ball_mem_nhds _ (half_pos hε))] with z hz_cb hz_b
    exact ⟨hz_cb, by simpa [dist_eq_norm] using hz_b⟩
  filter_upwards [Filter.prod_mem_prod hx_ev hz_ev] with ⟨x, z⟩ ⟨hx, hz_cb, hz_lt⟩
  have hlip := hC_K_lip (μ x) (μ x₀) (Φ x) (Φ x₀) (ε / (4 * C_K)) hδ.le
    (hμ x) (hμ x₀) (hΦ x) (hΦ x₀) hx z hz_cb
  have hmul : C_K * (ε / (4 * C_K)) = ε / 4 := by field_simp [hC_K_pos.ne']
  have htri := norm_sub_le_norm_sub_add_norm_sub (planarRestriction (Φ x) z)
    (planarRestriction (Φ x₀) z) (planarRestriction (Φ x₀) z₀)
  rw [dist_eq_norm]
  linarith

/-- Continuity in `ℍ` of the torus modulus `x ↦ planarRestriction (Φ x) I` for any
`L^∞`-continuous family `x ↦ μ x` of `(ℤ + i ℤ)`-periodic (a.e.) global `k`-Beltrami coefficients
over a topological space `X`. -/
@[megatheorem_corollary]
theorem continuous_period_of_doublyPeriodic_beltramiFamily
    {X : Type*} [TopologicalSpace X] {k : ℝ}
    {μ : X → ℂ → ℂ} {Φ : X → OnePoint ℂ ≃ₜ OnePoint ℂ}
    (hμ : ∀ x : X, IsGlobalBeltramiCoeff k (μ x))
    (hper1 : ∀ x : X, ∀ᵐ z : ℂ ∂volume, μ x (z + 1) = μ x z)
    (hperI : ∀ x : X, ∀ᵐ z : ℂ ∂volume, μ x (z + I) = μ x z)
    (hΦ : ∀ x : X, IsNormalizedSphericalBeltramiSolution k (μ x) (Φ x))
    (hcts : ∀ x₀ : X, ∀ ε > 0, ∀ᶠ x in 𝓝 x₀,
      eLpNorm (μ x - μ x₀) ⊤ volume ≤ ENNReal.ofReal ε) :
    Continuous (fun x : X ↦ (⟨planarRestriction (Φ x) I,
      (planarRestriction_add_one_and_I_of_periodic (hμ x) (hper1 x) (hperI x)
        (hΦ x)).2.2⟩ : ℍ)) := by
  rw [UpperHalfPlane.isOpenEmbedding_coe.isEmbedding.continuous_iff]
  exact (continuous_uncurry_planarRestriction_of_beltramiFamily hμ hΦ hcts).comp
    (continuous_id.prodMk continuous_const)

/-- Under standard Lean axioms, joint continuity on `X × OnePoint ℂ` of a family `Φ : X → OnePoint
ℂ → OnePoint ℂ`
of continuous sphere maps satisfying locally uniform `sphericalChordalDist` convergence in the
parameter `x`. -/
theorem continuous_uncurry_sphere_of_chordalDist_bound
    {X : Type*} [TopologicalSpace X] {Φ : X → OnePoint ℂ → OnePoint ℂ}
    (hΦ_cont : ∀ x : X, Continuous (Φ x))
    (hchord : ∀ x₀ : X, ∀ ε > 0,
      ∀ᶠ x in 𝓝 x₀, ∀ p : OnePoint ℂ, sphericalChordalDist (Φ x p) (Φ x₀ p) < ε) :
    Continuous (fun xp : X × OnePoint ℂ ↦ Φ xp.1 xp.2) := by
  rw [OnePoint.homeomorphSphere.isInducing.continuous_iff, continuous_iff_continuousAt]
  rintro ⟨x₀, p₀⟩
  rw [Metric.continuousAt_iff']
  intro ε hε
  rw [nhds_prod_eq]
  have hx_ev := hchord x₀ (ε / 2) (half_pos hε)
  have hp_cont : Continuous (fun p : OnePoint ℂ ↦
      dist (OnePoint.homeomorphSphere (Φ x₀ p)) (OnePoint.homeomorphSphere (Φ x₀ p₀))) :=
    (OnePoint.homeomorphSphere.continuous.comp (hΦ_cont x₀)).dist continuous_const
  have hp_ev : ∀ᶠ p in 𝓝 p₀,
      dist (OnePoint.homeomorphSphere (Φ x₀ p))
        (OnePoint.homeomorphSphere (Φ x₀ p₀)) < ε / 2 := by
    have h0 : dist (OnePoint.homeomorphSphere (Φ x₀ p₀))
        (OnePoint.homeomorphSphere (Φ x₀ p₀)) = 0 := dist_self _
    exact hp_cont.continuousAt.eventually (h0 ▸ Iio_mem_nhds (half_pos hε))
  filter_upwards [Filter.prod_mem_prod hx_ev hp_ev] with ⟨x, p⟩ ⟨hx, hp⟩
  have htri : dist (OnePoint.homeomorphSphere (Φ x p)) (OnePoint.homeomorphSphere (Φ x₀ p₀)) ≤
      sphericalChordalDist (Φ x p) (Φ x₀ p) +
        dist (OnePoint.homeomorphSphere (Φ x₀ p)) (OnePoint.homeomorphSphere (Φ x₀ p₀)) :=
    dist_triangle _ _ _
  have hx' : sphericalChordalDist (Φ x p) (Φ x₀ p) < ε / 2 := hx p
  have hp' : dist (OnePoint.homeomorphSphere (Φ x₀ p))
      (OnePoint.homeomorphSphere (Φ x₀ p₀)) < ε / 2 := hp
  change dist (OnePoint.homeomorphSphere (Φ x p)) (OnePoint.homeomorphSphere (Φ x₀ p₀)) < ε
  linarith

/-- Joint parameter continuity of spherical solutions `(x, p) ↦ Φ x p` on `X × OnePoint ℂ` for any
`L^∞`-continuous family `x ↦ μ x` of global `k`-Beltrami coefficients over `X`. -/
theorem continuous_uncurry_spherical_of_beltramiFamily
    {X : Type*} [TopologicalSpace X] {k : ℝ}
    {μ : X → ℂ → ℂ} {Φ : X → OnePoint ℂ ≃ₜ OnePoint ℂ}
    (hμ : ∀ x : X, IsGlobalBeltramiCoeff k (μ x))
    (hΦ : ∀ x : X, IsNormalizedSphericalBeltramiSolution k (μ x) (Φ x))
    (hcts : ∀ x₀ : X, ∀ ε > 0, ∀ᶠ x in 𝓝 x₀,
      eLpNorm (μ x - μ x₀) ⊤ volume ≤ ENNReal.ofReal ε) :
    Continuous (fun xp : X × OnePoint ℂ ↦ Φ xp.1 xp.2) := by
  by_cases hX : Nonempty X
  · obtain ⟨x_base⟩ := hX
    obtain ⟨C_sph, hC_pos, hC_lip⟩ :=
      ahlforsBers_beltrami_spherical_lipschitz (hμ x_base).isBeltramiCoeff
    refine continuous_uncurry_sphere_of_chordalDist_bound (fun x ↦ (Φ x).continuous)
      fun x₀ ε hε ↦ ?_
    have hδ : 0 < ε / (2 * C_sph) := div_pos hε (by linarith)
    filter_upwards [hcts x₀ (ε / (2 * C_sph)) hδ] with x hx p
    calc sphericalChordalDist (Φ x p) (Φ x₀ p)
        ≤ C_sph * (ε / (2 * C_sph)) :=
          hC_lip (μ x) (μ x₀) (Φ x) (Φ x₀) _ hδ.le (hμ x) (hμ x₀) (hΦ x) (hΦ x₀) hx p
      _ = ε / 2 := by field_simp [hC_pos.ne']
      _ < ε := half_lt_self hε
  · have : IsEmpty X := not_nonempty_iff.mp hX
    exact continuous_of_discreteTopology

/-- Continuity on `X × OnePoint ℂ` of the fiberwise spherical Beltrami skew-product
`(x, p) ↦ (x, Φ x p)` for any `L^∞`-continuous family `x ↦ μ x` of global `k`-Beltrami
coefficients over an arbitrary topological space `X`. -/
theorem continuous_prod_sphere_of_beltramiFamily
    {X : Type*} [TopologicalSpace X] {k : ℝ}
    {μ : X → ℂ → ℂ} {Φ : X → OnePoint ℂ ≃ₜ OnePoint ℂ}
    (hμ : ∀ x : X, IsGlobalBeltramiCoeff k (μ x))
    (hΦ : ∀ x : X, IsNormalizedSphericalBeltramiSolution k (μ x) (Φ x))
    (hcts : ∀ x₀ : X, ∀ ε > 0, ∀ᶠ x in 𝓝 x₀,
      eLpNorm (μ x - μ x₀) ⊤ volume ≤ ENNReal.ofReal ε) :
    Continuous (fun xp : X × OnePoint ℂ ↦ (xp.1, Φ xp.1 xp.2)) :=
  continuous_fst.prodMk (continuous_uncurry_spherical_of_beltramiFamily hμ hΦ hcts)

/-- Bundled product homeomorphism `(x, p) ↦ (x, Φ x p)` of `X × OnePoint ℂ` induced by an
`L^∞`-continuous family `x ↦ μ x` of global `k`-Beltrami coefficients over a compact Hausdorff
parameter space `X`. -/
noncomputable def prodOnePointHomeomorphOfBeltramiFamily
    {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X] {k : ℝ}
    {μ : X → ℂ → ℂ} {Φ : X → OnePoint ℂ ≃ₜ OnePoint ℂ}
    (hμ : ∀ x : X, IsGlobalBeltramiCoeff k (μ x))
    (hΦ : ∀ x : X, IsNormalizedSphericalBeltramiSolution k (μ x) (Φ x))
    (hcts : ∀ x₀ : X, ∀ ε > 0, ∀ᶠ x in 𝓝 x₀,
      eLpNorm (μ x - μ x₀) ⊤ volume ≤ ENNReal.ofReal ε) :
    (X × OnePoint ℂ) ≃ₜ (X × OnePoint ℂ) :=
  let e : (X × OnePoint ℂ) ≃ (X × OnePoint ℂ) :=
    { toFun := fun xp ↦ (xp.1, Φ xp.1 xp.2)
      invFun := fun xp ↦ (xp.1, (Φ xp.1).symm xp.2)
      left_inv := fun ⟨x, p⟩ ↦ Prod.ext rfl ((Φ x).symm_apply_apply p)
      right_inv := fun ⟨x, p⟩ ↦ Prod.ext rfl ((Φ x).apply_symm_apply p) }
  Continuous.homeoOfEquivCompactToT2 (f := e)
    (continuous_prod_sphere_of_beltramiFamily hμ hΦ hcts)

/-- Evaluation of `prodOnePointHomeomorphOfBeltramiFamily` on `(x, p) ∈ X × OnePoint ℂ`. -/
@[simp]
lemma prodOnePointHomeomorphOfBeltramiFamily_apply
    {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X] {k : ℝ}
    {μ : X → ℂ → ℂ} {Φ : X → OnePoint ℂ ≃ₜ OnePoint ℂ}
    (hμ : ∀ x : X, IsGlobalBeltramiCoeff k (μ x))
    (hΦ : ∀ x : X, IsNormalizedSphericalBeltramiSolution k (μ x) (Φ x))
    (hcts : ∀ x₀ : X, ∀ ε > 0, ∀ᶠ x in 𝓝 x₀,
      eLpNorm (μ x - μ x₀) ⊤ volume ≤ ENNReal.ofReal ε)
    (xp : X × OnePoint ℂ) :
    prodOnePointHomeomorphOfBeltramiFamily hμ hΦ hcts xp = (xp.1, Φ xp.1 xp.2) := rfl

/-- Evaluation of the inverse of `prodOnePointHomeomorphOfBeltramiFamily` on
`(x, p) ∈ X × OnePoint ℂ`. -/
@[simp]
lemma prodOnePointHomeomorphOfBeltramiFamily_symm_apply
    {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X] {k : ℝ}
    {μ : X → ℂ → ℂ} {Φ : X → OnePoint ℂ ≃ₜ OnePoint ℂ}
    (hμ : ∀ x : X, IsGlobalBeltramiCoeff k (μ x))
    (hΦ : ∀ x : X, IsNormalizedSphericalBeltramiSolution k (μ x) (Φ x))
    (hcts : ∀ x₀ : X, ∀ ε > 0, ∀ᶠ x in 𝓝 x₀,
      eLpNorm (μ x - μ x₀) ⊤ volume ≤ ENNReal.ofReal ε)
    (xp : X × OnePoint ℂ) :
    (prodOnePointHomeomorphOfBeltramiFamily hμ hΦ hcts).symm xp =
      (xp.1, (Φ xp.1).symm xp.2) := rfl

end DoublyPeriodicTorusDescentAndBundleHomeomorphisms

end Complex
