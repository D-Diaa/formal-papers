module

public import PaperLib.AlgebraicGeometry.ArithmeticOkounkovFujita.LatticeVolumeLimit

import PaperLib.AlgebraicGeometry.ArithmeticOkounkovFujita.OkounkovLatticeAsymptotics
import Mathlib.Analysis.Convex.Measure
import Mathlib.Analysis.Convex.Topology
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.MeasureTheory.Measure.Lebesgue.BrunnMinkowski.Basic

/-!
# Arithmetic Brunn–Minkowski Inequality and Arithmetic Fujita Approximation

Building on `LatticeVolumeLimit`, this module proves (under standard Lean axioms) the arithmetic
Brunn–Minkowski inequality and arithmetic Fujita approximation theorem for a
`NormFilteredGradedAlgebra K A`:

## Main declarations

* `prodEuclideanEquiv`, `volume_preserving_prodEuclideanEquiv`: measure-preserving isomorphism
  `((Fin d → ℝ) × ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin (d + 1))`.
* `NormFilteredGradedAlgebra.posHypo`, `NormFilteredGradedAlgebra.closedHypoInt`,
  `NormFilteredGradedAlgebra.volume_real_posHypo_eq_integral`: arithmetic hypographs and their
  volume formulas equal to `∫ x in L.okounkovBody v, max (L.concaveTransformReal v x) 0`,
  with `posHypo_nonempty_of_arakelovVol_pos`.
* `NormFilteredGradedAlgebra.ProductCompatible`,
  `NormFilteredGradedAlgebra.arakelovVol_rpow_add_le`,
  `NormFilteredGradedAlgebra.normalizedArakelovVol_rpow_add_le`,
  `NormFilteredGradedAlgebra.arakelovVol_rpow_add_le_of_nonempty_zeroSlice`: product
  compatibility, superadditivity of hypographs, and arithmetic Brunn–Minkowski inequalities.
* `NormFilteredGradedAlgebra.subalgebraGeneratedBy`,
  `NormFilteredGradedAlgebra.subalgebraGeneratedBy_arakelovVol_le`,
  `NormFilteredGradedAlgebra.exists_finitelyGenerated_subalgebra_arakelovVol_sub_lt`,
  `NormFilteredGradedAlgebra.exists_finitelyGenerated_subalgebra_normalizedArakelovVol_sub_lt`:
  finitely generated threshold-small subalgebras and arithmetic Fujita approximation.
-/

namespace AlgebraicGeometry.ArithmeticOkounkovFujita

open Filter MeasureTheory Module NumberField Pointwise Set
open scoped ENNReal TensorProduct Topology

public section

/-! ### Measure-Preserving Linear Equivalence to `EuclideanSpace` -/

private noncomputable def prodEuclideanMeasurableEquiv (d : ℕ) :
    ((Fin d → ℝ) × ℝ) ≃ᵐ EuclideanSpace ℝ (Fin (d + 1)) :=
  ((@MeasurableEquiv.prodComm (Fin d → ℝ) ℝ _ _).trans
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) ↦ ℝ) 0).symm).trans
    (MeasurableEquiv.toLp 2 (Fin (d + 1) → ℝ))

private lemma measurePreserving_prodEuclideanMeasurableEquiv (d : ℕ) :
    MeasurePreserving (prodEuclideanMeasurableEquiv d) volume volume := by
  have h1 : MeasurePreserving (@MeasurableEquiv.prodComm (Fin d → ℝ) ℝ _ _) volume volume := by
    rw [Measure.volume_eq_prod (Fin d → ℝ) ℝ, Measure.volume_eq_prod ℝ (Fin d → ℝ)]
    exact Measure.measurePreserving_swap
  exact ((EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin (d + 1))).symm.comp
    (volume_preserving_piFinSuccAbove (fun _ : Fin (d + 1) ↦ ℝ) 0).symm).comp h1

/-- Canonical `ℝ`-linear equivalence `((Fin d → ℝ) × ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin (d + 1))`
inserting the real height coordinate at index `0`. -/
@[expose] noncomputable def prodEuclideanEquiv (d : ℕ) :
    ((Fin d → ℝ) × ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin (d + 1)) where
  toFun p := WithLp.toLp 2 (Fin.insertNth 0 p.2 p.1)
  map_add' p q := by ext i; simp [Fin.insertNth_add]
  map_smul' r p := by
    ext i; simp only [RingHom.id_apply, Prod.smul_fst, Prod.smul_snd, PiLp.smul_apply, smul_eq_mul]
    refine Fin.succAboveCases (0 : Fin (d + 1)) ?_ ?_ i <;> simp
  invFun v := (fun j : Fin d ↦ v ((0 : Fin (d + 1)).succAbove j), v 0)
  left_inv p := by ext j <;> simp
  right_inv v := by ext i; refine Fin.succAboveCases (0 : Fin (d + 1)) ?_ ?_ i <;> simp

theorem prodEuclideanEquiv_apply (d : ℕ) (p : (Fin d → ℝ) × ℝ) :
    prodEuclideanEquiv d p = WithLp.toLp 2 (Fin.insertNth 0 p.2 p.1) := rfl

theorem prodEuclideanEquiv_symm_apply (d : ℕ) (v : EuclideanSpace ℝ (Fin (d + 1))) :
    (prodEuclideanEquiv d).symm v =
      (fun j : Fin d ↦ v ((0 : Fin (d + 1)).succAbove j), v 0) := rfl

private lemma coe_prodEuclideanEquiv (d : ℕ) :
    (⇑(prodEuclideanEquiv d) : (Fin d → ℝ) × ℝ → EuclideanSpace ℝ (Fin (d + 1))) =
      ⇑(prodEuclideanMeasurableEquiv d) := rfl

private lemma coe_prodEuclideanEquiv_symm (d : ℕ) :
    (⇑(prodEuclideanEquiv d).symm : EuclideanSpace ℝ (Fin (d + 1)) → (Fin d → ℝ) × ℝ) =
      ⇑(prodEuclideanMeasurableEquiv d).symm := rfl

theorem volume_preserving_prodEuclideanEquiv (d : ℕ) :
    MeasurePreserving (prodEuclideanEquiv d) volume volume := by
  rw [coe_prodEuclideanEquiv]; exact measurePreserving_prodEuclideanMeasurableEquiv d

theorem volume_preserving_symm_prodEuclideanEquiv (d : ℕ) :
    MeasurePreserving (prodEuclideanEquiv d).symm volume volume := by
  rw [coe_prodEuclideanEquiv_symm]; exact (measurePreserving_prodEuclideanMeasurableEquiv d).symm

theorem measurableSet_image_prodEuclideanEquiv {d : ℕ} {s : Set ((Fin d → ℝ) × ℝ)}
    (hs : MeasurableSet s) : MeasurableSet (prodEuclideanEquiv d '' s) := by
  rw [(prodEuclideanEquiv d).image_eq_preimage_symm s, coe_prodEuclideanEquiv_symm]
  exact hs.preimage (prodEuclideanMeasurableEquiv d).symm.measurable

theorem volume_image_prodEuclideanEquiv {d : ℕ} {s : Set ((Fin d → ℝ) × ℝ)}
    (hs : NullMeasurableSet s volume) : volume (prodEuclideanEquiv d '' s) = volume s := by
  rw [(prodEuclideanEquiv d).image_eq_preimage_symm s]
  exact (volume_preserving_symm_prodEuclideanEquiv d).measure_preimage hs

theorem volume_real_image_prodEuclideanEquiv {d : ℕ} {s : Set ((Fin d → ℝ) × ℝ)}
    (hs : NullMeasurableSet s volume) :
    volume.real (prodEuclideanEquiv d '' s) = volume.real s := by
  rw [measureReal_def, volume_image_prodEuclideanEquiv hs, ← measureReal_def]

namespace NormFilteredGradedAlgebra

variable {K A : Type*} [Field K] [NumberField K] [CommRing A] [Algebra K A]

/-! ### 1. Arithmetic Bigness and Hypograph Sets -/

section Hypograph

/-- Open positive-height hypograph `{ (x, t) | x ∈ int(Δ(L)), 0 < t < G_{L̄}(x) }` of the
Boucksom–Chen concave transform. -/
@[expose] def posHypo (L : NormFilteredGradedAlgebra K A) {d : ℕ}
    (v : AdmissibleFlagValuation K A d) : Set ((Fin d → ℝ) × ℝ) :=
  {p | p.1 ∈ interior (L.okounkovBody v) ∧ 0 < p.2 ∧ p.2 < L.concaveTransformReal v p.1}

theorem posHypo_def (L : NormFilteredGradedAlgebra K A) {d : ℕ}
    (v : AdmissibleFlagValuation K A d) :
    L.posHypo v =
      {p | p.1 ∈ interior (L.okounkovBody v) ∧ 0 < p.2 ∧ p.2 < L.concaveTransformReal v p.1} :=
  rfl

@[simp] theorem mem_posHypo_iff (L : NormFilteredGradedAlgebra K A) {d : ℕ}
    (v : AdmissibleFlagValuation K A d) {p : (Fin d → ℝ) × ℝ} :
    p ∈ L.posHypo v ↔
      p.1 ∈ interior (L.okounkovBody v) ∧ 0 < p.2 ∧ p.2 < L.concaveTransformReal v p.1 :=
  Iff.rfl

/-- Half-closed positive-height hypograph `{ (x, t) | x ∈ int(Δ(L)), 0 < t ≤ G_{L̄}(x) }`. -/
@[expose] def closedHypoInt (L : NormFilteredGradedAlgebra K A) {d : ℕ}
    (v : AdmissibleFlagValuation K A d) : Set ((Fin d → ℝ) × ℝ) :=
  {p | p.1 ∈ interior (L.okounkovBody v) ∧ 0 < p.2 ∧ p.2 ≤ L.concaveTransformReal v p.1}

theorem closedHypoInt_def (L : NormFilteredGradedAlgebra K A) {d : ℕ}
    (v : AdmissibleFlagValuation K A d) :
    L.closedHypoInt v =
      {p | p.1 ∈ interior (L.okounkovBody v) ∧ 0 < p.2 ∧ p.2 ≤ L.concaveTransformReal v p.1} :=
  rfl

@[simp] theorem mem_closedHypoInt_iff (L : NormFilteredGradedAlgebra K A) {d : ℕ}
    (v : AdmissibleFlagValuation K A d) {p : (Fin d → ℝ) × ℝ} :
    p ∈ L.closedHypoInt v ↔
      p.1 ∈ interior (L.okounkovBody v) ∧ 0 < p.2 ∧ p.2 ≤ L.concaveTransformReal v p.1 :=
  Iff.rfl

theorem posHypo_subset_closedHypoInt (L : NormFilteredGradedAlgebra K A) {d : ℕ}
    (v : AdmissibleFlagValuation K A d) : L.posHypo v ⊆ L.closedHypoInt v :=
  fun _ hp ↦ ⟨hp.1, hp.2.1, hp.2.2.le⟩

theorem isOpen_posHypo (L : NormFilteredGradedAlgebra K A) {d : ℕ}
    (v : AdmissibleFlagValuation K A d) (hlin : L.IsLinearlyBounded) :
    IsOpen (L.posHypo v) := by
  let U : Set ((Fin d → ℝ) × ℝ) := interior (L.okounkovBody v) ×ˢ Set.Ioi (0 : ℝ)
  let g : (Fin d → ℝ) × ℝ → ℝ := fun p ↦ L.concaveTransformReal v p.1 - p.2
  have hg_cont : ContinuousOn g U := ((L.continuousOn_concaveTransformReal_interior v hlin).comp
    continuous_fst.continuousOn fun _ hp ↦ (Set.mem_prod.mp hp).1).sub continuous_snd.continuousOn
  rw [show L.posHypo v = U ∩ g ⁻¹' Set.Ioi (0 : ℝ) by
    ext p; simp only [mem_posHypo_iff, Set.mem_inter_iff, Set.mem_prod, Set.mem_Ioi,
      Set.mem_preimage, U, g, sub_pos]; tauto]
  exact hg_cont.isOpen_inter_preimage (isOpen_interior.prod isOpen_Ioi) isOpen_Ioi

theorem measurableSet_posHypo (L : NormFilteredGradedAlgebra K A) {d : ℕ}
    (v : AdmissibleFlagValuation K A d) (hlin : L.IsLinearlyBounded) :
    MeasurableSet (L.posHypo v) := (L.isOpen_posHypo v hlin).measurableSet

theorem measurableSet_closedHypoInt (L : NormFilteredGradedAlgebra K A) {d : ℕ}
    (v : AdmissibleFlagValuation K A d) (hlin : L.IsLinearlyBounded) :
    MeasurableSet (L.closedHypoInt v) := by
  let U : Set ((Fin d → ℝ) × ℝ) := interior (L.okounkovBody v) ×ˢ Set.Ioi (0 : ℝ)
  let g : (Fin d → ℝ) × ℝ → ℝ := fun p ↦ L.concaveTransformReal v p.1 - p.2
  have hg_cont : ContinuousOn g U := ((L.continuousOn_concaveTransformReal_interior v hlin).comp
    continuous_fst.continuousOn fun _ hp ↦ (Set.mem_prod.mp hp).1).sub continuous_snd.continuousOn
  let S₀ : Set U := {x : U | 0 ≤ g x.1}
  have hS₀_closed : IsClosed S₀ := isClosed_Ici.preimage (continuousOn_iff_continuous_domRestrict.mp
    hg_cont)
  rw [show L.closedHypoInt v = Subtype.val '' S₀ by
    ext p; simp only [mem_closedHypoInt_iff, Set.mem_image, Subtype.exists, Set.mem_prod,
      Set.mem_Ioi, Set.mem_ofPred_eq, S₀, U, g, sub_nonneg]
    exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨p, ⟨h1, h2⟩, h3, rfl⟩,
      fun ⟨_, ⟨h1, h2⟩, h3, hq⟩ ↦ hq ▸ ⟨h1, h2, h3⟩⟩]
  exact (MeasurableEmbedding.subtype_coe (isOpen_interior.measurableSet.prod
    measurableSet_Ioi)).measurableSet_image.mpr hS₀_closed.measurableSet

private lemma lintegral_hypo_eq_ofReal_integral (L : NormFilteredGradedAlgebra K A) {d : ℕ}
    (v : AdmissibleFlagValuation K A d) (hlin : L.IsLinearlyBounded)
    (hbdd : L.HasBoundedBody v) :
    ∫⁻ x : Fin d → ℝ, (interior (L.okounkovBody v)).indicator
        (fun x ↦ ENNReal.ofReal (L.concaveTransformReal v x)) x =
      ENNReal.ofReal (∫ x in L.okounkovBody v, max (L.concaveTransformReal v x) 0) := by
  have hdiff_zero : volume (L.okounkovBody v \ interior (L.okounkovBody v)) = 0 := by
    have heq : frontier (L.okounkovBody v) = L.okounkovBody v \ interior (L.okounkovBody v) := by
      rw [frontier, (L.isClosed_okounkovBody v).closure_eq]
    simpa [heq] using (L.convex_okounkovBody v).addHaar_frontier (μ := volume)
  have hae : (interior (L.okounkovBody v)).indicator
      (fun x ↦ ENNReal.ofReal (L.concaveTransformReal v x)) =ᵐ[volume]
      fun x ↦ ENNReal.ofReal (max (L.concaveTransformReal v x) 0) := by
    rw [EventuallyEq, ae_iff]
    refine measure_mono_null (fun x hx ↦ ?_) hdiff_zero
    simp only [Set.mem_ofPred_eq] at hx; by_contra hnot
    simp only [Set.mem_sdiff, not_and, not_not] at hnot
    by_cases hxB : x ∈ L.okounkovBody v
    · simp only [Set.indicator_of_mem (hnot hxB)] at hx
      rcases le_total (L.concaveTransformReal v x) 0 with hle | hge
      · exact hx (by rw [max_eq_right hle, ENNReal.ofReal_zero, ENNReal.ofReal_eq_zero.mpr hle])
      · exact hx (by rw [max_eq_left hge])
    · have hxInt : x ∉ interior (L.okounkovBody v) := fun h ↦ hxB (interior_subset h)
      simp [Set.indicator_of_notMem hxInt,
        L.concaveTransformReal_eq_zero_of_notMem_okounkovBody v hxB] at hx
  rw [lintegral_congr_ae hae, L.setIntegral_okounkovBody_max_concaveTransformReal_zero_eq v]
  exact (ofReal_integral_eq_lintegral_ofReal
    (L.integrable_max_concaveTransformReal_zero v hlin hbdd)
    (Eventually.of_forall fun _ ↦ le_max_right _ 0)).symm

private lemma volume_hypo_eq_ofReal_integral (L : NormFilteredGradedAlgebra K A) {d : ℕ}
    (v : AdmissibleFlagValuation K A d) (hlin : L.IsLinearlyBounded)
    (hbdd : L.HasBoundedBody v) {S : Set ((Fin d → ℝ) × ℝ)} (hS : MeasurableSet S)
    (hfiber : ∀ x : Fin d → ℝ, volume (Prod.mk x ⁻¹' S) =
      (interior (L.okounkovBody v)).indicator
        (fun x ↦ ENNReal.ofReal (L.concaveTransformReal v x)) x) :
    volume S = ENNReal.ofReal (∫ x in L.okounkovBody v, max (L.concaveTransformReal v x) 0) := by
  rw [Measure.volume_eq_prod (Fin d → ℝ) ℝ, Measure.prod_apply hS]
  simp_rw [hfiber]; exact lintegral_hypo_eq_ofReal_integral L v hlin hbdd

theorem volume_posHypo_eq_ofReal_integral (L : NormFilteredGradedAlgebra K A) {d : ℕ}
    (v : AdmissibleFlagValuation K A d) (hlin : L.IsLinearlyBounded)
    (hbdd : L.HasBoundedBody v) :
    volume (L.posHypo v) =
      ENNReal.ofReal (∫ x in L.okounkovBody v, max (L.concaveTransformReal v x) 0) := by
  refine volume_hypo_eq_ofReal_integral L v hlin hbdd (L.measurableSet_posHypo v hlin) fun x ↦ ?_
  by_cases hx : x ∈ interior (L.okounkovBody v)
  · rw [show Prod.mk x ⁻¹' L.posHypo v = Set.Ioo 0 (L.concaveTransformReal v x) by ext; simp [hx],
      Real.volume_Ioo, sub_zero, Set.indicator_of_mem hx]
  · rw [show Prod.mk x ⁻¹' L.posHypo v = ∅ by ext; simp [hx],
      measure_empty, Set.indicator_of_notMem hx]

theorem volume_closedHypoInt_eq_ofReal_integral (L : NormFilteredGradedAlgebra K A) {d : ℕ}
    (v : AdmissibleFlagValuation K A d) (hlin : L.IsLinearlyBounded)
    (hbdd : L.HasBoundedBody v) :
    volume (L.closedHypoInt v) =
      ENNReal.ofReal (∫ x in L.okounkovBody v, max (L.concaveTransformReal v x) 0) := by
  refine volume_hypo_eq_ofReal_integral L v hlin hbdd
    (L.measurableSet_closedHypoInt v hlin) fun x ↦ ?_
  by_cases hx : x ∈ interior (L.okounkovBody v)
  · rw [show Prod.mk x ⁻¹' L.closedHypoInt v = Set.Ioc 0 (L.concaveTransformReal v x) by
        ext; simp [hx],
      Real.volume_Ioc, sub_zero, Set.indicator_of_mem hx]
  · rw [show Prod.mk x ⁻¹' L.closedHypoInt v = ∅ by ext; simp [hx],
      measure_empty, Set.indicator_of_notMem hx]

theorem volume_real_posHypo_eq_integral (L : NormFilteredGradedAlgebra K A) {d : ℕ}
    (v : AdmissibleFlagValuation K A d) (hlin : L.IsLinearlyBounded)
    (hbdd : L.HasBoundedBody v) :
    volume.real (L.posHypo v) =
      ∫ x in L.okounkovBody v, max (L.concaveTransformReal v x) 0 := by
  rw [measureReal_def, L.volume_posHypo_eq_ofReal_integral v hlin hbdd,
    ENNReal.toReal_ofReal (setIntegral_nonneg (L.isClosed_okounkovBody v).measurableSet
      fun _ _ ↦ le_max_right _ 0)]

theorem volume_real_closedHypoInt_eq_integral (L : NormFilteredGradedAlgebra K A) {d : ℕ}
    (v : AdmissibleFlagValuation K A d) (hlin : L.IsLinearlyBounded)
    (hbdd : L.HasBoundedBody v) :
    volume.real (L.closedHypoInt v) =
      ∫ x in L.okounkovBody v, max (L.concaveTransformReal v x) 0 := by
  rw [measureReal_def, L.volume_closedHypoInt_eq_ofReal_integral v hlin hbdd,
    ENNReal.toReal_ofReal (setIntegral_nonneg (L.isClosed_okounkovBody v).measurableSet
      fun _ _ ↦ le_max_right _ 0)]

theorem volume_closedHypoInt_ne_top (L : NormFilteredGradedAlgebra K A) {d : ℕ}
    (v : AdmissibleFlagValuation K A d) (hlin : L.IsLinearlyBounded)
    (hbdd : L.HasBoundedBody v) :
    volume (L.closedHypoInt v) ≠ ⊤ := by
  rw [L.volume_closedHypoInt_eq_ofReal_integral v hlin hbdd]
  exact ENNReal.ofReal_ne_top

theorem posHypo_nonempty_of_arakelovVol_pos (L : NormFilteredGradedAlgebra K A) {d : ℕ}
    (v : AdmissibleFlagValuation K A d) (hlin : L.IsLinearlyBounded)
    (hbdd : L.HasBoundedBody v)
    (hgen : AddSubgroup.closure (Prod.map id (Nat.cast : ℕ → ℤ) ''
      (v.toAlgebraValuation.seriesSemigroup L.series : Set (Lex (Fin d → ℤ) × ℕ))) = ⊤)
    (hvol : 0 < L.arakelovVol d) :
    (L.posHypo v).Nonempty := by
  rw [L.arakelovVol_eq_factorial_mul_integral v hlin hbdd hgen] at hvol
  have hcoeff_pos : 0 < (Module.finrank ℚ K : ℝ) * (Nat.factorial (d + 1) : ℝ) :=
    mul_pos (by exact_mod_cast Module.finrank_pos (R := ℚ) (M := K))
      (by exact_mod_cast Nat.factorial_pos (d + 1))
  have hint_pos : 0 < ∫ x in L.okounkovBody v, max (L.concaveTransformReal v x) 0 :=
    (mul_pos_iff_of_pos_left hcoeff_pos).mp hvol
  rw [← L.volume_real_posHypo_eq_integral v hlin hbdd] at hint_pos
  have hmeas_pos : 0 < volume (L.posHypo v) := by
    rw [measureReal_def] at hint_pos
    exact pos_iff_ne_zero.mpr fun h0 ↦ by simp [h0] at hint_pos
  exact nonempty_of_measure_ne_zero hmeas_pos.ne'

end Hypograph

/-! ### 2. Product Compatibility and Arithmetic Brunn–Minkowski Inequality -/

section ProductBrunnMinkowski

/-- Compatibility of three norm-filtered graded algebras `L₁, L₂, L₃` under degreewise section
multiplication `L₁ ⊗ L₂ → L₃`. -/
structure ProductCompatible (L₁ L₂ L₃ : NormFilteredGradedAlgebra K A) : Prop where
  /-- Degreewise multiplication of graded linear series lands in `L₃.series m`. -/
  series_mul_le : ∀ m : ℕ, L₁.series m * L₂.series m ≤ L₃.series m
  /-- Multiplication of integral sections lands in `L₃.integralSections m`. -/
  integral_mul_mem : ∀ {m : ℕ} {x : L₁.series m} {y : L₂.series m},
    x ∈ L₁.integralSections m → y ∈ L₂.integralSections m →
      (⟨x.1 * y.1, series_mul_le m (Submodule.mul_mem_mul x.2 y.2)⟩ : L₃.series m) ∈
        L₃.integralSections m
  /-- Submultiplicativity of archimedean place norms across `L₁, L₂, L₃`. -/
  placeNorm_mul_le : ∀ (m : ℕ) (w : InfinitePlace K) (x : L₁.series m) (y : L₂.series m),
    L₃.placeNorm m w ⟨x.1 * y.1, series_mul_le m (Submodule.mul_mem_mul x.2 y.2)⟩ ≤
      L₁.placeNorm m w x * L₂.placeNorm m w y

theorem productCompatible_def {L₁ L₂ L₃ : NormFilteredGradedAlgebra K A} :
    ProductCompatible L₁ L₂ L₃ ↔
      ∃ h : ∀ m : ℕ, L₁.series m * L₂.series m ≤ L₃.series m,
        (∀ {m : ℕ} {x : L₁.series m} {y : L₂.series m},
          x ∈ L₁.integralSections m → y ∈ L₂.integralSections m →
            (⟨x.1 * y.1, h m (Submodule.mul_mem_mul x.2 y.2)⟩ : L₃.series m) ∈
              L₃.integralSections m) ∧
        (∀ (m : ℕ) (w : InfinitePlace K) (x : L₁.series m) (y : L₂.series m),
          L₃.placeNorm m w ⟨x.1 * y.1, h m (Submodule.mul_mem_mul x.2 y.2)⟩ ≤
            L₁.placeNorm m w x * L₂.placeNorm m w y) :=
  ⟨fun hc ↦ ⟨hc.series_mul_le, hc.integral_mul_mem, hc.placeNorm_mul_le⟩,
    fun ⟨h, hint, hpl⟩ ↦ ⟨h, hint, hpl⟩⟩

theorem ProductCompatible.series_mul_mem {L₁ L₂ L₃ : NormFilteredGradedAlgebra K A}
    (hcomp : ProductCompatible L₁ L₂ L₃) {m : ℕ} {x y : A}
    (hx : x ∈ L₁.series m) (hy : y ∈ L₂.series m) : x * y ∈ L₃.series m :=
  hcomp.series_mul_le m (Submodule.mul_mem_mul hx hy)

theorem sectionNorm_mul_le_of_productCompatible {L₁ L₂ L₃ : NormFilteredGradedAlgebra K A}
    (hcomp : ProductCompatible L₁ L₂ L₃) (m : ℕ) (x : L₁.series m) (y : L₂.series m) :
    L₃.sectionNorm m ⟨x.1 * y.1, hcomp.series_mul_mem x.2 y.2⟩ ≤
      L₁.sectionNorm m x * L₂.sectionNorm m y := by
  rw [L₃.sectionNorm_le_iff m]; intro w
  refine (hcomp.placeNorm_mul_le m w x y).trans (mul_le_mul ?_ ?_
    (L₂.placeNorm_nonneg m w y) (L₁.sectionNorm_nonneg m x))
  · rw [L₁.sectionNorm_eq_iSup]; exact le_ciSup (Finite.bddAbove_range (L₁.placeNorm m · x)) w
  · rw [L₂.sectionNorm_eq_iSup]; exact le_ciSup (Finite.bddAbove_range (L₂.placeNorm m · y)) w

theorem slice_mul_slice_le_of_productCompatible {L₁ L₂ L₃ : NormFilteredGradedAlgebra K A}
    (hcomp : ProductCompatible L₁ L₂ L₃) (t₁ t₂ : ℝ) (m : ℕ) :
    L₁.slice t₁ m * L₂.slice t₂ m ≤ L₃.slice (t₁ + t₂) m := by
  rw [L₁.slice_def, L₂.slice_def, L₃.slice_def, mul_add, L₁.filtrationSubmodule_def,
    L₂.filtrationSubmodule_def, L₃.filtrationSubmodule_def, Submodule.mul_le]
  rintro a ⟨x, hx, rfl⟩ b ⟨y, hy, rfl⟩
  rw [L₁.filtration_def] at hx; rw [L₂.filtration_def] at hy
  induction hx using Submodule.span_induction with
  | mem u hu =>
    induction hy using Submodule.span_induction with
    | mem v hv =>
      refine ⟨⟨u.1 * v.1, hcomp.series_mul_mem u.2 v.2⟩, Submodule.subset_span ?_, rfl⟩
      rw [mem_thresholdIntegral_iff] at hu hv ⊢
      refine ⟨hcomp.integral_mul_mem hu.1 hv.1,
        (sectionNorm_mul_le_of_productCompatible hcomp m u v).trans ?_⟩
      rw [neg_add, Real.exp_add]
      exact mul_le_mul hu.2 hv.2 (L₂.sectionNorm_nonneg m v) (Real.exp_pos _).le
    | zero => simp
    | add _ _ _ _ ih₁ ih₂ =>
      change (u : A) * (_ + _) ∈ _; rw [mul_add]; exact Submodule.add_mem _ ih₁ ih₂
    | smul c _ _ ih =>
      change (u : A) * (c • _) ∈ _; rw [Algebra.mul_smul_comm]; exact Submodule.smul_mem _ c ih
  | zero => simp
  | add _ _ _ _ ih₁ ih₂ =>
    change (_ + _) * (y : A) ∈ _; rw [add_mul]; exact Submodule.add_mem _ ih₁ ih₂
  | smul c _ _ ih =>
    change (c • _) * (y : A) ∈ _; rw [Algebra.smul_mul_assoc]; exact Submodule.smul_mem _ c ih

theorem okounkovSlice_add_subset_of_productCompatible {L₁ L₂ L₃ : NormFilteredGradedAlgebra K A}
    (hcomp : ProductCompatible L₁ L₂ L₃) {d : ℕ} (v : AdmissibleFlagValuation K A d)
    (t₁ t₂ : ℝ) :
    L₁.okounkovSlice v t₁ + L₂.okounkovSlice v t₂ ⊆ L₃.okounkovSlice v (t₁ + t₂) := by
  rw [L₁.okounkovSlice_def, L₂.okounkovSlice_def, L₃.okounkovSlice_def,
    AlgebraValuation.seriesNewtonOkounkovBody_def, AlgebraValuation.seriesNewtonOkounkovBody_def,
    AlgebraValuation.seriesNewtonOkounkovBody_def]
  refine AddSubmonoid.newtonOkounkovBody_add_subset (coordMap d) fun m _ ↦ ?_
  rintro _ ⟨γ₁, hγ₁, γ₂, hγ₂, rfl⟩
  rw [AddSubmonoid.mem_gradedLevel_iff, AlgebraValuation.mem_seriesSemigroup_iff] at hγ₁ hγ₂ ⊢
  obtain ⟨f₁, hf₁, hvf₁⟩ := hγ₁; obtain ⟨f₂, hf₂, hvf₂⟩ := hγ₂
  refine ⟨f₁ * f₂, slice_mul_slice_le_of_productCompatible hcomp t₁ t₂ m
    (Submodule.mul_mem_mul hf₁ hf₂), ?_⟩
  change v.toAlgebraValuation (f₁ * f₂) = _
  rw [v.toAlgebraValuation.map_mul, hvf₁, hvf₂, ← WithTop.coe_add]

theorem okounkovBody_add_subset_of_productCompatible {L₁ L₂ L₃ : NormFilteredGradedAlgebra K A}
    (hcomp : ProductCompatible L₁ L₂ L₃) {d : ℕ} (v : AdmissibleFlagValuation K A d) :
    L₁.okounkovBody v + L₂.okounkovBody v ⊆ L₃.okounkovBody v := by
  rw [L₁.okounkovBody_def, L₂.okounkovBody_def, L₃.okounkovBody_def,
    AlgebraValuation.seriesNewtonOkounkovBody_def, AlgebraValuation.seriesNewtonOkounkovBody_def,
    AlgebraValuation.seriesNewtonOkounkovBody_def]
  refine AddSubmonoid.newtonOkounkovBody_add_subset (coordMap d) fun m _ ↦ ?_
  rintro _ ⟨γ₁, hγ₁, γ₂, hγ₂, rfl⟩
  rw [AddSubmonoid.mem_gradedLevel_iff, AlgebraValuation.mem_seriesSemigroup_iff] at hγ₁ hγ₂ ⊢
  obtain ⟨f₁, hf₁, hvf₁⟩ := hγ₁; obtain ⟨f₂, hf₂, hvf₂⟩ := hγ₂
  refine ⟨f₁ * f₂, hcomp.series_mul_mem hf₁ hf₂, ?_⟩
  change v.toAlgebraValuation (f₁ * f₂) = _
  rw [v.toAlgebraValuation.map_mul, hvf₁, hvf₂, ← WithTop.coe_add]

theorem posHypo_add_posHypo_subset_closedHypoInt {L₁ L₂ L₃ : NormFilteredGradedAlgebra K A}
    (hcomp : ProductCompatible L₁ L₂ L₃) {d : ℕ} (v : AdmissibleFlagValuation K A d)
    (hlin₁ : L₁.IsLinearlyBounded) (hlin₂ : L₂.IsLinearlyBounded)
    (hlin₃ : L₃.IsLinearlyBounded) :
    L₁.posHypo v + L₂.posHypo v ⊆ L₃.closedHypoInt v := by
  rintro _ ⟨p₁, hp₁, p₂, hp₂, rfl⟩
  rw [mem_posHypo_iff] at hp₁ hp₂; rw [mem_closedHypoInt_iff]
  have hsub : p₁.1 +ᵥ interior (L₂.okounkovBody v) ⊆ L₃.okounkovBody v := by
    rintro _ ⟨y, hy, rfl⟩
    exact okounkovBody_add_subset_of_productCompatible hcomp v
      (add_mem_add (interior_subset hp₁.1) (interior_subset hy))
  have hint : p₁.1 + p₂.1 ∈ interior (L₃.okounkovBody v) :=
    interior_maximal hsub (isOpen_interior.vadd p₁.1) ⟨p₂.1, hp₂.1, rfl⟩
  have hx₃ : p₁.1 + p₂.1 ∈ L₃.okounkovSlice v (p₁.2 + p₂.2) :=
    okounkovSlice_add_subset_of_productCompatible hcomp v p₁.2 p₂.2 (add_mem_add
      (L₁.lt_concaveTransformReal_mem_okounkovSlice v hlin₁ hp₁.2.1 hp₁.2.2)
      (L₂.lt_concaveTransformReal_mem_okounkovSlice v hlin₂ hp₂.2.1 hp₂.2.2))
  exact ⟨hint, add_pos hp₁.2.1 hp₂.2.1, L₃.le_concaveTransformReal_of_mem_okounkovSlice v hlin₃ hx₃⟩

private lemma arakelovVol_nonneg_of_tendsto (L : NormFilteredGradedAlgebra K A) {d : ℕ}
    (v : AdmissibleFlagValuation K A d) (hlin : L.IsLinearlyBounded)
    (hbdd : L.HasBoundedBody v)
    (hgen : AddSubgroup.closure (Prod.map id (Nat.cast : ℕ → ℤ) ''
      (v.toAlgebraValuation.seriesSemigroup L.series : Set (Lex (Fin d → ℤ) × ℕ))) = ⊤) :
    0 ≤ L.arakelovVol d := by
  rw [L.arakelovVol_eq_factorial_mul_integral v hlin hbdd hgen]
  exact mul_nonneg (by positivity)
    (setIntegral_nonneg (L.isClosed_okounkovBody v).measurableSet fun _ _ ↦ le_max_right _ 0)

private lemma rpow_vol_le_of_hypo_bound {d : ℕ}
    (L₁ L₂ L₃ : NormFilteredGradedAlgebra K A) (v : AdmissibleFlagValuation K A d)
    (hlin₁ : L₁.IsLinearlyBounded) (hbdd₁ : L₁.HasBoundedBody v)
    (hgen₁ : AddSubgroup.closure (Prod.map id (Nat.cast : ℕ → ℤ) ''
      (v.toAlgebraValuation.seriesSemigroup L₁.series : Set (Lex (Fin d → ℤ) × ℕ))) = ⊤)
    (hlin₂ : L₂.IsLinearlyBounded) (hbdd₂ : L₂.HasBoundedBody v)
    (hgen₂ : AddSubgroup.closure (Prod.map id (Nat.cast : ℕ → ℤ) ''
      (v.toAlgebraValuation.seriesSemigroup L₂.series : Set (Lex (Fin d → ℤ) × ℕ))) = ⊤)
    (hlin₃ : L₃.IsLinearlyBounded) (hbdd₃ : L₃.HasBoundedBody v)
    (hgen₃ : AddSubgroup.closure (Prod.map id (Nat.cast : ℕ → ℤ) ''
      (v.toAlgebraValuation.seriesSemigroup L₃.series : Set (Lex (Fin d → ℤ) × ℕ))) = ⊤)
    (hbm : volume.real (L₁.posHypo v) ^ ((d + 1 : ℝ)⁻¹) +
        volume.real (L₂.posHypo v) ^ ((d + 1 : ℝ)⁻¹) ≤
      volume.real (L₃.closedHypoInt v) ^ ((d + 1 : ℝ)⁻¹)) :
    L₁.arakelovVol d ^ ((d + 1 : ℝ)⁻¹) + L₂.arakelovVol d ^ ((d + 1 : ℝ)⁻¹) ≤
      L₃.arakelovVol d ^ ((d + 1 : ℝ)⁻¹) := by
  let C_d : ℝ := (Module.finrank ℚ K : ℝ) * (Nat.factorial (d + 1) : ℝ)
  have hC_nn : 0 ≤ C_d := by positivity
  have hbm' := mul_le_mul_of_nonneg_left hbm (Real.rpow_nonneg hC_nn ((d + 1 : ℝ)⁻¹))
  rw [mul_add] at hbm'
  have hvol_eq : ∀ (L : NormFilteredGradedAlgebra K A),
      L.IsLinearlyBounded → L.HasBoundedBody v →
      AddSubgroup.closure (Prod.map id (Nat.cast : ℕ → ℤ) ''
        (v.toAlgebraValuation.seriesSemigroup L.series : Set (Lex (Fin d → ℤ) × ℕ))) = ⊤ →
      ∀ S : Set ((Fin d → ℝ) × ℝ),
      volume.real S = ∫ x in L.okounkovBody v, max (L.concaveTransformReal v x) 0 →
      C_d ^ ((d + 1 : ℝ)⁻¹) * volume.real S ^ ((d + 1 : ℝ)⁻¹) =
        L.arakelovVol d ^ ((d + 1 : ℝ)⁻¹) := fun L hlin hbdd hgen S hS ↦ by
    rw [← Real.mul_rpow hC_nn measureReal_nonneg, hS,
      L.arakelovVol_eq_factorial_mul_integral v hlin hbdd hgen]
  rwa [hvol_eq L₁ hlin₁ hbdd₁ hgen₁ _ (L₁.volume_real_posHypo_eq_integral v hlin₁ hbdd₁),
    hvol_eq L₂ hlin₂ hbdd₂ hgen₂ _ (L₂.volume_real_posHypo_eq_integral v hlin₂ hbdd₂),
    hvol_eq L₃ hlin₃ hbdd₃ hgen₃ _ (L₃.volume_real_closedHypoInt_eq_integral v hlin₃ hbdd₃)] at hbm'

/-- **Arithmetic Brunn–Minkowski inequality** (big case): for product-compatible norm-filtered
graded algebras `L₁, L₂, L₃` with `0 < L₁.arakelovVol d` and `0 < L₂.arakelovVol d`,
`vol̂(L₁)^{1/(d+1)} + vol̂(L₂)^{1/(d+1)} ≤ vol̂(L₃)^{1/(d+1)}`. -/
theorem arakelovVol_rpow_add_le {L₁ L₂ L₃ : NormFilteredGradedAlgebra K A}
    (hcomp : ProductCompatible L₁ L₂ L₃) {d : ℕ} (v : AdmissibleFlagValuation K A d)
    (hlin₁ : L₁.IsLinearlyBounded) (hbdd₁ : L₁.HasBoundedBody v)
    (hgen₁ : AddSubgroup.closure (Prod.map id (Nat.cast : ℕ → ℤ) ''
      (v.toAlgebraValuation.seriesSemigroup L₁.series : Set (Lex (Fin d → ℤ) × ℕ))) = ⊤)
    (hlin₂ : L₂.IsLinearlyBounded) (hbdd₂ : L₂.HasBoundedBody v)
    (hgen₂ : AddSubgroup.closure (Prod.map id (Nat.cast : ℕ → ℤ) ''
      (v.toAlgebraValuation.seriesSemigroup L₂.series : Set (Lex (Fin d → ℤ) × ℕ))) = ⊤)
    (hlin₃ : L₃.IsLinearlyBounded) (hbdd₃ : L₃.HasBoundedBody v)
    (hgen₃ : AddSubgroup.closure (Prod.map id (Nat.cast : ℕ → ℤ) ''
      (v.toAlgebraValuation.seriesSemigroup L₃.series : Set (Lex (Fin d → ℤ) × ℕ))) = ⊤)
    (hvol₁ : 0 < L₁.arakelovVol d) (hvol₂ : 0 < L₂.arakelovVol d) :
    L₁.arakelovVol d ^ ((d + 1 : ℝ)⁻¹) + L₂.arakelovVol d ^ ((d + 1 : ℝ)⁻¹) ≤
      L₃.arakelovVol d ^ ((d + 1 : ℝ)⁻¹) := by
  let e := prodEuclideanEquiv d
  let A_set := e '' L₁.posHypo v; let B_set := e '' L₂.posHypo v
  let C_set := e '' L₃.closedHypoInt v
  have hA_ne := (L₁.posHypo_nonempty_of_arakelovVol_pos v hlin₁ hbdd₁ hgen₁ hvol₁).image e
  have hB_ne := (L₂.posHypo_nonempty_of_arakelovVol_pos v hlin₂ hbdd₂ hgen₂ hvol₂).image e
  have hB_meas : NullMeasurableSet B_set volume :=
    (measurableSet_image_prodEuclideanEquiv (L₂.measurableSet_posHypo v hlin₂)).nullMeasurableSet
  have hsum_sub : A_set + B_set ⊆ C_set := by
    rintro _ ⟨_, ⟨p₁, hp₁, rfl⟩, _, ⟨p₂, hp₂, rfl⟩, rfl⟩
    change e p₁ + e p₂ ∈ C_set; rw [← e.map_add]
    exact ⟨p₁ + p₂, posHypo_add_posHypo_subset_closedHypoInt hcomp v hlin₁ hlin₂ hlin₃
      (add_mem_add hp₁ hp₂), rfl⟩
  have hC_ne_top : volume C_set ≠ ⊤ := by
    rw [volume_image_prodEuclideanEquiv (L₃.measurableSet_closedHypoInt v hlin₃).nullMeasurableSet]
    exact L₃.volume_closedHypoInt_ne_top v hlin₃ hbdd₃
  have hdim_ne : Module.finrank ℝ (EuclideanSpace ℝ (Fin (d + 1))) ≠ 0 := by
    rw [finrank_euclideanSpace_fin]; exact Nat.succ_ne_zero d
  have hbm := TauCeti.volume_real_rpow_add_volume_real_rpow_le hdim_ne hA_ne hB_ne hB_meas
    (ne_top_of_le_ne_top hC_ne_top (measure_mono hsum_sub))
  rw [finrank_euclideanSpace_fin, Nat.cast_add, Nat.cast_one] at hbm
  have hhypo_bm : volume.real (L₁.posHypo v) ^ ((d + 1 : ℝ)⁻¹) +
      volume.real (L₂.posHypo v) ^ ((d + 1 : ℝ)⁻¹) ≤
      volume.real (L₃.closedHypoInt v) ^ ((d + 1 : ℝ)⁻¹) := by
    rw [← volume_real_image_prodEuclideanEquiv
        (L₁.measurableSet_posHypo v hlin₁).nullMeasurableSet,
      ← volume_real_image_prodEuclideanEquiv (L₂.measurableSet_posHypo v hlin₂).nullMeasurableSet,
      ← volume_real_image_prodEuclideanEquiv
        (L₃.measurableSet_closedHypoInt v hlin₃).nullMeasurableSet]
    exact hbm.trans (Real.rpow_le_rpow measureReal_nonneg
      (measureReal_mono hsum_sub hC_ne_top) (by positivity))
  exact rpow_vol_le_of_hypo_bound L₁ L₂ L₃ v hlin₁ hbdd₁ hgen₁ hlin₂ hbdd₂ hgen₂
    hlin₃ hbdd₃ hgen₃ hhypo_bm

private lemma normalizedArakelovVol_rpow_add_of_arakelovVol
    {L₁ L₂ L₃ : NormFilteredGradedAlgebra K A} {d : ℕ}
    (hnn₁ : 0 ≤ L₁.arakelovVol d) (hnn₂ : 0 ≤ L₂.arakelovVol d)
    (hnn₃ : 0 ≤ L₃.arakelovVol d)
    (hbm : L₁.arakelovVol d ^ ((d + 1 : ℝ)⁻¹) + L₂.arakelovVol d ^ ((d + 1 : ℝ)⁻¹) ≤
      L₃.arakelovVol d ^ ((d + 1 : ℝ)⁻¹)) :
    L₁.normalizedArakelovVol d ^ ((d + 1 : ℝ)⁻¹) +
        L₂.normalizedArakelovVol d ^ ((d + 1 : ℝ)⁻¹) ≤
      L₃.normalizedArakelovVol d ^ ((d + 1 : ℝ)⁻¹) := by
  have hdK_pos : (0 : ℝ) < Module.finrank ℚ K := by
    exact_mod_cast Module.finrank_pos (R := ℚ) (M := K)
  have hscaled := mul_le_mul_of_nonneg_left hbm
    (Real.rpow_nonneg (inv_nonneg.mpr hdK_pos.le) ((d + 1 : ℝ)⁻¹))
  rw [mul_add] at hscaled
  have hrew : ∀ (L : NormFilteredGradedAlgebra K A), 0 ≤ L.arakelovVol d →
      (Module.finrank ℚ K : ℝ)⁻¹ ^ ((d + 1 : ℝ)⁻¹) * L.arakelovVol d ^ ((d + 1 : ℝ)⁻¹) =
        L.normalizedArakelovVol d ^ ((d + 1 : ℝ)⁻¹) := fun L hL ↦ by
    rw [← Real.mul_rpow (inv_nonneg.mpr hdK_pos.le) hL, L.normalizedArakelovVol_def, div_eq_inv_mul]
  rwa [hrew L₁ hnn₁, hrew L₂ hnn₂, hrew L₃ hnn₃] at hscaled

/-- Degree-normalized arithmetic Brunn–Minkowski inequality (big case). -/
theorem normalizedArakelovVol_rpow_add_le {L₁ L₂ L₃ : NormFilteredGradedAlgebra K A}
    (hcomp : ProductCompatible L₁ L₂ L₃) {d : ℕ} (v : AdmissibleFlagValuation K A d)
    (hlin₁ : L₁.IsLinearlyBounded) (hbdd₁ : L₁.HasBoundedBody v)
    (hgen₁ : AddSubgroup.closure (Prod.map id (Nat.cast : ℕ → ℤ) ''
      (v.toAlgebraValuation.seriesSemigroup L₁.series : Set (Lex (Fin d → ℤ) × ℕ))) = ⊤)
    (hlin₂ : L₂.IsLinearlyBounded) (hbdd₂ : L₂.HasBoundedBody v)
    (hgen₂ : AddSubgroup.closure (Prod.map id (Nat.cast : ℕ → ℤ) ''
      (v.toAlgebraValuation.seriesSemigroup L₂.series : Set (Lex (Fin d → ℤ) × ℕ))) = ⊤)
    (hlin₃ : L₃.IsLinearlyBounded) (hbdd₃ : L₃.HasBoundedBody v)
    (hgen₃ : AddSubgroup.closure (Prod.map id (Nat.cast : ℕ → ℤ) ''
      (v.toAlgebraValuation.seriesSemigroup L₃.series : Set (Lex (Fin d → ℤ) × ℕ))) = ⊤)
    (hvol₁ : 0 < L₁.normalizedArakelovVol d) (hvol₂ : 0 < L₂.normalizedArakelovVol d) :
    L₁.normalizedArakelovVol d ^ ((d + 1 : ℝ)⁻¹) +
        L₂.normalizedArakelovVol d ^ ((d + 1 : ℝ)⁻¹) ≤
      L₃.normalizedArakelovVol d ^ ((d + 1 : ℝ)⁻¹) := by
  have hdK_pos : (0 : ℝ) < Module.finrank ℚ K := by
    exact_mod_cast Module.finrank_pos (R := ℚ) (M := K)
  have hv₁ : 0 < L₁.arakelovVol d := by
    rw [L₁.normalizedArakelovVol_def] at hvol₁; exact (div_pos_iff_of_pos_right hdK_pos).mp hvol₁
  have hv₂ : 0 < L₂.arakelovVol d := by
    rw [L₂.normalizedArakelovVol_def] at hvol₂; exact (div_pos_iff_of_pos_right hdK_pos).mp hvol₂
  exact normalizedArakelovVol_rpow_add_of_arakelovVol hv₁.le hv₂.le
    (arakelovVol_nonneg_of_tendsto L₃ v hlin₃ hbdd₃ hgen₃)
    (arakelovVol_rpow_add_le hcomp v hlin₁ hbdd₁ hgen₁ hlin₂ hbdd₂ hgen₂
      hlin₃ hbdd₃ hgen₃ hv₁ hv₂)

private lemma volume_real_posHypo_le_of_nonempty_zeroSlice
    {L₁ L₂ L₃ : NormFilteredGradedAlgebra K A} (hcomp : ProductCompatible L₁ L₂ L₃)
    {d : ℕ} (v : AdmissibleFlagValuation K A d)
    (hlin₂ : L₂.IsLinearlyBounded) (hlin₃ : L₃.IsLinearlyBounded)
    (hbdd₃ : L₃.HasBoundedBody v) (hne₁ : (L₁.okounkovSlice v 0).Nonempty) :
    volume.real (L₂.posHypo v) ≤ volume.real (L₃.closedHypoInt v) := by
  obtain ⟨x₀, hx₀⟩ := hne₁; let e := prodEuclideanEquiv d
  have hsub : e (x₀, (0 : ℝ)) +ᵥ (e '' L₂.posHypo v) ⊆ e '' L₃.closedHypoInt v := by
    rintro _ ⟨_, ⟨p₂, hp₂, rfl⟩, rfl⟩
    change e (x₀, (0 : ℝ)) + e p₂ ∈ e '' L₃.closedHypoInt v; rw [← e.map_add]
    refine ⟨(x₀, (0 : ℝ)) + p₂, ?_, rfl⟩
    rw [mem_posHypo_iff] at hp₂; rw [mem_closedHypoInt_iff]
    have hsub_body : x₀ +ᵥ interior (L₂.okounkovBody v) ⊆ L₃.okounkovBody v := by
      rintro _ ⟨y, hy, rfl⟩
      exact okounkovBody_add_subset_of_productCompatible hcomp v
        (add_mem_add (L₁.okounkovSlice_subset_okounkovBody v 0 hx₀) (interior_subset hy))
    have hint : x₀ + p₂.1 ∈ interior (L₃.okounkovBody v) :=
      interior_maximal hsub_body (isOpen_interior.vadd x₀) ⟨p₂.1, hp₂.1, rfl⟩
    have hsum_slice : x₀ + p₂.1 ∈ L₃.okounkovSlice v p₂.2 := by
      rw [← zero_add p₂.2]
      exact okounkovSlice_add_subset_of_productCompatible hcomp v 0 p₂.2
        (add_mem_add hx₀ (L₂.lt_concaveTransformReal_mem_okounkovSlice v hlin₂ hp₂.2.1 hp₂.2.2))
    exact ⟨hint, by simpa using hp₂.2.1,
      by simpa using L₃.le_concaveTransformReal_of_mem_okounkovSlice v hlin₃ hsum_slice⟩
  have h2 := volume_image_prodEuclideanEquiv (L₂.measurableSet_posHypo v hlin₂).nullMeasurableSet
  have h3 :=
    volume_image_prodEuclideanEquiv (L₃.measurableSet_closedHypoInt v hlin₃).nullMeasurableSet
  rw [measureReal_def, measureReal_def, ← h2, ← h3, ← measure_vadd volume (e (x₀, (0 : ℝ)))]
  exact ENNReal.toReal_mono (by rw [h3]; exact L₃.volume_closedHypoInt_ne_top v hlin₃ hbdd₃)
    (measure_mono hsub)

private lemma volume_real_posHypo_eq_zero_of_arakelovVol_eq_zero
    (L : NormFilteredGradedAlgebra K A) {d : ℕ} (v : AdmissibleFlagValuation K A d)
    (hlin : L.IsLinearlyBounded) (hbdd : L.HasBoundedBody v)
    (hgen : AddSubgroup.closure (Prod.map id (Nat.cast : ℕ → ℤ) ''
      (v.toAlgebraValuation.seriesSemigroup L.series : Set (Lex (Fin d → ℤ) × ℕ))) = ⊤)
    (h0 : L.arakelovVol d = 0) :
    volume.real (L.posHypo v) = 0 := by
  rw [L.volume_real_posHypo_eq_integral v hlin hbdd]
  have hC := L.arakelovVol_eq_factorial_mul_integral v hlin hbdd hgen; rw [h0] at hC
  have hcoeff_ne : (Module.finrank ℚ K : ℝ) * (Nat.factorial (d + 1) : ℝ) ≠ 0 := by
    have := Module.finrank_pos (R := ℚ) (M := K); have := Nat.factorial_pos (d + 1); positivity
  exact (mul_eq_zero.mp hC.symm).resolve_left hcoeff_ne

/-- **Arithmetic Brunn–Minkowski inequality** (effective / zero-slice case): extends
`arakelovVol_rpow_add_le` to `0 ≤ arakelovVol` whenever both `L₁.okounkovSlice v 0` and
`L₂.okounkovSlice v 0` are nonempty. -/
theorem arakelovVol_rpow_add_le_of_nonempty_zeroSlice
    {L₁ L₂ L₃ : NormFilteredGradedAlgebra K A} (hcomp : ProductCompatible L₁ L₂ L₃)
    {d : ℕ} (v : AdmissibleFlagValuation K A d)
    (hlin₁ : L₁.IsLinearlyBounded) (hbdd₁ : L₁.HasBoundedBody v)
    (hgen₁ : AddSubgroup.closure (Prod.map id (Nat.cast : ℕ → ℤ) ''
      (v.toAlgebraValuation.seriesSemigroup L₁.series : Set (Lex (Fin d → ℤ) × ℕ))) = ⊤)
    (hlin₂ : L₂.IsLinearlyBounded) (hbdd₂ : L₂.HasBoundedBody v)
    (hgen₂ : AddSubgroup.closure (Prod.map id (Nat.cast : ℕ → ℤ) ''
      (v.toAlgebraValuation.seriesSemigroup L₂.series : Set (Lex (Fin d → ℤ) × ℕ))) = ⊤)
    (hlin₃ : L₃.IsLinearlyBounded) (hbdd₃ : L₃.HasBoundedBody v)
    (hgen₃ : AddSubgroup.closure (Prod.map id (Nat.cast : ℕ → ℤ) ''
      (v.toAlgebraValuation.seriesSemigroup L₃.series : Set (Lex (Fin d → ℤ) × ℕ))) = ⊤)
    (hne₁ : (L₁.okounkovSlice v 0).Nonempty) (hne₂ : (L₂.okounkovSlice v 0).Nonempty) :
    L₁.arakelovVol d ^ ((d + 1 : ℝ)⁻¹) + L₂.arakelovVol d ^ ((d + 1 : ℝ)⁻¹) ≤
      L₃.arakelovVol d ^ ((d + 1 : ℝ)⁻¹) := by
  have hinv_ne : ((d + 1 : ℝ)⁻¹) ≠ 0 := inv_ne_zero (by positivity)
  rcases eq_or_lt_of_le (arakelovVol_nonneg_of_tendsto L₁ v hlin₁ hbdd₁ hgen₁) with h1 | h1
  · refine rpow_vol_le_of_hypo_bound L₁ L₂ L₃ v hlin₁ hbdd₁ hgen₁ hlin₂ hbdd₂ hgen₂
      hlin₃ hbdd₃ hgen₃ ?_
    rw [volume_real_posHypo_eq_zero_of_arakelovVol_eq_zero L₁ v hlin₁ hbdd₁ hgen₁ h1.symm,
      Real.zero_rpow hinv_ne, zero_add]
    exact Real.rpow_le_rpow measureReal_nonneg
      (volume_real_posHypo_le_of_nonempty_zeroSlice hcomp v hlin₂ hlin₃ hbdd₃ hne₁) (by positivity)
  · rcases eq_or_lt_of_le (arakelovVol_nonneg_of_tendsto L₂ v hlin₂ hbdd₂ hgen₂) with h2 | h2
    · have hcomm : ProductCompatible L₂ L₁ L₃ :=
        { series_mul_le := fun m ↦ by rw [mul_comm]; exact hcomp.series_mul_le m
          integral_mul_mem := fun hx hy ↦ by simpa [mul_comm] using hcomp.integral_mul_mem hy hx
          placeNorm_mul_le := fun m w x y ↦ by
            simpa [mul_comm] using hcomp.placeNorm_mul_le m w y x }
      refine rpow_vol_le_of_hypo_bound L₁ L₂ L₃ v hlin₁ hbdd₁ hgen₁ hlin₂ hbdd₂ hgen₂
        hlin₃ hbdd₃ hgen₃ ?_
      rw [volume_real_posHypo_eq_zero_of_arakelovVol_eq_zero L₂ v hlin₂ hbdd₂ hgen₂ h2.symm,
        Real.zero_rpow hinv_ne, add_zero]
      exact Real.rpow_le_rpow measureReal_nonneg
        (volume_real_posHypo_le_of_nonempty_zeroSlice hcomm v hlin₁ hlin₃ hbdd₃ hne₂)
        (by positivity)
    · exact arakelovVol_rpow_add_le hcomp v hlin₁ hbdd₁ hgen₁ hlin₂ hbdd₂ hgen₂
        hlin₃ hbdd₃ hgen₃ h1 h2

/-- Degree-normalized arithmetic Brunn–Minkowski inequality (effective / zero-slice case). -/
theorem normalizedArakelovVol_rpow_add_le_of_nonempty_zeroSlice
    {L₁ L₂ L₃ : NormFilteredGradedAlgebra K A} (hcomp : ProductCompatible L₁ L₂ L₃)
    {d : ℕ} (v : AdmissibleFlagValuation K A d)
    (hlin₁ : L₁.IsLinearlyBounded) (hbdd₁ : L₁.HasBoundedBody v)
    (hgen₁ : AddSubgroup.closure (Prod.map id (Nat.cast : ℕ → ℤ) ''
      (v.toAlgebraValuation.seriesSemigroup L₁.series : Set (Lex (Fin d → ℤ) × ℕ))) = ⊤)
    (hlin₂ : L₂.IsLinearlyBounded) (hbdd₂ : L₂.HasBoundedBody v)
    (hgen₂ : AddSubgroup.closure (Prod.map id (Nat.cast : ℕ → ℤ) ''
      (v.toAlgebraValuation.seriesSemigroup L₂.series : Set (Lex (Fin d → ℤ) × ℕ))) = ⊤)
    (hlin₃ : L₃.IsLinearlyBounded) (hbdd₃ : L₃.HasBoundedBody v)
    (hgen₃ : AddSubgroup.closure (Prod.map id (Nat.cast : ℕ → ℤ) ''
      (v.toAlgebraValuation.seriesSemigroup L₃.series : Set (Lex (Fin d → ℤ) × ℕ))) = ⊤)
    (hne₁ : (L₁.okounkovSlice v 0).Nonempty) (hne₂ : (L₂.okounkovSlice v 0).Nonempty) :
    L₁.normalizedArakelovVol d ^ ((d + 1 : ℝ)⁻¹) +
        L₂.normalizedArakelovVol d ^ ((d + 1 : ℝ)⁻¹) ≤
      L₃.normalizedArakelovVol d ^ ((d + 1 : ℝ)⁻¹) :=
  normalizedArakelovVol_rpow_add_of_arakelovVol
    (arakelovVol_nonneg_of_tendsto L₁ v hlin₁ hbdd₁ hgen₁)
    (arakelovVol_nonneg_of_tendsto L₂ v hlin₂ hbdd₂ hgen₂)
    (arakelovVol_nonneg_of_tendsto L₃ v hlin₃ hbdd₃ hgen₃)
    (arakelovVol_rpow_add_le_of_nonempty_zeroSlice hcomp v hlin₁ hbdd₁ hgen₁
      hlin₂ hbdd₂ hgen₂ hlin₃ hbdd₃ hgen₃ hne₁ hne₂)

end ProductBrunnMinkowski

/-! ### 3. Finitely Generated Threshold-Small Subalgebra and Arithmetic Fujita Approximation -/

section ArithmeticFujita

/-- The finitely generated subalgebra of `L` generated in degree `p ≥ 1` by a finite set `F` of
small integral sections in `L.series p`, with inherited `𝓞 K`-lattice of `k`-fold products and
rescaled archimedean norms. -/
@[expose] noncomputable def subalgebraGeneratedBy (L : NormFilteredGradedAlgebra K A)
    (p : ℕ) (_hp : 1 ≤ p) (F : Finset (L.series p))
    (_hF : ∀ x ∈ F, x ∈ L.smallIntegralSections p) : NormFilteredGradedAlgebra K A :=
  let V : Submodule K A := Submodule.span K (Subtype.val '' (F : Set (L.series p)))
  let hle : ∀ k : ℕ, V ^ k ≤ L.series (p * k) := fun k ↦ by
    let _ := L.isGraded; induction k with
    | zero =>
      rw [pow_zero, mul_zero]; rintro _ h; obtain ⟨c, rfl⟩ := Submodule.mem_one.mp h
      exact IsGradedLinearSeries.algebraMap_mem_zero L.series c
    | succ k ih =>
      rw [pow_succ, Nat.mul_succ]
      exact (Submodule.mul_le.mpr fun _ ha _ hb ↦ Submodule.mul_mem_mul (ih ha)
        (Submodule.span_le.mpr (by rintro _ ⟨x, _, rfl⟩; exact x.2) hb)).trans
        (IsGradedLinearSeries.mul_le L.series (p * k) p)
  let prodGen : ∀ k : ℕ, (Fin k → F) → ↥(V ^ k) := fun k g ↦
    ⟨∏ i : Fin k, (g i).1.1, by
      simpa using IsGradedLinearSeries.prod_mem Finset.univ (fun _ ↦ 1) (fun i ↦ (g i).1.1)
        fun i _ ↦ by rw [pow_one]; exact Submodule.subset_span ⟨(g i).1, (g i).2, rfl⟩⟩
  have hprod_mul : ∀ (m n : ℕ) (g₁ : Fin m → F) (g₂ : Fin n → F),
      (prodGen m g₁).1 * (prodGen n g₂).1 = (prodGen (m + n) (Fin.append g₁ g₂)).1 :=
    fun m n g₁ g₂ ↦ by
      change (∏ i : Fin m, (g₁ i).1.1) * (∏ j : Fin n, (g₂ j).1.1) =
        ∏ k : Fin (m + n), (Fin.append g₁ g₂ k).1.1
      rw [Fin.prod_univ_add]; congr 1 <;> exact Finset.prod_congr rfl fun i _ ↦ by
        first | rw [Fin.append_left] | rw [Fin.append_right]
  have hcongr : ∀ {m₁ m₂ : ℕ} (h : m₁ = m₂) (w : InfinitePlace K) (x₁ : L.series m₁)
      (x₂ : L.series m₂), (x₁ : A) = x₂ → L.placeNorm m₁ w x₁ = L.placeNorm m₂ w x₂ :=
    fun h _ _ _ hx ↦ by subst h; congr 1; exact Subtype.ext hx
  { series := fun k ↦ V ^ k
    isGraded := inferInstance
    finiteDimensional := fun k ↦
      let _ := L.finiteDimensional (p * k); Submodule.finiteDimensional_of_le (hle k)
    integralSections := fun k ↦ Submodule.span (𝓞 K) (Set.range (prodGen k))
    one_mem_integral := Submodule.subset_span ⟨Fin.elim0, by ext; simp [prodGen]⟩
    mul_mem_integral := fun {m n x y} hx hy ↦ by
      let mulS {a b} (u : ↥(V ^ a)) (z : ↥(V ^ b)) : ↥(V ^ (a + b)) :=
        ⟨u.1 * z.1, IsGradedLinearSeries.mul_mem u.2 z.2⟩
      have hall : ∀ u ∈ Submodule.span (𝓞 K) (Set.range (prodGen m)),
          ∀ z ∈ Submodule.span (𝓞 K) (Set.range (prodGen n)),
          mulS u z ∈ Submodule.span (𝓞 K) (Set.range (prodGen (m + n))) := fun u hu ↦ by
        induction hu using Submodule.span_induction with
        | mem _ hgu =>
          rcases hgu with ⟨g₁, rfl⟩; intro z hz
          induction hz using Submodule.span_induction with
          | mem _ hgv =>
            rcases hgv with ⟨g₂, rfl⟩
            exact Submodule.subset_span ⟨Fin.append g₁ g₂, Subtype.ext (hprod_mul m n g₁ g₂).symm⟩
          | zero => exact (Subtype.ext (mul_zero _) : mulS _ 0 = 0) ▸ Submodule.zero_mem _
          | add _ _ _ _ ih₁ ih₂ => exact (Subtype.ext (mul_add _ _ _) :
              mulS _ (_ + _) = mulS _ _ + mulS _ _) ▸ Submodule.add_mem _ ih₁ ih₂
          | smul c _ _ ihv => exact (Subtype.ext (Algebra.mul_smul_comm (algebraMap (𝓞 K) K c) _
              _) : mulS _ (c • _) = c • mulS _ _) ▸ Submodule.smul_mem _ c ihv
        | zero => intro _ _; exact (Subtype.ext (zero_mul _) : mulS 0 _ = 0) ▸ Submodule.zero_mem _
        | add _ _ _ _ ih₁ ih₂ => exact fun z hz ↦ (Subtype.ext (add_mul _ _ _) :
            mulS (_ + _) z = mulS _ z + mulS _ z) ▸ Submodule.add_mem _ (ih₁ z hz) (ih₂ z hz)
        | smul c _ _ ihu => exact fun z hz ↦ (Subtype.ext (Algebra.smul_mul_assoc
            (algebraMap (𝓞 K) K c) _ _) : mulS (c • _) z = c • mulS _ z) ▸
            Submodule.smul_mem _ c (ihu z hz)
      exact hall x hx y hy
    finite_integral := fun k ↦ Module.Finite.span_of_finite (𝓞 K) (Set.finite_range _)
    span_integral_eq_top := fun k ↦ by
      have hspan : ∀ k : ℕ, V ^ k ≤ Submodule.span K (Subtype.val '' Set.range (prodGen k)) :=
        fun k ↦ by
          induction k with
          | zero =>
            conv_lhs => rw [pow_zero]
            rintro _ h; obtain ⟨c, rfl⟩ := Submodule.mem_one.mp h
            rw [Algebra.algebraMap_eq_smul_one]
            exact Submodule.smul_mem _ c (Submodule.subset_span
              ⟨prodGen 0 Fin.elim0, ⟨Fin.elim0, rfl⟩, by simp [prodGen]⟩)
          | succ k ih =>
            conv_lhs => rw [pow_succ]
            rw [Submodule.mul_le]; intro a ha b hb; have ha' := ih ha; clear ha
            induction ha' using Submodule.span_induction with
            | mem _ hu =>
              rcases hu with ⟨_, ⟨g, rfl⟩, rfl⟩
              induction hb using Submodule.span_induction with
              | mem _ hv =>
                rcases hv with ⟨x, hxF, rfl⟩
                refine Submodule.subset_span ⟨prodGen (k + 1)
                  (Fin.append g (fun _ : Fin 1 ↦ ⟨x, hxF⟩)), ⟨_, rfl⟩, ?_⟩
                rw [← hprod_mul]; simp [prodGen]
              | zero => simp
              | add _ _ _ _ ih₁ ih₂ => rw [mul_add]; exact Submodule.add_mem _ ih₁ ih₂
              | smul c _ _ ihv => rw [Algebra.mul_smul_comm]; exact Submodule.smul_mem _ c ihv
            | zero => simp
            | add _ _ _ _ ih₁ ih₂ => rw [add_mul]; exact Submodule.add_mem _ ih₁ ih₂
            | smul c _ _ ihu => rw [Algebra.smul_mul_assoc]; exact Submodule.smul_mem _ c ihu
      rw [eq_top_iff]; intro x _
      have hmap : Submodule.span K (Subtype.val '' Set.range (prodGen k)) ≤
          (Submodule.span K (Submodule.span (𝓞 K) (Set.range (prodGen k)) :
            Set ↥(V ^ k))).map (V ^ k).subtype := Submodule.span_le.mpr (by
        rintro _ ⟨u, hu, rfl⟩
        exact Submodule.mem_map_of_mem (Submodule.subset_span (Submodule.subset_span hu)))
      obtain ⟨y, hy, hyx⟩ := hmap (hspan k x.2); exact (Subtype.ext hyx.symm) ▸ hy
    placeNorm := fun k w x ↦ L.placeNorm (p * k) w ⟨x.1, hle k x.2⟩
    placeNorm_nonneg := fun k w x ↦ L.placeNorm_nonneg (p * k) w ⟨x.1, hle k x.2⟩
    placeNorm_add_le := fun k w x y ↦
      L.placeNorm_add_le (p * k) w ⟨x.1, hle k x.2⟩ ⟨y.1, hle k y.2⟩
    placeNorm_smul := fun k w c x ↦
      (show (⟨(c • x).1, hle k (c • x).2⟩ : L.series (p * k)) = c • ⟨x.1, hle k x.2⟩ from rfl) ▸
        L.placeNorm_smul (p * k) w c ⟨x.1, hle k x.2⟩
    placeNorm_one_le := fun w ↦ by
      rw [hcongr (mul_zero p) w _ ⟨1, L.isGraded.one_mem_zero⟩ rfl]; exact L.placeNorm_one_le w
    placeNorm_mul_le := fun m n w x y ↦ by
      rw [hcongr (mul_add p m n) w _ ⟨x.1 * y.1, L.isGraded.mul_mem (hle m x.2) (hle n y.2)⟩ rfl]
      exact L.placeNorm_mul_le (p * m) (p * n) w ⟨x.1, hle m x.2⟩ ⟨y.1, hle n y.2⟩
    realExtensionNorm := fun k ↦ (L.realExtensionNorm (p * k)).comp
      (LinearMap.baseChange ℝ ((Submodule.inclusion (hle k)).restrictScalars ℤ))
    realExtensionNorm_tmul_one := fun k x ↦ by
      simp only [Seminorm.comp_apply, LinearMap.baseChange_tmul]
      exact L.realExtensionNorm_tmul_one (p * k) ⟨x.1, hle k x.2⟩
    realExtensionNorm_eq_zero_iff := fun k u ↦ by
      simp only [Seminorm.comp_apply, L.realExtensionNorm_eq_zero_iff]
      obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective
        (Submodule.inclusion (hle k)) (LinearMap.ker_eq_bot.mpr (Submodule.inclusion_injective _))
      have hR := congrArg (LinearMap.baseChange ℝ) (show g.restrictScalars ℤ ∘ₗ
          (Submodule.inclusion (hle k)).restrictScalars ℤ = LinearMap.id from
        LinearMap.ext fun x ↦ LinearMap.congr_fun hg x)
      rw [LinearMap.baseChange_comp, LinearMap.baseChange_id] at hR
      have hinj : Function.Injective
          (LinearMap.baseChange ℝ ((Submodule.inclusion (hle k)).restrictScalars ℤ)) :=
        Function.LeftInverse.injective fun x ↦ by simpa using LinearMap.congr_fun hR x
      rw [← (LinearMap.baseChange ℝ ((Submodule.inclusion (hle k)).restrictScalars ℤ)).map_zero]
      exact hinj.eq_iff }

private lemma mem_integralSections_congr (L : NormFilteredGradedAlgebra K A) {m₁ m₂ : ℕ}
    (h : m₁ = m₂) (x₁ : L.series m₁) (x₂ : L.series m₂) (hx : (x₁ : A) = x₂)
    (hx₁ : x₁ ∈ L.integralSections m₁) : x₂ ∈ L.integralSections m₂ := by
  subst h; rwa [show x₂ = x₁ from Subtype.ext hx.symm]

theorem subalgebraGeneratedBy_series_eq (L : NormFilteredGradedAlgebra K A)
    (p : ℕ) (hp : 1 ≤ p) (F : Finset (L.series p))
    (hF : ∀ x ∈ F, x ∈ L.smallIntegralSections p) (k : ℕ) :
    (L.subalgebraGeneratedBy p hp F hF).series k =
      (Submodule.span K (Subtype.val '' (F : Set (L.series p)))) ^ k := rfl

theorem subalgebraGeneratedBy_series_le (L : NormFilteredGradedAlgebra K A)
    (p : ℕ) (hp : 1 ≤ p) (F : Finset (L.series p))
    (hF : ∀ x ∈ F, x ∈ L.smallIntegralSections p) (k : ℕ) :
    (L.subalgebraGeneratedBy p hp F hF).series k ≤ L.series (p * k) := by
  rw [L.subalgebraGeneratedBy_series_eq]; let _ := L.isGraded; induction k with
  | zero =>
    rw [pow_zero, mul_zero]; rintro _ h; obtain ⟨c, rfl⟩ := Submodule.mem_one.mp h
    exact IsGradedLinearSeries.algebraMap_mem_zero L.series c
  | succ k ih =>
    rw [pow_succ, Nat.mul_succ]
    exact (Submodule.mul_le.mpr fun _ ha _ hb ↦ Submodule.mul_mem_mul (ih ha)
      (Submodule.span_le.mpr (by rintro _ ⟨x, _, rfl⟩; exact x.2) hb)).trans
      (IsGradedLinearSeries.mul_le L.series (p * k) p)

theorem subalgebraGeneratedBy_integralSections_le (L : NormFilteredGradedAlgebra K A)
    (p : ℕ) (hp : 1 ≤ p) (F : Finset (L.series p))
    (hF : ∀ x ∈ F, x ∈ L.smallIntegralSections p) (k : ℕ)
    {x : (L.subalgebraGeneratedBy p hp F hF).series k}
    (hx : x ∈ (L.subalgebraGeneratedBy p hp F hF).integralSections k) :
    (⟨x.1, L.subalgebraGeneratedBy_series_le p hp F hF k x.2⟩ : L.series (p * k)) ∈
      L.integralSections (p * k) := by
  let B := L.subalgebraGeneratedBy p hp F hF
  let prodB : (m : ℕ) → (Fin m → F) → B.series m := fun m g ↦
    ⟨∏ i : Fin m, (g i).1.1, by
      rw [L.subalgebraGeneratedBy_series_eq]
      simpa using IsGradedLinearSeries.prod_mem Finset.univ (fun _ ↦ 1) (fun i ↦ (g i).1.1)
        fun i _ ↦ by rw [pow_one]; exact Submodule.subset_span ⟨(g i).1, (g i).2, rfl⟩⟩
  have hgen : ∀ (m : ℕ) (g : Fin m → F),
      (⟨(prodB m g).1, L.subalgebraGeneratedBy_series_le p hp F hF m (prodB m g).2⟩ :
        L.series (p * m)) ∈ L.integralSections (p * m) := fun m ↦ by
    induction m with
    | zero =>
      intro g; exact mem_integralSections_congr L (mul_zero p).symm
        ⟨1, L.isGraded.one_mem_zero⟩ _ (by simp [prodB]) L.one_mem_integral
    | succ m ih =>
      intro g; exact mem_integralSections_congr L (Nat.mul_succ p m).symm _ _
        (Fin.prod_univ_castSucc (fun i : Fin (m + 1) ↦ (g i).1.1)).symm
        (L.mul_mem_integral (ih (g ∘ Fin.castSucc)) (hF _ (g (Fin.last m)).2).1)
  have hx' : x ∈ Submodule.span (𝓞 K) (Set.range (prodB k)) := hx; clear hx
  induction hx' using Submodule.span_induction with
  | mem _ hu => rcases hu with ⟨g, rfl⟩; exact hgen k g
  | zero => exact (L.integralSections (p * k)).zero_mem
  | add _ _ _ _ ihu ihv => exact (L.integralSections (p * k)).add_mem ihu ihv
  | smul c u _ ihu =>
    exact (Subtype.ext rfl : (⟨(c • u).1, L.subalgebraGeneratedBy_series_le p hp F hF k
      (c • u).2⟩ : L.series (p * k)) =
      c • ⟨u.1, L.subalgebraGeneratedBy_series_le p hp F hF k u.2⟩) ▸
      (L.integralSections (p * k)).smul_mem c ihu

theorem subalgebraGeneratedBy_placeNorm_eq (L : NormFilteredGradedAlgebra K A)
    (p : ℕ) (hp : 1 ≤ p) (F : Finset (L.series p))
    (hF : ∀ x ∈ F, x ∈ L.smallIntegralSections p) (k : ℕ) (w : InfinitePlace K)
    (x : (L.subalgebraGeneratedBy p hp F hF).series k) :
    (L.subalgebraGeneratedBy p hp F hF).placeNorm k w x =
      L.placeNorm (p * k) w ⟨x.1, L.subalgebraGeneratedBy_series_le p hp F hF k x.2⟩ := rfl

theorem subalgebraGeneratedBy_sectionNorm_eq (L : NormFilteredGradedAlgebra K A)
    (p : ℕ) (hp : 1 ≤ p) (F : Finset (L.series p))
    (hF : ∀ x ∈ F, x ∈ L.smallIntegralSections p) (k : ℕ)
    (x : (L.subalgebraGeneratedBy p hp F hF).series k) :
    (L.subalgebraGeneratedBy p hp F hF).sectionNorm k x =
      L.sectionNorm (p * k) ⟨x.1, L.subalgebraGeneratedBy_series_le p hp F hF k x.2⟩ := by
  rw [sectionNorm_eq_iSup, L.sectionNorm_eq_iSup]; exact iSup_congr fun _ ↦ rfl

theorem subalgebraGeneratedBy_isLinearlyBounded (L : NormFilteredGradedAlgebra K A)
    (p : ℕ) (hp : 1 ≤ p) (F : Finset (L.series p))
    (hF : ∀ x ∈ F, x ∈ L.smallIntegralSections p) (hlin : L.IsLinearlyBounded) :
    (L.subalgebraGeneratedBy p hp F hF).IsLinearlyBounded := by
  obtain ⟨C, hC₀, hC⟩ := hlin
  refine ⟨(p : ℝ) * C, mul_nonneg (Nat.cast_nonneg p) hC₀, fun k hk x hx hx0 ↦ ?_⟩
  rw [L.subalgebraGeneratedBy_sectionNorm_eq p hp F hF k x]
  exact (Real.exp_le_exp.mpr (le_of_eq (by push_cast; ring))).trans (hC (p * k)
    (Nat.mul_le_mul hp hk) _ (L.subalgebraGeneratedBy_integralSections_le p hp F hF k hx)
    fun h ↦ hx0 (Subtype.ext (congrArg (fun z : L.series (p * k) ↦ (z : A)) h)))

theorem subalgebraGeneratedBy_hasBoundedBody (L : NormFilteredGradedAlgebra K A)
    (p : ℕ) (hp : 1 ≤ p) (F : Finset (L.series p))
    (hF : ∀ x ∈ F, x ∈ L.smallIntegralSections p) {d : ℕ}
    (v : AdmissibleFlagValuation K A d) (hbdd : L.HasBoundedBody v) :
    (L.subalgebraGeneratedBy p hp F hF).HasBoundedBody v := by
  obtain ⟨R, hR⟩ := hbdd.subset_closedBall 0
  refine (Metric.isBounded_closedBall (x := (0 : Fin d → ℝ))
    (r := (p : ℝ) * max R 0)).subset fun u hu ↦ ?_
  rw [AddSubmonoid.mem_rescaledPoints_iff] at hu; obtain ⟨k, hk, γ, hγ, rfl⟩ := hu
  rw [AddSubmonoid.mem_gradedLevel_iff, AlgebraValuation.mem_seriesSemigroup_iff] at hγ
  obtain ⟨f, hf, hvf⟩ := hγ
  have hnorm_le : ‖((p * k : ℕ) : ℝ)⁻¹ • coordMap d γ‖ ≤ max R 0 := by
    have h1 := hR (AddSubmonoid.mem_rescaledPoints_iff.mpr ⟨p * k, Nat.mul_le_mul hp hk, γ,
      (AddSubmonoid.mem_gradedLevel_iff ..).mpr ((AlgebraValuation.mem_seriesSemigroup_iff ..).mpr
        ⟨f, L.subalgebraGeneratedBy_series_le p hp F hF k hf, hvf⟩), rfl⟩)
    rw [Metric.mem_closedBall, dist_zero_right] at h1; exact h1.trans (le_max_left _ _)
  have hp0 : (p : ℝ) ≠ 0 := by positivity
  simp only [Metric.mem_closedBall, dist_zero_right]
  rw [show (k : ℝ)⁻¹ • coordMap d γ = (p : ℝ) • (((p * k : ℕ) : ℝ)⁻¹ • coordMap d γ) by
    rw [smul_smul, Nat.cast_mul]; congr 1; field_simp [hp0],
    norm_smul, Real.norm_of_nonneg (Nat.cast_nonneg p)]
  exact mul_le_mul_of_nonneg_left hnorm_le (Nat.cast_nonneg p)

theorem slice_le_subalgebraGeneratedBy_slice (L : NormFilteredGradedAlgebra K A)
    (p : ℕ) (hp : 1 ≤ p) (F : Finset (L.series p))
    (hF : ∀ x ∈ F, x ∈ L.smallIntegralSections p) {t : ℝ}
    (ht : ∀ x ∈ L.thresholdIntegral p ((p : ℝ) * t), x ∈ F) (k : ℕ) :
    L.slice t p ^ k ≤ (L.subalgebraGeneratedBy p hp F hF).slice ((p : ℝ) * t) k := by
  let B := L.subalgebraGeneratedBy p hp F hF
  have h1 : L.slice t p ≤ B.slice ((p : ℝ) * t) 1 := by
    rw [L.slice_def, L.filtrationSubmodule_def, L.filtration_def, B.slice_def,
      B.filtrationSubmodule_def, B.filtration_def, Nat.cast_one, one_mul,
      Submodule.map_le_iff_le_comap, Submodule.span_le]
    intro u hu; have huF : u ∈ F := ht u hu
    let uB : B.series 1 := ⟨u.1, by
      rw [L.subalgebraGeneratedBy_series_eq p hp F hF 1, pow_one]
      exact Submodule.subset_span ⟨u, huF, rfl⟩⟩
    have huB_int : uB ∈ B.integralSections 1 := Submodule.subset_span
      (M := ↥(Submodule.span K (Subtype.val '' (F : Set (L.series p))) ^ 1))
      ⟨fun _ ↦ ⟨u, huF⟩, Subtype.ext (by simp [uB])⟩
    have huB_norm : B.sectionNorm 1 uB ≤ Real.exp (-((p : ℝ) * t)) := by
      rw [L.subalgebraGeneratedBy_sectionNorm_eq p hp F hF 1 uB, show L.sectionNorm (p * 1)
          ⟨uB.1, L.subalgebraGeneratedBy_series_le p hp F hF 1 uB.2⟩ = L.sectionNorm p u by
        rw [L.sectionNorm_eq_iSup, L.sectionNorm_eq_iSup]
        have hc : ∀ {m₁ m₂} (h : m₁ = m₂) (w : InfinitePlace K) (x₁ : L.series m₁)
            (x₂ : L.series m₂), (x₁ : A) = x₂ → L.placeNorm m₁ w x₁ = L.placeNorm m₂ w x₂ :=
          fun h _ _ _ hx ↦ by subst h; congr 1; exact Subtype.ext hx
        exact iSup_congr fun w ↦ hc (mul_one p) w _ u rfl]
      exact (L.mem_thresholdIntegral_iff.mp hu).2
    exact ⟨uB, Submodule.subset_span ((B.mem_thresholdIntegral_iff).mpr ⟨huB_int, huB_norm⟩), rfl⟩
  let _ := B.isGradedLinearSeries_slice ((p : ℝ) * t); induction k with
  | zero =>
    rw [pow_zero]; rintro _ h; obtain ⟨c, rfl⟩ := Submodule.mem_one.mp h
    exact IsGradedLinearSeries.algebraMap_mem_zero (B.slice ((p : ℝ) * t)) c
  | succ k ih =>
    rw [pow_succ]; exact (Submodule.mul_le.mpr fun _ ha _ hb ↦
      Submodule.mul_mem_mul (ih ha) (h1 hb)).trans
      (IsGradedLinearSeries.mul_le (B.slice ((p : ℝ) * t)) k 1)

theorem subalgebraGeneratedBy_arakelovVol_le (L : NormFilteredGradedAlgebra K A)
    (p : ℕ) (hp : 1 ≤ p) (F : Finset (L.series p))
    (hF : ∀ x ∈ F, x ∈ L.smallIntegralSections p) {d : ℕ}
    (v : AdmissibleFlagValuation K A d) (hlin : L.IsLinearlyBounded)
    (hbdd : L.HasBoundedBody v)
    (hgen : AddSubgroup.closure (Prod.map id (Nat.cast : ℕ → ℤ) ''
      (v.toAlgebraValuation.seriesSemigroup L.series : Set (Lex (Fin d → ℤ) × ℕ))) = ⊤) :
    (L.subalgebraGeneratedBy p hp F hF).arakelovVol d / (p : ℝ) ^ (d + 1) ≤
      L.arakelovVol d := by
  let B := L.subalgebraGeneratedBy p hp F hF
  have hp_pos : (0 : ℝ) < (p : ℝ) ^ (d + 1) := by positivity
  rw [div_le_iff₀ hp_pos]
  have hh0_le : ∀ k : ℕ, B.h0Hat k ≤ L.h0Hat (p * k) := fun k ↦ by
    rw [B.h0Hat_def, L.h0Hat_def]
    refine Real.log_le_log (by exact_mod_cast B.arithSectionCount_pos k) (Nat.cast_le.mpr ?_)
    rw [B.arithSectionCount_def, L.arithSectionCount_def]
    exact Set.ncard_le_ncard_of_injOn (fun x : B.series k ↦ (⟨x.1,
      L.subalgebraGeneratedBy_series_le p hp F hF k x.2⟩ : L.series (p * k)))
      (fun x hx ↦ by
        rw [B.mem_smallIntegralSections_iff] at hx
        rw [L.mem_smallIntegralSections_iff, ← L.subalgebraGeneratedBy_sectionNorm_eq p hp F hF k x]
        exact ⟨L.subalgebraGeneratedBy_integralSections_le p hp F hF k hx.1, hx.2⟩)
      (fun _ _ _ _ h ↦ Subtype.ext (congrArg (fun z : L.series (p * k) ↦ (z : A)) h))
      (L.smallIntegralSections_finite (p * k))
  have hL_lim := L.tendsto_h0Hat_div_pow_div_factorial v hlin hbdd hgen
  rw [← L.arakelovVol_eq_factorial_mul_integral v hlin hbdd hgen] at hL_lim
  have hRHS_lim : Tendsto (fun k : ℕ ↦ (p : ℝ) ^ (d + 1) *
      (L.h0Hat (p * k) / (((p * k : ℕ) : ℝ) ^ (d + 1) / (Nat.factorial (d + 1) : ℝ))))
      atTop (𝓝 ((p : ℝ) ^ (d + 1) * L.arakelovVol d)) :=
    (hL_lim.comp (tendsto_atTop_atTop.mpr fun N ↦
      ⟨N, fun k hk ↦ Nat.le_trans hk (Nat.le_mul_of_pos_left k hp)⟩)).const_mul ((p : ℝ) ^ (d + 1))
  have hB_le : B.arakelovVol d ≤ (p : ℝ) ^ (d + 1) * L.arakelovVol d := by
    rw [B.arakelovVol_def]; refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    refine Filter.limsup_le_of_le (Filter.isCoboundedUnder_le_of_le atTop (x := 0) fun k ↦
      div_nonneg (B.h0Hat_nonneg k) (by positivity)) ?_
    filter_upwards [eventually_ge_atTop 1, (tendsto_order.mp hRHS_lim).2
      ((p : ℝ) ^ (d + 1) * L.arakelovVol d + ε) (by linarith)] with k hk hlt
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
    have hp_r : (0 : ℝ) < p := Nat.cast_pos.mpr hp
    have hfac : (0 : ℝ) < (Nat.factorial (d + 1) : ℝ) := by exact_mod_cast Nat.factorial_pos (d + 1)
    refine LE.le.trans (div_le_div_of_nonneg_right (hh0_le k) (by positivity)) ?_
    rw [show L.h0Hat (p * k) / ((k : ℝ) ^ (d + 1) / (Nat.factorial (d + 1) : ℝ)) =
        (p : ℝ) ^ (d + 1) * (L.h0Hat (p * k) /
          (((p * k : ℕ) : ℝ) ^ (d + 1) / (Nat.factorial (d + 1) : ℝ))) by
      rw [Nat.cast_mul, mul_pow]; field_simp [hp_r.ne', hk_pos.ne', hfac.ne']]
    exact hlt.le
  exact hB_le.trans_eq (mul_comm _ _)

private lemma integral_Ioc_sub_step_sum_le {g : ℝ → ℝ} (hg_anti : Antitone g)
    {M C : ℝ} (hC : 0 < C) (hg_nn : ∀ t, 0 ≤ g t) (hg_le : ∀ t, g t ≤ M)
    {N : ℕ} (hN : 1 ≤ N) (hg_int : IntegrableOn g (Set.Ioc 0 C) volume) :
    ∫ t in Set.Ioc 0 C, g t ≤
      (C / N) * M + ∑ j ∈ Finset.range N, (C / N) * g (((j + 1 : ℕ) : ℝ) * (C / N)) := by
  let δ : ℝ := C / N; have hδ : 0 < δ := div_pos hC (Nat.cast_pos.mpr hN)
  have hC_eq : (N : ℝ) * δ = C := mul_div_cancel₀ C (Nat.cast_ne_zero.mpr (by omega))
  have hbound : ∀ k : ℕ, k ≤ N → 1 ≤ k → ∫ t in Set.Ioc 0 ((k : ℝ) * δ), g t ≤
      δ * M + ∑ j ∈ Finset.range (k - 1), δ * g (((j + 1 : ℕ) : ℝ) * δ) := by
    intro k; induction k with
    | zero => intro _ hk1; omega
    | succ k ih =>
      intro hkN _; rcases eq_or_lt_of_le (Nat.zero_le k) with rfl | hk_pos
      · simp only [Nat.cast_one, one_mul, Nat.sub_self, Finset.range_zero, Finset.sum_empty,
          add_zero, Nat.zero_add]
        have hsub : Set.Ioc 0 δ ⊆ Set.Ioc 0 C := Set.Ioc_subset_Ioc_right
          (by rw [← hC_eq]; exact le_mul_of_one_le_left hδ.le (by exact_mod_cast hN))
        exact (setIntegral_mono_on (hg_int.mono_set hsub) (integrableOn_const
          (hs := measure_Ioc_lt_top.ne)) measurableSet_Ioc fun t _ ↦ hg_le t).trans_eq
          (by rw [setIntegral_const, Real.volume_real_Ioc_of_le hδ.le, sub_zero, smul_eq_mul])
      · have hkδ_nn : 0 ≤ (k : ℝ) * δ := mul_nonneg (Nat.cast_nonneg k) hδ.le
        have hstep_le : (k : ℝ) * δ ≤ ((k + 1 : ℕ) : ℝ) * δ := by push_cast; linarith
        have hsub1 : Set.Ioc 0 ((k : ℝ) * δ) ⊆ Set.Ioc 0 C := Set.Ioc_subset_Ioc_right (by
          rw [← hC_eq]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_of_succ_le hkN) hδ.le)
        have hsub2 : Set.Ioc ((k : ℝ) * δ) (((k + 1 : ℕ) : ℝ) * δ) ⊆ Set.Ioc 0 C :=
          Set.Ioc_subset_Ioc hkδ_nn (by
            rw [← hC_eq]; exact mul_le_mul_of_nonneg_right (by exact_mod_cast hkN) hδ.le)
        rw [← Set.Ioc_union_Ioc_eq_Ioc hkδ_nn hstep_le, setIntegral_union
          (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
          (hg_int.mono_set hsub1) (hg_int.mono_set hsub2)]
        have hstep_int : ∫ t in Set.Ioc ((k : ℝ) * δ) (((k + 1 : ℕ) : ℝ) * δ), g t ≤
            δ * g ((k : ℝ) * δ) :=
          (setIntegral_mono_on (hg_int.mono_set hsub2) (integrableOn_const
            (hs := measure_Ioc_lt_top.ne)) measurableSet_Ioc
            fun _ ht ↦ hg_anti ht.1.le).trans_eq (by
              rw [setIntegral_const, Real.volume_real_Ioc_of_le hstep_le, smul_eq_mul]
              congr 1; push_cast; ring)
        have hih := ih (Nat.le_of_succ_le hkN) hk_pos
        have hsum_split : ∑ j ∈ Finset.range k, δ * g (((j + 1 : ℕ) : ℝ) * δ) =
            ∑ j ∈ Finset.range (k - 1), δ * g (((j + 1 : ℕ) : ℝ) * δ) + δ * g ((k : ℝ) * δ) := by
          conv_lhs => rw [(Nat.sub_add_cancel hk_pos).symm, Finset.sum_range_succ,
            Nat.sub_add_cancel hk_pos]
        rw [Nat.add_sub_cancel k 1, hsum_split]; linarith
  have h1 := hbound N le_rfl hN; rw [hC_eq] at h1
  exact h1.trans (add_le_add le_rfl (Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.range_mono (Nat.sub_le N 1)) fun _ _ _ ↦ mul_nonneg hδ.le (hg_nn _)))

private lemma step_sum_le_integral_Ioi {h : ℝ → ℝ} (hh_anti : Antitone h)
    (hh_nn : ∀ t, 0 ≤ h t) {C : ℝ} (hC : 0 < C) {N : ℕ} (hN : 1 ≤ N)
    (hh_int : IntegrableOn h (Set.Ioi 0) volume) :
    ∑ j ∈ Finset.range N, (C / N) * h (((j + 1 : ℕ) : ℝ) * (C / N)) ≤
      ∫ t in Set.Ioi 0, h t := by
  let δ : ℝ := C / N; have hδ : 0 < δ := div_pos hC (Nat.cast_pos.mpr hN)
  have hC_eq : (N : ℝ) * δ = C := mul_div_cancel₀ C (Nat.cast_ne_zero.mpr (by omega))
  have hbound : ∀ k : ℕ, ∑ j ∈ Finset.range k, δ * h (((j + 1 : ℕ) : ℝ) * δ) ≤
      ∫ t in Set.Ioc 0 ((k : ℝ) * δ), h t := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ]
      have hkδ_nn : 0 ≤ (k : ℝ) * δ := mul_nonneg (Nat.cast_nonneg k) hδ.le
      have hstep_le : (k : ℝ) * δ ≤ ((k + 1 : ℕ) : ℝ) * δ := by push_cast; linarith
      have hsub2 : Set.Ioc ((k : ℝ) * δ) (((k + 1 : ℕ) : ℝ) * δ) ⊆ Set.Ioi 0 :=
        fun _ ht ↦ lt_of_le_of_lt hkδ_nn ht.1
      rw [← Set.Ioc_union_Ioc_eq_Ioc hkδ_nn hstep_le, setIntegral_union
        (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
        (hh_int.mono_set Set.Ioc_subset_Ioi_self) (hh_int.mono_set hsub2)]
      have hstep_int : δ * h (((k + 1 : ℕ) : ℝ) * δ) ≤
          ∫ t in Set.Ioc ((k : ℝ) * δ) (((k + 1 : ℕ) : ℝ) * δ), h t :=
        (by
          rw [setIntegral_const, Real.volume_real_Ioc_of_le hstep_le, smul_eq_mul]
          congr 1; push_cast; ring :
          δ * h (((k + 1 : ℕ) : ℝ) * δ) = ∫ _t in Set.Ioc ((k : ℝ) * δ)
            (((k + 1 : ℕ) : ℝ) * δ), h (((k + 1 : ℕ) : ℝ) * δ)).trans_le
          (setIntegral_mono_on (integrableOn_const (hs := measure_Ioc_lt_top.ne))
            (hh_int.mono_set hsub2) measurableSet_Ioc fun _ ht ↦ hh_anti ht.2)
      exact add_le_add ih hstep_int
  have h1 := hbound N; rw [hC_eq] at h1
  exact h1.trans (setIntegral_mono_set hh_int (Eventually.of_forall hh_nn)
    (Eventually.of_forall Set.Ioc_subset_Ioi_self))

private lemma exists_sub_of_closure_eq_top' {G : Type*} [AddCommGroup G]
    {S : AddSubmonoid (G × ℕ)}
    (hgen : AddSubgroup.closure (Prod.map id (Nat.cast : ℕ → ℤ) '' (S : Set (G × ℕ))) = ⊤)
    (z : G × ℤ) :
    ∃ a ∈ S, ∃ b ∈ S, Prod.map id (Nat.cast : ℕ → ℤ) a - Prod.map id (Nat.cast : ℕ → ℤ) b = z := by
  let φ : G × ℕ →+ G × ℤ :=
    { toFun := Prod.map id (Nat.cast : ℕ → ℤ), map_zero' := rfl
      map_add' := fun _ _ ↦ by ext <;> simp }
  let H : AddSubgroup (G × ℤ) :=
    { carrier := {w | ∃ a ∈ S, ∃ b ∈ S, φ a - φ b = w}
      zero_mem' := ⟨0, S.zero_mem, 0, S.zero_mem, by simp⟩
      add_mem' := fun ⟨a₁, ha₁, b₁, hb₁, h₁⟩ ⟨a₂, ha₂, b₂, hb₂, h₂⟩ ↦
        ⟨a₁ + a₂, S.add_mem ha₁ ha₂, b₁ + b₂, S.add_mem hb₁ hb₂,
          by rw [map_add, map_add, add_sub_add_comm, h₁, h₂]⟩
      neg_mem' := fun ⟨a, ha, b, hb, h⟩ ↦ ⟨b, hb, a, ha, by rw [← h, neg_sub]⟩ }
  have hle : AddSubgroup.closure (Prod.map id (Nat.cast : ℕ → ℤ) '' (S : Set (G × ℕ))) ≤ H :=
    (AddSubgroup.closure_le H).mpr
      fun _ ⟨a, ha, h⟩ ↦ ⟨a, ha, 0, S.zero_mem, by rw [map_zero, sub_zero]; exact h⟩
  exact (SetLike.ext_iff.mp (top_unique (hgen ▸ hle)) z).mpr trivial

private lemma exists_mult_semigroup_generators {d : ℕ}
    (S : AddSubmonoid (Lex (Fin d → ℤ) × ℕ))
    (hgen : AddSubgroup.closure (Prod.map id (Nat.cast : ℕ → ℤ) ''
      (S : Set (Lex (Fin d → ℤ) × ℕ))) = ⊤)
    (hne : ∃ m₁ : ℕ, 1 ≤ m₁ ∧ (S.gradedLevel m₁).Nonempty) {Q : ℕ} (hQ : 1 ≤ Q) :
    ∃ p : ℕ, 1 ≤ p ∧ Q ∣ p ∧ ∃ γ₀ : Lex (Fin d → ℤ),
      γ₀ ∈ S.gradedLevel p ∧ ∀ i : Fin d, γ₀ + toLex (Pi.single i 1) ∈ S.gradedLevel p := by
  classical
  choose u huS v hvS huv using fun i : Fin d ↦
    exists_sub_of_closure_eq_top' hgen (toLex (Pi.single i (1 : ℤ)), (0 : ℤ))
  obtain ⟨c₁, hc₁S, c₂, hc₂S, hc₁₂⟩ := exists_sub_of_closure_eq_top' hgen ((0 : Lex (Fin d → ℤ)), 1)
  have huv_1 : ∀ i : Fin d, (u i).1 = (v i).1 + toLex (Pi.single i 1) :=
    fun i ↦ eq_add_of_sub_eq' (congrArg Prod.fst (huv i))
  have huv_2 : ∀ i : Fin d, (u i).2 = (v i).2 :=
    fun i ↦ Int.ofNat.inj (sub_eq_zero.mp (congrArg Prod.snd (huv i)))
  have hc_2 : c₁.2 = c₂.2 + 1 := by
    have h2 := congrArg Prod.snd hc₁₂; simp only [Prod.snd_sub, Prod.map_snd] at h2; omega
  let M : ℕ := ∑ i : Fin d, (v i).2; let base : Lex (Fin d → ℤ) := ∑ i : Fin d, (v i).1
  have hbase_mem : (base, M) ∈ S := by
    have hsum : ∑ i : Fin d, v i ∈ S := S.sum_mem fun i _ ↦ hvS i
    rwa [show ∑ i : Fin d, v i = (base, M) from
      Prod.ext (by simp [base, Prod.fst_sum]) (by simp [M, Prod.snd_sum])] at hsum
  have hbase_e : ∀ i : Fin d, (base + toLex (Pi.single i 1), M) ∈ S := fun i ↦ by
    have hsum : u i + ∑ j ∈ Finset.univ.erase i, v j ∈ S :=
      S.add_mem (huS i) (S.sum_mem fun j _ ↦ hvS j)
    have h_eq : u i + ∑ j ∈ Finset.univ.erase i, v j = (base + toLex (Pi.single i 1), M) := by
      refine Prod.ext ?_ (by
        rw [Prod.snd_add, Prod.snd_sum, huv_2 i]
        exact Finset.add_sum_erase Finset.univ (fun j ↦ (v j).2) (Finset.mem_univ i))
      simp only [Prod.fst_add, Prod.fst_sum, huv_1 i, base]
      rw [add_assoc, add_comm (toLex (Pi.single i 1)), ← add_assoc,
        Finset.add_sum_erase Finset.univ (fun j ↦ (v j).1) (Finset.mem_univ i)]
    rwa [h_eq] at hsum
  let r : ℕ := (Q - M % Q) % Q; have hr_lt : r < Q := Nat.mod_lt _ (by omega)
  have hQ_dvd_Mr : Q ∣ (M + r) := by
    rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod]; have hmod : M % Q < Q := Nat.mod_lt M hQ
    rcases Nat.eq_zero_or_pos (M % Q) with h0 | hpos
    · simp [r, h0]
    · have hr_eq : r = Q - M % Q := Nat.mod_eq_of_lt (Nat.sub_lt hQ hpos)
      rw [hr_eq, Nat.mod_eq_of_lt (Nat.sub_lt hQ hpos), Nat.add_sub_of_le hmod.le, Nat.mod_self]
  let rem : Lex (Fin d → ℤ) × ℕ := r • c₁ + (Q - r) • c₂
  have hrem_mem : rem ∈ S := S.add_mem (S.nsmul_mem hc₁S r) (S.nsmul_mem hc₂S (Q - r))
  have hrem_snd : rem.2 = Q * c₂.2 + r := by
    simp only [rem, Prod.snd_add, Prod.smul_snd, smul_eq_mul, hc_2]; zify [hr_lt.le]; ring
  obtain ⟨m₁, hm₁, γ₁, hγ₁⟩ := hne; let p : ℕ := M + rem.2 + Q * m₁
  refine ⟨p, le_trans (le_trans hQ (Nat.le_mul_of_pos_right Q hm₁)) (Nat.le_add_left _ _), ?_,
    base + rem.1 + Q • γ₁, ?_, fun i ↦ ?_⟩
  · rw [show p = (M + r) + Q * (c₂.2 + m₁) by dsimp [p]; rw [hrem_snd]; ring]
    exact dvd_add hQ_dvd_Mr (dvd_mul_right Q _)
  · have hmem := S.add_mem (S.add_mem hbase_mem hrem_mem) (S.nsmul_mem hγ₁ Q)
    rwa [show (base, M) + rem + Q • (γ₁, m₁) = (base + rem.1 + Q • γ₁, p) from
      Prod.ext rfl (by simp [p, smul_eq_mul])] at hmem
  · have hmem := S.add_mem (S.add_mem (hbase_e i) hrem_mem) (S.nsmul_mem hγ₁ Q)
    refine AddSubmonoid.mem_gradedLevel_iff.mpr ?_
    rwa [show (base + toLex (Pi.single i 1), M) + rem + Q • (γ₁, m₁) =
        (base + rem.1 + Q • γ₁ + toLex (Pi.single i 1), p) from
      Prod.ext (by simp; abel) (by simp [p, smul_eq_mul])] at hmem

private lemma scaledLevel_subset_inv_smul_okounkovSlice
    (L : NormFilteredGradedAlgebra K A) {d : ℕ} (v : AdmissibleFlagValuation K A d)
    (p : ℕ) (hp : 1 ≤ p) (F : Finset (L.series p))
    (hF : ∀ x ∈ F, x ∈ L.smallIntegralSections p) {t : ℝ}
    (ht : ∀ x ∈ L.thresholdIntegral p ((p : ℝ) * t), x ∈ F)
    {q : ℕ} (hq : 1 ≤ q) (hq_dvd : q ∣ p) :
    convexHull ℝ ((L.semigroupSlice v t).scaledLevel (coordMap d) q) ⊆
      (p : ℝ)⁻¹ • (L.subalgebraGeneratedBy p hp F hF).okounkovSlice v ((p : ℝ) * t) := by
  let B := L.subalgebraGeneratedBy p hp F hF
  refine convexHull_min ?_ ((B.convex_okounkovSlice v ((p : ℝ) * t)).smul _)
  obtain ⟨k, hk⟩ := hq_dvd
  have hk1 : 1 ≤ k := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, mul_zero] at hk; omega
  refine ((hk ▸ mul_comm q k ▸ (L.semigroupSlice v t).scaledLevel_subset_mul
    (coordMap d) hq hk1) : _).trans fun u hu ↦ ?_
  rw [AddSubmonoid.mem_scaledLevel_iff] at hu; obtain ⟨γ, hγ, rfl⟩ := hu
  rw [AddSubmonoid.mem_gradedLevel_iff, L.mem_semigroupSlice_iff] at hγ; obtain ⟨f, hf, hvf⟩ := hγ
  have hγB : coordMap d γ ∈ (B.semigroupSlice v ((p : ℝ) * t)).scaledLevel (coordMap d) 1 :=
    AddSubmonoid.mem_scaledLevel_iff.mpr ⟨γ, (AddSubmonoid.mem_gradedLevel_iff ..).mpr
      ((B.mem_semigroupSlice_iff v).mpr ⟨f, (pow_one (L.slice t p) ▸
        L.slice_le_subalgebraGeneratedBy_slice p hp F hF ht 1) hf, hvf⟩), by simp⟩
  rw [Set.mem_smul_set]; refine ⟨coordMap d γ, ?_, rfl⟩
  rw [B.okounkovSlice_def, AlgebraValuation.seriesNewtonOkounkovBody_def]
  exact AddSubmonoid.rescaledPoints_subset_newtonOkounkovBody _ _
    (AddSubmonoid.scaledLevel_subset_rescaledPoints _ _ le_rfl hγB)

private lemma arakelovVol_div_pow_eq_scaled_integral
    (L : NormFilteredGradedAlgebra K A) {d : ℕ} (v : AdmissibleFlagValuation K A d)
    (p : ℕ) (hp : 1 ≤ p) (F : Finset (L.series p))
    (hF : ∀ x ∈ F, x ∈ L.smallIntegralSections p)
    (hlin : L.IsLinearlyBounded) (hbdd : L.HasBoundedBody v)
    (hgenB : AddSubgroup.closure (Prod.map id (Nat.cast : ℕ → ℤ) ''
      (v.toAlgebraValuation.seriesSemigroup
        (L.subalgebraGeneratedBy p hp F hF).series : Set (Lex (Fin d → ℤ) × ℕ))) = ⊤) :
    (L.subalgebraGeneratedBy p hp F hF).arakelovVol d / (p : ℝ) ^ (d + 1) =
      (Module.finrank ℚ K : ℝ) * (Nat.factorial (d + 1) : ℝ) *
        ∫ t in Set.Ioi (0 : ℝ),
          volume.real ((p : ℝ)⁻¹ •
            (L.subalgebraGeneratedBy p hp F hF).okounkovSlice v ((p : ℝ) * t)) := by
  let B := L.subalgebraGeneratedBy p hp F hF
  have hlinB := L.subalgebraGeneratedBy_isLinearlyBounded p hp F hF hlin
  have hbddB := L.subalgebraGeneratedBy_hasBoundedBody p hp F hF v hbdd
  rw [B.arakelovVol_eq_factorial_mul_integral v hlinB hbddB hgenB,
    B.integral_max_concaveTransformReal_zero_eq_integral_Ioi v hlinB hbddB]
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp
  have hcomp := MeasureTheory.integral_comp_mul_left_Ioi
    (fun u : ℝ ↦ volume.real (B.okounkovSlice v u)) 0 hp_pos
  rw [mul_zero, smul_eq_mul] at hcomp
  have hvol_smul : ∀ t : ℝ, volume.real ((p : ℝ)⁻¹ • B.okounkovSlice v ((p : ℝ) * t)) =
      ((p : ℝ) ^ d)⁻¹ * volume.real (B.okounkovSlice v ((p : ℝ) * t)) := fun t ↦ by
    rw [measureReal_def, Measure.addHaar_smul_of_nonneg volume (inv_nonneg.mpr hp_pos.le),
      Module.finrank_fin_fun ℝ, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
      inv_pow, measureReal_def]
  rw [show ∫ t in Set.Ioi (0 : ℝ), volume.real ((p : ℝ)⁻¹ • B.okounkovSlice v ((p : ℝ) * t)) =
      ((p : ℝ) ^ d)⁻¹ * ∫ t in Set.Ioi (0 : ℝ), volume.real (B.okounkovSlice v ((p : ℝ) * t)) by
    simp_rw [hvol_smul]; exact integral_const_mul _ _]
  rw [hcomp, pow_succ']; field_simp [hp_pos.ne']

/-- **Arithmetic Fujita approximation theorem**: for any linearly bounded `L` with bounded Okounkov
body, full semigroup generation, and `0 < L.arakelovVol d`, and any `ε > 0`, there exist `p ≥ 1`,
`t₁ > 0`, and threshold-small integral sections `F ⊆ L.thresholdIntegral p (p * t₁)` whose
subalgebra `B` satisfies linear boundedness, bounded Okounkov body, full semigroup generation, and
`L.arakelovVol d - ε < B.arakelovVol d / p ^ (d + 1) ≤ L.arakelovVol d`. -/
theorem exists_finitelyGenerated_subalgebra_arakelovVol_sub_lt
    (L : NormFilteredGradedAlgebra K A) {d : ℕ} (v : AdmissibleFlagValuation K A d)
    (hlin : L.IsLinearlyBounded) (hbdd : L.HasBoundedBody v)
    (hgen : AddSubgroup.closure (Prod.map id (Nat.cast : ℕ → ℤ) ''
      (v.toAlgebraValuation.seriesSemigroup L.series : Set (Lex (Fin d → ℤ) × ℕ))) = ⊤)
    (hbig : 0 < L.arakelovVol d) {ε : ℝ} (hε : 0 < ε) :
    ∃ (p : ℕ) (hp : 1 ≤ p) (t₁ : ℝ), 0 < t₁ ∧
      ∃ (F : Finset (L.series p)) (hF : ∀ x ∈ F, x ∈ L.smallIntegralSections p),
        (∀ x ∈ F, x ∈ L.thresholdIntegral p ((p : ℝ) * t₁)) ∧
        (L.subalgebraGeneratedBy p hp F hF).IsLinearlyBounded ∧
        (L.subalgebraGeneratedBy p hp F hF).HasBoundedBody v ∧
        AddSubgroup.closure (Prod.map id (Nat.cast : ℕ → ℤ) ''
          (v.toAlgebraValuation.seriesSemigroup
            (L.subalgebraGeneratedBy p hp F hF).series : Set (Lex (Fin d → ℤ) × ℕ))) = ⊤ ∧
        L.arakelovVol d - ε <
          (L.subalgebraGeneratedBy p hp F hF).arakelovVol d / (p : ℝ) ^ (d + 1) ∧
        (L.subalgebraGeneratedBy p hp F hF).arakelovVol d / (p : ℝ) ^ (d + 1) ≤
          L.arakelovVol d := by
  classical
  obtain ⟨C, hC₀, hC⟩ := hlin
  let C_d : ℝ := (Module.finrank ℚ K : ℝ) * (Nat.factorial (d + 1) : ℝ)
  have hCd_pos : 0 < C_d := mul_pos (by exact_mod_cast Module.finrank_pos (R := ℚ) (M := K))
    (by exact_mod_cast Nat.factorial_pos (d + 1))
  let g : ℝ → ℝ := fun t ↦ volume.real (L.okounkovSlice v t)
  have hg_anti : Antitone g := L.antitone_volume_real_okounkovSlice v hbdd
  let M : ℝ := volume.real (L.okounkovBody v)
  have hg_le : ∀ t, g t ≤ M := fun t ↦ measureReal_mono
    (L.okounkovSlice_subset_okounkovBody v t) (L.isCompact_okounkovBody hbdd).measure_lt_top.ne
  have hI_eq : L.arakelovVol d = C_d * ∫ t in Set.Ioc 0 C, g t := by
    rw [L.arakelovVol_eq_factorial_mul_integral v ⟨C, hC₀, hC⟩ hbdd hgen,
      L.integral_max_concaveTransformReal_zero_eq_integral_Ioc v hbdd hC₀ hC]
  have hC_pos : 0 < C := by
    rcases eq_or_lt_of_le hC₀ with rfl | hlt
    · have h0 : 0 < ∫ t in Set.Ioc 0 (0 : ℝ), g t :=
        (mul_pos_iff_of_pos_left hCd_pos).mp (hI_eq ▸ hbig); simp at h0
    · exact hlt
  let gap : ℝ := min (ε / 2) (L.arakelovVol d / 2)
  have hgap_pos : 0 < gap := lt_min (half_pos hε) (half_pos hbig)
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (C_d * C * M / gap)
  let N : ℕ := max N₀ 1; have hN1 : 1 ≤ N := le_max_right _ _
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
  have hN_err : C_d * ((C / N) * M) < gap := by
    have h1 := (div_lt_iff₀ hgap_pos).mp (hN₀.trans_le (Nat.cast_le.mpr (le_max_left N₀ 1)))
    calc C_d * ((C / N) * M) = (C_d * C * M) / (N : ℝ) := by ring
      _ < gap := (div_lt_iff₀ hN_pos).mpr (by linarith)
  let δ_step : ℝ := C / N; let s : ℕ → ℝ := fun j ↦ ((j + 1 : ℕ) : ℝ) * δ_step
  have hstep_sum := integral_Ioc_sub_step_sum_le hg_anti hC_pos (fun _ ↦ measureReal_nonneg)
    hg_le hN1 (L.integrableOn_volume_real_okounkovSlice_Ioc v hbdd 0 C)
  let J : Finset ℕ := (Finset.range N).filter fun j ↦ 0 < g (s j)
  have hJ_ne : J.Nonempty := by
    by_contra hJe; rw [Finset.not_nonempty_iff_eq_empty] at hJe
    have hsum0 : ∑ j ∈ Finset.range N, δ_step * g (s j) = 0 := Finset.sum_eq_zero fun j hj ↦ by
      have hn : j ∉ J := hJe ▸ Finset.notMem_empty j
      simp only [J, Finset.mem_filter, hj, true_and, not_lt] at hn
      simp [le_antisymm hn measureReal_nonneg]
    rw [hsum0, add_zero] at hstep_sum
    have h1 : L.arakelovVol d ≤ C_d * (δ_step * M) :=
      hI_eq ▸ mul_le_mul_of_nonneg_left hstep_sum hCd_pos.le
    linarith [hN_err.trans_le (min_le_right _ _)]
  let η : ℝ := ε / (2 * C_d * C); have hη_pos : 0 < η := by positivity
  have hq_ex : ∀ j ∈ J, ∃ q : ℕ, 1 ≤ q ∧ g (s j) - η <
      volume.real (convexHull ℝ ((L.semigroupSlice v (s j)).scaledLevel (coordMap d) q)) := by
    intro j hj
    let S_j := (L.semigroupSlice v (s j)).map
      ((lexPiToPiIntAddEquiv d).toAddMonoidHom.prodMap (AddMonoidHom.id ℕ))
    have hbdd_j : Bornology.IsBounded (S_j.rescaledPoints (intPiCastAddHom d)) := by
      dsimp only [S_j]; rw [AddSubmonoid.rescaledPoints_map_prodMap]
      exact hbdd.subset (AddSubmonoid.rescaledPoints_mono
        (L.semigroupSlice_le_seriesSemigroup v (s j)) _)
    have hbody_j : S_j.newtonOkounkovBody (intPiCastAddHom d) = L.okounkovSlice v (s j) := by
      dsimp only [S_j]; rw [AddSubmonoid.newtonOkounkovBody_map_prodMap, ← coordMap_def d,
        L.okounkovSlice_def, AlgebraValuation.seriesNewtonOkounkovBody_def, L.semigroupSlice_def]
    obtain ⟨q, hq1, hq_vol⟩ := exists_level_volume_gt_semigroup hbdd_j (le_max_left 0 (g (s j) - η))
      (by rw [hbody_j]; exact max_lt (Finset.mem_filter.mp hj).2 (by linarith))
    refine ⟨q, hq1, (le_max_right 0 (g (s j) - η)).trans_lt ?_⟩
    dsimp only [S_j] at hq_vol
    rwa [AddSubmonoid.scaledLevel_map_prodMap, ← coordMap_def d] at hq_vol
  choose q_fn hq_fn_ge hq_fn_vol using fun j : {j : ℕ // j ∈ J} ↦ hq_ex j.1 j.2
  let Q : ℕ := ∏ j : {j : ℕ // j ∈ J}, q_fn j
  have hQ1 : 1 ≤ Q := Nat.succ_le_of_lt (Finset.prod_pos fun j _ ↦ hq_fn_ge j)
  let t₁ : ℝ := δ_step / 2; have ht₁_pos : 0 < t₁ := by dsimp [t₁, δ_step]; positivity
  have ht₁_lt : ∀ j ∈ Finset.range N, t₁ < s j := fun j _ ↦ by
    have hδ_pos : 0 < δ_step := div_pos hC_pos hN_pos
    have h1 : (1 : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos j
    dsimp [t₁, s]; nlinarith
  obtain ⟨j₀, hj₀⟩ := hJ_ne; have hj₀_range : j₀ ∈ Finset.range N := (Finset.mem_filter.mp hj₀).1
  have hsj₀_ne : (L.okounkovSlice v (s j₀)).Nonempty := by
    by_contra hempty; rw [Set.not_nonempty_iff_eq_empty] at hempty
    linarith [show g (s j₀) = 0 by simp [g, hempty], (Finset.mem_filter.mp hj₀).2]
  have hgen_t₁ : AddSubgroup.closure (Prod.map id (Nat.cast : ℕ → ℤ) ''
      (L.semigroupSlice v t₁ : Set (Lex (Fin d → ℤ) × ℕ))) = ⊤ :=
    L.group_closure_semigroupSlice_eq_top v hgen ⟨s j₀, ht₁_lt j₀ hj₀_range, hsj₀_ne⟩
  have hne_t₁ : ∃ m₁ : ℕ, 1 ≤ m₁ ∧ ((L.semigroupSlice v t₁).gradedLevel m₁).Nonempty := by
    obtain ⟨x₀, hx₀⟩ := hsj₀_ne
    have hx₀_t₁ := L.okounkovSlice_anti v (ht₁_lt j₀ hj₀_range).le hx₀
    rw [L.okounkovSlice_def, AlgebraValuation.seriesNewtonOkounkovBody_def,
      AddSubmonoid.newtonOkounkovBody_eq_closure_rescaledPoints] at hx₀_t₁
    obtain ⟨y₀, hy₀, _⟩ := Metric.mem_closure_iff.mp hx₀_t₁ 1 one_pos
    obtain ⟨m₁, hm₁, γ₁, hγ₁, _⟩ := AddSubmonoid.mem_rescaledPoints_iff.mp hy₀
    exact ⟨m₁, hm₁, γ₁, hγ₁⟩
  obtain ⟨p, hp1, hp_dvd, γ₀, hγ₀, hγ₀_e⟩ :=
    exists_mult_semigroup_generators (L.semigroupSlice v t₁) hgen_t₁ hne_t₁ hQ1
  let F : Finset (L.series p) := (L.finite_thresholdIntegral p ((p : ℝ) * t₁)).toFinset
  have hF_mem : ∀ x : L.series p, x ∈ F ↔ x ∈ L.thresholdIntegral p ((p : ℝ) * t₁) :=
    fun x ↦ (L.finite_thresholdIntegral p ((p : ℝ) * t₁)).mem_toFinset
  have hF_small : ∀ x ∈ F, x ∈ L.smallIntegralSections p := fun x hx ↦ by
    have htx := (hF_mem x).mp hx
    exact L.mem_smallIntegralSections_iff.mpr ⟨htx.1, htx.2.trans (Real.exp_le_one_iff.mpr
      (neg_nonpos.mpr (mul_nonneg (Nat.cast_nonneg p) ht₁_pos.le)))⟩
  let B := L.subalgebraGeneratedBy p hp1 F hF_small
  have hslice_sub : L.slice t₁ p ≤ B.series 1 := by
    rw [L.slice_def, L.filtrationSubmodule_def, L.filtration_def,
      L.subalgebraGeneratedBy_series_eq p hp1 F hF_small 1, pow_one,
      Submodule.map_le_iff_le_comap, Submodule.span_le]
    exact fun w hw ↦ Submodule.subset_span ⟨w, (hF_mem w).mpr hw, rfl⟩
  have hgenB : AddSubgroup.closure (Prod.map id (Nat.cast : ℕ → ℤ) ''
      (v.toAlgebraValuation.seriesSemigroup B.series : Set (Lex (Fin d → ℤ) × ℕ))) = ⊤ := by
    let H := AddSubgroup.closure (Prod.map id (Nat.cast : ℕ → ℤ) ''
      (v.toAlgebraValuation.seriesSemigroup B.series : Set (Lex (Fin d → ℤ) × ℕ)))
    have hmem_B1 : ∀ γ ∈ (L.semigroupSlice v t₁).gradedLevel p, ((γ, (1 : ℤ)) ∈ H) := fun γ hγ ↦ by
      rw [AddSubmonoid.mem_gradedLevel_iff, L.mem_semigroupSlice_iff] at hγ
      obtain ⟨f, hf, hvf⟩ := hγ
      exact AddSubgroup.subset_closure ⟨(γ, 1),
        (AlgebraValuation.mem_seriesSemigroup_iff ..).mpr ⟨f, hslice_sub hf, hvf⟩, rfl⟩
    have hγ₀_H : (γ₀, (1 : ℤ)) ∈ H := hmem_B1 γ₀ hγ₀
    have he_H : ∀ i : Fin d, (toLex (Pi.single i (1 : ℤ)), (0 : ℤ)) ∈ H := fun i ↦ by
      rw [show (toLex (Pi.single i (1 : ℤ)), (0 : ℤ)) =
          (γ₀ + toLex (Pi.single i 1), (1 : ℤ)) - (γ₀, (1 : ℤ)) by ext <;> simp]
      exact H.sub_mem (hmem_B1 (γ₀ + toLex (Pi.single i 1)) (hγ₀_e i)) hγ₀_H
    have h0_fst : ∀ γ : Lex (Fin d → ℤ), (γ, (0 : ℤ)) ∈ H := fun γ ↦ by
      have hsum : (γ, (0 : ℤ)) =
          ∑ i : Fin d, (ofLex γ i) • (toLex (Pi.single i 1), (0 : ℤ)) := by
        refine Prod.ext ?_ (by simp [Prod.snd_sum])
        apply (lexPiToPiIntAddEquiv d).injective; rw [Prod.fst_sum, map_sum]; ext i
        rw [Finset.sum_apply]; simp only [zsmul_eq_mul]
        change ofLex γ i = ∑ x : Fin d, ofLex γ x * Pi.single (M := fun _ ↦ ℤ) x 1 i
        simp only [Pi.single_apply, mul_ite, mul_one, mul_zero]
        rw [Finset.sum_eq_single i (fun _ _ hb ↦ ite_eq_right_iff.mpr fun h ↦ absurd h.symm hb)
          (fun h ↦ absurd (Finset.mem_univ i) h), ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
      rw [hsum]; exact H.sum_mem fun i _ ↦ H.zsmul_mem (he_H i) _
    have h01_H : ((0 : Lex (Fin d → ℤ)), (1 : ℤ)) ∈ H :=
      (show ((0 : Lex (Fin d → ℤ)), (1 : ℤ)) = (γ₀, (1 : ℤ)) - (γ₀, (0 : ℤ)) by
        ext <;> simp) ▸ H.sub_mem hγ₀_H (h0_fst γ₀)
    rw [eq_top_iff]; rintro ⟨γ, z⟩ _
    exact (show (γ, z) = (γ, (0 : ℤ)) + z • ((0 : Lex (Fin d → ℤ)), (1 : ℤ)) by
      ext <;> simp) ▸ H.add_mem (h0_fst γ) (H.zsmul_mem h01_H z)
  have hlinB := L.subalgebraGeneratedBy_isLinearlyBounded p hp1 F hF_small ⟨C, hC₀, hC⟩
  have hbddB := L.subalgebraGeneratedBy_hasBoundedBody p hp1 F hF_small v hbdd
  let h : ℝ → ℝ := fun t ↦ volume.real ((p : ℝ)⁻¹ • B.okounkovSlice v ((p : ℝ) * t))
  have hh_anti : Antitone h := fun t₁' _ ht' ↦ measureReal_mono (Set.smul_set_mono
    (B.okounkovSlice_anti v (mul_le_mul_of_nonneg_left ht' (Nat.cast_nonneg p))))
    ((B.isCompact_okounkovSlice hbddB ((p : ℝ) * t₁')).smul _).measure_lt_top.ne
  have hB_int : IntegrableOn h (Set.Ioi 0) volume := by
    have hC_B : ∀ m : ℕ, 1 ≤ m → ∀ x ∈ B.integralSections m, x ≠ 0 →
        Real.exp (-m * ((p : ℝ) * C)) ≤ B.sectionNorm m x := fun m hm x hx hx0 ↦ by
      have h1 := hC (p * m) (Nat.mul_le_mul hp1 hm)
        ⟨x.1, L.subalgebraGeneratedBy_series_le p hp1 F hF_small m x.2⟩
        (L.subalgebraGeneratedBy_integralSections_le p hp1 F hF_small m hx)
        (fun h0 ↦ hx0 (Subtype.ext (congrArg (fun z : L.series (p * m) ↦ (z : A)) h0)))
      rw [L.subalgebraGeneratedBy_sectionNorm_eq p hp1 F hF_small m x]
      exact (Real.exp_le_exp.mpr (le_of_eq (by push_cast; ring))).trans h1
    have hIoc_int : IntegrableOn h (Set.Ioc 0 C) volume :=
      (integrableOn_const (C := volume.real ((p : ℝ)⁻¹ • B.okounkovBody v))
        (by simp)).mono' hh_anti.measurable.aestronglyMeasurable (Eventually.of_forall fun t ↦ by
          rw [Real.norm_of_nonneg measureReal_nonneg]
          exact measureReal_mono (Set.smul_set_mono (B.okounkovSlice_subset_okounkovBody v _))
            ((B.isCompact_okounkovBody hbddB).smul _).measure_lt_top.ne)
    refine (hIoc_int.integrable_indicator measurableSet_Ioc).integrableOn.congr_fun
      (fun t ht ↦ ?_) measurableSet_Ioi
    by_cases htC : t ≤ C
    · rw [Set.indicator_of_mem (show t ∈ Set.Ioc 0 C from ⟨ht, htC⟩)]
    · rw [Set.indicator_of_notMem (fun hm : t ∈ Set.Ioc 0 C ↦ htC hm.2)]
      simp [h, B.okounkovSlice_eq_empty_of_lt v hC_B
        (mul_lt_mul_of_pos_left (not_le.mp htC) (Nat.cast_pos.mpr hp1))]
  have hsum_le_B := step_sum_le_integral_Ioi hh_anti (fun _ ↦ measureReal_nonneg) hC_pos hN1 hB_int
  have hj_lt : ∀ j ∈ J, g (s j) - η < h (s j) := fun j hj ↦ by
    have hht : ∀ x ∈ L.thresholdIntegral p ((p : ℝ) * s j), x ∈ F := fun x hx ↦
      (hF_mem x).mpr (L.thresholdIntegral_anti p
        (mul_le_mul_of_nonneg_left (ht₁_lt j (Finset.mem_filter.mp hj).1).le (Nat.cast_nonneg p))
        hx)
    let jSub : {j : ℕ // j ∈ J} := ⟨j, hj⟩
    exact (hq_fn_vol jSub).trans_le (measureReal_mono (scaledLevel_subset_inv_smul_okounkovSlice L v
      p hp1 F hF_small hht (hq_fn_ge jSub)
      (dvd_trans (Finset.dvd_prod_of_mem q_fn (Finset.mem_univ jSub)) hp_dvd))
      ((B.isCompact_okounkovSlice hbddB ((p : ℝ) * s j)).smul _).measure_lt_top.ne)
  have hj_le : ∀ j ∈ Finset.range N, g (s j) - η ≤ h (s j) := fun j hj ↦ by
    by_cases hjj : j ∈ J
    · exact (hj_lt j hjj).le
    · simp only [J, Finset.mem_filter, hj, true_and, not_lt] at hjj
      rw [le_antisymm hjj measureReal_nonneg, zero_sub]
      exact le_trans (neg_nonpos.mpr hη_pos.le) measureReal_nonneg
  have hstrict_sum : ∑ j ∈ Finset.range N, δ_step * (g (s j) - η) <
      ∑ j ∈ Finset.range N, δ_step * h (s j) :=
    Finset.sum_lt_sum (fun j hj ↦ mul_le_mul_of_nonneg_left (hj_le j hj) (div_pos hC_pos hN_pos).le)
      ⟨j₀, hj₀_range, mul_lt_mul_of_pos_left (hj_lt j₀ hj₀) (div_pos hC_pos hN_pos)⟩
  have hsum_split : ∑ j ∈ Finset.range N, δ_step * (g (s j) - η) =
      (∑ j ∈ Finset.range N, δ_step * g (s j)) - C * η := by
    simp_rw [mul_sub, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    congr 1; dsimp [δ_step]; field_simp [hN_pos.ne']
  have hB_lower : L.arakelovVol d - ε < B.arakelovVol d / (p : ℝ) ^ (d + 1) := by
    rw [arakelovVol_div_pow_eq_scaled_integral L v p hp1 F hF_small ⟨C, hC₀, hC⟩ hbdd hgenB]
    have h1 : (∫ t in Set.Ioc 0 C, g t) - δ_step * M - C * η < ∫ t in Set.Ioi 0, h t := by
      linarith [hstep_sum, hsum_split, hstrict_sum, hsum_le_B]
    have h2 := mul_lt_mul_of_pos_left h1 hCd_pos
    have h3 : C_d * (δ_step * M) < ε / 2 := hN_err.trans_le (min_le_left _ _)
    have h4 : C_d * (C * η) = ε / 2 := by dsimp [η]; field_simp [hCd_pos.ne', hC_pos.ne']
    rw [hI_eq]; linarith
  exact ⟨p, hp1, t₁, ht₁_pos, F, hF_small, fun x hx ↦ (hF_mem x).mp hx, hlinB, hbddB, hgenB,
    hB_lower, L.subalgebraGeneratedBy_arakelovVol_le p hp1 F hF_small v ⟨C, hC₀, hC⟩ hbdd hgen⟩

/-- Degree-normalized arithmetic Fujita approximation theorem. -/
theorem exists_finitelyGenerated_subalgebra_normalizedArakelovVol_sub_lt
    (L : NormFilteredGradedAlgebra K A) {d : ℕ} (v : AdmissibleFlagValuation K A d)
    (hlin : L.IsLinearlyBounded) (hbdd : L.HasBoundedBody v)
    (hgen : AddSubgroup.closure (Prod.map id (Nat.cast : ℕ → ℤ) ''
      (v.toAlgebraValuation.seriesSemigroup L.series : Set (Lex (Fin d → ℤ) × ℕ))) = ⊤)
    (hbig : 0 < L.normalizedArakelovVol d) {ε : ℝ} (hε : 0 < ε) :
    ∃ (p : ℕ) (hp : 1 ≤ p) (t₁ : ℝ), 0 < t₁ ∧
      ∃ (F : Finset (L.series p)) (hF : ∀ x ∈ F, x ∈ L.smallIntegralSections p),
        (∀ x ∈ F, x ∈ L.thresholdIntegral p ((p : ℝ) * t₁)) ∧
        (L.subalgebraGeneratedBy p hp F hF).IsLinearlyBounded ∧
        (L.subalgebraGeneratedBy p hp F hF).HasBoundedBody v ∧
        AddSubgroup.closure (Prod.map id (Nat.cast : ℕ → ℤ) ''
          (v.toAlgebraValuation.seriesSemigroup
            (L.subalgebraGeneratedBy p hp F hF).series : Set (Lex (Fin d → ℤ) × ℕ))) = ⊤ ∧
        L.normalizedArakelovVol d - ε <
          (L.subalgebraGeneratedBy p hp F hF).normalizedArakelovVol d / (p : ℝ) ^ (d + 1) ∧
        (L.subalgebraGeneratedBy p hp F hF).normalizedArakelovVol d / (p : ℝ) ^ (d + 1) ≤
          L.normalizedArakelovVol d := by
  have hdK_pos : (0 : ℝ) < Module.finrank ℚ K := by
    exact_mod_cast Module.finrank_pos (R := ℚ) (M := K)
  have hbig' : 0 < L.arakelovVol d := by
    rw [L.normalizedArakelovVol_def] at hbig; exact (div_pos_iff_of_pos_right hdK_pos).mp hbig
  obtain ⟨p, hp, t₁, ht₁, F, hF, hthresh, hlinB, hbddB, hgenB, hlow, hup⟩ :=
    L.exists_finitelyGenerated_subalgebra_arakelovVol_sub_lt v hlin hbdd hgen hbig'
      (mul_pos hdK_pos hε)
  refine ⟨p, hp, t₁, ht₁, F, hF, hthresh, hlinB, hbddB, hgenB, ?_, ?_⟩
  · rw [L.normalizedArakelovVol_def, normalizedArakelovVol_def, div_div,
      mul_comm (Module.finrank ℚ K : ℝ), ← div_div, sub_lt_iff_lt_add,
      div_lt_iff₀ hdK_pos, add_mul, div_mul_cancel₀ _ hdK_pos.ne']; linarith
  · rw [L.normalizedArakelovVol_def, normalizedArakelovVol_def, div_div,
      mul_comm (Module.finrank ℚ K : ℝ), ← div_div, div_le_div_iff_of_pos_right hdK_pos]
    exact hup

end ArithmeticFujita
end NormFilteredGradedAlgebra
end
end AlgebraicGeometry.ArithmeticOkounkovFujita
