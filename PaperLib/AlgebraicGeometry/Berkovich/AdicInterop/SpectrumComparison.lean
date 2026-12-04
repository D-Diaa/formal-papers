/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Normed.Field.WithAbs
public import Mathlib.NumberTheory.Padics.PadicNumbers
public import PaperLib.AlgebraicGeometry.Berkovich.Spectrum
public import PaperLib.AlgebraicGeometry.NonarchimedeanMongeAmpere.BerkovichSpectrum

import TauCeti.Algebra.Order.AbsoluteValue.FractionRing

/-!
# Interoperability Between Bounded Berkovich Spectra

This module constructs the canonical interoperability bridge between the two bounded Berkovich
spectrum carriers in `PaperLib`:
- `_root_.BerkovichSpectrum A` (`PaperLib.AlgebraicGeometry.Berkovich.Spectrum`), consisting of
  bounded ultrametric multiplicative ring seminorms on a seminormed ring `A`, and
- `AlgebraicGeometry.BerkovichSpectrum A`
  (`PaperLib.AlgebraicGeometry.NonarchimedeanMongeAmpere.BerkovichSpectrum`), consisting of all
  bounded multiplicative ring seminorms on `A` (with closed ultrametric locus
  `AlgebraicGeometry.BerkovichSpectrum.ultrametricLocus A`).

All results are proved unconditionally under standard Lean axioms.

## Main definitions

- `AlgebraicGeometry.BerkovichAdicInterop.toAlgGeomSpectrum`,
  `AlgebraicGeometry.BerkovichAdicInterop.toUltrametricLocus`,
  `AlgebraicGeometry.BerkovichAdicInterop.ofUltrametricLocus`,
  `AlgebraicGeometry.BerkovichAdicInterop.ultrametricLocusHomeomorph`: forgetful embedding and
  canonical homeomorphism
  `_root_.BerkovichSpectrum A ≃ₜ AlgebraicGeometry.BerkovichSpectrum.ultrametricLocus A` for every
  seminormed ring `A`.
- `AlgebraicGeometry.BerkovichAdicInterop.spectrumHomeomorph`: canonical pointwise-evaluation
  homeomorphism `_root_.BerkovichSpectrum A ≃ₜ AlgebraicGeometry.BerkovichSpectrum A` for any
  commutative ultrametric seminormed ring `A`.
- `AlgebraicGeometry.BerkovichAdicInterop.quotientAbsVal`,
  `AlgebraicGeometry.BerkovichAdicInterop.residueAbsVal`,
  `AlgebraicGeometry.BerkovichAdicInterop.berkovichResidueAbsVal`,
  `AlgebraicGeometry.BerkovichAdicInterop.algGeomResidueAbsVal`,
  `AlgebraicGeometry.BerkovichAdicInterop.CompletedResidueField`,
  `AlgebraicGeometry.BerkovichAdicInterop.AlgGeomCompletedResidueField`,
  `AlgebraicGeometry.BerkovichAdicInterop.toCompletedResidueField`,
  `AlgebraicGeometry.BerkovichAdicInterop.toAlgGeomCompletedResidueField`,
  `AlgebraicGeometry.BerkovichAdicInterop.completedResidueFieldEquiv`: completed residue-field
  valuations `ℋ(x)`, canonical characters, and their isometric ring isomorphism under
  `spectrumHomeomorph`.
- `AlgebraicGeometry.BerkovichAdicInterop.boundedComap`: contravariant pullback along linearly
  norm-bounded ring homomorphisms.

## Main results

- `AlgebraicGeometry.BerkovichAdicInterop.range_toAlgGeomSpectrum`,
  `AlgebraicGeometry.BerkovichAdicInterop.isClosedEmbedding_toAlgGeomSpectrum`: closed embedding of
  `_root_.BerkovichSpectrum A` into `AlgebraicGeometry.BerkovichSpectrum A` onto the ultrametric
  locus.
- `AlgebraicGeometry.BerkovichAdicInterop.isUltrametric_of_isUltrametricDist`,
  `AlgebraicGeometry.BerkovichAdicInterop.ultrametricLocus_eq_univ_of_isUltrametricDist`,
  `AlgebraicGeometry.BerkovichAdicInterop.evalSeminorm_spectrumHomeomorph`,
  `AlgebraicGeometry.BerkovichAdicInterop.compactSpace_algGeom_iff_berkovich`,
  `AlgebraicGeometry.BerkovichAdicInterop.t2Space_algGeom_iff_berkovich`: automatic
  ultrametricity on commutative ultrametric seminormed rings and topological transfer across
  `spectrumHomeomorph`.
- `AlgebraicGeometry.BerkovichAdicInterop.supportIdeal_eq_bridge`,
  `AlgebraicGeometry.BerkovichAdicInterop.toPrimeSpectrum_spectrumHomeomorph`,
  `AlgebraicGeometry.BerkovichAdicInterop.toValuation_spectrumHomeomorph`,
  `AlgebraicGeometry.BerkovichAdicInterop.toSpv_spectrumHomeomorph`: exact compatibility of prime
  support kernels, Zariski support maps, and Huber valuation-spectrum embeddings.
- `AlgebraicGeometry.BerkovichAdicInterop.norm_completedResidueFieldEquiv`,
  `AlgebraicGeometry.BerkovichAdicInterop.completedResidueFieldEquiv_toCompletedResidueField`:
  isometry and character intertwining for completed residue fields.
- `AlgebraicGeometry.BerkovichAdicInterop.comap_spectrumHomeomorph_natural`,
  `AlgebraicGeometry.BerkovichAdicInterop.comap_spectrumHomeomorph_contractive_natural`,
  `AlgebraicGeometry.BerkovichAdicInterop.comap_spectrumHomeomorph_algHom_natural`: naturality of
  `spectrumHomeomorph` under bounded ring and algebra homomorphisms.

## References

- V. G. Berkovich, *Spectral Theory and Analytic Geometry over Non-Archimedean Fields*,
  Mathematical Surveys and Monographs **33**, American Mathematical Society, 1990 (reprinted
  2012), ISBN 978-0-8218-9020-2, `doi:10.1090/surv/033`.
- V. G. Berkovich, *Étale cohomology for non-Archimedean analytic spaces*, *Publ. Math. IHÉS*
  **78** (1993), 5–161, `doi:10.1007/bf02712916`.
- R. Huber, *Continuous valuations*, *Math. Z.* **212** (1993), 455–477,
  `doi:10.1007/bf02571668`.
- R. Huber, *Étale Cohomology of Rigid Analytic Varieties and Adic Spaces*, Aspects of
  Mathematics **E30**, Vieweg+Teubner, 1996, `doi:10.1007/978-3-663-09991-8`.
- M. Temkin, *Introduction to Berkovich Analytic Spaces*, in *Berkovich Spaces and Applications*,
  Lecture Notes in Math. **2119**, Springer, 2015, 3–66,
  `doi:10.1007/978-3-319-11029-5_1`, `arXiv:1010.2235`.

## Tags

Berkovich spectrum, ultrametric locus, Huber valuation spectrum, completed residue field
-/

public section

open scoped NNReal Topology

namespace AlgebraicGeometry.BerkovichAdicInterop

/-! ### 1. General Seminormed-Ring Embedding and Ultrametric-Locus Homeomorphism -/

section GeneralSeminormedRing

variable (A : Type*) [SeminormedRing A]

/-- Canonical forgetful map embedding `_root_.BerkovichSpectrum A` into
`AlgebraicGeometry.BerkovichSpectrum A` by forgetting ultrametricity while keeping the underlying
bounded `MulRingSeminorm A`. -/
@[expose] def toAlgGeomSpectrum (v : _root_.BerkovichSpectrum A) :
    AlgebraicGeometry.BerkovichSpectrum A :=
  AlgebraicGeometry.BerkovichSpectrum.mk v.toBerkovichSeminorm.toMulRingSeminorm v.le_norm'

/-- Definitional expansion of `toAlgGeomSpectrum`. -/
theorem toAlgGeomSpectrum_def (v : _root_.BerkovichSpectrum A) :
    toAlgGeomSpectrum A v =
      AlgebraicGeometry.BerkovichSpectrum.mk v.toBerkovichSeminorm.toMulRingSeminorm v.le_norm' :=
  rfl

/-- Evaluating `toAlgGeomSpectrum A v` at `a : A` agrees with `v a`. -/
@[simp, grind =]
theorem toAlgGeomSpectrum_apply (v : _root_.BerkovichSpectrum A) (a : A) :
    toAlgGeomSpectrum A v a = v a :=
  rfl

/-- Every point in the image of `toAlgGeomSpectrum A` lies in
`AlgebraicGeometry.BerkovichSpectrum.ultrametricLocus A`. -/
theorem toAlgGeomSpectrum_mem_ultrametricLocus (v : _root_.BerkovichSpectrum A) :
    toAlgGeomSpectrum A v ∈ AlgebraicGeometry.BerkovichSpectrum.ultrametricLocus A :=
  v.toBerkovichSeminorm.map_add_le_max'

/-- Canonical map from `_root_.BerkovichSpectrum A` into the ultrametric locus
`AlgebraicGeometry.BerkovichSpectrum.ultrametricLocus A`. -/
@[expose] def toUltrametricLocus (v : _root_.BerkovichSpectrum A) :
    AlgebraicGeometry.BerkovichSpectrum.ultrametricLocus A :=
  ⟨toAlgGeomSpectrum A v, toAlgGeomSpectrum_mem_ultrametricLocus A v⟩

/-- Definitional expansion of `toUltrametricLocus`. -/
theorem toUltrametricLocus_def (v : _root_.BerkovichSpectrum A) :
    toUltrametricLocus A v = ⟨toAlgGeomSpectrum A v, toAlgGeomSpectrum_mem_ultrametricLocus A v⟩ :=
  rfl

/-- Coercing `toUltrametricLocus A v` to `AlgebraicGeometry.BerkovichSpectrum A` recovers
`toAlgGeomSpectrum A v`. -/
@[simp, grind =]
theorem coe_toUltrametricLocus (v : _root_.BerkovichSpectrum A) :
    (toUltrametricLocus A v : AlgebraicGeometry.BerkovichSpectrum A) = toAlgGeomSpectrum A v :=
  rfl

/-- Canonical inverse map sending an ultrametric point of `AlgebraicGeometry.BerkovichSpectrum A`
to `_root_.BerkovichSpectrum A`. -/
@[expose] def ofUltrametricLocus (w : AlgebraicGeometry.BerkovichSpectrum.ultrametricLocus A) :
    _root_.BerkovichSpectrum A where
  toBerkovichSeminorm := ⟨w.1.toMulRingSeminorm, w.2⟩
  le_norm' := w.1.2

/-- Definitional expansion of `ofUltrametricLocus`. -/
theorem ofUltrametricLocus_def (w : AlgebraicGeometry.BerkovichSpectrum.ultrametricLocus A) :
    ofUltrametricLocus A w = ⟨⟨w.1.toMulRingSeminorm, w.2⟩, w.1.2⟩ :=
  rfl

/-- Evaluating `ofUltrametricLocus A w` at `a : A` agrees with `w.1 a`. -/
@[simp, grind =]
theorem ofUltrametricLocus_apply (w : AlgebraicGeometry.BerkovichSpectrum.ultrametricLocus A)
    (a : A) :
    ofUltrametricLocus A w a = w.1 a :=
  rfl

/-- Canonical pointwise-evaluation homeomorphism between `_root_.BerkovichSpectrum A` and the
ultrametric locus `AlgebraicGeometry.BerkovichSpectrum.ultrametricLocus A` for an arbitrary
seminormed ring `A`. -/
@[expose] def ultrametricLocusHomeomorph :
    _root_.BerkovichSpectrum A ≃ₜ AlgebraicGeometry.BerkovichSpectrum.ultrametricLocus A where
  toFun := toUltrametricLocus A
  invFun := ofUltrametricLocus A
  left_inv _ := _root_.BerkovichSpectrum.ext fun _ ↦ rfl
  right_inv _ := Subtype.ext (AlgebraicGeometry.BerkovichSpectrum.ext fun _ ↦ rfl)
  continuous_toFun :=
    (AlgebraicGeometry.BerkovichSpectrum.continuous_iff.mpr fun a ↦
      _root_.BerkovichSpectrum.continuous_eval a).subtype_mk _
  continuous_invFun :=
    _root_.BerkovichSpectrum.isClosedEmbedding_coe.isInducing.continuous_iff.mpr <|
      continuous_pi fun a ↦
        (AlgebraicGeometry.BerkovichSpectrum.continuous_eval a).comp continuous_subtype_val

/-- Definitional expansion of `ultrametricLocusHomeomorph`. -/
theorem ultrametricLocusHomeomorph_def (v : _root_.BerkovichSpectrum A) :
    ultrametricLocusHomeomorph A v = toUltrametricLocus A v :=
  rfl

/-- Applying `ultrametricLocusHomeomorph A` agrees with `toUltrametricLocus A`. -/
@[simp, grind =]
theorem ultrametricLocusHomeomorph_apply (v : _root_.BerkovichSpectrum A) :
    ultrametricLocusHomeomorph A v = toUltrametricLocus A v :=
  rfl

/-- Applying `(ultrametricLocusHomeomorph A).symm` agrees with `ofUltrametricLocus A`. -/
@[simp, grind =]
theorem ultrametricLocusHomeomorph_symm_apply
    (w : AlgebraicGeometry.BerkovichSpectrum.ultrametricLocus A) :
    (ultrametricLocusHomeomorph A).symm w = ofUltrametricLocus A w :=
  rfl

/-- The range of `toAlgGeomSpectrum A` is precisely
`AlgebraicGeometry.BerkovichSpectrum.ultrametricLocus A`. -/
theorem range_toAlgGeomSpectrum :
    Set.range (toAlgGeomSpectrum A) = AlgebraicGeometry.BerkovichSpectrum.ultrametricLocus A := by
  ext w
  simp only [Set.mem_range]
  refine ⟨?_, fun hw ↦ ⟨ofUltrametricLocus A ⟨w, hw⟩,
    AlgebraicGeometry.BerkovichSpectrum.ext fun _ ↦ rfl⟩⟩
  rintro ⟨v, rfl⟩
  exact toAlgGeomSpectrum_mem_ultrametricLocus A v

/-- `toAlgGeomSpectrum A` is a closed topological embedding of `_root_.BerkovichSpectrum A` into
`AlgebraicGeometry.BerkovichSpectrum A`. -/
theorem isClosedEmbedding_toAlgGeomSpectrum :
    Topology.IsClosedEmbedding (toAlgGeomSpectrum A) :=
  (AlgebraicGeometry.BerkovichSpectrum.isClosed_ultrametricLocus
    (A := A)).isClosedEmbedding_subtypeVal.comp
    (ultrametricLocusHomeomorph A).isClosedEmbedding

end GeneralSeminormedRing

/-! ### 2. Automatic Ultrametricity and Canonical Homeomorphism `spectrumHomeomorph` -/

section UltrametricCommRing

variable {A : Type*} [SeminormedCommRing A] [IsUltrametricDist A]

/-- On any commutative ultrametric seminormed ring `A` (with no assumption `‖(1 : A)‖ ≤ 1`), every
bounded multiplicative ring seminorm `v : AlgebraicGeometry.BerkovichSpectrum A` is automatically
ultrametric. -/
theorem isUltrametric_of_isUltrametricDist (v : AlgebraicGeometry.BerkovichSpectrum A) :
    v.1.IsUltrametric := by
  refine MulRingSeminorm.isUltrametric_of_natCast_le_one fun n ↦ ?_
  change v n ≤ 1
  rcases eq_or_ne n 0 with rfl | hn
  · simp [v.map_zero]
  · by_contra! hgt
    obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt ‖(1 : A)‖ hgt
    have hpow_gt : ‖(1 : A)‖ < v n ^ (k + 1) :=
      hk.trans_le (pow_le_pow_right₀ hgt.le k.le_succ)
    have hpos : 0 < n ^ (k + 1) := pow_pos (Nat.pos_of_ne_zero hn) (k + 1)
    have hna : IsNonarchimedean (norm : A → ℝ) := IsUltrametricDist.norm_add_le_max
    have hle : v n ^ (k + 1) ≤ ‖(1 : A)‖ := by
      calc
        v n ^ (k + 1) = v ((n : A) ^ (k + 1)) := (v.map_pow (n : A) (k + 1)).symm
        _ = v (((n ^ (k + 1) : ℕ) : A)) := by rw [Nat.cast_pow]
        _ ≤ ‖((n ^ (k + 1) : ℕ) : A)‖ := v.apply_le_norm _
        _ = ‖(n ^ (k + 1)) • (1 : A)‖ := by rw [nsmul_one]
        _ ≤ ‖(1 : A)‖ := hna.nsmul_le_of_pos hpos
    exact hpow_gt.not_ge hle

variable (A) in
/-- On any commutative ultrametric seminormed ring `A`, the ultrametric locus coincides with the
entire Berkovich spectrum `AlgebraicGeometry.BerkovichSpectrum A`. -/
theorem ultrametricLocus_eq_univ_of_isUltrametricDist :
    AlgebraicGeometry.BerkovichSpectrum.ultrametricLocus A = Set.univ :=
  Set.eq_univ_of_forall isUltrametric_of_isUltrametricDist

variable (A) in
/-- Canonical pointwise-evaluation homeomorphism
`_root_.BerkovichSpectrum A ≃ₜ AlgebraicGeometry.BerkovichSpectrum A` for any commutative
ultrametric seminormed ring `A`. -/
@[expose] def spectrumHomeomorph :
    _root_.BerkovichSpectrum A ≃ₜ AlgebraicGeometry.BerkovichSpectrum A where
  toFun := toAlgGeomSpectrum A
  invFun w := ofUltrametricLocus A ⟨w, isUltrametric_of_isUltrametricDist w⟩
  left_inv _ := _root_.BerkovichSpectrum.ext fun _ ↦ rfl
  right_inv _ := AlgebraicGeometry.BerkovichSpectrum.ext fun _ ↦ rfl
  continuous_toFun := (isClosedEmbedding_toAlgGeomSpectrum A).continuous
  continuous_invFun :=
    _root_.BerkovichSpectrum.isClosedEmbedding_coe.isInducing.continuous_iff.mpr <|
      continuous_pi fun a ↦ AlgebraicGeometry.BerkovichSpectrum.continuous_eval a

/-- Definitional expansion of `spectrumHomeomorph`. -/
theorem spectrumHomeomorph_def (v : _root_.BerkovichSpectrum A) :
    spectrumHomeomorph A v = toAlgGeomSpectrum A v :=
  rfl

/-- Evaluating `spectrumHomeomorph A v` at `a : A` recovers `v a`. -/
@[simp, grind =]
theorem evalSeminorm_spectrumHomeomorph (v : _root_.BerkovichSpectrum A) (a : A) :
    spectrumHomeomorph A v a = v a :=
  rfl

/-- Evaluating `(spectrumHomeomorph A).symm w` at `a : A` recovers `w a`. -/
@[simp, grind =]
theorem evalSeminorm_spectrumHomeomorph_symm (w : AlgebraicGeometry.BerkovichSpectrum A) (a : A) :
    (spectrumHomeomorph A).symm w a = w a :=
  rfl

/-- `toAlgGeomSpectrum A` agrees pointwise with `spectrumHomeomorph A` on any commutative
ultrametric seminormed ring `A`. -/
@[simp, grind =]
theorem toAlgGeomSpectrum_eq_spectrumHomeomorph (v : _root_.BerkovichSpectrum A) :
    toAlgGeomSpectrum A v = spectrumHomeomorph A v :=
  rfl

/-- A subset `S ⊆ _root_.BerkovichSpectrum A` is compact if and only if its image under
`spectrumHomeomorph A` is compact in `AlgebraicGeometry.BerkovichSpectrum A`. -/
theorem isCompact_image_spectrumHomeomorph_iff (S : Set (_root_.BerkovichSpectrum A)) :
    IsCompact (spectrumHomeomorph A '' S) ↔ IsCompact S :=
  (spectrumHomeomorph A).isCompact_image

/-- A subset `S ⊆ _root_.BerkovichSpectrum A` is closed if and only if its image under
`spectrumHomeomorph A` is closed in `AlgebraicGeometry.BerkovichSpectrum A`. -/
theorem isClosed_image_spectrumHomeomorph_iff (S : Set (_root_.BerkovichSpectrum A)) :
    IsClosed (spectrumHomeomorph A '' S) ↔ IsClosed S :=
  (spectrumHomeomorph A).isClosed_image

/-- A subset `S ⊆ _root_.BerkovichSpectrum A` is open if and only if its image under
`spectrumHomeomorph A` is open in `AlgebraicGeometry.BerkovichSpectrum A`. -/
theorem isOpen_image_spectrumHomeomorph_iff (S : Set (_root_.BerkovichSpectrum A)) :
    IsOpen (spectrumHomeomorph A '' S) ↔ IsOpen S :=
  (spectrumHomeomorph A).isOpen_image

/-- Compactness transfers across `spectrumHomeomorph A`. -/
theorem compactSpace_algGeom_iff_berkovich :
    CompactSpace (AlgebraicGeometry.BerkovichSpectrum A) ↔
      CompactSpace (_root_.BerkovichSpectrum A) :=
  ⟨fun _ ↦ (spectrumHomeomorph A).symm.compactSpace, fun _ ↦ (spectrumHomeomorph A).compactSpace⟩

/-- Hausdorffness transfers across `spectrumHomeomorph A`. -/
theorem t2Space_algGeom_iff_berkovich :
    T2Space (AlgebraicGeometry.BerkovichSpectrum A) ↔
      T2Space (_root_.BerkovichSpectrum A) :=
  ⟨fun _ ↦ (spectrumHomeomorph A).isEmbedding.t2Space,
    fun _ ↦ (spectrumHomeomorph A).symm.isEmbedding.t2Space⟩

end UltrametricCommRing

/-! ### 3. Prime Support Kernels and Huber Valuation Spectrum Compatibility -/

section SupportAndSpv

variable {A : Type*} [SeminormedCommRing A]

/-- The support ideal of `toAlgGeomSpectrum A v` coincides with `v.toBerkovichSeminorm.supp`. -/
@[simp, grind =]
theorem supportIdeal_toAlgGeomSpectrum (v : _root_.BerkovichSpectrum A) :
    (toAlgGeomSpectrum A v).suppIdeal = v.toBerkovichSeminorm.supp := by
  ext a
  simp

/-- The Zariski support map on `AlgebraicGeometry.BerkovichSpectrum A` agrees with
`BerkovichSeminorm.toPrimeSpectrum` along `toAlgGeomSpectrum A`. -/
@[simp, grind =]
theorem toPrimeSpectrum_toAlgGeomSpectrum (v : _root_.BerkovichSpectrum A) :
    AlgebraicGeometry.BerkovichSpectrum.toPrimeSpectrum (toAlgGeomSpectrum A v) =
      v.toBerkovichSeminorm.toPrimeSpectrum :=
  PrimeSpectrum.ext (supportIdeal_toAlgGeomSpectrum v)

/-- The `ℝ≥0`-valued valuation of `toAlgGeomSpectrum A v` equals
`v.toBerkovichSeminorm.toValuation`. -/
theorem toValuation_toAlgGeomSpectrum (v : _root_.BerkovichSpectrum A) :
    (toAlgGeomSpectrum A v).toValuation (toAlgGeomSpectrum_mem_ultrametricLocus A v) =
      v.toBerkovichSeminorm.toValuation :=
  Valuation.ext fun _ ↦ Subtype.ext rfl

/-- The Huber valuation-spectrum point of `toAlgGeomSpectrum A v` equals
`v.toBerkovichSeminorm.toValuationSpectrum`. -/
theorem toSpv_toAlgGeomSpectrum (v : _root_.BerkovichSpectrum A) :
    (toAlgGeomSpectrum A v).toSpv (toAlgGeomSpectrum_mem_ultrametricLocus A v) =
      v.toBerkovichSeminorm.toValuationSpectrum := by
  rw [AlgebraicGeometry.BerkovichSpectrum.toSpv_def, toValuation_toAlgGeomSpectrum,
    BerkovichSeminorm.toValuationSpectrum_def]

variable [IsUltrametricDist A]

/-- Under `spectrumHomeomorph A`, the prime support ideal in `AlgebraicGeometry.BerkovichSpectrum A`
coincides with the prime support ideal `v.toBerkovichSeminorm.supp` in
`_root_.BerkovichSpectrum A`. -/
@[simp, grind =]
theorem supportIdeal_eq_bridge (v : _root_.BerkovichSpectrum A) :
    (spectrumHomeomorph A v).suppIdeal = v.toBerkovichSeminorm.supp :=
  supportIdeal_toAlgGeomSpectrum v

/-- Under `spectrumHomeomorph A`, the Zariski support point in `PrimeSpectrum A` coincides with
`v.toBerkovichSeminorm.toPrimeSpectrum`. -/
@[simp, grind =]
theorem toPrimeSpectrum_spectrumHomeomorph (v : _root_.BerkovichSpectrum A) :
    AlgebraicGeometry.BerkovichSpectrum.toPrimeSpectrum (spectrumHomeomorph A v) =
      v.toBerkovichSeminorm.toPrimeSpectrum :=
  PrimeSpectrum.ext (supportIdeal_eq_bridge v)

/-- Under `spectrumHomeomorph A`, the induced `ℝ≥0`-valued valuation coincides with
`v.toBerkovichSeminorm.toValuation`. -/
theorem toValuation_spectrumHomeomorph (v : _root_.BerkovichSpectrum A) :
    (spectrumHomeomorph A v).toValuation
      (AlgebraicGeometry.BerkovichSpectrum.mem_ultrametricLocus_iff.mpr
        (isUltrametric_of_isUltrametricDist (spectrumHomeomorph A v))) =
      v.toBerkovichSeminorm.toValuation :=
  Valuation.ext fun _ ↦ Subtype.ext rfl

/-- Under `spectrumHomeomorph A`, the induced point of Huber's valuation spectrum `Spv A` coincides
with `v.toBerkovichSeminorm.toValuationSpectrum`. -/
theorem toSpv_spectrumHomeomorph (v : _root_.BerkovichSpectrum A) :
    (spectrumHomeomorph A v).toSpv
      (AlgebraicGeometry.BerkovichSpectrum.mem_ultrametricLocus_iff.mpr
        (isUltrametric_of_isUltrametricDist (spectrumHomeomorph A v))) =
      v.toBerkovichSeminorm.toValuationSpectrum := by
  rw [AlgebraicGeometry.BerkovichSpectrum.toSpv_def, toValuation_spectrumHomeomorph,
    BerkovichSeminorm.toValuationSpectrum_def]

end SupportAndSpv

/-! ### 4. Completed Residue-Field Valuations and Isometric Identification -/

section CompletedResidueFields

variable {A : Type*} [CommRing A]

private theorem mulRingSeminorm_eq_of_sub_eq_zero (p : MulRingSeminorm A) {a b : A}
    (hab : p (a - b) = 0) : p a = p b := by
  have h1 : p a ≤ p b := by
    calc
      p a = p ((a - b) + b) := by rw [sub_add_cancel]
      _ ≤ p (a - b) + p b := map_add_le_add p (a - b) b
      _ = p b := by rw [hab, zero_add]
  have h2 : p b ≤ p a := by
    have hba : p (b - a) = 0 := by rw [← neg_sub a b, map_neg_eq_map, hab]
    calc
      p b = p ((b - a) + a) := by rw [sub_add_cancel]
      _ ≤ p (b - a) + p a := map_add_le_add p (b - a) a
      _ = p a := by rw [hba, zero_add]
  exact le_antisymm h1 h2

/-- The real absolute value on the quotient domain `A ⧸ I` induced by a multiplicative ring
seminorm `p : MulRingSeminorm A` whose kernel is `I`. -/
@[expose] def quotientAbsVal (p : MulRingSeminorm A) (I : Ideal A) (hI : ∀ a : A, a ∈ I ↔ p a = 0) :
    AbsoluteValue (A ⧸ I) ℝ where
  toFun x := Quotient.liftOn' x (fun a ↦ p a) fun a b hab ↦ by
    have hsub : -a + b ∈ I := QuotientAddGroup.leftRel_apply.mp hab
    have hsub' : a - b ∈ I := by
      have hneg := I.neg_mem hsub
      simpa only [neg_add, neg_neg, sub_eq_add_neg] using hneg
    exact mulRingSeminorm_eq_of_sub_eq_zero p ((hI (a - b)).mp hsub')
  map_mul' x y := Quotient.inductionOn₂' x y fun a b ↦ map_mul p a b
  nonneg' x := Quotient.inductionOn' x fun a ↦ apply_nonneg p a
  eq_zero' x := Quotient.inductionOn' x fun a ↦ by
    change p a = 0 ↔ Ideal.Quotient.mk I a = 0
    rw [Ideal.Quotient.eq_zero_iff_mem, hI]
  add_le' x y := Quotient.inductionOn₂' x y fun a b ↦ map_add_le_add p a b

/-- Evaluating `quotientAbsVal p I hI` at `Ideal.Quotient.mk I a` yields `p a`. -/
@[simp, grind =]
theorem quotientAbsVal_mk (p : MulRingSeminorm A) (I : Ideal A) (hI : ∀ a : A, a ∈ I ↔ p a = 0)
    (a : A) :
    quotientAbsVal p I hI (Ideal.Quotient.mk I a) = p a :=
  rfl

/-- If `p : MulRingSeminorm A` is ultrametric, then `quotientAbsVal p I hI` is non-Archimedean. -/
theorem isNonarchimedean_quotientAbsVal (p : MulRingSeminorm A) (I : Ideal A)
    (hI : ∀ a : A, a ∈ I ↔ p a = 0) (hp : p.IsUltrametric) :
    IsNonarchimedean (quotientAbsVal p I hI) :=
  fun x y ↦ Quotient.inductionOn₂' x y fun a b ↦ by
    change p (a + b) ≤ max (p a) (p b)
    exact hp a b

/-- The canonical real absolute value on the algebraic residue field `FractionRing (A ⧸ I)`
associated to a multiplicative ring seminorm `p` with prime kernel `I`. -/
noncomputable def residueAbsVal (p : MulRingSeminorm A) (I : Ideal A) [I.IsPrime]
    (hI : ∀ a : A, a ∈ I ↔ p a = 0) :
    AbsoluteValue (FractionRing (A ⧸ I)) ℝ :=
  TauCeti.fractionRingAbsoluteValue (FractionRing (A ⧸ I)) (quotientAbsVal p I hI)

/-- Evaluating `residueAbsVal p I hI` on the canonical image of `a : A` in `FractionRing (A ⧸ I)`
yields `p a`. -/
@[simp, grind =]
theorem residueAbsVal_algebraMap_mk (p : MulRingSeminorm A) (I : Ideal A) [I.IsPrime]
    (hI : ∀ a : A, a ∈ I ↔ p a = 0) (a : A) :
    residueAbsVal p I hI (algebraMap (A ⧸ I) (FractionRing (A ⧸ I)) (Ideal.Quotient.mk I a)) =
      p a := by
  unfold residueAbsVal
  rw [TauCeti.fractionRingAbsoluteValue_algebraMap, quotientAbsVal_mk]

/-- If `p` is ultrametric, then `residueAbsVal p I hI` is non-Archimedean on
`FractionRing (A ⧸ I)`. -/
theorem isNonarchimedean_residueAbsVal (p : MulRingSeminorm A) (I : Ideal A) [I.IsPrime]
    (hI : ∀ a : A, a ∈ I ↔ p a = 0) (hp : p.IsUltrametric) :
    IsNonarchimedean (residueAbsVal p I hI) :=
  TauCeti.isNonarchimedean_fractionRingAbsoluteValue (FractionRing (A ⧸ I))
    (quotientAbsVal p I hI) (isNonarchimedean_quotientAbsVal p I hI hp)

end CompletedResidueFields

section SpectrumCompletedResidueFields

variable {A : Type*} [SeminormedCommRing A]

/-- The real absolute value on `FractionRing (A ⧸ v.toBerkovichSeminorm.supp)` induced by a point
`v : _root_.BerkovichSpectrum A`. -/
noncomputable def berkovichResidueAbsVal (v : _root_.BerkovichSpectrum A) :
    AbsoluteValue (FractionRing (A ⧸ v.toBerkovichSeminorm.supp)) ℝ :=
  residueAbsVal v.toBerkovichSeminorm.toMulRingSeminorm v.toBerkovichSeminorm.supp
    fun _ ↦ BerkovichSeminorm.mem_supp_iff

/-- Evaluating `berkovichResidueAbsVal v` on the canonical image of `a : A` yields `v a`. -/
@[simp, grind =]
theorem berkovichResidueAbsVal_mk (v : _root_.BerkovichSpectrum A) (a : A) :
    berkovichResidueAbsVal v
      (algebraMap (A ⧸ v.toBerkovichSeminorm.supp)
        (FractionRing (A ⧸ v.toBerkovichSeminorm.supp))
        (Ideal.Quotient.mk v.toBerkovichSeminorm.supp a)) = v a :=
  residueAbsVal_algebraMap_mk _ _ _ a

/-- `berkovichResidueAbsVal v` is always non-Archimedean. -/
theorem isNonarchimedean_berkovichResidueAbsVal (v : _root_.BerkovichSpectrum A) :
    IsNonarchimedean (berkovichResidueAbsVal v) :=
  isNonarchimedean_residueAbsVal _ _ _ v.toBerkovichSeminorm.map_add_le_max'

/-- Berkovich's completed residue field `ℋ(v)` at a point `v : _root_.BerkovichSpectrum A`. -/
abbrev CompletedResidueField (v : _root_.BerkovichSpectrum A) : Type _ :=
  (berkovichResidueAbsVal v).Completion

/-- The canonical bounded character `A →+* CompletedResidueField v`. -/
noncomputable def toCompletedResidueField (v : _root_.BerkovichSpectrum A) :
    A →+* CompletedResidueField v :=
  (algebraMap (FractionRing (A ⧸ v.toBerkovichSeminorm.supp)) (CompletedResidueField v)).comp
    ((algebraMap (A ⧸ v.toBerkovichSeminorm.supp)
      (FractionRing (A ⧸ v.toBerkovichSeminorm.supp))).comp
      (Ideal.Quotient.mk v.toBerkovichSeminorm.supp))

/-- The norm of `toCompletedResidueField v a` in `ℋ(v)` equals `v a`. -/
@[simp, grind =]
theorem norm_toCompletedResidueField (v : _root_.BerkovichSpectrum A) (a : A) :
    ‖toCompletedResidueField v a‖ = v a := by
  unfold toCompletedResidueField
  simp only [RingHom.comp_apply, AbsoluteValue.Completion.algebraMap_def,
    AbsoluteValue.Completion.norm_coe]
  change berkovichResidueAbsVal v
    (algebraMap (A ⧸ v.toBerkovichSeminorm.supp)
      (FractionRing (A ⧸ v.toBerkovichSeminorm.supp))
      (Ideal.Quotient.mk v.toBerkovichSeminorm.supp a)) = v a
  exact berkovichResidueAbsVal_mk v a

/-- The real absolute value on `FractionRing (A ⧸ w.suppIdeal)` induced by a point
`w : AlgebraicGeometry.BerkovichSpectrum A`. -/
noncomputable def algGeomResidueAbsVal (w : AlgebraicGeometry.BerkovichSpectrum A) :
    AbsoluteValue (FractionRing (A ⧸ w.suppIdeal)) ℝ :=
  residueAbsVal w.toMulRingSeminorm w.suppIdeal
    fun a ↦ AlgebraicGeometry.BerkovichSpectrum.mem_suppIdeal_iff w a

/-- Evaluating `algGeomResidueAbsVal w` on the canonical image of `a : A` yields `w a`. -/
@[simp, grind =]
theorem algGeomResidueAbsVal_mk (w : AlgebraicGeometry.BerkovichSpectrum A) (a : A) :
    algGeomResidueAbsVal w
      (algebraMap (A ⧸ w.suppIdeal) (FractionRing (A ⧸ w.suppIdeal))
        (Ideal.Quotient.mk w.suppIdeal a)) = w a :=
  residueAbsVal_algebraMap_mk _ _ _ a

/-- Berkovich's completed residue field `ℋ(w)` at `w : AlgebraicGeometry.BerkovichSpectrum A`. -/
abbrev AlgGeomCompletedResidueField (w : AlgebraicGeometry.BerkovichSpectrum A) : Type _ :=
  (algGeomResidueAbsVal w).Completion

/-- The canonical bounded character `A →+* AlgGeomCompletedResidueField w`. -/
noncomputable def toAlgGeomCompletedResidueField (w : AlgebraicGeometry.BerkovichSpectrum A) :
    A →+* AlgGeomCompletedResidueField w :=
  (algebraMap (FractionRing (A ⧸ w.suppIdeal)) (AlgGeomCompletedResidueField w)).comp
    ((algebraMap (A ⧸ w.suppIdeal) (FractionRing (A ⧸ w.suppIdeal))).comp
      (Ideal.Quotient.mk w.suppIdeal))

/-- The norm of `toAlgGeomCompletedResidueField w a` in `ℋ(w)` equals `w a`. -/
@[simp, grind =]
theorem norm_toAlgGeomCompletedResidueField (w : AlgebraicGeometry.BerkovichSpectrum A) (a : A) :
    ‖toAlgGeomCompletedResidueField w a‖ = w a := by
  unfold toAlgGeomCompletedResidueField
  simp only [RingHom.comp_apply, AbsoluteValue.Completion.algebraMap_def,
    AbsoluteValue.Completion.norm_coe]
  change algGeomResidueAbsVal w
    (algebraMap (A ⧸ w.suppIdeal) (FractionRing (A ⧸ w.suppIdeal))
      (Ideal.Quotient.mk w.suppIdeal a)) = w a
  exact algGeomResidueAbsVal_mk w a

variable [IsUltrametricDist A]

private noncomputable def residueFieldRingEquiv (v : _root_.BerkovichSpectrum A) :
    FractionRing (A ⧸ v.toBerkovichSeminorm.supp) ≃+*
      FractionRing (A ⧸ (spectrumHomeomorph A v).suppIdeal) :=
  IsFractionRing.ringEquivOfRingEquiv
    (Ideal.quotEquivOfEq (supportIdeal_eq_bridge v).symm)

private theorem residueFieldRingEquiv_preserves_absVal (v : _root_.BerkovichSpectrum A)
    (x : FractionRing (A ⧸ v.toBerkovichSeminorm.supp)) :
    algGeomResidueAbsVal (spectrumHomeomorph A v) (residueFieldRingEquiv v x) =
      berkovichResidueAbsVal v x := by
  have hcomp :
      (algGeomResidueAbsVal (spectrumHomeomorph A v)).comp
        (f := (residueFieldRingEquiv v :
          FractionRing (A ⧸ v.toBerkovichSeminorm.supp) →+*
            FractionRing (A ⧸ (spectrumHomeomorph A v).suppIdeal)))
        (residueFieldRingEquiv v).injective = berkovichResidueAbsVal v := by
    refine TauCeti.fractionRingAbsoluteValue_unique (FractionRing (A ⧸ v.toBerkovichSeminorm.supp))
      (quotientAbsVal v.toBerkovichSeminorm.toMulRingSeminorm v.toBerkovichSeminorm.supp
        fun _ ↦ BerkovichSeminorm.mem_supp_iff) _ fun q ↦ ?_
    induction q using Quotient.inductionOn' with
    | h a =>
      change algGeomResidueAbsVal (spectrumHomeomorph A v)
        (residueFieldRingEquiv v
          (algebraMap (A ⧸ v.toBerkovichSeminorm.supp)
            (FractionRing (A ⧸ v.toBerkovichSeminorm.supp))
            (Ideal.Quotient.mk v.toBerkovichSeminorm.supp a))) = v a
      unfold residueFieldRingEquiv
      rw [IsFractionRing.ringEquivOfRingEquiv_algebraMap, Ideal.quotEquivOfEq_mk,
        algGeomResidueAbsVal_mk, evalSeminorm_spectrumHomeomorph]
  exact congrArg (fun f : AbsoluteValue _ ℝ ↦ f x) hcomp

private noncomputable def withAbsEquiv (v : _root_.BerkovichSpectrum A) :
    WithAbs (berkovichResidueAbsVal v) ≃+*
      WithAbs (algGeomResidueAbsVal (spectrumHomeomorph A v)) :=
  ((WithAbs.equiv (berkovichResidueAbsVal v)).trans (residueFieldRingEquiv v)).trans
    (WithAbs.equiv (algGeomResidueAbsVal (spectrumHomeomorph A v))).symm

private theorem isometry_withAbsEquiv (v : _root_.BerkovichSpectrum A) :
    Isometry (withAbsEquiv v) := by
  refine AddMonoidHomClass.isometry_of_norm (withAbsEquiv v) fun x ↦ ?_
  change algGeomResidueAbsVal (spectrumHomeomorph A v)
    (residueFieldRingEquiv v (WithAbs.equiv (berkovichResidueAbsVal v) x)) =
      berkovichResidueAbsVal v (WithAbs.equiv (berkovichResidueAbsVal v) x)
  exact residueFieldRingEquiv_preserves_absVal v _

private theorem isometry_withAbsEquiv_symm (v : _root_.BerkovichSpectrum A) :
    Isometry (withAbsEquiv v).symm := by
  refine AddMonoidHomClass.isometry_of_norm (withAbsEquiv v).symm fun y ↦ ?_
  have h := (isometry_withAbsEquiv v).norm_map_of_map_zero (map_zero _) ((withAbsEquiv v).symm y)
  simpa only [RingEquiv.apply_symm_apply] using h.symm

/-- Under `spectrumHomeomorph A`, the completed residue fields `CompletedResidueField v` and
`AlgGeomCompletedResidueField (spectrumHomeomorph A v)` are canonically ring-isomorphic. -/
noncomputable def completedResidueFieldEquiv (v : _root_.BerkovichSpectrum A) :
    CompletedResidueField v ≃+* AlgGeomCompletedResidueField (spectrumHomeomorph A v) :=
  (AbsoluteValue.Completion.equiv (berkovichResidueAbsVal v)).trans <|
    (UniformSpace.Completion.mapRingEquiv (withAbsEquiv v)
      (isometry_withAbsEquiv v).continuous (isometry_withAbsEquiv_symm v).continuous).trans
      (AbsoluteValue.Completion.equiv (algGeomResidueAbsVal (spectrumHomeomorph A v))).symm

private theorem continuous_completedResidueFieldEquiv (v : _root_.BerkovichSpectrum A) :
    Continuous (completedResidueFieldEquiv v) := by
  have hfun : (completedResidueFieldEquiv v :
      CompletedResidueField v → AlgGeomCompletedResidueField (spectrumHomeomorph A v)) =
      (AbsoluteValue.Completion.ofCompletion
        (v := algGeomResidueAbsVal (spectrumHomeomorph A v))) ∘
        UniformSpace.Completion.map (withAbsEquiv v) ∘
        (AbsoluteValue.Completion.toCompletion (v := berkovichResidueAbsVal v)) := by
    funext x
    unfold completedResidueFieldEquiv
    simp only [RingEquiv.trans_apply, Function.comp_apply,
      AbsoluteValue.Completion.equiv_apply, AbsoluteValue.Completion.equiv_symm_apply,
      UniformSpace.Completion.mapRingEquiv_apply]
  rw [hfun]
  exact (AbsoluteValue.Completion.continuous_ofCompletion
    (algGeomResidueAbsVal (spectrumHomeomorph A v))).comp <|
    (UniformSpace.Completion.continuous_map).comp
      (AbsoluteValue.Completion.continuous_toCompletion (berkovichResidueAbsVal v))

/-- `completedResidueFieldEquiv v` is an isometry of completed residue fields. -/
@[simp, grind =]
theorem norm_completedResidueFieldEquiv (v : _root_.BerkovichSpectrum A)
    (z : CompletedResidueField v) :
    ‖completedResidueFieldEquiv v z‖ = ‖z‖ := by
  have hclosed : IsClosed {x : CompletedResidueField v |
      ‖completedResidueFieldEquiv v x‖ = ‖x‖} :=
    isClosed_eq (continuous_norm.comp (continuous_completedResidueFieldEquiv v)) continuous_norm
  refine AbsoluteValue.Completion.induction_on z hclosed fun x ↦ ?_
  unfold completedResidueFieldEquiv
  simp only [RingEquiv.trans_apply, AbsoluteValue.Completion.equiv_apply,
    AbsoluteValue.Completion.equiv_symm_apply, AbsoluteValue.Completion.toCompletion_coe,
    UniformSpace.Completion.mapRingEquiv_apply,
    UniformSpace.Completion.map_coe (isometry_withAbsEquiv v).uniformContinuous,
    AbsoluteValue.Completion.ofCompletion_coe, AbsoluteValue.Completion.norm_coe]
  exact residueFieldRingEquiv_preserves_absVal v x.ofAbs

/-- `completedResidueFieldEquiv v` intertwines the canonical characters from `A`. -/
@[simp, grind =]
theorem completedResidueFieldEquiv_toCompletedResidueField (v : _root_.BerkovichSpectrum A)
    (a : A) :
    completedResidueFieldEquiv v (toCompletedResidueField v a) =
      toAlgGeomCompletedResidueField (spectrumHomeomorph A v) a := by
  unfold completedResidueFieldEquiv toCompletedResidueField toAlgGeomCompletedResidueField
  simp only [RingHom.comp_apply, AbsoluteValue.Completion.algebraMap_def,
    RingEquiv.trans_apply, AbsoluteValue.Completion.equiv_apply,
    AbsoluteValue.Completion.equiv_symm_apply, AbsoluteValue.Completion.toCompletion_coe,
    UniformSpace.Completion.mapRingEquiv_apply,
    UniformSpace.Completion.map_coe (isometry_withAbsEquiv v).uniformContinuous,
    AbsoluteValue.Completion.ofCompletion_coe]
  congr 1
  unfold withAbsEquiv residueFieldRingEquiv
  change WithAbs.toAbs _
    (IsFractionRing.ringEquivOfRingEquiv
      (Ideal.quotEquivOfEq (supportIdeal_eq_bridge v).symm)
      (algebraMap (A ⧸ v.toBerkovichSeminorm.supp)
        (FractionRing (A ⧸ v.toBerkovichSeminorm.supp))
        (Ideal.Quotient.mk v.toBerkovichSeminorm.supp a))) =
    WithAbs.toAbs _
      (algebraMap (A ⧸ (spectrumHomeomorph A v).suppIdeal)
        (FractionRing (A ⧸ (spectrumHomeomorph A v).suppIdeal))
        (Ideal.Quotient.mk (spectrumHomeomorph A v).suppIdeal a))
  rw [IsFractionRing.ringEquivOfRingEquiv_algebraMap, Ideal.quotEquivOfEq_mk]

/-- Under `spectrumHomeomorph A`, the completed residue-field valuations of any `a : A` agree. -/
theorem completedResidueField_norm_bridge (v : _root_.BerkovichSpectrum A) (a : A) :
    ‖toAlgGeomCompletedResidueField (spectrumHomeomorph A v) a‖ =
      ‖toCompletedResidueField v a‖ := by
  rw [norm_toAlgGeomCompletedResidueField, norm_toCompletedResidueField,
    evalSeminorm_spectrumHomeomorph]

end SpectrumCompletedResidueFields

/-! ### 5. Contravariant Functoriality Under Bounded Homomorphisms -/

section BoundedFunctoriality

variable {A B C : Type*} [SeminormedRing A] [SeminormedRing B] [SeminormedRing C]

/-- Contravariant functorial pullback `C(_root_.BerkovichSpectrum B, _root_.BerkovichSpectrum A)`
along any linearly norm-bounded ring homomorphism `φ : A →+* B`
(`∃ C > 0, ∀ a, ‖φ a‖ ≤ C * ‖a‖`), sharpening the bound constant to `1` via multiplicativity. -/
@[expose] def boundedComap (φ : A →+* B) (hφ : ∃ C > (0 : ℝ), ∀ a : A, ‖φ a‖ ≤ C * ‖a‖) :
    C(_root_.BerkovichSpectrum B, _root_.BerkovichSpectrum A) where
  toFun v :=
    { toBerkovichSeminorm := v.toBerkovichSeminorm.comap φ
      le_norm' := (v.toBerkovichSeminorm.comap φ).toMulRingSeminorm.le_norm_of_le_mul_norm <| by
        obtain ⟨M, hM_pos, hM⟩ := hφ
        exact ⟨M, hM_pos, fun a ↦ (v.le_norm (φ a)).trans (hM a)⟩ }
  continuous_toFun :=
    _root_.BerkovichSpectrum.isClosedEmbedding_toBerkovichSeminorm.isInducing.continuous_iff.mpr <|
      (BerkovichSeminorm.continuous_comap φ).comp
        _root_.BerkovichSpectrum.continuous_toBerkovichSeminorm

/-- Evaluating `boundedComap φ hφ v` at `a : A` yields `v (φ a)`. -/
@[simp, grind =]
theorem boundedComap_apply (φ : A →+* B) (hφ : ∃ C > (0 : ℝ), ∀ a : A, ‖φ a‖ ≤ C * ‖a‖)
    (v : _root_.BerkovichSpectrum B) (a : A) :
    boundedComap φ hφ v a = v (φ a) :=
  rfl

/-- Pullback along the identity homomorphism is the identity continuous map. -/
@[simp, grind =]
theorem boundedComap_id (hφ : ∃ C > (0 : ℝ), ∀ a : A, ‖(RingHom.id A) a‖ ≤ C * ‖a‖) :
    boundedComap (RingHom.id A) hφ = ContinuousMap.id (_root_.BerkovichSpectrum A) := by
  ext v a
  rfl

/-- Contravariant composition law `(ψ ∘ φ)^* = φ^* ∘ ψ^*` for `boundedComap`. -/
theorem boundedComap_comp (φ : A →+* B) (ψ : B →+* C)
    (hφ : ∃ C₁ > (0 : ℝ), ∀ a : A, ‖φ a‖ ≤ C₁ * ‖a‖)
    (hψ : ∃ C₂ > (0 : ℝ), ∀ b : B, ‖ψ b‖ ≤ C₂ * ‖b‖)
    (hψφ : ∃ C₀ > (0 : ℝ), ∀ a : A, ‖(ψ.comp φ) a‖ ≤ C₀ * ‖a‖) :
    boundedComap (ψ.comp φ) hψφ = (boundedComap φ hφ).comp (boundedComap ψ hψ) := by
  ext v a
  rfl

/-- For a contractive ring homomorphism `φ : A →+* B` (`∀ a, ‖φ a‖ ≤ ‖a‖`), `boundedComap` agrees
with `_root_.BerkovichSpectrum.comap`. -/
@[simp, grind =]
theorem boundedComap_eq_comap (φ : A →+* B) (hφ : ∀ a : A, ‖φ a‖ ≤ ‖a‖)
    (v : _root_.BerkovichSpectrum B) :
    boundedComap φ ⟨1, zero_lt_one, fun a ↦ by simpa only [one_mul] using hφ a⟩ v =
      _root_.BerkovichSpectrum.comap φ hφ v :=
  _root_.BerkovichSpectrum.ext fun _ ↦ rfl

/-- Naturality of `toAlgGeomSpectrum` with respect to bounded ring homomorphisms on arbitrary
seminormed rings. -/
theorem comap_toAlgGeomSpectrum_natural (φ : A →+* B)
    (hφ : ∃ C > (0 : ℝ), ∀ a : A, ‖φ a‖ ≤ C * ‖a‖) (v : _root_.BerkovichSpectrum B) :
    AlgebraicGeometry.BerkovichSpectrum.comap φ hφ (toAlgGeomSpectrum B v) =
      toAlgGeomSpectrum A (boundedComap φ hφ v) :=
  AlgebraicGeometry.BerkovichSpectrum.ext fun _ ↦ rfl

end BoundedFunctoriality

section UltrametricFunctoriality

variable {A B : Type*} [SeminormedCommRing A] [IsUltrametricDist A]
  [SeminormedCommRing B] [IsUltrametricDist B]

/-- Naturality of `spectrumHomeomorph` with respect to contravariant pullback along any bounded
ring homomorphism `φ : A →+* B`. -/
theorem comap_spectrumHomeomorph_natural (φ : A →+* B)
    (hφ : ∃ C > (0 : ℝ), ∀ a : A, ‖φ a‖ ≤ C * ‖a‖) (v : _root_.BerkovichSpectrum B) :
    AlgebraicGeometry.BerkovichSpectrum.comap φ hφ (spectrumHomeomorph B v) =
      spectrumHomeomorph A (boundedComap φ hφ v) :=
  AlgebraicGeometry.BerkovichSpectrum.ext fun _ ↦ rfl

/-- Naturality of `spectrumHomeomorph` for contractive ring homomorphisms
(`∀ a, ‖φ a‖ ≤ ‖a‖`), expressed directly in terms of `_root_.BerkovichSpectrum.comap`. -/
theorem comap_spectrumHomeomorph_contractive_natural (φ : A →+* B)
    (hφ : ∀ a : A, ‖φ a‖ ≤ ‖a‖) (v : _root_.BerkovichSpectrum B) :
    AlgebraicGeometry.BerkovichSpectrum.comap φ
      ⟨1, zero_lt_one, fun a ↦ by simpa only [one_mul] using hφ a⟩
      (spectrumHomeomorph B v) =
      spectrumHomeomorph A (_root_.BerkovichSpectrum.comap φ hφ v) :=
  AlgebraicGeometry.BerkovichSpectrum.ext fun _ ↦ rfl

/-- Naturality of `spectrumHomeomorph` along any bounded `K`-algebra homomorphism `φ : A →ₐ[K] B`
between ultrametric commutative normed `K`-algebras. -/
theorem comap_spectrumHomeomorph_algHom_natural {K : Type*} [SeminormedCommRing K]
    [Algebra K A] [Algebra K B] (φ : A →ₐ[K] B)
    (hφ : ∃ C > (0 : ℝ), ∀ a : A, ‖φ a‖ ≤ C * ‖a‖) (v : _root_.BerkovichSpectrum B) :
    AlgebraicGeometry.BerkovichSpectrum.comap φ.toRingHom hφ (spectrumHomeomorph B v) =
      spectrumHomeomorph A (boundedComap φ.toRingHom hφ v) :=
  comap_spectrumHomeomorph_natural φ.toRingHom hφ v

end UltrametricFunctoriality

/-! ### 6. Concrete Non-Vacuity Witnesses on `ℚ_[p]` and `ℤ` -/

section Witnesses

/-- Concrete non-vacuity witness on `ℚ_[p]`: `spectrumHomeomorph ℚ_[p]` maps the canonical `p`-adic
norm point `_root_.BerkovichSpectrum.ofNorm` to the point evaluating to `‖x‖` at every `x : ℚ_[p]`,
with zero support ideal. -/
theorem padic_spectrumHomeomorph_ofNorm_apply (p : ℕ) [Fact p.Prime] (x : ℚ_[p]) :
    spectrumHomeomorph ℚ_[p] _root_.BerkovichSpectrum.ofNorm x = ‖x‖ ∧
      (spectrumHomeomorph ℚ_[p] _root_.BerkovichSpectrum.ofNorm).suppIdeal = ⊥ := by
  refine ⟨rfl, ?_⟩
  ext y
  rw [AlgebraicGeometry.BerkovichSpectrum.mem_suppIdeal_iff, Ideal.mem_bot,
    evalSeminorm_spectrumHomeomorph, _root_.BerkovichSpectrum.ofNorm_apply, norm_eq_zero]

/-- Concrete completed residue-field witness on `ℚ_[p]`: the image of `p` in the completed residue
field at `_root_.BerkovichSpectrum.ofNorm` has norm `p⁻¹` under both carriers. -/
theorem padic_completedResidueField_norm_prime (p : ℕ) [Fact p.Prime] :
    ‖toAlgGeomCompletedResidueField (spectrumHomeomorph ℚ_[p] _root_.BerkovichSpectrum.ofNorm)
        (p : ℚ_[p])‖ = (p : ℝ)⁻¹ ∧
      ‖toCompletedResidueField (_root_.BerkovichSpectrum.ofNorm : _root_.BerkovichSpectrum ℚ_[p])
        (p : ℚ_[p])‖ = (p : ℝ)⁻¹ := by
  have hp : ‖(p : ℚ_[p])‖ = (p : ℝ)⁻¹ := Padic.norm_p
  refine ⟨?_, ?_⟩
  · rw [norm_toAlgGeomCompletedResidueField, evalSeminorm_spectrumHomeomorph,
      _root_.BerkovichSpectrum.ofNorm_apply, hp]
  · rw [norm_toCompletedResidueField, _root_.BerkovichSpectrum.ofNorm_apply, hp]

/-- Sharpness witness on `ℤ`: the Archimedean point `archimedeanIntPoint` lies outside the image
of `toAlgGeomSpectrum ℤ`, demonstrating that ultrametricity of `A` is genuinely needed for
`spectrumHomeomorph`. -/
theorem int_archimedeanIntPoint_notMem_range_toAlgGeomSpectrum :
    AlgebraicGeometry.BerkovichSpectrum.archimedeanIntPoint ∉
      Set.range (toAlgGeomSpectrum ℤ) := by
  rw [range_toAlgGeomSpectrum]
  exact AlgebraicGeometry.BerkovichSpectrum.archimedeanIntPoint_notMem_ultrametricLocus

/-- Non-vacuity witness on `ℤ`: `trivialIntPoint` belongs to the range of
`toAlgGeomSpectrum ℤ`. -/
theorem int_trivialIntPoint_mem_range_toAlgGeomSpectrum :
    AlgebraicGeometry.BerkovichSpectrum.trivialIntPoint ∈
      Set.range (toAlgGeomSpectrum ℤ) := by
  rw [range_toAlgGeomSpectrum]
  exact AlgebraicGeometry.BerkovichSpectrum.trivialIntPoint_mem_ultrametricLocus

/-- Non-vacuity witness on `ℤ`: for every prime `p`, `modPrimeIntPoint p` belongs to the range of
`toAlgGeomSpectrum ℤ`. -/
theorem int_modPrimeIntPoint_mem_range_toAlgGeomSpectrum (p : ℕ) [Fact p.Prime] :
    AlgebraicGeometry.BerkovichSpectrum.modPrimeIntPoint p ∈
      Set.range (toAlgGeomSpectrum ℤ) := by
  rw [range_toAlgGeomSpectrum]
  exact AlgebraicGeometry.BerkovichSpectrum.modPrimeIntPoint_mem_ultrametricLocus p

end Witnesses

end AlgebraicGeometry.BerkovichAdicInterop
