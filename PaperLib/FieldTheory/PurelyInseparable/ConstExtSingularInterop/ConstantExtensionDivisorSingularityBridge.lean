module

public import PaperLib.FieldTheory.FunctionField.FrobeniusSingularity
public import PaperLib.FieldTheory.FunctionField.SingularityDegree
public import TauCeti.FieldTheory.FunctionField.Divisor.AffineModel

import PaperLib.FieldTheory.FunctionField.FrobeniusBasis
import PaperLib.FieldTheory.FunctionField.FrobeniusPullback
import PaperLib.FieldTheory.FunctionField.FrobeniusTower
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.Kaehler.Basic
import TauCeti.AlgebraicGeometry.WeilDivisor.Basic
import TauCeti.AlgebraicGeometry.WeilDivisor.Principal.Basic
import TauCeti.FieldTheory.FunctionField.AffineModel.Prime
import TauCeti.FieldTheory.FunctionField.ConstantExtension.Fibre
import TauCeti.FieldTheory.FunctionField.ConstantExtension.Genus.Basic
import TauCeti.FieldTheory.FunctionField.ConstantExtension.Genus.Change
import TauCeti.FieldTheory.FunctionField.ConstantExtension.Regular
import TauCeti.FieldTheory.FunctionField.ConstantField
import TauCeti.FieldTheory.FunctionField.Differential.Kaehler
import TauCeti.FieldTheory.FunctionField.Divisor.Conorm
import TauCeti.FieldTheory.FunctionField.Divisor.Principal
import TauCeti.FieldTheory.FunctionField.Divisor.ProductFormula
import TauCeti.FieldTheory.FunctionField.Place.Basic
import TauCeti.FieldTheory.FunctionField.Place.Degree
import TauCeti.FieldTheory.FunctionField.RiemannRoch.RatFunc
import TauCeti.FieldTheory.Separable.Regular

/-!
# Constant Extensions, Singularity Divisors, Affine Models, and Frobenius Differential Valuations

This module builds a bridge between the singularity-degree theory of algebraic constant-field
extensions of regular one-variable function fields `F / K` and the divisor, affine-model,
class-group, and Kähler differential machinery. All theorems are proved under standard Lean axioms.

## Main declarations

* **Section 1 (Finite singular locus, Rosenlicht genus drop, and degree bounds)**:
  `FieldTheory.DivisorKaehlerInterop.genus_algClosureExt_le`,
  `FieldTheory.DivisorKaehlerInterop.sum_geomSingularityDegree_eq_genus_drop`,
  `FieldTheory.DivisorKaehlerInterop.geomSingularityDegree_le_genus_drop`,
  `FieldTheory.DivisorKaehlerInterop.algClosureExt_singularSet_finite_bound`,
  `FieldTheory.DivisorKaehlerInterop.ncard_singularSet_le_genus`,
  `FieldTheory.DivisorKaehlerInterop.singularSet_eq_empty_iff_genus_eq`,
  `FieldTheory.DivisorKaehlerInterop.not_isSingular_of_genus_zero`,
  `FieldTheory.DivisorKaehlerInterop.not_isSingular_of_isSeparable`,
  `FieldTheory.DivisorKaehlerInterop.not_isSingular_of_perfectField`,
  `FieldTheory.DivisorKaehlerInterop.genus_algClosureExt_eq_of_perfectField`,
  `FieldTheory.DivisorKaehlerInterop.two_le_degree_of_isSingular`.
* **Section 2 (Geometric singularity divisor and affine-model restriction)**:
  `FieldTheory.DivisorKaehlerInterop.geomSingularityDivisor`,
  `FieldTheory.DivisorKaehlerInterop.geomSingularityDivisorInf`,
  `FieldTheory.DivisorKaehlerInterop.two_mul_genus_drop_le_degree_geomSingularityDivisor`,
  `FieldTheory.DivisorKaehlerInterop.finite_affine_singularPrimes_bound`,
  `FieldTheory.DivisorKaehlerInterop.geomSingularityDivisor_affine_inf_decomp`,
  `FieldTheory.DivisorKaehlerInterop.classGroupHom_geomSingularityDivisor_eq_zero_of_inf_singular`,
  `FieldTheory.DivisorKaehlerInterop.geomSingularityDivisor_eq_zero_iff_restrict_and_inf`.
* **Section 3 (Constant-extension divisor conorm, separable preservation, and class groups)**:
  `FieldTheory.DivisorKaehlerInterop.genus_eq_of_isSeparable_constantExt`,
  `FieldTheory.DivisorKaehlerInterop.conormClassGroup_canonicalClass_of_isSeparable`,
  `FieldTheory.DivisorKaehlerInterop.conormClassGroup_injective_of_isSeparable`,
  `FieldTheory.DivisorKaehlerInterop.restrict_conorm_principal`,
  `FieldTheory.DivisorKaehlerInterop.conorm_principal_in_ker_classGroupHom`,
  `FieldTheory.DivisorKaehlerInterop.ncard_fibre_algClosureExt_le_degree`, and the
  geometrically-reduced no-genus-drop conorm preservation theorems.
* **Section 4 (Characteristic-`p` Tate divisibility, Frobenius singularity divisor, and
  differential valuations)**:
  `FieldTheory.DivisorKaehlerInterop.mul_pred_dvd_two_mul_genus_drop`,
  `FieldTheory.DivisorKaehlerInterop.mul_pred_mul_ncard_singularSet_le_two_mul_genus_drop`,
  `FieldTheory.DivisorKaehlerInterop.frobSingularityDivisor`,
  `FieldTheory.DivisorKaehlerInterop.frobSingularityDivisor_le_geomSingularityDivisor`,
  `FieldTheory.DivisorKaehlerInterop.support_frobSingularityDivisor_eq_geom`,
  `FieldTheory.DivisorKaehlerInterop.two_mul_frobSingularityDrop_eq_differential_ord`,
  `FieldTheory.DivisorKaehlerInterop.frobSingularityDegree_eq_mul_iff_differential_ord_eq_zero`,
  `FieldTheory.DivisorKaehlerInterop.not_isSingular_iff_frobSingularity_and_differential_ord_zero`,
  `FieldTheory.DivisorKaehlerInterop.exists_localFrobeniusGenerator_kaehlerD_ne_zero`.
* **Section 5 (Concrete non-vacuity witnesses)**:
  `FieldTheory.DivisorKaehlerInterop.ratFunc_geomSingularityDivisor_eq_zero`,
  `FieldTheory.DivisorKaehlerInterop.ratFunc_geomSingularityDivisor_witness`,
  `FieldTheory.DivisorKaehlerInterop.ratFunc_charTwo_frobSingularity_witness`.
-/

public section

open TauCeti TauCeti.AlgebraicGeometry
open scoped Polynomial TensorProduct IntermediateField

namespace FieldTheory.DivisorKaehlerInterop

/-! ### Section 1: Finite Singular Locus, Rosenlicht Genus-Drop & Degree Bounds -/

section SingularLocus

variable {K F : Type*} [Field K] [Field F] [Algebra K F]

/-- Extending constants from `K` to its algebraic closure in `AlgebraicClosure F` cannot increase
the genus of a function field `F / K`. -/
theorem genus_algClosureExt_le (hF : IsFunctionField K F) :
    genus (FunctionField.algClosureConst K F) (FunctionField.algClosureExt K F) ≤ genus K F :=
  TauCeti.genus_le_genus_of_constantCompositum_eq_top hF
    (FunctionField.constantCompositum_algClosureExt_eq_top K F)

/-- Rosenlicht's finite sum identity: the sum of the geometric singularity degrees over the finite
set of singular places of `F / K` equals the genus drop `g(F / K) - g(F̄ / K̄)`. -/
theorem sum_geomSingularityDegree_eq_genus_drop (hF : IsFunctionField K F)
    (hex : IsIntegrallyClosedIn K F) [Algebra.IsGeometricallyReduced K F] :
    ∑ P ∈ (FunctionField.finite_setOf_isSingular hF hex).toFinset, P.geomSingularityDegree =
      genus K F -
        genus (FunctionField.algClosureConst K F) (FunctionField.algClosureExt K F) := by
  have hdrop := FunctionField.genus_eq_genus_add_finsum_geomSingularityDegree hF hex
  have hsupp : Function.support (fun P : Place K F ↦ P.geomSingularityDegree) ⊆
      ((FunctionField.finite_setOf_isSingular hF hex).toFinset : Set (Place K F)) := by
    intro P hP
    rw [Set.Finite.coe_toFinset, Set.mem_ofPred_eq, Place.isSingular_iff]
    exact Nat.pos_of_ne_zero hP
  have hfin : ∑ᶠ P : Place K F, P.geomSingularityDegree =
      ∑ P ∈ (FunctionField.finite_setOf_isSingular hF hex).toFinset, P.geomSingularityDegree :=
    finsum_eq_sum_of_support_subset _ hsupp
  omega

/-- Each place's geometric singularity degree is bounded above by the total genus drop over the
algebraic closure of the constant field. -/
theorem geomSingularityDegree_le_genus_drop (hF : IsFunctionField K F)
    (hex : IsIntegrallyClosedIn K F) [Algebra.IsGeometricallyReduced K F] (P : Place K F) :
    P.geomSingularityDegree ≤
      genus K F -
        genus (FunctionField.algClosureConst K F) (FunctionField.algClosureExt K F) := by
  by_cases hP : P.IsSingular
  · rw [← sum_geomSingularityDegree_eq_genus_drop hF hex]
    exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
      ((FunctionField.finite_setOf_isSingular hF hex).mem_toFinset.mpr hP)
  · have hzero : P.geomSingularityDegree = 0 := by
      by_contra hne
      exact hP ((Place.isSingular_iff P).mpr (Nat.pos_of_ne_zero hne))
    rw [hzero]
    exact Nat.zero_le _

/-- The set of singular places of a regular function field `F / K` is finite and has cardinality
at most the genus drop `g(F / K) - g(F̄ / K̄)`. -/
theorem algClosureExt_singularSet_finite_bound (hF : IsFunctionField K F)
    (hex : IsIntegrallyClosedIn K F) [Algebra.IsGeometricallyReduced K F] :
    {P : Place K F | P.IsSingular}.Finite ∧
      {P : Place K F | P.IsSingular}.ncard ≤
        genus K F -
          genus (FunctionField.algClosureConst K F) (FunctionField.algClosureExt K F) := by
  have hfin := FunctionField.finite_setOf_isSingular hF hex
  refine ⟨hfin, ?_⟩
  rw [Set.ncard_eq_toFinset_card _ hfin, ← sum_geomSingularityDegree_eq_genus_drop hF hex]
  calc
    hfin.toFinset.card = ∑ _P ∈ hfin.toFinset, 1 := by simp
    _ ≤ ∑ P ∈ hfin.toFinset, P.geomSingularityDegree := by
      refine Finset.sum_le_sum fun P hP ↦ ?_
      exact (Place.isSingular_iff P).mp (hfin.mem_toFinset.mp hP)

/-- The number of singular places of a regular function field `F / K` is at most its genus. -/
theorem ncard_singularSet_le_genus (hF : IsFunctionField K F)
    (hex : IsIntegrallyClosedIn K F) [Algebra.IsGeometricallyReduced K F] :
    {P : Place K F | P.IsSingular}.ncard ≤ genus K F :=
  (algClosureExt_singularSet_finite_bound hF hex).2.trans (Nat.sub_le _ _)

/-- A regular function field `F / K` has no singular places if and only if its genus is preserved
under extending constants to the algebraic closure. -/
theorem singularSet_eq_empty_iff_genus_eq (hF : IsFunctionField K F)
    (hex : IsIntegrallyClosedIn K F) [Algebra.IsGeometricallyReduced K F] :
    {P : Place K F | P.IsSingular} = ∅ ↔
      genus (FunctionField.algClosureConst K F) (FunctionField.algClosureExt K F) =
        genus K F := by
  constructor
  · intro hempty
    have hle := genus_algClosureExt_le hF
    have hsum := sum_geomSingularityDegree_eq_genus_drop hF hex
    have hfin := FunctionField.finite_setOf_isSingular hF hex
    have hto : hfin.toFinset = ∅ := by
      ext P
      simp [hempty]
    rw [hto, Finset.sum_empty] at hsum
    omega
  · intro hgeq
    ext P
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    intro hsing
    have hle := geomSingularityDegree_le_genus_drop hF hex P
    rw [hgeq, Nat.sub_self] at hle
    have hpos := (Place.isSingular_iff P).mp hsing
    omega

/-- Every place of a regular genus-zero function field `F / K` is nonsingular. -/
theorem not_isSingular_of_genus_zero (hF : IsFunctionField K F)
    (hex : IsIntegrallyClosedIn K F) [Algebra.IsGeometricallyReduced K F]
    (hg : genus K F = 0) (P : Place K F) : ¬ P.IsSingular := by
  intro hsing
  have hle := geomSingularityDegree_le_genus_drop hF hex P
  rw [hg, Nat.zero_sub] at hle
  have hpos := (Place.isSingular_iff P).mp hsing
  omega

/-- Every separable place of a regular function field `F / K` is nonsingular. -/
theorem not_isSingular_of_isSeparable (hF : IsFunctionField K F)
    (hex : IsIntegrallyClosedIn K F) [Algebra.IsGeometricallyReduced K F]
    {P : Place K F} (hsep : P.IsSeparable) : ¬ P.IsSingular := by
  rw [Place.isSingular_iff, Place.geomSingularityDegree_eq_zero_of_isSeparable hF hex P hsep]
  omega

/-- Over a perfect base field `K`, every place of a regular function field `F / K` is
nonsingular. -/
theorem not_isSingular_of_perfectField [PerfectField K] (hF : IsFunctionField K F)
    (hex : IsIntegrallyClosedIn K F) [Algebra.IsGeometricallyReduced K F] (P : Place K F) :
    ¬ P.IsSingular :=
  not_isSingular_of_isSeparable hF hex
    ((Place.isSeparable_iff P).mpr (P.isSeparable_residueField_of_perfectField hF))

/-- Over a perfect base field `K`, extending constants to the algebraic closure preserves the
genus of a regular function field `F / K`. -/
theorem genus_algClosureExt_eq_of_perfectField [PerfectField K] (hF : IsFunctionField K F)
    (hex : IsIntegrallyClosedIn K F) [Algebra.IsGeometricallyReduced K F] :
    genus (FunctionField.algClosureConst K F) (FunctionField.algClosureExt K F) = genus K F := by
  rw [← singularSet_eq_empty_iff_genus_eq hF hex]
  ext P
  simp [not_isSingular_of_perfectField hF hex P]

/-- Every singular place of a regular function field `F / K` has residue degree at least `2`:
rational places have degree `1` and are therefore separable, hence nonsingular. -/
theorem two_le_degree_of_isSingular (hF : IsFunctionField K F)
    (hex : IsIntegrallyClosedIn K F) [Algebra.IsGeometricallyReduced K F]
    {P : Place K F} (hP : P.IsSingular) : 2 ≤ P.degree := by
  have hge1 : 1 ≤ P.degree := P.one_le_degree_of_isFunctionField hF
  by_contra hlt
  have hdeg1 : P.degree = 1 := by omega
  have hsep : P.IsSeparable :=
    (Place.isSeparable_iff P).mpr (P.isSeparable_residueField_of_degree_eq_one hdeg1)
  exact not_isSingular_of_isSeparable hF hex hsep hP

end SingularLocus

/-! ### Section 2: Geometric Singularity Divisor & Affine-Model Restriction -/

section SingularityDivisor

variable {K F : Type*} [Field K] [Field F] [Algebra K F]

/-- The effective Weil divisor `∑_P δ(P) · P` recording the geometric singularity degree of each
place of a regular function field `F / K`. -/
noncomputable def geomSingularityDivisor (hF : IsFunctionField K F)
    (hex : IsIntegrallyClosedIn K F) [Algebra.IsGeometricallyReduced K F] : Divisor K F :=
  Finsupp.onFinset (FunctionField.finite_setOf_isSingular hF hex).toFinset
    (fun P ↦ (P.geomSingularityDegree : ℤ))
    (fun P hP ↦ by
      rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, Place.isSingular_iff]
      exact Nat.pos_of_ne_zero (by exact_mod_cast hP))

/-- Definitional unfolding of `geomSingularityDivisor` as a `Finsupp.onFinset`. -/
theorem geomSingularityDivisor_def (hF : IsFunctionField K F)
    (hex : IsIntegrallyClosedIn K F) [Algebra.IsGeometricallyReduced K F] :
    geomSingularityDivisor hF hex =
      Finsupp.onFinset (FunctionField.finite_setOf_isSingular hF hex).toFinset
        (fun P ↦ (P.geomSingularityDegree : ℤ))
        (fun P hP ↦ by
          rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, Place.isSingular_iff]
          exact Nat.pos_of_ne_zero (by exact_mod_cast hP)) := by
  rw [geomSingularityDivisor]

@[simp]
theorem coeff_geomSingularityDivisor (hF : IsFunctionField K F)
    (hex : IsIntegrallyClosedIn K F) [Algebra.IsGeometricallyReduced K F] (P : Place K F) :
    (geomSingularityDivisor hF hex).coeff P = (P.geomSingularityDegree : ℤ) := by
  rw [geomSingularityDivisor]
  rfl

/-- A place lies in the support of `geomSingularityDivisor` if and only if it is singular. -/
theorem mem_support_geomSingularityDivisor_iff (hF : IsFunctionField K F)
    (hex : IsIntegrallyClosedIn K F) [Algebra.IsGeometricallyReduced K F] (P : Place K F) :
    P ∈ (geomSingularityDivisor hF hex).support ↔ P.IsSingular := by
  rw [WeilDivisor.mem_support_iff, coeff_geomSingularityDivisor, Place.isSingular_iff]
  omega

/-- The support finset of `geomSingularityDivisor` coincides with the finite singular locus. -/
theorem support_geomSingularityDivisor (hF : IsFunctionField K F)
    (hex : IsIntegrallyClosedIn K F) [Algebra.IsGeometricallyReduced K F] :
    (geomSingularityDivisor hF hex).support =
      (FunctionField.finite_setOf_isSingular hF hex).toFinset := by
  ext P
  rw [mem_support_geomSingularityDivisor_iff, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]

/-- The geometric singularity divisor is effective. -/
theorem geomSingularityDivisor_nonneg (hF : IsFunctionField K F)
    (hex : IsIntegrallyClosedIn K F) [Algebra.IsGeometricallyReduced K F] :
    0 ≤ geomSingularityDivisor hF hex := by
  rw [WeilDivisor.nonneg_iff]
  intro P
  rw [coeff_geomSingularityDivisor]
  exact Nat.cast_nonneg _

/-- The geometric singularity divisor vanishes if and only if the genus does not drop over the
algebraic closure of the constant field. -/
theorem geomSingularityDivisor_eq_zero_iff_genus_eq (hF : IsFunctionField K F)
    (hex : IsIntegrallyClosedIn K F) [Algebra.IsGeometricallyReduced K F] :
    geomSingularityDivisor hF hex = 0 ↔
      genus (FunctionField.algClosureConst K F) (FunctionField.algClosureExt K F) =
        genus K F := by
  rw [← singularSet_eq_empty_iff_genus_eq hF hex]
  constructor
  · intro h0
    ext P
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    rw [← mem_support_geomSingularityDivisor_iff hF hex, h0, Finsupp.support_zero]
    simp
  · intro hempty
    refine WeilDivisor.ext fun P ↦ ?_
    rw [coeff_geomSingularityDivisor, WeilDivisor.coeff_zero]
    have hns : ¬ P.IsSingular := by
      intro hP
      have hmem : P ∈ (∅ : Set (Place K F)) := hempty ▸ hP
      exact hmem
    have hzero : P.geomSingularityDegree = 0 := by
      by_contra hne
      exact hns ((Place.isSingular_iff P).mpr (Nat.pos_of_ne_zero hne))
    exact_mod_cast hzero

/-- Over a perfect base field, the geometric singularity divisor is zero. -/
theorem geomSingularityDivisor_eq_zero_of_perfectField [PerfectField K]
    (hF : IsFunctionField K F) (hex : IsIntegrallyClosedIn K F)
    [Algebra.IsGeometricallyReduced K F] :
    geomSingularityDivisor hF hex = 0 :=
  (geomSingularityDivisor_eq_zero_iff_genus_eq hF hex).mpr
    (genus_algClosureExt_eq_of_perfectField hF hex)

/-- For a regular genus-zero function field, the geometric singularity divisor is zero. -/
theorem geomSingularityDivisor_eq_zero_of_genus_zero (hF : IsFunctionField K F)
    (hex : IsIntegrallyClosedIn K F) [Algebra.IsGeometricallyReduced K F]
    (hg : genus K F = 0) :
    geomSingularityDivisor hF hex = 0 := by
  refine WeilDivisor.ext fun P ↦ ?_
  rw [coeff_geomSingularityDivisor, WeilDivisor.coeff_zero]
  have hns := not_isSingular_of_genus_zero hF hex hg P
  have hzero : P.geomSingularityDegree = 0 := by
    by_contra hne
    exact hns ((Place.isSingular_iff P).mpr (Nat.pos_of_ne_zero hne))
  exact_mod_cast hzero

/-- Since every singular place has degree at least `2`, the divisor degree of the geometric
singularity divisor is at least twice the genus drop. -/
theorem two_mul_genus_drop_le_degree_geomSingularityDivisor (hF : IsFunctionField K F)
    (hex : IsIntegrallyClosedIn K F) [Algebra.IsGeometricallyReduced K F] :
    2 * ((genus K F -
        genus (FunctionField.algClosureConst K F) (FunctionField.algClosureExt K F) : ℕ) : ℤ) ≤
      Divisor.degree (geomSingularityDivisor hF hex) := by
  rw [Divisor.degree_eq_sum_support, support_geomSingularityDivisor,
    ← sum_geomSingularityDegree_eq_genus_drop hF hex, Nat.cast_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun P hP ↦ ?_
  have hsing : P.IsSingular := (FunctionField.finite_setOf_isSingular hF hex).mem_toFinset.mp hP
  have hdeg : (2 : ℤ) ≤ (P.degree : ℤ) := by
    exact_mod_cast two_le_degree_of_isSingular hF hex hsing
  have hcoeff : (geomSingularityDivisor hF hex) P = (P.geomSingularityDegree : ℤ) :=
    coeff_geomSingularityDivisor hF hex P
  rw [hcoeff]
  have hnn : (0 : ℤ) ≤ (P.geomSingularityDegree : ℤ) := Nat.cast_nonneg _
  nlinarith

section AffineModel

variable {R : Type*} [CommRing R] [IsDedekindDomain R] [Algebra K R] [Algebra R F]
  [IsScalarTower K R F] [IsFractionRing R F]

variable (R) in
/-- The infinite-chart part of the geometric singularity divisor relative to an affine model `R`,
obtained by subtracting the pushforward of its restriction to `HeightOneSpectrum R`. -/
noncomputable def geomSingularityDivisorInf (hF : IsFunctionField K F)
    (hex : IsIntegrallyClosedIn K F) [Algebra.IsGeometricallyReduced K F] : Divisor K F :=
  geomSingularityDivisor hF hex -
    WeilDivisor.pushforward (Place.ofPrime K F)
      (Divisor.restrict R (geomSingularityDivisor hF hex))

/-- Definitional unfolding of `geomSingularityDivisorInf`. -/
theorem geomSingularityDivisorInf_def (hF : IsFunctionField K F)
    (hex : IsIntegrallyClosedIn K F) [Algebra.IsGeometricallyReduced K F] :
    geomSingularityDivisorInf R hF hex =
      geomSingularityDivisor hF hex -
        WeilDivisor.pushforward (Place.ofPrime K F)
          (Divisor.restrict R (geomSingularityDivisor hF hex)) := by
  rw [geomSingularityDivisorInf]

/-- Restriction of `geomSingularityDivisor` evaluates at `𝔭` to `δ(P_𝔭)`. -/
theorem coeff_restrict_geomSingularityDivisor (hF : IsFunctionField K F)
    (hex : IsIntegrallyClosedIn K F) [Algebra.IsGeometricallyReduced K F]
    (𝔭 : IsDedekindDomain.HeightOneSpectrum R) :
    (Divisor.restrict R (geomSingularityDivisor hF hex)).coeff 𝔭 =
      ((Place.ofPrime K F 𝔭).geomSingularityDegree : ℤ) := by
  rw [Divisor.coeff_restrict, coeff_geomSingularityDivisor]

/-- A height-one prime lies in the support of the restricted geometric singularity divisor if and
only if its associated place is singular. -/
theorem mem_support_restrict_geomSingularityDivisor_iff (hF : IsFunctionField K F)
    (hex : IsIntegrallyClosedIn K F) [Algebra.IsGeometricallyReduced K F]
    (𝔭 : IsDedekindDomain.HeightOneSpectrum R) :
    𝔭 ∈ (Divisor.restrict R (geomSingularityDivisor hF hex)).support ↔
      (Place.ofPrime K F 𝔭).IsSingular := by
  rw [WeilDivisor.mem_support_iff, coeff_restrict_geomSingularityDivisor, Place.isSingular_iff]
  omega

private theorem coeff_pushforward_ofPrime_restrict_of_finite (D : Divisor K F)
    {P : Place K F} (hfin : ∀ r : R, algebraMap R F r ∈ P.integers) :
    (WeilDivisor.pushforward (Place.ofPrime K F) (Divisor.restrict R D)).coeff P = D.coeff P := by
  classical
  rw [WeilDivisor.coeff_pushforward]
  obtain ⟨𝔭, rfl⟩ := (Place.exists_eq_ofPrime_iff K F (R := R) P).mpr hfin
  by_cases hmem : 𝔭 ∈ (Divisor.restrict R D).support
  · have hfilt : (Divisor.restrict R D).support.filter
        (fun 𝔮 ↦ Place.ofPrime K F 𝔮 = Place.ofPrime K F 𝔭) = {𝔭} := by
      ext 𝔮
      simp only [Finset.mem_filter, Finset.mem_singleton]
      exact ⟨fun ⟨_, heq⟩ ↦ Place.ofPrime_injective K F heq,
        fun heq ↦ ⟨heq ▸ hmem, by rw [heq]⟩⟩
    rw [hfilt, Finset.sum_singleton, Divisor.coeff_restrict]
  · have hfilt : (Divisor.restrict R D).support.filter
        (fun 𝔮 ↦ Place.ofPrime K F 𝔮 = Place.ofPrime K F 𝔭) = ∅ := by
      ext 𝔮
      simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
      intro hq heq
      exact hmem ((Place.ofPrime_injective K F heq) ▸ hq)
    rw [hfilt, Finset.sum_empty]
    have h0 : (Divisor.restrict R D).coeff 𝔭 = 0 := by
      rw [WeilDivisor.mem_support_iff, not_not] at hmem
      exact hmem
    rw [Divisor.coeff_restrict] at h0
    exact h0.symm

private theorem coeff_pushforward_ofPrime_restrict_of_inf (D : Divisor K F)
    {P : Place K F} (hinf : ∃ r : R, algebraMap R F r ∉ P.integers) :
    (WeilDivisor.pushforward (Place.ofPrime K F) (Divisor.restrict R D)).coeff P = 0 := by
  classical
  rw [WeilDivisor.coeff_pushforward]
  have hnot : ¬ ∀ r : R, algebraMap R F r ∈ P.integers := by
    push Not
    exact hinf
  have hfilt : (Divisor.restrict R D).support.filter
      (fun 𝔮 ↦ Place.ofPrime K F 𝔮 = P) = ∅ := by
    ext 𝔮
    simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
    intro _ heq
    exact hnot ((Place.exists_eq_ofPrime_iff K F (R := R) P).mp ⟨𝔮, heq⟩)
  rw [hfilt, Finset.sum_empty]

/-- The infinite-chart part `geomSingularityDivisorInf` vanishes at every place finite on `R`. -/
theorem coeff_geomSingularityDivisorInf_of_finite (hF : IsFunctionField K F)
    (hex : IsIntegrallyClosedIn K F) [Algebra.IsGeometricallyReduced K F]
    {P : Place K F} (hP : ∀ r : R, algebraMap R F r ∈ P.integers) :
    (geomSingularityDivisorInf R hF hex).coeff P = 0 := by
  rw [geomSingularityDivisorInf_def, WeilDivisor.coeff_sub,
    coeff_pushforward_ofPrime_restrict_of_finite (R := R) _ hP, sub_self]

/-- At every place infinite on `R`, the infinite-chart part `geomSingularityDivisorInf` agrees
with the geometric singularity degree. -/
theorem coeff_geomSingularityDivisorInf_of_inf (hF : IsFunctionField K F)
    (hex : IsIntegrallyClosedIn K F) [Algebra.IsGeometricallyReduced K F]
    {P : Place K F} (hP : ∃ r : R, algebraMap R F r ∉ P.integers) :
    (geomSingularityDivisorInf R hF hex).coeff P = (P.geomSingularityDegree : ℤ) := by
  rw [geomSingularityDivisorInf_def, WeilDivisor.coeff_sub,
    coeff_pushforward_ofPrime_restrict_of_inf (R := R) _ hP, sub_zero,
    coeff_geomSingularityDivisor]

/-- The infinite-chart part `geomSingularityDivisorInf` is an effective divisor. -/
theorem geomSingularityDivisorInf_nonneg (hF : IsFunctionField K F)
    (hex : IsIntegrallyClosedIn K F) [Algebra.IsGeometricallyReduced K F] :
    0 ≤ geomSingularityDivisorInf R hF hex := by
  rw [WeilDivisor.nonneg_iff]
  intro P
  by_cases hP : ∀ r : R, algebraMap R F r ∈ P.integers
  · rw [coeff_geomSingularityDivisorInf_of_finite hF hex hP]
  · push Not at hP
    rw [coeff_geomSingularityDivisorInf_of_inf hF hex hP]
    exact Nat.cast_nonneg _

/-- A place lies in the support of `geomSingularityDivisorInf` if and only if it is singular and
infinite on the affine model `R`. -/
theorem mem_support_geomSingularityDivisorInf_iff (hF : IsFunctionField K F)
    (hex : IsIntegrallyClosedIn K F) [Algebra.IsGeometricallyReduced K F] (P : Place K F) :
    P ∈ (geomSingularityDivisorInf R hF hex).support ↔
      P.IsSingular ∧ ∃ r : R, algebraMap R F r ∉ P.integers := by
  rw [WeilDivisor.mem_support_iff]
  by_cases hP : ∀ r : R, algebraMap R F r ∈ P.integers
  · rw [coeff_geomSingularityDivisorInf_of_finite hF hex hP]
    simp [hP]
  · have hinf : ∃ r : R, algebraMap R F r ∉ P.integers := by
      push Not at hP
      exact hP
    rw [coeff_geomSingularityDivisorInf_of_inf hF hex hinf, Place.isSingular_iff]
    constructor
    · intro hne
      exact ⟨Nat.pos_of_ne_zero (by exact_mod_cast hne), hinf⟩
    · intro ⟨hpos, _⟩
      exact_mod_cast hpos.ne'

/-- On any affine model `R` of `F / K`, the height-one primes corresponding to singular places
form a finite set of cardinality at most the genus drop `g(F / K) - g(F̄ / K̄)`. -/
theorem finite_affine_singularPrimes_bound (hF : IsFunctionField K F)
    (hex : IsIntegrallyClosedIn K F) [Algebra.IsGeometricallyReduced K F] :
    {𝔭 : IsDedekindDomain.HeightOneSpectrum R | (Place.ofPrime K F 𝔭).IsSingular}.Finite ∧
      {𝔭 : IsDedekindDomain.HeightOneSpectrum R | (Place.ofPrime K F 𝔭).IsSingular}.ncard ≤
        genus K F -
          genus (FunctionField.algClosureConst K F) (FunctionField.algClosureExt K F) := by
  obtain ⟨hfin, hcard⟩ := algClosureExt_singularSet_finite_bound hF hex
  have hfin_aff :
      {𝔭 : IsDedekindDomain.HeightOneSpectrum R | (Place.ofPrime K F 𝔭).IsSingular}.Finite :=
    hfin.preimage (Place.ofPrime_injective (R := R) K F).injOn
  refine ⟨hfin_aff, ?_⟩
  have himg :
      (Place.ofPrime (R := R) K F ''
        {𝔭 : IsDedekindDomain.HeightOneSpectrum R | (Place.ofPrime K F 𝔭).IsSingular}) ⊆
        {P : Place K F | P.IsSingular} := by
    rintro _ ⟨𝔭, h𝔭, rfl⟩
    exact h𝔭
  have hnc :
      {𝔭 : IsDedekindDomain.HeightOneSpectrum R | (Place.ofPrime K F 𝔭).IsSingular}.ncard =
        (Place.ofPrime (R := R) K F ''
          {𝔭 : IsDedekindDomain.HeightOneSpectrum R | (Place.ofPrime K F 𝔭).IsSingular}).ncard :=
    (Set.ncard_image_of_injective _ (Place.ofPrime_injective (R := R) K F)).symm
  rw [hnc]
  exact (Set.ncard_le_ncard himg hfin).trans hcard

/-- Exact finite/infinite chart decomposition of the geometric singularity divisor with respect
to an affine model `R`. -/
theorem geomSingularityDivisor_affine_inf_decomp (hF : IsFunctionField K F)
    (hex : IsIntegrallyClosedIn K F) [Algebra.IsGeometricallyReduced K F] :
    geomSingularityDivisor hF hex =
      WeilDivisor.pushforward (Place.ofPrime K F)
        (Divisor.restrict R (geomSingularityDivisor hF hex)) +
        geomSingularityDivisorInf R hF hex := by
  rw [geomSingularityDivisorInf_def, add_sub_cancel]

/-- If every singular place of `F / K` is infinite on the affine model `R`, then the restriction
of the geometric singularity divisor to `R` vanishes and its divisor class lies in the kernel of
`Divisor.classGroupHom R hF`. -/
theorem classGroupHom_geomSingularityDivisor_eq_zero_of_inf_singular (hF : IsFunctionField K F)
    (hex : IsIntegrallyClosedIn K F) [Algebra.IsGeometricallyReduced K F]
    (hinf : ∀ P : Place K F, P.IsSingular → ∃ r : R, algebraMap R F r ∉ P.integers) :
    Divisor.restrict R (geomSingularityDivisor hF hex) = 0 ∧
      (Place.orderSystem hF).divisorClass (geomSingularityDivisor hF hex) ∈
        (Divisor.classGroupHom R hF).ker := by
  have hrest : Divisor.restrict R (geomSingularityDivisor hF hex) = 0 := by
    refine WeilDivisor.ext fun 𝔭 ↦ ?_
    rw [coeff_restrict_geomSingularityDivisor, WeilDivisor.coeff_zero]
    have hns : ¬ (Place.ofPrime K F 𝔭).IsSingular := by
      intro hsing
      obtain ⟨r, hr⟩ := hinf (Place.ofPrime K F 𝔭) hsing
      exact hr (Place.algebraMap_mem_integers_ofPrime K F 𝔭 r)
    have hzero : (Place.ofPrime K F 𝔭).geomSingularityDegree = 0 := by
      by_contra hne
      exact hns ((Place.isSingular_iff _).mpr (Nat.pos_of_ne_zero hne))
    exact_mod_cast hzero
  refine ⟨hrest, ?_⟩
  rw [AddMonoidHom.mem_ker, Divisor.classGroupHom_divisorClass, hrest, map_zero, map_zero]

/-- The geometric singularity divisor vanishes if and only if both its restriction to an affine
model `R` vanishes and no place infinite on `R` is singular. -/
theorem geomSingularityDivisor_eq_zero_iff_restrict_and_inf (hF : IsFunctionField K F)
    (hex : IsIntegrallyClosedIn K F) [Algebra.IsGeometricallyReduced K F] :
    geomSingularityDivisor hF hex = 0 ↔
      Divisor.restrict R (geomSingularityDivisor hF hex) = 0 ∧
        ∀ P : Place K F, (∃ r : R, algebraMap R F r ∉ P.integers) → ¬ P.IsSingular := by
  constructor
  · intro h0
    refine ⟨by rw [h0, map_zero], fun P _ hsing ↦ ?_⟩
    have hmem : P ∈ (geomSingularityDivisor hF hex).support :=
      (mem_support_geomSingularityDivisor_iff hF hex P).mpr hsing
    rw [h0, Finsupp.support_zero] at hmem
    exact Finset.notMem_empty P hmem
  · rintro ⟨hrest, hinf⟩
    have hinf0 : geomSingularityDivisorInf R hF hex = 0 := by
      refine WeilDivisor.ext fun P ↦ ?_
      rw [WeilDivisor.coeff_zero]
      by_cases hfin : ∀ r : R, algebraMap R F r ∈ P.integers
      · exact coeff_geomSingularityDivisorInf_of_finite hF hex hfin
      · push Not at hfin
        rw [coeff_geomSingularityDivisorInf_of_inf hF hex hfin]
        have hns := hinf P hfin
        have hzero : P.geomSingularityDegree = 0 := by
          by_contra hne
          exact hns ((Place.isSingular_iff P).mpr (Nat.pos_of_ne_zero hne))
        exact_mod_cast hzero
    rw [geomSingularityDivisor_affine_inf_decomp (R := R) hF hex, hrest, hinf0, map_zero, add_zero]

end AffineModel

end SingularityDivisor

/-! ### Section 3: Constant-Extension Divisor Conorm, Separable Preservation & Class Group -/

section ConstantExtConorm

variable {K K' F F' : Type*} [Field K] [Field K'] [Field F] [Field F']
  [Algebra K K'] [Algebra K F] [Algebra K F'] [Algebra K' F'] [Algebra F F']
  [IsScalarTower K K' F'] [IsScalarTower K F F']

/-- A separable algebraic constant-field extension `F' = F · K'` of a function field `F / K` with
exact constant field `K` preserves the genus. -/
theorem genus_eq_of_isSeparable_constantExt [Algebra.IsSeparable K K']
    (hF : IsFunctionField K F) (hex : IsIntegrallyClosedIn K F)
    (h : constantCompositum F K' F' = ⊤) :
    genus K' F' = genus K F :=
  TauCeti.genus_eq_genus_of_constantCompositum_eq_top hF hex h

/-- Under a separable algebraic constant-field extension `F' = F · K'`, the conorm on divisor
class groups sends the canonical class of `F / K` to the canonical class of `F' / K'`. -/
theorem conormClassGroup_canonicalClass_of_isSeparable [Algebra.IsSeparable K K']
    [Algebra.IsIntegral F F']
    [∀ P : Place K F, Finite {P' : Place K' F' // P'.restrict K F = P}]
    (hF : IsFunctionField K F) (hex : IsIntegrallyClosedIn K F)
    (h : constantCompositum F K' F' = ⊤) :
    Divisor.conormClassGroup K' F' hF (hF.of_constantCompositum_eq_top h)
        (canonicalClass hF hex) =
      canonicalClass (hF.of_constantCompositum_eq_top h)
        (hex.of_constantCompositum_eq_top h) :=
  TauCeti.conormClassGroup_canonicalClass_of_constantCompositum_eq_top hF hex h

/-- Under a separable algebraic constant-field extension `F' = F · K'`, the conorm map on divisor
class groups is injective. -/
theorem conormClassGroup_injective_of_isSeparable [Algebra.IsSeparable K K']
    [Algebra.IsIntegral F F']
    [∀ P : Place K F, Finite {P' : Place K' F' // P'.restrict K F = P}]
    (hF : IsFunctionField K F) (hex : IsIntegrallyClosedIn K F)
    (h : constantCompositum F K' F' = ⊤) :
    Function.Injective
      (Divisor.conormClassGroup K' F' hF (hF.of_constantCompositum_eq_top h)) :=
  TauCeti.conormClassGroup_injective_of_constantCompositum_eq_top hF hex h

/-- Restricting the conorm of a principal divisor to an affine model `R'` of `F' / K'` produces
the principal Dedekind divisor of the mapped unit. -/
theorem restrict_conorm_principal {R' : Type*} [CommRing R'] [IsDedekindDomain R']
    [Algebra K' R'] [Algebra R' F'] [IsScalarTower K' R' F'] [IsFractionRing R' F']
    [Algebra.IsIntegral F F']
    [∀ P : Place K F, Finite {P' : Place K' F' // P'.restrict K F = P}]
    (hF : IsFunctionField K F) (hF' : IsFunctionField K' F') (z : Fˣ) :
    Divisor.restrict R' (Divisor.conorm K' F' (Divisor.principal hF z)) =
      (WeilDivisor.OrderSystem.ofDedekindDomain R' F').principalDivisor
        (Additive.ofMul (Units.map (algebraMap F F' : F →* F') z)) := by
  rw [Divisor.conorm_principal K' F' hF hF' z, Divisor.restrict_principal (R := R') hF']

/-- The divisor class of the conorm of any principal divisor lies in the kernel of
`Divisor.classGroupHom R' hF'` for every affine model `R'` of `F' / K'`. -/
theorem conorm_principal_in_ker_classGroupHom {R' : Type*} [CommRing R'] [IsDedekindDomain R']
    [Algebra K' R'] [Algebra R' F'] [IsScalarTower K' R' F'] [IsFractionRing R' F']
    [Algebra.IsIntegral F F']
    [∀ P : Place K F, Finite {P' : Place K' F' // P'.restrict K F = P}]
    (hF : IsFunctionField K F) (hF' : IsFunctionField K' F') (z : Fˣ) :
    (Place.orderSystem hF').divisorClass
        (Divisor.conorm K' F' (Divisor.principal hF z)) ∈
      (Divisor.classGroupHom R' hF').ker := by
  rw [AddMonoidHom.mem_ker, Divisor.conorm_principal K' F' hF hF' z]
  have hcl : (Place.orderSystem hF').divisorClass
      (Divisor.principal hF' (Units.map (algebraMap F F' : F →* F') z)) = 0 :=
    (Divisor.divisorClass_eq_zero_iff hF').mpr ⟨_, rfl⟩
  rw [hcl, map_zero]

/-- For a finite algebraic constant-field extension `F' = F · K'` of a regular function field
`F / K` without genus drop, the conorm on divisor class groups preserves the canonical class
without assuming separability of `K' / K`. -/
theorem conormClassGroup_canonicalClass_of_isGeometricallyReduced_genus_eq
    [FiniteDimensional K K'] [FiniteDimensional F F']
    [Algebra.IsIntegral F F']
    [∀ P : Place K F, Finite {P' : Place K' F' // P'.restrict K F = P}]
    (hF : IsFunctionField K F) (hex : IsIntegrallyClosedIn K F)
    [Algebra.IsGeometricallyReduced K F]
    (h : constantCompositum F K' F' = ⊤) (hg : genus K' F' = genus K F) :
    Divisor.conormClassGroup K' F' hF (hF.of_constantCompositum_eq_top h)
        (canonicalClass hF hex) =
      canonicalClass (hF.of_constantCompositum_eq_top h)
        (FunctionField.isIntegrallyClosedIn_of_isGeometricallyReduced_constantCompositum_eq_top
          hex h) := by
  have hbij := TauCeti.productMap_bijective_of_isGeometricallyReduced (k' := K') (F' := F') hex h
  have hdom : IsDomain (F ⊗[K] K') :=
    Function.Injective.isDomain
      (Algebra.TensorProduct.productMap (IsScalarTower.toAlgHom K F F')
        (IsScalarTower.toAlgHom K K' F')).toRingHom hbij.1
  have hn : Module.finrank F F' = Module.finrank K K' :=
    TauCeti.finrank_eq_finrank_of_constantCompositum_eq_top (k := K) (k' := K') (F := F) (F' := F')
      h
  exact TauCeti.conormClassGroup_canonicalClass_of_genus_eq h hn hF hex
    (FunctionField.isIntegrallyClosedIn_of_isGeometricallyReduced_constantCompositum_eq_top hex h)
    hg

/-- For a finite algebraic constant-field extension `F' = F · K'` of a regular function field
`F / K` without genus drop, the conorm map on divisor class groups is injective without assuming
separability of `K' / K`. -/
theorem conormClassGroup_injective_of_isGeometricallyReduced_genus_eq
    [FiniteDimensional K K'] [FiniteDimensional F F']
    [Algebra.IsIntegral F F']
    [∀ P : Place K F, Finite {P' : Place K' F' // P'.restrict K F = P}]
    (hF : IsFunctionField K F) (hex : IsIntegrallyClosedIn K F)
    [Algebra.IsGeometricallyReduced K F]
    (h : constantCompositum F K' F' = ⊤) (hg : genus K' F' = genus K F) :
    Function.Injective
      (Divisor.conormClassGroup K' F' hF (hF.of_constantCompositum_eq_top h)) := by
  have hbij := TauCeti.productMap_bijective_of_isGeometricallyReduced (k' := K') (F' := F') hex h
  have hdom : IsDomain (F ⊗[K] K') :=
    Function.Injective.isDomain
      (Algebra.TensorProduct.productMap (IsScalarTower.toAlgHom K F F')
        (IsScalarTower.toAlgHom K K' F')).toRingHom hbij.1
  have hn : Module.finrank F F' = Module.finrank K K' :=
    TauCeti.finrank_eq_finrank_of_constantCompositum_eq_top (k := K) (k' := K') (F := F) (F' := F')
      h
  exact TauCeti.conormClassGroup_injective_of_genus_eq h hn hF hex
    (FunctionField.isIntegrallyClosedIn_of_isGeometricallyReduced_constantCompositum_eq_top hex h)
    hg

/-- Every place `P` of `F / K` has finitely many extensions to `algClosureExt K F`, bounded in
number by `P.degree`. -/
theorem ncard_fibre_algClosureExt_le_degree (hF : IsFunctionField K F) (P : Place K F) :
    {Q : Place (FunctionField.algClosureConst K F) (FunctionField.algClosureExt K F) |
        Q.restrict K F = P}.Finite ∧
      {Q : Place (FunctionField.algClosureConst K F) (FunctionField.algClosureExt K F) |
        Q.restrict K F = P}.ncard ≤ P.degree :=
  ⟨Place.finite_setOf_restrict_eq_of_constantCompositum_eq_top hF
      (FunctionField.constantCompositum_algClosureExt_eq_top K F) P,
    Place.ncard_setOf_restrict_eq_le_degree_of_constantCompositum_eq_top hF
      (FunctionField.constantCompositum_algClosureExt_eq_top K F) P⟩

end ConstantExtConorm

/-! ### Section 4: Characteristic-`p` Tate Divisibility, Frobenius Singularity Divisor &
Differential Valuations -/

section CharacteristicP

variable {K F : Type*} [Field K] [Field F] [Algebra K F]
  (p : ℕ) [Fact p.Prime] [CharP K p] [CharP F p]

/-- **Tate's genus-change divisibility theorem**: for a regular function field `F / K` in prime
characteristic `p`, `p - 1` divides `2 * (g(F / K) - g(F̄ / K̄))`. -/
theorem mul_pred_dvd_two_mul_genus_drop (hF : IsFunctionField K F)
    (hex : IsIntegrallyClosedIn K F) [Algebra.IsGeometricallyReduced K F] :
    (p - 1) ∣
      2 * (genus K F -
        genus (FunctionField.algClosureConst K F) (FunctionField.algClosureExt K F)) := by
  rw [← sum_geomSingularityDegree_eq_genus_drop hF hex, Finset.mul_sum]
  exact Finset.dvd_sum fun P _ ↦ Place.mul_pred_dvd_two_mul_geomSingularityDegree p hF hex P

/-- Characteristic-`p` refinement of the singular-locus cardinality bound:
`(p - 1) * #{P | P.IsSingular} ≤ 2 * (g(F / K) - g(F̄ / K̄))`. -/
theorem mul_pred_mul_ncard_singularSet_le_two_mul_genus_drop (hF : IsFunctionField K F)
    (hex : IsIntegrallyClosedIn K F) [Algebra.IsGeometricallyReduced K F] :
    (p - 1) * {P : Place K F | P.IsSingular}.ncard ≤
      2 * (genus K F -
        genus (FunctionField.algClosureConst K F) (FunctionField.algClosureExt K F)) := by
  have hfin := FunctionField.finite_setOf_isSingular hF hex
  rw [Set.ncard_eq_toFinset_card _ hfin, ← sum_geomSingularityDegree_eq_genus_drop hF hex,
    Finset.mul_sum]
  calc
    (p - 1) * hfin.toFinset.card = ∑ _P ∈ hfin.toFinset, (p - 1) := by
      rw [Finset.sum_const, smul_eq_mul, mul_comm]
    _ ≤ ∑ P ∈ hfin.toFinset, 2 * P.geomSingularityDegree := by
      refine Finset.sum_le_sum fun P hP ↦ ?_
      have hpos : 0 < P.geomSingularityDegree :=
        (Place.isSingular_iff P).mp (hfin.mem_toFinset.mp hP)
      exact Nat.le_of_dvd (by omega)
        (Place.mul_pred_dvd_two_mul_geomSingularityDegree p hF hex P)

/-- In prime characteristic `p`, a place `P` is singular if and only if its first-step
`K^{1/p}`-singularity degree `Δ(P)` is positive. -/
theorem isSingular_iff_frobSingularityDegree_pos (hF : IsFunctionField K F)
    (hex : IsIntegrallyClosedIn K F) [Algebra.IsGeometricallyReduced K F] (P : Place K F) :
    P.IsSingular ↔ 0 < P.frobSingularityDegree p := by
  rw [Place.isSingular_iff]
  constructor
  · intro hpos
    by_contra hle
    have hzero : P.frobSingularityDegree p = 0 := by omega
    have hlt : P.frobSingularityDegree p < p ^ 0 := by simp [hzero]
    have hg0 := Place.geomSingularityDegree_eq_sum_range_of_lt p hF hex P hlt
    simp only [Finset.range_zero, Finset.sum_empty] at hg0
    omega
  · intro hpos
    rw [Place.geomSingularityDegree_eq_frobSingularityDegree_add p hF hex P]
    omega

/-- The effective Weil divisor `∑_P Δ(P) · P` recording the first-step `K^{1/p}`-singularity
degree of each place of `F / K` in prime characteristic `p`. -/
noncomputable def frobSingularityDivisor (hF : IsFunctionField K F)
    (hex : IsIntegrallyClosedIn K F) [Algebra.IsGeometricallyReduced K F] : Divisor K F :=
  Finsupp.onFinset (FunctionField.finite_setOf_isSingular hF hex).toFinset
    (fun P ↦ (P.frobSingularityDegree p : ℤ))
    (fun P hP ↦ by
      rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq,
        isSingular_iff_frobSingularityDegree_pos p hF hex P]
      exact Nat.pos_of_ne_zero (by exact_mod_cast hP))

/-- Definitional unfolding of `frobSingularityDivisor`. -/
theorem frobSingularityDivisor_def (hF : IsFunctionField K F)
    (hex : IsIntegrallyClosedIn K F) [Algebra.IsGeometricallyReduced K F] :
    frobSingularityDivisor p hF hex =
      Finsupp.onFinset (FunctionField.finite_setOf_isSingular hF hex).toFinset
        (fun P ↦ (P.frobSingularityDegree p : ℤ))
        (fun P hP ↦ by
          rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq,
            isSingular_iff_frobSingularityDegree_pos p hF hex P]
          exact Nat.pos_of_ne_zero (by exact_mod_cast hP)) := by
  rw [frobSingularityDivisor]

@[simp]
theorem coeff_frobSingularityDivisor (hF : IsFunctionField K F)
    (hex : IsIntegrallyClosedIn K F) [Algebra.IsGeometricallyReduced K F] (P : Place K F) :
    (frobSingularityDivisor p hF hex).coeff P = (P.frobSingularityDegree p : ℤ) := by
  rw [frobSingularityDivisor]
  rfl

/-- A place lies in the support of `frobSingularityDivisor` if and only if it is singular. -/
theorem mem_support_frobSingularityDivisor_iff (hF : IsFunctionField K F)
    (hex : IsIntegrallyClosedIn K F) [Algebra.IsGeometricallyReduced K F] (P : Place K F) :
    P ∈ (frobSingularityDivisor p hF hex).support ↔ P.IsSingular := by
  rw [WeilDivisor.mem_support_iff, coeff_frobSingularityDivisor,
    isSingular_iff_frobSingularityDegree_pos p hF hex P]
  omega

/-- The Frobenius singularity divisor is effective. -/
theorem frobSingularityDivisor_nonneg (hF : IsFunctionField K F)
    (hex : IsIntegrallyClosedIn K F) [Algebra.IsGeometricallyReduced K F] :
    0 ≤ frobSingularityDivisor p hF hex := by
  rw [WeilDivisor.nonneg_iff]
  intro P
  rw [coeff_frobSingularityDivisor]
  exact Nat.cast_nonneg _

/-- The Frobenius singularity divisor is dominated pointwise by the geometric singularity
divisor. -/
theorem frobSingularityDivisor_le_geomSingularityDivisor (hF : IsFunctionField K F)
    (hex : IsIntegrallyClosedIn K F) [Algebra.IsGeometricallyReduced K F] :
    frobSingularityDivisor p hF hex ≤ geomSingularityDivisor hF hex := by
  intro P
  change (frobSingularityDivisor p hF hex).coeff P ≤ (geomSingularityDivisor hF hex).coeff P
  rw [coeff_frobSingularityDivisor, coeff_geomSingularityDivisor,
    Place.geomSingularityDegree_eq_frobSingularityDegree_add p hF hex P, Nat.cast_add]
  linarith [Nat.cast_nonneg (α := ℤ) ((P.restrictFrob p 1).geomSingularityDegree)]

/-- The Frobenius singularity divisor and geometric singularity divisor share the exact same
support finset. -/
theorem support_frobSingularityDivisor_eq_geom (hF : IsFunctionField K F)
    (hex : IsIntegrallyClosedIn K F) [Algebra.IsGeometricallyReduced K F] :
    (frobSingularityDivisor p hF hex).support = (geomSingularityDivisor hF hex).support := by
  ext P
  rw [mem_support_frobSingularityDivisor_iff, mem_support_geomSingularityDivisor_iff]

/-- The Frobenius singularity divisor vanishes if and only if the genus does not drop over the
algebraic closure of the constant field. -/
theorem frobSingularityDivisor_eq_zero_iff_genus_eq (hF : IsFunctionField K F)
    (hex : IsIntegrallyClosedIn K F) [Algebra.IsGeometricallyReduced K F] :
    frobSingularityDivisor p hF hex = 0 ↔
      genus (FunctionField.algClosureConst K F) (FunctionField.algClosureExt K F) =
        genus K F := by
  rw [← geomSingularityDivisor_eq_zero_iff_genus_eq hF hex,
    ← Finsupp.support_eq_empty, ← Finsupp.support_eq_empty,
    support_frobSingularityDivisor_eq_geom p hF hex]

/-- Rearranged form of Stöhr's master local recurrence expressing the scaled drop
`2 * (Δ(P) - p * Δ(P₁))` directly in terms of the `P₁`-valuation of the Frobenius derivative
`D_{w₁}(w^p)`. -/
theorem two_mul_frobSingularityDrop_eq_differential_ord (hF : IsFunctionField K F)
    (hex : IsIntegrallyClosedIn K F) [Algebra.IsGeometricallyReduced K F]
    {P : Place K F} {w : F} (hw : P.IsLocalFrobeniusGenerator p w)
    {w₁ : FunctionField.frobeniusPullback K F p 1}
    (hw₁ : (P.restrictFrob p 1).IsLocalFrobeniusGenerator p w₁) :
    2 * ((P.frobSingularityDegree p : ℤ) -
        (p : ℤ) * ((P.restrictFrob p 1).frobSingularityDegree p : ℤ)) =
      ((p : ℤ) - 1) * ((P.restrictFrob p 1).degree : ℤ) *
        (P.restrictFrob p 1).ord
          (FunctionField.frobeniusDerivation p
            (FunctionField.isFunctionField_frobeniusPullback p hF 1) hw₁.notMem
            ⟨w ^ p, by
              simpa only [pow_one] using
                FunctionField.pow_mem_frobeniusPullback K F p 1 w⟩) := by
  have hrec := Place.two_mul_frobSingularityDegree_eq p hF hex hw hw₁
  linarith

/-- Equality holds in Stöhr's rapid-decrease inequality `p * Δ(P₁) ≤ Δ(P)` if and only if the
Frobenius derivative `D_{w₁}(w^p)` is a `P₁`-unit (has `P₁`-order zero). -/
theorem frobSingularityDegree_eq_mul_iff_differential_ord_eq_zero (hF : IsFunctionField K F)
    (hex : IsIntegrallyClosedIn K F) [Algebra.IsGeometricallyReduced K F]
    {P : Place K F} {w : F} (hw : P.IsLocalFrobeniusGenerator p w)
    {w₁ : FunctionField.frobeniusPullback K F p 1}
    (hw₁ : (P.restrictFrob p 1).IsLocalFrobeniusGenerator p w₁) :
    P.frobSingularityDegree p = p * (P.restrictFrob p 1).frobSingularityDegree p ↔
      (P.restrictFrob p 1).ord
        (FunctionField.frobeniusDerivation p
          (FunctionField.isFunctionField_frobeniusPullback p hF 1) hw₁.notMem
          ⟨w ^ p, by
            simpa only [pow_one] using
              FunctionField.pow_mem_frobeniusPullback K F p 1 w⟩) = 0 := by
  have hrec := two_mul_frobSingularityDrop_eq_differential_ord p hF hex hw hw₁
  have hp : (1 : ℤ) < (p : ℤ) := by
    exact_mod_cast (Fact.out : p.Prime).one_lt
  have hdeg : (1 : ℤ) ≤ ((P.restrictFrob p 1).degree : ℤ) := by
    exact_mod_cast (P.restrictFrob p 1).one_le_degree_of_isFunctionField
      (FunctionField.isFunctionField_frobeniusPullback p hF 1)
  have hfac : ((p : ℤ) - 1) * ((P.restrictFrob p 1).degree : ℤ) ≠ 0 := by nlinarith
  constructor
  · intro heq
    have hzero : 2 * ((P.frobSingularityDegree p : ℤ) -
        (p : ℤ) * ((P.restrictFrob p 1).frobSingularityDegree p : ℤ)) = 0 := by
      rw [heq, Nat.cast_mul, sub_self, mul_zero]
    rw [hzero] at hrec
    exact (mul_eq_zero.mp hrec.symm).resolve_left hfac
  · intro hord
    rw [hord, mul_zero] at hrec
    have hsub : (P.frobSingularityDegree p : ℤ) =
        (p : ℤ) * ((P.restrictFrob p 1).frobSingularityDegree p : ℤ) := by linarith
    exact_mod_cast hsub

/-- Differential criterion for nonsingularity in prime characteristic `p`: a place `P` is
nonsingular if and only if both `Δ(P₁) = 0` and `ord_{P₁}(D_{w₁}(w^p)) = 0`. -/
theorem not_isSingular_iff_frobSingularity_and_differential_ord_zero (hF : IsFunctionField K F)
    (hex : IsIntegrallyClosedIn K F) [Algebra.IsGeometricallyReduced K F]
    {P : Place K F} {w : F} (hw : P.IsLocalFrobeniusGenerator p w)
    {w₁ : FunctionField.frobeniusPullback K F p 1}
    (hw₁ : (P.restrictFrob p 1).IsLocalFrobeniusGenerator p w₁) :
    ¬ P.IsSingular ↔
      (P.restrictFrob p 1).frobSingularityDegree p = 0 ∧
        (P.restrictFrob p 1).ord
          (FunctionField.frobeniusDerivation p
            (FunctionField.isFunctionField_frobeniusPullback p hF 1) hw₁.notMem
            ⟨w ^ p, by
              simpa only [pow_one] using
                FunctionField.pow_mem_frobeniusPullback K F p 1 w⟩) = 0 := by
  rw [isSingular_iff_frobSingularityDegree_pos p hF hex P, not_lt, Nat.le_zero]
  constructor
  · intro hzero
    have hle := Place.mul_frobSingularityDegree_restrictFrob_one_le p hF hex P
    rw [hzero] at hle
    have hp : 0 < p := (Fact.out : p.Prime).pos
    have h1 : (P.restrictFrob p 1).frobSingularityDegree p = 0 := by
      nlinarith
    refine ⟨h1, ?_⟩
    exact (frobSingularityDegree_eq_mul_iff_differential_ord_eq_zero p hF hex hw hw₁).mp
      (by rw [hzero, h1, mul_zero])
  · rintro ⟨h1, hord⟩
    have heq := (frobSingularityDegree_eq_mul_iff_differential_ord_eq_zero p hF hex hw hw₁).mpr hord
    rw [heq, h1, mul_zero]

omit [CharP K p] in
/-- Every place `P` of a geometrically reduced function field `F / K` in prime characteristic `p`
admits an integral local Frobenius generator `w ∈ 𝒪_P` that is a separating transcendence basis
with nonvanishing Kähler differential `d w ≠ 0`. -/
theorem exists_localFrobeniusGenerator_kaehlerD_ne_zero (hF : IsFunctionField K F)
    [Algebra.IsGeometricallyReduced K F] (P : Place K F) :
    ∃ w : F, P.IsLocalFrobeniusGenerator p w ∧
      w ∈ P.integers ∧
      KaehlerDifferential.D K F w ≠ 0 ∧
      Transcendental K w ∧
      Algebra.IsSeparable K⟮w⟯ F := by
  obtain ⟨w, hw⟩ := Place.exists_isLocalFrobeniusGenerator p hF P
  have hD : KaehlerDifferential.D K F w ≠ 0 :=
    mt (FunctionField.D_eq_zero_iff_mem_frobeniusPullback_one p hF).mp hw.notMem
  obtain ⟨htr, hsep⟩ :=
    FunctionField.transcendental_and_isSeparable_adjoin_of_notMem_frobeniusPullback_one p hF
      hw.notMem
  exact ⟨w, hw, hw.mem_integers, hD, htr, hsep⟩

end CharacteristicP

/-! ### Section 5: Concrete Non-Vacuity Witnesses -/

section Witnesses

private theorem isGeometricallyReduced_ratFunc (K : Type*) [Field K] :
    Algebra.IsGeometricallyReduced K (RatFunc K) := by
  have hx : Transcendental K (RatFunc.X : RatFunc K) := RatFunc.transcendental_X
  have _ : Algebra.IsSeparable K⟮(RatFunc.X : RatFunc K)⟯ (RatFunc K) :=
    (TauCeti.isSeparable_adjoin_algebraMap_X_iff (k := K) (F := RatFunc K)).mpr inferInstance
  exact TauCeti.isGeometricallyReduced_of_separating hx

/-- For any base field `K`, the rational function field `RatFunc K` has vanishing geometric
singularity divisor, empty singular locus, and zero affine-model restriction on `K[X]`. -/
theorem ratFunc_geomSingularityDivisor_eq_zero (K : Type*) [Field K] :
    ∃ (hF : IsFunctionField K (RatFunc K)) (hex : IsIntegrallyClosedIn K (RatFunc K))
      (_ : Algebra.IsGeometricallyReduced K (RatFunc K)),
      geomSingularityDivisor hF hex = 0 ∧
        {P : Place K (RatFunc K) | P.IsSingular} = ∅ ∧
        Divisor.restrict K[X] (geomSingularityDivisor hF hex) = 0 := by
  have hred : Algebra.IsGeometricallyReduced K (RatFunc K) := isGeometricallyReduced_ratFunc K
  have hex : IsIntegrallyClosedIn K (RatFunc K) :=
    (TauCeti.algebraicClosure_eq_bot_iff_isIntegrallyClosedIn).mp
      (TauCeti.algebraicClosure_ratFunc K)
  have hdiv : geomSingularityDivisor (IsFunctionField.ratFunc K) hex = 0 :=
    geomSingularityDivisor_eq_zero_of_genus_zero (IsFunctionField.ratFunc K) hex
      (TauCeti.genus_ratFunc K)
  have hempty : {P : Place K (RatFunc K) | P.IsSingular} = ∅ := by
    rw [singularSet_eq_empty_iff_genus_eq (IsFunctionField.ratFunc K) hex]
    exact (geomSingularityDivisor_eq_zero_iff_genus_eq (IsFunctionField.ratFunc K) hex).mp hdiv
  exact ⟨IsFunctionField.ratFunc K, hex, hred, hdiv, hempty, by rw [hdiv, map_zero]⟩

private theorem ratFunc_witness_transport {K : Type*} [Field K]
    (alg₁ alg₂ : Algebra K (RatFunc K)) (halg : alg₁ = alg₂)
    (t₁ : @IsScalarTower K K[X] (RatFunc K) _ _ alg₁.toSMul)
    (t₂ : @IsScalarTower K K[X] (RatFunc K) _ _ alg₂.toSMul) :
    (let _ := alg₁; let _ := t₁
      ∃ (hF : IsFunctionField K (RatFunc K)) (hex : IsIntegrallyClosedIn K (RatFunc K))
        (_ : Algebra.IsGeometricallyReduced K (RatFunc K)),
        geomSingularityDivisor hF hex = 0 ∧
          {P : Place K (RatFunc K) | P.IsSingular} = ∅ ∧
          Divisor.restrict K[X] (geomSingularityDivisor hF hex) = 0) →
    (let _ := alg₂; let _ := t₂
      ∃ (hF : IsFunctionField K (RatFunc K)) (hex : IsIntegrallyClosedIn K (RatFunc K))
        (_ : Algebra.IsGeometricallyReduced K (RatFunc K)),
        geomSingularityDivisor hF hex = 0 ∧
          {P : Place K (RatFunc K) | P.IsSingular} = ∅ ∧
          Divisor.restrict K[X] (geomSingularityDivisor hF hex) = 0) := by
  subst halg
  exact id

/-- Concrete characteristic-zero non-vacuity witness on `RatFunc ℚ` and its polynomial affine
model `ℚ[X]`. -/
theorem ratFunc_geomSingularityDivisor_witness :
    ∃ (hF : IsFunctionField ℚ (RatFunc ℚ)) (hex : IsIntegrallyClosedIn ℚ (RatFunc ℚ))
      (_ : Algebra.IsGeometricallyReduced ℚ (RatFunc ℚ)),
      geomSingularityDivisor hF hex = 0 ∧
        {P : Place ℚ (RatFunc ℚ) | P.IsSingular} = ∅ ∧
        Divisor.restrict ℚ[X] (geomSingularityDivisor hF hex) = 0 :=
  ratFunc_witness_transport
    (RatFunc.instAlgebraOfPolynomial ℚ ℚ)
    DivisionRing.toRatAlgebra
    (Subsingleton.elim _ _)
    inferInstance
    inferInstance
    (ratFunc_geomSingularityDivisor_eq_zero ℚ)

/-- Concrete characteristic-`2` non-vacuity witness on `RatFunc (ZMod 2)` and `(ZMod 2)[X]`,
showing simultaneously the vanishing of the Frobenius and geometric singularity divisors, their
affine restrictions, and the nonvanishing Kähler differential `d X ≠ 0`. -/
theorem ratFunc_charTwo_frobSingularity_witness :
    ∃ (_ : Fact (Nat.Prime 2)) (_ : CharP (RatFunc (ZMod 2)) 2)
      (hF : IsFunctionField (ZMod 2) (RatFunc (ZMod 2)))
      (hex : IsIntegrallyClosedIn (ZMod 2) (RatFunc (ZMod 2)))
      (_ : Algebra.IsGeometricallyReduced (ZMod 2) (RatFunc (ZMod 2))),
      frobSingularityDivisor 2 hF hex = 0 ∧
        geomSingularityDivisor hF hex = 0 ∧
        KaehlerDifferential.D (ZMod 2) (RatFunc (ZMod 2)) RatFunc.X ≠ 0 ∧
        Divisor.restrict (Polynomial (ZMod 2)) (frobSingularityDivisor 2 hF hex) = 0 ∧
        Divisor.restrict (Polynomial (ZMod 2)) (geomSingularityDivisor hF hex) = 0 := by
  have _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have _ : CharP (RatFunc (ZMod 2)) 2 :=
    charP_of_injective_algebraMap (algebraMap (ZMod 2) (RatFunc (ZMod 2))).injective 2
  have hred : Algebra.IsGeometricallyReduced (ZMod 2) (RatFunc (ZMod 2)) :=
    isGeometricallyReduced_ratFunc (ZMod 2)
  have hex : IsIntegrallyClosedIn (ZMod 2) (RatFunc (ZMod 2)) :=
    (TauCeti.algebraicClosure_eq_bot_iff_isIntegrallyClosedIn).mp
      (TauCeti.algebraicClosure_ratFunc (ZMod 2))
  have hgeom : geomSingularityDivisor (IsFunctionField.ratFunc (ZMod 2)) hex = 0 :=
    geomSingularityDivisor_eq_zero_of_genus_zero (IsFunctionField.ratFunc (ZMod 2)) hex
      (TauCeti.genus_ratFunc (ZMod 2))
  have hfrob : frobSingularityDivisor 2 (IsFunctionField.ratFunc (ZMod 2)) hex = 0 := by
    rw [frobSingularityDivisor_eq_zero_iff_genus_eq]
    exact (geomSingularityDivisor_eq_zero_iff_genus_eq _ hex).mp hgeom
  refine ⟨inferInstance, inferInstance, IsFunctionField.ratFunc (ZMod 2), hex, hred, hfrob, hgeom,
    RatFunc.D_X_ne_zero (k := ZMod 2), ?_, ?_⟩
  · rw [hfrob, map_zero]
  · rw [hgeom, map_zero]

end Witnesses

end FieldTheory.DivisorKaehlerInterop
