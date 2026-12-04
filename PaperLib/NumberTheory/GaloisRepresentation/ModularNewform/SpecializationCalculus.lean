module

public import PaperLib.FieldTheory.FunctionField.ConstantExtensionNorm
public import PaperLib.FieldTheory.FunctionField.WeilReciprocity
public import PaperLib.NumberTheory.GaloisRepresentation.ModularNewform.DoubleFunctionField

import Mathlib.RingTheory.Flat.Basic
import Mathlib.RingTheory.Norm.Basic
import TauCeti.FieldTheory.FunctionField.Place.Existence
import TauCeti.FieldTheory.FunctionField.Place.Extension.Basic
import TauCeti.FieldTheory.FunctionField.Place.Extension.Degree
import TauCeti.FieldTheory.FunctionField.Place.RatFunc.Basic

/-!
# Finite-Span Actions, Specialization, and Reduction Calculus

Over an algebraically closed constant field `Ω` and one-variable algebraic function fields
`M / Ω`, `F / Ω`, this module develops the finite-span and specialization calculus on
`DoubleField Ω M F`:

1. Finite-span divisor and `Pic⁰` homomorphisms `algConormDiv`, `algNormDiv`, `spanDivisorHom`,
   and `spanPicZeroHom`, together with evaluation maps `evalAtPlace` at places of degree `1`.
2. Specialization `specDiv : Divisor M (DoubleField Ω M F) →+ Divisor Ω F` and `P`-reduction
   `reduceAtP : DoubleField Ω M F → F` via Laurent expansion at `constPlace F hM P`.
3. Reduction factorization via `Divisor.eval_conorm` (`map_evalAtPlace_eq_prod_of_monic_minpoly`),
   rational function identification `doubleFieldRatFuncEquiv`, and right-factor functoriality
   `doubleMapRight` commuting with `specDiv`, `Divisor.norm`, and `reduceAtP`.

## References
* M. Deuring, *Arithmetische Theorie der Korrespondenzen algebraischer Funktionenkörper I*,
  J. Reine Angew. Math. **177** (1937), 161–191.
* P. Roquette, *Arithmetischer Beweis der Riemannschen Vermutung in Kongruenzfunktionenkörpern
  beliebigen Geschlechts*, J. Reine Angew. Math. **191** (1953), 199–252.
-/

public section

open TauCeti TauCeti.AlgebraicGeometry
open scoped BigOperators IntermediateField LaurentSeries Polynomial TensorProduct WithZero

namespace PaperLib.GaloisRepresentation.ModularNewform.RoquetteRosatiPositivity

universe u

/-! ### 1. Finite-Span Divisor Actions, `Pic⁰` Maps, and Evaluation at Places -/

section SpanActions

variable {Ω M F L : Type u} [Field Ω] [Field M] [Field F] [Field L]
  [Algebra Ω M] [Algebra Ω F] [Algebra Ω L]

/-- Any `Ω`-algebra homomorphism `ι : M →ₐ[Ω] L` between one-variable function fields over `Ω`
makes `L` finite-dimensional over `M`. -/
theorem finiteDimensional_of_isFunctionField (hM : IsFunctionField Ω M)
    (hL : IsFunctionField Ω L) (ι : M →ₐ[Ω] L) :
    @FiniteDimensional M L _ _ ι.toRingHom.toAlgebra.toModule := by
  let _ : Algebra M L := ι.toRingHom.toAlgebra
  have _ : IsScalarTower Ω M L := IsScalarTower.of_algebraMap_eq fun c ↦ (ι.commutes c).symm
  obtain ⟨x, hx⟩ := hM.exists_transcendental
  have hx' : Transcendental Ω (ι x) := transcendental_iff.mpr fun p hp ↦
    transcendental_iff.mp hx p <| ι.injective <| by
      rw [map_zero, ← hp]; exact (Polynomial.aeval_algHom_apply ι x p).symm
  have _ : FiniteDimensional Ω⟮ι x⟯ L := hL.finiteDimensional_adjoin hx'
  have hsub : Ω⟮ι x⟯ ≤ ι.fieldRange := IntermediateField.adjoin_simple_le_iff.mpr ⟨x, rfl⟩
  obtain ⟨n, b, hb⟩ := Module.Finite.exists_fin (R := Ω⟮ι x⟯) (M := L)
  let f : (Fin n → M) →ₗ[M] L :=
    { toFun := fun g ↦ ∑ i, g i • b i
      map_add' := fun _ _ ↦ by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun _ _ ↦ by simp [Finset.smul_sum, mul_smul] }
  refine Module.Finite.of_surjective f fun z ↦ ?_
  have hz : z ∈ Submodule.span Ω⟮ι x⟯ (Set.range b) := hb.symm ▸ Submodule.mem_top
  rw [Submodule.mem_span_range_iff_exists_fun] at hz
  obtain ⟨c, rfl⟩ := hz
  have hc : ∀ i, ∃ m : M, ι m = (c i : L) := fun i ↦ hsub (c i).2
  refine ⟨fun i ↦ (hc i).choose, ?_⟩
  change ∑ i, (hc i).choose • b i = ∑ i, c i • b i
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  change ι (hc i).choose * b i = (c i : L) * b i
  rw [(hc i).choose_spec]

/-- Over an algebraically closed field `Ω`, every place of `F / Ω` has degree `1`. -/
theorem place_degree_eq_one [IsAlgClosed Ω] (hF : IsFunctionField Ω F) (P : Place Ω F) :
    P.degree = 1 :=
  have _ := P.finiteDimensional_residueField hF
  P.degree_eq_one_of_isAlgClosed_of_isIntegral

/-- Over an algebraically closed field `Ω`, every place of an algebraic extension `L / F` has
relative residue degree `1`. -/
theorem relativeDegree_eq_one_of_isAlgClosed [IsAlgClosed Ω] (hF : IsFunctionField Ω F)
    (hL : IsFunctionField Ω L) [Algebra F L] [IsScalarTower Ω F L] [Algebra.IsIntegral F L]
    (w : Place Ω L) : Place.relativeDegree Ω F w = 1 := by
  have hdeg := Place.degree_eq_degree_restrict_mul_relativeDegree Ω F w
  rw [place_degree_eq_one hL w, place_degree_eq_one hF (w.restrict Ω F), one_mul] at hdeg
  exact hdeg.symm

/-- Canonical `Ω`-algebra evaluation map `P.integers →ₐ[Ω] Ω` at a place of `F / Ω`. -/
@[expose] noncomputable def evalAtPlace [IsAlgClosed Ω] (hF : IsFunctionField Ω F) (P : Place Ω F) :
    P.integers →ₐ[Ω] Ω :=
  (P.residueFieldEquivOfDegreeEqOne (place_degree_eq_one hF P)).symm.toAlgHom.comp
    (IsScalarTower.toAlgHom Ω P.integers P.ResidueField)

theorem evalAtPlace_algebraMap [IsAlgClosed Ω] (hF : IsFunctionField Ω F) (P : Place Ω F)
    (c : Ω) : evalAtPlace hF P (algebraMap Ω P.integers c) = c :=
  (evalAtPlace hF P).commutes c

theorem evalAtPlace_eq_zero_iff [IsAlgClosed Ω] (hF : IsFunctionField Ω F) (P : Place Ω F)
    (x : P.integers) : evalAtPlace hF P x = 0 ↔ P.valuation (x : F) < 1 := by
  rw [evalAtPlace, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom,
    map_eq_zero_iff _ (AlgEquiv.injective _)]
  change IsLocalRing.residue P.integers x = 0 ↔ P.valuation (x : F) < 1
  rw [IsLocalRing.residue_eq_zero_iff, Place.mem_maximalIdeal_iff_valuation_lt_one]

theorem valuation_eq_one_of_evalAtPlace_ne_zero [IsAlgClosed Ω] (hF : IsFunctionField Ω F)
    (P : Place Ω F) {x : P.integers} (hx : evalAtPlace hF P x ≠ 0) :
    P.valuation (x : F) = 1 :=
  le_antisymm (P.mem_integers_iff.mp x.2)
    (not_lt.mp fun hlt ↦ hx ((evalAtPlace_eq_zero_iff hF P x).mpr hlt))

theorem evalAtPlace_eq_normResidue [IsAlgClosed Ω] (hF : IsFunctionField Ω F) (P : Place Ω F)
    (f : Fˣ) (hf : P.ord (f : F) = 0) :
    evalAtPlace hF P ⟨(f : F), P.mem_integers_iff_ord_nonneg.mpr hf.ge⟩ =
      (P.normResidue f hf : Ω) := by
  let e := P.residueFieldEquivOfDegreeEqOne (place_degree_eq_one hF P)
  rw [Place.coe_normResidue, ← Algebra.norm_eq_of_algEquiv e.symm, Algebra.norm_self,
    Place.coe_residueUnit]; rfl

theorem evalAtPlace_eq_laurentCoeff_zero [IsAlgClosed Ω] (hF : IsFunctionField Ω F)
    (P : Place Ω F) {t : F} (ht : P.ord t = 1) (x : P.integers) :
    evalAtPlace hF P x = (P.laurentSeriesExpansion (place_degree_eq_one hF P) ht x).coeff 0 := by
  have hP := place_degree_eq_one hF P
  set c := (P.laurentSeriesExpansion hP ht x).coeff 0
  have hfil := P.sub_sum_laurentCoeff_mem_filtration hP ht 1 (x : F)
  have hsum : ∑ j ∈ Finset.Ico (P.ord (x : F)) 1,
      algebraMap Ω F (P.laurentCoeff hP ht j (x : F)) * t ^ j = algebraMap Ω F c := by
    rcases (P.mem_integers_iff_ord_nonneg.mp x.2).eq_or_lt with h0 | hpos
    · rw [← h0, show Finset.Ico (0 : ℤ) 1 = {0} from rfl, Finset.sum_singleton, zpow_zero,
        mul_one, Place.laurentCoeff_apply]
    · have hc0 : c = 0 := by
        simpa [c, Place.laurentCoeff_apply] using P.laurentCoeff_eq_zero_of_lt_ord hP ht hpos
      rw [Finset.Ico_eq_empty (by omega), Finset.sum_empty, hc0, map_zero]
  rw [hsum] at hfil
  have h0 : evalAtPlace hF P (x - algebraMap Ω P.integers c) = 0 :=
    (evalAtPlace_eq_zero_iff hF P _).mpr <| (P.mem_filtration_iff.mp hfil).trans_lt <|
      WithZero.exp_lt_exp.mpr (by omega)
  rwa [map_sub, evalAtPlace_algebraMap, sub_eq_zero] at h0

/-- Principal divisor of a nonzero constant in `F / Ω` is zero. -/
theorem principal_algebraMap_eq_zero (hF : IsFunctionField Ω F) {c : Ω} (hc : c ≠ 0) :
    Divisor.principal hF (Units.mk0 (algebraMap Ω F c) ((map_ne_zero _).mpr hc)) = 0 :=
  WeilDivisor.ext fun P ↦ by
    rw [Divisor.coeff_principal, Units.val_mk0, WeilDivisor.coeff_zero]
    exact (P.ord_eq_iff_valuation_eq_exp_neg ((map_ne_zero _).mpr hc) (n := 0)).mpr
      (by simpa using P.isTrivialOn.1 c hc)

/-- Algebraic finrank `[L : M]` along an `Ω`-algebra homomorphism `ι : M →ₐ[Ω] L`. -/
@[expose] noncomputable def algFinrank (ι : M →ₐ[Ω] L) : ℕ :=
  @Module.finrank M L _ _ ι.toRingHom.toAlgebra.toModule

/-- Divisor conorm `Divisor Ω M →+ Divisor Ω L` along `ι : M →ₐ[Ω] L`. -/
@[expose] noncomputable def algConormDiv (hM : IsFunctionField Ω M) (hL : IsFunctionField Ω L)
    (ι : M →ₐ[Ω] L) : Divisor Ω M →+ Divisor Ω L :=
  let _ := ι.toRingHom.toAlgebra
  have _ : IsScalarTower Ω M L := IsScalarTower.of_algebraMap_eq fun c ↦ (ι.commutes c).symm
  have _ := finiteDimensional_of_isFunctionField hM hL ι
  Divisor.conorm Ω L

/-- Divisor norm `Divisor Ω L →+ Divisor Ω F` along `ι : F →ₐ[Ω] L`. -/
@[expose] noncomputable def algNormDiv (hF : IsFunctionField Ω F) (hL : IsFunctionField Ω L)
    (ι : F →ₐ[Ω] L) : Divisor Ω L →+ Divisor Ω F :=
  let _ := ι.toRingHom.toAlgebra
  have _ : IsScalarTower Ω F L := IsScalarTower.of_algebraMap_eq fun c ↦ (ι.commutes c).symm
  have _ := finiteDimensional_of_isFunctionField hF hL ι
  Divisor.norm F

/-- Finite-span divisor action `norm_ι₂ ∘ conorm_ι₁ : Divisor Ω M →+ Divisor Ω F`. -/
@[expose] noncomputable def spanDivisorHom (hM : IsFunctionField Ω M) (hF : IsFunctionField Ω F)
    (hL : IsFunctionField Ω L) (ι₁ : M →ₐ[Ω] L) (ι₂ : F →ₐ[Ω] L) :
    Divisor Ω M →+ Divisor Ω F :=
  (algNormDiv hF hL ι₂).comp (algConormDiv hM hL ι₁)

theorem spanDivisorHom_apply (hM : IsFunctionField Ω M) (hF : IsFunctionField Ω F)
    (hL : IsFunctionField Ω L) (ι₁ : M →ₐ[Ω] L) (ι₂ : F →ₐ[Ω] L) (D : Divisor Ω M) :
    spanDivisorHom hM hF hL ι₁ ι₂ D = algNormDiv hF hL ι₂ (algConormDiv hM hL ι₁ D) := rfl

theorem degree_algConormDiv (hM : IsFunctionField Ω M) (hL : IsFunctionField Ω L)
    (ι : M →ₐ[Ω] L) (D : Divisor Ω M) :
    Divisor.degree (algConormDiv hM hL ι D) = (algFinrank ι : ℤ) * Divisor.degree D :=
  let _ := ι.toRingHom.toAlgebra
  have _ : IsScalarTower Ω M L := IsScalarTower.of_algebraMap_eq fun c ↦ (ι.commutes c).symm
  have _ := finiteDimensional_of_isFunctionField hM hL ι
  Divisor.degree_conorm_of_finrank_eq_one Ω L hM (Module.finrank_self Ω) D

theorem degree_algNormDiv (hF : IsFunctionField Ω F) (hL : IsFunctionField Ω L)
    (ι : F →ₐ[Ω] L) (D : Divisor Ω L) :
    Divisor.degree (algNormDiv hF hL ι D) = Divisor.degree D :=
  let _ := ι.toRingHom.toAlgebra
  have _ : IsScalarTower Ω F L := IsScalarTower.of_algebraMap_eq fun c ↦ (ι.commutes c).symm
  have _ := finiteDimensional_of_isFunctionField hF hL ι
  Divisor.degree_norm D

theorem degree_spanDivisorHom (hM : IsFunctionField Ω M) (hF : IsFunctionField Ω F)
    (hL : IsFunctionField Ω L) (ι₁ : M →ₐ[Ω] L) (ι₂ : F →ₐ[Ω] L) (D : Divisor Ω M) :
    Divisor.degree (spanDivisorHom hM hF hL ι₁ ι₂ D) =
      (algFinrank ι₁ : ℤ) * Divisor.degree D := by
  rw [spanDivisorHom, AddMonoidHom.comp_apply, degree_algNormDiv, degree_algConormDiv]

theorem algConormDiv_nonneg (hM : IsFunctionField Ω M) (hL : IsFunctionField Ω L)
    (ι : M →ₐ[Ω] L) {D : Divisor Ω M} (hD : 0 ≤ D) : 0 ≤ algConormDiv hM hL ι D := by
  let _ := ι.toRingHom.toAlgebra
  have _ : IsScalarTower Ω M L := IsScalarTower.of_algebraMap_eq fun c ↦ (ι.commutes c).symm
  have _ := finiteDimensional_of_isFunctionField hM hL ι
  refine WeilDivisor.le_iff.mpr fun P' ↦ ?_
  change 0 ≤ (Divisor.conorm Ω L D).coeff P'
  rw [Divisor.coeff_conorm]
  exact mul_nonneg (Nat.cast_nonneg _) (WeilDivisor.le_iff.mp hD _)

theorem algNormDiv_nonneg (hF : IsFunctionField Ω F) (hL : IsFunctionField Ω L)
    (ι : F →ₐ[Ω] L) {D : Divisor Ω L} (hD : 0 ≤ D) : 0 ≤ algNormDiv hF hL ι D :=
  let _ := ι.toRingHom.toAlgebra
  have _ : IsScalarTower Ω F L := IsScalarTower.of_algebraMap_eq fun c ↦ (ι.commutes c).symm
  have _ := finiteDimensional_of_isFunctionField hF hL ι
  Divisor.norm_nonneg hD

theorem spanDivisorHom_nonneg (hM : IsFunctionField Ω M) (hF : IsFunctionField Ω F)
    (hL : IsFunctionField Ω L) (ι₁ : M →ₐ[Ω] L) (ι₂ : F →ₐ[Ω] L) {D : Divisor Ω M}
    (hD : 0 ≤ D) : 0 ≤ spanDivisorHom hM hF hL ι₁ ι₂ D :=
  algNormDiv_nonneg hF hL ι₂ (algConormDiv_nonneg hM hL ι₁ hD)

theorem algConormDiv_principal (hM : IsFunctionField Ω M) (hL : IsFunctionField Ω L)
    (ι : M →ₐ[Ω] L) (z : Mˣ) :
    algConormDiv hM hL ι (Divisor.principal hM z) =
      Divisor.principal hL (Units.map (ι : M →* L) z) :=
  let _ := ι.toRingHom.toAlgebra
  have _ : IsScalarTower Ω M L := IsScalarTower.of_algebraMap_eq fun c ↦ (ι.commutes c).symm
  have _ := finiteDimensional_of_isFunctionField hM hL ι
  (Divisor.conorm_principal Ω L hM hL z).trans (congrArg (Divisor.principal hL) (Units.ext rfl))

theorem algNormDiv_principal (hF : IsFunctionField Ω F) (hL : IsFunctionField Ω L)
    (ι : F →ₐ[Ω] L) (z : Lˣ) :
    ∃ u : Fˣ, algNormDiv hF hL ι (Divisor.principal hL z) = Divisor.principal hF u :=
  let _ := ι.toRingHom.toAlgebra
  have _ : IsScalarTower Ω F L := IsScalarTower.of_algebraMap_eq fun c ↦ (ι.commutes c).symm
  have _ := finiteDimensional_of_isFunctionField hF hL ι
  ⟨Algebra.normUnits F z, Divisor.norm_principal F hF hL z⟩

theorem algNormDiv_algEquiv_principal (hF : IsFunctionField Ω F) (hL : IsFunctionField Ω L)
    (e : F ≃ₐ[Ω] L) (z : Lˣ) :
    algNormDiv hF hL e.toAlgHom (Divisor.principal hL z) =
      Divisor.principal hF (Units.map e.symm.toMonoidHom z) := by
  let _ := e.toAlgHom.toRingHom.toAlgebra
  have _ : IsScalarTower Ω F L := IsScalarTower.of_algebraMap_eq fun c ↦ (e.commutes c).symm
  have _ := finiteDimensional_of_isFunctionField hF hL e.toAlgHom
  change Divisor.norm F (Divisor.principal hL z) = _
  rw [Divisor.norm_principal F hF hL z]
  congr 1; apply Units.ext
  let eF : F ≃ₐ[F] L := AlgEquiv.ofRingEquiv (f := e.toRingEquiv) fun _ ↦ rfl
  rw [Algebra.coe_normUnits, Units.coe_map, ← Algebra.norm_eq_of_algEquiv eF.symm,
    Algebra.norm_self]; rfl

theorem spanDivisorHom_principal (hM : IsFunctionField Ω M) (hF : IsFunctionField Ω F)
    (hL : IsFunctionField Ω L) (ι₁ : M →ₐ[Ω] L) (ι₂ : F →ₐ[Ω] L) (z : Mˣ) :
    ∃ u : Fˣ, spanDivisorHom hM hF hL ι₁ ι₂ (Divisor.principal hM z) = Divisor.principal hF u := by
  rw [spanDivisorHom, AddMonoidHom.comp_apply, algConormDiv_principal]
  exact algNormDiv_principal hF hL ι₂ _

theorem algConormDiv_comp {L' : Type u} [Field L'] [Algebra Ω L']
    (hM : IsFunctionField Ω M) (hL : IsFunctionField Ω L) (hL' : IsFunctionField Ω L')
    (ι : M →ₐ[Ω] L) (π : L →ₐ[Ω] L') (D : Divisor Ω M) :
    algConormDiv hM hL' (π.comp ι) D = algConormDiv hL hL' π (algConormDiv hM hL ι D) :=
  let _ := ι.toRingHom.toAlgebra
  let _ := π.toRingHom.toAlgebra
  let _ := (π.comp ι).toRingHom.toAlgebra
  have _ : IsScalarTower Ω M L := IsScalarTower.of_algebraMap_eq fun c ↦ (ι.commutes c).symm
  have _ : IsScalarTower Ω L L' := IsScalarTower.of_algebraMap_eq fun c ↦ (π.commutes c).symm
  have _ : IsScalarTower Ω M L' :=
    IsScalarTower.of_algebraMap_eq fun c ↦ ((π.comp ι).commutes c).symm
  have _ : IsScalarTower M L L' := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have _ := finiteDimensional_of_isFunctionField hM hL ι
  have _ := finiteDimensional_of_isFunctionField hL hL' π
  have _ := finiteDimensional_of_isFunctionField hM hL' (π.comp ι)
  (Divisor.conorm_conorm Ω Ω L L' D).symm

theorem algNormDiv_comp {L' : Type u} [Field L'] [Algebra Ω L']
    (hF : IsFunctionField Ω F) (hL : IsFunctionField Ω L) (hL' : IsFunctionField Ω L')
    (ι : F →ₐ[Ω] L) (π : L →ₐ[Ω] L') (D : Divisor Ω L') :
    algNormDiv hF hL' (π.comp ι) D = algNormDiv hF hL ι (algNormDiv hL hL' π D) :=
  let _ := ι.toRingHom.toAlgebra
  let _ := π.toRingHom.toAlgebra
  let _ := (π.comp ι).toRingHom.toAlgebra
  have _ : IsScalarTower Ω F L := IsScalarTower.of_algebraMap_eq fun c ↦ (ι.commutes c).symm
  have _ : IsScalarTower Ω L L' := IsScalarTower.of_algebraMap_eq fun c ↦ (π.commutes c).symm
  have _ : IsScalarTower Ω F L' :=
    IsScalarTower.of_algebraMap_eq fun c ↦ ((π.comp ι).commutes c).symm
  have _ : IsScalarTower F L L' := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have _ := finiteDimensional_of_isFunctionField hF hL ι
  have _ := finiteDimensional_of_isFunctionField hL hL' π
  have _ := finiteDimensional_of_isFunctionField hF hL' (π.comp ι)
  (Divisor.norm_norm (k := Ω) (F := F) (F' := L) (F'' := L') D).symm

theorem algNormDiv_id (hF : IsFunctionField Ω F) (D : Divisor Ω F) :
    algNormDiv hF hF (AlgHom.id Ω F) D = D := by
  let _ := (AlgHom.id Ω F).toRingHom.toAlgebra
  have _ : IsScalarTower Ω F F := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have _ := finiteDimensional_of_isFunctionField hF hF (AlgHom.id Ω F)
  change Divisor.norm F D = D
  induction D using Finsupp.induction_linear with
  | zero => simp
  | add _ _ h₁ h₂ => simp [h₁, h₂]
  | single P n =>
    rw [WeilDivisor.single_eq_zsmul_ofPoint, map_zsmul, Divisor.norm_ofPoint]
    have hr : P.restrict Ω F = P := Place.eq_of_integers_le fun _ hx ↦
      (Place.mem_integers_restrict_iff Ω F P _).mp hx
    have hdeg := Place.degree_eq_degree_restrict_mul_relativeDegree Ω F P
    rw [hr] at hdeg
    have _ := P.finiteDimensional_residueField hF
    have hpos : 0 < P.degree := by rw [Place.degree_eq_finrank]; exact Module.finrank_pos
    have h1 : Place.relativeDegree Ω F P = 1 :=
      Nat.eq_of_mul_eq_mul_left hpos (by simpa using hdeg.symm)
    rw [hr, h1, Nat.cast_one, one_zsmul]

theorem algNormDiv_algConormDiv (hM : IsFunctionField Ω M) (hL : IsFunctionField Ω L)
    (ι : M →ₐ[Ω] L) (D : Divisor Ω M) :
    algNormDiv hM hL ι (algConormDiv hM hL ι D) = (algFinrank ι : ℤ) • D :=
  let _ := ι.toRingHom.toAlgebra
  have _ : IsScalarTower Ω M L := IsScalarTower.of_algebraMap_eq fun c ↦ (ι.commutes c).symm
  have _ := finiteDimensional_of_isFunctionField hM hL ι
  Divisor.norm_conorm hM D

theorem spanDivisorHom_comp_tower {L' : Type u} [Field L'] [Algebra Ω L']
    (hM : IsFunctionField Ω M) (hF : IsFunctionField Ω F) (hL : IsFunctionField Ω L)
    (hL' : IsFunctionField Ω L') (ι₁ : M →ₐ[Ω] L) (ι₂ : F →ₐ[Ω] L) (π : L →ₐ[Ω] L')
    (D : Divisor Ω M) :
    spanDivisorHom hM hF hL' (π.comp ι₁) (π.comp ι₂) D =
      (algFinrank π : ℤ) • spanDivisorHom hM hF hL ι₁ ι₂ D := by
  rw [spanDivisorHom, AddMonoidHom.comp_apply, algConormDiv_comp, algNormDiv_comp,
    algNormDiv_algConormDiv, map_zsmul]; rfl

/-- Finite-span homomorphism on degree-zero Picard groups `Pic⁰(M/Ω) →+ Pic⁰(F/Ω)`. -/
@[expose] noncomputable def spanPicZeroHom (hM : IsFunctionField Ω M) (hF : IsFunctionField Ω F)
    (hL : IsFunctionField Ω L) (ι₁ : M →ₐ[Ω] L) (ι₂ : F →ₐ[Ω] L) :
    PicZero hM →+ PicZero hF := by
  let _ := ι₁.toRingHom.toAlgebra
  have _ : IsScalarTower Ω M L := IsScalarTower.of_algebraMap_eq fun c ↦ (ι₁.commutes c).symm
  have _ := finiteDimensional_of_isFunctionField hM hL ι₁
  let f₁ := PaperLib.FunctionField.conormDegreeZeroClassGroup hM hL
  let _ := ι₂.toRingHom.toAlgebra
  have _ : IsScalarTower Ω F L := IsScalarTower.of_algebraMap_eq fun c ↦ (ι₂.commutes c).symm
  have _ := finiteDimensional_of_isFunctionField hF hL ι₂
  exact (Divisor.normDegreeZeroClassGroup F hF hL).comp f₁

theorem coe_spanPicZeroHom_mk (hM : IsFunctionField Ω M) (hF : IsFunctionField Ω F)
    (hL : IsFunctionField Ω L) (ι₁ : M →ₐ[Ω] L) (ι₂ : F →ₐ[Ω] L)
    (D : Divisor Ω M) (hD : Divisor.degree D = 0) :
    (spanPicZeroHom hM hF hL ι₁ ι₂ ⟨(Place.orderSystem hM).divisorClass D, by
        rw [AddMonoidHom.mem_ker, Divisor.degreeClass_divisorClass, hD]⟩ :
      (Place.orderSystem hF).ClassGroup) =
      (Place.orderSystem hF).divisorClass (spanDivisorHom hM hF hL ι₁ ι₂ D) := by
  let _ := ι₁.toRingHom.toAlgebra
  have _ : IsScalarTower Ω M L := IsScalarTower.of_algebraMap_eq fun c ↦ (ι₁.commutes c).symm
  have _ := finiteDimensional_of_isFunctionField hM hL ι₁
  let _ := ι₂.toRingHom.toAlgebra
  have _ : IsScalarTower Ω F L := IsScalarTower.of_algebraMap_eq fun c ↦ (ι₂.commutes c).symm
  have _ := finiteDimensional_of_isFunctionField hF hL ι₂
  simp only [spanPicZeroHom, AddMonoidHom.comp_apply, Divisor.coe_normDegreeZeroClassGroup_apply,
    PaperLib.FunctionField.coe_conormDegreeZeroClassGroup_apply,
    Divisor.conormClassGroup_divisorClass, Divisor.normClassGroup_divisorClass]; rfl

end SpanActions

/-! ### 2. Specialization `specDiv`, Reduction `reduceAtP`, and Functoriality -/

section Specialization

variable {Ω M F : Type u} [Field Ω] [IsAlgClosed Ω] [Field M] [Field F]
  [Algebra Ω M] [Algebra Ω F]

/-- Divisor action `Divisor Ω M →+ Divisor Ω F` attached to a prime correspondence. -/
@[expose] noncomputable def specDivPrime (hM : IsFunctionField Ω M) (hF : IsFunctionField Ω F)
    [IsDomain (M ⊗[Ω] F)] (v : NonConstPlace Ω M F) : Divisor Ω M →+ Divisor Ω F :=
  spanDivisorHom hM hF (PrimeCorrField.isFunctionField v hM hF)
    (PrimeCorrField.leftHom v) (PrimeCorrField.rightHom v)

omit [IsAlgClosed Ω] in
theorem specDivPrime_def (hM : IsFunctionField Ω M) (hF : IsFunctionField Ω F)
    [IsDomain (M ⊗[Ω] F)] (v : NonConstPlace Ω M F) :
    specDivPrime hM hF v = spanDivisorHom hM hF (PrimeCorrField.isFunctionField v hM hF)
      (PrimeCorrField.leftHom v) (PrimeCorrField.rightHom v) := rfl

/-- Specialization `specDiv hM hF P : Divisor M (DoubleField Ω M F) →+ Divisor Ω F` sending
`constPlace M hF Q ↦ Q` and each non-constant place `v ↦ specDivPrime v (ofPoint P)`. -/
@[expose] noncomputable def specDiv (hM : IsFunctionField Ω M) (hF : IsFunctionField Ω F)
    [IsDomain (M ⊗[Ω] F)] (P : Place Ω M) : Divisor M (DoubleField Ω M F) →+ Divisor Ω F := by
  classical
  exact Finsupp.liftAddHom fun v : Place M (DoubleField Ω M F) ↦
    if hv : v ∈ Set.range (constPlace M hF) then
      { toFun := fun n ↦ n • WeilDivisor.ofPoint hv.choose
        map_zero' := zero_zsmul _, map_add' := fun _ _ ↦ add_zsmul _ _ _ }
    else
      { toFun := fun n ↦
          n • specDivPrime hM hF ⟨v, (mem_nonConstPlace_iff hF v).mpr hv⟩ (WeilDivisor.ofPoint P)
        map_zero' := zero_zsmul _, map_add' := fun _ _ ↦ add_zsmul _ _ _ }

@[simp]
theorem specDiv_ofPoint_constPlace (hM : IsFunctionField Ω M) (hF : IsFunctionField Ω F)
    [IsDomain (M ⊗[Ω] F)] (P : Place Ω M) (Q : Place Ω F) :
    specDiv hM hF P (WeilDivisor.ofPoint (constPlace M hF Q)) = WeilDivisor.ofPoint Q := by
  classical
  have hmem : constPlace M hF Q ∈ Set.range (constPlace M hF) := ⟨Q, rfl⟩
  rw [← one_zsmul (WeilDivisor.ofPoint _), ← WeilDivisor.single_eq_zsmul_ofPoint, specDiv,
    Finsupp.liftAddHom_apply_single, dite_eq_left hmem]
  simp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk, one_zsmul]
  rw [constPlace_injective hF hmem.choose_spec]

@[simp]
theorem specDiv_ofPoint_nonConst (hM : IsFunctionField Ω M) (hF : IsFunctionField Ω F)
    [IsDomain (M ⊗[Ω] F)] (P : Place Ω M) (v : NonConstPlace Ω M F) :
    specDiv hM hF P (WeilDivisor.ofPoint v.1) = specDivPrime hM hF v (WeilDivisor.ofPoint P) := by
  classical
  have hnot : v.1 ∉ Set.range (constPlace M hF) := (mem_nonConstPlace_iff hF v.1).mp v.2
  rw [← one_zsmul (WeilDivisor.ofPoint v.1), ← WeilDivisor.single_eq_zsmul_ofPoint, specDiv,
    Finsupp.liftAddHom_apply_single, dite_eq_right hnot]
  simp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk, one_zsmul]

@[simp]
theorem specDiv_constConorm (hM : IsFunctionField Ω M) (hF : IsFunctionField Ω F)
    [IsDomain (M ⊗[Ω] F)] (P : Place Ω M) (D : Divisor Ω F) :
    specDiv hM hF P (constConorm M hF D) = D := by
  induction D using Finsupp.induction_linear with
  | zero => simp
  | add _ _ h₁ h₂ => simp [h₁, h₂]
  | single Q n =>
    rw [WeilDivisor.single_eq_zsmul_ofPoint, map_zsmul, map_zsmul, constConorm_ofPoint,
      specDiv_ofPoint_constPlace]

theorem degree_specDiv (hM : IsFunctionField Ω M) (hF : IsFunctionField Ω F)
    [IsDomain (M ⊗[Ω] F)] (P : Place Ω M) (D : Divisor M (DoubleField Ω M F)) :
    Divisor.degree (specDiv hM hF P D) = Divisor.degree D := by
  induction D using Finsupp.induction_linear with
  | zero => simp
  | add _ _ h₁ h₂ => simp [h₁, h₂]
  | single v n =>
    rw [WeilDivisor.single_eq_zsmul_ofPoint, map_zsmul, Divisor.degree_zsmul, Divisor.degree_zsmul]
    congr 1
    by_cases hv : v ∈ Set.range (constPlace M hF)
    · rcases hv with ⟨Q, rfl⟩
      rw [specDiv_ofPoint_constPlace, Divisor.degree_ofPoint, Divisor.degree_ofPoint,
        place_degree_eq_one hF Q, constPlace_degree]
    · let vnc : NonConstPlace Ω M F := ⟨v, (mem_nonConstPlace_iff hF v).mpr hv⟩
      change Divisor.degree (specDiv hM hF P (WeilDivisor.ofPoint vnc.1)) = _
      rw [specDiv_ofPoint_nonConst, specDivPrime, degree_spanDivisorHom, Divisor.degree_ofPoint,
        place_degree_eq_one hM P, Nat.cast_one, mul_one, Divisor.degree_ofPoint,
        Place.degree_eq_finrank]; rfl

theorem specDiv_nonneg (hM : IsFunctionField Ω M) (hF : IsFunctionField Ω F)
    [IsDomain (M ⊗[Ω] F)] (P : Place Ω M) {D : Divisor M (DoubleField Ω M F)} (hD : 0 ≤ D) :
    0 ≤ specDiv hM hF P D := by
  rw [WeilDivisor.eq_sum_coeff_smul_ofPoint D, map_sum]
  refine Finset.sum_nonneg fun v _ ↦ ?_
  rw [map_zsmul]
  refine zsmul_nonneg ?_ (WeilDivisor.coeff_le_coeff hD v)
  by_cases hv : v ∈ Set.range (constPlace M hF)
  · rcases hv with ⟨Q, rfl⟩; rw [specDiv_ofPoint_constPlace]; exact WeilDivisor.ofPoint_nonneg Q
  · let vnc : NonConstPlace Ω M F := ⟨v, (mem_nonConstPlace_iff hF v).mpr hv⟩
    change 0 ≤ specDiv hM hF P (WeilDivisor.ofPoint vnc.1)
    rw [specDiv_ofPoint_nonConst]
    exact spanDivisorHom_nonneg hM hF _ _ _ (WeilDivisor.ofPoint_nonneg P)

theorem specDiv_principal_includeRight (hM : IsFunctionField Ω M) (hF : IsFunctionField Ω F)
    [IsDomain (M ⊗[Ω] F)] (P : Place Ω M) (w : Fˣ) :
    specDiv hM hF P (Divisor.principal (isFunctionField_doubleField (K := M) hF)
      (Units.map (includeRightDF Ω M F : F →* DoubleField Ω M F) w)) = Divisor.principal hF w := by
  rw [← constConorm_principal, specDiv_constConorm]

/-- Canonical Laurent embedding `DoubleField Ω M F →+* LaurentSeries F` at `P : Place Ω M`. -/
@[expose] noncomputable def doubleToLaurentAt (hM : IsFunctionField Ω M)
    [IsDomain (F ⊗[Ω] M)] (P : Place Ω M) :
    DoubleField Ω M F →+* LaurentSeries F :=
  (doubleToLaurent (K := F) hM P (P.exists_ne_zero_ord_eq 1).choose_spec.2).comp
    (swapDF Ω M F).toRingHom

/-- Reduction modulo `P : Place Ω M` of an element of `DoubleField Ω M F`. -/
@[expose] noncomputable def reduceAtP (hM : IsFunctionField Ω M)
    [IsDomain (F ⊗[Ω] M)] (P : Place Ω M) (z : DoubleField Ω M F) : F :=
  (doubleToLaurentAt hM P z).coeff 0

@[simp]
theorem reduceAtP_zero (hM : IsFunctionField Ω M) [IsDomain (F ⊗[Ω] M)] (P : Place Ω M) :
    reduceAtP hM P (0 : DoubleField Ω M F) = 0 := by simp [reduceAtP]

theorem constPlace_valuation_swapDF (hM : IsFunctionField Ω M)
    [IsDomain (F ⊗[Ω] M)] (P : Place Ω M) (z : DoubleField Ω M F) :
    (constPlace F hM P).valuation (swapDF Ω M F z) = Valued.v (doubleToLaurentAt hM P z) := rfl

theorem doubleToLaurentAt_coeff_lt_zero (hM : IsFunctionField Ω M)
    [IsDomain (F ⊗[Ω] M)] (P : Place Ω M) {z : DoubleField Ω M F}
    (hz : swapDF Ω M F z ∈ (constPlace F hM P).integers) {n : ℤ} (hn : n < 0) :
    (doubleToLaurentAt hM P z).coeff n = 0 :=
  ((_root_.LaurentSeries.valuation_le_iff_coeff_lt_eq_zero F).mp
    ((constPlace F hM P).mem_integers_iff.mp hz)) n hn

theorem reduceAtP_add (hM : IsFunctionField Ω M)
    [IsDomain (F ⊗[Ω] M)] (P : Place Ω M) (z₁ z₂ : DoubleField Ω M F) :
    reduceAtP hM P (z₁ + z₂) = reduceAtP hM P z₁ + reduceAtP hM P z₂ := by
  simp only [reduceAtP, RingHom.map_add, HahnSeries.coeff_add]

theorem reduceAtP_mul (hM : IsFunctionField Ω M)
    [IsDomain (F ⊗[Ω] M)] (P : Place Ω M) {z₁ z₂ : DoubleField Ω M F}
    (h₁ : swapDF Ω M F z₁ ∈ (constPlace F hM P).integers)
    (h₂ : swapDF Ω M F z₂ ∈ (constPlace F hM P).integers) :
    reduceAtP hM P (z₁ * z₂) = reduceAtP hM P z₁ * reduceAtP hM P z₂ := by
  rw [reduceAtP, reduceAtP, reduceAtP, RingHom.map_mul, HahnSeries.coeff_mul]
  set a := doubleToLaurentAt hM P z₁; set b := doubleToLaurentAt hM P z₂
  have hzero : ∀ ij ∈ Finset.antidiagonal a.isPWO_support b.isPWO_support 0, ij = (0, 0) := by
    intro ij hij; rw [Finset.mem_antidiagonal] at hij
    have hx1 : 0 ≤ ij.1 := by_contra fun h ↦
      hij.1 (doubleToLaurentAt_coeff_lt_zero hM P h₁ (not_le.mp h))
    have hx2 : 0 ≤ ij.2 := by_contra fun h ↦
      hij.2.1 (doubleToLaurentAt_coeff_lt_zero hM P h₂ (not_le.mp h))
    exact Prod.ext (by omega) (by omega)
  by_cases hmem : (0, 0) ∈ Finset.antidiagonal a.isPWO_support b.isPWO_support 0
  · rw [Finset.sum_eq_single_of_mem (0, 0) hmem fun ij hij hne ↦ (hne (hzero ij hij)).elim]
  · rw [Finset.sum_eq_zero fun ij hij ↦ (hmem (hzero ij hij ▸ hij)).elim]
    rw [Finset.mem_antidiagonal] at hmem
    by_cases ha0 : a.coeff 0 = 0
    · simp [ha0]
    · have hb0 : b.coeff 0 = 0 := by_contra fun hb ↦ hmem ⟨ha0, hb, add_zero 0⟩
      simp [hb0]

@[simp]
theorem reduceAtP_includeRight (hM : IsFunctionField Ω M)
    [IsDomain (F ⊗[Ω] M)] (P : Place Ω M) (f : F) :
    reduceAtP hM P (includeRightDF Ω M F f) = f := by
  change (doubleToLaurent (K := F) hM P _ (swapDF Ω M F (includeRightDF Ω M F f))).coeff 0 = f
  rw [swapDF_includeRight, includeLeftDF_apply,
    doubleToLaurent_includeLeft, HahnSeries.algebraMap_apply', PowerSeries.algebraMap_eq,
    HahnSeries.ofPowerSeries_C]; simp [HahnSeries.C_apply]

theorem reduceAtP_includeLeft (hM : IsFunctionField Ω M)
    [IsDomain (F ⊗[Ω] M)] (P : Place Ω M) (m : P.integers) :
    reduceAtP hM P (includeLeftDF Ω M F m) = algebraMap Ω F (evalAtPlace hM P m) := by
  change (doubleToLaurent (K := F) hM P _ (swapDF Ω M F (includeLeftDF Ω M F m))).coeff 0 = _
  rw [swapDF_includeLeft, doubleToLaurent_includeRight, HahnSeries.mapRingHom_apply,
    HahnSeries.map_coeff,
    evalAtPlace_eq_laurentCoeff_zero hM P (P.exists_ne_zero_ord_eq 1).choose_spec.2 m]

theorem reduceAtP_ne_zero_iff (hM : IsFunctionField Ω M)
    [IsDomain (M ⊗[Ω] F)] [IsDomain (F ⊗[Ω] M)] (P : Place Ω M) {z : DoubleField Ω M F}
    (hz : swapDF Ω M F z ∈ (constPlace F hM P).integers) (hz0 : z ≠ 0) :
    reduceAtP hM P z ≠ 0 ↔ (constPlace F hM P).ord (swapDF Ω M F z) = 0 := by
  have hle : Valued.v (doubleToLaurentAt hM P z) ≤ 1 := (constPlace F hM P).mem_integers_iff.mp hz
  have hlt_iff : Valued.v (doubleToLaurentAt hM P z) < 1 ↔ reduceAtP hM P z = 0 := by
    have hle1 : Valued.v (doubleToLaurentAt hM P z) < 1 ↔
        Valued.v (doubleToLaurentAt hM P z) ≤ WithZero.exp (-1) := by
      cases hv : Valued.v (doubleToLaurentAt hM P z) with
      | zero => simp
      | coe a =>
        change (a : ℤᵐ⁰) < WithZero.exp 0 ↔ (a : ℤᵐ⁰) ≤ WithZero.exp (-1)
        simp only [WithZero.exp, WithZero.coe_lt_coe, WithZero.coe_le_coe,
          ← Multiplicative.toAdd_lt, ← Multiplicative.toAdd_le, toAdd_ofAdd]; omega
    rw [hle1, _root_.LaurentSeries.valuation_le_iff_coeff_lt_eq_zero F (D := 1)]
    refine ⟨fun h ↦ h 0 (by omega), fun h0 n hn ↦ ?_⟩
    rcases (Int.lt_add_one_iff.mp (show n < 0 + 1 by omega)).lt_or_eq with hlt | rfl
    · exact doubleToLaurentAt_coeff_lt_zero hM P hz hlt
    · exact h0
  have hord0 : (constPlace F hM P).ord (swapDF Ω M F z) = 0 ↔
      (constPlace F hM P).valuation (swapDF Ω M F z) = 1 := by
    simpa using (constPlace F hM P).ord_eq_iff_valuation_eq_exp_neg
      ((map_ne_zero _).mpr hz0) (n := 0)
  rw [hord0]
  exact ⟨fun hne ↦ le_antisymm hle (not_lt.mp (hlt_iff.not.mpr hne)),
    fun hv1 h0 ↦ (hlt_iff.mpr h0).ne hv1⟩

/-- For a primitive generator `β` of a finite extension `L / K` (`K⟮β⟯ = ⊤`), the field norm
`N_{L/K}(c - β)` equals `(minpoly K β).eval c`. -/
theorem norm_sub_eq_eval_minpoly {K L : Type*} [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] {β : L} (hβ : K⟮β⟯ = ⊤) (c : K) :
    Algebra.norm K (algebraMap K L c - β) = (minpoly K β).eval c := by
  let β' : L := algebraMap K L c - β
  have hβ' : K⟮β'⟯ = ⊤ := eq_top_iff.mpr <| hβ ▸ IntermediateField.adjoin_simple_le_iff.mpr <| by
    rw [show β = algebraMap K L c - β' by simp [β']]
    exact sub_mem (IntermediateField.algebraMap_mem _ c)
      (IntermediateField.mem_adjoin_simple_self K β')
  let pb' : PowerBasis K L :=
    (IntermediateField.adjoin.powerBasis (Algebra.IsIntegral.isIntegral (R := K) β')).map
      ((IntermediateField.equivOfEq hβ').trans IntermediateField.topEquiv)
  let pb : PowerBasis K L :=
    (IntermediateField.adjoin.powerBasis (Algebra.IsIntegral.isIntegral (R := K) β)).map
      ((IntermediateField.equivOfEq hβ).trans IntermediateField.topEquiv)
  have hgen' : pb'.gen = β' := rfl
  have hgen : pb.gen = β := rfl
  let g : K[X] := Polynomial.C c - Polynomial.X
  have hg_deg : g.natDegree = 1 := by simp [g, sub_eq_add_neg, add_comm]
  have hg_lc : g.leadingCoeff = -1 := by rw [Polynomial.leadingCoeff, hg_deg]; simp [g]
  let d := (minpoly K β).natDegree
  let p : K[X] := Polynomial.C ((-1 : K) ^ d) * (minpoly K β).comp g
  have hmin_m : (minpoly K β).Monic := minpoly.monic (Algebra.IsIntegral.isIntegral β)
  have hp_deg : p.natDegree = d := by
    rw [Polynomial.natDegree_C_mul (pow_ne_zero d (by norm_num)), Polynomial.natDegree_comp,
      hg_deg, mul_one]
  have hp_m : p.Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
      Polynomial.leadingCoeff_comp (by omega), hmin_m.leadingCoeff, one_mul, hg_lc, ← mul_pow]
    simp
  have hp_aeval : Polynomial.aeval β' p = 0 := by
    rw [map_mul, Polynomial.aeval_comp, show Polynomial.aeval β' g = β by simp [g, β'],
      minpoly.aeval, mul_zero]
  have hdeg_eq : (minpoly K β').natDegree = d := by
    have h1 : (minpoly K β').natDegree = Module.finrank K L := by
      rw [← hgen', pb'.natDegree_minpoly, pb'.finrank]
    have h2 : d = Module.finrank K L := by rw [pb.finrank, ← pb.natDegree_minpoly, hgen]
    exact h1.trans h2.symm
  have hmin_eq : minpoly K β' = p := by
    obtain ⟨r, hr⟩ := minpoly.dvd K β' hp_aeval
    have hr0 : r ≠ 0 := fun h0 ↦ hp_m.ne_zero (by rw [hr, h0, mul_zero])
    have hm' : (minpoly K β').Monic := minpoly.monic (Algebra.IsIntegral.isIntegral _)
    have hrdeg : r.natDegree = 0 := by
      have h := congrArg Polynomial.natDegree hr
      rw [hp_deg, Polynomial.natDegree_mul hm'.ne_zero hr0, hdeg_eq] at h; omega
    have hrlc : r.leadingCoeff = 1 := by
      have h := congrArg Polynomial.leadingCoeff hr
      rw [hp_m.leadingCoeff, Polynomial.leadingCoeff_mul, hm'.leadingCoeff, one_mul] at h
      exact h.symm
    rw [hr, Polynomial.eq_C_of_natDegree_eq_zero hrdeg,
      show r.coeff 0 = r.leadingCoeff by rw [Polynomial.leadingCoeff, hrdeg], hrlc,
      map_one, mul_one]
  have hnorm := Algebra.PowerBasis.norm_gen_eq_coeff_zero_minpoly pb'
  rw [← pb'.natDegree_minpoly, hgen', hdeg_eq, hmin_eq] at hnorm
  rw [hnorm, Polynomial.coeff_C_mul, Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_comp,
    show g.eval 0 = c by simp [g], ← mul_assoc, ← mul_pow]; simp

/-- **Reduction factorization via `Divisor.eval_conorm`**: for a primitive generator `β` of a finite
extension `L / M` over an algebraically closed field `Ω` with monic `P`-integral minimal polynomial
`q ∈ 𝒪_P[X]`, `q mod P` factors in `Ω[X]` as `∏_{w ∣ P} (X - res_w(β))^{e(w ∣ P)}`. -/
theorem map_evalAtPlace_eq_prod_of_monic_minpoly {L : Type u} [Field L] [Algebra Ω L] [Algebra M L]
    [IsScalarTower Ω M L] [FiniteDimensional M L] (hM : IsFunctionField Ω M) (P : Place Ω M)
    {β : L} (hβ : M⟮β⟯ = ⊤) {q : P.integers[X]} (hq_monic : q.Monic)
    (hq_min : q.map (algebraMap P.integers M) = minpoly M β) :
    have hL : IsFunctionField Ω L := hM.finite_extension
    have hβ_int : ∀ w : Place Ω L, w.restrict Ω M = P → β ∈ w.integers := fun w hw ↦
      (Place.isIntegral_iff_forall_restrict_eq_mem_integers hL P).mp ⟨q, hq_monic, by
        rw [show algebraMap P.integers L = (algebraMap M L).comp (algebraMap P.integers M) from rfl,
          ← Polynomial.eval₂_map, hq_min, ← Polynomial.aeval_def, minpoly.aeval]⟩ w hw
    q.map (evalAtPlace hM P).toRingHom =
      ∏ w ∈ (Place.finite_setOf_restrict_eq (k' := Ω) (F' := L) Ω M P).toFinset.attach,
        (Polynomial.X - Polynomial.C (evalAtPlace hL w.1
          ⟨β, hβ_int w.1 ((Set.Finite.mem_toFinset _).mp w.2)⟩)) ^
          Place.ramificationIdx M w.1 := by
  classical
  have hL : IsFunctionField Ω L := hM.finite_extension
  have hβ_int : ∀ w : Place Ω L, w.restrict Ω M = P → β ∈ w.integers := fun w hw ↦
    (Place.isIntegral_iff_forall_restrict_eq_mem_integers hL P).mp ⟨q, hq_monic, by
      rw [show algebraMap P.integers L = (algebraMap M L).comp (algebraMap P.integers M) from rfl,
        ← Polynomial.eval₂_map, hq_min, ← Polynomial.aeval_def, minpoly.aeval]⟩ w hw
  set s := (Place.finite_setOf_restrict_eq (k' := Ω) (F' := L) Ω M P).toFinset
  let qbar : Polynomial Ω := q.map (evalAtPlace hM P).toRingHom
  let R : Polynomial Ω := ∏ w ∈ s.attach,
    (Polynomial.X - Polynomial.C (evalAtPlace hL w.1
      ⟨β, hβ_int w.1 ((Set.Finite.mem_toFinset _).mp w.2)⟩)) ^ Place.ramificationIdx M w.1
  have hagree : ∀ a : Ω, qbar.eval a ≠ 0 → qbar.eval a = R.eval a := fun a ha ↦ by
    let z : L := algebraMap Ω L a - β
    have hnorm : Algebra.norm M z =
        algebraMap P.integers M (q.eval (algebraMap Ω P.integers a)) := by
      rw [show z = algebraMap M L (algebraMap Ω M a) - β by
          rw [← IsScalarTower.algebraMap_apply Ω M L],
        norm_sub_eq_eval_minpoly hβ, ← hq_min,
        show algebraMap Ω M a = algebraMap P.integers M (algebraMap Ω P.integers a) from rfl,
        Polynomial.eval_map_apply]
    have hqev_eq : evalAtPlace hM P (q.eval (algebraMap Ω P.integers a)) = qbar.eval a := by
      conv_rhs => rw [← evalAtPlace_algebraMap hM P a]
      exact (Polynomial.eval_map_apply (evalAtPlace hM P).toRingHom _).symm
    have hqev_ne : evalAtPlace hM P (q.eval (algebraMap Ω P.integers a)) ≠ 0 := hqev_eq.symm ▸ ha
    have hnorm_ne0 : Algebra.norm M z ≠ 0 := fun h0 ↦ hqev_ne <| by
      rw [show q.eval (algebraMap Ω P.integers a) = 0 from
        Subtype.ext (by change algebraMap P.integers M _ = 0; rw [← hnorm, h0]), map_zero]
    have hz0 : z ≠ 0 := fun h0 ↦ hnorm_ne0 (by rw [h0, Algebra.norm_zero])
    have hPord0 : P.ord (Algebra.norm M z) = 0 :=
      (P.ord_eq_iff_valuation_eq_exp_neg hnorm_ne0 (n := 0)).mpr <| by
        simpa [hnorm] using valuation_eq_one_of_evalAtPlace_ne_zero hM P hqev_ne
    let zu : Lˣ := Units.mk0 z hz0
    have hw_ord0 : ∀ w ∈ s, w.ord z = 0 := by
      have hsum := Place.ord_norm M hM P zu; rw [Units.val_mk0, hPord0] at hsum
      have hall := (Finset.sum_eq_zero_iff_of_nonneg fun w hw ↦
        mul_nonneg (Nat.cast_nonneg _) (w.mem_integers_iff_ord_nonneg.mp
          (sub_mem (w.algebraMap_mem_integers a)
            (hβ_int w ((Set.Finite.mem_toFinset _).mp hw))))).mp hsum.symm
      intro w hw; simpa [relativeDegree_eq_one_of_isAlgClosed hM hL w] using hall w hw
    have hunit : Divisor.IsUnitAtSupport (Divisor.conorm Ω L (WeilDivisor.ofPoint P)) zu :=
      Divisor.isUnitAtSupport_iff.mpr fun w hw ↦ by
        rw [Divisor.mem_support_conorm_iff, WeilDivisor.support_ofPoint, Finset.mem_singleton] at hw
        exact hw_ord0 w ((Set.Finite.mem_toFinset _).mpr hw)
    have hRHS : ((Divisor.eval (WeilDivisor.ofPoint P) (Algebra.normUnits M zu) : Ωˣ) : Ω) =
        qbar.eval a := by
      have hord_nu : P.ord ((Algebra.normUnits M zu : Mˣ) : M) = 0 := by
        simpa [Algebra.coe_normUnits, zu] using hPord0
      rw [Divisor.eval_ofPoint, Place.normResidueOrOne_of_ord_eq_zero hord_nu,
        ← evalAtPlace_eq_normResidue hM P _ hord_nu,
        show (⟨((Algebra.normUnits M zu : Mˣ) : M), _⟩ : P.integers) =
          q.eval (algebraMap Ω P.integers a) from Subtype.ext (by simpa [zu] using hnorm), hqev_eq]
    have hLHS : ((Divisor.eval (Divisor.conorm Ω L (WeilDivisor.ofPoint P)) zu : Ωˣ) : Ω) =
        R.eval a := by
      rw [Divisor.conorm_ofPoint, WeilDivisor.ofFinsetWithMultiplicity_eq_sum]
      have hprod : Divisor.eval (∑ w ∈ s, (Place.ramificationIdx M w : ℤ) • WeilDivisor.ofPoint w)
          zu = ∏ w ∈ s, Divisor.eval ((Place.ramificationIdx M w : ℤ) • WeilDivisor.ofPoint w)
            zu := by
        induction s using Finset.cons_induction with
        | empty => simp
        | cons _ _ _ ih => rw [Finset.sum_cons, Divisor.eval_add, ih, Finset.prod_cons]
      change ((Divisor.eval (∑ w ∈ s, _) zu : Ωˣ) : Ω) = R.eval a
      rw [hprod, Units.coe_prod, Polynomial.eval_prod, ← Finset.prod_attach s]
      refine Finset.prod_congr rfl fun w _ ↦ ?_
      rw [Divisor.eval_zsmul, Divisor.eval_ofPoint, zpow_natCast, Units.val_pow_eq_pow_val,
        Place.normResidueOrOne_of_ord_eq_zero (hw_ord0 w.1 w.2),
        ← evalAtPlace_eq_normResidue hL w.1 zu (hw_ord0 w.1 w.2), Polynomial.eval_pow,
        Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
      congr 1
      rw [show (⟨(zu : L), _⟩ : w.1.integers) =
          algebraMap Ω w.1.integers a - ⟨β, hβ_int w.1 ((Set.Finite.mem_toFinset _).mp w.2)⟩
        from Subtype.ext rfl, map_sub, evalAtPlace_algebraMap]
    rw [← hRHS, ← hLHS, congrArg Units.val (Divisor.eval_conorm hM hunit)]
  by_contra hne
  obtain ⟨a, ha⟩ := Infinite.exists_notMem_finset (qbar.roots.toFinset ∪ (qbar - R).roots.toFinset)
  rw [Finset.mem_union, Multiset.mem_toFinset, Multiset.mem_toFinset,
    Polynomial.mem_roots (hq_monic.map _).ne_zero, Polynomial.mem_roots (sub_ne_zero.mpr hne),
    Polynomial.IsRoot, Polynomial.IsRoot, not_or] at ha
  exact ha.2 (by rw [Polynomial.eval_sub, sub_eq_zero]; exact hagree a ha.1)

/-- Canonical `M`-algebra homomorphism `RatFunc M →ₐ[M] DoubleField Ω M (RatFunc Ω)`. -/
noncomputable def ratFuncToDoubleField [IsDomain (M ⊗[Ω] RatFunc Ω)] :
    RatFunc M →ₐ[M] DoubleField Ω M (RatFunc Ω) :=
  have hxΩ : Transcendental Ω (RatFunc.X : RatFunc Ω) :=
    transcendental_iff.mpr fun p hp ↦ by simpa using hp
  IsFractionRing.liftAlgHom (g := Polynomial.aeval (includeRightDF Ω M (RatFunc Ω) RatFunc.X))
    ((injective_iff_map_eq_zero _).mpr (transcendental_iff.mp (transcendental_includeRightDF hxΩ)))

/-- Canonical `M`-algebra equivalence `DoubleField Ω M (RatFunc Ω) ≃ₐ[M] RatFunc M`. -/
@[expose] noncomputable def doubleFieldRatFuncEquiv [IsDomain (M ⊗[Ω] RatFunc Ω)] :
    DoubleField Ω M (RatFunc Ω) ≃ₐ[M] RatFunc M := by
  let g : RatFunc M →ₐ[M] DoubleField Ω M (RatFunc Ω) := ratFuncToDoubleField (Ω := Ω) (M := M)
  have hg_poly : ∀ p : M[X], g (algebraMap M[X] (RatFunc M) p) =
      Polynomial.aeval (includeRightDF Ω M (RatFunc Ω) RatFunc.X) p := fun p ↦ by
    change ratFuncToDoubleField (Ω := Ω) (M := M) (algebraMap M[X] (RatFunc M) p) = _
    rw [ratFuncToDoubleField, IsFractionRing.liftAlgHom_apply, IsFractionRing.lift_algebraMap]; rfl
  have hg_surj : Function.Surjective g := by
    let S := g.fieldRange
    have hM_mem : ∀ m : M, algebraMap M (DoubleField Ω M (RatFunc Ω)) m ∈ S := fun m ↦
      ⟨algebraMap M (RatFunc M) m, g.commutes m⟩
    have hX_mem : includeRightDF Ω M (RatFunc Ω) RatFunc.X ∈ S :=
      ⟨RatFunc.X, by simpa using hg_poly Polynomial.X⟩
    have hpoly_mem : ∀ p : Polynomial Ω,
        includeRightDF Ω M (RatFunc Ω) (algebraMap (Polynomial Ω) (RatFunc Ω) p) ∈ S := fun p ↦ by
      induction p using Polynomial.induction_on' with
      | add _ _ h₁ h₂ => rw [map_add, map_add]; exact add_mem h₁ h₂
      | monomial n a =>
        rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, map_mul, map_pow]
        refine mul_mem ?_ (pow_mem hX_mem n)
        have hc : includeRightDF Ω M (RatFunc Ω) (algebraMap (Polynomial Ω) (RatFunc Ω)
            (Polynomial.C a)) = algebraMap M _ (algebraMap Ω M a) := by
          change includeRightDF Ω M (RatFunc Ω) (algebraMap Ω (RatFunc Ω) a) = _
          rw [(includeRightDF Ω M (RatFunc Ω)).commutes a, ← IsScalarTower.algebraMap_apply Ω M _]
        exact hc ▸ hM_mem (algebraMap Ω M a)
    have hten_mem : ∀ u : M ⊗[Ω] RatFunc Ω, algebraMap (M ⊗[Ω] RatFunc Ω) _ u ∈ S := fun u ↦ by
      induction u using TensorProduct.inductionOn with
      | tmul m r =>
        obtain ⟨p, q, _, rfl⟩ := IsFractionRing.div_surjective (A := Polynomial Ω) r
        rw [algebraMap_tmul_eq, map_div₀]
        exact mul_mem (hM_mem m) (div_mem (hpoly_mem p) (hpoly_mem q))
      | add _ _ hx hy => rw [map_add]; exact add_mem hx hy
    intro z
    have hzS : z ∈ S := Localization.induction_on z fun ⟨a, b⟩ ↦ by
      change Localization.mk a b ∈ S
      rw [Localization.mk_eq_mk', IsFractionRing.mk'_eq_div]
      exact div_mem (hten_mem a) (hten_mem b)
    exact (AlgHom.mem_fieldRange).mp hzS
  exact (AlgEquiv.ofBijective g ⟨g.injective, hg_surj⟩).symm

omit [IsAlgClosed Ω] in
@[simp]
theorem doubleFieldRatFuncEquiv_symm_algebraMap [IsDomain (M ⊗[Ω] RatFunc Ω)] (p : M[X]) :
    (doubleFieldRatFuncEquiv (Ω := Ω) (M := M)).symm (algebraMap M[X] (RatFunc M) p) =
      Polynomial.aeval (includeRightDF Ω M (RatFunc Ω) RatFunc.X) p := by
  change ratFuncToDoubleField (Ω := Ω) (M := M) (algebraMap M[X] (RatFunc M) p) = _
  rw [ratFuncToDoubleField, IsFractionRing.liftAlgHom_apply, IsFractionRing.lift_algebraMap]; rfl

omit [IsAlgClosed Ω] in
@[simp]
theorem doubleFieldRatFuncEquiv_includeRight_X [IsDomain (M ⊗[Ω] RatFunc Ω)] :
    doubleFieldRatFuncEquiv (Ω := Ω) (M := M) (includeRightDF Ω M (RatFunc Ω) RatFunc.X) =
      (RatFunc.X : RatFunc M) := by
  apply (doubleFieldRatFuncEquiv (Ω := Ω) (M := M)).symm.injective
  rw [AlgEquiv.symm_apply_apply]
  change includeRightDF Ω M (RatFunc Ω) RatFunc.X =
    (doubleFieldRatFuncEquiv (Ω := Ω) (M := M)).symm (algebraMap M[X] (RatFunc M) Polynomial.X)
  rw [doubleFieldRatFuncEquiv_symm_algebraMap, Polynomial.aeval_X]

/-- Right-factor functoriality `DoubleField Ω M F₁ →ₐ[M] DoubleField Ω M F₂`. -/
@[expose] noncomputable def doubleMapRight {F₁ F₂ : Type u} [Field F₁] [Field F₂] [Algebra Ω F₁]
    [Algebra Ω F₂] [IsDomain (M ⊗[Ω] F₁)] [IsDomain (M ⊗[Ω] F₂)] (φ : F₁ →ₐ[Ω] F₂) :
    DoubleField Ω M F₁ →ₐ[M] DoubleField Ω M F₂ :=
  let g : (M ⊗[Ω] F₁) →ₐ[M] DoubleField Ω M F₂ :=
    Algebra.TensorProduct.lift (Algebra.ofId M (DoubleField Ω M F₂))
      ((includeRightDF Ω M F₂).comp φ) (fun _ _ ↦ mul_comm _ _)
  IsFractionRing.liftAlgHom (g := g) <| by
    have heq : ⇑g = (algebraMap (M ⊗[Ω] F₂) (DoubleField Ω M F₂)) ∘
        ⇑(LinearMap.lTensor M φ.toLinearMap) := funext fun z ↦ by
      induction z using TensorProduct.inductionOn with
      | tmul m x => exact (algebraMap_tmul_eq Ω M F₂ m (φ x)).symm
      | add _ _ hx hy => simp only [map_add, Function.comp_apply] at hx hy ⊢; rw [hx, hy]
    rw [heq]
    exact (IsFractionRing.injective (M ⊗[Ω] F₂) _).comp
      (Module.Flat.lTensor_preserves_injective_linearMap φ.toLinearMap φ.injective)

omit [IsAlgClosed Ω] in
@[simp]
theorem doubleMapRight_includeRight {F₁ F₂ : Type u} [Field F₁] [Field F₂] [Algebra Ω F₁]
    [Algebra Ω F₂] [IsDomain (M ⊗[Ω] F₁)] [IsDomain (M ⊗[Ω] F₂)] (φ : F₁ →ₐ[Ω] F₂) (x : F₁) :
    doubleMapRight (M := M) φ (includeRightDF Ω M F₁ x) = includeRightDF Ω M F₂ (φ x) := by
  rw [doubleMapRight]
  change IsFractionRing.liftAlgHom _ (algebraMap (M ⊗[Ω] F₁) _ (1 ⊗ₜ[Ω] x)) = _
  rw [IsFractionRing.liftAlgHom_apply, IsFractionRing.lift_algebraMap]
  change algebraMap M (DoubleField Ω M F₂) 1 * includeRightDF Ω M F₂ (φ x) = _
  rw [map_one, one_mul]

omit [IsAlgClosed Ω] in
theorem doubleMapRight_algebraMap_tmul {F₁ F₂ : Type u} [Field F₁] [Field F₂] [Algebra Ω F₁]
    [Algebra Ω F₂] [IsDomain (M ⊗[Ω] F₁)] [IsDomain (M ⊗[Ω] F₂)] (φ : F₁ →ₐ[Ω] F₂)
    (m : M) (x : F₁) :
    doubleMapRight (M := M) φ (algebraMap (M ⊗[Ω] F₁) _ (m ⊗ₜ[Ω] x)) =
      algebraMap (M ⊗[Ω] F₂) _ (m ⊗ₜ[Ω] φ x) := by
  rw [algebraMap_tmul_eq, map_mul, AlgHom.commutes, doubleMapRight_includeRight, algebraMap_tmul_eq]

omit [IsAlgClosed Ω] in
theorem doubleMapRight_comp {F₁ F₂ F₃ : Type u} [Field F₁] [Field F₂] [Field F₃]
    [Algebra Ω F₁] [Algebra Ω F₂] [Algebra Ω F₃] [IsDomain (M ⊗[Ω] F₁)] [IsDomain (M ⊗[Ω] F₂)]
    [IsDomain (M ⊗[Ω] F₃)] (ψ : F₂ →ₐ[Ω] F₃) (φ : F₁ →ₐ[Ω] F₂) :
    doubleMapRight (M := M) (ψ.comp φ) = (doubleMapRight (M := M) ψ).comp (doubleMapRight φ) := by
  ext x
  change doubleMapRight (M := M) (ψ.comp φ) (includeRightDF Ω M F₁ x) =
    doubleMapRight (M := M) ψ (doubleMapRight (M := M) φ (includeRightDF Ω M F₁ x))
  simp [doubleMapRight_includeRight]

omit [IsAlgClosed Ω] in
theorem doubleMapRight_id {F₁ : Type u} [Field F₁] [Algebra Ω F₁] [IsDomain (M ⊗[Ω] F₁)] :
    doubleMapRight (M := M) (AlgHom.id Ω F₁) = AlgHom.id M (DoubleField Ω M F₁) := by
  ext x
  change doubleMapRight (M := M) (AlgHom.id Ω F₁) (includeRightDF Ω M F₁ x) =
    includeRightDF Ω M F₁ x
  simp [doubleMapRight_includeRight]

/-- Right-factor `M`-algebra equivalence induced by `e : F₁ ≃ₐ[Ω] F₂`. -/
@[expose] noncomputable def doubleMapRightEquiv {F₁ F₂ : Type u} [Field F₁] [Field F₂]
    [Algebra Ω F₁] [Algebra Ω F₂] [IsDomain (M ⊗[Ω] F₁)] [IsDomain (M ⊗[Ω] F₂)]
    (e : F₁ ≃ₐ[Ω] F₂) : DoubleField Ω M F₁ ≃ₐ[M] DoubleField Ω M F₂ :=
  AlgEquiv.ofAlgHom (doubleMapRight (M := M) e.toAlgHom) (doubleMapRight (M := M) e.symm.toAlgHom)
    (by rw [← doubleMapRight_comp, AlgEquiv.comp_symm, doubleMapRight_id])
    (by rw [← doubleMapRight_comp, AlgEquiv.symm_comp, doubleMapRight_id])

private theorem doubleToLaurentAt_includeRight_eq_C (hM : IsFunctionField Ω M)
    [IsDomain (F ⊗[Ω] M)] (P : Place Ω M) (x : F) :
    doubleToLaurentAt hM P (includeRightDF Ω M F x) = HahnSeries.C x := by
  change doubleToLaurent (K := F) hM P _ (swapDF Ω M F (includeRightDF Ω M F x)) = _
  rw [swapDF_includeRight, includeLeftDF_apply,
    doubleToLaurent_includeLeft, HahnSeries.algebraMap_apply', PowerSeries.algebraMap_eq,
    HahnSeries.ofPowerSeries_C]

theorem doubleToLaurentAt_doubleMapRight {F₁ F₂ : Type u} [Field F₁] [Field F₂] [Algebra Ω F₁]
    [Algebra Ω F₂] [IsDomain (M ⊗[Ω] F₁)] [IsDomain (M ⊗[Ω] F₂)] [IsDomain (F₁ ⊗[Ω] M)]
    [IsDomain (F₂ ⊗[Ω] M)] (hM : IsFunctionField Ω M) (P : Place Ω M) (φ : F₁ →ₐ[Ω] F₂)
    (z : DoubleField Ω M F₁) :
    doubleToLaurentAt hM P (doubleMapRight (M := M) φ z) =
      HahnSeries.mapRingHom φ.toRingHom (doubleToLaurentAt hM P z) := by
  have htmul : ∀ u : M ⊗[Ω] F₁, doubleToLaurentAt hM P
      (doubleMapRight (M := M) φ (algebraMap (M ⊗[Ω] F₁) _ u)) =
      HahnSeries.mapRingHom φ.toRingHom (doubleToLaurentAt hM P (algebraMap (M ⊗[Ω] F₁) _ u)) :=
    fun u ↦ by
      induction u using TensorProduct.inductionOn with
      | tmul m x =>
        rw [doubleMapRight_algebraMap_tmul, algebraMap_tmul_eq, algebraMap_tmul_eq, map_mul,
          map_mul, map_mul]
        congr 1
        · change doubleToLaurent (K := F₂) hM P _ (swapDF Ω M F₂ (includeLeftDF Ω M F₂ m)) =
            HahnSeries.mapRingHom φ.toRingHom
              (doubleToLaurent (K := F₁) hM P _ (swapDF Ω M F₁ (includeLeftDF Ω M F₁ m)))
          rw [swapDF_includeLeft, swapDF_includeLeft, doubleToLaurent_includeRight,
            doubleToLaurent_includeRight]
          ext n; simp [HahnSeries.mapRingHom_apply, AlgHom.commutes]
        · rw [doubleToLaurentAt_includeRight_eq_C, doubleToLaurentAt_includeRight_eq_C]
          ext n; simp [HahnSeries.mapRingHom_apply, HahnSeries.C_apply, HahnSeries.coeff_single]
          split_ifs <;> simp
      | add _ _ hx hy => simp only [map_add] at hx hy ⊢; rw [hx, hy]
  induction z using Localization.induction_on with
  | H p =>
    rcases p with ⟨a, b⟩
    change doubleToLaurentAt hM P (doubleMapRight φ (Localization.mk a b)) = _
    rw [Localization.mk_eq_mk', IsFractionRing.mk'_eq_div, map_div₀, map_div₀, map_div₀, map_div₀,
      htmul a, htmul b]

theorem reduceAtP_doubleMapRight {F₁ F₂ : Type u} [Field F₁] [Field F₂] [Algebra Ω F₁]
    [Algebra Ω F₂] [IsDomain (M ⊗[Ω] F₁)] [IsDomain (M ⊗[Ω] F₂)] [IsDomain (F₁ ⊗[Ω] M)]
    [IsDomain (F₂ ⊗[Ω] M)] (hM : IsFunctionField Ω M) (P : Place Ω M) (φ : F₁ →ₐ[Ω] F₂)
    (z : DoubleField Ω M F₁) :
    reduceAtP hM P (doubleMapRight (M := M) φ z) = φ (reduceAtP hM P z) := by
  rw [reduceAtP, doubleToLaurentAt_doubleMapRight, HahnSeries.mapRingHom_apply,
    HahnSeries.map_coeff]; rfl

/-- Specialization commutes with divisor norm along any finite right-factor extension `F₁ → F₂`. -/
theorem specDiv_norm_doubleMapRight {F₁ F₂ : Type u} [Field F₁] [Field F₂] [Algebra Ω F₁]
    [Algebra Ω F₂] [IsDomain (M ⊗[Ω] F₁)] [IsDomain (M ⊗[Ω] F₂)] (hM : IsFunctionField Ω M)
    (hF₁ : IsFunctionField Ω F₁) (hF₂ : IsFunctionField Ω F₂) (P : Place Ω M)
    (φ : F₁ →ₐ[Ω] F₂) (D : Divisor M (DoubleField Ω M F₂)) :
    algNormDiv hF₁ hF₂ φ (specDiv hM hF₂ P D) =
      specDiv hM hF₁ P (algNormDiv (isFunctionField_doubleField (K := M) hF₁)
        (isFunctionField_doubleField (K := M) hF₂) (doubleMapRight (M := M) φ) D) := by
  have hE₁ := isFunctionField_doubleField (K := M) hF₁
  have hE₂ := isFunctionField_doubleField (K := M) hF₂
  let _ := (doubleMapRight (M := M) φ).toRingHom.toAlgebra
  have _ : IsScalarTower M (DoubleField Ω M F₁) (DoubleField Ω M F₂) :=
    IsScalarTower.of_algebraMap_eq fun c ↦ ((doubleMapRight (M := M) φ).commutes c).symm
  have _ := finiteDimensional_of_isFunctionField hE₁ hE₂ (doubleMapRight (M := M) φ)
  induction D using Finsupp.induction_linear with
  | zero => simp
  | add _ _ h₁ h₂ => simp [h₁, h₂]
  | single v n =>
    rw [WeilDivisor.single_eq_zsmul_ofPoint, map_zsmul, map_zsmul, map_zsmul, map_zsmul]
    congr 1
    let v₀ := v.restrict M (DoubleField Ω M F₁)
    rw [show algNormDiv hE₁ hE₂ (doubleMapRight (M := M) φ) (WeilDivisor.ofPoint v) =
        (Place.relativeDegree M (DoubleField Ω M F₁) v : ℤ) • WeilDivisor.ofPoint v₀ from
      Divisor.norm_ofPoint v, map_zsmul]
    by_cases hv : v ∈ Set.range (constPlace M hF₂)
    · rcases hv with ⟨Q₂, rfl⟩
      let _ := φ.toRingHom.toAlgebra
      have _ : IsScalarTower Ω F₁ F₂ := IsScalarTower.of_algebraMap_eq fun c ↦ (φ.commutes c).symm
      have _ := finiteDimensional_of_isFunctionField hF₁ hF₂ φ
      let Q₁ := Q₂.restrict Ω F₁
      have hv₀_eq : v₀ = constPlace M hF₁ Q₁ := by
        obtain ⟨t, _, ht⟩ := Q₁.exists_ne_zero_ord_eq 1
        have hnotint : includeRightDF Ω M F₁ t⁻¹ ∉ v₀.integers := by
          rw [Place.mem_integers_restrict_iff]
          change doubleMapRight φ (includeRightDF Ω M F₁ t⁻¹) ∉ (constPlace M hF₂ Q₂).integers
          rw [doubleMapRight_includeRight, Place.mem_integers_iff_ord_nonneg,
            constPlace_ord_includeRight, map_inv₀, Q₂.ord_inv]
          have hord := Place.ord_algebraMap_restrict (k := Ω) (F := F₁) (P' := Q₂) t
          have he := Place.ramificationIdx_pos F₁ Q₂
          change Q₂.ord (φ t) = (Place.ramificationIdx F₁ Q₂ : ℤ) * Q₁.ord t at hord
          rw [ht, mul_one] at hord; omega
        obtain ⟨Q₁', hQ₁'⟩ := (mem_range_constPlace_iff hF₁ v₀).mpr ⟨t⁻¹, hnotint⟩
        have hQ_eq : Q₁' = Q₁ := Place.eq_of_integers_le fun f hf ↦ by
          have hv0f : includeRightDF Ω M F₁ f ∈ v₀.integers := by
            rw [← hQ₁', Place.mem_integers_iff, constPlace_valuation_includeRight]
            exact Q₁'.mem_integers_iff.mp hf
          rw [Place.mem_integers_restrict_iff] at hv0f
          change doubleMapRight φ (includeRightDF Ω M F₁ f) ∈ (constPlace M hF₂ Q₂).integers at hv0f
          rw [doubleMapRight_includeRight, Place.mem_integers_iff,
            constPlace_valuation_includeRight] at hv0f
          exact (Place.mem_integers_restrict_iff Ω F₁ Q₂ f).mpr (Q₂.mem_integers_iff.mpr hv0f)
        rw [← hQ₁', hQ_eq]
      have hrel1 : Place.relativeDegree M (DoubleField Ω M F₁) (constPlace M hF₂ Q₂) = 1 := by
        have hdeg := Place.degree_eq_degree_restrict_mul_relativeDegree M (DoubleField Ω M F₁)
          (constPlace M hF₂ Q₂)
        rw [constPlace_degree, show (constPlace M hF₂ Q₂).restrict M _ = v₀ from rfl, hv₀_eq,
          constPlace_degree, one_mul] at hdeg
        exact hdeg.symm
      rw [specDiv_ofPoint_constPlace, hv₀_eq, specDiv_ofPoint_constPlace, hrel1, Nat.cast_one,
        one_zsmul]
      change Divisor.norm F₁ (WeilDivisor.ofPoint Q₂) = WeilDivisor.ofPoint Q₁
      rw [Divisor.norm_ofPoint, relativeDegree_eq_one_of_isAlgClosed hF₁ hF₂ Q₂, Nat.cast_one,
        one_zsmul]
    · let vnc : NonConstPlace Ω M F₂ := ⟨v, (mem_nonConstPlace_iff hF₂ v).mpr hv⟩
      have hv₀_nc : ∀ r : M ⊗[Ω] F₁, algebraMap (M ⊗[Ω] F₁) _ r ∈ v₀.integers := fun r ↦ by
        rw [Place.mem_integers_restrict_iff]
        change doubleMapRight φ (algebraMap (M ⊗[Ω] F₁) _ r) ∈ v.integers
        induction r using TensorProduct.inductionOn with
        | tmul m x => rw [doubleMapRight_algebraMap_tmul]; exact vnc.2 (m ⊗ₜ[Ω] φ x)
        | add _ _ hx hy => rw [map_add, map_add]; exact add_mem hx hy
      let v₀nc : NonConstPlace Ω M F₁ := ⟨v₀, hv₀_nc⟩
      change algNormDiv hF₁ hF₂ φ (specDiv hM hF₂ P (WeilDivisor.ofPoint vnc.1)) =
        (Place.relativeDegree M _ v : ℤ) • specDiv hM hF₁ P (WeilDivisor.ofPoint v₀nc.1)
      rw [specDiv_ofPoint_nonConst, specDiv_ofPoint_nonConst, specDivPrime, specDivPrime]
      let πM : v₀.ResidueField →ₐ[M] v.ResidueField :=
        IsScalarTower.toAlgHom M v₀.ResidueField v.ResidueField
      let π : PrimeCorrField v₀nc →ₐ[Ω] PrimeCorrField vnc :=
        { toRingHom := πM.toRingHom
          commutes' := fun c ↦ πM.commutes (algebraMap Ω M c) }
      have hπ_left : π.comp (PrimeCorrField.leftHom v₀nc) = PrimeCorrField.leftHom vnc :=
        AlgHom.ext fun m ↦ πM.commutes m
      have hπ_right : π.comp (PrimeCorrField.rightHom v₀nc) =
          (PrimeCorrField.rightHom vnc).comp φ := AlgHom.ext fun x ↦ by
        rw [AlgHom.comp_apply, AlgHom.comp_apply, PrimeCorrField.rightHom_apply,
          PrimeCorrField.rightHom_apply]
        change algebraMap v₀.ResidueField v.ResidueField
          (v₀.residueHom v₀nc.2 (1 ⊗ₜ[Ω] x)) = v.residueHom vnc.2 (1 ⊗ₜ[Ω] φ x)
        rw [Place.residueHom_apply, Place.residueHom_apply,
          ← IsLocalRing.ResidueField.algebraMap_eq,
          ← IsScalarTower.algebraMap_apply v₀.integers v₀.ResidueField v.ResidueField,
          IsScalarTower.algebraMap_apply v₀.integers v.integers v.ResidueField,
          IsLocalRing.ResidueField.algebraMap_eq]
        exact congrArg _ (Subtype.ext (doubleMapRight_algebraMap_tmul φ 1 x))
      have hπ_rank : algFinrank π = Place.relativeDegree M (DoubleField Ω M F₁) v := by
        rw [Place.relativeDegree_def, algFinrank]
        have halg : π.toRingHom.toAlgebra =
            (inferInstance : Algebra v₀.ResidueField v.ResidueField) :=
          Algebra.algebra_ext _ _ fun _ ↦ rfl
        exact congrArg (fun a ↦ @Module.finrank v₀.ResidueField v.ResidueField _ _ a.toModule) halg
      rw [spanDivisorHom, AddMonoidHom.comp_apply, ← algNormDiv_comp hF₁ hF₂ _ φ, ← hπ_right,
        ← hπ_left, algNormDiv_comp, algConormDiv_comp, algNormDiv_algConormDiv, map_zsmul, hπ_rank]
      rfl

/-- Basis of `DoubleField Ω M F₂` over `DoubleField Ω M F₁` lifted from an `F₁`-basis of `F₂`. -/
private theorem exists_doubleMapRight_basis {F₁ F₂ : Type u} [Field F₁] [Field F₂] [Algebra Ω F₁]
    [Algebra Ω F₂] [IsDomain (M ⊗[Ω] F₁)] [IsDomain (M ⊗[Ω] F₂)] [IsDomain (F₁ ⊗[Ω] M)]
    [IsDomain (F₂ ⊗[Ω] M)] (hM : IsFunctionField Ω M) (hF₁ : IsFunctionField Ω F₁)
    (hF₂ : IsFunctionField Ω F₂) (P : Place Ω M) (φ : F₁ →ₐ[Ω] F₂) :
    let _ := φ.toRingHom.toAlgebra
    let _ := (doubleMapRight (M := M) φ).toRingHom.toAlgebra
    have _ : IsScalarTower Ω F₁ F₂ := IsScalarTower.of_algebraMap_eq fun c ↦ (φ.commutes c).symm
    have _ := finiteDimensional_of_isFunctionField hF₁ hF₂ φ
    ∃ b' : Module.Basis (Fin (Module.finrank F₁ F₂)) (DoubleField Ω M F₁) (DoubleField Ω M F₂),
      ∀ i, b' i = includeRightDF Ω M F₂ (Module.finBasis F₁ F₂ i) := by
  let _ := φ.toRingHom.toAlgebra
  have _ : IsScalarTower Ω F₁ F₂ := IsScalarTower.of_algebraMap_eq fun c ↦ (φ.commutes c).symm
  have _ := finiteDimensional_of_isFunctionField hF₁ hF₂ φ
  let E₁ := DoubleField Ω M F₁; let E₂ := DoubleField Ω M F₂
  let _ := (doubleMapRight (M := M) φ).toRingHom.toAlgebra
  have _ : IsScalarTower M E₁ E₂ :=
    IsScalarTower.of_algebraMap_eq fun c ↦ ((doubleMapRight (M := M) φ).commutes c).symm
  have _ := finiteDimensional_of_isFunctionField (isFunctionField_doubleField hF₁)
    (isFunctionField_doubleField hF₂) (doubleMapRight (M := M) φ)
  let b := Module.finBasis F₁ F₂
  let b'fun : Fin (Module.finrank F₁ F₂) → E₂ := fun i ↦ includeRightDF Ω M F₂ (b i)
  have hsmul : ∀ (n : ℤ) (c : E₁) (j : Fin (Module.finrank F₁ F₂)),
      (doubleToLaurentAt hM P (c • b'fun j)).coeff n = (doubleToLaurentAt hM P c).coeff n • b j :=
    fun n c j ↦ by
      change (doubleToLaurentAt hM P (doubleMapRight φ c * includeRightDF Ω M F₂ (b j))).coeff n = _
      rw [map_mul, doubleToLaurentAt_doubleMapRight, doubleToLaurentAt_includeRight_eq_C,
        HahnSeries.C_apply, HahnSeries.coeff_mul_single, sub_zero,
        HahnSeries.mapRingHom_apply, HahnSeries.map_coeff]; rfl
  have hb'_li : LinearIndependent E₁ b'fun := Fintype.linearIndependent_iff.mpr fun g hg i ↦
    (doubleToLaurentAt hM P).injective <| by
      rw [map_zero]; ext n
      have h0 := congrArg (fun u ↦ (doubleToLaurentAt hM P u).coeff n) hg
      rw [map_sum, map_zero, HahnSeries.coeff_zero, HahnSeries.coeff_sum] at h0
      exact (Fintype.linearIndependent_iff.mp b.linearIndependent _
        (by rw [← h0]; exact Finset.sum_congr rfl fun j _ ↦ (hsmul n (g j) j).symm)) i
  have hrep : ∀ f : F₂, includeRightDF Ω M F₂ f =
      ∑ i, includeRightDF Ω M F₁ (b.repr f i) • b'fun i := fun f ↦ by
    change includeRightDF Ω M F₂ f =
      ∑ i, doubleMapRight φ (includeRightDF Ω M F₁ (b.repr f i)) * includeRightDF Ω M F₂ (b i)
    simp only [doubleMapRight_includeRight, ← map_mul, ← map_sum]
    refine congrArg (includeRightDF Ω M F₂) ?_
    conv_lhs => rw [← b.sum_repr f]
    rfl
  have hb'_span : Submodule.span E₁ (Set.range b'fun) = ⊤ := by
    have h1_mem : (1 : E₂) ∈ Submodule.span E₁ (Set.range b'fun) := by
      rw [show (1 : E₂) = includeRightDF Ω M F₂ 1 from (map_one _).symm, hrep 1]
      exact sum_mem fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    let S : Subalgebra E₁ E₂ :=
      { carrier := Submodule.span E₁ (Set.range b'fun), add_mem' := add_mem,
        zero_mem' := zero_mem _, one_mem' := h1_mem,
        algebraMap_mem' := fun r ↦ by
          rw [← mul_one (algebraMap E₁ E₂ r), ← Algebra.smul_def]
          exact Submodule.smul_mem _ r h1_mem
        mul_mem' := fun {x y} hx hy ↦ Submodule.span_induction (p := fun u _ ↦ u * y ∈ _)
          (by rintro _ ⟨i, rfl⟩
              refine Submodule.span_induction (p := fun v _ ↦ b'fun i * v ∈ _) ?_ (by simp)
                (fun _ _ _ _ h₁ h₂ ↦ by rw [mul_add]; exact add_mem h₁ h₂)
                (fun r _ _ h ↦ by rw [mul_smul_comm]; exact Submodule.smul_mem _ r h) hy
              rintro _ ⟨j, rfl⟩
              rw [show b'fun i * b'fun j = includeRightDF Ω M F₂ (b i * b j) from
                  (map_mul _ _ _).symm, hrep (b i * b j)]
              exact sum_mem fun k _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩))
          (by simp) (fun _ _ _ _ h₁ h₂ ↦ by rw [add_mul]; exact add_mem h₁ h₂)
          (fun r _ _ h ↦ by rw [smul_mul_assoc]; exact Submodule.smul_mem _ r h) hx }
    have _ : FiniteDimensional E₁ S :=
      Module.Finite.of_surjective (Fintype.linearCombination E₁ fun i ↦
        (⟨b'fun i, Submodule.subset_span ⟨i, rfl⟩⟩ : S)) fun ⟨x, hx⟩ ↦ by
        change x ∈ Submodule.span E₁ (Set.range b'fun) at hx
        rw [Submodule.mem_span_range_iff_exists_fun] at hx
        obtain ⟨c, rfl⟩ := hx
        exact ⟨c, Subtype.ext (by simp [Fintype.linearCombination_apply])⟩
    have hfieldS : IsField S := (Algebra.IsIntegral.isField_iff_isField (R := E₁) (S := S)
      (algebraMap E₁ S).injective).mp (Field.toIsField E₁)
    have hinvS : ∀ x ∈ S, x⁻¹ ∈ S := fun x hx ↦ by
      by_cases hx0 : x = 0
      · simp [hx0, zero_mem]
      · obtain ⟨y, hy⟩ := hfieldS.mul_inv_cancel (show (⟨x, hx⟩ : S) ≠ 0 from
          fun h ↦ hx0 (congrArg Subtype.val h))
        exact (eq_inv_of_mul_eq_one_right (congrArg Subtype.val hy)) ▸ y.2
    have hten : ∀ u : M ⊗[Ω] F₂, algebraMap (M ⊗[Ω] F₂) E₂ u ∈ S := fun u ↦ by
      induction u using TensorProduct.inductionOn with
      | tmul m f =>
        rw [algebraMap_tmul_eq, hrep f, Finset.mul_sum]
        refine sum_mem fun i _ ↦ ?_
        rw [show algebraMap M E₂ m * (includeRightDF Ω M F₁ (b.repr f i) • b'fun i) =
            (algebraMap M E₁ m * includeRightDF Ω M F₁ (b.repr f i)) • b'fun i by
          rw [Algebra.smul_def, Algebra.smul_def, ← mul_assoc, map_mul,
            ← IsScalarTower.algebraMap_apply M E₁ E₂]]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
      | add _ _ hx hy => rw [map_add]; exact add_mem hx hy
    exact eq_top_iff.mpr fun x _ ↦ Localization.induction_on x fun ⟨a, c⟩ ↦ by
      change Localization.mk a c ∈ S
      rw [Localization.mk_eq_mk', IsFractionRing.mk'_eq_div, div_eq_mul_inv]
      exact mul_mem (hten a) (hinvS _ (hten c))
  exact ⟨Module.Basis.mk hb'_li hb'_span.ge, Module.Basis.mk_apply _ _⟩

/-- Right-factor extension preserves field degree: `[DoubleField Ω M F₂ : DoubleField Ω M F₁] =
[F₂ : F₁]`. -/
theorem finrank_doubleMapRight {F₁ F₂ : Type u} [Field F₁] [Field F₂] [Algebra Ω F₁]
    [Algebra Ω F₂] [IsDomain (M ⊗[Ω] F₁)] [IsDomain (M ⊗[Ω] F₂)] [IsDomain (F₁ ⊗[Ω] M)]
    [IsDomain (F₂ ⊗[Ω] M)] (hM : IsFunctionField Ω M) (hF₁ : IsFunctionField Ω F₁)
    (hF₂ : IsFunctionField Ω F₂) (φ : F₁ →ₐ[Ω] F₂) :
    algFinrank (doubleMapRight (M := M) φ) = algFinrank φ := by
  obtain ⟨P⟩ := Place.nonempty hM
  let _ := φ.toRingHom.toAlgebra
  let _ := (doubleMapRight (M := M) φ).toRingHom.toAlgebra
  obtain ⟨b', _⟩ := exists_doubleMapRight_basis hM hF₁ hF₂ P φ
  exact (Module.finrank_eq_card_basis b').trans (Fintype.card_fin _)

/-- Compatibility of `reduceAtP` with `Algebra.norm` along a finite right-factor extension. -/
theorem reduceAtP_norm_doubleMapRight {F₁ F₂ : Type u} [Field F₁] [Field F₂] [Algebra Ω F₁]
    [Algebra Ω F₂] [IsDomain (M ⊗[Ω] F₁)] [IsDomain (M ⊗[Ω] F₂)] [IsDomain (F₁ ⊗[Ω] M)]
    [IsDomain (F₂ ⊗[Ω] M)] (hM : IsFunctionField Ω M) (hF₁ : IsFunctionField Ω F₁)
    (hF₂ : IsFunctionField Ω F₂) (P : Place Ω M) (φ : F₁ →ₐ[Ω] F₂) {z : DoubleField Ω M F₂}
    (hz : swapDF Ω M F₂ z ∈ (constPlace F₂ hM P).integers) :
    let _ := φ.toRingHom.toAlgebra
    let _ := (doubleMapRight (M := M) φ).toRingHom.toAlgebra
    swapDF Ω M F₁ (Algebra.norm (DoubleField Ω M F₁) z) ∈ (constPlace F₁ hM P).integers ∧
      reduceAtP hM P (Algebra.norm (DoubleField Ω M F₁) z) =
        Algebra.norm F₁ (reduceAtP hM P z) := by
  let _ := φ.toRingHom.toAlgebra
  have _ : IsScalarTower Ω F₁ F₂ := IsScalarTower.of_algebraMap_eq fun c ↦ (φ.commutes c).symm
  have _ := finiteDimensional_of_isFunctionField hF₁ hF₂ φ
  let E₁ := DoubleField Ω M F₁; let E₂ := DoubleField Ω M F₂
  let _ := (doubleMapRight (M := M) φ).toRingHom.toAlgebra
  have _ : IsScalarTower M E₁ E₂ :=
    IsScalarTower.of_algebraMap_eq fun c ↦ ((doubleMapRight (M := M) φ).commutes c).symm
  have _ := finiteDimensional_of_isFunctionField (isFunctionField_doubleField hF₁)
    (isFunctionField_doubleField hF₂) (doubleMapRight (M := M) φ)
  let b := Module.finBasis F₁ F₂
  let b'fun : Fin (Module.finrank F₁ F₂) → E₂ := fun i ↦ includeRightDF Ω M F₂ (b i)
  have hsmul : ∀ (n : ℤ) (c : E₁) (j : Fin (Module.finrank F₁ F₂)),
      (doubleToLaurentAt hM P (c • b'fun j)).coeff n = (doubleToLaurentAt hM P c).coeff n • b j :=
    fun n c j ↦ by
      change (doubleToLaurentAt hM P (doubleMapRight φ c * includeRightDF Ω M F₂ (b j))).coeff n = _
      rw [map_mul, doubleToLaurentAt_doubleMapRight, doubleToLaurentAt_includeRight_eq_C,
        HahnSeries.C_apply, HahnSeries.coeff_mul_single, sub_zero,
        HahnSeries.mapRingHom_apply, HahnSeries.map_coeff]; rfl
  obtain ⟨b', hb'_app⟩ := exists_doubleMapRight_basis hM hF₁ hF₂ P φ
  have hbj_int : ∀ j, swapDF Ω M F₂ (b' j) ∈ (constPlace F₂ hM P).integers := fun j ↦ by
    rw [hb'_app j, Place.mem_integers_iff, swapDF_includeRight]
    exact le_of_eq ((constPlace F₂ hM P).isTrivialOn.1 (b j) (b.ne_zero j))
  let A := Algebra.leftMulMatrix b' z
  have hmul : ∀ j, z * b' j = ∑ k, A k j • b'fun k := fun j ↦ by
    conv_lhs => rw [← b'.sum_repr (z * b' j)]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    dsimp only [A]; rw [Algebra.leftMulMatrix_eq_repr_mul, hb'_app k]
  have hA_int : ∀ i j, swapDF Ω M F₁ (A i j) ∈ (constPlace F₁ hM P).integers := fun i j ↦ by
    rw [Place.mem_integers_iff, constPlace_valuation_swapDF,
      _root_.LaurentSeries.valuation_le_one_iff]
    intro n hn
    have hzb : swapDF Ω M F₂ (z * b' j) ∈ (constPlace F₂ hM P).integers := by
      rw [map_mul]; exact mul_mem hz (hbj_int j)
    have h0 := doubleToLaurentAt_coeff_lt_zero hM P hzb hn
    exact (Fintype.linearIndependent_iff.mp b.linearIndependent _ <| by
      rw [← h0, hmul j, map_sum, HahnSeries.coeff_sum]
      exact Finset.sum_congr rfl fun k _ ↦ (hsmul n (A k j) k).symm) i
  have hA_red : ∀ i j, reduceAtP hM P (A i j) = Algebra.leftMulMatrix b (reduceAtP hM P z) i j :=
    fun i j ↦ by
      have h0 := congrArg (reduceAtP hM P) (hmul j)
      rw [reduceAtP_mul hM P hz (hbj_int j), hb'_app j, reduceAtP_includeRight,
        show reduceAtP hM P (∑ k, A k j • b'fun k) = ∑ k, reduceAtP hM P (A k j) • b k by
          rw [reduceAtP, map_sum, HahnSeries.coeff_sum]
          exact Finset.sum_congr rfl fun k _ ↦ hsmul 0 (A k j) k] at h0
      rw [Algebra.leftMulMatrix_eq_repr_mul, h0, map_sum, Finsupp.finsetSum_apply]
      simp [b.repr_self, Finsupp.single_apply]
  let O₁ := (constPlace F₁ hM P).integers
  let redRing : O₁ →+* F₁ :=
    { toFun := fun x ↦ reduceAtP hM P ((swapDF Ω M F₁).symm x.1)
      map_one' := by
        change reduceAtP hM P ((swapDF Ω M F₁).symm 1) = 1
        rw [map_one]; simpa using reduceAtP_includeRight (M := M) hM P (1 : F₁)
      map_mul' := fun x y ↦ by
        rw [Subring.coe_mul, map_mul]
        exact reduceAtP_mul hM P (by rw [AlgEquiv.apply_symm_apply]; exact x.2)
          (by rw [AlgEquiv.apply_symm_apply]; exact y.2)
      map_zero' := by
        change reduceAtP hM P ((swapDF Ω M F₁).symm 0) = 0
        rw [map_zero, reduceAtP, map_zero, HahnSeries.coeff_zero]
      map_add' := fun x y ↦ by rw [Subring.coe_add, map_add]; exact reduceAtP_add hM P _ _ }
  let A_O : Matrix (Fin (Module.finrank F₁ F₂)) (Fin (Module.finrank F₁ F₂)) O₁ :=
    fun i j ↦ ⟨swapDF Ω M F₁ (A i j), hA_int i j⟩
  have hdet_eq : swapDF Ω M F₁ (Algebra.norm E₁ z) = (A_O.det : DoubleField Ω F₁ M) := by
    rw [Algebra.norm_eq_matrix_det b']
    change (swapDF Ω M F₁).toRingHom A.det = O₁.subtype A_O.det
    rw [RingHom.map_det, RingHom.map_det]; congr 1
  refine ⟨hdet_eq ▸ A_O.det.2, ?_⟩
  have hred_det : reduceAtP hM P (Algebra.norm E₁ z) = redRing A_O.det := by
    change reduceAtP hM P (Algebra.norm E₁ z) = reduceAtP hM P ((swapDF Ω M F₁).symm A_O.det.1)
    rw [← hdet_eq, AlgEquiv.symm_apply_apply]
  rw [hred_det, RingHom.map_det redRing, Algebra.norm_eq_matrix_det b]
  congr 1; ext i j
  change reduceAtP hM P ((swapDF Ω M F₁).symm (swapDF Ω M F₁ (A i j))) = _
  rw [AlgEquiv.symm_apply_apply, hA_red i j]

end Specialization

/-! ### 4. Constant/Non-Constant Splitting, Divisor Transpose, and Swap Symmetry -/

section TransposeDiv

variable {Ω M F : Type u} [Field Ω] [IsAlgClosed Ω] [Field M] [Field F] [Algebra Ω M] [Algebra Ω F]

/-- Constant part `constPart hF D : Divisor Ω F` recording coefficients at `constPlace M hF Q`. -/
@[expose] noncomputable def constPart (hF : IsFunctionField Ω F) [IsDomain (M ⊗[Ω] F)] :
    Divisor M (DoubleField Ω M F) →+ Divisor Ω F := by
  classical
  exact Finsupp.liftAddHom fun v : Place M (DoubleField Ω M F) ↦
    if hv : v ∈ Set.range (constPlace M hF) then
      { toFun := fun n ↦ n • WeilDivisor.ofPoint hv.choose
        map_zero' := zero_zsmul _, map_add' := fun _ _ ↦ add_zsmul _ _ _ }
    else 0

@[simp]
theorem constPart_ofPoint_constPlace (hF : IsFunctionField Ω F) [IsDomain (M ⊗[Ω] F)]
    (Q : Place Ω F) :
    constPart (M := M) hF (WeilDivisor.ofPoint (constPlace M hF Q)) = WeilDivisor.ofPoint Q := by
  classical
  have hmem : constPlace M hF Q ∈ Set.range (constPlace M hF) := ⟨Q, rfl⟩
  rw [← one_zsmul (WeilDivisor.ofPoint _), ← WeilDivisor.single_eq_zsmul_ofPoint, constPart,
    Finsupp.liftAddHom_apply_single, dite_eq_left hmem]
  simp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk, one_zsmul]
  rw [constPlace_injective hF hmem.choose_spec]

@[simp]
theorem constPart_ofPoint_nonConst (hF : IsFunctionField Ω F) [IsDomain (M ⊗[Ω] F)]
    (v : NonConstPlace Ω M F) : constPart (M := M) hF (WeilDivisor.ofPoint v.1) = 0 := by
  classical
  rw [← one_zsmul (WeilDivisor.ofPoint v.1), ← WeilDivisor.single_eq_zsmul_ofPoint, constPart,
    Finsupp.liftAddHom_apply_single, dite_eq_right ((mem_nonConstPlace_iff hF v.1).mp v.2)]; rfl

@[simp]
theorem constPart_constConorm (hF : IsFunctionField Ω F) [IsDomain (M ⊗[Ω] F)] (C : Divisor Ω F) :
    constPart (M := M) hF (constConorm M hF C) = C := by
  induction C using Finsupp.induction_linear with
  | zero => simp
  | add _ _ h₁ h₂ => simp [h₁, h₂]
  | single Q n =>
    rw [WeilDivisor.single_eq_zsmul_ofPoint, map_zsmul, map_zsmul, constConorm_ofPoint,
      constPart_ofPoint_constPlace]

@[simp]
theorem coeff_constPart (hF : IsFunctionField Ω F) [IsDomain (M ⊗[Ω] F)]
    (D : Divisor M (DoubleField Ω M F)) (Q : Place Ω F) :
    (constPart (M := M) hF D).coeff Q = D.coeff (constPlace M hF Q) := by
  induction D using Finsupp.induction_linear with
  | zero => simp
  | add _ _ h₁ h₂ => simp [h₁, h₂]
  | single v n =>
    rw [WeilDivisor.single_eq_zsmul_ofPoint, map_zsmul, WeilDivisor.coeff_zsmul,
      WeilDivisor.coeff_zsmul]; congr 1
    by_cases hv : v ∈ Set.range (constPlace M hF)
    · rcases hv with ⟨Q', rfl⟩
      rw [constPart_ofPoint_constPlace]
      rcases eq_or_ne Q' Q with rfl | hne
      · simp
      · rw [WeilDivisor.coeff_ofPoint_of_ne hne.symm,
          WeilDivisor.coeff_ofPoint_of_ne fun h ↦ hne (constPlace_injective hF h).symm]
    · rw [constPart_ofPoint_nonConst hF ⟨v, (mem_nonConstPlace_iff hF v).mpr hv⟩,
        WeilDivisor.coeff_zero, WeilDivisor.coeff_ofPoint_of_ne fun h ↦ hv ⟨Q, h⟩]

/-- Non-constant part `nonConstPart hF D = D - constConorm (constPart D)`. -/
@[expose] noncomputable def nonConstPart (hF : IsFunctionField Ω F) [IsDomain (M ⊗[Ω] F)] :
    Divisor M (DoubleField Ω M F) →+ Divisor M (DoubleField Ω M F) :=
  AddMonoidHom.id _ - (constConorm M hF).comp (constPart (M := M) hF)

@[simp]
theorem coeff_nonConstPart_constPlace (hF : IsFunctionField Ω F) [IsDomain (M ⊗[Ω] F)]
    (D : Divisor M (DoubleField Ω M F)) (Q : Place Ω F) :
    (nonConstPart (M := M) hF D).coeff (constPlace M hF Q) = 0 := by
  change D.coeff (constPlace M hF Q) - (constConorm M hF (constPart hF D)).coeff _ = 0
  rw [coeff_constConorm_constPlace, coeff_constPart, sub_self]

@[simp]
theorem coeff_nonConstPart_nonConst (hF : IsFunctionField Ω F) [IsDomain (M ⊗[Ω] F)]
    (D : Divisor M (DoubleField Ω M F)) (v : NonConstPlace Ω M F) :
    (nonConstPart (M := M) hF D).coeff v.1 = D.coeff v.1 := by
  change D.coeff v.1 - (constConorm M hF (constPart hF D)).coeff v.1 = D.coeff v.1
  rw [coeff_constConorm_of_not_mem_range hF _ ((mem_nonConstPlace_iff hF v.1).mp v.2), sub_zero]

@[simp]
theorem nonConstPart_constConorm (hF : IsFunctionField Ω F) [IsDomain (M ⊗[Ω] F)]
    (C : Divisor Ω F) : nonConstPart (M := M) hF (constConorm M hF C) = 0 := by
  change constConorm M hF C - constConorm M hF (constPart hF (constConorm M hF C)) = 0
  rw [constPart_constConorm, sub_self]

@[simp]
theorem nonConstPart_ofPoint_nonConst (hF : IsFunctionField Ω F) [IsDomain (M ⊗[Ω] F)]
    (v : NonConstPlace Ω M F) :
    nonConstPart (M := M) hF (WeilDivisor.ofPoint v.1) = WeilDivisor.ofPoint v.1 := by
  change WeilDivisor.ofPoint v.1 - constConorm M hF (constPart hF (WeilDivisor.ofPoint v.1)) = _
  rw [constPart_ofPoint_nonConst, map_zero, sub_zero]

theorem constConorm_constPart_add_nonConstPart (hF : IsFunctionField Ω F) [IsDomain (M ⊗[Ω] F)]
    (D : Divisor M (DoubleField Ω M F)) :
    constConorm M hF (constPart (M := M) hF D) + nonConstPart (M := M) hF D = D := by
  change constConorm M hF (constPart hF D) + (D - constConorm M hF (constPart hF D)) = D; abel

/-- Transpose on divisors `Divisor M (DoubleField Ω M F) →+ Divisor F (DoubleField Ω F M)`,
sending constant places to `0` and `v : NonConstPlace` to `swapNonConstPlace hM hF v`. -/
@[expose] noncomputable def transposeDiv (hM : IsFunctionField Ω M) (hF : IsFunctionField Ω F)
    [IsDomain (M ⊗[Ω] F)] [IsDomain (F ⊗[Ω] M)] :
    Divisor M (DoubleField Ω M F) →+ Divisor F (DoubleField Ω F M) := by
  classical
  exact Finsupp.liftAddHom fun v : Place M (DoubleField Ω M F) ↦
    if hv : v ∈ Set.range (constPlace M hF) then 0
    else
      let sw := swapNonConstPlace hM hF ⟨v, (mem_nonConstPlace_iff hF v).mpr hv⟩
      { toFun := fun n ↦ n • WeilDivisor.ofPoint sw.1
        map_zero' := zero_zsmul _, map_add' := fun _ _ ↦ add_zsmul _ _ _ }

@[simp]
theorem transposeDiv_ofPoint_constPlace (hM : IsFunctionField Ω M) (hF : IsFunctionField Ω F)
    [IsDomain (M ⊗[Ω] F)] [IsDomain (F ⊗[Ω] M)] (Q : Place Ω F) :
    transposeDiv hM hF (WeilDivisor.ofPoint (constPlace M hF Q)) = 0 := by
  classical
  rw [← one_zsmul (WeilDivisor.ofPoint _), ← WeilDivisor.single_eq_zsmul_ofPoint, transposeDiv,
    Finsupp.liftAddHom_apply_single, dite_eq_left ⟨Q, rfl⟩]; rfl

@[simp]
theorem transposeDiv_constConorm (hM : IsFunctionField Ω M) (hF : IsFunctionField Ω F)
    [IsDomain (M ⊗[Ω] F)] [IsDomain (F ⊗[Ω] M)] (C : Divisor Ω F) :
    transposeDiv hM hF (constConorm M hF C) = 0 := by
  induction C using Finsupp.induction_linear with
  | zero => simp
  | add _ _ h₁ h₂ => simp [h₁, h₂]
  | single Q n =>
    rw [WeilDivisor.single_eq_zsmul_ofPoint, map_zsmul, map_zsmul, constConorm_ofPoint,
      transposeDiv_ofPoint_constPlace, zsmul_zero]

@[simp]
theorem transposeDiv_ofPoint_nonConst (hM : IsFunctionField Ω M) (hF : IsFunctionField Ω F)
    [IsDomain (M ⊗[Ω] F)] [IsDomain (F ⊗[Ω] M)] (v : NonConstPlace Ω M F) :
    transposeDiv hM hF (WeilDivisor.ofPoint v.1) =
      WeilDivisor.ofPoint (swapNonConstPlace hM hF v).1 := by
  classical
  rw [← one_zsmul (WeilDivisor.ofPoint v.1), ← WeilDivisor.single_eq_zsmul_ofPoint, transposeDiv,
    Finsupp.liftAddHom_apply_single, dite_eq_right ((mem_nonConstPlace_iff hF v.1).mp v.2)]
  simp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk, one_zsmul]

@[simp]
theorem coeff_transposeDiv_constPlace (hM : IsFunctionField Ω M) (hF : IsFunctionField Ω F)
    [IsDomain (M ⊗[Ω] F)] [IsDomain (F ⊗[Ω] M)] (D : Divisor M (DoubleField Ω M F))
    (P : Place Ω M) : (transposeDiv hM hF D).coeff (constPlace F hM P) = 0 := by
  induction D using Finsupp.induction_linear with
  | zero => simp
  | add _ _ h₁ h₂ => simp [h₁, h₂]
  | single v n =>
    rw [WeilDivisor.single_eq_zsmul_ofPoint, map_zsmul, WeilDivisor.coeff_zsmul]
    by_cases hv : v ∈ Set.range (constPlace M hF)
    · rcases hv with ⟨Q, rfl⟩; simp
    · let vnc : NonConstPlace Ω M F := ⟨v, (mem_nonConstPlace_iff hF v).mpr hv⟩
      change n * (transposeDiv hM hF (WeilDivisor.ofPoint vnc.1)).coeff _ = 0
      rw [transposeDiv_ofPoint_nonConst, WeilDivisor.coeff_ofPoint_of_ne]
      · simp
      · exact fun h ↦ ((mem_nonConstPlace_iff hM _).mp (swapNonConstPlace hM hF vnc).2) ⟨P, h⟩

@[simp]
theorem coeff_transposeDiv_nonConst (hM : IsFunctionField Ω M) (hF : IsFunctionField Ω F)
    [IsDomain (M ⊗[Ω] F)] [IsDomain (F ⊗[Ω] M)] (D : Divisor M (DoubleField Ω M F))
    (w : NonConstPlace Ω F M) :
    (transposeDiv hM hF D).coeff w.1 = D.coeff (swapNonConstPlace hF hM w).1 := by
  induction D using Finsupp.induction_linear with
  | zero => simp
  | add _ _ h₁ h₂ => simp [h₁, h₂]
  | single v n =>
    rw [WeilDivisor.single_eq_zsmul_ofPoint, map_zsmul, WeilDivisor.coeff_zsmul,
      WeilDivisor.coeff_zsmul]; congr 1
    by_cases hv : v ∈ Set.range (constPlace M hF)
    · rcases hv with ⟨Q, rfl⟩
      rw [transposeDiv_ofPoint_constPlace, WeilDivisor.coeff_zero, WeilDivisor.coeff_ofPoint_of_ne]
      exact fun h ↦ ((mem_nonConstPlace_iff hF _).mp (swapNonConstPlace hF hM w).2) ⟨Q, h.symm⟩
    · let vnc : NonConstPlace Ω M F := ⟨v, (mem_nonConstPlace_iff hF v).mpr hv⟩
      change (transposeDiv hM hF (WeilDivisor.ofPoint vnc.1)).coeff w.1 = _
      rw [transposeDiv_ofPoint_nonConst]
      by_cases heq : w = swapNonConstPlace hM hF vnc
      · subst heq
        rw [← swapNonConstPlace_symm hM hF, Equiv.symm_apply_apply,
          WeilDivisor.coeff_ofPoint_self, WeilDivisor.coeff_ofPoint_self]
      · have hne2 : (swapNonConstPlace hF hM w).1 ≠ vnc.1 := fun h ↦ heq <| by
          have : swapNonConstPlace hF hM w = vnc := Subtype.ext h
          rw [← this, ← swapNonConstPlace_symm hF hM, Equiv.symm_apply_apply]
        rw [WeilDivisor.coeff_ofPoint_of_ne (fun h ↦ heq (Subtype.ext h)),
          WeilDivisor.coeff_ofPoint_of_ne hne2]

theorem transposeDiv_nonneg (hM : IsFunctionField Ω M) (hF : IsFunctionField Ω F)
    [IsDomain (M ⊗[Ω] F)] [IsDomain (F ⊗[Ω] M)] {D : Divisor M (DoubleField Ω M F)}
    (hD : 0 ≤ D) : 0 ≤ transposeDiv hM hF D := WeilDivisor.le_iff.mpr fun u ↦ by
  rw [WeilDivisor.coeff_zero]
  by_cases hu : u ∈ Set.range (constPlace F hM)
  · rcases hu with ⟨P, rfl⟩; rw [coeff_transposeDiv_constPlace]
  · rw [coeff_transposeDiv_nonConst hM hF D ⟨u, (mem_nonConstPlace_iff hM u).mpr hu⟩]
    exact WeilDivisor.coeff_nonneg hD _

@[simp]
theorem transposeDiv_transposeDiv (hM : IsFunctionField Ω M) (hF : IsFunctionField Ω F)
    [IsDomain (M ⊗[Ω] F)] [IsDomain (F ⊗[Ω] M)] (D : Divisor M (DoubleField Ω M F)) :
    transposeDiv hF hM (transposeDiv hM hF D) = nonConstPart (M := M) hF D := by
  refine WeilDivisor.ext fun v ↦ ?_
  by_cases hv : v ∈ Set.range (constPlace M hF)
  · rcases hv with ⟨Q, rfl⟩; simp
  · let vnc : NonConstPlace Ω M F := ⟨v, (mem_nonConstPlace_iff hF v).mpr hv⟩
    change (transposeDiv hF hM (transposeDiv hM hF D)).coeff vnc.1 =
      (nonConstPart (M := M) hF D).coeff vnc.1
    rw [coeff_transposeDiv_nonConst, coeff_transposeDiv_nonConst, coeff_nonConstPart_nonConst,
      ← swapNonConstPlace_symm hM hF, Equiv.symm_apply_apply]

theorem transposeDiv_principal (hM : IsFunctionField Ω M) (hF : IsFunctionField Ω F)
    [IsDomain (M ⊗[Ω] F)] [IsDomain (F ⊗[Ω] M)] (z : (DoubleField Ω M F)ˣ) :
    transposeDiv hM hF (Divisor.principal (isFunctionField_doubleField (K := M) hF) z) =
      nonConstPart (M := F) hM (Divisor.principal (isFunctionField_doubleField (K := F) hM)
        (Units.map (swapDF Ω M F : DoubleField Ω M F →* DoubleField Ω F M) z)) := by
  refine WeilDivisor.ext fun u ↦ ?_
  by_cases hu : u ∈ Set.range (constPlace F hM)
  · rcases hu with ⟨P, rfl⟩; simp
  · let unc : NonConstPlace Ω F M := ⟨u, (mem_nonConstPlace_iff hM u).mpr hu⟩
    change (transposeDiv hM hF _).coeff unc.1 = (nonConstPart hM _).coeff unc.1
    rw [coeff_transposeDiv_nonConst, coeff_nonConstPart_nonConst, Divisor.coeff_principal,
      Divisor.coeff_principal, Units.coe_map, MonoidHom.coe_ofClass]
    have hsw := swapNonConstPlace_ord hF hM unc (swapDF Ω M F z)
    rwa [← swapDF_symm Ω M F, AlgEquiv.symm_apply_apply] at hsw

end TransposeDiv

end PaperLib.GaloisRepresentation.ModularNewform.RoquetteRosatiPositivity
