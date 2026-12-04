/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.DegenerationsUnobstructedFano.SmoothFano
public import PaperLib.AlgebraicGeometry.NoriConnectivityLefschetz.DeligneIllusie
public import PaperLib.AlgebraicGeometry.NoriConnectivityLefschetz.FlatBaseChange
public import PaperLib.AlgebraicGeometry.NoriConnectivityLefschetz.ProjectiveSerre
public import PaperLib.AlgebraicGeometry.NoriConnectivityLefschetz.SpreadModel
public import PaperLib.AlgebraicGeometry.NoriConnectivityLefschetz.UniformTwistVanishing
public import PaperLib.AlgebraicGeometry.Scheme.ComponentDecomposition.Basic
public import PaperLib.AlgebraicGeometry.Scheme.ComponentDecomposition.Unibranch
public import PaperLib.AlgebraicGeometry.Scheme.ComponentDecomposition.Witnesses
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

import PaperLib.AlgebraicGeometry.Differential.BaseChange
import PaperLib.AlgebraicGeometry.Endomorphism.AxGrothendieck.Jacobson
import PaperLib.AlgebraicGeometry.Modules.Coherent.Basic
import PaperLib.AlgebraicGeometry.Modules.Coherent.Oka
import PaperLib.AlgebraicGeometry.Modules.Coherent.WeakSerre
import PaperLib.AlgebraicGeometry.Modules.Nakayama.Fiber
import PaperLib.AlgebraicGeometry.Modules.Nakayama.LocallyFree
import PaperLib.AlgebraicGeometry.Modules.Nakayama.Vanishing
import PaperLib.AlgebraicGeometry.Picard.Ample
import Mathlib.Algebra.Algebra.ZMod
import Mathlib.Algebra.Field.ULift
import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Smooth.Field
import Mathlib.RingTheory.Smooth.Locus
import TauCeti.AlgebraicGeometry.Cohomology.Biproduct
import TauCeti.AlgebraicGeometry.Cohomology.Cech.BaseChange
import TauCeti.AlgebraicGeometry.Cohomology.ClosedImmersion.Linear
import TauCeti.AlgebraicGeometry.IrreducibleOfConnectedDomainStalk
import TauCeti.AlgebraicGeometry.Modules.Products
import TauCeti.AlgebraicGeometry.Modules.Pullback.Basic
import TauCeti.AlgebraicGeometry.Modules.Restriction.Basic
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Regular
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.RelativeDimension
import TauCeti.AlgebraicGeometry.Noetherian
import Mathlib.Tactic.Ring

/-!
# Characteristic-Zero Kodaira Vanishing via Spreading Out and Deligne–Illusie

This module assembles the final bridge from characteristic-`p` Deligne–Illusie vanishing
(`DeligneIllusie.kodaira_vanishing_of_w2_lift`) to characteristic-zero Kodaira vanishing for
smooth proper schemes over a field `K` of characteristic zero:

1. **Generic smoothness and `W₂`-lifts** (`exists_ne_zero_smooth_away`,
   `exists_w2Ring_lift_of_smooth_int`): every finite-type `ℤ`-domain of characteristic zero admits
   a nonzero element `f` with `Localization.Away f` smooth over `ℤ`; every nontrivial smooth
   `ℤ`-algebra in which `d!` is invertible admits a ring homomorphism into a length-two Witt ring
   `W2Ring.{u} p Q2` whose residue field `ResField.{u} p Q2` is finite of prime characteristic
   `p > d`.
2. **Canonical base change, coherence, and stalk flatness** (`canonicalSheafBaseChangeIso`,
   `pullbackCanonicalTensorIso`, `isCoherent_exteriorPower_relativeDifferentials`,
   `flat_stalk_invertible_of_smooth`, `projStandardCover`).
3. **Characteristic-zero Kodaira vanishing** (`kodaira_vanishing_of_smoothOfRelativeDimension`):
   combining `ProjectiveModel.exists_projective_model`,
   `SpreadModel.exists_spread_projective_model`,
   `ProjectiveSerre.moduleFinite_cohomology_of_isClosedImmersion_proj`,
   `FlatBaseChange.exists_ne_zero_forall_free_baseChange_away`,
   `DeligneIllusie.kodaira_vanishing_of_w2_lift`, and
   `FlatBaseChange.subsingleton_cohomology_pullback_of_free_of_subsingleton_fiber`.
4. **Connected-component reduction** (`exists_smoothOfRelativeDimension_of_connected`,
   `subsingleton_cohomology_of_connectedComponents`, `kodaira_vanishing_of_smooth_proper`):
   reducing arbitrary smooth proper schemes over a characteristic-zero field `K` to their
   finitely many connected components, each smooth of constant relative dimension.
-/

public section

open CategoryTheory Opposite TauCeti.AlgebraicGeometry
open scoped Polynomial TensorProduct BigOperators MonoidalCategory IntermediateField

attribute [local instance] MvPolynomial.gradedAlgebra

universe u

namespace AlgebraicGeometry.NoriConnectivityLefschetz

/-! ### 1. Generic Smoothness over `ℤ` and `W₂`-Ring Lifts -/

section GenericSmoothnessAndW2Lift

/-- Every finite-type `ℤ`-domain `R` of characteristic zero has a nonzero element `f ∈ R` such
that `Localization.Away f` is smooth over `ℤ`. -/
theorem exists_ne_zero_smooth_away {R : Type u} [CommRing R] [IsDomain R] [CharZero R]
    [Algebra.FiniteType ℤ R] :
    ∃ f : R, f ≠ 0 ∧ Algebra.Smooth ℤ (Localization.Away f) := by
  have _ : Algebra.FinitePresentation ℤ R :=
    Algebra.FinitePresentation.of_finiteType.mp inferInstance
  let L := FractionRing R
  have _ : CharZero L := charZero_of_injective_algebraMap (IsFractionRing.injective R L)
  have _ := IsScalarTower.of_algebraMap_eq (R := ℤ) (S := ℚ) (A := L) fun n ↦ by
    rw [eq_intCast, eq_intCast, map_intCast]
  have _ : Algebra.FormallySmooth ℤ ℚ :=
    Algebra.FormallySmooth.of_isLocalization (nonZeroDivisors ℤ)
  have _ : Algebra.EssFiniteType R L :=
    Algebra.EssFiniteType.of_isLocalization L (nonZeroDivisors R)
  have _ : Algebra.EssFiniteType ℤ L := Algebra.EssFiniteType.comp ℤ R L
  have _ : Algebra.EssFiniteType ℚ L := Algebra.EssFiniteType.of_comp ℤ ℚ L
  have _ : Algebra.FormallySmooth ℚ L := Algebra.FormallySmooth.of_perfectField
  have _ : Algebra.FormallySmooth ℤ L := Algebra.FormallySmooth.comp ℤ ℚ L
  have hsub : (⊥ : Ideal R).primeCompl = nonZeroDivisors R := by
    ext x
    simp [Ideal.primeCompl, mem_nonZeroDivisors_iff_ne_zero]
  have _ : IsLocalization (nonZeroDivisors R) (Localization.AtPrime (⊥ : Ideal R)) :=
    hsub ▸ Localization.isLocalization
  let eL : L ≃ₐ[ℤ] Localization.AtPrime (⊥ : Ideal R) :=
    (IsLocalization.algEquiv (nonZeroDivisors R) L
      (Localization.AtPrime (⊥ : Ideal R))).restrictScalars ℤ
  have _ : Algebra.IsSmoothAt ℤ (⊥ : Ideal R) := Algebra.FormallySmooth.of_equiv eL
  obtain ⟨f, hf, hsm⟩ := Algebra.IsSmoothAt.exists_notMem_smooth ℤ (⊥ : Ideal R)
  exact ⟨f, by simpa using hf, hsm⟩

/-- Lift a monic polynomial `Q : (ZMod p)[X]` to a monic polynomial `Q2 : (ZMod (p ^ 2))[X]`
whose reduction modulo `p` equals `Q`. -/
private lemma exists_monic_lift_w2ReducePoly (p : ℕ) [hp : Fact p.Prime] {Q : (ZMod p)[X]}
    (hQ : Q.Monic) :
    ∃ Q2 : (ZMod (p ^ 2))[X], Q2.Monic ∧ w2ReducePoly p Q2 = Q := by
  have _ : NeZero p := ⟨hp.out.ne_zero⟩
  choose c hc using fun i : ℕ ↦ w2ReduceZMod_surjective p (Q.coeff i)
  let n : ℕ := Q.natDegree
  let R2 : (ZMod (p ^ 2))[X] := ∑ i ∈ Finset.range n, Polynomial.C (c i) * Polynomial.X ^ i
  let Q2 : (ZMod (p ^ 2))[X] := Polynomial.X ^ n + R2
  have hdegR : R2.degree < (n : WithBot ℕ) := by
    refine (Polynomial.degree_sum_le (Finset.range n) _).trans_lt ?_
    refine (Finset.sup_lt_iff (WithBot.bot_lt_coe n)).mpr fun i hi ↦ ?_
    have hlt : i < n := Finset.mem_range.mp hi
    exact (Polynomial.degree_C_mul_X_pow_le i (c i)).trans_lt (WithBot.coe_lt_coe.mpr hlt)
  have hQ2_monic : Q2.Monic := Polynomial.monic_X_pow_add hdegR
  have hQ2_red : w2ReducePoly p Q2 = Q := by
    have hmap : w2ReducePoly p Q2 =
        Polynomial.X ^ n + ∑ i ∈ Finset.range n, Polynomial.C (Q.coeff i) * Polynomial.X ^ i := by
      simp only [Q2, R2, map_add, map_pow, map_sum, map_mul]
      have hX : w2ReducePoly p Polynomial.X = Polynomial.X := Polynomial.map_X _
      have hC : ∀ a, w2ReducePoly p (Polynomial.C a) = Polynomial.C (w2ReduceZMod p a) :=
        fun a ↦ Polynomial.map_C _
      simp only [hX, hC, hc]
    rw [hmap, add_comm]
    conv_rhs => rw [Q.as_sum_range_C_mul_X_pow]
    rw [Finset.sum_range_succ, hQ.coeff_natDegree, map_one, one_mul]
  exact ⟨Q2, hQ2_monic, hQ2_red⟩

/-- Every nontrivial smooth `ℤ`-algebra `S` in which `d!` is a unit admits a ring homomorphism
`S →+* W2Ring.{u} p Q2` into a length-two Witt ring over a finite residue field
`ResField.{u} p Q2` of prime characteristic `p > d`. -/
theorem exists_w2Ring_lift_of_smooth_int {S : Type u} [CommRing S] [Nontrivial S]
    [Algebra.Smooth ℤ S] {d : ℕ} (hd : IsUnit (d.factorial : S)) :
    ∃ (p : ℕ) (_ : Fact p.Prime) (Q2 : (ZMod (p ^ 2))[X]),
      d < p ∧ Q2.Monic ∧ Irreducible (w2ReducePoly p Q2) ∧
        Finite (ResField.{u} p Q2) ∧ CharP (ResField.{u} p Q2) p ∧
        Nonempty (S →+* W2Ring.{u} p Q2) := by
  obtain ⟨𝔪, h𝔪⟩ := Ideal.exists_maximal S
  let F := S ⧸ 𝔪
  let _ : Field F := Ideal.Quotient.field 𝔪
  have _ : Algebra.FiniteType ℤ S := inferInstance
  have _ : Finite F := Ideal.finite_quotient_of_finiteType Int.finite_quotient_of_isMaximal 𝔪
  let p : ℕ := ringChar F
  have _ : CharP F p := ringChar.charP F
  have hp_ne : p ≠ 0 := CharP.char_ne_zero_of_finite F p
  have _ : NeZero p := ⟨hp_ne⟩
  have _ : Fact p.Prime := CharP.char_is_prime_of_pos F p
  have hp_prime : p.Prime := Fact.out
  have hdp : d < p := by
    by_contra hlt
    have hle : p ≤ d := Nat.le_of_not_lt hlt
    obtain ⟨t, ht⟩ := Nat.dvd_factorial hp_prime.pos hle
    have hzero : (d.factorial : F) = 0 := by
      rw [ht, Nat.cast_mul, CharP.cast_eq_zero F p, zero_mul]
    have hunit : IsUnit (d.factorial : F) := by
      simpa only [map_natCast] using hd.map (Ideal.Quotient.mk 𝔪)
    exact hunit.ne_zero hzero
  let _ : Algebra (ZMod p) F := ZMod.algebra F p
  obtain ⟨α, hα⟩ := Field.exists_primitive_element_of_finite_top (ZMod p) F
  let Q : (ZMod p)[X] := minpoly (ZMod p) α
  have _ : Module.Finite (ZMod p) F := Module.Finite.of_finite
  have hα_int : _root_.IsIntegral (ZMod p) α := Algebra.IsIntegral.isIntegral α
  have hQ_monic : Q.Monic := minpoly.monic hα_int
  have hQ_irred : Irreducible Q := minpoly.irreducible hα_int
  obtain ⟨Q2, hQ2_monic, hQ2_red⟩ := exists_monic_lift_w2ReducePoly p hQ_monic
  have hQ2_irred : Irreducible (w2ReducePoly p Q2) := hQ2_red.symm ▸ hQ_irred
  have _ : Fact (Irreducible (w2ReducePoly p Q2)) := ⟨hQ2_irred⟩
  let e1 : AdjoinRoot Q ≃ₐ[ZMod p] (ZMod p)⟮α⟯ :=
    IntermediateField.adjoinRootEquivAdjoin (ZMod p) hα_int
  let e2 : (ZMod p)⟮α⟯ ≃ₐ[ZMod p] (⊤ : IntermediateField (ZMod p) F) :=
    IntermediateField.equivOfEq hα
  let e3 : (⊤ : IntermediateField (ZMod p) F) ≃ₐ[ZMod p] F :=
    IntermediateField.topEquiv
  let e4 : AdjoinRoot Q ≃+* AdjoinRoot (w2ReducePoly p Q2) :=
    hQ2_red ▸ RingEquiv.refl (AdjoinRoot Q)
  let e5 : AdjoinRoot (w2ReducePoly p Q2) ≃+* ResField.{u} p Q2 := ULift.ringEquiv.symm
  let eF : F ≃+* ResField.{u} p Q2 :=
    (e1.trans (e2.trans e3)).toRingEquiv.symm.trans (e4.trans e5)
  have hfin_res : Finite (ResField.{u} p Q2) := Finite.of_equiv F eF.toEquiv
  have hchar_res : CharP (ResField.{u} p Q2) p := ⟨fun n ↦ by
    rw [← map_natCast eF, map_eq_zero_iff _ eF.injective, CharP.cast_eq_zero_iff F p n]⟩
  let f_res : S →ₐ[ℤ] ResField.{u} p Q2 :=
    (eF.toRingHom.comp (Ideal.Quotient.mk 𝔪)).toIntAlgHom
  let g_red : W2Ring.{u} p Q2 →ₐ[ℤ] ResField.{u} p Q2 := (w2Reduce.{u} p Q2).toIntAlgHom
  let Iker := RingHom.ker (g_red : W2Ring.{u} p Q2 →+* ResField.{u} p Q2)
  have hker_sq : Iker ^ 2 = ⊥ := by
    rw [eq_bot_iff, pow_two Iker, Ideal.mul_le]
    intro x hx y hy
    obtain ⟨a, rfl⟩ := (w2Reduce_eq_zero_iff p hQ2_monic x).mp hx
    obtain ⟨b, rfl⟩ := (w2Reduce_eq_zero_iff p hQ2_monic y).mp hy
    change (p : W2Ring.{u} p Q2) * a * ((p : W2Ring.{u} p Q2) * b) = 0
    rw [show (p : W2Ring.{u} p Q2) * a * ((p : W2Ring.{u} p Q2) * b) =
      ((p : W2Ring.{u} p Q2) * (p : W2Ring.{u} p Q2)) * (a * b) by ring,
      w2_p_mul_p p Q2, zero_mul]
  let φ_alg : S →ₐ[ℤ] W2Ring.{u} p Q2 :=
    Algebra.FormallySmooth.liftOfSurjective f_res g_red
      (w2Reduce_surjective p Q2) ⟨2, hker_sq⟩
  exact ⟨p, ⟨hp_prime⟩, Q2, hdp, hQ2_monic, hQ2_irred, hfin_res, hchar_res, ⟨φ_alg.toRingHom⟩⟩

end GenericSmoothnessAndW2Lift

/-! ### 2. Canonical Base Change, Coherence, Flatness, and Projective Cover -/

section CanonicalBaseChangeAndFlatness

/-- Base-change isomorphism `g^* Ω¹_{X/R} ≅ Ω¹_{Y/S}` as finite locally free sheaves for a
Cartesian square `Y = X ×_R S` of smooth schemes. -/
noncomputable def pullbackRelativeDifferentialsBaseChangeIso
    {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]
    {X Y : Scheme.{u}} [X.Over (Spec (.of R))] [Y.Over (Spec (.of S))]
    [Smooth (X ↘ Spec (.of R))] [Smooth (Y ↘ Spec (.of S))]
    {g : Y ⟶ X}
    (H : IsPullback g (Y ↘ Spec (.of S)) (X ↘ Spec (.of R))
      (Spec.map (CommRingCat.ofHom (algebraMap R S)))) :
    (FiniteLocallyFreeSheaf.pullback g).obj (FiniteLocallyFreeSheaf.relativeDifferentials R X) ≅
      FiniteLocallyFreeSheaf.relativeDifferentials S Y :=
  ObjectProperty.isoMk (Scheme.Modules.isFiniteLocallyFree Y)
    (eqToIso ((FiniteLocallyFreeSheaf.pullback_obj_obj g _).trans
        (congrArg _ (FiniteLocallyFreeSheaf.relativeDifferentials_obj R X))) ≪≫
      (Scheme.Modules.pullback g).mapIso
        (Scheme.Hom.differentialsIsoRelativeDifferentials R X).symm ≪≫
      Scheme.Hom.differentialsBaseChangeIso H ≪≫
      Scheme.Hom.differentialsIsoRelativeDifferentials S Y ≪≫
      eqToIso (FiniteLocallyFreeSheaf.relativeDifferentials_obj S Y).symm)

/-- Base-change isomorphism `g^* ω_{X/R} ≅ ω_{Y/S}` for a Cartesian square `Y = X ×_R S` of smooth
schemes. -/
noncomputable def canonicalSheafBaseChangeIso
    {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]
    {X Y : Scheme.{u}} [X.Over (Spec (.of R))] [Y.Over (Spec (.of S))]
    [Smooth (X ↘ Spec (.of R))] [Smooth (Y ↘ Spec (.of S))]
    {g : Y ⟶ X}
    (H : IsPullback g (Y ↘ Spec (.of S)) (X ↘ Spec (.of R))
      (Spec.map (CommRingCat.ofHom (algebraMap R S)))) :
    (InvertibleSheaf.pullback g).obj (canonicalSheaf R X) ≅ canonicalSheaf S Y :=
  FiniteLocallyFreeSheaf.pullbackDetIso g (FiniteLocallyFreeSheaf.relativeDifferentials R X) ≪≫
    eqToIso (FiniteLocallyFreeSheaf.determinantCore_obj _).symm ≪≫
    (FiniteLocallyFreeSheaf.determinantCore Y).mapIso
      (Core.isoMk (pullbackRelativeDifferentialsBaseChangeIso H)) ≪≫
    eqToIso (FiniteLocallyFreeSheaf.determinantCore_obj _)

/-- Pullback isomorphism `g^* (ω_{X/R} ⊗ A) ≅ ω_{Y/S} ⊗ g^* A` on `Y.Modules` for a Cartesian
square `Y = X ×_R S` of smooth schemes. -/
noncomputable def pullbackCanonicalTensorIso
    {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]
    {X Y : Scheme.{u}} [X.Over (Spec (.of R))] [Y.Over (Spec (.of S))]
    [Smooth (X ↘ Spec (.of R))] [Smooth (Y ↘ Spec (.of S))]
    {g : Y ⟶ X}
    (H : IsPullback g (Y ↘ Spec (.of S)) (X ↘ Spec (.of R))
      (Spec.map (CommRingCat.ofHom (algebraMap R S))))
    (A : InvertibleSheaf X) :
    (Scheme.Modules.pullback g).obj
        (InvertibleSheaf.tensorProduct (canonicalSheaf R X) A).obj ≅
      (InvertibleSheaf.tensorProduct (canonicalSheaf S Y)
        ((InvertibleSheaf.pullback g).obj A)).obj := by
  have hmk : LineBundleClass.mk
      ((InvertibleSheaf.pullback g).obj (InvertibleSheaf.tensorProduct (canonicalSheaf R X) A)) =
      LineBundleClass.mk
        (InvertibleSheaf.tensorProduct (canonicalSheaf S Y)
          ((InvertibleSheaf.pullback g).obj A)) := by
    rw [← LineBundleClass.pullback_mk, LineBundleClass.mk_tensorProduct,
      ← LineBundleClass.pullbackHom_apply, map_mul, LineBundleClass.pullbackHom_apply,
      LineBundleClass.pullbackHom_apply, LineBundleClass.mk_tensorProduct,
      LineBundleClass.pullback_mk, LineBundleClass.pullback_mk]
    congr 1
    exact LineBundleClass.mk_eq_mk_iff.mpr
      ⟨(SheafOfModules.isInvertible Y).ι.mapIso (canonicalSheafBaseChangeIso H)⟩
  exact (eqToIso (InvertibleSheaf.pullback_obj_obj g _)).symm ≪≫
    Classical.choice (LineBundleClass.mk_eq_mk_iff.mp hmk)

/-- On a locally Noetherian smooth scheme `Y / Spec R`, every exterior power `⋀^a Ω¹_{Y/R}` is
coherent. -/
theorem isCoherent_exteriorPower_relativeDifferentials (R : Type u) [CommRing R]
    (Y : Scheme.{u}) [Y.Over (Spec (.of R))] [Smooth (Y ↘ Spec (.of R))]
    [IsLocallyNoetherian Y] (a : ℕ) :
    (CechDeRham.exteriorPowerObj (Y.relativeDifferentials R) a).IsCoherent := by
  let E := FiniteLocallyFreeSheaf.relativeDifferentials R Y
  let Ea := (FiniteLocallyFreeSheaf.exteriorPower Y a).obj E
  have hflf : Scheme.Modules.isFiniteLocallyFree Y
      (CechDeRham.exteriorPowerObj (Y.relativeDifferentials R) a) := by
    have hprop := Ea.property
    rw [FiniteLocallyFreeSheaf.exteriorPower_obj_obj,
      FiniteLocallyFreeSheaf.relativeDifferentials_obj] at hprop
    exact hprop
  exact (Y.isOkaCoherent_iff_forall_isFiniteLocallyFree.mp inferInstance) _ hflf

/-- On a smooth scheme `X / Spec R`, every stalk of an invertible sheaf `L` is flat over `R`. -/
theorem flat_stalk_invertible_of_smooth (R : Type u) [CommRing R] {X : Scheme.{u}}
    [X.Over (Spec (.of R))] [Smooth (X ↘ Spec (.of R))] (L : InvertibleSheaf X) (x : X) :
    Module.Flat R (L.obj.presheaf.stalk x) := by
  have _ : Flat (X ↘ Spec (.of R)) := inferInstance
  obtain ⟨_, ⟨U, hU, rfl⟩, hxU, -⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
  have hUflat : ((X ↘ Spec (.of R)).appLE ⊤ U le_top).hom.Flat :=
    HasRingHomProperty.appLE (P := @Flat) (X ↘ Spec (.of R)) inferInstance
      ⟨⊤, isAffineOpen_top _⟩ ⟨U, hU⟩ le_top
  have hIsoFlat : (Scheme.ΓSpecIso (.of R)).inv.hom.Flat :=
    RingHom.Flat.of_bijective (Scheme.ΓSpecIso (.of R)).symm.commRingCatIsoToRingEquiv.bijective
  have hBaseFlat : ((X.baseRingToStructurePresheaf R).app (op U)).hom.Flat := by
    rw [Scheme.baseRingToStructurePresheaf_app_eq_appLE, CommRingCat.hom_comp]
    exact RingHom.Flat.comp hIsoFlat hUflat
  let _ : Algebra R Γ(X, U) := ((X.baseRingToStructurePresheaf R).app (op U)).hom.toAlgebra
  have _ : Module.Flat R Γ(X, U) := RingHom.flat_algebraMap_iff.mp hBaseFlat
  let _ := X.presheaf.algebra_section_stalk ⟨x, hxU⟩
  have _ := X.isScalarTower_base_section_stalk R ⟨x, hxU⟩
  have _ := hU.isLocalization_stalk ⟨x, hxU⟩
  have _ : Module.Flat Γ(X, U) (X.presheaf.stalk x) :=
    IsLocalization.flat (X.presheaf.stalk x) (hU.primeIdealOf ⟨x, hxU⟩).asIdeal.primeCompl
  have _ : Module.Flat R (X.presheaf.stalk x) := Module.Flat.trans R Γ(X, U) (X.presheaf.stalk x)
  have hflf : Scheme.Modules.isFiniteLocallyFree X L.obj :=
    ((InvertibleSheaf.toFiniteLocallyFree X).obj L).property
  have _ : Module.Flat (X.presheaf.stalk x) (L.obj.presheaf.stalk x) :=
    ((Scheme.Modules.isFiniteLocallyFree_iff_isFinitePresentation_and_forall_flat_stalk
      L.obj).mp hflf).2 x
  exact Module.Flat.trans R (X.presheaf.stalk x) (L.obj.presheaf.stalk x)

/-- The standard finite affine open cover of `Proj I.quotientGrading` by the coordinate basic opens
`D_+(X_j)`, indexed in `Type u`. -/
noncomputable def projStandardCover {R : Type u} [CommRing R] {m : ℕ}
    (I : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (m + 1)) R)) :
    ULift.{u} (Fin (m + 1)) → (Proj I.quotientGrading).Opens :=
  fun j ↦ Proj.basicOpen I.quotientGrading (Ideal.Quotient.mk I.toIdeal (MvPolynomial.X j.down))

@[simp]
theorem projStandardCover_apply {R : Type u} [CommRing R] {m : ℕ}
    (I : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (m + 1)) R))
    (j : ULift.{u} (Fin (m + 1))) :
    projStandardCover I j =
      Proj.basicOpen I.quotientGrading (Ideal.Quotient.mk I.toIdeal (MvPolynomial.X j.down)) := by
  unfold projStandardCover; rfl

theorem projStandardCover_iSup {R : Type u} [CommRing R] {m : ℕ}
    (I : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (m + 1)) R)) :
    ⨆ j, projStandardCover I j = ⊤ := by
  dsimp only [projStandardCover]
  rw [← Equiv.ulift.symm.iSup_comp]
  exact I.iSup_basicOpen_eq_top

theorem isAffineOpen_finset_inf_projStandardCover {R : Type u} [CommRing R] {m : ℕ}
    (I : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (m + 1)) R))
    (s : Finset (ULift.{u} (Fin (m + 1)))) (hs : s.Nonempty) :
    IsAffineOpen (s.inf (projStandardCover I)) := by
  have _ : IsAffineHom (Limits.pullback.diagonal (Limits.terminal.from (Proj I.quotientGrading))) :=
    isAffineHom_diagonal_proj I
  refine IsAffineOpen.finset_inf s hs fun j _ ↦ ?_
  exact Proj.isAffineOpen_basicOpen I.quotientGrading
    (Ideal.Quotient.mk I.toIdeal (MvPolynomial.X j.down))
    (I.mk_X_mem_quotientGrading j.down) one_pos

end CanonicalBaseChangeAndFlatness

/-! ### 3. Characteristic-Zero Kodaira Vanishing for Constant Relative Dimension -/

section CharZeroKodaira

/-- **Kodaira Vanishing for smooth proper schemes of constant relative dimension in char 0**:
for a smooth proper scheme `X / Spec K` of relative dimension `d` over a field `K` of
characteristic zero, any ample invertible sheaf `A` on `X`, and any `q > 0`,
`H^q(X, ω_{X/K} ⊗ A) = 0`. -/
theorem kodaira_vanishing_of_smoothOfRelativeDimension (K : Type u) [Field K] [CharZero K]
    (X : Scheme.{u}) [X.Over (Spec (.of K))] {d : ℕ}
    [SmoothOfRelativeDimension d (X ↘ Spec (.of K))] [IsProper (X ↘ Spec (.of K))]
    (A : InvertibleSheaf X) (hA : A.IsAmple) {q : ℕ} (hq : 0 < q) :
    let +zeta _ := SmoothOfRelativeDimension.smooth d (X ↘ Spec (.of K))
    Subsingleton (Scheme.Modules.Cohomology
      (InvertibleSheaf.tensorProduct (canonicalSheaf K X) A).obj q) := by
  have _ : Smooth (X ↘ Spec (.of K)) := SmoothOfRelativeDimension.smooth d (X ↘ Spec (.of K))
  -- Step 1: Realize `(X, A)` as a closed subscheme `X_K = Proj (K[X_0,...,X_{m+1}] / I_K)` with
  -- `A_K^{⊗ M} ≅ 𝒪(1)`.
  obtain ⟨M, hM, m, I_K, e, he_over, ⟨hpow_K⟩⟩ := exists_projective_model (R := K) A hA
  let X_K : Scheme.{u} := Proj I_K.quotientGrading
  let A_K : InvertibleSheaf X_K := (InvertibleSheaf.pullback e.inv).obj A
  have he_inv_over : e.inv.IsOver (Spec (.of K)) := ⟨by
    rw [← he_over.comp_over, Iso.inv_hom_id_assoc]⟩
  have hK_id : Spec.map (CommRingCat.ofHom (algebraMap K K)) = 𝟙 (Spec (.of K)) := by
    have : CommRingCat.ofHom (algebraMap K K) = 𝟙 (CommRingCat.of K) := rfl
    rw [this, Spec.map_id]
  have _ : IsIso (Spec.map (CommRingCat.ofHom (algebraMap K K))) := hK_id ▸ inferInstance
  have H_e : IsPullback e.inv (X_K ↘ Spec (.of K)) (X ↘ Spec (.of K))
      (Spec.map (CommRingCat.ofHom (algebraMap K K))) := by
    refine IsPullback.of_horiz_isIso ⟨?_⟩
    rw [hK_id, Category.comp_id, he_inv_over.comp_over]
  have hsm_K : SmoothOfRelativeDimension d (X_K ↘ Spec (.of K)) :=
    MorphismProperty.of_isPullback H_e inferInstance
  have _ : Smooth (X_K ↘ Spec (.of K)) := SmoothOfRelativeDimension.smooth d (X_K ↘ Spec (.of K))
  -- Step 2: Spread `(X_K, A_K, A_K^{⊗ M} ≅ 𝒪(1))` to a finite-type `ℤ`-subalgebra `R ↪ K`.
  obtain ⟨R, _, _, I_R, hR_inj, hR_ft, hIK, hsm_R, A_R, ⟨hA_pull⟩, ⟨hA_pow⟩⟩ :=
    exists_spread_projective_model (m := m + 1) (d := d) I_K A_K M
      ⟨hpow_K ≪≫ eqToIso (twistingSheafOneInvertible_obj I_K).symm⟩
  have _ : IsDomain R := Function.Injective.isDomain (algebraMap R K) hR_inj
  have _ : CharZero R :=
    ⟨fun a b h ↦ Nat.cast_injective
      (by simpa only [map_natCast] using congrArg (algebraMap R K) h)⟩
  have _ : IsNoetherianRing R := Algebra.FiniteType.isNoetherianRing ℤ R
  let X_R : Scheme.{u} := Proj I_R.quotientGrading
  have _ : Smooth (X_R ↘ Spec (.of R)) := SmoothOfRelativeDimension.smooth d (X_R ↘ Spec (.of R))
  have _ : IsLocallyNoetherian X_R := LocallyOfFiniteType.isLocallyNoetherian (X_R ↘ Spec (.of R))
  -- Step 3: Form `L_R = ω_{X_R / R} ⊗ A_R`; its cohomology modules are finitely generated over `R`.
  let L_R : InvertibleSheaf X_R := InvertibleSheaf.tensorProduct (canonicalSheaf R X_R) A_R
  have _ : L_R.obj.IsCoherent :=
    (X_R.isOkaCoherent_iff_forall_isFiniteLocallyFree.mp inferInstance) L_R.obj
      ((InvertibleSheaf.toFiniteLocallyFree X_R).obj L_R).property
  have hfin_R : ∀ j : Fin (m + 2), Module.Finite R (Scheme.Modules.Cohomology L_R.obj j.val) :=
    fun j ↦ moduleFinite_cohomology_of_isClosedImmersion_proj (Pi.basisFun R (Fin (m + 2)))
      (projQuotientToSymProj I_R) L_R.obj j.val
  -- Step 4: Localize `R` at a single nonzero element `f = f_sm * (d! * f_free)` so `S = R_f` is
  -- smooth over `ℤ`, has `d!` invertible, and makes `H^j(X_S, L_S)` free over `S` for all `j`.
  obtain ⟨f_sm, hf_sm, hsm_sm⟩ := exists_ne_zero_smooth_away (R := R)
  obtain ⟨f_free, hf_free, hfree_f⟩ :=
    exists_ne_zero_forall_free_baseChange_away (R := R)
      (fun j : Fin (m + 2) ↦ Scheme.Modules.Cohomology L_R.obj j.val)
  have hdf_ne : (d.factorial : R) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero d)
  let f : R := f_sm * ((d.factorial : R) * f_free)
  have hf_ne : f ≠ 0 := mul_ne_zero hf_sm (mul_ne_zero hdf_ne hf_free)
  let S : Type u := Localization.Away f
  have hf_unit_K : IsUnit (algebraMap R K f) :=
    isUnit_iff_ne_zero.mpr (fun h0 ↦ hf_ne (hR_inj (h0.trans (map_zero _).symm)))
  let _ : Algebra S K := (IsLocalization.Away.lift f hf_unit_K).toAlgebra
  have _ : IsScalarTower R S K :=
    IsScalarTower.of_algebraMap_eq fun r ↦ (IsLocalization.Away.lift_eq f hf_unit_K r).symm
  have _ : Nontrivial S := RingHom.domain_nontrivial (algebraMap S K)
  have _ : Module.Flat R S := IsLocalization.flat S (Submonoid.powers f)
  have hf_unit_S : IsUnit (algebraMap R S f) := IsLocalization.Away.algebraMap_isUnit f
  have hd_unit_S : IsUnit (d.factorial : S) := by
    have hmul : IsUnit (algebraMap R S f_sm *
        (algebraMap R S (d.factorial : R) * algebraMap R S f_free)) := by
      simpa only [f, map_mul] using hf_unit_S
    have h2 : IsUnit (algebraMap R S (d.factorial : R) * algebraMap R S f_free) :=
      isUnit_of_mul_isUnit_right hmul
    simpa only [map_natCast] using isUnit_of_mul_isUnit_left h2
  have hf_free_unit_S : IsUnit (algebraMap R S f_free) := by
    have hmul : IsUnit (algebraMap R S f_sm *
        (algebraMap R S (d.factorial : R) * algebraMap R S f_free)) := by
      simpa only [f, map_mul] using hf_unit_S
    exact isUnit_of_mul_isUnit_right (isUnit_of_mul_isUnit_right hmul)
  have hsm_S_ring : @Algebra.Smooth ℤ _ S _ (Ring.toIntAlgebra S) := by
    let R_sm := Localization.Away f_sm
    let S' := Localization.Away (algebraMap R R_sm ((d.factorial : R) * f_free))
    have _ : Algebra.Smooth R_sm S' :=
      Algebra.Smooth.of_isLocalization_Away (algebraMap R R_sm ((d.factorial : R) * f_free))
    have _ : Algebra.Smooth ℤ S' := Algebra.Smooth.comp ℤ R_sm S'
    have hsm_loc : Algebra.Smooth ℤ S :=
      Algebra.Smooth.of_equiv
        ((IsLocalization.algEquiv (Submonoid.powers f) S' S).restrictScalars ℤ)
    have hEq : (inferInstance : Algebra ℤ S) = Ring.toIntAlgebra S := Subsingleton.elim _ _
    exact hEq ▸ hsm_loc
  -- Step 5: Base change from `R` to `S`; establish freeness of `H^j(X_S, L_S)` for all `j`.
  let I_S := baseChangeHomIdeal I_R S
  let X_S : Scheme.{u} := Proj I_S.quotientGrading
  let g_RS : X_S ⟶ X_R := projBaseChangeMap I_R S
  have H_RS := isPullback_projBaseChangeMap (S := S) I_R
  have hsm_S : SmoothOfRelativeDimension d (X_S ↘ Spec (.of S)) :=
    MorphismProperty.of_isPullback H_RS hsm_R
  have _ : Smooth (X_S ↘ Spec (.of S)) := SmoothOfRelativeDimension.smooth d (X_S ↘ Spec (.of S))
  let A_S : InvertibleSheaf X_S := (InvertibleSheaf.pullback g_RS).obj A_R
  let L_S : InvertibleSheaf X_S := InvertibleSheaf.tensorProduct (canonicalSheaf S X_S) A_S
  have hfree_S : ∀ j : ℕ, Module.Free S (Scheme.Modules.Cohomology L_S.obj j) := fun j ↦ by
    by_cases hj : j < m + 2
    · let R_fr := Localization.Away f_free
      let _ : Algebra R_fr S := (IsLocalization.Away.lift f_free hf_free_unit_S).toAlgebra
      have _ : IsScalarTower R R_fr S :=
        IsScalarTower.of_algebraMap_eq fun r ↦
          (IsLocalization.Away.lift_eq f_free hf_free_unit_S r).symm
      have _ : Module.Free R_fr (R_fr ⊗[R] Scheme.Modules.Cohomology L_R.obj j) :=
        hfree_f ⟨j, hj⟩
      have _ : Module.Free S (S ⊗[R_fr] (R_fr ⊗[R] Scheme.Modules.Cohomology L_R.obj j)) :=
        inferInstance
      let eCanc : S ⊗[R_fr] (R_fr ⊗[R] Scheme.Modules.Cohomology L_R.obj j) ≃ₗ[S]
          S ⊗[R] Scheme.Modules.Cohomology L_R.obj j :=
        TensorProduct.AlgebraTensorModule.cancelBaseChange R R_fr S S _
      have _ : Module.Free S (S ⊗[R] Scheme.Modules.Cohomology L_R.obj j) :=
        Module.Free.of_equiv eCanc
      obtain ⟨eBC⟩ :=
        TauCeti.AlgebraicGeometry.nonempty_linearEquiv_tensor_cohomology_pullback_of_iSup_eq_top
          H_RS L_R.obj (projStandardCover I_R)
          (isAffineOpen_finset_inf_projStandardCover I_R) (projStandardCover_iSup I_R) j
      let eIso : Scheme.Modules.Cohomology ((Scheme.Modules.pullback g_RS).obj L_R.obj) j ≃ₗ[S]
          Scheme.Modules.Cohomology L_S.obj j :=
        Scheme.Modules.cohomologyBaseLinearEquivOfIso S (pullbackCanonicalTensorIso H_RS A_R) j
      exact Module.Free.of_equiv (eBC.trans eIso)
    · let bS := Pi.basisFun S (Fin (m + 2))
      have _ : Subsingleton (Scheme.Modules.Cohomology L_S.obj j) :=
        Scheme.Hom.subsingleton_cohomology_of_card_le_of_isAffineHom_to_projSymmetricAlgebra
          (projQuotientToSymProj I_S) bS bS.span_eq L_S.obj j
          (by simpa using Nat.le_of_not_lt hj)
      exact Module.Free.of_subsingleton S _
  -- Step 6: Pick a finite residue field `k = ResField p Q2` (`p > d`) and a `W₂`-lift `S → A2`.
  obtain ⟨p, hp, Q2, hdp, hQ2_monic, hQ2_irred, hfin_k, hchar_k, ⟨φ⟩⟩ :=
    @exists_w2Ring_lift_of_smooth_int S _ _ hsm_S_ring d hd_unit_S
  have _ : Fact p.Prime := hp
  have _ : Fact (Irreducible (w2ReducePoly p Q2)) := ⟨hQ2_irred⟩
  let A2 : Type u := W2Ring.{u} p Q2
  let k : Type u := ResField.{u} p Q2
  have _ : Finite k := hfin_k
  have _ : CharP k p := hchar_k
  let _ : Algebra S A2 := φ.toAlgebra
  let _ : Algebra A2 k := (w2Reduce.{u} p Q2).toAlgebra
  let _ : Algebra S k := ((w2Reduce.{u} p Q2).comp φ).toAlgebra
  have _ : IsScalarTower S A2 k := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have _ : ExpChar k p := ExpChar.prime hp.out
  have _ : PerfectRing k p := PerfectRing.ofFiniteOfIsReduced p k
  let hW : W2Base p A2 k := w2RingBase p hQ2_monic
  -- Step 7: Base change `X_S` to `X_{A2}` and `X_k`, verify Serre vanishing, and apply
  -- Deligne–Illusie to get `H^q(X_k, g_{Sk}^* L_S) = 0`.
  let I_A2 := baseChangeHomIdeal I_S A2
  let X_A2 : Scheme.{u} := Proj I_A2.quotientGrading
  have H_SA2 := isPullback_projBaseChangeMap (S := A2) I_S
  have hsm_A2 : SmoothOfRelativeDimension d (X_A2 ↘ Spec (.of A2)) :=
    MorphismProperty.of_isPullback H_SA2 hsm_S
  have _ : Smooth (X_A2 ↘ Spec (.of A2)) :=
    SmoothOfRelativeDimension.smooth d (X_A2 ↘ Spec (.of A2))
  let I_k := baseChangeHomIdeal I_A2 k
  let X_k : Scheme.{u} := Proj I_k.quotientGrading
  have H_A2k := isPullback_projBaseChangeMap (S := k) I_A2
  have _ : SmoothOfRelativeDimension d (X_k ↘ Spec (.of k)) :=
    MorphismProperty.of_isPullback H_A2k hsm_A2
  have _ : Smooth (X_k ↘ Spec (.of k)) := SmoothOfRelativeDimension.smooth d (X_k ↘ Spec (.of k))
  have _ : IsLocallyNoetherian X_k := LocallyOfFiniteType.isLocallyNoetherian (X_k ↘ Spec (.of k))
  have hIS_k : baseChangeHomIdeal I_S k = I_k := (baseChangeHomIdeal_baseChangeHomIdeal I_S).symm
  let g_Sk : X_k ⟶ X_S := projBaseChangeMapOfEq I_S I_k hIS_k
  have H_Sk := isPullback_projBaseChangeMapOfEq I_S I_k hIS_k
  let A_k : InvertibleSheaf X_k := (InvertibleSheaf.pullback g_Sk).obj A_S
  have hA_k_pow : Nonempty ((A_k.npow M).obj ≅ (twistingSheafOneInvertible I_k).obj) := by
    have hA_S_pow : Nonempty ((A_S.npow M).obj ≅ (twistingSheafOneInvertible I_S).obj) := by
      rw [← LineBundleClass.mk_eq_mk_iff, InvertibleSheaf.mk_npow,
        ← LineBundleClass.pullback_mk, ← LineBundleClass.pullbackHom_apply, ← map_pow,
        LineBundleClass.pullbackHom_apply, ← InvertibleSheaf.mk_npow,
        LineBundleClass.mk_eq_mk_iff.mpr ⟨hA_pow⟩, LineBundleClass.pullback_mk,
        LineBundleClass.mk_eq_mk_iff]
      exact ⟨projBaseChangeMapPullbackTwistingSheafOne I_R⟩
    obtain ⟨eS_pow⟩ := hA_S_pow
    rw [← LineBundleClass.mk_eq_mk_iff, InvertibleSheaf.mk_npow,
      ← LineBundleClass.pullback_mk, ← LineBundleClass.pullbackHom_apply, ← map_pow,
      LineBundleClass.pullbackHom_apply, ← InvertibleSheaf.mk_npow,
      LineBundleClass.mk_eq_mk_iff.mpr ⟨eS_pow⟩, LineBundleClass.pullback_mk,
      LineBundleClass.mk_eq_mk_iff]
    exact ⟨projBaseChangeMapOfEqPullbackTwistingSheafOne I_S I_k hIS_k⟩
  obtain ⟨eA_k⟩ := hA_k_pow
  have hserre : ∀ a : ℕ, ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ b : ℕ, 0 < b →
      Subsingleton (Scheme.Modules.Cohomology
        (CechDeRham.exteriorPowerObj (X_k.relativeDifferentials k) a ⊗ (A_k.npow n).obj) b) := by
    intro a
    have _ : (CechDeRham.exteriorPowerObj (X_k.relativeDifferentials k) a).IsCoherent :=
      isCoherent_exteriorPower_relativeDifferentials k X_k a
    exact exists_forall_ge_subsingleton_cohomology_of_pow_iso_pullback
      (Pi.basisFun k (Fin (m + 2))) (projQuotientToSymProj I_k)
      (CechDeRham.exteriorPowerObj (X_k.relativeDifferentials k) a) A_k hM
      (eA_k ≪≫ eqToIso (twistingSheafOneInvertible_obj I_k) ≪≫
        (pullbackTwistingSheafIsoProjQuotientToSymProj I_k).symm)
  have hvan_k_raw := DeligneIllusie.kodaira_vanishing_of_w2_lift hW hdp H_A2k A_k hserre q hq
  have hvan_k : Subsingleton (Scheme.Modules.Cohomology
      ((Scheme.Modules.pullback g_Sk).obj L_S.obj) q) := by
    let eT : (Scheme.Modules.pullback g_Sk).obj L_S.obj ≅
        (canonicalSheaf k X_k).obj ⊗ A_k.obj :=
      pullbackCanonicalTensorIso H_Sk A_S ≪≫
        InvertibleSheaf.tensorProductObjIso (canonicalSheaf k X_k) A_k
    let eCoh := ((Scheme.Modules.cohomologyFunctor X_k q).mapIso eT).addCommGroupIsoToAddEquiv
    exact eCoh.toEquiv.subsingleton_congr.mpr hvan_k_raw
  -- Step 8: Transfer vanishing from `X_k` to `X_K` via free-cohomology base change, then along `e`.
  have hIS_K : baseChangeHomIdeal I_S K = I_K :=
    (baseChangeHomIdeal_baseChangeHomIdeal I_R).trans hIK
  let g_SK : X_K ⟶ X_S := projBaseChangeMapOfEq I_S I_K hIS_K
  have H_SK := isPullback_projBaseChangeMapOfEq I_S I_K hIS_K
  have hvan_SK : Subsingleton (Scheme.Modules.Cohomology
      ((Scheme.Modules.pullback g_SK).obj L_S.obj) q) :=
    subsingleton_cohomology_pullback_of_free_of_subsingleton_fiber H_Sk H_SK
      (projStandardCover I_S) (isAffineOpen_finset_inf_projStandardCover I_S)
      (projStandardCover_iSup I_S) L_S.obj
      (fun _ x ↦ flat_stalk_invertible_of_smooth S L_S x.1) hfree_S hvan_k
  have hAK_iso : Nonempty (((InvertibleSheaf.pullback g_SK).obj A_S).obj ≅ A_K.obj) := by
    rw [← LineBundleClass.mk_eq_mk_iff, ← LineBundleClass.pullback_mk,
      ← LineBundleClass.pullback_mk, LineBundleClass.pullback_comp,
      projBaseChangeMapOfEq_comp_projBaseChangeMap (S := S) I_R I_K hIK hIS_K,
      LineBundleClass.pullback_mk, LineBundleClass.mk_eq_mk_iff]
    exact ⟨hA_pull⟩
  obtain ⟨eAK⟩ := hAK_iso
  have hvan_XK : Subsingleton (Scheme.Modules.Cohomology
      ((Scheme.Modules.pullback e.inv).obj
        (InvertibleSheaf.tensorProduct (canonicalSheaf K X) A).obj) q) := by
    have hL_iso : Nonempty
        ((Scheme.Modules.pullback e.inv).obj
            (InvertibleSheaf.tensorProduct (canonicalSheaf K X) A).obj ≅
          (Scheme.Modules.pullback g_SK).obj L_S.obj) := by
      have e1 : (Scheme.Modules.pullback e.inv).obj
            (InvertibleSheaf.tensorProduct (canonicalSheaf K X) A).obj ≅
          (InvertibleSheaf.tensorProduct (canonicalSheaf K X_K) A_K).obj :=
        pullbackCanonicalTensorIso H_e A
      have e2 : (Scheme.Modules.pullback g_SK).obj L_S.obj ≅
          (InvertibleSheaf.tensorProduct (canonicalSheaf K X_K) A_K).obj :=
        pullbackCanonicalTensorIso H_SK A_S ≪≫
          InvertibleSheaf.tensorProductObjIso _ _ ≪≫
          MonoidalCategory.whiskerLeftIso (canonicalSheaf K X_K).obj eAK ≪≫
          (InvertibleSheaf.tensorProductObjIso (canonicalSheaf K X_K) A_K).symm
      exact ⟨e1 ≪≫ e2.symm⟩
    obtain ⟨eL⟩ := hL_iso
    let eCoh := ((Scheme.Modules.cohomologyFunctor X_K q).mapIso eL).addCommGroupIsoToAddEquiv
    exact eCoh.toEquiv.subsingleton_congr.mpr hvan_SK
  -- Transfer along `e.inv : X_K ⟶ X` via flat base change over `K`.
  let U_X : ULift.{u} (Fin (m + 2)) → X.Opens := fun j ↦ e.hom ⁻¹ᵁ projStandardCover I_K j
  have hU_X_cov : ⨆ j, U_X j = ⊤ := by
    dsimp only [U_X]
    rw [← Scheme.Hom.preimage_iSup, projStandardCover_iSup, Scheme.Hom.preimage_top]
  have hU_X_aff : ∀ s : Finset (ULift.{u} (Fin (m + 2))), s.Nonempty → IsAffineOpen (s.inf U_X) :=
    e.hom.isAffineOpen_finset_inf_preimage (isAffineOpen_finset_inf_projStandardCover I_K)
  obtain ⟨eFlat⟩ :=
    TauCeti.AlgebraicGeometry.nonempty_linearEquiv_tensor_cohomology_pullback_of_iSup_eq_top
      H_e (InvertibleSheaf.tensorProduct (canonicalSheaf K X) A).obj U_X hU_X_aff hU_X_cov q
  exact ((TensorProduct.lid K _).symm.trans eFlat).toEquiv.subsingleton_congr.mpr hvan_XK

end CharZeroKodaira

/-! ### 4. Connected-Component Reduction to General Smooth Proper Schemes -/

section ConnectedComponentReduction

private lemma subsingleton_module_sections_of_eq_bot {Y : Scheme.{u}} (N : Y.Modules)
    {W : Y.Opens} (hW : W = ⊥) : Subsingleton Γ(N, W) := by
  subst hW
  have _ : IsEmpty (⊥ : Y.Opens).toScheme := inferInstanceAs (IsEmpty (∅ : Set Y))
  have hsub : Subsingleton Γ(Y, ⊥) :=
    (⊥ : Y.Opens).topIso.commRingCatIsoToRingEquiv.symm.injective.subsingleton
  refine ⟨fun x y ↦ ?_⟩
  have h0 : ∀ z : Γ(N, ⊥), z = 0 := fun z ↦ by
    have h10 : (1 : Γ(Y, ⊥)) = 0 := hsub.elim 1 0
    calc
      z = (1 : Γ(Y, ⊥)) • z := (one_smul _ z).symm
      _ = (0 : Γ(Y, ⊥)) • z := congrArg (· • z) h10
      _ = 0 := zero_smul _ z
  rw [h0 x, h0 y]

/-- Every connected smooth scheme over a field `K` is smooth of some constant relative
dimension `d : ℕ`. -/
theorem exists_smoothOfRelativeDimension_of_connected (K : Type u) [Field K]
    (Y : Scheme.{u}) [Y.Over (Spec (.of K))] [Smooth (Y ↘ Spec (.of K))] [ConnectedSpace Y] :
    ∃ d : ℕ, SmoothOfRelativeDimension d (Y ↘ Spec (.of K)) := by
  have _ : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian (Y ↘ Spec (.of K))
  have _ : IsNoetherianRing (CommRingCat.of K) := inferInstanceAs (IsNoetherianRing K)
  have _ : IsRegularRing (CommRingCat.of K) := inferInstanceAs (IsRegularRing K)
  have _ (y : Y) : IsRegularLocalRing (Y.presheaf.stalk y) :=
    TauCeti.AlgebraicGeometry.isRegularLocalRing_stalk_of_smooth (Y ↘ Spec (.of K)) y
  have _ : IsIntegral Y :=
    TauCeti.AlgebraicGeometry.isIntegral_of_connected_of_isRegularLocalRing_stalk Y
  have _ : JacobsonSpace Y := LocallyOfFiniteType.jacobsonSpace (Y ↘ Spec (.of K))
  obtain ⟨y₀, -, hy₀⟩ := nonempty_inter_closedPoints
    (Set.univ_nonempty : (Set.univ : Set Y).Nonempty) isOpen_univ.isLocallyClosed
  have hbot : ringKrullDim (Y.presheaf.stalk y₀) ≠ ⊥ := ringKrullDim_ne_bot
  have htop : ringKrullDim (Y.presheaf.stalk y₀) ≠ ⊤ := ringKrullDim_ne_top
  cases hr : ringKrullDim (Y.presheaf.stalk y₀) with
  | bot => exact absurd hr hbot
  | coe a =>
    cases a with
    | top => exact absurd hr htop
    | coe d =>
      have hdim : topologicalKrullDim Y = d :=
        (TauCeti.AlgebraicGeometry.ringKrullDim_stalk_eq_topologicalKrullDim_of_isClosed
          (Y ↘ Spec (.of K)) hy₀).symm.trans hr
      exact ⟨d, TauCeti.AlgebraicGeometry.smoothOfRelativeDimension_of_topologicalKrullDim_eq
        (Y ↘ Spec (.of K)) hdim⟩

/-- Cohomology vanishing on a Noetherian scheme `X / Spec K` can be checked separately on each
connected component `X.connectedComponentsOpen c`. -/
theorem subsingleton_cohomology_of_connectedComponents (K : Type u) [Field K]
    (X : Scheme.{u}) [X.Over (Spec (.of K))] [IsNoetherian X]
    (M : X.Modules) (q : ℕ)
    (h : ∀ c : ConnectedComponents X,
      Subsingleton (Scheme.Modules.Cohomology
        ((Scheme.Modules.pullback (X.connectedComponentsOpen c).ι).obj M) q)) :
    Subsingleton (Scheme.Modules.Cohomology M q) := by
  have _ : Limits.HasFiniteBiproducts X.Modules := Abelian.hasFiniteBiproducts
  let n : ℕ := Nat.card (ConnectedComponents X)
  let e : Fin n ≃ ConnectedComponents X := (Finite.equivFin (ConnectedComponents X)).symm
  let U : Fin n → X.Opens := fun i ↦ X.connectedComponentsOpen (e i)
  have hU_iSup : ⨆ i : Fin n, U i = ⊤ := by
    dsimp only [U]
    rw [e.surjective.iSup_comp X.connectedComponentsOpen, X.iSup_connectedComponentsOpen]
  let F : Fin n → X.Modules := fun i ↦
    (Scheme.Modules.pushforward (U i).ι).obj ((Scheme.Modules.restrictFunctor (U i).ι).obj M)
  let ψ : M ⟶ Limits.piObj F :=
    Limits.Pi.lift fun i ↦ (Scheme.Modules.restrictAdjunction (U i).ι).unit.app M
  have hψ_iso : IsIso ψ := by
    refine (Scheme.Modules.isIso_iff_of_isOpenCover
      (TopologicalSpace.IsOpenCover.mk hU_iSup) ψ).mpr fun i₀ ↦ ?_
    refine (NatIso.isIso_map_iff (Scheme.Modules.restrictFunctorIsoPullback (U i₀).ι) ψ).mp ?_
    refine Scheme.Modules.isIso_restrictFunctor_map_of_isIso_app ψ (U i₀) fun V hV ↦ ?_
    have hπ_bij : Function.Bijective ((Limits.Pi.π F i₀).app V) := by
      refine Scheme.Modules.bijective_app_π_of_subsingleton F i₀ V fun i hi ↦ ?_
      have hempty : (U i).ι ⁻¹ᵁ V = ⊥ := by
        refine TopologicalSpace.Opens.ext (Set.eq_empty_iff_forall_notMem.mpr fun y hyV ↦ ?_)
        have hyUi : (U i).ι y ∈ U i := by
          have hrange : (U i).ι y ∈ (U i).ι.opensRange := ⟨y, rfl⟩
          rwa [(U i).opensRange_ι] at hrange
        have hdisj := X.disjoint_connectedComponentsOpen (e.injective.ne hi)
        have hmem : (U i).ι y ∈ U i ⊓ U i₀ := ⟨hyUi, hV hyV⟩
        rw [hdisj.eq_bot] at hmem
        exact hmem
      exact subsingleton_module_sections_of_eq_bot
        ((Scheme.Modules.restrictFunctor (U i).ι).obj M) hempty
    have _ : IsIso ((Limits.Pi.π F i₀).app V) :=
      (ConcreteCategory.isIso_iff_bijective _).mpr hπ_bij
    have hcomp : ψ.app V ≫ (Limits.Pi.π F i₀).app V =
        ((Scheme.Modules.restrictAdjunction (U i₀).ι).unit.app M).app V := by
      rw [← Scheme.Modules.Hom.comp_app]
      dsimp only [ψ]
      rw [Limits.Pi.lift_comp_π]
    have _ : IsIso (((Scheme.Modules.restrictAdjunction (U i₀).ι).unit.app M).app V) :=
      Scheme.Modules.isIso_restrictAdjunction_unit_app_app (U i₀) M hV
    have _ : IsIso (ψ.app V ≫ (Limits.Pi.π F i₀).app V) := hcomp ▸ inferInstance
    exact IsIso.of_isIso_comp_right (ψ.app V) ((Limits.Pi.π F i₀).app V)
  let eProd : M ≅ Limits.biproduct F := asIso ψ ≪≫ (Limits.biproduct.isoProduct F).symm
  let e1 := Scheme.Modules.cohomologyBaseLinearEquivOfIso K eProd q
  let e2 := Scheme.Modules.cohomologyBiproductLinearEquiv K F q
  have _ (i : Fin n) : Subsingleton (Scheme.Modules.Cohomology (F i) q) := by
    have _ : (U i).ι.IsOver (Spec (.of K)) := ⟨(U i).ι_comp_over (Spec (.of K))⟩
    let ePush := (U i).ι.cohomologyPushforwardBaseLinearEquiv K
      ((Scheme.Modules.restrictFunctor (U i).ι).obj M) q
    let eRes := Scheme.Modules.cohomologyBaseLinearEquivOfIso K
      ((Scheme.Modules.restrictFunctorIsoPullback (U i).ι).app M) q
    exact (ePush.trans eRes).toEquiv.subsingleton_congr.mpr (h (e i))
  exact (e1.trans e2).toEquiv.subsingleton_congr.mpr inferInstance

/-- **Kodaira Vanishing Theorem for smooth proper schemes in characteristic zero**: over a field
`K` of characteristic zero, every smooth proper scheme `X / Spec K` satisfies Kodaira canonical
vanishing with respect to `canonicalClass K X`. -/
theorem kodaira_vanishing_of_smooth_proper (K : Type u) [Field K] [CharZero K]
    (X : Scheme.{u}) [X.Over (Spec (.of K))] [Smooth (X ↘ Spec (.of K))]
    [IsProper (X ↘ Spec (.of K))] :
    Scheme.SatisfiesKodairaVanishing X (canonicalClass K X) := by
  rw [Scheme.satisfiesKodairaVanishing_iff]
  intro L hL q hq
  have _ : IsNoetherian (Spec (.of K)) := inferInstance
  have _ : IsNoetherian X := TauCeti.AlgebraicGeometry.isNoetherian_of_finiteType (X ↘ Spec (.of K))
  refine subsingleton_cohomology_of_connectedComponents K X L.obj q fun c ↦ ?_
  let U : X.Opens := X.connectedComponentsOpen c
  let Y : Scheme.{u} := U
  let j : Y ⟶ X := U.ι
  have _ : j.IsOver (Spec (.of K)) := ⟨U.ι_comp_over (Spec (.of K))⟩
  have _ : Smooth (Y ↘ Spec (.of K)) := smooth_of_isOpenImmersion K j
  have _ : IsProper (Y ↘ Spec (.of K)) := by
    change IsProper (j ≫ (X ↘ Spec (.of K)))
    infer_instance
  obtain ⟨d, hsm_d⟩ := exists_smoothOfRelativeDimension_of_connected K Y
  have hamp_Y :
      ((canonicalClass K Y)⁻¹ * LineBundleClass.pullback j (LineBundleClass.mk L)).IsAmple := by
    have h1 := LineBundleClass.IsAmple.pullback_of_isClosedImmersion j hL
    rw [← LineBundleClass.pullbackHom_apply, map_mul, map_inv,
      LineBundleClass.pullbackHom_apply, LineBundleClass.pullbackHom_apply,
      pullback_canonicalClass_of_isOpenImmersion K j] at h1
    exact h1
  obtain ⟨A, hA_mk⟩ := LineBundleClass.mk_surjective
    ((canonicalClass K Y)⁻¹ * LineBundleClass.pullback j (LineBundleClass.mk L))
  have hA_amp : A.IsAmple := InvertibleSheaf.isAmple_iff.mpr (hA_mk.symm ▸ hamp_Y)
  have hvan_A := kodaira_vanishing_of_smoothOfRelativeDimension K Y (d := d) A hA_amp hq
  have hmk_eq : LineBundleClass.mk ((InvertibleSheaf.pullback j).obj L) =
      LineBundleClass.mk (InvertibleSheaf.tensorProduct (canonicalSheaf K Y) A) := by
    rw [LineBundleClass.mk_tensorProduct, mk_canonicalSheaf, hA_mk,
      mul_inv_cancel_left, LineBundleClass.pullback_mk]
  obtain ⟨eL⟩ := LineBundleClass.mk_eq_mk_iff.mp hmk_eq
  let eIso : (Scheme.Modules.pullback j).obj L.obj ≅
      (InvertibleSheaf.tensorProduct (canonicalSheaf K Y) A).obj :=
    (eqToIso (InvertibleSheaf.pullback_obj_obj j L)).symm ≪≫ eL
  exact ((Scheme.Modules.cohomologyFunctor Y q).mapIso
    eIso).addCommGroupIsoToAddEquiv.toEquiv.subsingleton_congr.mpr hvan_A

end ConnectedComponentReduction

end AlgebraicGeometry.NoriConnectivityLefschetz
