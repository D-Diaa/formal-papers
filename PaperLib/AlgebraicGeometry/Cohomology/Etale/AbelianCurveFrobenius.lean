/-
Copyright (c) 2026 Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.AlgebraicGeometry.Cohomology.Etale.AbelianCurveDescent
public import PaperLib.AlgebraicGeometry.Cohomology.Etale.CurveFrobeniusTrace
public import TauCeti.AlgebraicGeometry.Frobenius.FiniteField

import all PaperLib.NumberTheory.GaloisRepresentation.ModularNewform.CastelnuovoCorrespondence
import all PaperLib.NumberTheory.GaloisRepresentation.ModularNewform.CorrSpanFunctoriality
import PaperLib.AlgebraicGeometry.Curves.FiniteMorphism
import PaperLib.AlgebraicGeometry.Divisor.Pullback.Cartier
import PaperLib.AlgebraicGeometry.WeilDivisor.RamifiedPullback
import TauCeti.AlgebraicGeometry.CartierDivisor.WeilComparison
import TauCeti.AlgebraicGeometry.Curves.Smooth
import TauCeti.AlgebraicGeometry.Geometrically.FunctionField
import TauCeti.AlgebraicGeometry.WeilDivisor.Scheme.PicZero
import TauCeti.FieldTheory.FunctionField.Divisor.Equiv
import TauCeti.FieldTheory.FunctionField.Place.Extension.Equiv

/-!
# Geometric `q`-Power Frobenius Pullback and Weight-`1` Purity for Curves

This module connects scheme-level `q`-power Frobenius endomorphisms over finite fields to the
Weil–Roquette correspondence theorem in `CurveFrobeniusTrace` under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):

* **Geometric `q`-power Frobenius formulas**: proves that `qPowerFrobenius` raises every line-bundle
  class to its `q`-th power (`pullback_qPowerFrobenius_lineBundleClass`) and that the `m`-th power
  of base-changed `q`-Frobenius equals `q^m`-Frobenius (`baseChange_qPowerFrobenius_pow_eq`).
* **Curve Frobenius weight-`1` purity**: identifies the pullback of geometric `q'`-power Frobenius
  on `Pic⁰(C_Ω)` with the Frobenius correspondence `frobCorrQ` and proves weight-`+1` purity
  (`‖z‖ = (q')^{1/2}`) on `V_ℓ(Pic(C_Ω))` for every smooth proper geometrically integral curve
  `C / k'` and every algebraically closed algebraic extension `Ω / k'`
  (`curve_frobenius_isEndPureOfWeight_one`).

## References
* A. Weil, *Variétés abéliennes et courbes algébriques*, Hermann, Paris (1948).
* D. Mumford, *Abelian Varieties*, Oxford Univ. Press (1970), §21.
* J. S. Milne, *Abelian Varieties*, *Arithmetic Geometry*, Springer (1986), Ch. V, §19.
-/

public section
noncomputable section

open CategoryTheory Limits AlgebraicGeometry Polynomial Opposite
open TauCeti TauCeti.AlgebraicGeometry PaperLib
open PaperLib.GaloisRepresentation.ModularNewform.CastelnuovoCorrespondence
open PaperLib.GaloisRepresentation.ModularNewform.CorrSpanFunctoriality
open PaperLib.GaloisRepresentation.ModularNewform.RoquetteRosatiPositivity
open PaperLib.NumberTheory.EulerSystems.Kato.EtaleJacobianComparison
open scoped BigOperators TensorProduct nonZeroDivisors
open scoped PaperLib.AlgebraicGeometry.Curves

namespace PaperLib.AlgebraicGeometry.Cohomology.Etale

universe u

section SchemeFrobeniusAndCurves

private lemma isDominant_of_surj {X Y : Scheme.{u}} (f : X ⟶ Y) (h : Function.Surjective f) :
    IsDominant f := ⟨h.denseRange⟩

private lemma functionFieldMap_congr {X Y : Scheme.{u}} [IrreducibleSpace X] [IrreducibleSpace Y]
    {f g : X ⟶ Y} [IsDominant f] [IsDominant g] (h : f = g) :
    f.functionFieldMap = g.functionFieldMap := by subst h; rfl

private lemma appLE_germToFF {X Y : Scheme.{u}} [IrreducibleSpace X] [IrreducibleSpace Y]
    (f : X ⟶ Y) [IsDominant f] (U : Y.Opens) (V : X.Opens) [Nonempty U] [Nonempty V]
    (h : V ≤ f ⁻¹ᵁ U) (s : Γ(Y, U)) :
    f.functionFieldMap (Y.germToFunctionField U s) = X.germToFunctionField V (f.appLE U V h s) := by
  have h1 := congrArg (fun g : Γ(Y, U) ⟶ X.functionField ↦ g s)
    (f.germToFunctionField_functionFieldMap U)
  simp only [CommRingCat.comp_apply] at h1; rw [h1]
  exact (congrArg (fun g : Γ(X, f ⁻¹ᵁ U) ⟶ X.functionField ↦ g (f.app U s))
    (X.presheaf.germ_res (homOfLE h) (genericPoint X) _)).symm

private lemma functionFieldMap_qPowerFrobenius {k' : Type u} [Field k']
    {X : Scheme.{u}} [X.Over (Spec (.of k'))] [IsIntegral X]
    (p b : ℕ) [Fact p.Prime] [CharP k' p] (hb : Nat.card k' = p ^ b) (z : X.functionField) :
    let Frob := Scheme.qPowerFrobenius k' (X ↘ Spec (.of k')) b hb
    have _ : IsDominant Frob := isDominant_of_surj Frob fun x ↦ ⟨x, by
      dsimp only [Frob]; rw [Scheme.qPowerFrobenius_eq_iterated]
      exact Scheme.iterateFrobenius_apply _ b x⟩
    Frob.functionFieldMap z = z ^ (p ^ b) := by
  intro Frob _
  have hC0 : (p : Γ(X, ⊤)) = 0 :=
    Scheme.natCast_eq_zero_of_hom (X ↘ Spec (.of k')) (Scheme.natCast_spec_eq_zero (.of k'))
  have happ_eq : ∀ {U : X.Opens} {g₁ g₂ : X ⟶ X} (h₁ : U ≤ g₁ ⁻¹ᵁ U) (h₂ : U ≤ g₂ ⁻¹ᵁ U),
      g₁ = g₂ → g₁.appLE U U h₁ = g₂.appLE U U h₂ := by rintro _ _ _ _ _ rfl; rfl
  have hiter_app : ∀ (n : ℕ) (U : X.Opens) (s : Γ(X, U)),
      (X.iterateFrobenius p hC0 n).appLE U U (fun x hx ↦ by
        change X.iterateFrobenius p hC0 n x ∈ U; rwa [Scheme.iterateFrobenius_apply]) s =
      s ^ (p ^ n) := fun n U s ↦ by
    induction n generalizing s with
    | zero =>
      have hid : Scheme.Hom.appLE (𝟙 X) U U (fun _ hx ↦ hx) = 𝟙 Γ(X, U) := by
        simp only [Scheme.Hom.appLE, Scheme.Hom.id_app]
        exact X.presheaf.map_id (op U)
      rw [happ_eq _ (fun _ hx ↦ hx) (Scheme.iterateFrobenius_zero hC0), hid, pow_zero, pow_one]; rfl
    | succ r ih =>
      have hsub1 : U ≤ (X.iterateFrobenius p hC0 r) ⁻¹ᵁ U := fun x hx ↦ by
        change X.iterateFrobenius p hC0 r x ∈ U; rwa [Scheme.iterateFrobenius_apply]
      have hsub2 : U ≤ (X.frobenius p hC0) ⁻¹ᵁ U := fun x hx ↦ by
        change X.frobenius p hC0 x ∈ U; rwa [Scheme.frobenius_apply]
      have hsub12 : U ≤ (X.iterateFrobenius p hC0 r ≫ X.frobenius p hC0) ⁻¹ᵁ U :=
        fun x hx ↦ hsub2 (hsub1 hx)
      have happ := congrArg (fun g : Γ(X, U) ⟶ Γ(X, U) ↦ g s)
        (Scheme.Hom.appLE_comp_appLE (X.iterateFrobenius p hC0 r) (X.frobenius p hC0)
          U U U hsub2 hsub1)
      change (X.iterateFrobenius p hC0 r).appLE U U hsub1 ((X.frobenius p hC0).appLE U U hsub2 s) =
        (X.iterateFrobenius p hC0 r ≫ X.frobenius p hC0).appLE U U hsub12 s at happ
      rw [happ_eq _ hsub12 (Scheme.iterateFrobenius_succ hC0 r), ← happ,
        Scheme.frobenius_appLE_apply, ih, ← pow_mul, ← pow_succ',
        show (homOfLE _ : U ⟶ U) = 𝟙 U from rfl, op_id, X.presheaf.map_id]; rfl
  obtain ⟨U, _, _, _, _, _, -⟩ := exists_affineOpen_isFractionRing (k := k') (X := X)
  have hsub : U ≤ Frob ⁻¹ᵁ U := fun x hx ↦ by
    change Frob x ∈ U; dsimp only [Frob]
    rw [Scheme.qPowerFrobenius_eq_iterated, Scheme.iterateFrobenius_apply]; exact hx
  have hgen (s : Γ(X, U)) : Frob.functionFieldMap (algebraMap Γ(X, U) X.functionField s) =
      (algebraMap Γ(X, U) X.functionField s) ^ (p ^ b) := by
    change Frob.functionFieldMap (X.germToFunctionField U s) = (X.germToFunctionField U s) ^ (p ^ b)
    have hFapp : Frob.appLE U U hsub s = s ^ (p ^ b) := by
      rw [happ_eq hsub (fun x hx ↦ by
          change X.iterateFrobenius p hC0 b x ∈ U; rwa [Scheme.iterateFrobenius_apply])
        (Scheme.qPowerFrobenius_eq_iterated ..)]
      exact hiter_app b U s
    rw [appLE_germToFF Frob U U hsub s, hFapp, map_pow]
  obtain ⟨⟨a, d⟩, hd⟩ := IsLocalization.surj (nonZeroDivisors Γ(X, U)) z
  have hd_ne : algebraMap Γ(X, U) X.functionField d.1 ≠ 0 := fun h0 ↦ (nonZeroDivisors.ne_zero d.2)
    ((IsFractionRing.injective Γ(X, U) X.functionField) (h0.trans (map_zero _).symm))
  have hmap := congrArg Frob.functionFieldMap hd; rw [map_mul, hgen, hgen] at hmap
  exact mul_right_cancel₀ (pow_ne_zero _ hd_ne) (by rw [hmap, ← mul_pow, hd])

/-- **Line-bundle pullback under the `q'`-power Frobenius**: on any integral scheme `X` over a
finite field `k'` (`Nat.card k' = p ^ b`), pulling back any line-bundle class along
`Scheme.qPowerFrobenius` raises it to the `(Nat.card k')`-th power. -/
theorem pullback_qPowerFrobenius_lineBundleClass {k' : Type u} [Field k']
    (X : Scheme.{u}) [X.Over (Spec (.of k'))] [IsIntegral X]
    (p b : ℕ) [Fact p.Prime] [CharP k' p] (hb : Nat.card k' = p ^ b) (M : LineBundleClass X) :
    LineBundleClass.pullback (Scheme.qPowerFrobenius k' (X ↘ Spec (.of k')) b hb) M =
      M ^ (Nat.card k') := by
  let Frob : X ⟶ X := Scheme.qPowerFrobenius k' (X ↘ Spec (.of k')) b hb
  have hFrob_apply (x : X) : Frob x = x := by
    dsimp only [Frob]; rw [Scheme.qPowerFrobenius_eq_iterated]
    exact Scheme.iterateFrobenius_apply _ b x
  have _ : IsDominant Frob := isDominant_of_surj Frob fun x ↦ ⟨x, hFrob_apply x⟩
  obtain ⟨D, rfl⟩ := Scheme.CartierDivisor.toLineBundleClass_surjective M
  have hD_pb : (p ^ b) • D = Scheme.CartierDivisor.pullback Frob D := by
    rw [Scheme.CartierDivisor.eq_pullback_iff]; intro U hne g hD
    have hpre : Frob ⁻¹ᵁ U = U := by ext x; change Frob x ∈ U ↔ x ∈ U; rw [hFrob_apply]
    rw [show Units.map Frob.functionFieldMap.hom.toMonoidHom (Additive.toMul g) =
      (Additive.toMul g) ^ (p ^ b) from Units.ext (functionFieldMap_qPowerFrobenius p b hb _)]
    have hstep : ∀ (V : X.Opens) [Nonempty V], V = U → ((p ^ b) • D) |_ V =
        Scheme.rationalUnitClass X V (Additive.ofMul ((Additive.toMul g) ^ (p ^ b))) := by
      rintro V _ rfl
      change ((Scheme.cartierDivisorSheaf X).obj.map (homOfLE le_top).op).hom ((p ^ b) • D) = _
      rw [map_nsmul]; change (p ^ b) • (D |_ V) = _; rw [hD, ← map_nsmul]; congr 1
    exact hstep (Frob ⁻¹ᵁ U) hpre
  rw [hb, Scheme.CartierDivisor.toLineBundleClass_pullback Frob D, ← hD_pb,
    ← toMul_ofMul ((p ^ b) • D).toLineBundleClass,
    ← Scheme.CartierDivisor.toLineBundleClassHom_apply, map_nsmul, toMul_nsmul,
    Scheme.CartierDivisor.toLineBundleClassHom_apply, toMul_ofMul]

/-- Over a finite extension `k' / k` with `[k' : k] = m`, the `m`-th power of the base-changed
`q`-power Frobenius of a `k`-scheme equals the `q'`-power Frobenius of its base change `X_{k'}`. -/
theorem baseChange_qPowerFrobenius_pow_eq {k k' : Type u} [Field k] [Finite k] [Field k']
    [Finite k'] [Algebra k k'] (X : Scheme.{u}) [X.Over (Spec (.of k))]
    (p a m : ℕ) [Fact p.Prime] [CharP k p] [CharP k' p]
    (ha : Nat.card k = p ^ a) (hm : Module.finrank k k' = m) :
    let s : Spec (.of k') ⟶ Spec (.of k) := Spec.map (CommRingCat.ofHom (algebraMap k k'))
    let X' : Scheme.{u} := pullback (X ↘ Spec (.of k)) s
    have hcard' : Nat.card k' = p ^ (a * m) := by
      let _ := Fintype.ofFinite k; let _ := Fintype.ofFinite k'
      rw [Nat.card_eq_fintype_card, ← hm, Module.card_eq_pow_finrank (K := k) (V := k'),
        ← Nat.card_eq_fintype_card, ha, ← pow_mul]
    let FrobX : X ⟶ X := Scheme.qPowerFrobenius k (X ↘ Spec (.of k)) a ha
    let FrobX_bc : X' ⟶ X' := pullback.map (X ↘ Spec (.of k)) s (X ↘ Spec (.of k)) s
      FrobX (𝟙 (Spec (.of k'))) (𝟙 (Spec (.of k))) (by simp [FrobX]) (by simp)
    (End.of FrobX_bc ^ m : End X').asHom =
      Scheme.qPowerFrobenius k' (pullback.snd (X ↘ Spec (.of k)) s) (a * m) hcard' := by
  intro s X' hcard' FrobX FrobX_bc
  have hX0 : (p : Γ(X, ⊤)) = 0 :=
    Scheme.natCast_eq_zero_of_hom (X ↘ Spec (.of k)) (Scheme.natCast_spec_eq_zero (.of k))
  have hX'0 : (p : Γ(X', ⊤)) = 0 :=
    Scheme.natCast_eq_zero_of_hom (pullback.snd (X ↘ Spec (.of k)) s)
      (Scheme.natCast_spec_eq_zero (.of k'))
  have hpow_fst (n : ℕ) :
      ((End.of FrobX_bc ^ n : End X').asHom ≫ pullback.fst (X ↘ Spec (.of k)) s) =
        pullback.fst (X ↘ Spec (.of k)) s ≫ X.iterateFrobenius p hX0 (a * n) := by
    induction n with
    | zero => simp [End.one_asHom]
    | succ r ih =>
      rw [pow_succ, End.mul_asHom, Category.assoc, ih, ← Category.assoc, pullback.lift_fst,
        Category.assoc]
      dsimp only [FrobX]
      rw [Scheme.qPowerFrobenius_eq_iterated, ← Scheme.iterateFrobenius_add, Nat.mul_succ, add_comm]
  have hpow_snd (n : ℕ) :
      ((End.of FrobX_bc ^ n : End X').asHom ≫ pullback.snd (X ↘ Spec (.of k)) s) =
        pullback.snd (X ↘ Spec (.of k)) s := by
    induction n with
    | zero => simp [End.one_asHom]
    | succ r ih => rw [pow_succ, End.mul_asHom, Category.assoc, ih]; simp [FrobX_bc]
  apply pullback.hom_ext
  · rw [hpow_fst m, Scheme.qPowerFrobenius_eq_iterated]
    exact (Scheme.iterateFrobenius_naturality hX'0 hX0 (pullback.fst _ s) (a * m)).symm
  · rw [hpow_snd m, Scheme.qPowerFrobenius_over]

private def geomFunctionFieldEquivCurve {k' : Type u} [Field k'] [Finite k']
    (C : Scheme.{u}) [C.Over (Spec (.of k'))] [IsProper (C ↘ Spec (.of k'))]
    [SmoothOfRelativeDimension 1 (C ↘ Spec (.of k'))] [GeometricallyIntegral (C ↘ Spec (.of k'))] :
    let Ω := AlgebraicClosure k'; let s := Spec.map (CommRingCat.ofHom (algebraMap k' Ω))
    let CΩ : Scheme.{u} := pullback (C ↘ Spec (.of k')) s
    let _ : CΩ.Over (Spec (.of Ω)) := ⟨pullback.snd _ _⟩
    let _ : IsIntegral C := GeometricallyIntegral.isIntegral_of_subsingleton (C ↘ Spec (.of k'))
    let _ : IsIntegral CΩ :=
      pullback_of_geometrically GeometricallyIntegral.geometrically_isIntegral Ω s
    let _ : Smooth (C ↘ Spec (.of k')) := SmoothOfRelativeDimension.smooth 1 (C ↘ Spec (.of k'))
    let _ : C.IsCurveOver k' := Scheme.IsCurveOver.of_smooth k' C
    let hF : IsFunctionField k' C.functionField := Scheme.IsCurveOver.isFunctionField (k := k')
    let hex : IsIntegrallyClosedIn k' C.functionField :=
      isIntegrallyClosedIn_functionField_of_geometricallyIntegral
    GeomFunctionField k' C.functionField hF hex ≃ₐ[Ω] CΩ.functionField := by
  intro Ω s CΩ _ _ _ _ _ hF hex
  let _ := Algebra.TensorProduct.rightAlgebra (R := k') (A := C.functionField) (B := Ω)
  let j := RingEquiv.ofBijective (algebraMap (C.functionField ⊗[k'] Ω)
    (GeomFunctionField k' C.functionField hF hex))
    (algebraMap_tensor_geomFunctionField_bijective hF hex)
  let eJ : (C.functionField ⊗[k'] Ω) ≃ₐ[Ω] GeomFunctionField k' C.functionField hF hex :=
    { j with commutes' := fun _ ↦ rfl }
  exact eJ.symm.trans (tensorToBaseChangeFunctionField k' Ω C)

private lemma geomFunctionFieldEquivCurve_frob {k' : Type u} [Field k'] [Finite k']
    (C : Scheme.{u}) [C.Over (Spec (.of k'))] [IsProper (C ↘ Spec (.of k'))]
    [SmoothOfRelativeDimension 1 (C ↘ Spec (.of k'))] [GeometricallyIntegral (C ↘ Spec (.of k'))]
    (p b : ℕ) [Fact p.Prime] [CharP k' p] (hb : Nat.card k' = p ^ b) :
    let Ω := AlgebraicClosure k'; let s := Spec.map (CommRingCat.ofHom (algebraMap k' Ω))
    let CΩ : Scheme.{u} := pullback (C ↘ Spec (.of k')) s
    let _ : CΩ.Over (Spec (.of Ω)) := ⟨pullback.snd _ _⟩
    let _ : IsIntegral C := GeometricallyIntegral.isIntegral_of_subsingleton (C ↘ Spec (.of k'))
    let _ : IsIntegral CΩ :=
      pullback_of_geometrically GeometricallyIntegral.geometrically_isIntegral Ω s
    let _ : Smooth (C ↘ Spec (.of k')) := SmoothOfRelativeDimension.smooth 1 (C ↘ Spec (.of k'))
    let _ : C.IsCurveOver k' := Scheme.IsCurveOver.of_smooth k' C
    let hF : IsFunctionField k' C.functionField := Scheme.IsCurveOver.isFunctionField (k := k')
    let hex : IsIntegrallyClosedIn k' C.functionField :=
      isIntegrallyClosedIn_functionField_of_geometricallyIntegral
    let FrobC : C ⟶ C := Scheme.qPowerFrobenius k' (C ↘ Spec (.of k')) b hb
    let FrobΩ : CΩ ⟶ CΩ := pullback.map (C ↘ Spec (.of k')) s (C ↘ Spec (.of k')) s
      FrobC (𝟙 (Spec (.of Ω))) (𝟙 (Spec (.of k'))) (by simp [FrobC]) (by simp)
    have _ : FrobΩ.IsOver (Spec (.of Ω)) := ⟨pullback.lift_snd _ _ _⟩
    have _ : IsDominant FrobΩ := by
      have _ : Surjective FrobC := ⟨fun x ↦ ⟨x, by
        dsimp only [FrobC]; rw [Scheme.qPowerFrobenius_eq_iterated]
        exact Scheme.iterateFrobenius_apply _ b x⟩⟩
      have houter : IsPullback (pullback.fst (C ↘ Spec (.of k')) s)
          (FrobΩ ≫ pullback.snd (C ↘ Spec (.of k')) s) (FrobC ≫ (C ↘ Spec (.of k'))) s := by
        rw [show FrobΩ ≫ pullback.snd (C ↘ Spec (.of k')) s = pullback.snd _ s by simp [FrobΩ],
          Scheme.qPowerFrobenius_over]; exact IsPullback.of_hasPullback _ _
      exact isDominant_of_surj FrobΩ (MorphismProperty.of_isPullback (P := @Surjective)
        (houter.of_bot (pullback.lift_fst _ _ _).symm (IsPullback.of_hasPullback _ _))
        inferInstance).surj
    ∀ z : GeomFunctionField k' C.functionField hF hex,
      FrobΩ.functionFieldAlgHom Ω (geomFunctionFieldEquivCurve C z) =
        geomFunctionFieldEquivCurve C (geomRelFrobAlgHomQ hF hex p b hb z) := by
  intro Ω s CΩ _ _ _ _ _ hF hex FrobC FrobΩ _ _ z
  have _ : Surjective s := ⟨fun _ ↦ ⟨IsLocalRing.closedPoint Ω, Subsingleton.elim _ _⟩⟩
  have _ : IsDominant (pullback.fst (C ↘ Spec (.of k')) s) := isDominant_of_surj _
    (MorphismProperty.of_isPullback (P := @Surjective)
      (IsPullback.of_hasPullback _ _).flip inferInstance).surj
  have _ : IsDominant FrobC := isDominant_of_surj FrobC fun x ↦ ⟨x, by
    dsimp only [FrobC]; rw [Scheme.qPowerFrobenius_eq_iterated]
    exact Scheme.iterateFrobenius_apply _ b x⟩
  let j := RingEquiv.ofBijective (algebraMap (C.functionField ⊗[k'] Ω)
    (GeomFunctionField k' C.functionField hF hex))
    (algebraMap_tensor_geomFunctionField_bijective hF hex)
  have heFF_tmul (a : C.functionField) (c : Ω) :
      geomFunctionFieldEquivCurve C (j (a ⊗ₜ[k'] c)) =
        (pullback.fst (C ↘ Spec (.of k')) s).functionFieldMap a *
          algebraMap Ω CΩ.functionField c := by
    let _ := Algebra.TensorProduct.rightAlgebra (R := k') (A := C.functionField) (B := Ω)
    have hmul : a ⊗ₜ[k'] c = (a ⊗ₜ[k'] (1 : Ω)) * ((1 : C.functionField) ⊗ₜ[k'] c) := by simp
    change tensorToBaseChangeFunctionField k' Ω C (j.symm (j (a ⊗ₜ[k'] c))) = _
    rw [j.symm_apply_apply, hmul, map_mul, tensorToBaseChangeFunctionField_tmul_one]
    exact congrArg _ ((tensorToBaseChangeFunctionField k' Ω C).commutes c)
  obtain ⟨t, rfl⟩ := j.surjective z
  induction t using TensorProduct.inductionOn with
  | tmul a c =>
    rw [geomRelFrobAlgHomQ_apply, heFF_tmul, heFF_tmul, map_mul,
      (FrobΩ.functionFieldAlgHom Ω).commutes c]; congr 1
    rw [Scheme.Hom.functionFieldAlgHom_apply, ← CommRingCat.comp_apply,
      ← Scheme.Hom.functionFieldMap_comp, functionFieldMap_congr (pullback.lift_fst _ _ _),
      Scheme.Hom.functionFieldMap_comp, CommRingCat.comp_apply,
      functionFieldMap_qPowerFrobenius p b hb a]
  | add _ _ hx hy => rw [map_add, map_add, map_add, map_add, map_add, hx, hy]

private lemma ramifiedPullback_eq_divisorPullback_of_flat {Ω : Type u} [Field Ω]
    (CΩ_cat : RegularProperCurveCat.{u} Ω) (f_cat : CΩ_cat ⟶ CΩ_cat) [Flat f_cat.hom]
    [IsNormalScheme CΩ_cat.toScheme] (D : SchemeWeilDivisor CΩ_cat.toScheme) :
    have _ : CΩ_cat.toScheme.IsCurveOver Ω := CΩ_cat.isCurveOver
    SchemeWeilDivisor.ramifiedPullback f_cat.hom D = Curves.Hom.divisorPullback f_cat D := by
  have _ : CΩ_cat.toScheme.IsCurveOver Ω := CΩ_cat.isCurveOver
  let _ := Curves.Hom.functionFieldAlgebra f_cat
  have _ := Curves.Hom.isScalarTower_functionField f_cat
  have _ := Curves.Hom.finiteDimensional_functionField f_cat
  ext x
  have hco1 : Order.coheight (f_cat.hom x.1) = 1 :=
    (SchemeWeilDivisor.apply_eq_genericPoint_or_coheight_eq_one_of_flat f_cat.hom x).resolve_left
      fun hgen ↦ by
        have _ : IsProper f_cat.hom := Curves.Hom.isProper_hom f_cat
        have hcl : IsClosed ({genericPoint CΩ_cat.toScheme} : Set CΩ_cat.toScheme) := by
          rw [← hgen, ← Set.image_singleton]
          exact f_cat.hom.isClosedMap _
            (isClosed_singleton_of_forall_coheight_le_one_of_coheight_eq_one
              (Curves.coheight_le_one CΩ_cat) x.2)
        have huniv : ({genericPoint CΩ_cat.toScheme} : Set CΩ_cat.toScheme) = Set.univ := by
          rw [← hcl.closure_eq, genericPoint_spec CΩ_cat.toScheme]
        have hx_gen : x.1 = genericPoint CΩ_cat.toScheme :=
          Set.mem_singleton_iff.mp (huniv.symm ▸ Set.mem_univ x.1)
        have h0 : Order.coheight x.1 = 0 := by
          rw [hx_gen, Order.coheight_eq_zero]; exact Scheme.isMax_genericPoint
        exact zero_ne_one (h0.symm.trans x.2)
  let y : CodimensionOnePoint CΩ_cat.toScheme := ⟨f_cat.hom x.1, hco1⟩
  have _ := CΩ_cat.isDiscreteValuationRing_stalk y
  have hres_eq : (CΩ_cat.toScheme.toPlace (k := Ω) (x : CΩ_cat.toScheme)).restrict Ω
      CΩ_cat.toScheme.functionField = CΩ_cat.toScheme.toPlace (k := Ω) (y : CΩ_cat.toScheme) := by
    refine (Place.eq_of_integers_le fun z hz ↦ ?_).symm; rw [Place.mem_integers_restrict_iff]
    by_cases hz0 : z = 0
    · subst hz0; simp
    · have hord_y : 0 ≤ CΩ_cat.toScheme.ord z (y : CΩ_cat.toScheme) := by
        rw [← CodimensionOnePoint.toPlace_ord (k := Ω) y z]
        exact (CΩ_cat.toScheme.toPlace (k := Ω) (y : CΩ_cat.toScheme)).mem_integers_iff_ord_nonneg
          |>.mp hz
      have hord_x : 0 ≤ CΩ_cat.toScheme.ord (f_cat.hom.functionFieldMap z)
          (x : CΩ_cat.toScheme) := by
        have h := SchemeWeilDivisor.ord_functionFieldMap_of_coheight_eq_one f_cat.hom x.2 hco1
          (Units.mk0 z hz0)
        change CΩ_cat.toScheme.ord (f_cat.hom.functionFieldMap z) x.1 = _ at h
        rw [h]; exact mul_nonneg (Nat.cast_nonneg _) hord_y
      rw [← CodimensionOnePoint.toPlace_ord (k := Ω) x] at hord_x
      rw [(CΩ_cat.toScheme.toPlace (k := Ω) (x : CΩ_cat.toScheme)).mem_integers_iff_ord_nonneg,
        Curves.Hom.algebraMap_functionFieldAlgebra_apply f_cat,
        Scheme.Hom.functionFieldAlgHom_apply]
      exact hord_x
  have hidx_eq : (f_cat.hom.ramificationIdxAt x.1 : ℤ) =
      (Place.ramificationIdx CΩ_cat.toScheme.functionField
        (CΩ_cat.toScheme.toPlace (k := Ω) (x : CΩ_cat.toScheme)) : ℤ) := by
    obtain ⟨t, ht⟩ := Place.exists_isUniformizer
      (CΩ_cat.toScheme.toPlace (k := Ω) (y : CΩ_cat.toScheme))
    have ht1 : (CΩ_cat.toScheme.toPlace (k := Ω) (y : CΩ_cat.toScheme)).ord t = 1 :=
      (CΩ_cat.toScheme.toPlace (k := Ω) (y : CΩ_cat.toScheme)).isUniformizer_iff_ord_eq_one.mp ht
    have ht0 : t ≠ 0 := fun h0 ↦ by subst h0; simp at ht1
    have h1 := SchemeWeilDivisor.ord_functionFieldMap_of_coheight_eq_one f_cat.hom x.2 hco1
      (Units.mk0 t ht0)
    change CΩ_cat.toScheme.ord (f_cat.hom.functionFieldMap t) (x : CΩ_cat.toScheme) = _ at h1
    rw [Units.val_mk0, ← CodimensionOnePoint.toPlace_ord (k := Ω) x,
      ← CodimensionOnePoint.toPlace_ord (k := Ω) y, ht1, mul_one] at h1
    have h2 := Place.ord_algebraMap_restrict (k := Ω) (F := CΩ_cat.toScheme.functionField)
      (P' := CΩ_cat.toScheme.toPlace (k := Ω) (x : CΩ_cat.toScheme)) t
    rw [Curves.Hom.algebraMap_functionFieldAlgebra_apply f_cat,
      Scheme.Hom.functionFieldAlgHom_apply, hres_eq, ht1, mul_one] at h2
    exact h1.symm.trans h2
  rw [SchemeWeilDivisor.coeff_ramifiedPullback_of_coheight_eq_one f_cat.hom D hco1,
    Curves.Hom.coeff_divisorPullback, hidx_eq, hres_eq]
  congr 2; apply (Curves.equivPlace CΩ_cat).injective
  rw [Equiv.apply_symm_apply, Curves.equivPlace_apply]

private def algHomFieldRangeEquiv {Ω Fbar : Type u} [Field Ω] [Field Fbar] [Algebra Ω Fbar]
    (φ : Fbar →ₐ[Ω] Fbar) : Fbar ≃ₐ[Ω] φ.fieldRange :=
  AlgEquiv.ofInjectiveField φ

private lemma domCongr_conorm_eq {Ω K₁ K₂ Fbar : Type u} [Field Ω] [Field K₁] [Field K₂]
    [Algebra Ω K₁] [Algebra Ω K₂] [Algebra K₁ K₂] [IsScalarTower Ω K₁ K₂]
    [FiniteDimensional K₁ K₂] [Field Fbar] [Algebra Ω Fbar]
    (e₁ : Fbar ≃ₐ[Ω] K₁) (e₂ : Fbar ≃ₐ[Ω] K₂) (φ : Fbar →ₐ[Ω] Fbar)
    [FiniteDimensional φ.fieldRange Fbar]
    (hconj : ∀ z : Fbar, algebraMap K₁ K₂ (e₁ z) = e₂ (φ z)) (D : Divisor Ω K₁) :
    Finsupp.domCongr (Place.mapEquiv e₂.symm) (Divisor.conorm Ω K₂ D) =
      Divisor.conorm Ω Fbar (Finsupp.domCongr (Place.mapEquiv (algHomFieldRangeEquiv φ))
        (Finsupp.domCongr (Place.mapEquiv e₁.symm) D)) := by
  let eφ : Fbar ≃ₐ[Ω] φ.fieldRange := algHomFieldRangeEquiv φ
  let σ : K₁ ≃ₐ[Ω] φ.fieldRange := e₁.symm.trans eφ
  have hcomm (x : K₁) : e₂.symm (algebraMap K₁ K₂ x) = algebraMap φ.fieldRange Fbar (σ x) := by
    apply e₂.injective; rw [e₂.apply_symm_apply]
    change algebraMap K₁ K₂ x = e₂ (φ (e₁.symm x)); rw [← hconj, e₁.apply_symm_apply]
  have hmap_comp : (Place.mapEquiv e₁.symm).trans (Place.mapEquiv eφ) = Place.mapEquiv σ :=
    Equiv.ext fun P ↦ by
      rw [Equiv.trans_apply, Place.mapEquiv_apply, Place.mapEquiv_apply, Place.mapEquiv_apply,
        Place.map_map]
  have hdom : Finsupp.domCongr (Place.mapEquiv eφ) (Finsupp.domCongr (Place.mapEquiv e₁.symm) D) =
      Finsupp.domCongr (Place.mapEquiv σ) D := by
    rw [← hmap_comp, ← Finsupp.domCongr_trans]; rfl
  rw [hdom]
  refine WeilDivisor.ext fun Q' ↦ ?_
  obtain ⟨Q, rfl⟩ := (Place.mapEquiv e₂.symm).surjective Q'
  rw [Divisor.coeff_conorm, Place.mapEquiv_apply,
    Place.ramificationIdx_map e₂.symm σ.toRingEquiv hcomm Q,
    Place.restrict_map e₂.symm σ hcomm Q, ← Place.mapEquiv_apply σ,
    ← Place.mapEquiv_apply e₂.symm]
  simp only [WeilDivisor.coeff, Finsupp.domCongr_apply, Finsupp.equivMapDomain_apply,
    Equiv.symm_apply_apply]
  exact Divisor.coeff_conorm Ω K₂ D Q

private lemma picZero_pullback_conj_span {Ω : Type u} [Field Ω]
    (CΩ_cat : RegularProperCurveCat.{u} Ω) (f_cat : CΩ_cat ⟶ CΩ_cat) [Flat f_cat.hom]
    [IsNormalScheme CΩ_cat.toScheme]
    [Fact (∀ y : CΩ_cat.toScheme, Order.coheight y ≤ 1)]
    [FiniteDimensional Ω
      (Scheme.Modules.Cohomology (InvertibleSheaf.trivial CΩ_cat.toScheme).obj 1)]
    {Fbar : Type u} [Field Fbar] [Algebra Ω Fbar] (hFbar0 : IsFunctionField Ω Fbar)
    (eFF : Fbar ≃ₐ[Ω] CΩ_cat.toScheme.functionField) (φ : Fbar →ₐ[Ω] Fbar)
    [FiniteDimensional φ.fieldRange Fbar]
    (hconj_ff : ∀ z : Fbar, f_cat.hom.functionFieldAlgHom Ω (eFF z) = eFF (φ z)) :
    let hCΩ : IsFunctionField Ω CΩ_cat.toScheme.functionField :=
      @Scheme.IsCurveOver.isFunctionField Ω _ CΩ_cat.toScheme _ CΩ_cat.isCurveOver
    have _ : CΩ_cat.toScheme.IsCurveOver Ω := CΩ_cat.isCurveOver
    let e_all : LineBundleClass.picZero Ω CΩ_cat.toScheme ≃+ (Divisor.degreeClass hFbar0).ker :=
      (SchemeWeilDivisor.picZeroAddEquivDegreeZeroClassGroup Ω hCΩ).trans
        (degreeZeroClassGroupEquivOfAlgEquiv hCΩ hFbar0 eFF.symm)
    ∃ hmem : ∀ a ∈ LineBundleClass.picZero Ω CΩ_cat.toScheme,
        (LineBundleClass.pullbackHom f_cat.hom).toAdditive a ∈
          LineBundleClass.picZero Ω CΩ_cat.toScheme,
      ∀ a : LineBundleClass.picZero Ω CΩ_cat.toScheme,
        have _ := finiteDimensional_id_fieldRange Ω Fbar
        e_all ⟨(LineBundleClass.pullbackHom f_cat.hom).toAdditive a.1, hmem a.1 a.2⟩ =
          spanPicZeroEnd hFbar0 hFbar0 φ (AlgHom.id Ω Fbar) (e_all a) := by
  intro hCΩ _ e_all; have _ : CΩ_cat.toScheme.IsCurveOver Ω := CΩ_cat.isCurveOver
  have hcart_eq (D : Scheme.CartierDivisor CΩ_cat.toScheme) :
      D.toLineBundleClass =
        SchemeWeilDivisor.toLineBundleClass (Curves.coheight_le_one CΩ_cat) D.toWeilDivisor :=
    Scheme.CartierDivisor.toLineBundleClass_eq_toWeilDivisor (Curves.coheight_le_one CΩ_cat) D
  have hmem : ∀ a ∈ LineBundleClass.picZero Ω CΩ_cat.toScheme,
      (LineBundleClass.pullbackHom f_cat.hom).toAdditive a ∈
        LineBundleClass.picZero Ω CΩ_cat.toScheme := fun a ha ↦ by
    obtain ⟨D, hD⟩ := Scheme.CartierDivisor.toLineBundleClass_surjective a.toMul
    have hD_eq : a = Additive.ofMul D.toLineBundleClass := by rw [hD, ofMul_toMul]
    have hdeg_eq (E : Scheme.CartierDivisor CΩ_cat.toScheme) :
        LineBundleClass.eulerDegree Ω E.toLineBundleClass =
          SchemeWeilDivisor.relativeDegree (CΩ_cat.toScheme ↘ Spec (.of Ω)) E.toWeilDivisor := by
      rw [hcart_eq E, ← SchemeWeilDivisor.classGroupToLineBundleClass_divisorClass,
        SchemeWeilDivisor.eulerDegree_classGroupToLineBundleClass,
        WeilDivisor.OrderSystem.weightedDegreeClass_divisorClass,
        SchemeWeilDivisor.relativeDegree_apply, WeilDivisor.weightedDegree_apply]
    rw [LineBundleClass.mem_picZero_iff] at ha ⊢; rw [hD_eq, toMul_ofMul, hdeg_eq D] at ha
    rw [hD_eq, MonoidHom.toAdditive_apply_apply, toMul_ofMul, LineBundleClass.pullbackHom_apply,
      toMul_ofMul, Scheme.CartierDivisor.toLineBundleClass_pullback f_cat.hom D, hdeg_eq,
      ← Scheme.CartierDivisor.toWeilDivisorHom_apply,
      SchemeWeilDivisor.toWeilDivisor_pullback_eq_ramifiedPullback f_cat.hom D,
      ramifiedPullback_eq_divisorPullback_of_flat CΩ_cat f_cat,
      Curves.Hom.relativeDegree_divisorPullback,
      Scheme.CartierDivisor.toWeilDivisorHom_apply, ha, mul_zero]
  refine ⟨hmem, fun a ↦ ?_⟩
  dsimp only
  let _ := finiteDimensional_id_fieldRange Ω Fbar
  let _ := Curves.Hom.functionFieldAlgebra f_cat
  have _ := Curves.Hom.isScalarTower_functionField f_cat
  have _ := Curves.Hom.finiteDimensional_functionField f_cat
  rw [spanPicZeroEnd_eq_comp, algHomNormPicZero_id, AddMonoidHom.id_comp]
  obtain ⟨D, hD⟩ := Scheme.CartierDivisor.toLineBundleClass_surjective a.1.toMul
  have ha_val : (a : Additive (LineBundleClass CΩ_cat.toScheme)) =
      SchemeWeilDivisor.classGroupAddEquivLineBundleClass CΩ_cat.toScheme
        ((WeilDivisor.OrderSystem.ofScheme CΩ_cat.toScheme).divisorClass D.toWeilDivisor) := by
    rw [SchemeWeilDivisor.classGroupAddEquivLineBundleClass_apply,
      SchemeWeilDivisor.classGroupToLineBundleClass_divisorClass, ← hcart_eq D, hD, ofMul_toMul]
  let Fa : LineBundleClass.picZero Ω CΩ_cat.toScheme :=
    ⟨(LineBundleClass.pullbackHom f_cat.hom).toAdditive a.1, hmem a.1 a.2⟩
  have hFa_val : (Fa : Additive (LineBundleClass CΩ_cat.toScheme)) =
      SchemeWeilDivisor.classGroupAddEquivLineBundleClass CΩ_cat.toScheme
        ((WeilDivisor.OrderSystem.ofScheme CΩ_cat.toScheme).divisorClass
          (Curves.Hom.divisorPullback f_cat D.toWeilDivisor)) := by
    change (LineBundleClass.pullbackHom f_cat.hom).toAdditive a.1 = _
    rw [show a.1 = Additive.ofMul D.toLineBundleClass by rw [hD, ofMul_toMul],
      MonoidHom.toAdditive_apply_apply, toMul_ofMul, LineBundleClass.pullbackHom_apply,
      Scheme.CartierDivisor.toLineBundleClass_pullback f_cat.hom D, hcart_eq,
      ← Scheme.CartierDivisor.toWeilDivisorHom_apply,
      SchemeWeilDivisor.toWeilDivisor_pullback_eq_ramifiedPullback f_cat.hom D,
      Scheme.CartierDivisor.toWeilDivisorHom_apply,
      ramifiedPullback_eq_divisorPullback_of_flat CΩ_cat f_cat,
      SchemeWeilDivisor.classGroupAddEquivLineBundleClass_apply,
      SchemeWeilDivisor.classGroupToLineBundleClass_divisorClass]
  let E_C := Curves.equivFunctionFieldDivisor CΩ_cat D.toWeilDivisor
  have hcomm_eFF (c : Ω) : eFF.symm.toRingEquiv (algebraMap Ω CΩ_cat.toScheme.functionField c) =
      algebraMap Ω Fbar ((RingEquiv.refl Ω) c) := eFF.symm.commutes c
  have hea : (e_all a : (Place.orderSystem hFbar0).ClassGroup) =
      (Place.orderSystem hFbar0).divisorClass (Finsupp.domCongr (Place.mapEquiv eFF.symm) E_C) := by
    refine (Divisor.coe_degreeZeroClassGroupEquivOfRingEquiv_apply
      (RingEquiv.refl Ω) eFF.symm.toRingEquiv hcomm_eFF hCΩ hFbar0 _).trans ?_
    change (Divisor.classGroupEquivOfRingEquiv (RingEquiv.refl Ω) eFF.symm.toRingEquiv
      hcomm_eFF hCΩ hFbar0) ((SchemeWeilDivisor.picZeroAddEquivDegreeZeroClassGroup Ω hCΩ a :
        (Divisor.degreeClass hCΩ).ker) : (Place.orderSystem hCΩ).ClassGroup) = _
    rw [SchemeWeilDivisor.coe_picZeroAddEquivDegreeZeroClassGroup_apply Ω hCΩ
        (Curves.valuativeCriterion_existence CΩ_cat) a, ha_val, AddEquiv.symm_apply_apply,
      SchemeWeilDivisor.classGroupEquivFunctionField_divisorClass,
      Divisor.classGroupEquivOfRingEquiv_divisorClass,
      ← Place.mapEquiv_eq_equivOfRingEquiv eFF.symm]; rfl
  have heFa : (e_all Fa : (Place.orderSystem hFbar0).ClassGroup) =
      (Place.orderSystem hFbar0).divisorClass
        (Finsupp.domCongr (Place.mapEquiv eFF.symm)
          (Divisor.conorm Ω CΩ_cat.toScheme.functionField E_C)) := by
    refine (Divisor.coe_degreeZeroClassGroupEquivOfRingEquiv_apply
      (RingEquiv.refl Ω) eFF.symm.toRingEquiv hcomm_eFF hCΩ hFbar0 _).trans ?_
    change (Divisor.classGroupEquivOfRingEquiv (RingEquiv.refl Ω) eFF.symm.toRingEquiv
      hcomm_eFF hCΩ hFbar0) ((SchemeWeilDivisor.picZeroAddEquivDegreeZeroClassGroup Ω hCΩ Fa :
        (Divisor.degreeClass hCΩ).ker) : (Place.orderSystem hCΩ).ClassGroup) = _
    rw [SchemeWeilDivisor.coe_picZeroAddEquivDegreeZeroClassGroup_apply Ω hCΩ
        (Curves.valuativeCriterion_existence CΩ_cat) Fa, hFa_val, AddEquiv.symm_apply_apply,
      SchemeWeilDivisor.classGroupEquivFunctionField_divisorClass]
    change (Divisor.classGroupEquivOfRingEquiv (RingEquiv.refl Ω) eFF.symm.toRingEquiv
      hcomm_eFF hCΩ hFbar0) ((Place.orderSystem hCΩ).divisorClass
        (Curves.equivFunctionFieldDivisor CΩ_cat
          (Curves.Hom.divisorPullback f_cat D.toWeilDivisor))) = _
    rw [Curves.Hom.equivFunctionFieldDivisor_divisorPullback,
      Divisor.classGroupEquivOfRingEquiv_divisorClass,
      ← Place.mapEquiv_eq_equivOfRingEquiv eFF.symm]
  apply Subtype.ext
  change (e_all Fa : (Place.orderSystem hFbar0).ClassGroup) =
    (algHomConormPicZero hFbar0 hFbar0 φ (e_all a) : (Place.orderSystem hFbar0).ClassGroup)
  rw [heFa]; dsimp only [algHomConormPicZero]
  rw [AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom,
    PaperLib.FunctionField.coe_conormDegreeZeroClassGroup_apply]
  let e₁ : Fbar ≃ₐ[Ω] φ.fieldRange := fieldRangeEquiv φ
  have h1 : (degreeZeroClassGroupEquivOfAlgEquiv hFbar0 hFbar0.of_isAlgebraic_top e₁ (e_all a) :
      (Place.orderSystem hFbar0.of_isAlgebraic_top).ClassGroup) =
      (Place.orderSystem hFbar0.of_isAlgebraic_top).divisorClass
        (Finsupp.domCongr (Place.mapEquiv e₁)
          (Finsupp.domCongr (Place.mapEquiv eFF.symm) E_C)) := by
    refine (Divisor.coe_degreeZeroClassGroupEquivOfRingEquiv_apply
      (RingEquiv.refl Ω) e₁.toRingEquiv (fun c ↦ e₁.commutes c) hFbar0
      hFbar0.of_isAlgebraic_top _).trans ?_
    rw [hea]
    refine (Divisor.classGroupEquivOfRingEquiv_divisorClass (RingEquiv.refl Ω) e₁.toRingEquiv
      (fun c ↦ e₁.commutes c) hFbar0 hFbar0.of_isAlgebraic_top _).trans ?_
    rw [← Place.mapEquiv_eq_equivOfRingEquiv e₁]
  rw [h1, Divisor.conormClassGroup_divisorClass]
  exact congrArg (Place.orderSystem hFbar0).divisorClass
    (domCongr_conorm_eq eFF eFF φ (fun z ↦ by
      rw [Curves.Hom.algebraMap_functionFieldAlgebra_apply f_cat]; exact hconj_ff z) E_C)

private def liftPicZeroEndToTate {Ω : Type u} [Field Ω]
    {CΩ : Scheme.{u}} [CΩ.Over (Spec (.of Ω))] [CΩ.IsCurveOver Ω]
    [IsRegular CΩ] [Fact (∀ y : CΩ, Order.coheight y ≤ 1)]
    [FiniteDimensional Ω (Scheme.Modules.Cohomology (InvertibleSheaf.trivial CΩ).obj 1)]
    (ℓ : ℕ) [Fact ℓ.Prime] (g : AddMonoid.End (LineBundleClass.picZero Ω CΩ)) :
    AddMonoid.End (TateModule ℓ (Additive (LineBundleClass CΩ))) where
  toFun t := TateModule.mk (fun n ↦
    ⟨(g ⟨(TateModule.proj n t).1, LineBundleClass.torsionBy_le_picZero Ω
      (by exact_mod_cast pow_ne_zero n (Fact.out : ℓ.Prime).ne_zero)
      (TateModule.proj n t).2⟩).1, by
      apply AddSubgroup.torsionBy.nsmul_iff.mpr
      have hpic := LineBundleClass.torsionBy_le_picZero Ω
        (by exact_mod_cast pow_ne_zero n (Fact.out : ℓ.Prime).ne_zero) (TateModule.proj n t).2
      have h := congrArg Subtype.val (AddSubgroup.torsionBy.nsmul (TateModule.proj n t))
      exact congrArg Subtype.val ((map_nsmul g _ _).symm.trans
        (by rw [show (ℓ ^ n) • (⟨(TateModule.proj n t).1, hpic⟩ :
          LineBundleClass.picZero Ω CΩ) = 0 from Subtype.ext h, map_zero]))⟩)
    (fun n ↦ Subtype.ext <| by
      rw [tateModuleTransition_apply]
      have hc := congrArg Subtype.val (TateModule.proj_succ t n)
      rw [tateModuleTransition_apply] at hc
      exact congrArg Subtype.val ((map_nsmul g ℓ _).symm.trans (congrArg g (Subtype.ext hc))))
  map_zero' := TateModule.ext fun n ↦ Subtype.ext <| by
    simp only [TateModule.proj_mk, map_zero]; exact congrArg Subtype.val (map_zero g)
  map_add' x y := TateModule.ext fun n ↦ Subtype.ext <| by
    simp only [TateModule.proj_mk, map_add, AddSubgroup.coe_add]
    have hx := LineBundleClass.torsionBy_le_picZero Ω
      (by exact_mod_cast pow_ne_zero n (Fact.out : ℓ.Prime).ne_zero) (TateModule.proj n x).2
    have hy := LineBundleClass.torsionBy_le_picZero Ω
      (by exact_mod_cast pow_ne_zero n (Fact.out : ℓ.Prime).ne_zero) (TateModule.proj n y).2
    exact congrArg Subtype.val (map_add g
      ⟨(TateModule.proj n x).1, hx⟩ ⟨(TateModule.proj n y).1, hy⟩)

private lemma liftPicZeroEndToTate_proj {Ω : Type u} [Field Ω]
    {CΩ : Scheme.{u}} [CΩ.Over (Spec (.of Ω))] [CΩ.IsCurveOver Ω]
    [IsRegular CΩ] [Fact (∀ y : CΩ, Order.coheight y ≤ 1)]
    [FiniteDimensional Ω (Scheme.Modules.Cohomology (InvertibleSheaf.trivial CΩ).obj 1)]
    (ℓ : ℕ) [Fact ℓ.Prime] (g : AddMonoid.End (LineBundleClass.picZero Ω CΩ))
    (t : TateModule ℓ (Additive (LineBundleClass CΩ))) (n : ℕ) :
    (TateModule.proj n (liftPicZeroEndToTate ℓ g t)).1 =
      (g ⟨(TateModule.proj n t).1, LineBundleClass.torsionBy_le_picZero Ω
        (by exact_mod_cast pow_ne_zero n (Fact.out : ℓ.Prime).ne_zero)
        (TateModule.proj n t).2⟩).1 :=
  congrArg Subtype.val (TateModule.proj_mk _ _ n)

private def liftPicZeroEndToTateRingHom {Ω : Type u} [Field Ω]
    {CΩ : Scheme.{u}} [CΩ.Over (Spec (.of Ω))] [CΩ.IsCurveOver Ω]
    [IsRegular CΩ] [Fact (∀ y : CΩ, Order.coheight y ≤ 1)]
    [FiniteDimensional Ω (Scheme.Modules.Cohomology (InvertibleSheaf.trivial CΩ).obj 1)]
    (ℓ : ℕ) [Fact ℓ.Prime] :
    AddMonoid.End (LineBundleClass.picZero Ω CΩ) →+*
      AddMonoid.End (TateModule ℓ (Additive (LineBundleClass CΩ))) where
  toFun := liftPicZeroEndToTate ℓ
  map_one' := AddMonoidHom.ext fun t ↦ TateModule.ext fun n ↦ Subtype.ext <|
    liftPicZeroEndToTate_proj ℓ 1 t n
  map_mul' f g := AddMonoidHom.ext fun t ↦ TateModule.ext fun n ↦ Subtype.ext <| by
    change (TateModule.proj n (liftPicZeroEndToTate ℓ (f * g) t)).1 =
      (TateModule.proj n (liftPicZeroEndToTate ℓ f (liftPicZeroEndToTate ℓ g t))).1
    rw [liftPicZeroEndToTate_proj, liftPicZeroEndToTate_proj]
    exact congrArg (fun x ↦ (f x).1) (Subtype.ext (liftPicZeroEndToTate_proj ℓ g t n).symm)
  map_zero' := AddMonoidHom.ext fun t ↦ TateModule.ext fun n ↦ Subtype.ext <| by
    change (TateModule.proj n (liftPicZeroEndToTate ℓ 0 t)).1 = (TateModule.proj n (0 : _)).1
    rw [liftPicZeroEndToTate_proj, map_zero]; rfl
  map_add' f g := AddMonoidHom.ext fun t ↦ TateModule.ext fun n ↦ Subtype.ext <| by
    change (TateModule.proj n (liftPicZeroEndToTate ℓ (f + g) t)).1 =
      (TateModule.proj n (liftPicZeroEndToTate ℓ f t + liftPicZeroEndToTate ℓ g t)).1
    rw [liftPicZeroEndToTate_proj, map_add, AddSubgroup.coe_add,
      liftPicZeroEndToTate_proj, liftPicZeroEndToTate_proj]; rfl

private lemma aeval_baseChange_eq_zero_of_addEnd.{v, w} {ℓ : ℕ} [Fact ℓ.Prime]
    {T : Type v} [AddCommGroup T] [Module ℤ_[ℓ] T] {R : Type w} [Ring R]
    (ψ : R →+* AddMonoid.End T) (c : R) (f : Module.End ℤ_[ℓ] T)
    (hf : f.toAddMonoidHom = ψ c) (P : Polynomial ℤ) (hP : Polynomial.aeval c P = 0) :
    Polynomial.aeval (f.baseChange ℚ_[ℓ])
      ((P.map (Int.castRingHom ℚ)).map (algebraMap ℚ ℚ_[ℓ])) = 0 := by
  let toAdd : Module.End ℤ_[ℓ] T →+* AddMonoid.End T :=
    { toFun := LinearMap.toAddMonoidHom, map_one' := rfl, map_mul' := fun _ _ ↦ rfl,
      map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
  have hP_T : Polynomial.aeval f P = 0 := by
    apply LinearMap.toAddMonoidHom_injective
    change toAdd (Polynomial.aeval f P) = toAdd 0
    rw [map_zero, Polynomial.aeval_def, Polynomial.hom_eval₂,
      show toAdd.comp (algebraMap ℤ _) = ψ.comp (algebraMap ℤ R) from RingHom.ext_int _ _,
      show toAdd f = ψ c from hf, ← Polynomial.hom_eval₂ P (algebraMap ℤ R) ψ c,
      ← Polynomial.aeval_def, hP, map_zero]
  let bcHom : Module.End ℤ_[ℓ] T →+* Module.End ℚ_[ℓ] (TensorProduct ℤ_[ℓ] ℚ_[ℓ] T) :=
    { toFun := fun g ↦ g.baseChange ℚ_[ℓ],
      map_one' := LinearMap.baseChange_id,
      map_mul' := fun f g ↦ LinearMap.restrictScalars_injective ℤ_[ℓ] <|
        TensorProduct.ext' fun a t ↦ by
          change (f.comp g).baseChange ℚ_[ℓ] (a ⊗ₜ[ℤ_[ℓ]] t) =
            (f.baseChange ℚ_[ℓ]) ((g.baseChange ℚ_[ℓ]) (a ⊗ₜ[ℤ_[ℓ]] t))
          simp only [LinearMap.baseChange_tmul, LinearMap.comp_apply],
      map_zero' := LinearMap.restrictScalars_injective ℤ_[ℓ] <|
        TensorProduct.ext' fun a t ↦ by
          change (0 : Module.End ℤ_[ℓ] T).baseChange ℚ_[ℓ] (a ⊗ₜ[ℤ_[ℓ]] t) = 0
          simp only [LinearMap.baseChange_tmul, LinearMap.zero_apply, TensorProduct.tmul_zero],
      map_add' := fun f g ↦ LinearMap.restrictScalars_injective ℤ_[ℓ] <|
        TensorProduct.ext' fun a t ↦ by
          change (f + g).baseChange ℚ_[ℓ] (a ⊗ₜ[ℤ_[ℓ]] t) =
            (f.baseChange ℚ_[ℓ] (a ⊗ₜ[ℤ_[ℓ]] t)) + (g.baseChange ℚ_[ℓ] (a ⊗ₜ[ℤ_[ℓ]] t))
          simp only [LinearMap.baseChange_tmul, LinearMap.add_apply, TensorProduct.tmul_add] }
  rw [Polynomial.map_map, show (algebraMap ℚ ℚ_[ℓ]).comp (Int.castRingHom ℚ) =
      Int.castRingHom ℚ_[ℓ] from RingHom.ext_int _ _,
    Polynomial.aeval_def, Polynomial.eval₂_map,
    show (algebraMap ℚ_[ℓ] _).comp (Int.castRingHom ℚ_[ℓ]) =
      bcHom.comp (algebraMap ℤ _) from RingHom.ext_int _ _,
    show LinearMap.baseChange ℚ_[ℓ] f = bcHom f from rfl,
    ← Polynomial.hom_eval₂ P (algebraMap ℤ _) bcHom f, ← Polynomial.aeval_def, hP_T, map_zero]

private lemma tateModule_baseChange_aeval_eq_zero_of_picZero_conj {Ω : Type u} [Field Ω]
    {CΩ : Scheme.{u}} [CΩ.Over (Spec (.of Ω))] [CΩ.IsCurveOver Ω]
    [IsRegular CΩ] [Fact (∀ y : CΩ, Order.coheight y ≤ 1)]
    [FiniteDimensional Ω (Scheme.Modules.Cohomology (InvertibleSheaf.trivial CΩ).obj 1)]
    {FrobΩ : CΩ ⟶ CΩ} (hFrob_pic0 : ∀ a ∈ LineBundleClass.picZero Ω CΩ,
      (LineBundleClass.pullbackHom FrobΩ).toAdditive a ∈ LineBundleClass.picZero Ω CΩ)
    {M : Type u} [AddCommGroup M] {R : Type u} [Ring R]
    (Φ : R →+* AddMonoid.End M) (e_all : LineBundleClass.picZero Ω CΩ ≃+ M)
    (c : R) (P : Polynomial ℤ) (hPann : Polynomial.aeval c P = 0)
    (hconj : ∀ a : LineBundleClass.picZero Ω CΩ,
      e_all ⟨(LineBundleClass.pullbackHom FrobΩ).toAdditive a.1, hFrob_pic0 a.1 a.2⟩ =
        Φ c (e_all a)) (ℓ : ℕ) [Fact ℓ.Prime] :
    Polynomial.aeval ((TateModule.mapLinearMap (p := ℓ)
      (LineBundleClass.pullbackHom FrobΩ).toAdditive).baseChange ℚ_[ℓ])
      ((P.map (Int.castRingHom ℚ)).map (algebraMap ℚ ℚ_[ℓ])) = 0 := by
  let Fpic0 : AddMonoid.End (LineBundleClass.picZero Ω CΩ) :=
    { toFun := fun a ↦ ⟨(LineBundleClass.pullbackHom FrobΩ).toAdditive a.1, hFrob_pic0 a.1 a.2⟩,
      map_zero' := Subtype.ext (map_zero _), map_add' := fun _ _ ↦ Subtype.ext (map_add _ _ _) }
  let conj : AddMonoid.End M →+* AddMonoid.End (LineBundleClass.picZero Ω CΩ) :=
    { toFun := fun g ↦ e_all.symm.toAddMonoidHom.comp (g.comp e_all.toAddMonoidHom),
      map_one' := AddMonoidHom.ext fun x ↦ by
        change e_all.symm (e_all x) = x; exact e_all.symm_apply_apply x,
      map_mul' := fun f g ↦ AddMonoidHom.ext fun x ↦ by
        change e_all.symm (f (g (e_all x))) = e_all.symm (f (e_all (e_all.symm (g (e_all x)))))
        rw [e_all.apply_symm_apply],
      map_zero' := AddMonoidHom.ext fun _ ↦ map_zero e_all.symm,
      map_add' := fun f g ↦ AddMonoidHom.ext fun x ↦
        map_add e_all.symm (f (e_all x)) (g (e_all x)) }
  have hFpic0 : Fpic0 = conj (Φ c) := AddMonoidHom.ext fun x ↦ e_all.injective <| by
    change e_all (Fpic0 x) = e_all (e_all.symm (Φ c (e_all x)))
    rw [e_all.apply_symm_apply]; exact hconj x
  let F_T : Module.End ℤ_[ℓ] (TateModule ℓ (Additive (LineBundleClass CΩ))) :=
    TateModule.mapLinearMap (p := ℓ) (LineBundleClass.pullbackHom FrobΩ).toAdditive
  let toTate := liftPicZeroEndToTateRingHom (Ω := Ω) (CΩ := CΩ) ℓ
  have hFT_eq : F_T.toAddMonoidHom = (toTate.comp (conj.comp Φ)) c := by
    rw [RingHom.comp_apply, RingHom.comp_apply, ← hFpic0]
    exact AddMonoidHom.ext fun t ↦ TateModule.ext fun n ↦ Subtype.ext <| by
      have h1 : (TateModule.proj n (F_T t)).1 =
          (LineBundleClass.pullbackHom FrobΩ).toAdditive (TateModule.proj n t).1 := by
        dsimp only [F_T]
        rw [TateModule.mapLinearMap_apply, TateModule.proj_map, TateModule.levelMap_apply]
      have h2 : (TateModule.proj n ((toTate Fpic0) t)).1 =
          (LineBundleClass.pullbackHom FrobΩ).toAdditive (TateModule.proj n t).1 :=
        liftPicZeroEndToTate_proj ℓ Fpic0 t n
      exact h1.trans h2.symm
  exact aeval_baseChange_eq_zero_of_addEnd (toTate.comp (conj.comp Φ)) c F_T hFT_eq P hPann

private lemma curve_frobenius_isEndPureOfWeight_one_algClosure {k' : Type u} [Field k'] [Finite k']
    (C : Scheme.{u}) [C.Over (Spec (.of k'))] [IsProper (C ↘ Spec (.of k'))]
    [SmoothOfRelativeDimension 1 (C ↘ Spec (.of k'))] [GeometricallyIntegral (C ↘ Spec (.of k'))]
    (p b : ℕ) [Fact p.Prime] [CharP k' p] (hb : Nat.card k' = p ^ b) (ℓ : ℕ) [Fact ℓ.Prime] :
    let Ω := AlgebraicClosure k'; let s := Spec.map (CommRingCat.ofHom (algebraMap k' Ω))
    let CΩ : Scheme.{u} := pullback (C ↘ Spec (.of k')) s
    let FrobC : C ⟶ C := Scheme.qPowerFrobenius k' (C ↘ Spec (.of k')) b hb
    let FrobΩ : CΩ ⟶ CΩ := pullback.map (C ↘ Spec (.of k')) s (C ↘ Spec (.of k')) s
      FrobC (𝟙 (Spec (.of Ω))) (𝟙 (Spec (.of k'))) (by simp [FrobC]) (by simp)
    IsEndPureOfWeight (Nat.card k') 1
      ((TateModule.mapLinearMap (p := ℓ)
        (LineBundleClass.pullbackHom FrobΩ).toAdditive).baseChange ℚ_[ℓ]) := by
  intro Ω s CΩ FrobC FrobΩ
  let _ : CΩ.Over (Spec (.of Ω)) := ⟨pullback.snd _ _⟩
  have _ : IsIntegral C := GeometricallyIntegral.isIntegral_of_subsingleton (C ↘ Spec (.of k'))
  have _ : IsIntegral CΩ :=
    pullback_of_geometrically GeometricallyIntegral.geometrically_isIntegral Ω s
  have hpb := IsPullback.of_hasPullback (C ↘ Spec (.of k')) s
  have _ : GeometricallyIntegral (CΩ ↘ Spec (.of Ω)) :=
    MorphismProperty.of_isPullback hpb inferInstance
  have _ : IsProper (CΩ ↘ Spec (.of Ω)) := MorphismProperty.of_isPullback hpb inferInstance
  have _ : SmoothOfRelativeDimension 1 (CΩ ↘ Spec (.of Ω)) :=
    MorphismProperty.of_isPullback hpb inferInstance
  have _ : Smooth (C ↘ Spec (.of k')) := SmoothOfRelativeDimension.smooth 1 (C ↘ Spec (.of k'))
  have _ : Smooth (CΩ ↘ Spec (.of Ω)) := SmoothOfRelativeDimension.smooth 1 (CΩ ↘ Spec (.of Ω))
  have _ : C.IsCurveOver k' := Scheme.IsCurveOver.of_smooth k' C
  have _ : CΩ.IsCurveOver Ω := Scheme.IsCurveOver.of_smooth Ω CΩ
  have _ : IsRegular CΩ := IsRegular.of_smooth (CΩ ↘ Spec (.of Ω))
  have _ : IsNormalScheme CΩ := inferInstance
  have _ : AlgebraicGeometry.IsNoetherian CΩ := Scheme.IsCurveOver.isNoetherian Ω CΩ
  have _ : CΩ.IsSeparated := Scheme.IsSeparated.of_isSeparated (CΩ ↘ Spec (.of Ω))
  have _ : FrobΩ.IsOver (Spec (.of Ω)) := ⟨pullback.lift_snd _ _ _⟩
  have _ : IsDominant FrobΩ := by
    have _ : Surjective FrobC := ⟨fun x ↦ ⟨x, by
      dsimp only [FrobC]; rw [Scheme.qPowerFrobenius_eq_iterated]
      exact Scheme.iterateFrobenius_apply _ b x⟩⟩
    have houter : IsPullback (pullback.fst (C ↘ Spec (.of k')) s)
        (FrobΩ ≫ pullback.snd (C ↘ Spec (.of k')) s) (FrobC ≫ (C ↘ Spec (.of k'))) s := by
      rw [show FrobΩ ≫ pullback.snd (C ↘ Spec (.of k')) s = pullback.snd _ s by simp [FrobΩ],
        Scheme.qPowerFrobenius_over]; exact hpb
    exact isDominant_of_surj FrobΩ (MorphismProperty.of_isPullback (P := @Surjective)
      (houter.of_bot (pullback.lift_fst _ _ _).symm hpb) inferInstance).surj
  let F := C.functionField
  have hF : IsFunctionField k' F := Scheme.IsCurveOver.isFunctionField (k := k') (X := C)
  have hex : IsIntegrallyClosedIn k' F :=
    isIntegrallyClosedIn_functionField_of_geometricallyIntegral
  let CΩ_cat : RegularProperCurveCat Ω := RegularProperCurveCat.of CΩ
  let f_cat : CΩ_cat ⟶ CΩ_cat := ⟨FrobΩ⟩
  have _ : Flat f_cat.hom := Curves.Hom.flat_hom f_cat
  have _ : Fact (∀ y : CΩ, Order.coheight y ≤ 1) := ⟨Curves.coheight_le_one CΩ_cat⟩
  have _ : FiniteDimensional Ω (Scheme.Modules.Cohomology (InvertibleSheaf.trivial CΩ).obj 1) :=
    Curves.finiteDimensional_cohomology_one_trivial CΩ_cat
  let _ := (finrank_geomRelFrobQ_one hF hex p b hb).1
  obtain ⟨hmem, hconj⟩ := picZero_pullback_conj_span CΩ_cat f_cat
    (isFunctionField_geomFunctionField hF hex) (geomFunctionFieldEquivCurve C)
    (geomRelFrobAlgHomQ hF hex p b hb) (geomFunctionFieldEquivCurve_frob C p b hb)
  have hconj' : ∀ a : LineBundleClass.picZero Ω CΩ_cat.toScheme,
      ((SchemeWeilDivisor.picZeroAddEquivDegreeZeroClassGroup Ω
        (@Scheme.IsCurveOver.isFunctionField Ω _ CΩ_cat.toScheme _ CΩ_cat.isCurveOver)).trans
          (degreeZeroClassGroupEquivOfAlgEquiv _ (isFunctionField_geomFunctionField hF hex)
            (geomFunctionFieldEquivCurve C).symm))
        ⟨(LineBundleClass.pullbackHom FrobΩ).toAdditive a.1, hmem a.1 a.2⟩ =
        corrZeroToEnd hF hex (frobCorrQ hF hex p b hb)
          (((SchemeWeilDivisor.picZeroAddEquivDegreeZeroClassGroup Ω
            (@Scheme.IsCurveOver.isFunctionField Ω _ CΩ_cat.toScheme _ CΩ_cat.isCurveOver)).trans
              (degreeZeroClassGroupEquivOfAlgEquiv _ (isFunctionField_geomFunctionField hF hex)
                (geomFunctionFieldEquivCurve C).symm)) a) := fun a ↦
    (hconj a).trans (by rw [corrZeroToEnd_frobCorrQ])
  exact ⟨(TauCeti.zetaPolynomial k' F).reverse.map (Int.castRingHom ℚ),
    (isIntegralPure_zetaPoly_rev hF hex).map_rat,
    tateModule_baseChange_aeval_eq_zero_of_picZero_conj hmem (corrZeroToEnd hF hex) _
      (frobCorrQ hF hex p b hb) _ (aeval_frobCorrQ_zetaPoly_rev hF hex p b hb) hconj' ℓ⟩

/-- **Weil–Roquette Weight-`1` Purity for Smooth Proper Curves Over Finite Fields**:
for any smooth proper geometrically integral curve `C` over a finite field `k'` (`q' = Nat.card k'`)
and any algebraically closed algebraic extension `Ω / k'`, the pullback of the geometric `q'`-power
Frobenius on `V_ℓ(Pic(C_Ω))` is pure of weight `+1` (`‖z‖ = (q')^{1/2}`). -/
theorem curve_frobenius_isEndPureOfWeight_one {k' Ω : Type u} [Field k'] [Finite k']
    [Field Ω] [IsAlgClosed Ω] [Algebra k' Ω] [Algebra.IsAlgebraic k' Ω]
    (C : Scheme.{u}) [C.Over (Spec (.of k'))] [IsProper (C ↘ Spec (.of k'))]
    [SmoothOfRelativeDimension 1 (C ↘ Spec (.of k'))] [GeometricallyIntegral (C ↘ Spec (.of k'))]
    (p b : ℕ) [Fact p.Prime] [CharP k' p] (hb : Nat.card k' = p ^ b) (ℓ : ℕ) [Fact ℓ.Prime] :
    let s := Spec.map (CommRingCat.ofHom (algebraMap k' Ω))
    let CΩ : Scheme.{u} := pullback (C ↘ Spec (.of k')) s
    let FrobC : C ⟶ C := Scheme.qPowerFrobenius k' (C ↘ Spec (.of k')) b hb
    let FrobΩ : CΩ ⟶ CΩ := pullback.map (C ↘ Spec (.of k')) s (C ↘ Spec (.of k')) s
      FrobC (𝟙 (Spec (.of Ω))) (𝟙 (Spec (.of k'))) (by simp [FrobC]) (by simp)
    IsEndPureOfWeight (Nat.card k') 1
      ((TateModule.mapLinearMap (p := ℓ)
        (LineBundleClass.pullbackHom FrobΩ).toAdditive).baseChange ℚ_[ℓ]) := by
  intro s CΩ FrobC FrobΩ
  have _ : IsAlgClosure k' Ω := ⟨inferInstance, inferInstance⟩
  let eΩ : AlgebraicClosure k' ≃ₐ[k'] Ω := IsAlgClosure.equiv k' (AlgebraicClosure k') Ω
  let s₀ := Spec.map (CommRingCat.ofHom (algebraMap k' (AlgebraicClosure k')))
  let C₀ := pullback (C ↘ Spec (.of k')) s₀
  let Frob₀ : C₀ ⟶ C₀ := pullback.map (C ↘ Spec (.of k')) s₀ (C ↘ Spec (.of k')) s₀
    FrobC (𝟙 (Spec (.of (AlgebraicClosure k')))) (𝟙 (Spec (.of k'))) (by simp [FrobC]) (by simp)
  let eS : Spec (.of Ω) ≅ Spec (.of (AlgebraicClosure k')) :=
    Scheme.Spec.mapIso eΩ.toRingEquiv.toCommRingCatIso.op
  have heS_s : eS.hom ≫ s₀ = s := by
    change Spec.map (CommRingCat.ofHom eΩ.toRingHom) ≫ s₀ = s
    rw [← Spec.map_comp]; congr 1; apply CommRingCat.hom_ext; ext c; exact eΩ.commutes c
  have heSi_s : eS.inv ≫ s = s₀ := by
    rw [← heS_s, ← Category.assoc, eS.inv_hom_id, Category.id_comp]
  let eC_hom : CΩ ⟶ C₀ :=
    pullback.map (C ↘ Spec (.of k')) s (C ↘ Spec (.of k')) s₀ (𝟙 C) eS.hom (𝟙 _) (by simp)
      (by simpa using heS_s.symm)
  let eC_inv : C₀ ⟶ CΩ :=
    pullback.map (C ↘ Spec (.of k')) s₀ (C ↘ Spec (.of k')) s (𝟙 C) eS.inv (𝟙 _) (by simp)
      (by simpa using heSi_s.symm)
  let eC : CΩ ≅ C₀ :=
    { hom := eC_hom, inv := eC_inv,
      hom_inv_id := pullback.hom_ext (by simp [eC_hom, eC_inv]) (by simp [eC_hom, eC_inv]),
      inv_hom_id := pullback.hom_ext (by simp [eC_hom, eC_inv]) (by simp [eC_hom, eC_inv]) }
  have hcomm_C : Frob₀ ≫ eC.inv = eC.inv ≫ FrobΩ :=
    pullback.hom_ext (by simp [Frob₀, FrobΩ, eC, eC_inv]) (by simp [Frob₀, FrobΩ, eC, eC_inv])
  let pbEquiv : LineBundleClass CΩ ≃* LineBundleClass C₀ :=
    { toFun := LineBundleClass.pullback eC.inv, invFun := LineBundleClass.pullback eC.hom,
      left_inv := fun L ↦ by
        rw [LineBundleClass.pullback_comp, eC.hom_inv_id, LineBundleClass.pullback_id],
      right_inv := fun L ↦ by
        rw [LineBundleClass.pullback_comp, eC.inv_hom_id, LineBundleClass.pullback_id],
      map_mul' := LineBundleClass.pullback_mul _ }
  let ι := (TateModule.mapLinearEquiv (p := ℓ) pbEquiv.toAdditive).baseChange ℤ_[ℓ] ℚ_[ℓ] _ _
  refine (curve_frobenius_isEndPureOfWeight_one_algClosure C p b hb ℓ).of_injective_intertwiner
    ι.toLinearMap ι.injective fun v ↦ ?_
  induction v using TensorProduct.inductionOn with
  | tmul q t =>
    simp only [ι, LinearEquiv.coe_coe, LinearEquiv.baseChange_tmul, LinearMap.baseChange_tmul]
    congr 1; apply TateModule.ext; intro n; apply Subtype.ext; apply Additive.toMul.injective
    simp only [TateModule.mapLinearEquiv_apply, TateModule.mapLinearMap_apply, TateModule.proj_map,
      TateModule.levelMap_apply, AddEquiv.toAddMonoidHom_eq_coe, AddMonoidHom.coe_ofClass,
      MulEquiv.toAdditive_apply_apply, MonoidHom.toAdditive_apply_apply, toMul_ofMul,
      LineBundleClass.pullbackHom_apply]
    change LineBundleClass.pullback eC.inv (LineBundleClass.pullback FrobΩ _) =
      LineBundleClass.pullback Frob₀ (LineBundleClass.pullback eC.inv _)
    rw [LineBundleClass.pullback_comp, LineBundleClass.pullback_comp, hcomm_C]
  | add _ _ ha hb => simp only [map_add, ha, hb]

end SchemeFrobeniusAndCurves

end PaperLib.AlgebraicGeometry.Cohomology.Etale
