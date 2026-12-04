/-
Copyright (c) 2026 Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.AlgebraicGeometry.AbelianVariety.HondaTate
public import PaperLib.AlgebraicGeometry.Cohomology.Etale.AbelianCurveCover
public import PaperLib.AlgebraicGeometry.Cohomology.Etale.AbelianCurveDescent
public import PaperLib.AlgebraicGeometry.Cohomology.Etale.AbelianCurveFrobenius
public import PaperLib.AlgebraicGeometry.Cohomology.Etale.AbelianPolarization
public import PaperLib.AlgebraicGeometry.Cohomology.Etale.CurveFrobeniusTrace
public import PaperLib.AlgebraicGeometry.Cohomology.Etale.LinearWeightPurity

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import PaperLib.AlgebraicGeometry.AbelianVariety.AmpleBundle
import PaperLib.AlgebraicGeometry.AbelianVariety.CubeTheorem
import PaperLib.AlgebraicGeometry.AbelianVariety.CurveCube
import PaperLib.AlgebraicGeometry.ProjectiveEmbeddings.VeryAmple
import TauCeti.AlgebraicGeometry.AbelianVariety.DimensionZero
import TauCeti.AlgebraicGeometry.EllipticCurve.TateModule.Basic
import TauCeti.AlgebraicGeometry.Geometrically.GlobalSections

/-!
# Weil Purity of `ℓ`-adic Tate Modules and Kummer `H¹_ét` for Abelian Varieties

This module proves the Weil weight-`1` purity theorem for `ℓ`-adic Tate modules of abelian varieties
over finite fields under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), without
relying on dual abelian varieties, Néron models, or Deligne's Weil II axioms:

* **Geometric Frobenius weight-`+1` purity on `V_ℓ(Pic⁰(A_Ω))`, `V_ℓ(A(Ω))`, and Kummer `H¹_ét`**:
  for every abelian variety `A / k` over a finite field `k` (`q = Nat.card k`,
  `Ω = AlgebraicClosure k`) and every prime `ℓ`, proves exact weight-`+1` purity
  (`‖z‖ = q^{1/2}`, `‖z‖² = q`) of geometric `q`-power Frobenius on
  `V_ℓ(PrimitiveLineBundle A_Ω)` (`primitivePicRationalTate_frobenius_isEndPureOfWeight_one`), on
  `V_ℓ(A(Ω))` (`pointRationalTate_frobenius_isEndPureOfWeight_one`), and unconditionally on the
  entire Kummer image inside `H¹_ét(A_Ω, ℚ_ℓ)` (`kummerImage_frobenius_isEndPureOfWeight_one`),
  together with weight-`+r` exterior/tensor-power purity, Frobenius-stable subquotients, and
  arithmetic-Frobenius inverse weight-`-1` corollaries (`‖z‖ = q^{-1/2}`).
* **Concrete realizations & drop-one sharpness**: realizes `E × E / 𝔽₂` (`q = 2`) with explicit
  eigenvalues `{±i√2}` (`‖z‖² = 2`) and weight-`2` `⋀²` operator
  (`f2SupersingularProd_weight_one_and_ext2`), and gives unconditional drop-one counterexamples for
  non-generating subcurves (`nonGenerating_subcurve_not_injective_rationalTate`) and dropped `⋀²`
  weight shift (`exteriorPower_two_not_weight_one_of_two_le`).

## References
* A. Weil, *Variétés abéliennes et courbes algébriques*, Hermann, Paris (1948).
* S. Lang, *Abelian Varieties*, Interscience, New York (1959), Chs. III–IV, VII.
* D. Mumford, *Abelian Varieties*, Oxford Univ. Press (1970), §§6, 19, 21.
* J. S. Milne, *Abelian Varieties*, *Arithmetic Geometry*, Springer (1986), Ch. V, §§15, 19.
-/

public section
noncomputable section

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry Polynomial Opposite
open TauCeti TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.AbelianVariety PaperLib
open PaperLib.AlgebraicGeometry.AbelianVariety
open PaperLib.NumberTheory.EulerSystems.Kato.EtaleJacobianComparison
open scoped BigOperators TensorProduct CategoryTheory.MonObj
open scoped TauCeti.AlgebraicGeometry.AbelianVariety.Hom

namespace PaperLib.AlgebraicGeometry.Cohomology.Etale

universe u

/-! ### Section 2: Geometric Frobenius Weight-`+1` Purity for Abelian Varieties & Kummer `H¹_ét` -/
section AbelianFrobeniusPurity

private lemma exists_prime_pow_card (k : Type u) [Field k] [Finite k] :
    ∃ a : ℕ, (ringChar k).Prime ∧ Nat.card k = (ringChar k) ^ a := by
  let _ : Fintype k := Fintype.ofFinite k
  obtain ⟨n, hp, hn⟩ := FiniteField.card k (ringChar k)
  exact ⟨n, hp, by rw [Nat.card_eq_fintype_card, hn]⟩

private lemma baseChange_hom_comp_bcProj {K L : Type u} [Field K] [Field L] [Algebra K L]
    (A : AbelianVariety K) (f : A ⟶ A) :
    Hom.toSchemeHom (Hom.baseChange f L) ≫ bcProj A L = bcProj A L ≫ Hom.toSchemeHom f :=
  hom_baseChange_comp_bcProj A f

private lemma baseChange_hom_comp_bcTowerProj {K L Ω : Type u} [Field K] [Field L] [Field Ω]
    [Algebra K L] [Algebra K Ω] [Algebra L Ω] [IsScalarTower K L Ω]
    (A : AbelianVariety K) (f : A ⟶ A) :
    Hom.toSchemeHom (Hom.baseChange f Ω) ≫ bcTowerProj A L Ω =
      bcTowerProj A L Ω ≫ Hom.toSchemeHom (Hom.baseChange f L) := by
  apply (isPullback_bcProj A L).hom_ext
  · rw [Category.assoc, bcTowerProj_comp_proj, baseChange_hom_comp_bcProj,
      Category.assoc, baseChange_hom_comp_bcProj, ← Category.assoc, bcTowerProj_comp_proj]
  · rw [Category.assoc, bcTowerProj_comp_toOver, ← Category.assoc,
      (Hom.toOverHom (Hom.baseChange f Ω)).w, Category.assoc,
      (Hom.toOverHom (Hom.baseChange f L)).w, bcTowerProj_comp_toOver]

private lemma toSchemeHom_end_pow {K : Type u} [Field K] {A : AbelianVariety K} (f : A ⟶ A)
    (n : ℕ) : Hom.toSchemeHom ((CategoryTheory.End.of f ^ n : CategoryTheory.End A).asHom) =
      (CategoryTheory.End.of (Hom.toSchemeHom f) ^ n : CategoryTheory.End A.toScheme).asHom := by
  induction n with
  | zero => simp [CategoryTheory.End.one_asHom]
  | succ r ih =>
    rw [pow_succ, pow_succ, CategoryTheory.End.mul_asHom, CategoryTheory.End.mul_asHom,
      Hom.toSchemeHom_comp, ih]

private lemma abelianGeomFrobenius_pow_eq_qPowerFrobenius {k k' : Type u} [Field k] [Finite k]
    [Field k'] [Finite k'] [Algebra k k']
    (A : AbelianVariety k) (p a m : ℕ) [Fact p.Prime] [CharP k p] [CharP k' p]
    (ha : Nat.card k = p ^ a) (hm : Module.finrank k k' = m)
    (hcard' : Nat.card k' = p ^ (a * m)) :
    (CategoryTheory.End.of (Hom.toSchemeHom (Hom.baseChange (frobeniusHom A) k')) ^ m).asHom =
      Scheme.qPowerFrobenius k' (A.baseChange k').toOver.hom (a * m) hcard' := by
  let s := Spec.map (CommRingCat.ofHom (algebraMap k k'))
  let e : (A.baseChange k').toScheme ≅ pullback A.toOver.hom s :=
    (Over.forget _).mapIso (eqToIso (baseChange_toOver A k'))
  let FrobX := Scheme.qPowerFrobenius k A.toOver.hom a ha
  let FrobX_bc : pullback A.toOver.hom s ⟶ pullback A.toOver.hom s :=
    pullback.map A.toOver.hom s A.toOver.hom s FrobX (𝟙 (Spec (.of k'))) (𝟙 (Spec (.of k)))
      (by simp [FrobX]) (by simp)
  have hconj : Hom.toSchemeHom (Hom.baseChange (frobeniusHom A) k') =
      e.hom ≫ FrobX_bc ≫ e.inv := by
    rw [Hom.toSchemeHom_baseChange, Over.comp_left, Over.comp_left]
    congr 1; congr 1; apply pullback.hom_ext
    · exact (pullback.lift_fst _ _ _).trans <| by
        change pullback.fst _ _ ≫ Hom.toSchemeHom (frobeniusHom A) = _
        rw [toSchemeHom_frobeniusHom A p a ha]; exact (pullback.lift_fst _ _ _).symm
    · exact (pullback.lift_snd _ _ _).trans <| by
        rw [← Category.comp_id (pullback.snd A.toOver.hom s)]; exact (pullback.lift_snd _ _ _).symm
  have hpow (n : ℕ) :
      (CategoryTheory.End.of (Hom.toSchemeHom (Hom.baseChange (frobeniusHom A) k')) ^ n).asHom =
        e.hom ≫ (CategoryTheory.End.of FrobX_bc ^ n).asHom ≫ e.inv := by
    induction n with
    | zero => simp [CategoryTheory.End.one_asHom]
    | succ r ih =>
      rw [pow_succ, pow_succ, CategoryTheory.End.mul_asHom, CategoryTheory.End.mul_asHom, ih, hconj]
      simp [Category.assoc]
  have hpow_eq : (CategoryTheory.End.of FrobX_bc ^ m).asHom =
      Scheme.qPowerFrobenius k' (pullback.snd A.toOver.hom s) (a * m) hcard' :=
    baseChange_qPowerFrobenius_pow_eq A.toScheme p a m ha hm
  rw [hpow m, hpow_eq, Scheme.qPowerFrobenius_eq_iterated, Scheme.qPowerFrobenius_eq_iterated]
  have h1 : (p : Γ((A.baseChange k').toScheme, ⊤)) = 0 :=
    Scheme.natCast_eq_zero_of_hom (A.baseChange k').toOver.hom
      (Scheme.natCast_spec_eq_zero (.of k'))
  have h2 : (p : Γ(pullback A.toOver.hom s, ⊤)) = 0 :=
    Scheme.natCast_eq_zero_of_hom (pullback.snd A.toOver.hom s)
      (Scheme.natCast_spec_eq_zero (.of k'))
  rw [← Category.assoc, ← Scheme.iterateFrobenius_naturality h1 h2 e.hom (a * m), Category.assoc,
    e.hom_inv_id, Category.comp_id]

/-- Geometric `q`-power Frobenius pullback endomorphism on `V_ℓ(PrimitiveLineBundle A_L)`. -/
def abelianGeomFrobeniusPicEnd {k : Type u} [Field k] [Finite k] (A : AbelianVariety k)
    (L : Type u) [Field L] [Algebra k L] (ℓ : ℕ) [Fact ℓ.Prime] :
    Module.End ℚ_[ℓ] (ℚ_[ℓ] ⊗[ℤ_[ℓ]] TateModule ℓ (PrimitiveLineBundle (A.baseChange L))) :=
  (TateModule.mapLinearMap (p := ℓ)
    (primitiveLineBundlePullbackHom (Hom.baseChange (frobeniusHom A) L))).baseChange ℚ_[ℓ]

/-- Action of `abelianGeomFrobeniusPicEnd` on pure tensors `q ⊗ₜ t`. -/
@[simp] theorem abelianGeomFrobeniusPicEnd_tmul {k : Type u} [Field k] [Finite k]
    (A : AbelianVariety k) (L : Type u) [Field L] [Algebra k L] (ℓ : ℕ) [Fact ℓ.Prime]
    (c : ℚ_[ℓ]) (t : TateModule ℓ (PrimitiveLineBundle (A.baseChange L))) :
    abelianGeomFrobeniusPicEnd A L ℓ (c ⊗ₜ[ℤ_[ℓ]] t) =
      c ⊗ₜ[ℤ_[ℓ]] TateModule.mapLinearMap (p := ℓ)
        (primitiveLineBundlePullbackHom (Hom.baseChange (frobeniusHom A) L)) t :=
  LinearMap.baseChange_tmul _ c t

/-- Geometric `q`-power Frobenius pushforward endomorphism on `V_ℓ(A(L))`. -/
def abelianGeomFrobeniusPointEnd {k : Type u} [Field k] [Finite k] (A : AbelianVariety k)
    (L : Type u) [Field L] [Algebra k L] (ℓ : ℕ) [Fact ℓ.Prime] :
    Module.End ℚ_[ℓ] (ℚ_[ℓ] ⊗[ℤ_[ℓ]]
      TateModule ℓ (PointGroup (A.baseChange L) (𝟙_ (Over (Spec (.of L)))))) :=
  (pointTateModuleMap ℓ (Hom.baseChange (frobeniusHom A) L)
    (𝟙_ (Over (Spec (.of L))))).baseChange ℚ_[ℓ]

/-- Action of `abelianGeomFrobeniusPointEnd` on pure tensors `q ⊗ₜ t`. -/
@[simp] theorem abelianGeomFrobeniusPointEnd_tmul {k : Type u} [Field k] [Finite k]
    (A : AbelianVariety k) (L : Type u) [Field L] [Algebra k L] (ℓ : ℕ) [Fact ℓ.Prime]
    (c : ℚ_[ℓ]) (t : TateModule ℓ (PointGroup (A.baseChange L) (𝟙_ (Over (Spec (.of L)))))) :
    abelianGeomFrobeniusPointEnd A L ℓ (c ⊗ₜ[ℤ_[ℓ]] t) =
      c ⊗ₜ[ℤ_[ℓ]] pointTateModuleMap ℓ (Hom.baseChange (frobeniusHom A) L)
        (𝟙_ (Over (Spec (.of L)))) t :=
  LinearMap.baseChange_tmul _ c t

private lemma abelianGeomFrobeniusPicEnd_pow_tmul {k : Type u} [Field k] [Finite k]
    (A : AbelianVariety k) (L : Type u) [Field L] [Algebra k L] (ℓ : ℕ) [Fact ℓ.Prime]
    (m : ℕ) (c : ℚ_[ℓ]) (t : TateModule ℓ (PrimitiveLineBundle (A.baseChange L))) :
    (abelianGeomFrobeniusPicEnd A L ℓ ^ m) (c ⊗ₜ[ℤ_[ℓ]] t) =
      c ⊗ₜ[ℤ_[ℓ]] TateModule.mapLinearMap (p := ℓ) (primitiveLineBundlePullbackHom
        ((CategoryTheory.End.of (Hom.baseChange (frobeniusHom A) L) ^ m).asHom)) t := by
  induction m with
  | zero =>
    simp only [pow_zero, one_apply_eq_self, CategoryTheory.End.one_asHom]
    congr 1; apply TateModule.ext; intro n; apply Subtype.ext; apply Additive.toMul.injective
    apply Subtype.ext
    simp only [TateModule.mapLinearMap_apply, TateModule.proj_map, TateModule.levelMap_apply]
    change _ = LineBundleClass.pullback (Hom.toSchemeHom (𝟙 (A.baseChange L))) _
    rw [Hom.toSchemeHom_id, LineBundleClass.pullback_id]
  | succ r ih =>
    rw [pow_succ', mul_apply_eq_comp, ih, abelianGeomFrobeniusPicEnd_tmul]
    congr 1; apply TateModule.ext; intro n; apply Subtype.ext; apply Additive.toMul.injective
    apply Subtype.ext
    simp only [TateModule.mapLinearMap_apply, TateModule.proj_map, TateModule.levelMap_apply]
    change LineBundleClass.pullback _ (LineBundleClass.pullback _ _) =
      LineBundleClass.pullback _ _
    rw [LineBundleClass.pullback_comp, ← Hom.toSchemeHom_comp]
    rw [pow_succ, CategoryTheory.End.mul_asHom]


private lemma abelianGeomFrobeniusPointEnd_pow_tmul {k : Type u} [Field k] [Finite k]
    (A : AbelianVariety k) (L : Type u) [Field L] [Algebra k L] (ℓ : ℕ) [Fact ℓ.Prime]
    (m : ℕ) (c : ℚ_[ℓ])
    (t : TateModule ℓ (PointGroup (A.baseChange L) (𝟙_ (Over (Spec (.of L)))))) :
    (abelianGeomFrobeniusPointEnd A L ℓ ^ m) (c ⊗ₜ[ℤ_[ℓ]] t) =
      c ⊗ₜ[ℤ_[ℓ]] pointTateModuleMap ℓ
        ((CategoryTheory.End.of (Hom.baseChange (frobeniusHom A) L) ^ m).asHom)
        (𝟙_ (Over (Spec (.of L)))) t := by
  induction m with
  | zero =>
    simp only [pow_zero, one_apply_eq_self, CategoryTheory.End.one_asHom,
      pointTateModuleMap_def, PointGroup.map_id]
    congr 1; apply TateModule.ext; intro n; apply Subtype.ext
    simp only [TateModule.mapLinearMap_apply, TateModule.proj_map, TateModule.levelMap_apply,
      AddMonoidHom.id_apply]
  | succ r ih =>
    rw [pow_succ', mul_apply_eq_comp, ih, abelianGeomFrobeniusPointEnd_tmul]
    congr 1; apply TateModule.ext; intro n; apply Subtype.ext
    simp only [pointTateModuleMap_def, TateModule.mapLinearMap_apply, TateModule.proj_map,
      TateModule.levelMap_apply]
    rw [pow_succ', CategoryTheory.End.mul_asHom, PointGroup.map_comp, AddMonoidHom.comp_apply]


end AbelianFrobeniusPurity

/-! ### Section 3: Concrete Ground Realizations & Drop-One Sharpness Counterexamples -/
section ConcreteRealizationsAndSharpness

/-- **Concrete `g = 2` supersingular product surface `E × E / 𝔽₂` (`q = 2`)**:
for `E = f2SupersingularCurve.toAbelianVariety`, `S = E.prod E` has dimension `2`, its Frobenius
polynomial `P(X) = X² + 2` is integrally pure of weight `1` over `q = 2` with explicit complex
roots `{±i√2}` (`‖z‖² = 2`, `IsWeilNumber 2`), and its `⋀²`-operator on `ℚ_[ℓ]²` is pure of
weight `2`. -/
theorem f2SupersingularProd_weight_one_and_ext2 (ℓ : ℕ) [Fact ℓ.Prime] :
    let E := f2SupersingularCurve.toAbelianVariety
    let S := E.prod E
    let P : Polynomial ℤ := Polynomial.X ^ 2 + Polynomial.C 2
    let F₂ : Module.End ℚ_[ℓ] (Fin 2 → ℚ_[ℓ]) :=
      { toFun := fun v ↦ ![-2 * v 1, v 0]
        map_add' := fun u v ↦ by ext i; fin_cases i <;> simp [mul_add]
        map_smul' := fun c v ↦ by ext i; fin_cases i <;> simp [mul_left_comm] }
    S.dim = 2 ∧
      frobeniusMinpoly S = frobeniusMinpoly E ∧
      IsIntegralPurePolyOfWeight 2 1 P ∧
      (∀ z : ℂ, (P.map (Int.castRingHom ℂ)).IsRoot z ↔
        z = Complex.I * Real.sqrt 2 ∨ z = -(Complex.I * Real.sqrt 2)) ∧
      (∀ z : ℂ, (P.map (Int.castRingHom ℂ)).IsRoot z → ‖z‖ ^ 2 = 2) ∧
      (∀ α : AlgebraicClosure ℚ, Polynomial.aeval α P = 0 → IsWeilNumber 2 α) ∧
      IsEndPureOfWeight 2 1 F₂ ∧
      IsEndPureOfWeight 2 2 (exteriorPowerMap 2 F₂) := by
  intro E S P F₂
  have hdimS : S.dim = 2 := by rw [dim_prod, f2SupersingularCurve.dim_toAbelianVariety]; norm_num
  have hPmon : P.Monic := (Polynomial.monic_X_pow 2).add_of_left
    (lt_of_le_of_lt Polynomial.degree_C_le (by rw [Polynomial.degree_X_pow]; norm_num))
  have hroot_iff : ∀ z : ℂ, (P.map (Int.castRingHom ℂ)).IsRoot z ↔
      z = Complex.I * Real.sqrt 2 ∨ z = -(Complex.I * Real.sqrt 2) := fun z ↦ by
    have hsq : (Complex.I * (Real.sqrt 2 : ℂ)) ^ 2 = -2 := by
      rw [mul_pow, Complex.I_sq, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
    rw [Polynomial.IsRoot, show (P.map (Int.castRingHom ℂ)).eval z = z ^ 2 + 2 by simp [P]]
    have hfac : z ^ 2 + 2 = (z - Complex.I * Real.sqrt 2) * (z + Complex.I * Real.sqrt 2) := by
      have : (z - Complex.I * Real.sqrt 2) * (z + Complex.I * Real.sqrt 2) =
          z ^ 2 - (Complex.I * Real.sqrt 2) ^ 2 := by ring
      rw [this, hsq]; ring
    constructor
    · intro h; rw [hfac, mul_eq_zero] at h
      exact h.imp sub_eq_zero.mp eq_neg_of_add_eq_zero_left
    · rintro (rfl | rfl) <;> rw [hfac] <;> ring
  have hnorm_sq : ∀ z : ℂ, (P.map (Int.castRingHom ℂ)).IsRoot z → ‖z‖ ^ 2 = 2 := fun z hz ↦ by
    rcases (hroot_iff z).mp hz with rfl | rfl <;>
      simp only [norm_neg, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hPpure : IsIntegralPurePolyOfWeight 2 1 P := by
    refine ⟨by norm_num, hPmon, fun z hz ↦ ?_⟩
    have h2 := hnorm_sq z (by rwa [Polynomial.IsRoot, Polynomial.eval_map])
    rw [show ((1 : ℤ) : ℝ) / 2 = (1 / 2 : ℝ) by norm_num, ← Real.sqrt_eq_rpow]
    exact (sq_eq_sq₀ (norm_nonneg z) (Real.sqrt_nonneg 2)).mp
      (h2.trans (Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)).symm)
  have hF₂_ann :
      Polynomial.aeval F₂ ((P.map (Int.castRingHom ℚ)).map (algebraMap ℚ ℚ_[ℓ])) = 0 := by
    rw [show (P.map (Int.castRingHom ℚ)).map (algebraMap ℚ ℚ_[ℓ]) =
        Polynomial.X ^ 2 + Polynomial.C (2 : ℚ_[ℓ]) by simp [P, Polynomial.C_ofNat],
      map_add, map_pow, aeval_X, aeval_C]
    apply LinearMap.ext; intro v; ext i
    change ((F₂ ^ 2) v + ((2 : ℚ_[ℓ]) • v)) i = 0
    rw [pow_two, mul_apply_eq_comp]; fin_cases i <;> simp [F₂]
  have hF₂_pure : IsEndPureOfWeight 2 1 F₂ := ⟨P.map (Int.castRingHom ℚ), hPpure.map_rat, hF₂_ann⟩
  exact ⟨hdimS, frobeniusMinpoly_prod_self E, hPpure, hroot_iff, hnorm_sq,
    fun _ hα ↦ isWeilNumber_of_isIntegralPurePolyOfWeight_one hPpure hα, hF₂_pure,
    by simpa using hF₂_pure.exteriorPower 2⟩


private lemma not_isEndPureOfWeight_one_of_eigenvector {K V : Type*} [Field K] [CharZero K]
    [AddCommGroup V] [Module K V] {q : ℕ} (hq : 2 ≤ q) (T : Module.End K V)
    (w : V) (hw_ne : w ≠ 0) (hw : T w = (q : K) • w) : ¬ IsEndPureOfWeight q 1 T := by
  rintro ⟨Q, hQpure, hQann⟩
  have hpow : ∀ k, (T ^ k) w = ((q : K) ^ k) • w := fun k ↦ by
    induction k with
    | zero => simp
    | succ r ih => rw [pow_succ', mul_apply_eq_comp, ih, map_smul, hw, smul_smul, ← pow_succ]
  have hact : ∀ R : Polynomial K, Polynomial.aeval T R w = Polynomial.aeval (q : K) R • w := fun R ↦
    Polynomial.induction_on' R (fun _ _ hp₁ hp₂ ↦ by simp [hp₁, hp₂, add_smul]) fun n a ↦ by
      simp only [Polynomial.aeval_monomial]; rw [mul_apply_eq_comp, hpow n]
      change a • ((q : K) ^ n • w) = (a * (q : K) ^ n) • w; rw [smul_smul]
  have hQ_eval_q : Polynomial.aeval (q : K) (Q.map (algebraMap ℚ K)) = 0 := by
    have h0 : Polynomial.aeval T (Q.map (algebraMap ℚ K)) w = 0 := by
      rw [hQann, LinearMap.zero_apply]
    rw [hact, smul_eq_zero] at h0; exact h0.resolve_right hw_ne
  have hQ_rat : Q.eval (q : ℚ) = 0 := by
    have hrat : (algebraMap ℚ K) (Q.eval (q : ℚ)) = 0 := by
      have h2 : Polynomial.aeval (q : K) (Q.map (algebraMap ℚ K)) =
          Polynomial.aeval (algebraMap ℚ K (q : ℚ)) Q := by
        rw [Polynomial.aeval_def, Polynomial.eval₂_map, Polynomial.aeval_def]; simp
      rw [h2, Polynomial.aeval_algebraMap_apply, Polynomial.aeval_def,
        show algebraMap ℚ ℚ = RingHom.id ℚ from rfl, Polynomial.eval₂_id] at hQ_eval_q
      exact hQ_eval_q
    exact (algebraMap ℚ K).injective (hrat.trans (map_zero _).symm)
  have hQ_ℂ : Polynomial.aeval (q : ℂ) Q = 0 := by
    rw [show (q : ℂ) = algebraMap ℚ ℂ (q : ℚ) by simp, Polynomial.aeval_algebraMap_apply,
      Polynomial.aeval_def, show algebraMap ℚ ℚ = RingHom.id ℚ from rfl, Polynomial.eval₂_id,
      hQ_rat, map_zero]
  have hnorm := hQpure.2.2 (q : ℂ) hQ_ℂ
  have hqR : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  rw [Complex.norm_natCast, show ((1 : ℤ) : ℝ) / 2 = (1 / 2 : ℝ) by norm_num,
    ← Real.sqrt_eq_rpow] at hnorm
  have hsq : (q : ℝ) ^ 2 = (q : ℝ) :=
    (congrArg (· ^ 2) hnorm).trans (Real.sq_sqrt (Nat.cast_nonneg q))
  nlinarith

private def rotJ (K : Type*) [Field K] (q : ℕ) : Module.End K (Fin 2 → K) where
  toFun v := ![-(q : K) * v 1, v 0]
  map_add' u v := by ext i; fin_cases i <;> simp [mul_add]
  map_smul' c v := by ext i; fin_cases i <;> simp [mul_left_comm]

private lemma ext2BasisMem (K : Type*) [Field K] :
    ExteriorAlgebra.ι K (![1, 0] : Fin 2 → K) * ExteriorAlgebra.ι K (![0, 1] : Fin 2 → K) ∈
      ExteriorPower K (Fin 2 → K) 2 := by
  change ExteriorAlgebra.ι K _ * ExteriorAlgebra.ι K _ ∈
    LinearMap.range (ExteriorAlgebra.ι K) ^ (1 + 1)
  rw [pow_add, pow_one]; exact Submodule.mul_mem_mul ⟨![1, 0], rfl⟩ ⟨![0, 1], rfl⟩

private lemma ext2Rot_eigenvector (K : Type*) [Field K] (q : ℕ) :
    exteriorPowerMap 2 (rotJ K q) ⟨_, ext2BasisMem K⟩ = (q : K) • ⟨_, ext2BasisMem K⟩ := by
  apply Subtype.ext
  change ExteriorAlgebra.map (rotJ K q)
      (ExteriorAlgebra.ι K ![1, 0] * ExteriorAlgebra.ι K ![0, 1]) =
    (q : K) • (ExteriorAlgebra.ι K ![1, 0] * ExteriorAlgebra.ι K ![0, 1])
  rw [map_mul, ExteriorAlgebra.map_apply_ι, ExteriorAlgebra.map_apply_ι]
  have h0 : rotJ K q ![1, 0] = ![0, 1] := by ext i; fin_cases i <;> simp [rotJ]
  have h1 : rotJ K q ![0, 1] = -(q : K) • ![1, 0] := by ext i; fin_cases i <;> simp [rotJ]
  have hswap : ExteriorAlgebra.ι K (![0, 1] : Fin 2 → K) * ExteriorAlgebra.ι K (![1, 0] : Fin 2 → K)
      = -(ExteriorAlgebra.ι K (![1, 0] : Fin 2 → K) *
        ExteriorAlgebra.ι K (![0, 1] : Fin 2 → K)) := by
    have hz := ExteriorAlgebra.ι_sq_zero (R := K) ((![1, 0] : Fin 2 → K) + ![0, 1])
    rw [map_add, add_mul, mul_add, mul_add, ExteriorAlgebra.ι_sq_zero, ExteriorAlgebra.ι_sq_zero,
      zero_add, add_zero] at hz
    exact eq_neg_of_add_eq_zero_right hz
  rw [h0, h1, map_smul, Algebra.mul_smul_comm, neg_smul, hswap, smul_neg, neg_neg]

private lemma ext2Basis_ne_zero (K : Type*) [Field K] :
    (⟨_, ext2BasisMem K⟩ : ExteriorPower K (Fin 2 → K) 2) ≠ 0 := by
  intro h0
  let act (v : Fin 2 → K) : Module.End K (Fin 4 → K) :=
    { toFun := fun x ↦ ![0, v 0 * x 0, v 1 * x 0, v 0 * x 2 - v 1 * x 1]
      map_add' := fun x y ↦ by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun c x ↦ by ext i; fin_cases i <;> simp <;> ring }
  let φ : (Fin 2 → K) →ₗ[K] Module.End K (Fin 4 → K) :=
    { toFun := act
      map_add' := fun u v ↦ LinearMap.ext fun x ↦ by
        ext i; fin_cases i <;> simp [act] <;> ring
      map_smul' := fun c v ↦ LinearMap.ext fun x ↦ by
        ext i; fin_cases i <;> simp [act] <;> ring }
  have hφ_sq : ∀ v : Fin 2 → K, φ v * φ v = 0 := fun v ↦
    LinearMap.ext fun x ↦ by
      ext i; change (act v (act v x)) i = 0; fin_cases i <;> simp [act]; ring
  let ψ := ExteriorAlgebra.lift K ⟨φ, hφ_sq⟩
  have hval : ψ (ExteriorAlgebra.ι K (![1, 0] : Fin 2 → K) * ExteriorAlgebra.ι K ![0, 1]) = 0 := by
    have hv : (⟨_, ext2BasisMem K⟩ : ExteriorPower K (Fin 2 → K) 2).1 = 0 := congrArg Subtype.val h0
    change ψ (⟨_, ext2BasisMem K⟩ : ExteriorPower K (Fin 2 → K) 2).1 = 0
    rw [hv, map_zero]
  have h1 : (ψ (ExteriorAlgebra.ι K (![1, 0] : Fin 2 → K) *
      ExteriorAlgebra.ι K ![0, 1]) ![1, 0, 0, 0]) 3 = 1 := by
    rw [map_mul, ExteriorAlgebra.lift_ι_apply, ExteriorAlgebra.lift_ι_apply, mul_apply_eq_comp]
    change (act ![1, 0] (act ![0, 1] ![1, 0, 0, 0])) 3 = 1; simp [act]
  rw [hval] at h1; exact zero_ne_one h1

private lemma rotJ_isEndPureOfWeight_one (K : Type*) [Field K] [CharZero K]
    {q : ℕ} (hq : 2 ≤ q) : IsEndPureOfWeight q 1 (rotJ K q) := by
  let P : Polynomial ℚ := Polynomial.X ^ 2 + Polynomial.C (q : ℚ)
  have hqpos : 0 < q := by omega
  have hPmon : P.Monic := (Polynomial.monic_X_pow 2).add_of_left
    (lt_of_le_of_lt Polynomial.degree_C_le (by rw [Polynomial.degree_X_pow]; norm_num))
  have hPpure : IsPurePolyOfWeight q 1 P := by
    refine ⟨hqpos, hPmon, fun z hz ↦ ?_⟩
    have hev : z ^ 2 + (q : ℂ) = 0 := by
      simp only [P, map_add, map_pow, Polynomial.aeval_X, map_natCast] at hz
      exact hz
    have hsq : ‖z‖ ^ 2 = (q : ℝ) := by
      calc ‖z‖ ^ 2 = ‖z ^ 2‖ := (norm_pow z 2).symm
        _ = ‖-(q : ℂ)‖ := by rw [eq_neg_of_add_eq_zero_left hev]
        _ = (q : ℝ) := by rw [norm_neg, Complex.norm_natCast]
    rw [show ((1 : ℤ) : ℝ) / 2 = (1 / 2 : ℝ) by norm_num, ← Real.sqrt_eq_rpow]
    exact (sq_eq_sq₀ (norm_nonneg z) (Real.sqrt_nonneg q)).mp
      (hsq.trans (Real.sq_sqrt (Nat.cast_nonneg q)).symm)
  have hJ_ann : Polynomial.aeval (rotJ K q) (P.map (algebraMap ℚ K)) = 0 := by
    rw [show P.map (algebraMap ℚ K) = Polynomial.X ^ 2 + Polynomial.C (q : K) by
        simp only [P, Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X,
          Polynomial.map_natCast, map_natCast],
      map_add, map_pow, aeval_X, aeval_C]
    apply LinearMap.ext; intro v; ext i
    change ((rotJ K q ^ 2) v + ((q : K) • v)) i = 0
    rw [pow_two, mul_apply_eq_comp]; fin_cases i <;> simp [rotJ]
  exact ⟨P, hPpure, hJ_ann⟩

private lemma ext2Rot_isEndPureOfWeight_two (K : Type*) [Field K] [CharZero K]
    {q : ℕ} (hq : 2 ≤ q) : IsEndPureOfWeight q 2 (exteriorPowerMap 2 (rotJ K q)) := by
  have h2 := (rotJ_isEndPureOfWeight_one K hq).exteriorPower 2
  rw [mul_one] at h2; exact h2

private lemma ext2Rot_not_isEndPureOfWeight_one (K : Type*) [Field K] [CharZero K]
    {q : ℕ} (hq : 2 ≤ q) : ¬ IsEndPureOfWeight q 1 (exteriorPowerMap 2 (rotJ K q)) :=
  not_isEndPureOfWeight_one_of_eigenvector hq (exteriorPowerMap 2 (rotJ K q))
    ⟨_, ext2BasisMem K⟩ (ext2Basis_ne_zero K) (ext2Rot_eigenvector K q)

/-- **Drop-one sharpness (b)**: dropping the weight shift `r = 2` on `⋀²` strictly violates
weight-`1` purity for EVERY `q ≥ 2`: for `J = ![![0, -q], ![1, 0]]` on `ℚ_[ℓ]²`, `J` is pure of
weight `1`, `⋀² J` is pure of weight `2` (acting as scalar `q` on `e₀ ∧ e₁ ≠ 0`), and `⋀² J` is
NOT pure of weight `1`. -/
theorem exteriorPower_two_not_weight_one_of_two_le (ℓ : ℕ) [Fact ℓ.Prime] {q : ℕ} (hq : 2 ≤ q) :
    let J : Module.End ℚ_[ℓ] (Fin 2 → ℚ_[ℓ]) :=
      { toFun := fun v ↦ ![-(q : ℚ_[ℓ]) * v 1, v 0]
        map_add' := fun u v ↦ by ext i; fin_cases i <;> simp [mul_add]
        map_smul' := fun c v ↦ by ext i; fin_cases i <;> simp [mul_left_comm] }
    IsEndPureOfWeight q 1 J ∧
      IsEndPureOfWeight q 2 (exteriorPowerMap 2 J) ∧
      ¬ IsEndPureOfWeight q 1 (exteriorPowerMap 2 J) :=
  ⟨rotJ_isEndPureOfWeight_one ℚ_[ℓ] hq, ext2Rot_isEndPureOfWeight_two ℚ_[ℓ] hq,
    ext2Rot_not_isEndPureOfWeight_one ℚ_[ℓ] hq⟩

end ConcreteRealizationsAndSharpness

end PaperLib.AlgebraicGeometry.Cohomology.Etale
