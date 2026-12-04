module

public import Mathlib.FieldTheory.AlgebraicClosure
public import Mathlib.FieldTheory.IsSepClosed
public import PaperLib.NumberTheory.GaloisRepresentation.ModularNewform.TateFieldPoints
public import PaperLib.NumberTheory.GaloisRepresentation.ModularNewform.VeluQuotientSpan
public import TauCeti.FieldTheory.FunctionField.Basic

import all PaperLib.NumberTheory.GaloisRepresentation.ModularNewform.SimCurveBase
import all PaperLib.NumberTheory.GaloisRepresentation.ModularNewform.TateFieldPoints
import all PaperLib.NumberTheory.GaloisRepresentation.ModularNewform.VeluQuotientSpan
import all TauCeti.AlgebraicGeometry.ModularCurve.YOne
import Mathlib.Algebra.Ring.ULift
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.RingTheory.TensorProduct.Basic
import TauCeti.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.Torsion.Integral
import TauCeti.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.ZSMul

/-!
# Algebraic, Torsion-Coordinate, and Galois Descent Helpers for Modular Curves

This module collects standalone algebraic, scheme-theoretic, elliptic-curve, and Galois-theoretic
helper theorems used in the construction of algebraic Hecke correspondences and dual-isogeny
involutions, under standard Lean axioms:

1. **Affine products and Tate-parameter generation**: `prodSpecIso` identifies
   `Spec R ⨯ Spec S ≅ Spec (R ⊗[ℤ] S)`, and `y1Ring_isAlgebraic_of_tate` deduces that a
   `k`-algebra map `Y1Ring k M →ₐ[k] L` sends every coordinate-ring element to an algebraic
   element over `k` once the universal Tate parameters `yOneTateA` and `yOneTateB` map to
   algebraic elements.
2. **Transcendence and torsion algebraicity**: `isAlgebraic_of_not_injective_of_isFunctionField`
   shows any non-injective `k`-algebra map out of a domain whose fraction field is a one-variable
   function field has purely algebraic image; `isAlgebraic_coords_of_torsion` proves that the
   affine coordinates of any nonzero torsion point on an elliptic Tate normal form with algebraic
   coefficients are algebraic.
3. **Galois towers and isogeny base-change transport**: `isGalois_of_isSepClosure`,
   `exists_ringHom_extend_to_algClosure`, `exists_unit_zmod_smul_eq`, `nsmul_eq_of_modEq`,
   `pointCast_mapAlong`, `pointMap_map_comp_eq`, `variableChangeIsogeny_one_eq_id`,
   `isogeny_map_map_eq_of_comp`, and `ker_variableChangeIsogeny_comp_veluIsogeny`.

## References

* J. H. Silverman, *The Arithmetic of Elliptic Curves*, 2nd ed., Graduate Texts in Mathematics
  **106**, Springer (2009), Ch. III.
* H. Stichtenoth, *Algebraic Function Fields and Codes*, 2nd ed., Graduate Texts in Mathematics
  **254**, Springer (2009), Ch. 1.
-/

public section

open AlgebraicGeometry CategoryTheory Limits MonObj MonoidalCategory Opposite
open PaperLib.GaloisRepresentation.ModularNewform.SimCurveBase
open PaperLib.GaloisRepresentation.ModularNewform.TateFieldPoints
open PaperLib.GaloisRepresentation.ModularNewform.VeluQuotientSpan
open TauCeti TauCeti.AlgebraicGeometry TauCeti.Isogeny WeierstrassCurve WeierstrassCurve.Affine
open scoped IntermediateField Polynomial TensorProduct WeierstrassCurve

namespace PaperLib.GaloisRepresentation.ModularNewform.TateAlgDescent

/-! ### 1. Affine Product Isomorphism and Tate-Parameter Algebraicity -/

/-- Binary product of two affine schemes in `Scheme.{0}` is `Spec (R ⊗[ℤ] S)`. -/
noncomputable def prodSpecIso (R S : Type) [CommRing R] [CommRing S] :
    Spec (.of R) ⨯ Spec (.of S) ≅ Spec (.of (R ⊗[ℤ] S)) := by
  let X := Spec (.of R) ⨯ Spec (.of S)
  let f₁ : R →+* Γ(X, ⊤) :=
    ((Scheme.ΓSpecIso (.of R)).inv ≫ (prod.fst : X ⟶ Spec (.of R)).appTop).hom
  let f₂ : S →+* Γ(X, ⊤) :=
    ((Scheme.ΓSpecIso (.of S)).inv ≫ (prod.snd : X ⟶ Spec (.of S)).appTop).hom
  let φ : R ⊗[ℤ] S →+* Γ(X, ⊤) :=
    (Algebra.TensorProduct.lift (RingHom.toIntAlgHom f₁) (RingHom.toIntAlgHom f₂)
      fun _ _ ↦ Commute.all _ _).toRingHom
  let h : X ⟶ Spec (.of (R ⊗[ℤ] S)) :=
    X.toSpecΓ ≫ Spec.map (CommRingCat.ofHom φ)
  let i : Spec (.of (R ⊗[ℤ] S)) ⟶ X :=
    prod.lift (Spec.map (CommRingCat.ofHom Algebra.TensorProduct.includeLeftRingHom))
      (Spec.map (CommRingCat.ofHom
        (Algebra.TensorProduct.includeRight (R := ℤ) (A := R) (B := S)).toRingHom))
  have h1 : h ≫ Spec.map (CommRingCat.ofHom Algebra.TensorProduct.includeLeftRingHom) =
      prod.fst := by
    dsimp only [h]
    rw [Category.assoc, ← Spec.map_comp]
    have hc : CommRingCat.ofHom Algebra.TensorProduct.includeLeftRingHom ≫
        CommRingCat.ofHom φ = (Scheme.ΓSpecIso (.of R)).inv ≫
          (prod.fst : X ⟶ Spec (.of R)).appTop := by
      ext r
      change φ (r ⊗ₜ[ℤ] 1) = f₁ r
      dsimp only [φ]
      rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Algebra.TensorProduct.lift_tmul]
      simp
    rw [hc, Spec.map_comp, ← Scheme.toSpecΓ_naturality_assoc, toSpecΓ_SpecMap_ΓSpecIso_inv,
      Category.comp_id]
  have h2 : h ≫ Spec.map (CommRingCat.ofHom
      (Algebra.TensorProduct.includeRight (R := ℤ) (A := R) (B := S)).toRingHom) =
      prod.snd := by
    dsimp only [h]
    rw [Category.assoc, ← Spec.map_comp]
    have hc : CommRingCat.ofHom
          (Algebra.TensorProduct.includeRight (R := ℤ) (A := R) (B := S)).toRingHom ≫
        CommRingCat.ofHom φ = (Scheme.ΓSpecIso (.of S)).inv ≫
          (prod.snd : X ⟶ Spec (.of S)).appTop := by
      ext s
      change φ (1 ⊗ₜ[ℤ] s) = f₂ s
      dsimp only [φ]
      rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Algebra.TensorProduct.lift_tmul]
      simp
    rw [hc, Spec.map_comp, ← Scheme.toSpecΓ_naturality_assoc, toSpecΓ_SpecMap_ΓSpecIso_inv,
      Category.comp_id]
  refine ⟨h, i, ?_, ?_⟩
  · apply prod.hom_ext
    · rw [Category.assoc, prod.lift_fst, Category.id_comp, h1]
    · rw [Category.assoc, prod.lift_snd, Category.id_comp, h2]
  · have hcomp : i ≫ h = Spec.map (CommRingCat.ofHom (RingHom.id (R ⊗[ℤ] S))) := by
      dsimp only [h]
      rw [← Category.assoc, Scheme.toSpecΓ_naturality, Category.assoc, ← Spec.map_comp]
      have hΓ : (Spec (.of (R ⊗[ℤ] S))).toSpecΓ =
          Spec.map (Scheme.ΓSpecIso (.of (R ⊗[ℤ] S))).hom := (SpecMap_ΓSpecIso_hom _).symm
      rw [hΓ, ← Spec.map_comp]
      congr 1
      apply CommRingCat.hom_ext
      apply RingHom.ext
      intro z
      refine TensorProduct.inductionOn z (fun r s ↦ ?_) (fun z₁ z₂ hz₁ hz₂ ↦ by
        rw [map_add, map_add, hz₁, hz₂])
      have hmul : φ (r ⊗ₜ[ℤ] s) = f₁ r * f₂ s := by
        dsimp only [φ]
        rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Algebra.TensorProduct.lift_tmul]
        rfl
      change (i.appTop ≫ (Scheme.ΓSpecIso (.of (R ⊗[ℤ] S))).hom).hom (φ (r ⊗ₜ[ℤ] s)) = r ⊗ₜ[ℤ] s
      rw [hmul, map_mul]
      have hl : (i.appTop ≫ (Scheme.ΓSpecIso (.of (R ⊗[ℤ] S))).hom).hom (f₁ r) = r ⊗ₜ[ℤ] 1 := by
        have hcomp1 : (Scheme.ΓSpecIso (.of R)).inv ≫ (prod.fst : X ⟶ Spec (.of R)).appTop ≫
            i.appTop ≫ (Scheme.ΓSpecIso (.of (R ⊗[ℤ] S))).hom =
            CommRingCat.ofHom Algebra.TensorProduct.includeLeftRingHom := by
          rw [← Scheme.Hom.comp_appTop_assoc, prod.lift_fst, Scheme.ΓSpecIso_naturality,
            Iso.inv_hom_id_assoc]
        exact congrArg (fun g : CommRingCat.of R ⟶ CommRingCat.of (R ⊗[ℤ] S) ↦ g.hom r) hcomp1
      have hr : (i.appTop ≫ (Scheme.ΓSpecIso (.of (R ⊗[ℤ] S))).hom).hom (f₂ s) = 1 ⊗ₜ[ℤ] s := by
        have hcomp2 : (Scheme.ΓSpecIso (.of S)).inv ≫ (prod.snd : X ⟶ Spec (.of S)).appTop ≫
            i.appTop ≫ (Scheme.ΓSpecIso (.of (R ⊗[ℤ] S))).hom =
            CommRingCat.ofHom
              (Algebra.TensorProduct.includeRight (R := ℤ) (A := R) (B := S)).toRingHom := by
          rw [← Scheme.Hom.comp_appTop_assoc, prod.lift_snd, Scheme.ΓSpecIso_naturality,
            Iso.inv_hom_id_assoc]
        exact congrArg (fun g : CommRingCat.of S ⟶ CommRingCat.of (R ⊗[ℤ] S) ↦ g.hom s) hcomp2
      rw [hl, hr]
      simp
    rw [hcomp, CommRingCat.ofHom_id, Spec.map_id]

/-- A closed immersion `f : X ⟶ Spec R ⨯ Spec S` generates `Γ(X, ⊤)` as a subring from the images
of `R` and `S` along the two projections. -/
private theorem mem_subring_closure_of_closedImmersion_prod {R S : Type} [CommRing R] [CommRing S]
    {X : Scheme.{0}} (f : X ⟶ Spec (.of R) ⨯ Spec (.of S)) [IsClosedImmersion f] :
    ∀ x : Γ(X, ⊤), x ∈ Subring.closure
      (Set.range (fun r : R ↦ ((Scheme.ΓSpecIso (.of R)).inv ≫ (f ≫ prod.fst).appTop).hom r) ∪
       Set.range (fun s : S ↦ ((Scheme.ΓSpecIso (.of S)).inv ≫ (f ≫ prod.snd).appTop).hom s)) := by
  let e : Spec (.of R) ⨯ Spec (.of S) ≅ Spec (.of (R ⊗[ℤ] S)) := prodSpecIso R S
  let g : X ⟶ Spec (.of (R ⊗[ℤ] S)) := f ≫ e.hom
  have : IsClosedImmersion g := inferInstance
  have hsurj_app : Function.Surjective g.appTop :=
    (IsClosedImmersion.isAffine_surjective_of_isAffine g).2
  let π : R ⊗[ℤ] S →+* Γ(X, ⊤) :=
    ((Scheme.ΓSpecIso (.of (R ⊗[ℤ] S))).inv ≫ g.appTop).hom
  have hπ_surj : Function.Surjective π := by
    have h1 : Function.Surjective (Scheme.ΓSpecIso (.of (R ⊗[ℤ] S))).inv.hom :=
      (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of (R ⊗[ℤ] S))).inv).2
    exact hsurj_app.comp h1
  have hπ_left : ∀ r : R,
      π (r ⊗ₜ[ℤ] 1) = ((Scheme.ΓSpecIso (.of R)).inv ≫ (f ≫ prod.fst).appTop).hom r := by
    intro r
    have hfst : g ≫ Spec.map (CommRingCat.ofHom Algebra.TensorProduct.includeLeftRingHom) =
        f ≫ prod.fst := by
      dsimp only [g]
      rw [Category.assoc]
      have he : e.hom ≫ Spec.map (CommRingCat.ofHom Algebra.TensorProduct.includeLeftRingHom) =
          prod.fst := by
        rw [← Iso.eq_inv_comp]
        exact (prod.lift_fst _ _).symm
      rw [he]
    have hring : CommRingCat.ofHom Algebra.TensorProduct.includeLeftRingHom ≫
        ((Scheme.ΓSpecIso (.of (R ⊗[ℤ] S))).inv ≫ g.appTop) =
        (Scheme.ΓSpecIso (.of R)).inv ≫ (f ≫ prod.fst).appTop := by
      rw [← hfst, ← Category.assoc, Scheme.ΓSpecIso_inv_naturality, Category.assoc,
        ← Scheme.Hom.comp_appTop]
    exact congrArg (fun h : CommRingCat.of R ⟶ Γ(X, ⊤) ↦ h.hom r) hring
  have hπ_right : ∀ s : S,
      π (1 ⊗ₜ[ℤ] s) = ((Scheme.ΓSpecIso (.of S)).inv ≫ (f ≫ prod.snd).appTop).hom s := by
    intro s
    have hsnd : g ≫ Spec.map (CommRingCat.ofHom
        (Algebra.TensorProduct.includeRight (R := ℤ) (A := R) (B := S)).toRingHom) =
        f ≫ prod.snd := by
      dsimp only [g]
      rw [Category.assoc]
      have he : e.hom ≫ Spec.map (CommRingCat.ofHom
          (Algebra.TensorProduct.includeRight (R := ℤ) (A := R) (B := S)).toRingHom) =
          prod.snd := by
        rw [← Iso.eq_inv_comp]
        exact (prod.lift_snd _ _).symm
      rw [he]
    have hring : CommRingCat.ofHom
          (Algebra.TensorProduct.includeRight (R := ℤ) (A := R) (B := S)).toRingHom ≫
        ((Scheme.ΓSpecIso (.of (R ⊗[ℤ] S))).inv ≫ g.appTop) =
        (Scheme.ΓSpecIso (.of S)).inv ≫ (f ≫ prod.snd).appTop := by
      rw [← hsnd, ← Category.assoc, Scheme.ΓSpecIso_inv_naturality, Category.assoc,
        ← Scheme.Hom.comp_appTop]
    exact congrArg (fun h : CommRingCat.of S ⟶ Γ(X, ⊤) ↦ h.hom s) hring
  intro x
  obtain ⟨z, rfl⟩ := hπ_surj x
  refine TensorProduct.inductionOn z (fun r s ↦ ?_) (fun z₁ z₂ h₁ h₂ ↦ by
    rw [map_add]; exact Subring.add_mem _ h₁ h₂)
  have hsplit : r ⊗ₜ[ℤ] s = (r ⊗ₜ[ℤ] (1 : S)) * ((1 : R) ⊗ₜ[ℤ] s) := by
    simp [Algebra.TensorProduct.tmul_mul_tmul]
  rw [hsplit, map_mul, hπ_left, hπ_right]
  exact Subring.mul_mem _
    (Subring.subset_closure (Or.inl ⟨r, rfl⟩)) (Subring.subset_closure (Or.inr ⟨s, rfl⟩))

/-- If `g : Y1Ring k M →ₐ[k] L` sends the universal Tate parameters `yOneTateA` and `yOneTateB`
to algebraic elements over `k`, then `g x` is algebraic over `k` for every `x : Y1Ring k M`. -/
theorem y1Ring_isAlgebraic_of_tate {k L : Type} [Field k] [Field L] [Algebra k L]
    {M : ℕ} [NeZero M] (hMk : IsUnit (M : k)) (g : Y1Ring k M →ₐ[k] L)
    (ha : IsAlgebraic k (g (yOneTateA k M))) (hb : IsAlgebraic k (g (yOneTateB k M))) :
    ∀ x : Y1Ring k M, IsAlgebraic k (g x) := by
  have hM' := natCast_residueField_ne_zero_of_isUnit hMk
  have : IsClosedImmersion (EllObj.yOneι (Spec (.of k)) M).base :=
    EllObj.isClosedImmersion_yOneι_base (Spec (.of k)) M hM'
  have hgen := mem_subring_closure_of_closedImmersion_prod
    (R := k) (S := ULift.{0} WeierstrassCurve.UniversalTate.Ring)
    (EllObj.yOneι (Spec (.of k)) M).base
  let K₀ : IntermediateField k L :=
    IntermediateField.adjoin k ({g (yOneTateA k M), g (yOneTateB k M)} : Set L)
  have hK₀_alg : Algebra.IsAlgebraic k K₀ :=
    IntermediateField.isAlgebraic_adjoin (by
      rintro y (rfl | rfl)
      · exact ha.isIntegral
      · exact hb.isIntegral)
  have hpoly_mem : ∀ p : MvPolynomial (Fin 2) ℤ,
      g (yOneTateRingHom k M
        (algebraMap (MvPolynomial (Fin 2) ℤ) WeierstrassCurve.UniversalTate.Ring p)) ∈ K₀ := by
    intro p
    refine MvPolynomial.induction_on (motive := fun p ↦
        g (yOneTateRingHom k M
          (algebraMap (MvPolynomial (Fin 2) ℤ) WeierstrassCurve.UniversalTate.Ring p)) ∈ K₀)
      p (fun n ↦ ?_) (fun p q hp hq ↦ ?_) (fun p i hp ↦ ?_)
    · rw [eq_intCast MvPolynomial.C n, map_intCast, map_intCast, map_intCast]
      exact K₀.intCast_mem n
    · rw [map_add, map_add, map_add]
      exact K₀.add_mem hp hq
    · rw [map_mul, map_mul, map_mul]
      refine K₀.mul_mem hp ?_
      fin_cases i
      · dsimp only
        have hX0 : algebraMap (MvPolynomial (Fin 2) ℤ) WeierstrassCurve.UniversalTate.Ring
            (MvPolynomial.X (⟨0, Nat.zero_lt_two⟩ : Fin 2)) =
            WeierstrassCurve.UniversalTate.curve.a₁ := by
          change _ = ((WeierstrassCurve.tateNormalForm (MvPolynomial.X 0)
            (MvPolynomial.X 1)).map _).a₁
          rw [WeierstrassCurve.map_a₁, WeierstrassCurve.tateNormalForm_a₁]
          rfl
        rw [hX0, ← yOneTateA_eq]
        exact IntermediateField.subset_adjoin k _ (by simp)
      · dsimp only
        have hX1 : algebraMap (MvPolynomial (Fin 2) ℤ) WeierstrassCurve.UniversalTate.Ring
            (MvPolynomial.X (⟨1, Nat.one_lt_two⟩ : Fin 2)) =
            WeierstrassCurve.UniversalTate.curve.a₃ := by
          change _ = ((WeierstrassCurve.tateNormalForm (MvPolynomial.X 0)
            (MvPolynomial.X 1)).map _).a₃
          rw [WeierstrassCurve.map_a₃, WeierstrassCurve.tateNormalForm_a₃]
          rfl
        rw [hX1, ← yOneTateB_eq]
        exact IntermediateField.subset_adjoin k _ (by simp)
  have hring_mem : ∀ u : WeierstrassCurve.UniversalTate.Ring,
      g (yOneTateRingHom k M u) ∈ K₀ := by
    intro u
    refine Localization.induction_on u fun ⟨p, s⟩ ↦ ?_
    have hmul_loc : Localization.mk p s *
        algebraMap (MvPolynomial (Fin 2) ℤ) WeierstrassCurve.UniversalTate.Ring s.1 =
        algebraMap (MvPolynomial (Fin 2) ℤ) WeierstrassCurve.UniversalTate.Ring p := by
      rw [← Localization.mk_one_eq_algebraMap, Localization.mk_mul, _root_.mul_one,
        ← Localization.mk_one_eq_algebraMap, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
      exact ⟨1, by simp [mul_comm]⟩
    have hmul : g (yOneTateRingHom k M (Localization.mk p s)) *
        g (yOneTateRingHom k M (algebraMap _ _ s.1)) =
        g (yOneTateRingHom k M (algebraMap _ _ p)) := by
      rw [← map_mul, ← map_mul, hmul_loc]
    have hs_mem : g (yOneTateRingHom k M (algebraMap _ _ s.1)) ∈ K₀ := hpoly_mem s.1
    have hs_ne : g (yOneTateRingHom k M (algebraMap _ _ s.1)) ≠ 0 := by
      obtain ⟨n, hn⟩ := s.2
      rw [← hn, map_pow, map_pow, map_pow]
      have hΔ : IsUnit (g (yOneTateRingHom k M
          (algebraMap (MvPolynomial (Fin 2) ℤ) WeierstrassCurve.UniversalTate.Ring
            WeierstrassCurve.UniversalTate.polyCurve.Δ))) := by
        have h1 : algebraMap (MvPolynomial (Fin 2) ℤ) WeierstrassCurve.UniversalTate.Ring
            WeierstrassCurve.UniversalTate.polyCurve.Δ =
            WeierstrassCurve.UniversalTate.curve.Δ := by
          change algebraMap _ _ _ = (WeierstrassCurve.UniversalTate.polyCurve.map
            (algebraMap (MvPolynomial (Fin 2) ℤ) WeierstrassCurve.UniversalTate.Ring)).Δ
          rw [WeierstrassCurve.map_Δ]
        rw [h1]
        exact (WeierstrassCurve.UniversalTate.curve.isUnit_Δ.map _).map _
      exact pow_ne_zero n hΔ.ne_zero
    have heq : g (yOneTateRingHom k M (Localization.mk p s)) =
        g (yOneTateRingHom k M (algebraMap _ _ p)) *
          (g (yOneTateRingHom k M (algebraMap _ _ s.1)))⁻¹ :=
      (eq_mul_inv_iff_mul_eq₀ hs_ne).mpr hmul
    rw [heq]
    exact K₀.mul_mem (hpoly_mem p) (K₀.inv_mem hs_mem)
  have hmem : ∀ x : Y1Ring k M, g x ∈ K₀ := by
    intro x
    refine Subring.closure_induction (p := fun y _ ↦ g y ∈ K₀)
      (fun y hy ↦ ?_) (by simp) (by simp)
      (fun _ _ _ _ h₁ h₂ ↦ by rw [map_add]; exact K₀.add_mem h₁ h₂)
      (fun _ _ h₁ ↦ by rw [map_neg]; exact K₀.neg_mem h₁)
      (fun _ _ _ _ h₁ h₂ ↦ by rw [map_mul]; exact K₀.mul_mem h₁ h₂)
      (hgen x)
    rcases hy with ⟨c, rfl⟩ | ⟨⟨u⟩, rfl⟩
    · dsimp only
      have h1 : ((Scheme.ΓSpecIso (.of k)).inv ≫
          ((EllObj.yOneι (Spec (.of k)) M).base ≫ prod.fst).appTop).hom c =
          algebraMap k (Y1Ring k M) c := by
        rw [← EllObj.yOne_structureMap]; rfl
      rw [h1, g.commutes]
      exact K₀.algebraMap_mem c
    · exact hring_mem u
  intro x
  exact ((hK₀_alg.isAlgebraic (⟨g x, hmem x⟩ : K₀)).isIntegral.map K₀.val).isAlgebraic

/-! ### 2. Function-Field Non-Injectivity and Torsion-Coordinate Algebraicity -/

/-- If `FractionRing A` is a one-variable function field over `k` and `j : A →ₐ[k] E` is not
injective, then the image of every element of `A` under `j` is algebraic over `k`. -/
theorem isAlgebraic_of_not_injective_of_isFunctionField {k A E : Type*}
    [Field k] [CommRing A] [IsDomain A] [Field E] [Algebra k A] [Algebra k E]
    (hF : IsFunctionField k (FractionRing A)) (j : A →ₐ[k] E) (hninj : ¬ Function.Injective j) :
    ∀ a : A, IsAlgebraic k (j a) := by
  classical
  have hex0 : ∃ x : A, x ≠ 0 ∧ j x = 0 := by
    by_contra h
    push Not at h
    exact hninj ((injective_iff_map_eq_zero j).mpr fun x hx ↦ by_contra fun hx0 ↦ h x hx0 hx)
  obtain ⟨x, hx0, hjx⟩ := hex0
  let F := FractionRing A
  let xF : F := algebraMap A F x
  have hxF0 : xF ≠ 0 := by
    intro h0
    exact hx0 ((IsFractionRing.injective A F) (h0.trans (map_zero _).symm))
  have hx_trans : Transcendental k xF := by
    intro halg
    have hint : IsIntegral k xF := halg.isIntegral
    let p := minpoly k xF
    have hp_const : p.coeff 0 ≠ 0 := by
      intro h0
      have hirr := minpoly.irreducible hint
      obtain ⟨r, hr⟩ := Polynomial.X_dvd_iff.mpr h0
      rcases hirr.isUnit_or_isUnit hr with hu | hu
      · exact Polynomial.not_isUnit_X hu
      · have hpx : Polynomial.aeval xF (Polynomial.X * r) = 0 := hr ▸ minpoly.aeval k xF
        rw [map_mul, Polynomial.aeval_X] at hpx
        exact (hu.map (Polynomial.aeval xF)).ne_zero ((mul_eq_zero.mp hpx).resolve_left hxF0)
    have hpxA : Polynomial.aeval x p = 0 := by
      apply IsFractionRing.injective A F
      rw [map_zero, ← Polynomial.aeval_algebraMap_apply]
      exact minpoly.aeval k xF
    have hpxE := congrArg j hpxA
    rw [map_zero, ← Polynomial.aeval_algHom_apply, hjx, Polynomial.aeval_def,
      Polynomial.eval₂_at_zero] at hpxE
    exact hp_const ((algebraMap k E).injective (hpxE.trans (map_zero _).symm))
  have : FiniteDimensional k⟮xF⟯ F := hF.finiteDimensional_adjoin hx_trans
  have hmem_rat : ∀ c : k⟮xF⟯,
      ∃ u v : k[X], v ≠ 0 ∧ (c : F) = Polynomial.aeval xF u / Polynomial.aeval xF v := by
    let S : IntermediateField k F :=
      { carrier := {y : F | ∃ u v : k[X], v ≠ 0 ∧
          y = Polynomial.aeval xF u / Polynomial.aeval xF v}
        add_mem' := by
          rintro _ _ ⟨u₁, v₁, hv₁, rfl⟩ ⟨u₂, v₂, hv₂, rfl⟩
          refine ⟨u₁ * v₂ + u₂ * v₁, v₁ * v₂, mul_ne_zero hv₁ hv₂, ?_⟩
          have h1 : Polynomial.aeval xF v₁ ≠ 0 := fun h ↦ hx_trans ⟨v₁, hv₁, h⟩
          have h2 : Polynomial.aeval xF v₂ ≠ 0 := fun h ↦ hx_trans ⟨v₂, hv₂, h⟩
          simp only [map_add, map_mul]
          field_simp [h1, h2]
        zero_mem' := ⟨0, 1, one_ne_zero, by simp⟩
        mul_mem' := by
          rintro _ _ ⟨u₁, v₁, hv₁, rfl⟩ ⟨u₂, v₂, hv₂, rfl⟩
          exact ⟨u₁ * u₂, v₁ * v₂, mul_ne_zero hv₁ hv₂, by simp [div_mul_div_comm]⟩
        one_mem' := ⟨1, 1, one_ne_zero, by simp⟩
        inv_mem' := by
          rintro _ ⟨u, v, _hv, rfl⟩
          by_cases hu : u = 0
          · exact ⟨0, 1, one_ne_zero, by simp [hu]⟩
          · exact ⟨v, u, hu, by rw [inv_div]⟩
        algebraMap_mem' := fun c ↦ ⟨Polynomial.C c, 1, one_ne_zero, by simp⟩ }
    have hle : k⟮xF⟯ ≤ S := by
      rw [IntermediateField.adjoin_le_iff]
      rintro _ rfl
      exact ⟨Polynomial.X, 1, one_ne_zero, by simp⟩
    exact fun c ↦ hle c.2
  intro a
  let aF : F := algebraMap A F a
  have ha_alg : IsAlgebraic k⟮xF⟯ aF := (Algebra.IsIntegral.isIntegral aF).isAlgebraic
  obtain ⟨P, hP_ne, hPa⟩ := ha_alg
  choose u v hv huv using fun i : ℕ ↦ hmem_rat (P.coeff i)
  let D : k[X] := ∏ i ∈ P.support, v i
  let Q : (k[X])[X] :=
    ∑ i ∈ P.support, Polynomial.monomial i (u i * ∏ j ∈ P.support.erase i, v j)
  have hQ_coeff : ∀ i ∈ P.support,
      Q.coeff i = u i * ∏ j ∈ P.support.erase i, v j := by
    intro i hi
    change Polynomial.lcoeff k[X] i Q = _
    rw [map_sum]
    rw [Finset.sum_eq_single i]
    · simp [Polynomial.lcoeff_apply]
    · intro b _ hb; simp [Polynomial.lcoeff_apply, hb]
    · intro h; exact absurd hi h
  have hQ_support : Q.support = P.support := by
    ext i
    rw [Polynomial.mem_support_iff, Polynomial.mem_support_iff]
    constructor
    · intro hi
      by_contra h0
      have h1 : Q.coeff i = 0 := by
        change Polynomial.lcoeff k[X] i Q = 0
        rw [map_sum]
        refine Finset.sum_eq_zero fun b hb ↦ ?_
        have hbi : b ≠ i := fun h ↦ (Polynomial.mem_support_iff.mp hb) (h ▸ h0)
        simp [Polynomial.lcoeff_apply, hbi]
      exact hi h1
    · intro hi
      have hi' : i ∈ P.support := Polynomial.mem_support_iff.mpr hi
      rw [hQ_coeff i hi']
      have hui : u i ≠ 0 := by
        intro hu0
        have hci := huv i
        rw [hu0, map_zero, zero_div] at hci
        exact hi (Subtype.ext hci)
      exact mul_ne_zero hui (Finset.prod_ne_zero_iff.mpr fun j _ ↦ hv j)
  have hQ_ne : Q.support.Nonempty := by
    rw [hQ_support]
    exact Polynomial.support_nonempty.mpr hP_ne
  let m : ℕ := Q.support.inf' hQ_ne fun i ↦ (Q.coeff i).natTrailingDegree
  obtain ⟨i₀, hi₀, hm_eq⟩ := Finset.exists_mem_eq_inf' hQ_ne fun i ↦ (Q.coeff i).natTrailingDegree
  have hdvd : ∀ i ∈ Q.support, Polynomial.X ^ m ∣ Q.coeff i := by
    intro i hi
    rw [Polynomial.X_pow_dvd_iff]
    intro d hd
    have hle : m ≤ (Q.coeff i).natTrailingDegree := Finset.inf'_le _ hi
    exact Polynomial.coeff_eq_zero_of_lt_natTrailingDegree (lt_of_lt_of_le hd hle)
  choose q hq using fun i (hi : i ∈ Q.support) ↦ hdvd i hi
  have hqi₀ : (q i₀ hi₀).coeff 0 ≠ 0 := by
    have h1 := congrArg (fun f : k[X] ↦ f.coeff (0 + m)) (hq i₀ hi₀)
    rw [Polynomial.coeff_X_pow_mul, zero_add] at h1
    rw [← h1]
    dsimp only [m]
    rw [hm_eq]
    exact Polynomial.trailingCoeff_ne_zero.mpr (Polynomial.mem_support_iff.mp hi₀)
  have hsumF : ∑ i ∈ Q.support, Polynomial.aeval xF (Q.coeff i) * aF ^ i = 0 := by
    have hPa' : ∑ i ∈ P.support, ((P.coeff i : k⟮xF⟯) : F) * aF ^ i = 0 := by
      rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum, Polynomial.sum_def] at hPa
      exact hPa
    have hmul : Polynomial.aeval xF D *
        ∑ i ∈ P.support, ((P.coeff i : k⟮xF⟯) : F) * aF ^ i = 0 := by
      rw [hPa', mul_zero]
    rw [Finset.mul_sum] at hmul
    rw [← hmul, hQ_support]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [hQ_coeff i hi, huv i]
    have hvi : Polynomial.aeval xF (v i) ≠ 0 := fun h ↦ hx_trans ⟨v i, hv i, h⟩
    have hDsplit : Polynomial.aeval xF D =
        Polynomial.aeval xF (v i) * Polynomial.aeval xF (∏ j ∈ P.support.erase i, v j) := by
      rw [← map_mul]
      congr 1
      exact (Finset.mul_prod_erase P.support v hi).symm
    rw [hDsplit, map_mul]
    field_simp [hvi]
  have hsum_qF : ∑ i ∈ Q.support.attach,
      Polynomial.aeval xF (q i.1 i.2) * aF ^ i.1 = 0 := by
    have hfac : xF ^ m *
        ∑ i ∈ Q.support.attach, Polynomial.aeval xF (q i.1 i.2) * aF ^ i.1 = 0 := by
      rw [Finset.mul_sum, ← hsumF, ← Finset.sum_attach Q.support]
      refine Finset.sum_congr rfl fun ⟨i, hi⟩ _ ↦ ?_
      rw [hq i hi, map_mul, map_pow, Polynomial.aeval_X, _root_.mul_assoc]
    exact (mul_eq_zero.mp hfac).resolve_left (pow_ne_zero m hxF0)
  have hsum_qA : ∑ i ∈ Q.support.attach,
      Polynomial.aeval x (q i.1 i.2) * a ^ i.1 = 0 := by
    apply IsFractionRing.injective A F
    rw [map_zero, map_sum, ← hsum_qF]
    refine Finset.sum_congr rfl fun ⟨i, hi⟩ _ ↦ ?_
    rw [map_mul, map_pow, ← Polynomial.aeval_algebraMap_apply]
  let r : k[X] := ∑ i ∈ Q.support.attach, Polynomial.monomial i.1 ((q i.1 i.2).coeff 0)
  have hr0 : r ≠ 0 := by
    intro h0
    have hci₀ : Polynomial.lcoeff k i₀ r = 0 := by rw [h0, map_zero]
    rw [map_sum] at hci₀
    rw [Finset.sum_eq_single ⟨i₀, hi₀⟩] at hci₀
    · exact hqi₀ (by simpa [Polynomial.lcoeff_apply] using hci₀)
    · rintro ⟨b, hb⟩ _ hne
      have hbi : b ≠ i₀ := fun h ↦ hne (Subtype.ext h)
      simp [Polynomial.lcoeff_apply, hbi]
    · intro h; exact absurd (Finset.mem_attach _ ⟨i₀, hi₀⟩) h
  refine ⟨r, hr0, ?_⟩
  have hjeq := congrArg j hsum_qA
  rw [map_zero, map_sum] at hjeq
  rw [← hjeq]
  simp only [r, map_sum, Polynomial.aeval_monomial]
  refine Finset.sum_congr rfl fun ⟨i, hi⟩ _ ↦ ?_
  rw [map_mul, map_pow, ← Polynomial.aeval_algHom_apply, hjx, Polynomial.aeval_def,
    Polynomial.eval₂_at_zero]

/-- If `a', b' : L` are algebraic over `k` and `(x', y')` is a `q`-torsion point (`q ≠ 0`) on the
elliptic Tate normal form `tateNormalForm a' b'` over `L`, then `x'` and `y'` are algebraic
over `k`. -/
theorem isAlgebraic_coords_of_torsion {k L : Type*} [Field k] [Field L] [Algebra k L]
    [DecidableEq L] {a' b' : L} [(tateNormalForm a' b').IsElliptic]
    (ha' : IsAlgebraic k a') (hb' : IsAlgebraic k b') {q : ℕ} (hq0 : q ≠ 0)
    {x' y' : L} (hns : (tateNormalForm a' b').toAffine.Nonsingular x' y')
    (htors : q • (Point.some x' y' hns) = 0) :
    IsAlgebraic k x' ∧ IsAlgebraic k y' := by
  let K₀ : IntermediateField k L := IntermediateField.adjoin k ({a', b'} : Set L)
  have hK₀_alg : Algebra.IsAlgebraic k K₀ :=
    IntermediateField.isAlgebraic_adjoin (by
      rintro z (rfl | rfl)
      · exact ha'.isIntegral
      · exact hb'.isIntegral)
  let a₀ : K₀ := ⟨a', IntermediateField.subset_adjoin k _ (by simp)⟩
  let b₀ : K₀ := ⟨b', IntermediateField.subset_adjoin k _ (by simp)⟩
  let W₀ : WeierstrassCurve K₀ := tateNormalForm a₀ b₀
  have hW₀L : W₀.baseChange L = tateNormalForm a' b' := by
    change (tateNormalForm a₀ b₀).map (algebraMap K₀ L) = tateNormalForm a' b'
    rw [map_tateNormalForm]
    rfl
  have hEll₀ : W₀.IsElliptic := by
    have hΔ : IsUnit (algebraMap K₀ L W₀.Δ) := by
      rw [← map_Δ]
      change IsUnit (W₀.baseChange L).Δ
      rw [hW₀L]
      exact (tateNormalForm a' b').isUnit_Δ
    exact ⟨isUnit_iff_ne_zero.mpr fun h0 ↦ hΔ.ne_zero (by rw [h0, map_zero])⟩
  have hns₀ : (W₀.baseChange L).toAffine.Nonsingular x' y' := hW₀L.symm ▸ hns
  have htors₀ : (q : ℤ) • Jacobian.Point.fromAffine (Point.some x' y' hns₀) = 0 := by
    rw [WeierstrassCurve.zsmul_fromAffine_eq_zero_iff_zsmul_eq_zero, natCast_zsmul]
    have hpt : Point.some x' y' hns₀ = pointCast hW₀L.symm (Point.some x' y' hns) := by
      rw [pointCast_some]
    rw [hpt, ← map_nsmul, htors, map_zero]
  have hx_int : IsIntegral K₀ x' :=
    W₀.isIntegral_x_of_zsmul_eq_zero (n := (q : ℤ)) (Nat.cast_ne_zero.mpr hq0) hns₀ htors₀
  have hx_alg : IsAlgebraic k x' := by
    have : Algebra.IsIntegral k K₀ := Algebra.IsAlgebraic.isIntegral
    exact (isIntegral_trans (R := k) (A := K₀) x' hx_int).isAlgebraic
  let K₁ : IntermediateField k L := IntermediateField.adjoin k ({a', b', x'} : Set L)
  have hK₁_alg : Algebra.IsAlgebraic k K₁ :=
    IntermediateField.isAlgebraic_adjoin (by
      rintro z (rfl | rfl | rfl)
      · exact ha'.isIntegral
      · exact hb'.isIntegral
      · exact hx_alg.isIntegral)
  let a₁ : K₁ := ⟨a', IntermediateField.subset_adjoin k _ (by simp)⟩
  let b₁ : K₁ := ⟨b', IntermediateField.subset_adjoin k _ (by simp)⟩
  let x₁ : K₁ := ⟨x', IntermediateField.subset_adjoin k _ (by simp)⟩
  let fY : K₁[X] :=
    Polynomial.X ^ 2 + Polynomial.C (a₁ * x₁ + b₁) * Polynomial.X -
      Polynomial.C (x₁ ^ 3 + b₁ * x₁ ^ 2)
  have hfY_monic : fY.Monic := by
    have hdeg1 : (Polynomial.C (a₁ * x₁ + b₁) * Polynomial.X).degree <
        (Polynomial.X ^ 2 : K₁[X]).degree := by
      rw [Polynomial.degree_X_pow]
      exact lt_of_le_of_lt (Polynomial.degree_C_mul_X_le _) (by norm_num)
    have hdeg2 : (Polynomial.C (x₁ ^ 3 + b₁ * x₁ ^ 2) : K₁[X]).degree <
        (Polynomial.X ^ 2 + Polynomial.C (a₁ * x₁ + b₁) * Polynomial.X).degree := by
      rw [Polynomial.degree_add_eq_left_of_degree_lt hdeg1, Polynomial.degree_X_pow]
      exact lt_of_le_of_lt Polynomial.degree_C_le (by norm_num)
    exact ((Polynomial.monic_X_pow 2).add_of_left hdeg1).sub_of_left hdeg2
  have hfY_eval : Polynomial.aeval y' fY = 0 := by
    have heq := hns.1
    rw [Affine.equation_iff] at heq
    simp only [tateNormalForm_a₁, tateNormalForm_a₂, tateNormalForm_a₃, tateNormalForm_a₄,
      tateNormalForm_a₆, zero_mul, add_zero] at heq
    simp only [fY, map_sub, map_add, map_mul, map_pow, Polynomial.aeval_X, Polynomial.aeval_C]
    change y' ^ 2 + (a' * x' + b') * y' - (x' ^ 3 + b' * x' ^ 2) = 0
    linear_combination heq
  have hy_alg : IsAlgebraic k y' := by
    have : Algebra.IsIntegral k K₁ := Algebra.IsAlgebraic.isIntegral
    exact (isIntegral_trans (R := k) (A := K₁) y' ⟨fY, hfY_monic, hfY_eval⟩).isAlgebraic
  exact ⟨hx_alg, hy_alg⟩

/-! ### 3. Galois Towers, Torsion Multiples, and Isogeny Base-Change Transport -/

/-- If `K / E` is Galois and `L` is a separable closure of `K`, then `L / E` is Galois. -/
theorem isGalois_of_isSepClosure {E K L : Type*} [Field E] [Field K] [Field L]
    [Algebra E K] [Algebra K L] [Algebra E L] [IsScalarTower E K L]
    [IsGalois E K] [IsSepClosure K L] : IsGalois E L := by
  have : Algebra.IsSeparable K L := IsSepClosure.separable
  have : Algebra.IsSeparable E L := Algebra.IsSeparable.trans E K L
  have : IsSepClosed L := IsSepClosure.sep_closed (k := K)
  have : Normal E L :=
    { toIsAlgebraic := Algebra.IsSeparable.isAlgebraic E L
      splits' := fun x ↦
        IsSepClosed.splits_codomain (minpoly E x) (Algebra.IsSeparable.isSeparable E x) }
  exact ⟨⟩

/-- Extend a ring homomorphism `K →+* AlgebraicClosure L` across an algebraic extension `L / K`. -/
theorem exists_ringHom_extend_to_algClosure {K L : Type} [Field K] [Field L]
    [Algebra K L] [Algebra.IsAlgebraic K L] (f : K →+* AlgebraicClosure L) :
    ∃ β : L →+* AlgebraicClosure L, β.comp (algebraMap K L) = f := by
  let : Algebra K (AlgebraicClosure L) := f.toAlgebra
  refine ⟨(IsAlgClosed.lift (R := K) (S := L) (M := AlgebraicClosure L)).toRingHom, ?_⟩
  ext x
  exact (IsAlgClosed.lift (R := K) (S := L) (M := AlgebraicClosure L)).commutes x

/-- In an additive group, if `P` and `Q` have the same prime order `q` and `Q ∈ ⟨P⟩`, then
`Q = c.val.val • P` for some `c : (ZMod q)ˣ`. -/
theorem exists_unit_zmod_smul_eq {G : Type*} [AddCommGroup G] {q : ℕ} (hq : q.Prime)
    {P Q : G} (hP : addOrderOf P = q) (hQ : addOrderOf Q = q)
    (hmem : Q ∈ AddSubgroup.zmultiples P) :
    ∃ c : (ZMod q)ˣ, c.val.val • P = Q := by
  have : NeZero q := ⟨hq.ne_zero⟩
  obtain ⟨n, hn⟩ := hmem
  dsimp only at hn
  let z : ZMod q := (n : ZMod q)
  have hz_ne : z ≠ 0 := by
    intro h0
    have hdvd : (q : ℤ) ∣ n := (ZMod.intCast_zmod_eq_zero_iff_dvd n q).mp h0
    obtain ⟨m, rfl⟩ := hdvd
    have hQ0 : Q = 0 := by
      rw [← hn, mul_comm, mul_zsmul, natCast_zsmul, ← hP, addOrderOf_nsmul_eq_zero, zsmul_zero]
    rw [hQ0, addOrderOf_zero] at hQ
    exact hq.ne_one hQ.symm
  have : Fact q.Prime := ⟨hq⟩
  let c : (ZMod q)ˣ := Units.mk0 z hz_ne
  refine ⟨c, ?_⟩
  rw [← hn]
  have hmod : (c.val.val : ℤ) ≡ n [ZMOD (q : ℤ)] := by
    rw [← ZMod.intCast_eq_intCast_iff]
    simp [c, z]
  obtain ⟨m, hm⟩ := Int.modEq_iff_dvd.mp hmod.symm
  have hsub : (c.val.val : ℤ) = n + (q : ℤ) * m := by linarith
  rw [← natCast_zsmul, hsub, add_zsmul, mul_comm (q : ℤ), mul_zsmul, natCast_zsmul, ← hP,
    addOrderOf_nsmul_eq_zero, zsmul_zero, add_zero]

/-- If `a ≡ b [MOD M]` and `addOrderOf P = M`, then `a • P = b • P`. -/
theorem nsmul_eq_of_modEq {G : Type*} [AddCommGroup G] {M a b : ℕ}
    {P : G} (hP : addOrderOf P = M) (hmod : a ≡ b [MOD M]) : a • P = b • P := by
  have hred : ∀ n : ℕ, n • P = (n % M) • P := fun n ↦ by
    conv_lhs => rw [← Nat.div_add_mod n M]
    rw [add_nsmul, mul_nsmul, ← hP, addOrderOf_nsmul_eq_zero, smul_zero, zero_add]
  rw [hred a, hred b, hmod]

/-- `pointCast` commutes with `Point.mapAlong`. -/
theorem pointCast_mapAlong {F K : Type*} [Field F] [Field K] [DecidableEq F] [DecidableEq K]
    {V₁ V₂ : WeierstrassCurve F} (e : V₁ = V₂) (f : F →+* K) (T : V₁.toAffine.Point) :
    (pointCast e T).mapAlong f f.injective =
      pointCast (congrArg (WeierstrassCurve.map · f) e) (T.mapAlong f f.injective) := by
  subst e; rfl

/-- Transport `Hom.pointMap` across `g.comp f = hfg` via `Hom.pointMap_map` and `Hom.map_map`. -/
theorem pointMap_map_comp_eq {F K L : Type*} [Field F] [Field K] [Field L]
    [DecidableEq K] [DecidableEq L]
    {W₁ W₂ : WeierstrassCurve F} [W₁.IsElliptic] [W₂.IsElliptic]
    (h : Hom W₁.toAffine W₂.toAffine) {f : F →+* K} {g : K →+* L} {hfg : F →+* L}
    (heq : g.comp f = hfg) (P : (W₁.map f).toAffine.Point) :
    pointCast (by rw [WeierstrassCurve.map_map, heq])
        (((h.map f).pointMap P).mapAlong g g.injective) =
      (h.map hfg).pointMap
        (pointCast (by rw [WeierstrassCurve.map_map, heq]) (P.mapAlong g g.injective)) := by
  classical
  subst heq
  rw [← Hom.pointMap_map, Hom.map_map]
  rfl

/-- Transport `Isogeny.map` across an equality `g.comp f = hfg` of base field homomorphisms. -/
theorem isogeny_map_map_eq_of_comp {F K L : Type*} [Field F] [Field K] [Field L]
    {W₁ W₂ : WeierstrassCurve F} (φ : Isogeny W₁.toAffine W₂.toAffine)
    {f : F →+* K} {g : K →+* L} {hfg : F →+* L} (heq : g.comp f = hfg) :
    (variableChangeIsogeny (W₁ := (W₂.map f).map g) (W₂ := W₂.map hfg) 1
        (by rw [one_smul, WeierstrassCurve.map_map, heq])).comp ((φ.map f).map g) =
      (φ.map hfg).comp
        (variableChangeIsogeny (W₁ := (W₁.map f).map g) (W₂ := W₁.map hfg) 1
          (by rw [one_smul, WeierstrassCurve.map_map, heq])) := by
  subst heq
  rw [Isogeny.map_map]
  change (variableChangeIsogeny 1 (one_smul _ (W₂.map (g.comp f)))).comp (φ.map (g.comp f)) =
    (φ.map (g.comp f)).comp (variableChangeIsogeny 1 (one_smul _ (W₁.map (g.comp f))))
  rw [variableChangeIsogeny_one, variableChangeIsogeny_one, Isogeny.id_comp, Isogeny.comp_id]

/-- Post-composing a Vélu isogeny with a change-of-variables isogeny is separable with the same
kernel `Φ`. -/
theorem isSeparable_and_ker_variableChangeIsogeny_comp_velu {F : Type*} [Field F] [DecidableEq F]
    {W W' : WeierstrassCurve F} [W.IsElliptic]
    (Φ : AddSubgroup (W⁄F).toAffine.Point) [Finite Φ]
    (C : VariableChange F) (hC : C • veluCurve W.toAffine Φ = W') :
    let ψ := (variableChangeIsogeny C hC).comp (veluIsogeny W.toAffine Φ)
    Algebra.IsSeparable ψ.fieldPullback.fieldRange W.toAffine.FunctionField ∧ ψ.ker = Φ := by
  intro ψ
  have htop : (variableChangeIsogeny C hC).fieldPullback.fieldRange = ⊤ := by
    rw [eq_top_iff]; intro z _
    have hc : (variableChangeIsogeny C hC).fieldPullback.comp
        (variableChangeIsogeny C⁻¹ (by rw [← hC, inv_smul_smul])).fieldPullback =
        AlgHom.id F _ := by
      rw [← Isogeny.comp_fieldPullback, variableChangeIsogeny_inv_comp, Isogeny.id_fieldPullback]
    exact AlgHom.mem_fieldRange.mpr ⟨_, AlgHom.congr_fun hc z⟩
  have hsep_vc : Algebra.IsSeparable (variableChangeIsogeny C hC).fieldPullback.fieldRange
      (veluCurve W.toAffine Φ).toAffine.FunctionField := by
    rw [htop]
    refine ⟨fun x ↦ ?_⟩
    change (minpoly (⊤ : IntermediateField F _) x).Separable
    have hx : x = algebraMap (⊤ : IntermediateField F _) _ ⟨x, trivial⟩ := rfl
    rw [hx, minpoly.eq_X_sub_C]
    exact Polynomial.separable_X_sub_C
  have hsep : Algebra.IsSeparable ψ.fieldPullback.fieldRange W.toAffine.FunctionField :=
    (isSeparable_comp_iff _ _).mpr ⟨hsep_vc, inferInstance⟩
  have hfr : ψ.fieldPullback.fieldRange = (veluIsogeny W.toAffine Φ).fieldPullback.fieldRange := by
    ext z
    rw [Isogeny.comp_fieldPullback, AlgHom.mem_fieldRange, AlgHom.mem_fieldRange]
    constructor
    · rintro ⟨w, rfl⟩; exact ⟨_, rfl⟩
    · rintro ⟨w, rfl⟩
      obtain ⟨u, rfl⟩ := AlgHom.mem_fieldRange.mp (htop.symm ▸ (trivial : w ∈ ⊤))
      exact ⟨u, rfl⟩
  exact ⟨hsep, by rw [Isogeny.ker_def, hfr, ← Isogeny.ker_def, ker_veluIsogeny]⟩

end PaperLib.GaloisRepresentation.ModularNewform.TateAlgDescent
