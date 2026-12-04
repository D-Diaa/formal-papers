module

public import PaperLib.RepresentationTheory.ModPGeometricSatake.ChevalleyBigCell
public import PaperLib.RepresentationTheory.Reductive.Satake
public import Mathlib.NumberTheory.LocalField.Basic
public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Mathlib.RingTheory.Valuation.LocalSubring
public import Mathlib.Topology.Algebra.Group.Subgroup
public import Mathlib.Topology.Algebra.Group.Units
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Topology
public import TauCeti.Topology.Algebra.PointTopology.IntegralPoints

/-!
# Local-Ring Generation, Iwasawa Decomposition, and Hyperspecial Hecke Triple

Completes the structure theory of the integral Chevalley group scheme `D` built in
`ChevalleyBigCell`:

1. **Step C (`generatedSubgroup_eq_top_of_charZero`)**: for every field `K` of characteristic `0`,
   every point `g : D.points K` lies in `D.generatedSubgroup K`.
2. **Step D (`span_weylTranslateDenom_eq_top`)**: the left Weyl translates
   `{D.weylTranslateDenom w | w ∈ W}` of the big-cell denominator generate the unit ideal of
   `D.coordRing`.
3. **Step E (`generatedSubgroup_eq_top_of_isLocalRing`, `exists_iwasawa`)**: over EVERY local
   commutative ring `A` (in particular every field `F` of arbitrary characteristic and every
   valuation subring `V`, including `𝒪[F]`), `D.generatedSubgroup A = ⊤`; hence full Iwasawa
   decomposition `G(F) = B⁺(F) * G(V)` holds over every valued field `F`.
4. **Hyperspecial Hecke triple (`isHeckeTriple_integralPoints`)**: for a non-Archimedean local
   field `F`, the integral points `G(𝒪[F]) ≤ G(F)` form a compact open subgroup, hence a
   diagonal Hecke triple `IsHeckeTriple ⊤ G(𝒪[F]) G(𝒪[F])`.
-/

public section

open scoped TensorProduct ValuativeRel Pointwise
open Multiplicative WithConv TauCeti

namespace TauCeti.DynkinType.ChevalleyDatum

universe u v v'

section HopfTranslate

variable {R H K A : Type*} [CommRing R] [CommRing H] [HopfAlgebra R H]
  [CommRing K] [Algebra R K] [CommRing A] [Algebra R A]

private theorem mapValue_ofConv_apply {B : Type*} [CommRing B] [Algebra R B]
    (f : A →ₐ[R] B) (q : WithConv (H →ₐ[R] A)) (x : H) :
    (AlgHom.mapValue f q).ofConv x = f (q.ofConv x) := by
  rw [AlgHom.mapValue_apply, WithConv.ofConv_toConv, AlgHom.comp_apply]

/-- Left translation on `H ⊗[R] K` induced by a `K`-point `q : WithConv (H →ₐ[R] K)`. -/
private noncomputable def hopfLeftTranslate (q : WithConv (H →ₐ[R] K)) :
    H ⊗[R] K →ₐ[R] H ⊗[R] K :=
  Algebra.TensorProduct.lift
    (AlgHom.mapValue (Algebra.TensorProduct.includeRight (R := R) (A := H) (B := K)) q *
      toConv (Algebra.TensorProduct.includeLeft (R := R) (S := R) (A := H) (B := K))).ofConv
    Algebra.TensorProduct.includeRight fun _ _ => mul_comm _ _

private theorem hopfLeftTranslate_comp_includeRight (q : WithConv (H →ₐ[R] K)) :
    (hopfLeftTranslate q).comp
      (Algebra.TensorProduct.includeRight (R := R) (A := H) (B := K)) =
      Algebra.TensorProduct.includeRight :=
  Algebra.TensorProduct.lift_comp_includeRight _ _ fun _ _ => Commute.all _ _

private theorem hopfLeftTranslate_comp_includeLeft (q : WithConv (H →ₐ[R] K)) :
    (hopfLeftTranslate q).comp
      (Algebra.TensorProduct.includeLeft (R := R) (S := R) (A := H) (B := K)) =
      (AlgHom.mapValue (Algebra.TensorProduct.includeRight (R := R) (A := H) (B := K)) q *
        toConv (Algebra.TensorProduct.includeLeft (R := R) (S := R) (A := H) (B := K))).ofConv :=
  Algebra.TensorProduct.lift_comp_includeLeft _ _ fun _ _ => Commute.all _ _

private theorem hopfLeftTranslate_one :
    hopfLeftTranslate (R := R) (H := H) (K := K) 1 = AlgHom.id R (H ⊗[R] K) := by
  apply Algebra.TensorProduct.ext
  · rw [hopfLeftTranslate_comp_includeLeft, map_one, one_mul, AlgHom.id_comp]
  · ext c
    have h := congrArg (fun f : K →ₐ[R] H ⊗[R] K => f c) (hopfLeftTranslate_comp_includeRight
      (R := R) (H := H) (K := K) 1)
    simpa only [AlgHom.comp_apply, AlgHom.id_apply, AlgHom.restrictScalars_apply] using h

private theorem hopfLeftTranslate_comp (q₁ q₂ : WithConv (H →ₐ[R] K)) :
    (hopfLeftTranslate q₂).comp (hopfLeftTranslate q₁) = hopfLeftTranslate (q₁ * q₂) := by
  apply Algebra.TensorProduct.ext
  · rw [AlgHom.comp_assoc, hopfLeftTranslate_comp_includeLeft,
      hopfLeftTranslate_comp_includeLeft]
    have hmv : AlgHom.mapValue (hopfLeftTranslate q₂)
        (AlgHom.mapValue (Algebra.TensorProduct.includeRight (R := R) (A := H) (B := K)) q₁ *
          toConv (Algebra.TensorProduct.includeLeft (R := R) (S := R) (A := H) (B := K))) =
        AlgHom.mapValue (Algebra.TensorProduct.includeRight (R := R) (A := H) (B := K))
          (q₁ * q₂) *
          toConv (Algebra.TensorProduct.includeLeft (R := R) (S := R) (A := H) (B := K)) := by
      rw [map_mul, map_mul, mul_assoc]
      congr 1
      · apply WithConv.ofConv_injective
        rw [AlgHom.mapValue_apply, WithConv.ofConv_toConv, AlgHom.mapValue_apply,
          WithConv.ofConv_toConv, ← AlgHom.comp_assoc, hopfLeftTranslate_comp_includeRight]
      · apply WithConv.ofConv_injective
        rw [AlgHom.mapValue_apply, WithConv.ofConv_toConv, WithConv.ofConv_toConv]
        exact hopfLeftTranslate_comp_includeLeft q₂
    have h := congrArg WithConv.ofConv hmv
    rw [AlgHom.mapValue_apply, WithConv.ofConv_toConv] at h
    exact h
  · ext c
    simp only [AlgHom.comp_apply, AlgHom.restrictScalars_apply]
    have h1 := congrArg (fun f : K →ₐ[R] H ⊗[R] K => f c)
      (hopfLeftTranslate_comp_includeRight q₁)
    have h2 := congrArg (fun f : K →ₐ[R] H ⊗[R] K => f c)
      (hopfLeftTranslate_comp_includeRight q₂)
    have h3 := congrArg (fun f : K →ₐ[R] H ⊗[R] K => f c)
      (hopfLeftTranslate_comp_includeRight (q₁ * q₂))
    simp only [AlgHom.comp_apply] at h1 h2 h3
    rw [h1, h2, h3]

private theorem hopfLeftTranslate_injective (q : WithConv (H →ₐ[R] K)) :
    Function.Injective (hopfLeftTranslate q) := by
  intro x y hxy
  have h := congrArg (hopfLeftTranslate q⁻¹) hxy
  have hcomp := hopfLeftTranslate_comp q q⁻¹
  rw [mul_inv_cancel, hopfLeftTranslate_one] at hcomp
  have hx := congrArg (fun f : H ⊗[R] K →ₐ[R] H ⊗[R] K => f x) hcomp
  have hy := congrArg (fun f : H ⊗[R] K →ₐ[R] H ⊗[R] K => f y) hcomp
  simpa only [AlgHom.comp_apply, AlgHom.id_apply] using hx.symm.trans (h.trans hy)

/-- Left translation on `H` itself induced by a base-ring point `q : WithConv (H →ₐ[R] R)`. -/
private noncomputable def hopfLeftTranslateBase (q : WithConv (H →ₐ[R] R)) : H →ₐ[R] H :=
  (AlgHom.mapValue (Algebra.ofId R H) q * toConv (AlgHom.id R H)).ofConv

private theorem mapValue_hopfLeftTranslateBase (q : WithConv (H →ₐ[R] R))
    (ψ : WithConv (H →ₐ[R] A)) :
    ψ.ofConv.comp (hopfLeftTranslateBase q) =
      (AlgHom.mapValue (Algebra.ofId R A) q * ψ).ofConv := by
  have h := congrArg WithConv.ofConv (map_mul (AlgHom.mapValue (H := H) ψ.ofConv)
    (AlgHom.mapValue (Algebra.ofId R H) q) (toConv (AlgHom.id R H)))
  have hL : (AlgHom.mapValue (H := H) ψ.ofConv
      (AlgHom.mapValue (Algebra.ofId R H) q * toConv (AlgHom.id R H))).ofConv =
      ψ.ofConv.comp (hopfLeftTranslateBase q) := by
    rw [AlgHom.mapValue_apply, WithConv.ofConv_toConv]; rfl
  have hR1 : AlgHom.mapValue (H := H) ψ.ofConv (AlgHom.mapValue (Algebra.ofId R H) q) =
      AlgHom.mapValue (Algebra.ofId R A) q := by
    apply WithConv.ofConv_injective
    rw [AlgHom.mapValue_apply, WithConv.ofConv_toConv, AlgHom.mapValue_apply,
      WithConv.ofConv_toConv, AlgHom.mapValue_apply, WithConv.ofConv_toConv,
      ← AlgHom.comp_assoc, Algebra.comp_ofId]
  have hR2 : AlgHom.mapValue (H := H) ψ.ofConv (toConv (AlgHom.id R H)) = ψ := by
    apply WithConv.ofConv_injective
    rw [AlgHom.mapValue_apply, WithConv.ofConv_toConv, WithConv.ofConv_toConv, AlgHom.comp_id]
  rw [hL, hR1, hR2] at h
  exact h

private theorem hopfLeftTranslate_apply_ne_zero {B BK : Type*}
    [Module.Flat R K] [CommRing B] [Algebra R B] [CommRing BK] [Algebra R BK]
    (eBK : B ⊗[R] K ≃ₐ[R] BK) (ιB : B →ₐ[R] BK) (ιK : K →ₐ[R] BK)
    (heBK_left : ∀ b, eBK (b ⊗ₜ[R] 1) = ιB b)
    (heBK_right : ∀ c, eBK (1 ⊗ₜ[R] c) = ιK c)
    (α : H →ₐ[R] B) (hα : Function.Injective α)
    (q : WithConv (H →ₐ[R] K)) (Δ : H) (hΔ : ιB (α Δ) ≠ 0) :
    (AlgHom.mapValue ιK q * AlgHom.mapValue ιB (toConv α)).ofConv Δ ≠ 0 := by
  let e : H ⊗[R] K →ₐ[R] BK :=
    eBK.toAlgHom.comp (Algebra.TensorProduct.map α (AlgHom.id R K))
  have hrT_inj : Function.Injective (Algebra.TensorProduct.map α (AlgHom.id R K)) := by
    have h1 : Function.Injective (α.toLinearMap.rTensor K) :=
      Module.Flat.rTensor_preserves_injective_linearMap α.toLinearMap hα
    have hcomp : (Algebra.TensorProduct.map α (AlgHom.id R K) : H ⊗[R] K → B ⊗[R] K) =
        α.toLinearMap.rTensor K := by
      funext z; induction z using TensorProduct.inductionOn with
      | tmul a b => simp
      | add x y hx hy => simp [hx, hy]
    rw [hcomp]; exact h1
  have he_inj : Function.Injective e := eBK.injective.comp hrT_inj
  have he_tmul (x : H) (c : K) : e (x ⊗ₜ[R] c) = ιB (α x) * ιK c := by
    have hx1 : e (x ⊗ₜ[R] 1) = ιB (α x) := by
      change eBK (α x ⊗ₜ[R] 1) = _; exact heBK_left (α x)
    have h1c : e (1 ⊗ₜ[R] c) = ιK c := by
      change eBK (α 1 ⊗ₜ[R] c) = _; rw [map_one]; exact heBK_right c
    have hmul : (x ⊗ₜ[R] (1 : K)) * ((1 : H) ⊗ₜ[R] c) = x ⊗ₜ[R] c := by
      rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
    rw [← hmul, map_mul, hx1, h1c]
  have he_left : e.comp (Algebra.TensorProduct.includeLeft (R := R) (S := R)
      (A := H) (B := K)) = ιB.comp α := by
    ext x; simp only [AlgHom.comp_apply, Algebra.TensorProduct.includeLeft_apply]
    rw [he_tmul, map_one, mul_one]
  have he_right : e.comp (Algebra.TensorProduct.includeRight (R := R)
      (A := H) (B := K)) = ιK := by
    ext c; simp only [AlgHom.comp_apply, Algebra.TensorProduct.includeRight_apply]
    rw [he_tmul, map_one, map_one, one_mul]
  have htrans : (e.comp (hopfLeftTranslate q)).comp
      (Algebra.TensorProduct.includeLeft (R := R) (S := R) (A := H) (B := K)) =
      (AlgHom.mapValue ιK q * AlgHom.mapValue ιB (toConv α)).ofConv := by
    rw [AlgHom.comp_assoc, hopfLeftTranslate_comp_includeLeft]
    have hmv : AlgHom.mapValue e
        (AlgHom.mapValue (Algebra.TensorProduct.includeRight (R := R) (A := H) (B := K)) q *
          toConv (Algebra.TensorProduct.includeLeft (R := R) (S := R) (A := H) (B := K))) =
        AlgHom.mapValue ιK q * AlgHom.mapValue ιB (toConv α) := by
      rw [map_mul]
      congr 1
      · apply WithConv.ofConv_injective
        rw [AlgHom.mapValue_apply, WithConv.ofConv_toConv, AlgHom.mapValue_apply,
          WithConv.ofConv_toConv, AlgHom.mapValue_apply, WithConv.ofConv_toConv,
          ← AlgHom.comp_assoc, he_right]
      · apply WithConv.ofConv_injective
        rw [AlgHom.mapValue_apply, WithConv.ofConv_toConv, WithConv.ofConv_toConv,
          AlgHom.mapValue_apply, WithConv.ofConv_toConv, WithConv.ofConv_toConv, he_left]
    have h := congrArg WithConv.ofConv hmv
    rw [AlgHom.mapValue_apply, WithConv.ofConv_toConv] at h
    exact h
  rw [← htrans]
  simp only [AlgHom.comp_apply, Algebra.TensorProduct.includeLeft_apply]
  intro h0
  have h1 : hopfLeftTranslate q (Δ ⊗ₜ[R] (1 : K)) = 0 := he_inj (h0.trans (map_zero e).symm)
  have h2 : Δ ⊗ₜ[R] (1 : K) = 0 := hopfLeftTranslate_injective q (h1.trans (map_zero _).symm)
  have h3 : ιB (α Δ) = 0 := by
    have := congrArg e h2
    rw [he_tmul, map_one, mul_one, map_zero] at this
    exact this
  exact hΔ h3

end HopfTranslate

section BasicPoints

variable {t : DynkinType} {ht : t.Valid} (D : ChevalleyDatum t ht)

/-- Universe-polymorphic naturality of `mulEquiv.symm` under a ring homomorphism
`φ : A →+* B`. -/
theorem mulEquiv_symm_map {A : Type v} {B : Type v'} [CommRing A] [CommRing B]
    [Algebra ℤ A] [Algebra ℤ B] (φ : A →+* B) (g : D.points A) (y : D.coordRing) :
    ((D.pointsPresentation (CommAlgCat.of ℤ B)).mulEquiv.symm
      ((D.pointsPresentation A).map (D.pointsPresentation B) φ g)).ofConv y =
      φ (((D.pointsPresentation (CommAlgCat.of ℤ A)).mulEquiv.symm g).ofConv y) := by
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
  have hmk : (CommHopfAlgCat.mkQuotient (GeneralLinear.coordinateHopfAlgebra ℤ D.dim)
      D.definingIdeal).hom x = Ideal.Quotient.mk D.definingIdeal.toIdeal x := rfl
  have hqB := GeneralLinear.IntegralPointsPresentation.quotientPointsHom_mulEquiv_symm
    (D.pointsPresentation (CommAlgCat.of ℤ B))
    ((D.pointsPresentation A).map (D.pointsPresentation B) φ g)
  have hqA := GeneralLinear.IntegralPointsPresentation.quotientPointsHom_mulEquiv_symm
    (D.pointsPresentation (CommAlgCat.of ℤ A)) g
  have hL : ((D.pointsPresentation (CommAlgCat.of ℤ B)).mulEquiv.symm
        ((D.pointsPresentation A).map (D.pointsPresentation B) φ g)).ofConv
        (Ideal.Quotient.mk D.definingIdeal.toIdeal x) =
      ((GeneralLinear.pointsMulEquiv (R := ℤ) D.dim).symm
        (((D.pointsPresentation A).map (D.pointsPresentation B) φ g : D.points B) :
          Matrix.GeneralLinearGroup (Fin D.dim) B)).ofConv x := by
    rw [← hqB, ← hmk, CommHopfAlgCat.quotientPointsHom_apply_apply]; rfl
  have hR : ((D.pointsPresentation (CommAlgCat.of ℤ A)).mulEquiv.symm g).ofConv
        (Ideal.Quotient.mk D.definingIdeal.toIdeal x) =
      ((GeneralLinear.pointsMulEquiv (R := ℤ) D.dim).symm
        (g : Matrix.GeneralLinearGroup (Fin D.dim) A)).ofConv x := by
    rw [← hqA, ← hmk, CommHopfAlgCat.quotientPointsHom_apply_apply]; rfl
  rw [hL, hR]
  let φAlg : A →ₐ[ℤ] B :=
    { φ with
      commutes' := fun n => by
        change φ (algebraMap ℤ A n) = algebraMap ℤ B n
        rw [eq_intCast, map_intCast, eq_intCast] }
  have hm := GeneralLinear.mapValue_pointsMulEquiv_symm_apply (R := ℤ) D.dim φAlg
    (g : Matrix.GeneralLinearGroup (Fin D.dim) A)
  have hmx := congrArg (fun p : WithConv (_ →ₐ[ℤ] B) => p.ofConv x) hm
  rw [AlgHom.mapValue_apply, WithConv.ofConv_toConv, AlgHom.comp_apply] at hmx
  rw [GeneralLinear.IntegralPointsPresentation.coe_map]
  exact hmx.symm

private theorem mulEquiv_symm_congr {A : Type v} [CommRing A] [Algebra ℤ A]
    {g₁ g₂ : D.points A} (h : g₁ = g₂) (y : D.coordRing) :
    ((D.pointsPresentation (CommAlgCat.of ℤ A)).mulEquiv.symm g₁).ofConv y =
      ((D.pointsPresentation (CommAlgCat.of ℤ A)).mulEquiv.symm g₂).ofConv y := by
  cases h; rfl

/-- Ring homomorphisms preserve `D.generatedSubgroup`. -/
theorem map_mem_generatedSubgroup {A : Type v} {B : Type v'} [CommRing A] [CommRing B]
    (φ : A →+* B) {g : D.points A} (hg : g ∈ D.generatedSubgroup A) :
    (D.pointsPresentation A).map (D.pointsPresentation B) φ g ∈ D.generatedSubgroup B := by
  have hle : D.generatedSubgroup A ≤
      Subgroup.comap ((D.pointsPresentation A).map (D.pointsPresentation B) φ)
        (D.generatedSubgroup B) := by
    rw [D.generatedSubgroup_def, Subgroup.closure_le]
    rintro _ (hx | ⟨s, rfl⟩)
    · rw [Set.mem_iUnion] at hx; obtain ⟨γ, u, rfl⟩ := hx
      change (D.pointsPresentation A).map (D.pointsPresentation B) φ
        (D.rootSubgroupPoints γ A u) ∈ D.generatedSubgroup B
      rw [D.map_rootSubgroupPoints]
      exact D.rootSubgroupPoints_mem_generatedSubgroup B γ _
    · change (D.pointsPresentation A).map (D.pointsPresentation B) φ
        (D.torusPoints A s) ∈ D.generatedSubgroup B
      rw [D.map_torusPoints]
      exact D.torusPoints_mem_generatedSubgroup B _
  exact hle hg

private theorem torusPoints_apply_matrix {A : Type v} [CommRing A] (s : Fin t.rank → Aˣ)
    (r c : Fin D.dim) :
    ((D.torusPoints A s : Matrix.GeneralLinearGroup (Fin D.dim) A) :
      Matrix (Fin D.dim) (Fin D.dim) A) r c =
      if r = c then (torusCharacter s (D.coordinateWeight r) : A) else 0 := by
  rw [D.coe_torusPoints, UniversalEnvelopingAlgebra.kostantTorusMatrix_apply, diagGL_apply]

/-- Every element in the big cell `U⁻(A) * T(A) * U⁺(A)` has unit leading weight-block
minors. -/
theorem isUnit_leading_minors_of_bigCell {A : Type v} [CommRing A]
    {uNeg : D.points A} (hN : uNeg ∈ D.negativePoints A)
    (s : Fin t.rank → Aˣ)
    {uPos : D.points A} (hP : uPos ∈ D.positivePoints A) (i : Fin D.dim) :
    IsUnit ((((uNeg * D.torusPoints A s * uPos : D.points A) :
      Matrix.GeneralLinearGroup (Fin D.dim) A) :
      Matrix (Fin D.dim) (Fin D.dim) A).toSquareBlockProp
        fun j => D.weightRankFun j ≤ D.weightRankFun i).det := by
  have hldu : (((uNeg * D.torusPoints A s * uPos : D.points A) :
        Matrix.GeneralLinearGroup (Fin D.dim) A) : Matrix (Fin D.dim) (Fin D.dim) A) =
      ((uNeg : Matrix.GeneralLinearGroup (Fin D.dim) A) : Matrix (Fin D.dim) (Fin D.dim) A) *
      ((D.torusPoints A s : Matrix.GeneralLinearGroup (Fin D.dim) A) :
        Matrix (Fin D.dim) (Fin D.dim) A) *
      ((uPos : Matrix.GeneralLinearGroup (Fin D.dim) A) : Matrix (Fin D.dim) (Fin D.dim) A) := rfl
  rw [hldu, Matrix.det_toSquareBlockProp_blockLDU
    (D.negativePoints_blockUnitriangular_toDual A hN)
    (D.positivePoints_blockUnitriangular A hP) (fun _ _ h₁ h₂ => h₁.trans h₂)]
  have hdiag : ((((D.torusPoints A s : Matrix.GeneralLinearGroup (Fin D.dim) A) :
      Matrix (Fin D.dim) (Fin D.dim) A)).toSquareBlockProp
        fun j => D.weightRankFun j ≤ D.weightRankFun i) =
      Matrix.diagonal fun j =>
        (torusCharacter s (D.coordinateWeight j.1) : A) := by
    ext a b
    simp [Matrix.toSquareBlockProp, Matrix.diagonal, Subtype.ext_iff]
  rw [hdiag, Matrix.det_diagonal]
  exact IsUnit.prod_univ_iff.mpr fun j => (torusCharacter s (D.coordinateWeight j.1)).isUnit

end BasicPoints

section StepC

variable {t : DynkinType} {ht : t.Valid} (D : ChevalleyDatum t ht)

private theorem mulEquiv_symm_mul_gBig_ne_zero (K : Type v) [Field K] [CharZero K]
    (g : D.points K) :
    let B := BigCellRing t ℤ
    let BK := BigCellRing t K
    let ιK_BK : K →ₐ[ℤ] BK :=
      (IsScalarTower.toAlgHom ℤ (MvPolynomial (Fin t.numRoots ⊕ Fin t.rank) K) BK).comp
        MvPolynomial.C.toIntAlgHom
    let ιB_BK : B →ₐ[ℤ] BK := evalBigCell t (bigCellRootVar t K) (bigCellTorusUnit t K)
    let gBK : D.points BK :=
      (D.pointsPresentation K).map (D.pointsPresentation BK) ιK_BK.toRingHom g
    let gBigBK : D.points BK :=
      (D.pointsPresentation B).map (D.pointsPresentation BK) ιB_BK.toRingHom (D.gBig ℤ)
    ((D.pointsPresentation (CommAlgCat.of ℤ BK)).mulEquiv.symm (gBK * gBigBK)).ofConv
      D.bigCellDenom ≠ 0 := by
  intro B BK ιK_BK ιB_BK gBK gBigBK
  let eBK : B ⊗[ℤ] K ≃ₐ[ℤ] BK := bigCellTensorEquiv t K
  let qg : WithConv (D.coordRing →ₐ[ℤ] K) :=
    (D.pointsPresentation (CommAlgCat.of ℤ K)).mulEquiv.symm g
  have hgBig_pt : ((D.pointsPresentation (CommAlgCat.of ℤ B)).mulEquiv.symm (D.gBig ℤ)).ofConv =
      D.bigCellHom := by
    ext y; obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
    have hq := GeneralLinear.IntegralPointsPresentation.quotientPointsHom_mulEquiv_symm
      (D.pointsPresentation (CommAlgCat.of ℤ B)) (D.gBig ℤ)
    have hmk : (CommHopfAlgCat.mkQuotient (GeneralLinear.coordinateHopfAlgebra ℤ D.dim)
        D.definingIdeal).hom x = Ideal.Quotient.mk D.definingIdeal.toIdeal x := rfl
    rw [← hmk, D.bigCellHom_mkQuotient]
    have hx := congrArg (fun p : WithConv (_ →ₐ[ℤ] B) => p.ofConv x) hq
    rw [CommHopfAlgCat.quotientPointsHom_apply_apply] at hx
    have hcomp := congrArg (fun f : _ →ₐ[ℤ] B => f x)
      (D.comp_bigCellAmbientHom_eq_symm_map (AlgHom.id ℤ B))
    rw [AlgHom.id_comp] at hcomp
    change D.bigCellAmbientHom x =
      ((GeneralLinear.pointsMulEquiv (R := ℤ) D.dim).symm
        (((D.pointsPresentation B).map (D.pointsPresentation B) (RingHom.id B)
          (D.gBig ℤ) : D.points B) : Matrix.GeneralLinearGroup (Fin D.dim) B)).ofConv x at hcomp
    rw [GeneralLinear.IntegralPointsPresentation.map_id] at hcomp
    exact hcomp.trans hx.symm |>.symm
  have h1 : (D.pointsPresentation (CommAlgCat.of ℤ BK)).mulEquiv.symm gBK =
      AlgHom.mapValue ιK_BK qg := by
    apply WithConv.ofConv_injective; ext x
    exact (D.mulEquiv_symm_map ιK_BK.toRingHom g x).trans (mapValue_ofConv_apply ιK_BK qg x).symm
  have h2 : (D.pointsPresentation (CommAlgCat.of ℤ BK)).mulEquiv.symm gBigBK =
      AlgHom.mapValue ιB_BK (toConv D.bigCellHom) := by
    apply WithConv.ofConv_injective; ext x
    exact ((D.mulEquiv_symm_map ιB_BK.toRingHom (D.gBig ℤ) x).trans
      (congrArg ιB_BK (congrArg (fun f : D.coordRing →ₐ[ℤ] B => f x) hgBig_pt))).trans
      (mapValue_ofConv_apply ιB_BK (toConv D.bigCellHom) x).symm
  have hmul_pt :
      (D.pointsPresentation (CommAlgCat.of ℤ BK)).mulEquiv.symm (gBK * gBigBK) =
        AlgHom.mapValue ιK_BK qg * AlgHom.mapValue ιB_BK (toConv D.bigCellHom) :=
    (map_mul ((D.pointsPresentation (CommAlgCat.of ℤ BK)).mulEquiv.symm) gBK gBigBK).trans
      (congrArg₂ (· * ·) h1 h2)
  have hBKdom : IsDomain BK := isDomain_bigCellRing t K
  let _ := hBKdom
  have hKtf : Module.IsTorsionFree ℤ K :=
    Module.IsTorsionFree.of_smul_eq_zero fun n c hnc => by
      rw [zsmul_eq_mul, mul_eq_zero] at hnc
      exact hnc.imp_left fun h => Int.cast_eq_zero.mp h
  let _ := hKtf
  have hne := hopfLeftTranslate_apply_ne_zero eBK ιB_BK ιK_BK
    (fun b => bigCellTensorEquiv_tmul_one t b) (fun c => bigCellTensorEquiv_one_tmul t c)
    D.bigCellHom D.bigCellHom_injective qg D.bigCellDenom
    (D.isUnit_bigCellHom_bigCellDenom.map ιB_BK).ne_zero
  intro h0
  exact hne ((congrArg (fun p : WithConv (D.coordRing →ₐ[ℤ] CommAlgCat.of ℤ BK) =>
    p.ofConv D.bigCellDenom) hmul_pt).symm.trans h0)

/-- **Step C**: Over any field `K` of characteristic `0`, `D.generatedSubgroup K = ⊤`. -/
theorem generatedSubgroup_eq_top_of_charZero (K : Type v) [Field K] [CharZero K] :
    D.generatedSubgroup K = ⊤ := by
  rw [eq_top_iff]; intro g _
  let B := BigCellRing t ℤ
  let BK := BigCellRing t K
  have hBKdom : IsDomain BK := isDomain_bigCellRing t K
  let _ := hBKdom
  let L := FractionRing BK
  let ιK_BK : K →ₐ[ℤ] BK :=
    (IsScalarTower.toAlgHom ℤ (MvPolynomial (Fin t.numRoots ⊕ Fin t.rank) K) BK).comp
      MvPolynomial.C.toIntAlgHom
  let ιB_BK : B →ₐ[ℤ] BK := evalBigCell t (bigCellRootVar t K) (bigCellTorusUnit t K)
  let ιBK_L : BK →ₐ[ℤ] L := IsScalarTower.toAlgHom ℤ BK L
  have hιBK_L_inj : Function.Injective ιBK_L := IsFractionRing.injective BK L
  let ιK_L : K →+* L := ιBK_L.toRingHom.comp ιK_BK.toRingHom
  let gBK : D.points BK := (D.pointsPresentation K).map (D.pointsPresentation BK) ιK_BK.toRingHom g
  let gBigBK : D.points BK :=
    (D.pointsPresentation B).map (D.pointsPresentation BK) ιB_BK.toRingHom (D.gBig ℤ)
  have hdenom_ne := D.mulEquiv_symm_mul_gBig_ne_zero K g
  -- Lift `gBK * gBigBK` to `L = FractionRing BK` and factor in the big cell.
  let gL : D.points L := (D.pointsPresentation K).map (D.pointsPresentation L) ιK_L g
  let gBigL : D.points L :=
    (D.pointsPresentation BK).map (D.pointsPresentation L) ιBK_L.toRingHom gBigBK
  have hgL_eq : (D.pointsPresentation BK).map (D.pointsPresentation L) ιBK_L.toRingHom gBK = gL :=
    (congrArg (fun f : D.points K →* D.points L => f g)
      (GeneralLinear.IntegralPointsPresentation.map_comp (D.pointsPresentation K)
        (D.pointsPresentation BK) (D.pointsPresentation L) ιK_BK.toRingHom ιBK_L.toRingHom)).symm
  have hmulL : (D.pointsPresentation BK).map (D.pointsPresentation L) ιBK_L.toRingHom
      (gBK * gBigBK) = gL * gBigL := by
    rw [map_mul, hgL_eq]
  have hprod_ne : ∏ i : Fin D.dim,
      ((((gL * gBigL : D.points L) : Matrix.GeneralLinearGroup (Fin D.dim) L) :
        Matrix (Fin D.dim) (Fin D.dim) L).toSquareBlockProp
          fun j => D.weightRankFun j ≤ D.weightRankFun i).det ≠ 0 := by
    have heq : ∏ i : Fin D.dim,
        ((((gL * gBigL : D.points L) : Matrix.GeneralLinearGroup (Fin D.dim) L) :
          Matrix (Fin D.dim) (Fin D.dim) L).toSquareBlockProp
            fun j => D.weightRankFun j ≤ D.weightRankFun i).det =
        ιBK_L (((D.pointsPresentation (CommAlgCat.of ℤ BK)).mulEquiv.symm
          (gBK * gBigBK)).ofConv D.bigCellDenom) :=
      (D.eval_bigCellDenom (gL * gBigL)).symm.trans
        ((D.mulEquiv_symm_congr hmulL D.bigCellDenom).symm.trans
          (D.mulEquiv_symm_map ιBK_L.toRingHom (gBK * gBigBK) D.bigCellDenom))
    intro h0
    exact hdenom_ne (hιBK_L_inj ((heq.symm.trans h0).trans (map_zero ιBK_L).symm))
  have hmin_L (i : Fin D.dim) :
      IsUnit ((((gL * gBigL : D.points L) : Matrix.GeneralLinearGroup (Fin D.dim) L) :
        Matrix (Fin D.dim) (Fin D.dim) L).toSquareBlockProp
          fun j => D.weightRankFun j ≤ D.weightRankFun i).det :=
    (IsUnit.prod_univ_iff.mp (isUnit_iff_ne_zero.mpr hprod_ne)) i
  obtain ⟨uNeg, huNeg, s, uPos, huPos, hfac⟩ :=
    D.exists_bigCell_factorization_of_isUnit_leading_minors (gL * gBigL) hmin_L
  have hmul_gen : gL * gBigL ∈ D.generatedSubgroup L := by
    rw [hfac]
    exact mul_mem (mul_mem (D.negativePoints_le_generatedSubgroup L huNeg)
      (D.torusPoints_mem_generatedSubgroup L s)) (D.positivePoints_le_generatedSubgroup L huPos)
  have hgBigL_gen : gBigL ∈ D.generatedSubgroup L :=
    D.map_mem_generatedSubgroup ιBK_L.toRingHom
      (D.map_mem_generatedSubgroup ιB_BK.toRingHom (D.gBig_mem_generatedSubgroup ℤ))
  have hgL_gen : gL ∈ D.generatedSubgroup L := by
    simpa [mul_assoc] using mul_mem hmul_gen (inv_mem hgBigL_gen)
  -- Move `gL` into the big cell by a pinned Weyl element, then descend back to `K`.
  obtain ⟨w, uN', huN', s', uP', huP', hwL⟩ := D.exists_weylRep_inv_mul_mem_bigCell L hgL_gen
  have hmap_wg : (D.pointsPresentation K).map (D.pointsPresentation L) ιK_L
      ((D.weylRep K w)⁻¹ * g) = (D.weylRep L w)⁻¹ * gL := by
    rw [map_mul, map_inv, D.map_weylRep]
  have hmin_K (i : Fin D.dim) :
      IsUnit (((((D.weylRep K w)⁻¹ * g : D.points K) : Matrix.GeneralLinearGroup (Fin D.dim) K) :
        Matrix (Fin D.dim) (Fin D.dim) K).toSquareBlockProp
          fun j => D.weightRankFun j ≤ D.weightRankFun i).det := by
    rw [isUnit_iff_ne_zero]; intro h0
    have hLunit := D.isUnit_leading_minors_of_bigCell huN' s' huP' i
    rw [← hwL, ← hmap_wg] at hLunit
    have hmatL : ((((D.pointsPresentation K).map (D.pointsPresentation L) ιK_L
          ((D.weylRep K w)⁻¹ * g) : D.points L) : Matrix.GeneralLinearGroup (Fin D.dim) L) :
        Matrix (Fin D.dim) (Fin D.dim) L) =
        (((((D.weylRep K w)⁻¹ * g : D.points K) : Matrix.GeneralLinearGroup (Fin D.dim) K) :
          Matrix (Fin D.dim) (Fin D.dim) K)).map ιK_L := by
      ext r c; exact GeneralLinear.IntegralPointsPresentation.coe_map_apply _ _ _ _ r c
    rw [hmatL, Matrix.map_toSquareBlockProp, ← RingHom.mapMatrix_apply, ← RingHom.map_det ιK_L,
      h0, map_zero] at hLunit
    exact hLunit.ne_zero rfl
  obtain ⟨uNK, huNK, sK, uPK, huPK, hfacK⟩ :=
    D.exists_bigCell_factorization_of_isUnit_leading_minors ((D.weylRep K w)⁻¹ * g) hmin_K
  have hwg_gen : (D.weylRep K w)⁻¹ * g ∈ D.generatedSubgroup K := by
    rw [hfacK]
    exact mul_mem (mul_mem (D.negativePoints_le_generatedSubgroup K huNK)
      (D.torusPoints_mem_generatedSubgroup K sK)) (D.positivePoints_le_generatedSubgroup K huPK)
  have hEq : g = D.weylRep K w * ((D.weylRep K w)⁻¹ * g) := by group
  rw [hEq]
  exact mul_mem (D.weylRep_mem_generatedSubgroup K w) hwg_gen

end StepC

section StepDAndE

variable {t : DynkinType} {ht : t.Valid} (D : ChevalleyDatum t ht)

/-- Left Weyl translate `Δ_w ∈ D.coordRing` of the big-cell denominator by
`(D.weylRep ℤ w)⁻¹`. -/
noncomputable def weylTranslateDenom (w : (t.simplyConnectedRootDatum ht).weylGroup) :
    D.coordRing :=
  hopfLeftTranslateBase
    ((D.pointsPresentation (CommAlgCat.of ℤ ℤ)).mulEquiv.symm (D.weylRep ℤ w)⁻¹)
    D.bigCellDenom

private theorem mapValue_ofId_weylRep_inv {A : Type v} [CommRing A] [Algebra ℤ A]
    (w : (t.simplyConnectedRootDatum ht).weylGroup) :
    AlgHom.mapValue (Algebra.ofId ℤ (CommAlgCat.of ℤ A))
        ((D.pointsPresentation (CommAlgCat.of ℤ ℤ)).mulEquiv.symm (D.weylRep ℤ w)⁻¹) =
      (D.pointsPresentation (CommAlgCat.of ℤ A)).mulEquiv.symm (D.weylRep A w)⁻¹ := by
  have hmapW : (D.pointsPresentation ℤ).map (D.pointsPresentation A) (algebraMap ℤ A)
      (D.weylRep ℤ w)⁻¹ = (D.weylRep A w)⁻¹ := by
    rw [map_inv, D.map_weylRep]
  apply WithConv.ofConv_injective
  ext x
  have hnat := D.mulEquiv_symm_map (algebraMap ℤ A) (D.weylRep ℤ w)⁻¹ x
  exact (mapValue_ofConv_apply (Algebra.ofId ℤ (CommAlgCat.of ℤ A))
    ((D.pointsPresentation (CommAlgCat.of ℤ ℤ)).mulEquiv.symm (D.weylRep ℤ w)⁻¹) x).trans
    (((D.mulEquiv_symm_congr hmapW x).symm.trans hnat).symm)

/-- Evaluating `D.weylTranslateDenom w` at `g : D.points A` gives the product of leading minors of
`(D.weylRep A w)⁻¹ * g`. -/
theorem eval_weylTranslateDenom {A : Type v} [CommRing A] [Algebra ℤ A]
    (w : (t.simplyConnectedRootDatum ht).weylGroup) (g : D.points A) :
    ((D.pointsPresentation (CommAlgCat.of ℤ A)).mulEquiv.symm g).ofConv
        (D.weylTranslateDenom w) =
      ∏ i : Fin D.dim,
        (((((D.weylRep A w)⁻¹ * g : D.points A) : Matrix.GeneralLinearGroup (Fin D.dim) A) :
          Matrix (Fin D.dim) (Fin D.dim) A).toSquareBlockProp
            fun j => D.weightRankFun j ≤ D.weightRankFun i).det := by
  let qZ := (D.pointsPresentation (CommAlgCat.of ℤ ℤ)).mulEquiv.symm (D.weylRep ℤ w)⁻¹
  let ψA := (D.pointsPresentation (CommAlgCat.of ℤ A)).mulEquiv.symm g
  have h1 : ψA.ofConv (D.weylTranslateDenom w) =
      (AlgHom.mapValue (Algebra.ofId ℤ (CommAlgCat.of ℤ A)) qZ * ψA).ofConv D.bigCellDenom :=
    congrArg (fun f : D.coordRing →ₐ[ℤ] CommAlgCat.of ℤ A => f D.bigCellDenom)
      (mapValue_hopfLeftTranslateBase (A := CommAlgCat.of ℤ A) qZ ψA)
  have h2 : AlgHom.mapValue (Algebra.ofId ℤ (CommAlgCat.of ℤ A)) qZ * ψA =
      (D.pointsPresentation (CommAlgCat.of ℤ A)).mulEquiv.symm ((D.weylRep A w)⁻¹ * g) :=
    (congrArg (· * ψA) (D.mapValue_ofId_weylRep_inv (A := A) w)).trans
      (map_mul ((D.pointsPresentation (CommAlgCat.of ℤ A)).mulEquiv.symm)
        (D.weylRep A w)⁻¹ g).symm
  exact h1.trans ((congrArg (fun p : WithConv (D.coordRing →ₐ[ℤ] CommAlgCat.of ℤ A) =>
    p.ofConv D.bigCellDenom) h2).trans (D.eval_bigCellDenom ((D.weylRep A w)⁻¹ * g)))

/-- Integral Borel descent: if `b ∈ D.borelSubgroup K` lies in the image of `D.points V` for a
valuation subring `V : ValuationSubring K`, its preimage lies in `D.borelSubgroup V`. -/
theorem mem_borelSubgroup_of_map_mem_borelSubgroup {K : Type v} [Field K]
    (V : ValuationSubring K) {bV : D.points V}
    (hb : (D.pointsPresentation V).map (D.pointsPresentation K) V.subtype bV ∈
      D.borelSubgroup K) :
    bV ∈ D.borelSubgroup V := by
  let ι : D.points V →* D.points K :=
    (D.pointsPresentation V).map (D.pointsPresentation K) V.subtype
  have hι_inj : Function.Injective ι :=
    (D.pointsPresentation V).map_injective (D.pointsPresentation K) V.subtype_injective
  obtain ⟨u, huP, s, hEq⟩ := (D.mem_borelSubgroup_iff K).mp hb
  -- Diagonal entries of `b` and `b⁻¹` give units in `V`, yielding `sV : Fin t.rank → Vˣ`.
  have hdiag_mem (j : Fin D.dim) : (torusCharacter s (D.coordinateWeight j) : K) ∈ V := by
    have hjj : ((((u * D.torusPoints K s : D.points K) : Matrix.GeneralLinearGroup (Fin D.dim) K) :
        Matrix (Fin D.dim) (Fin D.dim) K) j j) =
        (torusCharacter s (D.coordinateWeight j) : K) := by
      have hmul : (((u * D.torusPoints K s : D.points K) :
            Matrix.GeneralLinearGroup (Fin D.dim) K) : Matrix (Fin D.dim) (Fin D.dim) K) j j =
          ∑ k : Fin D.dim,
            ((u : Matrix.GeneralLinearGroup (Fin D.dim) K) : Matrix (Fin D.dim) (Fin D.dim) K) j k *
            ((D.torusPoints K s : Matrix.GeneralLinearGroup (Fin D.dim) K) :
              Matrix (Fin D.dim) (Fin D.dim) K) k j := rfl
      rw [hmul, Finset.sum_eq_single j]
      · rw [(D.positivePoints_blockUnitriangular K huP).apply_of_eq rfl, Matrix.one_apply_eq,
          D.torusPoints_apply_matrix]
        simp only [↓reduceIte, one_mul]
      · intro k _ hkj
        rw [D.torusPoints_apply_matrix]
        simp only [hkj, ↓reduceIte, mul_zero]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    have hEq_jj := congrArg (fun x : D.points K =>
      ((x : Matrix.GeneralLinearGroup (Fin D.dim) K) : Matrix (Fin D.dim) (Fin D.dim) K) j j) hEq
    rw [← hjj, hEq_jj]
    have hc := GeneralLinear.IntegralPointsPresentation.coe_map_apply
      (D.pointsPresentation V) (D.pointsPresentation K) V.subtype bV j j
    rw [hc]; exact ((((bV : Matrix.GeneralLinearGroup (Fin D.dim) V) :
      Matrix (Fin D.dim) (Fin D.dim) V) j j)).2
  have hdiag_inv_mem (j : Fin D.dim) :
      ((torusCharacter s (D.coordinateWeight j))⁻¹ : K) ∈ V := by
    have hinvEq : D.torusPoints K s⁻¹ * u⁻¹ = ι bV⁻¹ := by
      rw [map_inv (D.torusPoints K), ← mul_inv_rev, hEq, ← map_inv ι]
    have hjj : ((((D.torusPoints K s⁻¹ * u⁻¹ : D.points K) :
        Matrix.GeneralLinearGroup (Fin D.dim) K) : Matrix (Fin D.dim) (Fin D.dim) K) j j) =
        ((torusCharacter s (D.coordinateWeight j))⁻¹ : K) := by
      have hmul : (((D.torusPoints K s⁻¹ * u⁻¹ : D.points K) :
            Matrix.GeneralLinearGroup (Fin D.dim) K) : Matrix (Fin D.dim) (Fin D.dim) K) j j =
          ∑ k : Fin D.dim,
            ((D.torusPoints K s⁻¹ : Matrix.GeneralLinearGroup (Fin D.dim) K) :
              Matrix (Fin D.dim) (Fin D.dim) K) j k *
            (((u⁻¹ : D.points K) : Matrix.GeneralLinearGroup (Fin D.dim) K) :
              Matrix (Fin D.dim) (Fin D.dim) K) k j := rfl
      rw [hmul, Finset.sum_eq_single j]
      · have hu1 := (D.positivePoints_blockUnitriangular K (inv_mem huP)).apply_of_eq (i := j) rfl
        rw [D.torusPoints_apply_matrix]
        simp only [↓reduceIte]
        change (torusCharacter s⁻¹ (D.coordinateWeight j) : K) *
            (((u⁻¹ : D.points K) : Matrix.GeneralLinearGroup (Fin D.dim) K) :
              Matrix (Fin D.dim) (Fin D.dim) K) j j = _
        have hinv_char : torusCharacter s⁻¹ (D.coordinateWeight j) =
            (torusCharacter s (D.coordinateWeight j))⁻¹ := by
          simp only [torusCharacter_def, Pi.inv_apply, inv_zpow, Finset.prod_inv_distrib]
        rw [hu1, Matrix.one_apply_eq, mul_one, hinv_char, Units.val_inv_eq_inv_val]
      · intro k _ hkj
        rw [D.torusPoints_apply_matrix]
        simp only [hkj.symm, ↓reduceIte, zero_mul]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    have hinv_jj := congrArg (fun x : D.points K =>
      ((x : Matrix.GeneralLinearGroup (Fin D.dim) K) : Matrix (Fin D.dim) (Fin D.dim) K) j j) hinvEq
    rw [← hjj, hinv_jj]
    have hc := GeneralLinear.IntegralPointsPresentation.coe_map_apply
      (D.pointsPresentation V) (D.pointsPresentation K) V.subtype bV⁻¹ j j
    rw [hc]; exact ((((bV⁻¹ : Matrix.GeneralLinearGroup (Fin D.dim) V) :
      Matrix (Fin D.dim) (Fin D.dim) V) j j)).2
  let dV : Fin D.dim → Vˣ := fun j =>
    ⟨⟨(torusCharacter s (D.coordinateWeight j) : K), hdiag_mem j⟩,
     ⟨((torusCharacter s (D.coordinateWeight j))⁻¹ : K), hdiag_inv_mem j⟩,
     Subtype.ext (mul_inv_cancel₀ (torusCharacter s (D.coordinateWeight j)).ne_zero),
     Subtype.ext (inv_mul_cancel₀ (torusCharacter s (D.coordinateWeight j)).ne_zero)⟩
  let sV : Fin t.rank → Vˣ := D.extractTorusCoord dV
  have hsV_map : (fun k => Units.map V.subtype.toMonoidHom (sV k)) = s := by
    have hd_map : (fun j => Units.map V.subtype.toMonoidHom (dV j)) =
        fun j => torusCharacter s (D.coordinateWeight j) := by
      funext j; apply Units.ext; rfl
    funext k
    rw [D.map_extractTorusCoord V.subtype dV k, hd_map]
    exact congrFun (D.extractTorusCoord_torusCharacter s) k
  have htV_map : ι (D.torusPoints V sV) = D.torusPoints K s := by
    rw [D.map_torusPoints, hsV_map]
  -- Peel positive root coordinates of `u = ι (bV * (D.torusPoints V sV)⁻¹)` over `V`.
  set uV_cand : D.points V := bV * (D.torusPoints V sV)⁻¹
  have huV_map : ι uV_cand = u := by
    rw [map_mul, map_inv, ← hEq, htV_map]; group
  obtain ⟨fPos, rfl⟩ := (D.mem_positivePoints_iff_exists_prod K D.sortedPosRoots
    D.sortedPosRoots_nodup D.mem_sortedPosRoots_iff u).mp huP
  let fPosV : Fin t.numRoots → V :=
    D.peelRootCoords D.sortedPosRoots
      ((uV_cand : Matrix.GeneralLinearGroup (Fin D.dim) V) : Matrix (Fin D.dim) (Fin D.dim) V)
  let uV : D.points V :=
    (D.sortedPosRoots.map fun γ => D.rootSubgroupPoints γ V (ofAdd (fPosV γ))).prod
  have huV_pos : uV ∈ D.positivePoints V := Subgroup.list_prod_mem _ fun x hx => by
    obtain ⟨γ, hγ, rfl⟩ := List.mem_map.mp hx
    exact D.positivePoints_le_iff.mp le_rfl γ ((D.mem_sortedPosRoots_iff γ).mp hγ) _
  have huV_eq : ι uV = (D.sortedPosRoots.map fun γ =>
      D.rootSubgroupPoints γ K (ofAdd (fPos γ))).prod := by
    rw [map_list_prod, List.map_map]
    congr 1; refine List.map_congr_left fun γ hγ => ?_
    change ι (D.rootSubgroupPoints γ V (ofAdd (fPosV γ))) = _
    rw [D.map_rootSubgroupPoints]
    congr 2
    have hpeel := D.map_peelRootCoords V.subtype D.sortedPosRoots
      ((uV_cand : Matrix.GeneralLinearGroup (Fin D.dim) V) : Matrix (Fin D.dim) (Fin D.dim) V) γ
    have hmat : (((uV_cand : Matrix.GeneralLinearGroup (Fin D.dim) V) :
        Matrix (Fin D.dim) (Fin D.dim) V)).map V.subtype =
        (((D.sortedPosRoots.map fun δ => D.rootSubgroupPoints δ K (ofAdd (fPos δ))).prod :
          Matrix.GeneralLinearGroup (Fin D.dim) K) : Matrix (Fin D.dim) (Fin D.dim) K) := by
      ext r c; rw [← huV_map]
      exact (GeneralLinear.IntegralPointsPresentation.coe_map_apply
        (D.pointsPresentation V) (D.pointsPresentation K) V.subtype uV_cand r c).symm
    rw [hmat, D.peelRootCoords_sortedPosRoots_prod fPos γ ((D.mem_sortedPosRoots_iff γ).mp hγ)]
      at hpeel
    exact hpeel
  have hbV_eq : bV = uV * D.torusPoints V sV := hι_inj (by rw [map_mul, huV_eq, htV_map, hEq])
  rw [hbV_eq]
  exact mul_mem (D.positivePoints_le_borelSubgroup V huV_pos)
    (D.range_torusPoints_le_borelSubgroup V ⟨sV, rfl⟩)

private theorem exists_valuationSubring_hom_of_maximal {R : Type*} [CommRing R] [IsDomain R]
    {𝔪 : Ideal R} (h𝔪 : 𝔪.IsMaximal) :
    ∃ (V : ValuationSubring (FractionRing R)) (φV : R →+* V),
      V.subtype.comp φV = algebraMap R (FractionRing R) ∧
      ∀ x ∈ 𝔪, φV x ∈ IsLocalRing.maximalIdeal V := by
  let _ := h𝔪.isPrime
  let K₀ := FractionRing R
  let Rₘ := Localization.AtPrime 𝔪
  have hle_nzd : 𝔪.primeCompl ≤ nonZeroDivisors R := fun x hx =>
    mem_nonZeroDivisors_of_ne_zero fun h0 => hx (h0 ▸ 𝔪.zero_mem)
  let f : Rₘ →+* K₀ := IsLocalization.lift (M := 𝔪.primeCompl) (g := algebraMap R K₀)
    fun y => IsLocalization.map_units K₀ ⟨y.1, hle_nzd y.2⟩
  obtain ⟨V, hfV, hloc⟩ := IsLocalRing.exists_factor_valuationRing f
  let φV : R →+* V := (f.codRestrict V.toSubring hfV).comp (algebraMap R Rₘ)
  refine ⟨V, φV, ?_, ?_⟩
  · ext x
    change f (algebraMap R Rₘ x) = algebraMap R K₀ x
    exact IsLocalization.lift_eq _ x
  · intro x hx
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    intro hu
    have huR : IsUnit (algebraMap R Rₘ x) := hloc.map_nonunit _ hu
    have hnot : algebraMap R Rₘ x ∈ IsLocalRing.maximalIdeal Rₘ :=
      (Localization.AtPrime.map_eq_maximalIdeal (I := 𝔪)) ▸ Ideal.mem_map_of_mem _ hx
    exact (IsLocalRing.mem_maximalIdeal _).mp hnot huR

/-- **Step D**: The left Weyl translates `{D.weylTranslateDenom w | w ∈ W}` generate the unit
ideal of `D.coordRing`. -/
theorem span_weylTranslateDenom_eq_top :
    Ideal.span (Set.range D.weylTranslateDenom) = ⊤ := by
  by_contra hne
  obtain ⟨𝔪, h𝔪_max, hle_𝔪⟩ := Ideal.exists_le_maximal _ hne
  let _ := D.isDomain_coordRing
  let _ := D.charZero_coordRing
  let K₀ := FractionRing D.coordRing
  obtain ⟨V, φV, _, hφV_max⟩ :=
    exists_valuationSubring_hom_of_maximal (R := D.coordRing) h𝔪_max
  -- Lift the universal point to `V` and `K₀`.
  let φV_alg : D.coordRing →ₐ[ℤ] CommAlgCat.of ℤ V :=
    { φV with
      commutes' := fun n => by
        change φV (algebraMap ℤ D.coordRing n) = algebraMap ℤ (CommAlgCat.of ℤ V) n
        rw [eq_intCast, map_intCast, eq_intCast] }
  let gV : D.points V :=
    (D.pointsPresentation (CommAlgCat.of ℤ V)).mulEquiv (toConv φV_alg)
  let gK : D.points K₀ := (D.pointsPresentation V).map (D.pointsPresentation K₀) V.subtype gV
  have hgK_gen : gK ∈ D.generatedSubgroup K₀ := by
    rw [D.generatedSubgroup_eq_top_of_charZero K₀]; trivial
  obtain ⟨b, hbB, k, hkV, hIwa⟩ := D.exists_iwasawa_of_mem_generatedSubgroup V hgK_gen
  have hb_map :
      (D.pointsPresentation V).map (D.pointsPresentation K₀) V.subtype (gV * k⁻¹) = b := by
    rw [map_mul, map_inv]
    change gK * ((D.pointsPresentation V).map (D.pointsPresentation (FractionRing D.coordRing))
      V.subtype k)⁻¹ = b
    rw [hIwa]; group
  have hbV_B : gV * k⁻¹ ∈ D.borelSubgroup V :=
    D.mem_borelSubgroup_of_map_mem_borelSubgroup V (hb_map.symm ▸ hbB)
  have hgV_gen : gV ∈ D.generatedSubgroup V := by
    have hEq : gV = (gV * k⁻¹) * k := by group
    rw [hEq]
    exact mul_mem (D.borelSubgroup_le_generatedSubgroup V hbV_B) hkV
  -- Reduce to the residue field `κ` of `V` and derive a contradiction.
  let κ := IsLocalRing.ResidueField V
  let πV : V →+* κ := IsLocalRing.residue V
  let gκ : D.points κ := (D.pointsPresentation V).map (D.pointsPresentation κ) πV gV
  have hgκ_gen : gκ ∈ D.generatedSubgroup κ := D.map_mem_generatedSubgroup πV hgV_gen
  obtain ⟨w, uN, huN, s, uP, huP, hbig⟩ := D.exists_weylRep_inv_mul_mem_bigCell κ hgκ_gen
  have hunit_κ : IsUnit (((D.pointsPresentation (CommAlgCat.of ℤ κ)).mulEquiv.symm gκ).ofConv
      (D.weylTranslateDenom w)) := by
    rw [D.eval_weylTranslateDenom w gκ, hbig]
    exact IsUnit.prod_univ_iff.mpr fun i => D.isUnit_leading_minors_of_bigCell huN s huP i
  have hzero_κ : ((D.pointsPresentation (CommAlgCat.of ℤ κ)).mulEquiv.symm gκ).ofConv
      (D.weylTranslateDenom w) = 0 := by
    have hmap := D.mulEquiv_symm_map πV gV (D.weylTranslateDenom w)
    change ((D.pointsPresentation (CommAlgCat.of ℤ κ)).mulEquiv.symm
      ((D.pointsPresentation V).map (D.pointsPresentation κ) πV gV)).ofConv
        (D.weylTranslateDenom w) = 0
    rw [hmap]
    have hgV_pt : ((D.pointsPresentation (CommAlgCat.of ℤ V)).mulEquiv.symm gV).ofConv
        (D.weylTranslateDenom w) = φV (D.weylTranslateDenom w) := by
      simp [gV, φV_alg]
    rw [hgV_pt]
    exact (IsLocalRing.residue_eq_zero_iff _).mpr
      (hφV_max _ (hle_𝔪 (Ideal.subset_span ⟨w, rfl⟩)))
  exact hunit_κ.ne_zero hzero_κ

/-- **Step E**: Over EVERY local commutative ring `A` (any field of arbitrary characteristic, any
valuation subring `V`, including `𝒪[F]`), `D.generatedSubgroup A = ⊤`. -/
theorem generatedSubgroup_eq_top_of_isLocalRing (A : Type v) [CommRing A] [IsLocalRing A] :
    D.generatedSubgroup A = ⊤ := by
  rw [eq_top_iff]; intro g _
  let φ : D.coordRing →ₐ[ℤ] A :=
    ((D.pointsPresentation (CommAlgCat.of ℤ A)).mulEquiv.symm g).ofConv
  have hunit_exists : ∃ w : (t.simplyConnectedRootDatum ht).weylGroup,
      IsUnit (φ (D.weylTranslateDenom w)) := by
    by_contra hall
    push Not at hall
    have hle : Ideal.span (Set.range D.weylTranslateDenom) ≤
        (IsLocalRing.maximalIdeal A).comap φ.toRingHom := by
      rw [Ideal.span_le]
      rintro _ ⟨w, rfl⟩
      exact (IsLocalRing.mem_maximalIdeal _).mpr (hall w)
    rw [D.span_weylTranslateDenom_eq_top] at hle
    have h1 : (1 : A) ∈ IsLocalRing.maximalIdeal A := by
      have := hle (show (1 : D.coordRing) ∈ (⊤ : Ideal D.coordRing) by trivial)
      simp at this
    exact (IsLocalRing.maximalIdeal.isMaximal A).ne_top
      (Ideal.eq_top_of_isUnit_mem _ h1 isUnit_one)
  obtain ⟨w, hw_unit⟩ := hunit_exists
  rw [show φ (D.weylTranslateDenom w) = _ from D.eval_weylTranslateDenom w g] at hw_unit
  obtain ⟨uN, huN, s, uP, huP, hfac⟩ :=
    D.exists_bigCell_factorization_of_isUnit_leading_minors ((D.weylRep A w)⁻¹ * g)
      (IsUnit.prod_univ_iff.mp hw_unit)
  have hwg_gen : (D.weylRep A w)⁻¹ * g ∈ D.generatedSubgroup A := by
    rw [hfac]
    exact mul_mem (mul_mem (D.negativePoints_le_generatedSubgroup A huN)
      (D.torusPoints_mem_generatedSubgroup A s)) (D.positivePoints_le_generatedSubgroup A huP)
  have hEq : g = D.weylRep A w * ((D.weylRep A w)⁻¹ * g) := by group
  rw [hEq]
  exact mul_mem (D.weylRep_mem_generatedSubgroup A w) hwg_gen

/-- **Full Iwasawa decomposition** over any valued field: every `g : D.points F` factors as
`b * ι k` with `b ∈ D.borelSubgroup F` and `k : D.points V`. -/
theorem exists_iwasawa {F : Type v} [Field F] (V : ValuationSubring F) (g : D.points F) :
    ∃ (b : D.points F) (_ : b ∈ D.borelSubgroup F) (k : D.points V),
      g = b * ((D.pointsPresentation V).map (D.pointsPresentation F) V.subtype) k := by
  have hg : g ∈ D.generatedSubgroup F := by
    rw [D.generatedSubgroup_eq_top_of_isLocalRing F]; trivial
  obtain ⟨b, hb, k, _, hEq⟩ := D.exists_iwasawa_of_mem_generatedSubgroup V hg
  exact ⟨b, hb, k, hEq⟩

end StepDAndE

section HeckeTriple

variable {t : DynkinType} {ht : t.Valid} (D : ChevalleyDatum t ht)

/-- Characterization of integral points in `D.points F` by integrality of matrix entries of `g`
and `g⁻¹`. -/
theorem mem_range_map_integer_iff (F : Type u) [Field F] [ValuativeRel F] (g : D.points F) :
    g ∈ ((D.pointsPresentation 𝒪[F]).map (D.pointsPresentation F) 𝒪[F].subtype).range ↔
      (∀ i j, ((g : Matrix.GeneralLinearGroup (Fin D.dim) F) :
          Matrix (Fin D.dim) (Fin D.dim) F) i j ∈ 𝒪[F]) ∧
      (∀ i j, (((g⁻¹ : D.points F) : Matrix.GeneralLinearGroup (Fin D.dim) F) :
          Matrix (Fin D.dim) (Fin D.dim) F) i j ∈ 𝒪[F]) := by
  constructor
  · rintro ⟨x, rfl⟩
    refine ⟨fun i j => ?_, fun i j => ?_⟩
    · rw [GeneralLinear.IntegralPointsPresentation.coe_map_apply]
      exact (((x : Matrix.GeneralLinearGroup (Fin D.dim) 𝒪[F]) :
        Matrix (Fin D.dim) (Fin D.dim) 𝒪[F]) i j).2
    · rw [← map_inv, GeneralLinear.IntegralPointsPresentation.coe_map_apply]
      exact (((x⁻¹ : Matrix.GeneralLinearGroup (Fin D.dim) 𝒪[F]) :
        Matrix (Fin D.dim) (Fin D.dim) 𝒪[F]) i j).2
  · rintro ⟨h1, h2⟩
    let M₀ : Matrix (Fin D.dim) (Fin D.dim) 𝒪[F] := fun i j =>
      ⟨((g : Matrix.GeneralLinearGroup (Fin D.dim) F) :
        Matrix (Fin D.dim) (Fin D.dim) F) i j, h1 i j⟩
    let N₀ : Matrix (Fin D.dim) (Fin D.dim) 𝒪[F] := fun i j =>
      ⟨(((g⁻¹ : D.points F) : Matrix.GeneralLinearGroup (Fin D.dim) F) :
        Matrix (Fin D.dim) (Fin D.dim) F) i j, h2 i j⟩
    have hM₀_map : M₀.map 𝒪[F].subtype =
        ((g : Matrix.GeneralLinearGroup (Fin D.dim) F) : Matrix (Fin D.dim) (Fin D.dim) F) := rfl
    have hN₀_map : N₀.map 𝒪[F].subtype =
        (((g⁻¹ : D.points F) : Matrix.GeneralLinearGroup (Fin D.dim) F) :
          Matrix (Fin D.dim) (Fin D.dim) F) := rfl
    have hMN : M₀ * N₀ = 1 := by
      ext i j
      have h := congrArg (fun M : Matrix (Fin D.dim) (Fin D.dim) F => M i j)
        (show M₀.map 𝒪[F].subtype * N₀.map 𝒪[F].subtype = 1 by
          rw [hM₀_map, hN₀_map]
          exact Units.mul_inv (g : Matrix.GeneralLinearGroup (Fin D.dim) F))
      change 𝒪[F].subtype ((M₀ * N₀) i j) =
        𝒪[F].subtype ((1 : Matrix (Fin D.dim) (Fin D.dim) 𝒪[F]) i j)
      simpa only [Matrix.mul_apply, Matrix.map_apply, Matrix.one_apply, map_sum, map_mul,
        apply_ite 𝒪[F].subtype, map_one, map_zero] using h
    have hNM : N₀ * M₀ = 1 := by
      ext i j
      have h := congrArg (fun M : Matrix (Fin D.dim) (Fin D.dim) F => M i j)
        (show N₀.map 𝒪[F].subtype * M₀.map 𝒪[F].subtype = 1 by
          rw [hM₀_map, hN₀_map]
          exact Units.inv_mul (g : Matrix.GeneralLinearGroup (Fin D.dim) F))
      change 𝒪[F].subtype ((N₀ * M₀) i j) =
        𝒪[F].subtype ((1 : Matrix (Fin D.dim) (Fin D.dim) 𝒪[F]) i j)
      simpa only [Matrix.mul_apply, Matrix.map_apply, Matrix.one_apply, map_sum, map_mul,
        apply_ite 𝒪[F].subtype, map_one, map_zero] using h
    let u₀ : Matrix.GeneralLinearGroup (Fin D.dim) 𝒪[F] := ⟨M₀, N₀, hMN, hNM⟩
    have hu₀_map : Matrix.GeneralLinearGroup.map 𝒪[F].subtype u₀ =
        (g : Matrix.GeneralLinearGroup (Fin D.dim) F) := by
      apply Units.ext; exact hM₀_map
    have hu₀_map_alg :
        Matrix.GeneralLinearGroup.map (𝒪[F].subtype.toIntAlgHom : 𝒪[F] →+* F) u₀ =
        (g : Matrix.GeneralLinearGroup (Fin D.dim) F) := by
      apply Units.ext; exact hM₀_map
    have hu₀_mem : u₀ ∈ D.points 𝒪[F] := by
      rw [D.mem_points_iff 𝒪[F] u₀]
      intro x hx
      apply Subtype.ext
      have hm := GeneralLinear.mapValue_pointsMulEquiv_symm_apply (R := ℤ) D.dim
        𝒪[F].subtype.toIntAlgHom u₀
      have hmx := congrArg (fun p : WithConv (_ →ₐ[ℤ] F) => p.ofConv x) hm
      rw [AlgHom.mapValue_apply, WithConv.ofConv_toConv, AlgHom.comp_apply, hu₀_map_alg] at hmx
      change 𝒪[F].subtype.toIntAlgHom
        (((GeneralLinear.pointsMulEquiv (R := ℤ) D.dim).symm u₀).ofConv x) = 0
      rw [hmx]
      exact (D.mem_points_iff F _).mp g.2 x hx
    refine ⟨⟨u₀, hu₀_mem⟩, Subtype.ext ?_⟩
    rw [GeneralLinear.IntegralPointsPresentation.coe_map]
    exact hu₀_map

/-- Over a non-Archimedean local field `F`, the integral points `G(𝒪[F])` form a diagonal Hecke
triple `IsHeckeTriple ⊤ G(𝒪[F]) G(𝒪[F])`. -/
theorem isHeckeTriple_integralPoints (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] :
    IsHeckeTriple (⊤ : Submonoid (D.points F))
      ((D.pointsPresentation 𝒪[F]).map (D.pointsPresentation F) 𝒪[F].subtype).range
      ((D.pointsPresentation 𝒪[F]).map (D.pointsPresentation F) 𝒪[F].subtype).range := by
  let K : Subgroup (D.points F) :=
    ((D.pointsPresentation 𝒪[F]).map (D.pointsPresentation F) 𝒪[F].subtype).range
  have hO_open : IsOpen (𝒪[F] : Set F) := (ValuativeRel.valuation F).isOpen_integer
  have hK_open : IsOpen (K : Set (D.points F)) := by
    have hset : (K : Set (D.points F)) =
        (⋂ ij : Fin D.dim × Fin D.dim,
          (fun g : D.points F => ((g : Matrix.GeneralLinearGroup (Fin D.dim) F) :
            Matrix (Fin D.dim) (Fin D.dim) F) ij.1 ij.2) ⁻¹' (𝒪[F] : Set F)) ∩
        (⋂ ij : Fin D.dim × Fin D.dim,
          (fun g : D.points F => (((g⁻¹ : D.points F) :
            Matrix.GeneralLinearGroup (Fin D.dim) F) :
            Matrix (Fin D.dim) (Fin D.dim) F) ij.1 ij.2) ⁻¹' (𝒪[F] : Set F)) := by
      ext g
      simp only [SetLike.mem_coe, Set.mem_inter_iff, Set.mem_iInter, Set.mem_preimage, Prod.forall]
      exact D.mem_range_map_integer_iff F g
    rw [hset]
    refine IsOpen.inter (isOpen_iInter_of_finite fun ij => hO_open.preimage ?_)
      (isOpen_iInter_of_finite fun ij => hO_open.preimage ?_)
    · exact (Units.continuous_val.comp continuous_subtype_val).matrix_elem ij.1 ij.2
    · exact ((Units.continuous_val.comp continuous_subtype_val).comp continuous_inv).matrix_elem
        ij.1 ij.2
  have hGL_compact : CompactSpace (Matrix.GeneralLinearGroup (Fin D.dim) 𝒪[F]) := by
    let _ : CompactSpace (Matrix (Fin D.dim) (Fin D.dim) 𝒪[F]) :=
      inferInstanceAs (CompactSpace (Fin D.dim → Fin D.dim → 𝒪[F]))
    let emb := Units.embedProduct (Matrix (Fin D.dim) (Fin D.dim) 𝒪[F])
    have hind : Topology.IsInducing emb := Units.isInducing_embedProduct
    let _ : CompactSpace (Matrix (Fin D.dim) (Fin D.dim) 𝒪[F])ᵐᵒᵖ :=
      isCompact_univ_iff.mp (by
        rw [← MulOpposite.op_surjective.range_eq]
        exact isCompact_range MulOpposite.continuous_op)
    have hclosed : IsClosed (Set.range emb) := by
      have hr : Set.range emb =
          {p : Matrix (Fin D.dim) (Fin D.dim) 𝒪[F] ×
              (Matrix (Fin D.dim) (Fin D.dim) 𝒪[F])ᵐᵒᵖ |
            p.1 * MulOpposite.unop p.2 = 1 ∧ MulOpposite.unop p.2 * p.1 = 1} := by
        ext p; constructor
        · rintro ⟨u, rfl⟩; exact ⟨u.mul_inv, u.inv_mul⟩
        · rintro ⟨h1, h2⟩; exact ⟨⟨p.1, MulOpposite.unop p.2, h1, h2⟩, rfl⟩
      rw [hr]
      exact (isClosed_eq (continuous_fst.mul (MulOpposite.continuous_unop.comp continuous_snd))
        continuous_const).inter
        (isClosed_eq ((MulOpposite.continuous_unop.comp continuous_snd).mul continuous_fst)
          continuous_const)
    have hcomp : IsCompact (Set.range emb) := hclosed.isCompact
    rw [← isCompact_univ_iff]
    exact (hind.isCompact_iff (s := Set.univ)).mpr (by simpa [Set.image_univ] using hcomp)
  have hPts_closed :
      IsClosed (D.points 𝒪[F] : Set (Matrix.GeneralLinearGroup (Fin D.dim) 𝒪[F])) := by
    have hset : (D.points 𝒪[F] : Set (Matrix.GeneralLinearGroup (Fin D.dim) 𝒪[F])) =
        ⋂ x : D.definingIdeal.toIdeal,
          (fun u : Matrix.GeneralLinearGroup (Fin D.dim) 𝒪[F] =>
            ((GeneralLinear.pointsContinuousMulEquiv (k := ℤ) (R := 𝒪[F]) D.dim).symm u).ofConv
              x.1) ⁻¹' {(0 : 𝒪[F])} := by
      ext u
      simp only [SetLike.mem_coe, Set.mem_iInter, Set.mem_preimage, Set.mem_singleton_iff,
        Subtype.forall, GeneralLinear.pointsContinuousMulEquiv_symm_apply]
      exact D.mem_points_iff 𝒪[F] u
    rw [hset]
    exact isClosed_iInter fun x => isClosed_singleton.preimage
      ((TauCeti.PointTopology.continuous_eval_ofConv x.1).comp
        (GeneralLinear.pointsContinuousMulEquiv (k := ℤ) (R := 𝒪[F]) D.dim).symm.continuous)
  have hPts_compact : CompactSpace (D.points 𝒪[F]) :=
    isCompact_iff_compactSpace.mp hPts_closed.isCompact
  have hmap_cont : Continuous
      ((D.pointsPresentation 𝒪[F]).map (D.pointsPresentation F) 𝒪[F].subtype) := by
    refine Continuous.subtype_mk (Units.continuous_iff.mpr ⟨?_, ?_⟩) _
    · refine continuous_matrix fun i j => Continuous.congr
        (continuous_subtype_val.comp
          ((Units.continuous_val.comp continuous_subtype_val).matrix_elem i j)) fun x => ?_
      dsimp only [Function.comp_apply]
      exact (GeneralLinear.IntegralPointsPresentation.coe_map_apply
        (D.pointsPresentation 𝒪[F]) (D.pointsPresentation F) 𝒪[F].subtype x i j).symm
    · refine continuous_matrix fun i j => Continuous.congr
        (continuous_subtype_val.comp
          (((Units.continuous_val.comp continuous_subtype_val).comp continuous_inv).matrix_elem
            i j)) fun x => ?_
      dsimp only [Function.comp_apply]
      have hi := GeneralLinear.IntegralPointsPresentation.coe_map_apply
        (D.pointsPresentation 𝒪[F]) (D.pointsPresentation F) 𝒪[F].subtype x⁻¹ i j
      rw [map_inv] at hi
      exact hi.symm
  have hK_compact : IsCompact (K : Set (D.points F)) := isCompact_range hmap_cont
  exact OpenSubgroup.isHeckeTriple_top ⟨K, hK_open⟩ hK_compact

end HeckeTriple

end TauCeti.DynkinType.ChevalleyDatum
