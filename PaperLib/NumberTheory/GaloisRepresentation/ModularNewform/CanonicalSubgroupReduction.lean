/-
Copyright (c) 2026 Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.NumberTheory.LocalField.Basic
public import PaperLib.NumberTheory.GaloisRepresentation.ModularNewform.OrdinaryIsogenyReduction
public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Galois
public import TauCeti.AlgebraicGeometry.EllipticCurve.MinimalModel.OrdinaryReduction
public import TauCeti.NumberTheory.LocalField.Unramified.Inertia.Basic

import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.IsSepClosed
import Mathlib.FieldTheory.Normal.Closure
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import Mathlib.Tactic.Ring
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.BaseChange.Degree
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Descent
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Dual.Basic
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Hom.BaseChange
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Kernel
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.Torsion.Structure
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.WeilPairing.Bilinear
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.WeilPairing.Galois
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.WeilPairing.RootsOfUnity
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Velu.Descent
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Velu.Exhaustive
import TauCeti.AlgebraicGeometry.EllipticCurve.TateModule.Inertia
import TauCeti.AlgebraicGeometry.EllipticCurve.TateModule.Isogeny
import TauCeti.NumberTheory.LocalField.AlgebraicExtension.Basic
import TauCeti.NumberTheory.LocalField.Unramified.Basic

/-!
# Canonical Subgroup `ℓ`-Isogeny Reduction and the Complete `ℓ + 1` Reduction Summary

Let `K_loc` be a nonarchimedean local field of characteristic zero whose residue field `𝓀[K_loc]`
has prime characteristic `ℓ`, unramified over `ℚ_ℓ` in the sense `Irreducible (ℓ : 𝒪[K_loc])`.
Let `K = AlgebraicClosure K_loc` with a valuation `v : Valuation K Γ₀` extending `valuation K_loc`,
and let `W₀ / K_loc` be an elliptic curve with good ordinary reduction over `𝒪[K_loc]`.

This module proves:

1. **Ramification of `ζ_{ℓ²}` (`exists_mem_inertiaSubgroup_ne_self_of_isPrimitiveRoot_sq`)**:
   since `ℓ` is irreducible in `𝒪[K_loc]`, every primitive `ℓ²`-th root of unity `ζ ∈ K` is moved
   by some element `σ ∈ inertiaSubgroup K_loc` (uniformly at every prime `ℓ`, including `ℓ = 2, 3`,
   via `ℓ = (1 - ζ) * ((∑_{t < ℓ} ζ^t) * ∑_{j < ℓ} ∑_{r < j} ζ^{r ℓ})`).
2. **Galois stability and good ordinary descent of the canonical subgroup
   (`canonical_subgroup_velu_descent_good_ordinary`)**: `C₀ = ker(red|_{W[ℓ]})` is stable under
   `Gal(K / K_loc)`, so its Vélu quotient descends to an isogeny `φ₀ : W₀ → W'₀` over `K_loc`
   whose minimal target `W'₀` again has good ordinary reduction over `𝒪[K_loc]`.
3. **Non-canonicity of the dual kernel (`dual_ker_ne_canonical_subgroup`)**: using the `ℓ³`-level
   Weil pairing `e_{ℓ³}` and the inertia element `σ` moving `ζ_{ℓ²}`, the dual kernel `ker(φ̂)` is
   distinct from the canonical subgroup `C₀'` of `W'₀[ℓ]`.
4. **Canonical quotient Tate normal form reduction (`canonical_velu_tateNormalForm_reduction`)**:
   applying `noncanonical_velu_tateNormalForm_reduction` to `(W'₀, ker(φ̂))` yields integral Tate
   normal form coordinates `(a₀, b₀)` for `(veluCurve W C₀, (veluIsogeny W C₀).toPointHom P)`
   reducing mod `𝔪_v` to `(a_k ^ ℓ, b_k ^ ℓ)`.
5. **Complete `ℓ + 1` ordinary `ℓ`-isogeny reduction (`ordinary_ell_isogeny_reduction_summary`)**:
   combining the `1` canonical and `ℓ` non-canonical order-`ℓ` subgroups yields the exact `ℓ + 1`
   reduced Tate normal forms in Picard Hecke orientation.

## References

* N. M. Katz and B. Mazur, *Arithmetic Moduli of Elliptic Curves*, Annals of Mathematics Studies
  **108**, Princeton University Press (1985), Chapters 2 and 12.
* J. H. Silverman, *The Arithmetic of Elliptic Curves*, 2nd ed., Graduate Texts in Mathematics
  **106**, Springer (2009), Chapters III and VII.
-/

public section

namespace PaperLib.GaloisRepresentation.ModularNewform.CanonicalSubgroupReduction

open ValuativeRel IsLocalRing TauCeti WeierstrassCurve
open PaperLib.GaloisRepresentation.ModularNewform.ModularCurveVelu
open PaperLib.GaloisRepresentation.ModularNewform.OrdinaryTorsionReduction
open PaperLib.GaloisRepresentation.ModularNewform.OrdinaryIsogenyReduction

/-! ### 1. Local Integer Ring Embedding and Integral Model Helpers -/

private lemma torsion_addEquiv_prod_decEq {K : Type*} [Field K] [IsAlgClosed K] [DecidableEq K]
    (W : WeierstrassCurve K) [W.IsElliptic] (N : ℕ) (hN : (N : K) ≠ 0) :
    Nonempty (AddSubgroup.torsionBy W.toAffine.Point (N : ℤ) ≃+ ZMod N × ZMod N) := by
  have h := W.torsion_addEquiv_prod N hN
  rwa [show (fun a b : K ↦ Classical.propDecidable (a = b)) = ‹DecidableEq K› from
    Subsingleton.elim _ _] at h

section LocalModelHelpers

variable {K_loc Γ₀ : Type*} [Field K_loc] [ValuativeRel K_loc]
  [LinearOrderedCommGroupWithZero Γ₀]
  (v : Valuation (AlgebraicClosure K_loc) Γ₀)
  (hv : (v.comap (algebraMap K_loc (AlgebraicClosure K_loc))).IsEquiv
    (ValuativeRel.valuation K_loc))
include hv

/-- Canonical local ring homomorphism `𝒪[K_loc] →+* v.valuationSubring` induced by a valuation
`v` on `AlgebraicClosure K_loc` extending `ValuativeRel.valuation K_loc`. -/
noncomputable def localIntToValSubring : 𝒪[K_loc] →+* v.valuationSubring where
  toFun a := ⟨algebraMap K_loc (AlgebraicClosure K_loc) a.1,
    (v.mem_valuationSubring_iff _).mpr <|
      hv.le_one_iff_le_one.mpr ((Valuation.mem_integer_iff _ _).mp a.2)⟩
  map_one' := Subtype.ext (map_one _); map_mul' _ _ := Subtype.ext (map_mul _ _ _)
  map_zero' := Subtype.ext (map_zero _); map_add' _ _ := Subtype.ext (map_add _ _ _)

theorem isLocalHom_localIntToValSubring : IsLocalHom (localIntToValSubring v hv) := by
  refine ⟨fun a ha ↦ ?_⟩; by_contra hnu
  have hlt_loc : ValuativeRel.valuation K_loc a.1 < 1 :=
    (Valuation.Integer.not_isUnit_iff_valuation_lt_one (v := ValuativeRel.valuation K_loc)
      (x := a)).mp hnu
  have hmem : localIntToValSubring v hv a ∈ maximalIdeal v.valuationSubring :=
    (Valuation.mem_maximalIdeal_iff (v := v)).mpr (hv.lt_one_iff_lt_one.mpr hlt_loc)
  exact (mem_maximalIdeal _).mp hmem ha

/-- Base-changed integral model over `v.valuationSubring` of an integral curve `W₀` over `K_loc`. -/
noncomputable def valCurveOfLocal (W₀ : WeierstrassCurve K_loc) [IsIntegral 𝒪[K_loc] W₀] :
    WeierstrassCurve v.valuationSubring :=
  (integralModel 𝒪[K_loc] W₀).map (localIntToValSubring v hv)

theorem valCurveOfLocal_baseChange (W₀ : WeierstrassCurve K_loc) [IsIntegral 𝒪[K_loc] W₀] :
    (valCurveOfLocal v hv W₀).baseChange (AlgebraicClosure K_loc) =
      W₀⁄(AlgebraicClosure K_loc) := by
  dsimp only [valCurveOfLocal]; rw [WeierstrassCurve.baseChange, WeierstrassCurve.map_map]
  have hcomp : (algebraMap v.valuationSubring (AlgebraicClosure K_loc)).comp
      (localIntToValSubring v hv) =
      (algebraMap K_loc (AlgebraicClosure K_loc)).comp (algebraMap 𝒪[K_loc] K_loc) := by ext; rfl
  have h1 : (integralModel 𝒪[K_loc] W₀).map (algebraMap 𝒪[K_loc] K_loc) = W₀ :=
    baseChange_integralModel_eq 𝒪[K_loc] W₀
  rw [hcomp, ← WeierstrassCurve.map_map, h1]; rfl

theorem isIntegral_baseChange_valSubring (W₀ : WeierstrassCurve K_loc) [IsIntegral 𝒪[K_loc] W₀] :
    WeierstrassCurve.IsIntegral v.valuationSubring (W₀⁄(AlgebraicClosure K_loc)).toAffine :=
  ⟨valCurveOfLocal v hv W₀, (valCurveOfLocal_baseChange v hv W₀).symm⟩

theorem integralModel_baseChange_valSubring (W₀ : WeierstrassCurve K_loc) [IsIntegral 𝒪[K_loc] W₀]
    [WeierstrassCurve.IsIntegral v.valuationSubring (W₀⁄(AlgebraicClosure K_loc)).toAffine] :
    integralModel v.valuationSubring (W₀⁄(AlgebraicClosure K_loc)).toAffine =
      valCurveOfLocal v hv W₀ :=
  WeierstrassCurve.integralModel_eq_of_baseChange_eq (valCurveOfLocal_baseChange v hv W₀)

theorem isElliptic_valCurveOfLocal (W₀ : WeierstrassCurve K_loc) [IsIntegral 𝒪[K_loc] W₀]
    [(integralModel 𝒪[K_loc] W₀).IsElliptic] : (valCurveOfLocal v hv W₀).IsElliptic := by
  dsimp only [valCurveOfLocal]; infer_instance

theorem isElliptic_integralModel_valSubring (W₀ : WeierstrassCurve K_loc) [IsIntegral 𝒪[K_loc] W₀]
    [(integralModel 𝒪[K_loc] W₀).IsElliptic]
    [WeierstrassCurve.IsIntegral v.valuationSubring (W₀⁄(AlgebraicClosure K_loc)).toAffine] :
    (integralModel v.valuationSubring (W₀⁄(AlgebraicClosure K_loc)).toAffine).IsElliptic := by
  rw [integralModel_baseChange_valSubring v hv W₀]; exact isElliptic_valCurveOfLocal v hv W₀

theorem isOrdinary_valCurveOfLocal_reduction {ℓ : ℕ} (W₀ : WeierstrassCurve K_loc)
    [IsIntegral 𝒪[K_loc] W₀] [(integralModel 𝒪[K_loc] W₀).IsElliptic]
    (hord₀ : ((integralModel 𝒪[K_loc] W₀).map (residue 𝒪[K_loc])).IsOrdinary ℓ) :
    ((valCurveOfLocal v hv W₀).map (residue v.valuationSubring)).IsOrdinary ℓ := by
  have _ : IsLocalHom (localIntToValSubring v hv) := isLocalHom_localIntToValSubring v hv
  let _ : Algebra 𝓀[K_loc] (ResidueField v.valuationSubring) :=
    (IsLocalRing.ResidueField.map (localIntToValSubring v hv)).toAlgebra
  have hmap_eq : (valCurveOfLocal v hv W₀).map (residue v.valuationSubring) =
      ((integralModel 𝒪[K_loc] W₀).map (residue 𝒪[K_loc])).baseChange
        (ResidueField v.valuationSubring) := by
    dsimp only [valCurveOfLocal, WeierstrassCurve.baseChange]
    rw [WeierstrassCurve.map_map, WeierstrassCurve.map_map]; congr 1
  rw [hmap_eq]
  exact (WeierstrassCurve.isOrdinary_baseChange_iff (ResidueField v.valuationSubring)).mpr hord₀

theorem finite_canonicalSubgroup [CharZero K_loc] [DecidableEq (AlgebraicClosure K_loc)]
    [DecidableEq (ResidueField v.valuationSubring)] {ℓ : ℕ} [hℓ : Fact ℓ.Prime]
    (W₀ : WeierstrassCurve K_loc) [W₀.IsElliptic] [IsIntegral 𝒪[K_loc] W₀]
    [(integralModel 𝒪[K_loc] W₀).IsElliptic] :
    let K := AlgebraicClosure K_loc
    have _ := isIntegral_baseChange_valSubring v hv W₀
    have _ := isElliptic_integralModel_valSubring v hv W₀
    let W := (W₀⁄K).toAffine
    Finite ((AddSubgroup.torsionBy W.Point (ℓ : ℤ) ⊓
      (WeierstrassCurve.Affine.Point.reductionHom v (W := W)).ker).map
        (WeierstrassCurve.Affine.Point.equivBaseChangeSelf W).toAddMonoidHom) := by
  intro K _ _ W
  have _ : NeZero ℓ := ⟨hℓ.out.ne_zero⟩
  obtain ⟨eT⟩ := torsion_addEquiv_prod_decEq (W₀⁄K) ℓ (Nat.cast_ne_zero.mpr hℓ.out.ne_zero)
  have _ : Finite (AddSubgroup.torsionBy W.Point (ℓ : ℤ)) := Finite.of_equiv _ eT.symm.toEquiv
  have hinf : Finite (AddSubgroup.torsionBy W.Point (ℓ : ℤ) ⊓
      (WeierstrassCurve.Affine.Point.reductionHom v (W := W)).ker : AddSubgroup W.Point) :=
    Finite.of_injective (fun x ↦ (⟨x.1, x.2.1⟩ : AddSubgroup.torsionBy W.Point (ℓ : ℤ)))
      fun _ _ h ↦ Subtype.ext (congrArg (fun a : AddSubgroup.torsionBy W.Point (ℓ : ℤ) ↦ a.1) h)
  exact Finite.of_surjective (fun x : (AddSubgroup.torsionBy W.Point (ℓ : ℤ) ⊓
      (WeierstrassCurve.Affine.Point.reductionHom v (W := W)).ker : AddSubgroup W.Point) ↦
        (⟨WeierstrassCurve.Affine.Point.equivBaseChangeSelf W x.1, ⟨x.1, x.2, rfl⟩⟩ : _))
    fun y ↦ by rcases y.2 with ⟨x, hx, hxy⟩; exact ⟨⟨x, hx⟩, Subtype.ext hxy⟩
end LocalModelHelpers
section ValuationTransportHelpers

variable {K Γ₀ : Type*} [Field K] [DecidableEq K] [LinearOrderedCommGroupWithZero Γ₀]
  (v : Valuation K Γ₀) [DecidableEq (ResidueField v.valuationSubring)]

private lemma canonical_and_noncanonical_ell_subgroups_of_eq [CharZero K] [IsAlgClosed K]
    {ℓ : ℕ} [Fact ℓ.Prime] [CharP (ResidueField v.valuationSubring) ℓ]
    [IsAlgClosed (ResidueField v.valuationSubring)] (W_O : WeierstrassCurve v.valuationSubring)
    [W_O.IsElliptic] (hord : (W_O.map (residue v.valuationSubring)).IsOrdinary ℓ)
    {W_K : WeierstrassCurve K} (hW_eq : W_O.baseChange K = W_K)
    [WeierstrassCurve.IsIntegral v.valuationSubring W_K.toAffine]
    [(integralModel v.valuationSubring W_K.toAffine).IsElliptic] :
    let W := W_K.toAffine
    let W_k := ((integralModel v.valuationSubring W).map (residue v.valuationSubring)).toAffine
    let T := AddSubgroup.torsionBy W.Point (ℓ : ℤ)
    let C₀ := T ⊓ (WeierstrassCurve.Affine.Point.reductionHom v (W := W)).ker
    Nat.card T = ℓ ^ 2 ∧ Nat.card C₀ = ℓ ∧
    (∀ C : AddSubgroup W.Point, C ≤ T → Nat.card C = ℓ → C ≠ C₀ →
      Set.BijOn (WeierstrassCurve.Affine.Point.reductionHom v (W := W)) (C : Set W.Point)
        (AddSubgroup.torsionBy W_k.Point (ℓ : ℤ) : Set W_k.Point)) ∧
    Nat.card {C : AddSubgroup W.Point // C ≤ T ∧ Nat.card C = ℓ} = ℓ + 1 := by
  subst hW_eq; exact canonical_and_noncanonical_ell_subgroups v W_O hord

private lemma reductionHom_torsionBy_surjective_of_eq [IsAlgClosed K]
    (W_O : WeierstrassCurve v.valuationSubring) [W_O.IsElliptic]
    {W_K : WeierstrassCurve K} (hW_eq : W_O.baseChange K = W_K)
    [WeierstrassCurve.IsIntegral v.valuationSubring W_K.toAffine]
    [(integralModel v.valuationSubring W_K.toAffine).IsElliptic] (n : ℕ) (hn : n ≠ 0) :
    ∀ Q : ((integralModel v.valuationSubring W_K.toAffine).map
      (residue v.valuationSubring)).toAffine.Point, n • Q = 0 →
      ∃ P : W_K.toAffine.Point, n • P = 0 ∧
        WeierstrassCurve.Affine.Point.reductionHom v (W := W_K.toAffine) P = Q := by
  subst hW_eq; exact reductionHom_torsionBy_surjective v W_O n hn

private lemma noncanonical_velu_tateNormalForm_reduction_of_eq [IsAlgClosed K]
    {ℓ : ℕ} [Fact ℓ.Prime] [CharP (ResidueField v.valuationSubring) ℓ]
    [IsAlgClosed (ResidueField v.valuationSubring)] (W_O : WeierstrassCurve v.valuationSubring)
    [W_O.IsElliptic] (hord : (W_O.map (residue v.valuationSubring)).IsOrdinary ℓ)
    {W_K : WeierstrassCurve K} [W_K.IsElliptic] (hW_eq : W_O.baseChange K = W_K)
    [WeierstrassCurve.IsIntegral v.valuationSubring W_K.toAffine]
    [(integralModel v.valuationSubring W_K.toAffine).IsElliptic]
    (C : AddSubgroup (W_K.toAffine⁄K).toAffine.Point) [Finite C]
    (hC_bij : Set.BijOn (WeierstrassCurve.Affine.Point.reductionHom v (W := W_K.toAffine))
      (C.comap (WeierstrassCurve.Affine.Point.equivBaseChangeSelf W_K.toAffine).toAddMonoidHom :
        Set W_K.toAffine.Point)
      (AddSubgroup.torsionBy ((integralModel v.valuationSubring W_K.toAffine).map
        (residue v.valuationSubring)).toAffine.Point (ℓ : ℤ) : Set _))
    (P : W_K.toAffine.Point)
    (h2P : 2 • (ℓ • WeierstrassCurve.Affine.Point.reductionHom v (W := W_K.toAffine) P) ≠ 0)
    (h3P : 3 • (ℓ • WeierstrassCurve.Affine.Point.reductionHom v (W := W_K.toAffine) P) ≠ 0) :
    ∃ aO bO : v.valuationSubring, ((aO : K), (bO : K)) =
        (⟨W_K.toAffine.veluCurve C, (W_K.toAffine.veluIsogeny C).toPointHom P⟩ :
          PointedWeierstrassCurve K).tateNormalFormCoeffs ∧
      (residue v.valuationSubring aO ^ ℓ, residue v.valuationSubring bO ^ ℓ) =
        (⟨(integralModel v.valuationSubring W_K.toAffine).map (residue v.valuationSubring),
          ℓ • WeierstrassCurve.Affine.Point.reductionHom v (W := W_K.toAffine) P⟩ :
          PointedWeierstrassCurve (ResidueField v.valuationSubring)).tateNormalFormCoeffs := by
  subst hW_eq; exact noncanonical_velu_tateNormalForm_reduction v W_O hord C hC_bij P h2P h3P

private lemma noncanonical_velu_tateNormalForm_reduction_twisted_of_eq [IsAlgClosed K]
    {ℓ L m : ℕ} [Fact ℓ.Prime] [CharP (ResidueField v.valuationSubring) ℓ]
    [IsAlgClosed (ResidueField v.valuationSubring)] (hm : m * ℓ ≡ 1 [MOD L])
    (W_O : WeierstrassCurve v.valuationSubring) [W_O.IsElliptic]
    (hord : (W_O.map (residue v.valuationSubring)).IsOrdinary ℓ)
    {W_K : WeierstrassCurve K} [W_K.IsElliptic] (hW_eq : W_O.baseChange K = W_K)
    [WeierstrassCurve.IsIntegral v.valuationSubring W_K.toAffine]
    [(integralModel v.valuationSubring W_K.toAffine).IsElliptic]
    (C : AddSubgroup (W_K.toAffine⁄K).toAffine.Point) [Finite C]
    (hC_bij : Set.BijOn (WeierstrassCurve.Affine.Point.reductionHom v (W := W_K.toAffine))
      (C.comap (WeierstrassCurve.Affine.Point.equivBaseChangeSelf W_K.toAffine).toAddMonoidHom :
        Set W_K.toAffine.Point)
      (AddSubgroup.torsionBy ((integralModel v.valuationSubring W_K.toAffine).map
        (residue v.valuationSubring)).toAffine.Point (ℓ : ℤ) : Set _))
    (P : W_K.toAffine.Point)
    (hLP : L • WeierstrassCurve.Affine.Point.reductionHom v (W := W_K.toAffine) P = 0)
    (h2P : 2 • WeierstrassCurve.Affine.Point.reductionHom v (W := W_K.toAffine) P ≠ 0)
    (h3P : 3 • WeierstrassCurve.Affine.Point.reductionHom v (W := W_K.toAffine) P ≠ 0) :
    ∃ aO bO : v.valuationSubring, ((aO : K), (bO : K)) =
        (⟨W_K.toAffine.veluCurve C, (W_K.toAffine.veluIsogeny C).toPointHom (m • P)⟩ :
          PointedWeierstrassCurve K).tateNormalFormCoeffs ∧
      (residue v.valuationSubring aO ^ ℓ, residue v.valuationSubring bO ^ ℓ) =
        (⟨(integralModel v.valuationSubring W_K.toAffine).map (residue v.valuationSubring),
          WeierstrassCurve.Affine.Point.reductionHom v (W := W_K.toAffine) P⟩ :
          PointedWeierstrassCurve (ResidueField v.valuationSubring)).tateNormalFormCoeffs := by
  subst hW_eq
  exact noncanonical_velu_tateNormalForm_reduction_twisted v hm W_O hord C hC_bij P hLP h2P h3P

private lemma reductionHom_torsionBy_injective_of_ne_zero [CharZero K] [IsAlgClosed K]
    [IsAlgClosed (ResidueField v.valuationSubring)]
    (W_O : WeierstrassCurve v.valuationSubring) [W_O.IsElliptic]
    {W_K : WeierstrassCurve K} [W_K.IsElliptic] (hW_eq : W_O.baseChange K = W_K)
    [WeierstrassCurve.IsIntegral v.valuationSubring W_K.toAffine]
    [(integralModel v.valuationSubring W_K.toAffine).IsElliptic]
    {n : ℕ} (hn : (n : ResidueField v.valuationSubring) ≠ 0) {P : W_K.toAffine.Point}
    (hnP : n • P = 0)
    (hred : WeierstrassCurve.Affine.Point.reductionHom v (W := W_K.toAffine) P = 0) : P = 0 := by
  have hn0 : n ≠ 0 := fun h0 ↦ hn (by rw [h0, Nat.cast_zero])
  have _ : NeZero n := ⟨hn0⟩
  let W := W_K.toAffine
  let W_k := (integralModel v.valuationSubring W).map (residue v.valuationSubring)
  let red := WeierstrassCurve.Affine.Point.reductionHom v (W := W)
  let T := AddSubgroup.torsionBy W_K.toAffine.Point (n : ℤ)
  let T_k := AddSubgroup.torsionBy W_k.toAffine.Point (n : ℤ)
  obtain ⟨eT⟩ := torsion_addEquiv_prod_decEq W_K n (Nat.cast_ne_zero.mpr hn0)
  obtain ⟨eTk⟩ := torsion_addEquiv_prod_decEq W_k n hn
  have _ : Finite T := Finite.of_equiv _ eT.symm.toEquiv
  have _ : Finite T_k := Finite.of_equiv _ eTk.symm.toEquiv
  classical
  let _ := Fintype.ofFinite T; let _ := Fintype.ofFinite T_k
  have hcard : Fintype.card T = Fintype.card T_k := by
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
      Nat.card_congr eT.toEquiv, Nat.card_congr eTk.toEquiv]
  let f : T →+ T_k :=
    { toFun := fun Q ↦ ⟨red Q.1, AddSubgroup.torsionBy.nsmul_iff.mpr <| by
        rw [← map_nsmul, AddSubgroup.torsionBy.nsmul_iff.mp Q.2, map_zero]⟩
      map_zero' := Subtype.ext (map_zero red), map_add' := fun _ _ ↦ Subtype.ext (map_add red _ _) }
  have hsurj : Function.Surjective f := fun ⟨Q, hQ⟩ ↦ by
    obtain ⟨R, hRn, hRred⟩ := reductionHom_torsionBy_surjective_of_eq v W_O hW_eq n hn0 Q
      (AddSubgroup.torsionBy.nsmul_iff.mp hQ)
    exact ⟨⟨R, AddSubgroup.torsionBy.nsmul_iff.mpr hRn⟩, Subtype.ext hRred⟩
  have hinj := ((Fintype.bijective_iff_surjective_and_card f).mpr ⟨hsurj, hcard⟩).1
  exact congrArg (fun a : T ↦ a.1) (hinj (Subtype.ext (by simpa [f] using hred) :
    f ⟨P, AddSubgroup.torsionBy.nsmul_iff.mpr hnP⟩ = f 0))

private lemma tateNormalForm_integral_reduction
    (W_O : WeierstrassCurve v.valuationSubring)
    {W_K : WeierstrassCurve K} (hW_eq : W_O.baseChange K = W_K)
    [WeierstrassCurve.IsIntegral v.valuationSubring W_K.toAffine]
    [(integralModel v.valuationSubring W_K.toAffine).IsElliptic]
    (P : W_K.toAffine.Point)
    (h2P : 2 • WeierstrassCurve.Affine.Point.reductionHom v (W := W_K.toAffine) P ≠ 0) :
    ∃ aO bO : v.valuationSubring,
      ((aO : K), (bO : K)) = (⟨W_K, P⟩ : PointedWeierstrassCurve K).tateNormalFormCoeffs ∧
      (residue v.valuationSubring aO, residue v.valuationSubring bO) =
        (⟨(integralModel v.valuationSubring W_K.toAffine).map (residue v.valuationSubring),
          WeierstrassCurve.Affine.Point.reductionHom v (W := W_K.toAffine) P⟩ :
          PointedWeierstrassCurve (ResidueField v.valuationSubring)).tateNormalFormCoeffs := by
  let O := v.valuationSubring; let π := residue O; let ι := algebraMap O K
  let W := W_K.toAffine; let W_k := (integralModel O W).map π
  let P_k := WeierstrassCurve.Affine.Point.reductionHom v (W := W) P
  have hW_O_k : W_O.map π = W_k := by
    dsimp only [W_k]; rw [WeierstrassCurve.integralModel_eq_of_baseChange_eq hW_eq]
  have hP_red_ne : P_k ≠ 0 := fun h0 ↦ h2P (by change 2 • P_k = 0; rw [h0, nsmul_zero])
  have hP_ne : P ≠ 0 := fun h0 ↦
    hP_red_ne (by change WeierstrassCurve.Affine.Point.reductionHom v P = 0; rw [h0, map_zero])
  obtain ⟨xP, yP, hnsP, hPeq⟩ := WeierstrassCurve.Affine.Point.exists_eq_some_of_ne_zero hP_ne
  have hvx : v xP ≤ 1 := le_of_not_gt fun hgt ↦ hP_red_ne <|
    (WeierstrassCurve.Affine.Point.reductionHom_eq_zero_iff v P).mpr (.inr (by rw [hPeq]; simpa))
  have hvy : v yP ≤ 1 :=
    WeierstrassCurve.Affine.valuation_y_le_one_of_valuation_x_le_one v hnsP.1 hvx
  let xO : O := ⟨xP, (v.mem_valuationSubring_iff _).mpr hvx⟩
  let yO : O := ⟨yP, (v.mem_valuationSubring_iff _).mpr hvy⟩
  have hns_k := WeierstrassCurve.Affine.Point.nonsingularLift_reduction v
    (WeierstrassCurve.Affine.Point.some xP yP hnsP)
  rw [WeierstrassCurve.Affine.Point.reduction_some_of_valuation_le_one v hnsP hvx,
    WeierstrassCurve.Projective.nonsingularLift_some] at hns_k
  have hPk_eq : P_k = .some (π xO) (π yO) hns_k := by
    dsimp only [P_k]; rw [hPeq]
    exact WeierstrassCurve.Affine.Point.reductionHom_some_of_valuation_le_one v hnsP hvx hns_k
  have hψ₂_k : W_k.ψ₂.evalEval (π xO) (π yO) ≠ 0 :=
    (WeierstrassCurve.evalEval_ψ₂_eq_zero_iff_nsmul_eq_zero _ hns_k).not.mpr (hPk_eq ▸ h2P)
  let ψ₂O : O := W_O.ψ₂.evalEval xO yO; let Ψ₃O : O := W_O.Ψ₃.eval xO
  have hψ₂O_π : π ψ₂O = W_k.ψ₂.evalEval (π xO) (π yO) := by
    rw [← hW_O_k, WeierstrassCurve.map_ψ₂, Polynomial.map_mapRingHom_evalEval]
  have hΨ₃O_π : π Ψ₃O = W_k.Ψ₃.eval (π xO) := by
    rw [← hW_O_k, WeierstrassCurve.map_Ψ₃, Polynomial.eval_map_apply]
  have hψ₂O_unit : IsUnit ψ₂O := notMem_maximalIdeal.mp fun hm ↦
    hψ₂_k (hψ₂O_π.symm.trans ((residue_eq_zero_iff _).mpr hm))
  let invψ₂ : O := (hψ₂O_unit.unit⁻¹ : Oˣ)
  have hinv_π : π invψ₂ = (π ψ₂O)⁻¹ := mul_left_cancel₀ (hψ₂O_π.symm ▸ hψ₂_k) <| by
    rw [← map_mul, hψ₂O_unit.mul_val_inv, map_one, mul_inv_cancel₀ (hψ₂O_π.symm ▸ hψ₂_k)]
  have hinv_K : ι invψ₂ = (ι ψ₂O)⁻¹ := mul_left_cancel₀ (hψ₂O_unit.map ι).ne_zero <| by
    rw [← map_mul, hψ₂O_unit.mul_val_inv, map_one, mul_inv_cancel₀ (hψ₂O_unit.map ι).ne_zero]
  let aO : O := Ψ₃O * invψ₂ ^ 3 *
    (W_O.a₁ + 2 * ((W_O.a₄ + 2 * xO * W_O.a₂ - yO * W_O.a₁ + 3 * xO ^ 2) * invψ₂))
  let bO : O := Ψ₃O ^ 3 * invψ₂ ^ 8
  have hψ₂O_K : ι ψ₂O = W_K.ψ₂.evalEval xP yP := by
    rw [← hW_eq, WeierstrassCurve.baseChange, WeierstrassCurve.map_ψ₂]
    exact (Polynomial.map_mapRingHom_evalEval ι W_O.ψ₂ xO yO).symm
  have hΨ₃O_K : ι Ψ₃O = W_K.Ψ₃.eval xP := by
    rw [← hW_eq, WeierstrassCurve.baseChange, WeierstrassCurve.map_Ψ₃]
    exact (Polynomial.eval_map_apply ι xO).symm
  refine ⟨aO, bO, ?_, ?_⟩
  · rw [hPeq, PointedWeierstrassCurve.tateNormalFormCoeffs_mk_some]
    ext
    · change ι aO = _; simp only [aO, map_mul, map_add, map_sub, map_pow, map_ofNat,
        hinv_K, hψ₂O_K, hΨ₃O_K, ← hW_eq, WeierstrassCurve.baseChange, map_a₁, map_a₂, map_a₄]; rfl
    · change ι bO = _; simp only [bO, map_mul, map_pow, hinv_K, hψ₂O_K, hΨ₃O_K]
  · change (π aO, π bO) = (⟨W_k, P_k⟩ : PointedWeierstrassCurve _).tateNormalFormCoeffs
    rw [hPk_eq, PointedWeierstrassCurve.tateNormalFormCoeffs_mk_some]
    ext
    · simp only [aO, map_mul, map_add, map_sub, map_pow, map_ofNat,
        hinv_π, hψ₂O_π, hΨ₃O_π, ← hW_O_k, WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₂,
        WeierstrassCurve.map_a₄]
    · simp only [bO, map_mul, map_pow, hinv_π, hψ₂O_π, hΨ₃O_π]

end ValuationTransportHelpers
private lemma variableChangeIsogeny_map {F K : Type*} [Field F] [Field K]
    {W₁ W₂ : WeierstrassCurve.Affine F} (C : WeierstrassCurve.VariableChange F)
    (h : C • W₁ = W₂) (f : F →+* K) (hf : C.map f • W₁.map f = W₂.map f) :
    (TauCeti.Isogeny.variableChangeIsogeny C h).map f =
      TauCeti.Isogeny.variableChangeIsogeny (C.map f) hf := by
  have hinv : (C.map f)⁻¹ = C⁻¹.map f := (map_inv (WeierstrassCurve.VariableChange.mapHom f) C).symm
  apply TauCeti.Isogeny.ext; apply WeierstrassCurve.Affine.CoordinateRing.algHom_ext
  · simp only [TauCeti.Isogeny.map_pullback, TauCeti.CoordinatePullback.map_of_X,
      TauCeti.Isogeny.variableChangeIsogeny_pullback, TauCeti.Isogeny.variableChangePullback_apply,
      WeierstrassCurve.Affine.CoordinateRing.variableChangeEquiv_symm_of_X, map_add, map_mul,
      map_pow, ← IsScalarTower.algebraMap_apply,
      WeierstrassCurve.Affine.FunctionField.map_algebraMap,
      WeierstrassCurve.Affine.FunctionField.map_algebraMap_coordinateRing,
      WeierstrassCurve.Affine.CoordinateRing.map_of_X]; rw [hinv]; rfl
  · simp only [TauCeti.Isogeny.map_pullback, TauCeti.CoordinatePullback.map_root,
      TauCeti.Isogeny.variableChangeIsogeny_pullback, TauCeti.Isogeny.variableChangePullback_apply,
      WeierstrassCurve.Affine.CoordinateRing.variableChangeEquiv_symm_root, map_add, map_mul,
      map_pow, ← IsScalarTower.algebraMap_apply,
      WeierstrassCurve.Affine.FunctionField.map_algebraMap,
      WeierstrassCurve.Affine.FunctionField.map_algebraMap_coordinateRing,
      WeierstrassCurve.Affine.CoordinateRing.map_of_X,
      WeierstrassCurve.Affine.CoordinateRing.map_root]; rw [hinv]; rfl

/-! ### 2. Ramification of `ℓ²`-th Roots of Unity and Inertia Triviality on Reduction -/

section RamificationAndInertia

variable {K_loc Γ₀ : Type*} [Field K_loc] [ValuativeRel K_loc] [TopologicalSpace K_loc]
  [IsNonarchimedeanLocalField K_loc]

/-- **Ramification of `ℓ²`-th roots of unity over unramified local fields**: if `K_loc` is a
nonarchimedean local field of characteristic `0` with residue characteristic `ℓ` in which
`(ℓ : 𝒪[K_loc])` is irreducible, then for every primitive `ℓ²`-th root of unity `ζ ∈ K_loc^{alg}`
there exists `σ ∈ inertiaSubgroup K_loc` with `σ ζ ≠ ζ`. -/
theorem exists_mem_inertiaSubgroup_ne_self_of_isPrimitiveRoot_sq [CharZero K_loc]
    {ℓ : ℕ} [hℓ : Fact ℓ.Prime] [CharP 𝓀[K_loc] ℓ]
    (hℓ_unram : Irreducible (ℓ : 𝒪[K_loc]))
    {ζ : AlgebraicClosure K_loc} (hζ : IsPrimitiveRoot ζ (ℓ ^ 2)) :
    ∃ σ : AlgebraicClosure K_loc ≃ₐ[K_loc] AlgebraicClosure K_loc,
      σ ∈ inertiaSubgroup K_loc ∧ σ ζ ≠ ζ := by
  classical
  by_contra hall; push Not at hall
  let E : IntermediateField K_loc (AlgebraicClosure K_loc) :=
    IntermediateField.adjoin K_loc ({ζ} : Set (AlgebraicClosure K_loc))
  have _ : FiniteDimensional K_loc E :=
    IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral ζ)
  let _ : ValuativeRel E := finiteIntermediateFieldValuativeRel K_loc (AlgebraicClosure K_loc) E
  let _ : TopologicalSpace E := finiteIntermediateFieldTopology K_loc (AlgebraicClosure K_loc) E
  have _ : IsNonarchimedeanLocalField E :=
    finiteIntermediateField_isNonarchimedeanLocalField K_loc (AlgebraicClosure K_loc) E
  have _ : ValuativeExtension K_loc E :=
    finiteIntermediateField_valuativeExtension K_loc (AlgebraicClosure K_loc) E
  have hfix : inertiaSubgroup K_loc ≤ E.fixingSubgroup := fun σ hσ ↦ by
    let τ : AlgebraicClosure K_loc ≃ₐ[K_loc] AlgebraicClosure K_loc := σ
    refine (IntermediateField.mem_fixingSubgroup_iff E τ).mpr fun x hx ↦ ?_
    induction hx using IntermediateField.adjoin_induction with
    | mem y hy => rw [Set.mem_singleton_iff] at hy; rw [hy]; exact hall σ hσ
    | algebraMap a => exact τ.commutes a
    | add _ _ _ _ h₁ h₂ => rw [map_add, h₁, h₂]
    | mul _ _ _ _ h₁ h₂ => rw [map_mul, h₁, h₂]
    | inv _ _ h₁ => rw [map_inv₀, h₁]
  have hunram : IsUnramified K_loc E := (inertiaSubgroup_le_fixingSubgroup_iff E).mp hfix
  have hℓE : Irreducible (ℓ : 𝒪[E]) := by
    simpa only [map_natCast] using hunram.irreducible_algebraMap (L := E) hℓ_unram
  let ζE : E := ⟨ζ, IntermediateField.subset_adjoin K_loc _ (Set.mem_singleton ζ)⟩
  have hζE_pow : ζE ^ (ℓ ^ 2) = 1 := Subtype.ext hζ.pow_eq_one
  have hζE_mem : ζE ∈ 𝒪[E] := by
    rw [Valuation.mem_integer_iff]; by_contra hgt
    have hpow : 1 < valuation E (ζE ^ (ℓ ^ 2)) := by
      rw [map_pow]; exact one_lt_pow₀ (not_le.mp hgt) (pow_ne_zero 2 hℓ.out.ne_zero)
    rw [hζE_pow, map_one] at hpow; exact lt_irrefl 1 hpow
  let z : 𝒪[E] := ⟨ζE, hζE_mem⟩
  have hz_pow : z ^ (ℓ ^ 2) = 1 := Subtype.ext hζE_pow
  have hω_ne : z ^ ℓ ≠ 1 := fun h1 ↦ (Nat.le_of_dvd hℓ.out.pos (hζ.dvd_of_pow_eq_one ℓ
    (congrArg (fun a : 𝒪[E] ↦ (a.1 : AlgebraicClosure K_loc)) h1))).not_gt
      (by nlinarith [hℓ.out.two_le])
  have _ : CharP 𝓀[E] ℓ := charP_of_injective_algebraMap (algebraMap 𝓀[K_loc] 𝓀[E]).injective ℓ
  have hres_z : residue 𝒪[E] z = 1 := sub_eq_zero.mp <| eq_zero_of_pow_eq_zero (n := ℓ ^ 2) <| by
    have _ : ExpChar 𝓀[E] ℓ := .prime hℓ.out
    rw [sub_pow_expChar_pow, ← map_pow, hz_pow, map_one, one_pow, sub_self]
  let ω : 𝒪[E] := z ^ ℓ
  have hω_pow : ω ^ ℓ = 1 := by rw [← pow_mul, ← sq]; exact hz_pow
  have hsum_ω : ∑ j ∈ Finset.range ℓ, ω ^ j = 0 :=
    (mul_eq_zero.mp (by rw [mul_comm, geom_sum_mul, hω_pow, sub_self])).resolve_left
      (sub_ne_zero.mpr hω_ne)
  let c : 𝒪[E] := ∑ j ∈ Finset.range ℓ, ∑ r ∈ Finset.range j, ω ^ r
  have hℓ_fac1 : (ℓ : 𝒪[E]) = (1 - ω) * c := by
    have h1 : (ℓ : 𝒪[E]) = ∑ j ∈ Finset.range ℓ, (1 - ω ^ j) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
        hsum_ω, sub_zero]
    rw [h1, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by have hgeom := geom_sum_mul ω j; linear_combination hgeom
  let s : 𝒪[E] := ∑ t ∈ Finset.range ℓ, z ^ t
  have hℓ_fac : (ℓ : 𝒪[E]) = (1 - z) * (s * c) := by
    have hω_fac : 1 - ω = (1 - z) * s := by have h := geom_sum_mul z ℓ; linear_combination h
    rw [hℓ_fac1, hω_fac, mul_assoc]
  exact (hℓE.isUnit_or_isUnit hℓ_fac).elim
    (fun hu ↦ (hu.map (residue 𝒪[E])).ne_zero (by rw [map_sub, map_one, hres_z, sub_self]))
    (fun hu ↦ (hu.map (residue 𝒪[E])).ne_zero <| by
      have hs0 : residue 𝒪[E] s = 0 := by
        simp only [s, map_sum, map_pow, hres_z, one_pow, Finset.sum_const, Finset.card_range,
          nsmul_eq_mul, mul_one, CharP.cast_eq_zero]
      rw [map_mul, hs0, zero_mul])

variable [LinearOrderedCommGroupWithZero Γ₀]
  (v : Valuation (AlgebraicClosure K_loc) Γ₀)
  (hv : (v.comap (algebraMap K_loc (AlgebraicClosure K_loc))).IsEquiv
    (ValuativeRel.valuation K_loc))
include hv

/-- For a valuation `v` on `AlgebraicClosure K_loc` extending `ValuativeRel.valuation K_loc`,
every `K_loc`-automorphism `σ` preserves the equivalence class of `v`. -/
theorem valuation_comap_algEquiv_isEquiv
    (σ : AlgebraicClosure K_loc ≃ₐ[K_loc] AlgebraicClosure K_loc) :
    (v.comap (σ : AlgebraicClosure K_loc →+* AlgebraicClosure K_loc)).IsEquiv v := by
  have hcomap : ((v.comap (σ : AlgebraicClosure K_loc →+* AlgebraicClosure K_loc)).comap
      (algebraMap K_loc (AlgebraicClosure K_loc))).IsEquiv (ValuativeRel.valuation K_loc) := by
    have heq : (v.comap (σ : AlgebraicClosure K_loc →+* AlgebraicClosure K_loc)).comap
        (algebraMap K_loc (AlgebraicClosure K_loc)) =
        v.comap (algebraMap K_loc (AlgebraicClosure K_loc)) := by
      ext x; simp [Valuation.comap_apply]
    rwa [heq]
  exact algebraicExtensionValuation_isEquiv hcomap hv

/-- Every element of `inertiaSubgroup K_loc` acts trivially on the residue field of a valuation `v`
on `AlgebraicClosure K_loc` extending `valuation K_loc`. -/
theorem residue_apply_eq_self_of_mem_inertiaSubgroup
    {σ : AlgebraicClosure K_loc ≃ₐ[K_loc] AlgebraicClosure K_loc}
    (hσ : σ ∈ inertiaSubgroup K_loc) (x : v.valuationSubring) :
    residue v.valuationSubring
      ⟨σ x.1, (v.mem_valuationSubring_iff _).mpr <|
        ((valuation_comap_algEquiv_isEquiv v hv σ).le_one_iff_le_one).mpr
          ((v.mem_valuationSubring_iff _).mp x.2)⟩ =
      residue v.valuationSubring x := by
  classical
  let K := AlgebraicClosure K_loc
  let E : IntermediateField K_loc K := IntermediateField.adjoin K_loc ({x.1} : Set K)
  have _ : FiniteDimensional K_loc E :=
    IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral x.1)
  let M : IntermediateField K_loc K := IntermediateField.normalClosure K_loc E K
  let _ : ValuativeRel M := finiteIntermediateFieldValuativeRel K_loc K M
  let _ : TopologicalSpace M := finiteIntermediateFieldTopology K_loc K M
  have _ : IsNonarchimedeanLocalField M :=
    finiteIntermediateField_isNonarchimedeanLocalField K_loc K M
  have _ : ValuativeExtension K_loc M := finiteIntermediateField_valuativeExtension K_loc K M
  let xE : E := ⟨x.1, IntermediateField.subset_adjoin K_loc _ (Set.mem_singleton x.1)⟩
  let xM : M := algebraMap E M xE
  have _hxM_val : (xM : K) = x.1 := rfl
  have hvM : (v.comap (algebraMap M K)).IsEquiv (ValuativeRel.valuation M) := by
    have h1 : ((v.comap (algebraMap M K)).comap (algebraMap K_loc M)).IsEquiv
        (ValuativeRel.valuation K_loc) := by
      have heq : (v.comap (algebraMap M K)).comap (algebraMap K_loc M) =
          v.comap (algebraMap K_loc K) := by
        ext a
        change v (algebraMap M K (algebraMap K_loc M a)) = v (algebraMap K_loc K a)
        rw [← IsScalarTower.algebraMap_apply K_loc M K]
      rwa [heq]
    exact algebraicExtensionValuation_isEquiv h1
      (ValuativeRel.isEquiv ((ValuativeRel.valuation M).comap (algebraMap K_loc M))
        (ValuativeRel.valuation K_loc))
  have hxM_int : xM ∈ 𝒪[M] := by
    rw [Valuation.mem_integer_iff, ← hvM.le_one_iff_le_one]
    exact (v.mem_valuationSubring_iff _).mp x.2
  have hres_mem := restrictNormal_mem_lowerRamificationGroup_zero (L := M) hσ
  rw [LocalFieldsRamification.lowerRamificationGroup_def,
    TauCeti.IsLocalRing.mem_ramificationGroup_zero_iff] at hres_mem
  have hltM := hres_mem ⟨xM, hxM_int⟩
  rw [mem_maximalIdeal, mem_nonunits_iff, Valuation.Integer.not_isUnit_iff_valuation_lt_one] at hltM
  have hltK : v (σ x.1 - x.1) < 1 := by
    have h := hvM.lt_one_iff_lt_one.mpr hltM
    have hcomm : algebraMap M K ((σ.restrictNormal M • (⟨xM, hxM_int⟩ : 𝒪[M]) -
        ⟨xM, hxM_int⟩ : 𝒪[M]) : M) = σ x.1 - x.1 := by
      change algebraMap M K (σ.restrictNormal M xM - xM) = σ x.1 - x.1
      rw [map_sub, AlgEquiv.restrictNormal_commutes]; rfl
    rwa [Valuation.comap_apply, hcomm] at h
  rw [← sub_eq_zero, ← map_sub, residue_eq_zero_iff]
  exact (Valuation.mem_maximalIdeal_iff (v := v)).mpr hltK

/-- For a curve `W₀` over `K_loc` with good reduction over `𝒪[K_loc]` and a valuation `v` on
`K = AlgebraicClosure K_loc` extending `valuation K_loc`:
1. Every `σ ∈ Gal(K / K_loc)` preserves `ker(reductionHom v)`.
2. Every `σ ∈ inertiaSubgroup K_loc` fixes `reductionHom v P` for all `P ∈ W(K)`. -/
theorem reductionHom_pointGaloisAction_props [DecidableEq (AlgebraicClosure K_loc)]
    [DecidableEq (ResidueField v.valuationSubring)]
    (W₀ : WeierstrassCurve K_loc) [IsIntegral 𝒪[K_loc] W₀]
    [(integralModel 𝒪[K_loc] W₀).IsElliptic] :
    let K := AlgebraicClosure K_loc
    have _ := isIntegral_baseChange_valSubring v hv W₀
    have _ := isElliptic_integralModel_valSubring v hv W₀
    (∀ (σ : K ≃ₐ[K_loc] K) (P : (W₀⁄K).toAffine.Point),
      WeierstrassCurve.Affine.Point.reductionHom v (W := (W₀⁄K).toAffine)
          (Multiplicative.toAdd (W₀.pointGaloisAction σ) P) = 0 ↔
        WeierstrassCurve.Affine.Point.reductionHom v (W := (W₀⁄K).toAffine) P = 0) ∧
    (∀ (σ : K ≃ₐ[K_loc] K), σ ∈ inertiaSubgroup K_loc → ∀ (P : (W₀⁄K).toAffine.Point),
      WeierstrassCurve.Affine.Point.reductionHom v (W := (W₀⁄K).toAffine)
          (Multiplicative.toAdd (W₀.pointGaloisAction σ) P) =
        WeierstrassCurve.Affine.Point.reductionHom v (W := (W₀⁄K).toAffine) P) := by
  intro K _ _
  have h1 : ∀ (σ : K ≃ₐ[K_loc] K) (P : (W₀⁄K).toAffine.Point),
      WeierstrassCurve.Affine.Point.reductionHom v (W := (W₀⁄K).toAffine)
          (Multiplicative.toAdd (W₀.pointGaloisAction σ) P) = 0 ↔
        WeierstrassCurve.Affine.Point.reductionHom v (W := (W₀⁄K).toAffine) P = 0 := fun σ P ↦ by
    rw [WeierstrassCurve.Affine.Point.reductionHom_eq_zero_iff,
      WeierstrassCurve.Affine.Point.reductionHom_eq_zero_iff]
    cases P with
    | zero => rw [← WeierstrassCurve.Affine.Point.zero_def, map_zero]
    | some x y h =>
      rw [W₀.pointGaloisAction_apply, WeierstrassCurve.Affine.Point.map_some]
      simp only [WeierstrassCurve.Affine.Point.some_ne_zero, false_or,
        WeierstrassCurve.Affine.Point.xCoord_some]
      exact not_le.symm.trans
        ((not_congr ((valuation_comap_algEquiv_isEquiv v hv σ).le_one_iff_le_one (x := x))).trans
          not_le)
  refine ⟨h1, fun σ hσ P ↦ ?_⟩
  by_cases hP_zero : WeierstrassCurve.Affine.Point.reductionHom v (W := (W₀⁄K).toAffine) P = 0
  · rw [hP_zero, (h1 σ P).mpr hP_zero]
  · cases P with
    | zero => exfalso; exact hP_zero (map_zero _)
    | some x y h =>
      have hvx : v x ≤ 1 := le_of_not_gt fun hgt ↦
        hP_zero ((WeierstrassCurve.Affine.Point.reductionHom_eq_zero_iff v _).mpr (.inr (by simpa)))
      have hvy : v y ≤ 1 :=
        WeierstrassCurve.Affine.valuation_y_le_one_of_valuation_x_le_one v h.1 hvx
      have hvσx : v (σ x) ≤ 1 :=
        ((valuation_comap_algEquiv_isEquiv v hv σ).le_one_iff_le_one).mpr hvx
      have hPσ_ne : Multiplicative.toAdd (W₀.pointGaloisAction σ) (.some x y h) ≠ 0 := by
        rw [W₀.pointGaloisAction_apply, WeierstrassCurve.Affine.Point.map_some]
        simp
      obtain ⟨x', y', hσ_ns, hPσ_eq⟩ :=
        WeierstrassCurve.Affine.Point.exists_eq_some_of_ne_zero hPσ_ne
      have hxy' : x' = σ x ∧ y' = σ y := by
        rw [W₀.pointGaloisAction_apply, WeierstrassCurve.Affine.Point.map_some] at hPσ_eq
        exact WeierstrassCurve.Affine.Point.some.inj hPσ_eq.symm
      rcases hxy' with ⟨rfl, rfl⟩
      have hns := WeierstrassCurve.Affine.Point.nonsingularLift_reduction v
        (WeierstrassCurve.Affine.Point.some x y h)
      rw [WeierstrassCurve.Affine.Point.reduction_some_of_valuation_le_one v h hvx,
        WeierstrassCurve.Projective.nonsingularLift_some] at hns
      have hx_res : residue v.valuationSubring ⟨σ x, (v.mem_valuationSubring_iff _).mpr hvσx⟩ =
          residue v.valuationSubring ⟨x, (v.mem_valuationSubring_iff _).mpr hvx⟩ :=
        residue_apply_eq_self_of_mem_inertiaSubgroup v hv hσ
          ⟨x, (v.mem_valuationSubring_iff _).mpr hvx⟩
      have hvσy : v (σ y) ≤ 1 :=
        WeierstrassCurve.Affine.valuation_y_le_one_of_valuation_x_le_one v hσ_ns.1 hvσx
      have hy_res : residue v.valuationSubring ⟨σ y, (v.mem_valuationSubring_iff _).mpr hvσy⟩ =
          residue v.valuationSubring ⟨y, (v.mem_valuationSubring_iff _).mpr hvy⟩ :=
        residue_apply_eq_self_of_mem_inertiaSubgroup v hv hσ
          ⟨y, (v.mem_valuationSubring_iff _).mpr hvy⟩
      have hns' : ((integralModel v.valuationSubring (W₀⁄K).toAffine).map
          (residue v.valuationSubring)).toAffine.Nonsingular
          (residue v.valuationSubring ⟨σ x, (v.mem_valuationSubring_iff _).mpr hvσx⟩)
          (residue v.valuationSubring ⟨σ y, (v.mem_valuationSubring_iff _).mpr hvσy⟩) := by
        rw [hx_res, hy_res]; exact hns
      rw [hPσ_eq, WeierstrassCurve.Affine.Point.reductionHom_some_of_valuation_le_one v h hvx hns,
        WeierstrassCurve.Affine.Point.reductionHom_some_of_valuation_le_one v hσ_ns hvσx hns']
      simp only [WeierstrassCurve.Affine.Point.some.injEq]
      exact ⟨hx_res, hy_res⟩

end RamificationAndInertia

/-! ### 3. Good Ordinary Descent and Non-Canonicity of the Dual Kernel -/

section CanonicalDescentAndDual

private lemma exists_addOrderOf_eq_cube {G : Type*} [AddCommGroup G] {A : AddSubgroup G}
    {ℓ : ℕ} (hℓ : ℓ.Prime) [Finite A]
    (hcardA : Nat.card A = ℓ ^ 3)
    (hA_tor : ∀ x ∈ A, ℓ ^ 3 • x = 0)
    (hcardA1 : Nat.card {x : A // ℓ • x.1 = 0} = ℓ) :
    ∃ e ∈ A, addOrderOf e = ℓ ^ 3 := by
  classical
  by_contra hno; push Not at hno
  have hsq : ∀ x : A, ℓ ^ 2 • x.1 = 0 := fun x ↦ by
    rcases (Nat.dvd_prime_pow hℓ).mp (addOrderOf_dvd_iff_nsmul_eq_zero.mpr (hA_tor x.1 x.2))
      with ⟨k, hk3, hord⟩
    have hk2 : k ≤ 2 := by
      by_contra hgt; exact hno x.1 x.2 (by rw [hord, show k = 3 by omega])
    exact addOrderOf_dvd_iff_nsmul_eq_zero.mp (by rw [hord]; exact pow_dvd_pow ℓ hk2)
  let mulℓ : A →+ A :=
    { toFun := fun x ↦ ⟨ℓ • x.1, A.nsmul_mem x.2 ℓ⟩
      map_zero' := Subtype.ext (smul_zero ℓ)
      map_add' := fun x y ↦ Subtype.ext (smul_add ℓ x.1 y.1) }
  have hker_card : Nat.card mulℓ.ker = ℓ := by
    let eker : mulℓ.ker ≃ {x : A // ℓ • x.1 = 0} :=
      { toFun := fun x ↦ ⟨x.1, congrArg (fun a : A ↦ (a : G)) x.2⟩
        invFun := fun x ↦ ⟨x.1, Subtype.ext x.2⟩
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
    rw [Nat.card_congr eker, hcardA1]
  have hrange_le : mulℓ.range ≤ mulℓ.ker := by
    rintro _ ⟨x, rfl⟩; apply Subtype.ext; change ℓ • (ℓ • x.1) = 0
    rw [smul_smul, ← sq]; exact hsq x
  have hmul := AddSubgroup.index_mul_card mulℓ.ker
  rw [AddSubgroup.index, Nat.card_congr (QuotientAddGroup.quotientKerEquivRange mulℓ).toEquiv,
    hker_card, hcardA] at hmul
  have hrange_card : Nat.card mulℓ.range = ℓ ^ 2 :=
    Nat.mul_right_cancel hℓ.pos (by rw [show ℓ ^ 2 * ℓ = ℓ ^ 3 by ring]; exact hmul)
  have hle_card : Nat.card mulℓ.range ≤ Nat.card mulℓ.ker := by
    let _ := Fintype.ofFinite A; let _ := Fintype.ofFinite mulℓ.range
    let _ := Fintype.ofFinite mulℓ.ker
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
    exact Fintype.card_le_of_injective (fun x ↦ ⟨x.1, hrange_le x.2⟩)
      fun _ _ h ↦ Subtype.ext (congrArg (fun a : mulℓ.ker ↦ a.1) h)
  rw [hrange_card, hker_card] at hle_card
  exact (by nlinarith [hℓ.two_le] : ℓ < ℓ ^ 2).not_ge hle_card

private lemma exists_zsmul_of_natCard_eq_addOrderOf {G : Type*} [AddCommGroup G]
    {A : AddSubgroup G} [Finite A] {e : G} (heA : e ∈ A) (hcard : Nat.card A = addOrderOf e)
    {x : G} (hx : x ∈ A) : ∃ c : ℤ, x = c • e := by
  have hle : AddSubgroup.zmultiples e ≤ A := AddSubgroup.zmultiples_le.mpr heA
  let _ := Fintype.ofFinite A; let inc : AddSubgroup.zmultiples e → A := fun a ↦ ⟨a.1, hle a.2⟩
  have hinj : Function.Injective inc := fun _ _ h ↦ Subtype.ext (congrArg (fun a : A ↦ a.1) h)
  have _ : Finite (AddSubgroup.zmultiples e) := Finite.of_injective inc hinj
  let _ := Fintype.ofFinite (AddSubgroup.zmultiples e)
  have hbij := (Fintype.bijective_iff_injective_and_card inc).mpr
    ⟨hinj, by rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, Nat.card_zmultiples,
      hcard]⟩
  obtain ⟨z, hz⟩ := hbij.2 ⟨x, hx⟩
  rcases AddSubgroup.mem_zmultiples_iff.mp
    ((congrArg (fun a : A ↦ (a : G)) hz : (z : G) = x) ▸ z.2) with ⟨c, rfl⟩
  exact ⟨c, rfl⟩

variable {K_loc Γ₀ : Type*} [Field K_loc] [ValuativeRel K_loc] [TopologicalSpace K_loc]
  [IsNonarchimedeanLocalField K_loc] [CharZero K_loc] [LinearOrderedCommGroupWithZero Γ₀]
  [DecidableEq (AlgebraicClosure K_loc)]
  (v : Valuation (AlgebraicClosure K_loc) Γ₀)
  [DecidableEq (ResidueField v.valuationSubring)]
  (hv : (v.comap (algebraMap K_loc (AlgebraicClosure K_loc))).IsEquiv
    (ValuativeRel.valuation K_loc))
include hv

/-- **Galois descent of the canonical subgroup quotient**: for a curve `W₀` over `K_loc` with
good ordinary reduction over `𝒪[K_loc]`, the canonical subgroup `C₀ = ker(red|_{W[ℓ]})` descends
to a `K_loc`-rational degree-`ℓ` isogeny `φ₀ : W₀ → W'₀` whose minimal target `W'₀` has good
ordinary reduction over `𝒪[K_loc]`, and whose base change to `K = AlgebraicClosure K_loc` factors
through `veluIsogeny (W₀⁄K) C₀` by a `K_loc`-rational change of variables. -/
theorem canonical_subgroup_velu_descent_good_ordinary
    {ℓ : ℕ} [hℓ : Fact ℓ.Prime] [CharP 𝓀[K_loc] ℓ]
    [CharP (ResidueField v.valuationSubring) ℓ]
    [IsAlgClosed (ResidueField v.valuationSubring)]
    (W₀ : WeierstrassCurve K_loc) [W₀.IsElliptic] [IsIntegral 𝒪[K_loc] W₀]
    [(integralModel 𝒪[K_loc] W₀).IsElliptic]
    (hord₀ : ((integralModel 𝒪[K_loc] W₀).map (residue 𝒪[K_loc])).IsOrdinary ℓ) :
    let K := AlgebraicClosure K_loc
    have _ := isIntegral_baseChange_valSubring v hv W₀
    have _ := isElliptic_integralModel_valSubring v hv W₀
    let W := (W₀⁄K).toAffine
    let C₀ : AddSubgroup (W⁄K).toAffine.Point :=
      (AddSubgroup.torsionBy W.Point (ℓ : ℤ) ⊓
        (WeierstrassCurve.Affine.Point.reductionHom v (W := W)).ker).map
          (WeierstrassCurve.Affine.Point.equivBaseChangeSelf W).toAddMonoidHom
    have _ : Finite C₀ := finite_canonicalSubgroup v hv W₀
    ∃ (W'₀ : WeierstrassCurve K_loc) (_ : W'₀.IsElliptic) (_ : IsIntegral 𝒪[K_loc] W'₀)
      (_ : (integralModel 𝒪[K_loc] W'₀).IsElliptic)
      (φ₀ : TauCeti.Isogeny W₀.toAffine W'₀.toAffine)
      (C_vc : WeierstrassCurve.VariableChange K_loc)
      (hC_vc : (C_vc.baseChange K) • (W.veluCurve C₀).toAffine = (W'₀⁄K).toAffine),
      ((integralModel 𝒪[K_loc] W'₀).map (residue 𝒪[K_loc])).IsOrdinary ℓ ∧
      φ₀.degree = ℓ ∧
      φ₀.map (algebraMap K_loc K) =
        (TauCeti.Isogeny.variableChangeIsogeny (C_vc.baseChange K) hC_vc).comp
          (W.veluIsogeny C₀) := by
  classical
  intro K _ _ W C₀ _
  have hred_props := reductionHom_pointGaloisAction_props v hv W₀
  have hC₀_gal : ∀ (σ : K ≃ₐ[K_loc] K) (P : (W₀⁄K).toAffine.Point),
      WeierstrassCurve.Affine.Point.equivBaseChangeSelf W P ∈ C₀ →
      WeierstrassCurve.Affine.Point.equivBaseChangeSelf W
        (Multiplicative.toAdd (W₀.pointGaloisAction σ) P) ∈ C₀ := fun σ P hP ↦ by
    rcases hP with ⟨Q, ⟨hQtor, hQker⟩, hQP⟩
    have hPQ : Q = P := (WeierstrassCurve.Affine.Point.equivBaseChangeSelf W).injective hQP
    subst hPQ
    refine ⟨Multiplicative.toAdd (W₀.pointGaloisAction σ) Q, ⟨?_, ?_⟩, rfl⟩
    · change Multiplicative.toAdd (W₀.pointGaloisAction σ) Q ∈ AddSubgroup.torsionBy W.Point (ℓ : ℤ)
      rw [AddSubgroup.torsionBy.nsmul_iff, ← map_nsmul,
        AddSubgroup.torsionBy.nsmul_iff.mp hQtor, map_zero]
    · change Multiplicative.toAdd (W₀.pointGaloisAction σ) Q ∈
        (WeierstrassCurve.Affine.Point.reductionHom v (W := W)).ker
      rw [AddMonoidHom.mem_ker, hred_props.1 σ Q]; exact AddMonoidHom.mem_ker.mp hQker
  obtain ⟨W₁, hW₁⟩ := WeierstrassCurve.exists_baseChange_eq_veluCurve W₀ C₀ hC₀_gal
  have hW₁_ell : W₁.IsElliptic := by
    have hK : (W₁⁄K).IsElliptic := hW₁.symm ▸ inferInstance
    rw [WeierstrassCurve.isElliptic_iff] at hK ⊢
    rw [WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ] at hK
    exact isUnit_iff_ne_zero.mpr fun h0 ↦ hK.ne_zero (by rw [h0, map_zero])
  have h1_velu : (1 : WeierstrassCurve.VariableChange K) • (W.veluCurve C₀).toAffine =
      (W₁⁄K).toAffine := by
    rw [one_smul]; exact congrArg WeierstrassCurve.toAffine hW₁.symm
  let φ_K : TauCeti.Isogeny (W₀⁄K).toAffine (W₁⁄K).toAffine :=
    (TauCeti.Isogeny.variableChangeIsogeny 1 h1_velu).comp (W.veluIsogeny C₀)
  have h1_XY : ∀ {W₂ : WeierstrassCurve.Affine K}
      (heq : (1 : WeierstrassCurve.VariableChange K) • (W.veluCurve C₀).toAffine = W₂),
      (TauCeti.Isogeny.variableChangeIsogeny 1 heq).fieldPullback W₂.genericX =
        (W.veluCurve C₀).toAffine.genericX ∧
      (TauCeti.Isogeny.variableChangeIsogeny 1 heq).fieldPullback W₂.genericY =
        (W.veluCurve C₀).toAffine.genericY := by
    intro W₂ heq; rw [one_smul] at heq; subst heq
    rw [TauCeti.Isogeny.variableChangeIsogeny_one, TauCeti.Isogeny.id_fieldPullback]
    exact ⟨rfl, rfl⟩
  have hX : φ_K.fieldPullback (W₁⁄K).toAffine.genericX = W.veluX C₀ := by
    dsimp only [φ_K]
    rw [TauCeti.Isogeny.comp_fieldPullback, AlgHom.comp_apply, (h1_XY h1_velu).1,
      WeierstrassCurve.Affine.fieldPullback_veluIsogeny_genericX]
  have hY : φ_K.fieldPullback (W₁⁄K).toAffine.genericY = W.veluY C₀ := by
    dsimp only [φ_K]
    rw [TauCeti.Isogeny.comp_fieldPullback, AlgHom.comp_apply, (h1_XY h1_velu).2,
      WeierstrassCurve.Affine.fieldPullback_veluIsogeny_genericY]
  have hφ_eqv : ∀ (σ : K ≃ₐ[K_loc] K) (z : (W₁⁄K).toAffine.FunctionField),
      W₀.functionFieldGaloisAction σ (φ_K.fieldPullback z) =
        φ_K.fieldPullback (W₁.functionFieldGaloisAction σ z) := fun σ z ↦
    RingHom.congr_fun (WeierstrassCurve.Affine.FunctionField.ringHom_ext
      (f := (W₀.functionFieldGaloisAction σ).toRingHom.comp φ_K.fieldPullback.toRingHom)
      (g := φ_K.fieldPullback.toRingHom.comp (W₁.functionFieldGaloisAction σ).toRingHom)
      (fun a ↦ by
        change W₀.functionFieldGaloisAction σ (φ_K.fieldPullback (algebraMap K _ a)) =
          φ_K.fieldPullback (W₁.functionFieldGaloisAction σ (algebraMap K _ a))
        rw [φ_K.fieldPullback.commutes, W₀.functionFieldGaloisAction_algebraMap,
          W₁.functionFieldGaloisAction_algebraMap, φ_K.fieldPullback.commutes])
      (by change W₀.functionFieldGaloisAction σ (φ_K.fieldPullback (W₁⁄K).toAffine.genericX) =
            φ_K.fieldPullback (W₁.functionFieldGaloisAction σ (W₁⁄K).toAffine.genericX)
          rw [W₁.functionFieldGaloisAction_genericX, hX]
          exact WeierstrassCurve.functionFieldGaloisAction_veluX W₀ C₀ (hC₀_gal σ))
      (by change W₀.functionFieldGaloisAction σ (φ_K.fieldPullback (W₁⁄K).toAffine.genericY) =
            φ_K.fieldPullback (W₁.functionFieldGaloisAction σ (W₁⁄K).toAffine.genericY)
          rw [W₁.functionFieldGaloisAction_genericY, hY]
          exact WeierstrassCurve.functionFieldGaloisAction_veluY W₀ C₀ (hC₀_gal σ))) z
  obtain ⟨ψ₁, hψ₁_map, -⟩ :=
    (TauCeti.Isogeny.existsUnique_map_eq_iff_galoisEquivariant W₀ W₁ φ_K).mpr hφ_eqv
  let W'₀ : WeierstrassCurve K_loc := W₁.minimal 𝒪[K_loc]
  obtain ⟨C_min, hC_min⟩ := W₁.exists_smul_eq_minimal 𝒪[K_loc]
  have hW₀_good : W₀.HasGoodReduction 𝒪[K_loc] :=
    (WeierstrassCurve.hasGoodReduction_iff_isUnit_integralModel_Δ 𝒪[K_loc] W₀).mpr
      (‹(integralModel 𝒪[K_loc] W₀).IsElliptic›.isUnit)
  have _ : IsMinimal 𝒪[K_loc] W₀ := hW₀_good.toIsMinimal
  have hW'₀_int : IsIntegral 𝒪[K_loc] W'₀ := inferInstance
  have hW'₀_ell : W'₀.IsElliptic := by
    have h1 : (C_min • W₁).IsElliptic := inferInstance; rwa [hC_min] at h1
  let φ₀ : TauCeti.Isogeny W₀.toAffine W'₀.toAffine :=
    (TauCeti.Isogeny.variableChangeIsogeny C_min
      (congrArg WeierstrassCurve.toAffine hC_min)).comp ψ₁
  have hW'₀_good : W'₀.HasGoodReduction 𝒪[K_loc] := φ₀.hasGoodReduction_iff.mp hW₀_good
  have hW'₀_red_ell : (integralModel 𝒪[K_loc] W'₀).IsElliptic :=
    ⟨(WeierstrassCurve.hasGoodReduction_iff_isUnit_integralModel_Δ 𝒪[K_loc] W'₀).mp hW'₀_good⟩
  have hord'₀ : ((integralModel 𝒪[K_loc] W'₀).map (residue 𝒪[K_loc])).IsOrdinary ℓ := by
    have _ : ExpChar 𝓀[K_loc] ℓ := .prime hℓ.out
    have _ : W₀.HasGoodReduction 𝒪[K_loc] := hW₀_good
    have _ : W'₀.HasGoodReduction 𝒪[K_loc] := hW'₀_good
    have hndvd : ¬ (ℓ : ℤ) ∣ (W₀.reduction 𝒪[K_loc]).frobeniusTrace :=
      (WeierstrassCurve.hasGoodOrdinaryReduction_iff_not_dvd_frobeniusTrace (R := 𝒪[K_loc])
        (p := ℓ) (W := W₀)).mp ⟨hord₀⟩
    rw [φ₀.frobeniusTrace_reduction_eq] at hndvd
    exact ((WeierstrassCurve.hasGoodOrdinaryReduction_iff_not_dvd_frobeniusTrace (R := 𝒪[K_loc])
      (p := ℓ) (W := W'₀)).mpr hndvd).isOrdinary_reduction
  have hC1_w : C_min.baseChange K • (W₁⁄K) = W'₀⁄K := by
    rw [WeierstrassCurve.baseChange, WeierstrassCurve.baseChange,
      WeierstrassCurve.VariableChange.baseChange, WeierstrassCurve.map_variableChange, hC_min]
  have hC1 : C_min.baseChange K • (W₁⁄K).toAffine = (W'₀⁄K).toAffine :=
    congrArg WeierstrassCurve.toAffine hC1_w
  have hC_min_K : C_min.baseChange K • (W.veluCurve C₀).toAffine = (W'₀⁄K).toAffine := by
    rwa [← hW₁]
  have hφ₀_map : φ₀.map (algebraMap K_loc K) =
      (TauCeti.Isogeny.variableChangeIsogeny (C_min.baseChange K) hC_min_K).comp
        (W.veluIsogeny C₀) := by
    dsimp only [φ₀]; rw [TauCeti.Isogeny.comp_map, hψ₁_map]; dsimp only [φ_K]
    rw [variableChangeIsogeny_map C_min _ (algebraMap K_loc K) hC1]
    change (TauCeti.Isogeny.variableChangeIsogeny (C_min.baseChange K) hC1).comp
      ((TauCeti.Isogeny.variableChangeIsogeny 1 h1_velu).comp (W.veluIsogeny C₀)) = _
    rw [← TauCeti.Isogeny.comp_assoc, TauCeti.Isogeny.variableChangeIsogeny_comp]
    congr 1; exact (TauCeti.Isogeny.variableChangeIsogeny_inj _ _ _ _).mpr (mul_one _)
  have hdeg_φ₀ : φ₀.degree = ℓ := by
    have hdeg_eq : (φ₀.map (algebraMap K_loc K)).degree =
        ((TauCeti.Isogeny.variableChangeIsogeny (C_min.baseChange K) hC_min_K).comp
          (W.veluIsogeny C₀)).degree := congrArg TauCeti.Isogeny.degree hφ₀_map
    rw [← TauCeti.Isogeny.degree_map φ₀ (algebraMap K_loc K), hdeg_eq,
      TauCeti.Isogeny.degree_comp, TauCeti.Isogeny.degree_variableChangeIsogeny, one_mul,
      WeierstrassCurve.Affine.degree_veluIsogeny]
    have _ := isElliptic_valCurveOfLocal v hv W₀
    have hsub := canonical_and_noncanonical_ell_subgroups_of_eq v (valCurveOfLocal v hv W₀)
      (isOrdinary_valCurveOfLocal_reduction v hv W₀ hord₀) (valCurveOfLocal_baseChange v hv W₀)
    let eC : (AddSubgroup.torsionBy W.Point (ℓ : ℤ) ⊓
        (WeierstrassCurve.Affine.Point.reductionHom v (W := W)).ker : AddSubgroup W.Point) ≃ C₀ :=
      { toFun := fun x ↦ ⟨WeierstrassCurve.Affine.Point.equivBaseChangeSelf W x.1, ⟨x.1, x.2, rfl⟩⟩
        invFun := fun y ↦ ⟨(WeierstrassCurve.Affine.Point.equivBaseChangeSelf W).symm y.1, by
          rcases y.2 with ⟨x, hx, hxy⟩; simpa [← hxy] using hx⟩
        left_inv := fun x ↦ Subtype.ext
          ((WeierstrassCurve.Affine.Point.equivBaseChangeSelf W).symm_apply_apply x.1)
        right_inv := fun y ↦ Subtype.ext
          ((WeierstrassCurve.Affine.Point.equivBaseChangeSelf W).apply_symm_apply y.1) }
    rw [← Nat.card_congr eC, hsub.2.1]
  exact ⟨W'₀, hW'₀_ell, hW'₀_int, hW'₀_red_ell, φ₀, C_min, hC_min_K, hord'₀, hdeg_φ₀, hφ₀_map⟩

/-- **Non-canonicity of the dual kernel**: under the hypotheses of
`canonical_subgroup_velu_descent_good_ordinary` with `Irreducible (ℓ : 𝒪[K_loc])`, the dual
isogeny `φ.dual : W' → W` has kernel `ker(φ.dual) ≠ C₀'` (the canonical subgroup of `W'[ℓ]`),
hence reduction maps `ker(φ.dual)` bijectively onto `W'_k[ℓ]`. -/
theorem dual_ker_ne_canonical_subgroup
    {ℓ : ℕ} [hℓ : Fact ℓ.Prime] [CharP 𝓀[K_loc] ℓ]
    [CharP (ResidueField v.valuationSubring) ℓ]
    [IsAlgClosed (ResidueField v.valuationSubring)]
    (hℓ_unram : Irreducible (ℓ : 𝒪[K_loc]))
    (W₀ W'₀ : WeierstrassCurve K_loc) [W₀.IsElliptic] [W'₀.IsElliptic]
    [IsIntegral 𝒪[K_loc] W₀] [(integralModel 𝒪[K_loc] W₀).IsElliptic]
    [IsIntegral 𝒪[K_loc] W'₀] [(integralModel 𝒪[K_loc] W'₀).IsElliptic]
    (hord₀ : ((integralModel 𝒪[K_loc] W₀).map (residue 𝒪[K_loc])).IsOrdinary ℓ)
    (φ₀ : TauCeti.Isogeny W₀.toAffine W'₀.toAffine) (hdeg : φ₀.degree = ℓ)
    (hker_φ :
      let K := AlgebraicClosure K_loc
      have _ := isIntegral_baseChange_valSubring v hv W₀
      have _ := isElliptic_integralModel_valSubring v hv W₀
      ∀ P : (W₀⁄K).toAffine.Point,
        (φ₀.map (algebraMap K_loc K)).toPointHom P = 0 ↔
          ℓ • P = 0 ∧ WeierstrassCurve.Affine.Point.reductionHom v (W := (W₀⁄K).toAffine) P = 0) :
    let K := AlgebraicClosure K_loc
    have _ := isIntegral_baseChange_valSubring v hv W'₀
    have _ := isElliptic_integralModel_valSubring v hv W'₀
    ∃ y : (W'₀⁄K).toAffine.Point,
      ℓ • y = 0 ∧
      WeierstrassCurve.Affine.Point.reductionHom v (W := (W'₀⁄K).toAffine) y = 0 ∧
      ((φ₀.map (algebraMap K_loc K)).dual).toPointHom y ≠ 0 := by
  intro K _ _
  have _ := isIntegral_baseChange_valSubring v hv W₀
  have _ := isElliptic_integralModel_valSubring v hv W₀
  have _ := isElliptic_valCurveOfLocal v hv W₀
  let W := (W₀⁄K).toAffine; let W' := (W'₀⁄K).toAffine
  let W_k := (integralModel v.valuationSubring W).map (residue v.valuationSubring)
  have hWk_ord : W_k.IsOrdinary ℓ := by
    dsimp only [W_k]; rw [integralModel_baseChange_valSubring v hv W₀]
    exact isOrdinary_valCurveOfLocal_reduction v hv W₀ hord₀
  have hℓ0 : ℓ ≠ 0 := hℓ.out.ne_zero
  have _ : NeZero (ℓ ^ 3) := ⟨pow_ne_zero 3 hℓ0⟩
  have hℓ3_K : ((ℓ ^ 3 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (pow_ne_zero 3 hℓ0)
  let T₃ := AddSubgroup.torsionBy (W₀⁄K).toAffine.Point ((ℓ ^ 3 : ℕ) : ℤ)
  let T₃k := AddSubgroup.torsionBy W_k.toAffine.Point ((ℓ ^ 3 : ℕ) : ℤ)
  let redW := WeierstrassCurve.Affine.Point.reductionHom v (W := W)
  let redW' := WeierstrassCurve.Affine.Point.reductionHom v (W := W')
  let K₃ : AddSubgroup W.Point := T₃ ⊓ redW.ker
  obtain ⟨eT₃⟩ := torsion_addEquiv_prod_decEq (W₀⁄K) (ℓ ^ 3) hℓ3_K
  have hcardT₃ : Nat.card T₃ = (ℓ ^ 3) ^ 2 := by
    rw [Nat.card_congr eT₃.toEquiv, Nat.card_prod, Nat.card_zmod, sq]
  have _ : Finite T₃ := Finite.of_equiv _ eT₃.symm.toEquiv
  classical
  have hcardT₃k : Nat.card T₃k = ℓ ^ 3 :=
    natCard_torsionBy_pow_of_isOrdinary W_k hWk_ord (r := 3) (by norm_num)
  have _ : Finite T₃k := Nat.finite_of_card_ne_zero (by rw [hcardT₃k]; exact pow_ne_zero 3 hℓ0)
  have hcardT₁k : Nat.card (AddSubgroup.torsionBy W_k.toAffine.Point (ℓ : ℤ)) = ℓ := by
    simpa [pow_one] using natCard_torsionBy_pow_of_isOrdinary W_k hWk_ord (r := 1) one_ne_zero
  let f₃ : T₃ →+ T₃k :=
    { toFun := fun P ↦ ⟨redW P.1, AddSubgroup.torsionBy.nsmul_iff.mpr <| by
        rw [← map_nsmul, AddSubgroup.torsionBy.nsmul_iff.mp P.2, map_zero]⟩
      map_zero' := Subtype.ext (map_zero redW)
      map_add' := fun _ _ ↦ Subtype.ext (map_add redW _ _) }
  have hf₃_surj : Function.Surjective f₃ := fun ⟨Q, hQ⟩ ↦ by
    obtain ⟨P, hP, hPred⟩ := reductionHom_torsionBy_surjective_of_eq v (valCurveOfLocal v hv W₀)
      (valCurveOfLocal_baseChange v hv W₀) (ℓ ^ 3) (pow_ne_zero 3 hℓ0) Q
      (AddSubgroup.torsionBy.nsmul_iff.mp hQ)
    exact ⟨⟨P, AddSubgroup.torsionBy.nsmul_iff.mpr hP⟩, Subtype.ext hPred⟩
  have hcardK₃ : Nat.card K₃ = ℓ ^ 3 := by
    have hmul := AddSubgroup.index_mul_card f₃.ker
    rw [AddSubgroup.index,
      Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective f₃ hf₃_surj).toEquiv,
      hcardT₃k, hcardT₃, sq] at hmul
    have hfk : Nat.card f₃.ker = ℓ ^ 3 := Nat.mul_left_cancel (pow_pos hℓ.out.pos 3) hmul
    let eK : f₃.ker ≃ K₃ :=
      { toFun := fun x ↦ ⟨x.1.1, ⟨x.1.2, AddMonoidHom.mem_ker.mpr
            (congrArg (fun a : T₃k ↦ a.1) x.2)⟩⟩
        invFun := fun x ↦ ⟨⟨x.1, x.2.1⟩, Subtype.ext (AddMonoidHom.mem_ker.mp x.2.2)⟩
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
    exact (Nat.card_congr eK).symm.trans hfk
  have _ : Finite K₃ := Nat.finite_of_card_ne_zero (by rw [hcardK₃]; exact pow_ne_zero 3 hℓ0)
  have hcardK₃_1 : Nat.card {x : K₃ // ℓ • x.1 = 0} = ℓ := by
    have hsub := canonical_and_noncanonical_ell_subgroups_of_eq v (valCurveOfLocal v hv W₀)
      (isOrdinary_valCurveOfLocal_reduction v hv W₀ hord₀) (valCurveOfLocal_baseChange v hv W₀)
    let e1 : {x : K₃ // ℓ • x.1 = 0} ≃
        (AddSubgroup.torsionBy W.Point (ℓ : ℤ) ⊓ redW.ker : AddSubgroup W.Point) :=
      { toFun := fun x ↦ ⟨x.1.1, ⟨AddSubgroup.torsionBy.nsmul_iff.mpr x.2, x.1.2.2⟩⟩
        invFun := fun y ↦ ⟨⟨y.1, ⟨AddSubgroup.torsionBy.nsmul_iff.mpr <| by
            rw [show ℓ ^ 3 = ℓ ^ 2 * ℓ by ring, mul_smul,
              AddSubgroup.torsionBy.nsmul_iff.mp y.2.1, smul_zero], y.2.2⟩⟩,
          AddSubgroup.torsionBy.nsmul_iff.mp y.2.1⟩
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
    rw [Nat.card_congr e1, hsub.2.1]
  obtain ⟨e₁, he₁K₃, he₁_ord⟩ := exists_addOrderOf_eq_cube hℓ.out hcardK₃
    (fun x hx ↦ AddSubgroup.torsionBy.nsmul_iff.mp hx.1) hcardK₃_1
  have hcardT₃k_1 : Nat.card {x : T₃k // ℓ • x.1 = 0} = ℓ := by
    let e1 : {x : T₃k // ℓ • x.1 = 0} ≃ AddSubgroup.torsionBy W_k.toAffine.Point (ℓ : ℤ) :=
      { toFun := fun x ↦ ⟨x.1.1, AddSubgroup.torsionBy.nsmul_iff.mpr x.2⟩
        invFun := fun y ↦ ⟨⟨y.1, AddSubgroup.torsionBy.nsmul_iff.mpr <| by
            rw [show ℓ ^ 3 = ℓ ^ 2 * ℓ by ring, mul_smul,
              AddSubgroup.torsionBy.nsmul_iff.mp y.2, smul_zero]⟩,
          AddSubgroup.torsionBy.nsmul_iff.mp y.2⟩
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
    rw [Nat.card_congr e1, hcardT₁k]
  obtain ⟨q₂, hq₂T₃k, hq₂_ord⟩ := exists_addOrderOf_eq_cube hℓ.out hcardT₃k
    (fun x hx ↦ AddSubgroup.torsionBy.nsmul_iff.mp hx) hcardT₃k_1
  obtain ⟨⟨e₂, he₂T₃⟩, he₂_red⟩ := hf₃_surj ⟨q₂, hq₂T₃k⟩
  have he₂_red' : redW e₂ = q₂ := congrArg (fun a : T₃k ↦ a.1) he₂_red
  have hK₃_gen : ∀ x ∈ K₃, ∃ c : ℤ, x = c • e₁ := fun _ hx ↦
    exists_zsmul_of_natCard_eq_addOrderOf he₁K₃ (hcardK₃.trans he₁_ord.symm) hx
  have hT₃k_gen : ∀ q ∈ T₃k, ∃ c : ℤ, q = c • q₂ := fun _ hq ↦
    exists_zsmul_of_natCard_eq_addOrderOf hq₂T₃k (hcardT₃k.trans hq₂_ord.symm) hq
  let e₁T : Submodule.torsionBy ℤ W.Point ((ℓ ^ 3 : ℕ) : ℤ) := ⟨e₁, he₁K₃.1⟩
  let e₂T : Submodule.torsionBy ℤ W.Point ((ℓ ^ 3 : ℕ) : ℤ) := ⟨e₂, he₂T₃⟩
  have hT₃_span : ∀ P : Submodule.torsionBy ℤ W.Point ((ℓ ^ 3 : ℕ) : ℤ),
      ∃ c₁ c₂ : ℤ, P = c₁ • e₁T + c₂ • e₂T := fun P ↦ by
    obtain ⟨c₂, hc₂⟩ := hT₃k_gen (redW P.1) (AddSubgroup.torsionBy.nsmul_iff.mpr <| by
      rw [← map_nsmul, ← natCast_zsmul, (Submodule.mem_torsionBy_iff _ _).mp P.2, map_zero])
    obtain ⟨c₁, hc₁⟩ := hK₃_gen (P.1 - c₂ • e₂) ⟨T₃.sub_mem P.2 (T₃.zsmul_mem he₂T₃ c₂),
      AddMonoidHom.mem_ker.mpr (by rw [map_sub, map_zsmul, he₂_red', hc₂, sub_self])⟩
    exact ⟨c₁, c₂, Subtype.ext (by change P.1 = c₁ • e₁ + c₂ • e₂; rw [← hc₁, sub_add_cancel])⟩
  let w_add := TauCeti.Isogeny.weilPairing (W₀⁄K) (ℓ ^ 3) hℓ3_K e₁T e₂T
  let w : K := ((w_add.toMul : Kˣ) : K)
  have hw_prim : IsPrimitiveRoot w (ℓ ^ 3) := by
    obtain ⟨S, T, hST⟩ := TauCeti.Isogeny.exists_isPrimitiveRoot_weilPairing (W₀⁄K) (ℓ ^ 3) hℓ3_K
    obtain ⟨c₁, c₂, rfl⟩ := hT₃_span S; obtain ⟨d₁, d₂, rfl⟩ := hT₃_span T
    have hbil : TauCeti.Isogeny.weilPairing (W₀⁄K) (ℓ ^ 3) hℓ3_K
        (c₁ • e₁T + c₂ • e₂T) (d₁ • e₁T + d₂ • e₂T) = (c₁ * d₂ - c₂ * d₁) • w_add := by
      simp only [map_add, AddMonoidHom.add_apply, map_zsmul, AddMonoidHom.smul_apply,
        TauCeti.Isogeny.weilPairing_self, smul_zero, add_zero, zero_add]
      rw [(TauCeti.Isogeny.neg_weilPairing (W₀⁄K) (ℓ ^ 3) hℓ3_K e₁T e₂T).symm, smul_neg,
        smul_neg, smul_smul, smul_smul, sub_smul, mul_comm d₁ c₂, mul_comm d₂ c₁]; abel
    refine ⟨(by have hmem := w_add.toMul.2; rw [mem_rootsOfUnity] at hmem
                simpa [w, Units.val_pow_eq_pow_val] using congrArg (fun u : Kˣ ↦ (u : K)) hmem),
      fun k hk ↦ hST.dvd_of_pow_eq_one k <| by
        have hST_val : (((TauCeti.Isogeny.weilPairing (W₀⁄K) (ℓ ^ 3) hℓ3_K
            (c₁ • e₁T + c₂ • e₂T) (d₁ • e₁T + d₂ • e₂T)).toMul : Kˣ) : K) =
            w ^ (c₁ * d₂ - c₂ * d₁) := by rw [hbil, toMul_zsmul]; simp [w]
        rw [hST_val, ← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hk, one_zpow]⟩
  have hwℓ_prim : IsPrimitiveRoot (w ^ ℓ) (ℓ ^ 2) :=
    ⟨by rw [← pow_mul, show ℓ * ℓ ^ 2 = ℓ ^ 3 by ring, hw_prim.pow_eq_one], fun k hk ↦
      Nat.dvd_of_mul_dvd_mul_left hℓ.out.pos <| by
        rw [show ℓ * ℓ ^ 2 = ℓ ^ 3 by ring]
        exact hw_prim.dvd_of_pow_eq_one (ℓ * k) (by rw [pow_mul, hk])⟩
  obtain ⟨σ, hσ_in, hσ_ne⟩ := exists_mem_inertiaSubgroup_ne_self_of_isPrimitiveRoot_sq
    hℓ_unram hwℓ_prim
  have hred_W₀ := reductionHom_pointGaloisAction_props v hv W₀
  have hred_W'₀ := reductionHom_pointGaloisAction_props v hv W'₀
  obtain ⟨a, ha⟩ := hK₃_gen (Multiplicative.toAdd (W₀.pointGaloisAction σ) e₁)
    ⟨AddSubgroup.torsionBy.nsmul_iff.mpr (by
      rw [← map_nsmul, AddSubgroup.torsionBy.nsmul_iff.mp he₁K₃.1, map_zero]),
    AddMonoidHom.mem_ker.mpr (by rw [hred_W₀.2 σ hσ_in e₁]; exact AddMonoidHom.mem_ker.mp he₁K₃.2)⟩
  obtain ⟨b, hb⟩ := hK₃_gen (Multiplicative.toAdd (W₀.pointGaloisAction σ) e₂ - e₂)
    ⟨T₃.sub_mem (AddSubgroup.torsionBy.nsmul_iff.mpr (by
      rw [← map_nsmul, AddSubgroup.torsionBy.nsmul_iff.mp he₂T₃, map_zero])) he₂T₃,
    AddMonoidHom.mem_ker.mpr (by rw [map_sub, hred_W₀.2 σ hσ_in e₂, sub_self])⟩
  have hσe₂ : Multiplicative.toAdd (W₀.pointGaloisAction σ) e₂ = e₂ + b • e₁ := by
    rw [← hb, add_sub_cancel]
  have hσw : σ w = w ^ a := by
    have hgal := WeierstrassCurve.weilPairing_torsionGaloisAction W₀ (ℓ ^ 3) hℓ3_K σ e₁T e₂T
    rw [show Multiplicative.toAdd (W₀.torsionGaloisAction (ℓ ^ 3 : ℕ) σ) e₁T = a • e₁T from
        Subtype.ext ((W₀.torsionGaloisAction_apply_coe (ℓ ^ 3 : ℕ) σ e₁T).trans ha),
      show Multiplicative.toAdd (W₀.torsionGaloisAction (ℓ ^ 3 : ℕ) σ) e₂T = e₂T + b • e₁T from
        Subtype.ext ((W₀.torsionGaloisAction_apply_coe (ℓ ^ 3 : ℕ) σ e₂T).trans hσe₂),
      map_add, map_zsmul, AddMonoidHom.smul_apply, map_zsmul,
      AddMonoidHom.smul_apply, TauCeti.Isogeny.weilPairing_self, smul_zero, smul_zero,
      add_zero] at hgal
    simpa [w, w_add, toMul_zsmul] using
      (congrArg (fun u : Additive (rootsOfUnity (ℓ ^ 3) K) ↦ ((u.toMul : Kˣ) : K)) hgal).symm
  have hndvd : ¬ ((ℓ ^ 2 : ℤ) ∣ a - 1) := by
    rintro ⟨q, hq⟩; apply hσ_ne
    rw [map_pow, hσw, ← zpow_natCast, ← zpow_mul, show a = 1 + (ℓ ^ 2 : ℤ) * q by linarith,
      show (1 + (ℓ ^ 2 : ℤ) * q) * (ℓ : ℤ) = (ℓ : ℤ) + ((ℓ ^ 3 : ℕ) : ℤ) * q by push_cast; ring,
      zpow_add₀ (hw_prim.ne_zero (pow_ne_zero 3 hℓ0)), zpow_mul, zpow_natCast, zpow_natCast,
      hw_prim.pow_eq_one, one_zpow, mul_one]
  let φ : TauCeti.Isogeny W W' := φ₀.map (algebraMap K_loc K)
  let x : W'.Point := φ.toPointHom e₁
  have hφ_σ : Multiplicative.toAdd (W'₀.pointGaloisAction σ) x = a • x := by
    dsimp only [x]
    rw [W'₀.pointGaloisAction_apply, ← TauCeti.Isogeny.Hom.pointMap_ofIsogeny_eq_toPointHom]
    change WeierstrassCurve.Affine.Point.map σ.toAlgHom
        ((TauCeti.Isogeny.Hom.ofIsogeny (φ₀.map (algebraMap K_loc K))).pointMap e₁) =
      a • (TauCeti.Isogeny.Hom.ofIsogeny (φ₀.map (algebraMap K_loc K))).pointMap e₁
    rw [← TauCeti.Isogeny.Hom.ofIsogeny_map,
      ← TauCeti.Isogeny.Hom.pointMap_map_algebraMap_map (TauCeti.Isogeny.Hom.ofIsogeny φ₀)
        σ.toAlgHom e₁, ← W₀.pointGaloisAction_apply, ha, TauCeti.Isogeny.Hom.ofIsogeny_map]
    exact (TauCeti.Isogeny.Hom.pointMap_ofIsogeny_eq_toPointHom φ (a • e₁)).trans <|
      (map_zsmul φ.toPointHom a e₁).trans <|
        congrArg (a • ·) (TauCeti.Isogeny.Hom.pointMap_ofIsogeny_eq_toPointHom φ e₁).symm
  have hφ_dual_x : φ.dual.toPointHom x = ℓ • e₁ := by
    dsimp only [x]
    rw [← TauCeti.Isogeny.Hom.pointMap_ofIsogeny_eq_toPointHom,
      ← TauCeti.Isogeny.Hom.pointMap_ofIsogeny_eq_toPointHom,
      TauCeti.Isogeny.pointMap_dual_pointMap,
      show φ.degree = ℓ from (TauCeti.Isogeny.degree_map φ₀ _).trans hdeg]
  have hℓ2x : ℓ ^ 2 • x = 0 := by
    dsimp only [x]; rw [← map_nsmul]
    exact (hker_φ (ℓ ^ 2 • e₁)).mpr ⟨by
        rw [smul_smul, show ℓ * ℓ ^ 2 = ℓ ^ 3 by ring]
        exact AddSubgroup.torsionBy.nsmul_iff.mp he₁K₃.1,
      by rw [map_nsmul, AddMonoidHom.mem_ker.mp he₁K₃.2, nsmul_zero]⟩
  have hred_z : redW' ((a - 1) • x) = 0 := by
    rw [sub_zsmul, one_zsmul, ← hφ_σ, ← sub_eq_add_neg, map_sub, hred_W'₀.2 σ hσ_in x, sub_self]
  by_cases hℓa : (ℓ : ℤ) ∣ a - 1
  · refine ⟨(a - 1) • x, ?_, hred_z, fun h0 ↦ ?_⟩
    · rcases hℓa with ⟨q, hq⟩
      rw [← natCast_zsmul, smul_smul, hq, show (ℓ : ℤ) * ((ℓ : ℤ) * q) = q * ((ℓ ^ 2 : ℕ) : ℤ) by
          push_cast; ring, mul_zsmul, natCast_zsmul, hℓ2x, zsmul_zero]
    · change φ.dual.toPointHom ((a - 1) • x) = 0 at h0
      rw [map_zsmul, hφ_dual_x, ← natCast_zsmul, smul_smul] at h0
      rcases addOrderOf_dvd_iff_zsmul_eq_zero.mpr h0 |> (he₁_ord ▸ ·) with ⟨q, hq⟩
      refine hndvd ⟨q, mul_right_cancel₀ (by exact_mod_cast hℓ0 : (ℓ : ℤ) ≠ 0) ?_⟩
      calc (a - 1) * (ℓ : ℤ) = ((ℓ ^ 3 : ℕ) : ℤ) * q := hq
        _ = (ℓ ^ 2 : ℤ) * q * (ℓ : ℤ) := by push_cast; ring
  · refine ⟨ℓ • ((a - 1) • x), ?_, by rw [map_nsmul, hred_z, nsmul_zero], fun h0 ↦ ?_⟩
    · rw [← natCast_zsmul, ← natCast_zsmul, smul_smul, smul_smul,
        show (ℓ : ℤ) * (ℓ : ℤ) * (a - 1) = (a - 1) * ((ℓ ^ 2 : ℕ) : ℤ) by push_cast; ring,
        mul_zsmul, natCast_zsmul, hℓ2x, zsmul_zero]
    · change φ.dual.toPointHom (ℓ • ((a - 1) • x)) = 0 at h0
      rw [map_nsmul, map_zsmul, hφ_dual_x, ← natCast_zsmul, ← natCast_zsmul, smul_smul,
        smul_smul] at h0
      rcases addOrderOf_dvd_iff_zsmul_eq_zero.mpr h0 |> (he₁_ord ▸ ·) with ⟨q, hq⟩
      refine hℓa ⟨q, mul_right_cancel₀ (pow_ne_zero 2 (by exact_mod_cast hℓ0 : (ℓ : ℤ) ≠ 0)) ?_⟩
      calc (a - 1) * (ℓ : ℤ) ^ 2 = (ℓ : ℤ) * (a - 1) * (ℓ : ℤ) := by ring
        _ = ((ℓ ^ 3 : ℕ) : ℤ) * q := hq
        _ = (ℓ : ℤ) * q * (ℓ : ℤ) ^ 2 := by push_cast; ring

end CanonicalDescentAndDual

/-! ### 4. Canonical Quotient Tate Normal Form Reduction and the `ℓ + 1` Reduction Summary -/

section CanonicalTateNormalForm

private lemma tateNormalFormCoeffs_velu_eq_of_variableChange
    {K : Type*} [Field K] [CharZero K] [DecidableEq K] [IsSepClosed K]
    {W₁ W₂ : WeierstrassCurve K} [W₁.IsElliptic] [W₂.IsElliptic]
    (Φ : AddSubgroup (W₁.toAffine⁄K).toAffine.Point) [Finite Φ]
    (C : WeierstrassCurve.VariableChange K)
    (hC : C • (W₁.toAffine.veluCurve Φ).toAffine = W₂.toAffine)
    (φ : TauCeti.Isogeny W₁.toAffine W₂.toAffine)
    (hφ : (TauCeti.Isogeny.variableChangeIsogeny C hC).comp (W₁.toAffine.veluIsogeny Φ) = φ)
    (P : W₁.toAffine.Point) :
    (⟨W₁.toAffine.veluCurve Φ, (W₁.toAffine.veluIsogeny Φ).toPointHom P⟩ :
      PointedWeierstrassCurve K).tateNormalFormCoeffs =
    (⟨W₂, φ.toPointHom P⟩ : PointedWeierstrassCurve K).tateNormalFormCoeffs := by
  rw [← PointedWeierstrassCurve.tateNormalFormCoeffs_smul C]; congr 1
  refine PointedWeierstrassCurve.ext_cast hC ?_
  have h1 := congrArg (fun f : TauCeti.Isogeny W₁.toAffine W₂.toAffine ↦
    (TauCeti.Isogeny.Hom.ofIsogeny f).pointMap P) hφ
  have _ : Algebra.IsSeparable
      (TauCeti.Isogeny.variableChangeIsogeny C hC).fieldPullback.fieldRange
      (W₁.toAffine.veluCurve Φ).toAffine.FunctionField :=
    (TauCeti.Isogeny.inseparableDegree_eq_one_iff_isSeparable _).mp <|
      Nat.eq_one_of_mul_eq_one_left <| by
        have hmul :=
          (TauCeti.Isogeny.variableChangeIsogeny C hC).separableDegree_mul_inseparableDegree
        rwa [TauCeti.Isogeny.degree_variableChangeIsogeny] at hmul
  rw [← TauCeti.Isogeny.Hom.ofIsogeny_comp_ofIsogeny, TauCeti.Isogeny.Hom.comp_pointMap,
    TauCeti.Isogeny.Hom.pointMap_ofIsogeny_eq_toPointHom,
    TauCeti.Isogeny.Hom.pointMap_ofIsogeny_eq_toPointHom,
    TauCeti.Isogeny.Hom.pointMap_ofIsogeny_eq_toPointHom,
    variableChangeIsogeny_toPointHom C hC] at h1
  exact h1

variable {K_loc Γ₀ : Type*} [Field K_loc] [ValuativeRel K_loc] [TopologicalSpace K_loc]
  [IsNonarchimedeanLocalField K_loc] [CharZero K_loc] [LinearOrderedCommGroupWithZero Γ₀]
  [DecidableEq (AlgebraicClosure K_loc)]
  (v : Valuation (AlgebraicClosure K_loc) Γ₀)
  [DecidableEq (ResidueField v.valuationSubring)]
  (hv : (v.comap (algebraMap K_loc (AlgebraicClosure K_loc))).IsEquiv
    (ValuativeRel.valuation K_loc))
include hv

/-- **Tate normal form reduction of the canonical `ℓ`-isogeny quotient**: for a curve `W₀` over an
unramified nonarchimedean local field `K_loc` (`Irreducible (ℓ : 𝒪[K_loc])`) with good ordinary
reduction `W_k`, and a point `P ∈ W(K)` with `L • P = 0`, `m * ℓ ≡ 1 [MOD L]`, `2 • P_k ≠ 0`, and
`3 • P_k ≠ 0`, the canonical quotient `(veluCurve W C₀, (veluIsogeny W C₀).toPointHom P)` has
integral Tate normal form `(a₀, b₀) ∈ O_v²` reducing mod `𝔪_v` to **`(a_k ^ ℓ, b_k ^ ℓ)`**, where
`(a_k, b_k) = (W_k, P_k).tateNormalFormCoeffs`. -/
theorem canonical_velu_tateNormalForm_reduction
    {ℓ L m : ℕ} [hℓ : Fact ℓ.Prime] [CharP 𝓀[K_loc] ℓ]
    [CharP (ResidueField v.valuationSubring) ℓ]
    [IsAlgClosed (ResidueField v.valuationSubring)]
    (hℓ_unram : Irreducible (ℓ : 𝒪[K_loc]))
    (hm : m * ℓ ≡ 1 [MOD L])
    (W₀ : WeierstrassCurve K_loc) [W₀.IsElliptic] [IsIntegral 𝒪[K_loc] W₀]
    [(integralModel 𝒪[K_loc] W₀).IsElliptic]
    (hord₀ : ((integralModel 𝒪[K_loc] W₀).map (residue 𝒪[K_loc])).IsOrdinary ℓ)
    (P : (W₀⁄(AlgebraicClosure K_loc)).toAffine.Point)
    (hLP : L • P = 0)
    (h2P :
      let K := AlgebraicClosure K_loc
      have _ := isIntegral_baseChange_valSubring v hv W₀
      have _ := isElliptic_integralModel_valSubring v hv W₀
      2 • WeierstrassCurve.Affine.Point.reductionHom v (W := (W₀⁄K).toAffine) P ≠ 0)
    (h3P :
      let K := AlgebraicClosure K_loc
      have _ := isIntegral_baseChange_valSubring v hv W₀
      have _ := isElliptic_integralModel_valSubring v hv W₀
      3 • WeierstrassCurve.Affine.Point.reductionHom v (W := (W₀⁄K).toAffine) P ≠ 0) :
    let K := AlgebraicClosure K_loc
    have _ := isIntegral_baseChange_valSubring v hv W₀
    have _ := isElliptic_integralModel_valSubring v hv W₀
    let W := (W₀⁄K).toAffine
    let W_k := (integralModel v.valuationSubring W).map (residue v.valuationSubring)
    let P_k := WeierstrassCurve.Affine.Point.reductionHom v (W := W) P
    let C₀ : AddSubgroup (W⁄K).toAffine.Point :=
      (AddSubgroup.torsionBy W.Point (ℓ : ℤ) ⊓
        (WeierstrassCurve.Affine.Point.reductionHom v (W := W)).ker).map
          (WeierstrassCurve.Affine.Point.equivBaseChangeSelf W).toAddMonoidHom
    have _ : Finite C₀ := finite_canonicalSubgroup v hv W₀
    ∃ (aO bO : v.valuationSubring),
      ((aO : K), (bO : K)) =
        (⟨W.veluCurve C₀, (W.veluIsogeny C₀).toPointHom P⟩ :
          PointedWeierstrassCurve K).tateNormalFormCoeffs ∧
      (residue v.valuationSubring aO, residue v.valuationSubring bO) =
        ((⟨W_k, P_k⟩ : PointedWeierstrassCurve
            (ResidueField v.valuationSubring)).tateNormalFormCoeffs.1 ^ ℓ,
          (⟨W_k, P_k⟩ : PointedWeierstrassCurve
            (ResidueField v.valuationSubring)).tateNormalFormCoeffs.2 ^ ℓ) := by
  classical
  intro K _ _ W W_k P_k C₀ _
  let O := v.valuationSubring
  obtain ⟨W'₀, _, _, _, φ₀, C_vc, hC_vc, hord'₀, hdeg_φ₀, hφ₀_map⟩ :=
    canonical_subgroup_velu_descent_good_ordinary v hv W₀ hord₀
  have _ := isIntegral_baseChange_valSubring v hv W'₀
  have _ := isElliptic_integralModel_valSubring v hv W'₀
  have _ := isElliptic_valCurveOfLocal v hv W₀
  have _ := isElliptic_valCurveOfLocal v hv W'₀
  let W' := (W'₀⁄K).toAffine
  let φ : TauCeti.Isogeny W W' := φ₀.map (algebraMap K_loc K)
  have hker_φ : ∀ Q : W.Point, φ.toPointHom Q = 0 ↔
      ℓ • Q = 0 ∧ WeierstrassCurve.Affine.Point.reductionHom v (W := W) Q = 0 := fun Q ↦ by
    rw [← TauCeti.Isogeny.mem_ker_iff_toPointHom_eq_zero, show φ =
        (TauCeti.Isogeny.variableChangeIsogeny (C_vc.baseChange K) hC_vc).comp
          (W.veluIsogeny C₀) from hφ₀_map]
    have hCinv : (C_vc.baseChange K)⁻¹ • W' = (W.veluCurve C₀).toAffine := by
      dsimp only [W']; rw [← hC_vc, inv_smul_smul]
    rw [TauCeti.Isogeny.mem_ker_iff_toPointHom_eq_zero,
      ← TauCeti.Isogeny.Hom.pointMap_ofIsogeny_eq_toPointHom,
      ← TauCeti.Isogeny.Hom.ofIsogeny_comp_ofIsogeny, TauCeti.Isogeny.Hom.comp_pointMap]
    have hvc_inj : Function.Injective (TauCeti.Isogeny.Hom.ofIsogeny
        (TauCeti.Isogeny.variableChangeIsogeny (C_vc.baseChange K) hC_vc)).pointMap :=
      fun A B h ↦ by
        have hc := congrArg (TauCeti.Isogeny.Hom.ofIsogeny
          (TauCeti.Isogeny.variableChangeIsogeny (C_vc.baseChange K)⁻¹ hCinv)).pointMap h
        rw [← TauCeti.Isogeny.Hom.comp_pointMap, ← TauCeti.Isogeny.Hom.comp_pointMap,
          TauCeti.Isogeny.Hom.ofIsogeny_comp_ofIsogeny,
          TauCeti.Isogeny.variableChangeIsogeny_inv_comp _ hC_vc hCinv,
          ← TauCeti.Isogeny.Hom.id_def, TauCeti.Isogeny.Hom.id_pointMap,
          TauCeti.Isogeny.Hom.id_pointMap] at hc
        exact hc
    rw [← TauCeti.Isogeny.Hom.pointMap_zero (TauCeti.Isogeny.Hom.ofIsogeny
        (TauCeti.Isogeny.variableChangeIsogeny (C_vc.baseChange K) hC_vc)),
      hvc_inj.eq_iff, TauCeti.Isogeny.Hom.pointMap_ofIsogeny_eq_toPointHom,
      ← TauCeti.Isogeny.mem_ker_iff_toPointHom_eq_zero, WeierstrassCurve.Affine.ker_veluIsogeny]
    exact ⟨fun ⟨R, ⟨hRℓ, hRker⟩, hRQ⟩ ↦ by
      have h := (WeierstrassCurve.Affine.Point.equivBaseChangeSelf W).injective hRQ; subst h
      exact ⟨AddSubgroup.torsionBy.nsmul_iff.mp hRℓ, AddMonoidHom.mem_ker.mp hRker⟩,
      fun ⟨hQℓ, hQred⟩ ↦ ⟨Q, ⟨AddSubgroup.torsionBy.nsmul_iff.mpr hQℓ,
        AddMonoidHom.mem_ker.mpr hQred⟩, rfl⟩⟩
  obtain ⟨y, hyℓ, hyred, hy_dual⟩ := dual_ker_ne_canonical_subgroup v hv hℓ_unram W₀ W'₀ hord₀
    φ₀ hdeg_φ₀ hker_φ
  have hW'_O_ord := isOrdinary_valCurveOfLocal_reduction v hv W'₀ hord'₀
  have hsub' := canonical_and_noncanonical_ell_subgroups_of_eq v (valCurveOfLocal v hv W'₀)
    hW'_O_ord (valCurveOfLocal_baseChange v hv W'₀)
  let D_dual : AddSubgroup W'.Point :=
    φ.dual.ker.comap (WeierstrassCurve.Affine.Point.equivBaseChangeSelf W').toAddMonoidHom
  have hD_le : D_dual ≤ AddSubgroup.torsionBy W'.Point (ℓ : ℤ) := fun Q hQ ↦ by
    rw [AddSubgroup.torsionBy.nsmul_iff]
    have hQ0 : φ.dual.toPointHom Q = 0 :=
      (TauCeti.Isogeny.mem_ker_iff_toPointHom_eq_zero φ.dual Q).mp hQ
    have hcomp := TauCeti.Isogeny.pointMap_pointMap_dual φ Q
    rw [show φ.degree = ℓ from (TauCeti.Isogeny.degree_map φ₀ _).trans hdeg_φ₀] at hcomp
    rw [← hcomp, TauCeti.Isogeny.Hom.pointMap_ofIsogeny_eq_toPointHom,
      TauCeti.Isogeny.Hom.pointMap_ofIsogeny_eq_toPointHom, hQ0, map_zero]
  have hD_card : Nat.card D_dual = ℓ := by
    let eD : D_dual ≃ φ.dual.ker :=
      { toFun := fun x ↦ ⟨WeierstrassCurve.Affine.Point.equivBaseChangeSelf W' x.1, x.2⟩
        invFun := fun y ↦ ⟨(WeierstrassCurve.Affine.Point.equivBaseChangeSelf W').symm y.1, (by
          change WeierstrassCurve.Affine.Point.equivBaseChangeSelf W'
            ((WeierstrassCurve.Affine.Point.equivBaseChangeSelf W').symm y.1) ∈ φ.dual.ker
          rw [AddEquiv.apply_symm_apply]; exact y.2)⟩
        left_inv := fun x ↦ Subtype.ext ((WeierstrassCurve.Affine.Point.equivBaseChangeSelf
          W').symm_apply_apply x.1)
        right_inv := fun y ↦ Subtype.ext ((WeierstrassCurve.Affine.Point.equivBaseChangeSelf
          W').apply_symm_apply y.1) }
    rw [Nat.card_congr eD, φ.dual.card_ker_eq_degree, TauCeti.Isogeny.degree_dual,
      show φ.degree = ℓ from (TauCeti.Isogeny.degree_map φ₀ _).trans hdeg_φ₀]
  have hD_ne : D_dual ≠ AddSubgroup.torsionBy W'.Point (ℓ : ℤ) ⊓
      (WeierstrassCurve.Affine.Point.reductionHom v (W := W')).ker := fun heq ↦ by
    have hymem : y ∈ D_dual := heq.symm ▸
      ⟨AddSubgroup.torsionBy.nsmul_iff.mpr hyℓ, AddMonoidHom.mem_ker.mpr hyred⟩
    exact hy_dual ((TauCeti.Isogeny.mem_ker_iff_toPointHom_eq_zero φ.dual y).mp hymem)
  have hD_bij := hsub'.2.2.1 D_dual hD_le hD_card hD_ne
  have hℓmP : ℓ • (m • P) = P := by
    rw [smul_smul, mul_comm ℓ m]
    rcases Int.ModEq.dvd (Int.natCast_modEq_iff.mpr hm.symm) with ⟨q, hq⟩
    push_cast at hq
    have heq : ((m * ℓ : ℕ) : ℤ) = 1 + (L : ℤ) * q := by push_cast; linarith
    rw [← natCast_zsmul, heq, add_zsmul, one_zsmul, mul_comm, mul_zsmul, natCast_zsmul, hLP,
      zsmul_zero, add_zero]
  let Q : W'.Point := φ.toPointHom (m • P)
  have hℓQ : ℓ • Q = φ.toPointHom P := by dsimp only [Q]; rw [← map_nsmul, hℓmP]
  have hdualQ : φ.dual.toPointHom Q = P := by
    dsimp only [Q]
    rw [← TauCeti.Isogeny.Hom.pointMap_ofIsogeny_eq_toPointHom,
      ← TauCeti.Isogeny.Hom.pointMap_ofIsogeny_eq_toPointHom,
      TauCeti.Isogeny.pointMap_dual_pointMap,
      show φ.degree = ℓ from (TauCeti.Isogeny.degree_map φ₀ _).trans hdeg_φ₀, hℓmP]
  obtain ⟨C_dual, ⟨hC_dual, hC_dual_comp⟩, -⟩ :=
    WeierstrassCurve.Affine.existsUnique_variableChangeIsogeny_comp_veluIsogeny_eq_of_isSeparable
      φ.dual
  have hdual_tate :
      (⟨W'.veluCurve φ.dual.ker, (W'.veluIsogeny φ.dual.ker).toPointHom Q⟩ :
        PointedWeierstrassCurve K).tateNormalFormCoeffs =
      (⟨W₀⁄K, P⟩ : PointedWeierstrassCurve K).tateNormalFormCoeffs := by
    rw [← hdualQ]
    exact tateNormalFormCoeffs_velu_eq_of_variableChange φ.dual.ker C_dual hC_dual φ.dual
      hC_dual_comp Q
  have hφP_tate :
      (⟨W.veluCurve C₀, (W.veluIsogeny C₀).toPointHom P⟩ :
        PointedWeierstrassCurve K).tateNormalFormCoeffs =
      (⟨W'₀⁄K, φ.toPointHom P⟩ : PointedWeierstrassCurve K).tateNormalFormCoeffs :=
    tateNormalFormCoeffs_velu_eq_of_variableChange C₀ (C_vc.baseChange K) hC_vc φ hφ₀_map.symm P
  have hL_ne : (L : ResidueField O) ≠ 0 := fun hL0 ↦ by
    have hdvd : ℓ ∣ L := (CharP.cast_eq_zero_iff (ResidueField O) ℓ L).mp hL0
    have h01 : 0 ≡ 1 [MOD ℓ] :=
      (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_left ℓ m)).symm.trans (hm.of_dvd hdvd)
    exact hℓ.out.ne_one (Nat.dvd_one.mp (Nat.modEq_zero_iff_dvd.mp h01.symm))
  have hk_φP_ne : ∀ (k : ℕ), k • P_k ≠ 0 →
      k • (ℓ • WeierstrassCurve.Affine.Point.reductionHom v (W := W') Q) ≠ 0 := fun k hkP h0 ↦ by
    have hred_eq : WeierstrassCurve.Affine.Point.reductionHom v (W := W') (k • φ.toPointHom P) =
        0 := by rw [map_nsmul, ← hℓQ, map_nsmul]; exact h0
    have hL_k : L • (k • φ.toPointHom P) = 0 := by
      rw [smul_comm, ← map_nsmul, hLP, map_zero, smul_zero]
    have hk_eq0 : k • φ.toPointHom P = 0 :=
      reductionHom_torsionBy_injective_of_ne_zero v (valCurveOfLocal v hv W'₀)
        (valCurveOfLocal_baseChange v hv W'₀) hL_ne hL_k hred_eq
    have hkℓP : k • (ℓ • P) = 0 := by
      have h1 := congrArg φ.dual.toPointHom hk_eq0
      rw [map_nsmul, map_zero, ← TauCeti.Isogeny.Hom.pointMap_ofIsogeny_eq_toPointHom,
        ← TauCeti.Isogeny.Hom.pointMap_ofIsogeny_eq_toPointHom,
        TauCeti.Isogeny.pointMap_dual_pointMap,
        show φ.degree = ℓ from (TauCeti.Isogeny.degree_map φ₀ _).trans hdeg_φ₀] at h1
      exact h1
    have hkP_zero : k • P = 0 := by
      have h1 := congrArg (fun R : W.Point ↦ m • R) hkℓP
      rw [smul_comm m k, smul_comm m ℓ, hℓmP, nsmul_zero] at h1; exact h1
    exact hkP (by rw [← map_nsmul, hkP_zero, map_zero])
  obtain ⟨a₁O, b₁O, h1K, h1π⟩ := noncanonical_velu_tateNormalForm_reduction_of_eq v
    (valCurveOfLocal v hv W'₀) hW'_O_ord (valCurveOfLocal_baseChange v hv W'₀)
    φ.dual.ker hD_bij Q (hk_φP_ne 2 h2P) (hk_φP_ne 3 h3P)
  obtain ⟨aPO, bPO, hPK, hPπ⟩ := tateNormalForm_integral_reduction v (valCurveOfLocal v hv W₀)
    (valCurveOfLocal_baseChange v hv W₀) P h2P
  have ha₁_eq : a₁O = aPO := Subtype.ext <|
    (congrArg Prod.fst (h1K.trans hdual_tate)).trans (congrArg Prod.fst hPK).symm
  have hb₁_eq : b₁O = bPO := Subtype.ext <|
    (congrArg Prod.snd (h1K.trans hdual_tate)).trans (congrArg Prod.snd hPK).symm
  have h2φP_k :
      2 • WeierstrassCurve.Affine.Point.reductionHom v (W := W') (φ.toPointHom P) ≠ 0 := by
    rw [← hℓQ, map_nsmul]; exact hk_φP_ne 2 h2P
  obtain ⟨aO, bO, hφK, hφπ⟩ := tateNormalForm_integral_reduction v (valCurveOfLocal v hv W'₀)
    (valCurveOfLocal_baseChange v hv W'₀) (φ.toPointHom P) h2φP_k
  refine ⟨aO, bO, hφK.trans hφP_tate.symm, ?_⟩
  rw [hφπ, ← hℓQ, map_nsmul, ← h1π, ha₁_eq, hb₁_eq, ← congrArg Prod.fst hPπ,
    ← congrArg Prod.snd hPπ]

/-- **Complete `ℓ + 1` ordinary `ℓ`-isogeny reduction theorem (Picard Hecke orientation)**:
for an ordinary elliptic curve `W₀` over an unramified nonarchimedean local field `K_loc`
(`Irreducible (ℓ : 𝒪[K_loc])`), a level-`L` torsion point `P ∈ W(K)` with `L • P = 0`,
`m * ℓ ≡ 1 [MOD L]`, and `2 • P_k ≠ 0`, `3 • P_k ≠ 0`, among the `ℓ + 1` order-`ℓ` subgroups
`C ≤ W[ℓ]`:
- For the unique canonical subgroup `C₀ = ker(red|_{W[ℓ]})`, the `ℓ⁻¹`-twisted Vélu quotient
  `(veluCurve W C₀, veluIsogeny W C₀ (m • P))` has integral Tate normal form reducing to
  `(a_D ^ ℓ, b_D ^ ℓ)` where `(a_D, b_D) = (W_k, m • P_k).tateNormalFormCoeffs`.
- For each of the `ℓ` non-canonical subgroups `C ≠ C₀`, the `ℓ⁻¹`-twisted Vélu quotient
  `(veluCurve W C, veluIsogeny W C (m • P))` has integral Tate normal form reducing to
  `(a_V, b_V)` satisfying `(a_V ^ ℓ, b_V ^ ℓ) = (W_k, P_k).tateNormalFormCoeffs`. -/
theorem ordinary_ell_isogeny_reduction_summary
    {ℓ L m : ℕ} [hℓ : Fact ℓ.Prime] [CharP 𝓀[K_loc] ℓ]
    [CharP (ResidueField v.valuationSubring) ℓ]
    [IsAlgClosed (ResidueField v.valuationSubring)]
    (hℓ_unram : Irreducible (ℓ : 𝒪[K_loc]))
    (hm : m * ℓ ≡ 1 [MOD L])
    (W₀ : WeierstrassCurve K_loc) [W₀.IsElliptic] [IsIntegral 𝒪[K_loc] W₀]
    [(integralModel 𝒪[K_loc] W₀).IsElliptic]
    (hord₀ : ((integralModel 𝒪[K_loc] W₀).map (residue 𝒪[K_loc])).IsOrdinary ℓ)
    (P : (W₀⁄(AlgebraicClosure K_loc)).toAffine.Point)
    (hLP : L • P = 0)
    (h2P :
      let K := AlgebraicClosure K_loc
      have _ := isIntegral_baseChange_valSubring v hv W₀
      have _ := isElliptic_integralModel_valSubring v hv W₀
      2 • WeierstrassCurve.Affine.Point.reductionHom v (W := (W₀⁄K).toAffine) P ≠ 0)
    (h3P :
      let K := AlgebraicClosure K_loc
      have _ := isIntegral_baseChange_valSubring v hv W₀
      have _ := isElliptic_integralModel_valSubring v hv W₀
      3 • WeierstrassCurve.Affine.Point.reductionHom v (W := (W₀⁄K).toAffine) P ≠ 0) :
    let K := AlgebraicClosure K_loc
    have _ := isIntegral_baseChange_valSubring v hv W₀
    have _ := isElliptic_integralModel_valSubring v hv W₀
    let W := (W₀⁄K).toAffine
    let W_k := (integralModel v.valuationSubring W).map (residue v.valuationSubring)
    let P_k := WeierstrassCurve.Affine.Point.reductionHom v (W := W) P
    let T := AddSubgroup.torsionBy W.Point (ℓ : ℤ)
    let C₀_pt : AddSubgroup W.Point :=
      T ⊓ (WeierstrassCurve.Affine.Point.reductionHom v (W := W)).ker
    Nat.card {C : AddSubgroup W.Point // C ≤ T ∧ Nat.card C = ℓ} = ℓ + 1 ∧
    Nat.card C₀_pt = ℓ ∧
    (∀ C : AddSubgroup W.Point, C ≤ T → ∀ (hCcard : Nat.card C = ℓ),
      let C_bc : AddSubgroup (W⁄K).toAffine.Point :=
        C.map (WeierstrassCurve.Affine.Point.equivBaseChangeSelf W).toAddMonoidHom
      have _ : Finite C_bc := by
        have hfin : Finite C := Nat.finite_of_card_ne_zero (hCcard ▸ hℓ.out.ne_zero)
        exact Finite.of_surjective (fun x : C ↦ (⟨_, ⟨x.1, x.2, rfl⟩⟩ : C_bc))
          fun y ↦ by rcases y.2 with ⟨x, hx, hxy⟩; exact ⟨⟨x, hx⟩, Subtype.ext hxy⟩
      (C = C₀_pt →
        ∃ (aO bO : v.valuationSubring),
          ((aO : K), (bO : K)) =
            (⟨W.veluCurve C_bc, (W.veluIsogeny C_bc).toPointHom (m • P)⟩ :
              PointedWeierstrassCurve K).tateNormalFormCoeffs ∧
          (residue v.valuationSubring aO, residue v.valuationSubring bO) =
            ((⟨W_k, m • P_k⟩ : PointedWeierstrassCurve
                (ResidueField v.valuationSubring)).tateNormalFormCoeffs.1 ^ ℓ,
              (⟨W_k, m • P_k⟩ : PointedWeierstrassCurve
                (ResidueField v.valuationSubring)).tateNormalFormCoeffs.2 ^ ℓ)) ∧
      (C ≠ C₀_pt →
        ∃ (aO bO : v.valuationSubring),
          ((aO : K), (bO : K)) =
            (⟨W.veluCurve C_bc, (W.veluIsogeny C_bc).toPointHom (m • P)⟩ :
              PointedWeierstrassCurve K).tateNormalFormCoeffs ∧
          (residue v.valuationSubring aO ^ ℓ, residue v.valuationSubring bO ^ ℓ) =
            (⟨W_k, P_k⟩ : PointedWeierstrassCurve
              (ResidueField v.valuationSubring)).tateNormalFormCoeffs)) := by
  classical
  intro K _ _ W W_k P_k T C₀_pt
  have _ := isElliptic_valCurveOfLocal v hv W₀
  have hW_O_ord := isOrdinary_valCurveOfLocal_reduction v hv W₀ hord₀
  have hsub := canonical_and_noncanonical_ell_subgroups_of_eq v (valCurveOfLocal v hv W₀)
    hW_O_ord (valCurveOfLocal_baseChange v hv W₀)
  refine ⟨hsub.2.2.2, hsub.2.1, fun C hCT hCcard ↦ ⟨?_, ?_⟩⟩
  · intro hCeq; subst hCeq
    have hLmP : L • (m • P) = 0 := by rw [smul_comm, hLP, nsmul_zero]
    have hℓmP_k : ℓ • (m • P_k) = P_k := by
      rw [smul_smul, mul_comm ℓ m]
      rcases Int.ModEq.dvd (Int.natCast_modEq_iff.mpr hm.symm) with ⟨q, hq⟩; push_cast at hq
      have hLP_k : L • P_k = 0 := by dsimp only [P_k]; rw [← map_nsmul, hLP, map_zero]
      rw [← natCast_zsmul, show ((m * ℓ : ℕ) : ℤ) = 1 + (L : ℤ) * q by push_cast; linarith,
        add_zsmul, one_zsmul, mul_comm, mul_zsmul, natCast_zsmul, hLP_k, zsmul_zero, add_zero]
    have hkmP : ∀ k : ℕ, k • P_k ≠ 0 →
        k • WeierstrassCurve.Affine.Point.reductionHom v (W := W) (m • P) ≠ 0 := fun k hk h0 ↦
      hk (by rw [map_nsmul] at h0
             have h1 := congrArg (fun R : W_k.toAffine.Point ↦ ℓ • R) h0
             rwa [smul_comm ℓ k, hℓmP_k, nsmul_zero] at h1)
    simpa only [map_nsmul] using canonical_velu_tateNormalForm_reduction v hv hℓ_unram hm W₀ hord₀
      (m • P) hLmP (hkmP 2 h2P) (hkmP 3 h3P)
  · intro hCne
    let C_bc := C.map (WeierstrassCurve.Affine.Point.equivBaseChangeSelf W).toAddMonoidHom
    have _ : Finite C_bc :=
      have _ : Finite C := Nat.finite_of_card_ne_zero (hCcard ▸ hℓ.out.ne_zero)
      Finite.of_surjective (fun x : C ↦ (⟨_, ⟨x.1, x.2, rfl⟩⟩ : C_bc))
        fun y ↦ by rcases y.2 with ⟨x, hx, hxy⟩; exact ⟨⟨x, hx⟩, Subtype.ext hxy⟩
    have hC_comap :
        C_bc.comap (WeierstrassCurve.Affine.Point.equivBaseChangeSelf W).toAddMonoidHom = C := by
      ext x; simp [C_bc]
    have hLP_k : L • P_k = 0 := by dsimp only [P_k]; rw [← map_nsmul, hLP, map_zero]
    exact noncanonical_velu_tateNormalForm_reduction_twisted_of_eq v hm (valCurveOfLocal v hv W₀)
      hW_O_ord (valCurveOfLocal_baseChange v hv W₀) C_bc
      (by rw [hC_comap]; exact hsub.2.2.1 C hCT hCcard hCne) P hLP_k h2P h3P

end CanonicalTateNormalForm

end PaperLib.GaloisRepresentation.ModularNewform.CanonicalSubgroupReduction
