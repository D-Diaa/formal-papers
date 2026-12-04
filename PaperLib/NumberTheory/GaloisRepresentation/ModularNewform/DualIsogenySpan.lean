module

public import PaperLib.NumberTheory.GaloisRepresentation.ModularNewform.DualIsogenyLift
public import PaperLib.NumberTheory.GaloisRepresentation.ModularNewform.HeckeCorrRepresentation
public import PaperLib.NumberTheory.GaloisRepresentation.ModularNewform.SimCurveField
public import PaperLib.NumberTheory.GaloisRepresentation.ModularNewform.TateAlgDescent
public import PaperLib.NumberTheory.GaloisRepresentation.ModularNewform.TateFieldPoints
public import PaperLib.NumberTheory.GaloisRepresentation.ModularNewform.VeluQuotientSpan

import all PaperLib.NumberTheory.GaloisRepresentation.ModularNewform.HeckeCorrRepresentation
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.FieldTheory.IsSepClosed
import Mathlib.RingTheory.Ideal.GoingUp
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Dual.BaseChange

/-!
# Universal Algebraic Hecke Correspondence Span `(E, ι₁, ι₂)` and Dual-Isogeny Automorphism `w_q`

Over an arbitrary field `k` with `IsUnit (M : k)` and `IsUnit (q : k)` (for `4 ≤ M`, `q.Prime`,
and `¬ q ∣ M`), assuming the coordinate rings `Y1Ring k M` and `yOneSimCoordRing k M q` are
integral domains and `Y1Field k M` is a one-variable function field over `k`, this module
constructs the algebraic Hecke correspondence span `(E, ι₁, ι₂)` and dual-isogeny automorphism
`w_q : E ≃ₐ[k] E`, under standard Lean axioms:

1. **Second degeneracy map `heckeSecondMap`** (`ι₂ : Y1Field k M →ₐ[k] yOneHeckeField k M q`):
   obtained by descending the normalized Vélu–Tate quotient `(E_univ / ⟨Q_q⟩, φ(P_M))` from
   `K(Y₁(M; q))` to the `(ZMod q)ˣ`-fixed field `E = yOneHeckeField k M q`.
2. **Dual-isogeny automorphism `dualIsogenyAut`** (`w_q : E ≃ₐ[k] E`): constructed by classifying
   `(E', φ(P_M), Q'_q)` over `SeparableClosure K(Y₁(M; q))` for a generator `Q'_q` of `ker(φ̂)`,
   descending along `Gal(K_sim^sep / E)`, and verifying bijectivity from the square identity
   `w_q * w_q = yOneHeckeDiamondAut (ZMod.unitOfCoprime q hcop)`.
3. **Core span identities and specializations**:
   - `dualIsogenyAut_comp_first`: `w_q.toAlgHom.comp ι₁ = ι₂`;
   - `dualIsogenyAut_comp_second`:
     `w_q.toAlgHom.comp ι₂ = ι₁.comp (yOneDiamondAlgAut u_q).toAlgHom`;
   - `dualIsogenyAut_sq`: `w_q * w_q = yOneHeckeDiamondAut u_q`;
   - `finiteDimensional_heckeSecondMap`: `FiniteDimensional ι₂.fieldRange E`;
   - `exists_heckeSpan` (arbitrary field `k`), `exists_heckeSpan_mod_prime` (`k = ZMod ℓ`),
     `heckeSpan_mod_prime_transpose`, and `exists_heckeSpan_rat` (`k = ℚ`).

## References

* N. M. Katz and B. Mazur, *Arithmetic Moduli of Elliptic Curves*, Annals of Mathematics Studies
  **108**, Princeton University Press (1985), Ch. 2–4 and Ch. 11.
* F. Diamond and J. Shurman, *A First Course in Modular Forms*, Graduate Texts in Mathematics
  **228**, Springer (2005), Ch. 5–7.
* J. H. Silverman, *The Arithmetic of Elliptic Curves*, 2nd ed., Graduate Texts in Mathematics
  **106**, Springer (2009), Ch. III.
-/

public section

open AlgebraicGeometry CategoryTheory Limits MonObj MonoidalCategory Opposite
open PaperLib.GaloisRepresentation.ModularNewform.CastelnuovoCorrespondence
open PaperLib.GaloisRepresentation.ModularNewform.CastelnuovoSemisimplicity
open PaperLib.GaloisRepresentation.ModularNewform.DualIsogenyLift
open PaperLib.GaloisRepresentation.ModularNewform.HeckeCorrRepresentation
open PaperLib.GaloisRepresentation.ModularNewform.SimCurveBase
open PaperLib.GaloisRepresentation.ModularNewform.SimCurveField
open PaperLib.GaloisRepresentation.ModularNewform.TateAlgDescent
open PaperLib.GaloisRepresentation.ModularNewform.TateFieldPoints
open PaperLib.GaloisRepresentation.ModularNewform.VeluQuotientSpan
open TauCeti TauCeti.AlgebraicGeometry TauCeti.Isogeny WeierstrassCurve WeierstrassCurve.Affine
open scoped IntermediateField WeierstrassCurve

namespace PaperLib.GaloisRepresentation.ModularNewform.DualIsogenySpan

/-! ### 1. Abstract Elliptic-Curve Lift Helpers and Core Assembly Over Any Field `k` -/

private theorem addOrderOf_tateZeroPoint_baseChange {E L : Type*} [Field E] [Field L] [Algebra E L]
    [DecidableEq E] [DecidableEq L] {a b : E} [(tateNormalForm a b).IsElliptic]
    [(tateNormalForm (algebraMap E L a) (algebraMap E L b)).IsElliptic] {M : ℕ}
    (hord : addOrderOf (tateZeroPoint (a := a) (b := b)) = M) :
    addOrderOf (tateZeroPoint (a := algebraMap E L a) (b := algebraMap E L b)) = M := by
  have h1 := addOrderOf_injective (pointMapAlongAddHom (tateNormalForm a b) (algebraMap E L))
    (pointMapAlongAddHom_injective (tateNormalForm a b) (algebraMap E L))
    (tateZeroPoint (a := a) (b := b))
  rw [pointMapAlongAddHom_apply, tateZeroPoint_mapAlong_eq (algebraMap E L) rfl rfl,
    addOrderOf_pointCast] at h1
  exact h1.trans hord

private theorem pointMap_comp_isogeny {K : Type*} [Field K] [DecidableEq K]
    {W₁ W₂ W₃ : WeierstrassCurve K} [W₁.IsElliptic] [W₂.IsElliptic] [W₃.IsElliptic]
    (χ : Isogeny W₂.toAffine W₃.toAffine) (φ : Isogeny W₁.toAffine W₂.toAffine)
    (P : W₁.toAffine.Point) :
    (Hom.ofIsogeny (χ.comp φ)).pointMap P =
      (Hom.ofIsogeny χ).pointMap ((Hom.ofIsogeny φ).pointMap P) := by
  rw [← Hom.ofIsogeny_comp_ofIsogeny, Hom.comp_pointMap]

private theorem pointMap_variableChangeIsogeny_one {K : Type*} [Field K] [DecidableEq K]
    {W₁ W₂ : WeierstrassCurve K} [W₁.IsElliptic] [W₂.IsElliptic]
    (h : W₁ = W₂) (P : W₁.toAffine.Point) :
    (Hom.ofIsogeny (variableChangeIsogeny 1 (by rw [one_smul]; exact h))).pointMap P =
      pointCast h P := by
  rw [pointMap_variableChangeIsogeny]
  cases P with
  | zero =>
    change pointCast (by rw [one_smul]; exact h) ((Point.addEquivVariableChange W₁ 1).symm 0) =
      pointCast h 0
    rw [map_zero, map_zero, map_zero]
  | some x y hxy =>
    rw [Point.coe_addEquivVariableChange_symm, Point.equivVariableChange_symm_some,
      pointCast_some, pointCast_some]
    simp only [Point.some.injEq]
    rw [inv_one]
    simp [VariableChange.one_def]

private theorem dual_comp_eq {K : Type*} [Field K]
    {W₁ W₂ W₃ : WeierstrassCurve K} [W₁.IsElliptic] [W₂.IsElliptic] [W₃.IsElliptic]
    (χ : Isogeny W₂.toAffine W₃.toAffine) (φ : Isogeny W₁.toAffine W₂.toAffine) :
    (χ.comp φ).dual = φ.dual.comp χ.dual :=
  (Isogeny.dual_comp_dual φ χ).symm

private theorem isogeny_comp_map_eq {K L : Type*} [Field K] [Field L]
    {W₁ W₂ W₃ : WeierstrassCurve K}
    (χ : Isogeny W₂.toAffine W₃.toAffine) (φ : Isogeny W₁.toAffine W₂.toAffine) (f : K →+* L) :
    (χ.comp φ).map f = (χ.map f).comp (φ.map f) :=
  Isogeny.comp_map χ φ f

private theorem isogeny_dual_map_eq {K L : Type*} [Field K] [Field L]
    {W₁ W₂ : WeierstrassCurve K} [W₁.IsElliptic] [W₂.IsElliptic]
    (φ : Isogeny W₁.toAffine W₂.toAffine) (f : K →+* L) :
    (φ.map f).dual = φ.dual.map f :=
  (Isogeny.dual_map φ f).symm

private theorem variableChangeIsogeny_inv_comp_eq_id {K : Type*} [Field K]
    {W₁ W₂ : WeierstrassCurve K}
    (C : VariableChange K) (h₁ : C • W₁ = W₂) (h₂ : C⁻¹ • W₂ = W₁) :
    (variableChangeIsogeny C⁻¹ h₂).comp (variableChangeIsogeny C h₁) = Isogeny.id W₁.toAffine :=
  variableChangeIsogeny_inv_comp C h₁ h₂

private theorem variableChangeIsogeny_comp_inv_eq_id {K : Type*} [Field K]
    {W₁ W₂ : WeierstrassCurve K}
    (C : VariableChange K) (h₁ : C • W₁ = W₂) (h₂ : C⁻¹ • W₂ = W₁) :
    (variableChangeIsogeny C h₁).comp (variableChangeIsogeny C⁻¹ h₂) = Isogeny.id W₂.toAffine := by
  have h1 := variableChangeIsogeny_comp C⁻¹ C h₂ h₁
  have h2 : variableChangeIsogeny (C * C⁻¹) (by rw [mul_smul, h₂, h₁]) =
      variableChangeIsogeny 1 (one_smul _ W₂) :=
    (variableChangeIsogeny_inj (C * C⁻¹) 1 _ (one_smul _ W₂)).mpr (mul_inv_cancel C)
  exact h1.trans (h2.trans (variableChangeIsogeny_one (one_smul _ W₂)))

private theorem algHom_injective_of_finite_comp {k A B E L : Type*} [Field k]
    [CommRing A] [IsDomain A] [CommRing B] [IsDomain B] [Field E] [Field L]
    [Algebra k A] [Algebra k B] [Algebra k E] [Algebra k L] [Algebra E L]
    [IsScalarTower k E L]
    (fg : A →ₐ[k] B) (hfin : let : Algebra A B := fg.toRingHom.toAlgebra; Module.Finite A B)
    (j : A →ₐ[k] E) (hj : Function.Injective j) (α : B →ₐ[k] L)
    (hcomp : α.comp fg = (IsScalarTower.toAlgHom k E L).comp j) :
    Function.Injective α := by
  let : Algebra A B := fg.toRingHom.toAlgebra
  have : Module.Finite A B := hfin
  have : Algebra.IsIntegral A B := Algebra.IsIntegral.of_finite A B
  have hunder : Ideal.under A (RingHom.ker α.toRingHom) = ⊥ := by
    ext a
    simp only [Ideal.mem_under, RingHom.mem_ker, Ideal.mem_bot, AlgHom.toRingHom_eq_coe,
      RingHom.coe_coe]
    change (α.comp fg) a = 0 ↔ a = 0
    rw [hcomp]
    exact ⟨fun h0 ↦ hj ((algebraMap E L).injective (by simpa using h0)),
      fun h0 ↦ by simp [h0]⟩
  exact (RingHom.injective_iff_ker_eq_bot α.toRingHom).mpr
    (Ideal.eq_bot_of_under_eq_bot (R := A) (S := B) (I := RingHom.ker α.toRingHom) hunder)

private theorem finiteDimensional_fieldRange_of_comp_algEquiv {k F E : Type*} [Field k]
    [Field F] [Field E] [Algebra k F] [Algebra k E]
    (ι₁ ι₂ : F →ₐ[k] E) (w : E ≃ₐ[k] E) (hw₁ : w.toAlgHom.comp ι₁ = ι₂)
    [FiniteDimensional ι₁.fieldRange E] :
    FiniteDimensional ι₂.fieldRange E := by
  classical
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := ι₁.fieldRange) (M := E)
  change Module.Finite ι₂.fieldRange E
  refine Module.finite_def.mpr ⟨s.image w, ?_⟩
  rw [eq_top_iff]
  intro y _
  have hy : w.symm y ∈ Submodule.span ι₁.fieldRange (s : Set E) := hs.symm ▸ Submodule.mem_top
  have him : ∀ z ∈ Submodule.span ι₁.fieldRange (s : Set E),
      w z ∈ Submodule.span ι₂.fieldRange ((s.image w : Finset E) : Set E) := by
    intro z hz
    refine Submodule.span_induction ?_ (by simp)
      (fun u v _ _ hu hv ↦ by rw [map_add]; exact Submodule.add_mem _ hu hv)
      (fun c u _ hu ↦ ?_) hz
    · intro x hx
      exact Submodule.subset_span (by simpa using Finset.mem_image_of_mem w hx)
    · obtain ⟨t, ht⟩ := c.2
      have hcw : w (c • u) = (⟨ι₂ t, ⟨t, rfl⟩⟩ : ι₂.fieldRange) • w u := by
        change w (c.1 * u) = ι₂ t * w u
        rw [map_mul, ← ht, ← hw₁, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom]
        rfl
      rw [hcw]
      exact Submodule.smul_mem _ _ hu
  simpa using him (w.symm y) hy

private noncomputable def descendAlgHomOfGaloisFixed {k E K L : Type*} [Field k] [Field E]
    [Field K] [Field L] [Algebra k E] [Algebra k K] [Algebra k L] [Algebra E K] [Algebra E L]
    [IsScalarTower k E K] [IsScalarTower k E L] [IsGalois E L]
    (αf : K →ₐ[k] L)
    (hgal : ∀ (τ : L ≃ₐ[E] L) (x : E), τ (αf (algebraMap E K x)) = αf (algebraMap E K x)) :
    { w : E →ₐ[k] E // ∀ x, algebraMap E L (w x) = αf (algebraMap E K x) } := by
  have hw_ex : ∀ x : E, ∃ y : E, algebraMap E L y = αf (algebraMap E K x) := fun x ↦
    (InfiniteGalois.mem_range_algebraMap_iff_fixed (αf (algebraMap E K x))).mpr fun τ ↦
      hgal τ x
  refine ⟨{
    toFun := fun x ↦ (hw_ex x).choose
    map_one' := (algebraMap E L).injective (by
      rw [(hw_ex 1).choose_spec, map_one, map_one, map_one])
    map_mul' := fun x y ↦ (algebraMap E L).injective (by
      calc algebraMap E L (hw_ex (x * y)).choose
          = αf (algebraMap E K (x * y)) := (hw_ex (x * y)).choose_spec
        _ = αf (algebraMap E K x) * αf (algebraMap E K y) := by rw [map_mul, map_mul]
        _ = algebraMap E L (hw_ex x).choose * algebraMap E L (hw_ex y).choose := by
            rw [(hw_ex x).choose_spec, (hw_ex y).choose_spec]
        _ = algebraMap E L ((hw_ex x).choose * (hw_ex y).choose) := (map_mul _ _ _).symm)
    map_zero' := (algebraMap E L).injective (by
      rw [(hw_ex 0).choose_spec, map_zero, map_zero, map_zero])
    map_add' := fun x y ↦ (algebraMap E L).injective (by
      calc algebraMap E L (hw_ex (x + y)).choose
          = αf (algebraMap E K (x + y)) := (hw_ex (x + y)).choose_spec
        _ = αf (algebraMap E K x) + αf (algebraMap E K y) := by rw [map_add, map_add]
        _ = algebraMap E L (hw_ex x).choose + algebraMap E L (hw_ex y).choose := by
            rw [(hw_ex x).choose_spec, (hw_ex y).choose_spec]
        _ = algebraMap E L ((hw_ex x).choose + (hw_ex y).choose) := (map_add _ _ _).symm)
    commutes' := fun c ↦ (algebraMap E L).injective (by
      rw [(hw_ex (algebraMap k E c)).choose_spec, ← IsScalarTower.algebraMap_apply k E K,
        αf.commutes, ← IsScalarTower.algebraMap_apply k E L]) },
    fun x ↦ (hw_ex x).choose_spec⟩

private theorem extend_to_algClosure_algHom {k K L : Type} [Field k] [Field K] [Field L]
    [Algebra k K] [Algebra k L] [Algebra K L] [IsScalarTower k K L] [IsSepClosure K L]
    (αf : K →ₐ[k] L) :
    ∃ β : L →ₐ[k] AlgebraicClosure L,
      β.toRingHom.comp (algebraMap K L) =
        (algebraMap L (AlgebraicClosure L)).comp αf.toRingHom := by
  have : Algebra.IsAlgebraic K L := (IsSepClosure.separable (k := K) (K := L)).isAlgebraic
  obtain ⟨β_ring, hβ_comp⟩ :=
    exists_ringHom_extend_to_algClosure (K := K) (L := L)
      ((algebraMap L (AlgebraicClosure L)).comp αf.toRingHom)
  refine ⟨{ toRingHom := β_ring
            commutes' := fun c ↦ by
              have h1 := RingHom.congr_fun hβ_comp (algebraMap k K c)
              rw [IsScalarTower.algebraMap_apply k K L, IsScalarTower.algebraMap_apply k L
                (AlgebraicClosure L)]
              simpa [RingHom.comp_apply, αf.commutes] using h1 }, hβ_comp⟩

private theorem isogeny_map_map_comm {E K L Ω : Type*} [Field E] [Field K] [Field L] [Field Ω]
    {W W' : WeierstrassCurve E}
    (ψ : Isogeny W.toAffine W'.toAffine)
    (f₁ : E →+* L) (g₁ : L →+* Ω) (f₂ : E →+* K) (g₂ : K →+* Ω)
    (hfg : g₁.comp f₁ = g₂.comp f₂) :
    let hW : (1 : VariableChange Ω) • (W.map f₁).map g₁ = (W.map f₂).map g₂ := by
      rw [one_smul, WeierstrassCurve.map_map, WeierstrassCurve.map_map, hfg]
    let hW' : (1 : VariableChange Ω) • (W'.map f₁).map g₁ = (W'.map f₂).map g₂ := by
      rw [one_smul, WeierstrassCurve.map_map, WeierstrassCurve.map_map, hfg]
    (variableChangeIsogeny 1 hW').comp ((ψ.map f₁).map g₁) =
      ((ψ.map f₂).map g₂).comp (variableChangeIsogeny 1 hW) := by
  intro hW hW'
  have h1 := isogeny_map_map_eq_of_comp ψ (f := f₁) (g := g₁) hfg
  have h2 := isogeny_map_map_eq_of_comp ψ (f := f₂) (g := g₂) (rfl : g₂.comp f₂ = g₂.comp f₂)
  have hW2 : (1 : VariableChange Ω) • (W.map f₂).map g₂ = W.map (g₂.comp f₂) := by
    rw [one_smul, WeierstrassCurve.map_map]
  have hW2' : (1 : VariableChange Ω) • (W'.map f₂).map g₂ = W'.map (g₂.comp f₂) := by
    rw [one_smul, WeierstrassCurve.map_map]
  have hW1 : (1 : VariableChange Ω) • (W.map f₁).map g₁ = W.map (g₂.comp f₂) := by
    rw [one_smul, WeierstrassCurve.map_map, hfg]
  have hW1' : (1 : VariableChange Ω) • (W'.map f₁).map g₁ = W'.map (g₂.comp f₂) := by
    rw [one_smul, WeierstrassCurve.map_map, hfg]
  have hW2_inv : (1 : VariableChange Ω)⁻¹ • W.map (g₂.comp f₂) = (W.map f₂).map g₂ := by
    rw [inv_one, one_smul, WeierstrassCurve.map_map]
  have hW2'_inv : (1 : VariableChange Ω)⁻¹ • W'.map (g₂.comp f₂) = (W'.map f₂).map g₂ := by
    rw [inv_one, one_smul, WeierstrassCurve.map_map]
  have h1' : (variableChangeIsogeny 1 hW1').comp ((ψ.map f₁).map g₁) =
      (ψ.map (g₂.comp f₂)).comp (variableChangeIsogeny 1 hW1) := h1
  have h2' : (variableChangeIsogeny 1 hW2').comp ((ψ.map f₂).map g₂) =
      (ψ.map (g₂.comp f₂)).comp (variableChangeIsogeny 1 hW2) := h2
  have hL_id : (variableChangeIsogeny 1⁻¹ hW2'_inv).comp (variableChangeIsogeny 1 hW2') =
      Isogeny.id _ :=
    variableChangeIsogeny_inv_comp_eq_id 1 hW2' hW2'_inv
  have hR_id : (variableChangeIsogeny 1 hW2).comp (variableChangeIsogeny 1⁻¹ hW2_inv) =
      Isogeny.id _ :=
    variableChangeIsogeny_comp_inv_eq_id 1 hW2 hW2_inv
  have hL_comb : (variableChangeIsogeny 1⁻¹ hW2'_inv).comp (variableChangeIsogeny 1 hW1') =
      variableChangeIsogeny 1 hW' := by
    rw [variableChangeIsogeny_comp]
    exact (variableChangeIsogeny_inj _ _ _ _).mpr (by rw [inv_one, _root_.one_mul])
  have hR_comb : (variableChangeIsogeny 1⁻¹ hW2_inv).comp (variableChangeIsogeny 1 hW1) =
      variableChangeIsogeny 1 hW := by
    rw [variableChangeIsogeny_comp]
    exact (variableChangeIsogeny_inj _ _ _ _).mpr (by rw [inv_one, _root_.one_mul])
  have h2_iso : ((ψ.map f₂).map g₂).comp (variableChangeIsogeny 1⁻¹ hW2_inv) =
      (variableChangeIsogeny 1⁻¹ hW2'_inv).comp (ψ.map (g₂.comp f₂)) := by
    have h2a := congrArg ((variableChangeIsogeny 1⁻¹ hW2'_inv).comp ·) h2'
    have h2b := congrArg (·.comp (variableChangeIsogeny 1⁻¹ hW2_inv)) h2a
    have hL2 : ((variableChangeIsogeny 1⁻¹ hW2'_inv).comp
          ((variableChangeIsogeny 1 hW2').comp ((ψ.map f₂).map g₂))).comp
            (variableChangeIsogeny 1⁻¹ hW2_inv) =
        ((ψ.map f₂).map g₂).comp (variableChangeIsogeny 1⁻¹ hW2_inv) := by
      rw [← Isogeny.comp_assoc (variableChangeIsogeny 1⁻¹ hW2'_inv), hL_id, Isogeny.id_comp]
    have hR2 : ((variableChangeIsogeny 1⁻¹ hW2'_inv).comp
          ((ψ.map (g₂.comp f₂)).comp (variableChangeIsogeny 1 hW2))).comp
            (variableChangeIsogeny 1⁻¹ hW2_inv) =
        (variableChangeIsogeny 1⁻¹ hW2'_inv).comp (ψ.map (g₂.comp f₂)) := by
      rw [Isogeny.comp_assoc, Isogeny.comp_assoc, hR_id, Isogeny.comp_id]
    exact hL2.symm.trans (h2b.trans hR2)
  calc (variableChangeIsogeny 1 hW').comp ((ψ.map f₁).map g₁)
      = ((variableChangeIsogeny 1⁻¹ hW2'_inv).comp (variableChangeIsogeny 1 hW1')).comp
          ((ψ.map f₁).map g₁) := congrArg (·.comp ((ψ.map f₁).map g₁)) hL_comb.symm
    _ = (variableChangeIsogeny 1⁻¹ hW2'_inv).comp
          ((variableChangeIsogeny 1 hW1').comp ((ψ.map f₁).map g₁)) :=
        Isogeny.comp_assoc _ _ _
    _ = (variableChangeIsogeny 1⁻¹ hW2'_inv).comp
          ((ψ.map (g₂.comp f₂)).comp (variableChangeIsogeny 1 hW1)) :=
        congrArg ((variableChangeIsogeny 1⁻¹ hW2'_inv).comp ·) h1'
    _ = ((variableChangeIsogeny 1⁻¹ hW2'_inv).comp (ψ.map (g₂.comp f₂))).comp
          (variableChangeIsogeny 1 hW1) :=
        (Isogeny.comp_assoc _ _ _).symm
    _ = (((ψ.map f₂).map g₂).comp (variableChangeIsogeny 1⁻¹ hW2_inv)).comp
          (variableChangeIsogeny 1 hW1) :=
        congrArg (·.comp (variableChangeIsogeny 1 hW1)) h2_iso.symm
    _ = ((ψ.map f₂).map g₂).comp
          ((variableChangeIsogeny 1⁻¹ hW2_inv).comp (variableChangeIsogeny 1 hW1)) :=
        Isogeny.comp_assoc _ _ _
    _ = ((ψ.map f₂).map g₂).comp (variableChangeIsogeny 1 hW) :=
        congrArg (((ψ.map f₂).map g₂).comp ·) hR_comb

private theorem dualLift_sq_aux {k E K L Ω : Type} [Field k] [Field E] [Field K] [Field L]
    [Field Ω] [Algebra k K] [Algebra k L] [Algebra k Ω]
    [Algebra E K] [Algebra E L] [Algebra K L] [Algebra L Ω] [Algebra E Ω] [Algebra K Ω]
    [IsScalarTower k K Ω] [DecidableEq K] [DecidableEq L] [IsSepClosed L] [IsSepClosed Ω]
    (hEKL : (algebraMap K L).comp (algebraMap E K) = algebraMap E L)
    (hELΩ : (algebraMap L Ω).comp (algebraMap E L) = algebraMap E Ω)
    (hEKΩ : (algebraMap K Ω).comp (algebraMap E K) = algebraMap E Ω)
    {M q : ℕ} [NeZero M] [NeZero q] (h4 : 4 ≤ M) (hq : q.Prime) (hqM : ¬ q ∣ M)
    (hMk : IsUnit (M : k)) (hqk : IsUnit (q : k))
    {a b a' b' a_diam b_diam : E}
    [(tateNormalForm a b).IsElliptic] [(tateNormalForm a' b').IsElliptic]
    (ψ : Isogeny (tateNormalForm a b).toAffine (tateNormalForm a' b').toAffine)
    (hψ_deg : ψ.degree = q)
    {Q_sim : ((tateNormalForm a b)⁄K).toAffine.Point}
    (hordQ_sim : addOrderOf Q_sim = q)
    (β_univ : yOneSimCoordRing k M q →ₐ[k] K)
    (hW_univ : yOneCurveOfAlgHom (β_univ.comp (yOneSimForgetCoordHom k M q)) =
      (tateNormalForm a b)⁄K)
    (hQ_sim_eq : Q_sim = pointCast hW_univ (yOneSimPointOfAlgHom hMk β_univ))
    (C_K : VariableChange K)
    (hCK :
      let : Finite (AddSubgroup.zmultiples (Point.equivBaseChangeSelf
          ((tateNormalForm a b)⁄K).toAffine Q_sim)) :=
        Nat.finite_of_card_ne_zero (by
          rw [Nat.card_zmultiples, AddEquiv.addOrderOf_eq, hordQ_sim]; exact hq.ne_zero)
      C_K • veluCurve ((tateNormalForm a b)⁄K).toAffine
        (AddSubgroup.zmultiples (Point.equivBaseChangeSelf _ Q_sim)) =
      (tateNormalForm a' b')⁄K)
    (hψ_mapK :
      let : Finite (AddSubgroup.zmultiples (Point.equivBaseChangeSelf
          ((tateNormalForm a b)⁄K).toAffine Q_sim)) :=
        Nat.finite_of_card_ne_zero (by
          rw [Nat.card_zmultiples, AddEquiv.addOrderOf_eq, hordQ_sim]; exact hq.ne_zero)
      ψ.map (algebraMap E K) =
      (variableChangeIsogeny C_K hCK).comp
        (veluIsogeny ((tateNormalForm a b)⁄K).toAffine
          (AddSubgroup.zmultiples (Point.equivBaseChangeSelf _ Q_sim))))
    {Q'_L : ((tateNormalForm a' b')⁄L).toAffine.Point}
    (hordQ'_L : addOrderOf Q'_L = q)
    [Finite (AddSubgroup.zmultiples
      (Point.equivBaseChangeSelf ((tateNormalForm a' b')⁄L).toAffine Q'_L))]
    (hgenQ'_L : AddSubgroup.zmultiples (Point.equivBaseChangeSelf _ Q'_L) =
      (ψ.map (algebraMap E L)).dual.ker)
    (q2 : VeluTateQuotient ((tateNormalForm a' b')⁄L)
      ((Hom.ofIsogeny (ψ.map (algebraMap E L))).pointMap
        ((tateZeroPoint (a := a) (b := b)).mapAlong (algebraMap E L) (algebraMap E L).injective))
      (AddSubgroup.zmultiples
        (Point.equivBaseChangeSelf ((tateNormalForm a' b')⁄L).toAffine Q'_L)))
    {α : yOneSimCoordRing k M q →ₐ[k] L}
    (hα_W : yOneCurveOfAlgHom (α.comp (yOneSimForgetCoordHom k M q)) =
      tateNormalForm (algebraMap E L a') (algebraMap E L b'))
    (hα_Q : pointCast hα_W (yOneSimPointOfAlgHom hMk α) =
      pointCast (by change (tateNormalForm a' b').map _ = _; rw [map_tateNormalForm]) Q'_L)
    (αf : K →ₐ[k] L)
    (β : L →ₐ[k] Ω)
    (hβ_comp : β.toRingHom.comp (algebraMap K L) = (algebraMap L Ω).comp αf.toRingHom)
    (hq2 : let _ := q2.isElliptic
      ∃ (C_diam : VariableChange L)
        (hCd : C_diam • ((tateNormalForm a b)⁄L) = tateNormalForm q2.a' q2.b'),
        (Point.addEquivVariableChange ((tateNormalForm a b)⁄L) C_diam).symm
          (q • (tateZeroPoint (a := a) (b := b)).mapAlong (algebraMap E L)
            (algebraMap E L).injective) =
          pointCast hCd.symm (tateZeroPoint (a := q2.a') (b := q2.b')) ∧
        q2.isogeny = (variableChangeIsogeny C_diam hCd).comp (ψ.map (algebraMap E L)).dual ∧
        q2.a' = algebraMap E L a_diam ∧
        q2.b' = algebraMap E L b_diam)
    (hvt : let _ := q2.isElliptic
      ∃ (hW_map : ((tateNormalForm a b)⁄K).map αf.toRingHom = (tateNormalForm a' b')⁄L)
        (hW'_map : ((tateNormalForm a' b')⁄K).map αf.toRingHom = tateNormalForm q2.a' q2.b'),
        αf (algebraMap E K a') = q2.a' ∧
        αf (algebraMap E K b') = q2.b' ∧
        (variableChangeIsogeny 1 (by
            rw [one_smul]; exact (hW'_map :
              ((tateNormalForm a' b').toAffine.map (algebraMap E K)).map αf.toRingHom =
                (tateNormalForm q2.a' q2.b').toAffine))).comp
          ((ψ.map (algebraMap E K)).map αf.toRingHom) =
        q2.isogeny.comp (variableChangeIsogeny 1 (by
          rw [one_smul]; exact (hW_map :
            ((tateNormalForm a b).toAffine.map (algebraMap E K)).map αf.toRingHom =
              ((tateNormalForm a' b')⁄L).toAffine)))) :
    ∃ c₀ : (ZMod q)ˣ,
      β.comp α =
        (((IsScalarTower.toAlgHom k K Ω).comp β_univ).comp
          (yOneSimDiamondCoordAut k M q h4
            (ZMod.unitOfCoprime q (hq.coprime_iff_not_dvd.mpr hqM))).toAlgHom).comp
          (yOneSimDeckCoordAut k M q h4 hqk c₀).toAlgHom := by
  classical
  let W_E := tateNormalForm a b
  let W'_E := tateNormalForm a' b'
  let ψ_L := ψ.map (algebraMap E L)
  let P_L : (W_E⁄L).toAffine.Point :=
    (tateZeroPoint (a := a) (b := b)).mapAlong (algebraMap E L) (algebraMap E L).injective
  have hcop : Nat.Coprime q M := hq.coprime_iff_not_dvd.mpr hqM
  let u_q := ZMod.unitOfCoprime q hcop
  have : (tateNormalForm q2.a' q2.b').IsElliptic := q2.isElliptic
  obtain ⟨C_diam, hCd, hqP_L, hq2_isog, -, -⟩ := hq2
  obtain ⟨hW_E_K_map, hW'_E_K_map, -, -, hψK_αf_eq_q2⟩ := hvt
  have hW_LΩ : (W_E⁄L).map (algebraMap L Ω) = W_E⁄Ω := by
    change (W_E.map (algebraMap E L)).map (algebraMap L Ω) = W_E.map (algebraMap E Ω)
    rw [WeierstrassCurve.map_map, hELΩ]
  have hW_KΩ : (W_E⁄K).map (algebraMap K Ω) = W_E⁄Ω := by
    change (W_E.map (algebraMap E K)).map (algebraMap K Ω) = W_E.map (algebraMap E Ω)
    rw [WeierstrassCurve.map_map, hEKΩ]
  have hW'_LΩ : (W'_E⁄L).map (algebraMap L Ω) = W'_E⁄Ω := by
    change (W'_E.map (algebraMap E L)).map (algebraMap L Ω) = W'_E.map (algebraMap E Ω)
    rw [WeierstrassCurve.map_map, hELΩ]
  have hW'_KΩ : (W'_E⁄K).map (algebraMap K Ω) = W'_E⁄Ω := by
    change (W'_E.map (algebraMap E K)).map (algebraMap K Ω) = W'_E.map (algebraMap E Ω)
    rw [WeierstrassCurve.map_map, hEKΩ]
  have hβE : β.toRingHom.comp (algebraMap E L) =
      (algebraMap L Ω).comp (αf.toRingHom.comp (algebraMap E K)) := by
    ext e
    have h1 := RingHom.congr_fun hβ_comp (algebraMap E K e)
    change β (algebraMap E L e) = algebraMap L Ω (αf (algebraMap E K e))
    rw [← RingHom.congr_fun hEKL e]
    exact h1
  let C_diam_Ω : VariableChange Ω := C_diam.map (algebraMap L Ω)
  have hCd_Ω : C_diam_Ω • (W_E⁄Ω) = (tateNormalForm q2.a' q2.b').map (algebraMap L Ω) := by
    dsimp only [C_diam_Ω]
    rw [← hW_LΩ, WeierstrassCurve.map_variableChange, hCd]
  have hW'_β_eq : (W'_E⁄L).map β.toRingHom = (tateNormalForm q2.a' q2.b').map (algebraMap L Ω) := by
    change (W'_E.map (algebraMap E L)).map β.toRingHom = _
    rw [WeierstrassCurve.map_map, hβE, ← WeierstrassCurve.map_map, ← WeierstrassCurve.map_map]
    exact congrArg (WeierstrassCurve.map · (algebraMap L Ω)) hW'_E_K_map
  have hW_β_eq : (W_E⁄L).map β.toRingHom = (W'_E⁄L).map (algebraMap L Ω) := by
    change (W_E.map (algebraMap E L)).map β.toRingHom = _
    rw [WeierstrassCurve.map_map, hβE, ← WeierstrassCurve.map_map, ← WeierstrassCurve.map_map]
    exact congrArg (WeierstrassCurve.map · (algebraMap L Ω)) hW_E_K_map
  let Q'_Ω : ((tateNormalForm q2.a' q2.b').map (algebraMap L Ω)).toAffine.Point :=
    pointCast hW'_β_eq (Q'_L.mapAlong β.toRingHom β.toRingHom.injective)
  have hordQ'_Ω : addOrderOf Q'_Ω = q := by
    rw [addOrderOf_pointCast, ← pointMapAlongAddHom_apply]
    exact (addOrderOf_injective (pointMapAlongAddHom (W'_E⁄L) β.toRingHom)
      (pointMapAlongAddHom_injective (W'_E⁄L) β.toRingHom) Q'_L).trans hordQ'_L
  let R_Ω : (W_E⁄Ω).toAffine.Point :=
    Point.addEquivVariableChange (W_E⁄Ω) C_diam_Ω (pointCast hCd_Ω.symm Q'_Ω)
  have hordR_Ω : addOrderOf R_Ω = q := by
    simp only [R_Ω, AddEquiv.addOrderOf_eq, hordQ'_Ω]
  let Φ_sim : AddSubgroup ((W_E⁄K)⁄K).toAffine.Point :=
    AddSubgroup.zmultiples (Point.equivBaseChangeSelf (W_E⁄K).toAffine Q_sim)
  have hcard_Φ_sim : Nat.card Φ_sim = q := by
    rw [Nat.card_zmultiples, AddEquiv.addOrderOf_eq, hordQ_sim]
  have : Finite Φ_sim := Nat.finite_of_card_ne_zero (by rw [hcard_Φ_sim]; exact hq.ne_zero)
  have hR_Ω_ker : R_Ω ∈ AddSubgroup.zmultiples
      (pointCast hW_KΩ (Q_sim.mapAlong (algebraMap K Ω) (algebraMap K Ω).injective)) := by
    have hqL : (q : L) ≠ 0 := (by simpa [map_natCast] using hqk.map (algebraMap k L) :
      IsUnit (q : L)).ne_zero
    have hdeg_L : ψ_L.degree = q := by
      calc ψ_L.degree = (Hom.ofIsogeny ψ_L).degree := (Hom.degree_ofIsogeny _).symm
        _ = ((Hom.ofIsogeny ψ).map (algebraMap E L)).degree := by rw [Hom.ofIsogeny_map]
        _ = (Hom.ofIsogeny ψ).degree := Hom.degree_map _ _
        _ = ψ.degree := Hom.degree_ofIsogeny ψ
        _ = q := hψ_deg
    have : Algebra.IsSeparable ψ_L.dual.fieldPullback.fieldRange
        ((tateNormalForm a' b').toAffine.map (algebraMap E L)).FunctionField :=
      ψ_L.isSeparable_dual_of_degree_ne_zero (by rw [hdeg_L]; exact hqL)
    have hzero_L : (Hom.ofIsogeny ψ_L.dual).pointMap Q'_L = 0 :=
      (Hom.pointMap_ofIsogeny_eq_toPointHom ψ_L.dual Q'_L).trans
        ((mem_ker_iff_toPointHom_eq_zero ψ_L.dual _).mp
          (hgenQ'_L ▸ AddSubgroup.mem_zmultiples _))
    have hzero_β : (Hom.ofIsogeny (ψ_L.dual.map β.toRingHom)).pointMap
        (Q'_L.mapAlong β.toRingHom β.toRingHom.injective) = 0 := by
      have hm := Hom.pointMap_map (Hom.ofIsogeny ψ_L.dual) β.toRingHom Q'_L
      rw [← Hom.ofIsogeny_map, hm, hzero_L, Point.mapAlong_zero]
    have hvcW' : (1 : VariableChange Ω) • (W'_E⁄L).map β.toRingHom =
        (tateNormalForm q2.a' q2.b').map (algebraMap L Ω) := by rw [one_smul]; exact hW'_β_eq
    have hvcW : (1 : VariableChange Ω) • (W_E⁄L).map β.toRingHom =
        (W'_E⁄L).map (algebraMap L Ω) := by rw [one_smul]; exact hW_β_eq
    have hψ_β_eq_q2 :
        (variableChangeIsogeny 1 hvcW').comp (ψ_L.map β.toRingHom) =
        (q2.isogeny.map (algebraMap L Ω)).comp (variableChangeIsogeny 1 hvcW) := by
      have h1 := congrArg (fun φ ↦ φ.map (algebraMap L Ω)) hψK_αf_eq_q2
      simp only [Isogeny.comp_map, variableChangeIsogeny_map, VariableChange.map_one] at h1
      have h2 := isogeny_map_map_eq_of_comp ψ (f := algebraMap E L) (g := β.toRingHom) hβE
      have h3 : ψ.map ((algebraMap L Ω).comp (αf.toRingHom.comp (algebraMap E K))) =
          ((ψ.map (algebraMap E K)).map αf.toRingHom).map (algebraMap L Ω) := by
        rw [Isogeny.map_map, Isogeny.map_map]; rfl
      have he1' : (1 : VariableChange Ω) •
          ((W'_E⁄K).map αf.toRingHom).map (algebraMap L Ω) =
          (tateNormalForm q2.a' q2.b').map (algebraMap L Ω) := by
        rw [one_smul]; exact congrArg (WeierstrassCurve.map · (algebraMap L Ω)) hW'_E_K_map
      have he2' : (1 : VariableChange Ω) • (W'_E⁄L).map β.toRingHom =
          ((W'_E⁄K).map αf.toRingHom).map (algebraMap L Ω) := by
        rw [one_smul]
        change (W'_E.map (algebraMap E L)).map β.toRingHom = _
        rw [WeierstrassCurve.map_map, hβE, ← WeierstrassCurve.map_map, ← WeierstrassCurve.map_map]
        rfl
      have he1 : (1 : VariableChange Ω) •
          ((W_E⁄K).map αf.toRingHom).map (algebraMap L Ω) = (W'_E⁄L).map (algebraMap L Ω) := by
        rw [one_smul]; exact congrArg (WeierstrassCurve.map · (algebraMap L Ω)) hW_E_K_map
      have he2 : (1 : VariableChange Ω) • (W_E⁄L).map β.toRingHom =
          ((W_E⁄K).map αf.toRingHom).map (algebraMap L Ω) := by
        rw [one_smul]
        change (W_E.map (algebraMap E L)).map β.toRingHom = _
        rw [WeierstrassCurve.map_map, hβE, ← WeierstrassCurve.map_map, ← WeierstrassCurve.map_map]
        rfl
      have hcomp_id :
          ((variableChangeIsogeny 1 he1').comp (variableChangeIsogeny 1 he2')).comp
              (ψ_L.map β.toRingHom) =
          (q2.isogeny.map (algebraMap L Ω)).comp
            ((variableChangeIsogeny 1 he1).comp (variableChangeIsogeny 1 he2)) :=
        (Isogeny.comp_assoc (variableChangeIsogeny 1 he1') (variableChangeIsogeny 1 he2')
          (ψ_L.map β.toRingHom)).trans
        ((congrArg ((variableChangeIsogeny 1 he1').comp ·) h2).trans
        ((Isogeny.comp_assoc (variableChangeIsogeny 1 he1') _
          (variableChangeIsogeny 1 he2)).symm.trans
        ((congrArg (·.comp (variableChangeIsogeny 1 he2))
          ((congrArg ((variableChangeIsogeny 1 he1').comp ·) h3).trans h1)).trans
        (Isogeny.comp_assoc (q2.isogeny.map (algebraMap L Ω)) (variableChangeIsogeny 1 he1)
          (variableChangeIsogeny 1 he2)))))
      have hmul1 : (variableChangeIsogeny 1 he1').comp (variableChangeIsogeny 1 he2') =
          variableChangeIsogeny 1 hvcW' := by
        rw [variableChangeIsogeny_comp]
        exact (variableChangeIsogeny_inj _ _ _ _).mpr (_root_.one_mul 1)
      have hmul2 : (variableChangeIsogeny 1 he1).comp (variableChangeIsogeny 1 he2) =
          variableChangeIsogeny 1 hvcW := by
        rw [variableChangeIsogeny_comp]
        exact (variableChangeIsogeny_inj _ _ _ _).mpr (_root_.one_mul 1)
      exact (congrArg (·.comp (ψ_L.map β.toRingHom)) hmul1).symm.trans
        (hcomp_id.trans (congrArg ((q2.isogeny.map (algebraMap L Ω)).comp ·) hmul2))
    have hdual_eq : (q2.isogeny.dual.map (algebraMap L Ω)).comp (variableChangeIsogeny 1 hvcW') =
        (variableChangeIsogeny 1 hvcW).comp (ψ_L.dual.map β.toRingHom) := by
      have hvcW'_inv : (1 : VariableChange Ω)⁻¹ • (tateNormalForm q2.a' q2.b').map (algebraMap L Ω)
          = (W'_E⁄L).map β.toRingHom := by rw [inv_one, one_smul]; exact hW'_β_eq.symm
      have hvcW_inv : (1 : VariableChange Ω)⁻¹ • (W'_E⁄L).map (algebraMap L Ω) =
          (W_E⁄L).map β.toRingHom := by rw [inv_one, one_smul]; exact hW_β_eq.symm
      have hd1 := dual_comp_eq (variableChangeIsogeny 1 hvcW') (ψ_L.map β.toRingHom)
      have hd2 := dual_comp_eq (q2.isogeny.map (algebraMap L Ω)) (variableChangeIsogeny 1 hvcW)
      have hd : (ψ_L.dual.map β.toRingHom).comp (variableChangeIsogeny 1⁻¹ hvcW'_inv) =
          (variableChangeIsogeny 1⁻¹ hvcW_inv).comp (q2.isogeny.dual.map (algebraMap L Ω)) := by
        have hd0 := hd1.symm.trans ((congrArg Isogeny.dual hψ_β_eq_q2).trans hd2)
        have hdA : (ψ_L.map β.toRingHom).dual.comp (variableChangeIsogeny 1 hvcW').dual =
            (ψ_L.dual.map β.toRingHom).comp (variableChangeIsogeny 1⁻¹ hvcW'_inv) := by
          congr 1
          · exact isogeny_dual_map_eq ψ_L β.toRingHom
          · exact dual_variableChangeIsogeny 1 hvcW' hvcW'_inv
        have hdB : (variableChangeIsogeny 1 hvcW).dual.comp
              (q2.isogeny.map (algebraMap L Ω)).dual =
            (variableChangeIsogeny 1⁻¹ hvcW_inv).comp (q2.isogeny.dual.map (algebraMap L Ω)) := by
          congr 1
          · exact dual_variableChangeIsogeny 1 hvcW hvcW_inv
          · exact isogeny_dual_map_eq q2.isogeny (algebraMap L Ω)
        exact hdA.symm.trans (hd0.trans hdB)
      have hleft := congrArg ((variableChangeIsogeny 1 hvcW).comp ·) hd
      have hright := congrArg (·.comp (variableChangeIsogeny 1 hvcW')) hleft
      have hc1 : (variableChangeIsogeny 1 hvcW).comp (variableChangeIsogeny 1⁻¹ hvcW_inv) =
          Isogeny.id _ :=
        variableChangeIsogeny_comp_inv_eq_id 1 hvcW hvcW_inv
      have hc2 : (variableChangeIsogeny 1⁻¹ hvcW'_inv).comp (variableChangeIsogeny 1 hvcW') =
          Isogeny.id _ :=
        variableChangeIsogeny_inv_comp_eq_id 1 hvcW' hvcW'_inv
      have hL : ((variableChangeIsogeny 1 hvcW).comp
            ((ψ_L.dual.map β.toRingHom).comp (variableChangeIsogeny 1⁻¹ hvcW'_inv))).comp
              (variableChangeIsogeny 1 hvcW') =
          (variableChangeIsogeny 1 hvcW).comp (ψ_L.dual.map β.toRingHom) :=
        (Isogeny.comp_assoc (variableChangeIsogeny 1 hvcW) _ _).trans
          (congrArg ((variableChangeIsogeny 1 hvcW).comp ·)
            ((Isogeny.comp_assoc (ψ_L.dual.map β.toRingHom) _ _).trans
              ((congrArg ((ψ_L.dual.map β.toRingHom).comp ·) hc2).trans (Isogeny.comp_id _))))
      have hR : ((variableChangeIsogeny 1 hvcW).comp
            ((variableChangeIsogeny 1⁻¹ hvcW_inv).comp (q2.isogeny.dual.map (algebraMap L Ω)))).comp
              (variableChangeIsogeny 1 hvcW') =
          (q2.isogeny.dual.map (algebraMap L Ω)).comp (variableChangeIsogeny 1 hvcW') :=
        congrArg (·.comp (variableChangeIsogeny 1 hvcW'))
          ((Isogeny.comp_assoc (variableChangeIsogeny 1 hvcW) _ _).symm.trans
            ((congrArg (·.comp (q2.isogeny.dual.map (algebraMap L Ω))) hc1).trans
              (Isogeny.id_comp _)))
      exact (hR.symm.trans (hright.symm.trans hL))
    have hq2_kill : (Hom.ofIsogeny (q2.isogeny.dual.map (algebraMap L Ω))).pointMap Q'_Ω = 0 := by
      have hvc1 : (Hom.ofIsogeny (variableChangeIsogeny 1 hvcW')).pointMap
          (Q'_L.mapAlong β.toRingHom β.toRingHom.injective) = Q'_Ω :=
        pointMap_variableChangeIsogeny_one hW'_β_eq _
      calc (Hom.ofIsogeny (q2.isogeny.dual.map (algebraMap L Ω))).pointMap Q'_Ω
          = (Hom.ofIsogeny (q2.isogeny.dual.map (algebraMap L Ω))).pointMap
              ((Hom.ofIsogeny (variableChangeIsogeny 1 hvcW')).pointMap
                (Q'_L.mapAlong β.toRingHom β.toRingHom.injective)) := congrArg _ hvc1.symm
        _ = (Hom.ofIsogeny ((q2.isogeny.dual.map (algebraMap L Ω)).comp
              (variableChangeIsogeny 1 hvcW'))).pointMap
                (Q'_L.mapAlong β.toRingHom β.toRingHom.injective) :=
            (pointMap_comp_isogeny _ _ _).symm
        _ = (Hom.ofIsogeny ((variableChangeIsogeny 1 hvcW).comp
              (ψ_L.dual.map β.toRingHom))).pointMap
                (Q'_L.mapAlong β.toRingHom β.toRingHom.injective) :=
            congrArg (fun φ ↦ (Hom.ofIsogeny φ).pointMap _) hdual_eq
        _ = (Hom.ofIsogeny (variableChangeIsogeny 1 hvcW)).pointMap
              ((Hom.ofIsogeny (ψ_L.dual.map β.toRingHom)).pointMap
                (Q'_L.mapAlong β.toRingHom β.toRingHom.injective)) :=
            pointMap_comp_isogeny _ _ _
        _ = 0 := by rw [hzero_β]; exact Hom.pointMap_zero _
    have hCd_inv_L : C_diam⁻¹ • tateNormalForm q2.a' q2.b' = W_E⁄L := by
      rw [← hCd, inv_smul_smul]
    have hq2_dual : q2.isogeny.dual = ψ_L.comp (variableChangeIsogeny C_diam⁻¹ hCd_inv_L) := by
      have hd1 := dual_comp_eq (variableChangeIsogeny C_diam hCd) ψ_L.dual
      have hd0 := (congrArg Isogeny.dual hq2_isog).trans hd1
      have hd2 : ψ_L.dual.dual.comp (variableChangeIsogeny C_diam hCd).dual =
          ψ_L.comp (variableChangeIsogeny C_diam⁻¹ hCd_inv_L) := by
        congr 1
        · exact Isogeny.dual_dual ψ_L
        · exact dual_variableChangeIsogeny C_diam hCd hCd_inv_L
      exact hd0.trans hd2
    have hCd_inv_Ω : C_diam⁻¹.map (algebraMap L Ω) •
        (tateNormalForm q2.a' q2.b').map (algebraMap L Ω) = (W_E⁄L).map (algebraMap L Ω) := by
      rw [WeierstrassCurve.map_variableChange, hCd_inv_L]
    let R_Ω_L : ((W_E⁄L).map (algebraMap L Ω)).toAffine.Point := pointCast hW_LΩ.symm R_Ω
    have hψ_Ω_kill : (Hom.ofIsogeny (ψ_L.map (algebraMap L Ω))).pointMap R_Ω_L = 0 := by
      have hdm : q2.isogeny.dual.map (algebraMap L Ω) =
          (ψ_L.map (algebraMap L Ω)).comp
            (variableChangeIsogeny (C_diam⁻¹.map (algebraMap L Ω)) hCd_inv_Ω) :=
        (congrArg (fun φ ↦ φ.map (algebraMap L Ω)) hq2_dual).trans
          ((isogeny_comp_map_eq ψ_L
            (variableChangeIsogeny C_diam⁻¹ hCd_inv_L) (algebraMap L Ω)).trans
            (congrArg ((ψ_L.map (algebraMap L Ω)).comp ·)
              (variableChangeIsogeny_map C_diam⁻¹ hCd_inv_L (algebraMap L Ω))))
      have hq2_kill' : (Hom.ofIsogeny ((ψ_L.map (algebraMap L Ω)).comp
          (variableChangeIsogeny (C_diam⁻¹.map (algebraMap L Ω)) hCd_inv_Ω))).pointMap Q'_Ω = 0 :=
        (congrArg (fun φ ↦ (Hom.ofIsogeny φ).pointMap Q'_Ω) hdm.symm).trans hq2_kill
      rw [pointMap_comp_isogeny] at hq2_kill'
      have hR_eq : (Hom.ofIsogeny
          (variableChangeIsogeny (C_diam⁻¹.map (algebraMap L Ω)) hCd_inv_Ω)).pointMap Q'_Ω =
          R_Ω_L := by
        have hinv_map : C_diam⁻¹.map (algebraMap L Ω) = C_diam_Ω⁻¹ :=
          map_inv (VariableChange.mapHom (algebraMap L Ω)) C_diam
        have h1 : (Hom.ofIsogeny (variableChangeIsogeny C_diam_Ω⁻¹
            (by rw [← hCd_Ω, inv_smul_smul]))).pointMap Q'_Ω = R_Ω := by
          apply (Point.addEquivVariableChange (W_E⁄Ω) C_diam_Ω).symm.injective
          rw [AddEquiv.symm_apply_apply]
          apply (pointCast hCd_Ω).injective
          rw [pointCast_trans, pointCast_refl]
          have hcomp := pointMap_comp_isogeny
            (variableChangeIsogeny C_diam_Ω hCd_Ω)
            (variableChangeIsogeny C_diam_Ω⁻¹ (by rw [← hCd_Ω, inv_smul_smul]))
            Q'_Ω
          have hci : (variableChangeIsogeny C_diam_Ω hCd_Ω).comp
              (variableChangeIsogeny C_diam_Ω⁻¹ (by rw [← hCd_Ω, inv_smul_smul])) =
              Isogeny.id _ :=
            variableChangeIsogeny_comp_inv_eq_id C_diam_Ω hCd_Ω (by rw [← hCd_Ω, inv_smul_smul])
          rw [hci, ← Hom.id_def, Hom.id_pointMap] at hcomp
          rw [pointMap_variableChangeIsogeny C_diam_Ω hCd_Ω] at hcomp
          exact hcomp.symm
        apply (pointCast hW_LΩ).injective
        change pointCast hW_LΩ _ = pointCast hW_LΩ (pointCast hW_LΩ.symm R_Ω)
        rw [pointCast_trans, pointCast_refl, ← h1, pointMap_variableChangeIsogeny,
          pointMap_variableChangeIsogeny, pointCast_trans]
        have haux : ∀ (D₁ D₂ : VariableChange Ω) (_hD : D₁ = D₂)
            (e₁ : D₁ • (tateNormalForm q2.a' q2.b').map (algebraMap L Ω) = W_E⁄Ω)
            (e₂ : D₂ • (tateNormalForm q2.a' q2.b').map (algebraMap L Ω) = W_E⁄Ω),
            pointCast e₁ ((Point.addEquivVariableChange _ D₁).symm Q'_Ω) =
              pointCast e₂ ((Point.addEquivVariableChange _ D₂).symm Q'_Ω) := by
          rintro _ _ rfl _ _; rfl
        exact haux _ _ hinv_map _ _
      exact (congrArg (Hom.ofIsogeny (ψ_L.map (algebraMap L Ω))).pointMap hR_eq.symm).trans
        hq2_kill'
    let R_Ω_K : ((W_E⁄K).map (algebraMap K Ω)).toAffine.Point := pointCast hW_KΩ.symm R_Ω
    have hψK_kill : (Hom.ofIsogeny ((ψ.map (algebraMap E K)).map (algebraMap K Ω))).pointMap
        R_Ω_K = 0 := by
      have hLK_W : (W_E⁄L).map (algebraMap L Ω) = (W_E⁄K).map (algebraMap K Ω) :=
        hW_LΩ.trans hW_KΩ.symm
      have hLK_W' : (W'_E⁄L).map (algebraMap L Ω) = (W'_E⁄K).map (algebraMap K Ω) :=
        hW'_LΩ.trans hW'_KΩ.symm
      have hcomm_isog := isogeny_map_map_comm ψ (algebraMap E L) (algebraMap L Ω)
        (algebraMap E K) (algebraMap K Ω) (hELΩ.trans hEKΩ.symm)
      dsimp only at hcomm_isog
      have hRK_eq : (Hom.ofIsogeny (variableChangeIsogeny 1
          (by rw [one_smul]; exact hLK_W))).pointMap R_Ω_L = R_Ω_K := by
        rw [pointMap_variableChangeIsogeny_one hLK_W]
        dsimp only [R_Ω_L, R_Ω_K]
        rw [pointCast_trans]
      calc (Hom.ofIsogeny ((ψ.map (algebraMap E K)).map (algebraMap K Ω))).pointMap R_Ω_K
          = (Hom.ofIsogeny ((ψ.map (algebraMap E K)).map (algebraMap K Ω))).pointMap
              ((Hom.ofIsogeny (variableChangeIsogeny 1
                (by rw [one_smul]; exact hLK_W))).pointMap R_Ω_L) := congrArg _ hRK_eq.symm
        _ = (Hom.ofIsogeny (((ψ.map (algebraMap E K)).map (algebraMap K Ω)).comp
              (variableChangeIsogeny 1 (by rw [one_smul]; exact hLK_W)))).pointMap R_Ω_L :=
            (pointMap_comp_isogeny _ _ _).symm
        _ = (Hom.ofIsogeny ((variableChangeIsogeny 1 (by rw [one_smul]; exact hLK_W')).comp
              (ψ_L.map (algebraMap L Ω)))).pointMap R_Ω_L :=
            congrArg (fun φ ↦ (Hom.ofIsogeny φ).pointMap R_Ω_L) hcomm_isog.symm
        _ = (Hom.ofIsogeny (variableChangeIsogeny 1 (by rw [one_smul]; exact hLK_W'))).pointMap
              ((Hom.ofIsogeny (ψ_L.map (algebraMap L Ω))).pointMap R_Ω_L) :=
            pointMap_comp_isogeny _ _ _
        _ = 0 := by rw [hψ_Ω_kill]; exact Hom.pointMap_zero _
    have hsm_KΩ_raw : C_K.map (algebraMap K Ω) •
        (veluCurve (W_E⁄K).toAffine Φ_sim).map (algebraMap K Ω) =
        (W'_E⁄K).map (algebraMap K Ω) := by
      dsimp only [W_E, W'_E]
      rw [WeierstrassCurve.map_variableChange, hCK]
    have hsm_KΩ : C_K.map (algebraMap K Ω) • veluCurve ((W_E⁄K).map (algebraMap K Ω)).toAffine
          (mapSubgroup (W_E⁄K) (algebraMap K Ω) Φ_sim) = (W'_E⁄K).map (algebraMap K Ω) := by
      rw [← veluCurve_map (W_E⁄K) (algebraMap K Ω) Φ_sim]
      exact hsm_KΩ_raw
    have hψK_velu : (ψ.map (algebraMap E K)).map (algebraMap K Ω) =
        (variableChangeIsogeny (C_K.map (algebraMap K Ω)) hsm_KΩ).comp
          (veluIsogeny ((W_E⁄K).map (algebraMap K Ω)).toAffine
            (mapSubgroup (W_E⁄K) (algebraMap K Ω) Φ_sim)) := by
      have hmp : (ψ.map (algebraMap E K)).map (algebraMap K Ω) =
          ((variableChangeIsogeny C_K hCK).comp (veluIsogeny (W_E⁄K).toAffine Φ_sim)).map
            (algebraMap K Ω) := congrArg (Isogeny.map · (algebraMap K Ω)) hψ_mapK
      have hvel := veluIsogeny_map (W_E⁄K) (algebraMap K Ω) Φ_sim
      have hvc := variableChangeIsogeny_map C_K hCK (algebraMap K Ω)
      have hV1 : (1 : VariableChange Ω) • (veluCurve (W_E⁄K).toAffine Φ_sim).map (algebraMap K Ω) =
          veluCurve ((W_E⁄K).map (algebraMap K Ω)).toAffine
            (mapSubgroup (W_E⁄K) (algebraMap K Ω) Φ_sim) := by
        rw [one_smul]; exact veluCurve_map (W_E⁄K) (algebraMap K Ω) Φ_sim
      have hcomb : (variableChangeIsogeny (C_K.map (algebraMap K Ω)) hsm_KΩ).comp
            (variableChangeIsogeny 1 hV1) =
          variableChangeIsogeny (C_K.map (algebraMap K Ω)) hsm_KΩ_raw := by
        rw [variableChangeIsogeny_comp]
        exact (variableChangeIsogeny_inj _ _ _ _).mpr (_root_.mul_one _)
      have hstep1 : (ψ.map (algebraMap E K)).map (algebraMap K Ω) =
          (variableChangeIsogeny (C_K.map (algebraMap K Ω)) hsm_KΩ_raw).comp
            ((veluIsogeny (W_E⁄K).toAffine Φ_sim).map (algebraMap K Ω)) := by
        rw [hmp, isogeny_comp_map_eq, hvc]
      have hstep2 : ((variableChangeIsogeny (C_K.map (algebraMap K Ω)) hsm_KΩ).comp
            (variableChangeIsogeny 1 hV1)).comp
              ((veluIsogeny (W_E⁄K).toAffine Φ_sim).map (algebraMap K Ω)) =
          (variableChangeIsogeny (C_K.map (algebraMap K Ω)) hsm_KΩ).comp
            (veluIsogeny ((W_E⁄K).map (algebraMap K Ω)).toAffine
              (mapSubgroup (W_E⁄K) (algebraMap K Ω) Φ_sim)) := by
        rw [Isogeny.comp_assoc, hvel]
      exact hstep1.trans
        ((congrArg (fun χ : Isogeny ((veluCurve (W_E⁄K).toAffine Φ_sim).map
            (algebraMap K Ω)).toAffine ((W'_E⁄K).map (algebraMap K Ω)).toAffine ↦
              χ.comp ((veluIsogeny (W_E⁄K).toAffine Φ_sim).map (algebraMap K Ω)))
            hcomb.symm).trans hstep2)
    have hmem_velu : Point.equivBaseChangeSelf ((W_E⁄K).map (algebraMap K Ω)).toAffine R_Ω_K ∈
        mapSubgroup (W_E⁄K) (algebraMap K Ω) Φ_sim := by
      let φ_velu := (variableChangeIsogeny (C_K.map (algebraMap K Ω)) hsm_KΩ).comp
        (veluIsogeny ((W_E⁄K).map (algebraMap K Ω)).toAffine
          (mapSubgroup (W_E⁄K) (algebraMap K Ω) Φ_sim))
      have hsk := isSeparable_and_ker_variableChangeIsogeny_comp_velu
        (mapSubgroup (W_E⁄K) (algebraMap K Ω) Φ_sim) (C_K.map (algebraMap K Ω)) hsm_KΩ
      have : Algebra.IsSeparable φ_velu.fieldPullback.fieldRange
          ((W_E⁄K).map (algebraMap K Ω)).toAffine.FunctionField := hsk.1
      have hφ_kill : (Hom.ofIsogeny φ_velu).pointMap R_Ω_K = 0 :=
        (congrArg (fun φ ↦ (Hom.ofIsogeny φ).pointMap R_Ω_K) hψK_velu.symm).trans hψK_kill
      exact hsk.2 ▸ (mem_ker_iff_toPointHom_eq_zero φ_velu _).mpr
        ((Hom.pointMap_ofIsogeny_eq_toPointHom φ_velu R_Ω_K).symm.trans hφ_kill)
    rw [mapSubgroup_zmultiples] at hmem_velu
    obtain ⟨n, hn⟩ := hmem_velu
    dsimp only at hn
    refine ⟨n, ?_⟩
    have hRK_n : n • (Q_sim.mapAlong (algebraMap K Ω) (algebraMap K Ω).injective) = R_Ω_K := by
      apply (Point.equivBaseChangeSelf ((W_E⁄K).map (algebraMap K Ω)).toAffine).injective
      rw [map_zsmul, hn]
    have := congrArg (pointCast hW_KΩ) hRK_n
    rw [map_zsmul] at this
    simpa only [R_Ω_K, pointCast_trans, pointCast_refl] using this
  have hordQ_sim_Ω : addOrderOf
      (pointCast hW_KΩ (Q_sim.mapAlong (algebraMap K Ω) (algebraMap K Ω).injective)) = q := by
    rw [addOrderOf_pointCast, ← pointMapAlongAddHom_apply]
    exact (addOrderOf_injective (pointMapAlongAddHom (W_E⁄K) (algebraMap K Ω))
      (pointMapAlongAddHom_injective (W_E⁄K) (algebraMap K Ω)) Q_sim).trans hordQ_sim
  obtain ⟨c₀, hc₀⟩ := exists_unit_zmod_smul_eq hq hordQ_sim_Ω hordR_Ω hR_Ω_ker
  let β_Ω : yOneSimCoordRing k M q →ₐ[k] Ω := (IsScalarTower.toAlgHom k K Ω).comp β_univ
  have hW_βΩ : yOneCurveOfAlgHom (β_Ω.comp (yOneSimForgetCoordHom k M q)) = W_E⁄Ω := by
    have h1 : yOneCurveOfAlgHom (β_Ω.comp (yOneSimForgetCoordHom k M q)) =
        (yOneCurveOfAlgHom (β_univ.comp (yOneSimForgetCoordHom k M q))).map (algebraMap K Ω) := by
      rw [AlgHom.comp_assoc]
      exact yOneCurveOfAlgHom_comp (β_univ.comp (yOneSimForgetCoordHom k M q))
        (IsScalarTower.toAlgHom k K Ω)
    rw [h1, hW_univ]; exact hW_KΩ
  let a''_Ω : Ω := algebraMap L Ω q2.a'
  let b''_Ω : Ω := algebraMap L Ω q2.b'
  have hW''_Ω : (tateNormalForm q2.a' q2.b').map (algebraMap L Ω) = tateNormalForm a''_Ω b''_Ω :=
    map_tateNormalForm q2.a' q2.b' (algebraMap L Ω)
  have : (tateNormalForm a''_Ω b''_Ω).IsElliptic := by rw [← hW''_Ω]; infer_instance
  have hCd_Ω' : C_diam_Ω • yOneCurveOfAlgHom (β_Ω.comp (yOneSimForgetCoordHom k M q)) =
      tateNormalForm a''_Ω b''_Ω := by
    rw [hW_βΩ, hCd_Ω, hW''_Ω]
  have hCu_Ω : (Point.addEquivVariableChange
      (yOneCurveOfAlgHom (β_Ω.comp (yOneSimForgetCoordHom k M q))) C_diam_Ω).symm
      (u_q.val.val • tateZeroPoint) =
      pointCast hCd_Ω'.symm (tateZeroPoint (a := a''_Ω) (b := b''_Ω)) := by
    let f_Ω := β_Ω.comp (yOneSimForgetCoordHom k M q)
    have : (yOneCurveOfAlgHom f_Ω).IsElliptic := isElliptic_yOneCurveOfAlgHom f_Ω
    have hmod_u : u_q.val.val ≡ q [MOD M] := by
      rw [← ZMod.natCast_eq_natCast_iff]; simp [u_q]
    have hsm : u_q.val.val • tateZeroPoint (a := f_Ω (yOneTateA k M)) (b := f_Ω (yOneTateB k M)) =
        q • tateZeroPoint :=
      nsmul_eq_of_modEq (addOrderOf_tateZeroPoint_yOneCurveOfAlgHom h4 hMk f_Ω) hmod_u
    change (Point.addEquivVariableChange (yOneCurveOfAlgHom f_Ω) C_diam_Ω).symm
        (u_q.val.val • tateZeroPoint (a := f_Ω (yOneTateA k M)) (b := f_Ω (yOneTateB k M))) = _
    rw [hsm]
    have hqP_Ω := congrArg (Point.mapAlong (algebraMap L Ω) (algebraMap L Ω).injective) hqP_L
    have haux : ∀ (V : WeierstrassCurve Ω) (e : V = (W_E⁄L).map (algebraMap L Ω))
        (h1 : C_diam_Ω • V = tateNormalForm a''_Ω b''_Ω),
        (Point.addEquivVariableChange V C_diam_Ω).symm
          (q • pointCast e.symm (P_L.mapAlong (algebraMap L Ω) (algebraMap L Ω).injective)) =
          pointCast h1.symm (tateZeroPoint (a := a''_Ω) (b := b''_Ω)) := by
      rintro _ rfl h1
      have hvc_map : C_diam_Ω • (W_E⁄L).map (algebraMap L Ω) =
          (C_diam • (W_E⁄L)).map (algebraMap L Ω) :=
        WeierstrassCurve.map_variableChange (W_E⁄L) C_diam (algebraMap L Ω)
      have hcomm : pointCast hvc_map.symm
            (((Point.addEquivVariableChange (W_E⁄L) C_diam).symm (q • P_L)).mapAlong
              (algebraMap L Ω) (algebraMap L Ω).injective) =
          (Point.addEquivVariableChange ((W_E⁄L).map (algebraMap L Ω)) C_diam_Ω).symm
            (q • P_L.mapAlong (algebraMap L Ω) (algebraMap L Ω).injective) := by
        have hns : q • P_L.mapAlong (algebraMap L Ω) (algebraMap L Ω).injective =
            (q • P_L).mapAlong (algebraMap L Ω) (algebraMap L Ω).injective := by
          rw [← pointMapAlongAddHom_apply, ← map_nsmul, pointMapAlongAddHom_apply]
        rw [hns]
        generalize q • P_L = T
        cases T with
        | zero =>
          change pointCast hvc_map.symm
              (((Point.addEquivVariableChange (W_E⁄L) C_diam).symm 0).mapAlong _ _) =
            (Point.addEquivVariableChange ((W_E⁄L).map (algebraMap L Ω)) C_diam_Ω).symm
              ((0 : (W_E⁄L).toAffine.Point).mapAlong _ _)
          rw [map_zero, Point.mapAlong_zero, Point.mapAlong_zero, map_zero, map_zero]
        | some x y hxy =>
          rw [Point.coe_addEquivVariableChange_symm, Point.equivVariableChange_symm_some,
            Point.mapAlong_some, Point.mapAlong_some, pointCast_some,
            Point.coe_addEquivVariableChange_symm, Point.equivVariableChange_symm_some]
          have hinv : (C_diam.map (algebraMap L Ω))⁻¹ = C_diam⁻¹.map (algebraMap L Ω) :=
            (map_inv (VariableChange.mapHom (algebraMap L Ω)) C_diam).symm
          dsimp only [C_diam_Ω]
          simp only [hinv, VariableChange.map_u, VariableChange.map_r, VariableChange.map_s,
            VariableChange.map_t, Units.coe_map, MonoidHom.coe_ofClass, map_add, map_mul, map_pow]
      have hqP_Ω' : ((Point.addEquivVariableChange (W_E⁄L) C_diam).symm (q • P_L)).mapAlong
            (algebraMap L Ω) (algebraMap L Ω).injective =
          (pointCast hCd.symm (tateZeroPoint (a := q2.a') (b := q2.b'))).mapAlong
            (algebraMap L Ω) (algebraMap L Ω).injective := hqP_Ω
      rw [pointCast_refl, ← hcomm, hqP_Ω', pointCast_mapAlong,
        tateZeroPoint_mapAlong_eq (algebraMap L Ω) rfl rfl, pointCast_trans, pointCast_trans]
    have hW_βLΩ : yOneCurveOfAlgHom f_Ω = (W_E⁄L).map (algebraMap L Ω) := hW_βΩ.trans hW_LΩ.symm
    have hpt0 : pointCast hW_βLΩ.symm (P_L.mapAlong (algebraMap L Ω) (algebraMap L Ω).injective) =
        tateZeroPoint (a := f_Ω (yOneTateA k M)) (b := f_Ω (yOneTateB k M)) := by
      have hW_E_L : W_E⁄L = tateNormalForm (algebraMap E L a) (algebraMap E L b) := by
        change (tateNormalForm a b).map (algebraMap E L) = _; rw [map_tateNormalForm]
      have : (tateNormalForm (algebraMap E L a) (algebraMap E L b)).IsElliptic := by
        rw [← hW_E_L]; infer_instance
      have h1 : P_L = pointCast hW_E_L.symm
          (tateZeroPoint (a := algebraMap E L a) (b := algebraMap E L b)) :=
        tateZeroPoint_mapAlong_eq (algebraMap E L) rfl rfl
      have hW_tate : tateNormalForm (algebraMap L Ω (algebraMap E L a))
          (algebraMap L Ω (algebraMap E L b)) = yOneCurveOfAlgHom f_Ω := by
        rw [hW_βLΩ, hW_E_L]
        exact (map_tateNormalForm (algebraMap E L a) (algebraMap E L b) (algebraMap L Ω)).symm
      have ha : algebraMap L Ω (algebraMap E L a) = f_Ω (yOneTateA k M) := by
        simpa [yOneCurveOfAlgHom_a₁, tateNormalForm_a₁] using
          congrArg WeierstrassCurve.a₁ hW_tate
      have hb : algebraMap L Ω (algebraMap E L b) = f_Ω (yOneTateB k M) := by
        simpa [yOneCurveOfAlgHom_a₃, tateNormalForm_a₃] using
          congrArg WeierstrassCurve.a₃ hW_tate
      rw [h1, pointCast_mapAlong, tateZeroPoint_mapAlong_eq (algebraMap L Ω) ha hb,
        pointCast_trans, pointCast_trans, pointCast_refl]
    exact (congrArg
      (fun P ↦ (Point.addEquivVariableChange (yOneCurveOfAlgHom f_Ω) C_diam_Ω).symm (q • P))
      hpt0).symm.trans (haux (yOneCurveOfAlgHom f_Ω) hW_βLΩ hCd_Ω')
  obtain ⟨hW_diam, hQ_diam⟩ := yOneSimDiamond_tate h4 hMk hqk β_Ω u_q C_diam_Ω hCd_Ω' hCu_Ω
  have hord_tate'' : addOrderOf (tateZeroPoint (a := a''_Ω) (b := b''_Ω)) = M := by
    have h1 := addOrderOf_tateZeroPoint_yOneCurveOfAlgHom h4 hMk
      ((β_Ω.comp (yOneSimDiamondCoordAut k M q h4 u_q).toAlgHom).comp
        (yOneSimForgetCoordHom k M q))
    have hpt : pointCast hW_diam (tateZeroPoint
        (a := ((β_Ω.comp (yOneSimDiamondCoordAut k M q h4 u_q).toAlgHom).comp
          (yOneSimForgetCoordHom k M q)) (yOneTateA k M))
        (b := ((β_Ω.comp (yOneSimDiamondCoordAut k M q h4 u_q).toAlgHom).comp
          (yOneSimForgetCoordHom k M q)) (yOneTateB k M))) =
        tateZeroPoint (a := a''_Ω) (b := b''_Ω) := by
      rw [tateZeroPoint_eq, tateZeroPoint_eq, pointCast_some]
    rw [← hpt, addOrderOf_pointCast]
    exact h1
  let Q''_tate : (tateNormalForm a''_Ω b''_Ω).toAffine.Point := pointCast hW''_Ω Q'_Ω
  have hord_Q'' : addOrderOf Q''_tate = q := by rw [addOrderOf_pointCast, hordQ'_Ω]
  have huniq_Ω :=
    existsUnique_yOneSimAlgHom_of_tate (k := k) (K := Ω) h4 hMk hqk hord_tate'' hord_Q''
  have hW'_E_L : W'_E⁄L = tateNormalForm (algebraMap E L a') (algebraMap E L b') := by
    change (tateNormalForm a' b').map (algebraMap E L) = _; rw [map_tateNormalForm]
  refine ⟨c₀, huniq_Ω.unique ?_ ?_⟩
  · have hW1 : yOneCurveOfAlgHom ((β.comp α).comp (yOneSimForgetCoordHom k M q)) =
        tateNormalForm a''_Ω b''_Ω := by
      have hmap : yOneCurveOfAlgHom ((β.comp α).comp (yOneSimForgetCoordHom k M q)) =
          (yOneCurveOfAlgHom (α.comp (yOneSimForgetCoordHom k M q))).map β.toRingHom := by
        rw [AlgHom.comp_assoc]
        exact yOneCurveOfAlgHom_comp (α.comp (yOneSimForgetCoordHom k M q)) β
      rw [hmap, hα_W, ← hW'_E_L]
      exact hW'_β_eq.trans hW''_Ω
    refine ⟨hW1, ?_⟩
    have hcomp' := yOneSimPointOfAlgHom_mapAlong h4 hMk α β
    have hQ_back : Q'_L = pointCast (hα_W.trans hW'_E_L.symm) (yOneSimPointOfAlgHom hMk α) := by
      rw [← pointCast_trans hα_W hW'_E_L.symm, hα_Q, pointCast_trans, pointCast_refl]
    have hQ_back' : Q'_L.mapAlong β.toRingHom β.toRingHom.injective =
        pointCast (congrArg (WeierstrassCurve.map · β.toRingHom) (hα_W.trans hW'_E_L.symm))
          ((yOneSimPointOfAlgHom hMk α).mapAlong β.toRingHom β.toRingHom.injective) :=
      (congrArg (Point.mapAlong β.toRingHom β.toRingHom.injective) hQ_back).trans
        (pointCast_mapAlong (hα_W.trans hW'_E_L.symm) β.toRingHom _)
    dsimp only [Q''_tate, Q'_Ω]
    rw [hQ_back', pointCast_trans, pointCast_trans, hcomp', pointCast_trans]
  · have hdeck_fg : (yOneSimDeckCoordAut k M q h4 hqk c₀).toAlgHom.comp
        (yOneSimForgetCoordHom k M q) = yOneSimForgetCoordHom k M q :=
      AlgHom.ext fun a ↦ yOneSimDeckCoordAut_forget k M q h4 hqk c₀ a
    have hW2 : yOneCurveOfAlgHom
        (((β_Ω.comp (yOneSimDiamondCoordAut k M q h4 u_q).toAlgHom).comp
          (yOneSimDeckCoordAut k M q h4 hqk c₀).toAlgHom).comp
            (yOneSimForgetCoordHom k M q)) = tateNormalForm a''_Ω b''_Ω := by
      rw [AlgHom.comp_assoc, hdeck_fg]; exact hW_diam
    refine ⟨hW2, ?_⟩
    have hdeck := yOneSimPointOfAlgHom_comp_deck h4 hMk hqk
      (β_Ω.comp (yOneSimDiamondCoordAut k M q h4 u_q).toAlgHom) c₀
    have hWdeck : yOneCurveOfAlgHom
          (((β_Ω.comp (yOneSimDiamondCoordAut k M q h4 u_q).toAlgHom).comp
            (yOneSimDeckCoordAut k M q h4 hqk c₀).toAlgHom).comp
              (yOneSimForgetCoordHom k M q)) =
        yOneCurveOfAlgHom
          ((β_Ω.comp (yOneSimDiamondCoordAut k M q h4 u_q).toAlgHom).comp
            (yOneSimForgetCoordHom k M q)) := by
      rw [AlgHom.comp_assoc, hdeck_fg]
    rw [← pointCast_trans hWdeck hW_diam, hdeck, map_nsmul, hQ_diam]
    have hQ_Ω : pointCast hW_βΩ (yOneSimPointOfAlgHom hMk β_Ω) =
        pointCast hW_KΩ (Q_sim.mapAlong (algebraMap K Ω) (algebraMap K Ω).injective) := by
      have h1_raw := yOneSimPointOfAlgHom_mapAlong h4 hMk β_univ (IsScalarTower.toAlgHom k K Ω)
      have h1 : (yOneSimPointOfAlgHom hMk β_univ).mapAlong (algebraMap K Ω)
            (algebraMap K Ω).injective =
          pointCast (by
            change yOneCurveOfAlgHom (β_Ω.comp (yOneSimForgetCoordHom k M q)) =
              (yOneCurveOfAlgHom (β_univ.comp (yOneSimForgetCoordHom k M q))).map (algebraMap K Ω)
            rw [hW_βΩ, hW_univ]; exact hW_KΩ.symm)
            (yOneSimPointOfAlgHom hMk β_Ω) := h1_raw
      have h2 : Q_sim.mapAlong (algebraMap K Ω) (algebraMap K Ω).injective =
          pointCast (congrArg (WeierstrassCurve.map · (algebraMap K Ω)) hW_univ)
            ((yOneSimPointOfAlgHom hMk β_univ).mapAlong (algebraMap K Ω)
              (algebraMap K Ω).injective) := by
        rw [hQ_sim_eq, pointCast_mapAlong]
      rw [h2, h1, pointCast_trans, pointCast_trans]
    have haux : ∀ (V : WeierstrassCurve Ω) (e : V = W_E⁄Ω)
        (hC : C_diam_Ω • V = tateNormalForm a''_Ω b''_Ω) (T : V.toAffine.Point),
        c₀.val.val • pointCast hC ((Point.addEquivVariableChange V C_diam_Ω).symm T) =
          pointCast (hCd_Ω.trans hW''_Ω)
            ((Point.addEquivVariableChange (W_E⁄Ω) C_diam_Ω).symm
              (c₀.val.val • pointCast e T)) := by
      rintro _ rfl hC T; rw [map_nsmul, map_nsmul]; rfl
    rw [haux _ hW_βΩ hCd_Ω' _, hQ_Ω, hc₀]
    dsimp only [R_Ω, Q''_tate]
    rw [AddEquiv.symm_apply_apply, pointCast_trans, pointCast_trans]

/-- Square identity `w_hom (w_hom x) = yOneHeckeDiamondAut u_q x` proved over an abstract
extension `Ω / L` carrying `β : L →ₐ[k] Ω` extending `(algebraMap L Ω) ∘ αf`. -/
private theorem heckeDualLift_sq_eq_diamond {k L Ω : Type} [Field k] [Field L] [Field Ω]
    [Algebra k L] [Algebra k Ω] [Algebra L Ω] [DecidableEq L]
    {M q : ℕ} [NeZero M] [NeZero q] (h4 : 4 ≤ M) (hq : q.Prime) (hqM : ¬ q ∣ M)
    (hMk : IsUnit (M : k)) (hqk : IsUnit (q : k))
    [IsDomain (Y1Ring k M)] [IsDomain (yOneSimCoordRing k M q)]
    [DecidableEq (yOneHeckeField k M q h4 hqk)] [DecidableEq (yOneSimFuncField k M q)]
    [Algebra (yOneSimFuncField k M q) L]
    [Algebra (yOneSimFuncField k M q) Ω]
    [IsScalarTower k (yOneSimFuncField k M q) L]
    [IsScalarTower k (yOneSimFuncField k M q) Ω]
    (hEKL : (algebraMap (yOneSimFuncField k M q) L).comp
      (algebraMap (yOneHeckeField k M q h4 hqk) (yOneSimFuncField k M q)) =
      algebraMap (yOneHeckeField k M q h4 hqk) L)
    (hELΩ : (algebraMap L Ω).comp (algebraMap (yOneHeckeField k M q h4 hqk) L) =
      algebraMap (yOneHeckeField k M q h4 hqk) Ω)
    (hEKΩ : (algebraMap (yOneSimFuncField k M q) Ω).comp
      (algebraMap (yOneHeckeField k M q h4 hqk) (yOneSimFuncField k M q)) =
      algebraMap (yOneHeckeField k M q h4 hqk) Ω)
    [IsSepClosed L] [IsSepClosed Ω]
    (d : HeckeVeluQuotient k M q h4 hq hqM hMk hqk)
    {Q'_L : ((tateNormalForm d.a' d.b')⁄L).toAffine.Point}
    (hordQ'_L : addOrderOf Q'_L = q)
    [Finite (AddSubgroup.zmultiples
      (Point.equivBaseChangeSelf ((tateNormalForm d.a' d.b')⁄L).toAffine Q'_L))]
    (hgenQ'_L : AddSubgroup.zmultiples (Point.equivBaseChangeSelf _ Q'_L) =
      (d.ψ.map (algebraMap (yOneHeckeField k M q h4 hqk) L)).dual.ker)
    {α : yOneSimCoordRing k M q →ₐ[k] L}
    (hα_W : yOneCurveOfAlgHom (α.comp (yOneSimForgetCoordHom k M q)) =
      tateNormalForm (algebraMap (yOneHeckeField k M q h4 hqk) L d.a')
        (algebraMap (yOneHeckeField k M q h4 hqk) L d.b'))
    (hα_Q : pointCast hα_W (yOneSimPointOfAlgHom hMk α) =
      pointCast (by change (tateNormalForm d.a' d.b').map _ = _; rw [map_tateNormalForm]) Q'_L)
    (αf : yOneSimFuncField k M q →ₐ[k] L)
    (hαf_alg : ∀ b, αf (algebraMap (yOneSimCoordRing k M q) (yOneSimFuncField k M q) b) = α b)
    (w_hom : yOneHeckeField k M q h4 hqk →ₐ[k] yOneHeckeField k M q h4 hqk)
    (hw_map : ∀ x, algebraMap (yOneHeckeField k M q h4 hqk) L (w_hom x) =
      αf (algebraMap (yOneHeckeField k M q h4 hqk) (yOneSimFuncField k M q) x))
    (hwa : w_hom (heckeUnivA k M q h4 hMk hqk) = d.a')
    (hwb : w_hom (heckeUnivB k M q h4 hMk hqk) = d.b')
    (β : L →ₐ[k] Ω)
    (hβ_comp : β.toRingHom.comp (algebraMap (yOneSimFuncField k M q) L) =
      (algebraMap L Ω).comp αf.toRingHom) :
    ∀ x : yOneHeckeField k M q h4 hqk,
      w_hom (w_hom x) = yOneHeckeDiamondAut k M q h4 hqk
        (ZMod.unitOfCoprime q (hq.coprime_iff_not_dvd.mpr hqM)) x := by
  let B := yOneSimCoordRing k M q
  let K := yOneSimFuncField k M q
  let E := yOneHeckeField k M q h4 hqk
  let u_q := ZMod.unitOfCoprime q (hq.coprime_iff_not_dvd.mpr hqM)
  obtain ⟨c₀, hβα_eq⟩ := dualLift_sq_aux (E := E) (K := K) (L := L) (Ω := Ω) hEKL hELΩ hEKΩ
    h4 hq hqM hMk hqk d.ψ d.ψ_deg d.hordQ_sim (IsScalarTower.toAlgHom k B K)
    (heckeUnivCurve_eq_yOneCurve k M q h4 hMk hqk) d.hQ_sim_eq d.veluChange d.hCK d.ψ_mapK
    hordQ'_L hgenQ'_L (heckeDoubleQuotient (L := L) d hordQ'_L) hα_W hα_Q αf β hβ_comp
    (q2_eq_diamond_of_dual_ker (L := L) h4 hq hqM hMk hqk d hordQ'_L hgenQ'_L)
    (heckeDualLift_veluTate_eq_q2 (L := L) h4 hq hqM hMk hqk d hordQ'_L hα_W hα_Q αf hαf_alg
      w_hom hw_map hwa hwb)
  have hβαf_eq : ∀ z : K, β (αf z) =
      algebraMap K Ω (yOneSimDiamondFuncAut k M q h4 u_q
        (yOneSimDeckFuncAut k M q h4 hqk c₀ z)) := by
    have hring : β.toRingHom.comp αf.toRingHom =
        ((algebraMap K Ω).comp (yOneSimDiamondFuncAut k M q h4 u_q).toRingHom).comp
          (yOneSimDeckFuncAut k M q h4 hqk c₀).toRingHom := by
      refine IsFractionRing.ringHom_ext (A := B) fun b ↦ ?_
      change β (αf (algebraMap B K b)) =
        algebraMap K Ω (yOneSimDiamondFuncAut k M q h4 u_q
          (yOneSimDeckFuncAut k M q h4 hqk c₀ (algebraMap B K b)))
      rw [hαf_alg, yOneSimDeckFuncAut_algebraMap, yOneSimDiamondFuncAut_algebraMap]
      exact AlgHom.congr_fun hβα_eq b
    exact fun z ↦ RingHom.congr_fun hring z
  intro x
  apply (algebraMap E Ω).injective
  have hLHS : algebraMap E Ω (w_hom (w_hom x)) = β (αf (algebraMap E K x)) := by
    rw [← RingHom.congr_fun hELΩ (w_hom (w_hom x))]
    change algebraMap L Ω (algebraMap E L (w_hom (w_hom x))) = _
    rw [hw_map, ← hw_map x]
    have h1 := RingHom.congr_fun hβ_comp (algebraMap E K (w_hom x))
    change algebraMap L Ω (αf (algebraMap E K (w_hom x))) = β (algebraMap E L (w_hom x))
    rw [← RingHom.congr_fun hEKL (w_hom x)]
    exact h1.symm
  rw [hLHS, hβαf_eq (algebraMap E K x)]
  have hfix : yOneSimDeckFuncAut k M q h4 hqk c₀ (algebraMap E K x) = algebraMap E K x :=
    (mem_yOneHeckeField_iff k M q h4 hqk x.1).mp x.2 c₀
  rw [hfix, ← RingHom.congr_fun hEKΩ]
  exact (congrArg (algebraMap K Ω) (coe_yOneHeckeDiamondAut k M q h4 hqk u_q x)).symm

/-- Bundled algebraic Hecke correspondence data over `k` constructed from Vélu quotients and
dual isogenies. -/
private structure HeckeSpanCore (k : Type) [Field k] (M q : ℕ) [NeZero M] [NeZero q]
    (h4 : 4 ≤ M) (hq : q.Prime) (hqM : ¬ q ∣ M) (hMk : IsUnit (M : k)) (hqk : IsUnit (q : k))
    [IsDomain (Y1Ring k M)] [IsDomain (yOneSimCoordRing k M q)] where
  ι₂ : Y1Field k M →ₐ[k] yOneHeckeField k M q h4 hqk
  w : yOneHeckeField k M q h4 hqk ≃ₐ[k] yOneHeckeField k M q h4 hqk
  w_comp_first : w.toAlgHom.comp (heckeFirstMap k M q h4 hMk hqk) = ι₂
  w_comp_second : w.toAlgHom.comp ι₂ =
    (heckeFirstMap k M q h4 hMk hqk).comp
      (yOneDiamondAlgAut k M h4 (ZMod.unitOfCoprime q (hq.coprime_iff_not_dvd.mpr hqM))).toAlgHom
  w_sq : w * w =
    yOneHeckeDiamondAut k M q h4 hqk (ZMod.unitOfCoprime q (hq.coprime_iff_not_dvd.mpr hqM))

/-- Intermediate lifted dual-isogeny data over an abstract separable closure `L` of
`yOneSimFuncField k M q`. -/
private structure HeckeDualLiftStep (k L : Type) [Field k] [Field L] [Algebra k L]
    (M q : ℕ) [NeZero M] [NeZero q] (h4 : 4 ≤ M) (hq : q.Prime) (hqM : ¬ q ∣ M)
    (hMk : IsUnit (M : k)) (hqk : IsUnit (q : k))
    [IsDomain (Y1Ring k M)] [IsDomain (yOneSimCoordRing k M q)]
    [DecidableEq (yOneHeckeField k M q h4 hqk)] [DecidableEq (yOneSimFuncField k M q)]
    [Algebra (yOneSimFuncField k M q) L] [DecidableEq L] where
  d : HeckeVeluQuotient k M q h4 hq hqM hMk hqk
  Q'_L : ((tateNormalForm d.a' d.b')⁄L).toAffine.Point
  hordQ'_L : addOrderOf Q'_L = q
  hgenQ'_L : AddSubgroup.zmultiples (Point.equivBaseChangeSelf _ Q'_L) =
    (d.ψ.map (algebraMap (yOneHeckeField k M q h4 hqk) L)).dual.ker
  ι₂ : Y1Field k M →ₐ[k] yOneHeckeField k M q h4 hqk
  α : yOneSimCoordRing k M q →ₐ[k] L
  hα_W : yOneCurveOfAlgHom (α.comp (yOneSimForgetCoordHom k M q)) =
    tateNormalForm (algebraMap (yOneHeckeField k M q h4 hqk) L d.a')
      (algebraMap (yOneHeckeField k M q h4 hqk) L d.b')
  hα_Q : pointCast hα_W (yOneSimPointOfAlgHom hMk α) =
    pointCast (by change (tateNormalForm d.a' d.b').map _ = _; rw [map_tateNormalForm]) Q'_L
  αf : yOneSimFuncField k M q →ₐ[k] L
  hαf_alg : ∀ b, αf (algebraMap (yOneSimCoordRing k M q) (yOneSimFuncField k M q) b) = α b
  w_hom : yOneHeckeField k M q h4 hqk →ₐ[k] yOneHeckeField k M q h4 hqk
  hw_map : ∀ x, algebraMap (yOneHeckeField k M q h4 hqk) L (w_hom x) =
    αf (algebraMap (yOneHeckeField k M q h4 hqk) (yOneSimFuncField k M q) x)
  hw_first : w_hom.comp (heckeFirstMap k M q h4 hMk hqk) = ι₂
  hwa : w_hom (heckeUnivA k M q h4 hMk hqk) = d.a'
  hwb : w_hom (heckeUnivB k M q h4 hMk hqk) = d.b'

private theorem nonempty_heckeDualLiftStep (k L : Type) [Field k] [Field L] [Algebra k L]
    [DecidableEq L] (M q : ℕ) [NeZero M] [NeZero q] (h4 : 4 ≤ M) (hq : q.Prime) (hqM : ¬ q ∣ M)
    (hMk : IsUnit (M : k)) (hqk : IsUnit (q : k))
    [IsDomain (Y1Ring k M)] [IsDomain (yOneSimCoordRing k M q)]
    [DecidableEq (yOneHeckeField k M q h4 hqk)] [DecidableEq (yOneSimFuncField k M q)]
    [Algebra (yOneSimFuncField k M q) L] [IsScalarTower k (yOneSimFuncField k M q) L]
    [IsSepClosure (yOneSimFuncField k M q) L] [IsSepClosed L]
    (hF : IsFunctionField k (Y1Field k M)) :
    Nonempty (HeckeDualLiftStep k L M q h4 hq hqM hMk hqk) := by
  classical
  let A := Y1Ring k M
  let B := yOneSimCoordRing k M q
  let F := Y1Field k M
  let K := yOneSimFuncField k M q
  let E := yOneHeckeField k M q h4 hqk
  let ι₁ : F →ₐ[k] E := heckeFirstMap k M q h4 hMk hqk
  have : IsGalois E K := isGalois_yOneHeckeField k M q h4 hqk
  let d := buildHeckeVeluQuotient k M q h4 hq hqM hMk hqk
  have : IsGalois E L := isGalois_of_isSepClosure (E := E) (K := K) (L := L)
  have hqL : (q : L) ≠ 0 := (by simpa [map_natCast] using hqk.map (algebraMap k L) :
    IsUnit (q : L)).ne_zero
  let ψ_L := d.ψ.map (algebraMap E L)
  have hψ_L_deg : ψ_L.degree = q := by
    calc ψ_L.degree = (Hom.ofIsogeny ψ_L).degree := (Hom.degree_ofIsogeny ψ_L).symm
      _ = ((Hom.ofIsogeny d.ψ).map (algebraMap E L)).degree := by rw [Hom.ofIsogeny_map]
      _ = (Hom.ofIsogeny d.ψ).degree := Hom.degree_map _ _
      _ = d.ψ.degree := Hom.degree_ofIsogeny d.ψ
      _ = q := d.ψ_deg
  obtain ⟨Q'_L, hordQ'_L, hgenQ'_L⟩ := exists_gen_dual_ker ψ_L hq hqL hψ_L_deg
  have hj₂_inj : Function.Injective d.j₂ :=
    heckeVeluQuotient_j₂_injective (L := L) h4 hq hqM hMk hqk hF d hordQ'_L hgenQ'_L
  let ι₂ : F →ₐ[k] E := IsFractionRing.liftAlgHom (g := d.j₂) hj₂_inj
  have hι₂_alg : ∀ a : A, ι₂ (algebraMap A F a) = d.j₂ a := fun a ↦
    IsFractionRing.lift_algebraMap (g := d.j₂.toRingHom) hj₂_inj a
  have hW'_E_L : (tateNormalForm d.a' d.b')⁄L =
      tateNormalForm (algebraMap E L d.a') (algebraMap E L d.b') := by
    change (tateNormalForm d.a' d.b').map (algebraMap E L) = _; rw [map_tateNormalForm]
  have : (tateNormalForm (algebraMap E L d.a') (algebraMap E L d.b')).IsElliptic := by
    rw [← hW'_E_L]; infer_instance
  have hord'_L : addOrderOf (tateZeroPoint (a := algebraMap E L d.a')
      (b := algebraMap E L d.b')) = M :=
    addOrderOf_tateZeroPoint_baseChange (E := E) (L := L) d.hord'
  have hord_Qt : addOrderOf (pointCast hW'_E_L Q'_L) = q :=
    (AddEquiv.addOrderOf_eq (pointCast hW'_E_L) Q'_L).trans hordQ'_L
  obtain ⟨α, ⟨hα_W, hα_Q⟩, -⟩ :=
    existsUnique_yOneSimAlgHom_of_tate (k := k) (K := L) h4 hMk hqk hord'_L hord_Qt
  have hα_forget : α.comp (yOneSimForgetCoordHom k M q) =
      (IsScalarTower.toAlgHom k E L).comp d.j₂ := by
    refine y1Ring_algHom_ext hMk ?_ ?_
    · have ha := congrArg WeierstrassCurve.a₁ hα_W
      simpa only [yOneCurveOfAlgHom_a₁, tateNormalForm_a₁, AlgHom.comp_apply,
        IsScalarTower.coe_toAlgHom', d.j₂_a] using ha
    · have hb := congrArg WeierstrassCurve.a₃ hα_W
      simpa only [yOneCurveOfAlgHom_a₃, tateNormalForm_a₃, AlgHom.comp_apply,
        IsScalarTower.coe_toAlgHom', d.j₂_b] using hb
  have hα_inj : Function.Injective α :=
    algHom_injective_of_finite_comp (yOneSimForgetCoordHom k M q)
      (finite_yOneSimForgetCoordHom k M q hMk) d.j₂ hj₂_inj α hα_forget
  let αf : K →ₐ[k] L := IsFractionRing.liftAlgHom (g := α) hα_inj
  have hαf_alg : ∀ b : B, αf (algebraMap B K b) = α b := fun b ↦
    IsFractionRing.lift_algebraMap (g := α.toRingHom) hα_inj b
  have hαf_gal := heckeDualLift_galois_fixed (L := L) h4 hq hqM hMk hqk d hordQ'_L hgenQ'_L
    hα_W hα_Q hα_forget αf hαf_alg
  obtain ⟨w_hom, hw_map⟩ := descendAlgHomOfGaloisFixed (k := k) (E := E) (K := K) (L := L)
    αf hαf_gal
  have hw_first : w_hom.comp ι₁ = ι₂ := by
    have hring : (w_hom.comp ι₁).toRingHom = ι₂.toRingHom := by
      refine IsFractionRing.ringHom_ext (A := A) fun a ↦ ?_
      apply (algebraMap E L).injective
      change algebraMap E L (w_hom (ι₁ (algebraMap A F a))) =
        algebraMap E L (ι₂ (algebraMap A F a))
      rw [hw_map, hι₂_alg]
      change αf (ι₁ (algebraMap A F a) : K) = algebraMap E L (d.j₂ a)
      rw [coe_heckeFirstMap, yOneSimForgetFieldHom_algebraMap, hαf_alg]
      exact AlgHom.congr_fun hα_forget a
    exact AlgHom.ext fun x ↦ RingHom.congr_fun hring x
  have hwa : w_hom (heckeUnivA k M q h4 hMk hqk) = d.a' := by
    rw [heckeUnivA_eq]
    have h := AlgHom.congr_fun hw_first (algebraMap A F (yOneTateA k M))
    exact h.trans ((hι₂_alg (yOneTateA k M)).trans d.j₂_a)
  have hwb : w_hom (heckeUnivB k M q h4 hMk hqk) = d.b' := by
    rw [heckeUnivB_eq]
    have h := AlgHom.congr_fun hw_first (algebraMap A F (yOneTateB k M))
    exact h.trans ((hι₂_alg (yOneTateB k M)).trans d.j₂_b)
  exact ⟨{
    d := d, Q'_L := Q'_L, hordQ'_L := hordQ'_L, hgenQ'_L := hgenQ'_L, ι₂ := ι₂
    α := α, hα_W := hα_W, hα_Q := hα_Q, αf := αf, hαf_alg := hαf_alg
    w_hom := w_hom, hw_map := hw_map, hw_first := hw_first, hwa := hwa, hwb := hwb }⟩

private theorem nonempty_heckeSpanCore_of_lift (k L : Type) [Field k] [Field L] [Algebra k L]
    [DecidableEq L] (M q : ℕ) [NeZero M] [NeZero q] (h4 : 4 ≤ M) (hq : q.Prime) (hqM : ¬ q ∣ M)
    (hMk : IsUnit (M : k)) (hqk : IsUnit (q : k))
    [IsDomain (Y1Ring k M)] [IsDomain (yOneSimCoordRing k M q)]
    [DecidableEq (yOneHeckeField k M q h4 hqk)] [DecidableEq (yOneSimFuncField k M q)]
    [Algebra (yOneSimFuncField k M q) L] [IsScalarTower k (yOneSimFuncField k M q) L]
    [IsSepClosure (yOneSimFuncField k M q) L] [IsSepClosed L]
    (l : HeckeDualLiftStep k L M q h4 hq hqM hMk hqk) :
    Nonempty (HeckeSpanCore k M q h4 hq hqM hMk hqk) := by
  classical
  let K := yOneSimFuncField k M q
  let E := yOneHeckeField k M q h4 hqk
  let ι₁ := heckeFirstMap k M q h4 hMk hqk
  let u_q : (ZMod M)ˣ := ZMod.unitOfCoprime q (hq.coprime_iff_not_dvd.mpr hqM)
  have : Finite (AddSubgroup.zmultiples
      (Point.equivBaseChangeSelf ((tateNormalForm l.d.a' l.d.b')⁄L).toAffine l.Q'_L)) := by
    have hord1 : addOrderOf (Point.equivBaseChangeSelf
        ((tateNormalForm l.d.a' l.d.b')⁄L).toAffine l.Q'_L) = q :=
      (AddEquiv.addOrderOf_eq _ l.Q'_L).trans l.hordQ'_L
    exact Nat.finite_of_card_ne_zero (by rw [Nat.card_zmultiples, hord1]; exact hq.ne_zero)
  let Ω := AlgebraicClosure L
  obtain ⟨β, hβ_comp⟩ := extend_to_algClosure_algHom (k := k) (K := K) (L := L) l.αf
  have hw_sq_pt := heckeDualLift_sq_eq_diamond (L := L) (Ω := Ω) h4 hq hqM hMk hqk
    rfl (IsScalarTower.algebraMap_eq E L Ω).symm (IsScalarTower.algebraMap_eq E K Ω).symm
    l.d l.hordQ'_L l.hgenQ'_L l.hα_W l.hα_Q l.αf l.hαf_alg l.w_hom l.hw_map l.hwa l.hwb β hβ_comp
  have hw_second : l.w_hom.comp l.ι₂ = ι₁.comp (yOneDiamondAlgAut k M h4 u_q).toAlgHom := by
    refine AlgHom.ext fun x ↦ ?_
    change l.w_hom (l.ι₂ x) = ι₁ (yOneDiamondAlgAut k M h4 u_q x)
    rw [← AlgHom.congr_fun l.hw_first x]
    change l.w_hom (l.w_hom (ι₁ x)) = _
    rw [hw_sq_pt (ι₁ x)]
    exact AlgHom.congr_fun (yOneHeckeDiamondAut_comp_heckeFirstMap k M q h4 hMk hqk u_q) x
  have hw_surj : Function.Surjective l.w_hom := fun y ↦
    ⟨l.w_hom ((yOneHeckeDiamondAut k M q h4 hqk u_q).symm y), by
      rw [hw_sq_pt, AlgEquiv.apply_symm_apply]⟩
  exact ⟨{
    ι₂ := l.ι₂
    w := AlgEquiv.ofBijective l.w_hom ⟨l.w_hom.injective, hw_surj⟩
    w_comp_first := l.hw_first
    w_comp_second := hw_second
    w_sq := AlgEquiv.ext hw_sq_pt }⟩

/-- Assemble `HeckeSpanCore` by instantiating `L = SeparableClosure K` and
`Ω = AlgebraicClosure L`. -/
private theorem nonempty_heckeSpanCore (k : Type) [Field k] (M q : ℕ) [NeZero M] [NeZero q]
    (h4 : 4 ≤ M) (hq : q.Prime) (hqM : ¬ q ∣ M) (hMk : IsUnit (M : k)) (hqk : IsUnit (q : k))
    [IsDomain (Y1Ring k M)] [IsDomain (yOneSimCoordRing k M q)]
    (hF : IsFunctionField k (Y1Field k M)) :
    Nonempty (HeckeSpanCore k M q h4 hq hqM hMk hqk) := by
  classical
  let K := yOneSimFuncField k M q
  let L := SeparableClosure K
  let : Algebra k L := ((algebraMap K L).comp (algebraMap k K)).toAlgebra
  have : IsScalarTower k K L := IsScalarTower.of_algebraMap_eq' rfl
  exact nonempty_heckeSpanCore_of_lift k L M q h4 hq hqM hMk hqk
    (Classical.choice (nonempty_heckeDualLiftStep k L M q h4 hq hqM hMk hqk hF))

private noncomputable def buildHeckeSpanCore (k : Type) [Field k] (M q : ℕ) [NeZero M] [NeZero q]
    (h4 : 4 ≤ M) (hq : q.Prime) (hqM : ¬ q ∣ M) (hMk : IsUnit (M : k)) (hqk : IsUnit (q : k))
    [IsDomain (Y1Ring k M)] [IsDomain (yOneSimCoordRing k M q)]
    (hF : IsFunctionField k (Y1Field k M)) :
    HeckeSpanCore k M q h4 hq hqM hMk hqk :=
  Classical.choice (nonempty_heckeSpanCore k M q h4 hq hqM hMk hqk hF)

/-! ### 2. Public Definitions and Core Identities Over an Arbitrary Field `k` -/

/-- **Second degeneracy map `ι₂ : Y1Field k M →ₐ[k] yOneHeckeField k M q`** induced by the
normalized Vélu quotient `(E_univ / ⟨Q_q⟩, φ(P_M))`. -/
noncomputable def heckeSecondMap (k : Type) [Field k] (M q : ℕ) [NeZero M] [NeZero q]
    (h4 : 4 ≤ M) (hq : q.Prime) (hqM : ¬ q ∣ M) (hMk : IsUnit (M : k)) (hqk : IsUnit (q : k))
    [IsDomain (Y1Ring k M)] [IsDomain (yOneSimCoordRing k M q)]
    (hF : IsFunctionField k (Y1Field k M)) :
    Y1Field k M →ₐ[k] yOneHeckeField k M q h4 hqk :=
  (buildHeckeSpanCore k M q h4 hq hqM hMk hqk hF).ι₂

/-- **Dual-isogeny automorphism `w_q : yOneHeckeField k M q ≃ₐ[k] yOneHeckeField k M q`** sending
`(E, P_M, ⟨Q_q⟩) ↦ (E / ⟨Q_q⟩, φ(P_M), ker(φ̂))`. -/
noncomputable def dualIsogenyAut (k : Type) [Field k] (M q : ℕ) [NeZero M] [NeZero q]
    (h4 : 4 ≤ M) (hq : q.Prime) (hqM : ¬ q ∣ M) (hMk : IsUnit (M : k)) (hqk : IsUnit (q : k))
    [IsDomain (Y1Ring k M)] [IsDomain (yOneSimCoordRing k M q)]
    (hF : IsFunctionField k (Y1Field k M)) :
    yOneHeckeField k M q h4 hqk ≃ₐ[k] yOneHeckeField k M q h4 hqk :=
  (buildHeckeSpanCore k M q h4 hq hqM hMk hqk hF).w

/-- First core identity: `w_q ∘ ι₁ = ι₂`. -/
theorem dualIsogenyAut_comp_first (k : Type) [Field k] (M q : ℕ) [NeZero M] [NeZero q]
    (h4 : 4 ≤ M) (hq : q.Prime) (hqM : ¬ q ∣ M) (hMk : IsUnit (M : k)) (hqk : IsUnit (q : k))
    [IsDomain (Y1Ring k M)] [IsDomain (yOneSimCoordRing k M q)]
    (hF : IsFunctionField k (Y1Field k M)) :
    (dualIsogenyAut k M q h4 hq hqM hMk hqk hF).toAlgHom.comp
        (heckeFirstMap k M q h4 hMk hqk) =
      heckeSecondMap k M q h4 hq hqM hMk hqk hF :=
  (buildHeckeSpanCore k M q h4 hq hqM hMk hqk hF).w_comp_first

/-- Second core identity: `w_q ∘ ι₂ = ι₁ ∘ ⟨q⟩`. -/
theorem dualIsogenyAut_comp_second (k : Type) [Field k] (M q : ℕ) [NeZero M] [NeZero q]
    (h4 : 4 ≤ M) (hq : q.Prime) (hqM : ¬ q ∣ M) (hMk : IsUnit (M : k)) (hqk : IsUnit (q : k))
    [IsDomain (Y1Ring k M)] [IsDomain (yOneSimCoordRing k M q)]
    (hF : IsFunctionField k (Y1Field k M)) :
    (dualIsogenyAut k M q h4 hq hqM hMk hqk hF).toAlgHom.comp
        (heckeSecondMap k M q h4 hq hqM hMk hqk hF) =
      (heckeFirstMap k M q h4 hMk hqk).comp
        (yOneDiamondAlgAut k M h4
          (ZMod.unitOfCoprime q (hq.coprime_iff_not_dvd.mpr hqM))).toAlgHom :=
  (buildHeckeSpanCore k M q h4 hq hqM hMk hqk hF).w_comp_second

/-- Square identity: `w_q² = ⟨q⟩` on `yOneHeckeField k M q`. -/
theorem dualIsogenyAut_sq (k : Type) [Field k] (M q : ℕ) [NeZero M] [NeZero q]
    (h4 : 4 ≤ M) (hq : q.Prime) (hqM : ¬ q ∣ M) (hMk : IsUnit (M : k)) (hqk : IsUnit (q : k))
    [IsDomain (Y1Ring k M)] [IsDomain (yOneSimCoordRing k M q)]
    (hF : IsFunctionField k (Y1Field k M)) :
    dualIsogenyAut k M q h4 hq hqM hMk hqk hF * dualIsogenyAut k M q h4 hq hqM hMk hqk hF =
      yOneHeckeDiamondAut k M q h4 hqk
        (ZMod.unitOfCoprime q (hq.coprime_iff_not_dvd.mpr hqM)) :=
  (buildHeckeSpanCore k M q h4 hq hqM hMk hqk hF).w_sq

/-- `yOneHeckeField k M q` is finite-dimensional over `(heckeSecondMap ...).fieldRange`. -/
theorem finiteDimensional_heckeSecondMap (k : Type) [Field k] (M q : ℕ) [NeZero M] [NeZero q]
    (h4 : 4 ≤ M) (hq : q.Prime) (hqM : ¬ q ∣ M) (hMk : IsUnit (M : k)) (hqk : IsUnit (q : k))
    [IsDomain (Y1Ring k M)] [IsDomain (yOneSimCoordRing k M q)]
    (hF : IsFunctionField k (Y1Field k M)) :
    FiniteDimensional (heckeSecondMap k M q h4 hq hqM hMk hqk hF).fieldRange
      (yOneHeckeField k M q h4 hqk) := by
  have : FiniteDimensional (heckeFirstMap k M q h4 hMk hqk).fieldRange
      (yOneHeckeField k M q h4 hqk) := finiteDimensional_heckeFirstMap k M q h4 hMk hqk
  exact finiteDimensional_fieldRange_of_comp_algEquiv
    (heckeFirstMap k M q h4 hMk hqk) (heckeSecondMap k M q h4 hq hqM hMk hqk hF)
    (dualIsogenyAut k M q h4 hq hqM hMk hqk hF)
    (dualIsogenyAut_comp_first k M q h4 hq hqM hMk hqk hF)

/-- **Universal Algebraic Hecke Correspondence Span Over Any Field `k`**: given a field `k` with
`IsUnit (M : k)` and `IsUnit (q : k)`, constructs `(E, ι₁, ι₂, w)` satisfying the function-field
and dual-isogeny span axioms. -/
theorem exists_heckeSpan (k : Type) [Field k] (M q : ℕ) [NeZero M]
    (h4 : 4 ≤ M) (hq : q.Prime) (hqM : ¬ q ∣ M) (hMk : IsUnit (M : k)) (hqk : IsUnit (q : k))
    [IsDomain (Y1Ring k M)] [IsDomain (yOneSimCoordRing k M q)]
    (hF : IsFunctionField k (Y1Field k M))
    (hexSim : IsIntegrallyClosedIn k (yOneSimFuncField k M q)) :
    ∃ (E : Type) (_ : Field E) (_ : Algebra k E)
      (_ : IsFunctionField k E) (_ : IsIntegrallyClosedIn k E)
      (ι₁ ι₂ : Y1Field k M →ₐ[k] E)
      (_ : FiniteDimensional ι₁.fieldRange E) (_ : FiniteDimensional ι₂.fieldRange E)
      (w : E ≃ₐ[k] E),
      w.toAlgHom.comp ι₁ = ι₂ ∧
      w.toAlgHom.comp ι₂ = ι₁.comp
        (yOneDiamondAlgAut k M h4
          (ZMod.unitOfCoprime q (hq.coprime_iff_not_dvd.mpr hqM))).toAlgHom := by
  have : NeZero q := ⟨hq.ne_zero⟩
  exact ⟨yOneHeckeField k M q h4 hqk, inferInstance, inferInstance,
    isFunctionField_yOneHeckeField k M q h4 hMk hqk hF,
    isIntegrallyClosedIn_yOneHeckeField k M q h4 hqk hexSim,
    heckeFirstMap k M q h4 hMk hqk,
    heckeSecondMap k M q h4 hq hqM hMk hqk hF,
    finiteDimensional_heckeFirstMap k M q h4 hMk hqk,
    finiteDimensional_heckeSecondMap k M q h4 hq hqM hMk hqk hF,
    dualIsogenyAut k M q h4 hq hqM hMk hqk hF,
    dualIsogenyAut_comp_first k M q h4 hq hqM hMk hqk hF,
    dualIsogenyAut_comp_second k M q h4 hq hqM hMk hqk hF⟩

/-! ### 3. Specializations to `k = ZMod ℓ` and `k = ℚ` -/

/-- **Algebraic Hecke Correspondence Span Modulo a Prime `ℓ ∤ M * q`**: specializes
`exists_heckeSpan` to `k = ZMod ℓ`, matching `ModCurveFunctionField M ℓ` and
`modCurveDiamondAut M ℓ h4 (ZMod.unitOfCoprime q hcop)` directly. -/
theorem exists_heckeSpan_mod_prime (M ℓ q : ℕ) [NeZero M] [hℓ : Fact ℓ.Prime]
    (h4 : 4 ≤ M) (hℓM : ¬ ℓ ∣ M) (hq : q.Prime) (hqMℓ : ¬ q ∣ M * ℓ)
    [IsDomain (ModCurveCoordRing M ℓ)] [IsDomain (yOneSimCoordRing (ZMod ℓ) M q)]
    (hF : IsFunctionField (ZMod ℓ) (ModCurveFunctionField M ℓ))
    (hexSim : IsIntegrallyClosedIn (ZMod ℓ) (yOneSimFuncField (ZMod ℓ) M q)) :
    ∃ (E : Type) (_ : Field E) (_ : Algebra (ZMod ℓ) E)
      (_ : IsFunctionField (ZMod ℓ) E) (_ : IsIntegrallyClosedIn (ZMod ℓ) E)
      (ι₁ ι₂ : ModCurveFunctionField M ℓ →ₐ[ZMod ℓ] E)
      (_ : FiniteDimensional ι₁.fieldRange E) (_ : FiniteDimensional ι₂.fieldRange E)
      (w : E ≃ₐ[ZMod ℓ] E),
      w.toAlgHom.comp ι₁ = ι₂ ∧
      w.toAlgHom.comp ι₂ = ι₁.comp
        (modCurveDiamondAut M ℓ h4
          (ZMod.unitOfCoprime q (hq.coprime_iff_not_dvd.mpr
            fun hdiv ↦ hqMℓ (dvd_mul_of_dvd_left hdiv ℓ)))).toAlgHom := by
  have hqM : ¬ q ∣ M := fun hdiv ↦ hqMℓ (dvd_mul_of_dvd_left hdiv ℓ)
  have hℓq : ¬ ℓ ∣ q := fun hdiv ↦ by
    have heq : ℓ = q := (hq.eq_one_or_self_of_dvd ℓ hdiv).resolve_left hℓ.out.ne_one
    exact hqMℓ (heq ▸ dvd_mul_left ℓ M)
  have hMℓ : IsUnit (M : ZMod ℓ) := isUnit_iff_ne_zero.mpr (by
    intro h0; exact hℓM ((ZMod.natCast_eq_zero_iff M ℓ).mp h0))
  have hqℓ : IsUnit (q : ZMod ℓ) := isUnit_iff_ne_zero.mpr (by
    intro h0; exact hℓq ((ZMod.natCast_eq_zero_iff q ℓ).mp h0))
  obtain ⟨E, hFieldE, hAlgE, hE, hexE, ι₁, ι₂, hfd₁, hfd₂, w, hw₁, hw₂⟩ :=
    exists_heckeSpan (ZMod ℓ) M q h4 hq hqM hMℓ hqℓ hF hexSim
  refine ⟨E, hFieldE, hAlgE, hE, hexE, ι₁, ι₂, hfd₁, hfd₂, w, hw₁, ?_⟩
  rw [hw₂, yOneDiamondAlgAut_zmod_eq]

/-- **Transpose Relation for the Modulo-`ℓ` Hecke Span Correspondence**: the dual-isogeny
automorphism `w_q` witnesses `T_q = ⟨q⟩ ∘ T_q^t` and `T_q^t = ⟨q⟩⁻¹ ∘ T_q` in `CorrZero`. -/
theorem heckeSpan_mod_prime_transpose (M ℓ q : ℕ) [NeZero M] [NeZero q] [hℓ : Fact ℓ.Prime]
    (h4 : 4 ≤ M) (hℓM : ¬ ℓ ∣ M) (hq : q.Prime) (hqMℓ : ¬ q ∣ M * ℓ)
    [IsDomain (ModCurveCoordRing M ℓ)] [IsDomain (yOneSimCoordRing (ZMod ℓ) M q)]
    (hF : IsFunctionField (ZMod ℓ) (ModCurveFunctionField M ℓ))
    (hex : IsIntegrallyClosedIn (ZMod ℓ) (ModCurveFunctionField M ℓ))
    (hexSim : IsIntegrallyClosedIn (ZMod ℓ) (yOneSimFuncField (ZMod ℓ) M q)) :
    have hqM : ¬ q ∣ M := fun hdiv ↦ hqMℓ (dvd_mul_of_dvd_left hdiv ℓ)
    have hℓq : ¬ ℓ ∣ q := fun hdiv ↦ by
      have heq : ℓ = q := (hq.eq_one_or_self_of_dvd ℓ hdiv).resolve_left hℓ.out.ne_one
      exact hqMℓ (heq ▸ dvd_mul_left ℓ M)
    have hMℓ : IsUnit (M : ZMod ℓ) := isUnit_iff_ne_zero.mpr (by
      intro h0; exact hℓM ((ZMod.natCast_eq_zero_iff M ℓ).mp h0))
    have hqℓ : IsUnit (q : ZMod ℓ) := isUnit_iff_ne_zero.mpr (by
      intro h0; exact hℓq ((ZMod.natCast_eq_zero_iff q ℓ).mp h0))
    let ι₁ := heckeFirstMap (ZMod ℓ) M q h4 hMℓ hqℓ
    let ι₂ := heckeSecondMap (ZMod ℓ) M q h4 hq hqM hMℓ hqℓ hF
    let hE := isFunctionField_yOneHeckeField (ZMod ℓ) M q h4 hMℓ hqℓ hF
    let hexE := isIntegrallyClosedIn_yOneHeckeField (ZMod ℓ) M q h4 hqℓ hexSim
    have : FiniteDimensional ι₁.fieldRange (yOneHeckeField (ZMod ℓ) M q h4 hqℓ) :=
      finiteDimensional_heckeFirstMap (ZMod ℓ) M q h4 hMℓ hqℓ
    have : FiniteDimensional ι₂.fieldRange (yOneHeckeField (ZMod ℓ) M q h4 hqℓ) :=
      finiteDimensional_heckeSecondMap (ZMod ℓ) M q h4 hq hqM hMℓ hqℓ hF
    let u_q := ZMod.unitOfCoprime q (hq.coprime_iff_not_dvd.mpr hqM)
    baseChangeSpanCorr hF hex hE hexE ι₂ ι₁ =
      modCurveDiamondCorr M ℓ h4 hF hex u_q * baseChangeSpanCorr hF hex hE hexE ι₁ ι₂ ∧
    baseChangeSpanCorr hF hex hE hexE ι₁ ι₂ =
      modCurveDiamondCorr M ℓ h4 hF hex u_q⁻¹ * baseChangeSpanCorr hF hex hE hexE ι₂ ι₁ := by
  intro hqM hℓq hMℓ hqℓ ι₁ ι₂ hE hexE _ _ u_q
  have hw₁ := dualIsogenyAut_comp_first (ZMod ℓ) M q h4 hq hqM hMℓ hqℓ hF
  have hw₂ := dualIsogenyAut_comp_second (ZMod ℓ) M q h4 hq hqM hMℓ hqℓ hF
  rw [yOneDiamondAlgAut_zmod_eq] at hw₂
  have htr := baseChangeSpanCorr_transpose_of_dual_involution hF hex hE hexE ι₁ ι₂
    (dualIsogenyAut (ZMod ℓ) M q h4 hq hqM hMℓ hqℓ hF) (modCurveDiamondAut M ℓ h4 u_q) hw₁ hw₂
  have htr1 : baseChangeSpanCorr hF hex hE hexE ι₂ ι₁ =
      modCurveDiamondCorr M ℓ h4 hF hex u_q * baseChangeSpanCorr hF hex hE hexE ι₁ ι₂ := htr.1
  refine ⟨htr1, ?_⟩
  have h1 := congrArg (modCurveDiamondCorr M ℓ h4 hF hex u_q⁻¹ * ·) htr1
  rw [← _root_.mul_assoc, ← modCurveDiamondCorr_mul, inv_mul_cancel, modCurveDiamondCorr_one,
    _root_.one_mul] at h1
  exact h1.symm

/-- **Algebraic Hecke Correspondence Span Over `ℚ`**: specializes `exists_heckeSpan` to `k = ℚ`. -/
theorem exists_heckeSpan_rat (M q : ℕ) [NeZero M]
    (h4 : 4 ≤ M) (hq : q.Prime) (hqM : ¬ q ∣ M)
    [IsDomain (Y1Ring ℚ M)] [IsDomain (yOneSimCoordRing ℚ M q)]
    (hF : IsFunctionField ℚ (Y1Field ℚ M))
    (hexSim : IsIntegrallyClosedIn ℚ (yOneSimFuncField ℚ M q)) :
    ∃ (E : Type) (_ : Field E) (_ : Algebra ℚ E)
      (_ : IsFunctionField ℚ E) (_ : IsIntegrallyClosedIn ℚ E)
      (ι₁ ι₂ : Y1Field ℚ M →ₐ[ℚ] E)
      (_ : FiniteDimensional ι₁.fieldRange E) (_ : FiniteDimensional ι₂.fieldRange E)
      (w : E ≃ₐ[ℚ] E),
      w.toAlgHom.comp ι₁ = ι₂ ∧
      w.toAlgHom.comp ι₂ = ι₁.comp
        (yOneDiamondAlgAut ℚ M h4
          (ZMod.unitOfCoprime q (hq.coprime_iff_not_dvd.mpr hqM))).toAlgHom :=
  exists_heckeSpan ℚ M q h4 hq hqM
    (isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr (NeZero.ne M)))
    (isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr hq.ne_zero))
    hF hexSim

end PaperLib.GaloisRepresentation.ModularNewform.DualIsogenySpan
