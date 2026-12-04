module

public import PaperLib.NumberTheory.GaloisRepresentation.ModularNewform.ColemanEdixhovenSemisimplicity
public import PaperLib.NumberTheory.GaloisRepresentation.ModularNewform.SpanDivisorAction
public import TauCeti.FieldTheory.FunctionField.Differential.Cotrace
public import TauCeti.FieldTheory.FunctionField.Differential.Dimension
public import TauCeti.FieldTheory.FunctionField.Differential.Equiv
public import TauCeti.FieldTheory.FunctionField.Differential.Independence
public import TauCeti.FieldTheory.FunctionField.Differential.Kaehler
public import TauCeti.FieldTheory.FunctionField.Differential.Pullback
public import TauCeti.FieldTheory.FunctionField.Differential.Regular
public import TauCeti.FieldTheory.FunctionField.Differential.Residue
public import TauCeti.FieldTheory.FunctionField.Differential.TraceResidue
public import TauCeti.FieldTheory.FunctionField.Differential.Weil

import Mathlib.RingTheory.Trace.Basic
import TauCeti.FieldTheory.FunctionField.Different.Divisor
import TauCeti.FieldTheory.FunctionField.Place.Existence
import TauCeti.FieldTheory.FunctionField.Place.Expansion.Laurent.Basic
import TauCeti.FieldTheory.RatFunc.Transcendental

/-!
# Characteristic-Zero Correspondence Pullback on Regular Differentials and Horizontal Pairing

Let `k` be a field of characteristic zero and `F / k` an algebraic function field with exact
constant field `k`. This module constructs the contravariant action of finite correspondence spans
`(E, ι₁, ι₂)` on the `g`-dimensional space `RegularDiff k F = Ω¹_reg(F / k)` of regular Weil
differentials and establishes its exact adjointness with the horizontal `dlog` pairing over
constant extensions `K / k`:

1. **Trace, cotrace, and `spanDiffPullback`**: pulling back repartitions along `F ↪ E` dualizes
   directly to `regularDiffTrace : RegularDiff k E →ₗ[k] RegularDiff k F`, satisfying the
   projection formula `Tr(f · Cotr ω) = (Tr_{E/F} f) · ω`
   (`regularDiffTrace_eq_repartitionDualMul_trace`). Combining with `regularDiffCotrace` yields
   `spanDiffPullback : Module.End k (RegularDiff k F)` with explicit coordinate formula
   `ι₁(g') = Tr_{E/ι₁(F)}(ι₂(g) · d(ι₂ x)/d(ι₁ x))` (`spanDiffPullback_coord_eq`).
2. **Base change and graph-place evaluation (`regularDiffBaseChange`, `graphPlaceEval`)**: for
   algebraically closed `k` and `K / k`, base change carries `RegularDiff k F` into
   `RegularDiff K F_K`, spans `RegularDiff K F_K` over `K`
   (`span_range_regularDiffBaseChange_eq_top`), and induces `K`-linear evaluation at graph places
   whose kernel over a finite set `S` is precisely `Ω_F(ofFinset S)`.
3. **Horizontal pairing and adjointness (`horizPairing`, `horizPairing_principal_eq_zero`,
   `horizPairing_spanDivEnd`)**: applying `horizontal_dlog_residue_sum_eq_zero`, the horizontal
   pairing vanishes on all principal divisors `div H` and is adjoint to `spanDiffPullback`.

## References

* H. Stichtenoth, *Algebraic Function Fields and Codes*, 2nd ed., Graduate Texts in Mathematics
  **254**, Springer (2009), Chapters I, III, and IV.
* A. Weil, *Sur les courbes algébriques et les variétés qui s'en déduisent*, Actualités Sci. Ind.
  **1041**, Hermann, Paris (1948).
-/

public section

open TauCeti TauCeti.AlgebraicGeometry
open PaperLib.GaloisRepresentation.ModularNewform.ColemanEdixhovenSemisimplicity
open PaperLib.GaloisRepresentation.ModularNewform.ConstantExtensionPlaces
open PaperLib.GaloisRepresentation.ModularNewform.GraphPlaceExtension
open PaperLib.GaloisRepresentation.ModularNewform.SpanDivisorAction
open scoped BigOperators IntermediateField TensorProduct WithZero

namespace PaperLib.GaloisRepresentation.ModularNewform.SpanDifferentialAction

/-! ### 1. Regular Weil Differentials, Trace, Cotrace, and `spanDiffPullback` -/

section SpanDiffPullback

/-- The `k`-vector space `Ω¹_reg(F / k) = Ω_F(0)` of everywhere-regular Weil differentials. -/
abbrev RegularDiff (k F : Type*) [Field k] [Field F] [Algebra k F] : Type _ :=
  ↥(weilDifferentialFiltration (0 : Divisor k F))

theorem finiteDimensional_regularDiff {k F : Type*} [Field k] [Field F] [Algebra k F]
    (hF : IsFunctionField k F) : FiniteDimensional k (RegularDiff k F) :=
  finiteDimensional_weilDifferentialFiltration hF (0 : Divisor k F)

theorem finrank_regularDiff {k F : Type*} [Field k] [Field F] [Algebra k F]
    (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F) :
    Module.finrank k (RegularDiff k F) = genus k F :=
  finrank_weilDifferentialFiltration_zero hF hex

/-- Embed a regular Weil differential into the ambient space `weilDifferentialSpace k F`. -/
noncomputable def regularDiffToSpace {k F : Type*} [Field k] [Field F] [Algebra k F] :
    RegularDiff k F →ₗ[k] ↥(weilDifferentialSpace k F) where
  toFun ω := ⟨ω.1, weilDifferentialFiltration_le_weilDifferentialSpace 0 ω.2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem coe_regularDiffToSpace {k F : Type*} [Field k] [Field F] [Algebra k F]
    (ω : RegularDiff k F) :
    (regularDiffToSpace ω).1 = ω.1 := by rfl

theorem regularDiffToSpace_injective {k F : Type*} [Field k] [Field F] [Algebra k F] :
    Function.Injective (regularDiffToSpace (k := k) (F := F)) :=
  fun ω₁ ω₂ h ↦ Subtype.ext
    ((coe_regularDiffToSpace ω₁).symm.trans ((congrArg Subtype.val h).trans
      (coe_regularDiffToSpace ω₂)))

private theorem repartitionDualMul_zero_left {k F : Type*} [Field k] [Field F] [Algebra k F]
    (hF : IsFunctionField k F) (ω : Module.Dual k ↥(repartitionSpace k F)) :
    repartitionDualMul hF 0 ω = 0 := by
  rw [map_zero, LinearMap.zero_apply]

private theorem repartitionDualMul_add_left {k F : Type*} [Field k] [Field F] [Algebra k F]
    (hF : IsFunctionField k F) (f g : F) (ω : Module.Dual k ↥(repartitionSpace k F)) :
    repartitionDualMul hF (f + g) ω =
      repartitionDualMul hF f ω + repartitionDualMul hF g ω := by
  rw [map_add, LinearMap.add_apply]

private theorem isSeparable_adjoin_of_charZero {k F : Type*} [Field k] [CharZero k] [Field F]
    [Algebra k F] (hF : IsFunctionField k F) {x : F} (hx : Transcendental k x) :
    Algebra.IsSeparable k⟮x⟯ F := by
  have _ : CharZero k⟮x⟯ := charZero_of_injective_algebraMap (algebraMap k _).injective
  have _ : FiniteDimensional k⟮x⟯ F := hF.finiteDimensional_adjoin hx
  infer_instance

/-- Coordinate `g ∈ F` of a regular differential `ω = g · dx` with respect to a transcendental
element `x ∈ F` in characteristic zero. -/
noncomputable def regularDiffCoord {k F : Type*} [Field k] [CharZero k] [Field F] [Algebra k F]
    (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F) {x : F} (hx : Transcendental k x)
    (ω : RegularDiff k F) : F :=
  let _ := isSeparable_adjoin_of_charZero hF hx
  let _ := weilDifferentialSpaceModule hF
  (weilDifferentialBasisOfSeparating hF hex hx).coord () (regularDiffToSpace ω)

theorem coe_regularDiff_eq_mul_dx {k F : Type*} [Field k] [CharZero k] [Field F] [Algebra k F]
    (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F) {x : F} (hx : Transcendental k x)
    [Algebra.IsSeparable k⟮x⟯ F] (ω : RegularDiff k F) :
    ω.1 = repartitionDualMul hF (regularDiffCoord hF hex hx ω)
      (weilDifferentialOfSeparating hF hx).1 := by
  let _ := weilDifferentialSpaceModule hF
  have hrep := (weilDifferentialBasisOfSeparating hF hex hx).sum_repr (regularDiffToSpace ω)
  rw [Fintype.sum_unique, weilDifferentialBasisOfSeparating_apply] at hrep
  have hval := congrArg Subtype.val hrep
  rw [coe_weilDifferentialSpaceModule_smul] at hval
  exact hval.symm

theorem regularDiffCoord_eq_of_eq_mul_dx {k F : Type*} [Field k] [CharZero k] [Field F]
    [Algebra k F] (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F) {x : F}
    (hx : Transcendental k x) [Algebra.IsSeparable k⟮x⟯ F] (ω : RegularDiff k F) (g : F)
    (hω : ω.1 = repartitionDualMul hF g (weilDifferentialOfSeparating hF hx).1) :
    regularDiffCoord hF hex hx ω = g := by
  have hne : (weilDifferentialOfSeparating hF hx).1 ≠ 0 := by
    intro h0
    exact weilDifferentialOfSeparating_ne_zero hF hx (Subtype.ext h0)
  exact repartitionDualMulRight_injective hF hne (by
    rw [repartitionDualMulRight_apply, repartitionDualMulRight_apply]
    exact (coe_regularDiff_eq_mul_dx hF hex hx ω).symm.trans hω)

@[simp]
theorem regularDiffCoord_zero {k F : Type*} [Field k] [CharZero k] [Field F] [Algebra k F]
    (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F) {x : F} (hx : Transcendental k x) :
    regularDiffCoord hF hex hx 0 = 0 := by
  have _ := isSeparable_adjoin_of_charZero hF hx
  apply regularDiffCoord_eq_of_eq_mul_dx hF hex hx 0 0
  rw [repartitionDualMul_zero_left]; rfl

theorem regularDiffCoord_add {k F : Type*} [Field k] [CharZero k] [Field F] [Algebra k F]
    (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F) {x : F} (hx : Transcendental k x)
    (ω₁ ω₂ : RegularDiff k F) :
    regularDiffCoord hF hex hx (ω₁ + ω₂) =
      regularDiffCoord hF hex hx ω₁ + regularDiffCoord hF hex hx ω₂ := by
  have _ := isSeparable_adjoin_of_charZero hF hx
  let _ := weilDifferentialSpaceModule hF
  dsimp only [regularDiffCoord]
  rw [map_add, map_add]

theorem regularDiffCoord_smul {k F : Type*} [Field k] [CharZero k] [Field F] [Algebra k F]
    (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F) {x : F} (hx : Transcendental k x)
    (c : k) (ω : RegularDiff k F) :
    regularDiffCoord hF hex hx (c • ω) = algebraMap k F c * regularDiffCoord hF hex hx ω := by
  have _ := isSeparable_adjoin_of_charZero hF hx
  let _ := weilDifferentialSpaceModule hF
  let _ := isScalarTower_weilDifferentialSpace hF
  dsimp only [regularDiffCoord]
  rw [map_smul, ← IsScalarTower.algebraMap_smul F c (regularDiffToSpace ω), map_smul, smul_eq_mul]

theorem regularDiffCoord_injective {k F : Type*} [Field k] [CharZero k] [Field F] [Algebra k F]
    (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F) {x : F} (hx : Transcendental k x) :
    Function.Injective (regularDiffCoord hF hex hx) := fun ω₁ ω₂ h ↦ by
  have _ := isSeparable_adjoin_of_charZero hF hx
  apply Subtype.ext
  rw [coe_regularDiff_eq_mul_dx hF hex hx ω₁, coe_regularDiff_eq_mul_dx hF hex hx ω₂, h]

theorem regularDiffCoord_change_var {k F : Type*} [Field k] [CharZero k] [Field F] [Algebra k F]
    (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F) {x y : F}
    (hx : Transcendental k x) [Algebra.IsSeparable k⟮x⟯ F]
    (hy : Transcendental k y) (ω : RegularDiff k F) :
    regularDiffCoord hF hex hx ω =
      regularDiffCoord hF hex hy ω * derivativeOfSeparating hx y := by
  have _ := isSeparable_adjoin_of_charZero hF hy
  let _ := weilDifferentialSpaceModule hF
  apply regularDiffCoord_eq_of_eq_mul_dx hF hex hx ω
  have hdy : weilDifferentialOfSeparating hF hy =
      derivativeOfSeparating hx y • weilDifferentialOfSeparating hF hx :=
    weilDifferentialOfSeparating_eq_derivativeOfSeparating_smul hF hex hx hy
  rw [coe_regularDiff_eq_mul_dx hF hex hy ω, congrArg Subtype.val hdy,
    coe_weilDifferentialSpaceModule_smul, repartitionDualMul_repartitionDualMul]

theorem algEquiv_commutes_ringEquiv {k F₁ F₂ : Type*} [Field k] [Field F₁] [Field F₂]
    [Algebra k F₁] [Algebra k F₂] (e : F₁ ≃ₐ[k] F₂) (c : k) :
    e.toRingEquiv (algebraMap k F₁ c) = algebraMap k F₂ (RingEquiv.refl k c) :=
  e.commutes c

/-- Transport of regular differentials along a `k`-algebra isomorphism `e : F₁ ≃ₐ[k] F₂`. -/
noncomputable def regularDiffEquivOfAlgEquiv {k F₁ F₂ : Type*} [Field k] [Field F₁] [Field F₂]
    [Algebra k F₁] [Algebra k F₂] (e : F₁ ≃ₐ[k] F₂) :
    RegularDiff k F₁ ≃ₗ[k] RegularDiff k F₂ :=
  let eqv := weilDifferentialFiltrationEquivOfRingEquiv (RingEquiv.refl k) e.toRingEquiv
    (algEquiv_commutes_ringEquiv e) (0 : Divisor k F₁)
  have h0 : Finsupp.domCongr (Place.equivOfRingEquiv (RingEquiv.refl k) e.toRingEquiv
      (algEquiv_commutes_ringEquiv e)) (0 : Divisor k F₁) = 0 := map_zero _
  { toFun := fun ω ↦ ⟨(eqv ω).1, h0 ▸ (eqv ω).2⟩
    invFun := fun η ↦ eqv.symm ⟨η.1, h0.symm ▸ η.2⟩
    left_inv := fun ω ↦ by
      change eqv.symm ⟨(eqv ω).1, _⟩ = ω
      have hsub : (⟨(eqv ω).1, Eq.mp (congrArg (fun D ↦ (eqv ω).1 ∈ weilDifferentialFiltration D)
          h0.symm) (h0 ▸ (eqv ω).2)⟩ : ↥(weilDifferentialFiltration _)) = eqv ω := rfl
      rw [hsub, eqv.symm_apply_apply]
    right_inv := fun η ↦ Subtype.ext (by
      change (eqv (eqv.symm ⟨η.1, h0.symm ▸ η.2⟩)).1 = η.1
      rw [eqv.apply_symm_apply])
    map_add' := fun ω₁ ω₂ ↦ Subtype.ext (by
      change (eqv (ω₁ + ω₂)).1 = (eqv ω₁).1 + (eqv ω₂).1
      rw [map_add]; rfl)
    map_smul' := fun c ω ↦ Subtype.ext (by
      change (eqv (c • ω)).1 = c • (eqv ω).1
      rw [map_smul]; rfl) }

theorem coe_regularDiffEquivOfAlgEquiv {k F₁ F₂ : Type*} [Field k] [Field F₁] [Field F₂]
    [Algebra k F₁] [Algebra k F₂] (e : F₁ ≃ₐ[k] F₂) (ω : RegularDiff k F₁) :
    (regularDiffEquivOfAlgEquiv e ω).1 =
      repartitionDualEquivOfRingEquiv (RingEquiv.refl k) e.toRingEquiv
        (algEquiv_commutes_ringEquiv e) ω.1 :=
  coe_weilDifferentialFiltrationEquivOfRingEquiv_apply _ _ _ (0 : Divisor k F₁) ω

theorem coe_regularDiffEquivOfAlgEquiv_symm {k F₁ F₂ : Type*} [Field k] [Field F₁] [Field F₂]
    [Algebra k F₁] [Algebra k F₂] (e : F₁ ≃ₐ[k] F₂) (η : RegularDiff k F₂) :
    ((regularDiffEquivOfAlgEquiv e).symm η).1 =
      (repartitionDualEquivOfRingEquiv (RingEquiv.refl k) e.toRingEquiv
        (algEquiv_commutes_ringEquiv e)).symm η.1 :=
  coe_weilDifferentialFiltrationEquivOfRingEquiv_symm_apply _ _ _ (0 : Divisor k F₁) _

private theorem repartitionDualEquivOfAlgEquiv_weilDifferentialOfSeparating {k F₁ F₂ : Type*}
    [Field k] [CharZero k] [Field F₁] [Field F₂] [Algebra k F₁] [Algebra k F₂]
    (hF₁ : IsFunctionField k F₁) (hF₂ : IsFunctionField k F₂) (e : F₁ ≃ₐ[k] F₂)
    {x : F₁} (hx : Transcendental k x) [Algebra.IsSeparable k⟮x⟯ F₁]
    [Algebra.IsSeparable k⟮e.toAlgHom x⟯ F₂] :
    repartitionDualEquivOfRingEquiv (RingEquiv.refl k) e.toRingEquiv
        (algEquiv_commutes_ringEquiv e) (weilDifferentialOfSeparating hF₁ hx).1 =
      (weilDifferentialOfSeparating hF₂ (transcendental_map_algHom e.toAlgHom hx)).1 := by
  have hy : Transcendental k (e.toAlgHom x) := transcendental_map_algHom e.toAlgHom hx
  let A₁ := ratFuncAlgebraOfTranscendental hx
  have t₁ := isScalarTower_ratFuncAlgebraOfTranscendental hx
  have f₁ : @FiniteDimensional (RatFunc k) F₁ _ _ A₁.toModule :=
    let _ := A₁; isFunctionField_iff_functionField.mp hF₁
  have s₁ := isSeparable_ratFuncAlgebraOfTranscendental hx
  let _ := ratFuncAlgebraOfTranscendental hy
  have _ := isScalarTower_ratFuncAlgebraOfTranscendental hy
  have _ := isFunctionField_iff_functionField.mp hF₂
  have _ := isSeparable_ratFuncAlgebraOfTranscendental hy
  rw [weilDifferentialOfSeparating_def hF₂ hy]
  refine eq_weilDifferentialCotrace (IsFunctionField.ratFunc k) hF₂ _
    ((repartitionDualEquivOfRingEquiv_mem_weilDifferentialSpace_iff _ _ _ _).mpr
      (weilDifferentialOfSeparating hF₁ hx).2) fun β ↦ ?_
  rw [Algebra.trace_self_apply, repartitionDualEquivOfRingEquiv_apply_apply,
    RingEquiv.refl_apply, weilDifferentialOfSeparating_def hF₁ hx]
  refine weilDifferentialCotrace_apply_eq_repartitionTrace (i₁ := A₁)
    (IsFunctionField.ratFunc k) hF₁ e
    (map_algebraMap_ratFuncAlgebraOfTranscendental e.toAlgHom hx) _ β _ fun P ↦ ?_
  rw [coe_repartitionSpaceEquivOfRingEquiv_symm_apply, relativeRepartitionPullback_apply,
    ← Place.map_eq_equivOfRingEquiv e P]
  rfl

/-- Embed `a ∈ repartitionSpace k F` as the fibre-constant relative repartition `P ↦ ι(a P)`. -/
noncomputable def repartitionToRelative {k F E : Type*} [Field k] [Field F] [Field E]
    [Algebra k F] [Algebra k E] [Algebra F E] [IsScalarTower k F E] :
    ↥(repartitionSpace k F) →ₗ[k] ↥(relativeRepartitionSpace k F E) where
  toFun a := ⟨fun P ↦ algebraMap F E ((a : Place k F → F) P),
    mem_relativeRepartitionSpace_iff.mpr <|
      (mem_repartitionSpace_iff_integers.mp a.2).mono fun P hP ↦
        isIntegral_algebraMap (x := (⟨(a : Place k F → F) P, hP⟩ : P.integers))⟩
  map_add' _ _ := Subtype.ext <| funext fun _ ↦ map_add _ _ _
  map_smul' c a := Subtype.ext <| funext fun P ↦ by
    change algebraMap F E (c • (a : Place k F → F) P) = c • algebraMap F E ((a : Place k F → F) P)
    rw [Algebra.smul_def, Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply]

/-- Pullback of repartitions `A_F →ₗ[k] A_E` sending `a ↦ (P' ↦ algebraMap F E (a (P'|_F)))`. -/
noncomputable def repartitionEmbed {k F E : Type*} [Field k] [Field F] [Field E]
    [Algebra k F] [Algebra k E] [Algebra F E] [IsScalarTower k F E] [FiniteDimensional F E] :
    ↥(repartitionSpace k F) →ₗ[k] ↥(repartitionSpace k E) :=
  (relativeRepartitionPullback k k F E).comp repartitionToRelative

theorem repartitionEmbed_apply {k F E : Type*} [Field k] [Field F] [Field E]
    [Algebra k F] [Algebra k E] [Algebra F E] [IsScalarTower k F E] [FiniteDimensional F E]
    (a : ↥(repartitionSpace k F)) (P' : Place k E) :
    ((repartitionEmbed a : ↥(repartitionSpace k E)) : Place k E → E) P' =
      algebraMap F E ((a : Place k F → F) (P'.restrict k F)) :=
  relativeRepartitionPullback_apply (repartitionToRelative a) P'

/-- **Trace of regular Weil differentials** `Tr_{E/F} : Ω¹_reg(E / k) →ₗ[k] Ω¹_reg(F / k)`,
defined directly as the dual of `repartitionEmbed : A_F →ₗ[k] A_E`. -/
noncomputable def regularDiffTrace {k F E : Type*} [Field k] [Field F] [Field E]
    [Algebra k F] [Algebra k E] [Algebra F E] [IsScalarTower k F E] [FiniteDimensional F E] :
    RegularDiff k E →ₗ[k] RegularDiff k F where
  toFun η := ⟨η.1.comp repartitionEmbed, mem_weilDifferentialFiltration_of_apply_eq_zero
    (fun a ha ↦ weilDifferentialFiltration_apply_eq_zero_of_mem_adeleFiltration η.2
      (repartitionEmbed a) (mem_adeleFiltration_zero_iff.mpr fun P' ↦ by
        rw [repartitionEmbed_apply, ← Place.mem_integers_restrict_iff k F P']
        exact mem_adeleFiltration_zero_iff.mp ha (P'.restrict k F)))
    (fun a ha ↦ weilDifferentialFiltration_apply_eq_zero_of_mem_diagonalRepartitions η.2
      (repartitionEmbed a) (by
        obtain ⟨f, hf⟩ := mem_diagonalRepartitions_iff.mp ha
        exact mem_diagonalRepartitions_iff.mpr ⟨algebraMap F E f, funext fun P' ↦ by
          rw [repartitionEmbed_apply, ← hf]; rfl⟩))⟩
  map_add' _ _ := Subtype.ext <| LinearMap.ext fun _ ↦ rfl
  map_smul' _ _ := Subtype.ext <| LinearMap.ext fun _ ↦ rfl

theorem regularDiffTrace_apply {k F E : Type*} [Field k] [Field F] [Field E]
    [Algebra k F] [Algebra k E] [Algebra F E] [IsScalarTower k F E] [FiniteDimensional F E]
    (η : RegularDiff k E) (a : ↥(repartitionSpace k F)) :
    (regularDiffTrace η).1 a = η.1 (repartitionEmbed a) := by rfl

/-- **Cotrace on regular Weil differentials** `Cotr_{E/F} : Ω¹_reg(F / k) →ₗ[k] Ω¹_reg(E / k)`,
using `0 ≤ Diff(E / F)` to preserve regularity. -/
noncomputable def regularDiffCotrace {k F E : Type*} [Field k] [Field F] [Field E]
    [Algebra k F] [Algebra k E] [Algebra F E] [IsScalarTower k F E]
    [FiniteDimensional F E] [Algebra.IsSeparable F E]
    (hF : IsFunctionField k F) (hE : IsFunctionField k E) :
    RegularDiff k F →ₗ[k] RegularDiff k E where
  toFun ω := ⟨(weilDifferentialCotrace k E hF hE (regularDiffToSpace ω)).1, by
    have hmem := weilDifferentialCotrace_mem_weilDifferentialFiltration (k' := k) (F' := E)
      hF hE (regularDiffToSpace ω) ω.2
    rw [map_zero, zero_add] at hmem
    exact weilDifferentialFiltration_antitone (Divisor.different_nonneg k E hF) hmem⟩
  map_add' ω₁ ω₂ := Subtype.ext (by
    change (weilDifferentialCotrace k E hF hE (regularDiffToSpace (ω₁ + ω₂))).1 = _
    rw [map_add, map_add]; rfl)
  map_smul' c ω := Subtype.ext (by
    change (weilDifferentialCotrace k E hF hE (regularDiffToSpace (c • ω))).1 = _
    rw [map_smul, map_smul]; rfl)

theorem coe_regularDiffCotrace {k F E : Type*} [Field k] [Field F] [Field E]
    [Algebra k F] [Algebra k E] [Algebra F E] [IsScalarTower k F E]
    [FiniteDimensional F E] [Algebra.IsSeparable F E]
    (hF : IsFunctionField k F) (hE : IsFunctionField k E) (ω : RegularDiff k F) :
    (regularDiffCotrace hF hE ω).1 =
      (weilDifferentialCotrace k E hF hE (regularDiffToSpace ω)).1 := by rfl

/-- **Projection formula for `regularDiffTrace`**: if `η ∈ Ω¹_reg(E / k)` satisfies
`η = f · Cotr_{E/F}(ω)` in `Ω_E`, then `Tr_{E/F}(η) = (Tr_{E/F} f) · ω` in `Ω_F`. -/
theorem regularDiffTrace_eq_repartitionDualMul_trace {k F E : Type*} [Field k] [Field F] [Field E]
    [Algebra k F] [Algebra k E] [Algebra F E] [IsScalarTower k F E]
    [FiniteDimensional F E] [Algebra.IsSeparable F E]
    (hF : IsFunctionField k F) (hE : IsFunctionField k E)
    (η : RegularDiff k E) (f : E) (ω : ↥(weilDifferentialSpace k F))
    (hη : η.1 = repartitionDualMul hE f (weilDifferentialCotrace k E hF hE ω).1) :
    (regularDiffTrace η).1 = repartitionDualMul hF (Algebra.trace F E f) ω.1 := by
  ext a
  rw [regularDiffTrace_apply, hη, repartitionDualMul_apply_apply, repartitionDualMul_apply_apply]
  have hf_rel := mem_relativeRepartitionSpace_iff.mp
    (const_mem_relativeRepartitionSpace (k := k) (F' := E) hF f)
  have hγ_mem : (fun P : Place k F ↦ f * algebraMap F E ((a : Place k F → F) P)) ∈
      relativeRepartitionSpace k F E :=
    mem_relativeRepartitionSpace_iff.mpr <|
      (hf_rel.and (mem_repartitionSpace_iff_integers.mp a.2)).mono fun P hP ↦
        hP.1.mul (isIntegral_algebraMap (x := (⟨(a : Place k F → F) P, hP.2⟩ : P.integers)))
  let γ : ↥(relativeRepartitionSpace k F E) := ⟨_, hγ_mem⟩
  have hpull : repartitionMul hE f (repartitionEmbed a) =
      relativeRepartitionPullback k k F E γ :=
    Subtype.ext <| funext fun P' ↦ by
      rw [congrFun (coe_repartitionMul_apply hE f (repartitionEmbed a)) P', Pi.smul_apply,
        smul_eq_mul, repartitionEmbed_apply, relativeRepartitionPullback_apply]
  have htr : repartitionTrace k F E hF γ = repartitionMul hF (Algebra.trace F E f) a :=
    Subtype.ext <| funext fun P ↦ by
      rw [repartitionTrace_apply, congrFun (coe_repartitionMul_apply hF _ a) P, Pi.smul_apply,
        smul_eq_mul]
      change Algebra.trace F E (f * algebraMap F E ((a : Place k F → F) P)) = _
      rw [mul_comm, ← Algebra.smul_def, LinearMap.map_smul, smul_eq_mul, mul_comm]
  have hcotr := trace_weilDifferentialCotrace_apply hF hE ω γ
  rw [Algebra.trace_self_apply, ← hpull, htr] at hcotr
  exact hcotr

/-- **Pullback / cotrace operator on regular differentials attached to a finite span** `(E, ι₁, ι₂)`
over a characteristic-zero field `k`: `e₁⁻¹ ∘ Tr_{E/ι₁(F)} ∘ Cotr_{E/ι₂(F)} ∘ e₂`. -/
noncomputable def spanDiffPullback {k F E : Type*} [Field k] [CharZero k] [Field F] [Field E]
    [Algebra k F] [Algebra k E] (_hF : IsFunctionField k F) (hE : IsFunctionField k E)
    (ι₁ ι₂ : F →ₐ[k] E) [FiniteDimensional ι₁.fieldRange E] [FiniteDimensional ι₂.fieldRange E] :
    Module.End k (RegularDiff k F) :=
  let _ : CharZero E := charZero_of_injective_algebraMap (algebraMap k E).injective
  let _ : CharZero ι₂.fieldRange := charZero_of_injective_algebraMap (algebraMap k _).injective
  let _ : Algebra.IsSeparable ι₂.fieldRange E := inferInstance
  let e₁ : F ≃ₐ[k] ι₁.fieldRange := AlgEquiv.ofInjectiveField ι₁
  let e₂ : F ≃ₐ[k] ι₂.fieldRange := AlgEquiv.ofInjectiveField ι₂
  (regularDiffEquivOfAlgEquiv e₁).symm.toLinearMap.comp
    ((regularDiffTrace (k := k) (F := ι₁.fieldRange) (E := E)).comp
      ((regularDiffCotrace (k := k) (F := ι₂.fieldRange) (E := E) hE.of_isAlgebraic_top hE).comp
        (regularDiffEquivOfAlgEquiv e₂).toLinearMap))

/-- **Explicit coordinate formula for `spanDiffPullback`**: in the basis `dx` for any transcendental
element `x ∈ F`, if `ω = g · dx` then `spanDiffPullback (E, ι₁, ι₂) ω = g' · dx` where
`ι₁(g') = Tr_{E/ι₁(F)}(ι₂(g) · d(ι₂ x)/d(ι₁ x))` in `E`. -/
theorem spanDiffPullback_coord_eq {k F E : Type*} [Field k] [CharZero k] [Field F] [Field E]
    [Algebra k F] [Algebra k E] (hF : IsFunctionField k F) (hE : IsFunctionField k E)
    (hex : IsIntegrallyClosedIn k F) (hexE : IsIntegrallyClosedIn k E) (ι₁ ι₂ : F →ₐ[k] E)
    [FiniteDimensional ι₁.fieldRange E] [FiniteDimensional ι₂.fieldRange E]
    {x : F} (hx : Transcendental k x)
    [Algebra.IsSeparable k⟮ι₁ x⟯ E] (ω : RegularDiff k F) :
    ι₁ (regularDiffCoord hF hex hx (spanDiffPullback hF hE ι₁ ι₂ ω)) =
      ((Algebra.trace ι₁.fieldRange E
        (ι₂ (regularDiffCoord hF hex hx ω) *
          derivativeOfSeparating (transcendental_map_algHom ι₁ hx) (ι₂ x)) :
        ι₁.fieldRange) : E) := by
  have _ : CharZero F := charZero_of_injective_algebraMap (algebraMap k F).injective
  have _ : CharZero E := charZero_of_injective_algebraMap (algebraMap k E).injective
  have _ : CharZero ι₁.fieldRange := charZero_of_injective_algebraMap (algebraMap k _).injective
  have _ : CharZero ι₂.fieldRange := charZero_of_injective_algebraMap (algebraMap k _).injective
  have _ : Algebra.IsSeparable ι₁.fieldRange E := inferInstance
  have _ : Algebra.IsSeparable ι₂.fieldRange E := inferInstance
  let e₁ : F ≃ₐ[k] ι₁.fieldRange := AlgEquiv.ofInjectiveField ι₁
  let e₂ : F ≃ₐ[k] ι₂.fieldRange := AlgEquiv.ofInjectiveField ι₂
  have hF₁ : IsFunctionField k ι₁.fieldRange := hE.of_isAlgebraic_top
  have hF₂ : IsFunctionField k ι₂.fieldRange := hE.of_isAlgebraic_top
  have hx₁ : Transcendental k (e₁.toAlgHom x) := transcendental_map_algHom e₁.toAlgHom hx
  have hx₂ : Transcendental k (e₂.toAlgHom x) := transcendental_map_algHom e₂.toAlgHom hx
  have hx₁E : Transcendental k (ι₁ x) := transcendental_map_algHom ι₁ hx
  have hx₂E : Transcendental k (ι₂ x) := transcendental_map_algHom ι₂ hx
  have _ := isSeparable_adjoin_of_charZero hF hx
  have _ := isSeparable_adjoin_of_charZero hF₁ hx₁
  have _ := isSeparable_adjoin_of_charZero hF₂ hx₂
  have _ := isSeparable_adjoin_of_charZero hE hx₂E
  let _ := weilDifferentialSpaceModule hF
  let _ := weilDifferentialSpaceModule hF₁
  let _ := weilDifferentialSpaceModule hF₂
  let _ := weilDifferentialSpaceModule hE
  set g : F := regularDiffCoord hF hex hx ω
  set g' : F := regularDiffCoord hF hex hx (spanDiffPullback hF hE ι₁ ι₂ ω)
  have hω_eq := coe_regularDiff_eq_mul_dx hF hex hx ω
  have hω'_eq := coe_regularDiff_eq_mul_dx hF hex hx (spanDiffPullback hF hE ι₁ ι₂ ω)
  let η : RegularDiff k E := regularDiffCotrace hF₂ hE (regularDiffEquivOfAlgEquiv e₂ ω)
  have hη_eq : η.1 =
      repartitionDualMul hE (ι₂ g * derivativeOfSeparating hx₁E (ι₂ x))
        (weilDifferentialCotrace k E hF₁ hE (weilDifferentialOfSeparating hF₁ hx₁)).1 := by
    have he2ω : regularDiffToSpace (regularDiffEquivOfAlgEquiv e₂ ω) =
        e₂ g • weilDifferentialOfSeparating hF₂ hx₂ := by
      apply Subtype.ext
      rw [coe_regularDiffToSpace, coe_regularDiffEquivOfAlgEquiv, hω_eq,
        repartitionDualEquivOfRingEquiv_repartitionDualMul (RingEquiv.refl k) e₂.toRingEquiv
          (algEquiv_commutes_ringEquiv e₂) hF hF₂,
        repartitionDualEquivOfAlgEquiv_weilDifferentialOfSeparating hF hF₂ e₂ hx,
        coe_weilDifferentialSpaceModule_smul]
      rfl
    have hcotr2 : η.1 = (ι₂ g • weilDifferentialOfSeparating hE hx₂E).1 := by
      rw [coe_regularDiffCotrace, he2ω, weilDifferentialCotrace_smul,
        weilDifferentialCotrace_weilDifferentialOfSeparating_algebraMap hF₂ hE hx₂]
      rfl
    have hdx2 : weilDifferentialOfSeparating hE hx₂E =
        derivativeOfSeparating hx₁E (ι₂ x) • weilDifferentialOfSeparating hE hx₁E :=
      weilDifferentialOfSeparating_eq_derivativeOfSeparating_smul hE hexE hx₁E hx₂E
    have hcotr1 : weilDifferentialCotrace k E hF₁ hE (weilDifferentialOfSeparating hF₁ hx₁) =
        weilDifferentialOfSeparating hE hx₁E :=
      weilDifferentialCotrace_weilDifferentialOfSeparating_algebraMap hF₁ hE hx₁
    rw [hcotr2, hdx2, smul_smul, ← hcotr1, coe_weilDifferentialSpaceModule_smul]
  have htr_eq := regularDiffTrace_eq_repartitionDualMul_trace hF₁ hE η
    (ι₂ g * derivativeOfSeparating hx₁E (ι₂ x)) (weilDifferentialOfSeparating hF₁ hx₁) hη_eq
  have hlhs_eq : (regularDiffTrace η).1 =
      repartitionDualMul hF₁ (e₁ g') (weilDifferentialOfSeparating hF₁ hx₁).1 := by
    have happly : regularDiffEquivOfAlgEquiv e₁ (spanDiffPullback hF hE ι₁ ι₂ ω) =
        regularDiffTrace η := by
      change regularDiffEquivOfAlgEquiv e₁ ((regularDiffEquivOfAlgEquiv e₁).symm
        (regularDiffTrace η)) = _
      rw [LinearEquiv.apply_symm_apply]
    rw [← happly, coe_regularDiffEquivOfAlgEquiv, hω'_eq,
      repartitionDualEquivOfRingEquiv_repartitionDualMul (RingEquiv.refl k) e₁.toRingEquiv
        (algEquiv_commutes_ringEquiv e₁) hF hF₁,
      repartitionDualEquivOfAlgEquiv_weilDifferentialOfSeparating hF hF₁ e₁ hx]
    rfl
  have hne : (weilDifferentialOfSeparating hF₁ hx₁).1 ≠ 0 := fun h0 ↦
    weilDifferentialOfSeparating_ne_zero hF₁ hx₁ (Subtype.ext h0)
  have hsub : e₁ g' = Algebra.trace ι₁.fieldRange E
      (ι₂ g * derivativeOfSeparating hx₁E (ι₂ x)) :=
    repartitionDualMulRight_injective hF₁ hne (by
      rw [repartitionDualMulRight_apply, repartitionDualMulRight_apply]
      exact hlhs_eq.symm.trans htr_eq)
  exact congrArg Subtype.val hsub

end SpanDiffPullback

/-! ### 2. Base Change of Regular Differentials and Graph-Place Evaluation -/

section BaseChangeAndEval

theorem transcendental_tensorRightMap {k F : Type*} [Field k] [IsAlgClosed k] [Field F]
    [Algebra k F] (hF : IsFunctionField k F) (K : Type*) [Field K] [Algebra k K]
    [IsDomain (K ⊗[k] F)] (hFK : IsFunctionField K (FractionRing (K ⊗[k] F)))
    {z : F} (hz : Transcendental k z) :
    Transcendental K (tensorRightMap k K F z) := by
  obtain ⟨P, hP⟩ := Place.exists_ord_neg hF hz
  exact (constPlace hF K hFK P).transcendental_of_ord_ne_zero
    (by rw [constPlace_ord_tensorRightMap]; omega)

private theorem tensorRightMap_algebraMap {k F K : Type*} [Field k] [Field F] [Algebra k F]
    [Field K] [Algebra k K] (c : k) :
    tensorRightMap k K F (algebraMap k F c) =
      algebraMap K (FractionRing (K ⊗[k] F)) (algebraMap k K c) := by
  rw [tensorRightMap_apply, ← mul_one (algebraMap k F c), ← Algebra.smul_def,
    ← TensorProduct.smul_tmul, Algebra.smul_def, mul_one,
    IsScalarTower.algebraMap_apply K (K ⊗[k] F) (FractionRing (K ⊗[k] F))]
  rfl

private theorem derivativeOfSeparating_tensorRightMap {k F K : Type*} [Field k]
    [IsAlgClosed k] [Field F] [Algebra k F] (hF : IsFunctionField k F) [Field K] [Algebra k K]
    [IsDomain (K ⊗[k] F)] (hFK : IsFunctionField K (FractionRing (K ⊗[k] F)))
    {x : F} (hx : Transcendental k x) [Algebra.IsSeparable k⟮x⟯ F]
    [Algebra.IsSeparable K⟮tensorRightMap k K F x⟯ (FractionRing (K ⊗[k] F))] (y : F) :
    derivativeOfSeparating (transcendental_tensorRightMap hF K hFK hx)
        (tensorRightMap k K F y) =
      tensorRightMap k K F (derivativeOfSeparating hx y) := by
  let _ : Algebra F (FractionRing (K ⊗[k] F)) := (tensorRightMap k K F).toRingHom.toAlgebra
  have htower_kK : ∀ c : k, algebraMap k (FractionRing (K ⊗[k] F)) c =
      algebraMap K (FractionRing (K ⊗[k] F)) (algebraMap k K c) := fun c ↦ by
    rw [IsScalarTower.algebraMap_apply k (K ⊗[k] F) (FractionRing (K ⊗[k] F)),
      IsScalarTower.algebraMap_apply k K (K ⊗[k] F),
      ← IsScalarTower.algebraMap_apply K (K ⊗[k] F) (FractionRing (K ⊗[k] F))]
  have _ : IsScalarTower k F (FractionRing (K ⊗[k] F)) :=
    IsScalarTower.of_algebraMap_eq fun c ↦ (htower_kK c).trans (tensorRightMap_algebraMap c).symm
  have _ : IsScalarTower k K (FractionRing (K ⊗[k] F)) := IsScalarTower.of_algebraMap_eq htower_kK
  have h := (((derivativeOfSeparating
      (transcendental_tensorRightMap hF K hFK hx)).restrictScalars k).compAlgebraMap F)
    |>.apply_eq_derivativeOfSeparating_smul hx y
  change derivativeOfSeparating (transcendental_tensorRightMap hF K hFK hx)
      (tensorRightMap k K F y) =
    tensorRightMap k K F (derivativeOfSeparating hx y) *
      derivativeOfSeparating (transcendental_tensorRightMap hF K hFK hx)
        (tensorRightMap k K F x) at h
  rw [derivativeOfSeparating_self, mul_one] at h
  exact h

private theorem weilDifferentialOfSeparating_sub_const_eq {K F_K : Type*} [Field K]
    [IsAlgClosed K] [Field F_K] [Algebra K F_K] (hFK : IsFunctionField K F_K) {u : F_K}
    (hu : Transcendental K u) [Algebra.IsSeparable K⟮u⟯ F_K] (a : K)
    (ht : Transcendental K (u - algebraMap K F_K a))
    [Algebra.IsSeparable K⟮u - algebraMap K F_K a⟯ F_K] :
    weilDifferentialOfSeparating hFK ht = weilDifferentialOfSeparating hFK hu := by
  let _ := weilDifferentialSpaceModule hFK
  have h1 := weilDifferentialOfSeparating_eq_derivativeOfSeparating_smul hFK
    isIntegrallyClosedIn_of_isAlgClosed hu ht
  have hder : derivativeOfSeparating hu (u - algebraMap K F_K a) = 1 := by
    rw [map_sub, Derivation.map_algebraMap, sub_zero, derivativeOfSeparating_self]
  rw [hder, one_smul] at h1
  exact h1

private theorem repartitionDualMul_algebraMap_mul {K E : Type*} [Field K] [Field E] [Algebra K E]
    (hE : IsFunctionField K E) (c : K) (g : E) (ω : Module.Dual K ↥(repartitionSpace K E)) :
    repartitionDualMul hE (algebraMap K E c * g) ω = c • repartitionDualMul hE g ω := by
  ext a
  simp only [repartitionDualMul_apply_apply, LinearMap.smul_apply]
  have hmul : repartitionMul hE (algebraMap K E c * g) a = c • repartitionMul hE g a :=
    Subtype.ext <| funext fun Q ↦ by
      rw [congrFun (coe_repartitionMul_apply hE _ a) Q, Submodule.coe_smul, Pi.smul_apply,
        Pi.smul_apply, congrFun (coe_repartitionMul_apply hE _ a) Q, Pi.smul_apply]
      simp [Algebra.smul_def, mul_assoc]
  rw [hmul, map_smul]

private theorem weilDifferentialOrder_graphPlace_eq {k F K : Type*} [Field k] [CharZero k]
    [IsAlgClosed k] [Field F] [Algebra k F] (hF : IsFunctionField k F) [Field K] [CharZero K]
    [IsAlgClosed K] [Algebra k K] [IsDomain (K ⊗[k] F)]
    (hFK : IsFunctionField K (FractionRing (K ⊗[k] F))) (τ : F →ₐ[k] K)
    {x : F} (hx : Transcendental k x)
    [Algebra.IsSeparable K⟮tensorRightMap k K F x⟯ (FractionRing (K ⊗[k] F))]
    {η : Module.Dual K ↥(repartitionSpace K (FractionRing (K ⊗[k] F)))}
    (hmemη : η ∈ weilDifferentialSpace K (FractionRing (K ⊗[k] F))) (hη_ne : η ≠ 0)
    (g : FractionRing (K ⊗[k] F))
    (hη : η = repartitionDualMul hFK g
      (weilDifferentialOfSeparating hFK (transcendental_tensorRightMap hF K hFK hx)).1) :
    weilDifferentialOrder hFK isIntegrallyClosedIn_of_isAlgClosed hmemη hη_ne
        (graphPlace hF K hFK τ) =
      (graphPlace hF K hFK τ).ord g := by
  let F_K := FractionRing (K ⊗[k] F)
  let hxK := transcendental_tensorRightMap hF K hFK hx
  let tQ : F_K := tensorRightMap k K F x - algebraMap K F_K (τ x)
  have htQ_ord : (graphPlace hF K hFK τ).ord tQ = 1 := graphPlace_ord_sub_eq_one hF K hFK τ hx
  have htQ_tr : Transcendental K tQ :=
    (graphPlace hF K hFK τ).transcendental_of_ord_ne_zero (by rw [htQ_ord]; exact one_ne_zero)
  have _ := isSeparable_adjoin_of_charZero hFK htQ_tr
  have _ : Algebra.IsSeparable K (graphPlace hF K hFK τ).ResidueField :=
    (graphPlace hF K hFK τ).isSeparable_residueField_of_degree_eq_one
      ((graphPlace hF K hFK τ).degree_eq_one_of_isAlgClosed_of_isFunctionField hFK)
  have hdtQ_eq := weilDifferentialOfSeparating_sub_const_eq hFK hxK (τ x) htQ_tr
  have hη_tQ : η = repartitionDualMul hFK g (weilDifferentialOfSeparating hFK htQ_tr).1 := by
    rw [hdtQ_eq]; exact hη
  have heq_ord := weilDifferentialOrder_eq_ord_add_of_eq_repartitionDualMul hFK
    isIntegrallyClosedIn_of_isAlgClosed hmemη hη_ne
    (weilDifferentialOfSeparating hFK htQ_tr).2
    (fun h0 ↦ weilDifferentialOfSeparating_ne_zero hFK htQ_tr (Subtype.ext h0))
    hη_tQ (graphPlace hF K hFK τ)
  have hdtQ0 := weilDifferentialOrder_weilDifferentialOfSeparating_eq_zero hFK
    isIntegrallyClosedIn_of_isAlgClosed htQ_tr htQ_ord
  omega

private theorem regularDiffBaseChange_aux {k F : Type*} [Field k] [CharZero k] [IsAlgClosed k]
    [Field F] [Algebra k F] (hF : IsFunctionField k F) (K : Type*) [Field K] [IsAlgClosed K]
    [Algebra k K] [IsDomain (K ⊗[k] F)] (hFK : IsFunctionField K (FractionRing (K ⊗[k] F)))
    (ω : RegularDiff k F) :
    let F_K := FractionRing (K ⊗[k] F)
    have _ : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
    have _ : CharZero F_K := charZero_of_injective_algebraMap (algebraMap K F_K).injective
    let x := hF.exists_transcendental.choose
    let hx := hF.exists_transcendental.choose_spec
    let hxK := transcendental_tensorRightMap hF K hFK hx
    have _ : CharZero K⟮tensorRightMap k K F x⟯ :=
      charZero_of_injective_algebraMap (algebraMap K _).injective
    have _ : FiniteDimensional K⟮tensorRightMap k K F x⟯ F_K := hFK.finiteDimensional_adjoin hxK
    have _ : Algebra.IsSeparable K⟮tensorRightMap k K F x⟯ F_K := inferInstance
    repartitionDualMul hFK
        (tensorRightMap k K F (regularDiffCoord hF isIntegrallyClosedIn_of_isAlgClosed hx ω))
        (weilDifferentialOfSeparating hFK hxK : Module.Dual K _) ∈
      weilDifferentialFiltration (0 : Divisor K F_K) := by
  intro F_K _ _ x hx hxK _ _ _
  have _ : CharZero F := charZero_of_injective_algebraMap (algebraMap k F).injective
  have _ : CharZero k⟮x⟯ := charZero_of_injective_algebraMap (algebraMap k _).injective
  have _ : FiniteDimensional k⟮x⟯ F := hF.finiteDimensional_adjoin hx
  have _ : Algebra.IsSeparable k⟮x⟯ F := inferInstance
  let g_x := regularDiffCoord hF isIntegrallyClosedIn_of_isAlgClosed hx ω
  let η : Module.Dual K ↥(repartitionSpace K F_K) :=
    repartitionDualMul hFK (tensorRightMap k K F g_x)
      (weilDifferentialOfSeparating hFK hxK).1
  by_cases hg0 : g_x = 0
  · have hη0 : η = 0 := by
      dsimp only [η]; rw [hg0, map_zero, repartitionDualMul_zero_left]
    change η ∈ _; rw [hη0]; exact Submodule.zero_mem _
  · have hω_ne : ω.1 ≠ 0 := fun h0 ↦ hg0 <| by
      have : ω = 0 := Subtype.ext h0
      dsimp only [g_x]; rw [this]
      exact regularDiffCoord_zero hF isIntegrallyClosedIn_of_isAlgClosed hx
    have hmemη : η ∈ weilDifferentialSpace K F_K :=
      repartitionDualMul_mem_weilDifferentialSpace hFK _ (weilDifferentialOfSeparating hFK hxK).2
    have hgxK_ne : tensorRightMap k K F g_x ≠ 0 := fun h0 ↦
      hg0 ((tensorRightMap k K F).injective (h0.trans (map_zero _).symm))
    have hη_ne : η ≠ 0 := repartitionDualMul_ne_zero hFK hgxK_ne
      (fun h0 ↦ weilDifferentialOfSeparating_ne_zero hFK hxK (Subtype.ext h0))
    rw [mem_weilDifferentialFiltration_zero_iff_forall_order_nonneg hFK
      isIntegrallyClosedIn_of_isAlgClosed hmemη hη_ne]
    intro Q
    let _ := weilDifferentialSpaceModule hFK
    rcases place_eq_constPlace_or_graphPlace hF K hFK Q with ⟨P, rfl⟩ | ⟨τ, rfl⟩
    · obtain ⟨tP, htP, -⟩ := P.exists_ord_eq_one_and_forall_mem_ord_eq_zero ∅
      have htP_tr : Transcendental k tP :=
        P.transcendental_of_ord_ne_zero (by rw [htP]; exact one_ne_zero)
      have htPK_tr : Transcendental K (tensorRightMap k K F tP) :=
        transcendental_tensorRightMap hF K hFK htP_tr
      have _ : CharZero k⟮tP⟯ := charZero_of_injective_algebraMap (algebraMap k _).injective
      have _ : CharZero K⟮tensorRightMap k K F tP⟯ :=
        charZero_of_injective_algebraMap (algebraMap K _).injective
      have _ : FiniteDimensional k⟮tP⟯ F := hF.finiteDimensional_adjoin htP_tr
      have _ : FiniteDimensional K⟮tensorRightMap k K F tP⟯ F_K :=
        hFK.finiteDimensional_adjoin htPK_tr
      have _ : Algebra.IsSeparable k⟮tP⟯ F := inferInstance
      have _ : Algebra.IsSeparable K⟮tensorRightMap k K F tP⟯ F_K := inferInstance
      have _ : Algebra.IsSeparable k P.ResidueField :=
        P.isSeparable_residueField_of_degree_eq_one
          (P.degree_eq_one_of_isAlgClosed_of_isFunctionField hF)
      have _ : Algebra.IsSeparable K (constPlace hF K hFK P).ResidueField :=
        (constPlace hF K hFK P).isSeparable_residueField_of_degree_eq_one
          ((constPlace hF K hFK P).degree_eq_one_of_isAlgClosed_of_isFunctionField hFK)
      let g_t := regularDiffCoord hF isIntegrallyClosedIn_of_isAlgClosed htP_tr ω
      have hord_gt : 0 ≤ P.ord g_t := by
        have hregP := (mem_weilDifferentialFiltration_zero_iff_forall_order_nonneg hF
          isIntegrallyClosedIn_of_isAlgClosed (regularDiffToSpace ω).2 hω_ne).mp ω.2 P
        have hωt := coe_regularDiff_eq_mul_dx hF isIntegrallyClosedIn_of_isAlgClosed htP_tr ω
        have heq_ord := weilDifferentialOrder_eq_ord_add_of_eq_repartitionDualMul hF
          isIntegrallyClosedIn_of_isAlgClosed (regularDiffToSpace ω).2 hω_ne
          (weilDifferentialOfSeparating hF htP_tr).2
          (fun h0 ↦ weilDifferentialOfSeparating_ne_zero hF htP_tr (Subtype.ext h0)) hωt P
        have hdt0 := weilDifferentialOrder_weilDifferentialOfSeparating_eq_zero hF
          isIntegrallyClosedIn_of_isAlgClosed htP_tr htP
        change 0 ≤ P.ord (regularDiffCoord hF isIntegrallyClosedIn_of_isAlgClosed htP_tr ω)
        omega
      have hη_t : η = repartitionDualMul hFK (tensorRightMap k K F g_t)
          (weilDifferentialOfSeparating hFK htPK_tr).1 := by
        have hch := regularDiffCoord_change_var hF isIntegrallyClosedIn_of_isAlgClosed hx htP_tr ω
        have hder := derivativeOfSeparating_tensorRightMap hF hFK hx tP
        have hdtK_val : (weilDifferentialOfSeparating hFK htPK_tr).1 =
            repartitionDualMul hFK (derivativeOfSeparating hxK (tensorRightMap k K F tP))
              (weilDifferentialOfSeparating hFK hxK).1 := by
          rw [weilDifferentialOfSeparating_eq_derivativeOfSeparating_smul hFK
            isIntegrallyClosedIn_of_isAlgClosed hxK htPK_tr, coe_weilDifferentialSpaceModule_smul]
        have hmul_eq : tensorRightMap k K F g_x =
            tensorRightMap k K F g_t * derivativeOfSeparating hxK (tensorRightMap k K F tP) := by
          dsimp only [g_x, g_t]; rw [hch, map_mul, ← hder]
        dsimp only [η]
        rw [hmul_eq, hdtK_val]
        exact (repartitionDualMul_repartitionDualMul hFK _ _ _).symm
      have htPK_ord : (constPlace hF K hFK P).ord (tensorRightMap k K F tP) = 1 := by
        rw [constPlace_ord_tensorRightMap, htP]
      have heq_ord := weilDifferentialOrder_eq_ord_add_of_eq_repartitionDualMul hFK
        isIntegrallyClosedIn_of_isAlgClosed hmemη hη_ne
        (weilDifferentialOfSeparating hFK htPK_tr).2
        (fun h0 ↦ weilDifferentialOfSeparating_ne_zero hFK htPK_tr (Subtype.ext h0))
        hη_t (constPlace hF K hFK P)
      have hdtK0 := weilDifferentialOrder_weilDifferentialOfSeparating_eq_zero hFK
        isIntegrallyClosedIn_of_isAlgClosed htPK_tr htPK_ord
      rw [heq_ord, hdtK0, add_zero, constPlace_ord_tensorRightMap]; exact hord_gt
    · rw [weilDifferentialOrder_graphPlace_eq hF hFK τ hx hmemη hη_ne (tensorRightMap k K F g_x)
        rfl, ← Place.mem_integers_iff_ord_nonneg]
      exact tensorRightMap_mem_integers_graphPlace hF K hFK τ g_x

/-- **Base change of regular Weil differentials** `RegularDiff k F →ₗ[k] RegularDiff K F_K`
sending `g · dx ↦ (1 ⊗ g) · d(1 ⊗ x)`. -/
noncomputable def regularDiffBaseChange {k F : Type*} [Field k] [CharZero k] [IsAlgClosed k]
    [Field F] [Algebra k F] (hF : IsFunctionField k F) (K : Type*) [Field K] [IsAlgClosed K]
    [Algebra k K] [IsDomain (K ⊗[k] F)] (hFK : IsFunctionField K (FractionRing (K ⊗[k] F))) :
    RegularDiff k F →ₗ[k] RegularDiff K (FractionRing (K ⊗[k] F)) :=
  let F_K := FractionRing (K ⊗[k] F)
  have _ : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  have _ : CharZero F_K := charZero_of_injective_algebraMap (algebraMap K F_K).injective
  let x := hF.exists_transcendental.choose
  let hx := hF.exists_transcendental.choose_spec
  let hxK := transcendental_tensorRightMap hF K hFK hx
  have _ : CharZero K⟮tensorRightMap k K F x⟯ :=
    charZero_of_injective_algebraMap (algebraMap K _).injective
  have _ : FiniteDimensional K⟮tensorRightMap k K F x⟯ F_K := hFK.finiteDimensional_adjoin hxK
  have _ : Algebra.IsSeparable K⟮tensorRightMap k K F x⟯ F_K := inferInstance
  { toFun := fun ω ↦ ⟨repartitionDualMul hFK
        (tensorRightMap k K F (regularDiffCoord hF isIntegrallyClosedIn_of_isAlgClosed hx ω))
        (weilDifferentialOfSeparating hFK hxK).1,
      regularDiffBaseChange_aux hF K hFK ω⟩
    map_add' := fun ω₁ ω₂ ↦ Subtype.ext (by
      change repartitionDualMul hFK _ _ =
        repartitionDualMul hFK _ _ + repartitionDualMul hFK _ _
      rw [regularDiffCoord_add, map_add, repartitionDualMul_add_left])
    map_smul' := fun c ω ↦ Subtype.ext (by
      have harg : tensorRightMap k K F
          (regularDiffCoord hF isIntegrallyClosedIn_of_isAlgClosed hx (c • ω)) =
          algebraMap K F_K (algebraMap k K c) * tensorRightMap k K F
            (regularDiffCoord hF isIntegrallyClosedIn_of_isAlgClosed hx ω) := by
        rw [regularDiffCoord_smul, map_mul, tensorRightMap_algebraMap]
      change repartitionDualMul hFK _ _ = c • repartitionDualMul hFK _ _
      rw [harg, repartitionDualMul_algebraMap_mul hFK (algebraMap k K c),
        IsScalarTower.algebraMap_smul]) }

theorem regularDiffCoord_baseChange {k F : Type*} [Field k] [CharZero k] [IsAlgClosed k]
    [Field F] [Algebra k F] (hF : IsFunctionField k F) (K : Type*) [Field K] [IsAlgClosed K]
    [Algebra k K] [IsDomain (K ⊗[k] F)] (hFK : IsFunctionField K (FractionRing (K ⊗[k] F)))
    {y : F} (hy : Transcendental k y) (ω : RegularDiff k F) :
    have _ : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
    regularDiffCoord hFK isIntegrallyClosedIn_of_isAlgClosed
        (transcendental_tensorRightMap hF K hFK hy) (regularDiffBaseChange hF K hFK ω) =
      tensorRightMap k K F (regularDiffCoord hF isIntegrallyClosedIn_of_isAlgClosed hy ω) := by
  intro _
  let F_K := FractionRing (K ⊗[k] F)
  have _ : CharZero F := charZero_of_injective_algebraMap (algebraMap k F).injective
  have _ : CharZero F_K := charZero_of_injective_algebraMap (algebraMap K F_K).injective
  let _x := hF.exists_transcendental.choose
  let hx := hF.exists_transcendental.choose_spec
  let hxK := transcendental_tensorRightMap hF K hFK hx
  let hyK := transcendental_tensorRightMap hF K hFK hy
  have _ := isSeparable_adjoin_of_charZero hF hx
  have _ := isSeparable_adjoin_of_charZero hFK hxK
  have _ := isSeparable_adjoin_of_charZero hFK hyK
  have h1 : regularDiffCoord hFK isIntegrallyClosedIn_of_isAlgClosed hxK
      (regularDiffBaseChange hF K hFK ω) =
      tensorRightMap k K F (regularDiffCoord hF isIntegrallyClosedIn_of_isAlgClosed hx ω) :=
    regularDiffCoord_eq_of_eq_mul_dx hFK isIntegrallyClosedIn_of_isAlgClosed hxK _ _ rfl
  have hchF := regularDiffCoord_change_var hF isIntegrallyClosedIn_of_isAlgClosed hx hy ω
  have hchK := regularDiffCoord_change_var hFK isIntegrallyClosedIn_of_isAlgClosed hxK hyK
    (regularDiffBaseChange hF K hFK ω)
  have hder := derivativeOfSeparating_tensorRightMap hF hFK hx y
  have hder_ne : derivativeOfSeparating hxK (tensorRightMap k K F y) ≠ 0 :=
    derivativeOfSeparating_ne_zero hxK
  rw [h1, hchF, map_mul, ← hder] at hchK
  exact mul_right_cancel₀ hder_ne hchK.symm

/-- **Base-change spanning theorem**: `regularDiffBaseChange` maps `Ω¹_reg(F / k)` onto a
`K`-spanning subset of `Ω¹_reg(F_K / K)`. -/
theorem span_range_regularDiffBaseChange_eq_top {k F : Type*} [Field k] [CharZero k]
    [IsAlgClosed k] [Field F] [Algebra k F] (hF : IsFunctionField k F) (K : Type*) [Field K]
    [IsAlgClosed K] [Algebra k K] [IsDomain (K ⊗[k] F)]
    (hFK : IsFunctionField K (FractionRing (K ⊗[k] F))) :
    Submodule.span K (Set.range (regularDiffBaseChange hF K hFK)) = ⊤ := by
  have _ : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  let _ : AddCommGroup (RegularDiff k F) := Submodule.addCommGroup _
  let _ : AddCommGroup (RegularDiff K (FractionRing (K ⊗[k] F))) := Submodule.addCommGroup _
  have _ : FiniteDimensional k (RegularDiff k F) := finiteDimensional_regularDiff hF
  have _ : FiniteDimensional K (RegularDiff K (FractionRing (K ⊗[k] F))) :=
    finiteDimensional_regularDiff hFK
  let g := genus k F
  have hrankF : Module.finrank k (RegularDiff k F) = g :=
    finrank_regularDiff hF isIntegrallyClosedIn_of_isAlgClosed
  have hrankK : Module.finrank K (RegularDiff K (FractionRing (K ⊗[k] F))) = g := by
    rw [finrank_regularDiff hFK isIntegrallyClosedIn_of_isAlgClosed,
      genus_fractionRing_tensorProduct_eq hF K hFK]
  let b : Module.Basis (Fin g) k (RegularDiff k F) :=
    (Module.finBasis k (RegularDiff k F)).reindex (finCongr hrankF)
  let _x := hF.exists_transcendental.choose
  let hx := hF.exists_transcendental.choose_spec
  let hxK := transcendental_tensorRightMap hF K hFK hx
  have hcoord_lin : LinearIndependent k (fun i : Fin g ↦
      regularDiffCoord hF isIntegrallyClosedIn_of_isAlgClosed hx (b i)) := by
    let φ : RegularDiff k F →ₗ[k] F :=
      { toFun := regularDiffCoord hF isIntegrallyClosedIn_of_isAlgClosed hx
        map_add' := regularDiffCoord_add hF isIntegrallyClosedIn_of_isAlgClosed hx
        map_smul' := fun c ω ↦ by
          simpa [Algebra.smul_def] using
            regularDiffCoord_smul hF isIntegrallyClosedIn_of_isAlgClosed hx c ω }
    exact b.linearIndependent.map' φ
      (LinearMap.ker_eq_bot.mpr
        (regularDiffCoord_injective hF isIntegrallyClosedIn_of_isAlgClosed hx))
  have hK_lin : LinearIndependent K (fun i : Fin g ↦ regularDiffBaseChange hF K hFK (b i)) := by
    rw [linearIndependent_iff']
    intro s c hsum i hi
    have hcoord_sum : ∑ j ∈ s, c j • tensorRightMap k K F
        (regularDiffCoord hF isIntegrallyClosedIn_of_isAlgClosed hx (b j)) = 0 := by
      have h0 := congrArg (regularDiffCoord hFK isIntegrallyClosedIn_of_isAlgClosed hxK) hsum
      rw [regularDiffCoord_zero] at h0
      have hlin_K : ∀ t : Finset (Fin g),
          regularDiffCoord hFK isIntegrallyClosedIn_of_isAlgClosed hxK
            (∑ j ∈ t, c j • regularDiffBaseChange hF K hFK (b j)) =
          ∑ j ∈ t, c j • tensorRightMap k K F
            (regularDiffCoord hF isIntegrallyClosedIn_of_isAlgClosed hx (b j)) := fun t ↦ by
        classical
        induction t using Finset.induction with
        | empty => simp [regularDiffCoord_zero]
        | insert a t ha ih =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha, regularDiffCoord_add, ih,
            regularDiffCoord_smul, regularDiffCoord_baseChange, Algebra.smul_def]
      rw [hlin_K s] at h0; exact h0
    exact linearIndependent_iff'.mp (linearIndependent_tensorRightMap hcoord_lin)
      s c hcoord_sum i hi
  by_cases hg0 : g = 0
  · have hrank0 : Module.finrank K (RegularDiff K (FractionRing (K ⊗[k] F))) = 0 :=
      hrankK.trans hg0
    have hsub : Subsingleton (RegularDiff K (FractionRing (K ⊗[k] F))) :=
      Module.finrank_zero_iff.mp hrank0
    ext ω; simp [Subsingleton.elim ω 0]
  · have _ : Nonempty (Fin g) := ⟨⟨0, Nat.pos_of_ne_zero hg0⟩⟩
    have htop_b : Submodule.span K (Set.range (fun i : Fin g ↦
        regularDiffBaseChange hF K hFK (b i))) = ⊤ :=
      hK_lin.span_eq_top_of_card_eq_finrank (by rw [Fintype.card_fin, hrankK])
    refine top_unique (htop_b ▸ Submodule.span_mono ?_)
    rintro _ ⟨i, rfl⟩
    exact ⟨b i, rfl⟩

/-- The `d(1 ⊗ x)`-coordinate of any regular differential `ω ∈ Ω¹_reg(F_K / K)` is integral at
every graph place `graphPlace τ`. -/
theorem regularDiffCoord_mem_integers_graphPlace {k F : Type*} [Field k] [CharZero k]
    [IsAlgClosed k] [Field F] [Algebra k F] (hF : IsFunctionField k F) (K : Type*) [Field K]
    [IsAlgClosed K] [Algebra k K] [IsDomain (K ⊗[k] F)]
    (hFK : IsFunctionField K (FractionRing (K ⊗[k] F))) (τ : F →ₐ[k] K)
    {x : F} (hx : Transcendental k x) (ω : RegularDiff K (FractionRing (K ⊗[k] F))) :
    have _ : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
    regularDiffCoord hFK isIntegrallyClosedIn_of_isAlgClosed
        (transcendental_tensorRightMap hF K hFK hx) ω ∈ (graphPlace hF K hFK τ).integers := by
  intro _
  let hxK := transcendental_tensorRightMap hF K hFK hx
  have _ := isSeparable_adjoin_of_charZero hFK hxK
  let g := regularDiffCoord hFK isIntegrallyClosedIn_of_isAlgClosed hxK ω
  by_cases hg0 : g = 0
  · change g ∈ _; rw [hg0]; exact zero_mem _
  · have hω_ne : (regularDiffToSpace ω).1 ≠ 0 := fun h0 ↦ hg0 <| by
      have : ω = 0 := Subtype.ext h0
      dsimp only [g]; rw [this]
      exact regularDiffCoord_zero hFK isIntegrallyClosedIn_of_isAlgClosed hxK
    have hreg := (mem_weilDifferentialFiltration_zero_iff_forall_order_nonneg hFK
      isIntegrallyClosedIn_of_isAlgClosed (regularDiffToSpace ω).2 hω_ne).mp ω.2
      (graphPlace hF K hFK τ)
    have hord_eq := weilDifferentialOrder_graphPlace_eq hF hFK τ hx (regularDiffToSpace ω).2 hω_ne
      g (coe_regularDiff_eq_mul_dx hFK isIntegrallyClosedIn_of_isAlgClosed hxK ω)
    rw [Place.mem_integers_iff_ord_nonneg]
    change 0 ≤ (graphPlace hF K hFK τ).ord g
    omega

/-- `K`-linear evaluation of a regular differential `ω ∈ Ω¹_reg(F_K / K)` at `graphPlace τ` in the
local uniformizer `t_τ = 1 ⊗ x - τ(x)` (`x = hF.exists_transcendental.choose`). -/
noncomputable def graphPlaceEval {k F : Type*} [Field k] [CharZero k] [IsAlgClosed k] [Field F]
    [Algebra k F] (hF : IsFunctionField k F) (K : Type*) [Field K] [IsAlgClosed K] [Algebra k K]
    [IsDomain (K ⊗[k] F)] (hFK : IsFunctionField K (FractionRing (K ⊗[k] F))) (τ : F →ₐ[k] K) :
    RegularDiff K (FractionRing (K ⊗[k] F)) →ₗ[K] K :=
  have _ : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  let _x := hF.exists_transcendental.choose
  let hx := hF.exists_transcendental.choose_spec
  let hxK := transcendental_tensorRightMap hF K hFK hx
  { toFun := fun ω ↦ placeVal hFK (graphPlace hF K hFK τ)
      (regularDiffCoord hFK isIntegrallyClosedIn_of_isAlgClosed hxK ω)
    map_add' := fun ω₁ ω₂ ↦ by
      rw [regularDiffCoord_add, placeVal_add hFK (graphPlace hF K hFK τ)
        (regularDiffCoord_mem_integers_graphPlace hF K hFK τ hx ω₁)
        (regularDiffCoord_mem_integers_graphPlace hF K hFK τ hx ω₂)]
    map_smul' := fun c ω ↦ by
      rw [regularDiffCoord_smul, placeVal_mul hFK (graphPlace hF K hFK τ)
        ((graphPlace hF K hFK τ).algebraMap_mem_integers c)
        (regularDiffCoord_mem_integers_graphPlace hF K hFK τ hx ω),
        placeVal_algebraMap, RingHom.id_apply, smul_eq_mul] }

theorem graphPlaceEval_baseChange {k F : Type*} [Field k] [CharZero k] [IsAlgClosed k] [Field F]
    [Algebra k F] (hF : IsFunctionField k F) (K : Type*) [Field K] [IsAlgClosed K] [Algebra k K]
    [IsDomain (K ⊗[k] F)] (hFK : IsFunctionField K (FractionRing (K ⊗[k] F))) (τ : F →ₐ[k] K)
    (ω₀ : RegularDiff k F) :
    graphPlaceEval hF K hFK τ (regularDiffBaseChange hF K hFK ω₀) =
      τ (regularDiffCoord hF isIntegrallyClosedIn_of_isAlgClosed
        hF.exists_transcendental.choose_spec ω₀) := by
  have _ : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  dsimp only [graphPlaceEval, LinearMap.coe_mk, AddHom.coe_mk]
  rw [regularDiffCoord_baseChange, placeVal_graphPlace_tensorRightMap]

private theorem mem_weilDifferentialFiltration_ofPoint_iff {K E : Type*} [Field K] [IsAlgClosed K]
    [Field E] [Algebra K E] (hE : IsFunctionField K E) {ω : RegularDiff K E}
    (hω0 : (regularDiffToSpace ω).1 ≠ 0) (Q : Place K E) :
    ω.1 ∈ weilDifferentialFiltration (WeilDivisor.ofPoint Q) ↔
      1 ≤ weilDifferentialOrder hE isIntegrallyClosedIn_of_isAlgClosed
        (regularDiffToSpace ω).2 hω0 Q := by
  have hreg := (mem_weilDifferentialFiltration_zero_iff_forall_order_nonneg hE
    isIntegrallyClosedIn_of_isAlgClosed (regularDiffToSpace ω).2 hω0).mp ω.2
  rw [← coe_regularDiffToSpace ω,
    mem_weilDifferentialFiltration_iff_le_weilDifferentialDivisor hE
      isIntegrallyClosedIn_of_isAlgClosed (regularDiffToSpace ω).2 hω0, WeilDivisor.le_iff]
  constructor
  · intro hle
    have h1 := hle Q
    rw [WeilDivisor.coeff_ofPoint_self, coeff_weilDifferentialDivisor] at h1
    exact h1
  · intro h1 R
    by_cases hR : R = Q
    · subst hR; rw [WeilDivisor.coeff_ofPoint_self, coeff_weilDifferentialDivisor]; exact h1
    · rw [WeilDivisor.coeff_ofPoint_of_ne hR, coeff_weilDifferentialDivisor]; exact hreg R

private theorem mem_weilDifferentialFiltration_ofFinset_iff {K E : Type*} [Field K] [IsAlgClosed K]
    [Field E] [Algebra K E] (hE : IsFunctionField K E) {ω : RegularDiff K E}
    (hω0 : (regularDiffToSpace ω).1 ≠ 0) (S : Finset (Place K E)) :
    ω.1 ∈ weilDifferentialFiltration (WeilDivisor.ofFinset S) ↔
      ∀ Q ∈ S, ω.1 ∈ weilDifferentialFiltration (WeilDivisor.ofPoint Q) := by
  classical
  have hreg := (mem_weilDifferentialFiltration_zero_iff_forall_order_nonneg hE
    isIntegrallyClosedIn_of_isAlgClosed (regularDiffToSpace ω).2 hω0).mp ω.2
  rw [← coe_regularDiffToSpace ω,
    mem_weilDifferentialFiltration_iff_le_weilDifferentialDivisor hE
      isIntegrallyClosedIn_of_isAlgClosed (regularDiffToSpace ω).2 hω0, WeilDivisor.le_iff]
  constructor
  · intro hle Q hQS
    rw [coe_regularDiffToSpace ω, mem_weilDifferentialFiltration_ofPoint_iff hE hω0]
    have h1 := hle Q
    rw [WeilDivisor.coeff_ofFinset, ite_eq_left_iff.mpr fun h ↦ absurd hQS h,
      coeff_weilDifferentialDivisor] at h1
    exact h1
  · intro hall R
    rw [WeilDivisor.coeff_ofFinset, coeff_weilDifferentialDivisor]
    split_ifs with hRS
    · exact (mem_weilDifferentialFiltration_ofPoint_iff hE hω0 R).mp
        ((coe_regularDiffToSpace ω) ▸ hall R hRS)
    · exact hreg R

/-- A regular differential `ω ∈ Ω¹_reg(F_K / K)` vanishes at `graphPlace τ` under `graphPlaceEval`
if and only if `ω ∈ Ω(ofPoint (graphPlace τ))`. -/
theorem graphPlaceEval_eq_zero_iff {k F : Type*} [Field k] [CharZero k] [IsAlgClosed k] [Field F]
    [Algebra k F] (hF : IsFunctionField k F) (K : Type*) [Field K] [IsAlgClosed K] [Algebra k K]
    [IsDomain (K ⊗[k] F)] (hFK : IsFunctionField K (FractionRing (K ⊗[k] F))) (τ : F →ₐ[k] K)
    (ω : RegularDiff K (FractionRing (K ⊗[k] F))) :
    graphPlaceEval hF K hFK τ ω = 0 ↔
      ω.1 ∈ weilDifferentialFiltration (WeilDivisor.ofPoint (graphPlace hF K hFK τ)) := by
  have _ : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  let _x := hF.exists_transcendental.choose
  let hx := hF.exists_transcendental.choose_spec
  let hxK := transcendental_tensorRightMap hF K hFK hx
  have _ := isSeparable_adjoin_of_charZero hFK hxK
  by_cases hω0 : ω.1 = 0
  · have hωz : ω = 0 := Subtype.ext hω0
    subst hωz; simp
  · let g := regularDiffCoord hFK isIntegrallyClosedIn_of_isAlgClosed hxK ω
    have hg_ne : g ≠ 0 := fun h0 ↦ hω0 <| by
      rw [coe_regularDiff_eq_mul_dx hFK isIntegrallyClosedIn_of_isAlgClosed hxK ω]
      change repartitionDualMul hFK g _ = 0
      rw [h0, repartitionDualMul_zero_left]
    have hg_int := regularDiffCoord_mem_integers_graphPlace hF K hFK τ hx ω
    have hω0' : (regularDiffToSpace ω).1 ≠ 0 := hω0
    have hord_eq := weilDifferentialOrder_graphPlace_eq hF hFK τ hx (regularDiffToSpace ω).2 hω0'
      g (coe_regularDiff_eq_mul_dx hFK isIntegrallyClosedIn_of_isAlgClosed hxK ω)
    rw [mem_weilDifferentialFiltration_ofPoint_iff hFK hω0', hord_eq]
    exact ⟨ord_pos_of_placeVal_eq_zero hFK _ hg_int hg_ne,
      placeVal_eq_zero_of_ord_pos hFK _ hg_int⟩

/-- **Surjectivity of joint graph-place evaluation** on a finite set `S` of graph places whose
reduced divisor `ofFinset S` has `dim (ofFinset S) = 1`. -/
theorem exists_regularDiff_graphPlaceEval_eq_indicator {k F : Type*} [Field k] [CharZero k]
    [IsAlgClosed k] [Field F] [Algebra k F] (hF : IsFunctionField k F) (K : Type*) [Field K]
    [IsAlgClosed K] [Algebra k K] [IsDomain (K ⊗[k] F)]
    (hFK : IsFunctionField K (FractionRing (K ⊗[k] F))) (T : Finset (F →ₐ[k] K))
    (S : Finset (Place K (FractionRing (K ⊗[k] F))))
    (hS : ∀ Q, Q ∈ S ↔ ∃ τ ∈ T, Q = graphPlace hF K hFK τ)
    (hdim : Divisor.dim (WeilDivisor.ofFinset S) = 1)
    {τ₀ : F →ₐ[k] K} (hτ₀ : τ₀ ∈ T) :
    ∃ ω : RegularDiff K (FractionRing (K ⊗[k] F)),
      graphPlaceEval hF K hFK τ₀ ω = 1 ∧
      ∀ τ ∈ T, τ ≠ τ₀ → graphPlaceEval hF K hFK τ ω = 0 := by
  classical
  have _ : FiniteDimensional K (RegularDiff K (FractionRing (K ⊗[k] F))) :=
    finiteDimensional_regularDiff hFK
  have hS_eq : S = T.image (graphPlace hF K hFK) := by
    ext Q; rw [hS, Finset.mem_image]; constructor
    · rintro ⟨τ, hτ, rfl⟩; exact ⟨τ, hτ, rfl⟩
    · rintro ⟨τ, hτ, rfl⟩; exact ⟨τ, hτ, rfl⟩
  let ev : RegularDiff K (FractionRing (K ⊗[k] F)) →ₗ[K] (T → K) :=
    LinearMap.pi fun τ ↦ graphPlaceEval hF K hFK τ.1
  have hker_eq : ∀ ω : RegularDiff K (FractionRing (K ⊗[k] F)),
      ω ∈ LinearMap.ker ev ↔
        ω.1 ∈ weilDifferentialFiltration (WeilDivisor.ofFinset S) := fun ω ↦ by
    rw [LinearMap.mem_ker, funext_iff]
    change (∀ τ : T, graphPlaceEval hF K hFK τ.1 ω = 0) ↔ _
    by_cases hω0 : ω.1 = 0
    · have hωz : ω = 0 := Subtype.ext hω0
      subst hωz; simp
    · have hω0' : (regularDiffToSpace ω).1 ≠ 0 := hω0
      rw [mem_weilDifferentialFiltration_ofFinset_iff hFK hω0']
      constructor
      · intro hall Q hQS
        obtain ⟨τ, hτT, rfl⟩ := (hS Q).mp hQS
        exact (graphPlaceEval_eq_zero_iff hF K hFK τ ω).mp (hall ⟨τ, hτT⟩)
      · intro hall ⟨τ, hτT⟩
        exact (graphPlaceEval_eq_zero_iff hF K hFK τ ω).mpr
          (hall _ ((hS _).mpr ⟨τ, hτT, rfl⟩))
  let eKer : ↥(LinearMap.ker ev) ≃ₗ[K] ↥(weilDifferentialFiltration (WeilDivisor.ofFinset S)) :=
    { toFun := fun ω ↦ ⟨ω.1.1, (hker_eq ω.1).mp ω.2⟩
      invFun := fun η ↦ ⟨⟨η.1, weilDifferentialFiltration_antitone
        (WeilDivisor.ofFinset_nonneg S) η.2⟩, (hker_eq _).mpr η.2⟩
      left_inv := fun _ ↦ Subtype.ext (Subtype.ext rfl)
      right_inv := fun _ ↦ Subtype.ext rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hS_card : S.card = T.card := by
    rw [hS_eq]; exact Finset.card_image_of_injective T (graphPlace_injective hF K hFK)
  have hdeg_ofFinset : ∀ s : Finset (Place K (FractionRing (K ⊗[k] F))),
      Divisor.degree (WeilDivisor.ofFinset s) = (s.card : ℤ) := fun s ↦ by
    induction s using Finset.induction with
    | empty => simp
    | insert Q s hQs ih =>
      rw [WeilDivisor.ofFinset_insert hQs, Divisor.degree_add, Divisor.degree_ofPoint,
        Q.degree_eq_one_of_isAlgClosed_of_isFunctionField hFK, ih, Finset.card_insert_of_notMem hQs]
      push_cast; ring
  have hS_deg : Divisor.degree (WeilDivisor.ofFinset S) = (T.card : ℤ) := by
    rw [hdeg_ofFinset S, hS_card]
  have hker_dim : (Module.finrank K ↥(LinearMap.ker ev) : ℤ) =
      (genus K (FractionRing (K ⊗[k] F)) : ℤ) - (T.card : ℤ) := by
    rw [eKer.finrank_eq, finrank_weilDifferentialFiltration hFK isIntegrallyClosedIn_of_isAlgClosed,
      Divisor.indexOfSpecialty_def, hdim, hS_deg]; ring
  have hdom_dim : Module.finrank K (RegularDiff K (FractionRing (K ⊗[k] F))) =
      genus K (FractionRing (K ⊗[k] F)) :=
    finrank_regularDiff hFK isIntegrallyClosedIn_of_isAlgClosed
  let _ : AddCommGroup (RegularDiff K (FractionRing (K ⊗[k] F))) := Submodule.addCommGroup _
  have hrn := LinearMap.finrank_range_add_finrank_ker ev
  have hrange_dim : Module.finrank K (LinearMap.range ev) = Module.finrank K (T → K) := by
    rw [Module.finrank_pi, Fintype.card_coe]; omega
  have hsurj : Function.Surjective ev := LinearMap.range_eq_top.mp
    (Submodule.eq_top_of_finrank_eq hrange_dim)
  obtain ⟨ω, hω⟩ := hsurj (fun τ : T ↦ if τ.1 = τ₀ then (1 : K) else 0)
  refine ⟨ω, ?_, fun τ hτ hne ↦ ?_⟩
  · have h0 := congrFun hω ⟨τ₀, hτ₀⟩; simpa [ev] using h0
  · have h1 := congrFun hω ⟨τ, hτ⟩; simpa [ev, hne] using h1

end BaseChangeAndEval

/-! ### 3. Horizontal Pairing, Principal Vanishing, and Adjointness with `spanDiffPullback` -/

section HorizontalPairing

/-- Local horizontal pairing term at a place `Q` of `F_K / K`. -/
noncomputable def horizLocalTerm {k F K : Type*} [Field k] [CharZero k] [IsAlgClosed k] [Field F]
    [Algebra k F] (hF : IsFunctionField k F) [Field K] [IsAlgClosed K] [Algebra k K]
    [IsDomain (K ⊗[k] F)] (hFK : IsFunctionField K (FractionRing (K ⊗[k] F)))
    (derK : Derivation k K K) (ω : RegularDiff K (FractionRing (K ⊗[k] F)))
    (Q : Place K (FractionRing (K ⊗[k] F))) : K := by
  classical
  exact if hτ : ∃ τ : F →ₐ[k] K, Q = graphPlace hF K hFK τ then
    graphPlaceEval hF K hFK hτ.choose ω * derK (hτ.choose hF.exists_transcendental.choose)
  else 0

@[simp]
theorem horizLocalTerm_constPlace {k F K : Type*} [Field k] [CharZero k] [IsAlgClosed k] [Field F]
    [Algebra k F] (hF : IsFunctionField k F) [Field K] [IsAlgClosed K] [Algebra k K]
    [IsDomain (K ⊗[k] F)] (hFK : IsFunctionField K (FractionRing (K ⊗[k] F)))
    (derK : Derivation k K K) (ω : RegularDiff K (FractionRing (K ⊗[k] F))) (P : Place k F) :
    horizLocalTerm hF hFK derK ω (constPlace hF K hFK P) = 0 := by
  classical
  dsimp only [horizLocalTerm]
  split_ifs with hτ
  · exact absurd hτ.choose_spec (constPlace_ne_graphPlace hF K hFK P hτ.choose)
  · rfl

theorem horizLocalTerm_graphPlace {k F K : Type*} [Field k] [CharZero k] [IsAlgClosed k] [Field F]
    [Algebra k F] (hF : IsFunctionField k F) [Field K] [IsAlgClosed K] [Algebra k K]
    [IsDomain (K ⊗[k] F)] (hFK : IsFunctionField K (FractionRing (K ⊗[k] F)))
    (derK : Derivation k K K) (ω : RegularDiff K (FractionRing (K ⊗[k] F))) (τ : F →ₐ[k] K) :
    horizLocalTerm hF hFK derK ω (graphPlace hF K hFK τ) =
      graphPlaceEval hF K hFK τ ω * derK (τ hF.exists_transcendental.choose) := by
  classical
  dsimp only [horizLocalTerm]
  split_ifs with hτ
  · have heq : hτ.choose = τ := (graphPlace_injective hF K hFK hτ.choose_spec).symm
    rw [heq]
  · exact absurd ⟨τ, rfl⟩ hτ

/-- **Horizontal pairing** `⟨ω, D⟩_{derK} : Divisor K F_K →+ K` summing
`(D.coeff (graphPlace τ)) * graphPlaceEval τ ω * derK (τ x)` over all graph places in `D`. -/
noncomputable def horizPairing {k F K : Type*} [Field k] [CharZero k] [IsAlgClosed k] [Field F]
    [Algebra k F] (hF : IsFunctionField k F) [Field K] [IsAlgClosed K] [Algebra k K]
    [IsDomain (K ⊗[k] F)] (hFK : IsFunctionField K (FractionRing (K ⊗[k] F)))
    (derK : Derivation k K K) (ω : RegularDiff K (FractionRing (K ⊗[k] F))) :
    Divisor K (FractionRing (K ⊗[k] F)) →+ K :=
  Finsupp.liftAddHom fun Q ↦
    { toFun := fun n : ℤ ↦ (n : K) * horizLocalTerm hF hFK derK ω Q
      map_zero' := by simp
      map_add' := fun a b ↦ by push_cast; ring }

@[simp]
theorem horizPairing_ofPoint {k F K : Type*} [Field k] [CharZero k] [IsAlgClosed k] [Field F]
    [Algebra k F] (hF : IsFunctionField k F) [Field K] [IsAlgClosed K] [Algebra k K]
    [IsDomain (K ⊗[k] F)] (hFK : IsFunctionField K (FractionRing (K ⊗[k] F)))
    (derK : Derivation k K K) (ω : RegularDiff K (FractionRing (K ⊗[k] F)))
    (Q : Place K (FractionRing (K ⊗[k] F))) :
    horizPairing hF hFK derK ω (WeilDivisor.ofPoint Q) = horizLocalTerm hF hFK derK ω Q := by
  have h1 : WeilDivisor.ofPoint Q = Finsupp.single Q (1 : ℤ) := by
    ext R
    by_cases hR : R = Q
    · subst hR; rw [WeilDivisor.coeff_ofPoint_self]; exact (Finsupp.single_eq_same).symm
    · rw [WeilDivisor.coeff_ofPoint_of_ne hR]
      exact (Finsupp.single_eq_of_ne (b := (1 : ℤ)) hR).symm
  rw [h1, horizPairing, Finsupp.liftAddHom_apply_single]; simp

theorem horizPairing_eq_sum {k F K : Type*} [Field k] [CharZero k] [IsAlgClosed k] [Field F]
    [Algebra k F] (hF : IsFunctionField k F) [Field K] [IsAlgClosed K] [Algebra k K]
    [IsDomain (K ⊗[k] F)] (hFK : IsFunctionField K (FractionRing (K ⊗[k] F)))
    (derK : Derivation k K K) (ω : RegularDiff K (FractionRing (K ⊗[k] F)))
    (D : Divisor K (FractionRing (K ⊗[k] F))) :
    horizPairing hF hFK derK ω D =
      ∑ Q ∈ D.support, (D.coeff Q : K) * horizLocalTerm hF hFK derK ω Q := by
  rw [horizPairing, Finsupp.liftAddHom_apply, Finsupp.sum]
  rfl

theorem horizPairing_ofPoint_constPlace {k F K : Type*} [Field k] [CharZero k] [IsAlgClosed k]
    [Field F] [Algebra k F] (hF : IsFunctionField k F) [Field K] [IsAlgClosed K] [Algebra k K]
    [IsDomain (K ⊗[k] F)] (hFK : IsFunctionField K (FractionRing (K ⊗[k] F)))
    (derK : Derivation k K K) (ω : RegularDiff K (FractionRing (K ⊗[k] F))) (P : Place k F) :
    horizPairing hF hFK derK ω (WeilDivisor.ofPoint (constPlace hF K hFK P)) = 0 := by
  rw [horizPairing_ofPoint, horizLocalTerm_constPlace]

theorem horizPairing_ofPoint_graphPlace {k F K : Type*} [Field k] [CharZero k] [IsAlgClosed k]
    [Field F] [Algebra k F] (hF : IsFunctionField k F) [Field K] [IsAlgClosed K] [Algebra k K]
    [IsDomain (K ⊗[k] F)] (hFK : IsFunctionField K (FractionRing (K ⊗[k] F)))
    (derK : Derivation k K K) (ω : RegularDiff K (FractionRing (K ⊗[k] F))) (τ : F →ₐ[k] K) :
    horizPairing hF hFK derK ω (WeilDivisor.ofPoint (graphPlace hF K hFK τ)) =
      graphPlaceEval hF K hFK τ ω * derK (τ hF.exists_transcendental.choose) := by
  rw [horizPairing_ofPoint, horizLocalTerm_graphPlace]

@[simp]
theorem horizPairing_constDiv {k F K : Type*} [Field k] [CharZero k] [IsAlgClosed k] [Field F]
    [Algebra k F] (hF : IsFunctionField k F) [Field K] [IsAlgClosed K] [Algebra k K]
    [IsDomain (K ⊗[k] F)] (hFK : IsFunctionField K (FractionRing (K ⊗[k] F)))
    (derK : Derivation k K K) (ω : RegularDiff K (FractionRing (K ⊗[k] F))) (D : Divisor k F) :
    horizPairing hF hFK derK ω (constDiv hF K hFK D) = 0 := by
  induction D using Finsupp.induction_linear with
  | zero => simp
  | add D₁ D₂ h₁ h₂ => simp [h₁, h₂]
  | single P n =>
    rw [WeilDivisor.single_eq_zsmul_ofPoint, map_zsmul, map_zsmul, constDiv_ofPoint,
      horizPairing_ofPoint_constPlace, zsmul_zero]

theorem horizPairing_add_diff {k F K : Type*} [Field k] [CharZero k] [IsAlgClosed k] [Field F]
    [Algebra k F] (hF : IsFunctionField k F) [Field K] [IsAlgClosed K] [Algebra k K]
    [IsDomain (K ⊗[k] F)] (hFK : IsFunctionField K (FractionRing (K ⊗[k] F)))
    (derK : Derivation k K K) (ω₁ ω₂ : RegularDiff K (FractionRing (K ⊗[k] F)))
    (D : Divisor K (FractionRing (K ⊗[k] F))) :
    horizPairing hF hFK derK (ω₁ + ω₂) D =
      horizPairing hF hFK derK ω₁ D + horizPairing hF hFK derK ω₂ D := by
  classical
  simp only [horizPairing_eq_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun Q _ ↦ ?_
  dsimp only [horizLocalTerm]
  split_ifs with hτ
  · rw [map_add]; ring
  · ring

theorem horizPairing_smul_diff {k F K : Type*} [Field k] [CharZero k] [IsAlgClosed k] [Field F]
    [Algebra k F] (hF : IsFunctionField k F) [Field K] [IsAlgClosed K] [Algebra k K]
    [IsDomain (K ⊗[k] F)] (hFK : IsFunctionField K (FractionRing (K ⊗[k] F)))
    (derK : Derivation k K K) (c : K) (ω : RegularDiff K (FractionRing (K ⊗[k] F)))
    (D : Divisor K (FractionRing (K ⊗[k] F))) :
    horizPairing hF hFK derK (c • ω) D = c * horizPairing hF hFK derK ω D := by
  classical
  simp only [horizPairing_eq_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun Q _ ↦ ?_
  dsimp only [horizLocalTerm]
  split_ifs with hτ
  · rw [map_smul, smul_eq_mul]; ring
  · ring

private theorem laurentSeriesExpansion_coeff_zero_eq_placeVal {K E : Type*} [Field K]
    [IsAlgClosed K] [Field E] [Algebra K E] (hFE : IsFunctionField K E) {Q : Place K E}
    (hQ : Q.degree = 1) {tQ : E} (htQ : Q.ord tQ = 1) {z : E} (hz : z ∈ Q.integers) :
    (Q.laurentSeriesExpansion hQ htQ z).coeff 0 = placeVal hFE Q z := by
  set c : K := placeVal hFE Q z
  have hsub_int : z - algebraMap K E c ∈ Q.integers :=
    sub_mem hz (Q.algebraMap_mem_integers c)
  have hsub_ev : placeVal hFE Q (z - algebraMap K E c) = 0 := by
    rw [placeVal_sub hFE Q hz (Q.algebraMap_mem_integers c), placeVal_algebraMap, sub_self]
  have hsub_c0 : (Q.laurentSeriesExpansion hQ htQ (z - algebraMap K E c)).coeff 0 = 0 := by
    by_cases h0 : z - algebraMap K E c = 0
    · rw [h0, map_zero, HahnSeries.coeff_zero]
    · have hpos := ord_pos_of_placeVal_eq_zero hFE Q hsub_int h0 hsub_ev
      rw [← Q.laurentCoeff_apply]
      exact Q.laurentCoeff_eq_zero_of_lt_ord hQ htQ (by omega)
  have halg_c0 : (Q.laurentSeriesExpansion hQ htQ (algebraMap K E c)).coeff 0 = c := by
    rw [AlgHom.commutes, ← mul_one (algebraMap K (LaurentSeries K) c),
      TauCeti.LaurentSeries.coeff_algebraMap_mul, HahnSeries.coeff_one]; simp
  have hz_eq : z = (z - algebraMap K E c) + algebraMap K E c := by ring
  rw [hz_eq, map_add, HahnSeries.coeff_add, hsub_c0, halg_c0, zero_add]

private theorem graphPlaceEval_mul_derK_eq_weilDiffLeadingCoeff {k F K : Type*} [Field k]
    [CharZero k] [IsAlgClosed k] [Field F] [Algebra k F] (hF : IsFunctionField k F) [Field K]
    [CharZero K] [IsAlgClosed K] [Algebra k K] [IsDomain (K ⊗[k] F)]
    (hFK : IsFunctionField K (FractionRing (K ⊗[k] F))) (derK : Derivation k K K)
    (ω : RegularDiff K (FractionRing (K ⊗[k] F))) (τ : F →ₐ[k] K) {x_Q : F} {a_Q : K}
    (hxQ : x_Q = hF.exists_transcendental.choose) (haQ : a_Q = τ hF.exists_transcendental.choose)
    (htQ : (graphPlace hF K hFK τ).ord
      (algebraMap (K ⊗[k] F) (FractionRing (K ⊗[k] F)) (1 ⊗ₜ[k] x_Q) -
        algebraMap K (FractionRing (K ⊗[k] F)) a_Q) = 1) :
    graphPlaceEval hF K hFK τ ω * derK (τ hF.exists_transcendental.choose) =
      weilDiffLeadingCoeff hFK isIntegrallyClosedIn_of_isAlgClosed
          ((graphPlace hF K hFK τ).degree_eq_one_of_isAlgClosed_of_isFunctionField hFK) htQ
          (regularDiffToSpace ω) *
        derK a_Q := by
  let F_K := FractionRing (K ⊗[k] F)
  let x := hF.exists_transcendental.choose
  let hx := hF.exists_transcendental.choose_spec
  let hxK := transcendental_tensorRightMap hF K hFK hx
  let Q := graphPlace hF K hFK τ
  have hQ : Q.degree = 1 := Q.degree_eq_one_of_isAlgClosed_of_isFunctionField hFK
  let tQ : F_K := algebraMap (K ⊗[k] F) F_K (1 ⊗ₜ[k] x_Q) - algebraMap K F_K a_Q
  have htQ_ne : tQ ≠ 0 := fun h0 ↦ by
    have ht1 : Q.ord tQ = 1 := htQ; rw [h0, Place.ord_zero] at ht1; omega
  have htQ_val : tQ = tensorRightMap k K F x - algebraMap K F_K (τ x) := by
    dsimp only [tQ]; rw [hxQ, haQ, ← tensorRightMap_apply]
  have htQ_tr : Transcendental K tQ :=
    Q.transcendental_of_ord_ne_zero (by rw [htQ]; exact one_ne_zero)
  have _ := isSeparable_adjoin_of_charZero hFK hxK
  have _ := isSeparable_adjoin_of_charZero hFK htQ_tr
  have _ : Algebra.IsSeparable K Q.ResidueField := Q.isSeparable_residueField_of_degree_eq_one hQ
  let _ := weilDifferentialSpaceModule hFK
  have hcoord_eq : (weilDifferentialBasisOfSeparating hFK isIntegrallyClosedIn_of_isAlgClosed
      htQ_tr).coord () (regularDiffToSpace ω) =
      regularDiffCoord hFK isIntegrallyClosedIn_of_isAlgClosed hxK ω := by
    have h1 := regularDiffCoord_change_var hFK isIntegrallyClosedIn_of_isAlgClosed hxK htQ_tr ω
    have hder : derivativeOfSeparating hxK tQ = 1 := by
      rw [htQ_val, map_sub, Derivation.map_algebraMap, sub_zero, derivativeOfSeparating_self]
    rw [hder, mul_one] at h1; exact h1.symm
  have hdlog := repartitionDualComponent_horizontal_dlog_eq hF hFK
    isIntegrallyClosedIn_of_isAlgClosed derK hQ htQ (regularDiffToSpace ω) ω.2
    (Units.mk0 tQ htQ_ne)
  have hcoeff : (Divisor.principal hFK (Units.mk0 tQ htQ_ne)).coeff Q = 1 := by
    rw [Divisor.coeff_principal hFK]; exact htQ
  have hdlog' := hdlog.trans (by
    have hmul_eq : ∀ (a : ℤ) (w d : K), a = 1 → -(a : K) * w * d = -(w * d) :=
      fun a w d ha ↦ by rw [ha]; simp
    exact hmul_eq _ _ _ hcoeff)
  have hdtQ : horizontalDerivation derK tQ = -algebraMap K F_K (derK a_Q) := by
    dsimp only [tQ]
    rw [map_sub, horizontalDerivation_algebraMap, Derivation.map_one_eq_zero,
      TensorProduct.zero_tmul, map_zero, horizontalDerivation_algebraMap_left, zero_sub]
  have hcomp : repartitionDualComponent (regularDiffToSpace ω).1 Q
      (horizontalDerivation derK tQ * tQ⁻¹) = -(graphPlaceEval hF K hFK τ ω * derK a_Q) := by
    rw [repartitionDualComponent_eq_traceResidue_coord hFK isIntegrallyClosedIn_of_isAlgClosed
      htQ, Q.traceResidue_eq_residue htQ hQ, Q.residue_apply hQ htQ, hcoord_eq, hdtQ, neg_mul,
      mul_neg, map_neg, HahnSeries.coeff_neg]
    congr 1
    rw [← zpow_neg_one tQ, map_mul, map_mul, AlgHom.commutes,
      Place.laurentSeriesExpansion_zpow_uniformizer, mul_comm (Q.laurentSeriesExpansion hQ htQ _),
      mul_assoc, TauCeti.LaurentSeries.coeff_algebraMap_mul, mul_comm (derK a_Q),
      HahnSeries.coeff_single_mul, one_mul, show (-1 : ℤ) - (-1 : ℤ) = 0 by ring]
    exact congrArg (· * derK a_Q)
      (laurentSeriesExpansion_coeff_zero_eq_placeVal hFK hQ htQ
        (regularDiffCoord_mem_integers_graphPlace hF K hFK τ hx ω))
  rw [← haQ]
  exact neg_inj.mp (hcomp.symm.trans hdlog')

/-- **Vanishing of `horizPairing` on principal divisors**: direct consequence of
`ColemanEdixhovenSemisimplicity.horizontal_dlog_residue_sum_eq_zero`. -/
theorem horizPairing_principal_eq_zero {k F K : Type*} [Field k] [CharZero k] [IsAlgClosed k]
    [Field F] [Algebra k F] (hF : IsFunctionField k F) [Field K] [IsAlgClosed K] [Algebra k K]
    [IsDomain (K ⊗[k] F)] (hFK : IsFunctionField K (FractionRing (K ⊗[k] F)))
    (derK : Derivation k K K) (ω : RegularDiff K (FractionRing (K ⊗[k] F)))
    (H : (FractionRing (K ⊗[k] F))ˣ) :
    horizPairing hF hFK derK ω (Divisor.principal hFK H) = 0 := by
  classical
  let F_K := FractionRing (K ⊗[k] F)
  have _ : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  have _ : CharZero F_K := charZero_of_injective_algebraMap (algebraMap K F_K).injective
  let x := hF.exists_transcendental.choose
  let hx := hF.exists_transcendental.choose_spec
  let _hxK := transcendental_tensorRightMap hF K hFK hx
  let x_unif : Place K F_K → F := fun Q ↦
    if hP : ∃ P : Place k F, Q = constPlace hF K hFK P then
      (hP.choose.exists_ord_eq_one_and_forall_mem_ord_eq_zero ∅).choose
    else x
  let a_unif : Place K F_K → K := fun Q ↦
    if hτ : ∃ τ : F →ₐ[k] K, Q = graphPlace hF K hFK τ then hτ.choose x else 0
  have hx_unif_const (P : Place k F) :
      P.ord (x_unif (constPlace hF K hFK P)) = 1 := by
    dsimp only [x_unif]
    split_ifs with hP
    · have hPeq : hP.choose = P := (constPlace_injective hF K hFK hP.choose_spec).symm
      have hord := (hP.choose.exists_ord_eq_one_and_forall_mem_ord_eq_zero ∅).choose_spec.1
      simpa only [hPeq] using hord
    · exact absurd ⟨P, rfl⟩ hP
  have ha_unif_const (P : Place k F) : a_unif (constPlace hF K hFK P) = 0 := by
    dsimp only [a_unif]
    split_ifs with hτ
    · exact absurd hτ.choose_spec (constPlace_ne_graphPlace hF K hFK P hτ.choose)
    · rfl
  have hx_unif_graph (τ : F →ₐ[k] K) : x_unif (graphPlace hF K hFK τ) = x := by
    dsimp only [x_unif]
    split_ifs with hP
    · exact absurd hP.choose_spec.symm (constPlace_ne_graphPlace hF K hFK hP.choose τ)
    · rfl
  have ha_unif_graph (τ : F →ₐ[k] K) : a_unif (graphPlace hF K hFK τ) = τ x := by
    dsimp only [a_unif]
    split_ifs with hτ
    · exact congrArg (fun f : F →ₐ[k] K ↦ f x) (graphPlace_injective hF K hFK hτ.choose_spec).symm
    · exact absurd ⟨τ, rfl⟩ hτ
  have ht_unif : ∀ Q : Place K F_K,
      Q.ord (algebraMap (K ⊗[k] F) F_K (1 ⊗ₜ[k] x_unif Q) - algebraMap K F_K (a_unif Q)) = 1 := by
    intro Q
    rcases place_eq_constPlace_or_graphPlace hF K hFK Q with ⟨P, rfl⟩ | ⟨τ, rfl⟩
    · rw [ha_unif_const P, map_zero, sub_zero, ← tensorRightMap_apply,
        constPlace_ord_tensorRightMap, hx_unif_const P]
    · rw [hx_unif_graph τ, ha_unif_graph τ, ← tensorRightMap_apply]
      exact graphPlace_ord_sub_eq_one hF K hFK τ hx
  have hres0 := horizontal_dlog_residue_sum_eq_zero hF hFK derK x_unif a_unif ht_unif
    (regularDiffToSpace ω) ω.2 H
  rw [horizPairing_eq_sum, ← hres0]
  refine Finset.sum_congr rfl fun Q _ ↦ ?_
  rw [mul_assoc]
  congr 1
  rcases place_eq_constPlace_or_graphPlace hF K hFK Q with ⟨P, rfl⟩ | ⟨τ, rfl⟩
  · rw [horizLocalTerm_constPlace,
      show derK (a_unif (constPlace hF K hFK P)) = 0 by rw [ha_unif_const P, map_zero], mul_zero]
  · rw [horizLocalTerm_graphPlace]
    exact graphPlaceEval_mul_derK_eq_weilDiffLeadingCoeff hF hFK derK ω τ
      (hx_unif_graph τ) (ha_unif_graph τ) (ht_unif (graphPlace hF K hFK τ))

/-- **Exact adjointness of `spanDivEnd` and `spanDiffPullback` under `horizPairing`**:
`⟨ω_K, spanDivEnd (ι₁_K) (ι₂_K) D⟩_{derK} = ⟨(spanDiffPullback (E, ι₁, ι₂) ω)_K, D⟩_{derK}`. -/
theorem horizPairing_spanDivEnd {k F E K : Type*} [Field k] [CharZero k] [IsAlgClosed k]
    [Field F] [Field E] [Algebra k F] [Algebra k E] (hF : IsFunctionField k F)
    (hE : IsFunctionField k E) [Field K] [IsAlgClosed K] [Algebra k K] [IsDomain (K ⊗[k] F)]
    [IsDomain (K ⊗[k] E)] (hFK : IsFunctionField K (FractionRing (K ⊗[k] F)))
    (hEK : IsFunctionField K (FractionRing (K ⊗[k] E))) (ι₁ ι₂ : F →ₐ[k] E)
    [FiniteDimensional ι₁.fieldRange E] [FiniteDimensional ι₂.fieldRange E]
    (derK : Derivation k K K) (ω : RegularDiff k F) (D : Divisor K (FractionRing (K ⊗[k] F))) :
    horizPairing hF hFK derK (regularDiffBaseChange hF K hFK ω)
        (spanDivEnd (fracBaseChange K ι₁) (fracBaseChange K ι₂) D) =
      horizPairing hF hFK derK (regularDiffBaseChange hF K hFK (spanDiffPullback hF hE ι₁ ι₂ ω))
        D := by
  induction D using Finsupp.induction_linear with
  | zero => simp
  | add D₁ D₂ h₁ h₂ => simp [h₁, h₂]
  | single Q n =>
    rw [WeilDivisor.single_eq_zsmul_ofPoint, map_zsmul, map_zsmul, map_zsmul]
    congr 1
    rcases place_eq_constPlace_or_graphPlace hF K hFK Q with ⟨P, rfl⟩ | ⟨τ, rfl⟩
    · rw [← constDiv_ofPoint, spanDivEnd_baseChange_constDiv hF hE K hFK hEK ι₁ ι₂,
        horizPairing_constDiv, constDiv_ofPoint, horizPairing_ofPoint_constPlace]
    · have hsp := spanDivEnd_baseChange_graphPlace hF hE K hFK hEK ι₁ ι₂ τ
      let e₁ : F ≃ₐ[k] ι₁.fieldRange := AlgEquiv.ofInjectiveField ι₁
      let _ : Algebra ι₁.fieldRange K :=
        (τ.comp (AlgEquiv.ofInjectiveField ι₁ : F ≃ₐ[k] ι₁.fieldRange).symm.toAlgHom
          ).toRingHom.toAlgebra
      have _ : IsScalarTower k ι₁.fieldRange K :=
        IsScalarTower.of_algebraMap_eq fun c ↦ by
          change algebraMap k K c = τ (e₁.symm (algebraMap k _ c))
          rw [AlgEquiv.commutes, AlgHom.commutes]
      have _ : CharZero E := charZero_of_injective_algebraMap (algebraMap k E).injective
      have _ : CharZero ι₁.fieldRange := charZero_of_injective_algebraMap (algebraMap k _).injective
      have _ : Algebra.IsSeparable ι₁.fieldRange E := inferInstance
      let x := hF.exists_transcendental.choose
      let hx := hF.exists_transcendental.choose_spec
      have hx₁E : Transcendental k (ι₁ x) := transcendental_map_algHom ι₁ hx
      have _ : CharZero k⟮ι₁ x⟯ := charZero_of_injective_algebraMap (algebraMap k _).injective
      have _ : FiniteDimensional k⟮ι₁ x⟯ E := hE.finiteDimensional_adjoin hx₁E
      have _ : Algebra.IsSeparable k⟮ι₁ x⟯ E := inferInstance
      have hsp_eq : spanDivEnd (fracBaseChange K ι₁) (fracBaseChange K ι₂)
          (WeilDivisor.ofPoint (graphPlace hF K hFK τ)) =
          ∑ σ : E →ₐ[ι₁.fieldRange] K,
            WeilDivisor.ofPoint (graphPlace hF K hFK ((σ.restrictScalars k).comp ι₂)) := hsp
      rw [hsp_eq, map_sum, horizPairing_ofPoint_graphPlace, graphPlaceEval_baseChange]
      have hterm : ∀ σ : E →ₐ[ι₁.fieldRange] K,
          horizPairing hF hFK derK (regularDiffBaseChange hF K hFK ω)
              (WeilDivisor.ofPoint (graphPlace hF K hFK ((σ.restrictScalars k).comp ι₂))) =
            σ (ι₂ (regularDiffCoord hF isIntegrallyClosedIn_of_isAlgClosed hx ω) *
              derivativeOfSeparating hx₁E (ι₂ x)) * derK (τ x) := fun σ ↦ by
        rw [horizPairing_ofPoint_graphPlace, graphPlaceEval_baseChange, map_mul]
        change σ (ι₂ (regularDiffCoord hF isIntegrallyClosedIn_of_isAlgClosed hx ω)) *
            derK (σ (ι₂ x)) = _
        have hσ_ι₁ : σ (ι₁ x) = τ x := by
          change σ (algebraMap ι₁.fieldRange E (e₁ x)) = τ x
          rw [σ.commutes]
          change τ (e₁.symm (e₁ x)) = τ x
          rw [e₁.symm_apply_apply]
        let _ : Algebra E K := (σ.restrictScalars k).toRingHom.toAlgebra
        have _ : IsScalarTower k E K :=
          IsScalarTower.of_algebraMap_eq fun c ↦ ((σ.restrictScalars k).commutes c).symm
        have hchain := (derK.compAlgebraMap E).apply_eq_derivativeOfSeparating_smul hx₁E (ι₂ x)
        change derK (σ (ι₂ x)) = σ (derivativeOfSeparating hx₁E (ι₂ x)) * derK (σ (ι₁ x)) at hchain
        rw [hchain, hσ_ι₁, mul_assoc]
      rw [Finset.sum_congr rfl fun σ _ ↦ hterm σ, ← Finset.sum_mul,
        ← trace_eq_sum_embeddings K]
      congr 1
      have hcoord := spanDiffPullback_coord_eq hF hE isIntegrallyClosedIn_of_isAlgClosed
        isIntegrallyClosedIn_of_isAlgClosed ι₁ ι₂ hx ω
      have hsub : Algebra.trace ι₁.fieldRange E
          (ι₂ (regularDiffCoord hF isIntegrallyClosedIn_of_isAlgClosed hx ω) *
            derivativeOfSeparating hx₁E (ι₂ x)) =
          e₁ (regularDiffCoord hF isIntegrallyClosedIn_of_isAlgClosed hx
            (spanDiffPullback hF hE ι₁ ι₂ ω)) :=
        Subtype.ext hcoord.symm
      rw [hsub]
      change τ (e₁.symm (e₁ _)) = _
      rw [e₁.symm_apply_apply]

end HorizontalPairing

end PaperLib.GaloisRepresentation.ModularNewform.SpanDifferentialAction
