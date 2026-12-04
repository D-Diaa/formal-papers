module

public import PaperLib.RingTheory.MvPowerSeries.FormalVectorField
public import Mathlib.Geometry.Manifold.Algebra.SmoothFunctions
public import Mathlib.Geometry.Manifold.ContMDiffMap
public import Mathlib.Topology.Sets.Opens
public import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic
public import TauCeti.Geometry.Manifold.VectorField.Derivation

/-!
# Formal Neighborhoods, Formal Tubular Neighborhoods, and Formal Vector Fields

This module develops the reusable, paper-independent theory of formal neighborhoods of a smooth
manifold `L` of codimension `d`, formal tubular neighborhoods, and sheaves of formal vector
fields along `L`, including tangency to the leaf, base derivations, pushforwards along
isomorphisms, projected derivations, `π`-compatibility, and verticality.

All definitions and theorems are universe-polymorphic (`Type*`) and rely solely on standard Lean
axioms.
-/

public section

open Bundle Manifold TopologicalSpace
open scoped ContDiff Manifold Topology

noncomputable section

namespace FormalFoliation

/-! ### Section 1: Smooth Function, Formal Power Series, and Smooth Vector Field Sheaf Helpers -/

section SmoothSheafHelpers

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  (L : Type*) [TopologicalSpace L] [ChartedSpace H L]

/-- Restriction of smooth real-valued functions from an open set `U` to `V ≤ U`. -/
def smoothRestrict {U V : Opens L} (hVU : V ≤ U) : C^∞⟮I, U; ℝ⟯ →ₐ[ℝ] C^∞⟮I, V; ℝ⟯ :=
  { toFun := fun f ↦ f.comp ⟨Opens.inclusion hVU, contMDiff_inclusion hVU⟩
    map_one' := rfl, map_mul' := fun _ _ ↦ rfl, map_zero' := rfl,
    map_add' := fun _ _ ↦ rfl, commutes' := fun _ ↦ rfl }

/-- Evaluation formula for `smoothRestrict`. -/
@[simp] theorem smoothRestrict_apply {U V : Opens L} (hVU : V ≤ U) (f : C^∞⟮I, U; ℝ⟯) (x : V) :
    smoothRestrict I L hVU f x = f ⟨x.1, hVU x.2⟩ := by rfl

/-- Restricting smooth functions along the reflexive inclusion is the identity. -/
@[simp] theorem smoothRestrict_refl (U : Opens L) :
    smoothRestrict I L (le_refl U) = AlgHom.id ℝ C^∞⟮I, U; ℝ⟯ := by ext f x; rfl

/-- Restriction of smooth functions is functorial under composition of inclusions. -/
theorem smoothRestrict_comp {U V W : Opens L} (hWV : W ≤ V) (hVU : V ≤ U) :
    (smoothRestrict I L hWV).comp (smoothRestrict I L hVU) =
      smoothRestrict I L (hWV.trans hVU) := by ext f x; rfl

/-- Evaluation of smooth functions on `U` at `x : U`. -/
def evalAt {U : Opens L} (x : U) : C^∞⟮I, U; ℝ⟯ →ₐ[ℝ] ℝ :=
  { toFun := fun f ↦ f x, map_one' := rfl, map_mul' := fun _ _ ↦ rfl,
    map_zero' := rfl, map_add' := fun _ _ ↦ rfl, commutes' := fun _ ↦ rfl }

/-- Evaluation formula for `evalAt`. -/
@[simp] theorem evalAt_apply {U : Opens L} (x : U) (f : C^∞⟮I, U; ℝ⟯) :
    evalAt I L x f = f x := by rfl

private def mvPowerSeriesMapAlgHom {d : ℕ} {A B : Type*} [CommRing A] [CommRing B]
    [Algebra ℝ A] [Algebra ℝ B] (φ : A →ₐ[ℝ] B) :
    MvPowerSeries (Fin d) A →ₐ[ℝ] MvPowerSeries (Fin d) B where
  toRingHom := MvPowerSeries.map φ.toRingHom
  commutes' r := by
    rw [MvPowerSeries.algebraMap_apply, MvPowerSeries.algebraMap_apply]
    change MvPowerSeries.map φ.toRingHom (MvPowerSeries.C (algebraMap ℝ A r)) = _
    rw [MvPowerSeries.map_C]; simp

/-- Coefficientwise restriction of `C^∞`-valued formal power series from `U` to `V ≤ U`. -/
def mvPowerSeriesRestrict (d : ℕ) {U V : Opens L} (hVU : V ≤ U) :
    MvPowerSeries (Fin d) C^∞⟮I, U; ℝ⟯ →ₐ[ℝ] MvPowerSeries (Fin d) C^∞⟮I, V; ℝ⟯ :=
  mvPowerSeriesMapAlgHom (smoothRestrict I L hVU)

/-- Coefficient formula for `mvPowerSeriesRestrict`. -/
@[simp] theorem coeff_mvPowerSeriesRestrict (d : ℕ) {U V : Opens L} (hVU : V ≤ U)
    (α : Fin d →₀ ℕ) (f : MvPowerSeries (Fin d) C^∞⟮I, U; ℝ⟯) :
    MvPowerSeries.coeff α (mvPowerSeriesRestrict I L d hVU f) =
      smoothRestrict I L hVU (MvPowerSeries.coeff α f) := MvPowerSeries.coeff_map _ _ _

/-- Constant coefficient of a restricted `C^∞`-valued formal power series. -/
@[simp] theorem constantCoeff_mvPowerSeriesRestrict (d : ℕ) {U V : Opens L} (hVU : V ≤ U)
    (f : MvPowerSeries (Fin d) C^∞⟮I, U; ℝ⟯) :
    MvPowerSeries.constantCoeff (mvPowerSeriesRestrict I L d hVU f) =
      smoothRestrict I L hVU (MvPowerSeries.constantCoeff f) := by
  rw [← MvPowerSeries.coeff_zero_eq_constantCoeff, coeff_mvPowerSeriesRestrict,
    MvPowerSeries.coeff_zero_eq_constantCoeff]

/-- Restriction of a constant formal power series `MvPowerSeries.C g`. -/
@[simp] theorem mvPowerSeriesRestrict_C (d : ℕ) {U V : Opens L} (hVU : V ≤ U)
    (g : C^∞⟮I, U; ℝ⟯) :
    mvPowerSeriesRestrict I L d hVU (MvPowerSeries.C g) =
      MvPowerSeries.C (smoothRestrict I L hVU g) := MvPowerSeries.map_C _ _

/-- Restriction preserves the coordinate indeterminates `MvPowerSeries.X i`. -/
@[simp] theorem mvPowerSeriesRestrict_X (d : ℕ) {U V : Opens L} (hVU : V ≤ U) (i : Fin d) :
    mvPowerSeriesRestrict I L d hVU (MvPowerSeries.X i) = MvPowerSeries.X i := by
  ext α; rw [coeff_mvPowerSeriesRestrict, MvPowerSeries.coeff_X, MvPowerSeries.coeff_X]
  split_ifs <;> simp

/-- Restricting formal power series along the reflexive inclusion is the identity. -/
@[simp] theorem mvPowerSeriesRestrict_refl (d : ℕ) (U : Opens L) :
    mvPowerSeriesRestrict I L d (le_refl U) =
      AlgHom.id ℝ (MvPowerSeries (Fin d) C^∞⟮I, U; ℝ⟯) := by ext f α; simp

/-- Functoriality of formal power series restriction under composition of inclusions. -/
theorem mvPowerSeriesRestrict_comp (d : ℕ) {U V W : Opens L} (hWV : W ≤ V) (hVU : V ≤ U) :
    (mvPowerSeriesRestrict I L d hWV).comp (mvPowerSeriesRestrict I L d hVU) =
      mvPowerSeriesRestrict I L d (hWV.trans hVU) := by
  ext f α; simp [← smoothRestrict_comp I L hWV hVU]

/-- Coefficientwise evaluation of `C^∞`-valued formal power series at `x : U`. -/
def mvPowerSeriesEvalAt (d : ℕ) {U : Opens L} (x : U) :
    MvPowerSeries (Fin d) C^∞⟮I, U; ℝ⟯ →ₐ[ℝ] MvPowerSeries (Fin d) ℝ :=
  mvPowerSeriesMapAlgHom (evalAt I L x)

/-- Coefficient formula for `mvPowerSeriesEvalAt`. -/
@[simp] theorem coeff_mvPowerSeriesEvalAt (d : ℕ) {U : Opens L} (x : U)
    (α : Fin d →₀ ℕ) (f : MvPowerSeries (Fin d) C^∞⟮I, U; ℝ⟯) :
    MvPowerSeries.coeff α (mvPowerSeriesEvalAt I L d x f) = MvPowerSeries.coeff α f x := by
  change MvPowerSeries.coeff α (MvPowerSeries.map (evalAt I L x).toRingHom f) = _
  rw [MvPowerSeries.coeff_map]; rfl

/-- Evaluating a restricted power series at `x : V` agrees with evaluating at `⟨x.1, hVU x.2⟩`. -/
@[simp] theorem mvPowerSeriesEvalAt_restrict (d : ℕ) {U V : Opens L} (hVU : V ≤ U) (x : V)
    (f : MvPowerSeries (Fin d) C^∞⟮I, U; ℝ⟯) :
    mvPowerSeriesEvalAt I L d x (mvPowerSeriesRestrict I L d hVU f) =
      mvPowerSeriesEvalAt I L d ⟨x.1, hVU x.2⟩ f := by ext α; simp

/-- Embedding of real formal power series as constant-coefficient `C^∞`-valued series on `U`. -/
def mvPowerSeriesConst (d : ℕ) (U : Opens L) :
    MvPowerSeries (Fin d) ℝ →ₐ[ℝ] MvPowerSeries (Fin d) C^∞⟮I, U; ℝ⟯ :=
  mvPowerSeriesMapAlgHom (Algebra.ofId ℝ C^∞⟮I, U; ℝ⟯)

/-- Coefficient formula for `mvPowerSeriesConst`. -/
@[simp] theorem coeff_mvPowerSeriesConst (d : ℕ) (U : Opens L)
    (α : Fin d →₀ ℕ) (f : MvPowerSeries (Fin d) ℝ) :
    MvPowerSeries.coeff α (mvPowerSeriesConst I L d U f) =
      algebraMap ℝ C^∞⟮I, U; ℝ⟯ (MvPowerSeries.coeff α f) := MvPowerSeries.coeff_map _ _ _

/-- Restriction preserves constant-coefficient real formal power series. -/
@[simp] theorem mvPowerSeriesRestrict_const (d : ℕ) {U V : Opens L} (hVU : V ≤ U)
    (f : MvPowerSeries (Fin d) ℝ) :
    mvPowerSeriesRestrict I L d hVU (mvPowerSeriesConst I L d U f) =
      mvPowerSeriesConst I L d V f := by ext α x; simp [ContMDiffMap.algebraMap_apply]

/-- Evaluation at any point `x : U` is a left inverse to `mvPowerSeriesConst`. -/
@[simp] theorem mvPowerSeriesEvalAt_const (d : ℕ) {U : Opens L} (x : U)
    (f : MvPowerSeries (Fin d) ℝ) :
    mvPowerSeriesEvalAt I L d x (mvPowerSeriesConst I L d U f) = f := by
  ext α; simp [ContMDiffMap.algebraMap_apply]

private lemma contMDiff_toTop :
    ContMDiff I I ∞ (fun x : L ↦ (⟨x, trivial⟩ : (⊤ : Opens L))) := fun x ↦
  contMDiffWithinAt_univ.mp <|
    (ChartedSpace.liftPropWithinAt_subtypeVal_comp_iff
      (f := fun y : L ↦ (⟨y, trivial⟩ : (⊤ : Opens L))) Set.univ x).mp contMDiffWithinAt_id

/-- Canonical `ℝ`-algebra equivalence `C^∞⟮I, L; ℝ⟯ ≃ₐ[ℝ] C^∞⟮I, (⊤ : Opens L); ℝ⟯`. -/
def smoothTopEquiv : C^∞⟮I, L; ℝ⟯ ≃ₐ[ℝ] C^∞⟮I, (⊤ : Opens L); ℝ⟯ :=
  { toFun := fun f ↦ f.comp ⟨Subtype.val, contMDiff_subtype_val⟩
    invFun := fun g ↦ g.comp ⟨fun x ↦ ⟨x, trivial⟩, contMDiff_toTop I L⟩
    left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl,
    map_mul' := fun _ _ ↦ rfl, map_add' := fun _ _ ↦ rfl, commutes' := fun _ ↦ rfl }

/-- Evaluation formula for `smoothTopEquiv`. -/
@[simp] theorem smoothTopEquiv_apply (f : C^∞⟮I, L; ℝ⟯) (x : (⊤ : Opens L)) :
    smoothTopEquiv I L f x = f x.1 := by rfl

/-- Evaluation formula for `(smoothTopEquiv I L).symm`. -/
@[simp] theorem smoothTopEquiv_symm_apply (f : C^∞⟮I, (⊤ : Opens L); ℝ⟯) (x : L) :
    (smoothTopEquiv I L).symm f x = f ⟨x, trivial⟩ := by rfl

/-- Canonical continuous linear equivalence identifying `TangentSpace I x` on `V` with
`TangentSpace I (Opens.inclusion hVU x)` on `U` for `V ≤ U`. -/
def tangentSpaceInclusionEquiv {U V : Opens L} (hVU : V ≤ U) (x : V) :
    TangentSpace I x ≃L[ℝ] TangentSpace I (Opens.inclusion hVU x) :=
  (TauCeti.Manifold.tangentSpaceOpenEquiv (I := I) x).trans
    (TauCeti.Manifold.tangentSpaceOpenEquiv (I := I) (Opens.inclusion hVU x)).symm

/-- Pointwise evaluation formula for `tangentSpaceInclusionEquiv`. -/
@[simp] theorem tangentSpaceInclusionEquiv_apply {U V : Opens L} (hVU : V ≤ U) (x : V)
    (v : TangentSpace I x) : tangentSpaceInclusionEquiv I L hVU x v = v :=
  (TauCeti.Manifold.tangentSpaceOpenEquiv_symm_apply (I := I) (Opens.inclusion hVU x) _).trans
    (TauCeti.Manifold.tangentSpaceOpenEquiv_apply (I := I) x v)

/-- Pointwise evaluation formula for `(tangentSpaceInclusionEquiv I L hVU x).symm`. -/
@[simp] theorem tangentSpaceInclusionEquiv_symm_apply {U V : Opens L} (hVU : V ≤ U) (x : V)
    (v : TangentSpace I (Opens.inclusion hVU x)) :
    (tangentSpaceInclusionEquiv I L hVU x).symm v = v :=
  (TauCeti.Manifold.tangentSpaceOpenEquiv_symm_apply (I := I) x _).trans
    (TauCeti.Manifold.tangentSpaceOpenEquiv_apply (I := I) (Opens.inclusion hVU x) v)

/-- A tangent section on `L` that is smooth on an open subset `U` induces a smooth tangent section
on the open submanifold `U`. -/
theorem contMDiff_openSection [IsManifold I ∞ L] {U : Opens L}
    (s : ∀ x : L, TangentSpace I x) (hs : ContMDiffOn I I.tangent ∞ (T% s) U) :
    ContMDiff I I.tangent ∞ (T% (fun x : U ↦
      (TauCeti.Manifold.tangentSpaceOpenEquiv (I := I) x).symm (s x.1))) := fun x ↦ by
  let tU := trivializationAt E (TangentSpace I : U → Type _) x
  let tL := trivializationAt E (TangentSpace I : L → Type _) x.1
  rw [contMDiffAt_section_iff]
  refine (((contMDiffAt_section_iff (s := s) x.1).mp (hs.contMDiffAt (U.isOpen.mem_nhds x.2))).comp
    x contMDiff_subtype_val.contMDiffAt).congr_of_eventuallyEq ?_
  filter_upwards [TauCeti.Manifold.eventually_tangentSpaceOpenEquiv_symmL_trivializationAt_eq
      (I := I) x,
    tU.open_baseSet.mem_nhds (mem_baseSet_trivializationAt E (TangentSpace I : U → Type _) x),
    continuousAt_subtype_val.eventually (tL.open_baseSet.mem_nhds
      (mem_baseSet_trivializationAt E (TangentSpace I : L → Type _) x.1))] with y hy1 hyU hyL
  set z : E := (tL ⟨y.1, s y.1⟩).2
  have hzU :
      tU.symmL ℝ y z = (TauCeti.Manifold.tangentSpaceOpenEquiv (I := I) y).symm (s y.1) := by
    apply (TauCeti.Manifold.tangentSpaceOpenEquiv (I := I) y).injective
    rw [hy1 z, Trivialization.symmL_apply (R := ℝ) _ hyL, tL.symm_apply_apply_mk hyL (s y.1),
      ContinuousLinearEquiv.apply_symm_apply]
  rw [← hzU, Trivialization.symmL_apply (R := ℝ) _ hyU]
  exact congr_arg Prod.snd (tU.apply_mk_symm hyU z)

private lemma contMDiff_smoothVectorFieldRestrict [IsManifold I ∞ L] {U V : Opens L} (hVU : V ≤ U)
    (Y : Cₛ^∞⟮I; E, (TangentSpace I : U → Type _)⟯) :
    ContMDiff I I.tangent ∞ (T% (fun x : V ↦
      (tangentSpaceInclusionEquiv I L hVU x).symm (Y (Opens.inclusion hVU x)))) := fun x ↦ by
  let tV := trivializationAt E (TangentSpace I : V → Type _) x
  let tU := trivializationAt E (TangentSpace I : U → Type _) (Opens.inclusion hVU x)
  have hinc : ContMDiff I I ∞ (Opens.inclusion hVU) := contMDiff_inclusion hVU
  rw [contMDiffAt_section_iff]
  refine (((contMDiffAt_section_iff (s := Y) (Opens.inclusion hVU x)).mp
    (Y.contMDiff (Opens.inclusion hVU x))).comp x hinc.contMDiffAt).congr_of_eventuallyEq ?_
  filter_upwards [TauCeti.Manifold.eventually_tangentSpaceOpenEquiv_symmL_trivializationAt_eq
      (I := I) x,
    hinc.continuous.continuousAt.eventually
      (TauCeti.Manifold.eventually_tangentSpaceOpenEquiv_symmL_trivializationAt_eq
        (I := I) (Opens.inclusion hVU x)),
    tV.open_baseSet.mem_nhds (mem_baseSet_trivializationAt E (TangentSpace I : V → Type _) x),
    hinc.continuous.continuousAt.eventually (tU.open_baseSet.mem_nhds
      (mem_baseSet_trivializationAt E (TangentSpace I : U → Type _) (Opens.inclusion hVU x)))]
    with y hy1 hy2 hyV hyU
  set z : E := (tU ⟨Opens.inclusion hVU y, Y (Opens.inclusion hVU y)⟩).2
  have hzV : tV.symmL ℝ y z =
      (tangentSpaceInclusionEquiv I L hVU y).symm (Y (Opens.inclusion hVU y)) := by
    apply (TauCeti.Manifold.tangentSpaceOpenEquiv (I := I) y).injective
    rw [hy1 z, ← hy2 z, Trivialization.symmL_apply (R := ℝ) _ hyU,
      tU.symm_apply_apply_mk hyU (Y (Opens.inclusion hVU y)), tangentSpaceInclusionEquiv,
      ContinuousLinearEquiv.symm_trans_apply, ContinuousLinearEquiv.symm_symm,
      ContinuousLinearEquiv.apply_symm_apply]
  rw [← hzV, Trivialization.symmL_apply (R := ℝ) _ hyV]
  exact congr_arg Prod.snd (tV.apply_mk_symm hyV z)

/-- Restriction of a smooth vector field from `U` to `V ≤ U`. -/
def smoothVectorFieldRestrict [IsManifold I ∞ L] {U V : Opens L} (hVU : V ≤ U)
    (Y : Cₛ^∞⟮I; E, (TangentSpace I : U → Type _)⟯) :
    Cₛ^∞⟮I; E, (TangentSpace I : V → Type _)⟯ :=
  ⟨fun x : V ↦ (tangentSpaceInclusionEquiv I L hVU x).symm (Y (Opens.inclusion hVU x)),
    contMDiff_smoothVectorFieldRestrict I L hVU Y⟩

/-- Pointwise evaluation formula for `smoothVectorFieldRestrict`. -/
@[simp] theorem smoothVectorFieldRestrict_apply [IsManifold I ∞ L] {U V : Opens L} (hVU : V ≤ U)
    (Y : Cₛ^∞⟮I; E, (TangentSpace I : U → Type _)⟯) (x : V) :
    smoothVectorFieldRestrict I L hVU Y x =
      (tangentSpaceInclusionEquiv I L hVU x).symm (Y (Opens.inclusion hVU x)) := by rfl

/-- Transport of a smooth vector field on `L` to `(⊤ : Opens L)`. -/
def smoothVectorFieldToTop [IsManifold I ∞ L]
    (Y : Cₛ^∞⟮I; E, (TangentSpace I : L → Type _)⟯) :
    Cₛ^∞⟮I; E, (TangentSpace I : (⊤ : Opens L) → Type _)⟯ :=
  ⟨fun x : (⊤ : Opens L) ↦ (TauCeti.Manifold.tangentSpaceOpenEquiv (I := I) x).symm (Y x.1),
    contMDiff_openSection I L Y Y.contMDiff.contMDiffOn⟩

/-- Pointwise evaluation formula for `smoothVectorFieldToTop`. -/
@[simp] theorem smoothVectorFieldToTop_apply [IsManifold I ∞ L]
    (Y : Cₛ^∞⟮I; E, (TangentSpace I : L → Type _)⟯) (x : (⊤ : Opens L)) :
    smoothVectorFieldToTop I L Y x =
      (TauCeti.Manifold.tangentSpaceOpenEquiv (I := I) x).symm (Y x.1) := by rfl

/-- Transporting smooth vector fields to `⊤` preserves addition. -/
@[simp] theorem smoothVectorFieldToTop_add [IsManifold I ∞ L]
    (X Y : Cₛ^∞⟮I; E, (TangentSpace I : L → Type _)⟯) :
    smoothVectorFieldToTop I L (X + Y) =
      smoothVectorFieldToTop I L X + smoothVectorFieldToTop I L Y := by
  ext x
  rw [smoothVectorFieldToTop_apply, ContMDiffSection.coe_add, Pi.add_apply, map_add,
    ContMDiffSection.coe_add, Pi.add_apply, smoothVectorFieldToTop_apply,
    smoothVectorFieldToTop_apply]

/-- Transporting smooth vector fields to `⊤` intertwines scalar multiplication by smooth functions
along `smoothTopEquiv`. -/
@[simp] theorem smoothVectorFieldToTop_smul [IsManifold I ∞ L]
    (f : C^∞⟮I, L; ℝ⟯) (X : Cₛ^∞⟮I; E, (TangentSpace I : L → Type _)⟯) :
    smoothVectorFieldToTop I L (f • X) =
      smoothTopEquiv I L f • smoothVectorFieldToTop I L X := by
  ext x
  rw [smoothVectorFieldToTop_apply, ContMDiffSection.smul_apply, ContMDiffSection.smul_apply,
    smoothVectorFieldToTop_apply, smoothTopEquiv_apply, map_smul]

/-- Smooth Lie bracket of two smooth vector fields on `L`. -/
def smoothLieBracket [CompleteSpace E] [IsManifold I ∞ L]
    (X Y : Cₛ^∞⟮I; E, (TangentSpace I : L → Type _)⟯) :
    Cₛ^∞⟮I; E, (TangentSpace I : L → Type _)⟯ :=
  ⟨VectorField.mlieBracket I X Y, VectorField.contMDiff_mlieBracket X.contMDiff Y.contMDiff⟩

/-- Pointwise evaluation formula for `smoothLieBracket`. -/
@[simp] theorem smoothLieBracket_apply [CompleteSpace E] [IsManifold I ∞ L]
    (X Y : Cₛ^∞⟮I; E, (TangentSpace I : L → Type _)⟯) (x : L) :
    smoothLieBracket I L X Y x = VectorField.mlieBracket I X Y x := by rfl

/-- The derivation of `smoothLieBracket X Y` equals the commutator of their derivations. -/
theorem vectorFieldDerivation_smoothLieBracket [CompleteSpace E] [IsManifold I ∞ L]
    (X Y : Cₛ^∞⟮I; E, (TangentSpace I : L → Type _)⟯) :
    TauCeti.vectorFieldDerivation (smoothLieBracket I L X Y) =
      ⁅TauCeti.vectorFieldDerivation X, TauCeti.vectorFieldDerivation Y⁆ := by
  ext f x
  have h2 : minSmoothness ℝ 2 ≤ ∞ := by
    rw [minSmoothness_of_isRCLikeNormedField]; exact ENat.LEInfty.out
  have : IsManifold I (minSmoothness ℝ 2) L := .of_le h2
  rw [ContMDiffSection.vectorFieldDerivation_apply_apply, smoothLieBracket_apply,
    mvfderiv_mlieBracket f.contMDiff.contMDiffAt h2 (X.contMDiff.mdifferentiable (by simp) x)
      (Y.contMDiff.mdifferentiable (by simp) x),
    Derivation.commutator_apply, ContMDiffMap.coe_sub, Pi.sub_apply,
    ContMDiffSection.vectorFieldDerivation_apply_apply,
    ContMDiffSection.vectorFieldDerivation_apply_apply,
    show (fun y ↦ mvfderiv I f y (X y)) = ⇑(TauCeti.vectorFieldDerivation X f) from
      funext fun y ↦ (ContMDiffSection.vectorFieldDerivation_apply_apply X f y).symm,
    show (fun y ↦ mvfderiv I f y (Y y)) = ⇑(TauCeti.vectorFieldDerivation Y f) from
      funext fun y ↦ (ContMDiffSection.vectorFieldDerivation_apply_apply Y f y).symm]

private lemma pullback_smoothLieBracket {M₁ M₂ : Type*} [TopologicalSpace M₁] [ChartedSpace H M₁]
    [TopologicalSpace M₂] [ChartedSpace H M₂] [CompleteSpace E] [IsManifold I ∞ M₁]
    [IsManifold I ∞ M₂] (f : M₁ → M₂) (hf : ContMDiff I I ∞ f)
    (e : ∀ x : M₁, TangentSpace I x ≃L[ℝ] TangentSpace I (f x))
    (hmf : ∀ x : M₁, mfderiv I I f x = (e x).toContinuousLinearMap)
    (P : Cₛ^∞⟮I; E, (TangentSpace I : M₂ → Type _)⟯ → Cₛ^∞⟮I; E, (TangentSpace I : M₁ → Type _)⟯)
    (hP : ∀ Z x, P Z x = (e x).symm (Z (f x)))
    (Y₁ Y₂ : Cₛ^∞⟮I; E, (TangentSpace I : M₂ → Type _)⟯) :
    P (smoothLieBracket I M₂ Y₁ Y₂) = smoothLieBracket I M₁ (P Y₁) (P Y₂) := by
  ext x
  have h2 : minSmoothness ℝ 2 ≤ ∞ := by
    rw [minSmoothness_of_isRCLikeNormedField]; exact ENat.LEInfty.out
  have : IsManifold I (minSmoothness ℝ 2) M₁ := .of_le h2
  have : IsManifold I (minSmoothness ℝ 2) M₂ := .of_le h2
  have hmp : ∀ (Z : Cₛ^∞⟮I; E, (TangentSpace I : M₂ → Type _)⟯) (y : M₁),
      VectorField.mpullback I I f Z y = P Z y := fun Z y ↦ by
    simp only [VectorField.mpullback, hP, hmf, ContinuousLinearMap.inverse_equiv]; rfl
  have h1 := VectorField.mpullback_mlieBracket (I := I) (I' := I) (f := f) (V := Y₁) (W := Y₂)
    (x₀ := x) (Y₁.contMDiff.mdifferentiable (by simp) _)
    (Y₂.contMDiff.mdifferentiable (by simp) _) hf.contMDiffAt h2
  rw [show VectorField.mpullback I I f Y₁ = ⇑(P Y₁) from funext (hmp Y₁),
      show VectorField.mpullback I I f Y₂ = ⇑(P Y₂) from funext (hmp Y₂)] at h1
  rw [← hmp (smoothLieBracket I M₂ Y₁ Y₂) x]; exact h1

/-- Restricting smooth vector fields to an open subset preserves the Lie bracket. -/
theorem smoothVectorFieldRestrict_smoothLieBracket [CompleteSpace E] [IsManifold I ∞ L]
    {U V : Opens L} (hVU : V ≤ U) (Y₁ Y₂ : Cₛ^∞⟮I; E, (TangentSpace I : U → Type _)⟯) :
    smoothVectorFieldRestrict I L hVU (smoothLieBracket I U Y₁ Y₂) =
      smoothLieBracket I V (smoothVectorFieldRestrict I L hVU Y₁)
        (smoothVectorFieldRestrict I L hVU Y₂) :=
  pullback_smoothLieBracket I (Opens.inclusion hVU) (contMDiff_inclusion hVU)
    (tangentSpaceInclusionEquiv I L hVU) (fun x ↦ by
      ext v; rw [ContinuousLinearEquiv.coe_coe, tangentSpaceInclusionEquiv_apply]
      exact TauCeti.Manifold.mfderiv_inclusion_apply (I := I) hVU x v)
    (smoothVectorFieldRestrict I L hVU) (fun _ _ ↦ rfl) Y₁ Y₂

/-- Transporting smooth vector fields on `L` to `⊤` preserves the Lie bracket. -/
theorem smoothVectorFieldToTop_smoothLieBracket [CompleteSpace E] [IsManifold I ∞ L]
    (X Y : Cₛ^∞⟮I; E, (TangentSpace I : L → Type _)⟯) :
    smoothVectorFieldToTop I L (smoothLieBracket I L X Y) =
      smoothLieBracket I (⊤ : Opens L)
        (smoothVectorFieldToTop I L X) (smoothVectorFieldToTop I L Y) :=
  pullback_smoothLieBracket I (Subtype.val : (⊤ : Opens L) → L) contMDiff_subtype_val
    (fun x ↦ TauCeti.Manifold.tangentSpaceOpenEquiv (I := I) x)
    (fun x ↦ TauCeti.Manifold.mfderiv_subtype_val (I := I) x)
    (smoothVectorFieldToTop I L) (fun _ _ ↦ rfl) X Y

end SmoothSheafHelpers

/-! ### Section 2: Formal Neighborhoods and Formal Tubular Neighborhoods -/

section FormalNeighborhoodDef

universe uA uL

/-- An open-set-indexed family of commutative `ℝ`-algebras on a topological space `L`. -/
structure AlgFamily.{v, u} (L : Type u) [TopologicalSpace L] where
  /-- Algebra of sections over each open subset `U` of `L`. -/
  carrier : Opens L → Type v
  /-- Commutative ring structure on `carrier U`. -/
  commRing : ∀ U : Opens L, CommRing (carrier U)
  /-- `ℝ`-algebra structure on `carrier U`. -/
  algebra : ∀ U : Opens L, @Algebra ℝ (carrier U) _ (commRing U).toSemiring

/-- Head-constant section wrapper for `AlgFamily`, preventing projection-head typeclass
issues when synthesizing `CommRing` and `Algebra ℝ` instances. -/
structure AlgFamily.Section {L : Type uL} [TopologicalSpace L]
    (A : AlgFamily.{uA, uL} L) (U : Opens L) where
  /-- Underlying element in `A.carrier U`. -/
  val : A.carrier U

namespace AlgFamily

variable {L : Type uL} [TopologicalSpace L] (A : AlgFamily.{uA, uL} L) (U : Opens L)

/-- Extensionality for sections of an `AlgFamily`. -/
theorem Section.ext {A : AlgFamily.{uA, uL} L} {U : Opens L} {x y : A.Section U}
    (h : x.val = y.val) : x = y := by cases x; cases y; congr

instance instCommRingSection : CommRing (A.Section U) :=
  let : CommRing (A.carrier U) := A.commRing U
  { add := fun x y ↦ ⟨x.val + y.val⟩, zero := ⟨0⟩, neg := fun x ↦ ⟨-x.val⟩,
    sub := fun x y ↦ ⟨x.val - y.val⟩, nsmul := fun n x ↦ ⟨n • x.val⟩,
    zsmul := fun n x ↦ ⟨n • x.val⟩, mul := fun x y ↦ ⟨x.val * y.val⟩, one := ⟨1⟩,
    natCast := fun n ↦ ⟨n⟩, intCast := fun n ↦ ⟨n⟩, npow := fun n x ↦ ⟨x.val ^ n⟩,
    add_assoc := fun x y z ↦ Section.ext (add_assoc x.val y.val z.val),
    zero_add := fun x ↦ Section.ext (zero_add x.val),
    add_zero := fun x ↦ Section.ext (add_zero x.val),
    nsmul_zero := fun x ↦ Section.ext (zero_nsmul x.val),
    nsmul_succ := fun n x ↦ Section.ext (succ_nsmul x.val n),
    sub_eq_add_neg := fun x y ↦ Section.ext (sub_eq_add_neg x.val y.val),
    zsmul_zero' := fun x ↦ Section.ext (zero_zsmul x.val),
    zsmul_succ' := fun n x ↦ Section.ext (SubNegMonoid.zsmul_succ' n x.val),
    zsmul_neg' := fun n x ↦ Section.ext (SubNegMonoid.zsmul_neg' n x.val),
    neg_add_cancel := fun x ↦ Section.ext (neg_add_cancel x.val),
    add_comm := fun x y ↦ Section.ext (add_comm x.val y.val),
    left_distrib := fun x y z ↦ Section.ext (left_distrib x.val y.val z.val),
    right_distrib := fun x y z ↦ Section.ext (right_distrib x.val y.val z.val),
    zero_mul := fun x ↦ Section.ext (zero_mul x.val),
    mul_zero := fun x ↦ Section.ext (mul_zero x.val),
    mul_assoc := fun x y z ↦ Section.ext (mul_assoc x.val y.val z.val),
    one_mul := fun x ↦ Section.ext (one_mul x.val),
    mul_one := fun x ↦ Section.ext (mul_one x.val),
    natCast_zero := Section.ext Nat.cast_zero,
    natCast_succ := fun n ↦ Section.ext (Nat.cast_succ n),
    intCast_ofNat := fun n ↦ Section.ext (Int.cast_natCast n),
    intCast_negSucc := fun n ↦ Section.ext (Int.cast_negSucc n),
    npow_zero := fun x ↦ Section.ext (pow_zero x.val),
    npow_succ := fun n x ↦ Section.ext (pow_succ x.val n),
    mul_comm := fun x y ↦ Section.ext (mul_comm x.val y.val) }

instance instAlgebraSection : Algebra ℝ (A.Section U) :=
  let : CommRing (A.carrier U) := A.commRing U
  let : Algebra ℝ (A.carrier U) := A.algebra U
  { smul := fun r x ↦ ⟨r • x.val⟩
    algebraMap :=
      { toFun := fun r ↦ ⟨algebraMap ℝ (A.carrier U) r⟩
        map_one' := Section.ext (map_one _)
        map_mul' := fun r s ↦ Section.ext (map_mul _ r s)
        map_zero' := Section.ext (map_zero _)
        map_add' := fun r s ↦ Section.ext (map_add _ r s) }
    commutes' := fun r x ↦ Section.ext (Algebra.commutes r x.val)
    smul_def' := fun r x ↦ Section.ext (Algebra.smul_def r x.val) }

/-- Canonical `ℝ`-algebra equivalence between `A.Section U` and `A.carrier U`. -/
def sectionEquiv :
    @AlgEquiv ℝ (A.Section U) (A.carrier U) _ _ (A.commRing U).toSemiring _ (A.algebra U) :=
  let : CommRing (A.carrier U) := A.commRing U
  let : Algebra ℝ (A.carrier U) := A.algebra U
  { toFun := Section.val, invFun := Section.mk, left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl,
    map_mul' := fun _ _ ↦ rfl, map_add' := fun _ _ ↦ rfl, commutes' := fun _ ↦ rfl }

/-- Evaluation formula for `AlgFamily.sectionEquiv`. -/
@[simp] theorem sectionEquiv_apply (x : A.Section U) : A.sectionEquiv U x = x.val := by rfl

/-- Evaluation formula for `(AlgFamily.sectionEquiv A U).symm`. -/
@[simp] theorem sectionEquiv_symm_apply (x : A.carrier U) :
    (@AlgEquiv.symm ℝ (A.Section U) (A.carrier U) _ _
      (A.commRing U).toSemiring _ (A.algebra U) (A.sectionEquiv U)) x = ⟨x⟩ := by rfl

end AlgFamily

/-- A sheaf of filtered augmented commutative `ℝ`-algebras over a smooth manifold `L`. -/
structure AugmentedFilteredAlgSheaf.{v, uE, uH, u} {E : Type uE} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {H : Type uH} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    (L : Type u) [TopologicalSpace L] [ChartedSpace H L] extends AlgFamily.{v, u} L where
  /-- Restriction `ℝ`-algebra homomorphism for `V ≤ U`. -/
  res : ∀ {U V : Opens L}, V ≤ U → toAlgFamily.Section U →ₐ[ℝ] toAlgFamily.Section V
  res_refl : ∀ U : Opens L, res (le_refl U) = AlgHom.id ℝ (toAlgFamily.Section U)
  res_comp : ∀ {U V W : Opens L} (hWV : W ≤ V) (hVU : V ≤ U),
    (res hWV).comp (res hVU) = res (hWV.trans hVU)
  locality : ∀ {W : Opens L} (S : Set (Opens L)) (hSW : ∀ U ∈ S, U ≤ W),
    W ≤ sSup S → ∀ f g : toAlgFamily.Section W,
      (∀ U (hU : U ∈ S), res (hSW U hU) f = res (hSW U hU) g) → f = g
  gluing : ∀ {W : Opens L} (S : Set (Opens L)) (hSW : ∀ U ∈ S, U ≤ W),
    W ≤ sSup S → ∀ s : ∀ U : S, toAlgFamily.Section U.1,
      (∀ U V : S,
        res (inf_le_left : U.1 ⊓ V.1 ≤ U.1) (s U) =
          res (inf_le_right : U.1 ⊓ V.1 ≤ V.1) (s V)) →
      ∃ f : toAlgFamily.Section W, ∀ U : S, res (hSW U.1 U.2) f = s U
  /-- Decreasing ideal filtration on sections over `U`. -/
  fil : ∀ U : Opens L, ℕ → Ideal (toAlgFamily.Section U)
  fil_zero : ∀ U : Opens L, fil U 0 = ⊤
  fil_antitone : ∀ U : Opens L, Antitone (fil U)
  fil_mul : ∀ (U : Opens L) (j k : ℕ), fil U j * fil U k ≤ fil U (j + k)
  res_mem_fil : ∀ {U V : Opens L} (hVU : V ≤ U) {k : ℕ} {f : toAlgFamily.Section U},
    f ∈ fil U k → res hVU f ∈ fil V k
  /-- Augmentation `ℝ`-algebra homomorphism to smooth functions on `U`. -/
  aug : ∀ U : Opens L, toAlgFamily.Section U →ₐ[ℝ] C^∞⟮I, U; ℝ⟯
  aug_res : ∀ {U V : Opens L} (hVU : V ≤ U) (f : toAlgFamily.Section U),
    aug V (res hVU f) = smoothRestrict I L hVU (aug U f)
  ker_aug : ∀ U : Opens L, RingHom.ker (aug U).toRingHom = fil U 1
  aug_surjective : ∀ U : Opens L, Function.Surjective (aug U)

section SheafAPI

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {L : Type uL} [TopologicalSpace L] [ChartedSpace H L]

/-- Section type of an `AugmentedFilteredAlgSheaf` over `U`. -/
abbrev AugmentedFilteredAlgSheaf.Section (S : AugmentedFilteredAlgSheaf.{uA} I L) (U : Opens L) :=
  S.toAlgFamily.Section U

/-- A local trivialization of an `AugmentedFilteredAlgSheaf` over `U` of codimension `d`. -/
structure LocalTriv (S : AugmentedFilteredAlgSheaf.{uA} I L) (d : ℕ) (U : Opens L) where
  /-- Natural `ℝ`-algebra isomorphism with formal power series over `C^∞(V)` for `V ≤ U`. -/
  equiv : ∀ {V : Opens L}, V ≤ U → S.Section V ≃ₐ[ℝ] MvPowerSeries (Fin d) C^∞⟮I, V; ℝ⟯
  natural : ∀ {V W : Opens L} (hWV : W ≤ V) (hVU : V ≤ U) (f : S.Section V),
    equiv (hWV.trans hVU) (S.res hWV f) = mvPowerSeriesRestrict I L d hWV (equiv hVU f)
  map_fil : ∀ {V : Opens L} (hV : V ≤ U) (k : ℕ) (f : S.Section V),
    f ∈ S.fil V k ↔ equiv hV f ∈ MvPowerSeries.varsIdeal (Fin d) C^∞⟮I, V; ℝ⟯ ^ k
  map_aug : ∀ {V : Opens L} (hV : V ≤ U) (f : S.Section V),
    MvPowerSeries.constantCoeff (equiv hV f) = S.aug V f

/-- Restriction of a local trivialization from `U` to `V ≤ U`. -/
def LocalTriv.restrict {S : AugmentedFilteredAlgSheaf.{uA} I L} {d : ℕ} {U V : Opens L}
    (τ : LocalTriv S d U) (hVU : V ≤ U) : LocalTriv S d V where
  equiv hW := τ.equiv (hW.trans hVU)
  natural hZW hWV f := τ.natural hZW (hWV.trans hVU) f
  map_fil hW k f := τ.map_fil (hW.trans hVU) k f
  map_aug hW f := τ.map_aug (hW.trans hVU) f

/-- Equivalence component of a restricted local trivialization. -/
@[simp] theorem LocalTriv.restrict_equiv {S : AugmentedFilteredAlgSheaf.{uA} I L} {d : ℕ}
    {U V W : Opens L} (τ : LocalTriv S d U) (hVU : V ≤ U) (hW : W ≤ V) :
    (τ.restrict hVU).equiv hW = τ.equiv (hW.trans hVU) := by rfl

end SheafAPI

/-- A formal neighborhood of codimension `d` of a smooth manifold `L`. -/
structure FormalNeighborhood.{v, uE, uH, u} {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type uH} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    (L : Type u) [TopologicalSpace L] [ChartedSpace H L] (d : ℕ) extends
    AugmentedFilteredAlgSheaf.{v} I L where
  localTriv : ∀ x : L, ∃ U : Opens L, x ∈ U ∧ Nonempty (LocalTriv toAugmentedFilteredAlgSheaf d U)

section NbhdAPI

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {L : Type uL} [TopologicalSpace L] [ChartedSpace H L] {d : ℕ}

/-- Section type of a `FormalNeighborhood` over `U`. -/
abbrev FormalNeighborhood.Section (N : FormalNeighborhood.{uA} I L d) (U : Opens L) :=
  N.toAlgFamily.Section U

/-- A section lies in the first filtration ideal iff its augmentation vanishes. -/
theorem FormalNeighborhood.mem_fil_one_iff (N : FormalNeighborhood.{uA} I L d)
    {U : Opens L} {f : N.Section U} : f ∈ N.fil U 1 ↔ N.aug U f = 0 := by
  rw [← N.ker_aug U, RingHom.mem_ker]; rfl

/-- Pointwise functoriality of section restriction on a formal neighborhood. -/
@[simp] theorem FormalNeighborhood.res_res (N : FormalNeighborhood.{uA} I L d)
    {U V W : Opens L} (hWV : W ≤ V) (hVU : V ≤ U) (f : N.Section U) :
    N.res hWV (N.res hVU f) = N.res (hWV.trans hVU) f := DFunLike.congr_fun (N.res_comp hWV hVU) f

/-- Restricting a section along the reflexive inclusion acts as the identity. -/
@[simp] theorem FormalNeighborhood.res_self (N : FormalNeighborhood.{uA} I L d)
    {U : Opens L} (f : N.Section U) : N.res (le_refl U) f = f :=
  DFunLike.congr_fun (N.res_refl U) f

/-- Isomorphism of formal neighborhoods of `L` of codimension `d`. -/
structure FormalNeighborhood.Iso (N₁ N₂ : FormalNeighborhood.{uA} I L d) where
  /-- Componentwise `ℝ`-algebra isomorphism on sections over each open set `U`. -/
  equiv : ∀ U : Opens L, N₁.Section U ≃ₐ[ℝ] N₂.Section U
  natural : ∀ {U V : Opens L} (hVU : V ≤ U) (f : N₁.Section U),
    equiv V (N₁.res hVU f) = N₂.res hVU (equiv U f)
  map_fil : ∀ (U : Opens L) (k : ℕ) (f : N₁.Section U),
    f ∈ N₁.fil U k ↔ equiv U f ∈ N₂.fil U k
  map_aug : ∀ (U : Opens L) (f : N₁.Section U), N₂.aug U (equiv U f) = N₁.aug U f

namespace FormalNeighborhood.Iso

/-- Extensionality for isomorphisms of formal neighborhoods. -/
@[ext] theorem ext {N₁ N₂ : FormalNeighborhood.{uA} I L d}
    {φ ψ : FormalNeighborhood.Iso N₁ N₂}
    (h : ∀ U : Opens L, φ.equiv U = ψ.equiv U) : φ = ψ := by
  cases φ; cases ψ; congr; exact funext h

/-- Identity isomorphism of a formal neighborhood. -/
def refl (N : FormalNeighborhood.{uA} I L d) : FormalNeighborhood.Iso N N :=
  ⟨fun _ ↦ AlgEquiv.refl, fun _ _ ↦ rfl, fun _ _ _ ↦ Iff.rfl, fun _ _ ↦ rfl⟩

/-- Componentwise equivalence of the identity isomorphism. -/
@[simp] theorem refl_equiv (N : FormalNeighborhood.{uA} I L d) (U : Opens L) :
    (refl N).equiv U = AlgEquiv.refl := by rfl

/-- Inverse isomorphism of a formal neighborhood isomorphism. -/
def symm {N₁ N₂ : FormalNeighborhood.{uA} I L d} (φ : FormalNeighborhood.Iso N₁ N₂) :
    FormalNeighborhood.Iso N₂ N₁ where
  equiv U := (φ.equiv U).symm
  natural {U V} hVU f := by
    apply (φ.equiv V).injective; rw [AlgEquiv.apply_symm_apply, φ.natural hVU,
      AlgEquiv.apply_symm_apply]
  map_fil U k f := by
    simpa [AlgEquiv.apply_symm_apply] using (φ.map_fil U k ((φ.equiv U).symm f)).symm
  map_aug U f := by
    simpa [AlgEquiv.apply_symm_apply] using (φ.map_aug U ((φ.equiv U).symm f)).symm

/-- Componentwise equivalence of the inverse isomorphism. -/
@[simp] theorem symm_equiv {N₁ N₂ : FormalNeighborhood.{uA} I L d}
    (φ : FormalNeighborhood.Iso N₁ N₂) (U : Opens L) :
    φ.symm.equiv U = (φ.equiv U).symm := by rfl

/-- Composition of two formal neighborhood isomorphisms. -/
def trans {N₁ N₂ N₃ : FormalNeighborhood.{uA} I L d}
    (φ : FormalNeighborhood.Iso N₁ N₂) (ψ : FormalNeighborhood.Iso N₂ N₃) :
    FormalNeighborhood.Iso N₁ N₃ where
  equiv U := (φ.equiv U).trans (ψ.equiv U)
  natural hVU f := by simp [AlgEquiv.trans_apply, φ.natural hVU, ψ.natural hVU]
  map_fil U k f := (φ.map_fil U k f).trans (ψ.map_fil U k (φ.equiv U f))
  map_aug U f := by simp [AlgEquiv.trans_apply, ψ.map_aug, φ.map_aug]

/-- Componentwise equivalence of a composite isomorphism. -/
@[simp] theorem trans_equiv {N₁ N₂ N₃ : FormalNeighborhood.{uA} I L d}
    (φ : FormalNeighborhood.Iso N₁ N₂) (ψ : FormalNeighborhood.Iso N₂ N₃) (U : Opens L) :
    (φ.trans ψ).equiv U = (φ.equiv U).trans (ψ.equiv U) := by rfl

end FormalNeighborhood.Iso

/-- Two formal neighborhoods of `L` of codimension `d` are isomorphic if there exists an
isomorphism between them. -/
def FormalNeighborhood.IsIsomorphic (N₁ N₂ : FormalNeighborhood.{uA} I L d) : Prop :=
  Nonempty (FormalNeighborhood.Iso N₁ N₂)

/-- Defining formula for `FormalNeighborhood.IsIsomorphic`. -/
theorem FormalNeighborhood.isIsomorphic_def (N₁ N₂ : FormalNeighborhood.{uA} I L d) :
    N₁.IsIsomorphic N₂ ↔ Nonempty (FormalNeighborhood.Iso N₁ N₂) := Iff.rfl

/-- Unfolding characterization of `FormalNeighborhood.IsIsomorphic`. -/
@[simp] theorem FormalNeighborhood.isIsomorphic_iff
    {N₁ N₂ : FormalNeighborhood.{uA} I L d} :
    N₁.IsIsomorphic N₂ ↔ Nonempty (FormalNeighborhood.Iso N₁ N₂) := Iff.rfl

/-- Isomorphism of formal neighborhoods is reflexive. -/
theorem FormalNeighborhood.isIsomorphic_refl (N : FormalNeighborhood.{uA} I L d) :
    N.IsIsomorphic N := ⟨FormalNeighborhood.Iso.refl N⟩

/-- Isomorphism of formal neighborhoods is symmetric. -/
theorem FormalNeighborhood.isIsomorphic_symm
    {N₁ N₂ : FormalNeighborhood.{uA} I L d} (h : N₁.IsIsomorphic N₂) :
    N₂.IsIsomorphic N₁ := h.map FormalNeighborhood.Iso.symm

/-- Isomorphism of formal neighborhoods is transitive. -/
theorem FormalNeighborhood.isIsomorphic_trans
    {N₁ N₂ N₃ : FormalNeighborhood.{uA} I L d}
    (h₁₂ : N₁.IsIsomorphic N₂) (h₂₃ : N₂.IsIsomorphic N₃) :
    N₁.IsIsomorphic N₃ := ⟨h₁₂.some.trans h₂₃.some⟩

/-- A formal tubular neighborhood on `N`: a natural sheaf splitting of `N.aug`. -/
structure FormalTubularNeighborhood (N : FormalNeighborhood.{uA} I L d) where
  /-- Pullback `ℝ`-algebra homomorphism splitting the augmentation `N.aug U`. -/
  pullback : ∀ U : Opens L, C^∞⟮I, U; ℝ⟯ →ₐ[ℝ] N.Section U
  natural : ∀ {U V : Opens L} (hVU : V ≤ U) (f : C^∞⟮I, U; ℝ⟯),
    N.res hVU (pullback U f) = pullback V (smoothRestrict I L hVU f)
  aug_comp_pullback : ∀ U : Opens L, (N.aug U).comp (pullback U) = AlgHom.id ℝ C^∞⟮I, U; ℝ⟯

/-- Pointwise section identity for the augmentation and formal tubular pullback. -/
@[simp] theorem FormalTubularNeighborhood.aug_pullback {N : FormalNeighborhood.{uA} I L d}
    (T : FormalTubularNeighborhood N) (U : Opens L) (f : C^∞⟮I, U; ℝ⟯) :
    N.aug U (T.pullback U f) = f := DFunLike.congr_fun (T.aug_comp_pullback U) f

end NbhdAPI

section TrivialNbhd

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  (L : Type uL) [TopologicalSpace L] [ChartedSpace H L]

private lemma exists_smooth_glue {W : Opens L} (S : Set (Opens L))
    (hSW : ∀ U ∈ S, U ≤ W) (hcov : W ≤ sSup S) (s : ∀ U : S, C^∞⟮I, U.1; ℝ⟯)
    (hcompat : ∀ U V : S,
      smoothRestrict I L (inf_le_left : U.1 ⊓ V.1 ≤ U.1) (s U) =
        smoothRestrict I L (inf_le_right : U.1 ⊓ V.1 ≤ V.1) (s V)) :
    ∃ f : C^∞⟮I, W; ℝ⟯, ∀ U : S, smoothRestrict I L (hSW U.1 U.2) f = s U := by
  classical
  have hex : ∀ x : W, ∃ U : S, x.1 ∈ U.1 := fun x ↦ by
    rcases Opens.mem_sSup.mp (hcov x.2) with ⟨U, hUS, hxU⟩; exact ⟨⟨U, hUS⟩, hxU⟩
  let g : W → ℝ := fun x ↦ s (Classical.choose (hex x)) ⟨x.1, Classical.choose_spec (hex x)⟩
  have hg_eq : ∀ (U : S) (x : W) (hx : x.1 ∈ U.1), g x = s U ⟨x.1, hx⟩ := fun U x hx ↦ by
    simpa [g, smoothRestrict_apply] using DFunLike.congr_fun
      (hcompat (Classical.choose (hex x)) U) ⟨x.1, Classical.choose_spec (hex x), hx⟩
  have hg_smooth : ContMDiff I 𝓘(ℝ, ℝ) ∞ g := fun x ↦ by
    rcases hex x with ⟨U, hxU⟩
    let extU : L → ℝ := fun z ↦ if hz : z ∈ U.1 then s U ⟨z, hz⟩ else 0
    have h2 : ContMDiffAt I 𝓘(ℝ, ℝ) ∞ extU x.1 := by
      rw [← contMDiffAt_subtype_iff (U := U.1) (x := ⟨x.1, hxU⟩)]
      exact (s U).contMDiff.contMDiffAt.congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun y ↦ by simp [extU, y.2])
    exact (h2.comp x contMDiff_subtype_val.contMDiffAt).congr_of_eventuallyEq (by
      filter_upwards [(U.1.isOpen.preimage continuous_subtype_val).mem_nhds hxU] with y hy
      rw [hg_eq U y hy]; exact (dite_eq_left_iff.mpr fun h ↦ absurd hy h).symm)
  exact ⟨⟨g, hg_smooth⟩, fun U ↦ by ext x; exact hg_eq U ⟨x.1, hSW U.1 U.2 x.2⟩ x.2⟩

/-- Constant-coefficient `ℝ`-algebra homomorphism
`MvPowerSeries (Fin d) C^∞⟮I, U; ℝ⟯ →ₐ[ℝ] C^∞⟮I, U; ℝ⟯`. -/
@[expose]
def mvPowerSeriesConstantCoeffAlgHom (d : ℕ) (U : Opens L) :
    MvPowerSeries (Fin d) C^∞⟮I, U; ℝ⟯ →ₐ[ℝ] C^∞⟮I, U; ℝ⟯ where
  toRingHom := MvPowerSeries.constantCoeff
  commutes' r := by rw [MvPowerSeries.algebraMap_apply]; exact MvPowerSeries.constantCoeff_C _

/-- Evaluation formula for `mvPowerSeriesConstantCoeffAlgHom`. -/
@[simp] theorem mvPowerSeriesConstantCoeffAlgHom_apply (d : ℕ) (U : Opens L)
    (f : MvPowerSeries (Fin d) C^∞⟮I, U; ℝ⟯) :
    mvPowerSeriesConstantCoeffAlgHom I L d U f = MvPowerSeries.constantCoeff f := rfl

/-- Constant power series `ℝ`-algebra homomorphism
`C^∞⟮I, U; ℝ⟯ →ₐ[ℝ] MvPowerSeries (Fin d) C^∞⟮I, U; ℝ⟯`. -/
@[expose]
def mvPowerSeriesCAlgHom (d : ℕ) (U : Opens L) :
    C^∞⟮I, U; ℝ⟯ →ₐ[ℝ] MvPowerSeries (Fin d) C^∞⟮I, U; ℝ⟯ where
  toRingHom := MvPowerSeries.C
  commutes' r := (MvPowerSeries.algebraMap_apply (σ := Fin d) (r := r)).symm

/-- Evaluation formula for `mvPowerSeriesCAlgHom`. -/
@[simp] theorem mvPowerSeriesCAlgHom_apply (d : ℕ) (U : Opens L) (g : C^∞⟮I, U; ℝ⟯) :
    mvPowerSeriesCAlgHom I L d U g = MvPowerSeries.C g := rfl

/-- Open-set family of `C^∞`-valued formal power series
`U ↦ MvPowerSeries (Fin d) C^∞⟮I, U; ℝ⟯`. -/
@[expose]
def trivialAlgFamily (d : ℕ) : AlgFamily.{uL, uL} L where
  carrier U := MvPowerSeries (Fin d) C^∞⟮I, U; ℝ⟯
  commRing _ := inferInstance
  algebra _ := inferInstance

/-- Canonical `ℝ`-algebra equivalence between `(trivialAlgFamily I L d).Section U` and
`MvPowerSeries (Fin d) C^∞⟮I, U; ℝ⟯`. -/
@[expose]
def trivialAlgSectionEquiv (d : ℕ) (U : Opens L) :
    (trivialAlgFamily I L d).Section U ≃ₐ[ℝ] MvPowerSeries (Fin d) C^∞⟮I, U; ℝ⟯ :=
  (trivialAlgFamily I L d).sectionEquiv U

/-- Defining formula for `trivialAlgSectionEquiv`. -/
theorem trivialAlgSectionEquiv_def (d : ℕ) (U : Opens L) :
    trivialAlgSectionEquiv I L d U = (trivialAlgFamily I L d).sectionEquiv U := rfl

/-- The canonical trivial formal neighborhood of codimension `d` of `L`. -/
@[expose]
def trivialFormalNeighborhood (d : ℕ) : FormalNeighborhood.{uL} I L d where
  toAlgFamily := trivialAlgFamily I L d
  res hVU := ((trivialAlgSectionEquiv I L d _).symm.toAlgHom.comp
    (mvPowerSeriesRestrict I L d hVU)).comp (trivialAlgSectionEquiv I L d _).toAlgHom
  res_refl U := by ext f; apply (trivialAlgSectionEquiv I L d U).injective; ext α; simp
  res_comp hWV hVU := by
    ext f; apply (trivialAlgSectionEquiv I L d _).injective
    ext α; simp [← smoothRestrict_comp I L hWV hVU]
  locality S hSW hcov f g hfg := by
    apply (trivialAlgSectionEquiv I L d _).injective; ext α x
    rcases Opens.mem_sSup.mp (hcov x.2) with ⟨U, hUS, hxU⟩
    simpa using congr_arg
      (fun t ↦ MvPowerSeries.coeff α (trivialAlgSectionEquiv I L d U t) ⟨x.1, hxU⟩) (hfg U hUS)
  gluing {W} S hSW hcov s hcompat := by
    have hcoeff : ∀ α : Fin d →₀ ℕ, ∃ g : C^∞⟮I, W; ℝ⟯, ∀ U : S,
        smoothRestrict I L (hSW U.1 U.2) g =
          MvPowerSeries.coeff α (trivialAlgSectionEquiv I L d U.1 (s U)) := fun α ↦
      exists_smooth_glue I L S hSW hcov
        (fun U ↦ MvPowerSeries.coeff α (trivialAlgSectionEquiv I L d U.1 (s U))) fun U V ↦ by
          ext x
          simpa using congr_arg
            (fun t ↦ MvPowerSeries.coeff α (trivialAlgSectionEquiv I L d (U.1 ⊓ V.1) t) x)
            (hcompat U V)
    choose g hg using hcoeff
    refine ⟨(trivialAlgSectionEquiv I L d W).symm (fun α ↦ g α), fun U ↦ ?_⟩
    apply (trivialAlgSectionEquiv I L d U.1).injective; apply MvPowerSeries.ext; intro α
    simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, AlgEquiv.apply_symm_apply,
      coeff_mvPowerSeriesRestrict]
    rw [MvPowerSeries.coeff_apply]; exact hg α U
  fil U k := (MvPowerSeries.varsIdeal (Fin d) C^∞⟮I, U; ℝ⟯ ^ k).comap
    (trivialAlgSectionEquiv I L d U).toRingHom
  fil_zero U := by simp [pow_zero]
  fil_antitone U j k hjk f hf := Ideal.pow_le_pow_right hjk hf
  fil_mul U j k := by
    rw [Ideal.mul_le]; intro f hf g hg
    change trivialAlgSectionEquiv I L d U (f * g) ∈
      MvPowerSeries.varsIdeal (Fin d) C^∞⟮I, U; ℝ⟯ ^ (j + k)
    rw [map_mul, pow_add]; exact Ideal.mul_mem_mul hf hg
  res_mem_fil hVU k f hf := by
    change trivialAlgSectionEquiv I L d _ f ∈
      MvPowerSeries.varsIdeal (Fin d) C^∞⟮I, _; ℝ⟯ ^ k at hf
    change trivialAlgSectionEquiv I L d _ ((trivialAlgSectionEquiv I L d _).symm
      (mvPowerSeriesRestrict I L d hVU (trivialAlgSectionEquiv I L d _ f))) ∈
      MvPowerSeries.varsIdeal (Fin d) C^∞⟮I, _; ℝ⟯ ^ k
    rw [AlgEquiv.apply_symm_apply]
    rw [MvPowerSeries.mem_varsIdeal_pow_iff] at hf ⊢
    intro α hα; rw [coeff_mvPowerSeriesRestrict, hf α hα, map_zero]
  aug U := (mvPowerSeriesConstantCoeffAlgHom I L d U).comp
    (trivialAlgSectionEquiv I L d U).toAlgHom
  aug_res hVU f := by
    simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, AlgEquiv.apply_symm_apply]
    exact constantCoeff_mvPowerSeriesRestrict I L d hVU _
  ker_aug U := by
    ext f
    change MvPowerSeries.constantCoeff (trivialAlgSectionEquiv I L d U f) = 0 ↔
      trivialAlgSectionEquiv I L d U f ∈ MvPowerSeries.varsIdeal (Fin d) C^∞⟮I, U; ℝ⟯ ^ 1
    rw [MvPowerSeries.mem_varsIdeal_pow_iff]
    exact ⟨fun h α hα ↦ by
      have hα0 : α = 0 := by rw [Nat.lt_one_iff, Finsupp.degree_eq_zero_iff] at hα; exact hα
      simpa [hα0, MvPowerSeries.coeff_zero_eq_constantCoeff] using h,
      fun h ↦ by simpa [MvPowerSeries.coeff_zero_eq_constantCoeff] using h 0 (by simp)⟩
  aug_surjective U g := ⟨(trivialAlgSectionEquiv I L d U).symm (MvPowerSeries.C g), by
    simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, AlgEquiv.apply_symm_apply]
    exact MvPowerSeries.constantCoeff_C g⟩
  localTriv _ := ⟨⊤, trivial, ⟨{
    equiv := fun _ ↦ trivialAlgSectionEquiv I L d _
    natural := fun _ _ _ ↦ by
      simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, AlgEquiv.apply_symm_apply]
    map_fil := fun _ _ _ ↦ Iff.rfl, map_aug := fun _ _ ↦ rfl }⟩⟩

/-- Canonical `ℝ`-algebra equivalence `(trivialFormalNeighborhood I L d).Section U ≃ₐ[ℝ]
MvPowerSeries (Fin d) C^∞⟮I, U; ℝ⟯`. -/
def trivialSectionEquiv (d : ℕ) (U : Opens L) :
    (trivialFormalNeighborhood I L d).Section U ≃ₐ[ℝ] MvPowerSeries (Fin d) C^∞⟮I, U; ℝ⟯ :=
  (trivialFormalNeighborhood I L d).toAlgFamily.sectionEquiv U

/-- Evaluation formula for `trivialSectionEquiv`. -/
@[simp] theorem trivialSectionEquiv_apply (d : ℕ) (U : Opens L)
    (f : (trivialFormalNeighborhood I L d).Section U) :
    trivialSectionEquiv I L d U f = f.val := by rfl

/-- Evaluation formula for `(trivialSectionEquiv I L d U).symm`. -/
@[simp] theorem trivialSectionEquiv_symm_apply (d : ℕ) (U : Opens L)
    (f : MvPowerSeries (Fin d) C^∞⟮I, U; ℝ⟯) :
    (trivialSectionEquiv I L d U).symm f = ⟨f⟩ := by rfl

/-- Action of `trivialSectionEquiv` on section restriction. -/
theorem trivialSectionEquiv_res (d : ℕ) {U V : Opens L} (hVU : V ≤ U)
    (f : (trivialFormalNeighborhood I L d).Section U) :
    trivialSectionEquiv I L d V ((trivialFormalNeighborhood I L d).res hVU f) =
      mvPowerSeriesRestrict I L d hVU (trivialSectionEquiv I L d U f) := by
  change trivialAlgSectionEquiv I L d V ((trivialAlgSectionEquiv I L d V).symm
    (mvPowerSeriesRestrict I L d hVU (trivialAlgSectionEquiv I L d U f))) = _
  exact AlgEquiv.apply_symm_apply _ _

/-- Action of the augmentation on `trivialFormalNeighborhood` via `trivialSectionEquiv`. -/
@[simp] theorem trivialSectionEquiv_aug (d : ℕ) (U : Opens L)
    (f : (trivialFormalNeighborhood I L d).Section U) :
    (trivialFormalNeighborhood I L d).aug U f =
      MvPowerSeries.constantCoeff (trivialSectionEquiv I L d U f) := by rfl

/-- Canonical global trivialization of `trivialFormalNeighborhood I L d` over `⊤`. -/
def trivialLocalTriv (d : ℕ) :
    LocalTriv (trivialFormalNeighborhood I L d).toAugmentedFilteredAlgSheaf d (⊤ : Opens L) where
  equiv _ := trivialSectionEquiv I L d _
  natural _ _ f := trivialSectionEquiv_res I L d _ f
  map_fil _ _ _ := Iff.rfl
  map_aug _ f := (trivialSectionEquiv_aug I L d _ f).symm

/-- Equivalence component of `trivialLocalTriv`. -/
@[simp] theorem trivialLocalTriv_equiv (d : ℕ) {V : Opens L} (hV : V ≤ ⊤) :
    (trivialLocalTriv I L d).equiv hV = trivialSectionEquiv I L d V := by rfl

/-- Canonical formal tubular neighborhood on `trivialFormalNeighborhood I L d`. -/
def trivialTubular (d : ℕ) : FormalTubularNeighborhood (trivialFormalNeighborhood I L d) where
  pullback U := (trivialSectionEquiv I L d U).symm.toAlgHom.comp (mvPowerSeriesCAlgHom I L d U)
  natural hVU f := by
    apply (trivialSectionEquiv I L d _).injective; rw [trivialSectionEquiv_res]
    simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, AlgEquiv.apply_symm_apply]
    exact mvPowerSeriesRestrict_C I L d hVU f
  aug_comp_pullback U := AlgHom.ext fun f ↦ by
    rw [AlgHom.comp_apply, AlgHom.id_apply, trivialSectionEquiv_aug]
    simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, AlgEquiv.apply_symm_apply]
    exact MvPowerSeries.constantCoeff_C f

/-- Pullback formula for `trivialTubular`. -/
@[simp] theorem trivialTubular_pullback (d : ℕ) (U : Opens L) (f : C^∞⟮I, U; ℝ⟯) :
    (trivialTubular I L d).pullback U f =
      (trivialSectionEquiv I L d U).symm (MvPowerSeries.C f) := by rfl

/-- Action of `trivialSectionEquiv` on the pullback of `trivialTubular`. -/
theorem trivialSectionEquiv_trivialTubular_pullback (d : ℕ) (U : Opens L)
    (f : C^∞⟮I, U; ℝ⟯) :
    trivialSectionEquiv I L d U ((trivialTubular I L d).pullback U f) = MvPowerSeries.C f := by
  simp [trivialTubular, mvPowerSeriesCAlgHom]

end TrivialNbhd

end FormalNeighborhoodDef

/-! ### Section 3: Formal Vector Fields, Tangency, Pushforwards, and Verticality -/

section FormalVectorFields

universe uA uL

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {L : Type uL} [TopologicalSpace L] [ChartedSpace H L] {d : ℕ}

private def conjDeriv {A B : Type*} [CommRing A] [CommRing B] [Algebra ℝ A] [Algebra ℝ B]
    (e : A ≃ₐ[ℝ] B) (D : Derivation ℝ A A) : Derivation ℝ B B :=
  Derivation.mk'
    { toFun := fun g ↦ e (D (e.symm g))
      map_add' := fun _ _ ↦ by simp, map_smul' := fun _ _ ↦ by simp }
    (fun g₁ g₂ ↦ by
      change e (D (e.symm (g₁ * g₂))) = _
      rw [map_mul, Derivation.leibniz, map_add, smul_eq_mul, smul_eq_mul, map_mul, map_mul,
        AlgEquiv.apply_symm_apply, AlgEquiv.apply_symm_apply]; rfl)

private lemma conjDeriv_apply {A B : Type*} [CommRing A] [CommRing B] [Algebra ℝ A] [Algebra ℝ B]
    (e : A ≃ₐ[ℝ] B) (D : Derivation ℝ A A) (g : B) : conjDeriv e D g = e (D (e.symm g)) := rfl

/-- A formal vector field on an open subset `U` of a formal neighborhood `N`. -/
@[ext]
structure FormalVectorFieldOn (N : FormalNeighborhood.{uA} I L d) (U : Opens L) where
  /-- Componentwise `ℝ`-derivation on sections over every open `V ≤ U`. -/
  deriv : ∀ {V : Opens L}, V ≤ U → Derivation ℝ (N.Section V) (N.Section V)
  natural : ∀ {V W : Opens L} (hWV : W ≤ V) (hVU : V ≤ U) (f : N.Section V),
    N.res hWV (deriv hVU f) = deriv (hWV.trans hVU) (N.res hWV f)

namespace FormalVectorFieldOn

variable {N : FormalNeighborhood.{uA} I L d} {U : Opens L}

instance instAddCommGroup : AddCommGroup (FormalVectorFieldOn N U) where
  zero := ⟨fun _ ↦ 0, fun _ _ _ ↦ by simp⟩
  add X Y := ⟨fun hV ↦ X.deriv hV + Y.deriv hV, fun hWV hVU f ↦ by
    simp [X.natural hWV hVU f, Y.natural hWV hVU f]⟩
  neg X := ⟨fun hV ↦ -X.deriv hV, fun hWV hVU f ↦ by simp [X.natural hWV hVU f]⟩
  sub X Y := ⟨fun hV ↦ X.deriv hV - Y.deriv hV, fun hWV hVU f ↦ by
    simp [X.natural hWV hVU f, Y.natural hWV hVU f]⟩
  nsmul n X := ⟨fun hV ↦ n • X.deriv hV, fun hWV hVU f ↦ by simp [X.natural hWV hVU f]⟩
  zsmul n X := ⟨fun hV ↦ n • X.deriv hV, fun hWV hVU f ↦ by simp [X.natural hWV hVU f]⟩
  add_assoc X Y Z := by ext V hV f; exact add_assoc (X.deriv hV f) (Y.deriv hV f) (Z.deriv hV f)
  zero_add X := by ext V hV f; exact zero_add (X.deriv hV f)
  add_zero X := by ext V hV f; exact add_zero (X.deriv hV f)
  add_comm X Y := by ext V hV f; exact add_comm (X.deriv hV f) (Y.deriv hV f)
  neg_add_cancel X := by ext V hV f; exact neg_add_cancel (X.deriv hV f)
  sub_eq_add_neg X Y := by ext V hV f; exact sub_eq_add_neg (X.deriv hV f) (Y.deriv hV f)
  nsmul_zero X := by ext V hV f; exact zero_nsmul (X.deriv hV f)
  nsmul_succ n X := by ext V hV f; exact succ_nsmul (X.deriv hV f) n
  zsmul_zero' X := by ext V hV f; exact zero_zsmul (X.deriv hV f)
  zsmul_succ' n X := by ext V hV f; exact SubNegMonoid.zsmul_succ' n (X.deriv hV f)
  zsmul_neg' n X := by ext V hV f; exact SubNegMonoid.zsmul_neg' n (X.deriv hV f)

/-- Derivation component of the zero formal vector field. -/
@[simp] theorem zero_deriv {V : Opens L} (hV : V ≤ U) :
    (0 : FormalVectorFieldOn N U).deriv hV = 0 := by rfl

/-- Derivation component of a sum of formal vector fields. -/
@[simp] theorem add_deriv (X Y : FormalVectorFieldOn N U) {V : Opens L} (hV : V ≤ U) :
    (X + Y).deriv hV = X.deriv hV + Y.deriv hV := by rfl

/-- Derivation component of the negation of a formal vector field. -/
@[simp] theorem neg_deriv (X : FormalVectorFieldOn N U) {V : Opens L} (hV : V ≤ U) :
    (-X).deriv hV = -X.deriv hV := by rfl

/-- Derivation component of a difference of formal vector fields. -/
@[simp] theorem sub_deriv (X Y : FormalVectorFieldOn N U) {V : Opens L} (hV : V ≤ U) :
    (X - Y).deriv hV = X.deriv hV - Y.deriv hV := by rfl

instance instModuleReal : Module ℝ (FormalVectorFieldOn N U) where
  smul r X := ⟨fun hV ↦ r • X.deriv hV, fun hWV hVU f ↦ by simp [X.natural hWV hVU f]⟩
  one_smul X := by ext V hV f; exact one_smul ℝ (X.deriv hV f)
  mul_smul r s X := by ext V hV f; exact mul_smul r s (X.deriv hV f)
  smul_zero r := by ext V hV f; exact smul_zero r
  smul_add r X Y := by ext V hV f; exact smul_add r (X.deriv hV f) (Y.deriv hV f)
  add_smul r s X := by ext V hV f; exact add_smul r s (X.deriv hV f)
  zero_smul X := by ext V hV f; exact zero_smul ℝ (X.deriv hV f)

/-- Derivation component of a real scalar multiple of a formal vector field. -/
@[simp] theorem smul_real_deriv (r : ℝ) (X : FormalVectorFieldOn N U) {V : Opens L} (hV : V ≤ U) :
    (r • X).deriv hV = r • X.deriv hV := by rfl

instance instModuleSection : Module (N.Section U) (FormalVectorFieldOn N U) where
  smul a X := ⟨fun hV ↦ N.res hV a • X.deriv hV, fun hWV hVU f ↦ by simp [X.natural hWV hVU f]⟩
  one_smul X := by ext V hV f; change N.res hV 1 * X.deriv hV f = X.deriv hV f; simp
  mul_smul a b X := by
    ext V hV f; change N.res hV (a * b) * _ = N.res hV a * (N.res hV b * _)
    rw [map_mul, mul_assoc]
  smul_zero a := by ext V hV f; exact mul_zero (N.res hV a)
  smul_add a X Y := by ext V hV f; exact mul_add (N.res hV a) (X.deriv hV f) (Y.deriv hV f)
  add_smul a b X := by
    ext V hV f; change N.res hV (a + b) * _ = N.res hV a * _ + N.res hV b * _
    rw [map_add, add_mul]
  zero_smul X := by ext V hV f; change N.res hV 0 * X.deriv hV f = 0; simp

/-- Derivation component of a section scalar multiple of a formal vector field. -/
@[simp] theorem smul_section_deriv (a : N.Section U) (X : FormalVectorFieldOn N U)
    {V : Opens L} (hV : V ≤ U) : (a • X).deriv hV = N.res hV a • X.deriv hV := by rfl

instance instIsScalarTower : IsScalarTower ℝ (N.Section U) (FormalVectorFieldOn N U) where
  smul_assoc r a X := by ext V hV f; simp [Algebra.smul_def, mul_smul]

instance instLieRing : LieRing (FormalVectorFieldOn N U) where
  bracket X Y := ⟨fun hV ↦ ⁅X.deriv hV, Y.deriv hV⁆, fun hWV hVU f ↦ by
    simp only [Derivation.commutator_apply, map_sub, X.natural hWV hVU, Y.natural hWV hVU]⟩
  add_lie X Y Z := by ext V hV f; simp [add_deriv, add_lie]
  lie_add X Y Z := by ext V hV f; simp [add_deriv, lie_add]
  lie_self X := by ext V hV f; simp [zero_deriv]
  leibniz_lie X Y Z := by
    ext V hV f
    exact congr_arg (fun D : Derivation ℝ (N.Section V) (N.Section V) ↦ D f)
      (leibniz_lie (X.deriv hV) (Y.deriv hV) (Z.deriv hV))

/-- Derivation component of the Lie bracket of two formal vector fields. -/
@[simp] theorem bracket_deriv (X Y : FormalVectorFieldOn N U) {V : Opens L} (hV : V ≤ U) :
    ⁅X, Y⁆.deriv hV = ⁅X.deriv hV, Y.deriv hV⁆ := by rfl

instance instLieAlgebraReal : LieAlgebra ℝ (FormalVectorFieldOn N U) where
  lie_smul r X Y := by ext V hV f; simp [smul_real_deriv, lie_smul]

/-- Right Leibniz rule for the Lie bracket of formal vector fields. -/
theorem lie_smul_right (X Y : FormalVectorFieldOn N U) (a : N.Section U) :
    ⁅X, a • Y⁆ = a • ⁅X, Y⁆ + X.deriv le_rfl a • Y := by
  ext V hV f
  simp only [bracket_deriv, smul_section_deriv, add_deriv, Derivation.commutator_apply,
    add_apply, smul_apply, smul_eq_mul, Derivation.leibniz]
  rw [X.natural hV le_rfl a]; ring

/-- Left Leibniz rule for the Lie bracket of formal vector fields. -/
theorem lie_smul_left (X Y : FormalVectorFieldOn N U) (a : N.Section U) :
    ⁅a • X, Y⁆ = a • ⁅X, Y⁆ - Y.deriv le_rfl a • X := by
  rw [← lie_skew (a • X) Y, lie_smul_right, ← lie_skew X Y, smul_neg]; abel

/-- Restriction of a formal vector field from `U` to `V ≤ U`. -/
def restrict {U V : Opens L} (hVU : V ≤ U) (X : FormalVectorFieldOn N U) :
    FormalVectorFieldOn N V := ⟨fun hW ↦ X.deriv (hW.trans hVU), fun hZW _ ↦ X.natural hZW _⟩

/-- Derivation component of a restricted formal vector field. -/
@[simp] theorem restrict_deriv {U V W : Opens L} (hVU : V ≤ U) (hWV : W ≤ V)
    (X : FormalVectorFieldOn N U) :
    (X.restrict hVU).deriv hWV = X.deriv (hWV.trans hVU) := by rfl

/-- Restricting a formal vector field along the reflexive inclusion is the identity. -/
@[simp] theorem restrict_refl (X : FormalVectorFieldOn N U) : X.restrict (le_refl U) = X := by
  ext V hV f; rfl

/-- Functoriality of formal vector field restriction under composition of inclusions. -/
theorem restrict_comp {U V W : Opens L} (hWV : W ≤ V) (hVU : V ≤ U)
    (X : FormalVectorFieldOn N U) :
    (X.restrict hVU).restrict hWV = X.restrict (hWV.trans hVU) := by ext Z hZ f; rfl

/-- Restricting the zero formal vector field yields zero. -/
@[simp] theorem restrict_zero {U V : Opens L} (hVU : V ≤ U) :
    (0 : FormalVectorFieldOn N U).restrict hVU = 0 := by ext W hW f; simp

/-- Restriction of formal vector fields preserves addition. -/
@[simp] theorem restrict_add {U V : Opens L} (hVU : V ≤ U) (X Y : FormalVectorFieldOn N U) :
    (X + Y).restrict hVU = X.restrict hVU + Y.restrict hVU := by ext W hW f; simp

/-- Restriction of formal vector fields intertwines section scalar multiplication. -/
@[simp] theorem restrict_smul {U V : Opens L} (hVU : V ≤ U) (a : N.Section U)
    (X : FormalVectorFieldOn N U) :
    (a • X).restrict hVU = N.res hVU a • X.restrict hVU := by ext W hW f; simp

/-- Restriction of formal vector fields preserves the Lie bracket. -/
@[simp] theorem restrict_lie {U V : Opens L} (hVU : V ≤ U) (X Y : FormalVectorFieldOn N U) :
    ⁅X, Y⁆.restrict hVU = ⁅X.restrict hVU, Y.restrict hVU⁆ := by ext W hW f; simp

/-- Sheaf locality for formal vector fields on `N`. -/
theorem locality {W : Opens L} (S : Set (Opens L)) (hSW : ∀ U ∈ S, U ≤ W) (hcov : W ≤ sSup S)
    {X Y : FormalVectorFieldOn N W}
    (hXY : ∀ U (hU : U ∈ S), X.restrict (hSW U hU) = Y.restrict (hSW U hU)) : X = Y := by
  ext V hVW f
  refine N.locality ((fun U ↦ V ⊓ U) '' S) (by rintro _ ⟨_, _, rfl⟩; exact inf_le_left)
    (fun x hxV ↦ by
      rcases Opens.mem_sSup.mp (hcov (hVW hxV)) with ⟨U, hUS, hxU⟩
      exact Opens.mem_sSup.mpr ⟨V ⊓ U, ⟨U, hUS, rfl⟩, hxV, hxU⟩) _ _ ?_
  rintro T ⟨U, hUS, rfl⟩
  rw [X.natural inf_le_left hVW f, Y.natural inf_le_left hVW f]
  simpa using congr_arg (fun Z : FormalVectorFieldOn N U ↦
    Z.deriv (inf_le_right : V ⊓ U ≤ U) (N.res inf_le_left f)) (hXY U hUS)

/-- Tangency of a formal vector field to the leaf `L`. -/
def IsTangent (X : FormalVectorFieldOn N U) : Prop :=
  ∀ ⦃V : Opens L⦄ (hV : V ≤ U) ⦃f : N.Section V⦄, f ∈ N.fil V 1 → X.deriv hV f ∈ N.fil V 1

/-- Unfolding characterization of `IsTangent`. -/
@[simp] theorem isTangent_iff {X : FormalVectorFieldOn N U} :
    X.IsTangent ↔
      ∀ ⦃V : Opens L⦄ (hV : V ≤ U) ⦃f : N.Section V⦄,
        f ∈ N.fil V 1 → X.deriv hV f ∈ N.fil V 1 := by rfl

/-- The zero formal vector field is tangent to `L`. -/
theorem isTangent_zero : (0 : FormalVectorFieldOn N U).IsTangent := fun V _ _ _ ↦ by
  rw [zero_deriv, zero_apply]; exact (N.fil V 1).zero_mem

/-- The sum of two tangent formal vector fields is tangent. -/
theorem IsTangent.add {X Y : FormalVectorFieldOn N U} (hX : X.IsTangent) (hY : Y.IsTangent) :
    (X + Y).IsTangent := fun V hV _ hf ↦ (N.fil V 1).add_mem (hX hV hf) (hY hV hf)

/-- The difference of two tangent formal vector fields is tangent. -/
theorem IsTangent.sub {X Y : FormalVectorFieldOn N U} (hX : X.IsTangent) (hY : Y.IsTangent) :
    (X - Y).IsTangent := fun V hV _ hf ↦ (N.fil V 1).sub_mem (hX hV hf) (hY hV hf)

/-- A section scalar multiple of a tangent formal vector field is tangent. -/
theorem IsTangent.smul {X : FormalVectorFieldOn N U} (a : N.Section U) (hX : X.IsTangent) :
    (a • X).IsTangent := fun V hV _ hf ↦ (N.fil V 1).mul_mem_left _ (hX hV hf)

/-- The Lie bracket of two tangent formal vector fields is tangent. -/
theorem IsTangent.lie {X Y : FormalVectorFieldOn N U} (hX : X.IsTangent) (hY : Y.IsTangent) :
    ⁅X, Y⁆.IsTangent := fun V hV _ hf ↦
  (N.fil V 1).sub_mem (hX hV (hY hV hf)) (hY hV (hX hV hf))

/-- Tangency to the leaf `L` is a local property. -/
theorem isTangent_of_local {X : FormalVectorFieldOn N U}
    (hloc : ∀ x ∈ U, ∃ (V : Opens L) (hVU : V ≤ U), x ∈ V ∧ (X.restrict hVU).IsTangent) :
    X.IsTangent := fun W hWU f hf ↦ by
  rw [N.mem_fil_one_iff]; ext x
  rcases hloc x.1 (hWU x.2) with ⟨V, hVU, hxV, hV⟩
  have h1 := hV (inf_le_right : W ⊓ V ≤ V) (N.res_mem_fil (inf_le_left : W ⊓ V ≤ W) hf)
  rw [restrict_deriv, ← X.natural inf_le_left hWU f, N.mem_fil_one_iff, N.aug_res] at h1
  simpa using DFunLike.congr_fun h1 ⟨x.1, x.2, hxV⟩

/-- Induced derivation on `C^∞⟮I, V; ℝ⟯` associated to a tangent formal vector field `X`. -/
def baseDeriv (X : FormalVectorFieldOn N U) (hX : X.IsTangent) {V : Opens L} (hV : V ≤ U) :
    Derivation ℝ C^∞⟮I, V; ℝ⟯ C^∞⟮I, V; ℝ⟯ := by
  have hwd : ∀ f₁ f₂ : N.Section V, N.aug V f₁ = N.aug V f₂ →
      N.aug V (X.deriv hV f₁) = N.aug V (X.deriv hV f₂) := fun f₁ f₂ h ↦ by
    have hD := hX hV (N.mem_fil_one_iff.mpr
      (show N.aug V (f₁ - f₂) = 0 by rw [map_sub, h, sub_self]))
    rw [N.mem_fil_one_iff, map_sub, map_sub, sub_eq_zero] at hD; exact hD
  let lift : C^∞⟮I, V; ℝ⟯ → N.Section V := fun g ↦ Classical.choose (N.aug_surjective V g)
  have hlift : ∀ g, N.aug V (lift g) = g := fun g ↦ Classical.choose_spec (N.aug_surjective V g)
  refine Derivation.mk'
    { toFun := fun g ↦ N.aug V (X.deriv hV (lift g))
      map_add' := fun g₁ g₂ ↦ by
        rw [hwd _ (lift g₁ + lift g₂) (by rw [hlift, map_add, hlift, hlift]), map_add, map_add]
      map_smul' := fun r g ↦ by
        rw [hwd _ (r • lift g) (by rw [hlift, map_smul, hlift]), (X.deriv hV).map_smul, map_smul]
        rfl }
    (fun g₁ g₂ ↦ by
      change N.aug V (X.deriv hV (lift (g₁ * g₂))) = _
      rw [hwd _ (lift g₁ * lift g₂) (by rw [hlift, map_mul, hlift, hlift]), Derivation.leibniz,
        map_add, smul_eq_mul, smul_eq_mul, map_mul, map_mul, hlift, hlift]; rfl)

/-- Compatibility of `baseDeriv` with the augmentation homomorphism. -/
@[simp] theorem baseDeriv_aug (X : FormalVectorFieldOn N U) (hX : X.IsTangent) {V : Opens L}
    (hV : V ≤ U) (f : N.Section V) :
    X.baseDeriv hX hV (N.aug V f) = N.aug V (X.deriv hV f) := by
  have hD := hX hV (N.mem_fil_one_iff.mpr
    (show N.aug V (Classical.choose (N.aug_surjective V (N.aug V f)) - f) = 0 by
      rw [map_sub, Classical.choose_spec (N.aug_surjective V (N.aug V f)), sub_self]))
  rw [N.mem_fil_one_iff, map_sub, map_sub, sub_eq_zero] at hD; exact hD

/-- The base derivation map preserves Lie brackets of tangent formal vector fields. -/
theorem baseDeriv_lie {X Y : FormalVectorFieldOn N U} (hX : X.IsTangent) (hY : Y.IsTangent)
    {V : Opens L} (hV : V ≤ U) :
    ⁅X, Y⁆.baseDeriv (hX.lie hY) hV = ⁅X.baseDeriv hX hV, Y.baseDeriv hY hV⁆ := by
  ext g; rcases N.aug_surjective V g with ⟨f, rfl⟩; simp [Derivation.commutator_apply]

/-- Predicate asserting that `X` is tangent to `L` and evaluates at `x : U` to `v`. -/
def HasLeafValueAt (X : FormalVectorFieldOn N U) (x : U) (v : TangentSpace I x.1) : Prop :=
  ∃ hX : X.IsTangent, ∀ f : C^∞⟮I, U; ℝ⟯,
    X.baseDeriv hX le_rfl f x =
      mvfderiv I f x ((TauCeti.Manifold.tangentSpaceOpenEquiv (I := I) x).symm v)

/-- Unfolding characterization of `HasLeafValueAt`. -/
@[simp] theorem hasLeafValueAt_iff {X : FormalVectorFieldOn N U} {x : U}
    {v : TangentSpace I x.1} :
    X.HasLeafValueAt x v ↔
      ∃ hX : X.IsTangent, ∀ f : C^∞⟮I, U; ℝ⟯,
        X.baseDeriv hX le_rfl f x =
          mvfderiv I f x ((TauCeti.Manifold.tangentSpaceOpenEquiv (I := I) x).symm v) := by
  rfl

end FormalVectorFieldOn

section PushforwardAndProjected

variable {N N₁ N₂ N₃ : FormalNeighborhood.{uA} I L d} {U : Opens L}

/-- Pushforward of a formal vector field along an isomorphism of formal neighborhoods. -/
def FormalNeighborhood.Iso.pushforwardVF (φ : FormalNeighborhood.Iso N₁ N₂)
    (X : FormalVectorFieldOn N₁ U) : FormalVectorFieldOn N₂ U where
  deriv {V} hV := conjDeriv (φ.equiv V) (X.deriv hV)
  natural {V W} hWV hVU g := by
    rw [conjDeriv_apply, conjDeriv_apply, ← φ.natural hWV, X.natural hWV hVU]; congr 2
    apply (φ.equiv W).injective
    rw [φ.natural hWV, AlgEquiv.apply_symm_apply, AlgEquiv.apply_symm_apply]

/-- Derivation formula for the pushforward of a formal vector field. -/
@[simp] theorem FormalNeighborhood.Iso.pushforwardVF_deriv_apply
    (φ : FormalNeighborhood.Iso N₁ N₂) {V : Opens L} (hV : V ≤ U)
    (X : FormalVectorFieldOn N₁ U) (g : N₂.Section V) :
    (φ.pushforwardVF X).deriv hV g = φ.equiv V (X.deriv hV ((φ.equiv V).symm g)) := by rfl

/-- Left inverse law for pushforward along an isomorphism and its inverse. -/
@[simp] theorem FormalNeighborhood.Iso.pushforwardVF_symm_apply
    (φ : FormalNeighborhood.Iso N₁ N₂) (X : FormalVectorFieldOn N₁ U) :
    φ.symm.pushforwardVF (φ.pushforwardVF X) = X := by
  ext V hV f; simp

/-- Right inverse law for pushforward along an isomorphism and its inverse. -/
@[simp] theorem FormalNeighborhood.Iso.pushforwardVF_apply_symm
    (φ : FormalNeighborhood.Iso N₁ N₂) (X : FormalVectorFieldOn N₂ U) :
    φ.pushforwardVF (φ.symm.pushforwardVF X) = X := by
  ext V hV f; simp

/-- Pushforward along the identity isomorphism fixes every formal vector field. -/
@[simp] theorem FormalNeighborhood.Iso.pushforwardVF_refl (X : FormalVectorFieldOn N U) :
    (FormalNeighborhood.Iso.refl N).pushforwardVF X = X := by ext V hV f; rfl

/-- Functoriality of formal vector field pushforward under composition of isomorphisms. -/
theorem FormalNeighborhood.Iso.pushforwardVF_trans (φ : FormalNeighborhood.Iso N₁ N₂)
    (ψ : FormalNeighborhood.Iso N₂ N₃) (X : FormalVectorFieldOn N₁ U) :
    (φ.trans ψ).pushforwardVF X = ψ.pushforwardVF (φ.pushforwardVF X) := by ext V hV f; rfl

/-- Given a formal tubular neighborhood `T`, the projected derivation on `C^∞⟮I, V; ℝ⟯`. -/
def FormalTubularNeighborhood.projectedDeriv (T : FormalTubularNeighborhood N)
    (X : FormalVectorFieldOn N U) {V : Opens L} (hV : V ≤ U) :
    Derivation ℝ C^∞⟮I, V; ℝ⟯ C^∞⟮I, V; ℝ⟯ :=
  Derivation.mk'
    { toFun := fun g ↦ N.aug V (X.deriv hV (T.pullback V g))
      map_add' := fun _ _ ↦ by simp, map_smul' := fun _ _ ↦ by simp }
    (fun g₁ g₂ ↦ by
      change N.aug V (X.deriv hV (T.pullback V (g₁ * g₂))) = _
      rw [map_mul, Derivation.leibniz, map_add, smul_eq_mul, smul_eq_mul, map_mul, map_mul,
        T.aug_pullback, T.aug_pullback]; rfl)

/-- Pointwise evaluation formula for `FormalTubularNeighborhood.projectedDeriv`. -/
@[simp] theorem FormalTubularNeighborhood.projectedDeriv_apply (T : FormalTubularNeighborhood N)
    {V : Opens L} (X : FormalVectorFieldOn N U) (hV : V ≤ U) (g : C^∞⟮I, V; ℝ⟯) :
    T.projectedDeriv X hV g = N.aug V (X.deriv hV (T.pullback V g)) := by rfl

/-- For a tangent formal vector field, the projected derivation coincides with `baseDeriv`. -/
theorem FormalTubularNeighborhood.projectedDeriv_eq_baseDeriv (T : FormalTubularNeighborhood N)
    {V : Opens L} {X : FormalVectorFieldOn N U} (hX : X.IsTangent) (hV : V ≤ U) :
    T.projectedDeriv X hV = X.baseDeriv hX hV := by
  ext g; simp [← X.baseDeriv_aug hX hV (T.pullback V g)]

end PushforwardAndProjected

namespace FormalVectorFieldOn

variable {N : FormalNeighborhood.{uA} I L d} {U : Opens L} {T : FormalTubularNeighborhood N}

/-- `π`-compatibility of a formal vector field with a formal tubular neighborhood `T`. -/
def IsPiCompatible (T : FormalTubularNeighborhood N) (X : FormalVectorFieldOn N U) : Prop :=
  ∀ ⦃V : Opens L⦄ (hV : V ≤ U) (f : C^∞⟮I, V; ℝ⟯),
    X.deriv hV (T.pullback V f) = T.pullback V (T.projectedDeriv X hV f)

/-- Unfolding characterization of `IsPiCompatible`. -/
@[simp] theorem isPiCompatible_iff {X : FormalVectorFieldOn N U} :
    X.IsPiCompatible T ↔
      ∀ ⦃V : Opens L⦄ (hV : V ≤ U) (f : C^∞⟮I, V; ℝ⟯),
        X.deriv hV (T.pullback V f) = T.pullback V (T.projectedDeriv X hV f) := by rfl

/-- Characterization of `π`-compatibility for a tangent formal vector field in terms of
`baseDeriv`. -/
theorem isPiCompatible_iff_baseDeriv {X : FormalVectorFieldOn N U} (hX : X.IsTangent) :
    X.IsPiCompatible T ↔
      ∀ ⦃V : Opens L⦄ (hV : V ≤ U) (f : C^∞⟮I, V; ℝ⟯),
        X.deriv hV (T.pullback V f) = T.pullback V (X.baseDeriv hX hV f) := by
  simp [isPiCompatible_iff, T.projectedDeriv_eq_baseDeriv hX]

/-- Verticality of a formal vector field with respect to a formal tubular neighborhood `T`. -/
def IsVertical (T : FormalTubularNeighborhood N) (X : FormalVectorFieldOn N U) : Prop :=
  ∀ ⦃V : Opens L⦄ (hV : V ≤ U) (f : C^∞⟮I, V; ℝ⟯), X.deriv hV (T.pullback V f) = 0

/-- Unfolding characterization of `IsVertical`. -/
@[simp] theorem isVertical_iff {X : FormalVectorFieldOn N U} :
    X.IsVertical T ↔
      ∀ ⦃V : Opens L⦄ (hV : V ≤ U) (f : C^∞⟮I, V; ℝ⟯), X.deriv hV (T.pullback V f) = 0 := by rfl

/-- Every vertical formal vector field is `π`-compatible. -/
theorem IsVertical.isPiCompatible {X : FormalVectorFieldOn N U} (hX : X.IsVertical T) :
    X.IsPiCompatible T := fun _ hV f ↦ by rw [hX hV f]; simp [hX hV f]

/-- A formal vector field is vertical iff it is `π`-compatible with zero projected derivation. -/
theorem isVertical_iff_isPiCompatible_and_projectedDeriv_eq_zero {X : FormalVectorFieldOn N U} :
    X.IsVertical T ↔ X.IsPiCompatible T ∧ ∀ ⦃V : Opens L⦄ (hV : V ≤ U),
      T.projectedDeriv X hV = 0 :=
  ⟨fun hX ↦ ⟨hX.isPiCompatible, fun _ hV ↦ by ext f; simp [hX hV f]⟩,
   fun ⟨hpi, hzero⟩ _ hV f ↦ by rw [hpi hV f, hzero hV, zero_apply, map_zero]⟩

/-- A tangent formal vector field is vertical iff it is `π`-compatible with zero base
derivation. -/
theorem isVertical_iff_isPiCompatible_and_baseDeriv_eq_zero {X : FormalVectorFieldOn N U}
    (hX : X.IsTangent) :
    X.IsVertical T ↔ X.IsPiCompatible T ∧ ∀ ⦃V : Opens L⦄ (hV : V ≤ U),
      X.baseDeriv hX hV = 0 := by
  rw [isVertical_iff_isPiCompatible_and_projectedDeriv_eq_zero]
  simp [T.projectedDeriv_eq_baseDeriv hX]

/-- The zero formal vector field is vertical. -/
theorem isVertical_zero (T : FormalTubularNeighborhood N) :
    (0 : FormalVectorFieldOn N U).IsVertical T := fun _ _ _ ↦ by simp

/-- The sum of two vertical formal vector fields is vertical. -/
theorem IsVertical.add {X Y : FormalVectorFieldOn N U} (hX : X.IsVertical T)
    (hY : Y.IsVertical T) :
    (X + Y).IsVertical T := fun _ hV f ↦ by simp [hX hV f, hY hV f]

/-- A section scalar multiple of a vertical formal vector field is vertical. -/
theorem IsVertical.smul (a : N.Section U) {X : FormalVectorFieldOn N U} (hX : X.IsVertical T) :
    (a • X).IsVertical T := fun _ hV f ↦ by simp [hX hV f]

/-- The Lie bracket of two vertical formal vector fields is vertical. -/
theorem IsVertical.lie {X Y : FormalVectorFieldOn N U} (hX : X.IsVertical T)
    (hY : Y.IsVertical T) :
    ⁅X, Y⁆.IsVertical T := fun _ hV f ↦ by simp [Derivation.commutator_apply, hX hV f, hY hV f]

end FormalVectorFieldOn

end FormalVectorFields

end FormalFoliation

end
