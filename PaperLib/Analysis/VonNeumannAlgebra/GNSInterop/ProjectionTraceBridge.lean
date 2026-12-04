module

public import PaperLib.Analysis.CStarAlgebra.GNSInterop.StateDecompositionBridge
public import PaperLib.Analysis.VonNeumannAlgebra.BasicConstruction
public import PaperLib.Analysis.VonNeumannAlgebra.FactorType
public import PaperLib.Analysis.VonNeumannAlgebra.ProjectionComparison
public import PaperLib.Analysis.VonNeumannAlgebra.ProjectionGeneration
public import TauCeti.Analysis.CStarAlgebra.ProjectionDilation

import Mathlib.Analysis.Normed.Operator.Extend

/-!
# Von Neumann Projection Comparison, Tracial Standard Form, and Factor Dimension Bridge

This module bridges weak-$*$ states and GNS representations from
`PaperLib.Analysis.CStarAlgebra.GNSInterop.StateDecompositionBridge` with Halmos–Naimark
projection dilations (`TauCeti.Analysis.CStarAlgebra.ProjectionDilation`), Murray–von Neumann
projection comparison (`PaperLib.Analysis.VonNeumannAlgebra.ProjectionComparison`), von Neumann
projection generation (`PaperLib.Analysis.VonNeumannAlgebra.ProjectionGeneration`), factor type
classification (`PaperLib.Analysis.VonNeumannAlgebra.FactorType`), and the Jones basic
construction (`PaperLib.Analysis.VonNeumannAlgebra.BasicConstruction`):

1. **Weak-$*$ Tracial States and Murray–von Neumann Comparison**: Defines `IsTracialWeakDualState`
   and `IsFaithfulWeakDualState` on `WeakDual ℂ A`, unifies them with
   `PositiveLinearMap.IsTracialState` and `PositiveLinearMap.IsFaithful`, proves invariance under
   `MurrayVonNeumannEquiv`, monotonicity under `ProjLe` and `MurrayVonNeumannSubequiv`, strict
   monotonicity under `ProjLt` for faithful tracial states, and Murray–von Neumann projection
   finiteness.
2. **Tracial GNS Standard Form and Anti-Unitary Modular Conjugation**: Constructs the involutive
   conjugate-linear isometric equivalence `tracialGNSConj : τ.GNS ≃ₗᵢ⋆[ℂ] τ.GNS` extending
   `a Ω_τ ↦ a^* Ω_τ`, proves `J (J x) = x` and the anti-unitary inner-product law
   `⟪J x, J y⟫_ℂ = ⟪y, x⟫_ℂ`, constructs the commuting right multiplication operators
   `tracialGNSRightOp`, proves that `τ.gnsVector` is cyclic and separating for the generated von
   Neumann algebra `π_τ(A)''`, and establishes isometric GNS faithfulness when `τ` is faithful.
3. **Halmos–Naimark Projection Dilation, Comparison, and Generation Bridge**: Proves that the
   canonical Halmos–Naimark dilation `p = projectionDilation q u c √(c - c²)` of any positive
   contraction `a ∈ [0, 1]` is bounded in projection order by `q + u u^*`, is Murray–von Neumann
   equivalent to `q` (hence preserves every tracial state despite compressing to `q a q`), and
   remains inside any concrete von Neumann algebra `M` containing `q, u, a`.
4. **Tracial Dimension Functions, Finite Factors, and Basic-Construction Scaling**: Constructs
   `tracialDimensionFn` and `scaledTracialDimensionFn` from any faithful tracial state, proves they
   satisfy `StarProjection.IsDimensionFunction`, characterizes Type $\mathrm{II}_1$ and Type
   $\mathrm{I}_n$ factors via tracial projection ranges (recovering `Matrix.traceDimension` from
   `Matrix.normalizedTrace n`), and proves the Jones index bound `1 ≤ β` and corner projection
   dimension scaling for positive Markov traces on basic constructions.

Every result in this module is proved strictly under standard Lean axioms.

## Main declarations

* `Analysis.VonNeumannAlgebra.GNSInterop.IsTracialWeakDualState`,
  `Analysis.VonNeumannAlgebra.GNSInterop.IsFaithfulWeakDualState`,
  `Analysis.VonNeumannAlgebra.GNSInterop.murrayVonNeumann_equiv_preserves_tracialState`,
  `Analysis.VonNeumannAlgebra.GNSInterop.murrayVonNeumann_subequiv_mono_tracialState`,
  `Analysis.VonNeumannAlgebra.GNSInterop.projLt_strictMono_faithful_tracialState`,
  `Analysis.VonNeumannAlgebra.GNSInterop.isProjectionFinite_of_faithful_tracialState`.
* `Analysis.VonNeumannAlgebra.GNSInterop.tracialGNSConj`,
  `Analysis.VonNeumannAlgebra.GNSInterop.tracialGNSRightOp`,
  `Analysis.VonNeumannAlgebra.GNSInterop.tracialGNS_standardForm_antiunitary`.
* `Analysis.VonNeumannAlgebra.GNSInterop.halmosProjectionDilation`,
  `Analysis.VonNeumannAlgebra.GNSInterop.projectionDilation_comparison_bridge`,
  `Analysis.VonNeumannAlgebra.GNSInterop.vonNeumannAlgebra_projectionDilation_mem_bridge`.
* `Analysis.VonNeumannAlgebra.GNSInterop.tracialDimensionFn`,
  `Analysis.VonNeumannAlgebra.GNSInterop.scaledTracialDimensionFn`,
  `Analysis.VonNeumannAlgebra.GNSInterop.finiteFactor_dimensionFn_from_tracialState`,
  `Analysis.VonNeumannAlgebra.GNSInterop.scaledTracialDimensionFn_normalizedTrace_eq`,
  `Analysis.VonNeumannAlgebra.GNSInterop.basicConstruction_markovTrace_dimension_bridge`.
-/

public section

open Set WeakDual
open scoped ComplexOrder CStarAlgebra ENNReal InnerProductSpace NNReal

namespace Analysis.VonNeumannAlgebra.GNSInterop

/-! ### 1. Weak-$*$ Tracial States and Murray–von Neumann Projection Comparison -/

section TracialWeakDualStates

section BasicWeakDualDefs

variable {A : Type*} [CStarAlgebra A] [PartialOrder A]

/-- A weak-$*$ functional `φ : WeakDual ℂ A` is a **tracial state** if `φ ∈ TauCeti.stateSpace A`
and `φ (x * y) = φ (y * x)` for all `x y : A`. -/
def IsTracialWeakDualState (φ : WeakDual ℂ A) : Prop :=
  φ ∈ TauCeti.stateSpace A ∧ ∀ x y : A, φ (x * y) = φ (y * x)

/-- Definitional unfolding of `IsTracialWeakDualState`. -/
theorem isTracialWeakDualState_def (φ : WeakDual ℂ A) :
    IsTracialWeakDualState φ =
      (φ ∈ TauCeti.stateSpace A ∧ ∀ x y : A, φ (x * y) = φ (y * x)) := by rfl

/-- Characterization of `IsTracialWeakDualState`. -/
@[simp, grind =]
theorem isTracialWeakDualState_iff {φ : WeakDual ℂ A} :
    IsTracialWeakDualState φ ↔
      φ ∈ TauCeti.stateSpace A ∧ ∀ x y : A, φ (x * y) = φ (y * x) := by rfl

/-- Underlying `TauCeti.stateSpace` membership of a weak-$*$ tracial state. -/
theorem IsTracialWeakDualState.mem_stateSpace {φ : WeakDual ℂ A}
    (hφ : IsTracialWeakDualState φ) : φ ∈ TauCeti.stateSpace A := hφ.1

/-- Traciality `φ (x * y) = φ (y * x)` of a weak-$*$ tracial state. -/
theorem IsTracialWeakDualState.map_mul_comm {φ : WeakDual ℂ A}
    (hφ : IsTracialWeakDualState φ) (x y : A) : φ (x * y) = φ (y * x) := hφ.2 x y

/-- A weak-$*$ functional `φ : WeakDual ℂ A` is a **faithful state** if `φ ∈ TauCeti.stateSpace A`
and `φ (star x * x) = 0 → x = 0` for all `x : A`. -/
def IsFaithfulWeakDualState (φ : WeakDual ℂ A) : Prop :=
  φ ∈ TauCeti.stateSpace A ∧ ∀ x : A, φ (star x * x) = 0 → x = 0

/-- Definitional unfolding of `IsFaithfulWeakDualState`. -/
theorem isFaithfulWeakDualState_def (φ : WeakDual ℂ A) :
    IsFaithfulWeakDualState φ =
      (φ ∈ TauCeti.stateSpace A ∧ ∀ x : A, φ (star x * x) = 0 → x = 0) := by rfl

/-- Characterization of `IsFaithfulWeakDualState`. -/
@[simp, grind =]
theorem isFaithfulWeakDualState_iff {φ : WeakDual ℂ A} :
    IsFaithfulWeakDualState φ ↔
      φ ∈ TauCeti.stateSpace A ∧ ∀ x : A, φ (star x * x) = 0 → x = 0 := by rfl

/-- **Murray–von Neumann equivalence invariance of tracial states.** Every tracial state
`φ` in `TauCeti.stateSpace A` assigns equal values to Murray–von Neumann equivalent elements. -/
theorem murrayVonNeumann_equiv_preserves_tracialState {φ : WeakDual ℂ A}
    (hφ : IsTracialWeakDualState φ) {p q : A}
    (heq : StarProjection.MurrayVonNeumannEquiv p q) :
    φ p = φ q := by
  obtain ⟨v, hvp, hvq⟩ := StarProjection.murrayVonNeumannEquiv_iff.mp heq
  rw [← hvp, hφ.map_mul_comm, hvq]

/-- Every $*$-projection in a unital $C^*$-algebra admitting a faithful tracial state is
Murray–von Neumann finite. -/
theorem isFiniteProjection_of_faithful_tracialState {φ : WeakDual ℂ A}
    (hφ : IsTracialWeakDualState φ) (hfaith : IsFaithfulWeakDualState φ)
    {p : A} (hp : IsStarProjection p) :
    StarProjection.IsFiniteProjection p := by
  rw [StarProjection.isFiniteProjection_iff]
  refine ⟨hp, fun q hq hqp heq ↦ ?_⟩
  have hpq_val : φ p = φ q := murrayVonNeumann_equiv_preserves_tracialState hφ heq
  have hdiff : IsStarProjection (p - q) := hqp.isStarProjection_sub hq hp
  have hzero_sq : φ (star (p - q) * (p - q)) = 0 := by
    rw [hdiff.isSelfAdjoint.star_eq, hdiff.isIdempotentElem.eq]
    change (toStrongDual φ) (p - q) = 0
    rw [map_sub, toStrongDual_apply, toStrongDual_apply, hpq_val, sub_self]
  exact (sub_eq_zero.mp (hfaith.2 (p - q) hzero_sq)).symm

/-- Every unital $C^*$-algebra admitting a faithful tracial state is projection-finite. -/
theorem isProjectionFinite_of_faithful_tracialState {φ : WeakDual ℂ A}
    (hφ : IsTracialWeakDualState φ) (hfaith : IsFaithfulWeakDualState φ) :
    StarProjection.IsProjectionFinite A :=
  isFiniteProjection_of_faithful_tracialState hφ hfaith (.one A)

end BasicWeakDualDefs

/-- Bundled `PositiveLinearMap.IsTracialState` counterpart of
`murrayVonNeumann_equiv_preserves_tracialState` on any ordered complex $*$-semiring. -/
theorem murrayVonNeumann_equiv_preserves_tracialPositiveLinearMap {M : Type*} [Semiring M]
    [Star M] [PartialOrder M] [Module ℂ M] {τ : M →ₚ[ℂ] ℂ} (hτ : τ.IsTracialState) {p q : M}
    (heq : StarProjection.MurrayVonNeumannEquiv p q) :
    τ p = τ q := by
  obtain ⟨v, hvp, hvq⟩ := StarProjection.murrayVonNeumannEquiv_iff.mp heq
  rw [← hvp, hτ.map_mul_comm, hvq]

section OrderedWeakDualStates

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

/-- Bridge between `PositiveLinearMap.IsTracialState` on `TauCeti.stateToPositiveLinearMap` and
`IsTracialWeakDualState`. -/
theorem isTracialState_stateToPositiveLinearMap_iff {φ : WeakDual ℂ A}
    (hφ : φ ∈ TauCeti.stateSpace A) :
    (TauCeti.stateToPositiveLinearMap φ hφ).IsTracialState ↔ IsTracialWeakDualState φ := by
  rw [PositiveLinearMap.isTracialState_iff, isTracialWeakDualState_iff]
  simp [TauCeti.map_one_of_mem_stateSpace hφ, hφ]

/-- Bridge between `IsTracialWeakDualState` on `τ.toWeakDual` and
`PositiveLinearMap.IsTracialState`. -/
theorem isTracialWeakDualState_toWeakDual_iff (τ : A →ₚ[ℂ] ℂ) :
    IsTracialWeakDualState τ.toWeakDual ↔ τ.IsTracialState := by
  rw [isTracialWeakDualState_iff,
    Analysis.CStarAlgebra.GNSInterop.toWeakDual_mem_stateSpace_iff_map_one,
    PositiveLinearMap.isTracialState_iff]
  simp

/-- Bridge between `PositiveLinearMap.IsFaithful` on `TauCeti.stateToPositiveLinearMap` and
`IsFaithfulWeakDualState`. -/
theorem isFaithful_stateToPositiveLinearMap_iff {φ : WeakDual ℂ A}
    (hφ : φ ∈ TauCeti.stateSpace A) :
    (TauCeti.stateToPositiveLinearMap φ hφ).IsFaithful ↔ IsFaithfulWeakDualState φ := by
  rw [PositiveLinearMap.isFaithful_iff, isFaithfulWeakDualState_iff]
  simp [hφ]

/-- Projection-order monotonicity of any state `φ ∈ TauCeti.stateSpace A`: if `p, q` are
$*$-projections with `ProjLe p q`, then `φ p ≤ φ q`. -/
theorem projLe_mono_weakDualState {φ : WeakDual ℂ A} (hφ : φ ∈ TauCeti.stateSpace A)
    {p q : A} (hp : IsStarProjection p) (hq : IsStarProjection q)
    (hpq : StarProjection.ProjLe p q) :
    φ p ≤ φ q := by
  have hdiff : IsStarProjection (q - p) := hpq.isStarProjection_sub hp hq
  have hnn : 0 ≤ φ (q - p) := TauCeti.map_nonneg_of_mem_stateSpace hφ hdiff.nonneg
  have hsub : φ (q - p) = φ q - φ p := (toStrongDual φ).map_sub q p
  exact sub_nonneg.mp (hsub ▸ hnn)

/-- **Murray–von Neumann subequivalence monotonicity of tracial states.** For $*$-projections
`p, q : A` with `MurrayVonNeumannSubequiv p q` and any tracial state `φ`, `φ p ≤ φ q`. -/
theorem murrayVonNeumann_subequiv_mono_tracialState {φ : WeakDual ℂ A}
    (hφ : IsTracialWeakDualState φ) {p q : A}
    (hp : IsStarProjection p) (hq : IsStarProjection q)
    (hsub : StarProjection.MurrayVonNeumannSubequiv p q) :
    φ p ≤ φ q := by
  obtain ⟨r, hr, hrq, hpr⟩ := StarProjection.murrayVonNeumannSubequiv_iff.mp hsub
  have _ := hp
  rw [murrayVonNeumann_equiv_preserves_tracialState hφ hpr]
  exact projLe_mono_weakDualState hφ.mem_stateSpace hr hq hrq

/-- **Strict projection comparison under a faithful tracial state.** If `φ` is a faithful tracial
state on `A` and `p, q` are $*$-projections with `ProjLt p q`, then `(φ p).re < (φ q).re`. -/
theorem projLt_strictMono_faithful_tracialState {φ : WeakDual ℂ A}
    (hφ : IsTracialWeakDualState φ) (hfaith : IsFaithfulWeakDualState φ)
    {p q : A} (hp : IsStarProjection p) (hq : IsStarProjection q)
    (hlt : StarProjection.ProjLt p q) :
    (φ p).re < (φ q).re := by
  obtain ⟨hsub, hnot_equiv⟩ := StarProjection.projLt_iff.mp hlt
  obtain ⟨r, hr, hrq, hpr⟩ := StarProjection.murrayVonNeumannSubequiv_iff.mp hsub
  have _ := hp
  have hpr_eq : φ p = φ r := murrayVonNeumann_equiv_preserves_tracialState hφ hpr
  have hle_c : φ r ≤ φ q := projLe_mono_weakDualState hφ.1 hr hq hrq
  have hle_re : (φ r).re ≤ (φ q).re := by
    have h1 := (Complex.nonneg_iff.mp (sub_nonneg.mpr hle_c)).1
    simpa using h1
  rw [hpr_eq]
  refine lt_of_le_of_ne hle_re fun heq_re ↦ hnot_equiv ?_
  have hr_im : (φ r).im = 0 :=
    TauCeti.isSelfAdjoint_iff_forall_stateSpace_im_eq_zero.mp hr.isSelfAdjoint φ hφ.1
  have hq_im : (φ q).im = 0 :=
    TauCeti.isSelfAdjoint_iff_forall_stateSpace_im_eq_zero.mp hq.isSelfAdjoint φ hφ.1
  have hrq_val : φ r = φ q := Complex.ext heq_re (hr_im.trans hq_im.symm)
  have hdiff_proj : IsStarProjection (q - r) := hrq.isStarProjection_sub hr hq
  have hzero_sq : φ (star (q - r) * (q - r)) = 0 := by
    rw [hdiff_proj.isSelfAdjoint.star_eq, hdiff_proj.isIdempotentElem.eq]
    change (toStrongDual φ) (q - r) = 0
    rw [map_sub, toStrongDual_apply, toStrongDual_apply, hrq_val, sub_self]
  have hqr_eq : r = q := (sub_eq_zero.mp (hfaith.2 (q - r) hzero_sq)).symm
  exact hqr_eq ▸ hpr

end OrderedWeakDualStates

end TracialWeakDualStates

/-! ### 2. Tracial GNS Standard Form and Anti-Unitary Modular Conjugation -/

section TracialStandardForm

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

omit [PartialOrder A] [StarOrderedRing A] in
private noncomputable def starSemilinearEquiv :
    A ≃ₛₗ[starRingEnd ℂ] A where
  toFun := star
  invFun := star
  left_inv := star_star
  right_inv := star_star
  map_add' := star_add
  map_smul' := star_smul

private lemma norm_toGNS_star_eq {τ : A →ₚ[ℂ] ℂ} (hτ : τ.IsTracialState) (a : A) :
    ‖τ.toGNS.toLinearMap (starSemilinearEquiv a)‖ = ‖τ.toGNS.toLinearMap a‖ := by
  change ‖τ.toGNS (star a)‖ = ‖τ.toGNS a‖
  have hsq : (‖τ.toGNS (star a)‖ ^ 2 : ℂ) = (‖τ.toGNS a‖ ^ 2 : ℂ) := by
    simp only [PositiveLinearMap.toGNS_apply, UniformSpace.Completion.norm_coe,
      PositiveLinearMap.preGNS_norm_sq, PositiveLinearMap.ofPreGNS_toPreGNS, star_star]
    exact hτ.map_mul_comm a (star a)
  have hsq_r : ‖τ.toGNS (star a)‖ ^ 2 = ‖τ.toGNS a‖ ^ 2 := by exact_mod_cast hsq
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq_r

/-- The involutive anti-unitary modular conjugation `J : τ.GNS ≃ₗᵢ⋆[ℂ] τ.GNS` on the GNS Hilbert
space of a tracial state `τ`, extending `[a]_τ ↦ [star a]_τ`. -/
noncomputable def tracialGNSConj {τ : A →ₚ[ℂ] ℂ} (hτ : τ.IsTracialState) :
    τ.GNS ≃ₗᵢ⋆[ℂ] τ.GNS :=
  LinearEquiv.extendOfIsometry (starSemilinearEquiv (A := A)) τ.toGNS.toLinearMap
    τ.toGNS.toLinearMap τ.denseRange_toGNS τ.denseRange_toGNS (norm_toGNS_star_eq hτ)

/-- Action of `tracialGNSConj hτ` on dense GNS classes `τ.toGNS a`. -/
@[grind =]
theorem tracialGNSConj_toGNS {τ : A →ₚ[ℂ] ℂ} (hτ : τ.IsTracialState) (a : A) :
    tracialGNSConj hτ (τ.toGNS a) = τ.toGNS (star a) := by
  change (LinearEquiv.extendOfIsometry (starSemilinearEquiv (A := A)) τ.toGNS.toLinearMap
    τ.toGNS.toLinearMap τ.denseRange_toGNS τ.denseRange_toGNS (norm_toGNS_star_eq hτ))
      (τ.toGNS.toLinearMap a) = τ.toGNS.toLinearMap (starSemilinearEquiv a)
  exact LinearEquiv.extendOfIsometry_eq (starSemilinearEquiv (A := A)) τ.toGNS.toLinearMap
    τ.toGNS.toLinearMap τ.denseRange_toGNS τ.denseRange_toGNS (norm_toGNS_star_eq hτ) a

/-- Action of `tracialGNSConj hτ` on orbit vectors `τ.gnsStarAlgHom a τ.gnsVector`. -/
theorem tracialGNSConj_apply_orbit {τ : A →ₚ[ℂ] ℂ} (hτ : τ.IsTracialState) (a : A) :
    tracialGNSConj hτ (τ.gnsStarAlgHom a τ.gnsVector) =
      τ.gnsStarAlgHom (star a) τ.gnsVector := by
  have horb : ∀ b : A, τ.gnsStarAlgHom b τ.gnsVector = τ.toGNS b := fun b ↦ by
    simp [PositiveLinearMap.toGNS_apply]
  rw [horb a, horb (star a), tracialGNSConj_toGNS]

/-- `tracialGNSConj hτ` fixes the canonical cyclic vector `τ.gnsVector`. -/
@[simp]
theorem tracialGNSConj_gnsVector {τ : A →ₚ[ℂ] ℂ} (hτ : τ.IsTracialState) :
    tracialGNSConj hτ τ.gnsVector = τ.gnsVector := by
  have h1 : τ.gnsVector = τ.toGNS 1 := τ.gnsVector_def.trans (τ.toGNS_apply 1).symm
  rw [h1, tracialGNSConj_toGNS, star_one]

/-- `tracialGNSConj hτ` is involutive (`J (J x) = x`). -/
@[simp]
theorem tracialGNSConj_involutive {τ : A →ₚ[ℂ] ℂ} (hτ : τ.IsTracialState) (x : τ.GNS) :
    tracialGNSConj hτ (tracialGNSConj hτ x) = x := by
  refine τ.denseRange_toGNS.induction_on x
    (isClosed_eq ((tracialGNSConj hτ).continuous.comp (tracialGNSConj hτ).continuous)
      continuous_id)
    fun a ↦ ?_
  rw [tracialGNSConj_toGNS, tracialGNSConj_toGNS, star_star]

/-- Anti-unitary inner-product identity `⟪J x, J y⟫_ℂ = ⟪y, x⟫_ℂ` for `tracialGNSConj hτ`. -/
theorem tracialGNSConj_inner {τ : A →ₚ[ℂ] ℂ} (hτ : τ.IsTracialState) (x y : τ.GNS) :
    ⟪tracialGNSConj hτ x, tracialGNSConj hτ y⟫_ℂ = ⟪y, x⟫_ℂ := by
  have hJ_cont : Continuous (tracialGNSConj hτ) := (tracialGNSConj hτ).continuous
  refine τ.denseRange_toGNS.induction_on y
    (isClosed_eq (continuous_const.inner hJ_cont) (continuous_id.inner continuous_const))
    fun b ↦ ?_
  refine τ.denseRange_toGNS.induction_on x
    (isClosed_eq (hJ_cont.inner continuous_const) (continuous_const.inner continuous_id))
    fun a ↦ ?_
  rw [tracialGNSConj_toGNS, tracialGNSConj_toGNS]
  simp only [PositiveLinearMap.toGNS_apply, UniformSpace.Completion.inner_coe,
    PositiveLinearMap.preGNS_inner_def, PositiveLinearMap.ofPreGNS_toPreGNS, star_star]
  exact hτ.map_mul_comm a (star b)

/-- Right GNS multiplication operator `R_τ(b) = J π_τ(b^*) J : τ.GNS →L[ℂ] τ.GNS` associated with
a tracial state `τ`. -/
noncomputable def tracialGNSRightOp {τ : A →ₚ[ℂ] ℂ} (hτ : τ.IsTracialState) (b : A) :
    τ.GNS →L[ℂ] τ.GNS :=
  let J := tracialGNSConj hτ
  LinearMap.mkContinuous
    { toFun := fun v ↦ J (τ.gnsStarAlgHom (star b) (J v))
      map_add' := fun u v ↦ by simp [map_add]
      map_smul' := fun c v ↦ by
        rw [J.map_smulₛₗ, ContinuousLinearMap.map_smul, J.map_smulₛₗ, starRingEnd_self_apply]
        rfl }
    ‖τ.gnsStarAlgHom (star b)‖
    fun v ↦ by
      dsimp
      rw [J.norm_map]
      exact ((τ.gnsStarAlgHom (star b)).le_opNorm (J v)).trans_eq (by rw [J.norm_map])

/-- Pointwise evaluation of `tracialGNSRightOp hτ b`. -/
@[simp, grind =]
theorem tracialGNSRightOp_apply {τ : A →ₚ[ℂ] ℂ} (hτ : τ.IsTracialState) (b : A) (v : τ.GNS) :
    tracialGNSRightOp hτ b v =
      tracialGNSConj hτ (τ.gnsStarAlgHom (star b) (tracialGNSConj hτ v)) := by rfl

/-- On GNS classes `τ.toGNS a`, `tracialGNSRightOp hτ b` acts by right multiplication
`[a * b]_τ`. -/
theorem tracialGNSRightOp_toGNS {τ : A →ₚ[ℂ] ℂ} (hτ : τ.IsTracialState) (b a : A) :
    tracialGNSRightOp hτ b (τ.toGNS a) = τ.toGNS (a * b) := by
  have hL : ∀ x y : A, τ.gnsStarAlgHom x (τ.toGNS y) = τ.toGNS (x * y) := fun x y ↦ by
    simp [PositiveLinearMap.toGNS_apply]
  rw [tracialGNSRightOp_apply, tracialGNSConj_toGNS, hL, tracialGNSConj_toGNS,
    star_mul, star_star, star_star]

/-- Every right GNS operator `tracialGNSRightOp hτ b` belongs to the commutant `π_τ(A)'`. -/
theorem tracialGNSRightOp_mem_commutant {τ : A →ₚ[ℂ] ℂ} (hτ : τ.IsTracialState) (b : A) :
    tracialGNSRightOp hτ b ∈ τ.gnsStarAlgHom.toNonUnitalStarAlgHom.commutant := by
  rw [NonUnitalStarAlgHom.mem_commutant_iff]; intro a
  refine ContinuousLinearMap.ext fun v ↦ τ.denseRange_toGNS.induction_on v
    (isClosed_eq (by fun_prop) (by fun_prop)) fun x ↦ ?_
  have hL : ∀ y z : A, τ.gnsStarAlgHom.toNonUnitalStarAlgHom y (τ.toGNS z) = τ.toGNS (y * z) :=
    fun y z ↦ by simp [PositiveLinearMap.toGNS_apply]
  simp only [mul_apply_eq_comp]
  rw [hL, tracialGNSRightOp_toGNS, tracialGNSRightOp_toGNS, hL, mul_assoc]

/-- For every tracial state `τ` on a unital $C^*$-algebra `A`, the canonical cyclic vector
`τ.gnsVector` is separating for the generated von Neumann algebra `π_τ(A)''`. -/
theorem isSeparatingVector_gnsVector_of_isTracialState {τ : A →ₚ[ℂ] ℂ} (hτ : τ.IsTracialState) :
    τ.gnsStarAlgHom.toNonUnitalStarAlgHom.vonNeumannAlgebra.IsSeparatingVector τ.gnsVector := by
  rw [VonNeumannAlgebra.isSeparatingVector_iff_isCyclicVector_commutant,
    NonUnitalStarAlgHom.commutant_vonNeumannAlgebra, VonNeumannAlgebra.isCyclicVector_iff,
    eq_top_iff]
  intro v _
  have hcl : IsClosed
      (τ.gnsStarAlgHom.toNonUnitalStarAlgHom.commutant.cyclicSubspace τ.gnsVector : Set τ.GNS) :=
    VonNeumannAlgebra.isClosed_cyclicSubspace _ _
  refine τ.denseRange_toGNS.induction_on v hcl fun b ↦ ?_
  have hb : tracialGNSRightOp hτ b τ.gnsVector = τ.toGNS b := by
    have h1 : τ.gnsVector = τ.toGNS 1 := τ.gnsVector_def.trans (τ.toGNS_apply 1).symm
    rw [h1, tracialGNSRightOp_toGNS, one_mul]
  rw [← hb]
  exact VonNeumannAlgebra.apply_mem_cyclicSubspace (tracialGNSRightOp_mem_commutant hτ b)
    τ.gnsVector

/-- **Standard-form anti-unitary modular conjugation theorem for faithful tracial states.** Let
`τ : A →ₚ[ℂ] ℂ` be a faithful tracial state on a unital complex $C^*$-algebra `A`. Then
`J = tracialGNSConj hτ` satisfies `J (a Ω_τ) = a^* Ω_τ`, `J (J x) = x`, and
`⟪J x, J y⟫_ℂ = ⟪y, x⟫_ℂ`, `τ.gnsVector` is both cyclic and separating for `π_τ(A)''`,
`τ.toGNS` is injective, and `τ.gnsStarAlgHom` is an isometric unital $*$-representation. -/
theorem tracialGNS_standardForm_antiunitary {τ : A →ₚ[ℂ] ℂ}
    (hτ : τ.IsTracialState) (hfaith : τ.IsFaithful) :
    let J := tracialGNSConj hτ
    (∀ a : A, J (τ.gnsStarAlgHom a τ.gnsVector) = τ.gnsStarAlgHom (star a) τ.gnsVector) ∧
    (∀ x : τ.GNS, J (J x) = x) ∧
    (∀ x y : τ.GNS, ⟪J x, J y⟫_ℂ = ⟪y, x⟫_ℂ) ∧
    τ.gnsStarAlgHom.toNonUnitalStarAlgHom.vonNeumannAlgebra.IsCyclicVector τ.gnsVector ∧
    τ.gnsStarAlgHom.toNonUnitalStarAlgHom.vonNeumannAlgebra.IsSeparatingVector τ.gnsVector ∧
    Function.Injective τ.toGNS ∧
    Isometry τ.gnsStarAlgHom := by
  intro J
  have hcyc :
      τ.gnsStarAlgHom.toNonUnitalStarAlgHom.vonNeumannAlgebra.IsCyclicVector τ.gnsVector := by
    rw [VonNeumannAlgebra.isCyclicVector_iff, eq_top_iff]
    intro v _
    have hcl := VonNeumannAlgebra.isClosed_cyclicSubspace
      τ.gnsStarAlgHom.toNonUnitalStarAlgHom.vonNeumannAlgebra τ.gnsVector
    exact τ.denseRange_gnsStarAlgHom_gnsVector.induction_on v hcl fun a ↦
      VonNeumannAlgebra.apply_mem_cyclicSubspace
        (τ.gnsStarAlgHom.toNonUnitalStarAlgHom.apply_mem_vonNeumannAlgebra a) τ.gnsVector
  have hinj_toGNS : Function.Injective τ.toGNS := by
    rw [injective_iff_map_eq_zero]; intro a ha
    have hsq : (‖τ.toGNS a‖ ^ 2 : ℂ) = τ (star a * a) := by
      rw [τ.toGNS_apply, UniformSpace.Completion.norm_coe, τ.preGNS_norm_sq, τ.ofPreGNS_toPreGNS]
    rw [ha, norm_zero] at hsq
    norm_num at hsq
    exact hfaith a hsq.symm
  have hinj_hom : Function.Injective τ.gnsStarAlgHom.toNonUnitalStarAlgHom := by
    rw [injective_iff_map_eq_zero]; intro a ha
    apply hinj_toGNS
    rw [map_zero]
    have horb : (τ.gnsStarAlgHom.toNonUnitalStarAlgHom a) τ.gnsVector = τ.toGNS a := by
      simp [PositiveLinearMap.toGNS_apply]
    rw [← horb, ha, zero_apply]
  exact ⟨tracialGNSConj_apply_orbit hτ, tracialGNSConj_involutive hτ, tracialGNSConj_inner hτ,
    hcyc, isSeparatingVector_gnsVector_of_isTracialState hτ, hinj_toGNS,
    NonUnitalStarAlgHom.isometry τ.gnsStarAlgHom.toNonUnitalStarAlgHom hinj_hom⟩

end TracialStandardForm

/-! ### 3. Halmos–Naimark Projection Dilation, Comparison, and Generation Bridge -/

section ProjectionDilationBridge

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

/-- Canonical Halmos–Naimark $*$-projection dilation
`TauCeti.projectionDilation q u (q * a * q) (CFC.sqrt (q * a * q - (q * a * q) * (q * a * q)))`
realizing a positive contraction `a` as a corner compression under `q`. -/
noncomputable def halmosProjectionDilation (q u a : A) : A :=
  let c := q * a * q
  TauCeti.projectionDilation q u c (CFC.sqrt (c - c * c))

/-- Definitional unfolding of `halmosProjectionDilation`. -/
theorem halmosProjectionDilation_def (q u a : A) :
    halmosProjectionDilation q u a =
      TauCeti.projectionDilation q u (q * a * q)
        (CFC.sqrt (q * a * q - (q * a * q) * (q * a * q))) := by rfl

private lemma mul_proj_eq_self_of_nonneg_le {q x : A} (hq : IsStarProjection q)
    (hx0 : 0 ≤ x) (hxq : x ≤ q) :
    CFC.sqrt x * q = CFC.sqrt x := by
  have hqs : star q = q := hq.isSelfAdjoint.star_eq
  have h1q_nn : 0 ≤ 1 - q := hq.one_sub.nonneg
  have hx1q : (1 - q) * x * (1 - q) = 0 := by
    have hle : (1 - q) * x * (1 - q) ≤ (1 - q) * q * (1 - q) := by
      simpa [hq.one_sub.isSelfAdjoint.star_eq] using
        star_left_conjugate_le_conjugate hxq (1 - q)
    have hq0 : (1 - q) * q * (1 - q) = 0 := by
      rw [sub_mul, one_mul, hq.isIdempotentElem.eq, sub_self, zero_mul]
    rw [hq0] at hle
    exact le_antisymm hle (by simpa [hq.one_sub.isSelfAdjoint.star_eq] using
      star_left_conjugate_nonneg hx0 (1 - q))
  have hs_sa : IsSelfAdjoint (CFC.sqrt x) := (CFC.sqrt_nonneg x).isSelfAdjoint
  have hs_sq : CFC.sqrt x * CFC.sqrt x = x := CFC.sqrt_mul_sqrt_self x hx0
  have hsq0 : star (CFC.sqrt x * (1 - q)) * (CFC.sqrt x * (1 - q)) = 0 := by
    calc star (CFC.sqrt x * (1 - q)) * (CFC.sqrt x * (1 - q))
      _ = (1 - q) * (CFC.sqrt x * CFC.sqrt x) * (1 - q) := by
          rw [star_mul, star_sub, star_one, hqs, hs_sa.star_eq]; noncomm_ring
      _ = 0 := by rw [hs_sq, hx1q]
  have hzero := star_mul_self_eq_zero.mp hsq0
  rwa [mul_sub, mul_one, sub_eq_zero, eq_comm] at hzero

/-- **Halmos–Naimark projection dilation and Murray–von Neumann comparison bridge.** Let `q` be a
$*$-projection in a unital complex $C^*$-algebra `A`, `star u * u = q` with `q * u = 0`, and
`a ∈ Set.Icc (0 : A) 1`. Then `p = halmosProjectionDilation q u a` satisfies:
1. `IsStarProjection p` and `IsStarProjection (q + u * star u)`;
2. `q * p * q = q * a * q` (corner compression) and `ProjLe p (q + u * star u)`;
3. `MurrayVonNeumannEquiv q p` (so `φ p = φ q` for every tracial state `φ`, independent of `a`). -/
theorem projectionDilation_comparison_bridge {q u a : A} (hq : IsStarProjection q)
    (hu : star u * u = q) (hqu : q * u = 0) (ha : a ∈ Set.Icc (0 : A) 1) :
    let p := halmosProjectionDilation q u a
    IsStarProjection p ∧
    IsStarProjection (q + u * star u) ∧
    q * p * q = q * a * q ∧
    StarProjection.ProjLe p (q + u * star u) ∧
    StarProjection.MurrayVonNeumannEquiv q p ∧
    (∀ {φ : WeakDual ℂ A}, IsTracialWeakDualState φ → φ p = φ q) := by
  intro p
  have hqq : q * q = q := hq.isIdempotentElem.eq
  have hqs : star q = q := hq.isSelfAdjoint.star_eq
  have huq_right : u * q = u := by
    have h0 : star (u * q - u) * (u * q - u) = 0 := by
      rw [star_sub, star_mul, hqs]
      calc (q * star u - star u) * (u * q - u)
        _ = q * (star u * u) * q - q * (star u * u) - (star u * u) * q + star u * u := by
            noncomm_ring
        _ = 0 := by rw [hu, hqq, hqq]; noncomm_ring
    exact sub_eq_zero.mp (star_mul_self_eq_zero.mp h0)
  have huq : star u * q = 0 := hq.isSelfAdjoint.star_mul_eq_zero_of_mul_eq_zero hqu
  have hq' : IsStarProjection (u * star u) := by
    refine ⟨?_, ?_⟩
    · rw [IsIdempotentElem]
      calc (u * star u) * (u * star u) = u * (star u * u) * star u := by noncomm_ring
        _ = u * star u := by rw [hu, huq_right]
    · rw [IsSelfAdjoint, star_mul, star_star]
  have hqq' : q * (u * star u) = 0 := by rw [← mul_assoc, hqu, zero_mul]
  have hq_sum : IsStarProjection (q + u * star u) := hq.add hq' hqq'
  let c : A := q * a * q
  have hc0 : 0 ≤ c := by simpa [c, hqs] using star_left_conjugate_nonneg ha.1 q
  have hcq_le : c ≤ q := by
    calc c = star q * a * q := by rw [hqs]
      _ ≤ star q * 1 * q := star_left_conjugate_le_conjugate ha.2 q
      _ = q := by rw [hqs, mul_one, hqq]
  have hc1 : c ≤ 1 := hcq_le.trans hq.le_one
  have hcq : c * q = c := by dsimp [c]; rw [mul_assoc, hqq]
  have hqc : q * c = c := hc0.isSelfAdjoint.mul_eq_right_of_mul_eq_left hq.isSelfAdjoint hcq
  have hcc : 0 ≤ c - c * c := sub_nonneg.mpr (CStarAlgebra.mul_self_le_of_nonneg_of_norm_le_one
    hc0 ((CStarAlgebra.norm_le_one_iff_of_nonneg c hc0).mpr hc1))
  let d : A := CFC.sqrt (c - c * c)
  have hd_sa : IsSelfAdjoint d := (CFC.sqrt_nonneg _).isSelfAdjoint
  have hdd : d * d = c - c * c := CFC.sqrt_mul_sqrt_self _ hcc
  have hcd : Commute c d := by
    dsimp [d]
    rw [CFC.sqrt_eq_cfc]
    have h : Commute (c - c * c) c :=
      (Commute.refl c).sub_left ((Commute.refl c).mul_left (Commute.refl c))
    exact (h.cfc_nnreal NNReal.sqrt).symm
  have hdq : d * q = d := by
    have hcc_le : c - c * c ≤ q := (sub_le_self c (by
      simpa [hc0.isSelfAdjoint.star_eq] using star_mul_self_nonneg c)).trans hcq_le
    exact mul_proj_eq_self_of_nonneg_le hq hcc hcc_le
  have hqd : q * d = d := hd_sa.mul_eq_right_of_mul_eq_left hq.isSelfAdjoint hdq
  have hp_proj : IsStarProjection p :=
    TauCeti.isStarProjection_projectionDilation hq hu hqu hc0.isSelfAdjoint hcq hd_sa hdq hcd hdd
  have hp_comp : q * p * q = c := by
    change q * TauCeti.projectionDilation q u c d * q = c
    rw [TauCeti.mul_projectionDilation_mul hq.isSelfAdjoint hqu, hqc, hcq]
  have hcu : c * u = 0 := by rw [← hcq, mul_assoc, hqu, mul_zero]
  have hdu : d * u = 0 := by rw [← hdq, mul_assoc, hqu, mul_zero]
  have hp_le : StarProjection.ProjLe p (q + u * star u) := by
    have huqc : u * (q - c) * q = u * (q - c) := by rw [mul_assoc, sub_mul, hqq, hcq]
    rw [StarProjection.projLe_iff]
    change TauCeti.projectionDilation q u c d * (q + u * star u) =
      TauCeti.projectionDilation q u c d
    rw [TauCeti.projectionDilation_def]
    calc (c + d * star u + u * d + u * (q - c) * star u) * (q + u * star u)
      _ = c * q + c * u * star u + d * (star u * q) + d * (star u * u) * star u +
          u * (d * q) + u * (d * u) * star u + u * (q - c) * (star u * q) +
          u * (q - c) * (star u * u) * star u := by noncomm_ring
      _ = c + d * star u + u * d + u * (q - c) * star u := by
          rw [hcq, hcu, huq, hu, hdq, hdu, huqc]; noncomm_ring
  -- Construct the explicit partial isometry `w = √c + u √(q - c)` witnessing `q ~ p`.
  have hqc_nn : 0 ≤ q - c := sub_nonneg.mpr hcq_le
  have hqc_le : q - c ≤ q := sub_le_self q hc0
  let s₁ : A := CFC.sqrt c
  let s₂ : A := CFC.sqrt (q - c)
  have hs₁_nn : 0 ≤ s₁ := CFC.sqrt_nonneg c
  have hs₂_nn : 0 ≤ s₂ := CFC.sqrt_nonneg (q - c)
  have hs₁_sa : IsSelfAdjoint s₁ := hs₁_nn.isSelfAdjoint
  have hs₂_sa : IsSelfAdjoint s₂ := hs₂_nn.isSelfAdjoint
  have hs₁_sq : s₁ * s₁ = c := CFC.sqrt_mul_sqrt_self c hc0
  have hs₂_sq : s₂ * s₂ = q - c := CFC.sqrt_mul_sqrt_self (q - c) hqc_nn
  have hs₁q : s₁ * q = s₁ := mul_proj_eq_self_of_nonneg_le hq hc0 hcq_le
  have hqs₁ : q * s₁ = s₁ := hs₁_sa.mul_eq_right_of_mul_eq_left hq.isSelfAdjoint hs₁q
  have hs₂q : s₂ * q = s₂ := mul_proj_eq_self_of_nonneg_le hq hqc_nn hqc_le
  have hqs₂ : q * s₂ = s₂ := hs₂_sa.mul_eq_right_of_mul_eq_left hq.isSelfAdjoint hs₂q
  have hcomm_c_qc : Commute c (q - c) := by
    rw [commute_iff_eq, mul_sub, sub_mul, hcq, hqc]
  have hcomm_s₁_s₂ : Commute s₁ s₂ := by
    dsimp [s₁, s₂]
    rw [CFC.sqrt_eq_cfc, CFC.sqrt_eq_cfc]
    exact (hcomm_c_qc.cfc_nnreal NNReal.sqrt).symm.cfc_nnreal NNReal.sqrt |>.symm
  have hs₁s₂_nn : 0 ≤ s₁ * s₂ := by
    let r₁ := CFC.sqrt s₁
    let r₂ := CFC.sqrt s₂
    have hr_comm : Commute r₁ r₂ := by
      dsimp [r₁, r₂]; rw [CFC.sqrt_eq_cfc, CFC.sqrt_eq_cfc]
      exact (hcomm_s₁_s₂.cfc_nnreal NNReal.sqrt).symm.cfc_nnreal NNReal.sqrt |>.symm
    have hr_sa : IsSelfAdjoint (r₁ * r₂) := by
      rw [IsSelfAdjoint, star_mul, (CFC.sqrt_nonneg s₁).isSelfAdjoint.star_eq,
        (CFC.sqrt_nonneg s₂).isSelfAdjoint.star_eq, hr_comm.eq]
    have hprod : star (r₁ * r₂) * (r₁ * r₂) = s₁ * s₂ := by
      rw [hr_sa.star_eq]
      calc (r₁ * r₂) * (r₁ * r₂) = r₁ * (r₂ * r₁) * r₂ := by noncomm_ring
        _ = (r₁ * r₁) * (r₂ * r₂) := by rw [hr_comm.symm.eq]; noncomm_ring
        _ = s₁ * s₂ := by rw [CFC.sqrt_mul_sqrt_self s₁ hs₁_nn, CFC.sqrt_mul_sqrt_self s₂ hs₂_nn]
    exact hprod ▸ star_mul_self_nonneg (r₁ * r₂)
  have hs₁s₂_eq_d : s₁ * s₂ = d := by
    refine (CFC.sqrt_unique ?_ hs₁s₂_nn).symm
    calc (s₁ * s₂) * (s₁ * s₂) = s₁ * (s₂ * s₁) * s₂ := by noncomm_ring
      _ = (s₁ * s₁) * (s₂ * s₂) := by rw [hcomm_s₁_s₂.symm.eq]; noncomm_ring
      _ = c - c * c := by rw [hs₁_sq, hs₂_sq, mul_sub, hcq]
  let w : A := s₁ + u * s₂
  have hs₁u : s₁ * u = 0 := by rw [← hs₁q, mul_assoc, hqu, mul_zero]
  have hus₁ : star u * s₁ = 0 := by rw [← hqs₁, ← mul_assoc, huq, zero_mul]
  have hequiv : StarProjection.MurrayVonNeumannEquiv q p := by
    rw [StarProjection.murrayVonNeumannEquiv_iff]
    refine ⟨w, ?_, ?_⟩
    · dsimp [w]
      rw [star_add, star_mul, hs₁_sa.star_eq, hs₂_sa.star_eq]
      calc (s₁ + s₂ * star u) * (s₁ + u * s₂)
        _ = s₁ * s₁ + s₁ * u * s₂ + s₂ * (star u * s₁) + s₂ * (star u * u) * s₂ := by noncomm_ring
        _ = q := by rw [hs₁_sq, hs₁u, hus₁, hu, hs₂q, hs₂_sq]; noncomm_ring
    · dsimp [w]
      rw [star_add, star_mul, hs₁_sa.star_eq, hs₂_sa.star_eq]
      change (s₁ + u * s₂) * (s₁ + s₂ * star u) = TauCeti.projectionDilation q u c d
      rw [TauCeti.projectionDilation_def]
      calc (s₁ + u * s₂) * (s₁ + s₂ * star u)
        _ = s₁ * s₁ + (s₁ * s₂) * star u + u * (s₂ * s₁) + u * (s₂ * s₂) * star u := by
            noncomm_ring
        _ = c + d * star u + u * d + u * (q - c) * star u := by
            rw [hs₁_sq, hcomm_s₁_s₂.symm.eq, hs₁s₂_eq_d, hs₂_sq]
  exact ⟨hp_proj, hq_sum, hp_comp, hp_le, hequiv,
    fun hφ ↦ (murrayVonNeumann_equiv_preserves_tracialState hφ hequiv).symm⟩

/-- **Von Neumann algebra closure of Halmos–Naimark projection dilations.** Inside any concrete
von Neumann algebra `M : VonNeumannAlgebra H`, if `q, u, a ∈ M` satisfy `IsStarProjection q`,
`star u * u = q`, `q * u = 0`, and `a ∈ Set.Icc 0 1`, then `halmosProjectionDilation q u a` belongs
to the generating projection set `{P : H →L[ℂ] H | P ∈ M ∧ IsStarProjection P}` of `M`. -/
theorem vonNeumannAlgebra_projectionDilation_mem_bridge {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (M : VonNeumannAlgebra H)
    {q u a : H →L[ℂ] H} (hqM : q ∈ M) (huM : u ∈ M) (haM : a ∈ M)
    (hq : IsStarProjection q) (hu : star u * u = q) (hqu : q * u = 0)
    (ha : a ∈ Set.Icc (0 : H →L[ℂ] H) 1) :
    halmosProjectionDilation q u a ∈ {P : H →L[ℂ] H | P ∈ M ∧ IsStarProjection P} := by
  refine ⟨?_, (projectionDilation_comparison_bridge hq hu hqu ha).1⟩
  let c : H →L[ℂ] H := q * a * q
  have hcM : c ∈ M := mul_mem (mul_mem hqM haM) hqM
  have hc0 : 0 ≤ c := by
    simpa [c, hq.isSelfAdjoint.star_eq] using star_left_conjugate_nonneg ha.1 q
  have hc1 : c ≤ 1 := by
    calc c = star q * a * q := by rw [hq.isSelfAdjoint.star_eq]
      _ ≤ star q * 1 * q := star_left_conjugate_le_conjugate ha.2 q
      _ = q := by rw [hq.isSelfAdjoint.star_eq, mul_one, hq.isIdempotentElem.eq]
      _ ≤ 1 := hq.le_one
  have hcc : 0 ≤ c - c * c := sub_nonneg.mpr (CStarAlgebra.mul_self_le_of_nonneg_of_norm_le_one
    hc0 ((CStarAlgebra.norm_le_one_iff_of_nonneg c hc0).mpr hc1))
  have hccM : c - c * c ∈ M := sub_mem hcM (mul_mem hcM hcM)
  have hsqrtM : CFC.sqrt (c - c * c) ∈ M := by
    rw [CFC.sqrt_eq_real_sqrt _ hcc, cfcₙ_eq_cfc]
    exact M.cfc_mem Real.sqrt hccM
  rw [halmosProjectionDilation_def, TauCeti.projectionDilation_def]
  exact add_mem (add_mem (add_mem hcM (mul_mem hsqrtM (star_mem huM))) (mul_mem huM hsqrtM))
    (mul_mem (mul_mem huM (sub_mem hqM hcM)) (star_mem huM))

end ProjectionDilationBridge

/-! ### 4. Tracial Dimension Functions, Finite Factors, and Basic-Construction Scaling -/

section FactorDimensionAndBasicConstruction

section TracialDimensionDefs

variable {M : Type*} [AddCommMonoid M] [PartialOrder M] [Module ℂ M]

/-- Canonical normalized `[0, 1]`-valued Murray–von Neumann dimension function
`D_τ(x) = ENNReal.ofReal (τ x).re` induced by a positive functional `τ : M →ₚ[ℂ] ℂ`. -/
noncomputable def tracialDimensionFn (τ : M →ₚ[ℂ] ℂ) (x : M) : ℝ≥0∞ :=
  ENNReal.ofReal (τ x).re

/-- Definitional unfolding of `tracialDimensionFn`. -/
theorem tracialDimensionFn_def (τ : M →ₚ[ℂ] ℂ) (x : M) :
    tracialDimensionFn τ x = ENNReal.ofReal (τ x).re := by rfl

/-- Scaled Murray–von Neumann dimension function `s * ENNReal.ofReal (τ x).re` (`s : ℝ≥0`),
used for integer-normalized Type $\mathrm{I}_n$ factors (`s = n`). -/
noncomputable def scaledTracialDimensionFn (s : ℝ≥0) (τ : M →ₚ[ℂ] ℂ) (x : M) : ℝ≥0∞ :=
  (s : ℝ≥0∞) * ENNReal.ofReal (τ x).re

/-- Definitional unfolding of `scaledTracialDimensionFn`. -/
theorem scaledTracialDimensionFn_def (s : ℝ≥0) (τ : M →ₚ[ℂ] ℂ) (x : M) :
    scaledTracialDimensionFn s τ x = (s : ℝ≥0∞) * ENNReal.ofReal (τ x).re := by rfl

/-- `tracialDimensionFn τ 0 = 0`. -/
@[simp]
theorem tracialDimensionFn_zero (τ : M →ₚ[ℂ] ℂ) : tracialDimensionFn τ 0 = 0 := by
  simp [tracialDimensionFn_def]

end TracialDimensionDefs

/-- For a tracial state `τ`, `tracialDimensionFn τ 1 = 1`. -/
theorem tracialDimensionFn_one {M : Type*} [Semiring M] [PartialOrder M] [Module ℂ M]
    {τ : M →ₚ[ℂ] ℂ} (hτ : τ.IsTracialState) :
    tracialDimensionFn τ 1 = 1 := by
  simp [tracialDimensionFn_def, hτ.map_one]

section CStarFactorDimension

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

private lemma trace_proj_nonneg_and_im_eq_zero (τ : A →ₚ[ℂ] ℂ) {p : A} (hp : IsStarProjection p) :
    0 ≤ (τ p).re ∧ (τ p).im = 0 := by
  have h := Complex.nonneg_iff.mp (τ.map_nonneg hp.nonneg)
  exact ⟨h.1, h.2.symm⟩

/-- Every faithful tracial state `τ` on a unital complex $C^*$-algebra `A` induces a genuine
Murray–von Neumann dimension function `tracialDimensionFn τ`. -/
theorem isDimensionFunction_tracialDimensionFn {τ : A →ₚ[ℂ] ℂ}
    (hτ : τ.IsTracialState) (hfaith : τ.IsFaithful) :
    StarProjection.IsDimensionFunction (tracialDimensionFn τ) := by
  rw [StarProjection.isDimensionFunction_iff]
  refine ⟨tracialDimensionFn_zero τ, fun p hp hp0 ↦ ?_, fun p q hp hq hpq ↦ ?_,
    fun p q _ _ heq ↦ ?_⟩
  · obtain ⟨hre, him⟩ := trace_proj_nonneg_and_im_eq_zero τ hp
    have hp_sq : star p * p = p := by rw [hp.isSelfAdjoint.star_eq, hp.isIdempotentElem.eq]
    have hne0 : τ p ≠ 0 := fun h0 ↦ hp0 (hfaith p (hp_sq.symm ▸ h0))
    have hre_pos : 0 < (τ p).re := lt_of_le_of_ne hre fun h0 ↦
      hne0 (Complex.ext (by simp [← h0]) (by simp [him]))
    exact ENNReal.ofReal_pos.mpr hre_pos
  · obtain ⟨hre_p, -⟩ := trace_proj_nonneg_and_im_eq_zero τ hp
    obtain ⟨hre_q, -⟩ := trace_proj_nonneg_and_im_eq_zero τ hq
    have _ := hpq
    rw [tracialDimensionFn_def, tracialDimensionFn_def, tracialDimensionFn_def,
      map_add, Complex.add_re, ENNReal.ofReal_add hre_p hre_q]
  · rw [tracialDimensionFn_def, tracialDimensionFn_def,
      murrayVonNeumann_equiv_preserves_tracialPositiveLinearMap hτ heq]

/-- Scaling `tracialDimensionFn τ` by any positive `s : ℝ≥0` (`0 < s`) preserves
`StarProjection.IsDimensionFunction`. -/
theorem isDimensionFunction_scaledTracialDimensionFn {s : ℝ≥0} (hs : 0 < s) {τ : A →ₚ[ℂ] ℂ}
    (hτ : τ.IsTracialState) (hfaith : τ.IsFaithful) :
    StarProjection.IsDimensionFunction (scaledTracialDimensionFn s τ) := by
  have hD := isDimensionFunction_tracialDimensionFn hτ hfaith
  rw [StarProjection.isDimensionFunction_iff]
  refine ⟨by simp [scaledTracialDimensionFn_def], fun p hp hp0 ↦ ?_, fun p q hp hq hpq ↦ ?_,
    fun p q hp hq heq ↦ ?_⟩
  · exact ENNReal.mul_pos (ENNReal.coe_ne_zero.mpr hs.ne') (hD.pos_of_ne_zero hp hp0).ne'
  · rw [scaledTracialDimensionFn_def, scaledTracialDimensionFn_def, scaledTracialDimensionFn_def,
      ← tracialDimensionFn_def, ← tracialDimensionFn_def, ← tracialDimensionFn_def,
      hD.map_add_of_mul_eq_zero hp hq hpq, mul_add]
  · rw [scaledTracialDimensionFn_def, scaledTracialDimensionFn_def, ← tracialDimensionFn_def,
      ← tracialDimensionFn_def, hD.congr_of_murrayVonNeumannEquiv hp hq heq]

/-- **Finite-factor dimension bridge from faithful tracial states.** Let `τ : A →ₚ[ℂ] ℂ` be a
faithful tracial state on a unital complex $C^*$-algebra `A`. Then:
1. `tracialDimensionFn τ` is a Murray–von Neumann dimension function with
   `dimensionRange A (tracialDimensionFn τ) ⊆ typeII1Range` and `IsProjectionFinite A`.
2. `IsTypeII1Factor A (tracialDimensionFn τ)` holds if and only if `IsProjectionCentral A`,
   `IsDiffuse A`, and every `t ∈ Set.Icc (0 : ℝ) 1` is realized as `(τ p).re` for some
   $*$-projection `p : A`. -/
theorem finiteFactor_dimensionFn_from_tracialState {τ : A →ₚ[ℂ] ℂ}
    (hτ : τ.IsTracialState) (hfaith : τ.IsFaithful) :
    StarProjection.IsDimensionFunction (tracialDimensionFn τ) ∧
    StarProjection.dimensionRange A (tracialDimensionFn τ) ⊆ StarProjection.typeII1Range ∧
    StarProjection.IsProjectionFinite A ∧
    (StarProjection.IsTypeII1Factor A (tracialDimensionFn τ) ↔
      StarProjection.IsProjectionCentral A ∧ StarProjection.IsDiffuse A ∧
        ∀ t ∈ Set.Icc (0 : ℝ) 1, ∃ p : A, IsStarProjection p ∧ (τ p).re = t) := by
  have hD := isDimensionFunction_tracialDimensionFn hτ hfaith
  have hsub : StarProjection.dimensionRange A (tracialDimensionFn τ) ⊆
      StarProjection.typeII1Range := by
    rintro _ ⟨p, hp, rfl⟩
    rw [StarProjection.mem_typeII1Range_iff, ← tracialDimensionFn_one hτ]
    exact hD.apply_le_apply_one hp
  have hfin : StarProjection.IsProjectionFinite A :=
    hD.isFiniteProjection_of_lt_top (.one A)
      (by rw [tracialDimensionFn_one hτ]; exact ENNReal.one_lt_top)
  refine ⟨hD, hsub, hfin, ?_⟩
  rw [StarProjection.isTypeII1Factor_iff]
  refine ⟨fun ⟨hcent, hdiff, _, hrng⟩ ↦ ⟨hcent, hdiff, fun t ht ↦ ?_⟩,
    fun ⟨hcent, hdiff, hsurj⟩ ↦ ⟨hcent, hdiff, hD, Set.Subset.antisymm hsub fun x hx ↦ ?_⟩⟩
  · have hmem : ENNReal.ofReal t ∈ StarProjection.dimensionRange A (tracialDimensionFn τ) := by
      rw [hrng, StarProjection.mem_typeII1Range_iff]
      exact ENNReal.ofReal_le_one.mpr ht.2
    obtain ⟨p, hp, hp_eq⟩ := StarProjection.mem_dimensionRange_iff.mp hmem
    obtain ⟨hre_p, -⟩ := trace_proj_nonneg_and_im_eq_zero τ hp
    refine ⟨p, hp, ?_⟩
    rw [tracialDimensionFn_def] at hp_eq
    exact (ENNReal.ofReal_eq_ofReal_iff hre_p ht.1).mp hp_eq
  · rw [StarProjection.mem_typeII1Range_iff] at hx
    have hx_top : x ≠ ⊤ := ne_of_lt (lt_of_le_of_lt hx ENNReal.one_lt_top)
    have ht_mem : x.toReal ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨ENNReal.toReal_nonneg, by simpa using ENNReal.toReal_mono ENNReal.one_ne_top hx⟩
    obtain ⟨p, hp, hp_re⟩ := hsurj x.toReal ht_mem
    exact ⟨p, hp, by rw [tracialDimensionFn_def, hp_re, ENNReal.ofReal_toReal hx_top]⟩

end CStarFactorDimension

section MatrixAndBasicConstruction

open scoped MatrixOrder

/-- **Unification of `Matrix.normalizedTrace` and `Matrix.traceDimension` (`Type I_n`).** For every
`n ≥ 1`, scaling `Matrix.normalizedTrace n` by `n` recovers `Matrix.traceDimension` identically on
`Matrix (Fin n) (Fin n) ℂ` and hence witnesses `IsTypeInFactor _ _ n`. -/
theorem scaledTracialDimensionFn_normalizedTrace_eq (n : ℕ) [NeZero n] :
    scaledTracialDimensionFn (n : ℝ≥0) (Matrix.normalizedTrace n) =
      Matrix.traceDimension (n := n) ∧
    StarProjection.IsTypeInFactor (Matrix (Fin n) (Fin n) ℂ)
      (scaledTracialDimensionFn (n : ℝ≥0) (Matrix.normalizedTrace n)) n := by
  have heq : scaledTracialDimensionFn (n : ℝ≥0) (Matrix.normalizedTrace n) =
      Matrix.traceDimension (n := n) := by
    ext X
    rw [scaledTracialDimensionFn_def, Matrix.traceDimension_def, Matrix.normalizedTrace_apply]
    have hre : (((n : ℂ)⁻¹ * X.trace)).re = (n : ℝ)⁻¹ * (X.trace).re := by
      rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv, Complex.re_ofReal_mul]
    rw [hre, ENNReal.ofReal_mul (by positivity)]
    have hn0 : (n : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
    have hn_inv : ENNReal.ofReal ((n : ℝ)⁻¹) = (n : ℝ≥0∞)⁻¹ := by
      rw [ENNReal.ofReal_inv_of_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))),
        ENNReal.ofReal_natCast]
    rw [hn_inv, ENNReal.coe_natCast, ← mul_assoc,
      ENNReal.mul_inv_cancel hn0 (ENNReal.natCast_ne_top n), one_mul]
  exact ⟨heq, heq.symm ▸ Matrix.isTypeInFactor_traceDimension n⟩

/-- **Jones basic-construction Markov-trace index bound and dimension scaling.** Let
`N.IsBasicConstruction M E e₁` inside an ordered complex unital $*$-algebra `M₁`, and let
`τ₁ : M₁ →ₚ[ℂ] ℂ` be a positive functional such that `M.IsMarkovTrace e₁ β τ₁.toLinearMap`. Then:
1. `τ₁.IsTracialState` holds and the Markov index parameter satisfies the Jones bound `1 ≤ β`;
2. `tracialDimensionFn τ₁ e₁ = ENNReal.ofReal (β⁻¹)`;
3. For every $*$-projection `p ∈ N`, `p * e₁` is a $*$-projection in `M₁` with scaled dimension
   `tracialDimensionFn τ₁ (p * e₁) = ENNReal.ofReal (β⁻¹) * tracialDimensionFn τ₁ p`. -/
theorem basicConstruction_markovTrace_dimension_bridge {M₁ : Type*} [Ring M₁]
    [StarRing M₁] [PartialOrder M₁] [StarOrderedRing M₁] [Algebra ℂ M₁] [StarModule ℂ M₁]
    {N M : StarSubalgebra ℂ M₁} {E : M →ₗ[ℂ] M}
    {e₁ : M₁} (hbc : N.IsBasicConstruction M E e₁) {β : ℝ} {τ₁ : M₁ →ₚ[ℂ] ℂ}
    (hmarkov : M.IsMarkovTrace e₁ β τ₁.toLinearMap) :
    τ₁.IsTracialState ∧
    1 ≤ β ∧
    tracialDimensionFn τ₁ e₁ = ENNReal.ofReal (β⁻¹) ∧
    ∀ {p : M₁}, p ∈ N → IsStarProjection p →
      IsStarProjection (p * e₁) ∧
        tracialDimensionFn τ₁ (p * e₁) = ENNReal.ofReal (β⁻¹) * tracialDimensionFn τ₁ p := by
  have htr : τ₁.IsTracialState := ⟨hmarkov.map_one, hmarkov.map_mul_comm⟩
  have he₁_val : τ₁ e₁ = (β : ℂ)⁻¹ := hmarkov.map_proj
  have he₁_re : (τ₁ e₁).re = β⁻¹ := by
    rw [he₁_val, ← Complex.ofReal_inv, Complex.ofReal_re]
  have he₁_le1 : τ₁ e₁ ≤ 1 := by
    rw [← htr.map_one]
    exact τ₁.monotone hbc.isStarProjection.le_one
  have hinv_le1 : β⁻¹ ≤ 1 := by
    have hre := (Complex.nonneg_iff.mp (sub_nonneg.mpr he₁_le1)).1
    rw [Complex.sub_re, Complex.one_re, he₁_re] at hre
    linarith
  have hβ_ge1 : 1 ≤ β := by
    have hpos : 0 < β := hmarkov.pos
    nlinarith [mul_inv_cancel₀ hpos.ne', mul_le_mul_of_nonneg_left hinv_le1 hpos.le]
  refine ⟨htr, hβ_ge1, by rw [tracialDimensionFn_def, he₁_re], fun {p} hpN hp ↦ ?_⟩
  have hcomm : Commute p e₁ := (hbc.commute_subalgebra hpN).symm
  have hpe₁_proj : IsStarProjection (p * e₁) := hp.mul hbc.isStarProjection hcomm
  refine ⟨hpe₁_proj, ?_⟩
  have hpe₁_val : τ₁ (p * e₁) = (β : ℂ)⁻¹ * τ₁ p := hmarkov.map_mul_proj (hbc.le hpN)
  have hpe₁_re : (τ₁ (p * e₁)).re = β⁻¹ * (τ₁ p).re := by
    rw [hpe₁_val, ← Complex.ofReal_inv, Complex.re_ofReal_mul]
  rw [tracialDimensionFn_def, tracialDimensionFn_def, hpe₁_re,
    ENNReal.ofReal_mul (inv_nonneg.mpr hmarkov.pos.le)]

end MatrixAndBasicConstruction

end FactorDimensionAndBasicConstruction

/-! ### 5. Concrete Operator and $M_2(\mathbb{C})$ Non-Vacuity Witness -/

section ConcreteMatrixWitness

open scoped MatrixOrder

/-- **Concrete $M_2(\mathbb{C})$ and $\mathcal{B}(\ell^2(\mathbb{N}))$ non-vacuity witness**
instantiating Murray–von Neumann tracial invariance on `Matrix.projE11 ~ Matrix.projE22`,
index-$2$ Markov-trace scaling on `Matrix.jonesProjectionFinTwo`, Type $\mathrm{I}_2$ scaled tracial
dimension equality, and Halmos–Naimark projection dilation for a half-rank contraction on
`lp (fun _ : ℕ ↦ ℂ) 2`. -/
theorem matrixTwo_projection_trace_factor_witness :
    let τ := Matrix.normalizedTrace 2
    let e₀ : lp (fun _ : ℕ ↦ ℂ) 2 := lp.single 2 0 1
    let e₁ : lp (fun _ : ℕ ↦ ℂ) 2 := lp.single 2 1 1
    let q := InnerProductSpace.rankOne ℂ e₀ e₀
    let u := InnerProductSpace.rankOne ℂ e₁ e₀
    let p := halmosProjectionDilation q u (((2 : ℂ)⁻¹) • q)
    τ Matrix.projE11 = τ Matrix.projE22 ∧
    scaledTracialDimensionFn 2 τ Matrix.projE11 = 1 ∧
    tracialDimensionFn τ Matrix.jonesProjectionFinTwo = ENNReal.ofReal (2⁻¹) ∧
    StarProjection.IsTypeInFactor (Matrix (Fin 2) (Fin 2) ℂ) (scaledTracialDimensionFn 2 τ) 2 ∧
    IsStarProjection p ∧
    q * p * q = ((2 : ℂ)⁻¹) • q ∧
    StarProjection.MurrayVonNeumannEquiv q p := by
  intro τ e₀ e₁ q u p
  have hτ : τ.IsTracialState := Matrix.isTracialState_normalizedTrace 2
  have heq12 : τ Matrix.projE11 = τ Matrix.projE22 :=
    murrayVonNeumann_equiv_preserves_tracialPositiveLinearMap hτ
      Matrix.murrayVonNeumannEquiv_projE11_projE22
  have hscale := scaledTracialDimensionFn_normalizedTrace_eq 2
  have hdim_e11 : scaledTracialDimensionFn 2 τ Matrix.projE11 = 1 := by
    change scaledTracialDimensionFn ((2 : ℕ) : ℝ≥0) (Matrix.normalizedTrace 2) Matrix.projE11 = 1
    rw [hscale.1, Matrix.traceDimension_projE11]
  have hbc_dim : tracialDimensionFn τ Matrix.jonesProjectionFinTwo = ENNReal.ofReal (2⁻¹) :=
    (basicConstruction_markovTrace_dimension_bridge
      Matrix.isBasicConstruction_bot_diagonalStarSubalgebra
      Matrix.isMarkovPullDown_diagonalPinching_and_isMarkovTrace_finTwo.2).2.2.1
  have hnorm0 : ‖e₀‖ = 1 := by simp [e₀]
  have hq : IsStarProjection q := InnerProductSpace.isStarProjection_rankOne_self hnorm0
  have he11 : ⟪e₁, e₁⟫_ℂ = 1 := by simp [e₁]
  have he01 : ⟪e₀, e₁⟫_ℂ = 0 := by simp [e₀, e₁, lp.inner_single_left]
  have hu : star u * u = q := ContinuousLinearMap.ext fun x ↦ ext_inner_left ℂ fun y ↦ by
    rw [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]
    simp only [u, q, InnerProductSpace.rankOne_apply, inner_smul_left, inner_smul_right,
      he11, mul_one, inner_conj_symm]
  have hqu : q * u = 0 := ContinuousLinearMap.ext fun x ↦ by
    rw [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, zero_apply]
    simp [q, u, InnerProductSpace.rankOne_apply, map_smul, he01]
  have ha_mem : (((2 : ℂ)⁻¹) • q) ∈ Set.Icc 0 1 := by
    let s : ℂ := (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)
    have hs2 : star s * s = (2 : ℂ)⁻¹ := by
      have h2 : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = (2 : ℝ)⁻¹ := by
        rw [← mul_inv, Real.mul_self_sqrt (by positivity)]
      dsimp [s]
      rw [Complex.conj_ofReal, ← Complex.ofReal_mul, h2, Complex.ofReal_inv,
        Complex.ofReal_ofNat]
    have hsq : star (s • q) * (s • q) = ((2 : ℂ)⁻¹) • q := by
      rw [star_smul, smul_mul_smul_comm, hs2, hq.isSelfAdjoint.star_eq, hq.isIdempotentElem.eq]
    have hnn : 0 ≤ ((2 : ℂ)⁻¹) • q := hsq ▸ star_mul_self_nonneg (s • q)
    have h12 : (1 : ℂ) - (2 : ℂ)⁻¹ = (2 : ℂ)⁻¹ := by norm_num
    have hsub : q - ((2 : ℂ)⁻¹) • q = ((2 : ℂ)⁻¹) • q := by
      calc q - ((2 : ℂ)⁻¹) • q = (1 : ℂ) • q - ((2 : ℂ)⁻¹) • q := by rw [one_smul]
        _ = ((1 : ℂ) - (2 : ℂ)⁻¹) • q := (sub_smul _ _ _).symm
        _ = ((2 : ℂ)⁻¹) • q := by rw [h12]
    exact ⟨hnn, (sub_nonneg.mp (hsub.symm ▸ hnn)).trans hq.le_one⟩
  have hdil := projectionDilation_comparison_bridge hq hu hqu ha_mem
  have hcomp_eq : q * (((2 : ℂ)⁻¹) • q) * q = ((2 : ℂ)⁻¹) • q := by
    rw [mul_smul_comm, smul_mul_assoc, hq.isIdempotentElem.eq, hq.isIdempotentElem.eq]
  exact ⟨heq12, hdim_e11, hbc_dim, hscale.2, hdil.1, hdil.2.2.1.trans hcomp_eq, hdil.2.2.2.2.1⟩

end ConcreteMatrixWitness

end Analysis.VonNeumannAlgebra.GNSInterop
