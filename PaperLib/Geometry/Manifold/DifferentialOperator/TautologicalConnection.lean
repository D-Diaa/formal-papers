module

public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Frame
public import TauCeti.Geometry.Manifold.VectorBundle.FirstJet.Connection

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import TauCeti.Geometry.Manifold.VectorField.Derivation

/-!
# Tautological Connections from First-Jet Splittings and Filtered Curvature Concentration

Given a vector bundle `V → M` and a linear splitting `u : V → J¹V` of the canonical first-jet
projection `J¹V → V`, the difference `j¹s - u(s)` lies in `ker(J¹V → V) ≅ Hom(TM, V)` and defines a
tautological covariant derivative `∇s = j¹s - u(s)` whose parallel sections `∇s = 0` are precisely
the sections satisfying `j¹s = u(s)`.

In a `C^2` local frame adapted to a filtration where the first `d_0` rows of the connection
one-form matrix have constant entries supported on commuting step-shift indices, Cartan's second
structure equation implies that the curvature two-form matrix vanishes identically on those
initial rows (curvature concentration).

## Main declarations

* `DifferentialOperator.IsSplitting`: predicate that `u : ∀ x, V x →L[𝕜] FirstJetBundle I F V x`
  splits `FirstJetBundle.value I F`.
* `DifferentialOperator.tautologicalCovariantDerivative`: the covariant derivative operator
  `∇s(x) = eₓ⁻¹ ∘ (j¹s(x) - u(s(x)))₂` associated to a splitting `u`.
* `DifferentialOperator.ofDeriv_tautologicalCovariantDerivative`: identity
  `ofDeriv (∇s(x)) = j¹s(x) - u(s(x))`.
* `DifferentialOperator.tautologicalCovariantDerivative_apply_eq_zero_iff`: equivalence
  `∇s(x) = 0 ↔ j¹s(x) = u(s(x))`.
* `DifferentialOperator.isCovariantDerivativeOn_tautologicalCovariantDerivative` and
  `DifferentialOperator.toCovariantDerivative`: verification of additivity and the Leibniz rule,
  packaging `∇` as a `_root_.CovariantDerivative I F V`.
* `DifferentialOperator.tautologicalCovariantDerivative_trivial`: explicit coordinate formula
  `∇s(x)(w) = Df(x)(w) - U(x)(f(x))(w)` on the trivial bundle over a model space.
* `DifferentialOperator.curvatureOperator_coeff_eq_zero_of_commuting_shift`: vanishing of a row
  of the curvature matrix in a `C^2` local frame when the row's connection coefficients are
  locally constant and concentrated on commuting shift indices.
-/

@[expose] public section

noncomputable section

open Bundle CovariantDerivative FiberBundle Set TauCeti VectorField
open scoped ContDiff Manifold Topology

namespace DifferentialOperator

open FirstJetBundle

section Splitting

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners 𝕜 E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  (F : Type*) [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module 𝕜 (V x)]
  [∀ x, TopologicalSpace (V x)] [∀ x, IsTopologicalAddGroup (V x)]
  [∀ x, ContinuousSMul 𝕜 (V x)] [FiberBundle F V] [VectorBundle 𝕜 F V]
  [ContMDiffVectorBundle 1 F V I]

/-- A fiberwise `𝕜`-linear splitting `u : V → J¹V` of the canonical projection
`FirstJetBundle.value : J¹V → V`. -/
def IsSplitting (u : ∀ x : M, V x →L[𝕜] FirstJetBundle I F V x) : Prop :=
  ∀ x : M, value I F x ∘L u x = ContinuousLinearMap.id 𝕜 (V x)

omit [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul 𝕜 (V x)] in
/-- Unfolding lemma for `DifferentialOperator.IsSplitting`. -/
theorem isSplitting_def (u : ∀ x : M, V x →L[𝕜] FirstJetBundle I F V x) :
    IsSplitting I F u ↔ ∀ x : M, value I F x ∘L u x = ContinuousLinearMap.id 𝕜 (V x) :=
  Iff.rfl

variable {I F}

omit [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul 𝕜 (V x)] in
/-- Given a splitting `u : V → J¹V`, `value I F x (u x v) = v`. -/
theorem IsSplitting.value_apply {u : ∀ x : M, V x →L[𝕜] FirstJetBundle I F V x}
    (hu : IsSplitting I F u) (x : M) (v : V x) :
    value I F x (u x v) = v :=
  congrArg (fun L : V x →L[𝕜] V x ↦ L v) (hu x)

/-- The tautological covariant derivative `∇s(x) ∈ Hom(TₓM, Vₓ)` induced by a first-jet splitting
`u : V → J¹V`, defined via the identification `ker(J¹V → V) ≅ Hom(TM, V)`. -/
def tautologicalCovariantDerivative (u : ∀ x : M, V x →L[𝕜] FirstJetBundle I F V x)
    (s : ∀ x : M, V x) (x : M) : TangentSpace I x →L[𝕜] V x :=
  ((trivializationAt F V x).symmL 𝕜 x).comp (jet I F s x - u x (s x)).2

omit [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul 𝕜 (V x)] in
/-- Evaluation of `tautologicalCovariantDerivative` on a tangent vector `w`. -/
@[simp]
theorem tautologicalCovariantDerivative_apply
    (u : ∀ x : M, V x →L[𝕜] FirstJetBundle I F V x)
    (s : ∀ x : M, V x) (x : M) (w : TangentSpace I x) :
    tautologicalCovariantDerivative u s x w =
      (trivializationAt F V x).symmL 𝕜 x ((jet I F s x - u x (s x)).2 w) :=
  rfl

/-- Under `ofDeriv : Hom(TₓM, Vₓ) → J¹Vₓ`, the tautological covariant derivative `∇s(x)` maps to
`j¹s(x) - u(s(x))`. -/
theorem ofDeriv_tautologicalCovariantDerivative
    {u : ∀ x : M, V x →L[𝕜] FirstJetBundle I F V x} (hu : IsSplitting I F u)
    (s : ∀ x : M, V x) (x : M) :
    ofDeriv I F x (tautologicalCovariantDerivative u s x) = jet I F s x - u x (s x) := by
  have hx := mem_baseSet_trivializationAt F V x
  have hval : value I F x (jet I F s x - u x (s x)) = 0 := by
    rw [map_sub, value_jet, hu.value_apply, sub_self]
  have hfst : (jet I F s x - u x (s x)).1 = 0 := (value_eq_zero_iff I F x _).mp hval
  refine Prod.ext ?_ (ContinuousLinearMap.ext fun v ↦ ?_)
  · rw [ofDeriv_apply]
    exact hfst.symm
  · simp only [ofDeriv_apply, tautologicalCovariantDerivative]
    exact Trivialization.continuousLinearMapAt_symmL _ hx ((jet I F s x - u x (s x)).2 v)

/-- A section `s` is parallel at `x` for the tautological covariant derivative if and only if its
first jet `j¹s(x)` lies in the image `u(s(x))` of the splitting. -/
theorem tautologicalCovariantDerivative_apply_eq_zero_iff
    {u : ∀ x : M, V x →L[𝕜] FirstJetBundle I F V x} (hu : IsSplitting I F u)
    (s : ∀ x : M, V x) (x : M) :
    tautologicalCovariantDerivative u s x = 0 ↔ jet I F s x = u x (s x) := by
  constructor
  · intro h0
    have h1 := congrArg (ofDeriv I F x) h0
    rw [ofDeriv_tautologicalCovariantDerivative hu, map_zero, sub_eq_zero] at h1
    exact h1
  · intro heq
    apply ofDeriv_injective I F x
    rw [ofDeriv_tautologicalCovariantDerivative hu, heq, sub_self, map_zero]

/-- The tautological covariant derivative satisfies additivity and the Leibniz rule on all
differentiable sections, hence is a global covariant derivative. -/
theorem isCovariantDerivativeOn_tautologicalCovariantDerivative
    (u : ∀ x : M, V x →L[𝕜] FirstJetBundle I F V x) :
    IsCovariantDerivativeOn F (tautologicalCovariantDerivative u) Set.univ := by
  refine ⟨?_, ?_⟩
  · intro σ σ' x hσ hσ' _
    have hx := mem_baseSet_self (H := H) F V x
    have hx' := mem_extChartAt_source_of_mem_baseSet I hx
    have hdiff1 := differentiableWithinAt_localRep I F hσ hx
    have hdiff2 := differentiableWithinAt_localRep I F hσ' hx
    have hrep : localRep I F (σ + σ') x =ᶠ[𝓝[range I] (extChartAt I x x)]
        localRep I F σ x + localRep I F σ' x := by
      filter_upwards [eventually_extChartAt_symm_mem_baseSet I hx (mem_chart_source H x)] with z hz
      have hz' : (extChartAt I x).symm z ∈ (trivializationAt F V x).baseSet :=
        ((mem_baseSet_iff (H := H) (F := F) (V := V)).mp hz).1
      rw [localRep_apply, Pi.add_apply, Pi.add_apply, localRep_apply, localRep_apply]
      exact ((trivializationAt F V x).linear 𝕜 hz').map_add _ _
    have hj2 : (jet I F (σ + σ') x).2 = (jet I F σ x).2 + (jet I F σ' x).2 := by
      simp only [jet_snd]
      rw [hrep.fderivWithin_eq]
      · exact fderivWithin_add
          (I.uniqueDiffOn _ (extChartAt_target_subset_range x ((extChartAt I x).map_source hx')))
          hdiff1 hdiff2
      · exact hrep.eq_of_nhdsWithin (mem_range_self _)
    ext w
    rw [add_apply, tautologicalCovariantDerivative_apply,
      tautologicalCovariantDerivative_apply, tautologicalCovariantDerivative_apply]
    let w' : E := w
    have hsub1 : ((jet I F (σ + σ') x - u x ((σ + σ') x)).2) w' =
        (jet I F (σ + σ') x).2 w' - (u x ((σ + σ') x)).2 w' := rfl
    have hsub2 : ((jet I F σ x - u x (σ x)).2) w' = (jet I F σ x).2 w' - (u x (σ x)).2 w' := rfl
    have hsub3 : ((jet I F σ' x - u x (σ' x)).2) w' =
        (jet I F σ' x).2 w' - (u x (σ' x)).2 w' := rfl
    have hu_add : (u x ((σ + σ') x)).2 w' = (u x (σ x)).2 w' + (u x (σ' x)).2 w' := by
      change (u x (σ x + σ' x)).2 w' = (u x (σ x)).2 w' + (u x (σ' x)).2 w'
      rw [map_add]
      rfl
    have hsymm_add : ∀ a b c d : F,
        (trivializationAt F V x).symmL 𝕜 x ((a + b) - (c + d)) =
          (trivializationAt F V x).symmL 𝕜 x (a - c) +
            (trivializationAt F V x).symmL 𝕜 x (b - d) := by
      intro a b c d
      rw [add_sub_add_comm, map_add]
    change (trivializationAt F V x).symmL 𝕜 x ((jet I F (σ + σ') x - u x ((σ + σ') x)).2 w') =
      (trivializationAt F V x).symmL 𝕜 x ((jet I F σ x - u x (σ x)).2 w') +
        (trivializationAt F V x).symmL 𝕜 x ((jet I F σ' x - u x (σ' x)).2 w')
    rw [hsub1, hsub2, hsub3, hj2, hu_add, add_apply, hsymm_add]
  · intro σ g x hσ hg _
    have hx := mem_baseSet_self (H := H) F V x
    have hx' := mem_extChartAt_source_of_mem_baseSet I hx
    have hdiffσ := differentiableWithinAt_localRep I F hσ hx
    have hg_chart : DifferentiableWithinAt 𝕜 (g ∘ (extChartAt I x).symm) (range I)
        (extChartAt I x x) := by
      have hg_at : MDifferentiableAt I 𝓘(𝕜, 𝕜) g ((extChartAt I x).symm (extChartAt I x x)) := by
        rwa [(extChartAt I x).left_inv hx']
      exact mdifferentiableWithinAt_iff_differentiableWithinAt.mp
        (hg_at.comp_mdifferentiableWithinAt _
          (mdifferentiableWithinAt_extChartAt_symm ((extChartAt I x).map_source hx')))
    have hrep : localRep I F (g • σ) x =ᶠ[𝓝[range I] (extChartAt I x x)]
        fun z ↦ (g ∘ (extChartAt I x).symm) z • localRep I F σ x z := by
      filter_upwards [eventually_extChartAt_symm_mem_baseSet I hx (mem_chart_source H x)] with z hz
      have hz' : (extChartAt I x).symm z ∈ (trivializationAt F V x).baseSet :=
        ((mem_baseSet_iff (H := H) (F := F) (V := V)).mp hz).1
      rw [localRep_apply, localRep_apply]
      exact ((trivializationAt F V x).linear 𝕜 hz').map_smul _ _
    have hj2 : (jet I F (g • σ) x).2 =
        (fderivWithin 𝕜 (g ∘ (extChartAt I x).symm) (range I) (extChartAt I x x)).smulRight
          (localRep I F σ x (extChartAt I x x)) + g x • (jet I F σ x).2 := by
      simp only [jet_snd]
      rw [hrep.fderivWithin_eq]
      · exact (fderivWithin_smul
          (I.uniqueDiffOn _ (extChartAt_target_subset_range x ((extChartAt I x).map_source hx')))
          hg_chart hdiffσ).trans (by
          simp [Function.comp_apply, add_comm])
      · exact hrep.eq_of_nhdsWithin (mem_range_self _)
    ext w
    have hrep0 :
        (trivializationAt F V x).symmL 𝕜 x (localRep I F σ x (extChartAt I x x)) = σ x := by
      rw [localRep_extChartAt I F σ (mem_chart_source H x),
        Trivialization.symmL_apply _ (mem_baseSet_trivializationAt F V x),
        Trivialization.symm_apply_apply_mk _ (mem_baseSet_trivializationAt F V x)]
    have hmf :
        fderivWithin 𝕜 (g ∘ (extChartAt I x).symm) (range I) (extChartAt I x x) w =
          mfderiv I 𝓘(𝕜, 𝕜) g x w := by
      simp [mfderiv, hg]
      rfl
    rw [add_apply, smul_apply,
      tautologicalCovariantDerivative_apply, tautologicalCovariantDerivative_apply]
    let w' : E := w
    have hsub1 : ((jet I F (g • σ) x - u x ((g • σ) x)).2) w' =
        (jet I F (g • σ) x).2 w' - (u x ((g • σ) x)).2 w' := rfl
    have hsub2 : ((jet I F σ x - u x (σ x)).2) w' = (jet I F σ x).2 w' - (u x (σ x)).2 w' := rfl
    have hu_smul : (u x ((g • σ) x)).2 w' = g x • (u x (σ x)).2 w' := by
      change (u x (g x • σ x)).2 w' = g x • (u x (σ x)).2 w'
      rw [map_smul]
      rfl
    have hsymm_lin : ∀ a b c : F,
        (trivializationAt F V x).symmL 𝕜 x (a + g x • b - g x • c) =
          g x • (trivializationAt F V x).symmL 𝕜 x (b - c) +
            (trivializationAt F V x).symmL 𝕜 x a := by
      intro a b c
      rw [add_sub_assoc, map_add, ← smul_sub, map_smul, add_comm]
    change (trivializationAt F V x).symmL 𝕜 x ((jet I F (g • σ) x - u x ((g • σ) x)).2 w') =
      g x • (trivializationAt F V x).symmL 𝕜 x ((jet I F σ x - u x (σ x)).2 w') +
        ((d% g x).smulRight (σ x)) w'
    rw [hsub1, hsub2, hj2, hu_smul, add_apply,
      smul_apply, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.smulRight_apply, hsymm_lin, map_smul, hrep0, hmf]
    rfl

/-- Package the tautological covariant derivative of a fiberwise linear section `u` of
`Hom(V, J¹V)` as a global `_root_.CovariantDerivative I F V`. -/
def toCovariantDerivative (u : ∀ x : M, V x →L[𝕜] FirstJetBundle I F V x) :
    _root_.CovariantDerivative I F V where
  toFun := tautologicalCovariantDerivative u
  isCovariantDerivativeOnUniv := isCovariantDerivativeOn_tautologicalCovariantDerivative u

/-- Underlying operator of `DifferentialOperator.toCovariantDerivative`. -/
@[simp]
theorem toCovariantDerivative_toFun (u : ∀ x : M, V x →L[𝕜] FirstJetBundle I F V x) :
    (toCovariantDerivative u).toFun = tautologicalCovariantDerivative u :=
  rfl

/-- Application of `DifferentialOperator.toCovariantDerivative` to a section `s`. -/
@[simp]
theorem toCovariantDerivative_apply (u : ∀ x : M, V x →L[𝕜] FirstJetBundle I F V x)
    (s : ∀ x : M, V x) (x : M) :
    toCovariantDerivative u s x = tautologicalCovariantDerivative u s x :=
  rfl

/-- On the trivial bundle `Bundle.Trivial E F` over a model space `E`, a splitting
`u x v = (v, U x v)` produces the coordinate covariant derivative
`∇s(x)(w) = Df(x)(w) - U(x)(f(x))(w)`. -/
theorem tautologicalCovariantDerivative_trivial
    (U : E → F →L[𝕜] (E →L[𝕜] F))
    (s : ∀ x : E, Bundle.Trivial E F x) (x w : E) :
    tautologicalCovariantDerivative
        (I := 𝓘(𝕜, E)) (F := F) (V := Bundle.Trivial E F)
        (fun y ↦
          (ContinuousLinearMap.id 𝕜 F).prod (U y) :
            ∀ y : E, Bundle.Trivial E F y →L[𝕜]
              FirstJetBundle 𝓘(𝕜, E) F (Bundle.Trivial E F) y)
        s x w =
      fderiv 𝕜 s x w - U x (s x) w := by
  let u : ∀ y : E, Bundle.Trivial E F y →L[𝕜]
      FirstJetBundle 𝓘(𝕜, E) F (Bundle.Trivial E F) y :=
    fun y ↦ (ContinuousLinearMap.id 𝕜 F).prod (U y)
  change ((trivializationAt F (Bundle.Trivial E F) x).symmL 𝕜 x)
      ((jet 𝓘(𝕜, E) F s x - u x (s x)).2 w) =
    fderiv 𝕜 s x w - U x (s x) w
  have hsub : ((jet 𝓘(𝕜, E) F s x - u x (s x)).2) w =
      (jet 𝓘(𝕜, E) F s x).2 w - (u x (s x)).2 w := rfl
  rw [hsub, jet_trivial_snd]
  simp [u]
  rfl

end Splitting

/-! ### Curvature concentration in a filtered local frame -/

section Concentration

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] [FiniteDimensional 𝕜 F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module 𝕜 (V x)]
  [∀ x, TopologicalSpace (V x)] [∀ x, IsTopologicalAddGroup (V x)]
  [∀ x, ContinuousSMul 𝕜 (V x)] [FiberBundle F V] [VectorBundle 𝕜 F V]
  [ContMDiffVectorBundle 2 F V I]

omit [FiniteDimensional 𝕜 F] in
/-- **Curvature concentration along a row**: in a `C^2` local frame `s` on an open set `u` with a
`C^1` connection `cov`, if along two commuting `C^1` vector fields `X, Y` (`[X, Y] = 0` at `x`),
the `l`-th row of the connection one-form matrix is locally constant near `x` and supported on two
indices `m_X, m_Y` whose columns in turn satisfy `A_{m_X, m}(Y)(x) = A_{m_Y, m}(X)(x)`, then the
`l`-th row of the curvature matrix `R(X, Y)` vanishes identically at `x`. -/
theorem curvatureOperator_coeff_eq_zero_of_commuting_shift
    {ι : Type*} [Finite ι] [DecidableEq ι] {s : ι → Π x, V x} {u : Set M}
    (hs : IsLocalFrameOn I F 2 s u) (hu : IsOpen u)
    (cov : _root_.CovariantDerivative I F V)
    [ContMDiffCovariantDerivativeOn F 1 cov.toFun u]
    {X Y : Π x : M, TangentSpace I x} {x : M} (hx : x ∈ u)
    (hX : CMDiff[u] 1 (T% X)) (hY : CMDiff[u] 1 (T% Y))
    (hcomm : mlieBracket I X Y x = 0)
    (l m_X m_Y : ι) (c_X c_Y : 𝕜)
    (hconstX : ∀ j : ι, ∀ᶠ y in 𝓝 x,
      hs.coeff l y (cov (s j) y (X y)) = hs.coeff l x (cov (s j) x (X x)))
    (hconstY : ∀ j : ι, ∀ᶠ y in 𝓝 x,
      hs.coeff l y (cov (s j) y (Y y)) = hs.coeff l x (cov (s j) x (Y x)))
    (hsuppX : ∀ j : ι, hs.coeff l x (cov (s j) x (X x)) = if j = m_X then c_X else 0)
    (hsuppY : ∀ j : ι, hs.coeff l x (cov (s j) x (Y x)) = if j = m_Y then c_Y else 0)
    (hsym : ∀ j : ι,
      c_X * hs.coeff m_X x (cov (s j) x (Y x)) = c_Y * hs.coeff m_Y x (cov (s j) x (X x)))
    (j : ι) :
    hs.coeff l x (cov.curvatureOperator X Y (s j) x) = 0 := by
  let : Fintype ι := Fintype.ofFinite ι
  rw [hs.coeff_curvatureOperator le_rfl hu cov hx hX hY j l]
  have hderivY : mvfderiv I (fun y ↦ hs.coeff l y (cov (s j) y (Y y))) x = 0 := by
    simp [mvfderiv, Filter.EventuallyEq.mfderiv_eq (I := I) (I' := 𝓘(𝕜, 𝕜)) (hconstY j)]
  have hderivX : mvfderiv I (fun y ↦ hs.coeff l y (cov (s j) y (X y))) x = 0 := by
    simp [mvfderiv, Filter.EventuallyEq.mfderiv_eq (I := I) (I' := 𝓘(𝕜, 𝕜)) (hconstX j)]
  rw [hderivY, hderivX, zero_apply, zero_apply, hcomm, map_zero, map_zero, sub_zero, sub_zero,
    zero_add]
  simp_rw [hsuppY, hsuppX]
  simp only [mul_ite, mul_zero, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ,
    ↓reduceIte]
  rw [mul_comm _ c_X, mul_comm _ c_Y, hsym j, sub_self]

end Concentration

end DifferentialOperator

end
