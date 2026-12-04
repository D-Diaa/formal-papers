module

public import PaperLib.Dynamics.Monotone.ConeOrder
public import PaperLib.Dynamics.Monotone.LimitSet
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Restrict

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Tangent Linearizations, Kamke Positivity, and Equilibrium Regularity

Standard Lean axioms analytic infrastructure for smooth finite-dimensional cone-monotone semiflows:
restriction of Fréchet derivatives to an invariant tangent subspace `V`, strongly
`(K, V)`-positive linearized semigroups $\exp(t L_{F, V}(x))$, Hirsch–Smith equilibrium
regularity predicates, automatic tangent invariance of `fderiv` on convex domains with nonempty
affine relative interior, the Kamke–Perron–Frobenius shift-power criterion for strong linearized
cone positivity, the standard Lean axioms unique-stationary-point generic-convergence base case, and
the
planar rotation counterexample on the unit disk demonstrating sharpness of $\mathrm{ri}_V(K) \ne
\emptyset$ and strong cone monotonicity.

## Main declarations

- `Dynamics.tangentLinearization`, `Dynamics.HasStronglyPositiveLinearizationAt`,
  `Dynamics.IsIsolatedStationaryPointOn`, `Dynamics.IsConeExtremalOn`,
  `Dynamics.HirschSmithEquilibriumRegularity`:
  smooth linearization and equilibrium-regularity interfaces on `(D, V, K)`.
- `Dynamics.fderiv_mem_submodule_of_mapsTo_convex`,
  `Dynamics.hasStronglyPositiveLinearizationAt_of_shift_pow`:
  tangent subspace invariance of `fderiv` on convex sets and the Kamke shift-power criterion for
  `HasStronglyPositiveLinearizationAt`.
- `Dynamics.closure_interior_convergentSubtype_of_unique_stationaryPoint`:
  unconditional standard Lean axioms open-and-dense convergence when a bounded cone interval has a
  unique
  stationary point.
- `Dynamics.unitDisk2`, `Dynamics.planarRotationVectorField`,
  `Dynamics.planarDiskRotationSemiflow`, `Dynamics.planarDiskRotationSemiflow_sharpness`:
  smooth rotation semiflow on the compact convex Euclidean unit disk witnessing failure of generic
  convergence when the cone has empty relative interior.
-/

public section

open Filter Set Topology
open scoped Pointwise ENNReal NNReal
open Dynamics.Semigroup

namespace Dynamics

section TopologicalIsolation

variable {X : Type*} [TopologicalSpace X]

/-- A stationary point `e ∈ D` of `S` is isolated among stationary points of `S` in `D` if an
ambient open neighborhood `U` of `e` contains no other stationary point of `S` in `D`. -/
def IsIsolatedStationaryPointOn (S : ℝ → X → X) (D : Set X) (e : X) : Prop :=
  ∃ U : Set X, IsOpen U ∧ e ∈ U ∧ ∀ e' ∈ U ∩ D, IsStationaryPoint S e' → e' = e

@[simp, grind =]
theorem isIsolatedStationaryPointOn_iff {S : ℝ → X → X} {D : Set X} {e : X} :
    IsIsolatedStationaryPointOn S D e ↔
      ∃ U : Set X, IsOpen U ∧ e ∈ U ∧ ∀ e' ∈ U ∩ D, IsStationaryPoint S e' → e' = e :=
  Iff.rfl

end TopologicalIsolation

section ConeExtremal

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- A point `e ∈ D` is cone-extremal in `D` relative to `K` if it is either the cone minimum or
the cone maximum of `D`. -/
def IsConeExtremalOn (K : PointedCone ℝ E) (D : Set E) (e : E) : Prop :=
  (∀ z ∈ D, z - e ∈ K) ∨ (∀ z ∈ D, e - z ∈ K)

@[simp, grind =]
theorem isConeExtremalOn_iff {K : PointedCone ℝ E} {D : Set E} {e : E} :
    IsConeExtremalOn K D e ↔ (∀ z ∈ D, z - e ∈ K) ∨ (∀ z ∈ D, e - z ∈ K) :=
  Iff.rfl

end ConeExtremal

section LinearizationPredicates

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Restriction of the ambient Fréchet derivative `fderiv ℝ F x : E →L[ℝ] E` to an invariant
subspace `V : Submodule ℝ E`. -/
@[expose] noncomputable def tangentLinearization (V : Submodule ℝ E) (F : E → E) (x : E)
    (hFV : ∀ v ∈ V, fderiv ℝ F x v ∈ V) : ↥V →L[ℝ] ↥V :=
  (fderiv ℝ F x).restrict hFV

@[simp, grind =]
theorem coe_tangentLinearization_apply (V : Submodule ℝ E) (F : E → E) (x : E)
    (hFV : ∀ v ∈ V, fderiv ℝ F x v ∈ V) (v : ↥V) :
    (tangentLinearization V F x hFV v : E) = fderiv ℝ F x v :=
  rfl

/-- `F` has **strongly `(K, V)`-positive linearization** at `x` if `F` is Fréchet differentiable
at `x`, `fderiv ℝ F x` preserves `V`, and the linearized semigroup `exp (t • L_{F, V}(x))` maps
every nonzero vector of `K ∩ V` into `relConeInterior K V` for every `t > 0`. -/
def HasStronglyPositiveLinearizationAt (K : PointedCone ℝ E)
    (V : Submodule ℝ E) (F : E → E) (x : E) : Prop :=
  DifferentiableAt ℝ F x ∧ ∃ hFV : ∀ v ∈ V, fderiv ℝ F x v ∈ V,
    ∀ ⦃t : ℝ⦄, 0 < t → ∀ v : ↥V, (v : E) ∈ K → v ≠ 0 →
      ((NormedSpace.exp (t • tangentLinearization V F x hFV) v : ↥V) : E) ∈ relConeInterior K V

@[simp, grind =]
theorem hasStronglyPositiveLinearizationAt_iff {K : PointedCone ℝ E}
    {V : Submodule ℝ E} {F : E → E} {x : E} :
    HasStronglyPositiveLinearizationAt K V F x ↔
      DifferentiableAt ℝ F x ∧ ∃ hFV : ∀ v ∈ V, fderiv ℝ F x v ∈ V,
        ∀ ⦃t : ℝ⦄, 0 < t → ∀ v : ↥V, (v : E) ∈ K → v ≠ 0 →
          ((NormedSpace.exp (t • tangentLinearization V F x hFV) v : ↥V) : E) ∈
            relConeInterior K V :=
  Iff.rfl

/-- **Hirsch–Smith equilibrium regularity** on `(D, V, K)`: every stationary point `e ∈ D` of `S`
is either isolated among stationary points in `D`, cone-extremal in `D`, or lies in
`relInteriorAffine V D` with strongly `(K, V)`-positive linearization of `F`. -/
def HirschSmithEquilibriumRegularity (K : PointedCone ℝ E)
    (V : Submodule ℝ E) (S : ℝ → E → E) (F : E → E) (D : Set E) : Prop :=
  ∀ e ∈ D, IsStationaryPoint S e →
    IsIsolatedStationaryPointOn S D e ∨ IsConeExtremalOn K D e ∨
      (e ∈ relInteriorAffine V D ∧ HasStronglyPositiveLinearizationAt K V F e)

@[simp, grind =]
theorem hirschSmithEquilibriumRegularity_iff {K : PointedCone ℝ E}
    {V : Submodule ℝ E} {S : ℝ → E → E} {F : E → E} {D : Set E} :
    HirschSmithEquilibriumRegularity K V S F D ↔
      ∀ e ∈ D, IsStationaryPoint S e →
        IsIsolatedStationaryPointOn S D e ∨ IsConeExtremalOn K D e ∨
          (e ∈ relInteriorAffine V D ∧ HasStronglyPositiveLinearizationAt K V F e) :=
  Iff.rfl

end LinearizationPredicates

section KamkeAndTangentInvariance

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Tangent subspace invariance of `fderiv`**: if `F` is $C^1$ on an open neighborhood `Ω` of a
convex set `D` with nonempty affine relative interior `(relInteriorAffine V D).Nonempty`, and `F`
maps `D` into `V`, then `fderiv ℝ F x` preserves `V` at every `x ∈ D` (including boundary points).
-/
theorem fderiv_mem_submodule_of_mapsTo_convex {V : Submodule ℝ E} {D Ω : Set E}
    (hΩ : IsOpen Ω) (hDΩ : D ⊆ Ω) (hD_conv : Convex ℝ D)
    (hri : (relInteriorAffine V D).Nonempty) {F : E → E}
    (hF : ContDiffOn ℝ 1 F Ω) (hFV_map : ∀ x ∈ D, F x ∈ V) :
    ∀ x ∈ D, ∀ v ∈ V, fderiv ℝ F x v ∈ V := by
  have hV_cl : IsClosed (V : Set E) := Submodule.isClosed_of_finiteDimensional V
  have hF_split := (contDiffOn_succ_iff_fderiv_of_isOpen (n := 0) hΩ).mp (by simpa using hF)
  have hdiffOn : DifferentiableOn ℝ F Ω := hF_split.1
  have hcont_fderiv : ContinuousOn (fderiv ℝ F) Ω := contDiffOn_zero.mp hF_split.2.2
  have h_int : ∀ y ∈ relInteriorAffine V D, ∀ v ∈ V, fderiv ℝ F y v ∈ V := by
    intro y hy v hv
    rcases mem_relInteriorAffine_iff.mp hy with ⟨hyD, U, hU, hyU, hUV⟩
    have hd : DifferentiableAt ℝ F y := hdiffOn.differentiableAt (hΩ.mem_nhds (hDΩ hyD))
    let γ : ℝ → E := fun h ↦ y + h • v
    have hγ0 : γ 0 = y := by simp [γ]
    have hγ_deriv : HasDerivAt γ v 0 := by
      simpa [γ, one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add y
    have hd_γ0 : HasFDerivAt F (fderiv ℝ F y) (γ 0) := hγ0.symm ▸ hd.hasFDerivAt
    have hcomp : HasDerivAt (fun h : ℝ ↦ F (y + h • v)) (fderiv ℝ F y v) 0 := by
      simpa [γ, Function.comp_def] using hd_γ0.comp_hasDerivAt 0 hγ_deriv
    have hslope : Tendsto (fun h : ℝ ↦ h⁻¹ • (F (y + h • v) - F y))
        (nhdsWithin 0 (Ioi 0)) (nhds (fderiv ℝ F y v)) := by
      have h0 : Tendsto (fun h : ℝ ↦ h⁻¹ • (F (0 + h • v + y) - F y))
          (nhdsWithin 0 ({0}ᶜ)) (nhds (fderiv ℝ F y v)) := by
        simpa [add_comm, add_left_comm] using (hasDerivAt_iff_tendsto_slope_zero.mp hcomp)
      have hsub : Ioi (0 : ℝ) ⊆ {0}ᶜ := fun h (hh : 0 < h) ↦ hh.ne'
      refine (h0.mono_left (nhdsWithin_mono 0 hsub)).congr fun h ↦ ?_
      simp [add_comm]
    have hγ_cont : Continuous γ := continuous_const.add (continuous_id.smul continuous_const)
    have hevU : ∀ᶠ h : ℝ in nhdsWithin 0 (Ioi 0), y + h • v ∈ U :=
      (hγ_cont.continuousAt.eventually (hU.mem_nhds (by simpa [γ] using hyU))).filter_mono
        nhdsWithin_le_nhds
    have hevV : ∀ᶠ h : ℝ in nhdsWithin 0 (Ioi 0), h⁻¹ • (F (y + h • v) - F y) ∈ V := by
      refine hevU.mono fun h hhU ↦ ?_
      have hyhv_D : y + h • v ∈ D := hUV (y + h • v) hhU (by simpa using V.smul_mem h hv)
      exact V.smul_mem h⁻¹ (V.sub_mem (hFV_map _ hyhv_D) (hFV_map _ hyD))
    have : NeBot (nhdsWithin (0 : ℝ) (Ioi 0)) := nhdsWithin_Ioi_neBot le_rfl
    exact hV_cl.mem_of_tendsto hslope hevV
  rcases hri with ⟨x₀, hx₀⟩
  rcases mem_relInteriorAffine_iff.mp hx₀ with ⟨hx₀D, U₀, hU₀, hx₀U₀, hU₀V⟩
  intro x hxD v hv
  let θSeq : ℕ → ℝ := fun n ↦ ((n : ℝ) + 2)⁻¹
  let xSeq : ℕ → E := fun n ↦ (1 - θSeq n) • x + θSeq n • x₀
  have hθ_pos : ∀ n : ℕ, 0 < θSeq n := fun n ↦ inv_pos.mpr (by positivity)
  have hθ_lt : ∀ n : ℕ, θSeq n < 1 := fun n ↦ inv_lt_one_of_one_lt₀ (by linarith)
  have hxSeq_ri : ∀ n : ℕ, xSeq n ∈ relInteriorAffine V D := by
    intro n
    have hxD_n : xSeq n ∈ D :=
      hD_conv hxD hx₀D (sub_nonneg.mpr (hθ_lt n).le) (hθ_pos n).le (sub_add_cancel 1 (θSeq n))
    let φ : E → E := fun z ↦ x₀ + (θSeq n)⁻¹ • (z - xSeq n)
    have hφ_cont : Continuous φ :=
      continuous_const.add (continuous_const.smul (continuous_id.sub continuous_const))
    refine mem_relInteriorAffine_iff.mpr ⟨hxD_n, φ ⁻¹' U₀, hφ_cont.isOpen_preimage _ hU₀, ?_, ?_⟩
    · simp [φ, hx₀U₀]
    · intro z hzU hzV
      have hφzD : φ z ∈ D := hU₀V (φ z) hzU (by simpa [φ] using V.smul_mem (θSeq n)⁻¹ hzV)
      have hz_eq : (1 - θSeq n) • x + θSeq n • φ z = z := by
        dsimp [φ, xSeq]
        rw [smul_add, smul_inv_smul₀ (hθ_pos n).ne']
        abel
      rw [← hz_eq]
      exact hD_conv hxD hφzD (sub_nonneg.mpr (hθ_lt n).le) (hθ_pos n).le
        (sub_add_cancel 1 (θSeq n))
  have hθ_tend : Tendsto θSeq atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp
      (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (2 : ℝ))))
  have hxSeq_tend : Tendsto xSeq atTop (nhdsWithin x Ω) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have hc : Tendsto (fun n : ℕ ↦ (1 - θSeq n) • x + θSeq n • x₀) atTop
          (nhds (((1 : ℝ) - 0) • x + (0 : ℝ) • x₀)) :=
        ((tendsto_const_nhds.sub hθ_tend).smul_const x).add (hθ_tend.smul_const x₀)
      simpa [xSeq] using hc
    · exact Eventually.of_forall fun n ↦
        hDΩ (hD_conv hxD hx₀D (sub_nonneg.mpr (hθ_lt n).le) (hθ_pos n).le
          (sub_add_cancel 1 (θSeq n)))
  have hfderiv_tend : Tendsto (fun n : ℕ ↦ fderiv ℝ F (xSeq n) v) atTop
      (nhds (fderiv ℝ F x v)) := by
    have hclm_tend : Tendsto (fun n : ℕ ↦ fderiv ℝ F (xSeq n)) atTop (nhds (fderiv ℝ F x)) :=
      (hcont_fderiv x (hDΩ hxD)).tendsto.comp hxSeq_tend
    exact ((ContinuousLinearMap.apply ℝ E v).continuous.tendsto _).comp hclm_tend
  exact hV_cl.mem_of_tendsto hfderiv_tend
    (Eventually.of_forall fun n ↦ h_int (xSeq n) (hxSeq_ri n) v hv)

/-- **Kamke–Perron–Frobenius shift-power criterion**: if `F` is Fréchet differentiable at `x` with
`fderiv ℝ F x` preserving `V`, and for some shift `μ : ℝ` and exponent `m : ℕ` the operator
`B = L_{F, V}(x) + μ • id` preserves `K ∩ V` while `B ^ m` maps `(K ∩ V) \ {0}` into
`relConeInterior K V`, then `HasStronglyPositiveLinearizationAt K V F x` holds. -/
theorem hasStronglyPositiveLinearizationAt_of_shift_pow {K : PointedCone ℝ E}
    (hK_closed : IsClosed (K : Set E)) {V : Submodule ℝ E} (hKV : (K : Set E) ⊆ V)
    {F : E → E} {x : E} (hdiff : DifferentiableAt ℝ F x)
    (hFV : ∀ v ∈ V, fderiv ℝ F x v ∈ V) {μ : ℝ} {m : ℕ}
    (hB_nonneg : ∀ v : ↥V, (v : E) ∈ K →
      (((tangentLinearization V F x hFV + μ • ContinuousLinearMap.id ℝ ↥V) v : ↥V) : E) ∈ K)
    (hBm_pos : ∀ v : ↥V, (v : E) ∈ K → v ≠ 0 →
      ((((tangentLinearization V F x hFV + μ • ContinuousLinearMap.id ℝ ↥V) ^ m) v : ↥V) : E) ∈
        relConeInterior K V) :
    HasStronglyPositiveLinearizationAt K V F x := by
  refine ⟨hdiff, hFV, fun t ht v hvK hv_ne ↦ ?_⟩
  let L : ↥V →L[ℝ] ↥V := tangentLinearization V F x hFV
  let B : ↥V →L[ℝ] ↥V := L + μ • (1 : ↥V →L[ℝ] ↥V)
  have hBk_mem : ∀ k : ℕ, (((B ^ k) v : ↥V) : E) ∈ K := by
    intro k
    induction k with
    | zero => simpa using hvK
    | succ k ih =>
      have hstep : B ((B ^ k) v) = (B ^ (k + 1)) v := by
        rw [pow_succ']
        rfl
      rw [← hstep]
      exact hB_nonneg ((B ^ k) v) ih
  have hexp_series : HasSum (fun n : ℕ ↦ ((n.factorial : ℝ)⁻¹) • (t • B) ^ n)
      (NormedSpace.exp (t • B)) :=
    NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (𝔸 := ↥V →L[ℝ] ↥V) (t • B)
  let ev : (↥V →L[ℝ] ↥V) →L[ℝ] E :=
    V.subtypeL.comp (ContinuousLinearMap.apply ℝ ↥V v)
  let term : ℕ → E := fun n ↦ ev (((n.factorial : ℝ)⁻¹) • (t • B) ^ n)
  have hterm_eq : ∀ n : ℕ, term n = ((n.factorial : ℝ)⁻¹ * t ^ n) • (((B ^ n) v : ↥V) : E) := by
    intro n
    simp [term, ev, smul_pow, mul_smul]
  have hsum_v : HasSum term (((NormedSpace.exp (t • B) v : ↥V) : E)) :=
    hexp_series.map ev ev.continuous
  have hterm_mem_K : ∀ n : ℕ, term n ∈ K := by
    intro n
    rw [hterm_eq]
    have hcoef_nonneg : 0 ≤ (n.factorial : ℝ)⁻¹ * t ^ n :=
      mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (pow_nonneg ht.le n)
    exact K.smul_mem hcoef_nonneg (hBk_mem n)
  have hterm_m_int : term m ∈ relConeInterior K V := by
    rw [hterm_eq]
    have hfac_pos : (0 : ℝ) < (m.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos m)
    have hcoef_pos : 0 < (m.factorial : ℝ)⁻¹ * t ^ m :=
      mul_pos (inv_pos.mpr hfac_pos) (pow_pos ht m)
    have hBm_v : (((B ^ m) v : ↥V) : E) ∈ relConeInterior K V := by
      have h1 : (1 : ↥V →L[ℝ] ↥V) = ContinuousLinearMap.id ℝ ↥V := rfl
      simpa [B, L, h1] using hBm_pos v hvK hv_ne
    exact smul_mem_relConeInterior hcoef_pos hBm_v
  let δ : ℕ → E := fun n ↦ if n = m then term m else 0
  have hrem_sum : HasSum (fun n ↦ term n - δ n)
      ((((NormedSpace.exp (t • B) v : ↥V) : E)) - term m) :=
    hsum_v.sub (hasSum_ite_eq m (term m))
  have hrem_mem_K : (((NormedSpace.exp (t • B) v : ↥V) : E)) - term m ∈ K := by
    refine hK_closed.mem_of_tendsto hrem_sum ?_
    refine Eventually.of_forall fun s ↦ Submodule.sum_mem K fun n _ ↦ ?_
    dsimp [δ]
    split_ifs with hnm
    · subst hnm
      simp
    · simpa using hterm_mem_K n
  have hexpB_int : (((NormedSpace.exp (t • B) v : ↥V) : E)) ∈ relConeInterior K V := by
    have hsplit : (((NormedSpace.exp (t • B) v : ↥V) : E)) =
        term m + ((((NormedSpace.exp (t • B) v : ↥V) : E)) - term m) :=
      (add_sub_cancel _ _).symm
    rw [hsplit]
    exact add_mem_relConeInterior_right hterm_m_int hrem_mem_K (hKV hrem_mem_K)
  let c : ℝ := -(μ * t)
  have htL_eq : t • L = c • (1 : ↥V →L[ℝ] ↥V) + t • B := by
    dsimp [B, c]
    rw [smul_add, smul_smul, mul_comm t μ]
    module
  have hcomm : Commute (c • (1 : ↥V →L[ℝ] ↥V)) (t • B) :=
    (Commute.one_left (t • B)).smul_left c
  have hexp_scalar : NormedSpace.exp (c • (1 : ↥V →L[ℝ] ↥V)) =
      Real.exp c • (1 : ↥V →L[ℝ] ↥V) := by
    let φ : ℝ →L[ℝ] (↥V →L[ℝ] ↥V) :=
      ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (1 : ↥V →L[ℝ] ↥V)
    have hsum1 : HasSum (fun n : ℕ ↦ ((n.factorial : ℝ)⁻¹) • (c • (1 : ↥V →L[ℝ] ↥V)) ^ n)
        (NormedSpace.exp (c • (1 : ↥V →L[ℝ] ↥V))) :=
      NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (𝔸 := ↥V →L[ℝ] ↥V) (c • 1)
    have hsum2_real : HasSum (fun n : ℕ ↦ ((n.factorial : ℝ)⁻¹) • c ^ n) (NormedSpace.exp c) :=
      NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (𝔸 := ℝ) c
    have hsum2 : HasSum (fun n : ℕ ↦ φ (((n.factorial : ℝ)⁻¹) • c ^ n))
        (Real.exp c • (1 : ↥V →L[ℝ] ↥V)) := by
      simpa [φ, Function.comp_def, Real.exp_eq_exp_ℝ] using hsum2_real.map φ φ.continuous
    refine hsum1.unique (hsum2.congr_fun fun n ↦ ?_)
    simp [φ, smul_pow, mul_smul]
  have hexpL_eq : (((NormedSpace.exp (t • L) v : ↥V) : E)) =
      Real.exp c • (((NormedSpace.exp (t • B) v : ↥V) : E)) := by
    have hadd := NormedSpace.exp_add_of_commute_of_mem_ball (𝕂 := ℝ) hcomm
      ((NormedSpace.expSeries_radius_eq_top ℝ (↥V →L[ℝ] ↥V)).symm ▸ edist_lt_top _ _)
      ((NormedSpace.expSeries_radius_eq_top ℝ (↥V →L[ℝ] ↥V)).symm ▸ edist_lt_top _ _)
    rw [htL_eq, hadd, hexp_scalar]
    rfl
  rw [hexpL_eq]
  exact smul_mem_relConeInterior (Real.exp_pos c) hexpB_int

end KamkeAndTangentInvariance

section StandardLeanAxiomsBaseAndSharpness

/-- **Unique-stationary-point generic-convergence base case (under standard Lean axioms)**: when a
  $K$-monotone
semiflow `S` on a compact set `D` with cone minimum `a` and cone maximum `b` has a unique
stationary point `e ∈ D`, the subtype convergent set equals `Set.univ`, so its interior is dense
and the non-convergent complement is empty (hence nowhere dense). -/
theorem closure_interior_convergentSubtype_of_unique_stationaryPoint
    {E : Type*} [TopologicalSpace E] [AddCommGroup E] [Module ℝ E]
    [IsTopologicalAddGroup E] [T2Space E]
    {K : PointedCone ℝ E} (hK_closed : IsClosed (K : Set E)) (hK_proper : K ⊓ -K = ⊥)
    {D : Set E} (hD_comp : IsCompact D) {a b e : E}
    (haD : a ∈ D) (hbD : b ∈ D)
    (hmin : ∀ z ∈ D, z - a ∈ K) (hmax : ∀ z ∈ D, b - z ∈ K)
    {S : ℝ → E → E} (hsem : IsSemiflowOn S D) (hinv : IsForwardInvariant S D)
    (hmono : IsConeMonotoneOn K S D)
    (heD : e ∈ D) (huniq : ∀ z ∈ D, IsStationaryPoint S z → z = e) :
    closure (interior {x : ↥D | (x : E) ∈ convergentSetOn S D}) = Set.univ ∧
      IsNowhereDense {x : ↥D | (x : E) ∉ convergentSetOn S D} := by
  have hall : ∀ x ∈ D, Tendsto (fun t ↦ S t x) atTop (nhds e) :=
    tendsto_unique_stationaryPoint_of_coneIcc hK_closed hK_proper hD_comp haD hbD hmin hmax
      hsem hinv hmono huniq
  have hconv_univ : {x : ↥D | (x : E) ∈ convergentSetOn S D} = Set.univ := by
    ext x
    exact ⟨fun _ ↦ trivial, fun _ ↦ mem_convergentSetOn_iff.mpr ⟨x.2, e, heD, hall x.1 x.2⟩⟩
  have hnon_empty : {x : ↥D | (x : E) ∉ convergentSetOn S D} = ∅ := by
    ext x
    constructor
    · intro hx
      exact False.elim (hx (mem_convergentSetOn_iff.mpr ⟨x.2, e, heD, hall x.1 x.2⟩))
    · exact False.elim
  rw [hconv_univ, hnon_empty, interior_univ, closure_univ]
  exact ⟨rfl, isNowhereDense_empty⟩

/-- Closed Euclidean unit disk `D = {u ∈ ℝ² : u₁² + u₂² ≤ 1}`. -/
def unitDisk2 : Set (ℝ × ℝ) :=
  {u | u.1 ^ 2 + u.2 ^ 2 ≤ 1}

@[simp, grind =]
theorem mem_unitDisk2_iff {u : ℝ × ℝ} :
    u ∈ unitDisk2 ↔ u.1 ^ 2 + u.2 ^ 2 ≤ 1 :=
  Iff.rfl

/-- Planar skew-symmetric rotation vector field `F(u₁, u₂) = (-u₂, u₁)`. -/
def planarRotationVectorField (u : ℝ × ℝ) : ℝ × ℝ :=
  (-u.2, u.1)

/-- Planar rotation semiflow `S_rot(t, u₁, u₂) = (u₁ cos t - u₂ sin t, u₁ sin t + u₂ cos t)`
generated by `planarRotationVectorField`. -/
noncomputable def planarDiskRotationSemiflow (t : ℝ) (u : ℝ × ℝ) : ℝ × ℝ :=
  (u.1 * Real.cos t - u.2 * Real.sin t, u.1 * Real.sin t + u.2 * Real.cos t)

theorem isCompact_unitDisk2 : IsCompact unitDisk2 := by
  have hsub : unitDisk2 ⊆ Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 := by
    rintro ⟨u₁, u₂⟩ hu
    change u₁ ^ 2 + u₂ ^ 2 ≤ 1 at hu
    have h1 : u₁ ^ 2 ≤ 1 := by nlinarith [sq_nonneg u₂]
    have h2 : u₂ ^ 2 ≤ 1 := by nlinarith [sq_nonneg u₁]
    exact ⟨⟨by nlinarith, by nlinarith⟩, ⟨by nlinarith, by nlinarith⟩⟩
  have hcl : IsClosed unitDisk2 :=
    isClosed_le ((continuous_fst.pow 2).add (continuous_snd.pow 2)) continuous_const
  exact (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset hcl hsub

theorem convex_unitDisk2 : Convex ℝ unitDisk2 := by
  rintro ⟨x₁, x₂⟩ hx ⟨y₁, y₂⟩ hy a b ha hb hab
  change x₁ ^ 2 + x₂ ^ 2 ≤ 1 at hx
  change y₁ ^ 2 + y₂ ^ 2 ≤ 1 at hy
  change (a * x₁ + b * y₁) ^ 2 + (a * x₂ + b * y₂) ^ 2 ≤ 1
  have hdiff : 0 ≤ a * b * ((x₁ - y₁) ^ 2 + (x₂ - y₂) ^ 2) :=
    mul_nonneg (mul_nonneg ha hb) (add_nonneg (sq_nonneg _) (sq_nonneg _))
  calc
    (a * x₁ + b * y₁) ^ 2 + (a * x₂ + b * y₂) ^ 2
      ≤ (a * x₁ + b * y₁) ^ 2 + (a * x₂ + b * y₂) ^ 2 +
          a * b * ((x₁ - y₁) ^ 2 + (x₂ - y₂) ^ 2) := le_add_of_nonneg_right hdiff
    _ = a * (a + b) * (x₁ ^ 2 + x₂ ^ 2) + b * (a + b) * (y₁ ^ 2 + y₂ ^ 2) := by ring
    _ = a * (x₁ ^ 2 + x₂ ^ 2) + b * (y₁ ^ 2 + y₂ ^ 2) := by rw [hab, mul_one, mul_one]
    _ ≤ a * 1 + b * 1 := add_le_add (mul_le_mul_of_nonneg_left hx ha)
        (mul_le_mul_of_nonneg_left hy hb)
    _ = 1 := by linarith

theorem zero_mem_relInteriorAffine_unitDisk2 :
    ((0, 0) : ℝ × ℝ) ∈ relInteriorAffine (⊤ : Submodule ℝ (ℝ × ℝ)) unitDisk2 := by
  refine mem_relInteriorAffine_iff.mpr ⟨by simp [unitDisk2],
    {u : ℝ × ℝ | u.1 ^ 2 + u.2 ^ 2 < 1},
    isOpen_lt ((continuous_fst.pow 2).add (continuous_snd.pow 2)) continuous_const,
    by simp, fun u (hu : u.1 ^ 2 + u.2 ^ 2 < 1) _ ↦ mem_unitDisk2_iff.mpr (le_of_lt hu)⟩

theorem isSemiflowOn_planarDiskRotationSemiflow :
    IsSemiflowOn planarDiskRotationSemiflow unitDisk2 := by
  refine ⟨fun u _ ↦ ?_, fun s _ t _ u _ ↦ ?_, fun t _ ↦ ?_⟩
  · ext <;> simp [planarDiskRotationSemiflow]
  · ext <;>
    · simp only [planarDiskRotationSemiflow, Real.cos_add, Real.sin_add]
      ring
  · exact (((continuous_fst.mul continuous_const).sub
      (continuous_snd.mul continuous_const)).prodMk
      ((continuous_fst.mul continuous_const).add
        (continuous_snd.mul continuous_const))).continuousOn

theorem isForwardInvariant_planarDiskRotationSemiflow :
    IsForwardInvariant planarDiskRotationSemiflow unitDisk2 := by
  rintro t _ ⟨u₁, u₂⟩ hu
  change u₁ ^ 2 + u₂ ^ 2 ≤ 1 at hu
  change (u₁ * Real.cos t - u₂ * Real.sin t) ^ 2 + (u₁ * Real.sin t + u₂ * Real.cos t) ^ 2 ≤ 1
  have hnorm : (u₁ * Real.cos t - u₂ * Real.sin t) ^ 2 +
      (u₁ * Real.sin t + u₂ * Real.cos t) ^ 2 =
      (u₁ ^ 2 + u₂ ^ 2) * (Real.sin t ^ 2 + Real.cos t ^ 2) := by ring
  rw [hnorm, Real.sin_sq_add_cos_sq, mul_one]
  exact hu

theorem hasDerivWithinAt_planarDiskRotationSemiflow (u : ℝ × ℝ) (t : ℝ) :
    HasDerivWithinAt (fun s ↦ planarDiskRotationSemiflow s u)
      (planarRotationVectorField (planarDiskRotationSemiflow t u)) (Ici 0) t := by
  have hd1 : HasDerivAt (fun s ↦ u.1 * Real.cos s - u.2 * Real.sin s)
      (-(u.1 * Real.sin t + u.2 * Real.cos t)) t := by
    have hc := (Real.hasDerivAt_cos t).const_mul u.1
    have hs := (Real.hasDerivAt_sin t).const_mul u.2
    convert hc.sub hs using 1
    ring
  have hd2 : HasDerivAt (fun s ↦ u.1 * Real.sin s + u.2 * Real.cos s)
      (u.1 * Real.cos t - u.2 * Real.sin t) t := by
    have hs := (Real.hasDerivAt_sin t).const_mul u.1
    have hc := (Real.hasDerivAt_cos t).const_mul u.2
    convert hs.add hc using 1
    ring
  exact (HasDerivAt.prodMk hd1 hd2).hasDerivWithinAt

/-- **Sharpness of `relConeInterior K V ≠ ∅` and strong cone monotonicity**: on the compact convex
Euclidean unit disk `unitDisk2`, the smooth rotation semiflow `planarDiskRotationSemiflow` is
vacuously `⊥`-monotone and has `(0, 0)` as its unique (hence isolated) stationary point in
`unitDisk2`, yet `relConeInterior ⊥ ⊤ = ∅`, the convergent initial-condition set in `unitDisk2`
is the singleton `{(0, 0)}` with empty interior (`closure (interior ...) = ∅ ≠ Set.univ`), and
the non-convergent set is dense rather than nowhere dense in `↥unitDisk2`. -/
theorem planarDiskRotationSemiflow_sharpness :
    IsConeMonotoneOn (⊥ : PointedCone ℝ (ℝ × ℝ)) planarDiskRotationSemiflow unitDisk2 ∧
      (∀ e ∈ unitDisk2, IsStationaryPoint planarDiskRotationSemiflow e ↔ e = (0, 0)) ∧
      IsIsolatedStationaryPointOn planarDiskRotationSemiflow unitDisk2 (0, 0) ∧
      relConeInterior (⊥ : PointedCone ℝ (ℝ × ℝ)) (⊤ : Submodule ℝ (ℝ × ℝ)) = ∅ ∧
      closure (interior {x : ↥unitDisk2 |
        (x : ℝ × ℝ) ∈ convergentSetOn planarDiskRotationSemiflow unitDisk2}) = ∅ ∧
      closure (interior {x : ↥unitDisk2 |
        (x : ℝ × ℝ) ∈ convergentSetOn planarDiskRotationSemiflow unitDisk2}) ≠ Set.univ ∧
      Dense {x : ↥unitDisk2 |
        (x : ℝ × ℝ) ∉ convergentSetOn planarDiskRotationSemiflow unitDisk2} := by
  have hmono : IsConeMonotoneOn (⊥ : PointedCone ℝ (ℝ × ℝ))
      planarDiskRotationSemiflow unitDisk2 := by
    intro t _ x y _ _ hxy
    have hxy0 : y = x := sub_eq_zero.mp ((Submodule.mem_bot (R := ℝ≥0)).mp hxy)
    subst hxy0
    simp
  have hstat : ∀ e ∈ unitDisk2,
      IsStationaryPoint planarDiskRotationSemiflow e ↔ e = (0, 0) := by
    intro e _
    constructor
    · intro hs
      have hpi := hs Real.pi_nonneg
      have hpi1 := congrArg Prod.fst hpi
      have hpi2 := congrArg Prod.snd hpi
      simp only [planarDiskRotationSemiflow, Real.cos_pi, Real.sin_pi] at hpi1 hpi2
      ext <;> linarith
    · rintro rfl t _
      simp [planarDiskRotationSemiflow]
  have hiso : IsIsolatedStationaryPointOn planarDiskRotationSemiflow unitDisk2 (0, 0) :=
    ⟨Set.univ, isOpen_univ, trivial, fun e' ⟨_, he'D⟩ he's ↦ (hstat e' he'D).mp he's⟩
  have hrel_empty : relConeInterior (⊥ : PointedCone ℝ (ℝ × ℝ)) (⊤ : Submodule ℝ (ℝ × ℝ)) = ∅ := by
    ext v
    simp only [mem_empty_iff_false, iff_false]
    intro hv
    have hproper : (⊥ : PointedCone ℝ (ℝ × ℝ)) ⊓ -(⊥ : PointedCone ℝ (ℝ × ℝ)) = ⊥ := by simp
    have hv0 : v = 0 := (Submodule.mem_bot (R := ℝ≥0)).mp (relConeInterior_subset_cone _ _ hv)
    subst hv0
    exact not_zero_mem_relConeInterior hproper ⟨(1, 0), trivial, by simp⟩ hv
  let z₀ : ↥unitDisk2 := ⟨(0, 0), by simp [unitDisk2]⟩
  have hconv_eq : {x : ↥unitDisk2 |
      (x : ℝ × ℝ) ∈ convergentSetOn planarDiskRotationSemiflow unitDisk2} = {z₀} := by
    ext ⟨u, huD⟩
    constructor
    · rintro ⟨_, e, heD, htend⟩
      have he0 : e = (0, 0) :=
        (hstat e heD).mp (isStationaryPoint_of_tendsto_orbit
          isSemiflowOn_planarDiskRotationSemiflow isForwardInvariant_planarDiskRotationSemiflow
          huD heD htend)
      subst he0
      have hseq_tend : Tendsto (fun k : ℕ ↦ (k : ℝ) * (2 * Real.pi)) atTop atTop :=
        tendsto_natCast_atTop_atTop.atTop_mul_const (by positivity)
      have hsubseq := htend.comp hseq_tend
      have hsin_mul : ∀ k : ℕ, Real.sin ((k : ℝ) * (2 * Real.pi)) = 0 := fun k ↦
        (Real.sin_periodic.nat_mul_eq k).trans Real.sin_zero
      have hconst : (fun k : ℕ ↦ planarDiskRotationSemiflow ((k : ℝ) * (2 * Real.pi)) u) =
          fun _ : ℕ ↦ u := by
        ext k <;>
        · simp [planarDiskRotationSemiflow, Real.cos_nat_mul_two_pi, hsin_mul]
      rw [Function.comp_def, hconst] at hsubseq
      have hu_eq : u = (0, 0) := tendsto_nhds_unique tendsto_const_nhds hsubseq
      exact mem_singleton_iff.mpr (Subtype.ext hu_eq)
    · intro hmem
      have hu_eq : u = (0, 0) := congrArg Subtype.val (mem_singleton_iff.mp hmem)
      subst hu_eq
      refine mem_convergentSetOn_iff.mpr ⟨huD, (0, 0), huD, ?_⟩
      simp [planarDiskRotationSemiflow]
  have hnon_dense : Dense ({z₀}ᶜ : Set ↥unitDisk2) := by
    rw [dense_iff_closure_eq]
    ext ⟨u, huD⟩
    simp only [mem_univ, iff_true]
    by_cases hu0 : u = (0, 0)
    · subst hu0
      rw [mem_closure_iff_seq_limit]
      let seq : ℕ → ↥unitDisk2 := fun n ↦
        ⟨(((n : ℝ) + 2)⁻¹, 0), by
          change (((n : ℝ) + 2)⁻¹) ^ 2 + (0 : ℝ) ^ 2 ≤ 1
          have hden : (1 : ℝ) ≤ (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
          have hle : ((n : ℝ) + 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hden
          have hnn : 0 ≤ ((n : ℝ) + 2)⁻¹ := inv_nonneg.mpr (by positivity)
          nlinarith⟩
      refine ⟨seq, fun n ↦ ?_, ?_⟩
      · intro hmem
        have heq : (((n : ℝ) + 2)⁻¹, (0 : ℝ)) = (0, 0) :=
          congrArg Subtype.val (mem_singleton_iff.mp hmem)
        have hpos : (0 : ℝ) < ((n : ℝ) + 2)⁻¹ := inv_pos.mpr (by positivity)
        linarith [Prod.mk.inj heq]
      · rw [tendsto_subtype_rng, Prod.tendsto_iff]
        refine ⟨?_, tendsto_const_nhds⟩
        exact tendsto_inv_atTop_zero.comp
          (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (2 : ℝ))))
    · refine subset_closure (mem_compl_singleton_iff.mpr fun h ↦ hu0 ?_)
      exact congrArg Subtype.val h
  have hint_empty : interior ({z₀} : Set ↥unitDisk2) = ∅ := by
    rw [← compl_compl ({z₀} : Set ↥unitDisk2), interior_compl, hnon_dense.closure_eq, compl_univ]
  have hcl_empty : closure (interior {x : ↥unitDisk2 |
      (x : ℝ × ℝ) ∈ convergentSetOn planarDiskRotationSemiflow unitDisk2}) = ∅ := by
    rw [hconv_eq, hint_empty, closure_empty]
  have hcl_ne_univ : closure (interior {x : ↥unitDisk2 |
      (x : ℝ × ℝ) ∈ convergentSetOn planarDiskRotationSemiflow unitDisk2}) ≠ Set.univ := by
    rw [hcl_empty]
    have : Nonempty ↥unitDisk2 := ⟨z₀⟩
    exact empty_ne_univ
  have hnon_eq : {x : ↥unitDisk2 |
      (x : ℝ × ℝ) ∉ convergentSetOn planarDiskRotationSemiflow unitDisk2} = {z₀}ᶜ := by
    ext x
    change x ∉ {y : ↥unitDisk2 |
      (y : ℝ × ℝ) ∈ convergentSetOn planarDiskRotationSemiflow unitDisk2} ↔ x ∈ {z₀}ᶜ
    rw [hconv_eq]
    rfl
  exact ⟨hmono, hstat, hiso, hrel_empty, hcl_empty, hcl_ne_univ, hnon_eq ▸ hnon_dense⟩

end StandardLeanAxiomsBaseAndSharpness

end Dynamics
