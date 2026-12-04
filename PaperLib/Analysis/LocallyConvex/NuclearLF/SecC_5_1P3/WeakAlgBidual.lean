module

public import PaperLib.Analysis.LocallyConvex.BanachDisk
public import Mathlib.Analysis.LocallyConvex.Bounded
public import Mathlib.Analysis.LocallyConvex.SeparatingDual
public import Mathlib.Analysis.LocallyConvex.WeakDual

import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Topology.UniformSpace.CompleteSeparated

/-!
# Weak Algebraic Bidual Topology and Quasi-Complete Locally Convex Spaces

This module provides two reusable locally convex foundations:

1. **The weak algebraic bidual** `LocallyConvex.WeakAlgBidual 𝕜 E`, modeling the algebraic dual
   `(E')*` of the continuous dual `E' = StrongDual 𝕜 E` endowed with the weak topology
   `σ((E')*, E')`, together with the canonical continuous linear embedding
   `LocallyConvex.evalAlgBidual 𝕜 E : E →L[𝕜] WeakAlgBidual 𝕜 E` and the Hahn--Banach dual
   separation lemma `LocallyConvex.separatingDual_of_t1Space` over `[RCLike 𝕜]`.
2. **Quasi-complete topological vector spaces** (extending Mathlib's `QuasiCompleteSpace 𝕜 E`):
   scalar invariance of von Neumann boundedness (`Bornology.isVonNBounded_iff_real`) and of
   quasi-completeness (`quasiCompleteSpace_iff_real`), equivalence with convergence of Cauchy
   filters carrying a bounded set, sequential completeness, the bridge to `ConvenientSpace`,
   permanence under closed submodules, products, and arbitrary Pi-types, and genuine
   infinite-dimensional witnesses (`ℕ → ℂ` and `finitelySupportedLp2`).

## Main declarations

- `LocallyConvex.WeakAlgBidual`, `LocallyConvex.WeakAlgBidual.ofDual`,
  `LocallyConvex.WeakAlgBidual.toDual`, `LocallyConvex.WeakAlgBidual.tendsto_iff`,
  `LocallyConvex.WeakAlgBidual.continuous_iff`, `LocallyConvex.WeakAlgBidual.continuousAt_iff`,
  `LocallyConvex.WeakAlgBidual.continuousOn_iff`: the weak algebraic bidual `((E')*, σ((E')*, E'))`.
- `LocallyConvex.separatingDual_of_t1Space`: continuous linear functionals separate points on any
  `T1` locally convex space over `[RCLike 𝕜]`.
- `LocallyConvex.evalAlgBidual`, `LocallyConvex.evalAlgBidual_apply`,
  `LocallyConvex.evalAlgBidual_injective`, `LocallyConvex.evalAlgBidual_eq_iff`: canonical
  embedding `E ↪ (E')*`.
- `Bornology.isVonNBounded_iff_real`, `quasiCompleteSpace_iff_real`: invariance between `ℝ` and
  `[RCLike 𝕜]`.
- `QuasiCompleteSpace.exists_tendsto_of_cauchy_of_isVonNBounded`,
  `quasiCompleteSpace_iff_cauchy_isVonNBounded`, `QuasiCompleteSpace.cauchySeq_tendsto`,
  `QuasiCompleteSpace.toConvenientSpace`, `QuasiCompleteSpace.submodule_of_isClosed`,
  `QuasiCompleteSpace.prod`, `QuasiCompleteSpace.pi`.
- `quasiCompleteSpace_nat_fun_complex`, `not_quasiCompleteSpace_finitelySupportedLp2`:
  non-normable Fréchet positive witness and incomplete normed separation witness.
-/

@[expose] public section

open Bornology Filter Set Topology
open scoped Pointwise

/-! ### Dual separation for locally convex spaces over `RCLike` -/

namespace LocallyConvex

/-- Continuous `𝕜`-linear functionals separate points of any `T1` locally convex space over
`[RCLike 𝕜]`. -/
theorem separatingDual_of_t1Space (𝕜 E : Type*) [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E]
    [Module ℝ E] [IsScalarTower ℝ 𝕜 E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    [ContinuousSMul 𝕜 E] [LocallyConvexSpace ℝ E] [T1Space E] : SeparatingDual 𝕜 E := by
  have : ContinuousSMul ℝ E := IsScalarTower.continuousSMul 𝕜
  refine ⟨fun x hx ↦ ?_⟩
  obtain ⟨φ, hφ⟩ := RCLike.geometric_hahn_banach_point_point (𝕜 := 𝕜) hx
  refine ⟨φ, fun h0 ↦ ?_⟩
  simp [h0] at hφ

/-! ### The weak algebraic bidual `((E')*, σ((E')*, E'))` -/

/-- The algebraic dual `(E')* = Module.Dual 𝕜 (StrongDual 𝕜 E)` equipped with the weak topology
`σ((E')*, E')` of pointwise convergence on `StrongDual 𝕜 E`. -/
def WeakAlgBidual (𝕜 E : Type*) [CommSemiring 𝕜] [TopologicalSpace 𝕜]
    [ContinuousAdd 𝕜] [ContinuousConstSMul 𝕜 𝕜] [AddCommMonoid E] [Module 𝕜 E]
    [TopologicalSpace E] : Type _ :=
  WeakBilin (LinearMap.id : Module.Dual 𝕜 (StrongDual 𝕜 E) →ₗ[𝕜] StrongDual 𝕜 E →ₗ[𝕜] 𝕜)

namespace WeakAlgBidual

section Semiring

variable {𝕜 E : Type*} [CommSemiring 𝕜] [TopologicalSpace 𝕜]
  [ContinuousAdd 𝕜] [ContinuousConstSMul 𝕜 𝕜] [AddCommMonoid E] [Module 𝕜 E]
  [TopologicalSpace E]

/-- Canonical identification from `Module.Dual 𝕜 (StrongDual 𝕜 E)` into `WeakAlgBidual 𝕜 E`. -/
def ofDual : Module.Dual 𝕜 (StrongDual 𝕜 E) → WeakAlgBidual 𝕜 E := id

/-- Underlying algebraic linear functional on `StrongDual 𝕜 E` of an element of
`WeakAlgBidual 𝕜 E`. -/
def toDual : WeakAlgBidual 𝕜 E → Module.Dual 𝕜 (StrongDual 𝕜 E) := id

instance instTopologicalSpace : TopologicalSpace (WeakAlgBidual 𝕜 E) :=
  WeakBilin.instTopologicalSpace _

instance instInhabited : Inhabited (WeakAlgBidual 𝕜 E) := ⟨(0 : Module.Dual 𝕜 (StrongDual 𝕜 E))⟩

instance instAddCommMonoid : AddCommMonoid (WeakAlgBidual 𝕜 E) :=
  inferInstanceAs <| AddCommMonoid (Module.Dual 𝕜 (StrongDual 𝕜 E))

instance instSMul (𝕝 : Type*) [CommSemiring 𝕝] [Module 𝕝 𝕜] [SMulCommClass 𝕜 𝕝 𝕜] :
    SMul 𝕝 (WeakAlgBidual 𝕜 E) :=
  inferInstanceAs <| SMul 𝕝 (Module.Dual 𝕜 (StrongDual 𝕜 E))

instance instModule (𝕝 : Type*) [CommSemiring 𝕝] [Module 𝕝 𝕜] [SMulCommClass 𝕜 𝕝 𝕜] :
    Module 𝕝 (WeakAlgBidual 𝕜 E) :=
  inferInstanceAs <| Module 𝕝 (Module.Dual 𝕜 (StrongDual 𝕜 E))

instance instModuleSelf : Module 𝕜 (WeakAlgBidual 𝕜 E) :=
  inferInstanceAs <| Module 𝕜 (Module.Dual 𝕜 (StrongDual 𝕜 E))

instance instIsScalarTower (𝕝 : Type*) [CommSemiring 𝕝] [Module 𝕝 𝕜] [SMulCommClass 𝕜 𝕝 𝕜]
    [IsScalarTower 𝕝 𝕜 𝕜] : IsScalarTower 𝕝 𝕜 (WeakAlgBidual 𝕜 E) :=
  inferInstanceAs <| IsScalarTower 𝕝 𝕜 (Module.Dual 𝕜 (StrongDual 𝕜 E))

instance instFunLike : FunLike (WeakAlgBidual 𝕜 E) (StrongDual 𝕜 E) 𝕜 where
  coe Λ := (toDual Λ : StrongDual 𝕜 E → 𝕜)
  coe_injective _ _ h := DFunLike.coe_injective (F := Module.Dual 𝕜 (StrongDual 𝕜 E)) h

instance instLinearMapClass : LinearMapClass (WeakAlgBidual 𝕜 E) 𝕜 (StrongDual 𝕜 E) 𝕜 where
  map_add Λ := map_add (toDual Λ)
  map_smulₛₗ Λ := map_smulₛₗ (toDual Λ)

/-- Extensionality for elements of `WeakAlgBidual 𝕜 E`. -/
@[ext]
theorem ext {Λ₁ Λ₂ : WeakAlgBidual 𝕜 E} (h : ∀ φ : StrongDual 𝕜 E, Λ₁ φ = Λ₂ φ) :
    Λ₁ = Λ₂ :=
  DFunLike.ext Λ₁ Λ₂ h

/-- Definitional unfolding of `WeakAlgBidual.ofDual`. -/
theorem ofDual_def (L : Module.Dual 𝕜 (StrongDual 𝕜 E)) :
    ofDual L = (L : WeakAlgBidual 𝕜 E) := rfl

/-- Definitional unfolding of `WeakAlgBidual.toDual`. -/
theorem toDual_def (Λ : WeakAlgBidual 𝕜 E) :
    toDual Λ = (Λ : Module.Dual 𝕜 (StrongDual 𝕜 E)) := rfl

@[simp, grind =]
theorem ofDual_apply (L : Module.Dual 𝕜 (StrongDual 𝕜 E)) (φ : StrongDual 𝕜 E) :
    (ofDual L) φ = L φ := rfl

@[simp, grind =]
theorem toDual_apply (Λ : WeakAlgBidual 𝕜 E) (φ : StrongDual 𝕜 E) :
    (toDual Λ) φ = Λ φ := rfl

@[simp, grind =]
theorem toDual_ofDual (L : Module.Dual 𝕜 (StrongDual 𝕜 E)) : toDual (ofDual L) = L := rfl

@[simp, grind =]
theorem ofDual_toDual (Λ : WeakAlgBidual 𝕜 E) : ofDual (toDual Λ) = Λ := rfl

@[simp, grind =]
theorem zero_apply (φ : StrongDual 𝕜 E) : (0 : WeakAlgBidual 𝕜 E) φ = 0 := rfl

@[simp, grind =]
theorem add_apply (Λ₁ Λ₂ : WeakAlgBidual 𝕜 E) (φ : StrongDual 𝕜 E) :
    (Λ₁ + Λ₂) φ = Λ₁ φ + Λ₂ φ := rfl

@[simp, grind =]
theorem smul_apply {𝕝 : Type*} [CommSemiring 𝕝] [Module 𝕝 𝕜] [SMulCommClass 𝕜 𝕝 𝕜]
    (c : 𝕝) (Λ : WeakAlgBidual 𝕜 E) (φ : StrongDual 𝕜 E) :
    (c • Λ) φ = c • Λ φ := rfl

instance instContinuousAdd : ContinuousAdd (WeakAlgBidual 𝕜 E) :=
  WeakBilin.instContinuousAdd _

instance instContinuousSMul [ContinuousSMul 𝕜 𝕜] : ContinuousSMul 𝕜 (WeakAlgBidual 𝕜 E) :=
  WeakBilin.instContinuousSMul _

instance instContinuousSMul' (𝕝 : Type*) [CommSemiring 𝕝] [TopologicalSpace 𝕝]
    [Module 𝕝 𝕜] [SMulCommClass 𝕜 𝕝 𝕜] [ContinuousSMul 𝕝 𝕜] :
    ContinuousSMul 𝕝 (WeakAlgBidual 𝕜 E) := by
  refine ⟨continuous_induced_rng.2 ?_⟩
  refine continuous_pi_iff.mpr fun φ ↦ ?_
  exact continuous_fst.smul ((WeakBilin.eval_continuous _ φ).comp continuous_snd)

/-- Evaluation at a fixed `φ : StrongDual 𝕜 E` is continuous on `WeakAlgBidual 𝕜 E`. -/
@[fun_prop]
theorem eval_continuous (φ : StrongDual 𝕜 E) :
    Continuous (fun Λ : WeakAlgBidual 𝕜 E ↦ Λ φ) :=
  WeakBilin.eval_continuous _ φ

/-- Convergence in `WeakAlgBidual 𝕜 E` is equivalent to pointwise convergence on
`StrongDual 𝕜 E`. -/
theorem tendsto_iff {α : Type*} {l : Filter α} {u : α → WeakAlgBidual 𝕜 E}
    {Λ : WeakAlgBidual 𝕜 E} :
    Tendsto u l (𝓝 Λ) ↔ ∀ φ : StrongDual 𝕜 E, Tendsto (fun a ↦ u a φ) l (𝓝 (Λ φ)) :=
  WeakBilin.tendsto_iff_forall_eval_tendsto (B := LinearMap.id) Function.injective_id

/-- Continuity into `WeakAlgBidual 𝕜 E` is equivalent to continuity of every coordinate
`a ↦ g a φ`. -/
theorem continuous_iff {α : Type*} [TopologicalSpace α] {g : α → WeakAlgBidual 𝕜 E} :
    Continuous g ↔ ∀ φ : StrongDual 𝕜 E, Continuous (fun a ↦ g a φ) :=
  ⟨fun hg φ ↦ (eval_continuous φ).comp hg, fun h ↦ WeakBilin.continuous_of_continuous_eval _ h⟩

/-- Continuity at a point into `WeakAlgBidual 𝕜 E` is equivalent to pointwise continuity at that
point on `StrongDual 𝕜 E`. -/
theorem continuousAt_iff {α : Type*} [TopologicalSpace α] {g : α → WeakAlgBidual 𝕜 E} {a : α} :
    ContinuousAt g a ↔ ∀ φ : StrongDual 𝕜 E, ContinuousAt (fun x ↦ g x φ) a :=
  tendsto_iff

/-- Continuity on a set into `WeakAlgBidual 𝕜 E` is equivalent to continuity on that set after
evaluating at every `φ : StrongDual 𝕜 E`. -/
theorem continuousOn_iff {α : Type*} [TopologicalSpace α] {g : α → WeakAlgBidual 𝕜 E} {s : Set α} :
    ContinuousOn g s ↔ ∀ φ : StrongDual 𝕜 E, ContinuousOn (fun x ↦ g x φ) s := by
  simp only [ContinuousOn, ContinuousWithinAt, tendsto_iff]
  exact ⟨fun h φ x hx ↦ h x hx φ, fun h x hx φ ↦ h φ x hx⟩

/-- `WeakAlgBidual 𝕜 E` is Hausdorff whenever the scalar field `𝕜` is Hausdorff. -/
instance instT2Space [T2Space 𝕜] : T2Space (WeakAlgBidual 𝕜 E) :=
  (WeakBilin.isEmbedding (B := (LinearMap.id : Module.Dual 𝕜 (StrongDual 𝕜 E) →ₗ[𝕜]
    StrongDual 𝕜 E →ₗ[𝕜] 𝕜)) Function.injective_id).t2Space

end Semiring

section Ring

variable {𝕜 E : Type*} [CommRing 𝕜] [TopologicalSpace 𝕜]
  [ContinuousAdd 𝕜] [ContinuousConstSMul 𝕜 𝕜] [AddCommGroup E] [Module 𝕜 E]
  [TopologicalSpace E]

instance instAddCommGroup : AddCommGroup (WeakAlgBidual 𝕜 E) :=
  inferInstanceAs <| AddCommGroup (Module.Dual 𝕜 (StrongDual 𝕜 E))

instance instIsTopologicalAddGroup : IsTopologicalAddGroup (WeakAlgBidual 𝕜 E) where
  toContinuousAdd := inferInstance
  continuous_neg := continuous_iff.mpr fun φ ↦
    (eval_continuous ((-1 : 𝕜) • φ)).congr fun Λ ↦ by simp [map_smul]; rfl

@[simp, grind =]
theorem sub_apply (Λ₁ Λ₂ : WeakAlgBidual 𝕜 E) (φ : StrongDual 𝕜 E) :
    (Λ₁ - Λ₂) φ = Λ₁ φ - Λ₂ φ := rfl

@[simp, grind =]
theorem neg_apply (Λ : WeakAlgBidual 𝕜 E) (φ : StrongDual 𝕜 E) :
    (-Λ) φ = -(Λ φ) := rfl

/-- Evaluation commutes with finite sums in `WeakAlgBidual 𝕜 E`. -/
@[simp, grind =]
theorem sum_apply {ι : Type*} (s : Finset ι) (f : ι → WeakAlgBidual 𝕜 E)
    (φ : StrongDual 𝕜 E) :
    (∑ i ∈ s, f i) φ = ∑ i ∈ s, f i φ := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

end Ring

section LocallyConvex

variable {𝕜 E : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]

instance instLocallyConvexSpace : LocallyConvexSpace ℝ (WeakAlgBidual 𝕜 E) :=
  WeakBilin.locallyConvexSpace

end LocallyConvex

end WeakAlgBidual

section EvalAlgBidual

variable (𝕜 E : Type*) [CommSemiring 𝕜] [TopologicalSpace 𝕜]
  [ContinuousAdd 𝕜] [ContinuousConstSMul 𝕜 𝕜] [AddCommMonoid E] [Module 𝕜 E]
  [TopologicalSpace E]

/-- Canonical continuous `𝕜`-linear evaluation map `E →L[𝕜] WeakAlgBidual 𝕜 E`, sending
`x : E` to `φ ↦ φ x`. -/
def evalAlgBidual : E →L[𝕜] WeakAlgBidual 𝕜 E where
  toFun x := WeakAlgBidual.ofDual
    { toFun := fun φ ↦ φ x
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  map_add' x y := by ext φ; exact map_add φ x y
  map_smul' c x := by ext φ; exact map_smul φ c x
  cont := WeakAlgBidual.continuous_iff.mpr fun φ ↦ φ.continuous

/-- Evaluation formula for `evalAlgBidual`. -/
@[simp, grind =]
theorem evalAlgBidual_apply (x : E) (φ : StrongDual 𝕜 E) :
    evalAlgBidual 𝕜 E x φ = φ x := rfl

end EvalAlgBidual

section EvalAlgBidualInjective

variable {𝕜 E : Type*} [CommRing 𝕜] [TopologicalSpace 𝕜]
  [ContinuousAdd 𝕜] [ContinuousConstSMul 𝕜 𝕜] [AddCommGroup E] [Module 𝕜 E]
  [TopologicalSpace E] [SeparatingDual 𝕜 E]

/-- When continuous linear functionals separate points of `E`, the canonical embedding
`evalAlgBidual 𝕜 E : E →L[𝕜] WeakAlgBidual 𝕜 E` is injective. -/
theorem evalAlgBidual_injective : Function.Injective (evalAlgBidual 𝕜 E) := fun _ _ h ↦
  (SeparatingDual.eq_iff_forall_dual_eq (R := 𝕜)).mpr fun φ ↦
    congrArg (fun Λ : WeakAlgBidual 𝕜 E ↦ Λ φ) h

/-- Characterization of equality under `evalAlgBidual 𝕜 E` when `SeparatingDual 𝕜 E` holds. -/
@[simp, grind =]
theorem evalAlgBidual_eq_iff {x y : E} :
    evalAlgBidual 𝕜 E x = evalAlgBidual 𝕜 E y ↔ x = y :=
  evalAlgBidual_injective.eq_iff

end EvalAlgBidualInjective

end LocallyConvex

/-! ### Scalar invariance of von Neumann boundedness and quasi-completeness -/

namespace Bornology

/-- In a topological vector space over `[RCLike 𝕜]`, a subset is `𝕜`-von Neumann bounded if and
only if it is `ℝ`-von Neumann bounded. -/
theorem isVonNBounded_iff_real {𝕜 E : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E]
    [Module ℝ E] [IsScalarTower ℝ 𝕜 E] [TopologicalSpace E] [ContinuousSMul 𝕜 E] {S : Set E} :
    IsVonNBounded 𝕜 S ↔ IsVonNBounded ℝ S := by
  have : ContinuousSMul ℝ E := IsScalarTower.continuousSMul 𝕜
  constructor
  · intro hS
    rw [isVonNBounded_iff] at hS ⊢
    intro V hV
    obtain ⟨r, hr_pos, hr⟩ := (hS V hV).exists_pos
    rw [absorbs_iff_norm]
    refine ⟨r, fun a ha x hx ↦ ?_⟩
    have ha_norm : r ≤ ‖(a : 𝕜)‖ := by
      rw [RCLike.norm_ofReal]
      exact ha
    rcases hr (a : 𝕜) ha_norm hx with ⟨y, hy, rfl⟩
    exact ⟨y, hy, by dsimp only; exact RCLike.real_smul_eq_coe_smul (K := 𝕜) a y⟩
  · intro hS
    rw [isVonNBounded_iff] at hS ⊢
    intro V hV
    have hcont : ContinuousAt (fun p : 𝕜 × E ↦ p.1 • p.2) (0, 0) :=
      continuous_smul.continuousAt
    have hmem : (fun p : 𝕜 × E ↦ p.1 • p.2) ⁻¹' V ∈ 𝓝 ((0 : 𝕜), (0 : E)) :=
      hcont.preimage_mem_nhds (by simpa using hV)
    rw [nhds_prod_eq, Filter.mem_prod_iff] at hmem
    rcases hmem with ⟨U, hU, W, hW, hUW⟩
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.mem_nhds_iff.mp hU
    obtain ⟨R, hR_pos, hR⟩ := (hS W hW).exists_pos
    rw [absorbs_iff_norm]
    refine ⟨2 * R / δ, fun c hc x hx ↦ ?_⟩
    have hc_pos : 0 < ‖c‖ := lt_of_lt_of_le (by positivity) hc
    have hc_ne : c ≠ 0 := norm_ne_zero_iff.mp hc_pos.ne'
    have hmemR : x ∈ R • W := hR R (by rw [Real.norm_of_nonneg hR_pos.le]) hx
    rcases hmemR with ⟨w, hwW, rfl⟩
    have hinv_mem : (c⁻¹ * (R : 𝕜)) ∈ U := by
      apply hδ
      rw [Metric.mem_ball, dist_zero_right, norm_mul, norm_inv, RCLike.norm_ofReal,
        abs_of_pos hR_pos, inv_mul_eq_div]
      have hmul : 2 * R ≤ ‖c‖ * δ := (div_le_iff₀ hδ_pos).mp hc
      have h1 : R / ‖c‖ ≤ δ / 2 := (div_le_div_iff₀ hc_pos two_pos).mpr (by linarith)
      linarith
    have hsmul_V : (c⁻¹ * (R : 𝕜)) • w ∈ V := hUW (mk_mem_prod hinv_mem hwW)
    refine ⟨(c⁻¹ * (R : 𝕜)) • w, hsmul_V, ?_⟩
    dsimp only
    rw [← smul_assoc, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hc_ne, one_mul,
      RCLike.real_smul_eq_coe_smul (K := 𝕜)]

end Bornology

/-! ### Quasi-complete locally convex spaces (extending Mathlib's `QuasiCompleteSpace`) -/

section QuasiCompleteBasic

/-- Quasi-completeness over `[RCLike 𝕜]` is equivalent to quasi-completeness over `ℝ`. -/
theorem quasiCompleteSpace_iff_real {𝕜 E : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E]
    [Module ℝ E] [IsScalarTower ℝ 𝕜 E] [UniformSpace E] [ContinuousSMul 𝕜 E] :
    QuasiCompleteSpace 𝕜 E ↔ QuasiCompleteSpace ℝ E := by
  constructor
  · intro h
    exact ⟨fun _ hb hc ↦ h.quasiComplete (Bornology.isVonNBounded_iff_real.mpr hb) hc⟩
  · intro h
    exact ⟨fun _ hb hc ↦ h.quasiComplete (Bornology.isVonNBounded_iff_real.mp hb) hc⟩

variable {𝕜 E : Type*} [NormedField 𝕜] [AddCommGroup E] [Module 𝕜 E] [UniformSpace E]

/-- The closure of a von Neumann bounded subset in a uniform additive TVS is von Neumann
bounded. -/
private lemma isVonNBounded_closure_of_isUniformAddGroup [IsUniformAddGroup E] [ContinuousSMul 𝕜 E]
    {S : Set E} (hS : IsVonNBounded 𝕜 S) : IsVonNBounded 𝕜 (closure S) := by
  rw [isVonNBounded_iff] at hS ⊢
  intro V hV
  obtain ⟨K, hK_nhds, hK_closed, hKV⟩ := exists_mem_nhds_isClosed_subset hV
  obtain ⟨r, hr_pos, hr⟩ := (hS K hK_nhds).exists_pos
  rw [absorbs_iff_norm]
  refine ⟨r, fun c hc ↦ ?_⟩
  have hc_ne : c ≠ 0 := norm_ne_zero_iff.mp (lt_of_lt_of_le hr_pos hc).ne'
  have hcl_sub : closure S ⊆ c • K :=
    closure_minimal (hr c hc) ((Homeomorph.smulOfNeZero c hc_ne).isClosedMap K hK_closed)
  exact hcl_sub.trans (smul_set_mono hKV)

/-- In a quasi-complete uniform TVS, every Cauchy filter that contains a von Neumann bounded set
converges to a point of the closure of that set. -/
theorem QuasiCompleteSpace.exists_tendsto_of_cauchy_of_isVonNBounded [QuasiCompleteSpace 𝕜 E]
    [IsUniformAddGroup E] [ContinuousSMul 𝕜 E] {f : Filter E} (hf : Cauchy f)
    {S : Set E} (hS_mem : S ∈ f) (hS_bdd : IsVonNBounded 𝕜 S) :
    ∃ x ∈ closure S, f ≤ 𝓝 x := by
  have hcl_bdd : IsVonNBounded 𝕜 (closure S) := isVonNBounded_closure_of_isUniformAddGroup hS_bdd
  have hcl_comp : IsComplete (closure S) :=
    QuasiCompleteSpace.quasiComplete hcl_bdd isClosed_closure
  exact hcl_comp f hf (Filter.le_principal_iff.mpr (Filter.mem_of_superset hS_mem subset_closure))

/-- A uniform TVS is quasi-complete if and only if every Cauchy filter containing a von Neumann
bounded set converges in `E`. -/
theorem quasiCompleteSpace_iff_cauchy_isVonNBounded [IsUniformAddGroup E] [ContinuousSMul 𝕜 E] :
    QuasiCompleteSpace 𝕜 E ↔
      ∀ f : Filter E, Cauchy f → (∃ S ∈ f, IsVonNBounded 𝕜 S) → ∃ x : E, f ≤ 𝓝 x := by
  constructor
  · intro h f hf ⟨S, hS_mem, hS_bdd⟩
    obtain ⟨x, _, hx⟩ :=
      QuasiCompleteSpace.exists_tendsto_of_cauchy_of_isVonNBounded (𝕜 := 𝕜) hf hS_mem hS_bdd
    exact ⟨x, hx⟩
  · intro h
    refine ⟨fun B hB_bdd hB_closed f hf hfB ↦ ?_⟩
    have hB_mem : B ∈ f := Filter.le_principal_iff.mp hfB
    obtain ⟨x, hx⟩ := h f hf ⟨B, hB_mem, hB_bdd⟩
    have : f.NeBot := hf.1
    have hxB : x ∈ B := hB_closed.mem_of_tendsto hx hB_mem
    exact ⟨x, hxB, hx⟩

/-- Every Cauchy sequence in a quasi-complete uniform TVS converges. -/
theorem QuasiCompleteSpace.cauchySeq_tendsto [QuasiCompleteSpace 𝕜 E]
    [IsUniformAddGroup E] [ContinuousSMul 𝕜 E] {u : ℕ → E} (hu : CauchySeq u) :
    ∃ x : E, Tendsto u atTop (𝓝 x) := by
  have hrange_bdd : IsVonNBounded 𝕜 (Set.range u) := hu.totallyBounded_range.isVonNBounded 𝕜
  have hmem : Set.range u ∈ Filter.map u atTop :=
    Filter.mem_map.mpr (Eventually.of_forall Set.mem_range_self)
  obtain ⟨x, _, hx⟩ :=
    QuasiCompleteSpace.exists_tendsto_of_cauchy_of_isVonNBounded (𝕜 := 𝕜) hu hmem hrange_bdd
  exact ⟨x, hx⟩

/-- Every quasi-complete uniform real TVS is a `ConvenientSpace` (every closed bounded disk is a
Banach disk). -/
theorem QuasiCompleteSpace.toConvenientSpace {F : Type*} [AddCommGroup F] [Module ℝ F]
    [UniformSpace F] [IsUniformAddGroup F] [ContinuousSMul ℝ F] [QuasiCompleteSpace ℝ F] :
    ConvenientSpace F :=
  ConvenientSpace.of_seqComplete fun _ hu ↦ QuasiCompleteSpace.cauchySeq_tendsto (𝕜 := ℝ) hu

/-- A closed submodule of a quasi-complete uniform TVS is quasi-complete. -/
theorem QuasiCompleteSpace.submodule_of_isClosed [QuasiCompleteSpace 𝕜 E]
    {S : Submodule 𝕜 E} (hS : IsClosed (S : Set E)) : QuasiCompleteSpace 𝕜 S := by
  refine ⟨fun B hB_bdd hB_closed ↦ ?_⟩
  have himg_closed : IsClosed ((Subtype.val : S → E) '' B) :=
    hS.isClosedEmbedding_subtypeVal.isClosedMap B hB_closed
  have himg_bdd : IsVonNBounded 𝕜 ((Subtype.val : S → E) '' B) :=
    hB_bdd.image (S.subtypeL)
  have himg_comp : IsComplete ((Subtype.val : S → E) '' B) :=
    QuasiCompleteSpace.quasiComplete himg_bdd himg_closed
  intro f hf hfB
  have hf' : Cauchy (Filter.map (Subtype.val : S → E) f) :=
    hf.map uniformContinuous_subtype_val
  have hfB' : Filter.map (Subtype.val : S → E) f ≤ 𝓟 ((Subtype.val : S → E) '' B) :=
    Filter.map_mono hfB |>.trans (by simp [Filter.map_principal])
  obtain ⟨x, hx_img, hx_lim⟩ := himg_comp _ hf' hfB'
  rcases hx_img with ⟨y, hyB, rfl⟩
  refine ⟨y, hyB, ?_⟩
  rw [nhds_subtype_eq_comap]
  exact Filter.map_le_iff_le_comap.mp hx_lim

end QuasiCompleteBasic

section QuasiCompletePermanence

/-- The product of two quasi-complete uniform TVSs is quasi-complete. -/
theorem QuasiCompleteSpace.prod {𝕜 E F : Type*} [NormedField 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [UniformSpace E]
    [IsUniformAddGroup E] [ContinuousSMul 𝕜 E] [QuasiCompleteSpace 𝕜 E]
    [AddCommGroup F] [Module 𝕜 F] [UniformSpace F]
    [IsUniformAddGroup F] [ContinuousSMul 𝕜 F] [QuasiCompleteSpace 𝕜 F] :
    QuasiCompleteSpace 𝕜 (E × F) := by
  rw [quasiCompleteSpace_iff_cauchy_isVonNBounded]
  intro f hf ⟨S, hS_mem, hS_bdd⟩
  have hf1 : Cauchy (Filter.map Prod.fst f) := hf.map uniformContinuous_fst
  have hf2 : Cauchy (Filter.map Prod.snd f) := hf.map uniformContinuous_snd
  have h1_mem : Prod.fst '' S ∈ Filter.map Prod.fst f := Filter.image_mem_map hS_mem
  have h2_mem : Prod.snd '' S ∈ Filter.map Prod.snd f := Filter.image_mem_map hS_mem
  have h1_bdd : IsVonNBounded 𝕜 (Prod.fst '' S) :=
    hS_bdd.image (ContinuousLinearMap.fst 𝕜 E F)
  have h2_bdd : IsVonNBounded 𝕜 (Prod.snd '' S) :=
    hS_bdd.image (ContinuousLinearMap.snd 𝕜 E F)
  obtain ⟨x, _, hx⟩ :=
    QuasiCompleteSpace.exists_tendsto_of_cauchy_of_isVonNBounded (𝕜 := 𝕜) hf1 h1_mem h1_bdd
  obtain ⟨y, _, hy⟩ :=
    QuasiCompleteSpace.exists_tendsto_of_cauchy_of_isVonNBounded (𝕜 := 𝕜) hf2 h2_mem h2_bdd
  exact ⟨(x, y), by rw [nhds_prod_eq]; exact Filter.le_prod.mpr ⟨hx, hy⟩⟩

/-- An arbitrary product of quasi-complete uniform TVSs is quasi-complete. -/
theorem QuasiCompleteSpace.pi {𝕜 ι : Type*} {E : ι → Type*} [NormedField 𝕜]
    [∀ i, AddCommGroup (E i)] [∀ i, Module 𝕜 (E i)] [∀ i, UniformSpace (E i)]
    [∀ i, IsUniformAddGroup (E i)] [∀ i, ContinuousSMul 𝕜 (E i)]
    [∀ i, QuasiCompleteSpace 𝕜 (E i)] :
    QuasiCompleteSpace 𝕜 (∀ i, E i) := by
  rw [quasiCompleteSpace_iff_cauchy_isVonNBounded]
  intro f hf ⟨S, hS_mem, hS_bdd⟩
  have hcoord : ∀ i : ι, ∃ x : E i, Filter.map (Function.eval i) f ≤ 𝓝 x := fun i ↦ by
    have hfi : Cauchy (Filter.map (Function.eval i) f) :=
      hf.map (uniformContinuous_pi.mp uniformContinuous_id i)
    have hmi : Function.eval i '' S ∈ Filter.map (Function.eval i) f := Filter.image_mem_map hS_mem
    have hbi : IsVonNBounded 𝕜 (Function.eval i '' S) :=
      hS_bdd.image (ContinuousLinearMap.proj (R := 𝕜) i)
    obtain ⟨x, _, hx⟩ :=
      QuasiCompleteSpace.exists_tendsto_of_cauchy_of_isVonNBounded (𝕜 := 𝕜) hfi hmi hbi
    exact ⟨x, hx⟩
  choose x hx using hcoord
  refine ⟨x, ?_⟩
  rw [nhds_pi, Filter.le_pi]
  intro i
  exact hx i

end QuasiCompletePermanence

/-! ### Concrete non-normable Fréchet positive witness and separation witness -/

section QuasiCompleteWitnesses

/-- The sequence space `ℕ → ℂ` (a genuine infinite-dimensional non-normable Fréchet space) is
quasi-complete over `ℂ`. -/
theorem quasiCompleteSpace_nat_fun_complex : QuasiCompleteSpace ℂ (ℕ → ℂ) :=
  inferInstance

/-- The incomplete normed subspace `finitelySupportedLp2` is not quasi-complete, demonstrating
that `QuasiCompleteSpace` is a strictly nontrivial completeness condition. -/
theorem not_quasiCompleteSpace_finitelySupportedLp2 :
    ¬ QuasiCompleteSpace ℝ finitelySupportedLp2 := fun _ ↦
  not_convenientSpace_finitelySupportedLp2.2.2.2
    (QuasiCompleteSpace.toConvenientSpace (F := finitelySupportedLp2))

end QuasiCompleteWitnesses
