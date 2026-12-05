module

public import PaperLib.Analysis.OperatorIdeal.LipschitzIdeal
public import Mathlib.Analysis.Normed.Group.Quotient
public import Mathlib.Analysis.Normed.Module.DoubleDual
public import Mathlib.Analysis.Normed.Operator.NormedSpace
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.Logic.Small.Defs
import Mathlib.Logic.Small.Basic
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Quotient
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Restrict
import TauCeti.Analysis.Normed.Module.Dual.Basic
import TauCeti.Analysis.Normed.Module.Dual.Functoriality
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.Basic
import TauCeti.Analysis.Normed.Module.Quotient
import TauCeti.Analysis.Normed.Operator.Basic

/-!
# Maximal Gauges, Regularity, and Ultrastability of Banach Lipschitz Ideals

Finite-dimensional subspace embeddings (`FinSubspace`), closed cofinite-dimensional quotient
projections (`CofinSubspace`), universe-small bidual realization (`SmallDoubleDual`), regularity,
ultrastability, maximal gauges, and the Albarracín–Turco (2024) maximality and regularity
theorems for Banach Lipschitz ideals.

## Main declarations

* `NormedSpace.FinSubspace`, `NormedSpace.CofinSubspace`, `NormedSpace.SmallDoubleDual`:
  finite-dimensional subspaces, cofinite-dimensional quotients, and universe-small biduals.
* `NormedSpace.BanachLipschitzIdeal.IsRegular`, `IsUltrastable`, `maxEnorm`, `IsMaximal`:
  regularity, ultrastability, maximal gauges, and maximality.
* `NormedSpace.BanachLipschitzIdeal.IsMaximal.isRegular`,
  `NormedSpace.BanachLipschitzIdeal.isMaximal_of_isRegular_of_isUltrastable`: Albarracín–Turco
  regularity and maximality theorems.
-/

public section

noncomputable section

open Filter Metric Set Topology
open scoped BigOperators ENNReal NNReal

universe u v w

namespace NormedSpace

private lemma enorm_clm_le_one {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]
    {T : E →L[𝕜] F} (h : ‖T‖ ≤ 1) : ‖T‖ₑ ≤ 1 := by
  rw [← _root_.ofReal_norm]; exact ENNReal.ofReal_le_one.mpr h

/-! ### 4. Finite/Cofinite Subspaces, Regularity, Ultrastability, and Maximal Hull -/

section Subspaces

/-- Finite-dimensional `𝕜`-linear subspace of `X` (`FIN(X)`). -/
structure FinSubspace (𝕜 : Type*) [DivisionRing 𝕜] (X : Type v)
    [AddCommGroup X] [Module 𝕜 X] : Type v where
  /-- Underlying `𝕜`-submodule of `X`. -/
  carrier : Submodule 𝕜 X
  /-- Finite-dimensionality witness for `carrier`. -/
  finiteDimensional : FiniteDimensional 𝕜 carrier

namespace FinSubspace

variable {𝕜 : Type*} [RCLike 𝕜] {X : Type v} [NormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- The normed finite-dimensional subspace carrier `Z.carrier` in `Type v`. -/
abbrev Space (Z : FinSubspace 𝕜 X) : Type v := Z.carrier

instance instFiniteDimensionalSpace (Z : FinSubspace 𝕜 X) : FiniteDimensional 𝕜 Z.Space :=
  Z.finiteDimensional

instance instCompleteSpaceSpace (Z : FinSubspace 𝕜 X) : CompleteSpace Z.Space :=
  FiniteDimensional.completeSpace 𝕜 Z.Space

/-- Isometric inclusion `ι_Z : Z.Space →L[𝕜] X`. -/
def incl (Z : FinSubspace 𝕜 X) : Z.Space →L[𝕜] X := Z.carrier.subtypeL

@[simp] theorem incl_apply (Z : FinSubspace 𝕜 X) (x : Z.Space) : Z.incl x = (x : X) := by rfl

theorem norm_incl_apply (Z : FinSubspace 𝕜 X) (x : Z.Space) : ‖Z.incl x‖ = ‖x‖ := by
  simp [incl_apply]

theorem norm_incl_le (Z : FinSubspace 𝕜 X) : ‖Z.incl‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by simp [incl_apply]

/-- Finite-dimensional span of a finite subset `s : Finset X`. -/
def spanFinset (s : Finset X) : FinSubspace 𝕜 X :=
  ⟨Submodule.span 𝕜 (s : Set X), FiniteDimensional.span_of_finite 𝕜 s.finite_toSet⟩

theorem mem_spanFinset {s : Finset X} {x : X} (hx : x ∈ s) :
    x ∈ (spanFinset (𝕜 := 𝕜) s).carrier := Submodule.subset_span hx

/-- Join `Z₁ ⊔ Z₂` of two finite-dimensional subspaces. -/
def sup (Z₁ Z₂ : FinSubspace 𝕜 X) : FinSubspace 𝕜 X where
  carrier := Z₁.carrier ⊔ Z₂.carrier
  finiteDimensional := by
    have := Z₁.finiteDimensional; have := Z₂.finiteDimensional
    let φ : Z₁.carrier × Z₂.carrier →ₗ[𝕜] X := Z₁.carrier.subtype.coprod Z₂.carrier.subtype
    have hrange : LinearMap.range φ = Z₁.carrier ⊔ Z₂.carrier := by
      rw [LinearMap.range_coprod, Submodule.range_subtype, Submodule.range_subtype]
    have : Module.Finite 𝕜 (LinearMap.range φ) := Module.Finite.range φ
    exact hrange ▸ inferInstance

/-- Image of `Z` under a continuous linear map `B : X₀ →L[𝕜] X`. -/
def map {X₀ : Type*} [NormedAddCommGroup X₀] [NormedSpace 𝕜 X₀]
    (B : X₀ →L[𝕜] X) (Z : FinSubspace 𝕜 X₀) : FinSubspace 𝕜 X :=
  ⟨Z.carrier.map B.toLinearMap,
    by have := Z.finiteDimensional; exact Module.Finite.map Z.carrier B.toLinearMap⟩

end FinSubspace

/-- Closed cofinite-dimensional `𝕜`-linear subspace of `E` (`COFIN(E)`). -/
structure CofinSubspace (𝕜 : Type*) [NormedField 𝕜] (E : Type v)
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] : Type v where
  /-- Underlying `𝕜`-submodule of `E`. -/
  carrier : Submodule 𝕜 E
  /-- Closedness of `carrier` in `E`. -/
  isClosed : IsClosed (carrier : Set E)
  /-- Finite-dimensionality of the quotient `E ⧸ carrier`. -/
  finiteDimensional_quotient : FiniteDimensional 𝕜 (E ⧸ carrier)

private lemma cofin_finDim_ker {𝕜 E G : Type*} [DivisionRing 𝕜] [AddCommGroup E] [Module 𝕜 E]
    [AddCommGroup G] [Module 𝕜 G] [FiniteDimensional 𝕜 G] (ψ : E →ₗ[𝕜] G) {Y : Submodule 𝕜 E}
    (hker : LinearMap.ker ψ = Y) : FiniteDimensional 𝕜 (E ⧸ Y) := by
  have : FiniteDimensional 𝕜 (E ⧸ LinearMap.ker ψ) := (ψ.quotKerEquivRange).symm.finiteDimensional
  rwa [hker] at this

namespace CofinSubspace

variable {𝕜 : Type*} [RCLike 𝕜] {E : Type v} [NormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- The normed finite-dimensional quotient `E ⧸ Y.carrier` in `Type v`. -/
abbrev Quot (Y : CofinSubspace 𝕜 E) : Type v := E ⧸ Y.carrier

instance instNormedAddCommGroupQuot (Y : CofinSubspace 𝕜 E) : NormedAddCommGroup Y.Quot :=
  have : IsClosed (Y.carrier : Set E) := Y.isClosed
  inferInstanceAs <| NormedAddCommGroup (E ⧸ Y.carrier)

instance instNormedSpaceQuot (Y : CofinSubspace 𝕜 E) : NormedSpace 𝕜 Y.Quot :=
  have : IsClosed (Y.carrier : Set E) := Y.isClosed
  inferInstanceAs <| NormedSpace 𝕜 (E ⧸ Y.carrier)

instance instFiniteDimensionalQuot (Y : CofinSubspace 𝕜 E) : FiniteDimensional 𝕜 Y.Quot :=
  Y.finiteDimensional_quotient

instance instCompleteSpaceQuot (Y : CofinSubspace 𝕜 E) : CompleteSpace Y.Quot :=
  FiniteDimensional.completeSpace 𝕜 Y.Quot

/-- Contractive quotient projection `q_Y : E →L[𝕜] Y.Quot`. -/
def quotProj (Y : CofinSubspace 𝕜 E) : E →L[𝕜] Y.Quot :=
  have : IsClosed (Y.carrier : Set E) := Y.isClosed; Y.carrier.mkQL

@[simp] theorem quotProj_apply (Y : CofinSubspace 𝕜 E) (y : E) :
    Y.quotProj y = (Y.carrier.mkQ y : Y.Quot) := by rfl

theorem norm_quotProj_le (Y : CofinSubspace 𝕜 E) : ‖Y.quotProj‖ ≤ 1 := by
  have : IsClosed (Y.carrier : Set E) := Y.isClosed; exact Y.carrier.norm_mkQL_le

/-- Common kernel of a finite set of continuous linear functionals on `E`. -/
def ofFinsetDual (t : Finset (StrongDual 𝕜 E)) : CofinSubspace 𝕜 E where
  carrier := ⨅ φ ∈ t, LinearMap.ker (φ : StrongDual 𝕜 E).toLinearMap
  isClosed := by
    rw [Submodule.coe_iInf]; exact isClosed_iInter fun φ ↦ by
      rw [Submodule.coe_iInf]; exact isClosed_iInter fun _ ↦ φ.isClosed_ker
  finiteDimensional_quotient :=
    cofin_finDim_ker (LinearMap.pi fun φ : t ↦ (φ.1 : StrongDual 𝕜 E).toLinearMap)
      (by ext x; simp [Submodule.mem_iInf, funext_iff])

/-- Intersection `Y₁ ⊓ Y₂` of two closed cofinite-dimensional subspaces. -/
def inf (Y₁ Y₂ : CofinSubspace 𝕜 E) : CofinSubspace 𝕜 E where
  carrier := Y₁.carrier ⊓ Y₂.carrier
  isClosed := Y₁.isClosed.inter Y₂.isClosed
  finiteDimensional_quotient := by
    have := Y₁.finiteDimensional_quotient; have := Y₂.finiteDimensional_quotient
    exact cofin_finDim_ker (Y₁.carrier.mkQ.prod Y₂.carrier.mkQ) (by ext x; simp)

/-- Preimage of `Y` under a continuous linear map `T : E →L[𝕜] E₀`. -/
def comap {E₀ : Type*} [NormedAddCommGroup E₀] [NormedSpace 𝕜 E₀]
    (T : E →L[𝕜] E₀) (Y : CofinSubspace 𝕜 E₀) : CofinSubspace 𝕜 E where
  carrier := Y.carrier.comap T.toLinearMap
  isClosed := Y.isClosed.preimage T.continuous
  finiteDimensional_quotient := by
    have := Y.finiteDimensional_quotient
    exact cofin_finDim_ker (Y.carrier.mkQ.comp T.toLinearMap) (by ext x; simp)

/-- The whole space `⊤` as a closed cofinite-dimensional subspace. -/
def top : CofinSubspace 𝕜 E := ⟨⊤, isClosed_univ, inferInstance⟩

end CofinSubspace

private lemma mem_ker_of_le_ofFinsetDual {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] {Y : Submodule 𝕜 E} {t : Finset (StrongDual 𝕜 E)}
    (h : Y ≤ (CofinSubspace.ofFinsetDual t).carrier) {φ : StrongDual 𝕜 E} (hφ : φ ∈ t) :
    Y ≤ LinearMap.ker φ.toLinearMap := fun e he ↦ by
  have := h he; simp only [CofinSubspace.ofFinsetDual, Submodule.mem_iInf] at this; exact this φ hφ

end Subspaces

section SmallDoubleDual

private lemma small_rclike (𝕜 : Type u) [RCLike 𝕜] : Small.{v} 𝕜 :=
  small_of_injective (β := ℝ × ℝ) (f := fun c : 𝕜 ↦ (RCLike.re c, RCLike.im c)) fun _ _ h ↦
    RCLike.ext (congrArg Prod.fst h) (congrArg Prod.snd h)

theorem small_doubleDual (𝕜 : Type u) [RCLike 𝕜] (E : Type v)
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] : Small.{v} (StrongDual 𝕜 (StrongDual 𝕜 E)) := by
  have : Small.{v} 𝕜 := small_rclike.{u, v} 𝕜
  have : Small.{v} (StrongDual 𝕜 E) := small_of_injective (β := E → 𝕜) DFunLike.coe_injective
  exact small_of_injective (β := StrongDual 𝕜 E → 𝕜) DFunLike.coe_injective

/-- Universe-`v` representative of `StrongDual 𝕜 (StrongDual 𝕜 E)`. -/
structure SmallDoubleDual (𝕜 : Type u) [RCLike 𝕜] (E : Type v)
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] : Type v where
  private mk ::
  /-- Underlying shrunk element of `StrongDual 𝕜 (StrongDual 𝕜 E)`. -/
  raw : @Shrink.{v} (StrongDual 𝕜 (StrongDual 𝕜 E)) (small_doubleDual 𝕜 E)

namespace SmallDoubleDual

/-- Underlying equivalence `SmallDoubleDual 𝕜 E ≃ StrongDual 𝕜 (StrongDual 𝕜 E)`. -/
def rawEquiv (𝕜 : Type u) [RCLike 𝕜] (E : Type v) [SeminormedAddCommGroup E]
    [NormedSpace 𝕜 E] : SmallDoubleDual 𝕜 E ≃ StrongDual 𝕜 (StrongDual 𝕜 E) :=
  have : Small.{v} (StrongDual 𝕜 (StrongDual 𝕜 E)) := small_doubleDual 𝕜 E
  { toFun := fun x ↦ (equivShrink _).symm x.raw, invFun := fun Φ ↦ ⟨equivShrink _ Φ⟩,
    left_inv := fun ⟨_⟩ ↦ by simp, right_inv := fun _ ↦ by simp }

variable {𝕜 : Type u} [RCLike 𝕜] {E : Type v} [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]

instance instZero : Zero (SmallDoubleDual 𝕜 E) := ⟨(rawEquiv 𝕜 E).symm 0⟩

instance instAdd : Add (SmallDoubleDual 𝕜 E) :=
  ⟨fun x y ↦ (rawEquiv 𝕜 E).symm (rawEquiv 𝕜 E x + rawEquiv 𝕜 E y)⟩

instance instNeg : Neg (SmallDoubleDual 𝕜 E) := ⟨fun x ↦ (rawEquiv 𝕜 E).symm (-rawEquiv 𝕜 E x)⟩

instance instSub : Sub (SmallDoubleDual 𝕜 E) :=
  ⟨fun x y ↦ (rawEquiv 𝕜 E).symm (rawEquiv 𝕜 E x - rawEquiv 𝕜 E y)⟩

instance instSMulNat : SMul ℕ (SmallDoubleDual 𝕜 E) :=
  ⟨fun n x ↦ (rawEquiv 𝕜 E).symm (n • rawEquiv 𝕜 E x)⟩

instance instSMulInt : SMul ℤ (SmallDoubleDual 𝕜 E) :=
  ⟨fun z x ↦ (rawEquiv 𝕜 E).symm (z • rawEquiv 𝕜 E x)⟩

instance instSMul : SMul 𝕜 (SmallDoubleDual 𝕜 E) :=
  ⟨fun c x ↦ (rawEquiv 𝕜 E).symm (c • rawEquiv 𝕜 E x)⟩

noncomputable instance instAddCommGroup : AddCommGroup (SmallDoubleDual 𝕜 E) :=
  (rawEquiv 𝕜 E).injective.addCommGroup _ ((rawEquiv 𝕜 E).apply_symm_apply 0)
    (fun _ _ ↦ (rawEquiv 𝕜 E).apply_symm_apply _) (fun _ ↦ (rawEquiv 𝕜 E).apply_symm_apply _)
    (fun _ _ ↦ (rawEquiv 𝕜 E).apply_symm_apply _) (fun _ _ ↦ (rawEquiv 𝕜 E).apply_symm_apply _)
    (fun _ _ ↦ (rawEquiv 𝕜 E).apply_symm_apply _)

noncomputable instance instModule : Module 𝕜 (SmallDoubleDual 𝕜 E) :=
  (rawEquiv 𝕜 E).injective.module 𝕜
    ⟨⟨rawEquiv 𝕜 E, (rawEquiv 𝕜 E).apply_symm_apply 0⟩,
      fun _ _ ↦ (rawEquiv 𝕜 E).apply_symm_apply _⟩ fun _ _ ↦ (rawEquiv 𝕜 E).apply_symm_apply _

variable (𝕜 E) in
/-- Norm on `SmallDoubleDual 𝕜 E` as an `AddGroupNorm`. -/
noncomputable def addGroupNorm : AddGroupNorm (SmallDoubleDual 𝕜 E) where
  toFun x := ‖rawEquiv 𝕜 E x‖
  map_zero' := by change ‖rawEquiv 𝕜 E ((rawEquiv 𝕜 E).symm 0)‖ = 0; simp
  add_le' x y := by
    change ‖rawEquiv 𝕜 E ((rawEquiv 𝕜 E).symm _)‖ ≤ _
    rw [(rawEquiv 𝕜 E).apply_symm_apply]; exact norm_add_le _ _
  neg' x := by
    change ‖rawEquiv 𝕜 E ((rawEquiv 𝕜 E).symm _)‖ = _
    rw [(rawEquiv 𝕜 E).apply_symm_apply, norm_neg]
  eq_zero_of_map_eq_zero' x hx := by
    apply (rawEquiv 𝕜 E).injective; change rawEquiv 𝕜 E x = rawEquiv 𝕜 E ((rawEquiv 𝕜 E).symm 0)
    rw [(rawEquiv 𝕜 E).apply_symm_apply]; ext φ; simp only [zero_apply, ← norm_le_zero_iff]
    exact ((rawEquiv 𝕜 E x).le_opNorm φ).trans (by rw [hx, zero_mul])

noncomputable instance instNormedAddCommGroup : NormedAddCommGroup (SmallDoubleDual 𝕜 E) :=
  (addGroupNorm 𝕜 E).toNormedAddCommGroup

noncomputable instance instNormedSpace : NormedSpace 𝕜 (SmallDoubleDual 𝕜 E) where
  norm_smul_le c x := by
    change ‖rawEquiv 𝕜 E ((rawEquiv 𝕜 E).symm (c • rawEquiv 𝕜 E x))‖ ≤ ‖c‖ * ‖rawEquiv 𝕜 E x‖
    rw [(rawEquiv 𝕜 E).apply_symm_apply, norm_smul]

variable (𝕜 E) in
/-- Linear isometry equivalence `SmallDoubleDual 𝕜 E ≃ₗᵢ[𝕜] StrongDual 𝕜 (StrongDual 𝕜 E)`. -/
def equiv : SmallDoubleDual 𝕜 E ≃ₗᵢ[𝕜] StrongDual 𝕜 (StrongDual 𝕜 E) where
  toEquiv := rawEquiv 𝕜 E; map_add' _ _ := (rawEquiv 𝕜 E).apply_symm_apply _
  map_smul' _ _ := (rawEquiv 𝕜 E).apply_symm_apply _
  norm_map' x := by change ‖rawEquiv 𝕜 E x‖ = ‖rawEquiv 𝕜 E x‖; rfl

@[ext] theorem ext {x y : SmallDoubleDual 𝕜 E} (h : equiv 𝕜 E x = equiv 𝕜 E y) : x = y :=
  (equiv 𝕜 E).injective h

noncomputable instance instCompleteSpace : CompleteSpace (SmallDoubleDual 𝕜 E) :=
  Metric.complete_of_cauchySeq_tendsto fun u hu ↦ by
    obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete
      ((equiv 𝕜 E).isometry.uniformContinuous.comp_cauchySeq hu)
    refine ⟨(equiv 𝕜 E).symm L, (((equiv 𝕜 E).symm.continuous.tendsto L).comp hL).congr fun n ↦
      (equiv 𝕜 E).symm_apply_apply (u n)⟩

end SmallDoubleDual

/-- Canonical isometric embedding `E →L[𝕜] SmallDoubleDual 𝕜 E` into the universe-`v` bidual. -/
def inclusionInSmallDoubleDual (𝕜 : Type u) [RCLike 𝕜] (E : Type v)
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] : E →L[𝕜] SmallDoubleDual 𝕜 E :=
  (SmallDoubleDual.equiv 𝕜 E).symm.toLinearIsometry.toContinuousLinearMap.comp
    (inclusionInDoubleDual 𝕜 E)

theorem inclusionInSmallDoubleDual_norm_le (𝕜 : Type u) [RCLike 𝕜] (E : Type v)
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] : ‖inclusionInSmallDoubleDual 𝕜 E‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by
    simpa [inclusionInSmallDoubleDual] using double_dual_bound 𝕜 E x

@[simp] theorem equiv_inclusionInSmallDoubleDual (𝕜 : Type u) [RCLike 𝕜] (E : Type v)
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] (x : E) :
    SmallDoubleDual.equiv 𝕜 E (inclusionInSmallDoubleDual 𝕜 E x) = inclusionInDoubleDual 𝕜 E x :=
  (SmallDoubleDual.equiv 𝕜 E).apply_symm_apply _

@[simp] theorem inclusionInSmallDoubleDual_norm_map (𝕜 : Type u) [RCLike 𝕜] (E : Type v)
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] (x : E) :
    ‖inclusionInSmallDoubleDual 𝕜 E x‖ = ‖x‖ := by
  rw [← (SmallDoubleDual.equiv 𝕜 E).norm_map, equiv_inclusionInSmallDoubleDual]
  exact (inclusionInDoubleDualLi 𝕜).norm_map x

end SmallDoubleDual

namespace BanachLipschitzIdeal

section Properties

variable {𝕜 : Type u} [RCLike 𝕜]

/-- **Regularity** of a Banach Lipschitz ideal: `𝒜.enorm f = 𝒜.enorm (j_E ∘ f)`. -/
def IsRegular (𝒜 : BanachLipschitzIdeal.{u, v} 𝕜) : Prop :=
  ∀ {X E : Type v} [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E] (f : PointedLipschitz X E),
    𝒜.enorm f = 𝒜.enorm ((inclusionInSmallDoubleDual 𝕜 E).toPointedLipschitz.comp f)

theorem isRegular_iff (𝒜 : BanachLipschitzIdeal.{u, v} 𝕜) :
    𝒜.IsRegular ↔
      ∀ {X E : Type v} [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
        [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E] (f : PointedLipschitz X E),
        (𝒜.enorm f < ∞ ↔
          𝒜.enorm ((inclusionInSmallDoubleDual 𝕜 E).toPointedLipschitz.comp f) < ∞) ∧
        𝒜.enorm f = 𝒜.enorm ((inclusionInSmallDoubleDual 𝕜 E).toPointedLipschitz.comp f) :=
  ⟨fun h _ _ _ _ _ _ _ _ f ↦ ⟨by rw [h f], h f⟩, fun h _ _ _ _ _ _ _ _ f ↦ (h f).2⟩

/-- Invariance under `inclusionInDoubleDual 𝕜 E` when `u ≤ v`. -/
theorem isRegular_iff_inclusionInDoubleDual (𝒜 : BanachLipschitzIdeal.{u, max u v} 𝕜) :
    𝒜.IsRegular ↔
      ∀ {X E : Type (max u v)} [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
        [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E] (f : PointedLipschitz X E),
        𝒜.enorm f = 𝒜.enorm ((inclusionInDoubleDual 𝕜 E).toPointedLipschitz.comp f) := by
  have he : ∀ {E : Type (max u v)} [NormedAddCommGroup E] [NormedSpace 𝕜 E],
      ‖(SmallDoubleDual.equiv 𝕜 E).toLinearIsometry.toContinuousLinearMap‖ₑ ≤ 1 := fun {E} _ _ ↦
    enorm_clm_le_one (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun _ ↦ by simp)
  have hes : ∀ {E : Type (max u v)} [NormedAddCommGroup E] [NormedSpace 𝕜 E],
      ‖(SmallDoubleDual.equiv 𝕜 E).symm.toLinearIsometry.toContinuousLinearMap‖ₑ ≤ 1 :=
    fun {E} _ _ ↦
      enorm_clm_le_one (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun _ ↦ by simp)
  refine ⟨fun h X E _ _ _ _ _ _ f ↦ ?_, fun h X E _ _ _ _ _ _ f ↦ ?_⟩
  · have h1 : (inclusionInDoubleDual 𝕜 E).toPointedLipschitz.comp f =
        (SmallDoubleDual.equiv 𝕜 E).toLinearIsometry.toContinuousLinearMap.toPointedLipschitz.comp
          ((inclusionInSmallDoubleDual 𝕜 E).toPointedLipschitz.comp f) := by
      ext x; simp [inclusionInSmallDoubleDual]
    have h2 : (inclusionInSmallDoubleDual 𝕜 E).toPointedLipschitz.comp f = (SmallDoubleDual.equiv
        𝕜 E).symm.toLinearIsometry.toContinuousLinearMap.toPointedLipschitz.comp
          ((inclusionInDoubleDual 𝕜 E).toPointedLipschitz.comp f) := by
      ext x; simp [inclusionInSmallDoubleDual]
    refine le_antisymm ?_ ?_
    · rw [h f, h2]; exact (𝒜.enorm_comp_left_le _ _).trans
        (by simpa using mul_le_mul_of_nonneg_right hes zero_le)
    · rw [h1]; exact (𝒜.enorm_comp_left_le _ _).trans
        (by simpa [← h f] using mul_le_mul_of_nonneg_right he zero_le)
  · have h1 : (inclusionInDoubleDual 𝕜 E).toPointedLipschitz.comp f =
        (SmallDoubleDual.equiv 𝕜 E).toLinearIsometry.toContinuousLinearMap.toPointedLipschitz.comp
          ((inclusionInSmallDoubleDual 𝕜 E).toPointedLipschitz.comp f) := by
      ext x; simp [inclusionInSmallDoubleDual]
    have hj : ‖inclusionInSmallDoubleDual 𝕜 E‖ₑ ≤ 1 :=
      enorm_clm_le_one (inclusionInSmallDoubleDual_norm_le 𝕜 E)
    refine le_antisymm ?_
      ((𝒜.enorm_comp_left_le _ _).trans (by simpa using mul_le_mul_of_nonneg_right hj zero_le))
    rw [h f, h1]; exact (𝒜.enorm_comp_left_le _ _).trans
      (by simpa using mul_le_mul_of_nonneg_right he zero_le)

/-- **Ultrastability** of a Banach Lipschitz ideal along ultrafilters on `I : Type v`. -/
def IsUltrastable (𝒜 : BanachLipschitzIdeal.{u, v} 𝕜) : Prop :=
  ∀ {I : Type v} (𝒰 : Ultrafilter I) {X E : I → Type v}
    [∀ i, NormedAddCommGroup (X i)] [∀ i, NormedSpace 𝕜 (X i)] [∀ i, CompleteSpace (X i)]
    [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace 𝕜 (E i)] [∀ i, CompleteSpace (E i)]
    (f : ∀ i, PointedLipschitz (X i) (E i)) (hf : BddAbove (Set.range fun i ↦ ‖f i‖)),
    𝒜.enorm (PointedLipschitz.ultraproduct 𝒰 f hf) ≤ ⨆ i, 𝒜.enorm (f i)

theorem isUltrastable_iff (𝒜 : BanachLipschitzIdeal.{u, v} 𝕜) :
    𝒜.IsUltrastable ↔
      ∀ {I : Type v} (𝒰 : Ultrafilter I) {X E : I → Type v}
        [∀ i, NormedAddCommGroup (X i)] [∀ i, NormedSpace 𝕜 (X i)] [∀ i, CompleteSpace (X i)]
        [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace 𝕜 (E i)] [∀ i, CompleteSpace (E i)]
        (f : ∀ i, PointedLipschitz (X i) (E i)) (hf : BddAbove (Set.range fun i ↦ ‖f i‖)),
        𝒜.enorm (PointedLipschitz.ultraproduct 𝒰 f hf) ≤ ⨆ i, 𝒜.enorm (f i) :=
  Iff.rfl

/-- Eventual ideal-norm bounds along `𝒰` pass to the ultraproduct for ultrastable ideals. -/
theorem IsUltrastable.enorm_ultraproduct_le_of_eventually {𝒜 : BanachLipschitzIdeal.{u, v} 𝕜}
    (hult : 𝒜.IsUltrastable) {I : Type v} (𝒰 : Ultrafilter I) {X E : I → Type v}
    [∀ i, NormedAddCommGroup (X i)] [∀ i, NormedSpace 𝕜 (X i)] [∀ i, CompleteSpace (X i)]
    [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace 𝕜 (E i)] [∀ i, CompleteSpace (E i)]
    (f : ∀ i, PointedLipschitz (X i) (E i)) (hf : BddAbove (Set.range fun i ↦ ‖f i‖))
    {C : ℝ≥0∞} (hC : ∀ᶠ i in (𝒰 : Filter I), 𝒜.enorm (f i) ≤ C) :
    𝒜.enorm (PointedLipschitz.ultraproduct 𝒰 f hf) ≤ C := by
  classical
  let g : ∀ i, PointedLipschitz (X i) (E i) := fun i ↦ if 𝒜.enorm (f i) ≤ C then f i else 0
  have hg_bdd : BddAbove (Set.range fun i ↦ ‖g i‖) := by
    obtain ⟨M, hM⟩ := hf
    refine ⟨max M 0, by rintro _ ⟨i, rfl⟩; dsimp [g]; split_ifs <;> simp [hM ⟨i, rfl⟩]⟩
  have heq : PointedLipschitz.ultraproduct 𝒰 f hf = PointedLipschitz.ultraproduct 𝒰 g hg_bdd := by
    ext z; refine BanachUltraproduct.induction_on z fun x ↦ ?_
    simp only [PointedLipschitz.ultraproduct_mk, BanachUltraproduct.mkOfBounded_def]
    exact BanachUltraproduct.mk_eq_of_eventuallyEq (hC.mono fun i hi ↦ by simp [g, hi])
  rw [heq]; refine (hult 𝒰 g hg_bdd).trans (iSup_le fun i ↦ ?_)
  by_cases hi : 𝒜.enorm (f i) ≤ C <;> simp [g, hi]

section MaxHullProps
variable {X E : Type v} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- Extended maximal-hull gauge `𝒜^{max}` over `FinSubspace 𝕜 X × CofinSubspace 𝕜 E`. -/
def maxEnorm (𝒜 : BanachLipschitzIdeal.{u, v} 𝕜) (f : PointedLipschitz X E) : ℝ≥0∞ :=
  ⨆ (Z : FinSubspace 𝕜 X) (Y : CofinSubspace 𝕜 E),
    𝒜.enorm (Y.quotProj.toPointedLipschitz.comp (f.comp Z.incl.toPointedLipschitz))

theorem maxEnorm_def (𝒜 : BanachLipschitzIdeal.{u, v} 𝕜) (f : PointedLipschitz X E) :
    𝒜.maxEnorm f = ⨆ (Z : FinSubspace 𝕜 X) (Y : CofinSubspace 𝕜 E),
      𝒜.enorm (Y.quotProj.toPointedLipschitz.comp (f.comp Z.incl.toPointedLipschitz)) := by rfl

private lemma enorm_restrict_le_maxEnorm (𝒜 : BanachLipschitzIdeal.{u, v} 𝕜)
    (f : PointedLipschitz X E) (Z : FinSubspace 𝕜 X) (Y : CofinSubspace 𝕜 E) :
    𝒜.enorm (Y.quotProj.toPointedLipschitz.comp (f.comp Z.incl.toPointedLipschitz)) ≤
      𝒜.maxEnorm f :=
  le_iSup₂ (f := fun (Z' : FinSubspace 𝕜 X) (Y' : CofinSubspace 𝕜 E) ↦
    𝒜.enorm (Y'.quotProj.toPointedLipschitz.comp (f.comp Z'.incl.toPointedLipschitz))) Z Y

theorem maxEnorm_le_enorm (𝒜 : BanachLipschitzIdeal.{u, v} 𝕜) [CompleteSpace X] [CompleteSpace E]
    (f : PointedLipschitz X E) : 𝒜.maxEnorm f ≤ 𝒜.enorm f := by
  refine iSup₂_le fun Z Y ↦ ?_
  have hY : ‖Y.quotProj‖ₑ ≤ 1 := enorm_clm_le_one Y.norm_quotProj_le
  have hZ : ‖Z.incl.toPointedLipschitz‖ₑ ≤ 1 := by
    rw [← _root_.ofReal_norm, ContinuousLinearMap.norm_toPointedLipschitz]
    exact ENNReal.ofReal_le_one.mpr Z.norm_incl_le
  have hassoc : Y.quotProj.toPointedLipschitz.comp (f.comp Z.incl.toPointedLipschitz) =
      (Y.quotProj.toPointedLipschitz.comp f).comp Z.incl.toPointedLipschitz := by ext; simp
  rw [hassoc]; exact (𝒜.enorm_comp_le Y.quotProj f Z.incl.toPointedLipschitz).trans (by
    calc ‖Y.quotProj‖ₑ * 𝒜.enorm f * ‖Z.incl.toPointedLipschitz‖ₑ ≤ 1 * 𝒜.enorm f * 1 := by gcongr
      _ = 𝒜.enorm f := by rw [one_mul, mul_one])

end MaxHullProps

/-- On finite-dimensional domain and codomain, `maxEnorm` coincides with `𝒜.enorm`. -/
theorem enorm_eq_maxEnorm_of_finiteDimensional (𝒜 : BanachLipschitzIdeal.{u, v} 𝕜)
    {Z W : Type v} [NormedAddCommGroup Z] [NormedSpace 𝕜 Z] [CompleteSpace Z]
    [FiniteDimensional 𝕜 Z] [NormedAddCommGroup W] [NormedSpace 𝕜 W] [CompleteSpace W]
    [FiniteDimensional 𝕜 W] (g : PointedLipschitz Z W) : 𝒜.maxEnorm g = 𝒜.enorm g := by
  refine le_antisymm (𝒜.maxEnorm_le_enorm g) ?_
  let Z₀ : FinSubspace 𝕜 Z := ⟨⊤, inferInstance⟩
  let Y₀ : CofinSubspace 𝕜 W := ⟨⊥, isClosed_singleton, inferInstance⟩
  let ιZ : Z →L[𝕜] Z₀.Space :=
    { toFun := fun z ↦ ⟨z, trivial⟩, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl,
      cont := continuous_id.subtype_mk _ }
  have hcl : IsClosed (Y₀.carrier : Set W) := Y₀.isClosed
  have hker : Y₀.carrier ≤ LinearMap.ker (ContinuousLinearMap.id 𝕜 W).toLinearMap := by
    dsimp [Y₀]; simp
  let qY : Y₀.Quot →L[𝕜] W := Y₀.carrier.liftQL (ContinuousLinearMap.id 𝕜 W) hker
  have hιZ : ‖ιZ.toPointedLipschitz‖ₑ ≤ 1 := by
    rw [← _root_.ofReal_norm, ContinuousLinearMap.norm_toPointedLipschitz]
    exact ENNReal.ofReal_le_one.mpr
      (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z ↦ by simp [ιZ])
  have hqY : ‖qY‖ₑ ≤ 1 := by
    rw [← _root_.ofReal_norm]; exact ENNReal.ofReal_le_one.mpr
      ((Y₀.carrier.norm_liftQL_le _ hker).trans ContinuousLinearMap.norm_id_le)
  have hfac : g = (qY.toPointedLipschitz.comp
        (Y₀.quotProj.toPointedLipschitz.comp (g.comp Z₀.incl.toPointedLipschitz))).comp
      ιZ.toPointedLipschitz := by ext; simp [qY, ιZ, Z₀, CofinSubspace.quotProj]
  conv_lhs => rw [hfac]
  calc 𝒜.enorm ((qY.toPointedLipschitz.comp
          (Y₀.quotProj.toPointedLipschitz.comp (g.comp Z₀.incl.toPointedLipschitz))).comp
          ιZ.toPointedLipschitz)
      ≤ ‖qY‖ₑ * 𝒜.enorm (Y₀.quotProj.toPointedLipschitz.comp (g.comp Z₀.incl.toPointedLipschitz)) *
          ‖ιZ.toPointedLipschitz‖ₑ := 𝒜.enorm_comp_le qY _ ιZ.toPointedLipschitz
    _ ≤ 1 * 𝒜.maxEnorm g * 1 := by gcongr; exact 𝒜.enorm_restrict_le_maxEnorm g Z₀ Y₀
    _ = 𝒜.maxEnorm g := by rw [one_mul, mul_one]

/-- **Maximality** of a Banach Lipschitz ideal: `𝒜.enorm f = 𝒜.maxEnorm f` for all maps `f`. -/
def IsMaximal (𝒜 : BanachLipschitzIdeal.{u, v} 𝕜) : Prop :=
  ∀ {X E : Type v} [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E] (f : PointedLipschitz X E),
    𝒜.enorm f = 𝒜.maxEnorm f

theorem isMaximal_iff (𝒜 : BanachLipschitzIdeal.{u, v} 𝕜) :
    𝒜.IsMaximal ↔
      ∀ {X E : Type v} [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
        [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
        (f : PointedLipschitz X E), 𝒜.enorm f ≤ 𝒜.maxEnorm f :=
  ⟨fun h _ _ _ _ _ _ _ _ f ↦ (h f).le, fun h _ _ _ _ _ _ _ _ f ↦
    le_antisymm (h f) (𝒜.maxEnorm_le_enorm f)⟩

theorem IsMaximal.enorm_eq_maxEnorm {𝒜 : BanachLipschitzIdeal.{u, v} 𝕜} (hmax : 𝒜.IsMaximal)
    {X E : Type v} [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
    (f : PointedLipschitz X E) : 𝒜.enorm f = 𝒜.maxEnorm f := hmax f

private noncomputable def bidualQuotEquiv {E : Type v} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    (Y : CofinSubspace 𝕜 E) : Y.Quot ≃ₗᵢ[𝕜] SmallDoubleDual 𝕜 Y.Quot :=
  LinearIsometryEquiv.ofSurjective
    { toLinearMap := (inclusionInSmallDoubleDual 𝕜 Y.Quot).toLinearMap
      norm_map' := fun w ↦ by
        dsimp [inclusionInSmallDoubleDual]
        rw [(SmallDoubleDual.equiv 𝕜 Y.Quot).symm.norm_map]
        exact (inclusionInDoubleDualLi 𝕜).norm_map w }
    fun y ↦ by
      obtain ⟨w, hw⟩ := TauCeti.surjective_inclusionInDoubleDual_of_finiteDimensional
        (𝕜 := 𝕜) (E := Y.Quot) (SmallDoubleDual.equiv 𝕜 Y.Quot y)
      refine ⟨w, (SmallDoubleDual.equiv 𝕜 Y.Quot).injective ?_⟩
      change (SmallDoubleDual.equiv 𝕜 Y.Quot)
        ((SmallDoubleDual.equiv 𝕜 Y.Quot).symm (inclusionInDoubleDual 𝕜 Y.Quot w)) =
        SmallDoubleDual.equiv 𝕜 Y.Quot y
      rw [(SmallDoubleDual.equiv 𝕜 Y.Quot).apply_symm_apply, hw]

private noncomputable def bidualQuotProj {E : Type v} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    (Y : CofinSubspace 𝕜 E) : SmallDoubleDual 𝕜 E →L[𝕜] Y.Quot :=
  (bidualQuotEquiv Y).symm.toLinearIsometry.toContinuousLinearMap.comp
    ((SmallDoubleDual.equiv 𝕜 Y.Quot).symm.toLinearIsometry.toContinuousLinearMap.comp
      ((ContinuousLinearMap.precomp 𝕜 (ContinuousLinearMap.precomp 𝕜 Y.quotProj)).comp
        (SmallDoubleDual.equiv 𝕜 E).toLinearIsometry.toContinuousLinearMap))

private lemma norm_bidualQuotProj_le {E : Type v} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    (Y : CofinSubspace 𝕜 E) : ‖bidualQuotProj (𝕜 := 𝕜) Y‖ ≤ 1 := by
  have h1 : ‖(bidualQuotEquiv Y).symm.toLinearIsometry.toContinuousLinearMap‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun _ ↦ by simp
  have h2 : ‖(SmallDoubleDual.equiv 𝕜 Y.Quot).symm.toLinearIsometry.toContinuousLinearMap‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun _ ↦ by simp
  have h3 : ‖ContinuousLinearMap.precomp 𝕜 (ContinuousLinearMap.precomp 𝕜 Y.quotProj)‖ ≤ 1 :=
    (ContinuousLinearMap.norm_precomp_le _).trans
      ((ContinuousLinearMap.norm_precomp_le Y.quotProj).trans Y.norm_quotProj_le)
  have h4 : ‖(SmallDoubleDual.equiv 𝕜 E).toLinearIsometry.toContinuousLinearMap‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun _ ↦ by simp
  dsimp only [bidualQuotProj]
  calc ‖(bidualQuotEquiv Y).symm.toLinearIsometry.toContinuousLinearMap.comp
          ((SmallDoubleDual.equiv 𝕜 Y.Quot).symm.toLinearIsometry.toContinuousLinearMap.comp
            ((ContinuousLinearMap.precomp 𝕜 (ContinuousLinearMap.precomp 𝕜 Y.quotProj)).comp
              (SmallDoubleDual.equiv 𝕜 E).toLinearIsometry.toContinuousLinearMap))‖
      ≤ ‖(bidualQuotEquiv Y).symm.toLinearIsometry.toContinuousLinearMap‖ *
          ‖(SmallDoubleDual.equiv 𝕜 Y.Quot).symm.toLinearIsometry.toContinuousLinearMap.comp
            ((ContinuousLinearMap.precomp 𝕜 (ContinuousLinearMap.precomp 𝕜 Y.quotProj)).comp
              (SmallDoubleDual.equiv 𝕜 E).toLinearIsometry.toContinuousLinearMap)‖ :=
        ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ 1 * (1 * (1 * 1)) := by
        gcongr
        refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
        gcongr
        exact (ContinuousLinearMap.opNorm_comp_le _ _).trans (by gcongr)
    _ = 1 := by norm_num

private lemma bidualQuotProj_comp {E : Type v} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    (Y : CofinSubspace 𝕜 E) :
    (bidualQuotProj (𝕜 := 𝕜) Y).comp (inclusionInSmallDoubleDual 𝕜 E) = Y.quotProj := by
  ext e; apply (bidualQuotEquiv Y).injective
  change (bidualQuotEquiv Y) ((bidualQuotProj (𝕜 := 𝕜) Y) (inclusionInSmallDoubleDual 𝕜 E e)) =
    bidualQuotEquiv Y (Y.quotProj e)
  dsimp [bidualQuotProj]; rw [(bidualQuotEquiv Y).apply_symm_apply]
  apply (SmallDoubleDual.equiv 𝕜 Y.Quot).injective
  rw [(SmallDoubleDual.equiv 𝕜 Y.Quot).apply_symm_apply]
  have h1 : SmallDoubleDual.equiv 𝕜 E (inclusionInSmallDoubleDual 𝕜 E e) =
      inclusionInDoubleDual 𝕜 E e := (SmallDoubleDual.equiv 𝕜 E).apply_symm_apply _
  have h2 : SmallDoubleDual.equiv 𝕜 Y.Quot ((bidualQuotEquiv Y) (Y.quotProj e)) =
      inclusionInDoubleDual 𝕜 Y.Quot (Y.quotProj e) := by
    change SmallDoubleDual.equiv 𝕜 Y.Quot (inclusionInSmallDoubleDual 𝕜 Y.Quot (Y.quotProj e)) = _
    exact (SmallDoubleDual.equiv 𝕜 Y.Quot).apply_symm_apply _
  rw [h1, h2]
  exact congrArg (fun T : E →L[𝕜] StrongDual 𝕜 (StrongDual 𝕜 Y.Quot) ↦ T e)
    (ContinuousLinearMap.precomp_precomp_comp_inclusionInDoubleDual Y.quotProj)

/-- Every maximal Banach Lipschitz ideal is regular (Albarracín–Turco 2024). -/
theorem IsMaximal.isRegular {𝒜 : BanachLipschitzIdeal.{u, v} 𝕜} (hmax : 𝒜.IsMaximal) :
    𝒜.IsRegular := by
  rw [IsRegular]; intro X E _ _ _ _ _ _ f
  refine le_antisymm ?_ ?_
  · rw [hmax.enorm_eq_maxEnorm f]; refine iSup₂_le fun Z Y ↦ ?_
    let T : SmallDoubleDual 𝕜 E →L[𝕜] Y.Quot := bidualQuotProj Y
    have hT_norm : ‖T‖ₑ ≤ 1 := enorm_clm_le_one (norm_bidualQuotProj_le Y)
    have hTZ : ‖Z.incl.toPointedLipschitz‖ₑ ≤ 1 := by
      rw [← _root_.ofReal_norm, ContinuousLinearMap.norm_toPointedLipschitz]
      exact ENNReal.ofReal_le_one.mpr Z.norm_incl_le
    have hfac : Y.quotProj.toPointedLipschitz.comp (f.comp Z.incl.toPointedLipschitz) =
        (T.toPointedLipschitz.comp
          ((inclusionInSmallDoubleDual 𝕜 E).toPointedLipschitz.comp f)).comp
          Z.incl.toPointedLipschitz := by
      ext z; simp only [PointedLipschitz.comp_apply, ContinuousLinearMap.toPointedLipschitz_apply]
      rw [← ContinuousLinearMap.comp_apply (g := T), bidualQuotProj_comp]
    rw [hfac]
    calc 𝒜.enorm ((T.toPointedLipschitz.comp
            ((inclusionInSmallDoubleDual 𝕜 E).toPointedLipschitz.comp f)).comp
            Z.incl.toPointedLipschitz)
        ≤ ‖T‖ₑ * 𝒜.enorm ((inclusionInSmallDoubleDual 𝕜 E).toPointedLipschitz.comp f) *
            ‖Z.incl.toPointedLipschitz‖ₑ := 𝒜.enorm_comp_le T _ Z.incl.toPointedLipschitz
      _ ≤ 1 * 𝒜.enorm ((inclusionInSmallDoubleDual 𝕜 E).toPointedLipschitz.comp f) * 1 := by gcongr
      _ = 𝒜.enorm ((inclusionInSmallDoubleDual 𝕜 E).toPointedLipschitz.comp f) := by
        rw [one_mul, mul_one]
  · have hj : ‖inclusionInSmallDoubleDual 𝕜 E‖ₑ ≤ 1 :=
      enorm_clm_le_one (inclusionInSmallDoubleDual_norm_le 𝕜 E)
    exact (𝒜.enorm_comp_left_le (inclusionInSmallDoubleDual 𝕜 E) f).trans
      (by simpa using mul_le_mul_of_nonneg_right hj zero_le)

private def partLp {I : Type*} (p : 𝕜 → ℝ) (hp : ∀ c : 𝕜, ‖p c‖ ≤ ‖c‖)
    (g : I → 𝕜) (hg : BddAbove (Set.range fun i ↦ ‖g i‖)) : lp (fun _ : I ↦ ℝ) ∞ :=
  ⟨fun i ↦ p (g i), memℓp_infty ⟨max hg.some 0, by
    rintro _ ⟨i, rfl⟩; exact (hp (g i)).trans ((hg.some_mem ⟨i, rfl⟩).trans (le_max_left _ 0))⟩⟩

private noncomputable def ultralimitRCLike {I : Type*} (𝒰 : Ultrafilter I)
    (g : I → 𝕜) (hg : BddAbove (Set.range fun i ↦ ‖g i‖)) : 𝕜 :=
  ((BanachUltraproduct.ultrapowerRealEquiv 𝒰).symm
    (BanachUltraproduct.mk 𝒰 (partLp RCLike.re RCLike.norm_re_le_norm g hg)) : 𝕜) +
  ((BanachUltraproduct.ultrapowerRealEquiv 𝒰).symm
    (BanachUltraproduct.mk 𝒰 (partLp RCLike.im RCLike.norm_im_le_norm g hg)) : 𝕜) * RCLike.I

private lemma tendsto_ultralimitRCLike {I : Type*} (𝒰 : Ultrafilter I)
    (g : I → 𝕜) (hg : BddAbove (Set.range fun i ↦ ‖g i‖)) :
    Tendsto g (𝒰 : Filter I) (𝓝 (ultralimitRCLike 𝒰 g hg)) := by
  have hre := BanachUltraproduct.tendsto_ultrapowerRealEquiv_symm_mk 𝒰
    (partLp RCLike.re RCLike.norm_re_le_norm g hg)
  have him := BanachUltraproduct.tendsto_ultrapowerRealEquiv_symm_mk 𝒰
    (partLp RCLike.im RCLike.norm_im_le_norm g hg)
  have hsum := ((RCLike.continuous_ofReal (K := 𝕜)).tendsto _ |>.comp hre).add
    (((RCLike.continuous_ofReal (K := 𝕜)).tendsto _ |>.comp him).mul_const RCLike.I)
  rw [ultralimitRCLike]; convert hsum using 1; ext i; exact (RCLike.re_add_im (g i)).symm

private lemma ultralimitRCLike_eq_of_tendsto {I : Type*} {𝒰 : Ultrafilter I} {g : I → 𝕜}
    {hg : BddAbove (Set.range fun i ↦ ‖g i‖)} {L : 𝕜}
    (h : Tendsto g (𝒰 : Filter I) (𝓝 L)) : ultralimitRCLike 𝒰 g hg = L :=
  tendsto_nhds_unique (tendsto_ultralimitRCLike 𝒰 g hg) h

variable (𝕜) in
private def finCofinFilter (X E : Type v)
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [NormedAddCommGroup E] [NormedSpace 𝕜 E] :
    Filter (FinSubspace 𝕜 X × CofinSubspace 𝕜 E) :=
  ⨅ i₀ : FinSubspace 𝕜 X × CofinSubspace 𝕜 E,
    principal {i | i₀.1.carrier ≤ i.1.carrier ∧ i.2.carrier ≤ i₀.2.carrier}

variable (𝕜) in
private instance finCofinFilter_neBot (X E : Type v)
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [NormedAddCommGroup E] [NormedSpace 𝕜 E] :
    (finCofinFilter 𝕜 X E).NeBot :=
  have : Nonempty (FinSubspace 𝕜 X × CofinSubspace 𝕜 E) :=
    ⟨(⟨⊥, inferInstance⟩, CofinSubspace.top)⟩
  Filter.iInf_neBot_of_directed
    (fun a b ↦ ⟨(a.1.sup b.1, a.2.inf b.2),
      principal_mono.mpr fun _ hi ↦ ⟨le_sup_left.trans hi.1, hi.2.trans inf_le_left⟩,
      principal_mono.mpr fun _ hi ↦ ⟨le_sup_right.trans hi.1, hi.2.trans inf_le_right⟩⟩)
    fun i₀ ↦ principal_neBot_iff.mpr ⟨i₀, le_rfl, le_rfl⟩

variable (𝕜) in
private noncomputable def finCofinUltrafilter (X E : Type v)
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [NormedAddCommGroup E] [NormedSpace 𝕜 E] :
    Ultrafilter (FinSubspace 𝕜 X × CofinSubspace 𝕜 E) :=
  Ultrafilter.of (finCofinFilter 𝕜 X E)

private lemma finCofinUltrafilter_mem {X E : Type v} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] (Z₀ : FinSubspace 𝕜 X) (Y₀ : CofinSubspace 𝕜 E) :
    ∀ᶠ i in (finCofinUltrafilter 𝕜 X E : Filter (FinSubspace 𝕜 X × CofinSubspace 𝕜 E)),
      Z₀.carrier ≤ i.1.carrier ∧ i.2.carrier ≤ Y₀.carrier :=
  Ultrafilter.of_le (finCofinFilter 𝕜 X E) (mem_iInf_of_mem (Z₀, Y₀) (mem_principal_self _))

private noncomputable def finSubspaceEmbCoord {X E : Type v} [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    (x : X) (i : FinSubspace 𝕜 X × CofinSubspace 𝕜 E) : i.1.Space :=
  @dite _ (x ∈ i.1.carrier) (Classical.propDecidable _) (fun h ↦ ⟨x, h⟩) (fun _ ↦ 0)

private lemma memℓp_finSubspaceEmbCoord {X E : Type v} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] (x : X) :
    Memℓp (finSubspaceEmbCoord (𝕜 := 𝕜) (E := E) x) ∞ := by
  classical
  exact memℓp_infty ⟨‖x‖, by
    rintro _ ⟨i, rfl⟩; dsimp only [finSubspaceEmbCoord]; split_ifs <;> simp⟩

private noncomputable def finSubspaceEmbCLM {X E : Type v} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] :
    X →L[𝕜] BanachUltraproduct (finCofinUltrafilter 𝕜 X E) (fun i ↦ i.1.Space) :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ BanachUltraproduct.mkOfBounded (finCofinUltrafilter 𝕜 X E)
        (finSubspaceEmbCoord x) (memℓp_finSubspaceEmbCoord x)
      map_add' := fun x₁ x₂ ↦ by
        classical
        rw [← BanachUltraproduct.mkOfBounded_add, BanachUltraproduct.mkOfBounded_def,
          BanachUltraproduct.mkOfBounded_def]
        refine BanachUltraproduct.mk_eq_of_eventuallyEq
          ((finCofinUltrafilter_mem (FinSubspace.spanFinset {x₁, x₂}) CofinSubspace.top).mono
            fun i hi ↦ ?_)
        have hx₁ : x₁ ∈ i.1.carrier := hi.1 (Submodule.subset_span (by simp))
        have hx₂ : x₂ ∈ i.1.carrier := hi.1 (Submodule.subset_span (by simp))
        simp [finSubspaceEmbCoord, hx₁, hx₂, i.1.carrier.add_mem hx₁ hx₂]
      map_smul' := fun c x ↦ by
        classical
        rw [RingHom.id_apply, ← BanachUltraproduct.mkOfBounded_smul,
          BanachUltraproduct.mkOfBounded_def, BanachUltraproduct.mkOfBounded_def]
        refine BanachUltraproduct.mk_eq_of_eventuallyEq
          ((finCofinUltrafilter_mem (FinSubspace.spanFinset {x}) CofinSubspace.top).mono
            fun i hi ↦ ?_)
        have hx : x ∈ i.1.carrier := hi.1 (Submodule.subset_span (by simp))
        simp [finSubspaceEmbCoord, hx, i.1.carrier.smul_mem c hx] }
    1 fun x ↦ by
      classical
      rw [one_mul]; change ‖BanachUltraproduct.mkOfBounded _ _ _‖ ≤ ‖x‖
      rw [BanachUltraproduct.mkOfBounded_def]
      exact BanachUltraproduct.norm_mk_le_of_eventually (Eventually.of_forall fun i ↦ by
        dsimp only [finSubspaceEmbCoord]; split_ifs <;> simp)

private noncomputable def cofinQuotBidualCoord {X E : Type v} [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    (u : lp (fun i : FinSubspace 𝕜 X × CofinSubspace 𝕜 E ↦ i.2.Quot) ∞) (φ : StrongDual 𝕜 E)
    (i : FinSubspace 𝕜 X × CofinSubspace 𝕜 E) : 𝕜 :=
  have : IsClosed (i.2.carrier : Set E) := i.2.isClosed
  @dite _ (i.2.carrier ≤ LinearMap.ker φ.toLinearMap) (Classical.propDecidable _)
    (fun h ↦ (i.2.carrier.liftQL φ h) (u i)) (fun _ ↦ 0)

private lemma bddAbove_cofinQuotBidualCoord {X E : Type v} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    (u : lp (fun i : FinSubspace 𝕜 X × CofinSubspace 𝕜 E ↦ i.2.Quot) ∞) (φ : StrongDual 𝕜 E) :
    BddAbove (Set.range fun i ↦ ‖cofinQuotBidualCoord (X := X) u φ i‖) := by
  classical
  refine ⟨‖φ‖ * ‖u‖, ?_⟩
  rintro _ ⟨i, rfl⟩
  dsimp only [cofinQuotBidualCoord]; split_ifs with h
  · have : IsClosed (i.2.carrier : Set E) := i.2.isClosed
    exact ((i.2.carrier.liftQL φ h).le_opNorm (u i)).trans (mul_le_mul
      (i.2.carrier.norm_liftQL_le φ h) (lp.norm_apply_le_norm ENNReal.top_ne_zero u i)
      (norm_nonneg _) (norm_nonneg φ))
  · simp only [norm_zero]; positivity

private noncomputable def cofinQuotBidualSD {X E : Type v} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    (u : lp (fun i : FinSubspace 𝕜 X × CofinSubspace 𝕜 E ↦ i.2.Quot) ∞) :
    StrongDual 𝕜 (StrongDual 𝕜 E) :=
  LinearMap.mkContinuous
    { toFun := fun φ ↦ ultralimitRCLike (finCofinUltrafilter 𝕜 X E) (cofinQuotBidualCoord u φ)
        (bddAbove_cofinQuotBidualCoord u φ)
      map_add' := fun φ₁ φ₂ ↦ by
        classical
        let 𝒰 := finCofinUltrafilter 𝕜 X E
        refine ultralimitRCLike_eq_of_tendsto
          (((tendsto_ultralimitRCLike 𝒰 (cofinQuotBidualCoord u φ₁) _).add
            (tendsto_ultralimitRCLike 𝒰 (cofinQuotBidualCoord u φ₂) _)).congr' ?_)
        filter_upwards [finCofinUltrafilter_mem (X := X) ⟨⊥, inferInstance⟩
          (CofinSubspace.ofFinsetDual {φ₁, φ₂})] with i hi
        have hk₁ := mem_ker_of_le_ofFinsetDual hi.2 (by simp : φ₁ ∈ ({φ₁, φ₂} : Finset _))
        have hk₂ := mem_ker_of_le_ofFinsetDual hi.2 (by simp : φ₂ ∈ ({φ₁, φ₂} : Finset _))
        have hk₁₂ : i.2.carrier ≤ LinearMap.ker (φ₁ + φ₂).toLinearMap := fun e he ↦ by
          change φ₁ e + φ₂ e = 0
          rw [show φ₁ e = 0 from hk₁ he, show φ₂ e = 0 from hk₂ he, add_zero]
        simp only [cofinQuotBidualCoord, dite_eq_left_of_eq_true (eq_true hk₁),
          dite_eq_left_of_eq_true (eq_true hk₂), dite_eq_left_of_eq_true (eq_true hk₁₂)]
        induction (u i) using Submodule.Quotient.induction_on with | _ e => rfl
      map_smul' := fun c φ ↦ by
        classical
        let 𝒰 := finCofinUltrafilter 𝕜 X E
        refine ultralimitRCLike_eq_of_tendsto
          (((tendsto_ultralimitRCLike 𝒰 (cofinQuotBidualCoord u φ) _).const_smul c).congr' ?_)
        filter_upwards [finCofinUltrafilter_mem (X := X) ⟨⊥, inferInstance⟩
          (CofinSubspace.ofFinsetDual {φ})] with i hi
        have hk := mem_ker_of_le_ofFinsetDual hi.2 (Finset.mem_singleton_self φ)
        have hkc : i.2.carrier ≤ LinearMap.ker (c • φ).toLinearMap := fun e he ↦ by
          change c • φ e = 0; rw [show φ e = 0 from hk he, smul_zero]
        simp only [cofinQuotBidualCoord, dite_eq_left_of_eq_true (eq_true hk),
          dite_eq_left_of_eq_true (eq_true hkc)]
        induction (u i) using Submodule.Quotient.induction_on with | _ e => rfl }
    ‖BanachUltraproduct.mk (finCofinUltrafilter 𝕜 X E) u‖ fun φ ↦ by
      classical
      let 𝒰 := finCofinUltrafilter 𝕜 X E
      refine le_of_tendsto_of_tendsto (tendsto_ultralimitRCLike 𝒰 _ _).norm
        ((BanachUltraproduct.tendsto_norm u).mul_const ‖φ‖) ?_
      filter_upwards [finCofinUltrafilter_mem (X := X) ⟨⊥, inferInstance⟩
        (CofinSubspace.ofFinsetDual {φ})] with i hi
      have hker := mem_ker_of_le_ofFinsetDual hi.2 (Finset.mem_singleton_self φ)
      change ‖cofinQuotBidualCoord (X := X) u φ i‖ ≤ ‖u i‖ * ‖φ‖
      dsimp only [cofinQuotBidualCoord]; rw [dite_eq_left_of_eq_true (eq_true hker)]
      have : IsClosed (i.2.carrier : Set E) := i.2.isClosed
      exact ((i.2.carrier.liftQL φ hker).le_opNorm (u i)).trans
        ((mul_le_mul_of_nonneg_right (i.2.carrier.norm_liftQL_le φ hker) (norm_nonneg _)).trans_eq
          (mul_comm _ _))

private lemma cofinQuotBidualSD_apply {X E : Type v} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    (u : lp (fun i : FinSubspace 𝕜 X × CofinSubspace 𝕜 E ↦ i.2.Quot) ∞) (φ : StrongDual 𝕜 E) :
    cofinQuotBidualSD (𝕜 := 𝕜) (X := X) u φ =
      ultralimitRCLike (finCofinUltrafilter 𝕜 X E) (cofinQuotBidualCoord u φ)
        (bddAbove_cofinQuotBidualCoord u φ) := by
  dsimp only [cofinQuotBidualSD]; rw [LinearMap.mkContinuous_apply]; rfl

private lemma cofinQuotBidualSD_eq_of_mk_eq {X E : Type v} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    {u v : lp (fun i : FinSubspace 𝕜 X × CofinSubspace 𝕜 E ↦ i.2.Quot) ∞}
    (huv : BanachUltraproduct.mk (finCofinUltrafilter 𝕜 X E) u =
      BanachUltraproduct.mk (finCofinUltrafilter 𝕜 X E) v) :
    cofinQuotBidualSD (𝕜 := 𝕜) (X := X) u = cofinQuotBidualSD v := by
  classical
  let 𝒰 := finCofinUltrafilter 𝕜 X E
  have ht := BanachUltraproduct.mk_eq_iff.mp huv
  ext φ; rw [cofinQuotBidualSD_apply, cofinQuotBidualSD_apply]
  refine tendsto_nhds_unique (tendsto_ultralimitRCLike 𝒰 _ _)
    ((tendsto_ultralimitRCLike 𝒰 (cofinQuotBidualCoord v φ) _).congr_dist ?_)
  refine squeeze_zero (fun _ ↦ dist_nonneg) (fun i ↦ ?_) (by simpa using ht.const_mul ‖φ‖)
  rw [dist_eq_norm, norm_sub_rev]; dsimp only [cofinQuotBidualCoord]; split_ifs with h
  · have : IsClosed (i.2.carrier : Set E) := i.2.isClosed
    rw [← map_sub (i.2.carrier.liftQL φ h)]
    exact ((i.2.carrier.liftQL φ h).le_opNorm _).trans (mul_le_mul_of_nonneg_right
      (i.2.carrier.norm_liftQL_le φ h) (norm_nonneg _))
  · simp only [sub_self, norm_zero]; positivity

private noncomputable def cofinQuotBidualCLM {X E : Type v} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] :
    BanachUltraproduct (finCofinUltrafilter 𝕜 X E) (fun i ↦ i.2.Quot) →L[𝕜]
      SmallDoubleDual 𝕜 E :=
  LinearMap.mkContinuous
    { toFun := fun z ↦ (SmallDoubleDual.equiv 𝕜 E).symm
        (cofinQuotBidualSD (BanachUltraproduct.rep z))
      map_add' := fun z₁ z₂ ↦ by
        classical
        apply (SmallDoubleDual.equiv 𝕜 E).injective
        rw [(SmallDoubleDual.equiv 𝕜 E).apply_symm_apply, map_add,
          (SmallDoubleDual.equiv 𝕜 E).apply_symm_apply,
          (SmallDoubleDual.equiv 𝕜 E).apply_symm_apply]
        have heq : cofinQuotBidualSD (𝕜 := 𝕜) (X := X) (BanachUltraproduct.rep (z₁ + z₂)) =
            cofinQuotBidualSD (BanachUltraproduct.rep z₁ + BanachUltraproduct.rep z₂) :=
          cofinQuotBidualSD_eq_of_mk_eq (by
            simp only [BanachUltraproduct.mk_add, BanachUltraproduct.mk_rep])
        rw [heq]; ext φ
        rw [cofinQuotBidualSD_apply, add_apply, cofinQuotBidualSD_apply, cofinQuotBidualSD_apply]
        refine ultralimitRCLike_eq_of_tendsto
          (((tendsto_ultralimitRCLike (finCofinUltrafilter 𝕜 X E)
              (cofinQuotBidualCoord z₁.rep φ) _).add
            (tendsto_ultralimitRCLike (finCofinUltrafilter 𝕜 X E)
              (cofinQuotBidualCoord z₂.rep φ) _)).congr' ?_)
        filter_upwards [finCofinUltrafilter_mem (X := X) ⟨⊥, inferInstance⟩
          (CofinSubspace.ofFinsetDual {φ})] with i hi
        have hk := mem_ker_of_le_ofFinsetDual hi.2 (Finset.mem_singleton_self φ)
        simp only [cofinQuotBidualCoord, dite_eq_left_of_eq_true (eq_true hk), lp.coeFn_add,
          Pi.add_apply, map_add]
      map_smul' := fun c z ↦ by
        classical
        apply (SmallDoubleDual.equiv 𝕜 E).injective
        rw [RingHom.id_apply, (SmallDoubleDual.equiv 𝕜 E).apply_symm_apply, map_smul,
          (SmallDoubleDual.equiv 𝕜 E).apply_symm_apply]
        have heq : cofinQuotBidualSD (𝕜 := 𝕜) (X := X) (BanachUltraproduct.rep (c • z)) =
            cofinQuotBidualSD (c • BanachUltraproduct.rep z) :=
          cofinQuotBidualSD_eq_of_mk_eq (by
            simp only [BanachUltraproduct.mk_smul, BanachUltraproduct.mk_rep])
        rw [heq]; ext φ; rw [cofinQuotBidualSD_apply, smul_apply, cofinQuotBidualSD_apply]
        refine ultralimitRCLike_eq_of_tendsto
          (((tendsto_ultralimitRCLike (finCofinUltrafilter 𝕜 X E)
            (cofinQuotBidualCoord z.rep φ) _).const_smul c).congr' ?_)
        filter_upwards [finCofinUltrafilter_mem (X := X) ⟨⊥, inferInstance⟩
          (CofinSubspace.ofFinsetDual {φ})] with i hi
        have hk := mem_ker_of_le_ofFinsetDual hi.2 (Finset.mem_singleton_self φ)
        simp only [cofinQuotBidualCoord, dite_eq_left_of_eq_true (eq_true hk), lp.coeFn_smul,
          Pi.smul_apply, map_smul] }
    1 fun z ↦ by
      rw [one_mul]; change ‖(SmallDoubleDual.equiv 𝕜 E).symm _‖ ≤ ‖z‖
      rw [(SmallDoubleDual.equiv 𝕜 E).symm.norm_map, ← BanachUltraproduct.mk_rep z]
      exact (LinearMap.mkContinuous_norm_le _ (norm_nonneg _) _).trans_eq
        (by rw [BanachUltraproduct.mk_rep])

private lemma cofinQuotBidualCLM_mk {X E : Type v} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    (u : lp (fun i : FinSubspace 𝕜 X × CofinSubspace 𝕜 E ↦ i.2.Quot) ∞) :
    SmallDoubleDual.equiv 𝕜 E (cofinQuotBidualCLM (𝕜 := 𝕜) (X := X) (BanachUltraproduct.mk _ u)) =
      cofinQuotBidualSD u := by
  dsimp only [cofinQuotBidualCLM]; rw [LinearMap.mkContinuous_apply]
  change SmallDoubleDual.equiv 𝕜 E ((SmallDoubleDual.equiv 𝕜 E).symm _) = _
  rw [(SmallDoubleDual.equiv 𝕜 E).apply_symm_apply]
  exact cofinQuotBidualSD_eq_of_mk_eq (BanachUltraproduct.mk_rep _)

/-- Every regular and ultrastable Banach Lipschitz ideal is maximal (Albarracín–Turco 2024). -/
theorem isMaximal_of_isRegular_of_isUltrastable {𝒜 : BanachLipschitzIdeal.{u, v} 𝕜}
    (hreg : 𝒜.IsRegular) (hult : 𝒜.IsUltrastable) : 𝒜.IsMaximal := by
  classical
  rw [𝒜.isMaximal_iff]; intro X E _ _ _ _ _ _ f
  let 𝒰 := finCofinUltrafilter 𝕜 X E
  let fᵢ : ∀ i : FinSubspace 𝕜 X × CofinSubspace 𝕜 E, PointedLipschitz i.1.Space i.2.Quot :=
    fun i ↦ i.2.quotProj.toPointedLipschitz.comp (f.comp i.1.incl.toPointedLipschitz)
  have hfᵢ_bdd : BddAbove (Set.range fun i ↦ ‖fᵢ i‖) := ⟨‖f‖, by
    rintro _ ⟨i, rfl⟩
    have hq : ‖i.2.quotProj.toPointedLipschitz‖ ≤ 1 := by
      rw [ContinuousLinearMap.norm_toPointedLipschitz]; exact i.2.norm_quotProj_le
    have hi : ‖i.1.incl.toPointedLipschitz‖ ≤ 1 := by
      rw [ContinuousLinearMap.norm_toPointedLipschitz]; exact i.1.norm_incl_le
    calc ‖fᵢ i‖ ≤ 1 * (‖f‖ * 1) := (i.2.quotProj.toPointedLipschitz.norm_comp_le _).trans
          (mul_le_mul hq ((f.norm_comp_le _).trans (mul_le_mul_of_nonneg_left hi (norm_nonneg f)))
            (norm_nonneg _) zero_le_one)
      _ = ‖f‖ := by rw [one_mul, mul_one]⟩
  have hult_le : 𝒜.enorm (PointedLipschitz.ultraproduct 𝒰 fᵢ hfᵢ_bdd) ≤ 𝒜.maxEnorm f :=
    (hult 𝒰 fᵢ hfᵢ_bdd).trans (iSup_le fun i ↦ 𝒜.enorm_restrict_le_maxEnorm f i.1 i.2)
  let J := finSubspaceEmbCLM (𝕜 := 𝕜) (X := X) (E := E)
  let Q := cofinQuotBidualCLM (𝕜 := 𝕜) (X := X) (E := E)
  have hJ_norm : ‖J.toPointedLipschitz‖ₑ ≤ 1 := by
    rw [← _root_.ofReal_norm, ContinuousLinearMap.norm_toPointedLipschitz]
    exact ENNReal.ofReal_le_one.mpr (LinearMap.mkContinuous_norm_le _ zero_le_one _)
  have hQ_norm : ‖Q‖ₑ ≤ 1 := enorm_clm_le_one (LinearMap.mkContinuous_norm_le _ zero_le_one _)
  have hcomm : (inclusionInSmallDoubleDual 𝕜 E).toPointedLipschitz.comp f =
      (Q.toPointedLipschitz.comp (PointedLipschitz.ultraproduct 𝒰 fᵢ hfᵢ_bdd)).comp
        J.toPointedLipschitz := by
    ext x φ
    have hL : SmallDoubleDual.equiv 𝕜 E (inclusionInSmallDoubleDual 𝕜 E (f x)) =
        inclusionInDoubleDual 𝕜 E (f x) := (SmallDoubleDual.equiv 𝕜 E).apply_symm_apply _
    rw [PointedLipschitz.comp_apply, PointedLipschitz.comp_apply, PointedLipschitz.comp_apply,
      ContinuousLinearMap.toPointedLipschitz_apply, ContinuousLinearMap.toPointedLipschitz_apply,
      ContinuousLinearMap.toPointedLipschitz_apply, hL]
    have hJmk : J x = BanachUltraproduct.mkOfBounded 𝒰 (finSubspaceEmbCoord x)
        (memℓp_finSubspaceEmbCoord x) := by
      dsimp only [J, finSubspaceEmbCLM]; rw [LinearMap.mkContinuous_apply]; rfl
    rw [hJmk, PointedLipschitz.ultraproduct_mkOfBounded, BanachUltraproduct.mkOfBounded_def]
    dsimp only [Q]; rw [cofinQuotBidualCLM_mk, cofinQuotBidualSD_apply]
    refine tendsto_nhds_unique (tendsto_const_nhds (x := φ (f x)))
      ((tendsto_ultralimitRCLike 𝒰 _ _).congr' ?_)
    filter_upwards [finCofinUltrafilter_mem (FinSubspace.spanFinset {x})
      (CofinSubspace.ofFinsetDual {φ})] with i hi
    have hx : x ∈ i.1.carrier := hi.1 (Submodule.subset_span (by simp))
    have hker := mem_ker_of_le_ofFinsetDual hi.2 (Finset.mem_singleton_self φ)
    have hcl : IsClosed (i.2.carrier : Set E) := i.2.isClosed
    have hcoord : cofinQuotBidualCoord (X := X)
        ⟨fun j ↦ fᵢ j (finSubspaceEmbCoord x j), PointedLipschitz.memℓp_ultraproduct hfᵢ_bdd
          ⟨finSubspaceEmbCoord x, memℓp_finSubspaceEmbCoord x⟩⟩ φ i =
        (i.2.carrier.liftQL φ hker) (fᵢ i (finSubspaceEmbCoord x i)) := by
      dsimp only [cofinQuotBidualCoord]; split_ifs with h
      · rfl
      · exact absurd hker h
    rw [hcoord]
    have hfx : fᵢ i (finSubspaceEmbCoord x i) = i.2.carrier.mkQ (f x) := by
      dsimp only [fᵢ, finSubspaceEmbCoord]
      rw [dite_eq_left_of_eq_true (eq_true hx)]
      simp [PointedLipschitz.comp_apply, ContinuousLinearMap.toPointedLipschitz_apply,
        CofinSubspace.quotProj_apply, FinSubspace.incl_apply]
    rw [hfx, Submodule.liftQL_apply]; rfl
  rw [hreg f, hcomm]
  calc 𝒜.enorm ((Q.toPointedLipschitz.comp (PointedLipschitz.ultraproduct 𝒰 fᵢ hfᵢ_bdd)).comp
          J.toPointedLipschitz)
      ≤ ‖Q‖ₑ * 𝒜.enorm (PointedLipschitz.ultraproduct 𝒰 fᵢ hfᵢ_bdd) * ‖J.toPointedLipschitz‖ₑ :=
        𝒜.enorm_comp_le Q _ J.toPointedLipschitz
    _ ≤ 1 * 𝒜.maxEnorm f * 1 := by gcongr
    _ = 𝒜.maxEnorm f := by rw [one_mul, mul_one]

end Properties

end BanachLipschitzIdeal

end NormedSpace
