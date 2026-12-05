module

public import PaperLib.Analysis.OperatorSpace.PointwiseWeakStar
public import PaperLib.Analysis.OperatorSpace.WittstockExtension

import Mathlib.Analysis.InnerProductSpace.Subspace
import TauCeti.Analysis.VonNeumannAlgebra.Bicommutant

/-!
# Ternary Rings of Operators, $W^*$-TROs, and Injectivity Permanence

Concrete ternary rings of operators (`OperatorSpace.ConcreteTRO`), weakly closed ternary rings of
operators (`OperatorSpace.ConcreteWStarTRO`), spatial and corner-compression permanence of
`Submodule.IsInjectiveOpSpace`, and finite-dimensional injectivity witnesses.

## Main declarations

- `OperatorSpace.ConcreteTRO`: concrete ternary rings of operators `H₁ →L[ℂ] H₂` closed under
  triple products `X ∘L Y† ∘L Z`, with `SetLike`, `OperatorSpace ℂ`, `CompleteLattice`, `span`,
  `ofSpan`, `closureNorm`, and `compress`.
- `OperatorSpace.ConcreteWStarTRO`: concrete $W^*$-TROs in `H →L[ℂ] H` (`ConcreteTRO H H` with
  WOT-closed carrier), together with `ConcreteTRO.closureWOT` and
  `ConcreteWStarTRO.ofVonNeumannAlgebra`.
- `ContinuousLinearMap.compLeftRight`,
  `ContinuousLinearMap.isCompleteContraction_compLeftRight`,
  `Submodule.isInjectiveOpSpace_of_linearIsometryEquiv_left_right`,
  `Submodule.isInjectiveOpSpace_of_linearIsometryEquiv_conj`,
  `Submodule.isInjectiveOpSpace_compress_proj`, `Submodule.isInjectiveOpSpace_bot`:
  spatial two-sided unitary equivalence and corner compression permanence for
  `Submodule.IsInjectiveOpSpace`.
- `OperatorSpace.ConcreteWStarTRO.witness_fin2_wStarTRO`: concrete witness on
  `EuclideanSpace ℂ (Fin 2)`.
-/

@[expose] public section

noncomputable section

open Filter Set Topology
open scoped CStarAlgebra ComplexOrder ENNReal InnerProductSpace Matrix

namespace OperatorSpace

/-! ### Section 1: Concrete TROs and $W^*$-TROs -/

/-- A concrete ternary ring of operators (TRO) between complex Hilbert spaces `H₁` and `H₂`:
a `ℂ`-linear subspace of `H₁ →L[ℂ] H₂` closed under the triple product `X ∘L Y† ∘L Z`. -/
@[ext] structure ConcreteTRO (H₁ H₂ : Type*)
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂] where
  /-- The underlying `ℂ`-linear subspace of `H₁ →L[ℂ] H₂`. -/
  toSubmodule : Submodule ℂ (H₁ →L[ℂ] H₂)
  /-- Closure under the operator triple product `X ∘L Y† ∘L Z`. -/
  triple_mem' : ∀ {X Y Z : H₁ →L[ℂ] H₂},
    X ∈ toSubmodule → Y ∈ toSubmodule → Z ∈ toSubmodule →
    X.comp (Y.adjoint.comp Z) ∈ toSubmodule

namespace ConcreteTRO

section Basic

variable {H₁ H₂ : Type*}
  [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]

/-- `SetLike` instance viewing `T : ConcreteTRO H₁ H₂` as a subset of `H₁ →L[ℂ] H₂`. -/
instance instSetLike : SetLike (ConcreteTRO H₁ H₂) (H₁ →L[ℂ] H₂) where
  coe T := (T.toSubmodule : Set (H₁ →L[ℂ] H₂))
  coe_injective := by
    intro T₁ T₂ h
    cases T₁; cases T₂; congr; exact SetLike.coe_injective h

/-- `AddSubgroupClass` instance on `ConcreteTRO H₁ H₂`. -/
instance instAddSubgroupClass : AddSubgroupClass (ConcreteTRO H₁ H₂) (H₁ →L[ℂ] H₂) where
  add_mem {T _ _} hx hy := T.toSubmodule.add_mem hx hy
  zero_mem T := T.toSubmodule.zero_mem
  neg_mem {T _} hx := T.toSubmodule.neg_mem hx

/-- `SMulMemClass` instance for complex scalars on `ConcreteTRO H₁ H₂`. -/
instance instSMulMemClass : SMulMemClass (ConcreteTRO H₁ H₂) ℂ (H₁ →L[ℂ] H₂) where
  smul_mem {T} c _ hx := T.toSubmodule.smul_mem c hx

instance instPartialOrder : PartialOrder (ConcreteTRO H₁ H₂) :=
  PartialOrder.ofSetLike (ConcreteTRO H₁ H₂)

@[simp, grind =] theorem mem_toSubmodule {T : ConcreteTRO H₁ H₂} {X : H₁ →L[ℂ] H₂} :
    X ∈ T.toSubmodule ↔ X ∈ T := Iff.rfl

@[simp] theorem coe_toSubmodule (T : ConcreteTRO H₁ H₂) :
    (T.toSubmodule : Set (H₁ →L[ℂ] H₂)) = T := rfl

theorem le_iff {T₁ T₂ : ConcreteTRO H₁ H₂} : T₁ ≤ T₂ ↔ T₁.toSubmodule ≤ T₂.toSubmodule :=
  Iff.rfl

/-- Extensionality by element membership in `ConcreteTRO H₁ H₂`. -/
theorem ext_mem {T₁ T₂ : ConcreteTRO H₁ H₂} (h : ∀ X, X ∈ T₁ ↔ X ∈ T₂) : T₁ = T₂ :=
  SetLike.ext h

/-- Closure of a `ConcreteTRO` under the ternary product `X ∘L Y† ∘L Z`. -/
theorem triple_mem (T : ConcreteTRO H₁ H₂) {X Y Z : H₁ →L[ℂ] H₂}
    (hX : X ∈ T) (hY : Y ∈ T) (hZ : Z ∈ T) :
    X.comp (Y.adjoint.comp Z) ∈ T :=
  T.triple_mem' hX hY hZ

/-- `NormedAddCommGroup` structure on `T : ConcreteTRO H₁ H₂` inherited from `T.toSubmodule`. -/
instance instNormedAddCommGroup (T : ConcreteTRO H₁ H₂) : NormedAddCommGroup T :=
  inferInstanceAs (NormedAddCommGroup T.toSubmodule)

/-- `NormedSpace ℂ` structure on `T : ConcreteTRO H₁ H₂` inherited from `T.toSubmodule`. -/
instance instNormedSpace (T : ConcreteTRO H₁ H₂) : NormedSpace ℂ T :=
  inferInstanceAs (NormedSpace ℂ T.toSubmodule)

/-- `OperatorSpace ℂ` structure on `T : ConcreteTRO H₁ H₂` inherited from `T.toSubmodule`. -/
instance instOperatorSpace (T : ConcreteTRO H₁ H₂) : OperatorSpace ℂ T :=
  inferInstanceAs (OperatorSpace ℂ T.toSubmodule)

@[simp] theorem matrixNorm_apply (T : ConcreteTRO H₁ H₂) (m n : ℕ)
    (x : Matrix (Fin m) (Fin n) T) :
    OperatorSpace.matrixNorm ℂ m n x =
      OperatorSpace.matrixNorm ℂ m n (x.map T.toSubmodule.subtype) := rfl

/-- The `ℂ`-linear inclusion `T →ₗ[ℂ] (H₁ →L[ℂ] H₂)`. -/
def subtype (T : ConcreteTRO H₁ H₂) : T →ₗ[ℂ] (H₁ →L[ℂ] H₂) :=
  T.toSubmodule.subtype

@[simp, grind =] theorem subtype_apply (T : ConcreteTRO H₁ H₂) (x : T) :
    T.subtype x = (x : H₁ →L[ℂ] H₂) := rfl

/-- The continuous `ℂ`-linear inclusion `T →L[ℂ] (H₁ →L[ℂ] H₂)`. -/
def subtypeCLM (T : ConcreteTRO H₁ H₂) : T →L[ℂ] (H₁ →L[ℂ] H₂) :=
  T.toSubmodule.subtypeL

@[simp, grind =] theorem subtypeCLM_apply (T : ConcreteTRO H₁ H₂) (x : T) :
    T.subtypeCLM x = (x : H₁ →L[ℂ] H₂) := rfl

/-- The full space `⊤ : ConcreteTRO H₁ H₂`. -/
def top : ConcreteTRO H₁ H₂ :=
  { toSubmodule := ⊤, triple_mem' := fun _ _ _ ↦ Submodule.mem_top }

/-- The trivial zero TRO `⊥ : ConcreteTRO H₁ H₂`. -/
def bot : ConcreteTRO H₁ H₂ :=
  { toSubmodule := ⊥, triple_mem' := fun hX _ _ ↦ by
      rw [Submodule.mem_bot] at hX ⊢; simp [hX] }

instance instTop : Top (ConcreteTRO H₁ H₂) := ⟨top⟩

instance instBot : Bot (ConcreteTRO H₁ H₂) := ⟨bot⟩

@[simp] theorem mem_top (X : H₁ →L[ℂ] H₂) : X ∈ (⊤ : ConcreteTRO H₁ H₂) := trivial

@[simp] theorem mem_bot (X : H₁ →L[ℂ] H₂) : X ∈ (⊥ : ConcreteTRO H₁ H₂) ↔ X = 0 :=
  Submodule.mem_bot ℂ

/-- Infimum of a set of `ConcreteTRO H₁ H₂`s. -/
instance instInfSet : InfSet (ConcreteTRO H₁ H₂) where
  sInf S :=
    { toSubmodule := sInf (toSubmodule '' S)
      triple_mem' := fun {X Y Z} hX hY hZ ↦ by
        simp only [Submodule.mem_sInf, Set.mem_image, forall_exists_index, and_imp,
          forall_apply_eq_imp_iff₂] at hX hY hZ ⊢
        exact fun T hT ↦ T.triple_mem (hX T hT) (hY T hT) (hZ T hT) }

@[simp] theorem mem_sInf {S : Set (ConcreteTRO H₁ H₂)} {X : H₁ →L[ℂ] H₂} :
    X ∈ sInf S ↔ ∀ T ∈ S, X ∈ T := by
  change X ∈ sInf (toSubmodule '' S) ↔ _
  simp [Submodule.mem_sInf]

/-- Complete lattice structure on `ConcreteTRO H₁ H₂`. -/
instance instCompleteLattice : CompleteLattice (ConcreteTRO H₁ H₂) :=
  { completeLatticeOfInf (ConcreteTRO H₁ H₂) fun S ↦
      ⟨fun _ hT _ hX ↦ mem_sInf.mp hX _ hT, fun _ hT _ hX ↦ mem_sInf.mpr fun U hU ↦ hT hU hX⟩
    with
    top := top
    le_top := fun _ _ _ ↦ mem_top _
    bot := bot
    bot_le := fun T x hX ↦ by
      change x ∈ (⊥ : ConcreteTRO H₁ H₂) at hX
      rw [mem_bot] at hX; rw [hX]; exact zero_mem T }

/-- The smallest `ConcreteTRO H₁ H₂` containing a set `s : Set (H₁ →L[ℂ] H₂)`. -/
def span (s : Set (H₁ →L[ℂ] H₂)) : ConcreteTRO H₁ H₂ :=
  sInf {T : ConcreteTRO H₁ H₂ | s ⊆ T}

theorem subset_span (s : Set (H₁ →L[ℂ] H₂)) : s ⊆ span s := fun _ hx ↦
  mem_sInf.mpr fun _ hT ↦ hT hx

theorem span_le {s : Set (H₁ →L[ℂ] H₂)} {T : ConcreteTRO H₁ H₂} :
    span s ≤ T ↔ s ⊆ T :=
  ⟨fun h ↦ (subset_span s).trans h, fun h _ hx ↦ mem_sInf.mp hx T h⟩

/-- Concrete TRO obtained as the `ℂ`-linear span of a triple-closed set `s : Set (H₁ →L[ℂ] H₂)`. -/
def ofSpan (s : Set (H₁ →L[ℂ] H₂))
    (hs : ∀ {X Y Z : H₁ →L[ℂ] H₂}, X ∈ s → Y ∈ s → Z ∈ s →
      X.comp (Y.adjoint.comp Z) ∈ s) : ConcreteTRO H₁ H₂ where
  toSubmodule := Submodule.span ℂ s
  triple_mem' {X Y Z} hX hY hZ := by
    induction hX using Submodule.span_induction with
    | mem x hx =>
      induction hY using Submodule.span_induction with
      | mem y hy =>
        induction hZ using Submodule.span_induction with
        | mem z hz => exact Submodule.subset_span (hs hx hy hz)
        | zero => simp
        | add z₁ z₂ _ _ hz₁ hz₂ =>
          rw [ContinuousLinearMap.comp_add, ContinuousLinearMap.comp_add]
          exact Submodule.add_mem _ hz₁ hz₂
        | smul c z _ hz =>
          rw [ContinuousLinearMap.comp_smul, ContinuousLinearMap.comp_smul]
          exact Submodule.smul_mem _ c hz
      | zero => simp
      | add y₁ y₂ _ _ hy₁ hy₂ =>
        rw [map_add, ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_add]
        exact Submodule.add_mem _ hy₁ hy₂
      | smul c y _ hy =>
        rw [map_smulₛₗ, ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul]
        exact Submodule.smul_mem _ (starRingEnd ℂ c) hy
    | zero => simp
    | add x₁ x₂ _ _ hx₁ hx₂ =>
      rw [ContinuousLinearMap.add_comp]
      exact Submodule.add_mem _ hx₁ hx₂
    | smul c x _ hx =>
      rw [ContinuousLinearMap.smul_comp]
      exact Submodule.smul_mem _ c hx

@[simp] theorem toSubmodule_ofSpan (s : Set (H₁ →L[ℂ] H₂))
    (hs : ∀ {X Y Z : H₁ →L[ℂ] H₂}, X ∈ s → Y ∈ s → Z ∈ s →
      X.comp (Y.adjoint.comp Z) ∈ s) :
    (ofSpan s hs).toSubmodule = Submodule.span ℂ s := rfl

theorem ofSpan_eq_span (s : Set (H₁ →L[ℂ] H₂))
    (hs : ∀ {X Y Z : H₁ →L[ℂ] H₂}, X ∈ s → Y ∈ s → Z ∈ s →
      X.comp (Y.adjoint.comp Z) ∈ s) :
    ofSpan s hs = span s :=
  le_antisymm (by change Submodule.span ℂ s ≤ (span s).toSubmodule
                  exact Submodule.span_le.mpr (subset_span s))
    (span_le.mpr (Submodule.subset_span))

/-- Operator-norm closure of a `ConcreteTRO H₁ H₂`. -/
def closureNorm (T : ConcreteTRO H₁ H₂) : ConcreteTRO H₁ H₂ where
  toSubmodule := T.toSubmodule.topologicalClosure
  triple_mem' {X Y Z} hX hY hZ := by
    have hadj : Continuous (fun W : H₁ →L[ℂ] H₂ ↦ W.adjoint) :=
      ContinuousLinearMap.adjoint.continuous
    have hZ' : Z ∈ closure (T : Set (H₁ →L[ℂ] H₂)) := by
      rw [← coe_toSubmodule, ← Submodule.topologicalClosure_coe]; exact hZ
    have hY' : Y ∈ closure (T : Set (H₁ →L[ℂ] H₂)) := by
      rw [← coe_toSubmodule, ← Submodule.topologicalClosure_coe]; exact hY
    have hX' : X ∈ closure (T : Set (H₁ →L[ℂ] H₂)) := by
      rw [← coe_toSubmodule, ← Submodule.topologicalClosure_coe]; exact hX
    have hstep1 : ∀ x ∈ T, ∀ y ∈ T,
        x.comp (y.adjoint.comp Z) ∈ closure (T : Set (H₁ →L[ℂ] H₂)) := fun x hx y hy ↦ by
      have hc : Continuous (fun W : H₁ →L[ℂ] H₂ ↦ x.comp (y.adjoint.comp W)) :=
        (((ContinuousLinearMap.compL ℂ H₁ H₁ H₂) x).comp
          ((ContinuousLinearMap.compL ℂ H₁ H₂ H₁) y.adjoint)).continuous
      have hsub := image_closure_subset_closure_image hc (Set.mem_image_of_mem _ hZ')
      refine closure_minimal (fun _ h ↦ ?_) isClosed_closure hsub
      rcases h with ⟨w, hw, rfl⟩
      exact subset_closure (T.triple_mem hx hy hw)
    have hstep2 : ∀ x ∈ T,
        x.comp (Y.adjoint.comp Z) ∈ closure (T : Set (H₁ →L[ℂ] H₂)) := fun x hx ↦ by
      have hc1 : Continuous (fun U : H₂ →L[ℂ] H₁ ↦ U.comp Z) :=
        ((ContinuousLinearMap.compL ℂ H₁ H₂ H₁).flip Z).continuous
      have hc2 : Continuous (fun V : H₁ →L[ℂ] H₁ ↦ x.comp V) :=
        ((ContinuousLinearMap.compL ℂ H₁ H₁ H₂) x).continuous
      have hc : Continuous (fun W : H₁ →L[ℂ] H₂ ↦ x.comp (W.adjoint.comp Z)) :=
        hc2.comp (hc1.comp hadj)
      have hsub := image_closure_subset_closure_image hc (Set.mem_image_of_mem _ hY')
      refine closure_minimal (fun _ h ↦ ?_) isClosed_closure hsub
      rcases h with ⟨w, hw, rfl⟩
      exact hstep1 x hx w hw
    have hc3 : Continuous (fun W : H₁ →L[ℂ] H₂ ↦ W.comp (Y.adjoint.comp Z)) :=
      ((ContinuousLinearMap.compL ℂ H₁ H₁ H₂).flip (Y.adjoint.comp Z)).continuous
    have hsub := image_closure_subset_closure_image hc3 (Set.mem_image_of_mem _ hX')
    change _ ∈ (T.toSubmodule.topologicalClosure : Set (H₁ →L[ℂ] H₂))
    rw [Submodule.topologicalClosure_coe, coe_toSubmodule]
    refine closure_minimal (fun _ h ↦ ?_) isClosed_closure hsub
    rcases h with ⟨w, hw, rfl⟩
    exact hstep2 w hw

theorem le_closureNorm (T : ConcreteTRO H₁ H₂) : T ≤ T.closureNorm :=
  T.toSubmodule.le_topologicalClosure

theorem isClosed_closureNorm (T : ConcreteTRO H₁ H₂) :
    IsClosed (T.closureNorm : Set (H₁ →L[ℂ] H₂)) :=
  T.toSubmodule.isClosed_topologicalClosure

/-- Corner restriction of a `ConcreteTRO H₁ H₂` along closed subspaces `K₁ ≤ H₁` and `K₂ ≤ H₂`,
consisting of all `S : K₁ →L[ℂ] K₂` whose zero-padded extension
`K₂.subtypeL ∘L S ∘L K₁.orthogonalProjectionOnto` belongs to `T`. -/
def compress (T : ConcreteTRO H₁ H₂) (K₁ : Submodule ℂ H₁) [CompleteSpace K₁]
    (K₂ : Submodule ℂ H₂) [CompleteSpace K₂] : ConcreteTRO K₁ K₂ where
  toSubmodule :=
    { carrier := {S : K₁ →L[ℂ] K₂ | K₂.subtypeL.comp (S.comp K₁.orthogonalProjectionOnto) ∈ T}
      add_mem' := fun {S₁ S₂} h₁ h₂ ↦ by
        change K₂.subtypeL.comp ((S₁ + S₂).comp K₁.orthogonalProjectionOnto) ∈ T
        simpa only [ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_add] using
          add_mem h₁ h₂
      zero_mem' := by
        change K₂.subtypeL.comp ((0 : K₁ →L[ℂ] K₂).comp K₁.orthogonalProjectionOnto) ∈ T
        simp
      smul_mem' := fun c S hx ↦ by
        change K₂.subtypeL.comp ((c • S).comp K₁.orthogonalProjectionOnto) ∈ T
        simpa only [ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul] using
          SMulMemClass.smul_mem c hx }
  triple_mem' {X Y Z} hX hY hZ := by
    change K₂.subtypeL.comp ((X.comp (Y.adjoint.comp Z)).comp K₁.orthogonalProjectionOnto) ∈ T
    have hcomp : K₂.subtypeL.comp ((X.comp (Y.adjoint.comp Z)).comp K₁.orthogonalProjectionOnto) =
        (K₂.subtypeL.comp (X.comp K₁.orthogonalProjectionOnto)).comp
          ((K₂.subtypeL.comp (Y.comp K₁.orthogonalProjectionOnto)).adjoint.comp
            (K₂.subtypeL.comp (Z.comp K₁.orthogonalProjectionOnto))) := by
      rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp,
        Submodule.adjoint_orthogonalProjectionOnto, Submodule.adjoint_subtypeL]
      ext v
      simp only [ContinuousLinearMap.comp_apply]
      have h2 : K₂.orthogonalProjectionOnto (K₂.subtypeL (Z (K₁.orthogonalProjectionOnto v))) =
          Z (K₁.orthogonalProjectionOnto v) :=
        Submodule.orthogonalProjectionOnto_mem_subspace_eq_self _
      have h1 : K₁.orthogonalProjectionOnto
          (K₁.subtypeL (Y.adjoint (Z (K₁.orthogonalProjectionOnto v)))) =
          Y.adjoint (Z (K₁.orthogonalProjectionOnto v)) :=
        Submodule.orthogonalProjectionOnto_mem_subspace_eq_self _
      rw [h2, h1]
    rw [hcomp]
    exact T.triple_mem hX hY hZ

@[simp] theorem mem_compress_iff (T : ConcreteTRO H₁ H₂) (K₁ : Submodule ℂ H₁) [CompleteSpace K₁]
    (K₂ : Submodule ℂ H₂) [CompleteSpace K₂] {S : K₁ →L[ℂ] K₂} :
    S ∈ T.compress K₁ K₂ ↔ K₂.subtypeL.comp (S.comp K₁.orthogonalProjectionOnto) ∈ T :=
  Iff.rfl

/-- The weak-operator closure of a concrete TRO `T : ConcreteTRO H₁ H₂` inside `H₁ →L[ℂ] H₂`. -/
def closureWOT (T : ConcreteTRO H₁ H₂) : ConcreteTRO H₁ H₂ where
  toSubmodule :=
    { carrier := ContinuousLinearMapWOT.ofCLM ⁻¹'
        closure (ContinuousLinearMapWOT.ofCLM '' (T : Set (H₁ →L[ℂ] H₂)))
      add_mem' := fun {X Y} hX hY ↦ by
        change ContinuousLinearMapWOT.ofCLM (X + Y) ∈
          closure (ContinuousLinearMapWOT.ofCLM '' (T : Set (H₁ →L[ℂ] H₂)))
        have hadd : Continuous (fun p : (H₁ →WOT[ℂ] H₂) × (H₁ →WOT[ℂ] H₂) ↦ p.1 + p.2) :=
          continuous_add
        have hmem : (ContinuousLinearMapWOT.ofCLM X, ContinuousLinearMapWOT.ofCLM Y) ∈
            closure ((ContinuousLinearMapWOT.ofCLM '' (T : Set (H₁ →L[ℂ] H₂))) ×ˢ
              (ContinuousLinearMapWOT.ofCLM '' (T : Set (H₁ →L[ℂ] H₂)))) := by
          rw [closure_prod_eq]; exact ⟨hX, hY⟩
        have himg := image_closure_subset_closure_image hadd ⟨_, hmem, rfl⟩
        refine closure_minimal (fun _ h ↦ ?_) isClosed_closure himg
        rcases h with ⟨⟨A, B⟩, ⟨⟨a, ha, rfl⟩, ⟨b, hb, rfl⟩⟩, rfl⟩
        exact subset_closure ⟨a + b, add_mem ha hb, rfl⟩
      zero_mem' := subset_closure ⟨0, zero_mem T, rfl⟩
      smul_mem' := fun c {X} hX ↦ by
        change ContinuousLinearMapWOT.ofCLM (c • X) ∈
          closure (ContinuousLinearMapWOT.ofCLM '' (T : Set (H₁ →L[ℂ] H₂)))
        have hsm : Continuous (fun A : H₁ →WOT[ℂ] H₂ ↦ c • A) := continuous_const_smul c
        have himg := image_closure_subset_closure_image hsm ⟨_, hX, rfl⟩
        refine closure_minimal (fun _ h ↦ ?_) isClosed_closure himg
        rcases h with ⟨_, ⟨a, ha, rfl⟩, rfl⟩
        exact subset_closure ⟨c • a, SMulMemClass.smul_mem c ha, rfl⟩ }
  triple_mem' {X Y Z} hX hY hZ := by
    have hwot_left (A : H₁ →L[ℂ] H₂) (B : H₂ →L[ℂ] H₁) :
        Continuous (fun W : H₁ →WOT[ℂ] H₂ ↦
          ContinuousLinearMapWOT.ofCLM (A.comp (B.comp W.toCLM))) := by
      rw [ContinuousLinearMapWOT.continuous_iff]
      intro x y
      have heq (W : H₁ →WOT[ℂ] H₂) :
          ⟪y, (ContinuousLinearMapWOT.ofCLM (A.comp (B.comp W.toCLM))) x⟫_ℂ =
            ⟪B.adjoint (A.adjoint y), W x⟫_ℂ := by
        simp only [ContinuousLinearMapWOT.ofCLM_apply, ContinuousLinearMap.comp_apply,
          ContinuousLinearMap.adjoint_inner_left]
        rfl
      simp_rw [heq]
      exact ContinuousLinearMapWOT.continuous_inner_apply continuous_id x (B.adjoint (A.adjoint y))
    have hwot_mid (A : H₁ →L[ℂ] H₂) (C : H₁ →L[ℂ] H₂) :
        Continuous (fun W : H₁ →WOT[ℂ] H₂ ↦
          ContinuousLinearMapWOT.ofCLM (A.comp (W.toCLM.adjoint.comp C))) := by
      rw [ContinuousLinearMapWOT.continuous_iff]
      intro x y
      have heq (W : H₁ →WOT[ℂ] H₂) :
          ⟪y, (ContinuousLinearMapWOT.ofCLM (A.comp (W.toCLM.adjoint.comp C))) x⟫_ℂ =
            (starRingEnd ℂ) ⟪C x, W (A.adjoint y)⟫_ℂ := by
        calc ⟪y, (ContinuousLinearMapWOT.ofCLM (A.comp (W.toCLM.adjoint.comp C))) x⟫_ℂ
            = ⟪y, A (W.toCLM.adjoint (C x))⟫_ℂ := rfl
          _ = ⟪A.adjoint y, W.toCLM.adjoint (C x)⟫_ℂ :=
              (ContinuousLinearMap.adjoint_inner_left A (W.toCLM.adjoint (C x)) y).symm
          _ = ⟪W.toCLM (A.adjoint y), C x⟫_ℂ :=
              ContinuousLinearMap.adjoint_inner_right W.toCLM (A.adjoint y) (C x)
          _ = (starRingEnd ℂ) ⟪C x, W (A.adjoint y)⟫_ℂ := by
              rw [inner_conj_symm]; rfl
      simp_rw [heq]
      exact continuous_star.comp
        (ContinuousLinearMapWOT.continuous_inner_apply continuous_id (A.adjoint y) (C x))
    have hwot_right (D : H₁ →L[ℂ] H₁) :
        Continuous (fun W : H₁ →WOT[ℂ] H₂ ↦
          ContinuousLinearMapWOT.ofCLM (W.toCLM.comp D)) := by
      rw [ContinuousLinearMapWOT.continuous_iff]
      intro x y
      exact ContinuousLinearMapWOT.continuous_inner_apply continuous_id (D x) y
    have hstep1 : ∀ x ∈ T, ∀ y ∈ T, ContinuousLinearMapWOT.ofCLM (x.comp (y.adjoint.comp Z)) ∈
        closure (ContinuousLinearMapWOT.ofCLM '' (T : Set (H₁ →L[ℂ] H₂))) := fun x hx y hy ↦ by
      have himg := image_closure_subset_closure_image (hwot_left x y.adjoint) ⟨_, hZ, rfl⟩
      refine closure_minimal (fun _ h ↦ ?_) isClosed_closure himg
      rcases h with ⟨_, ⟨w, hw, rfl⟩, rfl⟩
      exact subset_closure ⟨x.comp (y.adjoint.comp w), T.triple_mem hx hy hw, rfl⟩
    have hstep2 : ∀ x ∈ T, ContinuousLinearMapWOT.ofCLM (x.comp (Y.adjoint.comp Z)) ∈
        closure (ContinuousLinearMapWOT.ofCLM '' (T : Set (H₁ →L[ℂ] H₂))) := fun x hx ↦ by
      have himg := image_closure_subset_closure_image (hwot_mid x Z) ⟨_, hY, rfl⟩
      refine closure_minimal (fun _ h ↦ ?_) isClosed_closure himg
      rcases h with ⟨_, ⟨w, hw, rfl⟩, rfl⟩
      exact hstep1 x hx w hw
    have himg := image_closure_subset_closure_image (hwot_right (Y.adjoint.comp Z)) ⟨_, hX, rfl⟩
    refine closure_minimal (fun _ h ↦ ?_) isClosed_closure himg
    rcases h with ⟨_, ⟨w, hw, rfl⟩, rfl⟩
    exact hstep2 w hw

theorem mem_closureWOT_iff (T : ConcreteTRO H₁ H₂) (X : H₁ →L[ℂ] H₂) :
    X ∈ T.closureWOT ↔ ContinuousLinearMapWOT.ofCLM X ∈
      closure (ContinuousLinearMapWOT.ofCLM '' (T : Set (H₁ →L[ℂ] H₂))) :=
  Iff.rfl

theorem le_closureWOT (T : ConcreteTRO H₁ H₂) : T ≤ T.closureWOT :=
  fun _ hX ↦ subset_closure ⟨_, hX, rfl⟩

theorem closureWOT_mono {T₁ T₂ : ConcreteTRO H₁ H₂} (h : T₁ ≤ T₂) :
    T₁.closureWOT ≤ T₂.closureWOT :=
  fun _ hX ↦ closure_mono (Set.image_mono h) hX

theorem closureWOT_le_iff_of_isClosed_wot {T₁ T₂ : ConcreteTRO H₁ H₂}
    (h₂ : IsClosed (ContinuousLinearMapWOT.ofCLM '' (T₂ : Set (H₁ →L[ℂ] H₂)))) :
    T₁.closureWOT ≤ T₂ ↔ T₁ ≤ T₂ := by
  constructor
  · exact (le_closureWOT T₁).trans
  · intro h X hX
    have hsub : closure (ContinuousLinearMapWOT.ofCLM '' (T₁ : Set (H₁ →L[ℂ] H₂))) ⊆
        ContinuousLinearMapWOT.ofCLM '' (T₂ : Set (H₁ →L[ℂ] H₂)) :=
      closure_minimal (Set.image_mono h) h₂
    obtain ⟨Y, hY, hYX⟩ := hsub hX
    rwa [ContinuousLinearMapWOT.ofCLM_injective hYX] at hY

theorem isClosed_wot_closureWOT (T : ConcreteTRO H₁ H₂) :
    IsClosed (ContinuousLinearMapWOT.ofCLM '' (T.closureWOT : Set (H₁ →L[ℂ] H₂))) := by
  have heq : ContinuousLinearMapWOT.ofCLM '' (T.closureWOT : Set (H₁ →L[ℂ] H₂)) =
      closure (ContinuousLinearMapWOT.ofCLM '' (T : Set (H₁ →L[ℂ] H₂))) := by
    ext A; obtain ⟨X, rfl⟩ := ContinuousLinearMapWOT.ofCLM_surjective A
    simp only [Set.mem_image, SetLike.mem_coe, ContinuousLinearMapWOT.ofCLM_injective.eq_iff,
      exists_eq_right, mem_closureWOT_iff]
  rw [heq]; exact isClosed_closure

/-- The weak-operator closure of the operator-norm closure of a concrete TRO agrees with its
weak-operator closure. -/
theorem closureWOT_closureNorm_eq_closureWOT (T : ConcreteTRO H₁ H₂) :
    T.closureNorm.closureWOT = T.closureWOT := by
  refine le_antisymm ?_ (closureWOT_mono T.le_closureNorm)
  rw [closureWOT_le_iff_of_isClosed_wot T.isClosed_wot_closureWOT]
  intro X hX
  have hX' : X ∈ closure (T : Set (H₁ →L[ℂ] H₂)) := by
    rw [← coe_toSubmodule, ← Submodule.topologicalClosure_coe]; exact hX
  have hc : Continuous (ContinuousLinearMapWOT.ofCLM : (H₁ →L[ℂ] H₂) → (H₁ →WOT[ℂ] H₂)) :=
    ContinuousLinearMapWOT.continuous_ofCLM
  exact image_closure_subset_closure_image hc ⟨X, hX', rfl⟩

end Basic

end ConcreteTRO

/-- A concrete $W^*$-TRO on a complex Hilbert space `H`: a `ConcreteTRO H H` whose image under
`ContinuousLinearMapWOT.ofCLM` is closed in the weak operator topology. -/
@[ext] structure ConcreteWStarTRO (H : Type*)
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    extends ConcreteTRO H H where
  /-- The underlying operator space is closed in the weak operator topology. -/
  isClosed_wot' : IsClosed (ContinuousLinearMapWOT.ofCLM '' (toConcreteTRO : Set (H →L[ℂ] H)))

namespace ConcreteWStarTRO

section Basic

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

instance instSetLike : SetLike (ConcreteWStarTRO H) (H →L[ℂ] H) where
  coe T := (T.toConcreteTRO : Set (H →L[ℂ] H))
  coe_injective := by
    intro T₁ T₂ h
    cases T₁; cases T₂; congr; exact SetLike.coe_injective h

@[simp] theorem mem_toConcreteTRO {T : ConcreteWStarTRO H} {X : H →L[ℂ] H} :
    X ∈ T.toConcreteTRO ↔ X ∈ T := Iff.rfl

theorem mem_toSubmodule {T : ConcreteWStarTRO H} {X : H →L[ℂ] H} :
    X ∈ T.toSubmodule ↔ X ∈ T := Iff.rfl

theorem isClosed_wot (T : ConcreteWStarTRO H) :
    IsClosed (ContinuousLinearMapWOT.ofCLM '' (T : Set (H →L[ℂ] H))) :=
  T.isClosed_wot'

/-- Every concrete `ConcreteWStarTRO H` is also closed in the ultraweak topology. -/
theorem isClosed_ultraweak (T : ConcreteWStarTRO H) :
    IsClosed (TauCeti.ContinuousLinearMapUltraweak.ofCLM '' (T : Set (H →L[ℂ] H))) := by
  convert T.isClosed_wot.preimage
    TauCeti.ContinuousLinearMapUltraweak.continuous_toWOT using 1
  ext ⟨A⟩; simp [ContinuousLinearMapWOT.ofCLM_injective.mem_set_image]

/-- Any concrete `VonNeumannAlgebra H` gives a `ConcreteWStarTRO H`. -/
def ofVonNeumannAlgebra (M : VonNeumannAlgebra H) : ConcreteWStarTRO H where
  toConcreteTRO :=
    { toSubmodule := M.toStarSubalgebra.toSubmodule
      triple_mem' := fun {X Y Z} hX hY hZ ↦ by
        have hY' : Y.adjoint ∈ M := by
          rw [← ContinuousLinearMap.star_eq_adjoint]
          exact M.star_mem' hY
        exact M.mul_mem' hX (M.mul_mem' hY' hZ) }
  isClosed_wot' := by
    have hclosed : IsClosed (ContinuousLinearMapWOT.ofCLM ''
        (M : Set (H →L[ℂ] H)).centralizer.centralizer) :=
      (M : Set (H →L[ℂ] H)).centralizer.isClosed_image_ofCLM_centralizer
    rwa [M.centralizer_centralizer] at hclosed

@[simp] theorem mem_ofVonNeumannAlgebra {M : VonNeumannAlgebra H} {X : H →L[ℂ] H} :
    X ∈ ofVonNeumannAlgebra M ↔ X ∈ M := Iff.rfl

/-- WOT closure of a `ConcreteTRO H H` packaged as a `ConcreteWStarTRO H`. -/
def closureWOT (T : ConcreteTRO H H) : ConcreteWStarTRO H where
  toConcreteTRO := T.closureWOT
  isClosed_wot' := T.isClosed_wot_closureWOT

@[simp] theorem mem_closureWOT_iff (T : ConcreteTRO H H) (X : H →L[ℂ] H) :
    X ∈ closureWOT T ↔ X ∈ T.closureWOT := Iff.rfl

/-- The top `ConcreteWStarTRO H`, equal to all of `H →L[ℂ] H`. -/
def top : ConcreteWStarTRO H where
  toConcreteTRO := ⊤
  isClosed_wot' := by
    have heq : ContinuousLinearMapWOT.ofCLM '' ((⊤ : ConcreteTRO H H) : Set (H →L[ℂ] H)) =
        Set.univ := by
      ext A; obtain ⟨X, rfl⟩ := ContinuousLinearMapWOT.ofCLM_surjective A
      simp [ContinuousLinearMapWOT.ofCLM_injective.eq_iff]
    rw [heq]; exact isClosed_univ

/-- The bottom `ConcreteWStarTRO H`, equal to `{0}`. -/
def bot : ConcreteWStarTRO H where
  toConcreteTRO := ⊥
  isClosed_wot' := by
    have heq : ContinuousLinearMapWOT.ofCLM '' ((⊥ : ConcreteTRO H H) : Set (H →L[ℂ] H)) =
        {(0 : H →WOT[ℂ] H)} := by
      ext A; obtain ⟨X, rfl⟩ := ContinuousLinearMapWOT.ofCLM_surjective A
      simp [ContinuousLinearMapWOT.ofCLM_injective.eq_iff, eq_comm]
    rw [heq]; exact isClosed_singleton

@[simp] theorem mem_top (X : H →L[ℂ] H) : X ∈ (top : ConcreteWStarTRO H) := trivial

@[simp] theorem mem_bot (X : H →L[ℂ] H) : X ∈ (bot : ConcreteWStarTRO H) ↔ X = 0 :=
  Submodule.mem_bot ℂ

end Basic

end ConcreteWStarTRO

end OperatorSpace

/-! ### Section 2: Spatial and Corner-Compression Permanence of Injectivity -/

section SpatialAndCompression

namespace ContinuousLinearMap

variable {H₁ H₂ K₁ K₂ : Type*}
  [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
  [NormedAddCommGroup K₁] [InnerProductSpace ℂ K₁]
  [NormedAddCommGroup K₂] [InnerProductSpace ℂ K₂]

/-- Two-sided operator composition map `T ↦ B ∘L T ∘L A` from `H₁ →L[ℂ] H₂` to `K₁ →L[ℂ] K₂`. -/
def compLeftRight (B : H₂ →L[ℂ] K₂) (A : K₁ →L[ℂ] H₁) :
    (H₁ →L[ℂ] H₂) →L[ℂ] (K₁ →L[ℂ] K₂) :=
  ((ContinuousLinearMap.compL ℂ K₁ H₂ K₂) B).comp
    ((ContinuousLinearMap.compL ℂ K₁ H₁ H₂).flip A)

@[simp] theorem compLeftRight_apply (B : H₂ →L[ℂ] K₂) (A : K₁ →L[ℂ] H₁)
    (T : H₁ →L[ℂ] H₂) :
    compLeftRight B A T = B.comp (T.comp A) := rfl

private lemma blockCLM_compLeftRight_eq {m n : ℕ} (B : H₂ →L[ℂ] K₂) (A : K₁ →L[ℂ] H₁)
    (T : Matrix (Fin m) (Fin n) (H₁ →L[ℂ] H₂)) :
    blockCLM (T.map (compLeftRight B A)) =
      (blockCLM (Matrix.diagonal fun _ : Fin m ↦ B)).comp
        ((blockCLM T).comp (blockCLM (Matrix.diagonal fun _ : Fin n ↦ A))) := by
  ext ξ i
  simp only [blockCLM_apply, Matrix.map_apply, compLeftRight_apply, comp_apply,
    Matrix.diagonal_apply]
  have hL : (∑ j : Fin m, (if i = j then B else 0)
      (∑ k : Fin n, T j k (∑ l : Fin n, (if k = l then A else 0) (ξ l)))) =
      B (∑ k : Fin n, T i k (∑ l : Fin n, (if k = l then A else 0) (ξ l))) := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji; simp [Ne.symm hji]
    · intro hi; exact (hi (Finset.mem_univ i)).elim
  rw [hL, map_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.sum_eq_single k]
  · simp
  · intro l _ hlk; simp [Ne.symm hlk]
  · intro hk; exact (hk (Finset.mem_univ k)).elim

private lemma norm_blockCLM_diagonal_le {m : ℕ} {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    (U : E →L[ℂ] F) :
    ‖blockCLM (Matrix.diagonal fun _ : Fin m ↦ U)‖ ≤ ‖U‖ := by
  refine opNorm_le_bound _ (norm_nonneg U) fun ξ ↦ ?_
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg U) (norm_nonneg _))).mp ?_
  rw [PiLp.norm_sq_eq_of_L2, mul_pow, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hval : (blockCLM (Matrix.diagonal fun _ : Fin m ↦ U) ξ).ofLp i = U (ξ.ofLp i) := by
    simp only [blockCLM_apply, Matrix.diagonal_apply]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji; simp [Ne.symm hji]
    · intro hi; exact (hi (Finset.mem_univ i)).elim
  change ‖(blockCLM (Matrix.diagonal fun _ : Fin m ↦ U) ξ).ofLp i‖ ^ 2 ≤
    ‖U‖ ^ 2 * ‖ξ.ofLp i‖ ^ 2
  rw [hval, ← mul_pow]
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg U) (norm_nonneg _))).mpr
    (U.le_opNorm (ξ.ofLp i))

/-- **Two-sided contraction complete boundedness:** if `‖B‖ ≤ 1` and `‖A‖ ≤ 1`, then
`T ↦ B ∘L T ∘L A` is a complete contraction `(H₁ →L[ℂ] H₂) →L[ℂ] (K₁ →L[ℂ] K₂)`. -/
theorem isCompleteContraction_compLeftRight {B : H₂ →L[ℂ] K₂} {A : K₁ →L[ℂ] H₁}
    (hB : ‖B‖ ≤ 1) (hA : ‖A‖ ≤ 1) :
    (compLeftRight B A).IsCompleteContraction ℂ := by
  rw [ContinuousLinearMap.isCompleteContraction_iff_forall_matrixNorm_le]
  intro m n T
  rw [ContinuousLinearMap.matrixNorm_apply, ContinuousLinearMap.matrixNorm_apply,
    blockCLM_compLeftRight_eq]
  have h1 := opNorm_comp_le (blockCLM (Matrix.diagonal fun _ : Fin m ↦ B))
    ((blockCLM T).comp (blockCLM (Matrix.diagonal fun _ : Fin n ↦ A)))
  have h2 := opNorm_comp_le (blockCLM T) (blockCLM (Matrix.diagonal fun _ : Fin n ↦ A))
  have hB' := (norm_blockCLM_diagonal_le (m := m) B).trans hB
  have hA' := (norm_blockCLM_diagonal_le (m := n) A).trans hA
  have hright : ‖(blockCLM T).comp (blockCLM (Matrix.diagonal fun _ : Fin n ↦ A))‖ ≤
      ‖blockCLM T‖ * 1 :=
    h2.trans (mul_le_mul_of_nonneg_left hA' (norm_nonneg (blockCLM T)))
  have hright_nonneg :
      0 ≤ ‖(blockCLM T).comp (blockCLM (Matrix.diagonal fun _ : Fin n ↦ A))‖ :=
    norm_nonneg ((blockCLM T).comp (blockCLM (Matrix.diagonal fun _ : Fin n ↦ A)))
  calc ‖(blockCLM (Matrix.diagonal fun _ : Fin m ↦ B)).comp
          ((blockCLM T).comp (blockCLM (Matrix.diagonal fun _ : Fin n ↦ A)))‖
      ≤ ‖blockCLM (Matrix.diagonal fun _ : Fin m ↦ B)‖ *
          ‖(blockCLM T).comp (blockCLM (Matrix.diagonal fun _ : Fin n ↦ A))‖ := h1
    _ ≤ 1 * (‖blockCLM T‖ * 1) := mul_le_mul hB' hright hright_nonneg zero_le_one
    _ = ‖blockCLM T‖ := by ring

end ContinuousLinearMap

namespace Submodule

private lemma norm_linearIsometryEquiv_le_one {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] (U : E ≃ₗᵢ[ℂ] F) :
    ‖U.toLinearIsometry.toContinuousLinearMap‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by
    rw [one_mul]; change ‖U x‖ ≤ ‖x‖; rw [U.norm_map]

/-- **Two-sided spatial unitary invariance of injective concrete operator spaces:** if
`U₁ : H ≃ₗᵢ[ℂ] K` and `U₂ : H ≃ₗᵢ[ℂ] K` are Hilbert space unitary equivalences, then
`E ≤ (H →L[ℂ] H)` is injective implies its two-sided unitary image inside `K →L[ℂ] K`
is injective. -/
theorem isInjectiveOpSpace_of_linearIsometryEquiv_left_right.{u}
    {H K : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (U₂ : H ≃ₗᵢ[ℂ] K) (U₁ : H ≃ₗᵢ[ℂ] K) {E : Submodule ℂ (H →L[ℂ] H)}
    (hE : E.IsInjectiveOpSpace) :
    (E.map (ContinuousLinearMap.compLeftRight U₂.toLinearIsometry.toContinuousLinearMap
      U₁.symm.toLinearIsometry.toContinuousLinearMap).toLinearMap).IsInjectiveOpSpace := by
  let L : (H →L[ℂ] H) →L[ℂ] (K →L[ℂ] K) :=
    ContinuousLinearMap.compLeftRight U₂.toLinearIsometry.toContinuousLinearMap
      U₁.symm.toLinearIsometry.toContinuousLinearMap
  let R : (K →L[ℂ] K) →L[ℂ] (H →L[ℂ] H) :=
    ContinuousLinearMap.compLeftRight U₂.symm.toLinearIsometry.toContinuousLinearMap
      U₁.toLinearIsometry.toContinuousLinearMap
  have hL_cc : L.IsCompleteContraction ℂ :=
    ContinuousLinearMap.isCompleteContraction_compLeftRight
      (norm_linearIsometryEquiv_le_one U₂) (norm_linearIsometryEquiv_le_one U₁.symm)
  have hR_cc : R.IsCompleteContraction ℂ :=
    ContinuousLinearMap.isCompleteContraction_compLeftRight
      (norm_linearIsometryEquiv_le_one U₂.symm) (norm_linearIsometryEquiv_le_one U₁)
  have hLR : L.comp R = ContinuousLinearMap.id ℂ (K →L[ℂ] K) := by
    ext T v
    change U₂ (U₂.symm (T (U₁ (U₁.symm v)))) = T v
    simp
  have hRL : R.comp L = ContinuousLinearMap.id ℂ (H →L[ℂ] H) := by
    ext T v
    change U₂.symm (U₂ (T (U₁.symm (U₁ v)))) = T v
    simp
  obtain ⟨P, hP_cc, hP_idem, hP_range⟩ :=
    (Submodule.isInjectiveOpSpace_iff_exists_cc_idempotent E).mp hE
  rw [Submodule.isInjectiveOpSpace_iff_exists_cc_idempotent]
  let Q : (K →L[ℂ] K) →L[ℂ] (K →L[ℂ] K) := L.comp (P.comp R)
  have hQ_cc : Q.IsCompleteContraction ℂ := by
    rw [ContinuousLinearMap.isCompleteContraction_iff] at hL_cc hP_cc hR_cc ⊢
    exact (ContinuousLinearMap.ecbNorm_comp_le _ _).trans <|
      mul_le_one' hL_cc ((ContinuousLinearMap.ecbNorm_comp_le _ _).trans (mul_le_one' hP_cc hR_cc))
  have hQ_idem : Q.comp Q = Q := by
    ext T v
    have hRLx : ∀ X, R (L X) = X := fun X ↦ DFunLike.congr_fun hRL X
    have hPPx : ∀ X, P (P X) = P X := fun X ↦ DFunLike.congr_fun hP_idem X
    change (L (P (R (L (P (R T)))))) v = (L (P (R T))) v
    rw [hRLx, hPPx]
  have hQ_range : LinearMap.range Q.toLinearMap = E.map L.toLinearMap := by
    ext T; constructor
    · rintro ⟨S, rfl⟩
      exact ⟨P (R S), hP_range ▸ ⟨R S, rfl⟩, rfl⟩
    · rintro ⟨X, hX, rfl⟩
      obtain ⟨Y, hY⟩ := hP_range ▸ hX
      refine ⟨L Y, ?_⟩
      have hRLy : R (L Y) = Y := DFunLike.congr_fun hRL Y
      have hPY : P Y = X := hY
      change L (P (R (L Y))) = L X
      rw [hRLy, hPY]
  exact ⟨Q, hQ_cc, hQ_idem, hQ_range⟩

/-- Spatial unitary conjugation invariance for `Submodule.IsInjectiveOpSpace`. -/
theorem isInjectiveOpSpace_of_linearIsometryEquiv_conj.{u}
    {H K : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (U : H ≃ₗᵢ[ℂ] K) {E : Submodule ℂ (H →L[ℂ] H)} (hE : E.IsInjectiveOpSpace) :
    (E.map (U.conjStarAlgEquiv.toAlgEquiv.toLinearEquiv.toLinearMap)).IsInjectiveOpSpace := by
  convert isInjectiveOpSpace_of_linearIsometryEquiv_left_right U U hE using 1
  ext T; constructor
  · rintro ⟨X, hX, rfl⟩
    exact ⟨X, hX, by ext v; rfl⟩
  · rintro ⟨X, hX, rfl⟩
    exact ⟨X, hX, by ext v; rfl⟩

/-- **Von Neumann corner compression permanence:** if `E ≤ (H →L[ℂ] H)` is an injective concrete
operator space and projections/contractions `P₂, P₁` satisfy `P₂ E P₁ ⊆ E`, then the corner
submodule `E.map (compLeftRight P₂ P₁)` is injective. -/
theorem isInjectiveOpSpace_compress_proj.{u}
    {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {E : Submodule ℂ (H →L[ℂ] H)} (hE : E.IsInjectiveOpSpace)
    (P₂ P₁ : H →L[ℂ] H) (hP₂_idem : P₂.comp P₂ = P₂) (hP₁_idem : P₁.comp P₁ = P₁)
    (hP₂_norm : ‖P₂‖ ≤ 1) (hP₁_norm : ‖P₁‖ ≤ 1)
    (hstable : ∀ X ∈ E, P₂.comp (X.comp P₁) ∈ E) :
    (E.map (ContinuousLinearMap.compLeftRight P₂ P₁).toLinearMap).IsInjectiveOpSpace := by
  obtain ⟨Φ, hΦ_cc, hΦ_idem, hΦ_range⟩ :=
    (Submodule.isInjectiveOpSpace_iff_exists_cc_idempotent E).mp hE
  rw [Submodule.isInjectiveOpSpace_iff_exists_cc_idempotent]
  let C : (H →L[ℂ] H) →L[ℂ] (H →L[ℂ] H) := ContinuousLinearMap.compLeftRight P₂ P₁
  have hC_cc : C.IsCompleteContraction ℂ :=
    ContinuousLinearMap.isCompleteContraction_compLeftRight hP₂_norm hP₁_norm
  have hC_idem : C.comp C = C := by
    ext T v
    have h2 := DFunLike.congr_fun hP₂_idem (T (P₁ (P₁ v)))
    have h1 := DFunLike.congr_fun hP₁_idem v
    change P₂ (P₂ (T (P₁ (P₁ v)))) = P₂ (T (P₁ v))
    rw [ContinuousLinearMap.comp_apply] at h2 h1
    rw [h2, h1]
  let Q : (H →L[ℂ] H) →L[ℂ] (H →L[ℂ] H) := C.comp Φ
  have hQ_cc : Q.IsCompleteContraction ℂ := by
    rw [ContinuousLinearMap.isCompleteContraction_iff] at hC_cc hΦ_cc ⊢
    exact (ContinuousLinearMap.ecbNorm_comp_le _ _).trans (mul_le_one' hC_cc hΦ_cc)
  have hΦ_fix : ∀ X ∈ E, Φ X = X := fun X hX ↦ by
    obtain ⟨Y, rfl⟩ := hΦ_range ▸ hX
    exact DFunLike.congr_fun hΦ_idem Y
  have hQ_idem : Q.comp Q = Q := by
    ext T v
    have hmem : C (Φ T) ∈ E := hstable (Φ T) (hΦ_range ▸ ⟨T, rfl⟩)
    have hCC := DFunLike.congr_fun hC_idem (Φ T)
    rw [ContinuousLinearMap.comp_apply] at hCC
    change (C (Φ (C (Φ T)))) v = (C (Φ T)) v
    rw [hΦ_fix _ hmem, hCC]
  have hQ_range : LinearMap.range Q.toLinearMap = E.map C.toLinearMap := by
    ext T; constructor
    · rintro ⟨S, rfl⟩
      exact ⟨Φ S, hΦ_range ▸ ⟨S, rfl⟩, rfl⟩
    · rintro ⟨X, hX, rfl⟩
      exact ⟨X, congrArg C (hΦ_fix X hX)⟩
  exact ⟨Q, hQ_cc, hQ_idem, hQ_range⟩

/-- The zero operator space `⊥ ≤ (H →L[ℂ] H)` is injective (via the zero projection). -/
theorem isInjectiveOpSpace_bot.{u}
    {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] :
    (⊥ : Submodule ℂ (H →L[ℂ] H)).IsInjectiveOpSpace := by
  rw [Submodule.isInjectiveOpSpace_iff_exists_cc_idempotent]
  refine ⟨0, ?_, by simp, by ext T; simp⟩
  rw [ContinuousLinearMap.isCompleteContraction_iff_forall_matrixNorm_le]
  intro m n x
  have h0 : x.map (0 : (H →L[ℂ] H) →L[ℂ] (H →L[ℂ] H)) = 0 := by ext i j; simp
  rw [h0, OperatorSpace.matrixNorm_zero]
  exact OperatorSpace.matrixNorm_nonneg x

end Submodule

end SpatialAndCompression

/-- Finite-dimensional witness: the top and bottom $W^*$-TROs on `EuclideanSpace ℂ (Fin 2)` are
both injective concrete operator spaces, and the identity operator distinguishes them. -/
theorem OperatorSpace.ConcreteWStarTRO.witness_fin2_wStarTRO :
    (OperatorSpace.ConcreteWStarTRO.top :
        OperatorSpace.ConcreteWStarTRO (EuclideanSpace ℂ (Fin 2))).toSubmodule.IsInjectiveOpSpace ∧
    (OperatorSpace.ConcreteWStarTRO.bot :
        OperatorSpace.ConcreteWStarTRO (EuclideanSpace ℂ (Fin 2))).toSubmodule.IsInjectiveOpSpace ∧
    ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin 2)) ∈
      (OperatorSpace.ConcreteWStarTRO.top :
        OperatorSpace.ConcreteWStarTRO (EuclideanSpace ℂ (Fin 2))) ∧
    ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin 2)) ∉
      (OperatorSpace.ConcreteWStarTRO.bot :
        OperatorSpace.ConcreteWStarTRO (EuclideanSpace ℂ (Fin 2))) := by
  refine ⟨Submodule.isInjectiveOpSpace_top, Submodule.isInjectiveOpSpace_bot, trivial, ?_⟩
  rw [OperatorSpace.ConcreteWStarTRO.mem_bot]; intro h
  have h1 := congrArg (fun v : EuclideanSpace ℂ (Fin 2) ↦ v 0)
    (DFunLike.congr_fun h (EuclideanSpace.single (0 : Fin 2) (1 : ℂ)))
  simp at h1

end

