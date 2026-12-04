module

public import PaperLib.ModelTheory.NIP.KeislerMeasure.Basic
public import PaperLib.ModelTheory.Semantics.Lindenbaum.StoneDuality
public import Mathlib.Analysis.LocallyConvex.WeakDual
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Regular
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.Topology.Algebra.Module.Spaces.WeakDual
public import Mathlib.Topology.ContinuousMap.Compact
public import TauCeti.MeasureTheory.Integral.ContinuousMap

import PaperLib.GroupTheory.Amenable.FixedPoint
import Mathlib.Topology.Algebra.Module.LocallyConvex
import Mathlib.Topology.Connected.Separation
import TauCeti.MeasureTheory.Integral.RieszMarkovKakutani.Compact

/-!
# Topology, Locally Convex Geometry, and Riesz–Markov–Kakutani Duality for Keisler Measures

This module equips `FirstOrder.Language.KeislerMeasure L A α` with its canonical evaluation
(weak-star) topology and establishes its topological, convex-geometric, and measure-theoretic
foundations:

1. **Evaluation Topology and Compact Convexity**:
   `PaperLib.FirstOrder.Language.KeislerMeasure.instTopologicalSpace` induces the subspace topology
   from the product space `L.DefinableSet A α → ℝ` via
   `PaperLib.FirstOrder.Language.KeislerMeasure.toFunMap`. Its image is closed in
   `[0, 1]^{L.DefinableSet A α}` and convex, yielding `CompactSpace`, `T2Space`, continuity of
   evaluations, restrictions, coordinate projections, pushforwards, automorphism homeomorphisms
   `PaperLib.FirstOrder.Language.KeislerMeasure.autPushforwardHomeomorph`, and the topological
   embedding `diracType : S_α(A) ↪ 𝔐_α(A)`.
2. **Automorphism Fixed-Point Theorem**:
   `PaperLib.FirstOrder.Language.KeislerMeasure.exists_autPushforward_fixedPoint` applies the
   Markov–Kakutani fixed-point theorem in the Hausdorff locally convex space
   `L.DefinableSet Set.univ α → ℝ` to prove that every nonempty compact convex subset of
   `L.KeislerMeasure Set.univ α` invariant under `autPushforward σ` contains a `σ`-fixed measure.
3. **Riesz–Markov–Kakutani Borel Measure Correspondence and Weak-Star Embedding**: for
   `X := (L[[A]].completeTheory M).CompleteType α` (equipped with its Borel σ-algebra), every
   Keisler measure `μ : L.KeislerMeasure A α` defines a positive norm-`1` linear functional
   `PaperLib.FirstOrder.Language.KeislerMeasure.integralCLM μ : StrongDual ℝ C(X, ℝ)` and
   corresponds bijectively to a unique regular Borel probability measure
   `PaperLib.FirstOrder.Language.KeislerMeasure.toBorelMeasure μ` on `X` satisfying
   `(μ.toBorelMeasure).real D.typeSet = μ D`. Moreover,
   `PaperLib.FirstOrder.Language.KeislerMeasure.toWeakDual` embeds `L.KeislerMeasure A α`
   topologically as a compact convex subset of `WeakDual ℝ C(X, ℝ)`.

## Main definitions

- `PaperLib.FirstOrder.Language.KeislerMeasure.toFunMap`,
  `PaperLib.FirstOrder.Language.KeislerMeasure.instTopologicalSpace`,
  `PaperLib.FirstOrder.Language.KeislerMeasure.autPushforwardHomeomorph`,
  `PaperLib.FirstOrder.Language.KeislerMeasure.clopenIndicator`,
  `PaperLib.FirstOrder.Language.KeislerMeasure.integralLinearMap`,
  `PaperLib.FirstOrder.Language.KeislerMeasure.integralCLM`,
  `PaperLib.FirstOrder.Language.KeislerMeasure.toWeakDual`,
  `PaperLib.FirstOrder.Language.KeislerMeasure.toBorelMeasure`,
  `PaperLib.FirstOrder.Language.KeislerMeasure.ofBorelMeasure`

## Main results

- `PaperLib.FirstOrder.Language.KeislerMeasure.isEmbedding_toFunMap`,
  `PaperLib.FirstOrder.Language.KeislerMeasure.instCompactSpace`,
  `PaperLib.FirstOrder.Language.KeislerMeasure.instT2Space`,
  `PaperLib.FirstOrder.Language.KeislerMeasure.isCompact_range_toFunMap`,
  `PaperLib.FirstOrder.Language.KeislerMeasure.convex_range_toFunMap`,
  `PaperLib.FirstOrder.Language.KeislerMeasure.continuous_eval`,
  `PaperLib.FirstOrder.Language.KeislerMeasure.continuous_comap`,
  `PaperLib.FirstOrder.Language.KeislerMeasure.continuous_restrict`,
  `PaperLib.FirstOrder.Language.KeislerMeasure.continuous_projLeft`,
  `PaperLib.FirstOrder.Language.KeislerMeasure.continuous_projRight`,
  `PaperLib.FirstOrder.Language.KeislerMeasure.continuous_autPushforward`,
  `PaperLib.FirstOrder.Language.KeislerMeasure.isEmbedding_diracType`
- `PaperLib.FirstOrder.Language.KeislerMeasure.exists_autPushforward_fixedPoint`
- `PaperLib.FirstOrder.Language.KeislerMeasure.toBorelMeasure_isProbabilityMeasure`,
  `PaperLib.FirstOrder.Language.KeislerMeasure.toBorelMeasure_regular`,
  `PaperLib.FirstOrder.Language.KeislerMeasure.toBorelMeasure_real_typeSet`,
  `PaperLib.FirstOrder.Language.KeislerMeasure.borelMeasure_eq_of_forall_typeSet_eq`,
  `PaperLib.FirstOrder.Language.KeislerMeasure.ofBorelMeasure_toBorelMeasure`,
  `PaperLib.FirstOrder.Language.KeislerMeasure.toBorelMeasure_ofBorelMeasure`,
  `PaperLib.FirstOrder.Language.KeislerMeasure.isEmbedding_toWeakDual`,
  `PaperLib.FirstOrder.Language.KeislerMeasure.convex_range_toWeakDual`

## References

- P. Simon, *A Guide to NIP Theories*, Lecture Notes in Logic **44**, Cambridge University Press,
  2015, doi:10.1017/CBO9781107415133.
- E. Hrushovski, Y. Peterzil, and A. Pillay, *Groups, measures, and the NIP*, J. Amer. Math. Soc.
  **21** (2008), doi:10.1090/S0894-0347-07-00558-9.
- W. Rudin, *Real and Complex Analysis*, 3rd ed., McGraw-Hill, 1987.
-/

public section

universe u v u' v' w w' u₁ u₂ u₃

open FirstOrder FirstOrder.Language Set Topology Filter MeasureTheory
open PaperLib.FirstOrder.Language
open scoped PaperLib.FirstOrder

namespace PaperLib.FirstOrder.Language

namespace KeislerMeasure

/-! ### 1. Evaluation Topology, Compactness, Continuity, and Fixed-Point Theorem -/

section EvaluationTopology

variable {L : Language.{u, v}} {M : Type w} [L.Structure M]
variable {A B : Set M} {α : Type u₁} {β : Type u₂}

/-- Evaluation embedding of `L.KeislerMeasure A α` into the locally convex product space
`L.DefinableSet A α → ℝ`. -/
@[expose] def toFunMap (μ : L.KeislerMeasure A α) : L.DefinableSet A α → ℝ :=
  fun D ↦ μ D

/-- Evaluation of `KeislerMeasure.toFunMap`. -/
@[simp, grind =]
theorem toFunMap_apply (μ : L.KeislerMeasure A α) (D : L.DefinableSet A α) :
    toFunMap μ D = μ D := by rfl

/-- `toFunMap` is injective. -/
theorem toFunMap_injective : Function.Injective (toFunMap (L := L) (A := A) (α := α)) :=
  fun _ _ h ↦ FirstOrder.Language.KeislerMeasure.ext fun D ↦ congrFun h D

/-- The evaluation (weak-star) topology on `L.KeislerMeasure A α`, induced from the product
topology on `L.DefinableSet A α → ℝ`. -/
instance instTopologicalSpace : TopologicalSpace (L.KeislerMeasure A α) :=
  TopologicalSpace.induced toFunMap inferInstance

/-- `toFunMap` is a topological embedding into `L.DefinableSet A α → ℝ`. -/
theorem isEmbedding_toFunMap :
    Topology.IsEmbedding (toFunMap (L := L) (A := A) (α := α)) :=
  ⟨⟨rfl⟩, toFunMap_injective⟩

/-- `toFunMap` is continuous. -/
theorem continuous_toFunMap : Continuous (toFunMap (L := L) (A := A) (α := α)) :=
  isEmbedding_toFunMap.continuous

/-- Evaluation at any definable set `D` is continuous on `L.KeislerMeasure A α`. -/
theorem continuous_eval (D : L.DefinableSet A α) :
    Continuous (fun μ : L.KeislerMeasure A α ↦ μ D) :=
  (continuous_apply D).comp continuous_toFunMap

/-- `L.KeislerMeasure A α` is a Hausdorff space. -/
instance instT2Space : T2Space (L.KeislerMeasure A α) :=
  isEmbedding_toFunMap.t2Space

/-- A function `f : L.DefinableSet A α → ℝ` lies in `Set.range toFunMap` iff it satisfies the
Keisler measure axioms. -/
theorem mem_range_toFunMap_iff (f : L.DefinableSet A α → ℝ) :
    f ∈ Set.range (toFunMap (L := L) (A := A) (α := α)) ↔
      f ⊥ = 0 ∧ f ⊤ = 1 ∧ (∀ D, 0 ≤ f D) ∧
        (∀ D E, Disjoint D E → f (D ⊔ E) = f D + f E) := by
  constructor
  · rintro ⟨μ, rfl⟩
    exact ⟨μ.map_bot, μ.map_top, μ.apply_nonneg, fun _ _ h ↦ μ.map_sup_disjoint h⟩
  · rintro ⟨hbot, htop, hnn, hadd⟩
    exact ⟨⟨f, hbot, htop, hnn, hadd⟩, rfl⟩

/-- `Set.range toFunMap` is closed in `L.DefinableSet A α → ℝ`. -/
theorem isClosed_range_toFunMap :
    IsClosed (Set.range (toFunMap (L := L) (A := A) (α := α))) := by
  have heq : Set.range (toFunMap (L := L) (A := A) (α := α)) =
      {f | f ⊥ = 0} ∩ {f | f ⊤ = 1} ∩
        (⋂ D : L.DefinableSet A α, {f | 0 ≤ f D}) ∩
        (⋂ D : L.DefinableSet A α, ⋂ E : L.DefinableSet A α,
          ⋂ _ : Disjoint D E, {f | f (D ⊔ E) = f D + f E}) := by
    ext f
    simp only [mem_range_toFunMap_iff, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq]
    tauto
  rw [heq]
  refine (((isClosed_eq (continuous_apply ⊥) continuous_const).inter
      (isClosed_eq (continuous_apply ⊤) continuous_const)).inter
    (isClosed_iInter fun D ↦ isClosed_le continuous_const (continuous_apply D))).inter
    (isClosed_iInter fun D ↦ isClosed_iInter fun E ↦ isClosed_iInter fun _ ↦
      isClosed_eq (continuous_apply (D ⊔ E)) ((continuous_apply D).add (continuous_apply E)))

/-- `Set.range toFunMap` is compact in `L.DefinableSet A α → ℝ`. -/
theorem isCompact_range_toFunMap :
    IsCompact (Set.range (toFunMap (L := L) (A := A) (α := α))) := by
  have hsub : Set.range (toFunMap (L := L) (A := A) (α := α)) ⊆
      Set.pi Set.univ fun _ : L.DefinableSet A α ↦ Set.Icc (0 : ℝ) 1 := by
    rintro _ ⟨μ, rfl⟩ D _
    exact apply_mem_Icc μ D
  exact (isCompact_univ_pi fun _ ↦ isCompact_Icc).of_isClosed_subset isClosed_range_toFunMap hsub

/-- `Set.range toFunMap` is convex in `L.DefinableSet A α → ℝ`. -/
theorem convex_range_toFunMap :
    Convex ℝ (Set.range (toFunMap (L := L) (A := A) (α := α))) := by
  rintro _ ⟨μ, rfl⟩ _ ⟨ν, rfl⟩ r s hr hs hrs
  refine ⟨convexComb r s hr hs hrs μ ν, ?_⟩
  ext D; simp [toFunMap, Pi.add_apply, Pi.smul_apply, smul_eq_mul]

/-- The space `L.KeislerMeasure A α` of Keisler measures is compact. -/
instance instCompactSpace : CompactSpace (L.KeislerMeasure A α) := by
  rw [← isCompact_univ_iff, isEmbedding_toFunMap.isCompact_iff]
  simpa only [Set.image_univ] using isCompact_range_toFunMap

/-- Continuity criterion into `L.KeislerMeasure A α`: a map `g : Y → L.KeislerMeasure A α` is
continuous iff every evaluation `y ↦ g y D` is continuous. -/
theorem continuous_iff_forall_eval {Y : Type*} [TopologicalSpace Y]
    {g : Y → L.KeislerMeasure A α} :
    Continuous g ↔ ∀ D : L.DefinableSet A α, Continuous fun y ↦ g y D := by
  rw [isEmbedding_toFunMap.continuous_iff, continuous_pi_iff]
  rfl

/-- Pullback `comap f` is continuous. -/
theorem continuous_comap {L' : Language.{u', v'}} {N : Type w'} [L'.Structure N] {C : Set N}
    {δ : Type u₃} (f : BoundedLatticeHom (L'.DefinableSet C δ) (L.DefinableSet A α)) :
    Continuous (comap f : L.KeislerMeasure A α → L'.KeislerMeasure C δ) :=
  continuous_iff_forall_eval.mpr fun D ↦ by
    simpa only [comap_apply] using continuous_eval (f D)

/-- Restriction `μ ↦ μ|_B` (`B ⊆ A`) is continuous. -/
theorem continuous_restrict (hBA : B ⊆ A) :
    Continuous (restrict hBA : L.KeislerMeasure A α → L.KeislerMeasure B α) :=
  continuous_iff_forall_eval.mpr fun D ↦ by
    simpa only [restrict_apply] using continuous_eval (DefinableSet.mono hBA D)

/-- Left coordinate projection `π_x` is continuous. -/
theorem continuous_projLeft :
    Continuous (projLeft : L.KeislerMeasure A (α ⊕ β) → L.KeislerMeasure A α) :=
  continuous_iff_forall_eval.mpr fun D ↦ by
    simpa only [projLeft_apply] using continuous_eval (DefinableSet.cylLeft β D)

/-- Right coordinate projection `π_y` is continuous. -/
theorem continuous_projRight :
    Continuous (projRight : L.KeislerMeasure A (α ⊕ β) → L.KeislerMeasure A β) :=
  continuous_iff_forall_eval.mpr fun E ↦ by
    simpa only [projRight_apply] using continuous_eval (DefinableSet.cylRight α E)

/-- Coordinate swap `swap` is continuous. -/
theorem continuous_swap :
    Continuous (swap : L.KeislerMeasure A (α ⊕ β) → L.KeislerMeasure A (β ⊕ α)) :=
  continuous_iff_forall_eval.mpr fun S ↦ by
    simpa only [swap_apply] using continuous_eval (DefinableSet.relabel Sum.swap S)

/-- Pushforward along a definable map is continuous. -/
theorem continuous_pushforward [Finite β] {f : (α → M) → (β → M)} (hf : A.DefinableMap L f) :
    Continuous (fun μ : L.KeislerMeasure A α ↦ pushforward μ hf) :=
  continuous_iff_forall_eval.mpr fun E ↦ by
    simpa only [pushforward_apply] using continuous_eval (DefinableSet.preimage hf E)

/-- Automorphism pushforward `σ_*` is continuous. -/
theorem continuous_autPushforward (σ : M ≃[L] M) :
    Continuous (autPushforward (α := α) σ) :=
  continuous_iff_forall_eval.mpr fun D ↦ by
    simpa only [autPushforward_apply] using continuous_eval (DefinableSet.mapEquiv σ.symm D)

/-- Automorphism pushforward `σ_*` as a homeomorphism on `L.KeislerMeasure Set.univ α`. -/
noncomputable def autPushforwardHomeomorph (σ : M ≃[L] M) :
    L.KeislerMeasure (Set.univ : Set M) α ≃ₜ L.KeislerMeasure (Set.univ : Set M) α where
  toFun := autPushforward σ
  invFun := autPushforward σ.symm
  left_inv := autPushforward_symm_self σ
  right_inv := autPushforward_self_symm σ
  continuous_toFun := continuous_autPushforward σ
  continuous_invFun := continuous_autPushforward σ.symm

/-- Evaluation of `KeislerMeasure.autPushforwardHomeomorph`. -/
@[simp, grind =]
theorem autPushforwardHomeomorph_apply (σ : M ≃[L] M)
    (ω : L.KeislerMeasure (Set.univ : Set M) α) :
    autPushforwardHomeomorph σ ω = autPushforward σ ω := by rfl

/-- The Dirac map `δ : S_α(A) → 𝔐_α(A)` is a topological embedding (Fact 2.11(5)). -/
theorem isEmbedding_diracType [Nonempty M] :
    Topology.IsEmbedding (diracType (L := L) (M := M) (A := A) (α := α)) := by
  have hcont : Continuous (diracType (L := L) (M := M) (A := A) (α := α)) := by
    rw [continuous_iff_forall_eval]
    intro D
    classical
    have hclopen : IsClopen (DefinableSet.typeSet D) := DefinableSet.isClopen_typeSet D
    rw [continuous_iff_isClosed]
    intro s _
    by_cases h1 : (1 : ℝ) ∈ s <;> by_cases h0 : (0 : ℝ) ∈ s
    · convert isClosed_univ; ext p
      simp only [Set.mem_preimage, Set.mem_univ, iff_true, diracType_apply]
      split_ifs <;> assumption
    · convert hclopen.isClosed; ext p
      simp only [Set.mem_preimage, DefinableSet.mem_typeSet_iff, diracType_apply]
      split_ifs with hp <;> simp [hp, h1, h0]
    · convert hclopen.isOpen.isClosed_compl; ext p
      simp only [Set.mem_preimage, Set.mem_compl_iff, DefinableSet.mem_typeSet_iff, diracType_apply]
      split_ifs with hp <;> simp [hp, h1, h0]
    · convert isClosed_empty; ext p
      simp only [Set.mem_preimage, Set.mem_empty_iff_false, iff_false, diracType_apply]
      split_ifs <;> assumption
  exact (hcont.isClosedEmbedding diracType_injective).isEmbedding

/-- **Automorphism Fixed-Point Theorem for Keisler Measures**: let `σ : M ≃[L] M` be an
automorphism and let `K ⊆ L.KeislerMeasure Set.univ α` be a nonempty compact set closed under
convex combinations and mapped into itself by `autPushforward σ`. Then there exists `ω ∈ K` with
`autPushforward σ ω = ω`. -/
theorem exists_autPushforward_fixedPoint (σ : M ≃[L] M)
    {K : Set (L.KeislerMeasure (Set.univ : Set M) α)} (hKne : K.Nonempty) (hKcomp : IsCompact K)
    (hKconv : ∀ ω₁ ∈ K, ∀ ω₂ ∈ K, ∀ (r s : ℝ) (hr : 0 ≤ r) (hs : 0 ≤ s) (hrs : r + s = 1),
      convexComb r s hr hs hrs ω₁ ω₂ ∈ K)
    (hKinv : ∀ ω ∈ K, autPushforward σ ω ∈ K) :
    ∃ ω ∈ K, autPushforward σ ω = ω := by
  let E := L.DefinableSet (Set.univ : Set M) α → ℝ
  let K' : Set E := toFunMap '' K
  have hK'ne : K'.Nonempty := hKne.image toFunMap
  have hK'comp : IsCompact K' := hKcomp.image continuous_toFunMap
  have hK'conv : Convex ℝ K' := by
    rintro _ ⟨ω₁, h₁, rfl⟩ _ ⟨ω₂, h₂, rfl⟩ r s hr hs hrs
    refine ⟨convexComb r s hr hs hrs ω₁ ω₂, hKconv ω₁ h₁ ω₂ h₂ r s hr hs hrs, ?_⟩
    ext D; rw [toFunMap_apply, convexComb_apply]; rfl
  let Lσ : E →L[ℝ] E :=
    { toLinearMap :=
        { toFun := fun f D ↦ f (DefinableSet.mapEquiv σ.symm D)
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl }
      cont := continuous_pi fun D ↦ continuous_apply (DefinableSet.mapEquiv σ.symm D) }
  let T : E →ᴬ[ℝ] E := Lσ.toContinuousAffineMap
  have hTK' : Set.MapsTo T K' K' := by
    rintro _ ⟨ω, hω, rfl⟩
    refine ⟨autPushforward σ ω, hKinv ω hω, ?_⟩
    ext D
    simp [toFunMap, T, Lσ]
  obtain ⟨f, ⟨ω, hω, rfl⟩, hfix⟩ :=
    exists_fixedPoint_continuousAffineMap hK'ne hK'comp hK'conv T hTK'
  refine ⟨ω, hω, FirstOrder.Language.KeislerMeasure.ext fun D ↦ ?_⟩
  simpa [toFunMap, T, Lσ] using congrFun hfix D

end EvaluationTopology

/-! ### 2. Riesz–Markov–Kakutani Borel Measure Correspondence and Weak-Star Topology -/

section RieszMarkovKakutani

variable {L : Language.{u, v}} {M : Type w} [L.Structure M] [Nonempty M]
variable {A : Set M} {α : Type u₁}

/-- Continuous indicator function `1_{[D]} : C(S_α(A), ℝ)` of the clopen set `D.typeSet`. -/
noncomputable def clopenIndicator (D : L.DefinableSet A α) :
    C((L[[A]].completeTheory M).CompleteType α, ℝ) :=
  ⟨fun p ↦ by classical exact if DefinableSet.memCompleteType D p then 1 else 0, by
    classical
    have hclopen : IsClopen (DefinableSet.typeSet D) := DefinableSet.isClopen_typeSet D
    rw [continuous_iff_isClosed]
    intro s _
    by_cases h1 : (1 : ℝ) ∈ s <;> by_cases h0 : (0 : ℝ) ∈ s
    · convert isClosed_univ; ext p; simp only [Set.mem_preimage, Set.mem_univ, iff_true]
      split_ifs <;> assumption
    · convert hclopen.isClosed; ext p; simp only [Set.mem_preimage, DefinableSet.mem_typeSet_iff]
      split_ifs with hp <;> simp [hp, h1, h0]
    · convert hclopen.isOpen.isClosed_compl; ext p
      simp only [Set.mem_preimage, Set.mem_compl_iff, DefinableSet.mem_typeSet_iff]
      split_ifs with hp <;> simp [hp, h1, h0]
    · convert isClosed_empty; ext p
      simp only [Set.mem_preimage, Set.mem_empty_iff_false, iff_false]
      split_ifs <;> assumption⟩

/-- Evaluation of `KeislerMeasure.clopenIndicator`. -/
@[simp]
theorem clopenIndicator_apply (D : L.DefinableSet A α)
    (p : (L[[A]].completeTheory M).CompleteType α) :
    clopenIndicator D p = by
      classical exact if DefinableSet.memCompleteType D p then 1 else 0 := by
  rfl

/-- `clopenIndicator ⊤ = 1`. -/
@[simp]
theorem clopenIndicator_top :
    clopenIndicator (⊤ : L.DefinableSet A α) =
      (1 : C((L[[A]].completeTheory M).CompleteType α, ℝ)) := by
  classical
  ext p
  have hmem : DefinableSet.memCompleteType (⊤ : L.DefinableSet A α) p := by
    change p ∈ DefinableSet.typeSet (⊤ : L.DefinableSet A α)
    rw [DefinableSet.typeSet_top]; exact Set.mem_univ p
  simp [hmem]

/-- Every continuous function `f : C(S_α(A), ℝ)` is uniformly `ε`-approximated by a finite disjoint
clopen partition step function. -/
theorem exists_clopen_partition_approx
    (f : C((L[[A]].completeTheory M).CompleteType α, ℝ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ (n : ℕ) (D : Fin n → L.DefinableSet A α) (c : Fin n → ℝ),
      Pairwise (Function.onFun Disjoint D) ∧
      Finset.univ.sup D = ⊤ ∧
      ∀ (i : Fin n) (p : (L[[A]].completeTheory M).CompleteType α),
        DefinableSet.memCompleteType (D i) p → |f p - c i| < ε := by
  classical
  let X := (L[[A]].completeTheory M).CompleteType α
  have hloc : ∀ p : X, ∃ U : L.DefinableSet A α,
      p ∈ DefinableSet.typeSet U ∧ ∀ q ∈ DefinableSet.typeSet U, |f q - f p| < ε := by
    intro p
    have hopen : IsOpen (f ⁻¹' Metric.ball (f p) ε) :=
      Metric.isOpen_ball.preimage f.continuous
    have hp_mem : p ∈ f ⁻¹' Metric.ball (f p) ε := Metric.mem_ball_self hε
    obtain ⟨V, ⟨φ, rfl⟩, hpV, hVsub⟩ :=
      CompleteType.isTopologicalBasis_range_typesWith.exists_subset_of_mem_open hp_mem hopen
    refine ⟨DefinableSet.ofFormula (Formula.equivSentence.symm φ), ?_, fun q hq ↦ ?_⟩
    · rwa [← DefinableSet.typesWith_eq_typeSet]
    · rw [← DefinableSet.typesWith_eq_typeSet] at hq
      simpa only [Set.mem_preimage, Metric.mem_ball, Real.dist_eq] using hVsub hq
  choose U hU_mem hU_close using hloc
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover
    (fun p : X ↦ DefinableSet.typeSet (U p))
    (fun p ↦ DefinableSet.isOpen_typeSet (U p)) fun p _ ↦
    Set.mem_iUnion.mpr ⟨p, hU_mem p⟩
  let n := s.card
  let e : Fin n ≃ s := (Fintype.equivFinOfCardEq (Fintype.card_coe s)).symm
  let B : Fin n → L.DefinableSet A α := fun i ↦ U (e i).1
  let c : Fin n → ℝ := fun i ↦ f (e i).1
  let D : Fin n → L.DefinableSet A α := fun i ↦
    B i \ (Finset.univ.filter fun j : Fin n ↦ j < i).sup B
  have hD_le : ∀ i : Fin n, D i ≤ B i := fun _ ↦ sdiff_le
  have hD_disj : Pairwise (Function.onFun Disjoint D) := by
    intro i j hne
    rcases lt_or_gt_of_ne hne with hij | hji
    · have hBi : B i ≤ (Finset.univ.filter fun k : Fin n ↦ k < j).sup B :=
        Finset.le_sup (f := B) (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hij⟩)
      exact disjoint_sdiff_self_right.mono (hD_le i) (sdiff_le_sdiff_left hBi)
    · have hBj : B j ≤ (Finset.univ.filter fun k : Fin n ↦ k < i).sup B :=
        Finset.le_sup (f := B) (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hji⟩)
      exact disjoint_sdiff_self_left.mono (sdiff_le_sdiff_left hBj) (hD_le j)
  have hD_sup : Finset.univ.sup D = ⊤ := by
    ext a
    simp only [FirstOrder.Language.DefinableSet.mem_top, iff_true]
    have hp := hs (Set.mem_univ ((L[[A]].completeTheory M).typeOf a))
    simp only [Set.mem_iUnion, DefinableSet.mem_typeSet_iff, DefinableSet.memCompleteType_typeOf]
      at hp
    rcases hp with ⟨p₀, hp₀s, haU⟩
    let i₀ : Fin n := e.symm ⟨p₀, hp₀s⟩
    have hi₀ : a ∈ B i₀ := by simpa [B, i₀] using haU
    have hex : ∃ k : ℕ, ∃ hk : k < n, a ∈ B ⟨k, hk⟩ := ⟨i₀.1, i₀.2, hi₀⟩
    let k₀ := Nat.find hex
    have hk₀ : ∃ hk : k₀ < n, a ∈ B ⟨k₀, hk⟩ := Nat.find_spec hex
    rcases hk₀ with ⟨hk₀_lt, haBk₀⟩
    have haD : a ∈ D ⟨k₀, hk₀_lt⟩ := by
      refine ⟨haBk₀, fun hmem ↦ ?_⟩
      change a ∈ ((Finset.univ.filter fun j : Fin n ↦ j < ⟨k₀, hk₀_lt⟩).sup B :
        L.DefinableSet A α) at hmem
      have hsup_mem : ∀ t : Finset (Fin n), a ∈ t.sup B ↔ ∃ j ∈ t, a ∈ B j := by
        intro t
        induction t using Finset.induction_on with
        | empty => simp
        | insert j t _ ih => simp [Finset.sup_insert, ih]
      rcases (hsup_mem _).mp hmem with ⟨j, hjf, haBj⟩
      have hjlt : j.1 < k₀ := (Finset.mem_filter.mp hjf).2
      exact Nat.find_min hex hjlt ⟨j.2, haBj⟩
    exact Finset.le_sup (f := D) (Finset.mem_univ ⟨k₀, hk₀_lt⟩) haD
  refine ⟨n, D, c, hD_disj, hD_sup, fun i p hp ↦ ?_⟩
  exact hU_close (e i).1 p (DefinableSet.typeSet_mono (hD_le i) hp)

private lemma partition_sum_diff_bound (μ : L.KeislerMeasure A α)
    {f : C((L[[A]].completeTheory M).CompleteType α, ℝ)}
    {n₁ n₂ : ℕ} {D₁ : Fin n₁ → L.DefinableSet A α} {c₁ : Fin n₁ → ℝ}
    {D₂ : Fin n₂ → L.DefinableSet A α} {c₂ : Fin n₂ → ℝ}
    (hD₁d : Pairwise (Function.onFun Disjoint D₁)) (hD₁s : Finset.univ.sup D₁ = ⊤)
    (hD₂d : Pairwise (Function.onFun Disjoint D₂)) (hD₂s : Finset.univ.sup D₂ = ⊤)
    {ε₁ ε₂ : ℝ}
    (h₁ : ∀ i p, DefinableSet.memCompleteType (D₁ i) p → |f p - c₁ i| < ε₁)
    (h₂ : ∀ j p, DefinableSet.memCompleteType (D₂ j) p → |f p - c₂ j| < ε₂) :
    |(∑ i : Fin n₁, c₁ i * μ (D₁ i)) - ∑ j : Fin n₂, c₂ j * μ (D₂ j)| ≤ ε₁ + ε₂ := by
  have hμ₁ : ∀ i : Fin n₁, μ (D₁ i) = ∑ j : Fin n₂, μ (D₁ i ⊓ D₂ j) := fun i ↦ by
    have hD₁_eq : D₁ i = Finset.univ.sup fun j : Fin n₂ ↦ D₁ i ⊓ D₂ j := by
      rw [← Finset.sup_inf_distrib_left, hD₂s, inf_top_eq]
    conv_lhs => rw [hD₁_eq]
    exact map_finset_sup_disjoint' μ _ _ fun j₁ _ j₂ _ hne ↦
      (hD₂d hne).mono inf_le_right inf_le_right
  have hμ₂ : ∀ j : Fin n₂, μ (D₂ j) = ∑ i : Fin n₁, μ (D₁ i ⊓ D₂ j) := fun j ↦ by
    have hD₂_eq : D₂ j = Finset.univ.sup fun i : Fin n₁ ↦ D₁ i ⊓ D₂ j := by
      rw [← Finset.sup_inf_distrib_right, hD₁s, top_inf_eq]
    conv_lhs => rw [hD₂_eq]
    exact map_finset_sup_disjoint' μ _ _ fun i₁ _ i₂ _ hne ↦
      (hD₁d hne).mono inf_le_left inf_le_left
  have hdiff : (∑ i : Fin n₁, c₁ i * μ (D₁ i)) - ∑ j : Fin n₂, c₂ j * μ (D₂ j) =
      ∑ i : Fin n₁, ∑ j : Fin n₂, (c₁ i - c₂ j) * μ (D₁ i ⊓ D₂ j) := by
    simp_rw [hμ₁, hμ₂, Finset.mul_sum]
    rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
      (f := fun j i ↦ c₂ j * μ (D₁ i ⊓ D₂ j)), ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  have htot : ∑ i : Fin n₁, ∑ j : Fin n₂, μ (D₁ i ⊓ D₂ j) = 1 := by
    simp_rw [← hμ₁]
    rw [← map_finset_sup_disjoint' μ Finset.univ D₁ (fun _ _ _ _ h ↦ hD₁d h), hD₁s, μ.map_top]
  rw [hdiff]
  calc |∑ i : Fin n₁, ∑ j : Fin n₂, (c₁ i - c₂ j) * μ (D₁ i ⊓ D₂ j)|
      ≤ ∑ i : Fin n₁, |∑ j : Fin n₂, (c₁ i - c₂ j) * μ (D₁ i ⊓ D₂ j)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : Fin n₁, ∑ j : Fin n₂, |(c₁ i - c₂ j) * μ (D₁ i ⊓ D₂ j)| :=
        Finset.sum_le_sum fun i _ ↦ Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : Fin n₁, ∑ j : Fin n₂, (ε₁ + ε₂) * μ (D₁ i ⊓ D₂ j) := by
        refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
        rw [abs_mul, abs_of_nonneg (μ.apply_nonneg _)]
        by_cases hbot : D₁ i ⊓ D₂ j = ⊥
        · rw [hbot, μ.map_bot, mul_zero, mul_zero]
        · have hne : (DefinableSet.typeSet (D₁ i ⊓ D₂ j)).Nonempty :=
            Set.nonempty_iff_ne_empty.mpr fun h0 ↦
              hbot (DefinableSet.typeSet_eq_empty_iff.mp h0)
          obtain ⟨p, hp⟩ := hne
          rw [DefinableSet.typeSet_inf] at hp
          have hc : |c₁ i - c₂ j| ≤ ε₁ + ε₂ := by
            have h1p := h₁ i p hp.1
            have h2p := h₂ j p hp.2
            rw [abs_lt] at h1p h2p; rw [abs_le]; constructor <;> linarith
          exact mul_le_mul_of_nonneg_right hc (μ.apply_nonneg _)
    _ = ε₁ + ε₂ := by
        simp_rw [← Finset.mul_sum]; rw [htot, mul_one]

/-- Existence and uniqueness of the Riemann–Darboux integral of `f : C(S_α(A), ℝ)` against a
Keisler measure `μ : L.KeislerMeasure A α`. -/
theorem existsUnique_integralVal (μ : L.KeislerMeasure A α)
    (f : C((L[[A]].completeTheory M).CompleteType α, ℝ)) :
    ∃! r : ℝ, ∀ (n : ℕ) (D : Fin n → L.DefinableSet A α) (c : Fin n → ℝ) (ε : ℝ),
      Pairwise (Function.onFun Disjoint D) → Finset.univ.sup D = ⊤ →
      (∀ i p, DefinableSet.memCompleteType (D i) p → |f p - c i| < ε) →
      |r - ∑ i : Fin n, c i * μ (D i)| ≤ ε := by
  have happrox : ∀ k : ℕ, ∃ (n : ℕ) (D : Fin n → L.DefinableSet A α) (c : Fin n → ℝ),
      Pairwise (Function.onFun Disjoint D) ∧ Finset.univ.sup D = ⊤ ∧
      ∀ i p, DefinableSet.memCompleteType (D i) p → |f p - c i| < ((k : ℝ) + 1)⁻¹ :=
    fun k ↦ exists_clopen_partition_approx f (by positivity)
  choose nSeq DSeq cSeq hDd hDs hDap using happrox
  let seq : ℕ → ℝ := fun k ↦ ∑ i : Fin (nSeq k), cSeq k i * μ (DSeq k i)
  have hcauchy : CauchySeq seq := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt (2 / ε)
    refine ⟨N, fun m hm k hk ↦ ?_⟩
    rw [Real.dist_eq]
    have hbd := partition_sum_diff_bound μ (hDd m) (hDs m) (hDd k) (hDs k) (hDap m) (hDap k)
    have h1 : ((m : ℝ) + 1)⁻¹ < ε / 2 := by
      have hm' : (N : ℝ) ≤ m := Nat.cast_le.mpr hm
      have hpos : 0 < (m : ℝ) + 1 := by positivity
      rw [inv_lt_comm₀ hpos (by linarith)]
      have hdiv : 2 / ε = (ε / 2)⁻¹ := by field_simp
      linarith
    have h2 : ((k : ℝ) + 1)⁻¹ < ε / 2 := by
      have hk' : (N : ℝ) ≤ k := Nat.cast_le.mpr hk
      have hpos : 0 < (k : ℝ) + 1 := by positivity
      rw [inv_lt_comm₀ hpos (by linarith)]
      have hdiv : 2 / ε = (ε / 2)⁻¹ := by field_simp
      linarith
    linarith
  obtain ⟨r, hr⟩ := cauchySeq_tendsto_of_complete hcauchy
  refine ⟨r, ?_, ?_⟩
  · intro n D c ε hDd' hDs' hDap'
    have hle : ∀ k : ℕ, |seq k - ∑ i : Fin n, c i * μ (D i)| ≤ ((k : ℝ) + 1)⁻¹ + ε := fun k ↦
      partition_sum_diff_bound μ (hDd k) (hDs k) hDd' hDs' (hDap k) hDap'
    have hlimL : Tendsto (fun k : ℕ ↦ |seq k - ∑ i : Fin n, c i * μ (D i)|) atTop
        (𝓝 |r - ∑ i : Fin n, c i * μ (D i)|) :=
      (continuous_abs.comp (continuous_id.sub continuous_const)).continuousAt.tendsto.comp hr
    have hlimR : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹ + ε) atTop (𝓝 (0 + ε)) :=
      (tendsto_inv_atTop_zero.comp
        (tendsto_natCast_atTop_atTop (R := ℝ) |>.atTop_add tendsto_const_nhds)).add
        tendsto_const_nhds
    simpa only [zero_add] using le_of_tendsto_of_tendsto hlimL hlimR (Eventually.of_forall hle)
  · intro r' hr'
    by_contra hne
    have hpos : 0 < |r' - r| := abs_pos.mpr (sub_ne_zero.mpr hne)
    obtain ⟨n, D, c, hDd', hDs', hDap'⟩ := exists_clopen_partition_approx f (ε := |r' - r| / 3)
      (by linarith)
    have h1 := hr' n D c (|r' - r| / 3) hDd' hDs' hDap'
    have h2 : |r - ∑ i : Fin n, c i * μ (D i)| ≤ |r' - r| / 3 := by
      have hle : ∀ k : ℕ, |seq k - ∑ i : Fin n, c i * μ (D i)| ≤
          ((k : ℝ) + 1)⁻¹ + |r' - r| / 3 := fun k ↦
        partition_sum_diff_bound μ (hDd k) (hDs k) hDd' hDs' (hDap k) hDap'
      have hlimL : Tendsto (fun k : ℕ ↦ |seq k - ∑ i : Fin n, c i * μ (D i)|) atTop
          (𝓝 |r - ∑ i : Fin n, c i * μ (D i)|) :=
        (continuous_abs.comp (continuous_id.sub continuous_const)).continuousAt.tendsto.comp hr
      have hlimR : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹ + |r' - r| / 3) atTop
          (𝓝 (0 + |r' - r| / 3)) :=
        (tendsto_inv_atTop_zero.comp
          (tendsto_natCast_atTop_atTop (R := ℝ) |>.atTop_add tendsto_const_nhds)).add
          tendsto_const_nhds
      simpa only [zero_add] using le_of_tendsto_of_tendsto hlimL hlimR (Eventually.of_forall hle)
    rw [abs_le] at h1 h2
    have h3 : |r' - r| ≤ 2 * (|r' - r| / 3) := by rw [abs_le]; constructor <;> linarith
    linarith

/-- The positive linear functional `C(S_α(A), ℝ) →ₗ[ℝ] ℝ` integrating continuous functions against
a Keisler measure `μ`. -/
noncomputable def integralLinearMap (μ : L.KeislerMeasure A α) :
    C((L[[A]].completeTheory M).CompleteType α, ℝ) →ₗ[ℝ] ℝ where
  toFun f := (existsUnique_integralVal μ f).choose
  map_add' f g := by
    have hf := (existsUnique_integralVal μ f).choose_spec.1
    have hg := (existsUnique_integralVal μ g).choose_spec.1
    have hfg := (existsUnique_integralVal μ (f + g)).choose_spec.1
    by_contra hne
    set δ := |(existsUnique_integralVal μ (f + g)).choose -
      ((existsUnique_integralVal μ f).choose + (existsUnique_integralVal μ g).choose)|
    have hδ : 0 < δ := abs_pos.mpr (sub_ne_zero.mpr hne)
    obtain ⟨n₁, D₁, c₁, hD₁d, hD₁s, h₁⟩ :=
      exists_clopen_partition_approx f (ε := δ / 5) (by linarith)
    obtain ⟨n₂, D₂, c₂, hD₂d, hD₂s, h₂⟩ :=
      exists_clopen_partition_approx g (ε := δ / 5) (by linarith)
    let e : Fin (n₁ * n₂) ≃ Fin n₁ × Fin n₂ := finProdFinEquiv.symm
    let D : Fin (n₁ * n₂) → L.DefinableSet A α := fun k ↦ D₁ (e k).1 ⊓ D₂ (e k).2
    let c : Fin (n₁ * n₂) → ℝ := fun k ↦ c₁ (e k).1 + c₂ (e k).2
    have hDd : Pairwise (Function.onFun Disjoint D) := fun k₁ k₂ hne' ↦ by
      have hne'' : e k₁ ≠ e k₂ := fun h ↦ hne' (e.injective h)
      by_cases h1 : (e k₁).1 = (e k₂).1
      · exact (hD₂d fun h2 ↦ hne'' (Prod.ext h1 h2)).mono inf_le_right inf_le_right
      · exact (hD₁d h1).mono inf_le_left inf_le_left
    have hD₁_eq : ∀ i : Fin n₁, D₁ i = Finset.univ.sup fun j : Fin n₂ ↦ D₁ i ⊓ D₂ j := fun i ↦ by
      rw [← Finset.sup_inf_distrib_left, hD₂s, inf_top_eq]
    have hD₂_eq : ∀ j : Fin n₂, D₂ j = Finset.univ.sup fun i : Fin n₁ ↦ D₁ i ⊓ D₂ j := fun j ↦ by
      rw [← Finset.sup_inf_distrib_right, hD₁s, top_inf_eq]
    have hDs : Finset.univ.sup D = ⊤ := by
      refine le_antisymm _root_.le_top ?_; rw [← hD₁s]
      refine Finset.sup_le fun i _ ↦ ?_
      rw [hD₁_eq i]
      exact Finset.sup_le fun j _ ↦
        (show D (e.symm (i, j)) = D₁ i ⊓ D₂ j by simp [D]) ▸
          Finset.le_sup (f := D) (Finset.mem_univ _)
    have hsum : ∑ k : Fin (n₁ * n₂), c k * μ (D k) =
        (∑ i : Fin n₁, c₁ i * μ (D₁ i)) + ∑ j : Fin n₂, c₂ j * μ (D₂ j) := by
      rw [Equiv.sum_comp e (fun ij : Fin n₁ × Fin n₂ ↦
        (c₁ ij.1 + c₂ ij.2) * μ (D₁ ij.1 ⊓ D₂ ij.2)), Fintype.sum_prod_type]
      simp_rw [add_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
      congr 1
      · refine Finset.sum_congr rfl fun i _ ↦ congrArg (c₁ i * ·) ?_
        conv_rhs => rw [hD₁_eq i]
        exact (map_finset_sup_disjoint' μ _ _ fun j₁ _ j₂ _ hne' ↦
          (hD₂d hne').mono inf_le_right inf_le_right).symm
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [← Finset.mul_sum]; congr 1
        conv_rhs => rw [hD₂_eq j]
        exact (map_finset_sup_disjoint' μ _ _ fun i₁ _ i₂ _ hne' ↦
          (hD₁d hne').mono inf_le_left inf_le_left).symm
    have h12 : ∀ k p, DefinableSet.memCompleteType (D k) p → |(f + g) p - c k| < 2 * (δ / 5) :=
      fun k p hp ↦ by
        have hp' : p ∈ DefinableSet.typeSet (D₁ (e k).1) ∩ DefinableSet.typeSet (D₂ (e k).2) := by
          rwa [← DefinableSet.typeSet_inf]
        have ha := h₁ (e k).1 p hp'.1
        have hb := h₂ (e k).2 p hp'.2
        simp only [ContinuousMap.add_apply, c]
        rw [abs_lt] at ha hb ⊢; constructor <;> linarith
    have hbf := hf n₁ D₁ c₁ (δ / 5) hD₁d hD₁s h₁
    have hbg := hg n₂ D₂ c₂ (δ / 5) hD₂d hD₂s h₂
    have hbfg := hfg (n₁ * n₂) D c (2 * (δ / 5)) hDd hDs h12
    rw [hsum] at hbfg
    rw [abs_le] at hbf hbg hbfg
    have : δ ≤ 4 * (δ / 5) := by
      rw [show δ = |(existsUnique_integralVal μ (f + g)).choose -
        ((existsUnique_integralVal μ f).choose + (existsUnique_integralVal μ g).choose)| from rfl,
        abs_le]
      constructor <;> linarith
    linarith
  map_smul' a f := by
    simp only [RingHom.id_apply, smul_eq_mul]
    by_cases ha : a = 0
    · subst ha
      rw [zero_smul, zero_mul]
      have h0 := (existsUnique_integralVal μ (0 : C(_, ℝ))).choose_spec.1
      by_contra hne
      have hpos : 0 < |(existsUnique_integralVal μ (0 : C(_, ℝ))).choose| := abs_pos.mpr hne
      have h1 := h0 1 (fun _ ↦ ⊤) (fun _ ↦ 0) (|(existsUnique_integralVal μ 0).choose| / 2)
        (fun i j h ↦ absurd (Subsingleton.elim i j) h) (by simp)
        (fun _ _ _ ↦ by
          change |(0 : ℝ) - 0| < |(existsUnique_integralVal μ 0).choose| / 2
          rw [sub_self, abs_zero]; linarith)
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        zero_mul, mul_zero, sub_zero] at h1
      linarith
    · have ha_pos : 0 < |a| := abs_pos.mpr ha
      have hf := (existsUnique_integralVal μ f).choose_spec.1
      have haf := (existsUnique_integralVal μ (a • f)).choose_spec.1
      by_contra hne
      set δ := |(existsUnique_integralVal μ (a • f)).choose -
        a * (existsUnique_integralVal μ f).choose|
      have hδ : 0 < δ := abs_pos.mpr (sub_ne_zero.mpr hne)
      obtain ⟨n, D, c, hDd, hDs, hDap⟩ := exists_clopen_partition_approx f
        (ε := δ / (3 * |a|)) (by positivity)
      have hbf := hf n D c (δ / (3 * |a|)) hDd hDs hDap
      have hba : ∀ i p, DefinableSet.memCompleteType (D i) p → |(a • f) p - a * c i| < δ / 3 :=
        fun i p hp ↦ by
          simp only [ContinuousMap.smul_apply, smul_eq_mul, ← mul_sub, abs_mul]
          have hlt := hDap i p hp
          calc |a| * |f p - c i| < |a| * (δ / (3 * |a|)) := mul_lt_mul_of_pos_left hlt ha_pos
            _ = δ / 3 := by field_simp [ha_pos.ne']
      have hbaf := haf n D (fun i ↦ a * c i) (δ / 3) hDd hDs hba
      have hsum : ∑ i : Fin n, (a * c i) * μ (D i) = a * ∑ i : Fin n, c i * μ (D i) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [hsum] at hbaf
      have hbf' : |a * (existsUnique_integralVal μ f).choose -
          a * ∑ i : Fin n, c i * μ (D i)| ≤ δ / 3 := by
        rw [← mul_sub, abs_mul]
        calc |a| * |(existsUnique_integralVal μ f).choose - ∑ i : Fin n, c i * μ (D i)|
            ≤ |a| * (δ / (3 * |a|)) := mul_le_mul_of_nonneg_left hbf ha_pos.le
          _ = δ / 3 := by field_simp [ha_pos.ne']
      rw [abs_le] at hbaf hbf'
      have : δ ≤ 2 * (δ / 3) := by
        rw [show δ = |(existsUnique_integralVal μ (a • f)).choose -
          a * (existsUnique_integralVal μ f).choose| from rfl, abs_le]
        constructor <;> linarith
      linarith

/-- Approximation bound for `integralLinearMap μ f`. -/
theorem abs_integralLinearMap_sub_le (μ : L.KeislerMeasure A α)
    (f : C((L[[A]].completeTheory M).CompleteType α, ℝ))
    {n : ℕ} {D : Fin n → L.DefinableSet A α} {c : Fin n → ℝ} {ε : ℝ}
    (hDd : Pairwise (Function.onFun Disjoint D)) (hDs : Finset.univ.sup D = ⊤)
    (hDap : ∀ i p, DefinableSet.memCompleteType (D i) p → |f p - c i| < ε) :
    |integralLinearMap μ f - ∑ i : Fin n, c i * μ (D i)| ≤ ε :=
  (existsUnique_integralVal μ f).choose_spec.1 n D c ε hDd hDs hDap

/-- `integralLinearMap μ` evaluates a clopen indicator `clopenIndicator D` to `μ D`. -/
@[simp]
theorem integralLinearMap_clopenIndicator (μ : L.KeislerMeasure A α) (D : L.DefinableSet A α) :
    integralLinearMap μ (clopenIndicator D) = μ D := by
  let P : Fin 2 → L.DefinableSet A α := ![D, Dᶜ]
  let c : Fin 2 → ℝ := ![1, 0]
  have hPd : Pairwise (Function.onFun Disjoint P) := fun i j hne ↦ by
    fin_cases i <;> fin_cases j
    · exact absurd rfl hne
    · exact disjoint_compl_right
    · exact disjoint_compl_left
    · exact absurd rfl hne
  have hPs : Finset.univ.sup P = ⊤ := by
    refine le_antisymm _root_.le_top ?_
    calc (⊤ : L.DefinableSet A α) = D ⊔ Dᶜ := sup_compl_eq_top.symm
      _ ≤ Finset.univ.sup P :=
        sup_le (Finset.le_sup (f := P) (Finset.mem_univ 0))
          (Finset.le_sup (f := P) (Finset.mem_univ 1))
  have hsum : ∑ i : Fin 2, c i * μ (P i) = μ D := by
    rw [Fin.sum_univ_two]; simp [P, c]
  have hle : ∀ ε : ℝ, 0 < ε → |integralLinearMap μ (clopenIndicator D) - μ D| ≤ ε := fun ε hε ↦ by
    rw [← hsum]
    refine abs_integralLinearMap_sub_le μ (clopenIndicator D) hPd hPs fun i p hp ↦ ?_
    classical
    fin_cases i
    · have hD : DefinableSet.memCompleteType D p := hp
      simp [clopenIndicator_apply, hD, c, hε]
    · have hDc : ¬ DefinableSet.memCompleteType D p := by
        change p ∈ DefinableSet.typeSet Dᶜ at hp
        rwa [DefinableSet.typeSet_compl] at hp
      simp [clopenIndicator_apply, hDc, c, hε]
  by_contra hne
  have hpos : 0 < |integralLinearMap μ (clopenIndicator D) - μ D| :=
    abs_pos.mpr (sub_ne_zero.mpr hne)
  linarith [hle (|integralLinearMap μ (clopenIndicator D) - μ D| / 2) (by linarith)]

/-- `integralLinearMap μ 1 = 1`. -/
@[simp]
theorem integralLinearMap_one (μ : L.KeislerMeasure A α) :
    integralLinearMap μ 1 = 1 := by
  rw [← clopenIndicator_top, integralLinearMap_clopenIndicator, μ.map_top]

/-- Positivity of `integralLinearMap μ`: if `0 ≤ f`, then `0 ≤ integralLinearMap μ f`. -/
theorem integralLinearMap_nonneg (μ : L.KeislerMeasure A α)
    {f : C((L[[A]].completeTheory M).CompleteType α, ℝ)} (hf : 0 ≤ f) :
    0 ≤ integralLinearMap μ f := by
  by_contra hlt
  push Not at hlt
  have hε : 0 < -integralLinearMap μ f / 3 := by linarith
  obtain ⟨n, D, c, hDd, hDs, hDap⟩ := exists_clopen_partition_approx f hε
  have hbd := abs_integralLinearMap_sub_le μ f hDd hDs hDap
  have hsum_lb : -(-integralLinearMap μ f / 3) ≤ ∑ i : Fin n, c i * μ (D i) := by
    have htot : ∑ i : Fin n, μ (D i) = 1 := by
      rw [← map_finset_sup_disjoint' μ Finset.univ D (fun _ _ _ _ h ↦ hDd h), hDs, μ.map_top]
    calc -(-integralLinearMap μ f / 3)
        = ∑ i : Fin n, (-(-integralLinearMap μ f / 3)) * μ (D i) := by
            rw [← Finset.mul_sum, htot, mul_one]
      _ ≤ ∑ i : Fin n, c i * μ (D i) := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          by_cases hbot : D i = ⊥
          · rw [hbot, μ.map_bot, mul_zero, mul_zero]
          · obtain ⟨p, hp⟩ := Set.nonempty_iff_ne_empty.mpr
              (fun h0 ↦ hbot (DefinableSet.typeSet_eq_empty_iff.mp h0))
            have h1 := hDap i p hp
            have hf0 : 0 ≤ f p := hf p
            rw [abs_lt] at h1
            exact mul_le_mul_of_nonneg_right (by linarith) (μ.apply_nonneg _)
  rw [abs_le] at hbd
  linarith

/-- Norm bound `|integralLinearMap μ f| ≤ ‖f‖`. -/
theorem abs_integralLinearMap_le_norm (μ : L.KeislerMeasure A α)
    (f : C((L[[A]].completeTheory M).CompleteType α, ℝ)) :
    |integralLinearMap μ f| ≤ ‖f‖ := by
  have h1 : 0 ≤ integralLinearMap μ (ContinuousMap.const _ ‖f‖ - f) :=
    integralLinearMap_nonneg μ fun p ↦ sub_nonneg.mpr ((le_abs_self (f p)).trans
      (ContinuousMap.norm_coe_le_norm f p))
  have h2 : 0 ≤ integralLinearMap μ (ContinuousMap.const _ ‖f‖ + f) :=
    integralLinearMap_nonneg μ fun p ↦ by
      have hle := (neg_le_abs (f p)).trans (ContinuousMap.norm_coe_le_norm f p)
      change (0 : ℝ) ≤ ‖f‖ + f p
      linarith
  have hc : integralLinearMap μ (ContinuousMap.const _ ‖f‖) = ‖f‖ := by
    have hconst : ContinuousMap.const ((L[[A]].completeTheory M).CompleteType α) ‖f‖ =
        ‖f‖ • (1 : C(_, ℝ)) := by ext p; simp
    rw [hconst, map_smul, smul_eq_mul, integralLinearMap_one, mul_one]
  rw [map_sub, hc] at h1
  rw [map_add, hc] at h2
  rw [abs_le]; constructor <;> linarith

/-- `integralLinearMap μ` bundled as a continuous linear functional `StrongDual ℝ C(S_α(A), ℝ)`. -/
noncomputable def integralCLM (μ : L.KeislerMeasure A α) :
    StrongDual ℝ C((L[[A]].completeTheory M).CompleteType α, ℝ) :=
  (integralLinearMap μ).mkContinuous 1 fun f ↦ by
    rw [Real.norm_eq_abs, one_mul]
    exact abs_integralLinearMap_le_norm μ f

/-- Evaluation of `KeislerMeasure.integralCLM`. -/
@[simp, grind =]
theorem integralCLM_apply (μ : L.KeislerMeasure A α)
    (f : C((L[[A]].completeTheory M).CompleteType α, ℝ)) :
    integralCLM μ f = integralLinearMap μ f := by rfl

/-- Weak-star embedding `μ ↦ integralCLM μ` into `WeakDual ℝ C(S_α(A), ℝ)` (Fact 2.11(4)). -/
noncomputable def toWeakDual (μ : L.KeislerMeasure A α) :
    WeakDual ℝ C((L[[A]].completeTheory M).CompleteType α, ℝ) :=
  integralCLM μ

/-- Evaluation of `KeislerMeasure.toWeakDual`. -/
@[simp, grind =]
theorem toWeakDual_apply (μ : L.KeislerMeasure A α)
    (f : C((L[[A]].completeTheory M).CompleteType α, ℝ)) :
    toWeakDual μ f = integralLinearMap μ f := by rfl

/-- `toWeakDual` is injective. -/
theorem toWeakDual_injective :
    Function.Injective (toWeakDual (L := L) (M := M) (A := A) (α := α)) := fun _ _ h ↦
  FirstOrder.Language.KeislerMeasure.ext fun D ↦ by
    have h1 := congrArg (fun φ : WeakDual ℝ C(_, ℝ) ↦ φ (clopenIndicator D)) h
    simpa only [toWeakDual_apply, integralLinearMap_clopenIndicator] using h1

/-- `toWeakDual` is a topological embedding: the weak-star topology from `C(S_α(A), ℝ)^*` agrees
with the evaluation topology on `L.KeislerMeasure A α` (Fact 2.11(4)). -/
theorem isEmbedding_toWeakDual :
    Topology.IsEmbedding (toWeakDual (L := L) (M := M) (A := A) (α := α)) := by
  have hcont : Continuous (toWeakDual (L := L) (M := M) (A := A) (α := α)) := by
    refine WeakDual.continuous_of_continuous_eval fun f ↦ ?_
    rw [continuous_iff_continuousAt]
    intro μ
    rw [ContinuousAt, Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨n, D, c, hDd, hDs, hDap⟩ := exists_clopen_partition_approx f (ε := ε / 4) (by linarith)
    let g : L.KeislerMeasure A α → ℝ := fun ν ↦ ∑ i : Fin n, c i * ν (D i)
    have hg_cont : Continuous g := by
      have hsum_cont : ∀ s : Finset (Fin n),
          Continuous fun ν : L.KeislerMeasure A α ↦ ∑ i ∈ s, c i * ν (D i) := fun s ↦ by
        classical
        induction s using Finset.induction_on with
        | empty => simpa using continuous_const
        | insert i s hi ih =>
          simp_rw [Finset.sum_insert hi]
          exact (continuous_const.mul (continuous_eval (D i))).add ih
      exact hsum_cont Finset.univ
    have hnhds : g ⁻¹' Metric.ball (g μ) (ε / 4) ∈ 𝓝 μ :=
      (Metric.isOpen_ball.preimage hg_cont).mem_nhds (Metric.mem_ball_self (by linarith))
    refine Filter.mem_of_superset hnhds fun ν hν ↦ ?_
    rw [Set.mem_preimage, Metric.mem_ball, Real.dist_eq] at hν
    change dist (toWeakDual ν f) (toWeakDual μ f) < ε
    rw [Real.dist_eq]
    have h1 := abs_integralLinearMap_sub_le μ f hDd hDs hDap
    have h2 := abs_integralLinearMap_sub_le ν f hDd hDs hDap
    change |integralLinearMap ν f - integralLinearMap μ f| < ε
    rw [abs_le] at h1 h2; rw [abs_lt] at hν ⊢; constructor <;> linarith
  exact (hcont.isClosedEmbedding toWeakDual_injective).isEmbedding

/-- `Set.range toWeakDual` is convex in `WeakDual ℝ C(S_α(A), ℝ)`. -/
theorem convex_range_toWeakDual :
    Convex ℝ (Set.range (toWeakDual (L := L) (M := M) (A := A) (α := α))) := by
  rintro _ ⟨μ, rfl⟩ _ ⟨ν, rfl⟩ r s hr hs hrs
  refine ⟨convexComb r s hr hs hrs μ ν, ?_⟩
  refine DFunLike.ext _ _ fun f ↦ ?_
  simp only [toWeakDual_apply]
  change integralLinearMap (convexComb r s hr hs hrs μ ν) f =
    r * integralLinearMap μ f + s * integralLinearMap ν f
  by_contra hne
  set δ := |integralLinearMap (convexComb r s hr hs hrs μ ν) f -
    (r * integralLinearMap μ f + s * integralLinearMap ν f)|
  have hδ : 0 < δ := abs_pos.mpr (sub_ne_zero.mpr hne)
  obtain ⟨n, D, c, hDd, hDs, hDap⟩ := exists_clopen_partition_approx f (ε := δ / 4) (by linarith)
  have h0 := abs_integralLinearMap_sub_le (convexComb r s hr hs hrs μ ν) f hDd hDs hDap
  have h1 := abs_integralLinearMap_sub_le μ f hDd hDs hDap
  have h2 := abs_integralLinearMap_sub_le ν f hDd hDs hDap
  have hsum : ∑ i : Fin n, c i * convexComb r s hr hs hrs μ ν (D i) =
      r * (∑ i : Fin n, c i * μ (D i)) + s * (∑ i : Fin n, c i * ν (D i)) := by
    simp_rw [convexComb_apply, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    congr 1 <;> exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hsum] at h0
  rw [abs_le] at h0 h1 h2
  have h1r : -(r * (δ / 4)) ≤ r * (integralLinearMap μ f - ∑ i, c i * μ (D i)) ∧
      r * (integralLinearMap μ f - ∑ i, c i * μ (D i)) ≤ r * (δ / 4) :=
    ⟨by nlinarith, by nlinarith⟩
  have h2s : -(s * (δ / 4)) ≤ s * (integralLinearMap ν f - ∑ i, c i * ν (D i)) ∧
      s * (integralLinearMap ν f - ∑ i, c i * ν (D i)) ≤ s * (δ / 4) :=
    ⟨by nlinarith, by nlinarith⟩
  have : δ ≤ 2 * (δ / 4) := by
    rw [show δ = |integralLinearMap (convexComb r s hr hs hrs μ ν) f -
      (r * integralLinearMap μ f + s * integralLinearMap ν f)| from rfl, abs_le]
    constructor <;> nlinarith
  linarith

/-- Riesz–Markov–Kakutani existence: every Keisler measure `μ : L.KeislerMeasure A α` induces a
regular Borel probability measure on `(L[[A]].completeTheory M).CompleteType α` integrating every
continuous function via `integralLinearMap μ`. -/
theorem exists_regular_borel_measure (μ : L.KeislerMeasure A α) :
    let : MeasurableSpace ((L[[A]].completeTheory M).CompleteType α) := borel _
    have : BorelSpace ((L[[A]].completeTheory M).CompleteType α) := ⟨rfl⟩
    ∃ ν : Measure ((L[[A]].completeTheory M).CompleteType α),
      IsProbabilityMeasure ν ∧ ν.Regular ∧
      ∀ f : C((L[[A]].completeTheory M).CompleteType α, ℝ),
        ∫ p, f p ∂ν = integralLinearMap μ f := by
  let : MeasurableSpace ((L[[A]].completeTheory M).CompleteType α) := borel _
  have : BorelSpace ((L[[A]].completeTheory M).CompleteType α) := ⟨rfl⟩
  obtain ⟨ν, hprob, hreg, hint⟩ := LinearMap.exists_isProbabilityMeasure_integral_eq_div
    (integralLinearMap μ) (by simp) fun f hf ↦ integralLinearMap_nonneg μ hf
  refine ⟨ν, hprob, hreg, fun f ↦ ?_⟩
  simpa only [integralLinearMap_one, div_one] using hint f

/-- The unique regular Borel probability measure on `S_α(A)` (equipped with its Borel σ-algebra)
corresponding to a Keisler measure `μ : L.KeislerMeasure A α` (Fact 2.11(3)). -/
noncomputable def toBorelMeasure (μ : L.KeislerMeasure A α) :
    @Measure ((L[[A]].completeTheory M).CompleteType α) (borel _) :=
  (exists_regular_borel_measure μ).choose

/-- `toBorelMeasure μ` is a probability measure. -/
theorem toBorelMeasure_isProbabilityMeasure (μ : L.KeislerMeasure A α) :
    @IsProbabilityMeasure ((L[[A]].completeTheory M).CompleteType α) (borel _)
      (toBorelMeasure μ) :=
  (exists_regular_borel_measure μ).choose_spec.1

/-- `toBorelMeasure μ` is a regular Borel measure. -/
theorem toBorelMeasure_regular (μ : L.KeislerMeasure A α) :
    @Measure.Regular ((L[[A]].completeTheory M).CompleteType α) (borel _) _
      (toBorelMeasure μ) :=
  (exists_regular_borel_measure μ).choose_spec.2.1

/-- Integration of continuous functions against `toBorelMeasure μ` equals
`integralLinearMap μ`. -/
theorem integral_toBorelMeasure (μ : L.KeislerMeasure A α)
    (f : C((L[[A]].completeTheory M).CompleteType α, ℝ)) :
    let : MeasurableSpace ((L[[A]].completeTheory M).CompleteType α) := borel _
    ∫ p, f p ∂(toBorelMeasure μ) = integralLinearMap μ f :=
  (exists_regular_borel_measure μ).choose_spec.2.2 f

/-- On every clopen `DefinableSet.typeSet D`, `toBorelMeasure μ` agrees with `μ D`. -/
@[simp]
theorem toBorelMeasure_real_typeSet (μ : L.KeislerMeasure A α) (D : L.DefinableSet A α) :
    let : MeasurableSpace ((L[[A]].completeTheory M).CompleteType α) := borel _
    (toBorelMeasure μ).real (DefinableSet.typeSet D) = μ D := by
  let : MeasurableSpace ((L[[A]].completeTheory M).CompleteType α) := borel _
  have : BorelSpace ((L[[A]].completeTheory M).CompleteType α) := ⟨rfl⟩
  have : IsProbabilityMeasure (toBorelMeasure μ) := toBorelMeasure_isProbabilityMeasure μ
  have hmeas : MeasurableSet (DefinableSet.typeSet D) :=
    (DefinableSet.isClosed_typeSet D).measurableSet
  have hind : (fun p ↦ clopenIndicator D p) =
      (DefinableSet.typeSet D).indicator (fun _ ↦ (1 : ℝ)) := by
    ext p; classical simp [clopenIndicator_apply, Set.indicator]
  have h1 := integral_toBorelMeasure μ (clopenIndicator D)
  rw [hind, integral_indicator_const 1 hmeas, smul_eq_mul, mul_one,
    integralLinearMap_clopenIndicator] at h1
  exact h1

/-- **Uniqueness of Regular Borel Extensions** (Fact 2.11(3)): any two regular Borel probability
measures on `S_α(A)` agreeing on all clopens `DefinableSet.typeSet D` are equal. -/
theorem borelMeasure_eq_of_forall_typeSet_eq
    (ν₁ ν₂ : @Measure ((L[[A]].completeTheory M).CompleteType α) (borel _))
    [h1p : @IsProbabilityMeasure _ (borel _) ν₁] [h2p : @IsProbabilityMeasure _ (borel _) ν₂]
    (h1r : @Measure.Regular _ (borel _) _ ν₁) (h2r : @Measure.Regular _ (borel _) _ ν₂)
    (heq : ∀ D : L.DefinableSet A α,
      ν₁ (DefinableSet.typeSet D) = ν₂ (DefinableSet.typeSet D)) : ν₁ = ν₂ := by
  let : MeasurableSpace ((L[[A]].completeTheory M).CompleteType α) := borel _
  have : BorelSpace ((L[[A]].completeTheory M).CompleteType α) := ⟨rfl⟩
  have : IsProbabilityMeasure ν₁ := h1p
  have : IsProbabilityMeasure ν₂ := h2p
  have : ν₁.Regular := h1r
  have : ν₂.Regular := h2r
  have hle_compact : ∀ {μ₁ μ₂ : Measure ((L[[A]].completeTheory M).CompleteType α)}
      [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂] [μ₁.Regular] [μ₂.Regular],
      (∀ D : L.DefinableSet A α, μ₁ (DefinableSet.typeSet D) = μ₂ (DefinableSet.typeSet D)) →
      ∀ K : Set ((L[[A]].completeTheory M).CompleteType α), IsCompact K → μ₁ K ≤ μ₂ K := by
    intro μ₁ μ₂ _ _ _ _ hD K hK
    have hU : ∀ U, K ⊆ U → IsOpen U → μ₁ K ≤ μ₂ U := by
      intro U hKU hUopen
      have hcov : ∀ p ∈ K, ∃ D : L.DefinableSet A α,
          p ∈ DefinableSet.typeSet D ∧ DefinableSet.typeSet D ⊆ U := by
        intro p hp
        obtain ⟨V, ⟨φ, rfl⟩, hpV, hVU⟩ :=
          CompleteType.isTopologicalBasis_range_typesWith.exists_subset_of_mem_open (hKU hp) hUopen
        exact ⟨DefinableSet.ofFormula (Formula.equivSentence.symm φ),
          by rwa [← DefinableSet.typesWith_eq_typeSet],
          by rwa [← DefinableSet.typesWith_eq_typeSet]⟩
      choose fam hmem hsub using hcov
      obtain ⟨s, hs⟩ := hK.elim_finite_subcover (fun p : K ↦ DefinableSet.typeSet (fam p.1 p.2))
        (fun p ↦ DefinableSet.isOpen_typeSet _) fun p hp ↦ Set.mem_iUnion.mpr ⟨⟨p, hp⟩, hmem p hp⟩
      let D₀ : L.DefinableSet A α := s.sup fun p ↦ fam p.1 p.2
      have hKD₀ : K ⊆ DefinableSet.typeSet D₀ := fun p hp ↦ by
        have h1 := hs hp; simp only [Set.mem_iUnion] at h1
        rcases h1 with ⟨q, hqs, hpq⟩
        exact DefinableSet.typeSet_mono (Finset.le_sup (f := fun p : K ↦ fam p.1 p.2) hqs) hpq
      have hD₀U : DefinableSet.typeSet D₀ ⊆ U := by
        have hts : ∀ t : Finset K,
            DefinableSet.typeSet (t.sup fun p : K ↦ fam p.1 p.2) =
              ⋃ p ∈ t, DefinableSet.typeSet (fam p.1 p.2) := fun t ↦ by
          classical
          induction t using Finset.induction_on with
          | empty => simp
          | insert p t _ ih =>
            rw [Finset.sup_insert, DefinableSet.typeSet_sup, ih, Finset.set_biUnion_insert]
        intro q hq
        rw [hts s] at hq
        simp only [Set.mem_iUnion] at hq
        rcases hq with ⟨p, -, hqp⟩
        exact hsub p.1 p.2 hqp
      calc μ₁ K ≤ μ₁ (DefinableSet.typeSet D₀) := measure_mono hKD₀
        _ = μ₂ (DefinableSet.typeSet D₀) := hD D₀
        _ ≤ μ₂ U := measure_mono hD₀U
    by_contra hnot
    have hlt : μ₂ K < μ₁ K := lt_of_not_ge hnot
    obtain ⟨U, hKU, hUopen, hμ₂U⟩ :=
      Measure.OuterRegular.outerRegular hK.isClosed.measurableSet (μ₁ K) hlt
    exact not_lt_of_ge (hU U hKU hUopen) hμ₂U
  have hcomp_eq : ∀ K, IsCompact K → ν₁ K = ν₂ K := fun K hK ↦
    le_antisymm (hle_compact heq K hK) (hle_compact (fun D ↦ (heq D).symm) K hK)
  have hopen_eq : ∀ U, IsOpen U → ν₁ U = ν₂ U := fun U hU ↦ by
    rw [Measure.Regular.innerRegular.measure_eq_iSup hU,
      Measure.Regular.innerRegular.measure_eq_iSup hU]
    exact iSup_congr fun K ↦ iSup_congr fun _ ↦ iSup_congr fun hK ↦ hcomp_eq K hK
  refine Measure.ext fun s hs ↦ le_antisymm ?_ ?_
  · by_contra hnot
    have hlt : ν₂ s < ν₁ s := lt_of_not_ge hnot
    obtain ⟨U, hsU, hUopen, hν₂U⟩ := Measure.OuterRegular.outerRegular hs (ν₁ s) hlt
    exact not_lt_of_ge ((measure_mono hsU).trans_eq (hopen_eq U hUopen)) hν₂U
  · by_contra hnot
    have hlt : ν₁ s < ν₂ s := lt_of_not_ge hnot
    obtain ⟨U, hsU, hUopen, hν₁U⟩ := Measure.OuterRegular.outerRegular hs (ν₂ s) hlt
    exact not_lt_of_ge ((measure_mono hsU).trans_eq (hopen_eq U hUopen).symm) hν₁U

/-- Restricting a Borel probability measure `ν` on `S_α(A)` to clopens yields a Keisler measure. -/
noncomputable def ofBorelMeasure
    (ν : @Measure ((L[[A]].completeTheory M).CompleteType α) (borel _))
    [hν : @IsProbabilityMeasure _ (borel _) ν] : L.KeislerMeasure A α where
  toFun D := ν.real (DefinableSet.typeSet D)
  map_bot' := by rw [DefinableSet.typeSet_bot, measureReal_empty]
  map_top' := by
    let : MeasurableSpace ((L[[A]].completeTheory M).CompleteType α) := borel _
    have : IsProbabilityMeasure ν := hν
    rw [DefinableSet.typeSet_top, measureReal_def, measure_univ, ENNReal.toReal_one]
  nonneg' _ := measureReal_nonneg
  map_sup_disjoint' D E h := by
    let : MeasurableSpace ((L[[A]].completeTheory M).CompleteType α) := borel _
    have : BorelSpace ((L[[A]].completeTheory M).CompleteType α) := ⟨rfl⟩
    have : IsProbabilityMeasure ν := hν
    rw [DefinableSet.typeSet_sup]
    have hdisj : Disjoint (DefinableSet.typeSet D) (DefinableSet.typeSet E) := by
      rw [Set.disjoint_iff_inter_eq_empty, ← DefinableSet.typeSet_inf, disjoint_iff.mp h,
        DefinableSet.typeSet_bot]
    exact measureReal_union hdisj (DefinableSet.isClosed_typeSet E).measurableSet

/-- Evaluation of `KeislerMeasure.ofBorelMeasure`. -/
@[simp, grind =]
theorem ofBorelMeasure_apply
    (ν : @Measure ((L[[A]].completeTheory M).CompleteType α) (borel _))
    [hν : @IsProbabilityMeasure _ (borel _) ν] (D : L.DefinableSet A α) :
    ofBorelMeasure ν D = ν.real (DefinableSet.typeSet D) := by rfl

/-- Round-trip: `ofBorelMeasure (toBorelMeasure μ) = μ`. -/
@[simp]
theorem ofBorelMeasure_toBorelMeasure (μ : L.KeislerMeasure A α) :
    let : @IsProbabilityMeasure _ (borel _) (toBorelMeasure μ) :=
      toBorelMeasure_isProbabilityMeasure μ
    ofBorelMeasure (toBorelMeasure μ) = μ := by
  refine FirstOrder.Language.KeislerMeasure.ext fun D ↦ ?_
  exact toBorelMeasure_real_typeSet μ D

/-- Round-trip: `toBorelMeasure (ofBorelMeasure ν) = ν` for any regular Borel probability measure
`ν`. -/
theorem toBorelMeasure_ofBorelMeasure
    (ν : @Measure ((L[[A]].completeTheory M).CompleteType α) (borel _))
    [hν : @IsProbabilityMeasure _ (borel _) ν]
    (hreg : @Measure.Regular _ (borel _) _ ν) :
    toBorelMeasure (ofBorelMeasure ν) = ν := by
  let : MeasurableSpace ((L[[A]].completeTheory M).CompleteType α) := borel _
  have : IsProbabilityMeasure ν := hν
  have : IsProbabilityMeasure (toBorelMeasure (ofBorelMeasure ν)) :=
    toBorelMeasure_isProbabilityMeasure (ofBorelMeasure ν)
  refine borelMeasure_eq_of_forall_typeSet_eq _ _
    (toBorelMeasure_regular (ofBorelMeasure ν)) hreg fun D ↦ ?_
  have hreal : (toBorelMeasure (ofBorelMeasure ν)).real (DefinableSet.typeSet D) =
      ν.real (DefinableSet.typeSet D) :=
    toBorelMeasure_real_typeSet (ofBorelMeasure ν) D
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp hreal

end RieszMarkovKakutani

end KeislerMeasure

end PaperLib.FirstOrder.Language
