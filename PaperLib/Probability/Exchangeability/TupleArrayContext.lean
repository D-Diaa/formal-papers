module

public import PaperLib.MeasureTheory.Constructions.StandardBorelProbability
public import PaperLib.Probability.Exchangeability.Randomization
public import TauCeti.Algebra.GroupAction.FiniteSupportPerm
public import TauCeti.Probability.Independence.Conditional
public import TauCeti.Probability.Kernel.Randomization

import Mathlib.Logic.Equiv.Fin.Basic
import TauCeti.GroupTheory.Perm.Basic
import TauCeti.MeasureTheory.Constructions.ProdProjective
import TauCeti.MeasureTheory.MeasurableSpace.Restrict
import TauCeti.Probability.DeFinetti.Coding
import TauCeti.Probability.Exchangeability.FullyExchangeable

/-!
# Standardized Indexing, Contexts, and Conditional Independence for Finite Tuple Arrays

This module builds the foundational indexing, symmetry, context-extraction, base-level coding,
and local conditional-independence machinery for exchangeable finite injective tuple arrays indexed
by $\mathbb{N}^*_{\neq} = \Sigma_{k \in \mathbb{N}} (\mathrm{Fin}\,k \hookrightarrow \mathbb{N})$
(Kallenberg 2005, Chapter 7, Theorem 7.21):

1. **Tuple-array indices and exchangeability**: `ProbabilityTheory.TupleArrayIdx`, permutation and
   injection actions (`TupleArrayIdx.compPerm`, `TupleArrayIdx.compEmb`), and
   `ProbabilityTheory.IsExchangeableTupleArray` together with its equivalences across finitary
   permutations, arbitrary permutations, and self-embeddings of $\mathbb{N}$.
2. **Three-way vertex partition**: disjoint injective enumerations `hooverHiddenEmb`,
   `hooverReservoirEmb`, and `hooverVisibleEmb` separating hidden, reservoir, and visible
   vertices.
3. **Standardized Hoover layers and contexts**: countable index type `StdHooverIdx`, layer space
   `StdHooverZ`, context space `StdHooverCtx`, and their permutation actions
   (`StdHooverIdx.perm`, `StdHooverZ.pull`, `StdHooverCtx.pull`, `hooverSubPerm`).
4. **Base-level codings and level-$k$ conditional independence**: level-0 coding of the hidden
   data and reservoir, level-1 coding of single-vertex data via de Finetti's theorem, and
   conditional independence of $k$-vertex layers given lower-order layers via finite reindexings.

## Main declarations

- `ProbabilityTheory.TupleArrayIdx`, `ProbabilityTheory.TupleArrayIdx.compPerm`,
  `ProbabilityTheory.TupleArrayIdx.compEmb`: finite injective tuple-array index space and actions.
- `ProbabilityTheory.IsExchangeableTupleArray`,
  `ProbabilityTheory.isExchangeableTupleArray_iff_forall_perm`,
  `ProbabilityTheory.isExchangeableTupleArray_iff_forall_embedding`: exchangeability of tuple arrays
  and equivalence with arbitrary permutation and embedding invariance.
- `ProbabilityTheory.StdHooverIdx`, `ProbabilityTheory.StdHooverZ`,
  `ProbabilityTheory.StdHooverCtx`, `ProbabilityTheory.hooverSubPerm`: standardized layer indices,
  layer spaces, context spaces, and finite-subset permutation transport.
- `ProbabilityTheory.tupleArrayLayer`, `ProbabilityTheory.tupleArrayReservoir`,
  `ProbabilityTheory.tupleArrayCtx`, `ProbabilityTheory.tupleArrayObsLe`: layer, reservoir, and
  context read-offs from a tuple array, and invariance of joint laws under set replacement and
  finite permutations.
- `ProbabilityTheory.exists_levelZero_hoover_coding`,
  `ProbabilityTheory.exists_levelOne_hoover_coding`,
  `ProbabilityTheory.condIndepFun_tupleArrayLayer_obsLe`,
  `ProbabilityTheory.iCondIndepFun_tupleArrayLayer_of_finset`: level-0/level-1 functional codings
  and level-$k$ conditional independence.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory

namespace ProbabilityTheory

/-! ### Tuple-array indices and exchangeability -/

section TupleArrayIdxDefs

/-- Index space $\mathbb{N}^*_{\neq} = \Sigma_{k \in \mathbb{N}} (\mathrm{Fin}\,k \hookrightarrow
\mathbb{N})$ of finite injective tuples in $\mathbb{N}$. -/
abbrev TupleArrayIdx : Type := Σ k : ℕ, (Fin k ↪ ℕ)

/-- Reindex a finite injective tuple by a permutation $\pi \in \mathrm{Perm}(\mathbb{N})$. -/
def TupleArrayIdx.compPerm (ι : TupleArrayIdx) (π : Equiv.Perm ℕ) : TupleArrayIdx :=
  ⟨ι.1, ι.2.trans π.toEmbedding⟩

/-- Length coordinate of `TupleArrayIdx.compPerm`. -/
@[simp, grind =]
lemma TupleArrayIdx.compPerm_fst (ι : TupleArrayIdx) (π : Equiv.Perm ℕ) :
    (ι.compPerm π).1 = ι.1 := rfl

/-- Embedding coordinate of `TupleArrayIdx.compPerm`. -/
@[simp, grind =]
lemma TupleArrayIdx.compPerm_snd (ι : TupleArrayIdx) (π : Equiv.Perm ℕ) :
    (ι.compPerm π).2 = ι.2.trans π.toEmbedding := rfl

/-- Reindexing by the identity permutation fixes every tuple index. -/
@[simp]
lemma TupleArrayIdx.compPerm_one (ι : TupleArrayIdx) :
    ι.compPerm 1 = ι :=
  Sigma.ext rfl (heq_of_eq (DFunLike.ext _ _ fun _ ↦ rfl))

/-- Reindexing by a product of permutations composes right-to-left. -/
@[simp]
lemma TupleArrayIdx.compPerm_mul (ι : TupleArrayIdx) (π₁ π₂ : Equiv.Perm ℕ) :
    ι.compPerm (π₁ * π₂) = (ι.compPerm π₂).compPerm π₁ :=
  Sigma.ext rfl (heq_of_eq (DFunLike.ext _ _ fun _ ↦ rfl))

/-- Reindex a finite injective tuple by an injection $h : \mathbb{N} \hookrightarrow \mathbb{N}$.
-/
def TupleArrayIdx.compEmb (ι : TupleArrayIdx) (h : ℕ ↪ ℕ) : TupleArrayIdx :=
  ⟨ι.1, ι.2.trans h⟩

/-- Length coordinate of `TupleArrayIdx.compEmb`. -/
@[simp, grind =]
lemma TupleArrayIdx.compEmb_fst (ι : TupleArrayIdx) (h : ℕ ↪ ℕ) :
    (ι.compEmb h).1 = ι.1 := rfl

/-- Embedding coordinate of `TupleArrayIdx.compEmb`. -/
@[simp, grind =]
lemma TupleArrayIdx.compEmb_snd (ι : TupleArrayIdx) (h : ℕ ↪ ℕ) :
    (ι.compEmb h).2 = ι.2.trans h := rfl

/-- Reindexing by the identity embedding fixes every tuple index. -/
@[simp]
lemma TupleArrayIdx.compEmb_refl (ι : TupleArrayIdx) :
    ι.compEmb (Function.Embedding.refl ℕ) = ι :=
  Sigma.ext rfl (heq_of_eq (DFunLike.ext _ _ fun _ ↦ rfl))

/-- Reindexing by a composite embedding composes sequentially. -/
@[simp]
lemma TupleArrayIdx.compEmb_trans (ι : TupleArrayIdx) (h₁ h₂ : ℕ ↪ ℕ) :
    ι.compEmb (h₁.trans h₂) = (ι.compEmb h₁).compEmb h₂ :=
  Sigma.ext rfl (heq_of_eq (DFunLike.ext _ _ fun _ ↦ rfl))

/-- Permutation reindexing is the special case of embedding reindexing along `π.toEmbedding`. -/
lemma TupleArrayIdx.compPerm_eq_compEmb (ι : TupleArrayIdx) (π : Equiv.Perm ℕ) :
    ι.compPerm π = ι.compEmb π.toEmbedding := rfl

end TupleArrayIdxDefs

local instance instCountableTupleArrayIdx : Countable TupleArrayIdx :=
  Function.Injective.countable
    (f := fun ι : TupleArrayIdx ↦ (⟨ι.1, ⇑ι.2⟩ : Σ k : ℕ, (Fin k → ℕ)))
    (fun ⟨k₁, _⟩ ⟨k₂, _⟩ h ↦ by
      obtain ⟨rfl, h'⟩ := Sigma.ext_iff.mp h
      exact congrArg (Sigma.mk k₁) (DFunLike.coe_injective (eq_of_heq h')))

section TupleArrayExchangeability

private lemma ext_pi_of_forall_finset_map_restrict_eq {ι : Type*} {β : ι → Type*}
    [∀ i, MeasurableSpace (β i)] {μ ν : Measure (∀ i, β i)} [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] (h : ∀ F : Finset ι, μ.map F.restrict = ν.map F.restrict) :
    μ = ν := by
  have hprod : (Measure.dirac Unit.unit).prod μ = (Measure.dirac Unit.unit).prod ν := by
    refine TauCeti.MeasureTheory.Measure.ext_prod_pi_of_forall_finset_map_restrict_eq fun F ↦ ?_
    have h1 := (Measure.map_prod_map (Measure.dirac Unit.unit) μ measurable_id
      F.measurable_restrict).symm
    have h2 := (Measure.map_prod_map (Measure.dirac Unit.unit) ν measurable_id
      F.measurable_restrict).symm
    simp only [Measure.map_id] at h1 h2
    rw [h1, h2, h F]
  simpa [Measure.snd_prod] using congrArg Measure.snd hprod

/-- A random tuple array $X : \Omega \to \mathbb{N}^*_{\neq} \to \alpha$ on a measure space
$(\Omega, \mu)$ is exchangeable if its pushforward law is invariant under every finitely supported
permutation $\pi \in \mathrm{Perm}_{\mathrm{fin}}(\mathbb{N})$. -/
def IsExchangeableTupleArray {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    (X : Ω → TupleArrayIdx → α) (μ : Measure Ω) : Prop :=
  ∀ π ∈ Equiv.Perm.finitary ℕ, μ.map (fun ω ι ↦ X ω (ι.compPerm π)) = μ.map X

/-- Definitional characterization of `ProbabilityTheory.IsExchangeableTupleArray`. -/
@[simp, grind =]
lemma isExchangeableTupleArray_iff {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    {X : Ω → TupleArrayIdx → α} {μ : Measure Ω} :
    IsExchangeableTupleArray X μ ↔
      ∀ π ∈ Equiv.Perm.finitary ℕ, μ.map (fun ω ι ↦ X ω (ι.compPerm π)) = μ.map X :=
  Iff.rfl

/-- An exchangeable, $\mu$-almost everywhere measurable tuple array on a finite measure space has
law invariant under every injective self-embedding $h : \mathbb{N} \hookrightarrow \mathbb{N}$. -/
theorem IsExchangeableTupleArray.map_comp_embedding {Ω α : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] {X : Ω → TupleArrayIdx → α} {μ : Measure Ω} [IsFiniteMeasure μ]
    (hX_meas : AEMeasurable X μ) (hX : IsExchangeableTupleArray X μ) (h : ℕ ↪ ℕ) :
    μ.map (fun ω ι ↦ X ω (ι.compEmb h)) = μ.map X := by
  classical
  refine ext_pi_of_forall_finset_map_restrict_eq fun F ↦ ?_
  let S : Finset ℕ := F.biUnion fun ι ↦ Finset.univ.image ι.2
  have hS_mem : ∀ ι ∈ F, ∀ j : Fin ι.1, ι.2 j ∈ S := fun ι hι j ↦
    Finset.mem_biUnion.mpr ⟨ι, hι, Finset.mem_image_of_mem _ (Finset.mem_univ j)⟩
  obtain ⟨π, hπ_fin, hπ_eq⟩ := Equiv.Perm.exists_finite_compl_fixedBy_apply_eq
    (Function.Embedding.subtype (· ∈ S)) ((Function.Embedding.subtype (· ∈ S)).trans h)
  have h_proj : Measurable (F.restrict : (TupleArrayIdx → α) → (F → α)) :=
    Finset.measurable_restrict F
  have h_comp_emb : AEMeasurable (fun ω (ι : TupleArrayIdx) ↦ X ω (ι.compEmb h)) μ :=
    (Measurable.of_eval fun (ι : TupleArrayIdx) ↦
      measurable_pi_apply (ι.compEmb h)).comp_aemeasurable hX_meas
  have h_comp_perm : AEMeasurable (fun ω (ι : TupleArrayIdx) ↦ X ω (ι.compPerm π)) μ :=
    (Measurable.of_eval fun (ι : TupleArrayIdx) ↦
      measurable_pi_apply (ι.compPerm π)).comp_aemeasurable hX_meas
  have h_eq_res : (F.restrict ∘ fun ω (ι : TupleArrayIdx) ↦ X ω (ι.compEmb h)) =
      (F.restrict ∘ fun ω (ι : TupleArrayIdx) ↦ X ω (ι.compPerm π)) := by
    ext ω ⟨ι, hι⟩
    change X ω (ι.compEmb h) = X ω (ι.compPerm π)
    congr 1
    exact Sigma.ext rfl (heq_of_eq (DFunLike.ext _ _ fun j ↦ (hπ_eq ⟨ι.2 j, hS_mem ι hι j⟩).symm))
  rw [AEMeasurable.map_map_of_aemeasurable h_proj.aemeasurable h_comp_emb, h_eq_res,
    ← AEMeasurable.map_map_of_aemeasurable h_proj.aemeasurable h_comp_perm,
    hX π (Equiv.Perm.mem_finitary.mpr hπ_fin)]

/-- An exchangeable, $\mu$-almost everywhere measurable tuple array on a finite measure space has
law invariant under every permutation $\pi \in \mathrm{Perm}(\mathbb{N})$. -/
theorem IsExchangeableTupleArray.map_comp_perm {Ω α : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] {X : Ω → TupleArrayIdx → α} {μ : Measure Ω} [IsFiniteMeasure μ]
    (hX_meas : AEMeasurable X μ) (hX : IsExchangeableTupleArray X μ) (π : Equiv.Perm ℕ) :
    μ.map (fun ω ι ↦ X ω (ι.compPerm π)) = μ.map X :=
  hX.map_comp_embedding hX_meas π.toEmbedding

/-- For a $\mu$-almost everywhere measurable tuple array on a finite measure space, exchangeability
under finitary permutations is equivalent to invariance under all permutations of $\mathbb{N}$. -/
theorem isExchangeableTupleArray_iff_forall_perm {Ω α : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] {X : Ω → TupleArrayIdx → α} {μ : Measure Ω} [IsFiniteMeasure μ]
    (hX_meas : AEMeasurable X μ) :
    IsExchangeableTupleArray X μ ↔
      ∀ π : Equiv.Perm ℕ, μ.map (fun ω ι ↦ X ω (ι.compPerm π)) = μ.map X :=
  ⟨fun h π ↦ h.map_comp_perm hX_meas π, fun h π _ ↦ h π⟩

/-- For a $\mu$-almost everywhere measurable tuple array on a finite measure space, exchangeability
is equivalent to invariance under all injective self-embeddings of $\mathbb{N}$. -/
theorem isExchangeableTupleArray_iff_forall_embedding {Ω α : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] {X : Ω → TupleArrayIdx → α} {μ : Measure Ω} [IsFiniteMeasure μ]
    (hX_meas : AEMeasurable X μ) :
    IsExchangeableTupleArray X μ ↔
      ∀ h : ℕ ↪ ℕ, μ.map (fun ω ι ↦ X ω (ι.compEmb h)) = μ.map X :=
  ⟨fun hX h ↦ hX.map_comp_embedding hX_meas h, fun h π _ ↦ h π.toEmbedding⟩

/-- The pushforward path law of an exchangeable, $\mu$-almost everywhere measurable tuple array is
an exchangeable canonical law on `TupleArrayIdx → α`. -/
theorem IsExchangeableTupleArray.id_map {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    {X : Ω → TupleArrayIdx → α} {μ : Measure Ω} (hX_meas : AEMeasurable X μ)
    (hX : IsExchangeableTupleArray X μ) :
    IsExchangeableTupleArray id (μ.map X) := by
  intro π hπ
  have hmeas : Measurable (fun (x : TupleArrayIdx → α) (ι : TupleArrayIdx) ↦ x (ι.compPerm π)) :=
    Measurable.of_eval fun (ι : TupleArrayIdx) ↦ measurable_pi_apply (ι.compPerm π)
  simp only [id_eq, Measure.map_id]
  rw [AEMeasurable.map_map_of_aemeasurable hmeas.aemeasurable hX_meas]
  exact hX π hπ

/-- Restricting an exchangeable tuple array to 1-tuples produces an exchangeable sequence
`ProbabilityTheory.IsExchangeable`. -/
theorem IsExchangeableTupleArray.isExchangeable_evalOne {Ω α : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] {X : Ω → TupleArrayIdx → α} {μ : Measure Ω} [IsFiniteMeasure μ]
    (hX_meas : AEMeasurable X μ) (hX : IsExchangeableTupleArray X μ) :
    IsExchangeable
      (fun ω (n : ℕ) ↦ X ω ⟨1, ⟨fun _ ↦ n, fun _ _ _ ↦ Subsingleton.elim _ _⟩⟩) μ := by
  intro τ
  let F : (TupleArrayIdx → α) → (ℕ → α) :=
    fun x n ↦ x ⟨1, ⟨fun _ ↦ n, fun _ _ _ ↦ Subsingleton.elim _ _⟩⟩
  have hF : Measurable F := Measurable.of_eval fun n ↦ measurable_pi_apply _
  have hperm : (fun ω (n : ℕ) ↦
      X ω ⟨1, ⟨fun _ ↦ τ n, fun _ _ _ ↦ Subsingleton.elim _ _⟩⟩) =
      F ∘ fun ω ι ↦ X ω (ι.compPerm τ) := rfl
  have hmeas_perm : AEMeasurable (fun ω (ι : TupleArrayIdx) ↦ X ω (ι.compPerm τ)) μ :=
    (Measurable.of_eval fun (ι : TupleArrayIdx) ↦
      measurable_pi_apply (ι.compPerm τ)).comp_aemeasurable hX_meas
  rw [hperm, ← AEMeasurable.map_map_of_aemeasurable hF.aemeasurable hmeas_perm,
    hX.map_comp_perm hX_meas τ, AEMeasurable.map_map_of_aemeasurable hF.aemeasurable hX_meas]
  rfl

end TupleArrayExchangeability

/-! ### Three-way partition of `ℕ` -/

section PartitionNat

/-- Hidden-vertex enumeration $a \mapsto 3a$ in the three-way partition of $\mathbb{N}$. -/
def hooverHiddenEmb : ℕ ↪ ℕ := ⟨fun a ↦ 3 * a, fun _ _ h ↦ by dsimp only at h; omega⟩

/-- Reservoir-vertex enumeration $a \mapsto 3a + 1$ in the three-way partition of $\mathbb{N}$. -/
def hooverReservoirEmb : ℕ ↪ ℕ := ⟨fun a ↦ 3 * a + 1, fun _ _ h ↦ by dsimp only at h; omega⟩

/-- Visible-vertex enumeration $a \mapsto 3a + 2$ in the three-way partition of $\mathbb{N}$. -/
def hooverVisibleEmb : ℕ ↪ ℕ := ⟨fun a ↦ 3 * a + 2, fun _ _ h ↦ by dsimp only at h; omega⟩

@[simp] lemma hooverHiddenEmb_apply (a : ℕ) : hooverHiddenEmb a = 3 * a := rfl

@[simp] lemma hooverReservoirEmb_apply (a : ℕ) : hooverReservoirEmb a = 3 * a + 1 := rfl

@[simp] lemma hooverVisibleEmb_apply (a : ℕ) : hooverVisibleEmb a = 3 * a + 2 := rfl

/-- Hidden and reservoir indices are never equal. -/
lemma hooverHidden_ne_reservoir (a b : ℕ) : hooverHiddenEmb a ≠ hooverReservoirEmb b := by
  simp; omega

/-- Hidden and visible indices are never equal. -/
lemma hooverHidden_ne_visible (a b : ℕ) : hooverHiddenEmb a ≠ hooverVisibleEmb b := by
  simp; omega

/-- Reservoir and visible indices are never equal. -/
lemma hooverReservoir_ne_visible (a b : ℕ) : hooverReservoirEmb a ≠ hooverVisibleEmb b := by
  simp; omega

/-- The ranges of `hooverHiddenEmb` and `hooverReservoirEmb` are disjoint. -/
lemma disjoint_range_hooverHidden_reservoir :
    Disjoint (Set.range hooverHiddenEmb) (Set.range hooverReservoirEmb) :=
  Set.disjoint_left.mpr fun _ ⟨a, ha⟩ ⟨b, hb⟩ ↦ hooverHidden_ne_reservoir a b (ha.trans hb.symm)

/-- The ranges of `hooverHiddenEmb` and `hooverVisibleEmb` are disjoint. -/
lemma disjoint_range_hooverHidden_visible :
    Disjoint (Set.range hooverHiddenEmb) (Set.range hooverVisibleEmb) :=
  Set.disjoint_left.mpr fun _ ⟨a, ha⟩ ⟨b, hb⟩ ↦ hooverHidden_ne_visible a b (ha.trans hb.symm)

/-- The ranges of `hooverReservoirEmb` and `hooverVisibleEmb` are disjoint. -/
lemma disjoint_range_hooverReservoir_visible :
    Disjoint (Set.range hooverReservoirEmb) (Set.range hooverVisibleEmb) :=
  Set.disjoint_left.mpr fun _ ⟨a, ha⟩ ⟨b, hb⟩ ↦ hooverReservoir_ne_visible a b (ha.trans hb.symm)

end PartitionNat

/-! ### Standardized Hoover indexing spaces and permutation actions -/

section StdHooverSpaces

/-- Standardized tuple index relative to $k$ distinguished vertices and $\mathbb{N}$ hidden
vertices, requiring every distinguished coordinate $j \in \mathrm{Fin}\,k$ to appear in the range
of the tuple embedding. -/
structure StdHooverIdx (k : ℕ) : Type where
  /-- Length of the tuple. -/
  len : ℕ
  /-- Injective tuple embedding into $\mathbb{N} \oplus \mathrm{Fin}\,k$. -/
  emb : Fin len ↪ ℕ ⊕ Fin k
  /-- Every distinguished index in $\mathrm{Fin}\,k$ occurs in the tuple. -/
  surj_inr : ∀ j : Fin k, Sum.inr j ∈ Set.range emb

/-- Extensionality for `StdHooverIdx`. -/
@[ext (iff := false)]
lemma StdHooverIdx.ext {k : ℕ} {ι₁ ι₂ : StdHooverIdx k} (hlen : ι₁.len = ι₂.len)
    (hemb : ∀ a : Fin ι₁.len, ι₁.emb a = ι₂.emb (Fin.cast hlen a)) :
    ι₁ = ι₂ := by
  cases ι₁ with | mk l₁ e₁ s₁ =>
  cases ι₂ with | mk l₂ e₂ s₂ =>
  dsimp only at hlen hemb
  subst hlen
  have he : e₁ = e₂ := DFunLike.ext e₁ e₂ hemb
  subst he
  rfl

instance instCountableStdHooverIdx (k : ℕ) : Countable (StdHooverIdx k) :=
  Function.Injective.countable
    (f := fun ι : StdHooverIdx k ↦ (⟨ι.len, ⇑ι.emb⟩ : Σ m : ℕ, (Fin m → ℕ ⊕ Fin k)))
    (fun ⟨_, _, _⟩ ⟨_, _, _⟩ h ↦ by
      obtain ⟨rfl, h'⟩ := Sigma.ext_iff.mp h
      exact StdHooverIdx.ext rfl (congrFun (eq_of_heq h')))

instance instNonemptyStdHooverIdx (k : ℕ) : Nonempty (StdHooverIdx k) :=
  ⟨⟨k, ⟨Sum.inr, Sum.inr_injective⟩, fun j ↦ ⟨j, rfl⟩⟩⟩

/-- Canonical $k$-tuple index `Sum.inr : Fin k ↪ ℕ ⊕ Fin k` inside `StdHooverIdx k`. -/
def StdHooverIdx.idIdx (k : ℕ) : StdHooverIdx k :=
  ⟨k, ⟨Sum.inr, Sum.inr_injective⟩, fun j ↦ ⟨j, rfl⟩⟩

@[simp] lemma StdHooverIdx.idIdx_len (k : ℕ) : (StdHooverIdx.idIdx k).len = k := rfl

lemma StdHooverIdx.idIdx_emb_apply {k : ℕ} (j : Fin k) :
    (StdHooverIdx.idIdx k).emb j = Sum.inr j := rfl

/-- Permute the $k$ distinguished vertices in `StdHooverIdx k` by $\sigma \in
\mathrm{Perm}(\mathrm{Fin}\,k)$. -/
def StdHooverIdx.perm {k : ℕ} (σ : Equiv.Perm (Fin k)) (ι : StdHooverIdx k) :
    StdHooverIdx k where
  len := ι.len
  emb := ι.emb.trans (Equiv.sumCongr (Equiv.refl ℕ) σ).toEmbedding
  surj_inr j := by obtain ⟨a, ha⟩ := ι.surj_inr (σ⁻¹ j); exact ⟨a, by simp [ha]⟩

@[simp] lemma StdHooverIdx.perm_len {k : ℕ} (σ : Equiv.Perm (Fin k)) (ι : StdHooverIdx k) :
    (ι.perm σ).len = ι.len := rfl

lemma StdHooverIdx.perm_emb_apply {k : ℕ} (σ : Equiv.Perm (Fin k)) (ι : StdHooverIdx k)
    (a : Fin ι.len) : (ι.perm σ).emb a = Sum.map id σ (ι.emb a) := rfl

@[simp] lemma StdHooverIdx.perm_one {k : ℕ} (ι : StdHooverIdx k) : ι.perm 1 = ι := by
  obtain ⟨l, e, s⟩ := ι; refine StdHooverIdx.ext rfl fun a ↦ ?_
  change Sum.map id (⇑(1 : Equiv.Perm (Fin k))) (e a) = e a; cases e a <;> simp

@[simp] lemma StdHooverIdx.perm_mul {k : ℕ} (σ₁ σ₂ : Equiv.Perm (Fin k)) (ι : StdHooverIdx k) :
    ι.perm (σ₁ * σ₂) = (ι.perm σ₂).perm σ₁ := by
  obtain ⟨l, e, s⟩ := ι; refine StdHooverIdx.ext rfl fun a ↦ ?_
  change Sum.map id (⇑(σ₁ * σ₂)) (e a) = Sum.map id (⇑σ₁) (Sum.map id (⇑σ₂) (e a))
  cases e a <;> simp

/-- Transport a `StdHooverIdx` along a cardinality equality $m = n$. -/
def StdHooverIdx.cast {m n : ℕ} (h : m = n) (ι : StdHooverIdx m) : StdHooverIdx n where
  len := ι.len
  emb := ι.emb.trans (Equiv.sumCongr (Equiv.refl ℕ) (Fin.castOrderIso h).toEquiv).toEmbedding
  surj_inr j := by
    obtain ⟨a, ha⟩ := ι.surj_inr ((Fin.castOrderIso h.symm) j); exact ⟨a, by simp [ha]⟩

@[simp] lemma StdHooverIdx.cast_len {m n : ℕ} (h : m = n) (ι : StdHooverIdx m) :
    (ι.cast h).len = ι.len := rfl

lemma StdHooverIdx.cast_emb_apply {m n : ℕ} (h : m = n) (ι : StdHooverIdx m)
    (a : Fin ι.len) : (ι.cast h).emb a = Sum.map id (Fin.castOrderIso h) (ι.emb a) := rfl

@[simp] lemma StdHooverIdx.cast_rfl {m : ℕ} (ι : StdHooverIdx m) : ι.cast rfl = ι := by
  obtain ⟨l, e, s⟩ := ι; refine StdHooverIdx.ext rfl fun a ↦ ?_
  change Sum.map id (Fin.castOrderIso rfl) (e a) = e a; cases e a <;> rfl

@[simp] lemma StdHooverIdx.cast_cast {m n p : ℕ} (h₁ : m = n) (h₂ : n = p) (ι : StdHooverIdx m) :
    (ι.cast h₁).cast h₂ = ι.cast (h₁.trans h₂) := by subst h₁ h₂; simp

/-- Standardized layer data indexed by `StdHooverIdx k`. -/
abbrev StdHooverZ (k : ℕ) (α : Type*) : Type _ := StdHooverIdx k → α

/-- Pull back standardized layer data along a permutation
$\sigma \in \mathrm{Perm}(\mathrm{Fin}\,k)$. -/
def StdHooverZ.pull {k : ℕ} {α : Type*} (σ : Equiv.Perm (Fin k)) (z : StdHooverZ k α) :
    StdHooverZ k α := fun ι ↦ z (ι.perm σ)

@[simp] lemma StdHooverZ.pull_apply {k : ℕ} {α : Type*} (σ : Equiv.Perm (Fin k))
    (z : StdHooverZ k α) (ι : StdHooverIdx k) : z.pull σ ι = z (ι.perm σ) := rfl

@[simp] lemma StdHooverZ.pull_one {k : ℕ} {α : Type*} (z : StdHooverZ k α) :
    z.pull 1 = z := by ext ι; simp

lemma StdHooverZ.pull_mul {k : ℕ} {α : Type*} (σ₁ σ₂ : Equiv.Perm (Fin k))
    (z : StdHooverZ k α) : z.pull (σ₁ * σ₂) = (z.pull σ₁).pull σ₂ := by ext ι; simp

@[simp] lemma StdHooverZ.pull_inv_pull {k : ℕ} {α : Type*} (σ : Equiv.Perm (Fin k))
    (z : StdHooverZ k α) : (z.pull σ).pull σ⁻¹ = z := by
  rw [← StdHooverZ.pull_mul, mul_inv_cancel, StdHooverZ.pull_one]

@[simp] lemma StdHooverZ.pull_pull_inv {k : ℕ} {α : Type*} (σ : Equiv.Perm (Fin k))
    (z : StdHooverZ k α) : (z.pull σ⁻¹).pull σ = z := by
  rw [← StdHooverZ.pull_mul, inv_mul_cancel, StdHooverZ.pull_one]

/-- Pulling standardized layer data by $\sigma$ is measurable. -/
lemma measurable_pull_stdHooverZ {k : ℕ} {α : Type*} [MeasurableSpace α]
    (σ : Equiv.Perm (Fin k)) : Measurable (StdHooverZ.pull (α := α) σ) :=
  Measurable.of_eval fun ι ↦ measurable_pi_apply (ι.perm σ)

/-- Transport standardized layer data along a cardinality equality $m = n$. -/
def StdHooverZ.congr {m n : ℕ} {α : Type*} (h : m = n) (z : StdHooverZ m α) :
    StdHooverZ n α := fun ι ↦ z (ι.cast h.symm)

@[simp] lemma StdHooverZ.congr_apply {m n : ℕ} {α : Type*} (h : m = n) (z : StdHooverZ m α)
    (ι : StdHooverIdx n) : z.congr h ι = z (ι.cast h.symm) := rfl

@[simp] lemma StdHooverZ.congr_rfl {m : ℕ} {α : Type*} (z : StdHooverZ m α) :
    z.congr rfl = z := by ext ι; simp

@[simp] lemma StdHooverZ.congr_congr {m n p : ℕ} {α : Type*} (h₁ : m = n) (h₂ : n = p)
    (z : StdHooverZ m α) : (z.congr h₁).congr h₂ = z.congr (h₁.trans h₂) := by subst h₁ h₂; simp

/-- Transporting standardized layer data along $m = n$ is measurable. -/
lemma measurable_congr_stdHooverZ {m n : ℕ} {α : Type*} [MeasurableSpace α] (h : m = n) :
    Measurable (StdHooverZ.congr (α := α) h) :=
  Measurable.of_eval fun ι ↦ measurable_pi_apply (ι.cast h.symm)

/-- Induced permutation on `Fin T.card` obtained by restricting $\sigma \in
\mathrm{Perm}(\mathrm{Fin}\,k)$ to a subset $T \subseteq \mathrm{Fin}\,k$ and comparing order
embeddings. -/
def hooverSubPerm {k : ℕ} (σ : Equiv.Perm (Fin k)) (T : Finset (Fin k)) :
    Equiv.Perm (Fin T.card) :=
  let T' := T.map σ.toEmbedding
  let hcard : T'.card = T.card := Finset.card_map _
  let eT : Fin T.card ≃o T := T.orderIsoOfFin rfl
  let eT' : Fin T.card ≃o T' := (Fin.castOrderIso hcard.symm).trans (T'.orderIsoOfFin rfl)
  let eMap : T ≃ T' :=
    { toFun := fun x ↦ ⟨σ x.1, Finset.mem_map_of_mem _ x.2⟩
      invFun := fun y ↦ ⟨σ⁻¹ y.1, by
        obtain ⟨x, hx, hxy⟩ := Finset.mem_map.mp y.2
        simpa [← hxy] using hx⟩
      left_inv := fun x ↦ Subtype.ext (σ.symm_apply_apply x.1)
      right_inv := fun y ↦ Subtype.ext (σ.apply_symm_apply y.1) }
  (eT.toEquiv.trans eMap).trans eT'.toEquiv.symm

/-- Defining equivariance of `hooverSubPerm` with respect to `Finset.orderEmbOfFin`. -/
@[simp]
lemma orderEmbOfFin_hooverSubPerm {k : ℕ} (σ : Equiv.Perm (Fin k)) (T : Finset (Fin k))
    (a : Fin T.card) :
    ((T.map σ.toEmbedding).orderEmbOfFin (Finset.card_map _)) (hooverSubPerm σ T a) =
      σ (T.orderEmbOfFin rfl a) := by
  dsimp [hooverSubPerm]
  set T' := T.map σ.toEmbedding
  have hcard : T'.card = T.card := Finset.card_map _
  set eT' : Fin T.card ≃o T' := (Fin.castOrderIso hcard.symm).trans (T'.orderIsoOfFin rfl)
  have h1 : ∀ b : Fin T.card, (T'.orderEmbOfFin hcard) b = (eT' b).1 := fun _ ↦ rfl
  rw [h1]
  have h2 := eT'.apply_symm_apply ⟨σ ((T.orderIsoOfFin rfl a).1),
    Finset.mem_map_of_mem _ (T.orderIsoOfFin rfl a).2⟩
  exact congrArg Subtype.val h2

private lemma orderEmbOfFin_map_apply {α β : Type*} [LinearOrder α] [LinearOrder β]
    (e : α ↪o β) (T : Finset α) {k : ℕ} (hk : T.card = k)
    {hmap : (T.map e.toEmbedding).card = k} (j : Fin k) :
    (T.map e.toEmbedding).orderEmbOfFin hmap j = e (T.orderEmbOfFin hk j) := by
  have hu := Finset.orderEmbOfFin_unique hmap
    (f := fun b ↦ e (T.orderEmbOfFin hk b))
    (fun b ↦ Finset.mem_map_of_mem _ (Finset.orderEmbOfFin_mem T hk b))
    (e.strictMono.comp (T.orderEmbOfFin hk).strictMono)
  exact (congrFun hu j).symm

private lemma orderEmbOfFin_castOrderIso {α : Type*} [LinearOrder α] (T : Finset α)
    {m n : ℕ} (hm : T.card = m) (hmn : m = n) (j : Fin n) :
    T.orderEmbOfFin hm (Fin.castOrderIso hmn.symm j) = T.orderEmbOfFin (hm.trans hmn) j := by
  subst hmn; rfl

/-- Standardized context at level $k$: hidden data `StdHooverZ 0 α`, reservoir data
`ℕ → StdHooverZ 1 α`, and all strict sub-tuple layers for $T \subsetneq \mathrm{Fin}\,k$. -/
abbrev StdHooverCtx (k : ℕ) (α : Type*) : Type _ :=
  StdHooverZ 0 α × (ℕ → StdHooverZ 1 α) ×
    (∀ T : {T : Finset (Fin k) // T.card < k}, StdHooverZ T.1.card α)

/-- Pull back a standardized level-$k$ context along $\sigma \in \mathrm{Perm}(\mathrm{Fin}\,k)$.
-/
def StdHooverCtx.pull {k : ℕ} {α : Type*} (σ : Equiv.Perm (Fin k)) (c : StdHooverCtx k α) :
    StdHooverCtx k α :=
  (c.1, c.2.1, fun T ↦
    let T' := T.1.map σ.toEmbedding
    have hT' : T'.card < k := by rw [Finset.card_map]; exact T.2
    ((c.2.2 ⟨T', hT'⟩).congr (Finset.card_map _)).pull (hooverSubPerm σ T.1))

@[simp]
lemma StdHooverCtx.pull_fst {k : ℕ} {α : Type*} (σ : Equiv.Perm (Fin k))
    (c : StdHooverCtx k α) :
    (c.pull σ).1 = c.1 := rfl

@[simp]
lemma StdHooverCtx.pull_snd_fst {k : ℕ} {α : Type*} (σ : Equiv.Perm (Fin k))
    (c : StdHooverCtx k α) :
    (c.pull σ).2.1 = c.2.1 := rfl

lemma StdHooverCtx.pull_snd_snd_apply {k : ℕ} {α : Type*} (σ : Equiv.Perm (Fin k))
    (c : StdHooverCtx k α) (T : {T : Finset (Fin k) // T.card < k}) :
    (c.pull σ).2.2 T =
      ((c.2.2 ⟨T.1.map σ.toEmbedding, by rw [Finset.card_map]; exact T.2⟩).congr
        (Finset.card_map _)).pull (hooverSubPerm σ T.1) := rfl

private lemma stdHooverIdx_ext_len {k l : ℕ} {ι₁ ι₂ : StdHooverIdx k}
    (h₁ : ι₁.len = l) (h₂ : ι₂.len = l)
    (hemb : ∀ a : Fin l, ι₁.emb (Fin.cast h₁.symm a) = ι₂.emb (Fin.cast h₂.symm a)) :
    ι₁ = ι₂ := by
  refine StdHooverIdx.ext (h₁.trans h₂.symm) fun a ↦ ?_
  simpa using hemb (Fin.cast h₁ a)

private lemma orderEmbOfFin_finset_congr {α : Type*} [LinearOrder α] {T₁ T₂ : Finset α}
    (hT : T₁ = T₂) {m₁ m₂ : ℕ} (h₁ : T₁.card = m₁) (h₂ : T₂.card = m₂)
    (h₁₂ : m₁ = m₂) (j : Fin m₂) :
    T₁.orderEmbOfFin h₁ (Fin.castOrderIso h₁₂.symm j) = T₂.orderEmbOfFin h₂ j := by
  subst hT h₁₂; rfl

private lemma stdHooverZ_congr_eq_of_finset_eq {k : ℕ} {α : Type*}
    (f : ∀ T : {T : Finset (Fin k) // T.card < k}, StdHooverZ T.1.card α)
    {T₁ T₂ : Finset (Fin k)} (h₁ : T₁.card < k) (h₂ : T₂.card < k) (hT : T₁ = T₂) :
    (f ⟨T₁, h₁⟩).congr (congrArg Finset.card hT) = f ⟨T₂, h₂⟩ := by
  subst hT; simp

@[simp]
lemma StdHooverCtx.pull_one {k : ℕ} {α : Type*} (c : StdHooverCtx k α) :
    c.pull 1 = c := by
  refine Prod.ext rfl (Prod.ext rfl (funext fun T ↦ ?_))
  set T' := T.1.map (1 : Equiv.Perm (Fin k)).toEmbedding
  have hT_eq : T' = T.1 := by ext x; simp [T', Equiv.Perm.one_def]
  have hT' : T'.card < k := by rw [Finset.card_map]; exact T.2
  have h_congr := stdHooverZ_congr_eq_of_finset_eq c.2.2 hT' T.2 hT_eq
  ext ι
  rw [StdHooverCtx.pull_snd_snd_apply, StdHooverZ.pull_apply, StdHooverZ.congr_apply, ← h_congr,
    StdHooverZ.congr_apply]
  refine congrArg (c.2.2 ⟨T', hT'⟩) (stdHooverIdx_ext_len (l := ι.len) rfl rfl fun a ↦ ?_)
  change (Equiv.sumCongr (Equiv.refl ℕ) (Fin.castOrderIso _).toEquiv)
      ((Equiv.sumCongr (Equiv.refl ℕ) (hooverSubPerm 1 T.1)) (ι.emb a)) =
    (Equiv.sumCongr (Equiv.refl ℕ) (Fin.castOrderIso _).toEquiv) (ι.emb a)
  rcases ι.emb a with n | j
  · rfl
  · simp only [Equiv.sumCongr_apply, Sum.map_inr, Sum.inr.injEq, RelIso.coe_fn_toEquiv]
    have hL := orderEmbOfFin_finset_congr hT_eq rfl rfl (congrArg Finset.card hT_eq) j
    have hR : T'.orderEmbOfFin rfl
        (Fin.castOrderIso (Finset.card_map _).symm (hooverSubPerm 1 T.1 j)) =
        T.1.orderEmbOfFin rfl j := by
      rw [orderEmbOfFin_finset_congr rfl rfl (Finset.card_map _) (Finset.card_map _),
        orderEmbOfFin_hooverSubPerm]; simp
    exact (T'.orderEmbOfFin rfl).injective (hR.trans hL.symm)

lemma StdHooverCtx.pull_mul {k : ℕ} {α : Type*} (σ₁ σ₂ : Equiv.Perm (Fin k))
    (c : StdHooverCtx k α) :
    c.pull (σ₁ * σ₂) = (c.pull σ₁).pull σ₂ := by
  refine Prod.ext rfl (Prod.ext rfl (funext fun T ↦ ?_))
  set T₂ := T.1.map σ₂.toEmbedding
  have h₂ : T₂.card < k := by rw [Finset.card_map]; exact T.2
  set T₁₂ := T₂.map σ₁.toEmbedding
  have h₁₂ : T₁₂.card < k := by rw [Finset.card_map]; exact h₂
  set T₃ := T.1.map (σ₁ * σ₂).toEmbedding
  have h₃ : T₃.card < k := by rw [Finset.card_map]; exact T.2
  have hT_eq : T₁₂ = T₃ := by dsimp only [T₁₂, T₂, T₃]; rw [Finset.map_map]; congr 1
  have h_congr := stdHooverZ_congr_eq_of_finset_eq c.2.2 h₁₂ h₃ hT_eq
  ext ι
  rw [StdHooverCtx.pull_snd_snd_apply, StdHooverCtx.pull_snd_snd_apply]
  simp only [StdHooverZ.pull_apply, StdHooverZ.congr_apply]
  rw [← h_congr, StdHooverZ.congr_apply]
  refine congrArg (c.2.2 ⟨T₁₂, h₁₂⟩) (stdHooverIdx_ext_len (l := ι.len) rfl rfl fun a ↦ ?_)
  change (Equiv.sumCongr (Equiv.refl ℕ) (Fin.castOrderIso _).toEquiv)
      ((Equiv.sumCongr (Equiv.refl ℕ) (Fin.castOrderIso _).toEquiv)
        ((Equiv.sumCongr (Equiv.refl ℕ) (hooverSubPerm (σ₁ * σ₂) T.1)) (ι.emb a))) =
    (Equiv.sumCongr (Equiv.refl ℕ) (Fin.castOrderIso _).toEquiv)
      ((Equiv.sumCongr (Equiv.refl ℕ) (hooverSubPerm σ₁ T₂))
        ((Equiv.sumCongr (Equiv.refl ℕ) (Fin.castOrderIso _).toEquiv)
          ((Equiv.sumCongr (Equiv.refl ℕ) (hooverSubPerm σ₂ T.1)) (ι.emb a))))
  rcases ι.emb a with n | j
  · rfl
  · simp only [Equiv.sumCongr_apply, Sum.map_inr, Sum.inr.injEq, RelIso.coe_fn_toEquiv]
    have hL : T₁₂.orderEmbOfFin rfl (Fin.castOrderIso (congrArg Finset.card hT_eq.symm)
        (Fin.castOrderIso (Finset.card_map (σ₁ * σ₂).toEmbedding).symm
          (hooverSubPerm (σ₁ * σ₂) T.1 j))) = (σ₁ * σ₂) (T.1.orderEmbOfFin rfl j) := by
      rw [orderEmbOfFin_finset_congr hT_eq rfl rfl (congrArg Finset.card hT_eq),
        orderEmbOfFin_finset_congr rfl rfl (Finset.card_map _) (Finset.card_map _),
        orderEmbOfFin_hooverSubPerm]
    have hR : T₁₂.orderEmbOfFin rfl (Fin.castOrderIso (Finset.card_map σ₁.toEmbedding).symm
        (hooverSubPerm σ₁ T₂ (Fin.castOrderIso (Finset.card_map σ₂.toEmbedding).symm
          (hooverSubPerm σ₂ T.1 j)))) = σ₁ (σ₂ (T.1.orderEmbOfFin rfl j)) := by
      rw [orderEmbOfFin_finset_congr rfl rfl (Finset.card_map _) (Finset.card_map _),
        orderEmbOfFin_hooverSubPerm,
        orderEmbOfFin_finset_congr rfl rfl (Finset.card_map _) (Finset.card_map _),
        orderEmbOfFin_hooverSubPerm]
    exact (T₁₂.orderEmbOfFin rfl).injective
      (hL.trans ((Equiv.Perm.mul_apply σ₁ σ₂ _).trans hR.symm))

@[simp] lemma StdHooverCtx.pull_inv_pull {k : ℕ} {α : Type*} (σ : Equiv.Perm (Fin k))
    (c : StdHooverCtx k α) : (c.pull σ).pull σ⁻¹ = c := by
  rw [← StdHooverCtx.pull_mul, mul_inv_cancel, StdHooverCtx.pull_one]

@[simp] lemma StdHooverCtx.pull_pull_inv {k : ℕ} {α : Type*} (σ : Equiv.Perm (Fin k))
    (c : StdHooverCtx k α) : (c.pull σ⁻¹).pull σ = c := by
  rw [← StdHooverCtx.pull_mul, inv_mul_cancel, StdHooverCtx.pull_one]

/-- Pulling a standardized level-$k$ context by $\sigma$ is measurable. -/
lemma measurable_pull_stdHooverCtx {k : ℕ} {α : Type*} [MeasurableSpace α]
    (σ : Equiv.Perm (Fin k)) :
    Measurable (StdHooverCtx.pull (α := α) σ) := by
  refine (measurable_fst).prodMk ((measurable_fst.comp measurable_snd).prodMk
    (Measurable.of_eval fun T ↦ ?_))
  have hproj : Measurable (fun c : StdHooverCtx k α ↦
      c.2.2 ⟨T.1.map σ.toEmbedding, by rw [Finset.card_map]; exact T.2⟩) :=
    (measurable_pi_apply _).comp (measurable_snd.comp measurable_snd)
  exact ((measurable_pull_stdHooverZ (hooverSubPerm σ T.1)).comp
    (measurable_congr_stdHooverZ (Finset.card_map σ.toEmbedding))).comp hproj

end StdHooverSpaces

/-! ### Reading standardized layers and contexts from a tuple array -/

section LayerExtraction

/-- Combine the hidden-vertex enumeration `hooverHiddenEmb` with a disjoint visible embedding
`s : Fin k ↪ ℕ`. -/
def hooverSumEmb {k : ℕ} (s : Fin k ↪ ℕ)
    (hs : Disjoint (Set.range hooverHiddenEmb) (Set.range s)) : ℕ ⊕ Fin k ↪ ℕ :=
  ⟨Sum.elim hooverHiddenEmb s, hooverHiddenEmb.injective.sumElim s.injective fun a b hab ↦
    Set.disjoint_left.mp hs ⟨a, rfl⟩ ⟨b, hab.symm⟩⟩

@[simp]
lemma hooverSumEmb_inl {k : ℕ} (s : Fin k ↪ ℕ)
    (hs : Disjoint (Set.range hooverHiddenEmb) (Set.range s)) (a : ℕ) :
    hooverSumEmb s hs (Sum.inl a) = hooverHiddenEmb a := rfl

@[simp]
lemma hooverSumEmb_inr {k : ℕ} (s : Fin k ↪ ℕ)
    (hs : Disjoint (Set.range hooverHiddenEmb) (Set.range s)) (j : Fin k) :
    hooverSumEmb s hs (Sum.inr j) = s j := rfl

/-- Embedding of $\mathrm{Fin}\,k$ into visible indices $\mathbb{N}$ via `hooverVisibleEmb`
and the order embedding of $S$. -/
def hooverVisibleSetEmb (S : Finset ℕ) {k : ℕ} (hS : S.card = k) : Fin k ↪ ℕ :=
  (S.orderEmbOfFin hS).toEmbedding.trans hooverVisibleEmb

@[simp]
lemma hooverVisibleSetEmb_apply (S : Finset ℕ) {k : ℕ} (hS : S.card = k) (j : Fin k) :
    hooverVisibleSetEmb S hS j = hooverVisibleEmb (S.orderEmbOfFin hS j) := rfl

lemma disjoint_range_hooverHidden_visibleSet (S : Finset ℕ) {k : ℕ} (hS : S.card = k) :
    Disjoint (Set.range hooverHiddenEmb) (Set.range (hooverVisibleSetEmb S hS)) := by
  refine disjoint_range_hooverHidden_visible.mono_right ?_
  rintro _ ⟨j, rfl⟩
  exact ⟨S.orderEmbOfFin hS j, rfl⟩

/-- Read off a standardized layer along an arbitrary embedding `s : Fin k ↪ ℕ` disjoint from
hidden vertices. -/
def tupleArrayLayerWith {k : ℕ} {α : Type*} (s : Fin k ↪ ℕ)
    (hs : Disjoint (Set.range hooverHiddenEmb) (Set.range s)) (x : TupleArrayIdx → α) :
    StdHooverZ k α :=
  fun ι ↦ x ⟨ι.len, ι.emb.trans (hooverSumEmb s hs)⟩

lemma measurable_tupleArrayLayerWith {k : ℕ} {α : Type*} [MeasurableSpace α]
    (s : Fin k ↪ ℕ) (hs : Disjoint (Set.range hooverHiddenEmb) (Set.range s)) :
    Measurable (tupleArrayLayerWith (α := α) s hs) :=
  Measurable.of_eval fun _ ↦ measurable_pi_apply _

/-- Standardized layer of tuples in `x` whose indices lie in hidden indices together with the
visible image of $S$, hitting every element of $S$. -/
def tupleArrayLayer {α : Type*} (S : Finset ℕ) {k : ℕ} (hS : S.card = k)
    (x : TupleArrayIdx → α) : StdHooverZ k α :=
  tupleArrayLayerWith (hooverVisibleSetEmb S hS)
    (disjoint_range_hooverHidden_visibleSet S hS) x

/-- Measurability of `tupleArrayLayer`. -/
lemma measurable_tupleArrayLayer {α : Type*} [MeasurableSpace α] (S : Finset ℕ) {k : ℕ}
    (hS : S.card = k) :
    Measurable (tupleArrayLayer (α := α) S hS) :=
  measurable_tupleArrayLayerWith _ _

/-- Reservoir sequence of 1-vertex layers along `hooverReservoirEmb`. -/
def tupleArrayReservoir {α : Type*} (x : TupleArrayIdx → α) (a : ℕ) : StdHooverZ 1 α :=
  tupleArrayLayerWith
    ⟨fun _ : Fin 1 ↦ hooverReservoirEmb a, fun _ _ _ ↦ Subsingleton.elim _ _⟩
    (disjoint_range_hooverHidden_reservoir.mono_right (by rintro _ ⟨_, rfl⟩; exact ⟨a, rfl⟩)) x

/-- Measurability of `tupleArrayReservoir`. -/
lemma measurable_tupleArrayReservoir {α : Type*} [MeasurableSpace α] :
    Measurable (tupleArrayReservoir (α := α)) :=
  Measurable.of_eval fun _ ↦ measurable_tupleArrayLayerWith _ _

/-- Standardized level-$k$ context of a set $S$ with $|S| = k$, read from a tuple array `x`. -/
def tupleArrayCtx {α : Type*} (S : Finset ℕ) {k : ℕ} (hS : S.card = k)
    (x : TupleArrayIdx → α) : StdHooverCtx k α :=
  (tupleArrayLayer ∅ rfl x, tupleArrayReservoir x,
    fun T ↦ tupleArrayLayer (T.1.map (S.orderEmbOfFin hS).toEmbedding)
      (by simp) x)

/-- Measurability of `tupleArrayCtx`. -/
lemma measurable_tupleArrayCtx {α : Type*} [MeasurableSpace α] (S : Finset ℕ) {k : ℕ}
    (hS : S.card = k) :
    Measurable (tupleArrayCtx (α := α) S hS) :=
  (measurable_tupleArrayLayer ∅ rfl).prodMk (measurable_tupleArrayReservoir.prodMk
    (Measurable.of_eval fun _ ↦ measurable_tupleArrayLayer _ _))

/-- Joint observation of the hidden layer, reservoir, and all visible set layers of cardinality
$\le k$. -/
def tupleArrayObsLe {α : Type*} (k : ℕ) (x : TupleArrayIdx → α) :
    StdHooverZ 0 α × (ℕ → StdHooverZ 1 α) ×
      (∀ T : {T : Finset ℕ // T.card ≤ k}, StdHooverZ T.1.card α) :=
  (tupleArrayLayer ∅ rfl x, tupleArrayReservoir x, fun T ↦ tupleArrayLayer T.1 rfl x)

/-- Measurability of `tupleArrayObsLe`. -/
lemma measurable_tupleArrayObsLe {α : Type*} [MeasurableSpace α] (k : ℕ) :
    Measurable (tupleArrayObsLe (α := α) k) :=
  (measurable_tupleArrayLayer ∅ rfl).prodMk (measurable_tupleArrayReservoir.prodMk
    (Measurable.of_eval fun T ↦ measurable_tupleArrayLayer T.1 rfl))

/-- Extract the level-$(k + 1)$ context of $S$ from the lower-order observation `obs`. -/
def hooverCtxOfObsLe {k : ℕ} {α : Type*} (S : Finset ℕ) (hS : S.card = k + 1)
    (obs : StdHooverZ 0 α × (ℕ → StdHooverZ 1 α) ×
      (∀ T : {T : Finset ℕ // T.card ≤ k}, StdHooverZ T.1.card α)) :
    StdHooverCtx (k + 1) α :=
  (obs.1, obs.2.1, fun T ↦
    let T' := T.1.map (S.orderEmbOfFin hS).toEmbedding
    have hT' : T'.card ≤ k := by rw [Finset.card_map]; exact Nat.lt_succ_iff.mp T.2
    (obs.2.2 ⟨T', hT'⟩).congr (Finset.card_map _))

/-- Measurability of `hooverCtxOfObsLe`. -/
lemma measurable_hooverCtxOfObsLe {k : ℕ} {α : Type*} [MeasurableSpace α] (S : Finset ℕ)
    (hS : S.card = k + 1) :
    Measurable (hooverCtxOfObsLe (α := α) S hS) :=
  measurable_fst.prodMk ((measurable_fst.comp measurable_snd).prodMk
    (Measurable.of_eval fun _ ↦
      (measurable_congr_stdHooverZ _).comp
        ((measurable_pi_apply _).comp (measurable_snd.comp measurable_snd))))

/-- Transporting `tupleArrayLayer` along $m = n$ coincides with `StdHooverZ.congr`. -/
lemma tupleArrayLayer_eq_congr {α : Type*} (S : Finset ℕ) {m n : ℕ} (hS : S.card = m)
    (hm : m = n) (x : TupleArrayIdx → α) :
    tupleArrayLayer S (hS.trans hm) x = (tupleArrayLayer S hS x).congr hm := by
  subst hm
  simp

/-- `hooverCtxOfObsLe` applied to `tupleArrayObsLe` recovers `tupleArrayCtx`. -/
@[simp]
lemma hooverCtxOfObsLe_tupleArrayObsLe {k : ℕ} {α : Type*} (S : Finset ℕ) (hS : S.card = k + 1)
    (x : TupleArrayIdx → α) :
    hooverCtxOfObsLe S hS (tupleArrayObsLe k x) = tupleArrayCtx S hS x := by
  refine Prod.ext rfl (Prod.ext rfl (funext fun T ↦ ?_))
  dsimp [hooverCtxOfObsLe, tupleArrayObsLe, tupleArrayCtx]
  exact (tupleArrayLayer_eq_congr (T.1.map (S.orderEmbOfFin hS).toEmbedding) rfl
    (Finset.card_map _) x).symm

/-- Permutation relating an arbitrary injective tuple $\tau : \mathrm{Fin}\,k \hookrightarrow
\mathbb{N}$ to the order embedding of its image set. -/
def hooverPermOfEmb {k : ℕ} (τ : Fin k ↪ ℕ) : Equiv.Perm (Fin k) :=
  let S := Finset.univ.image τ
  let hS : S.card = k := (Finset.card_image_of_injective _ τ.injective).trans (Finset.card_fin k)
  let e₁ : Fin k ≃ S := Equiv.ofBijective
    (fun j ↦ ⟨τ j, Finset.mem_image_of_mem _ (Finset.mem_univ j)⟩)
    ⟨fun _ _ h ↦ τ.injective (congrArg Subtype.val h), fun ⟨y, hy⟩ ↦ by
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hy
      exact ⟨j, rfl⟩⟩
  let e₂ : Fin k ≃o S := S.orderIsoOfFin hS
  e₁.trans e₂.toEquiv.symm

@[simp]
lemma orderEmbOfFin_hooverPermOfEmb {k : ℕ} (τ : Fin k ↪ ℕ) (j : Fin k) :
    let hS : (Finset.univ.image τ).card = k :=
      (Finset.card_image_of_injective _ τ.injective).trans (Finset.card_fin k)
    ((Finset.univ.image τ).orderEmbOfFin hS) (hooverPermOfEmb τ j) = τ j := by
  dsimp [hooverPermOfEmb]
  set S := Finset.univ.image τ
  have hS : S.card = k := (Finset.card_image_of_injective _ τ.injective).trans (Finset.card_fin k)
  have h2 := (S.orderIsoOfFin hS).apply_symm_apply
    ⟨τ j, Finset.mem_image_of_mem _ (Finset.mem_univ j)⟩
  exact congrArg Subtype.val h2

/-- Reading a visible tuple `⟨k, τ.trans hooverVisibleEmb⟩` off `tupleArrayLayer` of the image
set `Finset.univ.image τ`. -/
lemma tupleArrayLayer_eval_idIdx {k : ℕ} {α : Type*} (τ : Fin k ↪ ℕ) (x : TupleArrayIdx → α) :
    let hS : (Finset.univ.image τ).card = k :=
      (Finset.card_image_of_injective _ τ.injective).trans (Finset.card_fin k)
    tupleArrayLayer (Finset.univ.image τ) hS x
        ((StdHooverIdx.idIdx k).perm (hooverPermOfEmb τ)) =
      x ⟨k, τ.trans hooverVisibleEmb⟩ := by
  dsimp only [tupleArrayLayer, tupleArrayLayerWith]
  congr 1
  refine Sigma.ext rfl (heq_of_eq (DFunLike.ext _ _ fun (j : Fin k) ↦ ?_))
  change hooverVisibleSetEmb (Finset.univ.image τ) _ (hooverPermOfEmb τ j) =
    hooverVisibleEmb (τ j)
  rw [hooverVisibleSetEmb_apply, orderEmbOfFin_hooverPermOfEmb]

private lemma tupleArrayLayerWith_compPerm {k : ℕ} {α : Type*} {s₁ s₂ : Fin k ↪ ℕ}
    (hs₁ : Disjoint (Set.range hooverHiddenEmb) (Set.range s₁))
    (hs₂ : Disjoint (Set.range hooverHiddenEmb) (Set.range s₂))
    {π : Equiv.Perm ℕ} (hπ_e : ∀ a, π (hooverHiddenEmb a) = hooverHiddenEmb a)
    (hπ_s : ∀ j, π (s₁ j) = s₂ j) (x : TupleArrayIdx → α) :
    tupleArrayLayerWith s₁ hs₁ (fun ι ↦ x (ι.compPerm π)) = tupleArrayLayerWith s₂ hs₂ x := by
  ext ι
  dsimp only [tupleArrayLayerWith]
  congr 1
  refine Sigma.ext rfl (heq_of_eq (DFunLike.ext _ _ fun a ↦ ?_))
  change π ((hooverSumEmb s₁ hs₁) (ι.emb a)) = (hooverSumEmb s₂ hs₂) (ι.emb a)
  rcases ι.emb a with n | j
  · exact hπ_e n
  · exact hπ_s j

private lemma tupleArrayLayerWith_comp_perm {k : ℕ} {α : Type*} (s : Fin k ↪ ℕ)
    (hs : Disjoint (Set.range hooverHiddenEmb) (Set.range s))
    (σ : Equiv.Perm (Fin k)) (x : TupleArrayIdx → α) :
    tupleArrayLayerWith (σ.toEmbedding.trans s)
        (hs.mono_right (by rintro _ ⟨j, rfl⟩; exact ⟨σ j, rfl⟩)) x =
      (tupleArrayLayerWith s hs x).pull σ := by
  ext ι
  dsimp only [tupleArrayLayerWith, StdHooverZ.pull]
  congr 1
  refine Sigma.ext rfl (heq_of_eq (DFunLike.ext _ _ fun a ↦ ?_))
  change Sum.elim hooverHiddenEmb (σ.toEmbedding.trans s) (ι.emb a) =
    Sum.elim hooverHiddenEmb s ((ι.perm σ).emb a)
  rw [StdHooverIdx.perm_emb_apply]
  rcases ι.emb a with n | j <;> rfl

private lemma tupleArrayCtx_compPerm_of_fixed {k : ℕ} {α : Type*} {S₁ S₂ : Finset ℕ}
    (h₁ : S₁.card = k) (h₂ : S₂.card = k) {π : Equiv.Perm ℕ}
    (hπ_e : ∀ a, π (hooverHiddenEmb a) = hooverHiddenEmb a)
    (hπ_d : ∀ a, π (hooverReservoirEmb a) = hooverReservoirEmb a)
    (hπ_s : ∀ j, π (hooverVisibleSetEmb S₁ h₁ j) = hooverVisibleSetEmb S₂ h₂ j)
    (x : TupleArrayIdx → α) :
    tupleArrayCtx S₁ h₁ (fun ι ↦ x (ι.compPerm π)) = tupleArrayCtx S₂ h₂ x := by
  refine Prod.ext ?_ (Prod.ext ?_ (funext fun T ↦ ?_))
  · exact tupleArrayLayerWith_compPerm _ _ hπ_e (fun j ↦ Fin.elim0 j) x
  · ext a ι
    exact congrFun (tupleArrayLayerWith_compPerm _ _ hπ_e (fun _ ↦ hπ_d a) x) ι
  · refine tupleArrayLayerWith_compPerm _ _ hπ_e (fun a ↦ ?_) x
    simp only [hooverVisibleSetEmb_apply]
    rw [orderEmbOfFin_map_apply (S₁.orderEmbOfFin h₁) T.1 rfl,
      orderEmbOfFin_map_apply (S₂.orderEmbOfFin h₂) T.1 rfl]
    exact hπ_s (T.1.orderEmbOfFin rfl a)

private lemma tupleArrayCtx_compPerm_of_perm {k : ℕ} {α : Type*} {S : Finset ℕ} (hS : S.card = k)
    (σ : Equiv.Perm (Fin k)) {π : Equiv.Perm ℕ}
    (hπ_e : ∀ a, π (hooverHiddenEmb a) = hooverHiddenEmb a)
    (hπ_d : ∀ a, π (hooverReservoirEmb a) = hooverReservoirEmb a)
    (hπ_s : ∀ j, π (hooverVisibleSetEmb S hS j) = hooverVisibleSetEmb S hS (σ j))
    (x : TupleArrayIdx → α) :
    tupleArrayCtx S hS (fun ι ↦ x (ι.compPerm π)) = (tupleArrayCtx S hS x).pull σ := by
  refine Prod.ext ?_ (Prod.ext ?_ (funext fun T ↦ ?_))
  · exact tupleArrayLayerWith_compPerm _ _ hπ_e (fun j ↦ Fin.elim0 j) x
  · ext a ι
    exact congrFun (tupleArrayLayerWith_compPerm _ _ hπ_e (fun _ ↦ hπ_d a) x) ι
  · rw [StdHooverCtx.pull_snd_snd_apply]
    ext ι
    simp only [StdHooverZ.pull_apply, StdHooverZ.congr_apply]
    dsimp only [tupleArrayCtx, tupleArrayLayer, tupleArrayLayerWith]
    congr 1
    refine Sigma.ext rfl (heq_of_eq (DFunLike.ext _ _ fun (a : Fin ι.len) ↦ ?_))
    change π (Sum.elim hooverHiddenEmb
        (hooverVisibleSetEmb (T.1.map (S.orderEmbOfFin hS).toEmbedding) (by simp)) (ι.emb a)) =
      Sum.elim hooverHiddenEmb
        (hooverVisibleSetEmb ((T.1.map σ.toEmbedding).map (S.orderEmbOfFin hS).toEmbedding)
          (by simp))
        (Sum.map id (Fin.castOrderIso (Finset.card_map σ.toEmbedding).symm)
          (Sum.map id (hooverSubPerm σ T.1) (ι.emb a)))
    rcases ι.emb a with n | j
    · exact hπ_e n
    · simp only [Sum.map_inr, Sum.elim_inr, hooverVisibleSetEmb_apply]
      rw [orderEmbOfFin_map_apply (S.orderEmbOfFin hS) T.1 rfl,
        orderEmbOfFin_map_apply (S.orderEmbOfFin hS) (T.1.map σ.toEmbedding) rfl,
        orderEmbOfFin_castOrderIso _ _ (Finset.card_map _), orderEmbOfFin_hooverSubPerm]
      exact hπ_s (T.1.orderEmbOfFin rfl j)

private lemma exists_finitary_perm_fixed_hidden_reservoir {k : ℕ} (f₁ f₂ : Fin k ↪ ℕ)
    (hf₁ : Set.range f₁ ⊆ Set.range hooverVisibleEmb)
    (hf₂ : Set.range f₂ ⊆ Set.range hooverVisibleEmb) :
    ∃ π ∈ Equiv.Perm.finitary ℕ,
      (∀ a, π (hooverHiddenEmb a) = hooverHiddenEmb a) ∧
      (∀ a, π (hooverReservoirEmb a) = hooverReservoirEmb a) ∧
      (∀ j, π (f₁ j) = f₂ j) := by
  obtain ⟨π, hsupp, hval⟩ := Equiv.Perm.exists_compl_fixedBy_subset_apply_eq f₁ f₂
  have hfin : π ∈ Equiv.Perm.finitary ℕ :=
    Equiv.Perm.mem_finitary.mpr (((Set.finite_range f₁).union (Set.finite_range f₂)).subset hsupp)
  have h_not_vis : ∀ n, n ∉ Set.range hooverVisibleEmb → π n = n := fun n hn ↦ by
    by_contra hne
    have hmem : n ∈ (MulAction.fixedBy ℕ π)ᶜ := by
      simpa [MulAction.mem_fixedBy, Equiv.Perm.smul_def] using hne
    rcases hsupp hmem with h1 | h2
    · exact hn (hf₁ h1)
    · exact hn (hf₂ h2)
  exact ⟨π, hfin,
    fun a ↦ h_not_vis _ fun ⟨b, hb⟩ ↦ hooverHidden_ne_visible a b hb.symm,
    fun a ↦ h_not_vis _ fun ⟨b, hb⟩ ↦ hooverReservoir_ne_visible a b hb.symm, hval⟩

private lemma map_comp_perm_eq_of_eq {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {ρ : Measure (TupleArrayIdx → α)} {π : Equiv.Perm ℕ}
    (hπ : ρ.map (fun x ι ↦ x (ι.compPerm π)) = ρ)
    {f g : (TupleArrayIdx → α) → β} (hf : Measurable f)
    (hfg : g = f ∘ fun x ι ↦ x (ι.compPerm π)) :
    ρ.map g = ρ.map f := by
  rw [hfg, ← Measure.map_map hf
    (Measurable.of_eval fun (ι : TupleArrayIdx) ↦ measurable_pi_apply (ι.compPerm π)), hπ]

/-- For an exchangeable tuple array, the joint law of `(tupleArrayCtx S hS, tupleArrayLayer S hS)`
depends only on the cardinality `k` of `S`. -/
theorem map_tupleArrayCtx_layer_eq_of_card_eq {α : Type*} [MeasurableSpace α]
    {ρ : Measure (TupleArrayIdx → α)} (hρ : IsExchangeableTupleArray id ρ) {k : ℕ}
    {S₁ S₂ : Finset ℕ} (h₁ : S₁.card = k) (h₂ : S₂.card = k) :
    ρ.map (fun x ↦ (tupleArrayCtx S₁ h₁ x, tupleArrayLayer S₁ h₁ x)) =
      ρ.map (fun x ↦ (tupleArrayCtx S₂ h₂ x, tupleArrayLayer S₂ h₂ x)) := by
  obtain ⟨π, hπ_fin, hπ_e, hπ_d, hπ_s⟩ := exists_finitary_perm_fixed_hidden_reservoir
    (hooverVisibleSetEmb S₁ h₁) (hooverVisibleSetEmb S₂ h₂)
    (by rintro _ ⟨j, rfl⟩; exact ⟨_, rfl⟩) (by rintro _ ⟨j, rfl⟩; exact ⟨_, rfl⟩)
  refine (map_comp_perm_eq_of_eq (by simpa only [id_eq, Measure.map_id] using hρ π hπ_fin)
    ((measurable_tupleArrayCtx S₁ h₁).prodMk (measurable_tupleArrayLayer S₁ h₁)) ?_).symm
  funext x
  exact Prod.ext (tupleArrayCtx_compPerm_of_fixed h₁ h₂ hπ_e hπ_d hπ_s x).symm
    (tupleArrayLayerWith_compPerm _ _ hπ_e hπ_s x).symm

/-- For an exchangeable tuple array, the joint law of `(tupleArrayCtx S hS, tupleArrayLayer S hS)`
is invariant under every permutation $\sigma \in \mathrm{Perm}(\mathrm{Fin}\,k)$. -/
theorem map_tupleArrayCtx_layer_pull_eq {α : Type*} [MeasurableSpace α]
    {ρ : Measure (TupleArrayIdx → α)} (hρ : IsExchangeableTupleArray id ρ) {k : ℕ}
    (S : Finset ℕ) (hS : S.card = k) (σ : Equiv.Perm (Fin k)) :
    ρ.map (fun x ↦ ((tupleArrayCtx S hS x).pull σ, (tupleArrayLayer S hS x).pull σ)) =
      ρ.map (fun x ↦ (tupleArrayCtx S hS x, tupleArrayLayer S hS x)) := by
  obtain ⟨π, hπ_fin, hπ_e, hπ_d, hπ_s⟩ := exists_finitary_perm_fixed_hidden_reservoir
    (hooverVisibleSetEmb S hS) (σ.toEmbedding.trans (hooverVisibleSetEmb S hS))
    (by rintro _ ⟨j, rfl⟩; exact ⟨_, rfl⟩) (by rintro _ ⟨j, rfl⟩; exact ⟨_, rfl⟩)
  refine map_comp_perm_eq_of_eq (by simpa only [id_eq, Measure.map_id] using hρ π hπ_fin)
    ((measurable_tupleArrayCtx S hS).prodMk (measurable_tupleArrayLayer S hS)) ?_
  funext x
  refine Prod.ext (tupleArrayCtx_compPerm_of_perm hS σ hπ_e hπ_d hπ_s x).symm ?_
  dsimp only [tupleArrayLayer]
  rw [← tupleArrayLayerWith_comp_perm (hooverVisibleSetEmb S hS) _ σ x]
  exact (tupleArrayLayerWith_compPerm _ _ hπ_e hπ_s x).symm

end LayerExtraction

/-! ### Level-0 and level-1 coding -/

section BaseCoding

/-- **Level-0 coding**: on a probability law over tuple arrays, the hidden layer and reservoir are
realized measurably from a single uniform variable on `[0, 1]`. -/
theorem exists_levelZero_hoover_coding {α : Type*} [MeasurableSpace α] [StandardBorelSpace α]
    (ρ : Measure (TupleArrayIdx → α)) [IsProbabilityMeasure ρ] :
    ∃ φ₀ : unitInterval → StdHooverZ 0 α × (ℕ → StdHooverZ 1 α), Measurable φ₀ ∧
      (volume : Measure unitInterval).map φ₀ =
        ρ.map (fun x ↦ (tupleArrayLayer ∅ rfl x, tupleArrayReservoir x)) := by
  let B : ProbabilityMeasure (StdHooverZ 0 α × (ℕ → StdHooverZ 1 α)) :=
    ⟨ρ.map (fun x ↦ (tupleArrayLayer ∅ rfl x, tupleArrayReservoir x)), inferInstance⟩
  have hne : Nonempty (StdHooverZ 0 α × (ℕ → StdHooverZ 1 α)) :=
    nonempty_of_isProbabilityMeasure B
  exact ⟨TauCeti.Probability.unitIntervalCoding _ B,
    TauCeti.Probability.measurable_unitIntervalCoding B,
    TauCeti.Probability.map_volume_unitIntervalCoding B⟩

/-- **Level-1 coding**: for an exchangeable finite law on tuple arrays, the visible singleton
layers are generated from the hidden layer, reservoir, and i.i.d. uniform variables via de
Finetti's coding theorem. -/
theorem exists_levelOne_hoover_coding {α : Type*} [MeasurableSpace α] [StandardBorelSpace α]
    {ρ : Measure (TupleArrayIdx → α)} [IsFiniteMeasure ρ]
    (hρ : IsExchangeableTupleArray id ρ) :
    ∃ v : (StdHooverZ 0 α × (ℕ → StdHooverZ 1 α)) → unitInterval → StdHooverZ 1 α,
      Measurable (Function.uncurry v) ∧
      ρ.map (fun x ↦ ((tupleArrayLayer ∅ rfl x, tupleArrayReservoir x),
          fun b : ℕ ↦ tupleArrayLayer {b} (Finset.card_singleton b) x)) =
        ((ρ.map (fun x ↦ (tupleArrayLayer ∅ rfl x, tupleArrayReservoir x))).prod
            (Measure.infinitePi fun _ : ℕ ↦ (volume : Measure unitInterval))).map
          (fun p ↦ (p.1, fun b ↦ v p.1 (p.2 b))) := by
  let w : ℕ ↪ ℕ :=
    ⟨Sum.elim hooverReservoirEmb hooverVisibleEmb ∘ Equiv.natSumNatEquivNat.symm,
      (hooverReservoirEmb.injective.sumElim hooverVisibleEmb.injective
        hooverReservoir_ne_visible).comp Equiv.natSumNatEquivNat.symm.injective⟩
  have hew : Disjoint (Set.range hooverHiddenEmb) (Set.range w) := by
    rw [Set.disjoint_right]; rintro _ ⟨k, rfl⟩
    rcases h : Equiv.natSumNatEquivNat.symm k with a | a
    · exact fun ⟨b, hb⟩ ↦ hooverHidden_ne_reservoir b a (by simpa [w, h] using hb)
    · exact fun ⟨b, hb⟩ ↦ hooverHidden_ne_visible b a (by simpa [w, h] using hb)
  let Z : (TupleArrayIdx → α) → StdHooverZ 0 α := tupleArrayLayer ∅ rfl
  let Y : ℕ → (TupleArrayIdx → α) → StdHooverZ 1 α := fun n x ↦
    tupleArrayLayerWith ⟨fun _ : Fin 1 ↦ w n, fun _ _ _ ↦ Subsingleton.elim _ _⟩
      (hew.mono_right (by rintro _ ⟨_, rfl⟩; exact ⟨n, rfl⟩)) x
  have hZ : Measurable Z := measurable_tupleArrayLayer ∅ rfl
  have hY : ∀ n, Measurable (Y n) := fun _ ↦ measurable_tupleArrayLayerWith _ _
  have h_exch : TauCeti.Probability.Exchangeable ρ fun n x ↦ (Z x, Y n x) := by
    refine TauCeti.Probability.FullyExchangeable.exchangeable (fun π ↦ ?_)
      fun n ↦ (hZ.prodMk (hY n)).aemeasurable
    obtain ⟨τ, hτe, hτw⟩ := TauCeti.exists_perm_apply_eq_of_disjoint_range
      hooverHiddenEmb.injective w.injective hew 1 π
    refine map_comp_perm_eq_of_eq
      (by simpa only [id_eq, Measure.map_id] using hρ.map_comp_perm measurable_id.aemeasurable τ)
      (Measurable.of_eval fun n ↦ hZ.prodMk (hY n)) ?_
    funext x n
    exact Prod.ext
      (tupleArrayLayerWith_compPerm _ _ (fun a ↦ by simpa using hτe a)
        (fun j ↦ Fin.elim0 j) x).symm
      (tupleArrayLayerWith_compPerm _ _ (fun a ↦ by simpa using hτe a)
        (fun _ ↦ hτw n) x).symm
  let e_res : ℕ → ℕ := Equiv.natSumNatEquivNat ∘ Sum.inl
  let g_vis : ℕ → ℕ := Equiv.natSumNatEquivNat ∘ Sum.inr
  have heg : Disjoint (Set.range e_res) (Set.range g_vis) :=
    Set.disjoint_left.mpr fun _ ⟨a, ha⟩ ⟨b, hb⟩ ↦
      Sum.inl_ne_inr (Equiv.natSumNatEquivNat.injective (ha.trans hb.symm))
  obtain ⟨v, hv, hcode⟩ :=
    TauCeti.Probability.Exchangeable.exists_map_comp_eq_map_coding_of_prodMk h_exch
      hZ.aemeasurable (fun n ↦ (hY n).aemeasurable)
      (Equiv.natSumNatEquivNat.injective.comp Sum.inl_injective)
      (Equiv.natSumNatEquivNat.injective.comp Sum.inr_injective) heg
  have hY_res : ∀ x a, Y (e_res a) x = tupleArrayReservoir x a := fun x a ↦ by
    ext ι; dsimp [Y, e_res, w, tupleArrayReservoir, tupleArrayLayerWith]; congr 1
    refine Sigma.ext rfl (heq_of_eq (DFunLike.ext _ _ fun j ↦ ?_))
    change Sum.elim hooverHiddenEmb _ (ι.emb j) = Sum.elim hooverHiddenEmb _ (ι.emb j)
    rcases ι.emb j with n | j'
    · rfl
    · simp; rfl
  have hY_vis : ∀ x b,
      Y (g_vis b) x = tupleArrayLayer {b} (Finset.card_singleton b) x := fun x b ↦ by
    ext ι; dsimp [Y, g_vis, w, tupleArrayLayer, tupleArrayLayerWith]; congr 1
    refine Sigma.ext rfl (heq_of_eq (DFunLike.ext _ _ fun j ↦ ?_))
    change Sum.elim hooverHiddenEmb _ (ι.emb j) = Sum.elim hooverHiddenEmb _ (ι.emb j)
    rcases ι.emb j with n | j'
    · rfl
    · simp [Fin.eq_zero j']
  have h1 : (fun ω ↦ ((Z ω, fun a ↦ Y (e_res a) ω), fun b ↦ Y (g_vis b) ω)) =
      fun x ↦ ((tupleArrayLayer (k := 0) ∅ rfl x, tupleArrayReservoir x),
        fun b ↦ tupleArrayLayer {b} (Finset.card_singleton b) x) := by
    funext x
    exact Prod.ext (Prod.ext rfl (funext fun a ↦ hY_res x a)) (funext fun b ↦ hY_vis x b)
  have h2 : (fun ω ↦ (Z ω, fun a ↦ Y (e_res a) ω)) =
      fun x ↦ (tupleArrayLayer (k := 0) ∅ rfl x, tupleArrayReservoir x) := by
    funext x; exact Prod.ext rfl (funext fun a ↦ hY_res x a)
  rw [h1, h2] at hcode
  exact ⟨v, hv, hcode⟩

end BaseCoding

/-! ### Level-`k` reindexing conditional independence -/

section LevelKConditionalIndependence

private def hooverLayerIdxSet (V : Set ℕ) : Set TupleArrayIdx :=
  {ι | Set.range ι.2 ⊆ Set.range hooverHiddenEmb ∪ V ∧ V ⊆ Set.range ι.2}

private abbrev hooverIdxSet (S : Finset ℕ) : Set TupleArrayIdx :=
  hooverLayerIdxSet (hooverVisibleEmb '' S)

private abbrev hooverResIdxSet (a : ℕ) : Set TupleArrayIdx :=
  hooverLayerIdxSet {hooverReservoirEmb a}

private def hooverResSingleEmb (a : ℕ) : Fin 1 ↪ ℕ :=
  ⟨fun _ ↦ hooverReservoirEmb a, fun _ _ _ ↦ Subsingleton.elim _ _⟩

private lemma disjoint_range_hooverHidden_resSingle (a : ℕ) :
    Disjoint (Set.range hooverHiddenEmb) (Set.range (hooverResSingleEmb a)) :=
  disjoint_range_hooverHidden_reservoir.mono_right (by rintro _ ⟨_, rfl⟩; exact ⟨a, rfl⟩)

private lemma range_hooverVisibleSetEmb (S : Finset ℕ) {k : ℕ} (hS : S.card = k) :
    Set.range (hooverVisibleSetEmb S hS) = hooverVisibleEmb '' S := by
  ext y; simp only [Set.mem_range, hooverVisibleSetEmb_apply, Set.mem_image, Finset.mem_coe]
  refine ⟨fun ⟨j, hj⟩ ↦ ⟨S.orderEmbOfFin hS j, S.orderEmbOfFin_mem hS j, hj⟩, ?_⟩
  rintro ⟨x, hx, rfl⟩
  have hx' : x ∈ Set.range (S.orderEmbOfFin hS) := by rwa [S.range_orderEmbOfFin hS]
  obtain ⟨j, rfl⟩ := hx'; exact ⟨j, rfl⟩

private lemma range_hooverResSingleEmb (a : ℕ) :
    Set.range (hooverResSingleEmb a) = {hooverReservoirEmb a} := by
  ext y; simp [hooverResSingleEmb]

private lemma mem_hooverLayerIdxSet {k : ℕ} (s : Fin k ↪ ℕ)
    (hs : Disjoint (Set.range hooverHiddenEmb) (Set.range s)) (ι : StdHooverIdx k) :
    (⟨ι.len, ι.emb.trans (hooverSumEmb s hs)⟩ : TupleArrayIdx) ∈
      hooverLayerIdxSet (Set.range s) := by
  refine ⟨?_, fun _ ⟨j, hj⟩ ↦ by obtain ⟨a, ha⟩ := ι.surj_inr j; exact ⟨a, by simp [ha, ← hj]⟩⟩
  rintro _ ⟨a, rfl⟩
  change hooverSumEmb s hs (ι.emb a) ∈ _
  rcases ι.emb a with n | j
  · exact Or.inl ⟨n, rfl⟩
  · exact Or.inr ⟨j, rfl⟩

private lemma hooverLayerIdxSet_to_stdHooverIdx {k : ℕ} (s : Fin k ↪ ℕ)
    (hs : Disjoint (Set.range hooverHiddenEmb) (Set.range s))
    (ι : TupleArrayIdx) (hι : ι ∈ hooverLayerIdxSet (Set.range s)) :
    ∃ ι' : StdHooverIdx k, ⟨ι'.len, ι'.emb.trans (hooverSumEmb s hs)⟩ = ι := by
  classical
  let f : Fin ι.1 → ℕ ⊕ Fin k := fun a ↦
    if hn : ∃ n : ℕ, hooverHiddenEmb n = ι.2 a then Sum.inl hn.choose
    else if hj : ∃ j : Fin k, s j = ι.2 a then Sum.inr hj.choose
    else Sum.inl 0
  have hf_eq : ∀ a : Fin ι.1, hooverSumEmb s hs (f a) = ι.2 a := fun a ↦ by
    dsimp only [f]; split_ifs with hn hj
    · exact hn.choose_spec
    · exact hj.choose_spec
    · rcases hι.1 ⟨a, rfl⟩ with h1 | h2 <;> [exact absurd h1 hn; exact absurd h2 hj]
  let emb : Fin ι.1 ↪ ℕ ⊕ Fin k :=
    ⟨f, fun a₁ a₂ h ↦ ι.2.injective (by rw [← hf_eq a₁, ← hf_eq a₂, h])⟩
  have hsurj : ∀ j : Fin k, Sum.inr j ∈ Set.range emb := fun j ↦ by
    obtain ⟨a, ha⟩ := hι.2 ⟨j, rfl⟩
    refine ⟨a, (hooverSumEmb s hs).injective ?_⟩
    change hooverSumEmb s hs (f a) = s j; rw [hf_eq a, ha]
  exact ⟨⟨ι.1, emb, hsurj⟩, Sigma.ext rfl (heq_of_eq (DFunLike.ext _ _ hf_eq))⟩

private lemma comap_tupleArrayLayerWith_eq {α : Type*} [MeasurableSpace α] {k : ℕ}
    (s : Fin k ↪ ℕ) (hs : Disjoint (Set.range hooverHiddenEmb) (Set.range s)) :
    MeasurableSpace.comap (tupleArrayLayerWith (α := α) s hs) inferInstance =
      MeasurableSpace.comap ((hooverLayerIdxSet (Set.range s)).domRestrict (π := fun _ ↦ α))
        inferInstance := by
  refine le_antisymm ?_ ?_
  · let g : (↥(hooverLayerIdxSet (Set.range s)) → α) → StdHooverZ k α := fun y ι ↦
      y ⟨⟨ι.len, ι.emb.trans (hooverSumEmb s hs)⟩, mem_hooverLayerIdxSet s hs ι⟩
    exact MeasurableSpace.comap_le_comap_of_eq_comp g
      (Measurable.of_eval fun _ ↦ measurable_pi_apply _) rfl
  · let g : StdHooverZ k α → ↥(hooverLayerIdxSet (Set.range s)) → α :=
      fun z q ↦ z (hooverLayerIdxSet_to_stdHooverIdx s hs q.1 q.2).choose
    refine MeasurableSpace.comap_le_comap_of_eq_comp g
      (Measurable.of_eval fun _ ↦ measurable_pi_apply _) ?_
    ext x q; exact congrArg x (hooverLayerIdxSet_to_stdHooverIdx s hs q.1 q.2).choose_spec.symm

private lemma comap_tupleArrayLayer_eq {α : Type*} [MeasurableSpace α] (S : Finset ℕ) {k : ℕ}
    (hS : S.card = k) :
    MeasurableSpace.comap (tupleArrayLayer (α := α) S hS) inferInstance =
      MeasurableSpace.comap ((hooverIdxSet S).domRestrict (π := fun _ ↦ α)) inferInstance := by
  rw [hooverIdxSet, ← range_hooverVisibleSetEmb S hS]
  exact comap_tupleArrayLayerWith_eq (hooverVisibleSetEmb S hS)
    (disjoint_range_hooverHidden_visibleSet S hS)

private def tupleArrayUnionObs {α ι : Type*} (S_of : ι → Finset ℕ) (x : TupleArrayIdx → α) :
    StdHooverZ 0 α × (ℕ → StdHooverZ 1 α) × (∀ i : ι, StdHooverZ (S_of i).card α) :=
  (tupleArrayLayer ∅ rfl x, tupleArrayReservoir x, fun i ↦ tupleArrayLayer (S_of i) rfl x)

private def hooverUnionIdxSet {ι : Type*} (S_of : ι → Finset ℕ) : Set TupleArrayIdx :=
  hooverIdxSet ∅ ∪ (⋃ a : ℕ, hooverResIdxSet a) ∪ (⋃ i : ι, hooverIdxSet (S_of i))

private abbrev hooverObsLeIdxSet (k : ℕ) : Set TupleArrayIdx :=
  hooverUnionIdxSet (fun T : {T : Finset ℕ // T.card ≤ k} ↦ T.1)

private abbrev hooverCtxIdxSet (S : Finset ℕ) : Set TupleArrayIdx :=
  hooverUnionIdxSet (fun T : {T : Finset ℕ // T ⊂ S} ↦ T.1)

private def hooverLevelComplIdxSet (k : ℕ) (S : Finset ℕ) : Set TupleArrayIdx :=
  hooverObsLeIdxSet k ∪
    (⋃ S' : {S' : Finset ℕ // S'.card = k + 1 ∧ S' ≠ S}, hooverIdxSet S'.1)

private lemma comap_tupleArrayUnionObs_eq {α ι : Type*} [MeasurableSpace α]
    (S_of : ι → Finset ℕ) :
    MeasurableSpace.comap (tupleArrayUnionObs (α := α) S_of) inferInstance =
      MeasurableSpace.comap ((hooverUnionIdxSet S_of).domRestrict (π := fun _ ↦ α))
        inferInstance := by
  classical
  refine le_antisymm ?_ ?_
  · let g : (↥(hooverUnionIdxSet S_of) → α) →
        StdHooverZ 0 α × (ℕ → StdHooverZ 1 α) × (∀ i : ι, StdHooverZ (S_of i).card α) :=
      fun y ↦
        (fun z ↦ y ⟨_, Or.inl (Or.inl (range_hooverVisibleSetEmb ∅ rfl ▸
            mem_hooverLayerIdxSet (hooverVisibleSetEmb ∅ rfl)
              (disjoint_range_hooverHidden_visibleSet ∅ rfl) z))⟩,
         fun a z ↦ y ⟨_, Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨a, range_hooverResSingleEmb a ▸
            mem_hooverLayerIdxSet (hooverResSingleEmb a)
              (disjoint_range_hooverHidden_resSingle a) z⟩))⟩,
         fun i z ↦ y ⟨_, Or.inr (Set.mem_iUnion.mpr ⟨i, range_hooverVisibleSetEmb (S_of i) rfl ▸
            mem_hooverLayerIdxSet (hooverVisibleSetEmb (S_of i) rfl)
              (disjoint_range_hooverHidden_visibleSet (S_of i) rfl) z⟩)⟩)
    have hg : Measurable g :=
      (Measurable.of_eval fun _ ↦ measurable_pi_apply _).prodMk
        ((Measurable.of_eval fun _ ↦ Measurable.of_eval fun _ ↦ measurable_pi_apply _).prodMk
          (Measurable.of_eval fun _ ↦ Measurable.of_eval fun _ ↦ measurable_pi_apply _))
    exact MeasurableSpace.comap_le_comap_of_eq_comp g hg rfl
  · have hmem_of : ∀ q : ↥(hooverUnionIdxSet S_of), q.1 ∉ hooverIdxSet ∅ →
        ¬ (∃ a : ℕ, q.1 ∈ hooverResIdxSet a) → ∃ i : ι, q.1 ∈ hooverIdxSet (S_of i) := by
      intro q h0 ha
      rcases q.2 with (h0' | ha') | hi
      · exact False.elim (h0 h0')
      · exact False.elim (ha (Set.mem_iUnion.mp ha'))
      · exact Set.mem_iUnion.mp hi
    let toIdx0 {q : TupleArrayIdx} (hq : q ∈ hooverIdxSet ∅) :=
      hooverLayerIdxSet_to_stdHooverIdx (hooverVisibleSetEmb ∅ rfl)
        (disjoint_range_hooverHidden_visibleSet ∅ rfl) q (range_hooverVisibleSetEmb ∅ rfl ▸ hq)
    let toIdxR {a : ℕ} {q : TupleArrayIdx} (hq : q ∈ hooverResIdxSet a) :=
      hooverLayerIdxSet_to_stdHooverIdx (hooverResSingleEmb a)
        (disjoint_range_hooverHidden_resSingle a) q (range_hooverResSingleEmb a ▸ hq)
    let toIdxI {i : ι} {q : TupleArrayIdx} (hq : q ∈ hooverIdxSet (S_of i)) :=
      hooverLayerIdxSet_to_stdHooverIdx (hooverVisibleSetEmb (S_of i) rfl)
        (disjoint_range_hooverHidden_visibleSet (S_of i) rfl) q
        (range_hooverVisibleSetEmb (S_of i) rfl ▸ hq)
    let pick : (q : ↥(hooverUnionIdxSet S_of)) →
        StdHooverZ 0 α × (ℕ → StdHooverZ 1 α) × (∀ i : ι, StdHooverZ (S_of i).card α) → α :=
      fun q obs ↦
        if h0 : q.1 ∈ hooverIdxSet ∅ then obs.1 (toIdx0 h0).choose
        else if ha : ∃ a : ℕ, q.1 ∈ hooverResIdxSet a then
          obs.2.1 ha.choose (toIdxR ha.choose_spec).choose
        else
          let hi := hmem_of q h0 ha
          obs.2.2 hi.choose (toIdxI hi.choose_spec).choose
    have hpick : Measurable (fun obs q ↦ pick q obs) := by
      refine Measurable.of_eval fun q ↦ ?_
      dsimp only [pick]; split_ifs
      · exact (measurable_pi_apply _).comp measurable_fst
      · exact (measurable_pi_apply _).comp
          ((measurable_pi_apply _).comp (measurable_fst.comp measurable_snd))
      · exact (measurable_pi_apply _).comp
          ((measurable_pi_apply _).comp (measurable_snd.comp measurable_snd))
    refine MeasurableSpace.comap_le_comap_of_eq_comp (fun obs q ↦ pick q obs) hpick ?_
    ext x q
    simp only [Function.comp_apply, Set.domRestrict_apply, pick]
    split_ifs with h0 ha
    · exact congrArg x (toIdx0 h0).choose_spec.symm
    · exact congrArg x (toIdxR ha.choose_spec).choose_spec.symm
    · exact congrArg x (toIdxI (hmem_of q h0 ha).choose_spec).choose_spec.symm

private lemma comap_tupleArrayObsLe_eq {α : Type*} [MeasurableSpace α] (k : ℕ) :
    MeasurableSpace.comap (tupleArrayObsLe (α := α) k) inferInstance =
      MeasurableSpace.comap ((hooverObsLeIdxSet k).domRestrict (π := fun _ ↦ α)) inferInstance :=
  comap_tupleArrayUnionObs_eq (fun T : {T : Finset ℕ // T.card ≤ k} ↦ T.1)

private lemma comap_tupleArrayCtx_eq {α : Type*} [MeasurableSpace α] (S : Finset ℕ) {k : ℕ}
    (hS : S.card = k) :
    MeasurableSpace.comap (tupleArrayCtx (α := α) S hS) inferInstance =
      MeasurableSpace.comap ((hooverCtxIdxSet S).domRestrict (π := fun _ ↦ α)) inferInstance := by
  classical
  let S_of : {T : Finset (Fin k) // T.card < k} → Finset ℕ :=
    fun T ↦ T.1.map (S.orderEmbOfFin hS).toEmbedding
  have hset : hooverCtxIdxSet S = hooverUnionIdxSet S_of := by
    ext ι; simp only [hooverCtxIdxSet, hooverUnionIdxSet, Set.mem_union, Set.mem_iUnion]
    refine or_congr Iff.rfl ⟨fun ⟨U, hUq⟩ ↦ ?_, fun ⟨T, hTq⟩ ↦ ?_⟩
    · let T := U.1.preimage (S.orderEmbOfFin hS) (S.orderEmbOfFin hS).injective.injOn
      have hTU : T.map (S.orderEmbOfFin hS).toEmbedding = U.1 := by
        ext y; simp only [T, Finset.mem_map, Finset.mem_preimage, RelEmbedding.coe_toEmbedding]
        refine ⟨by rintro ⟨j, hj, rfl⟩; exact hj, fun hy ↦ ?_⟩
        have hyS : y ∈ Set.range (S.orderEmbOfFin hS) := by
          rw [S.range_orderEmbOfFin hS]; exact U.2.1 hy
        obtain ⟨j, rfl⟩ := hyS; exact ⟨j, hy, rfl⟩
      have hT_card : T.card < k := by
        have := congrArg Finset.card hTU; rw [Finset.card_map] at this
        have := Finset.card_lt_card U.2; omega
      exact ⟨⟨T, hT_card⟩, by dsimp only [S_of]; rwa [hTU]⟩
    · have hsub : S_of T ⊆ S := fun _ hmem ↦ by
        obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hmem; exact S.orderEmbOfFin_mem hS j
      refine ⟨⟨S_of T, Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun heq ↦ ?_⟩⟩, hTq⟩
      have hcard := congrArg Finset.card heq; rw [Finset.card_map, hS] at hcard
      exact absurd hcard (ne_of_lt T.2)
  let φ : (StdHooverZ 0 α × (ℕ → StdHooverZ 1 α) × (∀ T, StdHooverZ (S_of T).card α)) →
      StdHooverCtx k α :=
    fun p ↦ (p.1, p.2.1, fun T ↦ (p.2.2 T).congr (Finset.card_map _))
  let ψ : StdHooverCtx k α →
      (StdHooverZ 0 α × (ℕ → StdHooverZ 1 α) × (∀ T, StdHooverZ (S_of T).card α)) :=
    fun p ↦ (p.1, p.2.1, fun T ↦ (p.2.2 T).congr (Finset.card_map _).symm)
  have hm {γ₁ γ₂ : {T : Finset (Fin k) // T.card < k} → ℕ}
      {e : ∀ T, StdHooverZ (γ₁ T) α → StdHooverZ (γ₂ T) α} (he : ∀ T, Measurable (e T)) :
      Measurable (fun p : StdHooverZ 0 α × (ℕ → StdHooverZ 1 α) × (∀ T, StdHooverZ (γ₁ T) α) ↦
        (p.1, p.2.1, fun T ↦ e T (p.2.2 T))) :=
    measurable_fst.prodMk ((measurable_fst.comp measurable_snd).prodMk
      (Measurable.of_eval fun T ↦ (he T).comp
        ((measurable_pi_apply T).comp (measurable_snd.comp measurable_snd))))
  have hcomap : MeasurableSpace.comap (tupleArrayCtx (α := α) S hS) inferInstance =
      MeasurableSpace.comap (tupleArrayUnionObs (α := α) S_of) inferInstance := by
    refine le_antisymm ?_ ?_
    · refine MeasurableSpace.comap_le_comap_of_eq_comp φ
        (hm fun _ ↦ measurable_congr_stdHooverZ _) (funext fun x ↦
          Prod.ext rfl (Prod.ext rfl (funext fun T ↦
            tupleArrayLayer_eq_congr (S_of T) rfl (Finset.card_map _) x)))
    · refine MeasurableSpace.comap_le_comap_of_eq_comp ψ
        (hm fun _ ↦ measurable_congr_stdHooverZ _) (funext fun x ↦
          Prod.ext rfl (Prod.ext rfl (funext fun T ↦
            tupleArrayLayer_eq_congr (S_of T) (Finset.card_map _) (Finset.card_map _).symm x)))
  rw [hcomap, comap_tupleArrayUnionObs_eq S_of, hset]

private def hooverReindexEmb (M : ℕ) (S : Finset ℕ) : ℕ ↪ ℕ :=
  ⟨fun n ↦ if (∃ a < M, hooverHiddenEmb a = n) ∨ (∃ x ∈ S, hooverVisibleEmb x = n)
      then n else hooverHiddenEmb (M + n),
    fun n₁ n₂ h ↦ by
      classical
      dsimp only at h
      split_ifs at h with h1 h2 h2
      · exact h
      · exfalso; rcases h1 with ⟨a, ha, rfl⟩ | ⟨x, _, rfl⟩ <;> simp at h <;> omega
      · exfalso; rcases h2 with ⟨a, ha, rfl⟩ | ⟨x, _, rfl⟩ <;> simp at h <;> omega
      · simp at h; omega⟩

private lemma hooverReindexEmb_hidden_or_visible (M : ℕ) (S : Finset ℕ) (n : ℕ) :
    hooverReindexEmb M S n ∈ Set.range hooverHiddenEmb ∨
      (∃ x ∈ S, hooverVisibleEmb x = n ∧ hooverReindexEmb M S n = hooverVisibleEmb x) := by
  classical
  change (if (∃ a < M, hooverHiddenEmb a = n) ∨ (∃ x ∈ S, hooverVisibleEmb x = n)
      then n else hooverHiddenEmb (M + n)) ∈ Set.range hooverHiddenEmb ∨ _
  split_ifs with h
  · rcases h with ⟨a, _, rfl⟩ | ⟨x, hx, rfl⟩
    · exact Or.inl ⟨a, rfl⟩
    · refine Or.inr ⟨x, hx, rfl, ?_⟩
      change (if (∃ a < M, hooverHiddenEmb a = hooverVisibleEmb x) ∨
          (∃ y ∈ S, hooverVisibleEmb y = hooverVisibleEmb x)
          then hooverVisibleEmb x else hooverHiddenEmb (M + hooverVisibleEmb x)) = _
      split_ifs with h' <;> [rfl; exact absurd (Or.inr ⟨x, hx, rfl⟩) h']
  · exact Or.inl ⟨M + n, rfl⟩

private lemma mem_hooverIdxSet_compEmb_inter (M : ℕ) (S : Finset ℕ) {T : Finset ℕ}
    {ι : TupleArrayIdx} (hι : ι ∈ hooverIdxSet T) :
    ι.compEmb (hooverReindexEmb M S) ∈ hooverIdxSet (T ∩ S) := by
  constructor
  · rintro _ ⟨j, rfl⟩
    rcases hooverReindexEmb_hidden_or_visible M S (ι.2 j) with hhid | ⟨x, hxS, hxj, hval⟩
    · exact Or.inl hhid
    · refine Or.inr ⟨x, Finset.mem_inter.mpr ⟨?_, hxS⟩, hval.symm⟩
      rcases hι.1 ⟨j, rfl⟩ with ⟨a, ha⟩ | ⟨y, hyT, hy⟩
      · exact False.elim (hooverHidden_ne_visible a x (ha.trans hxj.symm))
      · rwa [← hooverVisibleEmb.injective (hy.trans hxj.symm)]
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨hxT, hxS⟩ := Finset.mem_inter.mp hx
    obtain ⟨j, hj⟩ := hι.2 ⟨x, hxT, rfl⟩
    refine ⟨j, ?_⟩
    change hooverReindexEmb M S (ι.2 j) = hooverVisibleEmb x
    rw [hj]
    classical
    change (if (∃ a < M, hooverHiddenEmb a = hooverVisibleEmb x) ∨
        (∃ y ∈ S, hooverVisibleEmb y = hooverVisibleEmb x)
        then hooverVisibleEmb x else hooverHiddenEmb (M + hooverVisibleEmb x)) = _
    split_ifs with h' <;> [rfl; exact absurd (Or.inr ⟨x, hxS, rfl⟩) h']

private lemma mem_hooverIdxSet_empty_compEmb_of_res (M : ℕ) (S : Finset ℕ) {a : ℕ}
    {ι : TupleArrayIdx} (hι : ι ∈ hooverResIdxSet a) :
    ι.compEmb (hooverReindexEmb M S) ∈ hooverIdxSet ∅ := by
  refine ⟨?_, fun _ ⟨x, hx, _⟩ ↦ by simp at hx⟩
  rintro _ ⟨j, rfl⟩
  rcases hooverReindexEmb_hidden_or_visible M S (ι.2 j) with hhid | ⟨x, _, hxj, _⟩
  · exact Or.inl hhid
  · rcases hι.1 ⟨j, rfl⟩ with ⟨b, hb⟩ | hb
    · exact False.elim (hooverHidden_ne_visible b x (hb.trans hxj.symm))
    · exact False.elim
        (hooverReservoir_ne_visible a x ((Set.mem_singleton_iff.mp hb).symm.trans hxj.symm))

private lemma exists_hooverReindexEmb_fixing {S : Finset ℕ} {C : Set TupleArrayIdx}
    (hC : C.Finite) (hCS : C ⊆ hooverIdxSet S) :
    ∃ M : ℕ, ∀ ι ∈ C, ι.compEmb (hooverReindexEmb M S) = ι := by
  classical
  let B : Finset ℕ := hC.toFinset.biUnion fun ι ↦ Finset.univ.image ι.2
  refine ⟨B.sup id + 1, fun ι hιC ↦ Sigma.ext rfl (heq_of_eq (DFunLike.ext _ _ fun j ↦ ?_))⟩
  have hjB : ι.2 j ≤ B.sup id := Finset.le_sup (f := id) (Finset.mem_biUnion.mpr
    ⟨ι, hC.mem_toFinset.mpr hιC, Finset.mem_image_of_mem _ (Finset.mem_univ j)⟩)
  change (if (∃ a < B.sup id + 1, hooverHiddenEmb a = ι.2 j) ∨
      (∃ x ∈ S, hooverVisibleEmb x = ι.2 j) then ι.2 j else _) = ι.2 j
  split_ifs with h
  · rfl
  · exfalso; apply h
    rcases (hCS hιC).1 ⟨j, rfl⟩ with ⟨a, ha⟩ | ⟨x, hxS, hx⟩
    · exact Or.inl ⟨a, by simp only [← ha, hooverHiddenEmb_apply] at hjB; omega, ha⟩
    · exact Or.inr ⟨x, hxS, hx⟩

private lemma condIndep_of_le_of_eq {Ω : Type*} {mΩ : MeasurableSpace Ω} [StandardBorelSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {mG mG' mF mF' mH mH' : MeasurableSpace Ω}
    (hmG : mG ≤ mΩ) (hmF : mF ≤ mΩ) (hmH : mH ≤ mΩ)
    (hmG' : mG' ≤ mΩ) (hmF' : mF' ≤ mΩ) (hmH' : mH' ≤ mΩ)
    (hG : mG = mG') (hF : mF ≤ mF') (hH : mH ≤ mH')
    (h : CondIndep mG' mF' mH' hmG' μ) : CondIndep mG mF mH hmG μ := by
  subst hG
  exact (condIndep_iff mG mF mH hmG hmF hmH μ).2 fun tF tH htF htH ↦
    (condIndep_iff mG mF' mH' hmG hmF' hmH' μ).1 h tF tH (hF _ htF) (hH _ htH)

private lemma condIndepFun_hooverIdxSet_of_reindexing {α : Type*} [MeasurableSpace α]
    [StandardBorelSpace α] {ρ : Measure (TupleArrayIdx → α)} [IsFiniteMeasure ρ]
    (hρ : IsExchangeableTupleArray id ρ) {S : Finset ℕ} {R D : Set TupleArrayIdx} (hRD : R ⊆ D)
    (hmap : ∀ (M : ℕ) (ι : TupleArrayIdx), ι ∈ D → ι.compEmb (hooverReindexEmb M S) ∈ R) :
    (hooverIdxSet S).domRestrict ⟂ᵢ[R.domRestrict, Set.measurable_restrict _; ρ]
      D.domRestrict := by
  refine TauCeti.Probability.condIndepFun_domRestrict_of_finite_reindexing hRD fun C hC hCS ↦ ?_
  obtain ⟨M, hM⟩ := exists_hooverReindexEmb_fixing hC hCS
  exact ⟨fun ι ↦ ι.compEmb (hooverReindexEmb M S), by
    simpa only [Measure.map_id, id_eq] using
      hρ.map_comp_embedding measurable_id.aemeasurable (hooverReindexEmb M S),
    hM, fun ι hι ↦ hmap M ι hι⟩

/-- Conditional independence of a level-$(k + 1)$ layer from lower-order observations given its
level-$(k + 1)$ context. -/
theorem condIndepFun_tupleArrayLayer_obsLe {α : Type*} [MeasurableSpace α] [StandardBorelSpace α]
    {ρ : Measure (TupleArrayIdx → α)} [IsFiniteMeasure ρ]
    (hρ : IsExchangeableTupleArray id ρ) {k : ℕ} (S : Finset ℕ) (hS : S.card = k + 1) :
    tupleArrayObsLe (α := α) k ⟂ᵢ[tupleArrayCtx (α := α) S hS,
      measurable_tupleArrayCtx S hS; ρ] tupleArrayLayer (α := α) S hS := by
  have hRC : hooverCtxIdxSet S ⊆ hooverObsLeIdxSet k := by
    rintro ι ((h0 | ha) | hU)
    · exact Or.inl (Or.inl h0)
    · exact Or.inl (Or.inr ha)
    · obtain ⟨U, hUq⟩ := Set.mem_iUnion.mp hU
      have hcard : U.1.card ≤ k := by have := Finset.card_lt_card U.2; omega
      exact Or.inr (Set.mem_iUnion.mpr ⟨⟨U.1, hcard⟩, hUq⟩)
  have hCI := condIndepFun_hooverIdxSet_of_reindexing hρ hRC fun M ι hι ↦ by
    rcases hι with (h0 | ha) | hT
    · exact Or.inl (Or.inl (by simpa using mem_hooverIdxSet_compEmb_inter M S h0))
    · obtain ⟨a, haq⟩ := Set.mem_iUnion.mp ha
      exact Or.inl (Or.inl (mem_hooverIdxSet_empty_compEmb_of_res M S haq))
    · obtain ⟨T, hTq⟩ := Set.mem_iUnion.mp hT
      have hTS : T.1 ∩ S ⊂ S := Finset.inter_subset_right.ssubset_of_ne fun h_eq ↦ by
        have := (congrArg Finset.card h_eq).trans hS
        have hle : (T.1 ∩ S).card ≤ k := (Finset.card_le_card Finset.inter_subset_left).trans T.2
        omega
      exact Or.inr (Set.mem_iUnion.mpr ⟨⟨T.1 ∩ S, hTS⟩, mem_hooverIdxSet_compEmb_inter M S hTq⟩)
  rw [condIndepFun_iff_condIndep] at hCI ⊢
  exact (condIndep_of_le_of_eq (measurable_tupleArrayCtx S hS).comap_le
    (measurable_tupleArrayLayer S hS).comap_le (measurable_tupleArrayObsLe k).comap_le
    (Set.measurable_restrict _).comap_le (Set.measurable_restrict _).comap_le
    (Set.measurable_restrict _).comap_le (comap_tupleArrayCtx_eq S hS)
    (comap_tupleArrayLayer_eq S hS).le (comap_tupleArrayObsLe_eq k).le hCI).symm

/-- Conditional independence of any finite family of level-$(k + 1)$ layers given all lower-order
observations `tupleArrayObsLe k`. -/
theorem iCondIndepFun_tupleArrayLayer_of_finset {α : Type*} [MeasurableSpace α]
    [StandardBorelSpace α] {ρ : Measure (TupleArrayIdx → α)} [IsFiniteMeasure ρ]
    (hρ : IsExchangeableTupleArray id ρ) (k : ℕ) (F : Finset (Finset ℕ))
    (hF : ∀ S ∈ F, S.card = k + 1) :
    iCondIndepFun (MeasurableSpace.comap (tupleArrayObsLe (α := α) k) inferInstance)
      (measurable_tupleArrayObsLe (α := α) k).comap_le
      (fun (S : F) x ↦ tupleArrayLayer S.1 (hF S.1 S.2) x) ρ := by
  rw [iCondIndepFun_iff_iCondIndep]
  refine TauCeti.Probability.iCondIndep_of_condIndep_compl (μ := ρ)
    (measurable_tupleArrayObsLe (α := α) k).comap_le fun S ↦ ?_
  have hRC : hooverObsLeIdxSet k ⊆ hooverLevelComplIdxSet k S.1 := fun _ ↦ Or.inl
  have hCI := condIndepFun_hooverIdxSet_of_reindexing hρ hRC fun M ι hι ↦ by
    rcases hι with ((h0 | ha) | hT) | hS'
    · exact Or.inl (Or.inl (by simpa using mem_hooverIdxSet_compEmb_inter M S.1 h0))
    · obtain ⟨a, haq⟩ := Set.mem_iUnion.mp ha
      exact Or.inl (Or.inl (mem_hooverIdxSet_empty_compEmb_of_res M S.1 haq))
    · obtain ⟨T, hTq⟩ := Set.mem_iUnion.mp hT
      have hle : (T.1 ∩ S.1).card ≤ k := (Finset.card_le_card Finset.inter_subset_left).trans T.2
      exact Or.inr (Set.mem_iUnion.mpr ⟨⟨T.1 ∩ S.1, hle⟩,
        mem_hooverIdxSet_compEmb_inter M S.1 hTq⟩)
    · obtain ⟨S', hS'q⟩ := Set.mem_iUnion.mp hS'
      have hS'sub : ¬ S'.1 ⊆ S.1 := fun hsub ↦ S'.2.2
        (Finset.eq_of_subset_of_card_le hsub (by rw [S'.2.1, hF S.1 S.2]))
      have hlt : (S'.1 ∩ S.1).card < S'.1.card :=
        Finset.card_lt_card (Finset.inter_subset_left.ssubset_of_ne fun heq ↦ hS'sub (by
          rw [← heq]; exact Finset.inter_subset_right))
      have hle : (S'.1 ∩ S.1).card ≤ k := by have := S'.2.1; omega
      exact Or.inr (Set.mem_iUnion.mpr ⟨⟨S'.1 ∩ S.1, hle⟩,
        mem_hooverIdxSet_compEmb_inter M S.1 hS'q⟩)
  rw [condIndepFun_iff_condIndep] at hCI
  have hmH_le : (⨆ j : {j : F // j ≠ S},
      MeasurableSpace.comap (tupleArrayLayer (α := α) j.1.1 (hF j.1.1 j.1.2)) inferInstance) ≤
      MeasurableSpace.comap ((hooverLevelComplIdxSet k S.1).domRestrict (π := fun _ ↦ α))
        inferInstance := by
    refine iSup_le fun j ↦ ?_
    have hsub : hooverIdxSet j.1.1 ⊆ hooverLevelComplIdxSet k S.1 := fun _ hx ↦
      Or.inr (Set.mem_iUnion.mpr ⟨⟨j.1.1, hF j.1.1 j.1.2,
        fun heq ↦ j.2 (Subtype.ext heq)⟩, hx⟩)
    rw [comap_tupleArrayLayer_eq j.1.1 (hF j.1.1 j.1.2), ← Set.domRestrict₂_comp_domRestrict hsub,
      ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono (Set.measurable_restrict₂ hsub).comap_le
  exact condIndep_of_le_of_eq (measurable_tupleArrayObsLe k).comap_le
    (measurable_tupleArrayLayer S.1 (hF S.1 S.2)).comap_le
    (iSup_le fun j ↦ (measurable_tupleArrayLayer j.1.1 (hF j.1.1 j.1.2)).comap_le)
    (Set.measurable_restrict _).comap_le (Set.measurable_restrict _).comap_le
    (Set.measurable_restrict _).comap_le (comap_tupleArrayObsLe_eq k)
    (comap_tupleArrayLayer_eq S.1 (hF S.1 S.2)).le hmH_le hCI

end LevelKConditionalIndependence

end ProbabilityTheory

end
