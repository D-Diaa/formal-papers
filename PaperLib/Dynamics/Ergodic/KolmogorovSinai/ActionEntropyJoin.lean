module

public import PaperLib.Dynamics.Ergodic.KolmogorovSinai.ConditionalEntropy
public import Mathlib.MeasureTheory.Group.Defs

import Mathlib.MeasureTheory.Group.Action
import Mathlib.MeasureTheory.Measure.MeasuredSets
import TauCeti.MeasureTheory.MeasurableSpace.Finpartition

/-!
# Dynamical Partition Joins, Følner Convergence, and Generator Theorem

Dynamical finite-partition joins `P^F = ⨅ a ∈ F, P.preimage (T a)`, conditional and
unconditional dynamical entropy rates along Følner sequences for additive group actions,
strong subadditivity and Shearer shift-averaging convergence, and the generating partition
theorem `(E6)`.

## Main declarations

- Dynamical partition join: `MeasureTheory.finpartitionVAddJoin`,
  `MeasureTheory.finpartitionVAddJoin_def`, `MeasureTheory.finpartitionVAddJoin_empty`,
  `MeasureTheory.finpartitionVAddJoin_singleton`, `MeasureTheory.finpartitionVAddJoin_union`,
  `MeasureTheory.finpartitionVAddJoin_insert`, `MeasureTheory.finpartitionVAddJoin_le_preimage`,
  `MeasureTheory.finpartitionVAddJoin_anti`, `MeasureTheory.finpartitionVAddJoin_mono_right`,
  `MeasureTheory.finpartitionVAddJoin_biUnion`,
  `MeasureTheory.measurableSet_of_mem_finpartitionVAddJoin`,
  `MeasureTheory.card_finpartitionVAddJoin_le`, `MeasureTheory.finpartitionVAddJoin_preimage`,
  `MeasureTheory.finpartitionVAddJoin_image_add`,
  `MeasureTheory.generateFrom_finpartitionVAddJoin_eq_iSup`.
- Dynamical conditional and unconditional entropies:
  `MeasureTheory.condDynamicalPartitionEntropyBase2`,
  `MeasureTheory.condDynamicalPartitionEntropyBase2_def`,
  `MeasureTheory.condDynamicalEntropyBase2`, `MeasureTheory.condDynamicalEntropyBase2_def`,
  `MeasureTheory.dynamicalPartitionEntropyBase2`,
  `MeasureTheory.dynamicalPartitionEntropyBase2_def`,
  `MeasureTheory.dynamicalEntropyBase2`, `MeasureTheory.dynamicalEntropyBase2_def`,
  `MeasureTheory.condDynamicalPartitionEntropyBase2_nonneg`,
  `MeasureTheory.condDynamicalEntropyBase2_nonneg`,
  `MeasureTheory.dynamicalEntropyBase2_nonneg`,
  `MeasureTheory.condDynamicalPartitionEntropyBase2_le_logb_card`,
  `MeasureTheory.dynamicalPartitionEntropyBase2_le_logb_card`,
  `MeasureTheory.condPartitionEntropySigmaBase2_finpartitionVAddJoin_image_add_right`,
  `MeasureTheory.condPartitionEntropySigmaBase2_finpartitionVAddJoin_sdiff_le`.
- Strong subadditivity, Shearer averaging, and Følner convergence:
  `MeasureTheory.condPartitionEntropySigmaBase2_finpartitionVAddJoin_union_add_inter_le`,
  `MeasureTheory.tendsto_condPartitionEntropySigmaBase2_div_of_folner`,
  `MeasureTheory.condDynamicalPartitionEntropyBase2_eq_sInf_of_folner`.
- Generating partition theorem `(E6)`:
  `MeasureTheory.bddAbove_condDynamicalPartitionEntropyBase2_of_generates`,
  `MeasureTheory.condDynamicalEntropyBase2_eq_of_generates`,
  `MeasureTheory.dynamicalEntropyBase2_eq_of_generates`.
-/

@[expose] public section

open Filter Finset Function
open scoped ENNReal MeasureTheory Topology symmDiff

namespace MeasureTheory

section FinpartitionJoin

variable {G X : Type*}

/-- Dynamical join `⨅ a ∈ F, P.preimage (T a)` of a finite partition `P` of `Set.univ` along a
finite subset `F : Finset G`. -/
noncomputable def finpartitionVAddJoin (T : G → X → X) (F : Finset G)
    (P : Finpartition (Set.univ : Set X)) : Finpartition (Set.univ : Set X) :=
  F.inf fun a ↦ P.preimage (T a)

/-- Definitional equality unfolding `MeasureTheory.finpartitionVAddJoin`. -/
lemma finpartitionVAddJoin_def (T : G → X → X) (F : Finset G)
    (P : Finpartition (Set.univ : Set X)) :
    finpartitionVAddJoin T F P = F.inf fun a ↦ P.preimage (T a) := rfl

/-- The dynamical join over the empty subset is the indiscrete top partition `⊤`. -/
@[simp]
lemma finpartitionVAddJoin_empty (T : G → X → X) (P : Finpartition (Set.univ : Set X)) :
    finpartitionVAddJoin T ∅ P = ⊤ := Finset.inf_empty

/-- The dynamical join over a singleton `{a}` is `P.preimage (T a)`. -/
@[simp]
lemma finpartitionVAddJoin_singleton (T : G → X → X) (a : G)
    (P : Finpartition (Set.univ : Set X)) :
    finpartitionVAddJoin T {a} P = P.preimage (T a) := Finset.inf_singleton

/-- The dynamical join over `F₁ ∪ F₂` is the common refinement of the joins over `F₁` and `F₂`. -/
lemma finpartitionVAddJoin_union [DecidableEq G] (T : G → X → X) (F₁ F₂ : Finset G)
    (P : Finpartition (Set.univ : Set X)) :
    finpartitionVAddJoin T (F₁ ∪ F₂) P =
      finpartitionVAddJoin T F₁ P ⊓ finpartitionVAddJoin T F₂ P := Finset.inf_union

/-- Inserting an element `a` refines the dynamical join by `P.preimage (T a)`. -/
lemma finpartitionVAddJoin_insert [DecidableEq G] (T : G → X → X) (a : G) (F : Finset G)
    (P : Finpartition (Set.univ : Set X)) :
    finpartitionVAddJoin T (insert a F) P =
      P.preimage (T a) ⊓ finpartitionVAddJoin T F P := Finset.inf_insert

/-- Every dynamical join over `F` refines `P.preimage (T a)` for each `a ∈ F`. -/
lemma finpartitionVAddJoin_le_preimage {T : G → X → X} {F : Finset G}
    (P : Finpartition (Set.univ : Set X)) {a : G} (ha : a ∈ F) :
    finpartitionVAddJoin T F P ≤ P.preimage (T a) := Finset.inf_le ha

/-- Enlarging the finite window refines the dynamical join (`F₁ ⊆ F₂ → P^{F₂} ≤ P^{F₁}`). -/
lemma finpartitionVAddJoin_anti (T : G → X → X) (P : Finpartition (Set.univ : Set X))
    {F₁ F₂ : Finset G} (hF : F₁ ⊆ F₂) :
    finpartitionVAddJoin T F₂ P ≤ finpartitionVAddJoin T F₁ P := Finset.inf_mono hF

/-- Refining the base partition refines the dynamical join. -/
lemma finpartitionVAddJoin_mono_right (T : G → X → X) (F : Finset G)
    {P Q : Finpartition (Set.univ : Set X)} (hPQ : P ≤ Q) :
    finpartitionVAddJoin T F P ≤ finpartitionVAddJoin T F Q :=
  Finset.le_inf fun a ha ↦ (Finset.inf_le ha).trans (Finpartition.preimage_mono hPQ (T a))

/-- The dynamical join over a finite union `s.biUnion f` is the infimum of the joins over `f i`. -/
lemma finpartitionVAddJoin_biUnion {ι : Type*} [DecidableEq G] (T : G → X → X)
    (s : Finset ι) (f : ι → Finset G) (P : Finpartition (Set.univ : Set X)) :
    finpartitionVAddJoin T (s.biUnion f) P =
      s.inf fun i ↦ finpartitionVAddJoin T (f i) P := by
  rw [finpartitionVAddJoin_def, Finset.inf_biUnion]; rfl

/-- Every part of `finpartitionVAddJoin T F P` is `m₀`-measurable whenever `P` and `T a`
are `m₀`-measurable. -/
theorem measurableSet_of_mem_finpartitionVAddJoin {m₀ : MeasurableSpace X} {T : G → X → X}
    (hT : ∀ a : G, Measurable[m₀, m₀] (T a)) {F : Finset G}
    {P : Finpartition (Set.univ : Set X)} (hP : ∀ A ∈ P.parts, MeasurableSet[m₀] A) :
    ∀ B ∈ (finpartitionVAddJoin T F P).parts, MeasurableSet[m₀] B := by
  classical
  induction F using Finset.induction_on with
  | empty =>
    intro B hB
    rw [finpartitionVAddJoin_empty] at hB
    rw [Finset.mem_singleton.mp (Finpartition.parts_top_subset Set.univ hB)]
    exact @MeasurableSet.univ X m₀
  | @insert a F _ ih =>
    intro B hB
    rw [finpartitionVAddJoin_insert] at hB
    exact @Finpartition.measurableSet_of_mem_inf X m₀ Set.univ _ _
      (fun _ hA ↦ @Finpartition.measurableSet_of_mem_preimage X X m₀ m₀ P hP (T a) (hT a) _ hA)
      ih B hB

/-- Cardinality bound `|(finpartitionVAddJoin T F P).parts| ≤ |P.parts| ^ |F|`. -/
theorem card_finpartitionVAddJoin_le (T : G → X → X) (F : Finset G)
    (P : Finpartition (Set.univ : Set X)) :
    (finpartitionVAddJoin T F P).parts.card ≤ P.parts.card ^ F.card := by
  classical
  induction F using Finset.induction_on with
  | empty =>
    rw [finpartitionVAddJoin_empty, card_empty, pow_zero]
    exact (card_le_card (Finpartition.parts_top_subset Set.univ)).trans_eq (card_singleton _)
  | @insert a F ha ih =>
    rw [finpartitionVAddJoin_insert, card_insert_of_notMem ha, pow_succ']
    have hpre : (P.preimage (T a)).parts.card ≤ P.parts.card :=
      Finset.card_erase_le.trans Finset.card_image_le
    exact (Finpartition.card_parts_inf_le_mul _ _).trans (Nat.mul_le_mul hpre ih)

private lemma inf_finpartition_preimage {ι Y : Type*} (s : Finset ι)
    (Q : ι → Finpartition (Set.univ : Set Y)) (f : X → Y) :
    (s.inf Q).preimage f = s.inf fun i ↦ (Q i).preimage f := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s _ ih =>
    rw [Finset.inf_insert, Finpartition.preimage_inf, ih, Finset.inf_insert]

/-- Right-shift pullback equivariance `(P^F).preimage (T c) = P^{F + c}` for semigroup actions. -/
theorem finpartitionVAddJoin_preimage [AddSemigroup G] [DecidableEq G] {T : G → X → X}
    (hT : ∀ a b : G, T a ∘ T b = T (a + b)) (F : Finset G)
    (P : Finpartition (Set.univ : Set X)) (c : G) :
    (finpartitionVAddJoin T F P).preimage (T c) =
      finpartitionVAddJoin T (F.image (· + c)) P := by
  rw [finpartitionVAddJoin_def, inf_finpartition_preimage, finpartitionVAddJoin_def,
    Finset.inf_image]
  refine Finset.inf_congr rfl fun a _ ↦ ?_
  rw [← Finpartition.preimage_comp, hT a c]
  rfl

/-- Iterated block decomposition `P^{F + Q} = (P^Q)^F` for commutative semigroup actions. -/
lemma finpartitionVAddJoin_image_add {ι : Type*} [AddCommSemigroup G] [DecidableEq G]
    {T : G → X → X} (hT : ∀ a b : G, T a ∘ T b = T (a + b)) (C : Finset ι) (f : ι → G)
    (Q : Finset G) (P : Finpartition (Set.univ : Set X)) :
    finpartitionVAddJoin T ((C ×ˢ Q).image fun p ↦ f p.1 + p.2) P =
      finpartitionVAddJoin (fun i x ↦ T (f i) x) C (finpartitionVAddJoin T Q P) := by
  classical
  have himg : ((C ×ˢ Q).image fun p ↦ f p.1 + p.2) =
      C.biUnion fun i ↦ Q.image (f i + ·) := by
    ext g; simp only [Finset.mem_image, mem_product, Prod.exists, mem_biUnion]
    exact ⟨fun ⟨i, q, ⟨hi, hq⟩, h⟩ ↦ ⟨i, hi, q, hq, h⟩,
      fun ⟨i, hi, q, hq, h⟩ ↦ ⟨i, q, ⟨hi, hq⟩, h⟩⟩
  rw [himg, finpartitionVAddJoin_biUnion, finpartitionVAddJoin_def]
  refine Finset.inf_congr rfl fun i _ ↦ ?_
  rw [finpartitionVAddJoin_def, Finset.inf_image, finpartitionVAddJoin_def,
    inf_finpartition_preimage]
  refine Finset.inf_congr rfl fun q _ ↦ ?_
  dsimp only [comp_apply]
  rw [← Finpartition.preimage_comp, hT q (f i), add_comm]

lemma generateFrom_parts_preimage {Y : Type*} (Q : Finpartition (Set.univ : Set Y))
    (f : X → Y) :
    MeasurableSpace.generateFrom ((Q.preimage f).parts : Set (Set X)) =
      MeasurableSpace.comap f (MeasurableSpace.generateFrom (Q.parts : Set (Set Y))) := by
  refine le_antisymm (MeasurableSpace.generateFrom_le fun B hB ↦ ?_) ?_
  · obtain ⟨_, A, hA, rfl⟩ := Finpartition.mem_parts_preimage_iff.mp hB
    exact ⟨A, MeasurableSpace.measurableSet_generateFrom hA, rfl⟩
  · rw [MeasurableSpace.comap_le_iff_le_map]
    refine MeasurableSpace.generateFrom_le fun A hA ↦ ?_
    change MeasurableSet[MeasurableSpace.generateFrom
      ((Q.preimage f).parts : Set (Set X))] (f ⁻¹' A)
    by_cases hemp : f ⁻¹' A = ∅
    · rw [hemp]
      exact @MeasurableSet.empty X
        (MeasurableSpace.generateFrom ((Q.preimage f).parts : Set (Set X)))
    · exact MeasurableSpace.measurableSet_generateFrom
        (Finpartition.mem_parts_preimage_iff.mpr ⟨hemp, A, hA, rfl⟩)

lemma generateFrom_parts_mono_of_le {P₁ P₂ : Finpartition (Set.univ : Set X)} (h : P₁ ≤ P₂) :
    MeasurableSpace.generateFrom (P₂.parts : Set (Set X)) ≤
      MeasurableSpace.generateFrom (P₁.parts : Set (Set X)) := by
  classical
  let _ : MeasurableSpace X := ⊤
  refine MeasurableSpace.generateFrom_le fun B hB ↦ ?_
  have hB_eq : B = (((P₁.parts.filter fun A ↦ A ⊆ B).sup id : Set X)) := by
    ext x
    simp only [Finset.sup_id_set_eq_sUnion, Finset.coe_filter, Set.mem_sUnion,
      Set.mem_ofPred_eq]
    refine ⟨fun hxB ↦ ?_, fun ⟨A, ⟨_, hAB⟩, hxA⟩ ↦ hAB hxA⟩
    have hsup : (⋃ A ∈ P₁.parts, A) = Set.univ := by
      simpa [Finset.sup_id_set_eq_sUnion] using P₁.sup_parts
    obtain ⟨A, hA, hxA⟩ := Set.mem_iUnion₂.mp (hsup.symm ▸ Set.mem_univ x)
    obtain ⟨B', hB', hAB'⟩ := h hA
    have hBB' : B = B' := by
      by_contra hne
      exact Set.disjoint_left.mp (P₂.disjoint hB hB' hne) hxB (hAB' hxA)
    exact ⟨A, ⟨hA, hBB' ▸ hAB'⟩, hxA⟩
  rw [hB_eq, Finset.sup_id_set_eq_sUnion]
  exact @MeasurableSet.sUnion X (MeasurableSpace.generateFrom (P₁.parts : Set (Set X))) _
    (P₁.parts.filter fun A ↦ A ⊆ B).countable_toSet fun A hA ↦
      MeasurableSpace.measurableSet_generateFrom (mem_filter.mp hA).1

private lemma generateFrom_parts_inf (P₁ P₂ : Finpartition (Set.univ : Set X)) :
    MeasurableSpace.generateFrom ((P₁ ⊓ P₂).parts : Set (Set X)) =
      MeasurableSpace.generateFrom (P₁.parts : Set (Set X)) ⊔
        MeasurableSpace.generateFrom (P₂.parts : Set (Set X)) := by
  refine le_antisymm (MeasurableSpace.generateFrom_le fun C hC ↦ ?_)
    (sup_le (generateFrom_parts_mono_of_le inf_le_left)
      (generateFrom_parts_mono_of_le inf_le_right))
  rw [Finpartition.parts_inf, Finset.mem_coe, Finset.mem_erase] at hC
  obtain ⟨_, hC'⟩ := hC
  rw [Finset.mem_image] at hC'
  obtain ⟨p, hp, rfl⟩ := hC'
  obtain ⟨hA, hB⟩ := Finset.mem_product.mp hp
  have h1 : MeasurableSet[MeasurableSpace.generateFrom P₁.parts ⊔
      MeasurableSpace.generateFrom P₂.parts] p.1 :=
    (le_sup_left : MeasurableSpace.generateFrom P₁.parts ≤
      MeasurableSpace.generateFrom P₁.parts ⊔ MeasurableSpace.generateFrom P₂.parts) p.1
      (MeasurableSpace.measurableSet_generateFrom hA)
  have h2 : MeasurableSet[MeasurableSpace.generateFrom P₁.parts ⊔
      MeasurableSpace.generateFrom P₂.parts] p.2 :=
    (le_sup_right : MeasurableSpace.generateFrom P₂.parts ≤
      MeasurableSpace.generateFrom P₁.parts ⊔ MeasurableSpace.generateFrom P₂.parts) p.2
      (MeasurableSpace.measurableSet_generateFrom hB)
  exact @MeasurableSet.inter X
    (MeasurableSpace.generateFrom P₁.parts ⊔ MeasurableSpace.generateFrom P₂.parts) _ _ h1 h2

/-- The σ-algebra generated by `finpartitionVAddJoin T F P` equals the supremum over `a ∈ F` of
the pullbacks `(σ(P)).comap (T a)`. -/
theorem generateFrom_finpartitionVAddJoin_eq_iSup (T : G → X → X) (F : Finset G)
    (P : Finpartition (Set.univ : Set X)) :
    MeasurableSpace.generateFrom ((finpartitionVAddJoin T F P).parts : Set (Set X)) =
      ⨆ a ∈ F, MeasurableSpace.comap (T a)
        (MeasurableSpace.generateFrom (P.parts : Set (Set X))) := by
  classical
  induction F using Finset.induction_on with
  | empty =>
    rw [finpartitionVAddJoin_empty]
    simp only [notMem_empty, iSup_false, iSup_bot]
    refine le_antisymm (MeasurableSpace.generateFrom_le fun A hA ↦ ?_) bot_le
    rw [Finset.mem_singleton.mp (Finpartition.parts_top_subset Set.univ hA)]
    exact @MeasurableSet.univ X ⊥
  | @insert a F _ ih =>
    rw [finpartitionVAddJoin_insert, generateFrom_parts_inf, generateFrom_parts_preimage, ih,
      Finset.iSup_insert]

end FinpartitionJoin

section DynamicalDefs

variable {G X : Type*} {m₀ : MeasurableSpace X}

/-- Conditioning the trivial one-part partition `⊤` on any sub-σ-algebra `m` yields zero. -/
lemma condPartitionEntropySigma_top_finpartition (μ : Measure[m₀] X) (m : MeasurableSpace X) :
    condPartitionEntropySigma μ (⊤ : Finpartition (Set.univ : Set X)) m = 0 := by
  rw [condPartitionEntropySigma_def]
  refine Finset.sum_eq_zero fun A hA ↦ ?_
  rw [Finset.mem_singleton.mp (Finpartition.parts_top_subset Set.univ hA)]
  have hind : (Set.univ : Set X).indicator (fun _ ↦ (1 : ℝ)) = fun _ ↦ (1 : ℝ) := by
    ext _; simp
  rw [hind]
  by_cases hm : m ≤ m₀
  · by_cases hσ : SigmaFinite (μ.trim hm)
    · have _ : SigmaFinite (μ.trim hm) := hσ
      by_cases hInt : Integrable (fun _ : X ↦ (1 : ℝ)) μ
      · have _ : IsFiniteMeasure μ := by simpa [integrable_const_iff] using hInt
        rw [condExp_const hm (1 : ℝ)]; simp
      · rw [condExp_of_not_integrable hInt]; simp
    · rw [condExp_of_not_sigmaFinite hm hσ]; simp
  · rw [condExp_of_not_le hm]; simp

/-- Base-2 conditional dynamical partition entropy `h_{μ,2}(T, P | m)` along a sequence `F` of
finite subsets of `G`. -/
noncomputable def condDynamicalPartitionEntropyBase2 (μ : Measure[m₀] X) (T : G → X → X)
    (F : ℕ → Finset G) (P : Finpartition (Set.univ : Set X)) (m : MeasurableSpace X) : ℝ :=
  Filter.limsup (fun n ↦
    condPartitionEntropySigmaBase2 μ (finpartitionVAddJoin T (F n) P) m / (F n).card)
    Filter.atTop

/-- Definitional equality unfolding `MeasureTheory.condDynamicalPartitionEntropyBase2`. -/
lemma condDynamicalPartitionEntropyBase2_def (μ : Measure[m₀] X) (T : G → X → X)
    (F : ℕ → Finset G) (P : Finpartition (Set.univ : Set X)) (m : MeasurableSpace X) :
    condDynamicalPartitionEntropyBase2 μ T F P m =
      Filter.limsup (fun n ↦
        condPartitionEntropySigmaBase2 μ (finpartitionVAddJoin T (F n) P) m / (F n).card)
        Filter.atTop := rfl

/-- Base-2 conditional dynamical entropy `h_{μ,2}(T | m)` as the supremum over finite
`m₀`-measurable partitions of `Set.univ`. -/
noncomputable def condDynamicalEntropyBase2 (μ : Measure[m₀] X) (T : G → X → X)
    (F : ℕ → Finset G) (m : MeasurableSpace X) : ℝ :=
  sSup {h : ℝ | ∃ P : Finpartition (Set.univ : Set X),
    (∀ A ∈ P.parts, MeasurableSet[m₀] A) ∧
    h = condDynamicalPartitionEntropyBase2 μ T F P m}

/-- Definitional equality unfolding `MeasureTheory.condDynamicalEntropyBase2`. -/
lemma condDynamicalEntropyBase2_def (μ : Measure[m₀] X) (T : G → X → X)
    (F : ℕ → Finset G) (m : MeasurableSpace X) :
    condDynamicalEntropyBase2 μ T F m =
      sSup {h : ℝ | ∃ P : Finpartition (Set.univ : Set X),
        (∀ A ∈ P.parts, MeasurableSet[m₀] A) ∧
        h = condDynamicalPartitionEntropyBase2 μ T F P m} := rfl

/-- Base-2 unconditional dynamical partition entropy `h_{μ,2}(T, P) = h_{μ,2}(T, P | ⊥)`. -/
noncomputable def dynamicalPartitionEntropyBase2 (μ : Measure[m₀] X) (T : G → X → X)
    (F : ℕ → Finset G) (P : Finpartition (Set.univ : Set X)) : ℝ :=
  condDynamicalPartitionEntropyBase2 μ T F P ⊥

/-- Definitional equality unfolding `MeasureTheory.dynamicalPartitionEntropyBase2`. -/
lemma dynamicalPartitionEntropyBase2_def (μ : Measure[m₀] X) (T : G → X → X)
    (F : ℕ → Finset G) (P : Finpartition (Set.univ : Set X)) :
    dynamicalPartitionEntropyBase2 μ T F P =
      condDynamicalPartitionEntropyBase2 μ T F P ⊥ := rfl

/-- Base-2 unconditional dynamical entropy `h_{μ,2}(T) = h_{μ,2}(T | ⊥)`. -/
noncomputable def dynamicalEntropyBase2 (μ : Measure[m₀] X) (T : G → X → X)
    (F : ℕ → Finset G) : ℝ :=
  condDynamicalEntropyBase2 μ T F ⊥

/-- Definitional equality unfolding `MeasureTheory.dynamicalEntropyBase2`. -/
lemma dynamicalEntropyBase2_def (μ : Measure[m₀] X) (T : G → X → X) (F : ℕ → Finset G) :
    dynamicalEntropyBase2 μ T F = condDynamicalEntropyBase2 μ T F ⊥ := rfl

lemma condPartitionEntropySigmaBase2_finpartitionVAddJoin_le_card_mul_logb
    {μ : Measure[m₀] X} [IsProbabilityMeasure μ] {m : MeasurableSpace X} (hm : m ≤ m₀)
    {T : G → X → X} (hT : ∀ a : G, Measurable[m₀, m₀] (T a)) (E : Finset G)
    {P : Finpartition (Set.univ : Set X)} (hP : ∀ A ∈ P.parts, MeasurableSet[m₀] A) :
    condPartitionEntropySigmaBase2 μ (finpartitionVAddJoin T E P) m ≤
      (E.card : ℝ) * Real.logb 2 P.parts.card := by
  have huniv : (Set.univ : Set X) ≠ ⊥ := fun h ↦
    one_ne_zero ((measure_univ (μ := μ)).symm.trans (by rw [h, Set.bot_eq_empty, measure_empty]))
  have hPE_pos : (0 : ℝ) < (finpartitionVAddJoin T E P).parts.card :=
    Nat.cast_pos.mpr ((finpartitionVAddJoin T E P).parts_nonempty huniv).card_pos
  have hcard_le : ((finpartitionVAddJoin T E P).parts.card : ℝ) ≤
      (P.parts.card : ℝ) ^ E.card := by
    exact_mod_cast card_finpartitionVAddJoin_le T E P
  calc condPartitionEntropySigmaBase2 μ (finpartitionVAddJoin T E P) m
      ≤ Real.logb 2 (finpartitionVAddJoin T E P).parts.card :=
        condPartitionEntropySigmaBase2_le_logb_card hm
          (measurableSet_of_mem_finpartitionVAddJoin hT hP)
    _ ≤ Real.logb 2 ((P.parts.card : ℝ) ^ E.card) :=
        Real.logb_le_logb_of_le one_lt_two hPE_pos hcard_le
    _ = (E.card : ℝ) * Real.logb 2 P.parts.card := Real.logb_pow 2 (P.parts.card : ℝ) E.card

lemma isBoundedUnder_ge_condPartitionEntropySigmaBase2_div (μ : Measure[m₀] X)
    (T : G → X → X) (F : ℕ → Finset G) (P : Finpartition (Set.univ : Set X))
    (m : MeasurableSpace X) :
    Filter.atTop.IsBoundedUnder (· ≥ ·) (fun n ↦
      condPartitionEntropySigmaBase2 μ (finpartitionVAddJoin T (F n) P) m / (F n).card) := by
  refine ⟨(0 : ℝ), Filter.Eventually.of_forall
    (p := fun n : ℕ ↦ 0 ≤ condPartitionEntropySigmaBase2 μ
      (finpartitionVAddJoin T (F n) P) m / (F n).card) fun n ↦ ?_⟩
  exact div_nonneg (condPartitionEntropySigmaBase2_nonneg _ _ _) (Nat.cast_nonneg _)

lemma isBoundedUnder_le_condPartitionEntropySigmaBase2_div {μ : Measure[m₀] X}
    [IsProbabilityMeasure μ] {m : MeasurableSpace X} (hm : m ≤ m₀) {T : G → X → X}
    (hT : ∀ a : G, Measurable[m₀, m₀] (T a)) (F : ℕ → Finset G)
    {P : Finpartition (Set.univ : Set X)} (hP : ∀ A ∈ P.parts, MeasurableSet[m₀] A) :
    Filter.atTop.IsBoundedUnder (· ≤ ·) (fun n ↦
      condPartitionEntropySigmaBase2 μ (finpartitionVAddJoin T (F n) P) m / (F n).card) := by
  have huniv : (Set.univ : Set X) ≠ ⊥ := fun h ↦
    one_ne_zero ((measure_univ (μ := μ)).symm.trans (by rw [h, Set.bot_eq_empty, measure_empty]))
  have hlog_nn : 0 ≤ Real.logb 2 P.parts.card :=
    Real.logb_nonneg one_lt_two (by exact_mod_cast (P.parts_nonempty huniv).card_pos)
  refine ⟨Real.logb 2 P.parts.card, Filter.Eventually.of_forall
    (p := fun n : ℕ ↦ condPartitionEntropySigmaBase2 μ
      (finpartitionVAddJoin T (F n) P) m / (F n).card ≤ Real.logb 2 P.parts.card) fun n ↦ ?_⟩
  rcases Nat.eq_zero_or_pos (F n).card with h0 | hpos
  · simp [h0, hlog_nn]
  · have hc_pos : (0 : ℝ) < (F n).card := Nat.cast_pos.mpr hpos
    exact (div_le_div_of_nonneg_right
      (condPartitionEntropySigmaBase2_finpartitionVAddJoin_le_card_mul_logb hm hT (F n) hP)
      hc_pos.le).trans_eq (mul_div_cancel_left₀ _ hc_pos.ne')

/-- Base-2 conditional dynamical partition entropy is bounded above by `log₂ |P.parts|`. -/
theorem condDynamicalPartitionEntropyBase2_le_logb_card {μ : Measure[m₀] X}
    [IsProbabilityMeasure μ] {m : MeasurableSpace X} (hm : m ≤ m₀) {T : G → X → X}
    (hT : ∀ a : G, Measurable[m₀, m₀] (T a)) (F : ℕ → Finset G)
    {P : Finpartition (Set.univ : Set X)} (hP : ∀ A ∈ P.parts, MeasurableSet[m₀] A) :
    condDynamicalPartitionEntropyBase2 μ T F P m ≤ Real.logb 2 P.parts.card := by
  refine Filter.limsup_le_of_le
    (isBoundedUnder_ge_condPartitionEntropySigmaBase2_div μ T F P m).isCoboundedUnder_le
    (Filter.Eventually.of_forall (p := fun n : ℕ ↦ condPartitionEntropySigmaBase2 μ
      (finpartitionVAddJoin T (F n) P) m / (F n).card ≤ Real.logb 2 P.parts.card) fun n ↦ ?_)
  have huniv : (Set.univ : Set X) ≠ ⊥ := fun h ↦
    one_ne_zero ((measure_univ (μ := μ)).symm.trans (by rw [h, Set.bot_eq_empty, measure_empty]))
  have hlog_nn : 0 ≤ Real.logb 2 P.parts.card :=
    Real.logb_nonneg one_lt_two (by exact_mod_cast (P.parts_nonempty huniv).card_pos)
  rcases Nat.eq_zero_or_pos (F n).card with h0 | hpos
  · simp [h0, hlog_nn]
  · have hc_pos : (0 : ℝ) < (F n).card := Nat.cast_pos.mpr hpos
    exact (div_le_div_of_nonneg_right
      (condPartitionEntropySigmaBase2_finpartitionVAddJoin_le_card_mul_logb hm hT (F n) hP)
      hc_pos.le).trans_eq (mul_div_cancel_left₀ _ hc_pos.ne')

/-- Base-2 unconditional dynamical partition entropy is bounded above by `log₂ |P.parts|`. -/
theorem dynamicalPartitionEntropyBase2_le_logb_card {μ : Measure[m₀] X}
    [IsProbabilityMeasure μ] {T : G → X → X} (hT : ∀ a : G, Measurable[m₀, m₀] (T a))
    (F : ℕ → Finset G) {P : Finpartition (Set.univ : Set X)}
    (hP : ∀ A ∈ P.parts, MeasurableSet[m₀] A) :
    dynamicalPartitionEntropyBase2 μ T F P ≤ Real.logb 2 P.parts.card :=
  condDynamicalPartitionEntropyBase2_le_logb_card bot_le hT F hP

/-- Base-2 conditional dynamical partition entropy is nonnegative whenever the ratio sequence is
eventually bounded above. -/
theorem condDynamicalPartitionEntropyBase2_nonneg (μ : Measure[m₀] X) (T : G → X → X)
    (F : ℕ → Finset G) (P : Finpartition (Set.univ : Set X)) (m : MeasurableSpace X)
    (hbdd : Filter.atTop.IsBoundedUnder (· ≤ ·) (fun n ↦
      condPartitionEntropySigmaBase2 μ (finpartitionVAddJoin T (F n) P) m / (F n).card)) :
    0 ≤ condDynamicalPartitionEntropyBase2 μ T F P m :=
  Filter.le_limsup_of_le hbdd fun _ hb ↦
    let ⟨_, hn⟩ := hb.exists
    (div_nonneg (condPartitionEntropySigmaBase2_nonneg _ _ _) (Nat.cast_nonneg _)).trans hn

/-- Base-2 conditional dynamical entropy is unconditionally nonnegative. -/
theorem condDynamicalEntropyBase2_nonneg (μ : Measure[m₀] X) (T : G → X → X)
    (F : ℕ → Finset G) (m : MeasurableSpace X) :
    0 ≤ condDynamicalEntropyBase2 μ T F m := by
  classical
  by_cases hbdd : BddAbove {h : ℝ | ∃ P : Finpartition (Set.univ : Set X),
      (∀ A ∈ P.parts, MeasurableSet[m₀] A) ∧
      h = condDynamicalPartitionEntropyBase2 μ T F P m}
  · have htop : condDynamicalPartitionEntropyBase2 μ T F ⊤ m = 0 := by
      have h0 : ∀ n, condPartitionEntropySigmaBase2 μ
          (finpartitionVAddJoin T (F n) (⊤ : Finpartition (Set.univ : Set X))) m /
          (F n).card = 0 := fun n ↦ by
        have htop_j : finpartitionVAddJoin T (F n) (⊤ : Finpartition (Set.univ : Set X)) = ⊤ := by
          induction (F n) using Finset.induction_on with
          | empty => exact finpartitionVAddJoin_empty T ⊤
          | @insert a s _ ih =>
            rw [finpartitionVAddJoin_insert, ih, Finpartition.preimage_top, top_inf_eq]
        rw [htop_j, condPartitionEntropySigmaBase2_def,
          condPartitionEntropySigma_top_finpartition]; simp
      simp [condDynamicalPartitionEntropyBase2_def, h0]
    exact htop ▸ le_csSup hbdd ⟨⊤, fun _ hA ↦ by
      rw [Finset.mem_singleton.mp (Finpartition.parts_top_subset Set.univ hA)]
      exact @MeasurableSet.univ X m₀, rfl⟩
  · rw [condDynamicalEntropyBase2_def, Real.sSup_of_not_bddAbove hbdd]

/-- Base-2 unconditional dynamical entropy is unconditionally nonnegative. -/
theorem dynamicalEntropyBase2_nonneg (μ : Measure[m₀] X) (T : G → X → X) (F : ℕ → Finset G) :
    0 ≤ dynamicalEntropyBase2 μ T F :=
  condDynamicalEntropyBase2_nonneg μ T F ⊥

/-- Right-translation invariance `H_{μ,2}(P^{F + c} | m) = H_{μ,2}(P^F | m)` when `T c` preserves
`μ` and `m`. -/
theorem condPartitionEntropySigmaBase2_finpartitionVAddJoin_image_add_right
    [AddSemigroup G] [DecidableEq G]
    {μ : Measure[m₀] X} [IsFiniteMeasure μ] {m : MeasurableSpace X} (hm : m ≤ m₀)
    {T : G → X → X} (hT_add : ∀ a b : G, T a ∘ T b = T (a + b))
    (hT_meas : ∀ a : G, Measurable[m₀, m₀] (T a)) (F : Finset G)
    {P : Finpartition (Set.univ : Set X)} (hP : ∀ A ∈ P.parts, MeasurableSet[m₀] A) (c : G)
    (hμc : @MeasurePreserving X X m₀ m₀ (T c) μ μ) (hmc : m.comap (T c) = m) :
    condPartitionEntropySigmaBase2 μ (finpartitionVAddJoin T (F.image (· + c)) P) m =
      condPartitionEntropySigmaBase2 μ (finpartitionVAddJoin T F P) m := by
  rw [condPartitionEntropySigmaBase2_def, condPartitionEntropySigmaBase2_def,
    ← finpartitionVAddJoin_preimage hT_add F P c]
  conv_lhs => rw [← hmc]
  congr 1
  exact @MeasurePreserving.condPartitionEntropySigma_preimage X X m₀ m m₀ μ μ (T c) hμc _
    (finpartitionVAddJoin T F P)
    (measurableSet_of_mem_finpartitionVAddJoin hT_meas hP (F := F) (P := P)) hm

/-- Følner boundary increment bound: for `F₁ ⊆ F₂`,
`0 ≤ H_{μ,2}(P^{F₂} | m) - H_{μ,2}(P^{F₁} | m) ≤ |F₂ \ F₁| · log₂ |P.parts|`. -/
theorem condPartitionEntropySigmaBase2_finpartitionVAddJoin_sdiff_le [DecidableEq G]
    {μ : Measure[m₀] X} [IsProbabilityMeasure μ] {m : MeasurableSpace X} (hm : m ≤ m₀)
    {T : G → X → X} (hT : ∀ a : G, Measurable[m₀, m₀] (T a))
    {P : Finpartition (Set.univ : Set X)} (hP : ∀ A ∈ P.parts, MeasurableSet[m₀] A)
    {F₁ F₂ : Finset G} (hF : F₁ ⊆ F₂) :
    0 ≤ condPartitionEntropySigmaBase2 μ (finpartitionVAddJoin T F₂ P) m -
        condPartitionEntropySigmaBase2 μ (finpartitionVAddJoin T F₁ P) m ∧
      condPartitionEntropySigmaBase2 μ (finpartitionVAddJoin T F₂ P) m -
        condPartitionEntropySigmaBase2 μ (finpartitionVAddJoin T F₁ P) m ≤
        ((F₂ \ F₁).card : ℝ) * Real.logb 2 P.parts.card := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hmono : condPartitionEntropySigmaBase2 μ (finpartitionVAddJoin T F₁ P) m ≤
      condPartitionEntropySigmaBase2 μ (finpartitionVAddJoin T F₂ P) m :=
    div_le_div_of_nonneg_right (condPartitionEntropySigma_mono_left_of_le hm
      (measurableSet_of_mem_finpartitionVAddJoin hT hP) (finpartitionVAddJoin_anti T P hF))
      hlog2.le
  have hunion : F₂ = F₁ ∪ (F₂ \ F₁) := (Finset.union_sdiff_of_subset hF).symm
  have hsubadd : condPartitionEntropySigmaBase2 μ (finpartitionVAddJoin T F₂ P) m ≤
      condPartitionEntropySigmaBase2 μ (finpartitionVAddJoin T F₁ P) m +
        condPartitionEntropySigmaBase2 μ (finpartitionVAddJoin T (F₂ \ F₁) P) m := by
    have h1 := div_le_div_of_nonneg_right (condPartitionEntropySigma_inf_le_add (μ := μ) hm
      (measurableSet_of_mem_finpartitionVAddJoin hT hP (F := F₁) (P := P))
      (measurableSet_of_mem_finpartitionVAddJoin hT hP (F := F₂ \ F₁) (P := P))) hlog2.le
    rw [← finpartitionVAddJoin_union, ← hunion] at h1
    rw [condPartitionEntropySigmaBase2_def, condPartitionEntropySigmaBase2_def,
      condPartitionEntropySigmaBase2_def, ← add_div]
    exact h1
  have hbd := condPartitionEntropySigmaBase2_finpartitionVAddJoin_le_card_mul_logb
    (μ := μ) hm hT (F₂ \ F₁) hP
  exact ⟨sub_nonneg.mpr hmono, by linarith⟩

end DynamicalDefs

section StrongSubadditivityAndFolner

variable {G X : Type*} {m m₀ : MeasurableSpace X} {μ : Measure[m₀] X}

lemma limsup_le_limsup_add_of_tendsto_zero {u v r : ℕ → ℝ}
    (hu_bdd : Filter.atTop.IsBoundedUnder (· ≥ ·) u)
    (hv_bdd : Filter.atTop.IsBoundedUnder (· ≤ ·) v)
    (hle : ∀ᶠ n in Filter.atTop, u n ≤ v n + r n)
    (hr : Tendsto r Filter.atTop (𝓝 0)) :
    Filter.limsup u Filter.atTop ≤ Filter.limsup v Filter.atTop := by
  refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
  have hlt : Filter.limsup u Filter.atTop ≤ Filter.limsup v Filter.atTop + ε / 2 := by
    refine Filter.limsup_le_of_le hu_bdd.isCoboundedUnder_le ?_
    have hv_ev : ∀ᶠ n in Filter.atTop, v n ≤ Filter.limsup v Filter.atTop + ε / 4 := by
      have hne : {b : ℝ | ∀ᶠ n in Filter.atTop, v n ≤ b}.Nonempty := hv_bdd
      obtain ⟨b, hb_ev, hb_lt⟩ := exists_lt_of_csInf_lt hne (by linarith :
        Filter.limsup v Filter.atTop < Filter.limsup v Filter.atTop + ε / 4)
      exact hb_ev.mono fun n hn ↦ hn.trans hb_lt.le
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hr (ε / 4) (by positivity)
    have hr_ev : ∀ᶠ n in Filter.atTop, r n ≤ ε / 4 :=
      Filter.eventually_atTop.mpr ⟨N, fun n hn ↦ by
        have h0 := hN n hn; rw [Real.dist_eq, sub_zero] at h0
        exact (le_abs_self _).trans h0.le⟩
    filter_upwards [hle, hv_ev, hr_ev] with n h1 h2 h3; linarith
  linarith

lemma limsup_const_mul_of_nonneg {c : ℝ} (hc : 0 ≤ c) {u : ℕ → ℝ}
    (hu_lo : Filter.atTop.IsBoundedUnder (· ≥ ·) u)
    (hu_hi : Filter.atTop.IsBoundedUnder (· ≤ ·) u) :
    Filter.limsup (fun n ↦ c * u n) Filter.atTop = c * Filter.limsup u Filter.atTop := by
  rcases hc.eq_or_lt with rfl | hc_pos
  · simp [Filter.limsup_const]
  · have hgu : Filter.atTop.IsBoundedUnder (· ≤ ·) (fun n ↦ c * u n) :=
      ⟨c * hu_hi.choose, hu_hi.choose_spec.mono fun n hn ↦ mul_le_mul_of_nonneg_left hn hc⟩
    have hgu_lo : Filter.atTop.IsBoundedUnder (· ≥ ·) (fun n ↦ c * u n) :=
      ⟨c * hu_lo.choose, hu_lo.choose_spec.mono fun n hn ↦ mul_le_mul_of_nonneg_left hn hc⟩
    exact ((OrderIso.mulLeft₀ c hc_pos).limsup_apply
      (hu := hu_hi) (hu_co := hu_lo.isCoboundedUnder_le)
      (hgu := hgu) (hgu_co := hgu_lo.isCoboundedUnder_le)).symm

/-- Strong subadditivity of conditional dynamical partition entropy across unions and intersections
of finite subsets of `G`. -/
theorem condPartitionEntropySigmaBase2_finpartitionVAddJoin_union_add_inter_le
    [DecidableEq G] [IsFiniteMeasure μ] (hm : m ≤ m₀) {T : G → X → X}
    (hT : ∀ a : G, Measurable[m₀, m₀] (T a)) {P : Finpartition (Set.univ : Set X)}
    (hP : ∀ A ∈ P.parts, MeasurableSet[m₀] A) (E₁ E₂ : Finset G) :
    condPartitionEntropySigmaBase2 μ (finpartitionVAddJoin T (E₁ ∪ E₂) P) m +
        condPartitionEntropySigmaBase2 μ (finpartitionVAddJoin T (E₁ ∩ E₂) P) m ≤
      condPartitionEntropySigmaBase2 μ (finpartitionVAddJoin T E₁ P) m +
        condPartitionEntropySigmaBase2 μ (finpartitionVAddJoin T E₂ P) m := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  let P₀ := finpartitionVAddJoin T (E₁ ∩ E₂) P
  let P₂ := finpartitionVAddJoin T (E₂ \ E₁) P
  have hE₂ : finpartitionVAddJoin T E₂ P = P₀ ⊓ P₂ := by
    rw [← Finset.sdiff_union_inter E₂ E₁, Finset.union_comm, Finset.inter_comm E₂ E₁,
      finpartitionVAddJoin_union]
  have hE₁₂ : finpartitionVAddJoin T (E₁ ∪ E₂) P = finpartitionVAddJoin T E₁ P ⊓ P₂ := by
    rw [← Finset.union_sdiff_self_eq_union, finpartitionVAddJoin_union]
  have hchain1 := condPartitionEntropySigma_inf_eq_add (μ := μ) hm
    (measurableSet_of_mem_finpartitionVAddJoin hT hP (F := E₁) (P := P))
    (measurableSet_of_mem_finpartitionVAddJoin hT hP (F := E₂ \ E₁) (P := P))
  have hchain2 := condPartitionEntropySigma_inf_eq_add (μ := μ) hm
    (measurableSet_of_mem_finpartitionVAddJoin hT hP (F := E₁ ∩ E₂) (P := P))
    (measurableSet_of_mem_finpartitionVAddJoin hT hP (F := E₂ \ E₁) (P := P))
  have hmE₁ : MeasurableSpace.generateFrom
      ((finpartitionVAddJoin T E₁ P).parts : Set (Set X)) ⊔ m ≤ m₀ :=
    sup_le (MeasurableSpace.generateFrom_le
      (measurableSet_of_mem_finpartitionVAddJoin hT hP)) hm
  have hanti : condPartitionEntropySigma μ P₂
      (MeasurableSpace.generateFrom ((finpartitionVAddJoin T E₁ P).parts : Set (Set X)) ⊔ m) ≤
      condPartitionEntropySigma μ P₂ (MeasurableSpace.generateFrom (P₀.parts : Set (Set X)) ⊔ m) :=
    condPartitionEntropySigma_anti
      (sup_le_sup_right (generateFrom_parts_mono_of_le
        (finpartitionVAddJoin_anti T P inter_subset_left)) m) hmE₁
  rw [condPartitionEntropySigmaBase2_def, condPartitionEntropySigmaBase2_def,
    condPartitionEntropySigmaBase2_def, condPartitionEntropySigmaBase2_def,
    ← add_div, ← add_div, hE₁₂, hE₂]
  exact div_le_div_of_nonneg_right (by linarith) hlog2.le

lemma shearer_finset_le_of_strong_subadditive_local [AddCommGroup G] [DecidableEq G]
    (φ : Finset G → ℝ) (hφ_empty : φ ∅ = 0) (hφ_mono : Monotone φ)
    (hφ_sub : ∀ E₁ E₂ : Finset G, φ (E₁ ∪ E₂) + φ (E₁ ∩ E₂) ≤ φ E₁ + φ E₂)
    {L A E E' : Finset G} (hE' : E' ⊆ E) {M : ℝ}
    (hφ_bound : ∀ g ∈ L, φ (A.image (· + g)) ≤ M)
    (hcov : ∀ x ∈ E', A.card ≤ (L.filter fun g ↦ x ∈ A.image (· + g)).card) :
    (A.card : ℝ) * φ E' ≤ (L.card : ℝ) * M := by
  let U (l : List G) (r : ℕ) : Finset G :=
    E.filter fun x ↦ r ≤ (l.filter fun g ↦ x ∈ A.image (· + g)).length
  have hstep : ∀ l : List G, (∀ g ∈ l, g ∈ L) →
      ∑ r ∈ Finset.Icc 1 A.card, φ (U l r) ≤ (l.length : ℝ) * M := by
    intro l hl
    induction l with
    | nil =>
      have h0 : ∀ r ∈ Finset.Icc 1 A.card, φ (U [] r) = φ ∅ := fun r hr ↦ by
        have hr1 : 1 ≤ r := (mem_Icc.mp hr).1
        congr 1; ext x
        simp only [U, List.filter_nil, List.length_nil]
        exact ⟨fun h ↦ by have := (Finset.mem_filter.mp h).2; omega,
          fun h ↦ absurd h (notMem_empty _)⟩
      rw [Finset.sum_congr rfl h0]
      simp only [hφ_empty, Finset.sum_const, smul_zero, List.length_nil, CharP.cast_eq_zero,
        zero_mul, le_refl]
    | @cons g l ih =>
      have hgL : g ∈ L := hl g List.mem_cons_self
      have hl' : ∀ h ∈ l, h ∈ L := fun h hh ↦ hl h (List.mem_cons_of_mem g hh)
      let B : Finset G := A.image (· + g) ∩ E
      let W (r : ℕ) : Finset G := U l r ∩ B
      have hlen_g (x : G) :
          ((g :: l).filter fun h ↦ x ∈ A.image (· + h)).length =
            (l.filter fun h ↦ x ∈ A.image (· + h)).length +
              if x ∈ A.image (· + g) then 1 else 0 := by
        by_cases hx : x ∈ A.image (· + g) <;>
          simp only [List.filter_cons, decide_eq_true_eq, hx, ↓reduceIte,
            List.length_cons, add_zero]
      have hU_eq (r : ℕ) (hr : 1 ≤ r) : U (g :: l) r = U l r ∪ W (r - 1) := by
        ext x
        by_cases hxE : x ∈ E <;> by_cases hxB : x ∈ A.image (· + g)
        · simp only [U, W, B, Finset.mem_filter, Finset.mem_union, Finset.mem_inter, hlen_g,
            hxE, hxB, true_and, and_true, ↓reduceIte]
          omega
        · simp only [U, W, B, Finset.mem_filter, Finset.mem_union, Finset.mem_inter, hlen_g,
            hxE, hxB, true_and, false_and, and_false, or_false, ↓reduceIte, add_zero]
        · simp only [U, W, B, Finset.mem_filter, Finset.mem_union, Finset.mem_inter, hxE,
            false_and, or_self]
        · simp only [U, W, B, Finset.mem_filter, Finset.mem_union, Finset.mem_inter, hxE,
            false_and, or_self]
      have hU_inter (r : ℕ) (hr : 1 ≤ r) : U l r ∩ W (r - 1) = W r := by
        ext x
        set k := (l.filter fun h ↦ x ∈ A.image (· + h)).length
        by_cases hxE : x ∈ E <;> by_cases hxB : x ∈ A.image (· + g)
        · simp only [W, U, B, Finset.mem_inter, Finset.mem_filter, hxE, hxB, true_and, and_true]
          omega
        · simp only [W, U, B, Finset.mem_inter, Finset.mem_filter, hxE, hxB, true_and,
            false_and, and_false]
        · simp only [W, U, B, Finset.mem_inter, Finset.mem_filter, hxE, false_and]
        · simp only [W, U, B, Finset.mem_inter, Finset.mem_filter, hxE, false_and]
      have htel (r : ℕ) (hr : r ∈ Finset.Icc 1 A.card) :
          φ (U (g :: l) r) + φ (W r) ≤ φ (U l r) + φ (W (r - 1)) := by
        have hr1 : 1 ≤ r := (mem_Icc.mp hr).1
        rw [hU_eq r hr1, ← hU_inter r hr1]
        exact hφ_sub _ _
      have hsum_tel : ∑ r ∈ Finset.Icc 1 A.card, φ (U (g :: l) r) + φ (W A.card) ≤
          ∑ r ∈ Finset.Icc 1 A.card, φ (U l r) + φ (W 0) := by
        rcases Nat.eq_zero_or_pos A.card with hA0 | hApos
        · simp [hA0, W, U]
        · have hsub_sum := Finset.sum_le_sum htel
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at hsub_sum
          have hshift : ∑ r ∈ Finset.Icc 1 A.card, φ (W (r - 1)) =
              ∑ r ∈ Finset.Icc 0 (A.card - 1), φ (W r) := by
            refine Finset.sum_nbij' (fun r ↦ r - 1) (fun r ↦ r + 1) ?_ ?_ ?_ ?_ ?_
            · intro r hr; rw [mem_Icc] at hr ⊢; omega
            · intro r hr; rw [mem_Icc] at hr ⊢; omega
            · intro r hr; rw [mem_Icc] at hr; omega
            · intro r _; omega
            · intro _ _; rfl
          have hIcc_top : Finset.Icc 1 A.card = insert A.card (Finset.Icc 1 (A.card - 1)) := by
            ext r; simp only [mem_Icc, mem_insert]; omega
          have hIcc_bot : Finset.Icc 0 (A.card - 1) = insert 0 (Finset.Icc 1 (A.card - 1)) := by
            ext r; simp only [mem_Icc, mem_insert]; omega
          have hnot_top : A.card ∉ Finset.Icc 1 (A.card - 1) := by simp
          have hnot_bot : (0 : ℕ) ∉ Finset.Icc 1 (A.card - 1) := by simp
          have hW_top : ∑ r ∈ Finset.Icc 1 A.card, φ (W r) =
              φ (W A.card) + ∑ r ∈ Finset.Icc 1 (A.card - 1), φ (W r) := by
            rw [hIcc_top, Finset.sum_insert hnot_top]
          rw [hW_top, hshift, hIcc_bot, Finset.sum_insert hnot_bot] at hsub_sum
          linarith
      have hW_nn : 0 ≤ φ (W A.card) := hφ_empty ▸ hφ_mono (empty_subset _)
      have hW0_le : φ (W 0) ≤ M :=
        (hφ_mono (inter_subset_right.trans inter_subset_left : W 0 ⊆ A.image (· + g))).trans
          (hφ_bound g hgL)
      have hlen : ((g :: l).length : ℝ) * M = (l.length : ℝ) * M + M := by
        simp; ring
      linarith [ih hl']
  have hsub_cov : ∀ r ∈ Finset.Icc 1 A.card, E' ⊆ U L.toList r := by
    intro r hr x hxE'
    simp only [U, Finset.mem_filter]
    refine ⟨hE' hxE', ?_⟩
    have hfilt_eq : (L.toList.filter fun g ↦ x ∈ A.image (· + g)).length =
        (L.filter fun g ↦ x ∈ A.image (· + g)).card := by
      rw [← List.toFinset_card_of_nodup (L.nodup_toList.filter _)]
      congr 1; ext g; simp
    rw [hfilt_eq]
    exact (mem_Icc.mp hr).2.trans (hcov x hxE')
  have hlhs : (A.card : ℝ) * φ E' ≤ ∑ r ∈ Finset.Icc 1 A.card, φ (U L.toList r) := by
    calc (A.card : ℝ) * φ E' = ∑ _ ∈ Finset.Icc 1 A.card, φ E' := by
          rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
      _ ≤ ∑ r ∈ Finset.Icc 1 A.card, φ (U L.toList r) :=
          Finset.sum_le_sum fun r hr ↦ hφ_mono (hsub_cov r hr)
  have hrhs : (L.toList.length : ℝ) * M = (L.card : ℝ) * M := by simp
  linarith [hstep L.toList fun g hg ↦ Finset.mem_toList.mp hg]

private lemma shearer_finset_le_of_strong_subadditive [AddCommGroup G] [DecidableEq G]
    (φ : Finset G → ℝ) (hφ_empty : φ ∅ = 0) (hφ_mono : Monotone φ)
    (hφ_sub : ∀ E₁ E₂ : Finset G, φ (E₁ ∪ E₂) + φ (E₁ ∩ E₂) ≤ φ E₁ + φ E₂)
    (hφ_trans : ∀ (E : Finset G) (c : G), φ (E.image (· + c)) = φ E)
    (A E : Finset G) :
    (A.card : ℝ) * φ E ≤ (((E ×ˢ A).image fun p ↦ p.1 - p.2).card : ℝ) * φ A := by
  let S : Finset G := (E ×ˢ A).image fun p ↦ p.1 - p.2
  refine shearer_finset_le_of_strong_subadditive_local φ hφ_empty hφ_mono hφ_sub
    (L := S) (E := E) (E' := E) Finset.Subset.rfl (M := φ A)
    (fun g _ ↦ (hφ_trans A g).le) fun x hxE ↦ ?_
  have hbij : (S.filter fun g ↦ x ∈ A.image (· + g)) = A.image (fun a ↦ x - a) := by
    ext g
    simp only [S, Finset.mem_filter, Finset.mem_image, mem_product, Prod.exists]
    refine ⟨fun ⟨_, a, ha, hag⟩ ↦ ⟨a, ha, sub_eq_of_eq_add' hag.symm⟩, ?_⟩
    rintro ⟨a, ha, rfl⟩
    exact ⟨⟨x, a, ⟨hxE, ha⟩, rfl⟩, a, ha, add_sub_cancel a x⟩
  rw [hbij, card_image_of_injective _ sub_right_injective]

private lemma tendsto_finset_sum_zero {ι : Type*} (s : Finset ι) (f : ι → ℕ → ℝ)
    (hf : ∀ i ∈ s, Tendsto (f i) Filter.atTop (𝓝 0)) :
    Tendsto (fun n ↦ ∑ i ∈ s, f i n) Filter.atTop (𝓝 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [sum_empty]; exact tendsto_const_nhds
  | @insert i s hi ih =>
    have h1 := (hf i (mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (mem_insert_of_mem hj))
    simpa [sum_insert hi] using h1

private lemma tendsto_sdiff_image_sub_div_of_folner [AddCommGroup G] [DecidableEq G]
    {F : ℕ → Finset G} (hF_ne : ∀ n, (F n).Nonempty)
    (hF_folner : ∀ b : G, Tendsto (fun n ↦ (((F n).image (· + b) \ F n).card : ℝ) / (F n).card)
      Filter.atTop (𝓝 0))
    {A : Finset G} (hA : A.Nonempty) :
    Tendsto (fun n ↦ ((((F n ×ˢ A).image fun p ↦ p.1 - p.2).card : ℝ) / (F n).card))
      Filter.atTop (𝓝 1) := by
  obtain ⟨a₀, ha₀⟩ := hA
  have hle_one : ∀ n, (1 : ℝ) ≤
      (((F n ×ˢ A).image fun p ↦ p.1 - p.2).card : ℝ) / (F n).card := fun n ↦ by
    have hc_pos : (0 : ℝ) < (F n).card := Nat.cast_pos.mpr (hF_ne n).card_pos
    rw [one_le_div hc_pos]
    exact_mod_cast (card_image_of_injective (F n) (sub_left_injective (b := a₀))).symm.le.trans
      (card_le_card fun g hg ↦ by
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hg
        exact Finset.mem_image.mpr ⟨(x, a₀), mem_product.mpr ⟨hx, ha₀⟩, rfl⟩)
  have hle_sum : ∀ n, (((F n ×ˢ A).image fun p ↦ p.1 - p.2).card : ℝ) / (F n).card ≤
      1 + ∑ a ∈ A, (((F n).image (· + (a₀ - a)) \ F n).card : ℝ) / (F n).card := fun n ↦ by
    have hc_pos : (0 : ℝ) < (F n).card := Nat.cast_pos.mpr (hF_ne n).card_pos
    have hsub_cov : ((F n ×ˢ A).image fun p ↦ p.1 - p.2).image (· + a₀) ⊆
        F n ∪ A.biUnion fun a ↦ (F n).image (· + (a₀ - a)) \ F n := by
      intro y hy
      obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp hy
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hg
      obtain ⟨hx, ha⟩ := mem_product.mp hp
      by_cases hyF : p.1 - p.2 + a₀ ∈ F n
      · exact mem_union_left _ hyF
      · refine mem_union_right _ (mem_biUnion.mpr ⟨p.2, ha, mem_sdiff.mpr ⟨?_, hyF⟩⟩)
        exact Finset.mem_image.mpr ⟨p.1, hx, by abel⟩
    have hcard_le : (((F n ×ˢ A).image fun p ↦ p.1 - p.2).card : ℝ) ≤
        (F n).card + ∑ a ∈ A, (((F n).image (· + (a₀ - a)) \ F n).card : ℝ) := by
      have h1 := card_le_card hsub_cov
      rw [card_image_of_injective _ (add_left_injective a₀)] at h1
      have h2 : (F n ∪ A.biUnion fun a ↦ (F n).image (· + (a₀ - a)) \ F n).card ≤
          (F n).card + ∑ a ∈ A, ((F n).image (· + (a₀ - a)) \ F n).card :=
        (card_union_le _ _).trans (Nat.add_le_add_left card_biUnion_le _)
      exact_mod_cast h1.trans h2
    calc (((F n ×ˢ A).image fun p ↦ p.1 - p.2).card : ℝ) / (F n).card
        ≤ ((F n).card + ∑ a ∈ A, (((F n).image (· + (a₀ - a)) \ F n).card : ℝ)) / (F n).card :=
          div_le_div_of_nonneg_right hcard_le hc_pos.le
      _ = 1 + ∑ a ∈ A, (((F n).image (· + (a₀ - a)) \ F n).card : ℝ) / (F n).card := by
          rw [add_div, div_self hc_pos.ne', sum_div]
  have hlim_rhs : Tendsto (fun n ↦
      1 + ∑ a ∈ A, (((F n).image (· + (a₀ - a)) \ F n).card : ℝ) / (F n).card)
      Filter.atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.add
      (tendsto_finset_sum_zero A _ fun a _ ↦ hF_folner (a₀ - a))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim_rhs hle_one hle_sum

lemma tendsto_of_shearer_folner [AddCommGroup G] [DecidableEq G]
    (φ : Finset G → ℝ) (hφ_empty : φ ∅ = 0) (hφ_nn : ∀ E, 0 ≤ φ E)
    (hφ_mono : Monotone φ)
    (hφ_sub : ∀ E₁ E₂ : Finset G, φ (E₁ ∪ E₂) + φ (E₁ ∩ E₂) ≤ φ E₁ + φ E₂)
    (hφ_trans : ∀ (E : Finset G) (c : G), φ (E.image (· + c)) = φ E)
    {F : ℕ → Finset G} (hF_ne : ∀ n, (F n).Nonempty)
    (hF_folner : ∀ b : G, Tendsto (fun n ↦ (((F n).image (· + b) \ F n).card : ℝ) / (F n).card)
      Filter.atTop (𝓝 0)) :
    Tendsto (fun n ↦ φ (F n) / (F n).card) Filter.atTop
      (𝓝 (sInf {h : ℝ | ∃ A : Finset G, A.Nonempty ∧ h = φ A / A.card})) := by
  let S_inf : Set ℝ := {h : ℝ | ∃ A : Finset G, A.Nonempty ∧ h = φ A / A.card}
  have hS_ne : S_inf.Nonempty := ⟨φ (F 0) / (F 0).card, ⟨F 0, hF_ne 0, rfl⟩⟩
  have hS_bdd : BddBelow S_inf :=
    ⟨0, by rintro _ ⟨A, _, rfl⟩; exact div_nonneg (hφ_nn A) (Nat.cast_nonneg _)⟩
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨_, ⟨A, hA, rfl⟩, hA_lt⟩ :=
    exists_lt_of_csInf_lt hS_ne (lt_add_of_pos_right _ (half_pos hε))
  have hA_pos : (0 : ℝ) < A.card := Nat.cast_pos.mpr hA.card_pos
  have hφA_nn : 0 ≤ φ A / A.card := div_nonneg (hφ_nn A) hA_pos.le
  have hlim_S := tendsto_sdiff_image_sub_div_of_folner hF_ne hF_folner hA
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hlim_S
    (ε / (2 * (φ A / A.card + 1))) (by positivity)
  refine ⟨N, fun n hn ↦ ?_⟩
  have hFn_pos : (0 : ℝ) < (F n).card := Nat.cast_pos.mpr (hF_ne n).card_pos
  have hlow : sInf S_inf ≤ φ (F n) / (F n).card := csInf_le hS_bdd ⟨F n, hF_ne n, rfl⟩
  have hsh := shearer_finset_le_of_strong_subadditive φ hφ_empty hφ_mono hφ_sub hφ_trans A (F n)
  have hdiv_sh : φ (F n) / (F n).card ≤
      ((((F n ×ˢ A).image fun p ↦ p.1 - p.2).card : ℝ) / (F n).card) * (φ A / A.card) := by
    have hmul : ((((F n ×ˢ A).image fun p ↦ p.1 - p.2).card : ℝ) / (F n).card) *
        (φ A / A.card) * (F n).card * A.card =
        (((F n ×ˢ A).image fun p ↦ p.1 - p.2).card : ℝ) * φ A := by
      calc ((((F n ×ˢ A).image fun p ↦ p.1 - p.2).card : ℝ) / (F n).card) *
              (φ A / A.card) * (F n).card * A.card
          = ((((F n ×ˢ A).image fun p ↦ p.1 - p.2).card : ℝ) / (F n).card * (F n).card) *
              (φ A / A.card * A.card) := by ring
        _ = (((F n ×ˢ A).image fun p ↦ p.1 - p.2).card : ℝ) * φ A := by
              rw [div_mul_cancel₀ _ hFn_pos.ne', div_mul_cancel₀ _ hA_pos.ne']
    rw [div_le_iff₀ hFn_pos]
    refine le_of_mul_le_mul_right ?_ hA_pos
    linarith [show φ (F n) * A.card = (A.card : ℝ) * φ (F n) by ring]
  have hN_n := hN n hn
  rw [Real.dist_eq] at hN_n
  have hS_le : (((F n ×ˢ A).image fun p ↦ p.1 - p.2).card : ℝ) / (F n).card ≤
      1 + ε / (2 * (φ A / A.card + 1)) := by linarith [(le_abs_self _).trans_lt hN_n]
  have hprod_le : ((((F n ×ˢ A).image fun p ↦ p.1 - p.2).card : ℝ) / (F n).card) *
      (φ A / A.card) < φ A / A.card + ε / 2 := by
    have hid : (1 + ε / (2 * (φ A / A.card + 1))) * (φ A / A.card) =
        φ A / A.card + (ε / 2) * ((φ A / A.card) / (φ A / A.card + 1)) := by field_simp
    calc ((((F n ×ˢ A).image fun p ↦ p.1 - p.2).card : ℝ) / (F n).card) * (φ A / A.card)
        ≤ (1 + ε / (2 * (φ A / A.card + 1))) * (φ A / A.card) :=
          mul_le_mul_of_nonneg_right hS_le hφA_nn
      _ = φ A / A.card + (ε / 2) * ((φ A / A.card) / (φ A / A.card + 1)) := hid
      _ < φ A / A.card + (ε / 2) * 1 := by
          gcongr; rw [div_lt_one (by linarith)]; linarith
      _ = φ A / A.card + ε / 2 := by ring
  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hlow)]
  linarith

/-- Følner convergence of conditional dynamical partition entropy for abelian group actions:
the normalized entropy converges to the infimum over nonempty finite windows. -/
theorem tendsto_condPartitionEntropySigmaBase2_div_of_folner [AddCommGroup G] [DecidableEq G]
    [IsProbabilityMeasure μ] [AddAction G X] [VAddInvariantMeasure G X μ]
    (hm : m ≤ m₀) (hm_inv : ∀ a : G, m.comap (fun x : X ↦ a +ᵥ x) = m)
    (hT_meas : ∀ a : G, Measurable[m₀, m₀] (fun x : X ↦ a +ᵥ x))
    {P : Finpartition (Set.univ : Set X)} (hP : ∀ A ∈ P.parts, MeasurableSet[m₀] A)
    {F : ℕ → Finset G} (hF_ne : ∀ n, (F n).Nonempty)
    (hF_folner : ∀ b : G, Tendsto (fun n ↦ (((F n).image (· + b) \ F n).card : ℝ) / (F n).card)
      Filter.atTop (𝓝 0)) :
    Tendsto (fun n ↦ condPartitionEntropySigmaBase2 μ
        (finpartitionVAddJoin (fun a x ↦ a +ᵥ x) (F n) P) m / (F n).card)
      Filter.atTop (𝓝 (sInf {h : ℝ | ∃ A : Finset G, A.Nonempty ∧
        h = condPartitionEntropySigmaBase2 μ
          (finpartitionVAddJoin (fun a x ↦ a +ᵥ x) A P) m / A.card})) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  let T : G → X → X := fun a x ↦ a +ᵥ x
  have hT_add : ∀ a b : G, T a ∘ T b = T (a + b) := fun a b ↦ funext fun x ↦ (add_vadd a b x).symm
  have hmp : ∀ c : G, MeasurePreserving (T c) μ μ := fun c ↦
    ⟨hT_meas c, Measure.ext fun s hs ↦ by
      rw [Measure.map_apply (hT_meas c) hs, VAddInvariantMeasure.measure_preimage_vadd c hs]⟩
  refine tendsto_of_shearer_folner
    (fun E ↦ condPartitionEntropySigmaBase2 μ (finpartitionVAddJoin T E P) m)
    (by
      rw [finpartitionVAddJoin_empty, condPartitionEntropySigmaBase2_def,
        condPartitionEntropySigma_top_finpartition]; simp)
    (fun E ↦ condPartitionEntropySigmaBase2_nonneg _ _ _)
    (fun E₁ E₂ hE ↦ div_le_div_of_nonneg_right
      (condPartitionEntropySigma_mono_left_of_le hm
        (measurableSet_of_mem_finpartitionVAddJoin hT_meas hP)
        (finpartitionVAddJoin_anti T P hE)) hlog2.le)
    (condPartitionEntropySigmaBase2_finpartitionVAddJoin_union_add_inter_le hm hT_meas hP)
    (fun E c ↦ condPartitionEntropySigmaBase2_finpartitionVAddJoin_image_add_right
      hm hT_add hT_meas E hP c (hmp c) (hm_inv c))
    hF_ne hF_folner

/-- Along a Følner sequence, `condDynamicalPartitionEntropyBase2` equals the infimum of normalized
block entropies over all nonempty finite subsets of `G`. -/
theorem condDynamicalPartitionEntropyBase2_eq_sInf_of_folner [AddCommGroup G] [DecidableEq G]
    [IsProbabilityMeasure μ] [AddAction G X] [VAddInvariantMeasure G X μ]
    (hm : m ≤ m₀) (hm_inv : ∀ a : G, m.comap (fun x : X ↦ a +ᵥ x) = m)
    (hT_meas : ∀ a : G, Measurable[m₀, m₀] (fun x : X ↦ a +ᵥ x))
    {P : Finpartition (Set.univ : Set X)} (hP : ∀ A ∈ P.parts, MeasurableSet[m₀] A)
    {F : ℕ → Finset G} (hF_ne : ∀ n, (F n).Nonempty)
    (hF_folner : ∀ b : G, Tendsto (fun n ↦ (((F n).image (· + b) \ F n).card : ℝ) / (F n).card)
      Filter.atTop (𝓝 0)) :
    condDynamicalPartitionEntropyBase2 μ (fun a x ↦ a +ᵥ x) F P m =
      sInf {h : ℝ | ∃ A : Finset G, A.Nonempty ∧
        h = condPartitionEntropySigmaBase2 μ
          (finpartitionVAddJoin (fun a x ↦ a +ᵥ x) A P) m / A.card} :=
  (tendsto_condPartitionEntropySigmaBase2_div_of_folner
    hm hm_inv hT_meas hP hF_ne hF_folner).limsup_eq

end StrongSubadditivityAndFolner

section GeneratorTheorem

variable {G X : Type*} {m m₀ : MeasurableSpace X} {μ : Measure[m₀] X}

lemma measurable_vadd_of_generateFrom [AddCommGroup G] [AddAction G X]
    {P : Finpartition (Set.univ : Set X)}
    (hP_gen : ⨆ a : G, MeasurableSpace.comap (fun x : X ↦ a +ᵥ x)
      (MeasurableSpace.generateFrom (P.parts : Set (Set X))) = m₀)
    (c : G) : Measurable[m₀, m₀] (fun x : X ↦ c +ᵥ x) := by
  have hle : MeasurableSpace.comap (fun x : X ↦ c +ᵥ x) m₀ ≤ m₀ := by
    rw [← hP_gen, MeasurableSpace.comap_iSup]
    refine iSup_le fun a ↦ ?_
    rw [MeasurableSpace.comap_comp]
    have hcomp : ((fun x : X ↦ a +ᵥ x) ∘ fun x : X ↦ c +ᵥ x) = fun x : X ↦ (a + c) +ᵥ x :=
      funext fun x ↦ (add_vadd a c x).symm
    rw [hcomp]
    exact le_iSup (fun b : G ↦ MeasurableSpace.comap (fun x : X ↦ b +ᵥ x)
      (MeasurableSpace.generateFrom (P.parts : Set (Set X)))) (a + c)
  intro t ht
  exact hle _ ⟨t, ht, rfl⟩

private lemma condPartitionEntropy_bipartition_lt_of_symmDiff_lt [IsProbabilityMeasure μ]
    {B A : Set X} (hB : MeasurableSet[m₀] B) (hA : MeasurableSet[m₀] A)
    {ε δ : ℝ} (hδ_le : δ ≤ ε / 4)
    (hδ_cont : ∀ x : ℝ, 0 ≤ x → x < δ → Real.negMulLog x < ε / 4)
    (hlt : μ (B ∆ A) < ENNReal.ofReal δ) :
    condPartitionEntropy μ (Finpartition.bipartition B) (Finpartition.bipartition A) < ε := by
  classical
  have hreal_lt : μ.real (B ∆ A) < δ := ENNReal.toReal_lt_of_lt_ofReal hlt
  let PB := Finpartition.bipartition B
  let PA := Finpartition.bipartition A
  have hPB_meas : ∀ E ∈ PB.parts, MeasurableSet[m₀] E := fun _ hE ↦
    @Finpartition.measurableSet_of_mem_bipartition X m₀ B _ hB hE
  have hPA_meas : ∀ C ∈ PA.parts, MeasurableSet[m₀] C := fun _ hC ↦
    @Finpartition.measurableSet_of_mem_bipartition X m₀ A _ hA hC
  let term (E C : Set X) : ℝ := μ.real C * Real.negMulLog (μ.real (E ∩ C) / μ.real C)
  have hterm_nn (E C : Set X) : 0 ≤ term E C := mul_nonneg measureReal_nonneg
    (Real.negMulLog_nonneg (div_nonneg measureReal_nonneg measureReal_nonneg)
      (div_le_one_of_le₀ (measureReal_mono (μ := μ) Set.inter_subset_right) measureReal_nonneg))
  have hsum_PA (E : Set X) : ∑ C ∈ PA.parts, term E C ≤ term E A + term E Aᶜ := by
    refine (sum_le_sum_of_subset_of_nonneg
      (Finpartition.parts_bipartition A ▸ erase_subset _ _) fun C _ _ ↦ hterm_nn E C).trans ?_
    by_cases hAA : A = Aᶜ <;> [simp [← hAA, hterm_nn E A]; rw [sum_pair hAA]]
  have hsum_PB : ∑ E ∈ PB.parts, ∑ C ∈ PA.parts, term E C ≤
      (term B A + term Bᶜ A) + (term B Aᶜ + term Bᶜ Aᶜ) := by
    have h1 : ∑ E ∈ PB.parts, ∑ C ∈ PA.parts, term E C ≤
        (∑ C ∈ PA.parts, term B C) + ∑ C ∈ PA.parts, term Bᶜ C := by
      refine (sum_le_sum_of_subset_of_nonneg
        (Finpartition.parts_bipartition B ▸ erase_subset _ _)
        fun E _ _ ↦ sum_nonneg fun C _ ↦ hterm_nn E C).trans ?_
      by_cases hBB : B = Bᶜ
      · simp [← hBB, sum_nonneg fun C _ ↦ hterm_nn B C]
      · rw [sum_pair hBB]
    linarith [hsum_PA B, hsum_PA Bᶜ]
  have hdiag (E C : Set X) (hE : MeasurableSet[m₀] E) : term E C ≤ μ.real (C \ E) := by
    by_cases hC0 : μ.real C = 0
    · simp [term, hC0, measureReal_nonneg]
    · have hratio_nn : 0 ≤ μ.real (E ∩ C) / μ.real C :=
        div_nonneg measureReal_nonneg measureReal_nonneg
      have h1 : term E C ≤ μ.real C * (1 - μ.real (E ∩ C) / μ.real C) :=
        mul_le_mul_of_nonneg_left (Real.negMulLog_le_one_sub_self hratio_nn) measureReal_nonneg
      rw [mul_sub, mul_one, mul_div_cancel₀ _ hC0,
        show μ.real C - μ.real (E ∩ C) = μ.real (C \ E) by
          rw [← measureReal_inter_add_sdiff (μ := μ) hE (s := C), Set.inter_comm,
            add_sub_cancel_left]] at h1
      exact h1
  have hoff (E C : Set X) : term E C ≤ Real.negMulLog (μ.real (E ∩ C)) := by
    by_cases hC0 : μ.real C = 0
    · simp [term, hC0, Real.negMulLog_nonneg measureReal_nonneg
        ((measureReal_mono (μ := μ) (Set.subset_univ _)).trans_eq (by simp [Measure.real]))]
    · have hexp : Real.negMulLog (μ.real (E ∩ C)) =
          (μ.real (E ∩ C) / μ.real C) * Real.negMulLog (μ.real C) + term E C := by
        dsimp only [term]
        conv_lhs => rw [show μ.real (E ∩ C) = μ.real C * (μ.real (E ∩ C) / μ.real C) from
          (mul_div_cancel₀ _ hC0).symm]
        exact Real.negMulLog_mul _ _
      have hr_nn : 0 ≤ μ.real (E ∩ C) / μ.real C :=
        div_nonneg measureReal_nonneg measureReal_nonneg
      have hlogC_nn : 0 ≤ Real.negMulLog (μ.real C) :=
        Real.negMulLog_nonneg measureReal_nonneg
          ((measureReal_mono (μ := μ) (Set.subset_univ C)).trans_eq (by simp [Measure.real]))
      linarith [mul_nonneg hr_nn hlogC_nn]
  have hs1 : A \ B ⊆ B ∆ A := fun _ hx ↦ Or.inr hx
  have hs2 : Aᶜ \ Bᶜ ⊆ B ∆ A := fun _ hx ↦
    Or.inl ⟨not_not.mp hx.2, hx.1⟩
  have hs3 : Bᶜ ∩ A ⊆ B ∆ A := fun _ hx ↦ Or.inr ⟨hx.2, hx.1⟩
  have hs4 : B ∩ Aᶜ ⊆ B ∆ A := fun _ hx ↦ Or.inl hx
  have h1 : term B A < ε / 4 :=
    (hdiag B A hB).trans_lt ((measureReal_mono (μ := μ) hs1).trans_lt (hreal_lt.trans_le hδ_le))
  have h2 : term Bᶜ Aᶜ < ε / 4 := (hdiag Bᶜ Aᶜ hB.compl).trans_lt
    ((measureReal_mono (μ := μ) hs2).trans_lt (hreal_lt.trans_le hδ_le))
  have h3 : term Bᶜ A < ε / 4 := (hoff Bᶜ A).trans_lt
    (hδ_cont _ measureReal_nonneg ((measureReal_mono (μ := μ) hs3).trans_lt hreal_lt))
  have h4 : term B Aᶜ < ε / 4 := (hoff B Aᶜ).trans_lt
    (hδ_cont _ measureReal_nonneg ((measureReal_mono (μ := μ) hs4).trans_lt hreal_lt))
  have heq : condPartitionEntropy μ PB PA = ∑ E ∈ PB.parts, ∑ C ∈ PA.parts, term E C := by
    rw [condPartitionEntropy_def, partitionEntropy_def, partitionEntropy_def,
      Finpartition.parts_inf, Set.bot_eq_empty]
    have hsum_inf : ∑ D ∈ (PB.parts ×ˢ PA.parts |>.image fun ec ↦ ec.1 ∩ ec.2).erase ∅,
        Real.negMulLog (μ.real D) =
        ∑ E ∈ PB.parts, ∑ C ∈ PA.parts, Real.negMulLog (μ.real (E ∩ C)) := by
      have heq' : ((PB.parts ×ˢ PA.parts).image fun ec ↦ ec.1 ∩ ec.2).erase ∅ =
          ((PB.parts ×ˢ PA.parts).filter fun ec ↦ ec.1 ∩ ec.2 ≠ ∅).image
            fun ec ↦ ec.1 ∩ ec.2 := by
        ext D; simp only [mem_erase, Finset.mem_image, mem_filter]
        exact ⟨fun ⟨hD, ec, hec, h⟩ ↦ ⟨ec, ⟨hec, h ▸ hD⟩, h⟩,
          fun ⟨ec, ⟨hec, hne⟩, h⟩ ↦ ⟨h ▸ hne, ec, hec, h⟩⟩
      have hinj : Set.InjOn (fun ec : Set X × Set X ↦ ec.1 ∩ ec.2)
          ↑((PB.parts ×ˢ PA.parts).filter fun ec ↦ ec.1 ∩ ec.2 ≠ ∅) := by
        intro ec₁ h₁ ec₂ h₂ h12
        simp only [mem_coe, mem_filter, mem_product] at h₁ h₂
        by_contra hne
        have hdisj : Disjoint (ec₁.1 ∩ ec₁.2) (ec₂.1 ∩ ec₂.2) := by
          rcases ne_or_eq ec₁.1 ec₂.1 with h1 | h1
          · exact (PB.disjoint h₁.1.1 h₂.1.1 h1).mono
              Set.inter_subset_left Set.inter_subset_left
          · exact (PA.disjoint h₁.1.2 h₂.1.2 fun h2 ↦ hne (Prod.ext h1 h2)).mono
              Set.inter_subset_right Set.inter_subset_right
        have h12' : ec₁.1 ∩ ec₁.2 = ec₂.1 ∩ ec₂.2 := h12
        rw [← h12'] at hdisj
        exact h₁.2 (Set.bot_eq_empty ▸ disjoint_self.mp hdisj)
      rw [heq', sum_image hinj, ← sum_product',
        ← sum_filter_add_sum_filter_not (PB.parts ×ˢ PA.parts) (fun ec ↦ ec.1 ∩ ec.2 ≠ ∅),
        sum_eq_zero (s := (PB.parts ×ˢ PA.parts).filter fun ec ↦ ¬ec.1 ∩ ec.2 ≠ ∅)
          (fun ec hec ↦ by rw [Classical.not_not.mp (mem_filter.mp hec).2, measureReal_empty,
            Real.negMulLog_zero]),
        add_zero]
    rw [hsum_inf, sum_comm]
    have hsum_P (C : Set X) (hC : C ∈ PA.parts) : ∑ E ∈ PB.parts, μ.real (E ∩ C) = μ.real C := by
      conv_rhs => rw [← show (⋃ E ∈ PB.parts, E ∩ C) = C from
        Set.Subset.antisymm (Set.iUnion₂_subset fun _ _ ↦ Set.inter_subset_right)
          fun x hxC ↦ by
            have hsup : (⋃ E ∈ PB.parts, E) = Set.univ := by
              simpa [Finset.sup_id_set_eq_sUnion] using PB.sup_parts
            obtain ⟨E, hE, hxE⟩ := Set.mem_iUnion₂.mp (hsup.symm ▸ Set.mem_univ x)
            exact Set.mem_iUnion₂.mpr ⟨E, hE, hxE, hxC⟩]
      exact (measureReal_biUnion_finset (μ := μ) (f := fun E ↦ E ∩ C)
        (fun _ h₁ _ h₂ hne ↦ (PB.disjoint h₁ h₂ hne).mono Set.inter_subset_left
          Set.inter_subset_left) (fun E hE ↦ (hPB_meas E hE).inter (hPA_meas C hC))).symm
    have hcol (C : Set X) (hC : C ∈ PA.parts) :
        ∑ E ∈ PB.parts, Real.negMulLog (μ.real (E ∩ C)) =
          Real.negMulLog (μ.real C) + ∑ E ∈ PB.parts, term E C := by
      by_cases hC0 : μ.real C = 0
      · rw [sum_eq_zero fun E _ ↦ by rw [le_antisymm ((measureReal_mono (μ := μ)
            Set.inter_subset_right).trans_eq hC0) measureReal_nonneg, Real.negMulLog_zero],
          hC0, Real.negMulLog_zero, zero_add, sum_eq_zero fun _ _ ↦ by simp [term, hC0]]
      · have hexp (E : Set X) (_ : E ∈ PB.parts) :
            Real.negMulLog (μ.real (E ∩ C)) =
              (μ.real (E ∩ C) / μ.real C) * Real.negMulLog (μ.real C) + term E C := by
          dsimp only [term]
          conv_lhs => rw [show μ.real (E ∩ C) = μ.real C * (μ.real (E ∩ C) / μ.real C) from
            (mul_div_cancel₀ _ hC0).symm]
          exact Real.negMulLog_mul _ _
        rw [sum_congr rfl hexp, sum_add_distrib, ← sum_mul, ← sum_div, hsum_P C hC,
          div_self hC0, one_mul]
    rw [sum_congr rfl hcol, sum_add_distrib, add_sub_cancel_left, sum_comm]
  linarith

private lemma exists_finset_condPartitionEntropySigmaBase2_lt_of_generates [AddCommGroup G]
    [IsProbabilityMeasure μ] [AddAction G X] (hm : m ≤ m₀)
    {P : Finpartition (Set.univ : Set X)} (hP : ∀ A ∈ P.parts, MeasurableSet[m₀] A)
    (hP_gen : ⨆ a : G, MeasurableSpace.comap (fun x : X ↦ a +ᵥ x)
      (MeasurableSpace.generateFrom (P.parts : Set (Set X))) = m₀)
    {Q : Finpartition (Set.univ : Set X)} (hQ : ∀ B ∈ Q.parts, MeasurableSet[m₀] B)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ K : Finset G, condPartitionEntropySigmaBase2 μ Q
      (MeasurableSpace.generateFrom ((finpartitionVAddJoin (fun a x ↦ a +ᵥ x) K P).parts :
        Set (Set X)) ⊔ m) ≤ ε := by
  classical
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  let T : G → X → X := fun a x ↦ a +ᵥ x
  have hT_meas : ∀ a : G, Measurable[m₀, m₀] (T a) := measurable_vadd_of_generateFrom hP_gen
  let mGen (K : Finset G) : MeasurableSpace X :=
    MeasurableSpace.generateFrom ((finpartitionVAddJoin T K P).parts : Set (Set X))
  have hmGen_le (K : Finset G) : mGen K ≤ m₀ :=
    MeasurableSpace.generateFrom_le fun B hB ↦
      measurableSet_of_mem_finpartitionVAddJoin hT_meas hP B hB
  have hmGen_mono : Monotone mGen := fun _ _ hK ↦
    generateFrom_parts_mono_of_le (finpartitionVAddJoin_anti T P hK)
  let C : Set (Set X) := {A : Set X | ∃ K : Finset G, MeasurableSet[mGen K] A}
  have hop {op : Set X → Set X → Set X}
      (h : ∀ K s t, MeasurableSet[mGen K] s → MeasurableSet[mGen K] t →
        MeasurableSet[mGen K] (op s t)) ⦃s t : Set X⦄ (hs : s ∈ C) (ht : t ∈ C) : op s t ∈ C := by
    obtain ⟨K₁, hs₁⟩ := hs; obtain ⟨K₂, ht₂⟩ := ht
    exact ⟨K₁ ∪ K₂, h _ _ _ (hmGen_mono subset_union_left s hs₁)
      (hmGen_mono subset_union_right t ht₂)⟩
  have hC_ring : IsSetRing C :=
    { empty_mem := ⟨∅, @MeasurableSet.empty X (mGen ∅)⟩
      union_mem := hop fun _ _ _ ↦ @MeasurableSet.union X _ _ _
      sdiff_mem := hop fun _ _ _ ↦ @MeasurableSet.diff X _ _ _ }
  have hC_cov : ∃ D : Set (Set X), D.Countable ∧ D ⊆ C ∧ μ (⋃₀ D)ᶜ = 0 :=
    ⟨{Set.univ}, Set.countable_singleton _, Set.singleton_subset_iff.mpr
      ⟨∅, @MeasurableSet.univ X (mGen ∅)⟩, by simp⟩
  have hm₀_C : m₀ = MeasurableSpace.generateFrom C := by
    refine le_antisymm ?_
      (MeasurableSpace.generateFrom_le fun A ⟨K, hAK⟩ ↦ hmGen_le K A hAK)
    rw [← hP_gen]
    refine iSup_le fun a ↦ ?_
    have h1 := generateFrom_finpartitionVAddJoin_eq_iSup T {a} P
    simp only [mem_singleton, iSup_iSup_eq_left] at h1
    rw [← h1]
    exact MeasurableSpace.generateFrom_le fun A hA ↦
      MeasurableSpace.measurableSet_generateFrom
        ⟨{a}, MeasurableSpace.measurableSet_generateFrom hA⟩
  have happrox_all : ∀ δ : ℝ, 0 < δ → ∀ B ∈ Q.parts, ∃ K : Finset G, ∃ A : Set X,
      MeasurableSet[mGen K] A ∧ μ (B ∆ A) < ENNReal.ofReal δ := by
    intro δ hδ B hB
    obtain ⟨A, ⟨K, hAK⟩, hBA⟩ := exists_measure_symmDiff_lt_of_generateFrom_isSetRing
      hC_ring hC_cov hm₀_C (hQ B hB) (ENNReal.ofReal_pos.mpr hδ)
    exact ⟨K, A, hAK, by rwa [symmDiff_comm]⟩
  have huniv : (Set.univ : Set X) ≠ ⊥ := fun h ↦
    one_ne_zero ((measure_univ (μ := μ)).symm.trans
      (by rw [h, Set.bot_eq_empty, measure_empty]))
  have hcard_pos : (0 : ℝ) < Q.parts.card :=
    Nat.cast_pos.mpr (Q.parts_nonempty huniv).card_pos
  let ε' : ℝ := (ε * Real.log 2) / (Q.parts.card : ℝ)
  have hε' : 0 < ε' := div_pos (mul_pos hε hlog2) hcard_pos
  obtain ⟨δ₁, hδ₁, hη⟩ := Metric.continuousAt_iff.mp
    (Real.continuous_negMulLog.continuousAt (x := 0)) (ε' / 4) (by positivity)
  let δ : ℝ := min (ε' / 4) δ₁
  have hδ : 0 < δ := lt_min (by positivity) hδ₁
  choose KB AB hAB_meas hAB_lt using fun B : Q.parts ↦ happrox_all δ hδ B.1 B.2
  let K : Finset G := Finset.univ.biUnion KB
  refine ⟨K, ?_⟩
  have hanti : condPartitionEntropySigma μ Q (mGen K ⊔ m) ≤
      condPartitionEntropySigma μ Q (mGen K) :=
    condPartitionEntropySigma_anti le_sup_left (sup_le (hmGen_le K) hm)
  have hlt_K : condPartitionEntropySigma μ Q (mGen K) < ε * Real.log 2 := by
    rw [condPartitionEntropySigma_def, ← sum_coe_sort Q.parts]
    let _ : Nonempty Q.parts := Finset.Nonempty.coe_sort (Q.parts_nonempty huniv)
    refine (sum_lt_sum_of_nonempty (g := fun _ : Q.parts ↦ ε') univ_nonempty
      fun B _ ↦ ?_).trans_eq ?_
    · let PB := Finpartition.bipartition B.1
      have hPB_meas : ∀ E ∈ PB.parts, MeasurableSet[m₀] E := fun _ hE ↦
        @Finpartition.measurableSet_of_mem_bipartition X m₀ B.1 _ (hQ B.1 B.2) hE
      have hB_mem : B.1 ∈ PB.parts := Finpartition.mem_bipartition_of_ne_bot (Q.ne_bot B.2)
      have hle_PB : ∫ ω, Real.negMulLog (μ[B.1.indicator (fun _ ↦ (1 : ℝ)) | mGen K] ω) ∂μ ≤
          condPartitionEntropySigma μ PB (mGen K) := by
        rw [condPartitionEntropySigma_def]
        refine Finset.single_le_sum (f := fun E ↦
          ∫ ω, Real.negMulLog (μ[E.indicator (fun _ ↦ (1 : ℝ)) | mGen K] ω) ∂μ)
          (fun E _ ↦ integral_nonneg_of_ae (μ := μ) ?_) hB_mem
        have h0 : 0 ≤ᵐ[μ] μ[E.indicator (fun _ ↦ (1 : ℝ)) | mGen K] :=
          condExp_nonneg (Eventually.of_forall fun _ ↦
            Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)
        have h1 : ∀ᵐ ω ∂μ, μ[E.indicator (fun _ ↦ (1 : ℝ)) | mGen K] ω ≤ 1 :=
          condExp_le_nonneg_const zero_le_one (Eventually.of_forall fun ω ↦ by
            by_cases hω : ω ∈ E <;> simp [hω])
        filter_upwards [h0, h1] with ω hω0 hω1
        exact Real.negMulLog_nonneg hω0 hω1
      have hAB_K : MeasurableSet[mGen K] (AB B) :=
        hmGen_mono (subset_biUnion_of_mem KB (mem_univ B)) _ (hAB_meas B)
      let PA := Finpartition.bipartition (AB B)
      have hPA_meas : ∀ C ∈ PA.parts, MeasurableSet[m₀] C := fun _ hC ↦
        hmGen_le K _ (@Finpartition.measurableSet_of_mem_bipartition X (mGen K) (AB B) _ hAB_K hC)
      have hPA_le : MeasurableSpace.generateFrom (PA.parts : Set (Set X)) ≤ mGen K :=
        MeasurableSpace.generateFrom_le fun _ hC ↦
          @Finpartition.measurableSet_of_mem_bipartition X (mGen K) (AB B) _ hAB_K hC
      have hanti' := condPartitionEntropySigma_anti (μ := μ) (P := PB) hPA_le (hmGen_le K)
      rw [condPartitionEntropySigma_generateFrom_parts hPB_meas hPA_meas] at hanti'
      have hlt_bi := condPartitionEntropy_bipartition_lt_of_symmDiff_lt
        (hQ B.1 B.2) (hmGen_le K _ hAB_K) (min_le_left _ _)
        (fun x hx0 hxδ ↦ by
          have hd := hη (x := x) (by
            rw [Real.dist_eq, sub_zero, abs_of_nonneg hx0]; exact hxδ.trans_le (min_le_right _ _))
          rw [Real.dist_eq, Real.negMulLog_zero, sub_zero] at hd
          exact (le_abs_self _).trans_lt hd)
        (hAB_lt B)
      exact lt_of_le_of_lt hle_PB (hanti'.trans_lt hlt_bi)
    · rw [sum_const, card_univ, Fintype.card_coe, nsmul_eq_mul, mul_div_cancel₀ _ hcard_pos.ne']
  rw [condPartitionEntropySigmaBase2_def, div_le_iff₀ hlog2]
  exact hanti.trans hlt_K.le

lemma condDynamicalPartitionEntropyBase2_le_of_generates [AddCommGroup G] [DecidableEq G]
    [IsProbabilityMeasure μ] [AddAction G X] [VAddInvariantMeasure G X μ]
    (hm : m ≤ m₀) (hm_inv : ∀ a : G, m.comap (fun x : X ↦ a +ᵥ x) = m)
    {F : ℕ → Finset G} (hF_ne : ∀ n, (F n).Nonempty)
    (hF_folner : ∀ b : G, Tendsto (fun n ↦ (((F n).image (· + b) \ F n).card : ℝ) / (F n).card)
      Filter.atTop (𝓝 0))
    {P : Finpartition (Set.univ : Set X)} (hP : ∀ A ∈ P.parts, MeasurableSet[m₀] A)
    (hP_gen : ⨆ a : G, MeasurableSpace.comap (fun x : X ↦ a +ᵥ x)
      (MeasurableSpace.generateFrom (P.parts : Set (Set X))) = m₀)
    {Q : Finpartition (Set.univ : Set X)} (hQ : ∀ B ∈ Q.parts, MeasurableSet[m₀] B) :
    condDynamicalPartitionEntropyBase2 μ (fun a x ↦ a +ᵥ x) F Q m ≤
      condDynamicalPartitionEntropyBase2 μ (fun a x ↦ a +ᵥ x) F P m := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  let T : G → X → X := fun a x ↦ a +ᵥ x
  have hT_add : ∀ a b : G, T a ∘ T b = T (a + b) := fun a b ↦ funext fun x ↦ (add_vadd a b x).symm
  have hT_meas : ∀ a : G, Measurable[m₀, m₀] (T a) := measurable_vadd_of_generateFrom hP_gen
  have hmp : ∀ c : G, MeasurePreserving (T c) μ μ := fun c ↦
    ⟨hT_meas c, Measure.ext fun s hs ↦ by
      rw [Measure.map_apply (hT_meas c) hs, VAddInvariantMeasure.measure_preimage_vadd c hs]⟩
  refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
  obtain ⟨K, hK_eps⟩ := exists_finset_condPartitionEntropySigmaBase2_lt_of_generates
    (μ := μ) hm hP hP_gen hQ (half_pos hε)
  let mGenK : MeasurableSpace X :=
    MeasurableSpace.generateFrom ((finpartitionVAddJoin T K P).parts : Set (Set X))
  have hmGenK_le : mGenK ≤ m₀ :=
    MeasurableSpace.generateFrom_le fun B hB ↦
      measurableSet_of_mem_finpartitionVAddJoin hT_meas hP B hB
  have hstep_n : ∀ n : ℕ,
      condPartitionEntropySigmaBase2 μ (finpartitionVAddJoin T (F n) Q) m / (F n).card ≤
        condPartitionEntropySigmaBase2 μ (finpartitionVAddJoin T (F n) P) m / (F n).card +
          (∑ b ∈ K, (((F n).image (· + b) \ F n).card : ℝ) / (F n).card) *
            Real.logb 2 P.parts.card + ε / 2 := by
    intro n
    have hFn_pos : (0 : ℝ) < (F n).card := Nat.cast_pos.mpr (hF_ne n).card_pos
    let FnK : Finset G := F n ∪ ((F n ×ˢ K).image fun p ↦ p.1 + p.2)
    have hFn_sub : F n ⊆ FnK := Finset.subset_union_left
    have hQ_le_inf : condPartitionEntropySigmaBase2 μ (finpartitionVAddJoin T (F n) Q) m ≤
        condPartitionEntropySigmaBase2 μ (finpartitionVAddJoin T FnK P) m +
          condPartitionEntropySigmaBase2 μ (finpartitionVAddJoin T (F n) Q)
            (MeasurableSpace.generateFrom ((finpartitionVAddJoin T FnK P).parts : Set (Set X)) ⊔
              m) := by
      have hInf_meas : ∀ A ∈ (finpartitionVAddJoin T (F n) Q ⊓ finpartitionVAddJoin T FnK P).parts,
          MeasurableSet[m₀] A := fun A hA ↦ by
        rw [Finpartition.parts_inf, Finset.mem_erase, Finset.mem_image] at hA
        obtain ⟨_, ⟨E, C⟩, hEC, rfl⟩ := hA
        obtain ⟨hE, hC⟩ := Finset.mem_product.mp hEC
        exact @MeasurableSet.inter X m₀ _ _
          (measurableSet_of_mem_finpartitionVAddJoin hT_meas hQ E hE)
          (measurableSet_of_mem_finpartitionVAddJoin hT_meas hP C hC)
      have hmono := div_le_div_of_nonneg_right
        (condPartitionEntropySigma_mono_left_of_le (μ := μ) hm hInf_meas
          (inf_le_left : finpartitionVAddJoin T (F n) Q ⊓ finpartitionVAddJoin T FnK P ≤
            finpartitionVAddJoin T (F n) Q)) hlog2.le
      have hchain := div_le_div_of_nonneg_right (condPartitionEntropySigma_inf_eq_add (μ := μ) hm
        (measurableSet_of_mem_finpartitionVAddJoin hT_meas hP (F := FnK) (P := P))
        (measurableSet_of_mem_finpartitionVAddJoin hT_meas hQ (F := F n) (P := Q))).le hlog2.le
      rw [inf_comm] at hmono
      rw [condPartitionEntropySigmaBase2_def, condPartitionEntropySigmaBase2_def,
        condPartitionEntropySigmaBase2_def, ← add_div]
      linarith
    have hcond_le : condPartitionEntropySigmaBase2 μ (finpartitionVAddJoin T (F n) Q)
        (MeasurableSpace.generateFrom ((finpartitionVAddJoin T FnK P).parts : Set (Set X)) ⊔ m) ≤
        ((F n).card : ℝ) * (ε / 2) := by
      let mCond := MeasurableSpace.generateFrom
        ((finpartitionVAddJoin T FnK P).parts : Set (Set X)) ⊔ m
      have hmCond_le : mCond ≤ m₀ := sup_le (MeasurableSpace.generateFrom_le fun B hB ↦
        measurableSet_of_mem_finpartitionVAddJoin hT_meas hP B hB) hm
      have hsum_F : ∀ E : Finset G,
          condPartitionEntropySigmaBase2 μ (finpartitionVAddJoin T E Q) mCond ≤
            ∑ a ∈ E, condPartitionEntropySigmaBase2 μ (Q.preimage (T a)) mCond := by
        intro E
        induction E using Finset.induction_on with
        | empty =>
          rw [finpartitionVAddJoin_empty, condPartitionEntropySigmaBase2_def,
            condPartitionEntropySigma_top_finpartition]; simp
        | @insert a E ha ih =>
          rw [finpartitionVAddJoin_insert, sum_insert ha]
          have hsub := div_le_div_of_nonneg_right
            (condPartitionEntropySigma_inf_le_add (μ := μ) hmCond_le
              (fun _ hA ↦ @Finpartition.measurableSet_of_mem_preimage X X m₀ m₀ Q hQ (T a)
                (hT_meas a) _ hA)
              (measurableSet_of_mem_finpartitionVAddJoin hT_meas hQ (F := E) (P := Q))) hlog2.le
          change condPartitionEntropySigma μ (Q.preimage (T a) ⊓ finpartitionVAddJoin T E Q) mCond /
              Real.log 2 ≤
            condPartitionEntropySigma μ (Q.preimage (T a)) mCond / Real.log 2 +
              ∑ x ∈ E, condPartitionEntropySigmaBase2 μ (Q.preimage (T x)) mCond
          change condPartitionEntropySigmaBase2 μ (finpartitionVAddJoin T E Q) mCond ≤
              ∑ x ∈ E, condPartitionEntropySigmaBase2 μ (Q.preimage (T x)) mCond at ih
          rw [condPartitionEntropySigmaBase2_def] at ih
          rw [add_div] at hsub
          linarith
      refine (hsum_F (F n)).trans ?_
      have hterm_a : ∀ a ∈ F n,
          condPartitionEntropySigmaBase2 μ (Q.preimage (T a)) mCond ≤ ε / 2 := by
        intro a ha
        have hsub_a : K.image (· + a) ⊆ FnK := by
          intro g hg
          obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hg
          exact Finset.mem_union_right _
            (Finset.mem_image.mpr ⟨(a, b), mem_product.mpr ⟨ha, hb⟩, add_comm a b⟩)
        have hm_le_a : (mGenK ⊔ m).comap (T a) ≤ mCond := by
          rw [MeasurableSpace.comap_sup, hm_inv a]
          refine sup_le_sup_right ?_ m
          dsimp only [mGenK]
          rw [← generateFrom_parts_preimage, finpartitionVAddJoin_preimage hT_add K P a]
          exact generateFrom_parts_mono_of_le (finpartitionVAddJoin_anti T P hsub_a)
        have hanti_a := div_le_div_of_nonneg_right
          (condPartitionEntropySigma_anti (μ := μ) (P := Q.preimage (T a)) hm_le_a hmCond_le)
          hlog2.le
        have hpre_a : condPartitionEntropySigmaBase2 μ (Q.preimage (T a))
            ((mGenK ⊔ m).comap (T a)) = condPartitionEntropySigmaBase2 μ Q (mGenK ⊔ m) := by
          rw [condPartitionEntropySigmaBase2_def, condPartitionEntropySigmaBase2_def]
          congr 1
          exact @MeasurePreserving.condPartitionEntropySigma_preimage X X m₀ (mGenK ⊔ m) m₀ μ μ
            (T a) (hmp a) inferInstance Q hQ (sup_le hmGenK_le hm)
        rw [condPartitionEntropySigmaBase2_def] at hpre_a ⊢
        have hK_eps' : condPartitionEntropySigmaBase2 μ Q (mGenK ⊔ m) ≤ ε / 2 := hK_eps
        rw [condPartitionEntropySigmaBase2_def] at hK_eps'
        linarith
      exact (sum_le_sum hterm_a).trans_eq (by simp)
    have hbdry := (condPartitionEntropySigmaBase2_finpartitionVAddJoin_sdiff_le (μ := μ)
      hm hT_meas hP hFn_sub).2
    have hsdiff_sub : FnK \ F n ⊆ K.biUnion fun b ↦ (F n).image (· + b) \ F n := by
      intro g hg
      obtain ⟨hgFnK, hgFn⟩ := mem_sdiff.mp hg
      rcases Finset.mem_union.mp hgFnK with hgFn' | hgImg
      · exact absurd hgFn' hgFn
      · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hgImg
        obtain ⟨ha, hb⟩ := mem_product.mp hp
        exact mem_biUnion.mpr ⟨p.2, hb, mem_sdiff.mpr
          ⟨Finset.mem_image.mpr ⟨p.1, ha, rfl⟩, hgFn⟩⟩
    have hcard_sdiff : ((FnK \ F n).card : ℝ) ≤
        ∑ b ∈ K, (((F n).image (· + b) \ F n).card : ℝ) := by
      exact_mod_cast (card_le_card hsdiff_sub).trans card_biUnion_le
    have hlog_nn : 0 ≤ Real.logb 2 P.parts.card := by
      have huniv : (Set.univ : Set X) ≠ ⊥ := fun h ↦
        one_ne_zero
          ((measure_univ (μ := μ)).symm.trans (by rw [h, Set.bot_eq_empty, measure_empty]))
      exact Real.logb_nonneg one_lt_two (by exact_mod_cast (P.parts_nonempty huniv).card_pos)
    have hFnK_le : condPartitionEntropySigmaBase2 μ (finpartitionVAddJoin T FnK P) m ≤
        condPartitionEntropySigmaBase2 μ (finpartitionVAddJoin T (F n) P) m +
          (∑ b ∈ K, (((F n).image (· + b) \ F n).card : ℝ)) * Real.logb 2 P.parts.card := by
      linarith [mul_le_mul_of_nonneg_right hcard_sdiff hlog_nn]
    calc condPartitionEntropySigmaBase2 μ (finpartitionVAddJoin T (F n) Q) m / (F n).card
        ≤ (condPartitionEntropySigmaBase2 μ (finpartitionVAddJoin T (F n) P) m +
            (∑ b ∈ K, (((F n).image (· + b) \ F n).card : ℝ)) * Real.logb 2 P.parts.card +
            (F n).card * (ε / 2)) / (F n).card :=
          div_le_div_of_nonneg_right (by linarith) hFn_pos.le
      _ = condPartitionEntropySigmaBase2 μ (finpartitionVAddJoin T (F n) P) m / (F n).card +
            (∑ b ∈ K, (((F n).image (· + b) \ F n).card : ℝ) / (F n).card) *
              Real.logb 2 P.parts.card + ε / 2 := by
          rw [add_div, add_div, mul_div_right_comm, sum_div, mul_div_cancel_left₀ _ hFn_pos.ne']
  have hlim_err : Tendsto (fun n ↦
      (∑ b ∈ K, (((F n).image (· + b) \ F n).card : ℝ) / (F n).card) *
        Real.logb 2 P.parts.card) Filter.atTop (𝓝 0) := by
    simpa using (tendsto_finset_sum_zero K _ fun b _ ↦ hF_folner b).mul_const
      (Real.logb 2 P.parts.card)
  have hP_hi := isBoundedUnder_le_condPartitionEntropySigmaBase2_div (μ := μ) hm hT_meas F hP
  have hP_lo := isBoundedUnder_ge_condPartitionEntropySigmaBase2_div μ T F P m
  have hP_shift_hi : Filter.atTop.IsBoundedUnder (· ≤ ·) (fun n ↦
      condPartitionEntropySigmaBase2 μ (finpartitionVAddJoin T (F n) P) m / (F n).card +
        ε / 2) := by
    obtain ⟨M, hM⟩ := hP_hi
    refine ⟨M + ε / 2, Filter.eventually_map.mpr ?_⟩
    filter_upwards [Filter.eventually_map.mp hM] with n hn
    linarith
  have hP_shift_lo : Filter.atTop.IsBoundedUnder (· ≥ ·) (fun n ↦
      condPartitionEntropySigmaBase2 μ (finpartitionVAddJoin T (F n) P) m / (F n).card +
        ε / 2) := by
    obtain ⟨M, hM⟩ := hP_lo
    refine ⟨M + ε / 2, Filter.eventually_map.mpr ?_⟩
    filter_upwards [Filter.eventually_map.mp hM] with n hn
    linarith
  have hlim_le' : Filter.limsup (fun n ↦
      condPartitionEntropySigmaBase2 μ (finpartitionVAddJoin T (F n) Q) m / (F n).card)
      Filter.atTop ≤
      Filter.limsup (fun n ↦
        condPartitionEntropySigmaBase2 μ (finpartitionVAddJoin T (F n) P) m / (F n).card + ε / 2)
        Filter.atTop :=
    limsup_le_limsup_add_of_tendsto_zero
      (isBoundedUnder_ge_condPartitionEntropySigmaBase2_div μ T F Q m)
      hP_shift_hi
      (Filter.Eventually.of_forall
        (p := fun n : ℕ ↦
          condPartitionEntropySigmaBase2 μ (finpartitionVAddJoin T (F n) Q) m / (F n).card ≤
            condPartitionEntropySigmaBase2 μ (finpartitionVAddJoin T (F n) P) m / (F n).card +
              ε / 2 +
              (∑ b ∈ K, (((F n).image (· + b) \ F n).card : ℝ) / (F n).card) *
                Real.logb 2 P.parts.card)
        fun n ↦ by linarith [hstep_n n])
      hlim_err
  have hshift_limsup : Filter.limsup (fun n ↦
      condPartitionEntropySigmaBase2 μ (finpartitionVAddJoin T (F n) P) m / (F n).card + ε / 2)
      Filter.atTop =
      Filter.limsup (fun n ↦
        condPartitionEntropySigmaBase2 μ (finpartitionVAddJoin T (F n) P) m / (F n).card)
        Filter.atTop + ε / 2 :=
    ((OrderIso.addRight (ε / 2)).limsup_apply (hu := hP_hi)
      (hu_co := hP_lo.isCoboundedUnder_le)
      (hgu := hP_shift_hi)
      (hgu_co := hP_shift_lo.isCoboundedUnder_le)).symm
  rw [hshift_limsup] at hlim_le'
  change condDynamicalPartitionEntropyBase2 μ T F Q m ≤
    condDynamicalPartitionEntropyBase2 μ T F P m + ε / 2 at hlim_le'
  change condDynamicalPartitionEntropyBase2 μ T F Q m <
    condDynamicalPartitionEntropyBase2 μ T F P m + ε
  linarith [half_lt_self hε]

/-- Whenever `P` generates `m₀` under the `G`-action, the set of conditional dynamical partition
entropies over finite `m₀`-measurable partitions is bounded above. -/
theorem bddAbove_condDynamicalPartitionEntropyBase2_of_generates [AddCommGroup G] [DecidableEq G]
    [IsProbabilityMeasure μ] [AddAction G X] [VAddInvariantMeasure G X μ]
    (hm : m ≤ m₀) (hm_inv : ∀ a : G, m.comap (fun x : X ↦ a +ᵥ x) = m)
    {F : ℕ → Finset G} (hF_ne : ∀ n, (F n).Nonempty)
    (hF_folner : ∀ b : G, Tendsto (fun n ↦ (((F n).image (· + b) \ F n).card : ℝ) / (F n).card)
      Filter.atTop (𝓝 0))
    {P : Finpartition (Set.univ : Set X)} (hP : ∀ A ∈ P.parts, MeasurableSet[m₀] A)
    (hP_gen : ⨆ a : G, MeasurableSpace.comap (fun x : X ↦ a +ᵥ x)
      (MeasurableSpace.generateFrom (P.parts : Set (Set X))) = m₀) :
    BddAbove {h : ℝ | ∃ Q : Finpartition (Set.univ : Set X),
      (∀ A ∈ Q.parts, MeasurableSet[m₀] A) ∧
      h = condDynamicalPartitionEntropyBase2 μ (fun a x ↦ a +ᵥ x) F Q m} :=
  ⟨condDynamicalPartitionEntropyBase2 μ (fun a x ↦ a +ᵥ x) F P m, by
    rintro _ ⟨Q, hQ, rfl⟩
    exact condDynamicalPartitionEntropyBase2_le_of_generates
      hm hm_inv hF_ne hF_folner hP hP_gen hQ⟩

/-- **Generating partition theorem `(E6)` (conditional form)**: if `P` is a finite `m₀`-measurable
partition whose `G`-translates generate `m₀`, then `h_{μ,2}(T | m) = h_{μ,2}(T, P | m)`. -/
theorem condDynamicalEntropyBase2_eq_of_generates [AddCommGroup G] [DecidableEq G]
    [IsProbabilityMeasure μ] [AddAction G X] [VAddInvariantMeasure G X μ]
    (hm : m ≤ m₀) (hm_inv : ∀ a : G, m.comap (fun x : X ↦ a +ᵥ x) = m)
    {F : ℕ → Finset G} (hF_ne : ∀ n, (F n).Nonempty)
    (hF_folner : ∀ b : G, Tendsto (fun n ↦ (((F n).image (· + b) \ F n).card : ℝ) / (F n).card)
      Filter.atTop (𝓝 0))
    {P : Finpartition (Set.univ : Set X)} (hP : ∀ A ∈ P.parts, MeasurableSet[m₀] A)
    (hP_gen : ⨆ a : G, MeasurableSpace.comap (fun x : X ↦ a +ᵥ x)
      (MeasurableSpace.generateFrom (P.parts : Set (Set X))) = m₀) :
    condDynamicalEntropyBase2 μ (fun a x ↦ a +ᵥ x) F m =
      condDynamicalPartitionEntropyBase2 μ (fun a x ↦ a +ᵥ x) F P m := by
  have hbdd := bddAbove_condDynamicalPartitionEntropyBase2_of_generates
    (μ := μ) hm hm_inv hF_ne hF_folner hP hP_gen
  refine le_antisymm ?_ (le_csSup hbdd ⟨P, hP, rfl⟩)
  refine csSup_le ⟨condDynamicalPartitionEntropyBase2 μ (fun a x ↦ a +ᵥ x) F P m, ⟨P, hP, rfl⟩⟩ ?_
  rintro _ ⟨Q, hQ, rfl⟩
  exact condDynamicalPartitionEntropyBase2_le_of_generates hm hm_inv hF_ne hF_folner hP hP_gen hQ

/-- **Generating partition theorem `(E6)` (unconditional form)**: if `P` is a finite
`m₀`-measurable generating partition for `(X, μ, G)`, then `h_{μ,2}(T) = h_{μ,2}(T, P)`. -/
theorem dynamicalEntropyBase2_eq_of_generates [AddCommGroup G] [DecidableEq G]
    [IsProbabilityMeasure μ] [AddAction G X] [VAddInvariantMeasure G X μ]
    {F : ℕ → Finset G} (hF_ne : ∀ n, (F n).Nonempty)
    (hF_folner : ∀ b : G, Tendsto (fun n ↦ (((F n).image (· + b) \ F n).card : ℝ) / (F n).card)
      Filter.atTop (𝓝 0))
    {P : Finpartition (Set.univ : Set X)} (hP : ∀ A ∈ P.parts, MeasurableSet[m₀] A)
    (hP_gen : ⨆ a : G, MeasurableSpace.comap (fun x : X ↦ a +ᵥ x)
      (MeasurableSpace.generateFrom (P.parts : Set (Set X))) = m₀) :
    dynamicalEntropyBase2 μ (fun a x ↦ a +ᵥ x) F =
      dynamicalPartitionEntropyBase2 μ (fun a x ↦ a +ᵥ x) F P :=
  condDynamicalEntropyBase2_eq_of_generates bot_le
    (fun _ ↦ MeasurableSpace.comap_bot) hF_ne hF_folner hP hP_gen

end GeneratorTheorem

end MeasureTheory
