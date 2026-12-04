module

public import PaperLib.Probability.Exchangeability.Partition
public import Mathlib.Data.Nat.Nth
public import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-!
# Labeled Set Partitions of $\mathbb{N}$, Singleton Subspaces, and Permutation Actions

This module develops labeled set partitions of $\mathbb{N}$ (`LabeledPartition E`) and finite
prefixes `Fin n` (`FinLabeledPartition n E`) with block-constant labels in `E`, projective
restrictions, finite refinement, canonical least-element enumerations of $k$-labeled blocks,
infinite and finite singleton subspaces (`SingletonInfLabeledPartition E`,
`FinSingletonLabeledPartition n E`), the cylinder $\sigma$-algebra and `StandardBorelSpace`
structures, and measurable left permutation actions of `Equiv.Perm ℕ` and `Equiv.Perm (Fin n)`.

## Main declarations

- `ProbabilityTheory.LabeledPartition`, `ProbabilityTheory.FinLabeledPartition`: labeled set
  partitions of $\mathbb{N}$ and `Fin n`, `Fintype`, `Countable`, and discrete measurable structure.
- `ProbabilityTheory.LabeledPartition.restrict`, `ProbabilityTheory.FinLabeledPartition.restrictLe`,
  `ProbabilityTheory.LabeledPartition.ext_of_forall_restrict`: projective restrictions and
  extensionality.
- `ProbabilityTheory.FinLabeledPartition.Refines`, `ProbabilityTheory.LabeledPartition.labelSet`,
  `ProbabilityTheory.LabeledPartition.IsLabelBlockLeader`,
  `ProbabilityTheory.LabeledPartition.labelLeaderRank`,
  `ProbabilityTheory.LabeledPartition.labelBlock`,
  `ProbabilityTheory.FinLabeledPartition.IsBlockLeader`,
  `ProbabilityTheory.FinLabeledPartition.labelLeaders`,
  `ProbabilityTheory.FinLabeledPartition.labelBlockCount`,
  `ProbabilityTheory.FinLabeledPartition.labelBlock`: refinement and $k$-block enumerations.
- `ProbabilityTheory.LabeledPartition.IsSingletonInf`,
  `ProbabilityTheory.SingletonInfLabeledPartition`,
  `ProbabilityTheory.FinLabeledPartition.IsSingleton`,
  `ProbabilityTheory.FinSingletonLabeledPartition`, `ProbabilityTheory.finSingletonEquivFun`,
  `ProbabilityTheory.SingletonInfLabeledPartition.labelCount`,
  `ProbabilityTheory.SingletonInfLabeledPartition.nthLabelPos`: singleton subspaces, prefix label
  counts, and label-position enumerations.
- `ProbabilityTheory.instMeasurableSpaceLabeledPartition`,
  `ProbabilityTheory.labeledPartitionCylinders`, `ProbabilityTheory.singletonInfCylinders`,
  `ProbabilityTheory.instStandardBorelSpaceLabeledPartition`,
  `ProbabilityTheory.instStandardBorelSpaceSingletonInfLabeledPartition`: cylinder
  $\sigma$-algebras, generating $\pi$-systems, and standard Borel structures.
- `ProbabilityTheory.LabeledPartition.perm`, `ProbabilityTheory.FinLabeledPartition.perm`,
  `ProbabilityTheory.SingletonInfLabeledPartition.perm`, `Equiv.Perm.restrictFin`,
  `ProbabilityTheory.LabeledPartition.restrict_smul_of_support_subset`,
  `ProbabilityTheory.measurable_smul_labeledPartition`,
  `ProbabilityTheory.measurable_smul_singletonInf`,
  `ProbabilityTheory.exists_finitary_perm_restrict_eq`: measurable left permutation actions and
  finitary prefix transitivity.
-/

@[expose] public section

namespace Equiv.Perm

/-- Restrict a permutation $\sigma \in \mathrm{Perm}(\mathbb{N})$ fixing all $k \ge n$ to a
permutation of `Fin n`. -/
def restrictFin (σ : Equiv.Perm ℕ) (n : ℕ) (hσ : ∀ k ≥ n, σ k = k) : Equiv.Perm (Fin n) where
  toFun i := ⟨σ i.val, by
    by_contra! h; have h2 : σ i.val = i.val := σ.injective (hσ (σ i.val) h); omega⟩
  invFun i := ⟨σ.symm i.val, by
    by_contra! h; have h1 := hσ (σ.symm i.val) h; rw [Equiv.apply_symm_apply] at h1; omega⟩
  left_inv i := Fin.ext (σ.symm_apply_apply i.val)
  right_inv i := Fin.ext (σ.apply_symm_apply i.val)

@[simp, grind =]
lemma restrictFin_apply_val (σ : Equiv.Perm ℕ) (n : ℕ) (hσ : ∀ k ≥ n, σ k = k) (i : Fin n) :
    (σ.restrictFin n hσ i).val = σ i.val := rfl

@[simp, grind =]
lemma restrictFin_symm_apply_val (σ : Equiv.Perm ℕ) (n : ℕ) (hσ : ∀ k ≥ n, σ k = k) (i : Fin n) :
    ((σ.restrictFin n hσ).symm i).val = σ.symm i.val := rfl

end Equiv.Perm

namespace ProbabilityTheory

open Function MeasureTheory

section CoreTypes

/-- A **labeled set partition of $\mathbb{N}$** with label set `E`: an equivalence relation on
$\mathbb{N}$ equipped with a block-constant labeling `label : ℕ → E`. -/
structure LabeledPartition (E : Type*) where
  /-- The underlying equivalence relation on $\mathbb{N}$. -/
  rel : Setoid ℕ
  /-- The label assigned to each index in $\mathbb{N}$. -/
  label : ℕ → E
  /-- Elements in the same block receive the same label. -/
  label_congr : ∀ {i j : ℕ}, rel.r i j → label i = label j

namespace LabeledPartition
variable {E : Type*}

/-- Extensionality for `LabeledPartition`. -/
@[ext]
theorem ext {π₁ π₂ : LabeledPartition E} (hrel : π₁.rel = π₂.rel) (hlabel : π₁.label = π₂.label) :
    π₁ = π₂ := by cases π₁; cases π₂; simp only [mk.injEq]; exact ⟨hrel, hlabel⟩

lemma rel_def (r : Setoid ℕ) (l : ℕ → E) (h : ∀ {i j : ℕ}, r.r i j → l i = l j) :
    (LabeledPartition.mk r l h).rel = r := rfl

lemma label_def (r : Setoid ℕ) (l : ℕ → E) (h : ∀ {i j : ℕ}, r.r i j → l i = l j) :
    (LabeledPartition.mk r l h).label = l := rfl
end LabeledPartition

/-- A **finite labeled set partition** of `Fin n` with label set `E`: an equivalence relation on
`Fin n` equipped with a block-constant labeling `label : Fin n → E`. -/
structure FinLabeledPartition (n : ℕ) (E : Type*) where
  /-- The underlying equivalence relation on `Fin n`. -/
  rel : Setoid (Fin n)
  /-- The label assigned to each index in `Fin n`. -/
  label : Fin n → E
  /-- Elements in the same block receive the same label. -/
  label_congr : ∀ {i j : Fin n}, rel.r i j → label i = label j

namespace FinLabeledPartition
variable {n : ℕ} {E : Type*}

/-- Extensionality for `FinLabeledPartition`. -/
@[ext]
theorem ext {π₁ π₂ : FinLabeledPartition n E} (hrel : π₁.rel = π₂.rel)
    (hlabel : π₁.label = π₂.label) : π₁ = π₂ := by
  cases π₁; cases π₂; simp only [mk.injEq]; exact ⟨hrel, hlabel⟩

lemma rel_def (r : Setoid (Fin n)) (l : Fin n → E) (h : ∀ {i j : Fin n}, r.r i j → l i = l j) :
    (FinLabeledPartition.mk r l h).rel = r := rfl

lemma label_def (r : Setoid (Fin n)) (l : Fin n → E) (h : ∀ {i j : Fin n}, r.r i j → l i = l j) :
    (FinLabeledPartition.mk r l h).label = l := rfl

/-- `FinLabeledPartition n E` is finite whenever `E` is finite. -/
noncomputable instance instFintype [Fintype E] : Fintype (FinLabeledPartition n E) := by
  classical
  have hinj : Function.Injective fun π : FinLabeledPartition n E ↦
      ((fun i j ↦ decide (π.rel.r i j)), π.label) := fun π₁ π₂ h ↦
    ext (Setoid.ext fun i j ↦ by
      simpa only [decide_eq_decide] using congrFun (congrFun (congrArg Prod.fst h) i) j)
      (congrArg Prod.snd h)
  have _ : Finite (FinLabeledPartition n E) := Finite.of_injective _ hinj
  exact Fintype.ofFinite _

/-- `FinLabeledPartition n E` is countable whenever `E` is countable. -/
instance instCountable [Countable E] : Countable (FinLabeledPartition n E) := by
  classical
  have hinj : Function.Injective fun π : FinLabeledPartition n E ↦
      ((fun i j ↦ decide (π.rel.r i j)), π.label) := fun π₁ π₂ h ↦
    ext (Setoid.ext fun i j ↦ by
      simpa only [decide_eq_decide] using congrFun (congrFun (congrArg Prod.fst h) i) j)
      (congrArg Prod.snd h)
  exact hinj.countable

/-- The discrete measurable space `⊤` on `FinLabeledPartition n E`. -/
instance instMeasurableSpace : MeasurableSpace (FinLabeledPartition n E) := ⊤

/-- `FinLabeledPartition n E` carries the discrete measurable space structure. -/
instance instDiscreteMeasurableSpace : DiscreteMeasurableSpace (FinLabeledPartition n E) :=
  ⟨fun _ ↦ trivial⟩

/-- Every singleton in `FinLabeledPartition n E` is measurable. -/
instance instMeasurableSingletonClass : MeasurableSingletonClass (FinLabeledPartition n E) :=
  inferInstance
end FinLabeledPartition

end CoreTypes

section Restrictions

variable {E : Type*}

/-- Projective restriction $\rho_n : \mathcal{P}_{\infty, E} \to \mathcal{P}_{n, E}$ to `Fin n`. -/
def LabeledPartition.restrict (n : ℕ) (π : LabeledPartition E) : FinLabeledPartition n E :=
  ⟨π.rel.comap Fin.val, fun i ↦ π.label i.val, fun h ↦ π.label_congr h⟩

lemma LabeledPartition.restrict_def (n : ℕ) (π : LabeledPartition E) :
    π.restrict n = ⟨π.rel.comap Fin.val, fun i ↦ π.label i.val, fun h ↦ π.label_congr h⟩ := rfl

@[simp]
lemma LabeledPartition.restrict_rel (n : ℕ) (π : LabeledPartition E) (i j : Fin n) :
    (π.restrict n).rel.r i j ↔ π.rel.r i.val j.val := Iff.rfl

@[simp, grind =]
lemma LabeledPartition.restrict_label (n : ℕ) (π : LabeledPartition E) (i : Fin n) :
    (π.restrict n).label i = π.label i.val := rfl

/-- Projective restriction $\rho_{n, m} : \mathcal{P}_{n, E} \to \mathcal{P}_{m, E}$ ($m \le n$). -/
def FinLabeledPartition.restrictLe {n m : ℕ} (h : m ≤ n) (π : FinLabeledPartition n E) :
    FinLabeledPartition m E :=
  ⟨π.rel.comap (Fin.castLE h), fun i ↦ π.label (Fin.castLE h i), fun hr ↦ π.label_congr hr⟩

lemma FinLabeledPartition.restrictLe_def {n m : ℕ} (h : m ≤ n) (π : FinLabeledPartition n E) :
    π.restrictLe h =
      ⟨π.rel.comap (Fin.castLE h), fun i ↦ π.label (Fin.castLE h i), fun r ↦ π.label_congr r⟩ :=
  rfl

@[simp]
lemma FinLabeledPartition.restrictLe_rel {n m : ℕ} (h : m ≤ n) (π : FinLabeledPartition n E)
    (i j : Fin m) : (π.restrictLe h).rel.r i j ↔ π.rel.r (Fin.castLE h i) (Fin.castLE h j) :=
  Iff.rfl

@[simp, grind =]
lemma FinLabeledPartition.restrictLe_label {n m : ℕ} (h : m ≤ n) (π : FinLabeledPartition n E)
    (i : Fin m) : (π.restrictLe h).label i = π.label (Fin.castLE h i) := rfl

/-- Projective compatibility $\rho_{n, m}(\rho_n(\pi)) = \rho_m(\pi)$ for $m \le n$. -/
@[simp, grind =]
theorem LabeledPartition.restrictLe_restrict {n m : ℕ} (h : m ≤ n) (π : LabeledPartition E) :
    (π.restrict n).restrictLe h = π.restrict m := by ext i j <;> rfl

/-- Restricting along $n \le n$ is the identity. -/
@[simp, grind =]
theorem FinLabeledPartition.restrictLe_refl {n : ℕ} (π : FinLabeledPartition n E) :
    π.restrictLe le_rfl = π := by ext i j <;> rfl

/-- Transitivity of finite restrictions: $\rho_{m, k}(\rho_{n, m}(\pi)) = \rho_{n, k}(\pi)$. -/
theorem FinLabeledPartition.restrictLe_trans {n m k : ℕ} (hkm : k ≤ m) (hmn : m ≤ n)
    (π : FinLabeledPartition n E) :
    (π.restrictLe hmn).restrictLe hkm = π.restrictLe (hkm.trans hmn) := by ext i j <;> rfl

/-- A labeled partition of $\mathbb{N}$ is uniquely determined by all finite restrictions
$\rho_n(\pi)$. -/
theorem LabeledPartition.ext_of_forall_restrict {π₁ π₂ : LabeledPartition E}
    (h : ∀ n : ℕ, π₁.restrict n = π₂.restrict n) : π₁ = π₂ :=
  LabeledPartition.ext
    (Setoid.ext fun i j ↦ by
      simpa only [LabeledPartition.restrict_rel, eq_iff_iff] using
        congrArg (fun π' : FinLabeledPartition (max i j + 1) E ↦
          π'.rel.r ⟨i, by omega⟩ ⟨j, by omega⟩) (h (max i j + 1)))
    (funext fun i ↦ congrArg (fun π' : FinLabeledPartition (i + 1) E ↦ π'.label ⟨i, by omega⟩)
      (h (i + 1)))

end Restrictions

section RefinementAndBlocks

variable {E : Type*}

namespace LabeledPartition

/-- The set $U_k(\pi) = \{j \in \mathbb{N} \mid \pi.\mathrm{label}(j) = k\}$. -/
def labelSet (π : LabeledPartition E) (k : E) : Set ℕ := {j : ℕ | π.label j = k}

lemma labelSet_def (π : LabeledPartition E) (k : E) :
    π.labelSet k = {j : ℕ | π.label j = k} := rfl

@[simp, grind =]
lemma mem_labelSet_iff {π : LabeledPartition E} {k : E} {j : ℕ} :
    j ∈ π.labelSet k ↔ π.label j = k := Iff.rfl

/-- An integer $n \in \mathbb{N}$ is a **$k$-block leader** of $\pi$ if $\ell_\pi(n) = n$ and
$\pi.\mathrm{label}(n) = k$. -/
def IsLabelBlockLeader (π : LabeledPartition E) (k : E) (n : ℕ) : Prop :=
  IsBlockLeader π.rel n ∧ π.label n = k

@[simp, grind =]
lemma isLabelBlockLeader_iff {π : LabeledPartition E} {k : E} {n : ℕ} :
    π.IsLabelBlockLeader k n ↔ IsBlockLeader π.rel n ∧ π.label n = k := Iff.rfl

/-- Non-vacuity witness for `LabeledPartition.IsLabelBlockLeader` on `Bool` labels. -/
theorem exists_isLabelBlockLeader :
    ∃ π : LabeledPartition Bool, π.IsLabelBlockLeader false 1 := by
  let π : LabeledPartition Bool :=
    ⟨Setoid.ker (· % 2), fun j ↦ j % 2 == 0, fun h ↦ by simp [Setoid.ker_def] at h; simp [h]⟩
  refine ⟨π, isBlockLeader_iff_forall_lt.mpr fun m hm hrel ↦ ?_, by decide⟩
  simp only [π, Setoid.ker_def] at hrel; omega

/-- Non-tautology witness for `LabeledPartition.IsLabelBlockLeader` on `Bool` labels. -/
theorem exists_not_isLabelBlockLeader :
    ∃ π : LabeledPartition Bool, ¬ π.IsLabelBlockLeader true 2 :=
  ⟨⟨Setoid.ker (· % 2), fun j ↦ j % 2 == 0, fun h ↦ by simp [Setoid.ker_def] at h; simp [h]⟩,
    fun h ↦ isBlockLeader_iff_forall_lt.mp h.1 0 (by omega) rfl⟩

/-- The **$k$-leader rank** of $n \in \mathbb{N}$ in $\pi$, counting $k$-block leaders $< n$. -/
noncomputable def labelLeaderRank (π : LabeledPartition E) (k : E) (n : ℕ) : ℕ :=
  {m : ℕ | m < n ∧ π.IsLabelBlockLeader k m}.ncard

lemma labelLeaderRank_def (π : LabeledPartition E) (k : E) (n : ℕ) :
    π.labelLeaderRank k n = {m : ℕ | m < n ∧ π.IsLabelBlockLeader k m}.ncard := rfl

/-- The $k$-leader rank is strictly increasing on $k$-block leaders of $\pi$. -/
theorem labelLeaderRank_strictMonoOn (π : LabeledPartition E) (k : E) :
    StrictMonoOn (π.labelLeaderRank k) {n : ℕ | π.IsLabelBlockLeader k n} := by
  intro m hm n _ hmn
  have hfin : {j : ℕ | j < n ∧ π.IsLabelBlockLeader k j}.Finite :=
    (Set.finite_Iio n).subset fun _ hj ↦ hj.1
  refine Set.ncard_lt_ncard (Set.ssubset_iff_subset_ne.mpr
    ⟨fun j hj ↦ ⟨hj.1.trans hmn, hj.2⟩, fun heq ↦ ?_⟩) hfin
  have hmem : m ∈ {j : ℕ | j < n ∧ π.IsLabelBlockLeader k j} := ⟨hmn, hm⟩
  rw [← heq] at hmem; exact lt_irrefl m hmem.1

/-- The $k$-leader rank is injective on $k$-block leaders of $\pi$. -/
theorem labelLeaderRank_injOn (π : LabeledPartition E) (k : E) :
    Set.InjOn (π.labelLeaderRank k) {n : ℕ | π.IsLabelBlockLeader k n} :=
  (π.labelLeaderRank_strictMonoOn k).injOn

/-- The $s$-th ordered **$k$-block** $A_{k, s}(\pi) \subseteq \mathbb{N}$ of $\pi$. -/
noncomputable def labelBlock (π : LabeledPartition E) (k : E) (s : ℕ) : Set ℕ := by
  classical
  exact if h : ∃ m : ℕ, π.IsLabelBlockLeader k m ∧ π.labelLeaderRank k m = s
    then partBlock π.rel h.choose else ∅

lemma labelBlock_def (π : LabeledPartition E) (k : E) (s : ℕ) :
    π.labelBlock k s =
      by classical
        exact if h : ∃ m : ℕ, π.IsLabelBlockLeader k m ∧ π.labelLeaderRank k m = s
          then partBlock π.rel h.choose else ∅ := rfl

/-- At the rank of a $k$-block leader $m$, `labelBlock` equals `partBlock π.rel m`. -/
theorem labelBlock_of_isLabelBlockLeader {π : LabeledPartition E} {k : E} {m : ℕ}
    (hm : π.IsLabelBlockLeader k m) :
    π.labelBlock k (π.labelLeaderRank k m) = partBlock π.rel m := by
  classical
  have hex : ∃ n : ℕ, π.IsLabelBlockLeader k n ∧ π.labelLeaderRank k n = π.labelLeaderRank k m :=
    ⟨m, hm, rfl⟩
  rw [labelBlock, dite_eq_left_of_eq_true (eq_true hex),
    π.labelLeaderRank_injOn k hex.choose_spec.1 hm hex.choose_spec.2]

/-- When no $k$-block leader of $\pi$ has rank $s$, $A_{k, s}(\pi) = \emptyset$. -/
theorem labelBlock_of_not_exists {π : LabeledPartition E} {k : E} {s : ℕ}
    (hs : ¬ ∃ m : ℕ, π.IsLabelBlockLeader k m ∧ π.labelLeaderRank k m = s) :
    π.labelBlock k s = ∅ := by
  classical
  rw [labelBlock, dite_eq_right_of_eq_false (eq_false hs)]

/-- Membership characterization for $A_{k, s}(\pi)$ via a $k$-block leader of rank $s$. -/
theorem mem_labelBlock_iff_exists_leader (π : LabeledPartition E) (k : E) (s j : ℕ) :
    j ∈ π.labelBlock k s ↔
      ∃ m : ℕ, π.IsLabelBlockLeader k m ∧ π.labelLeaderRank k m = s ∧ π.rel.r m j := by
  constructor
  · intro hj
    by_cases hex : ∃ m : ℕ, π.IsLabelBlockLeader k m ∧ π.labelLeaderRank k m = s
    · rcases hex with ⟨m, hm, rfl⟩
      rw [labelBlock_of_isLabelBlockLeader hm, mem_partBlock_iff] at hj
      exact ⟨m, hm, rfl, hj⟩
    · rw [labelBlock_of_not_exists hex] at hj; exact False.elim hj
  · rintro ⟨m, hm, rfl, hmj⟩
    rw [labelBlock_of_isLabelBlockLeader hm, mem_partBlock_iff]; exact hmj

/-- Every ordered $k$-block $A_{k, s}(\pi)$ is contained in $U_k(\pi)$. -/
theorem labelBlock_subset_labelSet (π : LabeledPartition E) (k : E) (s : ℕ) :
    π.labelBlock k s ⊆ π.labelSet k := fun j hj ↦ by
  rcases (π.mem_labelBlock_iff_exists_leader k s j).mp hj with ⟨m, hm, _, hmj⟩
  rw [mem_labelSet_iff, ← π.label_congr hmj, hm.2]

/-- For each $k \in E$, the ordered $k$-blocks $(A_{k, s}(\pi))_{s \in \mathbb{N}}$ are pairwise
disjoint. -/
theorem pairwise_disjoint_labelBlock (π : LabeledPartition E) (k : E) :
    Pairwise (Disjoint on π.labelBlock k) := fun s₁ s₂ hne ↦ Set.disjoint_left.mpr fun j h₁ h₂ ↦ by
  rcases (π.mem_labelBlock_iff_exists_leader k s₁ j).mp h₁ with ⟨m₁, hm₁, rfl, hr₁⟩
  rcases (π.mem_labelBlock_iff_exists_leader k s₂ j).mp h₂ with ⟨m₂, hm₂, rfl, hr₂⟩
  have hmin : blockMin π.rel m₁ = blockMin π.rel m₂ :=
    blockMin_eq_iff.mpr (π.rel.trans hr₁ (π.rel.symm hr₂))
  rw [hm₁.1, hm₂.1] at hmin; exact hne (congrArg (π.labelLeaderRank k) hmin)

/-- Every block $[n]_\pi$ equals the ordered $\pi.\mathrm{label}(n)$-block at the leader rank of
$\ell_\pi(n)$. -/
theorem partBlock_eq_labelBlock (π : LabeledPartition E) (n : ℕ) :
    partBlock π.rel n =
      π.labelBlock (π.label n) (π.labelLeaderRank (π.label n) (blockMin π.rel n)) := by
  have hlead : π.IsLabelBlockLeader (π.label n) (blockMin π.rel n) :=
    ⟨isBlockLeader_blockMin π.rel n, (π.label_congr (blockMin_mem_partBlock π.rel n)).symm⟩
  rw [labelBlock_of_isLabelBlockLeader hlead, partBlock_blockMin]

/-- The union of all ordered $k$-blocks $\bigcup_{s=0}^\infty A_{k, s}(\pi)$ equals $U_k(\pi)$. -/
theorem iUnion_labelBlock_eq_labelSet (π : LabeledPartition E) (k : E) :
    (⋃ s : ℕ, π.labelBlock k s) = π.labelSet k := by
  refine subset_antisymm (Set.iUnion_subset fun s ↦ π.labelBlock_subset_labelSet k s) fun n hn ↦ ?_
  rw [mem_labelSet_iff] at hn
  refine Set.mem_iUnion.mpr ⟨π.labelLeaderRank k (blockMin π.rel n), ?_⟩
  rw [← hn, ← π.partBlock_eq_labelBlock n]; exact self_mem_partBlock π.rel n

end LabeledPartition

namespace FinLabeledPartition

/-- Refinement on finite labeled partitions: $\eta$ **refines** $\pi'$ if $i \sim_\eta j \implies
i \sim_{\pi'} j$. -/
def Refines {n : ℕ} (η π' : FinLabeledPartition n E) : Prop :=
  ∀ i j : Fin n, η.rel.r i j → π'.rel.r i j

@[simp, grind =]
lemma refines_iff {n : ℕ} {η π' : FinLabeledPartition n E} :
    η.Refines π' ↔ ∀ i j : Fin n, η.rel.r i j → π'.rel.r i j := Iff.rfl

/-- Refinement is reflexive. -/
theorem refines_refl {n : ℕ} (π : FinLabeledPartition n E) : π.Refines π := fun _ _ h ↦ h

/-- Refinement is transitive. -/
theorem refines_trans {n : ℕ} {η π₁ π₂ : FinLabeledPartition n E} (h₁ : η.Refines π₁)
    (h₂ : π₁.Refines π₂) : η.Refines π₂ := fun i j hij ↦ h₂ i j (h₁ i j hij)

/-- Refinement is preserved under restriction $\rho_{n, m}$ for $m \le n$. -/
theorem refines_restrictLe {n m : ℕ} (h : m ≤ n) {η π' : FinLabeledPartition n E}
    (href : η.Refines π') : (η.restrictLe h).Refines (π'.restrictLe h) :=
  fun i j hij ↦ href (Fin.castLE h i) (Fin.castLE h j) hij

/-- Non-vacuity witness for `FinLabeledPartition.Refines` on `Fin 2` with `Bool` labels. -/
theorem exists_refines : ∃ η π' : FinLabeledPartition 2 Bool, η.Refines π' ∧ η ≠ π' := by
  let η : FinLabeledPartition 2 Bool := ⟨Setoid.ker id, fun _ ↦ false, fun _ ↦ rfl⟩
  let π' : FinLabeledPartition 2 Bool := ⟨⊤, fun _ ↦ false, fun _ ↦ rfl⟩
  refine ⟨η, π', fun _ _ _ ↦ trivial, fun heq ↦ ?_⟩
  have h01 := congrArg (fun p : FinLabeledPartition 2 Bool ↦ p.rel.r 0 1) heq
  simp [η, π', Setoid.ker_def] at h01

/-- Non-tautology witness for `FinLabeledPartition.Refines` on `Fin 2` with `Bool` labels. -/
theorem exists_not_refines : ∃ η π' : FinLabeledPartition 2 Bool, ¬ η.Refines π' :=
  ⟨⟨⊤, fun _ ↦ false, fun _ ↦ rfl⟩, ⟨Setoid.ker id, fun _ ↦ false, fun _ ↦ rfl⟩,
    fun href ↦ Fin.zero_ne_one (href 0 1 trivial)⟩

/-- An index $i \in \mathrm{Fin}\,n$ is a **block leader** of $\pi$ if no $j < i$ satisfies
$j \sim_\pi i$. -/
def IsBlockLeader {n : ℕ} (π : FinLabeledPartition n E) (i : Fin n) : Prop :=
  ∀ j : Fin n, j < i → ¬ π.rel.r j i

@[simp, grind =]
lemma isBlockLeader_iff {n : ℕ} {π : FinLabeledPartition n E} {i : Fin n} :
    π.IsBlockLeader i ↔ ∀ j : Fin n, j < i → ¬ π.rel.r j i := Iff.rfl

/-- Non-vacuity witness for `FinLabeledPartition.IsBlockLeader` on `Fin 2` with `Bool` labels. -/
theorem exists_fin_isBlockLeader : ∃ π : FinLabeledPartition 2 Bool, π.IsBlockLeader 0 :=
  ⟨⟨⊤, fun _ ↦ false, fun _ ↦ rfl⟩, fun j hj ↦ absurd hj (Fin.not_lt_zero j)⟩

/-- Non-tautology witness for `FinLabeledPartition.IsBlockLeader` on `Fin 2` with `Bool` labels. -/
theorem exists_not_fin_isBlockLeader : ∃ π : FinLabeledPartition 2 Bool, ¬ π.IsBlockLeader 1 :=
  ⟨⟨⊤, fun _ ↦ false, fun _ ↦ rfl⟩, fun h ↦ h 0 Fin.zero_lt_one trivial⟩

/-- The strictly increasing list of $k$-block leaders of a finite labeled partition $\pi$. -/
noncomputable def labelLeaders {n : ℕ} (π : FinLabeledPartition n E) (k : E) : List (Fin n) := by
  classical
  exact (List.finRange n).filter (fun i ↦ decide (π.IsBlockLeader i ∧ π.label i = k))

lemma labelLeaders_def {n : ℕ} (π : FinLabeledPartition n E) (k : E) :
    π.labelLeaders k =
      by classical
        exact (List.finRange n).filter (fun i ↦ decide (π.IsBlockLeader i ∧ π.label i = k)) := rfl

@[simp, grind =]
lemma mem_labelLeaders_iff {n : ℕ} {π : FinLabeledPartition n E} {k : E} {i : Fin n} :
    i ∈ π.labelLeaders k ↔ π.IsBlockLeader i ∧ π.label i = k := by
  classical
  simp [labelLeaders]

/-- The list of $k$-block leaders of $\pi$ is strictly increasing. -/
theorem labelLeaders_pairwise_lt {n : ℕ} (π : FinLabeledPartition n E) (k : E) :
    (π.labelLeaders k).Pairwise (· < ·) := by
  classical
  exact (List.pairwise_lt_finRange n).filter _

/-- The list of $k$-block leaders of $\pi$ has no duplicate entries. -/
theorem labelLeaders_nodup {n : ℕ} (π : FinLabeledPartition n E) (k : E) :
    (π.labelLeaders k).Nodup := by
  classical
  exact (List.nodup_finRange n).filter _

/-- The number of $k$-blocks of a finite labeled partition $\pi$. -/
noncomputable def labelBlockCount {n : ℕ} (π : FinLabeledPartition n E) (k : E) : ℕ :=
  (π.labelLeaders k).length

lemma labelBlockCount_def {n : ℕ} (π : FinLabeledPartition n E) (k : E) :
    π.labelBlockCount k = (π.labelLeaders k).length := rfl

/-- The $s$-th $k$-block of a finite labeled partition $\pi$ as a `Finset (Fin n)`. -/
noncomputable def labelBlock {n : ℕ} (π : FinLabeledPartition n E) (k : E)
    (s : Fin (π.labelBlockCount k)) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter fun j ↦ π.rel.r ((π.labelLeaders k)[s.val]'s.isLt) j

lemma labelBlock_def {n : ℕ} (π : FinLabeledPartition n E) (k : E)
    (s : Fin (π.labelBlockCount k)) :
    π.labelBlock k s =
      by classical
        exact Finset.univ.filter fun j ↦ π.rel.r ((π.labelLeaders k)[s.val]'s.isLt) j := rfl

@[simp, grind =]
lemma mem_labelBlock_iff {n : ℕ} {π : FinLabeledPartition n E} {k : E}
    {s : Fin (π.labelBlockCount k)} {j : Fin n} :
    j ∈ π.labelBlock k s ↔ π.rel.r ((π.labelLeaders k)[s.val]'s.isLt) j := by
  classical
  simp [labelBlock]

/-- Every finite $k$-block is nonempty. -/
theorem labelBlock_nonempty {n : ℕ} (π : FinLabeledPartition n E) (k : E)
    (s : Fin (π.labelBlockCount k)) : (π.labelBlock k s).Nonempty :=
  ⟨(π.labelLeaders k)[s.val]'s.isLt, mem_labelBlock_iff.mpr (π.rel.refl _)⟩

/-- Every element of a finite $k$-block carries label $k$. -/
theorem mem_labelBlock_label {n : ℕ} {π : FinLabeledPartition n E} {k : E}
    {s : Fin (π.labelBlockCount k)} {j : Fin n} (hj : j ∈ π.labelBlock k s) : π.label j = k :=
  (π.label_congr (mem_labelBlock_iff.mp hj)).symm.trans
    (mem_labelLeaders_iff.mp (List.getElem_mem s.isLt)).2

/-- Distinct finite $k$-blocks of $\pi$ are pairwise disjoint. -/
theorem pairwise_disjoint_labelBlock {n : ℕ} (π : FinLabeledPartition n E) (k : E) :
    Pairwise (Disjoint on π.labelBlock k) := fun s₁ s₂ hne ↦
  Finset.disjoint_left.mpr fun j h₁ h₂ ↦ by
    have hrel := π.rel.trans (mem_labelBlock_iff.mp h₁) (π.rel.symm (mem_labelBlock_iff.mp h₂))
    have hL₁ := (mem_labelLeaders_iff.mp (List.getElem_mem s₁.isLt)).1
    have hL₂ := (mem_labelLeaders_iff.mp (List.getElem_mem s₂.isLt)).1
    have hpw := List.pairwise_iff_getElem.mp (π.labelLeaders_pairwise_lt k)
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
    · exact hL₂ _ (hpw _ _ s₁.isLt s₂.isLt hlt) hrel
    · exact hL₁ _ (hpw _ _ s₂.isLt s₁.isLt hlt) (π.rel.symm hrel)

/-- Every $j \in \mathrm{Fin}\,n$ belongs to a unique finite $\pi.\mathrm{label}(j)$-block. -/
theorem existsUnique_labelBlock_mem {n : ℕ} (π : FinLabeledPartition n E) (j : Fin n) :
    ∃! s : Fin (π.labelBlockCount (π.label j)), j ∈ π.labelBlock (π.label j) s := by
  classical
  let B : Finset (Fin n) := Finset.univ.filter fun m ↦ π.rel.r m j
  have hB : B.Nonempty := ⟨j, by simp [B]⟩
  let i : Fin n := B.min' hB
  have hij : π.rel.r i j := (Finset.mem_filter.mp (Finset.min'_mem B hB)).2
  have hlead : π.IsBlockLeader i := fun m hmi hrel ↦
    (not_le_of_gt hmi) (Finset.min'_le B m
      (Finset.mem_filter.mpr ⟨Finset.mem_univ m, π.rel.trans hrel hij⟩))
  rcases List.mem_iff_getElem.mp (mem_labelLeaders_iff.mpr ⟨hlead, π.label_congr hij⟩) with
    ⟨s, hs, hget⟩
  let s' : Fin (π.labelBlockCount (π.label j)) := ⟨s, hs⟩
  have hs'mem : j ∈ π.labelBlock (π.label j) s' := by
    rw [mem_labelBlock_iff]; change π.rel.r ((π.labelLeaders (π.label j))[s]'hs) j; rwa [hget]
  refine ⟨s', hs'mem, fun t ht ↦ by_contra fun hne ↦
    Finset.disjoint_left.mp (π.pairwise_disjoint_labelBlock (π.label j) hne) ht hs'mem⟩

/-- The disjoint union of all finite $k$-blocks equals the set of indices with label $k$. -/
theorem biUnion_labelBlock_eq_filter_label [DecidableEq E] {n : ℕ} (π : FinLabeledPartition n E)
    (k : E) : Finset.univ.biUnion (π.labelBlock k) = Finset.univ.filter fun j ↦ π.label j = k := by
  ext j; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
  refine ⟨fun ⟨s, hs⟩ ↦ π.mem_labelBlock_label hs, fun hj ↦ ?_⟩
  subst hj; obtain ⟨s, hs, _⟩ := π.existsUnique_labelBlock_mem j; exact ⟨s, hs⟩

/-- Two finite $k$-blocks of $\pi$ coincide if and only if they have the same index. -/
theorem fin_labelBlock_eq_iff {n : ℕ} (π : FinLabeledPartition n E) (k : E)
    (s₁ s₂ : Fin (π.labelBlockCount k)) : π.labelBlock k s₁ = π.labelBlock k s₂ ↔ s₁ = s₂ := by
  refine ⟨fun heq ↦ by_contra fun hne ↦ ?_, fun h ↦ h ▸ rfl⟩
  obtain ⟨j, hj⟩ := π.labelBlock_nonempty k s₁
  exact Finset.disjoint_left.mp (π.pairwise_disjoint_labelBlock k hne) hj (heq ▸ hj)

end FinLabeledPartition

end RefinementAndBlocks

section SingletonSubspaces

variable {E : Type*}

/-- A labeled partition $\pi$ of $\mathbb{N}$ is an **infinite singleton labeled partition** if all
its blocks are singletons and every label $k \in E$ occurs infinitely often. -/
def LabeledPartition.IsSingletonInf (π : LabeledPartition E) : Prop :=
  (∀ i j : ℕ, π.rel.r i j → i = j) ∧ ∀ k : E, (π.labelSet k).Infinite

@[simp, grind =]
lemma LabeledPartition.isSingletonInf_iff {π : LabeledPartition E} :
    π.IsSingletonInf ↔
      (∀ i j : ℕ, π.rel.r i j → i = j) ∧ ∀ k : E, (π.labelSet k).Infinite := Iff.rfl

/-- Non-vacuity witness for `LabeledPartition.IsSingletonInf` for finite nonempty `E`. -/
theorem LabeledPartition.exists_isSingletonInf [Finite E] [Nonempty E] :
    ∃ π : LabeledPartition E, π.IsSingletonInf := by
  have _ : Fintype E := Fintype.ofFinite E
  let e : E ≃ Fin (Fintype.card E) := Fintype.equivFin E
  have hpos : 0 < Fintype.card E := Fintype.card_pos
  let π : LabeledPartition E :=
    ⟨Setoid.ker id, fun n ↦ e.symm ⟨n % Fintype.card E, Nat.mod_lt n hpos⟩,
      fun {i j} h ↦ by have hij : i = j := h; rw [hij]⟩
  refine ⟨π, fun _ _ h ↦ h, fun k ↦ Set.infinite_of_forall_exists_gt fun M ↦ ?_⟩
  let j : ℕ := (M + 1) * Fintype.card E + (e k).val
  refine ⟨j, ?_, by have := Nat.le_mul_of_pos_right (M + 1) hpos; omega⟩
  change e.symm ⟨j % Fintype.card E, _⟩ = k
  have hmod : j % Fintype.card E = (e k).val := by
    simp [j, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (e k).isLt]
  simp [hmod]

/-- Non-tautology witness for `LabeledPartition.IsSingletonInf` for nonempty `E`. -/
theorem LabeledPartition.exists_not_isSingletonInf [Nonempty E] :
    ∃ π : LabeledPartition E, ¬ π.IsSingletonInf :=
  ⟨⟨⊤, fun _ ↦ Classical.arbitrary E, fun _ ↦ rfl⟩, fun h ↦ Nat.zero_ne_one (h.1 0 1 trivial)⟩

/-- The subspace $\mathcal{S}_{\infty, E}$ of infinite singleton labeled partitions of
$\mathbb{N}$. -/
abbrev SingletonInfLabeledPartition (E : Type*) := {π : LabeledPartition E // π.IsSingletonInf}

/-- A finite labeled partition $\pi$ is **singleton** if $i \sim_\pi j \implies i = j$. -/
def FinLabeledPartition.IsSingleton {n : ℕ} (π : FinLabeledPartition n E) : Prop :=
  ∀ i j : Fin n, π.rel.r i j → i = j

@[simp, grind =]
lemma FinLabeledPartition.isSingleton_iff {n : ℕ} {π : FinLabeledPartition n E} :
    π.IsSingleton ↔ ∀ i j : Fin n, π.rel.r i j → i = j := Iff.rfl

/-- Non-vacuity witness for `FinLabeledPartition.IsSingleton` on `Fin 2` with `Bool` labels. -/
theorem FinLabeledPartition.exists_fin_isSingleton :
    ∃ π : FinLabeledPartition 2 Bool, π.IsSingleton :=
  ⟨⟨Setoid.ker id, fun i ↦ i.val == 0, fun {i j} h ↦ by have hij : i = j := h; rw [hij]⟩,
    fun _ _ h ↦ h⟩

/-- Non-tautology witness for `FinLabeledPartition.IsSingleton` on `Fin 2` with `Bool` labels. -/
theorem FinLabeledPartition.exists_not_fin_isSingleton :
    ∃ π : FinLabeledPartition 2 Bool, ¬ π.IsSingleton :=
  ⟨⟨⊤, fun _ ↦ false, fun _ ↦ rfl⟩, fun h ↦ Fin.zero_ne_one (h 0 1 trivial)⟩

/-- The subspace $\mathcal{S}_{n, E}$ of finite singleton labeled partitions of `Fin n`. -/
abbrev FinSingletonLabeledPartition (n : ℕ) (E : Type*) :=
  {π : FinLabeledPartition n E // π.IsSingleton}

/-- Construct a finite singleton labeled partition of `Fin n` from `f : Fin n → E`. -/
def FinSingletonLabeledPartition.ofFun {n : ℕ} (f : Fin n → E) :
    FinSingletonLabeledPartition n E :=
  ⟨⟨Setoid.ker id, f, fun h ↦ congrArg f h⟩, fun _ _ h ↦ h⟩

lemma FinSingletonLabeledPartition.ofFun_def {n : ℕ} (f : Fin n → E) :
    FinSingletonLabeledPartition.ofFun f =
      ⟨⟨Setoid.ker id, f, fun h ↦ congrArg f h⟩, fun _ _ h ↦ h⟩ := rfl

@[simp]
lemma FinSingletonLabeledPartition.ofFun_val_rel {n : ℕ} (f : Fin n → E) (i j : Fin n) :
    (FinSingletonLabeledPartition.ofFun f).1.rel.r i j ↔ i = j := Iff.rfl

@[simp, grind =]
lemma FinSingletonLabeledPartition.ofFun_val_label {n : ℕ} (f : Fin n → E) (i : Fin n) :
    (FinSingletonLabeledPartition.ofFun f).1.label i = f i := rfl

/-- Canonical bijection $\mathcal{S}_{n, E} \simeq (\mathrm{Fin}\,n \to E)$. -/
def finSingletonEquivFun (n : ℕ) (E : Type*) : FinSingletonLabeledPartition n E ≃ (Fin n → E) where
  toFun π := π.1.label
  invFun f := FinSingletonLabeledPartition.ofFun f
  left_inv π := Subtype.ext (FinLabeledPartition.ext
    (Setoid.ext fun i j ↦
      ⟨fun h ↦ by have hij : i = j := h; rw [hij], fun h ↦ π.2 i j h⟩) rfl)
  right_inv _ := rfl

@[simp, grind =]
lemma finSingletonEquivFun_apply {n : ℕ} (π : FinSingletonLabeledPartition n E) :
    finSingletonEquivFun n E π = π.1.label := rfl

@[simp, grind =]
lemma finSingletonEquivFun_symm_apply {n : ℕ} (f : Fin n → E) :
    (finSingletonEquivFun n E).symm f = FinSingletonLabeledPartition.ofFun f := rfl

/-- Projective restriction $\rho_n : \mathcal{S}_{\infty, E} \to \mathcal{S}_{n, E}$. -/
def SingletonInfLabeledPartition.restrict (n : ℕ) (π : SingletonInfLabeledPartition E) :
    FinSingletonLabeledPartition n E :=
  ⟨π.1.restrict n, fun _ _ h ↦ Fin.ext (π.2.1 _ _ h)⟩

lemma SingletonInfLabeledPartition.restrict_def (n : ℕ) (π : SingletonInfLabeledPartition E) :
    π.restrict n = ⟨π.1.restrict n, fun _ _ h ↦ Fin.ext (π.2.1 _ _ h)⟩ := rfl

@[simp, grind =]
lemma SingletonInfLabeledPartition.restrict_val (n : ℕ) (π : SingletonInfLabeledPartition E) :
    (π.restrict n).1 = π.1.restrict n := rfl

/-- Projective restriction $\rho_{n, m} : \mathcal{S}_{n, E} \to \mathcal{S}_{m, E}$ ($m \le n$). -/
def FinSingletonLabeledPartition.restrictLe {n m : ℕ} (h : m ≤ n)
    (π : FinSingletonLabeledPartition n E) : FinSingletonLabeledPartition m E :=
  ⟨π.1.restrictLe h, fun i j hr ↦ Fin.castLE_injective h (π.2 (Fin.castLE h i) (Fin.castLE h j) hr)⟩

lemma FinSingletonLabeledPartition.restrictLe_def {n m : ℕ} (h : m ≤ n)
    (π : FinSingletonLabeledPartition n E) :
    π.restrictLe h = ⟨π.1.restrictLe h, fun i j hr ↦ Fin.castLE_injective h
      (π.2 (Fin.castLE h i) (Fin.castLE h j) hr)⟩ := rfl

@[simp, grind =]
lemma FinSingletonLabeledPartition.restrictLe_val {n m : ℕ} (h : m ≤ n)
    (π : FinSingletonLabeledPartition n E) : (π.restrictLe h).1 = π.1.restrictLe h := rfl

/-- Projective compatibility on singleton subspaces: $\rho_{n, m}(\rho_n(\pi)) = \rho_m(\pi)$. -/
@[simp, grind =]
theorem SingletonInfLabeledPartition.restrictLe_restrict {n m : ℕ} (h : m ≤ n)
    (π : SingletonInfLabeledPartition E) : (π.restrict n).restrictLe h = π.restrict m :=
  Subtype.ext (π.1.restrictLe_restrict h)

/-- Restricting a finite singleton labeled partition along $n \le n$ is the identity. -/
@[simp, grind =]
theorem FinSingletonLabeledPartition.restrictLe_refl {n : ℕ}
    (π : FinSingletonLabeledPartition n E) : π.restrictLe le_rfl = π :=
  Subtype.ext π.1.restrictLe_refl

/-- Transitivity of finite restrictions on singleton labeled partitions. -/
theorem FinSingletonLabeledPartition.restrictLe_trans {n m k : ℕ} (hkm : k ≤ m) (hmn : m ≤ n)
    (π : FinSingletonLabeledPartition n E) :
    (π.restrictLe hmn).restrictLe hkm = π.restrictLe (hkm.trans hmn) :=
  Subtype.ext (π.1.restrictLe_trans hkm hmn)

/-- An infinite singleton labeled partition is uniquely determined by all finite restrictions. -/
theorem SingletonInfLabeledPartition.ext_of_forall_restrict
    {π₁ π₂ : SingletonInfLabeledPartition E} (h : ∀ n : ℕ, π₁.restrict n = π₂.restrict n) :
    π₁ = π₂ :=
  Subtype.ext (LabeledPartition.ext_of_forall_restrict fun n ↦ congrArg Subtype.val (h n))

/-- Every finite singleton labeled partition refines every finite labeled partition of size $n$. -/
theorem FinLabeledPartition.refines_of_isSingleton {n : ℕ} {η π' : FinLabeledPartition n E}
    (hη : η.IsSingleton) : η.Refines π' := fun i j h ↦ hη i j h ▸ π'.rel.refl i

/-- The prefix count $m_{l, n}(\pi) = \lvert \{j < n \mid \pi.\mathrm{label}(j) = l\} \rvert$. -/
noncomputable def SingletonInfLabeledPartition.labelCount (π : SingletonInfLabeledPartition E)
    (l : E) (n : ℕ) : ℕ := by
  classical
  exact ((Finset.range n).filter fun j ↦ π.1.label j = l).card

lemma SingletonInfLabeledPartition.labelCount_def (π : SingletonInfLabeledPartition E) (l : E)
    (n : ℕ) :
    π.labelCount l n =
      by classical exact ((Finset.range n).filter fun j ↦ π.1.label j = l).card := rfl

/-- For every $\pi \in \mathcal{S}_{\infty, E}$ and $l \in E$, $m_{l, n}(\pi) \to +\infty$. -/
theorem SingletonInfLabeledPartition.tendsto_labelCount_atTop (π : SingletonInfLabeledPartition E)
    (l : E) : Filter.Tendsto (π.labelCount l) Filter.atTop Filter.atTop := by
  classical
  refine Filter.tendsto_atTop_atTop.mpr fun M ↦ ?_
  obtain ⟨F, hFsub, hFcard⟩ := (π.2.2 l).exists_subset_card_eq M
  refine ⟨F.sup id + 1, fun n hn ↦ ?_⟩
  rw [← hFcard, labelCount_def]
  refine Finset.card_le_card fun j hj ↦ Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, hFsub hj⟩
  have hle : j ≤ F.sup id := Finset.le_sup (f := id) hj
  omega

/-- Strictly increasing enumeration $\mathbb{N} \hookrightarrow_{\le} \mathbb{N}$ of $U_l(\pi)$. -/
noncomputable def SingletonInfLabeledPartition.nthLabelPos (π : SingletonInfLabeledPartition E)
    (l : E) : ℕ ↪o ℕ :=
  OrderEmbedding.ofStrictMono (Nat.nth fun j ↦ π.1.label j = l) (Nat.nth_strictMono (π.2.2 l))

lemma SingletonInfLabeledPartition.nthLabelPos_def (π : SingletonInfLabeledPartition E) (l : E)
    (m : ℕ) : π.nthLabelPos l m = Nat.nth (fun j ↦ π.1.label j = l) m := rfl

/-- Every index enumerated by `nthLabelPos l` carries label $l$. -/
@[simp, grind =]
theorem SingletonInfLabeledPartition.label_nthLabelPos (π : SingletonInfLabeledPartition E)
    (l : E) (m : ℕ) : π.1.label (π.nthLabelPos l m) = l :=
  Nat.nth_mem_of_infinite (π.2.2 l) m

/-- The range of `nthLabelPos l` is precisely $U_l(\pi)$. -/
theorem SingletonInfLabeledPartition.range_nthLabelPos (π : SingletonInfLabeledPartition E)
    (l : E) : Set.range (π.nthLabelPos l) = π.1.labelSet l := by
  classical
  ext j
  exact ⟨fun ⟨m, hm⟩ ↦ hm ▸ π.label_nthLabelPos l m,
    fun hj ↦ ⟨Nat.count (fun i ↦ π.1.label i = l) j, Nat.nth_count hj⟩⟩

/-- Every index $j$ with label $l$ is attained by `nthLabelPos l`. -/
theorem SingletonInfLabeledPartition.exists_nthLabelPos_eq (π : SingletonInfLabeledPartition E)
    {l : E} {j : ℕ} (hj : π.1.label j = l) : ∃ m : ℕ, π.nthLabelPos l m = j := by
  classical
  exact ⟨Nat.count (fun i ↦ π.1.label i = l) j, Nat.nth_count hj⟩

/-- `SingletonInfLabeledPartition E` is nonempty whenever `E` is finite and nonempty. -/
instance SingletonInfLabeledPartition.instNonempty [Finite E] [Nonempty E] :
    Nonempty (SingletonInfLabeledPartition E) :=
  let ⟨π, hπ⟩ := LabeledPartition.exists_isSingletonInf (E := E); ⟨⟨π, hπ⟩⟩

end SingletonSubspaces

section CylinderMeasurability

variable {E : Type*}

/-- The cylinder $\sigma$-algebra on `LabeledPartition E`. -/
instance instMeasurableSpaceLabeledPartition : MeasurableSpace (LabeledPartition E) :=
  ⨆ n : ℕ, MeasurableSpace.comap (LabeledPartition.restrict n) ⊤

/-- Every prefix restriction $\rho_n : \mathcal{P}_{\infty, E} \to \mathcal{P}_{n, E}$ is
measurable. -/
theorem measurable_restrict (n : ℕ) : Measurable (LabeledPartition.restrict (E := E) n) :=
  measurable_iff_comap_le.mpr
    (le_iSup (fun m ↦ MeasurableSpace.comap (LabeledPartition.restrict (E := E) m) ⊤) n)

/-- A map $f : \Omega \to \mathcal{P}_{\infty, E}$ is measurable iff every $\rho_n \circ f$ is
measurable. -/
theorem measurable_to_labeledPartition_iff {Ω : Type*} [MeasurableSpace Ω]
    {f : Ω → LabeledPartition E} :
    Measurable f ↔ ∀ n : ℕ, Measurable (LabeledPartition.restrict n ∘ f) := by
  rw [measurable_iff_comap_le, instMeasurableSpaceLabeledPartition, MeasurableSpace.comap_iSup,
    iSup_le_iff]
  exact forall_congr' fun n ↦ by rw [MeasurableSpace.comap_comp, ← measurable_iff_comap_le]

/-- Every coincidence event $\{\pi \mid i \sim_\pi j\}$ is measurable on `LabeledPartition E`. -/
theorem measurableSet_rel (i j : ℕ) : MeasurableSet {π : LabeledPartition E | π.rel.r i j} :=
  measurable_restrict (max i j + 1) (t := {π' | π'.rel.r ⟨i, by omega⟩ ⟨j, by omega⟩}) trivial

/-- For every $i \in \mathbb{N}$, $\pi \mapsto \pi.\mathrm{label}(i)$ is measurable into any
measurable space `E`. -/
theorem measurable_label [MeasurableSpace E] (i : ℕ) :
    Measurable (fun π : LabeledPartition E ↦ π.label i) :=
  (Measurable.of_discrete (f := fun π' : FinLabeledPartition (i + 1) E ↦
    π'.label ⟨i, by omega⟩)).comp (measurable_restrict (i + 1))

private theorem measurableSet_label_eq (i : ℕ) (k : E) :
    MeasurableSet {π : LabeledPartition E | π.label i = k} :=
  measurable_restrict (i + 1) (t := {π' | π'.label ⟨i, by omega⟩ = k}) trivial

/-- For every label $k \in E$ and $m \in \mathbb{N}$, the $k$-block leader event is measurable. -/
theorem measurableSet_isLabelBlockLeader (k : E) (m : ℕ) :
    MeasurableSet {π : LabeledPartition E | π.IsLabelBlockLeader k m} := by
  have h_eq : {π : LabeledPartition E | π.IsLabelBlockLeader k m} =
      (⋂ r ∈ Finset.range m, {π : LabeledPartition E | π.rel.r r m}ᶜ) ∩
        {π : LabeledPartition E | π.label m = k} := by
    ext π
    simp only [Set.mem_ofPred_eq, LabeledPartition.isLabelBlockLeader_iff,
      isBlockLeader_iff_forall_lt, Set.mem_inter_iff, Set.mem_iInter, Finset.mem_range,
      Set.mem_compl_iff]
  rw [h_eq]
  exact (Finset.measurableSet_biInter _ fun r _ ↦ (measurableSet_rel r m).compl).inter
    (measurableSet_label_eq m k)

/-- For every $k \in E$ and $m \in \mathbb{N}$, `labelLeaderRank k m` is measurable. -/
theorem measurable_labelLeaderRank (k : E) (m : ℕ) :
    Measurable (fun π : LabeledPartition E ↦ π.labelLeaderRank k m) := by
  classical
  have h_eq : (fun π : LabeledPartition E ↦ π.labelLeaderRank k m) =
      fun π ↦ ∑ r ∈ Finset.range m,
        ({π' : LabeledPartition E | π'.IsLabelBlockLeader k r}).indicator
          (1 : LabeledPartition E → ℕ) π := by
    ext π
    have hset : {r : ℕ | r < m ∧ π.IsLabelBlockLeader k r} =
        ((Finset.range m).filter (fun r ↦ π.IsLabelBlockLeader k r) : Set ℕ) := by ext r; simp
    rw [LabeledPartition.labelLeaderRank_def, hset, Set.ncard_coe_finset, Finset.card_eq_sum_ones,
      ← Finset.sum_indicator_subset _ (Finset.filter_subset _ _)]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    by_cases h : π.IsLabelBlockLeader k r
    · rw [Set.indicator_of_mem (Finset.mem_filter.mpr ⟨hr, h⟩),
        Set.indicator_of_mem (h : π ∈ _)]; rfl
    · rw [Set.indicator_of_notMem (fun hm ↦ h (Finset.mem_filter.mp hm).2),
        Set.indicator_of_notMem (h : π ∉ _)]
  rw [h_eq]
  exact Finset.measurable_sum _ fun r _ ↦
    measurable_const.indicator (measurableSet_isLabelBlockLeader k r)

/-- For every $k \in E$ and $s, j \in \mathbb{N}$, $\{\pi \mid j \in A_{k, s}(\pi)\}$ is
measurable. -/
theorem measurableSet_mem_labelBlock (k : E) (s j : ℕ) :
    MeasurableSet {π : LabeledPartition E | j ∈ π.labelBlock k s} := by
  have h_eq : {π : LabeledPartition E | j ∈ π.labelBlock k s} =
      ⋃ m : ℕ, {π : LabeledPartition E | π.IsLabelBlockLeader k m} ∩
        ((fun π : LabeledPartition E ↦ π.labelLeaderRank k m) ⁻¹' {s}) ∩
        {π : LabeledPartition E | π.rel.r m j} := by
    ext π
    simp only [Set.mem_ofPred_eq, LabeledPartition.mem_labelBlock_iff_exists_leader,
      Set.mem_iUnion, Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff]
    exact ⟨fun ⟨m, h1, h2, h3⟩ ↦ ⟨m, ⟨h1, h2⟩, h3⟩, fun ⟨m, ⟨h1, h2⟩, h3⟩ ↦ ⟨m, h1, h2, h3⟩⟩
  rw [h_eq]
  exact MeasurableSet.iUnion fun m ↦
    ((measurableSet_isLabelBlockLeader k m).inter
      (measurable_labelLeaderRank k m (MeasurableSet.singleton s))).inter (measurableSet_rel m j)

/-- The family of finite prefix cylinder sets $\rho_n^{-1}(\{\pi'\})$ in `LabeledPartition E`. -/
def labeledPartitionCylinders (E : Type*) : Set (Set (LabeledPartition E)) :=
  {S | ∃ (n : ℕ) (π' : FinLabeledPartition n E), S = LabeledPartition.restrict n ⁻¹' {π'}}

lemma labeledPartitionCylinders_def (E : Type*) :
    labeledPartitionCylinders E =
      {S | ∃ (n : ℕ) (π' : FinLabeledPartition n E), S = LabeledPartition.restrict n ⁻¹' {π'}} :=
  rfl

/-- The cylinder sets `labeledPartitionCylinders E` form a $\pi$-system. -/
theorem isPiSystem_labeledPartitionCylinders (E : Type*) :
    IsPiSystem (labeledPartitionCylinders E) := by
  rintro _ ⟨n₁, π₁, rfl⟩ _ ⟨n₂, π₂, rfl⟩ ⟨π₀, hπ₁, hπ₂⟩
  simp only [Set.mem_preimage, Set.mem_singleton_iff] at hπ₁ hπ₂
  rcases le_total n₁ n₂ with hle | hle
  · refine ⟨n₂, π₂, Set.ext fun π ↦ ⟨fun h ↦ h.2, fun h ↦ ⟨?_, h⟩⟩⟩
    change π.restrict n₁ = π₁
    rw [← LabeledPartition.restrictLe_restrict hle, h, ← hπ₂,
      LabeledPartition.restrictLe_restrict hle, hπ₁]
  · refine ⟨n₁, π₁, Set.ext fun π ↦ ⟨fun h ↦ h.1, fun h ↦ ⟨h, ?_⟩⟩⟩
    change π.restrict n₂ = π₂
    rw [← LabeledPartition.restrictLe_restrict hle, h, ← hπ₁,
      LabeledPartition.restrictLe_restrict hle, hπ₂]

/-- When `E` is countable, `labeledPartitionCylinders E` generates the cylinder $\sigma$-algebra on
`LabeledPartition E`. -/
theorem generateFrom_labeledPartitionCylinders (E : Type*) [Countable E] :
    MeasurableSpace.generateFrom (labeledPartitionCylinders E) =
      instMeasurableSpaceLabeledPartition := by
  refine le_antisymm (MeasurableSpace.generateFrom_le fun _ ⟨n, _, h⟩ ↦ h ▸ measurable_restrict n
    trivial) (iSup_le fun n _ hS ↦ ?_)
  rcases hS with ⟨A, -, rfl⟩
  have h_eq : LabeledPartition.restrict n ⁻¹' A =
      ⋃ π' : FinLabeledPartition n E, ⋃ (_ : π' ∈ A), LabeledPartition.restrict n ⁻¹' {π'} := by
    ext π; simp
  rw [h_eq]
  exact MeasurableSet.iUnion fun π' ↦ MeasurableSet.iUnion fun _ ↦
    MeasurableSpace.measurableSet_generateFrom ⟨n, π', rfl⟩

/-- When `E` is countable, $\mathcal{S}_{\infty, E}$ is measurable in `LabeledPartition E`. -/
theorem measurableSet_isSingletonInf [Countable E] :
    MeasurableSet {π : LabeledPartition E | π.IsSingletonInf} := by
  have h_eq : {π : LabeledPartition E | π.IsSingletonInf} =
      (⋂ i : ℕ, ⋂ j : ℕ, ⋂ (_ : i ≠ j), {π : LabeledPartition E | π.rel.r i j}ᶜ) ∩
        (⋂ k : E, ⋂ M : ℕ, ⋃ j : ℕ, ⋃ (_ : M < j),
          {π : LabeledPartition E | π.label j = k}) := by
    ext π
    simp only [Set.mem_ofPred_eq, LabeledPartition.isSingletonInf_iff, Set.mem_inter_iff,
      Set.mem_iInter, Set.mem_compl_iff, Set.mem_iUnion, Set.infinite_iff_exists_gt,
      LabeledPartition.mem_labelSet_iff]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨fun i j hij hr ↦ hij (h1 i j hr), fun k M ↦
        let ⟨j, hj, hMj⟩ := h2 k M; ⟨j, hMj, hj⟩⟩,
      fun ⟨h1, h2⟩ ↦ ⟨fun i j hr ↦ by_contra fun hij ↦ h1 i j hij hr, fun k M ↦
        let ⟨j, hMj, hj⟩ := h2 k M; ⟨j, hj, hMj⟩⟩⟩
  rw [h_eq]
  exact (MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun j ↦
      MeasurableSet.iInter fun _ ↦ (measurableSet_rel i j).compl).inter
    (MeasurableSet.iInter fun k ↦ MeasurableSet.iInter fun M ↦
      MeasurableSet.iUnion fun j ↦ MeasurableSet.iUnion fun _ ↦ measurableSet_label_eq j k)

/-- The family of finite prefix cylinder sets $\rho_n^{-1}(\{\eta\})$ in
`SingletonInfLabeledPartition E`. -/
def singletonInfCylinders (E : Type*) : Set (Set (SingletonInfLabeledPartition E)) :=
  {S | ∃ (n : ℕ) (η : FinSingletonLabeledPartition n E),
    S = SingletonInfLabeledPartition.restrict n ⁻¹' {η}}

lemma singletonInfCylinders_def (E : Type*) :
    singletonInfCylinders E =
      {S | ∃ (n : ℕ) (η : FinSingletonLabeledPartition n E),
        S = SingletonInfLabeledPartition.restrict n ⁻¹' {η}} := rfl

/-- Every prefix restriction $\rho_n : \mathcal{S}_{\infty, E} \to \mathcal{S}_{n, E}$ is
measurable. -/
theorem measurable_singletonInf_restrict (n : ℕ) :
    Measurable (SingletonInfLabeledPartition.restrict (E := E) n) :=
  ((measurable_restrict n).comp measurable_subtype_coe).subtype_mk

/-- A map $f : \Omega \to \mathcal{S}_{\infty, E}$ is measurable iff every $\rho_n \circ f$ is
measurable. -/
theorem measurable_to_singletonInf_iff {Ω : Type*} [MeasurableSpace Ω]
    {f : Ω → SingletonInfLabeledPartition E} :
    Measurable f ↔ ∀ n : ℕ, Measurable (SingletonInfLabeledPartition.restrict n ∘ f) :=
  ⟨fun hf n ↦ (measurable_singletonInf_restrict n).comp hf,
    fun h ↦ Measurable.subtype_mk (measurable_to_labeledPartition_iff.mpr fun n ↦
      measurable_subtype_coe.comp (h n))⟩

/-- The cylinder sets `singletonInfCylinders E` form a $\pi$-system. -/
theorem isPiSystem_singletonInfCylinders (E : Type*) : IsPiSystem (singletonInfCylinders E) := by
  rintro _ ⟨n₁, η₁, rfl⟩ _ ⟨n₂, η₂, rfl⟩ ⟨π₀, hη₁, hη₂⟩
  simp only [Set.mem_preimage, Set.mem_singleton_iff] at hη₁ hη₂
  rcases le_total n₁ n₂ with hle | hle
  · refine ⟨n₂, η₂, Set.ext fun π ↦ ⟨fun h ↦ h.2, fun h ↦ ⟨?_, h⟩⟩⟩
    change π.restrict n₁ = η₁
    rw [← SingletonInfLabeledPartition.restrictLe_restrict hle, h, ← hη₂,
      SingletonInfLabeledPartition.restrictLe_restrict hle, hη₁]
  · refine ⟨n₁, η₁, Set.ext fun π ↦ ⟨fun h ↦ h.1, fun h ↦ ⟨h, ?_⟩⟩⟩
    change π.restrict n₂ = η₂
    rw [← SingletonInfLabeledPartition.restrictLe_restrict hle, h, ← hη₁,
      SingletonInfLabeledPartition.restrictLe_restrict hle, hη₂]

/-- When `E` is countable, `singletonInfCylinders E` generates the subspace $\sigma$-algebra on
`SingletonInfLabeledPartition E`. -/
theorem generateFrom_singletonInfCylinders (E : Type*) [Countable E] :
    MeasurableSpace.generateFrom (singletonInfCylinders E) =
      (inferInstance : MeasurableSpace (SingletonInfLabeledPartition E)) := by
  refine le_antisymm (MeasurableSpace.generateFrom_le fun _ ⟨n, _, h⟩ ↦
    h ▸ measurable_singletonInf_restrict n MeasurableSet.of_discrete) ?_
  change MeasurableSpace.comap Subtype.val instMeasurableSpaceLabeledPartition ≤ _
  rw [← generateFrom_labeledPartitionCylinders E, MeasurableSpace.comap_generateFrom]
  refine MeasurableSpace.generateFrom_le ?_
  rintro _ ⟨_, ⟨n, π', rfl⟩, rfl⟩
  by_cases hsing : π'.IsSingleton
  · have h_eq : (Subtype.val ⁻¹' (LabeledPartition.restrict n ⁻¹' {π'}) :
        Set (SingletonInfLabeledPartition E)) =
        SingletonInfLabeledPartition.restrict n ⁻¹' {⟨π', hsing⟩} := by
      ext π; simp [Subtype.ext_iff]
    rw [h_eq]; exact MeasurableSpace.measurableSet_generateFrom ⟨n, ⟨π', hsing⟩, rfl⟩
  · have h_eq : (Subtype.val ⁻¹' (LabeledPartition.restrict n ⁻¹' {π'}) :
        Set (SingletonInfLabeledPartition E)) = ∅ := by
      ext π; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
      exact fun heq ↦ hsing (heq ▸ (π.restrict n).2)
    rw [h_eq]
    exact @MeasurableSet.empty _ (MeasurableSpace.generateFrom (singletonInfCylinders E))

private noncomputable def embedLP (π : LabeledPartition E) : (ℕ → ℕ → Bool) × (ℕ → E) := by
  classical
  exact (fun i j ↦ decide (π.rel.r i j), π.label)

private lemma embedLP_injective : Function.Injective (embedLP (E := E)) := by
  classical
  intro π₁ π₂ h
  refine LabeledPartition.ext (Setoid.ext fun i j ↦ ?_) (congrArg Prod.snd h)
  simpa only [embedLP, decide_eq_decide] using congrFun (congrFun (congrArg Prod.fst h) i) j

private lemma range_embedLP_eq :
    Set.range (embedLP (E := E)) =
      (⋂ i : ℕ, {x : (ℕ → ℕ → Bool) × (ℕ → E) | x.1 i i = true}) ∩
      (⋂ i : ℕ, ⋂ j : ℕ, {x : (ℕ → ℕ → Bool) × (ℕ → E) | x.1 i j = x.1 j i}) ∩
      (⋂ i : ℕ, ⋂ j : ℕ, ⋂ k : ℕ,
        {x : (ℕ → ℕ → Bool) × (ℕ → E) | x.1 i j = false} ∪
        {x : (ℕ → ℕ → Bool) × (ℕ → E) | x.1 j k = false} ∪
        {x : (ℕ → ℕ → Bool) × (ℕ → E) | x.1 i k = true}) ∩
      (⋂ i : ℕ, ⋂ j : ℕ,
        {x : (ℕ → ℕ → Bool) × (ℕ → E) | x.1 i j = false} ∪
        {x : (ℕ → ℕ → Bool) × (ℕ → E) | x.2 i = x.2 j}) := by
  classical
  ext ⟨r, l⟩
  simp only [Set.mem_range, Set.mem_inter_iff, Set.mem_iInter, Set.mem_union, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨π, hπ⟩; cases hπ
    refine ⟨⟨⟨fun i ↦ by simp,
      fun i j ↦ by simp only [decide_eq_decide]; exact ⟨π.rel.symm, π.rel.symm⟩⟩,
      fun i j k ↦ ?_⟩, fun i j ↦ ?_⟩
    · by_cases hij : π.rel.r i j
      · by_cases hjk : π.rel.r j k
        · exact Or.inr (by simp [π.rel.trans hij hjk])
        · exact Or.inl (Or.inr (by simp [hjk]))
      · exact Or.inl (Or.inl (by simp [hij]))
    · by_cases hij : π.rel.r i j
      · exact Or.inr (π.label_congr hij)
      · exact Or.inl (by simp [hij])
  · rintro ⟨⟨⟨hrefl, hsymm⟩, htrans⟩, hcongr⟩
    let eqv : Setoid ℕ :=
      { r := fun i j ↦ r i j = true
        iseqv := ⟨hrefl, fun h ↦ (hsymm _ _).symm.trans h, fun hij hjk ↦ by
          rcases htrans _ _ _ with (h | h) | h
          · exact absurd (h.symm.trans hij) Bool.false_ne_true
          · exact absurd (h.symm.trans hjk) Bool.false_ne_true
          · exact h⟩ }
    refine ⟨⟨eqv, l, fun {i j} hij ↦ (hcongr i j).resolve_left fun h ↦
      Bool.false_ne_true (h.symm.trans hij)⟩, Prod.ext ?_ rfl⟩
    ext i j
    dsimp only [embedLP]
    cases h : r i j
    · exact decide_eq_false fun h' ↦ Bool.false_ne_true (h.symm.trans h')
    · exact decide_eq_true h

/-- When `E` is countable, `LabeledPartition E` with its cylinder $\sigma$-algebra is a standard
Borel space. -/
instance instStandardBorelSpaceLabeledPartition [Countable E] :
    StandardBorelSpace (LabeledPartition E) := by
  classical
  let mE : MeasurableSpace E := ⊤
  have _ : DiscreteMeasurableSpace E := ⟨fun _ ↦ trivial⟩
  let X := (ℕ → ℕ → Bool) × (ℕ → E)
  have hmeas_embed : Measurable (embedLP (E := E)) := by
    refine Measurable.prodMk (measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j s _ ↦ ?_)
      (measurable_pi_iff.mpr fun i ↦ measurable_label i)
    by_cases ht : true ∈ s <;> by_cases hf : false ∈ s
    · have h : (fun π : LabeledPartition E ↦ decide (π.rel.r i j)) ⁻¹' s = Set.univ := by
        ext π; cases h' : decide (π.rel.r i j) <;> simp [h', ht, hf]
      rw [h]; exact MeasurableSet.univ
    · have h : (fun π : LabeledPartition E ↦ decide (π.rel.r i j)) ⁻¹' s =
          {π : LabeledPartition E | π.rel.r i j} := by
        ext π; cases h' : decide (π.rel.r i j) <;> simp_all
      rw [h]; exact measurableSet_rel i j
    · have h : (fun π : LabeledPartition E ↦ decide (π.rel.r i j)) ⁻¹' s =
          {π : LabeledPartition E | π.rel.r i j}ᶜ := by
        ext π; cases h' : decide (π.rel.r i j) <;> simp_all
      rw [h]; exact (measurableSet_rel i j).compl
    · have h : (fun π : LabeledPartition E ↦ decide (π.rel.r i j)) ⁻¹' s = ∅ := by
        ext π; cases h' : decide (π.rel.r i j) <;> simp [h', ht, hf]
      rw [h]; exact MeasurableSet.empty
  have hmeas_range : MeasurableSet (Set.range (embedLP (E := E))) := by
    rw [range_embedLP_eq]
    have h1 : ∀ i j : ℕ, Measurable (fun x : X ↦ x.1 i j) := fun i j ↦
      (measurable_pi_apply j).comp ((measurable_pi_apply i).comp measurable_fst)
    have h2 : ∀ i : ℕ, Measurable (fun x : X ↦ x.2 i) := fun i ↦
      (measurable_pi_apply i).comp measurable_snd
    refine (((MeasurableSet.iInter fun i ↦ h1 i i (MeasurableSet.singleton true)).inter
      (MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun j ↦
        measurableSet_eq_fun (h1 i j) (h1 j i))).inter
      (MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun j ↦ MeasurableSet.iInter fun k ↦
        ((h1 i j (MeasurableSet.singleton false)).union
          (h1 j k (MeasurableSet.singleton false))).union
          (h1 i k (MeasurableSet.singleton true)))).inter
      (MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun j ↦
        (h1 i j (MeasurableSet.singleton false)).union (measurableSet_eq_fun (h2 i) (h2 j)))
  have hcomap_eq : instMeasurableSpaceLabeledPartition =
      MeasurableSpace.comap (embedLP (E := E)) inferInstance := by
    refine le_antisymm ?_ (measurable_iff_comap_le.mp hmeas_embed)
    rw [← generateFrom_labeledPartitionCylinders E]
    refine MeasurableSpace.generateFrom_le ?_
    rintro _ ⟨n, π', rfl⟩
    let A : Set X :=
      (⋂ i : Fin n, ⋂ j : Fin n, {x : X | x.1 i.val j.val = decide (π'.rel.r i j)}) ∩
      (⋂ i : Fin n, {x : X | x.2 i.val = π'.label i})
    have hA : MeasurableSet A :=
      (MeasurableSet.iInter fun i : Fin n ↦ MeasurableSet.iInter fun j : Fin n ↦
        ((measurable_pi_apply j.val).comp ((measurable_pi_apply i.val).comp measurable_fst))
          (MeasurableSet.singleton _)).inter
        (MeasurableSet.iInter fun i : Fin n ↦
          ((measurable_pi_apply i.val).comp measurable_snd) (MeasurableSet.singleton _))
    refine ⟨A, hA, ?_⟩
    ext π
    simp only [A, Set.mem_preimage, Set.mem_inter_iff, Set.mem_iInter, Set.mem_singleton_iff]
    change ((∀ i j : Fin n, decide (π.rel.r i.val j.val) = decide (π'.rel.r i j)) ∧
        ∀ i : Fin n, π.label i.val = π'.label i) ↔ π.restrict n = π'
    simp only [decide_eq_decide]
    refine ⟨fun ⟨hr, hl⟩ ↦ FinLabeledPartition.ext (Setoid.ext hr) (funext hl), fun heq ↦
      ⟨fun i j ↦ by
          simpa only [LabeledPartition.restrict_rel, eq_iff_iff] using
            congrArg (fun p : FinLabeledPartition n E ↦ p.rel.r i j) heq,
       fun i ↦ congrArg (fun p : FinLabeledPartition n E ↦ p.label i) heq⟩⟩
  have _ : StandardBorelSpace (Set.range (embedLP (E := E))) := hmeas_range.standardBorel
  let u := upgradeStandardBorel (Set.range (embedLP (E := E)))
  let τS : TopologicalSpace (Set.range (embedLP (E := E))) := u.toTopologicalSpace
  have hBS : @BorelSpace (Set.range (embedLP (E := E))) τS _ := u.toBorelSpace
  have hPS : @PolishSpace (Set.range (embedLP (E := E))) τS := u.toPolishSpace
  let e : LabeledPartition E ≃ Set.range (embedLP (E := E)) :=
    Equiv.ofInjective embedLP embedLP_injective
  let τ : TopologicalSpace (LabeledPartition E) := TopologicalSpace.induced e τS
  let h_homeo : @Homeomorph (LabeledPartition E) (Set.range (embedLP (E := E))) τ τS :=
    { toEquiv := e
      continuous_toFun := continuous_induced_dom (f := e) (t := τS)
      continuous_invFun :=
        (continuous_induced_rng (f := e) (g := e.symm) (t₁ := τS) (t₂ := τS)).mpr
          (by rw [Equiv.self_comp_symm]; exact @continuous_id _ τS) }
  have hPolish : @PolishSpace (LabeledPartition E) τ :=
    @Topology.IsClosedEmbedding.polishSpace _ _ τ τS hPS _ h_homeo.isClosedEmbedding
  have hBorel : @BorelSpace (LabeledPartition E) τ instMeasurableSpaceLabeledPartition := by
    refine ⟨?_⟩
    have h1 : @borel (LabeledPartition E) τ =
        MeasurableSpace.comap e (@borel (Set.range (embedLP (E := E))) τS) := by
      simpa [τ] using
        (@borel_comap _ _ (e : LabeledPartition E → Set.range (embedLP (E := E))) τS)
    rw [hcomap_eq, h1, ← @BorelSpace.measurable_eq _ τS _ hBS]
    change MeasurableSpace.comap (Subtype.val ∘ e) _ =
      MeasurableSpace.comap e (MeasurableSpace.comap Subtype.val _)
    exact MeasurableSpace.comap_comp.symm
  exact ⟨τ, hBorel, hPolish⟩

/-- When `E` is countable, `SingletonInfLabeledPartition E` is a standard Borel space. -/
instance instStandardBorelSpaceSingletonInfLabeledPartition [Countable E] :
    StandardBorelSpace (SingletonInfLabeledPartition E) :=
  measurableSet_isSingletonInf.standardBorel

end CylinderMeasurability

section PermutationActions

variable {E : Type*}

/-- Left permutation action on `LabeledPartition E`. -/
def LabeledPartition.perm (σ : Equiv.Perm ℕ) (π : LabeledPartition E) : LabeledPartition E :=
  ⟨π.rel.comap σ.symm, fun i ↦ π.label (σ.symm i), fun h ↦ π.label_congr h⟩

lemma LabeledPartition.perm_def (σ : Equiv.Perm ℕ) (π : LabeledPartition E) :
    π.perm σ = ⟨π.rel.comap σ.symm, fun i ↦ π.label (σ.symm i), fun h ↦ π.label_congr h⟩ := rfl

/-- Left `MulAction` of `Equiv.Perm ℕ` on `LabeledPartition E`. -/
instance instMulActionPermLabeledPartition : MulAction (Equiv.Perm ℕ) (LabeledPartition E) where
  smul := LabeledPartition.perm
  one_smul π := by ext i j <;> rfl
  mul_smul _ _ _ := LabeledPartition.ext (Setoid.ext fun _ _ ↦ Iff.rfl) rfl

@[simp]
lemma LabeledPartition.smul_rel (σ : Equiv.Perm ℕ) (π : LabeledPartition E) (i j : ℕ) :
    (σ • π).rel.r i j ↔ π.rel.r (σ.symm i) (σ.symm j) := Iff.rfl

@[simp, grind =]
lemma LabeledPartition.smul_label (σ : Equiv.Perm ℕ) (π : LabeledPartition E) (i : ℕ) :
    (σ • π).label i = π.label (σ.symm i) := rfl

@[simp, grind =]
lemma LabeledPartition.smul_labelSet (σ : Equiv.Perm ℕ) (π : LabeledPartition E) (k : E) :
    (σ • π).labelSet k = σ '' π.labelSet k := by
  ext j; simp only [LabeledPartition.mem_labelSet_iff, LabeledPartition.smul_label, Set.mem_image]
  exact ⟨fun h ↦ ⟨σ.symm j, h, σ.apply_symm_apply j⟩,
    fun ⟨i, hi, hij⟩ ↦ by rw [← hij, σ.symm_apply_apply]; exact hi⟩

/-- Left permutation action on `FinLabeledPartition n E`. -/
def FinLabeledPartition.perm {n : ℕ} (σ : Equiv.Perm (Fin n)) (π : FinLabeledPartition n E) :
    FinLabeledPartition n E :=
  ⟨π.rel.comap σ.symm, fun i ↦ π.label (σ.symm i), fun h ↦ π.label_congr h⟩

lemma FinLabeledPartition.perm_def {n : ℕ} (σ : Equiv.Perm (Fin n)) (π : FinLabeledPartition n E) :
    π.perm σ = ⟨π.rel.comap σ.symm, fun i ↦ π.label (σ.symm i), fun h ↦ π.label_congr h⟩ := rfl

/-- Left `MulAction` of `Equiv.Perm (Fin n)` on `FinLabeledPartition n E`. -/
instance instMulActionPermFinLabeledPartition {n : ℕ} :
    MulAction (Equiv.Perm (Fin n)) (FinLabeledPartition n E) where
  smul := FinLabeledPartition.perm
  one_smul π := by ext i j <;> rfl
  mul_smul _ _ _ := FinLabeledPartition.ext (Setoid.ext fun _ _ ↦ Iff.rfl) rfl

@[simp]
lemma FinLabeledPartition.smul_rel {n : ℕ} (σ : Equiv.Perm (Fin n)) (π : FinLabeledPartition n E)
    (i j : Fin n) : (σ • π).rel.r i j ↔ π.rel.r (σ.symm i) (σ.symm j) := Iff.rfl

@[simp, grind =]
lemma FinLabeledPartition.smul_label {n : ℕ} (σ : Equiv.Perm (Fin n)) (π : FinLabeledPartition n E)
    (i : Fin n) : (σ • π).label i = π.label (σ.symm i) := rfl

/-- Left permutation action on `SingletonInfLabeledPartition E`. -/
def SingletonInfLabeledPartition.perm (σ : Equiv.Perm ℕ) (π : SingletonInfLabeledPartition E) :
    SingletonInfLabeledPartition E :=
  ⟨σ • π.1,
    ⟨fun _ _ h ↦ σ.symm.injective (π.2.1 _ _ h),
     fun k ↦ by rw [LabeledPartition.smul_labelSet]; exact (π.2.2 k).image σ.injective.injOn⟩⟩

lemma SingletonInfLabeledPartition.perm_def (σ : Equiv.Perm ℕ)
    (π : SingletonInfLabeledPartition E) : (π.perm σ).1 = σ • π.1 := rfl

/-- Left `MulAction` of `Equiv.Perm ℕ` on `SingletonInfLabeledPartition E`. -/
instance instMulActionPermSingletonInfLabeledPartition :
    MulAction (Equiv.Perm ℕ) (SingletonInfLabeledPartition E) where
  smul := SingletonInfLabeledPartition.perm
  one_smul π := Subtype.ext (one_smul (Equiv.Perm ℕ) π.1)
  mul_smul σ τ π := Subtype.ext (mul_smul σ τ π.1)

@[simp, grind =]
lemma SingletonInfLabeledPartition.coe_smul (σ : Equiv.Perm ℕ)
    (π : SingletonInfLabeledPartition E) :
    ((σ • π : SingletonInfLabeledPartition E) : LabeledPartition E) =
      σ • (π : LabeledPartition E) := rfl

/-- Equivariance of prefix restriction under permutations fixing all indices $\ge n$. -/
theorem LabeledPartition.restrict_smul_of_support_subset (σ : Equiv.Perm ℕ)
    (π : LabeledPartition E) (n : ℕ) (hσ : ∀ k ≥ n, σ k = k) :
    (σ • π).restrict n = σ.restrictFin n hσ • π.restrict n :=
  FinLabeledPartition.ext
    (Setoid.ext fun _ _ ↦ by
      simp only [LabeledPartition.restrict_rel, LabeledPartition.smul_rel,
        FinLabeledPartition.smul_rel, Equiv.Perm.restrictFin_symm_apply_val])
    (funext fun _ ↦ by
      simp only [LabeledPartition.restrict_label, LabeledPartition.smul_label,
        FinLabeledPartition.smul_label, Equiv.Perm.restrictFin_symm_apply_val])

/-- The permutation action $\pi \mapsto \sigma \cdot \pi$ on `LabeledPartition E` is measurable. -/
theorem measurable_smul_labeledPartition (σ : Equiv.Perm ℕ) :
    Measurable (fun π : LabeledPartition E ↦ σ • π) := by
  refine measurable_to_labeledPartition_iff.mpr fun n ↦ ?_
  let N : ℕ := (Finset.univ.image fun i : Fin n ↦ σ.symm i.val).sup id + 1
  have hlt : ∀ i : Fin n, σ.symm i.val < N := fun i ↦ by
    have hle : σ.symm i.val ≤ (Finset.univ.image fun j : Fin n ↦ σ.symm j.val).sup id :=
      Finset.le_sup (f := id) (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩)
    omega
  let g : FinLabeledPartition N E → FinLabeledPartition n E := fun π' ↦
    ⟨π'.rel.comap fun i ↦ ⟨σ.symm i.val, hlt i⟩, fun i ↦ π'.label ⟨σ.symm i.val, hlt i⟩,
      fun h ↦ π'.label_congr h⟩
  have h_eq : (LabeledPartition.restrict n ∘ fun π : LabeledPartition E ↦ σ • π) =
      g ∘ LabeledPartition.restrict N :=
    funext fun _ ↦ FinLabeledPartition.ext (Setoid.ext fun _ _ ↦ Iff.rfl) rfl
  rw [h_eq]; exact Measurable.of_discrete.comp (measurable_restrict N)

/-- The permutation action on `SingletonInfLabeledPartition E` is measurable. -/
theorem measurable_smul_singletonInf (σ : Equiv.Perm ℕ) :
    Measurable (fun π : SingletonInfLabeledPartition E ↦ σ • π) :=
  ((measurable_smul_labeledPartition σ).comp measurable_subtype_coe).subtype_mk

/-- Finitary prefix transitivity on $\mathcal{S}_{\infty, E}$: for every $\pi_0 \in
\mathcal{S}_{\infty, E}$ and $\eta \in \mathcal{S}_{n, E}$, there exists
$\sigma \in \mathrm{Perm}_{\mathrm{fin}}(\mathbb{N})$ with $\rho_n(\sigma \cdot \pi_0) = \eta$. -/
theorem exists_finitary_perm_restrict_eq (π₀ : SingletonInfLabeledPartition E) {n : ℕ}
    (η : FinSingletonLabeledPartition n E) :
    ∃ σ ∈ Equiv.Perm.finitary ℕ, (σ • π₀).restrict n = η := by
  let g : Fin n → ℕ := fun i ↦ π₀.nthLabelPos (η.1.label i) i.val
  have hg_inj : Function.Injective g := fun i j hij ↦ by
    have hlab : η.1.label i = η.1.label j := by
      simpa only [g, SingletonInfLabeledPartition.label_nthLabelPos] using congrArg π₀.1.label hij
    have hij' : π₀.nthLabelPos (η.1.label j) i.val = π₀.nthLabelPos (η.1.label j) j.val := by
      simpa only [g, hlab] using hij
    exact Fin.ext ((π₀.nthLabelPos (η.1.label j)).injective hij')
  obtain ⟨σ, hσfin, hσval⟩ := Equiv.Perm.exists_finite_compl_fixedBy_apply_eq
    ⟨g, hg_inj⟩ Fin.valEmbedding
  refine ⟨σ, Equiv.Perm.mem_finitary.mpr hσfin, (finSingletonEquivFun n E).injective ?_⟩
  ext i
  have hsymm : σ.symm i.val = g i := (Equiv.symm_apply_eq σ).mpr (by simpa using (hσval i).symm)
  change π₀.1.label (σ.symm i.val) = η.1.label i
  rw [hsymm]; exact π₀.label_nthLabelPos (η.1.label i) i.val

end PermutationActions

end ProbabilityTheory
