module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Int.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Int.Interval
public import Mathlib.Order.Partition.Finpartition

import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.Group.Prod
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Translation-Invariant Linear Forms and Solution-Free Sets in Abelian Groups

This module provides foundational definitions and properties for translation-invariant linear
equations $c_1 x_1 + \dots + c_s x_s = 0$ over abelian groups $G$ and extremal solution-free
subsets of $\{1, \dots, N\} \subseteq \mathbb{Z}$.

## Main declarations

* `AdditiveCombinatorics.IsTranslationInvariant`: predicate asserting $s \ge 3$, $c_i \ne 0$ for all
  $i$, and $\sum_{i=1}^s c_i = 0$.
* `AdditiveCombinatorics.evalLinearForm`, `AdditiveCombinatorics.IsLinearSolution`,
  `AdditiveCombinatorics.IsTrivialLinearTuple`: evaluation of an integer linear form on an abelian
  group $G$ via $\mathbb{Z}$-scalar multiplication and triviality via endomorphism-vanishing
  coefficient sums on equal-coordinate fibers.
* `AdditiveCombinatorics.IsSolutionFree`: predicate asserting that every solution in $A^s$ is
  trivial.
* `AdditiveCombinatorics.extremalSolutionFree`: the maximum cardinality $r_L(N)$ of an
  $L$-free subset of $\{1, \dots, N\} \subseteq \mathbb{Z}$.
* `AdditiveCombinatorics.IsZeroSumPartition`, `AdditiveCombinatorics.IsPrimitiveFormOver`,
  `AdditiveCombinatorics.SameCoeffPartition`, `AdditiveCombinatorics.coeffPartitionGenus`:
  zero-sum coefficient partitions, primitivity, coefficient-partition invariance across groups,
  and Ruzsa's genus of a linear form.
* `AdditiveCombinatorics.IsSolutionFree.prod`: Cartesian products of $L$-free sets remain $L$-free
  whenever $L$ is primitive over $G$.
* `AdditiveCombinatorics.fourVarCoeffs`, `AdditiveCombinatorics.parabolaSet`,
  `AdditiveCombinatorics.isSolutionFree_parabolaSet`: four-variable forms $ax + by - cz - dw$ and
  Ruzsa's parabola construction over $\mathbb{F}_p$.
* `AdditiveCombinatorics.BeatingProductsHypothesis`: canonical hypothesis statement for beating
  product constructions in $\mathbb{F}_q^n$ for genus-one translation-invariant equations.
-/

@[expose] public section

namespace AdditiveCombinatorics

open Finset

section LinearForms

/-- A vector of integer coefficients `c : Fin s → ℤ` defines a *translation-invariant linear form*
$L(x_1, \dots, x_s) = \sum_{i=1}^s c_i x_i$ if $s \ge 3$, every coefficient $c_i$ is nonzero, and
$\sum_{i=1}^s c_i = 0$. -/
def IsTranslationInvariant {s : ℕ} (c : Fin s → ℤ) : Prop :=
  3 ≤ s ∧ (∀ i, c i ≠ 0) ∧ ∑ i, c i = 0

@[simp]
theorem isTranslationInvariant_iff {s : ℕ} (c : Fin s → ℤ) :
    IsTranslationInvariant c ↔ 3 ≤ s ∧ (∀ i, c i ≠ 0) ∧ ∑ i, c i = 0 :=
  Iff.rfl

/-- Evaluation of the integer linear form with coefficients `c` on a tuple `x : Fin s → G` in an
abelian group `G`. -/
def evalLinearForm {G : Type*} [AddCommGroup G] {s : ℕ} (c : Fin s → ℤ) (x : Fin s → G) : G :=
  ∑ i, c i • x i

@[simp]
theorem evalLinearForm_apply {G : Type*} [AddCommGroup G] {s : ℕ}
    (c : Fin s → ℤ) (x : Fin s → G) :
    evalLinearForm c x = ∑ i, c i • x i :=
  rfl

/-- A tuple `x : Fin s → G` is a *solution* to `c` if $\sum_{i=1}^s c_i x_i = 0$. -/
def IsLinearSolution {G : Type*} [AddCommGroup G] {s : ℕ} (c : Fin s → ℤ) (x : Fin s → G) : Prop :=
  evalLinearForm c x = 0

@[simp]
theorem isLinearSolution_iff {G : Type*} [AddCommGroup G] {s : ℕ}
    (c : Fin s → ℤ) (x : Fin s → G) :
    IsLinearSolution c x ↔ ∑ i, c i • x i = 0 :=
  Iff.rfl

/-- A tuple `x : Fin s → G` is *trivial* for `c` over `G` if on every equal-coordinate fiber
$T = \{j \in \mathrm{Fin}\,s : x_j = x_i\}$, the sum of coefficients $\sum_{j \in T} c_j$ acts as
the zero endomorphism of `G`. -/
def IsTrivialLinearTuple (G : Type*) [AddCommGroup G] {s : ℕ}
    (c : Fin s → ℤ) (x : Fin s → G) : Prop :=
  ∀ i : Fin s, ∀ g : G,
    (∑ j ∈ @Finset.filter (Fin s) (fun j ↦ x j = x i) (Classical.decPred _) univ, c j) • g = 0

/-- Helper characterization of `IsTrivialLinearTuple` with an explicit `DecidableEq` instance. -/
theorem isTrivialLinearTuple_iff_decEq (G : Type*) [AddCommGroup G] [DecidableEq G] {s : ℕ}
    (c : Fin s → ℤ) (x : Fin s → G) :
    IsTrivialLinearTuple G c x ↔
      ∀ i : Fin s, ∀ g : G, (∑ j ∈ univ.filter (fun j ↦ x j = x i), c j) • g = 0 := by
  unfold IsTrivialLinearTuple
  convert Iff.rfl

/-- Every trivial tuple for a linear form is automatically a solution. -/
theorem IsTrivialLinearTuple.isLinearSolution {G : Type*} [AddCommGroup G] {s : ℕ}
    {c : Fin s → ℤ} {x : Fin s → G} (hx : IsTrivialLinearTuple G c x) :
    IsLinearSolution c x := by
  classical
  rw [isLinearSolution_iff]
  have hpart :
      ∑ i : Fin s, c i • x i =
        ∑ v ∈ univ.image x, ∑ j ∈ univ.filter (fun j ↦ x j = v), c j • x j := by
    rw [← sum_biUnion]
    · congr 1
      ext j
      simp
    · intro v₁ _ v₂ _ hne
      dsimp [Function.onFun]
      rw [Finset.disjoint_left]
      intro j hj₁ hj₂
      simp only [mem_filter] at hj₁ hj₂
      exact hne (hj₁.2.symm.trans hj₂.2)
  rw [hpart]
  refine sum_eq_zero fun v hv ↦ ?_
  obtain ⟨i, -, rfl⟩ := mem_image.mp hv
  have hsum :
      ∑ j ∈ univ.filter (fun j ↦ x j = x i), c j • x j =
        (∑ j ∈ univ.filter (fun j ↦ x j = x i), c j) • x i := by
    calc ∑ j ∈ univ.filter (fun j ↦ x j = x i), c j • x j
      _ = ∑ j ∈ univ.filter (fun j ↦ x j = x i), c j • x i := by
        refine sum_congr rfl fun j hj ↦ ?_
        rw [(mem_filter.mp hj).2]
      _ = (∑ j ∈ univ.filter (fun j ↦ x j = x i), c j) • x i := by
        refine Finset.induction_on (univ.filter (fun j ↦ x j = x i)) (by simp) fun a S ha ih ↦ ?_
        rw [sum_insert ha, sum_insert ha, ih, add_smul]
  rw [hsum]
  exact (isTrivialLinearTuple_iff_decEq G c x).mp hx i (x i)

/-- Any constant tuple `(a, …, a)` is trivial whenever $\sum_{i=1}^s c_i = 0$. -/
theorem isTrivialLinearTuple_const (G : Type*) [AddCommGroup G] {s : ℕ}
    {c : Fin s → ℤ} (hc : ∑ i, c i = 0) (a : G) :
    IsTrivialLinearTuple G c (fun _ ↦ a) := by
  classical
  rw [isTrivialLinearTuple_iff_decEq]
  intro i g
  simp [hc]

/-- Over `ℤ`, a tuple is trivial iff the integer coefficient sum on each equal-coordinate fiber is
zero. -/
theorem isTrivialLinearTuple_int_iff {s : ℕ} (c : Fin s → ℤ) (x : Fin s → ℤ) :
    IsTrivialLinearTuple ℤ c x ↔
      ∀ i : Fin s, ∑ j ∈ univ.filter (fun j ↦ x j = x i), c j = 0 := by
  rw [isTrivialLinearTuple_iff_decEq]
  constructor
  · intro h i
    have hi := h i 1
    simpa using hi
  · intro h i g
    rw [h i, zero_zsmul]

/-- Over `ZMod m`, a tuple is trivial iff the coefficient sum on each equal-coordinate fiber
vanishes modulo `m`. -/
theorem isTrivialLinearTuple_zmod_iff (m : ℕ) {s : ℕ} (c : Fin s → ℤ) (x : Fin s → ZMod m) :
    IsTrivialLinearTuple (ZMod m) c x ↔
      ∀ i : Fin s, ((∑ j ∈ univ.filter (fun j ↦ x j = x i), c j : ℤ) : ZMod m) = 0 := by
  rw [isTrivialLinearTuple_iff_decEq]
  constructor
  · intro h i
    have hi := h i 1
    simpa [zsmul_eq_mul] using hi
  · intro h i g
    rw [zsmul_eq_mul, h i, zero_mul]

/-- A subset `A ⊆ G` is *$L$-free* (or *solution-free* for `c`) if every solution $x \in A^s$ to
$L(x) = 0$ is trivial. -/
def IsSolutionFree (G : Type*) [AddCommGroup G] {s : ℕ} (c : Fin s → ℤ) (A : Set G) : Prop :=
  ∀ x : Fin s → G, (∀ i, x i ∈ A) → IsLinearSolution c x → IsTrivialLinearTuple G c x

@[simp]
theorem isSolutionFree_iff (G : Type*) [AddCommGroup G] {s : ℕ} (c : Fin s → ℤ) (A : Set G) :
    IsSolutionFree G c A ↔
      ∀ x : Fin s → G, (∀ i, x i ∈ A) → IsLinearSolution c x → IsTrivialLinearTuple G c x :=
  Iff.rfl

/-- Every subset of an $L$-free set is $L$-free. -/
theorem IsSolutionFree.subset {G : Type*} [AddCommGroup G] {s : ℕ} {c : Fin s → ℤ}
    {A B : Set G} (hB : IsSolutionFree G c B) (hAB : A ⊆ B) :
    IsSolutionFree G c A :=
  fun x hx hsol ↦ hB x (fun i ↦ hAB (hx i)) hsol

/-- The empty set is $L$-free whenever $s \ge 1$. -/
theorem isSolutionFree_empty (G : Type*) [AddCommGroup G] {s : ℕ} [NeZero s] (c : Fin s → ℤ) :
    IsSolutionFree G c ∅ := by
  intro x hx
  exact False.elim (hx (0 : Fin s))

/-- Every singleton `{a}` is $L$-free whenever $\sum_{i=1}^s c_i = 0$. -/
theorem isSolutionFree_singleton (G : Type*) [AddCommGroup G] {s : ℕ}
    {c : Fin s → ℤ} (hc : ∑ i, c i = 0) (a : G) :
    IsSolutionFree G c {a} := by
  intro x hx _
  have hxeq : x = fun _ ↦ a := funext fun i ↦ hx i
  rw [hxeq]
  exact isTrivialLinearTuple_const G hc a

/-- The extremal function
$r_L(N) = \max \{|A| : A \subseteq \{1, \dots, N\} \text{ is } L\text{-free}\}$. -/
noncomputable def extremalSolutionFree {s : ℕ} (c : Fin s → ℤ) (N : ℕ) : ℕ :=
  (@Finset.filter (Finset ℤ) (fun A : Finset ℤ ↦ IsSolutionFree ℤ c (A : Set ℤ))
    (Classical.decPred _) (Icc (1 : ℤ) N).powerset).sup Finset.card

/-- Any $L$-free finite subset $A \subseteq \{1, \dots, N\}$ satisfies $|A| \le r_L(N)$. -/
theorem card_le_extremalSolutionFree {s : ℕ} {c : Fin s → ℤ} {N : ℕ}
    {A : Finset ℤ} (hsub : A ⊆ Icc (1 : ℤ) N) (hfree : IsSolutionFree ℤ c (A : Set ℤ)) :
    A.card ≤ extremalSolutionFree c N := by
  classical
  unfold extremalSolutionFree
  refine le_sup (f := Finset.card) ?_
  rw [mem_filter, mem_powerset]
  exact ⟨hsub, hfree⟩

/-- For every translation-invariant form and every $N \ge 1$, $r_L(N) \ge 1$. -/
theorem one_le_extremalSolutionFree {s : ℕ} {c : Fin s → ℤ} (hc : ∑ i, c i = 0)
    {N : ℕ} (hN : 1 ≤ N) :
    1 ≤ extremalSolutionFree c N := by
  have hsub : ({1} : Finset ℤ) ⊆ Icc (1 : ℤ) N := by
    intro x hx
    rw [mem_singleton] at hx
    rw [hx, mem_Icc]
    exact ⟨le_rfl, Int.ofNat_le.mpr hN⟩
  have hfree : IsSolutionFree ℤ c (({1} : Finset ℤ) : Set ℤ) := by
    simpa using isSolutionFree_singleton ℤ hc (1 : ℤ)
  simpa using card_le_extremalSolutionFree hsub hfree

/-- Monotonicity of $r_L(N)$ in $N$. -/
theorem extremalSolutionFree_mono {s : ℕ} (c : Fin s → ℤ) {M N : ℕ} (hMN : M ≤ N) :
    extremalSolutionFree c M ≤ extremalSolutionFree c N := by
  classical
  unfold extremalSolutionFree
  refine sup_mono fun A hA ↦ ?_
  rw [mem_filter, mem_powerset] at hA ⊢
  refine ⟨hA.1.trans (Icc_subset_Icc_right (Int.ofNat_le.mpr hMN)), hA.2⟩

end LinearForms

section PartitionsAndPrimitivity

/-- A partition `P` of `Fin s` is a *zero-sum partition* for `c` over `G` if for every block
$T \in P$, the sum $\sum_{i \in T} c_i$ acts as the zero endomorphism of `G`. -/
def IsZeroSumPartition (G : Type*) [AddCommGroup G] {s : ℕ}
    (c : Fin s → ℤ) (P : Finpartition (univ : Finset (Fin s))) : Prop :=
  ∀ T ∈ P.parts, ∀ g : G, (∑ i ∈ T, c i) • g = 0

@[simp]
theorem isZeroSumPartition_iff (G : Type*) [AddCommGroup G] {s : ℕ}
    (c : Fin s → ℤ) (P : Finpartition (univ : Finset (Fin s))) :
    IsZeroSumPartition G c P ↔ ∀ T ∈ P.parts, ∀ g : G, (∑ i ∈ T, c i) • g = 0 :=
  Iff.rfl

private def fiberPartition {α : Type*} [DecidableEq α] {s : ℕ} (x : Fin s → α) :
    Finpartition (univ : Finset (Fin s)) where
  parts := by
    exact (univ.image x).image (fun v ↦ univ.filter (fun j ↦ x j = v))
  supIndep := by
    intro T hT i hiT hiNotT
    rw [Finset.disjoint_left]
    intro k hkI hkSup
    rw [mem_sup] at hkSup
    obtain ⟨U, hU, hkU⟩ := hkSup
    obtain ⟨v₁, _, rfl⟩ := mem_image.mp hiT
    obtain ⟨v₂, _, rfl⟩ := mem_image.mp (hT hU)
    have hv12 : v₁ ≠ v₂ := fun h ↦ hiNotT (by rwa [h])
    simp only [id_eq, mem_filter] at hkI hkU
    exact hv12 (hkI.2.symm.trans hkU.2)
  sup_parts := by
    ext i
    simp only [mem_sup, mem_image, mem_univ, true_and]
    refine ⟨fun _ ↦ trivial, fun _ ↦ ⟨univ.filter (fun j ↦ x j = x i), ⟨x i, ⟨i, rfl⟩, rfl⟩, ?_⟩⟩
    simp
  bot_notMem := by
    simp only [bot_eq_empty, mem_image, mem_univ, true_and, not_exists, not_and]
    intro v ⟨i, hvi⟩ hemp
    have hi : i ∈ univ.filter (fun j ↦ x j = v) := mem_filter.mpr ⟨mem_univ i, hvi⟩
    rw [hemp] at hi
    exact notMem_empty i hi

private lemma mem_fiberPartition_parts {α : Type*} [DecidableEq α] {s : ℕ} (x : Fin s → α)
    {T : Finset (Fin s)} :
    T ∈ (fiberPartition x).parts ↔ ∃ i : Fin s, T = univ.filter (fun j ↦ x j = x i) := by
  change T ∈ (univ.image x).image (fun v ↦ univ.filter (fun j ↦ x j = v)) ↔ _
  simp only [mem_image, mem_univ, true_and]
  constructor
  · rintro ⟨v, ⟨i, rfl⟩, rfl⟩
    exact ⟨i, rfl⟩
  · rintro ⟨i, rfl⟩
    exact ⟨x i, ⟨i, rfl⟩, rfl⟩

private theorem isTrivialLinearTuple_iff_isZeroSumPartition_fiberPartition
    (G : Type*) [AddCommGroup G] [DecidableEq G] {s : ℕ} (c : Fin s → ℤ) (x : Fin s → G) :
    IsTrivialLinearTuple G c x ↔ IsZeroSumPartition G c (fiberPartition x) := by
  rw [isTrivialLinearTuple_iff_decEq]
  constructor
  · intro hx T hT g
    obtain ⟨i, rfl⟩ := (mem_fiberPartition_parts x).mp hT
    exact hx i g
  · intro hP i g
    exact hP _ ((mem_fiberPartition_parts x).mpr ⟨i, rfl⟩) g

/-- A linear form `c` is *primitive* over `G` if there is a unique finest zero-sum partition
`P₀` of `Fin s` over `G`, i.e., a zero-sum partition refining every zero-sum partition. -/
def IsPrimitiveFormOver (G : Type*) [AddCommGroup G] {s : ℕ} (c : Fin s → ℤ) : Prop :=
  ∃ P₀ : Finpartition (univ : Finset (Fin s)),
    IsZeroSumPartition G c P₀ ∧ ∀ P, IsZeroSumPartition G c P → P₀ ≤ P

/-- Over a primitive linear form, a tuple in `(ι → G)^s` is trivial iff every coordinate tuple
in `G^s` is trivial. -/
theorem IsPrimitiveFormOver.isTrivialLinearTuple_pi {G : Type*} [AddCommGroup G] {s : ℕ}
    {c : Fin s → ℤ} (hprim : IsPrimitiveFormOver G c) {ι : Type*}
    {x : Fin s → ι → G} (hcoord : ∀ j : ι, IsTrivialLinearTuple G c (fun i ↦ x i j)) :
    IsTrivialLinearTuple (ι → G) c x := by
  classical
  rw [isTrivialLinearTuple_iff_decEq]
  obtain ⟨P₀, hP₀, hleast⟩ := hprim
  have hle : ∀ j : ι, P₀ ≤ fiberPartition (fun i ↦ x i j) := fun j ↦
    hleast _ ((isTrivialLinearTuple_iff_isZeroSumPartition_fiberPartition G c _).mp (hcoord j))
  intro i f
  ext j
  simp only [Pi.smul_apply, Pi.zero_apply]
  let T := univ.filter (fun k : Fin s ↦ x k = x i)
  have hT_union : T = (P₀.parts.filter (fun B ↦ B ⊆ T)).biUnion id := by
    ext k
    simp only [mem_biUnion, mem_filter, id_eq]
    constructor
    · intro hk
      obtain ⟨B, hB, hkB⟩ := P₀.exists_mem (mem_univ k)
      refine ⟨B, ⟨hB, fun k' hk'B ↦ ?_⟩, hkB⟩
      rw [mem_filter]
      refine ⟨mem_univ k', funext fun j' ↦ ?_⟩
      obtain ⟨U, hU, hBU⟩ := hle j' hB
      obtain ⟨r, rfl⟩ := (mem_fiberPartition_parts _).mp hU
      have hkU : k ∈ univ.filter (fun s' ↦ x s' j' = x r j') := hBU hkB
      have hk'U : k' ∈ univ.filter (fun s' ↦ x s' j' = x r j') := hBU hk'B
      rw [mem_filter] at hkU hk'U hk
      rw [hk'U.2, ← hkU.2, congr_fun hk.2 j']
    · rintro ⟨B, ⟨_, hBT⟩, hkB⟩
      exact hBT hkB
  have hsum :
      ∑ k ∈ T, c k = ∑ B ∈ P₀.parts.filter (fun B ↦ B ⊆ T), ∑ k ∈ B, c k := by
    conv_lhs => rw [hT_union]
    rw [sum_biUnion]
    · simp only [id_eq]
    · intro B₁ hB₁ B₂ hB₂ hne
      exact P₀.disjoint (mem_filter.mp hB₁).1 (mem_filter.mp hB₂).1 hne
  change (∑ k ∈ T, c k) • f j = 0
  rw [hsum]
  refine Finset.sum_induction (fun B ↦ ∑ k ∈ B, c k) (fun a ↦ a • f j = 0)
    (fun a b ha hb ↦ by rw [add_smul, ha, hb, add_zero]) (by simp) (fun B hB ↦ ?_)
  exact hP₀ B (mem_filter.mp hB).1 (f j)

/-- If `L` is primitive over `G` and `A, B ⊆ G` are `L`-free, then `A ×ˢ B ⊆ G × G` is `L`-free. -/
theorem IsSolutionFree.prod {G : Type*} [AddCommGroup G] {s : ℕ}
    {c : Fin s → ℤ} (hprim : IsPrimitiveFormOver G c) {A B : Set G}
    (hA : IsSolutionFree G c A) (hB : IsSolutionFree G c B) :
    IsSolutionFree (G × G) c (A ×ˢ B) := by
  classical
  intro x hx hsol
  rw [isTrivialLinearTuple_iff_decEq]
  have hsol1 : IsLinearSolution c (fun i ↦ (x i).1) := by
    rw [isLinearSolution_iff] at hsol ⊢
    have h1 := congr_arg Prod.fst hsol
    simpa [Prod.fst_sum] using h1
  have hsol2 : IsLinearSolution c (fun i ↦ (x i).2) := by
    rw [isLinearSolution_iff] at hsol ⊢
    have h2 := congr_arg Prod.snd hsol
    simpa [Prod.snd_sum] using h2
  have htriv1 := hA (fun i ↦ (x i).1) (fun i ↦ (hx i).1) hsol1
  have htriv2 := hB (fun i ↦ (x i).2) (fun i ↦ (hx i).2) hsol2
  let y : Fin s → Fin 2 → G := fun i j ↦ Fin.cases (x i).1 (fun _ ↦ (x i).2) j
  have hy : IsTrivialLinearTuple (Fin 2 → G) c y := by
    refine hprim.isTrivialLinearTuple_pi fun j ↦ ?_
    fin_cases j
    · exact htriv1
    · exact htriv2
  rw [isTrivialLinearTuple_iff_decEq] at hy
  intro i g
  have h0 := hy i (fun j ↦ Fin.cases g.1 (fun _ ↦ g.2) j)
  have heq :
      univ.filter (fun k ↦ x k = x i) = univ.filter (fun k ↦ y k = y i) := by
    ext k
    simp only [mem_filter, mem_univ, true_and, y, Prod.ext_iff]
    constructor
    · rintro ⟨h1, h2⟩
      funext j
      fin_cases j <;> simp [h1, h2]
    · intro h
      exact ⟨congr_fun h 0, congr_fun h 1⟩
  rw [heq]
  exact Prod.ext (congr_fun h0 0) (congr_fun h0 1)

/-- Two abelian groups `G` and `H` have the *same coefficient partitions* for `c` if a partition of
`Fin s` is zero-sum over `G` iff it is zero-sum over `H`. -/
def SameCoeffPartition (G H : Type*) [AddCommGroup G] [AddCommGroup H]
    {s : ℕ} (c : Fin s → ℤ) : Prop :=
  ∀ P : Finpartition (univ : Finset (Fin s)),
    IsZeroSumPartition G c P ↔ IsZeroSumPartition H c P

/-- If `L` is primitive over `H` and has the same zero-sum partitions over `G` and `H`, then `L` is
also primitive over `G`. -/
theorem IsPrimitiveFormOver.of_sameCoeffPartition {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    {s : ℕ} {c : Fin s → ℤ} (hprim : IsPrimitiveFormOver H c) (hsame : SameCoeffPartition G H c) :
    IsPrimitiveFormOver G c := by
  obtain ⟨P₀, hP₀, hleast⟩ := hprim
  exact ⟨P₀, (hsame P₀).mpr hP₀, fun P hP ↦ hleast P ((hsame P).mp hP)⟩

/-- If `SameCoeffPartition ℤ (ZMod m) c` holds and `r ≥ 1`, then a tuple in `(Fin r → ZMod m)^s` is
trivial over `(Fin r → ZMod m)` iff the coefficient sum on each equal-coordinate fiber vanishes
in `ℤ`. -/
theorem SameCoeffPartition.isTrivialLinearTuple_zmod_iff_int {m r s : ℕ} [NeZero r]
    {c : Fin s → ℤ} (hsame : SameCoeffPartition ℤ (ZMod m) c) (x : Fin s → Fin r → ZMod m) :
    IsTrivialLinearTuple (Fin r → ZMod m) c x ↔
      ∀ i : Fin s, ∑ j ∈ univ.filter (fun j ↦ x j = x i), c j = 0 := by
  classical
  rw [isTrivialLinearTuple_iff_decEq]
  constructor
  · intro hx i
    let P := fiberPartition x
    have hPz : IsZeroSumPartition (ZMod m) c P := by
      intro T hT a
      obtain ⟨k, rfl⟩ := (mem_fiberPartition_parts x).mp hT
      have hk := hx k (fun _ ↦ a)
      exact congr_fun hk 0
    have hPint := (hsame P).mpr hPz
    have hmem : univ.filter (fun j ↦ x j = x i) ∈ P.parts :=
      (mem_fiberPartition_parts x).mpr ⟨i, rfl⟩
    simpa using hPint _ hmem 1
  · intro h i g
    ext k
    simp only [Pi.smul_apply, Pi.zero_apply]
    rw [h i, zero_zsmul]

/-- Any prime `p` strictly exceeding $\sum_{i=1}^s |c_i|$ preserves the zero-sum partitions of `c`
between `ℤ` and `ZMod p`. -/
theorem sameCoeffPartition_zmod_of_sum_abs_lt {s : ℕ} {c : Fin s → ℤ}
    {p : ℕ} [Fact p.Prime] (hp : ∑ i, (c i).natAbs < p) :
    SameCoeffPartition ℤ (ZMod p) c := by
  intro P
  constructor
  · intro hP T hT a
    have h0 : ∑ i ∈ T, c i = 0 := by simpa using hP T hT 1
    rw [h0, zero_zsmul]
  · intro hP T hT a
    have hmod : ((∑ i ∈ T, c i : ℤ) : ZMod p) = 0 := by
      simpa [zsmul_eq_mul] using hP T hT 1
    have hdvd : (p : ℤ) ∣ ∑ i ∈ T, c i := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hmod
    have habs_le : (∑ i ∈ T, c i).natAbs < p := by
      calc (∑ i ∈ T, c i).natAbs
        _ ≤ ∑ i ∈ T, (c i).natAbs := Int.natAbs_sum_le T c
        _ ≤ ∑ i ∈ univ, (c i).natAbs := sum_le_sum_of_subset (subset_univ T)
        _ < p := hp
    have hzero_nat : (∑ i ∈ T, c i).natAbs = 0 :=
      Nat.eq_zero_of_dvd_of_lt (Int.natCast_dvd.mp hdvd) habs_le
    rw [Int.natAbs_eq_zero.mp hzero_nat, zero_zsmul]

/-- Ruzsa's *genus* of `c` over `G`: the maximum number of blocks in a zero-sum partition of
`Fin s` over `G`. -/
noncomputable def coeffPartitionGenus (G : Type*) [AddCommGroup G] {s : ℕ} (c : Fin s → ℤ) : ℕ :=
  (@Finset.filter (Finpartition (univ : Finset (Fin s))) (fun P ↦ IsZeroSumPartition G c P)
    (Classical.decPred _) univ).sup (fun P ↦ P.parts.card)

/-- If $\sum_{i=1}^s c_i = 0$ and `s ≥ 1`, the indiscrete partition `{Finset.univ}` is zero-sum, so
the genus is at least `1`. -/
theorem one_le_coeffPartitionGenus (G : Type*) [AddCommGroup G] {s : ℕ} [NeZero s]
    {c : Fin s → ℤ} (hc : ∑ i, c i = 0) :
    1 ≤ coeffPartitionGenus G c := by
  classical
  unfold coeffPartitionGenus
  have hne : (univ : Finset (Fin s)) ≠ ⊥ := univ_nonempty.ne_empty
  let P₁ := Finpartition.indiscrete hne
  have hP₁ : IsZeroSumPartition G c P₁ := by
    intro T hT g
    rw [Finpartition.indiscrete_parts, mem_singleton] at hT
    rw [hT, hc, zero_zsmul]
  have hle : P₁.parts.card ≤
      (univ.filter (fun P : Finpartition (univ : Finset (Fin s)) ↦
        IsZeroSumPartition G c P)).sup (fun P ↦ P.parts.card) := by
    refine le_sup (f := fun P : Finpartition (univ : Finset (Fin s)) ↦ P.parts.card) ?_
    rw [mem_filter]
    exact ⟨mem_univ P₁, hP₁⟩
  simpa [P₁] using hle

/-- If `coeffPartitionGenus G c ≥ 2` and $\sum_{i=1}^s c_i = 0$, there exists a zero-sum partition
of `Fin s` over `G` with at least two blocks. -/
theorem exists_zeroSumPartition_of_two_le_coeffPartitionGenus (G : Type*) [AddCommGroup G]
    {s : ℕ} {c : Fin s → ℤ} (hc : ∑ i, c i = 0)
    (hgen : 2 ≤ coeffPartitionGenus G c) :
    ∃ P : Finpartition (univ : Finset (Fin s)), IsZeroSumPartition G c P ∧ 2 ≤ P.parts.card := by
  classical
  unfold coeffPartitionGenus at hgen
  have hne_u : (univ : Finset (Fin s)) ≠ ⊥ := by
    intro hemp
    have hsup0 :
        (univ.filter (fun P : Finpartition (univ : Finset (Fin s)) ↦
          IsZeroSumPartition G c P)).sup (fun P ↦ P.parts.card) ≤ 0 := by
      refine Finset.sup_le fun Q _ ↦ ?_
      have hQ0 : Q.parts = ∅ := by
        ext U
        simp only [Finset.notMem_empty, iff_false]
        intro hU
        apply Q.ne_bot hU
        exact le_antisymm (hemp ▸ Q.le hU) bot_le
      simp [hQ0]
    omega
  obtain ⟨P, hP_mem, hP_eq⟩ :=
    Finset.exists_mem_eq_sup (univ.filter (fun P : Finpartition (univ : Finset (Fin s)) ↦
      IsZeroSumPartition G c P))
      ⟨Finpartition.indiscrete hne_u, mem_filter.mpr ⟨mem_univ _, fun T hT g ↦ by
        rw [Finpartition.indiscrete_parts, mem_singleton] at hT
        rw [hT, hc, zero_zsmul]⟩⟩
      (fun P ↦ P.parts.card)
  exact ⟨P, (mem_filter.mp hP_mem).2, by omega⟩

/-- A linear form of genus `1` over `G` must have at least one variable (`1 ≤ s`). -/
theorem one_le_s_of_coeffPartitionGenus_eq_one (G : Type*) [AddCommGroup G]
    {s : ℕ} {c : Fin s → ℤ} (hgen : coeffPartitionGenus G c = 1) :
    1 ≤ s := by
  classical
  by_contra hs0
  have hs_eq : s = 0 := by omega
  subst hs_eq
  unfold coeffPartitionGenus at hgen
  have hsup0 :
      (univ.filter (fun P : Finpartition (univ : Finset (Fin 0)) ↦
        IsZeroSumPartition G c P)).sup (fun P ↦ P.parts.card) ≤ 0 := by
    refine Finset.sup_le fun Q _ ↦ ?_
    have hQ0 : Q.parts = ∅ := by
      ext U
      simp only [Finset.notMem_empty, iff_false]
      intro hU
      apply Q.ne_bot hU
      ext r
      exact Fin.elim0 r
    simp [hQ0]
  omega

/-- A translation-invariant form has genus `1` over `G` iff every zero-sum partition over `G` is the
indiscrete partition. -/
theorem coeffPartitionGenus_eq_one_iff (G : Type*) [AddCommGroup G] {s : ℕ} [NeZero s]
    {c : Fin s → ℤ} (hc : ∑ i, c i = 0) :
    coeffPartitionGenus G c = 1 ↔
      ∀ P : Finpartition (univ : Finset (Fin s)),
        IsZeroSumPartition G c P → P = Finpartition.indiscrete univ_nonempty.ne_empty := by
  classical
  constructor
  · intro hgen P hP
    have hle : P.parts.card ≤ 1 := by
      rw [← hgen]
      unfold coeffPartitionGenus
      refine le_sup (f := fun Q : Finpartition (univ : Finset (Fin s)) ↦ Q.parts.card) ?_
      rw [mem_filter]
      exact ⟨mem_univ P, hP⟩
    have hpos : 0 < P.parts.card := by
      rw [Finset.card_pos]
      obtain ⟨B, hB, _⟩ := P.exists_mem (mem_univ (0 : Fin s))
      exact ⟨B, hB⟩
    have hcard1 : P.parts.card = 1 := le_antisymm hle hpos
    obtain ⟨B, hB⟩ := Finset.card_eq_one.mp hcard1
    ext1
    rw [Finpartition.indiscrete_parts, hB, singleton_inj]
    have hsup := P.sup_parts
    rw [hB, sup_singleton] at hsup
    exact hsup
  · intro hall
    refine le_antisymm ?_ (one_le_coeffPartitionGenus G hc)
    unfold coeffPartitionGenus
    refine Finset.sup_le fun P hP ↦ ?_
    rw [hall P (mem_filter.mp hP).2]
    simp

/-- A form of genus `1` over `G` is automatically primitive over `G`. -/
theorem isPrimitiveFormOver_of_coeffPartitionGenus_eq_one (G : Type*) [AddCommGroup G]
    {s : ℕ} [NeZero s] {c : Fin s → ℤ} (hc : ∑ i, c i = 0)
    (hgen : coeffPartitionGenus G c = 1) :
    IsPrimitiveFormOver G c := by
  classical
  refine ⟨Finpartition.indiscrete univ_nonempty.ne_empty, ?_, ?_⟩
  · intro T hT g
    rw [Finpartition.indiscrete_parts, mem_singleton] at hT
    rw [hT, hc, zero_zsmul]
  · intro P hP
    rw [(coeffPartitionGenus_eq_one_iff G hc).mp hgen P hP]

/-- For a genus-`1` form over `G`, every trivial tuple `x : Fin s → G` is constant. -/
theorem eq_of_isTrivialLinearTuple_of_coeffPartitionGenus_eq_one
    (G : Type*) [AddCommGroup G] {s : ℕ} [NeZero s] {c : Fin s → ℤ} (hc : ∑ i, c i = 0)
    (hgen : coeffPartitionGenus G c = 1) {x : Fin s → G} (hx : IsTrivialLinearTuple G c x) :
    ∀ i j : Fin s, x i = x j := by
  classical
  have hP := (coeffPartitionGenus_eq_one_iff G hc).mp hgen (fiberPartition x)
    ((isTrivialLinearTuple_iff_isZeroSumPartition_fiberPartition G c x).mp hx)
  intro i j
  have hi : univ.filter (fun k ↦ x k = x i) ∈ (fiberPartition x).parts :=
    (mem_fiberPartition_parts x).mpr ⟨i, rfl⟩
  rw [hP, Finpartition.indiscrete_parts, mem_singleton] at hi
  have hj : j ∈ univ.filter (fun k ↦ x k = x i) := by
    rw [hi]
    exact mem_univ j
  exact (mem_filter.mp hj).2.symm

end PartitionsAndPrimitivity

section FourVariableForms

/-- The four-variable coefficient vector `![a, b, -c, -d]` for $ax + by - cz - dw = 0$. -/
def fourVarCoeffs (a b c d : ℤ) : Fin 4 → ℤ :=
  ![a, b, -c, -d]

/-- `fourVarCoeffs a b c d` is translation-invariant whenever $a, b, c, d > 0$ and
$a + b = c + d$. -/
theorem isTranslationInvariant_fourVarCoeffs {a b c d : ℤ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) (hsum : a + b = c + d) :
    IsTranslationInvariant (fourVarCoeffs a b c d) := by
  refine ⟨by norm_num, fun i ↦ ?_, ?_⟩
  · fin_cases i <;> simp [fourVarCoeffs, ha.ne', hb.ne', hc.ne', hd.ne']
  · simp [fourVarCoeffs, Fin.sum_univ_four]
    linarith

/-- If $a, b, c, d > 0$, $a + b = c + d$, and $abcd$ is not a square in `ℤ`, then the four-variable
form $ax + by - cz - dw$ has genus `1` over `ℤ`. -/
theorem coeffPartitionGenus_fourVarCoeffs_eq_one_of_not_isSquare {a b c d : ℤ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (hsum : a + b = c + d) (hnsq : ¬ IsSquare (a * b * c * d)) :
    coeffPartitionGenus ℤ (fourVarCoeffs a b c d) = 1 := by
  have hinv := isTranslationInvariant_fourVarCoeffs ha hb hc hd hsum
  rw [coeffPartitionGenus_eq_one_iff ℤ hinv.2.2]
  intro P hP
  by_contra hne
  have hcard : 2 ≤ P.parts.card := by
    by_contra hlt
    push Not at hlt
    have hpos : 0 < P.parts.card := by
      rw [Finset.card_pos]
      obtain ⟨B, hB, _⟩ := P.exists_mem (mem_univ (0 : Fin 4))
      exact ⟨B, hB⟩
    have h1 : P.parts.card = 1 := by omega
    obtain ⟨B, hB⟩ := Finset.card_eq_one.mp h1
    apply hne
    ext1
    rw [Finpartition.indiscrete_parts, hB, singleton_inj]
    have hsup := P.sup_parts
    rw [hB, sup_singleton] at hsup
    exact hsup
  obtain ⟨B, hB, h0B⟩ := P.exists_mem (mem_univ (0 : Fin 4))
  have hBsum : ∑ i ∈ B, fourVarCoeffs a b c d i = 0 := by
    simpa using hP B hB 1
  have hBne_univ : B ≠ univ := by
    intro huniv
    subst huniv
    obtain ⟨C, hC⟩ := exists_mem_ne hcard univ
    have hdisj := P.disjoint hB hC.1 hC.2.symm
    dsimp [Function.onFun] at hdisj
    rw [Finset.disjoint_left] at hdisj
    have hCemp : C = ∅ := eq_empty_of_forall_notMem fun x hx ↦ hdisj (mem_univ x) hx
    have hCbot : C = ⊥ := hCemp
    exact P.bot_notMem (hCbot ▸ hC.1)
  have h1 : (1 : Fin 4) ∉ B := by
    intro h1B
    have h23 : (2 : Fin 4) ∈ B ∨ (3 : Fin 4) ∈ B := by
      by_contra hno
      push Not at hno
      have hBeq : B = {0, 1} := by
        ext x
        fin_cases x <;> simp [h0B, h1B, hno.1, hno.2]
      rw [hBeq] at hBsum
      simp [fourVarCoeffs] at hBsum
      linarith
    rcases h23 with h2B | h3B
    · have h3not : (3 : Fin 4) ∉ B := by
        intro h3B
        apply hBne_univ
        ext x
        fin_cases x <;> simp [h0B, h1B, h2B, h3B]
      have hBeq : B = {0, 1, 2} := by
        ext x
        fin_cases x <;> simp [h0B, h1B, h2B, h3not]
      rw [hBeq] at hBsum
      simp [fourVarCoeffs] at hBsum
      linarith
    · have h2not : (2 : Fin 4) ∉ B := by
        intro h2B
        apply hBne_univ
        ext x
        fin_cases x <;> simp [h0B, h1B, h2B, h3B]
      have hBeq : B = {0, 1, 3} := by
        ext x
        fin_cases x <;> simp [h0B, h1B, h2not, h3B]
      rw [hBeq] at hBsum
      simp [fourVarCoeffs] at hBsum
      linarith
  have h23 : ((2 : Fin 4) ∈ B ∧ (3 : Fin 4) ∉ B) ∨ ((2 : Fin 4) ∉ B ∧ (3 : Fin 4) ∈ B) := by
    by_cases h2B : (2 : Fin 4) ∈ B <;> by_cases h3B : (3 : Fin 4) ∈ B
    · have hBeq : B = {0, 2, 3} := by
        ext x
        fin_cases x <;> simp [h0B, h1, h2B, h3B]
      rw [hBeq] at hBsum
      simp [fourVarCoeffs] at hBsum
      linarith
    · exact Or.inl ⟨h2B, h3B⟩
    · exact Or.inr ⟨h2B, h3B⟩
    · have hBeq : B = {0} := by
        ext x
        fin_cases x <;> simp [h0B, h1, h2B, h3B]
      rw [hBeq] at hBsum
      simp [fourVarCoeffs] at hBsum
      linarith
  rcases h23 with ⟨h2B, h3B⟩ | ⟨h2B, h3B⟩
  · have hBeq : B = {0, 2} := by
      ext x
      fin_cases x <;> simp [h0B, h1, h2B, h3B]
    have hac0 : a + -c = 0 := by
      rw [hBeq] at hBsum
      simpa [fourVarCoeffs] using hBsum
    have hac : a = c := by linarith
    have hbd : b = d := by linarith
    apply hnsq
    refine ⟨a * b, ?_⟩
    rw [hac, hbd]
    ring
  · have hBeq : B = {0, 3} := by
      ext x
      fin_cases x <;> simp [h0B, h1, h2B, h3B]
    have had0 : a + -d = 0 := by
      rw [hBeq] at hBsum
      simpa [fourVarCoeffs] using hBsum
    have had : a = d := by linarith
    have hbc : b = c := by linarith
    apply hnsq
    refine ⟨a * b, ?_⟩
    rw [had, hbc]
    ring

/-- Ruzsa's parabola set $P = \{(x, x^2) : x \in \mathbb{F}_p\} \subseteq \mathbb{F}_p^2$. -/
def parabolaSet (p : ℕ) : Set (Fin 2 → ZMod p) :=
  {v | v 1 = (v 0) ^ 2}

@[simp]
theorem mem_parabolaSet_iff (p : ℕ) (v : Fin 2 → ZMod p) :
    v ∈ parabolaSet p ↔ v 1 = (v 0) ^ 2 :=
  Iff.rfl

/-- Ruzsa's parabola construction: for $L_4(x,y,z,w) = ax + by - cz - dw$ with $a + b = c + d$
and a prime $p$ not dividing $a + b$ such that $abcd$ is a quadratic non-residue modulo $p$, the
parabola $P = \{(x, x^2) : x \in \mathbb{F}_p\} \subseteq \mathbb{F}_p^2$ is $L_4$-free. -/
theorem isSolutionFree_parabolaSet {a b c d : ℤ} (hsum : a + b = c + d)
    {p : ℕ} [Fact p.Prime] (hpab : ((a + b : ℤ) : ZMod p) ≠ 0)
    (hnsq : ¬ IsSquare ((a * b * c * d : ℤ) : ZMod p)) :
    IsSolutionFree (Fin 2 → ZMod p) (fourVarCoeffs a b c d) (parabolaSet p) := by
  intro v hv hsol
  rw [isLinearSolution_iff] at hsol
  have hlin :
      (a : ZMod p) * v 0 0 + (b : ZMod p) * v 1 0 =
        (c : ZMod p) * v 2 0 + (d : ZMod p) * v 3 0 := by
    have h0 :
        (a : ZMod p) * v 0 0 + (b : ZMod p) * v 1 0 +
          (-(c : ZMod p) * v 2 0 + -(d : ZMod p) * v 3 0) = 0 := by
      have h0' := congr_fun hsol 0
      simp [fourVarCoeffs, Fin.sum_univ_four] at h0'
      linear_combination h0'
    linear_combination h0
  have hquad :
      (a : ZMod p) * v 0 0 ^ 2 + (b : ZMod p) * v 1 0 ^ 2 =
        (c : ZMod p) * v 2 0 ^ 2 + (d : ZMod p) * v 3 0 ^ 2 := by
    have h1 :
        (a : ZMod p) * v 0 1 + (b : ZMod p) * v 1 1 +
          (-(c : ZMod p) * v 2 1 + -(d : ZMod p) * v 3 1) = 0 := by
      have h1' := congr_fun hsol 1
      simp [fourVarCoeffs, Fin.sum_univ_four] at h1'
      linear_combination h1'
    rw [hv 0, hv 1, hv 2, hv 3] at h1
    linear_combination h1
  have habcd_eq :
      ((a + b : ℤ) : ZMod p) = ((c + d : ℤ) : ZMod p) := by
    rw [hsum]
  have hsq_id :
      (a : ZMod p) * (b : ZMod p) * (v 0 0 - v 1 0) ^ 2 =
        (c : ZMod p) * (d : ZMod p) * (v 2 0 - v 3 0) ^ 2 := by
    have h1 :
        ((a : ZMod p) * v 0 0 + (b : ZMod p) * v 1 0) ^ 2 -
          ((a : ZMod p) + (b : ZMod p)) *
            ((a : ZMod p) * v 0 0 ^ 2 + (b : ZMod p) * v 1 0 ^ 2) =
        ((c : ZMod p) * v 2 0 + (d : ZMod p) * v 3 0) ^ 2 -
          ((c : ZMod p) + (d : ZMod p)) *
            ((c : ZMod p) * v 2 0 ^ 2 + (d : ZMod p) * v 3 0 ^ 2) := by
      have hab' : (a : ZMod p) + (b : ZMod p) = (c : ZMod p) + (d : ZMod p) := by
        exact_mod_cast habcd_eq
      rw [hlin, hquad, hab']
    linear_combination -h1
  have h23 : v 2 0 = v 3 0 := by
    by_contra hne
    have hsub_ne : v 2 0 - v 3 0 ≠ 0 := sub_ne_zero.mpr hne
    apply hnsq
    refine ⟨(a : ZMod p) * (b : ZMod p) * (v 0 0 - v 1 0) * (v 2 0 - v 3 0)⁻¹, ?_⟩
    push_cast
    calc (a : ZMod p) * (b : ZMod p) * (c : ZMod p) * (d : ZMod p)
      _ = ((a : ZMod p) * (b : ZMod p)) * ((c : ZMod p) * (d : ZMod p)) := by ring
      _ = ((a : ZMod p) * (b : ZMod p)) *
            ((c : ZMod p) * (d : ZMod p) * (v 2 0 - v 3 0) ^ 2) * (v 2 0 - v 3 0)⁻¹ ^ 2 := by
          field_simp [hsub_ne]
      _ = ((a : ZMod p) * (b : ZMod p)) *
            ((a : ZMod p) * (b : ZMod p) * (v 0 0 - v 1 0) ^ 2) * (v 2 0 - v 3 0)⁻¹ ^ 2 := by
          rw [← hsq_id]
      _ = ((a : ZMod p) * (b : ZMod p) * (v 0 0 - v 1 0) * (v 2 0 - v 3 0)⁻¹) *
            ((a : ZMod p) * (b : ZMod p) * (v 0 0 - v 1 0) * (v 2 0 - v 3 0)⁻¹) := by
          ring
  have h01 : v 0 0 = v 1 0 := by
    have hsq0 : ((a : ZMod p) = 0 ∨ (b : ZMod p) = 0) ∨ v 0 0 - v 1 0 = 0 := by
      simpa [h23] using hsq_id
    rcases hsq0 with (ha0 | hb0) | hsub0
    · exfalso
      apply hnsq
      refine ⟨0, ?_⟩
      push_cast
      calc (a : ZMod p) * (b : ZMod p) * (c : ZMod p) * (d : ZMod p)
        _ = 0 := by rw [ha0]; ring
        _ = 0 * 0 := by ring
    · exfalso
      apply hnsq
      refine ⟨0, ?_⟩
      push_cast
      calc (a : ZMod p) * (b : ZMod p) * (c : ZMod p) * (d : ZMod p)
        _ = 0 := by rw [hb0]; ring
        _ = 0 * 0 := by ring
    · exact sub_eq_zero.mp hsub0
  have h02 : v 0 0 = v 2 0 := by
    rw [← h01, ← h23] at hlin
    have hab' : (a : ZMod p) + (b : ZMod p) = (c : ZMod p) + (d : ZMod p) := by
      exact_mod_cast habcd_eq
    have hfactor : ((a + b : ℤ) : ZMod p) * (v 0 0 - v 2 0) = 0 := by
      push_cast
      linear_combination hlin - hab' * v 2 0
    exact sub_eq_zero.mp ((mul_eq_zero.mp hfactor).resolve_left hpab)
  have hv_eq : ∀ i j : Fin 4, v i = v j := by
    have hpts : ∀ i : Fin 4, v i = v 0 := by
      intro i
      ext coord
      fin_cases coord
      · fin_cases i
        · rfl
        · exact h01.symm
        · exact h02.symm
        · exact (h02.trans h23).symm
      · change v i 1 = v 0 1
        rw [hv i, hv 0]
        congr 1
        fin_cases i
        · rfl
        · exact h01.symm
        · exact h02.symm
        · exact (h02.trans h23).symm
    intro i j
    rw [hpts i, hpts j]
  have hconst : v = fun _ ↦ v 0 := funext fun i ↦ hv_eq i 0
  rw [hconst]
  exact isTrivialLinearTuple_const (Fin 2 → ZMod p)
    (by simp [fourVarCoeffs, Fin.sum_univ_four]; linarith) (v 0)

end FourVariableForms

section BeatingProducts

/-- Hypothesis corresponding to Corollary 1.4 of P. Hametner and F. Tyrrell, *Beating product
constructions for linear equations over finite fields* (`arXiv:2606.12194`, 2026): for every
finite field `K`, every genus-one translation-invariant linear form $L(x_1, \dots, x_s) = 0$
($s \ge 3$) over `K`, and every $L$-free subset $A \subseteq K^n$ ($n \ge 1$) of size $|A| \ge 2$,
there exist an integer $m > n$ and an $L$-free subset $B \subseteq K^m$ such that $|B|^n > |A|^m$
(equivalently, $|B| > c^m$ when $|A| = c^n$). -/
def BeatingProductsHypothesis : Prop :=
  ∀ (K : Type) [Field K] [Fintype K] (s : ℕ) (c : Fin s → ℤ),
    IsTranslationInvariant c →
    coeffPartitionGenus K c = 1 →
    ∀ (n : ℕ) (A : Finset (Fin n → K)),
      1 ≤ n →
      2 ≤ A.card →
      IsSolutionFree (Fin n → K) c (A : Set (Fin n → K)) →
      ∃ (m : ℕ) (B : Finset (Fin m → K)),
        n < m ∧
        IsSolutionFree (Fin m → K) c (B : Set (Fin m → K)) ∧
        A.card ^ m < B.card ^ n

@[simp]
theorem beatingProductsHypothesis_iff :
    BeatingProductsHypothesis ↔
      ∀ (K : Type) [Field K] [Fintype K] (s : ℕ) (c : Fin s → ℤ),
        IsTranslationInvariant c →
        coeffPartitionGenus K c = 1 →
        ∀ (n : ℕ) (A : Finset (Fin n → K)),
          1 ≤ n →
          2 ≤ A.card →
          IsSolutionFree (Fin n → K) c (A : Set (Fin n → K)) →
          ∃ (m : ℕ) (B : Finset (Fin m → K)),
            n < m ∧
            IsSolutionFree (Fin m → K) c (B : Set (Fin m → K)) ∧
            A.card ^ m < B.card ^ n :=
  Iff.rfl

end BeatingProducts

section Witnesses

/-- Non-vacuity witness: the three-term arithmetic progression form $x + y - 2z = 0$ is
translation-invariant. -/
theorem threeAPCoeffs_isTranslationInvariant :
    IsTranslationInvariant (![1, 1, -2] : Fin 3 → ℤ) := by
  refine ⟨le_rfl, fun i ↦ ?_, ?_⟩
  · fin_cases i <;> norm_num
  · simp [Fin.sum_univ_three]

/-- Negative witness: `ZMod 3` itself is not $(x + y - 2z)$-free because `(0, 1, 2)` is a
nontrivial solution. -/
theorem not_isSolutionFree_threeAP_univ :
    ¬ IsSolutionFree (ZMod 3) (![1, 1, -2] : Fin 3 → ℤ) Set.univ := by
  intro hfree
  have hsol : IsLinearSolution (![1, 1, -2] : Fin 3 → ℤ) (![0, 1, 2] : Fin 3 → ZMod 3) := by
    rw [isLinearSolution_iff]
    decide
  have htriv := hfree (![0, 1, 2] : Fin 3 → ZMod 3) (fun _ ↦ Set.mem_univ _) hsol
  have h0 := (isTrivialLinearTuple_iff_decEq (ZMod 3) _ _).mp htriv 0 1
  revert h0
  decide

end Witnesses

end AdditiveCombinatorics
