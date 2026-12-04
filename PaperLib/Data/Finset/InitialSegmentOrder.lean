module

public import Mathlib.SetTheory.Cardinal.Order

/-!
# Initial-Segment Well-Orders

This module constructs well-orders on an arbitrary type $\alpha$ in which a prescribed subset
$A \subseteq \alpha$ forms a lower set (initial segment), both as an explicit `LinearOrder` witness
on $\alpha$ and via the dedicated type wrapper `WithInitialSegment`.

## Main declarations

- `Set.initialSegmentKey`, `Set.initialSegmentWellOrder`,
  `Set.initialSegmentWellOrder_wellFoundedLT`, `Set.initialSegmentWellOrder_lt_of_mem_of_notMem`,
  `Set.initialSegmentWellOrder_isLowerSet`, `Set.exists_wellFoundedLT_initialSegment`:
  well-ordering any type with a prescribed initial segment $A \subseteq \alpha$.
- `Set.isLowerSet_iff_forall_mem_notMem_lt`: characterization of lower sets in linear orders via
  strict precedence of members over non-members.
- `WithInitialSegment`, `toWithInitialSegment`, `WithInitialSegment.instLinearOrder`,
  `WithInitialSegment.instWellFoundedLT`, `toWithInitialSegment_lt_of_mem_of_notMem`,
  `isLowerSet_setOf_val_mem`: wrapper type carrying global `LinearOrder` and `WellFoundedLT`
  instances with $A$ as a lower set.
- `toWithInitialSegment_one_lt_zero`, `not_toWithInitialSegment_zero_lt_one`,
  `exists_toWithInitialSegment_lt_of_nontrivial`: concrete and polymorphic `[Nontrivial]`
  separation witnesses.
-/

@[expose] public section

section InitialSegmentWellOrder

namespace Set

variable {α : Type*}

/-- Key function mapping $a \in \alpha$ into the lexicographic product (`Prod.Lex`) of `Bool` and
`Cardinal` so that elements of $A$ (`false`) precede elements outside $A$ (`true`), and ties are
broken by `embeddingToCardinal`. -/
noncomputable def initialSegmentKey (A : Set α) (a : α) : Bool ×ₗ Cardinal :=
  toLex (@decide (a ∉ A) (Classical.propDecidable (a ∉ A)), embeddingToCardinal a)

/-- Definitional equality for `Set.initialSegmentKey`. -/
lemma initialSegmentKey_def (A : Set α) (a : α) :
    A.initialSegmentKey a =
      toLex (@decide (a ∉ A) (Classical.propDecidable (a ∉ A)), embeddingToCardinal a) :=
  rfl

/-- The second coordinate of `Set.initialSegmentKey` at $a \in \alpha$ is
`embeddingToCardinal a`. -/
@[simp, grind =]
lemma snd_ofLex_initialSegmentKey (A : Set α) (a : α) :
    (ofLex (A.initialSegmentKey a)).2 = embeddingToCardinal a :=
  rfl

/-- For $a \in A$, the first coordinate of `Set.initialSegmentKey` is `false`. -/
@[simp]
lemma fst_ofLex_initialSegmentKey_of_mem {A : Set α} {a : α} (ha : a ∈ A) :
    (ofLex (A.initialSegmentKey a)).1 = false :=
  @decide_eq_false (a ∉ A) (Classical.propDecidable (a ∉ A)) (not_not.2 ha)

/-- For $a \notin A$, the first coordinate of `Set.initialSegmentKey` is `true`. -/
@[simp]
lemma fst_ofLex_initialSegmentKey_of_notMem {A : Set α} {a : α} (ha : a ∉ A) :
    (ofLex (A.initialSegmentKey a)).1 = true :=
  @decide_eq_true (a ∉ A) (Classical.propDecidable (a ∉ A)) ha

/-- For every subset $A \subseteq \alpha$, `Set.initialSegmentKey` is injective. -/
lemma initialSegmentKey_injective (A : Set α) : Function.Injective (initialSegmentKey A) :=
  fun _ _ h ↦ embeddingToCardinal.injective <| congr_arg (fun p ↦ (ofLex p).2) h

/-- Using the axiom of choice (`embeddingToCardinal`), any type $\alpha$ can be equipped with a
linear order in which a given subset $A \subseteq \alpha$ is an initial segment ($e < f$ for all
$e \in A$ and $f \notin A$). -/
@[instance_reducible]
noncomputable def initialSegmentWellOrder (A : Set α) : LinearOrder α :=
  LinearOrder.lift' (initialSegmentKey A) (initialSegmentKey_injective A)

/-- Definitional equality for `Set.initialSegmentWellOrder`. -/
lemma initialSegmentWellOrder_def (A : Set α) :
    A.initialSegmentWellOrder =
      LinearOrder.lift' (initialSegmentKey A) (initialSegmentKey_injective A) :=
  rfl

/-- The linear order `Set.initialSegmentWellOrder` for $A \subseteq \alpha$ is a well-order
(`WellFoundedLT`). -/
theorem initialSegmentWellOrder_wellFoundedLT (A : Set α) :
    @WellFoundedLT α A.initialSegmentWellOrder.toLT :=
  ⟨(InvImage.wf (initialSegmentKey A) wellFounded_lt).apply⟩

/-- Unfolding characterization of strict inequality in `Set.initialSegmentWellOrder` for
$A \subseteq \alpha$. -/
@[simp]
lemma initialSegmentWellOrder_lt_iff (A : Set α) (e f : α) :
    A.initialSegmentWellOrder.lt e f ↔ initialSegmentKey A e < initialSegmentKey A f :=
  Iff.rfl

/-- Unfolding characterization of weak inequality in `Set.initialSegmentWellOrder` for
$A \subseteq \alpha$. -/
@[simp]
lemma initialSegmentWellOrder_le_iff (A : Set α) (e f : α) :
    A.initialSegmentWellOrder.le e f ↔ initialSegmentKey A e ≤ initialSegmentKey A f :=
  Iff.rfl

/-- In `Set.initialSegmentWellOrder` for $A \subseteq \alpha$, every element $e \in A$ is strictly
smaller than every element $f \notin A$. -/
theorem initialSegmentWellOrder_lt_of_mem_of_notMem {A : Set α} {e f : α}
    (he : e ∈ A) (hf : f ∉ A) : A.initialSegmentWellOrder.lt e f := by
  rw [initialSegmentWellOrder_lt_iff]
  refine Prod.Lex.left _ _ ?_
  have h1 : @decide (e ∉ A) (Classical.propDecidable (e ∉ A)) = false :=
    fst_ofLex_initialSegmentKey_of_mem he
  have h2 : @decide (f ∉ A) (Classical.propDecidable (f ∉ A)) = true :=
    fst_ofLex_initialSegmentKey_of_notMem hf
  rw [h1, h2]
  decide

/-- In any linear order, a subset $A \subseteq \alpha$ is a lower set if and only if every element
of $A$ is strictly smaller than every element outside $A$. -/
theorem isLowerSet_iff_forall_mem_notMem_lt [LinearOrder α] {A : Set α} :
    IsLowerSet A ↔ ∀ e ∈ A, ∀ f ∉ A, e < f :=
  ⟨fun h _ he _ hf ↦ not_le.1 fun hfe ↦ hf (h hfe he),
    fun h a b hba ha ↦ Classical.byContradiction fun hb ↦ not_le_of_gt (h a ha b hb) hba⟩

/-- With respect to `Set.initialSegmentWellOrder`, the prescribed subset $A \subseteq \alpha$ is a
lower set. -/
theorem initialSegmentWellOrder_isLowerSet (A : Set α) :
    @IsLowerSet α A.initialSegmentWellOrder.toLE A :=
  (@isLowerSet_iff_forall_mem_notMem_lt α A.initialSegmentWellOrder A).2
    fun _ he _ hf ↦ initialSegmentWellOrder_lt_of_mem_of_notMem he hf

/-- Every type $\alpha$ admits a well-founded linear order (`WellFoundedLT`) in which
$A \subseteq \alpha$ is an initial segment ($e < f$ for all $e \in A$ and $f \notin A$). -/
theorem exists_wellFoundedLT_initialSegment (A : Set α) :
    ∃ (l : LinearOrder α), @WellFoundedLT α l.toLT ∧ ∀ e ∈ A, ∀ f ∉ A, l.lt e f :=
  ⟨A.initialSegmentWellOrder, A.initialSegmentWellOrder_wellFoundedLT,
    fun _ he _ hf ↦ initialSegmentWellOrder_lt_of_mem_of_notMem he hf⟩

end Set

/-- Wrapper type around $\alpha$ equipped with the well-order `Set.initialSegmentWellOrder` for a
subset $A \subseteq \alpha$, in which $A$ is an initial segment. -/
@[ext]
structure WithInitialSegment {α : Type*} (A : Set α) where
  /-- Wrap an element of $\alpha$ into `WithInitialSegment` for $A$. -/
  mk ::
  /-- The underlying element of $\alpha$. -/
  val : α

variable {α : Type*}

/-- Equivalence between $\alpha$ and `WithInitialSegment` for $A \subseteq \alpha$. -/
@[simps]
def toWithInitialSegment (A : Set α) : α ≃ WithInitialSegment A where
  toFun a := ⟨a⟩
  invFun a := a.val
  left_inv _ := rfl
  right_inv _ := rfl

/-- Definitional equality for `toWithInitialSegment`. -/
lemma toWithInitialSegment_def (A : Set α) (a : α) :
    toWithInitialSegment A a = ⟨a⟩ :=
  rfl

namespace WithInitialSegment

/-- Linear order on `WithInitialSegment` for $A \subseteq \alpha$ induced by
`Set.initialSegmentWellOrder`. -/
noncomputable instance instLinearOrder {A : Set α} :
    LinearOrder (WithInitialSegment A) :=
  LinearOrder.lift' (fun x : WithInitialSegment A ↦ Set.initialSegmentKey A x.val)
    fun ⟨_⟩ ⟨_⟩ h ↦ congr_arg WithInitialSegment.mk (Set.initialSegmentKey_injective A h)

/-- The linear order on `WithInitialSegment` for $A \subseteq \alpha$ is well-founded
(`WellFoundedLT`). -/
instance instWellFoundedLT {A : Set α} :
    WellFoundedLT (WithInitialSegment A) :=
  ⟨(InvImage.wf (fun x : WithInitialSegment A ↦ Set.initialSegmentKey A x.val)
    wellFounded_lt).apply⟩

/-- `WithInitialSegment` inherits nonemptiness from the underlying type $\alpha$. -/
instance instNonempty {A : Set α} [h : Nonempty α] :
    Nonempty (WithInitialSegment A) :=
  let ⟨x⟩ := h; ⟨⟨x⟩⟩

/-- `WithInitialSegment` inherits nontriviality from the underlying type $\alpha$. -/
instance instNontrivial {A : Set α} [Nontrivial α] :
    Nontrivial (WithInitialSegment A) := by
  obtain ⟨x, y, hxy⟩ := exists_pair_ne α
  exact ⟨⟨x⟩, ⟨y⟩, fun h ↦ hxy (congr_arg WithInitialSegment.val h)⟩

end WithInitialSegment

/-- Unfolding characterization of strict inequality on `WithInitialSegment` for
$A \subseteq \alpha$. -/
@[simp, grind =]
lemma withInitialSegment_lt_iff {A : Set α} (x y : WithInitialSegment A) :
    x < y ↔ Set.initialSegmentKey A x.val < Set.initialSegmentKey A y.val :=
  Iff.rfl

/-- Unfolding characterization of weak inequality on `WithInitialSegment` for
$A \subseteq \alpha$. -/
@[simp, grind =]
lemma withInitialSegment_le_iff {A : Set α} (x y : WithInitialSegment A) :
    x ≤ y ↔ Set.initialSegmentKey A x.val ≤ Set.initialSegmentKey A y.val :=
  Iff.rfl

/-- In `WithInitialSegment` for $A \subseteq \alpha$, every element of $A$ is strictly less than
every element outside $A$ under `toWithInitialSegment`. -/
theorem toWithInitialSegment_lt_of_mem_of_notMem {A : Set α} {e f : α} (he : e ∈ A) (hf : f ∉ A) :
    toWithInitialSegment A e < toWithInitialSegment A f := by
  rw [withInitialSegment_lt_iff]
  exact Set.initialSegmentWellOrder_lt_of_mem_of_notMem he hf

/-- The preimage `{x : WithInitialSegment A | x.val ∈ A}` is a lower set in
`WithInitialSegment A`. -/
theorem isLowerSet_setOf_val_mem (A : Set α) :
    IsLowerSet {x : WithInitialSegment A | x.val ∈ A} :=
  Set.isLowerSet_iff_forall_mem_notMem_lt.2
    fun ⟨_⟩ he ⟨_⟩ hf ↦ toWithInitialSegment_lt_of_mem_of_notMem he hf

end InitialSegmentWellOrder

section NonVacuity

/-- Positive separation witness for `WithInitialSegment` at $\{1\} \subseteq \mathbb{N}$: placing
$\{1\}$ as an initial segment makes $1$ strictly precede $0$ under `toWithInitialSegment`. -/
theorem toWithInitialSegment_one_lt_zero :
    toWithInitialSegment ({1} : Set ℕ) 1 < toWithInitialSegment ({1} : Set ℕ) 0 :=
  toWithInitialSegment_lt_of_mem_of_notMem (Set.mem_singleton 1) (by simp)

/-- Negative separation witness for `WithInitialSegment` at $\{1\} \subseteq \mathbb{N}$: $0$ does
not precede $1$ when $\{1\}$ is placed as an initial segment. -/
theorem not_toWithInitialSegment_zero_lt_one :
    ¬ toWithInitialSegment ({1} : Set ℕ) 0 < toWithInitialSegment ({1} : Set ℕ) 1 :=
  lt_asymm toWithInitialSegment_one_lt_zero

/-- On any nontrivial type $\alpha$, there exist a subset $A \subseteq \alpha$ and elements
$e \in A$, $f \notin A$ realizing strict precedence in `WithInitialSegment` (and refuting the
reverse inequality). -/
theorem exists_toWithInitialSegment_lt_of_nontrivial {α : Type*} [Nontrivial α] :
    ∃ (A : Set α) (e f : α), e ∈ A ∧ f ∉ A ∧
      toWithInitialSegment A e < toWithInitialSegment A f ∧
      ¬ toWithInitialSegment A f < toWithInitialSegment A e := by
  obtain ⟨e, f, hef⟩ := exists_pair_ne α
  have he : e ∈ ({e} : Set α) := Set.mem_singleton e
  have hf : f ∉ ({e} : Set α) := fun h ↦ hef (Set.mem_singleton_iff.1 h).symm
  have hlt := toWithInitialSegment_lt_of_mem_of_notMem he hf
  exact ⟨{e}, e, f, he, hf, hlt, lt_asymm hlt⟩

end NonVacuity
