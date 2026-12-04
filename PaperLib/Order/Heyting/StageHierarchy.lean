module

public import PaperLib.Order.CompleteLattice.InflationaryFixedPoint
public import Mathlib.Order.Prod.Lex.Basic

import Mathlib.Order.Nat

/-!
# Complement Deductive Stability and Well-Founded Transfinite Stage Hierarchies

This module develops two order-theoretic constructions underlying stage-indexed refutation
filtrations and transfinite inflationary recursion on power sets:
1. **Global Refuted Union and Valid Complement**: given an indexed family of subsets
   $F : \iota \to \mathcal{P}(\alpha)$, we define the global refuted union
   $U(F) = \bigcup_{i \in \iota} F(i)$ (`Order.refutedUnion`) and valid complement
   $C(F) = U(F)^{\mathrm{c}}$ (`Order.validComplement`), establishing exclusion of refuted bottom
   elements, closure under conjunction, cross-level Modus Ponens stability (with
   $\mathbb{N}$-indexed successor and same-or-successor specializations), and cross-level modal
   release stability.
2. **Well-Founded Transfinite Stage Hierarchies and Lexicographic Level Boundaries**: along a
   well-founded relation or order $(I, <)$ and a stage-indexed operator
   $\mathrm{step} : I \to \mathcal{P}(\alpha) \to \mathcal{P}(\alpha)$, we define by well-founded
   recursion the post-stage $F_{\le i}$ (`Order.stageAfter`), pre-stage
   $F_{< i} = \bigcup_{j < i} F_{\le j}$ (`Order.stageBefore`), and global stage union
   $F_\infty = \bigcup_{i \in I} F_{\le i}$ (`Order.stageUnion`), prove monotonicity under
   extensivity and `Order.IsInflationaryOperator`, the least-entry principle (with bounded
   least-entry over preorders and uniqueness over linear orders), simultaneous stepwise exclusion,
   outer level unions $L_p = \bigcup_{q \in Q} F_{\le (p, q)}$ (`Order.levelUnion`) and
   limit-boundary equations over $\mathbb{N} \times_{\mathrm{lex}} Q$, and exhibit a concrete
   strictly growing inflationary stage hierarchy `Order.shiftedLexStep` on
   $\mathbb{N} \times_{\mathrm{lex}} \mathbb{N}$.

## Main declarations

- `Order.refutedUnion`, `Order.validComplement`: global union $\bigcup_i F(i)$ of refuted elements
  and its complement $(\bigcup_i F(i))^{\mathrm{c}}$, with deductive and modal release stability
  theorems (`Order.bot_notMem_validComplement`, `Order.validComplement_and_mem`,
  `Order.validComplement_mp`, `Order.validComplement_mp_nat_succ`,
  `Order.validComplement_mp_nat_self_or_succ`, `Order.validComplement_release_of_exists`,
  `Order.validComplement_release`).
- `Order.stageAfter`, `Order.stageBefore`, `Order.stageUnion`: well-founded transfinite post-stages,
  pre-stages, and global stage union along $[LT\ I]\ [WellFoundedLT\ I]$, with monotonicity,
  least-entry principles (`Order.mem_stageUnion_iff_exists_least_entry`,
  `Order.exists_le_mem_stageAfter_notMem_stageBefore`,
  `Order.mem_stageUnion_iff_existsUnique_least_entry`), and simultaneous stepwise exclusion
  (`Order.notMem_stageUnion_of_step_diff`).
- `Order.levelUnion`: outer level unions along $\mathbb{N} \times_{\mathrm{lex}} Q$, decomposing
  `Order.stageUnion` and satisfying limit-boundary identities (`Order.stageBefore_zero_bot`,
  `Order.stageBefore_succ_bot`).
- `Order.shiftedLexStep`: concrete strictly growing inflationary stage operator on
  $\mathbb{N} \times_{\mathrm{lex}} \mathbb{N}$ witnessing strict stagewise growth, strict outer
  level growth, non-emptiness of `Order.stageUnion`, and non-triviality of `Order.validComplement`.
-/

@[expose] public section

namespace Order

section ComplementDeductiveStability

variable {ι α : Type*}

/-- The global union $\bigcup_{i \in \iota} F(i)$ of all elements refuted at some index $i$. -/
def refutedUnion (F : ι → Set α) : Set α :=
  ⋃ i : ι, F i

/-- Definitional characterization of `Order.refutedUnion`. -/
theorem refutedUnion_def (F : ι → Set α) :
    refutedUnion F = ⋃ i : ι, F i := rfl

/-- Membership in `Order.refutedUnion F` holds if and only if the element belongs to `F i` for
some index `i`. -/
@[simp, grind =]
lemma mem_refutedUnion_iff {F : ι → Set α} {x : α} :
    x ∈ refutedUnion F ↔ ∃ i : ι, x ∈ F i :=
  Set.mem_iUnion

/-- The complement $(\bigcup_{i \in \iota} F(i))^{\mathrm{c}}$, equal to
$\{x \in \alpha \mid \forall i,\, x \notin F(i)\}$, of globally unrefuted elements. -/
def validComplement (F : ι → Set α) : Set α :=
  (refutedUnion F)ᶜ

/-- Definitional characterization of `Order.validComplement`. -/
theorem validComplement_def (F : ι → Set α) :
    validComplement F = (refutedUnion F)ᶜ := rfl

/-- Membership in `Order.validComplement F` holds if and only if the element is refuted at no
index `i`. -/
@[simp, grind =]
lemma mem_validComplement_iff {F : ι → Set α} {x : α} :
    x ∈ validComplement F ↔ ∀ i : ι, x ∉ F i := by
  simp only [validComplement, Set.mem_compl_iff, mem_refutedUnion_iff, not_exists]

/-- If $\mathrm{bot}$ is refuted at some index $i$, then $\mathrm{bot}$ does not belong to
`Order.validComplement` for $F$. -/
theorem bot_notMem_validComplement {F : ι → Set α} {bot : α} (hbot : ∃ i : ι, bot ∈ F i) :
    bot ∉ validComplement F :=
  fun h ↦ let ⟨i, hi⟩ := hbot; mem_validComplement_iff.mp h i hi

/-- If refutation of $\mathrm{and}(x, y)$ at any stage $i$ implies refutation of $x$ or $y$ at
stage $i$, then `Order.validComplement` for $F$ is closed under $\mathrm{and}$. -/
theorem validComplement_and_mem {F : ι → Set α} {and : α → α → α}
    (hand : ∀ (i : ι) (x y : α), and x y ∈ F i → x ∈ F i ∨ y ∈ F i) {x y : α}
    (hx : x ∈ validComplement F) (hy : y ∈ validComplement F) :
    and x y ∈ validComplement F :=
  mem_validComplement_iff.mpr fun i hxy ↦
    (hand i x y hxy).elim (mem_validComplement_iff.mp hx i) (mem_validComplement_iff.mp hy i)

/-- Cross-level Modus Ponens stability: if whenever $x$ lies outside `Order.refutedUnion` for $F$
and $y \in F(i)$ there exists a stage $j$ with $\mathrm{imp}(x, y) \in F(j)$, then
`Order.validComplement` for $F$ is closed under Modus Ponens. -/
theorem validComplement_mp {F : ι → Set α} {imp : α → α → α}
    (hmp : ∀ (i : ι) (x y : α), x ∉ refutedUnion F → y ∈ F i → ∃ j : ι, imp x y ∈ F j) {x y : α}
    (hx : x ∈ validComplement F) (hxy : imp x y ∈ validComplement F) :
    y ∈ validComplement F :=
  mem_validComplement_iff.mpr fun i hyi ↦
    let ⟨j, hj⟩ := hmp i x y hx hyi
    mem_validComplement_iff.mp hxy j hj

/-- Successor-stage Modus Ponens stability along $\mathbb{N}$: if non-membership of $x$ in
`Order.refutedUnion` for $F$ together with $y \in F(p)$ forces $\mathrm{imp}(x, y) \in F(p + 1)$,
then `Order.validComplement` for $F$ is closed under Modus Ponens. -/
theorem validComplement_mp_nat_succ {F : ℕ → Set α} {imp : α → α → α}
    (hmp : ∀ (p : ℕ) (x y : α), x ∉ refutedUnion F → y ∈ F p → imp x y ∈ F (p + 1)) {x y : α}
    (hx : x ∈ validComplement F) (hxy : imp x y ∈ validComplement F) :
    y ∈ validComplement F :=
  validComplement_mp (fun p u v hu hv ↦ ⟨p + 1, hmp p u v hu hv⟩) hx hxy

/-- Same-or-successor-stage Modus Ponens stability along $\mathbb{N}$: if non-membership of $x$ in
`Order.refutedUnion` for $F$ together with $y \in F(p)$ forces $\mathrm{imp}(x, y) \in F(p)$ or
$\mathrm{imp}(x, y) \in F(p + 1)$, then `Order.validComplement` for $F$ is closed under Modus
Ponens. -/
theorem validComplement_mp_nat_self_or_succ {F : ℕ → Set α} {imp : α → α → α}
    (hmp : ∀ (p : ℕ) (x y : α),
      x ∉ refutedUnion F → y ∈ F p → imp x y ∈ F p ∨ imp x y ∈ F (p + 1))
    {x y : α} (hx : x ∈ validComplement F) (hxy : imp x y ∈ validComplement F) :
    y ∈ validComplement F :=
  validComplement_mp
    (fun p u v hu hv ↦ (hmp p u v hu hv).elim (fun h₀ ↦ ⟨p, h₀⟩) (fun h₁ ↦ ⟨p + 1, h₁⟩)) hx hxy

/-- General cross-level modal release stability: if refuting $\mathrm{eval}(t)$ at any stage $i$
forces $\mathrm{box}(t)$ to be refuted at some stage $j$, then membership of $\mathrm{box}(t)$ in
`Order.validComplement` for $F$ implies membership of $\mathrm{eval}(t)$ in `Order.validComplement`
for $F$. -/
theorem validComplement_release_of_exists {τ : Type*} {F : ι → Set α} {box eval : τ → α}
    (hrel : ∀ (i : ι) (t : τ), eval t ∈ F i → ∃ j : ι, box t ∈ F j) {t : τ}
    (hbox : box t ∈ validComplement F) :
    eval t ∈ validComplement F :=
  mem_validComplement_iff.mpr fun i hi ↦
    let ⟨j, hj⟩ := hrel i t hi
    mem_validComplement_iff.mp hbox j hj

/-- Successor-stage modal release stability along $\mathbb{N}$: if $\mathrm{eval}(t) \in F(p)$
implies $\mathrm{box}(t) \in F(p + 1)$ for all $p \in \mathbb{N}$, then membership of
$\mathrm{box}(t)$ in `Order.validComplement` for $F$ implies membership of $\mathrm{eval}(t)$ in
`Order.validComplement` for $F$. -/
theorem validComplement_release {τ : Type*} {F : ℕ → Set α} {box eval : τ → α}
    (hrel : ∀ (p : ℕ) (t : τ), eval t ∈ F p → box t ∈ F (p + 1)) {t : τ}
    (hbox : box t ∈ validComplement F) :
    eval t ∈ validComplement F :=
  validComplement_release_of_exists (fun p s hs ↦ ⟨p + 1, hrel p s hs⟩) hbox

end ComplementDeductiveStability

section TransfiniteStageHierarchyLT

variable {I α : Type*} [LT I] [WellFoundedLT I]

/-- Post-stage set $F_{\le i} = \mathrm{step}(i, \bigcup_{j < i} F_{\le j})$ defined by
well-founded recursion along a well-founded relation $(I, <)$. -/
def stageAfter (step : I → Set α → Set α) (idx : I) : Set α :=
  (wellFounded_lt : WellFounded ((· < ·) : I → I → Prop)).fix
    (fun i rec ↦ step i (⋃ j : {j : I // j < i}, rec j.1 j.2)) idx

/-- Definitional characterization of `Order.stageAfter`. -/
theorem stageAfter_def (step : I → Set α → Set α) (idx : I) :
    stageAfter step idx =
      (wellFounded_lt : WellFounded ((· < ·) : I → I → Prop)).fix
        (fun i rec ↦ step i (⋃ j : {j : I // j < i}, rec j.1 j.2)) idx := rfl

/-- Pre-stage union $F_{< i} = \bigcup_{j < i} F_{\le j}$ accumulating all post-stage sets at
strictly smaller indices. -/
def stageBefore (step : I → Set α → Set α) (idx : I) : Set α :=
  ⋃ j : {j : I // j < idx}, stageAfter step j.1

/-- Definitional characterization of `Order.stageBefore`. -/
theorem stageBefore_def (step : I → Set α → Set α) (idx : I) :
    stageBefore step idx = ⋃ j : {j : I // j < idx}, stageAfter step j.1 := rfl

/-- Global union $\bigcup_{i \in I} F_{\le i}$ of all post-stages across $I$. -/
def stageUnion (step : I → Set α → Set α) : Set α :=
  ⋃ idx : I, stageAfter step idx

/-- Definitional characterization of `Order.stageUnion`. -/
theorem stageUnion_def (step : I → Set α → Set α) :
    stageUnion step = ⋃ idx : I, stageAfter step idx := rfl

/-- Unfolding identity $F_{\le i} = \mathrm{step}(i, F_{< i})$ of transfinite stage recursion. -/
@[simp, grind =]
theorem stageAfter_eq (step : I → Set α → Set α) (idx : I) :
    stageAfter step idx = step idx (stageBefore step idx) :=
  WellFounded.fix_eq _ _ idx

/-- Membership in `Order.stageBefore` at stage $\mathrm{idx}$ holds if and only if the element
belongs to `Order.stageAfter` at some strictly smaller stage $j < \mathrm{idx}$. -/
@[simp, grind =]
theorem mem_stageBefore_iff {step : I → Set α → Set α} {idx : I} {x : α} :
    x ∈ stageBefore step idx ↔ ∃ j < idx, x ∈ stageAfter step j := by
  simp only [stageBefore, Set.mem_iUnion, Subtype.exists, exists_prop]

/-- Membership in `Order.stageUnion step` holds if and only if the element belongs to
`Order.stageAfter step idx` for some stage `idx`. -/
@[simp, grind =]
lemma mem_stageUnion_iff {step : I → Set α → Set α} {x : α} :
    x ∈ stageUnion step ↔ ∃ idx : I, x ∈ stageAfter step idx :=
  Set.mem_iUnion

/-- Whenever $i < j$, the post-stage at $i$ is contained in the pre-stage at $j$. -/
theorem stageAfter_subset_stageBefore_of_lt {step : I → Set α → Set α} {i j : I} (hij : i < j) :
    stageAfter step i ⊆ stageBefore step j :=
  fun _ hx ↦ mem_stageBefore_iff.mpr ⟨i, hij, hx⟩

/-- If each step operator is extensive ($S \subseteq \mathrm{step}(i, S)$), then every pre-stage is
contained in the corresponding post-stage. -/
theorem stageBefore_subset_stageAfter {step : I → Set α → Set α}
    (h_infl : ∀ (idx : I) (S : Set α), S ⊆ step idx S) (idx : I) :
    stageBefore step idx ⊆ stageAfter step idx := by
  rw [stageAfter_eq]
  exact h_infl idx (stageBefore step idx)

/-- Bridge from `Order.IsInflationaryOperator`: if the step operator at each stage satisfies
`Order.IsInflationaryOperator` on $\mathcal{P}(\alpha)$, then `Order.stageBefore` is contained in
`Order.stageAfter` at every stage. -/
theorem stageBefore_subset_stageAfter_of_isInflationaryOperator {step : I → Set α → Set α}
    (h_op : ∀ idx : I, IsInflationaryOperator (step idx)) (idx : I) :
    stageBefore step idx ⊆ stageAfter step idx :=
  stageBefore_subset_stageAfter (fun i S ↦ (h_op i).le_apply S) idx

/-- Least-entry principle: an element belongs to `Order.stageUnion` if and only if there exists a
stage $\mathrm{idx} \in I$ at which it enters `Order.stageAfter` without already lying in
`Order.stageBefore`. -/
theorem mem_stageUnion_iff_exists_least_entry {step : I → Set α → Set α} {x : α} :
    x ∈ stageUnion step ↔ ∃ idx : I, x ∈ stageAfter step idx ∧ x ∉ stageBefore step idx := by
  refine ⟨fun hx ↦ ?_, fun ⟨idx, hidx, _⟩ ↦ mem_stageUnion_iff.mpr ⟨idx, hidx⟩⟩
  obtain ⟨i₀, hi₀⟩ := mem_stageUnion_iff.mp hx
  obtain ⟨idx, hidxA, hmin⟩ :=
    (wellFounded_lt : WellFounded ((· < ·) : I → I → Prop)).has_min
      {i : I | x ∈ stageAfter step i} ⟨i₀, hi₀⟩
  exact ⟨idx, hidxA, fun hbef ↦
    let ⟨j, hjlt, hj⟩ := mem_stageBefore_iff.mp hbef
    hmin j hj hjlt⟩

/-- If membership of $b$ in `Order.stageAfter` implies membership of $a$ in `Order.stageAfter` at
every stage, the same implication transfers to `Order.stageBefore`. -/
lemma stageBefore_imp_of_stageAfter_imp {step : I → Set α → Set α} {a b : α}
    (hab : ∀ idx : I, b ∈ stageAfter step idx → a ∈ stageAfter step idx) (idx : I)
    (hb : b ∈ stageBefore step idx) :
    a ∈ stageBefore step idx :=
  let ⟨j, hjlt, hbj⟩ := mem_stageBefore_iff.mp hb
  mem_stageBefore_iff.mpr ⟨j, hjlt, hab j hbj⟩

/-- Simultaneous stepwise exclusion criterion: if $z$ can enter
$\mathrm{step}(\mathrm{idx}, S) \setminus S$ only when $a \notin S$ and $b ∈ S$, whereas
membership of $b$ in `Order.stageAfter` implies membership of $a$ in `Order.stageAfter` at every
stage, then $z$ never enters `Order.stageUnion`. -/
theorem notMem_stageUnion_of_step_diff {step : I → Set α → Set α} {z a b : α}
    (hz : ∀ (idx : I) (S : Set α), z ∈ step idx S \ S → a ∉ S ∧ b ∈ S)
    (hab : ∀ idx : I, b ∈ stageAfter step idx → a ∈ stageAfter step idx) :
    z ∉ stageUnion step := by
  intro hmem
  obtain ⟨idx, hafter, hbefore⟩ := mem_stageUnion_iff_exists_least_entry.mp hmem
  rw [stageAfter_eq] at hafter
  obtain ⟨hna, hb⟩ := hz idx (stageBefore step idx) ⟨hafter, hbefore⟩
  exact hna (stageBefore_imp_of_stageAfter_imp hab idx hb)

end TransfiniteStageHierarchyLT

section TransfiniteStageHierarchyPreorder

variable {I α : Type*} [Preorder I] [WellFoundedLT I]

/-- At the bottom index $\bot$ of a well-founded preorder, `Order.stageBefore` is empty. -/
@[simp]
theorem stageBefore_bot [OrderBot I] (step : I → Set α → Set α) :
    stageBefore step ⊥ = ∅ :=
  Set.eq_empty_iff_forall_notMem.mpr fun _ hx ↦
    let ⟨_, hj, _⟩ := mem_stageBefore_iff.mp hx
    not_lt_bot hj

/-- Over any well-founded preorder, `Order.stageBefore` is monotone in the stage index. -/
theorem stageBefore_mono (step : I → Set α → Set α) :
    Monotone (stageBefore step) :=
  fun _ _ hij _ hx ↦
    let ⟨k, hki, hkx⟩ := mem_stageBefore_iff.mp hx
    mem_stageBefore_iff.mpr ⟨k, hki.trans_le hij, hkx⟩

/-- Bounded least-entry principle: if $x \in \mathrm{stageAfter}(\mathrm{step}, \mathrm{idx})$,
there exists $i \le \mathrm{idx}$ with $x \in \mathrm{stageAfter}(\mathrm{step}, i)$ and
$x \notin \mathrm{stageBefore}(\mathrm{step}, i)$. -/
theorem exists_le_mem_stageAfter_notMem_stageBefore {step : I → Set α → Set α} {idx : I} {x : α}
    (hx : x ∈ stageAfter step idx) :
    ∃ i ≤ idx, x ∈ stageAfter step i ∧ x ∉ stageBefore step i := by
  obtain ⟨i, ⟨hile, hiA⟩, hmin⟩ :=
    (wellFounded_lt : WellFounded ((· < ·) : I → I → Prop)).has_min
      {j : I | j ≤ idx ∧ x ∈ stageAfter step j} ⟨idx, le_rfl, hx⟩
  exact ⟨i, hile, hiA, fun hbef ↦
    let ⟨j, hjlt, hjA⟩ := mem_stageBefore_iff.mp hbef
    hmin j ⟨hjlt.le.trans hile, hjA⟩ hjlt⟩

end TransfiniteStageHierarchyPreorder

section TransfiniteStageHierarchyPartialOrder

variable {I α : Type*} [PartialOrder I] [WellFoundedLT I]

/-- Over a well-founded partial order, if every step operator is extensive
($S \subseteq \mathrm{step}(\mathrm{idx}, S)$), then `Order.stageAfter` is monotone in the stage
index. -/
theorem stageAfter_mono {step : I → Set α → Set α}
    (h_infl : ∀ (idx : I) (S : Set α), S ⊆ step idx S) :
    Monotone (stageAfter step) := by
  intro i j hij
  rcases eq_or_lt_of_le hij with rfl | hlt
  · exact Set.Subset.rfl
  · exact (stageAfter_subset_stageBefore_of_lt hlt).trans (stageBefore_subset_stageAfter h_infl j)

/-- Over a well-founded partial order, if the step operator at every stage satisfies
`Order.IsInflationaryOperator`, then `Order.stageAfter` is monotone in the stage index. -/
theorem stageAfter_mono_of_isInflationaryOperator {step : I → Set α → Set α}
    (h_op : ∀ idx : I, IsInflationaryOperator (step idx)) :
    Monotone (stageAfter step) :=
  stageAfter_mono fun i S ↦ (h_op i).le_apply S

end TransfiniteStageHierarchyPartialOrder

section TransfiniteStageHierarchyLinearOrder

variable {I α : Type*} [LinearOrder I] [WellFoundedLT I]

/-- Over a well-founded linear order, the least-entry stage of any element is unique. -/
theorem least_entry_unique {step : I → Set α → Set α} {x : α} {i j : I}
    (hi : x ∈ stageAfter step i ∧ x ∉ stageBefore step i)
    (hj : x ∈ stageAfter step j ∧ x ∉ stageBefore step j) :
    i = j := by
  rcases lt_trichotomy i j with hij | rfl | hji
  · exact (hj.2 (stageAfter_subset_stageBefore_of_lt hij hi.1)).elim
  · rfl
  · exact (hi.2 (stageAfter_subset_stageBefore_of_lt hji hj.1)).elim

/-- Over a well-founded linear order, membership in `Order.stageUnion` is equivalent to the
existence of a unique least-entry stage. -/
theorem mem_stageUnion_iff_existsUnique_least_entry {step : I → Set α → Set α} {x : α} :
    x ∈ stageUnion step ↔ ∃! idx : I, x ∈ stageAfter step idx ∧ x ∉ stageBefore step idx :=
  ⟨fun hx ↦
    let ⟨idx, hidx⟩ := mem_stageUnion_iff_exists_least_entry.mp hx
    ⟨idx, hidx, fun _ hj ↦ least_entry_unique hj hidx⟩,
    fun ⟨idx, hidx, _⟩ ↦ mem_stageUnion_iff.mpr ⟨idx, hidx.1⟩⟩

end TransfiniteStageHierarchyLinearOrder

section LexicographicLevelHierarchyLT

variable {Q α : Type*} [LT Q] [WellFoundedLT Q]

/-- The $p$-th outer level union $\bigcup_{q \in Q} F_{\le (p, q)}$ of a transfinite stage
hierarchy indexed by the lexicographic product $\mathbb{N} \times_{\mathrm{lex}} Q$. -/
def levelUnion (step : (ℕ ×ₗ Q) → Set α → Set α) (p : ℕ) : Set α :=
  ⋃ q : Q, stageAfter step (toLex (p, q))

/-- Definitional characterization of `Order.levelUnion`. -/
theorem levelUnion_def (step : (ℕ ×ₗ Q) → Set α → Set α) (p : ℕ) :
    levelUnion step p = ⋃ q : Q, stageAfter step (toLex (p, q)) := rfl

/-- Membership in `Order.levelUnion step p` holds if and only if the element belongs to
`Order.stageAfter step (toLex (p, q))` for some `q : Q`. -/
@[simp, grind =]
lemma mem_levelUnion_iff {step : (ℕ ×ₗ Q) → Set α → Set α} {p : ℕ} {x : α} :
    x ∈ levelUnion step p ↔ ∃ q : Q, x ∈ stageAfter step (toLex (p, q)) :=
  Set.mem_iUnion

/-- Decomposition of the global `Order.stageUnion` over $\mathbb{N} \times_{\mathrm{lex}} Q$ as the
countable union of its outer levels `Order.levelUnion`. -/
theorem stageUnion_eq_iUnion_levelUnion (step : (ℕ ×ₗ Q) → Set α → Set α) :
    stageUnion step = ⋃ p : ℕ, levelUnion step p := by
  ext x
  simp only [mem_stageUnion_iff, Set.mem_iUnion, mem_levelUnion_iff]
  exact ⟨fun ⟨idx, hidx⟩ ↦ ⟨(ofLex idx).1, (ofLex idx).2, hidx⟩,
    fun ⟨p, q, hpq⟩ ↦ ⟨toLex (p, q), hpq⟩⟩

/-- Applying `Order.refutedUnion` to the outer level family `Order.levelUnion` yields
`Order.stageUnion`. -/
theorem refutedUnion_levelUnion_eq_stageUnion (step : (ℕ ×ₗ Q) → Set α → Set α) :
    refutedUnion (levelUnion step) = stageUnion step :=
  (stageUnion_eq_iUnion_levelUnion step).symm

/-- Whenever $p < p'$, the outer level `Order.levelUnion` at $p$ is contained in
`Order.stageBefore` at $(p', q)$ (via `toLex`) for every $q \in Q$. -/
theorem levelUnion_subset_stageBefore_of_lt {step : (ℕ ×ₗ Q) → Set α → Set α} {p p' : ℕ}
    (hp : p < p') (q : Q) :
    levelUnion step p ⊆ stageBefore step (toLex (p', q)) :=
  fun _ hx ↦
    let ⟨_, hq₀⟩ := mem_levelUnion_iff.mp hx
    stageAfter_subset_stageBefore_of_lt (Prod.Lex.toLex_lt_toLex.mpr (Or.inl hp)) hq₀

end LexicographicLevelHierarchyLT

section LexicographicLevelHierarchyPartialOrder

variable {Q α : Type*} [PartialOrder Q] [WellFoundedLT Q]

/-- Under extensivity $S \subseteq \mathrm{step}(\mathrm{idx}, S)$, the outer level family
`Order.levelUnion` is monotone along $\mathbb{N}$. -/
theorem levelUnion_mono {step : (ℕ ×ₗ Q) → Set α → Set α}
    (h_infl : ∀ (idx : ℕ ×ₗ Q) (S : Set α), S ⊆ step idx S) :
    Monotone (levelUnion step) :=
  fun p₁ p₂ hp _ hx ↦
    let ⟨q, hq⟩ := mem_levelUnion_iff.mp hx
    have hle : toLex (p₁, q) ≤ toLex (p₂, q) := Prod.Lex.toLex_mono ⟨hp, le_rfl⟩
    mem_levelUnion_iff.mpr ⟨q, stageAfter_mono h_infl hle hq⟩

/-- If the step operator at every stage satisfies `Order.IsInflationaryOperator`, then the outer
level family `Order.levelUnion` is monotone along $\mathbb{N}$. -/
theorem levelUnion_mono_of_isInflationaryOperator {step : (ℕ ×ₗ Q) → Set α → Set α}
    (h_op : ∀ idx : ℕ ×ₗ Q, IsInflationaryOperator (step idx)) :
    Monotone (levelUnion step) :=
  levelUnion_mono fun i S ↦ (h_op i).le_apply S

/-- At the initial lexicographic stage $(0, \bot)$, `Order.stageBefore` is empty. -/
@[simp]
theorem stageBefore_zero_bot [OrderBot Q] (step : (ℕ ×ₗ Q) → Set α → Set α) :
    stageBefore step (toLex (0, ⊥)) = ∅ :=
  stageBefore_bot step

/-- Limit-boundary identity: under extensivity $S \subseteq \mathrm{step}(\mathrm{idx}, S)$,
`Order.stageBefore` at $(p + 1, \bot)$ equals the $p$-th outer level union `Order.levelUnion` at
$p$. -/
theorem stageBefore_succ_bot [OrderBot Q] {step : (ℕ ×ₗ Q) → Set α → Set α}
    (h_infl : ∀ (idx : ℕ ×ₗ Q) (S : Set α), S ⊆ step idx S) (p : ℕ) :
    stageBefore step (toLex (p + 1, ⊥)) = levelUnion step p := by
  refine Set.Subset.antisymm (fun x hx ↦ ?_)
    (levelUnion_subset_stageBefore_of_lt (Nat.lt_succ_self p) ⊥)
  obtain ⟨idx, hlt, hidx⟩ := mem_stageBefore_iff.mp hx
  have hlt' : (ofLex idx).1 < p + 1 ∨ (ofLex idx).1 = p + 1 ∧ (ofLex idx).2 < ⊥ :=
    Prod.Lex.toLex_lt_toLex.mp hlt
  rcases hlt' with hr | ⟨_, hbot⟩
  · have hle : idx ≤ toLex (p, (ofLex idx).2) :=
      Prod.Lex.le_iff'.mpr ⟨Nat.lt_succ_iff.mp hr, fun _ ↦ le_rfl⟩
    exact mem_levelUnion_iff.mpr ⟨(ofLex idx).2, stageAfter_mono h_infl hle hidx⟩
  · exact (not_lt_bot hbot).elim

end LexicographicLevelHierarchyPartialOrder

section ConcreteShiftedLexStageHierarchy

/-- Concrete inflationary step operator on $\mathbb{N} \times_{\mathrm{lex}} \mathbb{N}$ inserting
$(p, q + 1)$ at stage $(p, q)$. -/
def shiftedLexStep (idx : ℕ ×ₗ ℕ) (S : Set (ℕ × ℕ)) : Set (ℕ × ℕ) :=
  insert ((ofLex idx).1, (ofLex idx).2 + 1) S

/-- Definitional characterization of `Order.shiftedLexStep`. -/
theorem shiftedLexStep_def (idx : ℕ ×ₗ ℕ) (S : Set (ℕ × ℕ)) :
    shiftedLexStep idx S = insert ((ofLex idx).1, (ofLex idx).2 + 1) S := rfl

/-- Membership characterization for `Order.shiftedLexStep idx S`. -/
@[simp, grind =]
lemma mem_shiftedLexStep_iff {idx : ℕ ×ₗ ℕ} {S : Set (ℕ × ℕ)} {x : ℕ × ℕ} :
    x ∈ shiftedLexStep idx S ↔ x = ((ofLex idx).1, (ofLex idx).2 + 1) ∨ x ∈ S :=
  Set.mem_insert_iff

/-- Every stage of `Order.shiftedLexStep` satisfies `Order.IsInflationaryOperator` on
$\mathcal{P}(\mathbb{N} \times \mathbb{N})$. -/
theorem isInflationaryOperator_shiftedLexStep (idx : ℕ ×ₗ ℕ) :
    IsInflationaryOperator (shiftedLexStep idx) :=
  isInflationaryOperator_iff (shiftedLexStep idx) |>.mpr
    ⟨fun _ _ hST ↦ Set.insert_subset_insert hST, fun S ↦ Set.subset_insert _ S⟩

/-- Explicit characterization of post-stages for `Order.shiftedLexStep`: an element belongs to
`Order.stageAfter` at $\mathrm{idx}$ if and only if it equals $(k_1, k_2 + 1)$ for some
$k \le \mathrm{idx}$. -/
lemma mem_stageAfter_shiftedLexStep_iff (idx : ℕ ×ₗ ℕ) (x : ℕ × ℕ) :
    x ∈ stageAfter shiftedLexStep idx ↔
      ∃ k ≤ idx, x = ((ofLex k).1, (ofLex k).2 + 1) := by
  induction idx using
    (wellFounded_lt : WellFounded ((· < ·) : (ℕ ×ₗ ℕ) → (ℕ ×ₗ ℕ) → Prop)).induction with
  | h i ih =>
    rw [stageAfter_eq, mem_shiftedLexStep_iff, mem_stageBefore_iff]
    refine ⟨?_, ?_⟩
    · rintro (rfl | ⟨j, hji, hj⟩)
      · exact ⟨i, le_rfl, rfl⟩
      · obtain ⟨k, hkj, rfl⟩ := (ih j hji).mp hj
        exact ⟨k, (hkj.trans_lt hji).le, rfl⟩
    · rintro ⟨k, hki, rfl⟩
      rcases eq_or_lt_of_le hki with rfl | hlt
      · exact Or.inl rfl
      · exact Or.inr ⟨k, hlt, (ih k hlt).mpr ⟨k, le_rfl, rfl⟩⟩

/-- Strict stagewise growth: `Order.stageBefore` is a proper subset of `Order.stageAfter` for
`Order.shiftedLexStep` at every lexicographic stage
$\mathrm{idx} \in \mathbb{N} \times_{\mathrm{lex}} \mathbb{N}$. -/
theorem stageBefore_shiftedLexStep_ssubset_stageAfter (idx : ℕ ×ₗ ℕ) :
    stageBefore shiftedLexStep idx ⊂ stageAfter shiftedLexStep idx := by
  refine Set.ssubset_iff_subset_ne.mpr
    ⟨stageBefore_subset_stageAfter_of_isInflationaryOperator isInflationaryOperator_shiftedLexStep
      idx, fun heq ↦ ?_⟩
  have hafter : ((ofLex idx).1, (ofLex idx).2 + 1) ∈ stageAfter shiftedLexStep idx :=
    (mem_stageAfter_shiftedLexStep_iff idx _).mpr ⟨idx, le_rfl, rfl⟩
  have hbefore : ((ofLex idx).1, (ofLex idx).2 + 1) ∈ stageBefore shiftedLexStep idx :=
    heq ▸ hafter
  obtain ⟨j, hjlt, hj⟩ := mem_stageBefore_iff.mp hbefore
  obtain ⟨k, hkj, hpair⟩ := (mem_stageAfter_shiftedLexStep_iff j _).mp hj
  have hk_eq : k = idx := by
    apply ofLex.injective
    ext
    · exact (Prod.mk.inj hpair).1.symm
    · exact Nat.add_right_cancel (Prod.mk.inj hpair).2.symm
  exact (hk_eq ▸ hkj.trans_lt hjlt).false

/-- Strict outer-level growth: the outer level family `Order.levelUnion` for
`Order.shiftedLexStep` is strictly monotone along $\mathbb{N}$. -/
theorem levelUnion_shiftedLexStep_strictMono :
    StrictMono (levelUnion shiftedLexStep) := by
  intro p₁ p₂ hp
  refine Set.ssubset_iff_subset_ne.mpr
    ⟨levelUnion_mono_of_isInflationaryOperator isInflationaryOperator_shiftedLexStep hp.le,
      fun heq ↦ ?_⟩
  have hmem₂ : (p₂, 1) ∈ levelUnion shiftedLexStep p₂ :=
    mem_levelUnion_iff.mpr ⟨0, (mem_stageAfter_shiftedLexStep_iff (toLex (p₂, 0)) (p₂, 1)).mpr
      ⟨toLex (p₂, 0), le_rfl, rfl⟩⟩
  have hmem₁ : (p₂, 1) ∈ levelUnion shiftedLexStep p₁ := heq ▸ hmem₂
  obtain ⟨q, hq⟩ := mem_levelUnion_iff.mp hmem₁
  obtain ⟨k, hk, hpair⟩ := (mem_stageAfter_shiftedLexStep_iff (toLex (p₁, q)) (p₂, 1)).mp hq
  have hfst : p₂ = (ofLex k).1 := (Prod.mk.inj hpair).1
  have hkle : (ofLex k).1 ≤ p₁ := Prod.Lex.monotone_fst k (toLex (p₁, q)) hk
  exact (hp.not_ge (hfst ▸ hkle)).elim

/-- Non-emptiness witness: $(0, 1)$ belongs to `Order.stageUnion` for `Order.shiftedLexStep`. -/
theorem zero_one_mem_stageUnion_shiftedLexStep :
    (0, 1) ∈ stageUnion shiftedLexStep :=
  mem_stageUnion_iff.mpr ⟨toLex (0, 0),
    (mem_stageAfter_shiftedLexStep_iff (toLex (0, 0)) (0, 1)).mpr ⟨toLex (0, 0), le_rfl, rfl⟩⟩

/-- Non-trivial exclusion via `Order.notMem_stageUnion_of_step_diff`: no pair $(p, 0)$ ever enters
`Order.stageUnion` for `Order.shiftedLexStep`. -/
theorem fst_zero_notMem_stageUnion_shiftedLexStep (p : ℕ) :
    (p, 0) ∉ stageUnion shiftedLexStep := by
  refine notMem_stageUnion_of_step_diff (a := (0, 0)) (b := (0, 0)) (fun idx S hdiff ↦ ?_)
    (fun _ h ↦ h)
  rcases hdiff.1 with hpair | hmem
  · exact (Nat.succ_ne_zero (ofLex idx).2 (Prod.mk.inj hpair).2.symm).elim
  · exact (hdiff.2 hmem).elim

/-- Positive valid-complement witness: every pair $(p, 0)$ belongs to `Order.validComplement` for
the outer level family `Order.levelUnion` of `Order.shiftedLexStep`. -/
theorem fst_zero_mem_validComplement_levelUnion_shiftedLexStep (p : ℕ) :
    (p, 0) ∈ validComplement (levelUnion shiftedLexStep) := by
  rw [validComplement_def, Set.mem_compl_iff, refutedUnion_levelUnion_eq_stageUnion]
  exact fst_zero_notMem_stageUnion_shiftedLexStep p

/-- Negative valid-complement witness: $(0, 1)$ does not belong to `Order.validComplement` for
the outer level family `Order.levelUnion` of `Order.shiftedLexStep`. -/
theorem zero_one_notMem_validComplement_levelUnion_shiftedLexStep :
    (0, 1) ∉ validComplement (levelUnion shiftedLexStep) := by
  rw [validComplement_def, Set.mem_compl_iff, not_not, refutedUnion_levelUnion_eq_stageUnion]
  exact zero_one_mem_stageUnion_shiftedLexStep

end ConcreteShiftedLexStageHierarchy

end Order
