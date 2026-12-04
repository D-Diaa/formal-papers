module

public import PaperLib.GroupTheory.Presentation.Basic
public import PaperLib.GroupTheory.Presentation.Length
public import Mathlib.GroupTheory.PresentedGroup

import TauCeti.GroupTheory.PresentedGroup

/-!
# Balanced Presentations, Andrews--Curtis Moves, and the Andrews--Curtis Conjecture

A **balanced finite group presentation** of rank $n$ consists of an $n$-tuple of relators
$r_0, \dots, r_{n-1} \in F(\mathrm{Fin}\, n)$ on $n$ generators, presenting the quotient group
$G(P) = \langle x_0, \dots, x_{n-1} \mid r_0, \dots, r_{n-1} \rangle$.

The elementary **Andrews--Curtis moves** on balanced presentations of rank $n$ are:
1. **(AC1) Right multiplication**: replace $r_i$ by $r_i r_j$ for $i \neq j$;
2. **(AC2) Inversion**: replace $r_i$ by $r_i^{-1}$;
3. **(AC3) Generator conjugation**: replace $r_i$ by $x_g^{\pm 1} r_i x_g^{\mp 1}$.

Two balanced presentations of rank $n$ are **Andrews--Curtis equivalent** (`ACEquiv`) if one is
obtained from the other by a finite sequence of elementary moves. Allowing **stabilization**
$P \mapsto P \oplus \langle x_n \mid x_n \rangle$ (`(AC4)` / `(AC5)`) yields **stable
Andrews--Curtis equivalence** (`StableACEquiv`). Because elementary moves preserve the normal
closure of the relators and stabilization introduces a generator equated to $1$, both equivalences
preserve the isomorphism type of the presented group.

This module develops the formal API for balanced presentations, elementary Andrews--Curtis moves
(including exact cardinality $3 n^2$, explicit inverse move sequences, normal-closure invariance,
word conjugation, normal-closure relator substitution, and relator swapping), stabilization,
unconditional proofs of the Andrews--Curtis property in ranks $0$ and $1$, a non-triviality
obstruction for $\mathbb{Z}/2\mathbb{Z}$, and the canonical statements of the
**Andrews--Curtis Conjecture** and **Stable Andrews--Curtis Conjecture** (Andrews and Curtis,
*Proc. Amer. Math. Soc.* **16** (1965), 192--195).

## Main declarations

* `Group.BalancedPresentation`, `Group.BalancedPresentation.ofFn`,
  `Group.BalancedPresentation.relatorSet`, `Group.BalancedPresentation.Presented`,
  `Group.BalancedPresentation.toPresentation`, `Group.BalancedPresentation.length`,
  `Group.BalancedPresentation.trivial`, `Group.BalancedPresentation.subsingleton_presented_trivial`:
  balanced finite presentations of rank $n$, presented groups, total relator length, and trivial
  presentations.
* `Group.ACMove`, `Group.ACMove.equivSum`, `Group.ACMove.card`, `Group.ACMove.apply`,
  `Group.ACMove.applyList`, `Group.ACMove.normalClosure_apply`, `Group.ACMove.invMoves`,
  `Group.ACMove.applyList_invMoves`: elementary Andrews--Curtis moves, exact move count $3 n^2$,
  normal-closure invariance, and explicit inverse move lists.
* `Group.BalancedPresentation.ACStep`, `Group.BalancedPresentation.ACEquiv`,
  `Group.BalancedPresentation.acequiv_iff_exists_applyList`,
  `Group.BalancedPresentation.ACEquiv.normalClosure_eq`,
  `Group.BalancedPresentation.ACEquiv.presentedMulEquiv`,
  `Group.BalancedPresentation.ACEquiv.conj_word`,
  `Group.BalancedPresentation.ACEquiv.mul_normalClosure_other`,
  `Group.BalancedPresentation.ACEquiv.swap_inv`,
  `Group.BalancedPresentation.ACEquiv.swap`,
  `Group.BalancedPresentation.IsACTrivial`: Andrews--Curtis equivalence, group isomorphism
  invariance, combinatorial relator operations, and Andrews--Curtis triviality.
* `Group.BalancedPresentation.stabilize`, `Group.BalancedPresentation.length_stabilize`,
  `Group.BalancedPresentation.stabilizePresentedMulEquiv`,
  `Group.BalancedPresentation.StableACEquiv`,
  `Group.BalancedPresentation.StableACEquiv.nonempty_presentedMulEquiv`,
  `Group.BalancedPresentation.IsStablyACTrivial`: stabilization and stable Andrews--Curtis
  equivalence.
* `Group.BalancedPresentation.isACTrivial_of_subsingleton_zero`,
  `Group.BalancedPresentation.isACTrivial_of_subsingleton_one`,
  `Group.BalancedPresentation.zmodTwoPresentation`,
  `Group.BalancedPresentation.not_isStablyACTrivial_zmodTwoPresentation`: unconditional low-rank
  triviality theorems and a $\mathbb{Z}/2\mathbb{Z}$ obstruction witness.
* `Group.AndrewsCurtisConjecture`, `Group.StableAndrewsCurtisConjecture`,
  `Group.AndrewsCurtisConjecture.stable`: canonical statements of the Andrews--Curtis and Stable
  Andrews--Curtis conjectures and their implication.
-/

public section

namespace Group

/-! ### 1. Balanced Presentations -/

/-- A **balanced finite group presentation** of rank `n`, consisting of `n` relators
`r_0, ..., r_{n-1} ∈ FreeGroup (Fin n)` on `n` generators. -/
@[ext]
structure BalancedPresentation (n : ℕ) where
  /-- The `n`-tuple of relators in `FreeGroup (Fin n)`. -/
  relator : Fin n → FreeGroup (Fin n)

namespace BalancedPresentation

/-- Coerce a balanced presentation `P` to its relator tuple `Fin n → FreeGroup (Fin n)`. -/
instance instFunLike (n : ℕ) :
    FunLike (BalancedPresentation n) (Fin n) (FreeGroup (Fin n)) where
  coe P := P.relator
  coe_injective _ _ h := BalancedPresentation.ext h

/-- Coercion of `BalancedPresentation.mk f` to a function evaluates to `f`. -/
@[simp, grind =]
theorem coe_mk {n : ℕ} (f : Fin n → FreeGroup (Fin n)) (i : Fin n) :
    (⟨f⟩ : BalancedPresentation n) i = f i := rfl

/-- The `relator` field coincides with function coercion. -/
@[simp, grind =]
theorem relator_eq_coe {n : ℕ} (P : BalancedPresentation n) : P.relator = P := rfl

/-- Pointwise equality characterization for balanced presentations. -/
theorem ext_iff' {n : ℕ} {P Q : BalancedPresentation n} :
    P = Q ↔ ∀ i : Fin n, P i = Q i :=
  BalancedPresentation.ext_iff.trans funext_iff

/-- Decidable equality on balanced presentations of rank `n`. -/
instance instDecidableEq (n : ℕ) : DecidableEq (BalancedPresentation n) :=
  fun P Q ↦ decidable_of_iff (P.relator = Q.relator) BalancedPresentation.ext_iff.symm

/-- There is a unique balanced presentation of rank `0`. -/
instance instSubsingletonZero : Subsingleton (BalancedPresentation 0) :=
  ⟨fun _ _ ↦ BalancedPresentation.ext (funext fun i ↦ Fin.elim0 i)⟩

/-- Construct a balanced presentation of rank `n` from a relator tuple
`Fin n → FreeGroup (Fin n)`. -/
def ofFn {n : ℕ} (f : Fin n → FreeGroup (Fin n)) : BalancedPresentation n := ⟨f⟩

/-- Unfolding lemma for `Group.BalancedPresentation.ofFn`. -/
theorem ofFn_def {n : ℕ} (f : Fin n → FreeGroup (Fin n)) : ofFn f = ⟨f⟩ := by rw [ofFn]

/-- Evaluating `ofFn f` at index `i` yields `f i`. -/
@[simp, grind =]
theorem ofFn_apply {n : ℕ} (f : Fin n → FreeGroup (Fin n)) (i : Fin n) :
    ofFn f i = f i := by rw [ofFn_def, coe_mk]

/-- The underlying set of relators `{P 0, ..., P (n - 1)}` of a balanced presentation `P`. -/
def relatorSet {n : ℕ} (P : BalancedPresentation n) : Set (FreeGroup (Fin n)) :=
  Set.range P

/-- Unfolding lemma for `Group.BalancedPresentation.relatorSet`. -/
theorem relatorSet_def {n : ℕ} (P : BalancedPresentation n) :
    P.relatorSet = Set.range P := by rw [relatorSet]

/-- Membership in `P.relatorSet` means being `P i` for some `i : Fin n`. -/
@[simp, grind =]
theorem mem_relatorSet_iff {n : ℕ} (P : BalancedPresentation n) (w : FreeGroup (Fin n)) :
    w ∈ P.relatorSet ↔ ∃ i : Fin n, P i = w := by rw [relatorSet_def]; exact Iff.rfl

/-- Every entry `P i` lies in `P.relatorSet`. -/
theorem apply_mem_relatorSet {n : ℕ} (P : BalancedPresentation n) (i : Fin n) :
    P i ∈ P.relatorSet :=
  (mem_relatorSet_iff P (P i)).mpr ⟨i, rfl⟩

/-- The relator set of any balanced presentation is finite. -/
theorem finite_relatorSet {n : ℕ} (P : BalancedPresentation n) : P.relatorSet.Finite := by
  rw [relatorSet_def]
  exact Set.finite_range P

/-- The group `PresentedGroup P.relatorSet` presented by a balanced presentation `P`. -/
abbrev Presented {n : ℕ} (P : BalancedPresentation n) : Type :=
  PresentedGroup P.relatorSet

/-- View a balanced presentation `P` as a canonical `Group.Presentation` of `P.Presented`. -/
def toPresentation {n : ℕ} (P : BalancedPresentation n) :
    Presentation P.Presented (Fin n) :=
  Presentation.presentedGroup P.relatorSet

/-- Unfolding lemma for `Group.BalancedPresentation.toPresentation`. -/
theorem toPresentation_def {n : ℕ} (P : BalancedPresentation n) :
    P.toPresentation = Presentation.presentedGroup P.relatorSet := by
  rw [toPresentation]

/-- The generator map of `P.toPresentation` is `PresentedGroup.of`. -/
@[simp, grind =]
theorem toPresentation_val {n : ℕ} (P : BalancedPresentation n) :
    P.toPresentation.val = PresentedGroup.of := by
  rw [toPresentation_def, Presentation.presentedGroup_val]

/-- The relator set of `P.toPresentation` is `P.relatorSet`. -/
@[simp, grind =]
theorem toPresentation_rel {n : ℕ} (P : BalancedPresentation n) :
    P.toPresentation.rel = P.relatorSet := by
  rw [toPresentation_def, Presentation.presentedGroup_rel]

/-- The **total relator word length** $\sum_{i=0}^{n-1} |r_i|_{\mathrm{red}}$ of a balanced
presentation `P`. -/
noncomputable def length {n : ℕ} (P : BalancedPresentation n) : ℕ :=
  ∑ i : Fin n, FreeGroup.wordLength (P i)

/-- Unfolding lemma for `Group.BalancedPresentation.length`. -/
theorem length_def {n : ℕ} (P : BalancedPresentation n) :
    P.length = ∑ i : Fin n, FreeGroup.wordLength (P i) := by rw [length]

/-- Total relator word length of `ofFn f`. -/
@[simp, grind =]
theorem length_ofFn {n : ℕ} (f : Fin n → FreeGroup (Fin n)) :
    (ofFn f).length = ∑ i : Fin n, FreeGroup.wordLength (f i) := by
  simp [length_def]

/-- The **trivial balanced presentation** $\langle x_0, \dots, x_{n-1} \mid x_0, \dots, x_{n-1}
\rangle$ of rank `n`. -/
def trivial (n : ℕ) : BalancedPresentation n :=
  ofFn FreeGroup.of

/-- Unfolding lemma for `Group.BalancedPresentation.trivial`. -/
theorem trivial_def (n : ℕ) : trivial n = ofFn FreeGroup.of := by rw [trivial]

/-- The `i`-th relator of `trivial n` is the generator `FreeGroup.of i`. -/
@[simp, grind =]
theorem trivial_apply (n : ℕ) (i : Fin n) : trivial n i = FreeGroup.of i := by
  rw [trivial_def, ofFn_apply]

/-- The trivial balanced presentation of rank `n` has total relator length `n`. -/
@[simp, grind =]
theorem length_trivial (n : ℕ) : (trivial n).length = n := by
  simp [length_def]

/-- The group presented by `trivial n` is a subsingleton (trivial group). -/
theorem subsingleton_presented_trivial (n : ℕ) : Subsingleton (trivial n).Presented := by
  refine ⟨fun a b ↦ ?_⟩
  have h1 : ∀ x : (trivial n).Presented, x = 1 := by
    intro x
    obtain ⟨w, rfl⟩ := PresentedGroup.mk_surjective _ x
    induction w using FreeGroup.induction_on with
    | one => exact map_one _
    | of i =>
      rw [← trivial_apply n i]
      exact PresentedGroup.one_of_mem (apply_mem_relatorSet (trivial n) i)
    | inv_of i ih =>
      rw [map_inv, ih, inv_one]
    | mul u v ihu ihv =>
      rw [map_mul, ihu, ihv, mul_one]
  rw [h1 a, h1 b]

end BalancedPresentation

/-! ### 2. Elementary Andrews--Curtis Moves -/

/-- An **elementary Andrews--Curtis move** on balanced presentations of rank `n`:
* `mul i j hne` **(AC1)**: replace $r_i$ by $r_i r_j$ ($i \neq j$);
* `inv i` **(AC2)**: replace $r_i$ by $r_i^{-1}$;
* `conj i g pos` **(AC3)**: replace $r_i$ by $x_g^{\pm 1} r_i x_g^{\mp 1}$. -/
inductive ACMove (n : ℕ) : Type
  /-- **(AC1)**: right-multiply relator `i` by relator `j` (`i ≠ j`). -/
  | mul (i j : Fin n) (hne : i ≠ j)
  /-- **(AC2)**: invert relator `i`. -/
  | inv (i : Fin n)
  /-- **(AC3)**: conjugate relator `i` by `FreeGroup.of g` (if `pos = true`) or `(FreeGroup.of g)⁻¹`
  (if `pos = false`). -/
  | conj (i g : Fin n) (pos : Bool)
  deriving DecidableEq

namespace ACMove

/-- Explicit sum-type decomposition of `ACMove n` into `(AC1)`, `(AC2)`, and `(AC3)` moves. -/
def equivSum (n : ℕ) :
    ACMove n ≃ {p : Fin n × Fin n // p.1 ≠ p.2} ⊕ Fin n ⊕ (Fin n × Fin n × Bool) where
  toFun
    | .mul i j hne => Sum.inl ⟨(i, j), hne⟩
    | .inv i => Sum.inr (Sum.inl i)
    | .conj i g pos => Sum.inr (Sum.inr (i, g, pos))
  invFun
    | Sum.inl ⟨⟨i, j⟩, hne⟩ => .mul i j hne
    | Sum.inr (Sum.inl i) => .inv i
    | Sum.inr (Sum.inr ⟨i, g, pos⟩) => .conj i g pos
  left_inv m := by cases m <;> rfl
  right_inv x := by rcases x with ⟨⟨i, j⟩, hne⟩ | i | ⟨i, g, pos⟩ <;> rfl

/-- Finite type structure on elementary Andrews--Curtis moves of rank `n`. -/
instance instFintype (n : ℕ) : Fintype (ACMove n) :=
  Fintype.ofEquiv _ (equivSum n).symm

/-- There are exact $3 n^2$ elementary Andrews--Curtis moves on balanced presentations of rank `n`:
$n(n - 1)$ moves of type `(AC1)`, $n$ of type `(AC2)`, and $2 n^2$ of type `(AC3)`. -/
@[simp, grind =]
theorem card (n : ℕ) : Fintype.card (ACMove n) = 3 * n ^ 2 := by
  rw [Fintype.card_congr (equivSum n), Fintype.card_sum, Fintype.card_sum]
  have hcompl := Fintype.card_subtype_compl (fun p : Fin n × Fin n ↦ p.1 = p.2)
  have heq_diag : {p : Fin n × Fin n // p.1 = p.2} ≃ Fin n :=
    { toFun := fun p ↦ p.1.1
      invFun := fun i ↦ ⟨(i, i), rfl⟩
      left_inv := fun ⟨⟨i, j⟩, h⟩ ↦ Subtype.ext (Prod.ext rfl h)
      right_inv := fun _ ↦ rfl }
  rw [Fintype.card_congr heq_diag, Fintype.card_prod, Fintype.card_fin, ← sq] at hcompl
  rw [hcompl]
  simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
  have hle : n ≤ n ^ 2 := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · nlinarith
  have hmul : n * (n * 2) = 2 * n ^ 2 := by ring
  omega

/-- The conjugating letter `FreeGroup.of g` (for `pos = true`) or `(FreeGroup.of g)⁻¹`
(for `pos = false`) used by `ACMove.conj`. -/
def conjWord {n : ℕ} (g : Fin n) (pos : Bool) : FreeGroup (Fin n) :=
  if pos then FreeGroup.of g else (FreeGroup.of g)⁻¹

/-- Unfolding lemma for `Group.ACMove.conjWord`. -/
theorem conjWord_def {n : ℕ} (g : Fin n) (pos : Bool) :
    conjWord g pos = if pos then FreeGroup.of g else (FreeGroup.of g)⁻¹ := by rw [conjWord]

/-- For `pos = true`, `conjWord g true` is `FreeGroup.of g`. -/
@[simp, grind =]
theorem conjWord_true {n : ℕ} (g : Fin n) : conjWord g true = FreeGroup.of g := by
  simp [conjWord_def]

/-- For `pos = false`, `conjWord g false` is `(FreeGroup.of g)⁻¹`. -/
@[simp, grind =]
theorem conjWord_false {n : ℕ} (g : Fin n) : conjWord g false = (FreeGroup.of g)⁻¹ := by
  simp [conjWord_def]

/-- Negating `pos` inverts `conjWord g pos`. -/
@[simp, grind =]
theorem conjWord_not {n : ℕ} (g : Fin n) (pos : Bool) :
    conjWord g (!pos) = (conjWord g pos)⁻¹ := by
  cases pos <;> simp

/-- Apply a single elementary Andrews--Curtis move `m` to a balanced presentation `P`. -/
def apply {n : ℕ} (m : ACMove n) (P : BalancedPresentation n) : BalancedPresentation n :=
  match m with
  | .mul i j _ => BalancedPresentation.ofFn fun k ↦ if k = i then P i * P j else P k
  | .inv i => BalancedPresentation.ofFn fun k ↦ if k = i then (P i)⁻¹ else P k
  | .conj i g pos =>
    BalancedPresentation.ofFn fun k ↦
      if k = i then conjWord g pos * P i * (conjWord g pos)⁻¹ else P k

/-- Unfolding lemma for `Group.ACMove.apply`. -/
theorem apply_def {n : ℕ} (m : ACMove n) (P : BalancedPresentation n) :
    m.apply P = match m with
      | .mul i j _ => BalancedPresentation.ofFn fun k ↦ if k = i then P i * P j else P k
      | .inv i => BalancedPresentation.ofFn fun k ↦ if k = i then (P i)⁻¹ else P k
      | .conj i g pos =>
        BalancedPresentation.ofFn fun k ↦
          if k = i then conjWord g pos * P i * (conjWord g pos)⁻¹ else P k := by
  cases m <;> rfl

/-- Applying `mul i j hne` replaces relator `i` with `P i * P j`. -/
@[simp, grind =]
theorem apply_mul_self {n : ℕ} (i j : Fin n) (hne : i ≠ j) (P : BalancedPresentation n) :
    (mul i j hne).apply P i = P i * P j := by
  rw [apply_def]
  simp

/-- Applying `mul i j hne` leaves every relator `k ≠ i` unchanged. -/
@[simp, grind =]
theorem apply_mul_of_ne {n : ℕ} (i j k : Fin n) (hne : i ≠ j) (hki : k ≠ i)
    (P : BalancedPresentation n) :
    (mul i j hne).apply P k = P k := by
  rw [apply_def]
  simp [hki]

/-- Applying `inv i` replaces relator `i` with `(P i)⁻¹`. -/
@[simp, grind =]
theorem apply_inv_self {n : ℕ} (i : Fin n) (P : BalancedPresentation n) :
    (inv i).apply P i = (P i)⁻¹ := by
  rw [apply_def]
  simp

/-- Applying `inv i` leaves every relator `k ≠ i` unchanged. -/
@[simp, grind =]
theorem apply_inv_of_ne {n : ℕ} (i k : Fin n) (hki : k ≠ i) (P : BalancedPresentation n) :
    (inv i).apply P k = P k := by
  rw [apply_def]
  simp [hki]

/-- Applying `conj i g pos` conjugates relator `i` by `conjWord g pos`. -/
@[simp, grind =]
theorem apply_conj_self {n : ℕ} (i g : Fin n) (pos : Bool) (P : BalancedPresentation n) :
    (conj i g pos).apply P i = conjWord g pos * P i * (conjWord g pos)⁻¹ := by
  rw [apply_def]
  simp

/-- Applying `conj i g pos` leaves every relator `k ≠ i` unchanged. -/
@[simp, grind =]
theorem apply_conj_of_ne {n : ℕ} (i g k : Fin n) (pos : Bool) (hki : k ≠ i)
    (P : BalancedPresentation n) :
    (conj i g pos).apply P k = P k := by
  rw [apply_def]
  simp [hki]

/-- Apply a list of elementary Andrews--Curtis moves sequentially from left to right. -/
def applyList {n : ℕ} (ms : List (ACMove n)) (P : BalancedPresentation n) :
    BalancedPresentation n :=
  ms.foldl (fun Q m ↦ m.apply Q) P

/-- Unfolding lemma for `Group.ACMove.applyList`. -/
theorem applyList_def {n : ℕ} (ms : List (ACMove n)) (P : BalancedPresentation n) :
    applyList ms P = ms.foldl (fun Q m ↦ m.apply Q) P := by rw [applyList]

/-- Applying the empty move list leaves `P` unchanged. -/
@[simp, grind =]
theorem applyList_nil {n : ℕ} (P : BalancedPresentation n) :
    applyList [] P = P := by
  rw [applyList_def, List.foldl_nil]

/-- Applying `m :: ms` applies `m` first and then `ms`. -/
@[simp, grind =]
theorem applyList_cons {n : ℕ} (m : ACMove n) (ms : List (ACMove n))
    (P : BalancedPresentation n) :
    applyList (m :: ms) P = applyList ms (m.apply P) := by
  rw [applyList_def, List.foldl_cons, ← applyList_def]

/-- Applying `ms₁ ++ ms₂` applies `ms₁` followed by `ms₂`. -/
@[simp, grind =]
theorem applyList_append {n : ℕ} (ms₁ ms₂ : List (ACMove n)) (P : BalancedPresentation n) :
    applyList (ms₁ ++ ms₂) P = applyList ms₂ (applyList ms₁ P) := by
  rw [applyList_def, List.foldl_append, ← applyList_def, ← applyList_def]

/-- Every elementary Andrews--Curtis move preserves the normal closure of the relator set in
`FreeGroup (Fin n)`. -/
theorem normalClosure_apply {n : ℕ} (m : ACMove n) (P : BalancedPresentation n) :
    Subgroup.normalClosure (m.apply P).relatorSet = Subgroup.normalClosure P.relatorSet := by
  refine le_antisymm (Subgroup.normalClosure_le_normal ?_) (Subgroup.normalClosure_le_normal ?_)
  · rintro _ ⟨k, rfl⟩
    cases m with
    | mul i j hne =>
      by_cases hki : k = i
      · subst hki
        rw [apply_mul_self]
        exact (Subgroup.normalClosure P.relatorSet).mul_mem
          (Subgroup.subset_normalClosure (P.apply_mem_relatorSet k))
          (Subgroup.subset_normalClosure (P.apply_mem_relatorSet j))
      · rw [apply_mul_of_ne i j k hne hki]
        exact Subgroup.subset_normalClosure (P.apply_mem_relatorSet k)
    | inv i =>
      by_cases hki : k = i
      · subst hki
        rw [apply_inv_self]
        exact (Subgroup.normalClosure P.relatorSet).inv_mem
          (Subgroup.subset_normalClosure (P.apply_mem_relatorSet k))
      · rw [apply_inv_of_ne i k hki]
        exact Subgroup.subset_normalClosure (P.apply_mem_relatorSet k)
    | conj i g pos =>
      by_cases hki : k = i
      · subst hki
        rw [apply_conj_self]
        exact (Subgroup.normalClosure_normal (s := P.relatorSet)).conj_mem _
          (Subgroup.subset_normalClosure (P.apply_mem_relatorSet k)) _
      · rw [apply_conj_of_ne i g k pos hki]
        exact Subgroup.subset_normalClosure (P.apply_mem_relatorSet k)
  · rintro _ ⟨k, rfl⟩
    cases m with
    | mul i j hne =>
      by_cases hki : k = i
      · subst hki
        have hmem_i : ((mul k j hne).apply P) k ∈
            Subgroup.normalClosure ((mul k j hne).apply P).relatorSet :=
          Subgroup.subset_normalClosure (((mul k j hne).apply P).apply_mem_relatorSet k)
        have hmem_j : ((mul k j hne).apply P) j ∈
            Subgroup.normalClosure ((mul k j hne).apply P).relatorSet :=
          Subgroup.subset_normalClosure (((mul k j hne).apply P).apply_mem_relatorSet j)
        rw [apply_mul_self] at hmem_i
        rw [apply_mul_of_ne k j j hne hne.symm] at hmem_j
        simpa [mul_inv_cancel_right] using
          (Subgroup.normalClosure ((mul k j hne).apply P).relatorSet).mul_mem hmem_i
            ((Subgroup.normalClosure ((mul k j hne).apply P).relatorSet).inv_mem hmem_j)
      · have hmem_k : ((mul i j hne).apply P) k ∈
            Subgroup.normalClosure ((mul i j hne).apply P).relatorSet :=
          Subgroup.subset_normalClosure (((mul i j hne).apply P).apply_mem_relatorSet k)
        rwa [apply_mul_of_ne i j k hne hki] at hmem_k
    | inv i =>
      by_cases hki : k = i
      · subst hki
        have hmem_k : ((inv k).apply P) k ∈
            Subgroup.normalClosure ((inv k).apply P).relatorSet :=
          Subgroup.subset_normalClosure (((inv k).apply P).apply_mem_relatorSet k)
        rw [apply_inv_self] at hmem_k
        simpa using (Subgroup.normalClosure ((inv k).apply P).relatorSet).inv_mem hmem_k
      · have hmem_k : ((inv i).apply P) k ∈
            Subgroup.normalClosure ((inv i).apply P).relatorSet :=
          Subgroup.subset_normalClosure (((inv i).apply P).apply_mem_relatorSet k)
        rwa [apply_inv_of_ne i k hki] at hmem_k
    | conj i g pos =>
      by_cases hki : k = i
      · subst hki
        have hmem_k : ((conj k g pos).apply P) k ∈
            Subgroup.normalClosure ((conj k g pos).apply P).relatorSet :=
          Subgroup.subset_normalClosure (((conj k g pos).apply P).apply_mem_relatorSet k)
        rw [apply_conj_self] at hmem_k
        have hconj :=
          (Subgroup.normalClosure_normal (s := ((conj k g pos).apply P).relatorSet)).conj_mem _
            hmem_k (conjWord g pos)⁻¹
        simpa [mul_assoc] using hconj
      · have hmem_k : ((conj i g pos).apply P) k ∈
            Subgroup.normalClosure ((conj i g pos).apply P).relatorSet :=
          Subgroup.subset_normalClosure (((conj i g pos).apply P).apply_mem_relatorSet k)
        rwa [apply_conj_of_ne i g k pos hki] at hmem_k

/-- Explicit inverse move sequence for an elementary Andrews--Curtis move `m`. -/
def invMoves {n : ℕ} : ACMove n → List (ACMove n)
  | .mul i j hne => [.inv j, .mul i j hne, .inv j]
  | .inv i => [.inv i]
  | .conj i g pos => [.conj i g (!pos)]

/-- Applying `m.invMoves` after `m.apply P` recovers `P`. -/
@[simp, grind =]
theorem applyList_invMoves {n : ℕ} (m : ACMove n) (P : BalancedPresentation n) :
    applyList m.invMoves (m.apply P) = P := by
  rw [BalancedPresentation.ext_iff']
  intro k
  cases m with
  | mul i j hne =>
    simp only [invMoves, applyList_cons, applyList_nil]
    by_cases hki : k = i
    · subst hki
      rw [apply_inv_of_ne j k hne, apply_mul_self, apply_inv_of_ne j k hne,
        apply_inv_self, apply_mul_self, apply_mul_of_ne k j j hne hne.symm,
        mul_inv_cancel_right]
    · by_cases hkj : k = j
      · subst hkj
        rw [apply_inv_self, apply_mul_of_ne i k k hne hne.symm, apply_inv_self,
          inv_inv, apply_mul_of_ne i k k hne hne.symm]
      · simp [hki, hkj]
  | inv i =>
    simp only [invMoves, applyList_cons, applyList_nil]
    by_cases hki : k = i
    · subst hki
      simp
    · simp [hki]
  | conj i g pos =>
    simp only [invMoves, applyList_cons, applyList_nil]
    by_cases hki : k = i
    · subst hki
      simp [mul_assoc]
    · simp [hki]

end ACMove

/-! ### 3. Andrews--Curtis Equivalence and Triviality -/

namespace BalancedPresentation

/-- Single-step elementary Andrews--Curtis transition between balanced presentations of rank `n`. -/
def ACStep {n : ℕ} (P Q : BalancedPresentation n) : Prop :=
  ∃ m : ACMove n, m.apply P = Q

/-- Unfolding lemma for `Group.BalancedPresentation.ACStep`. -/
theorem acStep_def {n : ℕ} (P Q : BalancedPresentation n) :
    P.ACStep Q ↔ ∃ m : ACMove n, m.apply P = Q := Iff.rfl

/-- **Andrews--Curtis equivalence** of balanced presentations of rank `n`: the reflexive
transitive closure of single elementary Andrews--Curtis moves. -/
def ACEquiv {n : ℕ} (P Q : BalancedPresentation n) : Prop :=
  Relation.ReflTransGen ACStep P Q

/-- Unfolding lemma for `Group.BalancedPresentation.ACEquiv`. -/
theorem acEquiv_def {n : ℕ} (P Q : BalancedPresentation n) :
    P.ACEquiv Q ↔ Relation.ReflTransGen ACStep P Q := Iff.rfl

/-- Reflexivity of Andrews--Curtis equivalence. -/
@[simp]
theorem ACEquiv.refl {n : ℕ} (P : BalancedPresentation n) : P.ACEquiv P :=
  Relation.ReflTransGen.refl

/-- Transitivity of Andrews--Curtis equivalence. -/
theorem ACEquiv.trans {n : ℕ} {P Q R : BalancedPresentation n}
    (h₁ : P.ACEquiv Q) (h₂ : Q.ACEquiv R) : P.ACEquiv R :=
  Relation.ReflTransGen.trans h₁ h₂

/-- A single move `m` produces an Andrews--Curtis equivalent presentation. -/
theorem ACEquiv.of_apply {n : ℕ} {P : BalancedPresentation n} (m : ACMove n) :
    P.ACEquiv (m.apply P) :=
  Relation.ReflTransGen.single ⟨m, rfl⟩

/-- Applying any finite list of moves produces an Andrews--Curtis equivalent presentation. -/
theorem ACEquiv.of_applyList {n : ℕ} {P : BalancedPresentation n} (ms : List (ACMove n)) :
    P.ACEquiv (ACMove.applyList ms P) := by
  induction ms generalizing P with
  | nil => exact ACEquiv.refl P
  | cons m ms ih =>
    exact (ACEquiv.of_apply m).trans ih

/-- Two balanced presentations of rank `n` are Andrews--Curtis equivalent if and only if one is
obtained from the other by applying a finite list of elementary Andrews--Curtis moves. -/
theorem acequiv_iff_exists_applyList {n : ℕ} {P Q : BalancedPresentation n} :
    P.ACEquiv Q ↔ ∃ ms : List (ACMove n), ACMove.applyList ms P = Q := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · induction h with
    | refl => exact ⟨[], rfl⟩
    | tail _ hstep ih =>
      rcases ih with ⟨ms, rfl⟩
      rcases hstep with ⟨m, rfl⟩
      exact ⟨ms ++ [m], by simp⟩
  · rintro ⟨ms, rfl⟩
    exact ACEquiv.of_applyList ms

/-- Symmetry of Andrews--Curtis equivalence, witnessed by inverting each move via
`ACMove.invMoves`. -/
theorem ACEquiv.symm {n : ℕ} {P Q : BalancedPresentation n} (h : P.ACEquiv Q) :
    Q.ACEquiv P := by
  induction h with
  | refl => exact ACEquiv.refl P
  | @tail B C _ hstep ih =>
    rcases hstep with ⟨m, rfl⟩
    have hback : (m.apply B).ACEquiv B := by
      have hlist := ACEquiv.of_applyList (P := m.apply B) m.invMoves
      rwa [ACMove.applyList_invMoves] at hlist
    exact hback.trans ih

/-- Andrews--Curtis equivalence is an equivalence relation on `BalancedPresentation n`. -/
theorem acequiv_equivalence (n : ℕ) : Equivalence (@ACEquiv n) where
  refl := ACEquiv.refl
  symm h := h.symm
  trans h₁ h₂ := h₁.trans h₂

/-- Setoid structure on `BalancedPresentation n` given by Andrews--Curtis equivalence. -/
instance instSetoidACEquiv (n : ℕ) : Setoid (BalancedPresentation n) where
  r := ACEquiv
  iseqv := acequiv_equivalence n

/-- Andrews--Curtis equivalent balanced presentations have identical relator normal closures. -/
theorem ACEquiv.normalClosure_eq {n : ℕ} {P Q : BalancedPresentation n} (h : P.ACEquiv Q) :
    Subgroup.normalClosure P.relatorSet = Subgroup.normalClosure Q.relatorSet := by
  induction h with
  | refl => rfl
  | tail _ hstep ih =>
    rcases hstep with ⟨m, rfl⟩
    exact ih.trans (ACMove.normalClosure_apply m _).symm

/-- Canonical group isomorphism `P.Presented ≃* Q.Presented` induced by an Andrews--Curtis
equivalence `P.ACEquiv Q`, fixing all canonical generators `PresentedGroup.of i`. -/
noncomputable def ACEquiv.presentedMulEquiv {n : ℕ} {P Q : BalancedPresentation n}
    (h : P.ACEquiv Q) :
    P.Presented ≃* Q.Presented :=
  PresentedGroup.equivOfNormalClosureEq h.normalClosure_eq

/-- `h.presentedMulEquiv` preserves the quotient class of every word `w`. -/
@[simp, grind =]
theorem ACEquiv.presentedMulEquiv_mk {n : ℕ} {P Q : BalancedPresentation n} (h : P.ACEquiv Q)
    (w : FreeGroup (Fin n)) :
    h.presentedMulEquiv (PresentedGroup.mk P.relatorSet w) = PresentedGroup.mk Q.relatorSet w :=
  PresentedGroup.equivOfNormalClosureEq_mk h.normalClosure_eq w

/-- `h.presentedMulEquiv` fixes every canonical generator `PresentedGroup.of i`. -/
@[simp, grind =]
theorem ACEquiv.presentedMulEquiv_of {n : ℕ} {P Q : BalancedPresentation n} (h : P.ACEquiv Q)
    (i : Fin n) :
    h.presentedMulEquiv (PresentedGroup.of i) = PresentedGroup.of i :=
  h.presentedMulEquiv_mk (FreeGroup.of i)

/-- The inverse of `h.presentedMulEquiv` preserves the quotient class of every word `w`. -/
@[simp, grind =]
theorem ACEquiv.presentedMulEquiv_symm_mk {n : ℕ} {P Q : BalancedPresentation n} (h : P.ACEquiv Q)
    (w : FreeGroup (Fin n)) :
    h.presentedMulEquiv.symm (PresentedGroup.mk Q.relatorSet w) =
      PresentedGroup.mk P.relatorSet w :=
  PresentedGroup.equivOfNormalClosureEq_symm_mk h.normalClosure_eq w

/-- The inverse of `h.presentedMulEquiv` fixes every canonical generator `PresentedGroup.of i`. -/
@[simp, grind =]
theorem ACEquiv.presentedMulEquiv_symm_of {n : ℕ} {P Q : BalancedPresentation n} (h : P.ACEquiv Q)
    (i : Fin n) :
    h.presentedMulEquiv.symm (PresentedGroup.of i) = PresentedGroup.of i :=
  h.presentedMulEquiv_symm_mk (FreeGroup.of i)

/-- Andrews--Curtis equivalence preserves triviality (`Subsingleton`) of the presented group. -/
theorem ACEquiv.subsingleton_presented_iff {n : ℕ} {P Q : BalancedPresentation n}
    (h : P.ACEquiv Q) :
    Subsingleton P.Presented ↔ Subsingleton Q.Presented :=
  h.presentedMulEquiv.toEquiv.subsingleton_congr

private theorem ACEquiv.of_ext {n : ℕ} {P Q R : BalancedPresentation n}
    (hPQ : P.ACEquiv Q) (hQR : ∀ k : Fin n, Q k = R k) : P.ACEquiv R := by
  have heq : Q = R := BalancedPresentation.ext (funext hQR)
  rwa [← heq]

/-- Conjugating a single relator `P i` by an arbitrary word `w : FreeGroup (Fin n)` yields an
Andrews--Curtis equivalent presentation. -/
theorem ACEquiv.conj_word {n : ℕ} (P : BalancedPresentation n) (i : Fin n)
    (w : FreeGroup (Fin n)) :
    P.ACEquiv (ofFn fun k ↦ if k = i then w * P i * w⁻¹ else P k) := by
  induction w using FreeGroup.induction_on generalizing P with
  | one =>
    refine ACEquiv.of_ext (ACEquiv.refl P) fun k ↦ ?_
    by_cases hki : k = i <;> simp [hki]
  | of g =>
    refine ACEquiv.of_ext (ACEquiv.of_apply (ACMove.conj i g true)) fun k ↦ ?_
    by_cases hki : k = i <;> simp [hki]
  | inv_of g =>
    refine ACEquiv.of_ext (ACEquiv.of_apply (ACMove.conj i g false)) fun k ↦ ?_
    by_cases hki : k = i <;> simp [hki]
  | mul u v ihu ihv =>
    let Q := ofFn fun k ↦ if k = i then v * P i * v⁻¹ else P k
    have h1 : P.ACEquiv Q := ihv P
    have h2 : Q.ACEquiv (ofFn fun k ↦ if k = i then u * Q i * u⁻¹ else Q k) := ihu Q
    refine ACEquiv.of_ext (h1.trans h2) fun k ↦ ?_
    by_cases hki : k = i
    · subst hki
      simp [Q, mul_assoc]
    · simp [Q, hki]

private theorem ACEquiv.mul_right_conj {n : ℕ} (P : BalancedPresentation n) {i j : Fin n}
    (hne : i ≠ j) (w : FreeGroup (Fin n)) :
    P.ACEquiv (ofFn fun k ↦ if k = i then P i * (w * P j * w⁻¹) else P k) := by
  let Q₁ := ofFn fun k ↦ if k = j then w * P j * w⁻¹ else P k
  have h1 : P.ACEquiv Q₁ := ACEquiv.conj_word P j w
  let Q₂ := (ACMove.mul i j hne).apply Q₁
  have h2 : Q₁.ACEquiv Q₂ := ACEquiv.of_apply _
  have h3 : Q₂.ACEquiv (ofFn fun k ↦ if k = j then w⁻¹ * Q₂ j * (w⁻¹)⁻¹ else Q₂ k) :=
    ACEquiv.conj_word Q₂ j w⁻¹
  refine ACEquiv.of_ext ((h1.trans h2).trans h3) fun k ↦ ?_
  by_cases hki : k = i
  · subst hki
    simp [Q₁, Q₂, hne]
  · by_cases hkj : k = j
    · subst hkj
      simp [Q₁, Q₂, hne.symm, mul_assoc]
    · simp [Q₁, Q₂, hki, hkj]

private theorem ACEquiv.mul_left_conj {n : ℕ} (P : BalancedPresentation n) {i j : Fin n}
    (hne : i ≠ j) (w : FreeGroup (Fin n)) :
    P.ACEquiv (ofFn fun k ↦ if k = i then (w * P j * w⁻¹) * P i else P k) := by
  let Q₁ := (ACMove.inv i).apply P
  have h1 : P.ACEquiv Q₁ := ACEquiv.of_apply _
  let Q₂ := (ACMove.inv j).apply Q₁
  have h2 : Q₁.ACEquiv Q₂ := ACEquiv.of_apply _
  let Q₃ := ofFn fun k ↦ if k = i then Q₂ i * (w * Q₂ j * w⁻¹) else Q₂ k
  have h3 : Q₂.ACEquiv Q₃ := ACEquiv.mul_right_conj Q₂ hne w
  let Q₄ := (ACMove.inv j).apply Q₃
  have h4 : Q₃.ACEquiv Q₄ := ACEquiv.of_apply _
  let Q₅ := (ACMove.inv i).apply Q₄
  have h5 : Q₄.ACEquiv Q₅ := ACEquiv.of_apply _
  refine ACEquiv.of_ext ((((h1.trans h2).trans h3).trans h4).trans h5) fun k ↦ ?_
  by_cases hki : k = i
  · subst hki
    simp [Q₁, Q₂, Q₃, Q₄, Q₅, hne, hne.symm, mul_inv_rev, mul_assoc]
  · by_cases hkj : k = j
    · subst hkj
      simp [Q₁, Q₂, Q₃, Q₄, Q₅, hne, hne.symm]
    · simp [Q₁, Q₂, Q₃, Q₄, Q₅, hki, hkj]

/-- Multiplying relator `P i` on the left by any word `u` in the normal closure of the remaining
relators `{P j | j ≠ i}` yields an Andrews--Curtis equivalent presentation. -/
theorem ACEquiv.mul_normalClosure_other_left {n : ℕ} (P : BalancedPresentation n) (i : Fin n)
    {u : FreeGroup (Fin n)} (hu : u ∈ Subgroup.normalClosure (P '' {j | j ≠ i})) :
    P.ACEquiv (ofFn fun k ↦ if k = i then u * P i else P k) := by
  let H : Subgroup (FreeGroup (Fin n)) :=
    { carrier := {x | ∀ P' : BalancedPresentation n, (∀ j ≠ i, P' j = P j) →
        P'.ACEquiv (ofFn fun k ↦ if k = i then x * P' i else P' k)}
      one_mem' := fun P' _ ↦
        ACEquiv.of_ext (ACEquiv.refl P') fun k ↦ by by_cases hki : k = i <;> simp [hki]
      mul_mem' := fun {x y} hx hy P' hP' ↦ by
        let Q := ofFn fun k ↦ if k = i then y * P' i else P' k
        have hQ : ∀ j ≠ i, Q j = P j := fun j hj ↦ by simp [Q, hj, hP' j hj]
        have h1 : P'.ACEquiv Q := hy P' hP'
        have h2 : Q.ACEquiv (ofFn fun k ↦ if k = i then x * Q i else Q k) := hx Q hQ
        refine ACEquiv.of_ext (h1.trans h2) fun k ↦ ?_
        by_cases hki : k = i
        · subst hki
          simp [Q, mul_assoc]
        · simp [Q, hki]
      inv_mem' := fun {x} hx P' hP' ↦ by
        let Q := ofFn fun k ↦ if k = i then x⁻¹ * P' i else P' k
        have hQ : ∀ j ≠ i, Q j = P j := fun j hj ↦ by simp [Q, hj, hP' j hj]
        have h1 : Q.ACEquiv (ofFn fun k ↦ if k = i then x * Q i else Q k) := hx Q hQ
        have h2 : Q.ACEquiv P' := ACEquiv.of_ext h1 fun k ↦ by
          by_cases hki : k = i
          · subst hki
            simp [Q, mul_inv_cancel_left]
          · simp [Q, hki]
        exact h2.symm }
  have hH_normal : H.Normal := by
    refine ⟨fun x hx w P' hP' ↦ ?_⟩
    let Q₁ := ofFn fun k ↦ if k = i then w⁻¹ * P' i * (w⁻¹)⁻¹ else P' k
    have h1 : P'.ACEquiv Q₁ := ACEquiv.conj_word P' i w⁻¹
    have hQ₁ : ∀ j ≠ i, Q₁ j = P j := fun j hj ↦ by simp [Q₁, hj, hP' j hj]
    let Q₂ := ofFn fun k ↦ if k = i then x * Q₁ i else Q₁ k
    have h2 : Q₁.ACEquiv Q₂ := hx Q₁ hQ₁
    have h3 : Q₂.ACEquiv (ofFn fun k ↦ if k = i then w * Q₂ i * w⁻¹ else Q₂ k) :=
      ACEquiv.conj_word Q₂ i w
    refine ACEquiv.of_ext ((h1.trans h2).trans h3) fun k ↦ ?_
    by_cases hki : k = i
    · subst hki
      simp [Q₁, Q₂, mul_assoc]
    · simp [Q₁, Q₂, hki]
  have hle : Subgroup.normalClosure (P '' {j | j ≠ i}) ≤ H := by
    refine Subgroup.normalClosure_le_normal ?_
    rintro _ ⟨j, hj, rfl⟩ P' hP'
    have hji : i ≠ j := hj.symm
    have hstep := ACEquiv.mul_left_conj P' hji 1
    refine ACEquiv.of_ext hstep fun k ↦ ?_
    by_cases hki : k = i
    · subst hki
      simp [hP' j hj]
    · simp [hki]
  exact hle hu P (fun _ _ ↦ rfl)

/-- Multiplying relator `P i` on the right by any word `u` in the normal closure of the remaining
relators `{P j | j ≠ i}` yields an Andrews--Curtis equivalent presentation. -/
theorem ACEquiv.mul_normalClosure_other {n : ℕ} (P : BalancedPresentation n) (i : Fin n)
    {u : FreeGroup (Fin n)} (hu : u ∈ Subgroup.normalClosure (P '' {j | j ≠ i})) :
    P.ACEquiv (ofFn fun k ↦ if k = i then P i * u else P k) := by
  let Q₁ := (ACMove.inv i).apply P
  have h1 : P.ACEquiv Q₁ := ACEquiv.of_apply _
  have hQ₁_set : Q₁ '' {j | j ≠ i} = P '' {j | j ≠ i} := by
    ext w
    simp only [Set.mem_image, Set.mem_ofPred_eq]
    refine ⟨?_, ?_⟩
    · rintro ⟨j, hj, rfl⟩
      exact ⟨j, hj, (ACMove.apply_inv_of_ne i j hj P).symm⟩
    · rintro ⟨j, hj, rfl⟩
      exact ⟨j, hj, ACMove.apply_inv_of_ne i j hj P⟩
  have hu_inv : u⁻¹ ∈ Subgroup.normalClosure (Q₁ '' {j | j ≠ i}) := by
    rw [hQ₁_set]
    exact (Subgroup.normalClosure _).inv_mem hu
  let Q₂ := ofFn fun k ↦ if k = i then u⁻¹ * Q₁ i else Q₁ k
  have h2 : Q₁.ACEquiv Q₂ := ACEquiv.mul_normalClosure_other_left Q₁ i hu_inv
  let Q₃ := (ACMove.inv i).apply Q₂
  have h3 : Q₂.ACEquiv Q₃ := ACEquiv.of_apply _
  refine ACEquiv.of_ext ((h1.trans h2).trans h3) fun k ↦ ?_
  by_cases hki : k = i
  · subst hki
    simp [Q₁, Q₂, Q₃, mul_inv_rev]
  · simp [Q₁, Q₂, Q₃, hki]

/-- Signed transposition of two distinct relators `(P i, P j) ↦ ((P j)⁻¹, P i)` preserves
Andrews--Curtis equivalence. -/
theorem ACEquiv.swap_inv {n : ℕ} (P : BalancedPresentation n) {i j : Fin n} (hne : i ≠ j) :
    P.ACEquiv (ofFn fun k ↦ if k = i then (P j)⁻¹ else if k = j then P i else P k) := by
  let ms : List (ACMove n) :=
    [.mul j i hne.symm, .inv j, .mul i j hne, .inv i, .mul j i hne.symm, .inv i, .inv j]
  refine ACEquiv.of_ext (ACEquiv.of_applyList ms) fun k ↦ ?_
  simp only [ms, ACMove.applyList_cons, ACMove.applyList_nil]
  by_cases hki : k = i
  · subst hki
    simp [hne, mul_inv_rev]
  · by_cases hkj : k = j
    · subst hkj
      simp [hne, hne.symm, mul_inv_rev, mul_assoc]
    · simp [hki, hkj]

/-- Transposing any two distinct relators `P i` and `P j` preserves Andrews--Curtis
equivalence. -/
theorem ACEquiv.swap {n : ℕ} (P : BalancedPresentation n) {i j : Fin n} (hne : i ≠ j) :
    P.ACEquiv (ofFn fun k ↦ if k = i then P j else if k = j then P i else P k) := by
  let Q := ofFn fun k ↦ if k = i then (P j)⁻¹ else if k = j then P i else P k
  have h1 : P.ACEquiv Q := ACEquiv.swap_inv P hne
  have h2 : Q.ACEquiv ((ACMove.inv i).apply Q) := ACEquiv.of_apply _
  refine ACEquiv.of_ext (h1.trans h2) fun k ↦ ?_
  by_cases hki : k = i
  · subst hki
    simp [Q]
  · by_cases hkj : k = j
    · subst hkj
      simp [Q, hki]
    · simp [Q, hki, hkj]

/-- A balanced presentation `P` of rank `n` is **Andrews--Curtis trivial** if it is
Andrews--Curtis equivalent to `trivial n`. -/
def IsACTrivial {n : ℕ} (P : BalancedPresentation n) : Prop :=
  P.ACEquiv (trivial n)

/-- Unfolding lemma for `Group.BalancedPresentation.IsACTrivial`. -/
theorem isACTrivial_def {n : ℕ} (P : BalancedPresentation n) :
    P.IsACTrivial ↔ P.ACEquiv (trivial n) := Iff.rfl

/-- Characterization of `Group.BalancedPresentation.IsACTrivial`. -/
@[simp, grind =]
theorem isACTrivial_iff {n : ℕ} (P : BalancedPresentation n) :
    P.IsACTrivial ↔ P.ACEquiv (trivial n) := Iff.rfl

/-- `trivial n` is Andrews--Curtis trivial. -/
theorem isACTrivial_trivial (n : ℕ) : (trivial n).IsACTrivial :=
  ACEquiv.refl _

/-- Andrews--Curtis equivalence preserves `IsACTrivial`. -/
theorem ACEquiv.isACTrivial_iff {n : ℕ} {P Q : BalancedPresentation n} (h : P.ACEquiv Q) :
    P.IsACTrivial ↔ Q.IsACTrivial :=
  ⟨fun hP ↦ h.symm.trans hP, fun hQ ↦ h.trans hQ⟩

/-- Any Andrews--Curtis trivial balanced presentation presents a subsingleton (trivial) group. -/
theorem IsACTrivial.subsingleton_presented {n : ℕ} {P : BalancedPresentation n}
    (h : P.IsACTrivial) :
    Subsingleton P.Presented :=
  h.subsingleton_presented_iff.mpr (subsingleton_presented_trivial n)

/-! ### 4. Stabilization `(AC4)`/`(AC5)` and Stable Andrews--Curtis Equivalence -/

private lemma freeGroup_isReduced_map {α β : Type*} {f : α → β} (hf : Function.Injective f) :
    ∀ {L : List (α × Bool)}, FreeGroup.IsReduced L →
      FreeGroup.IsReduced (L.map (Prod.map f id))
  | [], _ => FreeGroup.IsReduced.nil
  | [_], _ => FreeGroup.IsReduced.singleton
  | (a₁, b₁) :: (a₂, b₂) :: t, hred => by
    rw [FreeGroup.isReduced_cons_cons] at hred
    change FreeGroup.IsReduced ((f a₁, b₁) :: (f a₂, b₂) :: t.map (Prod.map f id))
    rw [FreeGroup.isReduced_cons_cons]
    refine ⟨fun hfa ↦ hred.1 (hf hfa), ?_⟩
    exact freeGroup_isReduced_map hf hred.2

private lemma freeGroup_wordLength_map_injective {α β : Type*} {f : α → β}
    (hf : Function.Injective f) (w : FreeGroup α) :
    FreeGroup.wordLength (FreeGroup.map f w) = FreeGroup.wordLength w := by
  classical
  rw [FreeGroup.wordLength_def, FreeGroup.wordLength_def]
  have hmk : FreeGroup.map f w = FreeGroup.mk (w.toWord.map (Prod.map f id)) := by
    have hw : FreeGroup.mk w.toWord = w := FreeGroup.mk_toWord
    conv_lhs => rw [← hw]
    rfl
  rw [hmk, FreeGroup.toWord_mk,
    FreeGroup.isReduced_iff_reduce_eq.mp (freeGroup_isReduced_map hf FreeGroup.isReduced_toWord),
    List.length_map]

/-- **Stabilization** `(AC4)` of a balanced presentation `P` of rank `n` to rank `n + 1`,
adjoining a new generator `x_n` together with the relator `x_n`. -/
def stabilize {n : ℕ} (P : BalancedPresentation n) : BalancedPresentation (n + 1) :=
  ofFn (Fin.lastCases (FreeGroup.of (Fin.last n)) (fun i ↦ FreeGroup.map Fin.castSucc (P i)))

/-- Unfolding lemma for `Group.BalancedPresentation.stabilize`. -/
theorem stabilize_def {n : ℕ} (P : BalancedPresentation n) :
    P.stabilize =
      ofFn (Fin.lastCases (FreeGroup.of (Fin.last n))
        (fun i ↦ FreeGroup.map Fin.castSucc (P i))) := by
  rw [stabilize]

/-- On embedded indices `Fin.castSucc i`, `P.stabilize` embeds `P i` via `Fin.castSucc`. -/
@[simp, grind =]
theorem stabilize_castSucc {n : ℕ} (P : BalancedPresentation n) (i : Fin n) :
    P.stabilize (Fin.castSucc i) = FreeGroup.map Fin.castSucc (P i) := by
  rw [stabilize_def, ofFn_apply, Fin.lastCases_castSucc]

/-- On the last index `Fin.last n`, `P.stabilize` has relator `FreeGroup.of (Fin.last n)`. -/
@[simp, grind =]
theorem stabilize_last {n : ℕ} (P : BalancedPresentation n) :
    P.stabilize (Fin.last n) = FreeGroup.of (Fin.last n) := by
  rw [stabilize_def, ofFn_apply, Fin.lastCases_last]

/-- Stabilizing `trivial n` produces `trivial (n + 1)`. -/
@[simp, grind =]
theorem stabilize_trivial (n : ℕ) : (trivial n).stabilize = trivial (n + 1) := by
  ext j
  refine Fin.lastCases ?_ ?_ j
  · simp
  · intro i
    simp

/-- Stabilization increases total relator word length by `1`. -/
@[simp, grind =]
theorem length_stabilize {n : ℕ} (P : BalancedPresentation n) :
    P.stabilize.length = P.length + 1 := by
  rw [length_def, length_def, Fin.sum_univ_castSucc]
  simp only [stabilize_castSucc, stabilize_last, FreeGroup.wordLength_of]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  exact freeGroup_wordLength_map_injective (Fin.castSucc_injective n) (P i)

/-- Stabilization preserves the presented group up to canonical isomorphism
`P.stabilize.Presented ≃* P.Presented`, sending `Fin.castSucc i ↦ PresentedGroup.of i` and
`Fin.last n ↦ 1`. -/
def stabilizePresentedMulEquiv {n : ℕ} (P : BalancedPresentation n) :
    P.stabilize.Presented ≃* P.Presented := by
  let f : Fin (n + 1) → P.Presented := Fin.lastCases 1 PresentedGroup.of
  have hf : ∀ r ∈ P.stabilize.relatorSet, FreeGroup.lift f r = 1 := by
    rintro _ ⟨j, rfl⟩
    refine Fin.lastCases ?_ ?_ j
    · simp [f]
    · intro i
      have hhom : (FreeGroup.lift f).comp (FreeGroup.map Fin.castSucc) =
          FreeGroup.lift (PresentedGroup.of : Fin n → P.Presented) :=
        FreeGroup.ext_hom _ _ fun k ↦ by simp [f]
      rw [stabilize_castSucc, ← MonoidHom.comp_apply, hhom, PresentedGroup.lift_of_eq_mk]
      exact PresentedGroup.one_of_mem (apply_mem_relatorSet P i)
  let g : Fin n → P.stabilize.Presented := fun i ↦ PresentedGroup.of (Fin.castSucc i)
  have hg : ∀ r ∈ P.relatorSet, FreeGroup.lift g r = 1 := by
    rintro _ ⟨i, rfl⟩
    have hhom : FreeGroup.lift g =
        (PresentedGroup.mk P.stabilize.relatorSet).comp (FreeGroup.map Fin.castSucc) :=
      FreeGroup.ext_hom _ _ fun k ↦ by simp [g, PresentedGroup.of]
    rw [DFunLike.congr_fun hhom (P i), MonoidHom.comp_apply, ← stabilize_castSucc]
    exact PresentedGroup.one_of_mem (apply_mem_relatorSet P.stabilize (Fin.castSucc i))
  refine MonoidHom.toMulEquiv (PresentedGroup.toGroup hf) (PresentedGroup.toGroup hg)
    (PresentedGroup.ext fun j ↦ ?_) (PresentedGroup.ext fun i ↦ ?_)
  · refine Fin.lastCases ?_ ?_ j
    · change PresentedGroup.toGroup hg
        (PresentedGroup.toGroup hf (PresentedGroup.of (Fin.last n))) =
        PresentedGroup.of (Fin.last n)
      rw [PresentedGroup.toGroup.of]
      have hlast : f (Fin.last n) = 1 := Fin.lastCases_last
      rw [hlast, map_one]
      have hone : (PresentedGroup.of (rels := P.stabilize.relatorSet) (Fin.last n)) = 1 := by
        rw [PresentedGroup.of, ← stabilize_last]
        exact PresentedGroup.one_of_mem (apply_mem_relatorSet P.stabilize (Fin.last n))
      exact hone.symm
    · intro i
      change PresentedGroup.toGroup hg
        (PresentedGroup.toGroup hf (PresentedGroup.of (Fin.castSucc i))) =
        PresentedGroup.of (Fin.castSucc i)
      rw [PresentedGroup.toGroup.of]
      have hcast : f (Fin.castSucc i) = PresentedGroup.of i := Fin.lastCases_castSucc i
      rw [hcast, PresentedGroup.toGroup.of]
  · change PresentedGroup.toGroup hf (PresentedGroup.toGroup hg (PresentedGroup.of i)) =
      PresentedGroup.of i
    rw [PresentedGroup.toGroup.of]
    change PresentedGroup.toGroup hf (PresentedGroup.of (Fin.castSucc i)) = PresentedGroup.of i
    rw [PresentedGroup.toGroup.of]
    exact Fin.lastCases_castSucc i

/-- `P.stabilizePresentedMulEquiv` maps `PresentedGroup.of (Fin.castSucc i)` to
`PresentedGroup.of i`. -/
@[simp, grind =]
theorem stabilizePresentedMulEquiv_of_castSucc {n : ℕ} (P : BalancedPresentation n) (i : Fin n) :
    P.stabilizePresentedMulEquiv (PresentedGroup.of (Fin.castSucc i)) = PresentedGroup.of i := by
  rw [stabilizePresentedMulEquiv, MonoidHom.toMulEquiv_apply, PresentedGroup.toGroup.of]
  exact Fin.lastCases_castSucc i

/-- `P.stabilizePresentedMulEquiv` maps the stabilized generator `PresentedGroup.of (Fin.last n)`
to `1`. -/
@[simp, grind =]
theorem stabilizePresentedMulEquiv_of_last {n : ℕ} (P : BalancedPresentation n) :
    P.stabilizePresentedMulEquiv (PresentedGroup.of (Fin.last n)) = 1 := by
  rw [stabilizePresentedMulEquiv, MonoidHom.toMulEquiv_apply, PresentedGroup.toGroup.of]
  exact Fin.lastCases_last

/-- The inverse of `P.stabilizePresentedMulEquiv` maps `PresentedGroup.of i` to
`PresentedGroup.of (Fin.castSucc i)`. -/
@[simp, grind =]
theorem stabilizePresentedMulEquiv_symm_of {n : ℕ} (P : BalancedPresentation n) (i : Fin n) :
    P.stabilizePresentedMulEquiv.symm (PresentedGroup.of i) =
      PresentedGroup.of (Fin.castSucc i) := by
  rw [stabilizePresentedMulEquiv, MonoidHom.toMulEquiv_symm_apply, PresentedGroup.toGroup.of]

/-- **Stable Andrews--Curtis equivalence** across arbitrary ranks: the equivalence relation
generated by same-rank Andrews--Curtis moves (`(AC1)`--`(AC3)`) and stabilization
`P ↦ P.stabilize` (`(AC4)`/`(AC5)`). -/
inductive StableACEquiv : ∀ {m n : ℕ}, BalancedPresentation m → BalancedPresentation n → Prop
  /-- Same-rank Andrews--Curtis equivalence implies stable Andrews--Curtis equivalence. -/
  | of_acEquiv {n : ℕ} {P Q : BalancedPresentation n} (h : P.ACEquiv Q) :
      StableACEquiv P Q
  /-- Elementary stabilization `(AC4)` from rank `n` to rank `n + 1`. -/
  | stabilize_right {n : ℕ} (P : BalancedPresentation n) :
      StableACEquiv P P.stabilize
  /-- Symmetry (incorporating destabilization `(AC5)`). -/
  | symm {m n : ℕ} {P : BalancedPresentation m} {Q : BalancedPresentation n}
      (h : StableACEquiv P Q) : StableACEquiv Q P
  /-- Transitivity across ranks. -/
  | trans {k m n : ℕ} {P : BalancedPresentation k} {Q : BalancedPresentation m}
      {R : BalancedPresentation n} (h₁ : StableACEquiv P Q) (h₂ : StableACEquiv Q R) :
      StableACEquiv P R

/-- Reflexivity of stable Andrews--Curtis equivalence. -/
@[simp]
theorem StableACEquiv.refl {n : ℕ} (P : BalancedPresentation n) : P.StableACEquiv P :=
  .of_acEquiv (.refl P)

/-- Destabilization `(AC5)`: `P.stabilize` is stably Andrews--Curtis equivalent to `P`. -/
theorem StableACEquiv.stabilize_left {n : ℕ} (P : BalancedPresentation n) :
    P.stabilize.StableACEquiv P :=
  .symm (.stabilize_right P)

/-- `trivial m` is stably Andrews--Curtis equivalent to `trivial (m + k)` for every `k : ℕ`. -/
theorem StableACEquiv.trivial_nat_add (m k : ℕ) :
    (trivial m).StableACEquiv (trivial (m + k)) := by
  induction k with
  | zero => exact StableACEquiv.refl _
  | succ k ih =>
    refine ih.trans ?_
    rw [← Nat.add_assoc, ← stabilize_trivial]
    exact .stabilize_right _

/-- Any two trivial balanced presentations `trivial m` and `trivial n` are stably Andrews--Curtis
equivalent. -/
theorem StableACEquiv.trivial (m n : ℕ) : (trivial m).StableACEquiv (trivial n) := by
  rcases le_total m n with hmn | hnm
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
    exact StableACEquiv.trivial_nat_add m k
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hnm
    exact (StableACEquiv.trivial_nat_add n k).symm

/-- Stably Andrews--Curtis equivalent balanced presentations have isomorphic presented groups. -/
theorem StableACEquiv.nonempty_presentedMulEquiv {m n : ℕ} {P : BalancedPresentation m}
    {Q : BalancedPresentation n} (h : P.StableACEquiv Q) :
    Nonempty (P.Presented ≃* Q.Presented) := by
  induction h with
  | of_acEquiv h => exact ⟨h.presentedMulEquiv⟩
  | stabilize_right P => exact ⟨P.stabilizePresentedMulEquiv.symm⟩
  | symm _ ih =>
    rcases ih with ⟨e⟩
    exact ⟨e.symm⟩
  | trans _ _ ih₁ ih₂ =>
    rcases ih₁ with ⟨e₁⟩
    rcases ih₂ with ⟨e₂⟩
    exact ⟨e₁.trans e₂⟩

/-- Stable Andrews--Curtis equivalence preserves triviality (`Subsingleton`) of the presented
group. -/
theorem StableACEquiv.subsingleton_presented_iff {m n : ℕ} {P : BalancedPresentation m}
    {Q : BalancedPresentation n} (h : P.StableACEquiv Q) :
    Subsingleton P.Presented ↔ Subsingleton Q.Presented := by
  rcases h.nonempty_presentedMulEquiv with ⟨e⟩
  exact e.toEquiv.subsingleton_congr

/-- A balanced presentation `P` of rank `n` is **stably Andrews--Curtis trivial** if it is
stably Andrews--Curtis equivalent to `trivial n` (equivalently, to `trivial m` for some `m`). -/
def IsStablyACTrivial {n : ℕ} (P : BalancedPresentation n) : Prop :=
  P.StableACEquiv (trivial n)

/-- Unfolding lemma for `Group.BalancedPresentation.IsStablyACTrivial`. -/
theorem isStablyACTrivial_def {n : ℕ} (P : BalancedPresentation n) :
    P.IsStablyACTrivial ↔ P.StableACEquiv (trivial n) := Iff.rfl

/-- Characterization of `Group.BalancedPresentation.IsStablyACTrivial`. -/
@[simp, grind =]
theorem isStablyACTrivial_iff {n : ℕ} (P : BalancedPresentation n) :
    P.IsStablyACTrivial ↔ P.StableACEquiv (trivial n) := Iff.rfl

/-- `trivial n` is stably Andrews--Curtis trivial. -/
theorem isStablyACTrivial_trivial (n : ℕ) : (trivial n).IsStablyACTrivial :=
  StableACEquiv.refl _

/-- `P` is stably Andrews--Curtis trivial if and only if it is stably Andrews--Curtis equivalent
to `trivial m` for some rank `m`. -/
theorem isStablyACTrivial_iff_exists_trivial {n : ℕ} (P : BalancedPresentation n) :
    P.IsStablyACTrivial ↔ ∃ m : ℕ, P.StableACEquiv (trivial m) :=
  ⟨fun h ↦ ⟨n, h⟩, fun ⟨m, hm⟩ ↦ hm.trans (StableACEquiv.trivial m n)⟩

/-- Every Andrews--Curtis trivial presentation is stably Andrews--Curtis trivial. -/
theorem IsACTrivial.isStablyACTrivial {n : ℕ} {P : BalancedPresentation n} (h : P.IsACTrivial) :
    P.IsStablyACTrivial :=
  .of_acEquiv h

/-- Every stably Andrews--Curtis trivial presentation presents a subsingleton (trivial) group. -/
theorem IsStablyACTrivial.subsingleton_presented {n : ℕ} {P : BalancedPresentation n}
    (h : P.IsStablyACTrivial) : Subsingleton P.Presented :=
  h.subsingleton_presented_iff.mpr (subsingleton_presented_trivial n)

/-- Stable Andrews--Curtis equivalence preserves `IsStablyACTrivial`. -/
theorem StableACEquiv.isStablyACTrivial_iff {m n : ℕ} {P : BalancedPresentation m}
    {Q : BalancedPresentation n} (h : P.StableACEquiv Q) :
    P.IsStablyACTrivial ↔ Q.IsStablyACTrivial :=
  ⟨fun hP ↦ h.symm.trans (hP.trans (StableACEquiv.trivial m n)),
    fun hQ ↦ h.trans (hQ.trans (StableACEquiv.trivial n m))⟩

/-! ### 5. Unconditional Low-Rank Theorems, Obstruction Witness, and Open Conjectures -/

/-- **Rank-0 Andrews--Curtis Theorem**: every balanced presentation of rank `0` is
Andrews--Curtis trivial. -/
theorem isACTrivial_of_subsingleton_zero (P : BalancedPresentation 0) : P.IsACTrivial := by
  rw [isACTrivial_iff, Subsingleton.elim P (trivial 0)]
  exact ACEquiv.refl _

/-- **Rank-1 Andrews--Curtis Theorem**: every balanced presentation `P` of rank `1` whose
presented group is trivial (`Subsingleton P.Presented`) is Andrews--Curtis trivial (obtainable from
`trivial 1` in at most one inversion move). -/
theorem isACTrivial_of_subsingleton_one (P : BalancedPresentation 1)
    (h : Subsingleton P.Presented) :
    P.IsACTrivial := by
  let e : FreeGroup (Fin 1) ≃* Multiplicative ℤ := FreeGroup.mulEquivIntOfUnique
  have he0 : e (FreeGroup.of (0 : Fin 1)) = Multiplicative.ofAdd 1 := by
    have h0 : (0 : Fin 1) = default := Subsingleton.elim _ _
    rw [h0]
    simp [e, FreeGroup.mulEquivIntOfUnique, FreeGroup.equivIntOfUnique]
  let k : ℤ := Multiplicative.toAdd (e (P 0))
  have hP0 : P 0 = FreeGroup.of (0 : Fin 1) ^ k := by
    apply e.injective
    rw [map_zpow, he0]
    change e (P 0) = Multiplicative.ofAdd (k • (1 : ℤ))
    rw [zsmul_eq_mul, mul_one]
    exact (ofAdd_toAdd (e (P 0))).symm
  have hmem : FreeGroup.of (0 : Fin 1) ∈ Subgroup.normalClosure P.relatorSet := by
    rw [← PresentedGroup.mk_eq_one_iff]
    exact Subsingleton.elim _ _
  have hset : P.relatorSet = {P 0} := by
    ext w
    simp only [mem_relatorSet_iff, Set.mem_singleton_iff]
    refine ⟨fun ⟨i, hi⟩ ↦ ?_, fun hw ↦ ⟨0, hw.symm⟩⟩
    have hi0 : i = 0 := Subsingleton.elim i 0
    exact hi0 ▸ hi.symm
  rw [hset] at hmem
  have hmap_mem : e (FreeGroup.of (0 : Fin 1)) ∈
      (Subgroup.normalClosure ({P 0} : Set (FreeGroup (Fin 1)))).map e.toMonoidHom :=
    Subgroup.mem_map_of_mem e.toMonoidHom hmem
  rw [Subgroup.map_normalClosure ({P 0} : Set (FreeGroup (Fin 1))) e.toMonoidHom e.surjective,
    Set.image_singleton] at hmap_mem
  have hnorm_zpow :
      Subgroup.normalClosure ({e.toMonoidHom (P 0)} : Set (Multiplicative ℤ)) ≤
        Subgroup.zpowers (e.toMonoidHom (P 0)) :=
    Subgroup.normalClosure_le_normal (Set.singleton_subset_iff.mpr (Subgroup.mem_zpowers _))
  rcases Subgroup.mem_zpowers_iff.mp (hnorm_zpow hmap_mem) with ⟨m, hm⟩
  have hmk : m * k = 1 := by
    have hadd := congrArg Multiplicative.toAdd hm
    change m * Multiplicative.toAdd (e (P 0)) = Multiplicative.toAdd (e (FreeGroup.of 0)) at hadd
    rw [he0, toAdd_ofAdd] at hadd
    exact hadd
  rcases Int.eq_one_or_neg_one_of_mul_eq_one' hmk with ⟨_, hk1⟩ | ⟨_, hkm1⟩
  · rw [hk1] at hP0
    have hPeq : P = trivial 1 := by
      ext i
      have hi0 : i = 0 := Subsingleton.elim i 0
      subst hi0
      simpa using hP0
    rw [isACTrivial_iff, hPeq]
    exact ACEquiv.refl _
  · rw [hkm1] at hP0
    have hPeq : (ACMove.inv (0 : Fin 1)).apply P = trivial 1 := by
      ext i
      have hi0 : i = 0 := Subsingleton.elim i 0
      subst hi0
      simp [hP0]
    rw [isACTrivial_iff, ← hPeq]
    exact ACEquiv.of_apply _

/-- The standard rank-`1` balanced presentation $\langle x_0 \mid x_0^2 \rangle$ of
$\mathbb{Z}/2\mathbb{Z}$. -/
def zmodTwoPresentation : BalancedPresentation 1 :=
  ofFn fun _ ↦ FreeGroup.of (0 : Fin 1) ^ (2 : ℕ)

/-- Unfolding lemma for `Group.BalancedPresentation.zmodTwoPresentation`. -/
theorem zmodTwoPresentation_def :
    zmodTwoPresentation = ofFn fun _ ↦ FreeGroup.of (0 : Fin 1) ^ (2 : ℕ) := by
  rw [zmodTwoPresentation]

/-- The unique relator of `zmodTwoPresentation` is `FreeGroup.of 0 ^ 2`. -/
@[simp, grind =]
theorem zmodTwoPresentation_apply (i : Fin 1) :
    zmodTwoPresentation i = FreeGroup.of (0 : Fin 1) ^ (2 : ℕ) := by
  rw [zmodTwoPresentation_def, ofFn_apply]

/-- The group presented by `zmodTwoPresentation` is nontrivial (isomorphic to
$\mathbb{Z}/2\mathbb{Z}$). -/
theorem nontrivial_presented_zmodTwoPresentation : Nontrivial zmodTwoPresentation.Presented := by
  let φ : zmodTwoPresentation.Presented →* Multiplicative (ZMod 2) :=
    PresentedGroup.toGroup (f := fun _ ↦ Multiplicative.ofAdd (1 : ZMod 2)) <| by
      rintro _ ⟨i, rfl⟩
      rw [zmodTwoPresentation_apply, map_pow, FreeGroup.lift_apply_of]
      change Multiplicative.ofAdd ((2 : ℕ) • (1 : ZMod 2)) = 1
      rw [nsmul_one, ZMod.natCast_self]
      rfl
  refine ⟨⟨PresentedGroup.of (0 : Fin 1), 1, fun h ↦ ?_⟩⟩
  have hφ : φ (PresentedGroup.of (0 : Fin 1)) = φ 1 := congrArg φ h
  rw [PresentedGroup.toGroup.of, φ.map_one] at hφ
  have h10 : (1 : ZMod 2) = 0 := congrArg Multiplicative.toAdd hφ
  exact one_ne_zero h10

/-- `zmodTwoPresentation` is not stably Andrews--Curtis trivial, witnessing that both
`IsACTrivial` and `IsStablyACTrivial` are non-trivial properties. -/
theorem not_isStablyACTrivial_zmodTwoPresentation :
    ¬ zmodTwoPresentation.IsStablyACTrivial := by
  have : Nontrivial zmodTwoPresentation.Presented := nontrivial_presented_zmodTwoPresentation
  intro h
  have hsub : Subsingleton zmodTwoPresentation.Presented := h.subsingleton_presented
  exact not_subsingleton _ hsub

end BalancedPresentation

/-- **The Andrews--Curtis Conjecture**: every balanced finite presentation `P` of rank `n` whose
presented group `P.Presented` is trivial (`Subsingleton P.Presented`) can be reduced to the
trivial presentation `BalancedPresentation.trivial n` by a finite sequence of elementary
Andrews--Curtis moves (J. J. Andrews and M. L. Curtis, "Free groups and handlebodies",
*Proc. Amer. Math. Soc.* **16** (1965), 192--195). -/
def AndrewsCurtisConjecture : Prop :=
  ∀ (n : ℕ) (P : BalancedPresentation n), Subsingleton P.Presented → P.IsACTrivial

/-- Unfolding lemma for `Group.AndrewsCurtisConjecture`. -/
theorem andrewsCurtisConjecture_def :
    AndrewsCurtisConjecture ↔
      ∀ (n : ℕ) (P : BalancedPresentation n), Subsingleton P.Presented → P.IsACTrivial :=
  Iff.rfl

/-- Characterization expanding `Group.AndrewsCurtisConjecture`. -/
@[simp, grind =]
theorem andrewsCurtisConjecture_iff :
    AndrewsCurtisConjecture ↔
      ∀ (n : ℕ) (P : BalancedPresentation n), Subsingleton P.Presented → P.IsACTrivial :=
  Iff.rfl

/-- **The Stable Andrews--Curtis Conjecture**: every balanced finite presentation `P` of rank `n`
whose presented group `P.Presented` is trivial (`Subsingleton P.Presented`) is stably
Andrews--Curtis trivial (`P.IsStablyACTrivial`) (J. J. Andrews and M. L. Curtis, "Free groups
and handlebodies", *Proc. Amer. Math. Soc.* **16** (1965), 192--195). -/
def StableAndrewsCurtisConjecture : Prop :=
  ∀ (n : ℕ) (P : BalancedPresentation n), Subsingleton P.Presented → P.IsStablyACTrivial

/-- Unfolding lemma for `Group.StableAndrewsCurtisConjecture`. -/
theorem stableAndrewsCurtisConjecture_def :
    StableAndrewsCurtisConjecture ↔
      ∀ (n : ℕ) (P : BalancedPresentation n), Subsingleton P.Presented → P.IsStablyACTrivial :=
  Iff.rfl

/-- Characterization expanding `Group.StableAndrewsCurtisConjecture`. -/
@[simp, grind =]
theorem stableAndrewsCurtisConjecture_iff :
    StableAndrewsCurtisConjecture ↔
      ∀ (n : ℕ) (P : BalancedPresentation n), Subsingleton P.Presented → P.IsStablyACTrivial :=
  Iff.rfl

/-- The Andrews--Curtis Conjecture implies the Stable Andrews--Curtis Conjecture. -/
theorem AndrewsCurtisConjecture.stable (h : AndrewsCurtisConjecture) :
    StableAndrewsCurtisConjecture :=
  fun n P hsub ↦ (h n P hsub).isStablyACTrivial

end Group

end
