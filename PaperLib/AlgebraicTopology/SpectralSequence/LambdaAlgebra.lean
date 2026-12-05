module

public import Mathlib.Combinatorics.Enumerative.Composition
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# The Mod-$2$ Bousfield–Kan Lambda Algebra and Exponential Dimension Bounds

This module develops the combinatorial and linear-algebraic foundations of the mod-$2$
Bousfield–Kan–Curtis lambda algebra $\Lambda$, its unstable and monomial-length filtrations
$\Lambda(n)$ and $\Lambda^s$, its reduced complement $\tilde{\Lambda}$, its Adem relations and
generator differential, and sharp composition-theoretic exponential dimension bounds:

1. **Allowable sequences, filtrations, and unique trailing-$\lambda_0$ decomposition**:
   `LambdaAlgebra.IsAllowableSeq` ($2 i_r \ge i_{r+1}$), `AllowableMonomial`, homological degree
   `seqDegree`, monomial length `seqLength`, unstable condition `IsUnstable` ($i_1 < n$), reduced
   condition `IsReduced` (not ending in $0$), strict positivity of all entries in reduced allowable
   sequences (`pos_of_mem_of_isAllowableSeq_of_isReduced`), and the canonical trailing-zero
   decomposition `splitTrailingZeros` ($I = J \mathbin{++} 0^k$ with $J$ reduced allowable).
2. **The $\mathbb{Z}/2$-vector space $\Lambda$, Adem relations, differential, and graded
   submodules**: `LambdaSpace := AllowableMonomial →₀ ZMod 2`, monomial basis elements
   `lambdaBasis`, degree-$i$ generators `lambdaGen`, Adem relation right-hand sides `lambdaAdemRHS`,
   generator differential `lambdaDiffGen` with low-degree evaluations, finite basis sets
   `reducedAllowableFinset` and `unstableAllowableFinset`, and graded submodules
   `reducedLambdaSubmodule` and `unstableLambdaSubmodule` with exact `Module.finrank` formulas.
3. **Exact composition injection and exponential dimension bounds**: injection from
   `reducedAllowableFinset q` into `Composition q`, yielding
   `#reducedAllowableFinset q ≤ 2 ^ (q - 1)` for $q \ge 1$, cumulative bounds
   `∑ j ∈ Icc 1 q, #reducedAllowableFinset j ≤ 2 ^ q - 1` and
   `∑ j ∈ range (q + 1), #reducedAllowableFinset j ≤ 2 ^ q`, and graded tensor product bounds
   `gradedTensorDim v q ≤ a * 2 ^ q` and `gradedTensorDimUpTo v q ≤ a * 2 ^ q ≤ a * 2 ^ (q + 1)`
   whenever $\sum_{i=0}^q v(i) \le a$.

## Main declarations

- **Allowable sequences & trailing-zero factorization**: `LambdaAlgebra.IsAllowableSeq`,
  `AllowableMonomial`, `seqDegree`, `seqLength`, `IsUnstable`, `IsReduced`,
  `pos_of_mem_of_isAllowableSeq_of_isReduced`, `isReduced_iff_forall_pos_of_isAllowableSeq`,
  `splitTrailingZeros`, `splitTrailingZeros_spec`, `splitTrailingZeros_allowable`,
  `splitTrailingZeros_reduced`, `splitTrailingZeros_unique`, `seqDegree_splitTrailingZeros`,
  `seqLength_splitTrailingZeros`.
- **Lambda space, Adem relations, differential & graded submodules**: `LambdaAlgebra.LambdaSpace`,
  `lambdaBasis`, `lambdaUnit`, `lambdaGen`, `lambdaAdemRHS`, `lambdaDiffGen`, `lambdaDiffGen_zero`,
  `lambdaDiffGen_one`, `lambdaDiffGen_two`, `lambdaDiffGen_three`, `lambdaDiffGen_four`,
  `lambdaDiffGen_five`, `reducedAllowableFinset`, `unstableAllowableFinset`,
  `allowableLengthFinset`, `reducedLambdaSubmodule`, `finrank_reducedLambdaSubmodule`,
  `unstableLambdaSubmodule`, `finrank_unstableLambdaSubmodule`.
- **Exponential combinatorial bounds**: `LambdaAlgebra.reducedAllowableToComposition`,
  `card_reducedAllowableFinset_zero`, `card_reducedAllowableFinset_one`,
  `card_reducedAllowableFinset_two`, `card_reducedAllowableFinset_three`,
  `card_reducedAllowableFinset_le_two_pow_pred`, `card_reducedAllowableFinset_le_two_pow`,
  `card_reducedAllowablePosUpTo_le_two_pow_sub_one`, `card_reducedAllowablePosUpTo_le_two_pow`,
  `card_reducedAllowableUpTo_le_two_pow`, `gradedTensorDim`, `gradedTensorDimUpTo`,
  `gradedTensorDim_le_mul_two_pow`, `gradedTensorDimUpTo_le_mul_two_pow`,
  `gradedTensorDimUpTo_le_mul_two_pow_succ`.
-/

@[expose] public section

namespace LambdaAlgebra

/-! ## 1. Allowable Sequences, Filtrations, and Trailing-$\lambda_0$ Decomposition -/

/-- A finite sequence $I = [i_1, \dots, i_s]$ of nonnegative integers is *allowable* (or
*admissible*) in the mod-$2$ Bousfield–Kan lambda algebra $\Lambda$ if $2 i_r \ge i_{r+1}$ for every
adjacent pair $(i_r, i_{r+1})$ in $I$. -/
def IsAllowableSeq : List ℕ → Prop
  | [] => True
  | [_] => True
  | i :: j :: rest => 2 * i ≥ j ∧ IsAllowableSeq (j :: rest)

@[simp] theorem isAllowableSeq_nil : IsAllowableSeq [] := trivial

@[simp] theorem isAllowableSeq_singleton (i : ℕ) : IsAllowableSeq [i] := trivial

@[simp, grind =]
theorem isAllowableSeq_cons_cons (i j : ℕ) (rest : List ℕ) :
    IsAllowableSeq (i :: j :: rest) ↔ 2 * i ≥ j ∧ IsAllowableSeq (j :: rest) :=
  Iff.rfl

@[grind =]
theorem isAllowableSeq_pair_iff (i j : ℕ) : IsAllowableSeq [i, j] ↔ 2 * i ≥ j := by simp

/-- The tail of any allowable sequence is allowable. -/
theorem IsAllowableSeq.tail {i : ℕ} {rest : List ℕ} (h : IsAllowableSeq (i :: rest)) :
    IsAllowableSeq rest := by
  cases rest with
  | nil => exact trivial
  | cons j tail => exact h.2

/-- Decidability of `IsAllowableSeq`. -/
instance instDecidablePredIsAllowableSeq : DecidablePred IsAllowableSeq
  | [] => isTrue trivial
  | [_] => isTrue trivial
  | _ :: j :: rest =>
    have : Decidable (IsAllowableSeq (j :: rest)) := instDecidablePredIsAllowableSeq (j :: rest)
    instDecidableAnd

/-- Concrete positive witness: $[2, 3, 6]$ is allowable ($2 \cdot 2 \ge 3$, $2 \cdot 3 \ge 6$). -/
theorem exists_isAllowableSeq : ∃ I : List ℕ, IsAllowableSeq I ∧ I.length = 3 :=
  ⟨[2, 3, 6], by decide⟩

/-- Concrete negative witness: $[1, 3]$ is not allowable ($2 \cdot 1 < 3$). -/
theorem exists_not_isAllowableSeq : ∃ I : List ℕ, ¬ IsAllowableSeq I :=
  ⟨[1, 3], by decide⟩

/-- The subtype of allowable sequences $I = [i_1, \dots, i_s]$ indexing the canonical monomial
$\mathbb{Z}/2$-basis $\{\lambda_I\}$ of the mod-$2$ lambda algebra $\Lambda$. -/
abbrev AllowableMonomial : Type := { I : List ℕ // IsAllowableSeq I }

/-- Total homological degree $|I| = \sum_{r=1}^s i_r$ of an index sequence $I$. -/
def seqDegree (I : List ℕ) : ℕ := I.sum

theorem seqDegree_def (I : List ℕ) : seqDegree I = I.sum := rfl

@[simp, grind =] theorem seqDegree_nil : seqDegree [] = 0 := rfl

@[simp, grind =]
theorem seqDegree_cons (i : ℕ) (rest : List ℕ) : seqDegree (i :: rest) = i + seqDegree rest :=
  List.sum_cons

@[grind =] theorem seqDegree_singleton (i : ℕ) : seqDegree [i] = i := Nat.add_zero i

@[simp, grind =]
theorem seqDegree_append (I J : List ℕ) : seqDegree (I ++ J) = seqDegree I + seqDegree J :=
  List.sum_append

/-- Monomial length (or Adams filtration weight) $\ell(I) = s$ of an index sequence $I$. -/
def seqLength (I : List ℕ) : ℕ := I.length

theorem seqLength_def (I : List ℕ) : seqLength I = I.length := rfl

@[simp, grind =] theorem seqLength_nil : seqLength [] = 0 := rfl

@[simp, grind =]
theorem seqLength_cons (i : ℕ) (rest : List ℕ) : seqLength (i :: rest) = seqLength rest + 1 := rfl

@[grind =] theorem seqLength_singleton (i : ℕ) : seqLength [i] = 1 := rfl

@[simp, grind =]
theorem seqLength_append (I J : List ℕ) : seqLength (I ++ J) = seqLength I + seqLength J :=
  List.length_append

/-- A sequence $I$ is *$n$-unstable* (indexing a monomial in $\Lambda(n) \subseteq \Lambda$) if it
is empty or its initial entry $i_1$ satisfies $i_1 < n$. -/
def IsUnstable (n : ℕ) : List ℕ → Prop
  | [] => True
  | i :: _ => i < n

@[simp] theorem isUnstable_nil (n : ℕ) : IsUnstable n [] := trivial

@[simp, grind =]
theorem isUnstable_cons_iff (n i : ℕ) (rest : List ℕ) : IsUnstable n (i :: rest) ↔ i < n :=
  Iff.rfl

/-- Decidability of `IsUnstable n`. -/
instance instDecidablePredIsUnstable (n : ℕ) : DecidablePred (IsUnstable n)
  | [] => isTrue trivial
  | i :: _ => Nat.decLt i n

/-- Monotonicity of the unstable filtration condition in the sphere dimension $n$. -/
theorem IsUnstable.mono {m n : ℕ} {I : List ℕ} (hmn : m ≤ n) (hI : IsUnstable m I) :
    IsUnstable n I := by
  cases I with
  | nil => exact trivial
  | cons i _ => exact Nat.lt_of_lt_of_le hI hmn

/-- Concrete positive witness: $[2, 3]$ is $3$-unstable. -/
theorem exists_isUnstable : ∃ I : List ℕ, IsAllowableSeq I ∧ IsUnstable 3 I ∧ I ≠ [] :=
  ⟨[2, 3], by decide⟩

/-- Concrete negative witness: $[2, 3]$ is not $2$-unstable. -/
theorem exists_not_isUnstable : ∃ I : List ℕ, IsAllowableSeq I ∧ ¬ IsUnstable 2 I :=
  ⟨[2, 3], by decide⟩

/-- A sequence $I$ is *reduced* (indexing a monomial in $\tilde{\Lambda} \subseteq \Lambda$) if it
does not end in $0$, i.e. `I.getLast? ≠ some 0`. -/
def IsReduced (I : List ℕ) : Prop := I.getLast? ≠ some 0

theorem isReduced_def (I : List ℕ) : IsReduced I ↔ I.getLast? ≠ some 0 := Iff.rfl

@[grind =] theorem isReduced_iff (I : List ℕ) : IsReduced I ↔ I.getLast? ≠ some 0 := Iff.rfl

@[simp] theorem isReduced_nil : IsReduced [] := by simp [IsReduced]

@[simp] theorem isReduced_singleton_iff (i : ℕ) : IsReduced [i] ↔ i ≠ 0 := by simp [IsReduced]

theorem isReduced_cons_cons (i j : ℕ) (rest : List ℕ) :
    IsReduced (i :: j :: rest) ↔ IsReduced (j :: rest) := by simp [IsReduced]

/-- Decidability of `IsReduced`. -/
instance instDecidablePredIsReduced : DecidablePred IsReduced :=
  fun I ↦ decidable_of_iff (I.getLast? ≠ some 0) Iff.rfl

/-- Concrete positive witness: $[2, 3]$ is reduced. -/
theorem exists_isReduced : ∃ I : List ℕ, IsAllowableSeq I ∧ IsReduced I ∧ I ≠ [] :=
  ⟨[2, 3], by decide⟩

/-- Concrete negative witness: $[1, 0]$ is allowable but not reduced. -/
theorem exists_not_isReduced : ∃ I : List ℕ, IsAllowableSeq I ∧ ¬ IsReduced I :=
  ⟨[1, 0], by decide⟩

private lemma getLast?_eq_some_zero_of_head_zero :
    ∀ rest : List ℕ, IsAllowableSeq (0 :: rest) → (0 :: rest).getLast? = some 0
  | [], _ => rfl
  | j :: tail, h => by
    have hj : j = 0 := by
      have hle : j ≤ 2 * 0 := h.1
      omega
    subst hj
    simpa using getLast?_eq_some_zero_of_head_zero tail h.2

/-- Every entry of a reduced allowable sequence is strictly positive ($\ge 1$): if an entry were
$0$, allowability $2 i_r \ge i_{r+1}$ would force all subsequent entries, including the last, to be
$0$. -/
theorem pos_of_mem_of_isAllowableSeq_of_isReduced {I : List ℕ} (hA : IsAllowableSeq I)
    (hR : IsReduced I) {x : ℕ} (hx : x ∈ I) : 1 ≤ x := by
  induction I with
  | nil => cases hx
  | cons a rest ih =>
    rcases List.mem_cons.mp hx with rfl | hmem
    · by_contra hnot
      have ha : x = 0 := by omega
      subst ha
      exact hR (getLast?_eq_some_zero_of_head_zero rest hA)
    · cases rest with
      | nil => cases hmem
      | cons b tail =>
        exact ih hA.2 ((isReduced_cons_cons a b tail).mp hR) hmem

/-- An allowable sequence is reduced if and only if every entry in the sequence is at least $1$. -/
theorem isReduced_iff_forall_pos_of_isAllowableSeq {I : List ℕ} (hA : IsAllowableSeq I) :
    IsReduced I ↔ ∀ x ∈ I, 1 ≤ x := by
  refine ⟨fun hR x hx ↦ pos_of_mem_of_isAllowableSeq_of_isReduced hA hR hx, fun hpos ↦ ?_⟩
  intro hlast
  have hmem : 0 ∈ I := List.mem_of_getLast? hlast
  have h1 : 1 ≤ 0 := hpos 0 hmem
  omega

/-- A block of $k$ zeros is always allowable. -/
theorem isAllowableSeq_replicate_zero : ∀ k : ℕ, IsAllowableSeq (List.replicate k 0)
  | 0 => trivial
  | 1 => trivial
  | k + 2 => ⟨Nat.zero_le _, isAllowableSeq_replicate_zero (k + 1)⟩

/-- Appending $k$ trailing zeros (right-multiplying $\lambda_J$ by $\lambda_0^k$) preserves
allowability. -/
theorem isAllowableSeq_append_replicate_zero {J : List ℕ} (hJ : IsAllowableSeq J) (k : ℕ) :
    IsAllowableSeq (J ++ List.replicate k 0) := by
  induction J with
  | nil => simpa using isAllowableSeq_replicate_zero k
  | cons a rest ih =>
    cases rest with
    | nil =>
      cases k with
      | zero => exact trivial
      | succ m => exact ⟨Nat.zero_le (2 * a), isAllowableSeq_replicate_zero (m + 1)⟩
    | cons b tail =>
      exact ⟨hJ.1, ih hJ.2⟩

/-- Canonical trailing-$\lambda_0$ decomposition of a sequence $I$: splits $I$ into `(J, k)` by
stripping all trailing zeros, so that every allowable sequence $I$ decomposes uniquely as
`J ++ List.replicate k 0` with `J` allowable and reduced. -/
def splitTrailingZeros : List ℕ → List ℕ × ℕ
  | [] => ([], 0)
  | a :: rest =>
    let p := splitTrailingZeros rest
    match p.1 with
    | [] => if a = 0 then ([], p.2 + 1) else ([a], p.2)
    | b :: tail => (a :: b :: tail, p.2)

@[simp, grind =] theorem splitTrailingZeros_nil : splitTrailingZeros [] = ([], 0) := rfl

@[simp] theorem splitTrailingZeros_singleton_zero : splitTrailingZeros [0] = ([], 1) := rfl

@[simp]
theorem splitTrailingZeros_singleton_of_ne_zero {a : ℕ} (ha : a ≠ 0) :
    splitTrailingZeros [a] = ([a], 0) := by simp [splitTrailingZeros, ha]

/-- Every sequence $I$ reconstructs from `splitTrailingZeros I = (J, k)` as
`I = J ++ List.replicate k 0`. -/
theorem splitTrailingZeros_spec (I : List ℕ) :
    (splitTrailingZeros I).1 ++ List.replicate (splitTrailingZeros I).2 0 = I := by
  induction I with
  | nil => rfl
  | cons a rest ih =>
    dsimp only [splitTrailingZeros]
    generalize hp : splitTrailingZeros rest = p at ih ⊢
    rcases p with ⟨J, k⟩
    cases J with
    | nil =>
      simp only [List.nil_append] at ih
      by_cases ha : a = 0
      · subst ha; simp [List.replicate_succ, ih]
      · simp [ha, ih]
    | cons b tail => simp [List.cons_append, ih]

/-- The reduced core `(splitTrailingZeros I).1` of any sequence is reduced. -/
theorem splitTrailingZeros_reduced (I : List ℕ) : IsReduced (splitTrailingZeros I).1 := by
  induction I with
  | nil => exact isReduced_nil
  | cons a rest ih =>
    dsimp only [splitTrailingZeros]
    generalize hp : splitTrailingZeros rest = p at ih ⊢
    rcases p with ⟨J, k⟩
    cases J with
    | nil => by_cases ha : a = 0 <;> simp [ha]
    | cons b tail => simpa [isReduced_cons_cons] using ih

/-- The reduced core `(splitTrailingZeros I).1` of an allowable sequence $I$ is allowable. -/
theorem splitTrailingZeros_allowable {I : List ℕ} (hI : IsAllowableSeq I) :
    IsAllowableSeq (splitTrailingZeros I).1 := by
  induction I with
  | nil => exact trivial
  | cons a rest ih =>
    have htail_allow : IsAllowableSeq rest := IsAllowableSeq.tail hI
    have hspec := splitTrailingZeros_spec rest
    dsimp only [splitTrailingZeros]
    generalize hp : splitTrailingZeros rest = p at hspec ⊢
    rcases p with ⟨J, k⟩
    cases J with
    | nil =>
      by_cases ha : a = 0 <;> simp [ha]
    | cons b tail =>
      simp only [List.cons_append] at hspec
      rw [← hspec] at hI
      have htail : IsAllowableSeq (b :: tail) := by
        have hrec := ih htail_allow
        simpa [hp] using hrec
      exact ⟨hI.1, htail⟩

private lemma filter_pos_replicate_zero :
    ∀ k : ℕ, (List.replicate k 0).filter (fun x ↦ decide (1 ≤ x)) = []
  | 0 => rfl
  | k + 1 => filter_pos_replicate_zero k

private lemma filter_pos_append_replicate_zero {J : List ℕ} (hA : IsAllowableSeq J)
    (hR : IsReduced J) (k : ℕ) :
    (J ++ List.replicate k 0).filter (fun x ↦ decide (1 ≤ x)) = J := by
  rw [List.filter_append, filter_pos_replicate_zero, List.append_nil, List.filter_eq_self]
  intro x hx
  simp only [decide_eq_true_eq]
  exact pos_of_mem_of_isAllowableSeq_of_isReduced hA hR hx

/-- Uniqueness of the trailing-$\lambda_0$ decomposition: if `I = J ++ List.replicate k 0` with `J`
allowable and reduced, then `splitTrailingZeros I = (J, k)`. -/
theorem splitTrailingZeros_unique {I J : List ℕ} {k : ℕ} (hA : IsAllowableSeq J)
    (hR : IsReduced J) (hEq : J ++ List.replicate k 0 = I) :
    splitTrailingZeros I = (J, k) := by
  have hIA : IsAllowableSeq I := hEq ▸ isAllowableSeq_append_replicate_zero hA k
  have hspec := splitTrailingZeros_spec I
  have hJA := splitTrailingZeros_allowable hIA
  have hJR := splitTrailingZeros_reduced I
  have hJ_eq : (splitTrailingZeros I).1 = J := by
    calc
      (splitTrailingZeros I).1 =
          ((splitTrailingZeros I).1 ++ List.replicate (splitTrailingZeros I).2 0).filter
            (fun x ↦ decide (1 ≤ x)) :=
        (filter_pos_append_replicate_zero hJA hJR (splitTrailingZeros I).2).symm
      _ = (J ++ List.replicate k 0).filter (fun x ↦ decide (1 ≤ x)) := by
        rw [hspec, hEq]
      _ = J := filter_pos_append_replicate_zero hA hR k
  have hlen : (splitTrailingZeros I).1.length + (splitTrailingZeros I).2 = J.length + k := by
    have h1 := congr_arg List.length (hspec.trans hEq.symm)
    simpa [List.length_append, List.length_replicate] using h1
  rw [hJ_eq] at hlen
  exact Prod.ext hJ_eq (Nat.add_left_cancel hlen)

/-- Stripping trailing zeros preserves homological degree `seqDegree`. -/
@[simp, grind =]
theorem seqDegree_splitTrailingZeros (I : List ℕ) :
    seqDegree (splitTrailingZeros I).1 = seqDegree I := by
  have h := congr_arg seqDegree (splitTrailingZeros_spec I)
  simpa [seqDegree_append, seqDegree] using h

/-- Stripping trailing zeros decomposes monomial length as `seqLength J + k = seqLength I`. -/
@[simp, grind =]
theorem seqLength_splitTrailingZeros (I : List ℕ) :
    seqLength (splitTrailingZeros I).1 + (splitTrailingZeros I).2 = seqLength I := by
  have h := congr_arg seqLength (splitTrailingZeros_spec I)
  simpa [seqLength_append, seqLength] using h

/-! ## 2. The $\mathbb{Z}/2$-Vector Space $\Lambda$, Adem Relations, Differential, and Submodules -/

/-- The underlying $\mathbb{Z}/2$-vector space $\Lambda$ of the mod-$2$ Bousfield–Kan lambda
algebra, realized as finitely supported $\mathbb{Z}/2$-linear combinations of allowable monomials.
Inherits `AddCommGroup` and `Module (ZMod 2)` directly from `Finsupp`. -/
abbrev LambdaSpace : Type := AllowableMonomial →₀ ZMod 2

/-- The basis element $\lambda_m \in \Lambda$ corresponding to an allowable monomial $m$. -/
noncomputable def lambdaBasis (m : AllowableMonomial) : LambdaSpace := Finsupp.single m 1

theorem lambdaBasis_def (m : AllowableMonomial) : lambdaBasis m = Finsupp.single m 1 := rfl

@[simp, grind =]
theorem lambdaBasis_apply_self (m : AllowableMonomial) : lambdaBasis m m = 1 :=
  Finsupp.single_eq_same

theorem lambdaBasis_apply_of_ne {m m' : AllowableMonomial} (h : m ≠ m') :
    lambdaBasis m m' = 0 := Finsupp.single_eq_of_ne h.symm

/-- Injectivity of the monomial basis map `lambdaBasis`. -/
theorem lambdaBasis_injective : Function.Injective lambdaBasis :=
  fun _ _ h ↦ Finsupp.single_left_injective one_ne_zero h

/-- Linear independence of the allowable monomial basis `lambdaBasis` over `ZMod 2`. -/
theorem linearIndependent_lambdaBasis : LinearIndependent (ZMod 2) lambdaBasis :=
  Finsupp.linearIndependent_single_one (ZMod 2) AllowableMonomial

/-- The multiplicative unit $\lambda_{\emptyset} \in \Lambda$ indexed by the empty sequence. -/
noncomputable def lambdaUnit : LambdaSpace := lambdaBasis ⟨[], trivial⟩

theorem lambdaUnit_def : lambdaUnit = lambdaBasis ⟨[], trivial⟩ := rfl

/-- The degree-$i$ algebra generator $\lambda_i = \lambda_{[i]} \in \Lambda$. -/
noncomputable def lambdaGen (i : ℕ) : LambdaSpace := lambdaBasis ⟨[i], trivial⟩

theorem lambdaGen_def (i : ℕ) : lambdaGen i = lambdaBasis ⟨[i], trivial⟩ := rfl

@[simp] theorem lambdaGen_ne_zero (i : ℕ) : lambdaGen i ≠ 0 :=
  Finsupp.single_ne_zero.mpr one_ne_zero

/-- Every active length-$2$ monomial $[i + n - j, 2 i + 1 + j]$ appearing with $2 j < n$ in the
Adem relation for $\lambda_i \lambda_{2 i + 1 + n}$ is allowable. -/
theorem isAllowableSeq_ademPair (i n j : ℕ) (hj : 2 * j < n) :
    IsAllowableSeq [i + n - j, 2 * i + 1 + j] := by
  simp only [isAllowableSeq_pair_iff]
  omega

/-- The right-hand side
$\sum_{j \ge 0} \binom{n - 1 - j}{j} \lambda_{i + n - j} \lambda_{2 i + 1 + j}$ (mod $2$) in
$\Lambda$ of the Adem relation for the unallowable product $\lambda_i \lambda_{2 i + 1 + n}$
($n \ge 1$; equal to $0$ when $n = 0$). Note that $\binom{n - 1 - j}{j} = 0$ whenever $2 j \ge n$,
so the sum restricts losslessly to $2 j < n$ where every pair $[i + n - j, 2 i + 1 + j]$ is
allowable and free of $\mathbb{N}$-subtraction underflow. -/
noncomputable def lambdaAdemRHS (i n : ℕ) : LambdaSpace :=
  ∑ j ∈ (Finset.range n).attach,
    if h : 2 * j.1 < n then
      ((Nat.choose (n - 1 - j.1) j.1 : ZMod 2)) •
        lambdaBasis ⟨[i + n - j.1, 2 * i + 1 + j.1], isAllowableSeq_ademPair i n j.1 h⟩
    else 0

theorem lambdaAdemRHS_def (i n : ℕ) :
    lambdaAdemRHS i n =
      ∑ j ∈ (Finset.range n).attach,
        if h : 2 * j.1 < n then
          ((Nat.choose (n - 1 - j.1) j.1 : ZMod 2)) •
            lambdaBasis ⟨[i + n - j.1, 2 * i + 1 + j.1], isAllowableSeq_ademPair i n j.1 h⟩
        else 0 :=
  rfl

@[simp, grind =]
theorem lambdaAdemRHS_zero (i : ℕ) : lambdaAdemRHS i 0 = 0 := by
  simp [lambdaAdemRHS]

@[simp, grind =]
theorem lambdaAdemRHS_one (i : ℕ) :
    lambdaAdemRHS i 1 =
      lambdaBasis ⟨[i + 1, 2 * i + 1], isAllowableSeq_ademPair i 1 0 (by omega)⟩ := by
  rw [lambdaAdemRHS]
  have hrange : (Finset.range 1).attach = {⟨0, Finset.mem_range.mpr (by omega)⟩} := by decide
  rw [hrange, Finset.sum_singleton]
  simp

/-- Every active length-$2$ monomial $[n - j, j - 1]$ appearing with $1 \le j \le n / 2$
in `lambdaDiffGen n` is allowable ($2(n - j) \ge 2 j > j - 1$). -/
theorem isAllowableSeq_diffPair (n j : ℕ) (hj : j ≤ n / 2) :
    IsAllowableSeq [n - j, j - 1] := by
  simp only [isAllowableSeq_pair_iff]
  omega

/-- Every active length-$2$ monomial $[n - j, j - 1]$ ($1 \le j \le n / 2$) in `lambdaDiffGen n`
has internal degree `n - 1`. -/
theorem seqDegree_diffPair {n j : ℕ} (hj1 : 1 ≤ j) (hj2 : j ≤ n / 2) :
    seqDegree [n - j, j - 1] = n - 1 := by
  simp only [seqDegree_cons, seqDegree_nil]
  omega

/-- The generator differential formula
$\partial(\lambda_n) = \sum_{j \ge 1} \binom{n - j}{j} \lambda_{n - j} \lambda_{j - 1}$ (mod $2$)
in the mod-$2$ lambda algebra $\Lambda$. Since $\binom{n - j}{j} = 0$ whenever
$j > \lfloor n / 2 \rfloor$, summing over $1 \le j \le \lfloor n / 2 \rfloor$ captures all nonzero
terms while guaranteeing allowability, internal degree $n - 1$, and absence of
$\mathbb{N}$-subtraction truncation. -/
noncomputable def lambdaDiffGen (n : ℕ) : LambdaSpace :=
  ∑ j ∈ (Finset.Icc 1 (n / 2)).attach,
    ((Nat.choose (n - j.1) j.1 : ZMod 2)) •
      lambdaBasis ⟨[n - j.1, j.1 - 1],
        isAllowableSeq_diffPair n j.1 (Finset.mem_Icc.mp j.2).2⟩

theorem lambdaDiffGen_def (n : ℕ) :
    lambdaDiffGen n =
      ∑ j ∈ (Finset.Icc 1 (n / 2)).attach,
        ((Nat.choose (n - j.1) j.1 : ZMod 2)) •
          lambdaBasis ⟨[n - j.1, j.1 - 1],
            isAllowableSeq_diffPair n j.1 (Finset.mem_Icc.mp j.2).2⟩ :=
  rfl

private lemma lambdaDiffGen_eq_zero_of_le_one {n : ℕ} (hn : n ≤ 1) : lambdaDiffGen n = 0 := by
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  have hj := Finset.mem_Icc.mp j.2
  omega

/-- Explicit computation: `lambdaDiffGen 0 = 0`. -/
@[simp, grind =] theorem lambdaDiffGen_zero : lambdaDiffGen 0 = 0 :=
  lambdaDiffGen_eq_zero_of_le_one (by omega)

/-- Explicit computation: `lambdaDiffGen 1 = 0`. -/
@[simp, grind =] theorem lambdaDiffGen_one : lambdaDiffGen 1 = 0 :=
  lambdaDiffGen_eq_zero_of_le_one (by omega)

/-- Explicit computation: `lambdaDiffGen 2 = lambdaBasis ⟨[1, 0], by decide⟩`. -/
@[simp, grind =]
theorem lambdaDiffGen_two : lambdaDiffGen 2 = lambdaBasis ⟨[1, 0], by decide⟩ := by
  rw [lambdaDiffGen]
  have hIcc : (Finset.Icc 1 (2 / 2)).attach = {⟨1, by decide⟩} := by decide
  rw [hIcc, Finset.sum_singleton]
  simp

/-- Explicit computation: `lambdaDiffGen 3 = 0` since $\binom{2}{1} \equiv 0 \pmod 2$
(the Hopf invariant element $\lambda_3$ is a cycle). -/
@[simp, grind =]
theorem lambdaDiffGen_three : lambdaDiffGen 3 = 0 := by
  rw [lambdaDiffGen]
  have hIcc : (Finset.Icc 1 (3 / 2)).attach = {⟨1, by decide⟩} := by decide
  rw [hIcc, Finset.sum_singleton]
  have hc : (Nat.choose (3 - 1) 1 : ZMod 2) = 0 := by decide
  rw [hc, zero_smul]

/-- Explicit computation: `lambdaDiffGen 4 = λ_{[3, 0]} + λ_{[2, 1]}`. -/
theorem lambdaDiffGen_four :
    lambdaDiffGen 4 = lambdaBasis ⟨[3, 0], by decide⟩ + lambdaBasis ⟨[2, 1], by decide⟩ := by
  rw [lambdaDiffGen]
  have hIcc : (Finset.Icc 1 (4 / 2)).attach =
      ({⟨1, by decide⟩, ⟨2, by decide⟩} : Finset {x // x ∈ Finset.Icc 1 (4 / 2)}) := by
    decide
  rw [hIcc, Finset.sum_pair (by decide)]
  have hc1 : (Nat.choose (4 - 1) 1 : ZMod 2) = 1 := by decide
  have hc2 : (Nat.choose (4 - 2) 2 : ZMod 2) = 1 := by decide
  rw [hc1, hc2, one_smul, one_smul]
  rfl

/-- Explicit computation: `lambdaDiffGen 5 = λ_{[3, 1]}` since
$\binom{4}{1} \equiv 0 \pmod 2$ and $\binom{3}{2} \equiv 1 \pmod 2$. -/
@[simp, grind =]
theorem lambdaDiffGen_five : lambdaDiffGen 5 = lambdaBasis ⟨[3, 1], by decide⟩ := by
  rw [lambdaDiffGen]
  have hIcc : (Finset.Icc 1 (5 / 2)).attach =
      ({⟨1, by decide⟩, ⟨2, by decide⟩} : Finset {x // x ∈ Finset.Icc 1 (5 / 2)}) := by
    decide
  rw [hIcc, Finset.sum_pair (by decide)]
  have hc1 : (Nat.choose (5 - 1) 1 : ZMod 2) = 0 := by decide
  have hc2 : (Nat.choose (5 - 2) 2 : ZMod 2) = 1 := by decide
  rw [hc1, hc2, zero_smul, one_smul, zero_add]
  rfl

/-! ### Finite Monomial Basis Sets and Graded Submodules -/

/-- Auxiliary finite list of all sequences in `List ℕ` of exact length `s` and sum `q`. -/
def seqsOfLengthSum : ℕ → ℕ → List (List ℕ)
  | 0, 0 => [[]]
  | 0, _ + 1 => []
  | s + 1, q =>
    (List.range (q + 1)).flatMap fun a ↦ (seqsOfLengthSum s (q - a)).map (a :: ·)

private lemma mem_seqsOfLengthSum_iff :
    ∀ {s q : ℕ} {I : List ℕ}, I ∈ seqsOfLengthSum s q ↔ I.length = s ∧ I.sum = q
  | 0, 0, I => by
    simp only [seqsOfLengthSum, List.mem_singleton]
    exact ⟨fun h ↦ by subst h; simp, fun ⟨hl, _⟩ ↦ List.eq_nil_of_length_eq_zero hl⟩
  | 0, n + 1, I => by
    simp only [seqsOfLengthSum, List.not_mem_nil, false_iff]
    rintro ⟨hl, hs⟩
    rw [List.eq_nil_of_length_eq_zero hl] at hs
    exact Nat.succ_ne_zero n hs.symm
  | s + 1, q, I => by
    simp only [seqsOfLengthSum, List.mem_flatMap, List.mem_range, List.mem_map]
    constructor
    · rintro ⟨a, ha, rest, hrest, rfl⟩
      obtain ⟨hl, hs⟩ := mem_seqsOfLengthSum_iff.mp hrest
      refine ⟨by simp [hl], ?_⟩
      simp only [List.sum_cons, hs]
      omega
    · rintro ⟨hl, hs⟩
      cases I with
      | nil => cases hl
      | cons a rest =>
        simp only [List.length_cons, Nat.add_right_cancel_iff] at hl
        simp only [List.sum_cons] at hs
        refine ⟨a, by omega, rest, mem_seqsOfLengthSum_iff.mpr ⟨hl, by omega⟩, rfl⟩

/-- Distinctness of all generated sequences in `seqsOfLengthSum s q`. -/
theorem nodup_seqsOfLengthSum : ∀ s q : ℕ, (seqsOfLengthSum s q).Nodup
  | 0, 0 => List.nodup_singleton []
  | 0, _ + 1 => List.Pairwise.nil
  | s + 1, q => by
    rw [seqsOfLengthSum, List.nodup_flatMap]
    refine ⟨fun a _ ↦ (nodup_seqsOfLengthSum s (q - a)).map List.cons_injective, ?_⟩
    refine List.nodup_range.pairwise_of_forall_ne fun a _ b _ hab ↦ ?_
    change List.Disjoint ((seqsOfLengthSum s (q - a)).map (a :: ·))
      ((seqsOfLengthSum s (q - b)).map (b :: ·))
    rw [List.disjoint_left]
    intro x hxa hxb
    rw [List.mem_map] at hxa hxb
    rcases hxa with ⟨ra, _, rfl⟩
    rcases hxb with ⟨rb, _, hcons⟩
    exact hab (List.cons.inj hcons).1.symm

/-- Finset of all sequences `I : List ℕ` of exact length `s` and degree `q`. -/
def allSeqsFinset (q s : ℕ) : Finset (List ℕ) :=
  ⟨↑(seqsOfLengthSum s q), nodup_seqsOfLengthSum s q⟩

private lemma mem_allSeqsFinset_iff {q s : ℕ} {I : List ℕ} :
    I ∈ allSeqsFinset q s ↔ I.length = s ∧ I.sum = q :=
  mem_seqsOfLengthSum_iff

private lemma length_le_sum_of_forall_pos {I : List ℕ} (h : ∀ x ∈ I, 1 ≤ x) :
    I.length ≤ I.sum := by
  induction I with
  | nil => simp
  | cons a rest ih =>
    have ha : 1 ≤ a := h a List.mem_cons_self
    have hrest : rest.length ≤ rest.sum := ih fun x hx ↦ h x (List.mem_cons_of_mem a hx)
    simp only [List.length_cons, List.sum_cons]
    omega

/-- Finite basis set $\mathcal{M}_{\mathrm{red}}(q)$ of all reduced allowable monomials of total
homological degree $q$. -/
def reducedAllowableFinset (q : ℕ) : Finset AllowableMonomial :=
  ((Finset.range (q + 1)).biUnion fun s ↦ allSeqsFinset q s).attach.filterMap
    (fun x ↦ if h : IsAllowableSeq x.1 ∧ IsReduced x.1 then some ⟨x.1, h.1⟩ else none)
    (by
      intro a b c ha hb
      rw [Option.mem_def] at ha hb
      split_ifs at ha hb with h1 h2
      rw [Option.some.injEq] at ha hb
      exact Subtype.ext (congr_arg (Subtype.val : AllowableMonomial → List ℕ) (ha.trans hb.symm)))

@[simp, grind =]
theorem mem_reducedAllowableFinset_iff {q : ℕ} {m : AllowableMonomial} :
    m ∈ reducedAllowableFinset q ↔ IsReduced m.1 ∧ seqDegree m.1 = q := by
  simp only [reducedAllowableFinset, Finset.mem_filterMap, Finset.mem_attach, true_and]
  constructor
  · rintro ⟨⟨I, hI⟩, hopt⟩
    split_ifs at hopt with hAR
    rw [Option.some.injEq] at hopt
    subst hopt
    simp only [Finset.mem_biUnion, Finset.mem_range, mem_allSeqsFinset_iff] at hI
    rcases hI with ⟨s, _, _, hsum⟩
    exact ⟨hAR.2, hsum⟩
  · rintro ⟨hR, hdeg⟩
    have hlen : m.1.length < q + 1 := by
      have hle := length_le_sum_of_forall_pos
        (fun x hx ↦ pos_of_mem_of_isAllowableSeq_of_isReduced m.2 hR hx)
      rw [← seqDegree_def, hdeg] at hle
      omega
    have hm_mem : m.1 ∈ (Finset.range (q + 1)).biUnion fun s ↦ allSeqsFinset q s := by
      rw [Finset.mem_biUnion]
      exact ⟨m.1.length, Finset.mem_range.mpr hlen, mem_allSeqsFinset_iff.mpr ⟨rfl, hdeg⟩⟩
    exact ⟨⟨m.1, hm_mem⟩, dite_eq_left_of_eq_true (eq_true ⟨m.2, hR⟩)⟩

/-- Finite basis set $\mathcal{M}(n, q, s)$ of all $n$-unstable allowable monomials of total
homological degree $q$ and monomial length $s$. -/
def unstableAllowableFinset (n q s : ℕ) : Finset AllowableMonomial :=
  (allSeqsFinset q s).attach.filterMap
    (fun x ↦ if h : IsAllowableSeq x.1 ∧ IsUnstable n x.1 then some ⟨x.1, h.1⟩ else none)
    (by
      intro a b c ha hb
      rw [Option.mem_def] at ha hb
      split_ifs at ha hb with h1 h2
      rw [Option.some.injEq] at ha hb
      exact Subtype.ext (congr_arg (Subtype.val : AllowableMonomial → List ℕ) (ha.trans hb.symm)))

@[simp, grind =]
theorem mem_unstableAllowableFinset_iff {n q s : ℕ} {m : AllowableMonomial} :
    m ∈ unstableAllowableFinset n q s ↔
      IsUnstable n m.1 ∧ seqDegree m.1 = q ∧ seqLength m.1 = s := by
  simp only [unstableAllowableFinset, Finset.mem_filterMap, Finset.mem_attach, true_and]
  constructor
  · rintro ⟨⟨I, hI⟩, hopt⟩
    split_ifs at hopt with hAU
    rw [Option.some.injEq] at hopt
    subst hopt
    obtain ⟨hl, hs⟩ := mem_allSeqsFinset_iff.mp hI
    exact ⟨hAU.2, hs, hl⟩
  · rintro ⟨hU, hdeg, hlen⟩
    have hm_mem : m.1 ∈ allSeqsFinset q s :=
      mem_allSeqsFinset_iff.mpr ⟨(seqLength_def m.1).symm.trans hlen,
        (seqDegree_def m.1).symm.trans hdeg⟩
    exact ⟨⟨m.1, hm_mem⟩, dite_eq_left_of_eq_true (eq_true ⟨m.2, hU⟩)⟩

/-- Finite basis set of all allowable monomials in $\Lambda^s_q$ of homological degree $q$ and
monomial length $s$. -/
def allowableLengthFinset (q s : ℕ) : Finset AllowableMonomial :=
  (allSeqsFinset q s).attach.filterMap
    (fun x ↦ if h : IsAllowableSeq x.1 then some ⟨x.1, h⟩ else none)
    (by
      intro a b c ha hb
      rw [Option.mem_def] at ha hb
      split_ifs at ha hb with h1 h2
      rw [Option.some.injEq] at ha hb
      exact Subtype.ext (congr_arg (Subtype.val : AllowableMonomial → List ℕ) (ha.trans hb.symm)))

@[simp, grind =]
theorem mem_allowableLengthFinset_iff {q s : ℕ} {m : AllowableMonomial} :
    m ∈ allowableLengthFinset q s ↔ seqDegree m.1 = q ∧ seqLength m.1 = s := by
  simp only [allowableLengthFinset, Finset.mem_filterMap, Finset.mem_attach, true_and]
  constructor
  · rintro ⟨⟨I, hI⟩, hopt⟩
    split_ifs at hopt with hA
    · rw [Option.some.injEq] at hopt
      subst hopt
      obtain ⟨hl, hs⟩ := mem_allSeqsFinset_iff.mp hI
      exact ⟨hs, hl⟩
  · rintro ⟨hdeg, hlen⟩
    have hm_mem : m.1 ∈ allSeqsFinset q s :=
      mem_allSeqsFinset_iff.mpr ⟨(seqLength_def m.1).symm.trans hlen,
        (seqDegree_def m.1).symm.trans hdeg⟩
    exact ⟨⟨m.1, hm_mem⟩, dite_eq_left_of_eq_true (eq_true m.2)⟩

private lemma finrank_span_lambdaBasis_finset (S : Finset AllowableMonomial) :
    Module.finrank (ZMod 2)
      (Submodule.span (ZMod 2) (lambdaBasis '' (S : Set AllowableMonomial))) = S.card := by
  let b : S → LambdaSpace := fun x ↦ lambdaBasis x.1
  have hb_ind : LinearIndependent (ZMod 2) b :=
    linearIndependent_lambdaBasis.comp Subtype.val Subtype.val_injective
  have hrange : Set.range b = lambdaBasis '' (S : Set AllowableMonomial) := by ext v; simp [b]
  rw [← hrange, finrank_span_eq_card hb_ind, Fintype.card_coe]

/-- Degree-$q$ graded piece $\tilde{\Lambda}_q \subseteq \Lambda$ of the reduced lambda subspace,
spanned over $\mathbb{Z}/2$ by `reducedAllowableFinset q`. -/
noncomputable def reducedLambdaSubmodule (q : ℕ) : Submodule (ZMod 2) LambdaSpace :=
  Submodule.span (ZMod 2) (lambdaBasis '' (reducedAllowableFinset q : Set AllowableMonomial))

theorem reducedLambdaSubmodule_def (q : ℕ) :
    reducedLambdaSubmodule q =
      Submodule.span (ZMod 2)
        (lambdaBasis '' (reducedAllowableFinset q : Set AllowableMonomial)) := rfl

/-- Every basis element $\lambda_m$ with $m \in \mathrm{reducedAllowableFinset}\, q$ lies in
`reducedLambdaSubmodule q`. -/
theorem lambdaBasis_mem_reducedLambdaSubmodule {q : ℕ} {m : AllowableMonomial}
    (hm : m ∈ reducedAllowableFinset q) : lambdaBasis m ∈ reducedLambdaSubmodule q :=
  Submodule.subset_span ⟨m, hm, rfl⟩

/-- The $\mathbb{Z}/2$-dimension (`Module.finrank`) of the degree-$q$ reduced lambda subspace
$\tilde{\Lambda}_q$ equals the cardinality of `reducedAllowableFinset q`. -/
@[simp]
theorem finrank_reducedLambdaSubmodule (q : ℕ) :
    Module.finrank (ZMod 2) (reducedLambdaSubmodule q) = (reducedAllowableFinset q).card :=
  finrank_span_lambdaBasis_finset (reducedAllowableFinset q)

/-- Bidegree-$(q, s)$ graded piece $\Lambda^s(n)_q \subseteq \Lambda$ of the $n$-unstable lambda
subspace, spanned over $\mathbb{Z}/2$ by `unstableAllowableFinset n q s`. -/
noncomputable def unstableLambdaSubmodule (n q s : ℕ) : Submodule (ZMod 2) LambdaSpace :=
  Submodule.span (ZMod 2)
    (lambdaBasis '' (unstableAllowableFinset n q s : Set AllowableMonomial))

theorem unstableLambdaSubmodule_def (n q s : ℕ) :
    unstableLambdaSubmodule n q s =
      Submodule.span (ZMod 2)
        (lambdaBasis '' (unstableAllowableFinset n q s : Set AllowableMonomial)) := rfl

/-- The $\mathbb{Z}/2$-dimension (`Module.finrank`) of $\Lambda^s(n)_q$ equals the cardinality of
`unstableAllowableFinset n q s`. -/
@[simp]
theorem finrank_unstableLambdaSubmodule (n q s : ℕ) :
    Module.finrank (ZMod 2) (unstableLambdaSubmodule n q s) =
      (unstableAllowableFinset n q s).card :=
  finrank_span_lambdaBasis_finset (unstableAllowableFinset n q s)

/-! ## 3. Exact Composition Injection and Exponential Combinatorial Bounds -/

/-- Canonical injection mapping a degree-$q$ reduced allowable monomial
$m \in \mathrm{reducedAllowableFinset}\, q$ to the composition of $q$ given by its positive
entries. -/
def reducedAllowableToComposition (q : ℕ) (m : reducedAllowableFinset q) : Composition q where
  blocks := m.1.1
  blocks_pos := by
    have hm := (mem_reducedAllowableFinset_iff.mp m.2).1
    intro i hi
    exact pos_of_mem_of_isAllowableSeq_of_isReduced m.1.2 hm hi
  blocks_sum := (mem_reducedAllowableFinset_iff.mp m.2).2

@[simp, grind =]
theorem reducedAllowableToComposition_blocks (q : ℕ) (m : reducedAllowableFinset q) :
    (reducedAllowableToComposition q m).blocks = m.1.1 := rfl

/-- `reducedAllowableToComposition q` is injective. -/
theorem reducedAllowableToComposition_injective (q : ℕ) :
    Function.Injective (reducedAllowableToComposition q) := by
  intro x y h
  exact Subtype.ext (Subtype.ext (congr_arg Composition.blocks h))

/-- Exact low-degree count ($q = 0$): `#reducedAllowableFinset 0 = 1` (realized by `[]`). -/
@[simp, grind =]
theorem card_reducedAllowableFinset_zero : (reducedAllowableFinset 0).card = 1 := by decide

/-- Exact low-degree count ($q = 1$): `#reducedAllowableFinset 1 = 1` (realized by `[1]`). -/
@[simp, grind =]
theorem card_reducedAllowableFinset_one : (reducedAllowableFinset 1).card = 1 := by decide

/-- Exact low-degree count ($q = 2$): `#reducedAllowableFinset 2 = 2` (`[2]`, `[1, 1]`). -/
@[simp, grind =]
theorem card_reducedAllowableFinset_two : (reducedAllowableFinset 2).card = 2 := by decide

/-- Exact low-degree count ($q = 3$): `#reducedAllowableFinset 3 = 4` (`[3]`, `[2, 1]`, `[1, 2]`,
`[1, 1, 1]`). -/
@[simp, grind =]
theorem card_reducedAllowableFinset_three : (reducedAllowableFinset 3).card = 4 := by decide

/-- Concrete `[Nontrivial]` witness: the degree-$2$ reduced lambda submodule $\tilde{\Lambda}_2$ is
nontrivial ($2$-dimensional over $\mathbb{Z}/2$, with distinct basis elements $\lambda_{[2]}$ and
$\lambda_{[1, 1]}$). -/
instance instNontrivialReducedLambdaSubmoduleTwo : Nontrivial (reducedLambdaSubmodule 2) := by
  refine ⟨⟨lambdaBasis ⟨[2], by decide⟩,
    lambdaBasis_mem_reducedLambdaSubmodule (by decide)⟩, 0, ?_⟩
  intro h
  exact (Finsupp.single_ne_zero.mpr one_ne_zero) (congr_arg Subtype.val h)

/-- Exact composition bound in fixed degree: for every $q \in \mathbb{N}$ (and in particular for
$q \ge 1$), `(reducedAllowableFinset q).card ≤ 2 ^ (q - 1)`. -/
theorem card_reducedAllowableFinset_le_two_pow_pred (q : ℕ) :
    (reducedAllowableFinset q).card ≤ 2 ^ (q - 1) := by
  have hle : Fintype.card (reducedAllowableFinset q) ≤ Fintype.card (Composition q) :=
    Fintype.card_le_of_injective (reducedAllowableToComposition q)
      (reducedAllowableToComposition_injective q)
  rwa [Fintype.card_coe, composition_card] at hle

/-- Uniform power-of-two upper bound in fixed degree: `(reducedAllowableFinset q).card ≤ 2 ^ q` for
all $q \in \mathbb{N}$. -/
theorem card_reducedAllowableFinset_le_two_pow (q : ℕ) :
    (reducedAllowableFinset q).card ≤ 2 ^ q :=
  (card_reducedAllowableFinset_le_two_pow_pred q).trans
    (Nat.pow_le_pow_right (by omega) (Nat.sub_le q 1))

private lemma sum_two_pow_range (q : ℕ) : (∑ t ∈ Finset.range q, 2 ^ t) + 1 = 2 ^ q := by
  induction q with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Nat.add_right_comm, ih, Nat.pow_succ]
    omega

private lemma sum_Icc_two_pow_pred (q : ℕ) :
    ∑ j ∈ Finset.Icc 1 q, 2 ^ (j - 1) = ∑ t ∈ Finset.range q, 2 ^ t := by
  induction q with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih, Finset.sum_range_succ, Nat.add_sub_cancel]

/-- Sharp cumulative reduced dimension bound over positive degrees $1 \le j \le q$:
`∑ j ∈ Finset.Icc 1 q, (reducedAllowableFinset j).card ≤ 2 ^ q - 1`. -/
theorem card_reducedAllowablePosUpTo_le_two_pow_sub_one (q : ℕ) :
    ∑ j ∈ Finset.Icc 1 q, (reducedAllowableFinset j).card ≤ 2 ^ q - 1 := by
  have hsum : ∑ j ∈ Finset.Icc 1 q, (reducedAllowableFinset j).card ≤
      ∑ j ∈ Finset.Icc 1 q, 2 ^ (j - 1) :=
    Finset.sum_le_sum fun j _ ↦ card_reducedAllowableFinset_le_two_pow_pred j
  rw [sum_Icc_two_pow_pred] at hsum
  have hgeom := sum_two_pow_range q
  omega

/-- Cumulative reduced dimension bound over positive degrees $1 \le j \le q$:
`∑ j ∈ Finset.Icc 1 q, (reducedAllowableFinset j).card ≤ 2 ^ q`. -/
theorem card_reducedAllowablePosUpTo_le_two_pow (q : ℕ) :
    ∑ j ∈ Finset.Icc 1 q, (reducedAllowableFinset j).card ≤ 2 ^ q :=
  (card_reducedAllowablePosUpTo_le_two_pow_sub_one q).trans (Nat.sub_le (2 ^ q) 1)

/-- Sharp cumulative reduced dimension bound over all degrees $0 \le j \le q$:
`∑ j ∈ Finset.range (q + 1), (reducedAllowableFinset j).card ≤ 2 ^ q`. -/
theorem card_reducedAllowableUpTo_le_two_pow (q : ℕ) :
    ∑ j ∈ Finset.range (q + 1), (reducedAllowableFinset j).card ≤ 2 ^ q := by
  have hsplit : ∑ j ∈ Finset.range (q + 1), (reducedAllowableFinset j).card =
      (reducedAllowableFinset 0).card + ∑ j ∈ Finset.Icc 1 q, (reducedAllowableFinset j).card := by
    induction q with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, ih, Finset.sum_Icc_succ_top (by omega), Nat.add_assoc]
  rw [hsplit, card_reducedAllowableFinset_zero]
  have hpos := card_reducedAllowablePosUpTo_le_two_pow_sub_one q
  have hpow : 1 ≤ 2 ^ q := Nat.one_le_two_pow
  omega

/-- Degree-$q$ dimension $\sum_{i=0}^q v(i)\, \#\mathcal{M}_{\mathrm{red}}(q - i)$ of the graded
tensor product $V_\ast \otimes \tilde{\Lambda}_\ast$ for a graded dimension function $v : \mathbb{N}
\to \mathbb{N}$. -/
def gradedTensorDim (v : ℕ → ℕ) (q : ℕ) : ℕ :=
  ∑ i ∈ Finset.range (q + 1), v i * (reducedAllowableFinset (q - i)).card

theorem gradedTensorDim_def (v : ℕ → ℕ) (q : ℕ) :
    gradedTensorDim v q = ∑ i ∈ Finset.range (q + 1), v i * (reducedAllowableFinset (q - i)).card :=
  rfl

@[simp, grind =]
theorem gradedTensorDim_zero (v : ℕ → ℕ) : gradedTensorDim v 0 = v 0 := by simp [gradedTensorDim]

/-- Cumulative dimension $\sum_{m=0}^q \mathrm{gradedTensorDim}(v, m)$ up to homological degree $q$
of the graded tensor product $V_\ast \otimes \tilde{\Lambda}_\ast$. -/
def gradedTensorDimUpTo (v : ℕ → ℕ) (q : ℕ) : ℕ :=
  ∑ m ∈ Finset.range (q + 1), gradedTensorDim v m

theorem gradedTensorDimUpTo_def (v : ℕ → ℕ) (q : ℕ) :
    gradedTensorDimUpTo v q = ∑ m ∈ Finset.range (q + 1), gradedTensorDim v m := rfl

@[simp, grind =]
theorem gradedTensorDimUpTo_zero (v : ℕ → ℕ) : gradedTensorDimUpTo v 0 = v 0 := by
  simp [gradedTensorDimUpTo]

/-- If the total dimension of $V_\ast$ up to degree $q$ satisfies $\sum_{i=0}^q v(i) \le a$, then
the degree-$q$ graded tensor product dimension satisfies `gradedTensorDim v q ≤ a * 2 ^ q`. -/
theorem gradedTensorDim_le_mul_two_pow {v : ℕ → ℕ} {q a : ℕ}
    (hv : ∑ i ∈ Finset.range (q + 1), v i ≤ a) :
    gradedTensorDim v q ≤ a * 2 ^ q := by
  calc
    gradedTensorDim v q
        = ∑ i ∈ Finset.range (q + 1), v i * (reducedAllowableFinset (q - i)).card := rfl
    _ ≤ ∑ i ∈ Finset.range (q + 1), v i * 2 ^ q := by
      refine Finset.sum_le_sum fun i _ ↦ Nat.mul_le_mul_left (v i) ?_
      exact (card_reducedAllowableFinset_le_two_pow (q - i)).trans
        (Nat.pow_le_pow_right (by omega) (Nat.sub_le q i))
    _ = (∑ i ∈ Finset.range (q + 1), v i) * 2 ^ q := (Finset.sum_mul _ _ _).symm
    _ ≤ a * 2 ^ q := Nat.mul_le_mul_right (2 ^ q) hv

private lemma gradedTensorDimUpTo_eq_sum_mul (v : ℕ → ℕ) (q : ℕ) :
    gradedTensorDimUpTo v q =
      ∑ i ∈ Finset.range (q + 1),
        v i * ∑ j ∈ Finset.range (q - i + 1), (reducedAllowableFinset j).card := by
  induction q with
  | zero => simp [gradedTensorDimUpTo]
  | succ n ih =>
    have hG :
        gradedTensorDim v (n + 1) =
          (∑ i ∈ Finset.range (n + 1), v i * (reducedAllowableFinset (n + 1 - i)).card) +
            v (n + 1) := by
      rw [gradedTensorDim_def, Finset.sum_range_succ, Nat.sub_self,
        card_reducedAllowableFinset_zero, Nat.mul_one]
    have hL :
        gradedTensorDimUpTo v (n + 1) =
          (∑ i ∈ Finset.range (n + 1),
              v i * ∑ j ∈ Finset.range (n - i + 1), (reducedAllowableFinset j).card) +
            ((∑ i ∈ Finset.range (n + 1), v i * (reducedAllowableFinset (n + 1 - i)).card) +
              v (n + 1)) := by
      rw [gradedTensorDimUpTo_def, Finset.sum_range_succ, ← gradedTensorDimUpTo_def, ih, hG]
    have hR :
        (∑ i ∈ Finset.range (n + 1 + 1),
            v i * ∑ j ∈ Finset.range (n + 1 - i + 1), (reducedAllowableFinset j).card) =
          (∑ i ∈ Finset.range (n + 1),
              v i * ∑ j ∈ Finset.range (n + 1 - i + 1), (reducedAllowableFinset j).card) +
            v (n + 1) := by
      rw [Finset.sum_range_succ, Nat.sub_self]
      simp
    rw [hL, hR, ← Nat.add_assoc, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi_le : i ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
    have hsub : n + 1 - i = n - i + 1 := by omega
    rw [hsub, ← Nat.mul_add, ← Finset.sum_range_succ]

/-- Sharp cumulative graded tensor product bound: if $\sum_{i=0}^q v(i) \le a$, then
`gradedTensorDimUpTo v q ≤ a * 2 ^ q`. -/
theorem gradedTensorDimUpTo_le_mul_two_pow {v : ℕ → ℕ} {q a : ℕ}
    (hv : ∑ i ∈ Finset.range (q + 1), v i ≤ a) :
    gradedTensorDimUpTo v q ≤ a * 2 ^ q := by
  rw [gradedTensorDimUpTo_eq_sum_mul]
  calc
    (∑ i ∈ Finset.range (q + 1),
        v i * ∑ j ∈ Finset.range (q - i + 1), (reducedAllowableFinset j).card)
        ≤ ∑ i ∈ Finset.range (q + 1), v i * 2 ^ q := by
      refine Finset.sum_le_sum fun i _ ↦ Nat.mul_le_mul_left (v i) ?_
      exact (card_reducedAllowableUpTo_le_two_pow (q - i)).trans
        (Nat.pow_le_pow_right (by omega) (Nat.sub_le q i))
    _ = (∑ i ∈ Finset.range (q + 1), v i) * 2 ^ q := (Finset.sum_mul _ _ _).symm
    _ ≤ a * 2 ^ q := Nat.mul_le_mul_right (2 ^ q) hv

/-- Cumulative graded tensor product bound with factor $2^{q+1}$: if $\sum_{i=0}^q v(i) \le a$, then
`gradedTensorDimUpTo v q ≤ a * 2 ^ (q + 1)`. -/
theorem gradedTensorDimUpTo_le_mul_two_pow_succ {v : ℕ → ℕ} {q a : ℕ}
    (hv : ∑ i ∈ Finset.range (q + 1), v i ≤ a) :
    gradedTensorDimUpTo v q ≤ a * 2 ^ (q + 1) :=
  (gradedTensorDimUpTo_le_mul_two_pow hv).trans
    (Nat.mul_le_mul_left a (Nat.pow_le_pow_right (by omega) (Nat.le_succ q)))

end LambdaAlgebra
