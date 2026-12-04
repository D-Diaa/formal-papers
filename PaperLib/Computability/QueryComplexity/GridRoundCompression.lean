module

public import PaperLib.Computability.QueryComplexity.RandomizedBatchQuery

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.NormNum

/-!
# Multi-Round Padding, Round Compression, and Adaptive Stabilization

This module formalizes multi-round empty-batch padding and empty-batch round compression for
deterministic and randomized batch query algorithms (`QueryComplexity.DetQueryAlg` and
`QueryComplexity.RandQueryAlg`), defines the fully adaptive local search query complexities
$D^{\mathrm{adap}}(G)$, $R^{\mathrm{adap}}_c(G)$, and $R^{\mathrm{adap}}(G)$ at round budget
$t = |V|$, and proves round-budget anti-monotonicity, adaptive stabilization beyond $|V|$ rounds,
universal lower-bound transfer from fully adaptive to round-bounded complexity, and maximum
lower-bound combination:

1. **Multi-round empty-batch padding (`RoundMonotonicityAndCompression`)**:
   Defines $k$-round padding `QueryComplexity.DetQueryAlg.padAdd` and order-preserving padding
   `QueryComplexity.DetQueryAlg.padLe` for $t_1 \le t_2$ (together with its seed-wise randomized
   lift `QueryComplexity.RandQueryAlg.padLe`), proving exact preservation of outputs, query
   counts, local-minimum correctness, worst-case query bounds, expected query costs, success
   probabilities, and success threshold guarantees.
2. **Empty-batch round compression (`RoundMonotonicityAndCompression`)**:
   Defines `QueryComplexity.DetQueryAlg.compressRounds` (and seed-wise
   `QueryComplexity.RandQueryAlg.compressRounds`) to contract empty query batches so that any
   $t$-round algorithm making at most $q$ queries executes faithfully within $q$ rounds, proving
   exact preservation of outputs, query counts, local-minimum correctness, worst-case query bounds,
   expected query costs, and success probabilities whenever $r \le q$.
3. **Fully adaptive complexity, stabilization, and lower-bound combination
   (`AdaptiveComplexityAndStabilization`)**:
   Defines `QueryComplexity.detAdaptiveQueryComplexity` ($D^{\mathrm{adap}}(G) = D^{(|V|)}(G)$),
   `QueryComplexity.randAdaptiveQueryComplexityWithProb`
   ($R^{\mathrm{adap}}_c(G) = R^{(|V|)}_c(G)$), and
   `QueryComplexity.randAdaptiveQueryComplexity` ($R^{\mathrm{adap}}(G) = R^{(|V|)}_{9/10}(G)$),
   and establishes anti-monotonicity in the round budget, universal adaptive lower bounds for all
   $t \ge 1$, stabilization for all $t \ge |V|$, and the maximum combination rule
   $\max(B_k, B_{\mathrm{adap}}) \le R^{(k)}_c(G)$.

## Main definitions

- `QueryComplexity.DetQueryAlg.padAdd`, `QueryComplexity.DetQueryAlg.padLe`,
  `QueryComplexity.RandQueryAlg.padLe`: multi-round empty-batch padding for deterministic and
  randomized batch query algorithms.
- `QueryComplexity.DetQueryAlg.compressRounds`, `QueryComplexity.RandQueryAlg.compressRounds`:
  empty-batch round compression into a target round budget $q$.
- `QueryComplexity.detAdaptiveQueryComplexity`,
  `QueryComplexity.randAdaptiveQueryComplexityWithProb`,
  `QueryComplexity.randAdaptiveQueryComplexity`: fully adaptive local search query complexities
  $D^{\mathrm{adap}}(G)$, $R^{\mathrm{adap}}_c(G)$, and $R^{\mathrm{adap}}(G)$ at $t = |V|$.

## Main results

- `QueryComplexity.DetQueryAlg.run_padLe`, `QueryComplexity.DetQueryAlg.queryCount_padLe`,
  `QueryComplexity.RandQueryAlg.expectedQueryCost_padLe`,
  `QueryComplexity.RandQueryAlg.successProb_padLe`: semantic invariance under multi-round
  empty-batch padding for $t_1 \le t_2$.
- `QueryComplexity.DetQueryAlg.run_compressRounds`,
  `QueryComplexity.DetQueryAlg.queryCount_compressRounds`,
  `QueryComplexity.RandQueryAlg.expectedQueryCost_compressRounds`,
  `QueryComplexity.RandQueryAlg.successProb_compressRounds`: execution preservation under
  empty-batch round compression when $q(A, f) \le q$ or $r \le q$.
- `QueryComplexity.detQueryComplexity_anti_of_le`,
  `QueryComplexity.randQueryComplexityWithProb_anti_of_le`,
  `QueryComplexity.randQueryComplexity_anti_of_le`: anti-monotonicity of $D^{(t)}(G)$,
  $R^{(t)}_c(G)$, and $R^{(t)}(G)$ in the round budget $1 \le t_1 \le t_2$.
- `QueryComplexity.detAdaptiveQueryComplexity_le_detQueryComplexity`,
  `QueryComplexity.detQueryComplexity_eq_detAdaptiveQueryComplexity_of_card_le`,
  `QueryComplexity.randAdaptiveComplexityWithProb_le_randComplexityWithProb`,
  `QueryComplexity.randAdaptiveQueryComplexity_le_randQueryComplexity`,
  `QueryComplexity.randComplexityWithProb_eq_adaptive_of_card_le`,
  `QueryComplexity.randQueryComplexity_eq_randAdaptiveQueryComplexity_of_card_le`: universal
  adaptive lower bounds for $t \ge 1$ and stabilization for all $t \ge |V|$.
- `QueryComplexity.max_le_randQueryComplexityWithProb_of_le`,
  `QueryComplexity.max_le_randQueryComplexity_of_le`: maximum lower-bound combination
  $\max(B_k, B_{\mathrm{adap}}) \le R^{(k)}_c(G)$ and $\max(B_k, B_{\mathrm{adap}}) \le R^{(k)}(G)$.

## Notation

- $\mathrm{pad}_k(A)$ and $\mathrm{pad}_{t_1 \to t_2}(A)$: $k$-round and order-preserving
  empty-batch padding `QueryComplexity.DetQueryAlg.padAdd k A` and
  `QueryComplexity.DetQueryAlg.padLe hle A` (and seed-wise `QueryComplexity.RandQueryAlg.padLe`).
- $\mathcal{C}_{v_0, q}(A)$ and $\mathcal{C}_{v_0, q}(R)$: round compression into $q$ rounds
  `QueryComplexity.DetQueryAlg.compressRounds v₀ q A` and
  `QueryComplexity.RandQueryAlg.compressRounds v₀ q R`.
- $D^{\mathrm{adap}}(G)$, $R^{\mathrm{adap}}_c(G)$, and $R^{\mathrm{adap}}(G)$: fully adaptive
  query complexities `QueryComplexity.detAdaptiveQueryComplexity G`,
  `QueryComplexity.randAdaptiveQueryComplexityWithProb G c`, and
  `QueryComplexity.randAdaptiveQueryComplexity G`.

## Implementation notes

- All constructions and theorems are universe-polymorphic over `V : Type u` and `β : Type v`.
- `QueryComplexity.DetQueryAlg.compressRounds` takes an explicit fallback vertex `v₀ : V` to
  construct `.halt v₀` when a nonempty batch is encountered at round budget `q = 0`; when the
  input algorithm satisfies `A.queryCount f ≤ q`, that fallback branch is provably unreachable.
- `QueryComplexity.randAdaptiveQueryComplexity` is declared as a `noncomputable abbrev` unfolding
  to `randAdaptiveQueryComplexityWithProb G (9 / 10)` so standard-error bounds inherit all
  general-threshold theorems without duplication.

## References

- D. Aldous, "Minimization algorithms and random walk on the $d$-cube", *Annals of Probability*
  11 (1983), no. 2, 403–413.
- S. Aaronson, "Lower bounds for local search by quantum arguments", *SIAM Journal on Computing*
  35 (2006), no. 4, 804–824.
- S. Zhang, "Tight bounds for randomized and quantum local search", *SIAM Journal on Computing*
  39 (2009), no. 3, 948–977.
-/

@[expose] public section

/- Explicit universe variables `u` and `v` parameterize the vertex type `V : Type u` and value type
`β : Type v` of `DetQueryAlg V β t` and `RandQueryAlg V β t` in `Type (max u v)`. -/
universe u v

section RoundMonotonicityAndCompression

namespace QueryComplexity

variable {V : Type u} {β : Type v}

namespace DetQueryAlg

/-- Pad a $t$-round deterministic algorithm with $k$ initial empty-batch rounds. -/
def padAdd : (k : ℕ) → {t : ℕ} → DetQueryAlg V β t → DetQueryAlg V β (t + k)
  | 0, _, A => A
  | k + 1, _, A => (padAdd k A).padSucc

/-- Definitional equality for `QueryComplexity.DetQueryAlg.padAdd`. -/
lemma padAdd_def (k : ℕ) {t : ℕ} (A : DetQueryAlg V β t) :
    A.padAdd k =
      match k with
      | 0 => A
      | k + 1 => (A.padAdd k).padSucc := by
  cases k <;> rfl

/-- Base case of `QueryComplexity.DetQueryAlg.padAdd` at $0$ extra rounds. -/
@[simp, grind =]
lemma padAdd_zero {t : ℕ} (A : DetQueryAlg V β t) :
    A.padAdd 0 = A :=
  rfl

/-- Successor unfolding of `QueryComplexity.DetQueryAlg.padAdd`. -/
@[simp, grind =]
lemma padAdd_succ (k : ℕ) {t : ℕ} (A : DetQueryAlg V β t) :
    A.padAdd (k + 1) = (A.padAdd k).padSucc :=
  rfl

/-- Prepending $k$ empty-batch rounds preserves the deterministic algorithm output. -/
@[simp, grind =]
lemma run_padAdd (k : ℕ) {t : ℕ} (A : DetQueryAlg V β t) (f : V → β) :
    (A.padAdd k).run f = A.run f := by
  induction k with
  | zero => rfl
  | succ k ih => rw [padAdd_succ, run_padSucc, ih]

/-- Prepending $k$ empty-batch rounds preserves the deterministic query count. -/
@[simp, grind =]
lemma queryCount_padAdd (k : ℕ) {t : ℕ} (A : DetQueryAlg V β t) (f : V → β) :
    (A.padAdd k).queryCount f = A.queryCount f := by
  induction k with
  | zero => rfl
  | succ k ih => rw [padAdd_succ, queryCount_padSucc, ih]

/-- Transporting a deterministic algorithm along an equality of round counts preserves its
output. -/
lemma run_eqRec {t₁ t₂ : ℕ} (h : t₁ = t₂) (A : DetQueryAlg V β t₁) (f : V → β) :
    (h ▸ A).run f = A.run f := by
  subst h
  rfl

/-- Transporting a deterministic algorithm along an equality of round counts preserves its query
count. -/
lemma queryCount_eqRec {t₁ t₂ : ℕ} (h : t₁ = t₂) (A : DetQueryAlg V β t₁) (f : V → β) :
    (h ▸ A).queryCount f = A.queryCount f := by
  subst h
  rfl

/-- Pad a $t_1$-round deterministic algorithm to $t_2$ rounds whenever $t_1 \le t_2$. -/
def padLe {t₁ t₂ : ℕ} (hle : t₁ ≤ t₂) (A : DetQueryAlg V β t₁) : DetQueryAlg V β t₂ :=
  Nat.add_sub_of_le hle ▸ A.padAdd (t₂ - t₁)

/-- Definitional equality for `QueryComplexity.DetQueryAlg.padLe`. -/
lemma padLe_def {t₁ t₂ : ℕ} (hle : t₁ ≤ t₂) (A : DetQueryAlg V β t₁) :
    A.padLe hle = (Nat.add_sub_of_le hle ▸ A.padAdd (t₂ - t₁)) :=
  rfl

/-- Multi-round empty-batch padding preserves deterministic algorithm output. -/
@[simp, grind =]
lemma run_padLe {t₁ t₂ : ℕ} (hle : t₁ ≤ t₂) (A : DetQueryAlg V β t₁) (f : V → β) :
    (A.padLe hle).run f = A.run f := by
  rw [padLe_def, run_eqRec, run_padAdd]

/-- Multi-round empty-batch padding preserves deterministic query count. -/
@[simp, grind =]
lemma queryCount_padLe {t₁ t₂ : ℕ} (hle : t₁ ≤ t₂) (A : DetQueryAlg V β t₁) (f : V → β) :
    (A.padLe hle).queryCount f = A.queryCount f := by
  rw [padLe_def, queryCount_eqRec, queryCount_padAdd]

/-- Multi-round empty-batch padding preserves local-minimum correctness on $G$. -/
lemma FindsLocalMin.padLe [Preorder β] {G : SimpleGraph V} {t₁ t₂ : ℕ} (hle : t₁ ≤ t₂)
    {A : DetQueryAlg V β t₁} (hA : A.FindsLocalMin G) :
    (A.padLe hle).FindsLocalMin G := by
  rw [findsLocalMin_iff] at hA ⊢
  intro f
  rw [run_padLe]
  exact hA f

/-- Multi-round empty-batch padding preserves worst-case query bounds. -/
lemma HasQueryBound.padLe {t₁ t₂ q : ℕ} (hle : t₁ ≤ t₂) {A : DetQueryAlg V β t₁}
    (hA : A.HasQueryBound q) :
    (A.padLe hle).HasQueryBound q := by
  rw [hasQueryBound_iff] at hA ⊢
  intro f
  rw [queryCount_padLe]
  exact hA f

/-- Compress a $t$-round deterministic algorithm into $q$ rounds by skipping empty-batch rounds. -/
def compressRounds (v₀ : V) {t : ℕ} (q : ℕ) (A : DetQueryAlg V β t) : DetQueryAlg V β q :=
  match A with
  | .halt out => const out q
  | .query batch next =>
    if h : batch.card = 0 then
      compressRounds v₀ q (next (fun x ↦
        False.elim (Finset.notMem_empty x.1 (Finset.card_eq_zero.mp h ▸ x.2))))
    else
      match q with
      | 0 => .halt v₀
      | q' + 1 => .query batch (fun resp ↦ compressRounds v₀ q' (next resp))

/-- Definitional equality for `QueryComplexity.DetQueryAlg.compressRounds`. -/
lemma compressRounds_def (v₀ : V) {t : ℕ} (q : ℕ) (A : DetQueryAlg V β t) :
    A.compressRounds v₀ q =
      match A with
      | .halt out => const out q
      | .query batch next =>
        if h : batch.card = 0 then
          compressRounds v₀ q (next (fun x ↦
            False.elim (Finset.notMem_empty x.1 (Finset.card_eq_zero.mp h ▸ x.2))))
        else
          match q with
          | 0 => .halt v₀
          | q' + 1 => .query batch (fun resp ↦ compressRounds v₀ q' (next resp)) := by
  cases A <;> rfl

/-- Compressing a $0$-round halting algorithm into $q$ rounds yields `DetQueryAlg.const`. -/
@[simp, grind =]
lemma compressRounds_halt (v₀ out : V) (q : ℕ) :
    (DetQueryAlg.halt (β := β) out).compressRounds v₀ q = const out q :=
  rfl

/-- Unfolding identity for `QueryComplexity.DetQueryAlg.compressRounds` on
`QueryComplexity.DetQueryAlg.query`. -/
lemma compressRounds_query (v₀ : V) {t : ℕ} (q : ℕ) (batch : Finset V)
    (next : (batch → β) → DetQueryAlg V β t) :
    (DetQueryAlg.query batch next).compressRounds v₀ q =
      if h : batch.card = 0 then
        compressRounds v₀ q (next (fun x ↦
          False.elim (Finset.notMem_empty x.1 (Finset.card_eq_zero.mp h ▸ x.2))))
      else
        match q with
        | 0 => .halt v₀
        | q' + 1 => .query batch (fun resp ↦ compressRounds v₀ q' (next resp)) :=
  rfl

private lemma emptyBatchResp_eq {batch : Finset V} (h : batch.card = 0) (f : V → β) :
    (fun x : batch ↦ False.elim (Finset.notMem_empty x.1 (Finset.card_eq_zero.mp h ▸ x.2))) =
      (fun x : batch ↦ f x.1) := by
  ext x
  exact False.elim (Finset.notMem_empty x.1 (Finset.card_eq_zero.mp h ▸ x.2))

/-- Whenever $A.\mathrm{queryCount}(f) \le q$, `QueryComplexity.DetQueryAlg.compressRounds` outputs
$A.\mathrm{run}(f)$. -/
lemma run_compressRounds (v₀ : V) {t q : ℕ} (A : DetQueryAlg V β t) (f : V → β)
    (hq : A.queryCount f ≤ q) : (A.compressRounds v₀ q).run f = A.run f := by
  induction A generalizing q with
  | halt out => rw [compressRounds_halt, run_const, run_halt]
  | query batch next ih =>
    rw [compressRounds_query]
    split_ifs with h
    · rw [emptyBatchResp_eq h f, run_query]
      exact ih (fun x ↦ f x.1) (by simpa [queryCount_query, h] using hq)
    · have hcount : batch.card + (next (fun x ↦ f x.1)).queryCount f ≤ q := by
        simpa only [queryCount_query] using hq
      cases q with
      | zero => omega
      | succ q' =>
        rw [run_query, run_query]
        exact ih (fun x ↦ f x.1) (by omega)

/-- Whenever $A.\mathrm{queryCount}(f) \le q$, `QueryComplexity.DetQueryAlg.compressRounds` issues
$A.\mathrm{queryCount}(f)$ queries. -/
lemma queryCount_compressRounds (v₀ : V) {t q : ℕ} (A : DetQueryAlg V β t) (f : V → β)
    (hq : A.queryCount f ≤ q) : (A.compressRounds v₀ q).queryCount f = A.queryCount f := by
  induction A generalizing q with
  | halt out => rw [compressRounds_halt, queryCount_const, queryCount_halt]
  | query batch next ih =>
    rw [compressRounds_query]
    split_ifs with h
    · rw [emptyBatchResp_eq h f, ih (fun x ↦ f x.1) (by simpa [queryCount_query, h] using hq),
        queryCount_query, h, zero_add]
    · have hcount : batch.card + (next (fun x ↦ f x.1)).queryCount f ≤ q := by
        simpa only [queryCount_query] using hq
      cases q with
      | zero => omega
      | succ q' =>
        rw [queryCount_query, queryCount_query, ih (fun x ↦ f x.1) (by omega)]

/-- Round compression preserves local-minimum correctness whenever the worst-case query bound $r$
satisfies $r \le q$. -/
lemma FindsLocalMin.compressRounds [Preorder β] (v₀ : V) {G : SimpleGraph V} {t r q : ℕ}
    {A : DetQueryAlg V β t} (hmin : A.FindsLocalMin G) (hb : A.HasQueryBound r) (hrq : r ≤ q) :
    (A.compressRounds v₀ q).FindsLocalMin G := by
  rw [findsLocalMin_iff] at hmin ⊢
  rw [hasQueryBound_iff] at hb
  intro f
  rw [run_compressRounds v₀ A f ((hb f).trans hrq)]
  exact hmin f

/-- Round compression preserves worst-case query bound $r$ whenever $r \le q$. -/
lemma HasQueryBound.compressRounds (v₀ : V) {t r q : ℕ} {A : DetQueryAlg V β t}
    (hb : A.HasQueryBound r) (hrq : r ≤ q) :
    (A.compressRounds v₀ q).HasQueryBound r := by
  rw [hasQueryBound_iff] at hb ⊢
  intro f
  rw [queryCount_compressRounds v₀ A f ((hb f).trans hrq)]
  exact hb f

end DetQueryAlg

namespace RandQueryAlg

/-- Pad a $t_1$-round randomized algorithm to $t_2$ rounds whenever $t_1 \le t_2$. -/
@[simps]
def padLe {t₁ t₂ : ℕ} (hle : t₁ ≤ t₂) (R : RandQueryAlg V β t₁) : RandQueryAlg V β t₂ where
  numSeeds := R.numSeeds
  numSeeds_pos := R.numSeeds_pos
  alg := fun s ↦ (R.alg s).padLe hle

/-- Definitional equality for `QueryComplexity.RandQueryAlg.padLe`. -/
lemma padLe_def {t₁ t₂ : ℕ} (hle : t₁ ≤ t₂) (R : RandQueryAlg V β t₁) :
    R.padLe hle = ⟨R.numSeeds, R.numSeeds_pos, fun s ↦ (R.alg s).padLe hle⟩ :=
  rfl

/-- Multi-round empty-batch padding preserves expected query cost. -/
@[simp, grind =]
lemma expectedQueryCost_padLe {t₁ t₂ : ℕ} (hle : t₁ ≤ t₂) (R : RandQueryAlg V β t₁) (f : V → β) :
    (R.padLe hle).expectedQueryCost f = R.expectedQueryCost f := by
  simp [padLe_def, expectedQueryCost_def]

/-- Multi-round empty-batch padding preserves success probability on $G$. -/
@[simp, grind =]
lemma successProb_padLe [Preorder β] (G : SimpleGraph V) {t₁ t₂ : ℕ} (hle : t₁ ≤ t₂)
    (R : RandQueryAlg V β t₁) (f : V → β) :
    (R.padLe hle).successProb G f = R.successProb G f := by
  simp [padLe_def, successProb_def]

/-- Multi-round empty-batch padding preserves `QueryComplexity.RandQueryAlg.SucceedsWithProb`. -/
lemma SucceedsWithProb.padLe [Preorder β] {G : SimpleGraph V} {t₁ t₂ : ℕ} (hle : t₁ ≤ t₂)
    {R : RandQueryAlg V β t₁} {c : ℝ} (hR : R.SucceedsWithProb G c) :
    (R.padLe hle).SucceedsWithProb G c := by
  rw [succeedsWithProb_iff] at hR ⊢
  intro f
  rw [successProb_padLe]
  exact hR f

/-- Multi-round empty-batch padding preserves worst-case query bounds for randomized algorithms. -/
lemma HasQueryBound.padLe {t₁ t₂ q : ℕ} (hle : t₁ ≤ t₂) {R : RandQueryAlg V β t₁}
    (hR : R.HasQueryBound q) :
    (R.padLe hle).HasQueryBound q := by
  rw [hasQueryBound_seed] at hR ⊢
  intro s
  simpa only [padLe_def] using (hR s).padLe hle

/-- Compress a $t$-round randomized algorithm into $q$ rounds by skipping empty-batch rounds. -/
@[simps]
def compressRounds (v₀ : V) (q : ℕ) {t : ℕ} (R : RandQueryAlg V β t) : RandQueryAlg V β q where
  numSeeds := R.numSeeds
  numSeeds_pos := R.numSeeds_pos
  alg := fun s ↦ (R.alg s).compressRounds v₀ q

/-- Definitional equality for `QueryComplexity.RandQueryAlg.compressRounds`. -/
lemma compressRounds_def (v₀ : V) (q : ℕ) {t : ℕ} (R : RandQueryAlg V β t) :
    R.compressRounds v₀ q =
      ⟨R.numSeeds, R.numSeeds_pos, fun s ↦ (R.alg s).compressRounds v₀ q⟩ :=
  rfl

/-- Whenever $R$ has worst-case query bound $r \le q$, `QueryComplexity.RandQueryAlg.compressRounds`
preserves expected query cost on every input $f$. -/
lemma expectedQueryCost_compressRounds (v₀ : V) {t r q : ℕ} {R : RandQueryAlg V β t}
    (hb : R.HasQueryBound r) (hrq : r ≤ q) (f : V → β) :
    (R.compressRounds v₀ q).expectedQueryCost f = R.expectedQueryCost f := by
  rw [hasQueryBound_iff] at hb
  rw [compressRounds_def, expectedQueryCost_mk, expectedQueryCost_def]
  congr 1
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [DetQueryAlg.queryCount_compressRounds v₀ (R.alg s) f ((hb s f).trans hrq)]

/-- Whenever $R$ has worst-case query bound $r \le q$, `QueryComplexity.RandQueryAlg.compressRounds`
preserves success probability on $G$ for every input $f$. -/
lemma successProb_compressRounds [Preorder β] (v₀ : V) (G : SimpleGraph V) {t r q : ℕ}
    {R : RandQueryAlg V β t} (hb : R.HasQueryBound r) (hrq : r ≤ q) (f : V → β) :
    (R.compressRounds v₀ q).successProb G f = R.successProb G f := by
  rw [hasQueryBound_iff] at hb
  rw [compressRounds_def, successProb_mk, successProb_def]
  congr 1
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [DetQueryAlg.run_compressRounds v₀ (R.alg s) f ((hb s f).trans hrq)]

/-- Whenever $R$ has worst-case query bound $r \le q$, `QueryComplexity.RandQueryAlg.compressRounds`
preserves `QueryComplexity.RandQueryAlg.SucceedsWithProb`. -/
lemma SucceedsWithProb.compressRounds [Preorder β] (v₀ : V) {G : SimpleGraph V} {t r q : ℕ}
    {R : RandQueryAlg V β t} {c : ℝ} (hsucc : R.SucceedsWithProb G c) (hb : R.HasQueryBound r)
    (hrq : r ≤ q) :
    (R.compressRounds v₀ q).SucceedsWithProb G c := by
  rw [succeedsWithProb_iff] at hsucc ⊢
  intro f
  rw [successProb_compressRounds v₀ G hb hrq f]
  exact hsucc f

/-- Whenever $R$ has worst-case query bound $r \le q$, `QueryComplexity.RandQueryAlg.compressRounds`
also has worst-case query bound $r$. -/
lemma HasQueryBound.compressRounds (v₀ : V) {t r q : ℕ} {R : RandQueryAlg V β t}
    (hb : R.HasQueryBound r) (hrq : r ≤ q) :
    (R.compressRounds v₀ q).HasQueryBound r := by
  rw [hasQueryBound_seed] at hb ⊢
  intro s
  simpa only [compressRounds_def] using (hb s).compressRounds v₀ hrq

end RandQueryAlg

end QueryComplexity

end RoundMonotonicityAndCompression

section AdaptiveComplexityAndStabilization

namespace QueryComplexity

variable {V : Type u}

/-- The fully adaptive deterministic query complexity $D^{\mathrm{adap}}(G) = D^{(|V|)}(G)$ of
finding a local minimum on a finite graph $G$. -/
noncomputable def detAdaptiveQueryComplexity [Fintype V] (G : SimpleGraph V) : ℕ :=
  detQueryComplexity G (Fintype.card V)

/-- Definitional equality for `QueryComplexity.detAdaptiveQueryComplexity`. -/
lemma detAdaptiveQueryComplexity_def [Fintype V] (G : SimpleGraph V) :
    detAdaptiveQueryComplexity G = detQueryComplexity G (Fintype.card V) :=
  rfl

/-- Fully adaptive randomized query complexity $R^{\mathrm{adap}}_c(G) = R^{(|V|)}_c(G)$. -/
noncomputable def randAdaptiveQueryComplexityWithProb [Fintype V] (G : SimpleGraph V) (c : ℝ) : ℕ :=
  randQueryComplexityWithProb G (Fintype.card V) c

/-- Definitional equality for `QueryComplexity.randAdaptiveQueryComplexityWithProb`. -/
lemma randAdaptiveQueryComplexityWithProb_def [Fintype V] (G : SimpleGraph V) (c : ℝ) :
    randAdaptiveQueryComplexityWithProb G c = randQueryComplexityWithProb G (Fintype.card V) c :=
  rfl

/-- Fully adaptive randomized query complexity $R^{\mathrm{adap}}(G) = R^{(|V|)}_{9/10}(G)$. -/
noncomputable abbrev randAdaptiveQueryComplexity [Fintype V] (G : SimpleGraph V) : ℕ :=
  randAdaptiveQueryComplexityWithProb G (9 / 10)

/-- Definitional equality for `QueryComplexity.randAdaptiveQueryComplexity`. -/
lemma randAdaptiveQueryComplexity_def [Fintype V] (G : SimpleGraph V) :
    randAdaptiveQueryComplexity G = randAdaptiveQueryComplexityWithProb G (9 / 10) :=
  rfl

/-- By definition, `QueryComplexity.randAdaptiveQueryComplexity` equals $R^{(|V|)}(G)$. -/
lemma randAdaptiveQueryComplexity_eq [Fintype V] (G : SimpleGraph V) :
    randAdaptiveQueryComplexity G = randQueryComplexity G (Fintype.card V) :=
  rfl

/-- For a finite nonempty graph $G$ and round budgets $1 \le t_1 \le t_2$, the deterministic query
complexity satisfies $D^{(t_2)}(G) \le D^{(t_1)}(G)$. -/
theorem detQueryComplexity_anti_of_le [Finite V] [Nonempty V] (G : SimpleGraph V) {t₁ t₂ : ℕ}
    (ht₁ : 1 ≤ t₁) (hle : t₁ ≤ t₂) :
    detQueryComplexity G t₂ ≤ detQueryComplexity G t₁ := by
  obtain ⟨A, hmin, hq⟩ := exists_alg_detQueryComplexity G ht₁
  exact detQueryComplexity_le_of_alg (A.padLe hle) (hmin.padLe hle) (hq.padLe hle)

/-- For a finite nonempty graph $G$, round budgets $1 \le t_1 \le t_2$, and success threshold
$c \le 1$, the randomized query complexity satisfies $R^{(t_2)}_c(G) \le R^{(t_1)}_c(G)$. -/
theorem randQueryComplexityWithProb_anti_of_le [Finite V] [Nonempty V] (G : SimpleGraph V)
    {t₁ t₂ : ℕ} (ht₁ : 1 ≤ t₁) (hle : t₁ ≤ t₂) {c : ℝ} (hc : c ≤ 1) :
    randQueryComplexityWithProb G t₂ c ≤ randQueryComplexityWithProb G t₁ c := by
  obtain ⟨R, hsucc, hq⟩ := exists_alg_randComplexity G ht₁ hc
  exact randComplexityWithProb_le_alg (R.padLe hle) (hsucc.padLe hle) (hq.padLe hle)

/-- For a finite nonempty graph $G$ and round budgets $1 \le t_1 \le t_2$, the randomized query
complexity at threshold $9/10$ satisfies $R^{(t_2)}(G) \le R^{(t_1)}(G)$. -/
theorem randQueryComplexity_anti_of_le [Finite V] [Nonempty V] (G : SimpleGraph V) {t₁ t₂ : ℕ}
    (ht₁ : 1 ≤ t₁) (hle : t₁ ≤ t₂) :
    randQueryComplexity G t₂ ≤ randQueryComplexity G t₁ :=
  randQueryComplexityWithProb_anti_of_le G ht₁ hle (by norm_num)

/-- For a finite nonempty graph $G$ and any round budget $t \ge 1$, the fully adaptive
deterministic query complexity satisfies $D^{\mathrm{adap}}(G) \le D^{(t)}(G)$. -/
theorem detAdaptiveQueryComplexity_le_detQueryComplexity [Fintype V] [Nonempty V]
    (G : SimpleGraph V) {t : ℕ} (ht : 1 ≤ t) :
    detAdaptiveQueryComplexity G ≤ detQueryComplexity G t := by
  obtain ⟨v₀⟩ := ‹Nonempty V›
  obtain ⟨A, hmin, hq⟩ := exists_alg_detQueryComplexity G ht
  have hle : detQueryComplexity G t ≤ Fintype.card V := detQueryComplexity_le_card G ht
  rw [detAdaptiveQueryComplexity_def]
  exact detQueryComplexity_le_of_alg (A.compressRounds v₀ (Fintype.card V))
    (hmin.compressRounds v₀ hq hle) (hq.compressRounds v₀ hle)

/-- For a finite nonempty graph $G$ and any round budget $t \ge |V|$, the deterministic query
complexity stabilizes at $D^{(t)}(G) = D^{\mathrm{adap}}(G)$. -/
theorem detQueryComplexity_eq_detAdaptiveQueryComplexity_of_card_le [Fintype V] [Nonempty V]
    (G : SimpleGraph V) {t : ℕ} (ht : Fintype.card V ≤ t) :
    detQueryComplexity G t = detAdaptiveQueryComplexity G := by
  have hcard : 1 ≤ Fintype.card V := Fintype.card_pos
  exact le_antisymm
    (detQueryComplexity_anti_of_le G hcard ht)
    (detAdaptiveQueryComplexity_le_detQueryComplexity G (hcard.trans ht))

/-- For a finite nonempty graph $G$, round budget $t \ge 1$, and success threshold $c \le 1$, the
fully adaptive randomized query complexity satisfies $R^{\mathrm{adap}}_c(G) \le R^{(t)}_c(G)$. -/
theorem randAdaptiveComplexityWithProb_le_randComplexityWithProb [Fintype V] [Nonempty V]
    (G : SimpleGraph V) {t : ℕ} (ht : 1 ≤ t) {c : ℝ} (hc : c ≤ 1) :
    randAdaptiveQueryComplexityWithProb G c ≤ randQueryComplexityWithProb G t c := by
  obtain ⟨v₀⟩ := ‹Nonempty V›
  obtain ⟨R, hsucc, hq⟩ := exists_alg_randComplexity G ht hc
  have hle : randQueryComplexityWithProb G t c ≤ Fintype.card V :=
    randComplexityWithProb_card G ht hc
  rw [randAdaptiveQueryComplexityWithProb_def]
  exact randComplexityWithProb_le_alg (R.compressRounds v₀ (Fintype.card V))
    (hsucc.compressRounds v₀ hq hle) (hq.compressRounds v₀ hle)

/-- For a finite nonempty graph $G$ and any round budget $t \ge 1$, the fully adaptive randomized
query complexity at threshold $9/10$ satisfies $R^{\mathrm{adap}}(G) \le R^{(t)}(G)$. -/
theorem randAdaptiveQueryComplexity_le_randQueryComplexity [Fintype V] [Nonempty V]
    (G : SimpleGraph V) {t : ℕ} (ht : 1 ≤ t) :
    randAdaptiveQueryComplexity G ≤ randQueryComplexity G t := by
  rw [randAdaptiveQueryComplexity_def, randQueryComplexity_def]
  exact randAdaptiveComplexityWithProb_le_randComplexityWithProb G ht (by norm_num)

/-- For a finite nonempty graph $G$, round budget $t \ge |V|$, and success threshold $c \le 1$, the
randomized query complexity stabilizes at $R^{(t)}_c(G) = R^{\mathrm{adap}}_c(G)$. -/
theorem randComplexityWithProb_eq_adaptive_of_card_le [Fintype V] [Nonempty V]
    (G : SimpleGraph V) {t : ℕ} (ht : Fintype.card V ≤ t) {c : ℝ} (hc : c ≤ 1) :
    randQueryComplexityWithProb G t c = randAdaptiveQueryComplexityWithProb G c := by
  have hcard : 1 ≤ Fintype.card V := Fintype.card_pos
  rw [randAdaptiveQueryComplexityWithProb_def]
  exact le_antisymm (randQueryComplexityWithProb_anti_of_le G hcard ht hc)
    (by
      rw [← randAdaptiveQueryComplexityWithProb_def]
      exact randAdaptiveComplexityWithProb_le_randComplexityWithProb G (hcard.trans ht) hc)

/-- For a finite nonempty graph $G$ and any round budget $t \ge |V|$, the randomized query
complexity at threshold $9/10$ stabilizes at $R^{(t)}(G) = R^{\mathrm{adap}}(G)$. -/
theorem randQueryComplexity_eq_randAdaptiveQueryComplexity_of_card_le [Fintype V] [Nonempty V]
    (G : SimpleGraph V) {t : ℕ} (ht : Fintype.card V ≤ t) :
    randQueryComplexity G t = randAdaptiveQueryComplexity G := by
  rw [randAdaptiveQueryComplexity_def, randQueryComplexity_def]
  exact randComplexityWithProb_eq_adaptive_of_card_le G ht (by norm_num)

/-- Let $G$ be a simple graph on a finite nonempty vertex set $V$, let $k \ge 1$, and let $c \le 1$.
If $B_k \le R^{(k)}_c(G)$ and $B_{\mathrm{adap}} \le R^{\mathrm{adap}}_c(G)$, then
$\max(B_k, B_{\mathrm{adap}}) \le R^{(k)}_c(G)$. -/
theorem max_le_randQueryComplexityWithProb_of_le [Fintype V] [Nonempty V] (G : SimpleGraph V)
    {k : ℕ} (hk : 1 ≤ k) {c : ℝ} (hc : c ≤ 1) {Bk Badap : ℝ}
    (hBk : Bk ≤ (randQueryComplexityWithProb G k c : ℝ))
    (hBadap : Badap ≤ (randAdaptiveQueryComplexityWithProb G c : ℝ)) :
    max Bk Badap ≤ (randQueryComplexityWithProb G k c : ℝ) :=
  max_le hBk (hBadap.trans (Nat.cast_le.mpr
    (randAdaptiveComplexityWithProb_le_randComplexityWithProb G hk hc)))

/-- Let $G$ be a simple graph on a finite nonempty vertex set $V$ and let $k \ge 1$. If
$B_k \le R^{(k)}(G)$ and $B_{\mathrm{adap}} \le R^{\mathrm{adap}}(G)$, then
$\max(B_k, B_{\mathrm{adap}}) \le R^{(k)}(G)$. -/
theorem max_le_randQueryComplexity_of_le [Fintype V] [Nonempty V] (G : SimpleGraph V) {k : ℕ}
    (hk : 1 ≤ k) {Bk Badap : ℝ} (hBk : Bk ≤ (randQueryComplexity G k : ℝ))
    (hBadap : Badap ≤ (randAdaptiveQueryComplexity G : ℝ)) :
    max Bk Badap ≤ (randQueryComplexity G k : ℝ) :=
  max_le_randQueryComplexityWithProb_of_le G hk (by norm_num) hBk hBadap

end QueryComplexity

end AdaptiveComplexityAndStabilization
