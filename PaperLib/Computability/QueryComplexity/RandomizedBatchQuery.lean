module

public import PaperLib.Computability.QueryComplexity.BatchQuery

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# Randomized Multi-Round Batch Query Algorithms and Local Search Complexity

This module develops the randomized multi-round adaptive parallel (batch) query model for local
search on undirected simple graphs $G = (V, E)$, uniform distributional success probability and
query cost over finite oracle families $F : \iota \to (V \to \beta)$, and the randomized $t$-round
local search query complexities $R^{(t)}_c(G)$ and $R^{(t)}(G) = R^{(t)}_{9/10}(G)$:

1. **Local-minimum indicators and deterministic distributional averages**: the $\{0, 1\}$-valued
   indicator `QueryComplexity.localMinIndicator` of local minimality on $G$, together with the
   uniform distributional average success probability
   `QueryComplexity.DetQueryAlg.avgSuccessProb` and average query cost
   `QueryComplexity.DetQueryAlg.avgQueryCost` of a deterministic $t$-round algorithm
   `QueryComplexity.DetQueryAlg` over a finite input family $F$.
2. **Randomized $t$-round batch query algorithms**: `QueryComplexity.RandQueryAlg`, modeled as a
   uniform probability distribution over a finite nonempty seed space `Fin numSeeds` indexing a
   family of deterministic $t$-round algorithms, equipped with single-seed deterministic embedding
   `QueryComplexity.RandQueryAlg.ofDet`, empty-round prefix padding
   `QueryComplexity.RandQueryAlg.padSucc`, worst-case query bounds
   `QueryComplexity.RandQueryAlg.HasQueryBound`, expected query cost
   `QueryComplexity.RandQueryAlg.expectedQueryCost`, success probability
   `QueryComplexity.RandQueryAlg.successProb`, and uniform success threshold guarantees
   `QueryComplexity.RandQueryAlg.SucceedsWithProb`, together with concrete separation witnesses on
   `Fin 3`.
3. **Randomized $t$-round local search query complexity**:
   `QueryComplexity.randQueryComplexityWithProb` ($R^{(t)}_c(G)$) and
   `QueryComplexity.randQueryComplexity` ($R^{(t)}(G)$), together with
   deterministic and cardinality upper bounds, existence of optimal randomized algorithms,
   anti-monotonicity in the round budget $t$, monotonicity in the success threshold $c$, and
   vanishing complexity on subsingleton graphs.

## Main definitions

- `QueryComplexity.localMinIndicator`: real-valued $\{0, 1\}$-indicator $I_G(f, v)$ of whether
  $v \in V$ is a local minimum of $f : V \to \beta$ on $G$.
- `QueryComplexity.DetQueryAlg.avgSuccessProb`, `QueryComplexity.DetQueryAlg.avgQueryCost`:
  uniform distributional average success probability $\overline{p}_{\mathrm{succ}}(G, A, F)$ and
  average query cost $\overline{q}(A, F)$ of a deterministic $t$-round algorithm $A$ over a finite
  family $F : \iota \to (V \to \beta)$.
- `QueryComplexity.RandQueryAlg`, `QueryComplexity.RandQueryAlg.ofDet`,
  `QueryComplexity.RandQueryAlg.padSucc`: randomized $t$-round batch query algorithms over a
  finite nonempty seed space, single-seed deterministic embeddings, and initial empty-round
  padding.
- `QueryComplexity.RandQueryAlg.HasQueryBound`, `QueryComplexity.RandQueryAlg.expectedQueryCost`,
  `QueryComplexity.RandQueryAlg.successProb`, `QueryComplexity.RandQueryAlg.SucceedsWithProb`:
  worst-case query bound across seeds and inputs, expected query cost $\mathbb{E}[q(R, f)]$,
  success probability $p_{\mathrm{succ}}(G, R, f)$, and uniform threshold guarantee
  $p_{\mathrm{succ}}(G, R, f) \ge c$.
- `QueryComplexity.randQueryComplexityWithProb`, `QueryComplexity.randQueryComplexity`: randomized
  $t$-round local search query complexity $R^{(t)}_c(G)$ at threshold $c$ and standard randomized
  $t$-round local search complexity $R^{(t)}(G) := R^{(t)}_{9/10}(G)$.

## Main results

- `QueryComplexity.DetQueryAlg.avgSuccessProb_eq`, `QueryComplexity.DetQueryAlg.avgSuccess_le_one`,
  `QueryComplexity.DetQueryAlg.avgSuccess_eq_one`, `QueryComplexity.DetQueryAlg.avgQueryCost_le`:
  normalized filter-cardinality characterization and $[0, 1]$ / query-bound estimates for
  deterministic distributional averages.
- `QueryComplexity.RandQueryAlg.hasQueryBound_fin3`,
  `QueryComplexity.RandQueryAlg.not_hasQueryBound_zero`,
  `QueryComplexity.RandQueryAlg.succeedsWithProb_fin3`,
  `QueryComplexity.RandQueryAlg.not_succeedsWithProb_zero`: non-vacuity and non-tautology
  separation witnesses on `Fin 3` and the complete graph `⊤ : SimpleGraph (Fin 3)`.
- `QueryComplexity.randComplexityWithProb_le_det`, `QueryComplexity.randQueryComplexity_le_det`,
  `QueryComplexity.randComplexityWithProb_card`, `QueryComplexity.randQueryComplexity_le_card`:
  upper bounds $R^{(t)}_c(G) \le D^{(t)}(G) \le |V|$ and $R^{(t)}(G) \le D^{(t)}(G) \le |V|$
  for $t \ge 1$ and $c \le 1$ on finite nonempty graphs.
- `QueryComplexity.exists_alg_randComplexity`: attainment of an optimal randomized $t$-round
  algorithm achieving $R^{(t)}_c(G)$ whenever $V$ is finite and nonempty, $t \ge 1$, and $c \le 1$.
- `QueryComplexity.randComplexityWithProb_anti`, `QueryComplexity.randQueryComplexity_anti`,
  `QueryComplexity.randComplexityWithProb_mono`,
  `QueryComplexity.randQueryComplexityWithProb_eq_zero_of_subsingleton`: round-budget
  anti-monotonicity ($R^{(t+1)}_c(G) \le R^{(t)}_c(G)$), threshold monotonicity
  ($R^{(t)}_{c_1}(G) \le R^{(t)}_{c_2}(G)$ for $c_1 \le c_2 \le 1$), and $R^{(t)}_c(G) = 0$ on
  subsingleton graphs.

## Notation

- $G = (V, E)$: undirected simple graph (`SimpleGraph V`), with edgeless graph $\bot$.
- $I_G(f, v)$: local-minimum indicator `QueryComplexity.localMinIndicator G f v`.
- $\overline{p}_{\mathrm{succ}}(G, A, F)$, $\overline{q}(A, F)$: uniform distributional success
  probability and query cost of $A$ over $F : \iota \to (V \to \beta)$.
- $\mathcal{A}_{\mathrm{det}}^{(t)}(V, \beta)$, $\mathcal{A}_{\mathrm{rand}}^{(t)}(V, \beta)$:
  deterministic and randomized $t$-round batch query algorithms (`DetQueryAlg V β t` and
  `RandQueryAlg V β t`).
- $R_{\mathrm{det}}(A)$, $\mathrm{pad}(R)$: deterministic embedding `RandQueryAlg.ofDet A` and
  initial empty-round padding `RandQueryAlg.padSucc R`.
- $R^{(t)}_c(G)$, $R^{(t)}(G)$: randomized $t$-round local search query complexity
  `randQueryComplexityWithProb G t c` and `randQueryComplexity G t` ($c = 9/10$).

## Implementation notes

- `QueryComplexity.RandQueryAlg V β t` lives in `Type (max u v)` for `V : Type u` and `β : Type v`
  and packages a positive seed count `numSeeds : ℕ` (`0 < numSeeds`) together with a family
  `alg : Fin numSeeds → DetQueryAlg V β t` representing the uniform distribution over seeds.
- `QueryComplexity.localMinIndicator` uses `Classical.propDecidable` internally so it requires no
  decidability typeclass arguments, while `QueryComplexity.localMinIndicator_eq_ite` bridges to
  arbitrary `[Decidable (IsLocalMin G f v)]` instances.
- Division by `(Fintype.card ι : ℝ)` in `avgSuccessProb` and `avgQueryCost` uses standard Lean real
  division (evaluating to `0` when `IsEmpty ι`), and `sInf` on `ℕ` in `randQueryComplexityWithProb`
  uses the standard Lean convention `sInf ∅ = 0` when the feasible set is empty.

## References

- A. C.-C. Yao, *Probabilistic computations: Toward a unified measure of complexity*, Proceedings of
  the 18th Annual Symposium on Foundations of Computer Science (FOCS 1977), pp. 222–227.
- S. Aaronson, *Lower bounds for local search by quantum arguments*, SIAM Journal on Computing 35
  (2006), no. 4, pp. 804–824.
- S. Zhang, *Tight bounds for randomized and quantum local search*, SIAM Journal on Computing 39
  (2009), no. 3, pp. 948–977.
-/

@[expose] public section

/- `RandQueryAlg V β t` lives in `Type (max u v)` because it bundles a family of deterministic
algorithms `DetQueryAlg V β t` indexed by `Fin numSeeds`. -/
universe u v

section LocalMinIndicator

namespace QueryComplexity

variable {V β : Type*}

/-- Real-valued $\{0, 1\}$-indicator of whether $v \in V$ is a local minimum of $f$ on $G$. -/
noncomputable def localMinIndicator [Preorder β] (G : SimpleGraph V) (f : V → β) (v : V) : ℝ := by
  classical exact if IsLocalMin G f v then 1 else 0

/-- Definitional equality for `QueryComplexity.localMinIndicator`. -/
lemma localMinIndicator_def [Preorder β] (G : SimpleGraph V) (f : V → β) (v : V) :
    localMinIndicator G f v =
      have := Classical.propDecidable (IsLocalMin G f v)
      if IsLocalMin G f v then 1 else 0 :=
  rfl

/-- Given any decidability witness for `QueryComplexity.IsLocalMin`,
`QueryComplexity.localMinIndicator` agrees with the corresponding `if-then-else` expression. -/
lemma localMinIndicator_eq_ite [Preorder β] (G : SimpleGraph V) (f : V → β) (v : V)
    [Decidable (IsLocalMin G f v)] :
    localMinIndicator G f v = if IsLocalMin G f v then 1 else 0 := by
  rw [localMinIndicator_def]
  split_ifs <;> rfl

/-- When $v$ is a local minimum of $f$ on $G$, `QueryComplexity.localMinIndicator` evaluates to
$1$. -/
lemma localMinIndicator_of_min [Preorder β] {G : SimpleGraph V} {f : V → β} {v : V}
    (h : IsLocalMin G f v) : localMinIndicator G f v = 1 := by
  rw [localMinIndicator_def]
  simp only [h, ↓reduceIte]

/-- When $v$ is not a local minimum of $f$ on $G$, `QueryComplexity.localMinIndicator` evaluates
to $0$. -/
lemma localMinIndicator_of_not_min [Preorder β] {G : SimpleGraph V} {f : V → β} {v : V}
    (h : ¬ IsLocalMin G f v) : localMinIndicator G f v = 0 := by
  rw [localMinIndicator_def]
  simp only [h, ↓reduceIte]

/-- On a constant function, `QueryComplexity.localMinIndicator` evaluates to $1$ at every vertex. -/
@[simp]
lemma localMinIndicator_const [Preorder β] (G : SimpleGraph V) (b : β) (v : V) :
    localMinIndicator G (fun _ ↦ b) v = 1 :=
  localMinIndicator_of_min (isLocalMin_const G b v)

/-- On the empty graph $\bot$, `QueryComplexity.localMinIndicator` evaluates to $1$ at every
vertex. -/
@[simp, grind =]
lemma localMinIndicator_bot [Preorder β] (f : V → β) (v : V) :
    localMinIndicator (⊥ : SimpleGraph V) f v = 1 :=
  localMinIndicator_of_min (isLocalMin_bot f v)

/-- The local-minimum indicator is always non-negative. -/
lemma localMinIndicator_nonneg [Preorder β] (G : SimpleGraph V) (f : V → β) (v : V) :
    0 ≤ localMinIndicator G f v := by
  rw [localMinIndicator_def]
  split_ifs <;> norm_num

/-- The local-minimum indicator is always at most $1$. -/
lemma localMinIndicator_le_one [Preorder β] (G : SimpleGraph V) (f : V → β) (v : V) :
    localMinIndicator G f v ≤ 1 := by
  rw [localMinIndicator_def]
  split_ifs <;> norm_num

end QueryComplexity

end LocalMinIndicator

section DistributionalAverages

namespace QueryComplexity.DetQueryAlg

variable {V : Type u} {β : Type v} {ι : Type*} [Fintype ι] {t : ℕ}

/-- Average success probability of a deterministic $t$-round algorithm $A$ when the input function
is drawn uniformly from a finite family $F : \iota \to (V \to \beta)$. -/
noncomputable def avgSuccessProb [Preorder β] (G : SimpleGraph V) (A : DetQueryAlg V β t)
    (F : ι → (V → β)) : ℝ :=
  (∑ z : ι, localMinIndicator G (F z) (A.run (F z))) / (Fintype.card ι : ℝ)

/-- Definitional equality for `QueryComplexity.DetQueryAlg.avgSuccessProb`. -/
lemma avgSuccessProb_def [Preorder β] (G : SimpleGraph V) (A : DetQueryAlg V β t)
    (F : ι → (V → β)) :
    A.avgSuccessProb G F =
      (∑ z : ι, localMinIndicator G (F z) (A.run (F z))) / (Fintype.card ι : ℝ) :=
  rfl

/-- Expression for `QueryComplexity.DetQueryAlg.avgSuccessProb` as the normalized cardinality of
the filter of inputs on which $A$ outputs a local minimum. -/
lemma avgSuccessProb_eq [Preorder β] (G : SimpleGraph V)
    (A : DetQueryAlg V β t) (F : ι → (V → β))
    [DecidablePred (fun z : ι ↦ IsLocalMin G (F z) (A.run (F z)))] :
    A.avgSuccessProb G F =
      ((Finset.univ.filter (fun z : ι ↦ IsLocalMin G (F z) (A.run (F z)))).card : ℝ) /
        (Fintype.card ι : ℝ) := by
  rw [avgSuccessProb_def, Finset.natCast_card_filter]
  congr 1
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  rw [localMinIndicator_eq_ite]

/-- The average success probability of a deterministic algorithm over $F$ is non-negative. -/
lemma avgSuccess_nonneg [Preorder β] (G : SimpleGraph V) (A : DetQueryAlg V β t)
    (F : ι → (V → β)) : 0 ≤ A.avgSuccessProb G F := by
  rw [avgSuccessProb_def]
  exact div_nonneg (Finset.sum_nonneg fun z _ ↦ localMinIndicator_nonneg G (F z) _)
    (Nat.cast_nonneg _)

/-- On a nonempty index type $\iota$, the average success probability of a deterministic algorithm
over $F$ is at most $1$. -/
lemma avgSuccess_le_one [Preorder β] [Nonempty ι] (G : SimpleGraph V)
    (A : DetQueryAlg V β t) (F : ι → (V → β)) : A.avgSuccessProb G F ≤ 1 := by
  rw [avgSuccessProb_def]
  have hcard : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  rw [div_le_iff₀ hcard]
  calc
    ∑ z : ι, localMinIndicator G (F z) (A.run (F z)) ≤ ∑ _z : ι, (1 : ℝ) :=
      Finset.sum_le_sum fun z _ ↦ localMinIndicator_le_one G (F z) _
    _ = 1 * (Fintype.card ι : ℝ) := by simp

/-- If $A$ finds a local minimum on $G$ for every input, then its average success probability over
any nonempty family $F$ equals $1$. -/
lemma avgSuccess_eq_one [Preorder β] [Nonempty ι] {G : SimpleGraph V}
    {A : DetQueryAlg V β t} (hA : A.FindsLocalMin G) (F : ι → (V → β)) :
    A.avgSuccessProb G F = 1 := by
  rw [avgSuccessProb_def]
  have hne : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hsum : ∑ z : ι, localMinIndicator G (F z) (A.run (F z)) = (Fintype.card ι : ℝ) := by
    calc
      ∑ z : ι, localMinIndicator G (F z) (A.run (F z)) = ∑ _z : ι, (1 : ℝ) :=
        Finset.sum_congr rfl fun z _ ↦ localMinIndicator_of_min (A.findsLocalMin_iff.mp hA (F z))
      _ = (Fintype.card ι : ℝ) := by simp
  rw [hsum, div_self hne]

/-- Padding a deterministic algorithm with an initial empty round preserves its average success
probability. -/
@[simp, grind =]
lemma avgSuccessProb_padSucc [Preorder β] (G : SimpleGraph V) (A : DetQueryAlg V β t)
    (F : ι → (V → β)) :
    A.padSucc.avgSuccessProb G F = A.avgSuccessProb G F := by
  simp only [avgSuccessProb_def, run_padSucc]

/-- Over an empty index type $\iota$, `QueryComplexity.DetQueryAlg.avgSuccessProb` evaluates to
$0$. -/
@[simp, grind =]
lemma avgSuccessProb_isEmpty [Preorder β] [IsEmpty ι] (G : SimpleGraph V) (A : DetQueryAlg V β t)
    (F : ι → (V → β)) :
    A.avgSuccessProb G F = 0 := by
  simp [avgSuccessProb_def]

/-- Average query cost of a deterministic $t$-round algorithm $A$ when the input function is drawn
uniformly from a finite family $F : \iota \to (V \to \beta)$. -/
noncomputable def avgQueryCost (A : DetQueryAlg V β t) (F : ι → (V → β)) : ℝ :=
  (∑ z : ι, (A.queryCount (F z) : ℝ)) / (Fintype.card ι : ℝ)

/-- Definitional equality for `QueryComplexity.DetQueryAlg.avgQueryCost`. -/
lemma avgQueryCost_def (A : DetQueryAlg V β t) (F : ι → (V → β)) :
    A.avgQueryCost F = (∑ z : ι, (A.queryCount (F z) : ℝ)) / (Fintype.card ι : ℝ) :=
  rfl

/-- The average query cost of a deterministic algorithm over $F$ is non-negative. -/
lemma avgCost_nonneg (A : DetQueryAlg V β t) (F : ι → (V → β)) :
    0 ≤ A.avgQueryCost F := by
  rw [avgQueryCost_def]
  exact div_nonneg (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _) (Nat.cast_nonneg _)

/-- If a deterministic algorithm $A$ has worst-case query bound $q$ on a nonempty family $F$, then
its average query cost over $F$ is at most $q$. -/
lemma avgQueryCost_le [Nonempty ι] {q : ℕ} {A : DetQueryAlg V β t}
    (hq : A.HasQueryBound q) (F : ι → (V → β)) : A.avgQueryCost F ≤ q := by
  rw [avgQueryCost_def]
  have hcard : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  rw [div_le_iff₀ hcard]
  calc
    ∑ z : ι, (A.queryCount (F z) : ℝ) ≤ ∑ _z : ι, (q : ℝ) :=
      Finset.sum_le_sum fun z _ ↦ Nat.cast_le.mpr (A.hasQueryBound_iff.mp hq (F z))
    _ = (q : ℝ) * (Fintype.card ι : ℝ) := by simp [mul_comm]

/-- Padding a deterministic algorithm with an initial empty round preserves its average query
cost. -/
@[simp, grind =]
lemma avgQueryCost_padSucc (A : DetQueryAlg V β t) (F : ι → (V → β)) :
    A.padSucc.avgQueryCost F = A.avgQueryCost F := by
  simp only [avgQueryCost_def, queryCount_padSucc]

/-- A halting deterministic algorithm has average query cost $0$. -/
@[simp, grind =]
lemma avgQueryCost_halt (out : V) (F : ι → (V → β)) :
    (DetQueryAlg.halt (β := β) out).avgQueryCost F = 0 := by
  simp [avgQueryCost_def]

/-- A constant empty-batch deterministic algorithm has average query cost $0$. -/
@[simp, grind =]
lemma avgQueryCost_const (out : V) (t : ℕ) (F : ι → (V → β)) :
    (DetQueryAlg.const (β := β) out t).avgQueryCost F = 0 := by
  simp [avgQueryCost_def]

/-- Over an empty index type $\iota$, `QueryComplexity.DetQueryAlg.avgQueryCost` evaluates to
$0$. -/
@[simp, grind =]
lemma avgQueryCost_isEmpty [IsEmpty ι] (A : DetQueryAlg V β t) (F : ι → (V → β)) :
    A.avgQueryCost F = 0 := by
  simp [avgQueryCost_def]

end QueryComplexity.DetQueryAlg

end DistributionalAverages

section RandQueryAlg

namespace QueryComplexity

/-- A randomized $t$-round query algorithm on vertex type $V$ and value type $\beta$, modeled as a
uniform probability distribution over a finite nonempty family of deterministic $t$-round query
algorithms indexed by a finite seed space. -/
@[ext]
structure RandQueryAlg (V : Type u) (β : Type v) (t : ℕ) : Type (max u v) where
  /-- Number of random seeds in the finite sample space. -/
  numSeeds : ℕ
  /-- The sample space of random seeds is nonempty. -/
  numSeeds_pos : 0 < numSeeds
  /-- The deterministic $t$-round algorithm executed for each random seed. -/
  alg : Fin numSeeds → DetQueryAlg V β t

namespace RandQueryAlg

variable {V : Type u} {β : Type v} {t : ℕ}

/-- View a deterministic $t$-round algorithm as a randomized $t$-round algorithm with a single
seed. -/
@[simps]
def ofDet (A : DetQueryAlg V β t) : RandQueryAlg V β t where
  numSeeds := 1
  numSeeds_pos := Nat.zero_lt_one
  alg := fun _ ↦ A

/-- Definitional equality for `QueryComplexity.RandQueryAlg.ofDet`. -/
lemma ofDet_def (A : DetQueryAlg V β t) :
    ofDet A = ⟨1, Nat.zero_lt_one, fun _ ↦ A⟩ :=
  rfl

/-- Pad each seed algorithm of $R$ with an initial empty round to obtain a $(t + 1)$-round
randomized algorithm. -/
@[simps]
def padSucc (R : RandQueryAlg V β t) : RandQueryAlg V β (t + 1) where
  numSeeds := R.numSeeds
  numSeeds_pos := R.numSeeds_pos
  alg := fun s ↦ (R.alg s).padSucc

/-- Definitional equality for `QueryComplexity.RandQueryAlg.padSucc`. -/
lemma padSucc_def (R : RandQueryAlg V β t) :
    R.padSucc = ⟨R.numSeeds, R.numSeeds_pos, fun s ↦ (R.alg s).padSucc⟩ :=
  rfl

/-- The number of random seeds of $R$, cast to $\mathbb{R}$, is strictly positive. -/
lemma cast_seeds_pos (R : RandQueryAlg V β t) : (0 : ℝ) < (R.numSeeds : ℝ) :=
  Nat.cast_pos.mpr R.numSeeds_pos

/-- The number of random seeds of $R$, cast to $\mathbb{R}$, is nonzero. -/
lemma cast_seeds_ne (R : RandQueryAlg V β t) : (R.numSeeds : ℝ) ≠ 0 :=
  R.cast_seeds_pos.ne'

/-- The finite seed space $\mathrm{Fin}(R.\mathrm{numSeeds})$ of $R$ is nonempty. -/
lemma nonempty_seeds (R : RandQueryAlg V β t) : Nonempty (Fin R.numSeeds) :=
  ⟨⟨0, R.numSeeds_pos⟩⟩

attribute [local instance] nonempty_seeds

/-- A randomized $t$-round algorithm $R$ has worst-case query bound $q$ if every seed algorithm
makes at most $q$ queries on every input $f : V \to \beta$. -/
def HasQueryBound (R : RandQueryAlg V β t) (q : ℕ) : Prop :=
  ∀ (s : Fin R.numSeeds) (f : V → β), (R.alg s).queryCount f ≤ q

/-- Definitional equality for `QueryComplexity.RandQueryAlg.HasQueryBound`. -/
lemma hasQueryBound_def (R : RandQueryAlg V β t) (q : ℕ) :
    R.HasQueryBound q = ∀ (s : Fin R.numSeeds) (f : V → β), (R.alg s).queryCount f ≤ q :=
  rfl

/-- Unfolding characterization of `QueryComplexity.RandQueryAlg.HasQueryBound`. -/
@[simp, grind =]
lemma hasQueryBound_iff {R : RandQueryAlg V β t} {q : ℕ} :
    R.HasQueryBound q ↔ ∀ (s : Fin R.numSeeds) (f : V → β), (R.alg s).queryCount f ≤ q :=
  Iff.rfl

/-- `QueryComplexity.RandQueryAlg.HasQueryBound` holds if and only if every seed algorithm
satisfies `QueryComplexity.DetQueryAlg.HasQueryBound`. -/
lemma hasQueryBound_seed {R : RandQueryAlg V β t} {q : ℕ} :
    R.HasQueryBound q ↔ ∀ s : Fin R.numSeeds, (R.alg s).HasQueryBound q := by
  simp only [hasQueryBound_iff, DetQueryAlg.hasQueryBound_iff]

/-- Monotonicity of `QueryComplexity.RandQueryAlg.HasQueryBound` in the query bound $q$. -/
lemma HasQueryBound.mono {R : RandQueryAlg V β t} {q₁ q₂ : ℕ} (hq : q₁ ≤ q₂)
    (hR : R.HasQueryBound q₁) : R.HasQueryBound q₂ :=
  fun s f ↦ (hR s f).trans hq

/-- Embedding a deterministic algorithm via `QueryComplexity.RandQueryAlg.ofDet` preserves
`QueryComplexity.RandQueryAlg.HasQueryBound`. -/
lemma hasQueryBound_ofDet {A : DetQueryAlg V β t} {q : ℕ} (hA : A.HasQueryBound q) :
    (ofDet A).HasQueryBound q := by
  rw [hasQueryBound_seed]
  intro s
  simpa only [ofDet_def] using hA

/-- Padding a randomized algorithm with an initial empty round preserves
`QueryComplexity.RandQueryAlg.HasQueryBound`. -/
lemma HasQueryBound.padSucc {R : RandQueryAlg V β t} {q : ℕ}
    (hR : R.HasQueryBound q) : R.padSucc.HasQueryBound q := by
  rw [hasQueryBound_seed] at hR ⊢
  intro s
  exact (hR s).padSucc

/-- Non-vacuity witness: the deterministic embedding of the exhaustive $1$-round algorithm on
$\mathrm{Fin}(3)$ has query bound $3$. -/
lemma hasQueryBound_fin3 :
    (ofDet (DetQueryAlg.exhaustive (V := Fin 3) (β := ℕ) 0)).HasQueryBound 3 :=
  hasQueryBound_ofDet DetQueryAlg.hasQueryBound_exhaustive_fin_three

/-- Non-tautology witness: the deterministic embedding of the exhaustive $1$-round algorithm on
$\mathrm{Fin}(3)$ does not have query bound $0$. -/
lemma not_hasQueryBound_zero :
    ¬ (ofDet (DetQueryAlg.exhaustive (V := Fin 3) (β := ℕ) 0)).HasQueryBound 0 := by
  rw [hasQueryBound_seed]
  push Not
  exact ⟨⟨0, Nat.zero_lt_one⟩, DetQueryAlg.not_hasQueryBound_exhaustive_fin_three_zero⟩

/-- Expected number of queries issued by a randomized $t$-round algorithm $R$ on input
$f : V \to \beta$. -/
noncomputable def expectedQueryCost (R : RandQueryAlg V β t) (f : V → β) : ℝ :=
  (∑ s : Fin R.numSeeds, ((R.alg s).queryCount f : ℝ)) / (R.numSeeds : ℝ)

/-- Definitional equality for `QueryComplexity.RandQueryAlg.expectedQueryCost`. -/
lemma expectedQueryCost_def (R : RandQueryAlg V β t) (f : V → β) :
    R.expectedQueryCost f =
      (∑ s : Fin R.numSeeds, ((R.alg s).queryCount f : ℝ)) / (R.numSeeds : ℝ) :=
  rfl

/-- Constructor evaluation formula for `QueryComplexity.RandQueryAlg.expectedQueryCost`. -/
@[simp, grind =]
lemma expectedQueryCost_mk (m : ℕ) (hm : 0 < m) (alg : Fin m → DetQueryAlg V β t) (f : V → β) :
    (RandQueryAlg.mk m hm alg).expectedQueryCost f =
      (∑ s : Fin m, ((alg s).queryCount f : ℝ)) / (m : ℝ) :=
  rfl

/-- The expected query cost of $R$ on any input $f$ is non-negative. -/
lemma expectedQueryCost_nonneg (R : RandQueryAlg V β t) (f : V → β) :
    0 ≤ R.expectedQueryCost f := by
  rw [expectedQueryCost_def]
  exact div_nonneg (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _) R.cast_seeds_pos.le

/-- If $R$ has worst-case query bound $q$, its expected query cost on any input $f$ is at most
$q$. -/
lemma expectedQueryCost_le {R : RandQueryAlg V β t} {q : ℕ} (hq : R.HasQueryBound q)
    (f : V → β) : R.expectedQueryCost f ≤ q := by
  rw [expectedQueryCost_def, div_le_iff₀ R.cast_seeds_pos]
  calc
    ∑ s : Fin R.numSeeds, ((R.alg s).queryCount f : ℝ) ≤ ∑ _s : Fin R.numSeeds, (q : ℝ) :=
      Finset.sum_le_sum fun s _ ↦ Nat.cast_le.mpr (hq s f)
    _ = (q : ℝ) * (R.numSeeds : ℝ) := by simp [mul_comm]

/-- The expected query cost of `QueryComplexity.RandQueryAlg.ofDet` equals the deterministic query
count of $A$. -/
@[simp, grind =]
lemma expectedQueryCost_ofDet (A : DetQueryAlg V β t) (f : V → β) :
    (ofDet A).expectedQueryCost f = A.queryCount f := by
  simp [ofDet_def]

/-- Padding a randomized algorithm with an initial empty round preserves
`QueryComplexity.RandQueryAlg.expectedQueryCost`. -/
@[simp, grind =]
lemma expectedQueryCost_padSucc (R : RandQueryAlg V β t) (f : V → β) :
    R.padSucc.expectedQueryCost f = R.expectedQueryCost f := by
  simp [padSucc_def, expectedQueryCost_def]

/-- Probability that a randomized $t$-round algorithm $R$ outputs a local minimum of $f$ on $G$. -/
noncomputable def successProb [Preorder β] (G : SimpleGraph V) (R : RandQueryAlg V β t)
    (f : V → β) : ℝ :=
  (∑ s : Fin R.numSeeds, localMinIndicator G f ((R.alg s).run f)) / (R.numSeeds : ℝ)

/-- Definitional equality for `QueryComplexity.RandQueryAlg.successProb`. -/
lemma successProb_def [Preorder β] (G : SimpleGraph V) (R : RandQueryAlg V β t) (f : V → β) :
    R.successProb G f =
      (∑ s : Fin R.numSeeds, localMinIndicator G f ((R.alg s).run f)) / (R.numSeeds : ℝ) :=
  rfl

/-- Constructor evaluation formula for `QueryComplexity.RandQueryAlg.successProb`. -/
@[simp, grind =]
lemma successProb_mk [Preorder β] (G : SimpleGraph V) (m : ℕ) (hm : 0 < m)
    (alg : Fin m → DetQueryAlg V β t) (f : V → β) :
    (RandQueryAlg.mk m hm alg).successProb G f =
      (∑ s : Fin m, localMinIndicator G f ((alg s).run f)) / (m : ℝ) :=
  rfl

/-- Expression for `QueryComplexity.RandQueryAlg.successProb` as the normalized cardinality of the
filter of seeds on which $R$ outputs a local minimum. -/
lemma successProb_eq [Preorder β] (G : SimpleGraph V) (R : RandQueryAlg V β t)
    (f : V → β) [DecidablePred (fun s : Fin R.numSeeds ↦ IsLocalMin G f ((R.alg s).run f))] :
    R.successProb G f =
      ((Finset.univ.filter (fun s : Fin R.numSeeds ↦ IsLocalMin G f ((R.alg s).run f))).card : ℝ) /
        (R.numSeeds : ℝ) := by
  rw [successProb_def, Finset.natCast_card_filter]
  congr 1
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [localMinIndicator_eq_ite]

/-- The success probability of $R$ on any input $f$ is non-negative. -/
lemma successProb_nonneg [Preorder β] (G : SimpleGraph V) (R : RandQueryAlg V β t) (f : V → β) :
    0 ≤ R.successProb G f := by
  rw [successProb_def]
  exact div_nonneg (Finset.sum_nonneg fun _ _ ↦ localMinIndicator_nonneg G f _) R.cast_seeds_pos.le

/-- The success probability of $R$ on any input $f$ is at most $1$. -/
lemma successProb_le [Preorder β] (G : SimpleGraph V) (R : RandQueryAlg V β t) (f : V → β) :
    R.successProb G f ≤ 1 := by
  rw [successProb_def, div_le_iff₀ R.cast_seeds_pos]
  calc
    ∑ s : Fin R.numSeeds, localMinIndicator G f ((R.alg s).run f) ≤
        ∑ _s : Fin R.numSeeds, (1 : ℝ) :=
      Finset.sum_le_sum fun _ _ ↦ localMinIndicator_le_one G f _
    _ = 1 * (R.numSeeds : ℝ) := by simp

/-- The success probability of `QueryComplexity.RandQueryAlg.ofDet` equals the local-minimum
indicator of $A.\mathrm{run}(f)$. -/
@[simp, grind =]
lemma successProb_ofDet [Preorder β] (G : SimpleGraph V) (A : DetQueryAlg V β t) (f : V → β) :
    (ofDet A).successProb G f = localMinIndicator G f (A.run f) := by
  simp [ofDet_def]

/-- Padding a randomized algorithm with an initial empty round preserves
`QueryComplexity.RandQueryAlg.successProb`. -/
@[simp, grind =]
lemma successProb_padSucc [Preorder β] (G : SimpleGraph V) (R : RandQueryAlg V β t) (f : V → β) :
    R.padSucc.successProb G f = R.successProb G f := by
  simp [padSucc_def, successProb_def]

/-- A randomized $t$-round algorithm $R$ succeeds with probability at least $c$ on $G$ if its
success probability on $f$ is at least $c$ for every input function $f : V \to \beta$. -/
def SucceedsWithProb [Preorder β] (G : SimpleGraph V) (R : RandQueryAlg V β t) (c : ℝ) : Prop :=
  ∀ f : V → β, c ≤ R.successProb G f

/-- Definitional equality for `QueryComplexity.RandQueryAlg.SucceedsWithProb`. -/
lemma succeedsWithProb_def [Preorder β] (G : SimpleGraph V) (R : RandQueryAlg V β t)
    (c : ℝ) :
    R.SucceedsWithProb G c = ∀ f : V → β, c ≤ R.successProb G f :=
  rfl

/-- Unfolding characterization of `QueryComplexity.RandQueryAlg.SucceedsWithProb`. -/
@[simp, grind =]
lemma succeedsWithProb_iff [Preorder β] {G : SimpleGraph V} {R : RandQueryAlg V β t} {c : ℝ} :
    R.SucceedsWithProb G c ↔ ∀ f : V → β, c ≤ R.successProb G f :=
  Iff.rfl

/-- Monotonicity of `QueryComplexity.RandQueryAlg.SucceedsWithProb` when lowering the success
threshold $c_1 \le c_2$. -/
lemma SucceedsWithProb.mono [Preorder β] {G : SimpleGraph V} {R : RandQueryAlg V β t}
    {c₁ c₂ : ℝ} (hc : c₁ ≤ c₂) (hR : R.SucceedsWithProb G c₂) :
    R.SucceedsWithProb G c₁ :=
  fun f ↦ hc.trans (hR f)

/-- Padding a randomized algorithm with an initial empty round preserves
`QueryComplexity.RandQueryAlg.SucceedsWithProb`. -/
lemma SucceedsWithProb.padSucc [Preorder β] {G : SimpleGraph V} {R : RandQueryAlg V β t}
    {c : ℝ} (hR : R.SucceedsWithProb G c) : R.padSucc.SucceedsWithProb G c := by
  intro f
  simpa using hR f

/-- If a deterministic algorithm $A$ finds a local minimum on $G$, then
`QueryComplexity.RandQueryAlg.ofDet` succeeds with probability at least $c$ for any $c \le 1$. -/
lemma succeedsWithProb_ofDet [Preorder β] {G : SimpleGraph V} {A : DetQueryAlg V β t}
    (hA : A.FindsLocalMin G) {c : ℝ} (hc : c ≤ 1) :
    (ofDet A).SucceedsWithProb G c := by
  intro f
  have h1 : localMinIndicator G f (A.run f) = 1 :=
    localMinIndicator_of_min (A.findsLocalMin_iff.mp hA f)
  have hprob : (ofDet A).successProb G f = 1 := by simp only [successProb_ofDet, h1]
  linarith

/-- Non-vacuity witness: the deterministic embedding of the exhaustive $1$-round algorithm succeeds
with probability $9/10$ on the complete graph on $\mathrm{Fin}(3)$. -/
lemma succeedsWithProb_fin3 :
    (ofDet (DetQueryAlg.exhaustive (V := Fin 3) (β := ℕ) 0)).SucceedsWithProb
      (⊤ : SimpleGraph (Fin 3)) (9 / 10) :=
  succeedsWithProb_ofDet (DetQueryAlg.findsLocalMin_exhaustive (⊤ : SimpleGraph (Fin 3)) 0)
    (by norm_num)

/-- Non-tautology witness: the deterministic embedding of the $0$-round halting algorithm at vertex
$0 \in \mathrm{Fin}(3)$ does not succeed with probability $9/10$ on the complete graph on
$\mathrm{Fin}(3)$. -/
lemma not_succeedsWithProb_zero :
    ¬ (ofDet (DetQueryAlg.halt (β := ℕ) (0 : Fin 3))).SucceedsWithProb
      (⊤ : SimpleGraph (Fin 3)) (9 / 10) := by
  intro h
  let f : Fin 3 → ℕ := fun v ↦ if v = 0 then 1 else 0
  have hnot : ¬ IsLocalMin (⊤ : SimpleGraph (Fin 3)) f 0 := by
    intro hmin
    have hadj : (⊤ : SimpleGraph (Fin 3)).Adj 0 1 := by decide
    have hle : (1 : ℕ) ≤ 0 := isLocalMin_iff.mp hmin hadj
    exact Nat.not_succ_le_zero 0 hle
  have hzero : localMinIndicator (⊤ : SimpleGraph (Fin 3)) f 0 = 0 :=
    localMinIndicator_of_not_min hnot
  have hge : (9 / 10 : ℝ) ≤ 0 := by
    simpa only [succeedsWithProb_iff, successProb_ofDet, DetQueryAlg.run_halt, hzero] using h f
  linarith

end RandQueryAlg

end QueryComplexity

end RandQueryAlg

section RandomizedQueryComplexity

namespace QueryComplexity

variable {V : Type u}

/-- The randomized $t$-round query complexity of finding a local minimum on $G$ with success
probability at least $c$: the minimum worst-case query bound $q \in \mathbb{N}$ over all randomized
$t$-round algorithms that succeed with probability at least $c$ on every input
$f : V \to \mathbb{R}$. -/
noncomputable def randQueryComplexityWithProb (G : SimpleGraph V) (t : ℕ) (c : ℝ) : ℕ :=
  sInf {q : ℕ | ∃ R : RandQueryAlg V ℝ t, R.SucceedsWithProb G c ∧ R.HasQueryBound q}

/-- Definitional equality for `QueryComplexity.randQueryComplexityWithProb`. -/
lemma randQueryComplexityWithProb_def (G : SimpleGraph V) (t : ℕ) (c : ℝ) :
    randQueryComplexityWithProb G t c =
      sInf {q : ℕ | ∃ R : RandQueryAlg V ℝ t, R.SucceedsWithProb G c ∧ R.HasQueryBound q} :=
  rfl

/-- The randomized $t$-round query complexity of finding a local minimum on $G$ with success
probability at least $9/10$. -/
noncomputable abbrev randQueryComplexity (G : SimpleGraph V) (t : ℕ) : ℕ :=
  randQueryComplexityWithProb G t (9 / 10)

/-- Definitional equality for `QueryComplexity.randQueryComplexity`. -/
lemma randQueryComplexity_def (G : SimpleGraph V) (t : ℕ) :
    randQueryComplexity G t = randQueryComplexityWithProb G t (9 / 10) :=
  rfl

variable {t : ℕ}

/-- Any randomized $t$-round algorithm succeeding with probability at least $c$ and having query
bound $q$ witnesses $R^{(t)}_c(G) \le q$. -/
lemma randComplexityWithProb_le_alg {G : SimpleGraph V} {q : ℕ} {c : ℝ}
    (R : RandQueryAlg V ℝ t) (hsucc : R.SucceedsWithProb G c) (hq : R.HasQueryBound q) :
    randQueryComplexityWithProb G t c ≤ q :=
  Nat.sInf_le ⟨R, hsucc, hq⟩

/-- For $t \ge 1$ and $c \le 1$ on a finite nonempty graph $G$, the randomized query complexity is
at most the deterministic query complexity. -/
lemma randComplexityWithProb_le_det [Finite V] [Nonempty V]
    (G : SimpleGraph V) (ht : 1 ≤ t) {c : ℝ} (hc : c ≤ 1) :
    randQueryComplexityWithProb G t c ≤ detQueryComplexity G t := by
  obtain ⟨A, hmin, hq⟩ := exists_alg_detQueryComplexity G ht
  exact randComplexityWithProb_le_alg (RandQueryAlg.ofDet A)
    (RandQueryAlg.succeedsWithProb_ofDet hmin hc) (RandQueryAlg.hasQueryBound_ofDet hq)

/-- At threshold $c = 9/10$, for $t \ge 1$ on a finite nonempty graph $G$, the randomized query
complexity is at most the deterministic query complexity. -/
lemma randQueryComplexity_le_det [Finite V] [Nonempty V] (G : SimpleGraph V)
    (ht : 1 ≤ t) : randQueryComplexity G t ≤ detQueryComplexity G t :=
  randComplexityWithProb_le_det G ht (by norm_num)

/-- For $t \ge 1$ and $c \le 1$ on a finite nonempty graph $G$, there exists a randomized $t$-round
algorithm succeeding with probability at least $c$ with worst-case query bound $|V|$. -/
lemma exists_randQueryAlg_card [Fintype V] [Nonempty V] (G : SimpleGraph V) (ht : 1 ≤ t)
    {c : ℝ} (hc : c ≤ 1) :
    ∃ R : RandQueryAlg V ℝ t,
      R.SucceedsWithProb G c ∧ R.HasQueryBound (Fintype.card V) := by
  obtain ⟨A, hmin, hq⟩ := exists_detQueryAlg_card G ht
  exact ⟨RandQueryAlg.ofDet A, RandQueryAlg.succeedsWithProb_ofDet hmin hc,
    RandQueryAlg.hasQueryBound_ofDet hq⟩

/-- For $t \ge 1$ and $c \le 1$ on a finite nonempty graph $G$, the randomized $t$-round query
complexity is at most $|V|$. -/
lemma randComplexityWithProb_card [Fintype V] [Nonempty V] (G : SimpleGraph V)
    (ht : 1 ≤ t) {c : ℝ} (hc : c ≤ 1) :
    randQueryComplexityWithProb G t c ≤ Fintype.card V := by
  obtain ⟨R, hsucc, hq⟩ := exists_randQueryAlg_card G ht hc
  exact randComplexityWithProb_le_alg R hsucc hq

/-- For $t \ge 1$ on a finite nonempty graph $G$, $R^{(t)}(G) \le |V|$. -/
lemma randQueryComplexity_le_card [Fintype V] [Nonempty V] (G : SimpleGraph V)
    (ht : 1 ≤ t) : randQueryComplexity G t ≤ Fintype.card V :=
  randComplexityWithProb_card G ht (by norm_num)

/-- For $t \ge 1$ and $c \le 1$ on a finite nonempty graph $G$, there exists an optimal randomized
$t$-round algorithm achieving `QueryComplexity.randQueryComplexityWithProb`. -/
lemma exists_alg_randComplexity [Finite V] [Nonempty V] (G : SimpleGraph V)
    (ht : 1 ≤ t) {c : ℝ} (hc : c ≤ 1) :
    ∃ R : RandQueryAlg V ℝ t,
      R.SucceedsWithProb G c ∧ R.HasQueryBound (randQueryComplexityWithProb G t c) := by
  cases nonempty_fintype V
  have hne : {q : ℕ | ∃ R : RandQueryAlg V ℝ t,
    R.SucceedsWithProb G c ∧ R.HasQueryBound q}.Nonempty :=
    ⟨Fintype.card V, exists_randQueryAlg_card G ht hc⟩
  exact Nat.sInf_mem hne

/-- Monotonicity of randomized query complexity in the number of rounds $t \ge 1$ for $c \le 1$. -/
lemma randComplexityWithProb_anti [Finite V] [Nonempty V] (G : SimpleGraph V)
    (ht : 1 ≤ t) {c : ℝ} (hc : c ≤ 1) :
    randQueryComplexityWithProb G (t + 1) c ≤ randQueryComplexityWithProb G t c := by
  obtain ⟨R, hsucc, hq⟩ := exists_alg_randComplexity G ht hc
  exact randComplexityWithProb_le_alg R.padSucc hsucc.padSucc hq.padSucc

/-- Monotonicity of `QueryComplexity.randQueryComplexity` in the number of rounds $t \ge 1$. -/
lemma randQueryComplexity_anti [Finite V] [Nonempty V] (G : SimpleGraph V)
    (ht : 1 ≤ t) : randQueryComplexity G (t + 1) ≤ randQueryComplexity G t :=
  randComplexityWithProb_anti G ht (by norm_num)

/-- Monotonicity of randomized query complexity in the threshold probability
$c_1 \le c_2 \le 1$. -/
lemma randComplexityWithProb_mono [Finite V] [Nonempty V] (G : SimpleGraph V)
    (ht : 1 ≤ t) {c₁ c₂ : ℝ} (hc : c₁ ≤ c₂) (hc₂ : c₂ ≤ 1) :
    randQueryComplexityWithProb G t c₁ ≤ randQueryComplexityWithProb G t c₂ := by
  obtain ⟨R, hsucc, hq⟩ := exists_alg_randComplexity G ht hc₂
  exact randComplexityWithProb_le_alg R (hsucc.mono hc) hq

/-- On a subsingleton nonempty vertex type, the randomized query complexity is $0$ for any $c \le 1$
and any number of rounds $t$. -/
lemma randQueryComplexityWithProb_eq_zero_of_subsingleton [Subsingleton V] [Nonempty V]
    (G : SimpleGraph V) (t : ℕ) {c : ℝ} (hc : c ≤ 1) :
    randQueryComplexityWithProb G t c = 0 := by
  obtain ⟨v₀⟩ := ‹Nonempty V›
  refine Nat.eq_zero_of_le_zero
    (randComplexityWithProb_le_alg (RandQueryAlg.ofDet (DetQueryAlg.const v₀ t)) ?_ ?_)
  · refine RandQueryAlg.succeedsWithProb_ofDet (DetQueryAlg.findsLocalMin_iff.mpr fun f ↦ ?_) hc
    rw [DetQueryAlg.run_const]
    exact isLocalMin_of_subsingleton G f v₀
  · exact RandQueryAlg.hasQueryBound_ofDet (DetQueryAlg.hasQueryBound_const v₀ t)

end QueryComplexity

end RandomizedQueryComplexity
