module

public import Mathlib.Analysis.MeanInequalitiesPow
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Tactic

@[expose] public section

namespace PaperLib.Computability.Circuit.BranchingProgramSegments

open scoped BigOperators

/-!
# Branching Program Segment Decomposition and Higher-Moment Query Bounds

This module formalizes general (non-oblivious) acyclic Boolean branching programs of length `T`
and space `S` (`|V| ≤ 2 ^ S`), the decomposition of their computation paths into `k`
bounded-query segments, and higher-moment / Jensen-type inequalities controlling the distribution
of queried coordinates conditioned on segment boundary state traces.
-/

/-! ## Section 1: General Acyclic Boolean Branching Programs -/

/-- A general (non-oblivious) acyclic Boolean branching program on input variables `ι` and
vertex set `V`. Acyclicity and the length bound `length` are witnessed by a strict topological
potential `rank : V → ℕ` that decreases along every non-sink transition. -/
structure BranchingProgram (ι V : Type*) where
  /-- Initial vertex of every computation path. -/
  start : V
  /-- Indicator of terminal (sink) vertices. -/
  isSink : V → Bool
  /-- Input coordinate queried at a vertex (used when `isSink v = false`). -/
  var : V → ι
  /-- Transition function taking the current vertex and queried Boolean value to the next vertex. -/
  next : V → Bool → V
  /-- Output bit assigned to each vertex (evaluated at termination). -/
  output : V → Bool
  /-- Sinks are absorbing under `next`. -/
  sink_self : ∀ v b, isSink v = true → next v b = v
  /-- Upper bound on the length (number of steps) of every computation path. -/
  length : ℕ
  /-- Topological rank witnessing acyclicity and termination within `length` steps. -/
  rank : V → ℕ
  /-- The initial vertex has rank at most `length`. -/
  rank_start : rank start ≤ length
  /-- Every non-sink transition strictly decreases `rank`. -/
  rank_step : ∀ v b, isSink v = false → rank (next v b) < rank v

namespace BranchingProgram

variable {ι V : Type*}

/-- A branching program uses space at most `S` when its vertex set has cardinality at most `2 ^ S`.
-/
def HasSpace [Fintype V] (_P : BranchingProgram ι V) (S : ℕ) : Prop :=
  Fintype.card V ≤ 2 ^ S

/-- State reached by `P` on input `x` after `t` steps. -/
def stateAt (P : BranchingProgram ι V) (x : ι → Bool) : ℕ → V
  | 0 => P.start
  | t + 1 => P.next (P.stateAt x t) (x (P.var (P.stateAt x t)))

@[simp]
lemma stateAt_zero (P : BranchingProgram ι V) (x : ι → Bool) :
    P.stateAt x 0 = P.start := rfl

@[simp]
lemma stateAt_succ (P : BranchingProgram ι V) (x : ι → Bool) (t : ℕ) :
    P.stateAt x (t + 1) = P.next (P.stateAt x t) (x (P.var (P.stateAt x t))) := rfl

/-- Boolean output computed by `P` on input `x`. -/
def eval (P : BranchingProgram ι V) (x : ι → Bool) : Bool :=
  P.output (P.stateAt x P.length)

/-- Once a computation path reaches a sink, it remains at that sink for all subsequent steps. -/
lemma stateAt_sink_add (P : BranchingProgram ι V) (x : ι → Bool) {t : ℕ}
    (ht : P.isSink (P.stateAt x t) = true) (d : ℕ) :
    P.stateAt x (t + d) = P.stateAt x t := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [← Nat.add_assoc, stateAt_succ, ih, P.sink_self _ _ ht]

/-- Along any prefix of a computation that has not yet reached a sink, the rank plus the elapsed
step count is bounded by `P.rank P.start`. -/
lemma rank_add_le_of_not_sink (P : BranchingProgram ι V) (x : ι → Bool) (t : ℕ)
    (ht : P.isSink (P.stateAt x t) = false) :
    P.rank (P.stateAt x t) + t ≤ P.rank P.start := by
  induction t with
  | zero => simp
  | succ t ih =>
    have ht' : P.isSink (P.stateAt x t) = false := by
      cases h : P.isSink (P.stateAt x t)
      · rfl
      · rw [stateAt_succ, P.sink_self _ _ h] at ht
        simp [h] at ht
    have hstep : P.rank (P.stateAt x (t + 1)) < P.rank (P.stateAt x t) :=
      P.rank_step (P.stateAt x t) (x (P.var (P.stateAt x t))) ht'
    have hih := ih ht'
    omega

/-- Every computation path reaches a sink by step `P.length`. -/
lemma isSink_stateAt_length (P : BranchingProgram ι V) (x : ι → Bool) :
    P.isSink (P.stateAt x P.length) = true := by
  cases h : P.isSink (P.stateAt x P.length) with
  | true => rfl
  | false =>
    have h1 := P.rank_add_le_of_not_sink x P.length h
    have h2 := P.rank_step (P.stateAt x P.length) true h
    have h3 := P.rank_start
    omega

/-- After `P.length` steps, the state of `P` on input `x` is stationary. -/
lemma stateAt_eq_of_ge_length (P : BranchingProgram ι V) (x : ι → Bool) {t : ℕ}
    (ht : P.length ≤ t) :
    P.stateAt x t = P.stateAt x P.length := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le ht
  exact P.stateAt_sink_add x (P.isSink_stateAt_length x) d

/-- Set of input coordinates queried by `P` on input `x` during the half-open time interval
`[a, b)`. -/
def queriedIn [DecidableEq ι] (P : BranchingProgram ι V) (x : ι → Bool) (a b : ℕ) : Finset ι :=
  ((Finset.Ico a b).filter (fun t => !P.isSink (P.stateAt x t))).image
    (fun t => P.var (P.stateAt x t))

/-- Set of all input coordinates queried by `P` on input `x` over the entire computation. -/
def allQueries [DecidableEq ι] (P : BranchingProgram ι V) (x : ι → Bool) : Finset ι :=
  P.queriedIn x 0 P.length

/-- At most `b - a` distinct coordinates are queried during the interval `[a, b)`. -/
lemma card_queriedIn_le [DecidableEq ι] (P : BranchingProgram ι V) (x : ι → Bool) (a b : ℕ) :
    (P.queriedIn x a b).card ≤ b - a := by
  calc
    (P.queriedIn x a b).card
      ≤ ((Finset.Ico a b).filter (fun t => !P.isSink (P.stateAt x t))).card :=
        Finset.card_image_le
    _ ≤ (Finset.Ico a b).card := Finset.card_filter_le _ _
    _ = b - a := Nat.card_Ico a b

/-- Queries over consecutive time intervals compose by set union. -/
lemma queriedIn_union [DecidableEq ι] (P : BranchingProgram ι V) (x : ι → Bool)
    {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) :
    P.queriedIn x a b ∪ P.queriedIn x b c = P.queriedIn x a c := by
  simp only [queriedIn, ← Finset.image_union, ← Finset.filter_union,
    Finset.Ico_union_Ico_eq_Ico hab hbc]

/-- Segment locality: if two inputs reach the same state at step `a` and agree on all coordinates
queried by `x` during `[a, b)`, then they follow the exact same state trajectory on `[a, b]`. -/
lemma stateAt_eq_of_agree_queriedIn [DecidableEq ι] (P : BranchingProgram ι V)
    {x y : ι → Bool} {a b : ℕ}
    (hstart : P.stateAt x a = P.stateAt y a)
    (hagree : ∀ i ∈ P.queriedIn x a b, x i = y i) :
    ∀ t, a ≤ t → t ≤ b → P.stateAt x t = P.stateAt y t := by
  intro t hat htb
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hat
  clear hat
  induction d with
  | zero =>
    simpa using hstart
  | succ d ih =>
    have ih' : P.stateAt x (a + d) = P.stateAt y (a + d) := ih (by omega)
    rw [← Nat.add_assoc, stateAt_succ, stateAt_succ, ih']
    cases hsink : P.isSink (P.stateAt y (a + d)) with
    | true =>
      rw [P.sink_self _ _ hsink, P.sink_self _ _ hsink]
    | false =>
      have hmem : P.var (P.stateAt x (a + d)) ∈ P.queriedIn x a b := by
        simp only [queriedIn, Finset.mem_image, Finset.mem_filter, Finset.mem_Ico]
        refine ⟨a + d, ⟨⟨by omega, by omega⟩, ?_⟩, rfl⟩
        rw [ih', hsink]
        rfl
      have hxy := hagree _ hmem
      rw [ih'] at hxy
      rw [hxy]

/-- Under the hypotheses of segment locality, the two inputs query the exact same set of
coordinates during `[a, b)`. -/
lemma queriedIn_eq_of_agree_queriedIn [DecidableEq ι] (P : BranchingProgram ι V)
    {x y : ι → Bool} {a b : ℕ}
    (hstart : P.stateAt x a = P.stateAt y a)
    (hagree : ∀ i ∈ P.queriedIn x a b, x i = y i) :
    P.queriedIn x a b = P.queriedIn y a b := by
  have hst := P.stateAt_eq_of_agree_queriedIn hstart hagree
  unfold queriedIn
  have hfilt : (Finset.Ico a b).filter (fun t => !P.isSink (P.stateAt x t)) =
      (Finset.Ico a b).filter (fun t => !P.isSink (P.stateAt y t)) := by
    refine Finset.filter_congr fun t ht => ?_
    rw [Finset.mem_Ico] at ht
    rw [hst t ht.1 (le_of_lt ht.2)]
  rw [hfilt]
  refine Finset.image_congr fun t ht => ?_
  simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Ico] at ht
  rw [hst t ht.1.1 (le_of_lt ht.1.2)]

end BranchingProgram

/-! ## Section 2: Segment Schedules and `k`-Segment Decomposition -/

/-- A monotone partition of the time horizon `[0, T)` into `k` contiguous segments. -/
structure SegmentSchedule (T k : ℕ) where
  /-- Monotone boundary timestamps `0 = cut 0 ≤ cut 1 ≤ ... ≤ cut k = T`. -/
  cut : Fin (k + 1) → ℕ
  /-- The first boundary is `0`. -/
  cut_zero : cut 0 = 0
  /-- The final boundary is `T`. -/
  cut_last : cut (Fin.last k) = T
  /-- Boundaries are monotonically nondecreasing. -/
  mono : Monotone cut

namespace SegmentSchedule

/-- Length of the `j`-th segment `[cut j, cut (j + 1))`. -/
def segLen {T k : ℕ} (sched : SegmentSchedule T k) (j : Fin k) : ℕ :=
  sched.cut j.succ - sched.cut j.castSucc

/-- The segment lengths sum to the total time horizon `T`. -/
lemma sum_segLen {T k : ℕ} (sched : SegmentSchedule T k) :
    ∑ j : Fin k, sched.segLen j = T := by
  have h : ∀ (m : ℕ) (f : Fin (m + 1) → ℕ), Monotone f →
      ∑ j : Fin m, (f j.succ - f j.castSucc) = f (Fin.last m) - f 0 := by
    intro m
    induction m with
    | zero =>
      intro f _
      simp
    | succ m ih =>
      intro f hf
      rw [Fin.sum_univ_castSucc]
      have h1 : ∀ i : Fin m, i.castSucc.succ = i.succ.castSucc := fun _ => Fin.ext rfl
      have h2 : (Fin.last m).succ = Fin.last (m + 1) := Fin.ext rfl
      have h3 : (0 : Fin (m + 1)).castSucc = 0 := Fin.ext rfl
      simp_rw [h1]
      rw [ih (fun i => f i.castSucc) (fun _ _ hab => hf hab), h2, h3]
      have hle1 : f 0 ≤ f (Fin.last m).castSucc := hf (Fin.zero_le _)
      have hle2 : f (Fin.last m).castSucc ≤ f (Fin.last (m + 1)) := hf (Fin.le_last _)
      omega
  unfold segLen
  rw [h k sched.cut sched.mono, sched.cut_last, sched.cut_zero, Nat.sub_zero]

end SegmentSchedule

/-- Canonical balanced schedule partitioning `[0, T)` into `k` segments (`k > 0`), each of length
at most `⌈T / k⌉ = (T + k - 1) / k`. -/
def uniformSchedule (T k : ℕ) (hk : 0 < k) : SegmentSchedule T k where
  cut := fun j => j.val * T / k
  cut_zero := by simp
  cut_last := by
    change k * T / k = T
    exact Nat.mul_div_right T hk
  mono := fun i j hij => Nat.div_le_div_right (Nat.mul_le_mul_right T hij)

/-- Every segment of `uniformSchedule T k hk` has length at most `(T + k - 1) / k`. -/
lemma uniformSchedule_segLen_le (T k : ℕ) (hk : 0 < k) (j : Fin k) :
    (uniformSchedule T k hk).segLen j ≤ (T + k - 1) / k := by
  simp only [SegmentSchedule.segLen, uniformSchedule, Fin.val_succ, Fin.val_castSucc]
  set q := j.val * T / k
  set r := j.val * T % k
  have hqr : k * q + r = j.val * T := Nat.div_add_mod (j.val * T) k
  have hr : r < k := Nat.mod_lt _ hk
  have h1 : (j.val + 1) * T = k * q + (r + T) := by
    rw [Nat.add_mul, Nat.one_mul, ← hqr, Nat.add_assoc]
  rw [h1, Nat.mul_add_div hk, Nat.add_sub_cancel_left]
  exact Nat.div_le_div_right (by omega)

namespace BranchingProgram

variable {ι V : Type*}

/-- The boundary state trace of input `x` under `sched`, recording the state at the end of each
of the `k` segments (the initial state at `cut 0 = 0` is fixed to `P.start`). -/
def boundaryTrace (P : BranchingProgram ι V) {k : ℕ} (sched : SegmentSchedule P.length k)
    (x : ι → Bool) : Fin k → V :=
  fun j => P.stateAt x (sched.cut j.succ)

/-- Input coordinates queried by `P` on input `x` during the `j`-th segment of `sched`. -/
def segQueries [DecidableEq ι] (P : BranchingProgram ι V) {k : ℕ}
    (sched : SegmentSchedule P.length k) (x : ι → Bool) (j : Fin k) : Finset ι :=
  P.queriedIn x (sched.cut j.castSucc) (sched.cut j.succ)

/-- Each segment queries at most `sched.segLen j` coordinates. -/
lemma card_segQueries_le [DecidableEq ι] (P : BranchingProgram ι V) {k : ℕ}
    (sched : SegmentSchedule P.length k) (x : ι → Bool) (j : Fin k) :
    (P.segQueries sched x j).card ≤ sched.segLen j :=
  P.card_queriedIn_le x (sched.cut j.castSucc) (sched.cut j.succ)

/-- The union of the per-segment query sets equals the set of all queries of `P` on `x`. -/
lemma biUnion_segQueries [DecidableEq ι] (P : BranchingProgram ι V) {k : ℕ}
    (sched : SegmentSchedule P.length k) (x : ι → Bool) :
    Finset.univ.biUnion (P.segQueries sched x) = P.allQueries x := by
  suffices h : ∀ m (hm : m ≤ k),
      (Finset.univ.filter (fun j : Fin k => j.val < m)).biUnion (P.segQueries sched x) =
        P.queriedIn x 0 (sched.cut ⟨m, Nat.lt_succ_of_le hm⟩) by
    have h' := h k le_rfl
    have hfilter : Finset.univ.filter (fun j : Fin k => j.val < k) = Finset.univ := by
      ext j
      simp
    rw [hfilter, show (⟨k, Nat.lt_succ_of_le le_rfl⟩ : Fin (k + 1)) = Fin.last k from rfl,
      sched.cut_last] at h'
    exact h'
  intro m hm
  induction m with
  | zero =>
    have h0 : (⟨0, Nat.lt_succ_of_le hm⟩ : Fin (k + 1)) = 0 := rfl
    rw [h0, sched.cut_zero]
    simp [queriedIn]
  | succ m ih =>
    have hm' : m ≤ k := Nat.le_of_succ_le hm
    have hsplit : Finset.univ.filter (fun j : Fin k => j.val < m + 1) =
        insert ⟨m, hm⟩ (Finset.univ.filter (fun j : Fin k => j.val < m)) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
      omega
    rw [hsplit, Finset.biUnion_insert, ih hm', Finset.union_comm]
    refine P.queriedIn_union x (Nat.zero_le _) ?_
    exact sched.mono (Nat.le_succ m)

/-- The space of boundary state traces has cardinality `|V| ^ k`. -/
lemma card_boundaryTrace_codomain [Fintype V] (k : ℕ) :
    Fintype.card (Fin k → V) = (Fintype.card V) ^ k := by
  rw [Fintype.card_fun, Fintype.card_fin]

/-- Under a space bound `S`, the number of distinct boundary state traces is at most `2 ^ (k * S)`.
-/
lemma card_boundaryTrace_le_of_hasSpace [Fintype V] (P : BranchingProgram ι V)
    {S : ℕ} (hS : P.HasSpace S) (k : ℕ) :
    Fintype.card (Fin k → V) ≤ 2 ^ (k * S) := by
  calc
    Fintype.card (Fin k → V) = (Fintype.card V) ^ k := card_boundaryTrace_codomain k
    _ ≤ (2 ^ S) ^ k := Nat.pow_le_pow_left hS k
    _ = 2 ^ (S * k) := (Nat.pow_mul 2 S k).symm
    _ = 2 ^ (k * S) := by rw [Nat.mul_comm]

/-- The trace fiber of a set of inputs `A` corresponding to a fixed boundary state trace `τ`. -/
def traceFiber [DecidableEq V] (P : BranchingProgram ι V) {k : ℕ}
    (sched : SegmentSchedule P.length k) (A : Finset (ι → Bool)) (τ : Fin k → V) :
    Finset (ι → Bool) :=
  A.filter (fun x => P.boundaryTrace sched x = τ)

/-- For `k > 0`, the output of `P` is constant on every trace fiber. -/
lemma eval_eq_of_mem_traceFiber [DecidableEq V] (P : BranchingProgram ι V) {k : ℕ} (hk : 0 < k)
    (sched : SegmentSchedule P.length k) (A : Finset (ι → Bool)) (τ : Fin k → V)
    {x y : ι → Bool} (hx : x ∈ P.traceFiber sched A τ) (hy : y ∈ P.traceFiber sched A τ) :
    P.eval x = P.eval y := by
  have hx' : P.boundaryTrace sched x = τ := (Finset.mem_filter.mp hx).2
  have hy' : P.boundaryTrace sched y = τ := (Finset.mem_filter.mp hy).2
  let j_last : Fin k := ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩
  have hj : j_last.succ = Fin.last k := by
    ext
    simp [j_last]
    omega
  have hstate : P.stateAt x P.length = P.stateAt y P.length := by
    have h := congr_fun (hx'.trans hy'.symm) j_last
    simpa [boundaryTrace, hj, sched.cut_last] using h
  simp only [eval, hstate]

/-- Summing any function over `A` decomposes by trace fibers. -/
lemma sum_over_traceFiber [Fintype V] [DecidableEq V] {M : Type*} [AddCommMonoid M]
    (P : BranchingProgram ι V) {k : ℕ} (sched : SegmentSchedule P.length k)
    (A : Finset (ι → Bool)) (f : (ι → Bool) → M) :
    ∑ τ : Fin k → V, ∑ x ∈ P.traceFiber sched A τ, f x = ∑ x ∈ A, f x := by
  unfold traceFiber
  exact Finset.sum_fiberwise_of_maps_to (g := P.boundaryTrace sched)
    (fun _ _ => Finset.mem_univ _) f

/-- The cardinalities of the trace fibers partition `A.card`. -/
lemma sum_card_traceFiber [Fintype V] [DecidableEq V] (P : BranchingProgram ι V) {k : ℕ}
    (sched : SegmentSchedule P.length k) (A : Finset (ι → Bool)) :
    ∑ τ : Fin k → V, (P.traceFiber sched A τ).card = A.card := by
  simpa using P.sum_over_traceFiber sched A (fun _ => (1 : ℕ))

/-- Global locality: if `y` agrees with `x` on all coordinates queried by `x`, then `x` and `y`
have the same boundary state trace and the same per-segment query sets. -/
lemma boundaryTrace_and_segQueries_eq_of_agree_allQueries [DecidableEq ι]
    (P : BranchingProgram ι V) {k : ℕ} (sched : SegmentSchedule P.length k)
    {x y : ι → Bool} (hagree : ∀ i ∈ P.allQueries x, x i = y i) :
    P.boundaryTrace sched x = P.boundaryTrace sched y ∧
      P.segQueries sched x = P.segQueries sched y := by
  have hstate : ∀ t ≤ P.length, P.stateAt x t = P.stateAt y t :=
    fun t ht =>
      P.stateAt_eq_of_agree_queriedIn (show P.stateAt x 0 = P.stateAt y 0 from rfl)
        hagree t (Nat.zero_le t) ht
  have hcut : ∀ j : Fin (k + 1), sched.cut j ≤ P.length := fun j =>
    (sched.mono (Fin.le_last j)).trans_eq sched.cut_last
  refine ⟨?_, ?_⟩
  · funext j
    exact hstate (sched.cut j.succ) (hcut j.succ)
  · funext j
    refine P.queriedIn_eq_of_agree_queriedIn (hstate (sched.cut j.castSucc) (hcut j.castSucc)) ?_
    intro i hi
    apply hagree
    rw [← P.biUnion_segQueries sched x]
    exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, hi⟩

/-! ## Section 3: Jensen and Fiber-Size Higher-Moment Bounds -/

/-- Discrete Jensen / power-mean inequality for a nonnegative function on a nonempty finite set:
`(∑ a ∈ s, f a) ^ m ≤ (s.card) ^ (m - 1) * ∑ a ∈ s, f a ^ m` for all `m ≥ 1`. -/
lemma sum_pow_le_card_pow_mul_sum_pow {α : Type*} (s : Finset α) (hs : s.Nonempty)
    (f : α → ℝ) (hf : ∀ a ∈ s, 0 ≤ f a) {m : ℕ} (hm : 1 ≤ m) :
    (∑ a ∈ s, f a) ^ m ≤ (s.card : ℝ) ^ (m - 1) * ∑ a ∈ s, f a ^ m := by
  cases m with
  | zero => omega
  | succ k =>
    have hc : (0 : ℝ) < s.card := Nat.cast_pos.mpr hs.card_pos
    have h := Real.pow_arith_mean_le_arith_mean_pow s (fun _ => (s.card : ℝ)⁻¹) f
      (fun _ _ => by positivity)
      (by simp [hc.ne'])
      hf (k + 1)
    simp only [← Finset.mul_sum, mul_pow] at h
    have hmul := mul_le_mul_of_nonneg_left h (pow_nonneg hc.le (k + 1))
    have hlhs : (s.card : ℝ) ^ (k + 1) * ((s.card : ℝ)⁻¹ ^ (k + 1) * (∑ a ∈ s, f a) ^ (k + 1)) =
        (∑ a ∈ s, f a) ^ (k + 1) := by
      rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ hc.ne', one_pow, one_mul]
    have hrhs : (s.card : ℝ) ^ (k + 1) * ((s.card : ℝ)⁻¹ * ∑ a ∈ s, f a ^ (k + 1)) =
        (s.card : ℝ) ^ k * ∑ a ∈ s, f a ^ (k + 1) := by
      rw [← mul_assoc, pow_succ, mul_assoc ((s.card : ℝ) ^ k), mul_inv_cancel₀ hc.ne', mul_one]
    rw [hlhs, hrhs] at hmul
    simpa only [Nat.add_sub_cancel] using hmul

/-- Higher-moment Jensen lower bound for trace-fiber sums of any nonnegative input statistic `f`.
-/
lemma traceFiber_sum_moment_bound [Fintype V] [DecidableEq V] [Nonempty V]
    (P : BranchingProgram ι V) {k : ℕ} (sched : SegmentSchedule P.length k)
    (A : Finset (ι → Bool)) (f : (ι → Bool) → ℝ) (hf : ∀ x ∈ A, 0 ≤ f x)
    {m : ℕ} (hm : 1 ≤ m) :
    (∑ x ∈ A, f x) ^ m ≤
      (Fintype.card V : ℝ) ^ (k * (m - 1)) *
        ∑ τ : Fin k → V, (∑ x ∈ P.traceFiber sched A τ, f x) ^ m := by
  have h := sum_pow_le_card_pow_mul_sum_pow
    (s := (Finset.univ : Finset (Fin k → V)))
    Finset.univ_nonempty
    (fun τ => ∑ x ∈ P.traceFiber sched A τ, f x)
    (fun τ _ => Finset.sum_nonneg (fun x hx => hf x (Finset.mem_filter.mp hx).1))
    hm
  rw [P.sum_over_traceFiber sched A f, Finset.card_univ, card_boundaryTrace_codomain,
    Nat.cast_pow, ← pow_mul] at h
  exact h

/-- Space-bounded form of the higher-moment trace-fiber sum inequality. -/
theorem traceFiber_sum_moment_bound_of_hasSpace [Fintype V] [DecidableEq V] [Nonempty V]
    (P : BranchingProgram ι V) {S : ℕ} (hS : P.HasSpace S) {k : ℕ}
    (sched : SegmentSchedule P.length k) (A : Finset (ι → Bool))
    (f : (ι → Bool) → ℝ) (hf : ∀ x ∈ A, 0 ≤ f x) {m : ℕ} (hm : 1 ≤ m) :
    (∑ x ∈ A, f x) ^ m ≤
      (2 : ℝ) ^ (k * S * (m - 1)) *
        ∑ τ : Fin k → V, (∑ x ∈ P.traceFiber sched A τ, f x) ^ m := by
  refine (P.traceFiber_sum_moment_bound sched A f hf hm).trans ?_
  have hsum : 0 ≤ ∑ τ : Fin k → V, (∑ x ∈ P.traceFiber sched A τ, f x) ^ m := by
    refine Finset.sum_nonneg fun τ _ => pow_nonneg ?_ m
    exact Finset.sum_nonneg fun x hx => hf x (Finset.mem_of_mem_filter x hx)
  refine mul_le_mul_of_nonneg_right ?_ hsum
  have hcard : (Fintype.card V : ℝ) ≤ (2 : ℝ) ^ S := by exact_mod_cast hS
  calc
    (Fintype.card V : ℝ) ^ (k * (m - 1))
      ≤ ((2 : ℝ) ^ S) ^ (k * (m - 1)) := pow_le_pow_left₀ (Nat.cast_nonneg _) hcard _
    _ = (2 : ℝ) ^ (S * (k * (m - 1))) := by rw [← pow_mul]
    _ = (2 : ℝ) ^ (k * S * (m - 1)) := by congr 1; ring

/-- Higher-moment Jensen lower bound on trace-fiber cardinalities. -/
lemma traceFiber_card_moment_bound [Fintype V] [DecidableEq V] [Nonempty V]
    (P : BranchingProgram ι V) {k : ℕ} (sched : SegmentSchedule P.length k)
    (A : Finset (ι → Bool)) {m : ℕ} (hm : 1 ≤ m) :
    (A.card : ℝ) ^ m ≤
      (Fintype.card V : ℝ) ^ (k * (m - 1)) *
        ∑ τ : Fin k → V, ((P.traceFiber sched A τ).card : ℝ) ^ m := by
  simpa using P.traceFiber_sum_moment_bound sched A (fun _ => (1 : ℝ)) (fun _ _ => zero_le_one) hm

/-- Space-bounded higher-moment lower bound on trace-fiber cardinalities. -/
theorem traceFiber_card_moment_bound_of_hasSpace [Fintype V] [DecidableEq V] [Nonempty V]
    (P : BranchingProgram ι V) {S : ℕ} (hS : P.HasSpace S) {k : ℕ}
    (sched : SegmentSchedule P.length k) (A : Finset (ι → Bool))
    {m : ℕ} (hm : 1 ≤ m) :
    (A.card : ℝ) ^ m ≤
      (2 : ℝ) ^ (k * S * (m - 1)) *
        ∑ τ : Fin k → V, ((P.traceFiber sched A τ).card : ℝ) ^ m := by
  simpa using
    P.traceFiber_sum_moment_bound_of_hasSpace hS sched A (fun _ => (1 : ℝ))
      (fun _ _ => zero_le_one) hm

/-- Pruning small trace fibers: for any `θ ≥ 0`, the fibers of size at least
`θ * A.card / |V| ^ k` collectively contain at least `(1 - θ) * A.card` inputs. -/
theorem large_traceFiber_mass_bound [Fintype V] [DecidableEq V] [Nonempty V]
    (P : BranchingProgram ι V) {k : ℕ} (sched : SegmentSchedule P.length k)
    (A : Finset (ι → Bool)) {θ : ℝ} (hθ : 0 ≤ θ) :
    (1 - θ) * (A.card : ℝ) ≤
      ∑ τ ∈ Finset.univ.filter (fun τ : Fin k → V =>
          θ * (A.card : ℝ) / (Fintype.card V : ℝ) ^ k ≤ ((P.traceFiber sched A τ).card : ℝ)),
        ((P.traceFiber sched A τ).card : ℝ) := by
  have hsplit := Finset.sum_filter_add_sum_filter_not (s := Finset.univ)
    (p := fun τ : Fin k → V =>
      θ * (A.card : ℝ) / (Fintype.card V : ℝ) ^ k ≤ ((P.traceFiber sched A τ).card : ℝ))
    (f := fun τ => ((P.traceFiber sched A τ).card : ℝ))
  have htotal : ∑ τ : Fin k → V, ((P.traceFiber sched A τ).card : ℝ) = (A.card : ℝ) := by
    exact_mod_cast P.sum_card_traceFiber sched A
  have hVpos : (0 : ℝ) < (Fintype.card V : ℝ) ^ k := by positivity
  have hlight :
      ∑ τ ∈ Finset.univ.filter (fun τ : Fin k → V =>
          ¬ (θ * (A.card : ℝ) / (Fintype.card V : ℝ) ^ k ≤ ((P.traceFiber sched A τ).card : ℝ))),
        ((P.traceFiber sched A τ).card : ℝ) ≤ θ * (A.card : ℝ) := by
    calc
      ∑ τ ∈ Finset.univ.filter (fun τ : Fin k → V =>
            ¬ (θ * (A.card : ℝ) / (Fintype.card V : ℝ) ^ k ≤ ((P.traceFiber sched A τ).card : ℝ))),
          ((P.traceFiber sched A τ).card : ℝ)
        ≤ ∑ _τ ∈ Finset.univ.filter (fun τ : Fin k → V =>
            ¬ (θ * (A.card : ℝ) / (Fintype.card V : ℝ) ^ k ≤ ((P.traceFiber sched A τ).card : ℝ))),
          (θ * (A.card : ℝ) / (Fintype.card V : ℝ) ^ k) := by
          apply Finset.sum_le_sum
          intro τ hτ
          rw [Finset.mem_filter] at hτ
          linarith
      _ = ((Finset.univ.filter (fun τ : Fin k → V =>
            ¬ (θ * (A.card : ℝ) / (Fintype.card V : ℝ) ^ k
                ≤ ((P.traceFiber sched A τ).card : ℝ)))).card : ℝ) *
          (θ * (A.card : ℝ) / (Fintype.card V : ℝ) ^ k) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((Fintype.card V : ℝ) ^ k) * (θ * (A.card : ℝ) / (Fintype.card V : ℝ) ^ k) := by
          gcongr
          have hcard :
              (Finset.univ.filter (fun τ : Fin k → V =>
                ¬ (θ * (A.card : ℝ) / (Fintype.card V : ℝ) ^ k
                    ≤ ((P.traceFiber sched A τ).card : ℝ)))).card ≤
              (Fintype.card V) ^ k := by
            calc
              _ ≤ (Finset.univ : Finset (Fin k → V)).card := Finset.card_filter_le _ _
              _ = Fintype.card (Fin k → V) := Finset.card_univ
              _ = (Fintype.card V) ^ k := card_boundaryTrace_codomain k
          exact_mod_cast hcard
      _ = θ * (A.card : ℝ) := by
          field_simp
  linarith

/-! ## Section 4: Conditional Query Frequencies and Heavy Coordinates -/

/-- Probability weight of trace fiber `τ` under the uniform distribution on `A`. -/
noncomputable def traceWeight [DecidableEq V] (P : BranchingProgram ι V) {k : ℕ}
    (sched : SegmentSchedule P.length k) (A : Finset (ι → Bool)) (τ : Fin k → V) : ℝ :=
  ((P.traceFiber sched A τ).card : ℝ) / (A.card : ℝ)

/-- Fraction of inputs in `A` that query coordinate `i` during segment `j`. -/
noncomputable def queryProb [DecidableEq ι] (P : BranchingProgram ι V) {k : ℕ}
    (sched : SegmentSchedule P.length k) (A : Finset (ι → Bool)) (j : Fin k) (i : ι) : ℝ :=
  ((A.filter (fun x => i ∈ P.segQueries sched x j)).card : ℝ) / (A.card : ℝ)

/-- Conditional probability that coordinate `i` is queried during segment `j`, given that the
input lies in the trace fiber `τ` of `A`. -/
noncomputable def condQueryProb [DecidableEq ι] [DecidableEq V] (P : BranchingProgram ι V)
    {k : ℕ} (sched : SegmentSchedule P.length k) (A : Finset (ι → Bool))
    (τ : Fin k → V) (j : Fin k) (i : ι) : ℝ :=
  P.queryProb sched (P.traceFiber sched A τ) j i

/-- The set of `α`-heavy coordinates in segment `j` conditioned on boundary trace `τ`. -/
noncomputable def heavyCoords [Fintype ι] [DecidableEq ι] [DecidableEq V]
    (P : BranchingProgram ι V) {k : ℕ} (sched : SegmentSchedule P.length k)
    (A : Finset (ι → Bool)) (τ : Fin k → V) (j : Fin k) (α : ℝ) : Finset ι :=
  Finset.univ.filter (fun i => α ≤ P.condQueryProb sched A τ j i)

lemma traceWeight_nonneg [DecidableEq V] (P : BranchingProgram ι V) {k : ℕ}
    (sched : SegmentSchedule P.length k) (A : Finset (ι → Bool)) (τ : Fin k → V) :
    0 ≤ P.traceWeight sched A τ := by
  unfold traceWeight
  positivity

lemma sum_traceWeight [Fintype V] [DecidableEq V] (P : BranchingProgram ι V) {k : ℕ}
    (sched : SegmentSchedule P.length k) {A : Finset (ι → Bool)} (hA : A.Nonempty) :
    ∑ τ : Fin k → V, P.traceWeight sched A τ = 1 := by
  simp only [traceWeight, ← Finset.sum_div]
  have hcard : (A.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr hA)
  rw [← Nat.cast_sum, P.sum_card_traceFiber sched A, div_self hcard]

lemma queryProb_nonneg [DecidableEq ι] (P : BranchingProgram ι V) {k : ℕ}
    (sched : SegmentSchedule P.length k) (A : Finset (ι → Bool)) (j : Fin k) (i : ι) :
    0 ≤ P.queryProb sched A j i := by
  unfold queryProb
  positivity

lemma queryProb_le_one [DecidableEq ι] (P : BranchingProgram ι V) {k : ℕ}
    (sched : SegmentSchedule P.length k) (A : Finset (ι → Bool)) (j : Fin k) (i : ι) :
    P.queryProb sched A j i ≤ 1 := by
  unfold queryProb
  refine div_le_one_of_le₀ ?_ (by positivity)
  exact_mod_cast Finset.card_filter_le A _

/-- Law of total probability decomposing `queryProb` over boundary state traces. -/
lemma queryProb_eq_sum_traceWeight_mul_condQueryProb [Fintype V] [DecidableEq ι] [DecidableEq V]
    (P : BranchingProgram ι V) {k : ℕ} (sched : SegmentSchedule P.length k)
    (A : Finset (ι → Bool)) (j : Fin k) (i : ι) :
    P.queryProb sched A j i =
      ∑ τ : Fin k → V, P.traceWeight sched A τ * P.condQueryProb sched A τ j i := by
  have hterm : ∀ τ : Fin k → V,
      P.traceWeight sched A τ * P.condQueryProb sched A τ j i =
        (((P.traceFiber sched A τ).filter (fun x => i ∈ P.segQueries sched x j)).card : ℝ) /
          (A.card : ℝ) := by
    intro τ
    unfold traceWeight condQueryProb queryProb
    by_cases hτ : (P.traceFiber sched A τ).card = 0
    · have hempty : P.traceFiber sched A τ = ∅ := Finset.card_eq_zero.mp hτ
      simp [hempty]
    · have hne : ((P.traceFiber sched A τ).card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hτ
      rw [div_mul_div_comm,
        mul_comm (A.card : ℝ) ((P.traceFiber sched A τ).card : ℝ),
        mul_div_mul_left _ _ hne]
  rw [Finset.sum_congr rfl (fun τ _ => hterm τ), ← Finset.sum_div]
  unfold queryProb
  congr 1
  rw [← Nat.cast_sum]
  congr 1
  simp_rw [Finset.card_filter]
  exact (P.sum_over_traceFiber sched A
    (fun x => if i ∈ P.segQueries sched x j then 1 else 0)).symm

/-- Double-counting identity: summing `queryProb` over all coordinates equals the average number
of queries in segment `j`. -/
lemma sum_queryProb_eq_avg_card [Fintype ι] [DecidableEq ι] (P : BranchingProgram ι V) {k : ℕ}
    (sched : SegmentSchedule P.length k) (A : Finset (ι → Bool)) (j : Fin k) :
    ∑ i : ι, P.queryProb sched A j i =
      (∑ x ∈ A, ((P.segQueries sched x j).card : ℝ)) / (A.card : ℝ) := by
  unfold queryProb
  rw [← Finset.sum_div]
  congr 1
  rw [← Nat.cast_sum, ← Nat.cast_sum]
  congr 1
  simp_rw [Finset.card_filter]
  rw [Finset.sum_comm]
  simp

/-- First-moment bound: the sum of conditional query probabilities in segment `j` is at most the
segment length `sched.segLen j`. -/
lemma sum_condQueryProb_le_segLen [Fintype ι] [DecidableEq ι] [DecidableEq V]
    (P : BranchingProgram ι V) {k : ℕ} (sched : SegmentSchedule P.length k)
    (A : Finset (ι → Bool)) (τ : Fin k → V) (j : Fin k) :
    ∑ i : ι, P.condQueryProb sched A τ j i ≤ (sched.segLen j : ℝ) := by
  unfold condQueryProb
  rw [P.sum_queryProb_eq_avg_card sched (P.traceFiber sched A τ) j]
  by_cases hcard : (P.traceFiber sched A τ).card = 0
  · simp [hcard]
  · have hpos : (0 : ℝ) < ((P.traceFiber sched A τ).card : ℝ) :=
      Nat.cast_pos.mpr (Nat.pos_of_ne_zero hcard)
    rw [div_le_iff₀ hpos]
    calc
      ∑ x ∈ P.traceFiber sched A τ, ((P.segQueries sched x j).card : ℝ)
          ≤ ∑ _x ∈ P.traceFiber sched A τ, (sched.segLen j : ℝ) := by
            refine Finset.sum_le_sum fun x _ => ?_
            exact_mod_cast P.card_segQueries_le sched x j
      _ = (sched.segLen j : ℝ) * ((P.traceFiber sched A τ).card : ℝ) := by
            simp [mul_comm]

/-- Markov bound on the number of `α`-heavy coordinates in segment `j` conditioned on trace `τ`. -/
lemma card_heavyCoords_le [Fintype ι] [DecidableEq ι] [DecidableEq V]
    (P : BranchingProgram ι V) {k : ℕ} (sched : SegmentSchedule P.length k)
    (A : Finset (ι → Bool)) (τ : Fin k → V) (j : Fin k) {α : ℝ} (_hα : 0 ≤ α) :
    α * ((P.heavyCoords sched A τ j α).card : ℝ) ≤ (sched.segLen j : ℝ) := by
  calc
    α * ((P.heavyCoords sched A τ j α).card : ℝ)
        = ∑ _i ∈ P.heavyCoords sched A τ j α, α := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
    _ ≤ ∑ i ∈ P.heavyCoords sched A τ j α, P.condQueryProb sched A τ j i := by
          refine Finset.sum_le_sum (fun i hi => ?_)
          exact (Finset.mem_filter.mp hi).2
    _ ≤ ∑ i : ι, P.condQueryProb sched A τ j i := by
          refine Finset.sum_le_univ_sum_of_nonneg (fun i => ?_)
          exact P.queryProb_nonneg sched (P.traceFiber sched A τ) j i
    _ ≤ (sched.segLen j : ℝ) := P.sum_condQueryProb_le_segLen sched A τ j

/-! ## Section 5: Higher-Moment Query-Intersection and `r`-Tuple Bounds -/

/-- Coordinates queried in segment `j` simultaneously by every input in an `m`-tuple `xs`. -/
def commonQueries [Fintype ι] [DecidableEq ι] (P : BranchingProgram ι V) {k m : ℕ}
    (sched : SegmentSchedule P.length k) (j : Fin k) (xs : Fin m → (ι → Bool)) : Finset ι :=
  Finset.univ.filter (fun i => ∀ a : Fin m, i ∈ P.segQueries sched (xs a) j)

/-- Exact double-counting identity relating the sum of `m`-fold common query counts over `F ^ m`
to the `m`-th power sum of coordinate query counts. -/
lemma sum_card_commonQueries_eq_sum_pow [Fintype ι] [DecidableEq ι]
    (P : BranchingProgram ι V) {k m : ℕ} (sched : SegmentSchedule P.length k)
    (F : Finset (ι → Bool)) (j : Fin k) :
    (∑ xs ∈ Fintype.piFinset (fun _ : Fin m => F), ((P.commonQueries sched j xs).card : ℝ)) =
      ∑ i : ι, ((F.filter (fun x => i ∈ P.segQueries sched x j)).card : ℝ) ^ m := by
  have h :
      (∑ xs ∈ Fintype.piFinset (fun _ : Fin m => F), (P.commonQueries sched j xs).card) =
        ∑ i : ι, (F.filter (fun x => i ∈ P.segQueries sched x j)).card ^ m := by
    simp_rw [commonQueries, Finset.card_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.card_filter]
    have hfilt :
        (Fintype.piFinset (fun _ : Fin m => F)).filter
            (fun xs => ∀ a : Fin m, i ∈ P.segQueries sched (xs a) j) =
          Fintype.piFinset (fun _ : Fin m => F.filter (fun x => i ∈ P.segQueries sched x j)) := by
      ext xs
      simp [Fintype.mem_piFinset, forall_and]
    rw [hfilt, Fintype.card_piFinset]
    simp
  simpa using congrArg (Nat.cast : ℕ → ℝ) h

/-- Expected `m`-fold query intersection size on a nonempty trace fiber equals the `m`-th moment
of the conditional query probabilities. -/
theorem avg_card_commonQueries_eq_sum_condQueryProb_pow [Fintype ι] [DecidableEq ι] [DecidableEq V]
    (P : BranchingProgram ι V) {k m : ℕ} (sched : SegmentSchedule P.length k)
    (A : Finset (ι → Bool)) (τ : Fin k → V) (j : Fin k)
    (_hF : (P.traceFiber sched A τ).Nonempty) :
    (∑ xs ∈ Fintype.piFinset (fun _ : Fin m => P.traceFiber sched A τ),
        ((P.commonQueries sched j xs).card : ℝ)) /
        ((P.traceFiber sched A τ).card : ℝ) ^ m =
      ∑ i : ι, P.condQueryProb sched A τ j i ^ m := by
  rw [P.sum_card_commonQueries_eq_sum_pow sched (P.traceFiber sched A τ) j, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← div_pow]
  rfl

/-- Conditioning on boundary state traces increases the `m`-th moment of coordinate query
probabilities (by Jensen's inequality). -/
theorem sum_queryProb_pow_le_trace_avg [Fintype ι] [Fintype V] [DecidableEq ι] [DecidableEq V]
    (P : BranchingProgram ι V) {k : ℕ} (sched : SegmentSchedule P.length k)
    {A : Finset (ι → Bool)} (hA : A.Nonempty) (j : Fin k) (m : ℕ) :
    ∑ i : ι, P.queryProb sched A j i ^ m ≤
      ∑ τ : Fin k → V, P.traceWeight sched A τ * ∑ i : ι, P.condQueryProb sched A τ j i ^ m := by
  have hstep : ∀ i : ι,
      P.queryProb sched A j i ^ m ≤
        ∑ τ : Fin k → V, P.traceWeight sched A τ * P.condQueryProb sched A τ j i ^ m := by
    intro i
    rw [P.queryProb_eq_sum_traceWeight_mul_condQueryProb sched A j i]
    exact Real.pow_arith_mean_le_arith_mean_pow Finset.univ
      (fun τ => P.traceWeight sched A τ)
      (fun τ => P.condQueryProb sched A τ j i)
      (fun τ _ => P.traceWeight_nonneg sched A τ)
      (P.sum_traceWeight sched hA)
      (fun τ _ => P.queryProb_nonneg sched (P.traceFiber sched A τ) j i)
      m
  calc
    ∑ i : ι, P.queryProb sched A j i ^ m
      ≤ ∑ i : ι, ∑ τ : Fin k → V, P.traceWeight sched A τ * P.condQueryProb sched A τ j i ^ m :=
        Finset.sum_le_sum (fun i _ => hstep i)
    _ = ∑ τ : Fin k → V, ∑ i : ι, P.traceWeight sched A τ * P.condQueryProb sched A τ j i ^ m :=
        Finset.sum_comm
    _ = ∑ τ : Fin k → V, P.traceWeight sched A τ * ∑ i : ι, P.condQueryProb sched A τ j i ^ m := by
        simp_rw [Finset.mul_sum]

/-- The trace-averaged `m`-th moment of conditional query probabilities in segment `j` is bounded
above by the segment length `sched.segLen j` for all `m ≥ 1`. -/
theorem trace_avg_condQueryProb_pow_le_segLen [Fintype ι] [Fintype V] [DecidableEq ι]
    [DecidableEq V] (P : BranchingProgram ι V) {k : ℕ} (sched : SegmentSchedule P.length k)
    {A : Finset (ι → Bool)} (hA : A.Nonempty) (j : Fin k) {m : ℕ} (hm : 1 ≤ m) :
    ∑ τ : Fin k → V, P.traceWeight sched A τ * ∑ i : ι, P.condQueryProb sched A τ j i ^ m ≤
      (sched.segLen j : ℝ) := by
  calc
    ∑ τ : Fin k → V, P.traceWeight sched A τ * ∑ i : ι, P.condQueryProb sched A τ j i ^ m
      ≤ ∑ τ : Fin k → V, P.traceWeight sched A τ * (sched.segLen j : ℝ) := by
        refine Finset.sum_le_sum fun τ _ => ?_
        refine mul_le_mul_of_nonneg_left ?_ (P.traceWeight_nonneg sched A τ)
        exact (Finset.sum_le_sum fun i _ => by
          simpa [condQueryProb] using
            pow_le_pow_of_le_one
              (P.queryProb_nonneg sched (P.traceFiber sched A τ) j i)
              (P.queryProb_le_one sched (P.traceFiber sched A τ) j i) hm).trans
          (P.sum_condQueryProb_le_segLen sched A τ j)
    _ = (∑ τ : Fin k → V, P.traceWeight sched A τ) * (sched.segLen j : ℝ) := by
        rw [Finset.sum_mul]
    _ = (sched.segLen j : ℝ) := by
        rw [P.sum_traceWeight sched hA, one_mul]

/-- After excising `α`-heavy coordinates, the `m`-th moment of conditional query probabilities
decays by a factor of `α ^ (m - 1)`. -/
theorem sum_condQueryProb_pow_compl_heavy_le [Fintype ι] [DecidableEq ι] [DecidableEq V]
    (P : BranchingProgram ι V) {k : ℕ} (sched : SegmentSchedule P.length k)
    (A : Finset (ι → Bool)) (τ : Fin k → V) (j : Fin k)
    {α : ℝ} (hα : 0 ≤ α) {m : ℕ} (hm : 1 ≤ m) :
    ∑ i ∈ Finset.univ \ P.heavyCoords sched A τ j α, P.condQueryProb sched A τ j i ^ m ≤
      α ^ (m - 1) * (sched.segLen j : ℝ) := by
  have hle : ∀ i ∈ Finset.univ \ P.heavyCoords sched A τ j α,
      P.condQueryProb sched A τ j i ^ m ≤ α ^ (m - 1) * P.condQueryProb sched A τ j i := by
    intro i hi
    have hnot : ¬ α ≤ P.condQueryProb sched A τ j i := by
      simpa [heavyCoords] using hi
    have hlt : P.condQueryProb sched A τ j i ≤ α := le_of_not_ge hnot
    have hnn : 0 ≤ P.condQueryProb sched A τ j i :=
      P.queryProb_nonneg sched (P.traceFiber sched A τ) j i
    calc
      P.condQueryProb sched A τ j i ^ m
          = P.condQueryProb sched A τ j i ^ (m - 1 + 1) := by rw [Nat.sub_add_cancel hm]
      _ = P.condQueryProb sched A τ j i ^ (m - 1) * P.condQueryProb sched A τ j i := by
          rw [pow_succ]
      _ ≤ α ^ (m - 1) * P.condQueryProb sched A τ j i :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hnn hlt (m - 1)) hnn
  calc
    ∑ i ∈ Finset.univ \ P.heavyCoords sched A τ j α, P.condQueryProb sched A τ j i ^ m
        ≤ ∑ i ∈ Finset.univ \ P.heavyCoords sched A τ j α,
            α ^ (m - 1) * P.condQueryProb sched A τ j i :=
          Finset.sum_le_sum hle
    _ = α ^ (m - 1) * ∑ i ∈ Finset.univ \ P.heavyCoords sched A τ j α,
            P.condQueryProb sched A τ j i := by
          rw [Finset.mul_sum]
    _ ≤ α ^ (m - 1) * ∑ i : ι, P.condQueryProb sched A τ j i := by
          refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hα (m - 1))
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            (fun i _ _ => P.queryProb_nonneg sched (P.traceFiber sched A τ) j i)
    _ ≤ α ^ (m - 1) * (sched.segLen j : ℝ) :=
          mul_le_mul_of_nonneg_left (P.sum_condQueryProb_le_segLen sched A τ j)
            (pow_nonneg hα (m - 1))

/-- Summing across all `k` segments, the trace-averaged `m`-th moment of conditional query
probabilities dominates the global `m`-th moment and is at most `P.length`. -/
lemma sum_all_segments_condQueryProb_pow_bounds [Fintype ι] [Fintype V] [DecidableEq ι]
    [DecidableEq V] (P : BranchingProgram ι V) {k : ℕ} (sched : SegmentSchedule P.length k)
    {A : Finset (ι → Bool)} (hA : A.Nonempty) {m : ℕ} (hm : 1 ≤ m) :
    (∑ j : Fin k, ∑ i : ι, P.queryProb sched A j i ^ m ≤
        ∑ τ : Fin k → V, P.traceWeight sched A τ *
          ∑ j : Fin k, ∑ i : ι, P.condQueryProb sched A τ j i ^ m) ∧
      (∑ τ : Fin k → V, P.traceWeight sched A τ *
          ∑ j : Fin k, ∑ i : ι, P.condQueryProb sched A τ j i ^ m ≤
        (P.length : ℝ)) := by
  have hswap :
      ∑ τ : Fin k → V, P.traceWeight sched A τ *
        ∑ j : Fin k, ∑ i : ι, P.condQueryProb sched A τ j i ^ m =
      ∑ j : Fin k, ∑ τ : Fin k → V, P.traceWeight sched A τ *
        ∑ i : ι, P.condQueryProb sched A τ j i ^ m := by
    simp_rw [Finset.mul_sum]
    exact Finset.sum_comm
  rw [hswap]
  constructor
  · exact Finset.sum_le_sum fun j _ => P.sum_queryProb_pow_le_trace_avg sched hA j m
  · calc
      ∑ j : Fin k, ∑ τ : Fin k → V, P.traceWeight sched A τ *
          ∑ i : ι, P.condQueryProb sched A τ j i ^ m
        ≤ ∑ j : Fin k, (sched.segLen j : ℝ) :=
          Finset.sum_le_sum fun j _ => P.trace_avg_condQueryProb_pow_le_segLen sched hA j hm
      _ = (P.length : ℝ) := by
          rw [← Nat.cast_sum, sched.sum_segLen]

/-- Fraction of inputs in `A` whose segment-`j` query set contains the coordinate subset `R`. -/
noncomputable def subsetQueryProb [DecidableEq ι] (P : BranchingProgram ι V) {k : ℕ}
    (sched : SegmentSchedule P.length k) (A : Finset (ι → Bool)) (j : Fin k) (R : Finset ι) : ℝ :=
  ((A.filter (fun x => R ⊆ P.segQueries sched x j)).card : ℝ) / (A.card : ℝ)

/-- Exact double-counting identity for `r`-subset query probabilities in segment `j`. -/
lemma sum_subsetQueryProb_powersetCard_eq [Fintype ι] [DecidableEq ι]
    (P : BranchingProgram ι V) {k : ℕ} (sched : SegmentSchedule P.length k)
    (A : Finset (ι → Bool)) (j : Fin k) (r : ℕ) :
    ∑ R ∈ (Finset.univ : Finset ι).powersetCard r, P.subsetQueryProb sched A j R =
      (∑ x ∈ A, (((P.segQueries sched x j).card).choose r : ℝ)) / (A.card : ℝ) := by
  unfold subsetQueryProb
  rw [← Finset.sum_div, ← Nat.cast_sum, ← Nat.cast_sum]
  congr 2
  simp_rw [Finset.card_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← Finset.card_filter, ← Finset.card_powersetCard]
  congr 1
  ext R
  simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and]
  exact and_comm

/-- Higher-moment `r`-subset bound: conditioned on any trace `τ`, the sum of probabilities that
all coordinates of an `r`-subset `R` are queried in segment `j` is at most
`Nat.choose (sched.segLen j) r`. -/
theorem sum_cond_subsetQueryProb_powersetCard_le [Fintype ι] [DecidableEq ι] [DecidableEq V]
    (P : BranchingProgram ι V) {k : ℕ} (sched : SegmentSchedule P.length k)
    (A : Finset (ι → Bool)) (τ : Fin k → V) (j : Fin k) (r : ℕ) :
    ∑ R ∈ (Finset.univ : Finset ι).powersetCard r,
        P.subsetQueryProb sched (P.traceFiber sched A τ) j R ≤
      ((sched.segLen j).choose r : ℝ) := by
  rw [P.sum_subsetQueryProb_powersetCard_eq]
  set F := P.traceFiber sched A τ
  by_cases hF : F.card = 0
  · simp [hF]
  · have hFpos : (0 : ℝ) < (F.card : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hF)
    rw [div_le_iff₀ hFpos]
    calc
      ∑ x ∈ F, (((P.segQueries sched x j).card).choose r : ℝ)
          ≤ ∑ _x ∈ F, ((sched.segLen j).choose r : ℝ) := by
            refine Finset.sum_le_sum fun x _ => ?_
            exact_mod_cast Nat.choose_le_choose r (P.card_segQueries_le sched x j)
      _ = ((sched.segLen j).choose r : ℝ) * (F.card : ℝ) := by
            rw [Finset.sum_const, nsmul_eq_mul, mul_comm]

/-- Ordered `r`-tuple higher-moment bound: conditioned on any trace `τ`, the sum over all
`r`-tuples `u : Fin r → ι` of the probability that every coordinate of `u` is queried in
segment `j` is at most `(sched.segLen j : ℝ) ^ r`. -/
theorem sum_cond_tupleQueryProb_le [Fintype ι] [DecidableEq ι] [DecidableEq V]
    (P : BranchingProgram ι V) {k : ℕ} (sched : SegmentSchedule P.length k)
    (A : Finset (ι → Bool)) (τ : Fin k → V) (j : Fin k) (r : ℕ) :
    ∑ u : Fin r → ι,
        (((P.traceFiber sched A τ).filter
            (fun x => ∀ l : Fin r, u l ∈ P.segQueries sched x j)).card : ℝ) /
          ((P.traceFiber sched A τ).card : ℝ) ≤
      (sched.segLen j : ℝ) ^ r := by
  set F := P.traceFiber sched A τ
  by_cases hF : F.card = 0
  · simp [hF]
  · have hFpos : (0 : ℝ) < (F.card : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hF)
    rw [← Finset.sum_div, div_le_iff₀ hFpos]
    have hswap :
        ∑ u : Fin r → ι,
            ((F.filter (fun x => ∀ l : Fin r, u l ∈ P.segQueries sched x j)).card : ℝ) =
          ∑ x ∈ F, ((P.segQueries sched x j).card : ℝ) ^ r := by
      calc
        ∑ u : Fin r → ι,
            ((F.filter (fun x => ∀ l : Fin r, u l ∈ P.segQueries sched x j)).card : ℝ)
            = ∑ u : Fin r → ι, ∑ x ∈ F,
                if ∀ l : Fin r, u l ∈ P.segQueries sched x j then (1 : ℝ) else 0 := by
              refine Finset.sum_congr rfl fun u _ => ?_
              simp only [Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one,
                  Nat.cast_zero]
        _ = ∑ x ∈ F, ∑ u : Fin r → ι,
                if ∀ l : Fin r, u l ∈ P.segQueries sched x j then (1 : ℝ) else 0 := by
              rw [Finset.sum_comm]
        _ = ∑ x ∈ F, ((P.segQueries sched x j).card : ℝ) ^ r := by
              refine Finset.sum_congr rfl fun x _ => ?_
              have hcard :
                  (Finset.univ.filter
                      (fun u : Fin r → ι => ∀ l : Fin r, u l ∈ P.segQueries sched x j)).card =
                    (P.segQueries sched x j).card ^ r := by
                have hset :
                    Finset.univ.filter
                        (fun u : Fin r → ι => ∀ l : Fin r, u l ∈ P.segQueries sched x j) =
                      Fintype.piFinset (fun _ : Fin r => P.segQueries sched x j) := by
                  ext u
                  simp [Fintype.mem_piFinset]
                rw [hset, Fintype.card_piFinset]
                simp
              rw [← Nat.cast_pow, ← hcard]
              simp only [Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one,
                  Nat.cast_zero]
    rw [hswap]
    calc
      ∑ x ∈ F, ((P.segQueries sched x j).card : ℝ) ^ r
          ≤ ∑ _x ∈ F, (sched.segLen j : ℝ) ^ r := by
            refine Finset.sum_le_sum fun x _ => ?_
            gcongr
            exact Nat.cast_le.mpr (P.card_segQueries_le sched x j)
      _ = (sched.segLen j : ℝ) ^ r * (F.card : ℝ) := by
            rw [Finset.sum_const, nsmul_eq_mul, mul_comm]

/-! ## Section 6: Unified Uniform `k`-Segment Decomposition Theorem -/

/-- Unified segment-decomposition and higher-moment theorem for a general acyclic Boolean
branching program of length `T = P.length` and space `S` (`|V| ≤ 2 ^ S`), partitioned into
`k ≥ 1` balanced segments of length at most `B = (T + k - 1) / k`. -/
theorem uniform_segment_decomposition_bounds [Fintype ι] [Fintype V] [DecidableEq ι]
    [DecidableEq V] [Nonempty V] (P : BranchingProgram ι V) {S : ℕ} (hS : P.HasSpace S)
    {k : ℕ} (hk : 0 < k) {A : Finset (ι → Bool)} (hA : A.Nonempty)
    {m : ℕ} (hm : 1 ≤ m) (r : ℕ) :
    let sched :=
  uniformSchedule P.length k hk
    (∀ (x : ι → Bool) (j : Fin k), (P.segQueries sched x j).card ≤ (P.length + k - 1) / k) ∧
    (Fintype.card (Fin k → V) ≤ 2 ^ (k * S)) ∧
    (∀ (τ : Fin k → V) (x y : ι → Bool),
      x ∈ P.traceFiber sched A τ → y ∈ P.traceFiber sched A τ → P.eval x = P.eval y) ∧
    ((A.card : ℝ) ^ m ≤ (2 : ℝ) ^ (k * S * (m - 1)) *
      ∑ τ : Fin k → V, ((P.traceFiber sched A τ).card : ℝ) ^ m) ∧
    (∀ j : Fin k,
      ∑ i : ι, P.queryProb sched A j i ^ m ≤
        ∑ τ : Fin k → V, P.traceWeight sched A τ * ∑ i : ι, P.condQueryProb sched A τ j i ^ m) ∧
    (∀ j : Fin k,
      ∑ τ : Fin k → V, P.traceWeight sched A τ * ∑ i : ι, P.condQueryProb sched A τ j i ^ m ≤
        (((P.length + k - 1) / k : ℕ) : ℝ)) ∧
    (∀ (τ : Fin k → V) (j : Fin k),
      ∑ R ∈ (Finset.univ : Finset ι).powersetCard r,
          P.subsetQueryProb sched (P.traceFiber sched A τ) j R ≤
        (((P.length + k - 1) / k).choose r : ℝ)) := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x j
    exact (P.card_segQueries_le (uniformSchedule P.length k hk) x j).trans
      (uniformSchedule_segLen_le P.length k hk j)
  · exact P.card_boundaryTrace_le_of_hasSpace hS k
  · intro τ x y hx hy
    exact P.eval_eq_of_mem_traceFiber hk (uniformSchedule P.length k hk) A τ hx hy
  · exact P.traceFiber_card_moment_bound_of_hasSpace hS (uniformSchedule P.length k hk) A hm
  · intro j
    exact P.sum_queryProb_pow_le_trace_avg (uniformSchedule P.length k hk) hA j m
  · intro j
    exact (P.trace_avg_condQueryProb_pow_le_segLen (uniformSchedule P.length k hk) hA j hm).trans
      (Nat.cast_le.mpr (uniformSchedule_segLen_le P.length k hk j))
  · intro τ j
    exact (P.sum_cond_subsetQueryProb_powersetCard_le
      (uniformSchedule P.length k hk) A τ j r).trans
      (Nat.cast_le.mpr (Nat.choose_le_choose r (uniformSchedule_segLen_le P.length k hk j)))

end BranchingProgram

end PaperLib.Computability.Circuit.BranchingProgramSegments
