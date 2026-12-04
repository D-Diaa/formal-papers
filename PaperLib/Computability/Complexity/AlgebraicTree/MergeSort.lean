module

public import PaperLib.Computability.Complexity.AlgebraicTree.Combinators
public import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# Verified Algebraic Merge Sort, Logarithmic Depth Bounds, and Concrete Witnesses

This module constructs two-way merge (`mergeProg`) and top-down merge sort (`mergeSortProg`)
inside `AlgProg`, proves their permutation invariants, pairwise sortedness under any total
transitive relation, division-safety preservation, and worst-case `Nat.clog 2` / `Real.logb 2`
depth bounds, and supplies concrete separation and tightness witnesses over `ℝ`:

- `mergeProg`: recursive two-way merge of depth `dc * (as.length + bs.length)` with permutation,
  pairwise sortedness, and division-safety preservation.
- `mergeSortProg`: recursive split-and-merge sort of worst-case depth
  `dc * (xs.length * Nat.clog 2 xs.length)` (`hasDepthLe_mergeSortProg`), compiled tree bound
  (`depth_toTree_mergeSortProg_le`), real-logarithmic bound
  `dc * (xs.length * (Real.logb 2 xs.length + 1))` for `1 ≤ xs.length`
  (`depth_toTree_mergeSortProg_le_real`), operational permutation/sortedness, and division-safety
  preservation.
- Concrete witnesses over `ℝ`: `exists_safe_and_unsafe_divTree` (guarded vs unguarded division)
  and `sumLtWitness_adversary_tight` (tight `2`-step lower bound on `Fin 3 → ℝ`), together with
  an internal verification example sorting `[3, 1, 2]` to `[1, 2, 3]` in `AlgProg`.

## Main declarations

- `PaperLib.Computability.mergeProg`, `PaperLib.Computability.allReturns_mergeProg_perm`,
  `PaperLib.Computability.hasDepthLe_mergeProg`, `PaperLib.Computability.mergeProg_runAux_perm`,
  `PaperLib.Computability.mergeProg_runAux_pairwise`,
  `PaperLib.Computability.hasSafeExecFrom_mergeProg`: verified two-way merge combinator.
- `PaperLib.Computability.mergeSortProg`, `PaperLib.Computability.allReturns_mergeSortProg_perm`,
  `PaperLib.Computability.hasDepthLe_mergeSortProg`,
  `PaperLib.Computability.depth_toTree_mergeSortProg_le`,
  `PaperLib.Computability.depth_toTree_mergeSortProg_le_real`,
  `PaperLib.Computability.mergeSortProg_runAux_perm`,
  `PaperLib.Computability.mergeSortProg_runAux_pairwise`,
  `PaperLib.Computability.mergeSortProg_eval_perm`,
  `PaperLib.Computability.mergeSortProg_eval_pairwise`,
  `PaperLib.Computability.hasSafeExecFrom_mergeSortProg`,
  `PaperLib.Computability.hasSafeExec_mergeSortProg`: verified algebraic merge sort and
  logarithmic depth bounds.
- `PaperLib.Computability.exists_safe_and_unsafe_divTree`,
  `PaperLib.Computability.sumLtWitness_adversary_tight`: concrete separation and tightness
  witnesses over `ℝ`.

## References

- Donald E. Knuth, *The Art of Computer Programming, Volume 3: Sorting and Searching*,
  2nd ed., Addison-Wesley, 1997, ISBN 0-201-89685-0.
- Peter Bürgisser, Michael Clausen, and M. Amin Shokrollahi, *Algebraic Complexity Theory*,
  Grundlehren der mathematischen Wissenschaften, vol. 315, Springer-Verlag, Berlin, 1997,
  ISBN 978-3-540-60582-9.
-/

public section

namespace PaperLib.Computability

section MergeSort

/-- Two-way merge program in `AlgProg`, using comparator `cmp` to merge two lists `as` and
`bs`. -/
@[expose] def mergeProg {ι K α : Type*} (cmp : α → α → AlgProg ι K Bool) :
    List α → List α → AlgProg ι K (List α)
  | [], bs => .ret bs
  | a :: as, [] => .ret (a :: as)
  | a :: as, b :: bs =>
      (cmp a b).bind fun takeLeft ↦
        if takeLeft then
          (mergeProg cmp as (b :: bs)).bind fun rest ↦ .ret (a :: rest)
        else
          (mergeProg cmp (a :: as) bs).bind fun rest ↦ .ret (b :: rest)
termination_by as bs => as.length + bs.length

/-- Merge with empty left list returns `bs`. -/
@[simp, grind =]
lemma mergeProg_nil_left {ι K α : Type*} (cmp : α → α → AlgProg ι K Bool) (bs : List α) :
    mergeProg cmp [] bs = .ret bs := by
  rw [mergeProg]

/-- Merge with empty right list returns `as`. -/
@[simp, grind =]
lemma mergeProg_nil_right {ι K α : Type*} (cmp : α → α → AlgProg ι K Bool) (as : List α) :
    mergeProg cmp as [] = .ret as := by
  cases as <;> rw [mergeProg]

/-- Step equation of `mergeProg` on two nonempty lists. -/
@[simp, grind =]
lemma mergeProg_cons_cons {ι K α : Type*} (cmp : α → α → AlgProg ι K Bool) (a b : α)
    (as bs : List α) :
    mergeProg cmp (a :: as) (b :: bs) =
      (cmp a b).bind fun takeLeft ↦
        if takeLeft then
          (mergeProg cmp as (b :: bs)).bind fun rest ↦ .ret (a :: rest)
        else
          (mergeProg cmp (a :: as) bs).bind fun rest ↦ .ret (b :: rest) := by
  rw [mergeProg]

/-- Every list returned by `mergeProg cmp as bs` is a permutation of `as ++ bs`. -/
lemma allReturns_mergeProg_perm {ι K α : Type*} (cmp : α → α → AlgProg ι K Bool)
    (as bs : List α) :
    (mergeProg cmp as bs).AllReturns (fun zs ↦ zs.Perm (as ++ bs)) := by
  match as, bs with
  | [], bs =>
    rw [mergeProg_nil_left, AlgProg.allReturns_ret, List.nil_append]
  | a :: as, [] =>
    rw [mergeProg_nil_right, AlgProg.allReturns_ret, List.append_nil]
  | a :: as, b :: bs =>
    rw [mergeProg_cons_cons]
    refine (cmp a b).allReturns_true.bind fun takeLeft _ ↦ ?_
    cases takeLeft
    · simp only [Bool.false_eq_true, ↓reduceIte]
      refine (allReturns_mergeProg_perm cmp (a :: as) bs).bind fun rest hrest ↦ ?_
      rw [AlgProg.allReturns_ret]
      exact (hrest.cons b).trans List.perm_middle.symm
    · simp only [↓reduceIte]
      refine (allReturns_mergeProg_perm cmp as (b :: bs)).bind fun rest hrest ↦ ?_
      rw [AlgProg.allReturns_ret]
      exact hrest.cons a
termination_by as.length + bs.length

/-- Worst-case depth bound `dc * (as.length + bs.length)` for `mergeProg`. -/
lemma hasDepthLe_mergeProg {ι K α : Type*} {cmp : α → α → AlgProg ι K Bool} {dc : ℕ}
    (hcmp : ∀ a b, (cmp a b).HasDepthLe dc) (as bs : List α) :
    (mergeProg cmp as bs).HasDepthLe (dc * (as.length + bs.length)) := by
  match as, bs with
  | [], bs =>
    rw [mergeProg_nil_left]
    exact (AlgProg.hasDepthLe_ret _ _).mpr trivial
  | a :: as, [] =>
    rw [mergeProg_nil_right]
    exact (AlgProg.hasDepthLe_ret _ _).mpr trivial
  | a :: as, b :: bs =>
    rw [mergeProg_cons_cons]
    have hsum : dc + (dc * (as.length + bs.length + 1) + 0) =
        dc * ((a :: as).length + (b :: bs).length) := by
      simp only [List.length_cons]
      ring
    rw [← hsum]
    refine (hcmp a b).bind fun takeLeft ↦ ?_
    cases takeLeft
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hl : dc * ((a :: as).length + bs.length) + 0 =
          dc * (as.length + bs.length + 1) + 0 := by
        simp only [List.length_cons]
        ring
      rw [← hl]
      exact (hasDepthLe_mergeProg hcmp (a :: as) bs).bind fun _ ↦
        (AlgProg.hasDepthLe_ret _ 0).mpr trivial
    · simp only [↓reduceIte]
      have hr : dc * (as.length + (b :: bs).length) + 0 =
          dc * (as.length + bs.length + 1) + 0 := by
        simp only [List.length_cons]
        ring
      rw [← hr]
      exact (hasDepthLe_mergeProg hcmp as (b :: bs)).bind fun _ ↦
        (AlgProg.hasDepthLe_ret _ 0).mpr trivial
termination_by as.length + bs.length

/-- Operational permutation correctness of `mergeProg`. -/
lemma mergeProg_runAux_perm {ι K α : Type*} [Field K] [LinearOrder K]
    (cmp : α → α → AlgProg ι K Bool) (as bs : List α) (x : ι → K) (k : ℕ) (env : ℕ → K) :
    ((mergeProg cmp as bs).runAux x k env).1.Perm (as ++ bs) :=
  (allReturns_mergeProg_perm cmp as bs).runAux x k env

private lemma pairwise_cons_of_perm_append {α : Type*} {le : α → α → Prop}
    {a : α} {xs ys rest : List α} (hrest : rest.Perm (xs ++ ys))
    (hpair : rest.Pairwise le) (hx : ∀ z ∈ xs, le a z) (hy : ∀ z ∈ ys, le a z) :
    (a :: rest).Pairwise le := by
  rw [List.pairwise_cons]
  refine ⟨fun z hz ↦ ?_, hpair⟩
  rcases List.mem_append.mp (hrest.mem_iff.mp hz) with hzx | hzy
  · exact hx z hzx
  · exact hy z hzy

/-- Operational sortedness of `mergeProg` under total, transitive `le`. -/
theorem mergeProg_runAux_pairwise {ι K α : Type*} [Field K] [LinearOrder K]
    {le : α → α → Prop} (htot : ∀ a b, le a b ∨ le b a) [IsTrans α le]
    {cmp : α → α → AlgProg ι K Bool} {as bs : List α} {x : ι → K} {k : ℕ} {env : ℕ → K}
    (has : as.Pairwise le) (hbs : bs.Pairwise le)
    (hcmp : ∀ a b k' env', k ≤ k' → (∀ j < k, env' j = env j) →
      (((cmp a b).runAux x k' env').1 = true ↔ le a b)) :
    ((mergeProg cmp as bs).runAux x k env).1.Pairwise le := by
  match as, bs with
  | [], bs => simpa using hbs
  | a :: as, [] => simpa using has
  | a :: as, b :: bs =>
    rw [mergeProg_cons_cons, AlgProg.runAux_bind]
    set r := (cmp a b).runAux x k env
    have hk1 : k ≤ r.2.1 := AlgProg.le_runAux_reg _ x k env
    have henv1 : ∀ j < k, r.2.2 j = env j := fun j hj ↦ AlgProg.runAux_env_eq_of_lt _ x k env hj
    have hcmp1 : ∀ a' b' k' env', r.2.1 ≤ k' → (∀ j < r.2.1, env' j = r.2.2 j) →
        (((cmp a' b').runAux x k' env').1 = true ↔ le a' b') := by
      intro a' b' k' env' hk' henv'
      exact hcmp a' b' k' env' (hk1.trans hk') fun j hj ↦
        (henv' j (lt_of_lt_of_le hj hk1)).trans (henv1 j hj)
    have hr_iff : r.1 = true ↔ le a b := hcmp a b k env le_rfl (fun _ _ ↦ rfl)
    cases htake : r.1
    · simp only [htake, Bool.false_eq_true, ↓reduceIte, AlgProg.runAux_bind, AlgProg.runAux_ret]
      have hnot : ¬ le a b := fun hab ↦ Bool.false_ne_true (htake ▸ hr_iff.mpr hab)
      have hba : le b a := (htot a b).resolve_left hnot
      have hrest := mergeProg_runAux_pairwise htot has hbs.of_cons hcmp1
      have hperm := mergeProg_runAux_perm cmp (a :: as) bs x r.2.1 r.2.2
      exact pairwise_cons_of_perm_append hperm hrest
        (fun z hz ↦ by
          rcases List.mem_cons.mp hz with rfl | hzas
          · exact hba
          · exact _root_.trans hba ((List.pairwise_cons.mp has).1 z hzas))
        (fun z hz ↦ (List.pairwise_cons.mp hbs).1 z hz)
    · simp only [htake, ↓reduceIte, AlgProg.runAux_bind, AlgProg.runAux_ret]
      have hab : le a b := hr_iff.mp htake
      have hrest := mergeProg_runAux_pairwise htot has.of_cons hbs hcmp1
      have hperm := mergeProg_runAux_perm cmp as (b :: bs) x r.2.1 r.2.2
      exact pairwise_cons_of_perm_append hperm hrest
        (fun z hz ↦ (List.pairwise_cons.mp has).1 z hz)
        (fun z hz ↦ by
          rcases List.mem_cons.mp hz with rfl | hzbs
          · exact hab
          · exact _root_.trans hab ((List.pairwise_cons.mp hbs).1 z hzbs))
termination_by as.length + bs.length

/-- Division safety preservation for `mergeProg`. -/
lemma hasSafeExecFrom_mergeProg {ι K α : Type*} [Field K] [LinearOrder K]
    {cmp : α → α → AlgProg ι K Bool} (as bs : List α) {k : ℕ} {x : ι → K} {env : ℕ → K}
    (hsafe : ∀ a b k' env', k ≤ k' → (∀ j < k, env' j = env j) →
      (cmp a b).HasSafeExecFrom k' x env') :
    (mergeProg cmp as bs).HasSafeExecFrom k x env := by
  match as, bs with
  | [], bs =>
    rw [mergeProg_nil_left]
    exact (AlgProg.hasSafeExecFrom_ret k x env bs).mpr trivial
  | a :: as, [] =>
    rw [mergeProg_nil_right]
    exact (AlgProg.hasSafeExecFrom_ret k x env (a :: as)).mpr trivial
  | a :: as, b :: bs =>
    rw [mergeProg_cons_cons, AlgProg.hasSafeExecFrom_bind]
    refine ⟨hsafe a b k env le_rfl (fun _ _ ↦ rfl), ?_⟩
    set r := (cmp a b).runAux x k env
    have hk1 : k ≤ r.2.1 := AlgProg.le_runAux_reg _ x k env
    have henv1 : ∀ j < k, r.2.2 j = env j := fun j hj ↦ AlgProg.runAux_env_eq_of_lt _ x k env hj
    have hsafe1 : ∀ a' b' k' env', r.2.1 ≤ k' → (∀ j < r.2.1, env' j = r.2.2 j) →
        (cmp a' b').HasSafeExecFrom k' x env' := by
      intro a' b' k' env' hk' henv'
      exact hsafe a' b' k' env' (hk1.trans hk') fun j hj ↦
        (henv' j (lt_of_lt_of_le hj hk1)).trans (henv1 j hj)
    cases r.1
    · simp only [Bool.false_eq_true, ↓reduceIte, AlgProg.hasSafeExecFrom_bind,
        AlgProg.hasSafeExecFrom_ret, and_true]
      exact hasSafeExecFrom_mergeProg (a :: as) bs hsafe1
    · simp only [↓reduceIte, AlgProg.hasSafeExecFrom_bind, AlgProg.hasSafeExecFrom_ret, and_true]
      exact hasSafeExecFrom_mergeProg as (b :: bs) hsafe1
termination_by as.length + bs.length

/-- Top-down merge sort program in `AlgProg`, splitting lists of length at least `2` at
`xs.length / 2`. -/
@[expose] def mergeSortProg {ι K α : Type*} (cmp : α → α → AlgProg ι K Bool) (xs : List α) :
    AlgProg ι K (List α) :=
  if h : xs.length ≤ 1 then
    .ret xs
  else
    let mid := xs.length / 2
    (mergeSortProg cmp (xs.take mid)).bind fun left ↦
      (mergeSortProg cmp (xs.drop mid)).bind fun right ↦
        mergeProg cmp left right
termination_by xs.length
decreasing_by
  · simp only [List.length_take]; omega
  · simp only [List.length_drop]; omega

/-- Base case `xs.length ≤ 1` for `mergeSortProg`. -/
lemma mergeSortProg_of_length_le_one {ι K α : Type*} (cmp : α → α → AlgProg ι K Bool)
    {xs : List α} (h : xs.length ≤ 1) : mergeSortProg cmp xs = .ret xs := by
  rw [mergeSortProg]
  split_ifs
  rfl

/-- Recursive case `2 ≤ xs.length` for `mergeSortProg`. -/
lemma mergeSortProg_of_two_le_length {ι K α : Type*} (cmp : α → α → AlgProg ι K Bool)
    {xs : List α} (h : 2 ≤ xs.length) :
    mergeSortProg cmp xs =
      (mergeSortProg cmp (xs.take (xs.length / 2))).bind fun left ↦
        (mergeSortProg cmp (xs.drop (xs.length / 2))).bind fun right ↦
          mergeProg cmp left right := by
  rw [mergeSortProg]
  split_ifs with hle
  · omega
  · rfl

/-- Every list returned by `mergeSortProg cmp xs` is a permutation of `xs`. -/
lemma allReturns_mergeSortProg_perm {ι K α : Type*} (cmp : α → α → AlgProg ι K Bool)
    (xs : List α) :
    (mergeSortProg cmp xs).AllReturns (fun ys ↦ ys.Perm xs) := by
  by_cases h : xs.length ≤ 1
  · rw [mergeSortProg_of_length_le_one cmp h, AlgProg.allReturns_ret]
  · have hge2 : 2 ≤ xs.length := Nat.lt_of_not_ge h
    rw [mergeSortProg_of_two_le_length cmp hge2]
    refine (allReturns_mergeSortProg_perm cmp (xs.take (xs.length / 2))).bind fun left hl ↦ ?_
    refine (allReturns_mergeSortProg_perm cmp (xs.drop (xs.length / 2))).bind fun right hr ↦ ?_
    refine (allReturns_mergeProg_perm cmp left right).mono fun zs hzs ↦ ?_
    exact hzs.trans ((hl.append hr).trans (List.take_append_drop _ _ ▸ List.Perm.refl _))
termination_by xs.length
decreasing_by
  · simp only [List.length_take]; omega
  · simp only [List.length_drop]; omega

/-- Worst-case depth bound `dc * (xs.length * Nat.clog 2 xs.length)` for `mergeSortProg`. -/
theorem hasDepthLe_mergeSortProg {ι K α : Type*} {cmp : α → α → AlgProg ι K Bool} {dc : ℕ}
    (hcmp : ∀ a b, (cmp a b).HasDepthLe dc) (xs : List α) :
    (mergeSortProg cmp xs).HasDepthLe (dc * (xs.length * Nat.clog 2 xs.length)) := by
  by_cases h : xs.length ≤ 1
  · rw [mergeSortProg_of_length_le_one cmp h]
    exact (AlgProg.hasDepthLe_ret _ _).mpr trivial
  · have hge2 : 2 ≤ xs.length := Nat.lt_of_not_ge h
    rw [mergeSortProg_of_two_le_length cmp hge2]
    set mid := xs.length / 2
    set l := xs.take mid
    set r := xs.drop mid
    have hl_len : l.length = mid := List.length_take_of_le (Nat.div_le_self xs.length 2)
    have hr_len : r.length = (xs.length + 1) / 2 := by
      simp only [r, List.length_drop]
      omega
    have hclog : Nat.clog 2 xs.length = Nat.clog 2 ((xs.length + 1) / 2) + 1 := by
      rw [Nat.clog_of_two_le (by omega : 1 < 2) hge2,
        show (xs.length + 2 - 1) / 2 = (xs.length + 1) / 2 by omega]
    have hl_clog : Nat.clog 2 l.length ≤ Nat.clog 2 ((xs.length + 1) / 2) :=
      Nat.clog_mono_right 2 (by rw [hl_len]; omega)
    have hr_clog : Nat.clog 2 r.length = Nat.clog 2 ((xs.length + 1) / 2) := by rw [hr_len]
    set c := Nat.clog 2 ((xs.length + 1) / 2)
    have hdl : (mergeSortProg cmp l).HasDepthLe (dc * (l.length * c)) :=
      (hasDepthLe_mergeSortProg hcmp l).mono
        (Nat.mul_le_mul_left dc (Nat.mul_le_mul_left l.length hl_clog))
    have hdr : (mergeSortProg cmp r).HasDepthLe (dc * (r.length * c)) := by
      rw [← hr_clog]
      exact hasDepthLe_mergeSortProg hcmp r
    have htot_eq :
        dc * (l.length * c) + (dc * (r.length * c) + dc * xs.length) =
          dc * (xs.length * Nat.clog 2 xs.length) := by
      have hsum : l.length + r.length = xs.length := by rw [hl_len, hr_len]; omega
      rw [hclog, ← hsum]
      ring
    rw [← htot_eq]
    refine hdl.bind_of_allReturns (allReturns_mergeSortProg_perm cmp l) fun left hleft ↦ ?_
    refine hdr.bind_of_allReturns (allReturns_mergeSortProg_perm cmp r) fun right hright ↦ ?_
    have hmerge_len : left.length + right.length = xs.length := by
      rw [hleft.length_eq, hright.length_eq, hl_len, hr_len]
      omega
    rw [← hmerge_len]
    exact hasDepthLe_mergeProg hcmp left right
termination_by xs.length
decreasing_by
  · simp only [List.length_take]; omega
  · simp only [List.length_drop]; omega

/-- Worst-case compiled tree depth bound `dc * (xs.length * Nat.clog 2 xs.length)` for
`mergeSortProg`. -/
theorem depth_toTree_mergeSortProg_le {ι K α : Type*} {cmp : α → α → AlgProg ι K Bool}
    {dc : ℕ} (hcmp : ∀ a b, (cmp a b).HasDepthLe dc) (xs : List α) (k : ℕ) :
    ((mergeSortProg cmp xs).toTree k).depth ≤ dc * (xs.length * Nat.clog 2 xs.length) :=
  (hasDepthLe_mergeSortProg hcmp xs).depth_toTree_le k

/-- Real-logarithmic depth bound `dc * (xs.length * (Real.logb 2 xs.length + 1))` for compiled
`mergeSortProg` trees whenever `1 ≤ xs.length`. -/
theorem depth_toTree_mergeSortProg_le_real {ι K α : Type*} {cmp : α → α → AlgProg ι K Bool}
    {dc : ℕ} (hcmp : ∀ a b, (cmp a b).HasDepthLe dc) {xs : List α} (hxs : 1 ≤ xs.length)
    (k : ℕ) :
    (((mergeSortProg cmp xs).toTree k).depth : ℝ) ≤
      (dc : ℝ) * ((xs.length : ℝ) * (Real.logb 2 xs.length + 1)) := by
  have hnat : ((mergeSortProg cmp xs).toTree k).depth ≤ dc * (xs.length * Nat.clog 2 xs.length) :=
    depth_toTree_mergeSortProg_le hcmp xs k
  have hcast : (((mergeSortProg cmp xs).toTree k).depth : ℝ) ≤
      (dc : ℝ) * ((xs.length : ℝ) * (Nat.clog 2 xs.length : ℝ)) := by exact_mod_cast hnat
  have hlog_nn : 0 ≤ Real.logb 2 (xs.length : ℝ) :=
    Real.logb_nonneg one_lt_two (Nat.one_le_cast.mpr hxs)
  have hclog_real : (Nat.clog 2 xs.length : ℝ) ≤ Real.logb 2 xs.length + 1 := by
    rw [← Real.natCeil_logb_natCast 2 xs.length]
    exact (Nat.ceil_lt_add_one hlog_nn).le
  refine hcast.trans ?_
  gcongr

/-- Operational permutation invariant of `mergeSortProg`. -/
theorem mergeSortProg_runAux_perm {ι K α : Type*} [Field K] [LinearOrder K]
    (cmp : α → α → AlgProg ι K Bool) (xs : List α) (x : ι → K) (k : ℕ) (env : ℕ → K) :
    ((mergeSortProg cmp xs).runAux x k env).1.Perm xs :=
  (allReturns_mergeSortProg_perm cmp xs).runAux x k env

/-- Operational sortedness of `mergeSortProg` under total, transitive `le`. -/
theorem mergeSortProg_runAux_pairwise {ι K α : Type*} [Field K] [LinearOrder K]
    {le : α → α → Prop} (htot : ∀ a b, le a b ∨ le b a) [IsTrans α le]
    {cmp : α → α → AlgProg ι K Bool} (xs : List α) {x : ι → K} {k : ℕ} {env : ℕ → K}
    (hcmp : ∀ a b k' env', k ≤ k' → (∀ j < k, env' j = env j) →
      (((cmp a b).runAux x k' env').1 = true ↔ le a b)) :
    ((mergeSortProg cmp xs).runAux x k env).1.Pairwise le := by
  by_cases h : xs.length ≤ 1
  · rw [mergeSortProg_of_length_le_one cmp h, AlgProg.runAux_ret]
    match xs, h with
    | [], _ => exact List.Pairwise.nil
    | [a], _ => exact List.pairwise_singleton le a
  · have hge2 : 2 ≤ xs.length := Nat.lt_of_not_ge h
    rw [mergeSortProg_of_two_le_length cmp hge2, AlgProg.runAux_bind]
    set l := xs.take (xs.length / 2)
    set r := xs.drop (xs.length / 2)
    set r₁ := (mergeSortProg cmp l).runAux x k env
    have hk1 : k ≤ r₁.2.1 := AlgProg.le_runAux_reg _ x k env
    have henv1 : ∀ j < k, r₁.2.2 j = env j := fun j hj ↦ AlgProg.runAux_env_eq_of_lt _ x k env hj
    have hcmp1 : ∀ a b k' env', r₁.2.1 ≤ k' → (∀ j < r₁.2.1, env' j = r₁.2.2 j) →
        (((cmp a b).runAux x k' env').1 = true ↔ le a b) := by
      intro a b k' env' hk' henv'
      exact hcmp a b k' env' (hk1.trans hk') fun j hj ↦
        (henv' j (lt_of_lt_of_le hj hk1)).trans (henv1 j hj)
    have hl_pair := mergeSortProg_runAux_pairwise htot l hcmp
    have hr_pair := mergeSortProg_runAux_pairwise htot r hcmp1
    rw [AlgProg.runAux_bind]
    set r₂ := (mergeSortProg cmp r).runAux x r₁.2.1 r₁.2.2
    have hk2 : r₁.2.1 ≤ r₂.2.1 := AlgProg.le_runAux_reg _ x r₁.2.1 r₁.2.2
    have henv2 : ∀ j < r₁.2.1, r₂.2.2 j = r₁.2.2 j :=
      fun j hj ↦ AlgProg.runAux_env_eq_of_lt _ x r₁.2.1 r₁.2.2 hj
    have hcmp2 : ∀ a b k' env', r₂.2.1 ≤ k' → (∀ j < r₂.2.1, env' j = r₂.2.2 j) →
        (((cmp a b).runAux x k' env').1 = true ↔ le a b) := by
      intro a b k' env' hk' henv'
      exact hcmp1 a b k' env' (hk2.trans hk') fun j hj ↦
        (henv' j (lt_of_lt_of_le hj hk2)).trans (henv2 j hj)
    exact mergeProg_runAux_pairwise htot hl_pair hr_pair hcmp2
termination_by xs.length
decreasing_by
  · simp only [List.length_take]; omega
  · simp only [List.length_drop]; omega

/-- Root permutation invariant of `mergeSortProg`. -/
theorem mergeSortProg_eval_perm {ι K α : Type*} [Field K] [LinearOrder K]
    (cmp : α → α → AlgProg ι K Bool) (xs : List α) (x : ι → K) :
    ((mergeSortProg cmp xs).eval x).Perm xs := by
  rw [AlgProg.eval_apply]
  exact mergeSortProg_runAux_perm cmp xs x 0 (fun _ ↦ 0)

/-- Root sortedness of `mergeSortProg`. -/
theorem mergeSortProg_eval_pairwise {ι K α : Type*} [Field K] [LinearOrder K]
    {le : α → α → Prop} (htot : ∀ a b, le a b ∨ le b a) [IsTrans α le]
    {cmp : α → α → AlgProg ι K Bool} (xs : List α) {x : ι → K}
    (hcmp : ∀ a b k' env', (((cmp a b).runAux x k' env').1 = true ↔ le a b)) :
    ((mergeSortProg cmp xs).eval x).Pairwise le := by
  rw [AlgProg.eval_apply]
  exact mergeSortProg_runAux_pairwise htot xs fun a b k' env' _ _ ↦ hcmp a b k' env'

/-- Division safety preservation for `mergeSortProg`. -/
theorem hasSafeExecFrom_mergeSortProg {ι K α : Type*} [Field K] [LinearOrder K]
    {cmp : α → α → AlgProg ι K Bool} (xs : List α) {k : ℕ} {x : ι → K} {env : ℕ → K}
    (hsafe : ∀ a b k' env', k ≤ k' → (∀ j < k, env' j = env j) →
      (cmp a b).HasSafeExecFrom k' x env') :
    (mergeSortProg cmp xs).HasSafeExecFrom k x env := by
  by_cases h : xs.length ≤ 1
  · rw [mergeSortProg_of_length_le_one cmp h]
    exact (AlgProg.hasSafeExecFrom_ret k x env xs).mpr trivial
  · have hge2 : 2 ≤ xs.length := Nat.lt_of_not_ge h
    rw [mergeSortProg_of_two_le_length cmp hge2, AlgProg.hasSafeExecFrom_bind]
    set l := xs.take (xs.length / 2)
    set r := xs.drop (xs.length / 2)
    refine ⟨hasSafeExecFrom_mergeSortProg l hsafe, ?_⟩
    set r₁ := (mergeSortProg cmp l).runAux x k env
    have hk1 : k ≤ r₁.2.1 := AlgProg.le_runAux_reg _ x k env
    have henv1 : ∀ j < k, r₁.2.2 j = env j := fun j hj ↦ AlgProg.runAux_env_eq_of_lt _ x k env hj
    have hsafe1 : ∀ a b k' env', r₁.2.1 ≤ k' → (∀ j < r₁.2.1, env' j = r₁.2.2 j) →
        (cmp a b).HasSafeExecFrom k' x env' := by
      intro a b k' env' hk' henv'
      exact hsafe a b k' env' (hk1.trans hk') fun j hj ↦
        (henv' j (lt_of_lt_of_le hj hk1)).trans (henv1 j hj)
    rw [AlgProg.hasSafeExecFrom_bind]
    refine ⟨hasSafeExecFrom_mergeSortProg r hsafe1, ?_⟩
    set r₂ := (mergeSortProg cmp r).runAux x r₁.2.1 r₁.2.2
    have hk2 : r₁.2.1 ≤ r₂.2.1 := AlgProg.le_runAux_reg _ x r₁.2.1 r₁.2.2
    have henv2 : ∀ j < r₁.2.1, r₂.2.2 j = r₁.2.2 j :=
      fun j hj ↦ AlgProg.runAux_env_eq_of_lt _ x r₁.2.1 r₁.2.2 hj
    refine hasSafeExecFrom_mergeProg r₁.1 r₂.1 fun a b k' env' hk' henv' ↦ ?_
    exact hsafe1 a b k' env' (hk2.trans hk') fun j hj ↦
      (henv' j (lt_of_lt_of_le hj hk2)).trans (henv2 j hj)
termination_by xs.length
decreasing_by
  · simp only [List.length_take]; omega
  · simp only [List.length_drop]; omega

/-- Root division safety for `mergeSortProg` whenever `cmp` is safe everywhere. -/
theorem hasSafeExec_mergeSortProg {ι K α : Type*} [Field K] [LinearOrder K]
    {cmp : α → α → AlgProg ι K Bool} (xs : List α) (x : ι → K)
    (hsafe : ∀ a b k' env', (cmp a b).HasSafeExecFrom k' x env') :
    (mergeSortProg cmp xs).HasSafeExec x :=
  (AlgProg.hasSafeExec_iff).mpr
    (hasSafeExecFrom_mergeSortProg xs fun a b k' env' _ _ ↦ hsafe a b k' env')

end MergeSort

section Witnesses

/-- Concrete witness separating division-safe guarded trees from unguarded division trees over
`Fin 2 → ℝ`. -/
theorem exists_safe_and_unsafe_divTree :
    ∃ (T_safe T_unsafe : AlgCompTree (Fin 2) ℝ Bool),
      (∀ x, T_safe.IsSafeOn x) ∧ ∃ x₀, ¬ T_unsafe.IsSafeOn x₀ := by
  refine ⟨.branchLt (.const 0) (.input 1) (.comp .div (.input 0) (.input 1) (.ret true))
      (.ret false), .comp .div (.input 0) (.input 1) (.ret true), fun x ↦ ?_,
    fun i ↦ if i = 0 then 1 else 0, ?_⟩
  · rw [AlgCompTree.isSafeOn_iff, AlgCompTree.isSafeOnAux_branchLt, AlgOperand.eval_const,
      AlgOperand.eval_input]
    split_ifs with h
    · rw [AlgCompTree.isSafeOnAux_comp, AlgOperand.eval_input]
      exact ⟨fun _ ↦ ne_of_gt h, (AlgCompTree.isSafeOnAux_ret _ _ _ _).mpr trivial⟩
    · exact (AlgCompTree.isSafeOnAux_ret _ _ _ _).mpr trivial
  · rw [AlgCompTree.isSafeOn_iff, AlgCompTree.isSafeOnAux_comp]
    simp

/-- Tight adversary witness on `Fin 3 → ℝ`: a `2`-step computation tree deciding
`x 0 + x 1 < x 2` is sensitive to all `3` coordinates at `0`, so the adversary bound gives
`3 ≤ 2 * T.steps 0` (hence `2 ≤ T.steps 0`), matching `T.steps 0 = 2`. -/
theorem sumLtWitness_adversary_tight :
    ∃ (T : AlgCompTree (Fin 3) ℝ Bool) (Sol : (Fin 3 → ℝ) → Bool → Prop),
      (∀ x, Sol x (T.eval x)) ∧
        (∀ j : Fin 3, ∃ v : ℝ, ¬ Sol (Function.update 0 j v) (T.eval 0)) ∧
        3 ≤ 2 * T.steps 0 ∧ T.steps 0 = 2 := by
  let T : AlgCompTree (Fin 3) ℝ Bool :=
    .comp .add (.input 0) (.input 1) (.branchLt (.var 0) (.input 2) (.ret true) (.ret false))
  let Sol : (Fin 3 → ℝ) → Bool → Prop := fun x b ↦ b = decide (x 0 + x 1 < x 2)
  have hsol : ∀ x, Sol x (T.eval x) := by
    intro x
    simp only [T, Sol, AlgCompTree.eval_apply, AlgCompTree.evalAux_comp, AlgOperand.eval_input,
      AlgBinOp.apply_add, AlgCompTree.evalAux_branchLt, AlgOperand.eval_var,
      Function.update_self, AlgCompTree.evalAux_ret]
    split_ifs with h <;> simp [h]
  have hsens : ∀ j : Fin 3, ∃ v : ℝ, ¬ Sol (Function.update 0 j v) (T.eval 0) := by
    intro j
    have hev0 : T.eval 0 = false := by
      simp [T, AlgCompTree.eval_apply]
    match j with
    | ⟨0, _⟩ => refine ⟨-1, ?_⟩; simp [Sol, hev0]
    | ⟨1, _⟩ => refine ⟨-1, ?_⟩; simp [Sol, hev0]
    | ⟨2, _⟩ => refine ⟨1, ?_⟩; simp [Sol, hev0]
  have hbound : 3 ≤ 2 * T.steps 0 :=
    T.fin_le_two_mul_steps_of_single_coord_sensitive Sol hsol 0 hsens
  have hsteps : T.steps 0 = 2 := by
    simp [T, AlgCompTree.steps_apply]
  exact ⟨T, Sol, hsol, hsens, hbound, hsteps⟩

/-- Explicit `mergeSortProg` sorting witness on the 3-element list of reals `[3, 1, 2]`: evaluates
to `[1, 2, 3]`, is pairwise ordered and a permutation, is division-safe, and compiles to depth
at most `6`. -/
private theorem mergeSortProg_real_witness :
    let cmp : ℝ → ℝ → AlgProg (Fin 0) ℝ Bool := fun a b ↦ cmpLe (.const a) (.const b)
    let p := mergeSortProg cmp [(3 : ℝ), 1, 2]
    p.eval Fin.elim0 = [(1 : ℝ), 2, 3] ∧
      (p.eval Fin.elim0).Pairwise (· ≤ ·) ∧
      (p.eval Fin.elim0).Perm [(3 : ℝ), 1, 2] ∧
      p.HasSafeExec Fin.elim0 ∧
      (p.toTree 0).depth ≤ 6 := by
  let cmp : ℝ → ℝ → AlgProg (Fin 0) ℝ Bool := fun a b ↦ cmpLe (.const a) (.const b)
  let p := mergeSortProg cmp [(3 : ℝ), 1, 2]
  have heval : p.eval Fin.elim0 = [(1 : ℝ), 2, 3] := by
    dsimp only [p]
    rw [AlgProg.eval_apply, mergeSortProg_of_two_le_length cmp (by decide), AlgProg.runAux_bind]
    have hl : (mergeSortProg cmp [(3 : ℝ)]).runAux Fin.elim0 0 (fun _ ↦ 0) =
        ([(3 : ℝ)], 0, fun _ ↦ 0) := by
      rw [mergeSortProg_of_length_le_one cmp (by simp)]
      rfl
    have hr : (mergeSortProg cmp [(1 : ℝ), 2]).runAux Fin.elim0 0 (fun _ ↦ 0) =
        ([(1 : ℝ), 2], 0, fun _ ↦ 0) := by
      rw [mergeSortProg_of_two_le_length cmp (by simp), AlgProg.runAux_bind]
      have h1 : (mergeSortProg cmp [(1 : ℝ)]).runAux Fin.elim0 0 (fun _ ↦ 0) =
          ([(1 : ℝ)], 0, fun _ ↦ 0) := by
        rw [mergeSortProg_of_length_le_one cmp (by simp)]; rfl
      have h2 : (mergeSortProg cmp [(2 : ℝ)]).runAux Fin.elim0 0 (fun _ ↦ 0) =
          ([(2 : ℝ)], 0, fun _ ↦ 0) := by
        rw [mergeSortProg_of_length_le_one cmp (by simp)]; rfl
      simp [cmp, h1, h2, AlgProg.runAux_bind]
    have htake : ([(3 : ℝ), 1, 2].take ([(3 : ℝ), 1, 2].length / 2)) = [(3 : ℝ)] := by simp
    have hdrop : ([(3 : ℝ), 1, 2].drop ([(3 : ℝ), 1, 2].length / 2)) = [(1 : ℝ), 2] := by simp
    rw [htake, hdrop, hl, AlgProg.runAux_bind, hr]
    simp only [mergeProg_cons_cons, AlgProg.runAux_bind, cmp, runAux_cmpLe, AlgOperand.eval_const]
    norm_num
    simp only [AlgProg.runAux_bind, runAux_cmpLe, AlgOperand.eval_const]
    norm_num
  have hperm : (p.eval Fin.elim0).Perm [(3 : ℝ), 1, 2] :=
    mergeSortProg_eval_perm cmp [(3 : ℝ), 1, 2] Fin.elim0
  have hpair : (p.eval Fin.elim0).Pairwise (· ≤ ·) := by
    refine mergeSortProg_eval_pairwise le_total [(3 : ℝ), 1, 2] fun a b k' env' ↦ ?_
    simp only [cmp, runAux_cmpLe, AlgOperand.eval_const]
    exact ⟨of_decide_eq_true, decide_eq_true⟩
  have hsafe : p.HasSafeExec Fin.elim0 :=
    hasSafeExec_mergeSortProg [(3 : ℝ), 1, 2] Fin.elim0 fun a b k' env' ↦
      hasSafeExecFrom_cmpLe (.const a) (.const b) k' Fin.elim0 env'
  have hdepth : (p.toTree 0).depth ≤ 6 := by
    have hd := depth_toTree_mergeSortProg_le
      (fun a b ↦ hasDepthLe_cmpLe (ι := Fin 0) (.const a) (.const b)) [(3 : ℝ), 1, 2] 0
    have hclog3 : Nat.clog 2 3 = 2 := by
      rw [Nat.clog_of_two_le (by omega) (by omega), Nat.clog_of_two_le (by omega) (by omega)]
      simp
    simpa [hclog3] using hd
  exact ⟨heval, hpair, hperm, hsafe, hdepth⟩

end Witnesses

end PaperLib.Computability
