module

public import PaperLib.NumberTheory.Additive.AdditionChain.Basic

/-!
# $k$-Brauer Chains and Ordered $k$-Brauer Schemes

This module develops $k$-Brauer chains and ordered $k$-Brauer schemes (also known as
$k$-addition graphs) of length `n`, together with the specialization `k = 2` to classical
addition and Brauer (star) chains, surjectivity of the realization map for general `k`, the
bijection and equivalence for `k = 2`, and non-injectivity for `k ≥ 3` and `n ≥ 2`. All
definitions and theorems are verified under standard Lean axioms.

## Main definitions

- `PaperLib.Nat.KBrauerChain`, `PaperLib.Nat.KBrauerChain.target`,
  `PaperLib.Nat.KBrauerChain.toAdditionChain`: $k$-Brauer chains of length `n`, their targets,
  and the embedding of `2`-Brauer chains into `PaperLib.Nat.AdditionChain`.
- `PaperLib.Nat.KBrauerScheme`, `PaperLib.Nat.KBrauerScheme.evalAt`,
  `PaperLib.Nat.KBrauerScheme.val`, `PaperLib.Nat.KBrauerScheme.target`,
  `PaperLib.Nat.KBrauerScheme.toKBrauerChain`, `PaperLib.Nat.KBrauerScheme.toAdditionChain`,
  `PaperLib.Nat.KBrauerScheme.twoSchemeEquivBrauerChain`: ordered $k$-Brauer schemes (pointer
  representations), recursive sequence evaluation, realization maps to `k`-Brauer chains and
  addition chains, and the equivalence between `2`-Brauer schemes and Brauer chains.

## Main results

- `PaperLib.Nat.KBrauerChain.target_def`, `PaperLib.Nat.KBrauerChain.one_le_val`,
  `PaperLib.Nat.KBrauerChain.val_pos`, `PaperLib.Nat.KBrauerChain.strictMono_val`: positivity
  and strict monotonicity (`2 ≤ k`) of $k$-Brauer chains.
- `PaperLib.Nat.KBrauerChain.val_toAdditionChain`,
  `PaperLib.Nat.KBrauerChain.target_toAdditionChain`,
  `PaperLib.Nat.KBrauerChain.isBrauer_toAdditionChain`: properties of the `2`-Brauer chain to
  `PaperLib.Nat.AdditionChain` embedding.
- `PaperLib.Nat.KBrauerScheme.evalAt_zero`, `PaperLib.Nat.KBrauerScheme.evalAt_succ`,
  `PaperLib.Nat.KBrauerScheme.evalAt_add_one`, `PaperLib.Nat.KBrauerScheme.val_def`,
  `PaperLib.Nat.KBrauerScheme.target_def`, `PaperLib.Nat.KBrauerScheme.val_zero`,
  `PaperLib.Nat.KBrauerScheme.val_succ`, `PaperLib.Nat.KBrauerScheme.val_toKBrauerChain`,
  `PaperLib.Nat.KBrauerScheme.target_toKBrauerChain`,
  `PaperLib.Nat.KBrauerScheme.val_toAdditionChain`,
  `PaperLib.Nat.KBrauerScheme.target_toAdditionChain`,
  `PaperLib.Nat.KBrauerScheme.isBrauer_toAdditionChain`: evaluation and realization API for
  ordered $k$-Brauer schemes.
- `PaperLib.Nat.KBrauerScheme.surjective_toKBrauerChain`,
  `PaperLib.Nat.KBrauerScheme.bijective_toKBrauerChain_two`,
  `PaperLib.Nat.KBrauerScheme.not_injective_toKBrauerChain_of_three_le`: surjectivity of the
  realization map for all `k, n`, bijectivity for `k = 2`, and non-injectivity for `k ≥ 3`
  and `n ≥ 2`.

## References

- Alfred Brauer (1939), *On addition chains*, Bull. Amer. Math. Soc.,
  doi:10.1090/s0002-9904-1939-07068-7.
- Paul Erdős (1960), *Remarks on number theory III. On addition chains*, Acta Arith.,
  doi:10.4064/aa-6-1-77-81.
- Edward G. Thurber (1973), *On addition chains $\ell(mn) \le \ell(n) - b$ and lower bounds
  for $c(r)$*, Duke Math. J., doi:10.1215/s0012-7094-73-04085-4.
- Edward G. Thurber (1973), *The Scholz-Brauer problem on addition chains*, Pacific J. Math.,
  doi:10.2140/pjm.1973.49.229.
- Andrew Chi-Chih Yao (1980), *On the evaluation of powers and monomials*, SIAM J. Comput.,
  doi:10.1137/0209022.
- Henri Cohen (1993), *A Course in Computational Algebraic Number Theory*, Springer,
  doi:10.1007/978-3-662-02945-9.
- Richard P. Stanley (1997), *Enumerative Combinatorics*, Cambridge University Press,
  doi:10.1017/cbo9780511805967.

## Tags

addition chain, Brauer chain, k-Brauer chain, k-Brauer scheme, addition graph
-/

public section

namespace PaperLib.Nat

/-! ### 1. $k$-Brauer Chains -/

/-- A $k$-Brauer chain of length `n`: a finite sequence `(a_0, a_1, ..., a_n)` with `a_0 = 1`
such that each `a_{i + 1}` equals `a_i + ∑ r : Fin (k - 1), a_{j r}` for some `j r ≤ i`. -/
@[ext]
structure KBrauerChain (k n : ℕ) where
  /-- Sequence values `(a_0, ..., a_n)`. -/
  val : Fin (n + 1) → ℕ
  /-- Initial value `a_0 = 1`. -/
  val_zero : val 0 = 1
  /-- Each step adds `a_i` and `k - 1` earlier terms `a_{j_r}`. -/
  step : ∀ i : Fin n, ∃ j : Fin (k - 1) → Fin (n + 1),
    (∀ r, j r ≤ i.castSucc) ∧ val i.succ = val i.castSucc + ∑ r : Fin (k - 1), val (j r)

namespace KBrauerChain

/-- Target value `a_n` of a $k$-Brauer chain of length `n`. -/
@[expose] def target {k n : ℕ} (c : KBrauerChain k n) : ℕ :=
  c.val (Fin.last n)

/-- Definitional evaluation of `PaperLib.Nat.KBrauerChain.target`. -/
@[grind =]
theorem target_def {k n : ℕ} (c : KBrauerChain k n) :
    c.target = c.val (Fin.last n) :=
  rfl

/-- Every entry of a $k$-Brauer chain is at least `1`. -/
theorem one_le_val {k n : ℕ} (c : KBrauerChain k n) : ∀ j : Fin (n + 1), 1 ≤ c.val j := by
  intro j
  rcases j with ⟨m, hm⟩
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    rcases m with _ | m
    · simpa using c.val_zero.ge
    · have hmlt : m < n := Nat.lt_of_succ_lt_succ hm
      obtain ⟨j, _, hstep⟩ := c.step ⟨m, hmlt⟩
      have hm1 : 1 ≤ c.val ⟨m, Nat.lt_succ_of_lt hmlt⟩ :=
        ih m (Nat.lt_succ_self m) (Nat.lt_succ_of_lt hmlt)
      have hsucc : (⟨m + 1, hm⟩ : Fin (n + 1)) = Fin.succ ⟨m, hmlt⟩ := rfl
      have hm_eq : (⟨m, hmlt⟩ : Fin n).castSucc = ⟨m, Nat.lt_succ_of_lt hmlt⟩ := rfl
      rw [hsucc, hstep, hm_eq]
      omega

/-- Every entry of a $k$-Brauer chain is strictly positive. -/
theorem val_pos {k n : ℕ} (c : KBrauerChain k n) (j : Fin (n + 1)) : 0 < c.val j :=
  c.one_le_val j

/-- For `k ≥ 2`, every $k$-Brauer chain is strictly increasing. -/
theorem strictMono_val {k n : ℕ} (hk : 2 ≤ k) (c : KBrauerChain k n) : StrictMono c.val := by
  refine Fin.strictMono_iff_lt_succ.mpr fun i ↦ ?_
  obtain ⟨j, _, hstep⟩ := c.step i
  have hr0 : (⟨0, by omega⟩ : Fin (k - 1)) ∈ (Finset.univ : Finset (Fin (k - 1))) :=
    Finset.mem_univ _
  have h0_le : c.val (j ⟨0, by omega⟩) ≤ ∑ r : Fin (k - 1), c.val (j r) :=
    Finset.single_le_sum (f := fun r ↦ c.val (j r)) (fun _ _ ↦ Nat.zero_le _) hr0
  have hpos : 0 < ∑ r : Fin (k - 1), c.val (j r) :=
    Nat.lt_of_lt_of_le (c.one_le_val (j ⟨0, by omega⟩)) h0_le
  rw [hstep]
  omega

/-- Every `2`-Brauer chain of length `n` induces a bundled `PaperLib.Nat.AdditionChain` of
length `n`. -/
@[expose] def toAdditionChain {n : ℕ} (c : KBrauerChain 2 n) : AdditionChain n :=
  AdditionChain.mk c.val
    (IsBrauerChain.of_step_exists c.val_zero fun i ↦ by
      obtain ⟨j, hj_le, hstep⟩ := c.step i
      refine ⟨⟨(j 0).1, Nat.lt_succ_of_le (hj_le 0)⟩, ?_⟩
      simpa using hstep).isAdditionChain

/-- The underlying sequence of `c.toAdditionChain` equals `c.val`. -/
theorem val_toAdditionChain {n : ℕ} (c : KBrauerChain 2 n) :
    c.toAdditionChain.val = c.val :=
  rfl

/-- The function coercion of `c.toAdditionChain` equals `c.val`. -/
@[simp, grind =]
theorem coe_toAdditionChain {n : ℕ} (c : KBrauerChain 2 n) :
    (c.toAdditionChain : Fin (n + 1) → ℕ) = c.val :=
  rfl

/-- The target of `c.toAdditionChain` equals `c.target`. -/
@[simp, grind =]
theorem target_toAdditionChain {n : ℕ} (c : KBrauerChain 2 n) :
    c.toAdditionChain.target = c.target :=
  rfl

/-- For `c : KBrauerChain 2 n`, the induced `PaperLib.Nat.AdditionChain` is a Brauer chain. -/
theorem isBrauer_toAdditionChain {n : ℕ} (c : KBrauerChain 2 n) :
    c.toAdditionChain.IsBrauer := by
  refine IsBrauerChain.of_step_exists c.val_zero fun i ↦ ?_
  obtain ⟨j, hj_le, hstep⟩ := c.step i
  refine ⟨⟨(j 0).1, Nat.lt_succ_of_le (hj_le 0)⟩, ?_⟩
  simpa using hstep

end KBrauerChain

/-! ### 2. Ordered $k$-Brauer Schemes -/

/-- An ordered $k$-Brauer scheme (or $k$-addition graph) of length `n`, recording at each step
`i : Fin n` the `k - 1` pointer targets `ptr i r < i + 1`. -/
@[ext]
structure KBrauerScheme (k n : ℕ) where
  /-- Pointer target `ptr i r` at step `i` and slot `r` (satisfying `ptr i r < i + 1`). -/
  ptr : (i : Fin n) → Fin (k - 1) → Fin (i.1 + 1)

namespace KBrauerScheme

/-- Auxiliary recursive evaluation of a $k$-Brauer scheme at index `m ≤ n`. -/
@[expose] def evalAt {k n : ℕ} (s : KBrauerScheme k n) : ℕ → ℕ
  | 0 => 1
  | m + 1 =>
    if hm : m < n then
      evalAt s m + ∑ r : Fin (k - 1), evalAt s (s.ptr ⟨m, hm⟩ r).1
    else
      evalAt s m

/-- Initial value of `PaperLib.Nat.KBrauerScheme.evalAt` at `0`. -/
@[simp, grind =]
theorem evalAt_zero {k n : ℕ} (s : KBrauerScheme k n) : s.evalAt 0 = 1 := by
  simp [evalAt]

/-- Unfolding formula for `PaperLib.Nat.KBrauerScheme.evalAt` at a valid step `i : Fin n`. -/
theorem evalAt_succ {k n : ℕ} (s : KBrauerScheme k n) (i : Fin n) :
    s.evalAt (i.1 + 1) = s.evalAt i.1 + ∑ r : Fin (k - 1), s.evalAt (s.ptr i r).1 := by
  simp [evalAt, i.isLt]

/-- Unfolding formula for `PaperLib.Nat.KBrauerScheme.evalAt` at `t + 1` with `t < n`. -/
theorem evalAt_add_one {k n : ℕ} (s : KBrauerScheme k n) {t : ℕ} (ht : t < n) :
    s.evalAt (t + 1) = s.evalAt t + ∑ r : Fin (k - 1), s.evalAt (s.ptr ⟨t, ht⟩ r).1 :=
  s.evalAt_succ ⟨t, ht⟩

/-- Sequence values `a_j` (`0 ≤ j ≤ n`) induced by a $k$-Brauer scheme. -/
@[expose] def val {k n : ℕ} (s : KBrauerScheme k n) (j : Fin (n + 1)) : ℕ :=
  s.evalAt j.1

/-- Definitional unfolding formula for `PaperLib.Nat.KBrauerScheme.val`. -/
@[grind =]
theorem val_def {k n : ℕ} (s : KBrauerScheme k n) (j : Fin (n + 1)) :
    s.val j = s.evalAt j.1 :=
  rfl

/-- Target value `a_n` computed by a $k$-Brauer scheme. -/
@[expose] def target {k n : ℕ} (s : KBrauerScheme k n) : ℕ :=
  s.val (Fin.last n)

/-- Definitional unfolding formula for `PaperLib.Nat.KBrauerScheme.target`. -/
@[grind =]
theorem target_def {k n : ℕ} (s : KBrauerScheme k n) :
    s.target = s.val (Fin.last n) :=
  rfl

/-- Initial value `a_0 = 1` of the sequence induced by a $k$-Brauer scheme. -/
@[simp, grind =]
theorem val_zero {k n : ℕ} (s : KBrauerScheme k n) : s.val 0 = 1 := by
  simp [val]

/-- Step recurrence for `PaperLib.Nat.KBrauerScheme.val`. -/
theorem val_succ {k n : ℕ} (s : KBrauerScheme k n) (i : Fin n) :
    s.val i.succ =
      s.val i.castSucc + ∑ r : Fin (k - 1), s.val ⟨(s.ptr i r).1, by omega⟩ := by
  simpa [val] using s.evalAt_succ i

/-- Every $k$-Brauer scheme induces a $k$-Brauer chain. -/
@[expose] def toKBrauerChain {k n : ℕ} (s : KBrauerScheme k n) : KBrauerChain k n where
  val := s.val
  val_zero := s.val_zero
  step i := ⟨fun r ↦ ⟨(s.ptr i r).1, by omega⟩, fun r ↦ Nat.le_of_lt_succ (s.ptr i r).isLt,
    s.val_succ i⟩

/-- The sequence of `s.toKBrauerChain` equals `s.val`. -/
@[simp, grind =]
theorem val_toKBrauerChain {k n : ℕ} (s : KBrauerScheme k n) :
    s.toKBrauerChain.val = s.val :=
  rfl

/-- The target of `s.toKBrauerChain` equals `s.target`. -/
@[simp, grind =]
theorem target_toKBrauerChain {k n : ℕ} (s : KBrauerScheme k n) :
    s.toKBrauerChain.target = s.target :=
  rfl

/-- Every `2`-Brauer scheme induces a bundled `PaperLib.Nat.AdditionChain`. -/
@[expose] def toAdditionChain {n : ℕ} (s : KBrauerScheme 2 n) : AdditionChain n :=
  AdditionChain.mk s.val
    (IsBrauerChain.of_step_exists s.val_zero fun i ↦
      ⟨s.ptr i 0, by simpa using s.val_succ i⟩).isAdditionChain

/-- The underlying sequence of `s.toAdditionChain` equals `s.val`. -/
theorem val_toAdditionChain {n : ℕ} (s : KBrauerScheme 2 n) :
    s.toAdditionChain.val = s.val :=
  rfl

/-- The function coercion of `s.toAdditionChain` equals `s.val`. -/
@[simp, grind =]
theorem coe_toAdditionChain {n : ℕ} (s : KBrauerScheme 2 n) :
    (s.toAdditionChain : Fin (n + 1) → ℕ) = s.val :=
  rfl

/-- The target of `s.toAdditionChain` equals `s.target`. -/
@[simp, grind =]
theorem target_toAdditionChain {n : ℕ} (s : KBrauerScheme 2 n) :
    s.toAdditionChain.target = s.target :=
  rfl

/-- For `k = 2`, the induced `PaperLib.Nat.AdditionChain` is a Brauer chain. -/
theorem isBrauer_toAdditionChain {n : ℕ} (s : KBrauerScheme 2 n) :
    s.toAdditionChain.IsBrauer :=
  IsBrauerChain.of_step_exists s.val_zero fun i ↦
    ⟨s.ptr i 0, by simpa using s.val_succ i⟩

/-- Surjectivity of `PaperLib.Nat.KBrauerScheme.toKBrauerChain`: every $k$-Brauer chain arises
from at least one $k$-Brauer scheme. -/
theorem surjective_toKBrauerChain (k n : ℕ) :
    Function.Surjective (toKBrauerChain (k := k) (n := n)) := by
  intro c
  choose j hj_le hstep using c.step
  let s : KBrauerScheme k n := ⟨fun i r ↦ ⟨(j i r).1, Nat.lt_succ_of_le (hj_le i r)⟩⟩
  have heq : ∀ (t : ℕ) (ht : t ≤ n), s.evalAt t = c.val ⟨t, Nat.lt_succ_of_le ht⟩ := by
    intro t ht
    induction t using Nat.strong_induction_on with
    | ind t ih =>
      rcases t with _ | t
      · simpa [s] using c.val_zero.symm
      · have htlt : t < n := Nat.lt_of_succ_lt_succ (Nat.lt_succ_of_le ht)
        rw [evalAt_add_one s htlt]
        have h1 : s.evalAt t = c.val (⟨t, htlt⟩ : Fin n).castSucc :=
          ih t (Nat.lt_succ_self t) htlt.le
        have hsum : ∑ r : Fin (k - 1), s.evalAt (s.ptr ⟨t, htlt⟩ r).1 =
            ∑ r : Fin (k - 1), c.val (j ⟨t, htlt⟩ r) := by
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          have hjlt : (j ⟨t, htlt⟩ r).1 < t + 1 := Nat.lt_succ_of_le (hj_le ⟨t, htlt⟩ r)
          have hjle : (j ⟨t, htlt⟩ r).1 ≤ n :=
            (Fin.val_le_of_le (hj_le ⟨t, htlt⟩ r)).trans htlt.le
          exact ih _ hjlt hjle
        rw [h1, hsum]
        exact (hstep ⟨t, htlt⟩).symm
  refine ⟨s, ?_⟩
  ext ⟨m, hm⟩
  exact heq m (Nat.le_of_lt_succ hm)

/-- For `k = 2`, `PaperLib.Nat.KBrauerScheme.toKBrauerChain` is a bijection between
`2`-Brauer schemes and `2`-Brauer chains of length `n`. -/
theorem bijective_toKBrauerChain_two (n : ℕ) :
    Function.Bijective (toKBrauerChain (k := 2) (n := n)) := by
  refine ⟨fun s₁ s₂ heq ↦ ?_, surjective_toKBrauerChain 2 n⟩
  ext i r
  have hr : r = 0 := Fin.ext (by omega)
  subst hr
  have hval : ∀ j : Fin (n + 1), s₁.val j = s₂.val j :=
    fun j ↦ congrArg (fun c : KBrauerChain 2 n ↦ c.val j) heq
  have hsucc := hval i.succ
  rw [val_succ, val_succ, hval i.castSucc] at hsucc
  change s₂.val i.castSucc + ∑ r : Fin 1, s₁.val ⟨(s₁.ptr i r).1, by omega⟩ =
    s₂.val i.castSucc + ∑ r : Fin 1, s₂.val ⟨(s₂.ptr i r).1, by omega⟩ at hsucc
  simp only [Fin.sum_univ_one, Nat.add_left_cancel_iff] at hsucc
  have hsm := s₁.toKBrauerChain.strictMono_val (by omega : 2 ≤ 2)
  have heq_idx : (⟨(s₁.ptr i 0).1, by omega⟩ : Fin (n + 1)) =
      ⟨(s₂.ptr i 0).1, by omega⟩ := by
    apply hsm.injective
    simpa [toKBrauerChain, hval] using hsucc
  exact congrArg (Fin.val : Fin (n + 1) → ℕ) heq_idx

/-- Equivalence between `2`-Brauer schemes of length `n` and bundled Brauer chains of
length `n`. -/
@[expose] noncomputable def twoSchemeEquivBrauerChain (n : ℕ) :
    KBrauerScheme 2 n ≃ {c : AdditionChain n // c.IsBrauer} where
  toFun s := ⟨s.toAdditionChain, s.isBrauer_toAdditionChain⟩
  invFun c := ⟨fun i _ ↦ (c.2.step_exists i).choose⟩
  left_inv s := by
    ext i r
    have hr : r = 0 := Fin.ext (by omega)
    subst hr
    have hspec := (s.isBrauer_toAdditionChain.step_exists i).choose_spec
    have hsm := s.toAdditionChain.strictMono
    have h2 := s.val_succ i
    change s.val i.succ =
      s.val i.castSucc + ∑ r : Fin 1, s.val ⟨(s.ptr i r).1, by omega⟩ at h2
    simp only [Fin.sum_univ_one] at h2
    have h1 : s.val i.succ = s.val i.castSucc +
        s.val ⟨(s.isBrauer_toAdditionChain.step_exists i).choose.1, by omega⟩ := by
      simpa [coe_toAdditionChain] using hspec
    have hval_eq : s.val ⟨(s.isBrauer_toAdditionChain.step_exists i).choose.1, by omega⟩ =
        s.val ⟨(s.ptr i 0).1, by omega⟩ := by omega
    have hval :
        s.toAdditionChain ⟨(s.isBrauer_toAdditionChain.step_exists i).choose.1, by omega⟩ =
          s.toAdditionChain ⟨(s.ptr i 0).1, by omega⟩ := by
      simpa [coe_toAdditionChain] using hval_eq
    exact congrArg (Fin.val : Fin (n + 1) → ℕ) (hsm.injective hval)
  right_inv c := by
    ext ⟨m, hm⟩
    let s : KBrauerScheme 2 n := ⟨fun i _ ↦ (c.2.step_exists i).choose⟩
    have heq : ∀ (t : ℕ) (ht : t ≤ n), s.evalAt t = c.1 ⟨t, Nat.lt_succ_of_le ht⟩ := by
      intro t ht
      induction t using Nat.strong_induction_on with
      | ind t ih =>
        rcases t with _ | t
        · simpa [s] using c.1.zero_eq.symm
        · have htlt : t < n := Nat.lt_of_succ_lt_succ (Nat.lt_succ_of_le ht)
          rw [evalAt_add_one s htlt]
          change s.evalAt t + ∑ r : Fin 1, s.evalAt (s.ptr ⟨t, htlt⟩ r).1 = _
          simp only [Fin.sum_univ_one]
          have h1 := ih t (Nat.lt_succ_self t) htlt.le
          have hj_lt : (c.2.step_exists ⟨t, htlt⟩).choose.1 < t + 1 :=
            (c.2.step_exists ⟨t, htlt⟩).choose.isLt
          have hj_le : (c.2.step_exists ⟨t, htlt⟩).choose.1 ≤ n := by omega
          have h2 := ih _ hj_lt hj_le
          change s.evalAt t + s.evalAt (c.2.step_exists ⟨t, htlt⟩).choose.1 = _
          rw [h1, h2]
          exact (c.2.step_exists ⟨t, htlt⟩).choose_spec.symm
    exact heq m (Nat.le_of_lt_succ hm)

/-- For `k ≥ 3` and `n ≥ 2`, `PaperLib.Nat.KBrauerScheme.toKBrauerChain` is not injective:
swapping two distinct pointer targets at step `1` preserves the induced $k$-Brauer chain. -/
theorem not_injective_toKBrauerChain_of_three_le {k n : ℕ} (hk : 3 ≤ k) (hn : 2 ≤ n) :
    ¬ Function.Injective (toKBrauerChain (k := k) (n := n)) := by
  intro hinj
  let s₁ : KBrauerScheme k n := ⟨fun i r ↦
    if _ : i.1 = 1 then
      (if r.1 = 0 then ⟨0, by omega⟩ else if r.1 = 1 then ⟨1, by omega⟩ else ⟨0, by omega⟩)
    else ⟨0, by omega⟩⟩
  let s₂ : KBrauerScheme k n := ⟨fun i r ↦
    if _ : i.1 = 1 then
      (if r.1 = 0 then ⟨1, by omega⟩ else if r.1 = 1 then ⟨0, by omega⟩ else ⟨0, by omega⟩)
    else ⟨0, by omega⟩⟩
  have hchain : s₁.toKBrauerChain = s₂.toKBrauerChain := by
    ext ⟨m, _hm⟩
    have heq_at : ∀ t ≤ m, s₁.evalAt t = s₂.evalAt t := by
      intro t htm
      induction t using Nat.strong_induction_on with
      | ind t ih =>
        rcases t with _ | t
        · simp
        · by_cases ht : t < n
          · rw [evalAt_add_one s₁ ht, evalAt_add_one s₂ ht,
              ih t (Nat.lt_succ_self t) (by omega)]
            congr 1
            by_cases ht1 : t = 1
            · let r0 : Fin (k - 1) := ⟨0, by omega⟩
              let r1 : Fin (k - 1) := ⟨1, by omega⟩
              have hr01 : r0 ≠ r1 := by simp [r0, r1, Fin.ext_iff]
              have hsplit₁ := Finset.add_sum_erase (Finset.univ : Finset (Fin (k - 1)))
                (fun r ↦ s₁.evalAt (s₁.ptr ⟨t, ht⟩ r).1) (Finset.mem_univ r0)
              have hsplit₂ := Finset.add_sum_erase
                ((Finset.univ : Finset (Fin (k - 1))).erase r0)
                (fun r ↦ s₁.evalAt (s₁.ptr ⟨t, ht⟩ r).1)
                (Finset.mem_erase.mpr ⟨hr01.symm, Finset.mem_univ r1⟩)
              have hsplit₁' := Finset.add_sum_erase (Finset.univ : Finset (Fin (k - 1)))
                (fun r ↦ s₂.evalAt (s₂.ptr ⟨t, ht⟩ r).1) (Finset.mem_univ r0)
              have hsplit₂' := Finset.add_sum_erase
                ((Finset.univ : Finset (Fin (k - 1))).erase r0)
                (fun r ↦ s₂.evalAt (s₂.ptr ⟨t, ht⟩ r).1)
                (Finset.mem_erase.mpr ⟨hr01.symm, Finset.mem_univ r1⟩)
              have hrest :
                  ∑ x ∈ ((Finset.univ : Finset (Fin (k - 1))).erase r0).erase r1,
                    s₁.evalAt (s₁.ptr ⟨t, ht⟩ x).1 =
                  ∑ x ∈ ((Finset.univ : Finset (Fin (k - 1))).erase r0).erase r1,
                    s₂.evalAt (s₂.ptr ⟨t, ht⟩ x).1 := by
                refine Finset.sum_congr rfl fun x hx ↦ ?_
                have hx0 : x.1 ≠ 0 := fun h ↦
                  (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1 (Fin.ext h)
                have hx1 : x.1 ≠ 1 := fun h ↦ (Finset.mem_erase.mp hx).1 (Fin.ext h)
                simp [s₁, s₂, ht1, hx0, hx1]
              have h01 : s₁.evalAt (s₁.ptr ⟨t, ht⟩ r0).1 =
                  s₂.evalAt (s₂.ptr ⟨t, ht⟩ r1).1 := by
                simp [s₁, s₂, ht1, r0, r1]
              have h10 : s₁.evalAt (s₁.ptr ⟨t, ht⟩ r1).1 =
                  s₂.evalAt (s₂.ptr ⟨t, ht⟩ r0).1 := by
                simp only [s₁, s₂, ht1, r0, r1, dite_true]
                exact ih 1 (by omega) (by omega)
              rw [← hsplit₁, ← hsplit₂, ← hsplit₁', ← hsplit₂', hrest, h01, h10]
              ring
            · refine Finset.sum_congr rfl fun r _ ↦ ?_
              have hp : (s₁.ptr ⟨t, ht⟩ r).1 = (s₂.ptr ⟨t, ht⟩ r).1 := by
                simp [s₁, s₂, ht1]
              rw [hp]
              have hlt : (s₂.ptr ⟨t, ht⟩ r).1 < t + 1 := (s₂.ptr ⟨t, ht⟩ r).isLt
              exact ih _ hlt (by omega)
          · simp only [evalAt, ht, dite_false]
            exact ih t (Nat.lt_succ_self t) (by omega)
    exact heq_at m le_rfl
  have hs := congrArg (fun s : KBrauerScheme k n ↦ (s.ptr ⟨1, by omega⟩ ⟨0, by omega⟩).1)
    (hinj hchain)
  simp [s₁, s₂] at hs

end KBrauerScheme

/-! ### 3. Concrete Examples -/

example : ∃ s : KBrauerScheme 2 3,
    s.target = 5 ∧ s.toAdditionChain.IsBrauer ∧
      (KBrauerScheme.twoSchemeEquivBrauerChain 3).symm
        ⟨s.toAdditionChain, s.isBrauer_toAdditionChain⟩ = s := by
  let s : KBrauerScheme 2 3 :=
    ⟨fun i _ ↦ match i.1 with | 0 => ⟨0, by omega⟩ | 1 => ⟨1, by omega⟩ | _ => ⟨0, by omega⟩⟩
  have he0 : s.evalAt 0 = 1 := s.evalAt_zero
  have he1 : s.evalAt 1 = 2 := by
    rw [s.evalAt_add_one (by omega : 0 < 3), Fin.sum_univ_one]
    change s.evalAt 0 + s.evalAt 0 = 2
    rw [he0]
  have he2 : s.evalAt 2 = 4 := by
    rw [s.evalAt_add_one (by omega : 1 < 3), Fin.sum_univ_one]
    change s.evalAt 1 + s.evalAt 1 = 4
    rw [he1]
  have he3 : s.evalAt 3 = 5 := by
    rw [s.evalAt_add_one (by omega : 2 < 3), Fin.sum_univ_one]
    change s.evalAt 2 + s.evalAt 0 = 5
    rw [he2, he0]
  refine ⟨s, ?_, s.isBrauer_toAdditionChain, ?_⟩
  · simpa [KBrauerScheme.target_def, KBrauerScheme.val_def] using he3
  · exact (KBrauerScheme.twoSchemeEquivBrauerChain 3).left_inv s

example : ¬ Function.Injective (KBrauerScheme.toKBrauerChain (k := 3) (n := 2)) :=
  KBrauerScheme.not_injective_toKBrauerChain_of_three_le (by omega) (by omega)

example : ∃ s₁ s₂ : KBrauerScheme 3 2,
    s₁ ≠ s₂ ∧ s₁.toKBrauerChain = s₂.toKBrauerChain ∧ s₁.target = 7 := by
  let s₁ : KBrauerScheme 3 2 := ⟨fun i r ↦
    if _ : i.1 = 1 then (if r.1 = 0 then ⟨0, by omega⟩ else ⟨1, by omega⟩) else ⟨0, by omega⟩⟩
  let s₂ : KBrauerScheme 3 2 := ⟨fun i r ↦
    if _ : i.1 = 1 then (if r.1 = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩) else ⟨0, by omega⟩⟩
  have h10 : s₁.evalAt 0 = 1 := s₁.evalAt_zero
  have h11 : s₁.evalAt 1 = 3 := by
    rw [s₁.evalAt_add_one (by omega : 0 < 2), Fin.sum_univ_two]
    change s₁.evalAt 0 + (s₁.evalAt 0 + s₁.evalAt 0) = 3
    rw [h10]
  have h12 : s₁.evalAt 2 = 7 := by
    rw [s₁.evalAt_add_one (by omega : 1 < 2), Fin.sum_univ_two]
    change s₁.evalAt 1 + (s₁.evalAt 0 + s₁.evalAt 1) = 7
    rw [h11, h10]
  have h20 : s₂.evalAt 0 = 1 := s₂.evalAt_zero
  have h21 : s₂.evalAt 1 = 3 := by
    rw [s₂.evalAt_add_one (by omega : 0 < 2), Fin.sum_univ_two]
    change s₂.evalAt 0 + (s₂.evalAt 0 + s₂.evalAt 0) = 3
    rw [h20]
  have h22 : s₂.evalAt 2 = 7 := by
    rw [s₂.evalAt_add_one (by omega : 1 < 2), Fin.sum_univ_two]
    change s₂.evalAt 1 + (s₂.evalAt 1 + s₂.evalAt 0) = 7
    rw [h21, h20]
  refine ⟨s₁, s₂, ?_, ?_, ?_⟩
  · intro h
    have h0 := congrArg (fun s : KBrauerScheme 3 2 ↦ (s.ptr 1 0).1) h
    simp [s₁, s₂] at h0
  · ext ⟨m, hm⟩
    have hm3 : m = 0 ∨ m = 1 ∨ m = 2 := by omega
    rcases hm3 with rfl | rfl | rfl
    · simp [KBrauerScheme.val_def, h10, h20]
    · simp [KBrauerScheme.val_def, h11, h21]
    · simp [KBrauerScheme.val_def, h12, h22]
  · simpa [KBrauerScheme.target_def, KBrauerScheme.val_def] using h12

end PaperLib.Nat
