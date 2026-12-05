module
public import PaperLib.Computability.Complexity.AlgebraicTree.MergeSort
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Basic.Real.Basic
/-!
# One-Dimensional Hyperplane-Arrangement Sweep and Algebraic Program Combinators
This module defines input encodings and sign-vector semantics for affine and central homogeneous
hyperplane arrangements in `ℝ^r`, vector-evaluation and operand-substitution combinators for
`PaperLib.Computability.AlgProg`, and the exact one-dimensional hyperplane-arrangement trichotomy
sweep `affineTrichotomyOneDim`:
- `AffineArrangementInput`, `affineSignVec`, `homogSignVec`: input coordinate packing and
  sign-vector semantics for affine arrangements `0 < ∑_s w_s a_{s, i} + b_i` and central
  homogeneous arrangements `0 < ∑_s w_s u_{s, i}`, together with projective dimensional reductions
  `homogSignVec_succ_of_last_eq_zero`, `homogSignVec_succ_of_last_pos`, and
  `homogSignVec_succ_of_last_neg`.
- `evalFinVec`, `substOperand`, `retagVar`, `substProg`: vector evaluation and register-operand
  substitution combinators for `AlgProg`, with exact operational evaluation, division-safety
  transfer, and worst-case depth preservation.
- `affineTrichotomyOneDim`: exact one-dimensional sweep via `mergeSortProg` emitting both open-cell
  and boundary-tie trichotomy sign vectors in `≤ 2 * n + 1` outputs and depth
  `≤ 12 * n * Nat.clog 2 (n + 2) + 6`.

## Main declarations
- `Computability.AffineArrangementInput`, `Computability.affineSignVec`,
  `Computability.homogSignVec`: arrangement input encoding and sign-vector functions.
- `Computability.evalFinVec`, `Computability.substOperand`, `Computability.retagVar`,
  `Computability.substProg`: finite-vector and operand-substitution algebraic program combinators.
- `Computability.affineTrichotomyOneDim`, `Computability.hasDepthLe_affineTrichotomyOneDim`,
  `Computability.hasSafeExecFrom_affineTrichotomyOneDim`,
  `Computability.length_runAux_affineTrichotomyOneDim_le`,
  `Computability.mem_runAux_affineTrichotomyOneDim`: one-dimensional trichotomy sweep and bounds.
-/
@[expose] public section

namespace Computability

open PaperLib.Computability

section SignVectors

/-- Input coordinate type for an `n`-hyperplane affine arrangement in `ℝ^r`: `Sum.inl (s, i)` stores
the matrix coefficient `a s i` and `Sum.inr i` stores the offset `b i`. -/
abbrev AffineArrangementInput (n r : ℕ) : Type := (Fin r × Fin n) ⊕ Fin n

/-- Realizable Boolean sign vector of the affine hyperplane arrangement
`{w ∈ ℝ^r | (∑ s, w s * a s i) + b i = 0}` at `w : Fin r → ℝ`. -/
noncomputable def affineSignVec {n r : ℕ} (a : Fin r → Fin n → ℝ) (b : Fin n → ℝ)
    (w : Fin r → ℝ) : Fin n → Bool :=
  fun i ↦ decide (0 < (∑ s : Fin r, w s * a s i) + b i)

/-- Realizable Boolean sign vector of the central homogeneous hyperplane arrangement
`{w ∈ ℝ^r | ∑ s, w s * u s i = 0}` at `w : Fin r → ℝ`. -/
noncomputable def homogSignVec {n r : ℕ} (u : Fin r → Fin n → ℝ) (w : Fin r → ℝ) : Fin n → Bool :=
  fun i ↦ decide (0 < ∑ s : Fin r, w s * u s i)

/-- Coordinate evaluation formula for `affineSignVec`. -/
@[simp, grind =]
lemma affineSignVec_apply {n r : ℕ} (a : Fin r → Fin n → ℝ) (b : Fin n → ℝ) (w : Fin r → ℝ)
    (i : Fin n) :
    affineSignVec a b w i = decide (0 < (∑ s : Fin r, w s * a s i) + b i) := rfl

/-- Coordinate evaluation formula for `homogSignVec`. -/
@[simp, grind =]
lemma homogSignVec_apply {n r : ℕ} (u : Fin r → Fin n → ℝ) (w : Fin r → ℝ) (i : Fin n) :
    homogSignVec u w i = decide (0 < ∑ s : Fin r, w s * u s i) := rfl

/-- In dimension `r = 0`, `affineSignVec` depends only on the offsets `b`. -/
@[simp]
lemma affineSignVec_zero_dim {n : ℕ} (a : Fin 0 → Fin n → ℝ) (b : Fin n → ℝ) (w : Fin 0 → ℝ) :
    affineSignVec a b w = fun i ↦ decide (0 < b i) := by ext i; simp

/-- In dimension `r = 0`, `homogSignVec` is identically `false`. -/
@[simp]
lemma homogSignVec_zero_dim {n : ℕ} (u : Fin 0 → Fin n → ℝ) (w : Fin 0 → ℝ) :
    homogSignVec u w = fun _ ↦ false := by ext i; simp

/-- A homogeneous sign vector equals the affine sign vector with zero offset. -/
lemma homogSignVec_eq_affineSignVec_zero {n r : ℕ} (u : Fin r → Fin n → ℝ) (w : Fin r → ℝ) :
    homogSignVec u w = affineSignVec u 0 w := by ext i; simp

/-- In dimension `r + 1`, if `w (Fin.last r) = 0`, then `homogSignVec u w` drops the last
coordinate. -/
lemma homogSignVec_succ_of_last_eq_zero {n r : ℕ} (u : Fin (r + 1) → Fin n → ℝ)
    {w : Fin (r + 1) → ℝ} (hw : w (Fin.last r) = 0) :
    homogSignVec u w = homogSignVec (fun s i ↦ u s.castSucc i) (fun s ↦ w s.castSucc) := by
  ext i; simp [Fin.sum_univ_castSucc, hw]

/-- In dimension `r + 1`, if `0 < w (Fin.last r)`, scaling by `(w (Fin.last r))⁻¹` reduces
`homogSignVec u w` to an `r`-dimensional affine sign vector. -/
lemma homogSignVec_succ_of_last_pos {n r : ℕ} (u : Fin (r + 1) → Fin n → ℝ)
    {w : Fin (r + 1) → ℝ} (hw : 0 < w (Fin.last r)) :
    homogSignVec u w = affineSignVec (fun s i ↦ u s.castSucc i) (fun i ↦ u (Fin.last r) i)
      (fun s ↦ w s.castSucc / w (Fin.last r)) := by
  ext i; simp only [homogSignVec_apply, affineSignVec_apply, decide_eq_decide]
  have hsum : ∑ s : Fin (r + 1), w s * u s i =
      w (Fin.last r) * ((∑ s : Fin r, (w s.castSucc / w (Fin.last r)) * u s.castSucc i) +
        u (Fin.last r) i) := by
    rw [Fin.sum_univ_castSucc, mul_add, Finset.mul_sum]; congr 1
    refine Finset.sum_congr rfl fun s _ ↦ ?_; rw [← mul_assoc, mul_div_cancel₀ _ (ne_of_gt hw)]
  rw [hsum, mul_pos_iff_of_pos_left hw]

/-- In dimension `r + 1`, if `w (Fin.last r) < 0`, scaling by `(-w (Fin.last r))⁻¹` reduces
`homogSignVec u w` to an `r`-dimensional affine sign vector with negated last row. -/
lemma homogSignVec_succ_of_last_neg {n r : ℕ} (u : Fin (r + 1) → Fin n → ℝ)
    {w : Fin (r + 1) → ℝ} (hw : w (Fin.last r) < 0) :
    homogSignVec u w = affineSignVec (fun s i ↦ u s.castSucc i) (fun i ↦ -u (Fin.last r) i)
      (fun s ↦ w s.castSucc / (-w (Fin.last r))) := by
  ext i; simp only [homogSignVec_apply, affineSignVec_apply, decide_eq_decide]
  have hpos : 0 < -w (Fin.last r) := neg_pos.mpr hw
  have hsum : ∑ s : Fin (r + 1), w s * u s i =
      (-w (Fin.last r)) * ((∑ s : Fin r, (w s.castSucc / (-w (Fin.last r))) * u s.castSucc i) +
        (-u (Fin.last r) i)) := by
    rw [Fin.sum_univ_castSucc, mul_add, Finset.mul_sum]
    refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun s _ ↦ ?_) (by ring)
    rw [← mul_assoc, mul_div_cancel₀ _ (ne_of_gt hpos)]
  rw [hsum, mul_pos_iff_of_pos_left hpos]

end SignVectors

section ProgramCombinators

/-- Evaluates a family of algebraic programs indexed by `Fin n` sequentially into a vector
`Fin n → α`. -/
def evalFinVec {ι K α : Type*} : (n : ℕ) → (Fin n → AlgProg ι K α) → AlgProg ι K (Fin n → α)
  | 0, _ => .ret Fin.elim0
  | n + 1, f =>
      (f 0).bind fun v0 ↦ (evalFinVec n fun i ↦ f i.succ).bind fun vs ↦ .ret (Fin.cons v0 vs)

/-- Base case `n = 0` for `evalFinVec`. -/
@[simp, grind =] lemma evalFinVec_zero {ι K α : Type*} (f : Fin 0 → AlgProg ι K α) :
    evalFinVec 0 f = .ret Fin.elim0 := rfl

/-- Step equation `n + 1` for `evalFinVec`. -/
@[simp, grind =] lemma evalFinVec_succ {ι K α : Type*} (n : ℕ) (f : Fin (n + 1) → AlgProg ι K α) :
    evalFinVec (n + 1) f =
      (f 0).bind fun v0 ↦ (evalFinVec n fun i ↦ f i.succ).bind fun vs ↦ .ret (Fin.cons v0 vs) :=
  rfl

/-- Depth bound `n * d` for `evalFinVec` when each component program has depth at most `d`. -/
lemma hasDepthLe_evalFinVec {ι K α : Type*} {n d : ℕ} {f : Fin n → AlgProg ι K α}
    (hf : ∀ i, (f i).HasDepthLe d) : (evalFinVec n f).HasDepthLe (n * d) := by
  induction n with
  | zero => rw [evalFinVec_zero, Nat.zero_mul]; exact (AlgProg.hasDepthLe_ret _ 0).mpr trivial
  | succ n ih =>
    rw [evalFinVec_succ, Nat.succ_mul, Nat.add_comm (n * d) d]
    exact (hf 0).bind fun _ ↦ (ih fun i ↦ hf i.succ).bind fun _ ↦
      (AlgProg.hasDepthLe_ret _ 0).mpr trivial

/-- Division safety of `evalFinVec` when each component program is safe from every reachable counter
and environment. -/
lemma hasSafeExecFrom_evalFinVec {ι K α : Type*} [Field K] [LinearOrder K] {n : ℕ}
    {f : Fin n → AlgProg ι K α} (k : ℕ) (x : ι → K) (env : ℕ → K)
    (hsafe : ∀ i k' env', k ≤ k' → (∀ j < k, env' j = env j) → (f i).HasSafeExecFrom k' x env') :
    (evalFinVec n f).HasSafeExecFrom k x env := by
  induction n generalizing k env with
  | zero => rw [evalFinVec_zero]; exact (AlgProg.hasSafeExecFrom_ret k x env _).mpr trivial
  | succ n ih =>
    rw [evalFinVec_succ, AlgProg.hasSafeExecFrom_bind]
    refine ⟨hsafe 0 k env le_rfl (fun _ _ ↦ rfl), ?_⟩
    set r₁ := (f 0).runAux x k env; have hk1 : k ≤ r₁.2.1 := AlgProg.le_runAux_reg _ x k env
    have henv1 : ∀ j < k, r₁.2.2 j = env j := fun j hj ↦ AlgProg.runAux_env_eq_of_lt _ x k env hj
    rw [AlgProg.hasSafeExecFrom_bind]
    exact ⟨ih r₁.2.1 r₁.2.2 (fun i k' env' hk' henv' ↦ hsafe i.succ k' env' (hk1.trans hk')
      fun j hj ↦ (henv' j (lt_of_lt_of_le hj hk1)).trans (henv1 j hj)),
      (AlgProg.hasSafeExecFrom_ret _ x _ _).mpr trivial⟩

private lemma evalFinVec_runAux_spec {ι K α : Type*} [Field K] [LinearOrder K] {n : ℕ}
    {f : Fin n → AlgProg ι K α} {P : ℕ → (ℕ → K) → Fin n → α → Prop} {k : ℕ} {x : ι → K}
    {env : ℕ → K}
    (hmono : ∀ {k₁ k₂ : ℕ} {env₁ env₂ : ℕ → K} {i : Fin n} {v : α},
      k₁ ≤ k₂ → (∀ j < k₁, env₂ j = env₁ j) → P k₁ env₁ i v → P k₂ env₂ i v)
    (heval : ∀ i k' env', k ≤ k' → (∀ j < k, env' j = env j) →
      P ((f i).runAux x k' env').2.1 ((f i).runAux x k' env').2.2 i ((f i).runAux x k' env').1) :
    ∀ i, P ((evalFinVec n f).runAux x k env).2.1 ((evalFinVec n f).runAux x k env).2.2 i
      (((evalFinVec n f).runAux x k env).1 i) := by
  induction n generalizing k env with
  | zero => exact fun i ↦ Fin.elim0 i
  | succ n ih =>
    intro i; simp only [evalFinVec_succ, AlgProg.runAux_bind, AlgProg.runAux_ret]
    set r₁ := (f 0).runAux x k env; have hk1 : k ≤ r₁.2.1 := AlgProg.le_runAux_reg _ x k env
    have henv1 : ∀ j < k, r₁.2.2 j = env j := fun j hj ↦ AlgProg.runAux_env_eq_of_lt _ x k env hj
    refine Fin.cases ?_ ?_ i
    · exact hmono (AlgProg.le_runAux_reg _ x r₁.2.1 r₁.2.2)
        (fun j hj ↦ AlgProg.runAux_env_eq_of_lt _ x r₁.2.1 r₁.2.2 hj)
        (heval 0 k env le_rfl (fun _ _ ↦ rfl))
    · exact fun i' ↦ @ih (fun j ↦ f j.succ) (fun k' env' j v ↦ P k' env' j.succ v) r₁.2.1 r₁.2.2
        (fun hk' henv' hp ↦ hmono hk' henv' hp)
        (fun j k' env' hk' henv' ↦ heval j.succ k' env' (hk1.trans hk') fun l hl ↦
          (henv' l (lt_of_lt_of_le hl hk1)).trans (henv1 l hl)) i'

/-- Operational execution of `evalFinVec` when each component evaluates to `g i` across framing. -/
lemma evalFinVec_runAux {ι K α : Type*} [Field K] [LinearOrder K] {n : ℕ}
    {f : Fin n → AlgProg ι K α} {g : Fin n → α} {k : ℕ} {x : ι → K} {env : ℕ → K}
    (heval : ∀ i k' env', k ≤ k' → (∀ j < k, env' j = env j) → ((f i).runAux x k' env').1 = g i) :
    ((evalFinVec n f).runAux x k env).1 = g :=
  funext (evalFinVec_runAux_spec (P := fun _ _ i v ↦ v = g i) (fun _ _ h ↦ h) heval)

section Subst

universe u₁ u₂ v w

/-- Substitutes input operands `subInput : ι' → AlgOperand ι K` into an `AlgOperand ι' K`. -/
def substOperand {ι : Type u₁} {ι' : Type u₂} {K : Type v} (subInput : ι' → AlgOperand ι K) :
    AlgOperand ι' K → AlgOperand ι K
  | .const c => .const c | .input i => subInput i | .var id => .var id

/-- Retags register-variable operands emitted inside `substProg` continuations across input
types. -/
def retagVar {ι : Type u₁} {ι' : Type u₂} {K : Type v} : AlgOperand ι K → AlgOperand ι' K
  | .const c => .const c | .input _ => .var 0 | .var id => .var id

/-- Substitutes input operands `subInput : ι' → AlgOperand ι K` into an `AlgProg ι' K α`,
embedding a subprogram over `ι'` into `AlgProg ι K α`. -/
def substProg {ι : Type u₁} {ι' : Type u₂} {K : Type v} {α : Type w}
    (subInput : ι' → AlgOperand ι K) : AlgProg ι' K α → AlgProg ι K α
  | .ret a => .ret a
  | .emit op lhs rhs cont =>
      .emit op (substOperand subInput lhs) (substOperand subInput rhs)
        fun v ↦ substProg subInput (cont (retagVar v))
  | .branchLt lhs rhs ltBr geBr =>
      .branchLt (substOperand subInput lhs) (substOperand subInput rhs)
        (substProg subInput ltBr) (substProg subInput geBr)

/-- Evaluation of `substOperand` under an environment agreeing with `env` below `k`. -/
lemma substOperand_eval {ι : Type u₁} {ι' : Type u₂} {K : Type v}
    {subInput : ι' → AlgOperand ι K} {k : ℕ}
    (hvalid : ∀ i', (subInput i').ValidBelow k) (o : AlgOperand ι' K) (x : ι → K)
    {env env' : ℕ → K} (henv : ∀ j < k, env' j = env j) :
    (substOperand subInput o).eval x env' = o.eval (fun i' ↦ (subInput i').eval x env) env' := by
  cases o with
  | const _ | var _ => rfl
  | input i' => exact AlgOperand.eval_congr_env (hvalid i') henv

/-- Operational execution of `substProg` matches executing `p` on the evaluated `subInput`. -/
lemma substProg_runAux {ι : Type u₁} {ι' : Type u₂} {K : Type v} {α : Type w}
    [Field K] [LinearOrder K] {subInput : ι' → AlgOperand ι K} {k : ℕ}
    (hvalid : ∀ i', (subInput i').ValidBelow k) (p : AlgProg ι' K α) (x : ι → K) (env : ℕ → K) :
    (substProg subInput p).runAux x k env = p.runAux (fun i' ↦ (subInput i').eval x env) k env := by
  suffices h : ∀ {k' : ℕ} {env' : ℕ → K}, k ≤ k' → (∀ j < k, env' j = env j) →
      (substProg subInput p).runAux x k' env' =
        p.runAux (fun i' ↦ (subInput i').eval x env) k' env' from h le_rfl (fun _ _ ↦ rfl)
  induction p with
  | ret _ => exact fun _ _ ↦ rfl
  | emit op lhs rhs cont ih =>
    intro k' env' hk' henv'
    simp only [substProg, AlgProg.runAux_emit, substOperand_eval hvalid _ x henv', retagVar]
    exact ih (.var k') (Nat.le_succ_of_le hk') fun j hj ↦ by
      rw [Function.update_of_ne (by omega), henv' j hj]
  | branchLt lhs rhs ltBr geBr ihLt ihGe =>
    intro k' env' hk' henv'
    simp only [substProg, AlgProg.runAux_branchLt, substOperand_eval hvalid _ x henv']
    split_ifs <;> [exact ihLt hk' henv'; exact ihGe hk' henv']

/-- Division safety of `substProg` is equivalent to division safety of `p` on `subInput`. -/
lemma hasSafeExecFrom_substProg {ι : Type u₁} {ι' : Type u₂} {K : Type v} {α : Type w}
    [Field K] [LinearOrder K] {subInput : ι' → AlgOperand ι K} {k : ℕ}
    (hvalid : ∀ i', (subInput i').ValidBelow k) (p : AlgProg ι' K α) (x : ι → K) (env : ℕ → K) :
    (substProg subInput p).HasSafeExecFrom k x env ↔
      p.HasSafeExecFrom k (fun i' ↦ (subInput i').eval x env) env := by
  suffices h : ∀ {k' : ℕ} {env' : ℕ → K}, k ≤ k' → (∀ j < k, env' j = env j) →
      ((substProg subInput p).HasSafeExecFrom k' x env' ↔
        p.HasSafeExecFrom k' (fun i' ↦ (subInput i').eval x env) env') from h le_rfl (fun _ _ ↦ rfl)
  induction p with
  | ret _ => exact fun _ _ ↦ Iff.rfl
  | emit op lhs rhs cont ih =>
    intro k' env' hk' henv'
    simp only [substProg, AlgProg.hasSafeExecFrom_emit, substOperand_eval hvalid _ x henv',
      retagVar]
    exact and_congr_right fun _ ↦ ih (.var k') (Nat.le_succ_of_le hk') fun j hj ↦ by
      rw [Function.update_of_ne (by omega), henv' j hj]
  | branchLt lhs rhs ltBr geBr ihLt ihGe =>
    intro k' env' hk' henv'
    simp only [substProg, AlgProg.hasSafeExecFrom_branchLt, substOperand_eval hvalid _ x henv']
    split_ifs <;> [exact ihLt hk' henv'; exact ihGe hk' henv']

/-- `substProg` preserves any worst-case depth bound `HasDepthLe d`. -/
lemma hasDepthLe_substProg {ι : Type u₁} {ι' : Type u₂} {K : Type v} {α : Type w}
    (subInput : ι' → AlgOperand ι K) {p : AlgProg ι' K α} {d : ℕ} (hp : p.HasDepthLe d) :
    (substProg subInput p).HasDepthLe d := by
  induction p generalizing d with
  | ret _ => trivial
  | emit _ _ _ _ ih => exact ⟨hp.1, fun v ↦ ih (retagVar v) (hp.2 (retagVar v))⟩
  | branchLt _ _ _ _ ihLt ihGe => exact ⟨hp.1, ihLt hp.2.1, ihGe hp.2.2⟩

end Subst

end ProgramCombinators

section OneDimSweep

/-- Active threshold event in one-dimensional hyperplane sweep:
`(thresholdOperand, posOnRight, idx)` where `posOnRight = true` iff `a 0 idx > 0`. -/
abbrev SweepEvent (ι K : Type*) (n : ℕ) : Type _ := AlgOperand ι K × Bool × Fin n

/-- Classifies hyperplane `i` in `ℝ^1` into positive slope (`0 < a 0 i`, threshold `(-b i) / a 0 i`,
tag `true`), negative slope (`a 0 i < 0`, threshold `(-b i) / a 0 i`, tag `false`), or zero slope
(`a 0 i = 0`, constant sign `0 < b i`). -/
def classifyStep1D (n : ℕ) (i : Fin n)
    (acc : (Fin n → Bool) × (Fin n → Bool) × List (SweepEvent (AffineArrangementInput n 1) ℝ n)) :
    AlgProg (AffineArrangementInput n 1) ℝ
      ((Fin n → Bool) × (Fin n → Bool) × List (SweepEvent (AffineArrangementInput n 1) ℝ n)) :=
  (cmpLt (.const 0) (.input (Sum.inl (0, i)))).bind fun isPos ↦
    if isPos then
      (subOp (.const 0) (.input (Sum.inr i))).bind fun negB ↦
        (divOp negB (.input (Sum.inl (0, i)))).bind fun theta ↦
          .ret (Function.update acc.1 i false, Function.update acc.2.1 i true,
            (theta, true, i) :: acc.2.2)
    else
      (cmpLt (.input (Sum.inl (0, i))) (.const 0)).bind fun isNeg ↦
        if isNeg then
          (subOp (.const 0) (.input (Sum.inr i))).bind fun negB ↦
            (divOp negB (.input (Sum.inl (0, i)))).bind fun theta ↦
              .ret (Function.update acc.1 i true, Function.update acc.2.1 i false,
                (theta, false, i) :: acc.2.2)
        else
          (cmpLt (.const 0) (.input (Sum.inr i))).bind fun bPos ↦
            (cmpLt (.input (Sum.inr i)) (.const 0)).bind fun bNeg ↦
              .ret (Function.update acc.1 i bPos, Function.update acc.2.1 i bNeg, acc.2.2)

/-- Classifies the first `d ≤ n` hyperplanes in `ℝ^1`. -/
def classifyPrefix1D (n : ℕ) : (d : ℕ) → d ≤ n →
    AlgProg (AffineArrangementInput n 1) ℝ
      ((Fin n → Bool) × (Fin n → Bool) × List (SweepEvent (AffineArrangementInput n 1) ℝ n))
  | 0, _ => .ret (fun _ ↦ false, fun _ ↦ false, [])
  | d + 1, hd => (classifyPrefix1D n d (Nat.le_of_succ_le hd)).bind (classifyStep1D n ⟨d, hd⟩)

/-- Classifies all `n` hyperplanes in `ℝ^1`, returning initial left-of-all-thresholds trichotomy
vectors and active threshold events. -/
def classifyAll1D (n : ℕ) :
    AlgProg (AffineArrangementInput n 1) ℝ
      ((Fin n → Bool) × (Fin n → Bool) × List (SweepEvent (AffineArrangementInput n 1) ℝ n)) :=
  classifyPrefix1D n n le_rfl

private abbrev SignPair (n : ℕ) := (Fin n → Bool) × (Fin n → Bool)

private abbrev Event1D (n : ℕ) := SweepEvent (AffineArrangementInput n 1) ℝ n

private abbrev arrEnv {n r : ℕ} (a : Fin r → Fin n → ℝ) (b : Fin n → ℝ) :
    AffineArrangementInput n r → ℝ := Sum.elim (fun p ↦ a p.1 p.2) b

private lemma hasDepthLe_classifyAll1D (n : ℕ) : (classifyAll1D n).HasDepthLe (4 * n) := by
  have hstep : ∀ i acc, (classifyStep1D n i acc).HasDepthLe 4 := fun i acc ↦ by
    rw [classifyStep1D, show (4 : ℕ) = 1 + (1 + (1 + (1 + 0))) by omega]
    refine (hasDepthLe_cmpLt _ _).bind fun isPos ↦ ?_; cases isPos
    · refine (hasDepthLe_cmpLt _ _).bind fun isNeg ↦ ?_; cases isNeg
      · exact (hasDepthLe_cmpLt _ _).bind fun _ ↦ (hasDepthLe_cmpLt _ _).bind fun _ ↦
          (AlgProg.hasDepthLe_ret _ 0).mpr trivial
      · exact (hasDepthLe_subOp _ _).bind fun _ ↦ (hasDepthLe_divOp _ _).bind fun _ ↦
          (AlgProg.hasDepthLe_ret _ 0).mpr trivial
    · exact ((hasDepthLe_subOp _ _).bind fun _ ↦ (hasDepthLe_divOp _ _).bind fun _ ↦
        (AlgProg.hasDepthLe_ret _ 0).mpr trivial).mono (by omega)
  have aux : ∀ d (hd : d ≤ n), (classifyPrefix1D n d hd).HasDepthLe (4 * d) := fun d hd ↦ by
    induction d with
    | zero => exact (AlgProg.hasDepthLe_ret _ 0).mpr trivial
    | succ d ih =>
      rw [classifyPrefix1D, show 4 * (d + 1) = 4 * d + 4 by omega]
      exact (ih (Nat.le_of_succ_le hd)).bind (hstep ⟨d, hd⟩)
  exact aux n le_rfl

private lemma hasSafeExecFrom_classifyAll1D (n : ℕ) (x : AffineArrangementInput n 1 → ℝ)
    (k : ℕ) (env : ℕ → ℝ) : (classifyAll1D n).HasSafeExecFrom k x env := by
  have aux : ∀ d (hd : d ≤ n), (classifyPrefix1D n d hd).HasSafeExecFrom k x env := fun d hd ↦ by
    induction d with
    | zero => exact (AlgProg.hasSafeExecFrom_ret _ _ _ _).mpr trivial
    | succ d ih =>
      rw [classifyPrefix1D, AlgProg.hasSafeExecFrom_bind]
      refine ⟨ih (Nat.le_of_succ_le hd), ?_⟩
      unfold classifyStep1D
      rw [AlgProg.hasSafeExecFrom_bind]
      refine ⟨hasSafeExecFrom_cmpLt _ _ _ _ _, ?_⟩
      rw [runAux_cmpLt]
      split_ifs with hpos
      · simp only [AlgProg.hasSafeExecFrom_bind, AlgOperand.eval_const,
          AlgOperand.eval_input] at hpos ⊢
        exact ⟨hasSafeExecFrom_subOp _ _ _ _ _, (hasSafeExecFrom_divOp_iff _ _ _ _ _).mpr
          (by simp only [AlgOperand.eval_input]; exact ne_of_gt (of_decide_eq_true hpos)),
          (AlgProg.hasSafeExecFrom_ret _ _ _ _).mpr trivial⟩
      · rw [AlgProg.hasSafeExecFrom_bind]
        refine ⟨hasSafeExecFrom_cmpLt _ _ _ _ _, ?_⟩
        rw [runAux_cmpLt]
        split_ifs with hneg
        · simp only [AlgProg.hasSafeExecFrom_bind, AlgOperand.eval_const,
            AlgOperand.eval_input] at hneg ⊢
          exact ⟨hasSafeExecFrom_subOp _ _ _ _ _, (hasSafeExecFrom_divOp_iff _ _ _ _ _).mpr
            (by simp only [AlgOperand.eval_input]; exact ne_of_lt (of_decide_eq_true hneg)),
            (AlgProg.hasSafeExecFrom_ret _ _ _ _).mpr trivial⟩
        · simp only [AlgProg.hasSafeExecFrom_bind]
          exact ⟨hasSafeExecFrom_cmpLt _ _ _ _ _, hasSafeExecFrom_cmpLt _ _ _ _ _,
            (AlgProg.hasSafeExecFrom_ret _ _ _ _).mpr trivial⟩
  exact aux n le_rfl

private structure ClassifyInv1D {n : ℕ} (a : Fin 1 → Fin n → ℝ) (b : Fin n → ℝ) (d : ℕ)
    (vp vn : Fin n → Bool) (evs : List (Event1D n)) (k : ℕ) (env : ℕ → ℝ) : Prop where
  len_le : evs.length ≤ d
  idx_lt : ∀ e ∈ evs, e.2.2.val < d
  nodup : (evs.map (fun e ↦ e.2.2)).Nodup
  ev_spec : ∀ e ∈ evs, e.1.ValidBelow k ∧ a 0 e.2.2 ≠ 0 ∧
    e.1.eval (arrEnv a b) env = (-b e.2.2) / a 0 e.2.2 ∧
    (e.2.1 = true ↔ 0 < a 0 e.2.2) ∧ (e.2.1 = false ↔ a 0 e.2.2 < 0)
  coord_spec : ∀ i : Fin n, i.val < d →
    (0 < a 0 i → (∃ θ, (θ, true, i) ∈ evs) ∧ vp i = false ∧ vn i = true) ∧
    (a 0 i < 0 → (∃ θ, (θ, false, i) ∈ evs) ∧ vp i = true ∧ vn i = false) ∧
    (a 0 i = 0 → i ∉ evs.map (fun e ↦ e.2.2) ∧ vp i = decide (0 < b i) ∧ vn i = decide (b i < 0))

private lemma classifyInv1D_cons_active {n : ℕ} {a : Fin 1 → Fin n → ℝ} {b : Fin n → ℝ}
    {d k₀ : ℕ} {hd : d + 1 ≤ n} {vp vn : Fin n → Bool} {evs : List (Event1D n)} {env₀ : ℕ → ℝ}
    (hinv : ClassifyInv1D a b d vp vn evs k₀ env₀) {tag : Bool}
    (hne : a 0 ⟨d, hd⟩ ≠ 0) (htag_pos : tag = true ↔ 0 < a 0 ⟨d, hd⟩)
    (htag_neg : tag = false ↔ a 0 ⟨d, hd⟩ < 0) :
    let idx : Fin n := ⟨d, hd⟩
    let env' := Function.update (Function.update env₀ k₀ (0 - b idx)) (k₀ + 1)
      ((0 - b idx) / a 0 idx)
    ClassifyInv1D a b (d + 1) (Function.update vp idx (!tag)) (Function.update vn idx tag)
      ((.var (k₀ + 1), tag, idx) :: evs) (k₀ + 2) env' := by
  intro idx env'
  have hnotmem : idx ∉ evs.map (fun e ↦ e.2.2) := by
    rw [List.mem_map]; rintro ⟨e, he, hid⟩
    have hlt : e.2.2.val < d := hinv.idx_lt e he
    dsimp only [idx] at hid; rw [hid] at hlt; simp at hlt
  refine ⟨by have := hinv.len_le; simp; omega, fun e he ↦ ?_, ?_, fun e he ↦ ?_, fun i hi ↦ ?_⟩
  · rcases List.mem_cons.mp he with rfl | he
    · simp [idx]
    · exact Nat.lt_succ_of_lt (hinv.idx_lt e he)
  · simp only [List.map_cons, List.nodup_cons]; exact ⟨hnotmem, hinv.nodup⟩
  · rcases List.mem_cons.mp he with rfl | he
    · refine ⟨by simp, hne, ?_, htag_pos, htag_neg⟩; simp [env', AlgOperand.eval_var, zero_sub]
    · obtain ⟨hv, hne', heval, ht, hf⟩ := hinv.ev_spec e he
      refine ⟨hv.mono (by omega), hne', ?_, ht, hf⟩
      rw [AlgOperand.eval_update_of_validBelow (hv.mono (by omega)),
        AlgOperand.eval_update_of_validBelow hv, heval]
  · by_cases hid : i = idx
    · subst hid; cases tag
      · exact ⟨fun h ↦ absurd (htag_pos.mpr h) (by decide),
          fun _ ↦ ⟨⟨.var (k₀ + 1), List.mem_cons_self⟩, by simp, by simp⟩, fun h ↦ absurd h hne⟩
      · exact ⟨fun _ ↦ ⟨⟨.var (k₀ + 1), List.mem_cons_self⟩, by simp, by simp⟩,
          fun h ↦ absurd (htag_neg.mpr h) (by decide), fun h ↦ absurd h hne⟩
    · have hi' : i.val < d := by have : i.val ≠ d := fun h ↦ hid (Fin.ext h); omega
      obtain ⟨c1, c2, c3⟩ := hinv.coord_spec i hi'
      simp only [Function.update_of_ne hid, List.mem_cons, List.map_cons, hid, false_or]
      exact ⟨fun h ↦ ⟨⟨_, Or.inr (c1 h).1.choose_spec⟩, (c1 h).2⟩,
        fun h ↦ ⟨⟨_, Or.inr (c2 h).1.choose_spec⟩, (c2 h).2⟩, c3⟩

private lemma classifyPrefix1D_runAux (n : ℕ) (a : Fin 1 → Fin n → ℝ) (b : Fin n → ℝ)
    (d : ℕ) (hd : d ≤ n) (k₀ : ℕ) (env₀ : ℕ → ℝ) :
    let r := (classifyPrefix1D n d hd).runAux (arrEnv a b) k₀ env₀
    ClassifyInv1D a b d r.1.1 r.1.2.1 r.1.2.2 r.2.1 r.2.2 := by
  induction d with
  | zero =>
    dsimp; rw [classifyPrefix1D, AlgProg.runAux_ret]
    exact ⟨le_rfl, (fun _ h ↦ nomatch h), List.Pairwise.nil, (fun _ h ↦ nomatch h),
      (fun _ h ↦ by omega)⟩
  | succ d ih =>
    have hd' : d ≤ n := Nat.le_of_succ_le hd
    set r0 := (classifyPrefix1D n d hd').runAux (arrEnv a b) k₀ env₀; have hinv0 := ih hd'
    rw [classifyPrefix1D, AlgProg.runAux_bind]; unfold classifyStep1D
    simp only [AlgProg.runAux_bind, runAux_cmpLt, AlgOperand.eval_const, AlgOperand.eval_input]
    split_ifs with hpos
    · have hgt : 0 < a 0 ⟨d, hd⟩ := of_decide_eq_true hpos
      simp only [AlgProg.runAux_bind, runAux_subOp, runAux_divOp, AlgProg.runAux_ret,
        AlgOperand.eval_const, AlgOperand.eval_input, AlgOperand.eval_var, Function.update_self,
        arrEnv, Sum.elim_inl, Sum.elim_inr]
      exact classifyInv1D_cons_active hinv0 (ne_of_gt hgt)
        ⟨fun _ ↦ hgt, fun _ ↦ rfl⟩ ⟨Bool.noConfusion, fun h ↦ absurd h (not_lt_of_gt hgt)⟩
    · have hle0 : a 0 ⟨d, hd⟩ ≤ 0 := not_lt.mp (of_decide_eq_false (Bool.eq_false_iff.mpr hpos))
      simp only [AlgProg.runAux_bind, runAux_cmpLt, AlgOperand.eval_const, AlgOperand.eval_input]
      split_ifs with hneg
      · have hlt : a 0 ⟨d, hd⟩ < 0 := of_decide_eq_true hneg
        simp only [AlgProg.runAux_bind, runAux_subOp, runAux_divOp, AlgProg.runAux_ret,
          AlgOperand.eval_const, AlgOperand.eval_input, AlgOperand.eval_var, Function.update_self,
          arrEnv, Sum.elim_inl, Sum.elim_inr]
        exact classifyInv1D_cons_active hinv0 (ne_of_lt hlt)
          ⟨Bool.noConfusion, fun h ↦ absurd h (not_lt_of_ge hle0)⟩ ⟨fun _ ↦ hlt, fun _ ↦ rfl⟩
      · have hge0 : 0 ≤ a 0 ⟨d, hd⟩ := not_lt.mp (of_decide_eq_false (Bool.eq_false_iff.mpr hneg))
        let idx : Fin n := ⟨d, hd⟩
        have hnotmem : idx ∉ r0.1.2.2.map (fun e ↦ e.2.2) := by
          rw [List.mem_map]; rintro ⟨e, he, hid⟩
          have hlt' : e.2.2.val < d := hinv0.idx_lt e he
          dsimp only [idx] at hid; rw [hid] at hlt'; simp at hlt'
        simp only [AlgProg.runAux_bind, runAux_cmpLt, AlgProg.runAux_ret, AlgOperand.eval_const,
          AlgOperand.eval_input, arrEnv, Sum.elim_inr]
        refine ⟨Nat.le_succ_of_le hinv0.len_le, fun e he ↦ Nat.lt_succ_of_lt (hinv0.idx_lt e he),
          hinv0.nodup, hinv0.ev_spec, fun i hi ↦ ?_⟩
        by_cases hid : i = idx
        · subst hid; refine ⟨fun h ↦ absurd h (not_lt_of_ge hle0),
            fun h ↦ absurd h (not_lt_of_ge hge0), fun _ ↦ ⟨hnotmem, ?_, ?_⟩⟩
          · simp only [idx, Function.update_self]
            exact congrArg (@decide _) (Subsingleton.elim _ _)
          · simp only [idx, Function.update_self]
            exact congrArg (@decide _) (Subsingleton.elim _ _)
        · have hi' : i.val < d := by have : i.val ≠ d := fun h ↦ hid (Fin.ext h); omega
          have hid' : i ≠ ⟨d, hd⟩ := hid
          simp only [Function.update_of_ne hid']; exact hinv0.coord_spec i hi'

/-- Pure transition updating `(vPos, vNeg)` strictly after crossing threshold `e`. -/
def sweepOpenStep {n : ℕ} (vp vn : Fin n → Bool) (tag : Bool) (idx : Fin n) :
    (Fin n → Bool) × (Fin n → Bool) :=
  (Function.update vp idx tag, Function.update vn idx (!tag))

/-- Pure transition updating `(vPos, vNeg)` right at threshold `e` (where `L_idx = 0`). -/
def sweepTieStep {n : ℕ} (vp vn : Fin n → Bool) (idx : Fin n) :
    (Fin n → Bool) × (Fin n → Bool) :=
  (Function.update vp idx false, Function.update vn idx false)

/-- Auxiliary left-to-right sweep over remaining sorted threshold events after `prev`. -/
def sweepAux1D {ι K : Type*} {n : ℕ} (prev : SweepEvent ι K n)
    (vOpen vTie : (Fin n → Bool) × (Fin n → Bool)) :
    List (SweepEvent ι K n) → AlgProg ι K (List ((Fin n → Bool) × (Fin n → Bool)))
  | [] => .ret []
  | e :: rest =>
      (cmpLt prev.1 e.1).bind fun isStrict ↦
        let vTie' := if isStrict then sweepTieStep vOpen.1 vOpen.2 e.2.2
          else sweepTieStep vTie.1 vTie.2 e.2.2
        let vOpen' := sweepOpenStep vOpen.1 vOpen.2 e.2.1 e.2.2
        (sweepAux1D e vOpen' vTie' rest).bind fun tail ↦ .ret (vTie' :: vOpen' :: tail)

/-- Left-to-right sweep over a sorted list of active threshold events, emitting the initial
left-of-all-thresholds vector followed by boundary-tie and open-interval vectors at each step. -/
def sweepEvents1D {ι K : Type*} {n : ℕ} (v0 : (Fin n → Bool) × (Fin n → Bool)) :
    List (SweepEvent ι K n) → AlgProg ι K (List ((Fin n → Bool) × (Fin n → Bool)))
  | [] => .ret [v0]
  | e :: rest =>
      let vTie0 := sweepTieStep v0.1 v0.2 e.2.2
      let vOpen0 := sweepOpenStep v0.1 v0.2 e.2.1 e.2.2
      (sweepAux1D e vOpen0 vTie0 rest).bind fun tail ↦ .ret (v0 :: vTie0 :: vOpen0 :: tail)

/-- One-dimensional affine arrangement trichotomy sweep program, classifying all `n` hyperplanes,
sorting active thresholds via `mergeSortProg`, and sweeping left-to-right. -/
def affineTrichotomyOneDim (n : ℕ) :
    AlgProg (AffineArrangementInput n 1) ℝ (List ((Fin n → Bool) × (Fin n → Bool))) :=
  (classifyAll1D n).bind fun st ↦
    (mergeSortProg (fun e₁ e₂ ↦ cmpLe e₁.1 e₂.1) st.2.2).bind fun sorted ↦
      sweepEvents1D (st.1, st.2.1) sorted

private lemma hasDepthLe_sweepEvents1D {ι K : Type*} {n : ℕ}
    (v0 : SignPair n) (evs : List (SweepEvent ι K n)) :
    (sweepEvents1D v0 evs).HasDepthLe evs.length := by
  have aux : ∀ prev vO vT (rem : List (SweepEvent ι K n)),
      (sweepAux1D prev vO vT rem).HasDepthLe rem.length := fun prev vO vT rem ↦ by
    induction rem generalizing prev vO vT with
    | nil => exact (AlgProg.hasDepthLe_ret _ 0).mpr trivial
    | cons e rest ih =>
      rw [sweepAux1D, List.length_cons, Nat.add_comm]
      refine (hasDepthLe_cmpLt _ _).bind fun b ↦ ?_
      cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
        exact (ih e _ _).bind fun _ ↦ (AlgProg.hasDepthLe_ret _ 0).mpr trivial
  cases evs with
  | nil => exact (AlgProg.hasDepthLe_ret _ 0).mpr trivial
  | cons e rest =>
    rw [sweepEvents1D, List.length_cons]
    exact ((aux e _ _ rest).mono (by omega)).bind fun _ ↦
      (AlgProg.hasDepthLe_ret _ _).mpr trivial

private lemma hasSafeExecFrom_sweepEvents1D {ι K : Type*} [Field K] [LinearOrder K] {n : ℕ}
    (v0 : SignPair n) (evs : List (SweepEvent ι K n)) (k : ℕ) (x : ι → K) (env : ℕ → K) :
    (sweepEvents1D v0 evs).HasSafeExecFrom k x env := by
  have aux : ∀ prev vO vT (rem : List (SweepEvent ι K n)),
      (sweepAux1D prev vO vT rem).HasSafeExecFrom k x env := fun prev vO vT rem ↦ by
    induction rem generalizing prev vO vT with
    | nil => exact (AlgProg.hasSafeExecFrom_ret _ _ _ _).mpr trivial
    | cons e rest ih =>
      rw [sweepAux1D, AlgProg.hasSafeExecFrom_bind]; refine ⟨hasSafeExecFrom_cmpLt _ _ _ _ _, ?_⟩
      simp only [runAux_cmpLt]; rw [AlgProg.hasSafeExecFrom_bind]
      exact ⟨ih e _ _, (AlgProg.hasSafeExecFrom_ret _ _ _ _).mpr trivial⟩
  cases evs with
  | nil => exact (AlgProg.hasSafeExecFrom_ret _ _ _ _).mpr trivial
  | cons e rest =>
    rw [sweepEvents1D, AlgProg.hasSafeExecFrom_bind]
    exact ⟨aux e _ _ rest, (AlgProg.hasSafeExecFrom_ret _ _ _ _).mpr trivial⟩

private lemma length_sweepEvents1D_runAux {ι K : Type*} [Field K] [LinearOrder K] {n : ℕ}
    (v0 : SignPair n) (evs : List (SweepEvent ι K n)) (x : ι → K) (k : ℕ) (env : ℕ → K) :
    ((sweepEvents1D v0 evs).runAux x k env).1.length = 2 * evs.length + 1 := by
  have aux : ∀ prev vO vT (rem : List (SweepEvent ι K n)),
      ((sweepAux1D prev vO vT rem).runAux x k env).1.length = 2 * rem.length :=
    fun prev vO vT rem ↦ by
      induction rem generalizing prev vO vT with
      | nil => rfl
      | cons e rest ih =>
        simp only [sweepAux1D, AlgProg.runAux_bind, AlgProg.runAux_ret, List.length_cons,
          runAux_cmpLt, ih e _ _]; omega
  cases evs with
  | nil => rfl
  | cons e rest =>
    simp only [sweepEvents1D, AlgProg.runAux_bind, AlgProg.runAux_ret, List.length_cons,
      aux e _ _ rest]; omega

private lemma clog_two_add_two_pos (n : ℕ) : 1 ≤ Nat.clog 2 (n + 2) :=
  Nat.clog_pos (by omega) (by omega)

/-- Worst-case depth bound `12 * n * Nat.clog 2 (n + 2) + 6` for `affineTrichotomyOneDim n`. -/
lemma hasDepthLe_affineTrichotomyOneDim (n : ℕ) :
    (affineTrichotomyOneDim n).HasDepthLe (12 * n * Nat.clog 2 (n + 2) + 6) := by
  have h1 : (classifyAll1D n).AllReturns (fun st ↦ st.2.2.length ≤ n) := by
    have aux : ∀ d (hd : d ≤ n),
        (classifyPrefix1D n d hd).AllReturns (fun st ↦ st.2.2.length ≤ d) := by
      intro d hd; induction d with
      | zero => simp [classifyPrefix1D]
      | succ d ih =>
        rw [classifyPrefix1D]; refine (ih (Nat.le_of_succ_le hd)).bind fun acc hacc ↦ ?_
        unfold classifyStep1D; refine (cmpLt _ _).allReturns_true.bind fun b1 _ ↦ ?_; cases b1
        · refine (cmpLt _ _).allReturns_true.bind fun b2 _ ↦ ?_; cases b2
          · exact (cmpLt _ _).allReturns_true.bind fun _ _ ↦
              (cmpLt _ _).allReturns_true.bind fun _ _ ↦ by simp; omega
          · exact (subOp _ _).allReturns_true.bind fun _ _ ↦
              (divOp _ _).allReturns_true.bind fun _ _ ↦ by simp; omega
        · exact (subOp _ _).allReturns_true.bind fun _ _ ↦
            (divOp _ _).allReturns_true.bind fun _ _ ↦ by simp; omega
    exact aux n le_rfl
  have hn : n ≤ n * Nat.clog 2 (n + 2) := Nat.le_mul_of_pos_right n (clog_two_add_two_pos n)
  have hassoc : 12 * n * Nat.clog 2 (n + 2) = 12 * (n * Nat.clog 2 (n + 2)) := Nat.mul_assoc _ _ _
  refine ((hasDepthLe_classifyAll1D n).bind_of_allReturns h1 fun st hlen ↦
    ((hasDepthLe_mergeSortProg (fun a b ↦ hasDepthLe_cmpLe a.1 b.1) st.2.2).mono (by
      rw [one_mul]
      exact Nat.mul_le_mul hlen
        (show Nat.clog 2 st.2.2.length ≤ Nat.clog 2 (n + 2) from
          Nat.clog_mono_right 2 (by omega)))).bind_of_allReturns
      (allReturns_mergeSortProg_perm _ st.2.2) fun sorted hperm ↦
      (hasDepthLe_sweepEvents1D (st.1, st.2.1) sorted).mono
        (by rw [hperm.length_eq]; exact hlen)).mono (by omega)

/-- Division safety of `affineTrichotomyOneDim n` from any counter `k` and environment `env`. -/
lemma hasSafeExecFrom_affineTrichotomyOneDim (n : ℕ) (a : Fin 1 → Fin n → ℝ) (b : Fin n → ℝ)
    (k : ℕ) (env : ℕ → ℝ) :
    (affineTrichotomyOneDim n).HasSafeExecFrom k (Sum.elim (fun p ↦ a p.1 p.2) b) env := by
  rw [affineTrichotomyOneDim, AlgProg.hasSafeExecFrom_bind]
  refine ⟨hasSafeExecFrom_classifyAll1D n _ k env, ?_⟩; rw [AlgProg.hasSafeExecFrom_bind]
  exact ⟨hasSafeExecFrom_mergeSortProg _ fun _ _ _ _ _ _ ↦ hasSafeExecFrom_cmpLe _ _ _ _ _,
    hasSafeExecFrom_sweepEvents1D _ _ _ _ _⟩

/-- Output cardinality bound `≤ 2 * n + 1` for `affineTrichotomyOneDim n` from any `(k, env)`. -/
lemma length_runAux_affineTrichotomyOneDim_le (n : ℕ) (a : Fin 1 → Fin n → ℝ) (b : Fin n → ℝ)
    (k : ℕ) (env : ℕ → ℝ) :
    ((affineTrichotomyOneDim n).runAux (Sum.elim (fun p ↦ a p.1 p.2) b) k env).1.length ≤
      2 * n + 1 := by
  have hlen : ((classifyPrefix1D n n le_rfl).runAux
      (Sum.elim (fun p ↦ a p.1 p.2) b) k env).1.2.2.length ≤ n :=
    (classifyPrefix1D_runAux n a b n le_rfl k env).len_le
  rw [affineTrichotomyOneDim, classifyAll1D, AlgProg.runAux_bind, AlgProg.runAux_bind,
    length_sweepEvents1D_runAux, (mergeSortProg_runAux_perm _ _ _ _ _).length_eq]
  omega

private structure SweepPrefixInv {n : ℕ} (x : AffineArrangementInput n 1 → ℝ) (env : ℕ → ℝ)
    (v0 : SignPair n) (pref : List (Event1D n)) (prev : Event1D n)
    (vOpen vTie : SignPair n) : Prop where
  sorted : pref.Pairwise (fun e₁ e₂ ↦ e₁.1.eval x env ≤ e₂.1.eval x env)
  le_prev : ∀ e ∈ pref, e.1.eval x env ≤ prev.1.eval x env
  nodup : (pref.map (fun e ↦ e.2.2)).Nodup
  outside : ∀ i : Fin n, i ∉ pref.map (fun e ↦ e.2.2) →
    vOpen.1 i = v0.1 i ∧ vOpen.2 i = v0.2 i ∧ vTie.1 i = v0.1 i ∧ vTie.2 i = v0.2 i
  inside : ∀ e ∈ pref, vOpen.1 e.2.2 = e.2.1 ∧ vOpen.2 e.2.2 = !e.2.1 ∧
    (e.1.eval x env < prev.1.eval x env → vTie.1 e.2.2 = e.2.1 ∧ vTie.2 e.2.2 = !e.2.1) ∧
    (e.1.eval x env = prev.1.eval x env → vTie.1 e.2.2 = false ∧ vTie.2 e.2.2 = false)

private lemma sweepAux1D_step_inv {n : ℕ} (x : AffineArrangementInput n 1 → ℝ) (env : ℕ → ℝ)
    {v0 : SignPair n} {pref : List (Event1D n)} {prev e : Event1D n} {vOpen vTie : SignPair n}
    (hinv : SweepPrefixInv x env v0 pref prev vOpen vTie)
    (hle : prev.1.eval x env ≤ e.1.eval x env) (hfresh : e.2.2 ∉ pref.map (fun z ↦ z.2.2)) :
    let vTie' := if decide (prev.1.eval x env < e.1.eval x env) then
      sweepTieStep vOpen.1 vOpen.2 e.2.2 else sweepTieStep vTie.1 vTie.2 e.2.2
    let vOpen' := sweepOpenStep vOpen.1 vOpen.2 e.2.1 e.2.2
    SweepPrefixInv x env v0 (pref ++ [e]) e vOpen' vTie' := by
  intro vTie' vOpen'; refine ⟨?_, fun z hz ↦ ?_, ?_, fun i hi ↦ ?_, fun z hz ↦ ?_⟩
  · rw [List.pairwise_append]
    exact ⟨hinv.sorted, List.pairwise_singleton _ e, fun z hz _ hmem ↦
      List.mem_singleton.mp hmem ▸ (hinv.le_prev z hz).trans hle⟩
  · rcases List.mem_append.mp hz with hz | hz
    · exact (hinv.le_prev z hz).trans hle
    · rw [List.mem_singleton.mp hz]
  · rw [List.map_append, List.nodup_append]
    exact ⟨hinv.nodup, List.nodup_singleton _, fun _ h1 _ h2 hid ↦ by
      rw [List.map_singleton, List.mem_singleton] at h2; subst hid; subst h2; exact hfresh h1⟩
  · rw [List.map_append, List.map_singleton, List.mem_append, List.mem_singleton, not_or] at hi
    obtain ⟨ho1, ho2, ht1, ht2⟩ := hinv.outside i hi.1
    dsimp only [vOpen', vTie', sweepOpenStep, sweepTieStep]
    split_ifs <;> simp [Function.update_of_ne hi.2, ho1, ho2, ht1, ht2]
  · rcases List.mem_append.mp hz with hz | hz
    · have hne : z.2.2 ≠ e.2.2 := fun heq ↦ hfresh (heq ▸ List.mem_map_of_mem hz)
      obtain ⟨ho1, ho2, htlt, hteq⟩ := hinv.inside z hz
      dsimp only [vOpen', vTie', sweepOpenStep, sweepTieStep]
      refine ⟨by simp [Function.update_of_ne hne, ho1], by simp [Function.update_of_ne hne, ho2],
        fun hlt ↦ ?_, fun heq ↦ ?_⟩
      · split_ifs with hst
        · simp [Function.update_of_ne hne, ho1, ho2]
        · have hpe : prev.1.eval x env = e.1.eval x env :=
            le_antisymm hle (not_lt.mp (of_decide_eq_false (Bool.eq_false_iff.mpr hst)))
          simp [Function.update_of_ne hne, (htlt (hpe ▸ hlt)).1, (htlt (hpe ▸ hlt)).2]
      · have hst_false : decide (prev.1.eval x env < e.1.eval x env) = false := by
          rw [decide_eq_false_iff_not, not_lt]; have := hinv.le_prev z hz; linarith
        have hpe : z.1.eval x env = prev.1.eval x env := by have := hinv.le_prev z hz; linarith
        simp [hst_false, Function.update_of_ne hne, (hteq hpe).1, (hteq hpe).2]
    · rw [List.mem_singleton.mp hz]; dsimp only [vOpen', vTie', sweepOpenStep, sweepTieStep]
      refine ⟨by simp, by simp, fun hlt ↦ absurd hlt (lt_irrefl _), fun _ ↦ ?_⟩
      split_ifs <;> simp

private lemma sweepAux1D_search {n : ℕ} (x : AffineArrangementInput n 1 → ℝ) (env : ℕ → ℝ)
    (v0 : SignPair n) (pref : List (Event1D n)) (prev : Event1D n) (vOpen vTie : SignPair n)
    (rem : List (Event1D n)) (hinv : SweepPrefixInv x env v0 pref prev vOpen vTie)
    (hrem_pair : (prev :: rem).Pairwise (fun e₁ e₂ ↦ e₁.1.eval x env ≤ e₂.1.eval x env))
    (hrem_nodup : ((pref ++ rem).map (fun e ↦ e.2.2)).Nodup)
    (w0 : ℝ) (hw0 : prev.1.eval x env ≤ w0) :
    ∃ (pref' : List (Event1D n)) (last : Event1D n) (rest' : List (Event1D n))
      (vO' vT' : SignPair n),
      pref ++ rem = pref' ++ rest' ∧ SweepPrefixInv x env v0 pref' last vO' vT' ∧
      last.1.eval x env ≤ w0 ∧ (∀ e ∈ rest', w0 < e.1.eval x env) ∧
      vO' ∈ vTie :: vOpen :: ((sweepAux1D prev vOpen vTie rem).runAux x 0 env).1 ∧
      vT' ∈ vTie :: vOpen :: ((sweepAux1D prev vOpen vTie rem).runAux x 0 env).1 := by
  induction rem generalizing pref prev vOpen vTie with
  | nil => refine ⟨pref, prev, [], vOpen, vTie, by simp, hinv, hw0, by simp, ?_, ?_⟩ <;> simp
  | cons e rest ih =>
    have hpe : prev.1.eval x env ≤ e.1.eval x env :=
      (List.pairwise_cons.mp hrem_pair).1 e List.mem_cons_self
    have hfresh : e.2.2 ∉ pref.map (fun z ↦ z.2.2) := by
      rw [List.map_append, List.nodup_append] at hrem_nodup
      exact fun hm ↦ hrem_nodup.2.2 e.2.2 hm e.2.2 (by simp) rfl
    by_cases hew : e.1.eval x env ≤ w0
    · obtain ⟨pref', last, rest', vO', vT', happ, hinv', hlast, hrest', hvO', hvT'⟩ :=
        ih (pref ++ [e]) e _ _ (sweepAux1D_step_inv x env hinv hpe hfresh)
          (List.pairwise_cons.mp hrem_pair).2 (by simpa [List.append_assoc] using hrem_nodup) hew
      simp only [sweepAux1D, AlgProg.runAux_bind, AlgProg.runAux_ret, runAux_cmpLt]
      refine ⟨pref', last, rest', vO', vT', by simpa [List.append_assoc] using happ,
        hinv', hlast, hrest',
        List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hvO'),
        List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hvT')⟩
    · have hwlt : w0 < e.1.eval x env := lt_of_not_ge hew
      refine ⟨pref, prev, e :: rest, vOpen, vTie, rfl, hinv, hw0, fun z hz ↦ ?_, by simp, by simp⟩
      rcases List.mem_cons.mp hz with rfl | hz
      · exact hwlt
      · exact lt_of_lt_of_le hwlt
          ((List.pairwise_cons.mp (List.pairwise_cons.mp hrem_pair).2).1 z hz)

private lemma sweep1D_coord_of_unvisited {n : ℕ} (a : Fin 1 → Fin n → ℝ) (b : Fin n → ℝ)
    (w : Fin 1 → ℝ) (vp0 vn0 : Fin n → Bool) (evs : List (Event1D n)) (env : ℕ → ℝ)
    (hev : ∀ e ∈ evs, a 0 e.2.2 ≠ 0 ∧ e.1.eval (arrEnv a b) env = (-b e.2.2) / a 0 e.2.2)
    (hcoord : ∀ i : Fin n,
      (0 < a 0 i → (∃ θ, (θ, true, i) ∈ evs) ∧ vp0 i = false ∧ vn0 i = true) ∧
      (a 0 i < 0 → (∃ θ, (θ, false, i) ∈ evs) ∧ vp0 i = true ∧ vn0 i = false) ∧
      (a 0 i = 0 → vp0 i = decide (0 < b i) ∧ vn0 i = decide (b i < 0)))
    (i : Fin n) (hw_lt : ∀ e ∈ evs, e.2.2 = i → w 0 < e.1.eval (arrEnv a b) env) :
    vp0 i = decide (0 < w 0 * a 0 i + b i) ∧ vn0 i = decide (0 < w 0 * -a 0 i + -b i) := by
  rcases lt_trichotomy (a 0 i) 0 with hneg | hzero | hpos
  · obtain ⟨⟨θ, hmem⟩, hvp, hvn⟩ := (hcoord i).2.1 hneg
    have hlt := hw_lt (θ, false, i) hmem rfl; rw [(hev _ hmem).2] at hlt
    have hmul : -b i < w 0 * a 0 i := (lt_div_iff_of_neg hneg).mp hlt; simp only [hvp, hvn]
    exact ⟨(decide_eq_true (by linarith)).symm, (decide_eq_false (by linarith)).symm⟩
  · obtain ⟨hvp, hvn⟩ := (hcoord i).2.2 hzero
    simp only [hvp, hvn, hzero, mul_zero, neg_zero, zero_add, neg_pos, and_self]
  · obtain ⟨⟨θ, hmem⟩, hvp, hvn⟩ := (hcoord i).1 hpos
    have hlt := hw_lt (θ, true, i) hmem rfl; rw [(hev _ hmem).2] at hlt
    have hmul : w 0 * a 0 i < -b i := (lt_div_iff₀ hpos).mp hlt; simp only [hvp, hvn]
    exact ⟨(decide_eq_false (by linarith)).symm, (decide_eq_true (by linarith)).symm⟩

private lemma sweep1D_match_signVec {n : ℕ} {x : AffineArrangementInput n 1 → ℝ} {env : ℕ → ℝ}
    {v0 : SignPair n} {pref : List (Event1D n)} {last : Event1D n} {vO vT : SignPair n}
    (hinv : SweepPrefixInv x env v0 pref last vO vT)
    (a' : Fin 1 → Fin n → ℝ) (b' : Fin n → ℝ) (w : Fin 1 → ℝ) (c0 cO cT : Fin n → Bool)
    (hinside_c : ∀ e ∈ pref,
      (e.1.eval x env < last.1.eval x env → cT e.2.2 = cO e.2.2) ∧
      (e.1.eval x env = last.1.eval x env → cT e.2.2 = false))
    (houtside_c : ∀ i ∉ pref.map (fun e ↦ e.2.2), cO i = c0 i ∧ cT i = c0 i)
    (hout : ∀ i ∉ pref.map (fun e ↦ e.2.2), c0 i = decide (0 < w 0 * a' 0 i + b' i))
    (hin_lt : ∀ e ∈ pref, e.1.eval x env < w 0 →
      cO e.2.2 = decide (0 < w 0 * a' 0 e.2.2 + b' e.2.2))
    (hin_eq : ∀ e ∈ pref, e.1.eval x env = w 0 →
      decide (0 < w 0 * a' 0 e.2.2 + b' e.2.2) = false)
    (hlast : last.1.eval x env ≤ w 0) :
    affineSignVec a' b' w = if w 0 = last.1.eval x env then cT else cO := by
  ext i; simp only [affineSignVec_apply, Fin.sum_univ_one]
  by_cases himem : i ∈ pref.map (fun e ↦ e.2.2)
  · obtain ⟨e, he, rfl⟩ := List.mem_map.mp himem; split_ifs with hw_eq
    · rcases lt_or_eq_of_le (hinv.le_prev e he) with hlt | heq
      · rw [(hinside_c e he).1 hlt]; exact (hin_lt e he (hw_eq ▸ hlt)).symm
      · rw [(hinside_c e he).2 heq]; exact hin_eq e he (heq.trans hw_eq.symm)
    · exact (hin_lt e he (lt_of_le_of_lt (hinv.le_prev e he)
        (lt_of_le_of_ne hlast (Ne.symm hw_eq)))).symm
  · split_ifs
    · rw [(houtside_c i himem).2]; exact (hout i himem).symm
    · rw [(houtside_c i himem).1]; exact (hout i himem).symm

private lemma mergeProg_runAux_congr {ι K α : Type*} [Field K] [LinearOrder K]
    (cmp₁ cmp₂ : α → α → AlgProg ι K Bool) (as bs : List α) (x : ι → K) (k : ℕ) (env : ℕ → K)
    (h : ∀ a ∈ as ++ bs, ∀ b ∈ as ++ bs, ∀ k' env', k ≤ k' → (∀ j < k, env' j = env j) →
      (cmp₁ a b).runAux x k' env' = (cmp₂ a b).runAux x k' env') :
    (mergeProg cmp₁ as bs).runAux x k env = (mergeProg cmp₂ as bs).runAux x k env := by
  match as, bs with
  | [], _ => simp [mergeProg_nil_left]
  | _ :: _, [] => simp [mergeProg_nil_right]
  | a :: as, b :: bs =>
    rw [mergeProg_cons_cons, mergeProg_cons_cons, AlgProg.runAux_bind, AlgProg.runAux_bind,
      h a (by simp) b (by simp) k env le_rfl (fun _ _ ↦ rfl)]
    set r := (cmp₂ a b).runAux x k env; have hk1 := AlgProg.le_runAux_reg (cmp₂ a b) x k env
    have h' : ∀ a' ∈ (a :: as) ++ (b :: bs), ∀ b' ∈ (a :: as) ++ (b :: bs),
        ∀ k' env', r.2.1 ≤ k' → (∀ j < r.2.1, env' j = r.2.2 j) →
        (cmp₁ a' b').runAux x k' env' = (cmp₂ a' b').runAux x k' env' :=
      fun a' ha b' hb k' env' hk' henv' ↦ h a' ha b' hb k' env' (hk1.trans hk') fun j hj ↦
        (henv' j (lt_of_lt_of_le hj hk1)).trans (AlgProg.runAux_env_eq_of_lt _ x k env hj)
    cases htake : r.1 <;> simp only [htake, Bool.false_eq_true, ↓reduceIte, AlgProg.runAux_bind,
      AlgProg.runAux_ret]
    · rw [mergeProg_runAux_congr cmp₁ cmp₂ (a :: as) bs x r.2.1 r.2.2
        fun a' ha b' hb ↦ h' a' (by simp at ha ⊢; tauto) b' (by simp at hb ⊢; tauto)]
    · rw [mergeProg_runAux_congr cmp₁ cmp₂ as (b :: bs) x r.2.1 r.2.2
        fun a' ha b' hb ↦ h' a' (by simp at ha ⊢; tauto) b' (by simp at hb ⊢; tauto)]
termination_by as.length + bs.length

private lemma mergeSortProg_runAux_congr {ι K α : Type*} [Field K] [LinearOrder K]
    (cmp₁ cmp₂ : α → α → AlgProg ι K Bool) (xs : List α) (x : ι → K) (k : ℕ) (env : ℕ → K)
    (h : ∀ a ∈ xs, ∀ b ∈ xs, ∀ k' env', k ≤ k' → (∀ j < k, env' j = env j) →
      (cmp₁ a b).runAux x k' env' = (cmp₂ a b).runAux x k' env') :
    (mergeSortProg cmp₁ xs).runAux x k env = (mergeSortProg cmp₂ xs).runAux x k env := by
  by_cases hlen : xs.length ≤ 1
  · rw [mergeSortProg_of_length_le_one cmp₁ hlen, mergeSortProg_of_length_le_one cmp₂ hlen]
  · have hge2 : 2 ≤ xs.length := Nat.lt_of_not_ge hlen
    rw [mergeSortProg_of_two_le_length cmp₁ hge2, mergeSortProg_of_two_le_length cmp₂ hge2,
      AlgProg.runAux_bind, AlgProg.runAux_bind, AlgProg.runAux_bind, AlgProg.runAux_bind]
    set l := xs.take (xs.length / 2); set r := xs.drop (xs.length / 2)
    rw [mergeSortProg_runAux_congr cmp₁ cmp₂ l x k env
      fun a ha b hb ↦ h a (List.mem_of_mem_take ha) b (List.mem_of_mem_take hb)]
    set r₁ := (mergeSortProg cmp₂ l).runAux x k env
    have hk1 := AlgProg.le_runAux_reg (mergeSortProg cmp₂ l) x k env
    rw [mergeSortProg_runAux_congr cmp₁ cmp₂ r x r₁.2.1 r₁.2.2 fun a ha b hb k' env' hk' henv' ↦
      h a (List.mem_of_mem_drop ha) b (List.mem_of_mem_drop hb) k' env' (hk1.trans hk') fun j hj ↦
        (henv' j (lt_of_lt_of_le hj hk1)).trans (AlgProg.runAux_env_eq_of_lt _ x k env hj)]
    set r₂ := (mergeSortProg cmp₂ r).runAux x r₁.2.1 r₁.2.2
    have hk2 := AlgProg.le_runAux_reg (mergeSortProg cmp₂ r) x r₁.2.1 r₁.2.2
    have hperm_l := mergeSortProg_runAux_perm cmp₂ l x k env
    have hperm_r := mergeSortProg_runAux_perm cmp₂ r x r₁.2.1 r₁.2.2
    dsimp only [r₁, r₂]
    refine mergeProg_runAux_congr cmp₁ cmp₂ r₁.1 r₂.1 x r₂.2.1 r₂.2.2
      fun a ha b hb k' env' hk' henv' ↦ ?_
    have hmem : ∀ z ∈ r₁.1 ++ r₂.1, z ∈ xs := fun z hz ↦ (List.mem_append.mp hz).elim
      (fun h' ↦ List.mem_of_mem_take (hperm_l.mem_iff.mp h'))
      (fun h' ↦ List.mem_of_mem_drop (hperm_r.mem_iff.mp h'))
    exact h a (hmem a ha) b (hmem b hb) k' env' (hk1.trans (hk2.trans hk')) fun j hj ↦
      (henv' j (lt_of_lt_of_le hj (hk1.trans hk2))).trans
        ((AlgProg.runAux_env_eq_of_lt _ x r₁.2.1 r₁.2.2 (lt_of_lt_of_le hj hk1)).trans
          (AlgProg.runAux_env_eq_of_lt _ x k env hj))
termination_by xs.length
decreasing_by
  · simp only [List.length_take]; omega
  · simp only [List.length_drop]; omega

/-- Completeness of `affineTrichotomyOneDim n` from any starting `(k, env)`. -/
lemma mem_runAux_affineTrichotomyOneDim (n : ℕ) (a : Fin 1 → Fin n → ℝ) (b : Fin n → ℝ)
    (w : Fin 1 → ℝ) (k : ℕ) (env : ℕ → ℝ) :
    (affineSignVec a b w, affineSignVec (-a) (-b) w) ∈
      ((affineTrichotomyOneDim n).runAux (Sum.elim (fun p ↦ a p.1 p.2) b) k env).1 := by
  set x := arrEnv a b
  rw [affineTrichotomyOneDim, AlgProg.runAux_bind, AlgProg.runAux_bind]
  set r₁ := (classifyAll1D n).runAux x k env
  have hinv := classifyPrefix1D_runAux n a b n le_rfl k env
  rcases hr2 : (mergeSortProg (fun e₁ e₂ ↦ cmpLe e₁.1 e₂.1) r₁.1.2.2).runAux x r₁.2.1 r₁.2.2
    with ⟨l₂, k₂, env₂⟩
  have hperm : l₂.Perm r₁.1.2.2 := by
    have := mergeSortProg_runAux_perm (fun e₁ e₂ : Event1D n ↦ cmpLe e₁.1 e₂.1)
      r₁.1.2.2 x r₁.2.1 r₁.2.2; rwa [hr2] at this
  have henv_of : ∀ e : Event1D n, e.1.ValidBelow r₁.2.1 → e.1.eval x env₂ = e.1.eval x r₁.2.2 :=
    fun e hv ↦ AlgOperand.eval_congr_env hv fun j hj ↦ by
      have := AlgProg.runAux_env_eq_of_lt (mergeSortProg (fun e₁ e₂ ↦ cmpLe e₁.1 e₂.1) r₁.1.2.2)
        x r₁.2.1 r₁.2.2 hj; rwa [hr2] at this
  have hsorted : l₂.Pairwise (fun e₁ e₂ ↦ e₁.1.eval x env₂ ≤ e₂.1.eval x env₂) := by
    let val : Event1D n → ℝ :=
      fun e ↦ @ite _ (e.1.ValidBelow r₁.2.1) (Classical.propDecidable _) (e.1.eval x r₁.2.2) 0
    have hval_of : ∀ e, e.1.ValidBelow r₁.2.1 → val e = e.1.eval x r₁.2.2 := fun e hv ↦ by
      dsimp only [val]; split_ifs; rfl
    have hcongr : (mergeSortProg (fun e₁ e₂ ↦ cmpLe e₁.1 e₂.1) r₁.1.2.2).runAux x r₁.2.1 r₁.2.2 =
        (mergeSortProg (fun e₁ e₂ ↦ cmpLe (.const (val e₁)) (.const (val e₂))) r₁.1.2.2).runAux
          x r₁.2.1 r₁.2.2 := by
      refine mergeSortProg_runAux_congr _ _ r₁.1.2.2 x r₁.2.1 r₁.2.2
        fun e₁ he₁ e₂ he₂ _ _ _ henv' ↦ ?_
      have hv1 := (hinv.ev_spec e₁ he₁).1; have hv2 := (hinv.ev_spec e₂ he₂).1
      rw [runAux_cmpLe, runAux_cmpLe]; simp only [AlgOperand.eval_const,
        (AlgOperand.eval_congr_env hv1 henv').trans (hval_of e₁ hv1).symm,
        (AlgOperand.eval_congr_env hv2 henv').trans (hval_of e₂ hv2).symm]; rfl
    have hpair := @mergeSortProg_runAux_pairwise (AffineArrangementInput n 1) ℝ (Event1D n) _ _
      (fun e₁ e₂ ↦ val e₁ ≤ val e₂) (fun e₁ e₂ ↦ le_total (val e₁) (val e₂)) ⟨fun _ _ _ ↦ le_trans⟩
      (fun e₁ e₂ ↦ cmpLe (.const (val e₁)) (.const (val e₂))) r₁.1.2.2 x r₁.2.1 r₁.2.2
      fun _ _ _ _ _ _ ↦ by
        rw [runAux_cmpLe]; simp only [AlgOperand.eval_const]
        exact ⟨of_decide_eq_true, decide_eq_true⟩
    rw [← hcongr, hr2] at hpair
    refine hpair.imp_of_mem fun {e₁ e₂} he₁ he₂ hle ↦ ?_
    have hv1 := (hinv.ev_spec e₁ (hperm.mem_iff.mp he₁)).1
    have hv2 := (hinv.ev_spec e₂ (hperm.mem_iff.mp he₂)).1
    rw [henv_of e₁ hv1, henv_of e₂ hv2]; rwa [hval_of e₁ hv1, hval_of e₂ hv2] at hle
  have hev2 : ∀ e ∈ l₂, a 0 e.2.2 ≠ 0 ∧ e.1.eval x env₂ = (-b e.2.2) / a 0 e.2.2 ∧
      (e.2.1 = true ↔ 0 < a 0 e.2.2) ∧ (e.2.1 = false ↔ a 0 e.2.2 < 0) := fun e he ↦ by
    obtain ⟨hv, hne, hev, ht, hf⟩ := hinv.ev_spec e (hperm.mem_iff.mp he)
    exact ⟨hne, (henv_of e hv).trans hev, ht, hf⟩
  have hcoord2 : ∀ i : Fin n,
      (0 < a 0 i → (∃ θ, (θ, true, i) ∈ l₂) ∧ r₁.1.1 i = false ∧ r₁.1.2.1 i = true) ∧
      (a 0 i < 0 → (∃ θ, (θ, false, i) ∈ l₂) ∧ r₁.1.1 i = true ∧ r₁.1.2.1 i = false) ∧
      (a 0 i = 0 → r₁.1.1 i = decide (0 < b i) ∧ r₁.1.2.1 i = decide (b i < 0)) := fun i ↦ by
    obtain ⟨c1, c2, c3⟩ := hinv.coord_spec i i.isLt
    exact ⟨fun h ↦ ⟨⟨_, hperm.mem_iff.mpr (c1 h).1.choose_spec⟩, (c1 h).2⟩,
      fun h ↦ ⟨⟨_, hperm.mem_iff.mpr (c2 h).1.choose_spec⟩, (c2 h).2⟩, fun h ↦ (c3 h).2⟩
  have hunvisited_all : (∀ e ∈ l₂, w 0 < e.1.eval x env₂) →
      (affineSignVec a b w, affineSignVec (-a) (-b) w) = (r₁.1.1, r₁.1.2.1) := fun hall ↦ by
    refine Prod.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_)
    · simp only [affineSignVec_apply, Fin.sum_univ_one]
      exact (sweep1D_coord_of_unvisited a b w r₁.1.1 r₁.1.2.1 l₂ env₂
        (fun e he ↦ ⟨(hev2 e he).1, (hev2 e he).2.1⟩) hcoord2 i fun e he _ ↦ hall e he).1.symm
    · simp only [affineSignVec_apply, Pi.neg_apply, Fin.sum_univ_one]
      exact (sweep1D_coord_of_unvisited a b w r₁.1.1 r₁.1.2.1 l₂ env₂
        (fun e he ↦ ⟨(hev2 e he).1, (hev2 e he).2.1⟩) hcoord2 i fun e he _ ↦ hall e he).2.symm
  rw [hr2]; cases l₂ with
  | nil =>
    simp only [sweepEvents1D, AlgProg.runAux_ret, List.mem_singleton]
    exact hunvisited_all (by simp)
  | cons e0 rest =>
    by_cases hw_before : w 0 < e0.1.eval x env₂
    · simp only [sweepEvents1D, AlgProg.runAux_bind, AlgProg.runAux_ret]
      exact List.mem_cons.mpr (Or.inl (hunvisited_all fun e he ↦ (List.mem_cons.mp he).elim
        (fun h ↦ h ▸ hw_before)
        (fun h ↦ lt_of_lt_of_le hw_before ((List.pairwise_cons.mp hsorted).1 e h))))
    · have hinit_inv : SweepPrefixInv x env₂ (r₁.1.1, r₁.1.2.1) [e0] e0
          (sweepOpenStep r₁.1.1 r₁.1.2.1 e0.2.1 e0.2.2)
          (sweepTieStep r₁.1.1 r₁.1.2.1 e0.2.2) := by
        refine ⟨List.pairwise_singleton _ e0, by simp, List.nodup_singleton _, ?_, ?_⟩
        · intro i hi; simp [sweepOpenStep, sweepTieStep, Function.update_of_ne (by simpa using hi)]
        · intro z hz; rw [List.mem_singleton.mp hz]; simp [sweepOpenStep, sweepTieStep]
      obtain ⟨pref', last, rest', vO', vT', happ, hinv', hlast, hrest', hvO', hvT'⟩ :=
        sweepAux1D_search x env₂ (r₁.1.1, r₁.1.2.1) [e0] e0 _ _ rest hinit_inv hsorted
          (by simpa using (hperm.map _).nodup_iff.mpr hinv.nodup) (w 0) (le_of_not_gt hw_before)
      have haux_indep : ∀ prev vO vT (rem : List (Event1D n)) k',
          ((sweepAux1D prev vO vT rem).runAux x k' env₂).1 =
          ((sweepAux1D prev vO vT rem).runAux x 0 env₂).1 := fun prev vO vT rem ↦ by
        induction rem generalizing prev vO vT with
        | nil => exact fun _ ↦ rfl
        | cons e r ih =>
          intro k'; simp only [sweepAux1D, AlgProg.runAux_bind, AlgProg.runAux_ret, runAux_cmpLt,
            ih e _ _ k']
      simp only [sweepEvents1D, AlgProg.runAux_bind, AlgProg.runAux_ret]
      rw [haux_indep]
      have houtside : ∀ i ∉ pref'.map (fun e ↦ e.2.2),
          r₁.1.1 i = decide (0 < w 0 * a 0 i + b i) ∧
          r₁.1.2.1 i = decide (0 < w 0 * -a 0 i + -b i) := fun i hi ↦
        sweep1D_coord_of_unvisited a b w r₁.1.1 r₁.1.2.1 (e0 :: rest) env₂
          (fun e he ↦ ⟨(hev2 e he).1, (hev2 e he).2.1⟩) hcoord2 i fun e he hidx ↦
            (List.mem_append.mp (happ ▸ he)).elim
              (fun hp ↦ absurd (hidx ▸ List.mem_map_of_mem hp) hi) (hrest' e)
      have hinside : ∀ e ∈ pref',
          (e.1.eval x env₂ < w 0 →
            vO'.1 e.2.2 = decide (0 < w 0 * a 0 e.2.2 + b e.2.2) ∧
            vO'.2 e.2.2 = decide (0 < w 0 * -a 0 e.2.2 + -b e.2.2)) ∧
          (e.1.eval x env₂ = w 0 →
            decide (0 < w 0 * a 0 e.2.2 + b e.2.2) = false ∧
            decide (0 < w 0 * -a 0 e.2.2 + -b e.2.2) = false) := fun e he ↦ by
        obtain ⟨hne, heval, ht, hf⟩ := hev2 e (by
          rw [show e0 :: rest = [e0] ++ rest from rfl, happ]; exact List.mem_append_left rest' he)
        obtain ⟨ho1, ho2, _, _⟩ := hinv'.inside e he
        rw [heval, ho1, ho2]; refine ⟨fun hlt ↦ ?_, fun heq ↦ ?_⟩
        · cases htag : e.2.1
          · have hmul : w 0 * a 0 e.2.2 < -b e.2.2 := (div_lt_iff_of_neg (hf.mp htag)).mp hlt
            exact ⟨(decide_eq_false (by linarith)).symm, (decide_eq_true (by linarith)).symm⟩
          · have hmul : -b e.2.2 < w 0 * a 0 e.2.2 := (div_lt_iff₀ (ht.mp htag)).mp hlt
            exact ⟨(decide_eq_true (by linarith)).symm, (decide_eq_false (by linarith)).symm⟩
        · have hmul : -b e.2.2 = w 0 * a 0 e.2.2 := (div_eq_iff hne).mp heq
          exact ⟨decide_eq_false (by linarith), decide_eq_false (by linarith)⟩
      have hvp := sweep1D_match_signVec hinv' a b w r₁.1.1 vO'.1 vT'.1
        (fun e he ↦ ⟨fun hlt ↦ (((hinv'.inside e he).2.2.1 hlt).1).trans (hinv'.inside e he).1.symm,
          fun heq ↦ ((hinv'.inside e he).2.2.2 heq).1⟩)
        (fun i hi ↦ ⟨(hinv'.outside i hi).1, (hinv'.outside i hi).2.2.1⟩)
        (fun i hi ↦ (houtside i hi).1) (fun e he hlt ↦ ((hinside e he).1 hlt).1)
        (fun e he heq ↦ ((hinside e he).2 heq).1) hlast
      have hvn := sweep1D_match_signVec hinv' (-a) (-b) w r₁.1.2.1 vO'.2 vT'.2
        (fun e he ↦
          ⟨fun hlt ↦ (((hinv'.inside e he).2.2.1 hlt).2).trans (hinv'.inside e he).2.1.symm,
          fun heq ↦ ((hinv'.inside e he).2.2.2 heq).2⟩)
        (fun i hi ↦ ⟨(hinv'.outside i hi).2.1, (hinv'.outside i hi).2.2.2⟩)
        (fun i hi ↦ (houtside i hi).2) (fun e he hlt ↦ ((hinside e he).1 hlt).2)
        (fun e he heq ↦ ((hinside e he).2 heq).2) hlast
      split_ifs at hvp hvn
      · have hprod : (affineSignVec a b w, affineSignVec (-a) (-b) w) = vT' :=
          Prod.ext hvp hvn
        exact hprod ▸ List.mem_cons_of_mem _ hvT'
      · have hprod : (affineSignVec a b w, affineSignVec (-a) (-b) w) = vO' :=
          Prod.ext hvp hvn
        exact hprod ▸ List.mem_cons_of_mem _ hvO'

end OneDimSweep

end Computability
