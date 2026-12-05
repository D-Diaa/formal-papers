module
public import PaperLib.Optimization.Qubo.HyperplaneSweep
/-!
# Multi-Dimensional Hyperplane-Arrangement Sign-Vector Enumeration
This module constructs recursive algebraic computation tree programs
(`PaperLib.Computability.AlgProg`) enumerating all realizable sign vectors of affine and central
homogeneous hyperplane arrangements in `ℝ^r` via projective dimensional reduction from
`affineTrichotomyOneDim`:
- `affineSignProg`: enumerates all realizable strict-positivity Boolean sign vectors
  `affineSignVec a b w` of an `n`-hyperplane affine arrangement in `ℝ^r` in `O(n^r)` output
  cardinality (`length_eval_affineSignProg_le`) and `O(n^r log n)` tree depth
  (`hasDepthLe_affineSignProg`), with unconditional division safety (`hasSafeExec_affineSignProg`)
  and completeness (`mem_eval_affineSignProg`).
- `homogSignProg`: enumerates all realizable strict-positivity Boolean sign vectors
  `homogSignVec u w` of a central homogeneous hyperplane arrangement in `ℝ^r` in `O(n^{r-1})`
  output cardinality (`length_eval_homogSignProg_le`) and `O(n^{r-1} log n)` tree depth for
  `r ≥ 2` (`hasDepthLe_homogSignProg`), with `≤ 3` outputs and depth `≤ 2 * n` at `r = 1`.

## Main declarations
- `Computability.affineSignProg`, `Computability.mem_eval_affineSignProg`,
  `Computability.hasSafeExec_affineSignProg`, `Computability.length_eval_affineSignProg_le`,
  `Computability.hasDepthLe_affineSignProg`: affine hyperplane-arrangement enumeration program and
  correctness, division safety, output cardinality, and depth bounds.
- `Computability.homogSignProg`, `Computability.mem_eval_homogSignProg`,
  `Computability.hasSafeExec_homogSignProg`, `Computability.length_eval_homogSignProg_le`,
  `Computability.hasDepthLe_homogSignProg`: central homogeneous arrangement enumeration program
  and bounds.
-/
@[expose] public section
namespace Computability

open PaperLib.Computability
section RecursiveArrangement

private abbrev arrEnv {n r : ℕ} (a : Fin r → Fin n → ℝ) (b : Fin n → ℝ) :
    AffineArrangementInput n r → ℝ :=
  Sum.elim (fun p ↦ a p.1 p.2) b

private lemma clog_two_add_two_pos (n : ℕ) : 1 ≤ Nat.clog 2 (n + 2) :=
  Nat.clog_pos (by omega) (by omega)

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

/-- Base-case `r = 0` affine trichotomy program returning `[(decide (0 < b i), decide (b i < 0))]`
in depth `2 * n`. -/
def affineTrichotomyZero (n : ℕ) :
    AlgProg (AffineArrangementInput n 0) ℝ (List ((Fin n → Bool) × (Fin n → Bool))) :=
  (evalFinVec n fun i ↦ cmpLt (.const 0) (.input (Sum.inr i))).bind fun vp ↦
    (evalFinVec n fun i ↦ cmpLt (.input (Sum.inr i)) (.const 0)).bind fun vn ↦ .ret [(vp, vn)]

/-- Reconstructs the pre-hit open-cell trichotomy pair along `+e_{last}` from an on-hyperplane
trichotomy pair `(vp, vn)` and the sign vectors `(posLast, negLast)` of the last column. -/
def preHitPair {n : ℕ} (posLast negLast : Fin n → Bool)
    (p : (Fin n → Bool) × (Fin n → Bool)) : (Fin n → Bool) × (Fin n → Bool) :=
  (fun i ↦ p.1 i || (!p.1 i && !p.2 i && negLast i),
   fun i ↦ p.2 i || (!p.1 i && !p.2 i && posLast i))

/-- Subprogram computing the eliminated `r' × n` matrix operands
`a_{s, i} - (a_{s, i₀} / a_{k, i₀}) a_{k, i}` when pivoting row `k` on hyperplane `i₀`. -/
def elimRowProg (n r' : ℕ) (i₀ : Fin n) (k : Fin (r' + 1)) :
    AlgProg (AffineArrangementInput n (r' + 1)) ℝ
      (Fin r' → Fin n → AlgOperand (AffineArrangementInput n (r' + 1)) ℝ) :=
  evalFinVec r' fun s ↦ evalFinVec n fun i ↦
    (divOp (.input (Sum.inl (k.succAbove s, i₀))) (.input (Sum.inl (k, i₀)))).bind fun q ↦
      (mulOp q (.input (Sum.inl (k, i)))).bind fun prod ↦
        subOp (.input (Sum.inl (k.succAbove s, i))) prod

/-- Subprogram computing the eliminated offset operands `b_i - (b_{i₀} / a_{k, i₀}) a_{k, i}`
when pivoting row `k` on hyperplane `i₀`. -/
def elimOffsetProg (n r' : ℕ) (i₀ : Fin n) (k : Fin (r' + 1)) :
    AlgProg (AffineArrangementInput n (r' + 1)) ℝ
      (Fin n → AlgOperand (AffineArrangementInput n (r' + 1)) ℝ) :=
  evalFinVec n fun i ↦
    (divOp (.input (Sum.inr i₀)) (.input (Sum.inl (k, i₀)))).bind fun qb ↦
      (mulOp qb (.input (Sum.inl (k, i)))).bind fun prodb ↦
        subOp (.input (Sum.inr i)) prodb

/-- Single coordinate-elimination subprogram along `(i₀, k)` in `affineTrichotomyStep`, solving
`L_{i₀}(w) = 0` for `w_k` when `a k i₀ ≠ 0` and emitting both on-hyperplane and pre-hit pairs. -/
def affineElimStep (n r' : ℕ)
    (sub : AlgProg (AffineArrangementInput n r') ℝ (List ((Fin n → Bool) × (Fin n → Bool))))
    (posLast negLast : Fin n → Bool) (i₀ : Fin n) (k : Fin (r' + 1))
    (acc : List ((Fin n → Bool) × (Fin n → Bool))) :
    AlgProg (AffineArrangementInput n (r' + 1)) ℝ (List ((Fin n → Bool) × (Fin n → Bool))) :=
  (cmpLt (.const 0) (.input (Sum.inl (k, i₀)))).bind fun posK ↦
    (cmpLt (.input (Sum.inl (k, i₀))) (.const 0)).bind fun negK ↦
      if posK || negK then
        (elimRowProg n r' i₀ k).bind fun a' ↦
          (elimOffsetProg n r' i₀ k).bind fun b' ↦
            (substProg (Sum.elim (fun p ↦ a' p.1 p.2) b') sub).bind fun elimPairs ↦
              .ret (elimPairs ++ elimPairs.map (preHitPair posLast negLast) ++ acc)
      else .ret acc

/-- One recursive dimensional-reduction step from `r' + 1` dimensions to `r'` dimensions, combining
(a) the ray `t → +∞` along `Fin.last r'` with (b) coordinate elimination along every
non-degenerate pair `(i₀, k)` emitting both on-hyperplane and pre-hit trichotomy pairs. -/
def affineTrichotomyStep (n r' : ℕ)
    (sub : AlgProg (AffineArrangementInput n r') ℝ (List ((Fin n → Bool) × (Fin n → Bool)))) :
    AlgProg (AffineArrangementInput n (r' + 1)) ℝ (List ((Fin n → Bool) × (Fin n → Bool))) :=
  (evalFinVec n fun i ↦ cmpLt (.const 0) (.input (Sum.inl (Fin.last r', i)))).bind fun posLast ↦
    (evalFinVec n fun i ↦ cmpLt (.input (Sum.inl (Fin.last r', i))) (.const 0)).bind fun negLast ↦
      (substProg (Sum.elim (fun p ↦ .input (Sum.inl (p.1.castSucc, p.2)))
          (fun i ↦ .input (Sum.inr i))) sub).bind fun rayPairs ↦
        let rayOut := rayPairs.map fun p ↦
          (fun i ↦ if posLast i then true else if negLast i then false else p.1 i,
           fun i ↦ if posLast i then false else if negLast i then true else p.2 i)
        forFin n (fun i₀ acc₀ ↦
          forFin (r' + 1) (affineElimStep n r' sub posLast negLast i₀) acc₀) rayOut

/-- Recursive algebraic program enumerating trichotomy sign-vector pairs
`(affineSignVec a b w, affineSignVec (-a) (-b) w)` of an `n`-hyperplane affine arrangement in
`ℝ^r`. -/
def affineTrichotomyProg (n : ℕ) : (r : ℕ) →
    AlgProg (AffineArrangementInput n r) ℝ (List ((Fin n → Bool) × (Fin n → Bool)))
  | 0 => affineTrichotomyZero n
  | 1 => affineTrichotomyOneDim n
  | r' + 2 => affineTrichotomyStep n (r' + 1) (affineTrichotomyProg n (r' + 1))

/-- Recursive polynomial length bounding constants `(C_r, D_r)` for `affineSignProg n r`, giving
output length at most `C_r * n ^ r + D_r`. -/
def affineSignLenConst : ℕ → ℕ × ℕ
  | 0 => (0, 1) | 1 => (2, 1)
  | r' + 2 => let cd := affineSignLenConst (r' + 1)
      (2 * (r' + 2) * cd.1 + cd.1 + 2 * (r' + 2) * cd.2, cd.1 + 2 * (r' + 2) * cd.2 + cd.2)

/-- Recursive polynomial-logarithmic depth bounding constants `(K_r, L_r)` for `affineSignProg n r`
(`r ≥ 1`), giving tree depth at most `K_r * n ^ r * Nat.clog 2 (n + 2) + L_r` (`n` at `r = 0`). -/
def affineSignDepthConst : ℕ → ℕ × ℕ
  | 0 => (0, 0) | 1 => (12, 6)
  | r' + 2 => let kl := affineSignDepthConst (r' + 1)
      (2 + kl.1 + 2 * (r' + 2) + 3 * (r' + 2) ^ 2 + (r' + 2) * kl.1 + (r' + 2) * kl.2,
       2 + kl.2 + 2 * (r' + 2) + 3 * (r' + 2) ^ 2 + (r' + 2) * kl.2)

/-- Recursive algebraic computation tree program enumerating all realizable Boolean sign vectors
`affineSignVec a b w` of an `n`-hyperplane affine arrangement in `ℝ^r`. -/
def affineSignProg (n : ℕ) : (r : ℕ) → AlgProg (AffineArrangementInput n r) ℝ (List (Fin n → Bool))
  | 0 => (evalFinVec n fun i ↦ cmpLt (.const 0) (.input (Sum.inr i))).bind fun v ↦ .ret [v]
  | r' + 1 => (affineTrichotomyProg n (r' + 1)).bind fun ps ↦ .ret (ps.map Prod.fst)

private lemma forFin_subset_of_step_subset {ι K α : Type*} [Field K] [LinearOrder K] {m : ℕ}
    {step : Fin m → List α → AlgProg ι K (List α)} (x : ι → K)
    (hmono : ∀ i acc k' env', acc ⊆ ((step i acc).runAux x k' env').1)
    (init : List α) (k : ℕ) (env : ℕ → K) :
    init ⊆ ((forFin m step init).runAux x k env).1 ∧
    ∀ i₀ : Fin m, ∃ (k' : ℕ) (env' : ℕ → K) (acc' : List α),
      ((step i₀ acc').runAux x k' env').1 ⊆ ((forFin m step init).runAux x k env).1 := by
  induction m generalizing init k env with
  | zero => exact ⟨fun _ h ↦ h, fun i₀ ↦ Fin.elim0 i₀⟩
  | succ m ih =>
    rw [forFin_succ, AlgProg.runAux_bind]; set r1 := (step 0 init).runAux x k env
    have ih' := @ih (fun i ↦ step i.succ) (fun i ↦ hmono i.succ) r1.1 r1.2.1 r1.2.2
    exact ⟨List.Subset.trans (hmono 0 init k env) ih'.1, Fin.cases ⟨k, env, init, ih'.1⟩ ih'.2⟩

private lemma forFin_length_le_of_step_le {ι K α : Type*} [Field K] [LinearOrder K] {m B : ℕ}
    {step : Fin m → List α → AlgProg ι K (List α)} (x : ι → K)
    (hlen : ∀ i acc k' env', ((step i acc).runAux x k' env').1.length ≤ acc.length + B)
    (init : List α) (k : ℕ) (env : ℕ → K) :
    ((forFin m step init).runAux x k env).1.length ≤ init.length + m * B := by
  induction m generalizing init k env with
  | zero => simp
  | succ m ih =>
    rw [forFin_succ, AlgProg.runAux_bind]; set r1 := (step 0 init).runAux x k env
    have h2 := @ih (fun i ↦ step i.succ) (fun i ↦ hlen i.succ) r1.1 r1.2.1 r1.2.2
    have h1 := hlen 0 init k env
    calc ((forFin m (fun i ↦ step i.succ) r1.1).runAux x r1.2.1 r1.2.2).1.length
        ≤ r1.1.length + m * B := h2
      _ ≤ init.length + (m + 1) * B := by linarith [show (m + 1) * B = B + m * B by ring]

private lemma elimCell_runAux_spec {ι : Type*} (o₁ o₂ o₃ o₄ : AlgOperand ι ℝ)
    (x : ι → ℝ) (k : ℕ) (env : ℕ → ℝ) (h1 : ∀ id, o₁ ≠ .var id) (h2 : ∀ id, o₂ ≠ .var id)
    (h3 : ∀ id, o₃ ≠ .var id) (h4 : ∀ id, o₄ ≠ .var id) :
    let r := ((divOp o₁ o₂).bind fun q ↦ (mulOp q o₃).bind fun p ↦ subOp o₄ p).runAux x k env
    r.1.ValidBelow r.2.1 ∧ r.1.eval x r.2.2 =
      o₄.eval x env - (o₁.eval x env / o₂.eval x env) * o₃.eval x env := by
  cases o₁ <;> cases o₂ <;> cases o₃ <;> cases o₄ <;>
    simp_all [AlgProg.runAux_bind, runAux_divOp, runAux_mulOp, runAux_subOp]

private lemma eval_elim_row_and_offset (n r' : ℕ) (a : Fin (r' + 1) → Fin n → ℝ) (b : Fin n → ℝ)
    (i₀ : Fin n) (k : Fin (r' + 1)) (k₂ : ℕ) (env₂ : ℕ → ℝ) :
    let x := Sum.elim (fun p : Fin (r' + 1) × Fin n ↦ a p.1 p.2) b
    let r_a := (elimRowProg n r' i₀ k).runAux x k₂ env₂
    let r_b := (elimOffsetProg n r' i₀ k).runAux x r_a.2.1 r_a.2.2
    (∀ s i, (r_a.1 s i).ValidBelow r_b.2.1 ∧
      (r_a.1 s i).eval x r_b.2.2 =
        a (k.succAbove s) i - (a (k.succAbove s) i₀ / a k i₀) * a k i) ∧
    (∀ i, (r_b.1 i).ValidBelow r_b.2.1 ∧
      (r_b.1 i).eval x r_b.2.2 = b i - (b i₀ / a k i₀) * a k i) := by
  intro x r_a r_b; dsimp only [r_a, r_b]; unfold elimRowProg elimOffsetProg
  have hmono1 : ∀ {k₁ k₂ : ℕ} {e₁ e₂ : ℕ → ℝ}
      {op : AlgOperand (AffineArrangementInput n (r' + 1)) ℝ} {v : ℝ},
      k₁ ≤ k₂ → (∀ j < k₁, e₂ j = e₁ j) →
      (op.ValidBelow k₁ ∧ op.eval x e₁ = v) → (op.ValidBelow k₂ ∧ op.eval x e₂ = v) :=
    fun hk henv hp ↦ ⟨hp.1.mono hk, (AlgOperand.eval_congr_env hp.1 henv).trans hp.2⟩
  have ha_res := evalFinVec_runAux_spec (k := k₂) (x := x) (env := env₂)
    (P := fun k' env' s (row : Fin n → AlgOperand (AffineArrangementInput n (r' + 1)) ℝ) ↦
      ∀ i, (row i).ValidBelow k' ∧
        (row i).eval x env' = a (k.succAbove s) i - (a (k.succAbove s) i₀ / a k i₀) * a k i)
    (fun hk' henv' hp i ↦ hmono1 hk' henv' (hp i))
    (fun s k' env' _ _ ↦ evalFinVec_runAux_spec (k := k') (x := x) (env := env')
      (P := fun k'' env'' i (op : AlgOperand (AffineArrangementInput n (r' + 1)) ℝ) ↦
        op.ValidBelow k'' ∧
          op.eval x env'' = a (k.succAbove s) i - (a (k.succAbove s) i₀ / a k i₀) * a k i)
      (fun hk'' henv'' hp ↦ hmono1 hk'' henv'' hp)
      (fun i k'' env'' _ _ ↦ by
        simpa [x] using elimCell_runAux_spec
          (.input (Sum.inl (k.succAbove s, i₀))) (.input (Sum.inl (k, i₀)))
          (.input (Sum.inl (k, i))) (.input (Sum.inl (k.succAbove s, i))) x k'' env''
          (by simp) (by simp) (by simp) (by simp)))
  have hb_res := evalFinVec_runAux_spec (x := x)
    (k := ((evalFinVec r' fun s ↦ evalFinVec n fun i ↦
      (divOp (.input (Sum.inl (k.succAbove s, i₀))) (.input (Sum.inl (k, i₀)))).bind fun q ↦
      (mulOp q (.input (Sum.inl (k, i)))).bind fun prod ↦
      subOp (.input (Sum.inl (k.succAbove s, i))) prod).runAux x k₂ env₂).2.1)
    (env := ((evalFinVec r' fun s ↦ evalFinVec n fun i ↦
      (divOp (.input (Sum.inl (k.succAbove s, i₀))) (.input (Sum.inl (k, i₀)))).bind fun q ↦
      (mulOp q (.input (Sum.inl (k, i)))).bind fun prod ↦
      subOp (.input (Sum.inl (k.succAbove s, i))) prod).runAux x k₂ env₂).2.2)
    (P := fun k' env' i (op : AlgOperand (AffineArrangementInput n (r' + 1)) ℝ) ↦
      op.ValidBelow k' ∧ op.eval x env' = b i - (b i₀ / a k i₀) * a k i)
    (fun hk' henv' hp ↦ hmono1 hk' henv' hp)
    (fun i k' env' _ _ ↦ by
      simpa [x] using elimCell_runAux_spec
        (.input (Sum.inr i₀)) (.input (Sum.inl (k, i₀)))
        (.input (Sum.inl (k, i))) (.input (Sum.inr i)) x k' env'
        (by simp) (by simp) (by simp) (by simp))
  refine ⟨fun s i ↦ ?_, hb_res⟩; obtain ⟨hva, heva⟩ := ha_res s i
  exact ⟨hva.mono (AlgProg.le_runAux_reg _ x _ _),
    (AlgOperand.eval_congr_env hva fun j hj ↦ AlgProg.runAux_env_eq_of_lt _ x _ _ hj).trans heva⟩

private lemma affineElimStep_runAux_active (n r' : ℕ)
    (sub : AlgProg (AffineArrangementInput n r') ℝ (List ((Fin n → Bool) × (Fin n → Bool))))
    (posLast negLast : Fin n → Bool) (a : Fin (r' + 1) → Fin n → ℝ) (b : Fin n → ℝ)
    (i₀ : Fin n) (k : Fin (r' + 1)) (acc : List ((Fin n → Bool) × (Fin n → Bool)))
    (k' : ℕ) (env' : ℕ → ℝ) (hne : a k i₀ ≠ 0) :
    let x := Sum.elim (fun p : Fin (r' + 1) × Fin n ↦ a p.1 p.2) b
    let a' : Fin r' → Fin n → ℝ := fun s i ↦
      a (k.succAbove s) i - (a (k.succAbove s) i₀ / a k i₀) * a k i
    let b' : Fin n → ℝ := fun i ↦ b i - (b i₀ / a k i₀) * a k i
    ∃ (k₂ : ℕ) (env₂ : ℕ → ℝ),
      let elimPairs := (sub.runAux (Sum.elim (fun p ↦ a' p.1 p.2) b') k₂ env₂).1
      ((affineElimStep n r' sub posLast negLast i₀ k acc).runAux x k' env').1 =
        elimPairs ++ elimPairs.map (preHitPair posLast negLast) ++ acc := by
  intro x a' b'
  have hne_bool : (decide (0 < a k i₀) || decide (a k i₀ < 0)) = true := by
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · simp [hlt, not_lt_of_gt hlt]
    · simp [hgt]
  obtain ⟨ha_ev, hb_ev⟩ := eval_elim_row_and_offset n r' a b i₀ k k' env'
  set r_a := (elimRowProg n r' i₀ k).runAux x k' env'
  set r_b := (elimOffsetProg n r' i₀ k).runAux x r_a.2.1 r_a.2.2
  have hsub_v : ∀ p : AffineArrangementInput n r',
      (Sum.elim (fun q ↦ r_a.1 q.1 q.2) r_b.1 p).ValidBelow r_b.2.1 := fun p ↦ by
    rcases p with ⟨s, i⟩ | i <;> [exact (ha_ev s i).1; exact (hb_ev i).1]
  refine ⟨r_b.2.1, r_b.2.2, ?_⟩; unfold affineElimStep
  simp only [AlgProg.runAux_bind, runAux_cmpLt, AlgOperand.eval_const, AlgOperand.eval_input, x,
    Sum.elim_inl]
  split_ifs with hcond
  · simp only [AlgProg.runAux_bind, AlgProg.runAux_ret]; rw [substProg_runAux hsub_v]
    have harg : (fun p : AffineArrangementInput n r' ↦
        (Sum.elim (fun q ↦ r_a.1 q.1 q.2) r_b.1 p).eval x r_b.2.2) =
        Sum.elim (fun p : Fin r' × Fin n ↦ a' p.1 p.2) b' := by
      ext p; rcases p with ⟨s, i⟩ | i <;> [exact (ha_ev s i).2; exact (hb_ev i).2]
    rw [harg]
  · exfalso; apply hcond
    exact (congrArg₂ (· || ·) (decide_eq_decide.mpr Iff.rfl)
      (decide_eq_decide.mpr Iff.rfl)).trans hne_bool

private lemma hasSafeExecFrom_affineTrichotomyStep (n r' : ℕ)
    {sub : AlgProg (AffineArrangementInput n r') ℝ (List ((Fin n → Bool) × (Fin n → Bool)))}
    (hsub : ∀ (a' : Fin r' → Fin n → ℝ) (b' : Fin n → ℝ) (k : ℕ) (env : ℕ → ℝ),
      sub.HasSafeExecFrom k (Sum.elim (fun p ↦ a' p.1 p.2) b') env)
    (a : Fin (r' + 1) → Fin n → ℝ) (b : Fin n → ℝ) (k₀ : ℕ) (env₀ : ℕ → ℝ) :
    (affineTrichotomyStep n r' sub).HasSafeExecFrom k₀ (Sum.elim (fun p ↦ a p.1 p.2) b) env₀ := by
  set x := Sum.elim (fun p : Fin (r' + 1) × Fin n ↦ a p.1 p.2) b
  rw [affineTrichotomyStep, AlgProg.hasSafeExecFrom_bind]
  refine ⟨hasSafeExecFrom_evalFinVec _ _ _ (fun _ _ _ _ _ ↦ hasSafeExecFrom_cmpLt _ _ _ _ _), ?_⟩
  set r₁ := (evalFinVec n fun i ↦ cmpLt (.const 0) (.input (Sum.inl (Fin.last r',
    i)))).runAux x k₀ env₀
  rw [AlgProg.hasSafeExecFrom_bind]
  refine ⟨hasSafeExecFrom_evalFinVec _ _ _ (fun _ _ _ _ _ ↦ hasSafeExecFrom_cmpLt _ _ _ _ _), ?_⟩
  set r₂ := (evalFinVec n fun i ↦ cmpLt (.input (Sum.inl (Fin.last r',
    i))) (.const 0)).runAux x r₁.2.1 r₁.2.2
  rw [AlgProg.hasSafeExecFrom_bind]
  refine ⟨(hasSafeExecFrom_substProg (fun p ↦ by cases p <;> simp) sub x r₂.2.2).mpr ?_, ?_⟩
  · have harg : (fun p : AffineArrangementInput n r' ↦
        (Sum.elim (fun q : Fin r' × Fin n ↦
            (AlgOperand.input (Sum.inl (q.1.castSucc, q.2)) :
              AlgOperand (AffineArrangementInput n (r' + 1)) ℝ))
          (fun i : Fin n ↦ AlgOperand.input (Sum.inr i)) p).eval x r₂.2.2) =
        Sum.elim (fun q : Fin r' × Fin n ↦ a q.1.castSucc q.2) b := by ext p; cases p <;> rfl
    rw [harg]; exact hsub (fun s i ↦ a s.castSucc i) b r₂.2.1 r₂.2.2
  · refine hasSafeExecFrom_forFin _ _ _ _ fun i₀ _ k₁ env₁ _ _ ↦
      hasSafeExecFrom_forFin _ _ _ _ fun k _ k₂ env₂ _ _ ↦ ?_
    unfold affineElimStep; rw [AlgProg.hasSafeExecFrom_bind];
      refine ⟨hasSafeExecFrom_cmpLt _ _ _ _ _, ?_⟩
    rw [AlgProg.hasSafeExecFrom_bind]; refine ⟨hasSafeExecFrom_cmpLt _ _ _ _ _, ?_⟩
    simp only [runAux_cmpLt, AlgOperand.eval_const, AlgOperand.eval_input, x, Sum.elim_inl]
    split_ifs with hne_bool
    · have hne : a k i₀ ≠ 0 := by
        simp only [Bool.or_eq_true] at hne_bool; rcases hne_bool with hpos | hneg
        · exact ne_of_gt (of_decide_eq_true hpos)
        · exact ne_of_lt (of_decide_eq_true hneg)
      have hcell : ∀ (o₁ o₂ o₃ : AlgOperand (AffineArrangementInput n (r' + 1)) ℝ) k' env',
          ((divOp o₁ (.input (Sum.inl (k, i₀)))).bind fun q ↦
            (mulOp q o₂).bind fun p ↦ subOp o₃ p).HasSafeExecFrom k' x env' :=
              fun o₁ o₂ o₃ k' env' ↦ by
        rw [AlgProg.hasSafeExecFrom_bind]; refine ⟨(hasSafeExecFrom_divOp_iff _ _ _ _ _).mpr hne,
          ?_⟩
        rw [AlgProg.hasSafeExecFrom_bind]; exact ⟨hasSafeExecFrom_mulOp _ _ _ _ _,
          hasSafeExecFrom_subOp _ _ _ _ _⟩
      rw [AlgProg.hasSafeExecFrom_bind]
      refine ⟨hasSafeExecFrom_evalFinVec _ _ _ (fun s _ _ _ _ ↦
        hasSafeExecFrom_evalFinVec _ _ _ fun i _ _ _ _ ↦ hcell _ _ _ _ _), ?_⟩
      obtain ⟨ha_v, hb_v⟩ := eval_elim_row_and_offset n r' a b i₀ k k₂ env₂
      set r_a := (elimRowProg n r' i₀ k).runAux x k₂ env₂
      set r_b := (elimOffsetProg n r' i₀ k).runAux x r_a.2.1 r_a.2.2
      rw [AlgProg.hasSafeExecFrom_bind]
      refine ⟨hasSafeExecFrom_evalFinVec _ _ _ (fun i _ _ _ _ ↦ hcell _ _ _ _ _), ?_⟩
      have hsub_v : ∀ p : AffineArrangementInput n r',
          (Sum.elim (fun q ↦ r_a.1 q.1 q.2) r_b.1 p).ValidBelow r_b.2.1 := fun p ↦ by
        rcases p with ⟨s, i⟩ | i <;> [exact (ha_v s i).1; exact (hb_v i).1]
      rw [AlgProg.hasSafeExecFrom_bind]
      refine ⟨(hasSafeExecFrom_substProg hsub_v sub x r_b.2.2).mpr ?_,
        (AlgProg.hasSafeExecFrom_ret _ _ _ _).mpr trivial⟩
      have harg2 : (fun p : AffineArrangementInput n r' ↦
          (Sum.elim (fun q ↦ r_a.1 q.1 q.2) r_b.1 p).eval x r_b.2.2) =
          Sum.elim (fun q : Fin r' × Fin n ↦ (r_a.1 q.1 q.2).eval x r_b.2.2)
            (fun i ↦ (r_b.1 i).eval x r_b.2.2) := by ext p; cases p <;> rfl
      rw [harg2]
      exact hsub (fun s i ↦ (r_a.1 s i).eval x r_b.2.2)
        (fun i ↦ (r_b.1 i).eval x r_b.2.2) r_b.2.1 r_b.2.2
    · exact (AlgProg.hasSafeExecFrom_ret _ _ _ _).mpr trivial

private lemma neg_affine_sum {r : ℕ} (w : Fin r → ℝ) (a : Fin r → ℝ) (b : ℝ) :
    (∑ s : Fin r, w s * -a s) + -b = -((∑ s : Fin r, w s * a s) + b) := by
  simp only [mul_neg, Finset.sum_neg_distrib]; ring

private lemma elim_coord_identity {n r' : ℕ} (a : Fin (r' + 1) → Fin n → ℝ) (b : Fin n → ℝ)
    (i₀ : Fin n) (k : Fin (r' + 1)) (hne : a k i₀ ≠ 0) {w : Fin (r' + 1) → ℝ}
    (hzero : (∑ s : Fin (r' + 1), w s * a s i₀) + b i₀ = 0) (i : Fin n) :
    (∑ s : Fin r', w (k.succAbove s) *
        (a (k.succAbove s) i - (a (k.succAbove s) i₀ / a k i₀) * a k i)) +
      (b i - (b i₀ / a k i₀) * a k i) = (∑ s : Fin (r' + 1), w s * a s i) + b i := by
  rw [Fin.sum_univ_succAbove _ k] at hzero ⊢
  have hwk : w k = -((∑ s : Fin r', w (k.succAbove s) * a (k.succAbove s) i₀) + b i₀) / a k i₀ := by
    rw [eq_div_iff hne]; linarith
  have hcancel : (∑ s : Fin r', w (k.succAbove s) * ((a (k.succAbove s) i₀ / a k i₀) * a k i)) +
      (b i₀ / a k i₀) * a k i =
      ((∑ s : Fin r', w (k.succAbove s) * a (k.succAbove s) i₀) + b i₀) / a k i₀ * a k i := by
    simp only [div_eq_mul_inv]
    have hsum : (∑ s : Fin r', w (k.succAbove s) * (a (k.succAbove s) i₀ * (a k i₀)⁻¹ * a k i)) =
        ∑ s : Fin r', (a k i₀)⁻¹ * a k i * (w (k.succAbove s) * a (k.succAbove s) i₀) :=
      Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hsum, ← Finset.mul_sum]; ring
  rw [hwk, neg_div, neg_mul]; simp only [mul_sub, Finset.sum_sub_distrib]; linarith [hcancel]

private lemma preHit_coord_formula {Lw LwStar as0 τ : ℝ} (hL : LwStar = Lw + τ * as0) (hτ : 0 < τ)
    (hno0 : Lw = 0 → as0 = 0) (hmin_pos : Lw < 0 → 0 < as0 → LwStar ≤ 0)
    (hmin_neg : 0 < Lw → as0 < 0 → 0 ≤ LwStar) :
    decide (0 < Lw) =
      (decide (0 < LwStar) || (!decide (0 < LwStar) && !decide (LwStar < 0) && decide (as0 <
        0))) := by
  rcases lt_trichotomy Lw 0 with hlt | heq | hgt
  · rw [decide_eq_false (not_lt_of_gt hlt)]; by_cases has : as0 ≤ 0
    · have hls : LwStar < 0 := by nlinarith
      simp [not_lt_of_gt hls, hls]
    · push Not at has; have hls : LwStar ≤ 0 := hmin_pos hlt has
      simp [not_lt_of_ge hls, not_lt_of_ge (le_of_lt has)]
  · have ha0 : as0 = 0 := hno0 heq; have hls : LwStar = 0 := by rw [hL, heq, ha0]; ring
    simp [heq, hls, ha0]
  · rw [decide_eq_true hgt]; by_cases has : 0 ≤ as0
    · have hls : 0 < LwStar := by nlinarith
      simp [hls]
    · push Not at has; have hls : 0 ≤ LwStar := hmin_neg hgt has
      rcases lt_or_eq_of_le hls with hpos_s | hzero_s
      · simp [hpos_s, has]
      · simp [← hzero_s, has]

private lemma exists_ray_hit_hyperplane {n r' : ℕ} (a : Fin (r' + 1) → Fin n → ℝ) (b : Fin n → ℝ)
    (w : Fin (r' + 1) → ℝ)
    (hno_nz : ∀ i : Fin n, (∃ k : Fin (r' + 1), a k i ≠ 0) →
      (∑ s : Fin (r' + 1), w s * a s i) + b i ≠ 0)
    (hhit : ∃ i : Fin n,
      (((∑ s : Fin (r' + 1), w s * a s i) + b i < 0 ∧ 0 < a (Fin.last r') i) ∨
       (0 < (∑ s : Fin (r' + 1), w s * a s i) + b i ∧ a (Fin.last r') i < 0))) :
    ∃ (i₀ : Fin n) (τ : ℝ),
      a (Fin.last r') i₀ ≠ 0 ∧ 0 < τ ∧
      let wStar := Function.update w (Fin.last r') (w (Fin.last r') + τ)
      (∑ s : Fin (r' + 1), wStar s * a s i₀) + b i₀ = 0 ∧
      (affineSignVec a b w, affineSignVec (-a) (-b) w) =
        preHitPair (fun i ↦ decide (0 < a (Fin.last r') i))
          (fun i ↦ decide (a (Fin.last r') i < 0))
          (affineSignVec a b wStar, affineSignVec (-a) (-b) wStar) := by
  set s₀ : Fin (r' + 1) := Fin.last r'
  let L : (Fin (r' + 1) → ℝ) → Fin n → ℝ := fun v i ↦ (∑ s : Fin (r' + 1), v s * a s i) + b i
  let H : Finset (Fin n) :=
    Finset.univ.filter fun i ↦ (L w i < 0 ∧ 0 < a s₀ i) ∨ (0 < L w i ∧ a s₀ i < 0)
  have hH : H.Nonempty := by
    obtain ⟨i, hi⟩ := hhit; exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
  obtain ⟨i₀, hi₀H, hi₀_min⟩ := Finset.exists_min_image H (fun i ↦ -L w i / a s₀ i) hH
  have hi₀_prop := (Finset.mem_filter.mp hi₀H).2
  have ha_ne : a s₀ i₀ ≠ 0 := by
    rcases hi₀_prop with ⟨_, hpos⟩ | ⟨_, hneg⟩ <;> [exact ne_of_gt hpos; exact ne_of_lt hneg]
  set τ : ℝ := -L w i₀ / a s₀ i₀
  have hτ_pos : 0 < τ := by
    rcases hi₀_prop with ⟨hlt, hpos⟩ | ⟨hgt, hneg⟩
    · exact div_pos (neg_pos.mpr hlt) hpos
    · exact div_pos_of_neg_of_neg (neg_neg_of_pos hgt) hneg
  set wStar : Fin (r' + 1) → ℝ := Function.update w s₀ (w s₀ + τ)
  have hL_star : ∀ i : Fin n, L wStar i = L w i + τ * a s₀ i := fun i ↦ by
    simp only [L, wStar, Fin.sum_univ_castSucc, s₀,
      Function.update_of_ne (Fin.castSucc_ne_last _), Function.update_self]; ring
  have hzero_i₀ : L wStar i₀ = 0 := by
    rw [hL_star]; dsimp only [τ]; rw [div_mul_cancel₀ _ ha_ne]; ring
  have hmin_pos : ∀ i, L w i < 0 → 0 < a s₀ i → L wStar i ≤ 0 := fun i hlt has ↦ by
    have hmul : τ * a s₀ i ≤ -L w i :=
      (le_div_iff₀ has).mp (hi₀_min i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, Or.inl ⟨hlt,
        has⟩⟩))
    rw [hL_star]; linarith
  have hmin_neg : ∀ i, 0 < L w i → a s₀ i < 0 → 0 ≤ L wStar i := fun i hgt has ↦ by
    have hmul : -L w i ≤ τ * a s₀ i :=
      (le_div_iff_of_neg has).mp (hi₀_min i (Finset.mem_filter.mpr ⟨Finset.mem_univ i,
        Or.inr ⟨hgt, has⟩⟩))
    rw [hL_star]; linarith
  have hno0 : ∀ i, L w i = 0 → a s₀ i = 0 := fun i heq ↦ by
    by_contra hne; exact hno_nz i ⟨s₀, hne⟩ heq
  refine ⟨i₀, τ, ha_ne, hτ_pos, hzero_i₀, ?_⟩; ext i : 2
  · simp only [affineSignVec_apply, Pi.neg_apply, preHitPair]
    have hneg_star : decide (0 < (∑ s : Fin (r' + 1), wStar s * -a s i) + -b i) =
        decide (L wStar i < 0) :=
      decide_eq_decide.mpr (by rw [neg_affine_sum wStar (fun s ↦ a s i) (b i), neg_pos])
    rw [hneg_star]; exact preHit_coord_formula (hL_star i) hτ_pos (hno0 i) (hmin_pos i) (hmin_neg i)
  · simp only [affineSignVec_apply, Pi.neg_apply, preHitPair]
    have hneg_w : decide (0 < (∑ s : Fin (r' + 1), w s * -a s i) + -b i) = decide (0 < -L w i) :=
      decide_eq_decide.mpr (by rw [neg_affine_sum w (fun s ↦ a s i) (b i)])
    have hneg_star : decide (0 < (∑ s : Fin (r' + 1), wStar s * -a s i) + -b i) =
        decide (0 < -L wStar i) :=
      decide_eq_decide.mpr (by rw [neg_affine_sum wStar (fun s ↦ a s i) (b i)])
    have hneg_lt1 : decide (0 < -L wStar i) = decide (L wStar i < 0) :=
      decide_eq_decide.mpr neg_pos
    have hneg_lt2 : decide (-L wStar i < 0) = decide (0 < L wStar i) :=
      decide_eq_decide.mpr neg_lt_zero
    have hneg_lt3 : decide (-a s₀ i < 0) = decide (0 < a s₀ i) :=
      decide_eq_decide.mpr neg_lt_zero
    rw [hneg_w, hneg_star]
    refine (preHit_coord_formula (by rw [hL_star i]; ring) hτ_pos
      (fun h ↦ neg_eq_zero.mpr (hno0 i (neg_eq_zero.mp h)))
      (fun hlt has ↦ neg_nonpos.mpr (hmin_neg i (neg_lt_zero.mp hlt) (neg_pos.mp has)))
      (fun hgt has ↦ neg_nonneg.mpr (hmin_pos i (neg_pos.mp hgt) (neg_lt_zero.mp has)))).trans ?_
    rw [hneg_lt1, hneg_lt2, hneg_lt3]
    cases decide (L wStar i < 0) <;> cases decide (0 < L wStar i) <;> cases decide (0 <
      a s₀ i) <;> rfl

private lemma rayOut_coord_of_no_hit {n r' : ℕ} (a : Fin (r' + 1) → Fin n → ℝ) (b : Fin n → ℝ)
    (w : Fin (r' + 1) → ℝ)
    (hno_nz : ∀ i : Fin n, (∃ k : Fin (r' + 1), a k i ≠ 0) →
      (∑ s : Fin (r' + 1), w s * a s i) + b i ≠ 0)
    (hhit : ∀ i : Fin n,
      ((∑ s : Fin (r' + 1), w s * a s i) + b i < 0 → ¬ 0 < a (Fin.last r') i) ∧
      (0 < (∑ s : Fin (r' + 1), w s * a s i) + b i → ¬ a (Fin.last r') i < 0)) (i : Fin n) :
    (if decide (0 < a (Fin.last r') i) then true
     else if decide (a (Fin.last r') i < 0) then false
     else decide (0 < (∑ s : Fin r', w s.castSucc * a s.castSucc i) + b i)) =
    decide (0 < (∑ s : Fin (r' + 1), w s * a s i) + b i) := by
  rw [Fin.sum_univ_castSucc]
  rcases lt_trichotomy (a (Fin.last r') i) 0 with hneg | hzero | hpos
  · have hnot_pos : ¬ 0 < (∑ s : Fin r', w s.castSucc * a s.castSucc i) +
        w (Fin.last r') * a (Fin.last r') i + b i :=
      fun hp ↦ (hhit i).2 (by simpa [Fin.sum_univ_castSucc, add_assoc] using hp) hneg
    simp [hneg, not_lt_of_gt hneg, hnot_pos]
  · simp [hzero]
  · have hne_sum : (∑ s : Fin r', w s.castSucc * a s.castSucc i) +
        w (Fin.last r') * a (Fin.last r') i + b i ≠ 0 := by
      simpa [Fin.sum_univ_castSucc, add_assoc] using hno_nz i ⟨Fin.last r', ne_of_gt hpos⟩
    have hnot_neg : ¬ (∑ s : Fin r', w s.castSucc * a s.castSucc i) +
        w (Fin.last r') * a (Fin.last r') i + b i < 0 :=
      fun hn ↦ (hhit i).1 (by simpa [Fin.sum_univ_castSucc, add_assoc] using hn) hpos
    simp [hpos, lt_of_le_of_ne (not_lt.mp hnot_neg) (Ne.symm hne_sum)]

private lemma mem_runAux_affineTrichotomyStep (n r' : ℕ)
    {sub : AlgProg (AffineArrangementInput n r') ℝ (List ((Fin n → Bool) × (Fin n → Bool)))}
    (hsub : ∀ (a' : Fin r' → Fin n → ℝ) (b' : Fin n → ℝ) (w' : Fin r' → ℝ) (k : ℕ) (env : ℕ → ℝ),
      (affineSignVec a' b' w', affineSignVec (-a') (-b') w') ∈
        (sub.runAux (Sum.elim (fun p ↦ a' p.1 p.2) b') k env).1)
    (a : Fin (r' + 1) → Fin n → ℝ) (b : Fin n → ℝ) (w : Fin (r' + 1) → ℝ) (k₀ : ℕ) (env₀ : ℕ → ℝ) :
    (affineSignVec a b w, affineSignVec (-a) (-b) w) ∈
      ((affineTrichotomyStep n r' sub).runAux (Sum.elim (fun p ↦ a p.1 p.2) b) k₀ env₀).1 := by
  set x := Sum.elim (fun p : Fin (r' + 1) × Fin n ↦ a p.1 p.2) b
  set s₀ : Fin (r' + 1) := Fin.last r'
  rw [affineTrichotomyStep, AlgProg.runAux_bind, AlgProg.runAux_bind, AlgProg.runAux_bind]
  set r₁ := (evalFinVec n fun i ↦ cmpLt (.const 0) (.input (Sum.inl (s₀, i)))).runAux x k₀ env₀
  set r₂ := (evalFinVec n fun i ↦ cmpLt (.input (Sum.inl (s₀,
    i))) (.const 0)).runAux x r₁.2.1 r₁.2.2
  have hposLast : r₁.1 = fun i ↦ decide (0 < a s₀ i) :=
    evalFinVec_runAux (g := fun i ↦ decide (0 < a s₀ i)) fun i _ _ _ _ ↦ by
      simp only [runAux_cmpLt, AlgOperand.eval_const, AlgOperand.eval_input, x,
        Sum.elim_inl]; congr 1
  have hnegLast : r₂.1 = fun i ↦ decide (a s₀ i < 0) :=
    evalFinVec_runAux (g := fun i ↦ decide (a s₀ i < 0)) fun i _ _ _ _ ↦ by
      simp only [runAux_cmpLt, AlgOperand.eval_const, AlgOperand.eval_input, x,
        Sum.elim_inl]; congr 1
  set r₃ := (substProg (Sum.elim (fun p ↦ .input (Sum.inl (p.1.castSucc, p.2)))
      (fun i ↦ .input (Sum.inr i))) sub).runAux x r₂.2.1 r₂.2.2
  let rayOut := r₃.1.map fun p ↦
    (fun i ↦ if r₁.1 i then true else if r₂.1 i then false else p.1 i,
     fun i ↦ if r₁.1 i then false else if r₂.1 i then true else p.2 i)
  have hinner_mono : ∀ (i₀ : Fin n) (k : Fin (r' + 1)) (acc : List ((Fin n → Bool) × (Fin n →
    Bool)))
      (k' : ℕ) (env' : ℕ → ℝ),
      acc ⊆ ((affineElimStep n r' sub r₁.1 r₂.1 i₀ k acc).runAux x k' env').1 := by
    intro i₀ k acc k' env'; unfold affineElimStep
    simp only [AlgProg.runAux_bind, runAux_cmpLt, AlgOperand.eval_const, AlgOperand.eval_input, x,
      Sum.elim_inl]
    split_ifs
    · simp only [AlgProg.runAux_bind, AlgProg.runAux_ret]; exact List.subset_append_right _ acc
    · simp
  obtain ⟨hray_sub, hex_outer⟩ := forFin_subset_of_step_subset x
    (fun i₀ acc₀ k' env' ↦ (forFin_subset_of_step_subset x (hinner_mono i₀) acc₀ k' env').1)
    rayOut r₃.2.1 r₃.2.2
  have hmem_elim : ∀ (i₀ : Fin n) (k : Fin (r' + 1)) (_hne : a k i₀ ≠ 0)
      {wStar : Fin (r' + 1) → ℝ} (_hzero : (∑ s : Fin (r' + 1), wStar s * a s i₀) + b i₀ = 0),
      ∃ elimPairs : List ((Fin n → Bool) × (Fin n → Bool)),
        (affineSignVec a b wStar, affineSignVec (-a) (-b) wStar) ∈ elimPairs ∧
        elimPairs ++ elimPairs.map (preHitPair r₁.1 r₂.1) ⊆
          ((forFin n (fun i₀' acc₀ ↦ forFin (r' + 1) (affineElimStep n r' sub r₁.1 r₂.1 i₀') acc₀)
            rayOut).runAux x r₃.2.1 r₃.2.2).1 := by
    intro i₀ k hne wStar hzero; obtain ⟨k_o, env_o, acc_o, hsub_o⟩ := hex_outer i₀
    obtain ⟨_, hex_i⟩ := forFin_subset_of_step_subset x (hinner_mono i₀) acc_o k_o env_o
    obtain ⟨k_i, env_i, acc_i, hsub_i⟩ := hex_i k
    obtain ⟨k₂, env₂, heq_elim⟩ :=
      affineElimStep_runAux_active n r' sub r₁.1 r₂.1 a b i₀ k acc_i k_i env_i hne
    let a' : Fin r' → Fin n → ℝ := fun s i ↦
      a (k.succAbove s) i - (a (k.succAbove s) i₀ / a k i₀) * a k i
    let b' : Fin n → ℝ := fun i ↦ b i - (b i₀ / a k i₀) * a k i
    refine ⟨(sub.runAux (Sum.elim (fun p ↦ a' p.1 p.2) b') k₂ env₂).1, ?_, ?_⟩
    · have hmem_s := hsub a' b' (fun s ↦ wStar (k.succAbove s)) k₂ env₂
      suffices hvec_eq : (affineSignVec a' b' (fun s ↦ wStar (k.succAbove s)),
          affineSignVec (-a') (-b') (fun s ↦ wStar (k.succAbove s))) =
          (affineSignVec a b wStar, affineSignVec (-a) (-b) wStar) from hvec_eq ▸ hmem_s
      ext i : 2
      · simp only [affineSignVec_apply, a', b', elim_coord_identity a b i₀ k hne hzero i]
      · simp only [affineSignVec_apply, Pi.neg_apply, decide_eq_decide]
        have ha'_val : ∀ s, -a' s i =
            (-a (k.succAbove s) i) - ((-a (k.succAbove s) i₀) / (-a k i₀)) * (-a k i) := by
          intro s; dsimp [a']; rw [neg_div_neg_eq]; ring
        have hb'_val : -b' i = (-b i) - ((-b i₀) / (-a k i₀)) * (-a k i) := by
          dsimp [b']; rw [neg_div_neg_eq]; ring
        have hzero_neg : (∑ s : Fin (r' + 1), wStar s * -a s i₀) + -b i₀ = 0 := by
          rw [neg_affine_sum wStar (fun s ↦ a s i₀) (b i₀), hzero, neg_zero]
        simp only [ha'_val, hb'_val]
        exact Iff.of_eq (congrArg (0 < ·)
          (elim_coord_identity (-a) (-b) i₀ k (neg_ne_zero.mpr hne) hzero_neg i))
    · refine fun z hz ↦ hsub_o (hsub_i ?_); rw [heq_elim]; exact List.mem_append_left acc_i hz
  by_cases h_on_hyp : ∃ (i₀ : Fin n) (k : Fin (r' + 1)),
      a k i₀ ≠ 0 ∧ (∑ s : Fin (r' + 1), w s * a s i₀) + b i₀ = 0
  · obtain ⟨i₀, k, hne, hzero⟩ := h_on_hyp; obtain ⟨elimPairs, hmem,
    hsub_all⟩ := hmem_elim i₀ k hne hzero
    exact hsub_all (List.mem_append_left (elimPairs.map (preHitPair r₁.1 r₂.1)) hmem)
  · push Not at h_on_hyp
    have hno_nz : ∀ i : Fin n, (∃ k : Fin (r' + 1), a k i ≠ 0) →
        (∑ s : Fin (r' + 1), w s * a s i) + b i ≠ 0 :=
      fun i ⟨k, hne⟩ hzero ↦ h_on_hyp i k hne hzero
    by_cases hhit : ∃ i : Fin n, (((∑ s : Fin (r' + 1), w s * a s i) + b i < 0 ∧ 0 < a s₀ i) ∨
        (0 < (∑ s : Fin (r' + 1), w s * a s i) + b i ∧ a s₀ i < 0))
    · obtain ⟨i₀, τ, ha_ne, _, hzero_star, hpre_eq⟩ := exists_ray_hit_hyperplane a b w hno_nz hhit
      obtain ⟨elimPairs, hmem, hsub_all⟩ := hmem_elim i₀ s₀ ha_ne hzero_star
      rw [hpre_eq, ← hposLast, ← hnegLast]
      exact hsub_all (List.mem_append_right elimPairs (List.mem_map_of_mem hmem))
    · push Not at hhit; refine hray_sub (List.mem_map.mpr ?_)
      let a' : Fin r' → Fin n → ℝ := fun s i ↦ a s.castSucc i
      let w' : Fin r' → ℝ := fun s ↦ w s.castSucc
      refine ⟨(affineSignVec a' b w', affineSignVec (-a') (-b) w'), ?_, ?_⟩
      · have hr3_eq : r₃.1 = (sub.runAux (Sum.elim (fun p ↦ a' p.1 p.2) b) r₂.2.1 r₂.2.2).1 := by
          dsimp only [r₃]; rw [substProg_runAux (fun p ↦ by cases p <;> simp)]
          refine congrArg (fun f ↦ (sub.runAux f r₂.2.1 r₂.2.2).1) ?_; ext z; cases z <;> rfl
        rw [hr3_eq]; exact hsub a' b w' r₂.2.1 r₂.2.2
      · have hhit' : ∀ i : Fin n, ((∑ s : Fin (r' + 1), w s * a s i) + b i < 0 → ¬ 0 < a s₀ i) ∧
            (0 < (∑ s : Fin (r' + 1), w s * a s i) + b i → ¬ a s₀ i < 0) :=
          fun i ↦ ⟨fun h1 h2 ↦ not_lt_of_ge ((hhit i).1 h1) h2,
            fun h1 h2 ↦ not_lt_of_ge ((hhit i).2 h1) h2⟩
        ext i : 2
        · simp only [hposLast, hnegLast, affineSignVec_apply, a', w']
          dsimp only [s₀] at hno_nz hhit'; exact rayOut_coord_of_no_hit a b w hno_nz hhit' i
        · simp only [hposLast, hnegLast, affineSignVec_apply, Pi.neg_apply, a', w',
            Fin.sum_univ_castSucc]
          rcases lt_trichotomy (a s₀ i) 0 with hneg | hzero | hpos
          · have hne_sum : (∑ s : Fin r',
            w s.castSucc * a s.castSucc i) + w s₀ * a s₀ i + b i ≠ 0 := by
              simpa [Fin.sum_univ_castSucc, add_assoc] using hno_nz i ⟨s₀, ne_of_lt hneg⟩
            have hnot_pos : ¬ 0 < (∑ s : Fin r',
              w s.castSucc * a s.castSucc i) + w s₀ * a s₀ i + b i :=
              fun hp ↦ (hhit' i).2 (by simpa [Fin.sum_univ_castSucc, add_assoc] using hp) hneg
            have hpos_neg :
                0 < (∑ s : Fin r', w s.castSucc * -a s.castSucc i) + w s₀ * -a s₀ i + -b i := by
              have hneg_eq := neg_affine_sum w (fun s ↦ a s i) (b i)
              simp only [Fin.sum_univ_castSucc, add_assoc] at hneg_eq hnot_pos hne_sum ⊢
              rw [hneg_eq, neg_pos]
              exact lt_of_le_of_ne (not_lt.mp hnot_pos) hne_sum
            simp only [hneg, not_lt_of_gt hneg, decide_true, decide_false, Bool.false_eq_true,
              ↓reduceIte]
            exact (decide_eq_true hpos_neg).symm
          · simp only [s₀, hzero, lt_irrefl, decide_false, Bool.false_eq_true, ↓reduceIte, mul_zero,
              neg_zero, add_zero]
          · have hnot_neg : ¬ (∑ s : Fin r',
            w s.castSucc * a s.castSucc i) + w s₀ * a s₀ i + b i < 0 :=
              fun hn ↦ (hhit' i).1 (by simpa [Fin.sum_univ_castSucc, add_assoc] using hn) hpos
            have hneg_neg : ¬ 0 < (∑ s : Fin r', w s.castSucc * -a s.castSucc i) +
                w (Fin.last r') * -a (Fin.last r') i + -b i := by
              have hneg_eq := neg_affine_sum w (fun s ↦ a s i) (b i)
              simp only [Fin.sum_univ_castSucc, add_assoc] at hneg_eq ⊢
              rw [hneg_eq]; linarith
            simp only [hpos, decide_true, ↓reduceIte]; exact (decide_eq_false hneg_neg).symm

private lemma length_runAux_affineTrichotomyStep_le (n r' : ℕ)
    {sub : AlgProg (AffineArrangementInput n r') ℝ (List ((Fin n → Bool) × (Fin n →
      Bool)))} {LSub : ℕ}
    (hsub : ∀ (a' : Fin r' → Fin n → ℝ) (b' : Fin n → ℝ) (k : ℕ) (env : ℕ → ℝ),
      (sub.runAux (Sum.elim (fun p ↦ a' p.1 p.2) b') k env).1.length ≤ LSub)
    (a : Fin (r' + 1) → Fin n → ℝ) (b : Fin n → ℝ) (k₀ : ℕ) (env₀ : ℕ → ℝ) :
    ((affineTrichotomyStep n r' sub).runAux (Sum.elim (fun p ↦ a p.1 p.2) b) k₀ env₀).1.length ≤
      LSub + n * ((r' + 1) * (2 * LSub)) := by
  set x := Sum.elim (fun p : Fin (r' + 1) × Fin n ↦ a p.1 p.2) b
  rw [affineTrichotomyStep, AlgProg.runAux_bind, AlgProg.runAux_bind, AlgProg.runAux_bind]
  set r₁ := (evalFinVec n fun i ↦ cmpLt (.const 0) (.input (Sum.inl (Fin.last r',
    i)))).runAux x k₀ env₀
  set r₂ := (evalFinVec n fun i ↦ cmpLt (.input (Sum.inl (Fin.last r',
    i))) (.const 0)).runAux x r₁.2.1 r₁.2.2
  set r₃ := (substProg (Sum.elim (fun p ↦ .input (Sum.inl (p.1.castSucc, p.2)))
      (fun i ↦ .input (Sum.inr i))) sub).runAux x r₂.2.1 r₂.2.2
  have hr3_len : r₃.1.length ≤ LSub := by
    dsimp only [r₃]; rw [substProg_runAux (fun p ↦ by cases p <;> simp)]
    have heq_sub : ((sub.runAux (fun p : AffineArrangementInput n r' ↦
          (Sum.elim (fun q ↦ (AlgOperand.input (Sum.inl (q.1.castSucc, q.2)) :
                AlgOperand (AffineArrangementInput n (r' + 1)) ℝ))
            (fun i ↦ AlgOperand.input (Sum.inr i)) p).eval x r₂.2.2) r₂.2.1 r₂.2.2).1) =
        (sub.runAux (Sum.elim (fun q : Fin r' × Fin n ↦
          a q.1.castSucc q.2) b) r₂.2.1 r₂.2.2).1 := by
      refine congrArg (fun f ↦ (sub.runAux f r₂.2.1 r₂.2.2).1) ?_; ext z; cases z <;> rfl
    rw [heq_sub]; exact hsub (fun s i ↦ a s.castSucc i) b r₂.2.1 r₂.2.2
  have hinner_len : ∀ (i₀ : Fin n) (k : Fin (r' + 1)) (acc : List ((Fin n → Bool) × (Fin n → Bool)))
      (k' : ℕ) (env' : ℕ → ℝ),
      ((affineElimStep n r' sub r₁.1 r₂.1 i₀ k acc).runAux x k' env').1.length ≤
        acc.length + 2 * LSub := by
    intro i₀ k acc k' env'; by_cases hne : a k i₀ = 0
    · unfold affineElimStep
      simp [AlgProg.runAux_bind, runAux_cmpLt, AlgOperand.eval_const, AlgOperand.eval_input, x, hne]
    · obtain ⟨k₂, env₂, heq_elim⟩ :=
        affineElimStep_runAux_active n r' sub r₁.1 r₂.1 a b i₀ k acc k' env' hne
      rw [heq_elim]; simp only [List.length_append, List.length_map]
      have hlen_s := hsub (fun s i ↦ a (k.succAbove s) i - (a (k.succAbove s) i₀ / a k i₀) * a k i)
        (fun i ↦ b i - (b i₀ / a k i₀) * a k i) k₂ env₂; omega
  have htot := forFin_length_le_of_step_le x (fun i₀ ↦
    forFin_length_le_of_step_le x (hinner_len i₀))
    (r₃.1.map fun p ↦ (fun i ↦ if r₁.1 i then true else if r₂.1 i then false else p.1 i,
      fun i ↦ if r₁.1 i then false else if r₂.1 i then true else p.2 i)) r₃.2.1 r₃.2.2
  simp only [List.length_map] at htot
  change ((forFin n (fun i₀ ↦ forFin (r' + 1) (affineElimStep n r' sub r₁.1 r₂.1 i₀))
    (r₃.1.map _)).runAux x r₃.2.1 r₃.2.2).1.length ≤ _; omega

private lemma hasDepthLe_affineTrichotomyStep (n r' : ℕ)
    {sub : AlgProg (AffineArrangementInput n r') ℝ (List ((Fin n → Bool) × (Fin n → Bool)))}
    {dSub : ℕ} (hsub : sub.HasDepthLe dSub) :
    (affineTrichotomyStep n r' sub).HasDepthLe
      (2 * n + dSub + n * ((r' + 1) * (2 + 3 * (r' + 1) * n + dSub))) := by
  unfold affineTrichotomyStep
  have h1 : (evalFinVec n fun i ↦ cmpLt (.const (0 : ℝ))
      (.input (Sum.inl (Fin.last r', i) : AffineArrangementInput n (r' + 1)))).HasDepthLe n := by
    simpa using hasDepthLe_evalFinVec (n := n) fun i ↦ hasDepthLe_cmpLt (.const (0 : ℝ))
      (.input (Sum.inl (Fin.last r', i) : AffineArrangementInput n (r' + 1)))
  have h2 : (evalFinVec n fun i ↦ cmpLt (.input (Sum.inl (Fin.last r',
    i) : AffineArrangementInput n (r' + 1)))
      (.const (0 : ℝ))).HasDepthLe n := by
    simpa using hasDepthLe_evalFinVec (n := n) fun i ↦ hasDepthLe_cmpLt
      (.input (Sum.inl (Fin.last r', i) : AffineArrangementInput n (r' + 1))) (.const (0 : ℝ))
  have hstep : ∀ (posLast negLast : Fin n → Bool) (i₀ : Fin n) (k : Fin (r' + 1))
      (acc : List ((Fin n → Bool) × (Fin n → Bool))),
      (affineElimStep n r' sub posLast negLast i₀ k acc).HasDepthLe (2 + 3 * (r' + 1) * n +
        dSub) := by
    intro posLast negLast i₀ k acc; unfold affineElimStep
    rw [show 2 + 3 * (r' + 1) * n + dSub = 1 + (1 + (r' * (n * 3) + (n * 3 + (dSub + 0)))) by ring]
    refine (hasDepthLe_cmpLt _ _).bind fun posK ↦ (hasDepthLe_cmpLt _ _).bind fun negK ↦ ?_
    cases (posK || negK)
    · exact (AlgProg.hasDepthLe_ret _ _).mpr trivial
    · refine (hasDepthLe_evalFinVec fun s ↦ hasDepthLe_evalFinVec fun i ↦
        (hasDepthLe_divOp _ _).bind fun _ ↦ (hasDepthLe_mulOp _ _).bind fun _ ↦
          hasDepthLe_subOp _ _).bind fun _ ↦ ?_
      refine (hasDepthLe_evalFinVec fun i ↦
        (hasDepthLe_divOp _ _).bind fun _ ↦ (hasDepthLe_mulOp _ _).bind fun _ ↦
          hasDepthLe_subOp _ _).bind fun _ ↦ ?_
      exact (hasDepthLe_substProg _ hsub).bind fun _ ↦ (AlgProg.hasDepthLe_ret _ 0).mpr trivial
  rw [show 2 * n + dSub + n * ((r' + 1) * (2 + 3 * (r' + 1) * n + dSub)) =
    n + (n + (dSub + n * ((r' + 1) * (2 + 3 * (r' + 1) * n + dSub)))) by omega]
  exact h1.bind fun posLast ↦ h2.bind fun negLast ↦ (hasDepthLe_substProg _ hsub).bind fun _ ↦
    hasDepthLe_forFin _ fun i₀ acc₀ ↦ hasDepthLe_forFin acc₀ fun k acc ↦
      hstep posLast negLast i₀ k acc

private lemma pow_succ_le_pow_succ_succ (n k : ℕ) : n ^ (k + 1) ≤ n ^ (k + 2) := by
  cases n with | zero => simp | succ m =>
    have : (m + 1) ^ (k + 1) * 1 ≤ (m + 1) ^ (k + 1) * (m + 1) := Nat.mul_le_mul_left _ (by omega)
    simp [pow_succ]

private lemma self_le_pow_mul_clog_add_one (n e : ℕ) (he : e ≠ 0) :
    n ≤ n ^ e * Nat.clog 2 (n + 2) + 1 := by
  cases n with | zero => simp | succ m =>
    have hp := Nat.le_self_pow he (m + 1)
    have hm := Nat.mul_le_mul_left ((m + 1) ^ e) (clog_two_add_two_pos (m + 1)); omega

private lemma mem_runAux_affineTrichotomyProg (n r : ℕ) (a : Fin r → Fin n → ℝ) (b : Fin n → ℝ)
    (w : Fin r → ℝ) (k : ℕ) (env : ℕ → ℝ) :
    (affineSignVec a b w, affineSignVec (-a) (-b) w) ∈
      ((affineTrichotomyProg n r).runAux (Sum.elim (fun p ↦ a p.1 p.2) b) k env).1 := by
  induction r generalizing b k env with
  | zero =>
    rw [affineTrichotomyProg, affineTrichotomyZero, AlgProg.runAux_bind, AlgProg.runAux_bind,
      AlgProg.runAux_ret, List.mem_singleton]
    have hvp : ((evalFinVec n fun i ↦ cmpLt (.const 0) (.input (Sum.inr i))).runAux
        (Sum.elim (fun p : Fin 0 × Fin n ↦ a p.1 p.2) b) k env).1 = fun i ↦ decide (0 < b i) :=
      evalFinVec_runAux (g := fun i ↦ decide (0 < b i)) fun i _ _ _ _ ↦ by
        simp only [runAux_cmpLt, AlgOperand.eval_const, AlgOperand.eval_input,
          Sum.elim_inr]; congr 1
    rw [hvp]
    have hvn : ((evalFinVec n fun i ↦ cmpLt (.input (Sum.inr i)) (.const 0)).runAux
        (Sum.elim (fun p : Fin 0 × Fin n ↦ a p.1 p.2) b)
        ((evalFinVec n fun i ↦ cmpLt (.const 0) (.input (Sum.inr i))).runAux
          (Sum.elim (fun p : Fin 0 × Fin n ↦ a p.1 p.2) b) k env).2.1
        ((evalFinVec n fun i ↦ cmpLt (.const 0) (.input (Sum.inr i))).runAux
          (Sum.elim (fun p : Fin 0 × Fin n ↦ a p.1 p.2) b) k env).2.2).1 =
        fun i ↦ decide (b i < 0) :=
      evalFinVec_runAux (g := fun i ↦ decide (b i < 0)) fun i _ _ _ _ ↦ by
        simp only [runAux_cmpLt, AlgOperand.eval_const, AlgOperand.eval_input,
          Sum.elim_inr]; congr 1
    rw [hvn]; ext i : 2 <;> simp
  | succ r' ih =>
    cases r' with
    | zero => exact mem_runAux_affineTrichotomyOneDim n a b w k env
    | succ r'' =>
      rw [affineTrichotomyProg]; exact mem_runAux_affineTrichotomyStep n (r'' + 1)
        (fun a' b' w' k' env' ↦ ih a' b' w' k' env') a b w k env

private lemma hasSafeExecFrom_affineTrichotomyProg (n r : ℕ) (a : Fin r → Fin n → ℝ) (b : Fin n → ℝ)
    (k : ℕ) (env : ℕ → ℝ) :
    (affineTrichotomyProg n r).HasSafeExecFrom k (Sum.elim (fun p ↦ a p.1 p.2) b) env := by
  induction r generalizing b k env with
  | zero =>
    rw [affineTrichotomyProg, affineTrichotomyZero, AlgProg.hasSafeExecFrom_bind]
    refine ⟨hasSafeExecFrom_evalFinVec _ _ _ (fun _ _ _ _ _ ↦ hasSafeExecFrom_cmpLt _ _ _ _ _), ?_⟩
    rw [AlgProg.hasSafeExecFrom_bind]
    exact ⟨hasSafeExecFrom_evalFinVec _ _ _ (fun _ _ _ _ _ ↦ hasSafeExecFrom_cmpLt _ _ _ _ _),
      (AlgProg.hasSafeExecFrom_ret _ _ _ _).mpr trivial⟩
  | succ r' ih =>
    cases r' with
    | zero => exact hasSafeExecFrom_affineTrichotomyOneDim n a b k env
    | succ r'' =>
      rw [affineTrichotomyProg]; exact hasSafeExecFrom_affineTrichotomyStep n (r'' + 1)
        (fun a' b' k' env' ↦ ih a' b' k' env') a b k env

private lemma length_runAux_affineTrichotomyProg_le (n r : ℕ) (a : Fin r → Fin n → ℝ)
    (b : Fin n → ℝ) (k : ℕ) (env : ℕ → ℝ) :
    ((affineTrichotomyProg n r).runAux (Sum.elim (fun p ↦ a p.1 p.2) b) k env).1.length ≤
      (affineSignLenConst r).1 * n ^ r + (affineSignLenConst r).2 := by
  induction r generalizing b k env with
  | zero =>
    rw [affineTrichotomyProg, affineTrichotomyZero, AlgProg.runAux_bind, AlgProg.runAux_bind,
      AlgProg.runAux_ret]; simp [affineSignLenConst]
  | succ r' ih =>
    cases r' with
    | zero =>
      simpa [affineTrichotomyProg, affineSignLenConst] using
        length_runAux_affineTrichotomyOneDim_le n a b k env
    | succ r'' =>
      rw [affineTrichotomyProg]
      have hstep := length_runAux_affineTrichotomyStep_le n (r'' + 1)
        (fun a' b' k' env' ↦ ih a' b' k' env') a b k env
      set C := (affineSignLenConst (r'' + 1)).1; set D := (affineSignLenConst (r'' + 1)).2
      have hpow : n ^ (r'' + 1) ≤ n ^ (r'' + 2) + 1 :=
        (pow_succ_le_pow_succ_succ n r'').trans (Nat.le_add_right _ 1)
      have hn : n ≤ n ^ (r'' + 2) + 1 := by
        cases n with | zero => simp | succ m =>
          exact (Nat.le_self_pow (by omega : r'' + 2 ≠ 0) (m + 1)).trans (Nat.le_add_right _ 1)
      have hdeg : n * ((r'' + 2) * (2 * (C * n ^ (r'' + 1) + D))) =
          2 * (r'' + 2) * C * n ^ (r'' + 2) + 2 * (r'' + 2) * D * n := by simp only [pow_succ]; ring
      have hc_lin : C * n ^ (r'' + 1) ≤ C * n ^ (r'' + 2) + C := by nlinarith
      have hd_lin : 2 * (r'' + 2) * D * n ≤
          2 * (r'' + 2) * D * n ^ (r'' + 2) + 2 * (r'' + 2) * D := by
        have hmul := Nat.mul_le_mul_left (2 * (r'' + 2) * D) hn
        linarith
      simp only [affineSignLenConst]; linarith

private lemma hasDepthLe_affineTrichotomyProg (n r : ℕ) :
    (affineTrichotomyProg n r).HasDepthLe
      ((affineSignDepthConst r).1 * n ^ r * Nat.clog 2 (n + 2) +
        if r = 0 then 2 * n else (affineSignDepthConst r).2) := by
  induction r with
  | zero =>
    rw [affineTrichotomyProg, affineTrichotomyZero]
    simp only [affineSignDepthConst, zero_mul, ↓reduceIte, zero_add]
    refine ((hasDepthLe_evalFinVec (n := n) fun i ↦ hasDepthLe_cmpLt (.const (0 : ℝ))
      (.input (Sum.inr i : AffineArrangementInput n 0))).bind fun _ ↦
      (hasDepthLe_evalFinVec (n := n) fun i ↦ hasDepthLe_cmpLt
        (.input (Sum.inr i : AffineArrangementInput n 0)) (.const (0 : ℝ))).bind fun _ ↦
      (AlgProg.hasDepthLe_ret _ 0).mpr trivial).mono (by omega)
  | succ r' ih =>
    cases r' with
    | zero =>
      simpa [affineTrichotomyProg, affineSignDepthConst] using hasDepthLe_affineTrichotomyOneDim n
    | succ r'' =>
      rw [affineTrichotomyProg]; have hstep := hasDepthLe_affineTrichotomyStep n (r'' + 1) ih
      simp only [Nat.succ_ne_zero, ↓reduceIte] at hstep ⊢
      set K := (affineSignDepthConst (r'' + 1)).1; set L := (affineSignDepthConst (r'' + 1)).2
      set M := n ^ (r'' + 2) * Nat.clog 2 (n + 2)
      have hn_le_M : n ≤ M + 1 := self_le_pow_mul_clog_add_one n (r'' + 2) (by omega)
      have hn2_le_M : n ^ 2 ≤ M + 1 := by
        cases n with | zero => simp | succ m =>
          have hp : (m + 1) ^ 2 ≤ (m + 1) ^ (r'' + 2) := Nat.pow_le_pow_right (by omega) (by omega)
          have hm := Nat.mul_le_mul_left ((m + 1) ^ (r'' + 2)) (clog_two_add_two_pos (m + 1))
          dsimp only [M]; omega
      have hsub_le_M : n ^ (r'' + 1) * Nat.clog 2 (n + 2) ≤ M :=
        Nat.mul_le_mul_right _ (pow_succ_le_pow_succ_succ n r'')
      have hcross_le_M : n * (n ^ (r'' + 1) * Nat.clog 2 (n + 2)) = M := by
        dsimp only [M]; rw [show n ^ (r'' + 2) = n ^ (r'' + 1) * n from pow_succ n (r'' + 1)]; ring
      simp only [affineSignDepthConst]; refine hstep.mono ?_
      have hexpand : 2 * n + (K * n ^ (r'' + 1) * Nat.clog 2 (n + 2) + L) +
            n * ((r'' + 2) * (2 + 3 * (r'' + 2) * n + (K * n ^ (r'' + 1) * Nat.clog 2 (n + 2) +
              L))) =
          2 * n + K * (n ^ (r'' + 1) * Nat.clog 2 (n + 2)) + L + 2 * (r'' + 2) * n +
            3 * (r'' + 2) ^ 2 * n ^ 2 + (r'' + 2) * K * (n * (n ^ (r'' + 1) * Nat.clog 2 (n + 2))) +
            (r'' + 2) * L * n := by ring
      rw [hexpand, hcross_le_M]
      have h2 : K * (n ^ (r'' + 1) * Nat.clog 2 (n + 2)) ≤ K * M := Nat.mul_le_mul_left K hsub_le_M
      have h3 : 2 * (r'' + 2) * n ≤ 2 * (r'' + 2) * M + 2 * (r'' + 2) := by nlinarith
      have h4 : 3 * (r'' + 2) ^ 2 * n ^ 2 ≤ 3 * (r'' + 2) ^ 2 * M + 3 * (r'' + 2) ^ 2 :=
        by nlinarith
      have h5 : (r'' + 2) * L * n ≤ (r'' + 2) * L * M + (r'' + 2) * L := by nlinarith
      have hrhs : (2 + K + 2 * (r'' + 2) + 3 * (r'' + 2) ^ 2 + (r'' + 2) * K + (r'' + 2) * L) *
            n ^ (r'' + 2) * Nat.clog 2 (n + 2) +
            (2 + L + 2 * (r'' + 2) + 3 * (r'' + 2) ^ 2 + (r'' + 2) * L) =
          (2 * M + 2) + K * M + L + (2 * (r'' + 2) * M + 2 * (r'' + 2)) +
            (3 * (r'' + 2) ^ 2 * M + 3 * (r'' + 2) ^ 2) + (r'' + 2) * K * M +
            ((r'' + 2) * L * M + (r'' + 2) * L) := by dsimp only [M]; ring
      rw [hrhs]; linarith

private lemma mem_runAux_affineSignProg (n r : ℕ) (a : Fin r → Fin n → ℝ) (b : Fin n → ℝ)
    (w : Fin r → ℝ) (k : ℕ) (env : ℕ → ℝ) :
    affineSignVec a b w ∈ ((affineSignProg n r).runAux (Sum.elim (fun p ↦
      a p.1 p.2) b) k env).1 := by
  cases r with
  | zero =>
    rw [affineSignProg, AlgProg.runAux_bind, AlgProg.runAux_ret, List.mem_singleton]
    have hv : ((evalFinVec n fun i ↦ cmpLt (.const 0) (.input (Sum.inr i))).runAux
        (Sum.elim (fun p : Fin 0 × Fin n ↦ a p.1 p.2) b) k env).1 = fun i ↦ decide (0 < b i) :=
      evalFinVec_runAux (g := fun i ↦ decide (0 < b i)) fun i _ _ _ _ ↦ by
        simp only [runAux_cmpLt, AlgOperand.eval_const, AlgOperand.eval_input,
          Sum.elim_inr]; congr 1
    rw [hv, affineSignVec_zero_dim]
  | succ r' =>
    rw [affineSignProg, AlgProg.runAux_bind, AlgProg.runAux_ret]
    exact List.mem_map.mpr ⟨(affineSignVec a b w, affineSignVec (-a) (-b) w),
      mem_runAux_affineTrichotomyProg n (r' + 1) a b w k env, rfl⟩

private lemma hasSafeExecFrom_affineSignProg (n r : ℕ) (a : Fin r → Fin n → ℝ) (b : Fin n → ℝ)
    (k : ℕ) (env : ℕ → ℝ) :
    (affineSignProg n r).HasSafeExecFrom k (Sum.elim (fun p ↦ a p.1 p.2) b) env := by
  cases r with
  | zero =>
    rw [affineSignProg, AlgProg.hasSafeExecFrom_bind]
    exact ⟨hasSafeExecFrom_evalFinVec _ _ _ (fun _ _ _ _ _ ↦ hasSafeExecFrom_cmpLt _ _ _ _ _),
      (AlgProg.hasSafeExecFrom_ret _ _ _ _).mpr trivial⟩
  | succ r' =>
    rw [affineSignProg, AlgProg.hasSafeExecFrom_bind]
    exact ⟨hasSafeExecFrom_affineTrichotomyProg n (r' + 1) a b k env,
      (AlgProg.hasSafeExecFrom_ret _ _ _ _).mpr trivial⟩

private lemma length_runAux_affineSignProg_le (n r : ℕ) (a : Fin r → Fin n → ℝ) (b : Fin n → ℝ)
    (k : ℕ) (env : ℕ → ℝ) :
    ((affineSignProg n r).runAux (Sum.elim (fun p ↦ a p.1 p.2) b) k env).1.length ≤
      (affineSignLenConst r).1 * n ^ r + (affineSignLenConst r).2 := by
  cases r with
  | zero => rw [affineSignProg, AlgProg.runAux_bind, AlgProg.runAux_ret]; simp [affineSignLenConst]
  | succ r' =>
    rw [affineSignProg, AlgProg.runAux_bind, AlgProg.runAux_ret, List.length_map]
    exact length_runAux_affineTrichotomyProg_le n (r' + 1) a b k env

/-- Completeness of `affineSignProg n r`: for every matrix `a : Fin r → Fin n → ℝ`, offset vector
`b : Fin n → ℝ`, and point `w : Fin r → ℝ`, the Boolean sign vector `affineSignVec a b w` belongs
to the list evaluated by `affineSignProg n r`. -/
theorem mem_eval_affineSignProg (n r : ℕ) (a : Fin r → Fin n → ℝ) (b : Fin n → ℝ) (w : Fin r → ℝ) :
    affineSignVec a b w ∈ (affineSignProg n r).eval (Sum.elim (fun p ↦ a p.1 p.2) b) := by
  rw [AlgProg.eval_apply]; exact mem_runAux_affineSignProg n r a b w 0 (fun _ ↦ 0)

/-- Unconditional division safety of `affineSignProg n r` on all real affine hyperplane
arrangements. -/
theorem hasSafeExec_affineSignProg (n r : ℕ) (a : Fin r → Fin n → ℝ) (b : Fin n → ℝ) :
    (affineSignProg n r).HasSafeExec (Sum.elim (fun p ↦ a p.1 p.2) b) :=
  AlgProg.hasSafeExec_iff.mpr (hasSafeExecFrom_affineSignProg n r a b 0 (fun _ ↦ 0))

/-- Polynomial `O(n^r)` output cardinality bound for `affineSignProg n r`. -/
theorem length_eval_affineSignProg_le (n r : ℕ) (a : Fin r → Fin n → ℝ) (b : Fin n → ℝ) :
    ((affineSignProg n r).eval (Sum.elim (fun p ↦ a p.1 p.2) b)).length ≤
      (affineSignLenConst r).1 * n ^ r + (affineSignLenConst r).2 := by
  rw [AlgProg.eval_apply]; exact length_runAux_affineSignProg_le n r a b 0 (fun _ ↦ 0)

/-- Polynomial-logarithmic `O(n^r log n)` worst-case tree depth bound for `affineSignProg n r`
(`n` when `r = 0`). -/
theorem hasDepthLe_affineSignProg (n r : ℕ) :
    (affineSignProg n r).HasDepthLe
      ((affineSignDepthConst r).1 * n ^ r * Nat.clog 2 (n + 2) +
        if r = 0 then n else (affineSignDepthConst r).2) := by
  cases r with
  | zero =>
    rw [affineSignProg]; simp only [affineSignDepthConst, zero_mul, ↓reduceIte, zero_add]
    refine ((hasDepthLe_evalFinVec (n := n) fun i ↦ hasDepthLe_cmpLt (.const (0 : ℝ))
      (.input (Sum.inr i : AffineArrangementInput n 0))).bind fun _ ↦
      (AlgProg.hasDepthLe_ret _ 0).mpr trivial).mono (by omega)
  | succ r' =>
    rw [affineSignProg]; have hd := hasDepthLe_affineTrichotomyProg n (r' + 1)
    simp only [Nat.succ_ne_zero, ↓reduceIte] at hd ⊢
    refine (hd.bind fun _ ↦ (AlgProg.hasDepthLe_ret _ 0).mpr trivial).mono (by omega)

/-- Specialized `r = 0` depth bound `n` for `affineSignProg n 0`. -/
lemma hasDepthLe_affineSignProg_zero (n : ℕ) : (affineSignProg n 0).HasDepthLe n := by
  simpa [affineSignDepthConst] using hasDepthLe_affineSignProg n 0

/-- Specialized `r = 1` depth bound `12 * n * Nat.clog 2 (n + 2) + 6` for `affineSignProg n 1`. -/
lemma hasDepthLe_affineSignProg_one (n : ℕ) :
    (affineSignProg n 1).HasDepthLe (12 * n * Nat.clog 2 (n + 2) + 6) := by
  simpa [affineSignDepthConst] using hasDepthLe_affineSignProg n 1

/-- Specialized `r = 1` output cardinality bound `≤ 2 * n + 1` for `affineSignProg n 1`. -/
lemma length_eval_affineSignProg_one_le (n : ℕ) (a : Fin 1 → Fin n → ℝ) (b : Fin n → ℝ) :
    ((affineSignProg n 1).eval (Sum.elim (fun p ↦ a p.1 p.2) b)).length ≤ 2 * n + 1 := by
  simpa [affineSignLenConst] using length_eval_affineSignProg_le n 1 a b
end RecursiveArrangement
section HomogeneousArrangement
/-- Recursive algebraic computation tree program enumerating all realizable Boolean sign vectors
`homogSignVec u w` of a central homogeneous hyperplane arrangement in `ℝ^r`, exploiting projective
scaling `w_{r-1} ∈ {-1, 0, 1}` to achieve `O(n^{r-1})` complexity for `r ≥ 2`. -/
def homogSignProg (n : ℕ) : (r : ℕ) → AlgProg (Fin r × Fin n) ℝ (List (Fin n → Bool))
  | 0 => .ret [fun _ ↦ false]
  | 1 =>
      (evalFinVec n fun i ↦ cmpLt (.const 0) (.input (0, i))).bind fun vPos ↦
        (evalFinVec n fun i ↦ cmpLt (.input (0, i)) (.const 0)).bind fun vNeg ↦
          .ret [fun _ ↦ false, vPos, vNeg]
  | r' + 2 =>
      let s₀ := Fin.last (r' + 1)
      (evalFinVec n fun i ↦ subOp (.const 0) (.input (s₀, i))).bind fun negLastOps ↦
        (substProg (fun p : Fin (r' + 1) × Fin n ↦ .input (p.1.castSucc, p.2))
            (homogSignProg n (r' + 1))).bind fun listZero ↦
          (substProg (Sum.elim (fun p : Fin (r' + 1) × Fin n ↦ .input (p.1.castSucc, p.2))
              (fun i : Fin n ↦ .input (s₀, i)))
            (affineSignProg n (r' + 1))).bind fun listPos ↦
            (substProg (Sum.elim (fun p : Fin (r' + 1) × Fin n ↦ .input (p.1.castSucc, p.2))
                negLastOps)
              (affineSignProg n (r' + 1))).bind fun listNeg ↦
              .ret (listZero ++ listPos ++ listNeg)

/-- Recursive polynomial length constants `(M_r, N_r)` for `homogSignProg n r` (`r ≥ 2`). -/
def homogSignLenConst : ℕ → ℕ × ℕ
  | 0 => (0, 1) | 1 => (0, 3)
  | r' + 2 => let mn := homogSignLenConst (r' + 1); let cd := affineSignLenConst (r' + 1)
      (mn.1 + 2 * cd.1, mn.1 + mn.2 + 2 * cd.2)

/-- Explicit output cardinality bound for `homogSignProg n r`: `1` for `r = 0`, `3` for `r = 1`,
and `M_r * n ^ (r - 1) + N_r` for `r ≥ 2`. -/
def homogSignLenBound (n : ℕ) : ℕ → ℕ
  | 0 => 1 | 1 => 3
  | r' + 2 => (homogSignLenConst (r' + 2)).1 * n ^ (r' + 1) + (homogSignLenConst (r' + 2)).2

/-- Evaluation of `homogSignLenBound n 0`. -/
@[simp] lemma homogSignLenBound_zero (n : ℕ) : homogSignLenBound n 0 = 1 := rfl

/-- Evaluation of `homogSignLenBound n 1`. -/
@[simp] lemma homogSignLenBound_one (n : ℕ) : homogSignLenBound n 1 = 3 := rfl

/-- Evaluation of `homogSignLenBound n (r + 2)`. -/
@[simp] lemma homogSignLenBound_add_two (n r : ℕ) :
    homogSignLenBound n (r + 2) =
      (homogSignLenConst (r + 2)).1 * n ^ (r + 1) + (homogSignLenConst (r + 2)).2 := rfl

/-- Recursive polynomial-logarithmic depth constants `(P_r, Q_r)` for `homogSignProg n r`
(`r ≥ 2`). -/
def homogSignDepthConst : ℕ → ℕ × ℕ
  | 0 => (0, 0) | 1 => (0, 0)
  | 2 => (3 + 2 * (affineSignDepthConst 1).1, 3 + 2 * (affineSignDepthConst 1).2)
  | r'' + 3 => let pq := homogSignDepthConst (r'' + 2); let kl := affineSignDepthConst (r'' + 2)
      (1 + pq.1 + 2 * kl.1, 1 + pq.2 + 2 * kl.2)

/-- Explicit worst-case tree depth bound for `homogSignProg n r`: `0` for `r = 0`, `2 * n` for
`r = 1`, and `P_r * n ^ (r - 1) * Nat.clog 2 (n + 2) + Q_r` for `r ≥ 2`. -/
def homogSignDepthBound (n : ℕ) : ℕ → ℕ
  | 0 => 0 | 1 => 2 * n
  | r' + 2 =>
      (homogSignDepthConst (r' + 2)).1 * n ^ (r' + 1) * Nat.clog 2 (n + 2) +
        (homogSignDepthConst (r' + 2)).2

/-- Evaluation of `homogSignDepthBound n 0`. -/
@[simp] lemma homogSignDepthBound_zero (n : ℕ) : homogSignDepthBound n 0 = 0 := rfl

/-- Evaluation of `homogSignDepthBound n 1`. -/
@[simp] lemma homogSignDepthBound_one (n : ℕ) : homogSignDepthBound n 1 = 2 * n := rfl

/-- Evaluation of `homogSignDepthBound n (r + 2)`. -/
@[simp] lemma homogSignDepthBound_add_two (n r : ℕ) :
    homogSignDepthBound n (r + 2) =
      (homogSignDepthConst (r + 2)).1 * n ^ (r + 1) * Nat.clog 2 (n + 2) +
        (homogSignDepthConst (r + 2)).2 := rfl

private lemma homog_neg_sub_valid_and_eval (n r'' : ℕ) (u : Fin (r'' + 2) → Fin n → ℝ)
    (k : ℕ) (env : ℕ → ℝ) :
    let x := fun p : Fin (r'' + 2) × Fin n ↦ u p.1 p.2
    let s₀ := Fin.last (r'' + 1)
    let r_neg := (evalFinVec n fun i ↦ subOp (.const 0) (.input (s₀, i))).runAux x k env
    let r_zero := (substProg (fun p : Fin (r'' + 1) × Fin n ↦ .input (p.1.castSucc, p.2))
      (homogSignProg n (r'' + 1))).runAux x r_neg.2.1 r_neg.2.2
    let r_pos := (substProg (Sum.elim (fun p : Fin (r'' + 1) × Fin n ↦ .input (p.1.castSucc, p.2))
        (fun i : Fin n ↦ .input (s₀, i)))
      (affineSignProg n (r'' + 1))).runAux x r_zero.2.1 r_zero.2.2
    (∀ p : AffineArrangementInput n (r'' + 1),
      (Sum.elim (fun q : Fin (r'' + 1) × Fin n ↦ .input (q.1.castSucc, q.2)) r_neg.1 p).ValidBelow
        r_pos.2.1) ∧
    ((fun p : AffineArrangementInput n (r'' + 1) ↦
      (Sum.elim (fun q : Fin (r'' + 1) × Fin n ↦
          (AlgOperand.input (q.1.castSucc, q.2) : AlgOperand (Fin (r'' + 2) × Fin n) ℝ))
        r_neg.1 p).eval x r_pos.2.2) =
      arrEnv (fun q i ↦ u q.castSucc i) (fun i ↦ -u s₀ i)) := by
  intro x s₀ r_neg r_zero r_pos
  have hneg_v := evalFinVec_runAux_spec (x := x) (k := k) (env := env)
    (f := fun i ↦ subOp (.const (0 : ℝ)) (.input ((s₀, i) : Fin (r'' + 2) × Fin n)))
    (P := fun k' env' i (op : AlgOperand (Fin (r'' + 2) × Fin n) ℝ) ↦
      op.ValidBelow k' ∧ op.eval x env' = -u s₀ i)
    (fun hk' henv' hp ↦ ⟨hp.1.mono hk', (AlgOperand.eval_congr_env hp.1 henv').trans hp.2⟩)
    (fun i k' env' _ _ ↦ by simp [x, runAux_subOp, AlgOperand.eval_const, AlgOperand.eval_input])
  refine ⟨fun p ↦ by
    dsimp only [r_zero, r_pos]; rcases p with ⟨s, i⟩ | i
    · simp
    · exact (hneg_v i).1.mono
        ((AlgProg.le_runAux_reg _ x r_neg.2.1 r_neg.2.2).trans (AlgProg.le_runAux_reg _ x _ _)), ?_⟩
  ext p; rcases p with ⟨s, i⟩ | i
  · rfl
  · simp only [Sum.elim_inr, arrEnv]
    exact (AlgOperand.eval_congr_env (hneg_v i).1 fun j hj ↦ by
      dsimp only [r_zero, r_pos]
      rw [AlgProg.runAux_env_eq_of_lt _ x _ _
        (lt_of_lt_of_le hj (AlgProg.le_runAux_reg _ x r_neg.2.1 r_neg.2.2)),
        AlgProg.runAux_env_eq_of_lt _ x r_neg.2.1 r_neg.2.2 hj]).trans (hneg_v i).2

private lemma homog_step_runAux_lists (n r'' : ℕ) (u : Fin (r'' + 2) → Fin n → ℝ)
    (k : ℕ) (env : ℕ → ℝ) :
    let x := fun p : Fin (r'' + 2) × Fin n ↦ u p.1 p.2
    let s₀ := Fin.last (r'' + 1)
    ∃ (k₁ k₂ k₃ : ℕ) (env₁ env₂ env₃ : ℕ → ℝ),
      ((homogSignProg n (r'' + 2)).runAux x k env).1 =
        ((homogSignProg n (r'' + 1)).runAux (fun p ↦ u p.1.castSucc p.2) k₁ env₁).1 ++
        ((affineSignProg n (r'' + 1)).runAux
          (arrEnv (fun q i ↦ u q.castSucc i) (fun i ↦ u s₀ i)) k₂ env₂).1 ++
        ((affineSignProg n (r'' + 1)).runAux
          (arrEnv (fun q i ↦ u q.castSucc i) (fun i ↦ -u s₀ i)) k₃ env₃).1 := by
  intro x s₀; rw [homogSignProg, AlgProg.runAux_bind]
  set r_neg := (evalFinVec n fun i ↦ subOp (.const 0) (.input (s₀, i))).runAux x k env
  rw [AlgProg.runAux_bind]
  set r_zero := (substProg (fun p : Fin (r'' + 1) × Fin n ↦ .input (p.1.castSucc, p.2))
    (homogSignProg n (r'' + 1))).runAux x r_neg.2.1 r_neg.2.2
  rw [AlgProg.runAux_bind]
  set r_pos := (substProg (Sum.elim (fun p : Fin (r'' + 1) × Fin n ↦ .input (p.1.castSucc, p.2))
      (fun i : Fin n ↦ .input (s₀, i)))
    (affineSignProg n (r'' + 1))).runAux x r_zero.2.1 r_zero.2.2
  rw [AlgProg.runAux_bind, AlgProg.runAux_ret]
  refine ⟨r_neg.2.1, r_zero.2.1, r_pos.2.1, r_neg.2.2, r_zero.2.2, r_pos.2.2, ?_⟩
  have h0 : r_zero.1 =
      ((homogSignProg n (r'' + 1)).runAux (fun p ↦ u p.1.castSucc p.2) r_neg.2.1 r_neg.2.2).1 := by
    dsimp only [r_zero]; rw [substProg_runAux (fun p ↦ by rcases p with ⟨s, i⟩; simp)]; rfl
  have h1 : r_pos.1 = ((affineSignProg n (r'' + 1)).runAux
      (arrEnv (fun q i ↦ u q.castSucc i) (fun i ↦ u s₀ i)) r_zero.2.1 r_zero.2.2).1 := by
    dsimp only [r_pos]; rw [substProg_runAux (fun p ↦ by cases p <;> simp)]
    refine congrArg (fun f ↦ ((affineSignProg n (r'' + 1)).runAux f r_zero.2.1 r_zero.2.2).1) ?_
    ext p; cases p <;> rfl
  obtain ⟨hneg_v', harg2⟩ := homog_neg_sub_valid_and_eval n r'' u k env
  rw [h0, h1, substProg_runAux hneg_v', harg2]

/-- Completeness of `homogSignProg n r`: for every matrix `u : Fin r → Fin n → ℝ` and point
`w : Fin r → ℝ`, the Boolean sign vector `homogSignVec u w` belongs to the evaluated list. -/
theorem mem_eval_homogSignProg (n r : ℕ) (u : Fin r → Fin n → ℝ) (w : Fin r → ℝ) :
    homogSignVec u w ∈ (homogSignProg n r).eval (fun p ↦ u p.1 p.2) := by
  suffices h : ∀ (k : ℕ) (env : ℕ → ℝ),
      homogSignVec u w ∈ ((homogSignProg n r).runAux (fun p ↦ u p.1 p.2) k env).1 by
    rw [AlgProg.eval_apply]; exact h 0 (fun _ ↦ 0)
  induction r with
  | zero =>
    exact fun k env ↦ by rw [homogSignProg, AlgProg.runAux_ret, List.mem_singleton,
      homogSignVec_zero_dim]
  | succ r' ih =>
    cases r' with
    | zero =>
      intro k env; rw [homogSignProg, AlgProg.runAux_bind, AlgProg.runAux_bind, AlgProg.runAux_ret]
      have hvPos : ((evalFinVec n fun i ↦ cmpLt (.const 0) (.input (0, i))).runAux
          (fun p : Fin 1 × Fin n ↦ u p.1 p.2) k env).1 = fun i ↦ decide (0 < u 0 i) :=
        evalFinVec_runAux (g := fun i ↦ decide (0 < u 0 i)) fun i _ _ _ _ ↦ by
          simp only [runAux_cmpLt, AlgOperand.eval_const, AlgOperand.eval_input]; congr 1
      rw [hvPos]
      have hvNeg : ((evalFinVec n fun i ↦ cmpLt (.input (0, i)) (.const 0)).runAux
          (fun p : Fin 1 × Fin n ↦ u p.1 p.2)
          ((evalFinVec n fun i ↦ cmpLt (.const 0) (.input (0, i))).runAux
            (fun p : Fin 1 × Fin n ↦ u p.1 p.2) k env).2.1
          ((evalFinVec n fun i ↦ cmpLt (.const 0) (.input (0, i))).runAux
            (fun p : Fin 1 × Fin n ↦ u p.1 p.2) k env).2.2).1 =
          fun i ↦ decide (u 0 i < 0) :=
        evalFinVec_runAux (g := fun i ↦ decide (u 0 i < 0)) fun i _ _ _ _ ↦ by
          simp only [runAux_cmpLt, AlgOperand.eval_const, AlgOperand.eval_input]; congr 1
      rw [hvNeg]; simp only [List.mem_cons, List.not_mem_nil, or_false]
      rcases lt_trichotomy (w 0) 0 with hw_neg | hw_zero | hw_pos
      · refine Or.inr (Or.inr ?_); ext i
        simp only [homogSignVec_apply, Fin.sum_univ_castSucc, Finset.univ_eq_empty,
          Finset.sum_empty, zero_add, Fin.last_zero, decide_eq_decide]
        exact ⟨fun h ↦ by nlinarith, fun h ↦ mul_pos_of_neg_of_neg hw_neg h⟩
      · refine Or.inl ?_; ext i; simp [hw_zero]
      · refine Or.inr (Or.inl ?_); ext i
        simp only [homogSignVec_apply, Fin.sum_univ_castSucc, Finset.univ_eq_empty,
          Finset.sum_empty, zero_add, Fin.last_zero, decide_eq_decide]
        exact ⟨fun h ↦ pos_of_mul_pos_right h (le_of_lt hw_pos), fun h ↦ mul_pos hw_pos h⟩
    | succ r'' =>
      intro k env; obtain ⟨k₁, k₂, k₃, env₁, env₂, env₃,
        hlist⟩ := homog_step_runAux_lists n r'' u k env
      rw [hlist, List.mem_append, List.mem_append]
      rcases lt_trichotomy (w (Fin.last (r'' + 1))) 0 with hw_neg | hw_zero | hw_pos
      · rw [homogSignVec_succ_of_last_neg u hw_neg]
        exact Or.inr (mem_runAux_affineSignProg n (r'' + 1) _ _ _ k₃ env₃)
      · rw [homogSignVec_succ_of_last_eq_zero u hw_zero]
        exact Or.inl (Or.inl (ih (fun s i ↦ u s.castSucc i) (fun s ↦ w s.castSucc) k₁ env₁))
      · rw [homogSignVec_succ_of_last_pos u hw_pos]
        exact Or.inl (Or.inr (mem_runAux_affineSignProg n (r'' + 1) _ _ _ k₂ env₂))

/-- Unconditional division safety of `homogSignProg n r` on all central homogeneous hyperplane
arrangements. -/
theorem hasSafeExec_homogSignProg (n r : ℕ) (u : Fin r → Fin n → ℝ) :
    (homogSignProg n r).HasSafeExec (fun p ↦ u p.1 p.2) := by
  suffices h : ∀ (k : ℕ) (env : ℕ → ℝ),
    (homogSignProg n r).HasSafeExecFrom k (fun p ↦ u p.1 p.2) env from
    AlgProg.hasSafeExec_iff.mpr (h 0 (fun _ ↦ 0))
  induction r with
  | zero =>
    exact fun k env ↦ by
      rw [homogSignProg]; exact (AlgProg.hasSafeExecFrom_ret _ _ _ _).mpr trivial
  | succ r' ih =>
    cases r' with
    | zero =>
      intro k env; rw [homogSignProg, AlgProg.hasSafeExecFrom_bind]
      refine ⟨hasSafeExecFrom_evalFinVec _ _ _ (fun _ _ _ _ _ ↦ hasSafeExecFrom_cmpLt _ _ _ _ _),
        ?_⟩
      rw [AlgProg.hasSafeExecFrom_bind]
      exact ⟨hasSafeExecFrom_evalFinVec _ _ _ (fun _ _ _ _ _ ↦ hasSafeExecFrom_cmpLt _ _ _ _ _),
        (AlgProg.hasSafeExecFrom_ret _ _ _ _).mpr trivial⟩
    | succ r'' =>
      intro k env; set x := fun p : Fin (r'' + 2) × Fin n ↦ u p.1 p.2; set s₀ := Fin.last (r'' + 1)
      rw [homogSignProg, AlgProg.hasSafeExecFrom_bind]
      refine ⟨hasSafeExecFrom_evalFinVec _ _ _ (fun _ _ _ _ _ ↦ hasSafeExecFrom_subOp _ _ _ _ _),
        ?_⟩
      set r_neg := (evalFinVec n fun i ↦ subOp (.const 0) (.input (s₀, i))).runAux x k env
      rw [AlgProg.hasSafeExecFrom_bind]
      refine ⟨(hasSafeExecFrom_substProg (fun p ↦ by rcases p with ⟨s, i⟩; simp)
        (homogSignProg n (r'' + 1)) x _).mpr (ih (fun s i ↦ u s.castSucc i) _ _), ?_⟩
      set r_zero := (substProg (fun p : Fin (r'' + 1) × Fin n ↦ .input (p.1.castSucc, p.2))
        (homogSignProg n (r'' + 1))).runAux x r_neg.2.1 r_neg.2.2
      rw [AlgProg.hasSafeExecFrom_bind]
      refine ⟨(hasSafeExecFrom_substProg (fun p ↦ by cases p <;> simp)
        (affineSignProg n (r'' + 1)) x _).mpr ?_, ?_⟩
      · have harg : (fun p : AffineArrangementInput n (r'' + 1) ↦
            (Sum.elim (fun q : Fin (r'' + 1) × Fin n ↦
                (AlgOperand.input (q.1.castSucc, q.2) : AlgOperand (Fin (r'' + 2) × Fin n) ℝ))
              (fun i : Fin n ↦ AlgOperand.input (s₀, i)) p).eval x r_zero.2.2) =
            arrEnv (fun q i ↦ u q.castSucc i) (fun i ↦ u s₀ i) := by ext p; cases p <;> rfl
        rw [harg]; unfold arrEnv
        exact hasSafeExecFrom_affineSignProg n (r'' + 1)
          (fun q i ↦ u q.castSucc i) (fun i ↦ u s₀ i) r_zero.2.1 r_zero.2.2
      · obtain ⟨hneg_v', harg2⟩ := homog_neg_sub_valid_and_eval n r'' u k env
        rw [AlgProg.hasSafeExecFrom_bind]
        refine ⟨(hasSafeExecFrom_substProg hneg_v' (affineSignProg n (r'' + 1)) x _).mpr ?_,
          (AlgProg.hasSafeExecFrom_ret _ _ _ _).mpr trivial⟩
        rw [harg2]; unfold arrEnv
        exact hasSafeExecFrom_affineSignProg n (r'' + 1)
          (fun q i ↦ u q.castSucc i) (fun i ↦ -u (Fin.last (r'' + 1)) i) _ _

/-- Output cardinality bound for `homogSignProg n r`: `≤ 1` for `r = 0`, `≤ 3` for `r = 1`, and
`≤ M_r * n ^ (r - 1) + N_r` for `r ≥ 2`. -/
theorem length_eval_homogSignProg_le (n r : ℕ) (u : Fin r → Fin n → ℝ) :
    ((homogSignProg n r).eval (fun p ↦ u p.1 p.2)).length ≤ homogSignLenBound n r := by
  suffices h : ∀ (k : ℕ) (env : ℕ → ℝ),
      ((homogSignProg n r).runAux (fun p ↦ u p.1 p.2) k env).1.length ≤ homogSignLenBound n r by
    rw [AlgProg.eval_apply]; exact h 0 (fun _ ↦ 0)
  induction r with
  | zero => exact fun k env ↦ by rw [homogSignProg, AlgProg.runAux_ret]; simp [homogSignLenBound]
  | succ r' ih =>
    cases r' with
    | zero =>
      exact fun k env ↦ by
        rw [homogSignProg, AlgProg.runAux_bind, AlgProg.runAux_bind, AlgProg.runAux_ret]
        simp [homogSignLenBound]
    | succ r'' =>
      intro k env; obtain ⟨k₁, k₂, k₃, env₁, env₂, env₃,
        hlist⟩ := homog_step_runAux_lists n r'' u k env
      rw [hlist]; simp only [List.length_append, homogSignLenBound, homogSignLenConst]
      have h0 := ih (fun s i ↦ u s.castSucc i) k₁ env₁
      have h1 := length_runAux_affineSignProg_le n (r'' + 1)
        (fun s i ↦ u s.castSucc i) (fun i ↦ u (Fin.last (r'' + 1)) i) k₂ env₂
      have h2 := length_runAux_affineSignProg_le n (r'' + 1)
        (fun s i ↦ u s.castSucc i) (fun i ↦ -u (Fin.last (r'' + 1)) i) k₃ env₃
      cases r'' with
      | zero =>
        simp only [homogSignLenBound, homogSignLenConst, affineSignLenConst, arrEnv] at h0 h1 h2 ⊢
        omega
      | succ r''' =>
        simp only [homogSignLenBound] at h0 h1 h2
        set M := (homogSignLenConst (r''' + 2)).1; set N := (homogSignLenConst (r''' + 2)).2
        set C := (affineSignLenConst (r''' + 2)).1; set D := (affineSignLenConst (r''' + 2)).2
        have hpow : n ^ (r''' + 1) ≤ n ^ (r''' + 2) + 1 :=
          (pow_succ_le_pow_succ_succ n r''').trans (Nat.le_add_right _ 1)
        have hm_bound : M * n ^ (r''' + 1) ≤ M * n ^ (r''' + 2) + M := by nlinarith
        have hrhs : (M + 2 * C) * n ^ (r''' + 2) + (M + N + 2 * D) =
            (M * n ^ (r''' + 2) + M) + N + 2 * (C * n ^ (r''' + 2) + D) := by ring
        rw [hrhs]; linarith

/-- Worst-case tree depth bound for `homogSignProg n r`: `0` for `r = 0`, `2 * n` for `r = 1`,
and `≤ P_r * n ^ (r - 1) * Nat.clog 2 (n + 2) + Q_r` for `r ≥ 2`. -/
theorem hasDepthLe_homogSignProg (n r : ℕ) :
    (homogSignProg n r).HasDepthLe (homogSignDepthBound n r) := by
  induction r with
  | zero => rw [homogSignProg, homogSignDepthBound]; exact (AlgProg.hasDepthLe_ret _ 0).mpr trivial
  | succ r' ih =>
    cases r' with
    | zero =>
      rw [homogSignProg, homogSignDepthBound]
      refine ((hasDepthLe_evalFinVec (n := n) fun i ↦ hasDepthLe_cmpLt (.const (0 : ℝ))
        (.input ((0, i) : Fin 1 × Fin n))).bind fun _ ↦
        (hasDepthLe_evalFinVec (n := n) fun i ↦ hasDepthLe_cmpLt
          (.input ((0, i) : Fin 1 × Fin n)) (.const (0 : ℝ))).bind fun _ ↦
        (AlgProg.hasDepthLe_ret _ 0).mpr trivial).mono (by omega)
    | succ r'' =>
      rw [homogSignProg]
      have hneg : (evalFinVec n fun i ↦ subOp (.const (0 : ℝ))
          (.input ((Fin.last (r'' + 1), i) : Fin (r'' + 2) × Fin n))).HasDepthLe n := by
        simpa using hasDepthLe_evalFinVec (n := n) fun i ↦
          hasDepthLe_subOp (.const (0 : ℝ)) (.input ((Fin.last (r'' + 1),
            i) : Fin (r'' + 2) × Fin n))
      have haff := hasDepthLe_affineSignProg n (r'' + 1)
      simp only [Nat.succ_ne_zero, ↓reduceIte] at haff
      refine (hneg.bind fun _ ↦ (hasDepthLe_substProg _ ih).bind fun _ ↦
        (hasDepthLe_substProg _ haff).bind fun _ ↦ (hasDepthLe_substProg _ haff).bind fun _ ↦
        (AlgProg.hasDepthLe_ret _ 0).mpr trivial).mono ?_
      cases r'' with
      | zero =>
        simp only [homogSignDepthBound, homogSignDepthConst, Nat.zero_add, pow_one]
        have hn : n ≤ n * Nat.clog 2 (n + 2) := Nat.le_mul_of_pos_right n (clog_two_add_two_pos n)
        have hrhs : (3 + 2 * (affineSignDepthConst 1).1) * n * Nat.clog 2 (n + 2) +
            (3 + 2 * (affineSignDepthConst 1).2) =
            3 * (n * Nat.clog 2 (n + 2) + 1) +
              2 * ((affineSignDepthConst 1).1 * n * Nat.clog 2 (n + 2) +
                (affineSignDepthConst 1).2) := by ring
        rw [hrhs]; omega
      | succ r''' =>
        simp only [homogSignDepthBound, homogSignDepthConst, show r''' + 1 + 1 = r''' + 2 from rfl]
        set P := (homogSignDepthConst (r''' + 2)).1; set Q := (homogSignDepthConst (r''' + 2)).2
        set K := (affineSignDepthConst (r''' + 2)).1; set L := (affineSignDepthConst (r''' + 2)).2
        have hn_le_M : n ≤ n ^ (r''' + 2) * Nat.clog 2 (n + 2) + 1 :=
          self_le_pow_mul_clog_add_one n (r''' + 2) (by omega)
        have hp_bound : P * (n ^ (r''' + 1) * Nat.clog 2 (n + 2)) ≤
            P * (n ^ (r''' + 2) * Nat.clog 2 (n + 2)) :=
          Nat.mul_le_mul_left P (Nat.mul_le_mul_right _ (pow_succ_le_pow_succ_succ n r'''))
        generalize hM_def : n ^ (r''' + 2) * Nat.clog 2 (n + 2) = M at hn_le_M hp_bound ⊢
        have hrhs : (1 + P + 2 * K) * M + (1 + Q + 2 * L) =
            (M + 1) + P * M + Q + 2 * (K * M + L) := by ring
        rw [mul_assoc (1 + P + 2 * K), mul_assoc P, mul_assoc K, hM_def, hrhs]; linarith

/-- Specialized `r = 0` depth bound `0` for `homogSignProg n 0`. -/
lemma hasDepthLe_homogSignProg_zero (n : ℕ) : (homogSignProg n 0).HasDepthLe 0 :=
  hasDepthLe_homogSignProg n 0

/-- Specialized `r = 1` depth bound `2 * n` for `homogSignProg n 1`. -/
lemma hasDepthLe_homogSignProg_one (n : ℕ) : (homogSignProg n 1).HasDepthLe (2 * n) :=
  hasDepthLe_homogSignProg n 1

/-- Specialized `r = 0` output cardinality bound `≤ 1` for `homogSignProg n 0`. -/
lemma length_eval_homogSignProg_zero_le (n : ℕ) (u : Fin 0 → Fin n → ℝ) :
    ((homogSignProg n 0).eval (fun p ↦ u p.1 p.2)).length ≤ 1 :=
  length_eval_homogSignProg_le n 0 u

/-- Specialized `r = 1` output cardinality bound `≤ 3` for `homogSignProg n 1`. -/
lemma length_eval_homogSignProg_one_le (n : ℕ) (u : Fin 1 → Fin n → ℝ) :
    ((homogSignProg n 1).eval (fun p ↦ u p.1 p.2)).length ≤ 3 :=
  length_eval_homogSignProg_le n 1 u
end HomogeneousArrangement
end Computability
