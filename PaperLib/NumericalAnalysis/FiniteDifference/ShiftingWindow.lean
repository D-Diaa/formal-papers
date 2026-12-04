module

public import PaperLib.NumericalAnalysis.TimeIntegration.Parareal
public import Mathlib.Basic.Real.Basic

/-!
# Shifting-Window Parallel Parareal Iteration and Planar Oscillator Instantiation

This module develops the discrete shifting-window (sliding-window) parallel parareal iteration over
finite horizons and instantiates both global parareal and shifting-window multiple shooting on the
two-dimensional harmonic oscillator:
1. **Window states and exact prefix invariant (`HasExactPrefix`, `leadingFineConv`)**: window states
   modeled directly on the canonical product type `ℕ × (ℕ → X)` (`s.1` for the anchor slice index
   and `s.2` for the trajectory sequence, with extensionality `Prod.ext`), the exact prefix
   invariant up to `s.1`, existence and `[Nontrivial]` non-tautology witnesses, and the recursive
   leading fine convergence counter with its maximal converged prefix characterization.
2. **Shifting-window rollout, sequence update, step operator, and convergence (`windowLocalRollout`,
   `windowUpdateSeq`, `windowConvCount`, `windowStep`, `windowIter`)**: local shifted parareal
   rollout, active-window sequence update on `(r, min(r + P, N)]`, reduction to `pararealStep` when
   `r = 0` and `N ≤ P`, unconditional leading-slice exactness, invariant preservation across steps
   and iterates, strict anchor progress whenever `1 ≤ P` and `r < N`, stationarity past `N`, and
   exact termination in at most `N` window steps.
3. **Planar harmonic oscillator separation (`planarCoarseEuler`, `planarFineSympEuler`)**: explicit
   unit-step forward-Euler and symplectic-Euler propagators on `ℝ × ℝ` witnessing non-triviality of
   `IsSeqTrajOn`, `IsPararealFixedPointOn`, and `HasExactPrefix`, sharpness of two-sweep parareal
   convergence, and strict partial window shifting `1 < P` at `N = P = 2`.

## Main declarations

- `HasExactPrefix`, `leadingFineConv`: exact prefix invariant for window states `s : ℕ × (ℕ → X)`
  and recursive leading fine convergence counter.
- `windowLocalRollout`, `windowUpdateSeq`, `windowConvCount`, `windowStep`, `windowIter`: local
  window rollout, active-window trajectory update, clamped active-window convergence count,
  shifting-window step operator on `ℕ × (ℕ → X)`, and multi-step iterate rollout.
- `HasExactPrefix.windowStep`, `HasExactPrefix.windowIter`, `one_le_windowConvCount`,
  `fst_lt_windowStep_fst`, `min_add_le_windowIter_fst`, `windowIter_zero_snd_eq_seqTraj`,
  `isSeqTrajOn_windowIter`: prefix invariant preservation, strict anchor progress before horizon
  completion, linear lower bound on the anchor, and unconditional `N`-step exact convergence to
  `seqTraj`.
- `planarCoarseEuler`, `planarFineSympEuler`, `not_isSeqTrajOn_planarCoarseEuler`,
  `not_isPararealFixedPointOn_planarCoarseEuler`, `not_hasExactPrefix_planarCoarse_at_one`,
  `pararealIter_one_planar_ne_seqTraj`, `isPararealFixedPointOn_pararealIter_two_planar`,
  `windowConvCount_planar_eq_one`, `windowIter_two_planar_eq_seqTraj`: planar harmonic oscillator
  propagators and separation/sharpness theorems on `ℝ × ℝ`.
-/

@[expose] public section

section ShiftingWindowPrefixAndCount

variable {X : Type*}

/-- Exact prefix invariant for a window state $s = (r, y) \in \mathbb{N} \times (\mathbb{N} \to X)$:
for every node $n \le s.1$ up to the current window anchor, the state sequence $s.2$ agrees with the
exact fine rollout $\mathcal{T}_F(y_0)$. -/
def HasExactPrefix (F : ℕ → X → X) (y₀ : X) (s : ℕ × (ℕ → X)) : Prop :=
  ∀ n ≤ s.1, s.2 n = seqTraj F y₀ n

/-- Definitional unfolding of `HasExactPrefix`. -/
lemma hasExactPrefix_def (F : ℕ → X → X) (y₀ : X) (s : ℕ × (ℕ → X)) :
    HasExactPrefix F y₀ s = (∀ n ≤ s.1, s.2 n = seqTraj F y₀ n) := rfl

/-- Unfolding characterization of `HasExactPrefix`. -/
@[grind =]
lemma hasExactPrefix_iff (F : ℕ → X → X) (y₀ : X) (s : ℕ × (ℕ → X)) :
    HasExactPrefix F y₀ s ↔ ∀ n ≤ s.1, s.2 n = seqTraj F y₀ n := Iff.rfl

/-- At anchor $r = 0$, the window state $(0, y_{\mathrm{init}})$ satisfies `HasExactPrefix` if and
only if $y_{\mathrm{init}}(0) = y_0$. -/
lemma hasExactPrefix_zero_iff (F : ℕ → X → X) (y₀ : X) (yInit : ℕ → X) :
    HasExactPrefix F y₀ (0, yInit) ↔ yInit 0 = y₀ := by
  simp only [hasExactPrefix_iff, Nat.le_zero, forall_eq, seqTraj_zero]

/-- For every anchor $r \in \mathbb{N}$, the exact fine rollout $(r, \mathcal{T}_F(y_0))$ satisfies
`HasExactPrefix`. -/
lemma hasExactPrefix_seqTraj (F : ℕ → X → X) (y₀ : X) (r : ℕ) :
    HasExactPrefix F y₀ (r, seqTraj F y₀) :=
  fun _ _ ↦ rfl

/-- For every fine propagator family $F$, initial value $y_0 \in X$, and anchor $r \in \mathbb{N}$,
there exists a window state $s \in \mathbb{N} \times (\mathbb{N} \to X)$ with anchor $s.1 = r$
satisfying `HasExactPrefix`. -/
theorem exists_hasExactPrefix (F : ℕ → X → X) (y₀ : X) (r : ℕ) :
    ∃ s : ℕ × (ℕ → X), s.1 = r ∧ HasExactPrefix F y₀ s :=
  ⟨(r, seqTraj F y₀), rfl, hasExactPrefix_seqTraj F y₀ r⟩

/-- On any nontrivial state type $X$, for every fine propagator family $F$, initial value
$y_0 \in X$, and anchor $r \in \mathbb{N}$, there exists a window state
$s \in \mathbb{N} \times (\mathbb{N} \to X)$ with anchor $s.1 = r$ failing `HasExactPrefix`. -/
theorem exists_not_hasExactPrefix [Nontrivial X] (F : ℕ → X → X) (y₀ : X) (r : ℕ) :
    ∃ s : ℕ × (ℕ → X), s.1 = r ∧ ¬ HasExactPrefix F y₀ s := by
  obtain ⟨z, hz⟩ := exists_ne y₀
  exact ⟨(r, fun _ ↦ z), rfl, fun h ↦ hz (h 0 (Nat.zero_le r))⟩

/-- Leading fine convergence count $\kappa_F(r, z, w) \in \mathbb{N}$: number of consecutive leading
slices starting at $r$ (out of at most $w$ slices) along which a sequence $z : \mathbb{N} \to X$
satisfies the exact fine transition $z(n + 1) = F_n(z(n))$. -/
noncomputable def leadingFineConv (F : ℕ → X → X) (r : ℕ) (z : ℕ → X) : ℕ → ℕ
  | 0 => 0
  | w + 1 => by
      classical
      exact if z (r + 1) = F r (z r) then 1 + leadingFineConv F (r + 1) z w else 0

/-- Over a window of width $0$, `leadingFineConv` is $0$. -/
@[simp, grind =]
lemma leadingFineConv_zero (F : ℕ → X → X) (r : ℕ) (z : ℕ → X) :
    leadingFineConv F r z 0 = 0 := rfl

/-- Successor unfolding of `leadingFineConv` as an explicit conditional expression. -/
lemma leadingFineConv_succ_def (F : ℕ → X → X) (r : ℕ) (z : ℕ → X) (w : ℕ)
    [Decidable (z (r + 1) = F r (z r))] :
    leadingFineConv F r z (w + 1) =
      if z (r + 1) = F r (z r) then 1 + leadingFineConv F (r + 1) z w else 0 := by
  simp only [leadingFineConv]
  congr

/-- Equational unfolding of `leadingFineConv` at window width $w \in \mathbb{N}$. -/
lemma leadingFineConv_def (F : ℕ → X → X) (r : ℕ) (z : ℕ → X) (w : ℕ)
    [Decidable (z (r + 1) = F r (z r))] :
    leadingFineConv F r z w =
      match w with
      | 0 => 0
      | m + 1 => if z (r + 1) = F r (z r) then 1 + leadingFineConv F (r + 1) z m else 0 := by
  cases w with
  | zero => rfl
  | succ m => exact leadingFineConv_succ_def F r z m

/-- When the leading slice $r$ satisfies $z(r + 1) = F_r(z(r))$, `leadingFineConv` increments by
$1$ plus the converged prefix length on the shifted window starting at $r + 1$. -/
lemma leadingFineConv_succ_of_eq (F : ℕ → X → X) (r : ℕ) (z : ℕ → X) (w : ℕ)
    (h : z (r + 1) = F r (z r)) :
    leadingFineConv F r z (w + 1) = 1 + leadingFineConv F (r + 1) z w := by
  classical simp only [leadingFineConv, h, ↓reduceIte]

/-- When the leading slice $r$ fails $z(r + 1) = F_r(z(r))$, `leadingFineConv` stops at $0$. -/
lemma leadingFineConv_succ_of_ne (F : ℕ → X → X) (r : ℕ) (z : ℕ → X) (w : ℕ)
    (h : z (r + 1) ≠ F r (z r)) :
    leadingFineConv F r z (w + 1) = 0 := by
  classical simp only [leadingFineConv, h, ↓reduceIte]

/-- The leading convergence count `leadingFineConv` never exceeds the window width $w$. -/
theorem leadingFineConv_le (F : ℕ → X → X) (r : ℕ) (z : ℕ → X) (w : ℕ) :
    leadingFineConv F r z w ≤ w := by
  induction w generalizing r with
  | zero => exact le_rfl
  | succ w ih =>
    by_cases h : z (r + 1) = F r (z r)
    · rw [leadingFineConv_succ_of_eq F r z w h, Nat.add_comm 1]
      exact Nat.succ_le_succ (ih (r + 1))
    · rw [leadingFineConv_succ_of_ne F r z w h]
      exact Nat.zero_le (w + 1)

/-- Soundness of `leadingFineConv`: every slice $r + j$ with $j < \kappa_F(r, z, w)$ satisfies the
exact fine step $z(r + j + 1) = F_{r+j}(z(r + j))$. -/
theorem eq_fine_of_lt_leadingFineConv (F : ℕ → X → X) (r : ℕ) (z : ℕ → X) {w j : ℕ}
    (hj : j < leadingFineConv F r z w) :
    z (r + j + 1) = F (r + j) (z (r + j)) := by
  induction w generalizing r j with
  | zero => exact absurd hj (Nat.not_lt_zero j)
  | succ w ih =>
    by_cases h : z (r + 1) = F r (z r)
    · rw [leadingFineConv_succ_of_eq F r z w h] at hj
      cases j with
      | zero => simpa only [Nat.add_zero] using h
      | succ j' =>
        have hj' : j' < leadingFineConv F (r + 1) z w := by omega
        have hstep := ih (r + 1) hj'
        simpa only [Nat.add_assoc, Nat.add_comm 1 j'] using hstep
    · rw [leadingFineConv_succ_of_ne F r z w h] at hj
      exact absurd hj (Nat.not_lt_zero j)

/-- Characterization of `leadingFineConv` as the maximal converged prefix length: for any
$c \le w$, $c \le \kappa_F(r, z, w)$ holds if and only if every slice $r + j$ with $j < c$
satisfies $z(r + j + 1) = F_{r+j}(z(r + j))$. -/
theorem le_leadingFineConv_iff (F : ℕ → X → X) (r : ℕ) (z : ℕ → X) {w c : ℕ}
    (hc : c ≤ w) :
    c ≤ leadingFineConv F r z w ↔ ∀ j < c, z (r + j + 1) = F (r + j) (z (r + j)) := by
  constructor
  · intro hle j hj
    exact eq_fine_of_lt_leadingFineConv F r z (lt_of_lt_of_le hj hle)
  · induction w generalizing r c with
    | zero =>
      obtain rfl : c = 0 := Nat.eq_zero_of_le_zero hc
      intro _
      exact le_rfl
    | succ w ih =>
      intro hall
      cases c with
      | zero => exact Nat.zero_le _
      | succ c' =>
        have h0 : z (r + 1) = F r (z r) := by
          simpa only [Nat.add_zero] using hall 0 (Nat.zero_lt_succ c')
        rw [leadingFineConv_succ_of_eq F r z w h0, Nat.add_comm 1]
        refine Nat.succ_le_succ (ih (r + 1) (Nat.le_of_succ_le_succ hc) fun j hj ↦ ?_)
        have hstep := hall (j + 1) (Nat.succ_lt_succ hj)
        simpa only [Nat.add_assoc, Nat.add_comm 1 j] using hstep

end ShiftingWindowPrefixAndCount

section ShiftingWindowOperatorsAndConvergence

variable {X : Type*} [AddCommGroup X]

/-- Local window rollout $\Lambda_{G, F}(r, y) : \mathbb{N} \to X$ starting from anchor slice $r$
and anchor value $y(r)$, advancing along shifted slice propagators $G_{r+k}$ and $F_{r+k}$. -/
def windowLocalRollout (G F : ℕ → X → X) (r : ℕ) (y : ℕ → X) : ℕ → X
  | 0 => y r
  | k + 1 =>
      G (r + k) (windowLocalRollout G F r y k) +
        (F (r + k) (y (r + k)) - G (r + k) (y (r + k)))

/-- Equational unfolding of `windowLocalRollout` at offset $k \in \mathbb{N}$. -/
lemma windowLocalRollout_def (G F : ℕ → X → X) (r : ℕ) (y : ℕ → X) (k : ℕ) :
    windowLocalRollout G F r y k =
      match k with
      | 0 => y r
      | m + 1 =>
          G (r + m) (windowLocalRollout G F r y m) +
            (F (r + m) (y (r + m)) - G (r + m) (y (r + m))) := by
  cases k <;> rfl

/-- At offset $0$, `windowLocalRollout` evaluates to the anchor value $y(r)$. -/
@[simp, grind =]
lemma windowLocalRollout_zero (G F : ℕ → X → X) (r : ℕ) (y : ℕ → X) :
    windowLocalRollout G F r y 0 = y r := rfl

/-- One-step predictor–corrector transition of `windowLocalRollout` at slice $r + k$. -/
@[simp, grind =]
lemma windowLocalRollout_succ (G F : ℕ → X → X) (r : ℕ) (y : ℕ → X) (k : ℕ) :
    windowLocalRollout G F r y (k + 1) =
      G (r + k) (windowLocalRollout G F r y k) +
        (F (r + k) (y (r + k)) - G (r + k) (y (r + k))) := rfl

/-- At anchor $r = 0$, `windowLocalRollout` coincides identically with `pararealStep` starting at
$y(0)$. -/
theorem windowLocalRollout_zero_eq_pararealStep (G F : ℕ → X → X) (y : ℕ → X) :
    windowLocalRollout G F 0 y = pararealStep G F (y 0) y := by
  ext k
  induction k with
  | zero => rfl
  | succ k ih =>
      simpa only [windowLocalRollout_succ, Nat.zero_add, pararealStep_succ] using
        congrArg (fun z ↦ G k z + (F k (y k) - G k (y k))) ih

/-- Active-window updated sequence $\mathcal{W}_{G, F, N, P}(r, y) : \mathbb{N} \to X$ over horizon
$N$ with parallel window width $P$ from anchor $r$: node indices $m$ satisfying
$r < m \le \min(r + P, N)$ are updated by `windowLocalRollout` at offset $m - r$, while nodes
$m \le r$ and $m > \min(r + P, N)$ remain equal to $y(m)$. -/
def windowUpdateSeq (G F : ℕ → X → X) (N P r : ℕ) (y : ℕ → X) (m : ℕ) : X :=
  if r < m ∧ m ≤ min (r + P) N then windowLocalRollout G F r y (m - r) else y m

/-- Function-level unfolding of `windowUpdateSeq`. -/
lemma windowUpdateSeq_def (G F : ℕ → X → X) (N P r : ℕ) (y : ℕ → X) :
    windowUpdateSeq G F N P r y =
      fun m ↦ if r < m ∧ m ≤ min (r + P) N then windowLocalRollout G F r y (m - r) else y m := rfl

/-- Pointwise evaluation of `windowUpdateSeq` at node $m \in \mathbb{N}$. -/
@[grind =]
lemma windowUpdateSeq_apply (G F : ℕ → X → X) (N P r : ℕ) (y : ℕ → X) (m : ℕ) :
    windowUpdateSeq G F N P r y m =
      if r < m ∧ m ≤ min (r + P) N then windowLocalRollout G F r y (m - r) else y m := rfl

/-- Nodes at or before the anchor ($m \le r$) are left unchanged by `windowUpdateSeq`. -/
theorem windowUpdateSeq_of_le_anchor (G F : ℕ → X → X) (N P r : ℕ) (y : ℕ → X) {m : ℕ}
    (hm : m ≤ r) : windowUpdateSeq G F N P r y m = y m := by
  rw [windowUpdateSeq_apply, ite_eq_right_iff]
  rintro ⟨_, _⟩
  omega

/-- Nodes strictly past the active window ($m > \min(r + P, N)$) are left unchanged by
`windowUpdateSeq`. -/
theorem windowUpdateSeq_of_gt_window (G F : ℕ → X → X) (N P r : ℕ) (y : ℕ → X) {m : ℕ}
    (hm : min (r + P) N < m) : windowUpdateSeq G F N P r y m = y m := by
  rw [windowUpdateSeq_apply, ite_eq_right_iff]
  rintro ⟨_, _⟩
  omega

/-- Across the closed node interval $r \le m \le \min(r + P, N)$, `windowUpdateSeq` agrees with
`windowLocalRollout` at offset $m - r$. -/
theorem windowUpdateSeq_of_mem_window (G F : ℕ → X → X) (N P r : ℕ) (y : ℕ → X) {m : ℕ}
    (hrm : r ≤ m) (hm : m ≤ min (r + P) N) :
    windowUpdateSeq G F N P r y m = windowLocalRollout G F r y (m - r) := by
  rcases eq_or_lt_of_le hrm with rfl | hlt
  · rw [windowUpdateSeq_of_le_anchor G F N P r y le_rfl, Nat.sub_self, windowLocalRollout_zero]
  · simp only [windowUpdateSeq_apply, hlt, hm, and_self, ↓reduceIte]

/-- Full-horizon reduction: when $r = 0$ and $N \le P$, `windowUpdateSeq` coincides with
`pararealStep` at every node $m \le N$. -/
theorem windowUpdateSeq_eq_pararealStep_of_le (G F : ℕ → X → X) {N P : ℕ} (hNP : N ≤ P)
    (y : ℕ → X) {m : ℕ} (hm : m ≤ N) :
    windowUpdateSeq G F N P 0 y m = pararealStep G F (y 0) y m := by
  have hmin : min (0 + P) N = N := by omega
  rw [windowUpdateSeq_of_mem_window G F N P 0 y (Nat.zero_le m) (hmin.symm ▸ hm), Nat.sub_zero,
    windowLocalRollout_zero_eq_pararealStep]

/-- In-window parareal recurrence: for every active slice $r \le n < \min(r + P, N)$, the updated
sequence $\mathcal{W} = \mathcal{W}_{G, F, N, P}(r, y)$ satisfies
$\mathcal{W}(n + 1) = G_n(\mathcal{W}(n)) + (F_n(y(n)) - G_n(y(n)))$. -/
theorem windowUpdateSeq_succ_of_mem (G F : ℕ → X → X) (N P r : ℕ) (y : ℕ → X) {n : ℕ}
    (hrn : r ≤ n) (hn : n < min (r + P) N) :
    windowUpdateSeq G F N P r y (n + 1) =
      G n (windowUpdateSeq G F N P r y n) + (F n (y n) - G n (y n)) := by
  rw [windowUpdateSeq_of_mem_window G F N P r y (Nat.le_succ_of_le hrn) (Nat.succ_le_of_lt hn),
    windowUpdateSeq_of_mem_window G F N P r y hrn (Nat.le_of_lt hn)]
  have hsub : n + 1 - r = n - r + 1 := by omega
  have hadd : r + (n - r) = n := by omega
  rw [hsub, windowLocalRollout_succ, hadd]

/-- Leading-slice exactness: whenever $r < \min(r + P, N)$, the updated sequence satisfies
$\mathcal{W}(r + 1) = F_r(\mathcal{W}(r))$ unconditionally at the anchor slice $r$. -/
theorem windowUpdateSeq_anchor_succ (G F : ℕ → X → X) (N P r : ℕ) (y : ℕ → X)
    (hr : r < min (r + P) N) :
    windowUpdateSeq G F N P r y (r + 1) = F r (windowUpdateSeq G F N P r y r) := by
  rw [windowUpdateSeq_succ_of_mem G F N P r y le_rfl hr,
    windowUpdateSeq_of_le_anchor G F N P r y le_rfl, add_sub_cancel]

/-- Active-window convergence count $\mathrm{conv}_{G, F, N, P}(r, y)$ of clamped active-window
width $\max(\min(r + P, N), r) - r$: number of consecutive leading slices starting at $r$ along
which `windowUpdateSeq` achieves exact agreement with $F$. -/
noncomputable def windowConvCount (G F : ℕ → X → X) (N P r : ℕ) (y : ℕ → X) : ℕ :=
  leadingFineConv F r (windowUpdateSeq G F N P r y) (max (min (r + P) N) r - r)

/-- Pointwise evaluation formula for `windowConvCount`. -/
@[grind =]
lemma windowConvCount_apply (G F : ℕ → X → X) (N P r : ℕ) (y : ℕ → X) :
    windowConvCount G F N P r y =
      leadingFineConv F r (windowUpdateSeq G F N P r y) (max (min (r + P) N) r - r) := rfl

/-- Unconditional upper bound $\mathrm{conv}_{G, F, N, P}(r, y) \le \max(\min(r + P, N), r) - r$ on
`windowConvCount`. -/
theorem windowConvCount_le_max_sub (G F : ℕ → X → X) (N P r : ℕ) (y : ℕ → X) :
    windowConvCount G F N P r y ≤ max (min (r + P) N) r - r :=
  leadingFineConv_le F r (windowUpdateSeq G F N P r y) (max (min (r + P) N) r - r)

/-- Upper bound $\mathrm{conv}_{G, F, N, P}(r, y) \le \min(r + P, N) - r$ whenever $r \le N$. -/
theorem windowConvCount_le (G F : ℕ → X → X) {N : ℕ} (P : ℕ) {r : ℕ} (hr : r ≤ N) (y : ℕ → X) :
    windowConvCount G F N P r y ≤ min (r + P) N - r := by
  have hmax : max (min (r + P) N) r = min (r + P) N := by omega
  simpa only [hmax] using windowConvCount_le_max_sub G F N P r y

/-- Vanishing of `windowConvCount` at or past the horizon ($N \le r$). -/
theorem windowConvCount_eq_zero_of_le (G F : ℕ → X → X) {N : ℕ} (P : ℕ) {r : ℕ} (hr : N ≤ r)
    (y : ℕ → X) : windowConvCount G F N P r y = 0 := by
  have hw : max (min (r + P) N) r - r = 0 := by omega
  rw [windowConvCount_apply, hw, leadingFineConv_zero]

/-- Exact-predictor specialization of `windowConvCount`: when $G = F$, the entire clamped active
window of length $\max(\min(r + P, N), r) - r$ converges in a single step. -/
theorem windowConvCount_self_eq_max_sub (F : ℕ → X → X) (N P r : ℕ) (y : ℕ → X) :
    windowConvCount F F N P r y = max (min (r + P) N) r - r := by
  apply le_antisymm (windowConvCount_le_max_sub F F N P r y)
  rw [windowConvCount_apply, le_leadingFineConv_iff F r _ le_rfl]
  intro j hj
  rw [windowUpdateSeq_succ_of_mem F F N P r y (by omega) (by omega), sub_self, add_zero]

/-- Exact-predictor specialization of `windowConvCount` for $r \le N$: when $G = F$, the active
window of length $\min(r + P, N) - r$ converges in a single step. -/
theorem windowConvCount_self (F : ℕ → X → X) {N : ℕ} (P : ℕ) {r : ℕ} (hr : r ≤ N) (y : ℕ → X) :
    windowConvCount F F N P r y = min (r + P) N - r := by
  have hmax : max (min (r + P) N) r = min (r + P) N := by omega
  simpa only [hmax] using windowConvCount_self_eq_max_sub F N P r y

/-- Every slice $r + j$ with $j < \mathrm{conv}_{G, F, N, P}(r, y)$ satisfies the exact fine step on
`windowUpdateSeq`. -/
theorem eq_fine_of_lt_windowConvCount (G F : ℕ → X → X) (N P r : ℕ) (y : ℕ → X) {j : ℕ}
    (hj : j < windowConvCount G F N P r y) :
    windowUpdateSeq G F N P r y (r + j + 1) =
      F (r + j) (windowUpdateSeq G F N P r y (r + j)) :=
  eq_fine_of_lt_leadingFineConv F r (windowUpdateSeq G F N P r y) hj

/-- Shifting-window step operator $\Sigma_{G, F, N, P}$ on window states
$s = (r, y) \in \mathbb{N} \times (\mathbb{N} \to X)$, advancing the anchor to
$r + \mathrm{conv}_{G, F, N, P}(r, y)$ and updating the sequence via `windowUpdateSeq`. -/
noncomputable def windowStep (G F : ℕ → X → X) (N P : ℕ) (s : ℕ × (ℕ → X)) : ℕ × (ℕ → X) :=
  (s.1 + windowConvCount G F N P s.1 s.2, windowUpdateSeq G F N P s.1 s.2)

/-- Pair-level unfolding of `windowStep`. -/
lemma windowStep_def (G F : ℕ → X → X) (N P : ℕ) (s : ℕ × (ℕ → X)) :
    windowStep G F N P s =
      (s.1 + windowConvCount G F N P s.1 s.2, windowUpdateSeq G F N P s.1 s.2) := rfl

/-- Shifted anchor projection `(windowStep G F N P s).1`. -/
@[simp, grind =]
lemma windowStep_fst (G F : ℕ → X → X) (N P : ℕ) (s : ℕ × (ℕ → X)) :
    (windowStep G F N P s).1 = s.1 + windowConvCount G F N P s.1 s.2 := rfl

/-- Updated trajectory sequence projection `(windowStep G F N P s).2`. -/
@[simp, grind =]
lemma windowStep_snd (G F : ℕ → X → X) (N P : ℕ) (s : ℕ × (ℕ → X)) :
    (windowStep G F N P s).2 = windowUpdateSeq G F N P s.1 s.2 := rfl

/-- Iterates $s^{(k)} \in \mathbb{N} \times (\mathbb{N} \to X)$ of the shifting-window parallel
parareal step operator starting from an initial window state $s_0$. -/
noncomputable def windowIter (G F : ℕ → X → X) (N P : ℕ) (s₀ : ℕ × (ℕ → X)) : ℕ → ℕ × (ℕ → X)
  | 0 => s₀
  | k + 1 => windowStep G F N P (windowIter G F N P s₀ k)

/-- Equational unfolding of `windowIter` at outer step $k \in \mathbb{N}$. -/
lemma windowIter_def (G F : ℕ → X → X) (N P : ℕ) (s₀ : ℕ × (ℕ → X)) (k : ℕ) :
    windowIter G F N P s₀ k =
      match k with
      | 0 => s₀
      | m + 1 => windowStep G F N P (windowIter G F N P s₀ m) := by
  cases k <;> rfl

/-- Zeroth iterate of `windowIter`. -/
@[simp, grind =]
lemma windowIter_zero (G F : ℕ → X → X) (N P : ℕ) (s₀ : ℕ × (ℕ → X)) :
    windowIter G F N P s₀ 0 = s₀ := rfl

/-- Successor iterate of `windowIter`. -/
@[simp, grind =]
lemma windowIter_succ (G F : ℕ → X → X) (N P : ℕ) (s₀ : ℕ × (ℕ → X)) (k : ℕ) :
    windowIter G F N P s₀ (k + 1) = windowStep G F N P (windowIter G F N P s₀ k) := rfl

/-- Invariant preservation under `windowStep`: if $s$ satisfies `HasExactPrefix`, then
$\Sigma_{G, F, N, P}(s)$ also satisfies `HasExactPrefix` up to the shifted anchor. -/
theorem HasExactPrefix.windowStep (G F : ℕ → X → X) (y₀ : X) (N P : ℕ) {s : ℕ × (ℕ → X)}
    (hs : HasExactPrefix F y₀ s) :
    HasExactPrefix F y₀ (windowStep G F N P s) := by
  intro m hm
  simp only [windowStep_fst, windowStep_snd] at hm ⊢
  rcases le_or_gt m s.1 with hle | hgt
  · rw [windowUpdateSeq_of_le_anchor G F N P s.1 s.2 hle]
    exact hs m hle
  · have haux : ∀ d ≤ windowConvCount G F N P s.1 s.2,
        windowUpdateSeq G F N P s.1 s.2 (s.1 + d) = seqTraj F y₀ (s.1 + d) := by
      intro d hd
      induction d with
      | zero =>
        simpa only [Nat.add_zero, windowUpdateSeq_of_le_anchor G F N P s.1 s.2 le_rfl] using
          hs s.1 le_rfl
      | succ d ih =>
        have hd_lt : d < windowConvCount G F N P s.1 s.2 := Nat.lt_of_succ_le hd
        rw [← Nat.add_assoc, eq_fine_of_lt_windowConvCount G F N P s.1 s.2 hd_lt,
          ih (Nat.le_of_lt hd_lt), seqTraj_succ]
    have hsplit : m = s.1 + (m - s.1) := by omega
    rw [hsplit]
    exact haux (m - s.1) (by omega)

/-- Inductive preservation of `HasExactPrefix` across all outer steps `windowIter`. -/
theorem HasExactPrefix.windowIter (G F : ℕ → X → X) (y₀ : X) (N P : ℕ) {s₀ : ℕ × (ℕ → X)}
    (hs₀ : HasExactPrefix F y₀ s₀) (k : ℕ) :
    HasExactPrefix F y₀ (windowIter G F N P s₀ k) := by
  induction k with
  | zero => exact hs₀
  | succ k ih => exact ih.windowStep G F y₀ N P

/-- Horizon clamping of `windowStep`: if $s.1 \le N$, then the shifted anchor `(windowStep ... s).1`
is at most $N$. -/
theorem windowStep_fst_le (G F : ℕ → X → X) {N P : ℕ} {s : ℕ × (ℕ → X)} (hr : s.1 ≤ N) :
    (windowStep G F N P s).1 ≤ N := by
  have hle := windowConvCount_le G F P hr s.2
  rw [windowStep_fst]
  omega

/-- Stationarity after horizon completion: once $N \le s.1$, `windowStep` leaves the window state
$s$ unchanged. -/
theorem windowStep_of_horizon_le (G F : ℕ → X → X) {N P : ℕ} {s : ℕ × (ℕ → X)}
    (hr : N ≤ s.1) : windowStep G F N P s = s := by
  refine Prod.ext ?_ ?_
  · rw [windowStep_fst, windowConvCount_eq_zero_of_le G F P hr s.2, Nat.add_zero]
  · ext m
    simp only [windowStep_snd]
    rcases le_or_gt m s.1 with hle | hgt
    · exact windowUpdateSeq_of_le_anchor G F N P s.1 s.2 hle
    · exact windowUpdateSeq_of_gt_window G F N P s.1 s.2 (by omega)

/-- Strict progress of the window convergence counter before horizon completion: whenever
$1 \le P$ and $r < N$, at least the leading slice $r$ converges, so
$1 \le \mathrm{conv}_{G, F, N, P}(r, y)$. -/
theorem one_le_windowConvCount (G F : ℕ → X → X) {N P r : ℕ} (hP : 1 ≤ P) (hr : r < N)
    (y : ℕ → X) : 1 ≤ windowConvCount G F N P r y := by
  have hw : 1 ≤ max (min (r + P) N) r - r := by omega
  rw [windowConvCount_apply, le_leadingFineConv_iff F r _ hw]
  intro j hj
  obtain rfl : j = 0 := by omega
  simpa only [Nat.add_zero] using windowUpdateSeq_anchor_succ G F N P r y (by omega)

/-- Strict anchor progress: whenever $1 \le P$ and $s.1 < N$, one `windowStep` strictly advances
the anchor $s.1 < \Sigma_{G, F, N, P}(s).1$. -/
theorem fst_lt_windowStep_fst (G F : ℕ → X → X) {N P : ℕ} {s : ℕ × (ℕ → X)}
    (hP : 1 ≤ P) (hr : s.1 < N) :
    s.1 < (windowStep G F N P s).1 := by
  have h1 := one_le_windowConvCount G F hP hr s.2
  rw [windowStep_fst]
  omega

/-- Inductive upper bound $(s^{(k)}).1 \le N$ on `windowIter` whenever $s_0.1 \le N$. -/
theorem windowIter_fst_le (G F : ℕ → X → X) {N P : ℕ} {s₀ : ℕ × (ℕ → X)}
    (hr₀ : s₀.1 ≤ N) (k : ℕ) :
    (windowIter G F N P s₀ k).1 ≤ N := by
  induction k with
  | zero => exact hr₀
  | succ k ih => exact windowStep_fst_le G F ih

/-- Inductive lower bound $\min(s_0.1 + k, N) \le (s^{(k)}).1$ on `windowIter` whenever $1 \le P$
and $s_0.1 \le N$. -/
theorem min_add_le_windowIter_fst (G F : ℕ → X → X) {N P : ℕ} {s₀ : ℕ × (ℕ → X)}
    (hP : 1 ≤ P) (hr₀ : s₀.1 ≤ N) (k : ℕ) :
    min (s₀.1 + k) N ≤ (windowIter G F N P s₀ k).1 := by
  induction k with
  | zero =>
    simp only [Nat.add_zero, windowIter_zero, min_eq_left hr₀, le_rfl]
  | succ k ih =>
    rw [windowIter_succ]
    set sk := windowIter G F N P s₀ k
    have hsk_le : sk.1 ≤ N := windowIter_fst_le G F hr₀ k
    rcases eq_or_lt_of_le hsk_le with h_eq | h_lt
    · rw [windowStep_of_horizon_le G F h_eq.ge, h_eq]
      exact min_le_right _ N
    · have hstep := fst_lt_windowStep_fst G F hP h_lt
      omega

/-- Finite-step anchor termination: for $1 \le P$, $s_0.1 \le N$, and $k \ge N - s_0.1$, the anchor
of `windowIter` equals $N$. -/
theorem windowIter_fst_eq_of_sub_le (G F : ℕ → X → X) {N P k : ℕ} {s₀ : ℕ × (ℕ → X)}
    (hP : 1 ≤ P) (hr₀ : s₀.1 ≤ N) (hk : N - s₀.1 ≤ k) :
    (windowIter G F N P s₀ k).1 = N := by
  apply le_antisymm (windowIter_fst_le G F hr₀ k)
  have hlow := min_add_le_windowIter_fst G F hP hr₀ k
  omega

/-- Finite-step exact convergence from any intermediate window state $s_0$: for $1 \le P$,
$s_0.1 \le N$, `HasExactPrefix F y₀ s₀`, and $k \ge N - s_0.1$, the trajectory sequence of
`windowIter` equals $\mathcal{T}_F(y_0)$ at every node $n \le N$. -/
theorem windowIter_snd_eq_seqTraj_of_sub_le (G F : ℕ → X → X) (y₀ : X) {N P k : ℕ}
    {s₀ : ℕ × (ℕ → X)} (hP : 1 ≤ P) (hr₀ : s₀.1 ≤ N) (hs₀ : HasExactPrefix F y₀ s₀)
    (hk : N - s₀.1 ≤ k) {n : ℕ} (hn : n ≤ N) :
    (windowIter G F N P s₀ k).2 n = seqTraj F y₀ n := by
  have hinv := hs₀.windowIter G F y₀ N P k
  have hanch := windowIter_fst_eq_of_sub_le G F hP hr₀ hk
  exact hinv n (hanch.symm ▸ hn)

/-- Starting at anchor $0$ with $1 \le P$, the shifting-window iteration reaches anchor $N$ for all
$k \ge N$. -/
theorem windowIter_zero_fst_eq (G F : ℕ → X → X) {N P k : ℕ} (yInit : ℕ → X)
    (hP : 1 ≤ P) (hk : N ≤ k) :
    (windowIter G F N P (0, yInit) k).1 = N :=
  windowIter_fst_eq_of_sub_le G F hP (Nat.zero_le N) (by omega)

/-- Unconditional finite-step convergence of shifting-window parareal from anchor $0$: for any
horizon $N$, window width $P \ge 1$, initial guess $y_{\mathrm{init}}$ with
$y_{\mathrm{init}}(0) = y_0$, and outer step $k \ge N$, the sequence `(windowIter ... k).2` agrees
with $\mathcal{T}_F(y_0)$ at every node $n \le N$. -/
theorem windowIter_zero_snd_eq_seqTraj (G F : ℕ → X → X) (y₀ : X) {N P k : ℕ} {yInit : ℕ → X}
    (hP : 1 ≤ P) (hy₀ : yInit 0 = y₀) (hk : N ≤ k) {n : ℕ} (hn : n ≤ N) :
    (windowIter G F N P (0, yInit) k).2 n = seqTraj F y₀ n :=
  windowIter_snd_eq_seqTraj_of_sub_le G F y₀ hP (Nat.zero_le N)
    ((hasExactPrefix_zero_iff F y₀ yInit).mpr hy₀) (by omega) hn

/-- At outer step $k = N$, the shifting-window trajectory sequence `(windowIter ... N).2` satisfies
`IsSeqTrajOn` for $(F, y_0)$ on $\{0, \dots, N\}$. -/
theorem isSeqTrajOn_windowIter (G F : ℕ → X → X) (y₀ : X) {N P : ℕ} {yInit : ℕ → X}
    (hP : 1 ≤ P) (hy₀ : yInit 0 = y₀) :
    IsSeqTrajOn F y₀ N (windowIter G F N P (0, yInit) N).2 :=
  (isSeqTrajOn_iff_eq_seqTraj F y₀ N _).mpr
    (fun _ hn ↦ windowIter_zero_snd_eq_seqTraj G F y₀ hP hy₀ le_rfl hn)

end ShiftingWindowOperatorsAndConvergence

section PlanarOscillatorInstantiation

/-- Explicit coarse forward-Euler map $G_{\mathrm{E}}(p, q) = (p - q, q + p)$ at unit step size for
the two-dimensional harmonic oscillator on $\mathbb{R} \times \mathbb{R}$. -/
def planarCoarseEuler (x : ℝ × ℝ) : ℝ × ℝ :=
  (x.1 - x.2, x.2 + x.1)

/-- Function-level unfolding of `planarCoarseEuler`. -/
lemma planarCoarseEuler_def : planarCoarseEuler = fun x : ℝ × ℝ ↦ (x.1 - x.2, x.2 + x.1) := rfl

/-- Pointwise evaluation of `planarCoarseEuler`. -/
@[simp, grind =]
lemma planarCoarseEuler_apply (x : ℝ × ℝ) : planarCoarseEuler x = (x.1 - x.2, x.2 + x.1) := rfl

/-- Symplectic fine Euler map $F_{\mathrm{SE}}(p, q) = (p - q, p)$ at unit step size for the
two-dimensional harmonic oscillator on $\mathbb{R} \times \mathbb{R}$. -/
def planarFineSympEuler (x : ℝ × ℝ) : ℝ × ℝ :=
  (x.1 - x.2, x.1)

/-- Function-level unfolding of `planarFineSympEuler`. -/
lemma planarFineSympEuler_def : planarFineSympEuler = fun x : ℝ × ℝ ↦ (x.1 - x.2, x.1) := rfl

/-- Pointwise evaluation of `planarFineSympEuler`. -/
@[simp, grind =]
lemma planarFineSympEuler_apply (x : ℝ × ℝ) : planarFineSympEuler x = (x.1 - x.2, x.1) := rfl

/-- Separation on $\mathbb{R} \times \mathbb{R}$: the coarse forward-Euler rollout from $(1, 1)$
is not a sequential trajectory for `planarFineSympEuler` on $\{0, 1, 2\}$. -/
theorem not_isSeqTrajOn_planarCoarseEuler :
    ¬ IsSeqTrajOn (fun _ ↦ planarFineSympEuler) (1, 1) 2
        (seqTraj (fun _ ↦ planarCoarseEuler) (1, 1)) := by
  intro h
  have h1 := h.succ (n := 0) (by omega)
  simp only [seqTraj_succ, seqTraj_zero, planarCoarseEuler_apply, planarFineSympEuler_apply,
    Prod.mk.injEq] at h1
  norm_num at h1

/-- Separation on $\mathbb{R} \times \mathbb{R}$: the coarse forward-Euler rollout from $(1, 1)$
is not a parareal fixed point on $\{0, 1, 2\}$. -/
theorem not_isPararealFixedPointOn_planarCoarseEuler :
    ¬ IsPararealFixedPointOn (fun _ ↦ planarCoarseEuler) (fun _ ↦ planarFineSympEuler) (1, 1) 2
        (seqTraj (fun _ ↦ planarCoarseEuler) (1, 1)) := by
  rw [isPararealFixedPointOn_iff_isSeqTrajOn]
  exact not_isSeqTrajOn_planarCoarseEuler

/-- Separation on $\mathbb{R} \times \mathbb{R}$: the window state $(1, y^0)$ with coarse rollout
$y^0 = \mathcal{T}_{(G_{\mathrm{E}})}(1, 1)$ does not satisfy `HasExactPrefix` at anchor $r = 1$. -/
theorem not_hasExactPrefix_planarCoarse_at_one :
    ¬ HasExactPrefix (fun _ ↦ planarFineSympEuler) (1, 1)
        (1, seqTraj (fun _ ↦ planarCoarseEuler) (1, 1)) := by
  intro h
  have h1 := h 1 le_rfl
  simp only [seqTraj_succ, seqTraj_zero, planarCoarseEuler_apply, planarFineSympEuler_apply,
    Prod.mk.injEq] at h1
  norm_num at h1

/-- Sharpness of two-sweep parareal convergence on $\mathbb{R} \times \mathbb{R}$: after $k = 1$
parareal sweep from $y^0 = \mathcal{T}_{(G_{\mathrm{E}})}(1, 1)$, node $n = 2$ does not yet equal
$\mathcal{T}_{(F_{\mathrm{SE}})}(1, 1)(2)$. -/
theorem pararealIter_one_planar_ne_seqTraj :
    pararealIter (fun _ ↦ planarCoarseEuler) (fun _ ↦ planarFineSympEuler) (1, 1)
        (seqTraj (fun _ ↦ planarCoarseEuler) (1, 1)) 1 2 ≠
      seqTraj (fun _ ↦ planarFineSympEuler) (1, 1) 2 := by
  intro h
  simp only [pararealIter_succ, pararealIter_zero, pararealStep_succ, pararealStep_zero,
    seqTraj_succ, seqTraj_zero, planarCoarseEuler_apply, planarFineSympEuler_apply, Prod.mk_add_mk,
    Prod.mk_sub_mk, Prod.mk.injEq] at h
  norm_num at h

/-- After $k = 2$ parareal sweeps from $y^0 = \mathcal{T}_{(G_{\mathrm{E}})}(1, 1)$ on
$\mathbb{R} \times \mathbb{R}$, $y^2$ is an exact parareal fixed point on $\{0, 1, 2\}$. -/
theorem isPararealFixedPointOn_pararealIter_two_planar :
    IsPararealFixedPointOn (fun _ ↦ planarCoarseEuler) (fun _ ↦ planarFineSympEuler) (1, 1) 2
      (pararealIter (fun _ ↦ planarCoarseEuler) (fun _ ↦ planarFineSympEuler) (1, 1)
        (seqTraj (fun _ ↦ planarCoarseEuler) (1, 1)) 2) :=
  isPararealFixedPointOn_pararealIter _ _ (1, 1) rfl 2

/-- Strict partial window shift on $\mathbb{R} \times \mathbb{R}$: for horizon $N = 2$ and window
width $P = 2$ at anchor $r = 0$, the first shifting-window step from
$y^0 = \mathcal{T}_{(G_{\mathrm{E}})}(1, 1)$ achieves
$\mathrm{conv}_{(G_{\mathrm{E}}), (F_{\mathrm{SE}}), 2, 2}(0, y^0) = 1 < P$. -/
theorem windowConvCount_planar_eq_one :
    windowConvCount (fun _ ↦ planarCoarseEuler) (fun _ ↦ planarFineSympEuler) 2 2 0
      (seqTraj (fun _ ↦ planarCoarseEuler) (1, 1)) = 1 := by
  have h1 : 1 ≤ windowConvCount (fun _ ↦ planarCoarseEuler) (fun _ ↦ planarFineSympEuler) 2 2 0
      (seqTraj (fun _ ↦ planarCoarseEuler) (1, 1)) :=
    one_le_windowConvCount (fun _ ↦ planarCoarseEuler) (fun _ ↦ planarFineSympEuler)
      (N := 2) (P := 2) (r := 0) (by omega) (by omega)
      (seqTraj (fun _ ↦ planarCoarseEuler) (1, 1))
  have hle : windowConvCount (fun _ ↦ planarCoarseEuler) (fun _ ↦ planarFineSympEuler) 2 2 0
      (seqTraj (fun _ ↦ planarCoarseEuler) (1, 1)) ≤ 2 := by
    simpa using windowConvCount_le (fun _ ↦ planarCoarseEuler) (fun _ ↦ planarFineSympEuler)
      2 (Nat.zero_le 2) (seqTraj (fun _ ↦ planarCoarseEuler) (1, 1))
  by_contra hne
  have h2 : 2 ≤ windowConvCount (fun _ ↦ planarCoarseEuler) (fun _ ↦ planarFineSympEuler) 2 2 0
      (seqTraj (fun _ ↦ planarCoarseEuler) (1, 1)) := by omega
  have hstep1 := eq_fine_of_lt_windowConvCount (fun _ ↦ planarCoarseEuler)
    (fun _ ↦ planarFineSympEuler) 2 2 0 (seqTraj (fun _ ↦ planarCoarseEuler) (1, 1))
    (j := 1) (by omega)
  rw [Nat.zero_add, windowUpdateSeq_eq_pararealStep_of_le _ _ le_rfl _ (by omega),
    windowUpdateSeq_eq_pararealStep_of_le _ _ le_rfl _ (by omega)] at hstep1
  simp only [pararealStep_succ, pararealStep_zero, seqTraj_succ, seqTraj_zero,
    planarCoarseEuler_apply, planarFineSympEuler_apply, Prod.mk_add_mk, Prod.mk_sub_mk,
    Prod.mk.injEq] at hstep1
  norm_num at hstep1

/-- After $k = 2$ shifting-window steps with $N = 2$ and $P = 2$ on $\mathbb{R} \times \mathbb{R}$,
the trajectory sequence of $s^{(2)}$ coincides with $\mathcal{T}_{(F_{\mathrm{SE}})}(1, 1)$ on
$\{0, 1, 2\}$. -/
theorem windowIter_two_planar_eq_seqTraj {n : ℕ} (hn : n ≤ 2) :
    (windowIter (fun _ ↦ planarCoarseEuler) (fun _ ↦ planarFineSympEuler) 2 2
        (0, seqTraj (fun _ ↦ planarCoarseEuler) (1, 1)) 2).2 n =
      seqTraj (fun _ ↦ planarFineSympEuler) (1, 1) n :=
  windowIter_zero_snd_eq_seqTraj _ _ (1, 1) (by omega) rfl le_rfl hn

end PlanarOscillatorInstantiation
