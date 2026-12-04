module

public import Mathlib.Analysis.Normed.Operator.NormedSpace
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import Mathlib.Topology.MetricSpace.Lipschitz

import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-!
# Daftardar--Gejji--Jafari Iterative Decomposition for Fixed-Point Equations

This module formalizes the Daftardar--Gejji--Jafari (DJM) iterative decomposition method for
operator fixed-point equations $u = g + L(u) + N(u)$ on an additive commutative group $E$, together
with its Picard equivalence for additive linear parts, quantitative geometric convergence and
uniqueness in real Banach spaces (both globally and on closed invariant sets and closed balls), the
quadratic three-term truncation error bound for $L = 0$, and concrete convergence, local
nonlinear, and boundary sharpness examples on $\mathbb{R}$.

## Main declarations

- `djmTriple`, `djmTerm`, `djmPartialSum`, `djmG`, `djmThreeTerm`: linear-time triple-state
  recurrence `(u_m, s_m, s_{m-1})` for the DJM decomposition, term sequence $u_m$, partial sums
  $s_m$, nonlinear increments $G_m$, and three-term approximation $s_2$, with `_def` and
  `@[simp, grind =]` evaluation APIs (`djmTriple_zero`, `djmTerm_zero`, `djmTerm_one`,
  `djmTerm_add_two`, `djmTerm_succ`, `djmG_zero`, `djmG_succ`, `djmPartialSum_zero`,
  `djmPartialSum_succ`).
- `djmPartialSum_eq_sum`, `sum_djmG_eq`, `djmPartialSum_succ_eq_picard`, `djmThreeTerm_zero`,
  `djmThreeTerm_eq_picard`, `djmTriple_eq_of_eqOn`: telescoping sum identities, the exact Picard
  equivalence $s_{m+1} = g + L(s_m) + N(s_m)$ whenever $L : E \to_+ E$ is additive, and congruence
  on invariant sets.
- `djmPartialSum_mem_of_mapsTo`, `djmPartialSum_mem_closedBall`,
  `norm_djmTerm_succ_le_of_lipschitzOn`, `norm_djmG_succ_le_of_lipschitzOn`,
  `tendsto_djm_of_lipschitzOn_of_isClosed`, `tendsto_djm_of_lipschitzOn`,
  `tendsto_djm_of_contraction`, `norm_sub_djmPartialSum_le_of_lipschitzOn`: geometric norm bounds,
  absolute summability of `djmTerm` and `djmG`, existence and uniqueness of fixed points
  $u^* = g + L(u^*) + N(u^*)$, and `HasSum (djmTerm L N g) uStar`, `HasSum (djmG L N g) (N uStar)`
  in real Banach spaces.
- `norm_sub_djmThreeTerm_le`, `norm_sub_djmThreeTerm_le_of_lipschitzWith`,
  `norm_sub_djmThreeTerm_le_of_lipschitzOn`, `norm_sub_djmThreeTerm_le_of_lipschitzOnWith`:
  quadratic three-term error bound $\|u^* - s_2\| \le q^2 \|u^* - g\|$ when $L = 0$.
- `hasSum_djmTerm_quarter_div`, `djmThreeTerm_quarter_div_error`,
  `hasSum_djmTerm_linear_plus_quarter_div`, `existsUnique_djm_sq_div_closedBall`,
  `not_summable_djmTerm_id`, `tendsto_djmPartialSum_id_atTop`, `not_summable_djmTerm_neg`:
  concrete convergence, local nonlinear, and boundary sharpness examples on $\mathbb{R}$.
-/

public section

section DjmAlgebraic

variable {E : Type*} [AddCommGroup E]

/-- Single linear-time triple state `(u_m, s_m, s_{m-1})` for the Daftardar--Gejji--Jafari (DJM)
iterative decomposition associated with `u = g + L u + N u` on an additive commutative group $E$,
initialized at `(g, g, g)` and advancing via $G_m = N(s_m) - N(s_{m-1})$ (with $G_0 = N(g)$),
$u_{m+1} = L(u_m) + G_m$, and $s_{m+1} = s_m + u_{m+1}$. -/
@[expose]
def djmTriple (L N : E → E) (g : E) : ℕ → E × E × E
  | 0 => (g, g, g)
  | m + 1 =>
    let (u, s, sPrev) := djmTriple L N g m
    let Gm := if m = 0 then N s else N s - N sPrev
    let uNext := L u + Gm
    (uNext, s + uNext, s)

/-- Base evaluation of `djmTriple` at $m = 0$. -/
@[simp, grind =]
lemma djmTriple_zero (L N : E → E) (g : E) :
    djmTriple L N g 0 = (g, g, g) :=
  rfl

/-- One-step recurrence unfolding `djmTriple L N g (m + 1)`. -/
lemma djmTriple_succ (L N : E → E) (g : E) (m : ℕ) :
    djmTriple L N g (m + 1) =
      let (u, s, sPrev) := djmTriple L N g m
      let Gm := if m = 0 then N s else N s - N sPrev
      let uNext := L u + Gm
      (uNext, s + uNext, s) :=
  rfl

/-- The $m$-th DJM decomposition term $u_m$, extracted as the first component of `djmTriple`. -/
@[expose]
def djmTerm (L N : E → E) (g : E) (m : ℕ) : E :=
  (djmTriple L N g m).1

/-- Definitional equality unfolding `djmTerm`. -/
lemma djmTerm_def (L N : E → E) (g : E) (m : ℕ) :
    djmTerm L N g m = (djmTriple L N g m).1 :=
  rfl

/-- The $m$-th DJM partial sum $s_m = \sum_{j=0}^{m} u_j$, extracted as the second component of
`djmTriple`. -/
@[expose]
def djmPartialSum (L N : E → E) (g : E) (m : ℕ) : E :=
  (djmTriple L N g m).2.1

/-- Definitional equality unfolding `djmPartialSum`. -/
lemma djmPartialSum_def (L N : E → E) (g : E) (m : ℕ) :
    djmPartialSum L N g m = (djmTriple L N g m).2.1 :=
  rfl

/-- The $m$-th DJM nonlinear increment $G_m$, defined by $G_0 = N(g)$ and
$G_m = N(s_m) - N(s_{m-1})$ for $m \ge 1$. -/
@[expose]
def djmG (L N : E → E) (g : E) (m : ℕ) : E :=
  if m = 0 then N g else N (djmPartialSum L N g m) - N (djmPartialSum L N g (m - 1))

/-- Definitional equality unfolding `djmG`. -/
lemma djmG_def (L N : E → E) (g : E) (m : ℕ) :
    djmG L N g m =
      if m = 0 then N g else N (djmPartialSum L N g m) - N (djmPartialSum L N g (m - 1)) :=
  rfl

/-- Three-term DJM approximation $s_2 = u_0 + u_1 + u_2$. -/
@[expose]
def djmThreeTerm (L N : E → E) (g : E) : E :=
  djmPartialSum L N g 2

/-- Definitional equality unfolding `djmThreeTerm`. -/
lemma djmThreeTerm_def (L N : E → E) (g : E) :
    djmThreeTerm L N g = djmPartialSum L N g 2 :=
  rfl

/-- The third component of `djmTriple L N g m` equals the previous partial sum
`djmPartialSum L N g (m - 1)` (agreeing with $g = s_0$ at $m = 0$). -/
lemma djmTriple_snd_snd (L N : E → E) (g : E) (m : ℕ) :
    (djmTriple L N g m).2.2 = djmPartialSum L N g (m - 1) := by
  cases m <;> rfl

/-- Initial DJM term $u_0 = g$. -/
@[simp, grind =]
lemma djmTerm_zero (L N : E → E) (g : E) :
    djmTerm L N g 0 = g :=
  rfl

/-- First-order DJM term $u_1 = L(g) + N(g)$. -/
@[simp, grind =]
lemma djmTerm_one (L N : E → E) (g : E) :
    djmTerm L N g 1 = L g + N g :=
  rfl

/-- Higher-order DJM term recurrence $u_{m+2} = L(u_{m+1}) + (N(s_{m+1}) - N(s_m))$. -/
@[simp, grind =]
lemma djmTerm_add_two (L N : E → E) (g : E) (m : ℕ) :
    djmTerm L N g (m + 2) =
      L (djmTerm L N g (m + 1)) +
        (N (djmPartialSum L N g (m + 1)) - N (djmPartialSum L N g m)) :=
  rfl

/-- Uniform successor recurrence $u_{m+1} = L(u_m) + G_m$ for all $m \in \mathbb{N}$. -/
lemma djmTerm_succ (L N : E → E) (g : E) (m : ℕ) :
    djmTerm L N g (m + 1) = L (djmTerm L N g m) + djmG L N g m := by
  cases m <;> rfl

/-- Initial nonlinear increment $G_0 = N(g)$. -/
@[simp, grind =]
lemma djmG_zero (L N : E → E) (g : E) :
    djmG L N g 0 = N g :=
  rfl

/-- Successor nonlinear increment $G_{m+1} = N(s_{m+1}) - N(s_m)$. -/
@[simp, grind =]
lemma djmG_succ (L N : E → E) (g : E) (m : ℕ) :
    djmG L N g (m + 1) = N (djmPartialSum L N g (m + 1)) - N (djmPartialSum L N g m) :=
  rfl

/-- Initial DJM partial sum $s_0 = g$. -/
@[simp, grind =]
lemma djmPartialSum_zero (L N : E → E) (g : E) :
    djmPartialSum L N g 0 = g :=
  rfl

/-- Successor DJM partial sum $s_{m+1} = s_m + u_{m+1}$. -/
@[simp, grind =]
lemma djmPartialSum_succ (L N : E → E) (g : E) (m : ℕ) :
    djmPartialSum L N g (m + 1) = djmPartialSum L N g m + djmTerm L N g (m + 1) :=
  rfl

/-- The $m$-th DJM partial sum equals the finite sum $\sum_{j=0}^{m} u_j$. -/
theorem djmPartialSum_eq_sum (L N : E → E) (g : E) (m : ℕ) :
    djmPartialSum L N g m = ∑ j ∈ Finset.range (m + 1), djmTerm L N g j := by
  induction m with
  | zero => simp
  | succ m ih => rw [djmPartialSum_succ, ih, ← Finset.sum_range_succ]

/-- Telescoping identity for the DJM nonlinear increments:
$\sum_{k=0}^{m} G_k = N(s_m)$. -/
theorem sum_djmG_eq (L N : E → E) (g : E) (m : ℕ) :
    ∑ k ∈ Finset.range (m + 1), djmG L N g k = N (djmPartialSum L N g m) := by
  induction m with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ, ih, djmG_succ, add_sub_cancel]

/-- Exact Picard equivalence: whenever $L : E \to_+ E$ is additive, the DJM partial sums satisfy
$s_{m+1} = g + L(s_m) + N(s_m)$ for all $m \in \mathbb{N}$. -/
theorem djmPartialSum_succ_eq_picard (L : E →+ E) (N : E → E) (g : E) (m : ℕ) :
    djmPartialSum L N g (m + 1) = g + L (djmPartialSum L N g m) + N (djmPartialSum L N g m) := by
  rw [djmPartialSum_eq_sum, Finset.sum_range_succ']
  simp_rw [djmTerm_succ]
  rw [Finset.sum_add_distrib, ← map_sum, ← djmPartialSum_eq_sum, sum_djmG_eq, djmTerm_zero]
  abel

/-- Three-term DJM approximation with $L = 0$: $s_2 = g + N(g + N(g))$. -/
@[simp, grind =]
theorem djmThreeTerm_zero (N : E → E) (g : E) :
    djmThreeTerm 0 N g = g + N (g + N g) := by
  have h1 : djmPartialSum (0 : E → E) N g 1 = g + N g := by
    rw [djmPartialSum_succ, djmPartialSum_zero, djmTerm_one, Pi.zero_apply, zero_add]
  have h2 := djmPartialSum_succ_eq_picard (0 : E →+ E) N g 1
  change djmPartialSum (0 : E → E) N g 2 =
      g + (0 : E →+ E) (djmPartialSum (0 : E → E) N g 1) +
        N (djmPartialSum (0 : E → E) N g 1) at h2
  rw [djmThreeTerm_def, h2, h1, AddMonoidHom.zero_apply, add_zero]

/-- Three-term DJM approximation when $L : E \to_+ E$ is additive:
$s_2 = g + L(g + L(g) + N(g)) + N(g + L(g) + N(g))$. -/
theorem djmThreeTerm_eq_picard (L : E →+ E) (N : E → E) (g : E) :
    djmThreeTerm L N g = g + L (g + (L g + N g)) + N (g + (L g + N g)) := by
  have h1 : djmPartialSum L N g 1 = g + (L g + N g) := by
    rw [djmPartialSum_succ, djmPartialSum_zero, djmTerm_one]
  rw [djmThreeTerm_def, djmPartialSum_succ_eq_picard L N g 1, h1]

/-- Invariance of DJM partial sums along any subset $s \subseteq E$ containing $g$ and closed
under $x \mapsto g + L(x) + N(x)$ when $L : E \to_+ E$ is additive. -/
theorem djmPartialSum_mem_of_mapsTo {L : E →+ E} {N : E → E} {g : E} {s : Set E}
    (hg : g ∈ s) (hMaps : ∀ x ∈ s, g + L x + N x ∈ s) (m : ℕ) :
    djmPartialSum L N g m ∈ s := by
  induction m with
  | zero => exact hg
  | succ m ih =>
    rw [djmPartialSum_succ_eq_picard]
    exact hMaps _ ih

/-- Congruence of `djmTriple` under equality of additive $L_1, L_2$ and `Set.EqOn N₁ N₂ s` on
an invariant set $s$ containing $g$. -/
theorem djmTriple_eq_of_eqOn {L₁ L₂ : E →+ E} {N₁ N₂ : E → E} {g : E} {s : Set E}
    (hg : g ∈ s) (hMaps : ∀ x ∈ s, g + L₁ x + N₁ x ∈ s)
    (hL : L₁ = L₂) (hN : Set.EqOn N₁ N₂ s) (m : ℕ) :
    djmTriple L₁ N₁ g m = djmTriple L₂ N₂ g m := by
  subst hL
  induction m with
  | zero => rfl
  | succ m ih =>
    have hs : djmPartialSum L₁ N₁ g m ∈ s := djmPartialSum_mem_of_mapsTo hg hMaps m
    have hsPrev : djmPartialSum L₁ N₁ g (m - 1) ∈ s := djmPartialSum_mem_of_mapsTo hg hMaps (m - 1)
    have h2 : (djmTriple L₁ N₁ g m).2.1 = djmPartialSum L₁ N₁ g m := rfl
    have h3 : (djmTriple L₁ N₁ g m).2.2 = djmPartialSum L₁ N₁ g (m - 1) :=
      djmTriple_snd_snd _ _ _ _
    rw [djmTriple_succ, djmTriple_succ]
    dsimp only
    rw [← ih, h2, h3, hN hs, hN hsPrev]

/-- Congruence of `djmTerm` under equality of additive $L_1, L_2$ and `Set.EqOn N₁ N₂ s` on an
invariant set $s$ containing $g$. -/
theorem djmTerm_eq_of_eqOn {L₁ L₂ : E →+ E} {N₁ N₂ : E → E} {g : E} {s : Set E}
    (hg : g ∈ s) (hMaps : ∀ x ∈ s, g + L₁ x + N₁ x ∈ s)
    (hL : L₁ = L₂) (hN : Set.EqOn N₁ N₂ s) (m : ℕ) :
    djmTerm L₁ N₁ g m = djmTerm L₂ N₂ g m :=
  congrArg Prod.fst (djmTriple_eq_of_eqOn hg hMaps hL hN m)

/-- Congruence of `djmPartialSum` under equality of additive $L_1, L_2$ and `Set.EqOn N₁ N₂ s` on
an invariant set $s$ containing $g$. -/
theorem djmPartialSum_eq_of_eqOn {L₁ L₂ : E →+ E} {N₁ N₂ : E → E} {g : E} {s : Set E}
    (hg : g ∈ s) (hMaps : ∀ x ∈ s, g + L₁ x + N₁ x ∈ s)
    (hL : L₁ = L₂) (hN : Set.EqOn N₁ N₂ s) (m : ℕ) :
    djmPartialSum L₁ N₁ g m = djmPartialSum L₂ N₂ g m :=
  congrArg (fun p : E × E × E ↦ p.2.1) (djmTriple_eq_of_eqOn hg hMaps hL hN m)

/-- Congruence of `djmG` under equality of additive $L_1, L_2$ and `Set.EqOn N₁ N₂ s` on an
invariant set $s$ containing $g$. -/
theorem djmG_eq_of_eqOn {L₁ L₂ : E →+ E} {N₁ N₂ : E → E} {g : E} {s : Set E}
    (hg : g ∈ s) (hMaps : ∀ x ∈ s, g + L₁ x + N₁ x ∈ s)
    (hL : L₁ = L₂) (hN : Set.EqOn N₁ N₂ s) (m : ℕ) :
    djmG L₁ N₁ g m = djmG L₂ N₂ g m := by
  cases m with
  | zero => simp [djmG_zero, hN hg]
  | succ k =>
    simp only [djmG_succ]
    have hsk := djmPartialSum_mem_of_mapsTo hg hMaps k
    have hsk1 := djmPartialSum_mem_of_mapsTo hg hMaps (k + 1)
    rw [← djmPartialSum_eq_of_eqOn hg hMaps hL hN (k + 1),
      ← djmPartialSum_eq_of_eqOn hg hMaps hL hN k, hN hsk1, hN hsk]

end DjmAlgebraic

section DjmThreeTermError

open scoped NNReal

variable {E : Type*} [SeminormedAddCommGroup E]

/-- Localized quadratic error bound for the three-term DJM approximation with $L = 0$: if
$u^* = g + N(u^*)$ and $N$ is $q$-Lipschitz ($q \ge 0$) on a set $s$ containing $g$, $g + N(g)$,
and $u^*$, then $\|u^* - s_2\| \le q^2 \|u^* - g\|$. -/
theorem norm_sub_djmThreeTerm_le_of_lipschitzOn {N : E → E} {s : Set E} {g uStar : E} {q : ℝ}
    (hq : 0 ≤ q) (hLip : ∀ x ∈ s, ∀ y ∈ s, ‖N x - N y‖ ≤ q * ‖x - y‖)
    (hg : g ∈ s) (hg1 : g + N g ∈ s) (hu : uStar ∈ s) (hFix : uStar = g + N uStar) :
    ‖uStar - djmThreeTerm 0 N g‖ ≤ q ^ 2 * ‖uStar - g‖ := by
  rw [djmThreeTerm_zero]
  have h1 : uStar - (g + N (g + N g)) = N uStar - N (g + N g) := by
    nth_rw 1 [hFix]
    abel
  have h2 : uStar - (g + N g) = N uStar - N g := by
    nth_rw 1 [hFix]
    abel
  calc
    ‖uStar - (g + N (g + N g))‖ = ‖N uStar - N (g + N g)‖ := by rw [h1]
    _ ≤ q * ‖uStar - (g + N g)‖ := hLip uStar hu (g + N g) hg1
    _ = q * ‖N uStar - N g‖ := by rw [h2]
    _ ≤ q * (q * ‖uStar - g‖) := mul_le_mul_of_nonneg_left (hLip uStar hu g hg) hq
    _ = q ^ 2 * ‖uStar - g‖ := by ring

/-- Global quadratic error bound for the three-term DJM approximation with $L = 0$: if
$u^* = g + N(u^*)$ and $N$ satisfies $\|N(x) - N(y)\| \le q \|x - y\|$ globally with $q \ge 0$,
then $\|u^* - s_2\| \le q^2 \|u^* - g\|$. -/
theorem norm_sub_djmThreeTerm_le {N : E → E} {g uStar : E} {q : ℝ} (hq : 0 ≤ q)
    (hLip : ∀ x y, ‖N x - N y‖ ≤ q * ‖x - y‖) (hFix : uStar = g + N uStar) :
    ‖uStar - djmThreeTerm 0 N g‖ ≤ q ^ 2 * ‖uStar - g‖ :=
  norm_sub_djmThreeTerm_le_of_lipschitzOn (s := Set.univ) hq (fun x _ y _ ↦ hLip x y)
    (Set.mem_univ _) (Set.mem_univ _) (Set.mem_univ _) hFix

/-- `LipschitzWith` specialization of `norm_sub_djmThreeTerm_le`. -/
theorem norm_sub_djmThreeTerm_le_of_lipschitzWith {N : E → E} {g uStar : E} {q : ℝ≥0}
    (hLip : LipschitzWith q N) (hFix : uStar = g + N uStar) :
    ‖uStar - djmThreeTerm 0 N g‖ ≤ (q : ℝ) ^ 2 * ‖uStar - g‖ :=
  norm_sub_djmThreeTerm_le q.coe_nonneg
    (fun x y ↦ by simpa [dist_eq_norm] using hLip.dist_le_mul x y) hFix

/-- `LipschitzOnWith` specialization of `norm_sub_djmThreeTerm_le_of_lipschitzOn`. -/
theorem norm_sub_djmThreeTerm_le_of_lipschitzOnWith {N : E → E} {s : Set E} {g uStar : E}
    {q : ℝ≥0} (hLip : LipschitzOnWith q N s) (hg : g ∈ s) (hg1 : g + N g ∈ s)
    (hu : uStar ∈ s) (hFix : uStar = g + N uStar) :
    ‖uStar - djmThreeTerm 0 N g‖ ≤ (q : ℝ) ^ 2 * ‖uStar - g‖ :=
  norm_sub_djmThreeTerm_le_of_lipschitzOn q.coe_nonneg
    (fun x hx y hy ↦ by simpa [dist_eq_norm] using hLip.dist_le_mul x hx y hy) hg hg1 hu hFix

end DjmThreeTermError

section DjmConvergence

open Filter Metric Topology
open scoped NNReal

/-- Closed-ball invariance of DJM partial sums: when $L : E \to_+ E$ is additive, $R \ge 0$, and
$x \mapsto g + L(x) + N(x)$ maps $\overline{B}(g, R)$ into itself, every `djmPartialSum L N g m`
lies in $\overline{B}(g, R)$. -/
theorem djmPartialSum_mem_closedBall {E : Type*} [SeminormedAddCommGroup E] {L : E →+ E}
    {N : E → E} {g : E} {R : ℝ} (hR : 0 ≤ R)
    (hMaps : ∀ x ∈ closedBall g R, g + L x + N x ∈ closedBall g R) (m : ℕ) :
    djmPartialSum L N g m ∈ closedBall g R :=
  djmPartialSum_mem_of_mapsTo (mem_closedBall_self hR) hMaps m

section NormedBounds

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Explicit geometric bound on DJM decomposition terms over any invariant set $s$ containing $g$
on which $N$ is $q$-Lipschitz:
$\|u_{m+1}\| \le (\|L\| + q)^m \|L(g) + N(g)\|$ for all $m \in \mathbb{N}$. -/
theorem norm_djmTerm_succ_le_of_lipschitzOn {L : E →L[ℝ] E} {N : E → E} {g : E} {s : Set E}
    {q : ℝ≥0} (hg : g ∈ s) (hMaps : ∀ x ∈ s, g + L x + N x ∈ s)
    (hLip : LipschitzOnWith q N s) (m : ℕ) :
    ‖djmTerm L N g (m + 1)‖ ≤ (‖L‖ + (q : ℝ)) ^ m * ‖L g + N g‖ := by
  have hκ_nn : 0 ≤ ‖L‖ + (q : ℝ) := add_nonneg (norm_nonneg L) q.coe_nonneg
  induction m with
  | zero => simp
  | succ m ih =>
    have hsm : djmPartialSum L N g m ∈ s :=
      djmPartialSum_mem_of_mapsTo (L := L.toAddMonoidHom) hg hMaps m
    have hsm1 : djmPartialSum L N g (m + 1) ∈ s :=
      djmPartialSum_mem_of_mapsTo (L := L.toAddMonoidHom) hg hMaps (m + 1)
    have hpic1 : djmPartialSum L N g (m + 2) =
        g + L (djmPartialSum L N g (m + 1)) + N (djmPartialSum L N g (m + 1)) :=
      djmPartialSum_succ_eq_picard L.toAddMonoidHom N g (m + 1)
    have hpic0 : djmPartialSum L N g (m + 1) =
        g + L (djmPartialSum L N g m) + N (djmPartialSum L N g m) :=
      djmPartialSum_succ_eq_picard L.toAddMonoidHom N g m
    have hTerm_eq : djmTerm L N g (m + 2) =
        L (djmPartialSum L N g (m + 1) - djmPartialSum L N g m) +
          (N (djmPartialSum L N g (m + 1)) - N (djmPartialSum L N g m)) := by
      have hsub : djmTerm L N g (m + 2) =
          djmPartialSum L N g (m + 2) - djmPartialSum L N g (m + 1) := by
        rw [djmPartialSum_succ]
        abel
      rw [hsub, hpic1, hpic0, map_sub]
      abel
    have hdiff_eq : djmPartialSum L N g (m + 1) - djmPartialSum L N g m =
        djmTerm L N g (m + 1) := by
      rw [djmPartialSum_succ]
      abel
    have hN_le :
        ‖N (djmPartialSum L N g (m + 1)) - N (djmPartialSum L N g m)‖ ≤
          (q : ℝ) * ‖djmTerm L N g (m + 1)‖ := by
      simpa [dist_eq_norm, hdiff_eq] using hLip.dist_le_mul _ hsm1 _ hsm
    have hL_le :
        ‖L (djmPartialSum L N g (m + 1) - djmPartialSum L N g m)‖ ≤
          ‖L‖ * ‖djmTerm L N g (m + 1)‖ := by
      rw [hdiff_eq]
      exact L.le_opNorm _
    calc
      ‖djmTerm L N g (m + 2)‖
        ≤ ‖L (djmPartialSum L N g (m + 1) - djmPartialSum L N g m)‖ +
            ‖N (djmPartialSum L N g (m + 1)) - N (djmPartialSum L N g m)‖ := by
          rw [hTerm_eq]
          exact norm_add_le _ _
      _ ≤ ‖L‖ * ‖djmTerm L N g (m + 1)‖ + (q : ℝ) * ‖djmTerm L N g (m + 1)‖ :=
          add_le_add hL_le hN_le
      _ = (‖L‖ + (q : ℝ)) * ‖djmTerm L N g (m + 1)‖ := by ring
      _ ≤ (‖L‖ + (q : ℝ)) * ((‖L‖ + (q : ℝ)) ^ m * ‖L g + N g‖) :=
          mul_le_mul_of_nonneg_left ih hκ_nn
      _ = (‖L‖ + (q : ℝ)) ^ (m + 1) * ‖L g + N g‖ := by rw [pow_succ']; ring

/-- Explicit geometric bound on DJM nonlinear increments over any invariant set $s$ containing $g$
on which $N$ is $q$-Lipschitz:
$\|G_{m+1}\| \le q (\|L\| + q)^m \|L(g) + N(g)\|$ for all $m \in \mathbb{N}$. -/
theorem norm_djmG_succ_le_of_lipschitzOn {L : E →L[ℝ] E} {N : E → E} {g : E} {s : Set E}
    {q : ℝ≥0} (hg : g ∈ s) (hMaps : ∀ x ∈ s, g + L x + N x ∈ s)
    (hLip : LipschitzOnWith q N s) (m : ℕ) :
    ‖djmG L N g (m + 1)‖ ≤ (q : ℝ) * (‖L‖ + (q : ℝ)) ^ m * ‖L g + N g‖ := by
  have hsm : djmPartialSum L N g m ∈ s :=
    djmPartialSum_mem_of_mapsTo (L := L.toAddMonoidHom) hg hMaps m
  have hsm1 : djmPartialSum L N g (m + 1) ∈ s :=
    djmPartialSum_mem_of_mapsTo (L := L.toAddMonoidHom) hg hMaps (m + 1)
  have hdiff_eq : djmPartialSum L N g (m + 1) - djmPartialSum L N g m =
      djmTerm L N g (m + 1) := by
    rw [djmPartialSum_succ]
    abel
  have hG_le : ‖djmG L N g (m + 1)‖ ≤ (q : ℝ) * ‖djmTerm L N g (m + 1)‖ := by
    rw [djmG_succ]
    simpa [dist_eq_norm, hdiff_eq] using hLip.dist_le_mul _ hsm1 _ hsm
  have hTerm := norm_djmTerm_succ_le_of_lipschitzOn hg hMaps hLip m
  calc
    ‖djmG L N g (m + 1)‖ ≤ (q : ℝ) * ‖djmTerm L N g (m + 1)‖ := hG_le
    _ ≤ (q : ℝ) * ((‖L‖ + (q : ℝ)) ^ m * ‖L g + N g‖) :=
        mul_le_mul_of_nonneg_left hTerm q.coe_nonneg
    _ = (q : ℝ) * (‖L‖ + (q : ℝ)) ^ m * ‖L g + N g‖ := by ring

/-- A priori geometric error estimate for DJM partial sums on an invariant set $s$:
if $u^* \in s$ solves $u^* = g + L(u^*) + N(u^*)$, $s$ is closed under $x \mapsto g + L(x) + N(x)$
and contains $g$, and $N$ is $q$-Lipschitz on $s$, then
$\|u^* - s_m\| \le (\|L\| + q)^m \|u^* - g\|$ for all $m \in \mathbb{N}$. -/
theorem norm_sub_djmPartialSum_le_of_lipschitzOn {L : E →L[ℝ] E} {N : E → E} {g uStar : E}
    {s : Set E} {q : ℝ≥0} (hg : g ∈ s) (hMaps : ∀ x ∈ s, g + L x + N x ∈ s)
    (hLip : LipschitzOnWith q N s) (hu : uStar ∈ s) (hFix : uStar = g + L uStar + N uStar)
    (m : ℕ) :
    ‖uStar - djmPartialSum L N g m‖ ≤ (‖L‖ + (q : ℝ)) ^ m * ‖uStar - g‖ := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hsm : djmPartialSum L N g m ∈ s :=
      djmPartialSum_mem_of_mapsTo (L := L.toAddMonoidHom) hg hMaps m
    have hpic : djmPartialSum L N g (m + 1) =
        g + L (djmPartialSum L N g m) + N (djmPartialSum L N g m) :=
      djmPartialSum_succ_eq_picard L.toAddMonoidHom N g m
    have hdiff : uStar - djmPartialSum L N g (m + 1) =
        L (uStar - djmPartialSum L N g m) + (N uStar - N (djmPartialSum L N g m)) := by
      rw [hpic]
      nth_rw 1 [hFix]
      rw [map_sub]
      abel
    have hN_le :
        ‖N uStar - N (djmPartialSum L N g m)‖ ≤
          (q : ℝ) * ‖uStar - djmPartialSum L N g m‖ := by
      simpa [dist_eq_norm] using hLip.dist_le_mul uStar hu _ hsm
    have hκ_nn : 0 ≤ ‖L‖ + (q : ℝ) := add_nonneg (norm_nonneg L) q.coe_nonneg
    calc
      ‖uStar - djmPartialSum L N g (m + 1)‖
        = ‖L (uStar - djmPartialSum L N g m) + (N uStar - N (djmPartialSum L N g m))‖ := by
          rw [hdiff]
      _ ≤ ‖L (uStar - djmPartialSum L N g m)‖ + ‖N uStar - N (djmPartialSum L N g m)‖ :=
          norm_add_le _ _
      _ ≤ ‖L‖ * ‖uStar - djmPartialSum L N g m‖ + (q : ℝ) * ‖uStar - djmPartialSum L N g m‖ :=
          add_le_add (L.le_opNorm _) hN_le
      _ = (‖L‖ + (q : ℝ)) * ‖uStar - djmPartialSum L N g m‖ := by ring
      _ ≤ (‖L‖ + (q : ℝ)) * ((‖L‖ + (q : ℝ)) ^ m * ‖uStar - g‖) :=
          mul_le_mul_of_nonneg_left ih hκ_nn
      _ = (‖L‖ + (q : ℝ)) ^ (m + 1) * ‖uStar - g‖ := by rw [pow_succ']; ring

end NormedBounds

section BanachConvergence

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- Convergence, absolute summability, geometric term bounds, and fixed-point uniqueness for the
DJM decomposition on any closed invariant set $s \subseteq E$ in a real Banach space. -/
theorem tendsto_djm_of_lipschitzOn_of_isClosed {L : E →L[ℝ] E} {N : E → E} {g : E} {s : Set E}
    {q : ℝ≥0} (hs : IsClosed s) (hg : g ∈ s) (hMaps : ∀ x ∈ s, g + L x + N x ∈ s)
    (hLip : LipschitzOnWith q N s) (hContr : ‖L‖ + (q : ℝ) < 1) :
    (∀ m : ℕ, ‖djmTerm L N g (m + 1)‖ ≤ (‖L‖ + (q : ℝ)) ^ m * ‖L g + N g‖) ∧
    (∀ m : ℕ, ‖djmG L N g (m + 1)‖ ≤ (q : ℝ) * (‖L‖ + (q : ℝ)) ^ m * ‖L g + N g‖) ∧
    Summable (fun m ↦ ‖djmTerm L N g m‖) ∧
    Summable (fun m ↦ ‖djmG L N g m‖) ∧
    ∃ uStar ∈ s,
      uStar = g + L uStar + N uStar ∧
      (∀ v ∈ s, v = g + L v + N v → v = uStar) ∧
      HasSum (djmTerm L N g) uStar ∧
      HasSum (djmG L N g) (N uStar) := by
  have hκ_nn : 0 ≤ ‖L‖ + (q : ℝ) := add_nonneg (norm_nonneg L) q.coe_nonneg
  have hTermBound := norm_djmTerm_succ_le_of_lipschitzOn hg hMaps hLip
  have hGBound := norm_djmG_succ_le_of_lipschitzOn hg hMaps hLip
  have hGeom : Summable (fun m : ℕ ↦ (‖L‖ + (q : ℝ)) ^ m) :=
    summable_geometric_of_lt_one hκ_nn hContr
  have hSumTermNorm : Summable (fun m ↦ ‖djmTerm L N g m‖) := by
    rw [← summable_nat_add_iff 1]
    exact Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hTermBound (hGeom.mul_right _)
  have hSumGNorm : Summable (fun m ↦ ‖djmG L N g m‖) := by
    rw [← summable_nat_add_iff 1]
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hGBound ?_
    simpa [mul_assoc] using (hGeom.mul_right ‖L g + N g‖).mul_left (q : ℝ)
  have hSumTerm : Summable (djmTerm L N g) := hSumTermNorm.of_norm
  have hSumG : Summable (djmG L N g) := hSumGNorm.of_norm
  let uStar : E := ∑' m, djmTerm L N g m
  have hHasSumTerm : HasSum (djmTerm L N g) uStar := hSumTerm.hasSum
  have hPartialLim : Tendsto (djmPartialSum L N g) atTop (𝓝 uStar) := by
    have hNat := hHasSumTerm.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
    exact hNat.congr fun m ↦ (djmPartialSum_eq_sum L N g m).symm
  have hMemSeq : ∀ m : ℕ, djmPartialSum L N g m ∈ s :=
    djmPartialSum_mem_of_mapsTo (L := L.toAddMonoidHom) hg hMaps
  have huStar_mem : uStar ∈ s := hs.mem_of_tendsto hPartialLim (Eventually.of_forall hMemSeq)
  have hPartialWithin : Tendsto (djmPartialSum L N g) atTop (𝓝[s] uStar) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hPartialLim
      (Eventually.of_forall hMemSeq)
  have hN_lim : Tendsto (fun m ↦ N (djmPartialSum L N g m)) atTop (𝓝 (N uStar)) :=
    (hLip.continuousOn uStar huStar_mem).tendsto.comp hPartialWithin
  have hL_lim : Tendsto (fun m ↦ L (djmPartialSum L N g m)) atTop (𝓝 (L uStar)) :=
    (L.continuous.tendsto uStar).comp hPartialLim
  have hPicard_lim :
      Tendsto (fun m ↦ djmPartialSum L N g (m + 1)) atTop (𝓝 (g + L uStar + N uStar)) := by
    have hRHS :
        Tendsto (fun m ↦ g + L (djmPartialSum L N g m) + N (djmPartialSum L N g m))
          atTop (𝓝 (g + L uStar + N uStar)) :=
      (tendsto_const_nhds.add hL_lim).add hN_lim
    exact hRHS.congr fun m ↦ (djmPartialSum_succ_eq_picard L.toAddMonoidHom N g m).symm
  have huStar_fix : uStar = g + L uStar + N uStar :=
    tendsto_nhds_unique (hPartialLim.comp (tendsto_add_atTop_nat 1)) hPicard_lim
  have hUniq : ∀ v ∈ s, v = g + L v + N v → v = uStar := by
    intro v hv hvFix
    have hdiff : v - uStar = L (v - uStar) + (N v - N uStar) := by
      nth_rw 1 [hvFix, huStar_fix]
      rw [map_sub]
      abel
    have hN_le : ‖N v - N uStar‖ ≤ (q : ℝ) * ‖v - uStar‖ := by
      simpa [dist_eq_norm] using hLip.dist_le_mul v hv uStar huStar_mem
    have hle : ‖v - uStar‖ ≤ (‖L‖ + (q : ℝ)) * ‖v - uStar‖ := by
      calc
        ‖v - uStar‖ = ‖L (v - uStar) + (N v - N uStar)‖ := congrArg norm hdiff
        _ ≤ ‖L (v - uStar)‖ + ‖N v - N uStar‖ := norm_add_le _ _
        _ ≤ ‖L‖ * ‖v - uStar‖ + (q : ℝ) * ‖v - uStar‖ := add_le_add (L.le_opNorm _) hN_le
        _ = (‖L‖ + (q : ℝ)) * ‖v - uStar‖ := by ring
    have hzero : ‖v - uStar‖ = 0 := by nlinarith [norm_nonneg (v - uStar)]
    exact sub_eq_zero.mp (norm_eq_zero.mp hzero)
  have hHasSumG : HasSum (djmG L N g) (N uStar) := by
    have hG_lim : Tendsto (fun m ↦ N (djmPartialSum L N g m)) atTop (𝓝 (∑' k, djmG L N g k)) :=
      (hSumG.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)).congr fun m ↦
        sum_djmG_eq L N g m
    have htsum_eq : (∑' k, djmG L N g k) = N uStar := tendsto_nhds_unique hG_lim hN_lim
    rw [← htsum_eq]
    exact hSumG.hasSum
  exact ⟨hTermBound, hGBound, hSumTermNorm, hSumGNorm,
    uStar, huStar_mem, huStar_fix, hUniq, hHasSumTerm, hHasSumG⟩

/-- Local closed-ball DJM convergence theorem in a real Banach space: if $R \ge 0$,
$x \mapsto g + L(x) + N(x)$ maps $\overline{B}(g, R)$ into itself, $N$ is $q$-Lipschitz on
$\overline{B}(g, R)$, and $\|L\| + q < 1$, then `djmTerm` and `djmG` are absolutely summable with
explicit geometric bounds and converge in sum to the unique fixed point
$u^* \in \overline{B}(g, R)$ satisfying $u^* = g + L(u^*) + N(u^*)$ and $N(u^*)$, respectively. -/
theorem tendsto_djm_of_lipschitzOn {L : E →L[ℝ] E} {N : E → E} {g : E} {R : ℝ} {q : ℝ≥0}
    (hR : 0 ≤ R) (hMaps : ∀ x ∈ closedBall g R, g + L x + N x ∈ closedBall g R)
    (hLip : LipschitzOnWith q N (closedBall g R)) (hContr : ‖L‖ + (q : ℝ) < 1) :
    (∀ m : ℕ, ‖djmTerm L N g (m + 1)‖ ≤ (‖L‖ + (q : ℝ)) ^ m * ‖L g + N g‖) ∧
    (∀ m : ℕ, ‖djmG L N g (m + 1)‖ ≤ (q : ℝ) * (‖L‖ + (q : ℝ)) ^ m * ‖L g + N g‖) ∧
    Summable (fun m ↦ ‖djmTerm L N g m‖) ∧
    Summable (fun m ↦ ‖djmG L N g m‖) ∧
    ∃ uStar ∈ closedBall g R,
      uStar = g + L uStar + N uStar ∧
      (∀ v ∈ closedBall g R, v = g + L v + N v → v = uStar) ∧
      HasSum (djmTerm L N g) uStar ∧
      HasSum (djmG L N g) (N uStar) :=
  tendsto_djm_of_lipschitzOn_of_isClosed isClosed_closedBall (mem_closedBall_self hR)
    hMaps hLip hContr

/-- Global DJM convergence theorem in a real Banach space: if $L : E \to_L E$, $N$ is globally
$q$-Lipschitz, and $\|L\| + q < 1$, then `djmTerm` and `djmG` are absolutely summable with
explicit geometric bounds, there exists a unique fixed point $u^* \in E$ satisfying
$u^* = g + L(u^*) + N(u^*)$, `HasSum (djmTerm L N g) uStar`, and
`HasSum (djmG L N g) (N uStar)`. -/
theorem tendsto_djm_of_contraction {L : E →L[ℝ] E} {N : E → E} (g : E) {q : ℝ≥0}
    (hLip : LipschitzWith q N) (hContr : ‖L‖ + (q : ℝ) < 1) :
    (∀ m : ℕ, ‖djmTerm L N g (m + 1)‖ ≤ (‖L‖ + (q : ℝ)) ^ m * ‖L g + N g‖) ∧
    (∀ m : ℕ, ‖djmG L N g (m + 1)‖ ≤ (q : ℝ) * (‖L‖ + (q : ℝ)) ^ m * ‖L g + N g‖) ∧
    Summable (fun m ↦ ‖djmTerm L N g m‖) ∧
    Summable (fun m ↦ ‖djmG L N g m‖) ∧
    ∃ uStar : E,
      uStar = g + L uStar + N uStar ∧
      (∀ v : E, v = g + L v + N v → v = uStar) ∧
      HasSum (djmTerm L N g) uStar ∧
      HasSum (djmG L N g) (N uStar) := by
  obtain ⟨hTB, hGB, hST, hSG, uStar, -, hFix, hUniq, hHT, hHG⟩ :=
    tendsto_djm_of_lipschitzOn_of_isClosed (s := Set.univ) isClosed_univ (Set.mem_univ g)
      (fun _ _ ↦ Set.mem_univ _) hLip.lipschitzOnWith hContr
  exact ⟨hTB, hGB, hST, hSG, uStar, hFix, fun v hv ↦ hUniq v (Set.mem_univ v) hv, hHT, hHG⟩

end BanachConvergence

end DjmConvergence

section DjmExamples

open Filter Metric Topology
open scoped NNReal

/-- The map $N(x) = x / 4$ is $(1/4)$-Lipschitz on $\mathbb{R}$. -/
lemma lipschitzWith_quarter_div : LipschitzWith (1 / 4 : ℝ≥0) (fun x : ℝ ↦ x / 4) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [Real.dist_eq, Real.dist_eq]
  change |x / 4 - y / 4| ≤ (1 / 4 : ℝ) * |x - y|
  rw [show x / 4 - y / 4 = (1 / 4 : ℝ) * (x - y) by ring, abs_mul,
    abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4)]

/-- Closed-form DJM partial sums for $L = 0$, $N(x) = x / 4$, $g = 3$:
$s_m = 4 - (1/4)^m$. -/
lemma djmPartialSum_quarter_div_eq (m : ℕ) :
    djmPartialSum 0 (fun x : ℝ ↦ x / 4) 3 m = 4 - (1 / 4 : ℝ) ^ m := by
  induction m with
  | zero => norm_num
  | succ m ih =>
    have hpic := djmPartialSum_succ_eq_picard (0 : ℝ →+ ℝ) (fun x : ℝ ↦ x / 4) 3 m
    change djmPartialSum 0 (fun x : ℝ ↦ x / 4) 3 (m + 1) =
        3 + 0 + djmPartialSum 0 (fun x : ℝ ↦ x / 4) 3 m / 4 at hpic
    rw [hpic, ih]
    rw [pow_succ']
    ring

/-- Closed-form DJM terms for $L = 0$, $N(x) = x / 4$, $g = 3$:
$u_m = 3 (1/4)^m$. -/
lemma djmTerm_quarter_div_eq (m : ℕ) :
    djmTerm 0 (fun x : ℝ ↦ x / 4) 3 m = 3 * (1 / 4 : ℝ) ^ m := by
  cases m with
  | zero => norm_num
  | succ m =>
    have hsub : djmTerm 0 (fun x : ℝ ↦ x / 4) 3 (m + 1) =
        djmPartialSum 0 (fun x : ℝ ↦ x / 4) 3 (m + 1) -
          djmPartialSum 0 (fun x : ℝ ↦ x / 4) 3 m := by
      rw [djmPartialSum_succ]
      abel
    rw [hsub, djmPartialSum_quarter_div_eq (m + 1), djmPartialSum_quarter_div_eq m, pow_succ']
    ring

/-- Convergence example on $\mathbb{R}$: for $L = 0$, $N(x) = x / 4$, and $g = 3$,
`tendsto_djm_of_contraction` certifies `HasSum (djmTerm 0 (fun x ↦ x / 4) 3) 4`. -/
theorem hasSum_djmTerm_quarter_div :
    HasSum (djmTerm (0 : ℝ →L[ℝ] ℝ) (fun x : ℝ ↦ x / 4) 3) 4 := by
  have hContr : ‖(0 : ℝ →L[ℝ] ℝ)‖ + ((1 / 4 : ℝ≥0) : ℝ) < 1 := by norm_num
  obtain ⟨_, _, _, _, uStar, hFix, hUniq, hHas, _⟩ :=
    tendsto_djm_of_contraction (L := (0 : ℝ →L[ℝ] ℝ)) 3 lipschitzWith_quarter_div hContr
  have h4 : (4 : ℝ) = 3 + (0 : ℝ →L[ℝ] ℝ) 4 + 4 / 4 := by norm_num
  have hu : uStar = 4 := (hUniq 4 h4).symm
  simpa [hu] using hHas

/-- Nonlinear-series example on $\mathbb{R}$: for $L = 0$, $N(x) = x / 4$, and $g = 3$,
`HasSum (djmG 0 (fun x ↦ x / 4) 3) 1`. -/
theorem hasSum_djmG_quarter_div :
    HasSum (djmG (0 : ℝ →L[ℝ] ℝ) (fun x : ℝ ↦ x / 4) 3) 1 := by
  have hContr : ‖(0 : ℝ →L[ℝ] ℝ)‖ + ((1 / 4 : ℝ≥0) : ℝ) < 1 := by norm_num
  obtain ⟨_, _, _, _, uStar, _, hUniq, _, hHasG⟩ :=
    tendsto_djm_of_contraction (L := (0 : ℝ →L[ℝ] ℝ)) 3 lipschitzWith_quarter_div hContr
  have h4 : (4 : ℝ) = 3 + (0 : ℝ →L[ℝ] ℝ) 4 + 4 / 4 := by norm_num
  have hu : uStar = 4 := (hUniq 4 h4).symm
  simpa [hu] using hHasG

/-- Three-term evaluation for $L = 0$, $N(x) = x / 4$, $g = 3$: $s_2 = 63 / 16$. -/
lemma djmThreeTerm_quarter_div_eq :
    djmThreeTerm 0 (fun x : ℝ ↦ x / 4) (3 : ℝ) = 63 / 16 := by
  rw [djmThreeTerm_zero]
  norm_num

/-- Exact equality saturation in `norm_sub_djmThreeTerm_le` for $N(x) = x / 4$, $g = 3$,
$u^* = 4$, and $q = 1 / 4$: $\|4 - s_2\| = (1/4)^2 \|4 - 3\| = 1/16$. -/
theorem djmThreeTerm_quarter_div_error :
    ‖(4 : ℝ) - djmThreeTerm 0 (fun x : ℝ ↦ x / 4) 3‖ =
      (1 / 4 : ℝ) ^ 2 * ‖(4 : ℝ) - 3‖ := by
  rw [djmThreeTerm_quarter_div_eq, Real.norm_eq_abs, Real.norm_eq_abs]
  norm_num

/-- Mixed linear-plus-nonlinear example on $\mathbb{R}$: for $L(x) = x / 2$,
$N(x) = x / 4$, and $g = 1$ ($\|L\| + q = 3/4 < 1$), `djmTerm L N 1` sums to $4$. -/
theorem hasSum_djmTerm_linear_plus_quarter_div :
    HasSum (djmTerm ((1 / 2 : ℝ) • ContinuousLinearMap.id ℝ ℝ) (fun x : ℝ ↦ x / 4) 1) 4 := by
  let L : ℝ →L[ℝ] ℝ := (1 / 2 : ℝ) • ContinuousLinearMap.id ℝ ℝ
  have hL : ‖L‖ = 1 / 2 := by
    rw [norm_smul, ContinuousLinearMap.norm_id, mul_one, Real.norm_eq_abs,
      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  have hContr : ‖L‖ + ((1 / 4 : ℝ≥0) : ℝ) < 1 := by
    rw [hL]
    norm_num
  obtain ⟨_, _, _, _, uStar, _, hUniq, hHas, _⟩ :=
    tendsto_djm_of_contraction (L := L) 1 lipschitzWith_quarter_div hContr
  have h4 : (4 : ℝ) = 1 + L 4 + 4 / 4 := by
    simp only [L, smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul]
    norm_num
  have hu : uStar = 4 := (hUniq 4 h4).symm
  rw [hu] at hHas
  exact hHas

/-- Local closed-ball nonlinear example on $\mathbb{R}$: $N(x) = x^2 / 4$ is not globally
Lipschitz on $\mathbb{R}$, yet satisfies the hypotheses of `tendsto_djm_of_lipschitzOn` on
$\overline{B}(1/4, 1/2)$ with $L = 0$, $q = 3/8 < 1$, yielding a unique fixed point in
$\overline{B}(1/4, 1/2)$ and convergent DJM series. -/
theorem existsUnique_djm_sq_div_closedBall :
    (¬ ∃ q : ℝ≥0, LipschitzWith q (fun x : ℝ ↦ x ^ 2 / 4)) ∧
    ∃ uStar ∈ closedBall (1 / 4 : ℝ) (1 / 2),
      uStar = 1 / 4 + uStar ^ 2 / 4 ∧
      (∀ v ∈ closedBall (1 / 4 : ℝ) (1 / 2), v = 1 / 4 + v ^ 2 / 4 → v = uStar) ∧
      HasSum (djmTerm (0 : ℝ →L[ℝ] ℝ) (fun x : ℝ ↦ x ^ 2 / 4) (1 / 4)) uStar ∧
      HasSum (djmG (0 : ℝ →L[ℝ] ℝ) (fun x : ℝ ↦ x ^ 2 / 4) (1 / 4)) (uStar ^ 2 / 4) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨q, hq⟩
    have hdist := hq.dist_le_mul (4 * (q : ℝ) + 1) 0
    rw [Real.dist_eq, Real.dist_eq] at hdist
    have hpos : 0 ≤ 4 * (q : ℝ) + 1 := by positivity
    have hsq : (4 * (q : ℝ) + 1) ^ 2 / 4 ≤ (q : ℝ) * (4 * (q : ℝ) + 1) := by
      simpa [abs_of_nonneg hpos, abs_of_nonneg (by positivity : 0 ≤ (4 * (q : ℝ) + 1) ^ 2 / 4)]
        using hdist
    nlinarith [q.coe_nonneg]
  · have hMaps : ∀ x ∈ closedBall (1 / 4 : ℝ) (1 / 2),
        1 / 4 + (0 : ℝ →L[ℝ] ℝ) x + x ^ 2 / 4 ∈ closedBall (1 / 4 : ℝ) (1 / 2) := by
      intro x hx
      rw [mem_closedBall, Real.dist_eq] at hx ⊢
      have hx_bnd : |x| ≤ 3 / 4 := by
        have h := abs_le.mp hx
        exact abs_le.mpr ⟨by linarith, by linarith⟩
      have hx_sq : x ^ 2 ≤ 9 / 16 := by nlinarith [abs_le.mp hx_bnd]
      simp only [zero_apply, add_zero, add_sub_cancel_left]
      rw [abs_of_nonneg (by positivity)]
      linarith
    have hLip : LipschitzOnWith (3 / 8 : ℝ≥0) (fun x : ℝ ↦ x ^ 2 / 4)
        (closedBall (1 / 4 : ℝ) (1 / 2)) := by
      refine LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_
      rw [mem_closedBall, Real.dist_eq] at hx hy
      have hx_bnd : |x| ≤ 3 / 4 := by
        have h := abs_le.mp hx
        exact abs_le.mpr ⟨by linarith, by linarith⟩
      have hy_bnd : |y| ≤ 3 / 4 := by
        have h := abs_le.mp hy
        exact abs_le.mpr ⟨by linarith, by linarith⟩
      rw [Real.dist_eq, Real.dist_eq,
        show x ^ 2 / 4 - y ^ 2 / 4 = ((x + y) / 4) * (x - y) by ring, abs_mul]
      have hxy : |(x + y) / 4| ≤ (3 / 8 : ℝ) := by
        rw [abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4)]
        have htri : |x + y| ≤ 3 / 2 := (abs_add_le x y).trans (by linarith)
        linarith
      exact mul_le_mul_of_nonneg_right hxy (abs_nonneg _)
    have hContr : ‖(0 : ℝ →L[ℝ] ℝ)‖ + ((3 / 8 : ℝ≥0) : ℝ) < 1 := by norm_num
    obtain ⟨_, _, _, _, uStar, huMem, huFix, huUniq, hHas, hHasG⟩ :=
      tendsto_djm_of_lipschitzOn (by norm_num) hMaps hLip hContr
    exact ⟨uStar, huMem, by simpa using huFix,
      fun v hv hvf ↦ huUniq v hv (by simpa using hvf), hHas, hHasG⟩

/-- Closed-form partial sums for the sharpness boundary $L = 0$, $N(x) = x$, $g = 1$:
$s_m = m + 1$. -/
lemma djmPartialSum_id_eq (m : ℕ) :
    djmPartialSum 0 (fun x : ℝ ↦ x) 1 m = (m : ℝ) + 1 := by
  induction m with
  | zero => norm_num
  | succ m ih =>
    have hpic := djmPartialSum_succ_eq_picard (0 : ℝ →+ ℝ) (fun x : ℝ ↦ x) 1 m
    change djmPartialSum 0 (fun x : ℝ ↦ x) 1 (m + 1) =
        1 + 0 + djmPartialSum 0 (fun x : ℝ ↦ x) 1 m at hpic
    rw [hpic, ih]
    push_cast
    ring

/-- Closed-form DJM terms for the sharpness boundary $L = 0$, $N(x) = x$, $g = 1$:
$u_m = 1$ for all $m \in \mathbb{N}$. -/
lemma djmTerm_id_eq (m : ℕ) :
    djmTerm 0 (fun x : ℝ ↦ x) 1 m = 1 := by
  cases m with
  | zero => norm_num
  | succ m =>
    have hsub : djmTerm 0 (fun x : ℝ ↦ x) 1 (m + 1) =
        djmPartialSum 0 (fun x : ℝ ↦ x) 1 (m + 1) -
          djmPartialSum 0 (fun x : ℝ ↦ x) 1 m := by
      rw [djmPartialSum_succ]
      abel
    rw [hsub, djmPartialSum_id_eq (m + 1), djmPartialSum_id_eq m]
    push_cast
    ring

/-- Closed-form DJM nonlinear increments for $L = 0$, $N(x) = x$, $g = 1$:
$G_m = 1$ for all $m \in \mathbb{N}$. -/
lemma djmG_id_eq (m : ℕ) :
    djmG 0 (fun x : ℝ ↦ x) 1 m = 1 := by
  cases m with
  | zero => norm_num
  | succ m =>
    rw [djmG_succ, djmPartialSum_id_eq (m + 1), djmPartialSum_id_eq m]
    push_cast
    ring

/-- Boundary sharpness example on $\mathbb{R}$ ($N(x) = x$, $L = 0$, $g = 1$, $\|L\| + q = 1$):
`djmTerm` fails summability (and absolute summability). -/
theorem not_summable_djmTerm_id :
    ¬ Summable (fun m ↦ ‖djmTerm (0 : ℝ →L[ℝ] ℝ) (fun x : ℝ ↦ x) 1 m‖) := by
  intro hsum
  have ht := hsum.tendsto_atTop_zero
  have h1 : Tendsto (fun _ : ℕ ↦ (1 : ℝ)) atTop (𝓝 0) :=
    ht.congr fun m ↦ by change ‖djmTerm 0 (fun x : ℝ ↦ x) 1 m‖ = 1; simp [djmTerm_id_eq]
  have hne : (1 : ℝ) = 0 := tendsto_nhds_unique tendsto_const_nhds h1
  norm_num at hne

/-- Boundary sharpness example on $\mathbb{R}$ ($N(x) = x$, $L = 0$, $g = 1$, $\|L\| + q = 1$):
`djmG` fails summability (and absolute summability). -/
theorem not_summable_djmG_id :
    ¬ Summable (fun m ↦ ‖djmG (0 : ℝ →L[ℝ] ℝ) (fun x : ℝ ↦ x) 1 m‖) := by
  intro hsum
  have ht := hsum.tendsto_atTop_zero
  have h1 : Tendsto (fun _ : ℕ ↦ (1 : ℝ)) atTop (𝓝 0) :=
    ht.congr fun m ↦ by change ‖djmG 0 (fun x : ℝ ↦ x) 1 m‖ = 1; simp [djmG_id_eq]
  have hne : (1 : ℝ) = 0 := tendsto_nhds_unique tendsto_const_nhds h1
  norm_num at hne

/-- Boundary sharpness example on $\mathbb{R}$: for $L = 0$, $N(x) = x$, $g = 1$, the DJM partial
sums diverge to $+\infty$. -/
theorem tendsto_djmPartialSum_id_atTop :
    Tendsto (djmPartialSum 0 (fun x : ℝ ↦ x) 1) atTop atTop := by
  have hcast : Tendsto (fun m : ℕ ↦ (m : ℝ) + 1) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  exact hcast.congr fun m ↦ (djmPartialSum_id_eq m).symm

/-- For $L = 0$, $N(x) = x$, $g = 1$ ($\|L\| + q = 1$), the fixed-point equation
$u = 1 + L(u) + N(u)$ has no solution in $\mathbb{R}$. -/
theorem not_exists_fixedPt_id :
    ¬ ∃ uStar : ℝ, uStar = 1 + (0 : ℝ →L[ℝ] ℝ) uStar + uStar := by
  rintro ⟨u, hu⟩
  simp only [zero_apply, add_zero] at hu
  linarith

/-- For $L = 0$, $N(x) = x$, $g = 1$, the DJM series has no sum in $\mathbb{R}$. -/
theorem not_exists_hasSum_djmTerm_id :
    ¬ ∃ uStar : ℝ, HasSum (djmTerm (0 : ℝ →L[ℝ] ℝ) (fun x : ℝ ↦ x) 1) uStar := by
  rintro ⟨uStar, hHas⟩
  have ht := hHas.summable.tendsto_atTop_zero
  have h1 : Tendsto (fun _ : ℕ ↦ (1 : ℝ)) atTop (𝓝 0) :=
    ht.congr fun m ↦ by change djmTerm 0 (fun x : ℝ ↦ x) 1 m = 1; exact djmTerm_id_eq m
  have hne : (1 : ℝ) = 0 := tendsto_nhds_unique tendsto_const_nhds h1
  norm_num at hne

/-- Closed-form DJM terms for the oscillatory sharpness boundary $L = 0$, $N(x) = -x$, $g = 1$:
$u_0 = 1$ and $u_{m+1} = (-1)^{m+1}$. -/
lemma djmTerm_neg_eq :
    (djmTerm 0 (fun x : ℝ ↦ -x) 1 0 = 1) ∧
    (∀ m : ℕ, djmTerm 0 (fun x : ℝ ↦ -x) 1 (m + 1) = (-1 : ℝ) ^ (m + 1)) := by
  have hs : ∀ m : ℕ, djmPartialSum 0 (fun x : ℝ ↦ -x) 1 m = if Even m then 1 else 0 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have hpic := djmPartialSum_succ_eq_picard (0 : ℝ →+ ℝ) (fun x : ℝ ↦ -x) 1 m
      change djmPartialSum 0 (fun x : ℝ ↦ -x) 1 (m + 1) =
          1 + 0 + (-djmPartialSum 0 (fun x : ℝ ↦ -x) 1 m) at hpic
      rw [hpic, ih]
      by_cases hm : Even m
      · have hm1 : ¬ Even (m + 1) := by rw [Nat.even_add_one]; exact not_not.mpr hm
        simp [hm, hm1]
      · have hm1 : Even (m + 1) := by rw [Nat.even_add_one]; exact hm
        simp [hm, hm1]
  refine ⟨rfl, fun m ↦ ?_⟩
  have hsub : djmTerm 0 (fun x : ℝ ↦ -x) 1 (m + 1) =
      djmPartialSum 0 (fun x : ℝ ↦ -x) 1 (m + 1) -
        djmPartialSum 0 (fun x : ℝ ↦ -x) 1 m := by
    rw [djmPartialSum_succ]
    abel
  rw [hsub, hs (m + 1), hs m]
  by_cases hm : Even m
  · have hm1 : ¬ Even (m + 1) := by rw [Nat.even_add_one]; exact not_not.mpr hm
    simp [hm, hm1, hm.neg_one_pow, pow_succ]
  · have hm1 : Even (m + 1) := by rw [Nat.even_add_one]; exact hm
    simp [hm, hm1, hm1.neg_one_pow]

private lemma djmTerm_neg_norm_eq (m : ℕ) :
    ‖djmTerm (0 : ℝ →L[ℝ] ℝ) (fun x : ℝ ↦ -x) 1 m‖ = 1 := by
  have hcoe : (⇑(0 : ℝ →L[ℝ] ℝ)) = (0 : ℝ → ℝ) := rfl
  rw [hcoe]
  cases m with
  | zero => simp
  | succ m =>
    rw [djmTerm_neg_eq.2 m, Real.norm_eq_abs, abs_pow, abs_neg, abs_one, one_pow]

/-- Oscillatory sharpness example on $\mathbb{R}$ ($N(x) = -x$, $L = 0$, $g = 1$,
$\|L\| + q = 1$): even though $u^* = 1/2$ is a unique fixed point of $u = 1 - u$, `djmTerm`
still fails summability. -/
theorem not_summable_djmTerm_neg :
    ((1 / 2 : ℝ) = 1 + (0 : ℝ →L[ℝ] ℝ) (1 / 2) + (-(1 / 2))) ∧
    ¬ Summable (fun m ↦ ‖djmTerm (0 : ℝ →L[ℝ] ℝ) (fun x : ℝ ↦ -x) 1 m‖) := by
  refine ⟨by norm_num, fun hsum ↦ ?_⟩
  have h1 : Tendsto (fun _ : ℕ ↦ (1 : ℝ)) atTop (𝓝 0) :=
    hsum.tendsto_atTop_zero.congr djmTerm_neg_norm_eq
  have hne : (1 : ℝ) = 0 := tendsto_nhds_unique tendsto_const_nhds h1
  norm_num at hne

/-- For $L = 0$, $N(x) = -x$, $g = 1$, the DJM series has no sum in $\mathbb{R}$. -/
theorem not_exists_hasSum_djmTerm_neg :
    ¬ ∃ uStar : ℝ, HasSum (djmTerm (0 : ℝ →L[ℝ] ℝ) (fun x : ℝ ↦ -x) 1) uStar := by
  rintro ⟨uStar, hHas⟩
  have ht : Tendsto (fun m ↦ ‖djmTerm (0 : ℝ →L[ℝ] ℝ) (fun x : ℝ ↦ -x) 1 m‖) atTop (𝓝 0) := by
    simpa only [norm_zero] using hHas.summable.tendsto_atTop_zero.norm
  have h1 : Tendsto (fun _ : ℕ ↦ (1 : ℝ)) atTop (𝓝 0) := ht.congr djmTerm_neg_norm_eq
  have hne : (1 : ℝ) = 0 := tendsto_nhds_unique tendsto_const_nhds h1
  norm_num at hne

end DjmExamples
