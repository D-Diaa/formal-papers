module

public import PaperLib.NumericalAnalysis.TimeIntegration.Parareal
public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Analysis.Normed.Module.Basic

import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Data.Nat.Factorial.Basic

/-!
# Nonlinear Parareal Convergence and Superlinear Error Bounds

This module establishes the Gander–Vandewalle superlinear convergence error bound for the
parareal predictor–corrector iteration with autonomous fine and coarse propagators $F, G : E \to E$
on a normed commutative additive group $E$:
1. **Domain-restricted Gander–Vandewalle error bound (`norm_pararealIter_sub_seqTraj_le_on`)**:
   when the fine sequential trajectory $\mathcal{T}_F(x_0)(n)$ and the parareal iterates $y^i_n$
   starting from $y^0 = \mathcal{T}_G(x_0)$ remain in a subset $S \subseteq E$ on which the local
   truncation defect satisfies $\|F(x) - G(x)\| \le \alpha \Delta t^{p+1}$, the defect difference
   $F - G$ is $(\gamma \Delta t^{p+1})$-Lipschitz, and $G$ is $(1 + \beta \Delta t)$-Lipschitz, the
   error at sweep $i$ and time slice $n$ satisfies
   $$\|y^i_n - \mathcal{T}_F(x_0)(n)\| \le
     \frac{\alpha}{\gamma} \frac{(\gamma \Delta t^{p+1})^{i+1}}{(i + 1)!}
     (1 + \beta \Delta t)^{n - i - 1} \prod_{j=0}^{i} (n - j).$$
2. **Global Gander–Vandewalle error bound (`norm_pararealIter_sub_seqTraj_le_of_order`)**:
   specialization to $S = \mathrm{univ}$ for globally Lipschitz propagators on $E$.
3. **Special cases, sharpness, and localization**:
   exact-coarse vanishing (`parareal_error_bound_exact_coarse`), exact sharpness at sweep $i = 0$
   for constant-drift propagation on any normed space (`parareal_error_bound_shift_sharp`), and
   invariant-interval localization for forward Euler on expansive linear ODEs $u' = a u$
   (`parareal_error_bound_linear_growth_on`).

## Main declarations

- `NumericalAnalysis.norm_pararealIter_sub_seqTraj_le_on`: Gander–Vandewalle nonlinear parareal
  error bound on an invariant domain $S \subseteq E$.
- `NumericalAnalysis.norm_pararealIter_sub_seqTraj_le_of_order`: global Gander–Vandewalle
  nonlinear parareal error bound on $E$.
- `NumericalAnalysis.parareal_error_bound_exact_coarse`: exact zero error and zero upper bound
  when $G = F$.
- `NumericalAnalysis.parareal_error_bound_shift_sharp`: sharp constant-drift bound on any
  normed space achieving equality at sweep $i = 0$ for all $n \in \mathbb{N}$.
- `NumericalAnalysis.parareal_error_bound_linear_growth_on`: invariant-interval localization on
  $\mathbb{R}$ for forward Euler $F(x) = (1 + a \Delta t) x$ and $G(x) = x$.
-/

public section

namespace NumericalAnalysis

section FallingFactorialAlgebra

private noncomputable def gvBound (Δt : ℝ) (p : ℕ) (α β γ : ℝ) (i n : ℕ) : ℝ :=
  (α / γ) * ((γ * Δt ^ (p + 1)) ^ (i + 1) / ((i + 1).factorial : ℝ)) *
    (1 + β * Δt) ^ (n - i - 1) * ∏ j ∈ Finset.range (i + 1), ((n : ℝ) - j)

private lemma fallingProd_eq_zero_of_le {i n : ℕ} (hn : n ≤ i) :
    ∏ j ∈ Finset.range (i + 1), ((n : ℝ) - j) = 0 :=
  Finset.prod_eq_zero (Finset.mem_range.mpr (Nat.lt_succ_of_le hn)) (sub_self (n : ℝ))

private lemma gvBound_eq_zero_of_le (Δt : ℝ) (p : ℕ) (α β γ : ℝ) {i n : ℕ} (hn : n ≤ i) :
    gvBound Δt p α β γ i n = 0 := by
  simp [gvBound, fallingProd_eq_zero_of_le hn]

private lemma gvBound_zero_eq (Δt : ℝ) (p : ℕ) (α β : ℝ) {γ : ℝ} (hγ : 0 < γ) (n : ℕ) :
    gvBound Δt p α β γ 0 n = α * Δt ^ (p + 1) * (1 + β * Δt) ^ (n - 1) * (n : ℝ) := by
  unfold gvBound
  simp only [zero_add, pow_one, Nat.factorial_one, Nat.cast_one, div_one, Nat.sub_zero,
    Finset.range_one, Finset.prod_singleton, Nat.cast_zero, sub_zero]
  have hαγ : α / γ * (γ * Δt ^ (p + 1)) = α * Δt ^ (p + 1) := by
    field_simp [hγ.ne']
  rw [hαγ]

private lemma fallingProd_pascal (i n : ℕ) :
    ∏ j ∈ Finset.range (i + 2), ((n + 1 : ℝ) - j) =
      ∏ j ∈ Finset.range (i + 2), ((n : ℝ) - j) +
        ((i + 2 : ℕ) : ℝ) * ∏ j ∈ Finset.range (i + 1), ((n : ℝ) - j) := by
  have hL :
      ∏ j ∈ Finset.range (i + 2), ((n + 1 : ℝ) - j) =
        (∏ j ∈ Finset.range (i + 1), ((n : ℝ) - j)) * ((n : ℝ) + 1) := by
    rw [Finset.prod_range_succ']
    simp only [Nat.cast_add, Nat.cast_one, add_sub_add_right_eq_sub, Nat.cast_zero, sub_zero]
  have hR :
      ∏ j ∈ Finset.range (i + 2), ((n : ℝ) - j) =
        (∏ j ∈ Finset.range (i + 1), ((n : ℝ) - j)) * ((n : ℝ) - ((i + 1 : ℕ) : ℝ)) :=
    Finset.prod_range_succ (fun j : ℕ ↦ (n : ℝ) - j) (i + 1)
  rw [hL, hR]
  push_cast
  ring

private lemma gvBound_step (Δt : ℝ) (p : ℕ) (α β : ℝ) {γ : ℝ} (hγ : 0 < γ) {i n : ℕ}
    (hi : i + 1 ≤ n) :
    (1 + β * Δt) * gvBound Δt p α β γ (i + 1) n +
        (γ * Δt ^ (p + 1)) * gvBound Δt p α β γ i n =
      gvBound Δt p α β γ (i + 1) (n + 1) := by
  have hfac_ne : (((i + 1).factorial : ℕ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hi2_ne : ((i + 2 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rcases eq_or_lt_of_le hi with rfl | hlt
  · rw [gvBound_eq_zero_of_le Δt p α β γ le_rfl, mul_zero, zero_add]
    unfold gvBound
    have hexp1 : (1 + β * Δt) ^ ((i + 1) - i - 1) = 1 := by
      have h0 : (i + 1) - i - 1 = 0 := by omega
      rw [h0, pow_zero]
    have hexp2 : (1 + β * Δt) ^ ((i + 1 + 1) - (i + 1) - 1) = 1 := by
      have h0 : (i + 1 + 1) - (i + 1) - 1 = 0 := by omega
      rw [h0, pow_zero]
    have hprod :
        ∏ j ∈ Finset.range (i + 2), (((i + 1 + 1 : ℕ) : ℝ) - j) =
          ((i + 2 : ℕ) : ℝ) * ∏ j ∈ Finset.range (i + 1), (((i + 1 : ℕ) : ℝ) - j) := by
      have hp := fallingProd_pascal i (i + 1)
      rw [fallingProd_eq_zero_of_le le_rfl, zero_add] at hp
      simpa only [Nat.cast_add, Nat.cast_one] using hp
    rw [hexp1, hexp2, Nat.factorial_succ (i + 1), Nat.cast_mul, hprod]
    rw [pow_succ' (γ * Δt ^ (p + 1)) (i + 1)]
    field_simp [hγ.ne', hfac_ne, hi2_ne]
  · have hexp1 : (n + 1) - (i + 1) - 1 = (n - (i + 1) - 1) + 1 := by omega
    have hexp2 : (n + 1) - (i + 1) - 1 = n - i - 1 := by omega
    have hpowL :
        (1 + β * Δt) * (1 + β * Δt) ^ (n - (i + 1) - 1) =
          (1 + β * Δt) ^ ((n + 1) - (i + 1) - 1) := by
      rw [hexp1, pow_succ']
    have hprod :
        ∏ j ∈ Finset.range (i + 1 + 1), (((n + 1 : ℕ) : ℝ) - j) =
          ∏ j ∈ Finset.range (i + 1 + 1), ((n : ℝ) - j) +
            ((i + 2 : ℕ) : ℝ) * ∏ j ∈ Finset.range (i + 1), ((n : ℝ) - j) := by
      simpa only [Nat.cast_add, Nat.cast_one] using fallingProd_pascal i n
    unfold gvBound
    rw [← hexp2, hprod]
    calc
      (1 + β * Δt) *
            ((α / γ) * ((γ * Δt ^ (p + 1)) ^ (i + 1 + 1) / (((i + 1 + 1).factorial : ℕ) : ℝ)) *
              (1 + β * Δt) ^ (n - (i + 1) - 1) *
              ∏ j ∈ Finset.range (i + 1 + 1), ((n : ℝ) - j)) +
          (γ * Δt ^ (p + 1)) *
            ((α / γ) * ((γ * Δt ^ (p + 1)) ^ (i + 1) / ((i + 1).factorial : ℝ)) *
              (1 + β * Δt) ^ ((n + 1) - (i + 1) - 1) *
              ∏ j ∈ Finset.range (i + 1), ((n : ℝ) - j))
          = ((α / γ) * ((γ * Δt ^ (p + 1)) ^ (i + 1 + 1) / (((i + 1 + 1).factorial : ℕ) : ℝ)) *
              ((1 + β * Δt) * (1 + β * Δt) ^ (n - (i + 1) - 1)) *
              ∏ j ∈ Finset.range (i + 1 + 1), ((n : ℝ) - j)) +
            (γ * Δt ^ (p + 1)) *
              ((α / γ) * ((γ * Δt ^ (p + 1)) ^ (i + 1) / ((i + 1).factorial : ℝ)) *
                (1 + β * Δt) ^ ((n + 1) - (i + 1) - 1) *
                ∏ j ∈ Finset.range (i + 1), ((n : ℝ) - j)) := by ring
      _ = ((α / γ) * ((γ * Δt ^ (p + 1)) ^ (i + 1 + 1) / (((i + 1 + 1).factorial : ℕ) : ℝ)) *
              (1 + β * Δt) ^ ((n + 1) - (i + 1) - 1) *
              ∏ j ∈ Finset.range (i + 1 + 1), ((n : ℝ) - j)) +
            (γ * Δt ^ (p + 1)) *
              ((α / γ) * ((γ * Δt ^ (p + 1)) ^ (i + 1) / ((i + 1).factorial : ℝ)) *
                (1 + β * Δt) ^ ((n + 1) - (i + 1) - 1) *
                ∏ j ∈ Finset.range (i + 1), ((n : ℝ) - j)) := by rw [hpowL]
      _ = (α / γ) * ((γ * Δt ^ (p + 1)) ^ (i + 1 + 1) / (((i + 1 + 1).factorial : ℕ) : ℝ)) *
            (1 + β * Δt) ^ ((n + 1) - (i + 1) - 1) *
            (∏ j ∈ Finset.range (i + 1 + 1), ((n : ℝ) - j) +
              ((i + 2 : ℕ) : ℝ) * ∏ j ∈ Finset.range (i + 1), ((n : ℝ) - j)) := by
          rw [Nat.factorial_succ (i + 1), Nat.cast_mul, pow_succ' (γ * Δt ^ (p + 1)) (i + 1)]
          field_simp [hγ.ne', hfac_ne, hi2_ne]

end FallingFactorialAlgebra

section NonlinearPararealError

variable {E : Type*} [NormedAddCommGroup E]

/-- **Gander–Vandewalle nonlinear Parareal error bound on an invariant domain**:
let $F, G : E \to E$ be fine and coarse one-step propagators on a normed commutative additive
group $E$, let $\Delta t \ge 0$, $p \in \mathbb{N}$, $\alpha \ge 0$, $\beta \ge 0$, and
$\gamma > 0$, and suppose $S \subseteq E$ contains the fine sequential trajectory
$\mathcal{T}_F(x_0)(n)$ and the parareal iterates $y^i_n$ starting from $y^0 = \mathcal{T}_G(x_0)$
for all $i \le I$ and $n \le N$. If on $S$ the local truncation defect satisfies
$\|F(x) - G(x)\| \le \alpha \Delta t^{p+1}$, the defect difference is
$(\gamma \Delta t^{p+1})$-Lipschitz, and $G$ is $(1 + \beta \Delta t)$-Lipschitz, then for all
$i \le I$ and $n \le N$,
$$\|y^i_n - \mathcal{T}_F(x_0)(n)\| \le
  \frac{\alpha}{\gamma} \frac{(\gamma \Delta t^{p+1})^{i+1}}{(i + 1)!}
  (1 + \beta \Delta t)^{n - i - 1} \prod_{j=0}^{i} (n - j).$$ -/
theorem norm_pararealIter_sub_seqTraj_le_on (F G : E → E) (Δt : ℝ) (hΔt : 0 ≤ Δt)
    (p : ℕ) (α β γ : ℝ) (hα : 0 ≤ α) (hβ : 0 ≤ β) (hγ : 0 < γ) (x₀ : E)
    (I N : ℕ) (S : Set E)
    (hTraj : ∀ n ≤ N, seqTraj (fun _ ↦ F) x₀ n ∈ S)
    (hIter : ∀ i ≤ I, ∀ n ≤ N,
      pararealIter (fun _ ↦ G) (fun _ ↦ F) x₀ (seqTraj (fun _ ↦ G) x₀) i n ∈ S)
    (hTrunc : ∀ x ∈ S, ‖F x - G x‖ ≤ α * Δt ^ (p + 1))
    (hLipDiff : ∀ x ∈ S, ∀ y ∈ S, ‖(F x - G x) - (F y - G y)‖ ≤ γ * Δt ^ (p + 1) * ‖x - y‖)
    (hLipG : ∀ x ∈ S, ∀ y ∈ S, ‖G x - G y‖ ≤ (1 + β * Δt) * ‖x - y‖)
    {i n : ℕ} (hi : i ≤ I) (hn : n ≤ N) :
    ‖pararealIter (fun _ ↦ G) (fun _ ↦ F) x₀ (seqTraj (fun _ ↦ G) x₀) i n -
        seqTraj (fun _ ↦ F) x₀ n‖ ≤
      (α / γ) * ((γ * Δt ^ (p + 1)) ^ (i + 1) / ((i + 1).factorial : ℝ)) *
        (1 + β * Δt) ^ (n - i - 1) * ∏ j ∈ Finset.range (i + 1), ((n : ℝ) - j) := by
  change
    ‖pararealIter (fun _ ↦ G) (fun _ ↦ F) x₀ (seqTraj (fun _ ↦ G) x₀) i n -
        seqTraj (fun _ ↦ F) x₀ n‖ ≤
      gvBound Δt p α β γ i n
  have hL_ge_one : 1 ≤ 1 + β * Δt := le_add_of_nonneg_right (mul_nonneg hβ hΔt)
  have hL_nonneg : 0 ≤ 1 + β * Δt := zero_le_one.trans hL_ge_one
  have hδ_nonneg : 0 ≤ γ * Δt ^ (p + 1) := by positivity
  have hτ_nonneg : 0 ≤ α * Δt ^ (p + 1) := by positivity
  induction i generalizing n with
  | zero =>
    rw [gvBound_zero_eq Δt p α β hγ n]
    induction n with
    | zero =>
      rw [pararealIter_zero, seqTraj_zero, seqTraj_zero, sub_self, norm_zero]
      simp
    | succ n ihn =>
      have hn_le : n ≤ N := Nat.le_of_succ_le hn
      have hdecomp :
          pararealIter (fun _ ↦ G) (fun _ ↦ F) x₀ (seqTraj (fun _ ↦ G) x₀) 0 (n + 1) -
            seqTraj (fun _ ↦ F) x₀ (n + 1) =
            (G (pararealIter (fun _ ↦ G) (fun _ ↦ F) x₀ (seqTraj (fun _ ↦ G) x₀) 0 n) -
              G (seqTraj (fun _ ↦ F) x₀ n)) -
              (F (seqTraj (fun _ ↦ F) x₀ n) - G (seqTraj (fun _ ↦ F) x₀ n)) := by
        rw [pararealIter_zero, seqTraj_succ, seqTraj_succ]
        abel
      have hyS := hIter 0 (Nat.zero_le I) n hn_le
      have huS := hTraj n hn_le
      have htri :
          ‖pararealIter (fun _ ↦ G) (fun _ ↦ F) x₀ (seqTraj (fun _ ↦ G) x₀) 0 (n + 1) -
              seqTraj (fun _ ↦ F) x₀ (n + 1)‖ ≤
            (1 + β * Δt) *
              ‖pararealIter (fun _ ↦ G) (fun _ ↦ F) x₀ (seqTraj (fun _ ↦ G) x₀) 0 n -
                seqTraj (fun _ ↦ F) x₀ n‖ +
              α * Δt ^ (p + 1) := by
        rw [hdecomp]
        exact (norm_sub_le _ _).trans (add_le_add (hLipG _ hyS _ huS) (hTrunc _ huS))
      cases n with
      | zero =>
        rw [pararealIter_zero, seqTraj_zero, seqTraj_zero, sub_self, norm_zero, mul_zero,
          zero_add] at htri
        simpa using htri
      | succ m =>
        have hstep := add_le_add_left
          (mul_le_mul_of_nonneg_left (ihn hn_le) hL_nonneg) (α * Δt ^ (p + 1))
        have hpow_one :
            α * Δt ^ (p + 1) ≤ α * Δt ^ (p + 1) * (1 + β * Δt) ^ (m + 1) :=
          le_mul_of_one_le_right hτ_nonneg (one_le_pow₀ hL_ge_one)
        calc
          ‖pararealIter (fun _ ↦ G) (fun _ ↦ F) x₀ (seqTraj (fun _ ↦ G) x₀) 0 (m + 2) -
              seqTraj (fun _ ↦ F) x₀ (m + 2)‖
              ≤ (1 + β * Δt) *
                  ‖pararealIter (fun _ ↦ G) (fun _ ↦ F) x₀ (seqTraj (fun _ ↦ G) x₀) 0 (m + 1) -
                    seqTraj (fun _ ↦ F) x₀ (m + 1)‖ +
                  α * Δt ^ (p + 1) := htri
          _ ≤ (1 + β * Δt) * (α * Δt ^ (p + 1) * (1 + β * Δt) ^ (m + 1 - 1) *
                ((m + 1 : ℕ) : ℝ)) + α * Δt ^ (p + 1) := hstep
          _ ≤ (1 + β * Δt) * (α * Δt ^ (p + 1) * (1 + β * Δt) ^ (m + 1 - 1) *
                ((m + 1 : ℕ) : ℝ)) + α * Δt ^ (p + 1) * (1 + β * Δt) ^ (m + 1) :=
              add_le_add_right hpow_one _
          _ = α * Δt ^ (p + 1) * (1 + β * Δt) ^ (m + 2 - 1) * ((m + 2 : ℕ) : ℝ) := by
              have hm1 : m + 1 - 1 = m := Nat.add_sub_cancel m 1
              have hm2 : m + 2 - 1 = m + 1 := Nat.add_sub_cancel (m + 1) 1
              rw [hm1, hm2, pow_succ']
              push_cast
              ring
  | succ i ihi =>
    rcases le_or_gt n (i + 1) with hni | hin
    · rw [pararealIter_seqTraj_eq_seqTraj_of_le (fun _ ↦ G) (fun _ ↦ F) x₀ hni,
        sub_self, norm_zero, gvBound_eq_zero_of_le Δt p α β γ hni]
    · have hi_le : i ≤ I := Nat.le_of_succ_le hi
      have hin_le : i + 1 ≤ n := hin.le
      clear hin
      induction n, hin_le using Nat.le_induction with
      | base =>
        rw [pararealIter_seqTraj_eq_seqTraj_of_le (fun _ ↦ G) (fun _ ↦ F) x₀ le_rfl,
          sub_self, norm_zero, gvBound_eq_zero_of_le Δt p α β γ le_rfl]
      | succ m hm_ge ihm =>
        have hm_N : m ≤ N := Nat.le_of_succ_le hn
        have hdecomp :
            pararealIter (fun _ ↦ G) (fun _ ↦ F) x₀ (seqTraj (fun _ ↦ G) x₀) (i + 1) (m + 1) -
              seqTraj (fun _ ↦ F) x₀ (m + 1) =
              (G (pararealIter (fun _ ↦ G) (fun _ ↦ F) x₀ (seqTraj (fun _ ↦ G) x₀) (i + 1) m) -
                G (seqTraj (fun _ ↦ F) x₀ m)) +
                ((F (pararealIter (fun _ ↦ G) (fun _ ↦ F) x₀ (seqTraj (fun _ ↦ G) x₀) i m) -
                  G (pararealIter (fun _ ↦ G) (fun _ ↦ F) x₀ (seqTraj (fun _ ↦ G) x₀) i m)) -
                  (F (seqTraj (fun _ ↦ F) x₀ m) - G (seqTraj (fun _ ↦ F) x₀ m))) := by
          rw [pararealIter_succ, pararealStep_succ, seqTraj_succ]
          abel
        have hy1S := hIter (i + 1) hi m hm_N
        have hy0S := hIter i hi_le m hm_N
        have huS := hTraj m hm_N
        have htri :
            ‖pararealIter (fun _ ↦ G) (fun _ ↦ F) x₀ (seqTraj (fun _ ↦ G) x₀) (i + 1) (m + 1) -
                seqTraj (fun _ ↦ F) x₀ (m + 1)‖ ≤
              (1 + β * Δt) *
                ‖pararealIter (fun _ ↦ G) (fun _ ↦ F) x₀ (seqTraj (fun _ ↦ G) x₀) (i + 1) m -
                  seqTraj (fun _ ↦ F) x₀ m‖ +
                (γ * Δt ^ (p + 1)) *
                  ‖pararealIter (fun _ ↦ G) (fun _ ↦ F) x₀ (seqTraj (fun _ ↦ G) x₀) i m -
                    seqTraj (fun _ ↦ F) x₀ m‖ := by
          rw [hdecomp]
          exact (norm_add_le _ _).trans
            (add_le_add (hLipG _ hy1S _ huS) (hLipDiff _ hy0S _ huS))
        calc
          ‖pararealIter (fun _ ↦ G) (fun _ ↦ F) x₀ (seqTraj (fun _ ↦ G) x₀) (i + 1) (m + 1) -
              seqTraj (fun _ ↦ F) x₀ (m + 1)‖
              ≤ (1 + β * Δt) *
                  ‖pararealIter (fun _ ↦ G) (fun _ ↦ F) x₀ (seqTraj (fun _ ↦ G) x₀) (i + 1) m -
                    seqTraj (fun _ ↦ F) x₀ m‖ +
                  (γ * Δt ^ (p + 1)) *
                    ‖pararealIter (fun _ ↦ G) (fun _ ↦ F) x₀ (seqTraj (fun _ ↦ G) x₀) i m -
                      seqTraj (fun _ ↦ F) x₀ m‖ := htri
          _ ≤ (1 + β * Δt) * gvBound Δt p α β γ (i + 1) m +
                (γ * Δt ^ (p + 1)) * gvBound Δt p α β γ i m :=
              add_le_add (mul_le_mul_of_nonneg_left (ihm hm_N) hL_nonneg)
                (mul_le_mul_of_nonneg_left (ihi hi_le hm_N) hδ_nonneg)
          _ = gvBound Δt p α β γ (i + 1) (m + 1) := gvBound_step Δt p α β hγ hm_ge

/-- **Global Gander–Vandewalle nonlinear Parareal error bound**:
when the local truncation defect bound $\|F(x) - G(x)\| \le \alpha \Delta t^{p+1}$, the defect
Lipschitz condition $\|(F(x) - G(x)) - (F(y) - G(y))\| \le \gamma \Delta t^{p+1} \|x - y\|$, and
the coarse Lipschitz condition $\|G(x) - G(y)\| \le (1 + \beta \Delta t) \|x - y\|$ hold globally
on $E$, the $i$-th parareal iterate starting from $y^0 = \mathcal{T}_G(x_0)$ satisfies
$$\|y^i_n - \mathcal{T}_F(x_0)(n)\| \le
  \frac{\alpha}{\gamma} \frac{(\gamma \Delta t^{p+1})^{i+1}}{(i + 1)!}
  (1 + \beta \Delta t)^{n - i - 1} \prod_{j=0}^{i} (n - j)$$
for all $i, n \in \mathbb{N}$. -/
theorem norm_pararealIter_sub_seqTraj_le_of_order (F G : E → E) (Δt : ℝ) (hΔt : 0 ≤ Δt)
    (p : ℕ) (α β γ : ℝ) (hα : 0 ≤ α) (hβ : 0 ≤ β) (hγ : 0 < γ) (x₀ : E)
    (hTrunc : ∀ x, ‖F x - G x‖ ≤ α * Δt ^ (p + 1))
    (hLipDiff : ∀ x y, ‖(F x - G x) - (F y - G y)‖ ≤ γ * Δt ^ (p + 1) * ‖x - y‖)
    (hLipG : ∀ x y, ‖G x - G y‖ ≤ (1 + β * Δt) * ‖x - y‖)
    (i n : ℕ) :
    ‖pararealIter (fun _ ↦ G) (fun _ ↦ F) x₀ (seqTraj (fun _ ↦ G) x₀) i n -
        seqTraj (fun _ ↦ F) x₀ n‖ ≤
      (α / γ) * ((γ * Δt ^ (p + 1)) ^ (i + 1) / ((i + 1).factorial : ℝ)) *
        (1 + β * Δt) ^ (n - i - 1) * ∏ j ∈ Finset.range (i + 1), ((n : ℝ) - j) :=
  norm_pararealIter_sub_seqTraj_le_on F G Δt hΔt p α β γ hα hβ hγ x₀ i n Set.univ
    (fun _ _ ↦ Set.mem_univ _) (fun _ _ _ _ ↦ Set.mem_univ _)
    (fun x _ ↦ hTrunc x) (fun x _ y _ ↦ hLipDiff x y) (fun x _ y _ ↦ hLipG x y) le_rfl le_rfl

end NonlinearPararealError

section SpecialCases

variable {E : Type*} [NormedAddCommGroup E]

/-- **Exact-coarse specialization**: when $G = F$ ($\alpha = 0$), both the parareal iterate
error and the Gander–Vandewalle error bound vanish identically for all $i, n \in \mathbb{N}$. -/
theorem parareal_error_bound_exact_coarse (F : E → E) (Δt : ℝ) (p : ℕ) (β γ : ℝ)
    (x₀ : E) (i n : ℕ) :
    ‖pararealIter (fun _ ↦ F) (fun _ ↦ F) x₀ (seqTraj (fun _ ↦ F) x₀) i n -
        seqTraj (fun _ ↦ F) x₀ n‖ = 0 ∧
      (0 / γ) * ((γ * Δt ^ (p + 1)) ^ (i + 1) / ((i + 1).factorial : ℝ)) *
        (1 + β * Δt) ^ (n - i - 1) * ∏ j ∈ Finset.range (i + 1), ((n : ℝ) - j) = 0 := by
  refine ⟨?_, by simp⟩
  cases i with
  | zero => simp
  | succ i =>
    rw [pararealIter_succ, pararealStep_self, sub_self, norm_zero]

private lemma seqTraj_add_smul [Module ℝ E] (x₀ v : E) (s : ℝ) (n : ℕ) :
    seqTraj (fun _ x ↦ x + s • v) x₀ n = x₀ + ((n : ℝ) * s) • v := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [seqTraj_succ, ih, add_assoc, ← add_smul]
    push_cast
    ring_nf

/-- **Sharp constant-drift bound on normed spaces**: for $F(x) = x + (c \Delta t) \cdot v$ with
$\|v\| = 1$ and $G(x) = x$ ($p = 0$, $\alpha = c$, $\beta = 0$, $\gamma > 0$), the
Gander–Vandewalle error bound is achieved with exact equality at sweep $i = 0$ for every
$n \in \mathbb{N}$. -/
theorem parareal_error_bound_shift_sharp [NormedSpace ℝ E] {v : E} (hv : ‖v‖ = 1)
    {c Δt γ : ℝ} (hc : 0 ≤ c) (hΔt : 0 ≤ Δt) (hγ : 0 < γ) (x₀ : E) (n : ℕ) :
    ‖pararealIter (fun _ ↦ (id : E → E)) (fun _ x ↦ x + (c * Δt) • v) x₀
        (seqTraj (fun _ ↦ (id : E → E)) x₀) 0 n -
      seqTraj (fun _ x ↦ x + (c * Δt) • v) x₀ n‖ =
    (c / γ) * ((γ * Δt ^ (0 + 1)) ^ (0 + 1) / ((0 + 1).factorial : ℝ)) *
      (1 + 0 * Δt) ^ (n - 0 - 1) * ∏ j ∈ Finset.range (0 + 1), ((n : ℝ) - j) := by
  rw [pararealIter_zero, seqTraj_id, seqTraj_add_smul, sub_add_cancel_left, norm_neg,
    norm_smul, hv, mul_one, Real.norm_eq_abs,
    abs_of_nonneg (mul_nonneg (Nat.cast_nonneg n) (mul_nonneg hc hΔt))]
  simp only [zero_add, pow_one, Nat.factorial_one, Nat.cast_one, div_one, zero_mul, add_zero,
    one_pow, mul_one, Nat.sub_zero, Finset.range_one, Finset.prod_singleton, Nat.cast_zero,
    sub_zero]
  field_simp [hγ.ne']

private lemma seqTraj_mul_bounds {r x₀ : ℝ} (hr0 : 0 ≤ r) (hx₀ : 0 ≤ x₀) (n : ℕ) :
    0 ≤ seqTraj (fun _ x ↦ r * x) x₀ n ∧
      seqTraj (fun _ x ↦ r * x) x₀ n ≤ r ^ n * x₀ := by
  induction n with
  | zero =>
    simp only [seqTraj_zero, pow_zero, one_mul]
    exact ⟨hx₀, le_rfl⟩
  | succ n ih =>
    obtain ⟨h0, hup⟩ := ih
    rw [seqTraj_succ, pow_succ', mul_assoc]
    exact ⟨mul_nonneg hr0 h0, mul_le_mul_of_nonneg_left hup hr0⟩

private lemma pararealIter_linear_bounds {a Δt x₀ : ℝ} (ha : 0 ≤ a) (hΔt : 0 ≤ Δt)
    (hx₀ : 0 ≤ x₀) (i n : ℕ) :
    0 ≤ pararealIter (fun _ ↦ (id : ℝ → ℝ)) (fun _ x ↦ (1 + a * Δt) * x) x₀
          (seqTraj (fun _ ↦ (id : ℝ → ℝ)) x₀) i n ∧
      pararealIter (fun _ ↦ (id : ℝ → ℝ)) (fun _ x ↦ (1 + a * Δt) * x) x₀
          (seqTraj (fun _ ↦ (id : ℝ → ℝ)) x₀) i n ≤ (1 + a * Δt) ^ n * x₀ := by
  have hr : 1 ≤ 1 + a * Δt := le_add_of_nonneg_right (mul_nonneg ha hΔt)
  induction i generalizing n with
  | zero =>
    rw [pararealIter_zero, seqTraj_id]
    exact ⟨hx₀, le_mul_of_one_le_left hx₀ (one_le_pow₀ hr)⟩
  | succ i ihi =>
    induction n with
    | zero =>
      rw [pararealIter_succ, pararealStep_zero]
      simpa using hx₀
    | succ n ihn =>
      rw [pararealIter_succ, pararealStep_succ, ← pararealIter_succ]
      simp only [id_eq]
      obtain ⟨h0_1, hup_1⟩ := ihn
      obtain ⟨h0_0, hup_0⟩ := ihi n
      have haΔt : 0 ≤ a * Δt := mul_nonneg ha hΔt
      refine ⟨by nlinarith, ?_⟩
      calc
        pararealIter (fun _ ↦ id) (fun _ x ↦ (1 + a * Δt) * x) x₀ (seqTraj (fun _ ↦ id) x₀)
              (i + 1) n +
            ((1 + a * Δt) *
                pararealIter (fun _ ↦ id) (fun _ x ↦ (1 + a * Δt) * x) x₀
                  (seqTraj (fun _ ↦ id) x₀) i n -
              pararealIter (fun _ ↦ id) (fun _ x ↦ (1 + a * Δt) * x) x₀
                (seqTraj (fun _ ↦ id) x₀) i n)
            = pararealIter (fun _ ↦ id) (fun _ x ↦ (1 + a * Δt) * x) x₀
                (seqTraj (fun _ ↦ id) x₀) (i + 1) n +
              (a * Δt) *
                pararealIter (fun _ ↦ id) (fun _ x ↦ (1 + a * Δt) * x) x₀
                  (seqTraj (fun _ ↦ id) x₀) i n := by ring
        _ ≤ (1 + a * Δt) ^ n * x₀ + (a * Δt) * ((1 + a * Δt) ^ n * x₀) :=
            add_le_add hup_1 (mul_le_mul_of_nonneg_left hup_0 haΔt)
        _ = (1 + a * Δt) ^ (n + 1) * x₀ := by
            rw [pow_succ']
            ring

/-- **Invariant-domain linear growth bound on $\mathbb{R}$**: for forward Euler
$F(x) = (1 + a \Delta t) x$ and coarse propagator $G(x) = x$ with $a > 0$, $\Delta t \ge 0$, and
$x_0 > 0$, the local truncation defect grows linearly with $|x|$ on $\mathbb{R}$ but remains
bounded on the invariant interval $S = [0, (1 + a \Delta t)^N x_0]$, yielding the localized
Gander–Vandewalle error bound with $p = 0$, $\alpha = a (1 + a \Delta t)^N x_0$, $\beta = 0$,
and $\gamma = a$. -/
theorem parareal_error_bound_linear_growth_on {a Δt x₀ : ℝ} (ha : 0 < a) (hΔt : 0 ≤ Δt)
    (hx₀ : 0 < x₀) (I N : ℕ) {i n : ℕ} (hi : i ≤ I) (hn : n ≤ N) :
    ‖pararealIter (fun _ ↦ (id : ℝ → ℝ)) (fun _ x ↦ (1 + a * Δt) * x) x₀
        (seqTraj (fun _ ↦ (id : ℝ → ℝ)) x₀) i n -
      seqTraj (fun _ x ↦ (1 + a * Δt) * x) x₀ n‖ ≤
    ((a * (1 + a * Δt) ^ N * x₀) / a) *
      ((a * Δt ^ (0 + 1)) ^ (i + 1) / ((i + 1).factorial : ℝ)) *
      (1 + 0 * Δt) ^ (n - i - 1) * ∏ j ∈ Finset.range (i + 1), ((n : ℝ) - j) := by
  have hr : 1 ≤ 1 + a * Δt := le_add_of_nonneg_right (mul_nonneg ha.le hΔt)
  have hr0 : 0 ≤ 1 + a * Δt := zero_le_one.trans hr
  set S : Set ℝ := Set.Icc 0 ((1 + a * Δt) ^ N * x₀)
  refine norm_pararealIter_sub_seqTraj_le_on
    (fun x ↦ (1 + a * Δt) * x) (fun x ↦ id x) Δt hΔt 0
    (a * (1 + a * Δt) ^ N * x₀) 0 a
    (by positivity) le_rfl ha x₀ I N S
    (fun m hm ↦ ?_)
    (fun k _ m hm ↦ ?_)
    (fun x hx ↦ ?_)
    (fun x _ y _ ↦ ?_)
    (fun x _ y _ ↦ ?_)
    hi hn
  · obtain ⟨h0, hup⟩ := seqTraj_mul_bounds hr0 hx₀.le m
    exact ⟨h0, hup.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hr hm) hx₀.le)⟩
  · obtain ⟨h0, hup⟩ := pararealIter_linear_bounds ha.le hΔt hx₀.le k m
    exact ⟨h0, hup.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hr hm) hx₀.le)⟩
  · obtain ⟨hx0, hxup⟩ := hx
    have hdiff : (1 + a * Δt) * x - id x = (a * Δt) * x := by
      simp only [id_eq]
      ring
    rw [hdiff, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (mul_nonneg ha.le hΔt) hx0)]
    simp only [zero_add, pow_one]
    calc
      (a * Δt) * x ≤ (a * Δt) * ((1 + a * Δt) ^ N * x₀) :=
        mul_le_mul_of_nonneg_left hxup (mul_nonneg ha.le hΔt)
      _ = (a * (1 + a * Δt) ^ N * x₀) * Δt := by ring
  · have hdiff :
        ((1 + a * Δt) * x - id x) - ((1 + a * Δt) * y - id y) = (a * Δt) * (x - y) := by
      simp only [id_eq]
      ring
    rw [hdiff, norm_mul, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg ha.le hΔt)]
    simp only [zero_add, pow_one, le_refl]
  · simp only [id_eq, zero_mul, add_zero, one_mul, le_refl]

end SpecialCases

end NumericalAnalysis
