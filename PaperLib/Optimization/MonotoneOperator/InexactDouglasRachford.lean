module

public import PaperLib.Optimization.MonotoneOperator.DouglasRachford
public import PaperLib.Optimization.MonotoneOperator.ThreeOperatorSplitting
public import PaperLib.Optimization.QuasiFejer.QuasiFejer

import PaperLib.Optimization.MonotoneOperator.QuasiNonexpansive
import PaperLib.Optimization.QuasiFejer.Averaged
import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# Cayley Operators and Inexact Relaxed Douglas–Rachford Splitting

This module develops the Cayley operator $C_{\gamma A} = 2 J_{\gamma A} - \mathrm{Id}$ of a
maximally monotone operator and establishes weak convergence in real Hilbert spaces for inexact
relaxed Krasnosel'skii–Mann and Douglas–Rachford splitting iterations with summable error terms
(Combettes 2004, Theorem 3.1 and Corollary 5.2):
$$x_{k+1} = x_k + \nu_k \bigl(J_{\gamma A}\bigl(2(J_{\gamma B}(x_k) + b_k) - x_k\bigr) + a_k -
  (J_{\gamma B}(x_k) + b_k)\bigr),$$
under $\gamma > 0$, $\nu_k \in [0, 2]$ with $\sum_{k=0}^\infty \nu_k(2 - \nu_k) = +\infty$, and
$\sum_{k=0}^\infty \nu_k(\|a_k\| + \|b_k\|) < +\infty$.

## Main declarations

- `MonotoneOperator.cayleyOp`: the Cayley operator $C_{\gamma A} = 2 J_{\gamma A} - \mathrm{Id}$,
  with `cayleyOp_def`, `cayleyOp_apply`, `cayleyOp_eq_reflectedOp`,
  `resolvent_eq_half_id_add_cayleyOp`, `lipschitzWith_one_cayleyOp`,
  `isFirmlyNonexpansive_half_id_add_of_lipschitzWith_one`, and
  `isFirmlyNonexpansive_half_id_add_cayleyOp`.
- `MonotoneOperator.isQuasiFejerMonotone_inexactKM`,
  `MonotoneOperator.summable_mul_norm_sub_apply_sq_of_inexactKM`,
  `MonotoneOperator.tendsto_sub_apply_zero_of_inexactKM`, and
  `MonotoneOperator.existsUnique_tendsto_toWeakSpace_inexactKM`: quasi-Fejér monotonicity,
  weighted square-summable residuals, asymptotic regularity, and weak convergence to a unique
  fixed point for inexact relaxed Krasnosel'skii–Mann iterations of a firmly nonexpansive
  operator with summable errors.
- `MonotoneOperator.existsUnique_tendsto_toWeakSpace_inexactDR`: weak convergence of inexact
  relaxed Douglas–Rachford splitting to a unique fixed point $x^\star$ whose resolvent
  $J_{\gamma B}(x^\star)$ lies in $\mathrm{zer}(A + B)$.
- `MonotoneOperator.exists_nontrivial_inexactDR_convergence_witness` and
  `MonotoneOperator.exists_nontrivial_inexactDR_nonconvergent_of_nonsummable_error`: concrete
  intended-domain convergence witness and sharpness counterexample for non-summable errors.
-/

public section

open Filter Set
open scoped Topology InnerProductSpace

namespace MonotoneOperator

/-! ### Cayley Operator of a Set-Valued Operator -/

section Cayley

variable {H : Type*} [AddCommGroup H] [Module ℝ H]

/-- The **Cayley operator** $C_{\gamma A} := 2 J_{\gamma A} - \mathrm{Id}$ associated with a
set-valued operator $A : H \to \mathcal{P}(H)$ and stepsize $\gamma \in \mathbb{R}$. -/
@[expose] noncomputable def cayleyOp (A : H → Set H) (γ : ℝ) (x : H) : H :=
  (2 : ℝ) • resolvent A γ x - x

/-- Definitional unfolding of `MonotoneOperator.cayleyOp`. -/
theorem cayleyOp_def (A : H → Set H) (γ : ℝ) :
    cayleyOp A γ = fun x ↦ (2 : ℝ) • resolvent A γ x - x := rfl

/-- Pointwise evaluation formula for `MonotoneOperator.cayleyOp`. -/
@[simp, grind =]
theorem cayleyOp_apply (A : H → Set H) (γ : ℝ) (x : H) :
    cayleyOp A γ x = (2 : ℝ) • resolvent A γ x - x := rfl

/-- `MonotoneOperator.cayleyOp A γ` coincides with `reflectedOp (resolvent A γ)`. -/
theorem cayleyOp_eq_reflectedOp (A : H → Set H) (γ : ℝ) :
    cayleyOp A γ = reflectedOp (resolvent A γ) := rfl

/-- Resolvent recovery formula $J_{\gamma A}(x) = \frac{1}{2}(x + C_{\gamma A}(x))$. -/
theorem resolvent_eq_half_id_add_cayleyOp (A : H → Set H) (γ : ℝ) (x : H) :
    resolvent A γ x = (1 / 2 : ℝ) • (x + cayleyOp A γ x) := by
  rw [cayleyOp_apply, two_smul, show x + (resolvent A γ x + resolvent A γ x - x) =
    (2 : ℝ) • resolvent A γ x by rw [two_smul]; abel, smul_smul]
  norm_num

end Cayley

section CayleyHilbert

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- For maximally monotone $A$ and $\gamma > 0$, the Cayley operator `cayleyOp A γ` is
$1$-Lipschitz (nonexpansive). -/
theorem lipschitzWith_one_cayleyOp {A : H → Set H} (hA : IsMaximalMonotone A)
    {γ : ℝ} (hγ : 0 < γ) : LipschitzWith 1 (cayleyOp A γ) := by
  rw [cayleyOp_eq_reflectedOp]
  exact isFirmlyNonexpansive_iff_lipschitzWith_one_reflectedOp.mp
    (hA.isFirmlyNonexpansive_resolvent hγ)

omit [CompleteSpace H] in
/-- For any $1$-Lipschitz map $R : H \to H$, the midpoint operator
$x \mapsto \frac{1}{2}(x + R(x))$ is firmly nonexpansive. -/
theorem isFirmlyNonexpansive_half_id_add_of_lipschitzWith_one {R : H → H}
    (hR : LipschitzWith 1 R) :
    IsFirmlyNonexpansive (fun x : H ↦ (1 / 2 : ℝ) • (x + R x)) := by
  rw [isFirmlyNonexpansive_iff_lipschitzWith_one_reflectedOp]
  have heq : reflectedOp (fun x : H ↦ (1 / 2 : ℝ) • (x + R x)) = R := by
    funext x
    rw [reflectedOp_apply, smul_smul, show (2 : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, one_smul,
      add_sub_cancel_left]
  rwa [heq]

/-- For maximally monotone $A$ and $\gamma > 0$, $x \mapsto \frac{1}{2}(x + C_{\gamma A}(x))$
is firmly nonexpansive. -/
theorem isFirmlyNonexpansive_half_id_add_cayleyOp {A : H → Set H}
    (hA : IsMaximalMonotone A) {γ : ℝ} (hγ : 0 < γ) :
    IsFirmlyNonexpansive (fun x : H ↦ (1 / 2 : ℝ) • (x + cayleyOp A γ x)) :=
  isFirmlyNonexpansive_half_id_add_of_lipschitzWith_one (lipschitzWith_one_cayleyOp hA hγ)

end CayleyHilbert

/-! ### Inexact Relaxed Krasnosel'skii–Mann Iterations -/

section InexactKM

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private lemma krasnoselskiiAvg_eq_add_smul_sub (t : ℝ) (T : H → H) (x : H) :
    krasnoselskiiAvg t T x = x + t • (T x - x) := by
  rw [krasnoselskiiAvg_def]
  dsimp only
  module

private lemma norm_krasnoselskiiAvg_sub_sq_le_of_isFirmlyNonexpansive {T : H → H}
    (hT : IsFirmlyNonexpansive T) {ν : ℝ} (hν0 : 0 ≤ ν) (x : H)
    {z : H} (hz : z ∈ Function.fixedPoints T) :
    ‖krasnoselskiiAvg ν T x - z‖ ^ 2 + ν * (2 - ν) * ‖x - T x‖ ^ 2 ≤ ‖x - z‖ ^ 2 := by
  have hsqne := hT.isStronglyQuasiNonexpansive_one x z hz
  have hsub : krasnoselskiiAvg ν T x - z = (1 - ν) • (x - z) + ν • (T x - z) := by
    rw [krasnoselskiiAvg_def]; dsimp only; module
  have hdiff : (x - z) - (T x - z) = x - T x := by abel
  have hmul : ν * (‖T x - z‖ ^ 2 + 1 * ‖x - T x‖ ^ 2) ≤ ν * ‖x - z‖ ^ 2 :=
    mul_le_mul_of_nonneg_left hsqne hν0
  rw [hsub, norm_one_sub_smul_add_smul_sq, hdiff]
  linarith

private lemma norm_krasnoselskiiAvg_sub_le_of_isFirmlyNonexpansive {T : H → H}
    (hT : IsFirmlyNonexpansive T) {ν : ℝ} (hν0 : 0 ≤ ν) (hν2 : ν ≤ 2) (x : H)
    {z : H} (hz : z ∈ Function.fixedPoints T) :
    ‖krasnoselskiiAvg ν T x - z‖ ≤ ‖x - z‖ := by
  have hstep := norm_krasnoselskiiAvg_sub_sq_le_of_isFirmlyNonexpansive hT hν0 x hz
  have hwt : 0 ≤ ν * (2 - ν) := mul_nonneg hν0 (by linarith)
  have hsq : ‖krasnoselskiiAvg ν T x - z‖ ^ 2 ≤ ‖x - z‖ ^ 2 := by
    linarith [mul_nonneg hwt (sq_nonneg ‖x - T x‖)]
  have habs := sq_le_sq.mp hsq
  rwa [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (norm_nonneg _)] at habs

private lemma norm_sub_krasnoselskiiAvg_le_of_isFirmlyNonexpansive {T : H → H}
    (hT : IsFirmlyNonexpansive T) {ν : ℝ} (hν0 : 0 ≤ ν) (hν2 : ν ≤ 2) (x : H) :
    ‖krasnoselskiiAvg ν T x - T (krasnoselskiiAvg ν T x)‖ ≤ ‖x - T x‖ := by
  have havg : Optimization.IsAveragedOn (1 / 2 : ℝ) Set.univ T :=
    Optimization.isFirmlyNonexpansiveOn_iff_isAveragedOn_half.mp
      (Optimization.isFirmlyNonexpansiveOn_univ_iff.mpr hT)
  have h1 : ν ≤ 1 / (1 / 2 : ℝ) := by norm_num; exact hν2
  simpa only [norm_sub_rev] using havg.norm_sub_krasnoselskiiAvg_le hν0 h1 x

omit [InnerProductSpace ℝ H] in
private lemma summable_sq_of_summable_norm {e : ℕ → H}
    (he_sum : Summable (fun k ↦ ‖e k‖)) :
    Summable (fun k ↦ ‖e k‖ ^ 2) := by
  obtain ⟨K, hK⟩ := eventually_atTop.mp
    ((tendsto_order.mp he_sum.tendsto_atTop_zero).2 1 zero_lt_one)
  rw [← summable_nat_add_iff K]
  refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun k ↦ ?_)
    ((summable_nat_add_iff K).mpr he_sum)
  have hle : ‖e (k + K)‖ ≤ 1 := (hK (k + K) (Nat.le_add_left K k)).le
  nlinarith [norm_nonneg (e (k + K))]

/-- Quasi-Fejér monotonicity of an inexact relaxed Krasnosel'skii–Mann sequence
$x_{k+1} = x_k + \nu_k (T x_k - x_k) + e_k$ for a firmly nonexpansive operator $T$ with
$\nu_k \in [0, 2]$ and summable errors $\sum_{k=0}^\infty \|e_k\| < \infty$. -/
theorem isQuasiFejerMonotone_inexactKM {T : H → H} (hT : IsFirmlyNonexpansive T)
    {ν : ℕ → ℝ} (hν0 : ∀ k, 0 ≤ ν k) (hν2 : ∀ k, ν k ≤ 2)
    {x e : ℕ → H} (he_sum : Summable (fun k ↦ ‖e k‖))
    (hstep : ∀ k, x (k + 1) = x k + ν k • (T (x k) - x k) + e k) :
    Optimization.IsQuasiFejerMonotone (Function.fixedPoints T) x := by
  rw [Optimization.isQuasiFejerMonotone_iff]
  intro z hz
  have hdist : ∀ k, ‖x (k + 1) - z‖ ≤ ‖x k - z‖ + ‖e k‖ := by
    intro k
    have hrew : x (k + 1) - z = (krasnoselskiiAvg (ν k) T (x k) - z) + e k := by
      rw [hstep k, krasnoselskiiAvg_eq_add_smul_sub]; abel
    calc ‖x (k + 1) - z‖
        ≤ ‖krasnoselskiiAvg (ν k) T (x k) - z‖ + ‖e k‖ := by rw [hrew]; exact norm_add_le _ _
      _ ≤ ‖x k - z‖ + ‖e k‖ := by
          gcongr
          exact norm_krasnoselskiiAvg_sub_le_of_isFirmlyNonexpansive hT (hν0 k) (hν2 k) (x k) hz
  have hbd_step : ∀ k, ‖x k - z‖ ≤ ‖x 0 - z‖ + ∑ i ∈ Finset.range k, ‖e i‖ := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
        rw [Finset.sum_range_succ]
        linarith [hdist k]
  let B : ℝ := ‖x 0 - z‖ + ∑' i, ‖e i‖
  have hB_nonneg : 0 ≤ B := add_nonneg (norm_nonneg _) (tsum_nonneg fun _ ↦ norm_nonneg _)
  have hbd : ∀ k, ‖x k - z‖ ≤ B := fun k ↦
    (hbd_step k).trans (add_le_add_right (he_sum.sum_le_tsum (Finset.range k)
      (fun _ _ ↦ norm_nonneg _)) _)
  refine ⟨fun k ↦ 2 * B * ‖e k‖ + ‖e k‖ ^ 2,
    fun k ↦ add_nonneg (mul_nonneg (by linarith) (norm_nonneg _)) (sq_nonneg _),
    (he_sum.mul_left (2 * B)).add (summable_sq_of_summable_norm he_sum), fun k ↦ ?_⟩
  have hk1 := hdist k
  have hk0 : 0 ≤ ‖x (k + 1) - z‖ := norm_nonneg _
  have hsq : ‖x (k + 1) - z‖ ^ 2 ≤ (‖x k - z‖ + ‖e k‖) ^ 2 :=
    pow_le_pow_left₀ hk0 hk1 2
  have hcross : 2 * ‖x k - z‖ * ‖e k‖ ≤ 2 * B * ‖e k‖ :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hbd k) (by norm_num)) (norm_nonneg _)
  nlinarith [sq_nonneg ‖e k‖]

/-- Summability of the weighted squared residuals
$\sum_{k=0}^\infty \nu_k(2 - \nu_k) \|x_k - T x_k\|^2 < \infty$ for inexact relaxed
Krasnosel'skii–Mann iterations of a firmly nonexpansive operator $T$ with
$\mathrm{Fix}(T) \neq \emptyset$, $\nu_k \in [0, 2]$, and $\sum_{k=0}^\infty \|e_k\| < \infty$. -/
theorem summable_mul_norm_sub_apply_sq_of_inexactKM {T : H → H}
    (hT : IsFirmlyNonexpansive T) (hfix : (Function.fixedPoints T).Nonempty)
    {ν : ℕ → ℝ} (hν0 : ∀ k, 0 ≤ ν k) (hν2 : ∀ k, ν k ≤ 2)
    {x e : ℕ → H} (he_sum : Summable (fun k ↦ ‖e k‖))
    (hstep : ∀ k, x (k + 1) = x k + ν k • (T (x k) - x k) + e k) :
    Summable (fun k ↦ ν k * (2 - ν k) * ‖x k - T (x k)‖ ^ 2) := by
  obtain ⟨z, hz⟩ := hfix
  have hqf := isQuasiFejerMonotone_inexactKM hT hν0 hν2 he_sum hstep
  have hbdd : Bornology.IsBounded (Set.range x) := hqf.isBounded_range ⟨z, hz⟩
  obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.mp hbdd
  let M : ℝ := max 0 (R + ‖z‖)
  have hM_nonneg : 0 ≤ M := le_max_left _ _
  have hxz_le : ∀ k, ‖x k - z‖ ≤ M := fun k ↦
    (norm_sub_le (x k) z).trans
      ((add_le_add_left (hR (x k) ⟨k, rfl⟩) ‖z‖).trans (le_max_right 0 (R + ‖z‖)))
  have hstep_sq : ∀ k,
      ν k * (2 - ν k) * ‖x k - T (x k)‖ ^ 2 ≤
        ‖x k - z‖ ^ 2 - ‖x (k + 1) - z‖ ^ 2 + (2 * M * ‖e k‖ + ‖e k‖ ^ 2) := by
    intro k
    have havg_le : ‖krasnoselskiiAvg (ν k) T (x k) - z‖ ≤ M :=
      (norm_krasnoselskiiAvg_sub_le_of_isFirmlyNonexpansive hT (hν0 k) (hν2 k) (x k) hz).trans
        (hxz_le k)
    have hrew : x (k + 1) - z = (krasnoselskiiAvg (ν k) T (x k) - z) + e k := by
      rw [hstep k, krasnoselskiiAvg_eq_add_smul_sub]; abel
    have htri : ‖x (k + 1) - z‖ ≤ ‖krasnoselskiiAvg (ν k) T (x k) - z‖ + ‖e k‖ := by
      rw [hrew]; exact norm_add_le _ _
    have hsq1 : ‖x (k + 1) - z‖ ^ 2 ≤
        (‖krasnoselskiiAvg (ν k) T (x k) - z‖ + ‖e k‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) htri 2
    have hsq2 := norm_krasnoselskiiAvg_sub_sq_le_of_isFirmlyNonexpansive hT (hν0 k) (x k) hz
    have hcross : 2 * ‖krasnoselskiiAvg (ν k) T (x k) - z‖ * ‖e k‖ ≤ 2 * M * ‖e k‖ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left havg_le (by norm_num)) (norm_nonneg _)
    nlinarith [sq_nonneg ‖e k‖]
  let C : ℝ := ‖x 0 - z‖ ^ 2 + ∑' k, (2 * M * ‖e k‖ + ‖e k‖ ^ 2)
  have herr_sum : Summable (fun k ↦ 2 * M * ‖e k‖ + ‖e k‖ ^ 2) :=
    (he_sum.mul_left (2 * M)).add (summable_sq_of_summable_norm he_sum)
  refine summable_of_sum_range_le
    (fun k ↦ mul_nonneg (mul_nonneg (hν0 k) (by linarith [hν2 k])) (sq_nonneg _)) (c := C) ?_
  intro K
  calc ∑ k ∈ Finset.range K, ν k * (2 - ν k) * ‖x k - T (x k)‖ ^ 2
      ≤ ∑ k ∈ Finset.range K,
          (‖x k - z‖ ^ 2 - ‖x (k + 1) - z‖ ^ 2 + (2 * M * ‖e k‖ + ‖e k‖ ^ 2)) :=
        Finset.sum_le_sum fun k _ ↦ hstep_sq k
    _ = (∑ k ∈ Finset.range K, (‖x k - z‖ ^ 2 - ‖x (k + 1) - z‖ ^ 2)) +
          ∑ k ∈ Finset.range K, (2 * M * ‖e k‖ + ‖e k‖ ^ 2) :=
        Finset.sum_add_distrib
    _ = (‖x 0 - z‖ ^ 2 - ‖x K - z‖ ^ 2) +
          ∑ k ∈ Finset.range K, (2 * M * ‖e k‖ + ‖e k‖ ^ 2) := by
        rw [Finset.sum_range_sub' (fun k ↦ ‖x k - z‖ ^ 2) K]
    _ ≤ C := by
        have hsum_le := herr_sum.sum_le_tsum (Finset.range K)
          (fun _ _ ↦ add_nonneg (mul_nonneg (by linarith) (norm_nonneg _)) (sq_nonneg _))
        linarith [sq_nonneg ‖x K - z‖]

private lemma tendsto_zero_of_sum_mul_sq_summable_of_le_add {r w ε : ℕ → ℝ}
    (hr0 : ∀ k, 0 ≤ r k) (hw0 : ∀ k, 0 ≤ w k)
    (hdiv : ¬ Summable w) (hsum_w : Summable (fun k ↦ w k * (r k) ^ 2))
    (hε0 : ∀ k, 0 ≤ ε k) (hε_sum : Summable ε)
    (hstep : ∀ k, r (k + 1) ≤ r k + ε k) :
    Tendsto r atTop (𝓝 0) := by
  have hdist_le : ∀ z ∈ ({(0 : ℝ)} : Set ℝ), ∀ k : ℕ,
      dist (r (k + 1)) z ≤ dist (r k) z + ε k := by
    intro z hz k
    rw [Set.mem_singleton_iff] at hz; subst hz
    rw [Real.dist_eq, Real.dist_eq, sub_zero, sub_zero, abs_of_nonneg (hr0 _),
      abs_of_nonneg (hr0 _)]
    exact hstep k
  obtain ⟨l, hl0, hlim⟩ := Optimization.exists_tendsto_infDist_of_dist_le_add
    (Set.singleton_nonempty (0 : ℝ)) hε0 hε_sum hdist_le
  have hlim_r : Tendsto r atTop (𝓝 l) := by
    refine hlim.congr fun k ↦ ?_
    rw [Metric.infDist_singleton, Real.dist_eq, sub_zero, abs_of_nonneg (hr0 k)]
  by_cases hl : l = 0
  · rwa [hl] at hlim_r
  · exfalso
    have hl_pos : 0 < l := lt_of_le_of_ne hl0 (Ne.symm hl)
    obtain ⟨K, hK⟩ := eventually_atTop.mp
      ((tendsto_order.mp hlim_r).1 (l / 2) (half_lt_self hl_pos))
    have hshift_sum : Summable (fun k ↦ w (k + K) * (l / 2) ^ 2) := by
      refine Summable.of_nonneg_of_le (fun k ↦ mul_nonneg (hw0 (k + K)) (sq_nonneg _))
        (fun k ↦ ?_) ((summable_nat_add_iff K).mpr hsum_w)
      have hsq : (l / 2) ^ 2 ≤ (r (k + K)) ^ 2 :=
        pow_le_pow_left₀ (by positivity) (hK (k + K) (Nat.le_add_left K k)).le 2
      exact mul_le_mul_of_nonneg_left hsq (hw0 (k + K))
    have hc_pos : 0 < (l / 2) ^ 2 := by positivity
    have hw_shift : Summable (fun k ↦ w (k + K)) := by
      have hmul := hshift_sum.mul_right ((l / 2) ^ 2)⁻¹
      refine hmul.congr fun k ↦ ?_
      rw [mul_inv_cancel_right₀ hc_pos.ne']
    exact hdiv ((summable_nat_add_iff K).mp hw_shift)

/-- Asymptotic regularity ($x_k - T(x_k) \to 0$) for inexact relaxed Krasnosel'skii–Mann
iterations $x_{k+1} = x_k + \nu_k (T x_k - x_k) + e_k$ of a firmly nonexpansive operator $T$
with $\mathrm{Fix}(T) \neq \emptyset$, $\nu_k \in [0, 2]$,
$\sum_{k=0}^\infty \nu_k(2 - \nu_k) = +\infty$, and $\sum_{k=0}^\infty \|e_k\| < \infty$. -/
theorem tendsto_sub_apply_zero_of_inexactKM {T : H → H}
    (hT : IsFirmlyNonexpansive T) (hfix : (Function.fixedPoints T).Nonempty)
    {ν : ℕ → ℝ} (hν0 : ∀ k, 0 ≤ ν k) (hν2 : ∀ k, ν k ≤ 2)
    (hdiv : ¬ Summable (fun k ↦ ν k * (2 - ν k)))
    {x e : ℕ → H} (he_sum : Summable (fun k ↦ ‖e k‖))
    (hstep : ∀ k, x (k + 1) = x k + ν k • (T (x k) - x k) + e k) :
    Tendsto (fun k ↦ x k - T (x k)) atTop (𝓝 0) := by
  have hsum_w := summable_mul_norm_sub_apply_sq_of_inexactKM hT hfix hν0 hν2 he_sum hstep
  have hT_lip : LipschitzWith 1 T := hT.lipschitzWith_one
  have hr_step : ∀ k, ‖x (k + 1) - T (x (k + 1))‖ ≤ ‖x k - T (x k)‖ + 2 * ‖e k‖ := by
    intro k
    set xbar := krasnoselskiiAvg (ν k) T (x k)
    have hdiff : x (k + 1) - xbar = e k := by
      dsimp only [xbar]; rw [hstep k, krasnoselskiiAvg_eq_add_smul_sub]; abel
    have h1 : ‖x (k + 1) - xbar‖ = ‖e k‖ := by rw [hdiff]
    have h2 : ‖T xbar - T (x (k + 1))‖ ≤ ‖e k‖ := by
      have hlip := hT_lip.dist_le_mul xbar (x (k + 1))
      rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm, norm_sub_rev xbar (x (k + 1)),
        hdiff] at hlip
      simpa only [norm_sub_rev] using hlip
    have h3 : ‖xbar - T xbar‖ ≤ ‖x k - T (x k)‖ :=
      norm_sub_krasnoselskiiAvg_le_of_isFirmlyNonexpansive hT (hν0 k) (hν2 k) (x k)
    have hsplit : x (k + 1) - T (x (k + 1)) =
        (x (k + 1) - xbar) + ((xbar - T xbar) + (T xbar - T (x (k + 1)))) := by abel
    calc ‖x (k + 1) - T (x (k + 1))‖
        ≤ ‖x (k + 1) - xbar‖ + ‖(xbar - T xbar) + (T xbar - T (x (k + 1)))‖ := by
          rw [hsplit]; exact norm_add_le _ _
      _ ≤ ‖x (k + 1) - xbar‖ + (‖xbar - T xbar‖ + ‖T xbar - T (x (k + 1))‖) := by
          gcongr; exact norm_add_le _ _
      _ ≤ ‖x k - T (x k)‖ + 2 * ‖e k‖ := by linarith
  have hnorm_lim := tendsto_zero_of_sum_mul_sq_summable_of_le_add
    (fun k ↦ norm_nonneg (x k - T (x k)))
    (fun k ↦ mul_nonneg (hν0 k) (by linarith [hν2 k]))
    hdiv hsum_w
    (fun k ↦ mul_nonneg (by norm_num) (norm_nonneg (e k)))
    (he_sum.mul_left 2)
    hr_step
  exact tendsto_zero_iff_norm_tendsto_zero.mpr hnorm_lim

/-- Weak convergence of inexact relaxed Krasnosel'skii–Mann iterations
$x_{k+1} = x_k + \nu_k (T x_k - x_k) + e_k$ in a real Hilbert space: under
$\mathrm{Fix}(T) \neq \emptyset$, $\nu_k \in [0, 2]$,
$\sum_{k=0}^\infty \nu_k(2 - \nu_k) = +\infty$, and $\sum_{k=0}^\infty \|e_k\| < \infty$, the
iterates $\{x_k\}$ converge weakly to a unique fixed point $x^\star \in \mathrm{Fix}(T)$. -/
theorem existsUnique_tendsto_toWeakSpace_inexactKM [CompleteSpace H] {T : H → H}
    (hT : IsFirmlyNonexpansive T) (hfix : (Function.fixedPoints T).Nonempty)
    {ν : ℕ → ℝ} (hν0 : ∀ k, 0 ≤ ν k) (hν2 : ∀ k, ν k ≤ 2)
    (hdiv : ¬ Summable (fun k ↦ ν k * (2 - ν k)))
    {x e : ℕ → H} (he_sum : Summable (fun k ↦ ‖e k‖))
    (hstep : ∀ k, x (k + 1) = x k + ν k • (T (x k) - x k) + e k) :
    ∃! xStar : H, xStar ∈ Function.fixedPoints T ∧
      Tendsto (fun k ↦ toWeakSpace ℝ H (x k)) atTop (𝓝 (toWeakSpace ℝ H xStar)) := by
  have hqf := isQuasiFejerMonotone_inexactKM hT hν0 hν2 he_sum hstep
  have hres := tendsto_sub_apply_zero_of_inexactKM hT hfix hν0 hν2 hdiv he_sum hstep
  have hdemi : IsWeaklyDemiclosedAtZero T := hT.isWeaklyDemiclosedAtZero
  have hcluster : Optimization.weakSeqClusterSet x ⊆ Function.fixedPoints T := by
    intro y hy
    rw [Optimization.mem_weakSeqClusterSet_iff] at hy
    obtain ⟨φ, hφ, hlim⟩ := hy
    exact hdemi (fun k ↦ x (φ k)) y hlim (hres.comp hφ.tendsto_atTop)
  obtain ⟨xStar, hxStar_mem, hxStar_lim⟩ :=
    (hqf.exists_mem_and_tendsto_toWeakSpace_iff_clusterSet_subset hfix).mpr hcluster
  refine ⟨xStar, ⟨hxStar_mem, hxStar_lim⟩, fun y ⟨hy_mem, hy_lim⟩ ↦ ?_⟩
  have hy_cl : y ∈ Optimization.weakSeqClusterSet x :=
    Optimization.mem_weakSeqClusterSet_iff.mpr ⟨id, strictMono_id, hy_lim⟩
  have hx_cl : xStar ∈ Optimization.weakSeqClusterSet x :=
    Optimization.mem_weakSeqClusterSet_iff.mpr ⟨id, strictMono_id, hxStar_lim⟩
  exact Optimization.eq_of_mem_weakSeqClusterSet_of_forall_tendsto_norm_sub
    (fun z hz ↦ let ⟨l, _, hl⟩ := hqf.exists_tendsto_norm_sub hz; ⟨l, hl⟩)
    hy_mem hxStar_mem hy_cl hx_cl

end InexactKM

/-! ### Inexact Relaxed Douglas–Rachford Splitting (Combettes 2004, Corollary 5.2) -/

section InexactDR

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- **Inexact relaxed Douglas–Rachford splitting** (Combettes 2004, Corollary 5.2): let $A, B$ be
maximally monotone operators on a real Hilbert space $H$ with $0 \in (A + B)(z)$ feasible, let
$\gamma > 0$, let $\nu_k \in [0, 2]$ satisfy $\sum_{k=0}^\infty \nu_k(2 - \nu_k) = +\infty$, and
let $\{a_k\}, \{b_k\}$ satisfy $\sum_{k=0}^\infty \nu_k(\|a_k\| + \|b_k\|) < +\infty$. Then the
sequence
$$x_{k+1} = x_k + \nu_k \bigl(J_{\gamma A}\bigl(2(J_{\gamma B}(x_k) + b_k) - x_k\bigr) + a_k -
  (J_{\gamma B}(x_k) + b_k)\bigr)$$
converges weakly to a unique fixed point $x^\star$ of `douglasRachfordOp A B γ`, and
$J_{\gamma B}(x^\star) \in \mathrm{zer}(A + B)$. -/
theorem existsUnique_tendsto_toWeakSpace_inexactDR {A B : H → Set H}
    (hA : IsMaximalMonotone A) (hB : IsMaximalMonotone B)
    (hzer : (zeroSet (opAdd A B)).Nonempty)
    {γ : ℝ} (hγ : 0 < γ)
    {ν : ℕ → ℝ} (hν0 : ∀ k, 0 ≤ ν k) (hν2 : ∀ k, ν k ≤ 2)
    (hdiv : ¬ Summable (fun k ↦ ν k * (2 - ν k)))
    {x a b : ℕ → H}
    (herr : Summable (fun k ↦ ν k * (‖a k‖ + ‖b k‖)))
    (hstep : ∀ k, x (k + 1) = x k + ν k •
      (resolvent A γ ((2 : ℝ) • (resolvent B γ (x k) + b k) - x k) + a k -
        (resolvent B γ (x k) + b k))) :
    ∃! xStar : H, xStar ∈ Function.fixedPoints (douglasRachfordOp A B γ) ∧
      resolvent B γ xStar ∈ zeroSet (opAdd A B) ∧
      Tendsto (fun k ↦ toWeakSpace ℝ H (x k)) atTop (𝓝 (toWeakSpace ℝ H xStar)) := by
  let T := douglasRachfordOp A B γ
  have hT : IsFirmlyNonexpansive T := isFirmlyNonexpansive_douglasRachfordOp hA hB hγ
  have hfix : (Function.fixedPoints T).Nonempty := by
    obtain ⟨z, hz⟩ := hzer
    obtain ⟨wStar, hwStar, _⟩ :=
      (mem_zeroSet_opAdd_iff_exists_fixedPoint_drOperator hA hB hγ one_ne_zero).mp hz
    refine ⟨wStar, ?_⟩
    rw [Function.mem_fixedPoints_iff] at hwStar ⊢
    rw [drOperator_eq_add_smul_sub, one_smul] at hwStar
    dsimp only [T]
    rw [douglasRachfordOp_apply]
    have hsub := congrArg (fun u : H ↦ u - wStar) hwStar
    rw [add_sub_cancel_left, sub_self, sub_eq_zero] at hsub
    rw [hsub, add_sub_cancel_left]
  let e : ℕ → H := fun k ↦ ν k •
    ((resolvent A γ ((2 : ℝ) • (resolvent B γ (x k) + b k) - x k) -
      resolvent A γ ((2 : ℝ) • resolvent B γ (x k) - x k)) + (a k - b k))
  have hstep_km : ∀ k, x (k + 1) = x k + ν k • (T (x k) - x k) + e k := by
    intro k
    rw [hstep k]
    dsimp only [T, e]
    rw [douglasRachfordOp_apply, add_assoc]
    congr 1
    rw [← smul_add]
    congr 1
    abel
  have hRA_lip : LipschitzWith 1 (resolvent A γ) :=
    (hA.isFirmlyNonexpansive_resolvent hγ).lipschitzWith_one
  have he_norm : ∀ k, ‖e k‖ ≤ 3 * (ν k * (‖a k‖ + ‖b k‖)) := by
    intro k
    dsimp only [e]
    rw [norm_smul, Real.norm_of_nonneg (hν0 k)]
    have hdiff_arg : ((2 : ℝ) • (resolvent B γ (x k) + b k) - x k) -
        ((2 : ℝ) • resolvent B γ (x k) - x k) = (2 : ℝ) • b k := by
      rw [smul_add]; abel
    have hRA_le : ‖resolvent A γ ((2 : ℝ) • (resolvent B γ (x k) + b k) - x k) -
        resolvent A γ ((2 : ℝ) • resolvent B γ (x k) - x k)‖ ≤ 2 * ‖b k‖ := by
      have hlip := hRA_lip.dist_le_mul
        ((2 : ℝ) • (resolvent B γ (x k) + b k) - x k) ((2 : ℝ) • resolvent B γ (x k) - x k)
      rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm, hdiff_arg, norm_smul,
        Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at hlip
      exact hlip
    have hab : ‖a k - b k‖ ≤ ‖a k‖ + ‖b k‖ := norm_sub_le _ _
    have htri : ‖(resolvent A γ ((2 : ℝ) • (resolvent B γ (x k) + b k) - x k) -
        resolvent A γ ((2 : ℝ) • resolvent B γ (x k) - x k)) + (a k - b k)‖ ≤
        3 * (‖a k‖ + ‖b k‖) := by
      have hadd := norm_add_le
        (resolvent A γ ((2 : ℝ) • (resolvent B γ (x k) + b k) - x k) -
          resolvent A γ ((2 : ℝ) • resolvent B γ (x k) - x k)) (a k - b k)
      have ha0 : 0 ≤ ‖a k‖ := norm_nonneg _
      have hb0 : 0 ≤ ‖b k‖ := norm_nonneg _
      linarith
    calc ν k * ‖(resolvent A γ ((2 : ℝ) • (resolvent B γ (x k) + b k) - x k) -
            resolvent A γ ((2 : ℝ) • resolvent B γ (x k) - x k)) + (a k - b k)‖
        ≤ ν k * (3 * (‖a k‖ + ‖b k‖)) := mul_le_mul_of_nonneg_left htri (hν0 k)
      _ = 3 * (ν k * (‖a k‖ + ‖b k‖)) := by ring
  have he_sum : Summable (fun k ↦ ‖e k‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) he_norm (herr.mul_left 3)
  obtain ⟨xStar, ⟨hxStar_fix, hxStar_lim⟩, huniq⟩ :=
    existsUnique_tendsto_toWeakSpace_inexactKM hT hfix hν0 hν2 hdiv he_sum hstep_km
  have hxStar_dr1 : xStar ∈ Function.fixedPoints (drOperator A B γ 1) := by
    change T xStar = xStar at hxStar_fix
    change drOperator A B γ 1 xStar = xStar
    dsimp only [T] at hxStar_fix
    rw [drOperator_eq_add_smul_sub, one_smul]
    rw [douglasRachfordOp_apply] at hxStar_fix
    have hsub :
        resolvent A γ ((2 : ℝ) • resolvent B γ xStar - xStar) - resolvent B γ xStar = 0 := by
      have h := congrArg (fun u : H ↦ u - xStar) hxStar_fix
      rw [sub_self] at h
      abel_nf at h ⊢
      exact h
    rw [hsub, add_zero]
  have hxStar_zer : resolvent B γ xStar ∈ zeroSet (opAdd A B) :=
    resolvent_mem_zeroSet_opAdd_of_mem_fixedPoints_drOperator hA hB hγ one_ne_zero hxStar_dr1
  exact ⟨xStar, ⟨hxStar_fix, hxStar_zer, hxStar_lim⟩,
    fun y ⟨hy_fix, _, hy_lim⟩ ↦ huniq y ⟨hy_fix, hy_lim⟩⟩

end InexactDR

/-! ### Non-Vacuity and Sharpness Witnesses -/

section Witnesses

private lemma not_summable_const_one : ¬ Summable (fun _ : ℕ ↦ (1 : ℝ)) := by
  intro h
  have h0 := h.tendsto_atTop_zero
  rw [tendsto_const_nhds_iff] at h0
  norm_num at h0

/-- Concrete intended-domain convergence witness on $\mathbb{R}$: for $A = \widehat{\mathrm{Id}}$,
$B = \widehat{0}$, $\gamma = 1$, $\nu_k = 1$, and summable geometric error $a_k = (1/2)^k$,
$b_k = 0$, the inexact Douglas–Rachford sequence starting at $x_0 = 1$ converges to $0$ with
$J_B(0) = 0 \in \mathrm{zer}(A + B)$. -/
theorem exists_nontrivial_inexactDR_convergence_witness :
    ∃ (A B : ℝ → Set ℝ) (x a b : ℕ → ℝ) (xStar : ℝ),
      IsMaximalMonotone A ∧ IsMaximalMonotone B ∧
      (zeroSet (opAdd A B)).Nonempty ∧
      x 0 = 1 ∧ xStar = 0 ∧ resolvent B 1 xStar ∈ zeroSet (opAdd A B) ∧
      (∀ k, x (k + 1) = x k + (1 : ℝ) •
        (resolvent A 1 ((2 : ℝ) • (resolvent B 1 (x k) + b k) - x k) + a k -
          (resolvent B 1 (x k) + b k))) ∧
      Tendsto x atTop (𝓝 xStar) := by
  let A : ℝ → Set ℝ := ofFun id
  let B : ℝ → Set ℝ := ofFun 0
  let a : ℕ → ℝ := fun k ↦ (1 / 2 : ℝ) ^ k
  let b : ℕ → ℝ := fun _ ↦ 0
  let x : ℕ → ℝ := Nat.rec (1 : ℝ) fun k prev ↦
    prev + (1 : ℝ) • (resolvent A 1 ((2 : ℝ) • (resolvent B 1 prev + b k) - prev) + a k -
      (resolvent B 1 prev + b k))
  have hA : IsMaximalMonotone A := isMaximalMonotone_ofFun_id
  have hB : IsMaximalMonotone B := isMaximalMonotone_zero
  have hzer : (zeroSet (opAdd A B)).Nonempty :=
    ⟨0, mem_zeroSet_iff.mpr ⟨0, rfl, 0, rfl, add_zero 0⟩⟩
  have hstep : ∀ k, x (k + 1) = x k + (1 : ℝ) •
      (resolvent A 1 ((2 : ℝ) • (resolvent B 1 (x k) + b k) - x k) + a k -
        (resolvent B 1 (x k) + b k)) := fun _ ↦ rfl
  have herr : Summable (fun k ↦ (1 : ℝ) * (‖a k‖ + ‖b k‖)) := by
    have hg : Summable (fun k : ℕ ↦ (1 / 2 : ℝ) ^ k) :=
      summable_geometric_of_lt_one (by norm_num) (by norm_num)
    refine hg.congr fun k ↦ ?_
    simp [a, b]
  have hdiv : ¬ Summable (fun _ : ℕ ↦ (1 : ℝ) * (2 - (1 : ℝ))) := by
    norm_num
    exact not_summable_const_one
  obtain ⟨xStar, ⟨hxStar_fix, hxStar_zer, hxStar_weak⟩, _⟩ :=
    existsUnique_tendsto_toWeakSpace_inexactDR hA hB hzer zero_lt_one
      (fun _ ↦ zero_le_one) (fun _ ↦ by norm_num) hdiv herr hstep
  have hxStar_zero : xStar = 0 := by
    rw [Function.mem_fixedPoints_iff, douglasRachfordOp_apply, resolvent_ofFun_zero] at hxStar_fix
    have hspec := hA.sub_resolvent_mem zero_lt_one ((2 : ℝ) • xStar - xStar)
    have hres_eq : resolvent A 1 ((2 : ℝ) • xStar - xStar) = xStar := by linarith
    rw [hres_eq, inv_one, one_smul, mem_ofFun_iff, id_eq, smul_eq_mul] at hspec
    linarith
  have hx_tendsto : Tendsto x atTop (𝓝 xStar) := by
    have hev := TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hxStar_weak
      (InnerProductSpace.toDual ℝ ℝ 1)
    simpa using hev
  exact ⟨A, B, x, a, b, xStar, hA, hB, hzer, rfl, hxStar_zero, hxStar_zer, hstep, hx_tendsto⟩

/-- Sharpness counterexample for non-summable errors: for $A = \widehat{\mathrm{Id}}$,
$B = \widehat{0}$, $\gamma = 1$, $\nu_k = 1$, and constant nonzero error $a_k = 1$, $b_k = 0$
(so $\sum_k \nu_k (\|a_k\| + \|b_k\|) = +\infty$), starting at $x_0 = 2$ yields $x_k = 2$ for all
$k$, failing to converge to the unique fixed point $0$. -/
theorem exists_nontrivial_inexactDR_nonconvergent_of_nonsummable_error :
    ∃ (A B : ℝ → Set ℝ) (x a b : ℕ → ℝ),
      IsMaximalMonotone A ∧ IsMaximalMonotone B ∧
      (zeroSet (opAdd A B)).Nonempty ∧
      ¬ Summable (fun k ↦ (1 : ℝ) * (‖a k‖ + ‖b k‖)) ∧
      2 ∉ Function.fixedPoints (douglasRachfordOp A B 1) ∧
      (∀ k, x (k + 1) = x k + (1 : ℝ) •
        (resolvent A 1 ((2 : ℝ) • (resolvent B 1 (x k) + b k) - x k) + a k -
          (resolvent B 1 (x k) + b k))) ∧
      ∀ k, x k = 2 := by
  let A : ℝ → Set ℝ := ofFun id
  let B : ℝ → Set ℝ := ofFun 0
  let a : ℕ → ℝ := fun _ ↦ 1
  let b : ℕ → ℝ := fun _ ↦ 0
  let x : ℕ → ℝ := Nat.rec (2 : ℝ) fun k prev ↦
    prev + (1 : ℝ) • (resolvent A 1 ((2 : ℝ) • (resolvent B 1 prev + b k) - prev) + a k -
      (resolvent B 1 prev + b k))
  have hA : IsMaximalMonotone A := isMaximalMonotone_ofFun_id
  have hB : IsMaximalMonotone B := isMaximalMonotone_zero
  have hzer : (zeroSet (opAdd A B)).Nonempty :=
    ⟨0, mem_zeroSet_iff.mpr ⟨0, rfl, 0, rfl, add_zero 0⟩⟩
  have hresA : ∀ z : ℝ, resolvent A 1 z = (1 / 2 : ℝ) * z := by
    intro z
    symm
    rw [hA.eq_resolvent_iff_mem zero_lt_one, inv_one, one_smul, mem_ofFun_iff, id_eq]
    ring
  have hnot_fix : 2 ∉ Function.fixedPoints (douglasRachfordOp A B 1) := by
    rw [Function.mem_fixedPoints_iff, douglasRachfordOp_apply, resolvent_ofFun_zero, hresA]
    norm_num
  have hx_two : ∀ k, x k = 2 := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
        have hstep_k : x (k + 1) = x k + (1 : ℝ) •
            (resolvent A 1 ((2 : ℝ) • (resolvent B 1 (x k) + b k) - x k) + a k -
              (resolvent B 1 (x k) + b k)) := rfl
        rw [hstep_k, ih]
        simp [B, a, b, hresA]
        ring
  refine ⟨A, B, x, a, b, hA, hB, hzer, ?_, hnot_fix, fun _ ↦ rfl, hx_two⟩
  simp only [a, b, norm_one, norm_zero, add_zero, one_mul]
  exact not_summable_const_one

end Witnesses

end MonotoneOperator
