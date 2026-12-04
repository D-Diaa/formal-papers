module

public import PaperLib.NumberTheory.Automorphic.JacquetShalikaBound.CompleteSymmetricPole
public import PaperLib.NumberTheory.Automorphic.JacquetShalikaBound.CasselmanShalikaMirabolic
public import PaperLib.NumberTheory.Automorphic.JacquetShalikaBound.LocalRankinEuler

import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# The Jacquet–Shalika Satake Bound and Unramified Rankin–Selberg Euler Convergence

For a generic unitary irreducible admissible unramified representation $\pi_v$ of
$\mathrm{GL}_{n+1}(F_v)$ ($n \ge 1$) over a non-archimedean local field $F_v$ of residue
cardinality $q_v > 1$, restriction of the normalized spherical Whittaker function $W_v^\circ$ to
the mirabolic subgroup $P_{n+1}(F_v)$ embeds $\pi_v$ into its unitary Kirillov space
$L^2(N_{n+1}(F_v) \backslash P_{n+1}(F_v))$. Following H. Jacquet and J. A. Shalika (1981, *On
Euler products and the classification of automorphic representations I & II*, Amer. J. Math. 103,
499–558 and 777–815) and S. Gelbart and F. Shahidi (1988, *Analytic Properties of Automorphic
L-Functions*, Academic Press, Chapter I), this module synthesizes the Casselman–Shalika spherical
Whittaker formula, the complete-symmetric local $L^2$-pole criterion, and the analytic theory of
unramified Rankin–Selberg tensor-product Euler factors under standard Lean axioms:

1. **Hook Schur ↔ complete homogeneous symmetric polynomial bridge**: along the single-row hook
   coweights $\omega_{n, k} = (k, 0, \dots, 0) \in \mathbb{N}^{n+1}$, the Gelfand–Tsetlin
   branching Schur polynomial `coweightSchur (n + 1) (hookCoweight n k) α` coincides identically
   with the complete homogeneous symmetric polynomial `satakeCompleteSym (n + 1) α k`, yielding
   the exact spherical Whittaker hook evaluation
   $W_v^\circ(\omega_{n, k}) = q_v^{-n k / 2} h_k(\alpha_v)$, the Shintani–Casselman–Shalika
   standard Euler identity, and the complete-symmetric Bessel inequality
   $\sum_{k=0}^\infty \|h_k(\alpha_v)\|^2 q_v^{-k} \le \|W_v^\circ\|_{\mathcal{K}}^2$.
2. **Headline Jacquet–Shalika bound and unitary critical strip**: for every $n \ge 1$, every
   unramified mirabolic Kirillov model forces the strict Satake bound $\|\alpha_{v,i}\| <
   \sqrt{q_v}$ (`jacquet_shalika_satake_bound`), characterizing existence of an unramified
   mirabolic Kirillov space among invertible Satake tuples, and when $\alpha_v$ is Hermitian
   self-dual, every Satake parameter lies strictly inside the open unitary strip
   $q_v^{-1/2} < \|\alpha_{v,i}\| < q_v^{1/2}$ (`jacquet_shalika_unitary_strip`), equivalently
   $|\log \|\alpha_{v,i}\| / \log q_v| < 1 / 2$ (`jacquet_shalika_log_exponent_bound`).
3. **Local Rankin–Selberg Whittaker pairing and Euler convergence across $\mathrm{Re}(s) \ge 1$**:
   for any pair of unramified mirabolic Kirillov models on $\mathrm{GL}_{n+1} \times
   \mathrm{GL}_{m+1}$ ($n, m \ge 1$), the diagonal hook Whittaker series converges absolutely on
   an open half-plane $\mathrm{Re}(s) > 1 - \delta$ ($\delta > 0$) with explicit Cauchy–Schwarz
   bound $\|W_{1,\mathrm{sph}}\|_{\mathcal{K}} \|W_{2,\mathrm{sph}}\|_{\mathcal{K}}$ on
   $\mathrm{Re}(s) \ge 1$, and the local Rankin–Selberg Euler factor `localRankinEulerS` (as well
   as any finite product or reciprocal finite product over bad/excised unramified places) is
   holomorphic and non-vanishing across $\mathrm{Re}(s) > 1 - \delta$, with real self-Rankin
   positivity $\ge 1$ on $\sigma \ge 1$.
4. **Global unramified mirabolic families, non-vacuity witnesses, and boundary/rank sharpness**:
   place-indexed global families (`UnramifiedMirabolicFamily`),
   unconditional tempered ($\mathrm{GL}_2 \times \mathrm{GL}_3$ and `natTemperedGL3MirabolicFamily`)
   and non-tempered complementary series ($\mathrm{GL}_2$ at $(q^{1/4}, q^{-1/4})$ and
   `natComplementaryMirabolicFamily`) witnesses, boundary failure at the
   non-generic $\mathrm{GL}_2$ trivial representation $(\sqrt{q}, (\sqrt{q})^{-1})$ where a pole
   appears at $s = 1$, and rank-$1$ ($\mathrm{GL}_1$, $n = 0$) sharpness demonstrating that
   non-abelian mirabolic restriction ($n \ge 1$) is essential.

## Main declarations

- `AutomorphicForm.coweightSchur_hookCoweight_eq_satakeCompleteSym`,
  `AutomorphicForm.casselmanShalikaVal_hookCoweight`,
  `AutomorphicForm.wSph_hookCoweight_eq_zpow`,
  `AutomorphicForm.wSph_hookCoweight_eq_rpow`,
  `AutomorphicForm.hasSum_wSph_hookCoweight_standard_euler`,
  `AutomorphicForm.summable_satakeCompleteSym_sq_of_kirillovSpace`,
  `AutomorphicForm.tsum_satakeCompleteSym_sq_le_kirillovNormSq`,
  `AutomorphicForm.norm_satakeCompleteSym_le_sqrt_kirillovNormSq_mul`
- `AutomorphicForm.jacquet_shalika_satake_bound`,
  `AutomorphicForm.jacquet_shalika_satake_bound_succ`,
  `AutomorphicForm.jacquet_shalika_bound_glN`,
  `AutomorphicForm.nonempty_mirabolicKirillovSpace_iff_norm_lt_sqrt`,
  `AutomorphicForm.nonempty_mirabolicKirillovSpace_iff_pos_and_lt_sqrt`,
  `AutomorphicForm.nonempty_mirabolicKirillovSpace_iff_summable_satakeCompleteSym`,
  `AutomorphicForm.jacquet_shalika_unitary_strip`,
  `AutomorphicForm.jacquet_shalika_log_exponent_bound`
- `AutomorphicForm.localHookWhittakerTerm`,
  `AutomorphicForm.localHookWhittakerSeries`,
  `AutomorphicForm.exists_re_margin_summable_localHookWhittaker`,
  `AutomorphicForm.summable_norm_localHookWhittaker_of_kirillovSpace`,
  `AutomorphicForm.norm_localHookWhittakerSeries_le_sqrt_kirillovNormSq`,
  `AutomorphicForm.exists_re_margin_localRankin_of_kirillovSpace`,
  `AutomorphicForm.localRankinEulerS_ne_zero_of_mirabolicKirillov`,
  `AutomorphicForm.differentiableAt_localRankinEulerS_of_mirabolicKirillov`,
  `AutomorphicForm.localRankinEulerS_eq_exp_tsum_powerSum_of_mirabolicKirillov`,
  `AutomorphicForm.self_localRankinEulerS_pos_of_mirabolicKirillov`,
  `AutomorphicForm.exists_re_margin_prod_localRankinEulerS_of_mirabolicKirillov`,
  `AutomorphicForm.differentiableAt_inv_prod_localRankinEulerS_of_mirabolicKirillov`
- `AutomorphicForm.UnramifiedMirabolicFamily`,
  `AutomorphicForm.natComplementaryMirabolicFamily`,
  `AutomorphicForm.natTemperedGL3MirabolicFamily`,
  `AutomorphicForm.tempered_gl2_gl3_mirabolic_witness`,
  `AutomorphicForm.gl2_complementary_series_strict_strip_witness`,
  `AutomorphicForm.gl2_trivial_rep_boundary_sharpness`,
  `AutomorphicForm.mkGL1MirabolicKirillovSpace`,
  `AutomorphicForm.exists_gl1_kirillovSpace_norm_gt_sqrt`,
  `AutomorphicForm.gl1_kirillovSpace_rankin_pole_at_one`
-/

@[expose] public section

namespace AutomorphicForm

open Finset
open scoped Topology

/-! ### 1. Hook Schur ↔ Complete Symmetric Polynomials and the Spherical Hook Bessel Inequality -/

section HookSchurBridge

/-- **Hook Schur–Complete Symmetric Identity**: for every $n, k \in \mathbb{N}$ and Satake tuple
$\alpha : \mathrm{Fin}\,(n + 1) \to \mathbb{C}$, the Gelfand–Tsetlin coweight Schur polynomial on
the single-row hook coweight $\omega_{n, k} = (k, 0, \dots, 0)$ equals the degree-$k$ complete
homogeneous symmetric polynomial $h_k(\alpha)$. -/
theorem coweightSchur_hookCoweight_eq_satakeCompleteSym (n k : ℕ) (α : Fin (n + 1) → ℂ) :
    coweightSchur (n + 1) (hookCoweight n k) α = satakeCompleteSym (n + 1) α k := by
  revert k α
  induction n with
  | zero =>
    intro k α
    rw [coweightSchur_hookCoweight_zero, satakeCompleteSym_fin_one]
  | succ m ih =>
    intro k α
    rw [coweightSchur_hookCoweight_succ, satakeCompleteSym_succ_vars_eq_sum_range (m + 1) α k]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [ih j (Fin.init α), mul_comm]

/-- For $n \ge 1$, evaluating `AutomorphicForm.coweightSchur` on the mirabolic embedding of the
effective hook coweight $\eta_{n, k}$ recovers $h_k(\alpha)$. -/
theorem coweightSchur_mirabolicEmbed_hookEffectiveCoweight {n : ℕ} (hn : 1 ≤ n) (k : ℕ)
    (α : Fin (n + 1) → ℂ) :
    coweightSchur (n + 1) (mirabolicTorusEmbed n (hookEffectiveCoweight n k).1) α =
      satakeCompleteSym (n + 1) α k := by
  rw [mirabolicEmbed_hookEffectiveCoweight hn, coweightSchur_hookCoweight_eq_satakeCompleteSym]

/-- Degree-$1$ fundamental hook Schur trace identity:
$s_{\omega_{n, 1}}(\alpha) = \sum_{i=0}^n \alpha_i$. -/
theorem coweightSchur_hookCoweight_one_deg (n : ℕ) (α : Fin (n + 1) → ℂ) :
    coweightSchur (n + 1) (hookCoweight n 1) α = ∑ i : Fin (n + 1), α i := by
  rw [coweightSchur_hookCoweight_eq_satakeCompleteSym, satakeCompleteSym_one_deg]

/-- Weyl-group $\mathfrak{S}_{n+1}$ invariance of single-row hook Schur polynomials. -/
theorem coweightSchur_hookCoweight_comp_equiv (n k : ℕ) (α : Fin (n + 1) → ℂ)
    (σ : Equiv.Perm (Fin (n + 1))) :
    coweightSchur (n + 1) (hookCoweight n k) (α ∘ σ) =
      coweightSchur (n + 1) (hookCoweight n k) α := by
  rw [coweightSchur_hookCoweight_eq_satakeCompleteSym,
    coweightSchur_hookCoweight_eq_satakeCompleteSym, satakeCompleteSym_comp_equiv]

/-- Complex conjugation of a single-row hook Schur polynomial acts via `conjSatake`. -/
theorem star_coweightSchur_hookCoweight (n k : ℕ) (α : Fin (n + 1) → ℂ) :
    star (coweightSchur (n + 1) (hookCoweight n k) α) =
      coweightSchur (n + 1) (hookCoweight n k) (conjSatake (n + 1) α) := by
  rw [coweightSchur_hookCoweight_eq_satakeCompleteSym, star_satakeCompleteSym,
    coweightSchur_hookCoweight_eq_satakeCompleteSym, ← conjSatake_def]

/-- Rational generating series of single-row hook Schur polynomials inside the open polydisc
$\max_i \|\alpha_i z\| < 1$. -/
theorem hasSum_hook_coweightSchur_mul_pow (n : ℕ) (α : Fin (n + 1) → ℂ) (z : ℂ)
    (hz : ∀ i : Fin (n + 1), ‖α i * z‖ < 1) :
    HasSum (fun k : ℕ ↦ coweightSchur (n + 1) (hookCoweight n k) α * z ^ k)
      (satakeEulerFactor (n + 1) α z) := by
  refine (hasSum_satakeCompleteSym_mul_pow (n + 1) α z hz).congr_fun fun k ↦ ?_
  rw [coweightSchur_hookCoweight_eq_satakeCompleteSym]

/-- Infinite-sum evaluation $\sum_{k=0}^\infty s_{\omega_{n, k}}(\alpha) z^k =
(\prod_{i=0}^n (1 - \alpha_i z))^{-1}$ inside $\max_i \|\alpha_i z\| < 1$. -/
theorem tsum_hook_coweightSchur_mul_pow (n : ℕ) (α : Fin (n + 1) → ℂ) (z : ℂ)
    (hz : ∀ i : Fin (n + 1), ‖α i * z‖ < 1) :
    (∑' k : ℕ, coweightSchur (n + 1) (hookCoweight n k) α * z ^ k) =
      satakeEulerFactor (n + 1) α z :=
  (hasSum_hook_coweightSchur_mul_pow n α z hz).tsum_eq

private lemma sqrt_zpow_neg_mul_eq_rpow {q : ℝ} (hq : 0 < q) (n k : ℕ) :
    (Real.sqrt q) ^ (-((n : ℤ) * (k : ℤ))) = q ^ (-(n : ℝ) * (k : ℝ) / 2) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_intCast (q ^ (1 / 2 : ℝ)), ← Real.rpow_mul hq.le]
  congr 1
  push_cast
  ring

/-- Casselman–Shalika spherical Whittaker evaluation on the single-row hook coweight
$\omega_{n, k}$: $W_{q, \alpha}^\circ(\omega_{n, k}) = (\sqrt{q})^{-n k} h_k(\alpha)$. -/
theorem casselmanShalikaVal_hookCoweight (n k : ℕ) (q : ℝ) (α : Fin (n + 1) → ℂ) :
    casselmanShalikaVal (n + 1) q α (fun i ↦ (hookCoweight n k i : ℤ)) =
      (((Real.sqrt q) ^ (-((n : ℤ) * (k : ℤ))) : ℝ) : ℂ) * satakeCompleteSym (n + 1) α k := by
  rw [casselmanShalikaVal_natCast_of_antitone q α (antitone_hookCoweight n k),
    twoRhoWeight_hookCoweight, coweightSchur_hookCoweight_eq_satakeCompleteSym]

/-- Real-exponent form of `AutomorphicForm.casselmanShalikaVal_hookCoweight` for $q > 0$:
$W_{q, \alpha}^\circ(\omega_{n, k}) = q^{-n k / 2} h_k(\alpha)$. -/
theorem casselmanShalikaVal_hookCoweight_rpow (n k : ℕ) {q : ℝ} (hq : 0 < q)
    (α : Fin (n + 1) → ℂ) :
    casselmanShalikaVal (n + 1) q α (fun i ↦ (hookCoweight n k i : ℤ)) =
      ((q ^ (-(n : ℝ) * (k : ℝ) / 2) : ℝ) : ℂ) * satakeCompleteSym (n + 1) α k := by
  rw [casselmanShalikaVal_hookCoweight, sqrt_zpow_neg_mul_eq_rpow hq]

/-- Spherical Whittaker hook evaluation in `zpow` form for any
`UnramifiedMirabolicKirillovSpace`. -/
theorem wSph_hookCoweight_eq_zpow {n : ℕ} {q : ℝ} {α : Fin (n + 1) → ℂ}
    (M : UnramifiedMirabolicKirillovSpace n q α) (k : ℕ) :
    M.wSph (fun i ↦ (hookCoweight n k i : ℤ)) =
      (((Real.sqrt q) ^ (-((n : ℤ) * (k : ℤ))) : ℝ) : ℂ) * satakeCompleteSym (n + 1) α k := by
  rw [M.w_sph_eq, casselmanShalikaVal_hookCoweight]

/-- Spherical Whittaker hook evaluation in real-power form for any
`UnramifiedMirabolicKirillovSpace`:
$W_{\mathrm{sph}}(\omega_{n, k}) = q^{-n k / 2} h_k(\alpha)$. -/
theorem wSph_hookCoweight_eq_rpow {n : ℕ} {q : ℝ} {α : Fin (n + 1) → ℂ}
    (M : UnramifiedMirabolicKirillovSpace n q α) (k : ℕ) :
    M.wSph (fun i ↦ (hookCoweight n k i : ℤ)) =
      ((q ^ (-(n : ℝ) * (k : ℝ) / 2) : ℝ) : ℂ) * satakeCompleteSym (n + 1) α k := by
  rw [M.w_sph_eq, casselmanShalikaVal_hookCoweight_rpow n k (zero_lt_one.trans M.one_lt_q)]

/-- **Shintani–Casselman–Shalika Unramified Standard $L$-Integral Identity**: weighting the
spherical Whittaker values along single-row hook coweights by the modular torus factor
$q^{n k / 2} q^{-k s}$ sums to the local degree-$(n + 1)$ Satake Euler factor whenever
$\max_i \|\alpha_i q^{-s}\| < 1$. -/
theorem hasSum_wSph_hookCoweight_standard_euler {n : ℕ} {q : ℝ} {α : Fin (n + 1) → ℂ}
    (M : UnramifiedMirabolicKirillovSpace n q α) {s : ℂ}
    (hs : ∀ i : Fin (n + 1), ‖α i * (q : ℂ) ^ (-s)‖ < 1) :
    HasSum
      (fun k : ℕ ↦ M.wSph (fun i ↦ (hookCoweight n k i : ℤ)) *
        ((q ^ ((n : ℝ) * (k : ℝ) / 2) : ℝ) : ℂ) * ((q : ℂ) ^ (-s)) ^ k)
      (satakeEulerFactor (n + 1) α ((q : ℂ) ^ (-s))) := by
  have hq0 : 0 < q := zero_lt_one.trans M.one_lt_q
  refine (hasSum_satakeCompleteSym_mul_pow (n + 1) α ((q : ℂ) ^ (-s)) hs).congr_fun fun k ↦ ?_
  rw [wSph_hookCoweight_eq_rpow M k]
  have hcancel : q ^ (-(n : ℝ) * (k : ℝ) / 2) * q ^ ((n : ℝ) * (k : ℝ) / 2) = 1 := by
    rw [← Real.rpow_add hq0]
    have hzero : -(n : ℝ) * (k : ℝ) / 2 + (n : ℝ) * (k : ℝ) / 2 = 0 := by ring
    rw [hzero, Real.rpow_zero]
  calc
    ((q ^ (-(n : ℝ) * (k : ℝ) / 2) : ℝ) : ℂ) * satakeCompleteSym (n + 1) α k *
          ((q ^ ((n : ℝ) * (k : ℝ) / 2) : ℝ) : ℂ) * ((q : ℂ) ^ (-s)) ^ k
        = (((q ^ (-(n : ℝ) * (k : ℝ) / 2) * q ^ ((n : ℝ) * (k : ℝ) / 2) : ℝ) : ℂ) *
            satakeCompleteSym (n + 1) α k) * ((q : ℂ) ^ (-s)) ^ k := by
          push_cast
          ring
    _ = (((1 : ℝ) : ℂ) * satakeCompleteSym (n + 1) α k) * ((q : ℂ) ^ (-s)) ^ k := by
          rw [hcancel]
    _ = satakeCompleteSym (n + 1) α k * ((q : ℂ) ^ (-s)) ^ k := by
          simp

/-- Complete-symmetric $L^2$-summability deduced from an `UnramifiedMirabolicKirillovSpace` for
$n \ge 1$ ($\mathrm{GL}_{n+1}$ with $n + 1 \ge 2$). -/
theorem summable_satakeCompleteSym_sq_of_kirillovSpace {n : ℕ} (hn : 1 ≤ n) {q : ℝ}
    {α : Fin (n + 1) → ℂ} (M : UnramifiedMirabolicKirillovSpace n q α) :
    Summable fun k : ℕ ↦ ‖satakeCompleteSym (n + 1) α k‖ ^ 2 / q ^ k := by
  refine (summable_hook_coweightSchur_of_kirillovSpace hn M).congr fun k ↦ ?_
  rw [coweightSchur_hookCoweight_eq_satakeCompleteSym]

/-- **Spherical Complete-Symmetric Bessel Inequality**: for $n \ge 1$ and any
`M : UnramifiedMirabolicKirillovSpace n q α`,
$\sum_{k=0}^\infty \|h_k(\alpha)\|^2 / q^k \le \|W_{\mathrm{sph}}\|_{\mathcal{K}}^2$. -/
theorem tsum_satakeCompleteSym_sq_le_kirillovNormSq {n : ℕ} (hn : 1 ≤ n) {q : ℝ}
    {α : Fin (n + 1) → ℂ} (M : UnramifiedMirabolicKirillovSpace n q α) :
    (∑' k : ℕ, ‖satakeCompleteSym (n + 1) α k‖ ^ 2 / q ^ k) ≤ kirillovNormSq M := by
  have heq : (∑' k : ℕ, ‖satakeCompleteSym (n + 1) α k‖ ^ 2 / q ^ k) =
      ∑' k : ℕ, ‖coweightSchur (n + 1) (hookCoweight n k) α‖ ^ 2 / q ^ k := by
    refine tsum_congr fun k ↦ ?_
    rw [coweightSchur_hookCoweight_eq_satakeCompleteSym]
  rw [heq]
  exact tsum_hook_coweightSchur_le_kirillovNormSq hn M

/-- Unit lower bound $1 \le \sum_{k=0}^\infty \|h_k(\alpha)\|^2 / q^k$ from the degree-$0$ term. -/
theorem one_le_tsum_satakeCompleteSym_sq {n : ℕ} (hn : 1 ≤ n) {q : ℝ} {α : Fin (n + 1) → ℂ}
    (M : UnramifiedMirabolicKirillovSpace n q α) :
    1 ≤ ∑' k : ℕ, ‖satakeCompleteSym (n + 1) α k‖ ^ 2 / q ^ k := by
  have hq0 : 0 ≤ q := (zero_lt_one.trans M.one_lt_q).le
  have hle := (summable_satakeCompleteSym_sq_of_kirillovSpace hn M).le_tsum 0
    fun k _ ↦ div_nonneg (sq_nonneg _) (pow_nonneg hq0 k)
  simpa using hle

/-- Pointwise complete-symmetric Satake growth bound $\|h_k(\alpha)\| \le
\|W_{\mathrm{sph}}\|_{\mathcal{K}}\,(\sqrt{q})^k$ for every $k \in \mathbb{N}$ ($n \ge 1$). -/
theorem norm_satakeCompleteSym_le_sqrt_kirillovNormSq_mul {n : ℕ} (hn : 1 ≤ n) {q : ℝ}
    {α : Fin (n + 1) → ℂ} (M : UnramifiedMirabolicKirillovSpace n q α) (k : ℕ) :
    ‖satakeCompleteSym (n + 1) α k‖ ≤ Real.sqrt (kirillovNormSq M) * (Real.sqrt q) ^ k := by
  have hq0 : 0 < q := zero_lt_one.trans M.one_lt_q
  have hterm_le : ‖satakeCompleteSym (n + 1) α k‖ ^ 2 / q ^ k ≤ kirillovNormSq M := by
    refine le_trans ?_ (tsum_satakeCompleteSym_sq_le_kirillovNormSq hn M)
    exact (summable_satakeCompleteSym_sq_of_kirillovSpace hn M).le_tsum k
      fun j _ ↦ div_nonneg (sq_nonneg _) (pow_nonneg hq0.le j)
  have hsq_le : ‖satakeCompleteSym (n + 1) α k‖ ^ 2 ≤ kirillovNormSq M * q ^ k :=
    (div_le_iff₀ (pow_pos hq0 k)).mp hterm_le
  have hsqrt_pow : Real.sqrt (q ^ k) = (Real.sqrt q) ^ k := by
    rw [← Real.sqrt_sq (pow_nonneg (Real.sqrt_nonneg q) k), ← pow_mul, mul_comm k 2, pow_mul,
      Real.sq_sqrt hq0.le]
  have hsqrt := Real.sqrt_le_sqrt hsq_le
  rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul (kirillovNormSq_nonneg M), hsqrt_pow] at hsqrt
  exact hsqrt

end HookSchurBridge

/-! ### 2. Headline Jacquet–Shalika Bound, Kirillov Equivalence, and the Unitary Critical Strip -/

section JacquetShalikaMainBound

/-- Every Satake parameter in an `UnramifiedMirabolicKirillovSpace` has strictly positive
modulus. -/
theorem pos_norm_satake_of_kirillovSpace {n : ℕ} {q : ℝ} {α : Fin (n + 1) → ℂ}
    (M : UnramifiedMirabolicKirillovSpace n q α) (i : Fin (n + 1)) :
    0 < ‖α i‖ :=
  norm_pos_iff.mpr (M.satake_ne_zero i)

/-- **Jacquet–Shalika Satake Bound** (Jacquet–Shalika 1981, Part I, §2.5, Corollary): for every
$n \ge 1$ ($\mathrm{GL}_{n+1}(F_v)$ with $n + 1 \ge 2$) and every unramified mirabolic Kirillov
space `M : UnramifiedMirabolicKirillovSpace n q α`, every Satake parameter satisfies the strict
bound $\|\alpha_i\| < \sqrt{q}$. -/
theorem jacquet_shalika_satake_bound {n : ℕ} (hn : 1 ≤ n) {q : ℝ} {α : Fin (n + 1) → ℂ}
    (M : UnramifiedMirabolicKirillovSpace n q α) (i : Fin (n + 1)) :
    ‖α i‖ < Real.sqrt q :=
  (summable_norm_satakeCompleteSym_sq_div_pow_iff (n + 1) α M.one_lt_q).mp
    (summable_satakeCompleteSym_sq_of_kirillovSpace hn M) i

/-- Rank-$(d + 2)$ specialization of `AutomorphicForm.jacquet_shalika_satake_bound` requiring no
explicit rank-inequality hypothesis. -/
theorem jacquet_shalika_satake_bound_succ (d : ℕ) {q : ℝ} {α : Fin (d + 2) → ℂ}
    (M : UnramifiedMirabolicKirillovSpace (d + 1) q α) (i : Fin (d + 2)) :
    ‖α i‖ < Real.sqrt q :=
  jacquet_shalika_satake_bound (Nat.succ_pos d) M i

/-- Ergonomic $\mathrm{GL}_N$ ($N \ge 2$) wrapper for
`AutomorphicForm.jacquet_shalika_satake_bound`. -/
theorem jacquet_shalika_bound_glN {N : ℕ} (hN : 2 ≤ N) {q : ℝ} {α : Fin N → ℂ}
    (M : UnramifiedMirabolicKirillovSpace (N - 1) q
      (fun j : Fin (N - 1 + 1) ↦ α (Fin.cast (by omega) j)))
    (i : Fin N) :
    ‖α i‖ < Real.sqrt q := by
  have hn : 1 ≤ N - 1 := by omega
  let j : Fin (N - 1 + 1) := Fin.cast (by omega) i
  have hj : Fin.cast (by omega) j = i := by
    ext
    rfl
  simpa [hj] using jacquet_shalika_satake_bound hn M j

/-- **Mirabolic Kirillov Characterization Theorem** (for invertible Satake tuples): when $n \ge 1$,
$q > 1$, and $\alpha_i \ne 0$ for all $i$, an unramified mirabolic Kirillov $L^2$-space exists if
and only if $\|\alpha_i\| < \sqrt{q}$ for every $i$. -/
theorem nonempty_mirabolicKirillovSpace_iff_norm_lt_sqrt {n : ℕ} (hn : 1 ≤ n) {q : ℝ}
    (hq : 1 < q) {α : Fin (n + 1) → ℂ} (hα0 : ∀ i : Fin (n + 1), α i ≠ 0) :
    Nonempty (UnramifiedMirabolicKirillovSpace n q α) ↔
      ∀ i : Fin (n + 1), ‖α i‖ < Real.sqrt q :=
  ⟨fun ⟨M⟩ i ↦ jacquet_shalika_satake_bound hn M i,
    fun hlt ↦ ⟨mkMirabolicKirillovSpaceOfNormLtSqrt n hq hα0 hlt⟩⟩

/-- Unconditional characterization of `Nonempty (UnramifiedMirabolicKirillovSpace n q α)` for
$n \ge 1$ and $q > 1$ without assuming $\alpha_i \ne 0$ a priori: existence of an unramified
mirabolic Kirillov space is equivalent to $0 < \|\alpha_i\| < \sqrt{q}$ for every $i$. -/
theorem nonempty_mirabolicKirillovSpace_iff_pos_and_lt_sqrt {n : ℕ} (hn : 1 ≤ n) {q : ℝ}
    (hq : 1 < q) {α : Fin (n + 1) → ℂ} :
    Nonempty (UnramifiedMirabolicKirillovSpace n q α) ↔
      ∀ i : Fin (n + 1), 0 < ‖α i‖ ∧ ‖α i‖ < Real.sqrt q := by
  refine ⟨fun ⟨M⟩ i ↦ ⟨pos_norm_satake_of_kirillovSpace M i, jacquet_shalika_satake_bound hn M i⟩,
    fun h ↦ ?_⟩
  exact ⟨mkMirabolicKirillovSpaceOfNormLtSqrt n hq
    (fun i ↦ norm_pos_iff.mp (h i).1) (fun i ↦ (h i).2)⟩

/-- Equivalence between full multi-coweight mirabolic Kirillov square-integrability and
one-dimensional single-row hook complete-symmetric $L^2$-summability ($n \ge 1$, $q > 1$,
$\alpha_i \ne 0$). -/
theorem nonempty_mirabolicKirillovSpace_iff_summable_satakeCompleteSym {n : ℕ} (hn : 1 ≤ n)
    {q : ℝ} (hq : 1 < q) {α : Fin (n + 1) → ℂ} (hα0 : ∀ i : Fin (n + 1), α i ≠ 0) :
    Nonempty (UnramifiedMirabolicKirillovSpace n q α) ↔
      Summable fun k : ℕ ↦ ‖satakeCompleteSym (n + 1) α k‖ ^ 2 / q ^ k := by
  rw [nonempty_mirabolicKirillovSpace_iff_norm_lt_sqrt hn hq hα0,
    summable_norm_satakeCompleteSym_sq_div_pow_iff (n + 1) α hq]

/-- **Two-Sided Unitary Jacquet–Shalika Strip Theorem**: if $n \ge 1$, `M` is an unramified
mirabolic Kirillov space for $\alpha$, and $\alpha$ is Hermitian self-dual, then every Satake
parameter satisfies $0 < \|\alpha_i\|$ and $(\sqrt{q})^{-1} < \|\alpha_i\| < \sqrt{q}$. -/
theorem jacquet_shalika_unitary_strip {n : ℕ} (hn : 1 ≤ n) {q : ℝ} {α : Fin (n + 1) → ℂ}
    (M : UnramifiedMirabolicKirillovSpace n q α)
    (hH : IsHermitianSelfDualSatake (n + 1) α) (i : Fin (n + 1)) :
    0 < ‖α i‖ ∧ (Real.sqrt q)⁻¹ < ‖α i‖ ∧ ‖α i‖ < Real.sqrt q :=
  ⟨pos_norm_satake_of_kirillovSpace M i,
    unitary_satake_strip_bounds (n + 1) α M.one_lt_q hH
      (summable_satakeCompleteSym_sq_of_kirillovSpace hn M) i⟩

/-- **Logarithmic Jacquet–Shalika Exponent Bound**: under the hypotheses of
`AutomorphicForm.jacquet_shalika_unitary_strip`, the real Satake exponent
$\sigma_i = \log \|\alpha_i\| / \log q$ satisfies $|\sigma_i| < 1 / 2$ for every
$i : \mathrm{Fin}\,(n + 1)$. -/
theorem jacquet_shalika_log_exponent_bound {n : ℕ} (hn : 1 ≤ n) {q : ℝ} {α : Fin (n + 1) → ℂ}
    (M : UnramifiedMirabolicKirillovSpace n q α)
    (hH : IsHermitianSelfDualSatake (n + 1) α) (i : Fin (n + 1)) :
    |Real.log ‖α i‖ / Real.log q| < 1 / 2 := by
  obtain ⟨hpos, hlow, hupp⟩ := jacquet_shalika_unitary_strip hn M hH i
  have hq : 1 < q := M.one_lt_q
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hlogq : 0 < Real.log q := Real.log_pos hq
  have hsqrt_pos : 0 < Real.sqrt q := Real.sqrt_pos.mpr hq0
  have hlog_upp : Real.log ‖α i‖ < Real.log q / 2 := by
    have hlt := Real.log_lt_log hpos hupp
    rwa [Real.log_sqrt hq0.le] at hlt
  have hlog_low : -(Real.log q / 2) < Real.log ‖α i‖ := by
    have hlt := Real.log_lt_log (inv_pos.mpr hsqrt_pos) hlow
    rwa [Real.log_inv, Real.log_sqrt hq0.le] at hlt
  rw [abs_lt]
  refine ⟨?_, ?_⟩
  · rw [lt_div_iff₀ hlogq]
    linarith
  · rw [div_lt_iff₀ hlogq]
    linarith

/-- For $n \ge 1$ and any `M : UnramifiedMirabolicKirillovSpace n q α`, every standard Euler
eigenvalue $\alpha_i q^{-s}$ lies strictly inside the open unit disk throughout the closed
half-plane $\mathrm{Re}(s) \ge 1 / 2$. -/
theorem norm_mul_cpow_neg_lt_one_of_half_le_re {n : ℕ} (hn : 1 ≤ n) {q : ℝ}
    {α : Fin (n + 1) → ℂ} (M : UnramifiedMirabolicKirillovSpace n q α) {s : ℂ}
    (hs : 1 / 2 ≤ s.re) (i : Fin (n + 1)) :
    ‖α i * (q : ℂ) ^ (-s)‖ < 1 := by
  have hq : 1 < q := M.one_lt_q
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hα : ‖α i‖ < Real.sqrt q := jacquet_shalika_satake_bound hn M i
  have hcpow : ‖(q : ℂ) ^ (-s)‖ ≤ (Real.sqrt q)⁻¹ := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hq0, Complex.neg_re, Real.sqrt_eq_rpow,
      ← Real.rpow_neg hq0.le]
    exact Real.rpow_le_rpow_of_exponent_le hq.le (by linarith)
  rw [norm_mul]
  calc
    ‖α i‖ * ‖(q : ℂ) ^ (-s)‖ ≤ ‖α i‖ * (Real.sqrt q)⁻¹ :=
      mul_le_mul_of_nonneg_left hcpow (norm_nonneg _)
    _ < Real.sqrt q * (Real.sqrt q)⁻¹ :=
      mul_lt_mul_of_pos_right hα (inv_pos.mpr (Real.sqrt_pos.mpr hq0))
    _ = 1 := mul_inv_cancel₀ (Real.sqrt_pos.mpr hq0).ne'

/-- Absolute convergence of the local degree-$(n + 1)$ standard Euler generating series across the
entire half-plane $\mathrm{Re}(s) \ge 1 / 2$ for any `UnramifiedMirabolicKirillovSpace` ($n \ge 1$).
-/
theorem hasSum_standard_euler_of_half_le_re {n : ℕ} (hn : 1 ≤ n) {q : ℝ} {α : Fin (n + 1) → ℂ}
    (M : UnramifiedMirabolicKirillovSpace n q α) {s : ℂ} (hs : 1 / 2 ≤ s.re) :
    HasSum (fun k : ℕ ↦ satakeCompleteSym (n + 1) α k * ((q : ℂ) ^ (-s)) ^ k)
      (satakeEulerFactor (n + 1) α ((q : ℂ) ^ (-s))) :=
  hasSum_satakeCompleteSym_mul_pow (n + 1) α ((q : ℂ) ^ (-s))
    (norm_mul_cpow_neg_lt_one_of_half_le_re hn M hs)

end JacquetShalikaMainBound

/-! ### 3. Local Rankin–Selberg Whittaker Series and Euler Regularity on $\mathrm{Re}(s) \ge 1$ -/

section LocalRankinWhittakerAndEuler

/-- Degree-$k$ summand $h_k(\alpha)\,\overline{h_k(\beta)}\,(q^{-s})^k$ of the unramified diagonal
hook Rankin–Selberg Whittaker pairing series on $\mathrm{GL}_n \times \mathrm{GL}_m$. -/
noncomputable def localHookWhittakerTerm (n m : ℕ) (q : ℝ) (α : Fin n → ℂ) (β : Fin m → ℂ)
    (s : ℂ) (k : ℕ) : ℂ :=
  satakeCompleteSym n α k * star (satakeCompleteSym m β k) * ((q : ℂ) ^ (-s)) ^ k

/-- Definitional equation for `AutomorphicForm.localHookWhittakerTerm`. -/
theorem localHookWhittakerTerm_def (n m : ℕ) (q : ℝ) (α : Fin n → ℂ) (β : Fin m → ℂ)
    (s : ℂ) (k : ℕ) :
    localHookWhittakerTerm n m q α β s k =
      satakeCompleteSym n α k * star (satakeCompleteSym m β k) * ((q : ℂ) ^ (-s)) ^ k := rfl

/-- Degree-$0$ normalization `localHookWhittakerTerm n m q α β s 0 = 1`. -/
@[simp]
theorem localHookWhittakerTerm_zero (n m : ℕ) (q : ℝ) (α : Fin n → ℂ) (β : Fin m → ℂ)
    (s : ℂ) :
    localHookWhittakerTerm n m q α β s 0 = 1 := by
  simp [localHookWhittakerTerm]

/-- Mirabolic torus-weighted Whittaker realization of `localHookWhittakerTerm`: multiplying
$W_{1,\mathrm{sph}}(\omega_{n, k}) \overline{W_{2,\mathrm{sph}}(\omega_{m, k})}$ by the combined
Weyl modular factor $q^{(n + m) k / 2}$ cancels the spherical Whittaker decay factors and yields
$h_k(\alpha) \overline{h_k(\beta)} (q^{-s})^k$. -/
theorem localHookWhittakerTerm_eq_wSph_mul {n m : ℕ} {q : ℝ} {α : Fin (n + 1) → ℂ}
    {β : Fin (m + 1) → ℂ} (M₁ : UnramifiedMirabolicKirillovSpace n q α)
    (M₂ : UnramifiedMirabolicKirillovSpace m q β) (s : ℂ) (k : ℕ) :
    M₁.wSph (fun i ↦ (hookCoweight n k i : ℤ)) *
        star (M₂.wSph (fun j ↦ (hookCoweight m k j : ℤ))) *
        ((q ^ (((n : ℝ) + (m : ℝ)) * (k : ℝ) / 2) : ℝ) : ℂ) * ((q : ℂ) ^ (-s)) ^ k =
      localHookWhittakerTerm (n + 1) (m + 1) q α β s k := by
  have hq0 : 0 < q := zero_lt_one.trans M₁.one_lt_q
  rw [wSph_hookCoweight_eq_rpow M₁ k, wSph_hookCoweight_eq_rpow M₂ k, star_mul',
    RCLike.star_def, Complex.conj_ofReal, ← RCLike.star_def, localHookWhittakerTerm_def]
  have hprod : q ^ (-(n : ℝ) * (k : ℝ) / 2) * q ^ (-(m : ℝ) * (k : ℝ) / 2) *
      q ^ (((n : ℝ) + (m : ℝ)) * (k : ℝ) / 2) = 1 := by
    rw [← Real.rpow_add hq0, ← Real.rpow_add hq0]
    have hzero : -(n : ℝ) * (k : ℝ) / 2 + -(m : ℝ) * (k : ℝ) / 2 +
        ((n : ℝ) + (m : ℝ)) * (k : ℝ) / 2 = 0 := by ring
    rw [hzero, Real.rpow_zero]
  calc
    ((q ^ (-(n : ℝ) * (k : ℝ) / 2) : ℝ) : ℂ) * satakeCompleteSym (n + 1) α k *
        (((q ^ (-(m : ℝ) * (k : ℝ) / 2) : ℝ) : ℂ) *
          star (satakeCompleteSym (m + 1) β k)) *
        ((q ^ (((n : ℝ) + (m : ℝ)) * (k : ℝ) / 2) : ℝ) : ℂ) * ((q : ℂ) ^ (-s)) ^ k
      = (((q ^ (-(n : ℝ) * (k : ℝ) / 2) * q ^ (-(m : ℝ) * (k : ℝ) / 2) *
            q ^ (((n : ℝ) + (m : ℝ)) * (k : ℝ) / 2) : ℝ) : ℂ)) *
          (satakeCompleteSym (n + 1) α k * star (satakeCompleteSym (m + 1) β k) *
            ((q : ℂ) ^ (-s)) ^ k) := by
          push_cast
          ring
    _ = satakeCompleteSym (n + 1) α k * star (satakeCompleteSym (m + 1) β k) *
          ((q : ℂ) ^ (-s)) ^ k := by
          rw [hprod]
          simp

/-- Unramified diagonal hook Rankin–Selberg Whittaker pairing series
$\sum_{k=0}^\infty h_k(\alpha)\,\overline{h_k(\beta)}\,(q^{-s})^k$. -/
noncomputable def localHookWhittakerSeries (n m : ℕ) (q : ℝ) (α : Fin n → ℂ) (β : Fin m → ℂ)
    (s : ℂ) : ℂ :=
  ∑' k : ℕ, localHookWhittakerTerm n m q α β s k

/-- Definitional equation for `AutomorphicForm.localHookWhittakerSeries`. -/
theorem localHookWhittakerSeries_def (n m : ℕ) (q : ℝ) (α : Fin n → ℂ) (β : Fin m → ℂ)
    (s : ℂ) :
    localHookWhittakerSeries n m q α β s =
      ∑' k : ℕ, localHookWhittakerTerm n m q α β s k := rfl

/-- **Open-Strip Absolute Convergence of the Diagonal Hook Whittaker Series**: for any pair of
unramified mirabolic Kirillov models $M_1, M_2$ with $n \ge 1$ and $m \ge 1$, there exists an
explicit strip margin $\delta > 0$ past $\mathrm{Re}(s) = 1$ such that the diagonal hook Whittaker
series converges absolutely for every $s \in \mathbb{C}$ with $1 - \delta < \mathrm{Re}(s)$. -/
theorem exists_re_margin_summable_localHookWhittaker {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    {q : ℝ} {α : Fin (n + 1) → ℂ} {β : Fin (m + 1) → ℂ}
    (M₁ : UnramifiedMirabolicKirillovSpace n q α)
    (M₂ : UnramifiedMirabolicKirillovSpace m q β) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ s : ℂ, 1 - δ < s.re →
      Summable fun k : ℕ ↦ ‖localHookWhittakerTerm (n + 1) (m + 1) q α β s k‖ := by
  have hq : 1 < q := M₁.one_lt_q
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hsqrt_pos : 0 < Real.sqrt q := Real.sqrt_pos.mpr hq0
  have hα : ∀ i : Fin (n + 1), ‖α i‖ < Real.sqrt q := jacquet_shalika_satake_bound hn M₁
  have hβ : ∀ j : Fin (m + 1), ‖β j‖ < Real.sqrt q := jacquet_shalika_satake_bound hm M₂
  have hne₁ : (Finset.univ : Finset (Fin (n + 1))).Nonempty := ⟨0, Finset.mem_univ 0⟩
  have hne₂ : (Finset.univ : Finset (Fin (m + 1))).Nonempty := ⟨0, Finset.mem_univ 0⟩
  let A : ℝ := Finset.univ.sup' hne₁ fun i ↦ ‖α i‖
  let B : ℝ := Finset.univ.sup' hne₂ fun j ↦ ‖β j‖
  have hA_nonneg : 0 ≤ A :=
    le_trans (norm_nonneg (α 0)) (Finset.le_sup' (fun i : Fin (n + 1) ↦ ‖α i‖) (Finset.mem_univ 0))
  have hB_nonneg : 0 ≤ B :=
    le_trans (norm_nonneg (β 0)) (Finset.le_sup' (fun j : Fin (m + 1) ↦ ‖β j‖) (Finset.mem_univ 0))
  have hA_lt : A < Real.sqrt q := (Finset.sup'_lt_iff hne₁).mpr fun i _ ↦ hα i
  have hB_lt : B < Real.sqrt q := (Finset.sup'_lt_iff hne₂).mpr fun j _ ↦ hβ j
  set ρ₁ : ℝ := (A + Real.sqrt q) / 2 with hρ₁_def
  set ρ₂ : ℝ := (B + Real.sqrt q) / 2 with hρ₂_def
  have hρ₁_pos : 0 < ρ₁ := by linarith
  have hρ₂_pos : 0 < ρ₂ := by linarith
  have hρ₁_lt : ρ₁ < Real.sqrt q := by linarith
  have hρ₂_lt : ρ₂ < Real.sqrt q := by linarith
  have hA_lt_ρ₁ : A < ρ₁ := by linarith
  have hB_lt_ρ₂ : B < ρ₂ := by linarith
  have hα_ρ₁ : ∀ i : Fin (n + 1), ‖α i‖ < ρ₁ := fun i ↦
    lt_of_le_of_lt (Finset.le_sup' (fun r : Fin (n + 1) ↦ ‖α r‖) (Finset.mem_univ i)) hA_lt_ρ₁
  have hβ_ρ₂ : ∀ j : Fin (m + 1), ‖β j‖ < ρ₂ := fun j ↦
    lt_of_le_of_lt (Finset.le_sup' (fun r : Fin (m + 1) ↦ ‖β r‖) (Finset.mem_univ j)) hB_lt_ρ₂
  obtain ⟨C₁, hC₁_pos, hC₁⟩ :=
    exists_norm_satakeCompleteSym_le_mul_pow (n + 1) α hρ₁_pos hα_ρ₁
  obtain ⟨C₂, hC₂_pos, hC₂⟩ :=
    exists_norm_satakeCompleteSym_le_mul_pow (m + 1) β hρ₂_pos hβ_ρ₂
  have hprod_lt_q : ρ₁ * ρ₂ < q := by
    calc
      ρ₁ * ρ₂ < Real.sqrt q * Real.sqrt q :=
        mul_lt_mul'' hρ₁_lt hρ₂_lt hρ₁_pos.le hρ₂_pos.le
      _ = q := Real.mul_self_sqrt hq0.le
  let R : ℝ := max (ρ₁ * ρ₂) 1
  have hR_one : 1 ≤ R := le_max_right _ _
  have hR_pos : 0 < R := zero_lt_one.trans_le hR_one
  have hR_lt_q : R < q := max_lt hprod_lt_q hq
  have hlogq : 0 < Real.log q := Real.log_pos hq
  have hdiv_lt : Real.log R / Real.log q < 1 :=
    (div_lt_one hlogq).mpr (Real.log_lt_log hR_pos hR_lt_q)
  refine ⟨1 - Real.log R / Real.log q, sub_pos.mpr hdiv_lt, fun s hs ↦ ?_⟩
  have hs_re : Real.log R / Real.log q < s.re := by linarith
  have hlog_neg : Real.log R + Real.log q * (-s.re) < 0 := by
    have hmul : Real.log R < s.re * Real.log q := (div_lt_iff₀ hlogq).mp hs_re
    linarith
  set r : ℝ := ρ₁ * ρ₂ * q ^ (-s.re)
  have hr_nonneg : 0 ≤ r :=
    mul_nonneg (mul_nonneg hρ₁_pos.le hρ₂_pos.le) (Real.rpow_nonneg hq0.le (-s.re))
  have hr_lt_one : r < 1 := by
    calc
      r ≤ R * q ^ (-s.re) :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hq0.le (-s.re))
      _ = Real.exp (Real.log R + Real.log q * (-s.re)) := by
        rw [Real.exp_add, Real.exp_log hR_pos, ← Real.rpow_def_of_pos hq0]
      _ < 1 := Real.exp_lt_one_iff.mpr hlog_neg
  have hdom : Summable fun k : ℕ ↦ (C₁ * C₂) * r ^ k :=
    (summable_geometric_of_lt_one hr_nonneg hr_lt_one).mul_left (C₁ * C₂)
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) hdom
  rw [localHookWhittakerTerm_def, norm_mul, norm_mul, norm_star, norm_pow,
    Complex.norm_cpow_eq_rpow_re_of_pos hq0, Complex.neg_re]
  have hprod_le :
      ‖satakeCompleteSym (n + 1) α k‖ * ‖satakeCompleteSym (m + 1) β k‖ ≤
        (C₁ * ρ₁ ^ k) * (C₂ * ρ₂ ^ k) :=
    mul_le_mul (hC₁ k) (hC₂ k) (norm_nonneg _)
      (mul_nonneg hC₁_pos.le (pow_nonneg hρ₁_pos.le k))
  calc
    ‖satakeCompleteSym (n + 1) α k‖ * ‖satakeCompleteSym (m + 1) β k‖ * (q ^ (-s.re)) ^ k
        ≤ (C₁ * ρ₁ ^ k) * (C₂ * ρ₂ ^ k) * (q ^ (-s.re)) ^ k :=
      mul_le_mul_of_nonneg_right hprod_le (pow_nonneg (Real.rpow_nonneg hq0.le _) k)
    _ = (C₁ * C₂) * (ρ₁ ^ k * ρ₂ ^ k * (q ^ (-s.re)) ^ k) := by ring
    _ = (C₁ * C₂) * r ^ k := by
      rw [← mul_pow, ← mul_pow]

/-- Private Cauchy–Schwarz majorant helper for two weighted complete-symmetric $L^2$-series. -/
private lemma summable_and_tsum_localHookWhittaker_le {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    {q : ℝ} {α : Fin (n + 1) → ℂ} {β : Fin (m + 1) → ℂ}
    (M₁ : UnramifiedMirabolicKirillovSpace n q α)
    (M₂ : UnramifiedMirabolicKirillovSpace m q β) {s : ℂ} (hs : 1 ≤ s.re) :
    Summable (fun k : ℕ ↦ ‖localHookWhittakerTerm (n + 1) (m + 1) q α β s k‖) ∧
      (∑' k : ℕ, ‖localHookWhittakerTerm (n + 1) (m + 1) q α β s k‖) ≤
        Real.sqrt (kirillovNormSq M₁) * Real.sqrt (kirillovNormSq M₂) := by
  have hq : 1 < q := M₁.one_lt_q
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hsqrt_pos : 0 < Real.sqrt q := Real.sqrt_pos.mpr hq0
  let a : ℕ → ℝ := fun k ↦ ‖satakeCompleteSym (n + 1) α k‖ / (Real.sqrt q) ^ k
  let b : ℕ → ℝ := fun k ↦ ‖satakeCompleteSym (m + 1) β k‖ / (Real.sqrt q) ^ k
  have ha_sq : (fun k : ℕ ↦ a k ^ 2) =
      fun k ↦ ‖satakeCompleteSym (n + 1) α k‖ ^ 2 / q ^ k := by
    ext k
    dsimp only [a]
    rw [div_pow, ← pow_mul, mul_comm k 2, pow_mul, Real.sq_sqrt hq0.le]
  have hb_sq : (fun k : ℕ ↦ b k ^ 2) =
      fun k ↦ ‖satakeCompleteSym (m + 1) β k‖ ^ 2 / q ^ k := by
    ext k
    dsimp only [b]
    rw [div_pow, ← pow_mul, mul_comm k 2, pow_mul, Real.sq_sqrt hq0.le]
  have ha_summ : Summable fun k : ℕ ↦ a k ^ 2 := by
    rw [ha_sq]
    exact summable_satakeCompleteSym_sq_of_kirillovSpace hn M₁
  have hb_summ : Summable fun k : ℕ ↦ b k ^ 2 := by
    rw [hb_sq]
    exact summable_satakeCompleteSym_sq_of_kirillovSpace hm M₂
  set u : ℝ := Real.sqrt (kirillovNormSq M₁)
  set v : ℝ := Real.sqrt (kirillovNormSq M₂)
  have hu_pos : 0 < u := Real.sqrt_pos.mpr (zero_lt_one.trans_le (one_le_kirillovNormSq M₁))
  have hv_pos : 0 < v := Real.sqrt_pos.mpr (zero_lt_one.trans_le (one_le_kirillovNormSq M₂))
  have hu_sq : u ^ 2 = kirillovNormSq M₁ := Real.sq_sqrt (kirillovNormSq_nonneg M₁)
  have hv_sq : v ^ 2 = kirillovNormSq M₂ := Real.sq_sqrt (kirillovNormSq_nonneg M₂)
  have h2uv_pos : 0 < 2 * u * v := by positivity
  have hquad : ∀ k : ℕ, 2 * u * v * (a k * b k) ≤ v ^ 2 * a k ^ 2 + u ^ 2 * b k ^ 2 := fun k ↦ by
    nlinarith [sq_nonneg (v * a k - u * b k)]
  have hterm_le : ∀ k : ℕ, ‖localHookWhittakerTerm (n + 1) (m + 1) q α β s k‖ ≤ a k * b k := by
    intro k
    rw [localHookWhittakerTerm_def, norm_mul, norm_mul, norm_star, norm_pow,
      Complex.norm_cpow_eq_rpow_re_of_pos hq0, Complex.neg_re]
    have hpow_le : (q ^ (-s.re)) ^ k ≤ (q ^ k)⁻¹ := by
      have hrpow_le : q ^ (-s.re) ≤ q⁻¹ := by
        rw [← Real.rpow_neg_one q]
        exact Real.rpow_le_rpow_of_exponent_le hq.le (neg_le_neg hs)
      calc
        (q ^ (-s.re)) ^ k ≤ (q⁻¹) ^ k :=
          pow_le_pow_left₀ (Real.rpow_nonneg hq0.le _) hrpow_le k
        _ = (q ^ k)⁻¹ := inv_pow q k
    calc
      ‖satakeCompleteSym (n + 1) α k‖ * ‖satakeCompleteSym (m + 1) β k‖ * (q ^ (-s.re)) ^ k
          ≤ ‖satakeCompleteSym (n + 1) α k‖ * ‖satakeCompleteSym (m + 1) β k‖ * (q ^ k)⁻¹ :=
        mul_le_mul_of_nonneg_left hpow_le (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      _ = a k * b k := by
        dsimp only [a, b]
        have hsq_k : (Real.sqrt q) ^ k * (Real.sqrt q) ^ k = q ^ k := by
          rw [← mul_pow, Real.mul_self_sqrt hq0.le]
        rw [div_mul_div_comm, hsq_k, div_eq_mul_inv]
  have hrhs_summ : Summable fun k : ℕ ↦ v ^ 2 * a k ^ 2 + u ^ 2 * b k ^ 2 :=
    (ha_summ.mul_left (v ^ 2)).add (hb_summ.mul_left (u ^ 2))
  have hab_summ : Summable fun k : ℕ ↦ a k * b k := by
    refine Summable.of_nonneg_of_le
      (fun k ↦ mul_nonneg (div_nonneg (norm_nonneg _) (pow_nonneg hsqrt_pos.le k))
        (div_nonneg (norm_nonneg _) (pow_nonneg hsqrt_pos.le k)))
      (fun k ↦ ?_) (hrhs_summ.mul_left (2 * u * v)⁻¹)
    calc
      a k * b k = (2 * u * v)⁻¹ * (2 * u * v * (a k * b k)) := by
        field_simp [h2uv_pos.ne']
      _ ≤ (2 * u * v)⁻¹ * (v ^ 2 * a k ^ 2 + u ^ 2 * b k ^ 2) :=
        mul_le_mul_of_nonneg_left (hquad k) (inv_nonneg.mpr h2uv_pos.le)
  have hnorm_summ : Summable fun k : ℕ ↦ ‖localHookWhittakerTerm (n + 1) (m + 1) q α β s k‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_le hab_summ
  refine ⟨hnorm_summ, ?_⟩
  have htsum_ab_le : (∑' k : ℕ, a k * b k) ≤ u * v := by
    have hmul_tsum := (hab_summ.mul_left (2 * u * v)).tsum_le_tsum hquad hrhs_summ
    rw [tsum_mul_left, (ha_summ.mul_left (v ^ 2)).tsum_add (hb_summ.mul_left (u ^ 2)),
      tsum_mul_left, tsum_mul_left, ha_sq, hb_sq, hv_sq, hu_sq] at hmul_tsum
    have hS₁ : (∑' k : ℕ, ‖satakeCompleteSym (n + 1) α k‖ ^ 2 / q ^ k) ≤ u ^ 2 := by
      rw [hu_sq]
      exact tsum_satakeCompleteSym_sq_le_kirillovNormSq hn M₁
    have hS₂ : (∑' k : ℕ, ‖satakeCompleteSym (m + 1) β k‖ ^ 2 / q ^ k) ≤ v ^ 2 := by
      rw [hv_sq]
      exact tsum_satakeCompleteSym_sq_le_kirillovNormSq hm M₂
    have hcomb : kirillovNormSq M₂ * (∑' k : ℕ, ‖satakeCompleteSym (n + 1) α k‖ ^ 2 / q ^ k) +
        kirillovNormSq M₁ * (∑' k : ℕ, ‖satakeCompleteSym (m + 1) β k‖ ^ 2 / q ^ k) ≤
        2 * (u ^ 2 * v ^ 2) := by
      rw [← hv_sq, ← hu_sq]
      nlinarith [sq_nonneg u, sq_nonneg v]
    have h2uv_ineq : 2 * u * v * (∑' k : ℕ, a k * b k) ≤ 2 * u * v * (u * v) := by
      calc
        2 * u * v * (∑' k : ℕ, a k * b k) ≤ 2 * (u ^ 2 * v ^ 2) := le_trans hmul_tsum hcomb
        _ = 2 * u * v * (u * v) := by ring
    exact le_of_mul_le_mul_left h2uv_ineq h2uv_pos
  exact le_trans (hnorm_summ.tsum_le_tsum hterm_le hab_summ) htsum_ab_le

/-- Absolute convergence of `localHookWhittakerSeries` across the closed half-plane
$\mathrm{Re}(s) \ge 1$ for any pair of unramified mirabolic Kirillov spaces ($n, m \ge 1$). -/
theorem summable_norm_localHookWhittaker_of_kirillovSpace {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    {q : ℝ} {α : Fin (n + 1) → ℂ} {β : Fin (m + 1) → ℂ}
    (M₁ : UnramifiedMirabolicKirillovSpace n q α)
    (M₂ : UnramifiedMirabolicKirillovSpace m q β) {s : ℂ} (hs : 1 ≤ s.re) :
    Summable fun k : ℕ ↦ ‖localHookWhittakerTerm (n + 1) (m + 1) q α β s k‖ :=
  (summable_and_tsum_localHookWhittaker_le hn hm M₁ M₂ hs).1

/-- Explicit Cauchy–Schwarz majorant $\sum_{k=0}^\infty \|h_k(\alpha) \overline{h_k(\beta)}
(q^{-s})^k\| \le \|W_{1,\mathrm{sph}}\|_{\mathcal{K}} \|W_{2,\mathrm{sph}}\|_{\mathcal{K}}$ across
$\mathrm{Re}(s) \ge 1$. -/
theorem tsum_norm_localHookWhittaker_le_sqrt_kirillovNormSq {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    {q : ℝ} {α : Fin (n + 1) → ℂ} {β : Fin (m + 1) → ℂ}
    (M₁ : UnramifiedMirabolicKirillovSpace n q α)
    (M₂ : UnramifiedMirabolicKirillovSpace m q β) {s : ℂ} (hs : 1 ≤ s.re) :
    (∑' k : ℕ, ‖localHookWhittakerTerm (n + 1) (m + 1) q α β s k‖) ≤
      Real.sqrt (kirillovNormSq M₁) * Real.sqrt (kirillovNormSq M₂) :=
  (summable_and_tsum_localHookWhittaker_le hn hm M₁ M₂ hs).2

/-- **Cauchy–Schwarz Whittaker Pairing Bound**: across $\mathrm{Re}(s) \ge 1$, the diagonal hook
Whittaker series satisfies
$\|\sum_{k=0}^\infty h_k(\alpha)\,\overline{h_k(\beta)}\,(q^{-s})^k\| \le
\sqrt{\|W_{1,\mathrm{sph}}\|_{\mathcal{K}}^2\,\|W_{2,\mathrm{sph}}\|_{\mathcal{K}}^2}$. -/
theorem norm_localHookWhittakerSeries_le_sqrt_kirillovNormSq {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    {q : ℝ} {α : Fin (n + 1) → ℂ} {β : Fin (m + 1) → ℂ}
    (M₁ : UnramifiedMirabolicKirillovSpace n q α)
    (M₂ : UnramifiedMirabolicKirillovSpace m q β) {s : ℂ} (hs : 1 ≤ s.re) :
    ‖localHookWhittakerSeries (n + 1) (m + 1) q α β s‖ ≤
      Real.sqrt (kirillovNormSq M₁ * kirillovNormSq M₂) := by
  obtain ⟨hsumm, hle⟩ := summable_and_tsum_localHookWhittaker_le hn hm M₁ M₂ hs
  rw [localHookWhittakerSeries_def, Real.sqrt_mul (kirillovNormSq_nonneg M₁)]
  exact le_trans (norm_tsum_le_tsum_norm hsumm) hle

/-- Diagonal self-pairing real positivity of `localHookWhittakerSeries` for real $\sigma \ge 1$. -/
theorem one_le_re_self_localHookWhittakerSeries {n : ℕ} (hn : 1 ≤ n) {q : ℝ}
    {α : Fin (n + 1) → ℂ} (M : UnramifiedMirabolicKirillovSpace n q α) {σ : ℝ} (hσ : 1 ≤ σ) :
    (localHookWhittakerSeries (n + 1) (n + 1) q α α (σ : ℂ)).im = 0 ∧
      1 ≤ (localHookWhittakerSeries (n + 1) (n + 1) q α α (σ : ℂ)).re := by
  have hq0 : 0 < q := zero_lt_one.trans M.one_lt_q
  have hσ_re : 1 ≤ (σ : ℂ).re := by simpa using hσ
  have hsumm_norm := summable_norm_localHookWhittaker_of_kirillovSpace hn hn M M hσ_re
  let c : ℕ → ℝ := fun k ↦ ‖satakeCompleteSym (n + 1) α k‖ ^ 2 * (q ^ (-σ)) ^ k
  have hterm : (fun k : ℕ ↦ localHookWhittakerTerm (n + 1) (n + 1) q α α (σ : ℂ) k) =
      fun k ↦ ((c k : ℝ) : ℂ) := by
    ext k
    rw [localHookWhittakerTerm_def, RCLike.star_def, RCLike.mul_conj, ← Complex.ofReal_neg,
      ← Complex.ofReal_cpow hq0.le]
    simp [c]
  have hc_eq_norm : ∀ k : ℕ, c k = ‖localHookWhittakerTerm (n + 1) (n + 1) q α α (σ : ℂ) k‖ := by
    intro k
    have hc_nonneg : 0 ≤ c k :=
      mul_nonneg (sq_nonneg _) (pow_nonneg (Real.rpow_nonneg hq0.le _) k)
    have hcongr := congr_fun hterm k
    rw [hcongr, Complex.norm_real, Real.norm_of_nonneg hc_nonneg]
  have hc_summ : Summable c := hsumm_norm.congr fun k ↦ (hc_eq_norm k).symm
  have hle_tsum : 1 ≤ ∑' k : ℕ, c k := by
    have h0 := hc_summ.le_tsum 0 fun k _ ↦
      mul_nonneg (sq_nonneg _) (pow_nonneg (Real.rpow_nonneg hq0.le _) k)
    simpa [c] using h0
  rw [localHookWhittakerSeries_def, hterm, ← Complex.ofReal_tsum, Complex.ofReal_im,
    Complex.ofReal_re]
  exact ⟨rfl, hle_tsum⟩

/-- **Open-Strip Local Rankin–Selberg Regularity & Exponential Identity Theorem**: for any pair of
unramified mirabolic Kirillov spaces $M_1, M_2$ ($n, m \ge 1$), there exists $\delta > 0$ such
that on the open half-plane $\mathrm{Re}(s) > 1 - \delta$, the local Rankin–Selberg denominator and
Euler factor are non-zero, complex-differentiable, and given by the exponential Newton power-sum
series. -/
theorem exists_re_margin_localRankin_of_kirillovSpace {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    {q : ℝ} {α : Fin (n + 1) → ℂ} {β : Fin (m + 1) → ℂ}
    (M₁ : UnramifiedMirabolicKirillovSpace n q α)
    (M₂ : UnramifiedMirabolicKirillovSpace m q β) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ s : ℂ, 1 - δ < s.re →
      localRankinDenom (n + 1) (m + 1) α β ((q : ℂ) ^ (-s)) ≠ 0 ∧
      localRankinEulerS (n + 1) (m + 1) q α β s ≠ 0 ∧
      DifferentiableAt ℂ (localRankinEulerS (n + 1) (m + 1) q α β) s ∧
      localRankinEulerS (n + 1) (m + 1) q α β s =
        Complex.exp (∑' r : ℕ, satakeNewtonPowerSum (n + 1) α (r + 1) *
          satakeNewtonPowerSum (m + 1) β (r + 1) * ((q : ℂ) ^ (-s)) ^ (r + 1) /
          ((r + 1 : ℕ) : ℂ)) := by
  obtain ⟨δ, hδ, hlt⟩ := exists_re_margin_lt_one M₁.one_lt_q
    (jacquet_shalika_satake_bound hn M₁) (jacquet_shalika_satake_bound hm M₂)
  refine ⟨δ, hδ, fun s hs ↦ ?_⟩
  have hz := hlt s hs
  exact ⟨localRankinDenom_ne_zero_of_norm_lt_one hz,
    localRankinEulerZ_ne_zero_of_norm_lt_one hz,
    differentiableAt_localRankinEulerS_of_norm_lt_one (zero_lt_one.trans M₁.one_lt_q) hz,
    (localRankinEulerZ_eq_exp_tsum_powerSum hz).2⟩

/-- Non-vanishing of `localRankinDenom` across $\mathrm{Re}(s) \ge 1$ directly from unramified
mirabolic Kirillov spaces ($n, m \ge 1$). -/
theorem localRankinDenom_ne_zero_of_mirabolicKirillov {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    {q : ℝ} {α : Fin (n + 1) → ℂ} {β : Fin (m + 1) → ℂ}
    (M₁ : UnramifiedMirabolicKirillovSpace n q α)
    (M₂ : UnramifiedMirabolicKirillovSpace m q β) {s : ℂ} (hs : 1 ≤ s.re) :
    localRankinDenom (n + 1) (m + 1) α β ((q : ℂ) ^ (-s)) ≠ 0 :=
  localRankinDenom_ne_zero_of_jacquetShalika M₁.one_lt_q
    (jacquet_shalika_satake_bound hn M₁) (jacquet_shalika_satake_bound hm M₂) hs

/-- Non-vanishing of `localRankinEulerS` across $\mathrm{Re}(s) \ge 1$ directly from unramified
mirabolic Kirillov spaces ($n, m \ge 1$). -/
theorem localRankinEulerS_ne_zero_of_mirabolicKirillov {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    {q : ℝ} {α : Fin (n + 1) → ℂ} {β : Fin (m + 1) → ℂ}
    (M₁ : UnramifiedMirabolicKirillovSpace n q α)
    (M₂ : UnramifiedMirabolicKirillovSpace m q β) {s : ℂ} (hs : 1 ≤ s.re) :
    localRankinEulerS (n + 1) (m + 1) q α β s ≠ 0 :=
  localRankinEulerS_ne_zero_of_jacquetShalika M₁.one_lt_q
    (jacquet_shalika_satake_bound hn M₁) (jacquet_shalika_satake_bound hm M₂) hs

/-- Holomorphicity of `localRankinEulerS` across $\mathrm{Re}(s) \ge 1$ directly from unramified
mirabolic Kirillov spaces ($n, m \ge 1$). -/
theorem differentiableAt_localRankinEulerS_of_mirabolicKirillov {n m : ℕ} (hn : 1 ≤ n)
    (hm : 1 ≤ m) {q : ℝ} {α : Fin (n + 1) → ℂ} {β : Fin (m + 1) → ℂ}
    (M₁ : UnramifiedMirabolicKirillovSpace n q α)
    (M₂ : UnramifiedMirabolicKirillovSpace m q β) {s : ℂ} (hs : 1 ≤ s.re) :
    DifferentiableAt ℂ (localRankinEulerS (n + 1) (m + 1) q α β) s :=
  differentiableAt_localRankinEulerS_of_jacquetShalika M₁.one_lt_q
    (jacquet_shalika_satake_bound hn M₁) (jacquet_shalika_satake_bound hm M₂) hs

/-- Exponential Newton power-sum series identity for `localRankinEulerS` across
$\mathrm{Re}(s) \ge 1$ directly from unramified mirabolic Kirillov spaces ($n, m \ge 1$). -/
theorem localRankinEulerS_eq_exp_tsum_powerSum_of_mirabolicKirillov {n m : ℕ} (hn : 1 ≤ n)
    (hm : 1 ≤ m) {q : ℝ} {α : Fin (n + 1) → ℂ} {β : Fin (m + 1) → ℂ}
    (M₁ : UnramifiedMirabolicKirillovSpace n q α)
    (M₂ : UnramifiedMirabolicKirillovSpace m q β) {s : ℂ} (hs : 1 ≤ s.re) :
    Summable (fun r : ℕ ↦ satakeNewtonPowerSum (n + 1) α (r + 1) *
      satakeNewtonPowerSum (m + 1) β (r + 1) * ((q : ℂ) ^ (-s)) ^ (r + 1) /
      ((r + 1 : ℕ) : ℂ)) ∧
      localRankinEulerS (n + 1) (m + 1) q α β s =
        Complex.exp (∑' r : ℕ, satakeNewtonPowerSum (n + 1) α (r + 1) *
          satakeNewtonPowerSum (m + 1) β (r + 1) * ((q : ℂ) ^ (-s)) ^ (r + 1) /
          ((r + 1 : ℕ) : ℂ)) :=
  localRankinEulerS_eq_exp_tsum_powerSum_of_jacquetShalika M₁.one_lt_q
    (jacquet_shalika_satake_bound hn M₁) (jacquet_shalika_satake_bound hm M₂) hs

/-- Critical-edge regularity along the vertical line $s = 1 + i t$ ($t \in \mathbb{R}$):
`localRankinEulerS` is holomorphic and non-zero at $1 + i t$ for every real $t$. -/
theorem localRankinEulerS_critical_line_regular {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    {q : ℝ} {α : Fin (n + 1) → ℂ} {β : Fin (m + 1) → ℂ}
    (M₁ : UnramifiedMirabolicKirillovSpace n q α)
    (M₂ : UnramifiedMirabolicKirillovSpace m q β) (t : ℝ) :
    DifferentiableAt ℂ (localRankinEulerS (n + 1) (m + 1) q α β) (1 + Complex.I * (t : ℂ)) ∧
      localRankinEulerS (n + 1) (m + 1) q α β (1 + Complex.I * (t : ℂ)) ≠ 0 := by
  have hs : 1 ≤ (1 + Complex.I * (t : ℂ)).re := by simp
  exact ⟨differentiableAt_localRankinEulerS_of_mirabolicKirillov hn hm M₁ M₂ hs,
    localRankinEulerS_ne_zero_of_mirabolicKirillov hn hm M₁ M₂ hs⟩

/-- Non-vanishing of the contragredient local Rankin–Selberg Euler factor
$L_q(s, \alpha \times \overline{\beta})$ across $\mathrm{Re}(s) \ge 1$ ($n, m \ge 1$). -/
theorem contragredient_localRankinEulerS_ne_zero_of_mirabolicKirillov {n m : ℕ} (hn : 1 ≤ n)
    (hm : 1 ≤ m) {q : ℝ} {α : Fin (n + 1) → ℂ} {β : Fin (m + 1) → ℂ}
    (M₁ : UnramifiedMirabolicKirillovSpace n q α)
    (M₂ : UnramifiedMirabolicKirillovSpace m q β) {s : ℂ} (hs : 1 ≤ s.re) :
    localRankinEulerS (n + 1) (m + 1) q α (conjSatake (m + 1) β) s ≠ 0 := by
  have hβ_conj : ∀ j : Fin (m + 1), ‖conjSatake (m + 1) β j‖ < Real.sqrt q := fun j ↦ by
    simpa only [norm_conjSatake_apply] using jacquet_shalika_satake_bound hm M₂ j
  exact localRankinEulerS_ne_zero_of_jacquetShalika M₁.one_lt_q
    (jacquet_shalika_satake_bound hn M₁) hβ_conj hs

/-- Holomorphicity of the contragredient local Rankin–Selberg Euler factor
$L_q(s, \alpha \times \overline{\beta})$ across $\mathrm{Re}(s) \ge 1$ ($n, m \ge 1$). -/
theorem differentiableAt_contragredient_localRankinEulerS_of_mirabolicKirillov {n m : ℕ}
    (hn : 1 ≤ n) (hm : 1 ≤ m) {q : ℝ} {α : Fin (n + 1) → ℂ} {β : Fin (m + 1) → ℂ}
    (M₁ : UnramifiedMirabolicKirillovSpace n q α)
    (M₂ : UnramifiedMirabolicKirillovSpace m q β) {s : ℂ} (hs : 1 ≤ s.re) :
    DifferentiableAt ℂ (localRankinEulerS (n + 1) (m + 1) q α (conjSatake (m + 1) β)) s := by
  have hβ_conj : ∀ j : Fin (m + 1), ‖conjSatake (m + 1) β j‖ < Real.sqrt q := fun j ↦ by
    simpa only [norm_conjSatake_apply] using jacquet_shalika_satake_bound hm M₂ j
  exact differentiableAt_localRankinEulerS_of_jacquetShalika M₁.one_lt_q
    (jacquet_shalika_satake_bound hn M₁) hβ_conj hs

/-- **Contragredient Self-Rankin Real Positivity**: for any unramified mirabolic Kirillov space
`M : UnramifiedMirabolicKirillovSpace n q α` ($n \ge 1$) and real $\sigma \ge 1$, the
self-Rankin–Selberg local Euler factor $L_q(\sigma, \alpha \times \overline{\alpha})$ is real and
satisfies $1 \le \mathrm{Re}\,L_q(\sigma, \alpha \times \overline{\alpha})$. -/
theorem self_localRankinEulerS_pos_of_mirabolicKirillov {n : ℕ} (hn : 1 ≤ n) {q : ℝ}
    {α : Fin (n + 1) → ℂ} (M : UnramifiedMirabolicKirillovSpace n q α) {σ : ℝ} (hσ : 1 ≤ σ) :
    (localRankinEulerS (n + 1) (n + 1) q α (conjSatake (n + 1) α) (σ : ℂ)).im = 0 ∧
      1 ≤ (localRankinEulerS (n + 1) (n + 1) q α (conjSatake (n + 1) α) (σ : ℂ)).re :=
  one_le_re_self_localRankinEulerS M.one_lt_q (jacquet_shalika_satake_bound hn M) hσ

/-- Non-vanishing of any finite Euler product of unramified local Rankin–Selberg factors across
$\mathrm{Re}(s) \ge 1$ when each place $v \in S$ admits unramified mirabolic Kirillov spaces
($n_v, m_v \ge 1$). -/
theorem prod_localRankinEulerS_ne_zero_of_mirabolicKirillov {ι : Type*} (S : Finset ι)
    (n m : ι → ℕ) (q : ι → ℝ) (α : ∀ v, Fin (n v + 1) → ℂ) (β : ∀ v, Fin (m v + 1) → ℂ)
    (hn : ∀ v ∈ S, 1 ≤ n v) (hm : ∀ v ∈ S, 1 ≤ m v)
    (M₁ : ∀ v ∈ S, UnramifiedMirabolicKirillovSpace (n v) (q v) (α v))
    (M₂ : ∀ v ∈ S, UnramifiedMirabolicKirillovSpace (m v) (q v) (β v))
    {s : ℂ} (hs : 1 ≤ s.re) :
    (∏ v ∈ S, localRankinEulerS (n v + 1) (m v + 1) (q v) (α v) (β v) s) ≠ 0 :=
  prod_localRankinEulerS_ne_zero_of_jacquetShalika S (fun v ↦ n v + 1) (fun v ↦ m v + 1) q α β
    (fun v hv ↦ (M₁ v hv).one_lt_q)
    (fun v hv ↦ jacquet_shalika_satake_bound (hn v hv) (M₁ v hv))
    (fun v hv ↦ jacquet_shalika_satake_bound (hm v hv) (M₂ v hv)) hs

/-- Holomorphicity of any finite Euler product of unramified local Rankin–Selberg factors across
$\mathrm{Re}(s) \ge 1$ when each place $v \in S$ admits unramified mirabolic Kirillov spaces
($n_v, m_v \ge 1$). -/
theorem differentiableAt_prod_localRankinEulerS_of_mirabolicKirillov {ι : Type*} (S : Finset ι)
    (n m : ι → ℕ) (q : ι → ℝ) (α : ∀ v, Fin (n v + 1) → ℂ) (β : ∀ v, Fin (m v + 1) → ℂ)
    (hn : ∀ v ∈ S, 1 ≤ n v) (hm : ∀ v ∈ S, 1 ≤ m v)
    (M₁ : ∀ v ∈ S, UnramifiedMirabolicKirillovSpace (n v) (q v) (α v))
    (M₂ : ∀ v ∈ S, UnramifiedMirabolicKirillovSpace (m v) (q v) (β v))
    {s : ℂ} (hs : 1 ≤ s.re) :
    DifferentiableAt ℂ
      (fun w : ℂ ↦ ∏ v ∈ S, localRankinEulerS (n v + 1) (m v + 1) (q v) (α v) (β v) w) s :=
  differentiableAt_prod_localRankinEulerS_of_jacquetShalika S (fun v ↦ n v + 1) (fun v ↦ m v + 1)
    q α β (fun v hv ↦ (M₁ v hv).one_lt_q)
    (fun v hv ↦ jacquet_shalika_satake_bound (hn v hv) (M₁ v hv))
    (fun v hv ↦ jacquet_shalika_satake_bound (hm v hv) (M₂ v hv)) hs

/-- Reciprocal finite-product invariance: dividing out any finite set $S$ of unramified local
Rankin–Selberg factors yields a function that remains holomorphic and non-zero across
$\mathrm{Re}(s) \ge 1$, so excising or adjoining finitely many unramified places never creates or
cancels a pole or zero at $s = 1$. -/
theorem differentiableAt_inv_prod_localRankinEulerS_of_mirabolicKirillov {ι : Type*}
    (S : Finset ι) (n m : ι → ℕ) (q : ι → ℝ) (α : ∀ v, Fin (n v + 1) → ℂ)
    (β : ∀ v, Fin (m v + 1) → ℂ) (hn : ∀ v ∈ S, 1 ≤ n v) (hm : ∀ v ∈ S, 1 ≤ m v)
    (M₁ : ∀ v ∈ S, UnramifiedMirabolicKirillovSpace (n v) (q v) (α v))
    (M₂ : ∀ v ∈ S, UnramifiedMirabolicKirillovSpace (m v) (q v) (β v))
    {s : ℂ} (hs : 1 ≤ s.re) :
    DifferentiableAt ℂ
      (fun w : ℂ ↦ (∏ v ∈ S, localRankinEulerS (n v + 1) (m v + 1) (q v) (α v) (β v) w)⁻¹) s ∧
      (∏ v ∈ S, localRankinEulerS (n v + 1) (m v + 1) (q v) (α v) (β v) s)⁻¹ ≠ 0 := by
  have hdiff :=
    differentiableAt_prod_localRankinEulerS_of_mirabolicKirillov S n m q α β hn hm M₁ M₂ hs
  have hne :=
    prod_localRankinEulerS_ne_zero_of_mirabolicKirillov S n m q α β hn hm M₁ M₂ hs
  exact ⟨hdiff.inv hne, inv_ne_zero hne⟩

/-- **Uniform Open-Strip Finite-Product Continuation Theorem**: for any finite set of places $S$
equipped with unramified mirabolic Kirillov spaces ($n_v, m_v \ge 1$), there exists a uniform
margin $\delta > 0$ such that the finite Euler product is simultaneously complex-differentiable
and non-zero on the entire open half-plane $\mathrm{Re}(s) > 1 - \delta$. -/
theorem exists_re_margin_prod_localRankinEulerS_of_mirabolicKirillov {ι : Type*} (S : Finset ι)
    (n m : ι → ℕ) (q : ι → ℝ) (α : ∀ v, Fin (n v + 1) → ℂ) (β : ∀ v, Fin (m v + 1) → ℂ)
    (hn : ∀ v ∈ S, 1 ≤ n v) (hm : ∀ v ∈ S, 1 ≤ m v)
    (M₁ : ∀ v ∈ S, UnramifiedMirabolicKirillovSpace (n v) (q v) (α v))
    (M₂ : ∀ v ∈ S, UnramifiedMirabolicKirillovSpace (m v) (q v) (β v)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ s : ℂ, 1 - δ < s.re →
      DifferentiableAt ℂ
        (fun w : ℂ ↦ ∏ v ∈ S, localRankinEulerS (n v + 1) (m v + 1) (q v) (α v) (β v) w) s ∧
        (∏ v ∈ S, localRankinEulerS (n v + 1) (m v + 1) (q v) (α v) (β v) s) ≠ 0 := by
  induction S using Finset.cons_induction with
  | empty =>
    refine ⟨1, zero_lt_one, fun s _ ↦ ?_⟩
    simpa only [Finset.prod_empty] using ⟨differentiableAt_const (1 : ℂ), one_ne_zero⟩
  | cons a t ha ih =>
    have hmem_a : a ∈ Finset.cons a t ha := Finset.mem_cons_self a t
    obtain ⟨δ₁, hδ₁, hhead⟩ := exists_re_margin_localRankin_of_kirillovSpace
      (hn a hmem_a) (hm a hmem_a) (M₁ a hmem_a) (M₂ a hmem_a)
    obtain ⟨δ₂, hδ₂, htail⟩ := ih
      (fun v hv ↦ hn v (Finset.mem_cons_of_mem hv))
      (fun v hv ↦ hm v (Finset.mem_cons_of_mem hv))
      (fun v hv ↦ M₁ v (Finset.mem_cons_of_mem hv))
      (fun v hv ↦ M₂ v (Finset.mem_cons_of_mem hv))
    refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun s hs ↦ ?_⟩
    have hs₁ : 1 - δ₁ < s.re := lt_of_le_of_lt (sub_le_sub_left (min_le_left δ₁ δ₂) 1) hs
    have hs₂ : 1 - δ₂ < s.re := lt_of_le_of_lt (sub_le_sub_left (min_le_right δ₁ δ₂) 1) hs
    obtain ⟨-, hhead_ne, hhead_diff, -⟩ := hhead s hs₁
    obtain ⟨htail_diff, htail_ne⟩ := htail s hs₂
    have hmul_diff : DifferentiableAt ℂ
        (fun w : ℂ ↦ localRankinEulerS (n a + 1) (m a + 1) (q a) (α a) (β a) w *
          ∏ v ∈ t, localRankinEulerS (n v + 1) (m v + 1) (q v) (α v) (β v) w) s :=
      hhead_diff.mul htail_diff
    simpa only [Finset.prod_cons] using ⟨hmul_diff, mul_ne_zero hhead_ne htail_ne⟩

end LocalRankinWhittakerAndEuler

/-! ### 4. Global Mirabolic Families, Concrete Witnesses, and Boundary/Rank Sharpness -/

section GlobalFamiliesAndSharpness

/-- Global place-indexed family of unramified mirabolic Kirillov $L^2$-spaces on
$\mathrm{GL}_{n+1}$ outside a finite set of ramified/archimedean places $S \subset \iota$. -/
structure UnramifiedMirabolicFamily (ι : Type*) (S : Finset ι) (n : ℕ) where
  /-- Residue field cardinalities $q_v$ indexed by places $v \in \iota$. -/
  q : ι → ℝ
  /-- Local Satake $(n + 1)$-tuples $\alpha_v$ indexed by places $v \in \iota$. -/
  satake : ι → Fin (n + 1) → ℂ
  /-- Unramified mirabolic Kirillov $L^2$-spaces for all places $v \notin S$. -/
  kirillov : ∀ v, v ∉ S → UnramifiedMirabolicKirillovSpace n (q v) (satake v)

/-- Residue cardinality bound $1 < q_v$ at every unramified place $v \notin S$. -/
theorem UnramifiedMirabolicFamily.one_lt_q {ι : Type*} {S : Finset ι} {n : ℕ}
    (F : UnramifiedMirabolicFamily ι S n) {v : ι} (hv : v ∉ S) :
    1 < F.q v :=
  (F.kirillov v hv).one_lt_q

/-- Non-vanishing of every Satake parameter $\alpha_{v, i} \ne 0$ at $v \notin S$. -/
theorem UnramifiedMirabolicFamily.satake_ne_zero {ι : Type*} {S : Finset ι} {n : ℕ}
    (F : UnramifiedMirabolicFamily ι S n) {v : ι} (hv : v ∉ S) (i : Fin (n + 1)) :
    F.satake v i ≠ 0 :=
  (F.kirillov v hv).satake_ne_zero i

/-- Uniform place-by-place Jacquet–Shalika bound $\|\alpha_{v, i}\| < \sqrt{q_v}$ for all
$v \notin S$ ($n \ge 1$). -/
theorem UnramifiedMirabolicFamily.jacquet_shalika_bound {ι : Type*} {S : Finset ι} {n : ℕ}
    (hn : 1 ≤ n) (F : UnramifiedMirabolicFamily ι S n) {v : ι} (hv : v ∉ S)
    (i : Fin (n + 1)) :
    ‖F.satake v i‖ < Real.sqrt (F.q v) :=
  jacquet_shalika_satake_bound hn (F.kirillov v hv) i

/-- Uniform place-by-place two-sided unitary strip bounds
$(\sqrt{q_v})^{-1} < \|\alpha_{v, i}\| < \sqrt{q_v}$ for all $v \notin S$ ($n \ge 1$) when each
unramified Satake tuple is Hermitian self-dual. -/
theorem UnramifiedMirabolicFamily.unitary_strip_bounds {ι : Type*} {S : Finset ι} {n : ℕ}
    (hn : 1 ≤ n) (F : UnramifiedMirabolicFamily ι S n)
    (hH : ∀ v, v ∉ S → IsHermitianSelfDualSatake (n + 1) (F.satake v))
    {v : ι} (hv : v ∉ S) (i : Fin (n + 1)) :
    (Real.sqrt (F.q v))⁻¹ < ‖F.satake v i‖ ∧ ‖F.satake v i‖ < Real.sqrt (F.q v) :=
  (jacquet_shalika_unitary_strip hn (F.kirillov v hv) (hH v hv) i).2

/-- Uniform place-by-place logarithmic exponent bound
$|\log \|\alpha_{v, i}\| / \log q_v| < 1 / 2$ for all $v \notin S$ ($n \ge 1$). -/
theorem UnramifiedMirabolicFamily.log_exponent_bound {ι : Type*} {S : Finset ι} {n : ℕ}
    (hn : 1 ≤ n) (F : UnramifiedMirabolicFamily ι S n)
    (hH : ∀ v, v ∉ S → IsHermitianSelfDualSatake (n + 1) (F.satake v))
    {v : ι} (hv : v ∉ S) (i : Fin (n + 1)) :
    |Real.log ‖F.satake v i‖ / Real.log (F.q v)| < 1 / 2 :=
  jacquet_shalika_log_exponent_bound hn (F.kirillov v hv) (hH v hv) i

/-- Finite-set contragredient Euler-product holomorphy and non-vanishing across
$\mathrm{Re}(s) \ge 1$ for any two global unramified mirabolic families sharing residue
cardinalities on $T$ with $T \cap S_1 = \emptyset$ and $T \cap S_2 = \emptyset$. -/
theorem UnramifiedMirabolicFamily.prod_contragredient_localRankin_regular {ι : Type*}
    {S₁ S₂ : Finset ι} {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    (F₁ : UnramifiedMirabolicFamily ι S₁ n) (F₂ : UnramifiedMirabolicFamily ι S₂ m)
    (T : Finset ι) (hT₁ : Disjoint T S₁) (hT₂ : Disjoint T S₂)
    (hq_eq : ∀ v ∈ T, F₁.q v = F₂.q v) {s : ℂ} (hs : 1 ≤ s.re) :
    DifferentiableAt ℂ
      (fun w : ℂ ↦ ∏ v ∈ T, localRankinEulerS (n + 1) (m + 1) (F₁.q v) (F₁.satake v)
        (conjSatake (m + 1) (F₂.satake v)) w) s ∧
      (∏ v ∈ T, localRankinEulerS (n + 1) (m + 1) (F₁.q v) (F₁.satake v)
        (conjSatake (m + 1) (F₂.satake v)) s) ≠ 0 := by
  have hqT : ∀ v ∈ T, 1 < F₁.q v := fun v hv ↦
    F₁.one_lt_q (Finset.disjoint_left.mp hT₁ hv)
  have hαT : ∀ v ∈ T, ∀ i : Fin (n + 1), ‖F₁.satake v i‖ < Real.sqrt (F₁.q v) := fun v hv i ↦
    F₁.jacquet_shalika_bound hn (Finset.disjoint_left.mp hT₁ hv) i
  have hβT : ∀ v ∈ T, ∀ j : Fin (m + 1),
      ‖conjSatake (m + 1) (F₂.satake v) j‖ < Real.sqrt (F₁.q v) := by
    intro v hv j
    rw [norm_conjSatake_apply, hq_eq v hv]
    exact F₂.jacquet_shalika_bound hm (Finset.disjoint_left.mp hT₂ hv) j
  exact ⟨differentiableAt_prod_localRankinEulerS_of_jacquetShalika T (fun _ ↦ n + 1)
      (fun _ ↦ m + 1) F₁.q F₁.satake (fun v ↦ conjSatake (m + 1) (F₂.satake v))
      hqT hαT hβT hs,
    prod_localRankinEulerS_ne_zero_of_jacquetShalika T (fun _ ↦ n + 1)
      (fun _ ↦ m + 1) F₁.q F₁.satake (fun v ↦ conjSatake (m + 1) (F₂.satake v))
      hqT hαT hβT hs⟩

/-- Concrete $\mathbb{N}$-indexed global non-tempered complementary-series witness on
$\mathrm{GL}_2$ outside $S = \{0, 1\}$, with $q_v = v$ and Satake pair $(v^{1/4}, v^{-1/4})$ for
every $v \ge 2$. -/
noncomputable def natComplementaryMirabolicFamily :
    UnramifiedMirabolicFamily ℕ ({0, 1} : Finset ℕ) 1 where
  q v := (v : ℝ)
  satake v := gl2ComplementarySatake (v : ℝ)
  kirillov v hv := by
    have hv0 : v ≠ 0 := fun h ↦ hv (by simp [h])
    have hv1 : v ≠ 1 := fun h ↦ hv (by simp [h])
    have hgt : (1 : ℝ) < (v : ℝ) := by
      exact_mod_cast (show 1 < v by omega)
    exact gl2ComplementarySeriesKirillovSpace hgt

@[simp]
theorem natComplementaryMirabolicFamily_q (v : ℕ) :
    natComplementaryMirabolicFamily.q v = (v : ℝ) := rfl

@[simp]
theorem natComplementaryMirabolicFamily_satake (v : ℕ) :
    natComplementaryMirabolicFamily.satake v = gl2ComplementarySatake (v : ℝ) := rfl

/-- At every place $v \notin \{0, 1\}$, `AutomorphicForm.natComplementaryMirabolicFamily` is
strictly non-tempered ($1 < \|\alpha_{v, 0}\|$) yet satisfies the two-sided unitary Jacquet–Shalika
strip bounds $(\sqrt{v})^{-1} < \|\alpha_{v, i}\| < \sqrt{v}$. -/
theorem natComplementaryMirabolicFamily_strip_witness {v : ℕ}
    (hv : v ∉ ({0, 1} : Finset ℕ)) :
    1 < ‖natComplementaryMirabolicFamily.satake v 0‖ ∧
      ∀ i : Fin 2,
        (Real.sqrt (v : ℝ))⁻¹ < ‖natComplementaryMirabolicFamily.satake v i‖ ∧
          ‖natComplementaryMirabolicFamily.satake v i‖ < Real.sqrt (v : ℝ) := by
  have hgt : (1 : ℝ) < (v : ℝ) :=
    natComplementaryMirabolicFamily.one_lt_q hv
  refine ⟨one_lt_norm_gl2ComplementarySatake_zero hgt, fun i ↦ ?_⟩
  have hH : ∀ w, w ∉ ({0, 1} : Finset ℕ) →
      IsHermitianSelfDualSatake 2 (natComplementaryMirabolicFamily.satake w) := by
    intro w hw
    have hw_gt : (1 : ℝ) < (w : ℝ) := natComplementaryMirabolicFamily.one_lt_q hw
    have heq : natComplementaryMirabolicFamily.satake w = complementarySatakePair (w : ℝ) := rfl
    rw [heq]
    exact isHermitianSelfDualSatake_complementarySatakePair hw_gt
  simpa using natComplementaryMirabolicFamily.unitary_strip_bounds le_rfl hH hv i

/-- Concrete $\mathbb{N}$-indexed global tempered $\mathrm{GL}_3$ mirabolic family outside
$S = \{0, 1\}$, with $q_v = v$ and Satake triple $(1, i, -i)$ for every $v \ge 2$. -/
noncomputable def natTemperedGL3MirabolicFamily :
    UnramifiedMirabolicFamily ℕ ({0, 1} : Finset ℕ) 2 where
  q v := (v : ℝ)
  satake _ := gl3TemperedSatake
  kirillov v hv := by
    have hv0 : v ≠ 0 := fun h ↦ hv (by simp [h])
    have hv1 : v ≠ 1 := fun h ↦ hv (by simp [h])
    have hgt : (1 : ℝ) < (v : ℝ) := by
      exact_mod_cast (show 1 < v by omega)
    exact gl3TemperedKirillovSpace hgt

@[simp]
theorem natTemperedGL3MirabolicFamily_q (v : ℕ) :
    natTemperedGL3MirabolicFamily.q v = (v : ℝ) := rfl

@[simp]
theorem natTemperedGL3MirabolicFamily_satake (v : ℕ) :
    natTemperedGL3MirabolicFamily.satake v = gl3TemperedSatake := rfl

/-- **Tempered $\mathrm{GL}_2 \times \mathrm{GL}_3$ Unramified Mirabolic Witness**: for every
$q > 1$, `gl2TemperedKirillovSpace` and `gl3TemperedKirillovSpace` simultaneously inhabit all
unitary strip and mixed $\mathrm{GL}_2 \times \mathrm{GL}_3$ Rankin–Selberg regularity conclusions
across $\mathrm{Re}(s) \ge 1$. -/
theorem tempered_gl2_gl3_mirabolic_witness {q : ℝ} (hq : 1 < q) {s : ℂ} (hs : 1 ≤ s.re) :
    IsHermitianSelfDualSatake 2 gl2TemperedSatake ∧
      IsHermitianSelfDualSatake 3 gl3TemperedSatake ∧
      (∀ i : Fin 2, (Real.sqrt q)⁻¹ < ‖gl2TemperedSatake i‖ ∧
        ‖gl2TemperedSatake i‖ < Real.sqrt q) ∧
      (∀ j : Fin 3, (Real.sqrt q)⁻¹ < ‖gl3TemperedSatake j‖ ∧
        ‖gl3TemperedSatake j‖ < Real.sqrt q) ∧
      DifferentiableAt ℂ (localRankinEulerS 2 3 q gl2TemperedSatake gl3TemperedSatake) s ∧
      localRankinEulerS 2 3 q gl2TemperedSatake gl3TemperedSatake s ≠ 0 := by
  have hH₂ : IsHermitianSelfDualSatake 2 gl2TemperedSatake :=
    isHermitianSelfDualSatake_of_norm_eq_one 2 gl2TemperedSatake fun i ↦ by
      fin_cases i
      · exact norm_one
      · change ‖(-1 : ℂ)‖ = 1
        rw [norm_neg, norm_one]
  have hH₃ : IsHermitianSelfDualSatake 3 gl3TemperedSatake :=
    isHermitianSelfDualSatake_of_norm_eq_one 3 gl3TemperedSatake fun j ↦ by
      fin_cases j
      · exact norm_one
      · exact Complex.norm_I
      · change ‖(-Complex.I : ℂ)‖ = 1
        rw [norm_neg, Complex.norm_I]
  refine ⟨hH₂, hH₃,
    fun i ↦ (jacquet_shalika_unitary_strip le_rfl (gl2TemperedKirillovSpace hq) hH₂ i).2,
    fun j ↦ (jacquet_shalika_unitary_strip (by decide) (gl3TemperedKirillovSpace hq) hH₃ j).2,
    differentiableAt_localRankinEulerS_of_mirabolicKirillov le_rfl (by decide)
      (gl2TemperedKirillovSpace hq) (gl3TemperedKirillovSpace hq) hs,
    localRankinEulerS_ne_zero_of_mirabolicKirillov le_rfl (by decide)
      (gl2TemperedKirillovSpace hq) (gl3TemperedKirillovSpace hq) hs⟩

/-- Exact logarithmic Satake exponent $|\log \|\alpha_{\mathrm{comp}}(q)_0\| / \log q| = 1 / 4$
for the non-tempered $\mathrm{GL}_2$ complementary-series parameter $q^{1/4}$ ($q > 1$). -/
theorem log_exponent_gl2ComplementarySatake_zero {q : ℝ} (hq : 1 < q) :
    |Real.log ‖gl2ComplementarySatake q 0‖ / Real.log q| = 1 / 4 := by
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hlogq : 0 < Real.log q := Real.log_pos hq
  have hrpos : 0 < q ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hq0 _
  have hnorm : ‖gl2ComplementarySatake q 0‖ = q ^ (1 / 4 : ℝ) := by
    change ‖((q ^ (1 / 4 : ℝ) : ℝ) : ℂ)‖ = q ^ (1 / 4 : ℝ)
    rw [Complex.norm_real, Real.norm_of_nonneg hrpos.le]
  rw [hnorm, Real.log_rpow hq0, mul_div_cancel_right₀ _ hlogq.ne', abs_of_pos (by norm_num)]

/-- **Non-Tempered Unitary Complementary-Series Strict Strip Witness**: for every $q > 1$, the
$\mathrm{GL}_2$ Satake pair $(q^{1/4}, q^{-1/4})$ admits a genuine unramified mirabolic Kirillov
space, is Hermitian self-dual of determinant $1$, strictly violates the Ramanujan–Petersson circle
bound ($1 < \|\alpha_0\|$), lies strictly inside $(q^{-1/2}, q^{1/2})$, and yields a holomorphic
non-vanishing self-Rankin–Selberg Euler factor across $\mathrm{Re}(s) \ge 1$. -/
theorem gl2_complementary_series_strict_strip_witness {q : ℝ} (hq : 1 < q) :
    Nonempty (UnramifiedMirabolicKirillovSpace 1 q (gl2ComplementarySatake q)) ∧
      IsHermitianSelfDualSatake 2 (gl2ComplementarySatake q) ∧
      (∏ i : Fin 2, gl2ComplementarySatake q i) = 1 ∧
      1 < ‖gl2ComplementarySatake q 0‖ ∧
      (∀ i : Fin 2, (Real.sqrt q)⁻¹ < ‖gl2ComplementarySatake q i‖ ∧
        ‖gl2ComplementarySatake q i‖ < Real.sqrt q) ∧
      (∀ s : ℂ, 1 ≤ s.re →
        DifferentiableAt ℂ
          (localRankinEulerS 2 2 q (gl2ComplementarySatake q)
            (conjSatake 2 (gl2ComplementarySatake q))) s ∧
          localRankinEulerS 2 2 q (gl2ComplementarySatake q)
            (conjSatake 2 (gl2ComplementarySatake q)) s ≠ 0) := by
  let M := gl2ComplementarySeriesKirillovSpace hq
  have heq : gl2ComplementarySatake q = complementarySatakePair q := rfl
  have hH : IsHermitianSelfDualSatake 2 (gl2ComplementarySatake q) := by
    rw [heq]
    exact isHermitianSelfDualSatake_complementarySatakePair hq
  have hdet : (∏ i : Fin 2, gl2ComplementarySatake q i) = 1 := by
    rw [heq]
    exact prod_complementarySatakePair hq
  refine ⟨⟨M⟩, hH, hdet, one_lt_norm_gl2ComplementarySatake_zero hq,
    fun i ↦ (jacquet_shalika_unitary_strip le_rfl M hH i).2, fun s hs ↦ ?_⟩
  exact ⟨differentiableAt_contragredient_localRankinEulerS_of_mirabolicKirillov le_rfl le_rfl
      M M hs,
    contragredient_localRankinEulerS_ne_zero_of_mirabolicKirillov le_rfl le_rfl M M hs⟩

/-- Real self-conjugacy of the $\mathrm{GL}_2$ trivial-representation Satake pair
$(\sqrt{q}, (\sqrt{q})^{-1})$ under `conjSatake`. -/
theorem conjSatake_gl2TrivialSatake (q : ℝ) :
    conjSatake 2 (gl2TrivialSatake q) = gl2TrivialSatake q := by
  ext i
  fin_cases i
  · change star (Real.sqrt q : ℂ) = (Real.sqrt q : ℂ)
    exact Complex.conj_ofReal _
  · change star (((Real.sqrt q : ℂ))⁻¹) = ((Real.sqrt q : ℂ))⁻¹
    rw [RCLike.star_def, map_inv₀, Complex.conj_ofReal]

/-- **Boundary Sharpness at the $\mathrm{GL}_2$ Trivial Representation**: for $q > 1$, the
unitary Satake pair $\alpha_{\mathrm{triv}}(q) = (\sqrt{q}, (\sqrt{q})^{-1})$ is Hermitian
self-dual with determinant $1$, admits no unramified mirabolic Kirillov $L^2$-space, sits directly
on the Jacquet–Shalika boundary $\|\alpha_0\| = \sqrt{q}$, and forces the contragredient
self-Rankin–Selberg denominator to vanish at $s = 1$. -/
theorem gl2_trivial_rep_boundary_sharpness {q : ℝ} (hq : 1 < q) :
    IsHermitianSelfDualSatake 2 (gl2TrivialSatake q) ∧
      (∏ i : Fin 2, gl2TrivialSatake q i) = 1 ∧
      IsEmpty (UnramifiedMirabolicKirillovSpace 1 q (gl2TrivialSatake q)) ∧
      ‖gl2TrivialSatake q 0‖ = Real.sqrt q ∧
      localRankinDenom 2 2 (gl2TrivialSatake q) (conjSatake 2 (gl2TrivialSatake q))
        ((q : ℂ) ^ (-(1 : ℂ))) = 0 := by
  have hsqrt_pos : 0 < Real.sqrt q := Real.sqrt_pos.mpr (zero_lt_one.trans hq)
  have heq_pair : gl2TrivialSatake q = ![(Real.sqrt q : ℂ), ((Real.sqrt q : ℂ))⁻¹] := rfl
  have heq_lr : gl2TrivialSatake q = localRankinGL2TrivialSatake q := rfl
  refine ⟨?_, ?_, isEmpty_kirillovSpace_gl2_trivial_rep hq, ?_, ?_⟩
  · rw [heq_pair]
    exact isHermitianSelfDualSatake_real_inv_pair hsqrt_pos.ne'
  · rw [heq_pair]
    exact prod_real_inv_pair hsqrt_pos.ne'
  · rw [heq_lr]
    exact norm_localRankinGL2TrivialSatake_zero q
  · rw [conjSatake_gl2TrivialSatake, heq_lr]
    exact localRankinDenom_localRankinGL2TrivialSatake_cpow_neg_one hq

/-- **Rank-$1$ ($\mathrm{GL}_1$, $n = 0$) Kirillov Space Producer**: because the mirabolic subgroup
$P_1 = \{1\}$ of $\mathrm{GL}_1$ is trivial (`EffectiveCoweight 0` is a singleton), *every*
nonzero scalar $c \in \mathbb{C}^\times$ admits an unramified mirabolic Kirillov space at $n = 0$
regardless of $\|c\|$. -/
noncomputable def mkGL1MirabolicKirillovSpace {q : ℝ} (hq : 1 < q) {c : ℂ} (hc : c ≠ 0) :
    UnramifiedMirabolicKirillovSpace 0 q ![c] where
  one_lt_q := hq
  satake_ne_zero i := by
    fin_cases i
    exact hc
  wSph := casselmanShalikaVal 1 q ![c]
  w_sph_eq _ := rfl
  summable_kirillov := by
    refine summable_of_ne_finset_zero (s := {⟨0, antitone_const⟩}) fun μ hμ ↦ ?_
    exfalso
    apply hμ
    rw [Finset.mem_singleton]
    ext i
    exact Fin.elim0 i

/-- At rank $1$ ($n = 0$), the mirabolic Kirillov norm squared equals $1$ for every $c \ne 0$. -/
@[simp]
theorem kirillovNormSq_mkGL1MirabolicKirillovSpace {q : ℝ} (hq : 1 < q) {c : ℂ} (hc : c ≠ 0) :
    kirillovNormSq (mkGL1MirabolicKirillovSpace hq hc) = 1 := by
  rw [← tsum_mirabolicEmbed_coweightSchur_eq_kirillovNormSq,
    tsum_eq_single ⟨0, antitone_const⟩]
  · have h0 : mirabolicTorusEmbed 0 (⟨0, antitone_const⟩ : EffectiveCoweight 0).1 = 0 :=
      mirabolicTorusEmbed_zero 0
    rw [h0, coweightSchur_zero_coweight]
    simp
  · intro μ hμ
    exfalso
    apply hμ
    ext i
    exact Fin.elim0 i

/-- **Rank-$1$ Sharpness (`1 ≤ n` Necessity)**: at $n = 0$ ($\mathrm{GL}_1$), for every $q > 1$ and
every threshold $R \in \mathbb{R}$, there exists $c \in \mathbb{C}^\times$ admitting a genuine
`UnramifiedMirabolicKirillovSpace 0 q ![c]` with $\max(\sqrt{q}, R) < \|c\|$, proving that the
non-abelian rank hypothesis $1 \le n$ ($\mathrm{GL}_{\ge 2}$) in `jacquet_shalika_satake_bound`
cannot be dropped. -/
theorem exists_gl1_kirillovSpace_norm_gt_sqrt {q : ℝ} (hq : 1 < q) (R : ℝ) :
    ∃ c : ℂ, Nonempty (UnramifiedMirabolicKirillovSpace 0 q ![c]) ∧
      max (Real.sqrt q) R < ‖(![c] : Fin 1 → ℂ) 0‖ := by
  let B : ℝ := max (Real.sqrt q) R + 1
  have hB_gt : max (Real.sqrt q) R < B := by linarith
  have hsqrt_pos : 0 < Real.sqrt q := Real.sqrt_pos.mpr (zero_lt_one.trans hq)
  have hB_pos : 0 < B := lt_of_lt_of_le hsqrt_pos (le_trans (le_max_left _ _) hB_gt.le)
  have hc_ne : (B : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hB_pos.ne'
  refine ⟨(B : ℂ), ⟨mkGL1MirabolicKirillovSpace hq hc_ne⟩, ?_⟩
  simp only [Matrix.cons_val_zero, Complex.norm_real, Real.norm_of_nonneg hB_pos.le]
  exact hB_gt

/-- At $n = 0$ ($\mathrm{GL}_1$) and $c = q > \sqrt{q}$, `UnramifiedMirabolicKirillovSpace 0 q ![q]`
is inhabited yet the $\mathrm{GL}_1 \times \mathrm{GL}_1$ local Rankin–Selberg denominator
`localRankinDenom 1 1 ![(q : ℂ)] ![1] (q ^ (-1))` equals $1 - q \cdot q^{-1} = 0$ at $s = 1$. -/
theorem gl1_kirillovSpace_rankin_pole_at_one {q : ℝ} (hq : 1 < q) :
    Nonempty (UnramifiedMirabolicKirillovSpace 0 q ![(q : ℂ)]) ∧
      Real.sqrt q < ‖(![(q : ℂ)] : Fin 1 → ℂ) 0‖ ∧
      localRankinDenom 1 1 ![(q : ℂ)] ![1] ((q : ℂ) ^ (-(1 : ℂ))) = 0 := by
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hqC_ne : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq0.ne'
  refine ⟨⟨mkGL1MirabolicKirillovSpace hq hqC_ne⟩, ?_, ?_⟩
  · simp only [Matrix.cons_val_zero, Complex.norm_real, Real.norm_of_nonneg hq0.le]
    nlinarith [Real.sq_sqrt hq0.le, Real.sqrt_pos.mpr hq0]
  · rw [localRankinDenom_one_one, Complex.cpow_neg_one]
    simp only [Matrix.cons_val_zero, mul_one]
    exact sub_eq_zero.mpr (mul_inv_cancel₀ hqC_ne).symm

end GlobalFamiliesAndSharpness

end AutomorphicForm
