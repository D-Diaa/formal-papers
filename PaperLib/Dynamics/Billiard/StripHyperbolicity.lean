module

public import PaperLib.Dynamics.Billiard.CollisionCone
public import PaperLib.Dynamics.Billiard.HomogeneityStrip

/-!
# Unstable Vector Strip Expansion, Maximal $u$-Curve Bounds, and Uniform Hyperbolicity

This module formalizes single-collision and homogeneity-strip tangent vector expansion, discrete
square-root $u$-curve length recurrences across grazing singularities, and $n$-step forward and
backward uniform hyperbolicity of dispersing billiard collision differentials, following Sinai,
Bunimovich–Sinai–Chernov, Chernov, and Chernov–Markarian.

## Main declarations

- `Dynamics.div_mul_abs_fst_le_abs_billiardDiffMap_fst`,
  `Dynamics.div_mul_planarNorm_le_planarNorm_billiardDiffMap`,
  `Dynamics.div_mul_planarNorm_le_planarNorm_billiardDiffMap_of_le_min`: single-collision first
  coordinate and Euclidean norm expansion on `Dynamics.increasingCone`.
- `Dynamics.mul_sq_planarNorm_le_planarNorm_billiardDiffMap_of_mem_strip`,
  `Dynamics.inv_le_inv_mul_inv_sq_of_quadratic_expansion`,
  `Dynamics.summable_inv_mul_sq_shift`, `Dynamics.summable_inv_of_quadratic_expansion`,
  `Dynamics.tsum_inv_mul_sq_shift_le_two_div`,
  `Dynamics.tsum_inv_le_two_div_of_quadratic_expansion`: quadratic $k^2$ expansion across Sinai
  homogeneity strips $\mathbb{H}_{\pm k}$ and summable reciprocal tail bounds.
- `Dynamics.sq_le_sq_mul_iff_le_mul_sqrt`, `Dynamics.sq_le_sq_mul_iff_le_mul_rpow_half`,
  `Dynamics.le_mul_sqrt_of_sq_le_sq_mul`, `Dynamics.le_mul_rpow_half_of_sq_le_sq_mul`,
  `Dynamics.ucurve_length_le_rpow_two_mul_one_sub_inv_pow`,
  `Dynamics.rpow_two_mul_one_sub_inv_pow_le_pow`,
  `Dynamics.ucurve_length_le_pow_mul_rpow_inv_pow`,
  `Dynamics.ucurve_length_lt_of_init_lt_pow`: square-root $u$-curve expansion bridges, iterated
  dyadic length bounds, and sub-threshold control.
- `Dynamics.inv_le_mul_inv_pow_of_planarNorm_bound`, `Dynamics.billiardDiffIter`,
  `Dynamics.billiardDiffInvIter`, `Dynamics.billiardDiffInvIter_eq_billiardDiffIter_swap`,
  `Dynamics.billiardDiffIter_mem_increasingCone`,
  `Dynamics.pow_mul_abs_fst_le_abs_billiardDiffIter_fst`,
  `Dynamics.inv_sqrt_mul_pow_mul_planarNorm_le_planarNorm_billiardDiffIter`,
  `Dynamics.billiardDiffInvIter_mem_decreasingCone`,
  `Dynamics.pow_mul_abs_fst_le_abs_billiardDiffInvIter_fst`,
  `Dynamics.inv_sqrt_mul_pow_mul_planarNorm_le_planarNorm_billiardDiffInvIter`: reciprocal minimum
  expansion decay and $n$-step forward/backward uniform hyperbolicity on unstable and stable slope
  cones.
- `Dynamics.exists_strip_expansion_witness`, `Dynamics.exists_ucurve_subthreshold_witness`,
  `Dynamics.exists_uniform_hyperbolicity_witness`: active non-vacuity witnesses.
-/

@[expose] public section

namespace Dynamics

/-! ### Expansion of unstable vectors across collisions and homogeneity strips -/

section UnstableVectorExpansion

private lemma sq_mul_le_sq_linear_comb {a b cSharp x y : ℝ} (hb : 0 ≤ b) (hc₀ : 0 ≤ cSharp)
    (hca : cSharp ≤ a) (hxy : 0 ≤ x * y) :
    cSharp ^ 2 * x ^ 2 ≤ (a * x + b * y) ^ 2 := by
  have ha : 0 ≤ a := hc₀.trans hca
  have h1 : cSharp ^ 2 * x ^ 2 ≤ a ^ 2 * x ^ 2 :=
    mul_le_mul_of_nonneg_right (sq_le_sq' (by linarith) hca) (sq_nonneg x)
  have h2 : 0 ≤ 2 * (a * b) * (x * y) := mul_nonneg (by positivity) hxy
  have hexp : (a * x + b * y) ^ 2 = a ^ 2 * x ^ 2 + b ^ 2 * y ^ 2 + 2 * (a * b) * (x * y) := by
    ring
  rw [hexp]
  linarith [sq_nonneg (b * y)]

/-- Single-collision arclength coordinate expansion on $\mathcal{C}_{\mathrm{inc}}$: for
$\tau \ge 0$, $c' > 0$, $\kappa, \kappa', c \in \mathbb{R}$, and
$0 \le C_{\#} \le \tau\kappa + c$, every $v \in \mathcal{C}_{\mathrm{inc}}$ satisfies
$(C_{\#} / c') |v_1| \le |(\mathrm{d}F(v))_1|$. -/
theorem div_mul_abs_fst_le_abs_billiardDiffMap_fst {τ : ℝ} (κ κ' c : ℝ) {c' cSharp : ℝ}
    (hτ : 0 ≤ τ) (hc' : 0 < c') (hC₀ : 0 ≤ cSharp)
    (hC : cSharp ≤ τ * κ + c) {v : ℝ × ℝ} (hv : v ∈ increasingCone) :
    cSharp / c' * |v.1| ≤ |(billiardDiffMap τ κ κ' c c' v).1| := by
  rw [mem_increasingCone_iff] at hv
  rw [billiardDiffMap_fst, abs_div, abs_of_pos hc', div_mul_eq_mul_div,
    div_le_div_iff_of_pos_right hc', ← abs_of_nonneg (mul_nonneg hC₀ (abs_nonneg v.1)),
    ← sq_le_sq, mul_pow, sq_abs]
  exact sq_mul_le_sq_linear_comb hτ hC₀ hC hv

/-- Single-collision Euclidean norm expansion on $\mathcal{C}_{\mathrm{inc}}$: for
$\tau, \kappa, \kappa', c \ge 0$, $c' > 0$, $0 \le C_{\#} \le \tau\kappa + c$, and
$C_{\#} \le \tau\kappa' + c'$, every $v \in \mathcal{C}_{\mathrm{inc}}$ satisfies
$(C_{\#} / c') \|v\|_2 \le \|\mathrm{d}F(v)\|_2$. -/
theorem div_mul_planarNorm_le_planarNorm_billiardDiffMap {τ κ κ' c c' cSharp : ℝ} (hτ : 0 ≤ τ)
    (hκ : 0 ≤ κ) (hκ' : 0 ≤ κ') (hc : 0 ≤ c) (hc' : 0 < c') (hC₀ : 0 ≤ cSharp)
    (hC₁ : cSharp ≤ τ * κ + c) (hC₂ : cSharp ≤ τ * κ' + c') {v : ℝ × ℝ}
    (hv : v ∈ increasingCone) :
    cSharp / c' * planarNorm v ≤ planarNorm (billiardDiffMap τ κ κ' c c' v) := by
  rw [mem_increasingCone_iff] at hv
  have hfst : cSharp ^ 2 * v.1 ^ 2 ≤ ((τ * κ + c) * v.1 + τ * v.2) ^ 2 :=
    sq_mul_le_sq_linear_comb hτ hC₀ hC₁ hv
  have hsnd :
      cSharp ^ 2 * v.2 ^ 2 ≤
        ((τ * κ * κ' + κ * c' + κ' * c) * v.1 + (τ * κ' + c') * v.2) ^ 2 := by
    have hcomm :
        (τ * κ * κ' + κ * c' + κ' * c) * v.1 + (τ * κ' + c') * v.2 =
          (τ * κ' + c') * v.2 + (τ * κ * κ' + κ * c' + κ' * c) * v.1 := by ring
    rw [hcomm]
    exact sq_mul_le_sq_linear_comb (by positivity) hC₀ hC₂ (by linarith)
  have hsum :
      (cSharp / c') ^ 2 * (v.1 ^ 2 + v.2 ^ 2) ≤
        (billiardDiffMap τ κ κ' c c' v).1 ^ 2 + (billiardDiffMap τ κ κ' c c' v).2 ^ 2 := by
    rw [billiardDiffMap_fst, billiardDiffMap_snd, div_pow, div_pow, div_pow, ← add_div,
      div_mul_eq_mul_div, div_le_div_iff_of_pos_right (sq_pos_of_pos hc')]
    linarith
  rw [planarNorm_apply, planarNorm_apply, ← Real.sqrt_sq (div_nonneg hC₀ hc'.le),
    ← Real.sqrt_mul (sq_nonneg (cSharp / c'))]
  exact Real.sqrt_le_sqrt hsum

/-- Single-collision Euclidean norm expansion on $\mathcal{C}_{\mathrm{inc}}$ stated with
$C_{\#} \le \min(\tau\kappa + c, \tau\kappa' + c')$. -/
theorem div_mul_planarNorm_le_planarNorm_billiardDiffMap_of_le_min {τ κ κ' c c' cSharp : ℝ}
    (hτ : 0 ≤ τ) (hκ : 0 ≤ κ) (hκ' : 0 ≤ κ') (hc : 0 ≤ c) (hc' : 0 < c') (hC₀ : 0 ≤ cSharp)
    (hC : cSharp ≤ min (τ * κ + c) (τ * κ' + c')) {v : ℝ × ℝ} (hv : v ∈ increasingCone) :
    cSharp / c' * planarNorm v ≤ planarNorm (billiardDiffMap τ κ κ' c c' v) :=
  div_mul_planarNorm_le_planarNorm_billiardDiffMap hτ hκ hκ' hc hc' hC₀
    (le_min_iff.mp hC).1 (le_min_iff.mp hC).2 hv

/-- Quadratic tangent vector expansion across Sinai's homogeneity strips: when
$\varphi' \in \mathbb{H}_k \cup \mathbb{H}_{-k}$ ($k \ge 1$), $\tau, \kappa, \kappa', c \ge 0$, and
$0 \le C_{\#} \le \min(\tau\kappa + c, \tau\kappa' + \cos\varphi')$, every
$v \in \mathcal{C}_{\mathrm{inc}}$ satisfies
$C_{\#} k^2 \|v\|_2 \le \|D(\tau, \kappa, \kappa', c, \cos\varphi') v\|_2$. -/
theorem mul_sq_planarNorm_le_planarNorm_billiardDiffMap_of_mem_strip {τ κ κ' c cSharp φ' : ℝ}
    {k : ℕ} (hk : 1 ≤ k) (hφ' : φ' ∈ homogeneityStripPos k ∨ φ' ∈ homogeneityStripNeg k)
    (hτ : 0 ≤ τ) (hκ : 0 ≤ κ) (hκ' : 0 ≤ κ') (hc : 0 ≤ c) (hC₀ : 0 ≤ cSharp)
    (hC₁ : cSharp ≤ τ * κ + c) (hC₂ : cSharp ≤ τ * κ' + Real.cos φ') {v : ℝ × ℝ}
    (hv : v ∈ increasingCone) :
    cSharp * (k : ℝ) ^ 2 * planarNorm v ≤
      planarNorm (billiardDiffMap τ κ κ' c (Real.cos φ') v) := by
  have hcos : 0 < Real.cos φ' ∧ Real.cos φ' ≤ ((k : ℝ) ^ 2)⁻¹ := by
    rcases hφ' with hp | hn
    · exact ⟨cos_pos_of_mem_homogeneityStripPos hk hp,
        cos_le_inv_sq_of_mem_homogeneityStripPos hk hp⟩
    · exact ⟨cos_pos_of_mem_homogeneityStripNeg hk hn,
        cos_le_inv_sq_of_mem_homogeneityStripNeg hk hn⟩
  have hk_pos : (0 : ℝ) < (k : ℝ) ^ 2 := by
    have : (0 : ℝ) < k := Nat.cast_pos.mpr hk
    positivity
  have hinv : (k : ℝ) ^ 2 ≤ (Real.cos φ')⁻¹ := (le_inv_comm₀ hk_pos hcos.1).mpr hcos.2
  have hmul : cSharp * (k : ℝ) ^ 2 * planarNorm v ≤ cSharp / Real.cos φ' * planarNorm v := by
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hinv hC₀) (planarNorm_nonneg v)
  exact hmul.trans
    (div_mul_planarNorm_le_planarNorm_billiardDiffMap hτ hκ hκ' hc hcos.1 hC₀ hC₁ hC₂ hv)

/-- Reciprocal bound for any strip expansion factor $\Lambda_k \ge C_{\#} k^2$ ($C_{\#} > 0$,
$k \ge 1$): $\Lambda_k^{-1} \le C_{\#}^{-1} (k^2)^{-1}$. -/
theorem inv_le_inv_mul_inv_sq_of_quadratic_expansion {cSharp Λk : ℝ} {k : ℕ} (hC : 0 < cSharp)
    (hk : 1 ≤ k) (hΛ : cSharp * (k : ℝ) ^ 2 ≤ Λk) :
    Λk⁻¹ ≤ cSharp⁻¹ * ((k : ℝ) ^ 2)⁻¹ := by
  have hk_pos : (0 : ℝ) < (k : ℝ) ^ 2 := by
    have : (0 : ℝ) < k := Nat.cast_pos.mpr hk
    positivity
  rw [← mul_inv]
  exact inv_anti₀ (mul_pos hC hk_pos) hΛ

/-- Summability of the shifted reciprocal quadratic expansion series
$j \mapsto (C_{\#} (k_0 + j)^2)^{-1}$ for $k_0 \ge 2$. -/
theorem summable_inv_mul_sq_shift (cSharp : ℝ) {k₀ : ℕ} (hk₀ : 2 ≤ k₀) :
    Summable (fun j : ℕ ↦ (cSharp * ((k₀ + j : ℕ) : ℝ) ^ 2)⁻¹) := by
  have h := (summable_inv_sq_shift hk₀).mul_left cSharp⁻¹
  simpa only [mul_inv] using h

/-- Summability of reciprocal expansion factors $\Lambda_j^{-1}$ satisfying
$\Lambda_j \ge C_{\#} (k_0 + j)^2$ ($C_{\#} > 0$, $k_0 \ge 2$). -/
theorem summable_inv_of_quadratic_expansion {cSharp : ℝ} {Λ : ℕ → ℝ} {k₀ : ℕ} (hC : 0 < cSharp)
    (hk₀ : 2 ≤ k₀) (hΛ : ∀ j : ℕ, cSharp * ((k₀ + j : ℕ) : ℝ) ^ 2 ≤ Λ j) :
    Summable (fun j : ℕ ↦ (Λ j)⁻¹) := by
  refine Summable.of_nonneg_of_le (fun j ↦ ?_) (fun j ↦ ?_) (summable_inv_mul_sq_shift cSharp hk₀)
  · have hk_pos : (0 : ℝ) < ((k₀ + j : ℕ) : ℝ) ^ 2 := by
      have : 1 ≤ k₀ + j := by omega
      have : (0 : ℝ) < (k₀ + j : ℕ) := Nat.cast_pos.mpr this
      positivity
    exact inv_nonneg.mpr ((mul_pos hC hk_pos).le.trans (hΛ j))
  · rw [mul_inv]
    exact inv_le_inv_mul_inv_sq_of_quadratic_expansion hC (by omega) (hΛ j)

/-- Telescoping infinite tail bound for quadratic strip expansion reciprocals: for $C_{\#} > 0$ and
$k_0 \ge 2$, $\sum_{j=0}^{\infty} (C_{\#} (k_0 + j)^2)^{-1} \le 2 / (C_{\#} k_0)$. -/
theorem tsum_inv_mul_sq_shift_le_two_div {cSharp : ℝ} {k₀ : ℕ} (hC : 0 < cSharp)
    (hk₀ : 2 ≤ k₀) :
    (∑' j : ℕ, (cSharp * ((k₀ + j : ℕ) : ℝ) ^ 2)⁻¹) ≤ 2 / (cSharp * (k₀ : ℝ)) := by
  have hrew :
      (fun j : ℕ ↦ (cSharp * ((k₀ + j : ℕ) : ℝ) ^ 2)⁻¹) =
        fun j : ℕ ↦ cSharp⁻¹ * (((k₀ + j : ℕ) : ℝ) ^ 2)⁻¹ := by
    ext j; exact mul_inv cSharp (((k₀ + j : ℕ) : ℝ) ^ 2)
  rw [hrew, tsum_mul_left]
  calc
    cSharp⁻¹ * (∑' j : ℕ, (((k₀ + j : ℕ) : ℝ) ^ 2)⁻¹) ≤ cSharp⁻¹ * (2 / (k₀ : ℝ)) :=
      mul_le_mul_of_nonneg_left (tsum_inv_sq_shift_le_two_div hk₀) (inv_nonneg.mpr hC.le)
    _ = 2 / (cSharp * (k₀ : ℝ)) := by ring

/-- Reciprocal expansion tail bound for any sequence $\Lambda_j \ge C_{\#} (k_0 + j)^2$
($C_{\#} > 0$, $k_0 \ge 2$): $\sum_{j=0}^{\infty} \Lambda_j^{-1} \le 2 / (C_{\#} k_0)$. -/
theorem tsum_inv_le_two_div_of_quadratic_expansion {cSharp : ℝ} {Λ : ℕ → ℝ} {k₀ : ℕ}
    (hC : 0 < cSharp) (hk₀ : 2 ≤ k₀)
    (hΛ : ∀ j : ℕ, cSharp * ((k₀ + j : ℕ) : ℝ) ^ 2 ≤ Λ j) :
    (∑' j : ℕ, (Λ j)⁻¹) ≤ 2 / (cSharp * (k₀ : ℝ)) := by
  refine ((summable_inv_of_quadratic_expansion hC hk₀ hΛ).tsum_le_tsum (fun j ↦ ?_)
    (summable_inv_mul_sq_shift cSharp hk₀)).trans (tsum_inv_mul_sq_shift_le_two_div hC hk₀)
  rw [mul_inv]
  exact inv_le_inv_mul_inv_sq_of_quadratic_expansion hC (by omega) (hΛ j)

end UnstableVectorExpansion

/-! ### Maximal square-root expansion of $u$-curves and iterated length bounds -/

section MaximalUCurveExpansion

/-- For nonnegative $C_*, W, W' \ge 0$, the quadratic length bound $(W')^2 \le C_*^2 W$ is
equivalent to $W' \le C_* \sqrt{W}$. -/
theorem sq_le_sq_mul_iff_le_mul_sqrt {cStar W W' : ℝ} (hC : 0 ≤ cStar) (hW : 0 ≤ W)
    (hW' : 0 ≤ W') :
    W' ^ 2 ≤ cStar ^ 2 * W ↔ W' ≤ cStar * Real.sqrt W := by
  constructor
  · intro h
    rw [← Real.sqrt_sq hW', ← Real.sqrt_sq hC, ← Real.sqrt_mul (sq_nonneg cStar)]
    exact Real.sqrt_le_sqrt h
  · intro h
    have hsq := mul_self_le_mul_self hW' h
    calc
      W' ^ 2 = W' * W' := sq W'
      _ ≤ (cStar * Real.sqrt W) * (cStar * Real.sqrt W) := hsq
      _ = cStar ^ 2 * (Real.sqrt W * Real.sqrt W) := by ring
      _ = cStar ^ 2 * W := by rw [Real.mul_self_sqrt hW]

/-- For nonnegative $C_*, W, W' \ge 0$, $(W')^2 \le C_*^2 W$ is equivalent to the real power bound
$W' \le C_* W^{1/2}$. -/
theorem sq_le_sq_mul_iff_le_mul_rpow_half {cStar W W' : ℝ} (hC : 0 ≤ cStar) (hW : 0 ≤ W)
    (hW' : 0 ≤ W') :
    W' ^ 2 ≤ cStar ^ 2 * W ↔ W' ≤ cStar * W ^ (1 / 2 : ℝ) := by
  rw [← Real.sqrt_eq_rpow]
  exact sq_le_sq_mul_iff_le_mul_sqrt hC hW hW'

/-- Square-root $u$-curve expansion bound $W' \le C_* \sqrt{W}$ from $(W')^2 \le C_*^2 W$ for
$C_*, W, W' \ge 0$. -/
theorem le_mul_sqrt_of_sq_le_sq_mul {cStar W W' : ℝ} (hC : 0 ≤ cStar) (hW : 0 ≤ W)
    (hW' : 0 ≤ W') (h : W' ^ 2 ≤ cStar ^ 2 * W) :
    W' ≤ cStar * Real.sqrt W :=
  (sq_le_sq_mul_iff_le_mul_sqrt hC hW hW').mp h

/-- Real-power $u$-curve expansion bound $W' \le C_* W^{1/2}$ from $(W')^2 \le C_*^2 W$ for
$C_*, W, W' \ge 0$. -/
theorem le_mul_rpow_half_of_sq_le_sq_mul {cStar W W' : ℝ} (hC : 0 ≤ cStar) (hW : 0 ≤ W)
    (hW' : 0 ≤ W') (h : W' ^ 2 ≤ cStar ^ 2 * W) :
    W' ≤ cStar * W ^ (1 / 2 : ℝ) :=
  (sq_le_sq_mul_iff_le_mul_rpow_half hC hW hW').mp h

private lemma two_mul_one_sub_inv_two_pow_le_cast (n : ℕ) :
    2 * (1 - ((2 : ℝ) ^ n)⁻¹) ≤ (n : ℝ) := by
  rcases n with _ | _ | n
  · norm_num
  · norm_num
  · have hpos : (0 : ℝ) < ((2 : ℝ) ^ (n + 2))⁻¹ := by positivity
    have hge : (2 : ℝ) ≤ ((n + 2 : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left 2 n
    linarith

/-- Iterated dyadic square-root recurrence bound: if $C_* \ge 1$ and $L : \mathbb{N} \to \mathbb{R}$
satisfies $0 \le L_m$ and $L_{m+1} \le C_* L_m^{1/2}$ for all $m \in \mathbb{N}$, then
$L_n \le C_*^{2(1 - 2^{-n})} L_0^{2^{-n}}$ for every $n \in \mathbb{N}$. -/
theorem ucurve_length_le_rpow_two_mul_one_sub_inv_pow {cStar : ℝ} {L : ℕ → ℝ} (hC : 1 ≤ cStar)
    (hL₀ : ∀ m : ℕ, 0 ≤ L m) (hL : ∀ m : ℕ, L (m + 1) ≤ cStar * (L m) ^ (1 / 2 : ℝ)) (n : ℕ) :
    L n ≤ cStar ^ (2 * (1 - ((2 : ℝ) ^ n)⁻¹)) * (L 0) ^ (((2 : ℝ) ^ n)⁻¹) := by
  have hC_pos : 0 < cStar := zero_lt_one.trans_le hC
  induction n with
  | zero =>
    simp [Real.rpow_one]
  | succ n ih =>
    have hstep := (hL n).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (hL₀ n) ih (by norm_num)) hC_pos.le)
    have hc_nn : 0 ≤ cStar ^ (2 * (1 - ((2 : ℝ) ^ n)⁻¹)) := Real.rpow_nonneg hC_pos.le _
    have hl_nn : 0 ≤ (L 0) ^ (((2 : ℝ) ^ n)⁻¹) := Real.rpow_nonneg (hL₀ 0) _
    rw [Real.mul_rpow hc_nn hl_nn, ← Real.rpow_mul hC_pos.le, ← Real.rpow_mul (hL₀ 0)] at hstep
    have hexp_c :
        cStar * cStar ^ (2 * (1 - ((2 : ℝ) ^ n)⁻¹) * (1 / 2 : ℝ)) =
          cStar ^ (2 * (1 - ((2 : ℝ) ^ (n + 1))⁻¹)) := by
      have h1 := (Real.rpow_add hC_pos 1 (2 * (1 - ((2 : ℝ) ^ n)⁻¹) * (1 / 2 : ℝ))).symm
      rw [Real.rpow_one] at h1
      rw [h1]
      congr 1
      rw [pow_succ]
      field_simp
      ring
    have hexp_l : ((2 : ℝ) ^ n)⁻¹ * (1 / 2 : ℝ) = ((2 : ℝ) ^ (n + 1))⁻¹ := by
      rw [pow_succ]
      field_simp
    calc
      L (n + 1) ≤
          cStar * (cStar ^ (2 * (1 - ((2 : ℝ) ^ n)⁻¹) * (1 / 2 : ℝ)) *
            (L 0) ^ (((2 : ℝ) ^ n)⁻¹ * (1 / 2 : ℝ))) := hstep
      _ = (cStar * cStar ^ (2 * (1 - ((2 : ℝ) ^ n)⁻¹) * (1 / 2 : ℝ))) *
            (L 0) ^ (((2 : ℝ) ^ n)⁻¹ * (1 / 2 : ℝ)) := by ring
      _ = cStar ^ (2 * (1 - ((2 : ℝ) ^ (n + 1))⁻¹)) * (L 0) ^ (((2 : ℝ) ^ (n + 1))⁻¹) := by
        rw [hexp_c, hexp_l]

/-- Comparison $C_*^{2(1 - 2^{-n})} L_0^{2^{-n}} \le C_*^n L_0^{2^{-n}}$ for $C_* \ge 1$,
$L_0 \ge 0$, and $n \in \mathbb{N}$. -/
theorem rpow_two_mul_one_sub_inv_pow_le_pow {cStar L₀ : ℝ} (hC : 1 ≤ cStar) (hL₀ : 0 ≤ L₀)
    (n : ℕ) :
    cStar ^ (2 * (1 - ((2 : ℝ) ^ n)⁻¹)) * L₀ ^ (((2 : ℝ) ^ n)⁻¹) ≤
      cStar ^ n * L₀ ^ (((2 : ℝ) ^ n)⁻¹) := by
  have hc_le : cStar ^ (2 * (1 - ((2 : ℝ) ^ n)⁻¹)) ≤ cStar ^ n := by
    rw [← Real.rpow_natCast cStar n]
    exact Real.rpow_le_rpow_of_exponent_le hC (two_mul_one_sub_inv_two_pow_le_cast n)
  exact mul_le_mul_of_nonneg_right hc_le (Real.rpow_nonneg hL₀ _)

/-- Coarse polynomial-dyadic bound $L_n \le C_*^n L_0^{2^{-n}}$ for $C_* \ge 1$ and
$L_{m+1} \le C_* L_m^{1/2}$ ($L_m \ge 0$). -/
theorem ucurve_length_le_pow_mul_rpow_inv_pow {cStar : ℝ} {L : ℕ → ℝ} (hC : 1 ≤ cStar)
    (hL₀ : ∀ m : ℕ, 0 ≤ L m) (hL : ∀ m : ℕ, L (m + 1) ≤ cStar * (L m) ^ (1 / 2 : ℝ)) (n : ℕ) :
    L n ≤ cStar ^ n * (L 0) ^ (((2 : ℝ) ^ n)⁻¹) :=
  (ucurve_length_le_rpow_two_mul_one_sub_inv_pow hC hL₀ hL n).trans
    (rpow_two_mul_one_sub_inv_pow_le_pow hC (hL₀ 0) n)

/-- Uniform sub-threshold $u$-curve control: if $C_* \ge 1$, $\eta \in (0, 1]$, $0 \le L_m$,
$L_{m+1} \le C_* L_m^{1/2}$, and $L_0 < (\eta / C_*^n)^{2^n}$, then $L_l < \eta$ for all
$l \le n$. -/
theorem ucurve_length_lt_of_init_lt_pow {cStar η : ℝ} {L : ℕ → ℝ} (hC : 1 ≤ cStar) (hη₀ : 0 < η)
    (hη₁ : η ≤ 1) (hL₀ : ∀ m : ℕ, 0 ≤ L m)
    (hL : ∀ m : ℕ, L (m + 1) ≤ cStar * (L m) ^ (1 / 2 : ℝ)) {n : ℕ}
    (hinit : L 0 < (η / cStar ^ n) ^ (2 ^ n)) {l : ℕ} (hl : l ≤ n) :
    L l < η := by
  have hbound := ucurve_length_le_pow_mul_rpow_inv_pow hC hL₀ hL l
  have hC_pos : 0 < cStar := zero_lt_one.trans_le hC
  have hCn_ge_one : 1 ≤ cStar ^ n := one_le_pow₀ hC
  have hCn_pos : 0 < cStar ^ n := pow_pos hC_pos n
  rcases eq_or_lt_of_le (hL₀ 0) with hzero | hpos
  · rw [← hzero, Real.zero_rpow (by positivity), mul_zero] at hbound
    exact hbound.trans_lt hη₀
  · have hquot_pos : 0 < η / cStar ^ n := div_pos hη₀ hCn_pos
    have hquot_le_one : η / cStar ^ n ≤ 1 := (div_le_one hCn_pos).mpr (hη₁.trans hCn_ge_one)
    have hL0_le_one : L 0 ≤ 1 :=
      hinit.le.trans (pow_le_one₀ hquot_pos.le hquot_le_one)
    have hexp_ge : ((2 : ℝ) ^ n)⁻¹ ≤ ((2 : ℝ) ^ l)⁻¹ :=
      inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) hl)
    have hrpow_mono : (L 0) ^ (((2 : ℝ) ^ l)⁻¹) ≤ (L 0) ^ (((2 : ℝ) ^ n)⁻¹) :=
      Real.rpow_le_rpow_of_exponent_ge hpos hL0_le_one hexp_ge
    have hrpow_lt : (L 0) ^ (((2 : ℝ) ^ n)⁻¹) < η / cStar ^ n := by
      have hlt := Real.rpow_lt_rpow hpos.le hinit (by positivity : (0 : ℝ) < ((2 : ℝ) ^ n)⁻¹)
      have hrhs : ((η / cStar ^ n) ^ (2 ^ n)) ^ (((2 : ℝ) ^ n)⁻¹) = η / cStar ^ n := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hquot_pos.le, Nat.cast_pow, Nat.cast_ofNat,
          mul_inv_cancel₀ (by positivity), Real.rpow_one]
      rwa [hrhs] at hlt
    have hpow_le : cStar ^ l ≤ cStar ^ n := pow_le_pow_right₀ hC hl
    calc
      L l ≤ cStar ^ l * (L 0) ^ (((2 : ℝ) ^ l)⁻¹) := hbound
      _ ≤ cStar ^ n * (L 0) ^ (((2 : ℝ) ^ n)⁻¹) :=
        mul_le_mul hpow_le hrpow_mono (Real.rpow_nonneg hpos.le _) hCn_pos.le
      _ < cStar ^ n * (η / cStar ^ n) := mul_lt_mul_of_pos_left hrpow_lt hCn_pos
      _ = η := mul_div_cancel₀ η hCn_pos.ne'

end MaximalUCurveExpansion

/-! ### Iterated collision differentials and uniform hyperbolicity -/

section UniformHyperbolicity

/-- Exponential decay of reciprocal minimum expansion factors: if
$c^{-1} \Lambda_*^n \|v\|_2 \le \|D_n v\|_2$ on $C$ ($c > 0$, $\Lambda_* > 0$), then for every
$v \in C \setminus \{0\}$ and $\Lambda_n \ge \|D_n v\|_2 / \|v\|_2$,
$\Lambda_n^{-1} \le c (\Lambda_*^n)^{-1}$ (in particular for $\Lambda_* > 1$). -/
theorem inv_le_mul_inv_pow_of_planarNorm_bound {C : Set (ℝ × ℝ)} {D : ℕ → ℝ × ℝ → ℝ × ℝ}
    {c ΛStar : ℝ} (hc : 0 < c) (hΛ : 0 < ΛStar) {n : ℕ}
    (hD : ∀ u ∈ C, c⁻¹ * ΛStar ^ n * planarNorm u ≤ planarNorm (D n u)) {v : ℝ × ℝ} (hv : v ∈ C)
    (hv₀ : v ≠ 0) {Λn : ℝ} (hΛn : planarNorm (D n v) / planarNorm v ≤ Λn) :
    Λn⁻¹ ≤ c * (ΛStar ^ n)⁻¹ := by
  have hnorm_pos : 0 < planarNorm v := planarNorm_pos_of_ne_zero hv₀
  have hquot : c⁻¹ * ΛStar ^ n ≤ Λn :=
    ((le_div_iff₀ hnorm_pos).mpr (hD v hv)).trans hΛn
  have hpos : 0 < c⁻¹ * ΛStar ^ n := mul_pos (inv_pos.mpr hc) (pow_pos hΛ n)
  calc
    Λn⁻¹ ≤ (c⁻¹ * ΛStar ^ n)⁻¹ := inv_anti₀ hpos hquot
    _ = c * (ΛStar ^ n)⁻¹ := by rw [mul_inv, inv_inv]

/-- Forward $n$-step dispersing billiard collision differential composition
$D^{(n)} = D_{n-1} \circ \dots \circ D_0$ along collision parameter sequences
$(\tau_k, \kappa_k, \kappa_k', c_k, c_k')_{k \in \mathbb{N}}$. -/
noncomputable def billiardDiffIter (τ κ κ' c c' : ℕ → ℝ) (n : ℕ) (v : ℝ × ℝ) : ℝ × ℝ :=
  Nat.recOn n v fun m ih ↦ billiardDiffMap (τ m) (κ m) (κ' m) (c m) (c' m) ih

/-- Definitional expansion of `Dynamics.billiardDiffIter`. -/
lemma billiardDiffIter_def (τ κ κ' c c' : ℕ → ℝ) (n : ℕ) (v : ℝ × ℝ) :
    billiardDiffIter τ κ κ' c c' n v =
      Nat.recOn n v fun m ih ↦ billiardDiffMap (τ m) (κ m) (κ' m) (c m) (c' m) ih := rfl

/-- Zero-step evaluation of `Dynamics.billiardDiffIter` is the identity. -/
@[simp, grind =]
lemma billiardDiffIter_zero (τ κ κ' c c' : ℕ → ℝ) (v : ℝ × ℝ) :
    billiardDiffIter τ κ κ' c c' 0 v = v := rfl

/-- Successor-step recurrence for `Dynamics.billiardDiffIter`. -/
@[simp, grind =]
lemma billiardDiffIter_succ (τ κ κ' c c' : ℕ → ℝ) (n : ℕ) (v : ℝ × ℝ) :
    billiardDiffIter τ κ κ' c c' (n + 1) v =
      billiardDiffMap (τ n) (κ n) (κ' n) (c n) (c' n) (billiardDiffIter τ κ κ' c c' n v) := rfl

/-- `Dynamics.billiardDiffIter` fixes the zero tangent vector at every step $n$. -/
@[simp, grind =]
lemma billiardDiffIter_apply_zero (τ κ κ' c c' : ℕ → ℝ) (n : ℕ) :
    billiardDiffIter τ κ κ' c c' n 0 = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [ih]

/-- Inverse $n$-step dispersing billiard collision differential composition
$(D^{-1})^{(n)} = D_{n-1}^{-1} \circ \dots \circ D_0^{-1}$ along collision parameter sequences
$(\tau_k, \kappa_k, \kappa_k', c_k, c_k')_{k \in \mathbb{N}}$. -/
noncomputable def billiardDiffInvIter (τ κ κ' c c' : ℕ → ℝ) (n : ℕ) (w : ℝ × ℝ) : ℝ × ℝ :=
  Nat.recOn n w fun m ih ↦ billiardDiffInvMap (τ m) (κ m) (κ' m) (c m) (c' m) ih

/-- Definitional expansion of `Dynamics.billiardDiffInvIter`. -/
lemma billiardDiffInvIter_def (τ κ κ' c c' : ℕ → ℝ) (n : ℕ) (w : ℝ × ℝ) :
    billiardDiffInvIter τ κ κ' c c' n w =
      Nat.recOn n w fun m ih ↦ billiardDiffInvMap (τ m) (κ m) (κ' m) (c m) (c' m) ih := rfl

/-- Zero-step evaluation of `Dynamics.billiardDiffInvIter` is the identity. -/
@[simp, grind =]
lemma billiardDiffInvIter_zero (τ κ κ' c c' : ℕ → ℝ) (w : ℝ × ℝ) :
    billiardDiffInvIter τ κ κ' c c' 0 w = w := rfl

/-- Successor-step recurrence for `Dynamics.billiardDiffInvIter`. -/
@[simp, grind =]
lemma billiardDiffInvIter_succ (τ κ κ' c c' : ℕ → ℝ) (n : ℕ) (w : ℝ × ℝ) :
    billiardDiffInvIter τ κ κ' c c' (n + 1) w =
      billiardDiffInvMap (τ n) (κ n) (κ' n) (c n) (c' n) (billiardDiffInvIter τ κ κ' c c' n w) :=
  rfl

/-- `Dynamics.billiardDiffInvIter` fixes the zero tangent vector at every step $n$. -/
@[simp, grind =]
lemma billiardDiffInvIter_apply_zero (τ κ κ' c c' : ℕ → ℝ) (n : ℕ) :
    billiardDiffInvIter τ κ κ' c c' n 0 = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [ih]

/-- Time-reversal conjugation relating the $n$-step inverse differential
`Dynamics.billiardDiffInvIter` to `Dynamics.billiardDiffIter` with $(\kappa_k, c_k)$ and
$(\kappa_k', c_k')$ swapped. -/
theorem billiardDiffInvIter_eq_billiardDiffIter_swap (τ κ κ' c c' : ℕ → ℝ) (n : ℕ)
    (w : ℝ × ℝ) :
    billiardDiffInvIter τ κ κ' c c' n w =
      ((billiardDiffIter τ κ' κ c' c n (w.1, -w.2)).1,
        -(billiardDiffIter τ κ' κ c' c n (w.1, -w.2)).2) := by
  induction n with
  | zero => ext <;> simp
  | succ n ih =>
    rw [billiardDiffInvIter_succ, ih, billiardDiffInvMap_eq_billiardDiffMap_swap,
      billiardDiffIter_succ]
    dsimp only
    rw [neg_neg, Prod.mk.eta]

private lemma abs_fst_le_planarNorm (u : ℝ × ℝ) : |u.1| ≤ planarNorm u := by
  rw [planarNorm_apply, ← Real.sqrt_sq_eq_abs u.1]
  exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg u.2))

/-- Forward $n$-step invariance of `Dynamics.increasingCone` under `Dynamics.billiardDiffIter` for
$\tau_k, \kappa_k, \kappa_k', c_k \ge 0$ and $c_k' > 0$. -/
theorem billiardDiffIter_mem_increasingCone {τ κ κ' c c' : ℕ → ℝ} (hτ : ∀ k, 0 ≤ τ k)
    (hκ : ∀ k, 0 ≤ κ k) (hκ' : ∀ k, 0 ≤ κ' k) (hc : ∀ k, 0 ≤ c k) (hc' : ∀ k, 0 < c' k) (n : ℕ)
    {v : ℝ × ℝ} (hv : v ∈ increasingCone) :
    billiardDiffIter τ κ κ' c c' n v ∈ increasingCone := by
  induction n with
  | zero => exact hv
  | succ n ih =>
    rw [billiardDiffIter_succ]
    exact billiardDiffMap_mem_increasingCone (hτ n) (hκ n) (hκ' n) (hc n) (hc' n) ih

/-- Exponential first-coordinate growth along $n$ forward collisions: if
$\tau_k, \kappa_k, \kappa_k', c_k \ge 0$, $c_k' > 0$, $\Lambda_* \ge 0$, and
$\Lambda_* c_k' \le \tau_k \kappa_k + c_k$, then $\Lambda_*^n |v_1| \le |(D^{(n)} v)_1|$ for all
$v \in \mathcal{C}_{\mathrm{inc}}$. -/
theorem pow_mul_abs_fst_le_abs_billiardDiffIter_fst {τ κ κ' c c' : ℕ → ℝ} {ΛStar : ℝ}
    (hτ : ∀ k, 0 ≤ τ k) (hκ : ∀ k, 0 ≤ κ k) (hκ' : ∀ k, 0 ≤ κ' k) (hc : ∀ k, 0 ≤ c k)
    (hc' : ∀ k, 0 < c' k) (hΛ : 0 ≤ ΛStar) (hΛc : ∀ k, ΛStar * c' k ≤ τ k * κ k + c k) (n : ℕ)
    {v : ℝ × ℝ} (hv : v ∈ increasingCone) :
    ΛStar ^ n * |v.1| ≤ |(billiardDiffIter τ κ κ' c c' n v).1| := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [billiardDiffIter_succ]
    have hmem := billiardDiffIter_mem_increasingCone hτ hκ hκ' hc hc' n hv
    have hstep := div_mul_abs_fst_le_abs_billiardDiffMap_fst (κ n) (κ' n) (c n) (hτ n) (hc' n)
      (mul_nonneg hΛ (hc' n).le) (hΛc n) hmem
    rw [mul_div_cancel_right₀ ΛStar (hc' n).ne'] at hstep
    calc
      ΛStar ^ (n + 1) * |v.1| = ΛStar * (ΛStar ^ n * |v.1|) := by ring
      _ ≤ ΛStar * |(billiardDiffIter τ κ κ' c c' n v).1| := mul_le_mul_of_nonneg_left ih hΛ
      _ ≤ |(billiardDiffMap (τ n) (κ n) (κ' n) (c n) (c' n)
            (billiardDiffIter τ κ κ' c c' n v)).1| := hstep

/-- Uniform forward hyperbolicity on $\mathcal{C}^u(b_{\min}, b_{\max})$ ($b_{\min} \ge 0$): under
$\Lambda_* c_k' \le \tau_k \kappa_k + c_k$ ($\Lambda_* \ge 0$, $c_k' > 0$), every
$v \in \mathcal{C}^u(b_{\min}, b_{\max})$ satisfies
$(1 + b_{\max}^2)^{-1/2} \Lambda_*^n \|v\|_2 \le \|D^{(n)} v\|_2$. -/
theorem inv_sqrt_mul_pow_mul_planarNorm_le_planarNorm_billiardDiffIter {τ κ κ' c c' : ℕ → ℝ}
    {ΛStar bMin bMax : ℝ} (hτ : ∀ k, 0 ≤ τ k) (hκ : ∀ k, 0 ≤ κ k) (hκ' : ∀ k, 0 ≤ κ' k)
    (hc : ∀ k, 0 ≤ c k) (hc' : ∀ k, 0 < c' k) (hΛ : 0 ≤ ΛStar)
    (hΛc : ∀ k, ΛStar * c' k ≤ τ k * κ k + c k) (hbMin : 0 ≤ bMin) (n : ℕ) {v : ℝ × ℝ}
    (hv : v ∈ unstableSlopeCone bMin bMax) :
    (Real.sqrt (1 + bMax ^ 2))⁻¹ * ΛStar ^ n * planarNorm v ≤
      planarNorm (billiardDiffIter τ κ κ' c c' n v) := by
  have hv_inc : v ∈ increasingCone := unstableSlopeCone_subset_increasingCone hbMin hv
  have hv_norm := planarNorm_le_sqrt_mul_abs_fst_of_mem_unstableSlopeCone hbMin hv
  have hsqrt_pos : 0 < Real.sqrt (1 + bMax ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hnorm_div : (Real.sqrt (1 + bMax ^ 2))⁻¹ * planarNorm v ≤ |v.1| := by
    calc
      (Real.sqrt (1 + bMax ^ 2))⁻¹ * planarNorm v ≤
          (Real.sqrt (1 + bMax ^ 2))⁻¹ * (Real.sqrt (1 + bMax ^ 2) * |v.1|) :=
        mul_le_mul_of_nonneg_left hv_norm (inv_nonneg.mpr hsqrt_pos.le)
      _ = |v.1| := inv_mul_cancel_left₀ hsqrt_pos.ne' |v.1|
  calc
    (Real.sqrt (1 + bMax ^ 2))⁻¹ * ΛStar ^ n * planarNorm v =
        ΛStar ^ n * ((Real.sqrt (1 + bMax ^ 2))⁻¹ * planarNorm v) := by ring
    _ ≤ ΛStar ^ n * |v.1| := mul_le_mul_of_nonneg_left hnorm_div (pow_nonneg hΛ n)
    _ ≤ |(billiardDiffIter τ κ κ' c c' n v).1| :=
      pow_mul_abs_fst_le_abs_billiardDiffIter_fst hτ hκ hκ' hc hc' hΛ hΛc n hv_inc
    _ ≤ planarNorm (billiardDiffIter τ κ κ' c c' n v) :=
      abs_fst_le_planarNorm (billiardDiffIter τ κ κ' c c' n v)

/-- Backward $n$-step invariance of `Dynamics.decreasingCone` under `Dynamics.billiardDiffInvIter`
for $\tau_k, \kappa_k, \kappa_k', c_k' \ge 0$ and $c_k > 0$. -/
theorem billiardDiffInvIter_mem_decreasingCone {τ κ κ' c c' : ℕ → ℝ} (hτ : ∀ k, 0 ≤ τ k)
    (hκ : ∀ k, 0 ≤ κ k) (hκ' : ∀ k, 0 ≤ κ' k) (hc : ∀ k, 0 < c k) (hc' : ∀ k, 0 ≤ c' k) (n : ℕ)
    {w : ℝ × ℝ} (hw : w ∈ decreasingCone) :
    billiardDiffInvIter τ κ κ' c c' n w ∈ decreasingCone := by
  rw [billiardDiffInvIter_eq_billiardDiffIter_swap, prod_neg_snd_mem_decreasingCone_iff]
  exact billiardDiffIter_mem_increasingCone hτ hκ' hκ hc' hc n
    (prod_neg_snd_mem_increasingCone_iff.mpr hw)

/-- Exponential first-coordinate growth along $n$ inverse collisions: if
$\tau_k, \kappa_k, \kappa_k', c_k' \ge 0$, $c_k > 0$, $\Lambda_* \ge 0$, and
$\Lambda_* c_k \le \tau_k \kappa_k' + c_k'$, then $\Lambda_*^n |w_1| \le |((D^{-1})^{(n)} w)_1|$
for all $w \in \mathcal{C}_{\mathrm{dec}}$. -/
theorem pow_mul_abs_fst_le_abs_billiardDiffInvIter_fst {τ κ κ' c c' : ℕ → ℝ} {ΛStar : ℝ}
    (hτ : ∀ k, 0 ≤ τ k) (hκ : ∀ k, 0 ≤ κ k) (hκ' : ∀ k, 0 ≤ κ' k) (hc : ∀ k, 0 < c k)
    (hc' : ∀ k, 0 ≤ c' k) (hΛ : 0 ≤ ΛStar) (hΛc : ∀ k, ΛStar * c k ≤ τ k * κ' k + c' k) (n : ℕ)
    {w : ℝ × ℝ} (hw : w ∈ decreasingCone) :
    ΛStar ^ n * |w.1| ≤ |(billiardDiffInvIter τ κ κ' c c' n w).1| := by
  rw [billiardDiffInvIter_eq_billiardDiffIter_swap]
  exact pow_mul_abs_fst_le_abs_billiardDiffIter_fst hτ hκ' hκ hc' hc hΛ hΛc n
    (prod_neg_snd_mem_increasingCone_iff.mpr hw)

/-- Uniform backward hyperbolicity on $\mathcal{C}^s(b_{\min}, b_{\max})$ ($b_{\min} \ge 0$): under
$\Lambda_* c_k \le \tau_k \kappa_k' + c_k'$ ($\Lambda_* \ge 0$, $c_k > 0$), every
$w \in \mathcal{C}^s(b_{\min}, b_{\max})$ satisfies
$(1 + b_{\max}^2)^{-1/2} \Lambda_*^n \|w\|_2 \le \|(D^{-1})^{(n)} w\|_2$. -/
theorem inv_sqrt_mul_pow_mul_planarNorm_le_planarNorm_billiardDiffInvIter {τ κ κ' c c' : ℕ → ℝ}
    {ΛStar bMin bMax : ℝ} (hτ : ∀ k, 0 ≤ τ k) (hκ : ∀ k, 0 ≤ κ k) (hκ' : ∀ k, 0 ≤ κ' k)
    (hc : ∀ k, 0 < c k) (hc' : ∀ k, 0 ≤ c' k) (hΛ : 0 ≤ ΛStar)
    (hΛc : ∀ k, ΛStar * c k ≤ τ k * κ' k + c' k) (hbMin : 0 ≤ bMin) (n : ℕ) {w : ℝ × ℝ}
    (hw : w ∈ stableSlopeCone bMin bMax) :
    (Real.sqrt (1 + bMax ^ 2))⁻¹ * ΛStar ^ n * planarNorm w ≤
      planarNorm (billiardDiffInvIter τ κ κ' c c' n w) := by
  have hw_norm : planarNorm w = planarNorm (w.1, -w.2) := by simp
  have hout_norm :
      planarNorm (billiardDiffInvIter τ κ κ' c c' n w) =
        planarNorm (billiardDiffIter τ κ' κ c' c n (w.1, -w.2)) := by
    rw [billiardDiffInvIter_eq_billiardDiffIter_swap]
    simp
  rw [hw_norm, hout_norm]
  exact inv_sqrt_mul_pow_mul_planarNorm_le_planarNorm_billiardDiffIter hτ hκ' hκ hc' hc hΛ hΛc
    hbMin n (prod_neg_snd_mem_unstableSlopeCone_iff.mpr hw)

/-- Active non-vacuity witness for quadratic homogeneity-strip expansion on $\mathbb{H}_2$. -/
theorem exists_strip_expansion_witness :
    ∃ (φ' : ℝ) (v : ℝ × ℝ), φ' ∈ homogeneityStripPos 2 ∧ v ∈ increasingCone ∧ v ≠ 0 ∧
      4 * planarNorm v ≤ planarNorm (billiardDiffMap 1 1 1 1 (Real.cos φ') v) := by
  refine ⟨Real.pi / 2 - (((2 : ℝ) + 1) ^ 2)⁻¹, (1, 1), ?_, by norm_num, by simp, ?_⟩
  · rw [mem_homogeneityStripPos_iff]
    constructor <;> norm_num
  · have hmem : Real.pi / 2 - (((2 : ℝ) + 1) ^ 2)⁻¹ ∈ homogeneityStripPos 2 := by
      rw [mem_homogeneityStripPos_iff]
      constructor <;> norm_num
    have hcos_nn : 0 ≤ Real.cos (Real.pi / 2 - (((2 : ℝ) + 1) ^ 2)⁻¹) :=
      (cos_pos_of_mem_homogeneityStripPos (by decide) hmem).le
    have h := mul_sq_planarNorm_le_planarNorm_billiardDiffMap_of_mem_strip (τ := 1) (κ := 1)
      (κ' := 1) (c := 1) (cSharp := 1) (k := 2) (by decide) (Or.inl hmem)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by linarith) (v := (1, 1)) (by norm_num)
    exact le_trans (by norm_num) h

/-- Active non-vacuity witness for sub-threshold iterated $u$-curve control with nonzero initial
length. -/
theorem exists_ucurve_subthreshold_witness :
    ∃ L : ℕ → ℝ, 0 < L 0 ∧ (∀ m : ℕ, 0 ≤ L m) ∧
      (∀ m : ℕ, L (m + 1) ≤ 2 * (L m) ^ (1 / 2 : ℝ)) ∧ ∀ l ≤ 2, L l < 1 := by
  let L : ℕ → ℝ := fun m ↦ Nat.recOn m (1 / 512 : ℝ) fun _ prev ↦ 2 * prev ^ (1 / 2 : ℝ)
  have hL0_pos : 0 < L 0 := by dsimp [L]; norm_num
  have hL_nn : ∀ m : ℕ, 0 ≤ L m := by
    intro m
    induction m with
    | zero => exact hL0_pos.le
    | succ m ih =>
      dsimp [L]
      exact mul_nonneg (by norm_num) (Real.rpow_nonneg ih _)
  have hL_step : ∀ m : ℕ, L (m + 1) ≤ 2 * (L m) ^ (1 / 2 : ℝ) := fun _ ↦ le_rfl
  refine ⟨L, hL0_pos, hL_nn, hL_step, fun l hl ↦ ?_⟩
  exact ucurve_length_lt_of_init_lt_pow (cStar := 2) (η := 1) (n := 2) (by norm_num) (by norm_num)
    (by norm_num) hL_nn hL_step (by dsimp [L]; norm_num) hl

/-- Active non-vacuity witness for forward and backward uniform hyperbolicity with exponential
rate $\Lambda_* = 2 > 1$ on $\mathcal{C}^u(1, 2)$ and $\mathcal{C}^s(1, 2)$. -/
theorem exists_uniform_hyperbolicity_witness :
    ∃ (v w : ℝ × ℝ), v ∈ unstableSlopeCone 1 2 ∧ w ∈ stableSlopeCone 1 2 ∧
      ∀ n : ℕ,
        (Real.sqrt 5)⁻¹ * (2 : ℝ) ^ n * planarNorm v ≤
          planarNorm (billiardDiffIter (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1)
            (fun _ ↦ 1) n v) ∧
        (Real.sqrt 5)⁻¹ * (2 : ℝ) ^ n * planarNorm w ≤
          planarNorm (billiardDiffInvIter (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1)
            (fun _ ↦ 1) n w) := by
  refine ⟨(1, 1), (1, -1), ?_, ?_, fun n ↦ ⟨?_, ?_⟩⟩
  · rw [mem_unstableSlopeCone_iff]; norm_num
  · rw [mem_stableSlopeCone_iff]; norm_num
  · have hv : ((1 : ℝ), (1 : ℝ)) ∈ unstableSlopeCone 1 2 := by
      rw [mem_unstableSlopeCone_iff]; norm_num
    have h := inv_sqrt_mul_pow_mul_planarNorm_le_planarNorm_billiardDiffIter
      (τ := fun _ ↦ 1) (κ := fun _ ↦ 1) (κ' := fun _ ↦ 1) (c := fun _ ↦ 1) (c' := fun _ ↦ 1)
      (ΛStar := 2) (bMin := 1) (bMax := 2)
      (fun _ ↦ by norm_num) (fun _ ↦ by norm_num) (fun _ ↦ by norm_num) (fun _ ↦ by norm_num)
      (fun _ ↦ by norm_num) (by norm_num) (fun _ ↦ by norm_num) (by norm_num) n hv
    simpa only [show (1 : ℝ) + 2 ^ 2 = 5 by norm_num] using h
  · have hw : ((1 : ℝ), (-1 : ℝ)) ∈ stableSlopeCone 1 2 := by
      rw [mem_stableSlopeCone_iff]; norm_num
    have h := inv_sqrt_mul_pow_mul_planarNorm_le_planarNorm_billiardDiffInvIter
      (τ := fun _ ↦ 1) (κ := fun _ ↦ 1) (κ' := fun _ ↦ 1) (c := fun _ ↦ 1) (c' := fun _ ↦ 1)
      (ΛStar := 2) (bMin := 1) (bMax := 2)
      (fun _ ↦ by norm_num) (fun _ ↦ by norm_num) (fun _ ↦ by norm_num) (fun _ ↦ by norm_num)
      (fun _ ↦ by norm_num) (by norm_num) (fun _ ↦ by norm_num) (by norm_num) n hw
    simpa only [show (1 : ℝ) + 2 ^ 2 = 5 by norm_num] using h

end UniformHyperbolicity

end Dynamics
