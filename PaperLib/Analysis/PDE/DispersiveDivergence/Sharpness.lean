module

public import PaperLib.Analysis.PDE.DispersiveDivergence.Basic

import PaperLib.Analysis.PDE.DispersiveDivergence.SobolevSingularity
import PaperLib.Analysis.PDE.DispersiveDivergence.SubspaceBound

/-!
# Endpoint Base Cases, Threshold Ordering, and Sharpness for Dispersive Divergence Exponents

Unconditional base cases, threshold-ordering inequalities, and hypothesis-sharpness refutations
(proved under standard Lean axioms) for the free Schrödinger symbol $\psi_{\mathrm{S}}(r) = r^2$ and
half-wave symbol $\psi_{\mathrm{W}}(r) = r$ on the physical-space Bessel-potential Sobolev space
`H^{s}(EuclideanSpace ℝ (Fin n))`.

## Main declarations

* `PaperLib.DispersiveDivergence.schrodinger_divergenceDim_le_bourgainEndpoint`: Bourgain-endpoint
  base case $\mathfrak{d}^{\mathrm{phys}}_{r \mapsto r^2, n}(\frac{n}{2(n + 1)}) \le
  \alpha_{\mathrm{C}}(n, \frac{n}{2(n + 1)})$ for all $n \ge 1$.
* `PaperLib.DispersiveDivergence.not_schrodinger_alpha1_below_thresh1`,
  `PaperLib.DispersiveDivergence.not_schrodinger_alpha2_below_lower`,
  `PaperLib.DispersiveDivergence.not_schrodinger_alpha3_below_lower`: sharpness counterexamples
  refuting the three intermediate-space Schrödinger lower-bound formulas below their threshold
  hypotheses.
* `PaperLib.DispersiveDivergence.schrodingerFractalThresh1_le_quarter`,
  `PaperLib.DispersiveDivergence.schrodingerFractalThresh2_le_quarter`,
  `PaperLib.DispersiveDivergence.schrodingerFractalThresh1_le_thresh2_of_le_three_mul`:
  threshold-ordering inequalities for $\mathfrak{s}^{(1)}_{n, m}$ and $\mathfrak{s}^{(2)}_{n, m}$.
* `PaperLib.DispersiveDivergence.wave_divergenceDim_le_finrank_half`: half-wave endpoint base case
  at $s = 1 / 2$ (specializing to $4 - 4 \cdot \frac{1}{2} = 2$ at $n = 2$ and
  $5 - 4 \cdot \frac{1}{2} = 3$ at $n = 3$).
* `PaperLib.DispersiveDivergence.not_hamKoLee_three_first_slope_above_one`,
  `PaperLib.DispersiveDivergence.not_hamKoLee_first_slope_above_quarter`,
  `PaperLib.DispersiveDivergence.not_hamKoLee_middle_slope_above_quarter_shift`, and
  `PaperLib.DispersiveDivergence.wave_divergenceDim_two_gt_zero_subhalf`: sharpness of the first
  cone thresholds $s \le 1$ ($n = 3$) and $s \le n / 4$ ($n \ge 4$), sharpness of the middle cone
  threshold $s \le (n + 1) / 4$, and sub-half hyperplane non-vanishing for $n \ge 2$.

## References

* B. E. J. Dahlberg and C. E. Kenig, *A note on the almost everywhere behavior of solutions to
  the Schrödinger equation*, Lecture Notes in Math. **908**, Springer, 1982, pp. 205–209,
  DOI `10.1007/bfb0093289`.
* K. M. Rogers, *Strichartz estimates via the Schrödinger maximal operator*, Math. Ann. **343**
  (2009), no. 3, 603–622, DOI `10.1007/s00208-008-0283-7`.
* J. A. Barceló, J. Bennett, A. Carbery, and K. M. Rogers, *On the dimension of divergence sets
  of dispersive equations*, Math. Ann. **349** (2011), no. 3, 599–622,
  DOI `10.1007/s00208-010-0529-z`.
* J. Bourgain, *A note on the Schrödinger maximal function*, J. Anal. Math. **130** (2016), no. 1,
  393–396, DOI `10.1007/s11854-016-0042-8`.
* S. Ham, H. Ko, and S. Lee, *Dimension of divergence set of the wave equation*, Nonlinear Anal.
  **215** (2022), 112631, DOI `10.1016/j.na.2021.112631`.
* D. Eceizabarrena and F. Ponce-Vanegas, *Pointwise convergence over fractals for dispersive
  equations with homogeneous symbol*, J. Math. Anal. Appl. **515** (2022), no. 1, 126385,
  DOI `10.1016/j.jmaa.2022.126385`.
* D. Eceizabarrena and F. Ponce-Vanegas, *Counterexamples for the fractal Schrödinger convergence
  problem with an intermediate space trick*, Commun. Pure Appl. Anal. **21** (2022), no. 11,
  3777–3812, DOI `10.3934/cpaa.2022122`.
* F. Linares and G. Ponce, *Introduction to Nonlinear Dispersive Equations*, Springer, 2014,
  DOI `10.1007/978-1-4939-2181-2`.
* P. Mattila, *Fourier Analysis and Hausdorff Dimension*, Cambridge University Press, 2015,
  DOI `10.1017/cbo9781316227619`.
-/

public section

noncomputable section

open scoped ENNReal BesselPotentialSpace

namespace PaperLib.DispersiveDivergence

/-! ### Section 1: Threshold Ordering for Higher-Dimensional Schrödinger Exponents -/

/-- Whenever $2m \le n$, the first Schrödinger threshold satisfies
$\mathfrak{s}^{(1)}_{n, m} \le n / 4$. -/
theorem schrodingerFractalThresh1_le_quarter {n m : ℕ} (h2m : 2 * m ≤ n) :
    schrodingerFractalThresh1 n m ≤ (n : ℝ) / 4 := by
  rcases eq_or_ne n 0 with rfl | hn0
  · have hm0 : m = 0 := by omega
    subst hm0
    rw [schrodingerFractalThresh1_apply]; norm_num
  · have hm_r : 2 * (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast h2m
    have hnm1 : (1 : ℝ) ≤ (n : ℝ) - (m : ℝ) := by
      have : m + 1 ≤ n := by omega
      have hr : (m : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast this
      linarith
    rw [schrodingerFractalThresh1_apply, div_le_div_iff₀ (by linarith) (by positivity)]
    have _hid : (n : ℝ) * (2 * ((n : ℝ) - (m : ℝ) + 1)) -
          ((m : ℝ) + 1) * ((n : ℝ) - (m : ℝ)) * 4 =
        2 * ((n : ℝ) - 2 * (m : ℝ)) * ((n : ℝ) - (m : ℝ) - 1) := by ring
    linarith [mul_nonneg (show 0 ≤ 2 * ((n : ℝ) - 2 * (m : ℝ)) by linarith)
      (show 0 ≤ (n : ℝ) - (m : ℝ) - 1 by linarith)]

/-- Whenever $2m + 2 \le n$ and $m + 4 \le n$, the second Schrödinger threshold satisfies
$\mathfrak{s}^{(2)}_{n, m} \le n / 4$. -/
theorem schrodingerFractalThresh2_le_quarter {n m : ℕ} (h2m : 2 * m + 2 ≤ n) (hmn : m + 4 ≤ n) :
    schrodingerFractalThresh2 n m ≤ (n : ℝ) / 4 := by
  have h2m_r : 2 * (m : ℝ) + 2 ≤ (n : ℝ) := by exact_mod_cast h2m
  have hmn_r : (m : ℝ) + 4 ≤ (n : ℝ) := by exact_mod_cast hmn
  rw [schrodingerFractalThresh2_apply, div_le_div_iff₀ (by linarith) (by positivity)]
  have _hid : (n : ℝ) * (2 * ((n : ℝ) - (m : ℝ) - 3)) -
        ((m : ℝ) * ((n : ℝ) - (m : ℝ)) - 2 * (m : ℝ) - 1) * 4 =
      2 * ((n : ℝ) - 2 * (m : ℝ) - 2) * ((n : ℝ) - (m : ℝ) - 1) := by ring
  linarith [mul_nonneg (show 0 ≤ 2 * ((n : ℝ) - 2 * (m : ℝ) - 2) by linarith)
    (show 0 ≤ (n : ℝ) - (m : ℝ) - 1 by linarith)]

/-- Whenever $k + 4 \le n \le 3k$, one has
$\mathfrak{s}^{(1)}_{n, k} \le \mathfrak{s}^{(2)}_{n, k}$. -/
theorem schrodingerFractalThresh1_le_thresh2_of_le_three_mul {n k : ℕ} (hk4 : k + 4 ≤ n)
    (h3k : n ≤ 3 * k) :
    schrodingerFractalThresh1 n k ≤ schrodingerFractalThresh2 n k := by
  have hk4_r : (k : ℝ) + 4 ≤ (n : ℝ) := by exact_mod_cast hk4
  have h3k_r : (n : ℝ) ≤ 3 * (k : ℝ) := by exact_mod_cast h3k
  rw [schrodingerFractalThresh1_apply, schrodingerFractalThresh2_apply,
    div_le_div_iff₀ (by linarith) (by linarith)]
  have _hid : ((k : ℝ) * ((n : ℝ) - (k : ℝ)) - 2 * (k : ℝ) - 1) *
        (2 * ((n : ℝ) - (k : ℝ) + 1)) -
      ((k : ℝ) + 1) * ((n : ℝ) - (k : ℝ)) * (2 * ((n : ℝ) - (k : ℝ) - 3)) =
      2 * (3 * (k : ℝ) + 1 - (n : ℝ)) * ((n : ℝ) - (k : ℝ) - 1) := by ring
  linarith [mul_nonneg (show 0 ≤ 2 * (3 * (k : ℝ) + 1 - (n : ℝ)) by linarith)
    (show 0 ≤ (n : ℝ) - (k : ℝ) - 1 by linarith)]

/-! ### Section 2: Schrödinger Endpoint Base Case and Sharpness Counterexamples -/

/-- **Bourgain-endpoint base case**: for every spatial dimension $n \ge 1$, the free Schrödinger
divergence dimension at $s = \frac{n}{2(n + 1)}$ satisfies
$\mathfrak{d}^{\mathrm{phys}}_{r \mapsto r^2, n}(\frac{n}{2(n + 1)}) \le
\alpha_{\mathrm{C}}(n, \frac{n}{2(n + 1)})$. -/
theorem schrodinger_divergenceDim_le_bourgainEndpoint {n : ℕ} (hn : 1 ≤ n) :
    dispersiveDivergenceDim (fun r : ℝ ↦ r ^ 2) n ((n : ℝ) / (2 * ((n : ℝ) + 1))) ≤
      ENNReal.ofReal (schrodingerCarlesonUpper n ((n : ℝ) / (2 * ((n : ℝ) + 1)))) :=
  dispersiveDivergenceDim_le_schrodingerCarlesonUpper_bourgainEndpoint (fun r : ℝ ↦ r ^ 2) hn

/-- **Sharpness of $\mathfrak{s}^{(1)}_{n, m} \le s$ in the first Schrödinger family**: at
$(n, m) = (2, 0)$ and $s = 1 / 12 < 1 / 3 = \mathfrak{s}^{(1)}_{2, 0}$, all remaining parameter
conditions hold whereas $\alpha^{(1)}_{2, 0}(1 / 12) = 7 / 2 > 2 \ge
\mathfrak{d}^{\mathrm{phys}}_{r \mapsto r^2, 2}(1 / 12)$. -/
theorem not_schrodinger_alpha1_below_thresh1 :
    0 + 2 ≤ 2 ∧
      (1 / 12 : ℝ) ≤ (2 : ℝ) / 4 ∧
      (0 : ℝ) * ((2 : ℝ) - (0 : ℝ)) - 2 * (0 : ℝ) - 1 ≤
        2 * ((2 : ℝ) - (0 : ℝ) - 3) * (1 / 12 : ℝ) ∧
      ¬ (ENNReal.ofReal (schrodingerFractalAlpha1 2 0 (1 / 12)) ≤
          dispersiveDivergenceDim (fun r : ℝ ↦ r ^ 2) 2 (1 / 12)) := by
  refine ⟨by omega, by norm_num, by norm_num, fun hle ↦ ?_⟩
  have hub : dispersiveDivergenceDim (fun r : ℝ ↦ r ^ 2) 2 (1 / 12) ≤
      ENNReal.ofReal (2 : ℝ) := by
    simpa using dispersiveDivergenceDim_le_finrank (fun r : ℝ ↦ r ^ 2) 2 (1 / 12)
  have hlt : ENNReal.ofReal (2 : ℝ) <
      ENNReal.ofReal (schrodingerFractalAlpha1 2 0 (1 / 12)) := by
    rw [schrodingerFractalAlpha1_apply]
    exact ENNReal.ofReal_lt_ofReal_iff (by norm_num) |>.mpr (by norm_num)
  exact not_lt_of_ge (hle.trans hub) hlt

/-- **Sharpness of $\frac{m(n - m)}{2(n - m + 1)} \le s$ in the second Schrödinger family**: at
$(n, m) = (4, 1)$ and $s = 1 / 8 < 3 / 8$, the remaining upper threshold
$s \le \mathfrak{s}^{(1)}_{4, 1}$ and dimension conditions $1 \le m$, $3m + 1 \le n$ hold whereas
$\alpha^{(2)}_{4, 1}(1 / 8) = 14 / 3 > 4 \ge
\mathfrak{d}^{\mathrm{phys}}_{r \mapsto r^2, 4}(1 / 8)$. -/
theorem not_schrodinger_alpha2_below_lower :
    1 ≤ 1 ∧ 3 * 1 + 1 ≤ 4 ∧
      (1 / 8 : ℝ) ≤ schrodingerFractalThresh1 4 1 ∧
      ¬ (ENNReal.ofReal (schrodingerFractalAlpha2 4 1 (1 / 8)) ≤
          dispersiveDivergenceDim (fun r : ℝ ↦ r ^ 2) 4 (1 / 8)) := by
  refine ⟨by omega, by omega, by rw [schrodingerFractalThresh1_apply]; norm_num,
    fun hle ↦ ?_⟩
  have hub : dispersiveDivergenceDim (fun r : ℝ ↦ r ^ 2) 4 (1 / 8) ≤
      ENNReal.ofReal (4 : ℝ) := by
    simpa using dispersiveDivergenceDim_le_finrank (fun r : ℝ ↦ r ^ 2) 4 (1 / 8)
  have hlt : ENNReal.ofReal (4 : ℝ) <
      ENNReal.ofReal (schrodingerFractalAlpha2 4 1 (1 / 8)) := by
    rw [schrodingerFractalAlpha2_apply]
    exact ENNReal.ofReal_lt_ofReal_iff (by norm_num) |>.mpr (by norm_num)
  exact not_lt_of_ge (hle.trans hub) hlt

/-- **Sharpness of $\frac{m(n - m) - 2m + 1}{2(n - m - 1)} \le s$ in the third Schrödinger
family**: at $(n, m) = (8, 3)$ and $s = 1 / 4 < 5 / 4$, the remaining conditions
$2m + 2 \le n \le 3m$ and $s \le \mathfrak{s}^{(2)}_{8, 3} = 2$ hold whereas
$\alpha^{(3)}_{8, 3}(1 / 4) = 26 / 3 > 8 \ge
\mathfrak{d}^{\mathrm{phys}}_{r \mapsto r^2, 8}(1 / 4)$. -/
theorem not_schrodinger_alpha3_below_lower :
    2 * 3 + 2 ≤ 8 ∧ 8 ≤ 3 * 3 ∧
      (1 / 4 : ℝ) ≤ schrodingerFractalThresh2 8 3 ∧
      ¬ (ENNReal.ofReal (schrodingerFractalAlpha3 8 3 (1 / 4)) ≤
          dispersiveDivergenceDim (fun r : ℝ ↦ r ^ 2) 8 (1 / 4)) := by
  refine ⟨by omega, by omega, by rw [schrodingerFractalThresh2_apply]; norm_num,
    fun hle ↦ ?_⟩
  have hub : dispersiveDivergenceDim (fun r : ℝ ↦ r ^ 2) 8 (1 / 4) ≤
      ENNReal.ofReal (8 : ℝ) := by
    simpa using dispersiveDivergenceDim_le_finrank (fun r : ℝ ↦ r ^ 2) 8 (1 / 4)
  have hlt : ENNReal.ofReal (8 : ℝ) <
      ENNReal.ofReal (schrodingerFractalAlpha3 8 3 (1 / 4)) := by
    rw [schrodingerFractalAlpha3_apply]
    exact ENNReal.ofReal_lt_ofReal_iff (by norm_num) |>.mpr (by norm_num)
  exact not_lt_of_ge (hle.trans hub) hlt

/-! ### Section 3: Wave Endpoint Base Case and Cone-Threshold Sharpness -/

/-- **Wave endpoint base case at $s = 1 / 2$**: for every $n \in \mathbb{N}$,
$\mathfrak{d}^{\mathrm{phys}}_{\mathrm{id}, n}(1 / 2) \le n$; in particular, at $n = 2$ one has
$\mathfrak{d}^{\mathrm{phys}}_{\mathrm{id}, 2}(1 / 2) \le 4 - 4 \cdot (1 / 2)$ and at $n = 3$ one
has $\mathfrak{d}^{\mathrm{phys}}_{\mathrm{id}, 3}(1 / 2) \le 5 - 4 \cdot (1 / 2)$. -/
theorem wave_divergenceDim_le_finrank_half :
    (∀ n : ℕ, dispersiveDivergenceDim id n (1 / 2) ≤ (n : ℝ≥0∞)) ∧
      dispersiveDivergenceDim id 2 (1 / 2) ≤ ENNReal.ofReal (4 - 4 * (1 / 2 : ℝ)) ∧
      dispersiveDivergenceDim id 3 (1 / 2) ≤ ENNReal.ofReal (5 - 4 * (1 / 2 : ℝ)) := by
  refine ⟨fun n ↦ dispersiveDivergenceDim_le_finrank id n (1 / 2), ?_, ?_⟩
  · rw [show (4 : ℝ) - 4 * (1 / 2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ENNReal.ofReal_natCast]
    exact dispersiveDivergenceDim_le_finrank id 2 (1 / 2)
  · rw [show (5 : ℝ) - 4 * (1 / 2 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, ENNReal.ofReal_natCast]
    exact dispersiveDivergenceDim_le_finrank id 3 (1 / 2)

/-- **Sharpness of the threshold $s \le 1$ in the three-dimensional Ham–Ko–Lee first slope**: for
every $s \in (1, 3 / 2)$, the universal Sobolev singularity lower bound gives
$\mathfrak{d}^{\mathrm{phys}}_{\mathrm{id}, 3}(s) \ge 3 - 2s > \max(0, 5 - 4s)$; in particular,
at $s = 5 / 4$ one has
$\mathfrak{d}^{\mathrm{phys}}_{\mathrm{id}, 3}(5 / 4) \ge 1 / 2 > 0 = 5 - 4 \cdot (5 / 4)$. -/
theorem not_hamKoLee_three_first_slope_above_one :
    (∀ {s : ℝ}, 1 < s → s < 3 / 2 →
      ¬ (dispersiveDivergenceDim id 3 s ≤ ENNReal.ofReal (5 - 4 * s))) ∧
      ¬ (dispersiveDivergenceDim id 3 (5 / 4) ≤ ENNReal.ofReal (5 - 4 * (5 / 4 : ℝ))) := by
  have hmain : ∀ {s : ℝ}, 1 < s → s < 3 / 2 →
      ¬ (dispersiveDivergenceDim id 3 s ≤ ENNReal.ofReal (5 - 4 * s)) := by
    intro s hs1 hs2 hle
    have hge : ENNReal.ofReal ((3 : ℝ) - 2 * s) ≤ dispersiveDivergenceDim id 3 s :=
      sub_two_mul_le_dispersiveDivergenceDim id (n := 3) (by omega)
        (by linarith : (0 : ℝ) < s) (by norm_num; exact hs2)
    have hlt : ENNReal.ofReal (5 - 4 * s) < ENNReal.ofReal ((3 : ℝ) - 2 * s) :=
      (ENNReal.ofReal_lt_ofReal_iff (by linarith : (0 : ℝ) < (3 : ℝ) - 2 * s)).mpr
        (by linarith)
    exact not_lt_of_ge (hge.trans hle) hlt
  exact ⟨hmain, hmain (by norm_num) (by norm_num)⟩

/-- **Sharpness of the threshold $s \le n / 4$ in the higher-dimensional Ham–Ko–Lee first
slope**: at $n = 4$ and $s = 15 / 8 > 1 = 4 / 4$, the first-regime formula evaluates to $-1 / 8$,
whereas the universal Sobolev singularity bound gives
$\mathfrak{d}^{\mathrm{phys}}_{\mathrm{id}, 4}(15 / 8) \ge 4 - 2 \cdot (15 / 8) = 1 / 4 > -1 / 8$.
-/
theorem not_hamKoLee_first_slope_above_quarter :
    ¬ (dispersiveDivergenceDim id 4 (15 / 8) ≤
        ENNReal.ofReal ((((4 : ℝ) ^ 2 - (4 : ℝ) - 1) / ((4 : ℝ) - 2)) -
          2 * ((4 : ℝ) - 1) * (15 / 8 : ℝ) / ((4 : ℝ) - 2))) := by
  intro hle
  have hge : ENNReal.ofReal ((4 : ℝ) - 2 * (15 / 8 : ℝ)) ≤
      dispersiveDivergenceDim id 4 (15 / 8) :=
    sub_two_mul_le_dispersiveDivergenceDim id (n := 4) (by omega) (by norm_num) (by norm_num)
  have hlt :
      ENNReal.ofReal ((((4 : ℝ) ^ 2 - (4 : ℝ) - 1) / ((4 : ℝ) - 2)) -
          2 * ((4 : ℝ) - 1) * (15 / 8 : ℝ) / ((4 : ℝ) - 2)) <
        ENNReal.ofReal ((4 : ℝ) - 2 * (15 / 8 : ℝ)) :=
    (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr (by norm_num)
  exact not_lt_of_ge (hge.trans hle) hlt

/-- **Sharpness of the upper threshold $s \le (n + 1) / 4$ in the middle cone regime**: at $n = 4$
and $s = 23 / 16 \in (5 / 4, 3 / 2)$, the codimension-$3$ subspace divergence bound gives
$\mathfrak{d}^{\mathrm{phys}}_{\mathrm{id}, 4}(23 / 16) \ge 1 > 3 / 4 = \frac{3 \cdot 4 + 1}{2} -
4 \cdot \frac{23}{16}$, strictly refuting the middle cone slope above $(n + 1) / 4$. -/
theorem not_hamKoLee_middle_slope_above_quarter_shift :
    ¬ (dispersiveDivergenceDim id 4 (23 / 16) ≤
        ENNReal.ofReal ((3 * (4 : ℝ) + 1) / 2 - 4 * (23 / 16 : ℝ))) := by
  intro hle
  have hge : ENNReal.ofReal ((4 : ℝ) - (3 : ℝ)) ≤ dispersiveDivergenceDim id 4 (23 / 16) :=
    sub_le_dispersiveDivergenceDim (n := 4) (k := 3) (by omega) (by omega)
      (by norm_num : (23 / 16 : ℝ) < (3 : ℝ) / 2) id
  have hlt : ENNReal.ofReal ((3 * (4 : ℝ) + 1) / 2 - 4 * (23 / 16 : ℝ)) <
      ENNReal.ofReal ((4 : ℝ) - (3 : ℝ)) :=
    ENNReal.ofReal_lt_ofReal_iff (by norm_num) |>.mpr (by norm_num)
  exact not_lt_of_ge (hge.trans hle) hlt

/-- **Sub-half non-vanishing for the half-wave propagator**: for $n \ge 2$ and $s < 1 / 2$, the
codimension-$1$ hyperplane bound gives $\mathfrak{d}^{\mathrm{phys}}_{\mathrm{id}, n}(s) \ge n - 1$;
in particular, at $n = 2$ and $s = 3 / 8 < 1 / 2$,
$\mathfrak{d}^{\mathrm{phys}}_{\mathrm{id}, 2}(3 / 8) \ge 1 > 0$. -/
theorem wave_divergenceDim_two_gt_zero_subhalf :
    (∀ ⦃n : ℕ⦄, 2 ≤ n → ∀ {s : ℝ}, s < 1 / 2 →
      ENNReal.ofReal ((n : ℝ) - 1) ≤ dispersiveDivergenceDim id n s) ∧
      (1 : ℝ≥0∞) ≤ dispersiveDivergenceDim id 2 (3 / 8) ∧
      (0 : ℝ≥0∞) < dispersiveDivergenceDim id 2 (3 / 8) := by
  have hsub : ∀ ⦃n : ℕ⦄, 2 ≤ n → ∀ {s : ℝ}, s < 1 / 2 →
      ENNReal.ofReal ((n : ℝ) - 1) ≤ dispersiveDivergenceDim id n s := by
    intro n hn s hs
    simpa using sub_le_dispersiveDivergenceDim (n := n) (k := 1) (s := s)
      (by omega) (by omega) (by norm_num; exact hs) id
  have hge : (1 : ℝ≥0∞) ≤ dispersiveDivergenceDim id 2 (3 / 8) := by
    have h2 := hsub (n := 2) (by omega) (s := 3 / 8) (by norm_num)
    rwa [show ((2 : ℕ) : ℝ) - 1 = 1 by norm_num, ENNReal.ofReal_one] at h2
  exact ⟨hsub, hge, lt_of_lt_of_le zero_lt_one hge⟩

end PaperLib.DispersiveDivergence

end
