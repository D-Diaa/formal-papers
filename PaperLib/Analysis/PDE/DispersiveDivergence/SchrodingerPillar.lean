module

public import PaperLib.Analysis.PDE.DispersiveDivergence.Basic
public import PaperLib.Meta.Megatheorem

import PaperLib.Analysis.PDE.DispersiveDivergence.SchrodingerLower
import PaperLib.Analysis.PDE.DispersiveDivergence.Sharpness

/-!
# Schrödinger Maximal Estimates and Sub-Quarter Fractal Divergence Synthesis

Canonical megatheorem pillar for the Du–Guth–Li ($n = 2$) / Du–Zhang ($n \ge 3$) Schrödinger
divergence-set Hausdorff-dimension upper bound and unconditional proofs (under standard Lean axioms)
of the three Eceizabarrena–Ponce-Vanegas fractal intermediate-space lower-bound families for
$\psi_{\mathrm{S}}(r) = r^2$ on the physical-space Bessel-potential Sobolev space
`H^{s}(EuclideanSpace ℝ (Fin n))`, together with endpoint-inclusive physical-space and five-case
frequency-side consequences.

## Main declarations

* `PaperLib.DispersiveDivergence.duZhang_schrodinger_divergenceDim_le`: sole megatheorem pillar —
  Carleson upper bound
  $\mathfrak{d}^{\mathrm{phys}}_{r \mapsto r^2, n}(s) \le n + 1 - \frac{2(n + 1)s}{n}$
  on $(\frac{n}{2(n + 1)}, \frac{n}{4})$ for $n \ge 2$.
* `PaperLib.DispersiveDivergence.eceizabarrenaPonceVanegas_schrodinger_lower_one`,
  `PaperLib.DispersiveDivergence.eceizabarrenaPonceVanegas_schrodinger_lower_two`,
  `PaperLib.DispersiveDivergence.eceizabarrenaPonceVanegas_schrodinger_lower_three`: unconditional
  proofs under standard Lean axioms of the three intermediate-space fractal lower-bound families
  $\alpha^{(1)}_{n, m}$, $\alpha^{(2)}_{n, m}$, and $\alpha^{(3)}_{n, m}$ on
  `H^{s}(EuclideanSpace ℝ (Fin n))`.
* `PaperLib.DispersiveDivergence.schrodinger_divergenceDim_le_of_mem_Ico` and
  `PaperLib.DispersiveDivergence.schrodinger_divergenceDim_two_subquarter_bounds`:
  `@[megatheorem_corollary]` endpoint-inclusive physical-space upper/lower bounds on
  $[\frac{n}{2(n + 1)}, \frac{n}{4})$ and sharp $n = 2$ bounds
  $4 - 6s \le \mathfrak{d}^{\mathrm{phys}}_{r \mapsto r^2, 2}(s) \le 3 - 3s$
  with $\mathfrak{d}^{\mathrm{phys}}_{r \mapsto r^2, 2}(1 / 3) = 2$.
* `PaperLib.DispersiveDivergence.duZhangSchrodingerUpper`: `@[megatheorem_corollary]` proof of
  `PaperLib.DispersiveDivergence.DuZhangSchrodingerUpperStatement`.
* `PaperLib.DispersiveDivergence.eceizabarrenaPonceVanegasLower`: unconditional proof under
  standard Lean axioms of `PaperLib.DispersiveDivergence.EceizabarrenaPonceVanegasLowerStatement`.

## References

* P. Mattila, *Fourier Analysis and Hausdorff Dimension*, Cambridge University Press, 2015,
  DOI `10.1017/cbo9781316227619`.
* J. Bourgain, *Global Solutions of Nonlinear Schrödinger Equations*, American Mathematical
  Society, 1999, DOI `10.1090/coll/046`.
* F. Linares and G. Ponce, *Introduction to Nonlinear Dispersive Equations*, Springer, 2014,
  DOI `10.1007/978-1-4939-2181-2`.
* X. Du, L. Guth, and X. Li, *A sharp Schrödinger maximal estimate in $\mathbb{R}^2$*,
  Ann. of Math. **186** (2017), no. 2, 607–640, DOI `10.4007/annals.2017.186.2.5`.
* X. Du, L. Guth, X. Li, and R. Zhang, *Pointwise convergence of Schrödinger solutions and
  multilinear refined Strichartz estimates*, Forum Math. Sigma **6** (2018), e14,
  DOI `10.1017/fms.2018.11`.
* X. Du and R. Zhang, *Sharp $L^2$ estimates of the Schrödinger maximal function in higher
  dimensions*, Ann. of Math. **189** (2019), no. 3, 837–861,
  DOI `10.4007/annals.2019.189.3.4`.
* D. Eceizabarrena and F. Ponce-Vanegas, *Pointwise convergence over fractals for dispersive
  equations with homogeneous symbol*, J. Math. Anal. Appl. **515** (2022), no. 1, 126385,
  DOI `10.1016/j.jmaa.2022.126385`.
* D. Eceizabarrena and F. Ponce-Vanegas, *Counterexamples for the fractal Schrödinger convergence
  problem with an intermediate space trick*, Commun. Pure Appl. Anal. **21** (2022), no. 11,
  3777–3812.
-/

public section

noncomputable section

open Set
open scoped ENNReal

namespace PaperLib.DispersiveDivergence

/-! ### Section 1: Du–Zhang Upper Pillar and Unconditional Schrödinger Lower Bounds -/

/-- **Du–Guth–Li (2017) and Du–Zhang (2019) Schrödinger divergence-dimension upper bound**
: for every integer $n \ge 2$ and regularity
$s \in (\frac{n}{2(n + 1)}, \frac{n}{4})$, the free Schrödinger dispersion symbol
$\psi_{\mathrm{S}}(r) = r^2$ satisfies
$\mathfrak{d}^{\mathrm{phys}}_{\psi_{\mathrm{S}}, n}(s) \le n + 1 - \frac{2(n + 1)s}{n}$.

Verbatim published source: X. Du, L. Guth, and X. Li, "A sharp Schrödinger maximal estimate in
$\mathbb{R}^2$", *Annals of Mathematics* (2) **186** (2017), no. 2, 607–640,
DOI `10.4007/annals.2017.186.2.5`, Theorem 1.1 and Theorem 1.3 ($n = 2$);
X. Du and R. Zhang, "Sharp $L^2$ estimates of the Schrödinger maximal function in higher
dimensions", *Annals of Mathematics* (2) **189** (2019), no. 3, 837–861,
DOI `10.4007/annals.2019.189.3.4`, Theorem 1.1 and Corollary 1.3 ($n \ge 3$).
-/
megatheorem duZhang_schrodinger_divergenceDim_le {n : ℕ} (hn : 2 ≤ n) {s : ℝ}
    (hs : s ∈ Set.Ioo ((n : ℝ) / (2 * ((n : ℝ) + 1))) ((n : ℝ) / 4)) :
    dispersiveDivergenceDim (fun r : ℝ ↦ r ^ 2) n s ≤
      ENNReal.ofReal (schrodingerCarlesonUpper n s)

/-- **Eceizabarrena–Ponce-Vanegas (2022) first intermediate-space Schrödinger lower bound**
(proved unconditionally under standard Lean axioms): whenever $m + 2 \le n$,
$\mathfrak{s}^{(1)}_{n, m} \le s \le n / 4$, and $m(n - m) - 2m - 1 \le 2(n - m - 3)s$, one has
$\alpha^{(1)}_{n, m}(s) \le \mathfrak{d}^{\mathrm{phys}}_{r \mapsto r^2, n}(s)$.
-/
theorem eceizabarrenaPonceVanegas_schrodinger_lower_one {n m : ℕ} (hmn : m + 2 ≤ n) {s : ℝ}
    (hs_lo1 : schrodingerFractalThresh1 n m ≤ s)
    (hs_lo2 :
      (m : ℝ) * ((n : ℝ) - (m : ℝ)) - 2 * (m : ℝ) - 1 ≤ 2 * ((n : ℝ) - (m : ℝ) - 3) * s)
    (hs_hi : s ≤ (n : ℝ) / 4) :
    ENNReal.ofReal (schrodingerFractalAlpha1 n m s) ≤
      dispersiveDivergenceDim (fun r : ℝ ↦ r ^ 2) n s :=
  schrodinger_lower_one hmn hs_lo1 hs_lo2 hs_hi

/-- **Eceizabarrena–Ponce-Vanegas (2022) second intermediate-space Schrödinger lower bound**
(proved unconditionally under standard Lean axioms): whenever $1 \le m$, $3m + 1 \le n$,
$\frac{m(n - m)}{2(n - m + 1)} \le s$, and $s \le \mathfrak{s}^{(1)}_{n, m}$, one has
$\alpha^{(2)}_{n, m}(s) \le \mathfrak{d}^{\mathrm{phys}}_{r \mapsto r^2, n}(s)$.
-/
theorem eceizabarrenaPonceVanegas_schrodinger_lower_two {n m : ℕ} (hm : 1 ≤ m)
    (hmn : 3 * m + 1 ≤ n) {s : ℝ}
    (hs_lo : (m : ℝ) * ((n : ℝ) - (m : ℝ)) / (2 * ((n : ℝ) - (m : ℝ) + 1)) ≤ s)
    (hs_hi : s ≤ schrodingerFractalThresh1 n m) :
    ENNReal.ofReal (schrodingerFractalAlpha2 n m s) ≤
      dispersiveDivergenceDim (fun r : ℝ ↦ r ^ 2) n s :=
  schrodinger_lower_two hm hmn hs_lo hs_hi

/-- **Eceizabarrena–Ponce-Vanegas (2022) third intermediate-space Schrödinger lower bound**
(proved unconditionally under standard Lean axioms): whenever $2m + 2 \le n \le 3m$ and
$\frac{m(n - m) - 2m + 1}{2(n - m - 1)} \le s \le \mathfrak{s}^{(2)}_{n, m}$, one has
$\alpha^{(3)}_{n, m}(s) \le \mathfrak{d}^{\mathrm{phys}}_{r \mapsto r^2, n}(s)$.
-/
theorem eceizabarrenaPonceVanegas_schrodinger_lower_three {n m : ℕ} (hmn_lo : 2 * m + 2 ≤ n)
    (hmn_hi : n ≤ 3 * m) {s : ℝ}
    (hs_lo :
      ((m : ℝ) * ((n : ℝ) - (m : ℝ)) - 2 * (m : ℝ) + 1) / (2 * ((n : ℝ) - (m : ℝ) - 1)) ≤ s)
    (hs_hi : s ≤ schrodingerFractalThresh2 n m) :
    ENNReal.ofReal (schrodingerFractalAlpha3 n m s) ≤
      dispersiveDivergenceDim (fun r : ℝ ↦ r ^ 2) n s :=
  schrodinger_lower_three hmn_lo hmn_hi hs_lo hs_hi

/-! ### Section 2: Endpoint-Inclusive Physical and Five-Case Frequency Corollaries -/

/-- Endpoint-inclusive Du–Zhang Schrödinger divergence-dimension upper bound on
$[\frac{n}{2(n + 1)}, \frac{n}{4})$. -/
@[megatheorem_corollary]
theorem schrodinger_divergenceDim_le_of_mem_Ico {n : ℕ} (hn : 2 ≤ n) {s : ℝ}
    (hs : s ∈ Set.Ico ((n : ℝ) / (2 * ((n : ℝ) + 1))) ((n : ℝ) / 4)) :
    dispersiveDivergenceDim (fun r : ℝ ↦ r ^ 2) n s ≤
      ENNReal.ofReal (schrodingerCarlesonUpper n s) := by
  rcases eq_or_lt_of_le hs.1 with rfl | hgt
  · exact schrodinger_divergenceDim_le_bourgainEndpoint (by omega)
  · exact duZhang_schrodinger_divergenceDim_le hn ⟨hgt, hs.2⟩

/-- Sharp planar ($n = 2$) sub-quarter Schrödinger divergence-dimension sandwich
$4 - 6s \le \mathfrak{d}^{\mathrm{phys}}_{r \mapsto r^2, 2}(s) \le 3 - 3s$ on $[1 / 3, 1 / 2)$,
together with exact evaluation $\mathfrak{d}^{\mathrm{phys}}_{r \mapsto r^2, 2}(1 / 3) = 2$ at the
Bourgain critical exponent. -/
@[megatheorem_corollary]
theorem schrodinger_divergenceDim_two_subquarter_bounds :
    (∀ s ∈ Set.Ico (1 / 3 : ℝ) (1 / 2),
      ENNReal.ofReal (4 - 6 * s) ≤ dispersiveDivergenceDim (fun r : ℝ ↦ r ^ 2) 2 s ∧
        dispersiveDivergenceDim (fun r : ℝ ↦ r ^ 2) 2 s ≤ ENNReal.ofReal (3 - 3 * s)) ∧
      dispersiveDivergenceDim (fun r : ℝ ↦ r ^ 2) 2 (1 / 3) = 2 := by
  have hmain : ∀ s ∈ Set.Ico (1 / 3 : ℝ) (1 / 2),
      ENNReal.ofReal (4 - 6 * s) ≤ dispersiveDivergenceDim (fun r : ℝ ↦ r ^ 2) 2 s ∧
        dispersiveDivergenceDim (fun r : ℝ ↦ r ^ 2) 2 s ≤ ENNReal.ofReal (3 - 3 * s) := by
    intro s hs
    have hs_lo1 : schrodingerFractalThresh1 2 0 ≤ s := by
      rw [schrodingerFractalThresh1_zero]; norm_num; exact hs.1
    have hs_lo2 :
        ((0 : ℕ) : ℝ) * (((2 : ℕ) : ℝ) - ((0 : ℕ) : ℝ)) - 2 * ((0 : ℕ) : ℝ) - 1 ≤
          2 * (((2 : ℕ) : ℝ) - ((0 : ℕ) : ℝ) - 3) * s := by
      push_cast; linarith [hs.2]
    have hlo := eceizabarrenaPonceVanegas_schrodinger_lower_one (n := 2) (m := 0) (by omega)
      hs_lo1 hs_lo2 (by push_cast; linarith [hs.2])
    have hs_ico :
        s ∈ Set.Ico (((2 : ℕ) : ℝ) / (2 * (((2 : ℕ) : ℝ) + 1))) (((2 : ℕ) : ℝ) / 4) := by
      refine ⟨?_, ?_⟩
      · have : (((2 : ℕ) : ℝ) / (2 * (((2 : ℕ) : ℝ) + 1))) = 1 / 3 := by norm_num
        rw [this]; exact hs.1
      · have : (((2 : ℕ) : ℝ) / 4) = 1 / 2 := by norm_num
        rw [this]; exact hs.2
    have hhi := schrodinger_divergenceDim_le_of_mem_Ico (n := 2) (by omega) hs_ico
    have hlo_eq : schrodingerFractalAlpha1 2 0 s = 4 - 6 * s := by
      rw [schrodingerFractalAlpha1_apply]; push_cast; ring
    have hhi_eq : schrodingerCarlesonUpper 2 s = 3 - 3 * s := by
      rw [schrodingerCarlesonUpper_apply]; push_cast; ring
    rw [hlo_eq] at hlo
    rw [hhi_eq] at hhi
    exact ⟨hlo, hhi⟩
  refine ⟨hmain, ?_⟩
  obtain ⟨hlo, hhi⟩ := hmain (1 / 3) ⟨le_rfl, by norm_num⟩
  have h1 : (4 : ℝ) - 6 * (1 / 3 : ℝ) = 2 := by norm_num
  have h2 : (3 : ℝ) - 3 * (1 / 3 : ℝ) = 2 := by norm_num
  rw [h1] at hlo
  rw [h2] at hhi
  rw [show ENNReal.ofReal (2 : ℝ) = (2 : ℝ≥0∞) by norm_num] at hlo hhi
  exact le_antisymm hhi hlo

/-! ### Private Algebraic Helpers for the Five-Case Eceizabarrena–Ponce-Vanegas Synthesis -/

private lemma alpha1_lo2_of_three_mul_le {n k : ℕ} (h3k : 3 * k + 1 ≤ n) {s : ℝ}
    (hs : schrodingerFractalThresh1 n k ≤ s) (hs4 : s ≤ (n : ℝ) / 4) :
    (k : ℝ) * ((n : ℝ) - (k : ℝ)) - 2 * (k : ℝ) - 1 ≤ 2 * ((n : ℝ) - (k : ℝ) - 3) * s := by
  by_cases hk4 : k + 4 ≤ n
  · have hden : 0 < (n : ℝ) - (k : ℝ) - 3 := by
      have : ((k + 4 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hk4
      push_cast at this; linarith
    have ht : schrodingerFractalThresh2 n k ≤ schrodingerFractalThresh1 n k := by
      have h3k_r : 3 * (k : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast h3k
      rw [schrodingerFractalThresh2_apply, schrodingerFractalThresh1_apply,
        div_le_div_iff₀ (by linarith) (by linarith)]
      have _hid : ((k : ℝ) + 1) * ((n : ℝ) - (k : ℝ)) * (2 * ((n : ℝ) - (k : ℝ) - 3)) -
            ((k : ℝ) * ((n : ℝ) - (k : ℝ)) - 2 * (k : ℝ) - 1) *
              (2 * ((n : ℝ) - (k : ℝ) + 1)) =
          2 * ((n : ℝ) - 3 * (k : ℝ) - 1) * ((n : ℝ) - (k : ℝ) - 1) := by ring
      linarith [mul_nonneg (show 0 ≤ 2 * ((n : ℝ) - 3 * (k : ℝ) - 1) by linarith)
        (show 0 ≤ (n : ℝ) - (k : ℝ) - 1 by linarith)]
    have hts : schrodingerFractalThresh2 n k ≤ s := ht.trans hs
    rw [schrodingerFractalThresh2_apply, div_le_iff₀ (by linarith)] at hts
    linarith
  · have hcases : (n = 1 ∧ k = 0) ∨ (n = 2 ∧ k = 0) ∨
        (n = 3 ∧ k = 0) ∨ (n = 4 ∧ k = 1) := by omega
    rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · push_cast at hs4 ⊢; linarith
    · push_cast at hs4 ⊢; linarith
    · push_cast; norm_num
    · push_cast; norm_num

private lemma alpha1_lo2_of_thresh2_le {n k : ℕ} (hk4 : k + 4 ≤ n) {s : ℝ}
    (hs : schrodingerFractalThresh2 n k ≤ s) :
    (k : ℝ) * ((n : ℝ) - (k : ℝ)) - 2 * (k : ℝ) - 1 ≤ 2 * ((n : ℝ) - (k : ℝ) - 3) * s := by
  have hden : 0 < 2 * ((n : ℝ) - (k : ℝ) - 3) := by
    have : ((k + 4 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hk4
    push_cast at this; linarith
  rw [schrodingerFractalThresh2_apply, div_le_iff₀ hden] at hs
  linarith

private lemma alpha3_lo_le_thresh1_succ {n m₀ : ℕ} (h1 : 3 * m₀ + 1 ≤ n) (h2 : n ≤ 3 * m₀ + 3)
    (hn8 : 8 ≤ n) :
    (((m₀ + 1 : ℕ) : ℝ) * ((n : ℝ) - ((m₀ + 1 : ℕ) : ℝ)) - 2 * ((m₀ + 1 : ℕ) : ℝ) + 1) /
        (2 * ((n : ℝ) - ((m₀ + 1 : ℕ) : ℝ) - 1)) ≤
      schrodingerFractalThresh1 n m₀ := by
  have hm0_ge2 : 2 ≤ m₀ := by omega
  have h1_r : 3 * (m₀ : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast h1
  have h2_r : (n : ℝ) ≤ 3 * (m₀ : ℝ) + 3 := by exact_mod_cast h2
  have hm0_r : (2 : ℝ) ≤ (m₀ : ℝ) := by exact_mod_cast hm0_ge2
  rw [schrodingerFractalThresh1_apply]
  push_cast
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  have _hid : ((m₀ : ℝ) + 1) * ((n : ℝ) - (m₀ : ℝ)) * (2 * ((n : ℝ) - ((m₀ : ℝ) + 1) - 1)) -
        ((((m₀ : ℝ) + 1) * ((n : ℝ) - ((m₀ : ℝ) + 1)) - 2 * ((m₀ : ℝ) + 1) + 1) *
          (2 * ((n : ℝ) - (m₀ : ℝ) + 1))) =
      8 * (m₀ : ℝ) + 4 - 2 * (n : ℝ) := by ring
  linarith

private lemma alpha3_lo_le_thresh2_pred {n m : ℕ} (hm5 : m + 4 ≤ n) (h3m : n + 2 ≤ 3 * m) :
    ((m : ℝ) * ((n : ℝ) - (m : ℝ)) - 2 * (m : ℝ) + 1) / (2 * ((n : ℝ) - (m : ℝ) - 1)) ≤
      schrodingerFractalThresh2 n (m - 1) := by
  have hm2 : 2 ≤ m := by omega
  have hm1 : 1 ≤ m := by omega
  have hm5_r : (m : ℝ) + 4 ≤ (n : ℝ) := by exact_mod_cast hm5
  have h3m_r : (n : ℝ) + 2 ≤ 3 * (m : ℝ) := by exact_mod_cast h3m
  have _hm2_r : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2
  rw [schrodingerFractalThresh2_apply, Nat.cast_sub hm1, Nat.cast_one]
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  have _hid : (((m : ℝ) - 1) * ((n : ℝ) - ((m : ℝ) - 1)) - 2 * ((m : ℝ) - 1) - 1) *
        (2 * ((n : ℝ) - (m : ℝ) - 1)) -
      ((m : ℝ) * ((n : ℝ) - (m : ℝ)) - 2 * (m : ℝ) + 1) *
        (2 * ((n : ℝ) - ((m : ℝ) - 1) - 3)) =
      2 * (3 * (m : ℝ) - (n : ℝ) - 2) * ((n : ℝ) - (m : ℝ) - 2) +
        2 * ((m : ℝ) - 2) := by ring
  linarith [mul_nonneg (show 0 ≤ 2 * (3 * (m : ℝ) - (n : ℝ) - 2) by linarith)
    (show 0 ≤ (n : ℝ) - (m : ℝ) - 2 by linarith)]

private lemma epv_t1Band {n : ℕ} (m : ℕ) (hm : m ∈ Finset.Icc 1 ((n - 1) / 3))
    {s : ℝ} (hs : s ∈ Set.Icc (schrodingerFractalThresh1 n (m - 1))
      (schrodingerFractalThresh1 n m)) :
    ENNReal.ofReal (max (schrodingerFractalAlpha1 n (m - 1) s)
        (schrodingerFractalAlpha2 n m s)) ≤
      dispersiveDivergenceDim (fun r : ℝ ↦ r ^ 2) n s := by
  obtain ⟨hm1, hm_hi⟩ := Finset.mem_Icc.mp hm
  have h3m1 : 3 * m + 1 ≤ n := by omega
  have hs_quarter : s ≤ (n : ℝ) / 4 :=
    hs.2.trans (schrodingerFractalThresh1_le_quarter (by omega))
  have h1 : ENNReal.ofReal (schrodingerFractalAlpha1 n (m - 1) s) ≤
      dispersiveDivergenceDim (fun r : ℝ ↦ r ^ 2) n s :=
    eceizabarrenaPonceVanegas_schrodinger_lower_one (by omega) hs.1
      (alpha1_lo2_of_three_mul_le (by omega) hs.1 hs_quarter) hs_quarter
  have hs_lo2 : (m : ℝ) * ((n : ℝ) - (m : ℝ)) / (2 * ((n : ℝ) - (m : ℝ) + 1)) ≤ s := by
    refine le_trans ?_ hs.1
    rw [schrodingerFractalThresh1_apply, Nat.cast_sub hm1, Nat.cast_one]
    have hmn_r : 3 * (m : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast h3m1
    have hm_r : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    have _hid : ((m : ℝ) - 1 + 1) * ((n : ℝ) - ((m : ℝ) - 1)) *
          (2 * ((n : ℝ) - (m : ℝ) + 1)) -
        (m : ℝ) * ((n : ℝ) - (m : ℝ)) * (2 * ((n : ℝ) - ((m : ℝ) - 1) + 1)) =
      2 * (m : ℝ) := by ring
    linarith
  have h2 : ENNReal.ofReal (schrodingerFractalAlpha2 n m s) ≤
      dispersiveDivergenceDim (fun r : ℝ ↦ r ^ 2) n s :=
    eceizabarrenaPonceVanegas_schrodinger_lower_two hm1 h3m1 hs_lo2 hs.2
  rw [ENNReal.ofReal_max]
  exact max_le h1 h2

private lemma epv_bridge {n : ℕ} (hn8 : 8 ≤ n) {s : ℝ}
    (hs : s ∈ Set.Icc (schrodingerFractalThresh1 n ((n - 1) / 3))
      (schrodingerFractalThresh2 n ((n - 1) / 3 + 1))) :
    ENNReal.ofReal (max (schrodingerFractalAlpha1 n ((n - 1) / 3) s)
        (schrodingerFractalAlpha3 n ((n - 1) / 3 + 1) s)) ≤
      dispersiveDivergenceDim (fun r : ℝ ↦ r ^ 2) n s := by
  let m₀ := (n - 1) / 3
  have hs_quarter : s ≤ (n : ℝ) / 4 :=
    hs.2.trans (schrodingerFractalThresh2_le_quarter (m := m₀ + 1) (by omega) (by omega))
  have h1 : ENNReal.ofReal (schrodingerFractalAlpha1 n m₀ s) ≤
      dispersiveDivergenceDim (fun r : ℝ ↦ r ^ 2) n s :=
    eceizabarrenaPonceVanegas_schrodinger_lower_one (by omega) hs.1
      (alpha1_lo2_of_three_mul_le (by omega) hs.1 hs_quarter) hs_quarter
  have h3 : ENNReal.ofReal (schrodingerFractalAlpha3 n (m₀ + 1) s) ≤
      dispersiveDivergenceDim (fun r : ℝ ↦ r ^ 2) n s :=
    eceizabarrenaPonceVanegas_schrodinger_lower_three (m := m₀ + 1) (by omega) (by omega)
      ((alpha3_lo_le_thresh1_succ (by omega) (by omega) hn8).trans hs.1) hs.2
  rw [ENNReal.ofReal_max]
  exact max_le h1 h3

private lemma epv_t2Band {n : ℕ} (hn12 : 12 ≤ n) (m : ℕ)
    (hm : m ∈ Finset.Icc ((n - 1) / 3 + 2) (n / 2 - 1)) {s : ℝ}
    (hs : s ∈ Set.Icc (schrodingerFractalThresh2 n (m - 1))
      (schrodingerFractalThresh2 n m)) :
    ENNReal.ofReal (max (schrodingerFractalAlpha1 n (m - 1) s)
        (schrodingerFractalAlpha3 n m s)) ≤
      dispersiveDivergenceDim (fun r : ℝ ↦ r ^ 2) n s := by
  obtain ⟨hm_lo, hm_hi⟩ := Finset.mem_Icc.mp hm
  have hs_quarter : s ≤ (n : ℝ) / 4 :=
    hs.2.trans (schrodingerFractalThresh2_le_quarter (by omega) (by omega))
  have hs_t1 : schrodingerFractalThresh1 n (m - 1) ≤ s :=
    (schrodingerFractalThresh1_le_thresh2_of_le_three_mul (by omega) (by omega)).trans hs.1
  have h1 : ENNReal.ofReal (schrodingerFractalAlpha1 n (m - 1) s) ≤
      dispersiveDivergenceDim (fun r : ℝ ↦ r ^ 2) n s :=
    eceizabarrenaPonceVanegas_schrodinger_lower_one (by omega) hs_t1
      (alpha1_lo2_of_thresh2_le (by omega) hs.1) hs_quarter
  have h3 : ENNReal.ofReal (schrodingerFractalAlpha3 n m s) ≤
      dispersiveDivergenceDim (fun r : ℝ ↦ r ^ 2) n s :=
    eceizabarrenaPonceVanegas_schrodinger_lower_three (by omega) (by omega)
      ((alpha3_lo_le_thresh2_pred (by omega) (by omega)).trans hs.1) hs.2
  rw [ENNReal.ofReal_max]
  exact max_le h1 h3

/-- Endpoint-inclusive Du–Guth–Li and Du–Zhang Schrödinger divergence-set dimension upper bound on
the frequency-side Sobolev space. -/
@[megatheorem_corollary]
theorem duZhangSchrodingerUpper : DuZhangSchrodingerUpperStatement := by
  rw [duZhangSchrodingerUpperStatement_iff]
  intro n hn s hs
  rw [← dispersiveDivergenceDim_eq_radialDispersiveDivergenceDim]
  exact schrodinger_divergenceDim_le_of_mem_Ico hn hs

/-- Complete five-case Eceizabarrena–Ponce-Vanegas sub-quarter Schrödinger divergence-set dimension
lower-bound synthesis on the frequency-side Sobolev space, proved unconditionally under standard
Lean axioms. -/
theorem eceizabarrenaPonceVanegasLower : EceizabarrenaPonceVanegasLowerStatement := by
  rw [eceizabarrenaPonceVanegasLowerStatement_iff]
  intro n hn
  rw [schrodingerSubquarterLowerAt_iff]
  simp_rw [← dispersiveDivergenceDim_eq_radialDispersiveDivergenceDim]
  refine ⟨fun _ s hs ↦ ?_, fun hn47 ↦ ?_, fun hn813 ↦ ?_, fun hneven ↦ ?_,
    fun hnodd ↦ ?_⟩
  · have hs_t1 : schrodingerFractalThresh1 n 0 ≤ s := by
      rw [schrodingerFractalThresh1_zero]; exact hs.1
    exact eceizabarrenaPonceVanegas_schrodinger_lower_one (by omega)
      hs_t1 (alpha1_lo2_of_three_mul_le (by omega) hs_t1 hs.2) hs.2
  · refine ⟨fun m hm s hs ↦ epv_t1Band m hm hs, fun s hs ↦ ?_⟩
    have hn4 : 4 ≤ n := by rcases hn47 with rfl | rfl | rfl | rfl <;> omega
    exact eceizabarrenaPonceVanegas_schrodinger_lower_one (by omega)
      hs.1 (alpha1_lo2_of_three_mul_le (by omega) hs.1 hs.2) hs.2
  · have hn8 : 8 ≤ n ∧ n ≤ 13 := by rcases hn813 with rfl | rfl | rfl | rfl | rfl <;> omega
    refine ⟨fun m hm s hs ↦ epv_t1Band m hm hs,
      fun s hs ↦ epv_bridge hn8.1 hs, fun s hs ↦ ?_⟩
    have hs_t1 : schrodingerFractalThresh1 n ((n - 1) / 3 + 1) ≤ s :=
      (schrodingerFractalThresh1_le_thresh2_of_le_three_mul (by omega) (by omega)).trans hs.1
    exact eceizabarrenaPonceVanegas_schrodinger_lower_one (by omega)
      hs_t1 (alpha1_lo2_of_thresh2_le (by omega) hs.1) hs.2
  · exact ⟨fun m hm s hs ↦ epv_t1Band m hm hs,
      fun s hs ↦ epv_bridge (by omega) hs,
      fun m hm s hs ↦ epv_t2Band hneven.1 m hm hs⟩
  · refine ⟨fun m hm s hs ↦ epv_t1Band m hm hs,
      fun s hs ↦ epv_bridge (by omega) hs,
      fun m hm s hs ↦ epv_t2Band (by omega) m hm hs, fun s hs ↦ ?_⟩
    have _hn15 : 15 ≤ n := hnodd.1
    have hs_t1 : schrodingerFractalThresh1 n (n / 2 - 1) ≤ s :=
      (schrodingerFractalThresh1_le_thresh2_of_le_three_mul (by omega) (by omega)).trans hs.1
    exact eceizabarrenaPonceVanegas_schrodinger_lower_one (by omega)
      hs_t1 (alpha1_lo2_of_thresh2_le (by omega) hs.1) hs.2

end PaperLib.DispersiveDivergence

end
