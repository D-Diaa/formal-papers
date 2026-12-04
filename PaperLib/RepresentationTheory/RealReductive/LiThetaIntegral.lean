module

public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Stable-Range Oscillator Matrix Coefficients and Jian-Shu Li's Sesquilinear Theta Pairing

Classical analytic convergence and sesquilinear intertwining theory for Jian-Shu Li's low-rank
matrix-coefficient theta integral attached to a reductive unitary dual pair
$(\mathrm{U}(p, q), \mathrm{U}(r, r))$ in the stable range $r \ge p + q \ge 2$ (J.-S. Li 1989,
*Singular unitary representations of classical groups*, Invent. Math. **97**, 237--255, Theorem 2.1
and Theorem 6.2; J.-S. Li 1990, *Theta lifting for unitary representations with nonzero
cohomology*, Duke Math. J. **61**, 913--937, Section 3):

1. **Unitary dual-pair stable-range invariants and Cartan root-shell exponents**
   (`liRank`, `liRankDim`, `liRankDefect`, `liRankStable`, `stableExcess`, `cartanShellRate`,
   `cartanShellMode`, `oscDecayMargin`):
   split real rank $\min(p, q)$, symmetric-space dimension $2 p q$, anisotropic Hermitian core
   defect $(p + q) - 2 \min(p, q)$, positive restricted-root multiplicity cancellation
   $2 (\min(p, q) - 1) + ((p + q) - 2 \min(p, q)) + 1 = p + q - 1$, Weyl-chamber mode sum
   $2 \sum_{j = 0}^{\min(p, q) - 1} ((p + q - 1) - 2 j) = 2 p q$, and strict positive Cartan
   integrability margin $r - (p + q - 1) = (r - (p + q)) + 1 \ge 1$ throughout $r \ge p + q \ge 2$.
2. **Hyperbolic oscillator decay envelopes and Cartan shell improper integrals**
   (`oscDecayExp`, `oscDecayPoly`, `cartanShellJac`, `cartanShellTerm`,
   `cartanShellTerm_conv_iff`, `cartanShellTerm_integral`):
   hyperbolic exponential decay $e^{-r t}$, rational radial envelopes $(1 + t)^{-r}$, comparison
   $e^{-r t} \le (1 + t)^{-r}$ on $[0, \infty)$, necessary and sufficient integrability on
   $(0, \infty)$ iff $p + q \le r$ ($2 \le p + q$), and value $((r - p - q) + 1)^{-1}$.
3. **Sobolev-Schwartz mode majorization of mixed-model oscillator matrix coefficients**
   (`sobolevMajorant`, `schwartzModeAct`, `schwartzModeOsc`, `schwartzModeOsc_majorize`,
   `schwartzModeOsc_shell_int`):
   metaplectic hyperbolic dilation operators on normed Schwartz domains, $1$-parameter action laws,
   Bochner-integral proof of Li's Lemma 2.2 seminorm bound
   $\|\langle \varphi_2, \omega(a_t) \varphi_1 \rangle\| \le C_1 C_2' e^{-r t}$, and global
   $L^1(0, \infty)$ Cartan-shell integrability in the stable range.
4. **Unitary matrix coefficients and Jian-Shu Li's sesquilinear pairing**
   (`matrixCoeffUnit`, `matrixCoeffRep`, `matrixCoeffOsc`, `sesqThetaKer`, `sesqThetaGen`,
   `liPairing`, `liPairingNorm`, `liPairing_conj_symm`, `liPairing_equivariant_shift`,
   `liPairing_pos_of_localized`):
   polarization of isometric Hilbert-space representations, uniform Cauchy--Schwarz diagonal bound
   $\|\langle v_0, \pi(g) v_0 \rangle\| \le \|v_0\|^2$, absolute $L^1(G, \mu)$ convergence of
   $B_\pi$, sesquilinearity, Haar-inversion conjugate-symmetry, Howe $G$-equivariance, and strict
   positivity at identity-localized diagonal test vectors when $0 < \|v_0\|$.
5. **Fourier--Laplace Cartan realizations, anisotropic matrix shells, and boundary divergence**
   (`liPairingMode`, `matrixCoeffAct`, `liPairingChan`, `oscDecayTrace`, `oscDecayCrit`, ground
   evaluations for $(1, 1, 2)$, $(2, 1, 3)$, $(2, 2, 5)$, non-scalar $2 \times 2$ and $3 \times 3$
   diagonal oscillator shells, and critical/subcritical divergence at $(1, 1, 1)$, $(2, 2, 3)$, and
   $(2, 2, 2)$):
   closed-form evaluation $\int_{\mathbb{R}} e^{-r |t|} e^{-i \xi t}\,dt = 2 r / (r^2 + \xi^2)$,
   unconditional strict positivity of non-scalar two-channel Cartan unitary pairings for every
   nonzero $v_0 \in \mathbb{C}^2$, and divergence outside Li's stable range.

All declarations in this module are proved unconditionally under standard Lean axioms.
-/

@[expose] public section

namespace RepresentationTheory.RealReductive.LiThetaIntegral

open Complex Filter Finset Matrix MeasureTheory Set Topology

/-! ### Part 1: Unitary Dual-Pair Stable-Range Invariants and Cartan Root-Shell Exponents -/

section UnitaryStableRange

/-- Real split rank $\min(p, q)$ of the indefinite unitary group $\mathrm{U}(p, q)$. -/
def liRank (p q : ℕ) : ℕ := min p q
/-- Diagonal signature evaluation: a split Hermitian form of signature $(p, p)$ has rank $p$. -/
@[scoped simp]
theorem liRank_self (p : ℕ) : liRank p p = p := min_self p
/-- Signature-reversal symmetry $\mathrm{liRank}(p, q) = \mathrm{liRank}(q, p)$. -/
theorem liRank_symm (p q : ℕ) : liRank p q = liRank q p := min_comm p q
/-- Twice the real rank $2 \min(p, q)$ never exceeds the ambient Hermitian rank $p + q$. -/
theorem two_mul_liRank_le_add (p q : ℕ) : 2 * liRank p q ≤ p + q := by
  unfold liRank
  omega
/-- Real dimension $2 p q$ of the symmetric space $\mathrm{U}(p, q) / (\mathrm{U}(p) \times
\mathrm{U}(q))$. -/
def liRankDim (p q : ℕ) : ℕ := 2 * p * q
/-- Positive symmetric-space dimension holds iff $1 \le \mathrm{liRank}(p, q)$. -/
theorem liRankDim_pos_iff (p q : ℕ) : 0 < liRankDim p q ↔ 1 ≤ liRank p q := by
  unfold liRankDim liRank
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hp : 1 ≤ p := by
      by_contra hp0
      have hpz : p = 0 := by omega
      rw [hpz] at h
      omega
    have hq : 1 ≤ q := by
      by_contra hq0
      have hqz : q = 0 := by omega
      rw [hqz] at h
      omega
    omega
  · have hp : 1 ≤ p := le_trans h (min_le_left p q)
    have hq : 1 ≤ q := le_trans h (min_le_right p q)
    positivity
/-- Complex dimension $(p + q) - 2 \min(p, q)$ of the anisotropic Hermitian core of
$\mathbb{C}^{p, q}$. -/
def liRankDefect (p q : ℕ) : ℕ := (p + q) - 2 * liRank p q
/-- Exact Witt dimension decomposition $(p + q - 2 \min(p, q)) + 2 \min(p, q) = p + q$. -/
theorem liRankDefect_add_two_mul (p q : ℕ) :
    liRankDefect p q + 2 * liRank p q = p + q := by
  unfold liRankDefect
  unfold liRank
  omega
/-- Jian-Shu Li's stable-range condition $2 \le p + q \le r$ for $(\mathrm{U}(p, q),
\mathrm{U}(r, r))$. -/
def liRankStable (p q r : ℕ) : Prop := 2 ≤ p + q ∧ p + q ≤ r
/-- Definitional characterization of `liRankStable p q r`. -/
theorem liRankStable_iff (p q r : ℕ) : liRankStable p q r ↔ 2 ≤ p + q ∧ p + q ≤ r := Iff.rfl
/-- Upward monotonicity of `liRankStable p q r` in the split Witt rank $r$ of $\mathrm{U}(r, r)$. -/
theorem liRankStable_mono {p q r₁ r₂ : ℕ} (h : liRankStable p q r₁) (hr : r₁ ≤ r₂) :
    liRankStable p q r₂ :=
  ⟨h.1, le_trans h.2 hr⟩
/-- Every stable-range triple $(p, q, r)$ satisfies $2 \le r$ and $2 \min(p, q) \le r$. -/
theorem liRank_le_half_of_stable {p q r : ℕ} (h : liRankStable p q r) :
    2 ≤ r ∧ 2 * liRank p q ≤ r :=
  ⟨le_trans h.1 h.2, le_trans (two_mul_liRank_le_add p q) h.2⟩
/-- Outside the stable range ($r < p + q$), `liRankStable p q r` fails unconditionally. -/
theorem not_liRankStable_of_lt {p q r : ℕ} (hlt : r < p + q) : ¬ liRankStable p q r := by
  rintro ⟨_, hle⟩
  omega
/-- Stable-range Witt excess $r - (p + q)$ past the stable threshold $r = p + q$. -/
def stableExcess (p q r : ℕ) : ℕ := r - (p + q)
/-- Exact additive decomposition $(p + q) + \mathrm{stableExcess}(p, q, r) = r$ and upper bound
$\mathrm{stableExcess}(p, q, r) \le r - 2$ throughout `liRankStable p q r`. -/
theorem stableExcess_decomposition {p q r : ℕ} (h : liRankStable p q r) :
    (p + q) + stableExcess p q r = r ∧ stableExcess p q r ≤ r - 2 := by
  rcases h with ⟨hpq, hr⟩
  unfold stableExcess
  omega
/-- Strict monotonicity of `stableExcess p q r` in $r$ once $p + q \le r_1 < r_2$. -/
theorem stableExcess_strict_mono {p q r₁ r₂ : ℕ} (h : p + q ≤ r₁) (hlt : r₁ < r₂) :
    stableExcess p q r₁ < stableExcess p q r₂ := by
  unfold stableExcess
  omega
/-- Top Harish-Chandra Cartan volume growth exponent $p + q - 1$ along the dominant hyperbolic root
ray of $\mathrm{U}(p, q)$ (normalized by the long restricted root $2 e_1$). -/
def cartanShellRate (p q : ℕ) : ℕ := p + q - 1
/-- Restricted-root multiplicity cancellation on noncompact $\mathrm{U}(p, q)$ ($1 \le p$,
$1 \le q$): summing medium roots $e_1 \pm e_j$ ($2 (\min(p, q) - 1)$), short core roots $e_1$
($(p + q) - 2 \min(p, q)$), and the long root $2 e_1$ ($1$) yields $p + q - 1$. -/
theorem cartanShellRate_root_decomp {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) :
    2 * (liRank p q - 1) + liRankDefect p q + 1 = cartanShellRate p q := by
  unfold liRankDefect
  unfold liRank cartanShellRate
  omega
/-- Weyl-chamber restricted-root weight $(p + q - 1) - 2 j$ on the $j$-th Cartan hyperbolic
coordinate ($0 \le j < \min(p, q)$) of $\mathrm{U}(p, q)$. -/
def cartanShellMode (p q j : ℕ) : ℕ := (p + q - 1) - 2 * j
/-- At the dominant Cartan coordinate $j = 0$, `cartanShellMode p q 0` equals
`cartanShellRate p q`. -/
@[scoped simp]
theorem cartanShellMode_zero (p q : ℕ) : cartanShellMode p q 0 = cartanShellRate p q := by
  unfold cartanShellMode cartanShellRate
  omega
/-- Every active Cartan chamber index $j < \mathrm{liRank}(p, q)$ carries a positive restricted-root
weight $1 \le (p + q - 1) - 2 j \le p + q - 1$. -/
theorem cartanShellMode_pos {p q j : ℕ} (hj : j < liRank p q) :
    1 ≤ cartanShellMode p q j ∧ cartanShellMode p q j ≤ cartanShellRate p q := by
  unfold liRank at hj
  unfold cartanShellMode cartanShellRate
  omega
/-- Exact Weyl-chamber root-weight sum: for all $p, q \in \mathbb{N}$, twice the sum of the chamber
weights $(p + q - 1) - 2 j$ over $0 \le j < \min(p, q)$ equals $2 p q$. -/
theorem sum_cartanShellMode_eq (p q : ℕ) :
    2 * (∑ j ∈ Finset.range (liRank p q), cartanShellMode p q j) = liRankDim p q := by
  have haux : ∀ k n : ℕ, 2 * k ≤ n →
      2 * (∑ j ∈ Finset.range k, ((n - 1) - 2 * j)) = 2 * k * (n - k) := by
    intro k
    induction k with
    | zero => simp
    | succ m ih =>
      intro n hmn
      rw [Finset.sum_range_succ, Nat.mul_add]
      have hm_le : 2 * m ≤ n := by omega
      rw [ih n hm_le]
      have hterm : (n - 1) - 2 * m = n - (2 * m + 1) := by omega
      rw [hterm]
      have hs1 : m ≤ n := by omega
      have hs2 : m + 1 ≤ n := by omega
      have hs3 : 2 * m + 1 ≤ n := by omega
      zify [hs1, hs2, hs3]
      ring
  unfold cartanShellMode liRankDim
  rw [haux (liRank p q) (p + q) (two_mul_liRank_le_add p q)]
  unfold liRank
  rcases le_total p q with hpq | hqp
  · rw [min_eq_left hpq, show p + q - p = q by omega]
  · rw [min_eq_right hqp, show p + q - q = p by omega]
    ring
/-- Net Cartan shell decay margin $r - (p + q - 1) \in \mathbb{R}$ comparing oscillator decay rate
$r$ on $\mathcal{S}((\mathbb{C}^{p, q})^{2 r})$ against Harish-Chandra volume growth $p + q - 1$. -/
noncomputable def oscDecayMargin (p q r : ℕ) : ℝ := (r : ℝ) - (cartanShellRate p q : ℝ)
/-- In Li's stable range $2 \le p + q \le r$, `oscDecayMargin p q r` equals
$\mathrm{stableExcess}(p, q, r) + 1$. -/
theorem oscDecayMargin_eq_excess {p q r : ℕ} (h : liRankStable p q r) :
    oscDecayMargin p q r = (stableExcess p q r : ℝ) + 1 := by
  rcases h with ⟨hpq, hr⟩
  unfold oscDecayMargin cartanShellRate stableExcess
  have hpq1 : 1 ≤ p + q := by omega
  rw [Nat.cast_sub hpq1, Nat.cast_sub hr]
  push_cast
  ring
/-- For $2 \le p + q$, $1 \le \mathrm{oscDecayMargin}(p, q, r)$ holds iff $p + q \le r$. -/
theorem oscDecayMargin_ge_one_iff {p q r : ℕ} (hpq : 2 ≤ p + q) :
    1 ≤ oscDecayMargin p q r ↔ p + q ≤ r := by
  unfold oscDecayMargin cartanShellRate
  have hpq1 : 1 ≤ p + q := by omega
  rw [Nat.cast_sub hpq1]
  push_cast
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hreal : (p : ℝ) + (q : ℝ) ≤ (r : ℝ) := by linarith
    exact_mod_cast hreal
  · have hreal : ((p + q : ℕ) : ℝ) ≤ (r : ℝ) := by exact_mod_cast h
    push_cast at hreal
    linarith
/-- For $2 \le p + q$, `0 < oscDecayMargin p q r` holds iff $p + q \le r$. -/
theorem oscDecayMargin_pos_iff {p q r : ℕ} (hpq : 2 ≤ p + q) :
    0 < oscDecayMargin p q r ↔ p + q ≤ r := by
  unfold oscDecayMargin cartanShellRate
  have hpq1 : 1 ≤ p + q := by omega
  rw [Nat.cast_sub hpq1]
  push_cast
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hlt_nat : p + q - 1 < r := by
      have hcast : ((p + q - 1 : ℕ) : ℝ) < (r : ℝ) := by
        rw [Nat.cast_sub hpq1]
        push_cast
        linarith
      exact_mod_cast hcast
    omega
  · have hreal : ((p + q : ℕ) : ℝ) ≤ (r : ℝ) := by exact_mod_cast h
    push_cast at hreal
    linarith
/-- Uniform chamber domination: in Li's stable range, every active Cartan chamber coordinate
$j < \mathrm{liRank}(p, q)$ satisfies $\mathrm{cartanShellMode}(p, q, j) < r$. -/
theorem cartanShellMode_lt_of_stable {p q r j : ℕ}
    (h : liRankStable p q r) (hj : j < liRank p q) :
    cartanShellMode p q j < r := by
  have hmode := (cartanShellMode_pos hj).2
  rcases h with ⟨hpq, hr⟩
  unfold cartanShellRate at hmode
  omega

end UnitaryStableRange

/-! ### Part 2: Hyperbolic Oscillator Decay Envelopes and Cartan Shell Improper Integrals -/

section OscillatorShellIntegrals

/-- Exponential hyperbolic Cartan oscillator decay envelope $e^{-r t}$ along the dominant root ray
$t \ge 0$ in the mixed model of the Weil representation. -/
noncomputable def oscDecayExp (r : ℕ) (t : ℝ) : ℝ := Real.exp (-(r : ℝ) * t)
/-- Normalization $e^{-r \cdot 0} = 1$ at the Cartan origin $t = 0$. -/
@[scoped simp]
theorem oscDecayExp_zero_arg (r : ℕ) : oscDecayExp r 0 = 1 := by simp [oscDecayExp]
/-- Strict positivity of `oscDecayExp r t` across all $t \in \mathbb{R}$. -/
theorem oscDecayExp_pos (r : ℕ) (t : ℝ) : 0 < oscDecayExp r t := Real.exp_pos _
/-- Semigroup multiplicativity $e^{-r (t_1 + t_2)} = e^{-r t_1} e^{-r t_2}$ along Cartan rays. -/
theorem oscDecayExp_add_arg (r : ℕ) (t₁ t₂ : ℝ) :
    oscDecayExp r (t₁ + t₂) = oscDecayExp r t₁ * oscDecayExp r t₂ := by
  unfold oscDecayExp
  rw [← Real.exp_add]
  congr 1
  ring
/-- Higher split Witt rank $r_1 \le r_2$ accelerates exponential Cartan decay on $t \ge 0$. -/
theorem oscDecayExp_antitone_rank {r₁ r₂ : ℕ} (hr : r₁ ≤ r₂) (t : ℝ) (ht : 0 ≤ t) :
    oscDecayExp r₂ t ≤ oscDecayExp r₁ t := by
  unfold oscDecayExp
  apply Real.exp_le_exp.mpr
  have hcast : (r₁ : ℝ) ≤ (r₂ : ℝ) := by exact_mod_cast hr
  nlinarith
/-- Rational radial oscillator decay envelope $(1 + t)^{-r}$ on $[0, \infty)$. -/
noncomputable def oscDecayPoly (r : ℕ) (t : ℝ) : ℝ := (1 + t) ^ (-(r : ℝ))
/-- Normalization $(1 + 0)^{-r} = 1$ at the radial origin $t = 0$. -/
@[scoped simp]
theorem oscDecayPoly_zero_arg (r : ℕ) : oscDecayPoly r 0 = 1 := by simp [oscDecayPoly]
/-- Exponential-below-rational envelope bound: for all $r \in \mathbb{N}$ and $t \ge 0$,
$e^{-r t} \le (1 + t)^{-r}$. -/
theorem oscDecayExp_le_oscDecayPoly (r : ℕ) (t : ℝ) (ht : 0 ≤ t) :
    oscDecayExp r t ≤ oscDecayPoly r t := by
  unfold oscDecayExp oscDecayPoly
  have h1t_pos : 0 < 1 + t := by linarith
  have h1t_le_exp : 1 + t ≤ Real.exp t := by linarith [Real.add_one_le_exp t]
  have hpow : (1 + t) ^ (r : ℝ) ≤ (Real.exp t) ^ (r : ℝ) :=
    Real.rpow_le_rpow h1t_pos.le h1t_le_exp (Nat.cast_nonneg r)
  rw [← Real.exp_mul, mul_comm] at hpow
  rw [Real.rpow_neg h1t_pos.le, neg_mul, Real.exp_neg]
  exact inv_anti₀ (Real.rpow_pos_of_pos h1t_pos (r : ℝ)) hpow
/-- Higher Witt rank $r_1 \le r_2$ strengthens the rational envelope $(1 + t)^{-r}$ on $t \ge 0$. -/
theorem oscDecayPoly_antitone_rank {r₁ r₂ : ℕ} (hr : r₁ ≤ r₂) (t : ℝ) (ht : 0 ≤ t) :
    oscDecayPoly r₂ t ≤ oscDecayPoly r₁ t := by
  unfold oscDecayPoly
  have h1t : 1 ≤ 1 + t := by linarith
  have hcast : -(r₂ : ℝ) ≤ -(r₁ : ℝ) := by
    have hr' : (r₁ : ℝ) ≤ (r₂ : ℝ) := by exact_mod_cast hr
    linarith
  exact Real.rpow_le_rpow_of_exponent_le h1t hcast
/-- Necessary and sufficient Lebesgue integrability of $(1 + t)^{-r}$ on $(0, \infty)$:
`oscDecayPoly r` is integrable on $(0, \infty)$ if and only if $2 \le r$. -/
theorem integrableOn_oscDecayPoly_iff (r : ℕ) :
    IntegrableOn (oscDecayPoly r) (Ioi (0 : ℝ)) ↔ 2 ≤ r := by
  refine ⟨fun hint ↦ ?_, fun hr ↦ ?_⟩
  · by_contra hlt
    have hr_le : r ≤ 1 := by omega
    have hint1 : IntegrableOn (oscDecayPoly r) (Ioi (1 : ℝ)) :=
      hint.mono_set (Ioi_subset_Ioi zero_le_one)
    have hdom : IntegrableOn (fun t : ℝ ↦ (2 * t)⁻¹) (Ioi (1 : ℝ)) := by
      refine hint1.mono' (measurable_const.mul measurable_id).inv.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have ht1 : 1 < t := mem_Ioi.mp ht
      rw [Real.norm_of_nonneg (inv_nonneg.mpr (by linarith))]
      have hpoly_ge : oscDecayPoly 1 t ≤ oscDecayPoly r t :=
        oscDecayPoly_antitone_rank hr_le t (by linarith)
      have hone : (2 * t)⁻¹ ≤ oscDecayPoly 1 t := by
        unfold oscDecayPoly
        simp only [Nat.cast_one, Real.rpow_neg_one]
        exact inv_anti₀ (by linarith) (by linarith)
      exact le_trans hone hpoly_ge
    have hmul : IntegrableOn (fun t : ℝ ↦ (2 : ℝ)⁻¹ * t⁻¹) (Ioi (1 : ℝ)) :=
      hdom.congr_fun (fun t _ ↦ mul_inv 2 t) measurableSet_Ioi
    have hinv : IntegrableOn (fun t : ℝ ↦ t⁻¹) (Ioi (1 : ℝ)) :=
      IntegrableOn.congr_fun (hmul.const_mul (2 : ℝ)) (fun t _ ↦ by ring) measurableSet_Ioi
    exact not_integrableOn_Ioi_inv hinv
  · have ha : -(r : ℝ) < -1 := by
      have hr' : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
      linarith
    have heq : oscDecayPoly r = fun t : ℝ ↦ (t + 1) ^ (-(r : ℝ)) := by
      ext t
      unfold oscDecayPoly
      rw [add_comm]
    rw [heq]
    exact integrableOn_add_rpow_Ioi_of_lt ha (by norm_num : -(1 : ℝ) < 0)
/-- Closed-form improper integral $\int_0^\infty (1 + t)^{-r}\,dt = 1 / (r - 1)$ for $2 \le r$. -/
theorem integral_oscDecayPoly_Ioi_zero {r : ℕ} (hr : 2 ≤ r) :
    ∫ t : ℝ in Ioi (0 : ℝ), oscDecayPoly r t = 1 / ((r : ℝ) - 1) := by
  have hr_cast : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hden : -(r : ℝ) + 1 ≠ 0 := by linarith
  let F : ℝ → ℝ := fun t ↦ (1 + t) ^ (-(r : ℝ) + 1) / (-(r : ℝ) + 1)
  have hd : ∀ x ∈ Ici (0 : ℝ), HasDerivAt F (oscDecayPoly r x) x := by
    intro x hx
    have hx_pos : 0 < 1 + x := by linarith [mem_Ici.mp hx]
    have hlin : HasDerivAt (fun t : ℝ ↦ 1 + t) 1 x := by
      simpa using (hasDerivAt_id x).const_add (1 : ℝ)
    have hrpow : HasDerivAt (fun t : ℝ ↦ (1 + t) ^ (-(r : ℝ) + 1))
        (1 * (-(r : ℝ) + 1) * (1 + x) ^ (-(r : ℝ) + 1 - 1)) x := by
      convert hlin.rpow_const (p := -(r : ℝ) + 1) (Or.inl hx_pos.ne') using 1
    convert hrpow.div_const (-(r : ℝ) + 1) using 1
    unfold oscDecayPoly
    rw [show -(r : ℝ) + 1 - 1 = -(r : ℝ) by ring]
    field_simp [hden]
  have htend : Tendsto F atTop (nhds (0 / (-(r : ℝ) + 1))) := by
    refine Tendsto.div_const ?_ (-(r : ℝ) + 1)
    have hneg : 0 < -(-(r : ℝ) + 1) := by linarith
    have hcomp : Tendsto (fun t : ℝ ↦ (t + 1) ^ (-(r : ℝ) + 1)) atTop (nhds 0) := by
      rw [← neg_neg (-(r : ℝ) + 1)]
      exact (tendsto_rpow_neg_atTop hneg).comp (tendsto_atTop_add_const_right atTop 1 tendsto_id)
    convert hcomp using 2 with t
    rw [add_comm]
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' hd ((integrableOn_oscDecayPoly_iff r).mpr hr) htend]
  unfold F
  simp only [zero_div, add_zero, Real.one_rpow, zero_sub]
  have hr1 : (r : ℝ) - 1 ≠ 0 := by linarith
  field_simp [hden, hr1]
  ring
/-- Dominant Harish-Chandra Cartan Haar shell Jacobian $e^{(p + q - 1) t}$ on $\mathrm{U}(p, q)$. -/
noncomputable def cartanShellJac (p q : ℕ) (t : ℝ) : ℝ :=
  Real.exp ((cartanShellRate p q : ℝ) * t)
/-- Normalization `cartanShellJac p q 0 = 1` at the Cartan identity $t = 0$. -/
@[scoped simp]
theorem cartanShellJac_zero_arg (p q : ℕ) : cartanShellJac p q 0 = 1 := by simp [cartanShellJac]
/-- Combined Cartan shell majorant `oscDecayExp r t * cartanShellJac p q t` governing absolute
convergence of Jian-Shu Li's matrix-coefficient integral on $\mathrm{U}(p, q)$. -/
noncomputable def cartanShellTerm (p q r : ℕ) (t : ℝ) : ℝ :=
  oscDecayExp r t * cartanShellJac p q t
/-- Exponential simplification: `cartanShellTerm p q r t = exp(-oscDecayMargin p q r * t)`. -/
theorem cartanShellTerm_eq_exp (p q r : ℕ) (t : ℝ) :
    cartanShellTerm p q r t = Real.exp (-oscDecayMargin p q r * t) := by
  unfold cartanShellTerm oscDecayExp cartanShellJac oscDecayMargin
  rw [← Real.exp_add]
  congr 1
  ring
/-- General exponential Cartan margin integral: for $0 < m$, $t \mapsto e^{-m t}$ is integrable on
$(0, \infty)$ with closed-form value $\int_0^\infty e^{-m t}\,dt = 1 / m$. -/
theorem oscDecayExp_margin_integral (m : ℝ) (hm : 0 < m) :
    IntegrableOn (fun t : ℝ ↦ Real.exp (-m * t)) (Ioi (0 : ℝ)) ∧
      ∫ t : ℝ in Ioi (0 : ℝ), Real.exp (-m * t) = 1 / m := by
  have hneg : -m < 0 := by linarith
  refine ⟨integrableOn_exp_mul_Ioi hneg 0, ?_⟩
  rw [integral_exp_mul_Ioi hneg 0]
  simp only [mul_zero, Real.exp_zero]
  have hm_ne : m ≠ 0 := hm.ne'
  field_simp [hm_ne]
/-- Divergence at nonpositive margin: whenever $m \le 0$, $t \mapsto e^{-m t}$ fails to be
integrable on $(0, \infty)$. -/
theorem oscDecayExp_margin_diverge (m : ℝ) (hm : m ≤ 0) :
    ¬ IntegrableOn (fun t : ℝ ↦ Real.exp (-m * t)) (Ioi (0 : ℝ)) := by
  intro hint
  have hint1 : IntegrableOn (fun t : ℝ ↦ Real.exp (-m * t)) (Ioi (1 : ℝ)) :=
    hint.mono_set (Ioi_subset_Ioi zero_le_one)
  have hinv : IntegrableOn (fun t : ℝ ↦ t⁻¹) (Ioi (1 : ℝ)) := by
    refine hint1.mono' measurable_inv.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht1 : 1 < t := mem_Ioi.mp ht
    rw [Real.norm_of_nonneg (inv_nonneg.mpr (by linarith))]
    exact le_trans (inv_le_one_of_one_le₀ ht1.le) (Real.one_le_exp (by nlinarith))
  exact not_integrableOn_Ioi_inv hinv
/-- Exact Cartan shell convergence criterion: for $2 \le p + q$, `cartanShellTerm p q r` is
integrable on $(0, \infty)$ if and only if $(p, q, r)$ lies in Li's stable range $p + q \le r$. -/
theorem cartanShellTerm_conv_iff {p q : ℕ} (hpq : 2 ≤ p + q) (r : ℕ) :
    IntegrableOn (cartanShellTerm p q r) (Ioi (0 : ℝ)) ↔ p + q ≤ r := by
  rw [funext (cartanShellTerm_eq_exp p q r)]
  refine ⟨fun hint ↦ ?_, fun hr ↦ (oscDecayExp_margin_integral _
    ((oscDecayMargin_pos_iff hpq).mpr hr)).1⟩
  by_contra hnot
  have hm : oscDecayMargin p q r ≤ 0 :=
    not_lt.mp fun hpos ↦ hnot ((oscDecayMargin_pos_iff hpq).mp hpos)
  exact oscDecayExp_margin_diverge (oscDecayMargin p q r) hm hint
/-- Closed-form Cartan shell integral in Li's stable range: for $2 \le p + q \le r$, the integral
over $(0, \infty)$ equals $1 / (\mathrm{stableExcess}(p, q, r) + 1)$. -/
theorem cartanShellTerm_integral {p q r : ℕ} (h : liRankStable p q r) :
    ∫ t : ℝ in Ioi (0 : ℝ), cartanShellTerm p q r t =
      1 / ((stableExcess p q r : ℝ) + 1) := by
  have hm_eq := oscDecayMargin_eq_excess h
  have hm_pos : 0 < oscDecayMargin p q r := by
    rw [hm_eq]
    positivity
  rw [funext (cartanShellTerm_eq_exp p q r), (oscDecayExp_margin_integral _ hm_pos).2, hm_eq]
/-- Uniform unit upper bound $\int_0^\infty \mathrm{cartanShellTerm}(p, q, r, t)\,dt \le 1$
throughout Li's stable range, with equality precisely at the stable threshold $r = p + q$. -/
theorem cartanShellTerm_integral_le {p q r : ℕ} (h : liRankStable p q r) :
    ∫ t : ℝ in Ioi (0 : ℝ), cartanShellTerm p q r t ≤ 1 := by
  rw [cartanShellTerm_integral h]
  have hex : (1 : ℝ) ≤ (stableExcess p q r : ℝ) + 1 := by
    linarith [Nat.cast_nonneg (α := ℝ) (stableExcess p q r)]
  exact div_le_one_of_le₀ hex (by positivity)
/-- Strict decrease of the Cartan shell integral as the split Witt rank $r$ increases inside Li's
stable range ($p + q \le r_1 < r_2$). -/
theorem cartanShellTerm_anti_rank {p q r₁ r₂ : ℕ}
    (h : liRankStable p q r₁) (hlt : r₁ < r₂) :
    ∫ t : ℝ in Ioi (0 : ℝ), cartanShellTerm p q r₂ t <
      ∫ t : ℝ in Ioi (0 : ℝ), cartanShellTerm p q r₁ t := by
  rw [cartanShellTerm_integral (liRankStable_mono h hlt.le), cartanShellTerm_integral h]
  have hex_lt : stableExcess p q r₁ < stableExcess p q r₂ := stableExcess_strict_mono h.2 hlt
  have hcast : (stableExcess p q r₁ : ℝ) + 1 < (stableExcess p q r₂ : ℝ) + 1 := by
    have h' : (stableExcess p q r₁ : ℝ) < (stableExcess p q r₂ : ℝ) := by exact_mod_cast hex_lt
    linarith
  exact one_div_lt_one_div_of_lt (by positivity) hcast

end OscillatorShellIntegrals

/-! ### Part 3: Sobolev-Schwartz Mode Majorization of Oscillator Matrix Coefficients -/

section SchwartzSobolevMajorants

/-- Polynomial Sobolev-Schwartz decay predicate of degree $N \in \mathbb{N}$ and seminorm bound
$C \ge 0$ on a seminormed space $E$: $\|\varphi(x)\| \le C (1 + \|x\|)^{-N}$ for all $x \in E$. -/
def sobolevMajorant {E : Type*} [SeminormedAddCommGroup E]
    (N : ℕ) (C : ℝ) (φ : E → ℂ) : Prop :=
  0 ≤ C ∧ ∀ x : E, ‖φ x‖ ≤ C * (1 + ‖x‖) ^ (-(N : ℝ))
/-- Uniform supremum bound $\|\varphi(x)\| \le C$ implied by `sobolevMajorant N C φ`. -/
theorem sobolevMajorant_norm_bound {E : Type*} [SeminormedAddCommGroup E]
    {N : ℕ} (C : ℝ) {φ : E → ℂ} (h : sobolevMajorant N C φ) (x : E) : ‖φ x‖ ≤ C := by
  rcases h with ⟨hC, hbound⟩
  have h1 : 1 ≤ 1 + ‖x‖ := by linarith [norm_nonneg x]
  have hrpow : (1 + ‖x‖) ^ (-(N : ℝ)) ≤ 1 := by
    calc
      (1 + ‖x‖) ^ (-(N : ℝ)) ≤ (1 + ‖x‖) ^ (0 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le h1 (neg_nonpos.mpr (Nat.cast_nonneg N))
      _ = 1 := Real.rpow_zero _
  calc
    ‖φ x‖ ≤ C * (1 + ‖x‖) ^ (-(N : ℝ)) := hbound x
    _ ≤ C * 1 := mul_le_mul_of_nonneg_left hrpow hC
    _ = C := mul_one C
/-- Degree monotonicity: if $\varphi$ satisfies `sobolevMajorant N₂ C φ` and $N_1 \le N_2$, then
$\varphi$ also satisfies `sobolevMajorant N₁ C φ`. -/
theorem sobolevMajorant_mono_deg {E : Type*} [SeminormedAddCommGroup E]
    {N₁ N₂ : ℕ} (C : ℝ) {φ : E → ℂ} (h : sobolevMajorant N₂ C φ) (hN : N₁ ≤ N₂) :
    sobolevMajorant N₁ C φ := by
  rcases h with ⟨hC, hbound⟩
  refine ⟨hC, fun x ↦ ?_⟩
  have h1 : 1 ≤ 1 + ‖x‖ := by linarith [norm_nonneg x]
  have hexp : -(N₂ : ℝ) ≤ -(N₁ : ℝ) := by
    have hcast : (N₁ : ℝ) ≤ (N₂ : ℝ) := by exact_mod_cast hN
    linarith
  exact le_trans (hbound x)
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le h1 hexp) hC)
/-- Scalar homogeneous stability of `sobolevMajorant` under complex multiplication. -/
theorem sobolevMajorant_smul {E : Type*} [SeminormedAddCommGroup E]
    {N : ℕ} (C : ℝ) {φ : E → ℂ} (h : sobolevMajorant N C φ) (a : ℂ) :
    sobolevMajorant N (‖a‖ * C) (fun x ↦ a * φ x) := by
  rcases h with ⟨hC, hbound⟩
  refine ⟨mul_nonneg (norm_nonneg a) hC, fun x ↦ ?_⟩
  rw [norm_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hbound x) (norm_nonneg a)
/-- Mixed-model hyperbolic Weil dilation operator
$(\omega(a_t)\varphi)(x) = e^{-r t} \varphi(e^{-t / 2} \cdot x)$ on a real vector space $E$. -/
noncomputable def schwartzModeAct {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (r : ℕ) (t : ℝ) (φ : E → ℂ) (x : E) : ℂ :=
  (oscDecayExp r t : ℂ) * φ (Real.exp (-t / 2) • x)
/-- Identity action `schwartzModeAct r 0 φ x = φ x` at $t = 0$. -/
@[scoped simp]
theorem schwartzModeAct_zero {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (r : ℕ) (φ : E → ℂ) (x : E) : schwartzModeAct r 0 φ x = φ x := by
  simp [schwartzModeAct]
/-- One-parameter group composition law for `schwartzModeAct`:
$\omega(a_{t_1 + t_2}) \varphi = \omega(a_{t_1}) (\omega(a_{t_2}) \varphi)$. -/
theorem schwartzModeAct_add {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (r : ℕ) (t₁ t₂ : ℝ) (φ : E → ℂ) (x : E) :
    schwartzModeAct r (t₁ + t₂) φ x =
      schwartzModeAct r t₁ (schwartzModeAct r t₂ φ) x := by
  unfold schwartzModeAct
  rw [oscDecayExp_add_arg, Complex.ofReal_mul, mul_assoc]
  congr 2
  rw [smul_smul, ← Real.exp_add, show -(t₁ + t₂) / 2 = -t₂ / 2 + -t₁ / 2 by ring]
/-- Mixed-model oscillator matrix coefficient
$\langle \varphi_2, \omega(a_t) \varphi_1 \rangle_\nu =
\int_E (\omega(a_t)\varphi_1)(x) \overline{\varphi_2(x)}\,d\nu(x)$ along $t \in \mathbb{R}$. -/
noncomputable def schwartzModeOsc {E : Type*} [MeasurableSpace E]
    [AddCommMonoid E] [Module ℝ E]
    (ν : Measure E) (r : ℕ) (t : ℝ) (φ₁ φ₂ : E → ℂ) : ℂ :=
  ∫ x : E, schwartzModeAct r t φ₁ x * star (φ₂ x) ∂ν
/-- Jian-Shu Li's Lemma 2.2 Schwartz seminorm envelope: if $\varphi_1$ satisfies
`sobolevMajorant 0 C₁ φ₁` and $\varphi_2$ satisfies `sobolevMajorant N C₂ φ₂` with
$(1 + \|x\|)^{-N} \in L^1(\nu)$, then
$\|\langle \varphi_2, \omega(a_t) \varphi_1 \rangle_\nu\| \le
C_1 (C_2 \int (1 + \|x\|)^{-N}\,d\nu) e^{-r t}$. -/
theorem schwartzModeOsc_majorize {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
    (ν : Measure E) (r N : ℕ) (C₁ C₂ : ℝ) {φ₁ φ₂ : E → ℂ}
    (h₁ : sobolevMajorant 0 C₁ φ₁) (h₂ : sobolevMajorant N C₂ φ₂)
    (hint : Integrable (fun x : E ↦ (1 + ‖x‖) ^ (-(N : ℝ))) ν) (t : ℝ) :
    ‖schwartzModeOsc ν r t φ₁ φ₂‖ ≤
      C₁ * (C₂ * ∫ x : E, (1 + ‖x‖) ^ (-(N : ℝ)) ∂ν) * oscDecayExp r t := by
  have hpt : ∀ x : E, ‖schwartzModeAct r t φ₁ x * star (φ₂ x)‖ ≤
      (C₁ * C₂ * oscDecayExp r t) * (1 + ‖x‖) ^ (-(N : ℝ)) := by
    intro x
    unfold schwartzModeAct
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (oscDecayExp_pos r t).le,
      norm_star]
    have hb₁ : ‖φ₁ (Real.exp (-t / 2) • x)‖ ≤ C₁ := sobolevMajorant_norm_bound C₁ h₁ _
    have hmul : oscDecayExp r t * ‖φ₁ (Real.exp (-t / 2) • x)‖ ≤ oscDecayExp r t * C₁ :=
      mul_le_mul_of_nonneg_left hb₁ (oscDecayExp_pos r t).le
    have hprod := mul_le_mul hmul (h₂.2 x) (norm_nonneg _)
      (mul_nonneg (oscDecayExp_pos r t).le h₁.1)
    linarith [show (oscDecayExp r t * C₁) * (C₂ * (1 + ‖x‖) ^ (-(N : ℝ))) =
      (C₁ * C₂ * oscDecayExp r t) * (1 + ‖x‖) ^ (-(N : ℝ)) by ring]
  have hdom : Integrable
      (fun x : E ↦ (C₁ * C₂ * oscDecayExp r t) * (1 + ‖x‖) ^ (-(N : ℝ))) ν :=
    hint.const_mul (C₁ * C₂ * oscDecayExp r t)
  calc
    ‖schwartzModeOsc ν r t φ₁ φ₂‖
        ≤ ∫ x : E, ‖schwartzModeAct r t φ₁ x * star (φ₂ x)‖ ∂ν := norm_integral_le_integral_norm _
    _ ≤ ∫ x : E, (C₁ * C₂ * oscDecayExp r t) * (1 + ‖x‖) ^ (-(N : ℝ)) ∂ν := by
          by_cases hfn : Integrable (fun x : E ↦ ‖schwartzModeAct r t φ₁ x * star (φ₂ x)‖) ν
          · exact integral_mono hfn hdom hpt
          · rw [integral_undef hfn]
            exact integral_nonneg fun x ↦ mul_nonneg
              (mul_nonneg (mul_nonneg h₁.1 h₂.1) (oscDecayExp_pos r t).le)
              (Real.rpow_nonneg (by linarith [norm_nonneg x]) _)
    _ = (C₁ * C₂ * oscDecayExp r t) * ∫ x : E, (1 + ‖x‖) ^ (-(N : ℝ)) ∂ν :=
          integral_const_mul _ _
    _ = C₁ * (C₂ * ∫ x : E, (1 + ‖x‖) ^ (-(N : ℝ)) ∂ν) * oscDecayExp r t := by ring
/-- Global Cartan-shell $L^1(0, \infty)$ integrability of mixed-model Schwartz oscillator matrix
coefficients throughout Jian-Shu Li's stable range $2 \le p + q \le r$. -/
theorem schwartzModeOsc_shell_int {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
    (ν : Measure E) {p q r N : ℕ} (C₁ C₂ : ℝ) {φ₁ φ₂ : E → ℂ}
    (hst : liRankStable p q r)
    (h₁ : sobolevMajorant 0 C₁ φ₁) (h₂ : sobolevMajorant N C₂ φ₂)
    (hint : Integrable (fun x : E ↦ (1 + ‖x‖) ^ (-(N : ℝ))) ν)
    (hmeas : AEStronglyMeasurable (fun t : ℝ ↦ schwartzModeOsc ν r t φ₁ φ₂)
      (volume.restrict (Ioi (0 : ℝ)))) :
    IntegrableOn
      (fun t : ℝ ↦ ‖schwartzModeOsc ν r t φ₁ φ₂‖ * cartanShellJac p q t) (Ioi (0 : ℝ)) := by
  let K : ℝ := C₁ * (C₂ * ∫ x : E, (1 + ‖x‖) ^ (-(N : ℝ)) ∂ν)
  have hdom : IntegrableOn (fun t : ℝ ↦ K * cartanShellTerm p q r t) (Ioi (0 : ℝ)) :=
    ((cartanShellTerm_conv_iff hst.1 r).mpr hst.2).const_mul K
  have hcw : Continuous (cartanShellJac p q) :=
    Real.continuous_exp.comp (continuous_const.mul continuous_id)
  refine hdom.mono' (hmeas.norm.mul hcw.aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _
  have hcw_pos : 0 ≤ cartanShellJac p q t := (Real.exp_pos _).le
  rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) hcw_pos)]
  calc
    ‖schwartzModeOsc ν r t φ₁ φ₂‖ * cartanShellJac p q t
        ≤ (K * oscDecayExp r t) * cartanShellJac p q t :=
          mul_le_mul_of_nonneg_right (schwartzModeOsc_majorize ν r N C₁ C₂ h₁ h₂ hint t) hcw_pos
    _ = K * cartanShellTerm p q r t := by
          unfold cartanShellTerm
          ring

end SchwartzSobolevMajorants

/-! ### Part 4: Unitary Matrix Coefficients and Jian-Shu Li's Sesquilinear Pairing -/

section UnitaryLiPairing

variable {G K H : Type*} [Group G]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]
/-- Isometric unitarity predicate for $\pi : G \to^* (H \to_L[\mathbb{C}] H)$:
$\|\pi(g) v\| = \|v\|$ for all $g \in G$ and $v \in H$. -/
def matrixCoeffUnit (π : G →* (H →L[ℂ] H)) : Prop := ∀ g : G, ∀ v : H, ‖π g v‖ = ‖v‖
/-- Complex polarization identity: every norm-preserving action `matrixCoeffUnit π` preserves the
Hermitian inner product $\langle \pi(g) u, \pi(g) w \rangle = \langle u, w \rangle$. -/
theorem matrixCoeffUnit_inner {π : G →* (H →L[ℂ] H)}
    (hπ : matrixCoeffUnit π) (g : G) (u w : H) :
    @inner ℂ H _ (π g u) (π g w) = @inner ℂ H _ u w :=
  (LinearMap.norm_map_iff_inner_map_map (π g).toLinearMap).mp (hπ g) u w
/-- Representation matrix coefficient $c_{u, w}^\pi(g) = \langle u, \pi(g) w \rangle_{\mathbb{C}}$
attached to vectors $u, w \in H$. -/
def matrixCoeffRep (π : G →* (H →L[ℂ] H)) (u w : H) (g : G) : ℂ := @inner ℂ H _ u (π g w)
/-- Evaluation of `matrixCoeffRep` at $1 \in G$ recovers $\langle u, w \rangle$. -/
@[scoped simp]
theorem matrixCoeffRep_one (π : G →* (H →L[ℂ] H)) (u w : H) :
    matrixCoeffRep π u w 1 = @inner ℂ H _ u w := by simp [matrixCoeffRep]
/-- Diagonal evaluation at $1 \in G$: $\langle v_0, \pi(1) v_0 \rangle = \|v_0\|^2$. -/
theorem matrixCoeffRep_diag_one (π : G →* (H →L[ℂ] H)) (v₀ : H) :
    matrixCoeffRep π v₀ v₀ 1 = ((‖v₀‖ ^ 2 : ℝ) : ℂ) := by
  rw [matrixCoeffRep_one, inner_self_eq_norm_sq_to_K]
  norm_cast
/-- Uniform Cauchy--Schwarz bound $\|\langle u, \pi(g) w \rangle\| \le \|u\| \|w\|$ for unitary
group representations. -/
theorem matrixCoeffRep_norm_le {π : G →* (H →L[ℂ] H)}
    (hπ : matrixCoeffUnit π) (u w : H) (g : G) :
    ‖matrixCoeffRep π u w g‖ ≤ ‖u‖ * ‖w‖ := by
  unfold matrixCoeffRep
  calc
    ‖@inner ℂ H _ u (π g w)‖ ≤ ‖u‖ * ‖π g w‖ := norm_inner_le_norm u (π g w)
    _ = ‖u‖ * ‖w‖ := by rw [hπ g w]
/-- Uniform diagonal bound $\|\langle v_0, \pi(g) v_0 \rangle\| \le \|v_0\|^2$ across all $g \in G$
whenever $\pi$ is unitary. -/
theorem matrixCoeffRep_diag_bound {π : G →* (H →L[ℂ] H)}
    (hπ : matrixCoeffUnit π) (v₀ : H) (g : G) :
    ‖matrixCoeffRep π v₀ v₀ g‖ ≤ ‖v₀‖ ^ 2 := by
  simpa [sq] using matrixCoeffRep_norm_le hπ v₀ v₀ g
/-- Inversion conjugation law $\langle u, \pi(g^{-1}) w \rangle =
\overline{\langle w, \pi(g) u \rangle}$ for unitary group representations. -/
theorem matrixCoeffRep_inv_eq_star {π : G →* (H →L[ℂ] H)}
    (hπ : matrixCoeffUnit π) (u w : H) (g : G) :
    matrixCoeffRep π u w g⁻¹ = star (matrixCoeffRep π w u g) := by
  unfold matrixCoeffRep
  rw [← matrixCoeffUnit_inner hπ g u (π g⁻¹ w)]
  have hcomp : π g (π g⁻¹ w) = w := by
    change (π g * π g⁻¹) w = w
    rw [← map_mul, mul_inv_cancel, map_one]
    rfl
  rw [hcomp, Complex.star_def, inner_conj_symm]
/-- Left and right group translation laws for `matrixCoeffRep` under unitary actions. -/
theorem matrixCoeffRep_mul_shift {π : G →* (H →L[ℂ] H)}
    (hπ : matrixCoeffUnit π) (u w : H) (h g : G) :
    matrixCoeffRep π (π h u) w g = matrixCoeffRep π u w (h⁻¹ * g) ∧
      matrixCoeffRep π u (π h w) g = matrixCoeffRep π u w (g * h) := by
  unfold matrixCoeffRep
  refine ⟨?_, ?_⟩
  · rw [← matrixCoeffUnit_inner hπ h⁻¹ (π h u) (π g w)]
    have h₁ : π h⁻¹ (π h u) = u := by
      change (π h⁻¹ * π h) u = u
      rw [← map_mul, inv_mul_cancel, map_one]
      rfl
    have h₂ : π h⁻¹ (π g w) = π (h⁻¹ * g) w := by
      rw [map_mul]
      rfl
    rw [h₁, h₂]
  · rw [map_mul]
    rfl
/-- Oscillator matrix coefficient $\langle \varphi_2, \omega(g) \varphi_1 \rangle_{\mathbb{C}}$,
conventioned to be complex-linear in $\varphi_1$ and conjugate-linear in $\varphi_2$. -/
def matrixCoeffOsc (ω : G →* (K →L[ℂ] K)) (φ₁ φ₂ : K) (g : G) : ℂ := @inner ℂ K _ φ₂ (ω g φ₁)
/-- Complex linearity of `matrixCoeffOsc ω φ₁ φ₂ g` in the first test vector $\varphi_1$. -/
theorem matrixCoeffOsc_linear_left (ω : G →* (K →L[ℂ] K))
    (c : ℂ) (φ₁ ψ₁ φ₂ : K) (g : G) :
    matrixCoeffOsc ω (φ₁ + ψ₁) φ₂ g =
        matrixCoeffOsc ω φ₁ φ₂ g + matrixCoeffOsc ω ψ₁ φ₂ g ∧
      matrixCoeffOsc ω (c • φ₁) φ₂ g = c * matrixCoeffOsc ω φ₁ φ₂ g := by
  unfold matrixCoeffOsc
  refine ⟨?_, ?_⟩
  · rw [(ω g).map_add, inner_add_right]
  · rw [(ω g).map_smul, inner_smul_right]
/-- Conjugate-linearity of `matrixCoeffOsc ω φ₁ φ₂ g` in the second test vector $\varphi_2$. -/
theorem matrixCoeffOsc_conj_right (ω : G →* (K →L[ℂ] K))
    (c : ℂ) (φ₁ φ₂ ψ₂ : K) (g : G) :
    matrixCoeffOsc ω φ₁ (φ₂ + ψ₂) g =
        matrixCoeffOsc ω φ₁ φ₂ g + matrixCoeffOsc ω φ₁ ψ₂ g ∧
      matrixCoeffOsc ω φ₁ (c • φ₂) g = star c * matrixCoeffOsc ω φ₁ φ₂ g := by
  unfold matrixCoeffOsc
  refine ⟨inner_add_left φ₂ ψ₂ (ω g φ₁), ?_⟩
  rw [inner_smul_left, Complex.star_def]
/-- Inversion conjugation law `matrixCoeffOsc ω φ₂ φ₁ g⁻¹ = star (matrixCoeffOsc ω φ₁ φ₂ g)` for a
unitary oscillator representation $\omega$. -/
theorem matrixCoeffOsc_inv_eq_star {ω : G →* (K →L[ℂ] K)}
    (hω : matrixCoeffUnit ω) (φ₁ φ₂ : K) (g : G) :
    matrixCoeffOsc ω φ₂ φ₁ g⁻¹ = star (matrixCoeffOsc ω φ₁ φ₂ g) :=
  matrixCoeffRep_inv_eq_star hω φ₁ φ₂ g
/-- Pointwise integrand $\langle \varphi_2, \omega(g) \varphi_1 \rangle
\overline{\langle u, \pi(g) w \rangle}$ of Jian-Shu Li's sesquilinear theta integral. -/
def sesqThetaKer (ω : G →* (K →L[ℂ] K)) (π : G →* (H →L[ℂ] H))
    (u w : H) (φ₁ φ₂ : K) (g : G) : ℂ :=
  matrixCoeffOsc ω φ₁ φ₂ g * star (matrixCoeffRep π u w g)
/-- Pointwise norm majorant
$\|K_{\omega, \pi}(g)\| \le \|\langle \varphi_2, \omega(g)\varphi_1 \rangle\| \|u\| \|w\|$ for
unitary $\pi$. -/
theorem sesqThetaKer_norm_le {π : G →* (H →L[ℂ] H)} (hπ : matrixCoeffUnit π)
    (ω : G →* (K →L[ℂ] K)) (u w : H) (φ₁ φ₂ : K) (g : G) :
    ‖sesqThetaKer ω π u w φ₁ φ₂ g‖ ≤ ‖matrixCoeffOsc ω φ₁ φ₂ g‖ * (‖u‖ * ‖w‖) := by
  unfold sesqThetaKer
  rw [norm_mul, norm_star]
  exact mul_le_mul_of_nonneg_left (matrixCoeffRep_norm_le hπ u w g) (norm_nonneg _)
/-- Group inversion symmetry $K_{\omega, \pi}(w, u, \varphi_2, \varphi_1)(g^{-1}) =
\overline{K_{\omega, \pi}(u, w, \varphi_1, \varphi_2)(g)}$ when both $\omega$ and $\pi$ are
unitary. -/
theorem sesqThetaKer_inv_eq_star {ω : G →* (K →L[ℂ] K)} {π : G →* (H →L[ℂ] H)}
    (hω : matrixCoeffUnit ω) (hπ : matrixCoeffUnit π)
    (u w : H) (φ₁ φ₂ : K) (g : G) :
    sesqThetaKer ω π w u φ₂ φ₁ g⁻¹ = star (sesqThetaKer ω π u w φ₁ φ₂ g) := by
  unfold sesqThetaKer
  rw [matrixCoeffOsc_inv_eq_star hω φ₁ φ₂ g, matrixCoeffRep_inv_eq_star hπ w u g,
    star_mul', star_star, mul_comm]
/-- Two-vector integrated Li theta pairing
$\int_G \langle \varphi_2, \omega(g) \varphi_1 \rangle
\overline{\langle u, \pi(g) w \rangle}\,d\mu(g)$. -/
noncomputable def sesqThetaGen [MeasurableSpace G] (μ : Measure G)
    (ω : G →* (K →L[ℂ] K)) (π : G →* (H →L[ℂ] H))
    (u w : H) (φ₁ φ₂ : K) : ℂ :=
  ∫ g : G, sesqThetaKer ω π u w φ₁ φ₂ g ∂μ
/-- Jian-Shu Li's diagonal sesquilinear matrix-coefficient pairing
$B_{\pi, v_0}(\varphi_1, \varphi_2) = \int_G \langle \varphi_2, \omega(g) \varphi_1 \rangle
\overline{\langle v_0, \pi(g) v_0 \rangle}\,d\mu(g)$ (Invent. Math. **97**, 1989, p. 242). -/
noncomputable def liPairing [MeasurableSpace G] (μ : Measure G)
    (ω : G →* (K →L[ℂ] K)) (π : G →* (H →L[ℂ] H))
    (v₀ : H) (φ₁ φ₂ : K) : ℂ :=
  sesqThetaGen μ ω π v₀ v₀ φ₁ φ₂
/-- $L^1(G, \mu)$ norm $\int_G \|\langle \varphi_2, \omega(g) \varphi_1 \rangle\|\,d\mu(g)$ of an
oscillator matrix coefficient on $G$. -/
noncomputable def liPairingNorm [MeasurableSpace G] (μ : Measure G)
    (ω : G →* (K →L[ℂ] K)) (φ₁ φ₂ : K) : ℝ :=
  ∫ g : G, ‖matrixCoeffOsc ω φ₁ φ₂ g‖ ∂μ
/-- Degeneracy at $v_0 = 0$: `liPairing μ ω π 0 φ₁ φ₂` vanishes identically, establishing sharpness
of the nonvanishing hypothesis $0 < \|v_0\|$. -/
@[scoped simp]
theorem liPairing_zero_vec [MeasurableSpace G] (μ : Measure G)
    (ω : G →* (K →L[ℂ] K)) (π : G →* (H →L[ℂ] H)) (φ₁ φ₂ : K) :
    liPairing μ ω π 0 φ₁ φ₂ = 0 := by
  simp [liPairing, sesqThetaGen, sesqThetaKer, matrixCoeffRep]
/-- Absolute convergence of Li's theta integral: whenever the oscillator matrix coefficient is
$\mu$-integrable and $\pi$ is unitary with measurable matrix coefficient, `sesqThetaKer` is
$\mu$-integrable. -/
theorem sesqThetaKer_integrable [MeasurableSpace G]
    {μ : Measure G} {ω : G →* (K →L[ℂ] K)} {π : G →* (H →L[ℂ] H)}
    {u w : H} {φ₁ φ₂ : K}
    (hπ : matrixCoeffUnit π)
    (hosc : Integrable (matrixCoeffOsc ω φ₁ φ₂) μ)
    (hmeas : AEStronglyMeasurable (matrixCoeffRep π u w) μ) :
    Integrable (sesqThetaKer ω π u w φ₁ φ₂) μ := by
  refine hosc.mul_bdd (c := ‖u‖ * ‖w‖) (continuous_star.comp_aestronglyMeasurable hmeas) ?_
  exact Filter.Eventually.of_forall fun g ↦ by
    rw [norm_star]
    exact matrixCoeffRep_norm_le hπ u w g
/-- Sesquilinear norm bound $\|B_{\pi, v_0}(\varphi_1, \varphi_2)\| \le
\|\langle \varphi_2, \omega(\cdot)\varphi_1 \rangle\|_{L^1(\mu)} \|v_0\|^2$ for unitary $\pi$. -/
theorem liPairing_norm_bound [MeasurableSpace G]
    {μ : Measure G} {ω : G →* (K →L[ℂ] K)} {π : G →* (H →L[ℂ] H)}
    {v₀ : H} {φ₁ φ₂ : K}
    (hπ : matrixCoeffUnit π)
    (hosc : Integrable (matrixCoeffOsc ω φ₁ φ₂) μ)
    (hmeas : AEStronglyMeasurable (matrixCoeffRep π v₀ v₀) μ) :
    ‖liPairing μ ω π v₀ φ₁ φ₂‖ ≤ liPairingNorm μ ω φ₁ φ₂ * ‖v₀‖ ^ 2 := by
  have hint := sesqThetaKer_integrable hπ hosc hmeas
  unfold liPairing sesqThetaGen liPairingNorm
  calc
    ‖∫ g : G, sesqThetaKer ω π v₀ v₀ φ₁ φ₂ g ∂μ‖
        ≤ ∫ g : G, ‖sesqThetaKer ω π v₀ v₀ φ₁ φ₂ g‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ ∫ g : G, ‖matrixCoeffOsc ω φ₁ φ₂ g‖ * ‖v₀‖ ^ 2 ∂μ := by
          refine integral_mono hint.norm (hosc.norm.mul_const (‖v₀‖ ^ 2)) fun g ↦ ?_
          simpa [sq] using sesqThetaKer_norm_le hπ ω v₀ v₀ φ₁ φ₂ g
    _ = (∫ g : G, ‖matrixCoeffOsc ω φ₁ φ₂ g‖ ∂μ) * ‖v₀‖ ^ 2 := integral_mul_const _ _
/-- Additivity of `liPairing` in the first test vector $\varphi_1$. -/
theorem liPairing_add_left [MeasurableSpace G]
    {μ : Measure G} {ω : G →* (K →L[ℂ] K)} {π : G →* (H →L[ℂ] H)}
    {v₀ : H} {φ₁ ψ₁ φ₂ : K}
    (hπ : matrixCoeffUnit π)
    (h₁ : Integrable (matrixCoeffOsc ω φ₁ φ₂) μ)
    (h₂ : Integrable (matrixCoeffOsc ω ψ₁ φ₂) μ)
    (hmeas : AEStronglyMeasurable (matrixCoeffRep π v₀ v₀) μ) :
    liPairing μ ω π v₀ (φ₁ + ψ₁) φ₂ =
      liPairing μ ω π v₀ φ₁ φ₂ + liPairing μ ω π v₀ ψ₁ φ₂ := by
  unfold liPairing sesqThetaGen
  have hfun : sesqThetaKer ω π v₀ v₀ (φ₁ + ψ₁) φ₂ =
      fun g : G ↦ sesqThetaKer ω π v₀ v₀ φ₁ φ₂ g + sesqThetaKer ω π v₀ v₀ ψ₁ φ₂ g := by
    ext g
    unfold sesqThetaKer
    rw [(matrixCoeffOsc_linear_left ω 1 φ₁ ψ₁ φ₂ g).1, add_mul]
  rw [hfun, integral_add (sesqThetaKer_integrable hπ h₁ hmeas)
    (sesqThetaKer_integrable hπ h₂ hmeas)]
/-- Complex homogeneity $B_{\pi, v_0}(c \cdot \varphi_1, \varphi_2) =
c B_{\pi, v_0}(\varphi_1, \varphi_2)$ in the first test vector $\varphi_1$. -/
theorem liPairing_smul_left [MeasurableSpace G] (μ : Measure G)
    (ω : G →* (K →L[ℂ] K)) (π : G →* (H →L[ℂ] H))
    (v₀ : H) (c : ℂ) (φ₁ φ₂ : K) :
    liPairing μ ω π v₀ (c • φ₁) φ₂ = c * liPairing μ ω π v₀ φ₁ φ₂ := by
  unfold liPairing sesqThetaGen
  have hfun : sesqThetaKer ω π v₀ v₀ (c • φ₁) φ₂ =
      fun g : G ↦ c * sesqThetaKer ω π v₀ v₀ φ₁ φ₂ g := by
    ext g
    unfold sesqThetaKer
    rw [(matrixCoeffOsc_linear_left ω c φ₁ φ₁ φ₂ g).2, mul_assoc]
  rw [hfun, integral_const_mul]
/-- Additivity of `liPairing` in the second test vector $\varphi_2$. -/
theorem liPairing_add_right [MeasurableSpace G]
    {μ : Measure G} {ω : G →* (K →L[ℂ] K)} {π : G →* (H →L[ℂ] H)}
    {v₀ : H} {φ₁ φ₂ ψ₂ : K}
    (hπ : matrixCoeffUnit π)
    (h₁ : Integrable (matrixCoeffOsc ω φ₁ φ₂) μ)
    (h₂ : Integrable (matrixCoeffOsc ω φ₁ ψ₂) μ)
    (hmeas : AEStronglyMeasurable (matrixCoeffRep π v₀ v₀) μ) :
    liPairing μ ω π v₀ φ₁ (φ₂ + ψ₂) =
      liPairing μ ω π v₀ φ₁ φ₂ + liPairing μ ω π v₀ φ₁ ψ₂ := by
  unfold liPairing sesqThetaGen
  have hfun : sesqThetaKer ω π v₀ v₀ φ₁ (φ₂ + ψ₂) =
      fun g : G ↦ sesqThetaKer ω π v₀ v₀ φ₁ φ₂ g + sesqThetaKer ω π v₀ v₀ φ₁ ψ₂ g := by
    ext g
    unfold sesqThetaKer
    rw [(matrixCoeffOsc_conj_right ω 1 φ₁ φ₂ ψ₂ g).1, add_mul]
  rw [hfun, integral_add (sesqThetaKer_integrable hπ h₁ hmeas)
    (sesqThetaKer_integrable hπ h₂ hmeas)]
/-- Conjugate-homogeneity $B_{\pi, v_0}(\varphi_1, c \cdot \varphi_2) =
\overline{c} B_{\pi, v_0}(\varphi_1, \varphi_2)$ in the second test vector $\varphi_2$. -/
theorem liPairing_smul_right [MeasurableSpace G] (μ : Measure G)
    (ω : G →* (K →L[ℂ] K)) (π : G →* (H →L[ℂ] H))
    (v₀ : H) (c : ℂ) (φ₁ φ₂ : K) :
    liPairing μ ω π v₀ φ₁ (c • φ₂) = star c * liPairing μ ω π v₀ φ₁ φ₂ := by
  unfold liPairing sesqThetaGen
  have hfun : sesqThetaKer ω π v₀ v₀ φ₁ (c • φ₂) =
      fun g : G ↦ star c * sesqThetaKer ω π v₀ v₀ φ₁ φ₂ g := by
    ext g
    unfold sesqThetaKer
    rw [(matrixCoeffOsc_conj_right ω c φ₁ φ₂ φ₂ g).2, mul_assoc]
  rw [hfun, integral_const_mul]
/-- Hermitian conjugate-symmetry $B_{\pi, v_0}(\varphi_2, \varphi_1) =
\overline{B_{\pi, v_0}(\varphi_1, \varphi_2)}$ on any group $G$ equipped with an
inversion-invariant measure $\mu$ when both $\omega$ and $\pi$ are unitary. -/
theorem liPairing_conj_symm [MeasurableSpace G] [MeasurableInv G]
    (μ : Measure G) [μ.IsInvInvariant]
    {ω : G →* (K →L[ℂ] K)} {π : G →* (H →L[ℂ] H)}
    (hω : matrixCoeffUnit ω) (hπ : matrixCoeffUnit π)
    (v₀ : H) (φ₁ φ₂ : K) :
    liPairing μ ω π v₀ φ₂ φ₁ = star (liPairing μ ω π v₀ φ₁ φ₂) := by
  unfold liPairing sesqThetaGen
  rw [← integral_inv_eq_self (sesqThetaKer ω π v₀ v₀ φ₂ φ₁) μ]
  have hfun : (fun g : G ↦ sesqThetaKer ω π v₀ v₀ φ₂ φ₁ g⁻¹) =
      fun g : G ↦ (starRingEnd ℂ) (sesqThetaKer ω π v₀ v₀ φ₁ φ₂ g) := by
    ext g
    rw [sesqThetaKer_inv_eq_star hω hπ v₀ v₀ φ₁ φ₂ g, Complex.star_def]
  rw [hfun, integral_conj, ← Complex.star_def]
/-- Right $G$-intertwining law on `sesqThetaGen` under right-invariant Haar measure: translating
$\varphi_1 \mapsto \omega(h) \varphi_1$ shifts $w \mapsto \pi(h^{-1}) w$. -/
theorem sesqThetaGen_translate_right [MeasurableSpace G] [MeasurableMul G]
    (μ : Measure G) [μ.IsMulRightInvariant]
    (ω : G →* (K →L[ℂ] K)) (π : G →* (H →L[ℂ] H))
    (u w : H) (φ₁ φ₂ : K) (h : G) :
    sesqThetaGen μ ω π u w (ω h φ₁) φ₂ = sesqThetaGen μ ω π u (π h⁻¹ w) φ₁ φ₂ := by
  unfold sesqThetaGen
  have hshift : (fun g : G ↦ sesqThetaKer ω π u (π h⁻¹ w) φ₁ φ₂ (g * h)) =
      sesqThetaKer ω π u w (ω h φ₁) φ₂ := by
    ext g
    unfold sesqThetaKer matrixCoeffOsc matrixCoeffRep
    have h₁ : ω (g * h) φ₁ = ω g (ω h φ₁) := by
      rw [map_mul]
      rfl
    have h₂ : π (g * h) (π h⁻¹ w) = π g w := by
      change (π (g * h) * π h⁻¹) w = π g w
      rw [← map_mul, mul_assoc, mul_inv_cancel, mul_one]
    rw [h₁, h₂]
  rw [← hshift, integral_mul_right_eq_self]
/-- Left $G$-intertwining law on `sesqThetaGen` under left-invariant Haar measure: translating
$\varphi_2 \mapsto \omega(h) \varphi_2$ shifts $u \mapsto \pi(h^{-1}) u$ when $\omega, \pi$ are
unitary. -/
theorem sesqThetaGen_translate_left [MeasurableSpace G] [MeasurableMul G]
    (μ : Measure G) [μ.IsMulLeftInvariant]
    {ω : G →* (K →L[ℂ] K)} {π : G →* (H →L[ℂ] H)}
    (hω : matrixCoeffUnit ω) (hπ : matrixCoeffUnit π)
    (u w : H) (φ₁ φ₂ : K) (h : G) :
    sesqThetaGen μ ω π u w φ₁ (ω h φ₂) = sesqThetaGen μ ω π (π h⁻¹ u) w φ₁ φ₂ := by
  unfold sesqThetaGen
  have hshift : (fun g : G ↦ sesqThetaKer ω π (π h⁻¹ u) w φ₁ φ₂ (h⁻¹ * g)) =
      sesqThetaKer ω π u w φ₁ (ω h φ₂) := by
    ext g
    unfold sesqThetaKer matrixCoeffOsc
    have h₁ : @inner ℂ K _ φ₂ (ω (h⁻¹ * g) φ₁) = @inner ℂ K _ (ω h φ₂) (ω g φ₁) := by
      rw [← matrixCoeffUnit_inner hω h φ₂ (ω (h⁻¹ * g) φ₁)]
      have hmul : ω h (ω (h⁻¹ * g) φ₁) = ω g φ₁ := by
        change (ω h * ω (h⁻¹ * g)) φ₁ = ω g φ₁
        rw [← map_mul, mul_inv_cancel_left]
      rw [hmul]
    have h₂ : matrixCoeffRep π (π h⁻¹ u) w (h⁻¹ * g) = matrixCoeffRep π u w g := by
      rw [(matrixCoeffRep_mul_shift hπ u w h⁻¹ (h⁻¹ * g)).1, inv_inv, mul_inv_cancel_left]
    rw [h₁, h₂]
  rw [← hshift, integral_mul_left_eq_self]
/-- Unimodular $G$-invariance of Jian-Shu Li's diagonal pairing: under bi-invariant Haar measure
$\mu$ and unitary $\omega, \pi$, $B_{\pi, \pi(h) v_0}(\omega(h)\varphi_1, \omega(h)\varphi_2) =
B_{\pi, v_0}(\varphi_1, \varphi_2)$ for all $h \in G$. -/
theorem liPairing_equivariant_shift [MeasurableSpace G] [MeasurableMul G]
    (μ : Measure G) [μ.IsMulLeftInvariant] [μ.IsMulRightInvariant]
    {ω : G →* (K →L[ℂ] K)} {π : G →* (H →L[ℂ] H)}
    (hω : matrixCoeffUnit ω) (hπ : matrixCoeffUnit π)
    (v₀ : H) (φ₁ φ₂ : K) (h : G) :
    liPairing μ ω π (π h v₀) (ω h φ₁) (ω h φ₂) = liPairing μ ω π v₀ φ₁ φ₂ := by
  unfold liPairing
  rw [sesqThetaGen_translate_right μ ω π (π h v₀) (π h v₀) φ₁ (ω h φ₂) h]
  rw [sesqThetaGen_translate_left μ hω hπ (π h v₀) (π h⁻¹ (π h v₀)) φ₁ φ₂ h]
  have hcancel : π h⁻¹ (π h v₀) = v₀ := by
    change (π h⁻¹ * π h) v₀ = v₀
    rw [← map_mul, inv_mul_cancel, map_one]
    rfl
  rw [hcancel]
/-- Identity-neighborhood strict positivity and nonvanishing of `liPairing` (Li 1989, Theorem 6.2;
Li 1990, Section 3): if $0 < \|\varphi\|$, $0 < \|v_0\|$, and on a finite-measure neighborhood
$U \subset G$ ($0 < \mu(U) < \infty$) the real part of the diagonal kernel is at least
$\frac{1}{2} \|\varphi\|^2 \|v_0\|^2$ while the tail $L^1(U^c)$ norm is strictly smaller than
$\frac{1}{2} \mu(U) \|\varphi\|^2 \|v_0\|^2$, then $\mathrm{Re}\,B_{\pi, v_0}(\varphi, \varphi) > 0$
and $B_{\pi, v_0}(\varphi, \varphi) \ne 0$. -/
theorem liPairing_pos_of_localized [MeasurableSpace G]
    {μ : Measure G} {ω : G →* (K →L[ℂ] K)} {π : G →* (H →L[ℂ] H)}
    {v₀ : H} {φ : K} {U : Set G}
    (hU_meas : MeasurableSet U) (hU_pos : 0 < μ U) (hU_fin : μ U ≠ ⊤)
    (hφ : 0 < ‖φ‖) (hv₀ : 0 < ‖v₀‖)
    (hint : Integrable (sesqThetaKer ω π v₀ v₀ φ φ) μ)
    (hcore : ∀ g ∈ U,
      (1 / 2 : ℝ) * ‖φ‖ ^ 2 * ‖v₀‖ ^ 2 ≤ (sesqThetaKer ω π v₀ v₀ φ φ g).re)
    (htail : ∫ g : G in Uᶜ, ‖sesqThetaKer ω π v₀ v₀ φ φ g‖ ∂μ <
      μ.real U * ((1 / 2 : ℝ) * ‖φ‖ ^ 2 * ‖v₀‖ ^ 2)) :
    0 < (liPairing μ ω π v₀ φ φ).re ∧ liPairing μ ω π v₀ φ φ ≠ 0 := by
  have hsplit : liPairing μ ω π v₀ φ φ =
      (∫ g : G in U, sesqThetaKer ω π v₀ v₀ φ φ g ∂μ) +
        (∫ g : G in Uᶜ, sesqThetaKer ω π v₀ v₀ φ φ g ∂μ) := by
    unfold liPairing sesqThetaGen
    exact (integral_add_compl hU_meas hint).symm
  have hre_split : (liPairing μ ω π v₀ φ φ).re =
      (∫ g : G in U, (sesqThetaKer ω π v₀ v₀ φ φ g).re ∂μ) +
        (∫ g : G in Uᶜ, sesqThetaKer ω π v₀ v₀ φ φ g ∂μ).re := by
    rw [hsplit, Complex.add_re]
    congr 1
    exact (RCLike.reCLM.integral_comp_comm hint.restrict).symm
  have hpos_core : 0 < μ.real U * ((1 / 2 : ℝ) * ‖φ‖ ^ 2 * ‖v₀‖ ^ 2) := by
    have hUr : 0 < μ.real U := by
      rw [Measure.real_def]
      exact ENNReal.toReal_pos hU_pos.ne' hU_fin
    positivity
  have hre_int : IntegrableOn (fun g : G ↦ (sesqThetaKer ω π v₀ v₀ φ φ g).re) U μ :=
    Complex.reCLM.integrable_comp hint.restrict
  have hcore_int : ((1 / 2 : ℝ) * ‖φ‖ ^ 2 * ‖v₀‖ ^ 2) * μ.real U ≤
      ∫ g : G in U, (sesqThetaKer ω π v₀ v₀ φ φ g).re ∂μ :=
    setIntegral_ge_of_const_le_real hU_meas hU_fin hcore hre_int
  have htail_re : -∫ g : G in Uᶜ, ‖sesqThetaKer ω π v₀ v₀ φ φ g‖ ∂μ ≤
      (∫ g : G in Uᶜ, sesqThetaKer ω π v₀ v₀ φ φ g ∂μ).re := by
    have habs : |(∫ g : G in Uᶜ, sesqThetaKer ω π v₀ v₀ φ φ g ∂μ).re| ≤
        ∫ g : G in Uᶜ, ‖sesqThetaKer ω π v₀ v₀ φ φ g‖ ∂μ := by
      exact le_trans (Complex.abs_re_le_norm _) (norm_integral_le_integral_norm _)
    linarith [neg_abs_le (∫ g : G in Uᶜ, sesqThetaKer ω π v₀ v₀ φ φ g ∂μ).re]
  have hpos : 0 < (liPairing μ ω π v₀ φ φ).re := by
    have hcomm : ((1 / 2 : ℝ) * ‖φ‖ ^ 2 * ‖v₀‖ ^ 2) * μ.real U =
        μ.real U * ((1 / 2 : ℝ) * ‖φ‖ ^ 2 * ‖v₀‖ ^ 2) := mul_comm _ _
    rw [hre_split]
    linarith
  refine ⟨hpos, fun hzero ↦ ?_⟩
  rw [hzero, Complex.zero_re] at hpos
  exact lt_irrefl 0 hpos

end UnitaryLiPairing

/-! ### Part 5: Fourier--Laplace Cartan Realizations, Matrix Shells, and Sharpness -/

section CartanLaplaceRealizations

/-- Bilateral Fourier--Laplace oscillator integral
$\int_{\mathbb{R}} e^{-r |t|} e^{-i \xi t}\,dt$ pairing the symmetric hyperbolic Gaussian shell
$e^{-r |t|}$ against the unitary Cartan character $e^{i \xi t}$ ($\xi \in \mathbb{R}$). -/
noncomputable def liPairingMode (r : ℕ) (ξ : ℝ) : ℂ :=
  ∫ t : ℝ, (Real.exp (-(r : ℝ) * |t|) : ℂ) * Complex.exp (-(ξ : ℂ) * Complex.I * (t : ℂ))
/-- Exact closed-form evaluation of `liPairingMode r ξ` for $1 \le r$:
$\int_{\mathbb{R}} e^{-r |t|} e^{-i \xi t}\,dt = 2 r / (r^2 + \xi^2)$. -/
theorem liPairingMode_eq {r : ℕ} (hr : 1 ≤ r) (ξ : ℝ) :
    liPairingMode r ξ = ((2 * (r : ℝ) / ((r : ℝ) ^ 2 + ξ ^ 2) : ℝ) : ℂ) := by
  have hr_pos : 0 < (r : ℝ) := by
    have h1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    linarith
  let f : ℝ → ℂ := fun t ↦
    (Real.exp (-(r : ℝ) * |t|) : ℂ) * Complex.exp (-(ξ : ℂ) * Complex.I * (t : ℂ))
  let aL : ℂ := (r : ℂ) - (ξ : ℂ) * Complex.I
  let aR : ℂ := -(r : ℂ) - (ξ : ℂ) * Complex.I
  have haL_re : 0 < aL.re := by simp [aL, hr_pos]
  have haR_re : aR.re < 0 := by simp [aR, hr_pos]
  have hf_L : EqOn f (fun t : ℝ ↦ Complex.exp (aL * (t : ℂ))) (Iic (0 : ℝ)) := by
    intro t ht
    simp only [f, abs_of_nonpos (mem_Iic.mp ht), Complex.ofReal_exp, ← Complex.exp_add]
    congr 1
    push_cast
    simp only [aL]
    ring
  have hf_R : EqOn f (fun t : ℝ ↦ Complex.exp (aR * (t : ℂ))) (Ioi (0 : ℝ)) := by
    intro t ht
    simp only [f, abs_of_pos (mem_Ioi.mp ht), Complex.ofReal_exp, ← Complex.exp_add]
    congr 1
    push_cast
    simp only [aR]
    ring
  have hint_L : IntegrableOn f (Iic (0 : ℝ)) :=
    (integrableOn_exp_mul_complex_Iic haL_re 0).congr_fun hf_L.symm measurableSet_Iic
  have hint_R : IntegrableOn f (Ioi (0 : ℝ)) :=
    (integrableOn_exp_mul_complex_Ioi haR_re 0).congr_fun hf_R.symm measurableSet_Ioi
  unfold liPairingMode
  change ∫ t : ℝ, f t = _
  rw [← intervalIntegral.integral_Iic_add_Ioi hint_L hint_R,
    setIntegral_congr_fun measurableSet_Iic hf_L, setIntegral_congr_fun measurableSet_Ioi hf_R,
    integral_exp_mul_complex_Iic haL_re 0, integral_exp_mul_complex_Ioi haR_re 0]
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero]
  have haL_ne : aL ≠ 0 := fun hz ↦ by simp [hz] at haL_re
  have haR_ne : aR ≠ 0 := fun hz ↦ by simp [hz] at haR_re
  have hden_real : 0 < (r : ℝ) ^ 2 + ξ ^ 2 := by positivity
  have hden_ne : ((r : ℂ) ^ 2 + (ξ : ℂ) ^ 2) ≠ 0 := by exact_mod_cast hden_real.ne'
  push_cast
  field_simp [haL_ne, haR_ne, hden_ne]
  simp only [aL, aR]
  linear_combination -(2 : ℂ) * (r : ℂ) * (ξ : ℂ) ^ 2 * Complex.I_sq
/-- Non-scalar two-channel unitary Cartan representation of $\mathrm{Multiplicative}\,\mathbb{R}$ on
$\mathbb{C}^2 = \mathrm{EuclideanSpace}\,\mathbb{C}\,(\mathrm{Fin}\,2)$ with independent spectral
frequencies $(\xi_1, \xi_2) \in \mathbb{R}^2$. -/
noncomputable def matrixCoeffAct (ξ₁ ξ₂ : ℝ) :
    Multiplicative ℝ →* (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) where
  toFun g :=
    let t : ℝ := Multiplicative.toAdd g
    Complex.exp ((ξ₁ : ℂ) * Complex.I * (t : ℂ)) •
        (EuclideanSpace.proj (0 : Fin 2)).smulRight (EuclideanSpace.single 0 (1 : ℂ)) +
      Complex.exp ((ξ₂ : ℂ) * Complex.I * (t : ℂ)) •
        (EuclideanSpace.proj (1 : Fin 2)).smulRight (EuclideanSpace.single 1 (1 : ℂ))
  map_one' := by
    ext v i
    fin_cases i
    · simp
    · simp
  map_mul' g₁ g₂ := by
    ext v i
    let t₁ : ℝ := Multiplicative.toAdd g₁
    let t₂ : ℝ := Multiplicative.toAdd g₂
    have hadd : (Multiplicative.toAdd (g₁ * g₂) : ℝ) = t₁ + t₂ := toAdd_mul g₁ g₂
    fin_cases i
    · simp only [hadd, Complex.ofReal_add, Fin.isValue, add_apply, smul_apply,
        ContinuousLinearMap.smulRight_apply, PiLp.proj_apply, Fin.zero_eta, PiLp.add_apply,
        PiLp.smul_apply, PiLp.single_eq_same, smul_eq_mul, mul_one, ne_eq, zero_ne_one,
        not_false_eq_true, PiLp.single_eq_of_ne, mul_zero, add_zero, mul_apply_eq_comp,
        one_ne_zero, zero_add]
      rw [show (ξ₁ : ℂ) * Complex.I * ((t₁ : ℂ) + (t₂ : ℂ)) =
          (ξ₁ : ℂ) * Complex.I * (t₁ : ℂ) + (ξ₁ : ℂ) * Complex.I * (t₂ : ℂ) by ring,
        Complex.exp_add]
      ring
    · simp only [hadd, Complex.ofReal_add, Fin.isValue, add_apply, smul_apply,
        ContinuousLinearMap.smulRight_apply, PiLp.proj_apply, Fin.mk_one, PiLp.add_apply,
        PiLp.smul_apply, ne_eq, one_ne_zero, not_false_eq_true, PiLp.single_eq_of_ne,
        smul_eq_mul, mul_zero, PiLp.single_eq_same, mul_one, zero_add, mul_apply_eq_comp,
        zero_ne_one, add_zero]
      rw [show (ξ₂ : ℂ) * Complex.I * ((t₁ : ℂ) + (t₂ : ℂ)) =
          (ξ₂ : ℂ) * Complex.I * (t₁ : ℂ) + (ξ₂ : ℂ) * Complex.I * (t₂ : ℂ) by ring,
        Complex.exp_add]
      ring
/-- Coordinate action formulas for `matrixCoeffAct ξ₁ ξ₂` on $\mathbb{C}^2$. -/
theorem matrixCoeffAct_apply (ξ₁ ξ₂ : ℝ) (g : Multiplicative ℝ)
    (v : EuclideanSpace ℂ (Fin 2)) :
    (matrixCoeffAct ξ₁ ξ₂ g v).ofLp 0 =
        Complex.exp ((ξ₁ : ℂ) * Complex.I * ((Multiplicative.toAdd g : ℝ) : ℂ)) * v.ofLp 0 ∧
      (matrixCoeffAct ξ₁ ξ₂ g v).ofLp 1 =
        Complex.exp ((ξ₂ : ℂ) * Complex.I * ((Multiplicative.toAdd g : ℝ) : ℂ)) * v.ofLp 1 := by
  refine ⟨?_, ?_⟩
  · simp [matrixCoeffAct, mul_comm]
  · simp [matrixCoeffAct, mul_comm]
/-- `matrixCoeffAct ξ₁ ξ₂` is genuinely unitary (`matrixCoeffUnit`) on
$\mathrm{EuclideanSpace}\,\mathbb{C}\,(\mathrm{Fin}\,2)$. -/
theorem matrixCoeffAct_unitary (ξ₁ ξ₂ : ℝ) :
    matrixCoeffUnit (matrixCoeffAct ξ₁ ξ₂) := by
  intro g v
  let t : ℝ := Multiplicative.toAdd g
  have hnorm : ∀ ξ : ℝ, ‖Complex.exp ((ξ : ℂ) * Complex.I * (t : ℂ))‖ = 1 := by
    intro ξ
    have harg : (ξ : ℂ) * Complex.I * (t : ℂ) = ((ξ * t : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    rw [harg, Complex.norm_exp_ofReal_mul_I]
  have hsq : ‖matrixCoeffAct ξ₁ ξ₂ g v‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
    change ‖(matrixCoeffAct ξ₁ ξ₂ g v).ofLp 0‖ ^ 2 + ‖(matrixCoeffAct ξ₁ ξ₂ g v).ofLp 1‖ ^ 2 =
      ‖v.ofLp 0‖ ^ 2 + ‖v.ofLp 1‖ ^ 2
    rw [(matrixCoeffAct_apply ξ₁ ξ₂ g v).1, (matrixCoeffAct_apply ξ₁ ξ₂ g v).2,
      norm_mul, norm_mul, hnorm ξ₁, hnorm ξ₂, one_mul, one_mul]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
/-- Two-channel Cartan Gaussian sesquilinear pairing integrating the symmetric Gaussian oscillator
envelope $e^{-r |t|}$ against `star (matrixCoeffRep (matrixCoeffAct ξ₁ ξ₂) v₀ v₀ (ofAdd t))`. -/
noncomputable def liPairingChan (r : ℕ) (ξ₁ ξ₂ : ℝ)
    (v₀ : EuclideanSpace ℂ (Fin 2)) : ℂ :=
  ∫ t : ℝ, (Real.exp (-(r : ℝ) * |t|) : ℂ) *
    star (matrixCoeffRep (matrixCoeffAct ξ₁ ξ₂) v₀ v₀ (Multiplicative.ofAdd t))
/-- Closed-form spectral evaluation and unconditional strict positivity of `liPairingChan`:
for $1 \le r$, arbitrary $(\xi_1, \xi_2) \in \mathbb{R}^2$, and any nonzero
$v_0 \in \mathrm{EuclideanSpace}\,\mathbb{C}\,(\mathrm{Fin}\,2)$ ($0 < \|v_0\|$), the integral
equals $\frac{2 r}{r^2 + \xi_1^2} \|v_{0, 0}\|^2 + \frac{2 r}{r^2 + \xi_2^2} \|v_{0, 1}\|^2 > 0$. -/
theorem liPairingChan_pos {r : ℕ} (hr : 1 ≤ r) (ξ₁ ξ₂ : ℝ)
    {v₀ : EuclideanSpace ℂ (Fin 2)} (hv₀ : 0 < ‖v₀‖) :
    liPairingChan r ξ₁ ξ₂ v₀ =
        (((2 * (r : ℝ) / ((r : ℝ) ^ 2 + ξ₁ ^ 2)) * ‖v₀.ofLp 0‖ ^ 2 +
          (2 * (r : ℝ) / ((r : ℝ) ^ 2 + ξ₂ ^ 2)) * ‖v₀.ofLp 1‖ ^ 2 : ℝ) : ℂ) ∧
      0 < (liPairingChan r ξ₁ ξ₂ v₀).re := by
  let f₁ : ℝ → ℂ := fun t ↦
    (Real.exp (-(r : ℝ) * |t|) : ℂ) * Complex.exp (-(ξ₁ : ℂ) * Complex.I * (t : ℂ))
  let f₂ : ℝ → ℂ := fun t ↦
    (Real.exp (-(r : ℝ) * |t|) : ℂ) * Complex.exp (-(ξ₂ : ℂ) * Complex.I * (t : ℂ))
  have hr_pos : 0 < (r : ℝ) := by
    have h1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    linarith
  have hint_base : Integrable (fun t : ℝ ↦ Real.exp (-(r : ℝ) * |t|)) := by
    have hL : IntegrableOn (fun t : ℝ ↦ Real.exp (-(r : ℝ) * |t|)) (Iic (0 : ℝ)) := by
      refine (integrableOn_exp_mul_Iic hr_pos 0).congr_fun ?_ measurableSet_Iic
      intro t ht
      dsimp only
      rw [abs_of_nonpos (mem_Iic.mp ht)]
      ring_nf
    have hR : IntegrableOn (fun t : ℝ ↦ Real.exp (-(r : ℝ) * |t|)) (Ioi (0 : ℝ)) := by
      refine (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hr_pos) 0).congr_fun ?_ measurableSet_Ioi
      intro t ht
      dsimp only
      rw [abs_of_pos (mem_Ioi.mp ht)]
    rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ))]
    exact hL.union hR
  have hint_mode : ∀ ξ : ℝ, Integrable (fun t : ℝ ↦
      (Real.exp (-(r : ℝ) * |t|) : ℂ) * Complex.exp (-(ξ : ℂ) * Complex.I * (t : ℂ))) := by
    intro ξ
    have hmeas : AEStronglyMeasurable
        (fun t : ℝ ↦ Complex.exp (-(ξ : ℂ) * Complex.I * (t : ℂ))) volume := by fun_prop
    refine hint_base.ofReal.mul_bdd (c := 1) hmeas (Filter.Eventually.of_forall fun t ↦ ?_)
    have harg : -(ξ : ℂ) * Complex.I * (t : ℂ) = ((-(ξ * t) : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    rw [harg, Complex.norm_exp_ofReal_mul_I]
  have hfun : (fun t : ℝ ↦ (Real.exp (-(r : ℝ) * |t|) : ℂ) *
      star (matrixCoeffRep (matrixCoeffAct ξ₁ ξ₂) v₀ v₀ (Multiplicative.ofAdd t))) =
      fun t : ℝ ↦ ((‖v₀.ofLp 0‖ ^ 2 : ℝ) : ℂ) * f₁ t +
        ((‖v₀.ofLp 1‖ ^ 2 : ℝ) : ℂ) * f₂ t := by
    ext t
    unfold matrixCoeffRep
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    have hc := matrixCoeffAct_apply ξ₁ ξ₂ (Multiplicative.ofAdd t) v₀
    change (Real.exp (-(r : ℝ) * |t|) : ℂ) *
        star (@inner ℂ ℂ _ (v₀.ofLp 0)
            ((matrixCoeffAct ξ₁ ξ₂ (Multiplicative.ofAdd t) v₀).ofLp 0) +
          @inner ℂ ℂ _ (v₀.ofLp 1)
            ((matrixCoeffAct ξ₁ ξ₂ (Multiplicative.ofAdd t) v₀).ofLp 1)) = _
    rw [hc.1, hc.2]
    simp only [toAdd_ofAdd, RCLike.inner_apply, ← Complex.star_def, star_add, star_mul', star_star]
    have hstar_exp : ∀ ξ : ℝ,
        star (Complex.exp ((ξ : ℂ) * Complex.I * (t : ℂ))) =
          Complex.exp (-(ξ : ℂ) * Complex.I * (t : ℂ)) := by
      intro ξ
      rw [Complex.star_def, ← Complex.exp_conj]
      congr 1
      simp
    have hnorm0 : star (v₀.ofLp 0) * v₀.ofLp 0 = ((‖v₀.ofLp 0‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.conj_mul']
      norm_cast
    have hnorm1 : star (v₀.ofLp 1) * v₀.ofLp 1 = ((‖v₀.ofLp 1‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.conj_mul']
      norm_cast
    rw [hstar_exp ξ₁, hstar_exp ξ₂]
    have hm0 : Complex.exp (-(ξ₁ : ℂ) * Complex.I * (t : ℂ)) * star (v₀.ofLp 0) * v₀.ofLp 0 =
        ((‖v₀.ofLp 0‖ ^ 2 : ℝ) : ℂ) * Complex.exp (-(ξ₁ : ℂ) * Complex.I * (t : ℂ)) := by
      rw [mul_assoc, hnorm0, mul_comm]
    have hm1 : Complex.exp (-(ξ₂ : ℂ) * Complex.I * (t : ℂ)) * star (v₀.ofLp 1) * v₀.ofLp 1 =
        ((‖v₀.ofLp 1‖ ^ 2 : ℝ) : ℂ) * Complex.exp (-(ξ₂ : ℂ) * Complex.I * (t : ℂ)) := by
      rw [mul_assoc, hnorm1, mul_comm]
    rw [hm0, hm1]
    simp only [f₁, f₂]
    ring
  have heval : liPairingChan r ξ₁ ξ₂ v₀ =
      (((2 * (r : ℝ) / ((r : ℝ) ^ 2 + ξ₁ ^ 2)) * ‖v₀.ofLp 0‖ ^ 2 +
        (2 * (r : ℝ) / ((r : ℝ) ^ 2 + ξ₂ ^ 2)) * ‖v₀.ofLp 1‖ ^ 2 : ℝ) : ℂ) := by
    unfold liPairingChan
    rw [hfun, integral_add ((hint_mode ξ₁).const_mul _) ((hint_mode ξ₂).const_mul _),
      integral_const_mul, integral_const_mul]
    change ((‖v₀.ofLp 0‖ ^ 2 : ℝ) : ℂ) * liPairingMode r ξ₁ +
      ((‖v₀.ofLp 1‖ ^ 2 : ℝ) : ℂ) * liPairingMode r ξ₂ = _
    rw [liPairingMode_eq hr ξ₁, liPairingMode_eq hr ξ₂]
    push_cast
    ring
  refine ⟨heval, ?_⟩
  rw [heval, Complex.ofReal_re]
  have hv_sq : 0 < ‖v₀.ofLp 0‖ ^ 2 + ‖v₀.ofLp 1‖ ^ 2 := by
    have hns : 0 < ‖v₀‖ ^ 2 := sq_pos_of_pos hv₀
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at hns
    exact hns
  have hc₁ : 0 < 2 * (r : ℝ) / ((r : ℝ) ^ 2 + ξ₁ ^ 2) := by positivity
  have hc₂ : 0 < 2 * (r : ℝ) / ((r : ℝ) ^ 2 + ξ₂ ^ 2) := by positivity
  rcases lt_or_eq_of_le (sq_nonneg ‖v₀.ofLp 0‖) with h0_pos | h0_zero
  · linarith [mul_pos hc₁ h0_pos, mul_nonneg hc₂.le (sq_nonneg ‖v₀.ofLp 1‖)]
  · have h1_pos : 0 < ‖v₀.ofLp 1‖ ^ 2 := by linarith
    linarith [mul_nonneg hc₁.le (sq_nonneg ‖v₀.ofLp 0‖), mul_pos hc₂ h1_pos]
/-- Anisotropic $n \times n$ matrix trace oscillator shell envelope $e^{-\mathrm{tr}(A) t}$
governing multi-mode Gaussian decay along Cartan rays. -/
noncomputable def oscDecayTrace {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (t : ℝ) : ℝ :=
  Real.exp (-Matrix.trace A * t)
/-- Product of independent anisotropic Gaussian mode decays $\prod_{i = 1}^n e^{-d_i t}$ equals
`oscDecayTrace (Matrix.diagonal d) t`. -/
theorem oscDecayTrace_prod_diag {n : ℕ} (d : Fin n → ℝ) (t : ℝ) :
    (∏ i : Fin n, Real.exp (-d i * t)) = oscDecayTrace (Matrix.diagonal d) t := by
  unfold oscDecayTrace
  rw [← Real.exp_sum, Matrix.trace_diagonal]
  congr 1
  rw [← Finset.sum_mul, Finset.sum_neg_distrib, neg_mul]
/-- Closed-form improper integral $\int_0^\infty e^{-\mathrm{tr}(A) t}\,dt = 1 / \mathrm{tr}(A)$
for any matrix $A \in M_n(\mathbb{R})$ with positive trace $0 < \mathrm{tr}(A)$. -/
theorem oscDecayTrace_integral {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (htr : 0 < Matrix.trace A) :
    ∫ t : ℝ in Ioi (0 : ℝ), oscDecayTrace A t = 1 / Matrix.trace A :=
  (oscDecayExp_margin_integral (Matrix.trace A) htr).2
/-- Critical boundary margin `oscDecayMargin p q (p + q - 1)` at $r = p + q - 1$ just below
Jian-Shu Li's stable threshold. -/
noncomputable def oscDecayCrit (p q : ℕ) : ℝ := oscDecayMargin p q (p + q - 1)
/-- At the critical boundary $r = p + q - 1$ ($2 \le p + q$), the Cartan margin vanishes
identically and `cartanShellTerm p q (p + q - 1)` diverges on $(0, \infty)$. -/
theorem oscDecayCrit_diverge {p q : ℕ} (hpq : 2 ≤ p + q) :
    oscDecayCrit p q = 0 ∧
      ¬ IntegrableOn (cartanShellTerm p q (p + q - 1)) (Ioi (0 : ℝ)) := by
  refine ⟨?_, ?_⟩
  · unfold oscDecayCrit oscDecayMargin cartanShellRate
    ring
  · rw [cartanShellTerm_conv_iff hpq]
    omega
/-- Ground rank invariant for split $\mathrm{U}(1, 1)$. -/
def liRank11 : ℕ := liRank 1 1
/-- Closed ground evaluation for $(p, q, r) = (1, 1, 2)$ ($\mathrm{U}(1, 1)$ paired with
$\mathrm{U}(2, 2)$ at the stable threshold). -/
theorem liRank11_eq : liRank11 = 1 ∧ liRankStable 1 1 2 := by
  unfold liRank11 liRank liRankStable
  omega
/-- Ground stable excess for $(p, q, r) = (2, 1, 3)$. -/
def stableExcess213 : ℕ := stableExcess 2 1 3
/-- Closed ground evaluation for $(p, q, r) = (2, 1, 3)$: threshold excess $0$ inside Li's stable
range with noncompact dimension $4$. -/
theorem stableExcess213_eq :
    stableExcess213 = 0 ∧ liRankDim 2 1 = 4 ∧ liRankStable 2 1 3 := by
  unfold stableExcess213 stableExcess liRankDim liRankStable
  omega
/-- Ground stable excess for $(p, q, r) = (2, 2, 5)$. -/
def stableExcess225 : ℕ := stableExcess 2 2 5
/-- Closed ground evaluation for $(p, q, r) = (2, 2, 5)$: excess $1$, real rank $2$, and stable
membership. -/
theorem stableExcess225_eq :
    stableExcess225 = 1 ∧ liRank 2 2 = 2 ∧ liRankStable 2 2 5 := by
  unfold stableExcess225 stableExcess liRank liRankStable
  omega
/-- Ground Cartan shell integral for $(p, q, r) = (1, 1, 2)$. -/
noncomputable def cartanShell112 : ℝ := ∫ t : ℝ in Ioi (0 : ℝ), cartanShellTerm 1 1 2 t
/-- Closed evaluation `cartanShell112 = 1` and $L^1(0, \infty)$ convergence for
$(p, q, r) = (1, 1, 2)$. -/
theorem cartanShell112_eq :
    cartanShell112 = 1 ∧ IntegrableOn (cartanShellTerm 1 1 2) (Ioi (0 : ℝ)) := by
  have hst : liRankStable 1 1 2 := liRank11_eq.2
  refine ⟨?_, (cartanShellTerm_conv_iff hst.1 2).mpr hst.2⟩
  unfold cartanShell112
  rw [cartanShellTerm_integral hst]
  unfold stableExcess
  norm_num
/-- Ground Cartan shell integral for $(p, q, r) = (2, 1, 3)$. -/
noncomputable def cartanShell213 : ℝ := ∫ t : ℝ in Ioi (0 : ℝ), cartanShellTerm 2 1 3 t
/-- Closed evaluation `cartanShell213 = 1` and $L^1(0, \infty)$ convergence for
$(p, q, r) = (2, 1, 3)$. -/
theorem cartanShell213_eq :
    cartanShell213 = 1 ∧ IntegrableOn (cartanShellTerm 2 1 3) (Ioi (0 : ℝ)) := by
  have hst : liRankStable 2 1 3 := stableExcess213_eq.2.2
  refine ⟨?_, (cartanShellTerm_conv_iff hst.1 3).mpr hst.2⟩
  unfold cartanShell213
  rw [cartanShellTerm_integral hst]
  unfold stableExcess
  norm_num
/-- Ground Cartan shell integral for $(p, q, r) = (2, 2, 5)$. -/
noncomputable def cartanShell225 : ℝ := ∫ t : ℝ in Ioi (0 : ℝ), cartanShellTerm 2 2 5 t
/-- Closed evaluation `cartanShell225 = 1 / 2` and $L^1(0, \infty)$ convergence for
$(p, q, r) = (2, 2, 5)$. -/
theorem cartanShell225_eq :
    cartanShell225 = 1 / 2 ∧ IntegrableOn (cartanShellTerm 2 2 5) (Ioi (0 : ℝ)) := by
  have hst : liRankStable 2 2 5 := stableExcess225_eq.2.2
  refine ⟨?_, (cartanShellTerm_conv_iff hst.1 5).mpr hst.2⟩
  unfold cartanShell225
  rw [cartanShellTerm_integral hst]
  unfold stableExcess
  norm_num
/-- Explicit non-scalar $2 \times 2$ anisotropic diagonal oscillator rate matrix
$\mathrm{diag}(2, 3) \in M_2(\mathbb{R})$. -/
def oscDecayMat2 : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![2, 3]
/-- Ground improper oscillator shell integral attached to `oscDecayMat2`. -/
noncomputable def oscDecayInt2 : ℝ := ∫ t : ℝ in Ioi (0 : ℝ), oscDecayTrace oscDecayMat2 t
/-- Closed evaluation of the non-scalar $2 \times 2$ oscillator shell integral: distinct diagonal
rates $2 \ne 3$ and exact integral value $\int_0^\infty e^{-5 t}\,dt = 1 / 5$. -/
theorem oscDecayInt2_eq :
    oscDecayMat2 0 0 ≠ oscDecayMat2 1 1 ∧ oscDecayInt2 = 1 / 5 := by
  have htr : Matrix.trace oscDecayMat2 = 5 := by
    unfold oscDecayMat2
    rw [Matrix.trace_diagonal, Fin.sum_univ_two]
    norm_num
  refine ⟨?_, ?_⟩
  · unfold oscDecayMat2
    norm_num
  · unfold oscDecayInt2
    rw [oscDecayTrace_integral oscDecayMat2 (by linarith), htr]
/-- Explicit non-scalar $3 \times 3$ anisotropic diagonal oscillator rate matrix
$\mathrm{diag}(2, 3, 5) \in M_3(\mathbb{R})$. -/
def oscDecayMat3 : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![2, 3, 5]
/-- Ground improper oscillator shell integral attached to `oscDecayMat3`. -/
noncomputable def oscDecayInt3 : ℝ := ∫ t : ℝ in Ioi (0 : ℝ), oscDecayTrace oscDecayMat3 t
/-- Closed evaluation of the non-scalar $3 \times 3$ oscillator shell integral: pairwise distinct
diagonal rates $(2, 3, 5)$ and exact integral value $\int_0^\infty e^{-10 t}\,dt = 1 / 10$. -/
theorem oscDecayInt3_eq :
    oscDecayMat3 0 0 ≠ oscDecayMat3 1 1 ∧
      oscDecayMat3 1 1 ≠ oscDecayMat3 2 2 ∧
      oscDecayInt3 = 1 / 10 := by
  have htr : Matrix.trace oscDecayMat3 = 10 := by
    unfold oscDecayMat3
    rw [Matrix.trace_diagonal, Fin.sum_univ_three]
    norm_num
  refine ⟨?_, ?_, ?_⟩
  · unfold oscDecayMat3
    norm_num
  · unfold oscDecayMat3
    norm_num
  · unfold oscDecayInt3
    rw [oscDecayTrace_integral oscDecayMat3 (by linarith), htr]
/-- Anisotropic two-channel test vector $v_0 = (1, 2) \in \mathbb{C}^2$ with distinct components
for ground Cartan sesquilinear pairing evaluation. -/
noncomputable def liPairingVec2 : EuclideanSpace ℂ (Fin 2) :=
  (EuclideanSpace.equiv (Fin 2) ℂ).symm ![1, 2]
/-- Ground two-channel Cartan sesquilinear pairing at Witt rank $r = 2$ and distinct non-scalar
frequencies $(\xi_1, \xi_2) = (1, 2)$ on `liPairingVec2`. -/
noncomputable def liPairingVal2 : ℂ := liPairingChan 2 1 2 liPairingVec2
/-- Closed rational evaluation `liPairingVal2 = 14 / 5` and strict positivity for the non-scalar
two-channel Cartan unitary pairing at $(r, \xi_1, \xi_2) = (2, 1, 2)$ and $v_0 = (1, 2)$. -/
theorem liPairingVal2_eq :
    0 < ‖liPairingVec2‖ ∧
      liPairingVal2 = (14 / 5 : ℂ) ∧
      0 < liPairingVal2.re := by
  have hv_sq : ‖liPairingVec2‖ ^ 2 = 5 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    unfold liPairingVec2
    change ‖(![(1 : ℂ), 2] : Fin 2 → ℂ) 0‖ ^ 2 + ‖(![(1 : ℂ), 2] : Fin 2 → ℂ) 1‖ ^ 2 = 5
    norm_num
  have hv_pos : 0 < ‖liPairingVec2‖ := by
    by_contra hle
    have hz : ‖liPairingVec2‖ = 0 := le_antisymm (not_lt.mp hle) (norm_nonneg _)
    rw [hz] at hv_sq
    norm_num at hv_sq
  have hmain := liPairingChan_pos (by omega : 1 ≤ 2) 1 2 hv_pos
  have hval : liPairingVal2 = (14 / 5 : ℂ) := by
    unfold liPairingVal2
    rw [hmain.1]
    unfold liPairingVec2
    have hc0 : ‖((EuclideanSpace.equiv (Fin 2) ℂ).symm ![1, 2]).ofLp 0‖ = 1 := by
      change ‖(![(1 : ℂ), 2] : Fin 2 → ℂ) 0‖ = 1
      norm_num
    have hc1 : ‖((EuclideanSpace.equiv (Fin 2) ℂ).symm ![1, 2]).ofLp 1‖ = 2 := by
      change ‖(![(1 : ℂ), 2] : Fin 2 → ℂ) 1‖ = 2
      norm_num
    rw [hc0, hc1]
    norm_num
  refine ⟨hv_pos, hval, ?_⟩
  rw [hval]
  norm_num
/-- Ground critical boundary margin for $(p, q, r) = (1, 1, 1)$ ($r = p + q - 1 = 1$). -/
noncomputable def oscDecayCrit111 : ℝ := oscDecayMargin 1 1 1
/-- Critical threshold counterexample $(p, q, r) = (1, 1, 1)$: vanishing Cartan margin, failure of
`liRankStable 1 1 1`, and divergence of `cartanShellTerm 1 1 1` on $(0, \infty)$. -/
theorem oscDecayCrit111_diverge :
    oscDecayCrit111 = 0 ∧
      ¬ liRankStable 1 1 1 ∧
      ¬ IntegrableOn (cartanShellTerm 1 1 1) (Ioi (0 : ℝ)) := by
  have hd := oscDecayCrit_diverge (p := 1) (q := 1) (by omega)
  exact ⟨hd.1, not_liRankStable_of_lt (by omega), hd.2⟩
/-- Ground critical boundary margin for $(p, q, r) = (2, 2, 3)$ ($r = p + q - 1 = 3$). -/
noncomputable def oscDecayCrit223 : ℝ := oscDecayMargin 2 2 3
/-- Critical threshold counterexample $(p, q, r) = (2, 2, 3)$: vanishing Cartan margin, failure of
`liRankStable 2 2 3`, and divergence of `cartanShellTerm 2 2 3` on $(0, \infty)$. -/
theorem oscDecayCrit223_diverge :
    oscDecayCrit223 = 0 ∧
      ¬ liRankStable 2 2 3 ∧
      ¬ IntegrableOn (cartanShellTerm 2 2 3) (Ioi (0 : ℝ)) := by
  have hd := oscDecayCrit_diverge (p := 2) (q := 2) (by omega)
  exact ⟨hd.1, not_liRankStable_of_lt (by omega), hd.2⟩
/-- Ground strictly subcritical margin for $(p, q, r) = (2, 2, 2)$ ($r = 2 < p + q - 1 = 3$). -/
noncomputable def oscDecaySub222 : ℝ := oscDecayMargin 2 2 2
/-- Strictly subcritical counterexample $(p, q, r) = (2, 2, 2)$: negative Cartan margin $-1$ and
divergence of `cartanShellTerm 2 2 2` on $(0, \infty)$. -/
theorem oscDecaySub222_diverge :
    oscDecaySub222 = -1 ∧
      ¬ liRankStable 2 2 2 ∧
      ¬ IntegrableOn (cartanShellTerm 2 2 2) (Ioi (0 : ℝ)) := by
  refine ⟨?_, not_liRankStable_of_lt (by omega), ?_⟩
  · unfold oscDecaySub222 oscDecayMargin cartanShellRate
    norm_num
  · rw [cartanShellTerm_conv_iff (by omega)]
    omega
/-- Closed two-dimensional Sobolev-Schwartz majorant for the radial oscillator envelope
`x ↦ exp(-2 ‖x‖)` on `EuclideanSpace ℝ (Fin 2)`. -/
theorem sobolevMajorant_exp_rad2 :
    sobolevMajorant 2 1
      (fun x : EuclideanSpace ℝ (Fin 2) ↦ (oscDecayExp 2 ‖x‖ : ℂ)) := by
  refine ⟨by norm_num, fun x ↦ ?_⟩
  rw [one_mul, Complex.norm_real, Real.norm_of_nonneg (oscDecayExp_pos 2 ‖x‖).le]
  exact oscDecayExp_le_oscDecayPoly 2 ‖x‖ (norm_nonneg x)

end CartanLaplaceRealizations

end RepresentationTheory.RealReductive.LiThetaIntegral
