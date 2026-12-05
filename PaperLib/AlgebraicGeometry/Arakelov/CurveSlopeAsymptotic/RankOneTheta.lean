module

public import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Set.Card

/-!
# Rank-One Hermitian Lattice Theta Duality and the Sharp Gillet–Soulé Constant

On the compactified arithmetic curve $\overline{\mathrm{Spec}(\mathbb{Z})}$, a rank-one Hermitian
Euclidean lattice of Arakelov degree $d \in \mathbb{R}$ is represented up to isometry by the scaled
lattice $\Lambda_{e^{-d}} := e^{-d}\mathbb{Z} \subset \mathbb{R}$ of covolume $\lambda = e^{-d} > 0$
with first Minkowski successive minimum $\lambda_1(\Lambda_{e^{-d}}) = e^{-d}$ and Euclidean dual
lattice $\Lambda_{e^d} = e^d\mathbb{Z}$ of Arakelov degree $-d$.

Following H. Gillet and C. Soulé (*Israel J. Math.* **74** (1991), 347–357) and J.-B. Bost (*Duke
Math. J.* **82** (1996), 21–70), this module develops the complete rank-one Poisson–theta duality
and sharp discrete lattice-point discrepancy theory:

1. **One-Dimensional Theta Series and Exact Poisson–Jacobi Inversion**: for $t > 0$, the Gaussian
   series $\theta_1(t) = \sum_{n \in \mathbb{Z}} \exp(-\pi t n^2)$ is unconditionally summable,
   satisfies $\theta_1(t) = 1 + 2 \sum_{n=0}^\infty \exp(-\pi t (n + 1)^2)$ and explicit geometric
   two-sided bounds, is strictly antitone on $(0, \infty)$, and obeys $\theta_1(1 / t) =
   \sqrt{t}\,\theta_1(t)$.
2. **Rank-One Analytic Theta Invariants and Exact Theta Riemann–Roch**: setting
   $h^0_\theta(d) := \log \theta_1(e^{-2d})$ and $h^1_\theta(d) := h^0_\theta(-d)$, Poisson–Jacobi
   inversion yields $h^0_\theta(d) - h^1_\theta(d) = d$ for all $d \in \mathbb{R}$, with
   $h^0_\theta(d) > \max(d, 0)$ and strict monotonicity.
3. **Sharp Discrete Rank-One Lattice Counting and the $\log 3$ Gillet–Soulé Constant**: the
   discrete unit-ball section set $\{n \in \mathbb{Z} \mid |n e^{-d}| \le 1\}$ coincides with
   $[-\lfloor e^d \rfloor_+, \lfloor e^d \rfloor_+] \cap \mathbb{Z}$ and admits an explicit shift
   bijection onto $\mathrm{Fin}(2\lfloor e^d \rfloor_+ + 1)$. Defining
   $\widehat{h}^0(d) := \log(2\lfloor e^d \rfloor_+ + 1)$, $\widehat{h}^1(d) := \widehat{h}^0(-d)$,
   and $\widehat{\chi}(d) := \widehat{h}^0(d) - \widehat{h}^1(d)$, we prove Gillet and Soulé's
   sharp bound $|\widehat{\chi}(d) - d| \le \log 3$ (with strict point-by-point inequality
   $|\widehat{\chi}(d) - d| < \log 3$ for all $d \in \mathbb{R}$) and exactness
   $\sup_{d \in \mathbb{R}} |\widehat{\chi}(d) - d| = \log 3$.
4. **Discrete–Analytic $H^0$ Comparison and Tensor-Power Asymptotics**: we prove
   $|\widehat{h}^0(d) - h^0_\theta(d)| \le \pi$ for all $d \in \mathbb{R}$ and deduce
   $\lim_{m \to \infty} \widehat{\chi}(m d) / m = d$ and
   $\lim_{m \to \infty} \widehat{h}^0(m d) / m = \lim_{m \to \infty} h^0_\theta(m d) / m =
   \max(d, 0)$.

## Main declarations

- `RealLatticeTheta.rankOneTheta`, `RealLatticeTheta.summable_exp_neg_pi_mul_int_sq`,
  `RealLatticeTheta.one_lt_rankOneTheta`, `RealLatticeTheta.strictAntiOn_rankOneTheta`,
  `RealLatticeTheta.rankOneTheta_one_div`: one-dimensional Gaussian theta series, summability,
  strict lower bound $> 1$, strict antitonicity on $(0, \infty)$, and exact Poisson–Jacobi
  inversion $\theta_1(1 / t) = \sqrt{t}\,\theta_1(t)$.
- `RealLatticeTheta.thetaH0`, `RealLatticeTheta.thetaH1`, `RealLatticeTheta.thetaEulerChi`,
  `RealLatticeTheta.thetaH0_sub_thetaH1`, `RealLatticeTheta.thetaEulerChi_eq`: rank-one analytic
  theta cohomology invariants and exact rank-one theta Riemann–Roch identity.
- `RealLatticeTheta.discreteSectionSet`, `RealLatticeTheta.discreteSectionFinset`,
  `RealLatticeTheta.discreteSectionCount`, `RealLatticeTheta.discreteSectionEquiv`,
  `RealLatticeTheta.natCard_discreteSectionSet`: discrete unit-ball section set, symmetric interval
  finset, explicit shift bijection onto `Fin (2 * ⌊Real.exp d⌋₊ + 1)`, and exact cardinality.
- `RealLatticeTheta.discreteLogH0`, `RealLatticeTheta.discreteLogH1`,
  `RealLatticeTheta.discreteEulerChi`, `RealLatticeTheta.abs_discreteEulerChi_sub_le_log_three`,
  `RealLatticeTheta.abs_discreteEulerChi_sub_lt_log_three`,
  `RealLatticeTheta.exists_pos_discreteEulerChi_sub_gt_log_three_sub`,
  `RealLatticeTheta.sSup_abs_discreteEulerChi_sub`: Gillet–Soulé's sharp $\log 3$ comparison bound
  and exactness of $\sup_d |\widehat{\chi}(d) - d| = \log 3$.
- `RealLatticeTheta.discreteLogH0_sub_pi_le_thetaH0`,
  `RealLatticeTheta.abs_discreteLogH0_sub_thetaH0_le_pi`,
  `RealLatticeTheta.tendsto_discreteEulerChi_mul_div_atTop`,
  `RealLatticeTheta.tendsto_discreteLogH0_mul_div_atTop`,
  `RealLatticeTheta.tendsto_thetaH0_mul_div_atTop`: uniform discrete-vs-theta $H^0$ comparison and
  tensor-power Euler-characteristic and volume asymptotics.
-/

@[expose] public section

open Filter Set
open scoped Topology

namespace RealLatticeTheta

/-! ### 1. Definitions of Rank-One Theta and Discrete Lattice Invariants -/

/-- One-dimensional Gaussian theta series $\theta_1(t) := \sum_{n \in \mathbb{Z}} \exp(-\pi t n^2)$
associated to the standard unimodular lattice $\mathbb{Z} \subset \mathbb{R}$ at parameter $t$. -/
noncomputable def rankOneTheta (t : ℝ) : ℝ := ∑' n : ℤ, Real.exp (-Real.pi * t * (n : ℝ) ^ 2)

/-- Definitional unfolding of `rankOneTheta t`. -/
lemma rankOneTheta_def (t : ℝ) :
    rankOneTheta t = ∑' n : ℤ, Real.exp (-Real.pi * t * (n : ℝ) ^ 2) := rfl

/-- Smooth van der Geer–Schoof rank-one Arakelov $h^0$ theta invariant
$h^0_\theta(d) := \log \theta_1(e^{-2d})$ of $\Lambda_{e^{-d}} = e^{-d}\mathbb{Z}$. -/
noncomputable def thetaH0 (d : ℝ) : ℝ := Real.log (rankOneTheta (Real.exp (-2 * d)))

/-- Definitional unfolding of `thetaH0 d`. -/
lemma thetaH0_def (d : ℝ) : thetaH0 d = Real.log (rankOneTheta (Real.exp (-2 * d))) := rfl

/-- Smooth rank-one Arakelov $h^1$ theta invariant $h^1_\theta(d) := h^0_\theta(-d)$ attached to
the Euclidean dual lattice $\Lambda_{e^d} = e^d\mathbb{Z}$ of Arakelov degree $-d$. -/
noncomputable def thetaH1 (d : ℝ) : ℝ := thetaH0 (-d)

/-- Definitional unfolding of `thetaH1 d`. -/
lemma thetaH1_def (d : ℝ) : thetaH1 d = thetaH0 (-d) := rfl

/-- Smooth rank-one Arakelov theta Euler characteristic $\chi_\theta(d) := h^0_\theta(d) -
h^1_\theta(d)$. -/
noncomputable def thetaEulerChi (d : ℝ) : ℝ := thetaH0 d - thetaH1 d

/-- Definitional unfolding of `thetaEulerChi d`. -/
lemma thetaEulerChi_def (d : ℝ) : thetaEulerChi d = thetaH0 d - thetaH1 d := rfl

/-- Discrete unit-ball section set $\{n \in \mathbb{Z} \mid |n e^{-d}| \le 1\}$ parameterizing
$\Lambda_{e^{-d}} \cap [-1, 1]$. -/
def discreteSectionSet (d : ℝ) : Set ℤ := {n : ℤ | |(n : ℝ) * Real.exp (-d)| ≤ 1}

/-- Definitional unfolding of `discreteSectionSet d`. -/
lemma discreteSectionSet_def (d : ℝ) :
    discreteSectionSet d = {n : ℤ | |(n : ℝ) * Real.exp (-d)| ≤ 1} := rfl

/-- Explicit symmetric integer interval finset $[-\lfloor e^d \rfloor_+, \lfloor e^d \rfloor_+] \cap
\mathbb{Z}$ realizing `discreteSectionSet d`. -/
noncomputable def discreteSectionFinset (d : ℝ) : Finset ℤ :=
  Finset.Icc (-(⌊Real.exp d⌋₊ : ℤ)) (⌊Real.exp d⌋₊ : ℤ)

/-- Definitional unfolding of `discreteSectionFinset d`. -/
lemma discreteSectionFinset_def (d : ℝ) :
    discreteSectionFinset d = Finset.Icc (-(⌊Real.exp d⌋₊ : ℤ)) (⌊Real.exp d⌋₊ : ℤ) := rfl

/-- Discrete unit-ball section count $N_{\mathrm{disc}}(d) := 2 \lfloor e^d \rfloor_+ + 1$ of
$\Lambda_{e^{-d}} \cap [-1, 1]$. -/
noncomputable def discreteSectionCount (d : ℝ) : ℕ := 2 * ⌊Real.exp d⌋₊ + 1

/-- Definitional unfolding of `discreteSectionCount d`. -/
lemma discreteSectionCount_def (d : ℝ) : discreteSectionCount d = 2 * ⌊Real.exp d⌋₊ + 1 := rfl

/-- Gillet–Soulé discrete logarithmic $h^0$ invariant
$\widehat{h}^0(d) := \log N_{\mathrm{disc}}(d)$ of $\Lambda_{e^{-d}}$ at Arakelov degree $d$. -/
noncomputable def discreteLogH0 (d : ℝ) : ℝ := Real.log (discreteSectionCount d)

/-- Definitional unfolding of `discreteLogH0 d`. -/
lemma discreteLogH0_def (d : ℝ) : discreteLogH0 d = Real.log (discreteSectionCount d) := rfl

/-- Gillet–Soulé discrete logarithmic $h^1$ invariant $\widehat{h}^1(d) := \widehat{h}^0(-d)$ of
the dual rank-one lattice $\Lambda_{e^d}$. -/
noncomputable def discreteLogH1 (d : ℝ) : ℝ := discreteLogH0 (-d)

/-- Definitional unfolding of `discreteLogH1 d`. -/
lemma discreteLogH1_def (d : ℝ) : discreteLogH1 d = discreteLogH0 (-d) := rfl

/-- Gillet–Soulé discrete rank-one Euler characteristic
$\widehat{\chi}(d) := \widehat{h}^0(d) - \widehat{h}^1(d)$. -/
noncomputable def discreteEulerChi (d : ℝ) : ℝ := discreteLogH0 d - discreteLogH1 d

/-- Definitional unfolding of `discreteEulerChi d`. -/
lemma discreteEulerChi_def (d : ℝ) : discreteEulerChi d = discreteLogH0 d - discreteLogH1 d := rfl

/-- Dualizing twice restores `thetaH0`: $h^1_\theta(-d) = h^0_\theta(d)$. -/
@[simp] lemma thetaH1_neg (d : ℝ) : thetaH1 (-d) = thetaH0 d := by rw [thetaH1_def, neg_neg]

/-- Skew-symmetry of `thetaEulerChi` under lattice duality $d \mapsto -d$. -/
lemma thetaEulerChi_neg (d : ℝ) : thetaEulerChi (-d) = -thetaEulerChi d := by
  rw [thetaEulerChi_def, thetaEulerChi_def, thetaH1_neg, thetaH1_def, neg_sub]

/-- Vanishing of `thetaEulerChi` at the self-dual unimodular lattice $d = 0$. -/
lemma thetaEulerChi_zero : thetaEulerChi 0 = 0 := by
  rw [thetaEulerChi_def, thetaH1_def, neg_zero, sub_self]

/-- Dualizing twice restores `discreteLogH0`: $\widehat{h}^1(-d) = \widehat{h}^0(d)$. -/
@[simp] lemma discreteLogH1_neg (d : ℝ) : discreteLogH1 (-d) = discreteLogH0 d := by
  rw [discreteLogH1_def, neg_neg]

/-- Skew-symmetry of `discreteEulerChi` under lattice duality $d \mapsto -d$. -/
@[simp] lemma discreteEulerChi_neg (d : ℝ) : discreteEulerChi (-d) = -discreteEulerChi d := by
  rw [discreteEulerChi_def, discreteEulerChi_def, discreteLogH1_neg, discreteLogH1_def, neg_sub]

/-- At degree $d = 0$ ($\Lambda_1 = \mathbb{Z}$), $\mathbb{Z} \cap [-1, 1] = \{-1, 0, 1\}$ has
cardinality $3$. -/
@[simp] lemma discreteSectionCount_zero : discreteSectionCount 0 = 3 := by
  rw [discreteSectionCount_def, Real.exp_zero, Nat.floor_one]

/-- At degree $d = 0$, $\widehat{h}^0(0) = \log 3$. -/
@[simp] lemma discreteLogH0_zero : discreteLogH0 0 = Real.log 3 := by
  rw [discreteLogH0_def, discreteSectionCount_zero, Nat.cast_ofNat]

/-- At degree $d = 0$, $\widehat{h}^1(0) = \log 3$. -/
@[simp] lemma discreteLogH1_zero : discreteLogH1 0 = Real.log 3 := by
  rw [discreteLogH1_def, neg_zero, discreteLogH0_zero]

/-- Vanishing of `discreteEulerChi` at degree $d = 0$. -/
@[simp] lemma discreteEulerChi_zero : discreteEulerChi 0 = 0 := by
  rw [discreteEulerChi_def, discreteLogH0_zero, discreteLogH1_zero, sub_self]

/-! ### 2. Gaussian Summability, Geometric Bounds, and Strict Antitonicity -/

private lemma exp_neg_pi_mul_lt_one {t : ℝ} (ht : 0 < t) : Real.exp (-Real.pi * t) < 1 := by
  rw [Real.exp_lt_one_iff, neg_mul, neg_lt_zero]
  exact mul_pos Real.pi_pos ht

private lemma exp_neg_pi_mul_succ_sq_le_geom {t : ℝ} (ht : 0 < t) (n : ℕ) :
    Real.exp (-Real.pi * t * ((n : ℝ) + 1) ^ 2) ≤
      Real.exp (-Real.pi * t) * Real.exp (-Real.pi * t) ^ n := by
  rw [← pow_succ', ← Real.exp_nat_mul]
  apply Real.exp_le_exp.mpr
  have hn_le : ((n + 1 : ℕ) : ℝ) ≤ ((n : ℝ) + 1) ^ 2 := by
    have hnat : n + 1 ≤ (n + 1) ^ 2 := Nat.le_self_pow two_ne_zero (n + 1)
    exact_mod_cast hnat
  have hpi : 0 ≤ Real.pi * t := (mul_pos Real.pi_pos ht).le
  have hmul : Real.pi * t * ((n + 1 : ℕ) : ℝ) ≤ Real.pi * t * ((n : ℝ) + 1) ^ 2 :=
    mul_le_mul_of_nonneg_left hn_le hpi
  push_cast at hmul ⊢
  have hrew : ((n : ℝ) + 1) * (-Real.pi * t) = -(Real.pi * t * ((n : ℝ) + 1)) := by ring
  have hrew2 : -Real.pi * t * ((n : ℝ) + 1) ^ 2 = -(Real.pi * t * ((n : ℝ) + 1) ^ 2) := by ring
  linarith

private lemma four_lt_exp_pi : (4 : ℝ) < Real.exp Real.pi := by
  have hhalf_ne : Real.pi / 2 ≠ 0 := (half_pos Real.pi_pos).ne'
  have h2 : (2 : ℝ) < Real.exp (Real.pi / 2) := by
    have hle : (2 : ℝ) ≤ Real.pi / 2 + 1 := by linarith [Real.two_le_pi]
    exact hle.trans_lt (Real.add_one_lt_exp hhalf_ne)
  have hmul : (4 : ℝ) < Real.exp (Real.pi / 2) * Real.exp (Real.pi / 2) := by nlinarith
  have hexp_add : Real.exp (Real.pi / 2) * Real.exp (Real.pi / 2) = Real.exp Real.pi := by
    rw [← Real.exp_add, add_halves]
  rwa [hexp_add] at hmul

/-- Summability of the positive-integer Gaussian tail $n \mapsto \exp(-\pi t (n + 1)^2)$ for
$t > 0$. -/
theorem summable_exp_neg_pi_mul_succ_sq {t : ℝ} (ht : 0 < t) :
    Summable (fun n : ℕ ↦ Real.exp (-Real.pi * t * ((n : ℝ) + 1) ^ 2)) := by
  have hgeom : Summable (fun n : ℕ ↦ Real.exp (-Real.pi * t) * Real.exp (-Real.pi * t) ^ n) :=
    (summable_geometric_of_lt_one (Real.exp_pos _).le (exp_neg_pi_mul_lt_one ht)).mul_left _
  exact Summable.of_nonneg_of_le (fun _ ↦ (Real.exp_pos _).le)
    (exp_neg_pi_mul_succ_sq_le_geom ht) hgeom

/-- Unconditional summability of the one-dimensional Gaussian theta series
$n \mapsto \exp(-\pi t n^2)$ over $\mathbb{Z}$ for every $t > 0$. -/
theorem summable_exp_neg_pi_mul_int_sq {t : ℝ} (ht : 0 < t) :
    Summable (fun n : ℤ ↦ Real.exp (-Real.pi * t * (n : ℝ) ^ 2)) := by
  let f : ℤ → ℝ := fun n ↦ Real.exp (-Real.pi * t * (n : ℝ) ^ 2)
  have hpos : Summable (fun n : ℕ ↦ f ((n : ℤ) + 1)) := by
    refine (summable_exp_neg_pi_mul_succ_sq ht).congr (fun n ↦ ?_)
    dsimp only [f]
    push_cast
    rfl
  have hneg : Summable (fun n : ℕ ↦ f (-((n : ℤ) + 1))) := by
    refine hpos.congr (fun n ↦ ?_)
    dsimp only [f]
    rw [Int.cast_neg, neg_sq]
  exact Summable.of_add_one_of_neg_add_one hpos hneg

/-- Positive-integer decomposition $\theta_1(t) = 1 + 2 \sum_{n=0}^\infty \exp(-\pi t (n + 1)^2)$
for $t > 0$. -/
theorem rankOneTheta_eq_one_add_two_mul_tsum_nat {t : ℝ} (ht : 0 < t) :
    rankOneTheta t = 1 + 2 * ∑' n : ℕ, Real.exp (-Real.pi * t * ((n : ℝ) + 1) ^ 2) := by
  let f : ℤ → ℝ := fun n ↦ Real.exp (-Real.pi * t * (n : ℝ) ^ 2)
  have hpos : Summable (fun n : ℕ ↦ f ((n : ℤ) + 1)) := by
    refine (summable_exp_neg_pi_mul_succ_sq ht).congr (fun n ↦ ?_)
    dsimp only [f]
    push_cast
    rfl
  have hneg : Summable (fun n : ℕ ↦ f (-((n : ℤ) + 1))) := by
    refine hpos.congr (fun n ↦ ?_)
    dsimp only [f]
    rw [Int.cast_neg, neg_sq]
  have hf0 : f 0 = 1 := by
    dsimp only [f]
    rw [Int.cast_zero, sq, mul_zero, mul_zero, Real.exp_zero]
  have hpos_eq :
      (∑' n : ℕ, f ((n : ℤ) + 1)) = ∑' n : ℕ, Real.exp (-Real.pi * t * ((n : ℝ) + 1) ^ 2) := by
    refine tsum_congr (fun n ↦ ?_)
    dsimp only [f]
    push_cast
    rfl
  have hneg_eq :
      (∑' n : ℕ, f (-((n : ℤ) + 1))) = ∑' n : ℕ, Real.exp (-Real.pi * t * ((n : ℝ) + 1) ^ 2) := by
    refine tsum_congr (fun n ↦ ?_)
    dsimp only [f]
    rw [Int.cast_neg, neg_sq]
    push_cast
    rfl
  change (∑' n : ℤ, f n) = _
  rw [tsum_of_add_one_of_neg_add_one hpos hneg, hf0, hpos_eq, hneg_eq]
  ring

/-- Explicit two-term lower bound $1 + 2 e^{-\pi t} \le \theta_1(t)$ from $n \in \{-1, 0, 1\}$ for
every $t > 0$. -/
theorem one_add_two_mul_exp_neg_pi_le_rankOneTheta {t : ℝ} (ht : 0 < t) :
    1 + 2 * Real.exp (-Real.pi * t) ≤ rankOneTheta t := by
  rw [rankOneTheta_eq_one_add_two_mul_tsum_nat ht]
  have h0 :
      Real.exp (-Real.pi * t) ≤ ∑' n : ℕ, Real.exp (-Real.pi * t * ((n : ℝ) + 1) ^ 2) := by
    have hle :=
      (summable_exp_neg_pi_mul_succ_sq ht).sum_le_tsum ({0} : Finset ℕ)
        (fun _ _ ↦ (Real.exp_pos _).le)
    simpa only [Finset.sum_singleton, Nat.cast_zero, zero_add, one_pow, mul_one] using hle
  linarith

/-- Strict lower bound $1 < \theta_1(t)$ for every $t > 0$. -/
theorem one_lt_rankOneTheta {t : ℝ} (ht : 0 < t) : 1 < rankOneTheta t := by
  have hpos : 0 < Real.exp (-Real.pi * t) := Real.exp_pos _
  linarith [one_add_two_mul_exp_neg_pi_le_rankOneTheta ht]

/-- Strict positivity $0 < \theta_1(t)$ for every $t > 0$. -/
theorem rankOneTheta_pos {t : ℝ} (ht : 0 < t) : 0 < rankOneTheta t :=
  zero_lt_one.trans (one_lt_rankOneTheta ht)

/-- Explicit geometric tail bound $\theta_1(t) - 1 \le 2 e^{-\pi t} / (1 - e^{-\pi t})$ for
$t > 0$. -/
theorem rankOneTheta_sub_one_le {t : ℝ} (ht : 0 < t) :
    rankOneTheta t - 1 ≤ 2 * Real.exp (-Real.pi * t) / (1 - Real.exp (-Real.pi * t)) := by
  rw [rankOneTheta_eq_one_add_two_mul_tsum_nat ht, add_sub_cancel_left]
  have hq0 : 0 ≤ Real.exp (-Real.pi * t) := (Real.exp_pos _).le
  have hq1 : Real.exp (-Real.pi * t) < 1 := exp_neg_pi_mul_lt_one ht
  have hhas :
      HasSum (fun n : ℕ ↦ Real.exp (-Real.pi * t) * Real.exp (-Real.pi * t) ^ n)
        (Real.exp (-Real.pi * t) / (1 - Real.exp (-Real.pi * t))) := by
    rw [div_eq_mul_inv]
    exact (hasSum_geometric_of_lt_one hq0 hq1).mul_left _
  have htsum :
      (∑' n : ℕ, Real.exp (-Real.pi * t * ((n : ℝ) + 1) ^ 2)) ≤
        Real.exp (-Real.pi * t) / (1 - Real.exp (-Real.pi * t)) := by
    rw [← hhas.tsum_eq]
    exact (summable_exp_neg_pi_mul_succ_sq ht).tsum_le_tsum
      (exp_neg_pi_mul_succ_sq_le_geom ht) hhas.summable
  calc
    2 * ∑' n : ℕ, Real.exp (-Real.pi * t * ((n : ℝ) + 1) ^ 2) ≤
        2 * (Real.exp (-Real.pi * t) / (1 - Real.exp (-Real.pi * t))) := by linarith
    _ = 2 * Real.exp (-Real.pi * t) / (1 - Real.exp (-Real.pi * t)) := (mul_div_assoc _ _ _).symm

/-- Asymptotic convergence $\lim_{t \to +\infty} \theta_1(t) = 1$. -/
theorem tendsto_rankOneTheta_atTop : Tendsto rankOneTheta atTop (𝓝 1) := by
  have hexp : Tendsto (fun t : ℝ ↦ Real.exp (-Real.pi * t)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr Real.pi_pos))
  have hmaj :
      Tendsto (fun t : ℝ ↦ 1 + 2 * Real.exp (-Real.pi * t) / (1 - Real.exp (-Real.pi * t)))
        atTop (𝓝 1) := by
    have hnum : Tendsto (fun t : ℝ ↦ 2 * Real.exp (-Real.pi * t)) atTop (𝓝 0) := by
      simpa only [mul_zero] using hexp.const_mul (2 : ℝ)
    have hden : Tendsto (fun t : ℝ ↦ 1 - Real.exp (-Real.pi * t)) atTop (𝓝 1) := by
      simpa only [sub_zero] using tendsto_const_nhds.sub hexp
    have hdiv :
        Tendsto (fun t : ℝ ↦ 2 * Real.exp (-Real.pi * t) / (1 - Real.exp (-Real.pi * t)))
          atTop (𝓝 (0 / 1)) :=
      Filter.Tendsto.div hnum hden one_ne_zero
    rw [zero_div] at hdiv
    simpa only [add_zero] using tendsto_const_nhds.add hdiv
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hmaj ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    exact (one_lt_rankOneTheta ht).le
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    linarith [rankOneTheta_sub_one_le ht]

/-- Explicit numerical upper bound $\theta_1(1) < 2$ at the self-dual point $t = 1$. -/
theorem rankOneTheta_one_lt_two : rankOneTheta 1 < 2 := by
  have hpi4 : (4 : ℝ) < Real.exp Real.pi := four_lt_exp_pi
  have hprod : Real.exp (-Real.pi) * Real.exp Real.pi = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have hexp_pos : 0 < Real.exp (-Real.pi) := Real.exp_pos _
  have hexp_lt : Real.exp (-Real.pi) < 1 / 4 := by nlinarith
  have hden_pos : 0 < 1 - Real.exp (-Real.pi) := by linarith
  have hbound := rankOneTheta_sub_one_le zero_lt_one
  rw [mul_one] at hbound
  have hfrac : 2 * Real.exp (-Real.pi) / (1 - Real.exp (-Real.pi)) < 1 := by
    rw [div_lt_one hden_pos]
    linarith
  linarith

/-- Pairwise strict antitonicity $\theta_1(t_2) < \theta_1(t_1)$ whenever $0 < t_1 < t_2$. -/
theorem rankOneTheta_lt_rankOneTheta {t₁ t₂ : ℝ} (ht₁ : 0 < t₁) (h : t₁ < t₂) :
    rankOneTheta t₂ < rankOneTheta t₁ := by
  have ht₂ : 0 < t₂ := ht₁.trans h
  rw [rankOneTheta_def, rankOneTheta_def]
  refine Summable.tsum_lt_tsum (i := (1 : ℤ)) ?_ ?_
    (summable_exp_neg_pi_mul_int_sq ht₂) (summable_exp_neg_pi_mul_int_sq ht₁)
  · intro n
    apply Real.exp_le_exp.mpr
    have hmul : Real.pi * t₁ * (n : ℝ) ^ 2 ≤ Real.pi * t₂ * (n : ℝ) ^ 2 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h.le Real.pi_pos.le) (sq_nonneg _)
    linarith
  · apply Real.exp_lt_exp.mpr
    simp only [Int.cast_one, one_pow, mul_one, neg_mul, neg_lt_neg_iff]
    exact mul_lt_mul_of_pos_left h Real.pi_pos

/-- Strict antitonicity of `rankOneTheta` on $(0, \infty)$. -/
theorem strictAntiOn_rankOneTheta : StrictAntiOn rankOneTheta (Ioi 0) :=
  fun _ ht₁ _ _ h ↦ rankOneTheta_lt_rankOneTheta ht₁ h

/-- Non-strict antitonicity of `rankOneTheta` on $(0, \infty)$. -/
theorem antitoneOn_rankOneTheta : AntitoneOn rankOneTheta (Ioi 0) :=
  strictAntiOn_rankOneTheta.antitoneOn

/-- Pairwise monotonicity $\theta_1(t_2) \le \theta_1(t_1)$ whenever $0 < t_1 \le t_2$. -/
theorem rankOneTheta_le_rankOneTheta {t₁ t₂ : ℝ} (ht₁ : 0 < t₁) (h : t₁ ≤ t₂) :
    rankOneTheta t₂ ≤ rankOneTheta t₁ :=
  antitoneOn_rankOneTheta ht₁ (ht₁.trans_le h) h

/-! ### 3. Exact Poisson–Jacobi Inversion and Rank-One Theta Riemann–Roch -/

/-- **Exact Poisson–Jacobi Theta Inversion**: for every $t > 0$,
$\theta_1(1 / t) = \sqrt{t}\,\theta_1(t)$. -/
theorem rankOneTheta_one_div {t : ℝ} (ht : 0 < t) :
    rankOneTheta (1 / t) = Real.sqrt t * rankOneTheta t := by
  have hpoisson := Real.tsum_exp_neg_mul_int_sq (one_div_pos.mpr ht)
  have hlhs :
      (∑' n : ℤ, Real.exp (-Real.pi * (1 / t) * (n : ℝ) ^ 2)) = rankOneTheta (1 / t) := rfl
  have hrhs_sum :
      (∑' n : ℤ, Real.exp (-Real.pi / (1 / t) * (n : ℝ) ^ 2)) = rankOneTheta t := by
    rw [rankOneTheta_def]
    refine tsum_congr (fun n ↦ ?_)
    congr 1
    have ht_ne : t ≠ 0 := ht.ne'
    field_simp
  have hfactor : (1 : ℝ) / (1 / t) ^ (1 / 2 : ℝ) = Real.sqrt t := by
    rw [one_div t, Real.inv_rpow ht.le, one_div, inv_inv, ← Real.sqrt_eq_rpow]
  rw [hlhs, hrhs_sum, hfactor] at hpoisson
  exact hpoisson

/-- Inverse-notation form $\theta_1(t^{-1}) = \sqrt{t}\,\theta_1(t)$ for $t > 0$. -/
theorem rankOneTheta_inv {t : ℝ} (ht : 0 < t) :
    rankOneTheta t⁻¹ = Real.sqrt t * rankOneTheta t := by
  rw [← one_div, rankOneTheta_one_div ht]

/-- Reciprocal form $\theta_1(t) = (1 / \sqrt{t})\,\theta_1(1 / t)$ for $t > 0$. -/
theorem rankOneTheta_eq_inv_sqrt_mul_one_div {t : ℝ} (ht : 0 < t) :
    rankOneTheta t = (1 / Real.sqrt t) * rankOneTheta (1 / t) := by
  have hsqrt_ne : Real.sqrt t ≠ 0 := (Real.sqrt_pos.mpr ht).ne'
  rw [rankOneTheta_one_div ht, ← mul_assoc, one_div_mul_cancel hsqrt_ne, one_mul]

/-- Multiplicative Arakelov functional equation $\theta_1(e^{-2d}) = e^d\,\theta_1(e^{2d})$ for
every $d \in \mathbb{R}$. -/
theorem rankOneTheta_exp_neg_two_mul (d : ℝ) :
    rankOneTheta (Real.exp (-2 * d)) = Real.exp d * rankOneTheta (Real.exp (2 * d)) := by
  have hexp_inv : Real.exp (-2 * d) = 1 / Real.exp (2 * d) := by
    rw [neg_mul, Real.exp_neg, one_div]
  have hsqrt_exp : Real.sqrt (Real.exp (2 * d)) = Real.exp d := by
    have hsq : Real.exp (2 * d) = Real.exp d ^ 2 := by rw [← Real.exp_nat_mul, Nat.cast_ofNat]
    rw [hsq, Real.sqrt_sq (Real.exp_pos d).le]
  rw [hexp_inv, rankOneTheta_one_div (Real.exp_pos (2 * d)), hsqrt_exp]

/-- Strict positivity $0 < h^0_\theta(d)$ for every Arakelov degree $d \in \mathbb{R}$. -/
theorem thetaH0_pos (d : ℝ) : 0 < thetaH0 d :=
  Real.log_pos (one_lt_rankOneTheta (Real.exp_pos (-2 * d)))

/-- Strict positivity $0 < h^1_\theta(d)$ for every Arakelov degree $d \in \mathbb{R}$. -/
theorem thetaH1_pos (d : ℝ) : 0 < thetaH1 d := thetaH0_pos (-d)

/-- Strict monotonicity of `thetaH0` across all Arakelov degrees $d \in \mathbb{R}$. -/
theorem strictMono_thetaH0 : StrictMono thetaH0 := by
  intro d₁ d₂ hd
  rw [thetaH0_def, thetaH0_def]
  have hexp_lt : Real.exp (-2 * d₂) < Real.exp (-2 * d₁) := Real.exp_lt_exp.mpr (by linarith)
  exact Real.log_lt_log (rankOneTheta_pos (Real.exp_pos (-2 * d₁)))
    (rankOneTheta_lt_rankOneTheta (Real.exp_pos (-2 * d₂)) hexp_lt)

/-- Non-strict monotonicity of `thetaH0`. -/
theorem monotone_thetaH0 : Monotone thetaH0 := strictMono_thetaH0.monotone

/-- Strict antitonicity of `thetaH1` across all Arakelov degrees $d \in \mathbb{R}$. -/
theorem strictAnti_thetaH1 : StrictAnti thetaH1 :=
  fun _ _ hd ↦ strictMono_thetaH0 (neg_lt_neg hd)

/-- Non-strict antitonicity of `thetaH1`. -/
theorem antitone_thetaH1 : Antitone thetaH1 := strictAnti_thetaH1.antitone

/-- **Exact Rank-One Theta Riemann–Roch Identity**: for every $d \in \mathbb{R}$,
$h^0_\theta(d) - h^1_\theta(d) = d$. -/
theorem thetaH0_sub_thetaH1 (d : ℝ) : thetaH0 d - thetaH1 d = d := by
  have htheta_pos : 0 < rankOneTheta (Real.exp (2 * d)) :=
    rankOneTheta_pos (Real.exp_pos (2 * d))
  have h0_eq : thetaH0 d = d + thetaH1 d := by
    rw [thetaH0_def, rankOneTheta_exp_neg_two_mul d,
      Real.log_mul (Real.exp_pos d).ne' htheta_pos.ne', Real.log_exp, thetaH1_def, thetaH0_def]
    ring_nf
  linarith

/-- The smooth rank-one theta Euler characteristic coincides identically with the Arakelov degree:
$\chi_\theta(d) = d$ for every $d \in \mathbb{R}$. -/
@[simp] theorem thetaEulerChi_eq (d : ℝ) : thetaEulerChi d = d := thetaH0_sub_thetaH1 d

/-- Strict lower bound $d < h^0_\theta(d)$ for every $d \in \mathbb{R}$. -/
theorem lt_thetaH0 (d : ℝ) : d < thetaH0 d := by
  linarith [thetaH0_sub_thetaH1 d, thetaH1_pos d]

/-- Combined strict lower bound $\max(d, 0) < h^0_\theta(d)$ for every $d \in \mathbb{R}$. -/
theorem max_lt_thetaH0 (d : ℝ) : max d 0 < thetaH0 d :=
  max_lt (lt_thetaH0 d) (thetaH0_pos d)

/-- Explicit upper bound $h^0_\theta(0) < \log 2$ at degree $d = 0$. -/
theorem thetaH0_zero_lt_log_two : thetaH0 0 < Real.log 2 := by
  rw [thetaH0_def, mul_zero, Real.exp_zero]
  exact Real.log_lt_log (rankOneTheta_pos zero_lt_one) rankOneTheta_one_lt_two

/-! ### 4. Discrete Unit-Ball Lattice Counting, Explicit Bijection, and First Minimum -/

/-- Membership unfolding for `discreteSectionSet d`. -/
lemma mem_discreteSectionSet_iff (d : ℝ) (n : ℤ) :
    n ∈ discreteSectionSet d ↔ |(n : ℝ) * Real.exp (-d)| ≤ 1 := Iff.rfl

/-- Zero always belongs to `discreteSectionSet d`. -/
@[simp] lemma zero_mem_discreteSectionSet (d : ℝ) : (0 : ℤ) ∈ discreteSectionSet d := by
  simp [discreteSectionSet_def]

/-- Symmetry of `discreteSectionSet d` under integer negation $n \mapsto -n$. -/
@[simp] lemma neg_mem_discreteSectionSet_iff (d : ℝ) (n : ℤ) :
    -n ∈ discreteSectionSet d ↔ n ∈ discreteSectionSet d := by
  simp only [mem_discreteSectionSet_iff, Int.cast_neg, neg_mul, abs_neg]

/-- Equivalence between $|n e^{-d}| \le 1$ and $|n : \mathbb{R}| \le e^d$. -/
lemma abs_mul_exp_neg_le_one_iff (d : ℝ) (n : ℤ) :
    |(n : ℝ) * Real.exp (-d)| ≤ 1 ↔ |(n : ℝ)| ≤ Real.exp d := by
  rw [abs_mul, abs_of_pos (Real.exp_pos (-d)), Real.exp_neg, ← div_eq_mul_inv,
    div_le_one (Real.exp_pos d)]

/-- Characterization of `discreteSectionSet d` via `n.natAbs ≤ ⌊Real.exp d⌋₊`. -/
theorem mem_discreteSectionSet_iff_natAbs_le_floor (d : ℝ) (n : ℤ) :
    n ∈ discreteSectionSet d ↔ n.natAbs ≤ ⌊Real.exp d⌋₊ := by
  rw [mem_discreteSectionSet_iff, abs_mul_exp_neg_le_one_iff]
  have hcast : |(n : ℝ)| = (n.natAbs : ℝ) := by
    rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
  rw [hcast, Nat.le_floor_iff (Real.exp_nonneg d)]

/-- Characterization of `discreteSectionSet d` as the symmetric interval
$-(\lfloor e^d \rfloor_+ : \mathbb{Z}) \le n \le (\lfloor e^d \rfloor_+ : \mathbb{Z})$. -/
theorem mem_discreteSectionSet_iff_mem_Icc (d : ℝ) (n : ℤ) :
    n ∈ discreteSectionSet d ↔ -(⌊Real.exp d⌋₊ : ℤ) ≤ n ∧ n ≤ (⌊Real.exp d⌋₊ : ℤ) := by
  rw [mem_discreteSectionSet_iff_natAbs_le_floor]
  lia

/-- Zero always belongs to `discreteSectionFinset d`. -/
@[simp] lemma zero_mem_discreteSectionFinset (d : ℝ) : (0 : ℤ) ∈ discreteSectionFinset d := by
  rw [discreteSectionFinset_def, Finset.mem_Icc]
  lia

/-- Membership equivalence between `discreteSectionFinset d` and $|n e^{-d}| \le 1$. -/
theorem mem_discreteSectionFinset_iff (d : ℝ) (n : ℤ) :
    n ∈ discreteSectionFinset d ↔ |(n : ℝ) * Real.exp (-d)| ≤ 1 := by
  rw [discreteSectionFinset_def, Finset.mem_Icc, ← mem_discreteSectionSet_iff_mem_Icc,
    mem_discreteSectionSet_iff]

/-- The coercion of `discreteSectionFinset d` to `Set ℤ` equals `{n : ℤ | |n * e^{-d}| ≤ 1}`. -/
@[simp] theorem coe_discreteSectionFinset (d : ℝ) :
    (discreteSectionFinset d : Set ℤ) = {n : ℤ | |(n : ℝ) * Real.exp (-d)| ≤ 1} := by
  ext n
  simpa only [Finset.mem_coe, Set.mem_ofPred_eq] using mem_discreteSectionFinset_iff d n

/-- Equality `(discreteSectionFinset d : Set ℤ) = discreteSectionSet d`. -/
lemma coe_discreteSectionFinset_eq_discreteSectionSet (d : ℝ) :
    (discreteSectionFinset d : Set ℤ) = discreteSectionSet d := coe_discreteSectionFinset d

/-- Exact cardinality `(discreteSectionFinset d).card = 2 * ⌊Real.exp d⌋₊ + 1`. -/
@[simp] theorem card_discreteSectionFinset (d : ℝ) :
    (discreteSectionFinset d).card = discreteSectionCount d := by
  rw [discreteSectionFinset_def, Int.card_Icc, discreteSectionCount_def]
  lia

/-- Finiteness of the discrete unit-ball section set `{n : ℤ | |(n : ℝ) * Real.exp (-d)| ≤ 1}`. -/
theorem discreteSectionSet_finite (d : ℝ) :
    {n : ℤ | |(n : ℝ) * Real.exp (-d)| ≤ 1}.Finite := by
  rw [← coe_discreteSectionFinset d]
  exact Finset.finite_toSet (discreteSectionFinset d)

/-- Explicit order-preserving shift bijection between `{n : ℤ | |(n : ℝ) * Real.exp (-d)| ≤ 1}`
(representing $\Lambda_{e^{-d}} \cap [-1, 1]$) and `Fin (discreteSectionCount d)`, sending
$n \mapsto n + \lfloor e^d \rfloor_+$. -/
noncomputable def discreteSectionEquiv (d : ℝ) :
    {n : ℤ | |(n : ℝ) * Real.exp (-d)| ≤ 1} ≃ Fin (discreteSectionCount d) where
  toFun x :=
    ⟨(x.1 + (⌊Real.exp d⌋₊ : ℤ)).toNat, by
      have hx := (mem_discreteSectionSet_iff_mem_Icc d x.1).mp x.2
      rw [discreteSectionCount_def]
      lia⟩
  invFun i :=
    ⟨(i.1 : ℤ) - (⌊Real.exp d⌋₊ : ℤ), by
      have hi : (i : ℕ) < 2 * ⌊Real.exp d⌋₊ + 1 := i.2
      exact (mem_discreteSectionSet_iff_mem_Icc d _).mpr (by lia)⟩
  left_inv x := by
    ext
    have hx := (mem_discreteSectionSet_iff_mem_Icc d x.1).mp x.2
    dsimp only
    lia
  right_inv i := by
    ext
    dsimp only
    lia

/-- Forward evaluation formula for `discreteSectionEquiv d`. -/
lemma val_discreteSectionEquiv_apply (d : ℝ)
    (x : {n : ℤ | |(n : ℝ) * Real.exp (-d)| ≤ 1}) :
    (discreteSectionEquiv d x).1 = (x.1 + (⌊Real.exp d⌋₊ : ℤ)).toNat := rfl

/-- Inverse evaluation formula for `discreteSectionEquiv d`. -/
lemma coe_discreteSectionEquiv_symm_apply (d : ℝ) (i : Fin (discreteSectionCount d)) :
    ((discreteSectionEquiv d).symm i : ℤ) = (i.1 : ℤ) - (⌊Real.exp d⌋₊ : ℤ) := rfl

/-- Bijectivity of `discreteSectionEquiv d`. -/
theorem discreteSectionEquiv_bijective (d : ℝ) : Function.Bijective (discreteSectionEquiv d) :=
  (discreteSectionEquiv d).bijective

/-- Exact `Nat.card` identity for `{n : ℤ | |(n : ℝ) * Real.exp (-d)| ≤ 1}`. -/
theorem natCard_discreteSectionSet (d : ℝ) :
    Nat.card {n : ℤ | |(n : ℝ) * Real.exp (-d)| ≤ 1} = discreteSectionCount d := by
  rw [Nat.card_congr (discreteSectionEquiv d), Nat.card_fin]

/-- Exact `Set.ncard` identity for `discreteSectionSet d`. -/
@[simp] theorem ncard_discreteSectionSet_eq (d : ℝ) :
    (discreteSectionSet d).ncard = discreteSectionCount d := by
  rw [← coe_discreteSectionFinset_eq_discreteSectionSet d, Set.ncard_coe_finset,
    card_discreteSectionFinset]

/-- Exact `Set.ncard` identity for `{n : ℤ | |(n : ℝ) * Real.exp (-d)| ≤ 1}`. -/
theorem ncard_discreteSectionSet (d : ℝ) :
    {n : ℤ | |(n : ℝ) * Real.exp (-d)| ≤ 1}.ncard = discreteSectionCount d :=
  ncard_discreteSectionSet_eq d

/-- Every rank-one lattice contains at least the zero section: $1 \le N_{\mathrm{disc}}(d)$. -/
theorem one_le_discreteSectionCount (d : ℝ) : 1 ≤ discreteSectionCount d := by
  rw [discreteSectionCount_def]
  lia

/-- Positivity $0 < N_{\mathrm{disc}}(d)$ for every $d \in \mathbb{R}$. -/
theorem discreteSectionCount_pos (d : ℝ) : 0 < discreteSectionCount d :=
  Nat.zero_lt_of_lt (one_le_discreteSectionCount d)

/-- Monotonicity of `discreteSectionCount` in the Arakelov degree $d$. -/
theorem monotone_discreteSectionCount : Monotone discreteSectionCount := by
  intro d₁ d₂ hd
  rw [discreteSectionCount_def, discreteSectionCount_def]
  have hfloor : ⌊Real.exp d₁⌋₊ ≤ ⌊Real.exp d₂⌋₊ := Nat.floor_mono (Real.exp_le_exp.mpr hd)
  lia

/-- Monotonicity of `discreteLogH0` in the Arakelov degree $d$. -/
theorem monotone_discreteLogH0 : Monotone discreteLogH0 := by
  intro d₁ d₂ hd
  rw [discreteLogH0_def, discreteLogH0_def]
  exact Real.log_le_log (Nat.cast_pos.mpr (discreteSectionCount_pos d₁))
    (Nat.cast_le.mpr (monotone_discreteSectionCount hd))

/-- Antitonicity of `discreteLogH1` in the Arakelov degree $d$. -/
theorem antitone_discreteLogH1 : Antitone discreteLogH1 :=
  fun _ _ hd ↦ monotone_discreteLogH0 (neg_le_neg hd)

/-- Nonnegativity $0 \le \widehat{h}^0(d)$ for every $d \in \mathbb{R}$. -/
theorem discreteLogH0_nonneg (d : ℝ) : 0 ≤ discreteLogH0 d := by
  rw [discreteLogH0_def]
  apply Real.log_nonneg
  exact_mod_cast one_le_discreteSectionCount d

/-- Nonnegativity $0 \le \widehat{h}^1(d)$ for every $d \in \mathbb{R}$. -/
theorem discreteLogH1_nonneg (d : ℝ) : 0 ≤ discreteLogH1 d := discreteLogH0_nonneg (-d)

/-- For strictly negative Arakelov degree $d < 0$, only the zero section fits in $[-1, 1]$:
$N_{\mathrm{disc}}(d) = 1$. -/
theorem discreteSectionCount_eq_one_of_neg {d : ℝ} (hd : d < 0) : discreteSectionCount d = 1 := by
  have hfloor : ⌊Real.exp d⌋₊ = 0 := Nat.floor_eq_zero.mpr (Real.exp_lt_one_iff.mpr hd)
  rw [discreteSectionCount_def, hfloor, mul_zero, zero_add]

/-- Vanishing $\widehat{h}^0(d) = 0$ for strictly negative Arakelov degree $d < 0$. -/
theorem discreteLogH0_eq_zero_of_neg {d : ℝ} (hd : d < 0) : discreteLogH0 d = 0 := by
  rw [discreteLogH0_def, discreteSectionCount_eq_one_of_neg hd, Nat.cast_one, Real.log_one]

/-- Vanishing $\widehat{h}^1(d) = 0$ for strictly positive Arakelov degree $d > 0$. -/
theorem discreteLogH1_eq_zero_of_pos {d : ℝ} (hd : 0 < d) : discreteLogH1 d = 0 :=
  discreteLogH0_eq_zero_of_neg (neg_lt_zero.mpr hd)

/-- For strictly positive Arakelov degree $d > 0$, $\widehat{\chi}(d) = \widehat{h}^0(d)$. -/
theorem discreteEulerChi_eq_discreteLogH0_of_pos {d : ℝ} (hd : 0 < d) :
    discreteEulerChi d = discreteLogH0 d := by
  rw [discreteEulerChi_def, discreteLogH1_eq_zero_of_pos hd, sub_zero]

/-- **Minkowski's Rank-One Section Criterion**: $\Lambda_{e^{-d}}$ admits a nonzero global section
in $[-1, 1]$ if and only if its Arakelov degree satisfies $0 \le d$ (equivalently, its first
successive minimum satisfies $\lambda_1(\Lambda_{e^{-d}}) = e^{-d} \le 1$). -/
theorem exists_ne_zero_mem_discreteSectionSet_iff (d : ℝ) :
    (∃ n : ℤ, n ≠ 0 ∧ |(n : ℝ) * Real.exp (-d)| ≤ 1) ↔ 0 ≤ d := by
  constructor
  · rintro ⟨n, hn, hmem⟩
    have hIcc := (mem_discreteSectionSet_iff_mem_Icc d n).mp hmem
    have hone : 1 ≤ ⌊Real.exp d⌋₊ := by lia
    exact Real.one_le_exp_iff.mp ((Nat.one_le_floor_iff (Real.exp d)).mp hone)
  · intro hd
    refine ⟨1, one_ne_zero, ?_⟩
    rw [abs_mul_exp_neg_le_one_iff, Int.cast_one, abs_one]
    exact Real.one_le_exp hd

/-- Characterization $1 < N_{\mathrm{disc}}(d) \iff 0 \le d$. -/
theorem one_lt_discreteSectionCount_iff (d : ℝ) : 1 < discreteSectionCount d ↔ 0 ≤ d := by
  rw [discreteSectionCount_def]
  have h1 : 1 < 2 * ⌊Real.exp d⌋₊ + 1 ↔ 1 ≤ ⌊Real.exp d⌋₊ := by lia
  rw [h1, Nat.one_le_floor_iff, Real.one_le_exp_iff]

/-- Characterization $0 < \widehat{h}^0(d) \iff 0 \le d$. -/
theorem discreteLogH0_pos_iff (d : ℝ) : 0 < discreteLogH0 d ↔ 0 ≤ d := by
  rw [discreteLogH0_def, Real.log_pos_iff (Nat.cast_nonneg _), Nat.one_lt_cast,
    one_lt_discreteSectionCount_iff]

/-! ### 5. Gillet–Soulé's Sharp $\log 3$ Rank-One Bound and Exactness -/

/-- Universal strict inequality $e^d < N_{\mathrm{disc}}(d)$ for every $d \in \mathbb{R}$. -/
theorem exp_lt_discreteSectionCount (d : ℝ) : Real.exp d < (discreteSectionCount d : ℝ) := by
  have hlt : Real.exp d < (⌊Real.exp d⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one (Real.exp d)
  have hnn : (0 : ℝ) ≤ (⌊Real.exp d⌋₊ : ℝ) := Nat.cast_nonneg _
  rw [discreteSectionCount_def]
  push_cast
  linarith

/-- Universal strict lower bound $d < \widehat{h}^0(d)$ for every $d \in \mathbb{R}$. -/
theorem lt_discreteLogH0 (d : ℝ) : d < discreteLogH0 d := by
  calc
    d = Real.log (Real.exp d) := (Real.log_exp d).symm
    _ < Real.log (discreteSectionCount d) :=
      Real.log_lt_log (Real.exp_pos d) (exp_lt_discreteSectionCount d)

/-- Lower bound $\max(d, 0) \le \widehat{h}^0(d)$ for every $d \in \mathbb{R}$. -/
theorem max_le_discreteLogH0 (d : ℝ) : max d 0 ≤ discreteLogH0 d :=
  max_le (lt_discreteLogH0 d).le (discreteLogH0_nonneg d)

/-- Upper bound $N_{\mathrm{disc}}(d) \le 3 e^d$ for every nonnegative degree $d \ge 0$. -/
theorem discreteSectionCount_le_three_mul_exp {d : ℝ} (hd : 0 ≤ d) :
    (discreteSectionCount d : ℝ) ≤ 3 * Real.exp d := by
  have hfloor : (⌊Real.exp d⌋₊ : ℝ) ≤ Real.exp d := Nat.floor_le (Real.exp_nonneg d)
  have hexp : (1 : ℝ) ≤ Real.exp d := Real.one_le_exp hd
  rw [discreteSectionCount_def]
  push_cast
  linarith

/-- Logarithmic upper bound $\widehat{h}^0(d) \le d + \log 3$ for every $d \ge 0$. -/
theorem discreteLogH0_le_add_log_three {d : ℝ} (hd : 0 ≤ d) :
    discreteLogH0 d ≤ d + Real.log 3 := by
  rw [discreteLogH0_def]
  have hpos : (0 : ℝ) < (discreteSectionCount d : ℝ) :=
    Nat.cast_pos.mpr (discreteSectionCount_pos d)
  have hlog : Real.log (discreteSectionCount d) ≤ Real.log (3 * Real.exp d) :=
    Real.log_le_log hpos (discreteSectionCount_le_three_mul_exp hd)
  have hrhs : Real.log (3 * Real.exp d) = d + Real.log 3 := by
    rw [Real.log_mul (by norm_num) (Real.exp_pos d).ne', Real.log_exp, add_comm]
  rwa [hrhs] at hlog

/-- Strict positivity $0 < \widehat{\chi}(d) - d$ for every $d > 0$. -/
theorem zero_lt_discreteEulerChi_sub_of_pos {d : ℝ} (hd : 0 < d) :
    0 < discreteEulerChi d - d := by
  rw [discreteEulerChi_eq_discreteLogH0_of_pos hd, sub_pos]
  exact lt_discreteLogH0 d

/-- Nonnegativity $0 \le \widehat{\chi}(d) - d$ for every $d \ge 0$. -/
theorem discreteEulerChi_sub_nonneg_of_nonneg {d : ℝ} (hd : 0 ≤ d) :
    0 ≤ discreteEulerChi d - d := by
  rcases eq_or_lt_of_le hd with rfl | hpos
  · simp
  · exact (zero_lt_discreteEulerChi_sub_of_pos hpos).le

/-- Upper bound $\widehat{\chi}(d) - d \le \log 3$ for every $d \ge 0$. -/
theorem discreteEulerChi_sub_le_log_three_of_nonneg {d : ℝ} (hd : 0 ≤ d) :
    discreteEulerChi d - d ≤ Real.log 3 := by
  rcases eq_or_lt_of_le hd with rfl | hpos
  · rw [discreteEulerChi_zero, sub_zero]
    exact Real.log_nonneg (by norm_num)
  · rw [discreteEulerChi_eq_discreteLogH0_of_pos hpos]
    linarith [discreteLogH0_le_add_log_three hd]

private lemma abs_discreteEulerChi_sub_neg (d : ℝ) :
    |discreteEulerChi (-d) - (-d)| = |discreteEulerChi d - d| := by
  rw [discreteEulerChi_neg]
  have hneg_eq : -discreteEulerChi d - -d = -(discreteEulerChi d - d) := by ring
  rw [hneg_eq, abs_neg]

/-- **Gillet–Soulé's Sharp Rank-One Comparison Bound**: for every $d \in \mathbb{R}$,
$|\widehat{\chi}(d) - d| \le \log 3$. -/
theorem abs_discreteEulerChi_sub_le_log_three (d : ℝ) :
    |discreteEulerChi d - d| ≤ Real.log 3 := by
  rcases le_total 0 d with hd | hd
  · rw [abs_of_nonneg (discreteEulerChi_sub_nonneg_of_nonneg hd)]
    exact discreteEulerChi_sub_le_log_three_of_nonneg hd
  · have hnd : 0 ≤ -d := neg_nonneg.mpr hd
    rw [← abs_discreteEulerChi_sub_neg d, abs_of_nonneg (discreteEulerChi_sub_nonneg_of_nonneg hnd)]
    exact discreteEulerChi_sub_le_log_three_of_nonneg hnd

/-- Gillet–Soulé bound comparing discrete and analytic Euler characteristics:
$|\widehat{\chi}(d) - (h^0_\theta(d) - h^1_\theta(d))| \le \log 3$ for every $d \in \mathbb{R}$. -/
theorem abs_discreteEulerChi_sub_thetaEulerChi_le_log_three (d : ℝ) :
    |discreteEulerChi d - (thetaH0 d - thetaH1 d)| ≤ Real.log 3 := by
  rw [thetaH0_sub_thetaH1]
  exact abs_discreteEulerChi_sub_le_log_three d

/-- On the right-hand collar $(0, \log 2)$, $1 < e^d < 2$ forces $N_{\mathrm{disc}}(d) = 3$. -/
theorem discreteSectionCount_eq_three_of_pos_of_lt_log_two {d : ℝ}
    (hd₀ : 0 < d) (hd₂ : d < Real.log 2) : discreteSectionCount d = 3 := by
  have hexp1 : (1 : ℝ) ≤ Real.exp d := Real.one_le_exp hd₀.le
  have hexp2 : Real.exp d < 2 := by
    rwa [← Real.log_lt_log_iff (Real.exp_pos d) two_pos, Real.log_exp]
  have hfloor : ⌊Real.exp d⌋₊ = 1 :=
    (Nat.floor_eq_iff (Real.exp_nonneg d)).mpr ⟨by norm_num [hexp1], by norm_num [hexp2]⟩
  rw [discreteSectionCount_def, hfloor]

/-- On $(0, \log 2)$, $\widehat{\chi}(d) = \log 3$ is locally constant while $\widehat{h}^1(d) = 0$
has jumped down from $\log 3$ at $d = 0$. -/
theorem discreteEulerChi_eq_log_three_of_pos_of_lt_log_two {d : ℝ}
    (hd₀ : 0 < d) (hd₂ : d < Real.log 2) : discreteEulerChi d = Real.log 3 := by
  rw [discreteEulerChi_eq_discreteLogH0_of_pos hd₀, discreteLogH0_def,
    discreteSectionCount_eq_three_of_pos_of_lt_log_two hd₀ hd₂, Nat.cast_ofNat]

private lemma discreteEulerChi_sub_lt_log_three_of_nonneg {d : ℝ} (hd : 0 ≤ d) :
    discreteEulerChi d - d < Real.log 3 := by
  rcases eq_or_lt_of_le hd with rfl | hpos
  · rw [discreteEulerChi_zero, sub_zero]
    exact Real.log_pos (by norm_num)
  · rcases lt_or_ge d (Real.log 2) with hlt2 | hge2
    · rw [discreteEulerChi_eq_log_three_of_pos_of_lt_log_two hpos hlt2]
      linarith
    · rw [discreteEulerChi_eq_discreteLogH0_of_pos hpos, discreteLogH0_def]
      have hexp2 : (2 : ℝ) ≤ Real.exp d := by
        rwa [← Real.log_le_log_iff two_pos (Real.exp_pos d), Real.log_exp]
      have hfloor : (⌊Real.exp d⌋₊ : ℝ) ≤ Real.exp d := Nat.floor_le (Real.exp_nonneg d)
      have hcnt_lt : (discreteSectionCount d : ℝ) < 3 * Real.exp d := by
        rw [discreteSectionCount_def]
        push_cast
        linarith
      have hpos_cnt : (0 : ℝ) < (discreteSectionCount d : ℝ) :=
        Nat.cast_pos.mpr (discreteSectionCount_pos d)
      have hlog_lt : Real.log (discreteSectionCount d) < d + Real.log 3 := by
        calc
          Real.log (discreteSectionCount d) < Real.log (3 * Real.exp d) :=
            Real.log_lt_log hpos_cnt hcnt_lt
          _ = d + Real.log 3 := by
            rw [Real.log_mul (by norm_num) (Real.exp_pos d).ne', Real.log_exp, add_comm]
      linarith

/-- Point-by-point strict Gillet–Soulé inequality $|\widehat{\chi}(d) - d| < \log 3$ for every
$d \in \mathbb{R}$: the supremum $\log 3$ is never attained at any single lattice. -/
theorem abs_discreteEulerChi_sub_lt_log_three (d : ℝ) :
    |discreteEulerChi d - d| < Real.log 3 := by
  rcases le_total 0 d with hd | hd
  · rw [abs_of_nonneg (discreteEulerChi_sub_nonneg_of_nonneg hd)]
    exact discreteEulerChi_sub_lt_log_three_of_nonneg hd
  · have hnd : 0 ≤ -d := neg_nonneg.mpr hd
    rw [← abs_discreteEulerChi_sub_neg d, abs_of_nonneg (discreteEulerChi_sub_nonneg_of_nonneg hnd)]
    exact discreteEulerChi_sub_lt_log_three_of_nonneg hnd

/-- **Sharpness Witness as $d \to 0^+$**: for every $\varepsilon > 0$, choosing
$d = \min(\varepsilon / 2, (\log 2) / 2) > 0$ gives
$\log 3 - \varepsilon < \widehat{\chi}(d) - d$. -/
theorem exists_pos_discreteEulerChi_sub_gt_log_three_sub {ε : ℝ} (hε : 0 < ε) :
    ∃ d : ℝ, 0 < d ∧ Real.log 3 - ε < discreteEulerChi d - d := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  let d : ℝ := min (ε / 2) (Real.log 2 / 2)
  have hd_pos : 0 < d := lt_min (half_pos hε) (half_pos hlog2)
  have hd_lt_eps : d < ε := (min_le_left _ _).trans_lt (half_lt_self hε)
  have hd_lt_log2 : d < Real.log 2 := (min_le_right _ _).trans_lt (half_lt_self hlog2)
  refine ⟨d, hd_pos, ?_⟩
  rw [discreteEulerChi_eq_log_three_of_pos_of_lt_log_two hd_pos hd_lt_log2]
  linarith

/-- Right-hand limit $\lim_{d \to 0^+} (\widehat{\chi}(d) - d) = \log 3$. -/
theorem tendsto_discreteEulerChi_sub_nhdsWithin_Ioi_zero :
    Tendsto (fun d : ℝ ↦ discreteEulerChi d - d) (𝓝[>] 0) (𝓝 (Real.log 3)) := by
  have hid : Tendsto (fun d : ℝ ↦ d) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hlin : Tendsto (fun d : ℝ ↦ Real.log 3 - d) (𝓝[>] 0) (𝓝 (Real.log 3)) := by
    simpa only [sub_zero] using tendsto_const_nhds.sub hid
  refine hlin.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (Real.log_pos one_lt_two)] with d hd
  rw [discreteEulerChi_eq_log_three_of_pos_of_lt_log_two hd.1 hd.2]

/-- Boundedness above of $\{|\widehat{\chi}(d) - d| \mid d : \mathbb{R}\}$. -/
theorem bddAbove_abs_discreteEulerChi_sub : BddAbove {|discreteEulerChi d - d| | d : ℝ} := by
  refine ⟨Real.log 3, ?_⟩
  rintro _ ⟨d, rfl⟩
  exact abs_discreteEulerChi_sub_le_log_three d

/-- **Exactness of Gillet–Soulé's $\log 3$ Constant**:
$\sup_{d \in \mathbb{R}} |\widehat{\chi}(d) - d| = \log 3$. -/
theorem sSup_abs_discreteEulerChi_sub :
    sSup {|discreteEulerChi d - d| | d : ℝ} = Real.log 3 := by
  refine csSup_eq_of_forall_le_of_forall_lt_exists_gt
    ⟨|discreteEulerChi 0 - 0|, 0, rfl⟩ ?_ ?_
  · rintro _ ⟨d, rfl⟩
    exact abs_discreteEulerChi_sub_le_log_three d
  · intro w hw
    obtain ⟨d, _, hd_gt⟩ := exists_pos_discreteEulerChi_sub_gt_log_three_sub (sub_pos.mpr hw)
    refine ⟨|discreteEulerChi d - d|, ⟨d, rfl⟩, ?_⟩
    linarith [le_abs_self (discreteEulerChi d - d)]

/-! ### 6. Discrete–Analytic $H^0$ Comparison and Tensor-Power Asymptotics -/

/-- Restricting the Gaussian theta series $\theta_1(e^{-2d})$ to `discreteSectionFinset d` bounds
$e^{-\pi} N_{\mathrm{disc}}(d) \le \theta_1(e^{-2d})$ for every $d \in \mathbb{R}$. -/
theorem exp_neg_pi_mul_discreteSectionCount_le_rankOneTheta (d : ℝ) :
    Real.exp (-Real.pi) * (discreteSectionCount d : ℝ) ≤ rankOneTheta (Real.exp (-2 * d)) := by
  have hsum :=
    (summable_exp_neg_pi_mul_int_sq (Real.exp_pos (-2 * d))).sum_le_tsum
      (discreteSectionFinset d) (fun _ _ ↦ (Real.exp_pos _).le)
  have hterm :
      ∀ n ∈ discreteSectionFinset d,
        Real.exp (-Real.pi) ≤ Real.exp (-Real.pi * Real.exp (-2 * d) * (n : ℝ) ^ 2) := by
    intro n hn
    have hn_abs : |(n : ℝ) * Real.exp (-d)| ≤ 1 := (mem_discreteSectionFinset_iff d n).mp hn
    have hsq_le : Real.exp (-2 * d) * (n : ℝ) ^ 2 ≤ 1 := by
      have hsq : ((n : ℝ) * Real.exp (-d)) ^ 2 ≤ 1 ^ 2 :=
        sq_le_sq.mpr (by simpa only [abs_one] using hn_abs)
      have hexp2 : Real.exp (-d) ^ 2 = Real.exp (-2 * d) := by
        rw [← Real.exp_nat_mul]
        ring_nf
      calc
        Real.exp (-2 * d) * (n : ℝ) ^ 2 = ((n : ℝ) * Real.exp (-d)) ^ 2 := by
          rw [mul_pow, hexp2, mul_comm]
        _ ≤ 1 := by simpa only [one_pow] using hsq
    apply Real.exp_le_exp.mpr
    linarith [mul_le_mul_of_nonneg_left hsq_le Real.pi_pos.le]
  have hconst_sum :
      Real.exp (-Real.pi) * (discreteSectionCount d : ℝ) ≤
        ∑ n ∈ discreteSectionFinset d, Real.exp (-Real.pi * Real.exp (-2 * d) * (n : ℝ) ^ 2) := by
    calc
      Real.exp (-Real.pi) * (discreteSectionCount d : ℝ) =
          ∑ _n ∈ discreteSectionFinset d, Real.exp (-Real.pi) := by
        rw [Finset.sum_const, card_discreteSectionFinset, nsmul_eq_mul, mul_comm]
      _ ≤ ∑ n ∈ discreteSectionFinset d,
            Real.exp (-Real.pi * Real.exp (-2 * d) * (n : ℝ) ^ 2) := Finset.sum_le_sum hterm
  exact hconst_sum.trans hsum

/-- Lower comparison bound $\widehat{h}^0(d) - \pi \le h^0_\theta(d)$ for all $d \in \mathbb{R}$. -/
theorem discreteLogH0_sub_pi_le_thetaH0 (d : ℝ) : discreteLogH0 d - Real.pi ≤ thetaH0 d := by
  rw [thetaH0_def, discreteLogH0_def]
  have hcnt_pos : (0 : ℝ) < (discreteSectionCount d : ℝ) :=
    Nat.cast_pos.mpr (discreteSectionCount_pos d)
  have hlog := Real.log_le_log (mul_pos (Real.exp_pos _) hcnt_pos)
    (exp_neg_pi_mul_discreteSectionCount_le_rankOneTheta d)
  rw [Real.log_mul (Real.exp_pos _).ne' hcnt_pos.ne', Real.log_exp] at hlog
  linarith

/-- Upper comparison bound $h^0_\theta(d) \le \widehat{h}^0(d) + h^0_\theta(0)$ for every
$d \in \mathbb{R}$. -/
theorem thetaH0_le_discreteLogH0_add_thetaH0_zero (d : ℝ) :
    thetaH0 d ≤ discreteLogH0 d + thetaH0 0 := by
  rcases le_total d 0 with hd | hd
  · linarith [monotone_thetaH0 hd, discreteLogH0_nonneg d]
  · have hrr : thetaH0 d = d + thetaH0 (-d) := by
      have h := thetaH0_sub_thetaH1 d
      rw [thetaH1_def] at h
      linarith
    linarith [monotone_thetaH0 (neg_nonpos.mpr hd), lt_discreteLogH0 d]

/-- Uniform two-sided bound $|\widehat{h}^0(d) - h^0_\theta(d)| \le \pi$ across all Arakelov
degrees $d \in \mathbb{R}$. -/
theorem abs_discreteLogH0_sub_thetaH0_le_pi (d : ℝ) :
    |discreteLogH0 d - thetaH0 d| ≤ Real.pi := by
  have hlow : discreteLogH0 d - thetaH0 d ≤ Real.pi := by
    linarith [discreteLogH0_sub_pi_le_thetaH0 d]
  have h0_lt_pi : thetaH0 0 < Real.pi := by
    have hlog2_lt : Real.log 2 < Real.pi := by
      have h2_lt : (2 : ℝ) < Real.exp Real.pi := by linarith [four_lt_exp_pi]
      rw [← Real.log_exp Real.pi]
      exact Real.log_lt_log two_pos h2_lt
    exact thetaH0_zero_lt_log_two.trans hlog2_lt
  have hhigh : -(Real.pi) ≤ discreteLogH0 d - thetaH0 d := by
    linarith [thetaH0_le_discreteLogH0_add_thetaH0_zero d]
  exact abs_le.mpr ⟨hhigh, hlow⟩

private lemma tendsto_const_div_natCast_atTop (c : ℝ) :
    Tendsto (fun m : ℕ ↦ c / (m : ℝ)) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop

/-- **Tensor-Power Euler Characteristic Asymptotic**: for every $d \in \mathbb{R}$,
$\lim_{m \to \infty} \widehat{\chi}(m d) / m = d$. -/
theorem tendsto_discreteEulerChi_mul_div_atTop (d : ℝ) :
    Tendsto (fun m : ℕ ↦ discreteEulerChi ((m : ℝ) * d) / (m : ℝ)) atTop (𝓝 d) := by
  rw [← tendsto_sub_nhds_zero_iff]
  have hnorm :
      Tendsto (fun m : ℕ ↦ |discreteEulerChi ((m : ℝ) * d) / (m : ℝ) - d|) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      tendsto_const_nhds (tendsto_const_div_natCast_atTop (Real.log 3)) ?_ ?_
    · filter_upwards with m
      exact abs_nonneg _
    · filter_upwards [eventually_ge_atTop (1 : ℕ)] with m hm
      have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
      have hrewrite :
          discreteEulerChi ((m : ℝ) * d) / (m : ℝ) - d =
            (discreteEulerChi ((m : ℝ) * d) - (m : ℝ) * d) / (m : ℝ) := by
        rw [sub_div, mul_div_cancel_left₀ d hm_pos.ne']
      rw [hrewrite, abs_div, abs_of_pos hm_pos]
      exact div_le_div_of_nonneg_right
        (abs_discreteEulerChi_sub_le_log_three ((m : ℝ) * d)) hm_pos.le
  simpa only [Real.norm_eq_abs] using tendsto_zero_iff_norm_tendsto_zero.mpr hnorm

/-- **Tensor-Power Discrete Volume Asymptotic**: for every $d \in \mathbb{R}$,
$\lim_{m \to \infty} \widehat{h}^0(m d) / m = \max(d, 0)$. -/
theorem tendsto_discreteLogH0_mul_div_atTop (d : ℝ) :
    Tendsto (fun m : ℕ ↦ discreteLogH0 ((m : ℝ) * d) / (m : ℝ)) atTop (𝓝 (max d 0)) := by
  rcases lt_or_ge d 0 with hd | hd
  · rw [max_eq_right hd.le]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with m hm
    have hneg : (m : ℝ) * d < 0 := mul_neg_of_pos_of_neg (Nat.cast_pos.mpr hm) hd
    rw [discreteLogH0_eq_zero_of_neg hneg, zero_div]
  · rw [max_eq_left hd]
    have hupper : Tendsto (fun m : ℕ ↦ d + Real.log 3 / (m : ℝ)) atTop (𝓝 d) := by
      simpa only [add_zero] using
        tendsto_const_nhds.add (tendsto_const_div_natCast_atTop (Real.log 3))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
    · filter_upwards [eventually_ge_atTop (1 : ℕ)] with m hm
      have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
      rw [le_div_iff₀ hm_pos, mul_comm d (m : ℝ)]
      exact (lt_discreteLogH0 ((m : ℝ) * d)).le
    · filter_upwards [eventually_ge_atTop (1 : ℕ)] with m hm
      have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
      have hle := discreteLogH0_le_add_log_three (mul_nonneg hm_pos.le hd)
      calc
        discreteLogH0 ((m : ℝ) * d) / (m : ℝ) ≤ ((m : ℝ) * d + Real.log 3) / (m : ℝ) :=
          div_le_div_of_nonneg_right hle hm_pos.le
        _ = d + Real.log 3 / (m : ℝ) := by rw [add_div, mul_div_cancel_left₀ d hm_pos.ne']

/-- Tensor-power dual $H^1$ asymptotic $\lim_{m \to \infty} \widehat{h}^1(m d) / m =
\max(-d, 0)$ for every $d \in \mathbb{R}$. -/
theorem tendsto_discreteLogH1_mul_div_atTop (d : ℝ) :
    Tendsto (fun m : ℕ ↦ discreteLogH1 ((m : ℝ) * d) / (m : ℝ)) atTop (𝓝 (max (-d) 0)) := by
  have heq :
      (fun m : ℕ ↦ discreteLogH1 ((m : ℝ) * d) / (m : ℝ)) =
        fun m : ℕ ↦ discreteLogH0 ((m : ℝ) * (-d)) / (m : ℝ) := by
    ext m
    rw [discreteLogH1_def, mul_neg]
  rw [heq]
  exact tendsto_discreteLogH0_mul_div_atTop (-d)

/-- **Tensor-Power Analytic Theta Volume Asymptotic**: for every $d \in \mathbb{R}$,
$\lim_{m \to \infty} h^0_\theta(m d) / m = \max(d, 0)$. -/
theorem tendsto_thetaH0_mul_div_atTop (d : ℝ) :
    Tendsto (fun m : ℕ ↦ thetaH0 ((m : ℝ) * d) / (m : ℝ)) atTop (𝓝 (max d 0)) := by
  have hdiff :
      Tendsto (fun m : ℕ ↦ thetaH0 ((m : ℝ) * d) / (m : ℝ) -
        discreteLogH0 ((m : ℝ) * d) / (m : ℝ)) atTop (𝓝 0) := by
    have hnorm :
        Tendsto (fun m : ℕ ↦ |thetaH0 ((m : ℝ) * d) / (m : ℝ) -
          discreteLogH0 ((m : ℝ) * d) / (m : ℝ)|) atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
        tendsto_const_nhds (tendsto_const_div_natCast_atTop Real.pi) ?_ ?_
      · filter_upwards with m
        exact abs_nonneg _
      · filter_upwards [eventually_ge_atTop (1 : ℕ)] with m hm
        have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
        rw [← sub_div, abs_div, abs_of_pos hm_pos, abs_sub_comm]
        exact div_le_div_of_nonneg_right
          (abs_discreteLogH0_sub_thetaH0_le_pi ((m : ℝ) * d)) hm_pos.le
    simpa only [Real.norm_eq_abs] using tendsto_zero_iff_norm_tendsto_zero.mpr hnorm
  have hsum := (tendsto_discreteLogH0_mul_div_atTop d).add hdiff
  rw [add_zero] at hsum
  refine hsum.congr (fun m ↦ ?_)
  ring

/-- Tensor-power dual analytic $H^1$ asymptotic $\lim_{m \to \infty} h^1_\theta(m d) / m =
\max(-d, 0)$ for every $d \in \mathbb{R}$. -/
theorem tendsto_thetaH1_mul_div_atTop (d : ℝ) :
    Tendsto (fun m : ℕ ↦ thetaH1 ((m : ℝ) * d) / (m : ℝ)) atTop (𝓝 (max (-d) 0)) := by
  have heq :
      (fun m : ℕ ↦ thetaH1 ((m : ℝ) * d) / (m : ℝ)) =
        fun m : ℕ ↦ thetaH0 ((m : ℝ) * (-d)) / (m : ℝ) := by
    ext m
    rw [thetaH1_def, mul_neg]
  rw [heq]
  exact tendsto_thetaH0_mul_div_atTop (-d)

end RealLatticeTheta
