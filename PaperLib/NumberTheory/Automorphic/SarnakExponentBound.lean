module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.Analysis.SpecialFunctions.Gamma.Deligne
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.NumberTheory.NumberField.Basic

/-!
# Uniform Luo-Rudnick-Sarnak Ramanujan-Selberg Bounds on Unramified Parameters of $\mathrm{GL}_n$

This module develops the unconditional uniform exponent bound
$\theta_{\mathrm{LRS}}(n) = \frac{1}{2} - \frac{1}{n^2 + 1}$ of Luo, Rudnick, and Sarnak (1999)
and its number-field extension by Blomer and Brumley (2011) for unramified finite Satake parameters
and archimedean Langlands parameters of unitary cuspidal automorphic representations of
$\mathrm{GL}_n(\mathbb{A}_F)$, together with shifted local Euler-factor nonvanishing, absolute
convergence on $\mathrm{Re}(s) > 1 - \frac{2}{n^2 + 1}$, non-polar Gamma guards, and non-cuspidal
degenerate Eisenstein sharpness barriers.

## Main mathematical contents

1. **Number-field degree and twist-conductor saddle balance**: balancing a prime-power progression
   signal $2\theta\kappa$ against pole rate $\kappa - 1$ and degree-$n^2$ dual rate
   $\frac{n^2 - 1}{2}$ selects $\kappa^*(n) = \frac{n^2 + 1}{2}$ and forces
   $(n^2 + 1)(\frac{1}{2} - |\theta|) \ge 1$, hence $|\theta| \le \frac{1}{2} - \frac{1}{n^2 + 1}$.
2. **Uniform finite-place Satake and Hecke trace bounds**: two-sided norm sandwich
   $q^{-\theta_{\mathrm{LRS}}(n)} \le \|\alpha_j\| \le q^{\theta_{\mathrm{LRS}}(n)}$ and Hecke
   trace bound $\|\sum_j \alpha_j\| \le n \, q^{\theta_{\mathrm{LRS}}(n)} < n \, q^{1/2}$.
3. **Uniform archimedean Langlands bounds and non-polar Gamma guards**: for
   $\mathrm{Re}(s) > \theta_{\mathrm{LRS}}(n)$, $\mathrm{Re}(s + \mu_j + m) > 0$,
   $s + \mu_j + m \ne 0$, and local $\Gamma_{\mathbb{R}} / \Gamma_{\mathbb{C}}$ factors are nonzero.
4. **Shifted local and Rankin-Selberg Euler factors and Eisenstein barriers**: absolute geometric
   convergence on $\mathrm{Re}(s) > 1 - \frac{2}{n^2 + 1}$ (including $s = 1$), contrasted with
   divergent degenerate Eisenstein parameters at $n = 2$ and $n = 3$.
-/

@[expose] public section

namespace NumberTheory.Automorphic.SarnakExponentBound

/-! ### Number-Field Degree, Exponent Hierarchy, and Twist-Conductor Saddle Balance -/

/-- The degree $[F : \mathbb{Q}]$ of a number field $F$ over $\mathbb{Q}$. -/
noncomputable def numberFieldDegree (F : Type*) [Field F] [NumberField F] : ℕ := Module.finrank ℚ F

/-- The Luo-Rudnick-Sarnak exponent $\theta_{\mathrm{LRS}}(n) = \frac{1}{2} - \frac{1}{n^2 + 1}$. -/
noncomputable def sarnakExponent (n : ℕ) : ℝ := 1 / 2 - 1 / ((n : ℝ) ^ 2 + 1)

/-- The shifted Rankin-Selberg abscissa $\sigma_{\mathrm{LRS}}(n) = 1 - \frac{2}{n^2 + 1}$. -/
noncomputable def rankinConvergenceAbscissa (n : ℕ) : ℝ := 1 - 2 / ((n : ℝ) ^ 2 + 1)

/-- Untwisted Serre-Landau exponent $\theta_{\mathrm{Serre}}(n) = \frac{1}{2}-\frac{1}{n^2+2}$. -/
noncomputable def serreLandauExponent (n : ℕ) : ℝ := 1 / 2 - 1 / ((n : ℝ) ^ 2 + 2)

/-- The saddle progression cutoff exponent $\kappa^*(n) = \frac{n^2 + 1}{2}$. -/
noncomputable def saddleCutoffScale (n : ℕ) : ℝ := ((n : ℝ) ^ 2 + 1) / 2

/-- The normalized variational upper-bound exponent $R_n(\kappa)$ at scale $X = Q^\kappa$. -/
noncomputable def twistEnvelopeRate (n : ℕ) (κ : ℝ) : ℝ :=
  max (κ - 1) (((n : ℝ) ^ 2 - 1) / 2) / (2 * κ)

/-- Pure quantitative parameters for the Luo-Rudnick-Sarnak twisted Rankin-Selberg inequality. -/
structure RankinTwistBalance where
  /-- Rank $n$ of the general linear group $\mathrm{GL}_n$. -/
  rank : ℕ
  /-- Mellin progression cutoff exponent $\kappa > 0$ defining $X = Q^\kappa$. -/
  cutoffExponent : ℝ
  /-- Strictly positive lower-bound constant $c > 0$ multiplying the prime-power signal. -/
  signalWeight : ℝ
  /-- Nonnegative upper-bound constant $C_{\mathrm{pole}} \ge 0$ on the $s = 1$ pole term. -/
  poleWeight : ℝ
  /-- Nonnegative upper-bound constant $C_{\mathrm{dual}} \ge 0$ on the dual term. -/
  dualWeight : ℝ

@[scoped ext] theorem RankinTwistBalance.ext {B₁ B₂ : RankinTwistBalance}
    (hrank : B₁.rank = B₂.rank) (hcut : B₁.cutoffExponent = B₂.cutoffExponent)
    (hsig : B₁.signalWeight = B₂.signalWeight) (hpole : B₁.poleWeight = B₂.poleWeight)
    (hdual : B₁.dualWeight = B₂.dualWeight) : B₁ = B₂ := by
  cases B₁
  cases B₂
  simp only [RankinTwistBalance.mk.injEq]
  exact ⟨hrank, hcut, hsig, hpole, hdual⟩

/-- The local prime-power signal $c \, Q^{2 \theta \kappa}$ at twist norm scale $Q$. -/
noncomputable def RankinTwistBalance.signalAt (B : RankinTwistBalance) (θ Q : ℝ) : ℝ :=
  B.signalWeight * Q ^ (2 * θ * B.cutoffExponent)

/-- The combined pole-plus-dual upper envelope at twist norm scale $Q$. -/
noncomputable def RankinTwistBalance.envelopeAt (B : RankinTwistBalance) (Q : ℝ) : ℝ :=
  B.poleWeight * Q ^ (B.cutoffExponent - 1) + B.dualWeight * Q ^ (((B.rank : ℝ) ^ 2 - 1) / 2)

/-- Positivity and rank admissibility conditions for a `RankinTwistBalance` configuration. -/
def IsAdmissibleTwistBalance (B : RankinTwistBalance) : Prop :=
  2 ≤ B.rank ∧ 0 < B.cutoffExponent ∧ 0 < B.signalWeight ∧ 0 ≤ B.poleWeight ∧ 0 ≤ B.dualWeight

/-- A `RankinTwistBalance` tuned to the optimal saddle cutoff $\kappa = \frac{n^2 + 1}{2}$. -/
def IsSaddleTwistBalance (B : RankinTwistBalance) : Prop :=
  IsAdmissibleTwistBalance B ∧ B.cutoffExponent = saddleCutoffScale B.rank

/-- Canonical $\mathrm{GL}_2$ saddle twist-balance parameters with $\kappa = \frac{5}{2}$. -/
noncomputable def glTwoSaddleBalance : RankinTwistBalance where
  rank := 2
  cutoffExponent := 5 / 2
  signalWeight := 1 / 3
  poleWeight := 7 / 4
  dualWeight := 9 / 5

/-- Canonical $\mathrm{GL}_3$ saddle twist-balance parameters with $\kappa = 5$. -/
noncomputable def glThreeSaddleBalance : RankinTwistBalance where
  rank := 3
  cutoffExponent := 5
  signalWeight := 2 / 7
  poleWeight := 11 / 4
  dualWeight := 13 / 6

/-- Default `RankinTwistBalance` instance backed by `glTwoSaddleBalance`. -/
noncomputable scoped instance instInhabitedRankinTwistBalance : Inhabited RankinTwistBalance :=
  ⟨glTwoSaddleBalance⟩

/-- Every number field $F$ has strictly positive degree $[F : \mathbb{Q}] > 0$. -/
theorem numberFieldDegree_pos (F : Type*) [Field F] [NumberField F] :
    0 < numberFieldDegree F := by
  have hfd : FiniteDimensional ℚ F := NumberField.to_finiteDimensional
  exact @Module.finrank_pos ℚ F _ _ _ _ hfd _ _ _

/-- Over any number field $F$, $1 \le ([F : \mathbb{Q}] : \mathbb{R})$ and
$p^{[F : \mathbb{Q}]} > 1$ with positive logarithm for $p \ge 2$. -/
theorem numberField_inert_norm_gt_one (F : Type*) [Field F] [NumberField F]
    {p : ℕ} (hp : 2 ≤ p) :
    (1 : ℝ) ≤ (numberFieldDegree F : ℝ) ∧
      1 < (p : ℝ) ^ (numberFieldDegree F : ℝ) ∧
      0 < Real.log ((p : ℝ) ^ (numberFieldDegree F : ℝ)) := by
  have hdeg : (1 : ℝ) ≤ (numberFieldDegree F : ℝ) := by exact_mod_cast numberFieldDegree_pos F
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hrpow : 1 < (p : ℝ) ^ (numberFieldDegree F : ℝ) :=
    Real.one_lt_rpow (by linarith) (by linarith)
  exact ⟨hdeg, hrpow, Real.log_pos hrpow⟩

@[scoped simp] theorem sarnakExponent_one : sarnakExponent 1 = 0 := by norm_num [sarnakExponent]

@[scoped simp] theorem rankinConvergenceAbscissa_one : rankinConvergenceAbscissa 1 = 0 := by
  norm_num [rankinConvergenceAbscissa]

@[scoped simp] theorem saddleCutoffScale_one : saddleCutoffScale 1 = 1 := by
  norm_num [saddleCutoffScale]

/-- Explicit value $\theta_{\mathrm{LRS}}(2) = \frac{3}{10}$ for $\mathrm{GL}_2$. -/
theorem sarnakExponent_two : sarnakExponent 2 = 3 / 10 := by norm_num [sarnakExponent]

/-- Explicit value $\theta_{\mathrm{LRS}}(3) = \frac{2}{5}$ for $\mathrm{GL}_3$. -/
theorem sarnakExponent_three : sarnakExponent 3 = 2 / 5 := by norm_num [sarnakExponent]

/-- Explicit value $\theta_{\mathrm{LRS}}(4) = \frac{15}{34}$ for $\mathrm{GL}_4$. -/
theorem sarnakExponent_four : sarnakExponent 4 = 15 / 34 := by norm_num [sarnakExponent]

/-- Closed form $\theta_{\mathrm{LRS}}(n) = \frac{n^2 - 1}{2(n^2 + 1)}$ with $n^2 + 1 > 0$. -/
theorem sarnakExponent_eq_div (n : ℕ) :
    0 < (n : ℝ) ^ 2 + 1 ∧ sarnakExponent n = ((n : ℝ) ^ 2 - 1) / (2 * ((n : ℝ) ^ 2 + 1)) := by
  have hden : 0 < (n : ℝ) ^ 2 + 1 := by positivity
  refine ⟨hden, ?_⟩
  unfold sarnakExponent
  have hne : (n : ℝ) ^ 2 + 1 ≠ 0 := ne_of_gt hden
  field_simp [hne]
  ring

/-- For every rank $n \ge 2$, $\theta_{\mathrm{LRS}}(n) = \frac{1}{2} - \frac{1}{n^2 + 1} > 0$. -/
theorem sarnakExponent_pos {n : ℕ} (hn : 2 ≤ n) : 0 < sarnakExponent n := by
  have hn_real : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  rw [(sarnakExponent_eq_div n).2]
  exact div_pos (by nlinarith) (by positivity)

/-- Strict improvement over $\frac{1}{2}$ with exact gap
$\frac{1}{2} - \theta_{\mathrm{LRS}}(n) = \frac{1}{n^2 + 1}$. -/
theorem sarnakExponent_lt_one_half_and_gap (n : ℕ) :
    sarnakExponent n < 1 / 2 ∧ 1 / 2 - sarnakExponent n = 1 / ((n : ℝ) ^ 2 + 1) := by
  have hinv : 0 < 1 / ((n : ℝ) ^ 2 + 1) := div_pos one_pos (by positivity)
  unfold sarnakExponent
  exact ⟨by linarith, by ring⟩

/-- Strict monotonicity $\theta_{\mathrm{LRS}}(m) < \theta_{\mathrm{LRS}}(n)$ for $1 \le m < n$. -/
theorem sarnakExponent_strictMono {m n : ℕ} (hm : 1 ≤ m) (hmn : m < n) :
    sarnakExponent m < sarnakExponent n := by
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
  have hmn_real : (m : ℝ) < (n : ℝ) := by exact_mod_cast hmn
  have hsq : (m : ℝ) ^ 2 + 1 < (n : ℝ) ^ 2 + 1 := by
    have hmul1 := mul_lt_mul_of_pos_left hmn_real hm_pos
    have hmul2 := mul_lt_mul_of_pos_right hmn_real (lt_trans hm_pos hmn_real)
    linarith [sq (m : ℝ), sq (n : ℝ)]
  have hdiv := one_div_lt_one_div_of_lt (by positivity) hsq
  unfold sarnakExponent
  linarith

/-- Strict improvement over Serre's bound $\frac{1}{2} - \frac{1}{n^2 + 2}$ with exact gain
$\frac{1}{(n^2 + 1)(n^2 + 2)}$. -/
theorem sarnakExponent_lt_serreLandauExponent (n : ℕ) :
    sarnakExponent n < serreLandauExponent n ∧ serreLandauExponent n < 1 / 2 ∧
      serreLandauExponent n - sarnakExponent n =
        1 / (((n : ℝ) ^ 2 + 1) * ((n : ℝ) ^ 2 + 2)) := by
  have hd1 : 0 < (n : ℝ) ^ 2 + 1 := by positivity
  have hd2 : 0 < (n : ℝ) ^ 2 + 2 := by positivity
  have hdiff : serreLandauExponent n - sarnakExponent n =
      1 / (((n : ℝ) ^ 2 + 1) * ((n : ℝ) ^ 2 + 2)) := by
    unfold serreLandauExponent sarnakExponent
    have hne1 : (n : ℝ) ^ 2 + 1 ≠ 0 := ne_of_gt hd1
    have hne2 : (n : ℝ) ^ 2 + 2 ≠ 0 := ne_of_gt hd2
    field_simp [hne1, hne2]
    ring
  have hpos : 0 < 1 / (((n : ℝ) ^ 2 + 1) * ((n : ℝ) ^ 2 + 2)) := div_pos one_pos (mul_pos hd1 hd2)
  have hinv2 : 0 < 1 / ((n : ℝ) ^ 2 + 2) := div_pos one_pos hd2
  unfold serreLandauExponent at hdiff ⊢
  exact ⟨by linarith, by linarith, hdiff⟩

/-- Properties of the Rankin-Selberg convergence abscissa: $\sigma_{\mathrm{LRS}}(n) =
2 \theta_{\mathrm{LRS}}(n)$, $\theta_{\mathrm{LRS}}(n) < \sigma_{\mathrm{LRS}}(n) < 1$ for
$n \ge 2$, and $\sigma_{\mathrm{LRS}}(n) - \theta_{\mathrm{LRS}}(n) = \theta_{\mathrm{LRS}}(n)$. -/
theorem rankinConvergenceAbscissa_properties {n : ℕ} (hn : 2 ≤ n) :
    rankinConvergenceAbscissa n = 2 * sarnakExponent n ∧
      sarnakExponent n < rankinConvergenceAbscissa n ∧
      rankinConvergenceAbscissa n - sarnakExponent n = sarnakExponent n ∧
      rankinConvergenceAbscissa n < 1 := by
  have hdouble : rankinConvergenceAbscissa n = 2 * sarnakExponent n := by
    unfold rankinConvergenceAbscissa sarnakExponent
    ring
  have hpos : 0 < sarnakExponent n := sarnakExponent_pos hn
  have htwo : 0 < 2 / ((n : ℝ) ^ 2 + 1) := div_pos two_pos (by positivity)
  have hlt_one : rankinConvergenceAbscissa n < 1 := by
    unfold rankinConvergenceAbscissa
    linarith
  exact ⟨hdouble, by linarith, by linarith, hlt_one⟩

/-- Equivalence between $(n^2 + 1)(\frac{1}{2} - \theta) \ge 1$,
$2\theta \le 1 - \frac{2}{n^2 + 1}$, and $\theta \le \theta_{\mathrm{LRS}}(n)$. -/
theorem degree_pole_balance_iff (n : ℕ) (θ : ℝ) :
    (1 ≤ ((n : ℝ) ^ 2 + 1) * (1 / 2 - θ) ↔ θ ≤ sarnakExponent n) ∧
      (2 * θ ≤ rankinConvergenceAbscissa n ↔ θ ≤ sarnakExponent n) := by
  have hd : 0 < (n : ℝ) ^ 2 + 1 := by positivity
  constructor
  · constructor
    · intro hbal
      have hdiv : 1 / ((n : ℝ) ^ 2 + 1) ≤ 1 / 2 - θ := (div_le_iff₀ hd).mpr (by linarith)
      unfold sarnakExponent
      linarith
    · intro hθ
      unfold sarnakExponent at hθ
      have hmul := (div_le_iff₀ hd).mp (by linarith : 1 / ((n : ℝ) ^ 2 + 1) ≤ 1 / 2 - θ)
      linarith
  · unfold rankinConvergenceAbscissa sarnakExponent
    have htwo : 2 / ((n : ℝ) ^ 2 + 1) = 2 * (1 / ((n : ℝ) ^ 2 + 1)) := by ring
    rw [htwo]
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- At the saddle cutoff $\kappa^*(n) = \frac{n^2 + 1}{2}$, the pole rate $\kappa - 1$ equals the
dual rate $\frac{n^2 - 1}{2}$, and $R_n(\kappa^*(n)) = \theta_{\mathrm{LRS}}(n)$. -/
theorem twistEnvelopeRate_saddleCutoffScale (n : ℕ) :
    0 < saddleCutoffScale n ∧
      saddleCutoffScale n - 1 = ((n : ℝ) ^ 2 - 1) / 2 ∧
      twistEnvelopeRate n (saddleCutoffScale n) = sarnakExponent n := by
  have hpos : 0 < saddleCutoffScale n := by
    unfold saddleCutoffScale
    positivity
  have heq : saddleCutoffScale n - 1 = ((n : ℝ) ^ 2 - 1) / 2 := by
    unfold saddleCutoffScale
    ring
  refine ⟨hpos, heq, ?_⟩
  unfold twistEnvelopeRate
  rw [heq, max_self]
  unfold saddleCutoffScale
  rw [(sarnakExponent_eq_div n).2]
  have hd : (n : ℝ) ^ 2 + 1 ≠ 0 := ne_of_gt (sarnakExponent_eq_div n).1
  field_simp [hd]

/-- Variational minimax optimality of $\theta_{\mathrm{LRS}}(n)$: for every $n \ge 2$ and
$\kappa > 0$, $\theta_{\mathrm{LRS}}(n) \le R_n(\kappa)$, with equality iff
$\kappa = \kappa^*(n) = \frac{n^2 + 1}{2}$. -/
theorem sarnakExponent_le_twistEnvelopeRate_and_eq_iff {n : ℕ} (hn : 2 ≤ n) {κ : ℝ} (hκ : 0 < κ) :
    sarnakExponent n ≤ twistEnvelopeRate n κ ∧
      (twistEnvelopeRate n κ = sarnakExponent n ↔ κ = saddleCutoffScale n) := by
  have hn_real : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hnum_pos : 0 < (n : ℝ) ^ 2 - 1 := by nlinarith
  have htwo_κ : 0 < 2 * κ := by linarith
  have hle : sarnakExponent n ≤ twistEnvelopeRate n κ := by
    by_cases hcase : κ ≤ saddleCutoffScale n
    · have hdual_ge : κ - 1 ≤ ((n : ℝ) ^ 2 - 1) / 2 := by
        unfold saddleCutoffScale at hcase
        linarith
      unfold twistEnvelopeRate
      rw [max_eq_right hdual_ge, (sarnakExponent_eq_div n).2,
        div_le_div_iff₀ (by positivity) htwo_κ]
      unfold saddleCutoffScale at hcase
      nlinarith
    · push Not at hcase
      have hpole_ge : ((n : ℝ) ^ 2 - 1) / 2 ≤ κ - 1 := by
        unfold saddleCutoffScale at hcase
        linarith
      unfold twistEnvelopeRate
      rw [max_eq_left hpole_ge, (sarnakExponent_eq_div n).2, div_le_div_iff₀ (by positivity) htwo_κ]
      unfold saddleCutoffScale at hcase
      nlinarith
  refine ⟨hle, ⟨fun heq ↦ ?_, fun hκ_eq ↦ ?_⟩⟩
  · by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hdual_ge : κ - 1 ≤ ((n : ℝ) ^ 2 - 1) / 2 := by
        unfold saddleCutoffScale at hlt
        linarith
      unfold twistEnvelopeRate at heq
      rw [max_eq_right hdual_ge, (sarnakExponent_eq_div n).2] at heq
      have hcross := (div_eq_div_iff (ne_of_gt htwo_κ) (by positivity)).mp heq
      unfold saddleCutoffScale at hlt
      nlinarith
    · have hpole_ge : ((n : ℝ) ^ 2 - 1) / 2 ≤ κ - 1 := by
        unfold saddleCutoffScale at hgt
        linarith
      unfold twistEnvelopeRate at heq
      rw [max_eq_left hpole_ge, (sarnakExponent_eq_div n).2] at heq
      have hcross := (div_eq_div_iff (ne_of_gt htwo_κ) (by positivity)).mp heq
      unfold saddleCutoffScale at hgt
      nlinarith
  · rw [hκ_eq]
    exact (twistEnvelopeRate_saddleCutoffScale n).2.2

/-- Asymptotic conductor-growth extraction: if an admissible `RankinTwistBalance` satisfies
$c \, Q^{2\theta\kappa} \le C_{\mathrm{pole}} Q^{\kappa - 1} + C_{\mathrm{dual}} Q^{(n^2 - 1)/2}$
for arbitrarily large twist norm scales $Q \ge 2$, then $\theta \le R_n(\kappa)$. -/
theorem le_twistEnvelopeRate_of_asymptotic_balance {B : RankinTwistBalance}
    (hB : IsAdmissibleTwistBalance B) (θ : ℝ)
    (hasymp : ∀ M : ℝ, ∃ Q : ℝ, max 2 M ≤ Q ∧ B.signalAt θ Q ≤ B.envelopeAt Q) :
    θ ≤ twistEnvelopeRate B.rank B.cutoffExponent := by
  rcases hB with ⟨_, hκ, hsig, hpole, hdual⟩
  by_contra hgt
  push Not at hgt
  set E : ℝ := max (B.cutoffExponent - 1) (((B.rank : ℝ) ^ 2 - 1) / 2)
  have htwo_κ : 0 < 2 * B.cutoffExponent := by linarith
  have hδ : 0 < 2 * θ * B.cutoffExponent - E := by
    unfold twistEnvelopeRate at hgt
    have hmul := (div_lt_iff₀ htwo_κ).mp hgt
    linarith
  set δ : ℝ := 2 * θ * B.cutoffExponent - E
  set K : ℝ := (B.poleWeight + B.dualWeight + 1) / B.signalWeight
  set M₀ : ℝ := Real.exp ((Real.log K + 1) / δ)
  rcases hasymp M₀ with ⟨Q, hQ_ge, hQ_bal⟩
  have hQ_two : (2 : ℝ) ≤ Q := le_trans (le_max_left 2 M₀) hQ_ge
  have hQ_M₀ : M₀ ≤ Q := le_trans (le_max_right 2 M₀) hQ_ge
  have hQ_pos : 0 < Q := by linarith
  have hQ_ge_one : 1 ≤ Q := by linarith
  have henv_le : B.envelopeAt Q ≤ (B.poleWeight + B.dualWeight) * Q ^ E := by
    unfold RankinTwistBalance.envelopeAt
    have hp_exp : B.cutoffExponent - 1 ≤ E := le_max_left _ _
    have hd_exp : ((B.rank : ℝ) ^ 2 - 1) / 2 ≤ E := le_max_right _ _
    have h1 : B.poleWeight * Q ^ (B.cutoffExponent - 1) ≤ B.poleWeight * Q ^ E :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hQ_ge_one hp_exp) hpole
    have h2 : B.dualWeight * Q ^ (((B.rank : ℝ) ^ 2 - 1) / 2) ≤ B.dualWeight * Q ^ E :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hQ_ge_one hd_exp) hdual
    linarith
  have hsig_eq : 2 * θ * B.cutoffExponent = δ + E := by
    change 2 * θ * B.cutoffExponent = (2 * θ * B.cutoffExponent - E) + E
    ring
  have hsig_split : B.signalAt θ Q = B.signalWeight * Q ^ δ * Q ^ E := by
    unfold RankinTwistBalance.signalAt
    rw [hsig_eq, Real.rpow_add hQ_pos]
    ring
  have hQE_pos : 0 < Q ^ E := Real.rpow_pos_of_pos hQ_pos E
  have hQδ_le : B.signalWeight * Q ^ δ ≤ B.poleWeight + B.dualWeight :=
    le_of_mul_le_mul_right (by linarith [hQ_bal, henv_le, hsig_split]) hQE_pos
  have hQδ_lt_K : Q ^ δ < K := (lt_div_iff₀ hsig).mpr (by linarith)
  have hlog_M₀ : (Real.log K + 1) / δ ≤ Real.log Q := by
    simpa [M₀] using Real.log_le_log (Real.exp_pos _) hQ_M₀
  have hmul_log := (div_le_iff₀ hδ).mp hlog_M₀
  have hlog_Qδ : Real.log (Q ^ δ) = δ * Real.log Q := Real.log_rpow hQ_pos δ
  have hlog_lt : Real.log (Q ^ δ) < Real.log K :=
    Real.log_lt_log (Real.rpow_pos_of_pos hQ_pos δ) hQδ_lt_K
  linarith

/-- Symmetric saddle-balance theorem: if `IsSaddleTwistBalance B` holds and both $\theta$ and
$-\theta$ satisfy the asymptotic twist-conductor inequality, then
$|\theta| \le \frac{1}{2} - \frac{1}{n^2 + 1}$ and $(n^2 + 1)(\frac{1}{2} - |\theta|) \ge 1$. -/
theorem abs_le_sarnakExponent_of_saddle_balance {B : RankinTwistBalance}
    (hB : IsSaddleTwistBalance B) (θ : ℝ)
    (hpos : ∀ M : ℝ, ∃ Q : ℝ, max 2 M ≤ Q ∧ B.signalAt θ Q ≤ B.envelopeAt Q)
    (hneg : ∀ M : ℝ, ∃ Q : ℝ, max 2 M ≤ Q ∧ B.signalAt (-θ) Q ≤ B.envelopeAt Q) :
    |θ| ≤ sarnakExponent B.rank ∧ 1 ≤ ((B.rank : ℝ) ^ 2 + 1) * (1 / 2 - |θ|) := by
  rcases hB with ⟨hadm, hcut⟩
  have hrate_eq : twistEnvelopeRate B.rank B.cutoffExponent = sarnakExponent B.rank := by
    rw [hcut]
    exact (twistEnvelopeRate_saddleCutoffScale B.rank).2.2
  have hupper : θ ≤ sarnakExponent B.rank :=
    hrate_eq ▸ le_twistEnvelopeRate_of_asymptotic_balance hadm θ hpos
  have hlower : -θ ≤ sarnakExponent B.rank :=
    hrate_eq ▸ le_twistEnvelopeRate_of_asymptotic_balance hadm (-θ) hneg
  have habs : |θ| ≤ sarnakExponent B.rank := abs_le.mpr ⟨by linarith, hupper⟩
  exact ⟨habs, (degree_pole_balance_iff B.rank |θ|).1.mpr habs⟩

/-- Ground verification of `glTwoSaddleBalance` and `instInhabitedRankinTwistBalance`. -/
theorem isSaddleTwistBalance_glTwoSaddleBalance :
    IsSaddleTwistBalance glTwoSaddleBalance ∧
      (default : RankinTwistBalance) = glTwoSaddleBalance ∧
      glTwoSaddleBalance.signalAt (3 / 10) 4 = 8 / 3 ∧
      glTwoSaddleBalance.envelopeAt 4 = 142 / 5 := by
  have h4 : (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) := by norm_num
  refine ⟨?_, rfl, ?_, ?_⟩
  · unfold IsSaddleTwistBalance IsAdmissibleTwistBalance glTwoSaddleBalance saddleCutoffScale
    norm_num
  · unfold RankinTwistBalance.signalAt glTwoSaddleBalance
    have hpow : (4 : ℝ) ^ (2 * (3 / 10 : ℝ) * (5 / 2 : ℝ)) = 8 := by
      rw [h4, ← Real.rpow_mul (by positivity)]
      norm_num
    rw [hpow]
    norm_num
  · unfold RankinTwistBalance.envelopeAt glTwoSaddleBalance
    have hp1 : (4 : ℝ) ^ ((5 / 2 : ℝ) - 1) = 8 := by
      rw [h4, ← Real.rpow_mul (by positivity)]
      norm_num
    have hp2 : (4 : ℝ) ^ ((((2 : ℕ) : ℝ) ^ 2 - 1) / 2) = 8 := by
      rw [h4, ← Real.rpow_mul (by positivity)]
      norm_num
    rw [hp1, hp2]
    norm_num

/-- Ground verification of `glThreeSaddleBalance` at $Q = 2$ and $\theta = \frac{2}{5}$. -/
theorem isSaddleTwistBalance_glThreeSaddleBalance :
    IsSaddleTwistBalance glThreeSaddleBalance ∧
      glThreeSaddleBalance.signalAt (2 / 5) 2 = 32 / 7 ∧
      glThreeSaddleBalance.envelopeAt 2 = 236 / 3 := by
  refine ⟨?_, ?_, ?_⟩
  · unfold IsSaddleTwistBalance IsAdmissibleTwistBalance glThreeSaddleBalance saddleCutoffScale
    norm_num
  · unfold RankinTwistBalance.signalAt glThreeSaddleBalance
    have hexp : (2 : ℝ) * (2 / 5 : ℝ) * 5 = (4 : ℕ) := by norm_num
    rw [hexp, Real.rpow_natCast]
    norm_num
  · unfold RankinTwistBalance.envelopeAt glThreeSaddleBalance
    have hexp1 : (5 : ℝ) - 1 = (4 : ℕ) := by norm_num
    have hexp2 : (((3 : ℕ) : ℝ) ^ 2 - 1) / 2 = (4 : ℕ) := by norm_num
    rw [hexp1, hexp2, Real.rpow_natCast]
    norm_num

/-- Direct saddle-balance realization for `glTwoSaddleBalance`. -/
theorem isSaddleTwistBalance_glTwo : IsSaddleTwistBalance glTwoSaddleBalance :=
  isSaddleTwistBalance_glTwoSaddleBalance.1

/-- Direct twist-balance admissibility realization for `glTwoSaddleBalance`. -/
theorem isAdmissibleTwistBalance_glTwo : IsAdmissibleTwistBalance glTwoSaddleBalance :=
  isSaddleTwistBalance_glTwo.1

/-! ### Uniform Finite-Place Unramified Satake Bounds and Hecke Eigenvalue Traces -/

/-- Pure local parameter record at an unramified finite place of $\mathrm{GL}_n(\mathbb{A}_F)$,
storing the residue norm $q \ge 2$, the Satake parameters $\alpha : \mathrm{Fin}\,n \to \mathbb{C}$,
and the contragredient Satake parameters $\widetilde{\alpha} : \mathrm{Fin}\,n \to \mathbb{C}$. -/
structure SatakeLocalFactor (n : ℕ) where
  /-- Cardinality $q = \mathfrak{N}\mathfrak{p}_v$ of the local residue field. -/
  residueNorm : ℕ
  /-- Unramified Satake parameters $(\alpha_1, \dots, \alpha_n) \in \mathbb{C}^n$. -/
  satake : Fin n → ℂ
  /-- Contragredient Satake parameters $(\widetilde{\alpha}_1, \dots, \widetilde{\alpha}_n)$. -/
  contragredient : Fin n → ℂ

@[scoped ext] theorem SatakeLocalFactor.ext {n : ℕ} {P₁ P₂ : SatakeLocalFactor n}
    (hnorm : P₁.residueNorm = P₂.residueNorm) (hsat : P₁.satake = P₂.satake)
    (hcontra : P₁.contragredient = P₂.contragredient) : P₁ = P₂ := by
  cases P₁
  cases P₂
  simp only [SatakeLocalFactor.mk.injEq]
  exact ⟨hnorm, hsat, hcontra⟩

/-- The logarithmic Satake exponent $\theta_j = \frac{\log \|\alpha_j\|}{\log q}$. -/
noncomputable def satakeLogExponent {n : ℕ} (P : SatakeLocalFactor n) (j : Fin n) : ℝ :=
  Real.log ‖P.satake j‖ / Real.log (P.residueNorm : ℝ)

/-- The unramified Hecke eigenvalue trace $a_v(\pi) = \sum_{j=1}^n \alpha_j$. -/
noncomputable def heckeEigenvalue {n : ℕ} (P : SatakeLocalFactor n) : ℂ := ∑ j : Fin n, P.satake j

/-- The contragredient Hecke trace $a_v(\widetilde{\pi}) = \sum_{j=1}^n \widetilde{\alpha}_j$. -/
noncomputable def dualHeckeEigenvalue {n : ℕ} (P : SatakeLocalFactor n) : ℂ :=
  ∑ j : Fin n, P.contragredient j

/-- The $k$-th prime-power Newton trace $\sum_{j=1}^n \alpha_j^k$. -/
noncomputable def heckePowerTrace {n : ℕ} (P : SatakeLocalFactor n) (k : ℕ) : ℂ :=
  ∑ j : Fin n, (P.satake j) ^ k

/-- Structural admissibility of an unramified finite-place factor on $\mathrm{GL}_n$. -/
def IsUnitarySatakeFactor {n : ℕ} (P : SatakeLocalFactor n) : Prop :=
  2 ≤ n ∧ 2 ≤ P.residueNorm ∧ (∀ j : Fin n, 0 < ‖P.satake j‖) ∧
    (∏ j : Fin n, ‖P.satake j‖ = 1) ∧ (∀ j : Fin n, P.satake j * P.contragredient j = 1)

/-- Unitary self-contragredient symmetry $\widetilde{\pi}_v \simeq \overline{\pi}_v$. -/
def IsSelfContragredient {n : ℕ} (P : SatakeLocalFactor n) : Prop :=
  IsUnitarySatakeFactor P ∧
    ∃ σ : Equiv.Perm (Fin n), ∀ j : Fin n, P.contragredient j = star (P.satake (σ j))

/-- The Generalized Ramanujan temperedness condition $\|\alpha_j\| = 1$ for all $j$. -/
def IsTemperedSatake {n : ℕ} (P : SatakeLocalFactor n) : Prop :=
  IsUnitarySatakeFactor P ∧ ∀ j : Fin n, ‖P.satake j‖ = 1

/-- Uniform Satake bound $|\log \|\alpha_j\| / \log q| \le \theta_{\mathrm{LRS}}(n)$. -/
def IsSarnakBounded {n : ℕ} (P : SatakeLocalFactor n) : Prop :=
  IsUnitarySatakeFactor P ∧ ∀ j : Fin n, |satakeLogExponent P j| ≤ sarnakExponent n

/-- Concrete tempered $\mathrm{GL}_2$ Satake factor at $q = 3$ on the unit circle. -/
noncomputable def glTwoTemperedFactor : SatakeLocalFactor 2 where
  residueNorm := 3
  satake := ![(3 + 4 * Complex.I) / 5, (4 + 3 * Complex.I) / 5]
  contragredient := ![(3 - 4 * Complex.I) / 5, (4 - 3 * Complex.I) / 5]

/-- Concrete non-tempered complementary $\mathrm{GL}_2$ Satake factor at $q = 16$ with norms
$(2, \frac{1}{2}) = (16^{1/4}, 16^{-1/4})$. -/
noncomputable def glTwoComplementaryFactor : SatakeLocalFactor 2 where
  residueNorm := 16
  satake := ![2 * Complex.I, (1 / 2 : ℂ) * Complex.I]
  contragredient := ![-(1 / 2 : ℂ) * Complex.I, -2 * Complex.I]

/-- Concrete tempered $\mathrm{GL}_3$ Satake factor at $q = 5$ on the unit circle. -/
noncomputable def glThreeTemperedFactor : SatakeLocalFactor 3 where
  residueNorm := 5
  satake := ![(3 + 4 * Complex.I) / 5, (5 + 12 * Complex.I) / 13, (12 + 5 * Complex.I) / 13]
  contragredient :=
    ![(3 - 4 * Complex.I) / 5, (5 - 12 * Complex.I) / 13, (12 - 5 * Complex.I) / 13]

/-- Default `SatakeLocalFactor 2` instance backed by `glTwoTemperedFactor`. -/
noncomputable scoped instance instInhabitedSatakeLocalFactor : Inhabited (SatakeLocalFactor 2) :=
  ⟨glTwoTemperedFactor⟩

@[scoped simp] theorem heckePowerTrace_zero {n : ℕ} (P : SatakeLocalFactor n) :
    heckePowerTrace P 0 = (n : ℂ) := by
  unfold heckePowerTrace
  simp

@[scoped simp] theorem heckePowerTrace_one {n : ℕ} (P : SatakeLocalFactor n) :
    heckePowerTrace P 1 = heckeEigenvalue P := by
  unfold heckePowerTrace heckeEigenvalue
  simp

private lemma forall_fin_three {P : Fin 3 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) :
    ∀ j : Fin 3, P j := fun j ↦
  match j with
  | ⟨0, _⟩ => h0
  | ⟨1, _⟩ => h1
  | ⟨2, _⟩ => h2

private lemma complex_norm_eq_one_of_re_im {z : ℂ} (h : z.re ^ 2 + z.im ^ 2 = 1) : ‖z‖ = 1 := by
  have hnsq : Complex.normSq z = 1 := by
    rw [Complex.normSq_apply]
    linarith [sq z.re, sq z.im]
  have hsq : ‖z‖ ^ 2 = 1 := by
    rw [← Complex.normSq_eq_norm_sq]
    exact hnsq
  nlinarith [norm_nonneg z]

private lemma pythagorean_norm_and_conj {a b c : ℝ} (hc : c ≠ 0) (hpyth : a ^ 2 + b ^ 2 = c ^ 2) :
    ‖((a : ℂ) + (b : ℂ) * Complex.I) / (c : ℂ)‖ = 1 ∧
      (((a : ℂ) + (b : ℂ) * Complex.I) / (c : ℂ)) *
        (((a : ℂ) - (b : ℂ) * Complex.I) / (c : ℂ)) = 1 := by
  have hnorm : ‖((a : ℂ) + (b : ℂ) * Complex.I) / (c : ℂ)‖ = 1 := by
    apply complex_norm_eq_one_of_re_im
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
      Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero, Complex.add_im,
      Complex.mul_im, zero_add, Complex.div_ofReal_re, Complex.div_ofReal_im]
    field_simp [hc]
    exact hpyth
  have hc_c : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc
  have hsq : ((a : ℂ) + (b : ℂ) * Complex.I) * ((a : ℂ) - (b : ℂ) * Complex.I) = (c : ℂ) ^ 2 := by
    calc
      ((a : ℂ) + (b : ℂ) * Complex.I) * ((a : ℂ) - (b : ℂ) * Complex.I) =
          (a : ℂ) ^ 2 - (b : ℂ) ^ 2 * Complex.I ^ 2 := by ring
      _ = ((a ^ 2 + b ^ 2 : ℝ) : ℂ) := by
        rw [Complex.I_sq]
        push_cast
        ring
      _ = (c : ℂ) ^ 2 := by
        rw [hpyth]
        push_cast
        rfl
  refine ⟨hnorm, ?_⟩
  field_simp [hc_c]
  exact hsq

private lemma isSelfContragredient_two_half_pair {q : ℕ} (hq : 2 ≤ q) :
    IsSelfContragredient
      ⟨q, ![2 * Complex.I, (1 / 2 : ℂ) * Complex.I],
        ![-(1 / 2 : ℂ) * Complex.I, -2 * Complex.I]⟩ := by
  refine ⟨⟨by decide, hq, Fin.forall_fin_two.mpr ⟨by simp, by simp⟩, ?_,
    Fin.forall_fin_two.mpr ⟨by simp [mul_assoc, mul_left_comm],
      by simp [mul_assoc, mul_left_comm]⟩⟩,
    Equiv.swap 0 1, Fin.forall_fin_two.mpr ⟨by simp, by simp⟩⟩
  rw [Fin.prod_univ_two]
  simp

/-- Explicit local norm positivity, strict $> 1$ inequality, positive logarithm, contragredient
norm inversion, and zero-sum logarithmic determinant identity for `IsUnitarySatakeFactor`. -/
theorem IsUnitarySatakeFactor.local_identities {n : ℕ} {P : SatakeLocalFactor n}
    (hP : IsUnitarySatakeFactor P) :
    0 < P.residueNorm ∧ (1 : ℝ) < (P.residueNorm : ℝ) ∧ 0 < Real.log (P.residueNorm : ℝ) ∧
      (∀ j : Fin n, ‖P.contragredient j‖ = ‖P.satake j‖⁻¹) ∧
      ∑ j : Fin n, satakeLogExponent P j = 0 := by
  rcases hP with ⟨_, hq, hpos, hdet, hinv⟩
  have hq_pos : 0 < P.residueNorm := by omega
  have hq2 : (2 : ℝ) ≤ (P.residueNorm : ℝ) := by exact_mod_cast hq
  have hq_gt_one : (1 : ℝ) < (P.residueNorm : ℝ) := by linarith
  have hcontra_norm : ∀ j : Fin n, ‖P.contragredient j‖ = ‖P.satake j‖⁻¹ := fun j ↦ by
    have hmul : ‖P.satake j‖ * ‖P.contragredient j‖ = 1 := by
      rw [← norm_mul, hinv j, norm_one]
    exact eq_inv_of_mul_eq_one_right hmul
  have hsum_zero : ∑ j : Fin n, satakeLogExponent P j = 0 := by
    unfold satakeLogExponent
    rw [← Finset.sum_div, ← Real.log_prod fun j _ ↦ ne_of_gt (hpos j), hdet,
      Real.log_one, zero_div]
  exact ⟨hq_pos, hq_gt_one, Real.log_pos hq_gt_one, hcontra_norm, hsum_zero⟩

/-- Under unitary self-contragredient symmetry, the logarithmic Satake exponents are closed under
negation via the pairing permutation $\sigma$. -/
theorem IsSelfContragredient.exists_neg_logExponent {n : ℕ} {P : SatakeLocalFactor n}
    (hP : IsSelfContragredient P) :
    ∃ σ : Equiv.Perm (Fin n), ∀ j : Fin n, satakeLogExponent P (σ j) = -satakeLogExponent P j := by
  rcases hP with ⟨hunit, σ, hσ⟩
  refine ⟨σ, fun j ↦ ?_⟩
  have hnorm_eq : ‖P.satake (σ j)‖ = ‖P.satake j‖⁻¹ := by
    rw [← norm_star, ← hσ j, (hunit.local_identities).2.2.2.1 j]
  unfold satakeLogExponent
  rw [hnorm_eq, Real.log_inv, neg_div]

/-- Equivalence between $|\log \|\alpha\| / \log q| \le \theta$ and the two-sided norm sandwich
$q^{-\theta} \le \|\alpha\| \le q^\theta$ for $q \ge 2$ and $\|\alpha\| > 0$. -/
theorem abs_log_norm_div_log_le_iff_norm_sandwich {q : ℕ} (hq : 2 ≤ q) {α : ℂ}
    (hα : 0 < ‖α‖) (θ : ℝ) :
    |Real.log ‖α‖ / Real.log (q : ℝ)| ≤ θ ↔ (q : ℝ) ^ (-θ) ≤ ‖α‖ ∧ ‖α‖ ≤ (q : ℝ) ^ θ := by
  have hq2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hq_gt_one : (1 : ℝ) < (q : ℝ) := by linarith
  have hq_pos : (0 : ℝ) < (q : ℝ) := by linarith
  have hlog_pos : 0 < Real.log (q : ℝ) := Real.log_pos hq_gt_one
  rw [abs_le, le_div_iff₀ hlog_pos, div_le_iff₀ hlog_pos,
    ← Real.log_rpow hq_pos (-θ), ← Real.log_rpow hq_pos θ,
    Real.log_le_log_iff (Real.rpow_pos_of_pos hq_pos (-θ)) hα,
    Real.log_le_log_iff hα (Real.rpow_pos_of_pos hq_pos θ)]

/-- Unconditional finite-place Luo-Rudnick-Sarnak derivation from the rank-$n$ saddle
twist-conductor asymptotic inequality. -/
theorem isSarnakBounded_of_saddle_balance {n : ℕ} {P : SatakeLocalFactor n}
    (hP : IsSelfContragredient P) {B : RankinTwistBalance}
    (hB : IsSaddleTwistBalance B) (hrank : B.rank = n)
    (hasymp : ∀ j : Fin n, ∀ M : ℝ, ∃ Q : ℝ,
      max 2 M ≤ Q ∧ B.signalAt (satakeLogExponent P j) Q ≤ B.envelopeAt Q) :
    IsSarnakBounded P := by
  rcases hP.exists_neg_logExponent with ⟨σ, hσ⟩
  refine ⟨hP.1, fun j ↦ ?_⟩
  have hneg : ∀ M : ℝ, ∃ Q : ℝ,
      max 2 M ≤ Q ∧ B.signalAt (-satakeLogExponent P j) Q ≤ B.envelopeAt Q := fun M ↦ by
    rw [← hσ j]
    exact hasymp (σ j) M
  have hbound :=
    (abs_le_sarnakExponent_of_saddle_balance hB (satakeLogExponent P j) (hasymp j) hneg).1
  rwa [hrank] at hbound

/-- Uniform finite-place Satake bound and two-sided norm sandwich for both $\alpha_j$ and
$\widetilde{\alpha}_j$ under `IsSarnakBounded`. -/
theorem IsSarnakBounded.norm_satake_sandwich {n : ℕ} {P : SatakeLocalFactor n}
    (hP : IsSarnakBounded P) (j : Fin n) :
    |Real.log ‖P.satake j‖ / Real.log (P.residueNorm : ℝ)| ≤ 1 / 2 - 1 / ((n : ℝ) ^ 2 + 1) ∧
      ((P.residueNorm : ℝ) ^ (-(1 / 2 - 1 / ((n : ℝ) ^ 2 + 1))) ≤ ‖P.satake j‖ ∧
        ‖P.satake j‖ ≤ (P.residueNorm : ℝ) ^ (1 / 2 - 1 / ((n : ℝ) ^ 2 + 1))) ∧
      ((P.residueNorm : ℝ) ^ (-(1 / 2 - 1 / ((n : ℝ) ^ 2 + 1))) ≤ ‖P.contragredient j‖ ∧
        ‖P.contragredient j‖ ≤ (P.residueNorm : ℝ) ^ (1 / 2 - 1 / ((n : ℝ) ^ 2 + 1))) := by
  have habs : |Real.log ‖P.satake j‖ / Real.log (P.residueNorm : ℝ)| ≤
      1 / 2 - 1 / ((n : ℝ) ^ 2 + 1) := hP.2 j
  have hα_pos : 0 < ‖P.satake j‖ := hP.1.2.2.1 j
  have hsand := (abs_log_norm_div_log_le_iff_norm_sandwich hP.1.2.1 hα_pos
    (1 / 2 - 1 / ((n : ℝ) ^ 2 + 1))).mp habs
  have hcontra_eq := (hP.1.local_identities).2.2.2.1 j
  have hq_nonneg : (0 : ℝ) ≤ (P.residueNorm : ℝ) := by positivity
  have hq_real_pos : (0 : ℝ) < (P.residueNorm : ℝ) := by
    exact_mod_cast (hP.1.local_identities).1
  have hcontra_low :
      (P.residueNorm : ℝ) ^ (-(1 / 2 - 1 / ((n : ℝ) ^ 2 + 1))) ≤ ‖P.contragredient j‖ := by
    rw [hcontra_eq, Real.rpow_neg hq_nonneg]
    exact inv_anti₀ hα_pos hsand.2
  have hcontra_high :
      ‖P.contragredient j‖ ≤ (P.residueNorm : ℝ) ^ (1 / 2 - 1 / ((n : ℝ) ^ 2 + 1)) := by
    rw [hcontra_eq]
    have hinv_le := inv_anti₀ (Real.rpow_pos_of_pos hq_real_pos _) hsand.1
    rwa [Real.rpow_neg hq_nonneg, inv_inv] at hinv_le
  exact ⟨habs, hsand, hcontra_low, hcontra_high⟩

/-- Every tempered Satake factor satisfies `IsSarnakBounded` with zero logarithmic exponents. -/
theorem IsTemperedSatake.isSarnakBounded {n : ℕ} {P : SatakeLocalFactor n}
    (hP : IsTemperedSatake P) :
    IsSarnakBounded P ∧ ∀ j : Fin n, satakeLogExponent P j = 0 := by
  have hzero : ∀ j : Fin n, satakeLogExponent P j = 0 := fun j ↦ by
    unfold satakeLogExponent
    rw [hP.2 j, Real.log_one, zero_div]
  refine ⟨⟨hP.1, fun j ↦ ?_⟩, hzero⟩
  rw [hzero j, abs_zero]
  exact le_of_lt (sarnakExponent_pos hP.1.1)

/-- Uniform Hecke eigenvalue trace, contragredient trace, strict Jacquet-Shalika improvement, and
prime-power Newton trace bounds under `IsSarnakBounded`. -/
theorem IsSarnakBounded.norm_hecke_and_powerTrace_le {n : ℕ} {P : SatakeLocalFactor n}
    (hP : IsSarnakBounded P) (k : ℕ) :
    ‖heckeEigenvalue P‖ ≤ (n : ℝ) * (P.residueNorm : ℝ) ^ (1 / 2 - 1 / ((n : ℝ) ^ 2 + 1)) ∧
      ‖dualHeckeEigenvalue P‖ ≤
        (n : ℝ) * (P.residueNorm : ℝ) ^ (1 / 2 - 1 / ((n : ℝ) ^ 2 + 1)) ∧
      ‖heckeEigenvalue P‖ < (n : ℝ) * (P.residueNorm : ℝ) ^ (1 / 2 : ℝ) ∧
      ‖heckePowerTrace P k‖ ≤ (n : ℝ) * (P.residueNorm : ℝ) ^ ((k : ℝ) * sarnakExponent n) := by
  have hsum1 : ∑ j : Fin n, ‖P.satake j‖ ≤
      (Finset.univ : Finset (Fin n)).card •
        (P.residueNorm : ℝ) ^ (1 / 2 - 1 / ((n : ℝ) ^ 2 + 1)) :=
    Finset.sum_le_card_nsmul Finset.univ _ _ fun j _ ↦ (hP.norm_satake_sandwich j).2.1.2
  have hhecke :
      ‖heckeEigenvalue P‖ ≤ (n : ℝ) * (P.residueNorm : ℝ) ^ (1 / 2 - 1 / ((n : ℝ) ^ 2 + 1)) :=
    le_trans (norm_sum_le _ _) (by simpa using hsum1)
  have hsum2 : ∑ j : Fin n, ‖P.contragredient j‖ ≤
      (Finset.univ : Finset (Fin n)).card •
        (P.residueNorm : ℝ) ^ (1 / 2 - 1 / ((n : ℝ) ^ 2 + 1)) :=
    Finset.sum_le_card_nsmul Finset.univ _ _ fun j _ ↦ (hP.norm_satake_sandwich j).2.2.2
  have hdual :
      ‖dualHeckeEigenvalue P‖ ≤
        (n : ℝ) * (P.residueNorm : ℝ) ^ (1 / 2 - 1 / ((n : ℝ) ^ 2 + 1)) :=
    le_trans (norm_sum_le _ _) (by simpa using hsum2)
  have hjs : ‖heckeEigenvalue P‖ < (n : ℝ) * (P.residueNorm : ℝ) ^ (1 / 2 : ℝ) := by
    have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hP.1.1
    have hrpow_lt := Real.rpow_lt_rpow_of_exponent_lt (hP.1.local_identities).2.1
      (sarnakExponent_lt_one_half_and_gap n).1
    exact lt_of_le_of_lt hhecke (mul_lt_mul_of_pos_left hrpow_lt (by linarith))
  have hpow :
      ‖heckePowerTrace P k‖ ≤ (n : ℝ) * (P.residueNorm : ℝ) ^ ((k : ℝ) * sarnakExponent n) := by
    have hq_pos : (0 : ℝ) < (P.residueNorm : ℝ) := by exact_mod_cast (hP.1.local_identities).1
    have hmul_pow : ((P.residueNorm : ℝ) ^ sarnakExponent n) ^ k =
        (P.residueNorm : ℝ) ^ ((k : ℝ) * sarnakExponent n) := by
      rw [← Real.rpow_natCast ((P.residueNorm : ℝ) ^ sarnakExponent n) k,
        ← Real.rpow_mul (le_of_lt hq_pos), mul_comm]
    have hsum_pow : ∑ j : Fin n, ‖(P.satake j) ^ k‖ ≤
        (Finset.univ : Finset (Fin n)).card • ((P.residueNorm : ℝ) ^ sarnakExponent n) ^ k :=
      Finset.sum_le_card_nsmul Finset.univ _ _ fun j _ ↦ by
        rw [norm_pow]
        exact pow_le_pow_left₀ (norm_nonneg _) (hP.norm_satake_sandwich j).2.1.2 k
    exact le_trans (norm_sum_le _ _) (by simpa [hmul_pow] using hsum_pow)
  exact ⟨hhecke, hdual, hjs, hpow⟩

/-- Ground verification of `glTwoTemperedFactor` and `instInhabitedSatakeLocalFactor`. -/
theorem isTemperedSatake_glTwoTemperedFactor :
    IsTemperedSatake glTwoTemperedFactor ∧
      IsSelfContragredient glTwoTemperedFactor ∧
      IsSarnakBounded glTwoTemperedFactor ∧
      (default : SatakeLocalFactor 2) = glTwoTemperedFactor ∧
      heckeEigenvalue glTwoTemperedFactor = (7 + 7 * Complex.I) / 5 ∧
      dualHeckeEigenvalue glTwoTemperedFactor = (7 - 7 * Complex.I) / 5 := by
  have hp0 := pythagorean_norm_and_conj (a := 3) (b := 4) (c := 5) (by norm_num) (by norm_num)
  have hp1 := pythagorean_norm_and_conj (a := 4) (b := 3) (c := 5) (by norm_num) (by norm_num)
  have hnorm0 : ‖glTwoTemperedFactor.satake 0‖ = 1 := by simpa [glTwoTemperedFactor] using hp0.1
  have hnorm1 : ‖glTwoTemperedFactor.satake 1‖ = 1 := by simpa [glTwoTemperedFactor] using hp1.1
  have htemp_all : ∀ j : Fin 2, ‖glTwoTemperedFactor.satake j‖ = 1 :=
    Fin.forall_fin_two.mpr ⟨hnorm0, hnorm1⟩
  have hpos_all : ∀ j : Fin 2, 0 < ‖glTwoTemperedFactor.satake j‖ := fun j ↦ by
    rw [htemp_all j]
    exact one_pos
  have hinv_pair :
      ∀ j : Fin 2, glTwoTemperedFactor.satake j * glTwoTemperedFactor.contragredient j = 1 :=
    Fin.forall_fin_two.mpr
      ⟨by simpa [glTwoTemperedFactor] using hp0.2, by simpa [glTwoTemperedFactor] using hp1.2⟩
  have hunit : IsUnitarySatakeFactor glTwoTemperedFactor :=
    ⟨by decide, by decide, hpos_all, by rw [Fin.prod_univ_two, hnorm0, hnorm1, mul_one], hinv_pair⟩
  have htemp : IsTemperedSatake glTwoTemperedFactor := ⟨hunit, htemp_all⟩
  have hself : IsSelfContragredient glTwoTemperedFactor := by
    refine ⟨hunit, Equiv.refl (Fin 2), Fin.forall_fin_two.mpr ⟨?_, ?_⟩⟩
    · simp [glTwoTemperedFactor]
      ring
    · simp [glTwoTemperedFactor]
      ring
  have hhecke : heckeEigenvalue glTwoTemperedFactor = (7 + 7 * Complex.I) / 5 := by
    unfold heckeEigenvalue
    rw [Fin.sum_univ_two]
    simp [glTwoTemperedFactor]
    ring
  have hdual : dualHeckeEigenvalue glTwoTemperedFactor = (7 - 7 * Complex.I) / 5 := by
    unfold dualHeckeEigenvalue
    rw [Fin.sum_univ_two]
    simp [glTwoTemperedFactor]
    ring
  exact ⟨htemp, hself, htemp.isSarnakBounded.1, rfl, hhecke, hdual⟩

/-- Ground verification of `glTwoComplementaryFactor`: strictly non-tempered complementary
unitary factor at $q = 16$ with logarithmic exponent $\frac{1}{4} < \frac{3}{10}$. -/
theorem isSarnakBounded_glTwoComplementaryFactor :
    IsSelfContragredient glTwoComplementaryFactor ∧
      IsSarnakBounded glTwoComplementaryFactor ∧
      ¬ IsTemperedSatake glTwoComplementaryFactor ∧
      satakeLogExponent glTwoComplementaryFactor 0 = 1 / 4 ∧
      heckeEigenvalue glTwoComplementaryFactor = (5 / 2 : ℂ) * Complex.I := by
  have hself : IsSelfContragredient glTwoComplementaryFactor :=
    isSelfContragredient_two_half_pair (q := 16) (by decide)
  have hnorm0 : ‖glTwoComplementaryFactor.satake 0‖ = 2 := by simp [glTwoComplementaryFactor]
  have hnorm1 : ‖glTwoComplementaryFactor.satake 1‖ = 1 / 2 := by simp [glTwoComplementaryFactor]
  have hlog16 : Real.log (16 : ℝ) = 4 * Real.log 2 := by
    have h16 : (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) := by norm_num
    rw [h16, Real.log_pow]
    norm_num
  have hlog2_ne : Real.log (2 : ℝ) ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
  have hexp0 : satakeLogExponent glTwoComplementaryFactor 0 = 1 / 4 := by
    unfold satakeLogExponent
    rw [hnorm0]
    change Real.log 2 / Real.log (16 : ℝ) = 1 / 4
    rw [hlog16]
    field_simp [hlog2_ne]
  have hexp1 : satakeLogExponent glTwoComplementaryFactor 1 = -(1 / 4) := by
    unfold satakeLogExponent
    rw [hnorm1]
    change Real.log (1 / 2 : ℝ) / Real.log (16 : ℝ) = -(1 / 4)
    rw [one_div, Real.log_inv, hlog16]
    field_simp [hlog2_ne]
  have hsarnak : IsSarnakBounded glTwoComplementaryFactor := by
    refine ⟨hself.1, ?_⟩
    rw [sarnakExponent_two]
    refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
    · rw [hexp0]
      norm_num
    · rw [hexp1]
      norm_num
  have hnot_temp : ¬ IsTemperedSatake glTwoComplementaryFactor := fun htemp ↦ by
    have h1 := htemp.2 0
    rw [hnorm0] at h1
    norm_num at h1
  have hhecke : heckeEigenvalue glTwoComplementaryFactor = (5 / 2 : ℂ) * Complex.I := by
    unfold heckeEigenvalue
    rw [Fin.sum_univ_two]
    simp [glTwoComplementaryFactor]
    ring
  exact ⟨hself, hsarnak, hnot_temp, hexp0, hhecke⟩

/-- Ground verification of `glThreeTemperedFactor` on $\mathrm{GL}_3$ at $q = 5$. -/
theorem isTemperedSatake_glThreeTemperedFactor :
    IsTemperedSatake glThreeTemperedFactor ∧
      IsSelfContragredient glThreeTemperedFactor ∧
      IsSarnakBounded glThreeTemperedFactor ∧
      glThreeTemperedFactor.residueNorm = 5 := by
  have hp0 := pythagorean_norm_and_conj (a := 3) (b := 4) (c := 5) (by norm_num) (by norm_num)
  have hp1 := pythagorean_norm_and_conj (a := 5) (b := 12) (c := 13) (by norm_num) (by norm_num)
  have hp2 := pythagorean_norm_and_conj (a := 12) (b := 5) (c := 13) (by norm_num) (by norm_num)
  have hnorm0 : ‖glThreeTemperedFactor.satake 0‖ = 1 := by simpa [glThreeTemperedFactor] using hp0.1
  have hnorm1 : ‖glThreeTemperedFactor.satake 1‖ = 1 := by simpa [glThreeTemperedFactor] using hp1.1
  have hnorm2 : ‖glThreeTemperedFactor.satake 2‖ = 1 := by simpa [glThreeTemperedFactor] using hp2.1
  have htemp_all : ∀ j : Fin 3, ‖glThreeTemperedFactor.satake j‖ = 1 :=
    forall_fin_three hnorm0 hnorm1 hnorm2
  have hpos_all : ∀ j : Fin 3, 0 < ‖glThreeTemperedFactor.satake j‖ := fun j ↦ by
    rw [htemp_all j]
    exact one_pos
  have hinv_all :
      ∀ j : Fin 3, glThreeTemperedFactor.satake j * glThreeTemperedFactor.contragredient j = 1 :=
    forall_fin_three (by simpa [glThreeTemperedFactor] using hp0.2)
      (by simpa [glThreeTemperedFactor] using hp1.2) (by simpa [glThreeTemperedFactor] using hp2.2)
  have hunit : IsUnitarySatakeFactor glThreeTemperedFactor :=
    ⟨by decide, by decide, hpos_all,
      by rw [Fin.prod_univ_three, hnorm0, hnorm1, hnorm2, mul_one, mul_one], hinv_all⟩
  have htemp : IsTemperedSatake glThreeTemperedFactor := ⟨hunit, htemp_all⟩
  have hself : IsSelfContragredient glThreeTemperedFactor := by
    refine ⟨hunit, Equiv.refl (Fin 3), forall_fin_three ?_ ?_ ?_⟩
    · simp [glThreeTemperedFactor]
      ring
    · simp [glThreeTemperedFactor]
      ring
    · simp [glThreeTemperedFactor]
      ring
  exact ⟨htemp, hself, htemp.isSarnakBounded.1, rfl⟩

/-- Direct temperedness realization for `glTwoTemperedFactor`. -/
theorem isTemperedSatake_glTwo : IsTemperedSatake glTwoTemperedFactor :=
  isTemperedSatake_glTwoTemperedFactor.1

/-- Direct unitary Satake admissibility realization for `glTwoTemperedFactor`. -/
theorem isUnitarySatakeFactor_glTwo : IsUnitarySatakeFactor glTwoTemperedFactor :=
  isTemperedSatake_glTwo.1

/-! ### Uniform Archimedean Langlands Bounds and Non-Polar Gamma Guards -/

/-- Pure local parameter record at an archimedean place $v \mid \infty$ of
$\mathrm{GL}_n(\mathbb{A}_F)$. -/
structure ArchimedeanParameter (n : ℕ) where
  /-- Local archimedean degree $d_v = [F_v : \mathbb{R}]$ ($1$ for real, $2$ for complex). -/
  placeDegree : ℕ
  /-- Archimedean Langlands parameters $(\mu_1, \dots, \mu_n) \in \mathbb{C}^n$. -/
  langlands : Fin n → ℂ
  /-- Contragredient Langlands parameters $(\widetilde{\mu}_1, \dots, \widetilde{\mu}_n)$. -/
  dualLanglands : Fin n → ℂ

@[scoped ext] theorem ArchimedeanParameter.ext {n : ℕ} {A₁ A₂ : ArchimedeanParameter n}
    (hdeg : A₁.placeDegree = A₂.placeDegree) (hlang : A₁.langlands = A₂.langlands)
    (hdual : A₁.dualLanglands = A₂.dualLanglands) : A₁ = A₂ := by
  cases A₁
  cases A₂
  simp only [ArchimedeanParameter.mk.injEq]
  exact ⟨hdeg, hlang, hdual⟩

/-- The unramified archimedean local $L$-factor $\prod_{j=1}^n \Gamma_{F_v}(s + \mu_j)$. -/
noncomputable def archimedeanLocalFactor {n : ℕ} (A : ArchimedeanParameter n) (s : ℂ) : ℂ :=
  ∏ j : Fin n,
    if A.placeDegree = 1 then Complex.Gammaℝ (s + A.langlands j)
    else Complex.Gammaℂ (s + A.langlands j)

/-- Unitary admissibility of an archimedean Langlands parameter on $\mathrm{GL}_n$. -/
def IsUnitaryArchimedean {n : ℕ} (A : ArchimedeanParameter n) : Prop :=
  2 ≤ n ∧ (A.placeDegree = 1 ∨ A.placeDegree = 2) ∧ (∑ j : Fin n, (A.langlands j).re = 0) ∧
    (∀ j : Fin n, A.langlands j + A.dualLanglands j = 0) ∧
    (∃ σ : Equiv.Perm (Fin n), ∀ j : Fin n, A.dualLanglands j = star (A.langlands (σ j)))

/-- Archimedean Selberg/Ramanujan temperedness $\mathrm{Re}(\mu_j) = 0$ for all $j$. -/
def IsTemperedArchimedean {n : ℕ} (A : ArchimedeanParameter n) : Prop :=
  IsUnitaryArchimedean A ∧ ∀ j : Fin n, (A.langlands j).re = 0

/-- Uniform archimedean bound $|\mathrm{Re}(\mu_j)| \le \frac{1}{2} - \frac{1}{n^2 + 1}$. -/
def IsSarnakArchimedean {n : ℕ} (A : ArchimedeanParameter n) : Prop :=
  IsUnitaryArchimedean A ∧ ∀ j : Fin n, |(A.langlands j).re| ≤ sarnakExponent n

/-- Concrete non-tempered complementary Maass parameter on $\mathrm{GL}_2(\mathbb{R})$ with
$\mu = (\frac{1}{4} + i, -\frac{1}{4} + i)$. -/
noncomputable def glTwoRealMaassParameter : ArchimedeanParameter 2 where
  placeDegree := 1
  langlands := ![(1 / 4 : ℂ) + Complex.I, -(1 / 4 : ℂ) + Complex.I]
  dualLanglands := ![-(1 / 4 : ℂ) - Complex.I, (1 / 4 : ℂ) - Complex.I]

/-- Concrete tempered parameter on $\mathrm{GL}_3(\mathbb{C})$ with coordinates $(i, 2i, -3i)$. -/
noncomputable def glThreeComplexTemperedParameter : ArchimedeanParameter 3 where
  placeDegree := 2
  langlands := ![Complex.I, 2 * Complex.I, -3 * Complex.I]
  dualLanglands := ![-Complex.I, -2 * Complex.I, 3 * Complex.I]

/-- Default `ArchimedeanParameter 2` instance backed by `glTwoRealMaassParameter`. -/
noncomputable scoped instance instInhabitedArchimedeanParameter :
    Inhabited (ArchimedeanParameter 2) := ⟨glTwoRealMaassParameter⟩

/-- Contragredient negation and permutation symmetry of real parts for `IsUnitaryArchimedean`. -/
theorem IsUnitaryArchimedean.dual_and_re_symmetry {n : ℕ} {A : ArchimedeanParameter n}
    (hA : IsUnitaryArchimedean A) :
    0 < A.placeDegree ∧
      (∀ j : Fin n, A.dualLanglands j = -A.langlands j) ∧
      (∃ σ : Equiv.Perm (Fin n), ∀ j : Fin n, (A.langlands (σ j)).re = -(A.langlands j).re) := by
  rcases hA with ⟨_, hdeg, _, hneg_sum, ⟨σ, hσ⟩⟩
  have hdeg_pos : 0 < A.placeDegree := by
    rcases hdeg with h1 | h2
    · omega
    · omega
  have hdual : ∀ j : Fin n, A.dualLanglands j = -A.langlands j := fun j ↦
    eq_neg_of_add_eq_zero_right (hneg_sum j)
  refine ⟨hdeg_pos, hdual, σ, fun j ↦ ?_⟩
  have hre : (A.dualLanglands j).re = (A.langlands (σ j)).re := by
    rw [hσ j, Complex.star_def, Complex.conj_re]
  rw [← hre, hdual j, Complex.neg_re]

/-- Unconditional archimedean Luo-Rudnick-Sarnak derivation from the rank-$n$ saddle
twist-conductor asymptotic inequality. -/
theorem isSarnakArchimedean_of_saddle_balance {n : ℕ} {A : ArchimedeanParameter n}
    (hA : IsUnitaryArchimedean A) {B : RankinTwistBalance}
    (hB : IsSaddleTwistBalance B) (hrank : B.rank = n)
    (hasymp :
      ∀ j : Fin n, ∀ M : ℝ, ∃ Q : ℝ,
        max 2 M ≤ Q ∧ B.signalAt (A.langlands j).re Q ≤ B.envelopeAt Q) :
    IsSarnakArchimedean A := by
  rcases hA.dual_and_re_symmetry.2.2 with ⟨σ, hσ⟩
  refine ⟨hA, fun j ↦ ?_⟩
  have hneg : ∀ M : ℝ, ∃ Q : ℝ,
      max 2 M ≤ Q ∧ B.signalAt (-(A.langlands j).re) Q ≤ B.envelopeAt Q := fun M ↦ by
    rw [← hσ j]
    exact hasymp (σ j) M
  have hbound :=
    (abs_le_sarnakExponent_of_saddle_balance hB (A.langlands j).re (hasymp j) hneg).1
  rwa [hrank] at hbound

/-- Every tempered archimedean parameter satisfies `IsSarnakArchimedean`. -/
theorem IsTemperedArchimedean.isSarnakArchimedean {n : ℕ} {A : ArchimedeanParameter n}
    (hA : IsTemperedArchimedean A) : IsSarnakArchimedean A := by
  refine ⟨hA.1, fun j ↦ ?_⟩
  rw [hA.2 j, abs_zero]
  exact le_of_lt (sarnakExponent_pos hA.1.1)

/-- Uniform archimedean real-part bound, explicit non-polar Gamma shift guards
$\mathrm{Re}(s + \mu_j + m) > 0$ and $s + \mu_j + m \ne 0$, Gamma holomorphy, and nonvanishing of
`archimedeanLocalFactor` for $\mathrm{Re}(s) > \frac{1}{2} - \frac{1}{n^2 + 1}$. -/
theorem IsSarnakArchimedean.nonpolar_gamma_shift {n : ℕ}
    {A : ArchimedeanParameter n} (hA : IsSarnakArchimedean A) {s : ℂ}
    (hs : 1 / 2 - 1 / ((n : ℝ) ^ 2 + 1) < s.re) :
    (∀ j : Fin n, |(A.langlands j).re| ≤ 1 / 2 - 1 / ((n : ℝ) ^ 2 + 1)) ∧
      (∀ j : Fin n, |(A.dualLanglands j).re| ≤ 1 / 2 - 1 / ((n : ℝ) ^ 2 + 1)) ∧
      (∀ j : Fin n, ∀ m : ℕ,
        0 < (s + A.langlands j + (m : ℂ)).re ∧ s + A.langlands j + (m : ℂ) ≠ 0) ∧
      (∀ j : Fin n,
        DifferentiableAt ℂ Complex.Gamma (s + A.langlands j) ∧
          Complex.Gamma (s + A.langlands j) ≠ 0) ∧
      archimedeanLocalFactor A s ≠ 0 := by
  have hdual_le : ∀ j : Fin n, |(A.dualLanglands j).re| ≤ 1 / 2 - 1 / ((n : ℝ) ^ 2 + 1) :=
    fun j ↦ by
      rw [hA.1.dual_and_re_symmetry.2.1 j, Complex.neg_re, abs_neg]
      exact hA.2 j
  have hre_pos : ∀ j : Fin n, 0 < (s + A.langlands j).re := fun j ↦ by
    have hlow := (abs_le.mp (hA.2 j)).1
    unfold sarnakExponent at hlow
    simp only [Complex.add_re]
    linarith
  have hshift : ∀ j : Fin n, ∀ m : ℕ,
      0 < (s + A.langlands j + (m : ℂ)).re ∧ s + A.langlands j + (m : ℂ) ≠ 0 := by
    intro j m
    have hm_nonneg : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    have hj_pos : 0 < s.re + (A.langlands j).re := by simpa [Complex.add_re] using hre_pos j
    have hpos_m : 0 < (s + A.langlands j + (m : ℂ)).re := by
      simp only [Complex.add_re, Complex.natCast_re]
      linarith
    refine ⟨hpos_m, fun hzero ↦ ?_⟩
    rw [hzero, Complex.zero_re] at hpos_m
    exact lt_irrefl 0 hpos_m
  have hgamma : ∀ j : Fin n,
      DifferentiableAt ℂ Complex.Gamma (s + A.langlands j) ∧
        Complex.Gamma (s + A.langlands j) ≠ 0 := fun j ↦ by
    refine ⟨Complex.differentiableAt_Gamma _ fun m hneg ↦ ?_,
      Complex.Gamma_ne_zero_of_re_pos (hre_pos j)⟩
    have hzero : s + A.langlands j + (m : ℂ) = 0 := by
      rw [hneg]
      ring
    exact (hshift j m).2 hzero
  have hfactor : archimedeanLocalFactor A s ≠ 0 := by
    unfold archimedeanLocalFactor
    refine Finset.prod_ne_zero_iff.mpr fun j _ ↦ ?_
    split_ifs with hdeg
    · exact Complex.Gammaℝ_ne_zero_of_re_pos (hre_pos j)
    · rw [Complex.Gammaℂ_def]
      refine mul_ne_zero (mul_ne_zero two_ne_zero ?_) (hgamma j).2
      have htwo_pi_pos : 0 < 2 * Real.pi := by positivity
      have hcpow_norm := Complex.norm_cpow_eq_rpow_re_of_pos htwo_pi_pos (-(s + A.langlands j))
      intro hcpow_zero
      rw [← Complex.ofReal_ofNat, ← Complex.ofReal_mul] at hcpow_zero
      have hnorm_zero : (2 * Real.pi) ^ (-(s + A.langlands j)).re = 0 := by
        rw [← hcpow_norm, hcpow_zero, norm_zero]
      exact ne_of_gt (Real.rpow_pos_of_pos htwo_pi_pos _) hnorm_zero
  exact ⟨hA.2, hdual_le, hshift, hgamma, hfactor⟩

/-- Rankin-Selberg archimedean pair non-polarity on $\mathrm{Re}(s) > 1 - \frac{2}{n^2 + 1}$:
every pair shift $s + \mu_i + \mu'_j + m$ has strictly positive real part and is nonzero, so
$\Gamma(s + \mu_i + \mu'_j) \ne 0$. -/
theorem IsSarnakArchimedean.rankin_pair_shift_nonpolar {n : ℕ}
    {A A' : ArchimedeanParameter n} (hA : IsSarnakArchimedean A)
    (hA' : IsSarnakArchimedean A') {s : ℂ} (hs : 1 - 2 / ((n : ℝ) ^ 2 + 1) < s.re)
    (i j : Fin n) (m : ℕ) :
    0 < (s + A.langlands i + A'.langlands j + (m : ℂ)).re ∧
      s + A.langlands i + A'.langlands j + (m : ℂ) ≠ 0 ∧
      Complex.Gamma (s + A.langlands i + A'.langlands j) ≠ 0 := by
  have hi := (abs_le.mp (hA.2 i)).1
  have hj := (abs_le.mp (hA'.2 j)).1
  have htwo : 2 / ((n : ℝ) ^ 2 + 1) = 2 * (1 / ((n : ℝ) ^ 2 + 1)) := by ring
  have hpair_re : 0 < (s + A.langlands i + A'.langlands j).re := by
    simp only [Complex.add_re]
    unfold sarnakExponent at hi hj
    linarith
  have hm_nonneg : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  have hpair_sum : 0 < s.re + (A.langlands i).re + (A'.langlands j).re := by
    simpa [Complex.add_re] using hpair_re
  have hshift_re : 0 < (s + A.langlands i + A'.langlands j + (m : ℂ)).re := by
    simp only [Complex.add_re, Complex.natCast_re]
    linarith
  refine ⟨hshift_re, fun hzero ↦ ?_, Complex.Gamma_ne_zero_of_re_pos hpair_re⟩
  rw [hzero, Complex.zero_re] at hshift_re
  exact lt_irrefl 0 hshift_re

private lemma isUnitaryArchimedean_real_complementary (r : ℝ) :
    IsUnitaryArchimedean
      ⟨1, ![(r : ℂ) + Complex.I, -(r : ℂ) + Complex.I],
        ![-(r : ℂ) - Complex.I, (r : ℂ) - Complex.I]⟩ := by
  refine ⟨by decide, Or.inl rfl, ?_, Fin.forall_fin_two.mpr ⟨by simp, by simp⟩,
    Equiv.swap 0 1, Fin.forall_fin_two.mpr ⟨?_, ?_⟩⟩
  · rw [Fin.sum_univ_two]
    simp
  · simp
    ring
  · simp
    ring

/-- Ground verification of `glTwoRealMaassParameter`, `glThreeComplexTemperedParameter`, and
`instInhabitedArchimedeanParameter`. -/
theorem isSarnakArchimedean_ground_parameters :
    IsSarnakArchimedean glTwoRealMaassParameter ∧
      ¬ IsTemperedArchimedean glTwoRealMaassParameter ∧
      (default : ArchimedeanParameter 2) = glTwoRealMaassParameter ∧
      archimedeanLocalFactor glTwoRealMaassParameter 1 ≠ 0 ∧
      IsTemperedArchimedean glThreeComplexTemperedParameter ∧
      IsSarnakArchimedean glThreeComplexTemperedParameter ∧
      archimedeanLocalFactor glThreeComplexTemperedParameter 1 ≠ 0 := by
  have hunit2 : IsUnitaryArchimedean glTwoRealMaassParameter := by
    simpa [glTwoRealMaassParameter] using isUnitaryArchimedean_real_complementary (1 / 4)
  have hsarnak2 : IsSarnakArchimedean glTwoRealMaassParameter := by
    refine ⟨hunit2, ?_⟩
    rw [sarnakExponent_two]
    refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
    · simp [glTwoRealMaassParameter]
      norm_num
    · simp [glTwoRealMaassParameter]
      norm_num
  have hnot_temp2 : ¬ IsTemperedArchimedean glTwoRealMaassParameter := fun htemp ↦ by
    have h0 := htemp.2 0
    simp [glTwoRealMaassParameter] at h0
  have hfac2 : archimedeanLocalFactor glTwoRealMaassParameter 1 ≠ 0 :=
    (hsarnak2.nonpolar_gamma_shift (s := 1) (by norm_num)).2.2.2.2
  have hunit3 : IsUnitaryArchimedean glThreeComplexTemperedParameter := by
    refine ⟨by decide, Or.inr rfl, ?_,
      forall_fin_three (by simp [glThreeComplexTemperedParameter])
        (by simp [glThreeComplexTemperedParameter]) (by simp [glThreeComplexTemperedParameter]),
      Equiv.refl (Fin 3),
      forall_fin_three (by simp [glThreeComplexTemperedParameter])
        (by simp [glThreeComplexTemperedParameter]) (by simp [glThreeComplexTemperedParameter])⟩
    rw [Fin.sum_univ_three]
    simp [glThreeComplexTemperedParameter]
  have htemp3 : IsTemperedArchimedean glThreeComplexTemperedParameter :=
    ⟨hunit3, forall_fin_three (by simp [glThreeComplexTemperedParameter])
      (by simp [glThreeComplexTemperedParameter]) (by simp [glThreeComplexTemperedParameter])⟩
  have hsarnak3 : IsSarnakArchimedean glThreeComplexTemperedParameter :=
    htemp3.isSarnakArchimedean
  have hfac3 : archimedeanLocalFactor glThreeComplexTemperedParameter 1 ≠ 0 :=
    (hsarnak3.nonpolar_gamma_shift (s := 1) (by norm_num)).2.2.2.2
  exact ⟨hsarnak2, hnot_temp2, rfl, hfac2, htemp3, hsarnak3, hfac3⟩

/-- Direct archimedean temperedness realization for `glThreeComplexTemperedParameter`. -/
theorem isTemperedArchimedean_glThree : IsTemperedArchimedean glThreeComplexTemperedParameter :=
  isSarnakArchimedean_ground_parameters.2.2.2.2.1

/-! ### Shifted Local Euler-Factor Nonvanishing and Absolute Convergence -/

/-- The $j$-th inverse unramified local Euler root $\alpha_j q^{-s}$. -/
noncomputable def eulerRoot {n : ℕ} (P : SatakeLocalFactor n) (j : Fin n) (s : ℂ) : ℂ :=
  P.satake j * (P.residueNorm : ℂ) ^ (-s)

/-- The inverse local Euler polynomial $\prod_{j=1}^n (1 - \alpha_j q^{-s})$. -/
noncomputable def localEulerPolynomial {n : ℕ} (P : SatakeLocalFactor n) (s : ℂ) : ℂ :=
  ∏ j : Fin n, (1 - eulerRoot P j s)

/-- The local Euler factor $L_v(s, \pi_v) = (\prod_{j=1}^n (1 - \alpha_j q^{-s}))^{-1}$. -/
noncomputable def localEulerFactor {n : ℕ} (P : SatakeLocalFactor n) (s : ℂ) : ℂ :=
  (localEulerPolynomial P s)⁻¹

/-- The $(i, j)$-th Rankin-Selberg inverse local Euler root $\alpha_i \beta_j q^{-s}$. -/
noncomputable def rankinPairRoot {n m : ℕ} (P : SatakeLocalFactor n) (Q : SatakeLocalFactor m)
    (i : Fin n) (j : Fin m) (s : ℂ) : ℂ :=
  P.satake i * Q.satake j * (P.residueNorm : ℂ) ^ (-s)

/-- The inverse local Rankin-Selberg polynomial $\prod_{i, j} (1 - \alpha_i \beta_j q^{-s})$. -/
noncomputable def rankinLocalPolynomial {n m : ℕ} (P : SatakeLocalFactor n)
    (Q : SatakeLocalFactor m) (s : ℂ) : ℂ :=
  ∏ i : Fin n, ∏ j : Fin m, (1 - rankinPairRoot P Q i j s)

/-- The local Rankin-Selberg Euler factor $(\prod_{i, j} (1 - \alpha_i \beta_j q^{-s}))^{-1}$. -/
noncomputable def rankinLocalFactor {n m : ℕ} (P : SatakeLocalFactor n)
    (Q : SatakeLocalFactor m) (s : ℂ) : ℂ :=
  (rankinLocalPolynomial P Q s)⁻¹

@[scoped simp] theorem eulerRoot_zero {n : ℕ} (P : SatakeLocalFactor n) (j : Fin n) :
    eulerRoot P j 0 = P.satake j := by
  unfold eulerRoot
  simp

private lemma geom_euler_factor_of_norm_lt_one {z : ℂ} (hz : ‖z‖ < 1) :
    1 - z ≠ 0 ∧
      Summable (fun k : ℕ ↦ ‖z ^ k‖) ∧
      Summable (fun k : ℕ ↦ z ^ k) ∧
      (1 - z)⁻¹ = ∑' k : ℕ, z ^ k := by
  have hne : 1 - z ≠ 0 := fun hzero ↦ by
    have hz1 : z = 1 := (sub_eq_zero.mp hzero).symm
    rw [hz1, norm_one] at hz
    exact lt_irrefl 1 hz
  have hnorm_lt : ‖‖z‖‖ < 1 := by simpa [Real.norm_of_nonneg (norm_nonneg z)] using hz
  have hsum_norm : Summable (fun k : ℕ ↦ ‖z ^ k‖) := by
    simpa [norm_pow] using summable_geometric_of_norm_lt_one hnorm_lt
  exact ⟨hne, hsum_norm, summable_geometric_of_norm_lt_one hz,
    (tsum_geometric_of_norm_lt_one hz).symm⟩

private lemma not_summable_pow_of_one_le_norm {z : ℂ} (hz : 1 ≤ ‖z‖) :
    ¬ Summable (fun k : ℕ ↦ z ^ k) := fun hsum ↦ by
  have hlt := tendsto_pow_atTop_nhds_zero_iff_norm_lt_one.mp hsum.tendsto_atTop_zero
  linarith

/-- Single unramified local Euler-factor contraction, nonvanishing, absolute geometric-series
convergence, and Euler-product identity for $\mathrm{Re}(s) > \theta_{\mathrm{LRS}}(n)$. -/
theorem IsSarnakBounded.single_eulerFactor_convergence {n : ℕ} {P : SatakeLocalFactor n}
    (hP : IsSarnakBounded P) {s : ℂ} (hs : sarnakExponent n < s.re) :
    (∀ j : Fin n, ‖P.satake j * (P.residueNorm : ℂ) ^ (-s)‖ < 1) ∧
      (∀ j : Fin n, 1 - P.satake j * (P.residueNorm : ℂ) ^ (-s) ≠ 0) ∧
      (∀ j : Fin n,
        Summable (fun k : ℕ ↦ ‖(P.satake j * (P.residueNorm : ℂ) ^ (-s)) ^ k‖) ∧
          Summable (fun k : ℕ ↦ (P.satake j * (P.residueNorm : ℂ) ^ (-s)) ^ k)) ∧
      localEulerPolynomial P s ≠ 0 ∧
      localEulerFactor P s ≠ 0 ∧
      localEulerFactor P s =
        ∏ j : Fin n, ∑' k : ℕ, (P.satake j * (P.residueNorm : ℂ) ^ (-s)) ^ k := by
  have hq_pos := (hP.1.local_identities).1
  have hq_gt_one := (hP.1.local_identities).2.1
  have hq_real_pos : (0 : ℝ) < (P.residueNorm : ℝ) := by exact_mod_cast hq_pos
  have hlt_one : ∀ j : Fin n, ‖P.satake j * (P.residueNorm : ℂ) ^ (-s)‖ < 1 := fun j ↦ by
    have hcpow : ‖(P.residueNorm : ℂ) ^ (-s)‖ = (P.residueNorm : ℝ) ^ (-s.re) := by
      simpa [Complex.neg_re] using Complex.norm_natCast_cpow_of_pos hq_pos (-s)
    have hprod_le : ‖P.satake j * (P.residueNorm : ℂ) ^ (-s)‖ ≤
        (P.residueNorm : ℝ) ^ (sarnakExponent n - s.re) := by
      rw [norm_mul, hcpow, sub_eq_add_neg, Real.rpow_add hq_real_pos]
      exact mul_le_mul_of_nonneg_right (hP.norm_satake_sandwich j).2.1.2
        (le_of_lt (Real.rpow_pos_of_pos hq_real_pos _))
    have hexp_neg : sarnakExponent n - s.re < 0 := by linarith
    exact lt_of_le_of_lt hprod_le
      (by simpa using Real.rpow_lt_rpow_of_exponent_lt hq_gt_one hexp_neg)
  have hne : ∀ j : Fin n, 1 - P.satake j * (P.residueNorm : ℂ) ^ (-s) ≠ 0 := fun j ↦
    (geom_euler_factor_of_norm_lt_one (hlt_one j)).1
  have hsum : ∀ j : Fin n,
      Summable (fun k : ℕ ↦ ‖(P.satake j * (P.residueNorm : ℂ) ^ (-s)) ^ k‖) ∧
        Summable (fun k : ℕ ↦ (P.satake j * (P.residueNorm : ℂ) ^ (-s)) ^ k) := fun j ↦
    ⟨(geom_euler_factor_of_norm_lt_one (hlt_one j)).2.1,
      (geom_euler_factor_of_norm_lt_one (hlt_one j)).2.2.1⟩
  have hpoly_ne : localEulerPolynomial P s ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ ↦ hne j
  have hfac_eq : localEulerFactor P s =
      ∏ j : Fin n, ∑' k : ℕ, (P.satake j * (P.residueNorm : ℂ) ^ (-s)) ^ k := by
    unfold localEulerFactor localEulerPolynomial eulerRoot
    rw [← Finset.prod_inv_distrib]
    exact Finset.prod_congr rfl fun j _ ↦ (geom_euler_factor_of_norm_lt_one (hlt_one j)).2.2.2
  exact ⟨hlt_one, hne, hsum, hpoly_ne, inv_ne_zero hpoly_ne, hfac_eq⟩

/-- Single local Euler-factor absolute convergence specialized to the shifted Rankin-Selberg strip
$\mathrm{Re}(s) > 1 - \frac{2}{n^2 + 1}$. -/
theorem IsSarnakBounded.eulerFactor_on_rankin_strip {n : ℕ} {P : SatakeLocalFactor n}
    (hP : IsSarnakBounded P) {s : ℂ} (hs : 1 - 2 / ((n : ℝ) ^ 2 + 1) < s.re) :
    (∀ j : Fin n, ‖P.satake j * (P.residueNorm : ℂ) ^ (-s)‖ < 1) ∧
      localEulerFactor P s ≠ 0 ∧
      localEulerFactor P s =
        ∏ j : Fin n, ∑' k : ℕ, (P.satake j * (P.residueNorm : ℂ) ^ (-s)) ^ k := by
  have hlt := (rankinConvergenceAbscissa_properties hP.1.1).2.1
  unfold rankinConvergenceAbscissa at hlt
  have hconv := hP.single_eulerFactor_convergence (lt_trans hlt hs)
  exact ⟨hconv.1, hconv.2.2.2.2.1, hconv.2.2.2.2.2⟩

/-- Shifted local Rankin-Selberg Euler-factor contraction, nonvanishing, and absolute
geometric-series convergence across $\mathrm{Re}(s) > 1 - \frac{2}{n^2 + 1}$. -/
theorem IsSarnakBounded.rankin_eulerFactor_convergence {n : ℕ} {P Q : SatakeLocalFactor n}
    (hP : IsSarnakBounded P) (hQ : IsSarnakBounded Q) (hnorm : P.residueNorm = Q.residueNorm)
    {s : ℂ} (hs : 1 - 2 / ((n : ℝ) ^ 2 + 1) < s.re) :
    (∀ i j : Fin n, ‖P.satake i * Q.satake j * (P.residueNorm : ℂ) ^ (-s)‖ < 1) ∧
      (∀ i j : Fin n, 1 - P.satake i * Q.satake j * (P.residueNorm : ℂ) ^ (-s) ≠ 0) ∧
      (∀ i j : Fin n,
        Summable (fun k : ℕ ↦ ‖(P.satake i * Q.satake j * (P.residueNorm : ℂ) ^ (-s)) ^ k‖) ∧
          Summable (fun k : ℕ ↦ (P.satake i * Q.satake j * (P.residueNorm : ℂ) ^ (-s)) ^ k)) ∧
      rankinLocalPolynomial P Q s ≠ 0 ∧ rankinLocalFactor P Q s ≠ 0 ∧
      rankinLocalFactor P Q s =
        ∏ i : Fin n, ∏ j : Fin n,
          ∑' k : ℕ, (P.satake i * Q.satake j * (P.residueNorm : ℂ) ^ (-s)) ^ k := by
  have hq_pos := (hP.1.local_identities).1
  have hq_gt_one := (hP.1.local_identities).2.1
  have hq_real_pos : (0 : ℝ) < (P.residueNorm : ℝ) := by exact_mod_cast hq_pos
  have hlt_one : ∀ i j : Fin n, ‖P.satake i * Q.satake j * (P.residueNorm : ℂ) ^ (-s)‖ < 1 := by
    intro i j
    have hcpow : ‖(P.residueNorm : ℂ) ^ (-s)‖ = (P.residueNorm : ℝ) ^ (-s.re) := by
      simpa [Complex.neg_re] using Complex.norm_natCast_cpow_of_pos hq_pos (-s)
    have hi_le := (hP.norm_satake_sandwich i).2.1.2
    have hj_le : ‖Q.satake j‖ ≤ (P.residueNorm : ℝ) ^ sarnakExponent n := by
      have hj_raw := (hQ.norm_satake_sandwich j).2.1.2
      rwa [← hnorm] at hj_raw
    have hpair_le : ‖P.satake i * Q.satake j‖ ≤ (P.residueNorm : ℝ) ^ (2 * sarnakExponent n) := by
      rw [norm_mul, two_mul, Real.rpow_add hq_real_pos]
      exact mul_le_mul hi_le hj_le (norm_nonneg _)
        (le_of_lt (Real.rpow_pos_of_pos hq_real_pos _))
    have hprod_le : ‖P.satake i * Q.satake j * (P.residueNorm : ℂ) ^ (-s)‖ ≤
        (P.residueNorm : ℝ) ^ (rankinConvergenceAbscissa n - s.re) := by
      rw [norm_mul, hcpow, (rankinConvergenceAbscissa_properties hP.1.1).1,
        sub_eq_add_neg, Real.rpow_add hq_real_pos]
      exact mul_le_mul_of_nonneg_right hpair_le (le_of_lt (Real.rpow_pos_of_pos hq_real_pos _))
    have hexp_neg : rankinConvergenceAbscissa n - s.re < 0 := by
      unfold rankinConvergenceAbscissa
      linarith
    exact lt_of_le_of_lt hprod_le
      (by simpa using Real.rpow_lt_rpow_of_exponent_lt hq_gt_one hexp_neg)
  have hne : ∀ i j : Fin n, 1 - P.satake i * Q.satake j * (P.residueNorm : ℂ) ^ (-s) ≠ 0 :=
    fun i j ↦ (geom_euler_factor_of_norm_lt_one (hlt_one i j)).1
  have hsum : ∀ i j : Fin n,
      Summable (fun k : ℕ ↦ ‖(P.satake i * Q.satake j * (P.residueNorm : ℂ) ^ (-s)) ^ k‖) ∧
        Summable (fun k : ℕ ↦ (P.satake i * Q.satake j * (P.residueNorm : ℂ) ^ (-s)) ^ k) :=
    fun i j ↦ ⟨(geom_euler_factor_of_norm_lt_one (hlt_one i j)).2.1,
      (geom_euler_factor_of_norm_lt_one (hlt_one i j)).2.2.1⟩
  have hpoly_ne : rankinLocalPolynomial P Q s ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ ↦ Finset.prod_ne_zero_iff.mpr fun j _ ↦ hne i j
  have hfac_eq : rankinLocalFactor P Q s =
      ∏ i : Fin n, ∏ j : Fin n,
        ∑' k : ℕ, (P.satake i * Q.satake j * (P.residueNorm : ℂ) ^ (-s)) ^ k := by
    unfold rankinLocalFactor rankinLocalPolynomial rankinPairRoot
    rw [← Finset.prod_inv_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [← Finset.prod_inv_distrib]
    exact Finset.prod_congr rfl fun j _ ↦ (geom_euler_factor_of_norm_lt_one (hlt_one i j)).2.2.2
  exact ⟨hlt_one, hne, hsum, hpoly_ne, inv_ne_zero hpoly_ne, hfac_eq⟩

/-- Regularity at the critical Jacquet-Shalika boundary $s = 1$: every pair of Sarnak-bounded
factors at a common unramified place has nonvanishing, absolutely summable Rankin-Selberg Euler
factor at $s = 1$. -/
theorem IsSarnakBounded.rankinFactor_at_one_regular {n : ℕ} {P Q : SatakeLocalFactor n}
    (hP : IsSarnakBounded P) (hQ : IsSarnakBounded Q) (hnorm : P.residueNorm = Q.residueNorm) :
    rankinLocalFactor P Q 1 ≠ 0 ∧
      ∀ i j : Fin n, Summable (fun k : ℕ ↦ ‖(rankinPairRoot P Q i j 1) ^ k‖) := by
  have hs1 : 1 - 2 / ((n : ℝ) ^ 2 + 1) < (1 : ℂ).re := by
    simp only [Complex.one_re]
    exact (rankinConvergenceAbscissa_properties hP.1.1).2.2.2
  have hconv := hP.rankin_eulerFactor_convergence hQ hnorm hs1
  exact ⟨hconv.2.2.2.2.1, fun i j ↦ (hconv.2.2.1 i j).1⟩

/-! ### Non-Cuspidal Degenerate Eisenstein Barriers and Sharpness of Cuspidality -/

/-- Degenerate non-cuspidal $\mathrm{GL}_2$ Eisenstein local factor at $q = 9$ with parameters
$(3i, \frac{i}{3})$ of norms $(q^{1/2}, q^{-1/2}) = (3, \frac{1}{3})$. -/
noncomputable def glTwoEisensteinFactor : SatakeLocalFactor 2 where
  residueNorm := 9
  satake := ![3 * Complex.I, (1 / 3 : ℂ) * Complex.I]
  contragredient := ![-(1 / 3 : ℂ) * Complex.I, -3 * Complex.I]

/-- Degenerate non-cuspidal $\mathrm{GL}_3$ Eisenstein local factor at $q = 2$ with parameters
$(2i, i, \frac{i}{2})$ of norms $(q, 1, q^{-1}) = (2, 1, \frac{1}{2})$. -/
noncomputable def glThreeEisensteinFactor : SatakeLocalFactor 3 where
  residueNorm := 2
  satake := ![2 * Complex.I, Complex.I, (1 / 2 : ℂ) * Complex.I]
  contragredient := ![-(1 / 2 : ℂ) * Complex.I, -Complex.I, -2 * Complex.I]

/-- Degenerate non-cuspidal archimedean Eisenstein parameter on $\mathrm{GL}_2(\mathbb{C})$ with
$\mu = (\frac{1}{2} + i, -\frac{1}{2} + i)$. -/
noncomputable def glTwoEisensteinArchimedean : ArchimedeanParameter 2 where
  placeDegree := 2
  langlands := ![(1 / 2 : ℂ) + Complex.I, -(1 / 2 : ℂ) + Complex.I]
  dualLanglands := ![-(1 / 2 : ℂ) - Complex.I, (1 / 2 : ℂ) - Complex.I]

/-- Cuspidality barrier on $\mathrm{GL}_2$: `glTwoEisensteinFactor` satisfies unitary
self-contragredient symmetry yet has logarithmic exponent $\frac{1}{2} > \frac{3}{10}$, violating
`IsSarnakBounded` and causing its Rankin-Selberg geometric series to diverge at $s = 1$. -/
theorem eisenstein_barrier_glTwo :
    IsSelfContragredient glTwoEisensteinFactor ∧
      satakeLogExponent glTwoEisensteinFactor 0 = 1 / 2 ∧
      ¬ IsSarnakBounded glTwoEisensteinFactor ∧
      ¬ Summable (fun k : ℕ ↦
        (rankinPairRoot glTwoEisensteinFactor glTwoEisensteinFactor 0 0 1) ^ k) := by
  have hnorm0 : ‖glTwoEisensteinFactor.satake 0‖ = 3 := by simp [glTwoEisensteinFactor]
  have hnorm1 : ‖glTwoEisensteinFactor.satake 1‖ = 1 / 3 := by simp [glTwoEisensteinFactor]
  have hdet2 : ∏ j : Fin 2, ‖glTwoEisensteinFactor.satake j‖ = 1 := by
    rw [Fin.prod_univ_two, hnorm0, hnorm1]
    norm_num
  have hunit2 : IsUnitarySatakeFactor glTwoEisensteinFactor :=
    ⟨by decide, by decide, Fin.forall_fin_two.mpr ⟨by simp [glTwoEisensteinFactor],
      by simp [glTwoEisensteinFactor]⟩, hdet2,
      Fin.forall_fin_two.mpr ⟨by simp [glTwoEisensteinFactor, mul_assoc, mul_left_comm],
        by simp [glTwoEisensteinFactor, mul_assoc, mul_left_comm]⟩⟩
  have hself : IsSelfContragredient glTwoEisensteinFactor :=
    ⟨hunit2, Equiv.swap 0 1, Fin.forall_fin_two.mpr ⟨by simp [glTwoEisensteinFactor],
      by simp [glTwoEisensteinFactor]⟩⟩
  have hlog9 : Real.log (9 : ℝ) = 2 * Real.log 3 := by
    rw [show (9 : ℝ) = (3 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]
    norm_num
  have hlog3_ne : Real.log (3 : ℝ) ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
  have hexp0 : satakeLogExponent glTwoEisensteinFactor 0 = 1 / 2 := by
    unfold satakeLogExponent
    rw [hnorm0]
    change Real.log 3 / Real.log (9 : ℝ) = 1 / 2
    rw [hlog9]
    field_simp [hlog3_ne]
  have hnot_sarnak : ¬ IsSarnakBounded glTwoEisensteinFactor := fun hs ↦ by
    have h0 := hs.2 0
    rw [hexp0, sarnakExponent_two] at h0
    norm_num at h0
  have hnot_sum : ¬ Summable (fun k : ℕ ↦
      (rankinPairRoot glTwoEisensteinFactor glTwoEisensteinFactor 0 0 1) ^ k) := by
    apply not_summable_pow_of_one_le_norm
    unfold rankinPairRoot
    have hq : 0 < glTwoEisensteinFactor.residueNorm := by decide
    have hcpow : ‖(glTwoEisensteinFactor.residueNorm : ℂ) ^ (-(1 : ℂ))‖ = (1 / 9 : ℝ) := by
      rw [Complex.norm_natCast_cpow_of_pos hq]
      simp [glTwoEisensteinFactor]
      norm_num
    rw [norm_mul, norm_mul, hnorm0, hcpow]
    norm_num
  exact ⟨hself, hexp0, hnot_sarnak, hnot_sum⟩

/-- Cuspidality barrier on $\mathrm{GL}_3$ and at archimedean places: `glThreeEisensteinFactor`
violates `IsSarnakBounded` and single-factor summability at $s = 1$, while
`glTwoEisensteinArchimedean` violates `IsSarnakArchimedean` and exhibits a Gamma pole on
$\mathrm{Re}(s) = \frac{1}{2}$. -/
theorem eisenstein_barrier_glThree_and_archimedean :
    IsSelfContragredient glThreeEisensteinFactor ∧
      satakeLogExponent glThreeEisensteinFactor 0 = 1 ∧
      ¬ IsSarnakBounded glThreeEisensteinFactor ∧
      ¬ Summable (fun k : ℕ ↦ (eulerRoot glThreeEisensteinFactor 0 1) ^ k) ∧
      IsUnitaryArchimedean glTwoEisensteinArchimedean ∧
      ¬ IsSarnakArchimedean glTwoEisensteinArchimedean ∧
      ((1 / 2 : ℂ) - Complex.I) + glTwoEisensteinArchimedean.langlands 1 + ((0 : ℕ) : ℂ) = 0 := by
  have hnorm0 : ‖glThreeEisensteinFactor.satake 0‖ = 2 := by simp [glThreeEisensteinFactor]
  have hnorm1 : ‖glThreeEisensteinFactor.satake 1‖ = 1 := by simp [glThreeEisensteinFactor]
  have hnorm2 : ‖glThreeEisensteinFactor.satake 2‖ = 1 / 2 := by simp [glThreeEisensteinFactor]
  have hpos3 : ∀ j : Fin 3, 0 < ‖glThreeEisensteinFactor.satake j‖ := by
    refine forall_fin_three ?_ ?_ ?_
    · rw [hnorm0]
      norm_num
    · rw [hnorm1]
      norm_num
    · rw [hnorm2]
      norm_num
  have hdet3 : ∏ j : Fin 3, ‖glThreeEisensteinFactor.satake j‖ = 1 := by
    rw [Fin.prod_univ_three, hnorm0, hnorm1, hnorm2]
    norm_num
  have hunit3 : IsUnitarySatakeFactor glThreeEisensteinFactor :=
    ⟨by decide, by decide, hpos3, hdet3,
      forall_fin_three (by simp [glThreeEisensteinFactor, mul_assoc, mul_left_comm])
        (by simp [glThreeEisensteinFactor])
        (by simp [glThreeEisensteinFactor, mul_assoc, mul_left_comm])⟩
  have hsw1 : (Equiv.swap (0 : Fin 3) 2) 1 = 1 := by decide
  have hself3 : IsSelfContragredient glThreeEisensteinFactor :=
    ⟨hunit3, Equiv.swap 0 2, forall_fin_three (by simp [glThreeEisensteinFactor])
      (by simp [glThreeEisensteinFactor, hsw1]) (by simp [glThreeEisensteinFactor])⟩
  have hlog2_ne : Real.log (2 : ℝ) ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
  have hexp0 : satakeLogExponent glThreeEisensteinFactor 0 = 1 := by
    unfold satakeLogExponent
    rw [hnorm0]
    change Real.log 2 / Real.log 2 = 1
    exact div_self hlog2_ne
  have hnot_sarnak3 : ¬ IsSarnakBounded glThreeEisensteinFactor := fun hs ↦ by
    have h0 := hs.2 0
    rw [hexp0, sarnakExponent_three] at h0
    norm_num at h0
  have hnot_sum3 : ¬ Summable (fun k : ℕ ↦ (eulerRoot glThreeEisensteinFactor 0 1) ^ k) := by
    apply not_summable_pow_of_one_le_norm
    unfold eulerRoot
    have hq : 0 < glThreeEisensteinFactor.residueNorm := by decide
    have hcpow : ‖(glThreeEisensteinFactor.residueNorm : ℂ) ^ (-(1 : ℂ))‖ = (1 / 2 : ℝ) := by
      rw [Complex.norm_natCast_cpow_of_pos hq]
      simp [glThreeEisensteinFactor]
      norm_num
    rw [norm_mul, hnorm0, hcpow]
    norm_num
  have hunit_arch : IsUnitaryArchimedean glTwoEisensteinArchimedean := by
    refine ⟨by decide, Or.inr rfl, ?_, Fin.forall_fin_two.mpr ⟨by simp [glTwoEisensteinArchimedean],
      by simp [glTwoEisensteinArchimedean]⟩, Equiv.swap 0 1, Fin.forall_fin_two.mpr ⟨?_, ?_⟩⟩
    · rw [Fin.sum_univ_two]
      simp [glTwoEisensteinArchimedean]
    · simp [glTwoEisensteinArchimedean]
      ring
    · simp [glTwoEisensteinArchimedean]
      ring
  have hnot_arch : ¬ IsSarnakArchimedean glTwoEisensteinArchimedean := fun hs ↦ by
    have h0 := hs.2 0
    rw [sarnakExponent_two] at h0
    simp [glTwoEisensteinArchimedean] at h0
    norm_num at h0
  have hpole :
      ((1 / 2 : ℂ) - Complex.I) + glTwoEisensteinArchimedean.langlands 1 + ((0 : ℕ) : ℂ) = 0 := by
    simp [glTwoEisensteinArchimedean]
  exact ⟨hself3, hexp0, hnot_sarnak3, hnot_sum3, hunit_arch, hnot_arch, hpole⟩

end NumberTheory.Automorphic.SarnakExponentBound

end
