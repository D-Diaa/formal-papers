module

public import PaperLib.Analysis.BooleanFunction.NoiseOperator
public import PaperLib.InformationTheory.Coding.CoveringRate

/-!
# Noisy Boolean Hypercube Entropy, Mutual Information, and the Courtade–Kumar Conjecture

Base-2 binary Shannon entropy $H(p)$, Binary Symmetric Channel capacity
$C_{\mathrm{BSC}}(\alpha) = 1 - H(\alpha)$, the base-2 $t \log_2 t$ functional and hypercube
functional entropy $\mathrm{Ent}(f)$, the Binary Symmetric Channel noise operator
$T_\alpha = T_{1 - 2\alpha}^{\mathrm{OU}}$, noisy mutual information $I(b(X); Y)$ in both
$\{-1, 1\}$-valued and $\{0, 1\}$-indicator representations, coordinate-wise conditional entropy
$H(b(X) \mid Y_i)$ and mutual information $I(b(X); Y_i)$, the open Courtade–Kumar conjecture
predicates, unconditional base cases, and hypothesis-sharpness counterexamples.

## Main declarations

- `PaperLib.BooleanFunction.binaryEntropyBits`, `PaperLib.BooleanFunction.bscCapacity`: base-2
  binary Shannon entropy $H(p) = h_{\mathrm{nat}}(p) / \ln 2$ and Binary Symmetric Channel capacity
  $C_{\mathrm{BSC}}(\alpha) = 1 - H(\alpha)$, together with boundary evaluations at $0, 1, 1/2$,
  reflection symmetry $p \leftrightarrow 1 - p$, range bounds on $[0, 1]$ and $\mathbb{R}$,
  strict concavity, monotonicity on $[0, 1/2]$ and $[1/2, 1]$, and derivatives away from $\{0, 1\}$.
- `PaperLib.BooleanFunction.mulLog2`, `PaperLib.BooleanFunction.cubeFuncEntropy`: the base-2
  functional $\phi(t) = t \log_2 t$ and hypercube functional entropy
  $\mathrm{Ent}(f) = \mathbb{E}[\phi(f)] - \phi(\mathbb{E}[f])$, multiplicative derivation law
  $\phi(ab) = a\phi(b) + b\phi(a)$, convexity on $[0, \infty)$, global quadratic upper bound
  $\phi(t) \le ((t - 1) + (t - 1)^2) / \ln 2$, scale homogeneity
  $\mathrm{Ent}(c f) = c\,\mathrm{Ent}(f)$, Jensen nonnegativity $\mathrm{Ent}(f) \ge 0$, and
  variance upper bound $\mathrm{Ent}(f) \le \mathbb{E}[(f - 1)^2] / \ln 2$ for unit-mean functions.
- `PaperLib.BooleanFunction.bscNoiseOp`,
  `PaperLib.BooleanFunction.bscNoiseOp_eq_sum_hammingDist`,
  `PaperLib.BooleanFunction.noisyMutualInfo`,
  `PaperLib.BooleanFunction.noisyIndicatorMutualInfo`,
  `PaperLib.BooleanFunction.noisyIndicatorMutualInfo_eq_binaryEntropyBits_sub`,
  `PaperLib.BooleanFunction.noisyIndicatorMutualInfo_half_one_add_eq_noisyMutualInfo`,
  `PaperLib.BooleanFunction.noisyMutualInfo_eq_noisyIndicatorMutualInfo`: the $\mathrm{BSC}(\alpha)$
  noise operator $T_\alpha = T_{1 - 2\alpha}$, spectral multiplier and Hamming-distance transition
  kernel formulas, and equivalence between $\{-1, 1\}$-valued noisy mutual information and the
  $\{0, 1\}$-indicator functional-entropy sum
  $\mathrm{Ent}(T_\alpha f) + \mathrm{Ent}(T_\alpha(1 - f))$.
- `PaperLib.BooleanFunction.coordCondEntropyAux`, `PaperLib.BooleanFunction.coordMutualInfoAux`,
  `PaperLib.BooleanFunction.coordCondEntropy`, `PaperLib.BooleanFunction.coordMutualInfo`,
  `PaperLib.BooleanFunction.sumCoordMutualInfo`: single-coordinate conditional entropy
  $H(b(X) \mid Y_i)$, coordinate mutual information $I(b(X); Y_i)$, and total coordinate mutual
  information $\sum_{i \in \iota} I(b(X); Y_i)$.
- `PaperLib.BooleanFunction.CourtadeKumarConjectureAt`,
  `PaperLib.BooleanFunction.CourtadeKumarConjecture`,
  `PaperLib.BooleanFunction.courtadeKumarConjectureAt_iff_forall_fintype`,
  `PaperLib.BooleanFunction.courtadeKumarConjecture_iff_forall_fintype`,
  `PaperLib.BooleanFunction.noisyMutualInfo_dictatorship`,
  `PaperLib.BooleanFunction.noisyMutualInfo_neg_dictatorship`,
  `PaperLib.BooleanFunction.noisyMutualInfo_const_one`,
  `PaperLib.BooleanFunction.noisyMutualInfo_const_neg_one`,
  `PaperLib.BooleanFunction.courtadeKumarConjectureAt_half`,
  `PaperLib.BooleanFunction.courtadeKumarConjectureAt_zero`,
  `PaperLib.BooleanFunction.noisyMutualInfo_le_bscCapacity_of_card_le_one`,
  `PaperLib.BooleanFunction.exists_not_isBoolValued_noisyMutualInfo_gt_bscCapacity`,
  `PaperLib.BooleanFunction.exists_coordMutualInfoAux_sum_gt_bscCapacity`: canonical `Prop`
  predicates for the Courtade–Kumar conjecture, equivalence across all finite coordinate types,
  exact evaluations on dictatorships and constants, unconditional proofs at $\alpha \in \{0, 1/2\}$
  and $|\iota| \le 1$, and sharpness counterexamples when `IsBoolValued` or Parseval's constraint is
  dropped.

## References

- G. R. Kumar and T. A. Courtade, *Which Boolean Functions are Most Informative?*, IEEE
  Transactions on Information Theory 60(6) (2014), 3399–3407.
- A. Samorodnitsky, *On the Entropy of a Noisy Function*, IEEE Transactions on Information Theory
  62(10) (2016), 5446–5464 (`DOI:10.1109/tit.2016.2584625`).
- R. O'Donnell, *Analysis of Boolean Functions*, Cambridge University Press (2014),
  `DOI:10.1017/cbo9781139814782`.
-/

public section
noncomputable section

open BooleanFunction
open scoped BigOperators BooleanFunction
open CommunicationComplexity (boolSign_false boolSign_true boolSign_not boolSign_mul_self
  boolSign_sq boolSign_eq_one_or_neg_one)

namespace PaperLib.BooleanFunction

local notation "σ" => CommunicationComplexity.boolSign
local notation "Ω[" ι "]" => (ι → Bool)

/-! ### Base-2 Binary Shannon Entropy and Binary Symmetric Channel Capacity -/

section BinaryEntropyAndCapacity

private lemma log_two_pos : 0 < Real.log 2 :=
  Real.log_pos one_lt_two

/-- Base-2 binary Shannon entropy $H(p) := H_2(p) = h_{\mathrm{nat}}(p) / \ln 2$ in bits. -/
def binaryEntropyBits (p : ℝ) : ℝ :=
  Real.qaryEntropyBase 2 p

/-- Definitional unfolding of `PaperLib.BooleanFunction.binaryEntropyBits`. -/
lemma binaryEntropyBits_def (p : ℝ) :
    binaryEntropyBits p = Real.qaryEntropyBase 2 p :=
  by rfl

/-- Representation of `PaperLib.BooleanFunction.binaryEntropyBits` as
`Real.binEntropy p / Real.log 2`. -/
theorem binaryEntropyBits_eq_binEntropy_div_log_two (p : ℝ) :
    binaryEntropyBits p = Real.binEntropy p / Real.log 2 := by
  rw [binaryEntropyBits_def, Real.qaryEntropyBase_def, Real.qaryEntropy_two, Nat.cast_ofNat]

/-- Explicit `Real.negMulLog` expansion of `PaperLib.BooleanFunction.binaryEntropyBits`. -/
theorem binaryEntropyBits_eq_negMulLog_add (p : ℝ) :
    binaryEntropyBits p = (Real.negMulLog p + Real.negMulLog (1 - p)) / Real.log 2 := by
  rw [binaryEntropyBits_eq_binEntropy_div_log_two,
    Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]

@[simp, grind =]
theorem binaryEntropyBits_zero : binaryEntropyBits 0 = 0 := by
  simp [binaryEntropyBits_eq_binEntropy_div_log_two]

@[simp, grind =]
theorem binaryEntropyBits_one : binaryEntropyBits 1 = 0 := by
  simp [binaryEntropyBits_eq_binEntropy_div_log_two]

/-- Evaluation of base-2 binary entropy at $p = 1/2$: $H(1/2) = 1$. -/
@[grind =]
theorem binaryEntropyBits_half : binaryEntropyBits (1 / 2) = 1 := by
  simpa only [binaryEntropyBits_def] using Real.qaryEntropyBase_two_half

@[simp]
lemma binaryEntropyBits_inv_two : binaryEntropyBits 2⁻¹ = 1 := by
  simpa only [one_div] using binaryEntropyBits_half

/-- Reflection symmetry $H(1 - p) = H(p)$ of base-2 binary entropy. -/
theorem binaryEntropyBits_one_sub (p : ℝ) :
    binaryEntropyBits (1 - p) = binaryEntropyBits p := by
  rw [binaryEntropyBits_eq_binEntropy_div_log_two, binaryEntropyBits_eq_binEntropy_div_log_two,
    Real.binEntropy_one_sub]

/-- Nonnegativity of `PaperLib.BooleanFunction.binaryEntropyBits` on $[0, 1]$. -/
theorem binaryEntropyBits_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    0 ≤ binaryEntropyBits p :=
  Real.qaryEntropyBase_nonneg 2 hp0 hp1

/-- Strict positivity of `PaperLib.BooleanFunction.binaryEntropyBits` on $(0, 1)$. -/
theorem binaryEntropyBits_pos {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    0 < binaryEntropyBits p :=
  Real.qaryEntropyBase_pos (by decide : 2 ≤ 2) hp0 hp1

/-- Global upper bound $H(p) \le 1$ for all $p \in \mathbb{R}$. -/
theorem binaryEntropyBits_le_one (p : ℝ) :
    binaryEntropyBits p ≤ 1 := by
  rw [binaryEntropyBits_eq_binEntropy_div_log_two]
  exact (div_le_one log_two_pos).mpr Real.binEntropy_le_log_two

/-- Strict upper bound $H(p) < 1$ on $[0, 1] \setminus \{1/2\}$. -/
theorem binaryEntropyBits_lt_one {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hne : p ≠ 1 / 2) :
    binaryEntropyBits p < 1 := by
  refine Real.qaryEntropyBase_lt_one (by decide : 2 ≤ 2) hp0 hp1 ?_
  norm_num
  exact hne

/-- Continuity of `PaperLib.BooleanFunction.binaryEntropyBits` on $\mathbb{R}$. -/
@[fun_prop]
theorem binaryEntropyBits_continuous : Continuous binaryEntropyBits :=
  Real.qaryEntropyBase_continuous 2

/-- Derivative of `PaperLib.BooleanFunction.binaryEntropyBits` at $p \notin \{0, 1\}$:
$H'(p) = (\ln(1 - p) - \ln p) / \ln 2$. -/
theorem hasDerivAt_binaryEntropyBits {p : ℝ} (hp0 : p ≠ 0) (hp1 : p ≠ 1) :
    HasDerivAt binaryEntropyBits ((Real.log (1 - p) - Real.log p) / Real.log 2) p := by
  have h : (fun x ↦ Real.binEntropy x / Real.log 2) = binaryEntropyBits :=
    funext fun x ↦ (binaryEntropyBits_eq_binEntropy_div_log_two x).symm
  rw [← h]
  exact (Real.hasDerivAt_binEntropy hp0 hp1).div_const (Real.log 2)

/-- Strict monotonicity of `PaperLib.BooleanFunction.binaryEntropyBits` on $[0, 1/2]$. -/
theorem binaryEntropyBits_strictMonoOn :
    StrictMonoOn binaryEntropyBits (Set.Icc 0 (1 / 2)) := by
  have h := Real.qaryEntropyBase_strictMonoOn (q := 2) (by decide)
  norm_num at h
  exact h

/-- Strict antitonicity of `PaperLib.BooleanFunction.binaryEntropyBits` on $[1/2, 1]$. -/
theorem binaryEntropyBits_strictAntiOn :
    StrictAntiOn binaryEntropyBits (Set.Icc (1 / 2) 1) := by
  have h := Real.qaryEntropyBase_strictAntiOn (q := 2) (by decide)
  norm_num at h
  exact h

/-- Strict concavity of `PaperLib.BooleanFunction.binaryEntropyBits` on $[0, 1]$. -/
theorem strictConcaveOn_binaryEntropyBits :
    StrictConcaveOn ℝ (Set.Icc 0 1) binaryEntropyBits :=
  Real.strictConcaveOn_qaryEntropyBase (q := 2) (by decide)

/-- Capacity $C_{\mathrm{BSC}}(\alpha) := 1 - H(\alpha)$ of the Binary Symmetric Channel
$\mathrm{BSC}(\alpha)$ with crossover probability $\alpha$. -/
def bscCapacity (α : ℝ) : ℝ :=
  1 - binaryEntropyBits α

/-- Definitional unfolding of `PaperLib.BooleanFunction.bscCapacity`. -/
lemma bscCapacity_def (α : ℝ) :
    bscCapacity α = 1 - binaryEntropyBits α :=
  by rfl

@[simp, grind =]
theorem bscCapacity_zero : bscCapacity 0 = 1 := by
  simp [bscCapacity_def]

@[simp, grind =]
theorem bscCapacity_one : bscCapacity 1 = 1 := by
  simp [bscCapacity_def]

/-- Evaluation of $\mathrm{BSC}$ capacity at pure noise $\alpha = 1/2$:
$C_{\mathrm{BSC}}(1/2) = 0$. -/
@[grind =]
theorem bscCapacity_half : bscCapacity (1 / 2) = 0 := by
  rw [bscCapacity_def, binaryEntropyBits_half, sub_self]

@[simp]
lemma bscCapacity_inv_two : bscCapacity 2⁻¹ = 0 := by
  simpa only [one_div] using bscCapacity_half

/-- Reflection symmetry $C_{\mathrm{BSC}}(1 - \alpha) = C_{\mathrm{BSC}}(\alpha)$. -/
theorem bscCapacity_one_sub (α : ℝ) :
    bscCapacity (1 - α) = bscCapacity α := by
  rw [bscCapacity_def, bscCapacity_def, binaryEntropyBits_one_sub]

/-- Global nonnegativity $0 \le C_{\mathrm{BSC}}(\alpha)$ for all $\alpha \in \mathbb{R}$. -/
theorem bscCapacity_nonneg (α : ℝ) :
    0 ≤ bscCapacity α :=
  sub_nonneg.mpr (binaryEntropyBits_le_one α)

/-- Upper bound $C_{\mathrm{BSC}}(\alpha) \le 1$ for $\alpha \in [0, 1]$. -/
theorem bscCapacity_le_one {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    bscCapacity α ≤ 1 :=
  sub_le_self 1 (binaryEntropyBits_nonneg hα0 hα1)

/-- Strict positivity $0 < C_{\mathrm{BSC}}(\alpha)$ on $[0, 1] \setminus \{1/2\}$. -/
theorem bscCapacity_pos {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hne : α ≠ 1 / 2) :
    0 < bscCapacity α :=
  sub_pos.mpr (binaryEntropyBits_lt_one hα0 hα1 hne)

/-- Derivative of `PaperLib.BooleanFunction.bscCapacity` at $\alpha \notin \{0, 1\}$. -/
theorem hasDerivAt_bscCapacity {α : ℝ} (hα0 : α ≠ 0) (hα1 : α ≠ 1) :
    HasDerivAt bscCapacity ((Real.log α - Real.log (1 - α)) / Real.log 2) α := by
  have hd : HasDerivAt bscCapacity (0 - (Real.log (1 - α) - Real.log α) / Real.log 2) α :=
    (hasDerivAt_const α (1 : ℝ)).sub (hasDerivAt_binaryEntropyBits hα0 hα1)
  have hval : 0 - (Real.log (1 - α) - Real.log α) / Real.log 2 =
      (Real.log α - Real.log (1 - α)) / Real.log 2 := by ring
  rwa [hval] at hd

end BinaryEntropyAndCapacity

/-! ### Base-2 $t \log_2 t$ Functional and Hypercube Functional Entropy $\mathrm{Ent}(f)$ -/

section FunctionalEntropy

/-- Base-2 $t \log_2 t$ functional $\phi(t) := (t \ln t) / \ln 2 =
-\mathrm{negMulLog}(t) / \ln 2$. -/
def mulLog2 (t : ℝ) : ℝ :=
  -Real.negMulLog t / Real.log 2

/-- Definitional unfolding of `PaperLib.BooleanFunction.mulLog2`. -/
lemma mulLog2_def (t : ℝ) :
    mulLog2 t = -Real.negMulLog t / Real.log 2 :=
  by rfl

/-- Explicit logarithmic formula $\phi(t) = t \ln t / \ln 2$. -/
theorem mulLog2_eq_mul_log_div (t : ℝ) :
    mulLog2 t = t * Real.log t / Real.log 2 := by
  rw [mulLog2_def, Real.negMulLog]
  ring

@[simp, grind =]
theorem mulLog2_zero : mulLog2 0 = 0 := by
  simp [mulLog2_def]

@[simp, grind =]
theorem mulLog2_one : mulLog2 1 = 0 := by
  simp [mulLog2_def]

/-- Complementary sum identity $\phi(t) + \phi(1 - t) = -H(t)$. -/
theorem mulLog2_add_mulLog2_one_sub (t : ℝ) :
    mulLog2 t + mulLog2 (1 - t) = -binaryEntropyBits t := by
  rw [mulLog2_def, mulLog2_def, binaryEntropyBits_eq_negMulLog_add]
  ring

/-- Leibniz-type product rule $\phi(a b) = a\,\phi(b) + b\,\phi(a)$ for $a, b \ge 0$. -/
theorem mulLog2_mul {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    mulLog2 (a * b) = a * mulLog2 b + b * mulLog2 a := by
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · simp
  rcases eq_or_lt_of_le hb with rfl | hb_pos
  · simp
  rw [mulLog2_eq_mul_log_div, mulLog2_eq_mul_log_div, mulLog2_eq_mul_log_div,
    Real.log_mul ha_pos.ne' hb_pos.ne']
  ring

/-- Convexity of $\phi(t) = t \log_2 t$ on $[0, \infty)$. -/
theorem convexOn_mulLog2 : ConvexOn ℝ (Set.Ici 0) mulLog2 := by
  refine ⟨convex_Ici 0, fun x hx y hy a b ha hb hab ↦ ?_⟩
  have h := Real.concaveOn_negMulLog.2 hx hy ha hb hab
  simp only [mulLog2_def, smul_eq_mul] at h ⊢
  rw [← mul_div_assoc, ← mul_div_assoc, ← add_div]
  exact div_le_div_of_nonneg_right (by linarith) log_two_pos.le

/-- Global quadratic upper bound $\phi(t) \le ((t - 1) + (t - 1)^2) / \ln 2$ for all $t \ge 0$. -/
theorem mulLog2_le_sub_add_sq_div_log_two {t : ℝ} (ht : 0 ≤ t) :
    mulLog2 t ≤ ((t - 1) + (t - 1) ^ 2) / Real.log 2 := by
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · simp [mulLog2_zero]
  · rw [mulLog2_eq_mul_log_div]
    refine div_le_div_of_nonneg_right ?_ log_two_pos.le
    have hlog := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos ht_pos) ht
    linarith [show t * (t - 1) = (t - 1) + (t - 1) ^ 2 by ring]

variable {ι : Type*} [Fintype ι]

/-- Base-2 hypercube functional entropy
$\mathrm{Ent}(f) := \mathbb{E}_x[\phi(f(x))] - \phi(\mathbb{E}_x[f(x)])$. -/
def cubeFuncEntropy (f : Ω[ι] → ℝ) : ℝ :=
  cubeExpect (fun x ↦ mulLog2 (f x)) - mulLog2 (cubeExpect f)

/-- Definitional unfolding of `PaperLib.BooleanFunction.cubeFuncEntropy`. -/
lemma cubeFuncEntropy_def (f : Ω[ι] → ℝ) :
    cubeFuncEntropy f = cubeExpect (fun x ↦ mulLog2 (f x)) - mulLog2 (cubeExpect f) :=
  by rfl

@[simp]
theorem cubeFuncEntropy_const (c : ℝ) :
    cubeFuncEntropy (fun _ : Ω[ι] ↦ c) = 0 := by
  simp [cubeFuncEntropy_def]

@[simp, grind =]
theorem cubeFuncEntropy_zero :
    cubeFuncEntropy (0 : Ω[ι] → ℝ) = 0 :=
  cubeFuncEntropy_const 0

/-- Positive homogeneity $\mathrm{Ent}(c f) = c\,\mathrm{Ent}(f)$ for $c \ge 0$ and pointwise
nonnegative $f : (\iota \to \mathrm{Bool}) \to \mathbb{R}_{\ge 0}$. -/
theorem cubeFuncEntropy_const_mul {c : ℝ} (hc : 0 ≤ c) {f : Ω[ι] → ℝ} (hf : ∀ x, 0 ≤ f x) :
    cubeFuncEntropy (fun x ↦ c * f x) = c * cubeFuncEntropy f := by
  have hEf : 0 ≤ cubeExpect f := cubeExpect_nonneg hf
  have hpt : (fun x : Ω[ι] ↦ mulLog2 (c * f x)) =
      fun x ↦ c * mulLog2 (f x) + mulLog2 c * f x := funext fun x ↦ by
    rw [mulLog2_mul hc (hf x), mul_comm (f x) (mulLog2 c)]
  rw [cubeFuncEntropy_def, hpt, cubeExpect_add, cubeExpect_smul, cubeExpect_smul,
    cubeExpect_smul, mulLog2_mul hc hEf, cubeFuncEntropy_def]
  ring

/-- Normalization identity $\mathrm{Ent}(f) = \mathbb{E}[f]\,\mathrm{Ent}(f / \mathbb{E}[f])$ for
nonnegative $f$ with $\mathbb{E}[f] > 0$. -/
theorem cubeFuncEntropy_eq_mul_div_expect {f : Ω[ι] → ℝ} (hf : ∀ x, 0 ≤ f x)
    (hp : 0 < cubeExpect f) :
    cubeFuncEntropy f = cubeExpect f * cubeFuncEntropy (fun x ↦ f x / cubeExpect f) := by
  have hdiv : ∀ x, 0 ≤ f x / cubeExpect f := fun x ↦ div_nonneg (hf x) hp.le
  have hscale := cubeFuncEntropy_const_mul hp.le hdiv
  have hfun : (fun x : Ω[ι] ↦ cubeExpect f * (f x / cubeExpect f)) = f :=
    funext fun x ↦ mul_div_cancel₀ (f x) hp.ne'
  rwa [hfun] at hscale

/-- Jensen nonnegativity $\mathrm{Ent}(f) \ge 0$ for every pointwise nonnegative function
$f : (\iota \to \mathrm{Bool}) \to \mathbb{R}_{\ge 0}$. -/
theorem cubeFuncEntropy_nonneg {f : Ω[ι] → ℝ} (hf : ∀ x, 0 ≤ f x) :
    0 ≤ cubeFuncEntropy f := by
  have hcard : Fintype.card Ω[ι] = 2 ^ Fintype.card ι := by
    classical
    exact (@Fintype.card_congr Ω[ι] (Finset ι) instFintypeBoolCube _
      (boolSupportOrderIso ι).toEquiv).trans Fintype.card_finset
  have hw0 : ∀ x ∈ (Finset.univ : Finset Ω[ι]), 0 ≤ ((2 : ℝ) ^ Fintype.card ι)⁻¹ :=
    fun _ _ ↦ by positivity
  have hw1 : ∑ _ : Ω[ι], ((2 : ℝ) ^ Fintype.card ι)⁻¹ = 1 := by
    simp [hcard]
  have hj := convexOn_mulLog2.map_sum_le hw0 hw1 (fun x _ ↦ Set.mem_Ici.mpr (hf x))
  simp only [smul_eq_mul] at hj
  rw [← Finset.mul_sum, ← Finset.mul_sum, ← div_eq_inv_mul, ← div_eq_inv_mul,
    ← cubeExpect_def, ← cubeExpect_def] at hj
  rw [cubeFuncEntropy_def]
  linarith

/-- Quadratic variance upper bound
$\mathrm{Ent}(f) \le \mathbb{E}_x[(f(x) - 1)^2] / \ln 2$ for pointwise nonnegative $f$ with
$\mathbb{E}[f] = 1$. -/
theorem cubeFuncEntropy_le_sq_sub_one_div_log_two {f : Ω[ι] → ℝ} (hf : ∀ x, 0 ≤ f x)
    (h1 : cubeExpect f = 1) :
    cubeFuncEntropy f ≤ cubeExpect (fun x ↦ (f x - 1) ^ 2) / Real.log 2 := by
  have hle : cubeExpect (fun x ↦ mulLog2 (f x)) ≤
      cubeExpect (fun x ↦ ((f x - 1) + (f x - 1) ^ 2) / Real.log 2) :=
    cubeExpect_mono fun x ↦ mulLog2_le_sub_add_sq_div_log_two (hf x)
  have hrhs : cubeExpect (fun x ↦ ((f x - 1) + (f x - 1) ^ 2) / Real.log 2) =
      cubeExpect (fun x ↦ (f x - 1) ^ 2) / Real.log 2 := by
    rw [show (fun x : Ω[ι] ↦ ((f x - 1) + (f x - 1) ^ 2) / Real.log 2) =
      fun x ↦ (Real.log 2)⁻¹ * ((f x - 1) + (f x - 1) ^ 2) from funext fun _ ↦ by ring,
      cubeExpect_smul, cubeExpect_add, cubeExpect_sub, cubeExpect_const, h1, sub_self, zero_add,
      div_eq_inv_mul]
  rw [cubeFuncEntropy_def, h1, mulLog2_one, sub_zero]
  exact hle.trans_eq hrhs

end FunctionalEntropy

/-! ### Binary Symmetric Channel Noise Operator $T_\alpha$ and Mutual Information -/

section BSCNoiseAndMutualInfo

variable {ι : Type*} [Fintype ι]

/-- The Binary Symmetric Channel noise operator $T_\alpha := T_{1 - 2\alpha}^{\mathrm{OU}}$ on
$(\iota \to \mathrm{Bool}) \to \mathbb{R}$ at crossover parameter $\alpha \in \mathbb{R}$. -/
def bscNoiseOp (α : ℝ) (f : Ω[ι] → ℝ) : Ω[ι] → ℝ :=
  noiseOp (1 - 2 * α) f

/-- Definitional unfolding of `PaperLib.BooleanFunction.bscNoiseOp`. -/
lemma bscNoiseOp_def (α : ℝ) (f : Ω[ι] → ℝ) :
    bscNoiseOp α f = noiseOp (1 - 2 * α) f :=
  by rfl

@[grind =]
lemma bscNoiseOp_apply (α : ℝ) (f : Ω[ι] → ℝ) (x : Ω[ι]) :
    bscNoiseOp α f x = noiseOp (1 - 2 * α) f x :=
  by rfl

/-- Spectral multiplier formula $\widehat{T_\alpha f}(S) = (1 - 2\alpha)^{|S|}\,\widehat{f}(S)$. -/
@[simp, grind =]
theorem fourierCoeff_bscNoiseOp (α : ℝ) (f : Ω[ι] → ℝ) (S : Finset ι) :
    fourierCoeff (bscNoiseOp α f) S = (1 - 2 * α) ^ S.card * fourierCoeff f S :=
  fourierCoeff_noiseOp (1 - 2 * α) f S

/-- Uniform expectation invariance $\mathbb{E}[T_\alpha f] = \mathbb{E}[f]$. -/
@[simp, grind =]
theorem cubeExpect_bscNoiseOp (α : ℝ) (f : Ω[ι] → ℝ) :
    cubeExpect (bscNoiseOp α f) = cubeExpect f :=
  cubeExpect_noiseOp (1 - 2 * α) f

/-- Additivity $T_\alpha(f + g) = T_\alpha f + T_\alpha g$. -/
theorem bscNoiseOp_add (α : ℝ) (f g : Ω[ι] → ℝ) :
    bscNoiseOp α (fun x ↦ f x + g x) = fun x ↦ bscNoiseOp α f x + bscNoiseOp α g x :=
  noiseOp_add (1 - 2 * α) f g

/-- Subtraction law $T_\alpha(f - g) = T_\alpha f - T_\alpha g$. -/
theorem bscNoiseOp_sub (α : ℝ) (f g : Ω[ι] → ℝ) :
    bscNoiseOp α (fun x ↦ f x - g x) = fun x ↦ bscNoiseOp α f x - bscNoiseOp α g x :=
  noiseOp_sub (1 - 2 * α) f g

/-- Scalar homogeneity $T_\alpha(c f) = c\,T_\alpha f$. -/
theorem bscNoiseOp_smul (α c : ℝ) (f : Ω[ι] → ℝ) :
    bscNoiseOp α (fun x ↦ c * f x) = fun x ↦ c * bscNoiseOp α f x :=
  noiseOp_smul (1 - 2 * α) c f

@[simp]
theorem bscNoiseOp_neg (α : ℝ) (f : Ω[ι] → ℝ) :
    bscNoiseOp α (fun x ↦ -f x) = fun x ↦ -bscNoiseOp α f x :=
  noiseOp_neg (1 - 2 * α) f

@[simp]
theorem bscNoiseOp_const (α c : ℝ) :
    bscNoiseOp α (fun _ : Ω[ι] ↦ c) = fun _ ↦ c :=
  noiseOp_const (1 - 2 * α) c

@[simp, grind =]
theorem bscNoiseOp_walshChar (α : ℝ) (S : Finset ι) :
    bscNoiseOp α (walshChar S) = fun x ↦ (1 - 2 * α) ^ S.card * walshChar S x :=
  noiseOp_walshChar (1 - 2 * α) S

@[simp, grind =]
theorem bscNoiseOp_zero_param (f : Ω[ι] → ℝ) :
    bscNoiseOp 0 f = f := by
  simp [bscNoiseOp_def]

/-- At pure noise $\alpha = 1/2$, $T_{1/2} f$ is the constant function $\mathbb{E}[f]$. -/
@[grind =]
theorem bscNoiseOp_half (f : Ω[ι] → ℝ) :
    bscNoiseOp (1 / 2) f = fun _ ↦ cubeExpect f := by
  have h0 : (1 : ℝ) - 2 * (1 / 2) = 0 := by norm_num
  rw [bscNoiseOp_def, h0, noiseOp_zero_param]

@[simp]
lemma bscNoiseOp_inv_two (f : Ω[ι] → ℝ) :
    bscNoiseOp 2⁻¹ f = fun _ ↦ cubeExpect f := by
  simpa only [one_div] using bscNoiseOp_half f

/-- Reflection identity $T_{1 - \alpha} f(x) = T_\alpha f(\bar{x})$. -/
theorem bscNoiseOp_one_sub (α : ℝ) (f : Ω[ι] → ℝ) (x : Ω[ι]) :
    bscNoiseOp (1 - α) f x = bscNoiseOp α f (antipodal x) := by
  have h1 : 1 - 2 * (1 - α) = (-1) * (1 - 2 * α) := by ring
  rw [bscNoiseOp_def, bscNoiseOp_def, h1, ← noiseOp_noiseOp, noiseOp_neg_one]

/-- Positivity preservation of `PaperLib.BooleanFunction.bscNoiseOp` for $\alpha \in [0, 1]$. -/
theorem bscNoiseOp_nonneg {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) {f : Ω[ι] → ℝ}
    (hf : ∀ x, 0 ≤ f x) (x : Ω[ι]) :
    0 ≤ bscNoiseOp α f x :=
  noiseOp_nonneg (abs_le.mpr ⟨by linarith, by linarith⟩) hf x

/-- Pointwise monotonicity of `PaperLib.BooleanFunction.bscNoiseOp` for $\alpha \in [0, 1]$. -/
theorem bscNoiseOp_mono {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) {f g : Ω[ι] → ℝ}
    (hfg : ∀ x, f x ≤ g x) (x : Ω[ι]) :
    bscNoiseOp α f x ≤ bscNoiseOp α g x :=
  noiseOp_mono (abs_le.mpr ⟨by linarith, by linarith⟩) hfg x

/-- **Hamming-distance transition kernel representation of $T_\alpha$**:
$(T_\alpha f)(x) = \sum_{y \in \{0, 1\}^\iota} \alpha^{d_{\mathrm{H}}(x, y)}
(1 - \alpha)^{|\iota| - d_{\mathrm{H}}(x, y)} f(y)$. -/
theorem bscNoiseOp_eq_sum_hammingDist [DecidableEq ι] (α : ℝ) (f : Ω[ι] → ℝ) (x : Ω[ι]) :
    bscNoiseOp α f x =
      ∑ y : Ω[ι], α ^ hammingDist x y * (1 - α) ^ (Fintype.card ι - hammingDist x y) * f y := by
  rw [bscNoiseOp_def, noiseOp_eq_sum_noiseKernel,
    show (@Finset.univ Ω[ι] instFintypeBoolCube) = (@Finset.univ Ω[ι] Pi.instFintype) by
      ext y; simp [@Finset.mem_univ _ Pi.instFintype]]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  congr 1
  rw [noiseKernel_def]
  have hfactor : ∀ i : ι, (1 + (1 - 2 * α) * σ (x i) * σ (y i)) / 2 =
      if x i ≠ y i then α else 1 - α := fun i ↦ by
    cases hxi : x i <;> cases hyi : y i <;>
      simp [boolSign_false, boolSign_true] <;> ring
  simp_rw [hfactor]
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const]
  have hcard_ne : (Finset.univ.filter (fun i : ι ↦ x i ≠ y i)).card = hammingDist x y := rfl
  have hcard_eq : (Finset.univ.filter (fun i : ι ↦ ¬ x i ≠ y i)).card =
      Fintype.card ι - hammingDist x y := by
    have hsum := Finset.card_filter_add_card_filter_not (s := Finset.univ)
      (p := fun i : ι ↦ x i ≠ y i)
    rw [Finset.card_univ, hcard_ne] at hsum
    omega
  rw [hcard_ne, hcard_eq]

/-- Shannon mutual information $I(b(X); Y)$ (in bits) between a $\{-1, 1\}$-valued function $b(X)$
and the $\mathrm{BSC}(\alpha)$-corrupted observation $Y$ of $X \sim \mathrm{Unif}(\{0, 1\}^\iota)$:
$I_\alpha(b) := H\bigl(\frac{1 + \mathbb{E}[b]}{2}\bigr) -
\mathbb{E}_y\bigl[H\bigl(\frac{1 + T_\alpha b(y)}{2}\bigr)\bigr]$. -/
def noisyMutualInfo (α : ℝ) (b : Ω[ι] → ℝ) : ℝ :=
  binaryEntropyBits ((1 + cubeExpect b) / 2) -
    cubeExpect (fun y ↦ binaryEntropyBits ((1 + bscNoiseOp α b y) / 2))

/-- Definitional unfolding of `PaperLib.BooleanFunction.noisyMutualInfo`. -/
lemma noisyMutualInfo_def (α : ℝ) (b : Ω[ι] → ℝ) :
    noisyMutualInfo α b =
      binaryEntropyBits ((1 + cubeExpect b) / 2) -
        cubeExpect (fun y ↦ binaryEntropyBits ((1 + bscNoiseOp α b y) / 2)) :=
  by rfl

/-- Reflection symmetry $I_{1 - \alpha}(b) = I_\alpha(b)$. -/
theorem noisyMutualInfo_one_sub (α : ℝ) (b : Ω[ι] → ℝ) :
    noisyMutualInfo (1 - α) b = noisyMutualInfo α b := by
  rw [noisyMutualInfo_def, noisyMutualInfo_def]
  congr 1
  simp_rw [bscNoiseOp_one_sub]
  exact cubeExpect_antipodal (fun y ↦ binaryEntropyBits ((1 + bscNoiseOp α b y) / 2))

/-- Sign-negation symmetry $I_\alpha(-b) = I_\alpha(b)$. -/
@[simp]
theorem noisyMutualInfo_neg (α : ℝ) (b : Ω[ι] → ℝ) :
    noisyMutualInfo α (fun x ↦ -b x) = noisyMutualInfo α b := by
  rw [noisyMutualInfo_def, noisyMutualInfo_def, cubeExpect_neg]
  simp_rw [bscNoiseOp_neg]
  have h1 : (1 + -cubeExpect b) / 2 = 1 - (1 + cubeExpect b) / 2 := by ring
  have h2 : ∀ y : Ω[ι], (1 + -bscNoiseOp α b y) / 2 = 1 - (1 + bscNoiseOp α b y) / 2 :=
    fun _ ↦ by ring
  simp_rw [h1, h2, binaryEntropyBits_one_sub]

/-- Functional-entropy mutual information representation for $\{0, 1\}$-valued indicator functions:
$I_\alpha^{\{0, 1\}}(f) := \mathrm{Ent}(T_\alpha f) + \mathrm{Ent}(T_\alpha(1 - f))$. -/
def noisyIndicatorMutualInfo (α : ℝ) (f : Ω[ι] → ℝ) : ℝ :=
  cubeFuncEntropy (bscNoiseOp α f) + cubeFuncEntropy (bscNoiseOp α (fun x ↦ 1 - f x))

/-- Definitional unfolding of `PaperLib.BooleanFunction.noisyIndicatorMutualInfo`. -/
lemma noisyIndicatorMutualInfo_def (α : ℝ) (f : Ω[ι] → ℝ) :
    noisyIndicatorMutualInfo α f =
      cubeFuncEntropy (bscNoiseOp α f) + cubeFuncEntropy (bscNoiseOp α (fun x ↦ 1 - f x)) :=
  by rfl

/-- Equivalence between the functional-entropy sum $\mathrm{Ent}(T_\alpha f) +
\mathrm{Ent}(T_\alpha(1 - f))$ and $H(\mathbb{E}[f]) - \mathbb{E}_y[H(T_\alpha f(y))]$. -/
theorem noisyIndicatorMutualInfo_eq_binaryEntropyBits_sub (α : ℝ) (f : Ω[ι] → ℝ) :
    noisyIndicatorMutualInfo α f =
      binaryEntropyBits (cubeExpect f) -
        cubeExpect (fun y ↦ binaryEntropyBits (bscNoiseOp α f y)) := by
  have h1mf : bscNoiseOp α (fun x ↦ 1 - f x) = fun y ↦ 1 - bscNoiseOp α f y := by
    rw [bscNoiseOp_sub, bscNoiseOp_const]
  have hexp_1mf : cubeExpect (fun y ↦ 1 - bscNoiseOp α f y) = 1 - cubeExpect f := by
    rw [cubeExpect_sub, cubeExpect_const, cubeExpect_bscNoiseOp]
  rw [noisyIndicatorMutualInfo_def, h1mf, cubeFuncEntropy_def, cubeFuncEntropy_def,
    cubeExpect_bscNoiseOp, hexp_1mf]
  have hsum : cubeExpect (fun y ↦ mulLog2 (bscNoiseOp α f y)) +
      cubeExpect (fun y ↦ mulLog2 (1 - bscNoiseOp α f y)) =
      -cubeExpect (fun y ↦ binaryEntropyBits (bscNoiseOp α f y)) := by
    rw [← cubeExpect_add]
    simp_rw [mulLog2_add_mulLog2_one_sub]
    exact cubeExpect_neg _
  linarith [mulLog2_add_mulLog2_one_sub (cubeExpect f), hsum]

/-- Bridge from $\{-1, 1\}$-valued functions $b$ to $\{0, 1\}$-valued indicators $f = (1 + b) / 2$:
$I_\alpha^{\{0, 1\}}((1 + b) / 2) = I_\alpha(b)$. -/
theorem noisyIndicatorMutualInfo_half_one_add_eq_noisyMutualInfo (α : ℝ) (b : Ω[ι] → ℝ) :
    noisyIndicatorMutualInfo α (fun x ↦ (1 + b x) / 2) = noisyMutualInfo α b := by
  have hexp : cubeExpect (fun x : Ω[ι] ↦ (1 + b x) / 2) = (1 + cubeExpect b) / 2 := by
    rw [show (fun x : Ω[ι] ↦ (1 + b x) / 2) = fun x ↦ (2⁻¹ : ℝ) * (1 + b x) from
      funext fun _ ↦ by ring, cubeExpect_smul, cubeExpect_add, cubeExpect_const]
    ring
  have hop : ∀ y : Ω[ι], bscNoiseOp α (fun x ↦ (1 + b x) / 2) y =
      (1 + bscNoiseOp α b y) / 2 := fun y ↦ by
    have hfun : (fun x : Ω[ι] ↦ (1 + b x) / 2) = fun x ↦ (2⁻¹ : ℝ) * (1 + b x) :=
      funext fun _ ↦ by ring
    rw [hfun, bscNoiseOp_smul, bscNoiseOp_add, bscNoiseOp_const]
    ring
  rw [noisyIndicatorMutualInfo_eq_binaryEntropyBits_sub, noisyMutualInfo_def, hexp]
  simp_rw [hop]

/-- Bridge from $\{0, 1\}$-valued indicators $f$ to $\{-1, 1\}$-valued functions $b = 2f - 1$:
$I_\alpha(2f - 1) = I_\alpha^{\{0, 1\}}(f)$. -/
theorem noisyMutualInfo_eq_noisyIndicatorMutualInfo (α : ℝ) (f : Ω[ι] → ℝ) :
    noisyMutualInfo α (fun x ↦ 2 * f x - 1) = noisyIndicatorMutualInfo α f := by
  rw [← noisyIndicatorMutualInfo_half_one_add_eq_noisyMutualInfo]
  congr 1
  funext x
  ring

end BSCNoiseAndMutualInfo

/-! ### Coordinate-Wise Conditional Entropy and Mutual Information -/

section CoordinateMutualInfo

/-- Auxiliary single-coordinate conditional entropy functional
$h_{\mathrm{coord}}(\rho, \mu, z) := \frac{1}{2} H\bigl(\frac{1 + \mu + \rho z}{2}\bigr) +
\frac{1}{2} H\bigl(\frac{1 + \mu - \rho z}{2}\bigr)$. -/
def coordCondEntropyAux (ρ μ z : ℝ) : ℝ :=
  (binaryEntropyBits ((1 + μ + ρ * z) / 2) + binaryEntropyBits ((1 + μ - ρ * z) / 2)) / 2

/-- Definitional unfolding of `PaperLib.BooleanFunction.coordCondEntropyAux`. -/
lemma coordCondEntropyAux_def (ρ μ z : ℝ) :
    coordCondEntropyAux ρ μ z =
      (binaryEntropyBits ((1 + μ + ρ * z) / 2) + binaryEntropyBits ((1 + μ - ρ * z) / 2)) / 2 :=
  by rfl

/-- Auxiliary single-coordinate mutual information functional
$g_{\mathrm{coord}}(\rho, \mu, z) := H\bigl(\frac{1 + \mu}{2}\bigr) -
h_{\mathrm{coord}}(\rho, \mu, z)$. -/
def coordMutualInfoAux (ρ μ z : ℝ) : ℝ :=
  binaryEntropyBits ((1 + μ) / 2) - coordCondEntropyAux ρ μ z

/-- Definitional unfolding of `PaperLib.BooleanFunction.coordMutualInfoAux`. -/
lemma coordMutualInfoAux_def (ρ μ z : ℝ) :
    coordMutualInfoAux ρ μ z = binaryEntropyBits ((1 + μ) / 2) - coordCondEntropyAux ρ μ z := by rfl

@[simp, grind =] theorem coordCondEntropyAux_zero_right (ρ μ : ℝ) :
    coordCondEntropyAux ρ μ 0 = binaryEntropyBits ((1 + μ) / 2) := by
  rw [coordCondEntropyAux_def]; ring_nf

@[simp, grind =] theorem coordMutualInfoAux_zero_right (ρ μ : ℝ) :
    coordMutualInfoAux ρ μ 0 = 0 := by simp [coordMutualInfoAux_def]

@[simp, grind =] theorem coordCondEntropyAux_zero_left (μ z : ℝ) :
    coordCondEntropyAux 0 μ z = binaryEntropyBits ((1 + μ) / 2) := by
  rw [coordCondEntropyAux_def]; ring_nf

@[simp, grind =] theorem coordMutualInfoAux_zero_left (μ z : ℝ) :
    coordMutualInfoAux 0 μ z = 0 := by simp [coordMutualInfoAux_def]

/-- Evenness of `PaperLib.BooleanFunction.coordCondEntropyAux` in $z$. -/
theorem coordCondEntropyAux_neg_right (ρ μ z : ℝ) :
    coordCondEntropyAux ρ μ (-z) = coordCondEntropyAux ρ μ z := by
  rw [coordCondEntropyAux_def, coordCondEntropyAux_def, mul_neg, ← sub_eq_add_neg, sub_neg_eq_add,
    add_comm (binaryEntropyBits _)]

/-- Evenness of `PaperLib.BooleanFunction.coordMutualInfoAux` in $z$. -/
theorem coordMutualInfoAux_neg_right (ρ μ z : ℝ) :
    coordMutualInfoAux ρ μ (-z) = coordMutualInfoAux ρ μ z := by
  rw [coordMutualInfoAux_def, coordMutualInfoAux_def, coordCondEntropyAux_neg_right]

/-- Evenness of `PaperLib.BooleanFunction.coordCondEntropyAux` in $\rho$. -/
theorem coordCondEntropyAux_neg_left (ρ μ z : ℝ) :
    coordCondEntropyAux (-ρ) μ z = coordCondEntropyAux ρ μ z := by
  rw [coordCondEntropyAux_def, coordCondEntropyAux_def, neg_mul, ← sub_eq_add_neg, sub_neg_eq_add,
    add_comm (binaryEntropyBits _)]

/-- Evenness of `PaperLib.BooleanFunction.coordMutualInfoAux` in $\rho$. -/
theorem coordMutualInfoAux_neg_left (ρ μ z : ℝ) :
    coordMutualInfoAux (-ρ) μ z = coordMutualInfoAux ρ μ z := by
  rw [coordMutualInfoAux_def, coordMutualInfoAux_def, coordCondEntropyAux_neg_left]

/-- Evenness of `PaperLib.BooleanFunction.coordCondEntropyAux` in the bias $\mu$. -/
theorem coordCondEntropyAux_neg_mid (ρ μ z : ℝ) :
    coordCondEntropyAux ρ (-μ) z = coordCondEntropyAux ρ μ z := by
  rw [coordCondEntropyAux_def, coordCondEntropyAux_def,
    show (1 + -μ + ρ * z) / 2 = 1 - (1 + μ - ρ * z) / 2 by ring,
    show (1 + -μ - ρ * z) / 2 = 1 - (1 + μ + ρ * z) / 2 by ring,
    binaryEntropyBits_one_sub, binaryEntropyBits_one_sub, add_comm]

/-- Evenness of `PaperLib.BooleanFunction.coordMutualInfoAux` in the bias $\mu$. -/
theorem coordMutualInfoAux_neg_mid (ρ μ z : ℝ) :
    coordMutualInfoAux ρ (-μ) z = coordMutualInfoAux ρ μ z := by
  rw [coordMutualInfoAux_def, coordMutualInfoAux_def, coordCondEntropyAux_neg_mid,
    show (1 + -μ) / 2 = 1 - (1 + μ) / 2 by ring, binaryEntropyBits_one_sub]

variable {ι : Type*} [Fintype ι]

/-- Single-coordinate conditional entropy $H(b(X) \mid Y_i)$ of $b(X)$ given the $i$-th noisy bit
$Y_i$ across $\mathrm{BSC}(\alpha)$. -/
def coordCondEntropy (α : ℝ) (b : Ω[ι] → ℝ) (i : ι) : ℝ :=
  coordCondEntropyAux (1 - 2 * α) (cubeExpect b) (fourierCoeff b {i})

/-- Definitional unfolding of `PaperLib.BooleanFunction.coordCondEntropy`. -/
lemma coordCondEntropy_def (α : ℝ) (b : Ω[ι] → ℝ) (i : ι) :
    coordCondEntropy α b i =
      coordCondEntropyAux (1 - 2 * α) (cubeExpect b) (fourierCoeff b {i}) := by rfl

/-- Single-coordinate mutual information $I(b(X); Y_i) = H(b(X)) - H(b(X) \mid Y_i)$ across
$\mathrm{BSC}(\alpha)$. -/
def coordMutualInfo (α : ℝ) (b : Ω[ι] → ℝ) (i : ι) : ℝ :=
  coordMutualInfoAux (1 - 2 * α) (cubeExpect b) (fourierCoeff b {i})

/-- Definitional unfolding of `PaperLib.BooleanFunction.coordMutualInfo`. -/
lemma coordMutualInfo_def (α : ℝ) (b : Ω[ι] → ℝ) (i : ι) :
    coordMutualInfo α b i =
      coordMutualInfoAux (1 - 2 * α) (cubeExpect b) (fourierCoeff b {i}) := by rfl

/-- Total coordinate-wise mutual information $L_\alpha(b) := \sum_{i \in \iota} I(b(X); Y_i)$
between $b(X)$ and the individual noisy coordinates $Y_i$. -/
def sumCoordMutualInfo (α : ℝ) (b : Ω[ι] → ℝ) : ℝ :=
  ∑ i : ι, coordMutualInfo α b i

/-- Definitional unfolding of `PaperLib.BooleanFunction.sumCoordMutualInfo`. -/
lemma sumCoordMutualInfo_def (α : ℝ) (b : Ω[ι] → ℝ) :
    sumCoordMutualInfo α b = ∑ i : ι, coordMutualInfo α b i := by rfl

end CoordinateMutualInfo

/-! ### Coordinate-Reindexing Invariance -/

section EquivInvariance

/-- Coordinate-reindexing invariance of `BooleanFunction.cubeExpect`. -/
theorem cubeExpect_comp_equiv_domain {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (e : ι₁ ≃ ι₂) (f : Ω[ι₂] → ℝ) :
    cubeExpect (fun x : Ω[ι₁] ↦ f (x ∘ e.symm)) = cubeExpect f := by
  let eΩ : Ω[ι₁] ≃ Ω[ι₂] :=
    ⟨fun x ↦ x ∘ e.symm, fun y ↦ y ∘ e, fun x ↦ funext fun i ↦ by simp,
      fun y ↦ funext fun j ↦ by simp⟩
  rw [cubeExpect_def, cubeExpect_def, Fintype.card_congr e]
  congr 1; exact Fintype.sum_equiv eΩ (fun x ↦ f (x ∘ e.symm)) f fun _ ↦ rfl

/-- Coordinate-reindexing invariance of `BooleanFunction.noiseOp`. -/
theorem noiseOp_comp_equiv {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (e : ι₁ ≃ ι₂) (ρ : ℝ) (f : Ω[ι₂] → ℝ) (x : Ω[ι₁]) :
    noiseOp ρ (fun y : Ω[ι₁] ↦ f (y ∘ e.symm)) x = noiseOp ρ f (x ∘ e.symm) := by
  let eΩ : Ω[ι₁] ≃ Ω[ι₂] :=
    ⟨fun z ↦ z ∘ e.symm, fun y ↦ y ∘ e, fun z ↦ funext fun i ↦ by simp,
      fun y ↦ funext fun j ↦ by simp⟩
  rw [noiseOp_eq_sum_noiseKernel, noiseOp_eq_sum_noiseKernel]
  refine Fintype.sum_equiv eΩ (fun y ↦ noiseKernel ρ x y * f (y ∘ e.symm))
    (fun z ↦ noiseKernel ρ (x ∘ e.symm) z * f z) fun y ↦ ?_
  congr 1; rw [noiseKernel_def, noiseKernel_def]
  exact Fintype.prod_equiv e (fun i ↦ (1 + ρ * σ (x i) * σ (y i)) / 2)
    (fun j ↦ (1 + ρ * σ (x (e.symm j)) * σ (y (e.symm j))) / 2) fun i ↦ by simp

/-- Coordinate-reindexing invariance of `PaperLib.BooleanFunction.bscNoiseOp`. -/
theorem bscNoiseOp_comp_equiv {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (e : ι₁ ≃ ι₂) (α : ℝ) (f : Ω[ι₂] → ℝ) (x : Ω[ι₁]) :
    bscNoiseOp α (fun y : Ω[ι₁] ↦ f (y ∘ e.symm)) x = bscNoiseOp α f (x ∘ e.symm) :=
  noiseOp_comp_equiv e (1 - 2 * α) f x

/-- Coordinate-reindexing invariance of `PaperLib.BooleanFunction.cubeFuncEntropy`. -/
theorem cubeFuncEntropy_comp_equiv {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (e : ι₁ ≃ ι₂) (f : Ω[ι₂] → ℝ) :
    cubeFuncEntropy (fun x : Ω[ι₁] ↦ f (x ∘ e.symm)) = cubeFuncEntropy f := by
  rw [cubeFuncEntropy_def, cubeFuncEntropy_def, cubeExpect_comp_equiv_domain e f,
    cubeExpect_comp_equiv_domain e (fun y ↦ mulLog2 (f y))]

/-- Coordinate-reindexing invariance of `PaperLib.BooleanFunction.noisyMutualInfo`. -/
theorem noisyMutualInfo_comp_equiv {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (e : ι₁ ≃ ι₂) (α : ℝ) (b : Ω[ι₂] → ℝ) :
    noisyMutualInfo α (fun x : Ω[ι₁] ↦ b (x ∘ e.symm)) = noisyMutualInfo α b := by
  rw [noisyMutualInfo_def, noisyMutualInfo_def, cubeExpect_comp_equiv_domain e b]
  simp_rw [bscNoiseOp_comp_equiv e α b]
  rw [cubeExpect_comp_equiv_domain e (fun z ↦ binaryEntropyBits ((1 + bscNoiseOp α b z) / 2))]

/-- Coordinate-reindexing invariance of `PaperLib.BooleanFunction.noisyIndicatorMutualInfo`. -/
theorem noisyIndicatorMutualInfo_comp_equiv {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (e : ι₁ ≃ ι₂) (α : ℝ) (f : Ω[ι₂] → ℝ) :
    noisyIndicatorMutualInfo α (fun x : Ω[ι₁] ↦ f (x ∘ e.symm)) = noisyIndicatorMutualInfo α f := by
  rw [← noisyMutualInfo_eq_noisyIndicatorMutualInfo, ← noisyMutualInfo_eq_noisyIndicatorMutualInfo]
  exact noisyMutualInfo_comp_equiv e α (fun y ↦ 2 * f y - 1)

end EquivInvariance

/-! ### The Courtade–Kumar Conjecture, Unconditional Base Cases, and Sharpness Counterexamples -/

section CourtadeKumarConjecture

/-- **Courtade–Kumar Conjecture at crossover parameter $\alpha$** (Courtade–Kumar, 2014): for every
dimension $n \in \mathbb{N}$ and every Boolean-valued ($\pm 1$) function
$b : (\mathrm{Fin}\,n \to \mathrm{Bool}) \to \mathbb{R}$,
$I_\alpha(b) \le C_{\mathrm{BSC}}(\alpha) = 1 - H(\alpha)$. -/
def CourtadeKumarConjectureAt (α : ℝ) : Prop :=
  ∀ (n : ℕ) (b : Ω[Fin n] → ℝ), IsBoolValued b → noisyMutualInfo α b ≤ bscCapacity α

/-- Definitional unfolding of `PaperLib.BooleanFunction.CourtadeKumarConjectureAt`. -/
lemma courtadeKumarConjectureAt_def (α : ℝ) :
    CourtadeKumarConjectureAt α =
      (∀ (n : ℕ) (b : Ω[Fin n] → ℝ), IsBoolValued b → noisyMutualInfo α b ≤ bscCapacity α) := by rfl

@[grind =] lemma courtadeKumarConjectureAt_iff (α : ℝ) :
    CourtadeKumarConjectureAt α ↔
      ∀ (n : ℕ) (b : Ω[Fin n] → ℝ), IsBoolValued b → noisyMutualInfo α b ≤ bscCapacity α := by
  exact Iff.rfl

/-- **Full Courtade–Kumar Conjecture** (Courtade–Kumar, 2014): for every crossover probability
$\alpha \in [0, 1/2]$, `PaperLib.BooleanFunction.CourtadeKumarConjectureAt` holds at $\alpha$. -/
def CourtadeKumarConjecture : Prop :=
  ∀ α ∈ Set.Icc (0 : ℝ) (1 / 2), CourtadeKumarConjectureAt α

/-- Definitional unfolding of `PaperLib.BooleanFunction.CourtadeKumarConjecture`. -/
lemma courtadeKumarConjecture_def :
    CourtadeKumarConjecture =
      (∀ α ∈ Set.Icc (0 : ℝ) (1 / 2), CourtadeKumarConjectureAt α) := by
  rfl

@[grind =] lemma courtadeKumarConjecture_iff :
    CourtadeKumarConjecture ↔
      ∀ α ∈ Set.Icc (0 : ℝ) (1 / 2), CourtadeKumarConjectureAt α := by
  exact Iff.rfl

/-- Reflection equivalence $\mathrm{CK}(1 - \alpha) \iff \mathrm{CK}(\alpha)$. -/
theorem courtadeKumarConjectureAt_one_sub (α : ℝ) :
    CourtadeKumarConjectureAt (1 - α) ↔ CourtadeKumarConjectureAt α := by
  simp_rw [courtadeKumarConjectureAt_iff, noisyMutualInfo_one_sub, bscCapacity_one_sub]

/-- Equivalence of `PaperLib.BooleanFunction.CourtadeKumarConjectureAt` over `Fin n → Bool`
and over all finite coordinate index types `ι : Type u` (`[Fintype ι]`). -/
theorem courtadeKumarConjectureAt_iff_forall_fintype.{u} (α : ℝ) :
    CourtadeKumarConjectureAt α ↔
      ∀ {ι : Type u} [Fintype ι] (b : Ω[ι] → ℝ),
        IsBoolValued b → noisyMutualInfo α b ≤ bscCapacity α := by
  refine ⟨fun h {ι} _ b hb ↦ ?_, fun hall n b hb ↦ ?_⟩
  · let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
    have hle := h (Fintype.card ι) (fun x ↦ b (x ∘ e.symm)) (fun x ↦ hb (x ∘ e.symm))
    rwa [noisyMutualInfo_comp_equiv e α b] at hle
  · let e : ULift.{u} (Fin n) ≃ Fin n := Equiv.ulift
    have hle := hall (fun x : Ω[ULift.{u} (Fin n)] ↦ b (x ∘ e.symm)) (fun x ↦ hb (x ∘ e.symm))
    rwa [noisyMutualInfo_comp_equiv e α b] at hle

/-- Equivalence of `PaperLib.BooleanFunction.CourtadeKumarConjecture` over `Fin n → Bool`
and over all finite coordinate index types `ι : Type u` (`[Fintype ι]`). -/
theorem courtadeKumarConjecture_iff_forall_fintype.{u} :
    CourtadeKumarConjecture ↔
      ∀ α ∈ Set.Icc (0 : ℝ) (1 / 2), ∀ {ι : Type u} [Fintype ι] (b : Ω[ι] → ℝ),
        IsBoolValued b → noisyMutualInfo α b ≤ bscCapacity α :=
  forall₂_congr fun α _ ↦ courtadeKumarConjectureAt_iff_forall_fintype.{u} α

variable {ι : Type*} [Fintype ι]

/-- **Every coordinate dictatorship attains the $\mathrm{BSC}(\alpha)$ capacity**:
$I_\alpha(x \mapsto \sigma(x_i)) = 1 - H(\alpha) = C_{\mathrm{BSC}}(\alpha)$. -/
@[simp] theorem noisyMutualInfo_dictatorship (α : ℝ) (i : ι) :
    noisyMutualInfo α (fun x : Ω[ι] ↦ σ (x i)) = bscCapacity α := by
  have hchar : (fun x : Ω[ι] ↦ σ (x i)) = walshChar {i} :=
    funext fun x ↦ (walshChar_singleton i x).symm
  have hexp : cubeExpect (walshChar ({i} : Finset ι)) = 0 := by simp [cubeExpect_walshChar]
  have hpt : ∀ y : Ω[ι],
      binaryEntropyBits ((1 + bscNoiseOp α (walshChar ({i} : Finset ι)) y) / 2) =
        binaryEntropyBits α := fun y ↦ by
    rw [bscNoiseOp_walshChar, Finset.card_singleton, pow_one]; dsimp only; rw [walshChar_singleton]
    rcases boolSign_eq_one_or_neg_one (y i) with h1 | hm1
    · rw [h1, show (1 + (1 - 2 * α) * 1) / 2 = 1 - α by ring, binaryEntropyBits_one_sub]
    · rw [hm1, show (1 + (1 - 2 * α) * -1) / 2 = α by ring]
  rw [hchar, noisyMutualInfo_def, hexp, show (1 + (0 : ℝ)) / 2 = 1 / 2 by norm_num,
    binaryEntropyBits_half]
  simp_rw [hpt, cubeExpect_const, bscCapacity_def]

/-- **Every negated coordinate dictatorship attains the $\mathrm{BSC}(\alpha)$ capacity**:
$I_\alpha(x \mapsto -\sigma(x_i)) = 1 - H(\alpha) = C_{\mathrm{BSC}}(\alpha)$. -/
theorem noisyMutualInfo_neg_dictatorship (α : ℝ) (i : ι) :
    noisyMutualInfo α (fun x : Ω[ι] ↦ -σ (x i)) = bscCapacity α := by
  rw [noisyMutualInfo_neg, noisyMutualInfo_dictatorship]

/-- The constant $+1$ Boolean function carries zero noisy mutual information. -/
@[simp, grind =] theorem noisyMutualInfo_const_one (α : ℝ) :
    noisyMutualInfo α (fun _ : Ω[ι] ↦ 1) = 0 := by
  simp [noisyMutualInfo_def, show ((1 : ℝ) + 1) / 2 = 1 by norm_num]

/-- The constant $-1$ Boolean function carries zero noisy mutual information. -/
@[grind =] theorem noisyMutualInfo_const_neg_one (α : ℝ) :
    noisyMutualInfo α (fun _ : Ω[ι] ↦ -1) = 0 := by simp

/-- At pure-noise crossover probability $\alpha = 1/2$, $I_{1/2}(b) = 0$ for every $b$. -/
@[grind =] theorem noisyMutualInfo_half (b : Ω[ι] → ℝ) :
    noisyMutualInfo (1 / 2) b = 0 := by simp [noisyMutualInfo_def]

@[simp] lemma noisyMutualInfo_inv_two (b : Ω[ι] → ℝ) :
    noisyMutualInfo 2⁻¹ b = 0 := by
  simpa only [one_div] using noisyMutualInfo_half b

/-- **Unconditional Courtade–Kumar theorem at $\alpha = 1/2$** (pure noise). -/
theorem courtadeKumarConjectureAt_half : CourtadeKumarConjectureAt (1 / 2) := by
  intro n b _; rw [noisyMutualInfo_half, bscCapacity_half]

/-- At noiseless crossover probability $\alpha = 0$, every Boolean-valued function $b$ satisfies
$I_0(b) = H((1 + \mathbb{E}[b]) / 2)$. -/
theorem IsBoolValued.noisyMutualInfo_zero {b : Ω[ι] → ℝ} (hb : IsBoolValued b) :
    noisyMutualInfo 0 b = binaryEntropyBits ((1 + cubeExpect b) / 2) := by
  have hpt : ∀ y : Ω[ι], binaryEntropyBits ((1 + bscNoiseOp 0 b y) / 2) = 0 := fun y ↦ by
    rw [bscNoiseOp_zero_param]
    rcases hb y with h1 | hm1
    · rw [h1, show ((1 : ℝ) + 1) / 2 = 1 by norm_num, binaryEntropyBits_one]
    · rw [hm1, show ((1 : ℝ) + -1) / 2 = 0 by norm_num, binaryEntropyBits_zero]
  rw [noisyMutualInfo_def]; simp_rw [hpt, cubeExpect_const, sub_zero]

/-- **Unconditional Courtade–Kumar theorem at $\alpha = 0$** (noiseless channel). -/
theorem courtadeKumarConjectureAt_zero : CourtadeKumarConjectureAt 0 := by
  intro n b hb; rw [IsBoolValued.noisyMutualInfo_zero hb, bscCapacity_zero]
  exact binaryEntropyBits_le_one _

/-- **Unconditional Courtade–Kumar inequality for degree-$\le 1$ Boolean functions**: any
Boolean-valued function $b : (\iota \to \mathrm{Bool}) \to \{-1, 1\}$ of Walsh–Fourier degree at
most $1$ satisfies $I_\alpha(b) \le C_{\mathrm{BSC}}(\alpha)$. -/
theorem noisyMutualInfo_le_bscCapacity_of_hasFourierDegreeLE_one (α : ℝ) {b : Ω[ι] → ℝ}
    (hb : IsBoolValued b) (hdeg : HasFourierDegreeLE 1 b) :
    noisyMutualInfo α b ≤ bscCapacity α := by
  rcases isBoolValued_and_hasFourierDegreeLE_one_iff.mp ⟨hb, hdeg⟩ with rfl | rfl | ⟨i, rfl | rfl⟩
  · rw [noisyMutualInfo_const_one]; exact bscCapacity_nonneg α
  · rw [noisyMutualInfo_const_neg_one]; exact bscCapacity_nonneg α
  · rw [noisyMutualInfo_dictatorship]
  · rw [noisyMutualInfo_neg_dictatorship]

/-- **Unconditional Courtade–Kumar theorem in dimensions $|\iota| \le 1$**: when
$\mathrm{card}(\iota) \le 1$, every Boolean-valued function $b : (\iota \to \mathrm{Bool}) \to
\{-1, 1\}$ satisfies $I_\alpha(b) \le C_{\mathrm{BSC}}(\alpha)$ for all $\alpha \in \mathbb{R}$. -/
theorem noisyMutualInfo_le_bscCapacity_of_card_le_one (hcard : Fintype.card ι ≤ 1) (α : ℝ)
    {b : Ω[ι] → ℝ} (hb : IsBoolValued b) :
    noisyMutualInfo α b ≤ bscCapacity α :=
  noisyMutualInfo_le_bscCapacity_of_hasFourierDegreeLE_one α hb fun S hS ↦
    absurd (S.card_le_univ.trans hcard) (not_le_of_gt hS)

/-- **Sharpness of `IsBoolValued` in the Courtade–Kumar conjecture**: on `Fin 1 → Bool` at
$\alpha = 1/4$, the non-Boolean function $b(x) = 2\,\sigma(x_0)$ violates the Courtade–Kumar
upper bound, achieving $I_{1/4}(b) = 1 > C_{\mathrm{BSC}}(1/4)$. -/
theorem exists_not_isBoolValued_noisyMutualInfo_gt_bscCapacity :
    ∃ (b : Ω[Fin 1] → ℝ), ¬ IsBoolValued b ∧
      bscCapacity (1 / 4) < noisyMutualInfo (1 / 4) b := by
  let b : Ω[Fin 1] → ℝ := fun x ↦ 2 * σ (x 0)
  refine ⟨b, fun hb ↦ ?_, ?_⟩
  · rcases hb (fun _ ↦ false) with h1 | hm1 <;>
      [norm_num [b, boolSign_false] at h1; norm_num [b, boolSign_false] at hm1]
  · have hchar : b = fun x ↦ 2 * walshChar ({0} : Finset (Fin 1)) x := funext fun x ↦ by simp [b]
    have hexp : cubeExpect b = 0 := by rw [hchar, cubeExpect_smul, cubeExpect_walshChar]; simp
    have hop : ∀ y : Ω[Fin 1], bscNoiseOp (1 / 4) b y = σ (y 0) := fun y ↦ by
      rw [hchar, bscNoiseOp_smul, bscNoiseOp_walshChar, Finset.card_singleton, pow_one]
      dsimp only; rw [walshChar_singleton]; ring
    have hpt : ∀ y : Ω[Fin 1],
        binaryEntropyBits ((1 + bscNoiseOp (1 / 4) b y) / 2) = 0 := fun y ↦ by
      rw [hop y]; rcases boolSign_eq_one_or_neg_one (y 0) with h1 | hm1
      · rw [h1, show ((1 : ℝ) + 1) / 2 = 1 by norm_num, binaryEntropyBits_one]
      · rw [hm1, show ((1 : ℝ) + -1) / 2 = 0 by norm_num, binaryEntropyBits_zero]
    have hMI : noisyMutualInfo (1 / 4) b = 1 := by
      rw [noisyMutualInfo_def, hexp, show (1 + (0 : ℝ)) / 2 = 1 / 2 by norm_num,
        binaryEntropyBits_half]
      simp_rw [hpt, cubeExpect_const, sub_zero]
    rw [hMI, bscCapacity_def]
    linarith [binaryEntropyBits_pos (p := 1 / 4) (by norm_num) (by norm_num)]

/-- **Sharpness of Parseval's level-1 Fourier constraint for coordinate-wise mutual information**:
at $\alpha = 1/4$ and bias $\mu = 0$, the unconstrained parameters $(z_1, z_2) = (1, 1)$
(violating $z_1^2 + z_2^2 \le 1 - \mu^2$) satisfy
$g_{\mathrm{coord}}(1/2, 0, z_1) + g_{\mathrm{coord}}(1/2, 0, z_2) > C_{\mathrm{BSC}}(1/4)$. -/
theorem exists_coordMutualInfoAux_sum_gt_bscCapacity :
    ∃ (z₁ z₂ : ℝ),
      bscCapacity (1 / 4) <
        coordMutualInfoAux (1 - 2 * (1 / 4)) 0 z₁ +
          coordMutualInfoAux (1 - 2 * (1 / 4)) 0 z₂ := by
  refine ⟨1, 1, ?_⟩
  have hval : coordMutualInfoAux (1 - 2 * (1 / 4)) 0 1 = bscCapacity (1 / 4) := by
    rw [coordMutualInfoAux_def, coordCondEntropyAux_def, bscCapacity_def,
      show ((1 : ℝ) + 0) / 2 = 1 / 2 by norm_num,
      show (1 + 0 + (1 - 2 * (1 / 4 : ℝ)) * 1) / 2 = 1 - 1 / 4 by norm_num,
      show (1 + 0 - (1 - 2 * (1 / 4 : ℝ)) * 1) / 2 = 1 / 4 by norm_num,
      binaryEntropyBits_half, binaryEntropyBits_one_sub]
    ring
  linarith [bscCapacity_pos (α := 1 / 4) (by norm_num) (by norm_num) (by norm_num)]

end CourtadeKumarConjecture

end PaperLib.BooleanFunction
