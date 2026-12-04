module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Calculus.Deriv.Basic

import PaperLib.Analysis.BooleanFunction.SpectralCalculus
import PaperLib.Analysis.BooleanFunction.NoiseOperator
import PaperLib.Analysis.BooleanFunction.Hypercontractivity
import PaperLib.Analysis.BooleanFunction.Junta
import PaperLib.Analysis.BooleanFunction.Convolution
import PaperLib.Combinatorics.BooleanFunction.Sensitivity
import PaperLib.Computability.CommunicationComplexity.BooleanFourier
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Walsh-Fourier Analysis, Influence, Noise Stability, and Hypercontractivity on the Boolean Cube

This module develops O'Donnell's Fourier-Walsh calculus for real- and Boolean-valued functions on
the finite Boolean cube $\iota \to \mathrm{Bool}$ over an arbitrary finite index type $\iota$,
proved completely under standard Lean axioms.

## Main Definitions

* `Data.BoolWalshKleisliCount.cubeExpect`, `cubeInner`, `cubeVariance`, `cubeLpNorm`:
  uniform expectation, inner product, variance, and $L^p$ norms on $\iota \to \mathrm{Bool}$.
* `Data.BoolWalshKleisliCount.walshCharacter`, `walshCoeff`, `boolConvolution`:
  orthonormal Walsh characters $\chi_S(x) = \prod_{i \in S} (-1)^{x_i}$, Walsh-Fourier
  coefficients $\widehat{f}(S) = \langle f, \chi_S \rangle$, and XOR convolution $f * g$.
* `Data.BoolWalshKleisliCount.coordDeriv`, `coordInfluence`, `totalInfluence`:
  discrete coordinate derivatives $D_i f$, coordinate influences $\mathrm{Inf}_i[f]$, and total
  influence $\mathbf{I}[f]$.
* `Data.BoolWalshKleisliCount.pBiasedWeight`, `pBiasedExpect`, `pBiasedCoordInfluence`,
  `pBiasedTotalInfluence`: $p$-biased product measure, expectation, and influences for monotone
  Boolean functions.
* `Data.BoolWalshKleisliCount.noiseOperator`, `noiseStability`:
  the Bonami-Beckner $\rho$-correlated noise operator $T_\rho$ and noise stability
  $\mathrm{Stab}_\rho[f]$.
* `Data.BoolWalshKleisliCount.blrAcceptProb`:
  acceptance probability of the Blum-Luby-Rubinfeld (BLR) linearity test.

## Main Results

* `Data.BoolWalshKleisliCount.walsh_inversion`, `walsh_plancherel_parseval`,
  `walshCoeff_boolConvolution`, `walshCoeff_mul`: exact Walsh-Fourier inversion, Plancherel,
  Parseval, variance identity, and convolution-multiplication duality.
* `Data.BoolWalshKleisliCount.totalInfluence_eq_degreeWeightedWalsh`,
  `poincare_variance_le_totalInfluence`, `poincare_eq_iff_hasWalshDegLE_one`:
  spectral total influence formula and discrete Poincaré inequality with equality characterization.
* `Data.BoolWalshKleisliCount.hasDerivAt_pBiasedExpect`, `russo_margulis_monotone`:
  direct $p$-biased derivative identity and Russo-Margulis theorem
  $\frac{d}{dp}\mathbb{E}_p[f] = \mathbf{I}^{(p)}[f]$ for monotone $f : (\iota \to \mathrm{Bool})
  \to \mathrm{Bool}$.
* `Data.BoolWalshKleisliCount.noiseOperator_walshMultiplier`,
  `bonamiLemma_twoFour_hypercontractive`, `friedgut_juntaApprox_lowInfluence`:
  spectral diagonalization of $T_\rho$, Bonami's $(2, 4)$ hypercontractive inequality with
  degree-$d$ moment bounds, and Friedgut's junta theorem.
* `Data.BoolWalshKleisliCount.schwartzZippel_boolCube_support_card_ge`:
  Boolean Schwartz-Zippel / Alon-Füredi support lower bound
  $2^{|\iota| - d} \le |\{x \mid f(x) \ne 0\}|$ for nonzero degree-$\le d$ functions.
* `Data.BoolWalshKleisliCount.blrAcceptProb_eq_half_add_half_sum_cube`,
  `blr_linearity_soundness`: exact cubic spectral formula and soundness of the BLR linearity test.
-/

public section

noncomputable section

namespace Data.BoolWalshKleisliCount

open scoped BigOperators
open Finset

/-! ### Section 1: Boolean Cube Calculus, Walsh Characters, Parseval, and Convolution -/

section PointwiseWalsh

/-- Sign encoding of a Boolean value: `false ↦ 1` and `true ↦ -1`. -/
def boolSign (b : Bool) : ℝ := CommunicationComplexity.boolSign b
lemma boolSign_def (b : Bool) : boolSign b = if b then -1 else 1 :=
  CommunicationComplexity.boolSign_def b
@[simp, grind =] lemma boolSign_false : boolSign false = 1 :=
  CommunicationComplexity.boolSign_false
@[simp, grind =] lemma boolSign_true : boolSign true = -1 :=
  CommunicationComplexity.boolSign_true
@[simp, grind =] lemma boolSign_not (b : Bool) : boolSign (!b) = -boolSign b :=
  CommunicationComplexity.boolSign_not b
@[simp, grind =] lemma boolSign_mul_self (b : Bool) : boolSign b * boolSign b = 1 :=
  CommunicationComplexity.boolSign_mul_self b
@[simp, grind =] lemma boolSign_sq (b : Bool) : boolSign b ^ 2 = 1 :=
  CommunicationComplexity.boolSign_sq b
@[simp, grind =] lemma abs_boolSign (b : Bool) : |boolSign b| = 1 :=
  CommunicationComplexity.abs_boolSign b
lemma boolSign_bne (a b : Bool) : boolSign (a != b) = boolSign a * boolSign b :=
  CommunicationComplexity.boolSign_bne a b
lemma boolSign_eq_one_or_neg_one (b : Bool) : boolSign b = 1 ∨ boolSign b = -1 :=
  CommunicationComplexity.boolSign_eq_one_or_neg_one b

variable {ι : Type*}

/-- Walsh character $\chi_S(x) = \prod_{i \in S} (-1)^{x_i}$ on the Boolean cube. -/
def walshCharacter (S : Finset ι) (x : ι → Bool) : ℝ := BooleanFunction.walshChar S x

lemma walshCharacter_def (S : Finset ι) (x : ι → Bool) :
    walshCharacter S x = ∏ i ∈ S, boolSign (x i) :=
  BooleanFunction.walshChar_def S x

@[simp, grind =] lemma walshCharacter_empty (x : ι → Bool) :
    walshCharacter (∅ : Finset ι) x = 1 := BooleanFunction.walshChar_empty x
@[simp, grind =] lemma walshCharacter_singleton (i : ι) (x : ι → Bool) :
    walshCharacter {i} x = boolSign (x i) := by rw [walshCharacter_def, Finset.prod_singleton]
lemma walshCharacter_insert [DecidableEq ι] {i : ι} {S : Finset ι} (hi : i ∉ S)
    (x : ι → Bool) : walshCharacter (insert i S) x = boolSign (x i) * walshCharacter S x := by
  rw [walshCharacter_def, Finset.prod_insert hi, walshCharacter_def]
@[simp, grind =] lemma walshCharacter_mul_self (S : Finset ι) (x : ι → Bool) :
    walshCharacter S x * walshCharacter S x = 1 := BooleanFunction.walshChar_mul_self S x
@[simp, grind =] lemma walshCharacter_sq (S : Finset ι) (x : ι → Bool) :
    walshCharacter S x ^ 2 = 1 := BooleanFunction.walshChar_sq S x
@[simp, grind =] lemma abs_walshCharacter (S : Finset ι) (x : ι → Bool) :
    |walshCharacter S x| = 1 := BooleanFunction.abs_walshChar S x
lemma walshCharacter_eq_one_or_neg_one (S : Finset ι) (x : ι → Bool) :
    walshCharacter S x = 1 ∨ walshCharacter S x = -1 :=
  BooleanFunction.walshChar_eq_one_or_neg_one S x
lemma walshCharacter_symmDiff [DecidableEq ι] (S T : Finset ι) (x : ι → Bool) :
    walshCharacter (symmDiff S T) x = walshCharacter S x * walshCharacter T x :=
  BooleanFunction.walshChar_symmDiff S T x

/-- Coordinatewise XOR on the Boolean cube $\iota \to \mathrm{Bool}$. -/
def boolXor (x y : ι → Bool) : ι → Bool := BooleanFunction.boolXor x y
lemma boolXor_def (x y : ι → Bool) : boolXor x y = fun i ↦ (x i != y i) :=
  BooleanFunction.boolXor_def x y
@[simp, grind =] lemma boolXor_apply (x y : ι → Bool) (i : ι) :
    boolXor x y i = (x i != y i) := BooleanFunction.boolXor_apply x y i
lemma boolXor_comm (x y : ι → Bool) : boolXor x y = boolXor y x :=
  BooleanFunction.boolXor_comm x y
lemma boolXor_assoc (x y z : ι → Bool) :
    boolXor (boolXor x y) z = boolXor x (boolXor y z) := BooleanFunction.boolXor_assoc x y z
@[simp, grind =] lemma boolXor_self (x : ι → Bool) :
    boolXor x x = fun _ ↦ false := BooleanFunction.boolXor_self x
@[simp, grind =] lemma boolXor_cancel_left (x y : ι → Bool) :
    boolXor x (boolXor x y) = y := BooleanFunction.boolXor_cancel_left x y
@[simp, grind =] lemma boolXor_cancel_right (x y : ι → Bool) :
    boolXor (boolXor x y) y = x := BooleanFunction.boolXor_cancel_right x y
theorem walshCharacter_boolXor (S : Finset ι) (x y : ι → Bool) :
    walshCharacter S (boolXor x y) = walshCharacter S x * walshCharacter S y :=
  BooleanFunction.walshChar_boolXor S x y

/-- Predicate asserting that $f$ is $\{\pm 1\}$-valued on the Boolean cube. -/
def IsSignValued (f : (ι → Bool) → ℝ) : Prop := BooleanFunction.IsBoolValued f
lemma isSignValued_def (f : (ι → Bool) → ℝ) :
    IsSignValued f = ∀ x : ι → Bool, f x = 1 ∨ f x = -1 := BooleanFunction.isBoolValued_def f
@[simp, grind =] lemma isSignValued_iff {f : (ι → Bool) → ℝ} :
    IsSignValued f ↔ ∀ x : ι → Bool, f x = 1 ∨ f x = -1 := BooleanFunction.isBoolValued_iff
lemma IsSignValued.sq_eq_one {f : (ι → Bool) → ℝ} (hf : IsSignValued f) (x : ι → Bool) :
    f x ^ 2 = 1 := BooleanFunction.IsBoolValued.sq_eq_one hf x
lemma isSignValued_walshCharacter (S : Finset ι) : IsSignValued (walshCharacter S) :=
  fun x ↦ walshCharacter_eq_one_or_neg_one S x

/-- Predicate asserting that $f$ depends only on coordinates in $J \subseteq \iota$ ($J$-junta). -/
def DependsOnlyOn (J : Finset ι) (f : (ι → Bool) → ℝ) : Prop := BooleanFunction.DependsOnlyOn J f
lemma dependsOnlyOn_def (J : Finset ι) (f : (ι → Bool) → ℝ) :
    DependsOnlyOn J f = ∀ ⦃x y : ι → Bool⦄, (∀ i ∈ J, x i = y i) → f x = f y :=
  BooleanFunction.dependsOnlyOn_def J f
@[simp, grind =] lemma dependsOnlyOn_iff {J : Finset ι} {f : (ι → Bool) → ℝ} :
    DependsOnlyOn J f ↔ ∀ ⦃x y : ι → Bool⦄, (∀ i ∈ J, x i = y i) → f x = f y :=
  BooleanFunction.dependsOnlyOn_iff

/-- Flipping coordinate $i$ of a Boolean vector $x : \iota \to \mathrm{Bool}$. -/
def flipCoord [DecidableEq ι] (i : ι) (x : ι → Bool) : ι → Bool := BooleanFunction.flipCoord i x
lemma flipCoord_def [DecidableEq ι] (i : ι) (x : ι → Bool) :
    flipCoord i x = Function.update x i (!x i) := BooleanFunction.flipCoord_def i x
lemma flipCoord_apply [DecidableEq ι] (i : ι) (x : ι → Bool) (j : ι) :
    flipCoord i x j = if j = i then !x i else x j := BooleanFunction.flipCoord_apply i x j
@[simp, grind =] lemma flipCoord_same [DecidableEq ι] (i : ι) (x : ι → Bool) :
    flipCoord i x i = !x i := BooleanFunction.flipCoord_same i x
lemma flipCoord_of_ne [DecidableEq ι] {i j : ι} (x : ι → Bool) (h : j ≠ i) :
    flipCoord i x j = x j := BooleanFunction.flipCoord_of_ne x h
@[simp, grind =] lemma flipCoord_flipCoord [DecidableEq ι] (i : ι) (x : ι → Bool) :
    flipCoord i (flipCoord i x) = x := BooleanFunction.flipCoord_flipCoord i x

/-- Discrete $i$-th coordinate derivative
$D_i f(x) = \frac{1}{2}(f(x^{i \mapsto \mathrm{false}}) - f(x^{i \mapsto \mathrm{true}}))$. -/
def coordDeriv (i : ι) (f : (ι → Bool) → ℝ) (x : ι → Bool) : ℝ := BooleanFunction.coordDiff i f x
lemma coordDeriv_def (i : ι) (f : (ι → Bool) → ℝ) (x : ι → Bool) :
    coordDeriv i f x =
      by classical exact (f (Function.update x i false) - f (Function.update x i true)) / 2 :=
  BooleanFunction.coordDiff_def i f x
@[simp, grind =] lemma coordDeriv_apply [DecidableEq ι] (i : ι) (f : (ι → Bool) → ℝ)
    (x : ι → Bool) :
    coordDeriv i f x = (f (Function.update x i false) - f (Function.update x i true)) / 2 :=
  BooleanFunction.coordDiff_apply i f x

end PointwiseWalsh

section SpectralCalculus

variable {ι : Type*} [Fintype ι]

/-- Uniform expectation $\mathbb{E}_{x}[f(x)] = 2^{-|\iota|} \sum_{x} f(x)$ on the Boolean cube. -/
def cubeExpect (f : (ι → Bool) → ℝ) : ℝ := BooleanFunction.cubeExpect f
lemma cubeExpect_def [DecidableEq ι] (f : (ι → Bool) → ℝ) :
    cubeExpect f = (∑ x : ι → Bool, f x) / (2 : ℝ) ^ Fintype.card ι := by
  change BooleanFunction.cubeExpect f = _
  rw [BooleanFunction.cubeExpect_def]
  congr 1
  exact Finset.sum_congr (by ext x; simp) fun _ _ ↦ rfl
@[simp] lemma cubeExpect_const (c : ℝ) : cubeExpect (fun _ : ι → Bool ↦ c) = c :=
  BooleanFunction.cubeExpect_const c
@[simp, grind =] lemma cubeExpect_zero : cubeExpect (0 : (ι → Bool) → ℝ) = 0 :=
  BooleanFunction.cubeExpect_zero
lemma cubeExpect_add (f g : (ι → Bool) → ℝ) :
    cubeExpect (fun x ↦ f x + g x) = cubeExpect f + cubeExpect g :=
  BooleanFunction.cubeExpect_add f g
lemma cubeExpect_sub (f g : (ι → Bool) → ℝ) :
    cubeExpect (fun x ↦ f x - g x) = cubeExpect f - cubeExpect g :=
  BooleanFunction.cubeExpect_sub f g
lemma cubeExpect_smul (c : ℝ) (f : (ι → Bool) → ℝ) :
    cubeExpect (fun x ↦ c * f x) = c * cubeExpect f := BooleanFunction.cubeExpect_smul c f
lemma cubeExpect_neg (f : (ι → Bool) → ℝ) :
    cubeExpect (fun x ↦ -f x) = -cubeExpect f := BooleanFunction.cubeExpect_neg f
lemma cubeExpect_sum {α : Type*} (s : Finset α) (f : α → (ι → Bool) → ℝ) :
    cubeExpect (fun x ↦ ∑ a ∈ s, f a x) = ∑ a ∈ s, cubeExpect (f a) :=
  BooleanFunction.cubeExpect_sum s f
lemma cubeExpect_nonneg {f : (ι → Bool) → ℝ} (hf : ∀ x, 0 ≤ f x) : 0 ≤ cubeExpect f :=
  BooleanFunction.cubeExpect_nonneg hf
lemma cubeExpect_mono {f g : (ι → Bool) → ℝ} (hfg : ∀ x, f x ≤ g x) :
    cubeExpect f ≤ cubeExpect g := BooleanFunction.cubeExpect_mono hfg
lemma cubeExpect_eq_zero_iff_of_nonneg {f : (ι → Bool) → ℝ} (hf : ∀ x, 0 ≤ f x) :
    cubeExpect f = 0 ↔ ∀ x, f x = 0 := BooleanFunction.cubeExpect_eq_zero_iff_of_nonneg hf

/-- Normalized $L^2$ inner product $\langle f, g \rangle = \mathbb{E}_x[f(x) g(x)]$. -/
def cubeInner (f g : (ι → Bool) → ℝ) : ℝ := BooleanFunction.cubeInner f g
lemma cubeInner_def (f g : (ι → Bool) → ℝ) :
    cubeInner f g = cubeExpect (fun x ↦ f x * g x) := BooleanFunction.cubeInner_def f g
lemma cubeInner_comm (f g : (ι → Bool) → ℝ) : cubeInner f g = cubeInner g f :=
  BooleanFunction.cubeInner_comm f g
@[simp, grind =] lemma cubeInner_zero_left (g : (ι → Bool) → ℝ) : cubeInner 0 g = 0 :=
  BooleanFunction.cubeInner_zero_left g
@[simp, grind =] lemma cubeInner_zero_right (f : (ι → Bool) → ℝ) : cubeInner f 0 = 0 :=
  BooleanFunction.cubeInner_zero_right f
lemma cubeInner_add_left (f₁ f₂ g : (ι → Bool) → ℝ) :
    cubeInner (fun x ↦ f₁ x + f₂ x) g = cubeInner f₁ g + cubeInner f₂ g :=
  BooleanFunction.cubeInner_add_left f₁ f₂ g
lemma cubeInner_add_right (f g₁ g₂ : (ι → Bool) → ℝ) :
    cubeInner f (fun x ↦ g₁ x + g₂ x) = cubeInner f g₁ + cubeInner f g₂ :=
  BooleanFunction.cubeInner_add_right f g₁ g₂
lemma cubeInner_smul_left (c : ℝ) (f g : (ι → Bool) → ℝ) :
    cubeInner (fun x ↦ c * f x) g = c * cubeInner f g := BooleanFunction.cubeInner_smul_left c f g
lemma cubeInner_smul_right (c : ℝ) (f g : (ι → Bool) → ℝ) :
    cubeInner f (fun x ↦ c * g x) = c * cubeInner f g := BooleanFunction.cubeInner_smul_right c f g
lemma cubeInner_self_nonneg (f : (ι → Bool) → ℝ) : 0 ≤ cubeInner f f :=
  BooleanFunction.cubeInner_self_nonneg f
lemma abs_cubeInner_le (f g : (ι → Bool) → ℝ) :
    |cubeInner f g| ≤ Real.sqrt (cubeInner f f) * Real.sqrt (cubeInner g g) :=
  BooleanFunction.abs_cubeInner_le f g

/-- Variance $\mathrm{Var}[f] = \mathbb{E}_x[(f(x) - \mathbb{E}[f])^2]$ on the Boolean cube. -/
def cubeVariance (f : (ι → Bool) → ℝ) : ℝ := BooleanFunction.cubeVar f
lemma cubeVariance_def (f : (ι → Bool) → ℝ) :
    cubeVariance f = cubeExpect (fun x ↦ (f x - cubeExpect f) ^ 2) := BooleanFunction.cubeVar_def f
theorem cubeVariance_eq_sub (f : (ι → Bool) → ℝ) :
    cubeVariance f = cubeExpect (fun x ↦ f x ^ 2) - cubeExpect f ^ 2 :=
  BooleanFunction.cubeVar_eq_sub f
lemma cubeVariance_nonneg (f : (ι → Bool) → ℝ) : 0 ≤ cubeVariance f :=
  BooleanFunction.cubeVar_nonneg f
@[simp] lemma cubeVariance_const (c : ℝ) : cubeVariance (fun _ : ι → Bool ↦ c) = 0 :=
  BooleanFunction.cubeVar_const c
lemma cubeVariance_add_const (f : (ι → Bool) → ℝ) (c : ℝ) :
    cubeVariance (fun x ↦ f x + c) = cubeVariance f := BooleanFunction.cubeVar_add_const f c
lemma cubeVariance_smul (c : ℝ) (f : (ι → Bool) → ℝ) :
    cubeVariance (fun x ↦ c * f x) = c ^ 2 * cubeVariance f := BooleanFunction.cubeVar_smul c f

/-- Uniform $L^p$ norm $\|f\|_p = (\mathbb{E}_x[|f(x)|^p])^{1/p}$ on the Boolean cube. -/
def cubeLpNorm (p : ℝ) (f : (ι → Bool) → ℝ) : ℝ := BooleanFunction.cubeLpNorm p f
lemma cubeLpNorm_def (p : ℝ) (f : (ι → Bool) → ℝ) :
    cubeLpNorm p f = cubeExpect (fun x ↦ |f x| ^ p) ^ (1 / p) := BooleanFunction.cubeLpNorm_def p f
lemma cubeLpNorm_nonneg (p : ℝ) (f : (ι → Bool) → ℝ) : 0 ≤ cubeLpNorm p f :=
  BooleanFunction.cubeLpNorm_nonneg p f
lemma cubeLpNorm_zero {p : ℝ} (hp : 0 < p) : cubeLpNorm p (0 : (ι → Bool) → ℝ) = 0 :=
  BooleanFunction.cubeLpNorm_zero hp
lemma cubeLpNorm_const {p : ℝ} (hp : 0 < p) (c : ℝ) :
    cubeLpNorm p (fun _ : ι → Bool ↦ c) = |c| := BooleanFunction.cubeLpNorm_const hp c
lemma cubeLpNorm_smul {p : ℝ} (hp : 0 < p) (c : ℝ) (f : (ι → Bool) → ℝ) :
    cubeLpNorm p (fun x ↦ c * f x) = |c| * cubeLpNorm p f := BooleanFunction.cubeLpNorm_smul hp c f
lemma cubeLpNorm_two_sq (f : (ι → Bool) → ℝ) :
    cubeLpNorm 2 f ^ 2 = cubeExpect (fun x ↦ f x ^ 2) := BooleanFunction.cubeLpNorm_two_sq f
lemma cubeLpNorm_one (f : (ι → Bool) → ℝ) :
    cubeLpNorm 1 f = cubeExpect (fun x ↦ |f x|) := BooleanFunction.cubeLpNorm_one f
theorem cubeLpNorm_mono {p q : ℝ} (hp : 0 < p) (hpq : p ≤ q) (f : (ι → Bool) → ℝ) :
    cubeLpNorm p f ≤ cubeLpNorm q f := BooleanFunction.cubeLpNorm_mono hp hpq f
theorem cubeLpNorm_add_le {p : ℝ} (hp : 1 ≤ p) (f g : (ι → Bool) → ℝ) :
    cubeLpNorm p (f + g) ≤ cubeLpNorm p f + cubeLpNorm p g :=
      BooleanFunction.cubeLpNorm_add_le hp f g

theorem cubeExpect_walshCharacter (S : Finset ι) :
    cubeExpect (walshCharacter S) = if S.Nonempty then 0 else 1 :=
  BooleanFunction.cubeExpect_walshChar S
theorem cubeInner_walshCharacter [DecidableEq ι] (S T : Finset ι) :
    cubeInner (walshCharacter S) (walshCharacter T) = if S = T then 1 else 0 :=
  BooleanFunction.cubeInner_walshChar S T

/-- Walsh-Fourier coefficient $\widehat{f}(S) = \langle f, \chi_S \rangle$. -/
def walshCoeff (f : (ι → Bool) → ℝ) (S : Finset ι) : ℝ := BooleanFunction.fourierCoeff f S
lemma walshCoeff_def (f : (ι → Bool) → ℝ) (S : Finset ι) :
    walshCoeff f S = cubeInner f (walshCharacter S) := BooleanFunction.fourierCoeff_def f S
@[simp, grind =] lemma walshCoeff_zero (S : Finset ι) :
    walshCoeff (0 : (ι → Bool) → ℝ) S = 0 := BooleanFunction.fourierCoeff_zero S
lemma walshCoeff_const (c : ℝ) (S : Finset ι) :
    walshCoeff (fun _ : ι → Bool ↦ c) S = if S.Nonempty then 0 else c :=
  BooleanFunction.fourierCoeff_const c S
lemma walshCoeff_add (f g : (ι → Bool) → ℝ) (S : Finset ι) :
    walshCoeff (fun x ↦ f x + g x) S = walshCoeff f S + walshCoeff g S :=
  BooleanFunction.fourierCoeff_add f g S
lemma walshCoeff_sub (f g : (ι → Bool) → ℝ) (S : Finset ι) :
    walshCoeff (fun x ↦ f x - g x) S = walshCoeff f S - walshCoeff g S :=
  BooleanFunction.fourierCoeff_sub f g S
lemma walshCoeff_neg (f : (ι → Bool) → ℝ) (S : Finset ι) :
    walshCoeff (fun x ↦ -f x) S = -walshCoeff f S := BooleanFunction.fourierCoeff_neg f S
lemma walshCoeff_smul (c : ℝ) (f : (ι → Bool) → ℝ) (S : Finset ι) :
    walshCoeff (fun x ↦ c * f x) S = c * walshCoeff f S := BooleanFunction.fourierCoeff_smul c f S
lemma walshCoeff_sum {α : Type*} (s : Finset α) (f : α → (ι → Bool) → ℝ) (S : Finset ι) :
    walshCoeff (fun x ↦ ∑ a ∈ s, f a x) S = ∑ a ∈ s, walshCoeff (f a) S :=
  BooleanFunction.fourierCoeff_sum s f S
@[simp, grind =] lemma walshCoeff_walshCharacter [DecidableEq ι] (S T : Finset ι) :
    walshCoeff (walshCharacter S) T = if S = T then 1 else 0 :=
  BooleanFunction.fourierCoeff_walshChar S T
@[simp, grind =] lemma walshCoeff_empty (f : (ι → Bool) → ℝ) :
    walshCoeff f ∅ = cubeExpect f := BooleanFunction.fourierCoeff_empty f

/-- Exact Walsh-Fourier inversion on the Boolean cube. -/
theorem walsh_inversion (f : (ι → Bool) → ℝ) (x : ι → Bool) :
    f x = ∑ S : Finset ι, walshCoeff f S * walshCharacter S x :=
  BooleanFunction.fourier_inversion f x

/-- Plancherel, Parseval, and variance spectral identities for Walsh-Fourier expansions. -/
theorem walsh_plancherel_parseval (f g : (ι → Bool) → ℝ) :
    cubeInner f g = ∑ S : Finset ι, walshCoeff f S * walshCoeff g S ∧
    cubeExpect (fun x ↦ f x ^ 2) = ∑ S : Finset ι, walshCoeff f S ^ 2 ∧
    cubeVariance f =
      ∑ S ∈ Finset.univ.filter (fun S : Finset ι ↦ S.Nonempty), walshCoeff f S ^ 2 :=
  ⟨BooleanFunction.plancherel f g, BooleanFunction.parseval f,
    BooleanFunction.cubeVar_eq_sum_fourierCoeff_sq f⟩

theorem walsh_plancherel (f g : (ι → Bool) → ℝ) :
    cubeInner f g = ∑ S : Finset ι, walshCoeff f S * walshCoeff g S :=
  (walsh_plancherel_parseval f g).1
theorem walsh_parseval (f : (ι → Bool) → ℝ) :
    cubeExpect (fun x ↦ f x ^ 2) = ∑ S : Finset ι, walshCoeff f S ^ 2 :=
  (walsh_plancherel_parseval f f).2.1
theorem cubeVariance_eq_sum_walshCoeff_sq (f : (ι → Bool) → ℝ) :
    cubeVariance f =
      ∑ S ∈ Finset.univ.filter (fun S : Finset ι ↦ S.Nonempty), walshCoeff f S ^ 2 :=
  (walsh_plancherel_parseval f f).2.2

/-- Boolean cube convolution $(f * g)(x) = \mathbb{E}_z[f(z)\,g(x \oplus z)]$. -/
def boolConvolution (f g : (ι → Bool) → ℝ) (x : ι → Bool) : ℝ := BooleanFunction.cubeConv f g x
lemma boolConvolution_def (f g : (ι → Bool) → ℝ) (x : ι → Bool) :
    boolConvolution f g x = cubeExpect (fun z ↦ f z * g (boolXor x z)) :=
  BooleanFunction.cubeConv_def f g x
theorem boolConvolution_comm (f g : (ι → Bool) → ℝ) :
    boolConvolution f g = boolConvolution g f := BooleanFunction.cubeConv_comm f g
theorem boolConvolution_assoc (f g h : (ι → Bool) → ℝ) :
    boolConvolution (boolConvolution f g) h = boolConvolution f (boolConvolution g h) :=
  BooleanFunction.cubeConv_assoc f g h
theorem cubeExpect_boolConvolution (f g : (ι → Bool) → ℝ) :
    cubeExpect (boolConvolution f g) = cubeExpect f * cubeExpect g :=
  BooleanFunction.cubeExpect_cubeConv f g

/-- Convolution theorem: $\widehat{f * g}(S) = \widehat{f}(S)\,\widehat{g}(S)$. -/
theorem walshCoeff_boolConvolution (f g : (ι → Bool) → ℝ) (S : Finset ι) :
    walshCoeff (boolConvolution f g) S = walshCoeff f S * walshCoeff g S :=
  BooleanFunction.fourierCoeff_cubeConv f g S

/-- Pointwise multiplication dual:
$\widehat{f \cdot g}(S) = \sum_{T \subseteq \iota} \widehat{f}(T)\,\widehat{g}(S \triangle T)$. -/
theorem walshCoeff_mul [DecidableEq ι] (f g : (ι → Bool) → ℝ) (S : Finset ι) :
    walshCoeff (fun x ↦ f x * g x) S =
      ∑ T : Finset ι, walshCoeff f T * walshCoeff g (symmDiff S T) :=
  BooleanFunction.fourierCoeff_mul f g S

end SpectralCalculus

/-! ### Section 2: Discrete Derivatives, Coordinate/Total Influence, and Poincaré Inequality -/

section DerivativesAndInfluence

variable {ι : Type*} [Fintype ι]

/-- Predicate asserting that $f$ has Walsh-Fourier degree at most $d$. -/
def HasWalshDegLE (d : ℕ) (f : (ι → Bool) → ℝ) : Prop := BooleanFunction.HasFourierDegreeLE d f
lemma hasWalshDegLE_def (d : ℕ) (f : (ι → Bool) → ℝ) :
    HasWalshDegLE d f = ∀ S : Finset ι, d < S.card → walshCoeff f S = 0 :=
  BooleanFunction.hasFourierDegreeLE_def d f
@[simp, grind =] lemma hasWalshDegLE_iff {d : ℕ} {f : (ι → Bool) → ℝ} :
    HasWalshDegLE d f ↔ ∀ S : Finset ι, d < S.card → walshCoeff f S = 0 :=
  BooleanFunction.hasFourierDegreeLE_iff
lemma HasWalshDegLE.mono {d₁ d₂ : ℕ} {f : (ι → Bool) → ℝ}
    (hf : HasWalshDegLE d₁ f) (hd : d₁ ≤ d₂) : HasWalshDegLE d₂ f :=
  fun S hS ↦ hf S (lt_of_le_of_lt hd hS)
lemma HasWalshDegLE.add {d : ℕ} {f g : (ι → Bool) → ℝ}
    (hf : HasWalshDegLE d f) (hg : HasWalshDegLE d g) :
    HasWalshDegLE d (fun x ↦ f x + g x) := by
  rw [hasWalshDegLE_iff] at hf hg ⊢
  intro S hS; rw [walshCoeff_add, hf S hS, hg S hS, add_zero]
lemma HasWalshDegLE.smul {d : ℕ} {f : (ι → Bool) → ℝ}
    (hf : HasWalshDegLE d f) (c : ℝ) : HasWalshDegLE d (fun x ↦ c * f x) := by
  rw [hasWalshDegLE_iff] at hf ⊢
  intro S hS; rw [walshCoeff_smul, hf S hS, mul_zero]

lemma IsSignValued.cubeExpect_sq {f : (ι → Bool) → ℝ} (hf : IsSignValued f) :
    cubeExpect (fun x ↦ f x ^ 2) = 1 := BooleanFunction.IsBoolValued.cubeExpect_sq hf
lemma IsSignValued.cubeVariance_eq {f : (ι → Bool) → ℝ} (hf : IsSignValued f) :
    cubeVariance f = 1 - cubeExpect f ^ 2 := BooleanFunction.IsBoolValued.cubeVar_eq hf
theorem dependsOnlyOn_iff_walshCoeff_eq_zero {J : Finset ι} {f : (ι → Bool) → ℝ} :
    DependsOnlyOn J f ↔ ∀ S : Finset ι, ¬ S ⊆ J → walshCoeff f S = 0 :=
  BooleanFunction.dependsOnlyOn_iff_fourierCoeff_eq_zero

/-- Uniform disagreement probability $\Pr_x[f(x) \ne g(x)]$ on the Boolean cube. -/
def cubeDisagreeProb (f g : (ι → Bool) → ℝ) : ℝ := BooleanFunction.cubeDisagreeProb f g
lemma cubeDisagreeProb_def (f g : (ι → Bool) → ℝ) :
    cubeDisagreeProb f g = cubeExpect (fun x ↦ by classical exact if f x ≠ g x then 1 else 0) :=
  BooleanFunction.cubeDisagreeProb_def f g
@[simp, grind =] lemma cubeDisagreeProb_self (f : (ι → Bool) → ℝ) :
    cubeDisagreeProb f f = 0 := BooleanFunction.cubeDisagreeProb_self f
lemma cubeDisagreeProb_comm (f g : (ι → Bool) → ℝ) :
    cubeDisagreeProb f g = cubeDisagreeProb g f := BooleanFunction.cubeDisagreeProb_comm f g
lemma cubeDisagreeProb_nonneg (f g : (ι → Bool) → ℝ) : 0 ≤ cubeDisagreeProb f g :=
  BooleanFunction.cubeDisagreeProb_nonneg f g
lemma cubeDisagreeProb_le_one (f g : (ι → Bool) → ℝ) : cubeDisagreeProb f g ≤ 1 :=
  BooleanFunction.cubeDisagreeProb_le_one f g
lemma cubeDisagreeProb_eq_zero_iff {f g : (ι → Bool) → ℝ} :
    cubeDisagreeProb f g = 0 ↔ f = g := BooleanFunction.cubeDisagreeProb_eq_zero_iff
theorem IsSignValued.cubeDisagreeProb_eq_half_sub_half_mul_cubeInner
    {f g : (ι → Bool) → ℝ} (hf : IsSignValued f) (hg : IsSignValued g) :
    cubeDisagreeProb f g = (1 - cubeInner f g) / 2 :=
  BooleanFunction.IsBoolValued.cubeDisagreeProb_eq_half_sub_half_mul_cubeInner hf hg

theorem walshCoeff_coordDeriv [DecidableEq ι] (i : ι) (f : (ι → Bool) → ℝ) (S : Finset ι) :
    walshCoeff (coordDeriv i f) S = if i ∈ S then 0 else walshCoeff f (insert i S) :=
  BooleanFunction.fourierCoeff_coordDiff i f S

/-- Coordinate influence $\mathrm{Inf}_i[f] = \mathbb{E}_x[(D_i f(x))^2]$. -/
def coordInfluence (i : ι) (f : (ι → Bool) → ℝ) : ℝ := BooleanFunction.coordInf i f
lemma coordInfluence_def (i : ι) (f : (ι → Bool) → ℝ) :
    coordInfluence i f = cubeExpect (fun x ↦ coordDeriv i f x ^ 2) :=
  BooleanFunction.coordInf_def i f
lemma coordInfluence_nonneg (i : ι) (f : (ι → Bool) → ℝ) : 0 ≤ coordInfluence i f :=
  BooleanFunction.coordInf_nonneg i f
theorem coordInfluence_eq_sum_walshCoeff_sq [DecidableEq ι] (i : ι) (f : (ι → Bool) → ℝ) :
    coordInfluence i f =
      ∑ S ∈ Finset.univ.filter (fun S : Finset ι ↦ i ∈ S), walshCoeff f S ^ 2 :=
  BooleanFunction.coordInf_eq_sum_fourierCoeff_sq i f
theorem IsSignValued.coordInfluence_eq_cubeDisagreeProb_flipCoord [DecidableEq ι]
    {f : (ι → Bool) → ℝ} (hf : IsSignValued f) (i : ι) :
    coordInfluence i f = cubeDisagreeProb f (fun x ↦ f (flipCoord i x)) :=
  BooleanFunction.IsBoolValued.coordInf_eq_cubeDisagreeProb_flipCoord hf i

/-- Total influence $\mathbf{I}[f] = \sum_{i \in \iota} \mathrm{Inf}_i[f]$. -/
def totalInfluence (f : (ι → Bool) → ℝ) : ℝ := BooleanFunction.totalInf f
lemma totalInfluence_def (f : (ι → Bool) → ℝ) :
    totalInfluence f = ∑ i : ι, coordInfluence i f := BooleanFunction.totalInf_def f
lemma totalInfluence_nonneg (f : (ι → Bool) → ℝ) : 0 ≤ totalInfluence f :=
  BooleanFunction.totalInf_nonneg f

/-- Spectral formula for total influence:
$\mathbf{I}[f] = \sum_{S \subseteq \iota} |S|\,\widehat{f}(S)^2$. -/
theorem totalInfluence_eq_degreeWeightedWalsh (f : (ι → Bool) → ℝ) :
    totalInfluence f = ∑ S : Finset ι, (S.card : ℝ) * walshCoeff f S ^ 2 :=
  BooleanFunction.totalInf_eq_sum_card_mul_fourierCoeff_sq f

/-- Discrete Poincaré inequality: $\mathrm{Var}[f] \le \mathbf{I}[f]$. -/
theorem poincare_variance_le_totalInfluence (f : (ι → Bool) → ℝ) :
    cubeVariance f ≤ totalInfluence f := BooleanFunction.cubeVar_le_totalInf f

/-- Equality in the discrete Poincaré inequality holds iff $f$ has Walsh degree at most $1$. -/
theorem poincare_eq_iff_hasWalshDegLE_one (f : (ι → Bool) → ℝ) :
    cubeVariance f = totalInfluence f ↔ HasWalshDegLE 1 f :=
  BooleanFunction.cubeVar_eq_totalInf_iff_hasFourierDegreeLE_one f

end DerivativesAndInfluence

/-! ### Section 3: Direct Russo-Margulis Derivative for Monotone Boolean Functions -/

section RussoMargulis

variable {ι : Type*} [Fintype ι]

/-- Product-measure weight $\mu_p(x) = \prod_{i \in \iota} p^{x_i}(1 - p)^{1 - x_i}$ on the
Boolean cube. -/
def pBiasedWeight (p : ℝ) (x : ι → Bool) : ℝ := ∏ i : ι, if x i then p else 1 - p

lemma pBiasedWeight_def (p : ℝ) (x : ι → Bool) :
    pBiasedWeight p x = ∏ i : ι, if x i then p else 1 - p := by rfl

lemma pBiasedWeight_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (x : ι → Bool) :
    0 ≤ pBiasedWeight p x := by
  rw [pBiasedWeight_def]
  exact Finset.prod_nonneg fun i _ ↦ by cases x i <;> simp <;> linarith

lemma pBiasedWeight_half (x : ι → Bool) :
    pBiasedWeight (1 / 2) x = 1 / (2 : ℝ) ^ Fintype.card ι := by
  rw [pBiasedWeight_def]
  have hterm : ∀ i : ι, (if x i then (1 / 2 : ℝ) else 1 - 1 / 2) = 1 / 2 := fun i ↦ by
    cases x i <;> norm_num
  simp_rw [hterm, Finset.prod_const, Finset.card_univ, one_div, inv_pow]

variable [DecidableEq ι]

theorem sum_pBiasedWeight (p : ℝ) : ∑ x : ι → Bool, pBiasedWeight p x = 1 := by
  simp_rw [pBiasedWeight_def]
  rw [← Fintype.prod_sum (fun (_ : ι) (b : Bool) ↦ if b then p else 1 - p)]
  exact Finset.prod_eq_one fun _ _ ↦ by simp

/-- $p$-biased expectation $\mathbb{E}_p[g] = \sum_x \mu_p(x)\,g(x)$ on the Boolean cube. -/
def pBiasedExpect (p : ℝ) (g : (ι → Bool) → ℝ) : ℝ := ∑ x : ι → Bool, pBiasedWeight p x * g x

lemma pBiasedExpect_def (p : ℝ) (g : (ι → Bool) → ℝ) :
    pBiasedExpect p g = ∑ x : ι → Bool, pBiasedWeight p x * g x := by rfl

@[simp] lemma pBiasedExpect_const (p c : ℝ) : pBiasedExpect p (fun _ : ι → Bool ↦ c) = c := by
  rw [pBiasedExpect_def, ← Finset.sum_mul, sum_pBiasedWeight, one_mul]

lemma pBiasedExpect_add (p : ℝ) (f g : (ι → Bool) → ℝ) :
    pBiasedExpect p (fun x ↦ f x + g x) = pBiasedExpect p f + pBiasedExpect p g := by
  simp_rw [pBiasedExpect_def, mul_add, Finset.sum_add_distrib]

lemma pBiasedExpect_smul (p c : ℝ) (g : (ι → Bool) → ℝ) :
    pBiasedExpect p (fun x ↦ c * g x) = c * pBiasedExpect p g := by
  simp_rw [pBiasedExpect_def, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

lemma pBiasedExpect_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {g : (ι → Bool) → ℝ}
    (hg : ∀ x, 0 ≤ g x) : 0 ≤ pBiasedExpect p g :=
  Finset.sum_nonneg fun x _ ↦ mul_nonneg (pBiasedWeight_nonneg hp0 hp1 x) (hg x)

lemma pBiasedExpect_mono {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {f g : (ι → Bool) → ℝ}
    (hfg : ∀ x, f x ≤ g x) : pBiasedExpect p f ≤ pBiasedExpect p g :=
  Finset.sum_le_sum fun x _ ↦
    mul_le_mul_of_nonneg_left (hfg x) (pBiasedWeight_nonneg hp0 hp1 x)

lemma pBiasedExpect_half (g : (ι → Bool) → ℝ) : pBiasedExpect (1 / 2) g = cubeExpect g := by
  rw [pBiasedExpect_def, cubeExpect_def]
  simp_rw [pBiasedWeight_half, one_div]
  rw [← Finset.mul_sum, inv_mul_eq_div]

/-- $p$-biased coordinate influence
$\mathrm{Inf}_i^{(p)}[f] = \Pr_{x \sim \mu_p}[f(x^{i \mapsto \mathrm{false}}) \ne
f(x^{i \mapsto \mathrm{true}})]$. -/
def pBiasedCoordInfluence (p : ℝ) (i : ι) (f : (ι → Bool) → Bool) : ℝ :=
  pBiasedExpect p (fun x ↦ if f (Function.update x i false) ≠ f (Function.update x i true)
    then 1 else 0)

lemma pBiasedCoordInfluence_def (p : ℝ) (i : ι) (f : (ι → Bool) → Bool) :
    pBiasedCoordInfluence p i f =
      pBiasedExpect p (fun x ↦
        if f (Function.update x i false) ≠ f (Function.update x i true) then 1 else 0) := by rfl

lemma pBiasedCoordInfluence_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (i : ι)
    (f : (ι → Bool) → Bool) : 0 ≤ pBiasedCoordInfluence p i f :=
  pBiasedExpect_nonneg hp0 hp1 fun _ ↦ by split_ifs <;> norm_num

/-- $p$-biased total influence
$\mathbf{I}^{(p)}[f] = \sum_{i \in \iota} \mathrm{Inf}_i^{(p)}[f]$. -/
def pBiasedTotalInfluence (p : ℝ) (f : (ι → Bool) → Bool) : ℝ :=
  ∑ i : ι, pBiasedCoordInfluence p i f

lemma pBiasedTotalInfluence_def (p : ℝ) (f : (ι → Bool) → Bool) :
    pBiasedTotalInfluence p f = ∑ i : ι, pBiasedCoordInfluence p i f := by rfl

lemma pBiasedTotalInfluence_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (f : (ι → Bool) → Bool) : 0 ≤ pBiasedTotalInfluence p f :=
  Finset.sum_nonneg fun i _ ↦ pBiasedCoordInfluence_nonneg hp0 hp1 i f

private lemma hasDerivAt_pBiasedWeight (x : ι → Bool) (p : ℝ) :
    HasDerivAt (fun q ↦ pBiasedWeight q x)
      (∑ i : ι, (∏ j ∈ Finset.univ.erase i, if x j then p else 1 - p) *
        (if x i then (1 : ℝ) else -1)) p := by
  have hcoord : ∀ i ∈ (Finset.univ : Finset ι),
      HasDerivAt (fun q : ℝ ↦ if x i then q else 1 - q) (if x i then (1 : ℝ) else -1) p := by
    intro i _
    cases hxi : x i
    · simpa using (hasDerivAt_id' p).const_sub (1 : ℝ)
    · simpa using hasDerivAt_id' p
  simpa only [pBiasedWeight_def, smul_eq_mul] using HasDerivAt.fun_finsetProd hcoord

private lemma sum_erase_weight_eq_pBiasedExpect_diff (p : ℝ) (i : ι) (g : (ι → Bool) → ℝ) :
    ∑ x : ι → Bool, (∏ j ∈ Finset.univ.erase i, if x j then p else 1 - p) *
      (if x i then (1 : ℝ) else -1) * g x =
    pBiasedExpect p (fun x ↦ g (Function.update x i true) - g (Function.update x i false)) := by
  let w : (ι → Bool) → ℝ := fun x ↦ ∏ j ∈ Finset.univ.erase i, if x j then p else 1 - p
  have hw_flip : ∀ x : ι → Bool, w (flipCoord i x) = w x := fun x ↦
    Finset.prod_congr rfl fun j hj ↦ by rw [flipCoord_of_ne x (Finset.ne_of_mem_erase hj)]
  have hweight_eq : ∀ x : ι → Bool,
      pBiasedWeight p x = w x * (if x i then p else 1 - p) := fun x ↦ by
    rw [pBiasedWeight_def, ← Finset.prod_erase_mul _ _ (Finset.mem_univ i)]
  have hsplit : ∀ (F : (ι → Bool) → ℝ),
      ∑ x : ι → Bool, F x =
        ∑ x ∈ Finset.univ.filter (fun x : ι → Bool ↦ x i = true),
          (F x + F (flipCoord i x)) := by
    intro F
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun x : ι → Bool ↦ x i = true) F,
      Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_bij (fun x _ ↦ flipCoord i x) ?_ ?_ ?_ ?_
    · intro x hx
      rw [Finset.mem_filter] at hx ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [flipCoord_same]
      cases hxi : x i <;> simp_all
    · intro x₁ _ x₂ _ h
      have := congr_arg (flipCoord i) h
      simpa only [flipCoord_flipCoord] using this
    · intro y hy
      rw [Finset.mem_filter] at hy
      refine ⟨flipCoord i y, ?_, flipCoord_flipCoord i y⟩
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, by rw [flipCoord_same, hy.2]; simp⟩
    · intro x _
      rw [flipCoord_flipCoord]
  rw [hsplit (fun x ↦ w x * (if x i then (1 : ℝ) else -1) * g x), pBiasedExpect_def,
    hsplit (fun x ↦ pBiasedWeight p x *
      (g (Function.update x i true) - g (Function.update x i false)))]
  refine Finset.sum_congr rfl fun x hx ↦ ?_
  have hxt : x i = true := (Finset.mem_filter.mp hx).2
  have hft : flipCoord i x i = false := by rw [flipCoord_same, hxt]; rfl
  have hupd_t : Function.update x i true = x := by
    ext j; by_cases hj : j = i <;> simp [Function.update, hj, hxt]
  have hupd_f : Function.update x i false = flipCoord i x := by
    ext j; by_cases hj : j = i <;> simp [Function.update, flipCoord_apply, hj, hxt]
  have hupd_ft : Function.update (flipCoord i x) i true = x := by
    ext j; by_cases hj : j = i <;> simp [Function.update, flipCoord_apply, hj, hxt]
  have hupd_ff : Function.update (flipCoord i x) i false = flipCoord i x := by
    ext j; by_cases hj : j = i <;> simp [Function.update, flipCoord_apply, hj, hxt]
  rw [hweight_eq x, hweight_eq (flipCoord i x), hw_flip x, hxt, hft,
    hupd_t, hupd_f, hupd_ft, hupd_ff]
  simp only [↓reduceIte, Bool.false_eq_true]
  ring

/-- Direct derivative identity for the $p$-biased expectation of any real-valued function on the
Boolean cube. -/
theorem hasDerivAt_pBiasedExpect (g : (ι → Bool) → ℝ) (p : ℝ) :
    HasDerivAt (fun q ↦ pBiasedExpect q g)
      (∑ i : ι, pBiasedExpect p
        (fun x ↦ g (Function.update x i true) - g (Function.update x i false))) p := by
  have hsum : HasDerivAt (fun q ↦ ∑ x : ι → Bool, pBiasedWeight q x * g x)
      (∑ x : ι → Bool,
        (∑ i : ι, (∏ j ∈ Finset.univ.erase i, if x j then p else 1 - p) *
          (if x i then (1 : ℝ) else -1)) * g x) p :=
    HasDerivAt.fun_sum fun x _ ↦ (hasDerivAt_pBiasedWeight x p).mul_const (g x)
  have hrew :
      (∑ x : ι → Bool,
        (∑ i : ι, (∏ j ∈ Finset.univ.erase i, if x j then p else 1 - p) *
          (if x i then (1 : ℝ) else -1)) * g x) =
      ∑ i : ι, pBiasedExpect p
        (fun x ↦ g (Function.update x i true) - g (Function.update x i false)) := by
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ sum_erase_weight_eq_pBiasedExpect_diff p i g
  rw [hrew] at hsum
  simpa only [pBiasedExpect_def] using hsum

/-- **Russo-Margulis formula**: for any monotone Boolean function
$f : (\iota \to \mathrm{Bool}) \to \mathrm{Bool}$,
$\frac{d}{dp}\mathbb{E}_p[\mathbf{1}_f] = \mathbf{I}^{(p)}[f]$. -/
theorem russo_margulis_monotone {f : (ι → Bool) → Bool} (hf : Monotone f) (p : ℝ) :
    HasDerivAt (fun q ↦ pBiasedExpect q (fun x ↦ if f x then (1 : ℝ) else 0))
      (pBiasedTotalInfluence p f) p := by
  have h := hasDerivAt_pBiasedExpect (fun x ↦ if f x then (1 : ℝ) else 0) p
  have hEq :
      (∑ i : ι, pBiasedExpect p (fun x ↦
        (if f (Function.update x i true) then (1 : ℝ) else 0) -
          (if f (Function.update x i false) then (1 : ℝ) else 0))) =
      pBiasedTotalInfluence p f := by
    rw [pBiasedTotalInfluence_def]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [pBiasedCoordInfluence_def]
    congr 1; funext x
    have hle : f (Function.update x i false) ≤ f (Function.update x i true) := by
      apply hf; intro j
      by_cases hj : j = i
      · subst hj; simp
      · simp [hj]
    cases hf0 : f (Function.update x i false) <;> cases hf1 : f (Function.update x i true)
    · norm_num
    · norm_num
    · rw [hf0, hf1] at hle; exact absurd hle (by decide)
    · norm_num
  rwa [hEq] at h

/-- At $p = 1/2$, the $p$-biased coordinate influence of a Boolean function $f$ coincides with the
spectral coordinate influence of its $\{\pm 1\}$-encoding $\sigma \circ f$. -/
theorem pBiasedCoordInfluence_half_eq_coordInfluence (i : ι) (f : (ι → Bool) → Bool) :
    pBiasedCoordInfluence (1 / 2) i f = coordInfluence i (fun x ↦ boolSign (f x)) := by
  rw [pBiasedCoordInfluence_def, pBiasedExpect_half, coordInfluence_def]
  congr 1; funext x; rw [coordDeriv_apply]
  cases f (Function.update x i false) <;> cases f (Function.update x i true) <;> norm_num

theorem pBiasedTotalInfluence_half_eq_totalInfluence (f : (ι → Bool) → Bool) :
    pBiasedTotalInfluence (1 / 2) f = totalInfluence (fun x ↦ boolSign (f x)) := by
  rw [pBiasedTotalInfluence_def, totalInfluence_def]
  exact Finset.sum_congr rfl fun i _ ↦ pBiasedCoordInfluence_half_eq_coordInfluence i f

end RussoMargulis

/-! ### Section 4: Noise Operator, Noise Stability, Bonami Hypercontractivity, and Friedgut Junta -/

section NoiseAndHypercontractivity

variable {ι : Type*} [Fintype ι]

/-- Bonami-Beckner noise operator $T_\rho f(x) = \sum_S \rho^{|S|} \widehat{f}(S)\,\chi_S(x)$. -/
def noiseOperator (ρ : ℝ) (f : (ι → Bool) → ℝ) (x : ι → Bool) : ℝ :=
  BooleanFunction.noiseOp ρ f x
lemma noiseOperator_def (ρ : ℝ) (f : (ι → Bool) → ℝ) (x : ι → Bool) :
    noiseOperator ρ f x = ∑ S : Finset ι, ρ ^ S.card * walshCoeff f S * walshCharacter S x :=
  BooleanFunction.noiseOp_def ρ f x

/-- Spectral multiplier identity $\widehat{T_\rho f}(S) = \rho^{|S|}\,\widehat{f}(S)$. -/
theorem noiseOperator_walshMultiplier (ρ : ℝ) (f : (ι → Bool) → ℝ) (S : Finset ι) :
    walshCoeff (noiseOperator ρ f) S = ρ ^ S.card * walshCoeff f S :=
  BooleanFunction.fourierCoeff_noiseOp ρ f S

@[simp, grind =] theorem noiseOperator_walshCharacter (ρ : ℝ) (S : Finset ι) :
    noiseOperator ρ (walshCharacter S) = fun x ↦ ρ ^ S.card * walshCharacter S x :=
  BooleanFunction.noiseOp_walshChar ρ S
@[simp, grind =] theorem noiseOperator_one (f : (ι → Bool) → ℝ) :
    noiseOperator 1 f = f := BooleanFunction.noiseOp_one f
@[simp, grind =] theorem noiseOperator_zero (f : (ι → Bool) → ℝ) :
    noiseOperator 0 f = fun _ ↦ cubeExpect f := BooleanFunction.noiseOp_zero_param f
theorem noiseOperator_semigroup (ρ₁ ρ₂ : ℝ) (f : (ι → Bool) → ℝ) :
    noiseOperator ρ₁ (noiseOperator ρ₂ f) = noiseOperator (ρ₁ * ρ₂) f :=
  BooleanFunction.noiseOp_noiseOp ρ₁ ρ₂ f
theorem cubeInner_noiseOperator_left (ρ : ℝ) (f g : (ι → Bool) → ℝ) :
    cubeInner (noiseOperator ρ f) g = cubeInner f (noiseOperator ρ g) :=
  BooleanFunction.cubeInner_noiseOp_left ρ f g
theorem cubeLpNorm_noiseOperator_le {p ρ : ℝ} (hp : 1 ≤ p) (hρ : |ρ| ≤ 1)
    (f : (ι → Bool) → ℝ) : cubeLpNorm p (noiseOperator ρ f) ≤ cubeLpNorm p f :=
  BooleanFunction.cubeLpNorm_noiseOp_le hp hρ f

/-- Noise stability $\mathrm{Stab}_\rho[f] = \langle f, T_\rho f \rangle$. -/
def noiseStability (ρ : ℝ) (f : (ι → Bool) → ℝ) : ℝ := BooleanFunction.noiseStab ρ f
lemma noiseStability_def (ρ : ℝ) (f : (ι → Bool) → ℝ) :
    noiseStability ρ f = cubeInner f (noiseOperator ρ f) := BooleanFunction.noiseStab_def ρ f
theorem noiseStability_eq_sum_walshCoeff_sq (ρ : ℝ) (f : (ι → Bool) → ℝ) :
    noiseStability ρ f = ∑ S : Finset ι, ρ ^ S.card * walshCoeff f S ^ 2 :=
  BooleanFunction.noiseStab_eq_sum_fourierCoeff_sq ρ f
@[simp, grind =] theorem noiseStability_one (f : (ι → Bool) → ℝ) :
    noiseStability 1 f = cubeExpect (fun x ↦ f x ^ 2) := BooleanFunction.noiseStab_one f
@[simp, grind =] theorem noiseStability_zero (f : (ι → Bool) → ℝ) :
    noiseStability 0 f = cubeExpect f ^ 2 := BooleanFunction.noiseStab_zero f
theorem hasDerivAt_noiseStability_one (f : (ι → Bool) → ℝ) :
    HasDerivAt (fun ρ ↦ noiseStability ρ f) (totalInfluence f) 1 :=
  BooleanFunction.hasDerivAt_noiseStab_one f

/-- General $(p, q)$ Bonami-Beckner hypercontractivity inequality. -/
theorem bonamiBeckner_hypercontractive {p q ρ : ℝ} (hp1 : 1 < p) (hp2 : p ≤ 2) (hq : 2 ≤ q)
    (hρ : |ρ| ≤ Real.sqrt ((p - 1) / (q - 1))) (f : (ι → Bool) → ℝ) :
    cubeLpNorm q (noiseOperator ρ f) ≤ cubeLpNorm p f :=
  BooleanFunction.cubeLpNorm_noiseOp_bonami_beckner hp1 hp2 hq hρ f

/-- **Bonami's $(2, 4)$ hypercontractive inequality**:
$\|T_{1/\sqrt{3}} f\|_4 \le \|f\|_2$. -/
theorem bonamiLemma_twoFour_hypercontractive (f : (ι → Bool) → ℝ) :
    cubeLpNorm 4 (noiseOperator (1 / Real.sqrt 3) f) ≤ cubeLpNorm 2 f := by
  refine BooleanFunction.cubeLpNorm_noiseOp_le_two (q := 4) (by norm_num) ?_ f
  have hpos : 0 ≤ 1 / Real.sqrt 3 := by positivity
  rw [abs_of_nonneg hpos]
  norm_num

/-- Sharp degree-$d$ $(2, 4)$ moment bound $\|f\|_4 \le 3^{d/2} \|f\|_2$. -/
theorem HasWalshDegLE.cubeLpNorm_four_le_three_pow_half {d : ℕ} {f : (ι → Bool) → ℝ}
    (hf : HasWalshDegLE d f) :
    cubeLpNorm 4 f ≤ (3 : ℝ) ^ ((d : ℝ) / 2) * cubeLpNorm 2 f :=
  BooleanFunction.HasFourierDegreeLE.cubeLpNorm_four_le_two hf

/-- Degree-$d$ $(2, 4)$ moment bound $\|f\|_4 \le 9^{d/2} \|f\|_2$. -/
theorem HasWalshDegLE.cubeLpNorm_four_le_nine_pow_half {d : ℕ} {f : (ι → Bool) → ℝ}
    (hf : HasWalshDegLE d f) :
    cubeLpNorm 4 f ≤ (9 : ℝ) ^ ((d : ℝ) / 2) * cubeLpNorm 2 f := by
  have h3 := hf.cubeLpNorm_four_le_three_pow_half
  have hpow : (3 : ℝ) ^ ((d : ℝ) / 2) ≤ (9 : ℝ) ^ ((d : ℝ) / 2) :=
    Real.rpow_le_rpow (by norm_num) (by norm_num) (by positivity)
  exact h3.trans (mul_le_mul_of_nonneg_right hpow (cubeLpNorm_nonneg 2 f))

/-- Degree-$d$ fourth-moment inequality $\mathbb{E}[f^4] \le 9^d (\mathbb{E}[f^2])^2$. -/
theorem HasWalshDegLE.cubeExpect_pow_four_le_nine_pow {d : ℕ} {f : (ι → Bool) → ℝ}
    (hf : HasWalshDegLE d f) :
    cubeExpect (fun x ↦ f x ^ 4) ≤ (9 : ℝ) ^ d * cubeExpect (fun x ↦ f x ^ 2) ^ 2 :=
  BooleanFunction.HasFourierDegreeLE.cubeExpect_pow_four_le hf

/-- **Friedgut's Junta Theorem**: every $\{\pm 1\}$-valued function $f$ on the Boolean cube can be
$\varepsilon$-approximated in disagreement probability (and $4\varepsilon$ in $L^2$) by a
$\{\pm 1\}$-valued $J$-junta with
$|J| \le (4\,\mathbf{I}[f](\mathbf{I}[f] + 1)^2 / \varepsilon^2)\,9^{2\mathbf{I}[f]/\varepsilon}$.
-/
theorem friedgut_juntaApprox_lowInfluence {f : (ι → Bool) → ℝ} (hf : IsSignValued f)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (J : Finset ι) (g : (ι → Bool) → ℝ),
      IsSignValued g ∧ DependsOnlyOn J g ∧ cubeDisagreeProb f g ≤ ε ∧
      cubeExpect (fun x ↦ (f x - g x) ^ 2) ≤ 4 * ε ∧
      (J.card : ℝ) ≤
        (4 * totalInfluence f * (totalInfluence f + 1) ^ 2 / ε ^ 2) *
          (9 : ℝ) ^ (2 * totalInfluence f / ε) :=
  BooleanFunction.friedgut_junta hf hε

end NoiseAndHypercontractivity

/-! ### Section 5: Boolean Schwartz-Zippel / Alon-Füredi Support Lower Bound -/

section BooleanSchwartzZippel

private lemma walshCoeff_cons_slices {n : ℕ} (f : (Fin (n + 1) → Bool) → ℝ)
    (T : Finset (Fin n)) :
    let f₀ : (Fin n → Bool) → ℝ := fun y ↦ f (Fin.cons false y)
    let f₁ : (Fin n → Bool) → ℝ := fun y ↦ f (Fin.cons true y)
    let T' : Finset (Fin (n + 1)) := T.map ⟨Fin.succ, Fin.succ_injective n⟩
    walshCoeff (fun y ↦ (f₀ y + f₁ y) / 2) T = walshCoeff f T' ∧
    walshCoeff (fun y ↦ (f₀ y - f₁ y) / 2) T = walshCoeff f (insert 0 T') := by
  intro f₀ f₁ T'
  have hsplit : ∀ (h : (Fin (n + 1) → Bool) → ℝ),
      cubeExpect h =
        (cubeExpect (fun y ↦ h (Fin.cons false y)) +
          cubeExpect (fun y ↦ h (Fin.cons true y))) / 2 := by
    intro h
    rw [cubeExpect_def, cubeExpect_def, cubeExpect_def]
    simp only [Fintype.card_fin]
    have hsum : (∑ x : Fin (n + 1) → Bool, h x) =
        (∑ y : Fin n → Bool, h (Fin.cons false y)) +
        (∑ y : Fin n → Bool, h (Fin.cons true y)) := by
      let e : (Bool × (Fin n → Bool)) ≃ (Fin (n + 1) → Bool) :=
        { toFun := fun p ↦ Fin.cons p.1 p.2
          invFun := fun x ↦ (x 0, Fin.tail x)
          left_inv := fun ⟨b, y⟩ ↦ by ext <;> simp
          right_inv := fun x ↦ Fin.cons_self_tail x }
      rw [← Equiv.sum_comp e, Fintype.sum_prod_type, Fintype.sum_bool]
      exact add_comm _ _
    rw [hsum, pow_succ]
    ring
  have hchi0 : ∀ (b : Bool) (y : Fin n → Bool),
      walshCharacter T' (Fin.cons b y) = walshCharacter T y := fun b y ↦ by
    rw [walshCharacter_def, walshCharacter_def, Finset.prod_map]
    exact Finset.prod_congr rfl fun i _ ↦ by simp
  have h0not : (0 : Fin (n + 1)) ∉ T' := by
    intro hmem
    rcases Finset.mem_map.mp hmem with ⟨i, _, hi⟩
    exact Fin.succ_ne_zero i hi
  have hchi1 : ∀ (b : Bool) (y : Fin n → Bool),
      walshCharacter (insert 0 T') (Fin.cons b y) = boolSign b * walshCharacter T y := fun b y ↦ by
    rw [walshCharacter_insert h0not, Fin.cons_zero, hchi0]
  constructor
  · rw [walshCoeff_def, cubeInner_def, walshCoeff_def, cubeInner_def, hsplit]
    simp_rw [hchi0]
    rw [div_eq_mul_inv, mul_comm, ← cubeExpect_add, ← cubeExpect_smul]
    congr 1; funext y; simp only [f₀, f₁]; ring
  · rw [walshCoeff_def, cubeInner_def, walshCoeff_def, cubeInner_def, hsplit]
    simp_rw [hchi1, boolSign_false, boolSign_true, one_mul, neg_mul, one_mul]
    rw [div_eq_mul_inv, mul_comm, ← cubeExpect_add, ← cubeExpect_smul]
    congr 1; funext y; simp only [f₀, f₁]; ring

/-- Number of nonzero points $|\{x \in \mathrm{Bool}^\iota \mid f(x) \ne 0\}|$ of $f$. -/
def nonZeroSupportCard {ι : Type*} [Fintype ι] (f : (ι → Bool) → ℝ) : ℕ := by
  classical exact (Finset.univ.filter (fun x : ι → Bool ↦ f x ≠ 0)).card

lemma nonZeroSupportCard_def {ι : Type*} [Fintype ι] [DecidableEq ι] (f : (ι → Bool) → ℝ) :
    nonZeroSupportCard f =
      by classical exact (Finset.univ.filter (fun x : ι → Bool ↦ f x ≠ 0)).card := by
  unfold nonZeroSupportCard; congr 1; ext x; simp

private lemma schwartzZippel_boolCube_fin :
    ∀ (n d : ℕ) (f : (Fin n → Bool) → ℝ),
      HasWalshDegLE d f → (∃ x, f x ≠ 0) → 2 ^ (n - d) ≤ nonZeroSupportCard f
  | 0, d, f, _, ⟨x, hx⟩ => by
    classical
    rw [nonZeroSupportCard_def]
    simpa using Finset.one_le_card.mpr ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩⟩
  | n + 1, d, f, hdeg, ⟨x₀, hx₀⟩ => by
    classical
    let f₀ : (Fin n → Bool) → ℝ := fun y ↦ f (Fin.cons false y)
    let f₁ : (Fin n → Bool) → ℝ := fun y ↦ f (Fin.cons true y)
    let g : (Fin n → Bool) → ℝ := fun y ↦ (f₀ y + f₁ y) / 2
    let h : (Fin n → Bool) → ℝ := fun y ↦ (f₀ y - f₁ y) / 2
    have hcard_split :
        nonZeroSupportCard f = nonZeroSupportCard f₀ + nonZeroSupportCard f₁ := by
      rw [nonZeroSupportCard_def, nonZeroSupportCard_def, nonZeroSupportCard_def]
      let e : (Bool × (Fin n → Bool)) ≃ (Fin (n + 1) → Bool) :=
        { toFun := fun p ↦ Fin.cons p.1 p.2
          invFun := fun x ↦ (x 0, Fin.tail x)
          left_inv := fun ⟨b, y⟩ ↦ by ext <;> simp
          right_inv := fun x ↦ Fin.cons_self_tail x }
      have hcard_e :
          (Finset.univ.filter (fun x : Fin (n + 1) → Bool ↦ f x ≠ 0)).card =
          (Finset.univ.filter (fun p : Bool × (Fin n → Bool) ↦ f (e p) ≠ 0)).card := by
        refine Finset.card_bij (fun x _ ↦ e.symm x) ?_ (fun _ _ _ _ h ↦ e.symm.injective h) ?_
        · intro x hx; rw [Finset.mem_filter] at hx ⊢
          exact ⟨Finset.mem_univ _, by simpa using hx.2⟩
        · intro p hp; rw [Finset.mem_filter] at hp
          exact ⟨e p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp.2⟩, e.symm_apply_apply p⟩
      have hdisj : Disjoint
          (Finset.univ.filter (fun p : Bool × (Fin n → Bool) ↦ f (e p) ≠ 0 ∧ p.1 = false))
          (Finset.univ.filter (fun p : Bool × (Fin n → Bool) ↦ f (e p) ≠ 0 ∧ p.1 = true)) := by
        rw [Finset.disjoint_filter]
        intro p _ h1 h2; rw [h1.2] at h2; exact Bool.false_ne_true h2.2
      have hunion :
          Finset.univ.filter (fun p : Bool × (Fin n → Bool) ↦ f (e p) ≠ 0) =
          (Finset.univ.filter (fun p : Bool × (Fin n → Bool) ↦ f (e p) ≠ 0 ∧ p.1 = false)) ∪
          (Finset.univ.filter (fun p : Bool × (Fin n → Bool) ↦ f (e p) ≠ 0 ∧ p.1 = true)) := by
        ext ⟨b, y⟩; cases b <;> simp
      have hfiber : ∀ b : Bool,
          (Finset.univ.filter (fun p : Bool × (Fin n → Bool) ↦ f (e p) ≠ 0 ∧ p.1 = b)).card =
          (Finset.univ.filter (fun y : Fin n → Bool ↦ f (Fin.cons b y) ≠ 0)).card := fun b ↦ by
        refine Finset.card_bij (fun p _ ↦ p.2) ?_ ?_ ?_
        · intro ⟨b', y⟩ hp; rw [Finset.mem_filter] at hp ⊢
          rcases hp.2 with ⟨hfne, rfl⟩; exact ⟨Finset.mem_univ _, hfne⟩
        · intro ⟨_, _⟩ hp₁ ⟨_, _⟩ hp₂ hy
          ext
          · exact (Finset.mem_filter.mp hp₁).2.2.trans (Finset.mem_filter.mp hp₂).2.2.symm
          · exact congr_fun hy _
        · intro y hy; rw [Finset.mem_filter] at hy
          exact ⟨(b, y), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨hy.2, rfl⟩⟩, rfl⟩
      rw [hcard_e, hunion, Finset.card_union_of_disjoint hdisj, hfiber false, hfiber true]
    have hdeg_g : HasWalshDegLE d g := by
      rw [hasWalshDegLE_iff] at hdeg ⊢
      intro T hT
      rw [(walshCoeff_cons_slices f T).1]
      exact hdeg _ (by simpa using hT)
    have h0not : ∀ T : Finset (Fin n),
        (0 : Fin (n + 1)) ∉ T.map ⟨Fin.succ, Fin.succ_injective n⟩ := fun T hmem ↦ by
      rcases Finset.mem_map.mp hmem with ⟨i, _, hi⟩
      exact Fin.succ_ne_zero i hi
    have hdeg_h_zero : d = 0 → ∀ y, h y = 0 := by
      intro hd y
      rw [walsh_inversion h y]
      refine Finset.sum_eq_zero fun T _ ↦ ?_
      rw [(walshCoeff_cons_slices f T).2]
      have hcard : d < (insert 0 (T.map ⟨Fin.succ, Fin.succ_injective n⟩)).card := by
        rw [Finset.card_insert_of_notMem (h0not T), Finset.card_map, hd]
        exact Nat.succ_pos _
      rw [(hasWalshDegLE_iff.mp hdeg) _ hcard, zero_mul]
    have hdeg_h : 1 ≤ d → HasWalshDegLE (d - 1) h := by
      intro hd1
      rw [hasWalshDegLE_iff] at hdeg ⊢
      intro T hT
      rw [(walshCoeff_cons_slices f T).2]
      apply hdeg
      rw [Finset.card_insert_of_notMem (h0not T), Finset.card_map]
      omega
    by_cases hh : ∃ y : Fin n → Bool, h y ≠ 0
    · have hd1 : 1 ≤ d := by
        by_contra hd0
        rcases hh with ⟨y, hy⟩
        exact hy (hdeg_h_zero (by omega) y)
      have ih := schwartzZippel_boolCube_fin n (d - 1) h (hdeg_h hd1) hh
      have hcard_le : nonZeroSupportCard h ≤ nonZeroSupportCard f₀ + nonZeroSupportCard f₁ := by
        rw [nonZeroSupportCard_def, nonZeroSupportCard_def, nonZeroSupportCard_def]
        refine (Finset.card_le_card ?_).trans (Finset.card_union_le _ _)
        intro y hy
        rw [Finset.mem_filter] at hy
        rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
        by_contra hboth
        push Not at hboth
        have h0 : f₀ y = 0 := hboth.1 (Finset.mem_univ y)
        have h1 : f₁ y = 0 := hboth.2 (Finset.mem_univ y)
        exact hy.2 (by simp [h, h0, h1])
      have hexp : n + 1 - d = n - (d - 1) := by omega
      rw [hcard_split, hexp]
      exact ih.trans hcard_le
    · push Not at hh
      have hf01 : f₀ = f₁ := funext fun y ↦ by have hy := hh y; dsimp only [h] at hy; linarith
      have hfg : f₀ = g := funext fun y ↦ by dsimp only [g]; rw [hf01]; ring
      have hf0_ne : ∃ y : Fin n → Bool, f₀ y ≠ 0 := by
        refine ⟨Fin.tail x₀, ?_⟩
        cases hx0 : x₀ 0
        · have hxcons : Fin.cons false (Fin.tail x₀) = x₀ := by
            rw [← hx0]; exact Fin.cons_self_tail x₀
          simpa only [f₀, hxcons] using hx₀
        · have hxcons : Fin.cons true (Fin.tail x₀) = x₀ := by
            rw [← hx0]; exact Fin.cons_self_tail x₀
          rw [hf01]
          simpa only [f₁, hxcons] using hx₀
      have ih0 := schwartzZippel_boolCube_fin n d f₀ (hfg ▸ hdeg_g) hf0_ne
      rw [hcard_split, ← hf01]
      have hpow_le : 2 ^ (n + 1 - d) ≤ 2 ^ (n - d) + 2 ^ (n - d) := by
        by_cases hdn : d ≤ n
        · have hexp : n + 1 - d = n - d + 1 := by omega
          rw [hexp, pow_succ, mul_two]
        · have h1 : n + 1 - d = 0 := by omega
          have h2 : n - d = 0 := by omega
          rw [h1, h2]; norm_num
      exact hpow_le.trans (Nat.add_le_add ih0 ih0)

/-- **Boolean Schwartz-Zippel / Alon-Füredi support lower bound**: any nonzero real-valued
function $f : (\iota \to \mathrm{Bool}) \to \mathbb{R}$ of Walsh-Fourier degree at most $d$ is
nonzero on at least $2^{|\iota| - d}$ points of the Boolean cube. -/
theorem schwartzZippel_boolCube_support_card_ge {ι : Type*} [Fintype ι] {d : ℕ}
    {f : (ι → Bool) → ℝ} (hf : HasWalshDegLE d f) (hne : ∃ x : ι → Bool, f x ≠ 0) :
    2 ^ (Fintype.card ι - d) ≤ nonZeroSupportCard f := by
  classical
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  let eCube : (Fin (Fintype.card ι) → Bool) ≃ (ι → Bool) :=
    { toFun := fun y i ↦ y (e i)
      invFun := fun x k ↦ x (e.symm k)
      left_inv := fun y ↦ by funext k; simp
      right_inv := fun x ↦ by funext i; simp }
  let g : (Fin (Fintype.card ι) → Bool) → ℝ := fun y ↦ f (eCube y)
  have hg_deg : HasWalshDegLE d g := by
    rw [hasWalshDegLE_iff] at hf ⊢
    intro S hS
    let S' : Finset ι := S.map e.symm.toEmbedding
    have hcoeff : walshCoeff g S = walshCoeff f S' := by
      rw [walshCoeff_def, cubeInner_def, cubeExpect_def,
        walshCoeff_def, cubeInner_def, cubeExpect_def]
      simp only [Fintype.card_fin]
      congr 1
      refine Finset.sum_bij (fun y _ ↦ eCube y) (fun _ _ ↦ Finset.mem_univ _)
        (fun _ _ _ _ h ↦ eCube.injective h)
        (fun x _ ↦ ⟨eCube.symm x, Finset.mem_univ _, eCube.apply_symm_apply x⟩) ?_
      intro y _
      congr 1
      rw [walshCharacter_def, walshCharacter_def, Finset.prod_map]
      exact Finset.prod_congr rfl fun k _ ↦ by simp [eCube]
    rw [hcoeff]
    exact hf S' (by simpa [S'] using hS)
  have hg_ne : ∃ y, g y ≠ 0 := by
    rcases hne with ⟨x, hx⟩
    exact ⟨eCube.symm x, by simpa [g] using hx⟩
  have hfin := schwartzZippel_boolCube_fin (Fintype.card ι) d g hg_deg hg_ne
  have hcard : nonZeroSupportCard g = nonZeroSupportCard f := by
    rw [nonZeroSupportCard_def, nonZeroSupportCard_def]
    refine Finset.card_bij (fun y _ ↦ eCube y) ?_ ?_ ?_
    · intro y hy
      rw [Finset.mem_filter] at hy ⊢
      exact ⟨Finset.mem_univ _, hy.2⟩
    · intro _ _ _ _ h; exact eCube.injective h
    · intro x hx
      rw [Finset.mem_filter] at hx
      exact ⟨eCube.symm x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [g] using hx.2⟩,
        eCube.apply_symm_apply x⟩
  exact hcard ▸ hfin

end BooleanSchwartzZippel

/-! ### Section 6: Blum-Luby-Rubinfeld (BLR) Linearity Testing -/

section BLRLinearityTest

variable {ι : Type*} [Fintype ι]

/-- Acceptance probability $\Pr_{x, y}[f(x)\,f(y) = f(x \oplus y)]$ of the Blum-Luby-Rubinfeld
(BLR) linearity test on the Boolean cube. -/
def blrAcceptProb (f : (ι → Bool) → ℝ) : ℝ :=
  cubeExpect (fun x ↦ cubeExpect (fun y ↦
    by classical exact if f x * f y = f (boolXor x y) then (1 : ℝ) else 0))

lemma blrAcceptProb_def (f : (ι → Bool) → ℝ) :
    blrAcceptProb f =
      cubeExpect (fun x ↦ cubeExpect (fun y ↦
        by classical exact if f x * f y = f (boolXor x y) then (1 : ℝ) else 0)) := by rfl

lemma blrAcceptProb_nonneg (f : (ι → Bool) → ℝ) : 0 ≤ blrAcceptProb f := by
  classical
  rw [blrAcceptProb_def]
  exact cubeExpect_nonneg fun _ ↦ cubeExpect_nonneg fun _ ↦ by split_ifs <;> norm_num

lemma blrAcceptProb_le_one (f : (ι → Bool) → ℝ) : blrAcceptProb f ≤ 1 := by
  classical
  rw [blrAcceptProb_def, ← cubeExpect_const (ι := ι) 1]
  refine cubeExpect_mono fun _ ↦ ?_
  rw [← cubeExpect_const (ι := ι) 1]
  exact cubeExpect_mono fun _ ↦ by split_ifs <;> norm_num

/-- Completeness of the BLR test: every Walsh character passes with probability $1$. -/
theorem blrAcceptProb_walshCharacter (S : Finset ι) :
    blrAcceptProb (walshCharacter S) = 1 := by
  classical
  rw [blrAcceptProb_def]
  have h : ∀ x y : ι → Bool,
      (if walshCharacter S x * walshCharacter S y = walshCharacter S (boolXor x y)
        then (1 : ℝ) else 0) = 1 := fun x y ↦ by
    simp [walshCharacter_boolXor]
  simp_rw [h, cubeExpect_const]

/-- Exact spectral formula for the BLR linearity test:
$\Pr_{x, y}[f(x)\,f(y) = f(x \oplus y)] = \frac{1}{2} + \frac{1}{2} \sum_S \widehat{f}(S)^3$. -/
theorem blrAcceptProb_eq_half_add_half_sum_cube {f : (ι → Bool) → ℝ} (hf : IsSignValued f) :
    blrAcceptProb f = 1 / 2 + (1 / 2) * ∑ S : Finset ι, walshCoeff f S ^ 3 := by
  classical
  have hind : ∀ x y : ι → Bool,
      (if f x * f y = f (boolXor x y) then (1 : ℝ) else 0) =
        1 / 2 + (1 / 2) * (f x * (f y * f (boolXor x y))) := fun x y ↦ by
    rcases hf x with hx | hx <;> rcases hf y with hy | hy <;>
      rcases hf (boolXor x y) with hxy | hxy <;> rw [hx, hy, hxy] <;> norm_num
  rw [blrAcceptProb_def]
  simp_rw [hind, cubeExpect_add, cubeExpect_const, cubeExpect_smul]
  have hinner :
      cubeExpect (fun x ↦ f x * cubeExpect (fun y ↦ f y * f (boolXor x y))) =
      cubeInner f (boolConvolution f f) := by
    rw [cubeInner_def]
    congr 1; funext x; rw [boolConvolution_def]
  rw [hinner, walsh_plancherel]
  congr 1; congr 1
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [walshCoeff_boolConvolution]
  ring

/-- **BLR linearity testing soundness**: if a $\{\pm 1\}$-valued function $f$ passes the BLR test
with probability at least $1 - \varepsilon$, then $f$ is $\varepsilon$-close to some Walsh
character $\chi_S$ (with $\widehat{f}(S) \ge 1 - 2\varepsilon$). -/
theorem blr_linearity_soundness {f : (ι → Bool) → ℝ} (hf : IsSignValued f) {ε : ℝ}
    (hε : 1 - ε ≤ blrAcceptProb f) :
    ∃ S : Finset ι, 1 - 2 * ε ≤ walshCoeff f S ∧ cubeDisagreeProb f (walshCharacter S) ≤ ε := by
  rw [blrAcceptProb_eq_half_add_half_sum_cube hf] at hε
  have hcube : 1 - 2 * ε ≤ ∑ S : Finset ι, walshCoeff f S ^ 3 := by linarith
  have hne : (Finset.univ : Finset (Finset ι)).Nonempty := ⟨∅, Finset.mem_univ _⟩
  obtain ⟨S₀, _, hmax⟩ :=
    Finset.exists_max_image Finset.univ (fun S : Finset ι ↦ walshCoeff f S) hne
  have hsum_le :
      ∑ S : Finset ι, walshCoeff f S ^ 3 ≤
        walshCoeff f S₀ * ∑ S : Finset ι, walshCoeff f S ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun S _ ↦ ?_
    have hmul := mul_le_mul_of_nonneg_right (hmax S (Finset.mem_univ S))
      (sq_nonneg (walshCoeff f S))
    simpa [pow_succ'] using hmul
  have hparseval : ∑ S : Finset ι, walshCoeff f S ^ 2 = 1 := by
    rw [← walsh_parseval f, hf.cubeExpect_sq]
  rw [hparseval, mul_one] at hsum_le
  refine ⟨S₀, hcube.trans hsum_le, ?_⟩
  rw [hf.cubeDisagreeProb_eq_half_sub_half_mul_cubeInner (isSignValued_walshCharacter S₀),
    ← walshCoeff_def]
  linarith

/-- Characterization of exact BLR acceptance: a $\{\pm 1\}$-valued function passes BLR with
probability $1$ iff it is a Walsh character. -/
theorem blrAcceptProb_eq_one_iff {f : (ι → Bool) → ℝ} (hf : IsSignValued f) :
    blrAcceptProb f = 1 ↔ ∃ S : Finset ι, f = walshCharacter S := by
  constructor
  · intro h1
    obtain ⟨S, _, hdis⟩ := blr_linearity_soundness hf (ε := 0) (by linarith)
    exact ⟨S, cubeDisagreeProb_eq_zero_iff.mp (le_antisymm hdis (cubeDisagreeProb_nonneg _ _))⟩
  · rintro ⟨S, rfl⟩
    exact blrAcceptProb_walshCharacter S

end BLRLinearityTest

/-! ### Section 7: Concrete Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Non-vacuity and strict separation witness on `Fin 2 → Bool`: the 2-bit parity character
$\chi_{\{0,1\}}$ is $\{\pm 1\}$-valued, has degree $2$ (not $\le 1$), exhibits strict gap in
Poincaré ($\mathrm{Var} = 1 < 2 = \mathbf{I}$), and strict contraction under Bonami's $(2, 4)$
inequality. -/
theorem exists_walsh_poincare_bonami_strict_fin_two :
    ∃ f : (Fin 2 → Bool) → ℝ,
      IsSignValued f ∧ HasWalshDegLE 2 f ∧ ¬ HasWalshDegLE 1 f ∧
      cubeVariance f = 1 ∧ totalInfluence f = 2 ∧
      cubeLpNorm 4 (noiseOperator (1 / Real.sqrt 3) f) < cubeLpNorm 2 f := by
  refine ⟨walshCharacter (Finset.univ : Finset (Fin 2)),
    isSignValued_walshCharacter _, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hasWalshDegLE_iff]
    intro S hS
    have hle : S.card ≤ 2 := by simpa using S.card_le_univ
    omega
  · rw [hasWalshDegLE_iff]
    push Not
    exact ⟨Finset.univ, by simp, by simp⟩
  · rw [(isSignValued_walshCharacter _).cubeVariance_eq, ← walshCoeff_empty,
      walshCoeff_walshCharacter]
    have hne : (Finset.univ : Finset (Fin 2)) ≠ ∅ := by decide
    simp [hne]
  · rw [totalInfluence_eq_degreeWeightedWalsh]
    simp_rw [walshCoeff_walshCharacter]
    rw [Finset.sum_eq_single (Finset.univ : Finset (Fin 2))]
    · simp
    · intro S _ hS; simp [hS.symm]
    · intro h; exact False.elim (h (Finset.mem_univ _))
  · have hnorm2 : cubeLpNorm 2 (walshCharacter (Finset.univ : Finset (Fin 2))) = 1 := by
      rw [cubeLpNorm_def]
      have hsq : ∀ x : Fin 2 → Bool, |walshCharacter (Finset.univ : Finset (Fin 2)) x| ^ (2 : ℝ) =
          1 := fun x ↦ by rw [abs_walshCharacter]; norm_num
      simp_rw [hsq, cubeExpect_const]; norm_num
    rw [hnorm2, noiseOperator_walshCharacter]
    have hcard : (Finset.univ : Finset (Fin 2)).card = 2 := by simp
    rw [hcard, cubeLpNorm_smul (by norm_num)]
    have hnorm4 : cubeLpNorm 4 (walshCharacter (Finset.univ : Finset (Fin 2))) = 1 := by
      rw [cubeLpNorm_def]
      have h4 : ∀ x : Fin 2 → Bool, |walshCharacter (Finset.univ : Finset (Fin 2)) x| ^ (4 : ℝ) =
          1 := fun x ↦ by rw [abs_walshCharacter]; norm_num
      simp_rw [h4, cubeExpect_const]; norm_num
    rw [hnorm4, mul_one, div_pow, one_pow, Real.sq_sqrt (by norm_num)]
    norm_num

/-- Sharpness witness for discrete Poincaré equality and junta dependence on `Fin 2 → Bool`:
the dictator $\chi_{\{0\}}$ attains $\mathrm{Var}[f] = \mathbf{I}[f] = 1$. -/
theorem exists_poincare_equality_dictator_fin_two :
    ∃ f : (Fin 2 → Bool) → ℝ,
      IsSignValued f ∧ HasWalshDegLE 1 f ∧ DependsOnlyOn ({0} : Finset (Fin 2)) f ∧
      ¬ DependsOnlyOn (∅ : Finset (Fin 2)) f ∧
      cubeVariance f = 1 ∧ totalInfluence f = 1 ∧ blrAcceptProb f = 1 := by
  refine ⟨walshCharacter ({0} : Finset (Fin 2)), isSignValued_walshCharacter _, ?_, ?_, ?_,
    ?_, ?_, blrAcceptProb_walshCharacter _⟩
  · rw [hasWalshDegLE_iff]
    intro S hS
    rw [walshCoeff_walshCharacter]
    have hne : ({0} : Finset (Fin 2)) ≠ S := by intro h; rw [← h] at hS; simp at hS
    simp [hne]
  · rw [dependsOnlyOn_iff]
    intro x y hxy
    simp [hxy 0 (Finset.mem_singleton_self 0)]
  · rw [dependsOnlyOn_iff]
    push Not
    refine ⟨fun _ ↦ false, fun _ ↦ true, fun _ h ↦ False.elim (Finset.notMem_empty _ h), ?_⟩
    simp; norm_num
  · rw [(isSignValued_walshCharacter _).cubeVariance_eq, ← walshCoeff_empty,
      walshCoeff_walshCharacter]
    have hne : ({0} : Finset (Fin 2)) ≠ ∅ := by decide
    simp [hne]
  · rw [totalInfluence_eq_degreeWeightedWalsh]
    simp_rw [walshCoeff_walshCharacter]
    rw [Finset.sum_eq_single ({0} : Finset (Fin 2))]
    · simp
    · intro S _ hS; simp [hS.symm]
    · intro h; exact False.elim (h (Finset.mem_univ _))

/-- Concrete Russo-Margulis witness on `Fin 2 → Bool`: 2-bit logical AND is monotone, has
$\mathbb{E}_p[\mathrm{AND}_2] = p^2$, and $\mathbf{I}^{(p)}[\mathrm{AND}_2] = 2p$. -/
theorem exists_russo_margulis_monotone_and_fin_two :
    ∃ f : (Fin 2 → Bool) → Bool,
      Monotone f ∧
      (∀ p : ℝ, pBiasedExpect p (fun x ↦ if f x then (1 : ℝ) else 0) = p ^ 2) ∧
      (∀ p : ℝ, pBiasedTotalInfluence p f = 2 * p) := by
  let f : (Fin 2 → Bool) → Bool := fun x ↦ x 0 && x 1
  have hmono : Monotone f := by
    intro x y hxy
    have h0 := hxy 0; have h1 := hxy 1
    dsimp only [f]
    cases hx0 : x 0 <;> cases hx1 : x 1 <;> cases hy0 : y 0 <;> cases hy1 : y 1 <;> simp_all
  have hexp : ∀ p : ℝ, pBiasedExpect p (fun x ↦ if f x then (1 : ℝ) else 0) = p ^ 2 := by
    intro p
    rw [pBiasedExpect_def]
    have hcard : ∀ x : Fin 2 → Bool,
        pBiasedWeight p x = (if x 0 then p else 1 - p) * (if x 1 then p else 1 - p) := fun x ↦ by
      rw [pBiasedWeight_def, Fin.prod_univ_two]
    simp_rw [hcard]
    let xTT : Fin 2 → Bool := fun _ ↦ true
    rw [Finset.sum_eq_single xTT]
    · simp [xTT, f, sq]
    · intro x _ hx
      have hnot : ¬ (x 0 = true ∧ x 1 = true) := by
        intro ⟨h0, h1⟩; apply hx; ext i; fin_cases i <;> [exact h0; exact h1]
      have hf0 : f x = false := by
        dsimp only [f]; cases h0 : x 0 <;> cases h1 : x 1 <;> simp_all
      simp [hf0]
    · intro h; exact False.elim (h (Finset.mem_univ _))
  refine ⟨f, hmono, hexp, fun p ↦ ?_⟩
  have h1 := russo_margulis_monotone hmono p
  have h2 : HasDerivAt (fun q : ℝ ↦ q ^ 2) (2 * p) p := by simpa using hasDerivAt_pow 2 p
  have hfun : (fun q ↦ pBiasedExpect q (fun x ↦ if f x then (1 : ℝ) else 0)) =
      fun q ↦ q ^ 2 := funext hexp
  rw [hfun] at h1
  exact h1.unique h2

/-- Sharpness witness for the Boolean Schwartz-Zippel / Alon-Füredi support lower bound on
`Fin 3 → Bool`: the 2-bit conjunction indicator has Walsh degree $2$ and exact support size
$2 = 2^{3 - 2}$. -/
theorem exists_schwartzZippel_sharp_fin_three :
    ∃ f : (Fin 3 → Bool) → ℝ,
      HasWalshDegLE 2 f ∧ (∃ x : Fin 3 → Bool, f x ≠ 0) ∧ nonZeroSupportCard f = 2 ^ (3 - 2) := by
  classical
  let f : (Fin 3 → Bool) → ℝ := fun x ↦
    (1 - walshCharacter ({0} : Finset (Fin 3)) x) *
      (1 - walshCharacter ({1} : Finset (Fin 3)) x) / 4
  have hf_val : ∀ x : Fin 3 → Bool, f x = if x 0 && x 1 then 1 else 0 := fun x ↦ by
    dsimp only [f]
    rw [walshCharacter_singleton, walshCharacter_singleton]
    cases x 0 <;> cases x 1 <;> norm_num
  have hf_exp : ∀ x : Fin 3 → Bool,
      f x = (1 / 4 : ℝ) * walshCharacter ∅ x + (-(1 / 4 : ℝ)) * walshCharacter {0} x +
        (-(1 / 4 : ℝ)) * walshCharacter {1} x +
        (1 / 4 : ℝ) * walshCharacter ({0, 1} : Finset (Fin 3)) x := fun x ↦ by
    dsimp only [f]
    have h01 : walshCharacter ({0, 1} : Finset (Fin 3)) x =
        walshCharacter {0} x * walshCharacter {1} x := by
      rw [walshCharacter_insert (by decide : (0 : Fin 3) ∉ ({1} : Finset (Fin 3))),
        walshCharacter_singleton, walshCharacter_singleton]
    rw [walshCharacter_empty, h01]
    ring
  have hdeg : HasWalshDegLE 2 f := by
    rw [hasWalshDegLE_iff]
    intro S hS
    rw [show f = fun x ↦ (1 / 4 : ℝ) * walshCharacter ∅ x +
        (-(1 / 4 : ℝ)) * walshCharacter {0} x + (-(1 / 4 : ℝ)) * walshCharacter {1} x +
        (1 / 4 : ℝ) * walshCharacter ({0, 1} : Finset (Fin 3)) x from funext hf_exp]
    simp only [walshCoeff_add, walshCoeff_smul, walshCoeff_walshCharacter]
    have hne0 : (∅ : Finset (Fin 3)) ≠ S := by intro h; rw [← h] at hS; simp at hS
    have hne1 : ({0} : Finset (Fin 3)) ≠ S := by intro h; rw [← h] at hS; simp at hS
    have hne2 : ({1} : Finset (Fin 3)) ≠ S := by intro h; rw [← h] at hS; simp at hS
    have hne3 : ({0, 1} : Finset (Fin 3)) ≠ S := by intro h; rw [← h] at hS; norm_num at hS
    simp [hne0, hne1, hne2, hne3]
  refine ⟨f, hdeg, ⟨fun _ ↦ true, by simp [hf_val]⟩, ?_⟩
  rw [nonZeroSupportCard_def]
  have hset :
      Finset.univ.filter (fun x : Fin 3 → Bool ↦ f x ≠ 0) =
      {fun i : Fin 3 ↦ decide (i ≠ 2), fun _ : Fin 3 ↦ true} := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, hf_val]
    constructor
    · intro hx
      have h01 : x 0 = true ∧ x 1 = true := by
        cases h0 : x 0 <;> cases h1 : x 1 <;> simp_all
      cases h2 : x 2
      · left; ext i; fin_cases i <;> simp [h01.1, h01.2, h2]
      · right; ext i; fin_cases i <;> simp [h01.1, h01.2, h2]
    · rintro (rfl | rfl) <;> norm_num
  rw [hset, Finset.card_pair]
  · norm_num
  · intro h; have h2 := congr_fun h 2; simp at h2

/-- Concrete witness for the BLR linearity test and Friedgut's junta theorem on `Fin 3 → Bool`:
3-bit majority is $\{\pm 1\}$-valued, strictly non-linear with $\mathrm{BLR}(\mathrm{Maj}_3) =
5/8$, $\mathbf{I}[\mathrm{Maj}_3] = 3/2$, and satisfies the BLR and Friedgut bounds. -/
theorem exists_blr_and_friedgut_majority_witness_fin_three :
    ∃ f : (Fin 3 → Bool) → ℝ,
      IsSignValued f ∧ totalInfluence f = 3 / 2 ∧ blrAcceptProb f = 5 / 8 ∧
      cubeDisagreeProb f (walshCharacter ({0} : Finset (Fin 3))) = 1 / 4 ∧
      ∃ (J : Finset (Fin 3)) (g : (Fin 3 → Bool) → ℝ),
        IsSignValued g ∧ DependsOnlyOn J g ∧ cubeDisagreeProb f g ≤ 1 / 2 := by
  let f : (Fin 3 → Bool) → ℝ := BooleanFunction.majThree
  have hf_sign : IsSignValued f := BooleanFunction.isBoolValued_majThree
  have hinf : totalInfluence f = 3 / 2 := BooleanFunction.totalInf_majThree
  have hu0 : (Finset.univ : Finset (Fin 3)) ≠ {0} := by decide
  have hu1 : (Finset.univ : Finset (Fin 3)) ≠ {1} := by decide
  have hu2 : (Finset.univ : Finset (Fin 3)) ≠ {2} := by decide
  have h01 : ({0} : Finset (Fin 3)) ≠ {1} := by decide
  have h02 : ({0} : Finset (Fin 3)) ≠ {2} := by decide
  have h12 : ({1} : Finset (Fin 3)) ≠ {2} := by decide
  have hcoeff : ∀ S : Finset (Fin 3), walshCoeff f S =
      if S = {0} then 1 / 2
      else if S = {1} then 1 / 2
      else if S = {2} then 1 / 2
      else if S = Finset.univ then -(1 / 2)
      else 0 := by
    intro S
    have hdef : f = fun x ↦
        (1 / 2 : ℝ) * walshCharacter {0} x + (1 / 2 : ℝ) * walshCharacter {1} x +
        (1 / 2 : ℝ) * walshCharacter {2} x + (-(1 / 2 : ℝ)) * walshCharacter Finset.univ x :=
      funext fun x ↦ by
        dsimp only [f]; rw [BooleanFunction.majThree_def]
        change (1 / 2 : ℝ) * (walshCharacter {0} x + walshCharacter {1} x +
          walshCharacter {2} x - walshCharacter Finset.univ x) = _
        ring
    rw [hdef]
    simp only [walshCoeff_add, walshCoeff_smul, walshCoeff_walshCharacter]
    by_cases h0 : S = {0}
    · subst h0; simp [hu0]
    · by_cases h1 : S = {1}
      · subst h1; simp [h01.symm, hu1]
      · by_cases h2 : S = {2}
        · subst h2; simp [h02.symm, h12.symm, hu2]
        · by_cases hu : S = (Finset.univ : Finset (Fin 3))
          · subst hu; simp [hu0, hu1, hu2, hu0.symm, hu1.symm, hu2.symm]
          · simp [h0, h1, h2, hu, Ne.symm h0, Ne.symm h1, Ne.symm h2, Ne.symm hu]
  have hblr : blrAcceptProb f = 5 / 8 := by
    rw [blrAcceptProb_eq_half_add_half_sum_cube hf_sign]
    have hsum : ∑ S : Finset (Fin 3), walshCoeff f S ^ 3 = 1 / 4 := by
      have hsub : ({({0} : Finset (Fin 3)), {1}, {2}, Finset.univ} : Finset (Finset (Fin 3))) ⊆
          Finset.univ := Finset.subset_univ _
      rw [← Finset.sum_subset hsub]
      · rw [Finset.sum_insert (by simp [h01, h02, hu0.symm]),
          Finset.sum_insert (by simp [h12, hu1.symm]),
          Finset.sum_insert (by simp [hu2.symm]), Finset.sum_singleton]
        simp only [hcoeff, hu0, hu1, hu2, h01.symm, h02.symm, h12.symm, ↓reduceIte]
        norm_num
      · intro S _ hS
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hS
        rw [hcoeff S]
        simp [hS.1, hS.2.1, hS.2.2.1, hS.2.2.2]
    rw [hsum]; norm_num
  have hdis : cubeDisagreeProb f (walshCharacter ({0} : Finset (Fin 3))) = 1 / 4 := by
    rw [hf_sign.cubeDisagreeProb_eq_half_sub_half_mul_cubeInner (isSignValued_walshCharacter _),
      ← walshCoeff_def, hcoeff]
    norm_num
  obtain ⟨J, g, hg1, hg2, hg3, _, _⟩ :=
    friedgut_juntaApprox_lowInfluence hf_sign (ε := 1 / 2) (by norm_num)
  exact ⟨f, hf_sign, hinf, hblr, hdis, J, g, hg1, hg2, hg3⟩

end Witnesses

end Data.BoolWalshKleisliCount

end

end
