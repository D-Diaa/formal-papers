module

public import PaperLib.InformationTheory.MutualInformation.NoisyBoolean.Defs
public import PaperLib.Analysis.BooleanFunction.Junta

import PaperLib.Analysis.BooleanFunction.Hypercontractivity
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# High-Degree Fourier Weight, Extreme-Bias Mutual Information, and Near-Dictator Stability

High-degree Walsh–Fourier weight $\xi(f) = \sum_{|S| \ge 2} \widehat{f}(S)^2$, the single-coordinate
spectral junta representation of coordinate-wise mutual information, the Pinsker lower bound on
Binary Symmetric Channel capacity and unconditional Courtade–Kumar bound in the extreme-bias regime,
the Chang–Talagrand logarithmic level-$1$ inequality, and Samorodnitsky's refined
Friedgut–Kalai–Naor near-dictator Fourier approximation bounds.

## Main declarations

- `PaperLib.BooleanFunction.highDegFourierWeight`,
  `PaperLib.BooleanFunction.highDegFourierWeight_eq_zero_iff`,
  `PaperLib.BooleanFunction.cubeExpect_sq_add_fourierWeight_one_add_highDeg`,
  `PaperLib.BooleanFunction.IsBoolValued.highDegFourierWeight_eq`,
  `PaperLib.BooleanFunction.highDegFourierWeight_eq_of_zero_one`,
  `PaperLib.BooleanFunction.highDegFourierWeight_eq_four_mul_indicator`,
  `PaperLib.BooleanFunction.highDegFourierWeight_comp_equiv`: high-degree Walsh–Fourier weight,
  degree-$\le 1$ characterization, Parseval decompositions, indicator scaling, and coordinate
  reindexing.
- `PaperLib.BooleanFunction.coordCondEntropy_eq_cubeExpect_juntaProj`,
  `PaperLib.BooleanFunction.coordMutualInfo_eq_noisyMutualInfo_juntaProj`: coordinate conditional
  entropy and mutual information as noisy singleton-junta quantities on $P_{\{i\}} b$.
- `PaperLib.BooleanFunction.bscCapacity_ge_sq_div_two_log_two`,
  `PaperLib.BooleanFunction.cubeFuncEntropy_bscNoiseOp_le_mul_log_of_zero_one_valued`,
  `PaperLib.BooleanFunction.noisyIndicatorMutualInfo_le_bscCapacity_of_cubeExpect_le`,
  `PaperLib.BooleanFunction.noisyMutualInfo_le_bscCapacity_of_abs_cubeExpect_ge`: Pinsker capacity
  bound, hypercontractive indicator entropy bound, and extreme-bias Courtade–Kumar theorem.
- `PaperLib.BooleanFunction.fourierWeight_one_le_mul_sq_log_of_zero_one_valued`,
  `PaperLib.BooleanFunction.exists_signed_dictator_fourier_bounds`: Chang–Talagrand level-$1$
  inequality and Samorodnitsky's refined Friedgut–Kalai–Naor near-dictator Fourier bounds.

## References

- A. Samorodnitsky, *On the Entropy of a Noisy Function*, IEEE Transactions on Information Theory
  62(10) (2016), 5446–5464 (`DOI:10.1109/tit.2016.2584625`).
- G. R. Kumar and T. A. Courtade, *Which Boolean Functions are Most Informative?*, IEEE
  Transactions on Information Theory 60(6) (2014), 3399–3407.
- R. O'Donnell, *Analysis of Boolean Functions*, Cambridge University Press (2014),
  `DOI:10.1017/cbo9781139814782`.
-/

public section
noncomputable section

open BooleanFunction
open scoped BigOperators BooleanFunction
open CommunicationComplexity (boolSign_false boolSign_true boolSign_eq_one_or_neg_one)

namespace PaperLib.BooleanFunction

local notation "σ" => CommunicationComplexity.boolSign
local notation "Ω[" ι "]" => (ι → Bool)

/-! ### High-Degree Walsh–Fourier Weight and Parseval Decompositions -/

section HighDegFourierWeight
variable {ι : Type*} [Fintype ι]

/-- High-degree Walsh–Fourier weight
$\xi(f) := \sum_{S \subseteq \iota,\, |S| > 1} \widehat{f}(S)^2$. -/
def highDegFourierWeight (f : Ω[ι] → ℝ) : ℝ :=
  ∑ S ∈ Finset.univ.filter (fun S : Finset ι ↦ 1 < S.card), fourierCoeff f S ^ 2

/-- Definitional unfolding of `PaperLib.BooleanFunction.highDegFourierWeight`. -/
lemma highDegFourierWeight_def (f : Ω[ι] → ℝ) : highDegFourierWeight f =
    ∑ S ∈ Finset.univ.filter (fun S : Finset ι ↦ 1 < S.card), fourierCoeff f S ^ 2 := by rfl

/-- Nonnegativity $0 \le \xi(f)$ of the high-degree Walsh–Fourier weight. -/
theorem highDegFourierWeight_nonneg (f : Ω[ι] → ℝ) : 0 ≤ highDegFourierWeight f :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Negation invariance $\xi(-f) = \xi(f)$ of the high-degree Walsh–Fourier weight. -/
@[simp] theorem highDegFourierWeight_neg (f : Ω[ι] → ℝ) :
    highDegFourierWeight (fun x ↦ -f x) = highDegFourierWeight f := by
  simp_rw [highDegFourierWeight_def, fourierCoeff_neg, neg_sq]

/-- Vanishing $\xi(c) = 0$ of the high-degree Walsh–Fourier weight on constant functions. -/
@[simp] theorem highDegFourierWeight_const (c : ℝ) :
    highDegFourierWeight (fun _ : Ω[ι] ↦ c) = 0 := by
  rw [highDegFourierWeight_def]; refine Finset.sum_eq_zero fun S hS ↦ ?_
  have hSne : S.Nonempty := Finset.card_pos.mp (by have hc := (Finset.mem_filter.mp hS).2; omega)
  simp [fourierCoeff_const, hSne]

/-- Level-$1$ Walsh–Fourier weight invariance $W^1[1 - f] = W^1[f]$. -/
@[simp] theorem fourierWeight_one_one_sub (f : Ω[ι] → ℝ) :
    fourierWeight 1 (fun x ↦ 1 - f x) = fourierWeight 1 f := by
  rw [fourierWeight_def, fourierWeight_def]; refine Finset.sum_congr rfl fun S hS ↦ ?_
  have hSne : S.Nonempty := Finset.card_pos.mp (by rw [(Finset.mem_powersetCard.mp hS).2]; omega)
  simp [fourierCoeff_sub, fourierCoeff_const, hSne]

/-- High-degree Walsh–Fourier weight invariance $\xi(1 - f) = \xi(f)$. -/
@[simp] theorem highDegFourierWeight_one_sub (f : Ω[ι] → ℝ) :
    highDegFourierWeight (fun x ↦ 1 - f x) = highDegFourierWeight f := by
  rw [highDegFourierWeight_def, highDegFourierWeight_def]; refine Finset.sum_congr rfl fun S hS ↦ ?_
  have hSne : S.Nonempty := Finset.card_pos.mp (by have hc := (Finset.mem_filter.mp hS).2; omega)
  simp [fourierCoeff_sub, fourierCoeff_const, hSne]

/-- Characterization $\xi(b) = 0 \iff \mathrm{deg}(b) \le 1$. -/
theorem highDegFourierWeight_eq_zero_iff {b : Ω[ι] → ℝ} :
    highDegFourierWeight b = 0 ↔ HasFourierDegreeLE 1 b := by
  simp [highDegFourierWeight_def, Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _,
    hasFourierDegreeLE_iff]

/-- Parseval decomposition $\mathbb{E}[f]^2 + W^1[f] + \xi(f) = \mathbb{E}[f^2]$. -/
theorem cubeExpect_sq_add_fourierWeight_one_add_highDeg (f : Ω[ι] → ℝ) :
    cubeExpect f ^ 2 + fourierWeight 1 f + highDegFourierWeight f =
      cubeExpect (fun x ↦ f x ^ 2) := by
  have hlow : cubeExpect (fun x ↦ fourierTruncProj 1 f x ^ 2) =
      ∑ S ∈ Finset.univ.filter (fun S : Finset ι ↦ S.card ≤ 1), fourierCoeff f S ^ 2 := by
    rw [parseval]; simp_rw [fourierCoeff_fourierTruncProj,
      show ∀ S : Finset ι, (if S.card ≤ 1 then fourierCoeff f S else 0) ^ 2 =
        if S.card ≤ 1 then fourierCoeff f S ^ 2 else 0 from fun _ ↦ by split_ifs <;> simp]
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
  have hflt : Finset.univ.filter (fun S : Finset ι ↦ 1 < S.card) =
      Finset.univ.filter (fun S : Finset ι ↦ ¬ S.card ≤ 1) := by ext S; simp [not_le]
  rw [← fourierCoeff_empty, ← cubeExpect_fourierTruncProj_one_sq, highDegFourierWeight_def, hlow,
    hflt, Finset.sum_filter_add_sum_filter_not, ← parseval]

/-- For every $\{-1, 1\}$-valued function $b$, $\xi(b) = 1 - \mathbb{E}[b]^2 - W^1[b]$. -/
theorem IsBoolValued.highDegFourierWeight_eq {b : Ω[ι] → ℝ} (hb : IsBoolValued b) :
    highDegFourierWeight b = 1 - cubeExpect b ^ 2 - fourierWeight 1 b := by
  linarith [cubeExpect_sq_add_fourierWeight_one_add_highDeg b, hb.cubeExpect_sq]

/-- Upper bound $\xi(b) \le 1$ for every $\{-1, 1\}$-valued function $b$. -/
theorem IsBoolValued.highDegFourierWeight_le_one {b : Ω[ι] → ℝ} (hb : IsBoolValued b) :
    highDegFourierWeight b ≤ 1 := by
  rw [IsBoolValued.highDegFourierWeight_eq hb]
  linarith [sq_nonneg (cubeExpect b), fourierWeight_nonneg 1 b]

/-- For every $\{0, 1\}$-valued $f$ with $p = \mathbb{E}[f]$, $\xi(f) = p(1 - p) - W^1[f]$. -/
theorem highDegFourierWeight_eq_of_zero_one {f : Ω[ι] → ℝ} (hf : ∀ x, f x = 0 ∨ f x = 1) :
    highDegFourierWeight f = cubeExpect f * (1 - cubeExpect f) - fourierWeight 1 f := by
  have hsq : cubeExpect (fun x ↦ f x ^ 2) = cubeExpect f :=
    congr_arg cubeExpect (funext fun x ↦ by rcases hf x with hx | hx <;> simp [hx])
  linarith [cubeExpect_sq_add_fourierWeight_one_add_highDeg f]

/-- Scaling relation $\xi(b) = 4\,\xi((1 + b) / 2)$ between $b$ and $(1 + b) / 2$. -/
theorem highDegFourierWeight_eq_four_mul_indicator {b : Ω[ι] → ℝ} :
    highDegFourierWeight b = 4 * highDegFourierWeight (fun x ↦ (1 + b x) / 2) := by
  rw [highDegFourierWeight_def, highDegFourierWeight_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun S hS ↦ ?_
  have hSne : S.Nonempty := Finset.card_pos.mp (by have hc := (Finset.mem_filter.mp hS).2; omega)
  rw [show (fun x : Ω[ι] ↦ (1 + b x) / 2) = fun x ↦ (1 / 2 : ℝ) * ((fun _ ↦ (1 : ℝ)) x + b x) from
    funext fun _ ↦ by ring, fourierCoeff_smul, fourierCoeff_add, fourierCoeff_const,
    ite_eq_left_iff.mpr fun h ↦ absurd hSne h, zero_add]; ring

end HighDegFourierWeight

section HighDegFourierWeightEquiv

private lemma fourierCoeff_comp_equiv_domain {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (e : ι₁ ≃ ι₂) (b : Ω[ι₂] → ℝ) (S : Finset ι₁) :
    fourierCoeff (fun x : Ω[ι₁] ↦ b (x ∘ e.symm)) S = fourierCoeff b (S.map e.toEmbedding) := by
  have hchar : ∀ x : Ω[ι₁],
      walshChar S x = walshChar (S.map e.toEmbedding) (x ∘ e.symm) := fun x ↦ by
    rw [walshChar_def, walshChar_def, Finset.prod_map]
    exact Finset.prod_congr rfl fun _ _ ↦ by simp
  rw [fourierCoeff_def, fourierCoeff_def, cubeInner_def, cubeInner_def]; simp_rw [hchar]
  exact cubeExpect_comp_equiv_domain e (fun y ↦ b y * walshChar (S.map e.toEmbedding) y)

/-- Coordinate-reindexing invariance of `PaperLib.BooleanFunction.highDegFourierWeight`. -/
theorem highDegFourierWeight_comp_equiv {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (e : ι₁ ≃ ι₂) (b : Ω[ι₂] → ℝ) :
    highDegFourierWeight (fun x : Ω[ι₁] ↦ b (x ∘ e.symm)) = highDegFourierWeight b := by
  rw [highDegFourierWeight_def, highDegFourierWeight_def]
  refine Finset.sum_bij (fun S _ ↦ S.map e.toEmbedding) (fun S hS ↦ by simpa using hS)
    (fun _ _ _ _ hmap ↦ Finset.map_injective e.toEmbedding hmap)
    (fun T hT ↦ ⟨T.map e.symm.toEmbedding, by simpa using hT, by ext j; simp⟩)
    (fun S _ ↦ by rw [fourierCoeff_comp_equiv_domain])

end HighDegFourierWeightEquiv

/-! ### Single-Coordinate Spectral Junta Mutual Information Identity -/

section SingleCoordJunta
variable {ι : Type*} [Fintype ι]

private lemma bscNoiseOp_juntaProj_singleton (α : ℝ) (b : Ω[ι] → ℝ) (i : ι) (y : Ω[ι]) :
    bscNoiseOp α (juntaProj {i} b) y =
      cubeExpect b + (1 - 2 * α) * fourierCoeff b {i} * σ (y i) := by
  have hfun : juntaProj {i} b = fun x ↦ cubeExpect b + fourierCoeff b {i} * walshChar {i} x := by
    funext x; classical
    have hpow : ({i} : Finset ι).powerset = {∅, {i}} := by
      ext; simp [Finset.subset_singleton_iff]
    rw [juntaProj_def, hpow, Finset.sum_pair (Finset.empty_ne_singleton i), fourierCoeff_empty,
      walshChar_empty, mul_one]
  rw [hfun, bscNoiseOp_add, bscNoiseOp_const, bscNoiseOp_smul, bscNoiseOp_walshChar,
    Finset.card_singleton, pow_one]; dsimp only; rw [walshChar_singleton]; ring

/-- **Single-Coordinate Conditional Entropy as Noisy Singleton-Junta Entropy**:
$H_\alpha(b \mid Y_i) = \mathbb{E}_y\bigl[H((1 + T_\alpha(P_{\{i\}} b)(y)) / 2)\bigr]$. -/
theorem coordCondEntropy_eq_cubeExpect_juntaProj (α : ℝ) (b : Ω[ι] → ℝ) (i : ι) :
    coordCondEntropy α b i =
      cubeExpect (fun y ↦ binaryEntropyBits ((1 + bscNoiseOp α (juntaProj {i} b) y) / 2)) := by
  classical
  simp_rw [bscNoiseOp_juntaProj_singleton]; rw [cubeExpect_split_coord i]
  suffices ∀ y : Ω[ι], (binaryEntropyBits ((1 + (cubeExpect b + (1 - 2 * α) * fourierCoeff b {i} *
      σ (Function.update y i false i))) / 2) + binaryEntropyBits ((1 + (cubeExpect b +
      (1 - 2 * α) * fourierCoeff b {i} * σ (Function.update y i true i))) / 2)) / 2 =
      coordCondEntropy α b i by simp_rw [this, cubeExpect_const]
  intro y; rw [Function.update_self, Function.update_self, boolSign_false, boolSign_true,
    coordCondEntropy_def, coordCondEntropyAux_def]; ring_nf

/-- **Single-Coordinate Mutual Information as Noisy Singleton-Junta Mutual Information**:
$I_\alpha(b; Y_i) = I_\alpha(P_{\{i\}} b)$. -/
theorem coordMutualInfo_eq_noisyMutualInfo_juntaProj (α : ℝ) (b : Ω[ι] → ℝ) (i : ι) :
    coordMutualInfo α b i = noisyMutualInfo α (juntaProj {i} b) := by
  rw [coordMutualInfo_def, coordMutualInfoAux_def, ← coordCondEntropy_def,
    coordCondEntropy_eq_cubeExpect_juntaProj, noisyMutualInfo_def,
    ← fourierCoeff_empty (juntaProj {i} b),
    fourierCoeff_juntaProj_of_subset (Finset.empty_subset {i}) b, fourierCoeff_empty]

end SingleCoordJunta

/-! ### Pinsker BSC Capacity Lower Bound and Extreme-Bias Courtade–Kumar Theorem -/

section ExtremeBias

private lemma monotoneOn_of_hasDerivAt_nonneg {D : Set ℝ} (hD : Convex ℝ D) {f f' : ℝ → ℝ}
    (hd : ∀ x ∈ D, HasDerivAt f (f' x) x) (hnn : ∀ x ∈ D, 0 ≤ f' x) : MonotoneOn f D :=
  monotoneOn_of_hasDerivWithinAt_nonneg hD (fun x hx ↦ (hd x hx).continuousAt.continuousWithinAt)
    (fun x hx ↦ (hd x (interior_subset hx)).hasDerivWithinAt)
    (fun x hx ↦ hnn x (interior_subset hx))

/-- **Pinsker Lower Bound on $\mathrm{BSC}(\alpha)$ Capacity**: for all $\alpha \in [0, 1]$,
$(1 - 2\alpha)^2 / (2 \ln 2) \le C_{\mathrm{BSC}}(\alpha)$. -/
theorem bscCapacity_ge_sq_div_two_log_two {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    (1 - 2 * α) ^ 2 / (2 * Real.log 2) ≤ bscCapacity α := by
  have hlog2_gt : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlog2_pos : 0 < Real.log 2 := by linarith
  rcases eq_or_lt_of_le hα0 with rfl | hα0_lt
  · rw [bscCapacity_zero, show (1 - 2 * (0 : ℝ)) ^ 2 = 1 by norm_num]
    exact (div_le_one (by positivity)).mpr (by linarith)
  rcases eq_or_lt_of_le hα1 with rfl | hα1_lt
  · rw [bscCapacity_one, show (1 - 2 * (1 : ℝ)) ^ 2 = 1 by norm_num]
    exact (div_le_one (by positivity)).mpr (by linarith)
  set r : ℝ := |1 - 2 * α|
  have hr0 : 0 ≤ r := abs_nonneg _
  have hr1 : r < 1 := abs_lt.mpr ⟨by linarith, by linarith⟩
  let ψ : ℝ → ℝ := fun t ↦ Real.log (1 + t) - Real.log (1 - t) - 2 * t
  have hψ_mono : MonotoneOn ψ (Set.Icc 0 r) := by
    refine monotoneOn_of_hasDerivAt_nonneg (convex_Icc 0 r)
      (f' := fun t ↦ (1 + t)⁻¹ + (1 - t)⁻¹ - 2) (fun t ht ↦ ?_) (fun t ht ↦ ?_)
    · have h1p : 1 + t ≠ 0 := by linarith [ht.1]
      have h1m : 1 - t ≠ 0 := by linarith [ht.2, hr1]
      exact ((((hasDerivAt_id t).const_add 1).log h1p).fun_sub
        (((hasDerivAt_id t).const_sub 1).log h1m) |>.fun_sub
        ((hasDerivAt_id t).const_mul 2)).congr_deriv
        (by dsimp only [id]; field_simp [h1p, h1m]; ring)
    · have h1p : 0 < 1 + t := by linarith [ht.1]
      have h1m : 0 < 1 - t := by linarith [ht.2, hr1]
      rw [show (1 + t)⁻¹ + (1 - t)⁻¹ - 2 = 2 * t ^ 2 / ((1 + t) * (1 - t)) by
        field_simp [h1p.ne', h1m.ne']; ring]; positivity
  let φ : ℝ → ℝ := fun t ↦ (1 + t) * Real.log (1 + t) + (1 - t) * Real.log (1 - t) - t ^ 2
  have hφ_mono : MonotoneOn φ (Set.Icc 0 r) := by
    refine monotoneOn_of_hasDerivAt_nonneg (convex_Icc 0 r) (f' := ψ)
      (fun t ht ↦ ?_) (fun t ht ↦ ?_)
    · have h1p : 1 + t ≠ 0 := by linarith [ht.1]
      have h1m : 1 - t ≠ 0 := by linarith [ht.2, hr1]
      have hu1 := (hasDerivAt_id t).const_add (1 : ℝ)
      have hu2 := (hasDerivAt_id t).const_sub (1 : ℝ)
      exact ((hu1.fun_mul (hu1.log h1p)).fun_add (hu2.fun_mul (hu2.log h1m)) |>.fun_sub
        (hasDerivAt_pow 2 t)).congr_deriv (by dsimp [ψ]; field_simp [h1p, h1m]; ring)
    · exact (show ψ 0 = 0 by simp [ψ]) ▸ hψ_mono ⟨le_rfl, hr0⟩ ht ht.1
  have hφ_r : 0 ≤ φ r := (show φ 0 = 0 by simp [φ]) ▸ hφ_mono ⟨le_rfl, hr0⟩ ⟨hr0, le_rfl⟩ hr0
  have hφ_even : φ r = φ (1 - 2 * α) := by
    dsimp [r]; rcases le_total 0 (1 - 2 * α) with hge | hle
    · rw [abs_of_nonneg hge]
    · rw [abs_of_nonpos hle]; dsimp [φ]
      rw [show 1 + -(1 - 2 * α) = 1 - (1 - 2 * α) by ring,
        show 1 - -(1 - 2 * α) = 1 + (1 - 2 * α) by ring]; ring
  have hφ_val : φ (1 - 2 * α) = 2 * Real.log 2 * bscCapacity α - (1 - 2 * α) ^ 2 := by
    have h1ma_pos : 0 < 1 - α := by linarith
    dsimp [φ]; rw [show 1 + (1 - 2 * α) = 2 * (1 - α) by ring, show 1 - (1 - 2 * α) = 2 * α by ring,
      Real.log_mul two_ne_zero h1ma_pos.ne', Real.log_mul two_ne_zero hα0_lt.ne',
      bscCapacity_def, binaryEntropyBits_eq_negMulLog_add, Real.negMulLog, Real.negMulLog]
    field_simp [hlog2_pos.ne']; ring
  rw [hφ_even, hφ_val] at hφ_r; exact (div_le_iff₀ (by positivity)).mpr (by linarith)

private lemma cubeFuncEntropy_of_zero_one_valued {ι : Type*} [Fintype ι] {g : Ω[ι] → ℝ}
    (hg : ∀ x, g x = 0 ∨ g x = 1) :
    cubeFuncEntropy g = cubeExpect g * Real.log (1 / cubeExpect g) / Real.log 2 := by
  have hml0 : ∀ x, mulLog2 (g x) = 0 := fun x ↦ by rcases hg x with hx | hx <;> simp [hx]
  rw [cubeFuncEntropy_def]
  simp_rw [hml0, cubeExpect_const, zero_sub, mulLog2_eq_mul_log_div, one_div, Real.log_inv]; ring

/-- **Hypercontractive Functional-Entropy Bound for $\{0, 1\}$-Valued Indicators**: for
$\alpha \in [0, 1]$ and $\{0, 1\}$-valued $f$ with $p = \mathbb{E}[f] > 0$,
$\mathrm{Ent}(T_\alpha f) \le \frac{2 p \ln(1 / p)}{\ln 2}\,(1 - 2\alpha)^2$. -/
theorem cubeFuncEntropy_bscNoiseOp_le_mul_log_of_zero_one_valued {ι : Type*} [Fintype ι]
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) {f : Ω[ι] → ℝ} (hf : ∀ x, f x = 0 ∨ f x = 1)
    (hp0 : 0 < cubeExpect f) :
    cubeFuncEntropy (bscNoiseOp α f) ≤
      (2 * cubeExpect f * Real.log (1 / cubeExpect f) / Real.log 2) * (1 - 2 * α) ^ 2 := by
  set p : ℝ := cubeExpect f; set lam : ℝ := (1 - 2 * α) ^ 2
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hf0 : ∀ x, 0 ≤ f x := fun x ↦ by rcases hf x with h | h <;> simp [h]
  have hf1 : ∀ x, f x ≤ 1 := fun x ↦ by rcases hf x with h | h <;> simp [h]
  have hlog_inv_nn : 0 ≤ Real.log (1 / p) :=
    Real.log_nonneg (one_le_one_div hp0 ((cubeExpect_mono hf1).trans_eq (cubeExpect_const 1)))
  by_cases hhalf : α = 1 / 2
  · subst hhalf; rw [bscNoiseOp_half, cubeFuncEntropy_const]; dsimp [lam]; norm_num
  rcases eq_or_lt_of_le hα0 with rfl | hα0_lt
  · rw [bscNoiseOp_zero_param, cubeFuncEntropy_of_zero_one_valued hf,
      show lam = 1 by dsimp [lam]; norm_num, mul_one]
    exact div_le_div_of_nonneg_right (by nlinarith) hlog2_pos.le
  rcases eq_or_lt_of_le hα1 with rfl | hα1_lt
  · have hop1 : bscNoiseOp 1 f = fun x ↦ f (antipodal x) :=
      funext fun x ↦ by simpa using bscNoiseOp_one_sub 0 f x
    rw [hop1, cubeFuncEntropy_of_zero_one_valued (fun x ↦ hf (antipodal x)), cubeExpect_antipodal,
      show lam = 1 by dsimp [lam]; norm_num, mul_one]
    exact div_le_div_of_nonneg_right (by nlinarith) hlog2_pos.le
  have hlam_pos : 0 < lam := sq_pos_of_ne_zero (by intro h; apply hhalf; linarith)
  have hlam_lt1 : lam < 1 := (sq_abs _).symm.trans_lt
    ((pow_lt_pow_left₀ (abs_lt.mpr ⟨by linarith, by linarith⟩) (abs_nonneg _) two_ne_zero).trans_eq
      (one_pow 2))
  let g : Ω[ι] → ℝ := bscNoiseOp α f; let h : Ω[ι] → ℝ := fun x ↦ g x / p
  have hg_nn : ∀ x, 0 ≤ g x := bscNoiseOp_nonneg hα0 hα1 hf0
  have hh_nn : ∀ x, 0 ≤ h x := fun x ↦ div_nonneg (hg_nn x) hp0.le
  have hg_exp : cubeExpect g = p := cubeExpect_bscNoiseOp α f
  have hh_exp : cubeExpect h = 1 := by
    rw [show h = fun x ↦ p⁻¹ * g x from funext fun _ ↦ div_eq_inv_mul _ _, cubeExpect_smul,
      hg_exp, inv_mul_cancel₀ hp0.ne']
  set A : ℝ := cubeExpect (fun x ↦ h x ^ 2)
  have hA_pos : 0 < A := by
    have hvar := cubeVar_nonneg h; rw [cubeVar_eq_sub, hh_exp, one_pow] at hvar; linarith
  have hpt : ∀ x : Ω[ι], mulLog2 (h x) ≤
      ((Real.log A - 1) * h x + h x ^ 2 / A) / Real.log 2 := fun x ↦ by
    rcases eq_or_lt_of_le (hh_nn x) with hx0 | hx_pos
    · rw [← hx0, mulLog2_zero]; norm_num
    · rw [mulLog2_eq_mul_log_div]; refine div_le_div_of_nonneg_right ?_ hlog2_pos.le
      have hld := Real.log_le_sub_one_of_pos (div_pos hx_pos hA_pos)
      rw [Real.log_div hx_pos.ne' hA_pos.ne'] at hld
      have hmul := mul_le_mul_of_nonneg_left hld hx_pos.le
      have hr1 : h x * (h x / A - 1) = -h x + h x ^ 2 / A := by ring
      linarith
  have hent_h : cubeFuncEntropy h ≤ Real.log A / Real.log 2 := by
    rw [cubeFuncEntropy_def, hh_exp, mulLog2_one, sub_zero]
    refine (cubeExpect_mono hpt).trans_eq ?_
    rw [show (fun x : Ω[ι] ↦ ((Real.log A - 1) * h x + h x ^ 2 / A) / Real.log 2) =
        fun x ↦ (Real.log 2)⁻¹ * ((Real.log A - 1) * h x + A⁻¹ * h x ^ 2) from
        funext fun _ ↦ by ring,
      cubeExpect_smul, cubeExpect_add, cubeExpect_smul, cubeExpect_smul, hh_exp]
    change (Real.log 2)⁻¹ * ((Real.log A - 1) * 1 + A⁻¹ * A) = Real.log A / Real.log 2
    rw [inv_mul_cancel₀ hA_pos.ne']; ring
  let r : ℝ := 1 + lam
  have hr1 : 1 < r := by dsimp [r]; linarith
  have hr2 : r ≤ 2 := by dsimp [r]; linarith
  have hr_pos : 0 < r := zero_lt_one.trans hr1
  have hρ : |1 - 2 * α| ≤ √(r - 1) := by
    rw [show r - 1 = (1 - 2 * α) ^ 2 by dsimp [r, lam]; ring, Real.sqrt_sq_eq_abs]
  have hhc : cubeLpNorm 2 g ^ 2 ≤ cubeLpNorm r f ^ 2 := by
    simpa only [g, bscNoiseOp_def] using
      pow_le_pow_left₀ (cubeLpNorm_nonneg 2 (noiseOp (1 - 2 * α) f))
        (cubeLpNorm_two_noiseOp_le hr1 hr2 hρ f) 2
  rw [cubeLpNorm_two_sq, cubeLpNorm_def, ← Real.rpow_two,
    ← Real.rpow_mul (cubeExpect_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _),
    one_div_mul_eq_div, show (fun x : Ω[ι] ↦ |f x| ^ r) = f from funext fun x ↦ by
      rcases hf x with hx | hx <;> [simp [hx, Real.zero_rpow hr_pos.ne']; simp [hx]]] at hhc
  have hA_le : A ≤ p⁻¹ ^ 2 * p ^ (2 / r) := by
    change cubeExpect (fun x ↦ h x ^ 2) ≤ p⁻¹ ^ 2 * p ^ (2 / r)
    rw [show (fun x : Ω[ι] ↦ h x ^ 2) = fun x ↦ p⁻¹ ^ 2 * g x ^ 2 from
      funext fun _ ↦ by dsimp [h]; ring, cubeExpect_smul]
    exact mul_le_mul_of_nonneg_left hhc (by positivity)
  have hlogA_le : Real.log A ≤ 2 * lam * Real.log (1 / p) := by
    calc Real.log A ≤ Real.log (p⁻¹ ^ 2 * p ^ (2 / r)) := Real.log_le_log hA_pos hA_le
      _ = (2 * lam / r) * Real.log (1 / p) := by
          rw [Real.log_mul (pow_ne_zero 2 (inv_ne_zero hp0.ne')) (Real.rpow_pos_of_pos hp0 _).ne',
            Real.log_pow, Real.log_inv, Real.log_rpow hp0, one_div, Real.log_inv]
          dsimp [r]; field_simp [hr_pos.ne']; ring
      _ ≤ 2 * lam * Real.log (1 / p) :=
          mul_le_mul_of_nonneg_right (div_le_self (by positivity) hr1.le) hlog_inv_nn
  rw [cubeFuncEntropy_eq_mul_div_expect hg_nn (hg_exp ▸ hp0), hg_exp]
  calc p * cubeFuncEntropy h ≤ p * (Real.log A / Real.log 2) :=
        mul_le_mul_of_nonneg_left hent_h hp0.le
    _ ≤ p * (2 * lam * Real.log (1 / p) / Real.log 2) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hlogA_le hlog2_pos.le) hp0.le
    _ = (2 * p * Real.log (1 / p) / Real.log 2) * lam := by ring

private lemma noisyIndicatorMutualInfo_le_bscCapacity_of_le_hundredth {ι : Type*} [Fintype ι]
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) {f : Ω[ι] → ℝ} (hf : ∀ x, f x = 0 ∨ f x = 1)
    (hp : cubeExpect f ≤ 1 / 100) : noisyIndicatorMutualInfo α f ≤ bscCapacity α := by
  set p : ℝ := cubeExpect f
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hf0 : ∀ x, 0 ≤ f x := fun x ↦ by rcases hf x with h | h <;> simp [h]
  rcases eq_or_lt_of_le (cubeExpect_nonneg hf0) with hp0 | hp_pos
  · have hf_zero : f = fun _ ↦ 0 := funext ((cubeExpect_eq_zero_iff_of_nonneg hf0).mp hp0.symm)
    rw [hf_zero, noisyIndicatorMutualInfo_def,
      show (fun _ : Ω[ι] ↦ (1 : ℝ) - 0) = fun _ ↦ 1 from funext fun _ ↦ sub_zero 1,
      bscNoiseOp_const, bscNoiseOp_const, cubeFuncEntropy_const, cubeFuncEntropy_const, add_zero]
    exact bscCapacity_nonneg α
  · set lam : ℝ := (1 - 2 * α) ^ 2
    have hlam_le1 : lam ≤ 1 := (sq_abs _).symm.trans_le
      ((pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr ⟨by linarith, by linarith⟩) 2).trans_eq
        (one_pow 2))
    have hent1 := cubeFuncEntropy_bscNoiseOp_le_mul_log_of_zero_one_valued hα0 hα1 hf hp_pos
    let f' : Ω[ι] → ℝ := fun x ↦ 1 - f x; let g' : Ω[ι] → ℝ := bscNoiseOp α f'
    have hf'_01 : ∀ x, f' x = 0 ∨ f' x = 1 := fun x ↦ by
      rcases hf x with hx | hx
      · exact Or.inr (by simp [f', hx])
      · exact Or.inl (by simp [f', hx])
    have hf'_0 : ∀ x, 0 ≤ f' x := fun x ↦ by rcases hf'_01 x with h | h <;> simp [h]
    have hq_eq : cubeExpect f' = 1 - p := by dsimp [f', p]; rw [cubeExpect_sub, cubeExpect_const]
    set q : ℝ := 1 - p
    have hq_pos : 0 < q := by dsimp [q]; linarith
    have hg'_nn : ∀ x, 0 ≤ g' x := bscNoiseOp_nonneg hα0 hα1 hf'_0
    have hg'_exp : cubeExpect g' = q := by rw [cubeExpect_bscNoiseOp, hq_eq]
    have hnorm_exp : cubeExpect (fun x ↦ g' x / q) = 1 := by
      rw [show (fun x : Ω[ι] ↦ g' x / q) = fun x ↦ q⁻¹ * g' x from
        funext fun _ ↦ div_eq_inv_mul _ _, cubeExpect_smul, hg'_exp, inv_mul_cancel₀ hq_pos.ne']
    have hent2_quad : cubeFuncEntropy g' ≤ q⁻¹ * cubeVar g' / Real.log 2 := by
      rw [cubeFuncEntropy_eq_mul_div_expect hg'_nn (hg'_exp ▸ hq_pos), hg'_exp]
      have hquad := cubeFuncEntropy_le_sq_sub_one_div_log_two
        (fun x ↦ div_nonneg (hg'_nn x) hq_pos.le) hnorm_exp
      refine (mul_le_mul_of_nonneg_left hquad hq_pos.le).trans_eq ?_
      rw [cubeVar_def, hg'_exp,
        show (fun x : Ω[ι] ↦ (g' x / q - 1) ^ 2) = fun x ↦ q⁻¹ ^ 2 * (g' x - q) ^ 2 from
          funext fun _ ↦ by field_simp [hq_pos.ne'], cubeExpect_smul]
      field_simp [hq_pos.ne', hlog2_pos.ne']
    have hvar_g' : cubeVar g' ≤ lam * cubeVar f' := by
      rw [cubeVar_eq_sum_fourierCoeff_sq, cubeVar_eq_sum_fourierCoeff_sq, Finset.mul_sum]
      refine Finset.sum_le_sum fun S hS ↦ ?_
      have hSne : S.card ≠ 0 := (Finset.card_pos.mpr (Finset.mem_filter.mp hS).2).ne'
      rw [fourierCoeff_bscNoiseOp, mul_pow, ← pow_mul, mul_comm S.card 2, pow_mul]
      exact mul_le_mul_of_nonneg_right (pow_le_of_le_one (sq_nonneg _) hlam_le1 hSne) (sq_nonneg _)
    have hvar_f' : cubeVar f' = q * p := by
      have hsq : cubeExpect (fun x ↦ f' x ^ 2) = q :=
        (congr_arg cubeExpect (funext fun x ↦ by rcases hf'_01 x with hx | hx <;> simp [hx])).trans
          hq_eq
      rw [cubeVar_eq_sub, hsq, hq_eq]; dsimp [q]; ring
    have hent2 : cubeFuncEntropy g' ≤ (p / Real.log 2) * lam := by
      have h1 : q⁻¹ * cubeVar g' ≤ p * lam :=
        (mul_le_mul_of_nonneg_left (hvar_f' ▸ hvar_g') (inv_nonneg.mpr hq_pos.le)).trans_eq
          (by field_simp [hq_pos.ne'])
      exact hent2_quad.trans ((div_le_div_of_nonneg_right h1 hlog2_pos.le).trans_eq (by ring))
    let s : ℝ := √p
    have hs_pos : 0 < s := Real.sqrt_pos.mpr hp_pos
    have hs_sq : s ^ 2 = p := Real.sq_sqrt hp_pos.le
    have hs_le : s ≤ 1 / 10 := (Real.sqrt_le_sqrt hp).trans_eq
      (by rw [show (1 / 100 : ℝ) = (1 / 10) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)])
    have hlog_p : 2 * p * Real.log (1 / p) ≤ 4 / 10 := by
      have hlog_s : Real.log (1 / s) ≤ 1 / s := by
        linarith [Real.log_le_sub_one_of_pos (one_div_pos.mpr hs_pos)]
      calc 2 * p * Real.log (1 / p) = 4 * s ^ 2 * Real.log (1 / s) := by
            rw [show 1 / p = (1 / s) ^ 2 by rw [← hs_sq]; ring, Real.log_pow, hs_sq]; ring
        _ ≤ 4 * s ^ 2 * (1 / s) := mul_le_mul_of_nonneg_left hlog_s (by positivity)
        _ = 4 * s := by field_simp [hs_pos.ne']
        _ ≤ 4 / 10 := by linarith
    rw [noisyIndicatorMutualInfo_def]
    calc cubeFuncEntropy (bscNoiseOp α f) + cubeFuncEntropy g'
        ≤ ((2 * p * Real.log (1 / p) + p) / Real.log 2) * lam :=
          (add_le_add hent1 hent2).trans_eq (by ring)
      _ ≤ ((1 / 2 : ℝ) / Real.log 2) * lam := mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_right (by linarith) hlog2_pos.le) (sq_nonneg _)
      _ = lam / (2 * Real.log 2) := by ring
      _ ≤ bscCapacity α := bscCapacity_ge_sq_div_two_log_two hα0 hα1

/-- **Extreme-Bias Courtade–Kumar Bound for $\{0, 1\}$-Valued Indicators**: for all
$\alpha \in [0, 1]$ and $\{0, 1\}$-valued $f$ with $\mathbb{E}[f] \le 1 / 100$ or
$\mathbb{E}[f] \ge 99 / 100$, $I_\alpha^{\{0, 1\}}(f) \le C_{\mathrm{BSC}}(\alpha)$. -/
theorem noisyIndicatorMutualInfo_le_bscCapacity_of_cubeExpect_le {ι : Type*} [Fintype ι]
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) {f : Ω[ι] → ℝ} (hf : ∀ x, f x = 0 ∨ f x = 1)
    (hp : cubeExpect f ≤ 1 / 100 ∨ 99 / 100 ≤ cubeExpect f) :
    noisyIndicatorMutualInfo α f ≤ bscCapacity α := by
  rcases hp with hlo | hhi
  · exact noisyIndicatorMutualInfo_le_bscCapacity_of_le_hundredth hα0 hα1 hf hlo
  · let f' : Ω[ι] → ℝ := fun x ↦ 1 - f x
    have hf' : ∀ x, f' x = 0 ∨ f' x = 1 := fun x ↦ by
      rcases hf x with hx | hx
      · exact Or.inr (by simp [f', hx])
      · exact Or.inl (by simp [f', hx])
    have hexp' : cubeExpect f' ≤ 1 / 100 := by
      dsimp [f']; rw [cubeExpect_sub, cubeExpect_const]; linarith
    have hsymm : noisyIndicatorMutualInfo α f = noisyIndicatorMutualInfo α f' := by
      rw [noisyIndicatorMutualInfo_def, noisyIndicatorMutualInfo_def,
        show (fun x : Ω[ι] ↦ 1 - f' x) = f from funext fun _ ↦ by dsimp [f']; ring, add_comm]
    exact hsymm ▸ noisyIndicatorMutualInfo_le_bscCapacity_of_le_hundredth hα0 hα1 hf' hexp'

/-- **Extreme-Bias Courtade–Kumar Theorem**: for all $\alpha \in [0, 1]$ and Boolean-valued $b$
with $|\mathbb{E}[b]| \ge 49 / 50$, $I_\alpha(b) \le C_{\mathrm{BSC}}(\alpha)$. -/
theorem noisyMutualInfo_le_bscCapacity_of_abs_cubeExpect_ge {ι : Type*} [Fintype ι]
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) {b : Ω[ι] → ℝ} (hb : IsBoolValued b)
    (hbias : 49 / 50 ≤ |cubeExpect b|) : noisyMutualInfo α b ≤ bscCapacity α := by
  rw [← noisyIndicatorMutualInfo_half_one_add_eq_noisyMutualInfo]
  let f : Ω[ι] → ℝ := fun x ↦ (1 + b x) / 2
  have hf : ∀ x, f x = 0 ∨ f x = 1 := fun x ↦ by
    rcases hb x with h1 | hm1 <;> [exact Or.inr (by norm_num [f, h1]);
      exact Or.inl (by norm_num [f, hm1])]
  have hexp : cubeExpect f = (1 + cubeExpect b) / 2 := by
    rw [show f = fun x ↦ (1 / 2 : ℝ) * ((fun _ ↦ (1 : ℝ)) x + b x) from funext fun _ ↦ by ring,
      cubeExpect_smul, cubeExpect_add, cubeExpect_const]; ring
  refine noisyIndicatorMutualInfo_le_bscCapacity_of_cubeExpect_le hα0 hα1 hf ?_
  rw [hexp]
  rcases le_abs.mp hbias with hge | hle <;> [exact Or.inr (by linarith); exact Or.inl (by linarith)]

end ExtremeBias

/-! ### Chang–Talagrand Level-1 Inequality and Samorodnitsky's Refined FKN Bounds -/

section RefinedFKN

private lemma one_le_log_inv_of_le_exp_inv {x : ℝ} (hx0 : 0 < x) (hx : x ≤ (Real.exp 1)⁻¹) :
    1 ≤ Real.log (1 / x) := by
  have hexp : Real.exp 1 ≤ 1 / x := (le_div_iff₀ hx0).mpr (by
    have hpos := Real.exp_pos 1; have hmul := mul_le_mul_of_nonneg_left hx hpos.le
    rwa [mul_inv_cancel₀ hpos.ne'] at hmul)
  simpa using Real.log_le_log (Real.exp_pos 1) hexp

/-- **Chang–Talagrand Level-$1$ Logarithmic Inequality**: for $\{0, 1\}$-valued $h$ with
$\delta = \mathbb{E}[h] \le e^{-1}$, $W^1[h] \le 2 e\,\delta^2 \ln(1 / \delta)$. -/
theorem fourierWeight_one_le_mul_sq_log_of_zero_one_valued {ι : Type*} [Fintype ι]
    {h : Ω[ι] → ℝ} (hh : ∀ x, h x = 0 ∨ h x = 1) (hδ : cubeExpect h ≤ (Real.exp 1)⁻¹) :
    fourierWeight 1 h ≤ 2 * Real.exp 1 * cubeExpect h ^ 2 * Real.log (1 / cubeExpect h) := by
  have hh0 : ∀ x, 0 ≤ h x := fun x ↦ by rcases hh x with hx | hx <;> simp [hx]
  rcases eq_or_lt_of_le (cubeExpect_nonneg hh0) with h0 | hδ_pos
  · have hh_zero : h = 0 := funext ((cubeExpect_eq_zero_iff_of_nonneg hh0).mp h0.symm)
    rw [← h0, hh_zero]; simp [fourierWeight_def]
  · set δ : ℝ := cubeExpect h; set L : ℝ := Real.log (1 / δ)
    have hL_ge1 : 1 ≤ L := one_le_log_inv_of_le_exp_inv hδ_pos hδ
    have hden_pos : 0 < 2 * L - 1 := by linarith
    let p : ℝ := 2 * L / (2 * L - 1)
    have hp1 : 1 < p := (one_lt_div hden_pos).mpr (by linarith)
    have hp2 : p ≤ 2 := (div_le_iff₀ hden_pos).mpr (by linarith)
    have hfw := fourierWeight_le_inv_pow_mul_rpow_of_zero_one_valued hh 1 hp1 hp2
    rw [pow_one, show (p - 1)⁻¹ = 2 * L - 1 by dsimp [p]; field_simp [hden_pos.ne']; ring] at hfw
    have hrpow : δ ^ (2 / p) = Real.exp 1 * δ ^ 2 := by
      have hL_ne : L ≠ 0 := by linarith
      have hexp_arg : Real.log δ * (2 / p) = 1 + 2 * Real.log δ := by
        rw [show Real.log δ = -L by dsimp [L]; rw [one_div, Real.log_inv, neg_neg]]
        dsimp [p]; field_simp [hL_ne, hden_pos.ne']; ring
      rw [Real.rpow_def_of_pos hδ_pos, hexp_arg, Real.exp_add,
        show 2 * Real.log δ = Real.log (δ ^ 2) by rw [Real.log_pow]; ring,
        Real.exp_log (sq_pos_of_pos hδ_pos)]
    rw [hrpow] at hfw
    have hle : (2 * L - 1) * (Real.exp 1 * δ ^ 2) ≤ 2 * L * (Real.exp 1 * δ ^ 2) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    exact hfw.trans (hle.trans_eq (by ring))

private lemma sq_mul_log_inv_mono {u v : ℝ} (hu0 : 0 ≤ u) (huv : u ≤ v)
    (hv : v ≤ (Real.exp 1)⁻¹) : u ^ 2 * Real.log (1 / u) ≤ v ^ 2 * Real.log (1 / v) := by
  rcases eq_or_lt_of_le hu0 with rfl | hu_pos
  · simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul]
    rcases eq_or_lt_of_le huv with rfl | hv_pos
    · simp
    · exact mul_nonneg (sq_nonneg v) (by linarith [one_le_log_inv_of_le_exp_inv hv_pos hv])
  · let g : ℝ → ℝ := fun t ↦ -t ^ 2 * Real.log t
    have hg_eq : ∀ {t : ℝ}, t ^ 2 * Real.log (1 / t) = g t := fun {t} ↦ by
      dsimp [g]; rw [one_div, Real.log_inv]; ring
    rw [hg_eq, hg_eq]
    refine monotoneOn_of_hasDerivAt_nonneg (convex_Icc u v)
      (f' := fun t ↦ t * (2 * Real.log (1 / t) - 1)) (fun t ht ↦ ?_) (fun t ht ↦ ?_)
      ⟨le_rfl, huv⟩ ⟨huv, le_rfl⟩ huv
    · have ht_pos : 0 < t := hu_pos.trans_le ht.1
      exact (((hasDerivAt_pow 2 t).fun_neg).fun_mul (Real.hasDerivAt_log ht_pos.ne')).congr_deriv
        (by rw [one_div, Real.log_inv]; field_simp [ht_pos.ne']; ring)
    · have ht_pos : 0 < t := hu_pos.trans_le ht.1
      exact mul_nonneg ht_pos.le
        (by linarith [one_le_log_inv_of_le_exp_inv ht_pos (ht.2.trans hv)])

private lemma fourierWeight_one_le_const_mul_sq_log {ι : Type*} [Fintype ι] {h : Ω[ι] → ℝ}
    (hh : ∀ x, h x = 0 ∨ h x = 1) {c ξ : ℝ} (hc1 : 1 ≤ c) (hξ_pos : 0 < ξ)
    (hcξ : c * ξ ≤ (Real.exp 1)⁻¹) (hexp : cubeExpect h ≤ c * ξ) :
    fourierWeight 1 h ≤ 8 * c ^ 2 * (ξ ^ 2 * Real.log (1 / ξ)) := by
  have hh0 : ∀ x, 0 ≤ h x := fun x ↦ by rcases hh x with hx | hx <;> simp [hx]
  have hexp1_le : Real.exp 1 ≤ 4 := by linarith [Real.exp_one_lt_three]
  have hξ_inv : ξ ≤ (Real.exp 1)⁻¹ := (le_mul_of_one_le_left hξ_pos.le hc1).trans hcξ
  have hlog_nn : 0 ≤ Real.log (1 / ξ) := by linarith [one_le_log_inv_of_le_exp_inv hξ_pos hξ_inv]
  have hlog_c : Real.log (1 / (c * ξ)) ≤ Real.log (1 / ξ) :=
    Real.log_le_log (by positivity) (one_div_le_one_div_of_le hξ_pos
      (le_mul_of_one_le_left hξ_pos.le hc1))
  calc fourierWeight 1 h
      ≤ (2 * Real.exp 1) * (cubeExpect h ^ 2 * Real.log (1 / cubeExpect h)) :=
        (fourierWeight_one_le_mul_sq_log_of_zero_one_valued hh (hexp.trans hcξ)).trans_eq (by ring)
    _ ≤ (2 * Real.exp 1) * ((c * ξ) ^ 2 * Real.log (1 / (c * ξ))) :=
        mul_le_mul_of_nonneg_left (sq_mul_log_inv_mono (cubeExpect_nonneg hh0) hexp hcξ)
          (by positivity)
    _ ≤ (2 * Real.exp 1) * ((c * ξ) ^ 2 * Real.log (1 / ξ)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlog_c (by positivity)) (by positivity)
    _ = (2 * Real.exp 1) * c ^ 2 * (ξ ^ 2 * Real.log (1 / ξ)) := by ring
    _ ≤ 8 * c ^ 2 * (ξ ^ 2 * Real.log (1 / ξ)) := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg c)) (mul_nonneg (sq_nonneg ξ) hlog_nn)

private lemma fourierWeight_one_eq_sum_singleton_local {ι : Type*} [Fintype ι] (f : Ω[ι] → ℝ) :
    fourierWeight 1 f = ∑ i : ι, fourierCoeff f {i} ^ 2 := by
  rw [fourierWeight_def, Finset.powersetCard_one, Finset.sum_map]; rfl

private lemma exists_dominant_coord_of_bounded_bias {ι : Type*} [Fintype ι] {b : Ω[ι] → ℝ}
    (hb : IsBoolValued b) (hbias : |cubeExpect b| ≤ 49 / 50)
    (hξ : highDegFourierWeight b ≤ (Real.exp 1)⁻¹ / 300) :
    ∃ (k : ι) (s : ℝ), (s = 1 ∨ s = -1) ∧
      1 - s * fourierCoeff b {k} ≤ 40 * highDegFourierWeight b := by
  set ξ : ℝ := highDegFourierWeight b
  have hexp1_ge2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hexp_inv : (Real.exp 1)⁻¹ ≤ 1 / 2 :=
    (inv_le_inv₀ (Real.exp_pos 1) zero_lt_two).mpr hexp1_ge2 |>.trans_eq (by norm_num)
  let a₀ : ℝ := cubeExpect b; let S₂ : ℝ := fourierWeight 1 b
  let S₄ : ℝ := ∑ i : ι, fourierCoeff b {i} ^ 4
  have hS₂_eq : S₂ = ∑ i : ι, fourierCoeff b {i} ^ 2 := fourierWeight_one_eq_sum_singleton_local b
  have ha0_S2 : a₀ ^ 2 + S₂ = 1 - ξ := by
    linarith [IsBoolValued.highDegFourierWeight_eq hb]
  have ha0_sq_le : a₀ ^ 2 ≤ (49 / 50 : ℝ) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hbias 2
  have hdef : 4 * a₀ ^ 2 * S₂ + 2 * (S₂ ^ 2 - S₄) ≤ 39 * ξ := by
    have hd := hb.degree_one_defect_le_mul_tail
    rwa [fourierCoeff_empty, ← highDegFourierWeight_def] at hd
  have hS4_le_sq : S₄ ≤ S₂ ^ 2 := by
    rw [hS₂_eq, sq, Finset.sum_mul]; refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [show fourierCoeff b {i} ^ 4 = fourierCoeff b {i} ^ 2 * fourierCoeff b {i} ^ 2 by ring]
    exact mul_le_mul_of_nonneg_left (Finset.single_le_sum (f := fun j : ι ↦ fourierCoeff b {j} ^ 2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)) (sq_nonneg _)
  have ha0_sq_small : a₀ ^ 2 ≤ 39 / 80 := by nlinarith
  have h2S2_ge1 : 1 ≤ 2 * S₂ := by linarith
  have huniv : (Finset.univ : Finset ι).Nonempty := Finset.nonempty_of_ne_empty fun he ↦ by
    have h0 : S₂ = 0 := by rw [hS₂_eq, he, Finset.sum_empty]
    linarith
  obtain ⟨k, _, hk_max⟩ :=
    Finset.exists_max_image Finset.univ (fun i : ι ↦ fourierCoeff b {i} ^ 2) huniv
  let M : ℝ := fourierCoeff b {k} ^ 2
  have hM_le_S2 : M ≤ S₂ := by
    rw [hS₂_eq]; exact Finset.single_le_sum (f := fun j : ι ↦ fourierCoeff b {j} ^ 2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ k)
  have hS4_le_M : S₄ ≤ M * S₂ := by
    rw [hS₂_eq, Finset.mul_sum]; refine Finset.sum_le_sum fun i hi ↦ ?_
    rw [show fourierCoeff b {i} ^ 4 = fourierCoeff b {i} ^ 2 * fourierCoeff b {i} ^ 2 by ring]
    exact mul_le_mul_of_nonneg_right (hk_max i hi) (sq_nonneg _)
  have h1_sub_M : 1 - M ≤ 40 * ξ := by
    have hcomb_nn : 0 ≤ 2 * a₀ ^ 2 + S₂ - M := by linarith [sq_nonneg a₀]
    have hprod : (2 * S₂) * (2 * a₀ ^ 2 + S₂ - M) ≤ 39 * ξ := by nlinarith
    have hgap : 2 * a₀ ^ 2 + S₂ - M ≤ 39 * ξ :=
      (one_mul _).symm.trans_le ((mul_le_mul_of_nonneg_right h2S2_ge1 hcomb_nn).trans hprod)
    linarith [sq_nonneg a₀]
  let s : ℝ := if 0 ≤ fourierCoeff b {k} then 1 else -1
  have hs_mem : s = 1 ∨ s = -1 := by dsimp [s]; split_ifs <;> [exact Or.inl rfl; exact Or.inr rfl]
  have hs_mul : s * fourierCoeff b {k} = |fourierCoeff b {k}| := by
    dsimp [s]; split_ifs with hge
    · rw [one_mul, abs_of_nonneg hge]
    · rw [neg_one_mul, abs_of_neg (lt_of_not_ge hge)]
  have habs_le1 : |fourierCoeff b {k}| ≤ 1 := by
    have hsq1 : |fourierCoeff b {k}| ^ 2 ≤ 1 := by rw [sq_abs]; linarith [sq_nonneg a₀]
    nlinarith [abs_nonneg (fourierCoeff b {k})]
  refine ⟨k, s, hs_mem, ?_⟩; rw [hs_mul]
  have hM_le_abs : M ≤ |fourierCoeff b {k}| := by
    dsimp [M]; rw [← sq_abs]; nlinarith [abs_nonneg (fourierCoeff b {k})]
  linarith

/-- **Refined Friedgut–Kalai–Naor Near-Dictator Fourier Bounds (Samorodnitsky)**: for any finite
index type $\iota$ and Boolean-valued $b$ with $|\mathbb{E}[b]| \le 49 / 50$ and
$\xi = \mathrm{highDegFourierWeight}(b) \le e^{-1} / 300$, there exist $k \in \iota$ and
$s \in \{1, -1\}$ such that $1 - s\,\widehat{b}(\{k\}) \le 300\,\xi$,
$|\mathbb{E}[b]| \le 1000\,\xi \sqrt{\ln(1 / \xi)}$, and
$\widehat{b}(\{k\})^2 \ge 1 - \xi - 10^6\,\xi^2 \ln(1 / \xi)$. -/
theorem exists_signed_dictator_fourier_bounds {ι : Type*} [Fintype ι] {b : Ω[ι] → ℝ}
    (hb : IsBoolValued b) (hbias : |cubeExpect b| ≤ 49 / 50)
    (hξ : highDegFourierWeight b ≤ (Real.exp 1)⁻¹ / 300) :
    ∃ (k : ι) (s : ℝ), (s = 1 ∨ s = -1) ∧
      1 - s * fourierCoeff b {k} ≤ 300 * highDegFourierWeight b ∧
      |cubeExpect b| ≤
        1000 * highDegFourierWeight b * Real.sqrt (Real.log (1 / highDegFourierWeight b)) ∧
      1 - highDegFourierWeight b -
          1000000 * highDegFourierWeight b ^ 2 * Real.log (1 / highDegFourierWeight b) ≤
        fourierCoeff b {k} ^ 2 := by
  classical
  set ξ : ℝ := highDegFourierWeight b
  have hξ_nn : 0 ≤ ξ := highDegFourierWeight_nonneg b
  obtain ⟨k, s, hs_mem, hcorr⟩ := exists_dominant_coord_of_bounded_bias hb hbias hξ
  have hs_sq : s ^ 2 = 1 := by rcases hs_mem with rfl | rfl <;> norm_num
  have hparseval_k : cubeExpect b ^ 2 + fourierCoeff b {k} ^ 2 +
      ∑ j ∈ Finset.univ.erase k, fourierCoeff b {j} ^ 2 = 1 - ξ := by
    have heq := IsBoolValued.highDegFourierWeight_eq hb
    rw [fourierWeight_one_eq_sum_singleton_local,
      ← Finset.add_sum_erase _ _ (Finset.mem_univ k)] at heq; linarith
  rcases eq_or_lt_of_le hξ_nn with hξ0 | hξ_pos
  · have hrest_nn : 0 ≤ ∑ j ∈ Finset.univ.erase k, fourierCoeff b {j} ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hfk_le1 : fourierCoeff b {k} ^ 2 ≤ 1 := by linarith [sq_nonneg (cubeExpect b)]
    have hfk_sq1 : fourierCoeff b {k} ^ 2 = 1 := by
      have hge1 : 1 ≤ (s * fourierCoeff b {k}) ^ 2 := by nlinarith
      have heq_sq : (s * fourierCoeff b {k}) ^ 2 = fourierCoeff b {k} ^ 2 := by
        linear_combination fourierCoeff b {k} ^ 2 * hs_sq
      linarith
    have hb0 : cubeExpect b = 0 := sq_eq_zero_iff.mp (le_antisymm (by linarith) (sq_nonneg _))
    refine ⟨k, s, hs_mem, by linarith, by rw [hb0, ← hξ0]; simp, ?_⟩
    rw [← hξ0, hfk_sq1]; norm_num
  · let d : Ω[ι] → ℝ := fun x ↦ (1 - s * b x * σ (x k)) / 2
    have hd_01 : ∀ x, d x = 0 ∨ d x = 1 := fun x ↦ by
      dsimp [d]
      rcases hs_mem with rfl | rfl <;> rcases hb x with hbx | hbx <;>
        rcases boolSign_eq_one_or_neg_one (x k) with hxk | hxk <;> rw [hbx, hxk] <;> norm_num
    have hd_nn : ∀ x, 0 ≤ d x := fun x ↦ by rcases hd_01 x with hx | hx <;> simp [hx]
    have hb_inv : ∀ x, b x = s * (1 - 2 * d x) * σ (x k) := fun x ↦ by
      dsimp [d]
      linear_combination -b x * hs_sq - s ^ 2 * b x * CommunicationComplexity.boolSign_sq (x k)
    have hd_exp : cubeExpect d = (1 - s * fourierCoeff b {k}) / 2 := by
      rw [show d = fun x ↦ (1 / 2 : ℝ) * ((fun _ ↦ (1 : ℝ)) x - s * (b x * walshChar {k} x)) from
        funext fun x ↦ by dsimp [d]; rw [walshChar_singleton]; ring,
        cubeExpect_smul, cubeExpect_sub, cubeExpect_const, cubeExpect_smul,
        ← cubeInner_def, ← fourierCoeff_def]; ring
    have hd_exp_le : cubeExpect d ≤ 20 * ξ := by linarith
    have ha0_sq_le_fw : cubeExpect b ^ 2 ≤ 4 * fourierWeight 1 d := by
      have hfcd_k : fourierCoeff d {k} = -(s / 2) * cubeExpect b := by
        rw [fourierCoeff_def, cubeInner_def,
          show (fun x : Ω[ι] ↦ d x * walshChar {k} x) =
            fun x ↦ (1 / 2 : ℝ) * walshChar {k} x - (s / 2) * b x from funext fun x ↦ by
            dsimp [d]; rw [walshChar_singleton]
            linear_combination -(s / 2) * b x * CommunicationComplexity.boolSign_sq (x k),
          cubeExpect_sub, cubeExpect_smul, cubeExpect_smul]
        have hwc0 : cubeExpect (walshChar ({k} : Finset ι)) = 0 := by
          rw [← fourierCoeff_empty, fourierCoeff_def, cubeInner_comm, ← fourierCoeff_def,
            fourierCoeff_walshChar]; simp
        rw [hwc0]; ring
      have hsq_b : cubeExpect b ^ 2 = 4 * fourierCoeff d {k} ^ 2 := by
        rw [hfcd_k]; linear_combination -cubeExpect b ^ 2 * hs_sq
      rw [hsq_b, fourierWeight_one_eq_sum_singleton_local]
      exact mul_le_mul_of_nonneg_left
        (Finset.single_le_sum (f := fun j : ι ↦ fourierCoeff d {j} ^ 2)
          (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ k)) (by norm_num)
    let d₀ : Ω[ι] → ℝ := fun x ↦ d (@Function.update _ _ (Classical.decEq ι) x k false)
    let d₁ : Ω[ι] → ℝ := fun x ↦ d (@Function.update _ _ (Classical.decEq ι) x k true)
    have hd_split : cubeExpect d = (cubeExpect d₀ + cubeExpect d₁) / 2 := by
      rw [cubeExpect_split_coord k d,
        show (fun x : Ω[ι] ↦ (d₀ x + d₁ x) / 2) = fun x ↦ (1 / 2 : ℝ) * (d₀ x + d₁ x) from
          funext fun _ ↦ by ring, cubeExpect_smul, cubeExpect_add]; ring
    have hd0_exp_le : cubeExpect d₀ ≤ 40 * ξ := by
      linarith [cubeExpect_nonneg (f := d₁) fun _ ↦ hd_nn _]
    have hd1_exp_le : cubeExpect d₁ ≤ 40 * ξ := by
      linarith [cubeExpect_nonneg (f := d₀) fun _ ↦ hd_nn _]
    have hsum_erase : ∑ j ∈ Finset.univ.erase k, fourierCoeff b {j} ^ 2 ≤
        2 * (fourierWeight 1 d₀ + fourierWeight 1 d₁) := by
      have hpt_le : ∀ j ∈ Finset.univ.erase k,
          fourierCoeff b {j} ^ 2 ≤ 2 * (fourierCoeff d₀ {j} ^ 2 + fourierCoeff d₁ {j} ^ 2) := by
        intro j hj
        have hjk : j ≠ k := Finset.ne_of_mem_erase hj
        have hfc : fourierCoeff b {j} = -s * (fourierCoeff d₀ {j} - fourierCoeff d₁ {j}) := by
          rw [fourierCoeff_def, cubeInner_def, cubeExpect_split_coord k]
          have hpt : (fun x : Ω[ι] ↦
              (b (@Function.update _ _ (Classical.decEq ι) x k false) *
                walshChar {j} (@Function.update _ _ (Classical.decEq ι) x k false) +
              b (@Function.update _ _ (Classical.decEq ι) x k true) *
                walshChar {j} (@Function.update _ _ (Classical.decEq ι) x k true)) / 2) =
              fun x ↦ -s * (d₀ x * walshChar {j} x - d₁ x * walshChar {j} x) := funext fun x ↦ by
            rw [hb_inv, hb_inv, walshChar_singleton, walshChar_singleton, walshChar_singleton,
              @Function.update_self _ _ (Classical.decEq ι),
              @Function.update_self _ _ (Classical.decEq ι),
              @Function.update_of_ne _ _ (Classical.decEq ι) _ _ hjk,
              @Function.update_of_ne _ _ (Classical.decEq ι) _ _ hjk,
              boolSign_false, boolSign_true]; dsimp [d₀, d₁]; ring
          rw [hpt, cubeExpect_smul, cubeExpect_sub, ← cubeInner_def, ← cubeInner_def,
            ← fourierCoeff_def, ← fourierCoeff_def]
        rw [hfc, show (-s * (fourierCoeff d₀ {j} - fourierCoeff d₁ {j})) ^ 2 =
          (fourierCoeff d₀ {j} - fourierCoeff d₁ {j}) ^ 2 by
            linear_combination (fourierCoeff d₀ {j} - fourierCoeff d₁ {j}) ^ 2 * hs_sq]
        nlinarith [sq_nonneg (fourierCoeff d₀ {j} + fourierCoeff d₁ {j})]
      calc ∑ j ∈ Finset.univ.erase k, fourierCoeff b {j} ^ 2
          ≤ ∑ j ∈ Finset.univ.erase k, 2 * (fourierCoeff d₀ {j} ^ 2 + fourierCoeff d₁ {j} ^ 2) :=
            Finset.sum_le_sum hpt_le
        _ ≤ ∑ j : ι, 2 * (fourierCoeff d₀ {j} ^ 2 + fourierCoeff d₁ {j} ^ 2) :=
            Finset.sum_le_univ_sum_of_nonneg fun _ ↦ by positivity
        _ = 2 * (fourierWeight 1 d₀ + fourierWeight 1 d₁) := by
            rw [← Finset.mul_sum, Finset.sum_add_distrib,
              fourierWeight_one_eq_sum_singleton_local, fourierWeight_one_eq_sum_singleton_local]
    have h20_exp : 20 * ξ ≤ (Real.exp 1)⁻¹ := by linarith [inv_pos.mpr (Real.exp_pos 1)]
    have h40_exp : 40 * ξ ≤ (Real.exp 1)⁻¹ := by linarith [inv_pos.mpr (Real.exp_pos 1)]
    have hξ_inv : ξ ≤ (Real.exp 1)⁻¹ := by linarith [inv_pos.mpr (Real.exp_pos 1)]
    have hlog_nn : 0 ≤ Real.log (1 / ξ) := by linarith [one_le_log_inv_of_le_exp_inv hξ_pos hξ_inv]
    have hfw_d : fourierWeight 1 d ≤ 3200 * (ξ ^ 2 * Real.log (1 / ξ)) := by
      simpa only [show 8 * (20 : ℝ) ^ 2 = 3200 by norm_num] using
        fourierWeight_one_le_const_mul_sq_log hd_01 (by norm_num) hξ_pos h20_exp hd_exp_le
    have hfw_d0 : fourierWeight 1 d₀ ≤ 12800 * (ξ ^ 2 * Real.log (1 / ξ)) := by
      simpa only [show 8 * (40 : ℝ) ^ 2 = 12800 by norm_num] using
        fourierWeight_one_le_const_mul_sq_log (fun _ ↦ hd_01 _) (by norm_num) hξ_pos h40_exp
          hd0_exp_le
    have hfw_d1 : fourierWeight 1 d₁ ≤ 12800 * (ξ ^ 2 * Real.log (1 / ξ)) := by
      simpa only [show 8 * (40 : ℝ) ^ 2 = 12800 by norm_num] using
        fourierWeight_one_le_const_mul_sq_log (fun _ ↦ hd_01 _) (by norm_num) hξ_pos h40_exp
          hd1_exp_le
    have hξ2_log_nn : 0 ≤ ξ ^ 2 * Real.log (1 / ξ) := mul_nonneg (sq_nonneg ξ) hlog_nn
    refine ⟨k, s, hs_mem, by linarith, ?_, by linarith⟩
    have hsq_bound : cubeExpect b ^ 2 ≤ (1000 * ξ * Real.sqrt (Real.log (1 / ξ))) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt hlog_nn]; linarith
    calc |cubeExpect b| = Real.sqrt (cubeExpect b ^ 2) := (Real.sqrt_sq_eq_abs _).symm
      _ ≤ Real.sqrt ((1000 * ξ * Real.sqrt (Real.log (1 / ξ))) ^ 2) := Real.sqrt_le_sqrt hsq_bound
      _ = 1000 * ξ * Real.sqrt (Real.log (1 / ξ)) := Real.sqrt_sq (by positivity)

end RefinedFKN

end PaperLib.BooleanFunction
