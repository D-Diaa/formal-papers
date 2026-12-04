module

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Probability.Distributions.Gaussian.Real

import Mathlib.Probability.Kernel.Composition.Prod

/-!
# Additive White Gaussian Noise Channels, Power-Constrained Block Codes, and Capacity

This module defines real-valued memoryless additive white Gaussian noise (AWGN) channels,
their $n$-letter memoryless product laws and disturbed extensions, Euclidean average block-power
constraints, measurable deterministic block codes, decoding error probabilities, and the real
Shannon–Hartley capacity formulas in nats and bits per channel use.

## Main declarations

* `PaperLib.InformationTheory.GaussianChannel`: scalar memoryless AWGN channel parameterized by
  real channel gain $h \in \mathbb{R}$ and additive noise variance $N \in \mathbb{R}_{\ge 0}$,
  with standard and unit-gain constructors.
* `PaperLib.InformationTheory.GaussianChannel.kernel`,
  `PaperLib.InformationTheory.GaussianChannel.blockMeasure`,
  `PaperLib.InformationTheory.GaussianChannel.blockKernel`,
  `PaperLib.InformationTheory.GaussianChannel.disturbedBlockMeasure`: Markov transition kernels
  and $n$-letter product Gaussian output measures with optional additive interference trajectories.
* `PaperLib.InformationTheory.SatisfiesBlockPower`, `PaperLib.InformationTheory.PowerBlockCode`:
  average block-power constraint $\sum_{t=0}^{n-1} x_t^2 \le n P$ and measurable deterministic
  $(n, M)$ block codes.
* `PaperLib.InformationTheory.awgnCodeWordError`, `PaperLib.InformationTheory.awgnAvgBlockError`,
  `PaperLib.InformationTheory.awgnMaxBlockError`,
  `PaperLib.InformationTheory.disturbedCodeWordError`,
  `PaperLib.InformationTheory.disturbedAvgBlockError`: codeword, average, and maximum block
  decoding error probabilities.
* `PaperLib.InformationTheory.gaussianCapacityNats`,
  `PaperLib.InformationTheory.gaussianCapacityBits`: Gaussian channel capacity functions
  $\frac{1}{2} \log(1 + \mathrm{snr})$ and $\frac{1}{2} \log_2(1 + \mathrm{snr})$.
* `PaperLib.InformationTheory.antipodalBlockCode`: explicit two-message antipodal block code
  witnessing non-vacuity of `PowerBlockCode` for arbitrary $n \in \mathbb{N}$ and $P \ge 0$.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory Real Set

namespace PaperLib.InformationTheory

/-! ### Scalar and block AWGN channels -/

section ChannelDefs

/-- A scalar memoryless additive white Gaussian noise (AWGN) channel $Y = h X + Z$,
parameterized by a real channel gain `gain` ($h \in \mathbb{R}$) and noise variance
`noiseVar` ($N \in \mathbb{R}_{\ge 0}$). -/
@[ext]
structure GaussianChannel where
  /-- Multiplicative real channel gain $h$. -/
  gain : ℝ
  /-- Additive white Gaussian noise variance $N \in \mathbb{R}_{\ge 0}$. -/
  noiseVar : ℝ≥0

/-- Standard unit-noise AWGN channel $Y = h X + Z$ with $Z \sim \mathcal{N}(0, 1)$. -/
def GaussianChannel.standard (h : ℝ) : GaussianChannel :=
  ⟨h, 1⟩

/-- Unit-gain AWGN channel $Y = X + Z$ with $Z \sim \mathcal{N}(0, N)$. -/
def GaussianChannel.unitGain (N : ℝ≥0) : GaussianChannel :=
  ⟨1, N⟩

@[simp, grind =]
theorem GaussianChannel.standard_gain (h : ℝ) : (GaussianChannel.standard h).gain = h := by
  rfl

@[simp, grind =]
theorem GaussianChannel.standard_noiseVar (h : ℝ) :
    (GaussianChannel.standard h).noiseVar = 1 := by
  rfl

@[simp, grind =]
theorem GaussianChannel.unitGain_gain (N : ℝ≥0) : (GaussianChannel.unitGain N).gain = 1 := by
  rfl

@[simp, grind =]
theorem GaussianChannel.unitGain_noiseVar (N : ℝ≥0) :
    (GaussianChannel.unitGain N).noiseVar = N := by
  rfl

/-- Single-letter Markov transition kernel `x ↦ gaussianReal (W.gain * x) W.noiseVar` of an AWGN
channel `W`. -/
def GaussianChannel.kernel (W : GaussianChannel) : Kernel ℝ ℝ :=
  Kernel.mk (fun x ↦ ProbabilityTheory.gaussianReal (W.gain * x) W.noiseVar)
    (measurable_gaussianReal.comp ((measurable_const_mul W.gain).prodMk measurable_const))

/-- Definitional unfolding of `GaussianChannel.kernel`. -/
theorem GaussianChannel.kernel_def (W : GaussianChannel) :
    W.kernel = Kernel.mk (fun x ↦ ProbabilityTheory.gaussianReal (W.gain * x) W.noiseVar)
      (measurable_gaussianReal.comp ((measurable_const_mul W.gain).prodMk measurable_const)) := by
  rfl

/-- Evaluation of `W.kernel` at input `x : ℝ`. -/
@[simp, grind =]
theorem GaussianChannel.kernel_apply (W : GaussianChannel) (x : ℝ) :
    W.kernel x = ProbabilityTheory.gaussianReal (W.gain * x) W.noiseVar := by
  rfl

instance instIsMarkovKernelGaussianChannelKernel (W : GaussianChannel) :
    IsMarkovKernel W.kernel :=
  ⟨fun x ↦ by rw [GaussianChannel.kernel_apply]; infer_instance⟩

/-- $n$-letter memoryless output law of `W` given input word `x : Fin n → ℝ`. -/
def GaussianChannel.blockMeasure (W : GaussianChannel) (n : ℕ) (x : Fin n → ℝ) :
    Measure (Fin n → ℝ) :=
  Measure.pi fun t ↦ ProbabilityTheory.gaussianReal (W.gain * x t) W.noiseVar

/-- Definitional unfolding of `GaussianChannel.blockMeasure`. -/
theorem GaussianChannel.blockMeasure_def (W : GaussianChannel) (n : ℕ) (x : Fin n → ℝ) :
    W.blockMeasure n x =
      Measure.pi fun t ↦ ProbabilityTheory.gaussianReal (W.gain * x t) W.noiseVar := by
  rfl

instance instIsProbabilityMeasureBlockMeasure (W : GaussianChannel) (n : ℕ) (x : Fin n → ℝ) :
    IsProbabilityMeasure (W.blockMeasure n x) := by
  rw [GaussianChannel.blockMeasure_def]
  infer_instance

/-- Measurability of the $n$-letter AWGN output measure `W.blockMeasure n` as a map
`(Fin n → ℝ) → Measure (Fin n → ℝ)`. -/
theorem GaussianChannel.measurable_blockMeasure (W : GaussianChannel) :
    ∀ n : ℕ, Measurable (W.blockMeasure n)
  | 0 => by
    refine Measure.measurable_of_measurable_coe _ fun s _ ↦ ?_
    rcases s.eq_empty_or_nonempty with rfl | hne
    · simp
    · rw [Subsingleton.eq_univ_of_nonempty hne]
      simp [measure_univ]
  | n + 1 => by
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) 0
    let κ₀ : Kernel (Fin (n + 1) → ℝ) ℝ :=
      W.kernel.comap (fun x : Fin (n + 1) → ℝ ↦ x 0) (measurable_pi_apply 0)
    let κn : Kernel (Fin n → ℝ) (Fin n → ℝ) :=
      Kernel.mk (W.blockMeasure n) (W.measurable_blockMeasure n)
    have : IsMarkovKernel κn := ⟨fun z ↦ by dsimp [κn]; infer_instance⟩
    let κ₁ : Kernel (Fin (n + 1) → ℝ) (Fin n → ℝ) :=
      κn.comap Fin.tail (Measurable.of_eval fun i : Fin n ↦ measurable_pi_apply i.succ)
    have h_eq : W.blockMeasure (n + 1) = fun x ↦ ((κ₀ ×ₖ κ₁) x).map e.symm := by
      funext x
      have hmp := measurePreserving_piFinSuccAbove
        (fun t : Fin (n + 1) ↦ ProbabilityTheory.gaussianReal (W.gain * x t) W.noiseVar) 0
      have hpi : (Measure.pi fun t : Fin (n + 1) ↦
            ProbabilityTheory.gaussianReal (W.gain * x t) W.noiseVar) =
          ((ProbabilityTheory.gaussianReal (W.gain * x 0) W.noiseVar).prod
            (Measure.pi fun j : Fin n ↦
              ProbabilityTheory.gaussianReal (W.gain * x (Fin.succAbove 0 j)) W.noiseVar)).map
            e.symm := by
        rw [← hmp.map_eq, Measure.map_map e.symm.measurable e.measurable]
        simp
      rw [GaussianChannel.blockMeasure_def, hpi]
      congr 1
      rw [Kernel.prod_apply]
      congr 1
    rw [h_eq]
    exact (Measure.measurable_map _ e.symm.measurable).comp (Kernel.measurable (κ₀ ×ₖ κ₁))

/-- $n$-letter memoryless transition kernel `Fin n → ℝ ⇝ Fin n → ℝ` of `W`. -/
def GaussianChannel.blockKernel (W : GaussianChannel) (n : ℕ) :
    Kernel (Fin n → ℝ) (Fin n → ℝ) :=
  Kernel.mk (W.blockMeasure n) (W.measurable_blockMeasure n)

/-- Definitional unfolding of `GaussianChannel.blockKernel`. -/
theorem GaussianChannel.blockKernel_def (W : GaussianChannel) (n : ℕ) :
    W.blockKernel n = Kernel.mk (W.blockMeasure n) (W.measurable_blockMeasure n) := by
  rfl

/-- Evaluation of `W.blockKernel n` at `x : Fin n → ℝ` agrees with `W.blockMeasure n x`. -/
@[simp, grind =]
theorem GaussianChannel.blockKernel_apply (W : GaussianChannel) (n : ℕ) (x : Fin n → ℝ) :
    W.blockKernel n x = W.blockMeasure n x := by
  rfl

instance instIsMarkovKernelBlockKernel (W : GaussianChannel) (n : ℕ) :
    IsMarkovKernel (W.blockKernel n) :=
  ⟨fun x ↦ by rw [GaussianChannel.blockKernel_apply]; infer_instance⟩

/-- $n$-letter AWGN output measure under an additive disturbance trajectory `e : Fin n → ℝ`,
modeling $Y_t = h x_t + e_t + Z_t$ with $Z_t \stackrel{\mathrm{i.i.d.}}{\sim} \mathcal{N}(0, N)$. -/
def GaussianChannel.disturbedBlockMeasure (W : GaussianChannel) (n : ℕ) (e x : Fin n → ℝ) :
    Measure (Fin n → ℝ) :=
  Measure.pi fun t ↦ ProbabilityTheory.gaussianReal (W.gain * x t + e t) W.noiseVar

/-- Definitional unfolding of `GaussianChannel.disturbedBlockMeasure`. -/
theorem GaussianChannel.disturbedBlockMeasure_def (W : GaussianChannel) (n : ℕ)
    (e x : Fin n → ℝ) :
    W.disturbedBlockMeasure n e x =
      Measure.pi fun t ↦ ProbabilityTheory.gaussianReal (W.gain * x t + e t) W.noiseVar := by
  rfl

/-- At zero disturbance `e = 0`, `W.disturbedBlockMeasure n 0 x` equals `W.blockMeasure n x`. -/
@[simp, grind =]
theorem GaussianChannel.disturbedBlockMeasure_zero (W : GaussianChannel) (n : ℕ)
    (x : Fin n → ℝ) :
    W.disturbedBlockMeasure n 0 x = W.blockMeasure n x := by
  simp [GaussianChannel.disturbedBlockMeasure_def, GaussianChannel.blockMeasure_def]

instance instIsProbabilityMeasureDisturbedBlockMeasure (W : GaussianChannel) (n : ℕ)
    (e x : Fin n → ℝ) : IsProbabilityMeasure (W.disturbedBlockMeasure n e x) := by
  rw [GaussianChannel.disturbedBlockMeasure_def]
  infer_instance

end ChannelDefs

/-! ### Power constraint, deterministic block codes, and decoding errors -/

section BlockCodes

/-- Average block-power constraint $\sum_{t=0}^{n-1} x_t^2 \le n P$ for a length-$n$ real word
`x : Fin n → ℝ`. Written in multiplicative form so $n = 0$ avoids division totalization. -/
def SatisfiesBlockPower (n : ℕ) (P : ℝ) (x : Fin n → ℝ) : Prop :=
  (∑ t : Fin n, (x t) ^ 2) ≤ (n : ℝ) * P

/-- Definitional unfolding of `SatisfiesBlockPower`. -/
theorem satisfiesBlockPower_def (n : ℕ) (P : ℝ) (x : Fin n → ℝ) :
    SatisfiesBlockPower n P x = ((∑ t : Fin n, (x t) ^ 2) ≤ (n : ℝ) * P) := by
  rfl

/-- Equivalence between `SatisfiesBlockPower n P x` and the average-power form
`(∑ t, (x t) ^ 2) / n ≤ P` for positive blocklength `0 < n`. -/
theorem satisfiesBlockPower_iff_div {n : ℕ} (hn : 0 < n) (P : ℝ) (x : Fin n → ℝ) :
    SatisfiesBlockPower n P x ↔ (∑ t : Fin n, (x t) ^ 2) / (n : ℝ) ≤ P := by
  rw [satisfiesBlockPower_def, div_le_iff₀ (Nat.cast_pos.mpr hn), mul_comm]

/-- The zero word satisfies `SatisfiesBlockPower n P` for every nonnegative power budget `0 ≤ P`. -/
@[simp]
theorem satisfiesBlockPower_zero (n : ℕ) {P : ℝ} (hP : 0 ≤ P) :
    SatisfiesBlockPower n P 0 := by
  rw [satisfiesBlockPower_def]
  simp [mul_nonneg (Nat.cast_nonneg n) hP]

/-- Scaling a word by `c : ℝ` scales its block power bound by `c ^ 2`. -/
theorem satisfiesBlockPower_smul {n : ℕ} {P : ℝ} (c : ℝ) {x : Fin n → ℝ}
    (hx : SatisfiesBlockPower n P x) :
    SatisfiesBlockPower n (c ^ 2 * P) (fun t ↦ c * x t) := by
  rw [satisfiesBlockPower_def] at hx ⊢
  have hsum : (∑ t : Fin n, (c * x t) ^ 2) = c ^ 2 * ∑ t : Fin n, (x t) ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun t _ ↦ by ring
  rw [hsum]
  calc
    c ^ 2 * ∑ t : Fin n, (x t) ^ 2
        ≤ c ^ 2 * ((n : ℝ) * P) := mul_le_mul_of_nonneg_left hx (sq_nonneg c)
    _ = (n : ℝ) * (c ^ 2 * P) := by ring

/-- Deterministic measurable $(n, M)$ block code with block power bound `P`. -/
@[ext]
structure PowerBlockCode (n M : ℕ) (P : ℝ) where
  /-- Codebook encoder mapping each message index `m : Fin M` to a length-$n$ real codeword. -/
  encode : Fin M → (Fin n → ℝ)
  /-- Measurable block decoder mapping received outputs in `Fin n → ℝ` to `Fin M`. -/
  decode : (Fin n → ℝ) → Fin M
  /-- Measurability of `decode` with respect to the product Borel $\sigma$-algebra. -/
  decode_measurable : Measurable decode
  /-- Every codeword satisfies the block power bound `P`. -/
  power_le : ∀ m : Fin M, SatisfiesBlockPower n P (encode m)

/-- Codeword decoding error probability $\mathbb{P}[g(Y^n) \ne m \mid X^n = x(m)]$ over the AWGN
channel `W`. -/
def awgnCodeWordError (W : GaussianChannel) {n M : ℕ} {P : ℝ}
    (C : PowerBlockCode n M P) (m : Fin M) : ℝ :=
  (W.blockMeasure n (C.encode m)).real {y | C.decode y ≠ m}

/-- Definitional unfolding of `awgnCodeWordError`. -/
theorem awgnCodeWordError_def (W : GaussianChannel) {n M : ℕ} {P : ℝ}
    (C : PowerBlockCode n M P) (m : Fin M) :
    awgnCodeWordError W C m = (W.blockMeasure n (C.encode m)).real {y | C.decode y ≠ m} := by
  rfl

/-- Average block decoding error probability across uniformly chosen messages in `Fin M`. -/
def awgnAvgBlockError (W : GaussianChannel) {n M : ℕ} {P : ℝ}
    (C : PowerBlockCode n M P) : ℝ :=
  (∑ m : Fin M, awgnCodeWordError W C m) / (M : ℝ)

/-- Definitional unfolding of `awgnAvgBlockError`. -/
theorem awgnAvgBlockError_def (W : GaussianChannel) {n M : ℕ} {P : ℝ}
    (C : PowerBlockCode n M P) :
    awgnAvgBlockError W C = (∑ m : Fin M, awgnCodeWordError W C m) / (M : ℝ) := by
  rfl

/-- Maximum block decoding error probability over messages `m : Fin M`. -/
def awgnMaxBlockError (W : GaussianChannel) {n M : ℕ} {P : ℝ}
    (C : PowerBlockCode n M P) : ℝ :=
  sSup (Set.range fun m : Fin M ↦ awgnCodeWordError W C m)

/-- Definitional unfolding of `awgnMaxBlockError`. -/
theorem awgnMaxBlockError_def (W : GaussianChannel) {n M : ℕ} {P : ℝ}
    (C : PowerBlockCode n M P) :
    awgnMaxBlockError W C = sSup (Set.range fun m : Fin M ↦ awgnCodeWordError W C m) := by
  rfl

/-- Codeword decoding error probability over `W` with additive disturbance trajectory `e`. -/
def disturbedCodeWordError (W : GaussianChannel) {n M : ℕ} {P : ℝ}
    (C : PowerBlockCode n M P) (e : Fin n → ℝ) (m : Fin M) : ℝ :=
  (W.disturbedBlockMeasure n e (C.encode m)).real {y | C.decode y ≠ m}

/-- Definitional unfolding of `disturbedCodeWordError`. -/
theorem disturbedCodeWordError_def (W : GaussianChannel) {n M : ℕ} {P : ℝ}
    (C : PowerBlockCode n M P) (e : Fin n → ℝ) (m : Fin M) :
    disturbedCodeWordError W C e m =
      (W.disturbedBlockMeasure n e (C.encode m)).real {y | C.decode y ≠ m} := by
  rfl

/-- Average block decoding error probability over `W` with additive disturbance trajectory `e`. -/
def disturbedAvgBlockError (W : GaussianChannel) {n M : ℕ} {P : ℝ}
    (C : PowerBlockCode n M P) (e : Fin n → ℝ) : ℝ :=
  (∑ m : Fin M, disturbedCodeWordError W C e m) / (M : ℝ)

/-- Definitional unfolding of `disturbedAvgBlockError`. -/
theorem disturbedAvgBlockError_def (W : GaussianChannel) {n M : ℕ} {P : ℝ}
    (C : PowerBlockCode n M P) (e : Fin n → ℝ) :
    disturbedAvgBlockError W C e =
      (∑ m : Fin M, disturbedCodeWordError W C e m) / (M : ℝ) := by
  rfl

@[simp, grind =]
theorem disturbedCodeWordError_zero (W : GaussianChannel) {n M : ℕ} {P : ℝ}
    (C : PowerBlockCode n M P) (m : Fin M) :
    disturbedCodeWordError W C 0 m = awgnCodeWordError W C m := by
  simp [disturbedCodeWordError_def, awgnCodeWordError_def]

@[simp, grind =]
theorem disturbedAvgBlockError_zero (W : GaussianChannel) {n M : ℕ} {P : ℝ}
    (C : PowerBlockCode n M P) :
    disturbedAvgBlockError W C 0 = awgnAvgBlockError W C := by
  simp [disturbedAvgBlockError_def, awgnAvgBlockError_def]

theorem awgnCodeWordError_nonneg (W : GaussianChannel) {n M : ℕ} {P : ℝ}
    (C : PowerBlockCode n M P) (m : Fin M) :
    0 ≤ awgnCodeWordError W C m :=
  measureReal_nonneg

theorem awgnCodeWordError_le_one (W : GaussianChannel) {n M : ℕ} {P : ℝ}
    (C : PowerBlockCode n M P) (m : Fin M) :
    awgnCodeWordError W C m ≤ 1 :=
  measureReal_le_one

theorem awgnAvgBlockError_nonneg (W : GaussianChannel) {n M : ℕ} {P : ℝ}
    (C : PowerBlockCode n M P) :
    0 ≤ awgnAvgBlockError W C := by
  rw [awgnAvgBlockError_def]
  exact div_nonneg (Finset.sum_nonneg fun m _ ↦ awgnCodeWordError_nonneg W C m)
    (Nat.cast_nonneg M)

theorem disturbedCodeWordError_nonneg (W : GaussianChannel) {n M : ℕ} {P : ℝ}
    (C : PowerBlockCode n M P) (e : Fin n → ℝ) (m : Fin M) :
    0 ≤ disturbedCodeWordError W C e m :=
  measureReal_nonneg

theorem disturbedCodeWordError_le_one (W : GaussianChannel) {n M : ℕ} {P : ℝ}
    (C : PowerBlockCode n M P) (e : Fin n → ℝ) (m : Fin M) :
    disturbedCodeWordError W C e m ≤ 1 :=
  measureReal_le_one

theorem disturbedAvgBlockError_nonneg (W : GaussianChannel) {n M : ℕ} {P : ℝ}
    (C : PowerBlockCode n M P) (e : Fin n → ℝ) :
    0 ≤ disturbedAvgBlockError W C e := by
  rw [disturbedAvgBlockError_def]
  exact div_nonneg (Finset.sum_nonneg fun m _ ↦ disturbedCodeWordError_nonneg W C e m)
    (Nat.cast_nonneg M)

end BlockCodes

/-! ### Gaussian capacity formulas and concrete block-code witnesses -/

section CapacityAndWitnesses

/-- Scalar real AWGN channel capacity in nats per channel use,
$C_{\mathrm{nat}}(\mathrm{snr}) = \frac{1}{2} \log(1 + \mathrm{snr})$. -/
def gaussianCapacityNats (snr : ℝ) : ℝ :=
  2⁻¹ * Real.log (1 + snr)

/-- Definitional unfolding of `gaussianCapacityNats`. -/
theorem gaussianCapacityNats_def (snr : ℝ) :
    gaussianCapacityNats snr = 2⁻¹ * Real.log (1 + snr) := by
  rfl

/-- Scalar real AWGN channel capacity in bits per channel use,
$C_{\mathrm{bit}}(\mathrm{snr}) = \frac{1}{2} \log_2(1 + \mathrm{snr})$. -/
def gaussianCapacityBits (snr : ℝ) : ℝ :=
  2⁻¹ * Real.logb 2 (1 + snr)

/-- Definitional unfolding of `gaussianCapacityBits`. -/
theorem gaussianCapacityBits_def (snr : ℝ) :
    gaussianCapacityBits snr = 2⁻¹ * Real.logb 2 (1 + snr) := by
  rfl

/-- Nonnegativity of `gaussianCapacityNats snr` for `0 ≤ snr`. -/
theorem gaussianCapacityNats_nonneg {snr : ℝ} (hsnr : 0 ≤ snr) :
    0 ≤ gaussianCapacityNats snr := by
  rw [gaussianCapacityNats_def]
  exact mul_nonneg (by positivity) (Real.log_nonneg (by linarith))

/-- Nonnegativity of `gaussianCapacityBits snr` for `0 ≤ snr`. -/
theorem gaussianCapacityBits_nonneg {snr : ℝ} (hsnr : 0 ≤ snr) :
    0 ≤ gaussianCapacityBits snr := by
  rw [gaussianCapacityBits_def]
  exact mul_nonneg (by positivity) (Real.logb_nonneg (by norm_num) (by linarith))

/-- Conversion between bit and nat Gaussian capacities:
`gaussianCapacityBits snr * Real.log 2 = gaussianCapacityNats snr`. -/
theorem gaussianCapacityBits_mul_log_two (snr : ℝ) :
    gaussianCapacityBits snr * Real.log 2 = gaussianCapacityNats snr := by
  rw [gaussianCapacityBits_def, gaussianCapacityNats_def, Real.logb]
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  field_simp [hlog2]

/-- Explicit two-message antipodal repetition block code of length `n` and power `P ≥ 0`,
witnessing non-vacuity of `PowerBlockCode n 2 P`. -/
def antipodalBlockCode (n : ℕ) {P : ℝ} (hP : 0 ≤ P) : PowerBlockCode n 2 P where
  encode m := fun _ ↦ if m = 0 then -Real.sqrt P else Real.sqrt P
  decode y := if 0 ≤ ∑ t : Fin n, y t then 1 else 0
  decode_measurable := by
    have hsum : Measurable (fun y : Fin n → ℝ ↦ ∑ t : Fin n, y t) :=
      Finset.measurable_sum Finset.univ fun t _ ↦ measurable_pi_apply t
    exact Measurable.ite (measurableSet_le measurable_const hsum) measurable_const measurable_const
  power_le m := by
    rw [satisfiesBlockPower_def, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    split_ifs <;> simp [Real.sq_sqrt hP]

end CapacityAndWitnesses

end PaperLib.InformationTheory

end
