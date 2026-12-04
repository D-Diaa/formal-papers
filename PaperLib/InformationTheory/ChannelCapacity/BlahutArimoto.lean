module

public import PaperLib.InformationTheory.ChannelCapacity.Defs

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Blahut–Arimoto Alternating Maximization for Discrete Channel Capacity

The Blahut–Arimoto alternating maximization algorithm for computing the single-letter information
capacity $C(W) = \sup_{p \in \mathrm{PMF}\,X} I(p, W)$ of a discrete memoryless channel
$W : X \to \mathrm{PMF}\,Y$ on finite alphabets:
1. Bayes posterior update `blahutArimotoPosterior` maximizing the variational lower bound
   `blahutArimotoSurrogate` over reverse channels $\Phi : Y \to \mathrm{PMF}\,X$ at fixed input
   law $Q$;
2. exponential-tilt input update `blahutArimotoNextInput` via unnormalized gain weights
   `blahutArimotoGain` maximizing `blahutArimotoSurrogate` over $Q \in \mathrm{PMF}\,X$ at fixed
   $\Phi$;
3. full-support preservation and monotone ascent $I(Q^{(l)}, W) \le I(Q^{(l+1)}, W)$ of the
   Blahut–Arimoto iterate sequence `blahutArimotoSeq`;
4. the Blahut–Arimoto multiplier `blahutArimotoMultiplier`, its Kullback–Leibler identity
   $\log \lambda_Q(x) = D_{\mathrm{KL}}(W(\cdot \mid x) \Vert Q W)$, the dual capacity sandwich
   $\log_2 \sum_x Q(x) \lambda_Q(x) \le C(W) \le \sup_{x \in X} \log_2 \lambda_Q(x)$, and
   stopping-criterion error control;
5. global non-asymptotic $O(1/L)$ convergence $C(W) - I(Q^{(L)}, W) \le
   D_{\mathrm{KL}}(Q_\star \Vert Q^{(0)}) / (L \log 2)$ and asymptotic convergence
   $I(Q^{(l)}, W) \to C(W)$ from any full-support initial distribution;
6. concrete witnesses on $\mathrm{BSC}(1/4)$ from uniform (one-step attainment) and non-uniform
   initial distributions.

## Main declarations

- `InformationTheory.blahutArimotoPosterior`, `InformationTheory.blahutArimotoPosterior_def`,
  `InformationTheory.blahutArimotoPosterior_apply_of_ne_zero`,
  `InformationTheory.blahutArimotoPosterior_apply_of_eq_zero`,
  `InformationTheory.toReal_blahutArimotoPosterior_apply`.
- `InformationTheory.blahutArimotoSurrogate`, `InformationTheory.blahutArimotoSurrogate_def`,
  `InformationTheory.blahutArimotoGain`, `InformationTheory.blahutArimotoGain_def`,
  `InformationTheory.blahutArimotoGain_nonneg`, `InformationTheory.blahutArimotoGain_pos_iff`,
  `InformationTheory.blahutArimotoNextInput`, `InformationTheory.blahutArimotoNextInput_def`.
- `InformationTheory.blahutArimotoSurrogate_posterior_eq`,
  `InformationTheory.log_mul_channelMutualInfo_sub_blahutArimotoSurrogate_eq`,
  `InformationTheory.blahutArimotoSurrogate_le_channelMutualInfo`,
  `InformationTheory.log_sum_gain_sub_blahutArimotoSurrogate_eq`,
  `InformationTheory.blahutArimotoSurrogate_le_log_sum_gain`,
  `InformationTheory.blahutArimotoSurrogate_nextInput_eq`,
  `InformationTheory.blahutArimotoSurrogate_eq_log_sum_gain_iff`.
- `InformationTheory.blahutArimotoSeq`, `InformationTheory.blahutArimotoSeq_zero`,
  `InformationTheory.blahutArimotoSeq_succ`, `InformationTheory.blahutArimotoSeq_ne_zero`,
  `InformationTheory.sum_blahutArimotoGain_blahutArimotoSeq_pos`,
  `InformationTheory.channelMutualInfo_blahutArimotoSeq_le_succ`,
  `InformationTheory.monotone_channelMutualInfo_blahutArimotoSeq`.
- `InformationTheory.blahutArimotoMultiplier`, `InformationTheory.blahutArimotoMultiplier_def`,
  `InformationTheory.log_blahutArimotoMultiplier_eq_discreteKLDiv`,
  `InformationTheory.logb_sum_blahutArimotoMultiplier_le_infoCapacity`,
  `InformationTheory.infoCapacity_le_ciSup_logb_blahutArimotoMultiplier`,
  `InformationTheory.infoCapacity_sub_channelMutualInfo_next_le_of_gap_le`.
- `InformationTheory.infoCapacity_sub_channelMutualInfo_blahutArimotoSeq_le`,
  `InformationTheory.tendsto_channelMutualInfo_blahutArimotoSeq`.
- `InformationTheory.blahutArimotoSeq_uniformFintype_binarySymmetricChannel`,
  `InformationTheory.channelMutualInfo_blahutArimotoSeq_one_uniformFintype_bsc`,
  `InformationTheory.exists_nonuniform_blahutArimotoSeq_binarySymmetricChannel_quarter`.
-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal NNReal Topology
open Filter Set

namespace InformationTheory

private lemma log_two_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)

private lemma discreteKL_summand_nonneg {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (huv : v = 0 → u = 0) : 0 ≤ u * Real.log (u / v) - (u - v) := by
  by_cases hu0 : u = 0
  · simp [hu0, hv]
  · have hu_pos : 0 < u := lt_of_le_of_ne hu (Ne.symm hu0)
    have hv_pos : 0 < v := lt_of_le_of_ne hv (Ne.symm (mt huv hu0))
    have hlog := Real.log_le_sub_one_of_pos (div_pos hv_pos hu_pos)
    rw [show Real.log (v / u) = -Real.log (u / v) by rw [← inv_div, Real.log_inv]] at hlog
    have hmul := mul_le_mul_of_nonneg_left hlog hu_pos.le
    have hsimp : u * (v / u - 1) = v - u := by field_simp [hu_pos.ne']
    linarith

private lemma discreteKL_summand_pos {u v : ℝ} (hu : 0 < u) (hv : 0 < v) (huv : u ≠ v) :
    0 < u * Real.log (u / v) - (u - v) := by
  have hne : v / u ≠ 1 := fun h ↦ huv ((div_eq_one_iff_eq hu.ne').mp h).symm
  have hlog := Real.log_lt_sub_one_of_pos (div_pos hv hu) hne
  rw [show Real.log (v / u) = -Real.log (u / v) by rw [← inv_div, Real.log_inv]] at hlog
  have hmul := mul_lt_mul_of_pos_left hlog hu
  have hsimp : u * (v / u - 1) = v - u := by field_simp [hu.ne']
  linarith

private lemma discreteKLDiv_pos_of_ne {α : Type*} [Fintype α] {p q : α → ℝ}
    (hp₀ : ∀ x, 0 ≤ p x) (hq₀ : ∀ x, 0 ≤ q x)
    (hsum : ∑ x, q x ≤ ∑ x, p x) (hsupp : ∀ x, q x = 0 → p x = 0)
    {x₀ : α} (hx₀ : p x₀ ≠ 0) (hne : p x₀ ≠ q x₀) :
    0 < discreteKLDiv p q := by
  let f : α → ℝ := fun x ↦ p x * Real.log (p x / q x) - (p x - q x)
  have hf_nn : ∀ x, 0 ≤ f x := fun x ↦ discreteKL_summand_nonneg (hp₀ x) (hq₀ x) (hsupp x)
  have hx₀_pos : 0 < p x₀ := lt_of_le_of_ne (hp₀ x₀) (Ne.symm hx₀)
  have hqx₀_pos : 0 < q x₀ := lt_of_le_of_ne (hq₀ x₀) (Ne.symm (mt (hsupp x₀) hx₀))
  have hf_pos : 0 < f x₀ := discreteKL_summand_pos hx₀_pos hqx₀_pos hne
  have hsum_pos : 0 < ∑ x, f x :=
    lt_of_lt_of_le hf_pos (Finset.single_le_sum (fun x _ ↦ hf_nn x) (Finset.mem_univ x₀))
  have hdecomp : ∑ x, f x = discreteKLDiv p q - (∑ x, p x - ∑ x, q x) := by
    simp only [f, Finset.sum_sub_distrib, ← discreteKLDiv_eq_sum]
  linarith

/-! ### Bayes posterior kernel, variational surrogate, and exponential-tilt update -/

section UpdatesAndSurrogate

variable {X Y : Type*}

private lemma channelOutputPMF_ne_zero_of_mul_ne_zero [Finite X] {Q : PMF X}
    {W : DiscreteChannel X Y} {x : X} {y : Y} (hx : Q x ≠ 0) (hxy : W x y ≠ 0) :
    channelOutputPMF Q W y ≠ 0 := by
  let _ := Fintype.ofFinite X
  rw [channelOutputPMF_apply_fintype]
  intro h0
  have hle : Q x * W x y ≤ ∑ x' : X, Q x' * W x' y :=
    Finset.single_le_sum (f := fun x' : X ↦ Q x' * W x' y) (fun _ _ ↦ zero_le)
      (Finset.mem_univ x)
  have hmul : Q x * W x y = 0 := le_antisymm (hle.trans_eq h0) zero_le
  rcases mul_eq_zero.mp hmul with h1 | h2
  · exact hx h1
  · exact hxy h2

private lemma channelOutputPMF_ne_zero_of_forall [Finite X] {Q : PMF X}
    (hQ : ∀ x, Q x ≠ 0) {W : DiscreteChannel X Y} (P : PMF X) {y : Y}
    (hy : channelOutputPMF P W y ≠ 0) : channelOutputPMF Q W y ≠ 0 := by
  let _ := Fintype.ofFinite X
  rw [channelOutputPMF_apply_fintype] at hy
  obtain ⟨x, -, hx⟩ := Finset.exists_ne_zero_of_sum_ne_zero hy
  exact channelOutputPMF_ne_zero_of_mul_ne_zero (hQ x) (right_ne_zero_of_mul hx)

/-- Bayes posterior reverse channel $\Phi_Q : Y \to \mathrm{PMF}\,X$ induced by an input
distribution `Q : PMF X` and discrete channel `W : DiscreteChannel X Y`, defined at output `y` by
$\Phi_Q(x \mid y) = Q(x) W(y \mid x) / (Q W)(y)$ when $(Q W)(y) \ne 0$, and defaulting to `Q`
when $(Q W)(y) = 0$. -/
def blahutArimotoPosterior [Fintype X] (Q : PMF X) (W : DiscreteChannel X Y) :
    DiscreteChannel Y X :=
  fun y ↦ if hy : channelOutputPMF Q W y = 0 then Q else
    PMF.ofFintype (fun x ↦ Q x * W x y / channelOutputPMF Q W y) (by
      rw [← ENNReal.sum_div, ← channelOutputPMF_apply_fintype,
        ENNReal.div_self hy ((channelOutputPMF Q W).apply_ne_top y)])

/-- Definitional unfolding of `blahutArimotoPosterior`. -/
lemma blahutArimotoPosterior_def [Fintype X] (Q : PMF X) (W : DiscreteChannel X Y) :
    blahutArimotoPosterior Q W = fun y ↦ if hy : channelOutputPMF Q W y = 0 then Q else
      PMF.ofFintype (fun x ↦ Q x * W x y / channelOutputPMF Q W y) (by
        rw [← ENNReal.sum_div, ← channelOutputPMF_apply_fintype,
          ENNReal.div_self hy ((channelOutputPMF Q W).apply_ne_top y)]) := rfl

/-- Pointwise evaluation of `blahutArimotoPosterior Q W y x` when `channelOutputPMF Q W y ≠ 0`. -/
@[simp]
theorem blahutArimotoPosterior_apply_of_ne_zero [Fintype X] (Q : PMF X)
    (W : DiscreteChannel X Y) {y : Y} (hy : channelOutputPMF Q W y ≠ 0) (x : X) :
    blahutArimotoPosterior Q W y x = Q x * W x y / channelOutputPMF Q W y := by
  rw [blahutArimotoPosterior_def]
  dsimp only
  rw [dite_eq_right hy, PMF.ofFintype_apply]

/-- Pointwise evaluation of `blahutArimotoPosterior Q W y x` when `channelOutputPMF Q W y = 0`. -/
@[simp]
theorem blahutArimotoPosterior_apply_of_eq_zero [Fintype X] (Q : PMF X)
    (W : DiscreteChannel X Y) {y : Y} (hy : channelOutputPMF Q W y = 0) (x : X) :
    blahutArimotoPosterior Q W y x = Q x := by
  rw [blahutArimotoPosterior_def]
  dsimp only
  rw [dite_eq_left hy]

/-- Real-valued pointwise formula for `(blahutArimotoPosterior Q W y x).toReal`. -/
theorem toReal_blahutArimotoPosterior_apply [Fintype X] (Q : PMF X)
    (W : DiscreteChannel X Y) (y : Y) (x : X) :
    (blahutArimotoPosterior Q W y x).toReal =
      if channelOutputPMF Q W y = 0 then (Q x).toReal
      else (Q x).toReal * (W x y).toReal / (channelOutputPMF Q W y).toReal := by
  by_cases hy : channelOutputPMF Q W y = 0
  · simp [hy]
  · rw [ite_eq_right hy, blahutArimotoPosterior_apply_of_ne_zero Q W hy x,
      ENNReal.toReal_div, ENNReal.toReal_mul]

private lemma blahutArimotoPosterior_ne_zero [Fintype X] {Q : PMF X} {W : DiscreteChannel X Y}
    {x : X} {y : Y} (hx : Q x ≠ 0) (hxy : W x y ≠ 0) :
    blahutArimotoPosterior Q W y x ≠ 0 := by
  have hy : channelOutputPMF Q W y ≠ 0 := channelOutputPMF_ne_zero_of_mul_ne_zero hx hxy
  rw [blahutArimotoPosterior_apply_of_ne_zero Q W hy x]
  exact ENNReal.div_ne_zero.mpr ⟨mul_ne_zero hx hxy, (channelOutputPMF Q W).apply_ne_top y⟩

private lemma toReal_blahutArimotoPosterior_div_eq [Fintype X] {Q : PMF X}
    {W : DiscreteChannel X Y} {x : X} {y : Y} (hx : Q x ≠ 0) (hxy : W x y ≠ 0) :
    (blahutArimotoPosterior Q W y x).toReal / (Q x).toReal =
      (W x y).toReal / (channelOutputPMF Q W y).toReal := by
  have hy : channelOutputPMF Q W y ≠ 0 := channelOutputPMF_ne_zero_of_mul_ne_zero hx hxy
  have hx_pos : 0 < (Q x).toReal := ENNReal.toReal_pos hx (Q.apply_ne_top x)
  rw [toReal_blahutArimotoPosterior_apply, ite_eq_right hy]
  field_simp [hx_pos.ne']

/-- Blahut–Arimoto variational surrogate objective (in nats):
$J(Q, \Phi) = \sum_{x \in X} \sum_{y \in Y} Q(x) W(y \mid x) \log \frac{\Phi(x \mid y)}{Q(x)}$. -/
def blahutArimotoSurrogate [Fintype X] [Fintype Y] (Q : PMF X) (W : DiscreteChannel X Y)
    (Phi : DiscreteChannel Y X) : ℝ :=
  ∑ x : X, ∑ y : Y, (Q x).toReal * (W x y).toReal * Real.log ((Phi y x).toReal / (Q x).toReal)

/-- Definitional unfolding of `blahutArimotoSurrogate`. -/
lemma blahutArimotoSurrogate_def [Fintype X] [Fintype Y] (Q : PMF X)
    (W : DiscreteChannel X Y) (Phi : DiscreteChannel Y X) :
    blahutArimotoSurrogate Q W Phi =
      ∑ x : X, ∑ y : Y,
        (Q x).toReal * (W x y).toReal * Real.log ((Phi y x).toReal / (Q x).toReal) := rfl

/-- Unnormalized Blahut–Arimoto exponential-tilt gain weight
$G_{W, \Phi}(x) = \exp\bigl(\sum_{y \in Y} W(y \mid x) \log \Phi(x \mid y)\bigr)$ when
`∀ y, W x y ≠ 0 → Phi y x ≠ 0`, and `0` otherwise. -/
def blahutArimotoGain [Fintype Y] (W : DiscreteChannel X Y) (Phi : DiscreteChannel Y X)
    (x : X) : ℝ :=
  if ∀ y : Y, W x y ≠ 0 → Phi y x ≠ 0 then
    Real.exp (∑ y : Y, (W x y).toReal * Real.log (Phi y x).toReal)
  else 0

/-- Definitional unfolding of `blahutArimotoGain`. -/
lemma blahutArimotoGain_def [Fintype Y] (W : DiscreteChannel X Y) (Phi : DiscreteChannel Y X)
    (x : X) :
    blahutArimotoGain W Phi x =
      if ∀ y : Y, W x y ≠ 0 → Phi y x ≠ 0 then
        Real.exp (∑ y : Y, (W x y).toReal * Real.log (Phi y x).toReal)
      else 0 := rfl

/-- Every Blahut–Arimoto gain weight is nonnegative: `0 ≤ blahutArimotoGain W Phi x`. -/
theorem blahutArimotoGain_nonneg [Fintype Y] (W : DiscreteChannel X Y)
    (Phi : DiscreteChannel Y X) (x : X) : 0 ≤ blahutArimotoGain W Phi x := by
  rw [blahutArimotoGain_def]
  split_ifs
  · exact (Real.exp_pos _).le
  · exact le_rfl

/-- Positivity characterization `0 < blahutArimotoGain W Phi x ↔ ∀ y, W x y ≠ 0 → Phi y x ≠ 0`. -/
theorem blahutArimotoGain_pos_iff [Fintype Y] (W : DiscreteChannel X Y)
    (Phi : DiscreteChannel Y X) (x : X) :
    0 < blahutArimotoGain W Phi x ↔ ∀ y : Y, W x y ≠ 0 → Phi y x ≠ 0 := by
  rw [blahutArimotoGain_def]
  split_ifs with h
  · exact iff_of_true (Real.exp_pos _) h
  · exact iff_of_false (lt_irrefl 0) h

private lemma log_blahutArimotoGain [Fintype Y] {W : DiscreteChannel X Y}
    {Phi : DiscreteChannel Y X} {x : X} (h : ∀ y : Y, W x y ≠ 0 → Phi y x ≠ 0) :
    Real.log (blahutArimotoGain W Phi x) =
      ∑ y : Y, (W x y).toReal * Real.log (Phi y x).toReal := by
  rw [blahutArimotoGain_def, ite_eq_left h, Real.log_exp]

private lemma blahutArimotoGain_posterior_pos [Fintype X] [Fintype Y] {Q : PMF X}
    (W : DiscreteChannel X Y) {x : X} (hx : Q x ≠ 0) :
    0 < blahutArimotoGain W (blahutArimotoPosterior Q W) x :=
  (blahutArimotoGain_pos_iff W (blahutArimotoPosterior Q W) x).mpr
    fun _ hxy ↦ blahutArimotoPosterior_ne_zero hx hxy

private lemma sum_blahutArimotoGain_posterior_pos [Fintype X] [Fintype Y] (Q : PMF X)
    (W : DiscreteChannel X Y) :
    0 < ∑ x : X, blahutArimotoGain W (blahutArimotoPosterior Q W) x := by
  obtain ⟨x₀, hx₀⟩ := Q.support_nonempty
  exact lt_of_lt_of_le (blahutArimotoGain_posterior_pos W ((Q.mem_support_iff x₀).1 hx₀))
    (Finset.single_le_sum (fun x _ ↦ blahutArimotoGain_nonneg W _ x) (Finset.mem_univ x₀))

/-- Normalized Blahut–Arimoto next-input update
$Q'(x) = G_{W, \Phi}(x) / \sum_{x'} G_{W, \Phi}(x')$ when $\sum_{x'} G_{W, \Phi}(x') \ne 0$,
and defaulting to `Q` otherwise. -/
def blahutArimotoNextInput [Fintype X] [Fintype Y] (Q : PMF X) (W : DiscreteChannel X Y)
    (Phi : DiscreteChannel Y X) : PMF X :=
  if hsum : ∑ x : X, blahutArimotoGain W Phi x = 0 then Q else
    PMF.ofFintype
      (fun x ↦ ENNReal.ofReal
        (blahutArimotoGain W Phi x / ∑ x' : X, blahutArimotoGain W Phi x'))
      (by
        have hpos : 0 < ∑ x : X, blahutArimotoGain W Phi x :=
          lt_of_le_of_ne
            (Finset.sum_nonneg fun x _ ↦ blahutArimotoGain_nonneg W Phi x)
            (Ne.symm hsum)
        rw [← ENNReal.ofReal_sum_of_nonneg fun x _ ↦
            div_nonneg (blahutArimotoGain_nonneg W Phi x) hpos.le,
          ← Finset.sum_div, div_self hsum, ENNReal.ofReal_one])

/-- Definitional unfolding of `blahutArimotoNextInput`. -/
lemma blahutArimotoNextInput_def [Fintype X] [Fintype Y] (Q : PMF X)
    (W : DiscreteChannel X Y) (Phi : DiscreteChannel Y X) :
    blahutArimotoNextInput Q W Phi =
      if hsum : ∑ x : X, blahutArimotoGain W Phi x = 0 then Q else
        PMF.ofFintype
          (fun x ↦ ENNReal.ofReal
            (blahutArimotoGain W Phi x / ∑ x' : X, blahutArimotoGain W Phi x'))
          (by
            have hpos : 0 < ∑ x : X, blahutArimotoGain W Phi x :=
              lt_of_le_of_ne
                (Finset.sum_nonneg fun x _ ↦ blahutArimotoGain_nonneg W Phi x)
                (Ne.symm hsum)
            rw [← ENNReal.ofReal_sum_of_nonneg fun x _ ↦
                div_nonneg (blahutArimotoGain_nonneg W Phi x) hpos.le,
              ← Finset.sum_div, div_self hsum, ENNReal.ofReal_one]) := rfl

/-- Pointwise evaluation of `blahutArimotoNextInput Q W Phi` when the gain sum is positive. -/
@[simp]
theorem blahutArimotoNextInput_apply_of_pos [Fintype X] [Fintype Y] (Q : PMF X)
    (W : DiscreteChannel X Y) (Phi : DiscreteChannel Y X)
    (hpos : 0 < ∑ x' : X, blahutArimotoGain W Phi x') (x : X) :
    blahutArimotoNextInput Q W Phi x =
      ENNReal.ofReal (blahutArimotoGain W Phi x / ∑ x' : X, blahutArimotoGain W Phi x') := by
  rw [blahutArimotoNextInput_def, dite_eq_right hpos.ne', PMF.ofFintype_apply]

/-- Real-valued evaluation of `(blahutArimotoNextInput Q W Phi x).toReal` when the gain sum is
positive. -/
theorem toReal_blahutArimotoNextInput_apply_of_pos [Fintype X] [Fintype Y] (Q : PMF X)
    (W : DiscreteChannel X Y) (Phi : DiscreteChannel Y X)
    (hpos : 0 < ∑ x' : X, blahutArimotoGain W Phi x') (x : X) :
    (blahutArimotoNextInput Q W Phi x).toReal =
      blahutArimotoGain W Phi x / ∑ x' : X, blahutArimotoGain W Phi x' := by
  rw [blahutArimotoNextInput_apply_of_pos Q W Phi hpos x,
    ENNReal.toReal_ofReal (div_nonneg (blahutArimotoGain_nonneg W Phi x) hpos.le)]

private lemma blahutArimotoNextInput_ne_zero_of_pos [Fintype X] [Fintype Y] (Q : PMF X)
    (W : DiscreteChannel X Y) (Phi : DiscreteChannel Y X)
    (hpos : 0 < ∑ x' : X, blahutArimotoGain W Phi x') {x : X}
    (hx : 0 < blahutArimotoGain W Phi x) :
    blahutArimotoNextInput Q W Phi x ≠ 0 := by
  rw [blahutArimotoNextInput_apply_of_pos Q W Phi hpos x]
  exact ENNReal.ofReal_ne_zero_iff.mpr (div_pos hx hpos)

private lemma blahutArimotoNextInput_support_compat [Fintype X] [Fintype Y] (Q : PMF X)
    (W : DiscreteChannel X Y) (Phi : DiscreteChannel Y X)
    (hpos : 0 < ∑ x' : X, blahutArimotoGain W Phi x') :
    ∀ x y, blahutArimotoNextInput Q W Phi x ≠ 0 → W x y ≠ 0 → Phi y x ≠ 0 := by
  intro x y hx hxy
  rw [blahutArimotoNextInput_apply_of_pos Q W Phi hpos x] at hx
  have hgain_pos : 0 < blahutArimotoGain W Phi x := by
    by_contra hle
    have h0 : blahutArimotoGain W Phi x = 0 :=
      le_antisymm (not_lt.mp hle) (blahutArimotoGain_nonneg W Phi x)
    simp [h0] at hx
  exact (blahutArimotoGain_pos_iff W Phi x).mp hgain_pos y hxy

end UpdatesAndSurrogate

/-! ### Variational alternating maximization identities and inequalities -/

section VariationalProperties

variable {X Y : Type*} [Fintype X] [Fintype Y]

/-- At the Bayes posterior `Phi = blahutArimotoPosterior Q W`, the variational surrogate equals
`Real.log 2 * channelMutualInfo Q W`. -/
theorem blahutArimotoSurrogate_posterior_eq (Q : PMF X) (W : DiscreteChannel X Y) :
    blahutArimotoSurrogate Q W (blahutArimotoPosterior Q W) =
      Real.log 2 * channelMutualInfo Q W := by
  rw [blahutArimotoSurrogate_def, channelMutualInfo_eq_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  by_cases hx : Q x = 0
  · simp [hx]
  by_cases hxy : W x y = 0
  · simp [hxy]
  rw [toReal_blahutArimotoPosterior_div_eq hx hxy, Real.logb]
  field_simp [log_two_pos.ne']

/-- **Posterior-step Kullback–Leibler gap identity**: under support compatibility
`∀ x y, Q x ≠ 0 → W x y ≠ 0 → Phi y x ≠ 0`, the gap between `Real.log 2 * channelMutualInfo Q W`
and `blahutArimotoSurrogate Q W Phi` equals the output-weighted discrete KL divergence from
`blahutArimotoPosterior Q W` to `Phi`. -/
theorem log_mul_channelMutualInfo_sub_blahutArimotoSurrogate_eq
    (Q : PMF X) (W : DiscreteChannel X Y) (Phi : DiscreteChannel Y X)
    (hsupp : ∀ x y, Q x ≠ 0 → W x y ≠ 0 → Phi y x ≠ 0) :
    Real.log 2 * channelMutualInfo Q W - blahutArimotoSurrogate Q W Phi =
      ∑ y : Y, (channelOutputPMF Q W y).toReal *
        discreteKLDiv (fun x ↦ (blahutArimotoPosterior Q W y x).toReal)
          (fun x ↦ (Phi y x).toReal) := by
  rw [← blahutArimotoSurrogate_posterior_eq Q W, blahutArimotoSurrogate_def,
    blahutArimotoSurrogate_def, ← Finset.sum_sub_distrib]
  simp_rw [← Finset.sum_sub_distrib]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [discreteKLDiv_eq_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  by_cases hy : channelOutputPMF Q W y = 0
  · have hmul0 : Q x * W x y = 0 := by
      have hle : Q x * W x y ≤ ∑ x' : X, Q x' * W x' y :=
        Finset.single_le_sum (f := fun x' : X ↦ Q x' * W x' y) (fun _ _ ↦ zero_le)
          (Finset.mem_univ x)
      rw [← channelOutputPMF_apply_fintype, hy] at hle
      exact le_antisymm hle zero_le
    rcases mul_eq_zero.mp hmul0 with h1 | h2 <;> [simp [hy, h1]; simp [hy, h2]]
  · by_cases hx : Q x = 0
    · simp [hx, toReal_blahutArimotoPosterior_apply]
    by_cases hxy : W x y = 0
    · rw [toReal_blahutArimotoPosterior_apply, ite_eq_right hy, hxy]
      simp
    have hx_pos : 0 < (Q x).toReal := ENNReal.toReal_pos hx (Q.apply_ne_top x)
    have hxy_pos : 0 < (W x y).toReal := ENNReal.toReal_pos hxy ((W x).apply_ne_top y)
    have hy_pos : 0 < (channelOutputPMF Q W y).toReal :=
      ENNReal.toReal_pos hy ((channelOutputPMF Q W).apply_ne_top y)
    have hphi_pos : 0 < (Phi y x).toReal :=
      ENNReal.toReal_pos (hsupp x y hx hxy) ((Phi y).apply_ne_top x)
    have hpost_eq : (blahutArimotoPosterior Q W y x).toReal =
        (Q x).toReal * (W x y).toReal / (channelOutputPMF Q W y).toReal := by
      rw [toReal_blahutArimotoPosterior_apply, ite_eq_right hy]
    have hpost_pos : 0 < (blahutArimotoPosterior Q W y x).toReal := by
      rw [hpost_eq]; positivity
    have hlog : Real.log ((blahutArimotoPosterior Q W y x).toReal / (Q x).toReal) -
        Real.log ((Phi y x).toReal / (Q x).toReal) =
        Real.log ((blahutArimotoPosterior Q W y x).toReal / (Phi y x).toReal) := by
      rw [← Real.log_div (div_pos hpost_pos hx_pos).ne' (div_pos hphi_pos hx_pos).ne',
        div_div_div_cancel_right₀ hx_pos.ne']
    rw [← mul_sub, hlog, hpost_eq]
    field_simp [hy_pos.ne']

/-- **Posterior-step variational inequality**: under support compatibility
`∀ x y, Q x ≠ 0 → W x y ≠ 0 → Phi y x ≠ 0`, `blahutArimotoSurrogate Q W Phi ≤
Real.log 2 * channelMutualInfo Q W`. -/
theorem blahutArimotoSurrogate_le_channelMutualInfo (Q : PMF X) (W : DiscreteChannel X Y)
    (Phi : DiscreteChannel Y X) (hsupp : ∀ x y, Q x ≠ 0 → W x y ≠ 0 → Phi y x ≠ 0) :
    blahutArimotoSurrogate Q W Phi ≤ Real.log 2 * channelMutualInfo Q W := by
  have hsub := log_mul_channelMutualInfo_sub_blahutArimotoSurrogate_eq Q W Phi hsupp
  have hnn : 0 ≤ ∑ y : Y, (channelOutputPMF Q W y).toReal *
      discreteKLDiv (fun x ↦ (blahutArimotoPosterior Q W y x).toReal)
        (fun x ↦ (Phi y x).toReal) := by
    refine Finset.sum_nonneg fun y _ ↦ ?_
    by_cases hy : channelOutputPMF Q W y = 0
    · simp [hy]
    · refine mul_nonneg ENNReal.toReal_nonneg (discreteKLDiv_nonneg
        (fun _ ↦ ENNReal.toReal_nonneg) (fun _ ↦ ENNReal.toReal_nonneg)
        (blahutArimotoPosterior Q W y).sum_toReal_eq_one (Phi y).sum_toReal_eq_one fun x hphi ↦ ?_)
      have hphi0 : Phi y x = 0 :=
        ((ENNReal.toReal_eq_zero_iff _).mp hphi).resolve_right ((Phi y).apply_ne_top x)
      rw [toReal_blahutArimotoPosterior_apply, ite_eq_right hy]
      by_cases hx : Q x = 0
      · simp [hx]
      · have hxy : W x y = 0 := by
          by_contra hne
          exact (hsupp x y hx hne) hphi0
        simp [hxy]
  linarith

private lemma blahutArimotoSurrogate_eq_sum_log_gain_div (Q : PMF X) (W : DiscreteChannel X Y)
    (Phi : DiscreteChannel Y X) (hsupp : ∀ x y, Q x ≠ 0 → W x y ≠ 0 → Phi y x ≠ 0) :
    blahutArimotoSurrogate Q W Phi =
      ∑ x : X, (Q x).toReal * Real.log (blahutArimotoGain W Phi x / (Q x).toReal) := by
  rw [blahutArimotoSurrogate_def]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  by_cases hx : Q x = 0
  · simp [hx]
  · have hx_pos : 0 < (Q x).toReal := ENNReal.toReal_pos hx (Q.apply_ne_top x)
    have hgx : ∀ y : Y, W x y ≠ 0 → Phi y x ≠ 0 := fun y hxy ↦ hsupp x y hx hxy
    have hgain_pos : 0 < blahutArimotoGain W Phi x :=
      (blahutArimotoGain_pos_iff W Phi x).mpr hgx
    have hinner : (∑ y : Y, (Q x).toReal * (W x y).toReal *
        Real.log ((Phi y x).toReal / (Q x).toReal)) =
        (Q x).toReal * (∑ y : Y, (W x y).toReal * Real.log (Phi y x).toReal -
          Real.log (Q x).toReal) := by
      have hterm : ∀ y : Y, (Q x).toReal * (W x y).toReal *
          Real.log ((Phi y x).toReal / (Q x).toReal) =
          (Q x).toReal * ((W x y).toReal * Real.log (Phi y x).toReal -
            (W x y).toReal * Real.log (Q x).toReal) := fun y ↦ by
        by_cases hxy : W x y = 0
        · simp [hxy]
        · have hphi_pos : 0 < (Phi y x).toReal :=
            ENNReal.toReal_pos (hgx y hxy) ((Phi y).apply_ne_top x)
          rw [Real.log_div hphi_pos.ne' hx_pos.ne']
          ring
      simp_rw [hterm, ← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.sum_mul,
        (W x).sum_toReal_eq_one, one_mul]
    rw [hinner, ← log_blahutArimotoGain hgx, ← Real.log_div hgain_pos.ne' hx_pos.ne']

/-- **Input-step Kullback–Leibler gap identity**: under support compatibility
`∀ x y, Q x ≠ 0 → W x y ≠ 0 → Phi y x ≠ 0` and positive total gain, the gap between
`Real.log (∑ x, blahutArimotoGain W Phi x)` and `blahutArimotoSurrogate Q W Phi` equals the
discrete KL divergence from `Q` to `blahutArimotoNextInput Q W Phi`. -/
theorem log_sum_gain_sub_blahutArimotoSurrogate_eq (Q : PMF X)
    (W : DiscreteChannel X Y) (Phi : DiscreteChannel Y X)
    (hsupp : ∀ x y, Q x ≠ 0 → W x y ≠ 0 → Phi y x ≠ 0)
    (hpos : 0 < ∑ x : X, blahutArimotoGain W Phi x) :
    Real.log (∑ x : X, blahutArimotoGain W Phi x) - blahutArimotoSurrogate Q W Phi =
      discreteKLDiv (fun x ↦ (Q x).toReal)
        (fun x ↦ (blahutArimotoNextInput Q W Phi x).toReal) := by
  let Z : ℝ := ∑ x : X, blahutArimotoGain W Phi x
  have hZ_pos : 0 < Z := hpos
  rw [blahutArimotoSurrogate_eq_sum_log_gain_div Q W Phi hsupp, discreteKLDiv_eq_sum]
  have hlogZ : Real.log Z = ∑ x : X, (Q x).toReal * Real.log Z := by
    rw [← Finset.sum_mul, Q.sum_toReal_eq_one, one_mul]
  rw [hlogZ, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  by_cases hx : Q x = 0
  · simp [hx]
  · have hx_pos : 0 < (Q x).toReal := ENNReal.toReal_pos hx (Q.apply_ne_top x)
    have hgain_pos : 0 < blahutArimotoGain W Phi x :=
      (blahutArimotoGain_pos_iff W Phi x).mpr (fun y hxy ↦ hsupp x y hx hxy)
    have hnext_eq : (blahutArimotoNextInput Q W Phi x).toReal =
        blahutArimotoGain W Phi x / Z :=
      toReal_blahutArimotoNextInput_apply_of_pos Q W Phi hpos x
    rw [← mul_sub, ← Real.log_div hZ_pos.ne' (div_pos hgain_pos hx_pos).ne', hnext_eq]
    congr 2
    field_simp [hZ_pos.ne', hgain_pos.ne', hx_pos.ne']

/-- **Input-step variational inequality**: under support compatibility
`∀ x y, Q x ≠ 0 → W x y ≠ 0 → Phi y x ≠ 0` and positive total gain,
`blahutArimotoSurrogate Q W Phi ≤ Real.log (∑ x, blahutArimotoGain W Phi x)`. -/
theorem blahutArimotoSurrogate_le_log_sum_gain (Q : PMF X) (W : DiscreteChannel X Y)
    (Phi : DiscreteChannel Y X) (hsupp : ∀ x y, Q x ≠ 0 → W x y ≠ 0 → Phi y x ≠ 0)
    (hpos : 0 < ∑ x : X, blahutArimotoGain W Phi x) :
    blahutArimotoSurrogate Q W Phi ≤ Real.log (∑ x : X, blahutArimotoGain W Phi x) := by
  have hsub := log_sum_gain_sub_blahutArimotoSurrogate_eq Q W Phi hsupp hpos
  have hnn : 0 ≤ discreteKLDiv (fun x ↦ (Q x).toReal)
      (fun x ↦ (blahutArimotoNextInput Q W Phi x).toReal) := by
    refine discreteKLDiv_nonneg (fun _ ↦ ENNReal.toReal_nonneg) (fun _ ↦ ENNReal.toReal_nonneg)
      Q.sum_toReal_eq_one (blahutArimotoNextInput Q W Phi).sum_toReal_eq_one fun x hnext ↦ ?_
    rw [toReal_blahutArimotoNextInput_apply_of_pos Q W Phi hpos x, div_eq_zero_iff] at hnext
    rcases hnext with hgain0 | hsum0
    · by_contra hx0
      have hpx : Q x ≠ 0 := fun h ↦ hx0 (by simp [h])
      have hgain_pos : 0 < blahutArimotoGain W Phi x :=
        (blahutArimotoGain_pos_iff W Phi x).mpr (fun y hxy ↦ hsupp x y hpx hxy)
      exact hgain_pos.ne' hgain0
    · exact False.elim (hpos.ne' hsum0)
  linarith

/-- **Input-step optimality identity**: whenever `0 < ∑ x, blahutArimotoGain W Phi x`, the
exponential-tilt update `blahutArimotoNextInput Q W Phi` achieves
`blahutArimotoSurrogate (blahutArimotoNextInput Q W Phi) W Phi =
Real.log (∑ x, blahutArimotoGain W Phi x)`. -/
theorem blahutArimotoSurrogate_nextInput_eq (Q : PMF X) (W : DiscreteChannel X Y)
    (Phi : DiscreteChannel Y X) (hpos : 0 < ∑ x : X, blahutArimotoGain W Phi x) :
    blahutArimotoSurrogate (blahutArimotoNextInput Q W Phi) W Phi =
      Real.log (∑ x : X, blahutArimotoGain W Phi x) := by
  have hcompat := blahutArimotoNextInput_support_compat Q W Phi hpos
  rw [blahutArimotoSurrogate_eq_sum_log_gain_div _ W Phi hcompat]
  have hlogZ : Real.log (∑ x' : X, blahutArimotoGain W Phi x') =
      ∑ x : X, (blahutArimotoNextInput Q W Phi x).toReal *
        Real.log (∑ x' : X, blahutArimotoGain W Phi x') := by
    rw [← Finset.sum_mul, (blahutArimotoNextInput Q W Phi).sum_toReal_eq_one, one_mul]
  rw [hlogZ]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [toReal_blahutArimotoNextInput_apply_of_pos Q W Phi hpos x]
  by_cases hgain0 : blahutArimotoGain W Phi x = 0
  · simp [hgain0]
  · have hgain_pos : 0 < blahutArimotoGain W Phi x :=
      lt_of_le_of_ne (blahutArimotoGain_nonneg W Phi x) (Ne.symm hgain0)
    congr 1
    field_simp [hpos.ne', hgain_pos.ne']

/-- **Input-step maximizer characterization**: under support compatibility
`∀ x y, Q x ≠ 0 → W x y ≠ 0 → Phi y x ≠ 0` and positive total gain, equality
`blahutArimotoSurrogate Q W Phi = Real.log (∑ x, blahutArimotoGain W Phi x)` holds if and only if
`Q = blahutArimotoNextInput Q W Phi`. -/
theorem blahutArimotoSurrogate_eq_log_sum_gain_iff (Q : PMF X) (W : DiscreteChannel X Y)
    (Phi : DiscreteChannel Y X) (hsupp : ∀ x y, Q x ≠ 0 → W x y ≠ 0 → Phi y x ≠ 0)
    (hpos : 0 < ∑ x : X, blahutArimotoGain W Phi x) :
    blahutArimotoSurrogate Q W Phi = Real.log (∑ x : X, blahutArimotoGain W Phi x) ↔
      Q = blahutArimotoNextInput Q W Phi := by
  classical
  refine ⟨fun heq ↦ ?_, fun hQ ↦ ?_⟩
  · have hkl0 : discreteKLDiv (fun x ↦ (Q x).toReal)
        (fun x ↦ (blahutArimotoNextInput Q W Phi x).toReal) = 0 := by
      linarith [log_sum_gain_sub_blahutArimotoSurrogate_eq Q W Phi hsupp hpos]
    have hac : ∀ x : X, (blahutArimotoNextInput Q W Phi x).toReal = 0 → (Q x).toReal = 0 := by
      intro x hnext
      rw [toReal_blahutArimotoNextInput_apply_of_pos Q W Phi hpos x, div_eq_zero_iff] at hnext
      rcases hnext with hgain0 | hsum0
      · by_contra hx0
        have hpx : Q x ≠ 0 := fun h ↦ hx0 (by simp [h])
        have hgain_pos : 0 < blahutArimotoGain W Phi x :=
          (blahutArimotoGain_pos_iff W Phi x).mpr (fun y hxy ↦ hsupp x y hpx hxy)
        exact hgain_pos.ne' hgain0
      · exact False.elim (hpos.ne' hsum0)
    have htoReal_eq : ∀ x : X, (Q x).toReal = (blahutArimotoNextInput Q W Phi x).toReal := by
      intro x
      by_cases hx0 : (Q x).toReal = 0
      · by_contra hne
        have hq_pos : 0 < (blahutArimotoNextInput Q W Phi x).toReal :=
          lt_of_le_of_ne ENNReal.toReal_nonneg (hx0 ▸ hne)
        have hsum_eq : ∑ x' : X, (Q x').toReal =
            ∑ x' : X, (blahutArimotoNextInput Q W Phi x').toReal := by
          rw [Q.sum_toReal_eq_one, (blahutArimotoNextInput Q W Phi).sum_toReal_eq_one]
        have hx_erased : ∑ x' ∈ Finset.univ.erase x, (Q x').toReal =
            ∑ x' ∈ Finset.univ.erase x, (blahutArimotoNextInput Q W Phi x').toReal +
              (blahutArimotoNextInput Q W Phi x).toReal := by
          have h1 := Finset.add_sum_erase Finset.univ (fun x' ↦ (Q x').toReal) (Finset.mem_univ x)
          have h2 := Finset.add_sum_erase Finset.univ
            (fun x' ↦ (blahutArimotoNextInput Q W Phi x').toReal) (Finset.mem_univ x)
          linarith
        have hex : ∃ x₁ ∈ Finset.univ.erase x,
            (blahutArimotoNextInput Q W Phi x₁).toReal < (Q x₁).toReal := by
          by_contra hall
          push Not at hall
          have hle : ∑ x' ∈ Finset.univ.erase x, (Q x').toReal ≤
              ∑ x' ∈ Finset.univ.erase x, (blahutArimotoNextInput Q W Phi x').toReal :=
            Finset.sum_le_sum hall
          linarith
        obtain ⟨x₁, -, hlt₁⟩ := hex
        have hx₁_nz : (Q x₁).toReal ≠ 0 :=
          (lt_of_le_of_lt ENNReal.toReal_nonneg hlt₁).ne'
        have hpos_kl := discreteKLDiv_pos_of_ne
          (fun _ ↦ ENNReal.toReal_nonneg) (fun _ ↦ ENNReal.toReal_nonneg)
          (by rw [Q.sum_toReal_eq_one, (blahutArimotoNextInput Q W Phi).sum_toReal_eq_one])
          hac hx₁_nz hlt₁.ne'
        exact hpos_kl.ne' hkl0
      · by_contra hne
        have hpos_kl := discreteKLDiv_pos_of_ne
          (fun _ ↦ ENNReal.toReal_nonneg) (fun _ ↦ ENNReal.toReal_nonneg)
          (by rw [Q.sum_toReal_eq_one, (blahutArimotoNextInput Q W Phi).sum_toReal_eq_one])
          hac hx0 hne
        exact hpos_kl.ne' hkl0
    ext x
    exact (ENNReal.toReal_eq_toReal_iff' (Q.apply_ne_top x)
      ((blahutArimotoNextInput Q W Phi).apply_ne_top x)).mp (htoReal_eq x)
  · conv_lhs => rw [hQ]
    exact blahutArimotoSurrogate_nextInput_eq Q W Phi hpos

end VariationalProperties

/-! ### Blahut–Arimoto iterate sequence, full-support preservation, and monotone ascent -/

section SequenceAndAscent

variable {X Y : Type*} [Fintype X] [Fintype Y]

/-- Blahut–Arimoto alternating maximization sequence `Q^{(0)}, Q^{(1)}, ...` starting from `Q₀`
across discrete channel `W`:
`Q^{(0)} = Q₀` and
`Q^{(l+1)} = blahutArimotoNextInput Q^{(l)} W (blahutArimotoPosterior Q^{(l)} W)`. -/
def blahutArimotoSeq (Q₀ : PMF X) (W : DiscreteChannel X Y) : ℕ → PMF X
  | 0 => Q₀
  | l + 1 =>
      blahutArimotoNextInput (blahutArimotoSeq Q₀ W l) W
        (blahutArimotoPosterior (blahutArimotoSeq Q₀ W l) W)

/-- Base step `blahutArimotoSeq Q₀ W 0 = Q₀`. -/
@[simp, grind =]
theorem blahutArimotoSeq_zero (Q₀ : PMF X) (W : DiscreteChannel X Y) :
    blahutArimotoSeq Q₀ W 0 = Q₀ := rfl

/-- Recursive step `blahutArimotoSeq Q₀ W (l + 1)`. -/
@[simp, grind =]
theorem blahutArimotoSeq_succ (Q₀ : PMF X) (W : DiscreteChannel X Y) (l : ℕ) :
    blahutArimotoSeq Q₀ W (l + 1) =
      blahutArimotoNextInput (blahutArimotoSeq Q₀ W l) W
        (blahutArimotoPosterior (blahutArimotoSeq Q₀ W l) W) := rfl

/-- **Full-support preservation**: if `Q₀` has full support (`∀ x, Q₀ x ≠ 0`), then every iterate
`blahutArimotoSeq Q₀ W l` has full support (`∀ l x, blahutArimotoSeq Q₀ W l x ≠ 0`). -/
theorem blahutArimotoSeq_ne_zero (Q₀ : PMF X) (W : DiscreteChannel X Y)
    (hQ₀ : ∀ x, Q₀ x ≠ 0) : ∀ l x, blahutArimotoSeq Q₀ W l x ≠ 0
  | 0, x => hQ₀ x
  | l + 1, x => by
      rw [blahutArimotoSeq_succ]
      exact blahutArimotoNextInput_ne_zero_of_pos _ _ _
        (sum_blahutArimotoGain_posterior_pos _ W)
        (blahutArimotoGain_posterior_pos W (blahutArimotoSeq_ne_zero Q₀ W hQ₀ l x))

/-- Strict positivity of the total gain weight at every step `l` of `blahutArimotoSeq Q₀ W`. -/
theorem sum_blahutArimotoGain_blahutArimotoSeq_pos (Q₀ : PMF X) (W : DiscreteChannel X Y)
    (l : ℕ) :
    0 < ∑ x : X,
      blahutArimotoGain W (blahutArimotoPosterior (blahutArimotoSeq Q₀ W l) W) x :=
  sum_blahutArimotoGain_posterior_pos (blahutArimotoSeq Q₀ W l) W

/-- **One-step monotone ascent**: every Blahut–Arimoto update non-strictly increases channel
mutual information: `I(Q^{(l)}, W) ≤ I(Q^{(l+1)}, W)`. -/
theorem channelMutualInfo_blahutArimotoSeq_le_succ (Q₀ : PMF X) (W : DiscreteChannel X Y)
    (l : ℕ) :
    channelMutualInfo (blahutArimotoSeq Q₀ W l) W ≤
      channelMutualInfo (blahutArimotoSeq Q₀ W (l + 1)) W := by
  let Q := blahutArimotoSeq Q₀ W l
  let Phi := blahutArimotoPosterior Q W
  let Q' := blahutArimotoNextInput Q W Phi
  have hpos := sum_blahutArimotoGain_posterior_pos Q W
  have h1 : Real.log 2 * channelMutualInfo Q W = blahutArimotoSurrogate Q W Phi :=
    (blahutArimotoSurrogate_posterior_eq Q W).symm
  have h2 : blahutArimotoSurrogate Q W Phi ≤ Real.log (∑ x : X, blahutArimotoGain W Phi x) :=
    blahutArimotoSurrogate_le_log_sum_gain Q W Phi
      (fun _ _ hx hxy ↦ blahutArimotoPosterior_ne_zero hx hxy) hpos
  have h3 : Real.log (∑ x : X, blahutArimotoGain W Phi x) = blahutArimotoSurrogate Q' W Phi :=
    (blahutArimotoSurrogate_nextInput_eq Q W Phi hpos).symm
  have h4 : blahutArimotoSurrogate Q' W Phi ≤ Real.log 2 * channelMutualInfo Q' W :=
    blahutArimotoSurrogate_le_channelMutualInfo Q' W Phi
      (blahutArimotoNextInput_support_compat Q W Phi hpos)
  change channelMutualInfo Q W ≤ channelMutualInfo Q' W
  exact (mul_le_mul_iff_right₀ log_two_pos).mp (by linarith)

/-- **Monotonicity of channel mutual information along the Blahut–Arimoto trajectory**. -/
theorem monotone_channelMutualInfo_blahutArimotoSeq (Q₀ : PMF X) (W : DiscreteChannel X Y) :
    Monotone (fun l ↦ channelMutualInfo (blahutArimotoSeq Q₀ W l) W) :=
  monotone_nat_of_le_succ (channelMutualInfo_blahutArimotoSeq_le_succ Q₀ W)

end SequenceAndAscent

/-! ### Blahut–Arimoto multiplier, dual capacity sandwich, and stopping criterion -/

section MultiplierAndDualSandwich

variable {X Y : Type*} [Fintype X] [Fintype Y]

/-- Blahut–Arimoto marginal likelihood multiplier
$\lambda_Q(x) = G_{W, \Phi_Q}(x) / Q(x) = \exp(D_{\mathrm{KL}}(W(\cdot \mid x) \Vert Q W))$. -/
def blahutArimotoMultiplier (Q : PMF X) (W : DiscreteChannel X Y) (x : X) : ℝ :=
  blahutArimotoGain W (blahutArimotoPosterior Q W) x / (Q x).toReal

/-- Definitional unfolding of `blahutArimotoMultiplier`. -/
lemma blahutArimotoMultiplier_def (Q : PMF X) (W : DiscreteChannel X Y) (x : X) :
    blahutArimotoMultiplier Q W x =
      blahutArimotoGain W (blahutArimotoPosterior Q W) x / (Q x).toReal := rfl

private lemma blahutArimotoMultiplier_pos (Q : PMF X) (W : DiscreteChannel X Y) {x : X}
    (hx : Q x ≠ 0) : 0 < blahutArimotoMultiplier Q W x :=
  div_pos (blahutArimotoGain_posterior_pos W hx) (ENNReal.toReal_pos hx (Q.apply_ne_top x))

/-- **Kullback–Leibler representation of the Blahut–Arimoto multiplier**: when `Q x ≠ 0`,
$\log \lambda_Q(x) = D_{\mathrm{KL}}(W(\cdot \mid x) \Vert Q W)$. -/
theorem log_blahutArimotoMultiplier_eq_discreteKLDiv (Q : PMF X) (W : DiscreteChannel X Y)
    {x : X} (hx : Q x ≠ 0) :
    Real.log (blahutArimotoMultiplier Q W x) =
      discreteKLDiv (fun y ↦ (W x y).toReal) (fun y ↦ (channelOutputPMF Q W y).toReal) := by
  have hx_pos : 0 < (Q x).toReal := ENNReal.toReal_pos hx (Q.apply_ne_top x)
  have hgain_pos := blahutArimotoGain_posterior_pos W hx
  have hpost : ∀ y : Y, W x y ≠ 0 → blahutArimotoPosterior Q W y x ≠ 0 :=
    fun _ hxy ↦ blahutArimotoPosterior_ne_zero hx hxy
  rw [blahutArimotoMultiplier_def, Real.log_div hgain_pos.ne' hx_pos.ne',
    log_blahutArimotoGain hpost, discreteKLDiv_eq_sum]
  have hlog_qx : Real.log (Q x).toReal = ∑ y : Y, (W x y).toReal * Real.log (Q x).toReal := by
    rw [← Finset.sum_mul, (W x).sum_toReal_eq_one, one_mul]
  rw [hlog_qx, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  by_cases hxy : W x y = 0
  · simp [hxy]
  · have hpost_pos : 0 < (blahutArimotoPosterior Q W y x).toReal :=
      ENNReal.toReal_pos (hpost y hxy) ((blahutArimotoPosterior Q W y).apply_ne_top x)
    rw [← mul_sub, ← Real.log_div hpost_pos.ne' hx_pos.ne',
      toReal_blahutArimotoPosterior_div_eq hx hxy]

private lemma sum_mul_blahutArimotoMultiplier_eq (Q : PMF X) (W : DiscreteChannel X Y)
    (hQ : ∀ x, Q x ≠ 0) :
    (∑ x : X, (Q x).toReal * blahutArimotoMultiplier Q W x) =
      ∑ x : X, blahutArimotoGain W (blahutArimotoPosterior Q W) x := by
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  have hx_pos : 0 < (Q x).toReal := ENNReal.toReal_pos (hQ x) (Q.apply_ne_top x)
  rw [blahutArimotoMultiplier_def, mul_div_cancel₀ _ hx_pos.ne']

private lemma logb_sum_blahutArimotoMultiplier_le_channelMutualInfo_next
    (Q : PMF X) (W : DiscreteChannel X Y) (hQ : ∀ x, Q x ≠ 0) :
    Real.logb 2 (∑ x : X, (Q x).toReal * blahutArimotoMultiplier Q W x) ≤
      channelMutualInfo (blahutArimotoNextInput Q W (blahutArimotoPosterior Q W)) W := by
  rw [sum_mul_blahutArimotoMultiplier_eq Q W hQ, Real.logb]
  have hpos := sum_blahutArimotoGain_posterior_pos Q W
  have hsurr : Real.log (∑ x : X, blahutArimotoGain W (blahutArimotoPosterior Q W) x) ≤
      Real.log 2 *
        channelMutualInfo (blahutArimotoNextInput Q W (blahutArimotoPosterior Q W)) W := by
    rw [← blahutArimotoSurrogate_nextInput_eq Q W (blahutArimotoPosterior Q W) hpos]
    exact blahutArimotoSurrogate_le_channelMutualInfo _ W _
      (blahutArimotoNextInput_support_compat Q W _ hpos)
  exact (div_le_iff₀ log_two_pos).mpr (by linarith)

/-- **Dual capacity lower bound**: for any full-support input law `Q` (`∀ x, Q x ≠ 0`),
$\log_2 \sum_{x \in X} Q(x) \lambda_Q(x) \le C(W)$. -/
theorem logb_sum_blahutArimotoMultiplier_le_infoCapacity (Q : PMF X) (W : DiscreteChannel X Y)
    (hQ : ∀ x, Q x ≠ 0) :
    Real.logb 2 (∑ x : X, (Q x).toReal * blahutArimotoMultiplier Q W x) ≤ infoCapacity W :=
  (logb_sum_blahutArimotoMultiplier_le_channelMutualInfo_next Q W hQ).trans
    (channelMutualInfo_le_infoCapacity _ W)

private lemma sum_mul_discreteKLDiv_eq_log_mul_channelMutualInfo_add
    (P Q : PMF X) (W : DiscreteChannel X Y) (hQ : ∀ x, Q x ≠ 0) :
    (∑ x : X, (P x).toReal *
        discreteKLDiv (fun y ↦ (W x y).toReal) (fun y ↦ (channelOutputPMF Q W y).toReal)) =
      Real.log 2 * channelMutualInfo P W +
        discreteKLDiv (fun y ↦ (channelOutputPMF P W y).toReal)
          (fun y ↦ (channelOutputPMF Q W y).toReal) := by
  simp_rw [discreteKLDiv_eq_sum, Finset.mul_sum]
  rw [channelMutualInfo_eq_sum, Finset.mul_sum]
  have hterm2 : (∑ y : Y, (channelOutputPMF P W y).toReal *
      Real.log ((channelOutputPMF P W y).toReal / (channelOutputPMF Q W y).toReal)) =
      ∑ x : X, ∑ y : Y, (P x).toReal * (W x y).toReal *
        Real.log ((channelOutputPMF P W y).toReal / (channelOutputPMF Q W y).toReal) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [← Finset.sum_mul, toReal_channelOutputPMF_apply]
  rw [hterm2, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  by_cases hx : P x = 0
  · simp [hx]
  by_cases hxy : W x y = 0
  · simp [hxy]
  have hpy : channelOutputPMF P W y ≠ 0 := channelOutputPMF_ne_zero_of_mul_ne_zero hx hxy
  have hqy : channelOutputPMF Q W y ≠ 0 := channelOutputPMF_ne_zero_of_mul_ne_zero (hQ x) hxy
  have hxy_pos : 0 < (W x y).toReal := ENNReal.toReal_pos hxy ((W x).apply_ne_top y)
  have hpy_pos : 0 < (channelOutputPMF P W y).toReal :=
    ENNReal.toReal_pos hpy ((channelOutputPMF P W).apply_ne_top y)
  have hqy_pos : 0 < (channelOutputPMF Q W y).toReal :=
    ENNReal.toReal_pos hqy ((channelOutputPMF Q W).apply_ne_top y)
  have hlog : Real.log ((W x y).toReal / (channelOutputPMF Q W y).toReal) =
      Real.log ((W x y).toReal / (channelOutputPMF P W y).toReal) +
        Real.log ((channelOutputPMF P W y).toReal / (channelOutputPMF Q W y).toReal) := by
    rw [← Real.log_mul (div_pos hxy_pos hpy_pos).ne' (div_pos hpy_pos hqy_pos).ne',
      div_mul_div_cancel₀ hpy_pos.ne']
  rw [Real.logb, hlog]
  field_simp [log_two_pos.ne']

private lemma log_mul_channelMutualInfo_le_sum_mul_discreteKLDiv
    (P Q : PMF X) (W : DiscreteChannel X Y) (hQ : ∀ x, Q x ≠ 0) :
    Real.log 2 * channelMutualInfo P W ≤
      ∑ x : X, (P x).toReal *
        discreteKLDiv (fun y ↦ (W x y).toReal) (fun y ↦ (channelOutputPMF Q W y).toReal) := by
  have heq := sum_mul_discreteKLDiv_eq_log_mul_channelMutualInfo_add P Q W hQ
  have hnn : 0 ≤ discreteKLDiv (fun y ↦ (channelOutputPMF P W y).toReal)
      (fun y ↦ (channelOutputPMF Q W y).toReal) := by
    refine discreteKLDiv_nonneg (fun _ ↦ ENNReal.toReal_nonneg) (fun _ ↦ ENNReal.toReal_nonneg)
      (channelOutputPMF P W).sum_toReal_eq_one (channelOutputPMF Q W).sum_toReal_eq_one
      fun y hqy ↦ ?_
    have hqy0 : channelOutputPMF Q W y = 0 :=
      ((ENNReal.toReal_eq_zero_iff _).mp hqy).resolve_right ((channelOutputPMF Q W).apply_ne_top y)
    have hpy0 : channelOutputPMF P W y = 0 := by
      by_contra hne
      exact (channelOutputPMF_ne_zero_of_forall hQ P hne) hqy0
    simp [hpy0]
  linarith

/-- **Dual capacity upper bound**: on a nonempty finite input alphabet `X`, for any full-support
input law `Q` (`∀ x, Q x ≠ 0`),
$C(W) \le \sup_{x \in X} \log_2 \lambda_Q(x)$. -/
theorem infoCapacity_le_ciSup_logb_blahutArimotoMultiplier [Nonempty X]
    (Q : PMF X) (W : DiscreteChannel X Y) (hQ : ∀ x, Q x ≠ 0) :
    infoCapacity W ≤ ⨆ x : X, Real.logb 2 (blahutArimotoMultiplier Q W x) := by
  rw [infoCapacity_def]
  refine csSup_le (Set.range_nonempty _) ?_
  rintro _ ⟨P, rfl⟩
  have hle := log_mul_channelMutualInfo_le_sum_mul_discreteKLDiv P Q W hQ
  have hkl : (∑ x : X, (P x).toReal *
      discreteKLDiv (fun y ↦ (W x y).toReal) (fun y ↦ (channelOutputPMF Q W y).toReal)) =
      Real.log 2 * ∑ x : X, (P x).toReal * Real.logb 2 (blahutArimotoMultiplier Q W x) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [← log_blahutArimotoMultiplier_eq_discreteKLDiv Q W (hQ x), Real.logb]
    field_simp [log_two_pos.ne']
  rw [hkl] at hle
  have hmi_le : channelMutualInfo P W ≤
      ∑ x : X, (P x).toReal * Real.logb 2 (blahutArimotoMultiplier Q W x) :=
    (mul_le_mul_iff_right₀ log_two_pos).mp hle
  refine hmi_le.trans ?_
  calc ∑ x : X, (P x).toReal * Real.logb 2 (blahutArimotoMultiplier Q W x)
      ≤ ∑ x : X, (P x).toReal * (⨆ x' : X, Real.logb 2 (blahutArimotoMultiplier Q W x')) :=
        Finset.sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_left
          (le_ciSup
            (Finite.bddAbove_range (fun x' : X ↦ Real.logb 2 (blahutArimotoMultiplier Q W x')))
            x)
          ENNReal.toReal_nonneg
    _ = ⨆ x' : X, Real.logb 2 (blahutArimotoMultiplier Q W x') := by
        rw [← Finset.sum_mul, P.sum_toReal_eq_one, one_mul]

/-- **Stopping-criterion soundness**: if the dual capacity upper-minus-lower gap at full-support
`Q` is at most `ε`, then the updated input distribution
`blahutArimotoNextInput Q W (blahutArimotoPosterior Q W)` is `ε`-optimal for `infoCapacity W`. -/
theorem infoCapacity_sub_channelMutualInfo_next_le_of_gap_le [Nonempty X]
    (Q : PMF X) (W : DiscreteChannel X Y) (hQ : ∀ x, Q x ≠ 0) {ε : ℝ}
    (hgap : (⨆ x : X, Real.logb 2 (blahutArimotoMultiplier Q W x)) -
      Real.logb 2 (∑ x : X, (Q x).toReal * blahutArimotoMultiplier Q W x) ≤ ε) :
    infoCapacity W -
      channelMutualInfo (blahutArimotoNextInput Q W (blahutArimotoPosterior Q W)) W ≤ ε := by
  have hup := infoCapacity_le_ciSup_logb_blahutArimotoMultiplier Q W hQ
  have hlo := logb_sum_blahutArimotoMultiplier_le_channelMutualInfo_next Q W hQ
  linarith

end MultiplierAndDualSandwich

/-! ### Global $O(1/L)$ convergence rate and asymptotic convergence -/

section GlobalConvergence

variable {X Y : Type*} [Fintype X] [Fintype Y]

private lemma mul_channelMutualInfo_sub_next_le_discreteKLDiv_sub
    (Q Q_star : PMF X) (W : DiscreteChannel X Y) (hQ : ∀ x, Q x ≠ 0) :
    Real.log 2 *
      (channelMutualInfo Q_star W -
        channelMutualInfo (blahutArimotoNextInput Q W (blahutArimotoPosterior Q W)) W) ≤
      discreteKLDiv (fun x ↦ (Q_star x).toReal) (fun x ↦ (Q x).toReal) -
        discreteKLDiv (fun x ↦ (Q_star x).toReal)
          (fun x ↦ (blahutArimotoNextInput Q W (blahutArimotoPosterior Q W) x).toReal) := by
  let Phi := blahutArimotoPosterior Q W
  let Q' := blahutArimotoNextInput Q W Phi
  have hpos := sum_blahutArimotoGain_posterior_pos Q W
  have hQ' : ∀ x, Q' x ≠ 0 :=
    fun x ↦ blahutArimotoNextInput_ne_zero_of_pos Q W Phi hpos
      (blahutArimotoGain_posterior_pos W (hQ x))
  have hkl_diff : discreteKLDiv (fun x ↦ (Q_star x).toReal) (fun x ↦ (Q x).toReal) -
      discreteKLDiv (fun x ↦ (Q_star x).toReal) (fun x ↦ (Q' x).toReal) =
      (∑ x : X, (Q_star x).toReal *
        discreteKLDiv (fun y ↦ (W x y).toReal) (fun y ↦ (channelOutputPMF Q W y).toReal)) -
      Real.log (∑ x' : X, blahutArimotoGain W Phi x') := by
    rw [discreteKLDiv_eq_sum, discreteKLDiv_eq_sum, ← Finset.sum_sub_distrib]
    have hlogZ : Real.log (∑ x' : X, blahutArimotoGain W Phi x') =
        ∑ x : X, (Q_star x).toReal * Real.log (∑ x' : X, blahutArimotoGain W Phi x') := by
      rw [← Finset.sum_mul, Q_star.sum_toReal_eq_one, one_mul]
    rw [hlogZ, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    by_cases hx : Q_star x = 0
    · simp [hx]
    · have hx_pos : 0 < (Q_star x).toReal := ENNReal.toReal_pos hx (Q_star.apply_ne_top x)
      have hqx_pos : 0 < (Q x).toReal := ENNReal.toReal_pos (hQ x) (Q.apply_ne_top x)
      have hq'x_pos : 0 < (Q' x).toReal := ENNReal.toReal_pos (hQ' x) (Q'.apply_ne_top x)
      have hmult_pos := blahutArimotoMultiplier_pos Q W (hQ x)
      rw [← mul_sub, ← mul_sub]
      congr 1
      rw [← Real.log_div (div_pos hx_pos hqx_pos).ne' (div_pos hx_pos hq'x_pos).ne',
        ← log_blahutArimotoMultiplier_eq_discreteKLDiv Q W (hQ x),
        ← Real.log_div hmult_pos.ne' hpos.ne']
      congr 1
      have hq'x_eq : (Q' x).toReal =
          blahutArimotoGain W Phi x / ∑ x' : X, blahutArimotoGain W Phi x' :=
        toReal_blahutArimotoNextInput_apply_of_pos Q W Phi hpos x
      rw [hq'x_eq, blahutArimotoMultiplier_def]
      dsimp only [Phi]
      field_simp [hx_pos.ne', hqx_pos.ne', hpos.ne']
  have hupper := log_mul_channelMutualInfo_le_sum_mul_discreteKLDiv Q_star Q W hQ
  have hlower : Real.log (∑ x' : X, blahutArimotoGain W Phi x') ≤
      Real.log 2 * channelMutualInfo Q' W := by
    rw [← blahutArimotoSurrogate_nextInput_eq Q W Phi hpos]
    exact blahutArimotoSurrogate_le_channelMutualInfo Q' W Phi
      (blahutArimotoNextInput_support_compat Q W Phi hpos)
  change Real.log 2 * (channelMutualInfo Q_star W - channelMutualInfo Q' W) ≤
    discreteKLDiv (fun x ↦ (Q_star x).toReal) (fun x ↦ (Q x).toReal) -
      discreteKLDiv (fun x ↦ (Q_star x).toReal) (fun x ↦ (Q' x).toReal)
  linarith

/-- **Non-asymptotic global $O(1/L)$ convergence rate**: starting from any full-support input
distribution `Q₀` (`∀ x, Q₀ x ≠ 0`), for any capacity-achieving input distribution
`Q_star ∈ optimalInputSet W` and every iteration `L ≥ 1`,
$C(W) - I(Q^{(L)}, W) \le \frac{D_{\mathrm{KL}}(Q_\star \Vert Q^{(0)})}{L \log 2}$. -/
theorem infoCapacity_sub_channelMutualInfo_blahutArimotoSeq_le
    (Q₀ : PMF X) (W : DiscreteChannel X Y) (hQ₀ : ∀ x, Q₀ x ≠ 0)
    {Q_star : PMF X} (hQ_star : Q_star ∈ optimalInputSet W) {L : ℕ} (hL : 1 ≤ L) :
    infoCapacity W - channelMutualInfo (blahutArimotoSeq Q₀ W L) W ≤
      discreteKLDiv (fun x ↦ (Q_star x).toReal) (fun x ↦ (Q₀ x).toReal) /
        ((L : ℝ) * Real.log 2) := by
  let d : ℕ → ℝ := fun l ↦
    discreteKLDiv (fun x ↦ (Q_star x).toReal) (fun x ↦ (blahutArimotoSeq Q₀ W l x).toReal)
  have hQ_seq : ∀ l x, blahutArimotoSeq Q₀ W l x ≠ 0 := blahutArimotoSeq_ne_zero Q₀ W hQ₀
  have hdL_nn : 0 ≤ d L := by
    refine discreteKLDiv_nonneg (fun _ ↦ ENNReal.toReal_nonneg) (fun _ ↦ ENNReal.toReal_nonneg)
      Q_star.sum_toReal_eq_one (blahutArimotoSeq Q₀ W L).sum_toReal_eq_one fun x hx ↦ ?_
    have hx0 : blahutArimotoSeq Q₀ W L x = 0 :=
      ((ENNReal.toReal_eq_zero_iff _).mp hx).resolve_right
        ((blahutArimotoSeq Q₀ W L).apply_ne_top x)
    exact False.elim (hQ_seq L x hx0)
  have hstep : ∀ l ∈ Finset.range L,
      Real.log 2 * (infoCapacity W - channelMutualInfo (blahutArimotoSeq Q₀ W L) W) ≤
        d l - d (l + 1) := by
    intro l hl
    have hlL : l + 1 ≤ L := Finset.mem_range.mp hl
    have hmono : channelMutualInfo (blahutArimotoSeq Q₀ W (l + 1)) W ≤
        channelMutualInfo (blahutArimotoSeq Q₀ W L) W :=
      monotone_channelMutualInfo_blahutArimotoSeq Q₀ W hlL
    have hdrop := mul_channelMutualInfo_sub_next_le_discreteKLDiv_sub
      (blahutArimotoSeq Q₀ W l) Q_star W (hQ_seq l)
    rw [mem_optimalInputSet_iff.mp hQ_star] at hdrop
    have hle1 : Real.log 2 * (infoCapacity W - channelMutualInfo (blahutArimotoSeq Q₀ W L) W) ≤
        Real.log 2 * (infoCapacity W - channelMutualInfo (blahutArimotoSeq Q₀ W (l + 1)) W) :=
      mul_le_mul_of_nonneg_left (sub_le_sub_left hmono _) log_two_pos.le
    exact hle1.trans hdrop
  have hsum := Finset.sum_le_sum hstep
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    Finset.sum_range_sub' d L] at hsum
  have hL_pos : (0 : ℝ) < (L : ℝ) * Real.log 2 :=
    mul_pos (Nat.cast_pos.mpr hL) log_two_pos
  rw [le_div_iff₀ hL_pos]
  change (infoCapacity W - channelMutualInfo (blahutArimotoSeq Q₀ W L) W) *
    ((L : ℝ) * Real.log 2) ≤ d 0
  linarith

/-- **Global asymptotic convergence of Blahut–Arimoto**: for any full-support initial input
distribution `Q₀` (`∀ x, Q₀ x ≠ 0`), `channelMutualInfo (blahutArimotoSeq Q₀ W l) W` converges to
`infoCapacity W` as `l → ∞`. -/
theorem tendsto_channelMutualInfo_blahutArimotoSeq [Nonempty X]
    (Q₀ : PMF X) (W : DiscreteChannel X Y) (hQ₀ : ∀ x, Q₀ x ≠ 0) :
    Filter.Tendsto (fun l ↦ channelMutualInfo (blahutArimotoSeq Q₀ W l) W)
      Filter.atTop (nhds (infoCapacity W)) := by
  obtain ⟨Q_star, hQ_star⟩ := optimalInputSet_nonempty W
  let D : ℝ := discreteKLDiv (fun x ↦ (Q_star x).toReal) (fun x ↦ (Q₀ x).toReal)
  have hlim_div : Filter.Tendsto (fun l : ℕ ↦ D / ((l : ℝ) * Real.log 2))
      Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop
      (tendsto_natCast_atTop_atTop.atTop_mul_const log_two_pos)
  have hlim_sub : Filter.Tendsto
      (fun l : ℕ ↦ infoCapacity W - channelMutualInfo (blahutArimotoSeq Q₀ W l) W)
      Filter.atTop (nhds 0) := by
    refine squeeze_zero'
      (Filter.Eventually.of_forall fun l ↦
        sub_nonneg.mpr (channelMutualInfo_le_infoCapacity (blahutArimotoSeq Q₀ W l) W))
      (Filter.eventually_atTop.mpr ⟨1, fun l hl ↦
        infoCapacity_sub_channelMutualInfo_blahutArimotoSeq_le Q₀ W hQ₀ hQ_star hl⟩)
      hlim_div
  have hlim := (tendsto_const_nhds (x := infoCapacity W)).sub hlim_sub
  rw [sub_zero] at hlim
  exact hlim.congr fun l ↦ sub_sub_cancel (infoCapacity W) _

end GlobalConvergence

/-! ### Concrete witnesses on the binary symmetric channel $\mathrm{BSC}(1/4)$ -/

section BSCWitnesses

private def bscNonuniformInit : PMF Bool :=
  PMF.ofFintype (fun b : Bool ↦ ENNReal.ofReal (if b then 1 / 3 else 2 / 3)) (by
    rw [Fintype.sum_bool, ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num)

private lemma bscNonuniformInit_apply (b : Bool) :
    bscNonuniformInit b = ENNReal.ofReal (if b then 1 / 3 else 2 / 3) := rfl

private lemma toReal_bscNonuniformInit_apply (b : Bool) :
    (bscNonuniformInit b).toReal = if b then 1 / 3 else 2 / 3 := by
  rw [bscNonuniformInit_apply, ENNReal.toReal_ofReal]
  split_ifs <;> norm_num

private lemma bscNonuniformInit_ne_zero (b : Bool) : bscNonuniformInit b ≠ 0 := by
  rw [bscNonuniformInit_apply, ENNReal.ofReal_ne_zero_iff]
  split_ifs <;> norm_num

/-- **One-step capacity attainment on $\mathrm{BSC}(1/4)$ from the uniform prior**: starting from
`PMF.uniformFintype Bool`, every Blahut–Arimoto iterate equals `PMF.uniformFintype Bool`. -/
theorem blahutArimotoSeq_uniformFintype_binarySymmetricChannel
    (h0 : (0 : ℝ) ≤ 1 / 4) (h1 : (1 / 4 : ℝ) ≤ 1) :
    ∀ l : ℕ, blahutArimotoSeq (PMF.uniformFintype Bool)
      (binarySymmetricChannel (1 / 4) h0 h1) l = PMF.uniformFintype Bool
  | 0 => rfl
  | l + 1 => by
      let W := binarySymmetricChannel (1 / 4) h0 h1
      let U := PMF.uniformFintype Bool
      rw [blahutArimotoSeq_succ,
        blahutArimotoSeq_uniformFintype_binarySymmetricChannel h0 h1 l]
      change blahutArimotoNextInput U W (blahutArimotoPosterior U W) = U
      have hout : ∀ y : Bool, (channelOutputPMF U W y).toReal = 1 / 2 := fun y ↦ by
        rw [toReal_channelOutputPMF_apply, Fintype.sum_bool]
        cases y <;> simp [U, W] <;> norm_num
      have hout_ne : ∀ y : Bool, channelOutputPMF U W y ≠ 0 := fun y hy ↦ by
        have h2 := hout y
        rw [hy, ENNReal.toReal_zero] at h2
        norm_num at h2
      have hpost : ∀ y x : Bool, (blahutArimotoPosterior U W y x).toReal = (W x y).toReal :=
        fun y x ↦ by
          rw [toReal_blahutArimotoPosterior_apply, ite_eq_right (hout_ne y), hout y]
          simp [U]
          ring
      let c : ℝ := Real.exp ((3 / 4 : ℝ) * Real.log (3 / 4) + (1 / 4 : ℝ) * Real.log (1 / 4))
      have hgain : ∀ x : Bool,
          blahutArimotoGain W (blahutArimotoPosterior U W) x = c := fun x ↦ by
        have hsupp : ∀ y : Bool, W x y ≠ 0 → blahutArimotoPosterior U W y x ≠ 0 :=
          fun _ hxy ↦ blahutArimotoPosterior_ne_zero (by simp [U]) hxy
        rw [blahutArimotoGain_def, ite_eq_left hsupp, Fintype.sum_bool]
        congr 1
        cases x
        · simp only [W, hpost, toReal_binarySymmetricChannel_apply]; norm_num; ring
        · simp only [W, hpost, toReal_binarySymmetricChannel_apply]; norm_num
      have hc_pos : 0 < c := Real.exp_pos _
      have hsum_gain : (∑ x' : Bool, blahutArimotoGain W (blahutArimotoPosterior U W) x') =
          2 * c := by
        rw [Fintype.sum_bool, hgain true, hgain false]; ring
      have hsum_pos : 0 < ∑ x' : Bool, blahutArimotoGain W (blahutArimotoPosterior U W) x' := by
        rw [hsum_gain]; positivity
      ext x
      rw [blahutArimotoNextInput_apply_of_pos U W _ hsum_pos x, hgain x, hsum_gain,
        show c / (2 * c) = (2 : ℝ)⁻¹ by field_simp [hc_pos.ne'],
        ENNReal.ofReal_inv_of_pos (by norm_num)]
      simp [U]

/-- **One-step exact capacity attainment on $\mathrm{BSC}(1/4)$**: starting from the uniform
distribution on `Bool`, a single Blahut–Arimoto step achieves `infoCapacity`. -/
theorem channelMutualInfo_blahutArimotoSeq_one_uniformFintype_bsc
    (h0 : (0 : ℝ) ≤ 1 / 4) (h1 : (1 / 4 : ℝ) ≤ 1) :
    channelMutualInfo
      (blahutArimotoSeq (PMF.uniformFintype Bool) (binarySymmetricChannel (1 / 4) h0 h1) 1)
      (binarySymmetricChannel (1 / 4) h0 h1) =
      infoCapacity (binarySymmetricChannel (1 / 4) h0 h1) := by
  rw [blahutArimotoSeq_uniformFintype_binarySymmetricChannel h0 h1 1,
    channelMutualInfo_uniformFintype_binarySymmetricChannel,
    infoCapacity_binarySymmetricChannel]

/-- **Non-uniform Blahut–Arimoto convergence witness on $\mathrm{BSC}(1/4)$**: there exists a
non-uniform full-support input distribution `Q₀ : PMF Bool` on $\mathrm{BSC}(1/4)$ whose
mutual information strictly increases in the first Blahut–Arimoto step and converges to
`infoCapacity (binarySymmetricChannel (1 / 4) h0 h1)`. -/
theorem exists_nonuniform_blahutArimotoSeq_binarySymmetricChannel_quarter
    (h0 : (0 : ℝ) ≤ 1 / 4) (h1 : (1 / 4 : ℝ) ≤ 1) :
    ∃ Q₀ : PMF Bool,
      Q₀ ≠ PMF.uniformFintype Bool ∧
      (∀ x : Bool, Q₀ x ≠ 0) ∧
      channelMutualInfo Q₀ (binarySymmetricChannel (1 / 4) h0 h1) <
        channelMutualInfo
          (blahutArimotoSeq Q₀ (binarySymmetricChannel (1 / 4) h0 h1) 1)
          (binarySymmetricChannel (1 / 4) h0 h1) ∧
      Filter.Tendsto
        (fun l ↦ channelMutualInfo
          (blahutArimotoSeq Q₀ (binarySymmetricChannel (1 / 4) h0 h1) l)
          (binarySymmetricChannel (1 / 4) h0 h1))
        Filter.atTop
        (nhds (infoCapacity (binarySymmetricChannel (1 / 4) h0 h1))) := by
  let W := binarySymmetricChannel (1 / 4) h0 h1
  let Q₀ := bscNonuniformInit
  refine ⟨Q₀, ?_, bscNonuniformInit_ne_zero, ?_,
    tendsto_channelMutualInfo_blahutArimotoSeq Q₀ W bscNonuniformInit_ne_zero⟩
  · intro heq
    have hval := congrArg (fun p : PMF Bool ↦ (p true).toReal) heq
    rw [toReal_bscNonuniformInit_apply] at hval
    simp only [↓reduceIte, PMF.uniformFintype_apply, Fintype.card_bool, Nat.cast_ofNat,
      ENNReal.toReal_inv, ENNReal.toReal_ofNat] at hval
    norm_num at hval
  · let Phi := blahutArimotoPosterior Q₀ W
    let Q₁ := blahutArimotoNextInput Q₀ W Phi
    have hout_t : (channelOutputPMF Q₀ W true).toReal = 5 / 12 := by
      rw [toReal_channelOutputPMF_apply, Fintype.sum_bool]
      simp [Q₀, W, toReal_bscNonuniformInit_apply]
      norm_num
    have hout_f : (channelOutputPMF Q₀ W false).toReal = 7 / 12 := by
      rw [toReal_channelOutputPMF_apply, Fintype.sum_bool]
      simp [Q₀, W, toReal_bscNonuniformInit_apply]
      norm_num
    have hmult_t : Real.log (blahutArimotoMultiplier Q₀ W true) =
        (3 / 4 : ℝ) * Real.log (9 / 5) + (1 / 4 : ℝ) * Real.log (3 / 7) := by
      rw [log_blahutArimotoMultiplier_eq_discreteKLDiv Q₀ W (bscNonuniformInit_ne_zero true),
        discreteKLDiv_eq_sum, Fintype.sum_bool]
      simp [W, hout_t, hout_f]
      norm_num
    have hmult_f : Real.log (blahutArimotoMultiplier Q₀ W false) =
        (1 / 4 : ℝ) * Real.log (3 / 5) + (3 / 4 : ℝ) * Real.log (9 / 7) := by
      rw [log_blahutArimotoMultiplier_eq_discreteKLDiv Q₀ W (bscNonuniformInit_ne_zero false),
        discreteKLDiv_eq_sum, Fintype.sum_bool]
      simp [W, hout_t, hout_f]
      norm_num
    have hmult_lt : blahutArimotoMultiplier Q₀ W false < blahutArimotoMultiplier Q₀ W true := by
      have hlog_lt : Real.log (blahutArimotoMultiplier Q₀ W false) <
          Real.log (blahutArimotoMultiplier Q₀ W true) := by
        rw [hmult_t, hmult_f,
          Real.log_div (by norm_num) (by norm_num), Real.log_div (by norm_num) (by norm_num),
          Real.log_div (by norm_num) (by norm_num), Real.log_div (by norm_num) (by norm_num)]
        have h57 : Real.log 5 < Real.log 7 := Real.log_lt_log (by norm_num) (by norm_num)
        linarith
      exact (Real.log_lt_log_iff
        (blahutArimotoMultiplier_pos Q₀ W (bscNonuniformInit_ne_zero false))
        (blahutArimotoMultiplier_pos Q₀ W (bscNonuniformInit_ne_zero true))).mp hlog_lt
    have hpos := sum_blahutArimotoGain_posterior_pos Q₀ W
    have hQ₁_ne : Q₀ ≠ Q₁ := by
      intro heq
      have hratio : (Q₁ true).toReal / (Q₀ true).toReal =
          (Q₁ false).toReal / (Q₀ false).toReal := by
        rw [← heq, div_self (ENNReal.toReal_pos (bscNonuniformInit_ne_zero true)
          (Q₀.apply_ne_top true)).ne', div_self (ENNReal.toReal_pos
          (bscNonuniformInit_ne_zero false) (Q₀.apply_ne_top false)).ne']
      have hmul_eq : blahutArimotoMultiplier Q₀ W true /
          (∑ x' : Bool, blahutArimotoGain W Phi x') =
          blahutArimotoMultiplier Q₀ W false /
          (∑ x' : Bool, blahutArimotoGain W Phi x') := by
        rw [toReal_blahutArimotoNextInput_apply_of_pos Q₀ W Phi hpos true,
          toReal_blahutArimotoNextInput_apply_of_pos Q₀ W Phi hpos false] at hratio
        rw [blahutArimotoMultiplier_def, blahutArimotoMultiplier_def]
        calc blahutArimotoGain W Phi true / (Q₀ true).toReal /
              (∑ x' : Bool, blahutArimotoGain W Phi x')
            = blahutArimotoGain W Phi true /
                (∑ x' : Bool, blahutArimotoGain W Phi x') / (Q₀ true).toReal := by ring
          _ = blahutArimotoGain W Phi false /
                (∑ x' : Bool, blahutArimotoGain W Phi x') / (Q₀ false).toReal := hratio
          _ = blahutArimotoGain W Phi false / (Q₀ false).toReal /
                (∑ x' : Bool, blahutArimotoGain W Phi x') := by ring
      have hmult_eq := (div_left_inj₀ hpos.ne').mp hmul_eq
      exact hmult_lt.ne hmult_eq.symm
    obtain ⟨x₀, hx₀⟩ : ∃ x₀ : Bool, (Q₀ x₀).toReal ≠ (Q₁ x₀).toReal := by
      by_contra hfor
      push Not at hfor
      apply hQ₁_ne
      ext x
      exact (ENNReal.toReal_eq_toReal_iff' (Q₀.apply_ne_top x) (Q₁.apply_ne_top x)).mp (hfor x)
    have hQ₁_pos : ∀ x : Bool, Q₁ x ≠ 0 :=
      fun x ↦ blahutArimotoNextInput_ne_zero_of_pos Q₀ W Phi hpos
        (blahutArimotoGain_posterior_pos W (bscNonuniformInit_ne_zero x))
    have hkl_pos : 0 < discreteKLDiv (fun x ↦ (Q₀ x).toReal) (fun x ↦ (Q₁ x).toReal) := by
      refine discreteKLDiv_pos_of_ne (fun _ ↦ ENNReal.toReal_nonneg)
        (fun _ ↦ ENNReal.toReal_nonneg)
        (by rw [Q₀.sum_toReal_eq_one, Q₁.sum_toReal_eq_one])
        (fun x hq₁ ↦ by
          have hq₁0 : Q₁ x = 0 :=
            ((ENNReal.toReal_eq_zero_iff _).mp hq₁).resolve_right (Q₁.apply_ne_top x)
          exact False.elim (hQ₁_pos x hq₁0))
        (fun hq₀ ↦ by
          have hq₀0 : Q₀ x₀ = 0 :=
            ((ENNReal.toReal_eq_zero_iff _).mp hq₀).resolve_right (Q₀.apply_ne_top x₀)
          exact bscNonuniformInit_ne_zero x₀ hq₀0)
        hx₀
    have hsub := log_sum_gain_sub_blahutArimotoSurrogate_eq Q₀ W Phi
      (fun _ _ hx hxy ↦ blahutArimotoPosterior_ne_zero hx hxy) hpos
    have h1 : Real.log 2 * channelMutualInfo Q₀ W = blahutArimotoSurrogate Q₀ W Phi :=
      (blahutArimotoSurrogate_posterior_eq Q₀ W).symm
    have h2 : blahutArimotoSurrogate Q₀ W Phi <
        Real.log (∑ x : Bool, blahutArimotoGain W Phi x) := by
      linarith
    have h3 : Real.log (∑ x : Bool, blahutArimotoGain W Phi x) =
        blahutArimotoSurrogate Q₁ W Phi :=
      (blahutArimotoSurrogate_nextInput_eq Q₀ W Phi hpos).symm
    have h4 : blahutArimotoSurrogate Q₁ W Phi ≤ Real.log 2 * channelMutualInfo Q₁ W :=
      blahutArimotoSurrogate_le_channelMutualInfo Q₁ W Phi
        (blahutArimotoNextInput_support_compat Q₀ W Phi hpos)
    rw [blahutArimotoSeq_succ, blahutArimotoSeq_zero]
    change channelMutualInfo Q₀ W < channelMutualInfo Q₁ W
    exact (mul_lt_mul_iff_right₀ log_two_pos).mp (by linarith)

end BSCWitnesses

end InformationTheory

end
