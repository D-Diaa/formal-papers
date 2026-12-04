module

public import PaperLib.InformationTheory.ChannelCapacity.Converse

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Arbitrarily Varying Channels, Symmetrizability, Output Convex Hulls, and Converses

Foundations of discrete memoryless arbitrarily varying channels (AVCs) $W : X \times S \to
\mathrm{PMF}\,Y$: fixed-state channels $W_s$, $n$-fold memoryless extensions $W^n$, state-averaged
channels $W_q(y \mid x) = \sum_{s \in S} q(s) W(y \mid x, s)$ and their convex-mixture linearity,
symmetrizability via stochastic kernels $U : X \to \mathrm{PMF}\,S$ satisfying
$\sum_{s \in S} W(y \mid x, s) U(s \mid x') = \sum_{s \in S} W(y \mid x', s) U(s \mid x)$ and
preservation under $n$-fold extension, output convex hulls $\mathrm{conv}\{W(\cdot \mid x, s) :
s \in S\}$, deterministic block-code error criteria (`avcAvgBlockError`, `avcMaxBlockError`),
achievable rates and capacities (`avcAvgCapacity`, `avcMaxCapacity`), the compound-channel weak
converse $C_{\mathrm{avg}}(W) \le C(W_q)$, the symmetrizable converse
$\overline{P}_{\mathrm{e}}(W, \mathcal{C}) \ge (M - 1)/(2M)$ forcing $C_{\mathrm{avg}}(W) = 0$,
and non-vacuity benchmarks on `Bool` (`constAVC` and `noiselessAVC`).

## Main declarations

- `PaperLib.InformationTheory.AVC`, `PaperLib.InformationTheory.avcChannel`,
  `PaperLib.InformationTheory.avcChannel_def`, `PaperLib.InformationTheory.avcChannel_apply`,
  `PaperLib.InformationTheory.avcExtend`, `PaperLib.InformationTheory.avcExtend_def`,
  `PaperLib.InformationTheory.avcExtend_apply`,
  `PaperLib.InformationTheory.toReal_avcExtend_apply`,
  `PaperLib.InformationTheory.avcExtend_const`,
  `PaperLib.InformationTheory.avcExtend_flip_const`.
- `PaperLib.InformationTheory.avgChannel`, `PaperLib.InformationTheory.avgChannel_def`,
  `PaperLib.InformationTheory.avgChannel_apply`, `PaperLib.InformationTheory.avgChannel_pure`,
  `PaperLib.InformationTheory.avgChannel_apply_fintype`,
  `PaperLib.InformationTheory.toReal_avgChannel_apply`,
  `PaperLib.InformationTheory.avgChannel_mix`,
  `PaperLib.InformationTheory.bind_pi_const_avcExtend`.
- `PaperLib.InformationTheory.symmetrizerSet`, `PaperLib.InformationTheory.symmetrizerSet_def`,
  `PaperLib.InformationTheory.mem_symmetrizerSet_iff`,
  `PaperLib.InformationTheory.mem_symmetrizerSet_iff_bind`,
  `PaperLib.InformationTheory.pi_mem_symmetrizerSet_avcExtend`,
  `PaperLib.InformationTheory.IsSymmetrizable`,
  `PaperLib.InformationTheory.isSymmetrizable_def`,
  `PaperLib.InformationTheory.isSymmetrizable_iff`,
  `PaperLib.InformationTheory.IsSymmetrizable.avcExtend`.
- `PaperLib.InformationTheory.outputConvexHull`,
  `PaperLib.InformationTheory.outputConvexHull_def`,
  `PaperLib.InformationTheory.mem_outputConvexHull_iff`,
  `PaperLib.InformationTheory.avcChannel_mem_outputConvexHull`,
  `PaperLib.InformationTheory.avgChannel_mem_outputConvexHull`,
  `PaperLib.InformationTheory.outputConvexHull_nonempty`,
  `PaperLib.InformationTheory.mix_mem_outputConvexHull`,
  `PaperLib.InformationTheory.outputConvexHull_inter_nonempty_of_isSymmetrizable`.
- `PaperLib.InformationTheory.avcCodeWordError`,
  `PaperLib.InformationTheory.avcCodeWordError_def`,
  `PaperLib.InformationTheory.avcCodeWordError_const`,
  `PaperLib.InformationTheory.avcCodeWordError_nonneg`,
  `PaperLib.InformationTheory.avcCodeWordError_le_one`,
  `PaperLib.InformationTheory.avcStateAvgBlockError`,
  `PaperLib.InformationTheory.avcStateAvgBlockError_def`,
  `PaperLib.InformationTheory.avcStateAvgBlockError_const`,
  `PaperLib.InformationTheory.avcStateAvgBlockError_nonneg`,
  `PaperLib.InformationTheory.avcStateAvgBlockError_le_one`,
  `PaperLib.InformationTheory.avcStateMaxBlockError`,
  `PaperLib.InformationTheory.avcStateMaxBlockError_def`,
  `PaperLib.InformationTheory.avcStateMaxBlockError_const`,
  `PaperLib.InformationTheory.avcCodeWordError_le_avcStateMaxBlockError`,
  `PaperLib.InformationTheory.isGreatest_range_avcCodeWordError`,
  `PaperLib.InformationTheory.avcStateMaxBlockError_le_iff`,
  `PaperLib.InformationTheory.avcStateMaxBlockError_nonneg`,
  `PaperLib.InformationTheory.avcStateMaxBlockError_le_one`,
  `PaperLib.InformationTheory.avcStateAvgBlockError_le_avcStateMaxBlockError`.
- `PaperLib.InformationTheory.avcAvgBlockError`,
  `PaperLib.InformationTheory.avcAvgBlockError_def`,
  `PaperLib.InformationTheory.avcMaxBlockError`,
  `PaperLib.InformationTheory.avcMaxBlockError_def`,
  `PaperLib.InformationTheory.avcStateAvgBlockError_le_avcAvgBlockError`,
  `PaperLib.InformationTheory.avcStateMaxBlockError_le_avcMaxBlockError`,
  `PaperLib.InformationTheory.isGreatest_range_avcAvgBlockError`,
  `PaperLib.InformationTheory.isGreatest_range_avcMaxBlockError`,
  `PaperLib.InformationTheory.avcAvgBlockError_le_iff`,
  `PaperLib.InformationTheory.avcMaxBlockError_le_iff`,
  `PaperLib.InformationTheory.avcAvgBlockError_nonneg`,
  `PaperLib.InformationTheory.avcMaxBlockError_nonneg`,
  `PaperLib.InformationTheory.avcAvgBlockError_le_avcMaxBlockError`,
  `PaperLib.InformationTheory.avcMaxBlockError_le_one`,
  `PaperLib.InformationTheory.avcAvgBlockError_le_one`,
  `PaperLib.InformationTheory.avgBlockError_le_avcAvgBlockError`,
  `PaperLib.InformationTheory.maxBlockError_le_avcMaxBlockError`,
  `PaperLib.InformationTheory.avgBlockError_avgChannel_eq_sum`,
  `PaperLib.InformationTheory.avgBlockError_avgChannel_le_avcAvgBlockError`.
- `PaperLib.InformationTheory.IsAchievableAVCAvgRate`,
  `PaperLib.InformationTheory.isAchievableAVCAvgRate_def`,
  `PaperLib.InformationTheory.isAchievableAVCAvgRate_iff`,
  `PaperLib.InformationTheory.IsAchievableAVCMaxRate`,
  `PaperLib.InformationTheory.isAchievableAVCMaxRate_def`,
  `PaperLib.InformationTheory.isAchievableAVCMaxRate_iff`,
  `PaperLib.InformationTheory.avcAvgCapacity`,
  `PaperLib.InformationTheory.avcAvgCapacity_def`,
  `PaperLib.InformationTheory.avcMaxCapacity`,
  `PaperLib.InformationTheory.avcMaxCapacity_def`,
  `PaperLib.InformationTheory.IsAchievableAVCMaxRate.isAchievableAVCAvgRate`,
  `PaperLib.InformationTheory.isAchievableAVCMaxRate_zero`,
  `PaperLib.InformationTheory.isAchievableAVCAvgRate_zero`,
  `PaperLib.InformationTheory.IsAchievableAVCAvgRate.isAchievableAvgRate_avgChannel`,
  `PaperLib.InformationTheory.IsAchievableAVCAvgRate.isAchievableAvgRate_avcChannel`,
  `PaperLib.InformationTheory.IsAchievableAVCMaxRate.isAchievableMaxRate_avcChannel`,
  `PaperLib.InformationTheory.IsAchievableAVCAvgRate.le_infoCapacity_avgChannel`,
  `PaperLib.InformationTheory.bddAbove_isAchievableAVCAvgRate`,
  `PaperLib.InformationTheory.bddAbove_isAchievableAVCMaxRate`,
  `PaperLib.InformationTheory.avcMaxCapacity_nonneg`,
  `PaperLib.InformationTheory.avcAvgCapacity_nonneg`,
  `PaperLib.InformationTheory.avcMaxCapacity_le_avcAvgCapacity`,
  `PaperLib.InformationTheory.avcAvgCapacity_le_iff`,
  `PaperLib.InformationTheory.avcMaxCapacity_le_iff`,
  `PaperLib.InformationTheory.avcAvgCapacity_le_infoCapacity_avgChannel`,
  `PaperLib.InformationTheory.avcAvgCapacity_le_infoCapacity_avcChannel`.
- `PaperLib.InformationTheory.avcAvgBlockError_ge_of_symmetrizable`,
  `PaperLib.InformationTheory.not_isAchievableAVCAvgRate_of_isSymmetrizable`,
  `PaperLib.InformationTheory.avcAvgCapacity_eq_zero_of_isSymmetrizable`,
  `PaperLib.InformationTheory.avcMaxCapacity_eq_zero_of_isSymmetrizable`.
- `PaperLib.InformationTheory.constAVC`, `PaperLib.InformationTheory.constAVC_def`,
  `PaperLib.InformationTheory.constAVC_apply`,
  `PaperLib.InformationTheory.isSymmetrizable_constAVC`,
  `PaperLib.InformationTheory.avcAvgCapacity_constAVC`,
  `PaperLib.InformationTheory.avcMaxCapacity_constAVC`,
  `PaperLib.InformationTheory.noiselessAVC`, `PaperLib.InformationTheory.noiselessAVC_def`,
  `PaperLib.InformationTheory.noiselessAVC_apply`,
  `PaperLib.InformationTheory.not_isSymmetrizable_noiselessAVC`,
  `PaperLib.InformationTheory.isAchievableAVCMaxRate_noiselessAVC`,
  `PaperLib.InformationTheory.avcMaxCapacity_noiselessAVC`,
  `PaperLib.InformationTheory.avcAvgCapacity_noiselessAVC`,
  `PaperLib.InformationTheory.isSymmetrizable_constAVC_bool`,
  `PaperLib.InformationTheory.avcAvgCapacity_constAVC_bool`,
  `PaperLib.InformationTheory.avcMaxCapacity_constAVC_bool`,
  `PaperLib.InformationTheory.not_isSymmetrizable_noiselessAVC_bool`,
  `PaperLib.InformationTheory.avcAvgCapacity_noiselessAVC_bool`,
  `PaperLib.InformationTheory.avcMaxCapacity_noiselessAVC_bool`,
  `PaperLib.InformationTheory.exists_bool_avc_symmetrizable_dichotomy`.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal Topology
open Filter Set
open InformationTheory

namespace PaperLib.InformationTheory

/-! ### Arbitrarily varying channels, extensions, and state-averaged channels -/

section AVCChannels

variable {X Y S : Type*}

/-- An arbitrarily varying channel (AVC) with input alphabet `X`, output alphabet `Y`, and state
alphabet `S`, assigning to each input `x : X` and state `s : S` an output probability mass
function `W x s : PMF Y`. -/
abbrev AVC (X Y S : Type*) : Type _ := X → S → PMF Y

/-- Discrete memoryless channel obtained by fixing the state `s : S` of an AVC `W : AVC X Y S`. -/
def avcChannel (W : AVC X Y S) (s : S) : DiscreteChannel X Y := fun x ↦ W x s

/-- Definitional unfolding of `avcChannel`. -/
lemma avcChannel_def (W : AVC X Y S) (s : S) :
    avcChannel W s = fun x ↦ W x s := by rfl

/-- Pointwise evaluation of `avcChannel W s` at input `x`. -/
@[simp, grind =]
theorem avcChannel_apply (W : AVC X Y S) (s : S) (x : X) :
    avcChannel W s x = W x s := by rfl

/-- $n$-fold memoryless extension $W^n : X^n \times S^n \to \mathrm{PMF}(Y^n)$ of an AVC
`W : AVC X Y S`, mapping input word `x : Fin n → X` and state sequence `s : Fin n → S` to the
product distribution `PMF.pi (fun i ↦ W (x i) (s i))`. -/
def avcExtend (n : ℕ) (W : AVC X Y S) : AVC (Fin n → X) (Fin n → Y) (Fin n → S) :=
  fun x s ↦ PMF.pi (fun i ↦ W (x i) (s i))

/-- Definitional unfolding of `avcExtend`. -/
lemma avcExtend_def (n : ℕ) (W : AVC X Y S) :
    avcExtend n W = fun x s ↦ PMF.pi (fun i ↦ W (x i) (s i)) := by rfl

/-- Pointwise evaluation of `avcExtend n W` at input word `x` and state sequence `s`. -/
@[simp, grind =]
theorem avcExtend_apply (n : ℕ) (W : AVC X Y S) (x : Fin n → X) (s : Fin n → S) :
    avcExtend n W x s = PMF.pi (fun i ↦ W (x i) (s i)) := by rfl

/-- Real-valued pointwise transition probability of `avcExtend n W x s y`. -/
theorem toReal_avcExtend_apply (n : ℕ) (W : AVC X Y S) (x : Fin n → X) (s : Fin n → S)
    (y : Fin n → Y) :
    (avcExtend n W x s y).toReal = ∏ i : Fin n, (W (x i) (s i) (y i)).toReal := by
  rw [avcExtend_apply, PMF.pi_apply, ENNReal.toReal_prod]

/-- Evaluating `avcExtend n W` along a constant state sequence `fun _ ↦ s` recovers the $n$-fold
DMC extension `dmcExtend n (avcChannel W s)`. -/
theorem avcExtend_const (n : ℕ) (W : AVC X Y S) (x : Fin n → X) (s : S) :
    avcExtend n W x (fun _ ↦ s) = dmcExtend n (avcChannel W s) x := by rfl

/-- As a discrete channel on $n$-tuples, `fun x ↦ avcExtend n W x (fun _ ↦ s)` coincides with
`dmcExtend n (avcChannel W s)`. -/
theorem avcExtend_flip_const (n : ℕ) (W : AVC X Y S) (s : S) :
    (fun x ↦ avcExtend n W x (fun _ ↦ s)) = dmcExtend n (avcChannel W s) := by rfl

/-- State-averaged discrete channel $W_q(y \mid x) = \sum_{s \in S} q(s) W(y \mid x, s)$ induced
by an AVC `W : AVC X Y S` and a state distribution `q : PMF S`. -/
def avgChannel (W : AVC X Y S) (q : PMF S) : DiscreteChannel X Y :=
  fun x ↦ q.bind (W x)

/-- Definitional unfolding of `avgChannel`. -/
lemma avgChannel_def (W : AVC X Y S) (q : PMF S) :
    avgChannel W q = fun x ↦ q.bind (W x) := by rfl

/-- Pointwise evaluation of `avgChannel W q` at input `x`. -/
@[simp, grind =]
theorem avgChannel_apply (W : AVC X Y S) (q : PMF S) (x : X) :
    avgChannel W q x = q.bind (W x) := by rfl

/-- Averaging `W` against a Dirac state distribution `PMF.pure s` recovers `avcChannel W s`. -/
theorem avgChannel_pure (W : AVC X Y S) (s : S) :
    avgChannel W (PMF.pure s) = avcChannel W s := by
  funext x
  exact PMF.pure_bind s (W x)

/-- Finite-sum formula for `avgChannel W q x y` in `ℝ≥0∞`. -/
theorem avgChannel_apply_fintype [Fintype S] (W : AVC X Y S) (q : PMF S) (x : X) (y : Y) :
    avgChannel W q x y = ∑ s : S, q s * W x s y := by
  rw [avgChannel_apply, PMF.bind_apply, tsum_fintype]

/-- Real-valued finite-sum formula for `(avgChannel W q x y).toReal`. -/
theorem toReal_avgChannel_apply [Fintype S] (W : AVC X Y S) (q : PMF S) (x : X) (y : Y) :
    (avgChannel W q x y).toReal = ∑ s : S, (q s).toReal * (W x s y).toReal := by
  rw [avgChannel_apply_fintype,
    ENNReal.toReal_sum fun s _ ↦ ENNReal.mul_ne_top (q.apply_ne_top s) ((W x s).apply_ne_top y)]
  exact Finset.sum_congr rfl fun s _ ↦ ENNReal.toReal_mul

/-- Linearity of `avgChannel` under convex mixtures of state distributions:
`avgChannel W (q₁.mix hab q₂) = channelMix hab (avgChannel W q₁) (avgChannel W q₂)`. -/
theorem avgChannel_mix {a b : ℝ≥0} (hab : a + b = 1) (W : AVC X Y S)
    (q₁ q₂ : PMF S) :
    avgChannel W (q₁.mix hab q₂) = channelMix hab (avgChannel W q₁) (avgChannel W q₂) := by
  funext x
  ext y
  simp only [avgChannel_apply, channelMix_apply, PMF.bind_apply, PMF.mix_apply,
    add_mul, mul_assoc, tsum_add, ENNReal.tsum_mul_left]

private lemma pi_bind_pi [Finite S] (n : ℕ) (p : Fin n → PMF S) (K : Fin n → S → PMF Y) :
    (PMF.pi p).bind (fun s ↦ PMF.pi (fun i ↦ K i (s i))) =
      PMF.pi (fun i ↦ (p i).bind (K i)) := by
  let _ : Fintype S := Fintype.ofFinite S
  ext y
  rw [PMF.bind_apply, tsum_fintype, PMF.pi_apply]
  simp_rw [PMF.pi_apply, PMF.bind_apply, tsum_fintype, ← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum fun i s_i ↦ p i s_i * K i s_i (y i)).symm

/-- Averaging `avcExtend n W x` over an i.i.d. state sequence `PMF.pi (fun _ : Fin n ↦ q)` equals
the $n$-fold DMC extension `dmcExtend n (avgChannel W q) x`. -/
theorem bind_pi_const_avcExtend [Finite S] (n : ℕ) (W : AVC X Y S) (q : PMF S) (x : Fin n → X) :
    (PMF.pi (fun _ : Fin n ↦ q)).bind (avcExtend n W x) = dmcExtend n (avgChannel W q) x := by
  simpa [avcExtend_def, dmcExtend_def, avgChannel_def] using
    pi_bind_pi n (fun _ : Fin n ↦ q) (fun i s ↦ W (x i) s)

end AVCChannels

/-! ### Symmetrizability and output convex hulls -/

section SymmetrizabilityAndConvexHull

variable {X Y S : Type*}

/-- Set of symmetrizing stochastic kernels $U : X \to \mathrm{PMF}\,S$ for an AVC
`W : AVC X Y S`, satisfying
$\sum_{s \in S} W(y \mid x, s)\, U(s \mid x') = \sum_{s \in S} W(y \mid x', s)\, U(s \mid x)$
for all $x, x' \in X$ and $y \in Y$. -/
def symmetrizerSet [Fintype S] (W : AVC X Y S) : Set (X → PMF S) :=
  {U | ∀ x x' : X, ∀ y : Y,
    (∑ s : S, (W x s y).toReal * (U x' s).toReal) =
      ∑ s : S, (W x' s y).toReal * (U x s).toReal}

/-- Definitional unfolding of `symmetrizerSet`. -/
lemma symmetrizerSet_def [Fintype S] (W : AVC X Y S) :
    symmetrizerSet W = {U | ∀ x x' : X, ∀ y : Y,
      (∑ s : S, (W x s y).toReal * (U x' s).toReal) =
        ∑ s : S, (W x' s y).toReal * (U x s).toReal} := by rfl

/-- Membership characterization for `symmetrizerSet W`. -/
@[grind =]
theorem mem_symmetrizerSet_iff [Fintype S] {W : AVC X Y S} {U : X → PMF S} :
    U ∈ symmetrizerSet W ↔ ∀ x x' : X, ∀ y : Y,
      (∑ s : S, (W x s y).toReal * (U x' s).toReal) =
        ∑ s : S, (W x' s y).toReal * (U x s).toReal := Iff.rfl

/-- Probability-mass-function `bind` characterization of symmetrizing kernels:
`U ∈ symmetrizerSet W ↔ ∀ x x' : X, (U x').bind (W x) = (U x).bind (W x')`. -/
theorem mem_symmetrizerSet_iff_bind [Fintype S] {W : AVC X Y S} {U : X → PMF S} :
    U ∈ symmetrizerSet W ↔ ∀ x x' : X, (U x').bind (W x) = (U x).bind (W x') := by
  rw [mem_symmetrizerSet_iff]
  constructor
  · intro hU x x'
    ext y
    have htr : ((U x').bind (W x) y).toReal = ((U x).bind (W x') y).toReal := by
      change (avgChannel W (U x') x y).toReal = (avgChannel W (U x) x' y).toReal
      rw [toReal_avgChannel_apply, toReal_avgChannel_apply]
      simpa only [mul_comm] using hU x x' y
    exact (ENNReal.toReal_eq_toReal_iff'
      (((U x').bind (W x)).apply_ne_top y) (((U x).bind (W x')).apply_ne_top y)).mp htr
  · intro hbind x x' y
    have htr : ((U x').bind (W x) y).toReal = ((U x).bind (W x') y).toReal :=
      congrArg (fun p : PMF Y ↦ (p y).toReal) (hbind x x')
    change (avgChannel W (U x') x y).toReal = (avgChannel W (U x) x' y).toReal at htr
    rw [toReal_avgChannel_apply, toReal_avgChannel_apply] at htr
    simpa only [mul_comm] using htr

/-- Product lifting of a symmetrizing kernel: if `U ∈ symmetrizerSet W`, then the $n$-fold
product kernel `fun x ↦ PMF.pi (fun i ↦ U (x i))` symmetrizes `avcExtend n W`. -/
theorem pi_mem_symmetrizerSet_avcExtend [Fintype S] (n : ℕ) {W : AVC X Y S} {U : X → PMF S}
    (hU : U ∈ symmetrizerSet W) :
    (fun x : Fin n → X ↦ PMF.pi (fun i ↦ U (x i))) ∈ symmetrizerSet (avcExtend n W) := by
  have hbind := mem_symmetrizerSet_iff_bind.mp hU
  rw [mem_symmetrizerSet_iff_bind]
  intro x x'
  change (PMF.pi (fun i ↦ U (x' i))).bind (fun s ↦ PMF.pi (fun i ↦ W (x i) (s i))) =
    (PMF.pi (fun i ↦ U (x i))).bind (fun s ↦ PMF.pi (fun i ↦ W (x' i) (s i)))
  rw [pi_bind_pi, pi_bind_pi]
  congr 1
  funext i
  exact hbind (x i) (x' i)

/-- An AVC `W : AVC X Y S` is **symmetrizable** if `symmetrizerSet W` is nonempty. -/
def IsSymmetrizable [Fintype S] (W : AVC X Y S) : Prop :=
  (symmetrizerSet W).Nonempty

/-- Definitional unfolding of `IsSymmetrizable`. -/
lemma isSymmetrizable_def [Fintype S] (W : AVC X Y S) :
    IsSymmetrizable W = (symmetrizerSet W).Nonempty := by rfl

/-- Equivalence characterization of `IsSymmetrizable`. -/
@[simp, grind =]
theorem isSymmetrizable_iff [Fintype S] {W : AVC X Y S} :
    IsSymmetrizable W ↔ (symmetrizerSet W).Nonempty := Iff.rfl

/-- Symmetrizability is preserved under $n$-fold memoryless extension. -/
theorem IsSymmetrizable.avcExtend [Fintype S] (n : ℕ) {W : AVC X Y S} (hW : IsSymmetrizable W) :
    IsSymmetrizable (avcExtend n W) := by
  obtain ⟨U, hU⟩ := hW
  exact ⟨fun x ↦ PMF.pi (fun i ↦ U (x i)), pi_mem_symmetrizerSet_avcExtend n hU⟩

/-- Output convex hull $\mathrm{conv}\{W(\cdot \mid x, s) : s \in S\} \subseteq \mathrm{PMF}\,Y$
of an AVC `W : AVC X Y S` at input symbol `x : X`, realized as `{q.bind (W x) | q : PMF S}`. -/
def outputConvexHull (W : AVC X Y S) (x : X) : Set (PMF Y) :=
  Set.range (fun q : PMF S ↦ q.bind (W x))

/-- Definitional unfolding of `outputConvexHull`. -/
lemma outputConvexHull_def (W : AVC X Y S) (x : X) :
    outputConvexHull W x = Set.range (fun q : PMF S ↦ q.bind (W x)) := by rfl

/-- Membership characterization for `outputConvexHull W x`. -/
@[grind =]
theorem mem_outputConvexHull_iff {W : AVC X Y S} {x : X} {p : PMF Y} :
    p ∈ outputConvexHull W x ↔ ∃ q : PMF S, q.bind (W x) = p := Iff.rfl

/-- Every pure-state output law `W x s` belongs to `outputConvexHull W x`. -/
theorem avcChannel_mem_outputConvexHull (W : AVC X Y S) (x : X) (s : S) :
    W x s ∈ outputConvexHull W x :=
  ⟨PMF.pure s, PMF.pure_bind s (W x)⟩

/-- Every state-averaged output law `avgChannel W q x` belongs to `outputConvexHull W x`. -/
theorem avgChannel_mem_outputConvexHull (W : AVC X Y S) (q : PMF S) (x : X) :
    avgChannel W q x ∈ outputConvexHull W x :=
  ⟨q, rfl⟩

/-- When the state alphabet `S` is nonempty, `outputConvexHull W x` is nonempty. -/
theorem outputConvexHull_nonempty [Nonempty S] (W : AVC X Y S) (x : X) :
    (outputConvexHull W x).Nonempty :=
  ⟨W x (Classical.arbitrary S), avcChannel_mem_outputConvexHull W x _⟩

/-- Convexity of `outputConvexHull W x` under `PMF.mix`. -/
theorem mix_mem_outputConvexHull {a b : ℝ≥0} (hab : a + b = 1) {W : AVC X Y S}
    {x : X} {p₁ p₂ : PMF Y} (hp₁ : p₁ ∈ outputConvexHull W x) (hp₂ : p₂ ∈ outputConvexHull W x) :
    p₁.mix hab p₂ ∈ outputConvexHull W x := by
  obtain ⟨q₁, rfl⟩ := hp₁
  obtain ⟨q₂, rfl⟩ := hp₂
  exact ⟨q₁.mix hab q₂, congr_fun (avgChannel_mix hab W q₁ q₂) x⟩

/-- If `W` is symmetrizable, then `outputConvexHull W x` and `outputConvexHull W x'` have
nonempty intersection for every pair of input symbols `x, x' : X`. -/
theorem outputConvexHull_inter_nonempty_of_isSymmetrizable [Fintype S] {W : AVC X Y S}
    (hW : IsSymmetrizable W) (x x' : X) :
    (outputConvexHull W x ∩ outputConvexHull W x').Nonempty := by
  obtain ⟨U, hU⟩ := hW
  exact ⟨(U x').bind (W x), ⟨U x', rfl⟩, ⟨U x, (mem_symmetrizerSet_iff_bind.mp hU x x').symm⟩⟩

end SymmetrizabilityAndConvexHull

/-! ### Operational AVC decoding errors -/

section AVCOperationalError

variable {X Y S : Type*}

private lemma isGreatest_range_sSup_of_finite {ι : Type*} [Finite ι] [Nonempty ι] (f : ι → ℝ) :
    IsGreatest (Set.range f) (sSup (Set.range f)) := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  let s : Finset ℝ := Finset.univ.image f
  have hs_ne : s.Nonempty := Finset.univ_nonempty.image _
  have hcoe : (s : Set ℝ) = Set.range f := by simp [s]
  have hgreat : IsGreatest (Set.range f) (s.max' hs_ne) := by
    rw [← hcoe]
    exact ⟨Finset.max'_mem s hs_ne, fun a ha ↦ Finset.le_max' s a ha⟩
  rwa [hgreat.csSup_eq]

/-- Probability of block decoding error when message `m : Fin M` is transmitted using block code
`C` across `avcExtend n W` under state sequence `s : Fin n → S`. -/
def avcCodeWordError [Fintype Y] {n M : ℕ} (W : AVC X Y S) (C : ChannelBlockCode X Y n M)
    (s : Fin n → S) (m : Fin M) : ℝ :=
  ∑ y : Fin n → Y, if C.decoder y ≠ m then (avcExtend n W (C.encoder m) s y).toReal else 0

/-- Definitional unfolding of `avcCodeWordError`. -/
lemma avcCodeWordError_def [Fintype Y] {n M : ℕ} (W : AVC X Y S) (C : ChannelBlockCode X Y n M)
    (s : Fin n → S) (m : Fin M) :
    avcCodeWordError W C s m =
      ∑ y : Fin n → Y, if C.decoder y ≠ m then (avcExtend n W (C.encoder m) s y).toReal else 0 := by
  rfl

/-- Under a constant state sequence `fun _ ↦ s`, `avcCodeWordError` coincides with
`codeWordError (avcChannel W s)`. -/
theorem avcCodeWordError_const [Fintype Y] {n M : ℕ} (W : AVC X Y S)
    (C : ChannelBlockCode X Y n M) (s : S) (m : Fin M) :
    avcCodeWordError W C (fun _ ↦ s) m = codeWordError (avcChannel W s) C m := by rfl

/-- Every state-dependent codeword error probability is nonnegative. -/
theorem avcCodeWordError_nonneg [Fintype Y] {n M : ℕ} (W : AVC X Y S)
    (C : ChannelBlockCode X Y n M) (s : Fin n → S) (m : Fin M) :
    0 ≤ avcCodeWordError W C s m :=
  Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl]

/-- Every state-dependent codeword error probability is at most `1`. -/
theorem avcCodeWordError_le_one [Fintype Y] {n M : ℕ} (W : AVC X Y S)
    (C : ChannelBlockCode X Y n M) (s : Fin n → S) (m : Fin M) :
    avcCodeWordError W C s m ≤ 1 := by
  refine (Finset.sum_le_sum fun y _ ↦ ?_).trans_eq
    (avcExtend n W (C.encoder m) s).sum_toReal_eq_one
  split_ifs <;> [exact le_rfl; exact ENNReal.toReal_nonneg]

/-- Uniform-message average block decoding error probability of `C` across `avcExtend n W`
under a fixed state sequence `s : Fin n → S`. -/
def avcStateAvgBlockError [Fintype Y] {n M : ℕ} (W : AVC X Y S) (C : ChannelBlockCode X Y n M)
    (s : Fin n → S) : ℝ :=
  (∑ m : Fin M, avcCodeWordError W C s m) / (M : ℝ)

/-- Definitional unfolding of `avcStateAvgBlockError`. -/
lemma avcStateAvgBlockError_def [Fintype Y] {n M : ℕ} (W : AVC X Y S)
    (C : ChannelBlockCode X Y n M) (s : Fin n → S) :
    avcStateAvgBlockError W C s = (∑ m : Fin M, avcCodeWordError W C s m) / (M : ℝ) := by rfl

/-- Under a constant state sequence `fun _ ↦ s`, `avcStateAvgBlockError` coincides with
`avgBlockError (avcChannel W s)`. -/
theorem avcStateAvgBlockError_const [Fintype Y] {n M : ℕ} (W : AVC X Y S)
    (C : ChannelBlockCode X Y n M) (s : S) :
    avcStateAvgBlockError W C (fun _ ↦ s) = avgBlockError (avcChannel W s) C := by rfl

/-- `avcStateAvgBlockError W C s` is always nonnegative. -/
theorem avcStateAvgBlockError_nonneg [Fintype Y] {n M : ℕ} (W : AVC X Y S)
    (C : ChannelBlockCode X Y n M) (s : Fin n → S) :
    0 ≤ avcStateAvgBlockError W C s :=
  div_nonneg (Finset.sum_nonneg fun m _ ↦ avcCodeWordError_nonneg W C s m) (Nat.cast_nonneg M)

/-- `avcStateAvgBlockError W C s` is always at most `1`. -/
theorem avcStateAvgBlockError_le_one [Fintype Y] {n M : ℕ} (W : AVC X Y S)
    (C : ChannelBlockCode X Y n M) (s : Fin n → S) :
    avcStateAvgBlockError W C s ≤ 1 := by
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · simp [avcStateAvgBlockError_def]
  · rw [avcStateAvgBlockError_def, div_le_one (Nat.cast_pos.mpr hM)]
    calc ∑ m : Fin M, avcCodeWordError W C s m
        ≤ ∑ _m : Fin M, (1 : ℝ) := Finset.sum_le_sum fun m _ ↦ avcCodeWordError_le_one W C s m
      _ = (M : ℝ) := by simp

/-- Worst-case-message maximum block decoding error probability of `C` across `avcExtend n W`
under a fixed state sequence `s : Fin n → S`. -/
def avcStateMaxBlockError [Fintype Y] {n M : ℕ} (W : AVC X Y S) (C : ChannelBlockCode X Y n M)
    (s : Fin n → S) : ℝ :=
  sSup (Set.range fun m : Fin M ↦ avcCodeWordError W C s m)

/-- Definitional unfolding of `avcStateMaxBlockError`. -/
lemma avcStateMaxBlockError_def [Fintype Y] {n M : ℕ} (W : AVC X Y S)
    (C : ChannelBlockCode X Y n M) (s : Fin n → S) :
    avcStateMaxBlockError W C s = sSup (Set.range fun m : Fin M ↦ avcCodeWordError W C s m) := by
  rfl

/-- Under a constant state sequence `fun _ ↦ s`, `avcStateMaxBlockError` coincides with
`maxBlockError (avcChannel W s)`. -/
theorem avcStateMaxBlockError_const [Fintype Y] {n M : ℕ} (W : AVC X Y S)
    (C : ChannelBlockCode X Y n M) (s : S) :
    avcStateMaxBlockError W C (fun _ ↦ s) = maxBlockError (avcChannel W s) C := by rfl

private lemma bddAbove_range_avcCodeWordError [Fintype Y] {n M : ℕ} (W : AVC X Y S)
    (C : ChannelBlockCode X Y n M) (s : Fin n → S) :
    BddAbove (Set.range fun m : Fin M ↦ avcCodeWordError W C s m) :=
  ⟨1, by rintro _ ⟨m, rfl⟩; exact avcCodeWordError_le_one W C s m⟩

/-- Each codeword error `avcCodeWordError W C s m` is bounded above by
`avcStateMaxBlockError W C s`. -/
theorem avcCodeWordError_le_avcStateMaxBlockError [Fintype Y] {n M : ℕ} (W : AVC X Y S)
    (C : ChannelBlockCode X Y n M) (s : Fin n → S) (m : Fin M) :
    avcCodeWordError W C s m ≤ avcStateMaxBlockError W C s :=
  le_csSup (bddAbove_range_avcCodeWordError W C s) ⟨m, rfl⟩

/-- When `0 < M`, `avcStateMaxBlockError W C s` is attained by a worst-case message. -/
theorem isGreatest_range_avcCodeWordError [Fintype Y] {n M : ℕ} (W : AVC X Y S)
    (C : ChannelBlockCode X Y n M) (s : Fin n → S) (hM : 0 < M) :
    IsGreatest (Set.range fun m : Fin M ↦ avcCodeWordError W C s m)
      (avcStateMaxBlockError W C s) := by
  have _ : Nonempty (Fin M) := Fin.pos_iff_nonempty.mp hM
  exact isGreatest_range_sSup_of_finite (fun m : Fin M ↦ avcCodeWordError W C s m)

/-- Upper-bound characterization of `avcStateMaxBlockError W C s` when `0 < M`. -/
theorem avcStateMaxBlockError_le_iff [Fintype Y] {n M : ℕ} (W : AVC X Y S)
    (C : ChannelBlockCode X Y n M) (s : Fin n → S) (hM : 0 < M) {ε : ℝ} :
    avcStateMaxBlockError W C s ≤ ε ↔ ∀ m : Fin M, avcCodeWordError W C s m ≤ ε := by
  have _ : Nonempty (Fin M) := Fin.pos_iff_nonempty.mp hM
  rw [avcStateMaxBlockError_def,
    csSup_le_iff (bddAbove_range_avcCodeWordError W C s) (Set.range_nonempty _),
    Set.forall_mem_range]

/-- `avcStateMaxBlockError W C s` is always nonnegative. -/
theorem avcStateMaxBlockError_nonneg [Fintype Y] {n M : ℕ} (W : AVC X Y S)
    (C : ChannelBlockCode X Y n M) (s : Fin n → S) :
    0 ≤ avcStateMaxBlockError W C s := by
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · simp [avcStateMaxBlockError_def]
  · obtain ⟨m, hm⟩ := (isGreatest_range_avcCodeWordError W C s hM).1
    rw [← hm]
    exact avcCodeWordError_nonneg W C s m

/-- `avcStateMaxBlockError W C s` is always at most `1`. -/
theorem avcStateMaxBlockError_le_one [Fintype Y] {n M : ℕ} (W : AVC X Y S)
    (C : ChannelBlockCode X Y n M) (s : Fin n → S) :
    avcStateMaxBlockError W C s ≤ 1 := by
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · simp [avcStateMaxBlockError_def]
  · exact (avcStateMaxBlockError_le_iff W C s hM).mpr fun m ↦ avcCodeWordError_le_one W C s m

/-- Under any fixed state sequence `s`, `avcStateAvgBlockError W C s ≤ avcStateMaxBlockError W C s`.
-/
theorem avcStateAvgBlockError_le_avcStateMaxBlockError [Fintype Y] {n M : ℕ} (W : AVC X Y S)
    (C : ChannelBlockCode X Y n M) (s : Fin n → S) :
    avcStateAvgBlockError W C s ≤ avcStateMaxBlockError W C s := by
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · simp [avcStateAvgBlockError_def, avcStateMaxBlockError_def]
  · rw [avcStateAvgBlockError_def, div_le_iff₀ (Nat.cast_pos.mpr hM)]
    calc ∑ m : Fin M, avcCodeWordError W C s m
        ≤ ∑ _m : Fin M, avcStateMaxBlockError W C s :=
          Finset.sum_le_sum fun m _ ↦ avcCodeWordError_le_avcStateMaxBlockError W C s m
      _ = avcStateMaxBlockError W C s * (M : ℝ) := by simp [mul_comm]

/-- Worst-case-state average block decoding error probability of a deterministic block code `C`
over an AVC `W`:
`avcAvgBlockError W C = sSup (Set.range fun s : Fin n → S ↦ avcStateAvgBlockError W C s)`. -/
def avcAvgBlockError [Fintype Y] {n M : ℕ} (W : AVC X Y S)
    (C : ChannelBlockCode X Y n M) : ℝ :=
  sSup (Set.range fun s : Fin n → S ↦ avcStateAvgBlockError W C s)

/-- Definitional unfolding of `avcAvgBlockError`. -/
lemma avcAvgBlockError_def [Fintype Y] {n M : ℕ} (W : AVC X Y S)
    (C : ChannelBlockCode X Y n M) :
    avcAvgBlockError W C = sSup (Set.range fun s : Fin n → S ↦ avcStateAvgBlockError W C s) := by
  rfl

/-- Worst-case-state maximum block decoding error probability of a deterministic block code `C`
over an AVC `W`:
`avcMaxBlockError W C = sSup (Set.range fun s : Fin n → S ↦ avcStateMaxBlockError W C s)`. -/
def avcMaxBlockError [Fintype Y] {n M : ℕ} (W : AVC X Y S)
    (C : ChannelBlockCode X Y n M) : ℝ :=
  sSup (Set.range fun s : Fin n → S ↦ avcStateMaxBlockError W C s)

/-- Definitional unfolding of `avcMaxBlockError`. -/
lemma avcMaxBlockError_def [Fintype Y] {n M : ℕ} (W : AVC X Y S)
    (C : ChannelBlockCode X Y n M) :
    avcMaxBlockError W C = sSup (Set.range fun s : Fin n → S ↦ avcStateMaxBlockError W C s) := by
  rfl

private lemma bddAbove_range_avcStateAvgBlockError [Fintype Y] {n M : ℕ}
    (W : AVC X Y S) (C : ChannelBlockCode X Y n M) :
    BddAbove (Set.range fun s : Fin n → S ↦ avcStateAvgBlockError W C s) :=
  ⟨1, by rintro _ ⟨s, rfl⟩; exact avcStateAvgBlockError_le_one W C s⟩

private lemma bddAbove_range_avcStateMaxBlockError [Fintype Y] {n M : ℕ}
    (W : AVC X Y S) (C : ChannelBlockCode X Y n M) :
    BddAbove (Set.range fun s : Fin n → S ↦ avcStateMaxBlockError W C s) :=
  ⟨1, by rintro _ ⟨s, rfl⟩; exact avcStateMaxBlockError_le_one W C s⟩

/-- For every state sequence `s : Fin n → S`, `avcStateAvgBlockError W C s ≤ avcAvgBlockError W C`.
-/
theorem avcStateAvgBlockError_le_avcAvgBlockError [Fintype Y] {n M : ℕ}
    (W : AVC X Y S) (C : ChannelBlockCode X Y n M) (s : Fin n → S) :
    avcStateAvgBlockError W C s ≤ avcAvgBlockError W C :=
  le_csSup (bddAbove_range_avcStateAvgBlockError W C) ⟨s, rfl⟩

/-- For every state sequence `s : Fin n → S`, `avcStateMaxBlockError W C s ≤ avcMaxBlockError W C`.
-/
theorem avcStateMaxBlockError_le_avcMaxBlockError [Fintype Y] {n M : ℕ}
    (W : AVC X Y S) (C : ChannelBlockCode X Y n M) (s : Fin n → S) :
    avcStateMaxBlockError W C s ≤ avcMaxBlockError W C :=
  le_csSup (bddAbove_range_avcStateMaxBlockError W C) ⟨s, rfl⟩

/-- When `0 < M` and `S` is nonempty, `avcAvgBlockError W C` is attained by a worst-case state
sequence `s : Fin n → S`. -/
theorem isGreatest_range_avcAvgBlockError [Fintype Y] [Finite S] [Nonempty S] {n M : ℕ}
    (W : AVC X Y S) (C : ChannelBlockCode X Y n M) (_hM : 0 < M) :
    IsGreatest (Set.range fun s : Fin n → S ↦ avcStateAvgBlockError W C s)
      (avcAvgBlockError W C) :=
  isGreatest_range_sSup_of_finite (fun s : Fin n → S ↦ avcStateAvgBlockError W C s)

/-- When `0 < M` and `S` is nonempty, `avcMaxBlockError W C` is attained by a worst-case state
sequence `s : Fin n → S`. -/
theorem isGreatest_range_avcMaxBlockError [Fintype Y] [Finite S] [Nonempty S] {n M : ℕ}
    (W : AVC X Y S) (C : ChannelBlockCode X Y n M) (_hM : 0 < M) :
    IsGreatest (Set.range fun s : Fin n → S ↦ avcStateMaxBlockError W C s)
      (avcMaxBlockError W C) :=
  isGreatest_range_sSup_of_finite (fun s : Fin n → S ↦ avcStateMaxBlockError W C s)

/-- Upper-bound characterization of `avcAvgBlockError W C` on a nonempty state alphabet `S`. -/
theorem avcAvgBlockError_le_iff [Fintype Y] [Nonempty S] {n M : ℕ} (W : AVC X Y S)
    (C : ChannelBlockCode X Y n M) {ε : ℝ} :
    avcAvgBlockError W C ≤ ε ↔ ∀ s : Fin n → S, avcStateAvgBlockError W C s ≤ ε := by
  rw [avcAvgBlockError_def,
    csSup_le_iff (bddAbove_range_avcStateAvgBlockError W C) (Set.range_nonempty _),
    Set.forall_mem_range]

/-- Upper-bound characterization of `avcMaxBlockError W C` on a nonempty state alphabet `S`. -/
theorem avcMaxBlockError_le_iff [Fintype Y] [Nonempty S] {n M : ℕ} (W : AVC X Y S)
    (C : ChannelBlockCode X Y n M) {ε : ℝ} :
    avcMaxBlockError W C ≤ ε ↔ ∀ s : Fin n → S, avcStateMaxBlockError W C s ≤ ε := by
  rw [avcMaxBlockError_def,
    csSup_le_iff (bddAbove_range_avcStateMaxBlockError W C) (Set.range_nonempty _),
    Set.forall_mem_range]

/-- `avcAvgBlockError W C` is always nonnegative. -/
theorem avcAvgBlockError_nonneg [Fintype Y] {n M : ℕ} (W : AVC X Y S)
    (C : ChannelBlockCode X Y n M) :
    0 ≤ avcAvgBlockError W C := by
  rcases isEmpty_or_nonempty (Fin n → S) with _ | ⟨⟨s₀⟩⟩
  · rw [avcAvgBlockError_def, Set.range_eq_empty, Real.sSup_empty]
  · exact (avcStateAvgBlockError_nonneg W C s₀).trans
      (avcStateAvgBlockError_le_avcAvgBlockError W C s₀)

/-- `avcMaxBlockError W C` is always nonnegative. -/
theorem avcMaxBlockError_nonneg [Fintype Y] {n M : ℕ} (W : AVC X Y S)
    (C : ChannelBlockCode X Y n M) :
    0 ≤ avcMaxBlockError W C := by
  rcases isEmpty_or_nonempty (Fin n → S) with _ | ⟨⟨s₀⟩⟩
  · rw [avcMaxBlockError_def, Set.range_eq_empty, Real.sSup_empty]
  · exact (avcStateMaxBlockError_nonneg W C s₀).trans
      (avcStateMaxBlockError_le_avcMaxBlockError W C s₀)

/-- Worst-case average block error never exceeds worst-case maximum block error:
`avcAvgBlockError W C ≤ avcMaxBlockError W C`. -/
theorem avcAvgBlockError_le_avcMaxBlockError [Fintype Y] {n M : ℕ} (W : AVC X Y S)
    (C : ChannelBlockCode X Y n M) :
    avcAvgBlockError W C ≤ avcMaxBlockError W C := by
  rcases isEmpty_or_nonempty (Fin n → S) with _ | _
  · rw [avcAvgBlockError_def, avcMaxBlockError_def, Set.range_eq_empty _, Set.range_eq_empty _]
  · rw [avcAvgBlockError_def]
    exact csSup_le (Set.range_nonempty _) fun _ ⟨s, hs⟩ ↦ hs ▸
      (avcStateAvgBlockError_le_avcStateMaxBlockError W C s).trans
        (avcStateMaxBlockError_le_avcMaxBlockError W C s)

/-- `avcMaxBlockError W C` is always at most `1`. -/
theorem avcMaxBlockError_le_one [Fintype Y] {n M : ℕ} (W : AVC X Y S)
    (C : ChannelBlockCode X Y n M) :
    avcMaxBlockError W C ≤ 1 := by
  rcases isEmpty_or_nonempty (Fin n → S) with _ | _
  · rw [avcMaxBlockError_def, Set.range_eq_empty, Real.sSup_empty]
    exact zero_le_one
  · rw [avcMaxBlockError_def]
    exact csSup_le (Set.range_nonempty _) fun _ ⟨s, hs⟩ ↦
      hs ▸ avcStateMaxBlockError_le_one W C s

/-- `avcAvgBlockError W C` is always at most `1`. -/
theorem avcAvgBlockError_le_one [Fintype Y] {n M : ℕ} (W : AVC X Y S)
    (C : ChannelBlockCode X Y n M) :
    avcAvgBlockError W C ≤ 1 :=
  (avcAvgBlockError_le_avcMaxBlockError W C).trans (avcMaxBlockError_le_one W C)

/-- Average block error on any fixed-state channel `avcChannel W s` is bounded above by
`avcAvgBlockError W C`. -/
theorem avgBlockError_le_avcAvgBlockError [Fintype Y] {n M : ℕ} (W : AVC X Y S)
    (C : ChannelBlockCode X Y n M) (s : S) :
    avgBlockError (avcChannel W s) C ≤ avcAvgBlockError W C :=
  avcStateAvgBlockError_le_avcAvgBlockError W C (fun _ ↦ s)

/-- Maximum block error on any fixed-state channel `avcChannel W s` is bounded above by
`avcMaxBlockError W C`. -/
theorem maxBlockError_le_avcMaxBlockError [Fintype Y] {n M : ℕ} (W : AVC X Y S)
    (C : ChannelBlockCode X Y n M) (s : S) :
    maxBlockError (avcChannel W s) C ≤ avcMaxBlockError W C :=
  avcStateMaxBlockError_le_avcMaxBlockError W C (fun _ ↦ s)

/-- Exact state-sequence expectation identity for the average block error of `C` over the
state-averaged DMC `avgChannel W q`, expressed as the `PMF.pi (fun _ ↦ q)` expectation of
`avcStateAvgBlockError W C s`. -/
theorem avgBlockError_avgChannel_eq_sum [Fintype Y] [Fintype S] {n M : ℕ} (W : AVC X Y S)
    (q : PMF S) (C : ChannelBlockCode X Y n M) :
    avgBlockError (avgChannel W q) C =
      ∑ s : Fin n → S, (PMF.pi (fun _ : Fin n ↦ q) s).toReal * avcStateAvgBlockError W C s := by
  let qn : PMF (Fin n → S) := PMF.pi (fun _ : Fin n ↦ q)
  have hcw : ∀ m : Fin M,
      codeWordError (avgChannel W q) C m =
        ∑ s : Fin n → S, (qn s).toReal * avcCodeWordError W C s m := fun m ↦ by
    rw [codeWordError_def]
    have hpt : ∀ y : Fin n → Y,
        (dmcExtend n (avgChannel W q) (C.encoder m) y).toReal =
          ∑ s : Fin n → S, (qn s).toReal * (avcExtend n W (C.encoder m) s y).toReal := fun y ↦ by
      rw [← bind_pi_const_avcExtend n W q (C.encoder m), PMF.bind_apply, tsum_fintype,
        ENNReal.toReal_sum fun s _ ↦ ENNReal.mul_ne_top (qn.apply_ne_top s)
          ((avcExtend n W (C.encoder m) s).apply_ne_top y)]
      exact Finset.sum_congr rfl fun s _ ↦ ENNReal.toReal_mul
    have hite : ∀ y : Fin n → Y,
        (if C.decoder y ≠ m then (dmcExtend n (avgChannel W q) (C.encoder m) y).toReal else 0) =
          ∑ s : Fin n → S,
            (qn s).toReal * (if C.decoder y ≠ m then
              (avcExtend n W (C.encoder m) s y).toReal else 0) := fun y ↦ by
      split_ifs with hy
      · rw [hpt y]
      · simp
    simp_rw [hite]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [avcCodeWordError_def, Finset.mul_sum]
  rw [avgBlockError_def]
  simp_rw [hcw, avcStateAvgBlockError_def, div_eq_inv_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  dsimp only [qn]
  ring

/-- Average block error on any state-averaged DMC `avgChannel W q` is bounded above by the AVC
worst-case average block error `avcAvgBlockError W C`. -/
theorem avgBlockError_avgChannel_le_avcAvgBlockError [Fintype Y] [Finite S] {n M : ℕ}
    (W : AVC X Y S) (q : PMF S) (C : ChannelBlockCode X Y n M) :
    avgBlockError (avgChannel W q) C ≤ avcAvgBlockError W C := by
  have _ : Fintype S := Fintype.ofFinite S
  rw [avgBlockError_avgChannel_eq_sum]
  calc ∑ s : Fin n → S, (PMF.pi (fun _ : Fin n ↦ q) s).toReal * avcStateAvgBlockError W C s
      ≤ ∑ s : Fin n → S, (PMF.pi (fun _ : Fin n ↦ q) s).toReal * avcAvgBlockError W C :=
        Finset.sum_le_sum fun s _ ↦
          mul_le_mul_of_nonneg_left (avcStateAvgBlockError_le_avcAvgBlockError W C s)
            ENNReal.toReal_nonneg
    _ = (∑ s : Fin n → S, (PMF.pi (fun _ : Fin n ↦ q) s).toReal) * avcAvgBlockError W C := by
        rw [Finset.sum_mul]
    _ = avcAvgBlockError W C := by rw [PMF.sum_toReal_eq_one, one_mul]

end AVCOperationalError

/-! ### Achievable rates, AVC capacities, and converses -/

section AVCCapacityAndConverses

variable {X Y S : Type*}

/-- A communication rate `R ≥ 0` (in bits per channel use) is achievable under average block error
for an AVC `W` if there exist deterministic block codes `C n` of size `M n ≥ 1` (`n ≥ 1`) with
`(log₂ (M n)) / n ≥ R` and `avcAvgBlockError W (C n) → 0` as `n → ∞`. -/
def IsAchievableAVCAvgRate [Fintype Y] (W : AVC X Y S) (R : ℝ) : Prop :=
  0 ≤ R ∧ ∃ (M : ℕ → ℕ) (C : ∀ n, ChannelBlockCode X Y n (M n)),
    (∀ n, 1 ≤ n → 1 ≤ M n ∧ R ≤ Real.logb 2 (M n) / (n : ℝ)) ∧
      Filter.Tendsto (fun n ↦ avcAvgBlockError W (C n)) Filter.atTop (nhds 0)

/-- Definitional unfolding of `IsAchievableAVCAvgRate`. -/
lemma isAchievableAVCAvgRate_def [Fintype Y] (W : AVC X Y S) (R : ℝ) :
    IsAchievableAVCAvgRate W R = (0 ≤ R ∧ ∃ (M : ℕ → ℕ) (C : ∀ n, ChannelBlockCode X Y n (M n)),
      (∀ n, 1 ≤ n → 1 ≤ M n ∧ R ≤ Real.logb 2 (M n) / (n : ℝ)) ∧
        Filter.Tendsto (fun n ↦ avcAvgBlockError W (C n)) Filter.atTop (nhds 0)) := by rfl

/-- Equivalence characterization of `IsAchievableAVCAvgRate`. -/
@[grind =]
theorem isAchievableAVCAvgRate_iff [Fintype Y] {W : AVC X Y S} {R : ℝ} :
    IsAchievableAVCAvgRate W R ↔ 0 ≤ R ∧ ∃ (M : ℕ → ℕ) (C : ∀ n, ChannelBlockCode X Y n (M n)),
      (∀ n, 1 ≤ n → 1 ≤ M n ∧ R ≤ Real.logb 2 (M n) / (n : ℝ)) ∧
        Filter.Tendsto (fun n ↦ avcAvgBlockError W (C n)) Filter.atTop (nhds 0) := Iff.rfl

/-- A communication rate `R ≥ 0` (in bits per channel use) is achievable under maximum block error
for an AVC `W` if there exist deterministic block codes `C n` of size `M n ≥ 1` (`n ≥ 1`) with
`(log₂ (M n)) / n ≥ R` and `avcMaxBlockError W (C n) → 0` as `n → ∞`. -/
def IsAchievableAVCMaxRate [Fintype Y] (W : AVC X Y S) (R : ℝ) : Prop :=
  0 ≤ R ∧ ∃ (M : ℕ → ℕ) (C : ∀ n, ChannelBlockCode X Y n (M n)),
    (∀ n, 1 ≤ n → 1 ≤ M n ∧ R ≤ Real.logb 2 (M n) / (n : ℝ)) ∧
      Filter.Tendsto (fun n ↦ avcMaxBlockError W (C n)) Filter.atTop (nhds 0)

/-- Definitional unfolding of `IsAchievableAVCMaxRate`. -/
lemma isAchievableAVCMaxRate_def [Fintype Y] (W : AVC X Y S) (R : ℝ) :
    IsAchievableAVCMaxRate W R = (0 ≤ R ∧ ∃ (M : ℕ → ℕ) (C : ∀ n, ChannelBlockCode X Y n (M n)),
      (∀ n, 1 ≤ n → 1 ≤ M n ∧ R ≤ Real.logb 2 (M n) / (n : ℝ)) ∧
        Filter.Tendsto (fun n ↦ avcMaxBlockError W (C n)) Filter.atTop (nhds 0)) := by rfl

/-- Equivalence characterization of `IsAchievableAVCMaxRate`. -/
@[grind =]
theorem isAchievableAVCMaxRate_iff [Fintype Y] {W : AVC X Y S} {R : ℝ} :
    IsAchievableAVCMaxRate W R ↔ 0 ≤ R ∧ ∃ (M : ℕ → ℕ) (C : ∀ n, ChannelBlockCode X Y n (M n)),
      (∀ n, 1 ≤ n → 1 ≤ M n ∧ R ≤ Real.logb 2 (M n) / (n : ℝ)) ∧
        Filter.Tendsto (fun n ↦ avcMaxBlockError W (C n)) Filter.atTop (nhds 0) := Iff.rfl

/-- Deterministic-code average-error capacity of an AVC `W`:
`avcAvgCapacity W = sSup {R : ℝ | IsAchievableAVCAvgRate W R}`. -/
def avcAvgCapacity [Fintype Y] (W : AVC X Y S) : ℝ :=
  sSup {R : ℝ | IsAchievableAVCAvgRate W R}

/-- Definitional unfolding of `avcAvgCapacity`. -/
lemma avcAvgCapacity_def [Fintype Y] (W : AVC X Y S) :
    avcAvgCapacity W = sSup {R : ℝ | IsAchievableAVCAvgRate W R} := by rfl

/-- Deterministic-code maximum-error capacity of an AVC `W`:
`avcMaxCapacity W = sSup {R : ℝ | IsAchievableAVCMaxRate W R}`. -/
def avcMaxCapacity [Fintype Y] (W : AVC X Y S) : ℝ :=
  sSup {R : ℝ | IsAchievableAVCMaxRate W R}

/-- Definitional unfolding of `avcMaxCapacity`. -/
lemma avcMaxCapacity_def [Fintype Y] (W : AVC X Y S) :
    avcMaxCapacity W = sSup {R : ℝ | IsAchievableAVCMaxRate W R} := by rfl

/-- Every rate achievable under maximum block error for `W` is achievable under average block error.
-/
theorem IsAchievableAVCMaxRate.isAchievableAVCAvgRate [Fintype Y] {W : AVC X Y S}
    {R : ℝ} (h : IsAchievableAVCMaxRate W R) : IsAchievableAVCAvgRate W R := by
  obtain ⟨hR0, M, C, hM, herr⟩ := h
  refine ⟨hR0, M, C, hM, squeeze_zero' ?_ ?_ herr⟩
  · filter_upwards [eventually_ge_atTop 1] with n _
    exact avcAvgBlockError_nonneg W (C n)
  · filter_upwards [eventually_ge_atTop 1] with n _
    exact avcAvgBlockError_le_avcMaxBlockError W (C n)

/-- Zero rate `R = 0` is achievable under maximum block error on a nonempty input alphabet via
trivial single-message codes (`M n = 1`). -/
theorem isAchievableAVCMaxRate_zero [Nonempty X] [Fintype Y] (W : AVC X Y S) :
    IsAchievableAVCMaxRate W 0 := by
  obtain ⟨x₀⟩ := ‹Nonempty X›
  let C : ∀ n, ChannelBlockCode X Y n 1 := fun n ↦
    { encoder := fun _ _ ↦ x₀, decoder := fun _ ↦ 0 }
  refine ⟨le_rfl, fun _ ↦ 1, C, fun n _ ↦ ⟨le_rfl, by simp⟩, ?_⟩
  have herr0 : ∀ n, avcMaxBlockError W (C n) = 0 := fun n ↦ by
    have hstate0 : ∀ s : Fin n → S, avcStateMaxBlockError W (C n) s = 0 := fun s ↦
      le_antisymm ((avcStateMaxBlockError_le_iff W (C n) s Nat.one_pos).mpr fun m ↦ by
        rw [avcCodeWordError_def, Finset.sum_eq_zero fun y _ ↦ by simp [Subsingleton.elim _ m]])
        (avcStateMaxBlockError_nonneg W (C n) s)
    rw [avcMaxBlockError_def]
    simp_rw [hstate0]
    rcases isEmpty_or_nonempty (Fin n → S) with _ | _
    · rw [Set.range_eq_empty, Real.sSup_empty]
    · simp [Set.range_const]
  simp_rw [herr0]
  exact tendsto_const_nhds

/-- Zero rate `R = 0` is achievable under average block error on a nonempty input alphabet. -/
theorem isAchievableAVCAvgRate_zero [Nonempty X] [Fintype Y] (W : AVC X Y S) :
    IsAchievableAVCAvgRate W 0 :=
  (isAchievableAVCMaxRate_zero W).isAchievableAVCAvgRate

/-- Every rate achievable under average block error for `W` is achievable under average block error
for every state-averaged DMC `avgChannel W q`. -/
theorem IsAchievableAVCAvgRate.isAchievableAvgRate_avgChannel [Fintype Y] [Finite S]
    {W : AVC X Y S} {R : ℝ} (q : PMF S) (h : IsAchievableAVCAvgRate W R) :
    IsAchievableAvgRate (avgChannel W q) R := by
  obtain ⟨hR0, M, C, hM, herr⟩ := h
  refine ⟨hR0, M, C, hM, squeeze_zero' ?_ ?_ herr⟩
  · filter_upwards [eventually_ge_atTop 1] with n hn
    exact avgBlockError_nonneg (avgChannel W q) (C n) (hM n hn).1
  · filter_upwards [eventually_ge_atTop 1] with n _
    exact avgBlockError_avgChannel_le_avcAvgBlockError W q (C n)

/-- Every rate achievable under average block error for `W` is achievable under average block error
for every fixed-state channel `avcChannel W s`. -/
theorem IsAchievableAVCAvgRate.isAchievableAvgRate_avcChannel [Fintype Y]
    {W : AVC X Y S} {R : ℝ} (s : S) (h : IsAchievableAVCAvgRate W R) :
    IsAchievableAvgRate (avcChannel W s) R := by
  obtain ⟨hR0, M, C, hM, herr⟩ := h
  refine ⟨hR0, M, C, hM, squeeze_zero' ?_ ?_ herr⟩
  · filter_upwards [eventually_ge_atTop 1] with n hn
    exact avgBlockError_nonneg (avcChannel W s) (C n) (hM n hn).1
  · filter_upwards [eventually_ge_atTop 1] with n _
    exact avgBlockError_le_avcAvgBlockError W (C n) s

/-- Every rate achievable under maximum block error for `W` is achievable under maximum block error
for every fixed-state channel `avcChannel W s`. -/
theorem IsAchievableAVCMaxRate.isAchievableMaxRate_avcChannel [Fintype Y]
    {W : AVC X Y S} {R : ℝ} (s : S) (h : IsAchievableAVCMaxRate W R) :
    IsAchievableMaxRate (avcChannel W s) R := by
  obtain ⟨hR0, M, C, hM, herr⟩ := h
  refine ⟨hR0, M, C, hM, squeeze_zero' ?_ ?_ herr⟩
  · filter_upwards [eventually_ge_atTop 1] with n hn
    exact maxBlockError_nonneg (avcChannel W s) (C n) (hM n hn).1
  · filter_upwards [eventually_ge_atTop 1] with n _
    exact maxBlockError_le_avcMaxBlockError W (C n) s

private lemma not_isAchievableAVCAvgRate_of_isEmpty [IsEmpty X] [Fintype Y]
    (W : AVC X Y S) (R : ℝ) : ¬ IsAchievableAVCAvgRate W R := by
  rintro ⟨_, M, C, hM, _⟩
  exact IsEmpty.false ((C 1).encoder ⟨0, (hM 1 le_rfl).1⟩ ⟨0, Nat.zero_lt_one⟩)

/-- Every rate achievable under average block error for `W` satisfies
`R ≤ infoCapacity (avgChannel W q)` for every state distribution `q : PMF S`. -/
theorem IsAchievableAVCAvgRate.le_infoCapacity_avgChannel [Fintype X] [Fintype Y] [Finite S]
    {W : AVC X Y S} {R : ℝ} (q : PMF S) (h : IsAchievableAVCAvgRate W R) :
    R ≤ infoCapacity (avgChannel W q) := by
  rcases isEmpty_or_nonempty X with _ | _
  · exact False.elim (not_isAchievableAVCAvgRate_of_isEmpty W R h)
  · exact (h.isAchievableAvgRate_avgChannel q).le_infoCapacity

/-- The set `{R : ℝ | IsAchievableAVCAvgRate W R}` is bounded above. -/
theorem bddAbove_isAchievableAVCAvgRate [Finite X] [Fintype Y] [Finite S] [Nonempty S]
    (W : AVC X Y S) :
    BddAbove {R : ℝ | IsAchievableAVCAvgRate W R} := by
  let _ : Fintype X := Fintype.ofFinite X
  exact ⟨infoCapacity (avgChannel W (PMF.pure (Classical.arbitrary S))),
    fun _ hR ↦ hR.le_infoCapacity_avgChannel _⟩

/-- The set `{R : ℝ | IsAchievableAVCMaxRate W R}` is bounded above. -/
theorem bddAbove_isAchievableAVCMaxRate [Finite X] [Fintype Y] [Finite S] [Nonempty S]
    (W : AVC X Y S) :
    BddAbove {R : ℝ | IsAchievableAVCMaxRate W R} := by
  let _ : Fintype X := Fintype.ofFinite X
  exact ⟨infoCapacity (avgChannel W (PMF.pure (Classical.arbitrary S))),
    fun _ hR ↦ hR.isAchievableAVCAvgRate.le_infoCapacity_avgChannel _⟩

/-- `avcMaxCapacity W` is nonnegative. -/
theorem avcMaxCapacity_nonneg [Finite X] [Fintype Y] [Finite S] [Nonempty S] (W : AVC X Y S) :
    0 ≤ avcMaxCapacity W := by
  rcases isEmpty_or_nonempty X with _ | _
  · have hemp : {R : ℝ | IsAchievableAVCMaxRate W R} = ∅ :=
      Set.eq_empty_of_forall_notMem fun R hR ↦
        not_isAchievableAVCAvgRate_of_isEmpty W R hR.isAchievableAVCAvgRate
    rw [avcMaxCapacity_def, hemp, Real.sSup_empty]
  · rw [avcMaxCapacity_def]
    exact le_csSup (bddAbove_isAchievableAVCMaxRate W) (isAchievableAVCMaxRate_zero W)

/-- `avcAvgCapacity W` is nonnegative. -/
theorem avcAvgCapacity_nonneg [Finite X] [Fintype Y] [Finite S] [Nonempty S] (W : AVC X Y S) :
    0 ≤ avcAvgCapacity W := by
  rcases isEmpty_or_nonempty X with _ | _
  · have hemp : {R : ℝ | IsAchievableAVCAvgRate W R} = ∅ :=
      Set.eq_empty_of_forall_notMem fun R hR ↦ not_isAchievableAVCAvgRate_of_isEmpty W R hR
    rw [avcAvgCapacity_def, hemp, Real.sSup_empty]
  · rw [avcAvgCapacity_def]
    exact le_csSup (bddAbove_isAchievableAVCAvgRate W) (isAchievableAVCAvgRate_zero W)

/-- Maximum-error AVC capacity never exceeds average-error AVC capacity:
`avcMaxCapacity W ≤ avcAvgCapacity W`. -/
theorem avcMaxCapacity_le_avcAvgCapacity [Finite X] [Fintype Y] [Finite S] [Nonempty S]
    (W : AVC X Y S) :
    avcMaxCapacity W ≤ avcAvgCapacity W := by
  rcases isEmpty_or_nonempty X with _ | _
  · have hemp : {R : ℝ | IsAchievableAVCMaxRate W R} = ∅ :=
      Set.eq_empty_of_forall_notMem fun R hR ↦
        not_isAchievableAVCAvgRate_of_isEmpty W R hR.isAchievableAVCAvgRate
    rw [avcMaxCapacity_def, hemp, Real.sSup_empty]
    exact avcAvgCapacity_nonneg W
  · rw [avcMaxCapacity_def, avcAvgCapacity_def]
    exact csSup_le_csSup (bddAbove_isAchievableAVCAvgRate W) ⟨0, isAchievableAVCMaxRate_zero W⟩
      fun _ hR ↦ hR.isAchievableAVCAvgRate

/-- Upper-bound characterization of `avcAvgCapacity W` on a nonempty finite input alphabet `X`. -/
theorem avcAvgCapacity_le_iff [Finite X] [Nonempty X] [Fintype Y] [Finite S] [Nonempty S]
    {W : AVC X Y S} {B : ℝ} :
    avcAvgCapacity W ≤ B ↔ ∀ R : ℝ, IsAchievableAVCAvgRate W R → R ≤ B := by
  rw [avcAvgCapacity_def,
    csSup_le_iff (bddAbove_isAchievableAVCAvgRate W) ⟨0, isAchievableAVCAvgRate_zero W⟩]
  rfl

/-- Upper-bound characterization of `avcMaxCapacity W` on a nonempty finite input alphabet `X`. -/
theorem avcMaxCapacity_le_iff [Finite X] [Nonempty X] [Fintype Y] [Finite S] [Nonempty S]
    {W : AVC X Y S} {B : ℝ} :
    avcMaxCapacity W ≤ B ↔ ∀ R : ℝ, IsAchievableAVCMaxRate W R → R ≤ B := by
  rw [avcMaxCapacity_def,
    csSup_le_iff (bddAbove_isAchievableAVCMaxRate W) ⟨0, isAchievableAVCMaxRate_zero W⟩]
  rfl

/-- **Compound-channel weak converse for AVCs**: for any state distribution `q : PMF S`,
`avcAvgCapacity W ≤ infoCapacity (avgChannel W q)`. -/
theorem avcAvgCapacity_le_infoCapacity_avgChannel [Fintype X] [Fintype Y] [Finite S] [Nonempty S]
    (W : AVC X Y S) (q : PMF S) :
    avcAvgCapacity W ≤ infoCapacity (avgChannel W q) := by
  rcases isEmpty_or_nonempty X with _ | _
  · have hemp : {R : ℝ | IsAchievableAVCAvgRate W R} = ∅ :=
      Set.eq_empty_of_forall_notMem fun R hR ↦ not_isAchievableAVCAvgRate_of_isEmpty W R hR
    have hpmf : Set.range (fun p : PMF X ↦ channelMutualInfo p (avgChannel W q)) = ∅ :=
      Set.eq_empty_of_forall_notMem fun _ ⟨p, _⟩ ↦ by
        obtain ⟨x, _⟩ := p.support_nonempty
        exact IsEmpty.false x
    rw [avcAvgCapacity_def, hemp, Real.sSup_empty, infoCapacity_def, hpmf, Real.sSup_empty]
  · exact avcAvgCapacity_le_iff.mpr fun _ hR ↦ hR.le_infoCapacity_avgChannel q

/-- Single-state weak converse for AVCs: for every state `s : S`,
`avcAvgCapacity W ≤ infoCapacity (avcChannel W s)`. -/
theorem avcAvgCapacity_le_infoCapacity_avcChannel [Fintype X] [Fintype Y] [Finite S]
    (W : AVC X Y S) (s : S) :
    avcAvgCapacity W ≤ infoCapacity (avcChannel W s) := by
  have _ : Nonempty S := ⟨s⟩
  rw [← avgChannel_pure W s]
  exact avcAvgCapacity_le_infoCapacity_avgChannel W (PMF.pure s)

/-- **Symmetrizable AVC finite-blocklength converse**: if `U ∈ symmetrizerSet W` and `1 ≤ M`,
every deterministic `(n, M)` block code `C` suffers worst-case average block error at least
`(M - 1) / (2 * M)`. -/
theorem avcAvgBlockError_ge_of_symmetrizable [Fintype Y] [Fintype S] {n M : ℕ} (hM : 1 ≤ M)
    {W : AVC X Y S} {U : X → PMF S} (hU : U ∈ symmetrizerSet W) (C : ChannelBlockCode X Y n M) :
    ((M : ℝ) - 1) / (2 * (M : ℝ)) ≤ avcAvgBlockError W C := by
  have hM_pos : 0 < (M : ℝ) := Nat.cast_pos.mpr hM
  let q : Fin M → PMF (Fin n → S) := fun m' ↦ PMF.pi (fun i ↦ U (C.encoder m' i))
  let E : Fin M → Fin M → ℝ := fun m m' ↦
    ∑ s : Fin n → S, (q m' s).toReal * avcCodeWordError W C s m
  have hsym_n : ∀ m m' : Fin M,
      (q m').bind (avcExtend n W (C.encoder m)) = (q m).bind (avcExtend n W (C.encoder m')) := by
    intro m m'
    exact mem_symmetrizerSet_iff_bind.mp (pi_mem_symmetrizerSet_avcExtend n hU)
      (C.encoder m) (C.encoder m')
  have hE_eq : ∀ m m' : Fin M,
      E m m' = ∑ y : Fin n → Y,
        if C.decoder y ≠ m then ((q m').bind (avcExtend n W (C.encoder m)) y).toReal else 0 := by
    intro m m'
    dsimp only [E]
    have hpt : ∀ y : Fin n → Y,
        ((q m').bind (avcExtend n W (C.encoder m)) y).toReal =
          ∑ s : Fin n → S, (q m' s).toReal * (avcExtend n W (C.encoder m) s y).toReal :=
      fun y ↦ by
        rw [PMF.bind_apply, tsum_fintype,
          ENNReal.toReal_sum fun s _ ↦ ENNReal.mul_ne_top ((q m').apply_ne_top s)
            ((avcExtend n W (C.encoder m) s).apply_ne_top y)]
        exact Finset.sum_congr rfl fun s _ ↦ ENNReal.toReal_mul
    have hite : ∀ s : Fin n → S,
        (q m' s).toReal * avcCodeWordError W C s m =
          ∑ y : Fin n → Y,
            if C.decoder y ≠ m then
              (q m' s).toReal * (avcExtend n W (C.encoder m) s y).toReal
            else 0 := fun s ↦ by
      rw [avcCodeWordError_def, Finset.mul_sum]
      exact Finset.sum_congr rfl fun y _ ↦ by split_ifs <;> ring
    simp_rw [hite]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    split_ifs with hy
    · rw [hpt y]
    · simp
  have hpair : ∀ m m' : Fin M, m ≠ m' → 1 ≤ E m m' + E m' m := fun m m' hmm' ↦ by
    let P : PMF (Fin n → Y) := (q m').bind (avcExtend n W (C.encoder m))
    have hP_sym : (q m).bind (avcExtend n W (C.encoder m')) = P := (hsym_n m m').symm
    rw [hE_eq m m', hE_eq m' m, hP_sym]
    change (∑ y : Fin n → Y, if C.decoder y ≠ m then (P y).toReal else 0) +
        (∑ y : Fin n → Y, if C.decoder y ≠ m' then (P y).toReal else 0) ≥ 1
    rw [← Finset.sum_add_distrib]
    refine (P.sum_toReal_eq_one).symm.trans_le (Finset.sum_le_sum fun y _ ↦ ?_)
    have hP_nn : 0 ≤ (P y).toReal := ENNReal.toReal_nonneg
    by_cases hym : C.decoder y = m
    · have hym' : C.decoder y ≠ m' := hym ▸ hmm'
      split_ifs <;> linarith
    · split_ifs <;> linarith
  have hE_nn : ∀ m m' : Fin M, 0 ≤ E m m' := fun m m' ↦
    Finset.sum_nonneg fun s _ ↦
      mul_nonneg ENNReal.toReal_nonneg (avcCodeWordError_nonneg W C s m)
  have hrow_le : ∀ m' : Fin M, (∑ m : Fin M, E m m') / (M : ℝ) ≤ avcAvgBlockError W C := by
    intro m'
    have hsum : (∑ m : Fin M, E m m') / (M : ℝ) =
        ∑ s : Fin n → S, (q m' s).toReal * avcStateAvgBlockError W C s := by
      dsimp only [E]
      simp_rw [avcStateAvgBlockError_def, div_eq_inv_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      exact Finset.sum_congr rfl fun m _ ↦ by ring
    rw [hsum]
    calc ∑ s : Fin n → S, (q m' s).toReal * avcStateAvgBlockError W C s
        ≤ ∑ s : Fin n → S, (q m' s).toReal * avcAvgBlockError W C :=
          Finset.sum_le_sum fun s _ ↦
            mul_le_mul_of_nonneg_left (avcStateAvgBlockError_le_avcAvgBlockError W C s)
              ENNReal.toReal_nonneg
      _ = avcAvgBlockError W C := by
          rw [← Finset.sum_mul, (q m').sum_toReal_eq_one, one_mul]
  have hdouble_ge : (M : ℝ) * ((M : ℝ) - 1) ≤ 2 * ∑ m' : Fin M, ∑ m : Fin M, E m m' := by
    have h2 : 2 * (∑ m' : Fin M, ∑ m : Fin M, E m m') =
        ∑ m : Fin M, ∑ m' : Fin M, (E m m' + E m' m) := by
      calc 2 * (∑ m' : Fin M, ∑ m : Fin M, E m m')
          = (∑ m' : Fin M, ∑ m : Fin M, E m m') + (∑ m : Fin M, ∑ m' : Fin M, E m' m) :=
            two_mul _
        _ = (∑ m : Fin M, ∑ m' : Fin M, E m m') + (∑ m : Fin M, ∑ m' : Fin M, E m' m) :=
            congrArg (· + ∑ m : Fin M, ∑ m' : Fin M, E m' m) Finset.sum_comm
        _ = ∑ m : Fin M, ∑ m' : Fin M, (E m m' + E m' m) := by
            rw [← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun m _ ↦ Finset.sum_add_distrib.symm
    rw [h2]
    have hdiag : (M : ℝ) * ((M : ℝ) - 1) =
        ∑ m : Fin M, ∑ m' : Fin M, if m ≠ m' then (1 : ℝ) else 0 := by
      have hinner : ∀ m : Fin M, (∑ m' : Fin M, if m ≠ m' then (1 : ℝ) else 0) = (M : ℝ) - 1 := by
        intro m
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ m)]
        simp only [ne_eq, not_true_eq_false, ↓reduceIte, zero_add]
        have herase : ∑ m' ∈ Finset.univ.erase m, (if m ≠ m' then (1 : ℝ) else 0) =
            ∑ _m' ∈ Finset.univ.erase m, (1 : ℝ) :=
          Finset.sum_congr rfl fun m' hm' ↦ by
            split_ifs with h
            · rfl
            · exact False.elim (Finset.ne_of_mem_erase hm' (not_not.mp h).symm)
        rw [herase, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ m),
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
          Nat.cast_sub hM, Nat.cast_one]
      simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [hdiag]
    refine Finset.sum_le_sum fun m _ ↦ Finset.sum_le_sum fun m' _ ↦ ?_
    by_cases hmm' : m = m'
    · subst hmm'
      simp [add_nonneg (hE_nn m m) (hE_nn m m)]
    · have hne : (if m ≠ m' then (1 : ℝ) else 0) = 1 := by
        split_ifs with h
        · rfl
        · exact False.elim (h hmm')
      rw [hne]
      exact hpair m m' hmm'
  have havg_sum : (∑ m' : Fin M, ∑ m : Fin M, E m m') ≤
      (M : ℝ) * (M : ℝ) * avcAvgBlockError W C := by
    calc ∑ m' : Fin M, ∑ m : Fin M, E m m'
        = (M : ℝ) * ∑ m' : Fin M, ((∑ m : Fin M, E m m') / (M : ℝ)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun m' _ ↦ ?_
          rw [mul_div_cancel₀ _ hM_pos.ne']
      _ ≤ (M : ℝ) * ∑ _m' : Fin M, avcAvgBlockError W C :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun m' _ ↦ hrow_le m') hM_pos.le
      _ = (M : ℝ) * (M : ℝ) * avcAvgBlockError W C := by
          simp [mul_assoc]
  have h2M_pos : 0 < 2 * (M : ℝ) := by positivity
  rw [div_le_iff₀ h2M_pos]
  nlinarith

/-- No strictly positive rate `0 < R` is achievable under average block error for a symmetrizable
AVC `W`. -/
theorem not_isAchievableAVCAvgRate_of_isSymmetrizable [Fintype Y] [Fintype S] {W : AVC X Y S}
    (hW : IsSymmetrizable W) {R : ℝ} (hR : 0 < R) :
    ¬ IsAchievableAVCAvgRate W R := by
  rintro ⟨_, M, C, hM, herr⟩
  obtain ⟨U, hU⟩ := hW
  let N : ℕ := Nat.floor (1 / R) + 1
  have hN_ge1 : 1 ≤ N := Nat.le_add_left 1 _
  have hNR_gt1 : 1 < (N : ℝ) * R := by
    have hlt : 1 / R < (N : ℝ) := by
      dsimp only [N]
      push_cast
      exact Nat.lt_floor_add_one (1 / R)
    exact (div_lt_iff₀ hR).mp hlt
  have hev : ∀ᶠ n in Filter.atTop, (1 / 4 : ℝ) ≤ avcAvgBlockError W (C n) := by
    filter_upwards [eventually_ge_atTop N] with n hn
    have hn1 : 1 ≤ n := hN_ge1.trans hn
    obtain ⟨hMn1, hRn⟩ := hM n hn1
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
    have hlog_gt1 : 1 < Real.logb 2 (M n) := by
      have h1 : (N : ℝ) * R ≤ (n : ℝ) * R :=
        mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hn) hR.le
      have h2 : (n : ℝ) * R ≤ Real.logb 2 (M n) := by linarith [(le_div_iff₀ hn_pos).mp hRn]
      linarith
    have hMn_ne1 : M n ≠ 1 := by
      intro h1
      rw [h1, Nat.cast_one, Real.logb_one] at hlog_gt1
      linarith
    have hMn2 : 2 ≤ M n := by omega
    have hMn2_r : (2 : ℝ) ≤ (M n : ℝ) := by exact_mod_cast hMn2
    have hquarter : (1 / 4 : ℝ) ≤ ((M n : ℝ) - 1) / (2 * (M n : ℝ)) := by
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]
      linarith
    exact hquarter.trans (avcAvgBlockError_ge_of_symmetrizable hMn1 hU (C n))
  have hlim : (1 / 4 : ℝ) ≤ 0 := ge_of_tendsto herr hev
  linarith

/-- **Symmetrizable AVC capacity theorem (average error)**: every symmetrizable AVC has
`avcAvgCapacity W = 0`. -/
theorem avcAvgCapacity_eq_zero_of_isSymmetrizable [Finite X] [Fintype Y] [Fintype S] [Nonempty S]
    {W : AVC X Y S} (hW : IsSymmetrizable W) :
    avcAvgCapacity W = 0 := by
  rcases isEmpty_or_nonempty X with _ | _
  · have hemp : {R : ℝ | IsAchievableAVCAvgRate W R} = ∅ :=
      Set.eq_empty_of_forall_notMem fun R hR ↦ not_isAchievableAVCAvgRate_of_isEmpty W R hR
    rw [avcAvgCapacity_def, hemp, Real.sSup_empty]
  · refine le_antisymm ?_ (avcAvgCapacity_nonneg W)
    refine avcAvgCapacity_le_iff.mpr fun R hR ↦ ?_
    exact not_lt.mp fun hRpos ↦ not_isAchievableAVCAvgRate_of_isSymmetrizable hW hRpos hR

/-- **Symmetrizable AVC capacity theorem (maximum error)**: every symmetrizable AVC has
`avcMaxCapacity W = 0`. -/
theorem avcMaxCapacity_eq_zero_of_isSymmetrizable [Finite X] [Fintype Y] [Fintype S] [Nonempty S]
    {W : AVC X Y S} (hW : IsSymmetrizable W) :
    avcMaxCapacity W = 0 :=
  le_antisymm ((avcMaxCapacity_le_avcAvgCapacity W).trans_eq
    (avcAvgCapacity_eq_zero_of_isSymmetrizable hW)) (avcMaxCapacity_nonneg W)

end AVCCapacityAndConverses

/-! ### Concrete positive and negative non-vacuity witnesses -/

section AVCWitnesses

/-- Constant (completely noisy) AVC `W x s = p` independent of both input `x` and state `s`. -/
def constAVC {X Y S : Type*} (p : PMF Y) : AVC X Y S := fun _ _ ↦ p

/-- Definitional unfolding of `constAVC`. -/
lemma constAVC_def {X Y S : Type*} (p : PMF Y) :
    (constAVC p : AVC X Y S) = fun _ _ ↦ p := by rfl

/-- Pointwise evaluation of `constAVC p` at input `x` and state `s`. -/
@[simp, grind =]
theorem constAVC_apply {X Y S : Type*} (p : PMF Y) (x : X) (s : S) :
    constAVC p x s = p := by rfl

/-- Every constant AVC `constAVC p` on a nonempty finite state alphabet is symmetrizable. -/
theorem isSymmetrizable_constAVC {X Y S : Type*} [Fintype S] [Nonempty S] (p : PMF Y) :
    IsSymmetrizable (constAVC p : AVC X Y S) :=
  ⟨fun _ ↦ PMF.pure (Classical.arbitrary S), fun _ _ _ ↦ rfl⟩

/-- Every constant AVC `constAVC p` has `avcAvgCapacity = 0`. -/
theorem avcAvgCapacity_constAVC {X Y S : Type*} [Finite X] [Fintype Y] [Finite S] [Nonempty S]
    (p : PMF Y) :
    avcAvgCapacity (constAVC p : AVC X Y S) = 0 := by
  have _ : Fintype S := Fintype.ofFinite S
  exact avcAvgCapacity_eq_zero_of_isSymmetrizable (isSymmetrizable_constAVC p)

/-- Every constant AVC `constAVC p` has `avcMaxCapacity = 0`. -/
theorem avcMaxCapacity_constAVC {X Y S : Type*} [Finite X] [Fintype Y] [Finite S] [Nonempty S]
    (p : PMF Y) :
    avcMaxCapacity (constAVC p : AVC X Y S) = 0 := by
  have _ : Fintype S := Fintype.ofFinite S
  exact avcMaxCapacity_eq_zero_of_isSymmetrizable (isSymmetrizable_constAVC p)

/-- State-independent noiseless AVC `W x s = PMF.pure x` on alphabet `X` with state space `S`. -/
def noiselessAVC {X S : Type*} : AVC X X S := fun x _ ↦ PMF.pure x

/-- Definitional unfolding of `noiselessAVC`. -/
lemma noiselessAVC_def {X S : Type*} :
    (noiselessAVC : AVC X X S) = fun x _ ↦ PMF.pure x := by rfl

/-- Pointwise evaluation of `noiselessAVC` at input `x` and state `s`. -/
@[simp, grind =]
theorem noiselessAVC_apply {X S : Type*} (x : X) (s : S) :
    (noiselessAVC : AVC X X S) x s = PMF.pure x := by rfl

/-- On any nontrivial input alphabet `X`, `noiselessAVC` is not symmetrizable. -/
theorem not_isSymmetrizable_noiselessAVC {X S : Type*} [Nontrivial X] [Fintype S] :
    ¬ IsSymmetrizable (noiselessAVC : AVC X X S) := by
  rintro ⟨U, hU⟩
  obtain ⟨x, x', hxx'⟩ := exists_pair_ne X
  have heq := mem_symmetrizerSet_iff.mp hU x x' x
  have hlhs : (∑ s : S, ((noiselessAVC : AVC X X S) x s x).toReal * (U x' s).toReal) = 1 := by
    simp only [noiselessAVC_apply, PMF.pure_apply_self, ENNReal.toReal_one, one_mul]
    exact (U x').sum_toReal_eq_one
  have hrhs : (∑ s : S, ((noiselessAVC : AVC X X S) x' s x).toReal * (U x s).toReal) = 0 := by
    refine Finset.sum_eq_zero fun s _ ↦ ?_
    simp [noiselessAVC_apply, PMF.pure_apply, hxx']
  linarith

/-- Rate `Real.logb 2 (Fintype.card X)` is achievable with zero decoding error under maximum block
error on `noiselessAVC`. -/
theorem isAchievableAVCMaxRate_noiselessAVC {X S : Type*} [Fintype X] [Nonempty X] :
    IsAchievableAVCMaxRate (noiselessAVC : AVC X X S) (Real.logb 2 (Fintype.card X)) := by
  classical
  let k : ℕ := Fintype.card X
  have hk1 : 1 ≤ k := Fintype.card_pos
  have hcard : ∀ n : ℕ, Fintype.card (Fin n → X) = k ^ n := fun n ↦ by simp [k]
  let eqv : ∀ n : ℕ, Fin (k ^ n) ≃ (Fin n → X) := fun n ↦
    (Fintype.equivFinOfCardEq (hcard n)).symm
  let C : ∀ n : ℕ, ChannelBlockCode X X n (k ^ n) := fun n ↦
    { encoder := eqv n, decoder := (eqv n).symm }
  refine ⟨Real.logb_nonneg one_lt_two (by exact_mod_cast hk1), fun n ↦ k ^ n, C, ?_, ?_⟩
  · intro n hn
    refine ⟨Nat.one_le_pow n k hk1, ?_⟩
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    rw [le_div_iff₀ hn_pos, Nat.cast_pow, Real.logb_pow, mul_comm]
  · have herr0 : ∀ n : ℕ, avcMaxBlockError (noiselessAVC : AVC X X S) (C n) = 0 := fun n ↦ by
      have hstate0 : ∀ s : Fin n → S,
          avcStateMaxBlockError (noiselessAVC : AVC X X S) (C n) s = 0 := fun s ↦ by
        refine le_antisymm
          ((avcStateMaxBlockError_le_iff _ (C n) s (Nat.one_le_pow n k hk1)).mpr fun m ↦ ?_)
          (avcStateMaxBlockError_nonneg _ (C n) s)
        rw [avcCodeWordError_def]
        refine (Finset.sum_eq_zero fun y _ ↦ ?_).le
        split_ifs with hdec
        · have hy_ne : y ≠ eqv n m := fun hy ↦ hdec (by simp [C, hy])
          obtain ⟨i, hi⟩ := Function.ne_iff.mp hy_ne
          have hpi : avcExtend n (noiselessAVC : AVC X X S) ((C n).encoder m) s y = 0 := by
            rw [avcExtend_apply, PMF.pi_apply]
            exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [C, PMF.pure_apply, hi])
          rw [hpi]
          simp
        · rfl
      rw [avcMaxBlockError_def]
      simp_rw [hstate0]
      rcases isEmpty_or_nonempty (Fin n → S) with _ | _
      · rw [Set.range_eq_empty, Real.sSup_empty]
      · simp [Set.range_const]
    simp_rw [herr0]
    exact tendsto_const_nhds

/-- Maximum-error capacity of `noiselessAVC` equals `Real.logb 2 (Fintype.card X)`. -/
theorem avcMaxCapacity_noiselessAVC {X S : Type*} [Fintype X] [Nonempty X] [Finite S]
    [Nonempty S] :
    avcMaxCapacity (noiselessAVC : AVC X X S) = Real.logb 2 (Fintype.card X) := by
  let s₀ : S := Classical.arbitrary S
  have hle_max : Real.logb 2 (Fintype.card X) ≤ avcMaxCapacity (noiselessAVC : AVC X X S) := by
    rw [avcMaxCapacity_def]
    exact le_csSup (bddAbove_isAchievableAVCMaxRate _) isAchievableAVCMaxRate_noiselessAVC
  have havg_le : avcAvgCapacity (noiselessAVC : AVC X X S) ≤ Real.logb 2 (Fintype.card X) :=
    (avcAvgCapacity_le_infoCapacity_avcChannel _ s₀).trans (infoCapacity_le_logb_card_left _)
  exact le_antisymm ((avcMaxCapacity_le_avcAvgCapacity _).trans havg_le) hle_max

/-- Average-error capacity of `noiselessAVC` equals `Real.logb 2 (Fintype.card X)`. -/
theorem avcAvgCapacity_noiselessAVC {X S : Type*} [Fintype X] [Nonempty X] [Finite S]
    [Nonempty S] :
    avcAvgCapacity (noiselessAVC : AVC X X S) = Real.logb 2 (Fintype.card X) := by
  let s₀ : S := Classical.arbitrary S
  have hle_avg : Real.logb 2 (Fintype.card X) ≤ avcAvgCapacity (noiselessAVC : AVC X X S) :=
    (avcMaxCapacity_noiselessAVC (X := X) (S := S)).symm.trans_le
      (avcMaxCapacity_le_avcAvgCapacity _)
  have havg_le : avcAvgCapacity (noiselessAVC : AVC X X S) ≤ Real.logb 2 (Fintype.card X) :=
    (avcAvgCapacity_le_infoCapacity_avcChannel _ s₀).trans (infoCapacity_le_logb_card_left _)
  exact le_antisymm havg_le hle_avg

/-- Binary witness: `constAVC p` on `Bool` is symmetrizable. -/
theorem isSymmetrizable_constAVC_bool (p : PMF Bool) :
    IsSymmetrizable (constAVC p : AVC Bool Bool Bool) :=
  isSymmetrizable_constAVC p

/-- Binary witness: `constAVC p` on `Bool` has `avcAvgCapacity = 0`. -/
theorem avcAvgCapacity_constAVC_bool (p : PMF Bool) :
    avcAvgCapacity (constAVC p : AVC Bool Bool Bool) = 0 :=
  avcAvgCapacity_constAVC p

/-- Binary witness: `constAVC p` on `Bool` has `avcMaxCapacity = 0`. -/
theorem avcMaxCapacity_constAVC_bool (p : PMF Bool) :
    avcMaxCapacity (constAVC p : AVC Bool Bool Bool) = 0 :=
  avcMaxCapacity_constAVC p

/-- Binary witness: `noiselessAVC` on `Bool` is not symmetrizable. -/
theorem not_isSymmetrizable_noiselessAVC_bool :
    ¬ IsSymmetrizable (noiselessAVC : AVC Bool Bool Bool) :=
  not_isSymmetrizable_noiselessAVC

/-- Binary witness: `noiselessAVC` on `Bool` has `avcAvgCapacity = 1`. -/
theorem avcAvgCapacity_noiselessAVC_bool :
    avcAvgCapacity (noiselessAVC : AVC Bool Bool Bool) = 1 := by
  rw [avcAvgCapacity_noiselessAVC, Fintype.card_bool, Nat.cast_ofNat,
    Real.logb_self_eq_one one_lt_two]

/-- Binary witness: `noiselessAVC` on `Bool` has `avcMaxCapacity = 1`. -/
theorem avcMaxCapacity_noiselessAVC_bool :
    avcMaxCapacity (noiselessAVC : AVC Bool Bool Bool) = 1 := by
  rw [avcMaxCapacity_noiselessAVC, Fintype.card_bool, Nat.cast_ofNat,
    Real.logb_self_eq_one one_lt_two]

/-- Combined positive and negative non-vacuity witness on `AVC Bool Bool Bool`, exhibiting a
symmetrizable AVC with zero average- and maximum-error capacity alongside a non-symmetrizable
AVC with capacity `1` bit per channel use. -/
theorem exists_bool_avc_symmetrizable_dichotomy :
    ∃ W₀ W₁ : AVC Bool Bool Bool,
      IsSymmetrizable W₀ ∧ avcAvgCapacity W₀ = 0 ∧ avcMaxCapacity W₀ = 0 ∧
      ¬ IsSymmetrizable W₁ ∧ avcAvgCapacity W₁ = 1 ∧ avcMaxCapacity W₁ = 1 :=
  ⟨constAVC (PMF.uniformFintype Bool), noiselessAVC,
    isSymmetrizable_constAVC_bool _, avcAvgCapacity_constAVC_bool _, avcMaxCapacity_constAVC_bool _,
    not_isSymmetrizable_noiselessAVC_bool, avcAvgCapacity_noiselessAVC_bool,
    avcMaxCapacity_noiselessAVC_bool⟩

end AVCWitnesses

end PaperLib.InformationTheory

end
