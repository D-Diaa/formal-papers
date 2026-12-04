module

public import PaperLib.NumericalAnalysis.IntervalArithmetic.BoxSearch
public import PaperLib.NumericalAnalysis.NeuralNetwork.Operations

/-!
# Symbolic Linear Relaxation, Layerwise Back-Substitution, and Robustness Certification

This module develops symbolic affine relaxation pairs (`PaperLib.NumericalAnalysis.LinearBounds`),
concrete hyper-rectangle extremization and interval concretization, single-step affine and
scalar-activation composition, triangle linear relaxations for ReLU
(`PaperLib.NumericalAnalysis.reluRelax`) and McCormick bilinear envelopes, recursive layerwise
back-substitution on feedforward neural networks (`PaperLib.NeuralNetwork.ANNChain` and
`PaperLib.NeuralNetwork.ANN`), and certified `ℓ^∞` classifier robustness.

## Main declarations

- **Symbolic linear relaxations & box concretization (`namespace PaperLib.NumericalAnalysis`)**:
  `PaperLib.NumericalAnalysis.LinearBounds`, `PaperLib.NumericalAnalysis.LinearBounds.IsSound`,
  `PaperLib.NumericalAnalysis.LinearBounds.isSound_def`,
  `PaperLib.NumericalAnalysis.LinearBounds.isSound_iff`,
  `PaperLib.NumericalAnalysis.LinearBounds.isSound_lower`,
  `PaperLib.NumericalAnalysis.LinearBounds.isSound_upper`,
  `PaperLib.NumericalAnalysis.LinearBounds.identity`,
  `PaperLib.NumericalAnalysis.LinearBounds.isSound_identity`,
  `PaperLib.NumericalAnalysis.AffineBound.minOnBox`,
  `PaperLib.NumericalAnalysis.AffineBound.maxOnBox`,
  `PaperLib.NumericalAnalysis.AffineBound.minOnBox_le_maxOnBox`,
  `PaperLib.NumericalAnalysis.AffineBound.toRealInterval`,
  `PaperLib.NumericalAnalysis.AffineBound.mem_toRealInterval`,
  `PaperLib.NumericalAnalysis.AffineBound.exists_eval_eq_minOnBox`,
  `PaperLib.NumericalAnalysis.AffineBound.exists_eval_eq_maxOnBox`,
  `PaperLib.NumericalAnalysis.LinearBounds.minOnBox`,
  `PaperLib.NumericalAnalysis.LinearBounds.maxOnBox`,
  `PaperLib.NumericalAnalysis.LinearBounds.minOnBox_le_maxOnBox_of_isSound`,
  `PaperLib.NumericalAnalysis.LinearBounds.toRealInterval?`,
  `PaperLib.NumericalAnalysis.LinearBounds.mem_of_isSound`.
- **Single-step back-substitution & scalar composition**:
  `PaperLib.NumericalAnalysis.AffineBound.composeLinear`,
  `PaperLib.NumericalAnalysis.AffineBound.isSound_composeLinear`,
  `PaperLib.NumericalAnalysis.LinearBounds.composeLinear`,
  `PaperLib.NumericalAnalysis.LinearBounds.isSound_composeLinear`,
  `PaperLib.NumericalAnalysis.LinearBounds.retarget`,
  `PaperLib.NeuralNetwork.AffineLayer.backSubstitute`,
  `PaperLib.NeuralNetwork.AffineLayer.isSound_backSubstitute`,
  `PaperLib.NumericalAnalysis.LinearBounds.compScalar`,
  `PaperLib.NumericalAnalysis.LinearBounds.isSound_compScalar`.
- **ReLU triangle relaxation & McCormick bilinear envelopes**:
  `PaperLib.NumericalAnalysis.reluRelax`, `PaperLib.NumericalAnalysis.isSound_reluRelax`,
  `PaperLib.NumericalAnalysis.mccormickLower₁`, `PaperLib.NumericalAnalysis.mccormickLower₂`,
  `PaperLib.NumericalAnalysis.mccormickUpper₁`, `PaperLib.NumericalAnalysis.mccormickUpper₂`,
  `PaperLib.NumericalAnalysis.mccormickLower₁_le_mul`,
  `PaperLib.NumericalAnalysis.mccormickLower₂_le_mul`,
  `PaperLib.NumericalAnalysis.mul_le_mccormickUpper₁`,
  `PaperLib.NumericalAnalysis.mul_le_mccormickUpper₂`,
  `PaperLib.NumericalAnalysis.LinearBounds.mul`,
  `PaperLib.NumericalAnalysis.LinearBounds.isSound_mul`.
- **Network back-substitution & `ℓ^∞` robustness certification**:
  `PaperLib.NeuralNetwork.ANNChain.realizePrefix`,
  `PaperLib.NeuralNetwork.ANNChain.realizePrefix_length`,
  `PaperLib.NeuralNetwork.ANNChain.backSubstitutePrefix`,
  `PaperLib.NeuralNetwork.ANNChain.isSound_backSubstitutePrefix`,
  `PaperLib.NeuralNetwork.ANNChain.layerRowBounds`,
  `PaperLib.NeuralNetwork.ANNChain.crownStep`,
  `PaperLib.NeuralNetwork.ANNChain.layerBoundsGo`,
  `PaperLib.NeuralNetwork.ANNChain.layerBounds`,
  `PaperLib.NeuralNetwork.ANNChain.isSound_layerBounds`,
  `PaperLib.NeuralNetwork.ANNChain.backSubstituteChain`,
  `PaperLib.NeuralNetwork.ANNChain.isSound_backSubstituteChain`,
  `PaperLib.NeuralNetwork.ANN.backSubstitute`,
  `PaperLib.NeuralNetwork.ANN.isSound_backSubstitute`,
  `PaperLib.NeuralNetwork.ANN.certifiedRobust_of_backSubstitute`.

## References

- R. E. Moore, R. B. Kearfott, and M. J. Cloud, *Introduction to Interval Analysis*,
  SIAM, 2009, `doi:10.1137/1.9780898717716`.
- G. P. McCormick, *Computability of global solutions to factorable nonconvex programs:
  Part I — Convex underestimating problems*, Mathematical Programming 10 (1976), 147–175,
  `doi:10.1007/bf01580665`.
- H. Zhang, T.-W. Weng, P.-Y. Chen, C.-J. Hsieh, and L. Daniel, *Efficient Neural Network
  Robustness Certification with General Activation Functions* (CROWN), NeurIPS 2018,
  `doi:10.48550/arxiv.1811.00866`.
-/

public section

open _root_.NumericalAnalysis _root_.NeuralNetwork

namespace PaperLib.NumericalAnalysis

noncomputable section

/-! ### Symbolic Linear Relaxation Pairs and Concrete Box Extremization -/

/-- A pair of affine lower and upper bounds `(lower, upper)` on `Fin d → ℝ`. -/
@[ext]
structure LinearBounds (d : ℕ) where
  /-- Lower affine functional. -/
  lower : AffineBound d
  /-- Upper affine functional. -/
  upper : AffineBound d

namespace LinearBounds

variable {d : ℕ}

/-- Soundness predicate: `L` encloses `f : (Fin d → ℝ) → ℝ` on box `B` when
`L.lower.eval x ≤ f x ≤ L.upper.eval x` for every `x ∈ B`. -/
@[expose]
def IsSound (L : LinearBounds d) (f : (Fin d → ℝ) → ℝ) (B : RealBox d) : Prop :=
  (∀ x, B.mem x → L.lower.eval x ≤ f x) ∧ (∀ x, B.mem x → f x ≤ L.upper.eval x)

/-- Definitional characterization of symbolic bound soundness. -/
theorem isSound_def (L : LinearBounds d) (f : (Fin d → ℝ) → ℝ) (B : RealBox d) :
    L.IsSound f B ↔
      (∀ x, B.mem x → L.lower.eval x ≤ f x) ∧ (∀ x, B.mem x → f x ≤ L.upper.eval x) :=
  Iff.rfl

/-- Pointwise equivalence characterizing symbolic bound soundness. -/
@[grind =]
theorem isSound_iff (L : LinearBounds d) (f : (Fin d → ℝ) → ℝ) (B : RealBox d) :
    L.IsSound f B ↔ ∀ x, B.mem x → L.lower.eval x ≤ f x ∧ f x ≤ L.upper.eval x :=
  ⟨fun h x hx ↦ ⟨h.1 x hx, h.2 x hx⟩, fun h ↦ ⟨fun x hx ↦ (h x hx).1, fun x hx ↦ (h x hx).2⟩⟩

/-- Lower-bound projection of symbolic bound soundness. -/
theorem isSound_lower {L : LinearBounds d} {f : (Fin d → ℝ) → ℝ} {B : RealBox d}
    (h : L.IsSound f B) {x : Fin d → ℝ} (hx : B.mem x) : L.lower.eval x ≤ f x :=
  h.1 x hx

/-- Upper-bound projection of symbolic bound soundness. -/
theorem isSound_upper {L : LinearBounds d} {f : (Fin d → ℝ) → ℝ} {B : RealBox d}
    (h : L.IsSound f B) {x : Fin d → ℝ} (hx : B.mem x) : f x ≤ L.upper.eval x :=
  h.2 x hx

/-- Exact coordinate projection bounds `x j ≤ x j ≤ x j` on `Fin d → ℝ`. -/
@[expose]
def identity (d : ℕ) : Fin d → LinearBounds d :=
  fun j ↦
    let aff : AffineBound d := ⟨fun i ↦ if i = j then 1 else 0, 0⟩
    ⟨aff, aff⟩

@[simp, grind =]
lemma identity_lower_coeff (d : ℕ) (j i : Fin d) :
    (identity d j).lower.coeff i = if i = j then 1 else 0 := rfl

@[simp, grind =]
lemma identity_lower_offset (d : ℕ) (j : Fin d) : (identity d j).lower.offset = 0 := rfl

@[simp, grind =]
lemma identity_upper_coeff (d : ℕ) (j i : Fin d) :
    (identity d j).upper.coeff i = if i = j then 1 else 0 := rfl

@[simp, grind =]
lemma identity_upper_offset (d : ℕ) (j : Fin d) : (identity d j).upper.offset = 0 := rfl

@[grind =]
lemma eval_identity_lower (d : ℕ) (j : Fin d) (x : Fin d → ℝ) :
    (identity d j).lower.eval x = x j := by
  simp [AffineBound.eval_apply]

@[grind =]
lemma eval_identity_upper (d : ℕ) (j : Fin d) (x : Fin d → ℝ) :
    (identity d j).upper.eval x = x j := by
  simp [AffineBound.eval_apply]

/-- The coordinate projection bounds `LinearBounds.identity d j` are sound for `x ↦ x j` on every
box `B : RealBox d`. -/
theorem isSound_identity (B : RealBox d) (j : Fin d) :
    (LinearBounds.identity d j).IsSound (fun x ↦ x j) B :=
  ⟨fun x _ ↦ by simp, fun x _ ↦ by simp⟩

end LinearBounds

namespace AffineBound

variable {d : ℕ}

/-- Concrete minimum `(∑ i, (max (L.coeff i) 0 * (B.coord i).lo + min (L.coeff i) 0 *`
`(B.coord i).hi)) + L.offset` of an affine functional `L` over `B`. -/
@[expose]
def minOnBox (L : AffineBound d) (B : RealBox d) : ℝ :=
  (∑ i : Fin d, (max (L.coeff i) 0 * (B.coord i).lo + min (L.coeff i) 0 * (B.coord i).hi)) +
    L.offset

/-- Definitional characterization of `AffineBound.minOnBox`. -/
theorem minOnBox_def (L : AffineBound d) (B : RealBox d) :
    L.minOnBox B =
      (∑ i : Fin d, (max (L.coeff i) 0 * (B.coord i).lo + min (L.coeff i) 0 * (B.coord i).hi)) +
        L.offset :=
  rfl

/-- Concrete maximum `(∑ i, (max (L.coeff i) 0 * (B.coord i).hi + min (L.coeff i) 0 *`
`(B.coord i).lo)) + L.offset` of an affine functional `L` over `B`. -/
@[expose]
def maxOnBox (L : AffineBound d) (B : RealBox d) : ℝ :=
  (∑ i : Fin d, (max (L.coeff i) 0 * (B.coord i).hi + min (L.coeff i) 0 * (B.coord i).lo)) +
    L.offset

/-- Definitional characterization of `AffineBound.maxOnBox`. -/
theorem maxOnBox_def (L : AffineBound d) (B : RealBox d) :
    L.maxOnBox B =
      (∑ i : Fin d, (max (L.coeff i) 0 * (B.coord i).hi + min (L.coeff i) 0 * (B.coord i).lo)) +
        L.offset :=
  rfl

private lemma pos_neg_part_mul_le (w lo hi x : ℝ) (hx : lo ≤ x ∧ x ≤ hi) :
    max w 0 * lo + min w 0 * hi ≤ w * x ∧ w * x ≤ max w 0 * hi + min w 0 * lo := by
  rcases le_total 0 w with hw | hw
  · simp only [max_eq_left hw, min_eq_right hw, zero_mul, add_zero]
    exact ⟨mul_le_mul_of_nonneg_left hx.1 hw, mul_le_mul_of_nonneg_left hx.2 hw⟩
  · simp only [max_eq_right hw, min_eq_left hw, zero_mul, zero_add]
    exact ⟨mul_le_mul_of_nonpos_left hx.2 hw, mul_le_mul_of_nonpos_left hx.1 hw⟩

/-- Concrete minimum of an affine bound over a box never exceeds its concrete maximum. -/
theorem minOnBox_le_maxOnBox (L : AffineBound d) (B : RealBox d) :
    L.minOnBox B ≤ L.maxOnBox B := by
  rw [minOnBox_def, maxOnBox_def]
  refine add_le_add (Finset.sum_le_sum fun i _ ↦ ?_) le_rfl
  exact add_le_add
    (mul_le_mul_of_nonneg_left (B.coord i).le (le_max_right _ _))
    (mul_le_mul_of_nonpos_left (B.coord i).le (min_le_right _ _))

/-- Exact concrete interval enclosure `[L.minOnBox B, L.maxOnBox B]` of `L` over `B`. -/
@[expose]
def toRealInterval (L : AffineBound d) (B : RealBox d) : RealInterval :=
  ⟨L.minOnBox B, L.maxOnBox B, L.minOnBox_le_maxOnBox B⟩

@[simp, grind =]
lemma toRealInterval_lo (L : AffineBound d) (B : RealBox d) :
    (L.toRealInterval B).lo = L.minOnBox B := rfl

@[simp, grind =]
lemma toRealInterval_hi (L : AffineBound d) (B : RealBox d) :
    (L.toRealInterval B).hi = L.maxOnBox B := rfl

/-- Soundness of box concretization for affine bounds: for every `x ∈ B`,
`L.minOnBox B ≤ L.eval x ≤ L.maxOnBox B`. -/
theorem mem_toRealInterval {L : AffineBound d} {B : RealBox d} {x : Fin d → ℝ}
    (hx : B.mem x) : (L.toRealInterval B).mem (L.eval x) := by
  rw [RealInterval.mem_def, toRealInterval_lo, toRealInterval_hi, minOnBox_def, maxOnBox_def,
    eval_apply]
  refine ⟨add_le_add (Finset.sum_le_sum fun i _ ↦ ?_) le_rfl,
    add_le_add (Finset.sum_le_sum fun i _ ↦ ?_) le_rfl⟩
  · exact (pos_neg_part_mul_le (L.coeff i) (B.coord i).lo (B.coord i).hi (x i) (hx i)).1
  · exact (pos_neg_part_mul_le (L.coeff i) (B.coord i).lo (B.coord i).hi (x i) (hx i)).2

/-- Corner attainment witness for `L.minOnBox B` on `B`. -/
theorem exists_eval_eq_minOnBox (L : AffineBound d) (B : RealBox d) :
    ∃ x, B.mem x ∧ L.eval x = L.minOnBox B := by
  refine ⟨fun i ↦ if 0 ≤ L.coeff i then (B.coord i).lo else (B.coord i).hi, fun i ↦ ?_, ?_⟩
  · by_cases hi : 0 ≤ L.coeff i
    · simp only [hi, ↓reduceIte]
      exact (B.coord i).mem_lo
    · simp only [hi, ↓reduceIte]
      exact (B.coord i).mem_hi
  · rw [eval_apply, minOnBox_def]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hi : 0 ≤ L.coeff i
    · simp only [hi, ↓reduceIte, max_eq_left hi, min_eq_right hi, zero_mul, add_zero]
    · have hle : L.coeff i ≤ 0 := le_of_not_ge hi
      simp only [hi, ↓reduceIte, max_eq_right hle, min_eq_left hle, zero_mul, zero_add]

/-- Corner attainment witness for `L.maxOnBox B` on `B`. -/
theorem exists_eval_eq_maxOnBox (L : AffineBound d) (B : RealBox d) :
    ∃ x, B.mem x ∧ L.eval x = L.maxOnBox B := by
  refine ⟨fun i ↦ if 0 ≤ L.coeff i then (B.coord i).hi else (B.coord i).lo, fun i ↦ ?_, ?_⟩
  · by_cases hi : 0 ≤ L.coeff i
    · simp only [hi, ↓reduceIte]
      exact (B.coord i).mem_hi
    · simp only [hi, ↓reduceIte]
      exact (B.coord i).mem_lo
  · rw [eval_apply, maxOnBox_def]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hi : 0 ≤ L.coeff i
    · simp only [hi, ↓reduceIte, max_eq_left hi, min_eq_right hi, zero_mul, add_zero]
    · have hle : L.coeff i ≤ 0 := le_of_not_ge hi
      simp only [hi, ↓reduceIte, max_eq_right hle, min_eq_left hle, zero_mul, zero_add]

/-- Midpoint-radius characterization of `L.minOnBox B`. -/
theorem minOnBox_eq_mid_rad (L : AffineBound d) (B : RealBox d) :
    L.minOnBox B = L.eval B.mid - ∑ i : Fin d, |L.coeff i| * (B.coord i).rad := by
  rw [minOnBox_def, eval_apply]
  have hsum : (∑ i : Fin d, (max (L.coeff i) 0 * (B.coord i).lo +
      min (L.coeff i) 0 * (B.coord i).hi)) =
      (∑ i : Fin d, L.coeff i * B.mid i) - ∑ i : Fin d, |L.coeff i| * (B.coord i).rad := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [RealBox.mid_apply, RealInterval.lo_eq_mid_sub_rad, RealInterval.hi_eq_mid_add_rad]
    rcases le_total 0 (L.coeff i) with hi | hi
    · rw [max_eq_left hi, min_eq_right hi, abs_of_nonneg hi]; ring
    · rw [max_eq_right hi, min_eq_left hi, abs_of_nonpos hi]; ring
  rw [hsum]; ring

/-- Midpoint-radius characterization of `L.maxOnBox B`. -/
theorem maxOnBox_eq_mid_rad (L : AffineBound d) (B : RealBox d) :
    L.maxOnBox B = L.eval B.mid + ∑ i : Fin d, |L.coeff i| * (B.coord i).rad := by
  rw [maxOnBox_def, eval_apply]
  have hsum : (∑ i : Fin d, (max (L.coeff i) 0 * (B.coord i).hi +
      min (L.coeff i) 0 * (B.coord i).lo)) =
      (∑ i : Fin d, L.coeff i * B.mid i) + ∑ i : Fin d, |L.coeff i| * (B.coord i).rad := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [RealBox.mid_apply, RealInterval.lo_eq_mid_sub_rad, RealInterval.hi_eq_mid_add_rad]
    rcases le_total 0 (L.coeff i) with hi | hi
    · rw [max_eq_left hi, min_eq_right hi, abs_of_nonneg hi]; ring
    · rw [max_eq_right hi, min_eq_left hi, abs_of_nonpos hi]; ring
  rw [hsum]; ring

end AffineBound

namespace LinearBounds

variable {d : ℕ}

/-- Concrete lower bound `L.lower.minOnBox B` of a symbolic bound pair `L` on `B`. -/
@[expose]
def minOnBox (L : LinearBounds d) (B : RealBox d) : ℝ := L.lower.minOnBox B

/-- Definitional characterization of `LinearBounds.minOnBox`. -/
theorem minOnBox_def (L : LinearBounds d) (B : RealBox d) :
    L.minOnBox B = L.lower.minOnBox B := rfl

/-- Concrete upper bound `L.upper.maxOnBox B` of a symbolic bound pair `L` on `B`. -/
@[expose]
def maxOnBox (L : LinearBounds d) (B : RealBox d) : ℝ := L.upper.maxOnBox B

/-- Definitional characterization of `LinearBounds.maxOnBox`. -/
theorem maxOnBox_def (L : LinearBounds d) (B : RealBox d) :
    L.maxOnBox B = L.upper.maxOnBox B := rfl

/-- For any sound symbolic relaxation `L` on `B`, `L.minOnBox B ≤ L.maxOnBox B`. -/
theorem minOnBox_le_maxOnBox_of_isSound {L : LinearBounds d} {f : (Fin d → ℝ) → ℝ}
    {B : RealBox d} (hL : L.IsSound f B) : L.minOnBox B ≤ L.maxOnBox B := by
  obtain ⟨x, hx⟩ := B.nonempty
  have hlo : L.minOnBox B ≤ L.lower.eval x := (L.lower.mem_toRealInterval hx).1
  have hhi : L.upper.eval x ≤ L.maxOnBox B := (L.upper.mem_toRealInterval hx).2
  exact le_trans hlo (le_trans (le_trans (hL.1 x hx) (hL.2 x hx)) hhi)

/-- Partial interval concretization of `L` on `B`, returning `some [L.minOnBox B, L.maxOnBox B]`
whenever `L.minOnBox B ≤ L.maxOnBox B`. -/
@[expose]
def toRealInterval? (L : LinearBounds d) (B : RealBox d) : Option RealInterval :=
  if h : L.minOnBox B ≤ L.maxOnBox B then some ⟨L.minOnBox B, L.maxOnBox B, h⟩ else none

/-- Characterization of when `L.toRealInterval? B` returns `some K`. -/
theorem toRealInterval?_eq_some_iff (L : LinearBounds d) (B : RealBox d) (K : RealInterval) :
    L.toRealInterval? B = some K ↔
      L.minOnBox B ≤ L.maxOnBox B ∧ K.lo = L.minOnBox B ∧ K.hi = L.maxOnBox B := by
  rw [toRealInterval?]
  split_ifs with h
  · constructor
    · intro hK
      obtain rfl := Option.some.inj hK
      exact ⟨h, rfl, rfl⟩
    · rintro ⟨_, hlo, hhi⟩
      exact congrArg some (RealInterval.ext hlo.symm hhi.symm)
  · exact ⟨fun hK ↦ by simp at hK, fun ⟨h', _⟩ ↦ absurd h' h⟩

/-- Concrete interval enclosure soundness: if `L.IsSound f B`, then
`L.minOnBox B ≤ f x ∧ f x ≤ L.maxOnBox B` for all `x ∈ B`. -/
theorem mem_of_isSound {L : LinearBounds d} {f : (Fin d → ℝ) → ℝ} {B : RealBox d}
    (hL : L.IsSound f B) {x : Fin d → ℝ} (hx : B.mem x) :
    L.minOnBox B ≤ f x ∧ f x ≤ L.maxOnBox B :=
  ⟨le_trans (L.lower.mem_toRealInterval hx).1 (hL.1 x hx),
   le_trans (hL.2 x hx) (L.upper.mem_toRealInterval hx).2⟩

/-- Totalized concrete interval `[L.minOnBox B, max (L.minOnBox B) (L.maxOnBox B)]` coinciding
with `[L.minOnBox B, L.maxOnBox B]` whenever `L.minOnBox B ≤ L.maxOnBox B`. -/
@[expose]
def boundInterval (L : LinearBounds d) (B : RealBox d) : RealInterval :=
  ⟨L.minOnBox B, max (L.minOnBox B) (L.maxOnBox B), le_max_left _ _⟩

@[simp, grind =]
lemma boundInterval_lo (L : LinearBounds d) (B : RealBox d) :
    (L.boundInterval B).lo = L.minOnBox B := rfl

lemma boundInterval_hi_of_le {L : LinearBounds d} {B : RealBox d}
    (h : L.minOnBox B ≤ L.maxOnBox B) :
    (L.boundInterval B).hi = L.maxOnBox B :=
  max_eq_right h

/-- Membership in `L.boundInterval B` for any sound symbolic relaxation `L` on `B`. -/
theorem mem_boundInterval_of_isSound {L : LinearBounds d} {f : (Fin d → ℝ) → ℝ}
    {B : RealBox d} (hL : L.IsSound f B) {x : Fin d → ℝ} (hx : B.mem x) :
    (L.boundInterval B).mem (f x) := by
  rw [RealInterval.mem_def, boundInterval_lo,
    boundInterval_hi_of_le (minOnBox_le_maxOnBox_of_isSound hL)]
  exact mem_of_isSound hL hx

end LinearBounds

/-! ### Single-Step Affine Back-Substitution and Scalar Activation Composition -/

namespace AffineBound

/-- Single-step symbolic back-substitution of an affine functional `y ↦ ∑ j, w j * z_j + c`
against symbolic bounds `H : Fin k → LinearBounds m` for the intermediate variables `z_j`. -/
@[expose]
def composeLinear {k m : ℕ} (w : Fin k → ℝ) (c : ℝ) (H : Fin k → LinearBounds m) :
    LinearBounds m where
  lower :=
    { coeff := fun r ↦
        ∑ j : Fin k, (max (w j) 0 * (H j).lower.coeff r + min (w j) 0 * (H j).upper.coeff r)
      offset :=
        (∑ j : Fin k, (max (w j) 0 * (H j).lower.offset + min (w j) 0 * (H j).upper.offset)) +
          c }
  upper :=
    { coeff := fun r ↦
        ∑ j : Fin k, (max (w j) 0 * (H j).upper.coeff r + min (w j) 0 * (H j).lower.coeff r)
      offset :=
        (∑ j : Fin k, (max (w j) 0 * (H j).upper.offset + min (w j) 0 * (H j).lower.offset)) +
          c }

@[simp, grind =]
lemma composeLinear_lower_coeff {k m : ℕ} (w : Fin k → ℝ) (c : ℝ)
    (H : Fin k → LinearBounds m) (r : Fin m) :
    (composeLinear w c H).lower.coeff r =
      ∑ j : Fin k, (max (w j) 0 * (H j).lower.coeff r + min (w j) 0 * (H j).upper.coeff r) :=
  rfl

@[simp, grind =]
lemma composeLinear_lower_offset {k m : ℕ} (w : Fin k → ℝ) (c : ℝ)
    (H : Fin k → LinearBounds m) :
    (composeLinear w c H).lower.offset =
      (∑ j : Fin k, (max (w j) 0 * (H j).lower.offset + min (w j) 0 * (H j).upper.offset)) +
        c :=
  rfl

@[simp, grind =]
lemma composeLinear_upper_coeff {k m : ℕ} (w : Fin k → ℝ) (c : ℝ)
    (H : Fin k → LinearBounds m) (r : Fin m) :
    (composeLinear w c H).upper.coeff r =
      ∑ j : Fin k, (max (w j) 0 * (H j).upper.coeff r + min (w j) 0 * (H j).lower.coeff r) :=
  rfl

@[simp, grind =]
lemma composeLinear_upper_offset {k m : ℕ} (w : Fin k → ℝ) (c : ℝ)
    (H : Fin k → LinearBounds m) :
    (composeLinear w c H).upper.offset =
      (∑ j : Fin k, (max (w j) 0 * (H j).upper.offset + min (w j) 0 * (H j).lower.offset)) +
        c :=
  rfl

private lemma eval_composeLinear_lower {k m : ℕ} (w : Fin k → ℝ) (c : ℝ)
    (H : Fin k → LinearBounds m) (x : Fin m → ℝ) :
    (composeLinear w c H).lower.eval x =
      (∑ j : Fin k, (max (w j) 0 * (H j).lower.eval x + min (w j) 0 * (H j).upper.eval x)) +
        c := by
  simp only [eval_apply, composeLinear_lower_coeff, composeLinear_lower_offset]
  have hcomm :
      (∑ r : Fin m, (∑ j : Fin k,
          (max (w j) 0 * (H j).lower.coeff r + min (w j) 0 * (H j).upper.coeff r)) * x r) =
        ∑ j : Fin k, (max (w j) 0 * (∑ r : Fin m, (H j).lower.coeff r * x r) +
          min (w j) 0 * (∑ r : Fin m, (H j).upper.coeff r * x r)) := by
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp_rw [add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]
  rw [hcomm]
  have hoff :
      (∑ j : Fin k, (max (w j) 0 * ((∑ r : Fin m, (H j).lower.coeff r * x r) +
            (H j).lower.offset) +
          min (w j) 0 * ((∑ r : Fin m, (H j).upper.coeff r * x r) + (H j).upper.offset))) =
        (∑ j : Fin k, (max (w j) 0 * (∑ r : Fin m, (H j).lower.coeff r * x r) +
          min (w j) 0 * (∑ r : Fin m, (H j).upper.coeff r * x r))) +
        (∑ j : Fin k, (max (w j) 0 * (H j).lower.offset + min (w j) 0 * (H j).upper.offset)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hoff, ← add_assoc]

private lemma eval_composeLinear_upper {k m : ℕ} (w : Fin k → ℝ) (c : ℝ)
    (H : Fin k → LinearBounds m) (x : Fin m → ℝ) :
    (composeLinear w c H).upper.eval x =
      (∑ j : Fin k, (max (w j) 0 * (H j).upper.eval x + min (w j) 0 * (H j).lower.eval x)) +
        c := by
  simp only [eval_apply, composeLinear_upper_coeff, composeLinear_upper_offset]
  have hcomm :
      (∑ r : Fin m, (∑ j : Fin k,
          (max (w j) 0 * (H j).upper.coeff r + min (w j) 0 * (H j).lower.coeff r)) * x r) =
        ∑ j : Fin k, (max (w j) 0 * (∑ r : Fin m, (H j).upper.coeff r * x r) +
          min (w j) 0 * (∑ r : Fin m, (H j).lower.coeff r * x r)) := by
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp_rw [add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]
  rw [hcomm]
  have hoff :
      (∑ j : Fin k, (max (w j) 0 * ((∑ r : Fin m, (H j).upper.coeff r * x r) +
            (H j).upper.offset) +
          min (w j) 0 * ((∑ r : Fin m, (H j).lower.coeff r * x r) + (H j).lower.offset))) =
        (∑ j : Fin k, (max (w j) 0 * (∑ r : Fin m, (H j).upper.coeff r * x r) +
          min (w j) 0 * (∑ r : Fin m, (H j).lower.coeff r * x r))) +
        (∑ j : Fin k, (max (w j) 0 * (H j).upper.offset + min (w j) 0 * (H j).lower.offset)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hoff, ← add_assoc]

/-- Soundness of single-step affine back-substitution: if `H j` is sound for `x ↦ g x j` on `B`
for every `j : Fin k`, then `AffineBound.composeLinear w c H` is sound for
`x ↦ (∑ j, w j * g x j) + c` on `B`. -/
theorem isSound_composeLinear {k m : ℕ} (w : Fin k → ℝ) (c : ℝ)
    (H : Fin k → LinearBounds m) {g : (Fin m → ℝ) → Fin k → ℝ} {B : RealBox m}
    (hH : ∀ j, (H j).IsSound (fun x ↦ g x j) B) :
    (composeLinear w c H).IsSound (fun x ↦ (∑ j : Fin k, w j * g x j) + c) B := by
  refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · rw [eval_composeLinear_lower]
    refine add_le_add (Finset.sum_le_sum fun j _ ↦ ?_) le_rfl
    exact (pos_neg_part_mul_le (w j) ((H j).lower.eval x) ((H j).upper.eval x) (g x j)
      ⟨(hH j).1 x hx, (hH j).2 x hx⟩).1
  · rw [eval_composeLinear_upper]
    refine add_le_add (Finset.sum_le_sum fun j _ ↦ ?_) le_rfl
    exact (pos_neg_part_mul_le (w j) ((H j).lower.eval x) ((H j).upper.eval x) (g x j)
      ⟨(hH j).1 x hx, (hH j).2 x hx⟩).2

end AffineBound

namespace LinearBounds

/-- Substitutes symbolic bounds `H : Fin k → LinearBounds m` into a pair of affine functionals
`T : LinearBounds k`. -/
@[expose]
def composeLinear {k m : ℕ} (T : LinearBounds k) (H : Fin k → LinearBounds m) :
    LinearBounds m where
  lower := (AffineBound.composeLinear T.lower.coeff T.lower.offset H).lower
  upper := (AffineBound.composeLinear T.upper.coeff T.upper.offset H).upper

/-- Pointwise soundness of `LinearBounds.composeLinear`. -/
theorem isSound_composeLinear {k m : ℕ} {T : LinearBounds k} {H : Fin k → LinearBounds m}
    {g : (Fin m → ℝ) → Fin k → ℝ} {h : (Fin m → ℝ) → ℝ} {B : RealBox m}
    (hT : ∀ x, B.mem x → T.lower.eval (g x) ≤ h x ∧ h x ≤ T.upper.eval (g x))
    (hH : ∀ j, (H j).IsSound (fun x ↦ g x j) B) :
    (T.composeLinear H).IsSound h B := by
  have hlo := (AffineBound.isSound_composeLinear T.lower.coeff T.lower.offset H hH).1
  have hhi := (AffineBound.isSound_composeLinear T.upper.coeff T.upper.offset H hH).2
  refine ⟨fun x hx ↦ le_trans (hlo x hx) ?_, fun x hx ↦ le_trans ?_ (hhi x hx)⟩
  · simpa [AffineBound.eval_apply] using (hT x hx).1
  · simpa [AffineBound.eval_apply] using (hT x hx).2

/-- Composes multidimensional pre-activation bounds `Lpre : LinearBounds d` with 1D
post-activation bounds `L1d : LinearBounds 1`. -/
@[expose]
def compScalar {d : ℕ} (Lpre : LinearBounds d) (L1d : LinearBounds 1) : LinearBounds d :=
  L1d.composeLinear (fun _ ↦ Lpre)

/-- Soundness of `LinearBounds.compScalar` relative to any pre-activation interval `I`
enclosing `h x` on `B`. -/
theorem isSound_compScalar_of_mem {d : ℕ} {Lpre : LinearBounds d} {L1d : LinearBounds 1}
    {h : (Fin d → ℝ) → ℝ} {σ : ℝ → ℝ} {B : RealBox d} {I : RealInterval}
    (hpre : Lpre.IsSound h B)
    (hI : ∀ x, B.mem x → I.mem (h x))
    (h1d : L1d.IsSound (fun z ↦ σ (z 0)) (RealBox.singleton I)) :
    (Lpre.compScalar L1d).IsSound (fun x ↦ σ (h x)) B := by
  refine L1d.isSound_composeLinear (fun x hx ↦ ?_) (fun _ ↦ hpre)
  have hsing : (RealBox.singleton I).mem (fun _ : Fin 1 ↦ h x) :=
    (RealBox.mem_singleton_iff I _).mpr (hI x hx)
  exact ⟨h1d.1 _ hsing, h1d.2 _ hsing⟩

/-- Soundness of `LinearBounds.compScalar` using the concrete interval `[Lpre.minOnBox B,`
`Lpre.maxOnBox B]`. -/
theorem isSound_compScalar {d : ℕ} {Lpre : LinearBounds d} {L1d : LinearBounds 1}
    {h : (Fin d → ℝ) → ℝ} {σ : ℝ → ℝ} {B : RealBox d}
    (hpre : Lpre.IsSound h B)
    (h1d : L1d.IsSound (fun z ↦ σ (z 0))
      (RealBox.singleton ⟨Lpre.minOnBox B, Lpre.maxOnBox B,
        Lpre.minOnBox_le_maxOnBox_of_isSound hpre⟩)) :
    (Lpre.compScalar L1d).IsSound (fun x ↦ σ (h x)) B :=
  isSound_compScalar_of_mem hpre
    (fun _ hx ↦ ⟨(Lpre.mem_of_isSound hpre hx).1, (Lpre.mem_of_isSound hpre hx).2⟩) h1d

end LinearBounds

/-! ### ReLU Triangle Relaxation and McCormick Bilinear Envelopes -/

/-- Triangle linear relaxation of `NeuralNetwork.relu` on a closed real interval `I`:
- Inactive (`I.hi ≤ 0`): exact zero `0 ≤ relu z ≤ 0`.
- Active (`0 ≤ I.lo`): exact identity `z ≤ relu z ≤ z`.
- Crossing (`I.lo < 0 < I.hi`): lower slope `0` (if `-I.lo ≥ I.hi`) or `1` (otherwise),
  and tight upper chord `I.hi / (I.hi - I.lo) * z - (I.lo * I.hi) / (I.hi - I.lo)`. -/
@[expose]
def reluRelax (I : RealInterval) : LinearBounds 1 :=
  if I.hi ≤ 0 then
    ⟨⟨0, 0⟩, ⟨0, 0⟩⟩
  else if 0 ≤ I.lo then
    ⟨⟨fun _ ↦ 1, 0⟩, ⟨fun _ ↦ 1, 0⟩⟩
  else
    { lower := if -I.lo ≥ I.hi then ⟨0, 0⟩ else ⟨fun _ ↦ 1, 0⟩
      upper := ⟨fun _ ↦ I.hi / (I.hi - I.lo), -(I.lo * I.hi) / (I.hi - I.lo)⟩ }

/-- Soundness of `reluRelax I` for `NeuralNetwork.relu` across all three interval regimes on
`RealBox.singleton I`. -/
theorem isSound_reluRelax (I : RealInterval) :
    (reluRelax I).IsSound (fun z ↦ NeuralNetwork.relu (z 0)) (RealBox.singleton I) := by
  rw [LinearBounds.isSound_iff]
  intro z hz
  rw [RealBox.mem_singleton_iff, RealInterval.mem_def] at hz
  rw [reluRelax]
  split_ifs with hhi hlo hcmp
  · have hnonpos : z 0 ≤ 0 := le_trans hz.2 hhi
    simp [AffineBound.eval_apply, NeuralNetwork.relu_eq_zero_of_nonpos hnonpos]
  · have hnonneg : 0 ≤ z 0 := le_trans hlo hz.1
    simp [AffineBound.eval_apply, NeuralNetwork.relu_eq_self_of_nonneg hnonneg]
  · have hhi_pos : 0 < I.hi := lt_of_not_ge hhi
    have hlo_neg : I.lo < 0 := lt_of_not_ge hlo
    have hden : 0 < I.hi - I.lo := sub_pos.mpr (lt_trans hlo_neg hhi_pos)
    constructor
    · simp [AffineBound.eval_apply, NeuralNetwork.relu_nonneg]
    · simp only [AffineBound.eval_apply, Fin.sum_univ_one]
      rcases le_total (z 0) 0 with hz0 | hz0
      · rw [NeuralNetwork.relu_eq_zero_of_nonpos hz0]
        have hnum : 0 ≤ I.hi * (z 0 - I.lo) :=
          mul_nonneg hhi_pos.le (sub_nonneg.mpr hz.1)
        have heq : (I.hi / (I.hi - I.lo)) * z 0 + -(I.lo * I.hi) / (I.hi - I.lo) =
            (I.hi * (z 0 - I.lo)) / (I.hi - I.lo) := by ring
        rw [heq]
        exact div_nonneg hnum hden.le
      · rw [NeuralNetwork.relu_eq_self_of_nonneg hz0]
        have heq : (I.hi / (I.hi - I.lo)) * z 0 + -(I.lo * I.hi) / (I.hi - I.lo) =
            (I.hi * (z 0 - I.lo)) / (I.hi - I.lo) := by ring
        rw [heq, le_div_iff₀ hden]
        nlinarith
  · have hhi_pos : 0 < I.hi := lt_of_not_ge hhi
    have hlo_neg : I.lo < 0 := lt_of_not_ge hlo
    have hden : 0 < I.hi - I.lo := sub_pos.mpr (lt_trans hlo_neg hhi_pos)
    constructor
    · simp [AffineBound.eval_apply, NeuralNetwork.relu_def]
    · simp only [AffineBound.eval_apply, Fin.sum_univ_one]
      rcases le_total (z 0) 0 with hz0 | hz0
      · rw [NeuralNetwork.relu_eq_zero_of_nonpos hz0]
        have hnum : 0 ≤ I.hi * (z 0 - I.lo) :=
          mul_nonneg hhi_pos.le (sub_nonneg.mpr hz.1)
        have heq : (I.hi / (I.hi - I.lo)) * z 0 + -(I.lo * I.hi) / (I.hi - I.lo) =
            (I.hi * (z 0 - I.lo)) / (I.hi - I.lo) := by ring
        rw [heq]
        exact div_nonneg hnum hden.le
      · rw [NeuralNetwork.relu_eq_self_of_nonneg hz0]
        have heq : (I.hi / (I.hi - I.lo)) * z 0 + -(I.lo * I.hi) / (I.hi - I.lo) =
            (I.hi * (z 0 - I.lo)) / (I.hi - I.lo) := by ring
        rw [heq, le_div_iff₀ hden]
        nlinarith

/-- First McCormick lower envelope `Iy.lo * x + Ix.lo * y - Ix.lo * Iy.lo` on `Ix × Iy`. -/
@[expose]
def mccormickLower₁ (Ix Iy : RealInterval) : AffineBound 2 where
  coeff := fun i ↦ if i = 0 then Iy.lo else Ix.lo
  offset := -(Ix.lo * Iy.lo)

/-- Second McCormick lower envelope `Iy.hi * x + Ix.hi * y - Ix.hi * Iy.hi` on `Ix × Iy`. -/
@[expose]
def mccormickLower₂ (Ix Iy : RealInterval) : AffineBound 2 where
  coeff := fun i ↦ if i = 0 then Iy.hi else Ix.hi
  offset := -(Ix.hi * Iy.hi)

/-- First McCormick upper envelope `Iy.hi * x + Ix.lo * y - Ix.lo * Iy.hi` on `Ix × Iy`. -/
@[expose]
def mccormickUpper₁ (Ix Iy : RealInterval) : AffineBound 2 where
  coeff := fun i ↦ if i = 0 then Iy.hi else Ix.lo
  offset := -(Ix.lo * Iy.hi)

/-- Second McCormick upper envelope `Iy.lo * x + Ix.hi * y - Ix.hi * Iy.lo` on `Ix × Iy`. -/
@[expose]
def mccormickUpper₂ (Ix Iy : RealInterval) : AffineBound 2 where
  coeff := fun i ↦ if i = 0 then Iy.lo else Ix.hi
  offset := -(Ix.hi * Iy.lo)

@[grind =]
lemma mccormickLower₁_eval (Ix Iy : RealInterval) (p : Fin 2 → ℝ) :
    (mccormickLower₁ Ix Iy).eval p = Iy.lo * p 0 + Ix.lo * p 1 - Ix.lo * Iy.lo := by
  simp [mccormickLower₁, AffineBound.eval_apply, Fin.sum_univ_two, sub_eq_add_neg]

@[grind =]
lemma mccormickLower₂_eval (Ix Iy : RealInterval) (p : Fin 2 → ℝ) :
    (mccormickLower₂ Ix Iy).eval p = Iy.hi * p 0 + Ix.hi * p 1 - Ix.hi * Iy.hi := by
  simp [mccormickLower₂, AffineBound.eval_apply, Fin.sum_univ_two, sub_eq_add_neg]

@[grind =]
lemma mccormickUpper₁_eval (Ix Iy : RealInterval) (p : Fin 2 → ℝ) :
    (mccormickUpper₁ Ix Iy).eval p = Iy.hi * p 0 + Ix.lo * p 1 - Ix.lo * Iy.hi := by
  simp [mccormickUpper₁, AffineBound.eval_apply, Fin.sum_univ_two, sub_eq_add_neg]

@[grind =]
lemma mccormickUpper₂_eval (Ix Iy : RealInterval) (p : Fin 2 → ℝ) :
    (mccormickUpper₂ Ix Iy).eval p = Iy.lo * p 0 + Ix.hi * p 1 - Ix.hi * Iy.lo := by
  simp [mccormickUpper₂, AffineBound.eval_apply, Fin.sum_univ_two, sub_eq_add_neg]

/-- Soundness of `mccormickLower₁`: `Iy.lo * p 0 + Ix.lo * p 1 - Ix.lo * Iy.lo ≤ p 0 * p 1`. -/
theorem mccormickLower₁_le_mul (Ix Iy : RealInterval) {p : Fin 2 → ℝ}
    (hx : Ix.mem (p 0)) (hy : Iy.mem (p 1)) :
    (mccormickLower₁ Ix Iy).eval p ≤ p 0 * p 1 := by
  rw [mccormickLower₁_eval]
  nlinarith [hx.1, hy.1]

/-- Soundness of `mccormickLower₂`: `Iy.hi * p 0 + Ix.hi * p 1 - Ix.hi * Iy.hi ≤ p 0 * p 1`. -/
theorem mccormickLower₂_le_mul (Ix Iy : RealInterval) {p : Fin 2 → ℝ}
    (hx : Ix.mem (p 0)) (hy : Iy.mem (p 1)) :
    (mccormickLower₂ Ix Iy).eval p ≤ p 0 * p 1 := by
  rw [mccormickLower₂_eval]
  nlinarith [hx.2, hy.2]

/-- Soundness of `mccormickUpper₁`: `p 0 * p 1 ≤ Iy.hi * p 0 + Ix.lo * p 1 - Ix.lo * Iy.hi`. -/
theorem mul_le_mccormickUpper₁ (Ix Iy : RealInterval) {p : Fin 2 → ℝ}
    (hx : Ix.mem (p 0)) (hy : Iy.mem (p 1)) :
    p 0 * p 1 ≤ (mccormickUpper₁ Ix Iy).eval p := by
  rw [mccormickUpper₁_eval]
  nlinarith [hx.1, hy.2]

/-- Soundness of `mccormickUpper₂`: `p 0 * p 1 ≤ Iy.lo * p 0 + Ix.hi * p 1 - Ix.hi * Iy.lo`. -/
theorem mul_le_mccormickUpper₂ (Ix Iy : RealInterval) {p : Fin 2 → ℝ}
    (hx : Ix.mem (p 0)) (hy : Iy.mem (p 1)) :
    p 0 * p 1 ≤ (mccormickUpper₂ Ix Iy).eval p := by
  rw [mccormickUpper₂_eval]
  nlinarith [hx.2, hy.1]

namespace LinearBounds

/-- Composed symbolic McCormick bilinear relaxation for the product `x ↦ f x * g x` on `B`
from symbolic bounds `Lx` (for `f`) and `Ly` (for `g`). -/
@[expose]
def mul {d : ℕ} (Lx Ly : LinearBounds d) (B : RealBox d) : LinearBounds d :=
  let Ix := Lx.boundInterval B
  let Iy := Ly.boundInterval B
  let H : Fin 2 → LinearBounds d := fun i ↦ if i = 0 then Lx else Ly
  ⟨(AffineBound.composeLinear (mccormickLower₁ Ix Iy).coeff
      (mccormickLower₁ Ix Iy).offset H).lower,
   (AffineBound.composeLinear (mccormickUpper₁ Ix Iy).coeff
      (mccormickUpper₁ Ix Iy).offset H).upper⟩

/-- Soundness of composed symbolic McCormick multiplication `Lx.mul Ly B`. -/
theorem isSound_mul {d : ℕ} {Lx Ly : LinearBounds d} {f g : (Fin d → ℝ) → ℝ}
    {B : RealBox d} (hLx : Lx.IsSound f B) (hLy : Ly.IsSound g B) :
    (Lx.mul Ly B).IsSound (fun x ↦ f x * g x) B := by
  let Ix := Lx.boundInterval B
  let Iy := Ly.boundInterval B
  let H : Fin 2 → LinearBounds d := fun i ↦ if i = 0 then Lx else Ly
  have hH : ∀ i : Fin 2, (H i).IsSound (fun x ↦ if i = 0 then f x else g x) B := fun i ↦ by
    fin_cases i
    · exact hLx
    · exact hLy
  have hlo := (AffineBound.isSound_composeLinear (mccormickLower₁ Ix Iy).coeff
    (mccormickLower₁ Ix Iy).offset H hH).1
  have hhi := (AffineBound.isSound_composeLinear (mccormickUpper₁ Ix Iy).coeff
    (mccormickUpper₁ Ix Iy).offset H hH).2
  refine ⟨fun x hx ↦ le_trans (hlo x hx) ?_, fun x hx ↦ le_trans ?_ (hhi x hx)⟩
  · have hm := mccormickLower₁_le_mul Ix Iy (p := fun i ↦ if i = 0 then f x else g x)
      (mem_boundInterval_of_isSound hLx hx) (mem_boundInterval_of_isSound hLy hx)
    simpa [AffineBound.eval_apply] using hm
  · have hm := mul_le_mccormickUpper₁ Ix Iy (p := fun i ↦ if i = 0 then f x else g x)
      (mem_boundInterval_of_isSound hLx hx) (mem_boundInterval_of_isSound hLy hx)
    simpa [AffineBound.eval_apply] using hm

end LinearBounds

namespace LinearBounds

/-- Transports symbolic bounds `T : LinearBounds n₁` along a dimension equality `h : n₁ = n₂`. -/
@[expose]
def retarget {n₁ n₂ : ℕ} (h : n₁ = n₂) (T : LinearBounds n₁) : LinearBounds n₂ where
  lower := ⟨fun i ↦ T.lower.coeff (i.cast h.symm), T.lower.offset⟩
  upper := ⟨fun i ↦ T.upper.coeff (i.cast h.symm), T.upper.offset⟩

@[grind =]
lemma eval_retarget_lower {n₁ n₂ : ℕ} (h : n₁ = n₂) (T : LinearBounds n₁) (x : Fin n₂ → ℝ) :
    (T.retarget h).lower.eval x = T.lower.eval (fun j ↦ x (j.cast h)) := by
  subst h
  rfl

@[grind =]
lemma eval_retarget_upper {n₁ n₂ : ℕ} (h : n₁ = n₂) (T : LinearBounds n₁) (x : Fin n₂ → ℝ) :
    (T.retarget h).upper.eval x = T.upper.eval (fun j ↦ x (j.cast h)) := by
  subst h
  rfl

@[simp]
lemma retarget_self {n : ℕ} (h : n = n) (T : LinearBounds n) : T.retarget h = T := by
  ext i <;> rfl

end LinearBounds

end

end PaperLib.NumericalAnalysis

/-! ### Layerwise Network Back-Substitution and `ℓ^∞` Robustness Certification -/

namespace PaperLib.NeuralNetwork

open PaperLib.NumericalAnalysis

noncomputable section

namespace AffineLayer

/-- Single-layer symbolic back-substitution of an affine layer `A : AffineLayer k n` through
input bounds `H : Fin k → LinearBounds m`. -/
@[expose]
def backSubstitute {k n m : ℕ} (A : AffineLayer k n) (H : Fin k → LinearBounds m) :
    Fin n → LinearBounds m :=
  fun i ↦ AffineBound.composeLinear (A.weight i) (A.bias i) H

@[simp, grind =]
lemma backSubstitute_apply {k n m : ℕ} (A : AffineLayer k n) (H : Fin k → LinearBounds m)
    (i : Fin n) :
    AffineLayer.backSubstitute A H i = AffineBound.composeLinear (A.weight i) (A.bias i) H :=
  rfl

/-- Soundness of `AffineLayer.backSubstitute`: if `H j` is sound for `x ↦ g x j` on `B` for
all `j : Fin k`, then `AffineLayer.backSubstitute A H i` is sound for `x ↦ A.eval (g x) i` on
`B`. -/
theorem isSound_backSubstitute {k n m : ℕ} (A : AffineLayer k n)
    (H : Fin k → LinearBounds m) {g : (Fin m → ℝ) → Fin k → ℝ} {B : RealBox m}
    (hH : ∀ j, (H j).IsSound (fun x ↦ g x j) B) (i : Fin n) :
    (AffineLayer.backSubstitute A H i).IsSound (fun x ↦ A.eval (g x) i) B := by
  have hs := AffineBound.isSound_composeLinear (A.weight i) (A.bias i) H hH
  simpa [backSubstitute_apply, _root_.NeuralNetwork.AffineLayer.eval_apply, Matrix.mulVec,
    dotProduct] using hs

end AffineLayer

namespace ANNChain

open _root_.NeuralNetwork.ANNChain

/-- Evaluates the prefix of `c : ANNChain m n` up to layer `k : ℕ` on input `x : Fin m → ℝ`:
returns `x` at `k = 0`, post-activations at hidden layers `k < c.length`, pre-activation logits
at `k = c.length`, and `0` for `c.length < k`. -/
@[expose]
def realizePrefix {m n : ℕ} (c : ANNChain m n) (σ : ℝ → ℝ) :
    (k : ℕ) → (Fin m → ℝ) → (Fin (c.dimAt k) → ℝ)
  | 0, x => x
  | k + 1, x =>
    if k + 1 < c.length then
      multidimAct σ ((c.layerAt k).eval (realizePrefix c σ k x))
    else if k + 1 = c.length then
      (c.layerAt k).eval (realizePrefix c σ k x)
    else
      0

private lemma realizePrefix_cons_succ {m r n : ℕ} (head : AffineLayer m r) (tail : ANNChain r n)
    (σ : ℝ → ℝ) (k : ℕ) (x : Fin m → ℝ) :
    realizePrefix (cons head tail) σ (k + 1) x =
      realizePrefix tail σ k (multidimAct σ (head.eval x)) := by
  induction k with
  | zero =>
    have hlt : 1 < (cons head tail).length := by
      have hpos := tail.one_le_length
      rw [length_cons]
      omega
    change (if 1 < (cons head tail).length then
        multidimAct σ (((cons head tail).layerAt 0).eval (realizePrefix (cons head tail) σ 0 x))
      else if 1 = (cons head tail).length then
        ((cons head tail).layerAt 0).eval (realizePrefix (cons head tail) σ 0 x)
      else 0) = multidimAct σ (head.eval x)
    rw [ite_eq_left hlt]
    rfl
  | succ j ih =>
    change (if j + 2 < tail.length + 1 then
        multidimAct σ ((tail.layerAt j).eval (realizePrefix (cons head tail) σ (j + 1) x))
      else if j + 2 = tail.length + 1 then
        (tail.layerAt j).eval (realizePrefix (cons head tail) σ (j + 1) x)
      else 0) =
      (if j + 1 < tail.length then
        multidimAct σ ((tail.layerAt j).eval (realizePrefix tail σ j (multidimAct σ (head.eval x))))
      else if j + 1 = tail.length then
        (tail.layerAt j).eval (realizePrefix tail σ j (multidimAct σ (head.eval x)))
      else 0)
    rw [ih]
    have hlt_iff : j + 2 < tail.length + 1 ↔ j + 1 < tail.length := by omega
    have heq_iff : j + 2 = tail.length + 1 ↔ j + 1 = tail.length := by omega
    simp only [hlt_iff, heq_iff]

private lemma realizePrefix_length_aux {m n : ℕ} (c : ANNChain m n) (σ : ℝ → ℝ)
    (x : Fin m → ℝ) :
    ∀ (k : ℕ) (hk : k = c.length) (i : Fin n),
      realizePrefix c σ k x (i.cast (hk ▸ c.dimAt_length.symm)) = c.realize σ x i
  | k, hk, i => by
    subst hk
    induction c with
    | single L =>
      have h1 : ¬ (1 < (single L).length) := by simp
      have h2 : 1 = (single L).length := rfl
      change (if 1 < (single L).length then _ else if 1 = (single L).length then
        ((single L).layerAt 0).eval (realizePrefix (single L) σ 0 x) else 0)
        (i.cast (dimAt_length (single L)).symm) = (single L).realize σ x i
      rw [ite_eq_right h1, ite_eq_left h2]
      rfl
    | cons head tail ih =>
      change realizePrefix (cons head tail) σ (tail.length + 1) x
        (i.cast (dimAt_length (cons head tail)).symm) =
        tail.realize σ (multidimAct σ (head.eval x)) i
      rw [realizePrefix_cons_succ]
      exact ih (multidimAct σ (head.eval x)) i

/-- At `k = c.length`, `ANNChain.realizePrefix c σ c.length x` recovers `c.realize σ x`. -/
theorem realizePrefix_length {m n : ℕ} (c : ANNChain m n) (σ : ℝ → ℝ) (x : Fin m → ℝ)
    (i : Fin n) :
    realizePrefix c σ c.length x (i.cast c.dimAt_length.symm) = c.realize σ x i :=
  realizePrefix_length_aux c σ x c.length rfl i

/-- Recursively substitutes per-layer symbolic linear bounds `layerBounds` backward from layer `k`
to layer `0` (`Fin m`), starting from target bounds `T : LinearBounds (c.dimAt k)`. -/
@[expose]
def backSubstitutePrefix {m n : ℕ} (c : ANNChain m n)
    (layerBounds : (k : ℕ) → Fin (c.dimAt (k + 1)) → LinearBounds (c.dimAt k)) :
    (k : ℕ) → LinearBounds (c.dimAt k) → LinearBounds m
  | 0, T => T
  | k + 1, T => backSubstitutePrefix c layerBounds k (T.composeLinear (layerBounds k))

private lemma backSubstitutePrefix_congr {m n : ℕ} (c : ANNChain m n) (k : ℕ)
    (H₁ H₂ : (j : ℕ) → Fin (c.dimAt (j + 1)) → LinearBounds (c.dimAt j))
    (h : ∀ j < k, H₁ j = H₂ j) (T : LinearBounds (c.dimAt k)) :
    backSubstitutePrefix c H₁ k T = backSubstitutePrefix c H₂ k T := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [backSubstitutePrefix, backSubstitutePrefix, h k (Nat.lt_succ_self k)]
    exact ih (fun j hj ↦ h j (Nat.lt_succ_of_lt hj)) _

/-- Soundness of recursive backward prefix substitution: if every layer `j < k` in `layerBounds`
is sound on `B` and `T` is sound for `h` at layer `k`, then
`ANNChain.backSubstitutePrefix c layerBounds k T` is sound for `h` on `B`. -/
theorem isSound_backSubstitutePrefix {m n : ℕ} (c : ANNChain m n)
    (layerBounds : (k : ℕ) → Fin (c.dimAt (k + 1)) → LinearBounds (c.dimAt k))
    {σ : ℝ → ℝ} {B : RealBox m} (k : ℕ)
    (hLayers : ∀ j < k, ∀ r : Fin (c.dimAt (j + 1)), ∀ x, B.mem x →
      (layerBounds j r).lower.eval (realizePrefix c σ j x) ≤ realizePrefix c σ (j + 1) x r ∧
        realizePrefix c σ (j + 1) x r ≤ (layerBounds j r).upper.eval (realizePrefix c σ j x))
    (T : LinearBounds (c.dimAt k)) (h : (Fin m → ℝ) → ℝ)
    (hT : ∀ x, B.mem x →
      T.lower.eval (realizePrefix c σ k x) ≤ h x ∧ h x ≤ T.upper.eval (realizePrefix c σ k x)) :
    (backSubstitutePrefix c layerBounds k T).IsSound h B := by
  induction k with
  | zero => exact (LinearBounds.isSound_iff _ _ _).mpr hT
  | succ k ih =>
    rw [backSubstitutePrefix]
    refine ih (fun j hj ↦ hLayers j (Nat.lt_succ_of_lt hj)) (T.composeLinear (layerBounds k))
      fun x hx ↦ ?_
    let Bpt : RealBox (c.dimAt k) :=
      ⟨fun r ↦ RealInterval.singleton (realizePrefix c σ k x r)⟩
    have hpt : Bpt.mem (realizePrefix c σ k x) := fun r ↦
      (RealInterval.mem_singleton _ _).mpr rfl
    have hTpt : ∀ y, Bpt.mem y →
        T.lower.eval (realizePrefix c σ (k + 1) x) ≤ h x ∧
          h x ≤ T.upper.eval (realizePrefix c σ (k + 1) x) :=
      fun _ _ ↦ hT x hx
    have hHpt : ∀ r, (layerBounds k r).IsSound (fun _ ↦ realizePrefix c σ (k + 1) x r) Bpt :=
      fun r ↦ (LinearBounds.isSound_iff _ _ _).mpr fun y hy ↦ by
        have hy_eq : y = realizePrefix c σ k x := funext fun q ↦
          (RealInterval.mem_singleton _ _).mp (hy q)
        rw [hy_eq]
        exact hLayers k (Nat.lt_succ_self k) r x hx
    have hs := LinearBounds.isSound_composeLinear hTpt hHpt
    exact ⟨hs.1 _ hpt, hs.2 _ hpt⟩

/-- Exact single-layer affine bounds for neuron `i` at layer `k` of `c : ANNChain m n`. -/
@[expose]
def layerRowBounds {m n : ℕ} (c : ANNChain m n) (k : ℕ)
    (i : Fin (c.dimAt (k + 1))) : LinearBounds (c.dimAt k) :=
  let aff : AffineBound (c.dimAt k) := ⟨(c.layerAt k).weight i, (c.layerAt k).bias i⟩
  ⟨aff, aff⟩

/-- Single CROWN back-substitution step computing layer-`k` symbolic relaxations from prior
layer bounds `prev`. -/
@[expose]
def crownStep {m n : ℕ} (c : ANNChain m n) (relax : RealInterval → LinearBounds 1)
    (B : RealBox m) (k : ℕ)
    (prev : (j : ℕ) → Fin (c.dimAt (j + 1)) → LinearBounds (c.dimAt j)) :
    Fin (c.dimAt (k + 1)) → LinearBounds (c.dimAt k) :=
  fun i ↦
    let row := layerRowBounds c k i
    if k + 1 < c.length then
      let pre := backSubstitutePrefix c prev k row
      row.compScalar (relax (pre.boundInterval B))
    else
      row

/-- Bounded-horizon recursion constructing per-layer symbolic bounds up to layer `s`. -/
@[expose]
def layerBoundsGo {m n : ℕ} (c : ANNChain m n)
    (relax : RealInterval → LinearBounds 1) (B : RealBox m) :
    ℕ → (j : ℕ) → Fin (c.dimAt (j + 1)) → LinearBounds (c.dimAt j)
  | 0, j => crownStep c relax B j (fun _ _ ↦ ⟨⟨0, 0⟩, ⟨0, 0⟩⟩)
  | s + 1, j =>
    if j ≤ s then layerBoundsGo c relax B s j
    else crownStep c relax B j (layerBoundsGo c relax B s)

/-- Per-layer symbolic linear relaxations for `c : ANNChain m n` over input box `B`, computing
hidden-layer pre-activation intervals by backward linear back-substitution to `B`. -/
@[expose]
def layerBounds {m n : ℕ} (c : ANNChain m n) (relax : RealInterval → LinearBounds 1)
    (B : RealBox m) (k : ℕ) : Fin (c.dimAt (k + 1)) → LinearBounds (c.dimAt k) :=
  layerBoundsGo c relax B k k

private lemma layerBoundsGo_zero {m n : ℕ} (c : ANNChain m n)
    (relax : RealInterval → LinearBounds 1) (B : RealBox m) (j : ℕ) :
    layerBoundsGo c relax B 0 j = crownStep c relax B j (fun _ _ ↦ ⟨⟨0, 0⟩, ⟨0, 0⟩⟩) :=
  rfl

private lemma layerBoundsGo_succ {m n : ℕ} (c : ANNChain m n)
    (relax : RealInterval → LinearBounds 1) (B : RealBox m) (s j : ℕ) :
    layerBoundsGo c relax B (s + 1) j =
      if j ≤ s then layerBoundsGo c relax B s j
      else crownStep c relax B j (layerBoundsGo c relax B s) :=
  rfl

private lemma layerBoundsGo_eq {m n : ℕ} (c : ANNChain m n)
    (relax : RealInterval → LinearBounds 1) (B : RealBox m) (s j : ℕ) (hjs : j ≤ s) :
    layerBoundsGo c relax B s j = layerBounds c relax B j := by
  induction s generalizing j with
  | zero =>
    obtain rfl : j = 0 := Nat.le_zero.mp hjs
    rfl
  | succ s ih =>
    rw [layerBoundsGo_succ]
    split_ifs with h
    · exact ih j h
    · obtain rfl : j = s + 1 := by omega
      change crownStep c relax B (s + 1) (layerBoundsGo c relax B s) =
        if s + 1 ≤ s then layerBoundsGo c relax B s (s + 1)
        else crownStep c relax B (s + 1) (layerBoundsGo c relax B s)
      rw [ite_eq_right (by omega)]

private lemma layerBounds_eq_crownStep {m n : ℕ} (c : ANNChain m n)
    (relax : RealInterval → LinearBounds 1) (B : RealBox m) (k : ℕ) :
    layerBounds c relax B k = crownStep c relax B k (layerBounds c relax B) := by
  cases k with
  | zero =>
    change layerBoundsGo c relax B 0 0 = crownStep c relax B 0 (layerBounds c relax B)
    rw [layerBoundsGo_zero]
    funext i
    simp only [crownStep, backSubstitutePrefix]
  | succ k =>
    change layerBoundsGo c relax B (k + 1) (k + 1) =
      crownStep c relax B (k + 1) (layerBounds c relax B)
    rw [layerBoundsGo_succ, ite_eq_right (by omega)]
    funext i
    simp only [crownStep]
    split_ifs
    · congr 3
      exact backSubstitutePrefix_congr c (k + 1) _ _
        (fun j hj ↦ layerBoundsGo_eq c relax B k j (Nat.lt_succ_iff.mp hj)) _
    · rfl

/-- Soundness of the per-layer symbolic bounds `ANNChain.layerBounds c relax B` across all
layers `k`. -/
theorem isSound_layerBounds {m n : ℕ} (c : ANNChain m n)
    (relax : RealInterval → LinearBounds 1) {σ : ℝ → ℝ}
    (hrelax : ∀ I, (relax I).IsSound (fun z ↦ σ (z 0)) (RealBox.singleton I))
    (B : RealBox m) (k : ℕ) :
    ∀ r : Fin (c.dimAt (k + 1)), ∀ x, B.mem x →
      (layerBounds c relax B k r).lower.eval (realizePrefix c σ k x) ≤
          realizePrefix c σ (k + 1) x r ∧
        realizePrefix c σ (k + 1) x r ≤
          (layerBounds c relax B k r).upper.eval (realizePrefix c σ k x) := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro r x hx
    rw [layerBounds_eq_crownStep, crownStep]
    dsimp only
    split_ifs with hlt
    · have hpre : (backSubstitutePrefix c (layerBounds c relax B) k (layerRowBounds c k r)).IsSound
          (fun y ↦ (c.layerAt k).eval (realizePrefix c σ k y) r) B :=
        isSound_backSubstitutePrefix c (layerBounds c relax B) k ih (layerRowBounds c k r)
          (fun y ↦ (c.layerAt k).eval (realizePrefix c σ k y) r)
          (fun _ _ ↦ ⟨le_rfl, le_rfl⟩)
      set I := (backSubstitutePrefix c (layerBounds c relax B) k
        (layerRowBounds c k r)).boundInterval B
      have hI : I.mem ((c.layerAt k).eval (realizePrefix c σ k x) r) :=
        LinearBounds.mem_boundInterval_of_isSound hpre hx
      let By : RealBox (c.dimAt k) :=
        ⟨fun q ↦ RealInterval.singleton (realizePrefix c σ k x q)⟩
      have hy_mem : By.mem (realizePrefix c σ k x) := fun q ↦
        (RealInterval.mem_singleton _ _).mpr rfl
      have hrow_sound : (layerRowBounds c k r).IsSound
          (fun _ ↦ (c.layerAt k).eval (realizePrefix c σ k x) r) By :=
        (LinearBounds.isSound_iff _ _ _).mpr fun z hz ↦ by
          have hz_eq : z = realizePrefix c σ k x := funext fun q ↦
            (RealInterval.mem_singleton _ _).mp (hz q)
          rw [hz_eq]
          exact ⟨le_rfl, le_rfl⟩
      have hcomp := LinearBounds.isSound_compScalar_of_mem hrow_sound (fun _ _ ↦ hI) (hrelax I)
      rw [realizePrefix, ite_eq_left hlt]
      exact ⟨hcomp.1 _ hy_mem, hcomp.2 _ hy_mem⟩
    · by_cases heq : k + 1 = c.length
      · rw [realizePrefix, ite_eq_right hlt, ite_eq_left heq]
        exact ⟨le_rfl, le_rfl⟩
      · have hgt : c.length < k + 1 := by omega
        exact Fin.elim0 (r.cast (c.dimAt_eq_zero_of_gt hgt))

/-- Full recursive back-substitution of a target output bound `T : LinearBounds n` backward
through `c : ANNChain m n` over input box `B : RealBox m`. -/
@[expose]
def backSubstituteChain {m n : ℕ} (c : ANNChain m n)
    (relax : RealInterval → LinearBounds 1) (B : RealBox m) (T : LinearBounds n) :
    LinearBounds m :=
  backSubstitutePrefix c (layerBounds c relax B) c.length (T.retarget c.dimAt_length.symm)

/-- Soundness of full recursive back-substitution on `ANNChain`: if `T` is sound for
`h : (Fin m → ℝ) → ℝ` applied to `c.realize σ x`, then `ANNChain.backSubstituteChain c relax B T`
is sound for `h` on `B`. -/
theorem isSound_backSubstituteChain {m n : ℕ} (c : ANNChain m n)
    (relax : RealInterval → LinearBounds 1) {σ : ℝ → ℝ}
    (hrelax : ∀ I, (relax I).IsSound (fun z ↦ σ (z 0)) (RealBox.singleton I))
    (B : RealBox m) (T : LinearBounds n) (h : (Fin m → ℝ) → ℝ)
    (hT : ∀ x, B.mem x → T.lower.eval (c.realize σ x) ≤ h x ∧ h x ≤ T.upper.eval (c.realize σ x)) :
    (backSubstituteChain c relax B T).IsSound h B := by
  rw [backSubstituteChain]
  refine isSound_backSubstitutePrefix c (layerBounds c relax B) c.length
    (fun j _ ↦ isSound_layerBounds c relax hrelax B j) (T.retarget c.dimAt_length.symm) h
    fun x hx ↦ ?_
  rw [LinearBounds.eval_retarget_lower, LinearBounds.eval_retarget_upper]
  have hreal : (fun j : Fin n ↦ realizePrefix c σ c.length x (j.cast c.dimAt_length.symm)) =
      c.realize σ x :=
    funext (realizePrefix_length c σ x)
  rw [hreal]
  exact hT x hx

end ANNChain

namespace ANN

/-- Recursive layerwise back-substitution on `Φ : ANN` over input box `B : RealBox Φ.inDim`,
returning symbolic linear bounds `Fin Φ.outDim → LinearBounds Φ.inDim` for all output logits. -/
@[expose]
def backSubstitute (Φ : ANN) (relax : RealInterval → LinearBounds 1)
    (B : RealBox Φ.inDim) : Fin Φ.outDim → LinearBounds Φ.inDim :=
  fun i ↦ ANNChain.backSubstituteChain Φ.chain relax B (LinearBounds.identity Φ.outDim i)

/-- Soundness of layerwise network back-substitution: if `relax I` is sound for `σ` on every
real interval `I`, then `ANN.backSubstitute Φ relax B i` is sound for `x ↦ Φ.realize σ x i` on `B`
for every output neuron `i : Fin Φ.outDim`. -/
theorem isSound_backSubstitute (Φ : ANN) (relax : RealInterval → LinearBounds 1) {σ : ℝ → ℝ}
    (hrelax : ∀ I, (relax I).IsSound (fun z ↦ σ (z 0)) (RealBox.singleton I))
    (B : RealBox Φ.inDim) (i : Fin Φ.outDim) :
    (ANN.backSubstitute Φ relax B i).IsSound (fun x ↦ Φ.realize σ x i) B :=
  ANNChain.isSound_backSubstituteChain Φ.chain relax hrelax B (LinearBounds.identity Φ.outDim i)
    (fun x ↦ Φ.realize σ x i) (fun x _ ↦
      ⟨(LinearBounds.eval_identity_lower Φ.outDim i (Φ.chain.realize σ x)).le,
       (LinearBounds.eval_identity_upper Φ.outDim i (Φ.chain.realize σ x)).symm.le⟩)

/-- Certified `ℓ^∞` classifier robustness: if the back-substituted concrete upper bound of every
competing logit `j ≠ cStar` over `B = RealBox.ofCenterRadius x₀ ε hε` lies strictly below the
back-substituted concrete lower bound of `cStar`, then `Φ.realize σ x j < Φ.realize σ x cStar`
for all `x` in the closed `ℓ^∞` ball `|x i - x₀ i| ≤ ε` and all `j ≠ cStar`. -/
theorem certifiedRobust_of_backSubstitute (Φ : ANN) (σ : ℝ → ℝ)
    (relax : RealInterval → LinearBounds 1)
    (hrelax : ∀ I, (relax I).IsSound (fun z ↦ σ (z 0)) (RealBox.singleton I))
    (x₀ : Fin Φ.inDim → ℝ) (ε : ℝ) (hε : 0 ≤ ε) (cStar : Fin Φ.outDim)
    (hmargin : ∀ j : Fin Φ.outDim, j ≠ cStar →
      (ANN.backSubstitute Φ relax (RealBox.ofCenterRadius x₀ ε hε) j).maxOnBox
        (RealBox.ofCenterRadius x₀ ε hε) <
      (ANN.backSubstitute Φ relax (RealBox.ofCenterRadius x₀ ε hε) cStar).minOnBox
        (RealBox.ofCenterRadius x₀ ε hε)) :
    ∀ x : Fin Φ.inDim → ℝ, (∀ i, |x i - x₀ i| ≤ ε) →
      ∀ j : Fin Φ.outDim, j ≠ cStar → Φ.realize σ x j < Φ.realize σ x cStar := by
  intro x hx_dist j hj
  let B := RealBox.ofCenterRadius x₀ ε hε
  have hxB : B.mem x := (RealBox.mem_ofCenterRadius_iff x₀ ε hε x).mpr hx_dist
  have hj_le : Φ.realize σ x j ≤ (ANN.backSubstitute Φ relax B j).maxOnBox B :=
    (LinearBounds.mem_of_isSound (ANN.isSound_backSubstitute Φ relax hrelax B j) hxB).2
  have hc_ge : (ANN.backSubstitute Φ relax B cStar).minOnBox B ≤ Φ.realize σ x cStar :=
    (LinearBounds.mem_of_isSound (ANN.isSound_backSubstitute Φ relax hrelax B cStar) hxB).1
  exact lt_of_le_of_lt hj_le (lt_of_lt_of_le (hmargin j hj) hc_ge)

end ANN

end

end PaperLib.NeuralNetwork

namespace PaperLib.NumericalAnalysis

noncomputable section

private lemma ofCenterRadius_coord_lo {d : ℕ} (c : Fin d → ℝ) (r : ℝ) (hr : 0 ≤ r) (i : Fin d) :
    ((RealBox.ofCenterRadius c r hr).coord i).lo = c i - r := by
  classical
  have hmem1 : (RealBox.ofCenterRadius c r hr).mem (Function.update c i (c i - r)) := by
    rw [RealBox.mem_ofCenterRadius_iff]
    intro j
    rcases eq_or_ne j i with rfl | hji
    · simp [abs_of_nonneg hr]
    · simp [Function.update_of_ne hji, hr]
  have hmem2 : (RealBox.ofCenterRadius c r hr).mem
      (Function.update c i ((RealBox.ofCenterRadius c r hr).coord i).lo) := by
    intro j
    rcases eq_or_ne j i with rfl | hji
    · simpa using ((RealBox.ofCenterRadius c r hr).coord j).mem_lo
    · rw [Function.update_of_ne hji, RealInterval.mem_iff_abs_sub_mid_le_rad]
      have hc : (RealBox.ofCenterRadius c r hr).mem c :=
        (RealBox.mem_ofCenterRadius_iff c r hr c).mpr fun k ↦ by simpa using hr
      exact RealInterval.abs_sub_mid_le_rad (hc j)
  have hle1 : ((RealBox.ofCenterRadius c r hr).coord i).lo ≤ c i - r := by
    simpa using (hmem1 i).1
  have hle2 : c i - r ≤ ((RealBox.ofCenterRadius c r hr).coord i).lo := by
    have habs := (RealBox.mem_ofCenterRadius_iff c r hr _).mp hmem2 i
    rw [Function.update_self, abs_sub_le_iff] at habs
    linarith [habs.2]
  exact le_antisymm hle1 hle2

private lemma ofCenterRadius_coord_hi {d : ℕ} (c : Fin d → ℝ) (r : ℝ) (hr : 0 ≤ r) (i : Fin d) :
    ((RealBox.ofCenterRadius c r hr).coord i).hi = c i + r := by
  classical
  have hmem1 : (RealBox.ofCenterRadius c r hr).mem (Function.update c i (c i + r)) := by
    rw [RealBox.mem_ofCenterRadius_iff]
    intro j
    rcases eq_or_ne j i with rfl | hji
    · simp [abs_of_nonneg hr]
    · simp [Function.update_of_ne hji, hr]
  have hmem2 : (RealBox.ofCenterRadius c r hr).mem
      (Function.update c i ((RealBox.ofCenterRadius c r hr).coord i).hi) := by
    intro j
    rcases eq_or_ne j i with rfl | hji
    · simpa using ((RealBox.ofCenterRadius c r hr).coord j).mem_hi
    · rw [Function.update_of_ne hji, RealInterval.mem_iff_abs_sub_mid_le_rad]
      have hc : (RealBox.ofCenterRadius c r hr).mem c :=
        (RealBox.mem_ofCenterRadius_iff c r hr c).mpr fun k ↦ by simpa using hr
      exact RealInterval.abs_sub_mid_le_rad (hc j)
  have hle1 : c i + r ≤ ((RealBox.ofCenterRadius c r hr).coord i).hi := by
    simpa using (hmem1 i).2
  have hle2 : ((RealBox.ofCenterRadius c r hr).coord i).hi ≤ c i + r := by
    have habs := (RealBox.mem_ofCenterRadius_iff c r hr _).mp hmem2 i
    rw [Function.update_self, abs_sub_le_iff] at habs
    linarith [habs.1]
  exact le_antisymm hle2 hle1

private lemma backSubstituteChain_two {d₀ d₁ d₂ : ℕ}
    (L₁ : _root_.NeuralNetwork.AffineLayer d₀ d₁) (L₂ : _root_.NeuralNetwork.AffineLayer d₁ d₂)
    (relax : RealInterval → LinearBounds 1) (B : RealBox d₀) (T : LinearBounds d₂) :
    PaperLib.NeuralNetwork.ANNChain.backSubstituteChain
      (_root_.NeuralNetwork.ANNChain.cons L₁ (_root_.NeuralNetwork.ANNChain.single L₂))
      relax B T =
      let H₀ : Fin d₁ → LinearBounds d₀ := fun j ↦
        let row : LinearBounds d₀ := ⟨⟨L₁.weight j, L₁.bias j⟩, ⟨L₁.weight j, L₁.bias j⟩⟩
        row.compScalar (relax (row.boundInterval B))
      let H₁ : Fin d₂ → LinearBounds d₁ := fun i ↦
        ⟨⟨L₂.weight i, L₂.bias i⟩, ⟨L₂.weight i, L₂.bias i⟩⟩
      (T.composeLinear H₁).composeLinear H₀ := by
  have hret : T.retarget
      (_root_.NeuralNetwork.ANNChain.cons L₁
        (_root_.NeuralNetwork.ANNChain.single L₂)).dimAt_length.symm = T :=
    LinearBounds.retarget_self _ T
  rw [PaperLib.NeuralNetwork.ANNChain.backSubstituteChain, hret]
  rfl

/-- Non-vacuity and concrete certification witness on a non-degenerate 2-layer ReLU network
(`dims = [2, 2, 2]`): certifies strict class-0 dominance `Φ.realize relu x 1 < Φ.realize relu x 0`
across the entire `ℓ^∞` ball `|x₀ - 1| ≤ 1 / 2 ∧ |x₁| ≤ 1 / 2`, exercising both active and
crossing ReLU regimes. -/
private theorem exists_certifiedRobust_relu_ann_witness :
    ∃ (Φ : _root_.NeuralNetwork.ANN) (x₀ : Fin Φ.inDim → ℝ) (ε : ℝ) (hε : 0 ≤ ε)
      (cStar : Fin Φ.outDim),
      Φ.length = 2 ∧ Φ.HasPosDims ∧ 2 ≤ Φ.outDim ∧ 0 < ε ∧
      (∀ j : Fin Φ.outDim, j ≠ cStar →
        ((PaperLib.NeuralNetwork.ANN.backSubstitute Φ reluRelax
          (RealBox.ofCenterRadius x₀ ε hε) j).upper.maxOnBox
          (RealBox.ofCenterRadius x₀ ε hε)) <
        ((PaperLib.NeuralNetwork.ANN.backSubstitute Φ reluRelax
          (RealBox.ofCenterRadius x₀ ε hε) cStar).lower.minOnBox
          (RealBox.ofCenterRadius x₀ ε hε))) ∧
      (∀ x : Fin Φ.inDim → ℝ, (∀ i, |x i - x₀ i| ≤ ε) →
        ∀ j : Fin Φ.outDim, j ≠ cStar →
          Φ.realize _root_.NeuralNetwork.relu x j <
            Φ.realize _root_.NeuralNetwork.relu x cStar) := by
  let L₁ : _root_.NeuralNetwork.AffineLayer 2 2 :=
    { weight := Matrix.of fun i j ↦ if i = 0 then 1 else if j = 0 then 0 else 1
      bias := 0 }
  let L₂ : _root_.NeuralNetwork.AffineLayer 2 2 :=
    { weight := Matrix.of fun i j ↦
        if i = 0 then (if j = 0 then 2 else -1) else (if j = 0 then -1 else 1)
      bias := fun i ↦ if i = 0 then 1 else 0 }
  let Φ : _root_.NeuralNetwork.ANN :=
    ⟨2, 2, _root_.NeuralNetwork.ANNChain.cons L₁ (_root_.NeuralNetwork.ANNChain.single L₂)⟩
  let x₀ : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else 0
  let ε : ℝ := 1 / 2
  have hε : (0 : ℝ) ≤ ε := by norm_num
  have hpos : Φ.HasPosDims := by
    rw [_root_.NeuralNetwork.ANN.hasPosDims_iff]
    intro k hk
    rw [_root_.NeuralNetwork.ANN.length_mk, _root_.NeuralNetwork.ANNChain.length_cons,
      _root_.NeuralNetwork.ANNChain.length_single] at hk
    match k with
    | 0 => exact by decide
    | 1 => exact by decide
    | 2 => exact by decide
    | _ + 3 => omega
  have hmargin : ∀ j : Fin 2, j ≠ (0 : Fin 2) →
      ((PaperLib.NeuralNetwork.ANN.backSubstitute Φ reluRelax
        (RealBox.ofCenterRadius x₀ ε hε) j).upper.maxOnBox
        (RealBox.ofCenterRadius x₀ ε hε)) <
      ((PaperLib.NeuralNetwork.ANN.backSubstitute Φ reluRelax
        (RealBox.ofCenterRadius x₀ ε hε) (0 : Fin 2)).lower.minOnBox
        (RealBox.ofCenterRadius x₀ ε hε)) := by
    intro j hj
    fin_cases j
    · exact absurd rfl hj
    · simp only [Φ, PaperLib.NeuralNetwork.ANN.backSubstitute, backSubstituteChain_two, L₁, L₂, x₀,
        ε, LinearBounds.identity, LinearBounds.composeLinear, AffineBound.composeLinear,
        LinearBounds.compScalar, LinearBounds.boundInterval, LinearBounds.minOnBox,
        LinearBounds.maxOnBox, AffineBound.minOnBox, AffineBound.maxOnBox, reluRelax,
        ofCenterRadius_coord_lo, ofCenterRadius_coord_hi, Fin.sum_univ_two, Fin.sum_univ_one]
      norm_num
  exact ⟨Φ, x₀, ε, hε, (0 : Fin 2), rfl, hpos, by decide, by norm_num, hmargin,
    PaperLib.NeuralNetwork.ANN.certifiedRobust_of_backSubstitute Φ _root_.NeuralNetwork.relu
      reluRelax isSound_reluRelax x₀ ε hε (0 : Fin 2) hmargin⟩

end

end PaperLib.NumericalAnalysis
