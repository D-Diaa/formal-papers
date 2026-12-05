module

public import PaperLib.Combinatorics.Grid.IntLattice
public import PaperLib.Probability.RandomWalk.BoxConfinement
public import PaperLib.Probability.RandomWalk.GamblerRuin.HitBefore
public import PaperLib.Probability.RandomWalk.LatticeWalk.GreenAsymptotics

import PaperLib.Probability.CoveringHittingTimes.TailBounds
import TauCeti.Probability.MarkovChain.MarkovProperty

/-!
# Half-Space Green Function, Gambler's Ruin, and Boundary Decay for Simple Lattice Walks

We define the integer half-spaces `latticeHalfSpace d n = {x | -(n : ℤ) ≤ x 0}` (`ℍ_n`), the
corresponding first exit time `halfSpaceExitTime d n`, and the extended-real and real half-space
Green functions `halfSpaceGreenENN d n x y` and `halfSpaceGreen d n x y` for the `d`-dimensional
simple symmetric random walk `latticeWalk d`.

First, we establish the basic API of `halfSpaceGreenENN` and `halfSpaceGreen`: nonnegativity,
boundary vanishing outside `ℍ_n`, domination by the full-space Green function `latticeGreen d`
for `3 ≤ d`, hyperplane translation invariance, half-space shift invariance, spatial symmetry,
and the exact finite-word counting representation
`halfSpaceGreenENN d n x y = ∑' ℓ, ENNReal.ofReal ((2 * d)⁻¹ ^ ℓ * card {w // ...})`.

Second, we deduce the global `|x|_\infty^{-(d-2)}` full-space Green bound
`exists_latticeGreen_le_div_pow` from Uchiyama's asymptotic expansion
`latticeGreen_asymptotic_uchiyama`.

Third, using `ProbabilityTheory.Kernel.eq_hitBeforeProb_of_bounded` and uniform slab exit
contraction, we prove the exact Gambler's ruin formula on the slab `-(n : ℤ) ≤ z 0 < M`
(`latticeWalk_gamblerRuin_slab`), deduce almost-sure finite exit from every half-space
(`latticeWalk_halfSpaceExitTime_lt_top`), and establish the unit boundary exit flux identity
`tsum_halfSpaceGreenENN_boundary_mul_inv` (`∑_{y_0 = -n} (2d)⁻¹ G_∞^{ℍ_n}(0, y) = 1`).

Fourth, combining first-hitting decomposition on finite step words at the midpoint hyperplane
`z 0 = k` with the Gambler's ruin probability `1 / (k + 1)` and the global full-space Green
function decay bound, we prove the sharp `|x_0|^{-(d-1)}` half-space Green function decay
estimates `exists_halfSpaceGreen_zero_le` and `exists_halfSpaceGreen_boundary_le`, together with
concrete `d = 3` evaluations.

## Main declarations

- `ProbabilityTheory.latticeHalfSpace`, `ProbabilityTheory.halfSpaceExitTime`: half-space
  `ℍ_n = {x : Fin d → ℤ | -(n : ℤ) ≤ x 0}` and its first exit time.
- `ProbabilityTheory.halfSpaceGreenENN`, `ProbabilityTheory.halfSpaceGreen`: extended-real
  and real half-space Green functions for `latticeWalk d`, with vanishing, full-space domination,
  hyperplane translation invariance, shift relation, symmetry, and word-counting API.
- `ProbabilityTheory.exists_latticeGreen_le_div_pow`: global `C / (max 1 ‖x‖_∞)^(d - 2)`
  upper bound on `latticeGreen d x` for `3 ≤ d`.
- `ProbabilityTheory.latticeWalk_gamblerRuin_slab`,
  `ProbabilityTheory.latticeWalk_gamblerRuin_zero`,
  `ProbabilityTheory.latticeWalk_halfSpaceExitTime_lt_top`,
  `ProbabilityTheory.tsum_halfSpaceGreenENN_boundary_mul_inv`: exact slab Gambler's ruin,
  almost-sure finite half-space exit, and unit boundary exit flux identity.
- `ProbabilityTheory.exists_halfSpaceGreen_zero_le`,
  `ProbabilityTheory.exists_halfSpaceGreen_boundary_le`: sharp `(max 1 |x_0|)^{-(d - 1)}` and
  `(max 1 n)^{-(d - 1)}` half-space Green function upper bounds for `3 ≤ d`.
- `ProbabilityTheory.one_le_halfSpaceGreen_three_zero`,
  `ProbabilityTheory.halfSpaceGreen_three_zero_neg_one`: concrete `d = 3` evaluations.
-/

public section

noncomputable section

open MeasureTheory Filter Set Combinatorics.Grid TauCeti.Probability PaperLib.ProbabilityTheory
open scoped ENNReal Finset Topology

namespace ProbabilityTheory

/-! ### Half-Space, Exit Time, and Half-Space Green Function Definitions -/

section HalfSpaceDefs

/-- The integer half-space `ℍ_n = {x : Fin d → ℤ | -(n : ℤ) ≤ x 0}` for `d ≥ 1` (`[NeZero d]`). -/
def latticeHalfSpace (d : ℕ) [NeZero d] (n : ℕ) : Set (Fin d → ℤ) :=
  {x | -(n : ℤ) ≤ x 0}

/-- Definitional expansion of `latticeHalfSpace`. -/
theorem latticeHalfSpace_def (d : ℕ) [NeZero d] (n : ℕ) :
    latticeHalfSpace d n = {x : Fin d → ℤ | -(n : ℤ) ≤ x 0} := (rfl)

/-- Membership characterization for `latticeHalfSpace d n`. -/
@[simp, grind =]
theorem mem_latticeHalfSpace_iff {d : ℕ} [NeZero d] {n : ℕ} {x : Fin d → ℤ} :
    x ∈ latticeHalfSpace d n ↔ -(n : ℤ) ≤ x 0 := Iff.rfl

/-- The origin `0 : Fin d → ℤ` belongs to every half-space `latticeHalfSpace d n`. -/
theorem zero_mem_latticeHalfSpace (d : ℕ) [NeZero d] (n : ℕ) :
    (0 : Fin d → ℤ) ∈ latticeHalfSpace d n := by
  simp

/-- First exit time of `ω : ℕ → Fin d → ℤ` from the half-space `latticeHalfSpace d n`. -/
def halfSpaceExitTime (d : ℕ) [NeZero d] (n : ℕ) (ω : ℕ → Fin d → ℤ) : ℕ∞ :=
  boxExitTime (latticeHalfSpace d n) ω

/-- Definitional expansion of `halfSpaceExitTime`. -/
theorem halfSpaceExitTime_def (d : ℕ) [NeZero d] (n : ℕ) (ω : ℕ → Fin d → ℤ) :
    halfSpaceExitTime d n ω = boxExitTime (latticeHalfSpace d n) ω := (rfl)

/-- Characterization of `(ℓ : ℕ∞) < halfSpaceExitTime d n ω`: `ω` remains in `ℍ_n` up to `ℓ`. -/
theorem lt_halfSpaceExitTime_iff {d : ℕ} [NeZero d] {n : ℕ} {ω : ℕ → Fin d → ℤ} {ℓ : ℕ} :
    (ℓ : ℕ∞) < halfSpaceExitTime d n ω ↔ ∀ k ≤ ℓ, -(n : ℤ) ≤ ω k 0 := by
  rw [halfSpaceExitTime_def, lt_boxExitTime_iff]
  rfl

/-- Characterization of `halfSpaceExitTime d n ω = ⊤`: `ω` stays in `ℍ_n` at all times. -/
theorem halfSpaceExitTime_eq_top_iff {d : ℕ} [NeZero d] {n : ℕ} {ω : ℕ → Fin d → ℤ} :
    halfSpaceExitTime d n ω = ⊤ ↔ ∀ k : ℕ, -(n : ℤ) ≤ ω k 0 := by
  rw [halfSpaceExitTime_def, boxExitTime_eq_top_iff]
  rfl

/-- Extended-real half-space Green function of `latticeWalk d` in `ℍ_n` from `x` to `y`, defined as
`∑' ℓ : ℕ, ℙ_x(ω ℓ = y ∧ ℓ < halfSpaceExitTime d n ω)`. -/
def halfSpaceGreenENN (d : ℕ) [NeZero d] (n : ℕ) (x y : Fin d → ℤ) : ℝ≥0∞ :=
  ∑' ℓ : ℕ, markovChainLaw (Measure.dirac x) (latticeWalk d)
    {ω | ω ℓ = y ∧ (ℓ : ℕ∞) < halfSpaceExitTime d n ω}

/-- Definitional expansion of `halfSpaceGreenENN`. -/
theorem halfSpaceGreenENN_def (d : ℕ) [NeZero d] (n : ℕ) (x y : Fin d → ℤ) :
    halfSpaceGreenENN d n x y =
      ∑' ℓ : ℕ, markovChainLaw (Measure.dirac x) (latticeWalk d)
        {ω | ω ℓ = y ∧ (ℓ : ℕ∞) < halfSpaceExitTime d n ω} := (rfl)

/-- Real-valued half-space Green function of `latticeWalk d` in `ℍ_n` from `x` to `y`. -/
def halfSpaceGreen (d : ℕ) [NeZero d] (n : ℕ) (x y : Fin d → ℤ) : ℝ :=
  (halfSpaceGreenENN d n x y).toReal

/-- Definitional expansion of `halfSpaceGreen`. -/
theorem halfSpaceGreen_def (d : ℕ) [NeZero d] (n : ℕ) (x y : Fin d → ℤ) :
    halfSpaceGreen d n x y = (halfSpaceGreenENN d n x y).toReal := (rfl)

/-- Nonnegativity of `halfSpaceGreen d n x y`. -/
theorem halfSpaceGreen_nonneg (d : ℕ) [NeZero d] (n : ℕ) (x y : Fin d → ℤ) :
    0 ≤ halfSpaceGreen d n x y :=
  ENNReal.toReal_nonneg

end HalfSpaceDefs

/-! ### Finite Step-Word Representation and Symmetries of `halfSpaceGreenENN` -/

section WordCountingAndAPI
private def wordPos {d ℓ : ℕ} (x : Fin d → ℤ) (w : Fin ℓ → Fin d × Bool) (k : ℕ) : Fin d → ℤ :=
  x + ∑ t : Fin ℓ, if t.1 < k then latticeSignedBasis d (w t) else 0

private lemma wordPos_zero {d ℓ : ℕ} (x : Fin d → ℤ) (w : Fin ℓ → Fin d × Bool) :
    wordPos x w 0 = x := by
  simp [wordPos]

private lemma wordPos_succ {d ℓ : ℕ} (x : Fin d → ℤ) (w : Fin ℓ → Fin d × Bool)
    {k : ℕ} (hk : k < ℓ) :
    wordPos x w (k + 1) = wordPos x w k + latticeSignedBasis d (w ⟨k, hk⟩) := by
  dsimp only [wordPos]
  rw [add_assoc]
  congr 1
  have hdiff : ∀ t : Fin ℓ,
      (if t.1 < k + 1 then latticeSignedBasis d (w t) else 0) =
        (if t.1 < k then latticeSignedBasis d (w t) else 0) +
          if t = ⟨k, hk⟩ then latticeSignedBasis d (w t) else 0 := fun t ↦ by
    by_cases hlt : t.1 < k
    · have hne : t ≠ ⟨k, hk⟩ := fun h ↦ by simp [h] at hlt
      have hlt' : t.1 < k + 1 := Nat.lt_succ_of_lt hlt
      simp [hlt, hlt', hne]
    · by_cases heq : t = ⟨k, hk⟩
      · subst heq; simp
      · have hne' : t.1 ≠ k := fun h ↦ heq (Fin.ext h)
        have hnot : ¬ t.1 < k + 1 := by omega
        simp [hlt, heq, hnot]
  simp_rw [hdiff, Finset.sum_add_distrib, Finset.sum_ite_eq']
  simp

private lemma wordPos_last {d ℓ : ℕ} (x : Fin d → ℤ) (w : Fin ℓ → Fin d × Bool) :
    wordPos x w ℓ = x + ∑ t : Fin ℓ, latticeSignedBasis d (w t) := by
  dsimp only [wordPos]
  congr 1
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  simp [t.2]

private lemma wordPos_injective {d ℓ : ℕ} (x : Fin d → ℤ) :
    Function.Injective (fun (w : Fin ℓ → Fin d × Bool) (k : Fin (ℓ + 1)) ↦ wordPos x w k.1) := by
  intro w₁ w₂ h
  funext t
  have h1 : wordPos x w₁ (t.1 + 1) = wordPos x w₂ (t.1 + 1) :=
    congrFun h ⟨t.1 + 1, by omega⟩
  have h0 : wordPos x w₁ t.1 = wordPos x w₂ t.1 :=
    congrFun h ⟨t.1, by omega⟩
  rw [wordPos_succ x w₁ t.2, wordPos_succ x w₂ t.2, h0] at h1
  exact latticeSignedBasis_injective d (add_left_cancel h1)

private lemma latticeWalk_apply_singleton_of_not_signedBasis {d : ℕ} [NeZero d]
    {x y : Fin d → ℤ} (h : ∀ p : Fin d × Bool, y ≠ x + latticeSignedBasis d p) :
    latticeWalk d x {y} = 0 := by
  rw [latticeWalk_apply_eq_sum]
  simp only [smul_apply, smul_eq_mul, sum_apply, add_apply,
    Measure.dirac_apply' _ (measurableSet_singleton y)]
  suffices hz : ∑ i : Fin d,
      (({y} : Set (Fin d → ℤ)).indicator (1 : (Fin d → ℤ) → ℝ≥0∞) (x + Pi.single i 1) +
        ({y} : Set (Fin d → ℤ)).indicator (1 : (Fin d → ℤ) → ℝ≥0∞) (x - Pi.single i 1)) = 0 by
    rw [hz, mul_zero]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  have h1 : x + Pi.single i 1 ≠ y := fun heq ↦ h (i, true) (by simpa using heq.symm)
  have h2 : x - Pi.single i 1 ≠ y := fun heq ↦
    h (i, false) (by simpa [sub_eq_add_neg] using heq.symm)
  simp [h1, h2]

private lemma two_mul_natCast_ne_zero (d : ℕ) [NeZero d] : 2 * (d : ℝ≥0∞) ≠ 0 :=
  mul_ne_zero two_ne_zero (Nat.cast_ne_zero.mpr (NeZero.ne d))

private lemma two_mul_natCast_ne_top (d : ℕ) : 2 * (d : ℝ≥0∞) ≠ ⊤ :=
  ENNReal.mul_ne_top ENNReal.ofNat_ne_top (ENNReal.natCast_ne_top d)

private lemma markovChainLaw_prefix_set_eq_word_card (d : ℕ) [NeZero d] (ℓ : ℕ)
    (x : Fin d → ℤ) (P : (Fin (ℓ + 1) → Fin d → ℤ) → Prop) [DecidablePred P] :
    markovChainLaw (Measure.dirac x) (latticeWalk d)
        {ω | P (fun k : Fin (ℓ + 1) ↦ ω k.1)} =
      ENNReal.ofReal ((2 * (d : ℝ))⁻¹ ^ ℓ *
        (Fintype.card {w : Fin ℓ → Fin d × Bool //
          P (fun k : Fin (ℓ + 1) ↦ wordPos x w k.1)} : ℝ)) := by
  let proj : (ℕ → Fin d → ℤ) → (Fin (ℓ + 1) → Fin d → ℤ) := fun ω k ↦ ω k.1
  have hproj : Measurable proj := by fun_prop
  let S : Set (Fin (ℓ + 1) → Fin d → ℤ) := {v | P v}
  have hmap : markovChainLaw (Measure.dirac x) (latticeWalk d)
      {ω | P (fun k : Fin (ℓ + 1) ↦ ω k.1)} =
      ((markovChainLaw (Measure.dirac x) (latticeWalk d)).map proj) S := by
    rw [Measure.map_apply hproj MeasurableSet.of_discrete]; rfl
  rw [hmap]
  let φ : (Fin ℓ → Fin d × Bool) → (Fin (ℓ + 1) → Fin d → ℤ) :=
    fun w k ↦ wordPos x w k.1
  let img : Finset (Fin (ℓ + 1) → Fin d → ℤ) :=
    (Finset.univ.filter fun w : Fin ℓ → Fin d × Bool ↦ P (φ w)).image φ
  have hS_split : ((markovChainLaw (Measure.dirac x) (latticeWalk d)).map proj) S =
      ∑ v ∈ img, ((markovChainLaw (Measure.dirac x) (latticeWalk d)).map proj) {v} := by
    have hcount : ((markovChainLaw (Measure.dirac x) (latticeWalk d)).map proj) S =
        ∑' v : Fin (ℓ + 1) → Fin d → ℤ,
          if v ∈ S then ((markovChainLaw (Measure.dirac x) (latticeWalk d)).map proj) {v}
          else 0 := by
      have hU : S = ⋃ v : S, ({v.1} : Set (Fin (ℓ + 1) → Fin d → ℤ)) := by
        ext v; simp
      conv_lhs => rw [hU]
      rw [measure_iUnion
        (fun a b hab ↦ Set.disjoint_singleton.mpr (fun h ↦ hab (Subtype.ext h)))
        (fun _ ↦ measurableSet_singleton _),
        tsum_subtype S fun v ↦
          ((markovChainLaw (Measure.dirac x) (latticeWalk d)).map proj) {v}]
      exact tsum_congr fun v ↦ by by_cases hv : v ∈ S <;> simp [Set.indicator, hv]
    rw [hcount, tsum_eq_sum (s := img)]
    · refine Finset.sum_congr rfl fun v hv ↦ ?_
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hv
      have hPw : φ w ∈ S := (Finset.mem_filter.mp hw).2
      simp [hPw]
    · intro v hv
      by_cases hvS : v ∈ S
      · simp only [hvS, ↓reduceIte]
        rw [markovChainLaw_map_prefix_apply_singleton]
        by_cases hv0 : v 0 = x
        · by_cases hsteps : ∀ i : Fin ℓ, ∃ p : Fin d × Bool,
              v i.succ = v i.castSucc + latticeSignedBasis d p
          · exfalso
            choose w hw using hsteps
            have hveq : v = φ w := by
              funext k
              induction hk : k.1 generalizing k with
              | zero =>
                have hk0 : k = 0 := Fin.ext hk
                subst hk0; simp [φ, wordPos_zero, hv0]
              | succ m ih =>
                have hm : m < ℓ := by omega
                have hkm : k = (⟨m, hm⟩ : Fin ℓ).succ := Fin.ext (by simp [hk])
                have hprev : v (⟨m, hm⟩ : Fin ℓ).castSucc = φ w (⟨m, hm⟩ : Fin ℓ).castSucc :=
                  ih (⟨m, hm⟩ : Fin ℓ).castSucc rfl
                rw [hkm, hw ⟨m, hm⟩, hprev]
                simp [φ, wordPos_succ x w hm]
            exact hv (Finset.mem_image.mpr ⟨w, Finset.mem_filter.mpr
              ⟨Finset.mem_univ w, hveq ▸ hvS⟩, hveq.symm⟩)
          · push Not at hsteps
            obtain ⟨i, hi⟩ := hsteps
            have hzero : latticeWalk d (v i.castSucc) {v i.succ} = 0 :=
              latticeWalk_apply_singleton_of_not_signedBasis hi
            rw [Finset.prod_eq_zero (Finset.mem_univ i) hzero, mul_zero]
        · rw [Measure.dirac_apply' _ (measurableSet_singleton _)]
          simp [Ne.symm hv0]
      · simp [hvS]
  rw [hS_split, Finset.sum_image (fun _ _ _ _ h ↦ wordPos_injective x h)]
  have hterm : ∀ w : Fin ℓ → Fin d × Bool,
      ((markovChainLaw (Measure.dirac x) (latticeWalk d)).map proj) {φ w} =
        ((2 * (d : ℝ≥0∞))⁻¹) ^ ℓ := fun w ↦ by
    rw [markovChainLaw_map_prefix_apply_singleton]
    have h0 : φ w 0 = x := wordPos_zero x w
    rw [h0, Measure.dirac_apply' _ (measurableSet_singleton _), Set.indicator_of_mem rfl,
      Pi.one_apply, one_mul]
    have hprod : ∀ i : Fin ℓ,
        latticeWalk d (φ w i.castSucc) {φ w i.succ} = (2 * (d : ℝ≥0∞))⁻¹ := fun i ↦ by
      have hsucc : φ w i.succ = φ w i.castSucc + latticeSignedBasis d (w i) := by
        dsimp only [φ]
        simpa [Fin.val_succ, Fin.val_castSucc] using wordPos_succ x w i.2
      rw [hsucc, latticeWalk_apply_add_signedBasis]
    simp_rw [hprod, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [Finset.sum_congr rfl fun w _ ↦ hterm w, Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hcard : #(Finset.univ.filter fun w : Fin ℓ → Fin d × Bool ↦ P (φ w)) =
      Fintype.card {w : Fin ℓ → Fin d × Bool // P (φ w)} := by
    rw [Fintype.card_subtype]
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne d))
  rw [hcard, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast,
    ENNReal.ofReal_pow (by positivity),
    ENNReal.ofReal_inv_of_pos (by positivity : (0 : ℝ) < 2 * (d : ℝ)),
    ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat, ENNReal.ofReal_natCast]

/-- Exact finite-word counting representation of `halfSpaceGreenENN d n x y`: summing over step
lengths `ℓ : ℕ`, the measure of length-`ℓ` lattice paths from `x` to `y` staying inside `ℍ_n`
equals `(2d)⁻¹ ^ ℓ` times the number of step words `w : Fin ℓ → Fin d × Bool` whose partial sums
stay in `ℍ_n` and terminate at `y`. -/
theorem halfSpaceGreenENN_eq_tsum_card_words (d : ℕ) [NeZero d] (n : ℕ) (x y : Fin d → ℤ) :
    halfSpaceGreenENN d n x y =
      ∑' ℓ : ℕ, ENNReal.ofReal ((2 * (d : ℝ))⁻¹ ^ ℓ *
        (Fintype.card {w : Fin ℓ → Fin d × Bool //
          x + ∑ t : Fin ℓ, latticeSignedBasis d (w t) = y ∧
            ∀ k : Fin (ℓ + 1),
              -(n : ℤ) ≤
                (x + ∑ t : Fin ℓ, if t.1 < k.1 then latticeSignedBasis d (w t) else 0) 0} :
          ℝ)) := by
  classical
  rw [halfSpaceGreenENN_def]
  refine tsum_congr fun ℓ ↦ ?_
  have hev : {ω : ℕ → Fin d → ℤ | ω ℓ = y ∧ (ℓ : ℕ∞) < halfSpaceExitTime d n ω} =
      {ω : ℕ → Fin d → ℤ |
        (fun k : Fin (ℓ + 1) ↦ ω k.1) (Fin.last ℓ) = y ∧
          ∀ k : Fin (ℓ + 1), -(n : ℤ) ≤ (fun j : Fin (ℓ + 1) ↦ ω j.1) k 0} := by
    ext ω
    simp only [Set.mem_ofPred_eq, lt_halfSpaceExitTime_iff, Fin.val_last]
    exact and_congr Iff.rfl
      ⟨fun h k ↦ h k.1 (Nat.lt_succ_iff.mp k.2), fun h k hk ↦ h ⟨k, Nat.lt_succ_of_le hk⟩⟩
  rw [hev, markovChainLaw_prefix_set_eq_word_card d ℓ x
    (fun v ↦ v (Fin.last ℓ) = y ∧ ∀ k : Fin (ℓ + 1), -(n : ℤ) ≤ v k 0)]
  congr 3
  exact_mod_cast Fintype.card_congr (Equiv.subtypeEquivRight fun w ↦ by
    dsimp only; rw [Fin.val_last, wordPos_last]; rfl)

/-- `halfSpaceGreenENN d n x y` vanishes whenever either endpoint lies outside `ℍ_n`. -/
theorem halfSpaceGreenENN_eq_zero_of_notMem {d : ℕ} [NeZero d] {n : ℕ} {x y : Fin d → ℤ}
    (h : x ∉ latticeHalfSpace d n ∨ y ∉ latticeHalfSpace d n) :
    halfSpaceGreenENN d n x y = 0 := by
  rw [halfSpaceGreenENN_eq_tsum_card_words]
  refine tsum_eq_zero_iff.mpr fun ℓ ↦ ?_
  have hemp : IsEmpty {w : Fin ℓ → Fin d × Bool //
      x + ∑ t : Fin ℓ, latticeSignedBasis d (w t) = y ∧
        ∀ k : Fin (ℓ + 1),
          -(n : ℤ) ≤
            (x + ∑ t : Fin ℓ, if t.1 < k.1 then latticeSignedBasis d (w t) else 0) 0} := by
    refine ⟨fun ⟨w, hwy, hall⟩ ↦ ?_⟩
    rcases h with hx | hy
    · have h0 := hall 0
      simp only [Fin.val_zero, Nat.not_lt_zero, ↓reduceIte, Finset.sum_const_zero, add_zero] at h0
      exact hx h0
    · have hlast := hall (Fin.last ℓ)
      have hsum : (∑ t : Fin ℓ, if t.1 < (Fin.last ℓ).1 then latticeSignedBasis d (w t) else 0) =
          ∑ t : Fin ℓ, latticeSignedBasis d (w t) :=
        Finset.sum_congr rfl fun t _ ↦ by simp [t.2]
      rw [hsum, hwy] at hlast
      exact hy hlast
  rw [Fintype.card_eq_zero, Nat.cast_zero, mul_zero, ENNReal.ofReal_zero]

/-- `halfSpaceGreen d n x y` vanishes whenever either endpoint lies outside `ℍ_n`. -/
theorem halfSpaceGreen_eq_zero_of_notMem {d : ℕ} [NeZero d] {n : ℕ} {x y : Fin d → ℤ}
    (h : x ∉ latticeHalfSpace d n ∨ y ∉ latticeHalfSpace d n) :
    halfSpaceGreen d n x y = 0 := by
  rw [halfSpaceGreen_def, halfSpaceGreenENN_eq_zero_of_notMem h, ENNReal.toReal_zero]

/-- Pointwise domination of `halfSpaceGreenENN d n x y` by the full-space transition series
`∑' ℓ, (latticeWalk d ^ ℓ) 0 {y - x}`. -/
theorem halfSpaceGreenENN_le_tsum_latticeWalk (d : ℕ) [NeZero d] (n : ℕ) (x y : Fin d → ℤ) :
    halfSpaceGreenENN d n x y ≤ ∑' ℓ : ℕ, (latticeWalk d ^ ℓ) 0 {y - x} := by
  rw [halfSpaceGreenENN_def]
  refine tsum_le_tsum fun ℓ ↦ ?_
  calc markovChainLaw (Measure.dirac x) (latticeWalk d)
        {ω | ω ℓ = y ∧ (ℓ : ℕ∞) < halfSpaceExitTime d n ω}
      ≤ markovChainLaw (Measure.dirac x) (latticeWalk d)
          ((fun ω : ℕ → Fin d → ℤ ↦ ω ℓ) ⁻¹' {y}) :=
        measure_mono fun _ hω ↦ hω.1
    _ = ((markovChainLaw (Measure.dirac x) (latticeWalk d)).map fun ω ↦ ω ℓ) {y} :=
        (Measure.map_apply (measurable_pi_apply ℓ) (measurableSet_singleton y)).symm
    _ = (latticeWalk d ^ ℓ) x {y} := by
        rw [Measure.markovChainLaw_map_eval, Measure.dirac_bind (Kernel.measurable _)]
    _ = (latticeWalk d ^ ℓ) 0 {y - x} := by
        have h := latticeWalk_pow_add_right d ℓ 0 (y - x) x
        simpa [zero_add, sub_add_cancel] using h

/-- For `3 ≤ d`, `halfSpaceGreenENN d n x y` is finite (`≠ ⊤`). -/
theorem halfSpaceGreenENN_ne_top {d : ℕ} (hd : 3 ≤ d) [NeZero d] (n : ℕ) (x y : Fin d → ℤ) :
    halfSpaceGreenENN d n x y ≠ ⊤ := by
  have hsum := summable_latticeWalk_pow_real hd (y - x)
  have hlt : ∑' ℓ : ℕ, (latticeWalk d ^ ℓ) 0 {y - x} < ⊤ := by
    have hof : (∑' ℓ : ℕ, (latticeWalk d ^ ℓ) 0 {y - x}) =
        ENNReal.ofReal (latticeGreen d (y - x)) := by
      rw [latticeGreen_def, ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ measureReal_nonneg) hsum]
      exact tsum_congr fun ℓ ↦ by
        rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
    rw [hof]
    exact ENNReal.ofReal_lt_top
  exact ne_top_of_le_ne_top hlt.ne (halfSpaceGreenENN_le_tsum_latticeWalk d n x y)

/-- For `3 ≤ d`, `halfSpaceGreen d n x y ≤ latticeGreen d (y - x)`. -/
theorem halfSpaceGreen_le_latticeGreen {d : ℕ} (hd : 3 ≤ d) [NeZero d] (n : ℕ)
    (x y : Fin d → ℤ) :
    halfSpaceGreen d n x y ≤ latticeGreen d (y - x) := by
  have hsum := summable_latticeWalk_pow_real hd (y - x)
  have hof : (∑' ℓ : ℕ, (latticeWalk d ^ ℓ) 0 {y - x}) =
      ENNReal.ofReal (latticeGreen d (y - x)) := by
    rw [latticeGreen_def, ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ measureReal_nonneg) hsum]
    exact tsum_congr fun ℓ ↦ by
      rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
  rw [halfSpaceGreen_def]
  exact ENNReal.toReal_le_of_le_ofReal (latticeGreen_nonneg d (y - x))
    (hof ▸ halfSpaceGreenENN_le_tsum_latticeWalk d n x y)

/-- Shift relation identifying `halfSpaceGreenENN d n x y` in `ℍ_n` with `halfSpaceGreenENN d 0`
at the shifted points `x + n e_0` and `y + n e_0`. -/
theorem halfSpaceGreenENN_shift (d : ℕ) [NeZero d] (n : ℕ) (x y : Fin d → ℤ) :
    halfSpaceGreenENN d n x y =
      halfSpaceGreenENN d 0 (x + Pi.single 0 (n : ℤ)) (y + Pi.single 0 (n : ℤ)) := by
  rw [halfSpaceGreenENN_eq_tsum_card_words, halfSpaceGreenENN_eq_tsum_card_words]
  refine tsum_congr fun ℓ ↦ ?_
  congr 3
  refine Fintype.card_congr (Equiv.subtypeEquivRight fun w ↦ ?_)
  constructor
  · rintro ⟨hxy, hall⟩
    refine ⟨by rw [← hxy]; abel, fun k ↦ ?_⟩
    have hk := hall k
    simp only [Pi.add_apply, Pi.single_eq_same, Nat.cast_zero, neg_zero] at hk ⊢
    omega
  · rintro ⟨hxy, hall⟩
    refine ⟨?_, fun k ↦ ?_⟩
    · have h' : (x + ∑ t : Fin ℓ, latticeSignedBasis d (w t)) + Pi.single 0 (n : ℤ) =
          y + Pi.single 0 (n : ℤ) := by rw [← hxy]; abel
      exact add_right_cancel h'
    · have hk := hall k
      simp only [Pi.add_apply, Pi.single_eq_same, Nat.cast_zero, neg_zero] at hk ⊢
      omega

/-- Real-valued shift relation for `halfSpaceGreen`. -/
theorem halfSpaceGreen_shift (d : ℕ) [NeZero d] (n : ℕ) (x y : Fin d → ℤ) :
    halfSpaceGreen d n x y =
      halfSpaceGreen d 0 (x + Pi.single 0 (n : ℤ)) (y + Pi.single 0 (n : ℤ)) := by
  rw [halfSpaceGreen_def, halfSpaceGreen_def, halfSpaceGreenENN_shift]

/-- Hyperplane translation invariance of `halfSpaceGreenENN d n`: shifting both endpoints by any
vector `z` with `z 0 = 0` leaves `halfSpaceGreenENN d n` unchanged. -/
theorem halfSpaceGreenENN_add_hyperplane {d : ℕ} [NeZero d] (n : ℕ) (x y z : Fin d → ℤ)
    (hz : z 0 = 0) :
    halfSpaceGreenENN d n (x + z) (y + z) = halfSpaceGreenENN d n x y := by
  rw [halfSpaceGreenENN_eq_tsum_card_words, halfSpaceGreenENN_eq_tsum_card_words]
  refine tsum_congr fun ℓ ↦ ?_
  congr 3
  refine Fintype.card_congr (Equiv.subtypeEquivRight fun w ↦ ?_)
  constructor
  · rintro ⟨hxy, hall⟩
    refine ⟨?_, fun k ↦ ?_⟩
    · have h' : (x + ∑ t : Fin ℓ, latticeSignedBasis d (w t)) + z = y + z := by
        rw [← hxy]; abel
      exact add_right_cancel h'
    · have hk := hall k
      simp only [Pi.add_apply, hz, add_zero] at hk ⊢
      exact hk
  · rintro ⟨hxy, hall⟩
    refine ⟨by rw [← hxy]; abel, fun k ↦ ?_⟩
    have hk := hall k
    simp only [Pi.add_apply, hz, add_zero] at hk ⊢
    exact hk

/-- Hyperplane translation invariance of `halfSpaceGreen d n`. -/
theorem halfSpaceGreen_add_hyperplane {d : ℕ} [NeZero d] (n : ℕ) (x y z : Fin d → ℤ)
    (hz : z 0 = 0) :
    halfSpaceGreen d n (x + z) (y + z) = halfSpaceGreen d n x y := by
  rw [halfSpaceGreen_def, halfSpaceGreen_def, halfSpaceGreenENN_add_hyperplane n x y z hz]

/-- Spatial symmetry of `halfSpaceGreenENN d n`: reversing step words maps walks from `x` to `y`
staying in `ℍ_n` bijectively to walks from `y` to `x` staying in `ℍ_n`. -/
theorem halfSpaceGreenENN_symm (d : ℕ) [NeZero d] (n : ℕ) (x y : Fin d → ℤ) :
    halfSpaceGreenENN d n x y = halfSpaceGreenENN d n y x := by
  rw [halfSpaceGreenENN_eq_tsum_card_words, halfSpaceGreenENN_eq_tsum_card_words]
  refine tsum_congr fun ℓ ↦ ?_
  congr 3
  let revWord : (Fin ℓ → Fin d × Bool) ≃ (Fin ℓ → Fin d × Bool) :=
    { toFun := fun w t ↦ ((w t.rev).1, !(w t.rev).2)
      invFun := fun w t ↦ ((w t.rev).1, !(w t.rev).2)
      left_inv := fun w ↦ funext fun t ↦ by simp
      right_inv := fun w ↦ funext fun t ↦ by simp }
  have hrev_sum (w : Fin ℓ → Fin d × Bool) :
      ∑ t : Fin ℓ, latticeSignedBasis d (revWord w t) =
        -∑ t : Fin ℓ, latticeSignedBasis d (w t) := by
    have hneg : ∀ t : Fin ℓ, latticeSignedBasis d (revWord w t) =
        -latticeSignedBasis d (w t.rev) := fun t ↦
      (neg_latticeSignedBasis d (w t.rev)).symm
    simp_rw [hneg, Finset.sum_neg_distrib]
    congr 1
    exact Equiv.sum_comp Fin.revPerm (fun t : Fin ℓ ↦ latticeSignedBasis d (w t))
  have hrev_partial (w : Fin ℓ → Fin d × Bool) (k : Fin (ℓ + 1)) :
      ∑ t : Fin ℓ, (if t.1 < k.1 then latticeSignedBasis d (revWord w t) else 0) =
        -(∑ t : Fin ℓ, latticeSignedBasis d (w t)) +
          ∑ t : Fin ℓ, if t.1 < (k.rev).1 then latticeSignedBasis d (w t) else 0 := by
    have hstep : ∀ t : Fin ℓ,
        (if t.1 < k.1 then latticeSignedBasis d (revWord w t) else 0) =
          -(if (t.rev).1 < (k.rev).1 then 0 else latticeSignedBasis d (w t.rev)) := fun t ↦ by
      have hiff : t.1 < k.1 ↔ ¬ (t.rev).1 < (k.rev).1 := by
        simp only [Fin.val_rev]; omega
      by_cases h : t.1 < k.1
      · have hnot := hiff.mp h
        simp only [h, ↓reduceIte, hnot]
        exact (neg_latticeSignedBasis d (w t.rev)).symm
      · have hpos : (t.rev).1 < (k.rev).1 := by
          have := hiff.not.mp h; push Not at this; exact this
        simp only [h, ↓reduceIte, hpos, neg_zero]
    simp_rw [hstep, Finset.sum_neg_distrib]
    have hcomp :
        (∑ t : Fin ℓ, if (t.rev).1 < (k.rev).1 then 0 else latticeSignedBasis d (w t.rev)) =
          ∑ t : Fin ℓ, if t.1 < (k.rev).1 then 0 else latticeSignedBasis d (w t) :=
      Equiv.sum_comp Fin.revPerm
        (fun t : Fin ℓ ↦ if t.1 < (k.rev).1 then 0 else latticeSignedBasis d (w t))
    rw [hcomp]
    have hsplit : (∑ t : Fin ℓ, latticeSignedBasis d (w t)) =
        (∑ t : Fin ℓ, if t.1 < (k.rev).1 then latticeSignedBasis d (w t) else 0) +
          ∑ t : Fin ℓ, if t.1 < (k.rev).1 then 0 else latticeSignedBasis d (w t) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      by_cases ht : t.1 < (k.rev).1
      · simp only [ht, ↓reduceIte, add_zero]
      · simp only [ht, ↓reduceIte, zero_add]
    rw [hsplit]; abel
  have hpres : ∀ (u v : Fin d → ℤ) (w : Fin ℓ → Fin d × Bool),
      (u + ∑ t : Fin ℓ, latticeSignedBasis d (w t) = v ∧
        ∀ k : Fin (ℓ + 1),
          -(n : ℤ) ≤
            (u + ∑ t : Fin ℓ, if t.1 < k.1 then latticeSignedBasis d (w t) else 0) 0) →
      (v + ∑ t : Fin ℓ, latticeSignedBasis d (revWord w t) = u ∧
        ∀ k : Fin (ℓ + 1),
          -(n : ℤ) ≤
            (v + ∑ t : Fin ℓ, if t.1 < k.1 then latticeSignedBasis d (revWord w t) else 0) 0) :=
    fun u v w ⟨huv, hall⟩ ↦ by
      refine ⟨by rw [hrev_sum, ← huv]; abel, fun k ↦ ?_⟩
      rw [hrev_partial w k, show v + (-(∑ t : Fin ℓ, latticeSignedBasis d (w t)) +
          ∑ t : Fin ℓ, if t.1 < (k.rev).1 then latticeSignedBasis d (w t) else 0) =
          u + ∑ t : Fin ℓ, if t.1 < (k.rev).1 then latticeSignedBasis d (w t) else 0 by
            rw [← huv]; abel]
      exact hall k.rev
  refine Fintype.card_congr
    { toFun := fun ⟨w, hw⟩ ↦ ⟨revWord w, hpres x y w hw⟩
      invFun := fun ⟨w, hw⟩ ↦ ⟨revWord w, hpres y x w hw⟩
      left_inv := fun ⟨w, _⟩ ↦ Subtype.ext (revWord.left_inv w)
      right_inv := fun ⟨w, _⟩ ↦ Subtype.ext (revWord.right_inv w) }

/-- Spatial symmetry of `halfSpaceGreen d n`. -/
theorem halfSpaceGreen_symm (d : ℕ) [NeZero d] (n : ℕ) (x y : Fin d → ℤ) :
    halfSpaceGreen d n x y = halfSpaceGreen d n y x := by
  rw [halfSpaceGreen_def, halfSpaceGreen_def, halfSpaceGreenENN_symm]

end WordCountingAndAPI

/-! ### Global Full-Space Green Function Decay Bound -/

section FullSpaceDecay
private lemma intLInfNorm_le_latticeNorm {d : ℕ} (x : Fin d → ℤ) :
    (intLInfNorm x : ℝ) ≤ latticeNorm x := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp [intLInfNorm_def, latticeNorm_nonneg]
  · obtain ⟨i, hi⟩ := exists_natAbs_eq_intLInfNorm hd x
    rw [← hi, latticeNorm_def, Real.le_sqrt (by positivity) (latticeNormSq_nonneg x),
      latticeNormSq_def]
    have hsq : ((x i).natAbs : ℝ) ^ 2 = (x i : ℝ) ^ 2 := by
      rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs, sq_abs]
    rw [hsq]
    exact Finset.single_le_sum (fun j _ ↦ sq_nonneg (x j : ℝ)) (Finset.mem_univ i)

/-- **Global full-space Green function decay bound (`3 ≤ d`)**: there exists `C > 0` depending
only on `d` such that `latticeGreen d x ≤ C / (max 1 (intLInfNorm x) : ℝ) ^ (d - 2)` for every
lattice point `x : Fin d → ℤ`. -/
theorem exists_latticeGreen_le_div_pow {d : ℕ} (hd : 3 ≤ d) :
    ∃ C > 0, ∀ x : Fin d → ℤ,
      latticeGreen d x ≤ C / (max 1 (intLInfNorm x) : ℝ) ^ (d - 2) := by
  obtain ⟨C₀, hC₀, R, hR, hbound⟩ := latticeGreen_asymptotic_uchiyama hd
  have hc1 : 0 < latticeGreenLeadingConst d := latticeGreenLeadingConst_pos hd
  have hc2 : 0 < latticeGreenSecondConst d := latticeGreenSecondConst_pos hd
  set R₁ : ℝ := max R 1
  have hR₁_ge1 : 1 ≤ R₁ := le_max_right R 1
  have hR₁_geR : R ≤ R₁ := le_max_left R 1
  have hfin : {x : Fin d → ℤ | latticeNorm x ≤ R₁}.Finite :=
    finite_setOf_latticeNorm_le d R₁
  set F : Finset (Fin d → ℤ) := hfin.toFinset
  set M_fin : ℝ := F.sup' (⟨0, hfin.mem_toFinset.mpr (by simp; linarith)⟩)
    (fun x ↦ latticeGreen d x * (max 1 (intLInfNorm x) : ℝ) ^ (d - 2))
  set M_asymp : ℝ := latticeGreenLeadingConst d + 2 * latticeGreenSecondConst d + C₀
  have hM_asymp_pos : 0 < M_asymp := by dsimp [M_asymp]; positivity
  refine ⟨max M_asymp M_fin, lt_of_lt_of_le hM_asymp_pos (le_max_left _ _), fun x ↦ ?_⟩
  have hden_pos : (0 : ℝ) < (max 1 (intLInfNorm x) : ℝ) ^ (d - 2) := by
    have h1 : (1 : ℝ) ≤ (max 1 (intLInfNorm x) : ℝ) := by
      exact_mod_cast le_max_left 1 (intLInfNorm x)
    exact pow_pos (by linarith) (d - 2)
  by_cases hxR : latticeNorm x ≤ R₁
  · have hxF : x ∈ F := hfin.mem_toFinset.mpr hxR
    have hle : latticeGreen d x * (max 1 (intLInfNorm x) : ℝ) ^ (d - 2) ≤ M_fin :=
      Finset.le_sup' (fun z ↦ latticeGreen d z * (max 1 (intLInfNorm z) : ℝ) ^ (d - 2)) hxF
    rw [le_div_iff₀ hden_pos]
    exact hle.trans (le_max_right M_asymp M_fin)
  · push Not at hxR
    have hRx : R ≤ latticeNorm x := hR₁_geR.trans hxR.le
    have h1x : 1 ≤ latticeNorm x := hR₁_ge1.trans hxR.le
    have hpos : 0 < latticeNorm x := by linarith
    have h4le : ∑ j : Fin d, ((x j : ℝ) / latticeNorm x) ^ 4 ≤ 1 := by
      calc ∑ j : Fin d, ((x j : ℝ) / latticeNorm x) ^ 4
          ≤ ∑ j : Fin d, ((x j : ℝ) / latticeNorm x) ^ 2 := Finset.sum_le_sum fun j _ ↦ by
            have hsq : ((x j : ℝ) / latticeNorm x) ^ 2 ≤ 1 := by
              rw [div_pow, latticeNorm_sq,
                div_le_one (pow_pos hpos 2 |>.trans_eq (latticeNorm_sq x)), latticeNormSq_def]
              exact Finset.single_le_sum (fun i _ ↦ sq_nonneg (x i : ℝ)) (Finset.mem_univ j)
            nlinarith [sq_nonneg ((x j : ℝ) / latticeNorm x)]
        _ = 1 := by
            simp only [div_pow, ← Finset.sum_div, ← latticeNormSq_def, latticeNorm_sq]
            exact div_self (by rw [← latticeNorm_sq]; positivity)
    have haniso :
        (∑ j : Fin d, ((x j : ℝ) / latticeNorm x) ^ 4) - 3 / ((d : ℝ) + 2) ≤ 2 := by
      have : (0 : ℝ) ≤ 3 / ((d : ℝ) + 2) := by positivity
      linarith
    have hb := (abs_sub_le_iff.mp (hbound x hRx)).1
    have hpow_d : (latticeNorm x) ^ (d - 2) ≤ (latticeNorm x) ^ d :=
      pow_le_pow_right₀ h1x (by omega)
    have hpow_d2 : (latticeNorm x) ^ (d - 2) ≤ (latticeNorm x) ^ (d + 2) :=
      pow_le_pow_right₀ h1x (by omega)
    have ht2 : latticeGreenSecondConst d *
          ((∑ j : Fin d, ((x j : ℝ) / latticeNorm x) ^ 4) - 3 / ((d : ℝ) + 2)) /
            (latticeNorm x) ^ d ≤ 2 * latticeGreenSecondConst d / (latticeNorm x) ^ (d - 2) :=
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left haniso hc2.le)
        (by positivity)).trans (by
          rw [mul_comm (latticeGreenSecondConst d) 2]
          exact div_le_div_of_nonneg_left (by positivity) (by positivity) hpow_d)
    have ht3 : C₀ / (latticeNorm x) ^ (d + 2) ≤ C₀ / (latticeNorm x) ^ (d - 2) :=
      div_le_div_of_nonneg_left hC₀.le (by positivity) hpow_d2
    have hG_norm : latticeGreen d x ≤ M_asymp / (latticeNorm x) ^ (d - 2) := by
      dsimp [M_asymp]
      linarith [show (latticeGreenLeadingConst d + 2 * latticeGreenSecondConst d + C₀) /
        (latticeNorm x) ^ (d - 2) =
        latticeGreenLeadingConst d / (latticeNorm x) ^ (d - 2) +
          2 * latticeGreenSecondConst d / (latticeNorm x) ^ (d - 2) +
            C₀ / (latticeNorm x) ^ (d - 2) by ring]
    have hmax_le : (max 1 (intLInfNorm x) : ℝ) ≤ latticeNorm x :=
      max_le h1x (intLInfNorm_le_latticeNorm x)
    have hpow_le : (max 1 (intLInfNorm x) : ℝ) ^ (d - 2) ≤ (latticeNorm x) ^ (d - 2) :=
      pow_le_pow_left₀ (by positivity) hmax_le (d - 2)
    calc latticeGreen d x
        ≤ M_asymp / (latticeNorm x) ^ (d - 2) := hG_norm
      _ ≤ M_asymp / (max 1 (intLInfNorm x) : ℝ) ^ (d - 2) :=
          div_le_div_of_nonneg_left hM_asymp_pos.le hden_pos hpow_le
      _ ≤ max M_asymp M_fin / (max 1 (intLInfNorm x) : ℝ) ^ (d - 2) :=
          div_le_div_of_nonneg_right (le_max_left _ _) hden_pos.le

end FullSpaceDecay

/-! ### Slab Gambler's Ruin, Almost-Sure Half-Space Exit, and Boundary Exit Flux -/

section GamblerRuinAndExitFlux
private lemma integral_latticeWalk_apply (d : ℕ) [NeZero d] (z : Fin d → ℤ) (f : (Fin d → ℤ) → ℝ) :
    ∫ y, f y ∂(latticeWalk d z) =
      (2 * (d : ℝ))⁻¹ * ∑ i : Fin d, (f (z + Pi.single i 1) + f (z - Pi.single i 1)) := by
  rw [latticeWalk_apply_eq_sum, integral_smul_measure,
    integral_finsetSum_measure fun _ _ ↦
      (integrable_dirac (by simp)).add_measure (integrable_dirac (by simp))]
  simp only [integral_add_measure (integrable_dirac (by simp)) (integrable_dirac (by simp)),
    integral_dirac, smul_eq_mul, ENNReal.toReal_inv, ENNReal.toReal_mul, ENNReal.toReal_ofNat,
    ENNReal.toReal_natCast]

private lemma latticeWalk_pow_apply_add_nat_smul_ge (d : ℕ) [NeZero d] (N : ℕ) (z : Fin d → ℤ) :
    ((2 * (d : ℝ≥0∞))⁻¹) ^ N ≤ (latticeWalk d ^ N) z {z + (N : ℤ) • Pi.single 0 1} := by
  rw [latticeWalk_pow_apply_singleton, ENNReal.div_eq_inv_mul, ENNReal.inv_pow]
  have hmem : (fun _ : Fin N ↦ ((0 : Fin d), true)) ∈
      ({w : Fin N → Fin d × Bool |
        z + ∑ t : Fin N, latticeSignedBasis d (w t) = z + (N : ℤ) • Pi.single 0 1} :
        Finset (Fin N → Fin d × Bool)) := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, latticeSignedBasis_true,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, natCast_zsmul]
  have hcard : 1 ≤ #{w : Fin N → Fin d × Bool |
      z + ∑ t : Fin N, latticeSignedBasis d (w t) = z + (N : ℤ) • Pi.single 0 1} :=
    Finset.one_le_card.mpr ⟨_, hmem⟩
  calc ((2 * (d : ℝ≥0∞))⁻¹) ^ N
      = ((2 * (d : ℝ≥0∞))⁻¹) ^ N * 1 := (mul_one _).symm
    _ ≤ ((2 * (d : ℝ≥0∞))⁻¹) ^ N *
        (#{w : Fin N → Fin d × Bool |
          z + ∑ t : Fin N, latticeSignedBasis d (w t) = z + (N : ℤ) • Pi.single 0 1} : ℝ≥0∞) :=
        mul_le_mul_right (by exact_mod_cast hcard) _

private lemma maxHittingTail_latticeWalk_slab_lt_one (d : ℕ) [NeZero d] (n M : ℕ) :
    ∃ m : ℕ, 0 < m ∧
      (latticeWalk d).maxHittingTail
        ({z : Fin d → ℤ | (M : ℤ) ≤ z 0} ∪ {z : Fin d → ℤ | z 0 < -(n : ℤ)}) m < 1 := by
  let B : Set (Fin d → ℤ) := {z | (M : ℤ) ≤ z 0}
  let C : Set (Fin d → ℤ) := {z | z 0 < -(n : ℤ)}
  let A : Set (Fin d → ℤ) := B ∪ C
  let N : ℕ := M + n
  let m : ℕ := N + 1
  refine ⟨m, by omega, ?_⟩
  rw [Kernel.maxHittingTail_def]
  have hpos : 0 < ((2 * (d : ℝ≥0∞))⁻¹) ^ N :=
    ENNReal.pow_pos (ENNReal.inv_pos.mpr (two_mul_natCast_ne_top d)) N
  have hq : 1 - ((2 * (d : ℝ≥0∞))⁻¹) ^ N < 1 :=
    ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero hpos.ne'
  refine (iSup_le fun z ↦ ?_).trans_lt hq
  by_cases hz : z ∈ A
  · have hsub : {ω : ℕ → Fin d → ℤ | (m : WithTop ℕ) ≤ hittingAfter (fun k ω ↦ ω k) A 0 ω} ⊆
        (fun ω : ℕ → Fin d → ℤ ↦ ω 0) ⁻¹' Aᶜ := fun ω hω hmem ↦ by
      have hm0 : m ≤ 0 := WithTop.coe_le_coe.mp (hω.trans (hittingAfter_le_of_mem le_rfl hmem))
      omega
    calc markovChainLaw (Measure.dirac z) (latticeWalk d)
          {ω | (m : WithTop ℕ) ≤ hittingAfter (fun k ω ↦ ω k) A 0 ω}
        ≤ markovChainLaw (Measure.dirac z) (latticeWalk d) ((fun ω ↦ ω 0) ⁻¹' Aᶜ) :=
          measure_mono hsub
      _ = ((markovChainLaw (Measure.dirac z) (latticeWalk d)).map (fun ω ↦ ω 0)) Aᶜ :=
          (Measure.map_apply (measurable_pi_apply 0) MeasurableSet.of_discrete).symm
      _ = 0 := by
          rw [markovChainLaw_map_eval_zero, Measure.dirac_apply' z MeasurableSet.of_discrete]
          simp [hz]
      _ ≤ 1 - ((2 * (d : ℝ≥0∞))⁻¹) ^ N := zero_le
  · have hzn : -(n : ℤ) ≤ z 0 := by
      simp only [A, B, C, Set.mem_union, Set.mem_ofPred_eq, not_or, not_lt] at hz
      exact hz.2
    have hzA : z + (N : ℤ) • Pi.single 0 1 ∈ A := by
      left
      simp only [B, Set.mem_ofPred_eq, Pi.add_apply, Pi.smul_apply, Pi.single_eq_same,
        smul_eq_mul, mul_one, N]
      omega
    have hsub : {ω : ℕ → Fin d → ℤ | (m : WithTop ℕ) ≤ hittingAfter (fun k ω ↦ ω k) A 0 ω} ⊆
        (fun ω : ℕ → Fin d → ℤ ↦ ω N) ⁻¹' ({z + (N : ℤ) • Pi.single 0 1} : Set (Fin d → ℤ))ᶜ :=
      fun ω hω hmem ↦ by
        have hmemA : ω N ∈ A := (show ω N = z + (N : ℤ) • Pi.single 0 1 from hmem) ▸ hzA
        have hmN : m ≤ N :=
          WithTop.coe_le_coe.mp (hω.trans (hittingAfter_le_of_mem (Nat.zero_le N) hmemA))
        omega
    calc markovChainLaw (Measure.dirac z) (latticeWalk d)
          {ω | (m : WithTop ℕ) ≤ hittingAfter (fun k ω ↦ ω k) A 0 ω}
        ≤ markovChainLaw (Measure.dirac z) (latticeWalk d)
            ((fun ω ↦ ω N) ⁻¹' ({z + (N : ℤ) • Pi.single 0 1} : Set (Fin d → ℤ))ᶜ) :=
          measure_mono hsub
      _ = ((markovChainLaw (Measure.dirac z) (latticeWalk d)).map (fun ω ↦ ω N))
            ({z + (N : ℤ) • Pi.single 0 1} : Set (Fin d → ℤ))ᶜ :=
          (Measure.map_apply (measurable_pi_apply N) MeasurableSet.of_discrete).symm
      _ = ((latticeWalk d ^ N) z) ({z + (N : ℤ) • Pi.single 0 1} : Set (Fin d → ℤ))ᶜ := by
          rw [Measure.markovChainLaw_map_eval, Measure.dirac_bind (Kernel.measurable _)]
      _ = 1 - (latticeWalk d ^ N) z {z + (N : ℤ) • Pi.single 0 1} :=
          prob_compl_eq_one_sub MeasurableSet.of_discrete
      _ ≤ 1 - ((2 * (d : ℝ≥0∞))⁻¹) ^ N :=
          tsub_le_tsub_left (latticeWalk_pow_apply_add_nat_smul_ge d N z) 1

private lemma latticeWalk_hittingAfter_slab_ne_top (d : ℕ) [NeZero d] (n M : ℕ)
    (z : Fin d → ℤ) :
    markovChainLaw (Measure.dirac z) (latticeWalk d)
      {ω | hittingAfter (fun k ω ↦ ω k)
        ({y : Fin d → ℤ | (M : ℤ) ≤ y 0} ∪ {y : Fin d → ℤ | y 0 < -(n : ℤ)}) 0 ω ≠ ⊤} = 1 := by
  obtain ⟨m, hm, hq⟩ := maxHittingTail_latticeWalk_slab_lt_one d n M
  have hmean : (latticeWalk d).meanSetHittingTime
      ({y : Fin d → ℤ | (M : ℤ) ≤ y 0} ∪ {y : Fin d → ℤ | y 0 < -(n : ℤ)}) z ≠ ⊤ :=
    ((le_iSup ((latticeWalk d).meanSetHittingTime _) z).trans_lt
      ((latticeWalk d).iSup_meanSetHittingTime_lt_top_of_maxHittingTail_lt_one
        MeasurableSet.of_discrete hm hq)).ne
  exact (latticeWalk d).hittingAfter_ne_top_of_meanSetHittingTime_ne_top
    MeasurableSet.of_discrete hmean

/-- **Exact Gambler's ruin on a half-space slab**: for any `d ≥ 1` (`[NeZero d]`), `n M : ℕ`,
and starting point `x : Fin d → ℤ` with `-(n : ℤ) ≤ x 0` and `x 0 ≤ (M : ℤ)`, the probability
that `latticeWalk d` hits `{z | (M : ℤ) ≤ z 0}` strictly before leaving `ℍ_n` is
`(x 0 + n + 1) / (M + n + 1)`. -/
theorem latticeWalk_gamblerRuin_slab (d : ℕ) [NeZero d] (n M : ℕ) {x : Fin d → ℤ}
    (hx_lo : -(n : ℤ) ≤ x 0) (hx_hi : x 0 ≤ (M : ℤ)) :
    (latticeWalk d).hitBeforeProb
        {z : Fin d → ℤ | (M : ℤ) ≤ z 0} {z : Fin d → ℤ | z 0 < -(n : ℤ)} x =
      ((x 0 + (n : ℤ) + 1 : ℤ) : ℝ) / (((M : ℤ) + (n : ℤ) + 1 : ℤ) : ℝ) := by
  let B : Set (Fin d → ℤ) := {z | (M : ℤ) ≤ z 0}
  let C : Set (Fin d → ℤ) := {z | z 0 < -(n : ℤ)}
  have hBC : Disjoint B C := Set.disjoint_left.mpr fun z hzb hzc ↦ by
    simp only [B, C, Set.mem_ofPred_eq] at hzb hzc; omega
  let D : ℝ := (((M : ℤ) + (n : ℤ) + 1 : ℤ) : ℝ)
  have hD_pos : 0 < D := by dsimp [D]; positivity
  let u : (Fin d → ℤ) → ℝ := fun z ↦
    if (M : ℤ) ≤ z 0 then 1
    else if z 0 < -(n : ℤ) then 0
    else ((z 0 + (n : ℤ) + 1 : ℤ) : ℝ) / D
  have hu_bdd : ∃ K : ℝ, ∀ z : Fin d → ℤ, |u z| ≤ K := by
    refine ⟨1, fun z ↦ ?_⟩
    dsimp only [u]
    split_ifs with h1 h2
    · norm_num
    · norm_num
    · push Not at h1 h2
      have hnum_nn : (0 : ℝ) ≤ ((z 0 + (n : ℤ) + 1 : ℤ) : ℝ) := by
        exact_mod_cast (by omega : 0 ≤ z 0 + (n : ℤ) + 1)
      have hnum_le : ((z 0 + (n : ℤ) + 1 : ℤ) : ℝ) ≤ D := by
        dsimp [D]; exact_mod_cast (by omega : z 0 + (n : ℤ) + 1 ≤ (M : ℤ) + (n : ℤ) + 1)
      rw [abs_of_nonneg (div_nonneg hnum_nn hD_pos.le)]
      exact (div_le_one hD_pos).mpr hnum_le
  have hu_eq (z : Fin d → ℤ) (hz_lo : -(n : ℤ) - 1 ≤ z 0) (hz_hi : z 0 ≤ (M : ℤ)) :
      u z = ((z 0 + (n : ℤ) + 1 : ℤ) : ℝ) / D := by
    dsimp only [u]
    split_ifs with h1 h2
    · have hzeq : z 0 = (M : ℤ) := le_antisymm hz_hi h1
      rw [hzeq]; exact (div_self hD_pos.ne').symm
    · have hzeq : z 0 = -(n : ℤ) - 1 := by omega
      rw [hzeq, show (-(n : ℤ) - 1 + (n : ℤ) + 1 : ℤ) = 0 by omega, Int.cast_zero, zero_div]
    · rfl
  have hu_harm : ∀ z ∉ B ∪ C, u z = ∫ y, u y ∂(latticeWalk d z) := fun z hz ↦ by
    have hz_lo : -(n : ℤ) ≤ z 0 := by
      simp only [B, C, Set.mem_union, Set.mem_ofPred_eq, not_or, not_lt] at hz; exact hz.2
    have hz_hi : z 0 < (M : ℤ) := by
      simp only [B, C, Set.mem_union, Set.mem_ofPred_eq, not_or, not_le] at hz; exact hz.1
    rw [integral_latticeWalk_apply]
    have hterm : ∀ i : Fin d,
        u (z + Pi.single i 1) + u (z - Pi.single i 1) = 2 * u z := fun i ↦ by
      by_cases hi : i = 0
      · subst hi
        have hp : u (z + Pi.single 0 1) = (((z 0 + 1) + (n : ℤ) + 1 : ℤ) : ℝ) / D := by
          have := hu_eq (z + Pi.single 0 1) (by simp; omega) (by simp; omega)
          simpa using this
        have hm : u (z - Pi.single 0 1) = (((z 0 - 1) + (n : ℤ) + 1 : ℤ) : ℝ) / D := by
          have := hu_eq (z - Pi.single 0 1) (by simp; omega) (by simp; omega)
          simpa using this
        rw [hp, hm, hu_eq z (by omega) hz_hi.le]
        push_cast; ring
      · have hp : u (z + Pi.single i 1) = u z := by
          rw [hu_eq (z + Pi.single i 1) (by simp [Ne.symm hi]; omega)
            (by simp [Ne.symm hi]; omega), hu_eq z (by omega) hz_hi.le]
          simp [Ne.symm hi]
        have hm : u (z - Pi.single i 1) = u z := by
          rw [hu_eq (z - Pi.single i 1) (by simp [Ne.symm hi]; omega)
            (by simp [Ne.symm hi]; omega), hu_eq z (by omega) hz_hi.le]
          simp [Ne.symm hi]
        rw [hp, hm]; ring
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
    field_simp
  have heq := (latticeWalk d).eq_hitBeforeProb_of_bounded MeasurableSet.of_discrete
    MeasurableSet.of_discrete hBC (latticeWalk_hittingAfter_slab_ne_top d n M)
    Measurable.of_discrete hu_bdd
    (fun z (hz : (M : ℤ) ≤ z 0) ↦ by dsimp only [u]; rw [ite_eq_left hz])
    (fun z (hz : z 0 < -(n : ℤ)) ↦ by
      have hnot : ¬ (M : ℤ) ≤ z 0 := fun hM ↦ Set.disjoint_left.mp hBC hM hz
      dsimp only [u]; rw [ite_eq_right hnot, ite_eq_left hz])
    hu_harm x
  rw [← heq, hu_eq x (by omega) hx_hi]

/-- Specialization of `latticeWalk_gamblerRuin_slab` to `n = 0`, `x = 0`: the probability of
reaching `{z | (k : ℤ) ≤ z 0}` before leaving `ℍ_0` equals `1 / (k + 1)`. -/
theorem latticeWalk_gamblerRuin_zero (d : ℕ) [NeZero d] (k : ℕ) :
    (latticeWalk d).hitBeforeProb
        {z : Fin d → ℤ | (k : ℤ) ≤ z 0} {z : Fin d → ℤ | z 0 < 0} (0 : Fin d → ℤ) =
      1 / ((k : ℝ) + 1) := by
  have h := latticeWalk_gamblerRuin_slab d 0 k (x := 0) (by simp) (by simp)
  simpa [Int.cast_add, Int.cast_natCast, Int.cast_one] using h

/-- **Almost-sure finite exit from any half-space**: for every
`d ≥ 1` (`[NeZero d]`), `n : ℕ`, and `x ∈ ℍ_n`, `latticeWalk d` started at `x` exits `ℍ_n` in
finite time with probability `1`. -/
theorem latticeWalk_halfSpaceExitTime_lt_top (d : ℕ) [NeZero d] (n : ℕ) {x : Fin d → ℤ}
    (hx : x ∈ latticeHalfSpace d n) :
    markovChainLaw (Measure.dirac x) (latticeWalk d)
      {ω | halfSpaceExitTime d n ω < ⊤} = 1 := by
  let P := markovChainLaw (Measure.dirac x) (latticeWalk d)
  let C : Set (Fin d → ℤ) := {z | z 0 < -(n : ℤ)}
  have hC_eq : (latticeHalfSpace d n)ᶜ = C := by
    ext z; simp [latticeHalfSpace, C]
  have hevent : {ω : ℕ → Fin d → ℤ | halfSpaceExitTime d n ω < ⊤} =
      {ω : ℕ → Fin d → ℤ | hittingAfter (fun k ω ↦ ω k) C 0 ω ≠ ⊤} := by
    ext ω
    simp only [Set.mem_ofPred_eq, halfSpaceExitTime_def, boxExitTime_def, hC_eq]
    exact lt_top_iff_ne_top
  rw [hevent]
  have hcompl_le : ∀ M : ℕ, x 0 ≤ (M : ℤ) →
      P {ω | hittingAfter (fun k ω ↦ ω k) C 0 ω = ⊤} ≤
        ENNReal.ofReal (((x 0 + (n : ℤ) + 1 : ℤ) : ℝ) / (((M : ℤ) + (n : ℤ) + 1 : ℤ) : ℝ)) := by
    intro M hxM
    let B : Set (Fin d → ℤ) := {z | (M : ℤ) ≤ z 0}
    have hBC : Disjoint B C := Set.disjoint_left.mpr fun z hzb hzc ↦ by
      simp only [B, C, Set.mem_ofPred_eq] at hzb hzc; omega
    have hsub : {ω : ℕ → Fin d → ℤ | hittingAfter (fun k ω ↦ ω k) C 0 ω = ⊤} ∩
          {ω | hittingAfter (fun k ω ↦ ω k) (B ∪ C) 0 ω ≠ ⊤} ⊆
        hitBeforeEvent B C := fun ω ⟨hCtop, hBCne⟩ ↦ by
      rw [mem_hitBeforeEvent_iff, hCtop]
      rw [Set.mem_ofPred_eq, hittingAfter_union, hCtop, min_top_right] at hBCne
      exact lt_top_iff_ne_top.mpr hBCne
    have hhit1 := latticeWalk_hittingAfter_slab_ne_top d n M x
    have hcompl0 : P {ω | hittingAfter (fun k ω ↦ ω k) (B ∪ C) 0 ω ≠ ⊤}ᶜ = 0 :=
      (prob_compl_eq_zero_iff (measurableSet_hittingAfter_coord_ne_top
        MeasurableSet.of_discrete 0)).mpr hhit1
    have hle_hit : P {ω | hittingAfter (fun k ω ↦ ω k) C 0 ω = ⊤} ≤ P (hitBeforeEvent B C) := by
      calc P {ω | hittingAfter (fun k ω ↦ ω k) C 0 ω = ⊤}
          ≤ P ({ω | hittingAfter (fun k ω ↦ ω k) C 0 ω = ⊤} ∩
                {ω | hittingAfter (fun k ω ↦ ω k) (B ∪ C) 0 ω ≠ ⊤}) +
              P {ω | hittingAfter (fun k ω ↦ ω k) (B ∪ C) 0 ω ≠ ⊤}ᶜ := by
            refine (measure_mono fun ω hω ↦ ?_).trans (measure_union_le _ _)
            by_cases h : ω ∈ {ω | hittingAfter (fun k ω ↦ ω k) (B ∪ C) 0 ω ≠ ⊤}
            · exact Or.inl ⟨hω, h⟩
            · exact Or.inr h
        _ = P ({ω | hittingAfter (fun k ω ↦ ω k) C 0 ω = ⊤} ∩
                {ω | hittingAfter (fun k ω ↦ ω k) (B ∪ C) 0 ω ≠ ⊤}) := by rw [hcompl0, add_zero]
        _ ≤ P (hitBeforeEvent B C) := measure_mono hsub
    have hgr := latticeWalk_gamblerRuin_slab d n M (mem_latticeHalfSpace_iff.mp hx) hxM
    rw [← Kernel.ennrealHitBeforeProb_def,
      (latticeWalk d).ennrealHitBeforeProb_eq_ofReal_hitBeforeProb, hgr] at hle_hit
    exact hle_hit
  have hzero : P {ω | hittingAfter (fun k ω ↦ ω k) C 0 ω = ⊤} = 0 := by
    refine le_antisymm ?_ zero_le
    have htend : Tendsto (fun M : ℕ ↦
        ENNReal.ofReal (((x 0 + (n : ℤ) + 1 : ℤ) : ℝ) / (((M : ℤ) + (n : ℤ) + 1 : ℤ) : ℝ)))
        atTop (𝓝 0) := by
      rw [← ENNReal.ofReal_zero]
      refine ENNReal.tendsto_ofReal ?_
      have hden : Tendsto (fun M : ℕ ↦ (((M : ℤ) + (n : ℤ) + 1 : ℤ) : ℝ)) atTop atTop := by
        simp only [Int.cast_add, Int.cast_natCast, Int.cast_one]
        exact (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).atTop_add
          tendsto_const_nhds
      exact tendsto_const_nhds.div_atTop hden
    refine ge_of_tendsto htend ?_
    filter_upwards [eventually_ge_atTop (x 0).toNat] with M hM
    exact hcompl_le M (by omega)
  have hmeas := measurableSet_hittingAfter_coord_ne_top (s := C) MeasurableSet.of_discrete 0
  rw [← prob_compl_eq_zero_iff hmeas]
  simpa only [Set.compl_ofPred, not_not] using hzero

private lemma ae_nearest_neighbor_steps (d : ℕ) [NeZero d] (x : Fin d → ℤ) :
    ∀ᵐ ω ∂markovChainLaw (Measure.dirac x) (latticeWalk d),
      ω 0 = x ∧ ∀ ℓ : ℕ, ∃ p : Fin d × Bool, ω (ℓ + 1) = ω ℓ + latticeSignedBasis d p := by
  refine Filter.Eventually.and (markovChainLaw_dirac_ae_apply_zero (latticeWalk d) x) ?_
  rw [ae_all_iff]; intro ℓ
  let s : Set ((Fin d → ℤ) × (Fin d → ℤ)) :=
    {q | ∃ p : Fin d × Bool, q.2 = q.1 + latticeSignedBasis d p}
  have hs : MeasurableSet s := MeasurableSet.of_discrete
  change ∀ᵐ ω ∂markovChainLaw (Measure.dirac x) (latticeWalk d), (ω ℓ, ω (ℓ + 1)) ∈ s
  rw [ae_iff]
  change markovChainLaw (Measure.dirac x) (latticeWalk d)
    ((fun ω : ℕ → Fin d → ℤ ↦ (ω ℓ, ω (ℓ + 1))) ⁻¹' sᶜ) = 0
  rw [← Measure.map_apply (by fun_prop) hs.compl, markovChainLaw_map_pair_succ,
    Measure.compProd_apply hs.compl]
  have hzero : ∀ z : Fin d → ℤ, (latticeWalk d) z (Prod.mk z ⁻¹' s)ᶜ = 0 := fun z ↦ by
    rw [latticeWalk_apply_eq_sum]
    simp only [smul_apply, smul_eq_mul, sum_apply, add_apply,
      Measure.dirac_apply' _ MeasurableSet.of_discrete]
    suffices hsum : ∑ i : Fin d,
        ((Prod.mk z ⁻¹' s)ᶜ.indicator (1 : (Fin d → ℤ) → ℝ≥0∞) (z + Pi.single i 1) +
          (Prod.mk z ⁻¹' s)ᶜ.indicator (1 : (Fin d → ℤ) → ℝ≥0∞) (z - Pi.single i 1)) = 0 by
      rw [hsum, mul_zero]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have h1 : z + Pi.single i 1 ∈ Prod.mk z ⁻¹' s := ⟨(i, true), by simp⟩
    have h2 : z - Pi.single i 1 ∈ Prod.mk z ⁻¹' s := ⟨(i, false), by simp [sub_eq_add_neg]⟩
    simp [h1, h2]
  simp_rw [Set.preimage_compl, hzero, lintegral_zero]

/-- **Unit boundary exit flux identity**: for every `d ≥ 1`
(`[NeZero d]`) and `n : ℕ`,
`∑' y : Fin d → ℤ, (if y 0 = -(n : ℤ) then halfSpaceGreenENN d n 0 y * (2d)⁻¹ else 0) = 1`. -/
theorem tsum_halfSpaceGreenENN_boundary_mul_inv (d : ℕ) [NeZero d] (n : ℕ) :
    ∑' y : Fin d → ℤ,
        (if y 0 = -(n : ℤ) then
          halfSpaceGreenENN d n 0 y * ENNReal.ofReal (2 * (d : ℝ))⁻¹
        else 0) = 1 := by
  let P := markovChainLaw (Measure.dirac (0 : Fin d → ℤ)) (latticeWalk d)
  let Bdy : Set (Fin d → ℤ) := {y | y 0 = -(n : ℤ)}
  let E : (Fin d → ℤ) → ℕ → Set (ℕ → Fin d → ℤ) := fun y ℓ ↦
    {ω | ω ℓ = y ∧ (ℓ : ℕ∞) < halfSpaceExitTime d n ω} ∩
      (fun ω : ℕ → Fin d → ℤ ↦ ω (ℓ + 1)) ⁻¹' {y - Pi.single 0 1}
  have hB_piLE (y : Fin d → ℤ) (ℓ : ℕ) :
      MeasurableSet[Filtration.piLE ℓ]
        {ω : ℕ → Fin d → ℤ | ω ℓ = y ∧ (ℓ : ℕ∞) < halfSpaceExitTime d n ω} := by
    rw [Filtration.piLE_eq_comap_prefix]
    refine ⟨{v : Fin (ℓ + 1) → Fin d → ℤ |
        v (Fin.last ℓ) = y ∧ ∀ k : Fin (ℓ + 1), -(n : ℤ) ≤ v k 0},
      MeasurableSet.of_discrete, ?_⟩
    ext ω
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, Fin.val_last, lt_halfSpaceExitTime_iff]
    exact and_congr Iff.rfl
      ⟨fun h k hk ↦ h ⟨k, Nat.lt_succ_of_le hk⟩, fun h k ↦ h k.1 (Nat.lt_succ_iff.mp k.2)⟩
  have hE_meas (y : Fin d → ℤ) (ℓ : ℕ) : MeasurableSet (E y ℓ) :=
    (Filtration.le _ ℓ _ (hB_piLE y ℓ)).inter
      ((measurableSet_singleton _).preimage (measurable_pi_apply (ℓ + 1)))
  have hE_val (y : Fin d → ℤ) (ℓ : ℕ) :
      P (E y ℓ) =
        P {ω | ω ℓ = y ∧ (ℓ : ℕ∞) < halfSpaceExitTime d n ω} *
          ENNReal.ofReal (2 * (d : ℝ))⁻¹ := by
    dsimp only [E, P]
    rw [Measure.markovChainLaw_inter_preimage_eval_succ (Measure.dirac 0) (latticeWalk d) ℓ
      (hB_piLE y ℓ) (measurableSet_singleton _)]
    have hcongr : ∀ ω ∈ {ω : ℕ → Fin d → ℤ | ω ℓ = y ∧ (ℓ : ℕ∞) < halfSpaceExitTime d n ω},
        latticeWalk d (ω ℓ) {y - Pi.single 0 1} = ENNReal.ofReal (2 * (d : ℝ))⁻¹ := fun ω hω ↦ by
      have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne d))
      rw [hω.1, show y - Pi.single 0 (1 : ℤ) = y + latticeSignedBasis d (0, false) by
          simp [sub_eq_add_neg],
        latticeWalk_apply_add_signedBasis,
        ENNReal.ofReal_inv_of_pos (by positivity : (0 : ℝ) < 2 * (d : ℝ)),
        ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat, ENNReal.ofReal_natCast]
    rw [setLIntegral_congr_fun (Filtration.le _ ℓ _ (hB_piLE y ℓ)) hcongr,
      setLIntegral_const, mul_comm]
  have hdisj : Pairwise fun (p q : Bdy × ℕ) ↦ Disjoint (E p.1.1 p.2) (E q.1.1 q.2) := by
    rintro ⟨⟨y₁, hy₁⟩, ℓ₁⟩ ⟨⟨y₂, hy₂⟩, ℓ₂⟩ hne
    rw [Set.disjoint_left]
    intro ω h1 h2
    rcases lt_trichotomy ℓ₁ ℓ₂ with hlt | heq | hgt
    · have hmem : -(n : ℤ) ≤ ω (ℓ₁ + 1) 0 :=
        (lt_halfSpaceExitTime_iff.mp h2.1.2) (ℓ₁ + 1) (by omega)
      have hstep : ω (ℓ₁ + 1) = y₁ - Pi.single 0 1 := h1.2
      rw [hstep] at hmem
      simp only [Pi.sub_apply, Pi.single_eq_same, show y₁ 0 = -(n : ℤ) from hy₁] at hmem
      omega
    · subst heq
      have hy : y₁ = y₂ := h1.1.1.symm.trans h2.1.1
      exact hne (Prod.ext (Subtype.ext hy) rfl)
    · have hmem : -(n : ℤ) ≤ ω (ℓ₂ + 1) 0 :=
        (lt_halfSpaceExitTime_iff.mp h1.1.2) (ℓ₂ + 1) (by omega)
      have hstep : ω (ℓ₂ + 1) = y₂ - Pi.single 0 1 := h2.2
      rw [hstep] at hmem
      simp only [Pi.sub_apply, Pi.single_eq_same, show y₂ 0 = -(n : ℤ) from hy₂] at hmem
      omega
  have hae_union :
      ({ω : ℕ → Fin d → ℤ | halfSpaceExitTime d n ω < ⊤} : Set (ℕ → Fin d → ℤ)) =ᵐ[P]
        ⋃ p : Bdy × ℕ, E p.1.1 p.2 := by
    filter_upwards [ae_nearest_neighbor_steps d 0] with ω ⟨h0, hstep⟩
    refine ⟨?_, ?_⟩
    · intro hlt
      cases hτ : halfSpaceExitTime d n ω with
      | top => rw [hτ] at hlt; exact absurd hlt (lt_irrefl _)
      | coe m =>
        have hnot_m : ¬ -(n : ℤ) ≤ ω m 0 := by
          have hle : halfSpaceExitTime d n ω ≤ m := by rw [hτ]
          rw [halfSpaceExitTime_def, boxExitTime_le_iff] at hle
          obtain ⟨k, hkm, hk_out⟩ := hle
          rcases eq_or_lt_of_le hkm with rfl | hk_lt
          · exact hk_out
          · exfalso
            have hlt_m : halfSpaceExitTime d n ω < m := by
              rw [halfSpaceExitTime_def, boxExitTime_lt_iff]
              exact ⟨k, hk_lt, hk_out⟩
            rw [hτ] at hlt_m
            exact (lt_irrefl _ hlt_m)
        cases m with
        | zero =>
          exfalso
          rw [h0] at hnot_m
          simp at hnot_m
        | succ ℓ =>
          have hlt_ℓ : (ℓ : ℕ∞) < halfSpaceExitTime d n ω := by
            rw [hτ]; exact_mod_cast Nat.lt_succ_self ℓ
          have hℓ_in : -(n : ℤ) ≤ ω ℓ 0 := (lt_halfSpaceExitTime_iff.mp hlt_ℓ) ℓ le_rfl
          obtain ⟨⟨i, b⟩, hpb⟩ := hstep ℓ
          have hi : i = 0 := by
            by_contra hne
            have h0eq : ω (ℓ + 1) 0 = ω ℓ 0 := by
              rw [hpb, Pi.add_apply, latticeSignedBasis_apply, ite_eq_right (Ne.symm hne), add_zero]
            omega
          subst hi
          have hb : b = false := by
            cases b with
            | false => rfl
            | true =>
              have h0eq : ω (ℓ + 1) 0 = ω ℓ 0 + 1 := by simp [hpb]
              omega
          subst hb
          have hy0 : ω ℓ 0 = -(n : ℤ) := by
            have h0eq : ω (ℓ + 1) 0 = ω ℓ 0 - 1 := by simp [hpb, sub_eq_add_neg]
            omega
          refine Set.mem_iUnion.mpr ⟨(⟨ω ℓ, hy0⟩, ℓ), ⟨rfl, hlt_ℓ⟩, ?_⟩
          simp [hpb, sub_eq_add_neg]
    · intro hU
      obtain ⟨⟨⟨y, hy⟩, ℓ⟩, ⟨_, _⟩, hnext⟩ := Set.mem_iUnion.mp hU
      have hout : ω (ℓ + 1) ∉ latticeHalfSpace d n := by
        have hstep' : ω (ℓ + 1) = y - Pi.single 0 1 := hnext
        rw [mem_latticeHalfSpace_iff, hstep']
        simp only [Pi.sub_apply, Pi.single_eq_same, show y 0 = -(n : ℤ) from hy]
        omega
      have hle : halfSpaceExitTime d n ω ≤ ((ℓ + 1 : ℕ) : ℕ∞) := by
        rw [halfSpaceExitTime_def, boxExitTime_le_iff]
        exact ⟨ℓ + 1, le_rfl, hout⟩
      exact lt_of_le_of_lt hle (WithTop.coe_lt_top _)
  have h1 : P (⋃ p : Bdy × ℕ, E p.1.1 p.2) = 1 := by
    rw [← measure_congr hae_union]
    exact latticeWalk_halfSpaceExitTime_lt_top d n (zero_mem_latticeHalfSpace d n)
  rw [measure_iUnion hdisj (fun p ↦ hE_meas p.1.1 p.2), tsum_prod'] at h1
  have hinner : ∀ y : Bdy,
      (∑' ℓ : ℕ, P (E y.1 ℓ)) =
        halfSpaceGreenENN d n 0 y.1 * ENNReal.ofReal (2 * (d : ℝ))⁻¹ := fun y ↦ by
    simp_rw [hE_val y.1]
    rw [ENNReal.tsum_mul_right, halfSpaceGreenENN_def]
  simp_rw [hinner] at h1
  rw [tsum_subtype Bdy (fun y ↦ halfSpaceGreenENN d n 0 y * ENNReal.ofReal (2 * (d : ℝ))⁻¹)] at h1
  simpa only [Set.indicator, Bdy, Set.mem_ofPred_eq] using h1

end GamblerRuinAndExitFlux

/-! ### Half-Space Green Function Decay Estimates -/

section HalfSpaceDecay
private lemma card_first_hit_words_mul_le (d : ℕ) [NeZero d] (k : ℕ) (x : Fin d → ℤ)
    (hxk : (k : ℤ) ≤ x 0) (hk : 1 ≤ k) :
    halfSpaceGreenENN d 0 0 x ≤
      (latticeWalk d).ennrealHitBeforeProb
          {z : Fin d → ℤ | (k : ℤ) ≤ z 0} {z : Fin d → ℤ | z 0 < 0} (0 : Fin d → ℤ) *
        ⨆ (y : {z : Fin d → ℤ // z 0 = (k : ℤ)}), ∑' r : ℕ, (latticeWalk d ^ r) 0 {x - y.1} := by
  classical
  let Hk : Set (Fin d → ℤ) := {z | z 0 = (k : ℤ)}
  let B : Set (Fin d → ℤ) := {z | (k : ℤ) ≤ z 0}
  let C : Set (Fin d → ℤ) := {z | z 0 < 0}
  let P0 := markovChainLaw (Measure.dirac (0 : Fin d → ℤ)) (latticeWalk d)
  let M : ℝ≥0∞ := ⨆ (y : {z : Fin d → ℤ // z 0 = (k : ℤ)}),
    ∑' r : ℕ, (latticeWalk d ^ r) 0 {x - y.1}
  let FirstHit (m : ℕ) (y : Fin d → ℤ) : Set (ℕ → Fin d → ℤ) :=
    {ω | ω m = y ∧ (∀ j < m, 0 ≤ ω j 0 ∧ ω j 0 < (k : ℤ))}
  have hFH_meas (m : ℕ) (y : Fin d → ℤ) : MeasurableSet (FirstHit m y) := by
    have heq : FirstHit m y =
        ((fun ω : ℕ → Fin d → ℤ ↦ ω m) ⁻¹' {y}) ∩
          ⋂ j ∈ Finset.range m,
            (fun ω : ℕ → Fin d → ℤ ↦ ω j) ⁻¹' {z | 0 ≤ z 0 ∧ z 0 < (k : ℤ)} := by
      ext ω; simp [FirstHit]
    rw [heq]
    exact ((measurableSet_singleton y).preimage (measurable_pi_apply m)).inter
      (Finset.measurableSet_biInter _ fun j _ ↦
        MeasurableSet.of_discrete.preimage (measurable_pi_apply j))
  have hFH_disj : Pairwise fun (p q : ℕ × {z : Fin d → ℤ // z 0 = (k : ℤ)}) ↦
      Disjoint (FirstHit p.1 p.2.1) (FirstHit q.1 q.2.1) := by
    rintro ⟨m₁, y₁, hy₁⟩ ⟨m₂, y₂, hy₂⟩ hne
    rw [Set.disjoint_left]
    intro ω h1 h2
    dsimp only [FirstHit, Set.mem_ofPred_eq] at h1 h2
    rcases lt_trichotomy m₁ m₂ with hlt | heq | hgt
    · have hlt_k := (h2.2 m₁ hlt).2; rw [h1.1, hy₁] at hlt_k; omega
    · subst heq
      have hy : y₁ = y₂ := h1.1.symm.trans h2.1
      exact hne (Prod.ext rfl (Subtype.ext hy))
    · have hlt_k := (h1.2 m₂ hgt).2; rw [h2.1, hy₂] at hlt_k; omega
  have hFH_sub : (⋃ p : ℕ × {z : Fin d → ℤ // z 0 = (k : ℤ)}, FirstHit p.1 p.2.1) ⊆
      hitBeforeEvent B C := by
    intro ω hU
    obtain ⟨⟨m, y, hy⟩, hm, hprev⟩ := Set.mem_iUnion.mp hU
    dsimp only at hm hprev
    rw [mem_hitBeforeEvent_iff]
    have hBle : hittingAfter (fun j ω ↦ ω j) B 0 ω ≤ (m : WithTop ℕ) :=
      hittingAfter_le_of_mem (Nat.zero_le m) (by simp [B, hm, hy])
    have hCgt : (m : WithTop ℕ) < hittingAfter (fun j ω ↦ ω j) C 0 ω := by
      by_contra! hCle
      have hCle' : hittingAfter (fun j ω ↦ ω j) C 0 ω ≤ WithTop.some m := hCle
      rw [hittingAfter_le_iff (i := m)] at hCle'
      obtain ⟨j, ⟨_, hjm⟩, hjC⟩ := hCle'
      rcases eq_or_lt_of_le hjm with rfl | hlt
      · simp only [C, Set.mem_ofPred_eq, hm, hy] at hjC; omega
      · have hj0 := (hprev j hlt).1
        simp only [C, Set.mem_ofPred_eq] at hjC; omega
    exact lt_of_le_of_lt hBle hCgt
  have hsum_FH_le :
      (∑' p : ℕ × {z : Fin d → ℤ // z 0 = (k : ℤ)}, P0 (FirstHit p.1 p.2.1)) ≤
        (latticeWalk d).ennrealHitBeforeProb B C 0 := by
    rw [← measure_iUnion hFH_disj (fun p ↦ hFH_meas p.1 p.2.1), Kernel.ennrealHitBeforeProb_def]
    exact measure_mono hFH_sub
  have hstep_bound : ∀ ℓ : ℕ,
      P0 {ω | ω ℓ = x ∧ (ℓ : ℕ∞) < halfSpaceExitTime d 0 ω} ≤
        ∑ m ∈ Finset.range (ℓ + 1),
          ∑' y : {z : Fin d → ℤ // z 0 = (k : ℤ)},
            P0 (FirstHit m y.1) * (latticeWalk d ^ (ℓ - m)) 0 {x - y.1} := by
    intro ℓ
    let A (m : ℕ) (y : Fin d → ℤ) : Set (ℕ → Fin d → ℤ) :=
      FirstHit m y ∩ (fun ω : ℕ → Fin d → ℤ ↦ ω ℓ) ⁻¹' {x}
    have hA_sub : ∀ᵐ ω ∂P0,
        ω ∈ {ω | ω ℓ = x ∧ (ℓ : ℕ∞) < halfSpaceExitTime d 0 ω} →
        ω ∈ ⋃ m ∈ Finset.range (ℓ + 1),
              ⋃ y : {z : Fin d → ℤ // z 0 = (k : ℤ)}, A m y.1 := by
      filter_upwards [ae_nearest_neighbor_steps d 0] with ω ⟨h0, hstep⟩ hω
      have hex : ∃ j : ℕ, (k : ℤ) ≤ ω j 0 := ⟨ℓ, by rw [hω.1]; exact hxk⟩
      let m := Nat.find hex
      have hm_le : m ≤ ℓ := Nat.find_min' hex (by rw [hω.1]; exact hxk)
      have hm_ge : (k : ℤ) ≤ ω m 0 := Nat.find_spec hex
      have hm_lt : ∀ j < m, ω j 0 < (k : ℤ) := fun j hj ↦
        lt_of_not_ge (Nat.find_min hex hj)
      have hm_eq : ω m 0 = (k : ℤ) := by
        cases hm0 : m with
        | zero =>
          rw [hm0, h0] at hm_ge; simp at hm_ge; omega
        | succ m' =>
          have hprev : ω m' 0 < (k : ℤ) := hm_lt m' (by omega)
          obtain ⟨⟨i, b⟩, hpb⟩ := hstep m'
          have hdiff : ω (m' + 1) 0 ≤ ω m' 0 + 1 := by
            rw [hpb, Pi.add_apply, latticeSignedBasis_apply]
            by_cases hi : (0 : Fin d) = i <;> cases b <;> simp [hi]
          rw [hm0] at hm_ge; omega
      refine Set.mem_biUnion (Finset.mem_range.mpr (Nat.lt_succ_of_le hm_le)) ?_
      refine Set.mem_iUnion.mpr ⟨⟨ω m, hm_eq⟩, ⟨rfl, fun j hj ↦ ?_⟩, hω.1⟩
      exact ⟨by simpa using (lt_halfSpaceExitTime_iff.mp hω.2) j (le_trans hj.le hm_le), hm_lt j hj⟩
    have hP_le : P0 {ω | ω ℓ = x ∧ (ℓ : ℕ∞) < halfSpaceExitTime d 0 ω} ≤
        P0 (⋃ m ∈ Finset.range (ℓ + 1),
          ⋃ y : {z : Fin d → ℤ // z 0 = (k : ℤ)}, A m y.1) :=
      measure_mono_ae hA_sub
    refine hP_le.trans ?_
    refine (measure_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun m hm ↦ ?_)
    have hm_le : m ≤ ℓ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    refine (measure_iUnion_le _).trans (tsum_le_tsum fun y ↦ ?_)
    let r := ℓ - m
    have hFH_pref : FirstHit m y.1 =
        (fun (ω : ℕ → Fin d → ℤ) (j : Fin (m + 1)) ↦ ω j.1) ⁻¹'
          {v : Fin (m + 1) → Fin d → ℤ |
            v (Fin.last m) = y.1 ∧ ∀ j : Fin m, 0 ≤ v j.castSucc 0 ∧ v j.castSucc 0 < (k : ℤ)} := by
      ext ω; simp only [FirstHit, Set.mem_preimage, Set.mem_ofPred_eq, Fin.val_last,
        Fin.val_castSucc]
      exact and_congr Iff.rfl ⟨fun h j ↦ h j.1 j.2, fun h j hj ↦ h ⟨j, hj⟩⟩
    have hA_eq : A m y.1 = FirstHit m y.1 ∩
        ((shift (Fin d → ℤ))^[m] ⁻¹' ((fun ω : ℕ → Fin d → ℤ ↦ ω r) ⁻¹' {x})) := by
      ext ω
      simp only [A, Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff,
        shift_iterate_apply, show r + m = ℓ by omega]
    have hmarkov := Measure.markovChainLaw_restrict_map_shift_iterate
      (Measure.dirac (0 : Fin d → ℤ)) (latticeWalk d) m
      (A := {v : Fin (m + 1) → Fin d → ℤ |
        v (Fin.last m) = y.1 ∧ ∀ j : Fin m, 0 ≤ v j.castSucc 0 ∧ v j.castSucc 0 < (k : ℤ)})
      MeasurableSet.of_discrete
    rw [← hFH_pref] at hmarkov
    have hG_meas : MeasurableSet ((fun ω : ℕ → Fin d → ℤ ↦ ω r) ⁻¹' {x}) :=
      (measurableSet_singleton x).preimage (measurable_pi_apply r)
    rw [hA_eq, show P0 (FirstHit m y.1 ∩
        ((shift (Fin d → ℤ))^[m] ⁻¹' ((fun ω : ℕ → Fin d → ℤ ↦ ω r) ⁻¹' {x}))) =
        ((P0.restrict (FirstHit m y.1)).map (shift (Fin d → ℤ))^[m])
          ((fun ω : ℕ → Fin d → ℤ ↦ ω r) ⁻¹' {x}) by
          rw [Measure.map_apply (measurable_shift_iterate m) hG_meas,
            Measure.restrict_apply (hG_meas.preimage (measurable_shift_iterate m)),
            Set.inter_comm],
      hmarkov, ← Measure.map_apply (measurable_pi_apply r) (measurableSet_singleton x),
      Measure.markovChainLaw_map_eval,
      Measure.bind_apply (measurableSet_singleton x) (Kernel.aemeasurable _),
      lintegral_map (Kernel.measurable_coe _ (measurableSet_singleton x)) (measurable_pi_apply m)]
    have hcongr : ∀ ω ∈ FirstHit m y.1,
        (latticeWalk d ^ r) (ω m) {x} = (latticeWalk d ^ r) 0 {x - y.1} := fun ω hω ↦ by
      rw [hω.1]
      have htr := latticeWalk_pow_add_right d r 0 (x - y.1) y.1
      simpa [zero_add, sub_add_cancel] using htr
    rw [setLIntegral_congr_fun (hFH_meas m y.1) hcongr, setLIntegral_const, mul_comm]
  rw [halfSpaceGreenENN_def]
  calc ∑' ℓ : ℕ, P0 {ω | ω ℓ = x ∧ (ℓ : ℕ∞) < halfSpaceExitTime d 0 ω}
      ≤ ∑' ℓ : ℕ, ∑ m ∈ Finset.range (ℓ + 1),
          ∑' y : {z : Fin d → ℤ // z 0 = (k : ℤ)},
            P0 (FirstHit m y.1) * (latticeWalk d ^ (ℓ - m)) 0 {x - y.1} :=
        tsum_le_tsum hstep_bound
    _ = ∑' p : ℕ × {z : Fin d → ℤ // z 0 = (k : ℤ)},
          P0 (FirstHit p.1 p.2.1) * ∑' r : ℕ, (latticeWalk d ^ r) 0 {x - p.2.1} := by
        have hswap : ∀ ℓ : ℕ,
            (∑ m ∈ Finset.range (ℓ + 1),
              ∑' y : {z : Fin d → ℤ // z 0 = (k : ℤ)},
                P0 (FirstHit m y.1) * (latticeWalk d ^ (ℓ - m)) 0 {x - y.1}) =
              ∑' m : ℕ, if m ≤ ℓ then
                ∑' y : {z : Fin d → ℤ // z 0 = (k : ℤ)},
                  P0 (FirstHit m y.1) * (latticeWalk d ^ (ℓ - m)) 0 {x - y.1}
              else 0 := fun ℓ ↦ by
          rw [tsum_eq_sum (s := Finset.range (ℓ + 1))]
          · exact Finset.sum_congr rfl fun m hm ↦ by
              simp [Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)]
          · intro m hm; simp only [Finset.mem_range, Nat.lt_succ_iff] at hm; simp [hm]
        simp_rw [hswap]
        rw [tsum_comm, tsum_prod']
        refine tsum_congr fun m ↦ ?_
        have hshift :
            (∑' ℓ : ℕ, if m ≤ ℓ then
              ∑' y : {z : Fin d → ℤ // z 0 = (k : ℤ)},
                P0 (FirstHit m y.1) * (latticeWalk d ^ (ℓ - m)) 0 {x - y.1}
            else 0) =
            ∑' r : ℕ, ∑' y : {z : Fin d → ℤ // z 0 = (k : ℤ)},
              P0 (FirstHit m y.1) * (latticeWalk d ^ r) 0 {x - y.1} := by
          have hinj : Function.Injective (fun r : ℕ ↦ m + r) := add_right_injective m
          rw [← hinj.tsum_eq]
          · refine tsum_congr fun r ↦ ?_
            simp [Nat.le_add_right m r]
          · intro ℓ hℓ
            by_cases hle : m ≤ ℓ
            · exact ⟨ℓ - m, Nat.add_sub_of_le hle⟩
            · exfalso
              simp only [Function.mem_support, ite_eq_right hle, ne_eq, not_true_eq_false] at hℓ
        rw [hshift, tsum_comm]
        refine tsum_congr fun y ↦ ?_
        rw [ENNReal.tsum_mul_left]
    _ ≤ ∑' p : ℕ × {z : Fin d → ℤ // z 0 = (k : ℤ)}, P0 (FirstHit p.1 p.2.1) * M :=
        tsum_le_tsum fun p ↦
          mul_le_mul_right (le_iSup (fun y : {z : Fin d → ℤ // z 0 = (k : ℤ)} ↦
            ∑' r : ℕ, (latticeWalk d ^ r) 0 {x - y.1}) p.2) _
    _ = (∑' p : ℕ × {z : Fin d → ℤ // z 0 = (k : ℤ)}, P0 (FirstHit p.1 p.2.1)) * M :=
        ENNReal.tsum_mul_right
    _ ≤ (latticeWalk d).ennrealHitBeforeProb B C 0 * M :=
        mul_le_mul_left hsum_FH_le M

/-- **Half-space Green function decay estimate from the origin**: for every `3 ≤ d`, there exists
`C > 0` depending only on `d` such that for all `x ∈ ℍ_0`,
`halfSpaceGreen d 0 0 x ≤ C / (max 1 (x 0).natAbs : ℝ) ^ (d - 1)`. -/
theorem exists_halfSpaceGreen_zero_le {d : ℕ} [NeZero d] (hd : 3 ≤ d) :
    ∃ C > 0, ∀ x ∈ latticeHalfSpace d 0,
      halfSpaceGreen d 0 0 x ≤ C / (max 1 (x 0).natAbs : ℝ) ^ (d - 1) := by
  obtain ⟨C₁, hC₁, hG₁⟩ := exists_latticeGreen_le_div_pow hd
  let C : ℝ := C₁ * max (10 ^ (d - 1)) (2 ^ (d - 1))
  have hC_pos : 0 < C := by dsimp [C]; positivity
  refine ⟨C, hC_pos, fun x hx ↦ ?_⟩
  have hx0_nn : 0 ≤ x 0 := by simpa using hx
  by_cases hx10 : x 0 ≤ 10
  · have hmax_le10 : (max 1 (x 0).natAbs : ℝ) ≤ 10 := by
      have : (x 0).natAbs ≤ 10 := by omega
      exact_mod_cast max_le (by norm_num) this
    have hmax_pos : (0 : ℝ) < (max 1 (x 0).natAbs : ℝ) := by
      have : (1 : ℝ) ≤ (max 1 (x 0).natAbs : ℝ) := by
        exact_mod_cast le_max_left 1 (x 0).natAbs
      linarith
    have hpow_le : (max 1 (x 0).natAbs : ℝ) ^ (d - 1) ≤ (10 : ℝ) ^ (d - 1) :=
      pow_le_pow_left₀ hmax_pos.le hmax_le10 (d - 1)
    have hle_G : halfSpaceGreen d 0 0 x ≤ C₁ := by
      calc halfSpaceGreen d 0 0 x
          ≤ latticeGreen d (x - 0) := halfSpaceGreen_le_latticeGreen hd 0 0 x
        _ = latticeGreen d x := by rw [sub_zero]
        _ ≤ C₁ / (max 1 (intLInfNorm x) : ℝ) ^ (d - 2) := hG₁ x
        _ ≤ C₁ / 1 := by
            refine div_le_div_of_nonneg_left hC₁.le zero_lt_one ?_
            exact one_le_pow₀ (by exact_mod_cast le_max_left 1 (intLInfNorm x))
        _ = C₁ := div_one C₁
    have hC1_le : C₁ ≤ C / (max 1 (x 0).natAbs : ℝ) ^ (d - 1) := by
      rw [le_div_iff₀ (pow_pos hmax_pos (d - 1))]
      calc C₁ * (max 1 (x 0).natAbs : ℝ) ^ (d - 1)
          ≤ C₁ * (10 : ℝ) ^ (d - 1) := mul_le_mul_of_nonneg_left hpow_le hC₁.le
        _ ≤ C := mul_le_mul_of_nonneg_left (le_max_left _ _) hC₁.le
    exact hle_G.trans hC1_le
  · push Not at hx10
    let m : ℕ := (x 0).natAbs
    have hm10 : 10 < m := by dsimp [m]; omega
    let k : ℕ := m / 2
    have hk_ge1 : 1 ≤ k := by dsimp [k]; omega
    have hxk : (k : ℤ) ≤ x 0 := by dsimp [k, m]; omega
    have hmax_eq : (max 1 (x 0).natAbs : ℝ) = (m : ℝ) := by
      have : max 1 (x 0).natAbs = m := max_eq_right (by omega)
      exact_mod_cast this
    have hmain := card_first_hit_words_mul_le d k x hxk hk_ge1
    have hsup_le :
        (⨆ (y : {z : Fin d → ℤ // z 0 = (k : ℤ)}), ∑' r : ℕ, (latticeWalk d ^ r) 0 {x - y.1}) ≤
          ENNReal.ofReal (C₁ / ((m - k : ℕ) : ℝ) ^ (d - 2)) := by
      refine iSup_le fun y ↦ ?_
      have hof : (∑' r : ℕ, (latticeWalk d ^ r) 0 {x - y.1}) =
          ENNReal.ofReal (latticeGreen d (x - y.1)) := by
        rw [latticeGreen_def,
          ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ measureReal_nonneg)
            (summable_latticeWalk_pow_real hd (x - y.1))]
        exact tsum_congr fun r ↦ by
          rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
      rw [hof]
      refine ENNReal.ofReal_le_ofReal ?_
      have hdist : m - k ≤ intLInfNorm (x - y.1) := by
        have h0 := natAbs_le_intLInfNorm (x - y.1) 0
        have hdiff : (x - y.1) 0 = x 0 - (k : ℤ) := by simp [y.2]
        have hnat : ((x - y.1) 0).natAbs = m - k := by rw [hdiff]; dsimp [m, k]; omega
        omega
      have hmk_pos : 0 < m - k := by dsimp [k]; omega
      have hmax_ge : ((m - k : ℕ) : ℝ) ≤ (max 1 (intLInfNorm (x - y.1)) : ℝ) := by
        exact_mod_cast hdist.trans (le_max_right 1 _)
      calc latticeGreen d (x - y.1)
          ≤ C₁ / (max 1 (intLInfNorm (x - y.1)) : ℝ) ^ (d - 2) := hG₁ (x - y.1)
        _ ≤ C₁ / ((m - k : ℕ) : ℝ) ^ (d - 2) :=
            div_le_div_of_nonneg_left hC₁.le (pow_pos (Nat.cast_pos.mpr hmk_pos) (d - 2))
              (pow_le_pow_left₀ (Nat.cast_nonneg _) hmax_ge (d - 2))
    have hgr : (latticeWalk d).ennrealHitBeforeProb
        {z : Fin d → ℤ | (k : ℤ) ≤ z 0} {z : Fin d → ℤ | z 0 < 0} (0 : Fin d → ℤ) =
        ENNReal.ofReal (1 / ((k : ℝ) + 1)) := by
      rw [(latticeWalk d).ennrealHitBeforeProb_eq_ofReal_hitBeforeProb,
        latticeWalk_gamblerRuin_zero d k]
    have henn_le : halfSpaceGreenENN d 0 0 x ≤
        ENNReal.ofReal ((1 / ((k : ℝ) + 1)) * (C₁ / ((m - k : ℕ) : ℝ) ^ (d - 2))) := by
      rw [ENNReal.ofReal_mul (by positivity), ← hgr]
      exact hmain.trans (mul_le_mul_right hsup_le _)
    have hreal_le : halfSpaceGreen d 0 0 x ≤
        (1 / ((k : ℝ) + 1)) * (C₁ / ((m - k : ℕ) : ℝ) ^ (d - 2)) := by
      rw [halfSpaceGreen_def]
      exact ENNReal.toReal_le_of_le_ofReal (by positivity) henn_le
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
    have hm_le_2k1 : (m : ℝ) ≤ 2 * ((k : ℝ) + 1) := by
      have : m ≤ 2 * (k + 1) := by dsimp [k]; omega
      exact_mod_cast this
    have hm_le_2mk : (m : ℝ) ≤ 2 * ((m - k : ℕ) : ℝ) := by
      have : m ≤ 2 * (m - k) := by dsimp [k]; omega
      exact_mod_cast this
    have hinv_k : 1 / ((k : ℝ) + 1) ≤ 2 / (m : ℝ) := by
      rw [div_le_div_iff₀ (by positivity) hm_pos]; linarith
    have hpow_mk : (m : ℝ) ^ (d - 2) ≤ (2 : ℝ) ^ (d - 2) * ((m - k : ℕ) : ℝ) ^ (d - 2) := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ hm_pos.le hm_le_2mk (d - 2)
    have hmk_pos_r : (0 : ℝ) < ((m - k : ℕ) : ℝ) := Nat.cast_pos.mpr (by dsimp [k]; omega)
    have hdiv_mk : C₁ / ((m - k : ℕ) : ℝ) ^ (d - 2) ≤
        C₁ * (2 : ℝ) ^ (d - 2) / (m : ℝ) ^ (d - 2) := by
      rw [div_le_div_iff₀ (pow_pos hmk_pos_r (d - 2)) (pow_pos hm_pos (d - 2))]
      nlinarith [hpow_mk]
    rw [hmax_eq]
    calc halfSpaceGreen d 0 0 x
        ≤ (1 / ((k : ℝ) + 1)) * (C₁ / ((m - k : ℕ) : ℝ) ^ (d - 2)) := hreal_le
      _ ≤ (2 / (m : ℝ)) * (C₁ * (2 : ℝ) ^ (d - 2) / (m : ℝ) ^ (d - 2)) :=
          mul_le_mul hinv_k hdiv_mk (by positivity) (by positivity)
      _ = (C₁ * (2 : ℝ) ^ (d - 1)) / (m : ℝ) ^ (d - 1) := by
          have hd1 : d - 1 = (d - 2) + 1 := by omega
          rw [hd1, pow_succ, pow_succ]
          field_simp [hm_pos.ne']
      _ ≤ C / (m : ℝ) ^ (d - 1) :=
          div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left (le_max_right _ _) hC₁.le) (by positivity)

/-- **Half-space boundary Green function decay estimate**: for every `3 ≤ d`, there exists `C > 0`
depending only on `d` such that for all `n : ℕ` and all boundary points `x : Fin d → ℤ` with
`x 0 = -(n : ℤ)`, `halfSpaceGreen d n 0 x ≤ C / (max 1 n : ℝ) ^ (d - 1)`. -/
theorem exists_halfSpaceGreen_boundary_le {d : ℕ} [NeZero d] (hd : 3 ≤ d) :
    ∃ C > 0, ∀ n : ℕ, ∀ x : Fin d → ℤ, x 0 = -(n : ℤ) →
      halfSpaceGreen d n 0 x ≤ C / (max 1 n : ℝ) ^ (d - 1) := by
  obtain ⟨C, hC, hbound⟩ := exists_halfSpaceGreen_zero_le hd
  refine ⟨C, hC, fun n x hx ↦ ?_⟩
  let e : Fin d → ℤ := Pi.single (0 : Fin d) (n : ℤ)
  let z : Fin d → ℤ := -(x + e)
  have hz0 : z 0 = 0 := by
    simp only [z, e, Pi.neg_apply, Pi.add_apply, Pi.single_eq_same, hx]; omega
  let y : Fin d → ℤ := e + z
  have hy_mem : y ∈ latticeHalfSpace d 0 := by
    simp [y, e, hz0]
  have hy0 : (y 0).natAbs = n := by
    simp [y, e, hz0]
  have heq : halfSpaceGreen d n 0 x = halfSpaceGreen d 0 0 y := by
    have h1 := halfSpaceGreen_shift d n 0 x
    have h2 := halfSpaceGreen_symm d 0 (0 + e) (x + e)
    have h3 := halfSpaceGreen_add_hyperplane 0 (x + e) (0 + e) z hz0
    have hxze : x + e + z = 0 := add_neg_cancel (x + e)
    have h0ze : 0 + e + z = y := by rw [zero_add]
    rw [h1, h2, ← h3, hxze, h0ze]
  rw [heq, ← hy0]
  exact hbound y hy_mem

end HalfSpaceDecay

/-! ### Concrete Non-Vacuity Witnesses -/

section Witnesses
/-- Concrete `d = 3` positive witness: `1 ≤ halfSpaceGreen 3 0 0 0`. -/
theorem one_le_halfSpaceGreen_three_zero : 1 ≤ halfSpaceGreen 3 0 0 0 := by
  have h0 : (1 : ℝ≥0∞) ≤ halfSpaceGreenENN 3 0 0 0 := by
    rw [halfSpaceGreenENN_def]
    refine le_trans ?_ (le_tsum (fun ℓ : ℕ ↦
      markovChainLaw (Measure.dirac (0 : Fin 3 → ℤ)) (latticeWalk 3)
        {ω | ω ℓ = 0 ∧ (ℓ : ℕ∞) < halfSpaceExitTime 3 0 ω}) 0)
    have hset : ({ω : ℕ → Fin 3 → ℤ |
        ω 0 = 0 ∧ ((0 : ℕ) : ℕ∞) < halfSpaceExitTime 3 0 ω} : Set _) =ᵐ[
          markovChainLaw (Measure.dirac (0 : Fin 3 → ℤ)) (latticeWalk 3)] Set.univ := by
      filter_upwards [markovChainLaw_dirac_ae_apply_zero (latticeWalk 3) (0 : Fin 3 → ℤ)]
        with ω hω
      refine ⟨fun _ ↦ Set.mem_univ _, fun _ ↦ ⟨hω, ?_⟩⟩
      rw [lt_halfSpaceExitTime_iff]
      intro k hk
      have hk0 : k = 0 := Nat.le_zero.mp hk
      subst hk0; simp [hω]
    rw [measure_congr hset, measure_univ]
  rw [halfSpaceGreen_def]
  exact ENNReal.toReal_mono (halfSpaceGreenENN_ne_top (by omega) 0 0 0) h0

/-- Concrete `d = 3` negative witness: `halfSpaceGreen 3 0 0 (fun _ ↦ -1) = 0`. -/
theorem halfSpaceGreen_three_zero_neg_one :
    halfSpaceGreen 3 0 0 (fun _ ↦ -1) = 0 :=
  halfSpaceGreen_eq_zero_of_notMem (Or.inr (by simp))

end Witnesses

end ProbabilityTheory
