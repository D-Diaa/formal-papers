module

public import PaperLib.Probability.BrownianMotion.BrownianExcursion.LukasiewiczCycle
public import PaperLib.Probability.FunctionalLimit.BrokenLine

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Stirling

/-!
# Dyck Excursions, Exact Reflection Counts, and Uniform De Moivre–Laplace Local CLT

This module establishes the discrete-combinatorial and local-limit foundations for the functional
invariance principle of uniform Łukasiewicz Dyck excursions:

1. **Normalized Dyck excursions (`dyckExcursion`, `uniformDyckMeasure`)**:
   linear interpolation of the first `2 * n` steps of a word `w : Fin (2 * n + 1) → Bool`,
   scaled by `1 / √(2 * n)`, together with node evaluation and `1 / √(2 * n)` interpolation error.
2. **Exact nonnegative-walk reflection counts (`nonnegWalks`, `card_nonnegWalks`)**:
   applying `TauCeti.Probability.reflectMaxEndpointEquiv` to negated walks yields
   `(nonnegWalks L a b).card = L.choose ((L + b - a) / 2) - L.choose ((L + a + b + 2) / 2)`,
   the exact ballot identity
   `((nonnegWalks L 0 b).card : ℝ) = (L.choose ((L + b) / 2) : ℝ) * (b + 1) / ((L + b) / 2 + 1)`,
   time-reversal symmetry `(nonnegWalks L a 0).card = (nonnegWalks L 0 a).card`, and the exact
   product formula `card_lukasiewiczWords_eval_eq` for finite-dimensional counts on
   `lukasiewiczWords n`.
3. **Uniform De Moivre–Laplace local CLT (`uniform_deMoivre_laplace`)**:
   an exact Stirling + binary-entropy representation gives uniform convergence of
   `√L * (L.choose k / 2 ^ L)` to `√(2 / π) * exp (-(2 * k - L)^2 / (2 * L))` on
   `|2 * k - L| ≤ M * √L`, together with `tendsto_catalan_scaled`.

## Main declarations

* `ProbabilityTheory.dyckExcursion`, `ProbabilityTheory.uniformDyckMeasure`,
  `ProbabilityTheory.coe_uniformDyckMeasure`, `ProbabilityTheory.integral_uniformDyckMeasure`,
  `ProbabilityTheory.dyckExcursion_zero_eval`, `ProbabilityTheory.dyckExcursion_node_eval`,
  `ProbabilityTheory.abs_dyckExcursion_sub_walk_le`.
* `ProbabilityTheory.nonnegWalks`, `ProbabilityTheory.card_nonnegWalks`,
  `ProbabilityTheory.card_nonnegWalks_zero_left_real`,
  `ProbabilityTheory.card_nonnegWalks_zero_right`,
  `ProbabilityTheory.card_lukasiewiczWords_eval_eq`.
* `ProbabilityTheory.uniform_deMoivre_laplace`, `ProbabilityTheory.tendsto_catalan_scaled`.

## References

* W. Feller, *An Introduction to Probability Theory and Its Applications*, Vol. I, 3rd ed.,
  John Wiley & Sons, New York, 1968, Chapter III, §2, and Chapter VII, §3.
* D. Aldous, *The Continuum Random Tree. III*, Ann. Probab. 21 (1993), 248–289,
  DOI:10.1214/aop/1176989404.
* L. Takács, *A Bernoulli excursion and its various applications*, Adv. Appl. Probab. 23 (1991),
  557–585, DOI:10.1017/s0001867800023739.

## Tags

Dyck path, reflection principle, ballot theorem, De Moivre–Laplace, local central limit theorem
-/

public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal NNReal Nat Real Topology

namespace PaperLib.BrownianExcursion

/-! ### 1. Normalized Dyck Excursions and Uniform Dyck Measure -/

/-- Step sequence of a binary word `w : Fin (2 * n + 1) → Bool` padded by `0` after step `2 * n`,
scaled by `(√(2 * n))⁻¹`. -/
def dyckStepSeq (n : ℕ) (w : Fin (2 * n + 1) → Bool) (k : ℕ) : ℝ :=
  if h : k < 2 * n then
    (Real.sqrt (2 * (n : ℝ)))⁻¹ * (binaryStep (w ⟨k, by omega⟩) : ℝ)
  else 0

/-- Definitional expansion of `dyckStepSeq`. -/
theorem dyckStepSeq_def (n : ℕ) (w : Fin (2 * n + 1) → Bool) (k : ℕ) :
    dyckStepSeq n w k =
      if h : k < 2 * n then
        (Real.sqrt (2 * (n : ℝ)))⁻¹ * (binaryStep (w ⟨k, by omega⟩) : ℝ)
      else 0 := by rfl

/-- Normalized continuous polygonal Dyck excursion associated to `w : Fin (2 * n + 1) → Bool`
in `C(unitInterval, ℝ)`. At `n = 0`, it is identically `0`. -/
def dyckExcursion (n : ℕ) (w : Fin (2 * n + 1) → Bool) : C(unitInterval, ℝ) :=
  brokenLine (2 * n) (dyckStepSeq n w)

/-- Definitional expansion of `dyckExcursion`. -/
theorem dyckExcursion_def (n : ℕ) (w : Fin (2 * n + 1) → Bool) :
    dyckExcursion n w = brokenLine (2 * n) (dyckStepSeq n w) := by rfl

@[simp]
theorem dyckExcursion_apply_zero (n : ℕ) (w : Fin (2 * n + 1) → Bool) :
    dyckExcursion n w 0 = 0 := by
  rw [dyckExcursion_def, brokenLine_apply_zero]

theorem sum_range_dyckStepSeq {n : ℕ} (w : Fin (2 * n + 1) → Bool) {k : ℕ} (hk : k ≤ 2 * n) :
    ∑ j ∈ Finset.range k, dyckStepSeq n w j =
      (binaryWalkPos 0 w k : ℝ) / Real.sqrt (2 * (n : ℝ)) := by
  induction k with
  | zero => simp [binaryWalkPos_zero]
  | succ k ih =>
    rw [Finset.sum_range_succ, ih (by omega),
      binaryWalkPos_succ_of_lt 0 w (by omega : k < 2 * n + 1), Int.cast_add, add_div]
    congr 1
    rw [dyckStepSeq_def, dite_eq_left (by omega : k < 2 * n)]
    ring

theorem dyckExcursion_node_eval {n k : ℕ} (hn : 1 ≤ n) (w : Fin (2 * n + 1) → Bool)
    (hk : k ≤ 2 * n) (hmem : (k : ℝ) / (2 * n : ℕ) ∈ Set.Icc (0 : ℝ) 1) :
    dyckExcursion n w ⟨(k : ℝ) / (2 * n : ℕ), hmem⟩ =
      (binaryWalkPos 0 w k : ℝ) / Real.sqrt (2 * (n : ℝ)) := by
  rw [dyckExcursion_def, brokenLine_node (by omega : 1 ≤ 2 * n), sum_range_dyckStepSeq w hk]

/-- Interpolation bound between `dyckExcursion n w s` and the lattice value at `⌊2 * n * s⌋₊`. -/
theorem abs_dyckExcursion_sub_walk_le {n : ℕ} (_hn : 1 ≤ n) (w : Fin (2 * n + 1) → Bool)
    (s : unitInterval) :
    |dyckExcursion n w s -
        (binaryWalkPos 0 w ⌊(2 * (n : ℝ)) * (s : ℝ)⌋₊ : ℝ) / Real.sqrt (2 * (n : ℝ))| ≤
      1 / Real.sqrt (2 * (n : ℝ)) := by
  have hk_le : ⌊((2 * n : ℕ) : ℝ) * (s : ℝ)⌋₊ ≤ 2 * n := by
    rw [← Nat.cast_le (α := ℝ)]
    have hnn : 0 ≤ ((2 * n : ℕ) : ℝ) * (s : ℝ) := mul_nonneg (Nat.cast_nonneg _) s.property.left
    calc (⌊((2 * n : ℕ) : ℝ) * (s : ℝ)⌋₊ : ℝ)
        ≤ ((2 * n : ℕ) : ℝ) * (s : ℝ) := Nat.floor_le hnn
      _ ≤ ((2 * n : ℕ) : ℝ) * 1 :=
          mul_le_mul_of_nonneg_left s.property.right (Nat.cast_nonneg _)
      _ = ((2 * n : ℕ) : ℝ) := mul_one _
  have hcast : ((2 * n : ℕ) : ℝ) = 2 * (n : ℝ) := by push_cast; ring
  have hk_le' : ⌊(2 * (n : ℝ)) * (s : ℝ)⌋₊ ≤ 2 * n := by rwa [← hcast]
  have hnorm := norm_brokenLine_sub_sum_range_le (2 * n) (dyckStepSeq n w) s
  rw [← dyckExcursion_def, hcast, sum_range_dyckStepSeq w hk_le', Real.norm_eq_abs,
    Real.norm_eq_abs] at hnorm
  refine hnorm.trans ?_
  rw [dyckStepSeq_def]
  split_ifs with hlt
  · rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)),
      show |(binaryStep (w ⟨_, _⟩) : ℝ)| = 1 by
        have habs := abs_binaryStep (w ⟨⌊2 * (n : ℝ) * (s : ℝ)⌋₊, by omega⟩)
        exact_mod_cast habs,
      mul_one, one_div]
  · rw [abs_zero]
    positivity

private lemma finset_sum_dirac_univ {β : Type*} (s : Finset β) (f : β → C(unitInterval, ℝ)) :
    (∑ x ∈ s, (Measure.dirac (f x) : Measure C(unitInterval, ℝ))) Set.univ = s.card := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s _ ih =>
    simp [Finset.sum_cons, ih, add_comm]

private lemma integrable_finset_sum_dirac_dyck {β : Type*} (s : Finset β)
    (f : β → C(unitInterval, ℝ)) (F : C(unitInterval, ℝ) → ℝ) :
    Integrable F (∑ x ∈ s, (Measure.dirac (f x) : Measure C(unitInterval, ℝ))) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s _ ih =>
    rw [Finset.sum_cons]
    exact (integrable_dirac (by simp)).add_measure ih

private lemma integral_finset_sum_dirac_dyck {β : Type*} (s : Finset β)
    (f : β → C(unitInterval, ℝ)) (F : C(unitInterval, ℝ) → ℝ) :
    (∫ x, F x ∂∑ t ∈ s, (Measure.dirac (f t) : Measure C(unitInterval, ℝ))) =
      ∑ t ∈ s, F (f t) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s _ ih =>
    rw [Finset.sum_cons, Finset.sum_cons,
      integral_add_measure (integrable_dirac (by simp)) (integrable_finset_sum_dirac_dyck s f F),
      integral_dirac, ih]

private lemma isProbabilityMeasure_uniformDyckSum (n : ℕ) :
    IsProbabilityMeasure
      ((catalan n : ℝ≥0∞)⁻¹ •
        ∑ w ∈ lukasiewiczWords n,
          (Measure.dirac (dyckExcursion n w) : Measure C(unitInterval, ℝ))) := by
  constructor
  rw [smul_apply, finset_sum_dirac_univ, card_lukasiewiczWords, smul_eq_mul]
  have hpos : 0 < catalan n := by
    have h := succ_mul_catalan_eq_centralBinom n
    exact Nat.pos_of_mul_pos_left (h ▸ Nat.centralBinom_pos n)
  exact ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr hpos.ne') (ENNReal.natCast_ne_top _)

/-- Uniform probability measure on `C(unitInterval, ℝ)` induced by `dyckExcursion n` on
`lukasiewiczWords n`. -/
def uniformDyckMeasure (n : ℕ) : ProbabilityMeasure C(unitInterval, ℝ) :=
  ⟨(catalan n : ℝ≥0∞)⁻¹ •
      ∑ w ∈ lukasiewiczWords n, Measure.dirac (dyckExcursion n w),
    isProbabilityMeasure_uniformDyckSum n⟩

/-- Coercion of `uniformDyckMeasure n` to `Measure C(unitInterval, ℝ)`. -/
@[simp]
theorem coe_uniformDyckMeasure (n : ℕ) :
    (uniformDyckMeasure n : Measure C(unitInterval, ℝ)) =
      (catalan n : ℝ≥0∞)⁻¹ •
        ∑ w ∈ lukasiewiczWords n, Measure.dirac (dyckExcursion n w) := by rfl

/-- Exact finite-average formula for integration against `uniformDyckMeasure n`. -/
theorem integral_uniformDyckMeasure (n : ℕ) (F : C(unitInterval, ℝ) → ℝ) :
    ∫ e : C(unitInterval, ℝ), F e ∂(uniformDyckMeasure n : Measure C(unitInterval, ℝ)) =
      (catalan n : ℝ)⁻¹ * ∑ w ∈ lukasiewiczWords n, F (dyckExcursion n w) := by
  rw [coe_uniformDyckMeasure, integral_smul_measure, integral_finset_sum_dirac_dyck,
    ENNReal.toReal_inv, ENNReal.toReal_natCast, smul_eq_mul]

/-! ### 2. Exact Reflection Principle and Finite-Dimensional Counts -/

/-- Binary words of length `L` starting at `a : ℕ`, remaining `≥ 0` at every step `0 ≤ k ≤ L`,
and terminating at `b : ℕ`. -/
def nonnegWalks (L a b : ℕ) : Finset (Fin L → Bool) :=
  Finset.univ.filter fun ε ↦
    binaryWalkPos (a : ℤ) ε L = (b : ℤ) ∧ ∀ k ≤ L, 0 ≤ binaryWalkPos (a : ℤ) ε k

theorem mem_nonnegWalks {L a b : ℕ} {ε : Fin L → Bool} :
    ε ∈ nonnegWalks L a b ↔
      binaryWalkPos (a : ℤ) ε L = (b : ℤ) ∧ ∀ k ≤ L, 0 ≤ binaryWalkPos (a : ℤ) ε k := by
  simp [nonnegWalks]

private lemma binaryWalkPos_le_length {L : ℕ} (ε : Fin L → Bool) :
    ∀ k ≤ L, binaryWalkPos 0 ε k ≤ (k : ℤ) := by
  intro k hk
  induction k with
  | zero => simp [binaryWalkPos_zero]
  | succ k ih =>
    rw [binaryWalkPos_succ_of_lt 0 ε (by omega : k < L)]
    have hstep : binaryStep (ε ⟨k, by omega⟩) ≤ 1 := by
      cases ε ⟨k, by omega⟩ <;> simp [binaryStep_def]
    have := ih (by omega)
    omega

private lemma card_filter_binaryWalkPos_eq_choose (L : ℕ) (z : ℤ)
    (hge : -(L : ℤ) ≤ z) (hpar : (L : ℤ) + z ≡ 0 [ZMOD 2]) :
    (Finset.univ.filter fun ε : Fin L → Bool ↦ binaryWalkPos 0 ε L = z).card =
      L.choose ((L : ℤ) + z).toNat.div2 := by
  have hnn : 0 ≤ (L : ℤ) + z := by omega
  have hdiv : 2 ∣ (L : ℤ) + z := Int.dvd_of_emod_eq_zero (by simpa [Int.ModEq] using hpar)
  rcases hdiv with ⟨q, hq⟩
  have hq_nn : 0 ≤ q := by omega
  set u : ℕ := q.toNat
  have hu_cast : (u : ℤ) = q := Int.toNat_of_nonneg hq_nn
  have hdiv2 : ((L : ℤ) + z).toNat.div2 = u := by
    rw [Nat.div2_val, hq]
    have htoNat : (2 * q).toNat = 2 * u := by omega
    omega
  rw [hdiv2]
  have hz_eq : z = 2 * (u : ℤ) - (L : ℤ) := by omega
  simpa only [hz_eq] using card_filter_binaryWalkPos_end_eq L u

/-- **Exact reflection principle count for nonnegative `±1` walks**:
for `a, b, L : ℕ` with `a ≤ L + b`, `b ≤ L + a`, and `((L : ℤ) + b - a) % 2 = 0`,
`(nonnegWalks L a b).card = L.choose ((L + b - a) / 2) - L.choose ((L + a + b + 2) / 2)`. -/
theorem card_nonnegWalks {L a b : ℕ} (hab : a ≤ L + b) (hba : b ≤ L + a)
    (hpar : ((L : ℤ) + (b : ℤ) - (a : ℤ)) % 2 = 0) :
    (nonnegWalks L a b).card =
      L.choose ((L + b - a) / 2) - L.choose ((L + a + b + 2) / 2) := by
  let All : Finset (Fin L → Bool) :=
    Finset.univ.filter fun ε ↦ binaryWalkPos (a : ℤ) ε L = (b : ℤ)
  let Bad : Finset (Fin L → Bool) :=
    All.filter fun ε ↦ ∃ k ≤ L, binaryWalkPos (a : ℤ) ε k ≤ -1
  have hdisj : Disjoint (nonnegWalks L a b) Bad := by
    rw [Finset.disjoint_left]
    intro ε hgood hbad
    have hg := (mem_nonnegWalks.mp hgood).right
    obtain ⟨k, hk, hneg⟩ := (Finset.mem_filter.mp hbad).right
    have := hg k hk
    omega
  have hunion : nonnegWalks L a b ∪ Bad = All := by
    ext ε
    simp only [Finset.mem_union, mem_nonnegWalks, Bad, All, Finset.mem_filter, Finset.mem_univ,
      true_and]
    constructor
    · rintro (⟨hend, _⟩ | ⟨hend, _⟩) <;> exact hend
    · intro hend
      by_cases hall : ∀ k ≤ L, 0 ≤ binaryWalkPos (a : ℤ) ε k
      · exact Or.inl ⟨hend, hall⟩
      · push Not at hall
        rcases hall with ⟨k, hk, hlt⟩
        exact Or.inr ⟨hend, ⟨k, hk, by omega⟩⟩
  have hsum_card : (nonnegWalks L a b).card + Bad.card = All.card := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  have hAll_card : All.card = L.choose ((L + b - a) / 2) := by
    have hfilt : All = Finset.univ.filter fun ε : Fin L → Bool ↦
        binaryWalkPos 0 ε L = (b : ℤ) - (a : ℤ) := by
      ext ε
      simp only [All, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [binaryWalkPos_eq_add_zero]
      omega
    rw [hfilt]
    have h1 := card_filter_binaryWalkPos_eq_choose L ((b : ℤ) - (a : ℤ)) (by omega)
      (by
        change ((L : ℤ) + ((b : ℤ) - (a : ℤ))) % 2 = 0 % 2
        simpa [add_sub_assoc] using hpar)
    rw [h1, Nat.div2_val]
    congr 1
    omega
  have hBad_card : Bad.card = L.choose ((L + a + b + 2) / 2) := by
    -- Biject `Bad` via step negation + `reflectMaxEndpointEquiv` with `{η | S_L(η) = a + b + 2}`
    let Target : Finset (Fin L → Bool) :=
      Finset.univ.filter fun η ↦ binaryWalkPos 0 η L = (a : ℤ) + (b : ℤ) + 2
    have hneg_equiv :
        {ε : Fin L → Bool // ε ∈ Bad} ≃
          {ε : Fin L → Bool //
            (∃ k ≤ L, (1 : ℤ) ≤ binaryWalkPos (-(a : ℤ)) ε k) ∧
              binaryWalkPos (-(a : ℤ)) ε L = -(b : ℤ)} :=
      { toFun := fun ε ↦ ⟨fun i ↦ !ε.val i, by
          have hmem := Finset.mem_filter.mp ε.property
          have hend : binaryWalkPos (a : ℤ) ε.val L = (b : ℤ) :=
            (Finset.mem_filter.mp hmem.left).right
          obtain ⟨k, hk, hneg⟩ := hmem.right
          refine ⟨⟨k, hk, ?_⟩, ?_⟩
          · have hbn := binaryWalkPos_neg (a : ℤ) ε.val k
            omega
          · have hbn := binaryWalkPos_neg (a : ℤ) ε.val L
            omega⟩
        invFun := fun η ↦ ⟨fun i ↦ !η.val i, by
          simp only [Bad, All, Finset.mem_filter, Finset.mem_univ, true_and]
          obtain ⟨⟨k, hk, hge⟩, hend⟩ := η.property
          refine ⟨?_, ⟨k, hk, ?_⟩⟩
          · have hbn := binaryWalkPos_neg (-(a : ℤ)) η.val L
            rw [neg_neg] at hbn
            omega
          · have hbn := binaryWalkPos_neg (-(a : ℤ)) η.val k
            rw [neg_neg] at hbn
            omega⟩
        left_inv := fun ε ↦ Subtype.ext (by funext i; simp)
        right_inv := fun η ↦ Subtype.ext (by funext i; simp) }
    have hrefl := reflectMaxEndpointEquiv (n := L) (x := -(a : ℤ)) (a := (1 : ℤ))
      (y := -(b : ℤ)) (by omega) (by omega)
    have htarget_equiv :
        {η : Fin L → Bool // binaryWalkPos (-(a : ℤ)) η L = 2 * (1 : ℤ) - -(b : ℤ)} ≃
          {η : Fin L → Bool // η ∈ Target} :=
      { toFun := fun η ↦ ⟨η.val, by
          simp only [Target, Finset.mem_filter, Finset.mem_univ, true_and]
          have := η.property
          rw [binaryWalkPos_eq_add_zero] at this
          omega⟩
        invFun := fun η ↦ ⟨η.val, by
          have := (Finset.mem_filter.mp η.property).right
          rw [binaryWalkPos_eq_add_zero]
          omega⟩
        left_inv := fun _ ↦ Subtype.ext rfl
        right_inv := fun _ ↦ Subtype.ext rfl }
    have hcard_eq : Bad.card = Target.card := by
      have hc := Fintype.card_congr ((hneg_equiv.trans hrefl).trans htarget_equiv)
      simpa only [Fintype.card_coe] using hc
    rw [hcard_eq]
    have h2 := card_filter_binaryWalkPos_eq_choose L ((a : ℤ) + (b : ℤ) + 2) (by omega)
      (by
        change ((L : ℤ) + ((a : ℤ) + (b : ℤ) + 2)) % 2 = 0 % 2
        omega)
    rw [show Target = Finset.univ.filter fun η : Fin L → Bool ↦
          binaryWalkPos 0 η L = (a : ℤ) + (b : ℤ) + 2 from rfl, h2, Nat.div2_val]
    congr 1
    omega
  omega

/-- Exact ballot-ratio formula for nonnegative walks starting at `0` and ending at `b`:
`((nonnegWalks L 0 b).card : ℝ) = (L.choose ((L + b) / 2) : ℝ) * (b + 1) / ((L + b) / 2 + 1)`. -/
theorem card_nonnegWalks_zero_left_real {L b : ℕ} (hb : b ≤ L) (hpar : (L + b) % 2 = 0) :
    ((nonnegWalks L 0 b).card : ℝ) =
      (L.choose ((L + b) / 2) : ℝ) * (((b : ℝ) + 1) / (((L + b) / 2 : ℕ) + 1 : ℝ)) := by
  set k : ℕ := (L + b) / 2
  have hk_eq : 2 * k = L + b := by omega
  have hk_le : k ≤ L := by omega
  have hcard := card_nonnegWalks (L := L) (a := 0) (b := b) (by omega) (by omega) (by omega)
  have h1 : (L + b - 0) / 2 = k := by omega
  have h2 : (L + 0 + b + 2) / 2 = k + 1 := by omega
  rw [h1, h2] at hcard
  have hch_rel : (k + 1) * L.choose (k + 1) = (L - k) * L.choose k := by
    have h := Nat.choose_succ_right_eq L k
    linarith
  have hle_choose : L.choose (k + 1) ≤ L.choose k := by
    have : (k + 1) * L.choose (k + 1) ≤ (k + 1) * L.choose k := by
      rw [hch_rel]
      exact Nat.mul_le_mul_right _ (by omega)
    exact Nat.le_of_mul_le_mul_left this (Nat.succ_pos k)
  rw [hcard, Nat.cast_sub hle_choose]
  have hch_real : ((k : ℝ) + 1) * (L.choose (k + 1) : ℝ) =
      ((L : ℝ) - (k : ℝ)) * (L.choose k : ℝ) := by
    have hcast : ((L - k : ℕ) : ℝ) = (L : ℝ) - (k : ℝ) := Nat.cast_sub hk_le
    have hmul : (((k + 1) * L.choose (k + 1) : ℕ) : ℝ) = (((L - k) * L.choose k : ℕ) : ℝ) :=
      congrArg Nat.cast hch_rel
    push_cast at hmul
    rw [hcast] at hmul
    exact hmul
  have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hsub_eq : (L : ℝ) - (k : ℝ) = (k : ℝ) - (b : ℝ) := by
    have : (2 : ℝ) * (k : ℝ) = (L : ℝ) + (b : ℝ) := by exact_mod_cast hk_eq
    linarith
  have hch_div : (L.choose (k + 1) : ℝ) =
      ((k : ℝ) - (b : ℝ)) / ((k : ℝ) + 1) * (L.choose k : ℝ) := by
    rw [div_mul_eq_mul_div, eq_div_iff hk1_pos.ne', ← hsub_eq]
    linarith [hch_real]
  rw [hch_div]
  field_simp [hk1_pos.ne']
  ring

/-- Reversal symmetry for nonnegative walks:
`(nonnegWalks L a 0).card = (nonnegWalks L 0 a).card`. -/
theorem card_nonnegWalks_zero_right (L a : ℕ) :
    (nonnegWalks L a 0).card = (nonnegWalks L 0 a).card := by
  refine Finset.card_bij
    (fun (ε : Fin L → Bool) _ (j : Fin L) ↦ !ε ⟨L - 1 - j.val, by omega⟩) ?_ ?_ ?_
  · intro ε hε
    rw [mem_nonnegWalks] at hε ⊢
    simp only [Nat.cast_zero] at hε ⊢
    obtain ⟨hend, hnn⟩ := hε
    have hrev_pos : ∀ k ≤ L,
        binaryWalkPos 0 (fun j : Fin L ↦ !ε ⟨L - 1 - j.val, by omega⟩) k =
          binaryWalkPos (a : ℤ) ε (L - k) - binaryWalkPos (a : ℤ) ε L := by
      intro k hk
      induction k with
      | zero => simp [binaryWalkPos_zero]
      | succ k ih =>
        rw [binaryWalkPos_succ_of_lt 0 _ (by omega : k < L), ih (by omega), binaryStep_not]
        have hstep := binaryWalkPos_succ_of_lt (a : ℤ) ε (k := L - 1 - k) (by omega)
        have hidx : L - 1 - k + 1 = L - k := by omega
        rw [hidx] at hstep
        have hsub : L - (k + 1) = L - 1 - k := by omega
        rw [hsub]
        dsimp only at *
        omega
    refine ⟨?_, fun k hk ↦ ?_⟩
    · rw [hrev_pos L le_rfl, Nat.sub_self, binaryWalkPos_zero, hend]
      omega
    · rw [hrev_pos k hk, hend]
      have := hnn (L - k) (by omega)
      omega
  · intro ε₁ _ ε₂ _ heq
    funext i
    have hi := congrFun heq ⟨L - 1 - i.val, by omega⟩
    dsimp only at hi
    have hidx : (⟨L - 1 - (L - 1 - i.val), by omega⟩ : Fin L) = i := Fin.ext (by dsimp; omega)
    rw [hidx] at hi
    simpa using congrArg Bool.not hi
  · intro η hη
    refine ⟨fun j ↦ !η ⟨L - 1 - j.val, by omega⟩, ?_, ?_⟩
    · rw [mem_nonnegWalks] at hη ⊢
      simp only [Nat.cast_zero] at hη ⊢
      obtain ⟨hend, hnn⟩ := hη
      have hrev_pos : ∀ k ≤ L,
          binaryWalkPos (a : ℤ) (fun j : Fin L ↦ !η ⟨L - 1 - j.val, by omega⟩) k =
            binaryWalkPos 0 η (L - k) := by
        intro k hk
        induction k with
        | zero => simp [binaryWalkPos_zero, hend]
        | succ k ih =>
          rw [binaryWalkPos_succ_of_lt (a : ℤ) _ (by omega : k < L), ih (by omega), binaryStep_not]
          have hstep := binaryWalkPos_succ_of_lt 0 η (k := L - 1 - k) (by omega)
          have hidx : L - 1 - k + 1 = L - k := by omega
          rw [hidx] at hstep
          have hsub : L - (k + 1) = L - 1 - k := by omega
          rw [hsub]
          dsimp only at *
          omega
      exact ⟨by rw [hrev_pos L le_rfl, Nat.sub_self, binaryWalkPos_zero],
        fun k hk ↦ by rw [hrev_pos k hk]; exact hnn (L - k) (by omega)⟩
    · funext j
      have hidx : (⟨L - 1 - (L - 1 - j.val), by omega⟩ : Fin L) = j := Fin.ext (by dsimp; omega)
      simp [hidx]

/-- Helper: splitting a nonnegative walk of length `N` at an intermediate time `k ≤ N` and
intermediate height `c : ℕ` gives a product of two `nonnegWalks` cardinalities. -/
private lemma card_split_nonnegWalks {N k a c b : ℕ} (hk : k ≤ N) :
    ((nonnegWalks N a b).filter fun ε ↦ binaryWalkPos (a : ℤ) ε k = (c : ℤ)).card =
      (nonnegWalks k a c).card * (nonnegWalks (N - k) c b).card := by
  rw [← Finset.card_product]
  refine Finset.card_bij
    (fun (ε : Fin N → Bool) _ ↦
      ((fun j : Fin k ↦ ε ⟨j.val, by omega⟩),
       (fun j : Fin (N - k) ↦ ε ⟨k + j.val, by omega⟩))) ?_ ?_ ?_
  · intro ε hε
    rw [Finset.mem_filter, mem_nonnegWalks] at hε
    obtain ⟨⟨hend, hnn⟩, hmid⟩ := hε
    have hpre : ∀ r ≤ k,
        binaryWalkPos (a : ℤ) (fun j : Fin k ↦ ε ⟨j.val, by omega⟩) r =
          binaryWalkPos (a : ℤ) ε r := by
      intro r hr
      induction r with
      | zero => simp [binaryWalkPos_zero]
      | succ r ih =>
        rw [binaryWalkPos_succ_of_lt _ _ (by omega : r < k),
          binaryWalkPos_succ_of_lt _ _ (by omega : r < N), ih (by omega)]
    have hsuf : ∀ r ≤ N - k,
        binaryWalkPos (c : ℤ) (fun j : Fin (N - k) ↦ ε ⟨k + j.val, by omega⟩) r =
          binaryWalkPos (a : ℤ) ε (k + r) := by
      intro r hr
      induction r with
      | zero => simp [binaryWalkPos_zero, hmid]
      | succ r ih =>
        rw [binaryWalkPos_succ_of_lt _ _ (by omega : r < N - k),
          show k + (r + 1) = (k + r) + 1 by omega,
          binaryWalkPos_succ_of_lt _ _ (by omega : k + r < N), ih (by omega)]
    rw [Finset.mem_product, mem_nonnegWalks, mem_nonnegWalks]
    refine ⟨⟨by rw [hpre k le_rfl, hmid], fun r hr ↦ by rw [hpre r hr]; exact hnn r (by omega)⟩,
      ⟨by rw [hsuf (N - k) le_rfl, show k + (N - k) = N by omega, hend],
        fun r hr ↦ by rw [hsuf r hr]; exact hnn (k + r) (by omega)⟩⟩
  · intro ε₁ _ ε₂ _ heq
    have h1 := congrArg Prod.fst heq
    have h2 := congrArg Prod.snd heq
    funext j
    by_cases hj : j.val < k
    · simpa using congrFun h1 ⟨j.val, hj⟩
    · have hj' : j.val - k < N - k := by omega
      have hidx : (⟨k + (j.val - k), by omega⟩ : Fin N) = j := Fin.ext (by dsimp; omega)
      simpa [hidx] using congrFun h2 ⟨j.val - k, hj'⟩
  · intro p hp
    rw [Finset.mem_product, mem_nonnegWalks, mem_nonnegWalks] at hp
    rcases p with ⟨ε₁, ε₂⟩
    obtain ⟨⟨hend₁, hnn₁⟩, ⟨hend₂, hnn₂⟩⟩ := hp
    let ε : Fin N → Bool := fun j ↦
      if h : j.val < k then ε₁ ⟨j.val, h⟩ else ε₂ ⟨j.val - k, by omega⟩
    have hpre : ∀ r ≤ k, binaryWalkPos (a : ℤ) ε r = binaryWalkPos (a : ℤ) ε₁ r := by
      intro r hr
      induction r with
      | zero => simp [binaryWalkPos_zero]
      | succ r ih =>
        rw [binaryWalkPos_succ_of_lt _ _ (by omega : r < N),
          binaryWalkPos_succ_of_lt _ _ (by omega : r < k), ih (by omega)]
        simp [ε, show r < k by omega]
    have hsuf : ∀ r ≤ N - k, binaryWalkPos (a : ℤ) ε (k + r) = binaryWalkPos (c : ℤ) ε₂ r := by
      intro r hr
      induction r with
      | zero => simp [binaryWalkPos_zero, hpre k le_rfl, hend₁]
      | succ r ih =>
        rw [show k + (r + 1) = (k + r) + 1 by omega,
          binaryWalkPos_succ_of_lt _ _ (by omega : k + r < N),
          binaryWalkPos_succ_of_lt _ _ (by omega : r < N - k), ih (by omega)]
        have hnot : ¬ (k + r < k) := by omega
        have hsub : k + r - k = r := by omega
        simp [ε, hnot, hsub]
    refine ⟨ε, ?_, ?_⟩
    · rw [Finset.mem_filter, mem_nonnegWalks]
      refine ⟨⟨by
          have hN := hsuf (N - k) le_rfl
          rw [Nat.add_sub_of_le hk] at hN
          exact hN.trans hend₂, fun r hr ↦ ?_⟩,
        by rw [hpre k le_rfl, hend₁]⟩
      by_cases hrk : r ≤ k
      · rw [hpre r hrk]; exact hnn₁ r hrk
      · rw [show r = k + (r - k) by omega, hsuf (r - k) (by omega)]
        exact hnn₂ (r - k) (by omega)
    · refine Prod.ext ?_ ?_
      · funext j; simp [ε, j.isLt]
      · funext j
        have hnot : ¬ (k + j.val < k) := by omega
        have hsub : k + j.val - k = j.val := by omega
        simp [ε, hnot, hsub]

/-- Exact finite-dimensional count of nonnegative walks of length `N` starting at `a₀`,
ending at `b₀`, and passing through heights `a : Fin (m + 1) → ℕ` at strictly increasing times
`k : Fin (m + 1) → ℕ` with `k (Fin.last m) ≤ N`. -/
private lemma card_nonnegWalks_eval_eq :
    ∀ {m : ℕ} (N a₀ b₀ : ℕ) (k a : Fin (m + 1) → ℕ),
      StrictMono k → k (Fin.last m) ≤ N →
      ((nonnegWalks N a₀ b₀).filter fun ε ↦ ∀ i, binaryWalkPos (a₀ : ℤ) ε (k i) = (a i : ℤ)).card =
        (nonnegWalks (k 0) a₀ (a 0)).card *
          (∏ i : Fin m, (nonnegWalks (k i.succ - k i.castSucc) (a i.castSucc) (a i.succ)).card) *
          (nonnegWalks (N - k (Fin.last m)) (a (Fin.last m)) b₀).card
  | 0, N, a₀, b₀, k, a, _, hkN => by
    have hfilt : ((nonnegWalks N a₀ b₀).filter fun ε ↦
          ∀ i : Fin 1, binaryWalkPos (a₀ : ℤ) ε (k i) = (a i : ℤ)) =
        (nonnegWalks N a₀ b₀).filter fun ε ↦ binaryWalkPos (a₀ : ℤ) ε (k 0) = (a 0 : ℤ) := by
      ext ε
      simp only [Finset.mem_filter]
      exact ⟨fun h ↦ ⟨h.left, h.right 0⟩,
        fun h ↦ ⟨h.left, fun i ↦ by fin_cases i; exact h.right⟩⟩
    rw [hfilt, Fin.prod_univ_zero, mul_one]
    exact card_split_nonnegWalks hkN
  | m + 1, N, a₀, b₀, k, a, hk_mono, hkN => by
    let k' : Fin (m + 1) → ℕ := fun i ↦ k i.succ - k 0
    let a' : Fin (m + 1) → ℕ := fun i ↦ a i.succ
    have hk0_le : k 0 ≤ N := (hk_mono.monotone (Fin.zero_le _)).trans hkN
    have hk'_mono : StrictMono k' := fun i j hij ↦ by
      have h1 : k 0 ≤ k i.succ := hk_mono.monotone (Fin.zero_le _)
      have h2 : k i.succ < k j.succ := hk_mono (Fin.succ_lt_succ_iff.mpr hij)
      dsimp [k']; omega
    have hk'_le : k' (Fin.last m) ≤ N - k 0 := by
      dsimp [k']; omega
    -- Biject with `(ε₁, ε₂)` where `ε₁ ∈ nonnegWalks (k 0) a₀ (a 0)` and `ε₂` visits `a'` at `k'`
    let S₁ := nonnegWalks (k 0) a₀ (a 0)
    let S₂ := (nonnegWalks (N - k 0) (a 0) b₀).filter fun ε₂ ↦
      ∀ i : Fin (m + 1), binaryWalkPos (a 0 : ℤ) ε₂ (k' i) = (a' i : ℤ)
    have hbij :
        ((nonnegWalks N a₀ b₀).filter fun ε ↦
          ∀ i : Fin (m + 2), binaryWalkPos (a₀ : ℤ) ε (k i) = (a i : ℤ)).card =
        S₁.card * S₂.card := by
      rw [← Finset.card_product]
      refine Finset.card_bij
        (fun (ε : Fin N → Bool) _ ↦
          ((fun j : Fin (k 0) ↦ ε ⟨j.val, by omega⟩),
           (fun j : Fin (N - k 0) ↦ ε ⟨k 0 + j.val, by omega⟩))) ?_ ?_ ?_
      · intro ε hε
        rw [Finset.mem_filter, mem_nonnegWalks] at hε
        obtain ⟨⟨hend, hnn⟩, heval⟩ := hε
        have hpre : ∀ r ≤ k 0,
            binaryWalkPos (a₀ : ℤ) (fun j : Fin (k 0) ↦ ε ⟨j.val, by omega⟩) r =
              binaryWalkPos (a₀ : ℤ) ε r := by
          intro r hr
          induction r with
          | zero => simp [binaryWalkPos_zero]
          | succ r ih =>
            rw [binaryWalkPos_succ_of_lt _ _ (by omega : r < k 0),
              binaryWalkPos_succ_of_lt _ _ (by omega : r < N), ih (by omega)]
        have hsuf : ∀ r ≤ N - k 0,
            binaryWalkPos (a 0 : ℤ) (fun j : Fin (N - k 0) ↦ ε ⟨k 0 + j.val, by omega⟩) r =
              binaryWalkPos (a₀ : ℤ) ε (k 0 + r) := by
          intro r hr
          induction r with
          | zero => simp [binaryWalkPos_zero, heval 0]
          | succ r ih =>
            rw [binaryWalkPos_succ_of_lt _ _ (by omega : r < N - k 0),
              show k 0 + (r + 1) = (k 0 + r) + 1 by omega,
              binaryWalkPos_succ_of_lt _ _ (by omega : k 0 + r < N), ih (by omega)]
        rw [Finset.mem_product]
        refine ⟨mem_nonnegWalks.mpr ⟨by rw [hpre _ le_rfl, heval 0],
            fun r hr ↦ by rw [hpre r hr]; exact hnn r (by omega)⟩,
          Finset.mem_filter.mpr ⟨mem_nonnegWalks.mpr
              ⟨by rw [hsuf _ le_rfl, show k 0 + (N - k 0) = N by omega, hend],
                fun r hr ↦ by rw [hsuf r hr]; exact hnn (k 0 + r) (by omega)⟩,
            fun i ↦ ?_⟩⟩
        have hle_i : k 0 ≤ k i.succ := hk_mono.monotone (Fin.zero_le _)
        have hlt_i : k' i ≤ N - k 0 := (hk'_mono.monotone (Fin.le_last i)).trans hk'_le
        rw [hsuf (k' i) hlt_i, show k 0 + k' i = k i.succ by dsimp [k']; omega]
        exact heval i.succ
      · intro ε₁ _ ε₂ _ heq
        have h1 := congrArg Prod.fst heq
        have h2 := congrArg Prod.snd heq
        funext j
        by_cases hj : j.val < k 0
        · simpa using congrFun h1 ⟨j.val, hj⟩
        · have hj' : j.val - k 0 < N - k 0 := by omega
          have hidx : (⟨k 0 + (j.val - k 0), by omega⟩ : Fin N) = j := Fin.ext (by dsimp; omega)
          simpa [hidx] using congrFun h2 ⟨j.val - k 0, hj'⟩
      · intro p hp
        rw [Finset.mem_product] at hp
        rcases p with ⟨ε₁, ε₂⟩
        have h1 := mem_nonnegWalks.mp hp.left
        have h2 := Finset.mem_filter.mp hp.right
        have h2w := mem_nonnegWalks.mp h2.left
        let ε : Fin N → Bool := fun j ↦
          if h : j.val < k 0 then ε₁ ⟨j.val, h⟩ else ε₂ ⟨j.val - k 0, by omega⟩
        have hpre : ∀ r ≤ k 0, binaryWalkPos (a₀ : ℤ) ε r = binaryWalkPos (a₀ : ℤ) ε₁ r := by
          intro r hr
          induction r with
          | zero => simp [binaryWalkPos_zero]
          | succ r ih =>
            rw [binaryWalkPos_succ_of_lt _ _ (by omega : r < N),
              binaryWalkPos_succ_of_lt _ _ (by omega : r < k 0), ih (by omega)]
            simp [ε, show r < k 0 by omega]
        have hsuf : ∀ r ≤ N - k 0,
            binaryWalkPos (a₀ : ℤ) ε (k 0 + r) = binaryWalkPos (a 0 : ℤ) ε₂ r := by
          intro r hr
          induction r with
          | zero => simp [binaryWalkPos_zero, hpre (k 0) le_rfl, h1.left]
          | succ r ih =>
            rw [show k 0 + (r + 1) = (k 0 + r) + 1 by omega,
              binaryWalkPos_succ_of_lt _ _ (by omega : k 0 + r < N),
              binaryWalkPos_succ_of_lt _ _ (by omega : r < N - k 0), ih (by omega)]
            have hnot : ¬ (k 0 + r < k 0) := by omega
            have hsub : k 0 + r - k 0 = r := by omega
            simp [ε, hnot, hsub]
        refine ⟨ε, ?_, ?_⟩
        · rw [Finset.mem_filter, mem_nonnegWalks]
          refine ⟨⟨by
              have hN := hsuf (N - k 0) le_rfl
              rw [Nat.add_sub_of_le hk0_le] at hN
              exact hN.trans h2w.left,
              fun r hr ↦ ?_⟩, fun i ↦ ?_⟩
          · by_cases hrk : r ≤ k 0
            · rw [hpre r hrk]; exact h1.right r hrk
            · rw [show r = k 0 + (r - k 0) by omega, hsuf (r - k 0) (by omega)]
              exact h2w.right (r - k 0) (by omega)
          · refine Fin.cases ?_ ?_ i
            · rw [hpre (k 0) le_rfl, h1.left]
            · intro j
              have hle_j : k 0 ≤ k j.succ := hk_mono.monotone (Fin.zero_le _)
              have hlt_j : k' j ≤ N - k 0 := (hk'_mono.monotone (Fin.le_last j)).trans hk'_le
              rw [show k j.succ = k 0 + k' j by dsimp [k']; omega, hsuf (k' j) hlt_j]
              exact h2.right j
        · refine Prod.ext ?_ ?_
          · funext j; simp [ε, j.isLt]
          · funext j
            have hnot : ¬ (k 0 + j.val < k 0) := by omega
            have hsub : k 0 + j.val - k 0 = j.val := by omega
            simp [ε, hnot, hsub]
    rw [hbij, card_nonnegWalks_eval_eq (N - k 0) (a 0) b₀ k' a' hk'_mono hk'_le]
    have hprod_split :
        ∏ i : Fin (m + 1), (nonnegWalks (k i.succ - k i.castSucc) (a i.castSucc) (a i.succ)).card =
        (nonnegWalks (k' 0) (a 0) (a' 0)).card *
          ∏ i : Fin m,
            (nonnegWalks (k' i.succ - k' i.castSucc) (a' i.castSucc) (a' i.succ)).card := by
      rw [Fin.prod_univ_succ]
      congr 1
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      have h1 : k 0 ≤ k i.castSucc.succ := hk_mono.monotone (Fin.zero_le _)
      have h2 : k i.castSucc.succ ≤ k i.succ.succ :=
        hk_mono.monotone (Fin.succ_le_succ_iff.mpr (Fin.castSucc_le_succ i))
      have hsub : k i.succ.succ - k i.castSucc.succ = k' i.succ - k' i.castSucc := by
        dsimp [k']; omega
      rw [show i.succ.castSucc = i.castSucc.succ from Fin.ext (by simp), hsub]
    have hlast_eq : N - k 0 - k' (Fin.last m) = N - k (Fin.last (m + 1)) := by
      have hle : k 0 ≤ k (Fin.last (m + 1)) := hk_mono.monotone (Fin.zero_le _)
      dsimp [k']; omega
    have halast : a' (Fin.last m) = a (Fin.last (m + 1)) := rfl
    rw [hprod_split, hlast_eq, halast]
    ring

/-- **Exact finite-dimensional counts on `lukasiewiczWords n`**:
for strictly increasing times `k : Fin (m + 1) → ℕ` with `k (Fin.last m) ≤ 2 * n` and
heights `a : Fin (m + 1) → ℕ`, the number of `w ∈ lukasiewiczWords n` with
`binaryWalkPos 0 w (k i) = a i` for all `i` is the exact product of `m + 2` nonnegative-walk
cardinalities. -/
theorem card_lukasiewiczWords_eval_eq {n m : ℕ} (k a : Fin (m + 1) → ℕ)
    (hk_mono : StrictMono k) (hk_le : k (Fin.last m) ≤ 2 * n) :
    ((lukasiewiczWords n).filter fun w ↦ ∀ i, binaryWalkPos 0 w (k i) = (a i : ℤ)).card =
      (nonnegWalks (k 0) 0 (a 0)).card *
        (∏ i : Fin m, (nonnegWalks (k i.succ - k i.castSucc) (a i.castSucc) (a i.succ)).card) *
        (nonnegWalks (2 * n - k (Fin.last m)) (a (Fin.last m)) 0).card := by
  rw [← card_nonnegWalks_eval_eq (2 * n) 0 0 k a hk_mono hk_le]
  refine Finset.card_bij
    (fun (w : Fin (2 * n + 1) → Bool) _ (j : Fin (2 * n)) ↦ w ⟨j.val, by omega⟩) ?_ ?_ ?_
  · intro w hw
    rw [Finset.mem_filter, mem_lukasiewiczWords] at hw
    obtain ⟨⟨hend, hnn⟩, heval⟩ := hw
    have hpre : ∀ r ≤ 2 * n,
        binaryWalkPos 0 (fun j : Fin (2 * n) ↦ w ⟨j.val, by omega⟩) r = binaryWalkPos 0 w r := by
      intro r hr
      induction r with
      | zero => simp [binaryWalkPos_zero]
      | succ r ih =>
        rw [binaryWalkPos_succ_of_lt _ _ (by omega : r < 2 * n),
          binaryWalkPos_succ_of_lt _ _ (by omega : r < 2 * n + 1), ih (by omega)]
    have h2n_eq : binaryWalkPos 0 w (2 * n) = 0 := by
      have hlast := binaryWalkPos_succ_of_lt 0 w (k := 2 * n) (by omega)
      have hge := hnn (2 * n) le_rfl
      have hstep :
          binaryStep (w ⟨2 * n, by omega⟩) = 1 ∨ binaryStep (w ⟨2 * n, by omega⟩) = -1 := by
        cases w ⟨2 * n, by omega⟩ <;> simp [binaryStep_def]
      omega
    rw [Finset.mem_filter, mem_nonnegWalks]
    simp only [Nat.cast_zero]
    exact ⟨⟨by rw [hpre _ le_rfl, h2n_eq], fun r hr ↦ by rw [hpre r hr]; exact hnn r hr⟩,
      fun i ↦ by rw [hpre (k i) ((hk_mono.monotone (Fin.le_last i)).trans hk_le)]; exact heval i⟩
  · intro w₁ hw₁ w₂ hw₂ heq
    have hlast_false : ∀ w : Fin (2 * n + 1) → Bool,
        w ∈ lukasiewiczWords n → w ⟨2 * n, by omega⟩ = false := fun w hw ↦ by
      have hw' := mem_lukasiewiczWords.mp hw
      have hstep := binaryWalkPos_succ_of_lt 0 w (k := 2 * n) (by omega)
      have hge := hw'.right (2 * n) le_rfl
      cases h : w ⟨2 * n, by omega⟩
      · rfl
      · rw [h, binaryStep_true] at hstep; omega
    funext j
    by_cases hj : j.val < 2 * n
    · simpa using congrFun heq ⟨j.val, hj⟩
    · have hj_eq : j = ⟨2 * n, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [hj_eq, hlast_false w₁ (Finset.mem_filter.mp hw₁).left,
        hlast_false w₂ (Finset.mem_filter.mp hw₂).left]
  · intro ε hε
    rw [Finset.mem_filter, mem_nonnegWalks] at hε
    simp only [Nat.cast_zero] at hε
    obtain ⟨⟨hend, hnn⟩, heval⟩ := hε
    let w : Fin (2 * n + 1) → Bool := fun j ↦
      if h : j.val < 2 * n then ε ⟨j.val, h⟩ else false
    have hpre : ∀ r ≤ 2 * n, binaryWalkPos 0 w r = binaryWalkPos 0 ε r := by
      intro r hr
      induction r with
      | zero => simp [binaryWalkPos_zero]
      | succ r ih =>
        rw [binaryWalkPos_succ_of_lt _ _ (by omega : r < 2 * n + 1),
          binaryWalkPos_succ_of_lt _ _ (by omega : r < 2 * n), ih (by omega)]
        simp [w, show r < 2 * n by omega]
    refine ⟨w, ?_, ?_⟩
    · rw [Finset.mem_filter, mem_lukasiewiczWords]
      refine ⟨⟨?_, fun r hr ↦ by rw [hpre r hr]; exact hnn r hr⟩,
        fun i ↦ by rw [hpre (k i) ((hk_mono.monotone (Fin.le_last i)).trans hk_le)]; exact heval i⟩
      rw [binaryWalkPos_succ_of_lt 0 w (k := 2 * n) (by omega), hpre (2 * n) le_rfl, hend]
      simp [w, binaryStep_false]
    · funext j; simp [w, j.isLt]

/-! ### 3. Uniform De Moivre–Laplace Local Central Limit Theorem -/

/-- Binary-entropy quartic remainder `φ(u) = (1 + u) log (1 + u) + (1 - u) log (1 - u) - u^2`. -/
private def entropyRem (u : ℝ) : ℝ :=
  (1 + u) * Real.log (1 + u) + (1 - u) * Real.log (1 - u) - u ^ 2

private lemma entropyRem_neg (u : ℝ) : entropyRem (-u) = entropyRem u := by
  unfold entropyRem
  ring_nf

private lemma hasDerivAt_entropyRem {u : ℝ} (hu1 : -1 < u) (hu2 : u < 1) :
    HasDerivAt entropyRem (Real.log (1 + u) - Real.log (1 - u) - 2 * u) u := by
  have hp : 1 + u ≠ 0 := by linarith
  have hm : 1 - u ≠ 0 := by linarith
  have h1 : HasDerivAt (fun x : ℝ ↦ (1 + x) * Real.log (1 + x))
      (1 * Real.log (1 + u) + (1 + u) * (1 / (1 + u))) u := by
    have ha : HasDerivAt (fun x : ℝ ↦ 1 + x) 1 u := by simpa using (hasDerivAt_id u).const_add 1
    exact ha.mul (ha.log hp)
  have h2 : HasDerivAt (fun x : ℝ ↦ (1 - x) * Real.log (1 - x))
      ((-1) * Real.log (1 - u) + (1 - u) * ((-1) / (1 - u))) u := by
    have hb : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) u := by simpa using (hasDerivAt_id u).const_sub 1
    exact hb.mul (hb.log hm)
  have h3 : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * u) u := by simpa using hasDerivAt_pow 2 u
  have hcomb := (h1.add h2).sub h3
  have heq : ((fun x : ℝ ↦ (1 + x) * Real.log (1 + x)) +
      (fun x : ℝ ↦ (1 - x) * Real.log (1 - x))) - (fun x : ℝ ↦ x ^ 2) = entropyRem := by
    funext x; rfl
  rw [heq] at hcomb
  convert hcomb using 1
  field_simp [hp, hm]
  ring

private lemma hasDerivAt_entropyRemDeriv {u : ℝ} (hu1 : -1 < u) (hu2 : u < 1) :
    HasDerivAt (fun x : ℝ ↦ Real.log (1 + x) - Real.log (1 - x) - 2 * x)
      (2 * u ^ 2 / (1 - u ^ 2)) u := by
  have hp : 1 + u ≠ 0 := by linarith
  have hm : 1 - u ≠ 0 := by linarith
  have ha : HasDerivAt (fun x : ℝ ↦ 1 + x) 1 u := by simpa using (hasDerivAt_id u).const_add 1
  have hb : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) u := by simpa using (hasDerivAt_id u).const_sub 1
  have hc : HasDerivAt (fun x : ℝ ↦ 2 * x) 2 u := by simpa using (hasDerivAt_id u).const_mul 2
  convert ((ha.log hp).sub (hb.log hm)).sub hc using 1
  have hsq : 1 - u ^ 2 ≠ 0 := by nlinarith
  field_simp [hp, hm, hsq]
  ring

private lemma entropyRem_bounds {u : ℝ} (hu : |u| ≤ 1 / 2) :
    0 ≤ entropyRem u ∧ entropyRem u ≤ u ^ 4 := by
  suffices hnn : ∀ v : ℝ, 0 ≤ v → v ≤ 1 / 2 → 0 ≤ entropyRem v ∧ entropyRem v ≤ v ^ 4 by
    rcases le_total 0 u with hu0 | hu0
    · exact hnn u hu0 ((abs_of_nonneg hu0) ▸ hu)
    · have h := hnn (-u) (by linarith) (by rwa [abs_of_nonpos hu0] at hu)
      rw [entropyRem_neg, show (-u) ^ 4 = u ^ 4 by ring] at h
      exact h
  intro v hv0 hv1
  let dφ : ℝ → ℝ := fun x ↦ Real.log (1 + x) - Real.log (1 - x) - 2 * x
  have hdφ0 : dφ 0 = 0 := by simp [dφ]
  have hφ0 : entropyRem 0 = 0 := by simp [entropyRem]
  have hdφ_cont : ContinuousOn dφ (Set.Icc 0 (1 / 2)) := by
    refine ContinuousOn.sub (ContinuousOn.sub ?_ ?_)
      (continuous_const.mul continuous_id).continuousOn
    · exact Real.continuousOn_log.comp (continuous_const.add continuous_id).continuousOn
        fun y hy ↦ ne_of_gt (by linarith [hy.left])
    · exact Real.continuousOn_log.comp (continuous_const.sub continuous_id).continuousOn
        fun y hy ↦ ne_of_gt (by linarith [hy.right])
  have hdφ_bounds : ∀ x ∈ Set.Icc (0 : ℝ) (1 / 2), 0 ≤ dφ x ∧ dφ x ≤ x ^ 3 := by
    intro x hx
    have hmono1 : MonotoneOn dφ (Set.Icc 0 (1 / 2)) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 (1 / 2)) hdφ_cont ?_ ?_
      · intro y hy
        rw [interior_Icc] at hy
        exact (hasDerivAt_entropyRemDeriv (by linarith [hy.left])
          (by linarith [hy.right])).differentiableAt.differentiableWithinAt
      · intro y hy
        rw [interior_Icc] at hy
        rw [(hasDerivAt_entropyRemDeriv (by linarith [hy.left]) (by linarith [hy.right])).deriv]
        have hden : 0 < 1 - y ^ 2 := by nlinarith [hy.left, hy.right]
        positivity
    have hmono2 : MonotoneOn (fun x : ℝ ↦ x ^ 3 - dφ x) (Set.Icc 0 (1 / 2)) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 (1 / 2))
        ((continuous_pow 3).continuousOn.sub hdφ_cont) ?_ ?_
      · intro y hy
        rw [interior_Icc] at hy
        have hd := hasDerivAt_entropyRemDeriv (u := y) (by linarith [hy.left])
          (by linarith [hy.right])
        exact ((hasDerivAt_pow 3 y).sub hd).differentiableAt.differentiableWithinAt
      · intro y hy
        rw [interior_Icc] at hy
        have hd := hasDerivAt_entropyRemDeriv (u := y) (by linarith [hy.left])
          (by linarith [hy.right])
        have hsub_d : HasDerivAt (fun x : ℝ ↦ x ^ 3 - dφ x)
            (3 * y ^ 2 - 2 * y ^ 2 / (1 - y ^ 2)) y := by
          simpa [dφ] using (hasDerivAt_pow 3 y).fun_sub hd
        rw [hsub_d.deriv]
        have hden : 0 < 1 - y ^ 2 := by nlinarith [hy.left, hy.right]
        have h34 : 3 / 4 ≤ 1 - y ^ 2 := by nlinarith [hy.left, hy.right]
        have hle : 2 * y ^ 2 / (1 - y ^ 2) ≤ 3 * y ^ 2 := by
          rw [div_le_iff₀ hden]; nlinarith [sq_nonneg y]
        linarith
    have h0_mem : (0 : ℝ) ∈ Set.Icc (0 : ℝ) (1 / 2) := ⟨le_rfl, by norm_num⟩
    have h1 := hmono1 h0_mem hx hx.left
    have h2 := hmono2 h0_mem hx hx.left
    simp only [hdφ0, zero_pow (by norm_num : 3 ≠ 0), sub_zero] at h1 h2
    exact ⟨h1, by linarith⟩
  have hcont_φ : ContinuousOn entropyRem (Set.Icc 0 (1 / 2)) := by
    unfold entropyRem
    refine ContinuousOn.sub (ContinuousOn.add ?_ ?_) (continuous_pow 2).continuousOn
    · exact (continuous_const.add continuous_id).continuousOn.mul
        (Real.continuousOn_log.comp (continuous_const.add continuous_id).continuousOn
          fun y hy ↦ ne_of_gt (by linarith [hy.left]))
    · exact (continuous_const.sub continuous_id).continuousOn.mul
        (Real.continuousOn_log.comp (continuous_const.sub continuous_id).continuousOn
          fun y hy ↦ ne_of_gt (by linarith [hy.right]))
  have hmono_lo : MonotoneOn entropyRem (Set.Icc 0 (1 / 2)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 (1 / 2)) hcont_φ ?_ ?_
    · intro y hy
      rw [interior_Icc] at hy
      exact (hasDerivAt_entropyRem (by linarith [hy.left])
        (by linarith [hy.right])).differentiableAt.differentiableWithinAt
    · intro y hy
      rw [interior_Icc] at hy
      rw [(hasDerivAt_entropyRem (by linarith [hy.left]) (by linarith [hy.right])).deriv]
      exact (hdφ_bounds y ⟨hy.left.le, hy.right.le⟩).left
  have hmono_hi : MonotoneOn (fun x : ℝ ↦ x ^ 4 - entropyRem x) (Set.Icc 0 (1 / 2)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 (1 / 2))
      ((continuous_pow 4).continuousOn.sub hcont_φ) ?_ ?_
    · intro y hy
      rw [interior_Icc] at hy
      have hd := hasDerivAt_entropyRem (u := y) (by linarith [hy.left]) (by linarith [hy.right])
      exact ((hasDerivAt_pow 4 y).sub hd).differentiableAt.differentiableWithinAt
    · intro y hy
      rw [interior_Icc] at hy
      have hd := hasDerivAt_entropyRem (u := y) (by linarith [hy.left]) (by linarith [hy.right])
      have hsub_d : HasDerivAt (fun x : ℝ ↦ x ^ 4 - entropyRem x) (4 * y ^ 3 - dφ y) y := by
        simpa [dφ] using (hasDerivAt_pow 4 y).fun_sub hd
      rw [hsub_d.deriv]
      have hbd := (hdφ_bounds y ⟨hy.left.le, hy.right.le⟩).right
      have hy3 : 0 ≤ y ^ 3 := pow_nonneg hy.left.le 3
      linarith
  have h0_mem : (0 : ℝ) ∈ Set.Icc (0 : ℝ) (1 / 2) := ⟨le_rfl, by norm_num⟩
  have hv_mem : v ∈ Set.Icc (0 : ℝ) (1 / 2) := ⟨hv0, hv1⟩
  have hlo := hmono_lo h0_mem hv_mem hv0
  have hhi := hmono_hi h0_mem hv_mem hv0
  simp only [hφ0, zero_pow (by norm_num : 4 ≠ 0), sub_zero] at hlo hhi
  exact ⟨hlo, by linarith⟩

/-- Exact Stirling + binary-entropy formula for `√L * (L.choose k / 2 ^ L)` (`1 ≤ k < L`). -/
private lemma sqrt_mul_choose_div_two_pow_eq {L k : ℕ} (hk1 : 1 ≤ k) (hk2 : k < L) :
    let d : ℝ := 2 * (k : ℝ) - (L : ℝ)
    let u : ℝ := d / (L : ℝ)
    Real.sqrt (L : ℝ) * ((L.choose k : ℝ) / 2 ^ L) =
      (Stirling.stirlingSeq L / (Stirling.stirlingSeq k * Stirling.stirlingSeq (L - k))) *
        (Real.sqrt 2 / Real.sqrt (1 - u ^ 2)) *
        Real.exp (-(d ^ 2) / (2 * (L : ℝ))) *
        Real.exp (-((L : ℝ) / 2) * entropyRem u) := by
  intro d u
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hLk_pos : (0 : ℝ) < ((L - k : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < L - k)
  have hLk_cast : ((L - k : ℕ) : ℝ) = (L : ℝ) - (k : ℝ) := Nat.cast_sub hk2.le
  have h1pu : 1 + u = 2 * (k : ℝ) / (L : ℝ) := by
    dsimp [u, d]; field_simp [hL_pos.ne']; ring
  have h1mu : 1 - u = 2 * ((L - k : ℕ) : ℝ) / (L : ℝ) := by
    rw [hLk_cast]; dsimp [u, d]; field_simp [hL_pos.ne']; ring
  have h1pu_pos : 0 < 1 + u := by rw [h1pu]; positivity
  have h1mu_pos : 0 < 1 - u := by rw [h1mu]; positivity
  have h1mu2_pos : 0 < 1 - u ^ 2 := by
    have : 1 - u ^ 2 = (1 + u) * (1 - u) := by ring
    rw [this]; positivity
  have hfact : ∀ m : ℕ, 1 ≤ m →
      (m ! : ℝ) =
        Stirling.stirlingSeq m * Real.sqrt (2 * (m : ℝ)) * ((m : ℝ) / Real.exp 1) ^ m := by
    intro m hm
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
    have hden : Real.sqrt (2 * (m : ℝ)) * ((m : ℝ) / Real.exp 1) ^ m ≠ 0 := by positivity
    rw [Stirling.stirlingSeq, mul_assoc, div_mul_cancel₀ _ hden]
  have hchoose_eq : (L.choose k : ℝ) = (L ! : ℝ) / ((k ! : ℝ) * ((L - k) ! : ℝ)) := by
    have hnat := Nat.choose_mul_factorial_mul_factorial hk2.le
    have hreal : ((L.choose k : ℝ) * (k ! : ℝ) * ((L - k) ! : ℝ)) = (L ! : ℝ) := by
      exact_mod_cast hnat
    have hfac_ne : (k ! : ℝ) * ((L - k) ! : ℝ) ≠ 0 := by positivity
    rw [eq_div_iff hfac_ne]
    linarith
  have hst_k : Stirling.stirlingSeq k ≠ 0 :=
    (lt_of_lt_of_le (Real.sqrt_pos.mpr Real.pi_pos)
      (Stirling.sqrt_pi_le_stirlingSeq (by omega))).ne'
  have hst_Lk : Stirling.stirlingSeq (L - k) ≠ 0 :=
    (lt_of_lt_of_le (Real.sqrt_pos.mpr Real.pi_pos)
      (Stirling.sqrt_pi_le_stirlingSeq (by omega))).ne'
  -- Compute the exponential factor: `((L/2)^L) / (k^k * (L-k)^(L-k))`
  have hpow_exp :
      ((L : ℝ) / 2) ^ L / ((k : ℝ) ^ k * ((L - k : ℕ) : ℝ) ^ (L - k)) =
        Real.exp (-(d ^ 2) / (2 * (L : ℝ))) * Real.exp (-((L : ℝ) / 2) * entropyRem u) := by
    have hlhs_pos : 0 < ((L : ℝ) / 2) ^ L / ((k : ℝ) ^ k * ((L - k : ℕ) : ℝ) ^ (L - k)) := by
      positivity
    rw [← Real.exp_add, ← Real.exp_log hlhs_pos]
    congr 1
    rw [Real.log_div (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_pow, Real.log_pow]
    have hlog1 : Real.log (1 + u) = Real.log (k : ℝ) - Real.log ((L : ℝ) / 2) := by
      rw [h1pu, show 2 * (k : ℝ) / (L : ℝ) = (k : ℝ) / ((L : ℝ) / 2) by ring,
        Real.log_div hk_pos.ne' (by positivity)]
    have hlog2 : Real.log (1 - u) = Real.log ((L - k : ℕ) : ℝ) - Real.log ((L : ℝ) / 2) := by
      rw [h1mu, show 2 * ((L - k : ℕ) : ℝ) / (L : ℝ) = ((L - k : ℕ) : ℝ) / ((L : ℝ) / 2) by ring,
        Real.log_div hLk_pos.ne' (by positivity)]
    have hk_half : (k : ℝ) = ((L : ℝ) / 2) * (1 + u) := by
      rw [h1pu]; field_simp [hL_pos.ne']
    have hLk_half : ((L - k : ℕ) : ℝ) = ((L : ℝ) / 2) * (1 - u) := by
      rw [h1mu]; field_simp [hL_pos.ne']
    have hL_sum : (L : ℝ) = (k : ℝ) + ((L - k : ℕ) : ℝ) := by rw [hLk_cast]; ring
    have hd_sq : d ^ 2 / (2 * (L : ℝ)) = ((L : ℝ) / 2) * u ^ 2 := by
      dsimp [u]; field_simp [hL_pos.ne']
    unfold entropyRem
    rw [hlog1, hlog2, neg_div, hd_sq]
    calc (L : ℝ) * Real.log ((L : ℝ) / 2) -
            ((k : ℝ) * Real.log (k : ℝ) + ((L - k : ℕ) : ℝ) * Real.log ((L - k : ℕ) : ℝ))
        = -(k : ℝ) * (Real.log (k : ℝ) - Real.log ((L : ℝ) / 2)) -
            ((L - k : ℕ) : ℝ) * (Real.log ((L - k : ℕ) : ℝ) - Real.log ((L : ℝ) / 2)) := by
            rw [hL_sum]; ring
      _ = -((L : ℝ) / 2) * (1 + u) * (Real.log (k : ℝ) - Real.log ((L : ℝ) / 2)) -
            ((L : ℝ) / 2) * (1 - u) * (Real.log ((L - k : ℕ) : ℝ) - Real.log ((L : ℝ) / 2)) := by
            rw [hk_half, hLk_half]; ring
      _ = -(((L : ℝ) / 2) * u ^ 2) +
            -((L : ℝ) / 2) * ((1 + u) * (Real.log (k : ℝ) - Real.log ((L : ℝ) / 2)) +
              (1 - u) * (Real.log ((L - k : ℕ) : ℝ) - Real.log ((L : ℝ) / 2)) - u ^ 2) := by ring
  -- Compute the square-root ratio: `√L * √(2 L) / (√(2 k) * √(2 (L - k))) = √2 / √(1 - u^2)`
  have hsqrt_eq :
      Real.sqrt (L : ℝ) * Real.sqrt (2 * (L : ℝ)) /
          (Real.sqrt (2 * (k : ℝ)) * Real.sqrt (2 * ((L - k : ℕ) : ℝ))) =
        Real.sqrt 2 / Real.sqrt (1 - u ^ 2) := by
    have h4 : 2 * (k : ℝ) * (2 * ((L - k : ℕ) : ℝ)) = (L : ℝ) ^ 2 * (1 - u ^ 2) := by
      rw [show 1 - u ^ 2 = (1 + u) * (1 - u) by ring, h1pu, h1mu]
      field_simp [hL_pos.ne']
    rw [← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity), h4,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hL_pos.le,
      show (L : ℝ) * (2 * (L : ℝ)) = (L : ℝ) ^ 2 * 2 by ring,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hL_pos.le]
    field_simp [hL_pos.ne', (Real.sqrt_pos.mpr h1mu2_pos).ne']
  -- Combine `hfact`, `hpow_exp`, `hsqrt_eq`
  have hexp_pow : (Real.exp 1) ^ k * (Real.exp 1) ^ (L - k) = (Real.exp 1) ^ L := by
    rw [← pow_add, Nat.add_sub_of_le hk2.le]
  rw [hchoose_eq, hfact L (by omega), hfact k hk1, hfact (L - k) (by omega),
    mul_assoc _ (Real.exp _), ← hpow_exp, ← hsqrt_eq]
  rw [div_pow, div_pow, div_pow, div_pow]
  have h2L : (2 : ℝ) ^ L ≠ 0 := by positivity
  have hek : (Real.exp 1) ^ k ≠ 0 := by positivity
  have heLk : (Real.exp 1) ^ (L - k) ≠ 0 := by positivity
  have heL : (Real.exp 1) ^ L ≠ 0 := by positivity
  have hsk : Real.sqrt (2 * (k : ℝ)) ≠ 0 := by positivity
  have hsLk : Real.sqrt (2 * ((L - k : ℕ) : ℝ)) ≠ 0 := by positivity
  have hkk : (k : ℝ) ^ k ≠ 0 := by positivity
  have hLkLk : ((L - k : ℕ) : ℝ) ^ (L - k) ≠ 0 := by positivity
  field_simp [h2L, hek, heLk, heL, hsk, hsLk, hkk, hLkLk, hst_k, hst_Lk]
  rw [← hexp_pow]
  ring

/-- **Uniform De Moivre–Laplace Local Central Limit Theorem**:
for every `M ≥ 0` and `ε > 0`, there exists `L₀` such that for all `L ≥ L₀` and all `k : ℕ`
with `|2 * k - L| ≤ M * √L`,
`|√L * (L.choose k / 2 ^ L) - √(2 / π) * exp (-(2 * k - L)^2 / (2 * L))| ≤ ε`. -/
theorem uniform_deMoivre_laplace (M : ℝ) (hM : 0 ≤ M) (ε : ℝ) (hε : 0 < ε) :
    ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ k : ℕ, |2 * (k : ℝ) - (L : ℝ)| ≤ M * Real.sqrt (L : ℝ) →
      |Real.sqrt (L : ℝ) * ((L.choose k : ℝ) / 2 ^ L) -
          Real.sqrt (2 / Real.pi) *
            Real.exp (-((2 * (k : ℝ) - (L : ℝ)) ^ 2) / (2 * (L : ℝ)))| ≤ ε := by
  -- Choose `η > 0` small enough that `|A * B * C - √(2/π)| ≤ ε`
  let η : ℝ := min (1 / 4) (ε / (10 * (Real.sqrt (2 / Real.pi) + 2)))
  have hη_pos : 0 < η := by
    dsimp [η]
    exact lt_min (by norm_num) (div_pos hε (by positivity))
  -- From `Stirling.tendsto_stirlingSeq_sqrt_pi`, get `N_s` such that for `m ≥ N_s`,
  -- `|stirlingSeq m - √π| ≤ δ_s`
  have hst := Metric.tendsto_atTop.mp Stirling.tendsto_stirlingSeq_sqrt_pi
    (min (Real.sqrt Real.pi / 2) (η * Real.sqrt Real.pi / 4))
    (lt_min (by positivity) (by positivity))
  obtain ⟨N_s, hN_s⟩ := hst
  -- Pick `L₀` large enough so that for `L ≥ L₀`:
  -- (1) `L ≥ 4 * max N_s 1`
  -- (2) `M / √L ≤ 1 / 2` (so `k ≥ L/4 ≥ N_s` and `L - k ≥ L/4 ≥ N_s`, `|u| ≤ 1/2`)
  -- (3) `M^2 / L ≤ η` (so `1 / √(1 - u^2) - 1 ≤ η`)
  -- (4) `M^4 / (2 * L) ≤ η` (so `1 - exp(-(L/2) φ(u)) ≤ η`)
  obtain ⟨L₁, hL₁⟩ := exists_nat_gt (max (4 * M ^ 2) (max (M ^ 2 / η) (M ^ 4 / (2 * η))))
  let L₀ : ℕ := max (4 * max N_s 1 + 4) (L₁ + 4)
  refine ⟨L₀, fun L hL k hk_bd ↦ ?_⟩
  have hL_pos : (0 : ℝ) < (L : ℝ) := by
    have : 4 ≤ L := by omega
    exact_mod_cast (by omega : 0 < L)
  have hL_gt : max (4 * M ^ 2) (max (M ^ 2 / η) (M ^ 4 / (2 * η))) < (L : ℝ) :=
    hL₁.trans (by exact_mod_cast (by omega : L₁ < L))
  have h4M2 : 4 * M ^ 2 < (L : ℝ) := lt_of_le_of_lt (le_max_left _ _) hL_gt
  have hM2η : M ^ 2 / η < (L : ℝ) :=
    lt_of_le_of_lt ((le_max_left _ _).trans (le_max_right _ _)) hL_gt
  have hM4η : M ^ 4 / (2 * η) < (L : ℝ) :=
    lt_of_le_of_lt ((le_max_right _ _).trans (le_max_right _ _)) hL_gt
  set d : ℝ := 2 * (k : ℝ) - (L : ℝ)
  set u : ℝ := d / (L : ℝ)
  have hu_le_div : |u| ≤ M / Real.sqrt (L : ℝ) := by
    rw [show |u| = |d| / (L : ℝ) by dsimp [u]; rw [abs_div, abs_of_pos hL_pos]]
    have hsqrt_pos : 0 < Real.sqrt (L : ℝ) := Real.sqrt_pos.mpr hL_pos
    rw [div_le_div_iff₀ hL_pos hsqrt_pos]
    calc |d| * Real.sqrt (L : ℝ) ≤ (M * Real.sqrt (L : ℝ)) * Real.sqrt (L : ℝ) :=
          mul_le_mul_of_nonneg_right hk_bd hsqrt_pos.le
      _ = M * (Real.sqrt (L : ℝ) * Real.sqrt (L : ℝ)) := by ring
      _ = M * (L : ℝ) := by rw [Real.mul_self_sqrt hL_pos.le]
  have hM_sqrt_half : M / Real.sqrt (L : ℝ) ≤ 1 / 2 := by
    have hsqrt_pos : 0 < Real.sqrt (L : ℝ) := Real.sqrt_pos.mpr hL_pos
    rw [div_le_iff₀ hsqrt_pos]
    have hsq : (2 * M) ^ 2 ≤ (Real.sqrt (L : ℝ)) ^ 2 := by
      rw [Real.sq_sqrt hL_pos.le]; nlinarith
    nlinarith [Real.sqrt_nonneg (L : ℝ)]
  have hu_half : |u| ≤ 1 / 2 := hu_le_div.trans hM_sqrt_half
  have hd_half : |d| ≤ (L : ℝ) / 2 := by
    have h1 := (div_le_iff₀ hL_pos).mp (show |d| / (L : ℝ) ≤ 1 / 2 by
      simpa [u, abs_div, abs_of_pos hL_pos] using hu_half)
    linarith
  have hk_ge_quarter : (L : ℝ) / 4 ≤ (k : ℝ) := by
    have := abs_le.mp hd_half
    dsimp [d] at this; linarith
  have hLk_ge_quarter : (L : ℝ) / 4 ≤ (L : ℝ) - (k : ℝ) := by
    have := abs_le.mp hd_half
    dsimp [d] at this; linarith
  have hk_ge_Ns : max N_s 1 ≤ k := by
    have : ((max N_s 1 : ℕ) : ℝ) ≤ (k : ℝ) := by
      have hL4 : 4 * ((max N_s 1 : ℕ) : ℝ) ≤ (L : ℝ) := by
        exact_mod_cast (by omega : 4 * max N_s 1 ≤ L)
      linarith
    exact_mod_cast this
  have hk_lt_L : k < L := by
    have : (1 : ℝ) ≤ (L : ℝ) - (k : ℝ) := by
      have hL4 : (4 : ℝ) ≤ (L : ℝ) := by exact_mod_cast (by omega : 4 ≤ L)
      linarith
    have : (k : ℝ) < (L : ℝ) := by linarith
    exact_mod_cast this
  have hLk_ge_Ns : max N_s 1 ≤ L - k := by
    have hcast : ((L - k : ℕ) : ℝ) = (L : ℝ) - (k : ℝ) := Nat.cast_sub hk_lt_L.le
    have : ((max N_s 1 : ℕ) : ℝ) ≤ ((L - k : ℕ) : ℝ) := by
      rw [hcast]
      have hL4 : 4 * ((max N_s 1 : ℕ) : ℝ) ≤ (L : ℝ) := by
        exact_mod_cast (by omega : 4 * max N_s 1 ≤ L)
      linarith
    exact_mod_cast this
  have hL_ge_Ns : N_s ≤ L := by omega
  -- Exact identity
  rw [sqrt_mul_choose_div_two_pow_eq (le_trans (le_max_right _ _) hk_ge_Ns) hk_lt_L]
  -- Factor out `exp(-d^2 / (2 L)) ≤ 1`
  set E : ℝ := Real.exp (-(d ^ 2) / (2 * (L : ℝ)))
  have hE_pos : 0 < E := Real.exp_pos _
  have hE_le : E ≤ 1 := Real.exp_le_one_iff.mpr (by
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg d)) (by positivity))
  set A : ℝ := Stirling.stirlingSeq L / (Stirling.stirlingSeq k * Stirling.stirlingSeq (L - k))
  set B : ℝ := Real.sqrt 2 / Real.sqrt (1 - u ^ 2)
  set C : ℝ := Real.exp (-((L : ℝ) / 2) * entropyRem u)
  have hrew : A * B * E * C - Real.sqrt (2 / Real.pi) * E =
      (A * B * C - Real.sqrt (2 / Real.pi)) * E := by ring
  rw [hrew, abs_mul, abs_of_pos hE_pos]
  refine (mul_le_of_le_one_right (abs_nonneg _) hE_le).trans ?_
  -- Bound `|A - 1 / √π|`
  have hst_close : ∀ m : ℕ, N_s ≤ m →
      Real.sqrt Real.pi ≤ Stirling.stirlingSeq m ∧
        Stirling.stirlingSeq m ≤ Real.sqrt Real.pi * (1 + η / 4) := fun m hm ↦ by
    have h1 : Real.sqrt Real.pi ≤ Stirling.stirlingSeq m :=
      Stirling.sqrt_pi_le_stirlingSeq (by
        by_contra h0; subst h0
        have := hN_s 0 hm
        rw [Stirling.stirlingSeq_zero, Real.dist_eq, zero_sub, abs_neg,
          abs_of_pos (Real.sqrt_pos.mpr Real.pi_pos)] at this
        have hlt := lt_of_lt_of_le this (min_le_left _ _)
        linarith [Real.sqrt_pos.mpr Real.pi_pos])
    have h2 := lt_of_lt_of_le (hN_s m hm) (min_le_right _ _)
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr h1)] at h2
    exact ⟨h1, by linarith⟩
  have hstL := hst_close L hL_ge_Ns
  have hstk := hst_close k (le_trans (le_max_left _ _) hk_ge_Ns)
  have hstLk := hst_close (L - k) (le_trans (le_max_left _ _) hLk_ge_Ns)
  have hspi_pos : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have hη_le : η ≤ 1 / 4 := min_le_left _ _
  have hA_hi : A ≤ (1 + η / 4) / Real.sqrt Real.pi := by
    dsimp [A]
    have hden_ge : Real.sqrt Real.pi * Real.sqrt Real.pi ≤
        Stirling.stirlingSeq k * Stirling.stirlingSeq (L - k) :=
      mul_le_mul hstk.left hstLk.left hspi_pos.le (hspi_pos.le.trans hstk.left)
    have hden_pos : 0 < Stirling.stirlingSeq k * Stirling.stirlingSeq (L - k) := by
      nlinarith [hstk.left, hstLk.left]
    rw [div_le_div_iff₀ hden_pos hspi_pos]
    calc Stirling.stirlingSeq L * Real.sqrt Real.pi
        ≤ (Real.sqrt Real.pi * (1 + η / 4)) * Real.sqrt Real.pi :=
          mul_le_mul_of_nonneg_right hstL.right hspi_pos.le
      _ = (1 + η / 4) * (Real.sqrt Real.pi * Real.sqrt Real.pi) := by ring
      _ ≤ (1 + η / 4) * (Stirling.stirlingSeq k * Stirling.stirlingSeq (L - k)) :=
          mul_le_mul_of_nonneg_left hden_ge (by linarith)
  have hA_lo : (1 - η) / Real.sqrt Real.pi ≤ A := by
    dsimp [A]
    have hden_le : Stirling.stirlingSeq k * Stirling.stirlingSeq (L - k) ≤
        Real.sqrt Real.pi * Real.sqrt Real.pi * (1 + η / 4) ^ 2 := by
      calc Stirling.stirlingSeq k * Stirling.stirlingSeq (L - k)
          ≤ (Real.sqrt Real.pi * (1 + η / 4)) * (Real.sqrt Real.pi * (1 + η / 4)) :=
            mul_le_mul hstk.right hstLk.right (hspi_pos.le.trans hstLk.left) (by positivity)
        _ = Real.sqrt Real.pi * Real.sqrt Real.pi * (1 + η / 4) ^ 2 := by ring
    have hden_pos : 0 < Stirling.stirlingSeq k * Stirling.stirlingSeq (L - k) := by
      nlinarith [hstk.left, hstLk.left]
    rw [div_le_div_iff₀ hspi_pos hden_pos]
    have hprod_le : (1 - η) * (1 + η / 4) ^ 2 ≤ 1 := by
      have h1 : 0 ≤ η * (1 / 2 + 7 / 16 * η + 1 / 16 * η ^ 2) := by positivity
      linarith
    calc (1 - η) * (Stirling.stirlingSeq k * Stirling.stirlingSeq (L - k))
        ≤ (1 - η) * (Real.sqrt Real.pi * Real.sqrt Real.pi * (1 + η / 4) ^ 2) :=
          mul_le_mul_of_nonneg_left hden_le (by linarith)
      _ = ((1 - η) * (1 + η / 4) ^ 2) * (Real.sqrt Real.pi * Real.sqrt Real.pi) := by ring
      _ ≤ 1 * (Real.sqrt Real.pi * Real.sqrt Real.pi) :=
          mul_le_mul_of_nonneg_right hprod_le (by positivity)
      _ = Real.sqrt Real.pi * Real.sqrt Real.pi := one_mul _
      _ ≤ Stirling.stirlingSeq L * Real.sqrt Real.pi :=
          mul_le_mul_of_nonneg_right hstL.left hspi_pos.le
  -- Bound `B = √2 / √(1 - u^2)`
  have hu2_le : u ^ 2 ≤ η := by
    have h1 : u ^ 2 ≤ M ^ 2 / (L : ℝ) := by
      calc u ^ 2 = |u| ^ 2 := (sq_abs u).symm
        _ ≤ (M / Real.sqrt (L : ℝ)) ^ 2 := by
            exact pow_le_pow_left₀ (abs_nonneg _) hu_le_div 2
        _ = M ^ 2 / (L : ℝ) := by rw [div_pow, Real.sq_sqrt hL_pos.le]
    have h2 : M ^ 2 / (L : ℝ) ≤ η := by
      rw [div_le_iff₀ hL_pos]
      exact ((div_lt_iff₀ hη_pos).mp hM2η).le.trans_eq (mul_comm _ _)
    exact h1.trans h2
  have h1mu2_pos : 0 < 1 - u ^ 2 := by linarith
  have hB_lo : Real.sqrt 2 ≤ B := by
    dsimp [B]
    have hsq_le : Real.sqrt (1 - u ^ 2) ≤ 1 :=
      (Real.sqrt_le_sqrt (by linarith [sq_nonneg u])).trans_eq Real.sqrt_one
    exact (le_div_iff₀ (Real.sqrt_pos.mpr h1mu2_pos)).mpr
      (mul_le_of_le_one_right (Real.sqrt_nonneg 2) hsq_le)
  have hB_hi : B ≤ Real.sqrt 2 * (1 + η) := by
    dsimp [B]
    rw [div_le_iff₀ (Real.sqrt_pos.mpr h1mu2_pos)]
    have hprod2 : 1 ≤ (1 + η) * Real.sqrt (1 - u ^ 2) := by
      have hcube1 : 1 ≤ (1 + η) ^ 2 * (1 - η) := by
        have hpos : 0 ≤ η * (1 - η - η ^ 2) :=
          mul_nonneg hη_pos.le (by nlinarith [hη_pos, hη_le])
        linarith
      have hcube : 1 ≤ (1 + η) ^ 2 * (1 - u ^ 2) :=
        hcube1.trans (mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _))
      calc 1 = Real.sqrt 1 := Real.sqrt_one.symm
        _ ≤ Real.sqrt ((1 + η) ^ 2 * (1 - u ^ 2)) := Real.sqrt_le_sqrt hcube
        _ = (1 + η) * Real.sqrt (1 - u ^ 2) := by
            rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by linarith)]
    calc Real.sqrt 2 = Real.sqrt 2 * 1 := (mul_one _).symm
      _ ≤ Real.sqrt 2 * ((1 + η) * Real.sqrt (1 - u ^ 2)) :=
          mul_le_mul_of_nonneg_left hprod2 (Real.sqrt_nonneg _)
      _ = Real.sqrt 2 * (1 + η) * Real.sqrt (1 - u ^ 2) := by ring
  -- Bound `C = exp(-(L/2) * entropyRem u)`
  have hrem := entropyRem_bounds hu_half
  have hC_le : C ≤ 1 :=
    Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) hrem.left)
  have hC_ge : 1 - η ≤ C := by
    dsimp [C]
    have hexp_le : ((L : ℝ) / 2) * entropyRem u ≤ η := by
      have hu4 : u ^ 4 ≤ M ^ 4 / (L : ℝ) ^ 2 := by
        have h1 : u ^ 2 ≤ M ^ 2 / (L : ℝ) := by
          calc u ^ 2 = |u| ^ 2 := (sq_abs u).symm
            _ ≤ (M / Real.sqrt (L : ℝ)) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hu_le_div 2
            _ = M ^ 2 / (L : ℝ) := by rw [div_pow, Real.sq_sqrt hL_pos.le]
        calc u ^ 4 = (u ^ 2) ^ 2 := by ring
          _ ≤ (M ^ 2 / (L : ℝ)) ^ 2 := pow_le_pow_left₀ (sq_nonneg u) h1 2
          _ = M ^ 4 / (L : ℝ) ^ 2 := by ring
      have hbound : ((L : ℝ) / 2) * (M ^ 4 / (L : ℝ) ^ 2) ≤ η := by
        have : ((L : ℝ) / 2) * (M ^ 4 / (L : ℝ) ^ 2) = M ^ 4 / (2 * (L : ℝ)) := by
          field_simp [hL_pos.ne']
        rw [this, div_le_iff₀ (by positivity)]
        have := ((div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * η)).mp hM4η).le
        linarith
      exact (mul_le_mul_of_nonneg_left (hrem.right.trans hu4) (by positivity)).trans hbound
    calc 1 - η ≤ 1 + (-((L : ℝ) / 2) * entropyRem u) := by linarith
      _ ≤ Real.exp (-((L : ℝ) / 2) * entropyRem u) := by
          simpa [add_comm] using Real.add_one_le_exp (-((L : ℝ) / 2) * entropyRem u)
  -- Combine bounds on `A * B * C`
  have hsqrt2pi : Real.sqrt 2 / Real.sqrt Real.pi = Real.sqrt (2 / Real.pi) :=
    (Real.sqrt_div (by norm_num) Real.pi).symm
  have hABC_hi : A * B * C ≤ Real.sqrt (2 / Real.pi) * (1 + 2 * η) := by
    have hA_nn : 0 ≤ A := (div_nonneg (by linarith) hspi_pos.le).trans hA_lo
    have hB_nn : 0 ≤ B := (Real.sqrt_nonneg 2).trans hB_lo
    have hη_quad : (1 + η / 4) * (1 + η) ≤ 1 + 2 * η := by
      have : η ^ 2 ≤ η := by
        calc η ^ 2 = η * η := sq η
          _ ≤ η * 1 := mul_le_mul_of_nonneg_left (by linarith) hη_pos.le
          _ = η := mul_one η
      linarith
    calc A * B * C ≤ A * B * 1 := mul_le_mul_of_nonneg_left hC_le (mul_nonneg hA_nn hB_nn)
      _ = A * B := mul_one _
      _ ≤ ((1 + η / 4) / Real.sqrt Real.pi) * (Real.sqrt 2 * (1 + η)) :=
          mul_le_mul hA_hi hB_hi hB_nn (by positivity)
      _ = (Real.sqrt 2 / Real.sqrt Real.pi) * ((1 + η / 4) * (1 + η)) := by ring
      _ ≤ Real.sqrt (2 / Real.pi) * (1 + 2 * η) := by
          rw [hsqrt2pi]
          exact mul_le_mul_of_nonneg_left hη_quad (Real.sqrt_nonneg _)
  have hABC_lo : Real.sqrt (2 / Real.pi) * (1 - 2 * η) ≤ A * B * C := by
    have h1m_nn : 0 ≤ 1 - η := by linarith
    have hη_sq : 1 - 2 * η ≤ (1 - η) * (1 - η) := by
      have := sq_nonneg η
      linarith
    calc Real.sqrt (2 / Real.pi) * (1 - 2 * η)
        ≤ Real.sqrt (2 / Real.pi) * ((1 - η) * (1 - η)) :=
          mul_le_mul_of_nonneg_left hη_sq (Real.sqrt_nonneg _)
      _ = ((1 - η) / Real.sqrt Real.pi) * Real.sqrt 2 * (1 - η) := by rw [← hsqrt2pi]; ring
      _ ≤ A * B * C :=
          mul_le_mul (mul_le_mul hA_lo hB_lo (Real.sqrt_nonneg 2)
              ((div_nonneg h1m_nn hspi_pos.le).trans hA_lo))
            hC_ge h1m_nn (mul_nonneg ((div_nonneg h1m_nn hspi_pos.le).trans hA_lo)
              ((Real.sqrt_nonneg 2).trans hB_lo))
  have hη_eps : 2 * Real.sqrt (2 / Real.pi) * η ≤ ε := by
    have h1 : η ≤ ε / (10 * (Real.sqrt (2 / Real.pi) + 2)) := min_le_right _ _
    have hden_pos : 0 < 10 * (Real.sqrt (2 / Real.pi) + 2) := by positivity
    have h2 : η * (10 * (Real.sqrt (2 / Real.pi) + 2)) ≤ ε := (le_div_iff₀ hden_pos).mp h1
    have h3 : 2 * Real.sqrt (2 / Real.pi) ≤ 10 * (Real.sqrt (2 / Real.pi) + 2) := by
      linarith only [Real.sqrt_nonneg (2 / Real.pi)]
    calc 2 * Real.sqrt (2 / Real.pi) * η
        = η * (2 * Real.sqrt (2 / Real.pi)) := mul_comm _ _
      _ ≤ η * (10 * (Real.sqrt (2 / Real.pi) + 2)) := mul_le_mul_of_nonneg_left h3 hη_pos.le
      _ ≤ ε := h2
  rw [abs_le]
  constructor
  · linarith only [hABC_lo, hη_eps]
  · linarith only [hABC_hi, hη_eps]

/-- Catalan asymptotic: `(2 * n) * √(2 * n) * (catalan n / 2 ^ (2 * n)) → 4 / √(2 * π)`. -/
theorem tendsto_catalan_scaled :
    Tendsto
      (fun n : ℕ ↦ (2 * (n : ℝ)) * Real.sqrt (2 * (n : ℝ)) * ((catalan n : ℝ) / 2 ^ (2 * n)))
      atTop (𝓝 (4 / Real.sqrt (2 * Real.pi))) := by
  have hmid : Tendsto
      (fun n : ℕ ↦ Real.sqrt (2 * (n : ℝ)) * (((2 * n).choose n : ℝ) / 2 ^ (2 * n)))
      atTop (𝓝 (Real.sqrt (2 / Real.pi))) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨L₀, hL₀⟩ := uniform_deMoivre_laplace 0 le_rfl (ε / 2) (by positivity)
    refine ⟨L₀, fun n hn ↦ ?_⟩
    have h := hL₀ (2 * n) (by omega) n (by push_cast; simp)
    have hcast : ((2 * n : ℕ) : ℝ) = 2 * (n : ℝ) := by push_cast; ring
    rw [hcast] at h
    have h0 : 2 * (n : ℝ) - 2 * (n : ℝ) = 0 := sub_self _
    rw [h0, zero_pow two_ne_zero, neg_zero, zero_div, Real.exp_zero, mul_one] at h
    rw [Real.dist_eq]
    linarith
  have hratio : Tendsto (fun n : ℕ ↦ (2 * (n : ℝ)) / ((n : ℝ) + 1)) atTop (𝓝 2) := by
    have h1 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
      tendsto_one_div_atTop_nhds_zero_nat
    have h2 : Tendsto (fun n : ℕ ↦ (2 : ℝ) / (1 + (1 : ℝ) / (n : ℝ))) atTop (𝓝 (2 / (1 + 0))) :=
      tendsto_const_nhds.div (tendsto_const_nhds.add h1) (by norm_num)
    simp only [add_zero, div_one] at h2
    refine h2.congr' (Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩)
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    field_simp [hn_pos.ne']
  have hprod := hratio.mul hmid
  have hlim : 2 * Real.sqrt (2 / Real.pi) = 4 / Real.sqrt (2 * Real.pi) := by
    have h1 : Real.sqrt (2 / Real.pi) = Real.sqrt 2 / Real.sqrt Real.pi :=
      Real.sqrt_div (by norm_num) Real.pi
    have h2 : Real.sqrt (2 * Real.pi) = Real.sqrt 2 * Real.sqrt Real.pi :=
      Real.sqrt_mul (by norm_num) Real.pi
    rw [h1, h2]
    have hsq2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    field_simp [(Real.sqrt_pos.mpr two_pos).ne', (Real.sqrt_pos.mpr Real.pi_pos).ne']
    nlinarith [hsq2]
  rw [hlim] at hprod
  refine hprod.congr fun n ↦ ?_
  have hcat : ((n : ℝ) + 1) * (catalan n : ℝ) = ((2 * n).choose n : ℝ) := by
    have h := succ_mul_catalan_eq_centralBinom n
    rw [Nat.centralBinom_eq_two_mul_choose] at h
    exact_mod_cast h
  have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
  have hcat_div : (catalan n : ℝ) = ((2 * n).choose n : ℝ) / ((n : ℝ) + 1) :=
    eq_div_of_mul_eq hn1 (by linarith)
  rw [hcat_div]
  ring

end PaperLib.BrownianExcursion

end
