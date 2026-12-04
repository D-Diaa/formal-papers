module

public import PaperLib.Combinatorics.Ramsey.Syndetic
public import PaperLib.Computability.Primrec.KalmarElementary
public import Mathlib.Data.Nat.Log

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Interval
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Finite Brown's Lemma, Brown Numbers, Ardal's Bound, and Non-Elementary Growth

This module develops finite Brown's lemma and the quantitative theory of Brown numbers `B_f(r)` on
canonical `Fin n → Fin r` colorings and `Finset ℕ` monochromatic sets:

1. **Finite Brown Ramsey predicate and Brown numbers**: `Nat.IsBrownRamsey`,
   `Nat.exists_isBrownRamsey` (via the Landman--Robertson color-avoidance recursion
   `Nat.brownIter`), and `Nat.brownNumber` with threshold characterizations, monotonicity in both
   the threshold function and color count, and small-value evaluations.
2. **Ardal's linear upper bound**: using the piecewise-linear lower-bound function `Nat.ardalL1`
   and strong induction on cardinality over relative intervals, we prove
   `Nat.brownNumber_mul_le`: `B_{d ↦ m * d}(r) ≤ r * (2 ^ (m * r) - m * r) + 1`.
3. **Relative-interval characterization and exponential lower bound**: we characterize
   `n < B_f(r)` via `Finset.HasIntervalBound`, establish shift invariance and separated
   shift-union closure, construct the explicit inductive block coloring
   `Nat.expLowerColoring s : Fin (Nat.expLowerLength s) → Fin (2 ^ s)` with its three-property
   inductive invariant `Nat.expLowerFiber_spec`, prove
   `Nat.expTowerTwo_log_lt_brownNumber_two_pow`, `Nat.not_kalmarElementary₁_expTowerTwo_log`, and
   `Nat.not_kalmarElementary₁_brownNumber_two_pow`, and provide non-vacuity and non-tautology
   witnesses.

## Main declarations

- `Nat.IsBrownRamsey`, `Nat.isBrownRamsey_def`, `Nat.isBrownRamsey_iff`,
  `Nat.IsBrownRamsey.mono_right`, `Nat.IsBrownRamsey.of_le_colors`,
  `Nat.brownIter`, `Nat.brownIter_def`, `Nat.isBrownRamsey_brownIter`,
  `Nat.exists_isBrownRamsey`.
- `Nat.brownNumber`, `Nat.brownNumber_def`, `Nat.brownNumber_zero`,
  `Nat.isBrownRamsey_brownNumber`, `Nat.brownNumber_le`, `Nat.brownNumber_le_iff`,
  `Nat.lt_brownNumber_iff`, `Nat.one_le_brownNumber`, `Nat.brownNumber_mono_left`,
  `Nat.brownNumber_mono_right`, `Nat.brownNumber_one`, `Nat.expTowerTwo_le_brownIter_two_pow`.
- `Nat.ardalL1`, `Nat.ardalL1_def`, `Nat.ardalL1_add_le`, `Nat.brownNumber_mul_le`.
- `Finset.HasIntervalBound`, `Finset.hasIntervalBound_def`, `Finset.hasIntervalBound_iff`,
  `Nat.lt_brownNumber_iff_exists_forall_hasIntervalBound`,
  `Nat.expLowerLength`, `Nat.expLowerLength_def`, `Nat.expLowerSum`, `Nat.expLowerSum_def`,
  `Nat.expLowerColoring`, `Nat.expLowerColoring_def`, `Nat.expLowerFiber`,
  `Nat.expLowerFiber_def`, `Nat.expLowerFiber_spec`,
  `Nat.not_kalmarElementary₁_expTowerTwo_log`,
  `Nat.expTowerTwo_log_lt_brownNumber_two_pow`,
  `Nat.not_kalmarElementary₁_brownNumber_two_pow`.
-/

@[expose] public section

open scoped Finset

/-! ### 1. Finite Brown's lemma and Brown numbers -/

namespace Nat

/-- A domain size `n` is a finite Brown Ramsey threshold for gap-cardinality function `f : ℕ → ℕ`
and `r` colors if every coloring `c : Fin n → Fin r` admits a monochromatic subset `H : Finset ℕ`
inside `{0, ..., n - 1}` satisfying `f H.gapSize < H.card`. -/
def IsBrownRamsey (f : ℕ → ℕ) (r n : ℕ) : Prop :=
  ∀ c : Fin n → Fin r,
    ∃ (i : Fin r) (H : Finset ℕ), (∀ x ∈ H, ∃ hx : x < n, c ⟨x, hx⟩ = i) ∧ f H.gapSize < H.card

/-- Definitional equality for `Nat.IsBrownRamsey`. -/
theorem isBrownRamsey_def (f : ℕ → ℕ) (r n : ℕ) :
    IsBrownRamsey f r n =
      (∀ c : Fin n → Fin r,
        ∃ (i : Fin r) (H : Finset ℕ),
          (∀ x ∈ H, ∃ hx : x < n, c ⟨x, hx⟩ = i) ∧ f H.gapSize < H.card) := rfl

@[simp, grind =] theorem isBrownRamsey_iff {f : ℕ → ℕ} {r n : ℕ} :
    IsBrownRamsey f r n ↔
      ∀ c : Fin n → Fin r,
        ∃ (i : Fin r) (H : Finset ℕ),
          (∀ x ∈ H, ∃ hx : x < n, c ⟨x, hx⟩ = i) ∧ f H.gapSize < H.card := Iff.rfl

/-- Upward monotonicity of `Nat.IsBrownRamsey` in the domain size `n`. -/
theorem IsBrownRamsey.mono_right {f : ℕ → ℕ} {r m n : ℕ}
    (h : IsBrownRamsey f r m) (hmn : m ≤ n) : IsBrownRamsey f r n := by
  intro c
  obtain ⟨i, H, hH, hcard⟩ := h (fun x ↦ c (Fin.castLE hmn x))
  exact ⟨i, H, fun x hx ↦ let ⟨hxm, hcx⟩ := hH x hx; ⟨lt_of_lt_of_le hxm hmn, hcx⟩, hcard⟩

/-- Monotonicity of `Nat.IsBrownRamsey` in the threshold function `f`. -/
theorem IsBrownRamsey.mono_left {f g : ℕ → ℕ} {r n : ℕ}
    (hfg : ∀ d, f d ≤ g d) (h : IsBrownRamsey g r n) : IsBrownRamsey f r n := by
  intro c
  obtain ⟨i, H, hH, hcard⟩ := h c
  exact ⟨i, H, hH, lt_of_le_of_lt (hfg H.gapSize) hcard⟩

/-- Decreasing the number of colors preserves `Nat.IsBrownRamsey`. -/
theorem IsBrownRamsey.of_le_colors {f : ℕ → ℕ} {r₁ r₂ n : ℕ}
    (hr : r₁ ≤ r₂) (h : IsBrownRamsey f r₂ n) : IsBrownRamsey f r₁ n := by
  intro c
  obtain ⟨i₂, H, hH, hcard⟩ := h (fun x ↦ Fin.castLE hr (c x))
  obtain ⟨x₀, hx₀⟩ : H.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨hx₀n, hcx₀⟩ := hH x₀ hx₀
  refine ⟨c ⟨x₀, hx₀n⟩, H, fun x hx ↦ ?_, hcard⟩
  obtain ⟨hxn, hcx⟩ := hH x hx
  exact ⟨hxn, Fin.castLE_injective hr (hcx.trans hcx₀.symm)⟩

/-- `n = 0` is never a Brown Ramsey threshold. -/
theorem not_isBrownRamsey_zero (f : ℕ → ℕ) (r : ℕ) : ¬ IsBrownRamsey f r 0 := by
  intro h
  obtain ⟨_, H, hH, hcard⟩ := h Fin.elim0
  have hemp : H = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun x hx ↦
    Nat.not_lt_zero x (hH x hx).1
  rw [hemp] at hcard
  simp at hcard

/-- Explicit Landman--Robertson primitive recursive upper bound `n_r` for finite Brown's lemma:
`brownIter f 0 = 0`, `brownIter f 1 = f 1 + 1`, and
`brownIter f (r + 2) = (r + 2) * max_{k ≤ brownIter f (r + 1)} f k + 1`. -/
def brownIter (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | 1 => f 1 + 1
  | r + 2 => (r + 2) * ((Finset.range (brownIter f (r + 1) + 1)).sup f) + 1

/-- Definitional equality for `Nat.brownIter`. -/
theorem brownIter_def (f : ℕ → ℕ) (r : ℕ) :
    brownIter f r = match r with
      | 0 => 0
      | 1 => f 1 + 1
      | r + 2 => (r + 2) * ((Finset.range (brownIter f (r + 1) + 1)).sup f) + 1 := by
  cases r with
  | zero => rfl
  | succ r => cases r <;> rfl

@[simp, grind =] theorem brownIter_zero (f : ℕ → ℕ) : brownIter f 0 = 0 := rfl

@[simp, grind =] theorem brownIter_one (f : ℕ → ℕ) : brownIter f 1 = f 1 + 1 := rfl

@[simp, grind =] theorem brownIter_add_two (f : ℕ → ℕ) (r : ℕ) :
    brownIter f (r + 2) = (r + 2) * ((Finset.range (brownIter f (r + 1) + 1)).sup f) + 1 := rfl

private lemma one_le_brownIter {f : ℕ → ℕ} {r : ℕ} (hr : 0 < r) : 1 ≤ brownIter f r := by
  cases r with
  | zero => omega
  | succ r => cases r <;> simp [brownIter]

private def avoidColor {r : ℕ} (hr : 0 < r) (i c : Fin (r + 1)) : Fin r :=
  ⟨if c.1 < i.1 then c.1 else c.1 - 1, by split_ifs <;> omega⟩

private def insertColor {r : ℕ} (i : Fin (r + 1)) (j : Fin r) : Fin (r + 1) :=
  ⟨if j.1 < i.1 then j.1 else j.1 + 1, by split_ifs <;> omega⟩

private lemma insertColor_avoidColor {r : ℕ} (hr : 0 < r) (i c : Fin (r + 1)) (hc : c ≠ i) :
    insertColor i (avoidColor hr i c) = c := by
  have hne : c.1 ≠ i.1 := fun h ↦ hc (Fin.ext h)
  ext; dsimp only [insertColor, avoidColor]; split_ifs <;> omega

/-- **Landman--Robertson recursion**: for every `f : ℕ → ℕ` and `r > 0`, `brownIter f r` satisfies
`Nat.IsBrownRamsey f r (brownIter f r)`. -/
theorem isBrownRamsey_brownIter (f : ℕ → ℕ) {r : ℕ} (hr : 0 < r) :
    IsBrownRamsey f r (brownIter f r) := by
  induction r with
  | zero => omega
  | succ r ih =>
    rcases r with _ | r
    · intro c
      refine ⟨⟨0, Nat.zero_lt_one⟩, Finset.range (f 1 + 1), ?_, ?_⟩
      · intro x hx
        exact ⟨Finset.mem_range.mp hx, Fin.ext (by omega)⟩
      · have heq : Finset.range (f 1 + 1) = Finset.Ico 0 (f 1 + 1) := by ext x; simp
        rw [heq, Finset.gapSize_Ico, Nat.card_Ico]; omega
    · have hr_pos : 0 < r + 1 := Nat.succ_pos r
      have ihm := ih hr_pos
      set m := brownIter f (r + 1)
      let M := (Finset.range (m + 1)).sup f
      set N := brownIter f (r + 2)
      have hm_ge : 1 ≤ m := one_le_brownIter hr_pos
      have hN_eq : N = (r + 2) * M + 1 := brownIter_add_two f r
      intro c
      let H : Fin (r + 2) → Finset ℕ := fun i ↦
        (Finset.range N).filter fun x ↦ ∃ hx : x < N, c ⟨x, hx⟩ = i
      by_cases hgap : ∃ i : Fin (r + 2), m < (H i).gapSize
      · rcases hgap with ⟨i, hi_gap⟩
        have hnot_bg : ¬ (H i).HasBoundedGaps m := by
          rw [← Finset.gapSize_le_iff_of_one_le hm_ge]; omega
        rw [Finset.hasBoundedGaps_iff] at hnot_bg
        push Not at hnot_bg
        rcases hnot_bg with ⟨x, hx, y, hy, hxy, hcons, hdiff⟩
        have hyN : y < N := Finset.mem_range.mp (Finset.mem_filter.mp hy).1
        let a := x + 1
        have haN : a + m ≤ N := by omega
        have havoid : ∀ k : Fin m, c ⟨a + k.1, by omega⟩ ≠ i := fun k hck ↦ by
          have hlt := hcons (a + k.1)
            (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ⟨by omega, hck⟩⟩)
            (by omega)
          omega
        let c' : Fin m → Fin (r + 1) := fun k ↦ avoidColor hr_pos i (c ⟨a + k.1, by omega⟩)
        obtain ⟨j, K, hK, hK_card⟩ := ihm c'
        refine ⟨insertColor i j, K.image (a + ·), ?_, ?_⟩
        · intro z hz
          rcases Finset.mem_image.mp hz with ⟨k, hk, rfl⟩
          obtain ⟨hkm, hck⟩ := hK k hk
          refine ⟨by omega, ?_⟩
          have h1 := insertColor_avoidColor hr_pos i (c ⟨a + k, by omega⟩) (havoid ⟨k, hkm⟩)
          simpa [c', hck] using h1.symm
        · rw [Finset.gapSize_image_add_left,
            Finset.card_image_of_injective K (add_right_injective a)]
          exact hK_card
      · push Not at hgap
        have hsum_card : ∑ i : Fin (r + 2), (H i).card = N := by
          have hbij : ∀ i : Fin (r + 2),
              (H i).card = (Finset.univ.filter (fun x : Fin N ↦ c x = i)).card := fun i ↦
            Finset.card_bij (fun x hx ↦ ⟨x, Finset.mem_range.mp (Finset.mem_filter.mp hx).1⟩)
              (fun _ hx ↦ let ⟨_, hc⟩ := (Finset.mem_filter.mp hx).2;
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩)
              (fun _ _ _ _ h ↦ congrArg Fin.val h)
              (fun y hy ↦ ⟨y.1, Finset.mem_filter.mpr
                ⟨Finset.mem_range.mpr y.2, ⟨y.2, (Finset.mem_filter.mp hy).2⟩⟩, rfl⟩)
          simp_rw [hbij]
          have h := Finset.card_eq_sum_card_fiberwise
            (f := c) (s := (Finset.univ : Finset (Fin N))) (t := Finset.univ)
            (fun x _ ↦ Finset.mem_univ (c x))
          simpa using h.symm
        have hex_i : ∃ i : Fin (r + 2), M < (H i).card := by
          by_contra hle; push Not at hle
          have hsum_le : ∑ i : Fin (r + 2), (H i).card ≤ (r + 2) * M := calc
            ∑ i : Fin (r + 2), (H i).card ≤ ∑ _i : Fin (r + 2), M :=
              Finset.sum_le_sum fun i _ ↦ hle i
            _ = (r + 2) * M := by simp
          omega
        rcases hex_i with ⟨i, hi_card⟩
        refine ⟨i, H i, fun x hx ↦ (Finset.mem_filter.mp hx).2, ?_⟩
        have hf_le : f (H i).gapSize ≤ M :=
          Finset.le_sup (f := f) (Finset.mem_range.mpr (by have := hgap i; omega))
        omega

/-- **Finite Brown's lemma**: for every `f : ℕ → ℕ` and `r > 0`, there exists a finite Brown
Ramsey threshold `n` satisfying `Nat.IsBrownRamsey f r n`. -/
theorem exists_isBrownRamsey (f : ℕ → ℕ) {r : ℕ} (hr : 0 < r) :
    ∃ n : ℕ, IsBrownRamsey f r n :=
  ⟨brownIter f r, isBrownRamsey_brownIter f hr⟩

/-- **Brown's number** `B_f(r)`: for `r > 0`, the least `n` such that `Nat.IsBrownRamsey f r n`,
and `0` when `r = 0`. -/
noncomputable def brownNumber (f : ℕ → ℕ) (r : ℕ) : ℕ :=
  if h : 0 < r then @Nat.find _ (Classical.decPred _) (exists_isBrownRamsey f h) else 0

/-- Definitional equality for `Nat.brownNumber`. -/
theorem brownNumber_def (f : ℕ → ℕ) (r : ℕ) :
    brownNumber f r =
      if h : 0 < r then @Nat.find _ (Classical.decPred _) (exists_isBrownRamsey f h) else 0 := rfl

/-- At `r = 0`, `Nat.brownNumber f 0 = 0`. -/
@[simp, grind =] theorem brownNumber_zero (f : ℕ → ℕ) : brownNumber f 0 = 0 := by
  rw [brownNumber_def]
  exact dite_eq_right_iff.mpr fun h ↦ absurd h (Nat.lt_irrefl 0)

/-- Attainment: for `r > 0`, `brownNumber f r` satisfies `Nat.IsBrownRamsey f r`. -/
theorem isBrownRamsey_brownNumber (f : ℕ → ℕ) {r : ℕ} (hr : 0 < r) :
    IsBrownRamsey f r (brownNumber f r) := by
  have heq : brownNumber f r = @Nat.find _ (Classical.decPred _) (exists_isBrownRamsey f hr) := by
    rw [brownNumber_def]
    split_ifs
    rfl
  rw [heq]
  exact @Nat.find_spec _ (Classical.decPred _) (exists_isBrownRamsey f hr)

/-- Minimality: every Brown Ramsey threshold `n` upper-bounds `brownNumber f r`. -/
theorem brownNumber_le {f : ℕ → ℕ} {r n : ℕ} (h : IsBrownRamsey f r n) :
    brownNumber f r ≤ n := by
  by_cases hr : 0 < r
  · have heq : brownNumber f r =
        @Nat.find _ (Classical.decPred _) (exists_isBrownRamsey f hr) := by
      rw [brownNumber_def]
      split_ifs
      rfl
    rw [heq]
    exact @Nat.find_min' _ (Classical.decPred _) (exists_isBrownRamsey f hr) _ h
  · have hr0 : r = 0 := by omega
    subst hr0; simp

/-- Threshold equivalence: for `r > 0`, `brownNumber f r ≤ n ↔ IsBrownRamsey f r n`. -/
theorem brownNumber_le_iff {f : ℕ → ℕ} {r n : ℕ} (hr : 0 < r) :
    brownNumber f r ≤ n ↔ IsBrownRamsey f r n :=
  ⟨fun h ↦ (isBrownRamsey_brownNumber f hr).mono_right h, brownNumber_le⟩

/-- Strict lower-bound characterization: for `r > 0`, `n < B_f(r) ↔ ¬ IsBrownRamsey f r n`. -/
theorem lt_brownNumber_iff {f : ℕ → ℕ} {r n : ℕ} (hr : 0 < r) :
    n < brownNumber f r ↔ ¬ IsBrownRamsey f r n := by
  rw [← not_le, brownNumber_le_iff hr]

/-- For `r > 0`, `1 ≤ brownNumber f r`. -/
theorem one_le_brownNumber (f : ℕ → ℕ) {r : ℕ} (hr : 0 < r) : 1 ≤ brownNumber f r := by
  by_contra h
  have h0 : brownNumber f r = 0 := by omega
  have hbr := isBrownRamsey_brownNumber f hr
  rw [h0] at hbr
  exact not_isBrownRamsey_zero f r hbr

/-- Monotonicity of `Nat.brownNumber` in the threshold function `f`. -/
theorem brownNumber_mono_left {f g : ℕ → ℕ} (hfg : ∀ d, f d ≤ g d) (r : ℕ) :
    brownNumber f r ≤ brownNumber g r := by
  by_cases hr : 0 < r
  · exact brownNumber_le ((isBrownRamsey_brownNumber g hr).mono_left hfg)
  · have hr0 : r = 0 := by omega
    subst hr0; simp

/-- Monotonicity of `Nat.brownNumber` in the number of colors `r > 0`. -/
theorem brownNumber_mono_right (f : ℕ → ℕ) {r₁ r₂ : ℕ} (hr₁ : 0 < r₁) (hrr : r₁ ≤ r₂) :
    brownNumber f r₁ ≤ brownNumber f r₂ :=
  brownNumber_le ((isBrownRamsey_brownNumber f (lt_of_lt_of_le hr₁ hrr)).of_le_colors hrr)

/-- Exact evaluation at `r = 1`: `B_f(1) = f 1 + 1` whenever `f 1 ≤ f d` for all `d ≥ 1`. -/
theorem brownNumber_one {f : ℕ → ℕ} (hf : ∀ d ≥ 1, f 1 ≤ f d) :
    brownNumber f 1 = f 1 + 1 := by
  apply le_antisymm
  · exact brownNumber_le (isBrownRamsey_brownIter f Nat.zero_lt_one)
  · by_contra hlt; push Not at hlt
    obtain ⟨_, H, hH, hcard⟩ :=
      isBrownRamsey_brownNumber f Nat.zero_lt_one (fun _ ↦ ⟨0, Nat.zero_lt_one⟩)
    have hle : H.card ≤ brownNumber f 1 :=
      le_trans (Finset.card_le_card (t := Finset.range (brownNumber f 1)) fun x hx ↦
        Finset.mem_range.mpr (hH x hx).1) (by simp)
    have hf1 : f 1 ≤ f H.gapSize := hf H.gapSize (Finset.gapSize_pos H)
    omega

/-- For `f(d) = 2 ^ d` and every `1 ≤ r`, the Landman--Robertson upper bound `brownIter f r` grows
at least as fast as the exponential tower `expTowerTwo r`. -/
theorem expTowerTwo_le_brownIter_two_pow {r : ℕ} (hr : 1 ≤ r) :
    expTowerTwo r ≤ brownIter (fun d ↦ 2 ^ d) r := by
  induction r, hr using Nat.le_induction with
  | base => rw [expTowerTwo_succ, expTowerTwo_zero, brownIter_one]; omega
  | succ k hk ih =>
    rcases k with _ | k
    · omega
    · rw [expTowerTwo_succ, brownIter_add_two]
      have h1 : 2 ^ expTowerTwo (k + 1) ≤ 2 ^ brownIter (fun d ↦ 2 ^ d) (k + 1) :=
        Nat.pow_le_pow_right (by decide) ih
      have h2 : 2 ^ brownIter (fun d ↦ 2 ^ d) (k + 1) ≤
          (Finset.range (brownIter (fun d ↦ 2 ^ d) (k + 1) + 1)).sup (fun d ↦ 2 ^ d) :=
        Finset.le_sup (f := fun d ↦ 2 ^ d) (Finset.mem_range.mpr (Nat.lt_succ_self _))
      have h3 := le_trans h1 h2
      nlinarith

/-! ### 2. Ardal's linear upper bound -/

/-- Piecewise-linear lower-bound function `L₁(k) = max_{0 ≤ s ≤ k} ((s + 1) * k - 2 ^ s)` used in
Ardal's proof of the exponential upper bound for linear Brown numbers. -/
def ardalL1 (k : ℕ) : ℕ :=
  (Finset.range (k + 1)).sup fun s ↦ (s + 1) * k - 2 ^ s

/-- Definitional equality for `Nat.ardalL1`. -/
theorem ardalL1_def (k : ℕ) :
    ardalL1 k = (Finset.range (k + 1)).sup fun s ↦ (s + 1) * k - 2 ^ s := rfl

@[simp, grind =] theorem ardalL1_zero : ardalL1 0 = 0 := by decide

@[simp, grind =] theorem ardalL1_one : ardalL1 1 = 0 := by decide

private lemma sq_le_two_pow {s : ℕ} (hs : 4 ≤ s) : s * s ≤ 2 ^ s := by
  induction s, hs using Nat.le_induction with
  | base => decide
  | succ s _ ih =>
    have hstep : (s + 1) * (s + 1) ≤ 2 * (s * s) := by nlinarith
    rw [pow_succ]; omega

private lemma mul_le_two_pow_of_lt {k s : ℕ} (hks : k < s) : (s + 1) * k ≤ 2 ^ s := by
  rcases lt_or_ge s 4 with hs4 | hs4
  · rcases s with _ | _ | _ | _ | s <;> omega
  · rcases s with _ | t
    · omega
    · have h1 : (t + 1 + 1) * k ≤ (t + 1 + 1) * t := Nat.mul_le_mul_left _ (by omega)
      have h2 : (t + 1 + 1) * t ≤ (t + 1) * (t + 1) := by nlinarith
      exact le_trans h1 (le_trans h2 (sq_le_two_pow hs4))

private lemma le_ardalL1 (k s : ℕ) : (s + 1) * k - 2 ^ s ≤ ardalL1 k := by
  rcases le_or_gt s k with hsk | hks
  · exact Finset.le_sup (f := fun t ↦ (t + 1) * k - 2 ^ t) (Finset.mem_range.mpr (by omega))
  · have := mul_le_two_pow_of_lt hks; omega

/-- Subadditivity of `Nat.ardalL1`: `ardalL1 (i + j) ≤ ardalL1 i + ardalL1 j + (i + j)`. -/
theorem ardalL1_add_le (i j : ℕ) : ardalL1 (i + j) ≤ ardalL1 i + ardalL1 j + (i + j) := by
  refine Finset.sup_le fun s _ ↦ ?_
  cases s with
  | zero => omega
  | succ t =>
    have hi : (t + 1) * i - 2 ^ t ≤ ardalL1 i := le_ardalL1 i t
    have hj : (t + 1) * j - 2 ^ t ≤ ardalL1 j := le_ardalL1 j t
    have hpow : 2 ^ (t + 1) = 2 ^ t + 2 ^ t := by rw [pow_succ]; omega
    have hmul : (t + 1 + 1) * (i + j) = (t + 1) * i + (t + 1) * j + (i + j) := by ring
    omega

private lemma ardalL1_card_le_mul_span (m : ℕ) :
    ∀ n : ℕ, ∀ I : Finset ℕ, I.card = n → ∀ hI : I.Nonempty,
      (∀ J : Finset ℕ, J.IsIntervalOf (I : Set ℕ) → J.card ≤ m * J.gapSize) →
      ardalL1 I.card ≤ m * (I.max' hI - I.min' hI) := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro I hcard hI hint
    rcases le_or_gt n 1 with hn1 | hn2
    · have hcard1 : I.card = 1 := by
        have hpos : 0 < I.card := Finset.card_pos.mpr hI
        omega
      rw [hcard1, ardalL1_one]; exact Nat.zero_le _
    · have h2 : 2 ≤ I.card := by omega
      obtain ⟨_, x, hxI, y, hyI, hxy, hcons, hgap_xy⟩ :=
        (Finset.gapSize_eq_iff_of_two_le h2).mp rfl
      set I₁ := I.filter (· ≤ x)
      set I₂ := I.filter (y ≤ ·)
      have hI₁_ne : I₁.Nonempty := ⟨x, Finset.mem_filter.mpr ⟨hxI, le_rfl⟩⟩
      have hI₂_ne : I₂.Nonempty := ⟨y, Finset.mem_filter.mpr ⟨hyI, le_rfl⟩⟩
      have hunion : I₁ ∪ I₂ = I := by
        ext z; simp only [I₁, I₂, Finset.mem_union, Finset.mem_filter]
        constructor
        · rintro (⟨hz, _⟩ | ⟨hz, _⟩) <;> exact hz
        · intro hz
          rcases le_or_gt z x with hle | hgt
          · exact Or.inl ⟨hz, hle⟩
          · refine Or.inr ⟨hz, ?_⟩
            by_contra hlt; exact hcons z hz ⟨hgt, by omega⟩
      have hdisj : Disjoint I₁ I₂ := by
        rw [Finset.disjoint_filter]; intro z _ h1 h2; omega
      have hcard_sum : I₁.card + I₂.card = I.card := by
        rw [← Finset.card_union_of_disjoint hdisj, hunion]
      have hI₁_pos : 0 < I₁.card := Finset.card_pos.mpr hI₁_ne
      have hI₂_pos : 0 < I₂.card := Finset.card_pos.mpr hI₂_ne
      have ih₁ := ih I₁.card (by omega) I₁ rfl hI₁_ne fun J hJ ↦
        hint J (hJ.trans (Finset.isIntervalOf_filter_le I x))
      have ih₂ := ih I₂.card (by omega) I₂ rfl hI₂_ne fun J hJ ↦
        hint J (hJ.trans (Finset.isIntervalOf_filter_ge I y))
      have hmin₁ : I₁.min' hI₁_ne = I.min' hI := le_antisymm
        (Finset.min'_le I₁ _ (Finset.mem_filter.mpr ⟨Finset.min'_mem I hI, Finset.min'_le I x hxI⟩))
        (Finset.min'_le I _ (Finset.mem_filter.mp (Finset.min'_mem I₁ hI₁_ne)).1)
      have hmax₁ : I₁.max' hI₁_ne = x := le_antisymm
        (Finset.mem_filter.mp (Finset.max'_mem I₁ hI₁_ne)).2
        (Finset.le_max' I₁ x (Finset.mem_filter.mpr ⟨hxI, le_rfl⟩))
      have hmin₂ : I₂.min' hI₂_ne = y := le_antisymm
        (Finset.min'_le I₂ y (Finset.mem_filter.mpr ⟨hyI, le_rfl⟩))
        (Finset.mem_filter.mp (Finset.min'_mem I₂ hI₂_ne)).2
      have hmax₂ : I₂.max' hI₂_ne = I.max' hI := le_antisymm
        (Finset.le_max' I _ (Finset.mem_filter.mp (Finset.max'_mem I₂ hI₂_ne)).1)
        (Finset.le_max' I₂ _ (Finset.mem_filter.mpr ⟨Finset.max'_mem I hI, Finset.le_max' I y hyI⟩))
      have hmin_le_x : I.min' hI ≤ x := Finset.min'_le I x hxI
      have hy_le_max : y ≤ I.max' hI := Finset.le_max' I y hyI
      have hI_self : I.card ≤ m * (y - x) := by
        rw [hgap_xy]; exact hint I (Finset.IsIntervalOf.refl I)
      have hspan_eq :
          (I₁.max' hI₁_ne - I₁.min' hI₁_ne) + (I₂.max' hI₂_ne - I₂.min' hI₂_ne) + (y - x) =
            I.max' hI - I.min' hI := by
        rw [hmin₁, hmax₁, hmin₂, hmax₂]; omega
      have hadd := ardalL1_add_le I₁.card I₂.card
      rw [hcard_sum] at hadd
      calc ardalL1 I.card
          ≤ ardalL1 I₁.card + ardalL1 I₂.card + I.card := hadd
        _ ≤ m * (I₁.max' hI₁_ne - I₁.min' hI₁_ne) +
            m * (I₂.max' hI₂_ne - I₂.min' hI₂_ne) + m * (y - x) := by omega
        _ = m * ((I₁.max' hI₁_ne - I₁.min' hI₁_ne) +
            (I₂.max' hI₂_ne - I₂.min' hI₂_ne) + (y - x)) := by ring
        _ = m * (I.max' hI - I.min' hI) := by rw [hspan_eq]

/-- **Ardal's linear upper bound**: for every `m, r : ℕ`,
`B_{d ↦ m * d}(r) ≤ r * (2 ^ (m * r) - m * r) + 1`. -/
theorem brownNumber_mul_le (m r : ℕ) :
    brownNumber (fun d ↦ m * d) r ≤ r * (2 ^ (m * r) - m * r) + 1 := by
  apply brownNumber_le
  set N := r * (2 ^ (m * r) - m * r) + 1
  intro c
  let H : Fin r → Finset ℕ := fun i ↦
    (Finset.range N).filter fun x ↦ ∃ hx : x < N, c ⟨x, hx⟩ = i
  have hsum_card : ∑ i : Fin r, (H i).card = N := by
    have hbij : ∀ i : Fin r,
        (H i).card = (Finset.univ.filter (fun x : Fin N ↦ c x = i)).card := fun i ↦
      Finset.card_bij (fun x hx ↦ ⟨x, Finset.mem_range.mp (Finset.mem_filter.mp hx).1⟩)
        (fun _ hx ↦ let ⟨_, hc⟩ := (Finset.mem_filter.mp hx).2;
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩)
        (fun _ _ _ _ h ↦ congrArg Fin.val h)
        (fun y hy ↦ ⟨y.1, Finset.mem_filter.mpr
          ⟨Finset.mem_range.mpr y.2, ⟨y.2, (Finset.mem_filter.mp hy).2⟩⟩, rfl⟩)
    simp_rw [hbij]
    have h := Finset.card_eq_sum_card_fiberwise
      (f := c) (s := (Finset.univ : Finset (Fin N))) (t := Finset.univ)
      (fun x _ ↦ Finset.mem_univ (c x))
    simpa using h.symm
  have hex_i : ∃ i : Fin r, 2 ^ (m * r) - m * r + 1 ≤ (H i).card := by
    by_contra hlt; push Not at hlt
    have hsum_le : ∑ i : Fin r, (H i).card ≤ r * (2 ^ (m * r) - m * r) := calc
      ∑ i : Fin r, (H i).card ≤ ∑ _i : Fin r, (2 ^ (m * r) - m * r) :=
        Finset.sum_le_sum fun i _ ↦ Nat.le_of_lt_succ (hlt i)
      _ = r * (2 ^ (m * r) - m * r) := by simp
    omega
  rcases hex_i with ⟨i, hi_card⟩
  have hmr_lt_pow : m * r < 2 ^ (m * r) := (m * r).lt_two_pow_self
  have hHi_ne : (H i).Nonempty := Finset.card_pos.mp (by omega)
  have hspan_le : (H i).max' hHi_ne - (H i).min' hHi_ne ≤ r * (2 ^ (m * r) - m * r) := by
    have hmax_lt : (H i).max' hHi_ne < N :=
      Finset.mem_range.mp (Finset.mem_filter.mp (Finset.max'_mem (H i) hHi_ne)).1
    omega
  have hardal_gt : m * ((H i).max' hHi_ne - (H i).min' hHi_ne) < ardalL1 (H i).card := by
    have hle := le_ardalL1 (H i).card (m * r)
    have h1 : (m * r + 1) * (2 ^ (m * r) - m * r + 1) ≤ (m * r + 1) * (H i).card :=
      Nat.mul_le_mul_left (m * r + 1) hi_card
    have h2 : m * (r * (2 ^ (m * r) - m * r)) + 1 + 2 ^ (m * r) =
        (m * r + 1) * (2 ^ (m * r) - m * r + 1) := by
      have hsub : 2 ^ (m * r) - m * r + m * r = 2 ^ (m * r) := Nat.sub_add_cancel hmr_lt_pow.le
      nlinarith
    have h3 : m * ((H i).max' hHi_ne - (H i).min' hHi_ne) ≤ m * (r * (2 ^ (m * r) - m * r)) :=
      Nat.mul_le_mul_left m hspan_le
    omega
  have hnot_all : ¬ ∀ J : Finset ℕ, J.IsIntervalOf ((H i : Finset ℕ) : Set ℕ) →
      J.card ≤ m * J.gapSize := fun hall ↦ by
    have hle := ardalL1_card_le_mul_span m (H i).card (H i) rfl hHi_ne hall; omega
  push Not at hnot_all
  rcases hnot_all with ⟨J, hJ_int, hJ_gt⟩
  have hJ_sub : J ⊆ H i := Finset.coe_subset.mp hJ_int.1
  exact ⟨i, J, fun x hx ↦ (Finset.mem_filter.mp (hJ_sub hx)).2, hJ_gt⟩

end Nat

/-! ### 3. Relative-interval characterization and non-elementary lower bound -/

namespace Finset

/-- A finite set `H : Finset ℕ` satisfies the relative-interval bound property for `f : ℕ → ℕ` if
every relative interval `I` of `H` obeys `I.card ≤ f I.gapSize`. -/
def HasIntervalBound (f : ℕ → ℕ) (H : Finset ℕ) : Prop :=
  ∀ I : Finset ℕ, I.IsIntervalOf (H : Set ℕ) → I.card ≤ f I.gapSize

/-- Definitional equality for `Finset.HasIntervalBound`. -/
theorem hasIntervalBound_def (f : ℕ → ℕ) (H : Finset ℕ) :
    H.HasIntervalBound f = (∀ I : Finset ℕ, I.IsIntervalOf (H : Set ℕ) → I.card ≤ f I.gapSize) :=
  rfl

@[simp, grind =] theorem hasIntervalBound_iff {f : ℕ → ℕ} {H : Finset ℕ} :
    H.HasIntervalBound f ↔ ∀ I : Finset ℕ, I.IsIntervalOf (H : Set ℕ) → I.card ≤ f I.gapSize :=
  Iff.rfl

/-- If `f` is monotone and `H` satisfies `HasIntervalBound f`, then every subset `S ⊆ H` obeys
`S.card ≤ f S.gapSize`. -/
theorem HasIntervalBound.card_le_of_subset {f : ℕ → ℕ} (hf : Monotone f) {H S : Finset ℕ}
    (hH : H.HasIntervalBound f) (hSH : S ⊆ H) : S.card ≤ f S.gapSize := by
  obtain ⟨I, hI_int, _, hcard_le, hI_bg⟩ :=
    exists_isIntervalOf_superset_hasBoundedGaps (coe_subset.mpr hSH) (hasBoundedGaps_gapSize S)
  have hgap_le : I.gapSize ≤ S.gapSize := gapSize_le_of_hasBoundedGaps (gapSize_pos S) hI_bg
  exact le_trans hcard_le (le_trans (hH I hI_int) (hf hgap_le))

/-- Right translation `x ↦ x + c` preserves `Finset.HasIntervalBound`. -/
theorem HasIntervalBound.image_add_right {f : ℕ → ℕ} {A : Finset ℕ}
    (hA : A.HasIntervalBound f) (c : ℕ) : (A.image (· + c)).HasIntervalBound f := by
  intro I hI
  let J := A.filter (fun a ↦ a + c ∈ I)
  have hIJ : I = J.image (· + c) := by
    ext x; simp only [J, mem_image, mem_filter]
    constructor
    · intro hx
      rcases mem_image.mp (hI.1 hx) with ⟨a, ha, rfl⟩
      exact ⟨a, ⟨ha, hx⟩, rfl⟩
    · rintro ⟨a, ⟨_, haI⟩, rfl⟩; exact haI
  have hJ_int : J.IsIntervalOf (A : Set ℕ) := by
    rw [isIntervalOf_iff]
    refine ⟨coe_subset.mpr (filter_subset _ _), fun x hx y hy z hz hxz hzy ↦ ?_⟩
    rw [mem_filter] at hx hy ⊢
    exact ⟨hz, hI.2 (x + c) hx.2 (y + c) hy.2 (z + c) (mem_image_of_mem _ hz) (by omega) (by omega)⟩
  rw [hIJ, card_image_of_injective J (add_left_injective c), gapSize_image_add_right]
  exact hA J hJ_int

/-- Separated shift-union closure of `Finset.HasIntervalBound`: if `A` is nonempty and satisfies
`HasIntervalBound f` for monotone `f`, `A.max' hA_ne < A.min' hA_ne + p`,
`d + A.max' hA_ne = p + A.min' hA_ne`, and `m * A.card ≤ f d`, then the separated union
`⋃_{l < m} (A + l * p)` satisfies `HasIntervalBound f`. -/
theorem HasIntervalBound.biUnion_image_add_right {f : ℕ → ℕ} (hf : Monotone f) {A : Finset ℕ}
    (hA_ne : A.Nonempty) (hA : A.HasIntervalBound f) {m p d : ℕ}
    (hp : A.max' hA_ne < A.min' hA_ne + p)
    (hd : d + A.max' hA_ne = p + A.min' hA_ne)
    (hm : m * A.card ≤ f d) :
    ((Finset.range m).biUnion (fun l ↦ A.image (· + l * p))).HasIntervalBound f := by
  set H := (Finset.range m).biUnion (fun l ↦ A.image (· + l * p))
  intro I hI
  have hI_sub : I ⊆ H := coe_subset.mp hI.1
  by_cases hsingle : ∃ l ∈ Finset.range m, I ⊆ A.image (· + l * p)
  · rcases hsingle with ⟨l, hl, hI_sub_l⟩
    have hI_int_l : I.IsIntervalOf ((A.image (· + l * p) : Finset ℕ) : Set ℕ) := by
      rw [isIntervalOf_iff]
      refine ⟨coe_subset.mpr hI_sub_l, fun x hx y hy z hz hxz hzy ↦ ?_⟩
      exact hI.2 x hx y hy z (mem_biUnion.mpr ⟨l, hl, hz⟩) hxz hzy
    exact (hA.image_add_right (l * p)) I hI_int_l
  · push Not at hsingle
    by_cases hI_ne : I.Nonempty
    · rcases hI_ne with ⟨u₀, hu₀I⟩
      rcases mem_biUnion.mp (hI_sub hu₀I) with ⟨l₀, hl₀_mem, hu₀_l₀⟩
      rcases not_subset.mp (hsingle l₀ hl₀_mem) with ⟨v₀, hv₀I, hv₀_not⟩
      rcases mem_biUnion.mp (hI_sub hv₀I) with ⟨l₁, hl₁_mem, hv₀_l₁⟩
      have hl_ne : l₀ ≠ l₁ := fun heq ↦ hv₀_not (heq ▸ hv₀_l₁)
      have hex_pair : ∃ (k₁ k₂ u v : ℕ),
          k₁ < k₂ ∧ k₂ < m ∧ u ∈ I ∧ v ∈ I ∧
          u ∈ A.image (· + k₁ * p) ∧ v ∈ A.image (· + k₂ * p) := by
        rcases lt_or_gt_of_ne hl_ne with hlt | hgt
        · exact ⟨l₀, l₁, u₀, v₀, hlt, mem_range.mp hl₁_mem, hu₀I, hv₀I, hu₀_l₀, hv₀_l₁⟩
        · exact ⟨l₁, l₀, v₀, u₀, hgt, mem_range.mp hl₀_mem, hv₀I, hu₀I, hv₀_l₁, hu₀_l₀⟩
      rcases hex_pair with ⟨k₁, k₂, u, v, hk₁₂, hk₂m, huI, hvI, hu_k₁, hv_k₂⟩
      let x := A.max' hA_ne + k₁ * p
      let y := A.min' hA_ne + (k₁ + 1) * p
      have hxH : x ∈ H := mem_biUnion.mpr ⟨k₁, mem_range.mpr (by omega),
        mem_image_of_mem _ (max'_mem A hA_ne)⟩
      have hyH : y ∈ H := mem_biUnion.mpr ⟨k₁ + 1, mem_range.mpr (by omega),
        mem_image_of_mem _ (min'_mem A hA_ne)⟩
      rcases mem_image.mp hu_k₁ with ⟨au, hau, rfl⟩
      rcases mem_image.mp hv_k₂ with ⟨av, hav, rfl⟩
      have hau_max : au ≤ A.max' hA_ne := le_max' A au hau
      have hav_min : A.min' hA_ne ≤ av := min'_le A av hav
      have hk_mul : (k₁ + 1) * p ≤ k₂ * p := Nat.mul_le_mul_right p hk₁₂
      have hux : au + k₁ * p ≤ x := by dsimp [x]; omega
      have hxy : x < y := by dsimp [x, y]; nlinarith
      have hyv : y ≤ av + k₂ * p := by dsimp [y]; omega
      have hxI : x ∈ I := by
        rcases eq_or_lt_of_le hux with hux_eq | hux_lt
        · rw [← hux_eq]; exact huI
        · exact hI.2 _ huI _ hvI x hxH hux_lt (by omega)
      have hyI : y ∈ I := by
        rcases eq_or_lt_of_le hyv with hyv_eq | hyv_lt
        · rw [hyv_eq]; exact hvI
        · exact hI.2 _ huI _ hvI y hyH (by omega) hyv_lt
      have hcons : ∀ z ∈ I, ¬ (x < z ∧ z < y) := by
        intro z hzI ⟨hxz, hzy⟩
        rcases mem_biUnion.mp (hI_sub hzI) with ⟨k, _, hzk⟩
        rcases mem_image.mp hzk with ⟨az, haz, rfl⟩
        have haz_min : A.min' hA_ne ≤ az := min'_le A az haz
        have haz_max : az ≤ A.max' hA_ne := le_max' A az haz
        rcases le_or_gt k k₁ with hkk₁ | hk₁k
        · have : k * p ≤ k₁ * p := Nat.mul_le_mul_right p hkk₁; dsimp [x] at hxz; omega
        · have : (k₁ + 1) * p ≤ k * p := Nat.mul_le_mul_right p hk₁k; dsimp [y] at hzy; omega
      have hd_le_gap : d ≤ I.gapSize := by
        have hle := hasBoundedGaps_gapSize I x hxI y hyI hxy hcons
        have hy_eq : y = d + x := by dsimp [x, y]; nlinarith
        omega
      have hH_card_le : H.card ≤ m * A.card := calc
        H.card ≤ ∑ l ∈ Finset.range m, (A.image (· + l * p)).card := card_biUnion_le
        _ = ∑ _l ∈ Finset.range m, A.card := Finset.sum_congr rfl fun l _ ↦
            card_image_of_injective A (add_left_injective (l * p))
        _ = m * A.card := by simp
      exact le_trans (le_trans (card_le_card hI_sub) hH_card_le) (le_trans hm (hf hd_le_gap))
    · rw [not_nonempty_iff_eq_empty.mp hI_ne]; simp

end Finset

namespace Nat

/-- Relative-interval characterization of `n < brownNumber f r` for monotone `f` and `r > 0`:
`n < B_f(r)` iff there exists a coloring `c : Fin n → Fin r` whose color fibers all satisfy
`Finset.HasIntervalBound f`. -/
theorem lt_brownNumber_iff_exists_forall_hasIntervalBound {f : ℕ → ℕ} (hf : Monotone f)
    {r n : ℕ} (hr : 0 < r) :
    n < brownNumber f r ↔
      ∃ c : Fin n → Fin r, ∀ i : Fin r,
        ((Finset.range n).filter fun x ↦ ∃ hx : x < n, c ⟨x, hx⟩ = i).HasIntervalBound f := by
  rw [lt_brownNumber_iff hr, isBrownRamsey_iff]
  push Not
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨c, fun i I hI ↦ ?_⟩
    have hI_sub : I ⊆ (Finset.range n).filter fun x ↦ ∃ hx : x < n, c ⟨x, hx⟩ = i :=
      Finset.coe_subset.mp hI.1
    exact hc i I fun x hx ↦ (Finset.mem_filter.mp (hI_sub hx)).2
  · rintro ⟨c, hc⟩
    refine ⟨c, fun i H hH ↦ ?_⟩
    have hH_sub : H ⊆ (Finset.range n).filter fun x ↦ ∃ hx : x < n, c ⟨x, hx⟩ = i :=
      fun x hx ↦ Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hH x hx).1, hH x hx⟩
    exact (hc i).card_le_of_subset hf hH_sub

/-- Lower-bound block length sequence `n_s` for `f(d) = 2^d`: `n_0 = 2`,
`n_{s+1} = 2 * n_s * 2 ^ n_s`. -/
def expLowerLength : ℕ → ℕ
  | 0 => 2
  | s + 1 => 2 * expLowerLength s * 2 ^ expLowerLength s

/-- Definitional equality for `Nat.expLowerLength`. -/
theorem expLowerLength_def (s : ℕ) :
    expLowerLength s = match s with
      | 0 => 2
      | s + 1 => 2 * expLowerLength s * 2 ^ expLowerLength s := by cases s <;> rfl

@[simp, grind =] theorem expLowerLength_zero : expLowerLength 0 = 2 := rfl

@[simp, grind =] theorem expLowerLength_succ (s : ℕ) :
    expLowerLength (s + 1) = 2 * expLowerLength s * 2 ^ expLowerLength s := rfl

/-- Prefix sum `∑ k < s, expLowerLength k`. -/
def expLowerSum (s : ℕ) : ℕ :=
  ∑ k ∈ Finset.range s, expLowerLength k

/-- Definitional equality for `Nat.expLowerSum`. -/
theorem expLowerSum_def (s : ℕ) :
    expLowerSum s = ∑ k ∈ Finset.range s, expLowerLength k := rfl

@[simp, grind =] theorem expLowerSum_zero : expLowerSum 0 = 0 := by simp [expLowerSum]

@[simp, grind =] theorem expLowerSum_succ (s : ℕ) :
    expLowerSum (s + 1) = expLowerSum s + expLowerLength s := by
  simp [expLowerSum, Finset.sum_range_succ]

/-- Every block length `expLowerLength s` is at least `2`. -/
theorem two_le_expLowerLength (s : ℕ) : 2 ≤ expLowerLength s := by
  induction s with
  | zero => decide
  | succ s ih =>
    rw [expLowerLength_succ]
    have hpow : 1 ≤ 2 ^ expLowerLength s := Nat.two_pow_pos _
    nlinarith

/-- Closed-form factorization `expLowerLength s = 2 ^ s * 2 ^ (expLowerSum s + 1)`. -/
theorem expLowerLength_eq_pow_mul_pow (s : ℕ) :
    expLowerLength s = 2 ^ s * 2 ^ (expLowerSum s + 1) := by
  induction s with
  | zero => decide
  | succ s ih =>
    rw [expLowerLength_succ, expLowerSum_succ]
    calc 2 * expLowerLength s * 2 ^ expLowerLength s
        = 2 * (2 ^ s * 2 ^ (expLowerSum s + 1)) * 2 ^ expLowerLength s := by rw [ih]
      _ = (2 ^ s * 2) * (2 ^ (expLowerSum s + 1) * 2 ^ expLowerLength s) := by ring
      _ = 2 ^ (s + 1) * 2 ^ (expLowerSum s + 1 + expLowerLength s) := by
          rw [← pow_succ, ← pow_add]
      _ = 2 ^ (s + 1) * 2 ^ (expLowerSum s + expLowerLength s + 1) := by congr 2; omega

/-- Total-domain inductive lower-bound coloring `ℕ → Fin (2 ^ s)` for `f(d) = 2^d`. -/
def expLowerColoringNat : ∀ s : ℕ, ℕ → Fin (2 ^ s)
  | 0, _ => ⟨0, Nat.one_pos⟩
  | s + 1, x =>
    ⟨(expLowerColoringNat s (x % expLowerLength s)).1 +
        2 ^ s * ((x / expLowerLength s) % 2), by
      have h1 := (expLowerColoringNat s (x % expLowerLength s)).2
      have h2 : (x / expLowerLength s) % 2 < 2 := Nat.mod_lt _ (by decide)
      have hpow : 2 ^ (s + 1) = 2 ^ s + 2 ^ s := by rw [pow_succ]; omega
      nlinarith⟩

/-- Definitional equality for `Nat.expLowerColoringNat`. -/
theorem expLowerColoringNat_def (s x : ℕ) :
    expLowerColoringNat s x = match s with
      | 0 => ⟨0, Nat.one_pos⟩
      | s + 1 =>
        ⟨(expLowerColoringNat s (x % expLowerLength s)).1 +
            2 ^ s * ((x / expLowerLength s) % 2), by
          have h1 := (expLowerColoringNat s (x % expLowerLength s)).2
          have h2 : (x / expLowerLength s) % 2 < 2 := Nat.mod_lt _ (by decide)
          have hpow : 2 ^ (s + 1) = 2 ^ s + 2 ^ s := by rw [pow_succ]; omega
          nlinarith⟩ := by cases s <;> rfl

/-- Definitional equality for `Nat.expLowerColoringNat` at `0`. -/
@[simp, grind =] theorem expLowerColoringNat_zero (x : ℕ) :
    expLowerColoringNat 0 x = ⟨0, Nat.one_pos⟩ := rfl

/-- Definitional equality for `Nat.expLowerColoringNat` at `s + 1`. -/
@[simp, grind =] theorem val_expLowerColoringNat_succ (s x : ℕ) :
    (expLowerColoringNat (s + 1) x).1 =
      (expLowerColoringNat s (x % expLowerLength s)).1 +
        2 ^ s * ((x / expLowerLength s) % 2) := rfl

/-- Explicit inductive lower-bound coloring
`expLowerColoring s : Fin (expLowerLength s) → Fin (2 ^ s)` for `f(d) = 2^d`. -/
def expLowerColoring (s : ℕ) : Fin (expLowerLength s) → Fin (2 ^ s) :=
  fun x ↦ expLowerColoringNat s x.1

/-- Definitional equality for `Nat.expLowerColoring`. -/
theorem expLowerColoring_def (s : ℕ) (x : Fin (expLowerLength s)) :
    expLowerColoring s x = expLowerColoringNat s x.1 := rfl

@[simp, grind =] theorem expLowerColoring_apply (s : ℕ) (x : Fin (expLowerLength s)) :
    expLowerColoring s x = expLowerColoringNat s x.1 := rfl

/-- The color fiber `{x < expLowerLength s | expLowerColoring s ⟨x, _⟩ = i}` of the inductive
lower-bound coloring. -/
def expLowerFiber (s : ℕ) (i : Fin (2 ^ s)) : Finset ℕ :=
  (Finset.range (expLowerLength s)).filter fun x ↦
    ∃ hx : x < expLowerLength s, expLowerColoring s ⟨x, hx⟩ = i

/-- Definitional equality for `Nat.expLowerFiber`. -/
theorem expLowerFiber_def (s : ℕ) (i : Fin (2 ^ s)) :
    expLowerFiber s i =
      (Finset.range (expLowerLength s)).filter fun x ↦
        ∃ hx : x < expLowerLength s, expLowerColoring s ⟨x, hx⟩ = i := rfl

@[simp, grind =] theorem mem_expLowerFiber_iff (s : ℕ) (i : Fin (2 ^ s)) (x : ℕ) :
    x ∈ expLowerFiber s i ↔ x < expLowerLength s ∧ expLowerColoringNat s x = i := by
  rw [expLowerFiber_def, Finset.mem_filter, Finset.mem_range]
  exact ⟨fun ⟨hx, _, hc⟩ ↦ ⟨hx, hc⟩, fun ⟨hx, hc⟩ ↦ ⟨hx, hx, hc⟩⟩

private lemma expLowerFiber_zero (i : Fin (2 ^ 0)) : expLowerFiber 0 i = {0, 1} := by
  have hi : i = ⟨0, Nat.one_pos⟩ := Fin.ext (by omega)
  subst hi
  ext x
  rw [mem_expLowerFiber_iff, expLowerLength_zero, expLowerColoringNat_zero,
    Finset.mem_insert, Finset.mem_singleton]
  omega

private lemma expLowerFiber_succ_eq_biUnion (s : ℕ) (i : Fin (2 ^ (s + 1))) :
    let j : Fin (2 ^ s) := ⟨i.1 % 2 ^ s, Nat.mod_lt i.1 (Nat.two_pow_pos s)⟩
    let b : ℕ := i.1 / 2 ^ s
    let n := expLowerLength s
    let A := (expLowerFiber s j).image (· + b * n)
    expLowerFiber (s + 1) i =
      (Finset.range (2 ^ n)).biUnion (fun l ↦ A.image (· + l * (2 * n))) := by
  intro j b n A
  have hn_pos : 0 < n := lt_of_lt_of_le (by decide) (two_le_expLowerLength s)
  have hi_decomp : j.1 + 2 ^ s * b = i.1 := by
    dsimp [j, b]; linarith [Nat.div_add_mod i.1 (2 ^ s)]
  have hb_lt : b < 2 := by
    dsimp [b]
    have hi2 : i.1 < 2 ^ s * 2 := by simpa [pow_succ] using i.2
    exact Nat.div_lt_of_lt_mul hi2
  ext x
  simp only [mem_expLowerFiber_iff, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image, A]
  constructor
  · rintro ⟨hxn, hcol⟩
    have hcol_val : (expLowerColoringNat s (x % n)).1 + 2 ^ s * ((x / n) % 2) =
        j.1 + 2 ^ s * b := by
      have h : (expLowerColoringNat (s + 1) x).1 = i.1 := congrArg Fin.val hcol
      rw [val_expLowerColoringNat_succ] at h
      dsimp only [n]; linarith
    have hrem_lt := (expLowerColoringNat s (x % n)).2
    have hj_lt := j.2
    have hq_mod : (x / n) % 2 = b := by nlinarith
    have hcol_r : expLowerColoringNat s (x % n) = j := Fin.ext (by nlinarith)
    let l := (x / n) / 2
    have hdiv_lt : x / n < 2 * 2 ^ n := by
      have hxn' : x < n * (2 * 2 ^ n) := by
        rw [expLowerLength_succ] at hxn; dsimp [n]; linarith
      exact Nat.div_lt_of_lt_mul hxn'
    have hl_lt : l < 2 ^ n := by dsimp [l]; omega
    have hq_eq : x / n = 2 * l + b := by
      have := Nat.div_add_mod (x / n) 2; dsimp [l]; omega
    have hx_eq : x = (x % n + b * n) + l * (2 * n) := by
      have hdiv_mod := Nat.div_add_mod x n; rw [hq_eq] at hdiv_mod; linarith
    exact ⟨l, hl_lt, x % n + b * n,
      ⟨x % n, ⟨Nat.mod_lt x hn_pos, hcol_r⟩, rfl⟩, hx_eq.symm⟩
  · rintro ⟨l, hl_lt, _, ⟨r, ⟨hr_lt, hr_col⟩, rfl⟩, rfl⟩
    have hqb_lt : 2 * l + b < 2 * 2 ^ n := by omega
    have hx_eq : (r + b * n) + l * (2 * n) = r + n * (2 * l + b) := by ring
    have hxn : (r + b * n) + l * (2 * n) < expLowerLength (s + 1) := by
      rw [expLowerLength_succ]; dsimp [n] at hqb_lt hr_lt ⊢; nlinarith
    have hmod : ((r + b * n) + l * (2 * n)) % n = r := by
      rw [hx_eq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr_lt]
    have hdiv : ((r + b * n) + l * (2 * n)) / n = 2 * l + b := by
      rw [hx_eq, Nat.add_mul_div_left _ _ hn_pos, Nat.div_eq_of_lt hr_lt, zero_add]
    refine ⟨hxn, Fin.ext ?_⟩
    have hval := val_expLowerColoringNat_succ s ((r + b * n) + l * (2 * n))
    dsimp only [n] at hmod hdiv
    rw [hval, hmod, hdiv, hr_col]
    have hmod2 : (2 * l + b) % 2 = b := by
      rw [Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt hb_lt]
    rw [hmod2, hi_decomp]

private lemma min'_image_add_right {S : Finset ℕ} (hS : S.Nonempty) (c : ℕ) :
    (S.image (· + c)).min' (hS.image _) = S.min' hS + c := by
  apply le_antisymm
  · exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ (Finset.min'_mem S hS))
  · rcases Finset.mem_image.mp (Finset.min'_mem (S.image (· + c)) (hS.image _)) with ⟨a, ha, heq⟩
    have := Finset.min'_le S a ha; omega

private lemma max'_image_add_right {S : Finset ℕ} (hS : S.Nonempty) (c : ℕ) :
    (S.image (· + c)).max' (hS.image _) = S.max' hS + c := by
  apply le_antisymm
  · rcases Finset.mem_image.mp (Finset.max'_mem (S.image (· + c)) (hS.image _)) with ⟨a, ha, heq⟩
    have := Finset.le_max' S a ha; omega
  · exact Finset.le_max' _ _ (Finset.mem_image_of_mem (· + c) (Finset.max'_mem S hS))

/-- **Three-property inductive invariant for `Nat.expLowerColoring`**: for every `s : ℕ` and
color `i : Fin (2 ^ s)`, the fiber `H = expLowerFiber s i` satisfies:
1. `H.card = 2 ^ (expLowerSum s + 1)`,
2. `H.HasIntervalBound (fun d ↦ 2 ^ d)`,
3. `H` is nonempty and `expLowerLength s = H.max' hne - H.min' hne + (expLowerSum s + 1)`. -/
theorem expLowerFiber_spec (s : ℕ) (i : Fin (2 ^ s)) :
    (expLowerFiber s i).card = 2 ^ (expLowerSum s + 1) ∧
    (expLowerFiber s i).HasIntervalBound (fun d ↦ 2 ^ d) ∧
    ∃ hne : (expLowerFiber s i).Nonempty,
      expLowerLength s =
        (expLowerFiber s i).max' hne - (expLowerFiber s i).min' hne + (expLowerSum s + 1) := by
  induction s with
  | zero =>
    rw [expLowerFiber_zero]
    refine ⟨by decide, ?_, ⟨0, by simp⟩, by decide⟩
    intro I hI
    have hsub : I ⊆ ({0, 1} : Finset ℕ) := Finset.coe_subset.mp hI.1
    have hcard : I.card ≤ 2 := le_trans (Finset.card_le_card hsub) (by decide)
    have hpow : 2 ≤ 2 ^ I.gapSize := by
      simpa using Nat.pow_le_pow_right (by decide : 0 < 2) (Finset.gapSize_pos I)
    exact le_trans hcard hpow
  | succ s ih =>
    let j : Fin (2 ^ s) := ⟨i.1 % 2 ^ s, Nat.mod_lt i.1 (Nat.two_pow_pos s)⟩
    let b : ℕ := i.1 / 2 ^ s
    let n := expLowerLength s
    let m := 2 ^ n
    let A := (expLowerFiber s j).image (· + b * n)
    rcases ih j with ⟨hcard_j, hint_j, hne_j, hspan_j⟩
    have hb_lt : b < 2 := by
      dsimp [b]
      have hi2 : i.1 < 2 ^ s * 2 := by simpa [pow_succ] using i.2
      exact Nat.div_lt_of_lt_mul hi2
    have hbiUnion : expLowerFiber (s + 1) i =
        (Finset.range m).biUnion (fun l ↦ A.image (· + l * (2 * n))) :=
      expLowerFiber_succ_eq_biUnion s i
    have hA_ne : A.Nonempty := hne_j.image _
    have hA_card : A.card = 2 ^ (expLowerSum s + 1) := by
      rw [Finset.card_image_of_injective _ (add_left_injective (b * n)), hcard_j]
    have hA_int : A.HasIntervalBound (fun d ↦ 2 ^ d) := hint_j.image_add_right (b * n)
    have hj_max_lt : (expLowerFiber s j).max' hne_j < n :=
      (mem_expLowerFiber_iff s j _).mp (Finset.max'_mem (expLowerFiber s j) hne_j) |>.1
    have hj_min_le : (expLowerFiber s j).min' hne_j ≤ (expLowerFiber s j).max' hne_j :=
      Finset.min'_le _ _ (Finset.max'_mem _ hne_j)
    have hA_min : A.min' hA_ne = (expLowerFiber s j).min' hne_j + b * n :=
      min'_image_add_right hne_j (b * n)
    have hA_max : A.max' hA_ne = (expLowerFiber s j).max' hne_j + b * n :=
      max'_image_add_right hne_j (b * n)
    have hdisj : (Finset.range m : Set ℕ).PairwiseDisjoint
        (fun l ↦ A.image (· + l * (2 * n))) := by
      intro l₁ _ l₂ _ hne_l
      rw [Function.onFun, Finset.disjoint_left]
      intro x hx₁ hx₂
      rcases Finset.mem_image.mp hx₁ with ⟨y₁, hy₁, rfl⟩
      rcases Finset.mem_image.mp hy₁ with ⟨r₁, hr₁, rfl⟩
      rcases Finset.mem_image.mp hx₂ with ⟨y₂, hy₂, hxy⟩
      rcases Finset.mem_image.mp hy₂ with ⟨r₂, hr₂, rfl⟩
      have hr₁_lt : r₁ < n := (mem_expLowerFiber_iff s j r₁).mp hr₁ |>.1
      have hr₂_lt : r₂ < n := (mem_expLowerFiber_iff s j r₂).mp hr₂ |>.1
      apply hne_l
      rcases lt_or_gt_of_ne hne_l with hlt | hgt
      · have : (l₁ + 1) * (2 * n) ≤ l₂ * (2 * n) := Nat.mul_le_mul_right (2 * n) hlt; nlinarith
      · have : (l₂ + 1) * (2 * n) ≤ l₁ * (2 * n) := Nat.mul_le_mul_right (2 * n) hgt; nlinarith
    have hcard_succ : (expLowerFiber (s + 1) i).card = 2 ^ (expLowerSum (s + 1) + 1) := by
      rw [hbiUnion, Finset.card_biUnion hdisj]
      have hcard_l : ∀ l ∈ Finset.range m, (A.image (· + l * (2 * n))).card = A.card :=
        fun l _ ↦ Finset.card_image_of_injective A (add_left_injective (l * (2 * n)))
      rw [Finset.sum_congr rfl hcard_l]
      simp only [Finset.sum_const, Finset.card_range, smul_eq_mul, hA_card, m, n, expLowerSum_succ]
      rw [← pow_add]
      exact congrArg (2 ^ ·) (by omega)
    have hint_succ : (expLowerFiber (s + 1) i).HasIntervalBound (fun d ↦ 2 ^ d) := by
      rw [hbiUnion]
      refine Finset.HasIntervalBound.biUnion_image_add_right
        (fun a b hab ↦ Nat.pow_le_pow_right (by decide) hab)
        hA_ne hA_int (d := expLowerSum (s + 1) + 1) ?_ ?_ ?_
      · rw [hA_max, hA_min]; omega
      · rw [hA_max, hA_min, expLowerSum_succ]; dsimp [n] at hspan_j ⊢; omega
      · rw [hA_card, expLowerSum_succ, ← pow_add]
        dsimp [m, n]
        exact le_of_eq (congrArg (2 ^ ·) (by omega))
    have hm_pos : 0 < m := Nat.two_pow_pos n
    have hne_succ : (expLowerFiber (s + 1) i).Nonempty := by
      rw [hbiUnion]
      exact ⟨A.min' hA_ne, Finset.mem_biUnion.mpr ⟨0, Finset.mem_range.mpr hm_pos,
        by simpa using Finset.mem_image_of_mem (· + 0 * (2 * n)) (Finset.min'_mem A hA_ne)⟩⟩
    have hmin_succ : (expLowerFiber (s + 1) i).min' hne_succ = A.min' hA_ne := by
      apply le_antisymm
      · refine Finset.min'_le _ (A.min' hA_ne) ?_
        rw [hbiUnion]
        exact Finset.mem_biUnion.mpr ⟨0, Finset.mem_range.mpr hm_pos,
          by simpa using Finset.mem_image_of_mem (· + 0 * (2 * n)) (Finset.min'_mem A hA_ne)⟩
      · have hmem : (expLowerFiber (s + 1) i).min' hne_succ ∈
            (Finset.range m).biUnion (fun l ↦ A.image (· + l * (2 * n))) :=
          hbiUnion ▸ Finset.min'_mem (expLowerFiber (s + 1) i) hne_succ
        rcases Finset.mem_biUnion.mp hmem with ⟨l, _, hxl⟩
        rcases Finset.mem_image.mp hxl with ⟨a, ha, heq⟩
        have := Finset.min'_le A a ha; omega
    have hmax_succ : (expLowerFiber (s + 1) i).max' hne_succ =
        A.max' hA_ne + (m - 1) * (2 * n) := by
      apply le_antisymm
      · have hmem : (expLowerFiber (s + 1) i).max' hne_succ ∈
            (Finset.range m).biUnion (fun l ↦ A.image (· + l * (2 * n))) :=
          hbiUnion ▸ Finset.max'_mem (expLowerFiber (s + 1) i) hne_succ
        rcases Finset.mem_biUnion.mp hmem with ⟨l, hl, hxl⟩
        have hlm : l ≤ m - 1 := by have := Finset.mem_range.mp hl; omega
        rcases Finset.mem_image.mp hxl with ⟨a, ha, heq⟩
        have ha_max : a ≤ A.max' hA_ne := Finset.le_max' A a ha
        have hmul : l * (2 * n) ≤ (m - 1) * (2 * n) := Nat.mul_le_mul_right (2 * n) hlm
        omega
      · refine Finset.le_max' _ (A.max' hA_ne + (m - 1) * (2 * n)) ?_
        rw [hbiUnion]
        exact Finset.mem_biUnion.mpr ⟨m - 1, Finset.mem_range.mpr (by omega),
          Finset.mem_image_of_mem _ (Finset.max'_mem A hA_ne)⟩
    refine ⟨hcard_succ, hint_succ, hne_succ, ?_⟩
    rw [hmin_succ, hmax_succ, hA_min, hA_max, expLowerLength_succ, expLowerSum_succ]
    have hm_split : 2 * n * m = (m - 1) * (2 * n) + 2 * n := calc
      2 * n * m = m * (2 * n) := Nat.mul_comm (2 * n) m
      _ = (m - 1 + 1) * (2 * n) := by rw [Nat.sub_add_cancel hm_pos]
      _ = (m - 1) * (2 * n) + 1 * (2 * n) := Nat.add_mul (m - 1) 1 (2 * n)
      _ = (m - 1) * (2 * n) + 2 * n := by simp
    dsimp [m, n] at hm_split hspan_j ⊢; omega

/-- The lower-bound block length dominates `Nat.expTowerTwo`: `expTowerTwo s ≤ expLowerLength s`. -/
theorem expTowerTwo_le_expLowerLength (s : ℕ) : expTowerTwo s ≤ expLowerLength s := by
  induction s with
  | zero => rw [expTowerTwo_zero, expLowerLength_zero]; omega
  | succ s ih =>
    rw [expTowerTwo_succ, expLowerLength_succ]
    have hpow : 2 ^ expTowerTwo s ≤ 2 ^ expLowerLength s :=
      Nat.pow_le_pow_right (by decide) ih
    have hn : 1 ≤ 2 * expLowerLength s := by have := two_le_expLowerLength s; omega
    exact le_trans hpow (Nat.le_mul_of_pos_left _ hn)

/-- **Exponential tower lower bound for `B_{d ↦ 2^d}`**: for every `r > 0`,
`Nat.expTowerTwo (Nat.log 2 r) < Nat.brownNumber (fun d ↦ 2 ^ d) r`. -/
theorem expTowerTwo_log_lt_brownNumber_two_pow {r : ℕ} (hr : 0 < r) :
    expTowerTwo (Nat.log 2 r) < brownNumber (fun d ↦ 2 ^ d) r := by
  let s := Nat.log 2 r
  have hpow_le : 2 ^ s ≤ r := Nat.pow_log_le_self 2 (by omega)
  have hlt : expLowerLength s < brownNumber (fun d ↦ 2 ^ d) (2 ^ s) := by
    rw [lt_brownNumber_iff_exists_forall_hasIntervalBound
      (fun a b hab ↦ Nat.pow_le_pow_right (by decide) hab) (Nat.two_pow_pos s)]
    exact ⟨expLowerColoring s, fun i ↦ (expLowerFiber_spec s i).2.1⟩
  have hmono : brownNumber (fun d ↦ 2 ^ d) (2 ^ s) ≤ brownNumber (fun d ↦ 2 ^ d) r :=
    brownNumber_mono_right (fun d ↦ 2 ^ d) (Nat.two_pow_pos s) hpow_le
  exact lt_of_le_of_lt (expTowerTwo_le_expLowerLength s) (lt_of_lt_of_le hlt hmono)

private lemma log_two_expTowerTwo_succ (m : ℕ) :
    Nat.log 2 (expTowerTwo (m + 1)) = expTowerTwo m := by
  rw [expTowerTwo_succ, Nat.log_pow (by decide : 1 < 2)]

private lemma two_mul_add_two_le_expTowerTwo_succ (d : ℕ) :
    2 * d + 2 ≤ expTowerTwo (d + 1) := by
  have hself : ∀ m : ℕ, m + 1 ≤ expTowerTwo m := fun m ↦ by
    induction m with
    | zero => rw [expTowerTwo_zero]
    | succ m ih =>
      have := (expTowerTwo m).lt_two_pow_self
      rw [expTowerTwo_succ]; omega
  rcases d with _ | d
  · rw [expTowerTwo_succ, expTowerTwo_zero]; omega
  · have hpow : 2 * (d + 1) + 2 ≤ 2 ^ (d + 2) := by
      induction d with
      | zero => decide
      | succ d ih =>
        have h1 := Nat.one_le_pow (d + 2) 2 (by omega)
        have h2 : 2 ^ (d + 1 + 2) = 2 * 2 ^ (d + 2) := by ring
        omega
    have hle : 2 ^ (d + 2) ≤ expTowerTwo (d + 1 + 1) := by
      rw [expTowerTwo_succ]
      exact Nat.pow_le_pow_right (by decide) (hself (d + 1))
    exact le_trans hpow hle

private lemma iterExpTwo_le_expTowerTwo_log (d : ℕ) :
    iterExpTwo d (expTowerTwo (d + 2)) ≤ expTowerTwo (Nat.log 2 (expTowerTwo (d + 2))) := by
  rw [log_two_expTowerTwo_succ (d + 1)]
  have hmon : ∀ a b, a ≤ b → expTowerTwo a ≤ expTowerTwo b := by
    intro a b hab
    induction hab with
    | refl => exact le_rfl
    | step _ ih =>
      rw [expTowerTwo_succ]
      exact le_trans ih (expTowerTwo _).lt_two_pow_self.le
  have hge2 : 2 * d + 2 ≤ expTowerTwo (d + 1) := two_mul_add_two_le_expTowerTwo_succ d
  have hle : expTowerTwo (d + 2) ≤ expTowerTwo (expTowerTwo (d + 1) - d) :=
    hmon (d + 2) (expTowerTwo (d + 1) - d) (by omega)
  have heq : iterExpTwo d (expTowerTwo (expTowerTwo (d + 1) - d)) =
      expTowerTwo (expTowerTwo (d + 1)) := by
    nth_rw 1 [expTowerTwo_eq_iterExpTwo]
    rw [← iterExpTwo_add, show d + (expTowerTwo (d + 1) - d + 1) = expTowerTwo (d + 1) + 1 by omega,
      ← expTowerTwo_eq_iterExpTwo]
  exact (monotone_iterExpTwo d hle).trans_eq heq

/-- The shifted exponential tower `n ↦ Nat.expTowerTwo (Nat.log 2 n)` is **not** Kalmár
elementary. -/
theorem not_kalmarElementary₁_expTowerTwo_log :
    ¬ KalmarElementary₁ (fun n ↦ expTowerTwo (Nat.log 2 n)) := by
  intro hf
  obtain ⟨d, hd⟩ := hf.exists_lt_iterExpTwo
  have h1 := hd (expTowerTwo (d + 2))
  have h2 := iterExpTwo_le_expTowerTwo_log d
  omega

/-- The Brown number function `r ↦ Nat.brownNumber (fun d ↦ 2 ^ d) r` is **not** Kalmár
elementary. -/
theorem not_kalmarElementary₁_brownNumber_two_pow :
    ¬ KalmarElementary₁ (brownNumber (fun d ↦ 2 ^ d)) := by
  intro hf
  obtain ⟨d, hd⟩ := hf.exists_lt_iterExpTwo
  have hr_pos : 0 < expTowerTwo (d + 2) := by
    rw [expTowerTwo_succ]; exact Nat.two_pow_pos _
  have h1 := expTowerTwo_log_lt_brownNumber_two_pow hr_pos
  have h2 := hd (expTowerTwo (d + 2))
  have h3 := iterExpTwo_le_expTowerTwo_log d
  omega

/-! ### 4. Non-vacuity and non-tautology witnesses -/

/-- Positive non-vacuity witness for `Nat.IsBrownRamsey`. -/
theorem exists_isBrownRamsey_witness : ∃ n : ℕ, IsBrownRamsey (fun d ↦ d) 2 n :=
  exists_isBrownRamsey (fun d ↦ d) (by decide)

/-- Negative non-tautology witness for `Nat.IsBrownRamsey`: `n = 0` fails for `r = 2`. -/
theorem exists_not_isBrownRamsey_witness : ∃ n : ℕ, ¬ IsBrownRamsey (fun d ↦ d) 2 n :=
  ⟨0, not_isBrownRamsey_zero (fun d ↦ d) 2⟩

/-- Positive non-vacuity witness for `Finset.HasIntervalBound`: `{0, 1}` satisfies the bound for
`d ↦ 2 ^ d`. -/
theorem exists_hasIntervalBound_witness :
    ∃ H : Finset ℕ, 2 ≤ H.card ∧ H.HasIntervalBound (fun d ↦ 2 ^ d) :=
  ⟨expLowerFiber 0 ⟨0, Nat.one_pos⟩, by rw [expLowerFiber_zero]; decide,
    (expLowerFiber_spec 0 ⟨0, Nat.one_pos⟩).2.1⟩

/-- Negative non-tautology witness for `Finset.HasIntervalBound`: `{0, 1}` fails for `d ↦ 0`. -/
theorem exists_not_hasIntervalBound_witness :
    ∃ H : Finset ℕ, ¬ H.HasIntervalBound (fun _ ↦ 0) :=
  ⟨{0, 1}, fun h ↦ by
    have := h {0, 1} (Finset.IsIntervalOf.refl {0, 1})
    simp at this⟩

end Nat
