module

public import PaperLib.Optimization.GameTheory.SingleItemAuction
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.Card

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Second-Highest Bid and Winning Bid Gap on Finite Index Sets

This module develops the reusable order-theoretic and quantitative stability theory of the
second-highest value (`secondMax`) and the winning margin (`bidGap`) for real-valued profiles
$b : \iota \to \mathbb{R}$ over an arbitrary finite index type $\iota$. All results are proved under
standard Lean axioms and build directly on `MechanismDesign.maxBid` and
`MechanismDesign.maxOtherBid` from `PaperLib.Optimization.GameTheory.SingleItemAuction`.

- **Second-highest value (`secondMax`)**: defined for $|\iota| \ge 2$ as
  `MechanismDesign.maxOtherBid b i₀` at any maximizer $i_0$ attaining `MechanismDesign.maxBid b`
  (and returning $0$ when $|\iota| \le 1$), proved invariant across all maximizers
  (`secondMax_eq_maxOtherBid_of_eq`), bounded by `MechanismDesign.maxBid` (`secondMax_le_maxBid`),
  attained jointly with a distinct maximizer (`exists_ne_and_bid_eq_secondMax`), and bounding every
  non-maximal coordinate (`le_secondMax_of_ne_le`, `le_secondMax_of_ne_max`, `secondMax_le_iff`).
- **Winning bid gap (`bidGap`)**: defined for $|\iota| \ge 2$ as
  `MechanismDesign.maxBid b - secondMax b` (and $0$ when $|\iota| \le 1$), satisfying
  nonnegativity (`bidGap_nonneg`), tie characterization (`bidGap_eq_zero_iff`), unique-maximizer
  positivity characterization (`bidGap_pos_iff_existsUnique`), pairwise separation
  (`bidGap_le_sub_of_ne`), positive homogeneity (`bidGap_const_mul`), and shift invariance
  (`bidGap_add_const`).
- **Quantitative perturbation stability**: Lipschitz estimates
  $| \mathrm{secondMax}(b') - \mathrm{secondMax}(b) | \le \delta$ (`abs_secondMax_sub_le`) and
  $\mathrm{bidGap}(b) - 2 \sup_i |b'_i - b_i| \le \mathrm{bidGap}(b')$
  (`bidGap_sub_two_mul_maxBid_le`), implying persistence of the unique strict maximizer and positive
  winning margin under perturbations strictly smaller than half the bid gap
  (`existsUnique_maximizer_of_abs_sub_lt_half_bidGap`).
- **Concrete witnesses**: `Fin 3` evaluations on a strict-winner profile `![1, 1, 2]` and a
  two-way tied profile `![2, 2, 1]`.

## Main declarations

- `GameTheory.secondMax`, `GameTheory.secondMax_def`, `GameTheory.secondMax_of_card_le_one`,
  `GameTheory.secondMax_eq_maxOtherBid_of_eq`, `GameTheory.secondMax_eq_maxOtherBid_highestBidder`,
  `GameTheory.secondMax_le_maxBid`, `GameTheory.exists_ne_and_bid_eq_secondMax`,
  `GameTheory.le_secondMax_of_ne_le`, `GameTheory.le_secondMax_of_ne_max`,
  `GameTheory.secondMax_le_iff`, `GameTheory.secondMax_const`, `GameTheory.secondMax_const_mul`,
  `GameTheory.secondMax_add_const`.
- `GameTheory.bidGap`, `GameTheory.bidGap_def`, `GameTheory.bidGap_of_card_le_one`,
  `GameTheory.bidGap_eq_sub_secondMax`, `GameTheory.bidGap_eq_sub_maxOtherBid_of_eq`,
  `GameTheory.bidGap_nonneg`, `GameTheory.one_lt_card_of_bidGap_pos`,
  `GameTheory.bidGap_eq_zero_iff`, `GameTheory.bidGap_pos_iff_existsUnique`,
  `GameTheory.bidGap_le_sub_of_ne`, `GameTheory.bidGap_const`, `GameTheory.bidGap_const_mul`,
  `GameTheory.bidGap_add_const`.
- `GameTheory.abs_maxBid_sub_le`, `GameTheory.abs_secondMax_sub_le`,
  `GameTheory.abs_bidGap_sub_le`, `GameTheory.bidGap_sub_two_mul_le_of_abs_sub_le`,
  `GameTheory.bidGap_sub_two_mul_maxBid_le`,
  `GameTheory.existsUnique_maximizer_of_abs_sub_lt_half_bidGap`.
- `GameTheory.secondMax_fin3_strict_witness`, `GameTheory.bidGap_fin3_strict_witness`,
  `GameTheory.secondMax_fin3_tie_witness`, `GameTheory.bidGap_fin3_tie_witness`.
-/

public section

namespace GameTheory

/-! ### Second-highest bid (`secondMax`) and maximizer invariance -/

section SecondMax

/-- Second-highest bid across a finite bidder set $\iota$: for $|\iota| \ge 2$, the highest
rival bid `MechanismDesign.maxOtherBid b i₀` at a maximizer $i_0$ of $b$; returns $0$ in the
degenerate case $|\iota| \le 1$. -/
noncomputable def secondMax {ι : Type*} [Fintype ι] (b : ι → ℝ) : ℝ :=
  if h : 1 < Fintype.card ι then
    have : Nonempty ι := Fintype.card_pos_iff.mp (lt_trans zero_lt_one h)
    MechanismDesign.maxOtherBid b (Classical.choose (MechanismDesign.exists_bid_eq_maxBid b))
  else 0

/-- Unfolding equation for `secondMax`. -/
theorem secondMax_def {ι : Type*} [Fintype ι] (b : ι → ℝ) :
    secondMax b =
      if h : 1 < Fintype.card ι then
        have : Nonempty ι := Fintype.card_pos_iff.mp (lt_trans zero_lt_one h)
        MechanismDesign.maxOtherBid b (Classical.choose (MechanismDesign.exists_bid_eq_maxBid b))
      else 0 := by
  rfl

/-- On a finite index set with $|\iota| \le 1$, `secondMax b` evaluates to the default value $0$. -/
theorem secondMax_of_card_le_one {ι : Type*} [Fintype ι] (hcard : Fintype.card ι ≤ 1)
    (b : ι → ℝ) : secondMax b = 0 := by
  rw [secondMax_def]
  split_ifs with h
  · exact absurd h (not_lt.mpr hcard)
  · rfl

private lemma maxOtherBid_eq_of_eq_maxBid {ι : Type*} [Fintype ι] [Nonempty ι]
    (hcard : 1 < Fintype.card ι) {b : ι → ℝ} {i₀ i₁ : ι}
    (h₀ : b i₀ = MechanismDesign.maxBid b) (h₁ : b i₁ = MechanismDesign.maxBid b) :
    MechanismDesign.maxOtherBid b i₀ = MechanismDesign.maxOtherBid b i₁ := by
  rcases eq_or_ne i₀ i₁ with rfl | hne
  · rfl
  · have hmax₀ : MechanismDesign.maxOtherBid b i₀ = MechanismDesign.maxBid b := by
      apply le_antisymm
      · rw [MechanismDesign.maxOtherBid_le_iff hcard]
        exact fun j _ ↦ MechanismDesign.le_maxBid b j
      · rw [← h₁]
        exact MechanismDesign.le_maxOtherBid hcard b hne.symm
    have hmax₁ : MechanismDesign.maxOtherBid b i₁ = MechanismDesign.maxBid b := by
      apply le_antisymm
      · rw [MechanismDesign.maxOtherBid_le_iff hcard]
        exact fun j _ ↦ MechanismDesign.le_maxBid b j
      · rw [← h₀]
        exact MechanismDesign.le_maxOtherBid hcard b hne
    exact hmax₀.trans hmax₁.symm

/-- **Maximizer invariance of `secondMax`**: when $|\iota| \ge 2$, `secondMax b` equals
`MechanismDesign.maxOtherBid b i₀` for *every* maximizer $i_0$ attaining
`MechanismDesign.maxBid b`. -/
theorem secondMax_eq_maxOtherBid_of_eq {ι : Type*} [Fintype ι] [Nonempty ι]
    (hcard : 1 < Fintype.card ι) {b : ι → ℝ} {i₀ : ι}
    (hmax : b i₀ = MechanismDesign.maxBid b) :
    secondMax b = MechanismDesign.maxOtherBid b i₀ := by
  rw [secondMax_def]
  split_ifs
  exact maxOtherBid_eq_of_eq_maxBid hcard
    (Classical.choose_spec (MechanismDesign.exists_bid_eq_maxBid b)) hmax

/-- When $|\iota| \ge 2$ and $\iota$ is linearly ordered, `secondMax b` equals the highest rival
bid faced by the deterministic tie-broken winner `MechanismDesign.highestBidder b`. -/
theorem secondMax_eq_maxOtherBid_highestBidder {ι : Type*} [Fintype ι] [Nonempty ι]
    [LinearOrder ι] (hcard : 1 < Fintype.card ι) (b : ι → ℝ) :
    secondMax b = MechanismDesign.maxOtherBid b (MechanismDesign.highestBidder b) :=
  secondMax_eq_maxOtherBid_of_eq hcard (MechanismDesign.bid_highestBidder_eq_maxBid b)

/-- When $|\iota| \ge 2$, the second-highest bid never exceeds the maximum bid. -/
theorem secondMax_le_maxBid {ι : Type*} [Fintype ι] [Nonempty ι]
    (hcard : 1 < Fintype.card ι) (b : ι → ℝ) :
    secondMax b ≤ MechanismDesign.maxBid b := by
  obtain ⟨i₀, hi₀⟩ := MechanismDesign.exists_bid_eq_maxBid b
  rw [secondMax_eq_maxOtherBid_of_eq hcard hi₀, MechanismDesign.maxOtherBid_le_iff hcard]
  exact fun j _ ↦ MechanismDesign.le_maxBid b j

/-- When $|\iota| \ge 2$, there exist two distinct indices $i \neq j$ attaining
`MechanismDesign.maxBid b` and `secondMax b`, respectively. -/
theorem exists_ne_and_bid_eq_secondMax {ι : Type*} [Fintype ι] [Nonempty ι]
    (hcard : 1 < Fintype.card ι) (b : ι → ℝ) :
    ∃ i j : ι, i ≠ j ∧ b i = MechanismDesign.maxBid b ∧ b j = secondMax b := by
  obtain ⟨i, hi⟩ := MechanismDesign.exists_bid_eq_maxBid b
  obtain ⟨j, hji, hj⟩ := MechanismDesign.exists_ne_bid_eq_maxOtherBid hcard b i
  exact ⟨i, j, hji.symm, hi, hj.trans (secondMax_eq_maxOtherBid_of_eq hcard hi).symm⟩

/-- Every coordinate bounded above by at least one distinct coordinate is bounded above by
`secondMax b` whenever $|\iota| \ge 2$. -/
theorem le_secondMax_of_ne_le {ι : Type*} [Fintype ι] (hcard : 1 < Fintype.card ι)
    {b : ι → ℝ} {i j : ι} (hne : i ≠ j) (hle : b j ≤ b i) : b j ≤ secondMax b := by
  have : Nonempty ι := Fintype.card_pos_iff.mp (lt_trans zero_lt_one hcard)
  obtain ⟨i₀, hi₀⟩ := MechanismDesign.exists_bid_eq_maxBid b
  rw [secondMax_eq_maxOtherBid_of_eq hcard hi₀]
  rcases ne_or_eq j i₀ with hj | rfl
  · exact MechanismDesign.le_maxOtherBid hcard b hj
  · exact hle.trans (MechanismDesign.le_maxOtherBid hcard b hne)

/-- If $i \neq j$ and $b_i = \max_k b_k$, then $b_j \le \mathrm{secondMax}(b)$. -/
theorem le_secondMax_of_ne_max {ι : Type*} [Fintype ι] [Nonempty ι]
    (hcard : 1 < Fintype.card ι) {b : ι → ℝ} {i j : ι} (hne : i ≠ j)
    (hmax : b i = MechanismDesign.maxBid b) : b j ≤ secondMax b :=
  le_secondMax_of_ne_le hcard hne (hmax ▸ MechanismDesign.le_maxBid b j)

/-- Characterization of upper bounds on `secondMax`: for $|\iota| \ge 2$, `secondMax b ≤ c` holds
if and only if there is at most one coordinate exceeding $c$. -/
theorem secondMax_le_iff {ι : Type*} [Fintype ι] (hcard : 1 < Fintype.card ι)
    {b : ι → ℝ} {c : ℝ} :
    secondMax b ≤ c ↔ ∃ i : ι, ∀ j ≠ i, b j ≤ c := by
  have : Nonempty ι := Fintype.card_pos_iff.mp (lt_trans zero_lt_one hcard)
  constructor
  · intro hle
    obtain ⟨i₀, hi₀⟩ := MechanismDesign.exists_bid_eq_maxBid b
    exact ⟨i₀, fun j hj ↦ (le_secondMax_of_ne_max hcard hj.symm hi₀).trans hle⟩
  · rintro ⟨i, hi⟩
    obtain ⟨i₀, j₀, hne, hi₀, hj₀⟩ := exists_ne_and_bid_eq_secondMax hcard b
    rcases ne_or_eq j₀ i with hj | rfl
    · exact hj₀ ▸ hi j₀ hj
    · have hle : b j₀ ≤ b i₀ := by
        rw [hi₀]
        exact MechanismDesign.le_maxBid b j₀
      exact hj₀ ▸ hle.trans (hi i₀ hne)

/-- On $|\iota| \ge 2$, the second-highest bid of a constant profile $k \mapsto c$ equals $c$. -/
theorem secondMax_const {ι : Type*} [Fintype ι] (hcard : 1 < Fintype.card ι) (c : ℝ) :
    secondMax (fun _ : ι ↦ c) = c := by
  have : Nonempty ι := Fintype.card_pos_iff.mp (lt_trans zero_lt_one hcard)
  obtain ⟨i, _, _, _, hj⟩ := exists_ne_and_bid_eq_secondMax hcard (fun _ : ι ↦ c)
  exact hj.symm

private lemma maxBid_const_mul {ι : Type*} [Fintype ι] [Nonempty ι] {c : ℝ} (hc : 0 ≤ c)
    (b : ι → ℝ) :
    MechanismDesign.maxBid (fun i ↦ c * b i) = c * MechanismDesign.maxBid b := by
  apply le_antisymm
  · rw [MechanismDesign.maxBid_le_iff]
    exact fun i ↦ mul_le_mul_of_nonneg_left (MechanismDesign.le_maxBid b i) hc
  · obtain ⟨i, hi⟩ := MechanismDesign.exists_bid_eq_maxBid b
    rw [← hi]
    exact MechanismDesign.le_maxBid (fun j ↦ c * b j) i

private lemma maxBid_add_const {ι : Type*} [Fintype ι] [Nonempty ι] (c : ℝ) (b : ι → ℝ) :
    MechanismDesign.maxBid (fun i ↦ b i + c) = MechanismDesign.maxBid b + c := by
  apply le_antisymm
  · rw [MechanismDesign.maxBid_le_iff]
    exact fun i ↦ add_le_add_left (MechanismDesign.le_maxBid b i) c
  · obtain ⟨i, hi⟩ := MechanismDesign.exists_bid_eq_maxBid b
    rw [← hi]
    exact MechanismDesign.le_maxBid (fun j ↦ b j + c) i

/-- Positive homogeneity of `secondMax`: for any $c \ge 0$, scaling all bids by $c$ scales
`secondMax` by $c$. -/
theorem secondMax_const_mul {ι : Type*} [Fintype ι] {c : ℝ} (hc : 0 ≤ c) (b : ι → ℝ) :
    secondMax (fun i ↦ c * b i) = c * secondMax b := by
  by_cases hcard : 1 < Fintype.card ι
  · have : Nonempty ι := Fintype.card_pos_iff.mp (lt_trans zero_lt_one hcard)
    obtain ⟨i₀, hi₀⟩ := MechanismDesign.exists_bid_eq_maxBid b
    have hmul_max : c * b i₀ = MechanismDesign.maxBid (fun i ↦ c * b i) := by
      rw [maxBid_const_mul hc b, hi₀]
    rw [secondMax_eq_maxOtherBid_of_eq hcard hmul_max, secondMax_eq_maxOtherBid_of_eq hcard hi₀]
    apply le_antisymm
    · rw [MechanismDesign.maxOtherBid_le_iff hcard]
      exact fun j hj ↦ mul_le_mul_of_nonneg_left (MechanismDesign.le_maxOtherBid hcard b hj) hc
    · obtain ⟨j, hj, hbj⟩ := MechanismDesign.exists_ne_bid_eq_maxOtherBid hcard b i₀
      rw [← hbj]
      exact MechanismDesign.le_maxOtherBid hcard (fun k ↦ c * b k) hj
  · rw [secondMax_of_card_le_one (not_lt.mp hcard), secondMax_of_card_le_one (not_lt.mp hcard),
      mul_zero]

/-- Shift equivariance of `secondMax`: on $|\iota| \ge 2$, adding a constant $c$ to every coordinate
shifts `secondMax` by $c$. -/
theorem secondMax_add_const {ι : Type*} [Fintype ι] (hcard : 1 < Fintype.card ι) (c : ℝ)
    (b : ι → ℝ) :
    secondMax (fun i ↦ b i + c) = secondMax b + c := by
  have : Nonempty ι := Fintype.card_pos_iff.mp (lt_trans zero_lt_one hcard)
  obtain ⟨i₀, hi₀⟩ := MechanismDesign.exists_bid_eq_maxBid b
  have hadd_max : b i₀ + c = MechanismDesign.maxBid (fun i ↦ b i + c) := by
    rw [maxBid_add_const c b, hi₀]
  rw [secondMax_eq_maxOtherBid_of_eq hcard hadd_max, secondMax_eq_maxOtherBid_of_eq hcard hi₀]
  apply le_antisymm
  · rw [MechanismDesign.maxOtherBid_le_iff hcard]
    exact fun j hj ↦ add_le_add_left (MechanismDesign.le_maxOtherBid hcard b hj) c
  · obtain ⟨j, hj, hbj⟩ := MechanismDesign.exists_ne_bid_eq_maxOtherBid hcard b i₀
    rw [← hbj]
    exact MechanismDesign.le_maxOtherBid hcard (fun k ↦ b k + c) hj

end SecondMax

/-! ### Winning bid gap (`bidGap`) and tie / uniqueness characterizations -/

section BidGap

/-- Winning bid gap $\max_i b_i - \mathrm{secondMax}(b)$ when $|\iota| \ge 2$ (returning $0$ in the
degenerate case $|\iota| \le 1$). -/
noncomputable def bidGap {ι : Type*} [Fintype ι] (b : ι → ℝ) : ℝ :=
  if h : 1 < Fintype.card ι then
    have : Nonempty ι := Fintype.card_pos_iff.mp (lt_trans zero_lt_one h)
    MechanismDesign.maxBid b - secondMax b
  else 0

/-- Unfolding equation for `bidGap`. -/
theorem bidGap_def {ι : Type*} [Fintype ι] (b : ι → ℝ) :
    bidGap b =
      if h : 1 < Fintype.card ι then
        have : Nonempty ι := Fintype.card_pos_iff.mp (lt_trans zero_lt_one h)
        MechanismDesign.maxBid b - secondMax b
      else 0 := by
  rfl

/-- On a finite index set with $|\iota| \le 1$, `bidGap b` vanishes identically. -/
theorem bidGap_of_card_le_one {ι : Type*} [Fintype ι] (hcard : Fintype.card ι ≤ 1) (b : ι → ℝ) :
    bidGap b = 0 := by
  rw [bidGap_def]
  split_ifs with h
  · exact absurd h (not_lt.mpr hcard)
  · rfl

/-- When $|\iota| \ge 2$, `bidGap b` equals `MechanismDesign.maxBid b - secondMax b`. -/
theorem bidGap_eq_sub_secondMax {ι : Type*} [Fintype ι] [Nonempty ι]
    (hcard : 1 < Fintype.card ι) (b : ι → ℝ) :
    bidGap b = MechanismDesign.maxBid b - secondMax b := by
  rw [bidGap_def]
  split_ifs
  rfl

/-- When $|\iota| \ge 2$ and $i_0$ attains `MechanismDesign.maxBid b`, `bidGap b` equals the
winning margin `b i₀ - MechanismDesign.maxOtherBid b i₀`. -/
theorem bidGap_eq_sub_maxOtherBid_of_eq {ι : Type*} [Fintype ι] [Nonempty ι]
    (hcard : 1 < Fintype.card ι) {b : ι → ℝ} {i₀ : ι}
    (hmax : b i₀ = MechanismDesign.maxBid b) :
    bidGap b = b i₀ - MechanismDesign.maxOtherBid b i₀ := by
  rw [bidGap_eq_sub_secondMax hcard b, secondMax_eq_maxOtherBid_of_eq hcard hmax, hmax]

/-- Universal nonnegativity of `bidGap b` across every finite index type $\iota$. -/
theorem bidGap_nonneg {ι : Type*} [Fintype ι] (b : ι → ℝ) : 0 ≤ bidGap b := by
  by_cases hcard : 1 < Fintype.card ι
  · have : Nonempty ι := Fintype.card_pos_iff.mp (lt_trans zero_lt_one hcard)
    rw [bidGap_eq_sub_secondMax hcard b, sub_nonneg]
    exact secondMax_le_maxBid hcard b
  · rw [bidGap_of_card_le_one (not_lt.mp hcard) b]

/-- Strictly positive bid gap forces $|\iota| \ge 2$. -/
theorem one_lt_card_of_bidGap_pos {ι : Type*} [Fintype ι] {b : ι → ℝ} (hpos : 0 < bidGap b) :
    1 < Fintype.card ι := by
  by_contra hle
  rw [bidGap_of_card_le_one (not_lt.mp hle) b] at hpos
  exact lt_irrefl (0 : ℝ) hpos

/-- **Tie characterization**: when $|\iota| \ge 2$, `bidGap b = 0` if and only if at least two
distinct indices attain `MechanismDesign.maxBid b`. -/
theorem bidGap_eq_zero_iff {ι : Type*} [Fintype ι] [Nonempty ι]
    (hcard : 1 < Fintype.card ι) (b : ι → ℝ) :
    bidGap b = 0 ↔
      ∃ i j : ι, i ≠ j ∧ b i = MechanismDesign.maxBid b ∧ b j = MechanismDesign.maxBid b := by
  constructor
  · intro hzero
    rw [bidGap_eq_sub_secondMax hcard b, sub_eq_zero] at hzero
    obtain ⟨i, j, hne, hi, hj⟩ := exists_ne_and_bid_eq_secondMax hcard b
    exact ⟨i, j, hne, hi, hj.trans hzero.symm⟩
  · rintro ⟨i, j, hne, hi, hj⟩
    rw [bidGap_eq_sub_secondMax hcard b, sub_eq_zero]
    apply le_antisymm
    · exact hj ▸ le_secondMax_of_ne_max hcard hne hi
    · exact secondMax_le_maxBid hcard b

/-- **Unique-maximizer characterization**: when $|\iota| \ge 2$, `0 < bidGap b` if and only if
there exists a unique maximizer attaining `MechanismDesign.maxBid b`. -/
theorem bidGap_pos_iff_existsUnique {ι : Type*} [Fintype ι] [Nonempty ι]
    (hcard : 1 < Fintype.card ι) (b : ι → ℝ) :
    0 < bidGap b ↔ ∃! i : ι, b i = MechanismDesign.maxBid b := by
  rw [lt_iff_le_and_ne]
  have hne_iff : bidGap b ≠ 0 ↔ ∃! i : ι, b i = MechanismDesign.maxBid b := by
    rw [ne_eq, bidGap_eq_zero_iff hcard b]
    constructor
    · intro hnot
      obtain ⟨i₀, hi₀⟩ := MechanismDesign.exists_bid_eq_maxBid b
      refine ⟨i₀, hi₀, fun j hj ↦ ?_⟩
      by_contra hne
      exact hnot ⟨i₀, j, Ne.symm hne, hi₀, hj⟩
    · rintro ⟨i₀, _, huniq⟩ ⟨i, j, hne, hi, hj⟩
      exact hne ((huniq i hi).trans (huniq j hj).symm)
  rw [← hne_iff]
  exact ⟨fun h ↦ h.2.symm, fun h ↦ ⟨bidGap_nonneg b, h.symm⟩⟩

/-- **Pairwise separation bound**: if $i \neq j$ and $i$ attains `MechanismDesign.maxBid b`, then
`bidGap b ≤ b i - b j`. -/
theorem bidGap_le_sub_of_ne {ι : Type*} [Fintype ι] [Nonempty ι] {b : ι → ℝ} {i j : ι}
    (hne : i ≠ j) (hmax : b i = MechanismDesign.maxBid b) :
    bidGap b ≤ b i - b j := by
  have hcard : 1 < Fintype.card ι :=
    Finset.one_lt_card.mpr ⟨i, Finset.mem_univ i, j, Finset.mem_univ j, hne⟩
  rw [bidGap_eq_sub_secondMax hcard b, ← hmax]
  exact sub_le_sub_left (le_secondMax_of_ne_max hcard hne hmax) (b i)

/-- The bid gap of a constant profile vanishes identically. -/
theorem bidGap_const {ι : Type*} [Fintype ι] (c : ℝ) : bidGap (fun _ : ι ↦ c) = 0 := by
  by_cases hcard : 1 < Fintype.card ι
  · have : Nonempty ι := Fintype.card_pos_iff.mp (lt_trans zero_lt_one hcard)
    rw [bidGap_eq_sub_secondMax hcard, secondMax_const hcard c]
    have hmax : MechanismDesign.maxBid (fun _ : ι ↦ c) = c := by
      obtain ⟨i, hi⟩ := MechanismDesign.exists_bid_eq_maxBid (fun _ : ι ↦ c)
      exact hi.symm
    rw [hmax, sub_self]
  · exact bidGap_of_card_le_one (not_lt.mp hcard) _

/-- Positive homogeneity of `bidGap`: for $c \ge 0$, scaling all bids by $c$ scales `bidGap` by
$c$. -/
theorem bidGap_const_mul {ι : Type*} [Fintype ι] {c : ℝ} (hc : 0 ≤ c) (b : ι → ℝ) :
    bidGap (fun i ↦ c * b i) = c * bidGap b := by
  by_cases hcard : 1 < Fintype.card ι
  · have : Nonempty ι := Fintype.card_pos_iff.mp (lt_trans zero_lt_one hcard)
    rw [bidGap_eq_sub_secondMax hcard, bidGap_eq_sub_secondMax hcard,
      maxBid_const_mul hc b, secondMax_const_mul hc b]
    ring
  · rw [bidGap_of_card_le_one (not_lt.mp hcard) (fun i ↦ c * b i),
      bidGap_of_card_le_one (not_lt.mp hcard) b, mul_zero]

/-- Shift invariance of `bidGap`: adding a constant $c$ to every coordinate leaves `bidGap`
unchanged. -/
theorem bidGap_add_const {ι : Type*} [Fintype ι] (c : ℝ) (b : ι → ℝ) :
    bidGap (fun i ↦ b i + c) = bidGap b := by
  by_cases hcard : 1 < Fintype.card ι
  · have : Nonempty ι := Fintype.card_pos_iff.mp (lt_trans zero_lt_one hcard)
    rw [bidGap_eq_sub_secondMax hcard, bidGap_eq_sub_secondMax hcard,
      maxBid_add_const c b, secondMax_add_const hcard c b]
    ring
  · rw [bidGap_of_card_le_one (not_lt.mp hcard) (fun i ↦ b i + c),
      bidGap_of_card_le_one (not_lt.mp hcard) b]

end BidGap

/-! ### Quantitative perturbation stability and persistence of the unique maximizer -/

section PerturbationStability

/-- Uniform Lipschitz stability of `MechanismDesign.maxBid` in the $\ell_\infty$-norm. -/
theorem abs_maxBid_sub_le {ι : Type*} [Fintype ι] [Nonempty ι] {b b' : ι → ℝ} {δ : ℝ}
    (hδ : ∀ i, |b' i - b i| ≤ δ) :
    |MechanismDesign.maxBid b' - MechanismDesign.maxBid b| ≤ δ := by
  have hle₁ : MechanismDesign.maxBid b' ≤ MechanismDesign.maxBid b + δ := by
    rw [MechanismDesign.maxBid_le_iff]
    intro i
    have hi : b' i - b i ≤ δ := (abs_sub_le_iff.mp (hδ i)).1
    linarith [MechanismDesign.le_maxBid b i]
  have hle₂ : MechanismDesign.maxBid b ≤ MechanismDesign.maxBid b' + δ := by
    rw [MechanismDesign.maxBid_le_iff]
    intro i
    have hi : b i - b' i ≤ δ := (abs_sub_le_iff.mp (hδ i)).2
    linarith [MechanismDesign.le_maxBid b' i]
  exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩

private lemma secondMax_le_add_of_abs_sub_le {ι : Type*} [Fintype ι]
    (hcard : 1 < Fintype.card ι) {b b' : ι → ℝ} {δ : ℝ} (hδ : ∀ i, |b' i - b i| ≤ δ) :
    secondMax b' ≤ secondMax b + δ := by
  have : Nonempty ι := Fintype.card_pos_iff.mp (lt_trans zero_lt_one hcard)
  obtain ⟨i₀, hi₀⟩ := MechanismDesign.exists_bid_eq_maxBid b
  obtain ⟨i₁, j₁, hne, hi₁, hj₁⟩ := exists_ne_and_bid_eq_secondMax hcard b'
  rcases ne_or_eq j₁ i₀ with hj₁i₀ | rfl
  · have hbj : b j₁ ≤ secondMax b := le_secondMax_of_ne_max hcard hj₁i₀.symm hi₀
    have hdiff : b' j₁ - b j₁ ≤ δ := (abs_sub_le_iff.mp (hδ j₁)).1
    linarith
  · have hbi : b i₁ ≤ secondMax b := le_secondMax_of_ne_max hcard hne.symm hi₀
    have hle : b' j₁ ≤ b' i₁ := hi₁ ▸ (hj₁ ▸ secondMax_le_maxBid hcard b')
    have hdiff : b' i₁ - b i₁ ≤ δ := (abs_sub_le_iff.mp (hδ i₁)).1
    linarith

/-- Uniform Lipschitz stability of `secondMax` in the $\ell_\infty$-norm whenever
$|\iota| \ge 2$. -/
theorem abs_secondMax_sub_le {ι : Type*} [Fintype ι] (hcard : 1 < Fintype.card ι)
    {b b' : ι → ℝ} {δ : ℝ} (hδ : ∀ i, |b' i - b i| ≤ δ) :
    |secondMax b' - secondMax b| ≤ δ := by
  have hδ' : ∀ i, |b i - b' i| ≤ δ := fun i ↦ (abs_sub_comm (b i) (b' i)) ▸ hδ i
  have h₁ : secondMax b' ≤ secondMax b + δ := secondMax_le_add_of_abs_sub_le hcard hδ
  have h₂ : secondMax b ≤ secondMax b' + δ := secondMax_le_add_of_abs_sub_le hcard hδ'
  exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩

/-- Uniform $2$-Lipschitz stability of `bidGap` in the $\ell_\infty$-norm. -/
theorem abs_bidGap_sub_le {ι : Type*} [Fintype ι] {b b' : ι → ℝ} {δ : ℝ} (hδ0 : 0 ≤ δ)
    (hδ : ∀ i, |b' i - b i| ≤ δ) :
    |bidGap b' - bidGap b| ≤ 2 * δ := by
  by_cases hcard : 1 < Fintype.card ι
  · have : Nonempty ι := Fintype.card_pos_iff.mp (lt_trans zero_lt_one hcard)
    rw [bidGap_eq_sub_secondMax hcard b', bidGap_eq_sub_secondMax hcard b]
    have h₁ := abs_sub_le_iff.mp (abs_maxBid_sub_le hδ)
    have h₂ := abs_sub_le_iff.mp (abs_secondMax_sub_le hcard hδ)
    exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
  · rw [bidGap_of_card_le_one (not_lt.mp hcard) b', bidGap_of_card_le_one (not_lt.mp hcard) b,
      sub_self, abs_zero]
    linarith

/-- Quantitative lower bound on `bidGap` under uniform perturbations of magnitude at most
$\delta \ge 0$: $\mathrm{bidGap}(b) - 2\delta \le \mathrm{bidGap}(b')$. -/
theorem bidGap_sub_two_mul_le_of_abs_sub_le {ι : Type*} [Fintype ι] {b b' : ι → ℝ} {δ : ℝ}
    (hδ0 : 0 ≤ δ) (hδ : ∀ i, |b' i - b i| ≤ δ) :
    bidGap b - 2 * δ ≤ bidGap b' := by
  have h := (abs_sub_le_iff.mp (abs_bidGap_sub_le hδ0 hδ)).2
  linarith

/-- Quantitative lower bound on `bidGap` in terms of the exact $\ell_\infty$ perturbation
$\sup_i |b'_i - b_i|$:
$\mathrm{bidGap}(b) - 2 \max_i |b'_i - b_i| \le \mathrm{bidGap}(b')$. -/
theorem bidGap_sub_two_mul_maxBid_le {ι : Type*} [Fintype ι] [Nonempty ι] (b b' : ι → ℝ) :
    bidGap b - 2 * MechanismDesign.maxBid (fun i ↦ |b' i - b i|) ≤ bidGap b' := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have hδ0 : 0 ≤ MechanismDesign.maxBid (fun i ↦ |b' i - b i|) :=
    (abs_nonneg (b' i₀ - b i₀)).trans (MechanismDesign.le_maxBid (fun i ↦ |b' i - b i|) i₀)
  exact bidGap_sub_two_mul_le_of_abs_sub_le hδ0
    fun i ↦ MechanismDesign.le_maxBid (fun j ↦ |b' j - b j|) i

/-- **Stability of the unique strict maximizer under half-gap perturbations**: if `0 < bidGap b`,
$b_{i_0} = \max_i b_i$, and $|b'_i - b_i| < \mathrm{bidGap}(b) / 2$ for every $i \in \iota$, then
$i_0$ remains the unique strict maximizer of $b'$ and `0 < bidGap b'`. -/
theorem existsUnique_maximizer_of_abs_sub_lt_half_bidGap {ι : Type*} [Fintype ι] [Nonempty ι]
    {b b' : ι → ℝ} {i₀ : ι} (hpos : 0 < bidGap b) (hmax : b i₀ = MechanismDesign.maxBid b)
    (hpert : ∀ i, |b' i - b i| < bidGap b / 2) :
    b' i₀ = MechanismDesign.maxBid b' ∧ (∀ j ≠ i₀, b' j < b' i₀) ∧ 0 < bidGap b' := by
  have hcard : 1 < Fintype.card ι := one_lt_card_of_bidGap_pos hpos
  have hstrict : ∀ j ≠ i₀, b' j < b' i₀ := by
    intro j hj
    have hbj : b j ≤ secondMax b := le_secondMax_of_ne_max hcard hj.symm hmax
    have hgap : secondMax b = b i₀ - bidGap b := by
      rw [bidGap_eq_sub_secondMax hcard b, hmax]
      ring
    have hj_pert : b' j - b j < bidGap b / 2 := (abs_sub_lt_iff.mp (hpert j)).1
    have hi_pert : b i₀ - b' i₀ < bidGap b / 2 := (abs_sub_lt_iff.mp (hpert i₀)).2
    linarith
  have hmax' : b' i₀ = MechanismDesign.maxBid b' := by
    apply le_antisymm (MechanismDesign.le_maxBid b' i₀)
    rw [MechanismDesign.maxBid_le_iff]
    intro j
    rcases eq_or_ne j i₀ with rfl | hj
    · exact le_rfl
    · exact (hstrict j hj).le
  have hpos' : 0 < bidGap b' := by
    obtain ⟨k, hk⟩ := MechanismDesign.exists_bid_eq_maxBid (fun i ↦ |b' i - b i|)
    have hk_lt : MechanismDesign.maxBid (fun i ↦ |b' i - b i|) < bidGap b / 2 :=
      hk ▸ hpert k
    linarith [bidGap_sub_two_mul_maxBid_le b b']
  exact ⟨hmax', hstrict, hpos'⟩

end PerturbationStability

/-! ### Concrete `Fin 3` evaluation witnesses -/

section Witnesses

private lemma maxBid_fin3_strict :
    MechanismDesign.maxBid ![(1 : ℝ), 1, 2] = 2 := by
  apply le_antisymm
  · rw [MechanismDesign.maxBid_le_iff]
    intro i
    fin_cases i <;> norm_num
  · simpa using MechanismDesign.le_maxBid ![(1 : ℝ), 1, 2] 2

/-- Concrete strict-winner `secondMax` witness on `Fin 3`: `secondMax ![1, 1, 2] = 1`. -/
theorem secondMax_fin3_strict_witness : secondMax ![(1 : ℝ), 1, 2] = 1 := by
  have hcard : 1 < Fintype.card (Fin 3) := by decide
  have hmax : (![(1 : ℝ), 1, 2] : Fin 3 → ℝ) 2 = MechanismDesign.maxBid ![(1 : ℝ), 1, 2] := by
    rw [maxBid_fin3_strict]
    norm_num
  rw [secondMax_eq_maxOtherBid_of_eq hcard hmax]
  apply le_antisymm
  · rw [MechanismDesign.maxOtherBid_le_iff hcard]
    intro j hj
    fin_cases j
    · norm_num
    · norm_num
    · exact absurd rfl hj
  · have hne : (0 : Fin 3) ≠ 2 := by decide
    simpa using MechanismDesign.le_maxOtherBid hcard ![(1 : ℝ), 1, 2] hne

/-- Concrete strict-winner `bidGap` witness on `Fin 3`: `bidGap ![1, 1, 2] = 1`. -/
theorem bidGap_fin3_strict_witness : bidGap ![(1 : ℝ), 1, 2] = 1 := by
  have hcard : 1 < Fintype.card (Fin 3) := by decide
  rw [bidGap_eq_sub_secondMax hcard, maxBid_fin3_strict, secondMax_fin3_strict_witness]
  norm_num

private lemma maxBid_fin3_tie :
    MechanismDesign.maxBid ![(2 : ℝ), 2, 1] = 2 := by
  apply le_antisymm
  · rw [MechanismDesign.maxBid_le_iff]
    intro i
    fin_cases i <;> norm_num
  · simpa using MechanismDesign.le_maxBid ![(2 : ℝ), 2, 1] 0

/-- Concrete tied `secondMax` witness on `Fin 3`: `secondMax ![2, 2, 1] = 2`. -/
theorem secondMax_fin3_tie_witness : secondMax ![(2 : ℝ), 2, 1] = 2 := by
  have hcard : 1 < Fintype.card (Fin 3) := by decide
  have hmax : (![(2 : ℝ), 2, 1] : Fin 3 → ℝ) 0 = MechanismDesign.maxBid ![(2 : ℝ), 2, 1] := by
    rw [maxBid_fin3_tie]
    norm_num
  rw [secondMax_eq_maxOtherBid_of_eq hcard hmax]
  apply le_antisymm
  · rw [MechanismDesign.maxOtherBid_le_iff hcard]
    intro j hj
    fin_cases j
    · exact absurd rfl hj
    · norm_num
    · norm_num
  · have hne : (1 : Fin 3) ≠ 0 := by decide
    simpa using MechanismDesign.le_maxOtherBid hcard ![(2 : ℝ), 2, 1] hne

/-- Concrete tied `bidGap` witness on `Fin 3`: `bidGap ![2, 2, 1] = 0`. -/
theorem bidGap_fin3_tie_witness : bidGap ![(2 : ℝ), 2, 1] = 0 := by
  have hcard : 1 < Fintype.card (Fin 3) := by decide
  rw [bidGap_eq_sub_secondMax hcard, maxBid_fin3_tie, secondMax_fin3_tie_witness, sub_self]

end Witnesses

end GameTheory
