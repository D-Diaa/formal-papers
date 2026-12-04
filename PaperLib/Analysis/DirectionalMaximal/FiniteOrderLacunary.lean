module

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Data.Set.Countable
public import Mathlib.Topology.MetricSpace.Bounded

import Mathlib.Analysis.Real.Cardinality

/-!
# Parameterized Finite-Order Lacunary Sets in `ℝ`

This module develops parameterized finite-order lacunarity (`λ ∈ (0, 1)`, covering multiplicity
`R ≥ 1`), generalizing fixed-ratio lacunarity to arbitrary contraction rates `λ ∈ (0, 1)` and
admissible finite decompositions `Λ(N, λ; R)`.

## Main declarations

* `MeasureTheory.IsLacunarySeqWith`, `MeasureTheory.IsMonotoneLacunary`: contracting sequences
  with rate `λ ∈ (0, 1)` and monotone lacunary sequences, together with convergence to the limit
  point, strict separation from the limit, boundedness, consecutive-gap characterization, affine
  stability, and geometric power witnesses.
* `MeasureTheory.IsGapEndpointPair`, `MeasureTheory.IsLacunarySetWith`: open gap endpoint pairs
  and recursive `N`-order lacunary sets `Λ(N, λ)` using half-open gap intervals `[x, y)`, with
  subset heredity, boundedness, monotonicity in order `N` and rate `λ`, range membership, positive
  affine stability, countability, and a counterexample showing failure under sign reversal.
* `MeasureTheory.IsAdmissibleLacunary`, `MeasureTheory.IsAdFinLac`, `MeasureTheory.IsSubLac`:
  admissible finite-order lacunary sets `Λ(N, λ; R)` covered by `R ≥ 1` sets in `Λ(N, λ)`,
  finitely admissible lacunary sets (`AdFinLac`), and non-admissible (`SubLac`) sets, including
  monotonicity, finite-union and full affine closure, boundedness, countability, and failure on
  uncountable sets, open intervals, and sets dense in an open interval.
-/

public section

namespace MeasureTheory

open Set Filter Topology

/-! ### Lacunary sequences and monotone lacunary sequences -/

/-- A sequence `a : ℕ → ℝ` is `lam`-lacunary with limit point `α` if `0 < lam < 1`, `range a`
is infinite and bounded, and `|a (j + 1) - α| ≤ lam * |a j - α|` for every `j`. -/
def IsLacunarySeqWith (lam : ℝ) (a : ℕ → ℝ) (α : ℝ) : Prop :=
  0 < lam ∧ lam < 1 ∧ (Set.range a).Infinite ∧ Bornology.IsBounded (Set.range a) ∧
    ∀ j : ℕ, |a (j + 1) - α| ≤ lam * |a j - α|

/-- Definitional unfolding of `IsLacunarySeqWith`. -/
lemma isLacunarySeqWith_def (lam : ℝ) (a : ℕ → ℝ) (α : ℝ) :
    IsLacunarySeqWith lam a α =
      (0 < lam ∧ lam < 1 ∧ (Set.range a).Infinite ∧ Bornology.IsBounded (Set.range a) ∧
        ∀ j : ℕ, |a (j + 1) - α| ≤ lam * |a j - α|) := by rfl

/-- Characterization of `IsLacunarySeqWith`. -/
@[simp, grind =]
lemma isLacunarySeqWith_iff (lam : ℝ) (a : ℕ → ℝ) (α : ℝ) :
    IsLacunarySeqWith lam a α ↔
      0 < lam ∧ lam < 1 ∧ (Set.range a).Infinite ∧ Bornology.IsBounded (Set.range a) ∧
        ∀ j : ℕ, |a (j + 1) - α| ≤ lam * |a j - α| := by rfl

/-- A sequence `a : ℕ → ℝ` is monotone `lam`-lacunary with limit point `α` if `0 < lam < 1`,
`a` is strictly monotone or strictly antitone, and `|a (j + 1) - α| ≤ lam * |a j - α|` for all
`j`. -/
def IsMonotoneLacunary (lam : ℝ) (a : ℕ → ℝ) (α : ℝ) : Prop :=
  0 < lam ∧ lam < 1 ∧ (StrictMono a ∨ StrictAnti a) ∧
    ∀ j : ℕ, |a (j + 1) - α| ≤ lam * |a j - α|

/-- Definitional unfolding of `IsMonotoneLacunary`. -/
lemma isMonotoneLacunary_def (lam : ℝ) (a : ℕ → ℝ) (α : ℝ) :
    IsMonotoneLacunary lam a α =
      (0 < lam ∧ lam < 1 ∧ (StrictMono a ∨ StrictAnti a) ∧
        ∀ j : ℕ, |a (j + 1) - α| ≤ lam * |a j - α|) := by rfl

/-- Characterization of `IsMonotoneLacunary`. -/
@[simp, grind =]
lemma isMonotoneLacunary_iff (lam : ℝ) (a : ℕ → ℝ) (α : ℝ) :
    IsMonotoneLacunary lam a α ↔
      0 < lam ∧ lam < 1 ∧ (StrictMono a ∨ StrictAnti a) ∧
        ∀ j : ℕ, |a (j + 1) - α| ≤ lam * |a j - α| := by rfl

private lemma dist_add_le_of_step {lam : ℝ} {a : ℕ → ℝ} {α : ℝ} (h0 : 0 ≤ lam)
    (hstep : ∀ j : ℕ, |a (j + 1) - α| ≤ lam * |a j - α|) (k d : ℕ) :
    |a (k + d) - α| ≤ lam ^ d * |a k - α| := by
  induction d with
  | zero => simp
  | succ d ih =>
    calc |a (k + (d + 1)) - α| = |a (k + d + 1) - α| := by rw [add_assoc]
      _ ≤ lam * |a (k + d) - α| := hstep (k + d)
      _ ≤ lam * (lam ^ d * |a k - α|) := mul_le_mul_of_nonneg_left ih h0
      _ = lam ^ (d + 1) * |a k - α| := by ring

private lemma tendsto_of_step {lam : ℝ} {a : ℕ → ℝ} {α : ℝ} (h0 : 0 < lam) (h1 : lam < 1)
    (hstep : ∀ j : ℕ, |a (j + 1) - α| ≤ lam * |a j - α|) :
    Filter.Tendsto a Filter.atTop (nhds α) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hpow : Filter.Tendsto (fun j : ℕ ↦ lam ^ j * |a 0 - α|) Filter.atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one h0.le h1).mul_const |a 0 - α|
  obtain ⟨N, hN⟩ := ((tendsto_order.mp hpow).2 ε hε).exists_forall_of_atTop
  refine ⟨N, fun j hj ↦ ?_⟩
  rw [Real.dist_eq]
  exact lt_of_le_of_lt (by simpa using dist_add_le_of_step h0.le hstep 0 j) (hN j hj)

/-- Every term of a `lam`-lacunary sequence is distinct from its limit point `α`. -/
lemma IsLacunarySeqWith.ne_limit {lam : ℝ} {a : ℕ → ℝ} {α : ℝ}
    (h : IsLacunarySeqWith lam a α) (j : ℕ) : a j ≠ α := by
  intro hj
  have htail : ∀ k : ℕ, a (j + k) = α := fun k ↦ by
    have hk := dist_add_le_of_step h.1.le h.2.2.2.2 j k
    rw [hj, sub_self, abs_zero, mul_zero] at hk
    exact sub_eq_zero.mp (abs_nonpos_iff.mp hk)
  have hsub : Set.range a ⊆ ((Finset.range (j + 1)).image a : Set ℝ) := by
    rintro _ ⟨n, rfl⟩
    by_cases hn : n ≤ j
    · exact Finset.mem_coe.mpr (Finset.mem_image_of_mem a (Finset.mem_range.mpr (by omega)))
    · have h1 : a (j + (n - j)) = α := htail (n - j)
      rw [show j + (n - j) = n by omega, ← hj] at h1
      rw [h1]
      exact Finset.mem_coe.mpr (Finset.mem_image_of_mem a (Finset.mem_range.mpr (by omega)))
  exact h.2.2.1 ((Finset.finite_toSet _).subset hsub)

/-- Every `lam`-lacunary sequence is injective. -/
lemma IsLacunarySeqWith.injective {lam : ℝ} {a : ℕ → ℝ} {α : ℝ}
    (h : IsLacunarySeqWith lam a α) : Function.Injective a := by
  intro i j hij
  wlog hle : i ≤ j generalizing i j
  · exact (this hij.symm (le_of_not_ge hle)).symm
  rcases eq_or_lt_of_le hle with rfl | hlt
  · rfl
  · exfalso
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_lt hlt
    have hk := dist_add_le_of_step h.1.le h.2.2.2.2 i (d + 1)
    rw [show i + (d + 1) = j by omega, ← hij] at hk
    have hpow : lam ^ (d + 1) < 1 := pow_lt_one₀ h.1.le h.2.1 (Nat.succ_ne_zero d)
    have hpos : 0 < |a i - α| := abs_pos.mpr (sub_ne_zero.mpr (h.ne_limit i))
    nlinarith

/-- Every `lam`-lacunary sequence converges to its limit point `α`. -/
lemma IsLacunarySeqWith.tendsto_limit {lam : ℝ} {a : ℕ → ℝ} {α : ℝ}
    (h : IsLacunarySeqWith lam a α) : Filter.Tendsto a Filter.atTop (nhds α) :=
  tendsto_of_step h.1 h.2.1 h.2.2.2.2

/-- Every term of a monotone lacunary sequence differs from its limit point `α`. -/
lemma IsMonotoneLacunary.ne_limit {lam : ℝ} {a : ℕ → ℝ} {α : ℝ}
    (h : IsMonotoneLacunary lam a α) (j : ℕ) : a j ≠ α := by
  intro hj
  have h1 : |a (j + 1) - α| ≤ lam * |a j - α| := h.2.2.2 j
  rw [hj, sub_self, abs_zero, mul_zero] at h1
  have hj1 : a (j + 1) = a j := (sub_eq_zero.mp (abs_nonpos_iff.mp h1)).trans hj.symm
  rcases h.2.2.1 with hs | hs
  · exact (hs (Nat.lt_succ_self j)).ne' hj1
  · exact (hs (Nat.lt_succ_self j)).ne hj1

/-- Every monotone lacunary sequence converges to its limit point `α`. -/
lemma IsMonotoneLacunary.tendsto_limit {lam : ℝ} {a : ℕ → ℝ} {α : ℝ}
    (h : IsMonotoneLacunary lam a α) : Filter.Tendsto a Filter.atTop (nhds α) :=
  tendsto_of_step h.1 h.2.1 h.2.2.2

/-- A strictly increasing lacunary sequence lies strictly below its limit `α`. -/
lemma IsMonotoneLacunary.lt_limit_of_strictMono {lam : ℝ} {a : ℕ → ℝ} {α : ℝ}
    (h : IsMonotoneLacunary lam a α) (hs : StrictMono a) (j : ℕ) : a j < α :=
  lt_of_le_of_ne (le_of_tendsto_of_tendsto tendsto_const_nhds h.tendsto_limit
    (Filter.eventually_atTop.mpr ⟨j, fun _ hk ↦ hs.monotone hk⟩)) (h.ne_limit j)

/-- A strictly decreasing lacunary sequence lies strictly above its limit `α`. -/
lemma IsMonotoneLacunary.limit_lt_of_strictAnti {lam : ℝ} {a : ℕ → ℝ} {α : ℝ}
    (h : IsMonotoneLacunary lam a α) (hs : StrictAnti a) (j : ℕ) : α < a j :=
  lt_of_le_of_ne (le_of_tendsto_of_tendsto h.tendsto_limit tendsto_const_nhds
    (Filter.eventually_atTop.mpr ⟨j, fun _ hk ↦ hs.antitone hk⟩)) (h.ne_limit j).symm

/-- The range of a monotone lacunary sequence is bounded below. -/
lemma IsMonotoneLacunary.bddBelow {lam : ℝ} {a : ℕ → ℝ} {α : ℝ}
    (h : IsMonotoneLacunary lam a α) : BddBelow (Set.range a) := by
  rcases h.2.2.1 with hs | hs
  · exact ⟨a 0, by rintro _ ⟨j, rfl⟩; exact hs.monotone (Nat.zero_le j)⟩
  · exact ⟨α, by rintro _ ⟨j, rfl⟩; exact (h.limit_lt_of_strictAnti hs j).le⟩

/-- The range of a monotone lacunary sequence is bounded above. -/
lemma IsMonotoneLacunary.bddAbove {lam : ℝ} {a : ℕ → ℝ} {α : ℝ}
    (h : IsMonotoneLacunary lam a α) : BddAbove (Set.range a) := by
  rcases h.2.2.1 with hs | hs
  · exact ⟨α, by rintro _ ⟨j, rfl⟩; exact (h.lt_limit_of_strictMono hs j).le⟩
  · exact ⟨a 0, by rintro _ ⟨j, rfl⟩; exact hs.antitone (Nat.zero_le j)⟩

/-- The range of a monotone lacunary sequence is bounded. -/
lemma IsMonotoneLacunary.isBounded {lam : ℝ} {a : ℕ → ℝ} {α : ℝ}
    (h : IsMonotoneLacunary lam a α) : Bornology.IsBounded (Set.range a) := by
  refine (Metric.isBounded_Icc (min (a 0) α) (max (a 0) α)).subset ?_
  rintro _ ⟨j, rfl⟩
  rcases h.2.2.1 with hs | hs
  · exact ⟨le_trans (min_le_left _ _) (hs.monotone (Nat.zero_le j)),
      le_trans (h.lt_limit_of_strictMono hs j).le (le_max_right _ _)⟩
  · exact ⟨le_trans (min_le_right _ _) (h.limit_lt_of_strictAnti hs j).le,
      le_trans (hs.antitone (Nat.zero_le j)) (le_max_left _ _)⟩

/-- Every monotone lacunary sequence is a `lam`-lacunary sequence. -/
lemma IsMonotoneLacunary.isLacunarySeqWith {lam : ℝ} {a : ℕ → ℝ} {α : ℝ}
    (h : IsMonotoneLacunary lam a α) : IsLacunarySeqWith lam a α := by
  refine ⟨h.1, h.2.1, ?_, h.isBounded, h.2.2.2⟩
  rcases h.2.2.1 with hs | hs
  · exact Set.infinite_range_of_injective hs.injective
  · exact Set.infinite_range_of_injective hs.injective

/-- Two points `x < y` in the range of a monotone lacunary sequence bound an open gap disjoint
from the range if and only if they are consecutive terms `a j` and `a (j + 1)`. -/
lemma IsMonotoneLacunary.gap_iff_consecutive {lam : ℝ} {a : ℕ → ℝ} {α : ℝ}
    (h : IsMonotoneLacunary lam a α) {x y : ℝ} (hx : x ∈ Set.range a) (hy : y ∈ Set.range a)
    (hxy : x < y) :
    Disjoint (Set.Ioo x y) (Set.range a) ↔
      ∃ j : ℕ, (x = a j ∧ y = a (j + 1)) ∨ (y = a j ∧ x = a (j + 1)) := by
  rcases hx with ⟨i, rfl⟩; rcases hy with ⟨k, rfl⟩
  rcases h.2.2.1 with hs | hs
  · have hik : i < k := hs.lt_iff_lt.mp hxy
    constructor
    · intro hdisj
      by_cases hk : k = i + 1
      · exact ⟨i, Or.inl ⟨rfl, by rw [hk]⟩⟩
      · exact False.elim
          (Set.disjoint_left.mp hdisj ⟨hs (Nat.lt_succ_self i), hs (by omega)⟩ ⟨i + 1, rfl⟩)
    · rintro ⟨j, ⟨hxi, hyk⟩ | ⟨hyi, hxk⟩⟩
      · rw [hs.injective hxi, hs.injective hyk, Set.disjoint_left]
        rintro _ ⟨h1, h2⟩ ⟨m, rfl⟩
        rcases le_or_gt m j with hm | hm
        · linarith [hs.monotone hm]
        · linarith [hs.monotone (by omega : j + 1 ≤ m)]
      · rw [hs.injective hyi, hs.injective hxk] at hxy; linarith [hs (Nat.lt_succ_self j)]
  · have hki : k < i := hs.lt_iff_gt.mp hxy
    constructor
    · intro hdisj
      by_cases hi : i = k + 1
      · exact ⟨k, Or.inr ⟨rfl, by rw [hi]⟩⟩
      · exact False.elim
          (Set.disjoint_left.mp hdisj ⟨hs (by omega), hs (Nat.lt_succ_self k)⟩ ⟨k + 1, rfl⟩)
    · rintro ⟨j, ⟨hxi, hyk⟩ | ⟨hyi, hxk⟩⟩
      · rw [hs.injective hxi, hs.injective hyk] at hxy; linarith [hs (Nat.lt_succ_self j)]
      · rw [hs.injective hyi, hs.injective hxk, Set.disjoint_left]
        rintro _ ⟨h1, h2⟩ ⟨m, rfl⟩
        rcases le_or_gt m j with hm | hm
        · linarith [hs.antitone hm]
        · linarith [hs.antitone (by omega : j + 1 ≤ m)]

/-- Monotone lacunarity is preserved under nondegenerate affine transformations `x ↦ c₁ * x + c₂`
(`c₁ ≠ 0`). -/
lemma IsMonotoneLacunary.affine_map {lam : ℝ} {a : ℕ → ℝ} {α : ℝ}
    (h : IsMonotoneLacunary lam a α) {c₁ c₂ : ℝ} (hc₁ : c₁ ≠ 0) :
    IsMonotoneLacunary lam (fun j ↦ c₁ * a j + c₂) (c₁ * α + c₂) := by
  refine ⟨h.1, h.2.1, ?_, fun j ↦ ?_⟩
  · rcases hc₁.lt_or_gt with hc | hc <;> rcases h.2.2.1 with hs | hs
    · exact Or.inr fun _ _ hlt ↦ by nlinarith [hs hlt]
    · exact Or.inl fun _ _ hlt ↦ by nlinarith [hs hlt]
    · exact Or.inl fun _ _ hlt ↦ by nlinarith [hs hlt]
    · exact Or.inr fun _ _ hlt ↦ by nlinarith [hs hlt]
  · have h1 : |(c₁ * a (j + 1) + c₂) - (c₁ * α + c₂)| = |c₁| * |a (j + 1) - α| := by
      rw [show c₁ * a (j + 1) + c₂ - (c₁ * α + c₂) = c₁ * (a (j + 1) - α) by ring, abs_mul]
    have h2 : |(c₁ * a j + c₂) - (c₁ * α + c₂)| = |c₁| * |a j - α| := by
      rw [show c₁ * a j + c₂ - (c₁ * α + c₂) = c₁ * (a j - α) by ring, abs_mul]
    rw [h1, h2]
    calc |c₁| * |a (j + 1) - α|
        ≤ |c₁| * (lam * |a j - α|) := mul_le_mul_of_nonneg_left (h.2.2.2 j) (abs_nonneg _)
      _ = lam * (|c₁| * |a j - α|) := by ring

/-- The geometric sequence `j ↦ lam ^ (j + 1)` is monotone `lam`-lacunary with limit `0` for
every `0 < lam < 1`. -/
lemma isMonotoneLacunary_geom_pow {lam : ℝ} (h0 : 0 < lam) (h1 : lam < 1) :
    IsMonotoneLacunary lam (fun j : ℕ ↦ lam ^ (j + 1)) 0 := by
  refine ⟨h0, h1, Or.inr fun _ _ hij ↦
    pow_lt_pow_right_of_lt_one₀ h0 h1 (Nat.succ_lt_succ hij), fun j ↦ ?_⟩
  simp only [sub_zero, abs_of_pos (pow_pos h0 _)]
  rw [pow_succ']

private lemma sInf_range_eq_of_strictMono {lam : ℝ} {a : ℕ → ℝ} {α : ℝ}
    (h : IsMonotoneLacunary lam a α) (hs : StrictMono a) : sInf (Set.range a) = a 0 :=
  le_antisymm (csInf_le h.bddBelow ⟨0, rfl⟩)
    (le_csInf (Set.range_nonempty a) (by rintro _ ⟨j, rfl⟩; exact hs.monotone (Nat.zero_le j)))

private lemma sSup_range_eq_of_strictMono {lam : ℝ} {a : ℕ → ℝ} {α : ℝ}
    (h : IsMonotoneLacunary lam a α) (hs : StrictMono a) : sSup (Set.range a) = α :=
  le_antisymm (csSup_le (Set.range_nonempty a)
      (by rintro _ ⟨j, rfl⟩; exact (h.lt_limit_of_strictMono hs j).le))
    (le_of_tendsto h.tendsto_limit
      (Filter.Eventually.of_forall fun j ↦ le_csSup h.bddAbove ⟨j, rfl⟩))

private lemma sInf_range_eq_of_strictAnti {lam : ℝ} {a : ℕ → ℝ} {α : ℝ}
    (h : IsMonotoneLacunary lam a α) (hs : StrictAnti a) : sInf (Set.range a) = α :=
  le_antisymm (ge_of_tendsto h.tendsto_limit
      (Filter.Eventually.of_forall fun j ↦ csInf_le h.bddBelow ⟨j, rfl⟩))
    (le_csInf (Set.range_nonempty a)
      (by rintro _ ⟨j, rfl⟩; exact (h.limit_lt_of_strictAnti hs j).le))

private lemma sSup_range_eq_of_strictAnti {lam : ℝ} {a : ℕ → ℝ} {α : ℝ}
    (h : IsMonotoneLacunary lam a α) (hs : StrictAnti a) : sSup (Set.range a) = a 0 :=
  le_antisymm
    (csSup_le (Set.range_nonempty a) (by rintro _ ⟨j, rfl⟩; exact hs.antitone (Nat.zero_le j)))
    (le_csSup h.bddAbove ⟨0, rfl⟩)

private lemma sInf_range_mem_insert {lam : ℝ} {a : ℕ → ℝ} {α : ℝ}
    (h : IsMonotoneLacunary lam a α) : sInf (Set.range a) ∈ insert α (Set.range a) := by
  rcases h.2.2.1 with hs | hs
  · rw [sInf_range_eq_of_strictMono h hs]; exact Or.inr ⟨0, rfl⟩
  · rw [sInf_range_eq_of_strictAnti h hs]; exact Or.inl rfl

private lemma sSup_range_mem_insert {lam : ℝ} {a : ℕ → ℝ} {α : ℝ}
    (h : IsMonotoneLacunary lam a α) : sSup (Set.range a) ∈ insert α (Set.range a) := by
  rcases h.2.2.1 with hs | hs
  · rw [sSup_range_eq_of_strictMono h hs]; exact Or.inl rfl
  · rw [sSup_range_eq_of_strictAnti h hs]; exact Or.inr ⟨0, rfl⟩

/-! ### Gap endpoint pairs and parameterized `N`-order lacunary sets -/

/-- A pair `(a, b)` is a gap endpoint pair of `A ⊆ ℝ` if `a, b ∈ A`, `a < b`, and `(a, b)` is
disjoint from `A`. -/
def IsGapEndpointPair (A : Set ℝ) (a b : ℝ) : Prop :=
  a ∈ A ∧ b ∈ A ∧ a < b ∧ Disjoint (Set.Ioo a b) A

/-- Definitional unfolding of `IsGapEndpointPair`. -/
lemma isGapEndpointPair_def (A : Set ℝ) (a b : ℝ) :
    IsGapEndpointPair A a b = (a ∈ A ∧ b ∈ A ∧ a < b ∧ Disjoint (Set.Ioo a b) A) := by rfl

/-- Characterization of `IsGapEndpointPair`. -/
@[simp, grind =]
lemma isGapEndpointPair_iff (A : Set ℝ) (a b : ℝ) :
    IsGapEndpointPair A a b ↔ a ∈ A ∧ b ∈ A ∧ a < b ∧ Disjoint (Set.Ioo a b) A := by rfl

private lemma isGapEndpointPair_eq_of_nonempty_inter_Ico {A : Set ℝ} {x₁ y₁ x₂ y₂ : ℝ}
    (h1 : IsGapEndpointPair A x₁ y₁) (h2 : IsGapEndpointPair A x₂ y₂)
    (hne : (Set.Ico x₁ y₁ ∩ Set.Ico x₂ y₂).Nonempty) : x₁ = x₂ ∧ y₁ = y₂ := by
  rcases hne with ⟨z, ⟨hx₁z, hzy₁⟩, ⟨hx₂z, hzy₂⟩⟩
  have hxx : x₁ = x₂ := by
    by_contra hne_x
    rcases lt_or_gt_of_ne hne_x with hlt | hlt
    · exact Set.disjoint_left.mp h1.2.2.2 ⟨hlt, lt_of_le_of_lt hx₂z hzy₁⟩ h2.1
    · exact Set.disjoint_left.mp h2.2.2.2 ⟨hlt, lt_of_le_of_lt hx₁z hzy₂⟩ h1.1
  subst hxx
  refine ⟨rfl, ?_⟩
  by_contra hne_y
  rcases lt_or_gt_of_ne hne_y with hlt | hlt
  · exact Set.disjoint_left.mp h2.2.2.2 ⟨h1.2.2.1, hlt⟩ h1.2.1
  · exact Set.disjoint_left.mp h1.2.2.2 ⟨h2.2.2.1, hlt⟩ h2.2.1

private lemma mem_Icc_sInf_sSup_decomp {lam : ℝ} {a : ℕ → ℝ} {α : ℝ}
    (h : IsMonotoneLacunary lam a α) {z : ℝ}
    (hz : z ∈ Set.Icc (sInf (Set.range a)) (sSup (Set.range a))) :
    z = α ∨ z = a 0 ∨ ∃ x y : ℝ, IsGapEndpointPair (Set.range a) x y ∧ z ∈ Set.Ico x y := by
  classical
  by_cases hzα : z = α
  · exact Or.inl hzα
  by_cases hza0 : z = a 0
  · exact Or.inr (Or.inl hza0)
  right; right
  rcases h.2.2.1 with hs | hs
  · rw [sInf_range_eq_of_strictMono h hs, sSup_range_eq_of_strictMono h hs] at hz
    have hex : ∃ k : ℕ, z < a k :=
      ((tendsto_order.mp h.tendsto_limit).1 z (lt_of_le_of_ne hz.2 hzα)).exists
    let k : ℕ := Nat.find hex
    have hk_spec : z < a k := Nat.find_spec hex
    have hk0 : k ≠ 0 := fun h0 ↦ by
      have hlt : z < a 0 := by simpa [k, h0] using hk_spec
      linarith [hz.1]
    obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero hk0
    exact ⟨a j, a (j + 1), ⟨⟨j, rfl⟩, ⟨j + 1, rfl⟩, hs (Nat.lt_succ_self j),
      (h.gap_iff_consecutive ⟨j, rfl⟩ ⟨j + 1, rfl⟩ (hs (Nat.lt_succ_self j))).mpr
        ⟨j, Or.inl ⟨rfl, rfl⟩⟩⟩,
      not_lt.mp (Nat.find_min hex (by omega : j < k)), by simpa [k, hj] using hk_spec⟩
  · rw [sInf_range_eq_of_strictAnti h hs, sSup_range_eq_of_strictAnti h hs] at hz
    have hex : ∃ k : ℕ, a k ≤ z :=
      ((tendsto_order.mp h.tendsto_limit).2 z
        (lt_of_le_of_ne hz.1 (Ne.symm hzα))).exists.imp fun _ hk ↦ hk.le
    let k : ℕ := Nat.find hex
    have hk_spec : a k ≤ z := Nat.find_spec hex
    have hk0 : k ≠ 0 := fun h0 ↦ hza0 (le_antisymm hz.2 (by simpa [k, h0] using hk_spec))
    obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero hk0
    exact ⟨a (j + 1), a j, ⟨⟨j + 1, rfl⟩, ⟨j, rfl⟩, hs (Nat.lt_succ_self j),
      (h.gap_iff_consecutive ⟨j + 1, rfl⟩ ⟨j, rfl⟩ (hs (Nat.lt_succ_self j))).mpr
        ⟨j, Or.inr ⟨rfl, rfl⟩⟩⟩,
      by simpa [k, hj] using hk_spec, not_le.mp (Nat.find_min hex (by omega : j < k))⟩

/-- A set `U ⊆ ℝ` is `lam`-lacunary of order `n` (`Λ(n, lam)`) if it is a subsingleton (`n = 0`),
or if there exists a monotone `lam`-lacunary sequence `(a, α)` enclosing `U` in
`[sInf (range a), sSup (range a)]` such that `U ∩ [x, y)` is `lam`-lacunary of order `n - 1` on
every gap endpoint pair `(x, y)` of `range a`. -/
def IsLacunarySetWith : ℕ → ℝ → Set ℝ → Prop
  | 0, _, U => U.Subsingleton
  | n + 1, lam, U =>
      ∃ (a : ℕ → ℝ) (α : ℝ), IsMonotoneLacunary lam a α ∧
        U ⊆ Set.Icc (sInf (Set.range a)) (sSup (Set.range a)) ∧
        ∀ x y : ℝ, IsGapEndpointPair (Set.range a) x y →
          IsLacunarySetWith n lam (U ∩ Set.Ico x y)

/-- Definitional unfolding of `IsLacunarySetWith` at order `0`. -/
lemma isLacunarySetWith_zero_def (lam : ℝ) (U : Set ℝ) :
    IsLacunarySetWith 0 lam U = U.Subsingleton := by rfl

/-- Characterization of `IsLacunarySetWith` at order `0`. -/
@[simp, grind =]
lemma isLacunarySetWith_zero_iff (lam : ℝ) (U : Set ℝ) :
    IsLacunarySetWith 0 lam U ↔ U.Subsingleton := by rfl

/-- Definitional unfolding of `IsLacunarySetWith` at order `n + 1`. -/
lemma isLacunarySetWith_succ_def (n : ℕ) (lam : ℝ) (U : Set ℝ) :
    IsLacunarySetWith (n + 1) lam U =
      (∃ (a : ℕ → ℝ) (α : ℝ), IsMonotoneLacunary lam a α ∧
        U ⊆ Set.Icc (sInf (Set.range a)) (sSup (Set.range a)) ∧
        ∀ x y : ℝ, IsGapEndpointPair (Set.range a) x y →
          IsLacunarySetWith n lam (U ∩ Set.Ico x y)) := by rfl

/-- Characterization of `IsLacunarySetWith` at order `n + 1`. -/
@[grind =]
lemma isLacunarySetWith_succ_iff (n : ℕ) (lam : ℝ) (U : Set ℝ) :
    IsLacunarySetWith (n + 1) lam U ↔
      ∃ (a : ℕ → ℝ) (α : ℝ), IsMonotoneLacunary lam a α ∧
        U ⊆ Set.Icc (sInf (Set.range a)) (sSup (Set.range a)) ∧
        ∀ x y : ℝ, IsGapEndpointPair (Set.range a) x y →
          IsLacunarySetWith n lam (U ∩ Set.Ico x y) := by rfl

/-- `IsLacunarySetWith` is hereditary under subsets. -/
lemma IsLacunarySetWith.subset {n : ℕ} {lam : ℝ} {V U : Set ℝ} (hVU : V ⊆ U)
    (hU : IsLacunarySetWith n lam U) : IsLacunarySetWith n lam V := by
  induction n generalizing V U with
  | zero => exact hU.anti hVU
  | succ n ih =>
    rcases hU with ⟨a, α, ha, hsub, hgap⟩
    exact ⟨a, α, ha, hVU.trans hsub,
      fun x y hxy ↦ ih (Set.inter_subset_inter_left _ hVU) (hgap x y hxy)⟩

/-- Every set in `Λ(n, lam)` is bounded. -/
lemma IsLacunarySetWith.isBounded {n : ℕ} {lam : ℝ} {U : Set ℝ}
    (hU : IsLacunarySetWith n lam U) : Bornology.IsBounded U := by
  cases n with
  | zero => exact hU.finite.isBounded
  | succ n =>
    rcases hU with ⟨a, α, _, hsub, _⟩
    exact (Metric.isBounded_Icc (sInf (Set.range a)) (sSup (Set.range a))).subset hsub

/-- `IsLacunarySetWith` is monotone in the order parameter `n` for `0 < lam < 1`. -/
lemma IsLacunarySetWith.mono_order {n m : ℕ} {lam : ℝ} {U : Set ℝ} (hnm : n ≤ m)
    (h0 : 0 < lam) (h1 : lam < 1) (hU : IsLacunarySetWith n lam U) :
    IsLacunarySetWith m lam U := by
  induction hnm with
  | refl => exact hU
  | @step m _ ih =>
    obtain ⟨R, hR⟩ := ih.isBounded.subset_closedBall (0 : ℝ)
    let M : ℝ := max R 1
    have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right R 1)
    let a : ℕ → ℝ := fun j ↦ (2 * M / lam) * lam ^ (j + 1) + (-M)
    have ha : IsMonotoneLacunary lam a (-M) := by
      simpa [a] using (isMonotoneLacunary_geom_pow h0 h1).affine_map (c₁ := 2 * M / lam)
        (c₂ := -M) (by positivity)
    have hAnti : StrictAnti a := ha.2.2.1.resolve_left fun hs ↦ by
      have hlt := hs Nat.zero_lt_one
      dsimp only [a] at hlt
      have hlam : lam ^ 2 < lam := by rw [sq]; exact mul_lt_of_lt_one_right h0 h1
      have hpos : 0 < 2 * M / lam := by positivity
      linarith [mul_lt_mul_of_pos_left hlam hpos]
    have ha0 : a 0 = M := by dsimp only [a]; rw [pow_one]; field_simp [h0.ne']; ring
    refine ⟨a, -M, ha, ?_, fun _ _ _ ↦ ih.subset Set.inter_subset_left⟩
    rw [sInf_range_eq_of_strictAnti ha hAnti, sSup_range_eq_of_strictAnti ha hAnti, ha0]
    intro x hx
    exact abs_le.mp ((by simpa [Real.dist_eq] using hR hx : |x| ≤ R).trans (le_max_left R 1))

/-- `IsLacunarySetWith` is monotone in the contraction parameter `lam`. -/
lemma IsLacunarySetWith.mono_const {n : ℕ} {lam₁ lam₂ : ℝ} {U : Set ℝ} (h12 : lam₁ ≤ lam₂)
    (h2 : lam₂ < 1) (hU : IsLacunarySetWith n lam₁ U) : IsLacunarySetWith n lam₂ U := by
  induction n generalizing U with
  | zero => exact hU
  | succ n ih =>
    rcases hU with ⟨a, α, ha, hsub, hgap⟩
    have ha' : IsMonotoneLacunary lam₂ a α := ⟨lt_of_lt_of_le ha.1 h12, h2, ha.2.2.1, fun j ↦
      (ha.2.2.2 j).trans (mul_le_mul_of_nonneg_right h12 (abs_nonneg _))⟩
    exact ⟨a, α, ha', hsub, fun x y hxy ↦ ih (hgap x y hxy)⟩

/-- The empty set belongs to `Λ(n, lam)` for every `n` and `0 < lam < 1`. -/
lemma isLacunarySetWith_empty (n : ℕ) {lam : ℝ} (h0 : 0 < lam) (h1 : lam < 1) :
    IsLacunarySetWith n lam ∅ :=
  IsLacunarySetWith.mono_order (Nat.zero_le n) h0 h1 subsingleton_empty

/-- Every singleton belongs to `Λ(n, lam)` for every `n` and `0 < lam < 1`. -/
lemma isLacunarySetWith_singleton (n : ℕ) {lam : ℝ} (h0 : 0 < lam) (h1 : lam < 1) (x : ℝ) :
    IsLacunarySetWith n lam {x} :=
  IsLacunarySetWith.mono_order (Nat.zero_le n) h0 h1 subsingleton_singleton

/-- For any monotone `lam`-lacunary sequence `(a, α)`, `{α} ∪ range a` belongs to `Λ(1, lam)`. -/
lemma IsMonotoneLacunary.isLacunarySetWith_insert_range {lam : ℝ} {a : ℕ → ℝ} {α : ℝ}
    (h : IsMonotoneLacunary lam a α) : IsLacunarySetWith 1 lam (insert α (Set.range a)) := by
  refine ⟨a, α, h, ?_, ?_⟩
  · rintro z (rfl | ⟨j, rfl⟩)
    · rcases h.2.2.1 with hs | hs
      · rw [sInf_range_eq_of_strictMono h hs, sSup_range_eq_of_strictMono h hs]
        exact ⟨(h.lt_limit_of_strictMono hs 0).le, le_rfl⟩
      · rw [sInf_range_eq_of_strictAnti h hs, sSup_range_eq_of_strictAnti h hs]
        exact ⟨le_rfl, (h.limit_lt_of_strictAnti hs 0).le⟩
    · exact ⟨csInf_le h.bddBelow ⟨j, rfl⟩, le_csSup h.bddAbove ⟨j, rfl⟩⟩
  · intro x y hxy
    have heq : ∀ z ∈ insert α (Set.range a) ∩ Set.Ico x y, z = x := by
      rintro z ⟨hz_mem, hzx, hzy⟩
      rcases hz_mem with rfl | ⟨j, rfl⟩
      · exfalso
        rcases h.2.2.1 with hs | hs
        · rcases (h.gap_iff_consecutive hxy.1 hxy.2.1 hxy.2.2.1).mp hxy.2.2.2 with
            ⟨k, ⟨_, rfl⟩ | ⟨rfl, _⟩⟩
          · exact (h.lt_limit_of_strictMono hs (k + 1)).not_ge hzy.le
          · linarith [hs (Nat.lt_succ_self k), hxy.2.2.1]
        · rcases (h.gap_iff_consecutive hxy.1 hxy.2.1 hxy.2.2.1).mp hxy.2.2.2 with
            ⟨k, ⟨rfl, _⟩ | ⟨_, rfl⟩⟩
          · linarith [hs (Nat.lt_succ_self k), hxy.2.2.1]
          · exact (h.limit_lt_of_strictAnti hs (k + 1)).not_ge hzx
      · rcases eq_or_lt_of_le hzx with heq | hlt
        · exact heq.symm
        · exact False.elim (Set.disjoint_left.mp hxy.2.2.2 ⟨hlt, hzy⟩ ⟨j, rfl⟩)
    intro z hz w hw
    exact (heq z hz).trans (heq w hw).symm

/-- For any monotone `lam`-lacunary sequence `(a, α)`, `range a` belongs to `Λ(1, lam)`. -/
lemma IsMonotoneLacunary.isLacunarySetWith_range {lam : ℝ} {a : ℕ → ℝ} {α : ℝ}
    (h : IsMonotoneLacunary lam a α) : IsLacunarySetWith 1 lam (Set.range a) :=
  h.isLacunarySetWith_insert_range.subset (Set.subset_insert α _)

private lemma sInf_range_affine_pos {lam : ℝ} {a : ℕ → ℝ} {α c₁ c₂ : ℝ}
    (h : IsMonotoneLacunary lam a α) (hc₁ : 0 < c₁) :
    sInf (Set.range (fun j ↦ c₁ * a j + c₂)) = c₁ * sInf (Set.range a) + c₂ := by
  have hb := h.affine_map (c₂ := c₂) hc₁.ne'
  rcases h.2.2.1 with hs | hs
  · rw [sInf_range_eq_of_strictMono hb fun _ _ hlt ↦ by nlinarith [hs hlt],
      sInf_range_eq_of_strictMono h hs]
  · rw [sInf_range_eq_of_strictAnti hb fun _ _ hlt ↦ by nlinarith [hs hlt],
      sInf_range_eq_of_strictAnti h hs]

private lemma sSup_range_affine_pos {lam : ℝ} {a : ℕ → ℝ} {α c₁ c₂ : ℝ}
    (h : IsMonotoneLacunary lam a α) (hc₁ : 0 < c₁) :
    sSup (Set.range (fun j ↦ c₁ * a j + c₂)) = c₁ * sSup (Set.range a) + c₂ := by
  have hb := h.affine_map (c₂ := c₂) hc₁.ne'
  rcases h.2.2.1 with hs | hs
  · rw [sSup_range_eq_of_strictMono hb fun _ _ hlt ↦ by nlinarith [hs hlt],
      sSup_range_eq_of_strictMono h hs]
  · rw [sSup_range_eq_of_strictAnti hb fun _ _ hlt ↦ by nlinarith [hs hlt],
      sSup_range_eq_of_strictAnti h hs]

private lemma sInf_range_affine_neg {lam : ℝ} {a : ℕ → ℝ} {α c₁ c₂ : ℝ}
    (h : IsMonotoneLacunary lam a α) (hc₁ : c₁ < 0) :
    sInf (Set.range (fun j ↦ c₁ * a j + c₂)) = c₁ * sSup (Set.range a) + c₂ := by
  have hb := h.affine_map (c₂ := c₂) hc₁.ne
  rcases h.2.2.1 with hs | hs
  · rw [sInf_range_eq_of_strictAnti hb fun _ _ hlt ↦ by nlinarith [hs hlt],
      sSup_range_eq_of_strictMono h hs]
  · rw [sInf_range_eq_of_strictMono hb fun _ _ hlt ↦ by nlinarith [hs hlt],
      sSup_range_eq_of_strictAnti h hs]

private lemma sSup_range_affine_neg {lam : ℝ} {a : ℕ → ℝ} {α c₁ c₂ : ℝ}
    (h : IsMonotoneLacunary lam a α) (hc₁ : c₁ < 0) :
    sSup (Set.range (fun j ↦ c₁ * a j + c₂)) = c₁ * sInf (Set.range a) + c₂ := by
  have hb := h.affine_map (c₂ := c₂) hc₁.ne
  rcases h.2.2.1 with hs | hs
  · rw [sSup_range_eq_of_strictAnti hb fun _ _ hlt ↦ by nlinarith [hs hlt],
      sInf_range_eq_of_strictMono h hs]
  · rw [sSup_range_eq_of_strictMono hb fun _ _ hlt ↦ by nlinarith [hs hlt],
      sInf_range_eq_of_strictAnti h hs]

/-- `Λ(n, lam)` is preserved under orientation-preserving affine maps `x ↦ c₁ * x + c₂`
(`0 < c₁`). -/
lemma IsLacunarySetWith.image_affine_pos {n : ℕ} {lam : ℝ} {U : Set ℝ}
    (hU : IsLacunarySetWith n lam U) {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) :
    IsLacunarySetWith n lam ((fun x ↦ c₁ * x + c₂) '' U) := by
  induction n generalizing U with
  | zero => exact hU.image _
  | succ n ih =>
    rcases hU with ⟨a, α, ha, hsub, hgap⟩
    let f : ℝ → ℝ := fun x ↦ c₁ * x + c₂
    refine ⟨f ∘ a, f α, ha.affine_map hc₁.ne', ?_, ?_⟩
    · dsimp only [f, Function.comp_def]
      rw [sInf_range_affine_pos ha hc₁, sSup_range_affine_pos ha hc₁]
      rintro _ ⟨u, hu, rfl⟩
      have hlu := hsub hu
      exact ⟨by nlinarith [hlu.1], by nlinarith [hlu.2]⟩
    · intro x' y' hx'y'
      rcases hx'y'.1 with ⟨i, rfl⟩; rcases hx'y'.2.1 with ⟨k, rfl⟩
      dsimp only [f, Function.comp_apply] at hx'y' ⊢
      have hxy_lt : a i < a k := by nlinarith [hx'y'.2.2.1]
      have hdisj : Disjoint (Set.Ioo (a i) (a k)) (Set.range a) := by
        rw [Set.disjoint_left]
        rintro t ⟨h1, h2⟩ ⟨m, rfl⟩
        exact Set.disjoint_left.mp hx'y'.2.2.2
          ⟨by dsimp; nlinarith, by dsimp; nlinarith⟩ ⟨m, rfl⟩
      have himg : ((fun x ↦ c₁ * x + c₂) '' U) ∩
          Set.Ico (c₁ * a i + c₂) (c₁ * a k + c₂) =
          (fun x ↦ c₁ * x + c₂) '' (U ∩ Set.Ico (a i) (a k)) := by
        ext z
        constructor
        · rintro ⟨⟨u, hu, rfl⟩, h1, h2⟩
          exact ⟨u, ⟨hu, by nlinarith, by nlinarith⟩, rfl⟩
        · rintro ⟨u, ⟨hu, h1, h2⟩, rfl⟩
          exact ⟨⟨u, hu, rfl⟩, by nlinarith, by nlinarith⟩
      rw [himg]
      exact ih (hgap (a i) (a k) ⟨⟨i, rfl⟩, ⟨k, rfl⟩, hxy_lt, hdisj⟩)

/-- Every set in `Λ(n, lam)` is countable. -/
theorem IsLacunarySetWith.countable {n : ℕ} {lam : ℝ} {U : Set ℝ}
    (hU : IsLacunarySetWith n lam U) : U.Countable := by
  induction n generalizing U with
  | zero => exact Set.Subsingleton.countable hU
  | succ n ih =>
    rcases hU with ⟨a, α, ha, hsub, hgap⟩
    let gapL : ℕ → ℝ := fun j ↦ min (a j) (a (j + 1))
    let gapR : ℕ → ℝ := fun j ↦ max (a j) (a (j + 1))
    have hgap_pair : ∀ j : ℕ, IsGapEndpointPair (Set.range a) (gapL j) (gapR j) := by
      intro j
      rcases ha.2.2.1 with hs | hs
      · have hlt := hs (Nat.lt_succ_self j)
        simp only [gapL, gapR, min_eq_left hlt.le, max_eq_right hlt.le]
        exact ⟨⟨j, rfl⟩, ⟨j + 1, rfl⟩, hlt,
          (ha.gap_iff_consecutive ⟨j, rfl⟩ ⟨j + 1, rfl⟩ hlt).mpr ⟨j, Or.inl ⟨rfl, rfl⟩⟩⟩
      · have hlt := hs (Nat.lt_succ_self j)
        simp only [gapL, gapR, min_eq_right hlt.le, max_eq_left hlt.le]
        exact ⟨⟨j + 1, rfl⟩, ⟨j, rfl⟩, hlt,
          (ha.gap_iff_consecutive ⟨j + 1, rfl⟩ ⟨j, rfl⟩ hlt).mpr ⟨j, Or.inr ⟨rfl, rfl⟩⟩⟩
    have hcov : U ⊆ insert α (insert (a 0) (⋃ j : ℕ, U ∩ Set.Ico (gapL j) (gapR j))) := by
      intro z hz
      rcases mem_Icc_sInf_sSup_decomp ha (hsub hz) with rfl | rfl | ⟨x, y, hxy, hzx⟩
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · rcases (ha.gap_iff_consecutive hxy.1 hxy.2.1 hxy.2.2.1).mp hxy.2.2.2 with
          ⟨j, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
        · exact Or.inr (Or.inr (Set.mem_iUnion.mpr ⟨j, hz, by
            simpa [gapL, gapR, min_eq_left hxy.2.2.1.le,
              max_eq_right hxy.2.2.1.le] using hzx⟩))
        · exact Or.inr (Or.inr (Set.mem_iUnion.mpr ⟨j, hz, by
            simpa [gapL, gapR, min_eq_right hxy.2.2.1.le,
              max_eq_left hxy.2.2.1.le] using hzx⟩))
    exact (Set.Countable.insert α (Set.Countable.insert (a 0)
      (Set.countable_iUnion fun j ↦ ih (hgap _ _ (hgap_pair j))))).mono hcov

private lemma isLacunarySetWith_image_affine_cover {n : ℕ} {lam : ℝ} {U : Set ℝ}
    (h0 : 0 < lam) (h1 : lam < 1) (hU : IsLacunarySetWith n lam U)
    {c₁ c₂ : ℝ} (hc₁ : c₁ ≠ 0) :
    ∃ S : Fin (n + 1) → Set ℝ, (∀ i, IsLacunarySetWith n lam (S i)) ∧
      (fun x ↦ c₁ * x + c₂) '' U ⊆ ⋃ i, S i := by
  classical
  rcases hc₁.lt_or_gt with hc_neg | hc_pos
  · induction n generalizing U with
    | zero =>
      exact ⟨fun _ ↦ (fun x ↦ c₁ * x + c₂) '' U, fun _ ↦ hU.image _,
        fun _ hx ↦ Set.mem_iUnion.mpr ⟨0, hx⟩⟩
    | succ n ih =>
      rcases hU with ⟨a, α, ha, hsub, hgap⟩
      let f : ℝ → ℝ := fun x ↦ c₁ * x + c₂
      have hb : IsMonotoneLacunary lam (f ∘ a) (f α) := ha.affine_map hc₁
      let U₁ : Set ℝ := U ∩ insert α (Set.range a)
      let U₂ : Set ℝ := U \ insert α (Set.range a)
      have hU₁ : IsLacunarySetWith (n + 1) lam (f '' U₁) := by
        refine (hb.isLacunarySetWith_insert_range.mono_order (by omega) h0 h1).subset ?_
        rintro _ ⟨u, ⟨_, hu | ⟨j, rfl⟩⟩, rfl⟩
        · exact Or.inl (by rw [hu])
        · exact Or.inr ⟨j, rfl⟩
      have hgap_pieces : ∀ x y : ℝ, IsGapEndpointPair (Set.range a) x y →
          ∃ G : Fin (n + 1) → Set ℝ,
            (∀ i, IsLacunarySetWith n lam (G i) ∧ G i ⊆ Set.Ico (f y) (f x)) ∧
            f '' (U₂ ∩ Set.Ioo x y) ⊆ ⋃ i, G i := by
        intro x y hxy
        have hsub_gap : U₂ ∩ Set.Ioo x y ⊆ U ∩ Set.Ico x y :=
          fun u ⟨⟨huU, _⟩, hux, huy⟩ ↦ ⟨huU, hux.le, huy⟩
        obtain ⟨G₀, hG₀, hcov₀⟩ := ih ((hgap x y hxy).subset hsub_gap)
        refine ⟨fun i ↦ G₀ i ∩ Set.Ico (f y) (f x), fun i ↦
          ⟨(hG₀ i).subset Set.inter_subset_left, Set.inter_subset_right⟩, ?_⟩
        rintro _ ⟨u, ⟨huU₂, hux, huy⟩, rfl⟩
        rcases Set.mem_iUnion.mp (hcov₀ ⟨u, ⟨huU₂, hux, huy⟩, rfl⟩) with ⟨i, hi⟩
        exact Set.mem_iUnion.mpr
          ⟨i, hi, by dsimp only [f]; nlinarith, by dsimp only [f]; nlinarith⟩
      choose G hG hGcov using hgap_pieces
      let T : Fin (n + 1) → Set ℝ :=
        fun i ↦ ⋃ (x : ℝ) (y : ℝ) (h : IsGapEndpointPair (Set.range a) x y), G x y h i
      have hT : ∀ i, IsLacunarySetWith (n + 1) lam (T i) := by
        intro i
        refine ⟨f ∘ a, f α, hb, ?_, ?_⟩
        · dsimp only [f, Function.comp_def]
          rw [sInf_range_affine_neg ha hc_neg, sSup_range_affine_neg ha hc_neg]
          intro z hz
          simp only [T, Set.mem_iUnion] at hz
          rcases hz with ⟨x, y, hxy, hzi⟩
          have hzIco := (hG x y hxy i).2 hzi
          have hx_ge := csInf_le ha.bddBelow hxy.1
          have hy_le := le_csSup ha.bddAbove hxy.2.1
          exact ⟨by dsimp only [f] at hzIco; nlinarith [hzIco.1],
            by dsimp only [f] at hzIco; nlinarith [hzIco.2]⟩
        · intro x' y' hx'y'
          rcases hx'y'.1 with ⟨j, hj⟩; rcases hx'y'.2.1 with ⟨k, hk⟩
          dsimp only [f, Function.comp_apply] at hj hk
          have hj_lt : a k < a j := by nlinarith [hx'y'.2.2.1]
          have hdisj_akj : Disjoint (Set.Ioo (a k) (a j)) (Set.range a) := by
            rw [Set.disjoint_left]
            rintro t ⟨ht1, ht2⟩ ⟨m, rfl⟩
            exact Set.disjoint_left.mp hx'y'.2.2.2
              ⟨by dsimp only [f, Function.comp_apply]; nlinarith,
                by dsimp only [f, Function.comp_apply]; nlinarith⟩ ⟨m, rfl⟩
          have hgap_kj : IsGapEndpointPair (Set.range a) (a k) (a j) :=
            ⟨⟨k, rfl⟩, ⟨j, rfl⟩, hj_lt, hdisj_akj⟩
          refine (hG (a k) (a j) hgap_kj i).1.subset fun z ⟨hzT, hzIco⟩ ↦ ?_
          simp only [T, Set.mem_iUnion] at hzT
          rcases hzT with ⟨x₀, y₀, hxy₀, hzi⟩
          have hgap_b₀ : IsGapEndpointPair (Set.range (f ∘ a)) (f y₀) (f x₀) := by
            rcases hxy₀.1 with ⟨m₁, hm₁⟩; rcases hxy₀.2.1 with ⟨m₂, hm₂⟩
            refine ⟨⟨m₂, by simp [f, hm₂]⟩, ⟨m₁, by simp [f, hm₁]⟩,
              by dsimp only [f]; nlinarith [hxy₀.2.2.1], ?_⟩
            rw [Set.disjoint_left]
            rintro _ ⟨hz1, hz2⟩ ⟨m, rfl⟩
            dsimp only [f, Function.comp_apply] at hz1 hz2
            exact Set.disjoint_left.mp hxy₀.2.2.2 ⟨by nlinarith, by nlinarith⟩ ⟨m, rfl⟩
          have heq := isGapEndpointPair_eq_of_nonempty_inter_Ico
            hgap_b₀ hx'y' ⟨z, (hG x₀ y₀ hxy₀ i).2 hzi, hzIco⟩
          have hy_eq : y₀ = a j := by
            have h1 : f y₀ = f (a j) := heq.1.trans hj.symm
            dsimp only [f] at h1; nlinarith
          have hx_eq : x₀ = a k := by
            have h2 : f x₀ = f (a k) := heq.2.trans hk.symm
            dsimp only [f] at h2; nlinarith
          subst hx_eq hy_eq; exact hzi
      refine ⟨Fin.cons (f '' U₁) T, Fin.cases hU₁ hT, ?_⟩
      rintro _ ⟨u, huU, rfl⟩
      by_cases hu_mem : u ∈ insert α (Set.range a)
      · exact Set.mem_iUnion.mpr ⟨0, by simpa using ⟨u, ⟨huU, hu_mem⟩, rfl⟩⟩
      · rcases mem_Icc_sInf_sSup_decomp ha (hsub huU) with rfl | rfl | ⟨x, y, hxy, hux, huy⟩
        · exact False.elim (hu_mem (Or.inl rfl))
        · exact False.elim (hu_mem (Or.inr ⟨0, rfl⟩))
        · have hux_lt : x < u := lt_of_le_of_ne hux (fun heq ↦ hu_mem (Or.inr (heq ▸ hxy.1)))
          rcases Set.mem_iUnion.mp (hGcov x y hxy ⟨u, ⟨⟨huU, hu_mem⟩, hux_lt, huy⟩, rfl⟩) with
            ⟨i, hi⟩
          refine Set.mem_iUnion.mpr ⟨i.succ, ?_⟩
          simp only [Fin.cons_succ, T, Set.mem_iUnion]
          exact ⟨x, y, hxy, hi⟩
  · exact ⟨fun _ ↦ (fun x ↦ c₁ * x + c₂) '' U, fun _ ↦ hU.image_affine_pos hc_pos,
      fun _ hx ↦ Set.mem_iUnion.mpr ⟨0, hx⟩⟩

private noncomputable def negCounterA (j : ℕ) : ℝ := (1 / 2 : ℝ) ^ j

private noncomputable def negCounterZ (k : ℕ) : ℝ :=
  (1 - (1 / 4 : ℝ) ^ (k + 1)) * (1 / 2 : ℝ) ^ (2 * k)

private noncomputable def negCounterU : Set ℝ :=
  Set.range (fun k : ℕ ↦ negCounterA (2 * k)) ∪ Set.range negCounterZ

private lemma negCounterA_strictAnti : StrictAnti negCounterA := fun _ _ hij ↦
  pow_lt_pow_right_of_lt_one₀ (by norm_num) (by norm_num) hij

private lemma negCounter_between (k : ℕ) :
    negCounterA (2 * k + 1) < negCounterZ k ∧ negCounterZ k < negCounterA (2 * k) := by
  have h4 : (1 / 4 : ℝ) ^ (k + 1) ≤ 1 / 4 :=
    pow_le_of_le_one (by norm_num) (by norm_num) (Nat.succ_ne_zero k)
  have h4p : (0 : ℝ) < (1 / 4 : ℝ) ^ (k + 1) := by positivity
  have h2p : (0 : ℝ) < (1 / 2 : ℝ) ^ (2 * k) := by positivity
  refine ⟨?_, ?_⟩
  · dsimp only [negCounterA, negCounterZ]; rw [pow_succ']; nlinarith
  · dsimp only [negCounterA, negCounterZ]; nlinarith

private lemma negCounter_mem : IsLacunarySetWith 1 (1 / 2) negCounterU := by
  have ha : IsMonotoneLacunary (1 / 2) negCounterA 0 := by
    refine ⟨by norm_num, by norm_num, Or.inr negCounterA_strictAnti, fun j ↦ ?_⟩
    simp only [negCounterA, sub_zero, abs_of_pos (pow_pos (by norm_num : (0 : ℝ) < 1 / 2) _)]
    rw [pow_succ']
  refine ⟨negCounterA, 0, ha, ?_, ?_⟩
  · rw [sInf_range_eq_of_strictAnti ha negCounterA_strictAnti,
      sSup_range_eq_of_strictAnti ha negCounterA_strictAnti]
    simp only [negCounterA, pow_zero]
    rintro _ (⟨k, rfl⟩ | ⟨k, rfl⟩)
    · exact ⟨by dsimp only [negCounterA]; positivity, pow_le_one₀ (by norm_num) (by norm_num)⟩
    · exact ⟨le_trans (by dsimp only [negCounterA]; positivity) (negCounter_between k).1.le,
        (negCounter_between k).2.le.trans (pow_le_one₀ (by norm_num) (by norm_num))⟩
  · intro x y hxy
    rcases (ha.gap_iff_consecutive hxy.1 hxy.2.1 hxy.2.2.1).mp hxy.2.2.2 with
      ⟨j, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exfalso; linarith [negCounterA_strictAnti (Nat.lt_succ_self j), hxy.2.2.1]
    · rcases Nat.even_or_odd j with ⟨m, rfl⟩ | ⟨m, rfl⟩
      · have heq : ∀ w ∈ negCounterU, negCounterA (m + m + 1) ≤ w →
            w < negCounterA (m + m) → w = negCounterZ m := by
          rintro w (⟨k, rfl⟩ | ⟨k, rfl⟩) hw1 hw2
          · exfalso
            have := negCounterA_strictAnti.lt_iff_gt.mp hw2
            have := negCounterA_strictAnti.le_iff_ge.mp hw1
            omega
          · have hk1 := negCounterA_strictAnti.lt_iff_gt.mp ((negCounter_between k).1.trans hw2)
            have hk2 :=
              negCounterA_strictAnti.lt_iff_gt.mp (hw1.trans_lt (negCounter_between k).2)
            rw [show k = m by omega]
        exact fun u ⟨hu, h1, h2⟩ v ⟨hv, hv1, hv2⟩ ↦ (heq u hu h1 h2).trans (heq v hv hv1 hv2).symm
      · have heq : ∀ w ∈ negCounterU, negCounterA (2 * m + 1 + 1) ≤ w →
            w < negCounterA (2 * m + 1) → w = negCounterA (2 * m + 1 + 1) := by
          rintro w (⟨k, rfl⟩ | ⟨k, rfl⟩) hw1 hw2
          · have hk1 := negCounterA_strictAnti.lt_iff_gt.mp hw2
            have hk2 := negCounterA_strictAnti.le_iff_ge.mp hw1
            dsimp only; rw [show 2 * k = 2 * m + 1 + 1 by omega]
          · exfalso
            have hk1 := negCounterA_strictAnti.lt_iff_gt.mp ((negCounter_between k).1.trans hw2)
            have hk2 :=
              negCounterA_strictAnti.lt_iff_gt.mp (hw1.trans_lt (negCounter_between k).2)
            omega
        exact fun u ⟨hu, h1, h2⟩ v ⟨hv, hv1, hv2⟩ ↦ (heq u hu h1 h2).trans (heq v hv hv1 hv2).symm

/-- Sharpness counterexample showing that single-component `Λ(1, 1 / 2)` is not closed under
negation `x ↦ -x` when gap intervals are half-open `[x, y)`. -/
theorem not_isLacunarySetWith_image_neg :
    ∃ U : Set ℝ, IsLacunarySetWith 1 (1 / 2) U ∧
      ¬ IsLacunarySetWith 1 (1 / 2) ((fun x ↦ -x) '' U) := by
  classical
  refine ⟨negCounterU, negCounter_mem, ?_⟩
  rintro ⟨b, β, hb, hb_sub, hb_gap⟩
  have hmemA : ∀ k : ℕ, -negCounterA (2 * k) ∈ (fun x ↦ -x) '' negCounterU := fun k ↦
    ⟨negCounterA (2 * k), Or.inl ⟨k, rfl⟩, rfl⟩
  have hmemZ : ∀ k : ℕ, -negCounterZ k ∈ (fun x ↦ -x) '' negCounterU := fun k ↦
    ⟨negCounterZ k, Or.inr ⟨k, rfl⟩, rfl⟩
  have ht_pow : Filter.Tendsto (fun k : ℕ ↦ negCounterA (2 * k)) Filter.atTop (nhds 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
      (Filter.tendsto_atTop_atTop.mpr fun n ↦ ⟨n, fun k hk ↦ by omega⟩)
  have hβ_zero : β = 0 := by
    by_contra hβ
    let ε : ℝ := min (1 / 2) (|β| / 2)
    have hε : 0 < ε := lt_min (by norm_num) (by positivity)
    obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp hb.tendsto_limit ε hε
    let F : Finset ℝ := ((Finset.range K).image b).filter (fun y ↦ y < 0)
    let δ : ℝ := if hF : F.Nonempty then min ε (-(F.max' hF)) else ε
    have hδ_pos : 0 < δ := by
      dsimp only [δ]; split_ifs with hF
      · exact lt_min hε (by linarith [(Finset.mem_filter.mp (Finset.max'_mem F hF)).2])
      · exact hε
    have hδ_le_ε : δ ≤ ε := by dsimp only [δ]; split_ifs <;> simp
    have hdisj_b : Disjoint (Set.Ioo (-δ) 0) (Set.range b) := by
      rw [Set.disjoint_left]
      rintro y ⟨hy1, hy2⟩ ⟨j, rfl⟩
      by_cases hj : j < K
      · have hjF : b j ∈ F := Finset.mem_filter.mpr
          ⟨Finset.mem_image_of_mem b (Finset.mem_range.mpr hj), hy2⟩
        have hFne : F.Nonempty := ⟨b j, hjF⟩
        have hδ_le : δ ≤ -(F.max' hFne) := by
          dsimp only [δ]; simp only [hFne, ↓reduceDIte, min_le_right]
        linarith [Finset.le_max' F (b j) hjF]
      · have hjK := hK j (not_lt.mp hj)
        rw [Real.dist_eq, abs_sub_lt_iff] at hjK
        have hε_le : ε ≤ |β| / 2 := min_le_right _ _
        rcases lt_or_gt_of_ne hβ with hβ_neg | hβ_pos
        · rw [abs_of_neg hβ_neg] at hε_le; linarith [hjK.1]
        · rw [abs_of_pos hβ_pos] at hε_le; linarith [hjK.2]
    have hm_Icc : -δ / 2 ∈ Set.Icc (sInf (Set.range b)) (sSup (Set.range b)) := by
      have hsInf : sInf (Set.range b) ≤ -1 := by simpa [negCounterA] using (hb_sub (hmemA 0)).1
      have hsSup : 0 ≤ sSup (Set.range b) :=
        le_of_tendsto (by simpa using ht_pow.neg)
          (Filter.Eventually.of_forall fun k ↦ (hb_sub (hmemA k)).2)
      have hδε : δ ≤ 1 / 2 := hδ_le_ε.trans (min_le_left _ _)
      exact ⟨by linarith, by linarith⟩
    rcases mem_Icc_sInf_sSup_decomp hb hm_Icc with hmβ | hm0 | ⟨x, y, hxy, hxm, hmy⟩
    · have h1 : |-δ / 2| < |β| := by
        rw [abs_of_neg (by linarith)]
        have hε_le : ε ≤ |β| / 2 := min_le_right _ _
        linarith [abs_pos.mpr hβ]
      exact h1.ne (congrArg abs hmβ)
    · exact Set.disjoint_left.mp hdisj_b ⟨by linarith, by linarith⟩ ⟨0, hm0.symm⟩
    · have hx_le : x ≤ -δ := by
        by_contra hgt
        exact Set.disjoint_left.mp hdisj_b ⟨not_le.mp hgt, by linarith⟩ hxy.1
      have hy_ge : 0 ≤ y := by
        by_contra hlt
        exact Set.disjoint_left.mp hdisj_b ⟨by linarith, not_le.mp hlt⟩ hxy.2.1
      obtain ⟨k, hk⟩ := ((tendsto_order.mp ht_pow).2 δ hδ_pos).exists
      have h1 : -negCounterA (2 * k) ∈ ((fun x ↦ -x) '' negCounterU) ∩ Set.Ico x y :=
        ⟨hmemA k, by linarith,
          by have : (0 : ℝ) < negCounterA (2 * k) := by dsimp [negCounterA]; positivity
             linarith⟩
      have h2 : -negCounterA (2 * (k + 1)) ∈ ((fun x ↦ -x) '' negCounterU) ∩ Set.Ico x y :=
        ⟨hmemA (k + 1), by linarith [negCounterA_strictAnti (by omega : 2 * k < 2 * (k + 1))],
          by have : (0 : ℝ) < negCounterA (2 * (k + 1)) := by dsimp [negCounterA]; positivity
             linarith⟩
      linarith [hb_gap x y hxy h1 h2, negCounterA_strictAnti (by omega : 2 * k < 2 * (k + 1))]
  subst hβ_zero
  have hsMono : StrictMono b := hb.2.2.1.resolve_right fun hs ↦ by
    have h1 := (hb_sub (hmemA 0)).1
    rw [sInf_range_eq_of_strictAnti hb hs] at h1
    dsimp only [negCounterA] at h1; norm_num at h1
  have hb_neg : ∀ r : ℕ, b r < 0 := fun r ↦ hb.lt_limit_of_strictMono hsMono r
  have hb0_le : b 0 ≤ -1 := by
    have h := (hb_sub (hmemA 0)).1
    rw [sInf_range_eq_of_strictMono hb hsMono] at h
    simpa [negCounterA] using h
  let p : ℕ → ℝ := fun m ↦ if m % 2 = 0 then -negCounterA m else -negCounterZ (m / 2)
  have hp_mem : ∀ m : ℕ, p m ∈ (fun x ↦ -x) '' negCounterU := fun m ↦ by
    dsimp only [p]; split_ifs with hm
    · obtain ⟨k, hk⟩ := Nat.dvd_of_mod_eq_zero hm; simpa [hk] using hmemA k
    · exact hmemZ (m / 2)
  have hp_mono : StrictMono p := strictMono_nat_of_lt_succ fun m ↦ by
    dsimp only [p]; split_ifs with hm0 hm1
    · omega
    · rcases Nat.even_or_odd m with ⟨k, hk⟩ | ⟨k, hk⟩
      · rw [show (m + 1) / 2 = k by omega, show m = 2 * k by omega]
        linarith [(negCounter_between k).2]
      · omega
    · rcases Nat.even_or_odd m with ⟨k, hk⟩ | ⟨k, hk⟩
      · omega
      · rw [show m / 2 = k by omega, show m + 1 = 2 * k + 2 by omega]
        linarith [(negCounter_between k).1,
          negCounterA_strictAnti (by omega : 2 * k + 1 < 2 * k + 2)]
    · omega
  have hp0 : p 0 = -1 := by simp [p, negCounterA]
  have hp_ge : ∀ m : ℕ, b 0 ≤ p m ∧ p m < 0 := fun m ↦ by
    refine ⟨hb0_le.trans (hp0 ▸ hp_mono.monotone (Nat.zero_le m)), ?_⟩
    dsimp only [p]; split_ifs
    · exact neg_lt_zero.mpr (by dsimp only [negCounterA]; positivity)
    · have h4 : (1 / 4 : ℝ) ^ (m / 2 + 1) ≤ 1 / 4 :=
        pow_le_of_le_one (by norm_num) (by norm_num) (Nat.succ_ne_zero _)
      have hpos : (0 : ℝ) < (1 - (1 / 4 : ℝ) ^ (m / 2 + 1)) * (1 / 2 : ℝ) ^ (2 * (m / 2)) :=
        mul_pos (by linarith) (by positivity)
      dsimp only [negCounterZ]; linarith
  have hex_idx : ∀ m : ℕ, ∃ r : ℕ, b r ≤ p m ∧ p m < b (r + 1) := fun m ↦ by
    have hex : ∃ s : ℕ, p m < b s :=
      ((tendsto_order.mp hb.tendsto_limit).1 (p m) (hp_ge m).2).exists
    let s : ℕ := Nat.find hex
    have hs0 : s ≠ 0 := fun h0 ↦ by
      have h1 : p m < b 0 := by simpa [s, h0] using Nat.find_spec hex
      linarith [(hp_ge m).1]
    obtain ⟨r, hr⟩ := Nat.exists_eq_succ_of_ne_zero hs0
    exact ⟨r, not_lt.mp (Nat.find_min hex (by omega : r < s)),
      by simpa [s, hr] using Nat.find_spec hex⟩
  choose idx hidx_lo hidx_hi using hex_idx
  have hidx_mono : StrictMono idx := strictMono_nat_of_lt_succ fun m ↦ by
    by_contra hge
    rcases eq_or_lt_of_le (not_lt.mp hge) with heq | hlt
    · have hgap_r : IsGapEndpointPair (Set.range b) (b (idx m)) (b (idx m + 1)) :=
        ⟨⟨idx m, rfl⟩, ⟨idx m + 1, rfl⟩, hsMono (Nat.lt_succ_self _),
          (hb.gap_iff_consecutive ⟨idx m, rfl⟩ ⟨idx m + 1, rfl⟩ (hsMono (Nat.lt_succ_self _))).mpr
            ⟨idx m, Or.inl ⟨rfl, rfl⟩⟩⟩
      exact (hp_mono (Nat.lt_succ_self m)).ne (hb_gap _ _ hgap_r
        ⟨hp_mem m, hidx_lo m, hidx_hi m⟩
        ⟨hp_mem (m + 1), by rw [← heq]; exact hidx_lo (m + 1),
          by rw [← heq]; exact hidx_hi (m + 1)⟩)
    · linarith [hp_mono (Nat.lt_succ_self m), hidx_hi (m + 1),
        hsMono.monotone (by omega : idx (m + 1) + 1 ≤ idx m), hidx_lo m]
  have hε_pos : 0 < 1 + b (idx 0 + 1) := by linarith [hidx_hi 0, hp0]
  have hcontra : ∀ k : ℕ, 1 + b (idx 0 + 1) ≤ (1 / 4 : ℝ) ^ (k + 1) := fun k ↦ by
    have hidx_ge : idx 0 + 1 + 2 * k ≤ idx (2 * k + 1) := by
      have hstep : ∀ m : ℕ, idx 0 + m ≤ idx m := fun m ↦ by
        induction m with
        | zero => simp
        | succ m ihm =>
          have hlt := hidx_mono (Nat.lt_succ_self m)
          rw [Nat.succ_eq_add_one] at hlt; omega
      have := hstep (2 * k + 1); omega
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hidx_ge
    have hdist := dist_add_le_of_step (by norm_num : (0 : ℝ) ≤ 1 / 2)
      hb.2.2.2 (idx 0 + 1) (2 * k + d)
    rw [show idx 0 + 1 + (2 * k + d) = idx (2 * k + 1) by omega,
      sub_zero, sub_zero, abs_of_neg (hb_neg _), abs_of_neg (hb_neg _)] at hdist
    have hp_val : p (2 * k + 1) = -negCounterZ k := by
      dsimp only [p]
      rw [ite_eq_right_iff.mpr (fun h ↦ by omega), show (2 * k + 1) / 2 = k by omega]
    have hb_lo := hidx_lo (2 * k + 1)
    rw [hp_val] at hb_lo
    have hpow_d : (1 / 2 : ℝ) ^ (2 * k + d) ≤ (1 / 2 : ℝ) ^ (2 * k) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    have h4 : negCounterZ k ≤ (1 / 2 : ℝ) ^ (2 * k) * (-b (idx 0 + 1)) :=
      (by linarith : negCounterZ k ≤ -b (idx (2 * k + 1))).trans
        (hdist.trans (mul_le_mul_of_nonneg_right hpow_d (by linarith [hb_neg (idx 0 + 1)])))
    dsimp only [negCounterZ] at h4
    have h2pos : (0 : ℝ) < (1 / 2 : ℝ) ^ (2 * k) := by positivity
    have h5 : 1 - (1 / 4 : ℝ) ^ (k + 1) ≤ -b (idx 0 + 1) := by nlinarith
    linarith
  have ht4 : Filter.Tendsto (fun k : ℕ ↦ (1 / 4 : ℝ) ^ (k + 1)) Filter.atTop (nhds 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
      (tendsto_add_atTop_nat 1)
  obtain ⟨k, hk⟩ := ((tendsto_order.mp ht4).2 (1 + b (idx 0 + 1)) hε_pos).exists
  linarith [hcontra k]

/-! ### Admissible finite-order lacunarity (`Λ(N, λ; R)`, `AdFinLac`, `SubLac`) -/

/-- A set `U ⊆ ℝ` is `(N, lam, R)`-admissibly lacunary (`Λ(N, lam; R)`) if `0 < lam < 1`,
`1 ≤ N`, `1 ≤ R`, and `U` is covered by `R` sets each in `Λ(N, lam)`. -/
def IsAdmissibleLacunary (N : ℕ) (lam : ℝ) (R : ℕ) (U : Set ℝ) : Prop :=
  0 < lam ∧ lam < 1 ∧ 1 ≤ N ∧ 1 ≤ R ∧
    ∃ S : Fin R → Set ℝ, (∀ i, IsLacunarySetWith N lam (S i)) ∧ U ⊆ ⋃ i, S i

/-- Definitional unfolding of `IsAdmissibleLacunary`. -/
lemma isAdmissibleLacunary_def (N : ℕ) (lam : ℝ) (R : ℕ) (U : Set ℝ) :
    IsAdmissibleLacunary N lam R U =
      (0 < lam ∧ lam < 1 ∧ 1 ≤ N ∧ 1 ≤ R ∧
        ∃ S : Fin R → Set ℝ, (∀ i, IsLacunarySetWith N lam (S i)) ∧ U ⊆ ⋃ i, S i) := by rfl

/-- Characterization of `IsAdmissibleLacunary`. -/
@[simp, grind =]
lemma isAdmissibleLacunary_iff (N : ℕ) (lam : ℝ) (R : ℕ) (U : Set ℝ) :
    IsAdmissibleLacunary N lam R U ↔
      0 < lam ∧ lam < 1 ∧ 1 ≤ N ∧ 1 ≤ R ∧
        ∃ S : Fin R → Set ℝ, (∀ i, IsLacunarySetWith N lam (S i)) ∧ U ⊆ ⋃ i, S i := by rfl

/-- A set `U ⊆ ℝ` is finitely admissible lacunary (`AdFinLac`) if it belongs to `Λ(N, lam; R)`
for some `N, R ≥ 1` and `0 < lam < 1`. -/
def IsAdFinLac (U : Set ℝ) : Prop :=
  ∃ (N R : ℕ) (lam : ℝ), IsAdmissibleLacunary N lam R U

/-- Definitional unfolding of `IsAdFinLac`. -/
lemma isAdFinLac_def (U : Set ℝ) :
    IsAdFinLac U = ∃ (N R : ℕ) (lam : ℝ), IsAdmissibleLacunary N lam R U := by rfl

/-- Characterization of `IsAdFinLac`. -/
@[grind =]
lemma isAdFinLac_iff (U : Set ℝ) :
    IsAdFinLac U ↔ ∃ (N R : ℕ) (lam : ℝ), IsAdmissibleLacunary N lam R U := by rfl

/-- A set `U ⊆ ℝ` is sublacunary-complemented (`SubLac`) if it is not finitely admissible
lacunary. -/
def IsSubLac (U : Set ℝ) : Prop :=
  ¬ IsAdFinLac U

/-- Definitional unfolding of `IsSubLac`. -/
lemma isSubLac_def (U : Set ℝ) : IsSubLac U = ¬ IsAdFinLac U := by rfl

/-- Characterization of `IsSubLac`. -/
@[simp, grind =]
lemma isSubLac_iff (U : Set ℝ) : IsSubLac U ↔ ¬ IsAdFinLac U := by rfl

/-- For `1 ≤ N` and `0 < lam < 1`, `Λ(N, lam; 1)` coincides with `Λ(N, lam)`. -/
lemma isAdmissibleLacunary_one_iff {N : ℕ} {lam : ℝ} {U : Set ℝ} (hN : 1 ≤ N)
    (h0 : 0 < lam) (h1 : lam < 1) :
    IsAdmissibleLacunary N lam 1 U ↔ IsLacunarySetWith N lam U := by
  constructor
  · rintro ⟨_, _, _, _, S, hS, hcov⟩
    exact (hS 0).subset (fun x hx ↦ by simpa using hcov hx)
  · intro hU
    exact ⟨h0, h1, hN, le_rfl, fun _ ↦ U, fun _ ↦ hU, fun _ hx ↦ Set.mem_iUnion.mpr ⟨0, hx⟩⟩

/-- `IsAdmissibleLacunary` is hereditary under subsets. -/
lemma IsAdmissibleLacunary.subset {N : ℕ} {lam : ℝ} {R : ℕ} {V U : Set ℝ} (hVU : V ⊆ U)
    (hU : IsAdmissibleLacunary N lam R U) : IsAdmissibleLacunary N lam R V := by
  rcases hU with ⟨h0, h1, hN, hR, S, hS, hcov⟩
  exact ⟨h0, h1, hN, hR, S, hS, hVU.trans hcov⟩

/-- `IsAdmissibleLacunary` is monotone in `N`, `lam`, and `R`. -/
lemma IsAdmissibleLacunary.mono {N₁ N₂ R₁ R₂ : ℕ} {lam₁ lam₂ : ℝ} {U : Set ℝ}
    (hN : N₁ ≤ N₂) (h12 : lam₁ ≤ lam₂) (h2 : lam₂ < 1) (hR : R₁ ≤ R₂)
    (hU : IsAdmissibleLacunary N₁ lam₁ R₁ U) : IsAdmissibleLacunary N₂ lam₂ R₂ U := by
  rcases hU with ⟨h0, _, hN₁, hR₁, S, hS, hcov⟩
  have h0' : 0 < lam₂ := lt_of_lt_of_le h0 h12
  refine ⟨h0', h2, hN₁.trans hN, hR₁.trans hR,
    fun i ↦ if hi : i.1 < R₁ then S ⟨i.1, hi⟩ else ∅, fun i ↦ ?_, ?_⟩
  · dsimp only; split_ifs with hi
    · exact ((hS ⟨i.1, hi⟩).mono_const h12 h2).mono_order hN h0' h2
    · exact isLacunarySetWith_empty N₂ h0' h2
  · intro x hx
    rcases Set.mem_iUnion.mp (hcov hx) with ⟨i, hi⟩
    refine Set.mem_iUnion.mpr ⟨⟨i.1, lt_of_lt_of_le i.2 hR⟩, ?_⟩
    simp [i.2, hi]

/-- Any nondegenerate affine image of a set in `Λ(n, lam)` belongs to `Λ(max 1 n, lam; n + 1)`. -/
lemma IsLacunarySetWith.admissible_image_affine {n : ℕ} {lam : ℝ} {U : Set ℝ}
    (h0 : 0 < lam) (h1 : lam < 1) (hU : IsLacunarySetWith n lam U)
    {c₁ c₂ : ℝ} (hc₁ : c₁ ≠ 0) :
    IsAdmissibleLacunary (max 1 n) lam (n + 1) ((fun x ↦ c₁ * x + c₂) '' U) := by
  obtain ⟨S, hS, hcov⟩ := isLacunarySetWith_image_affine_cover h0 h1 hU hc₁
  exact ⟨h0, h1, le_max_left 1 n, Nat.le_add_left 1 n, S,
    fun i ↦ (hS i).mono_order (le_max_right 1 n) h0 h1, hcov⟩

/-- `IsAdFinLac` is hereditary under subsets. -/
lemma IsAdFinLac.subset {V U : Set ℝ} (hVU : V ⊆ U) (hU : IsAdFinLac U) : IsAdFinLac V := by
  rcases hU with ⟨N, R, lam, h⟩
  exact ⟨N, R, lam, h.subset hVU⟩

/-- The empty set is finitely admissible lacunary. -/
lemma isAdFinLac_empty : IsAdFinLac ∅ :=
  ⟨1, 1, 1 / 2, (isAdmissibleLacunary_one_iff le_rfl (by norm_num) (by norm_num)).mpr
    (isLacunarySetWith_empty 1 (by norm_num) (by norm_num))⟩

/-- Every singleton is finitely admissible lacunary. -/
lemma isAdFinLac_singleton (x : ℝ) : IsAdFinLac {x} :=
  ⟨1, 1, 1 / 2, (isAdmissibleLacunary_one_iff le_rfl (by norm_num) (by norm_num)).mpr
    (isLacunarySetWith_singleton 1 (by norm_num) (by norm_num) x)⟩

/-- The union of two finitely admissible lacunary sets is finitely admissible lacunary. -/
lemma isAdFinLac_union {U V : Set ℝ} (hU : IsAdFinLac U) (hV : IsAdFinLac V) :
    IsAdFinLac (U ∪ V) := by
  rcases hU with ⟨N₁, R₁, lam₁, h0₁, h1₁, hN₁, hR₁, S₁, hS₁, hcov₁⟩
  rcases hV with ⟨N₂, R₂, lam₂, h0₂, h1₂, hN₂, hR₂, S₂, hS₂, hcov₂⟩
  let N : ℕ := max N₁ N₂
  let lam : ℝ := max lam₁ lam₂
  have h0 : 0 < lam := lt_of_lt_of_le h0₁ (le_max_left _ _)
  have h1 : lam < 1 := max_lt h1₁ h1₂
  refine ⟨N, R₁ + R₂, lam, h0, h1, le_trans hN₁ (le_max_left _ _), by omega,
    Fin.addCases S₁ S₂, fun k ↦ ?_, fun x hx ↦ ?_⟩
  · refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k
    · simpa using ((hS₁ i).mono_const (le_max_left _ _) h1).mono_order (le_max_left _ _) h0 h1
    · simpa using ((hS₂ j).mono_const (le_max_right _ _) h1).mono_order (le_max_right _ _) h0 h1
  · rcases hx with hxU | hxV
    · rcases Set.mem_iUnion.mp (hcov₁ hxU) with ⟨i, hi⟩
      exact Set.mem_iUnion.mpr ⟨Fin.castAdd R₂ i, by simpa using hi⟩
    · rcases Set.mem_iUnion.mp (hcov₂ hxV) with ⟨j, hj⟩
      exact Set.mem_iUnion.mpr ⟨Fin.natAdd R₁ j, by simpa using hj⟩

/-- Every finite subset of `ℝ` is finitely admissible lacunary. -/
lemma isAdFinLac_of_finite {U : Set ℝ} (hU : U.Finite) : IsAdFinLac U := by
  refine Set.Finite.induction_on U hU isAdFinLac_empty fun {x s} _ _ ih ↦ ?_
  rw [Set.insert_eq]
  exact isAdFinLac_union (isAdFinLac_singleton x) ih

/-- Every finitely admissible lacunary set is bounded. -/
theorem IsAdFinLac.isBounded {U : Set ℝ} (hU : IsAdFinLac U) : Bornology.IsBounded U := by
  rcases hU with ⟨N, R, lam, _, _, _, _, S, hS, hcov⟩
  exact (Bornology.isBounded_iUnion.mpr fun i ↦ (hS i).isBounded).subset hcov

/-- Every finitely admissible lacunary set is countable. -/
theorem IsAdFinLac.countable {U : Set ℝ} (hU : IsAdFinLac U) : U.Countable := by
  rcases hU with ⟨N, R, lam, _, _, _, _, S, hS, hcov⟩
  exact (Set.countable_iUnion fun i ↦ (hS i).countable).mono hcov

private lemma isAdFinLac_iUnion_fin {R : ℕ} {S : Fin R → Set ℝ}
    (hS : ∀ i, IsAdFinLac (S i)) : IsAdFinLac (⋃ i, S i) := by
  induction R with
  | zero => simp [isAdFinLac_empty]
  | succ R ih =>
    have hU : (⋃ i : Fin (R + 1), S i) = (⋃ i : Fin R, S i.castSucc) ∪ S (Fin.last R) := by
      ext x
      simp only [Set.mem_iUnion, Set.mem_union]
      constructor
      · rintro ⟨i, hi⟩
        exact Fin.lastCases (fun hlast ↦ Or.inr hlast) (fun j hj ↦ Or.inl ⟨j, hj⟩) i hi
      · rintro (⟨j, hj⟩ | hlast)
        · exact ⟨j.castSucc, hj⟩
        · exact ⟨Fin.last R, hlast⟩
    rw [hU]
    exact isAdFinLac_union (ih fun j ↦ hS j.castSucc) (hS (Fin.last R))

/-- `IsAdFinLac` is preserved under every nondegenerate affine transformation `x ↦ c₁ * x + c₂`
(`c₁ ≠ 0`). -/
theorem IsAdFinLac.image_affine {U : Set ℝ} (hU : IsAdFinLac U) {c₁ c₂ : ℝ} (hc₁ : c₁ ≠ 0) :
    IsAdFinLac ((fun x ↦ c₁ * x + c₂) '' U) := by
  rcases hU with ⟨N, R, lam, h0, h1, hN, hR, S, hS, hcov⟩
  have himg : (fun x ↦ c₁ * x + c₂) '' U ⊆ ⋃ i : Fin R, (fun x ↦ c₁ * x + c₂) '' S i := by
    rintro _ ⟨x, hx, rfl⟩
    rcases Set.mem_iUnion.mp (hcov hx) with ⟨i, hi⟩
    exact Set.mem_iUnion.mpr ⟨i, x, hi, rfl⟩
  refine (isAdFinLac_iUnion_fin fun i ↦ ?_).subset himg
  exact ⟨max 1 N, N + 1, lam, (hS i).admissible_image_affine h0 h1 hc₁⟩

/-- Every uncountable subset of `ℝ` is `SubLac`. -/
theorem isSubLac_of_uncountable {U : Set ℝ} (hU : ¬ U.Countable) : IsSubLac U :=
  fun h ↦ hU h.countable

/-- Every nonempty open interval `(a, b)` is `SubLac`. -/
theorem isSubLac_Ioo {a b : ℝ} (hab : a < b) : IsSubLac (Set.Ioo a b) :=
  isSubLac_of_uncountable (by simpa [Cardinal.Real.Ioo_countable_iff] using hab)

private lemma exists_Ioo_disjoint_finset (F : Finset ℝ) {a b : ℝ} (hab : a < b) :
    ∃ c d, a ≤ c ∧ c < d ∧ d ≤ b ∧ Disjoint (Set.Ioo c d) (F : Set ℝ) := by
  classical
  induction F using Finset.induction_on with
  | empty => exact ⟨a, b, le_rfl, hab, le_rfl, by simp⟩
  | @insert p F _ ih =>
    rcases ih with ⟨c, d, hac, hcd, hdb, hdisj⟩
    by_cases hp : p ≤ (c + d) / 2
    · refine ⟨(c + d) / 2, d, by linarith, by linarith, hdb, ?_⟩
      rw [Finset.coe_insert, Set.disjoint_insert_right]
      exact ⟨fun h ↦ by linarith [h.1], hdisj.mono_left (Set.Ioo_subset_Ioo (by linarith) le_rfl)⟩
    · refine ⟨c, (c + d) / 2, hac, by linarith, by linarith, ?_⟩
      rw [Finset.coe_insert, Set.disjoint_insert_right]
      exact ⟨fun h ↦ by linarith [h.2], hdisj.mono_left (Set.Ioo_subset_Ioo le_rfl (by linarith))⟩

private lemma exists_Ioo_disjoint_of_isLacunarySetWith {n : ℕ} {lam : ℝ} {S : Set ℝ}
    (hS : IsLacunarySetWith n lam S) {a b : ℝ} (hab : a < b) :
    ∃ c d, a ≤ c ∧ c < d ∧ d ≤ b ∧ Disjoint (Set.Ioo c d) S := by
  induction n generalizing S a b with
  | zero =>
    by_cases h1 : Disjoint (Set.Ioo a ((a + b) / 2)) S
    · exact ⟨a, (a + b) / 2, le_rfl, by linarith, by linarith, h1⟩
    · refine ⟨(a + b) / 2, b, by linarith, by linarith, le_rfl, ?_⟩
      rcases Set.not_disjoint_iff.mp h1 with ⟨x, hxI, hxS⟩
      exact Set.disjoint_left.mpr fun y hyI hyS ↦ by linarith [hxI.2, hyI.1, hS hxS hyS]
  | succ n ih =>
    rcases hS with ⟨seq, α, hseq, hsub, hgap⟩
    have hsep : ∃ c₀ d₀ ε, a ≤ c₀ ∧ c₀ < d₀ ∧ d₀ ≤ b ∧ 0 < ε ∧
        ∀ z ∈ Set.Ioo c₀ d₀, ε < |α - z| := by
      have hε : 0 < (b - a) / 4 := by positivity
      by_cases hα : α ≤ (a + b) / 2
      · refine ⟨(a + 3 * b) / 4, b, (b - a) / 4, by linarith, by linarith, le_rfl, hε,
          fun z hz ↦ ?_⟩
        rw [abs_sub_comm, abs_of_pos (by linarith [hz.1])]
        linarith [hz.1]
      · refine ⟨a, (3 * a + b) / 4, (b - a) / 4, le_rfl, by linarith, by linarith, hε,
          fun z hz ↦ ?_⟩
        rw [abs_of_pos (by linarith [hz.2])]
        linarith [hz.2]
    rcases hsep with ⟨c₀, d₀, ε, hac₀, hc₀d₀, hd₀b, hε, haway⟩
    obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp hseq.tendsto_limit ε hε
    let F : Finset ℝ := (Finset.range K).image seq
    rcases exists_Ioo_disjoint_finset F hc₀d₀ with ⟨c₁, d₁, hc₀c₁, hc₁d₁, hd₁d₀, hdisjF⟩
    have hdisj_lac : Disjoint (Set.Ioo c₁ d₁) (insert α (Set.range seq)) := by
      rw [Set.disjoint_left]
      rintro z hz (rfl | ⟨k, rfl⟩)
      · have := haway z ⟨lt_of_le_of_lt hc₀c₁ hz.1, lt_of_lt_of_le hz.2 hd₁d₀⟩
        simp at this; linarith
      · by_cases hk : k < K
        · exact Set.disjoint_left.mp hdisjF hz (by simpa [F] using ⟨k, hk, rfl⟩)
        · have h1 := hK k (not_lt.mp hk)
          rw [Real.dist_eq, abs_sub_comm] at h1
          have h2 := haway (seq k) ⟨lt_of_le_of_lt hc₀c₁ hz.1, lt_of_lt_of_le hz.2 hd₁d₀⟩
          linarith
    have hm : (c₁ + d₁) / 2 ∈ Set.Ioo c₁ d₁ := ⟨by linarith, by linarith⟩
    by_cases hmIcc : (c₁ + d₁) / 2 ∈ Set.Icc (sInf (Set.range seq)) (sSup (Set.range seq))
    · rcases mem_Icc_sInf_sSup_decomp hseq hmIcc with hmα | hm0 | ⟨x, y, hxy, hxm, hmy⟩
      · exact False.elim (Set.disjoint_left.mp hdisj_lac hm (hmα ▸ Or.inl rfl))
      · exact False.elim (Set.disjoint_left.mp hdisj_lac hm (hm0 ▸ Or.inr ⟨0, rfl⟩))
      · have hx_le : x ≤ c₁ := by
          by_contra hgt
          exact Set.disjoint_left.mp hdisj_lac
            ⟨not_le.mp hgt, lt_of_le_of_lt hxm hm.2⟩ (Or.inr hxy.1)
        have hd₁_le : d₁ ≤ y := by
          by_contra hlt
          exact Set.disjoint_left.mp hdisj_lac ⟨lt_trans hm.1 hmy, not_le.mp hlt⟩ (Or.inr hxy.2.1)
        obtain ⟨c, d, hc₁c, hcd, hdd₁, hdisj'⟩ := ih (hgap x y hxy) hc₁d₁
        refine ⟨c, d, le_trans hac₀ (le_trans hc₀c₁ hc₁c), hcd,
          le_trans hdd₁ (le_trans hd₁d₀ hd₀b), ?_⟩
        exact Set.disjoint_left.mpr fun z hz hzS ↦ Set.disjoint_left.mp hdisj' hz
          ⟨hzS, le_trans hx_le (le_trans hc₁c hz.1.le),
            lt_of_lt_of_le hz.2 (le_trans hdd₁ hd₁_le)⟩
    · refine ⟨c₁, d₁, le_trans hac₀ hc₀c₁, hc₁d₁, le_trans hd₁d₀ hd₀b, ?_⟩
      rw [Set.disjoint_left]
      intro z hz hzS
      have hzIcc := hsub hzS
      rw [Set.mem_Icc, not_and_or, not_le, not_le] at hmIcc
      rcases hmIcc with hm_lt | hm_gt
      · have hd_le : d₁ ≤ sInf (Set.range seq) := by
          by_contra hgt
          exact Set.disjoint_left.mp hdisj_lac
            ⟨lt_trans hm.1 hm_lt, not_le.mp hgt⟩ (sInf_range_mem_insert hseq)
        linarith [hz.2, hzIcc.1, hd_le]
      · have hs_le : sSup (Set.range seq) ≤ c₁ := by
          by_contra hlt
          exact Set.disjoint_left.mp hdisj_lac
            ⟨not_le.mp hlt, lt_trans hm_gt hm.2⟩ (sSup_range_mem_insert hseq)
        linarith [hz.1, hzIcc.2, hs_le]

/-- Any subset `U ⊆ ℝ` that is dense in a nonempty open interval `(a, b)` is `SubLac`. -/
theorem isSubLac_of_dense_in_interval {U : Set ℝ} {a b : ℝ} (hab : a < b)
    (hd : Set.Ioo a b ⊆ closure U) : IsSubLac U := by
  rintro ⟨N, R, lam, _, _, _, _, S, hS, hcov⟩
  have hshrink : ∀ (m : ℕ) (S' : Fin m → Set ℝ) (N' : Fin m → ℕ),
      (∀ i, IsLacunarySetWith (N' i) lam (S' i)) →
      ∀ c d, c < d →
        ∃ c' d', c ≤ c' ∧ c' < d' ∧ d' ≤ d ∧ Disjoint (Set.Ioo c' d') (⋃ i, S' i) := by
    intro m
    induction m with
    | zero => intro S' _ _ c d hcd; exact ⟨c, d, le_rfl, hcd, le_rfl, by simp⟩
    | succ m ih =>
      intro S' N' hS' c d hcd
      rcases ih (fun i ↦ S' i.castSucc) (fun i ↦ N' i.castSucc)
        (fun i ↦ hS' i.castSucc) c d hcd with ⟨c₁, d₁, hcc₁, hc₁d₁, hd₁d, hdisj₁⟩
      rcases exists_Ioo_disjoint_of_isLacunarySetWith (hS' (Fin.last m)) hc₁d₁
        with ⟨c', d', hc₁c', hc'd', hd'd₁, hdisj₂⟩
      refine ⟨c', d', le_trans hcc₁ hc₁c', hc'd', le_trans hd'd₁ hd₁d, ?_⟩
      rw [Set.disjoint_left]
      intro x hx hxU
      rcases Set.mem_iUnion.mp hxU with ⟨i, hi⟩
      refine Fin.lastCases ?_ ?_ i hi
      · exact fun hlast ↦ Set.disjoint_left.mp hdisj₂ hx hlast
      · intro j hj
        exact Set.disjoint_left.mp hdisj₁
          ⟨lt_of_le_of_lt hc₁c' hx.1, lt_of_lt_of_le hx.2 hd'd₁⟩ (Set.mem_iUnion.mpr ⟨j, hj⟩)
  rcases hshrink R S (fun _ ↦ N) hS a b hab with ⟨c, d, hac, hcd, hdb, hdisj⟩
  have hm_ab : (c + d) / 2 ∈ Set.Ioo a b := ⟨by linarith, by linarith⟩
  obtain ⟨u, huU, huI⟩ := Metric.mem_closure_iff.mp (hd hm_ab)
    (min ((c + d) / 2 - c) (d - (c + d) / 2)) (lt_min (by linarith) (by linarith))
  have hu_cd : u ∈ Set.Ioo c d := by
    rw [Real.dist_eq, abs_sub_lt_iff] at huI
    exact ⟨by linarith [min_le_left ((c + d) / 2 - c) (d - (c + d) / 2)],
      by linarith [min_le_right ((c + d) / 2 - c) (d - (c + d) / 2)]⟩
  exact Set.disjoint_left.mp hdisj hu_cd (hcov huU)

end MeasureTheory
