module

public import PaperLib.Combinatorics.Additive.MaximalSumFree
public import PaperLib.Combinatorics.Additive.SumsetSpan
public import Mathlib.Analysis.Fourier.AddCircle

import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Maximal `(k, ℓ)`-Sum-Free Sets, Extremal Sizes, Torus Arcs, and Conjectures

Building on `Set.IsKLFree` and `Finset.IsKLFree` from
`PaperLib.Combinatorics.Additive.SumsetSpan`, this module develops inclusion-maximal
`(k, ℓ)`-sum-free sets via Zorn's lemma, the finite extremal cardinals `Finset.maxKLSumFreeCard`
and `Nat.minMaxKLSumFreeCard`, open arcs on the unit circle `UnitAddCircle = AddCircle (1 : ℝ)`
(including Haar measure preservation under positive integer dilations), Erdős's probabilistic
`N / (k + ℓ)` lower bound (`N / 3` for classical sum-free sets), and the canonical open-conjecture
predicates for sum-free lower bounds and torus discrepancies.

## Main declarations

- `Set.isKLFree_empty_iff`, `Set.isKLFree_empty`, `Set.not_isKLFree_eq_of_nonempty`,
  `Set.isKLFree_iff_forall`: empty-set, equal-index nonemptiness, and tuple-sum characterizations
  for `Set.IsKLFree`.
- `Set.IsMaximalKLFree`, `Set.isMaximalKLFree_def`, `Set.isMaximalKLFree_iff`,
  `Set.IsMaximalKLFree.isKLFree`, `Set.IsMaximalKLFree.eq_of_subset`,
  `Set.isMaximalKLFree_two_one_iff_isMaximalSumFree`, `Set.exists_isMaximalKLFree_superset`,
  `Set.exists_isMaximalKLFree`: inclusion-maximal `(k, ℓ)`-sum-free sets and Zorn extension.
- `Finset.maxKLSumFreeCard`, `Finset.card_le_maxKLSumFreeCard`,
  `Finset.exists_subset_isKLFree_card_eq`, `Finset.maxKLSumFreeCard_le_card`,
  `AddCircle.sum_indicator_le_maxKLSumFreeCard`, `Nat.minMaxKLSumFreeCard`,
  `Nat.le_minMaxKLSumFreeCard`, `Nat.minMaxKLSumFreeCard_le`, `Nat.exists_isGreatest_sum_indicator`:
  extremal `(k, ℓ)`-sum-free sizes and torus projection bounds.
- `AddCircle.openArc`, `AddCircle.mem_openArc_iff`, `AddCircle.isOpen_openArc`,
  `AddCircle.measurableSet_openArc`, `AddCircle.haarAddCircle_openArc`,
  `AddCircle.integral_indicator_openArc`, `AddCircle.integral_comp_nsmul_haarAddCircle`,
  `AddCircle.measurePreserving_nsmul_haarAddCircle`, `AddCircle.sumFreeArc`,
  `AddCircle.isSumFree_sumFreeArc`, `AddCircle.isKLFree_two_one_sumFreeArc`,
  `AddCircle.klSumFreeArc`, `AddCircle.isKLFree_klSumFreeArc`,
  `AddCircle.haarAddCircle_klSumFreeArc`: open torus arcs and positive dilation invariance.
- `Nat.erdos_minMaxKLSumFreeCard_lower`, `Nat.erdos_minMaxSumFreeCard_lower`: Erdős's lower bound
  `N / (k + ℓ) ≤ ℳ_{(k, ℓ)}(N)` (for `0 < k < ℓ`) and `N / 3 ≤ ℳ_{(2, 1)}(N)`.
- `Nat.SumFreeLowerBoundConjecture`, `Nat.SumFreeTorusDiscrepancyConjecture`,
  `Nat.KLSumFreeTorusDiscrepancyConjecture`,
  `Nat.sumFreeTorusDiscrepancyConjecture_imp_sumFreeLowerBoundConjecture`,
  `Nat.klSumFreeTorusDiscrepancyConjecture_imp_lowerBound`: canonical open conjectures and their
  implications.
-/

public section

open scoped BigOperators Pointwise

/-! ### 1. Basic `Set.IsKLFree` rules and Zorn maximality -/

namespace Set

section AddMonoid

variable {M : Type*} [AddMonoid M]

/-- The empty set is `(k, ℓ)`-sum-free if and only if `k ≠ 0 ∨ ℓ ≠ 0`. -/
@[simp]
theorem isKLFree_empty_iff {k ℓ : ℕ} : (∅ : Set M).IsKLFree k ℓ ↔ k ≠ 0 ∨ ℓ ≠ 0 := by
  rcases eq_or_ne k 0 with rfl | hk <;> rcases eq_or_ne ℓ 0 with rfl | hℓ
  · rw [isKLFree_iff, zero_nsmul, disjoint_self]
    simp only [ne_eq, not_true_eq_false, or_self, iff_false, bot_eq_empty]
    intro h0
    have hmem : (0 : M) ∈ (0 : Set M) := Set.mem_zero.mpr rfl
    rw [h0] at hmem
    exact Set.notMem_empty 0 hmem
  · simp [isKLFree_iff, Set.nsmul_empty hℓ, hℓ]
  · simp [isKLFree_iff, Set.nsmul_empty hk, hk]
  · simp [isKLFree_iff, Set.nsmul_empty hk, hk]

/-- The empty set is `(k, ℓ)`-sum-free whenever `k ≠ 0 ∨ ℓ ≠ 0`. -/
theorem isKLFree_empty {k ℓ : ℕ} (h : k ≠ 0 ∨ ℓ ≠ 0) : (∅ : Set M).IsKLFree k ℓ :=
  isKLFree_empty_iff.mpr h

/-- No nonempty set is `(k, k)`-sum-free. -/
theorem not_isKLFree_eq_of_nonempty (k : ℕ) {S : Set M} (hS : S.Nonempty) :
    ¬ S.IsKLFree k k := by
  obtain ⟨a, ha⟩ := hS
  intro h
  have hmem : (List.ofFn fun _ : Fin k ↦ a).sum ∈ k • S :=
    Set.mem_nsmul.mpr ⟨fun _ ↦ ⟨a, ha⟩, rfl⟩
  exact Set.disjoint_left.mp h hmem hmem

/-- Inclusion-maximal `(k, ℓ)`-sum-free subset of `M`. -/
def IsMaximalKLFree (k ℓ : ℕ) (S : Set M) : Prop := Maximal (IsKLFree k ℓ) S

/-- Function-level definitional formula for `Set.IsMaximalKLFree`. -/
theorem isMaximalKLFree_def (k ℓ : ℕ) (S : Set M) :
    IsMaximalKLFree k ℓ S = Maximal (IsKLFree k ℓ) S := by rfl

/-- Characterization of `Set.IsMaximalKLFree`. -/
theorem isMaximalKLFree_iff {k ℓ : ℕ} {S : Set M} :
    IsMaximalKLFree k ℓ S ↔ Maximal (IsKLFree k ℓ) S := by rfl

/-- Every maximal `(k, ℓ)`-sum-free set is `(k, ℓ)`-sum-free. -/
theorem IsMaximalKLFree.isKLFree {k ℓ : ℕ} {S : Set M} (hS : IsMaximalKLFree k ℓ S) :
    S.IsKLFree k ℓ := hS.prop

/-- Any `(k, ℓ)`-sum-free superset of a maximal `(k, ℓ)`-sum-free set equals it. -/
theorem IsMaximalKLFree.eq_of_subset {k ℓ : ℕ} {S T : Set M} (hS : IsMaximalKLFree k ℓ S)
    (hT : T.IsKLFree k ℓ) (hST : S ⊆ T) : S = T :=
  hST.antisymm (hS.le_of_ge hT hST)

/-- A subset of `M` is maximal `(2, 1)`-sum-free iff it is maximal sum-free. -/
theorem isMaximalKLFree_two_one_iff_isMaximalSumFree {S : Set M} :
    IsMaximalKLFree 2 1 S ↔ Set.IsMaximalSumFree S := by
  rw [isMaximalKLFree_iff, Set.isMaximalSumFree_iff_maximal]
  simp only [Maximal, isKLFree_two_one_iff_isSumFree]

/-- Every `(k, ℓ)`-sum-free subset `Ω` is contained in a maximal `(k, ℓ)`-sum-free subset `Ω'`. -/
theorem exists_isMaximalKLFree_superset {k ℓ : ℕ} {Ω : Set M} (hΩ : Ω.IsKLFree k ℓ) :
    ∃ Ω' : Set M, Ω ⊆ Ω' ∧ IsMaximalKLFree k ℓ Ω' := by
  refine zorn_subset_nonempty {S : Set M | S.IsKLFree k ℓ} (fun c hc hch hne ↦ ?_) Ω hΩ
  refine ⟨⋃₀ c, ?_, fun s hs ↦ subset_sUnion_of_mem hs⟩
  change (⋃₀ c).IsKLFree k ℓ
  rw [isKLFree_iff, Set.disjoint_left]
  intro z hzk hzℓ
  obtain ⟨fx, hfx⟩ := Set.mem_nsmul.mp hzk
  obtain ⟨fy, hfy⟩ := Set.mem_nsmul.mp hzℓ
  have hfin : ∀ (n : ℕ) (f : Fin n → M), (∀ i, f i ∈ ⋃₀ c) → ∃ s ∈ c, ∀ i, f i ∈ s := by
    intro n; induction n with
    | zero => obtain ⟨s₀, hs₀⟩ := hne; exact fun _ _ ↦ ⟨s₀, hs₀, fun i ↦ Fin.elim0 i⟩
    | succ m ih =>
      intro f hf
      obtain ⟨s₁, hs₁, hfs₁⟩ := ih (fun i ↦ f i.castSucc) fun i ↦ hf i.castSucc
      obtain ⟨s₂, hs₂, hfl⟩ := hf (Fin.last m)
      exact (hch.total hs₁ hs₂).elim
        (fun h12 ↦ ⟨s₂, hs₂, Fin.lastCases hfl fun j ↦ h12 (hfs₁ j)⟩)
        (fun h21 ↦ ⟨s₁, hs₁, Fin.lastCases (h21 hfl) hfs₁⟩)
  obtain ⟨sx, hsx, hxs⟩ := hfin k (fun i ↦ (fx i : M)) fun i ↦ (fx i).2
  obtain ⟨sy, hsy, hys⟩ := hfin ℓ (fun j ↦ (fy j : M)) fun j ↦ (fy j).2
  rcases hch.total hsx hsy with hxy | hyx
  · have hxk : z ∈ k • sy := Set.mem_nsmul.mpr ⟨fun i ↦ ⟨(fx i : M), hxy (hxs i)⟩, hfx⟩
    have hyℓ : z ∈ ℓ • sy := Set.mem_nsmul.mpr ⟨fun j ↦ ⟨(fy j : M), hys j⟩, hfy⟩
    exact Set.disjoint_left.mp (hc hsy) hxk hyℓ
  · have hxk : z ∈ k • sx := Set.mem_nsmul.mpr ⟨fun i ↦ ⟨(fx i : M), hxs i⟩, hfx⟩
    have hyℓ : z ∈ ℓ • sx := Set.mem_nsmul.mpr ⟨fun j ↦ ⟨(fy j : M), hyx (hys j)⟩, hfy⟩
    exact Set.disjoint_left.mp (hc hsx) hxk hyℓ

end AddMonoid

section AddCommMonoid

variable {G : Type*} [AddCommMonoid G]

/-- Tuple-sum characterization of `Set.IsKLFree` over an additive commutative monoid:
`S.IsKLFree k ℓ` iff no `k`-tuple and `ℓ`-tuple of elements in `S` have equal sum. -/
theorem isKLFree_iff_forall {k ℓ : ℕ} {S : Set G} :
    S.IsKLFree k ℓ ↔
      ∀ (x : Fin k → G) (y : Fin ℓ → G), (∀ i, x i ∈ S) → (∀ j, y j ∈ S) →
        ∑ i, x i ≠ ∑ j, y j := by
  rw [isKLFree_iff, Set.disjoint_left]
  constructor
  · intro h x y hx hy hsum
    have hxk : ∑ i, x i ∈ k • S :=
      Set.mem_nsmul.mpr ⟨fun i ↦ ⟨x i, hx i⟩, List.sum_ofFn⟩
    have hyℓ : ∑ j, y j ∈ ℓ • S :=
      Set.mem_nsmul.mpr ⟨fun j ↦ ⟨y j, hy j⟩, List.sum_ofFn⟩
    exact h hxk (hsum ▸ hyℓ)
  · intro h z hzk hzℓ
    obtain ⟨fx, hfx⟩ := Set.mem_nsmul.mp hzk
    obtain ⟨fy, hfy⟩ := Set.mem_nsmul.mp hzℓ
    refine h (fun i ↦ (fx i : G)) (fun j ↦ (fy j : G)) (fun i ↦ (fx i).2) (fun j ↦ (fy j).2) ?_
    rw [← List.sum_ofFn, ← List.sum_ofFn, hfx, hfy]

end AddCommMonoid

/-- Every additive monoid admits a maximal `(k, ℓ)`-sum-free subset when `k ≠ 0 ∨ ℓ ≠ 0`. -/
theorem exists_isMaximalKLFree (M : Type*) [AddMonoid M] {k ℓ : ℕ} (hkℓ : k ≠ 0 ∨ ℓ ≠ 0) :
    ∃ Ω : Set M, IsMaximalKLFree k ℓ Ω :=
  let ⟨Ω, _, hΩ⟩ := exists_isMaximalKLFree_superset (isKLFree_empty (M := M) hkℓ)
  ⟨Ω, hΩ⟩

end Set

/-! ### 2. Extremal sizes `Finset.maxKLSumFreeCard` and `Nat.minMaxKLSumFreeCard` -/

namespace Finset

section AddMonoid

variable {M : Type*} [AddMonoid M] [DecidableEq M]

/-- The largest cardinality of a `(k, ℓ)`-sum-free subset of a finite set `A ⊆ M`. -/
def maxKLSumFreeCard (k ℓ : ℕ) (A : Finset M) : ℕ :=
  (A.powerset.filter (Finset.IsKLFree k ℓ)).sup Finset.card

/-- Definitional formula for `Finset.maxKLSumFreeCard`. -/
theorem maxKLSumFreeCard_def (k ℓ : ℕ) (A : Finset M) :
    maxKLSumFreeCard k ℓ A = (A.powerset.filter (Finset.IsKLFree k ℓ)).sup Finset.card := by rfl

/-- Any `(k, ℓ)`-sum-free subset `X ⊆ A` has cardinality at most `A.maxKLSumFreeCard k ℓ`. -/
theorem card_le_maxKLSumFreeCard {k ℓ : ℕ} {A X : Finset M} (hXA : X ⊆ A)
    (hX : X.IsKLFree k ℓ) : X.card ≤ maxKLSumFreeCard k ℓ A := by
  rw [maxKLSumFreeCard_def]
  exact Finset.le_sup (f := Finset.card) (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hXA, hX⟩)

/-- Attainment of `maxKLSumFreeCard k ℓ A` whenever `k ≠ 0 ∨ ℓ ≠ 0`. -/
theorem exists_subset_isKLFree_card_eq {k ℓ : ℕ} (hkℓ : k ≠ 0 ∨ ℓ ≠ 0) (A : Finset M) :
    ∃ X ⊆ A, X.IsKLFree k ℓ ∧ X.card = maxKLSumFreeCard k ℓ A := by
  let S := A.powerset.filter (Finset.IsKLFree k ℓ)
  have hne : S.Nonempty := ⟨∅, Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr (Finset.empty_subset A), Finset.isKLFree_empty_iff.mpr hkℓ⟩⟩
  obtain ⟨X, hXS, hXsup⟩ := Finset.exists_mem_eq_sup S hne Finset.card
  rw [Finset.mem_filter, Finset.mem_powerset] at hXS
  exact ⟨X, hXS.1, hXS.2, hXsup.symm⟩

/-- The maximum `(k, ℓ)`-sum-free subset cardinality of `A` is at most `#A`. -/
theorem maxKLSumFreeCard_le_card (k ℓ : ℕ) (A : Finset M) :
    maxKLSumFreeCard k ℓ A ≤ A.card := by
  rw [maxKLSumFreeCard_def]
  exact Finset.sup_le fun X hX ↦ Finset.card_le_card (Finset.mem_powerset.mp
    (Finset.mem_filter.mp hX).1)

end AddMonoid

end Finset

namespace AddCircle

/-- Torus projection bound: for any `(k, ℓ)`-sum-free subset `Ω ⊆ UnitAddCircle`, finite `A ⊆ ℕ`,
and `x ∈ UnitAddCircle`, `∑ n ∈ A, 𝟙_Ω (n • x) ≤ A.maxKLSumFreeCard k ℓ`. -/
theorem sum_indicator_le_maxKLSumFreeCard {k ℓ : ℕ} (A : Finset ℕ) {Ω : Set UnitAddCircle}
    (hΩ : Set.IsKLFree k ℓ Ω) (x : UnitAddCircle) :
    ∑ n ∈ A, Ω.indicator (fun _ ↦ (1 : ℝ)) ((n : ℕ) • x) ≤
      (Finset.maxKLSumFreeCard k ℓ A : ℝ) := by
  classical
  let Ax : Finset ℕ := A.filter fun n ↦ (n : ℕ) • x ∈ Ω
  have hsum : ∑ n ∈ A, Ω.indicator (fun _ ↦ (1 : ℝ)) ((n : ℕ) • x) = (Ax.card : ℝ) := by
    rw [Finset.card_filter, Nat.cast_sum]; refine Finset.sum_congr rfl fun n _ ↦ ?_
    by_cases h : (n : ℕ) • x ∈ Ω <;> simp [Set.indicator, h]
  rw [hsum]; norm_cast; refine Finset.card_le_maxKLSumFreeCard (Finset.filter_subset _ A) ?_
  let φ : ℕ →+ UnitAddCircle :=
    { toFun := fun n ↦ n • x, map_zero' := zero_nsmul x, map_add' := fun m n ↦ add_nsmul x m n }
  exact Finset.isKLFree_coe_iff.mp
    ((hΩ.preimage φ).mono fun n hn ↦ (Finset.mem_filter.mp hn).2)

end AddCircle

namespace Nat

/-- Infimum of `maxKLSumFreeCard k ℓ A` over `N`-element sets `A` of positive integers. -/
noncomputable def minMaxKLSumFreeCard (k ℓ N : ℕ) : ℕ :=
  sInf {m : ℕ | ∃ A : Finset ℕ, (∀ a ∈ A, 0 < a) ∧ A.card = N ∧
    Finset.maxKLSumFreeCard k ℓ A = m}

/-- Definitional formula for `Nat.minMaxKLSumFreeCard`. -/
theorem minMaxKLSumFreeCard_def (k ℓ N : ℕ) :
    minMaxKLSumFreeCard k ℓ N =
      sInf {m : ℕ | ∃ A : Finset ℕ, (∀ a ∈ A, 0 < a) ∧ A.card = N ∧
        Finset.maxKLSumFreeCard k ℓ A = m} := by rfl

private theorem nonempty_minMaxKLSumFreeCard_set (k ℓ N : ℕ) :
    {m : ℕ | ∃ A : Finset ℕ, (∀ a ∈ A, 0 < a) ∧ A.card = N ∧
      Finset.maxKLSumFreeCard k ℓ A = m}.Nonempty :=
  ⟨Finset.maxKLSumFreeCard k ℓ (Finset.Icc 1 N), Finset.Icc 1 N,
    fun _ ha ↦ (Finset.mem_Icc.mp ha).1, by simp, rfl⟩

/-- Greatest lower bound rule for `Nat.minMaxKLSumFreeCard`. -/
theorem le_minMaxKLSumFreeCard {k ℓ N m : ℕ}
    (h : ∀ A : Finset ℕ, (∀ a ∈ A, 0 < a) → A.card = N → m ≤ Finset.maxKLSumFreeCard k ℓ A) :
    m ≤ minMaxKLSumFreeCard k ℓ N := by
  rw [minMaxKLSumFreeCard_def]; refine le_csInf (nonempty_minMaxKLSumFreeCard_set k ℓ N) ?_
  rintro _ ⟨A, hp, hc, rfl⟩; exact h A hp hc

/-- Upper bound on `Nat.minMaxKLSumFreeCard` from any `N`-element set of positive integers. -/
theorem minMaxKLSumFreeCard_le {k ℓ N : ℕ} {A : Finset ℕ}
    (hpos : ∀ a ∈ A, 0 < a) (hcard : A.card = N) :
    minMaxKLSumFreeCard k ℓ N ≤ Finset.maxKLSumFreeCard k ℓ A :=
  Nat.sInf_le ⟨A, hpos, hcard, rfl⟩

/-- `Nat.minMaxKLSumFreeCard k ℓ N` is at most `N`. -/
theorem minMaxKLSumFreeCard_le_self (k ℓ N : ℕ) : minMaxKLSumFreeCard k ℓ N ≤ N :=
  (minMaxKLSumFreeCard_le (A := Finset.Icc 1 N) (fun _ ha ↦ (Finset.mem_Icc.mp ha).1)
    (by simp)).trans ((Finset.maxKLSumFreeCard_le_card k ℓ _).trans (by simp))

/-- Attainment of the maximum of `x ↦ ∑ n ∈ A, (𝟙_Ω (n • x) - c)` on `UnitAddCircle`. -/
theorem exists_isGreatest_sum_indicator (A : Finset ℕ) (Ω : Set UnitAddCircle) (c : ℝ) :
    ∃ x₀ : UnitAddCircle,
      IsGreatest
        (Set.range (fun x : UnitAddCircle ↦
          ∑ n ∈ A, (Ω.indicator (fun _ ↦ (1 : ℝ)) ((n : ℕ) • x) - c)))
        (∑ n ∈ A, (Ω.indicator (fun _ ↦ (1 : ℝ)) ((n : ℕ) • x₀) - c)) := by
  classical
  let g : UnitAddCircle → ℝ :=
    fun x ↦ ∑ n ∈ A, (Ω.indicator (fun _ ↦ (1 : ℝ)) ((n : ℕ) • x) - c)
  have hsub : Set.range g ⊆
      ((Finset.range (A.card + 1)).image (fun m : ℕ ↦ (m : ℝ) - A.card * c) : Set ℝ) := by
    rintro _ ⟨x, rfl⟩
    simp only [Finset.coe_image, Finset.coe_range, Set.mem_image, Set.mem_Iio]
    refine ⟨(A.filter fun n ↦ (n : ℕ) • x ∈ Ω).card,
      Nat.lt_succ_of_le (Finset.card_filter_le A _), ?_⟩
    dsimp only [g]; rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, Finset.card_filter,
      Nat.cast_sum]
    congr 1; refine Finset.sum_congr rfl fun n _ ↦ ?_
    by_cases h : (n : ℕ) • x ∈ Ω <;> simp [Set.indicator, h]
  have hfin : (Set.range g).Finite := (Finset.finite_toSet _).subset hsub
  have hne : hfin.toFinset.Nonempty := hfin.toFinset_nonempty.mpr ⟨g 0, 0, rfl⟩
  obtain ⟨x₀, hx₀⟩ := hfin.mem_toFinset.mp (Finset.max'_mem hfin.toFinset hne)
  refine ⟨x₀, ⟨x₀, rfl⟩, fun y hy ↦ ?_⟩
  have hle : y ≤ hfin.toFinset.max' hne := Finset.le_max' _ y (hfin.mem_toFinset.mpr hy)
  change y ≤ g x₀; linarith

end Nat

/-! ### 3. Open arcs on `UnitAddCircle` and positive dilation Haar invariance -/

namespace AddCircle

/-- The open arc `(a, b) mod 1` in `UnitAddCircle = ℝ ⧸ ℤ`. -/
def openArc (a b : ℝ) : Set UnitAddCircle := ((↑) : ℝ → UnitAddCircle) '' Set.Ioo a b

/-- Definitional formula for `AddCircle.openArc`. -/
theorem openArc_def (a b : ℝ) : openArc a b = ((↑) : ℝ → UnitAddCircle) '' Set.Ioo a b := by rfl

/-- Membership characterization for `openArc a b` when `0 ≤ a` and `b ≤ 1`. -/
theorem mem_openArc_iff {a b x : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) :
    ((x : ℝ) : UnitAddCircle) ∈ openArc a b ↔ Int.fract x ∈ Set.Ioo a b := by
  rw [openArc_def]
  refine ⟨fun ⟨y, ⟨hay, hyb⟩, hyx⟩ ↦ ?_, fun hfx ↦ ⟨Int.fract x, hfx, AddCircle.coe_fract x⟩⟩
  have hyIco : y ∈ Set.Ico (0 : ℝ) (0 + 1) := ⟨le_trans ha hay.le, by linarith⟩
  have hfIco : Int.fract x ∈ Set.Ico (0 : ℝ) (0 + 1) :=
    ⟨Int.fract_nonneg x, by linarith [Int.fract_lt_one x]⟩
  have heq : ((y : ℝ) : UnitAddCircle) = ((Int.fract x : ℝ) : UnitAddCircle) := by
    rw [hyx, AddCircle.coe_fract]
  exact ((AddCircle.coe_eq_coe_iff_of_mem_Ico hyIco hfIco).mp heq) ▸ ⟨hay, hyb⟩

/-- Every open arc `openArc a b` is open in `UnitAddCircle`. -/
theorem isOpen_openArc (a b : ℝ) : IsOpen (openArc a b) := by
  rw [openArc_def]; exact QuotientAddGroup.isOpenMap_coe _ isOpen_Ioo

/-- Every open arc `openArc a b` is measurable in `UnitAddCircle`. -/
theorem measurableSet_openArc (a b : ℝ) : MeasurableSet (openArc a b) :=
  (isOpen_openArc a b).measurableSet

private theorem volume_eq_haarAddCircle :
    (MeasureTheory.volume : MeasureTheory.Measure UnitAddCircle) = AddCircle.haarAddCircle := by
  rw [AddCircle.volume_eq_smul_haarAddCircle]; simp

/-- The Haar measure of `openArc a b` is `ENNReal.ofReal (b - a)` for `0 ≤ a ≤ b ≤ 1`. -/
theorem haarAddCircle_openArc {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    AddCircle.haarAddCircle (openArc a b) = ENNReal.ofReal (b - a) := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp [openArc_def]
  · rw [← volume_eq_haarAddCircle]
    have hmp := UnitAddCircle.measurePreserving_mk 0
    have hpre : ((↑) : ℝ → UnitAddCircle) ⁻¹' openArc a b ∩ Set.Ioc 0 (0 + 1) = Set.Ioo a b := by
      ext x; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Ioc, zero_add,
        mem_openArc_iff ha hb, Set.mem_Ioo]
      refine ⟨fun ⟨⟨hax, hxb⟩, hx0, hx1⟩ ↦ ?_, fun ⟨hax, hxb⟩ ↦ ?_⟩
      · by_cases hx_lt : x < 1
        · rw [Int.fract_eq_self.mpr ⟨hx0.le, hx_lt⟩] at hax hxb; exact ⟨hax, hxb⟩
        · rw [le_antisymm hx1 (not_lt.mp hx_lt), Int.fract_one] at hax; linarith
      · have hx0 : 0 < x := lt_of_le_of_lt ha hax; have hx1 : x < 1 := lt_of_lt_of_le hxb hb
        rw [Int.fract_eq_self.mpr ⟨hx0.le, hx1⟩]; exact ⟨⟨hax, hxb⟩, hx0, hx1.le⟩
    rw [← hmp.measure_preimage (measurableSet_openArc a b).nullMeasurableSet,
      MeasureTheory.Measure.restrict_apply (AddCircle.measurable_mk' (measurableSet_openArc a b)),
      hpre, Real.volume_Ioo]

/-- The Haar integral of the indicator of `openArc a b` is `b - a` for `0 ≤ a ≤ b ≤ 1`. -/
theorem integral_indicator_openArc {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    ∫ x : UnitAddCircle, (openArc a b).indicator (fun _ ↦ (1 : ℝ)) x ∂AddCircle.haarAddCircle =
      b - a := by
  rw [show (fun x : UnitAddCircle ↦ (openArc a b).indicator (fun _ ↦ (1 : ℝ)) x) =
      (openArc a b).indicator 1 from rfl,
    MeasureTheory.integral_indicator_one (measurableSet_openArc a b),
    MeasureTheory.Measure.real_def, haarAddCircle_openArc ha hab hb,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hab)]

/-- Haar integral invariance under positive integer dilations on `AddCircle T`. -/
theorem integral_comp_nsmul_haarAddCircle {T : ℝ} [hT : Fact (0 < T)] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ} (hn : 1 ≤ n) (f : AddCircle T → E) :
    ∫ x : AddCircle T, f (n • x) ∂AddCircle.haarAddCircle =
      ∫ x : AddCircle T, f x ∂AddCircle.haarAddCircle := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hn
  rw [AddCircle.integral_haarAddCircle, AddCircle.integral_haarAddCircle]
  congr 1
  rw [← AddCircle.intervalIntegral_preimage T 0 f]
  have hcomp : ∫ t : AddCircle T, f (n • t) =
      ∫ t in (0 : ℝ)..(0 + T), f (((n : ℝ) * t : ℝ) : AddCircle T) := by
    rw [← AddCircle.intervalIntegral_preimage T 0 (fun t : AddCircle T ↦ f (n • t))]
    congr 1 with t; rw [← QuotientAddGroup.mk_nsmul, nsmul_eq_mul]
  rw [hcomp, zero_add, intervalIntegral.integral_comp_mul_left (fun u : ℝ ↦ f (u : AddCircle T))
    hn_pos.ne', mul_zero]
  have hper : Function.Periodic (fun u : ℝ ↦ f (u : AddCircle T)) T := by
    intro u; simp only [AddCircle.coe_add_period]
  by_cases hi : IntervalIntegrable (fun u : ℝ ↦ f (u : AddCircle T)) MeasureTheory.volume 0 T
  · have hi_k : ∀ k < n, IntervalIntegrable (fun u : ℝ ↦ f (u : AddCircle T))
        MeasureTheory.volume ((k : ℝ) * T) (((k + 1 : ℕ) : ℝ) * T) := fun k _ ↦
      hper.intervalIntegrable hT.out.ne' (t := 0) (by simpa using hi) _ _
    have hsum := intervalIntegral.sum_integral_adjacent_intervals hi_k
    simp only [Nat.cast_zero, zero_mul] at hsum
    have hblock : ∀ k ∈ Finset.range n,
        ∫ u in ((k : ℝ) * T)..(((k + 1 : ℕ) : ℝ) * T), f (u : AddCircle T) =
          ∫ u in (0 : ℝ)..T, f (u : AddCircle T) := fun k _ ↦ by
      have hsub := intervalIntegral.integral_comp_add_right
        (fun u : ℝ ↦ f (u : AddCircle T)) ((k : ℝ) * T) (a := 0) (b := T)
      have hfun : (fun u : ℝ ↦ f (((u + (k : ℝ) * T : ℝ) : AddCircle T))) =
          fun u : ℝ ↦ f (u : AddCircle T) := funext fun u ↦ (hper.nat_mul k) u
      rw [hfun, zero_add, add_comm T ((k : ℝ) * T),
        show (k : ℝ) * T + T = ((k + 1 : ℕ) : ℝ) * T by push_cast; ring] at hsub
      exact hsub.symm
    rw [← hsum, Finset.sum_congr rfl hblock, Finset.sum_const, Finset.card_range,
      ← Nat.cast_smul_eq_nsmul ℝ, inv_smul_smul₀ hn_pos.ne']
  · have hni : ¬ IntervalIntegrable (fun u : ℝ ↦ f (u : AddCircle T))
        MeasureTheory.volume 0 ((n : ℝ) * T) := by
      intro hbig
      have hT_le : T ≤ (n : ℝ) * T :=
        le_mul_of_one_le_left hT.out.le (by exact_mod_cast hn)
      exact hi (hbig.mono_set (Set.uIcc_subset_uIcc_left
        (Set.mem_uIcc.mpr (Or.inl ⟨hT.out.le, hT_le⟩))))
    rw [intervalIntegral.integral_undef hi, intervalIntegral.integral_undef hni, smul_zero]

/-- Positive integer multiplication `x ↦ n • x` (`1 ≤ n`) preserves `AddCircle.haarAddCircle`. -/
theorem measurePreserving_nsmul_haarAddCircle {T : ℝ} [hT : Fact (0 < T)] {n : ℕ} (hn : 1 ≤ n) :
    MeasureTheory.MeasurePreserving (fun x : AddCircle T ↦ n • x)
      AddCircle.haarAddCircle AddCircle.haarAddCircle := by
  refine ⟨(continuous_nsmul n).measurable, ?_⟩
  ext s hs
  have hint := integral_comp_nsmul_haarAddCircle (T := T) hn
    (fun x : AddCircle T ↦ s.indicator (fun _ ↦ (1 : ℝ)) x)
  have hind : (fun x : AddCircle T ↦ s.indicator (fun _ ↦ (1 : ℝ)) (n • x)) =
      ((fun x : AddCircle T ↦ n • x) ⁻¹' s).indicator 1 := rfl
  rw [hind, show (fun x : AddCircle T ↦ s.indicator (fun _ ↦ (1 : ℝ)) x) = s.indicator 1 from rfl,
    MeasureTheory.integral_indicator_one ((continuous_nsmul n).measurable hs),
    MeasureTheory.integral_indicator_one hs,
    MeasureTheory.Measure.real_def, MeasureTheory.Measure.real_def] at hint
  rw [MeasureTheory.Measure.map_apply (continuous_nsmul n).measurable hs]
  exact (ENNReal.toReal_eq_toReal_iff' (MeasureTheory.measure_ne_top _ _)
    (MeasureTheory.measure_ne_top _ _)).mp hint

/-- The standard sum-free open arc `(1/3, 2/3) ⊆ ℝ/ℤ`. -/
noncomputable def sumFreeArc : Set UnitAddCircle := openArc (1 / 3) (2 / 3)

/-- Definitional formula for `AddCircle.sumFreeArc`. -/
theorem sumFreeArc_def : sumFreeArc = openArc (1 / 3) (2 / 3) := by rfl

private theorem coe_eq_coe_iff_exists_int (x y : ℝ) :
    ((x : ℝ) : UnitAddCircle) = ((y : ℝ) : UnitAddCircle) ↔ ∃ m : ℤ, x - y = m := by
  rw [QuotientAddGroup.eq, AddSubgroup.mem_zmultiples_iff]
  constructor
  · rintro ⟨m, hm⟩; rw [zsmul_eq_mul, mul_one] at hm
    exact ⟨-m, by rw [Int.cast_neg, hm]; ring⟩
  · rintro ⟨m, hm⟩; refine ⟨-m, ?_⟩
    rw [zsmul_eq_mul, mul_one, Int.cast_neg, ← hm]; ring

/-- The open arc `(1/3, 2/3)` in `UnitAddCircle` is sum-free. -/
theorem isSumFree_sumFreeArc : Set.IsSumFree sumFreeArc := by
  rw [sumFreeArc_def, openArc_def]
  rintro x ⟨u, ⟨hu1, hu2⟩, rfl⟩ y ⟨v, ⟨hv1, hv2⟩, rfl⟩ ⟨w, ⟨hw1, hw2⟩, hxy⟩
  have heq : ((u + v : ℝ) : UnitAddCircle) = ((w : ℝ) : UnitAddCircle) := by
    rw [QuotientAddGroup.mk_add]; exact hxy.symm
  obtain ⟨m, hm⟩ := (coe_eq_coe_iff_exists_int (u + v) w).mp heq
  have hm_gt : (0 : ℤ) < m := by exact_mod_cast (by linarith : (0 : ℝ) < m)
  have hm_lt : m < (1 : ℤ) := by exact_mod_cast (by linarith : (m : ℝ) < 1)
  omega

/-- The open arc `(1/3, 2/3)` in `UnitAddCircle` is `(2, 1)`-sum-free. -/
theorem isKLFree_two_one_sumFreeArc : Set.IsKLFree 2 1 sumFreeArc :=
  Set.isKLFree_two_one_iff_isSumFree.mpr isSumFree_sumFreeArc

/-- The canonical `(k, ℓ)`-sum-free open arc
`(k / ((ℓ - k)(k + ℓ)), ℓ / ((ℓ - k)(k + ℓ))) ⊆ ℝ/ℤ` for `0 < k < ℓ`, of Haar measure
`1 / (k + ℓ)`. -/
noncomputable def klSumFreeArc (k ℓ : ℕ) : Set UnitAddCircle :=
  openArc ((k : ℝ) / (((ℓ - k : ℕ) : ℝ) * ((k + ℓ : ℕ) : ℝ)))
    ((ℓ : ℝ) / (((ℓ - k : ℕ) : ℝ) * ((k + ℓ : ℕ) : ℝ)))

/-- Definitional formula for `AddCircle.klSumFreeArc`. -/
theorem klSumFreeArc_def (k ℓ : ℕ) :
    klSumFreeArc k ℓ = openArc ((k : ℝ) / (((ℓ - k : ℕ) : ℝ) * ((k + ℓ : ℕ) : ℝ)))
      ((ℓ : ℝ) / (((ℓ - k : ℕ) : ℝ) * ((k + ℓ : ℕ) : ℝ))) := by rfl

/-- For `0 < k < ℓ`, `klSumFreeArc k ℓ` is `(k, ℓ)`-sum-free. -/
theorem isKLFree_klSumFreeArc {k ℓ : ℕ} (hk : 0 < k) (hkℓ : k < ℓ) :
    Set.IsKLFree k ℓ (klSumFreeArc k ℓ) := by
  rw [Set.isKLFree_iff_forall, klSumFreeArc_def, openArc_def]
  intro x y hx hy hsum
  choose u hu hux using hx; choose v hv hvy using hy
  let d : ℝ := ((ℓ - k : ℕ) : ℝ) * ((k + ℓ : ℕ) : ℝ)
  have hlk_ne : (ℓ : ℝ) - k ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hkℓ.ne')
  have hkl_ne : (k : ℝ) + ℓ ≠ 0 := by positivity
  let a : ℝ := (k : ℝ) / d; let b : ℝ := (ℓ : ℝ) / d
  have ha_u : ∀ i : Fin k, u i ∈ Set.Ioo a b := hu
  have hb_v : ∀ j : Fin ℓ, v j ∈ Set.Ioo a b := hv
  have hsum_coe : (((∑ j : Fin ℓ, v j) : ℝ) : UnitAddCircle) =
      (((∑ i : Fin k, u i) : ℝ) : UnitAddCircle) := by
    rw [QuotientAddGroup.mk_sum, QuotientAddGroup.mk_sum]; simpa only [hux, hvy] using hsum.symm
  obtain ⟨m, hm⟩ := (coe_eq_coe_iff_exists_int (∑ j : Fin ℓ, v j) (∑ i : Fin k, u i)).mp hsum_coe
  have hk_ne : (Finset.univ : Finset (Fin k)).Nonempty :=
    ⟨⟨0, hk⟩, Finset.mem_univ _⟩
  have hℓ_ne : (Finset.univ : Finset (Fin ℓ)).Nonempty :=
    ⟨⟨0, lt_trans hk hkℓ⟩, Finset.mem_univ _⟩
  have hu_lo : (k : ℝ) * a < ∑ i : Fin k, u i := by
    simpa [Finset.sum_const, nsmul_eq_mul] using
      Finset.sum_lt_sum_of_nonempty hk_ne fun i _ ↦ (ha_u i).1
  have hu_hi : ∑ i : Fin k, u i < (k : ℝ) * b := by
    simpa [Finset.sum_const, nsmul_eq_mul] using
      Finset.sum_lt_sum_of_nonempty hk_ne fun i _ ↦ (ha_u i).2
  have hv_lo : (ℓ : ℝ) * a < ∑ j : Fin ℓ, v j := by
    simpa [Finset.sum_const, nsmul_eq_mul] using
      Finset.sum_lt_sum_of_nonempty hℓ_ne fun j _ ↦ (hb_v j).1
  have hv_hi : ∑ j : Fin ℓ, v j < (ℓ : ℝ) * b := by
    simpa [Finset.sum_const, nsmul_eq_mul] using
      Finset.sum_lt_sum_of_nonempty hℓ_ne fun j _ ↦ (hb_v j).2
  have hdiff_lo : (ℓ : ℝ) * a - (k : ℝ) * b = 0 := by
    simp only [a, b, d, Nat.cast_sub hkℓ.le, Nat.cast_add]; field_simp [hlk_ne, hkl_ne]; ring
  have hdiff_hi : (ℓ : ℝ) * b - (k : ℝ) * a = 1 := by
    simp only [a, b, d, Nat.cast_sub hkℓ.le, Nat.cast_add]; field_simp [hlk_ne, hkl_ne]; ring
  have hm_gt : (0 : ℤ) < m := by exact_mod_cast (by linarith : (0 : ℝ) < m)
  have hm_lt : m < (1 : ℤ) := by exact_mod_cast (by linarith : (m : ℝ) < 1)
  omega

/-- For `0 < k < ℓ`, the Haar measure of `klSumFreeArc k ℓ` is `ENNReal.ofReal (1 / (k + ℓ))`. -/
theorem haarAddCircle_klSumFreeArc {k ℓ : ℕ} (hk : 0 < k) (hkℓ : k < ℓ) :
    AddCircle.haarAddCircle (klSumFreeArc k ℓ) = ENNReal.ofReal (1 / ((k + ℓ : ℕ) : ℝ)) := by
  let d : ℝ := ((ℓ - k : ℕ) : ℝ) * ((k + ℓ : ℕ) : ℝ)
  have hlk_ne : (ℓ : ℝ) - k ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hkℓ.ne')
  have hkl_ne : (k : ℝ) + ℓ ≠ 0 := by positivity
  have h1 : (1 : ℝ) ≤ ((ℓ - k : ℕ) : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt hkℓ
  have h2 : (0 : ℝ) < ((k + ℓ : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < k + ℓ)
  have hd_pos : 0 < d := mul_pos (by linarith) h2
  have ha : 0 ≤ (k : ℝ) / d := div_nonneg (Nat.cast_nonneg k) hd_pos.le
  have hab : (k : ℝ) / d ≤ (ℓ : ℝ) / d :=
    div_le_div_of_nonneg_right (by exact_mod_cast hkℓ.le) hd_pos.le
  have hb : (ℓ : ℝ) / d ≤ 1 := by
    rw [div_le_one hd_pos]
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hkl_le : (ℓ : ℝ) ≤ ((k + ℓ : ℕ) : ℝ) := by push_cast; linarith
    nlinarith
  have hlen : (ℓ : ℝ) / d - (k : ℝ) / d = 1 / ((k + ℓ : ℕ) : ℝ) := by
    simp only [d, Nat.cast_sub hkℓ.le, Nat.cast_add]; field_simp [hlk_ne, hkl_ne]
  rw [klSumFreeArc_def, haarAddCircle_openArc ha hab hb, hlen]

end AddCircle

/-! ### 4. Erdős probabilistic lower bound and canonical open conjectures -/

namespace Nat

private theorem integrable_indicator_klSumFreeArc_nsmul (k ℓ n : ℕ) :
    MeasureTheory.Integrable
      (fun x : UnitAddCircle ↦
        (AddCircle.klSumFreeArc k ℓ).indicator (fun _ ↦ (1 : ℝ)) (n • x))
      AddCircle.haarAddCircle := by
  have hmeas : MeasurableSet (AddCircle.klSumFreeArc k ℓ) := by
    rw [AddCircle.klSumFreeArc_def]; exact AddCircle.measurableSet_openArc _ _
  change MeasureTheory.Integrable
    (((fun x : UnitAddCircle ↦ n • x) ⁻¹' AddCircle.klSumFreeArc k ℓ).indicator (fun _ ↦ (1 : ℝ)))
    AddCircle.haarAddCircle
  exact (MeasureTheory.integrable_const (1 : ℝ)).indicator ((continuous_nsmul n).measurable hmeas)

private theorem integral_indicator_arc_smul_eq {k ℓ : ℕ} (hk : 0 < k) (hkℓ : k < ℓ)
    (A : Finset ℕ) (hpos : ∀ a ∈ A, 0 < a) :
    ∫ x : UnitAddCircle,
      ∑ n ∈ A, (AddCircle.klSumFreeArc k ℓ).indicator (fun _ ↦ (1 : ℝ)) (n • x)
        ∂AddCircle.haarAddCircle = (A.card : ℝ) / ((k + ℓ : ℕ) : ℝ) := by
  have hmeas : MeasurableSet (AddCircle.klSumFreeArc k ℓ) := by
    rw [AddCircle.klSumFreeArc_def]; exact AddCircle.measurableSet_openArc _ _
  have hint_n : ∀ n ∈ A, MeasureTheory.Integrable
      (fun x : UnitAddCircle ↦
        (AddCircle.klSumFreeArc k ℓ).indicator (fun _ ↦ (1 : ℝ)) (n • x))
      AddCircle.haarAddCircle := fun n _ ↦
    integrable_indicator_klSumFreeArc_nsmul k ℓ n
  have hint_const : ∀ n ∈ A,
      ∫ x : UnitAddCircle,
        (AddCircle.klSumFreeArc k ℓ).indicator (fun _ ↦ (1 : ℝ)) (n • x)
          ∂AddCircle.haarAddCircle = 1 / ((k + ℓ : ℕ) : ℝ) := fun n hn ↦ by
    rw [AddCircle.integral_comp_nsmul_haarAddCircle (T := (1 : ℝ)) (hpos n hn)
      (fun y : UnitAddCircle ↦ (AddCircle.klSumFreeArc k ℓ).indicator (fun _ ↦ (1 : ℝ)) y),
      show (fun y : UnitAddCircle ↦ (AddCircle.klSumFreeArc k ℓ).indicator (fun _ ↦ (1 : ℝ)) y) =
        (AddCircle.klSumFreeArc k ℓ).indicator 1 from rfl,
      MeasureTheory.integral_indicator_one hmeas,
      MeasureTheory.Measure.real_def, AddCircle.haarAddCircle_klSumFreeArc hk hkℓ,
      ENNReal.toReal_ofReal (by positivity)]
  rw [MeasureTheory.integral_finsetSum A hint_n, Finset.sum_congr rfl hint_const,
    Finset.sum_const, nsmul_eq_mul]
  ring

/-- **Erdős's probabilistic lower bound for `(k, ℓ)`-sum-free sets**: for `0 < k < ℓ` and any
`N : ℕ`, `N / (k + ℓ) ≤ ℳ_{(k, ℓ)}(N)`. -/
theorem erdos_minMaxKLSumFreeCard_lower {k ℓ : ℕ} (hk : 0 < k) (hkℓ : k < ℓ) (N : ℕ) :
    (N : ℝ) / ((k + ℓ : ℕ) : ℝ) ≤ (minMaxKLSumFreeCard k ℓ N : ℝ) := by
  have hmem : minMaxKLSumFreeCard k ℓ N ∈
      {m : ℕ | ∃ A : Finset ℕ, (∀ a ∈ A, 0 < a) ∧ A.card = N ∧
        Finset.maxKLSumFreeCard k ℓ A = m} :=
    Nat.sInf_mem (nonempty_minMaxKLSumFreeCard_set k ℓ N)
  obtain ⟨A, hpos, hcard, hA⟩ := hmem
  rw [← hA]
  let g : UnitAddCircle → ℝ := fun x ↦
    ∑ n ∈ A, (AddCircle.klSumFreeArc k ℓ).indicator (fun _ ↦ (1 : ℝ)) (n • x)
  have hint_g : ∫ x : UnitAddCircle, g x ∂AddCircle.haarAddCircle =
      (N : ℝ) / ((k + ℓ : ℕ) : ℝ) := by
    rw [← hcard]; exact integral_indicator_arc_smul_eq hk hkℓ A hpos
  have hle_proj : ∀ x : UnitAddCircle, g x ≤ (Finset.maxKLSumFreeCard k ℓ A : ℝ) :=
    fun x ↦ AddCircle.sum_indicator_le_maxKLSumFreeCard A
      (AddCircle.isKLFree_klSumFreeArc hk hkℓ) x
  have hg_int : MeasureTheory.Integrable g AddCircle.haarAddCircle :=
    MeasureTheory.integrable_finsetSum A fun n _ ↦
      integrable_indicator_klSumFreeArc_nsmul k ℓ n
  have hmono := MeasureTheory.integral_mono hg_int
    (MeasureTheory.integrable_const (Finset.maxKLSumFreeCard k ℓ A : ℝ)) hle_proj
  simp only [hint_g, MeasureTheory.integral_const, MeasureTheory.probReal_univ, one_smul] at hmono
  exact hmono

/-- **Erdős's lower bound for sum-free sets**: `(N : ℝ) / 3 ≤ (minMaxKLSumFreeCard 2 1 N : ℝ)`. -/
theorem erdos_minMaxSumFreeCard_lower (N : ℕ) :
    (N : ℝ) / 3 ≤ (minMaxKLSumFreeCard 2 1 N : ℝ) := by
  have hmax (A : Finset ℕ) :
      Finset.maxKLSumFreeCard 1 2 A = Finset.maxKLSumFreeCard 2 1 A := by
    simp only [Finset.maxKLSumFreeCard_def]
    congr 1; apply Finset.filter_congr; intro X _; exact Finset.isKLFree_comm
  have h12 : minMaxKLSumFreeCard 1 2 N = minMaxKLSumFreeCard 2 1 N := by
    simp only [minMaxKLSumFreeCard_def, hmax]
  rw [← h12]
  simpa only [show ((1 + 2 : ℕ) : ℝ) = 3 by norm_num] using
    erdos_minMaxKLSumFreeCard_lower (k := 1) (ℓ := 2) (by omega) (by omega) N

/-- Lower-bound conjecture for `ℳ_{(2, 1)}(N)`: there exists a function `ω(N) → ∞` such that
`ℳ_{(2, 1)}(N) ≥ N/3 + ω(N)`. -/
def SumFreeLowerBoundConjecture : Prop :=
  ∃ ω : ℕ → ℝ, Filter.Tendsto ω Filter.atTop Filter.atTop ∧
    ∀ N : ℕ, (N : ℝ) / 3 + ω N ≤ (minMaxKLSumFreeCard 2 1 N : ℝ)

/-- Definitional formula for `Nat.SumFreeLowerBoundConjecture`. -/
theorem sumFreeLowerBoundConjecture_def :
    SumFreeLowerBoundConjecture =
      (∃ ω : ℕ → ℝ, Filter.Tendsto ω Filter.atTop Filter.atTop ∧
        ∀ N : ℕ, (N : ℝ) / 3 + ω N ≤ (minMaxKLSumFreeCard 2 1 N : ℝ)) := by rfl

/-- Torus discrepancy conjecture for maximal sum-free subsets of `UnitAddCircle`. -/
def SumFreeTorusDiscrepancyConjecture : Prop :=
  ∃ ω : ℕ → ℝ, Filter.Tendsto ω Filter.atTop Filter.atTop ∧
    ∀ (N : ℕ) (A : Finset ℕ), (∀ a ∈ A, 0 < a) → A.card = N →
      ∃ Ω : Set UnitAddCircle, Set.IsMaximalSumFree Ω ∧
        ∃ x : UnitAddCircle,
          ω N ≤ ∑ n ∈ A, (Ω.indicator (fun _ ↦ (1 : ℝ)) ((n : ℕ) • x) - 1 / 3)

/-- Definitional formula for `Nat.SumFreeTorusDiscrepancyConjecture`. -/
theorem sumFreeTorusDiscrepancyConjecture_def :
    SumFreeTorusDiscrepancyConjecture =
      (∃ ω : ℕ → ℝ, Filter.Tendsto ω Filter.atTop Filter.atTop ∧
        ∀ (N : ℕ) (A : Finset ℕ), (∀ a ∈ A, 0 < a) → A.card = N →
          ∃ Ω : Set UnitAddCircle, Set.IsMaximalSumFree Ω ∧
            ∃ x : UnitAddCircle,
              ω N ≤ ∑ n ∈ A, (Ω.indicator (fun _ ↦ (1 : ℝ)) ((n : ℕ) • x) - 1 / 3)) := by rfl

/-- Torus discrepancy conjecture for maximal `(k, ℓ)`-sum-free subsets of `UnitAddCircle`
(`0 < k < ℓ`). -/
def KLSumFreeTorusDiscrepancyConjecture (k ℓ : ℕ) : Prop :=
  0 < k → k < ℓ →
    ∃ ω : ℕ → ℝ, Filter.Tendsto ω Filter.atTop Filter.atTop ∧
      ∀ (N : ℕ) (A : Finset ℕ), (∀ a ∈ A, 0 < a) → A.card = N →
        ∃ Ω : Set UnitAddCircle, Set.IsMaximalKLFree k ℓ Ω ∧
          ∃ x : UnitAddCircle,
            ω N ≤ ∑ n ∈ A,
              (Ω.indicator (fun _ ↦ (1 : ℝ)) ((n : ℕ) • x) - 1 / ((k + ℓ : ℕ) : ℝ))

/-- Definitional formula for `Nat.KLSumFreeTorusDiscrepancyConjecture`. -/
theorem klSumFreeTorusDiscrepancyConjecture_def (k ℓ : ℕ) :
    KLSumFreeTorusDiscrepancyConjecture k ℓ =
      (0 < k → k < ℓ →
        ∃ ω : ℕ → ℝ, Filter.Tendsto ω Filter.atTop Filter.atTop ∧
          ∀ (N : ℕ) (A : Finset ℕ), (∀ a ∈ A, 0 < a) → A.card = N →
            ∃ Ω : Set UnitAddCircle, Set.IsMaximalKLFree k ℓ Ω ∧
              ∃ x : UnitAddCircle,
                ω N ≤ ∑ n ∈ A,
                  (Ω.indicator (fun _ ↦ (1 : ℝ)) ((n : ℕ) • x) -
                    1 / ((k + ℓ : ℕ) : ℝ))) := by rfl

/-- `SumFreeTorusDiscrepancyConjecture` implies `SumFreeLowerBoundConjecture`. -/
theorem sumFreeTorusDiscrepancyConjecture_imp_sumFreeLowerBoundConjecture :
    SumFreeTorusDiscrepancyConjecture → SumFreeLowerBoundConjecture := by
  rintro ⟨ω, hω, hconj⟩; refine ⟨ω, hω, fun N ↦ ?_⟩
  obtain ⟨A, hpos, hcard, hA⟩ := Nat.sInf_mem (nonempty_minMaxKLSumFreeCard_set 2 1 N)
  obtain ⟨Ω, hΩmax, x, hx⟩ := hconj N A hpos hcard
  have hproj := AddCircle.sum_indicator_le_maxKLSumFreeCard A
    (Set.isKLFree_two_one_iff_isSumFree.mpr hΩmax.isSumFree) x
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hcard] at hx
  rw [minMaxKLSumFreeCard_def, ← hA]; linarith

/-- For `0 < k < ℓ`, `KLSumFreeTorusDiscrepancyConjecture k ℓ` implies the lower bound
`ℳ_{(k, ℓ)}(N) ≥ N / (k + ℓ) + ω(N)` with `ω(N) → ∞`. -/
theorem klSumFreeTorusDiscrepancyConjecture_imp_lowerBound {k ℓ : ℕ} (hk : 0 < k) (hkℓ : k < ℓ) :
    KLSumFreeTorusDiscrepancyConjecture k ℓ →
      ∃ ω : ℕ → ℝ, Filter.Tendsto ω Filter.atTop Filter.atTop ∧
        ∀ N : ℕ, (N : ℝ) / ((k + ℓ : ℕ) : ℝ) + ω N ≤ (minMaxKLSumFreeCard k ℓ N : ℝ) := by
  intro h; obtain ⟨ω, hω, hconj⟩ := h hk hkℓ
  refine ⟨ω, hω, fun N ↦ ?_⟩
  obtain ⟨A, hpos, hcard, hA⟩ := Nat.sInf_mem (nonempty_minMaxKLSumFreeCard_set k ℓ N)
  obtain ⟨Ω, hΩmax, x, hx⟩ := hconj N A hpos hcard
  have hproj := AddCircle.sum_indicator_le_maxKLSumFreeCard A hΩmax.isKLFree x
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hcard, mul_one_div] at hx
  rw [minMaxKLSumFreeCard_def, ← hA]; linarith

end Nat
