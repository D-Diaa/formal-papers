module

public import PaperLib.Optimization.BigM.IntervalIndicator
public import PaperLib.Optimization.IntegerProgramming.Basic

import Mathlib.Analysis.Convex.Join

/-!
# Disjunctive Polyhedral Hulls and Tight Linear Formulations

Optimization infrastructure for Balas disjunctive convex hulls, perspective
extended formulations of half-space polyhedra, one-variable Fourier–Motzkin interval elimination,
and tight / tighter LP formulations over `ℝ`:

- One-variable Fourier–Motzkin interval elimination over linear orders: finite lower/upper sets
  (`exists_mem_interval_of_finset_iff`) and explicit $2 \times 2$ (`exists_between_pair_iff`) and
  $3 \times 3$ (`exists_between_triple_iff`) interval specializations.
- Binary disjunctive unions `Optimization.binaryDisjunction` and Balas convex joins
  `Optimization.balasJoin` in `E × ℝ`, Balas's disjunctive convex hull theorem
  (`Optimization.convexHull_binaryDisjunction_eq_balasJoin`), and direct/scaled decomposition
  characterizations (`Optimization.convexHull_binaryDisjunction_eq_of_decomp`,
  `Optimization.convexHull_binaryDisjunction_eq_of_scaled_decomp`).
- Balas perspective extended formulation `Optimization.balasPerspectiveSet` for matrix half-space
  polyhedra `A.halfspacePolyhedron b`, its convexity (`Optimization.convex_balasPerspectiveSet`),
  unconditional inclusion
  (`Optimization.convexHull_binaryDisjunction_halfspacePolyhedron_subset_balasPerspectiveSet`), and
  exact hull equality under nonemptiness and trivial recession cones
  (`Optimization.convexHull_binaryDisjunction_halfspacePolyhedron_eq_balasPerspectiveSet`).
- Tight and tighter LP formulations (`Optimization.IsTightFormulation`,
  `Optimization.IsTighterFormulation`): minimal convex relaxation, extreme-point inclusion,
  linear-bound invariance, and binary-slice recovery.
- Concrete nontrivial positive 1D/2D exactness and strict-tightening witnesses together with a
  recession-cone sharpness counterexample separating `convexHull` from `balasPerspectiveSet`.

## Main declarations

- **One-variable Fourier–Motzkin interval elimination**:
  `Optimization.exists_mem_interval_of_finset_iff`, `Optimization.exists_between_pair_iff`,
  `Optimization.exists_between_triple_iff`.
- **Binary disjunctive sets & Balas join**: `Optimization.binaryDisjunction`,
  `Optimization.binaryDisjunction_def`, `Optimization.mem_binaryDisjunction_iff`,
  `Optimization.fst_mem_of_mem_binaryDisjunction_zero`,
  `Optimization.fst_mem_of_mem_binaryDisjunction_one`,
  `Optimization.snd_isBinary_of_mem_binaryDisjunction`, `Optimization.balasJoin`,
  `Optimization.balasJoin_def`, `Optimization.mem_balasJoin_iff`, `Optimization.convex_balasJoin`,
  `Optimization.binaryDisjunction_subset_balasJoin`,
  `Optimization.convexHull_binaryDisjunction_eq_balasJoin`,
  `Optimization.convexHull_binaryDisjunction_eq_of_decomp`,
  `Optimization.convexHull_binaryDisjunction_eq_of_scaled_decomp`.
- **Balas perspective extended formulation**: `Optimization.balasPerspectiveSet`,
  `Optimization.balasPerspectiveSet_def`, `Optimization.mem_balasPerspectiveSet_iff`,
  `Optimization.convex_balasPerspectiveSet`,
  `Optimization.convexHull_binaryDisjunction_halfspacePolyhedron_subset_balasPerspectiveSet`,
  `Optimization.convexHull_binaryDisjunction_halfspacePolyhedron_eq_balasPerspectiveSet`.
- **Tight & tighter formulations**: `Optimization.IsTightFormulation`,
  `Optimization.isTightFormulation_def`, `Optimization.isTightFormulation_iff`,
  `Optimization.IsTighterFormulation`, `Optimization.isTighterFormulation_def`,
  `Optimization.isTighterFormulation_iff`, `Optimization.IsTightFormulation.subset`,
  `Optimization.IsTightFormulation.convex`, `Optimization.IsTightFormulation.subset_of_convex`,
  `Optimization.IsTightFormulation.isTighterFormulation_of_exists`,
  `Optimization.IsTightFormulation.extremePoints_subset`,
  `Optimization.IsTightFormulation.forall_linear_le_iff`,
  `Optimization.IsTightFormulation.forall_le_linear_iff`,
  `Optimization.IsTightFormulation.binary_slice_eq`.
- **Witnesses & sharpness**: `Optimization.balasClassic_tight_and_tighter_fin1`,
  `Optimization.balasSimplex_tight_and_tighter_fin2`,
  `Optimization.exists_between_triple_witnesses`,
  `Optimization.unboundedRay_balasPerspective_sharpness_fin1`.
-/

@[expose] public section

open scoped Matrix

namespace Optimization

/-! ### One-variable Fourier–Motzkin interval elimination -/

section IntervalElimination

/-- One-variable Fourier–Motzkin interval elimination over any linear order: for nonempty finite
sets `L` and `U`, there exists `t` satisfying `a ≤ t` for all `a ∈ L` and `t ≤ b` for all `b ∈ U`
if and only if `a ≤ b` for all `a ∈ L` and `b ∈ U`. -/
theorem exists_mem_interval_of_finset_iff {α : Type*} [LinearOrder α] {L U : Finset α}
    (hL : L.Nonempty) (hU : U.Nonempty) :
    (∃ t : α, (∀ a ∈ L, a ≤ t) ∧ (∀ b ∈ U, t ≤ b)) ↔ ∀ a ∈ L, ∀ b ∈ U, a ≤ b := by
  refine ⟨fun ⟨t, htL, htU⟩ a ha b hb ↦ (htL a ha).trans (htU b hb), fun h ↦ ?_⟩
  refine ⟨L.max' hL, fun a ha ↦ Finset.le_max' L a ha, fun b hb ↦ ?_⟩
  exact le_trans (h (L.max' hL) (Finset.max'_mem L hL) (U.min' hU) (Finset.min'_mem U hU))
    (Finset.min'_le U b hb)

/-- Explicit two-lower, two-upper Fourier–Motzkin interval elimination over any linear order. -/
theorem exists_between_pair_iff {α : Type*} [LinearOrder α] {l₁ l₂ u₁ u₂ : α} :
    (∃ t : α, l₁ ≤ t ∧ l₂ ≤ t ∧ t ≤ u₁ ∧ t ≤ u₂) ↔
      l₁ ≤ u₁ ∧ l₁ ≤ u₂ ∧ l₂ ≤ u₁ ∧ l₂ ≤ u₂ := by
  constructor
  · rintro ⟨t, hl₁, hl₂, hu₁, hu₂⟩
    exact ⟨hl₁.trans hu₁, hl₁.trans hu₂, hl₂.trans hu₁, hl₂.trans hu₂⟩
  · rintro ⟨h11, h12, h21, h22⟩
    exact ⟨max l₁ l₂, le_max_left _ _, le_max_right _ _, max_le h11 h21, max_le h12 h22⟩

/-- Explicit three-lower, three-upper Fourier–Motzkin interval elimination over any linear
order. -/
theorem exists_between_triple_iff {α : Type*} [LinearOrder α] {l₁ l₂ l₃ u₁ u₂ u₃ : α} :
    (∃ t : α, l₁ ≤ t ∧ l₂ ≤ t ∧ l₃ ≤ t ∧ t ≤ u₁ ∧ t ≤ u₂ ∧ t ≤ u₃) ↔
      (l₁ ≤ u₁ ∧ l₁ ≤ u₂ ∧ l₁ ≤ u₃) ∧
        (l₂ ≤ u₁ ∧ l₂ ≤ u₂ ∧ l₂ ≤ u₃) ∧
        (l₃ ≤ u₁ ∧ l₃ ≤ u₂ ∧ l₃ ≤ u₃) := by
  constructor
  · rintro ⟨t, hl₁, hl₂, hl₃, hu₁, hu₂, hu₃⟩
    exact ⟨⟨hl₁.trans hu₁, hl₁.trans hu₂, hl₁.trans hu₃⟩,
      ⟨hl₂.trans hu₁, hl₂.trans hu₂, hl₂.trans hu₃⟩,
      ⟨hl₃.trans hu₁, hl₃.trans hu₂, hl₃.trans hu₃⟩⟩
  · rintro ⟨⟨h11, h12, h13⟩, ⟨h21, h22, h23⟩, ⟨h31, h32, h33⟩⟩
    exact ⟨max l₁ (max l₂ l₃), le_max_left _ _,
      le_trans (le_max_left _ _) (le_max_right _ _),
      le_trans (le_max_right _ _) (le_max_right _ _),
      max_le h11 (max_le h21 h31), max_le h12 (max_le h22 h32), max_le h13 (max_le h23 h33)⟩

end IntervalElimination

/-! ### Binary disjunctive sets and Balas join -/

section BinaryDisjunction

variable {E : Type*}

/-- Binary disjunctive union `(P₀ × {0}) ∪ (P₁ × {1})` in `E × ℝ`. -/
def binaryDisjunction (P₀ P₁ : Set E) : Set (E × ℝ) :=
  (P₀ ×ˢ {(0 : ℝ)}) ∪ (P₁ ×ˢ {(1 : ℝ)})

/-- Definitional equality for `binaryDisjunction`. -/
lemma binaryDisjunction_def (P₀ P₁ : Set E) :
    binaryDisjunction P₀ P₁ = (P₀ ×ˢ {(0 : ℝ)}) ∪ (P₁ ×ˢ {(1 : ℝ)}) :=
  rfl

/-- Membership characterization of `binaryDisjunction`. -/
@[simp, grind =]
lemma mem_binaryDisjunction_iff {P₀ P₁ : Set E} {p : E × ℝ} :
    p ∈ binaryDisjunction P₀ P₁ ↔ (p.1 ∈ P₀ ∧ p.2 = 0) ∨ (p.1 ∈ P₁ ∧ p.2 = 1) :=
  Iff.rfl

/-- If `p ∈ binaryDisjunction P₀ P₁` and `p.2 = 0`, then `p.1 ∈ P₀`. -/
theorem fst_mem_of_mem_binaryDisjunction_zero {P₀ P₁ : Set E} {p : E × ℝ}
    (hp : p ∈ binaryDisjunction P₀ P₁) (hp0 : p.2 = 0) : p.1 ∈ P₀ := by
  rcases mem_binaryDisjunction_iff.mp hp with ⟨hx₀, _⟩ | ⟨_, h1⟩
  · exact hx₀
  · exfalso
    norm_num [hp0] at h1

/-- If `p ∈ binaryDisjunction P₀ P₁` and `p.2 = 1`, then `p.1 ∈ P₁`. -/
theorem fst_mem_of_mem_binaryDisjunction_one {P₀ P₁ : Set E} {p : E × ℝ}
    (hp : p ∈ binaryDisjunction P₀ P₁) (hp1 : p.2 = 1) : p.1 ∈ P₁ := by
  rcases mem_binaryDisjunction_iff.mp hp with ⟨_, h0⟩ | ⟨hx₁, _⟩
  · exfalso
    norm_num [hp1] at h0
  · exact hx₁

/-- Every point of `binaryDisjunction P₀ P₁` has binary second coordinate. -/
theorem snd_isBinary_of_mem_binaryDisjunction {P₀ P₁ : Set E} {p : E × ℝ}
    (hp : p ∈ binaryDisjunction P₀ P₁) : IsBinary p.2 := by
  rcases mem_binaryDisjunction_iff.mp hp with ⟨_, hp0⟩ | ⟨_, hp1⟩
  · exact (isBinary_iff p.2).mpr (Or.inl hp0)
  · exact (isBinary_iff p.2).mpr (Or.inr hp1)

end BinaryDisjunction

section BalasJoin

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Balas join of `P₀` and `P₁` in `E × ℝ`, consisting of all pairs
`((1 - t) • x₀ + t • x₁, t)` with `0 ≤ t ≤ 1`, `x₀ ∈ P₀`, and `x₁ ∈ P₁`. -/
def balasJoin (P₀ P₁ : Set E) : Set (E × ℝ) :=
  {p | 0 ≤ p.2 ∧ p.2 ≤ 1 ∧ ∃ x₀ ∈ P₀, ∃ x₁ ∈ P₁, p.1 = (1 - p.2) • x₀ + p.2 • x₁}

/-- Definitional equality for `balasJoin`. -/
lemma balasJoin_def (P₀ P₁ : Set E) :
    balasJoin P₀ P₁ =
      {p | 0 ≤ p.2 ∧ p.2 ≤ 1 ∧ ∃ x₀ ∈ P₀, ∃ x₁ ∈ P₁, p.1 = (1 - p.2) • x₀ + p.2 • x₁} :=
  rfl

/-- Membership characterization of `balasJoin`. -/
@[simp, grind =]
lemma mem_balasJoin_iff {P₀ P₁ : Set E} {p : E × ℝ} :
    p ∈ balasJoin P₀ P₁ ↔
      0 ≤ p.2 ∧ p.2 ≤ 1 ∧ ∃ x₀ ∈ P₀, ∃ x₁ ∈ P₁, p.1 = (1 - p.2) • x₀ + p.2 • x₁ :=
  Iff.rfl

private lemma balasJoin_eq_convexJoin (P₀ P₁ : Set E) :
    balasJoin P₀ P₁ = convexJoin ℝ (P₀ ×ˢ {(0 : ℝ)}) (P₁ ×ˢ {(1 : ℝ)}) := by
  ext p
  rw [mem_balasJoin_iff, mem_convexJoin]
  constructor
  · rintro ⟨hp0, hp1, x₀, hx₀, x₁, hx₁, hp1_eq⟩
    refine ⟨(x₀, 0), ⟨hx₀, rfl⟩, (x₁, 1), ⟨hx₁, rfl⟩, 1 - p.2, p.2, sub_nonneg.mpr hp1, hp0,
      sub_add_cancel 1 p.2, ?_⟩
    ext
    · simpa using hp1_eq.symm
    · simp
  · rintro ⟨⟨x₀, t₀⟩, ⟨hx₀, ht₀⟩, ⟨x₁, t₁⟩, ⟨hx₁, ht₁⟩, a, b, ha, hb, hab, hp_eq⟩
    rw [Set.mem_singleton_iff] at ht₀ ht₁
    subst ht₀
    subst ht₁
    have hp2 : b = p.2 := by
      have h2 := congrArg Prod.snd hp_eq
      simpa using h2
    have hp1 : a = 1 - p.2 := by linarith
    subst hp2
    rw [hp1] at ha hp_eq
    refine ⟨hb, sub_nonneg.mp ha, x₀, hx₀, x₁, hx₁, ?_⟩
    have h1 := congrArg Prod.fst hp_eq
    simpa [hp1] using h1.symm

/-- Whenever `P₀` and `P₁` are convex, `balasJoin P₀ P₁` is convex. -/
theorem convex_balasJoin {P₀ P₁ : Set E} (hP₀ : Convex ℝ P₀) (hP₁ : Convex ℝ P₁) :
    Convex ℝ (balasJoin P₀ P₁) := by
  rw [balasJoin_eq_convexJoin]
  exact (hP₀.prod (convex_singleton (0 : ℝ))).convexJoin (hP₁.prod (convex_singleton (1 : ℝ)))

/-- Whenever `P₀` and `P₁` are nonempty, `binaryDisjunction P₀ P₁ ⊆ balasJoin P₀ P₁`. -/
theorem binaryDisjunction_subset_balasJoin {P₀ P₁ : Set E}
    (hne₀ : P₀.Nonempty) (hne₁ : P₁.Nonempty) :
    binaryDisjunction P₀ P₁ ⊆ balasJoin P₀ P₁ := by
  rw [binaryDisjunction_def, balasJoin_eq_convexJoin]
  exact Set.union_subset
    (subset_convexJoin_left (hne₁.prod (Set.singleton_nonempty (1 : ℝ))))
    (subset_convexJoin_right (hne₀.prod (Set.singleton_nonempty (0 : ℝ))))

/-- **Balas disjunctive convex hull theorem.** For convex nonempty sets `P₀, P₁ ⊆ E`, the convex
hull of `binaryDisjunction P₀ P₁` equals `balasJoin P₀ P₁`. -/
theorem convexHull_binaryDisjunction_eq_balasJoin {P₀ P₁ : Set E}
    (hP₀ : Convex ℝ P₀) (hP₁ : Convex ℝ P₁) (hne₀ : P₀.Nonempty) (hne₁ : P₁.Nonempty) :
    convexHull ℝ (binaryDisjunction P₀ P₁) = balasJoin P₀ P₁ := by
  rw [binaryDisjunction_def, balasJoin_eq_convexJoin]
  exact (hP₀.prod (convex_singleton (0 : ℝ))).convexHull_union
    (hP₁.prod (convex_singleton (1 : ℝ)))
    (hne₀.prod (Set.singleton_nonempty (0 : ℝ)))
    (hne₁.prod (Set.singleton_nonempty (1 : ℝ)))

/-- Direct decomposition characterization of `convexHull ℝ (binaryDisjunction P₀ P₁)` for convex
nonempty `P₀, P₁`. -/
theorem convexHull_binaryDisjunction_eq_of_decomp {P₀ P₁ : Set E}
    (hP₀ : Convex ℝ P₀) (hP₁ : Convex ℝ P₁) (hne₀ : P₀.Nonempty) (hne₁ : P₁.Nonempty)
    {Q : Set (E × ℝ)} (hQ : Convex ℝ Q)
    (hQ₀ : P₀ ×ˢ {(0 : ℝ)} ⊆ Q) (hQ₁ : P₁ ×ˢ {(1 : ℝ)} ⊆ Q)
    (hBounds : ∀ p ∈ Q, 0 ≤ p.2 ∧ p.2 ≤ 1)
    (hSlice₀ : ∀ p ∈ Q, p.2 = 0 → p.1 ∈ P₀)
    (hSlice₁ : ∀ p ∈ Q, p.2 = 1 → p.1 ∈ P₁)
    (hInt : ∀ p ∈ Q, 0 < p.2 → p.2 < 1 →
      ∃ x₀ ∈ P₀, ∃ x₁ ∈ P₁, p.1 = (1 - p.2) • x₀ + p.2 • x₁) :
    convexHull ℝ (binaryDisjunction P₀ P₁) = Q := by
  refine Set.Subset.antisymm (convexHull_min (Set.union_subset hQ₀ hQ₁) hQ) ?_
  rw [convexHull_binaryDisjunction_eq_balasJoin hP₀ hP₁ hne₀ hne₁]
  intro p hpQ
  obtain ⟨hp0, hp1⟩ := hBounds p hpQ
  refine mem_balasJoin_iff.mpr ⟨hp0, hp1, ?_⟩
  rcases hp0.eq_or_lt with ht0 | ht0_pos
  · obtain ⟨x₁, hx₁⟩ := hne₁
    refine ⟨p.1, hSlice₀ p hpQ ht0.symm, x₁, hx₁, ?_⟩
    simp [← ht0]
  · rcases hp1.eq_or_lt with ht1 | ht1_lt
    · obtain ⟨x₀, hx₀⟩ := hne₀
      refine ⟨x₀, hx₀, p.1, hSlice₁ p hpQ ht1, ?_⟩
      simp [ht1]
    · exact hInt p hpQ ht0_pos ht1_lt

/-- Scaled perspective decomposition characterization of `convexHull ℝ (binaryDisjunction P₀ P₁)`
for convex nonempty `P₀, P₁`. -/
theorem convexHull_binaryDisjunction_eq_of_scaled_decomp {P₀ P₁ : Set E}
    (hP₀ : Convex ℝ P₀) (hP₁ : Convex ℝ P₁) (hne₀ : P₀.Nonempty) (hne₁ : P₁.Nonempty)
    {Q : Set (E × ℝ)} (hQ : Convex ℝ Q)
    (hQ₀ : P₀ ×ˢ {(0 : ℝ)} ⊆ Q) (hQ₁ : P₁ ×ˢ {(1 : ℝ)} ⊆ Q)
    (hBounds : ∀ p ∈ Q, 0 ≤ p.2 ∧ p.2 ≤ 1)
    (hSlice₀ : ∀ p ∈ Q, p.2 = 0 → p.1 ∈ P₀)
    (hSlice₁ : ∀ p ∈ Q, p.2 = 1 → p.1 ∈ P₁)
    (hInt : ∀ p ∈ Q, 0 < p.2 → p.2 < 1 →
      ∃ y₀ y₁ : E, y₀ + y₁ = p.1 ∧ (1 - p.2)⁻¹ • y₀ ∈ P₀ ∧ p.2⁻¹ • y₁ ∈ P₁) :
    convexHull ℝ (binaryDisjunction P₀ P₁) = Q := by
  refine convexHull_binaryDisjunction_eq_of_decomp hP₀ hP₁ hne₀ hne₁ hQ hQ₀ hQ₁ hBounds
    hSlice₀ hSlice₁ fun p hpQ ht0 ht1 ↦ ?_
  obtain ⟨y₀, y₁, hsum, hy₀, hy₁⟩ := hInt p hpQ ht0 ht1
  have h1mt : 1 - p.2 ≠ 0 := sub_ne_zero.mpr ht1.ne'
  refine ⟨(1 - p.2)⁻¹ • y₀, hy₀, p.2⁻¹ • y₁, hy₁, ?_⟩
  rw [smul_smul, mul_inv_cancel₀ h1mt, one_smul, smul_smul, mul_inv_cancel₀ ht0.ne', one_smul,
    hsum]

end BalasJoin

/-! ### Balas perspective extended formulation for half-space polyhedra -/

section BalasPerspective

variable {m₀ m₁ n : Type*} [Fintype n]

/-- Balas perspective extended formulation associated with two matrix half-space systems
`A₀ *ᵥ x ≤ b₀` and `A₁ *ᵥ x ≤ b₁` in `n → ℝ`. -/
def balasPerspectiveSet (A₀ : Matrix m₀ n ℝ) (b₀ : m₀ → ℝ)
    (A₁ : Matrix m₁ n ℝ) (b₁ : m₁ → ℝ) : Set ((n → ℝ) × ℝ) :=
  {p | 0 ≤ p.2 ∧ p.2 ≤ 1 ∧ ∃ y₀ y₁ : n → ℝ, y₀ + y₁ = p.1 ∧
    A₀ *ᵥ y₀ ≤ (1 - p.2) • b₀ ∧ A₁ *ᵥ y₁ ≤ p.2 • b₁}

/-- Definitional equality for `balasPerspectiveSet`. -/
lemma balasPerspectiveSet_def (A₀ : Matrix m₀ n ℝ) (b₀ : m₀ → ℝ)
    (A₁ : Matrix m₁ n ℝ) (b₁ : m₁ → ℝ) :
    balasPerspectiveSet A₀ b₀ A₁ b₁ =
      {p | 0 ≤ p.2 ∧ p.2 ≤ 1 ∧ ∃ y₀ y₁ : n → ℝ, y₀ + y₁ = p.1 ∧
        A₀ *ᵥ y₀ ≤ (1 - p.2) • b₀ ∧ A₁ *ᵥ y₁ ≤ p.2 • b₁} :=
  rfl

/-- Membership characterization of `balasPerspectiveSet`. -/
@[simp, grind =]
lemma mem_balasPerspectiveSet_iff {A₀ : Matrix m₀ n ℝ} {b₀ : m₀ → ℝ}
    {A₁ : Matrix m₁ n ℝ} {b₁ : m₁ → ℝ} {p : (n → ℝ) × ℝ} :
    p ∈ balasPerspectiveSet A₀ b₀ A₁ b₁ ↔
      0 ≤ p.2 ∧ p.2 ≤ 1 ∧ ∃ y₀ y₁ : n → ℝ, y₀ + y₁ = p.1 ∧
        A₀ *ᵥ y₀ ≤ (1 - p.2) • b₀ ∧ A₁ *ᵥ y₁ ≤ p.2 • b₁ :=
  Iff.rfl

/-- Every Balas perspective extended set is convex in `(n → ℝ) × ℝ`. -/
theorem convex_balasPerspectiveSet (A₀ : Matrix m₀ n ℝ) (b₀ : m₀ → ℝ)
    (A₁ : Matrix m₁ n ℝ) (b₁ : m₁ → ℝ) :
    Convex ℝ (balasPerspectiveSet A₀ b₀ A₁ b₁) := by
  rintro p ⟨hp0, hp1, y₀, y₁, hpy, hpA₀, hpA₁⟩ q ⟨hq0, hq1, z₀, z₁, hqz, hqA₀, hqA₁⟩
    a b ha hb hab
  refine ⟨add_nonneg (mul_nonneg ha hp0) (mul_nonneg hb hq0), ?_,
    a • y₀ + b • z₀, a • y₁ + b • z₁, ?_, ?_, ?_⟩
  · calc
      a * p.2 + b * q.2 ≤ a * 1 + b * 1 :=
        add_le_add (mul_le_mul_of_nonneg_left hp1 ha) (mul_le_mul_of_nonneg_left hq1 hb)
      _ = 1 := by linarith
  · calc
      (a • y₀ + b • z₀) + (a • y₁ + b • z₁) = a • (y₀ + y₁) + b • (z₀ + z₁) := by module
      _ = (a • p + b • q).1 := by rw [hpy, hqz]; rfl
  · intro i
    have hp0i : (A₀ *ᵥ y₀) i ≤ (1 - p.2) * b₀ i := hpA₀ i
    have hq0i : (A₀ *ᵥ z₀) i ≤ (1 - q.2) * b₀ i := hqA₀ i
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply,
      Pi.smul_apply, smul_eq_mul, smul_eq_mul, Pi.smul_apply, smul_eq_mul]
    have h1 : 1 - (a • p + b • q).2 = a * (1 - p.2) + b * (1 - q.2) := by
      change 1 - (a * p.2 + b * q.2) = a * (1 - p.2) + b * (1 - q.2)
      linarith
    rw [h1]
    calc
      a * (A₀ *ᵥ y₀) i + b * (A₀ *ᵥ z₀) i ≤ a * ((1 - p.2) * b₀ i) + b * ((1 - q.2) * b₀ i) :=
        add_le_add (mul_le_mul_of_nonneg_left hp0i ha) (mul_le_mul_of_nonneg_left hq0i hb)
      _ = (a * (1 - p.2) + b * (1 - q.2)) * b₀ i := by ring
  · intro i
    have hp1i : (A₁ *ᵥ y₁) i ≤ p.2 * b₁ i := hpA₁ i
    have hq1i : (A₁ *ᵥ z₁) i ≤ q.2 * b₁ i := hqA₁ i
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply,
      Pi.smul_apply, smul_eq_mul, smul_eq_mul, Pi.smul_apply, smul_eq_mul]
    change a * (A₁ *ᵥ y₁) i + b * (A₁ *ᵥ z₁) i ≤ (a * p.2 + b * q.2) * b₁ i
    calc
      a * (A₁ *ᵥ y₁) i + b * (A₁ *ᵥ z₁) i ≤ a * (p.2 * b₁ i) + b * (q.2 * b₁ i) :=
        add_le_add (mul_le_mul_of_nonneg_left hp1i ha) (mul_le_mul_of_nonneg_left hq1i hb)
      _ = (a * p.2 + b * q.2) * b₁ i := by ring

/-- Unconditional inclusion of the disjunctive convex hull of two half-space polyhedra in their
Balas perspective extended set. -/
theorem convexHull_binaryDisjunction_halfspacePolyhedron_subset_balasPerspectiveSet
    (A₀ : Matrix m₀ n ℝ) (b₀ : m₀ → ℝ) (A₁ : Matrix m₁ n ℝ) (b₁ : m₁ → ℝ) :
    convexHull ℝ
        (binaryDisjunction (A₀.halfspacePolyhedron b₀) (A₁.halfspacePolyhedron b₁)) ⊆
      balasPerspectiveSet A₀ b₀ A₁ b₁ := by
  refine convexHull_min ?_ (convex_balasPerspectiveSet A₀ b₀ A₁ b₁)
  intro p hp
  rcases mem_binaryDisjunction_iff.mp hp with ⟨hx₀, hp0⟩ | ⟨hx₁, hp1⟩
  · rw [Matrix.mem_halfspacePolyhedron_iff] at hx₀
    refine mem_balasPerspectiveSet_iff.mpr ⟨hp0 ▸ le_rfl, hp0 ▸ zero_le_one, p.1, 0, add_zero _,
      ?_, ?_⟩
    · simpa [hp0] using hx₀
    · simp [hp0]
  · rw [Matrix.mem_halfspacePolyhedron_iff] at hx₁
    refine mem_balasPerspectiveSet_iff.mpr ⟨hp1 ▸ zero_le_one, hp1 ▸ le_rfl, 0, p.1, zero_add _,
      ?_, ?_⟩
    · simp [hp1]
    · simpa [hp1] using hx₁

/-- **Balas perspective exactness theorem for half-space polyhedra.** When both half-space
polyhedra `A₀.halfspacePolyhedron b₀` and `A₁.halfspacePolyhedron b₁` are nonempty and have trivial
recession cones (`A₀ *ᵥ d ≤ 0 → d = 0` and `A₁ *ᵥ d ≤ 0 → d = 0`), the convex hull of their
binary disjunction coincides with `balasPerspectiveSet A₀ b₀ A₁ b₁`. -/
theorem convexHull_binaryDisjunction_halfspacePolyhedron_eq_balasPerspectiveSet
    {A₀ : Matrix m₀ n ℝ} {b₀ : m₀ → ℝ} {A₁ : Matrix m₁ n ℝ} {b₁ : m₁ → ℝ}
    (hne₀ : (A₀.halfspacePolyhedron b₀).Nonempty)
    (hne₁ : (A₁.halfspacePolyhedron b₁).Nonempty)
    (hrec₀ : ∀ d : n → ℝ, A₀ *ᵥ d ≤ 0 → d = 0)
    (hrec₁ : ∀ d : n → ℝ, A₁ *ᵥ d ≤ 0 → d = 0) :
    convexHull ℝ
        (binaryDisjunction (A₀.halfspacePolyhedron b₀) (A₁.halfspacePolyhedron b₁)) =
      balasPerspectiveSet A₀ b₀ A₁ b₁ := by
  refine convexHull_binaryDisjunction_eq_of_scaled_decomp
    (A₀.convex_halfspacePolyhedron b₀) (A₁.convex_halfspacePolyhedron b₁) hne₀ hne₁
    (convex_balasPerspectiveSet A₀ b₀ A₁ b₁) ?_ ?_ ?_ ?_ ?_ ?_
  · rintro ⟨x, t⟩ ⟨hx₀, ht0⟩
    rw [Set.mem_singleton_iff] at ht0
    subst ht0
    rw [Matrix.mem_halfspacePolyhedron_iff] at hx₀
    exact mem_balasPerspectiveSet_iff.mpr ⟨le_rfl, zero_le_one, x, 0, add_zero _,
      by simpa using hx₀, by simp⟩
  · rintro ⟨x, t⟩ ⟨hx₁, ht1⟩
    rw [Set.mem_singleton_iff] at ht1
    subst ht1
    rw [Matrix.mem_halfspacePolyhedron_iff] at hx₁
    exact mem_balasPerspectiveSet_iff.mpr ⟨zero_le_one, le_rfl, 0, x, zero_add _,
      by simp, by simpa using hx₁⟩
  · intro p hp
    exact ⟨(mem_balasPerspectiveSet_iff.mp hp).1, (mem_balasPerspectiveSet_iff.mp hp).2.1⟩
  · intro p hp ht0
    obtain ⟨_, _, y₀, y₁, hsum, hy₀, hy₁⟩ := mem_balasPerspectiveSet_iff.mp hp
    have hy₁_le : A₁ *ᵥ y₁ ≤ 0 := by simpa [ht0] using hy₁
    have hy₁_zero : y₁ = 0 := hrec₁ y₁ hy₁_le
    rw [hy₁_zero, add_zero] at hsum
    rw [Matrix.mem_halfspacePolyhedron_iff, ← hsum]
    simpa [ht0] using hy₀
  · intro p hp ht1
    obtain ⟨_, _, y₀, y₁, hsum, hy₀, hy₁⟩ := mem_balasPerspectiveSet_iff.mp hp
    have hy₀_le : A₀ *ᵥ y₀ ≤ 0 := by simpa [ht1] using hy₀
    have hy₀_zero : y₀ = 0 := hrec₀ y₀ hy₀_le
    rw [hy₀_zero, zero_add] at hsum
    rw [Matrix.mem_halfspacePolyhedron_iff, ← hsum]
    simpa [ht1] using hy₁
  · intro p hp ht0 ht1
    obtain ⟨_, _, y₀, y₁, hsum, hy₀, hy₁⟩ := mem_balasPerspectiveSet_iff.mp hp
    refine ⟨y₀, y₁, hsum, ?_, ?_⟩
    · rw [Matrix.mem_halfspacePolyhedron_iff]
      intro i
      have hpos : 0 < 1 - p.2 := sub_pos.mpr ht1
      rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
      calc
        (1 - p.2)⁻¹ * (A₀ *ᵥ y₀) i ≤ (1 - p.2)⁻¹ * ((1 - p.2) * b₀ i) :=
          mul_le_mul_of_nonneg_left (hy₀ i) (inv_nonneg.mpr hpos.le)
        _ = b₀ i := inv_mul_cancel_left₀ hpos.ne' (b₀ i)
    · rw [Matrix.mem_halfspacePolyhedron_iff]
      intro i
      rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
      calc
        p.2⁻¹ * (A₁ *ᵥ y₁) i ≤ p.2⁻¹ * (p.2 * b₁ i) :=
          mul_le_mul_of_nonneg_left (hy₁ i) (inv_nonneg.mpr ht0.le)
        _ = b₁ i := inv_mul_cancel_left₀ ht0.ne' (b₁ i)

end BalasPerspective

/-! ### Tight and tighter LP formulations -/

section TighterFormulation

variable {E : Type*}

/-- `LP₁` is a strictly tighter formulation than `LP₂` when `LP₁ ⊂ LP₂`. -/
def IsTighterFormulation (LP₁ LP₂ : Set E) : Prop :=
  LP₁ ⊂ LP₂

/-- Definitional equality for `IsTighterFormulation`. -/
lemma isTighterFormulation_def (LP₁ LP₂ : Set E) :
    IsTighterFormulation LP₁ LP₂ = (LP₁ ⊂ LP₂) :=
  rfl

/-- Characterization of `IsTighterFormulation`. -/
@[simp, grind =]
lemma isTighterFormulation_iff {LP₁ LP₂ : Set E} :
    IsTighterFormulation LP₁ LP₂ ↔ LP₁ ⊂ LP₂ :=
  Iff.rfl

end TighterFormulation

section TightFormulation

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- `LP` is a tight (ideal) convex formulation of `M` when `convexHull ℝ M = LP`. -/
def IsTightFormulation (M LP : Set E) : Prop :=
  convexHull ℝ M = LP

/-- Definitional equality for `IsTightFormulation`. -/
lemma isTightFormulation_def (M LP : Set E) :
    IsTightFormulation M LP = (convexHull ℝ M = LP) :=
  rfl

/-- Characterization of `IsTightFormulation`. -/
@[simp, grind =]
lemma isTightFormulation_iff {M LP : Set E} :
    IsTightFormulation M LP ↔ convexHull ℝ M = LP :=
  Iff.rfl

/-- Every tight formulation of `M` contains `M`. -/
theorem IsTightFormulation.subset {M LP : Set E} (h : IsTightFormulation M LP) : M ⊆ LP := by
  rw [← isTightFormulation_iff.mp h]
  exact subset_convexHull ℝ M

/-- Every tight formulation is convex. -/
theorem IsTightFormulation.convex {M LP : Set E} (h : IsTightFormulation M LP) : Convex ℝ LP := by
  rw [← isTightFormulation_iff.mp h]
  exact convex_convexHull ℝ M

/-- A tight formulation `LP` of `M` is contained in every convex relaxation `LP'` of `M`. -/
theorem IsTightFormulation.subset_of_convex {M LP LP' : Set E}
    (h : IsTightFormulation M LP) (hsub : M ⊆ LP') (hconv : Convex ℝ LP') : LP ⊆ LP' := by
  rw [← isTightFormulation_iff.mp h]
  exact convexHull_min hsub hconv

/-- If `LP` is a tight formulation of `M`, `LP'` is a convex relaxation of `M`, and some point of
`LP'` lies outside `LP`, then `LP` is strictly tighter than `LP'`. -/
theorem IsTightFormulation.isTighterFormulation_of_exists {M LP LP' : Set E}
    (h : IsTightFormulation M LP) (hsub : M ⊆ LP') (hconv : Convex ℝ LP')
    (hex : ∃ x ∈ LP', x ∉ LP) : IsTighterFormulation LP LP' := by
  refine isTighterFormulation_iff.mpr ⟨h.subset_of_convex hsub hconv, fun hle ↦ ?_⟩
  rcases hex with ⟨x, hx', hx⟩
  exact hx (hle hx')

/-- Every extreme point of a tight formulation `LP` of `M` belongs to `M`. -/
theorem IsTightFormulation.extremePoints_subset {M LP : Set E} (h : IsTightFormulation M LP) :
    Set.extremePoints ℝ LP ⊆ M := by
  rw [← isTightFormulation_iff.mp h]
  exact extremePoints_convexHull_subset

/-- Optimizing a linear functional `c` from below over a tight formulation `LP` yields the same
valid lower bounds as over `M`. -/
theorem IsTightFormulation.forall_linear_le_iff {M LP : Set E}
    (h : IsTightFormulation M LP) (c : E →ₗ[ℝ] ℝ) (v : ℝ) :
    (∀ x ∈ M, v ≤ c x) ↔ (∀ x ∈ LP, v ≤ c x) := by
  refine ⟨fun hM x hx ↦ ?_, fun hLP x hx ↦ hLP x (h.subset hx)⟩
  have hconv : Convex ℝ {y : E | v ≤ c y} := (convex_Ici v).linear_preimage c
  exact h.subset_of_convex (fun y hy ↦ hM y hy) hconv hx

/-- Optimizing a linear functional `c` from above over a tight formulation `LP` yields the same
valid upper bounds as over `M`. -/
theorem IsTightFormulation.forall_le_linear_iff {M LP : Set E}
    (h : IsTightFormulation M LP) (c : E →ₗ[ℝ] ℝ) (v : ℝ) :
    (∀ x ∈ M, c x ≤ v) ↔ (∀ x ∈ LP, c x ≤ v) := by
  refine ⟨fun hM x hx ↦ ?_, fun hLP x hx ↦ hLP x (h.subset hx)⟩
  have hconv : Convex ℝ {y : E | c y ≤ v} := (convex_Iic v).linear_preimage c
  exact h.subset_of_convex (fun y hy ↦ hM y hy) hconv hx

/-- For convex nonempty `P₀, P₁`, the binary slice `{p ∈ LP | p.2 = 0 ∨ p.2 = 1}` of any tight
formulation `LP` of `binaryDisjunction P₀ P₁` coincides with `binaryDisjunction P₀ P₁`. -/
theorem IsTightFormulation.binary_slice_eq {P₀ P₁ : Set E} {LP : Set (E × ℝ)}
    (h : IsTightFormulation (binaryDisjunction P₀ P₁) LP)
    (hP₀ : Convex ℝ P₀) (hP₁ : Convex ℝ P₁) (hne₀ : P₀.Nonempty) (hne₁ : P₁.Nonempty) :
    {p ∈ LP | p.2 = 0 ∨ p.2 = 1} = binaryDisjunction P₀ P₁ := by
  have hLP : LP = balasJoin P₀ P₁ := by
    rw [← isTightFormulation_iff.mp h, convexHull_binaryDisjunction_eq_balasJoin hP₀ hP₁ hne₀ hne₁]
  ext p
  rw [Set.mem_ofPred_eq, hLP, mem_balasJoin_iff, mem_binaryDisjunction_iff]
  constructor
  · rintro ⟨⟨_, _, x₀, hx₀, x₁, hx₁, hp1⟩, hp2 | hp2⟩
    · left
      refine ⟨?_, hp2⟩
      have hfst : p.1 = x₀ := by simpa [hp2] using hp1
      rwa [hfst]
    · right
      refine ⟨?_, hp2⟩
      have hfst : p.1 = x₁ := by simpa [hp2] using hp1
      rwa [hfst]
  · rintro (⟨hx₀, hp0⟩ | ⟨hx₁, hp1⟩)
    · obtain ⟨x₁, hx₁⟩ := hne₁
      exact ⟨⟨hp0 ▸ le_rfl, hp0 ▸ zero_le_one, p.1, hx₀, x₁, hx₁, by simp [hp0]⟩, Or.inl hp0⟩
    · obtain ⟨x₀, hx₀⟩ := hne₀
      exact ⟨⟨hp1 ▸ zero_le_one, hp1 ▸ le_rfl, x₀, hx₀, p.1, hx₁, by simp [hp1]⟩, Or.inr hp1⟩

end TightFormulation

/-! ### Concrete positive and sharpness separation witnesses -/

section Witnesses

private lemma fin_two_cases {P : Fin 2 → Prop} (h0 : P 0) (h1 : P 1) (i : Fin 2) : P i := by
  fin_cases i <;> assumption

private lemma fin_three_cases {P : Fin 3 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (i : Fin 3) :
    P i := by
  fin_cases i <;> assumption

/-- Classic 1D positive witness on `Fin 1 → ℝ`: for `P₀ = [0, 1]` and `P₁ = [0, 1/4]`, the
Balas perspective set equals `convexHull ℝ (binaryDisjunction P₀ P₁)`, projects via
`exists_between_pair_iff` to `{(x, t) | 0 ≤ t ≤ 1 ∧ 0 ≤ x 0 ∧ x 0 ≤ 1 - (3 / 4) * t}`, yields
a tight formulation of `binaryDisjunction P₀ P₁`, and is strictly tighter than the naive box
relaxation `[0, 1] × [0, 1]`. -/
theorem balasClassic_tight_and_tighter_fin1 :
    let A : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 0 then 1 else -1
    let b₀ : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else 0
    let b₁ : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 / 4 else 0
    let P₀ := A.halfspacePolyhedron b₀
    let P₁ := A.halfspacePolyhedron b₁
    let LP := balasPerspectiveSet A b₀ A b₁
    let naiveLP : Set ((Fin 1 → ℝ) × ℝ) :=
      {p | 0 ≤ p.2 ∧ p.2 ≤ 1 ∧ 0 ≤ p.1 0 ∧ p.1 0 ≤ 1}
    convexHull ℝ (binaryDisjunction P₀ P₁) = LP ∧
      IsTightFormulation (binaryDisjunction P₀ P₁) LP ∧
      LP = {p : (Fin 1 → ℝ) × ℝ | 0 ≤ p.2 ∧ p.2 ≤ 1 ∧ 0 ≤ p.1 0 ∧
        p.1 0 ≤ 1 - (3 / 4) * p.2} ∧
      IsTighterFormulation LP naiveLP := by
  let A : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 0 then 1 else -1
  let b₀ : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else 0
  let b₁ : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 / 4 else 0
  have hmul0 (y : Fin 1 → ℝ) : (A *ᵥ y) 0 = y 0 := by simp [A, Matrix.mulVec, dotProduct]
  have hmul1 (y : Fin 1 → ℝ) : (A *ᵥ y) 1 = -y 0 := by simp [A, Matrix.mulVec, dotProduct]
  have hne₀ : (A.halfspacePolyhedron b₀).Nonempty := by
    refine ⟨0, ?_⟩
    rw [Matrix.mem_halfspacePolyhedron_iff]
    exact fin_two_cases (by simp [hmul0, b₀]) (by simp [hmul1, b₀])
  have hne₁ : (A.halfspacePolyhedron b₁).Nonempty := by
    refine ⟨0, ?_⟩
    rw [Matrix.mem_halfspacePolyhedron_iff]
    exact fin_two_cases (by norm_num [hmul0, b₁]) (by simp [hmul1, b₁])
  have hrec : ∀ d : Fin 1 → ℝ, A *ᵥ d ≤ 0 → d = 0 := by
    intro d hd
    have h0 : d 0 ≤ 0 := by simpa [hmul0] using hd 0
    have h1 : -d 0 ≤ 0 := by simpa [hmul1] using hd 1
    have hd0 : d 0 = 0 := by linarith
    ext i
    fin_cases i
    exact hd0
  have heq : convexHull ℝ
      (binaryDisjunction (A.halfspacePolyhedron b₀) (A.halfspacePolyhedron b₁)) =
      balasPerspectiveSet A b₀ A b₁ :=
    convexHull_binaryDisjunction_halfspacePolyhedron_eq_balasPerspectiveSet hne₀ hne₁ hrec hrec
  have hproj : balasPerspectiveSet A b₀ A b₁ =
      {p : (Fin 1 → ℝ) × ℝ | 0 ≤ p.2 ∧ p.2 ≤ 1 ∧ 0 ≤ p.1 0 ∧ p.1 0 ≤ 1 - (3 / 4) * p.2} := by
    ext p
    rw [mem_balasPerspectiveSet_iff, Set.mem_ofPred_eq]
    have hex_iff : (∃ y₀ y₁ : Fin 1 → ℝ, y₀ + y₁ = p.1 ∧
        A *ᵥ y₀ ≤ (1 - p.2) • b₀ ∧ A *ᵥ y₁ ≤ p.2 • b₁) ↔
        ∃ z : ℝ, 0 ≤ z ∧ p.1 0 - p.2 / 4 ≤ z ∧ z ≤ 1 - p.2 ∧ z ≤ p.1 0 := by
      constructor
      · rintro ⟨y₀, y₁, hsum, hy₀, hy₁⟩
        have hsum0 : y₀ 0 + y₁ 0 = p.1 0 := congrFun hsum 0
        have hy₀0 : y₀ 0 ≤ 1 - p.2 := by simpa [hmul0, b₀] using hy₀ 0
        have hy₀1 : -y₀ 0 ≤ 0 := by simpa [hmul1, b₀] using hy₀ 1
        have hy₁0 : y₁ 0 ≤ p.2 * (1 / 4) := by simpa [hmul0, b₁] using hy₁ 0
        have hy₁1 : -y₁ 0 ≤ 0 := by simpa [hmul1, b₁] using hy₁ 1
        exact ⟨y₀ 0, by linarith, by linarith, hy₀0, by linarith⟩
      · rintro ⟨z, hz0, hz1, hz2, hz3⟩
        refine ⟨fun _ ↦ z, fun _ ↦ p.1 0 - z, ?_, ?_, ?_⟩
        · ext i; fin_cases i; simp
        · exact fin_two_cases
            (by rw [hmul0, Pi.smul_apply, smul_eq_mul]; simp only [Fin.isValue, ↓reduceIte,
              mul_one, b₀]; exact hz2)
            (by rw [hmul1, Pi.smul_apply, smul_eq_mul]; simp only [Fin.isValue, Fin.one_eq_zero_iff,
              b₀]; norm_num; exact hz0)
        · exact fin_two_cases
            (by rw [hmul0, Pi.smul_apply, smul_eq_mul]; simp only [Fin.isValue, ↓reduceIte,
              b₁]; linarith)
            (by rw [hmul1, Pi.smul_apply, smul_eq_mul]; simp only [Fin.isValue, b₁]; norm_num
                linarith)
    rw [hex_iff, exists_between_pair_iff]
    constructor
    · rintro ⟨hp0, hp1, h01, h0x, h1, h2⟩
      exact ⟨hp0, hp1, h0x, by linarith⟩
    · rintro ⟨hp0, hp1, hx0, hxu⟩
      exact ⟨hp0, hp1, by linarith, hx0, by linarith, by linarith⟩
  have htight : IsTightFormulation
      (binaryDisjunction (A.halfspacePolyhedron b₀) (A.halfspacePolyhedron b₁))
      (balasPerspectiveSet A b₀ A b₁) :=
    isTightFormulation_iff.mpr heq
  let naiveLP : Set ((Fin 1 → ℝ) × ℝ) :=
    {p | 0 ≤ p.2 ∧ p.2 ≤ 1 ∧ 0 ≤ p.1 0 ∧ p.1 0 ≤ 1}
  have hnaive_sub :
      binaryDisjunction (A.halfspacePolyhedron b₀) (A.halfspacePolyhedron b₁) ⊆ naiveLP := by
    intro p hp
    rcases mem_binaryDisjunction_iff.mp hp with ⟨hx₀, hp0⟩ | ⟨hx₁, hp1⟩
    · rw [Matrix.mem_halfspacePolyhedron_iff] at hx₀
      have hle : p.1 0 ≤ 1 := by simpa [hmul0, b₀] using hx₀ 0
      have hge : 0 ≤ p.1 0 := by
        have hneg : -p.1 0 ≤ 0 := by simpa [hmul1, b₀] using hx₀ 1
        linarith
      exact ⟨hp0 ▸ le_rfl, hp0 ▸ zero_le_one, hge, hle⟩
    · rw [Matrix.mem_halfspacePolyhedron_iff] at hx₁
      have hle : p.1 0 ≤ 1 / 4 := by simpa [hmul0, b₁] using hx₁ 0
      have hge : 0 ≤ p.1 0 := by
        have hneg : -p.1 0 ≤ 0 := by simpa [hmul1, b₁] using hx₁ 1
        linarith
      exact ⟨hp1 ▸ zero_le_one, hp1 ▸ le_rfl, hge, by linarith⟩
  have hnaive_conv : Convex ℝ naiveLP := by
    rintro p hp q hq a b ha hb hab
    simp only [naiveLP, Set.mem_ofPred_eq, Prod.fst_add, Prod.snd_add, Pi.add_apply] at hp hq ⊢
    refine ⟨add_nonneg (mul_nonneg ha hp.1) (mul_nonneg hb hq.1), ?_,
      add_nonneg (mul_nonneg ha hp.2.2.1) (mul_nonneg hb hq.2.2.1), ?_⟩
    · calc
        a * p.2 + b * q.2 ≤ a * 1 + b * 1 :=
          add_le_add (mul_le_mul_of_nonneg_left hp.2.1 ha) (mul_le_mul_of_nonneg_left hq.2.1 hb)
        _ = 1 := by linarith
    · calc
        a * p.1 0 + b * q.1 0 ≤ a * 1 + b * 1 :=
          add_le_add (mul_le_mul_of_nonneg_left hp.2.2.2 ha)
            (mul_le_mul_of_nonneg_left hq.2.2.2 hb)
        _ = 1 := by linarith
  have hsep : ∃ p ∈ naiveLP, p ∉ balasPerspectiveSet A b₀ A b₁ := by
    refine ⟨(fun _ ↦ 1, 1), ⟨zero_le_one, le_rfl, zero_le_one, le_rfl⟩, ?_⟩
    rw [hproj, Set.mem_ofPred_eq]
    norm_num
  exact ⟨heq, htight, hproj, htight.isTighterFormulation_of_exists hnaive_sub hnaive_conv hsep⟩

/-- 2D positive witness on `Fin 2 → ℝ`: for the unit simplex `P₀ = {(x₀, x₁) ≥ 0 | x₀ + x₁ ≤ 1}`
and scaled simplex `P₁ = {(x₀, x₁) ≥ 0 | x₀ + x₁ ≤ 2}`, the Balas perspective set equals
`convexHull ℝ (binaryDisjunction P₀ P₁)`, projects to
`{(x, t) | 0 ≤ t ≤ 1 ∧ 0 ≤ x 0 ∧ 0 ≤ x 1 ∧ x 0 + x 1 ≤ 1 + t}`, and is strictly tighter than
the weaker big-M relaxation `0 ≤ t ≤ 1 ∧ 0 ≤ x 0 ∧ 0 ≤ x 1 ∧ x 0 + x 1 ≤ 2`. -/
theorem balasSimplex_tight_and_tighter_fin2 :
    let A : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of fun i j ↦
      if i = 0 then -1 * (if j = 0 then 1 else 0)
      else if i = 1 then -1 * (if j = 1 then 1 else 0)
      else 1
    let b₀ : Fin 3 → ℝ := fun i ↦ if i = 2 then 1 else 0
    let b₁ : Fin 3 → ℝ := fun i ↦ if i = 2 then 2 else 0
    let P₀ := A.halfspacePolyhedron b₀
    let P₁ := A.halfspacePolyhedron b₁
    let LP := balasPerspectiveSet A b₀ A b₁
    let bigMLP : Set ((Fin 2 → ℝ) × ℝ) :=
      {p | 0 ≤ p.2 ∧ p.2 ≤ 1 ∧ 0 ≤ p.1 0 ∧ 0 ≤ p.1 1 ∧ p.1 0 + p.1 1 ≤ 2}
    convexHull ℝ (binaryDisjunction P₀ P₁) = LP ∧
      IsTightFormulation (binaryDisjunction P₀ P₁) LP ∧
      LP = {p : (Fin 2 → ℝ) × ℝ | 0 ≤ p.2 ∧ p.2 ≤ 1 ∧
        0 ≤ p.1 0 ∧ 0 ≤ p.1 1 ∧ p.1 0 + p.1 1 ≤ 1 + p.2} ∧
      IsTighterFormulation LP bigMLP := by
  let A : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of fun i j ↦
    if i = 0 then -1 * (if j = 0 then 1 else 0)
    else if i = 1 then -1 * (if j = 1 then 1 else 0)
    else 1
  let b₀ : Fin 3 → ℝ := fun i ↦ if i = 2 then 1 else 0
  let b₁ : Fin 3 → ℝ := fun i ↦ if i = 2 then 2 else 0
  have hmul0 (y : Fin 2 → ℝ) : (A *ᵥ y) 0 = -y 0 := by
    simp [A, Matrix.mulVec, dotProduct]
  have hmul1 (y : Fin 2 → ℝ) : (A *ᵥ y) 1 = -y 1 := by
    simp [A, Matrix.mulVec, dotProduct]
  have hmul2 (y : Fin 2 → ℝ) : (A *ᵥ y) 2 = y 0 + y 1 := by
    simp [A, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hne₀ : (A.halfspacePolyhedron b₀).Nonempty := by
    refine ⟨0, ?_⟩
    rw [Matrix.mem_halfspacePolyhedron_iff]
    exact fin_three_cases (by simp [hmul0, b₀]) (by simp [hmul1, b₀]) (by norm_num [hmul2, b₀])
  have hne₁ : (A.halfspacePolyhedron b₁).Nonempty := by
    refine ⟨0, ?_⟩
    rw [Matrix.mem_halfspacePolyhedron_iff]
    exact fin_three_cases (by simp [hmul0, b₁]) (by simp [hmul1, b₁]) (by norm_num [hmul2, b₁])
  have hrec : ∀ d : Fin 2 → ℝ, A *ᵥ d ≤ 0 → d = 0 := by
    intro d hd
    have h0 : -d 0 ≤ 0 := by simpa [hmul0] using hd 0
    have h1 : -d 1 ≤ 0 := by simpa [hmul1] using hd 1
    have h2 : d 0 + d 1 ≤ 0 := by simpa [hmul2] using hd 2
    have hd0 : d 0 = 0 := by linarith
    have hd1 : d 1 = 0 := by linarith
    ext i
    fin_cases i <;> [exact hd0; exact hd1]
  have heq : convexHull ℝ
      (binaryDisjunction (A.halfspacePolyhedron b₀) (A.halfspacePolyhedron b₁)) =
      balasPerspectiveSet A b₀ A b₁ :=
    convexHull_binaryDisjunction_halfspacePolyhedron_eq_balasPerspectiveSet hne₀ hne₁ hrec hrec
  have hproj : balasPerspectiveSet A b₀ A b₁ =
      {p : (Fin 2 → ℝ) × ℝ | 0 ≤ p.2 ∧ p.2 ≤ 1 ∧
        0 ≤ p.1 0 ∧ 0 ≤ p.1 1 ∧ p.1 0 + p.1 1 ≤ 1 + p.2} := by
    ext p
    rw [mem_balasPerspectiveSet_iff, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hp0, hp1, y₀, y₁, hsum, hy₀, hy₁⟩
      have hs0 : y₀ 0 + y₁ 0 = p.1 0 := congrFun hsum 0
      have hs1 : y₀ 1 + y₁ 1 = p.1 1 := congrFun hsum 1
      have ha0 : -y₀ 0 ≤ 0 := by simpa [hmul0, b₀] using hy₀ 0
      have ha1 : -y₀ 1 ≤ 0 := by simpa [hmul1, b₀] using hy₀ 1
      have ha2 : y₀ 0 + y₀ 1 ≤ 1 - p.2 := by simpa [hmul2, b₀] using hy₀ 2
      have hb0 : -y₁ 0 ≤ 0 := by simpa [hmul0, b₁] using hy₁ 0
      have hb1 : -y₁ 1 ≤ 0 := by simpa [hmul1, b₁] using hy₁ 1
      have hb2 : y₁ 0 + y₁ 1 ≤ p.2 * 2 := by simpa [hmul2, b₁] using hy₁ 2
      exact ⟨hp0, hp1, by linarith, by linarith, by linarith⟩
    · rintro ⟨hp0, hp1, hx0, hx1, hsum_le⟩
      refine ⟨hp0, hp1, ?_⟩
      have hb₀0 : b₀ 0 = 0 := rfl
      have hb₀1 : b₀ 1 = 0 := rfl
      have hb₀2 : b₀ 2 = 1 := rfl
      have hb₁0 : b₁ 0 = 0 := rfl
      have hb₁1 : b₁ 1 = 0 := rfl
      have hb₁2 : b₁ 2 = 2 := rfl
      let s := p.1 0 + p.1 1
      rcases le_or_gt s (1 - p.2) with hs_le | hs_gt
      · refine ⟨p.1, 0, add_zero _, ?_, ?_⟩
        · exact fin_three_cases
            (by rw [hmul0, Pi.smul_apply, smul_eq_mul, hb₀0, mul_zero]; linarith)
            (by rw [hmul1, Pi.smul_apply, smul_eq_mul, hb₀1, mul_zero]; linarith)
            (by rw [hmul2, Pi.smul_apply, smul_eq_mul, hb₀2, mul_one]; exact hs_le)
        · exact fin_three_cases
            (by rw [hmul0]; simp [b₁]) (by rw [hmul1]; simp [b₁])
            (by rw [hmul2, Pi.smul_apply, smul_eq_mul, hb₁2]; simp only [Pi.zero_apply, add_zero]
                linarith)
      · have hs_pos : 0 < s := lt_of_le_of_lt (sub_nonneg.mpr hp1) hs_gt
        let r := (1 - p.2) / s
        have hr0 : 0 ≤ r := div_nonneg (sub_nonneg.mpr hp1) hs_pos.le
        have hr1 : r ≤ 1 := (div_le_one hs_pos).mpr hs_gt.le
        have hrs : r * s = 1 - p.2 := div_mul_cancel₀ _ hs_pos.ne'
        refine ⟨r • p.1, (1 - r) • p.1, ?_, ?_, ?_⟩
        · rw [← add_smul, add_sub_cancel, one_smul]
        · exact fin_three_cases
            (by rw [hmul0, Pi.smul_apply, smul_eq_mul, Pi.smul_apply, smul_eq_mul, hb₀0,
                  mul_zero, neg_nonpos]; exact mul_nonneg hr0 hx0)
            (by rw [hmul1, Pi.smul_apply, smul_eq_mul, Pi.smul_apply, smul_eq_mul, hb₀1,
                  mul_zero, neg_nonpos]; exact mul_nonneg hr0 hx1)
            (by rw [hmul2, Pi.smul_apply, smul_eq_mul, Pi.smul_apply, smul_eq_mul,
                  Pi.smul_apply, smul_eq_mul, hb₀2, mul_one]; linarith)
        · exact fin_three_cases
            (by rw [hmul0, Pi.smul_apply, smul_eq_mul, Pi.smul_apply, smul_eq_mul, hb₁0,
                  mul_zero, neg_nonpos]; exact mul_nonneg (sub_nonneg.mpr hr1) hx0)
            (by rw [hmul1, Pi.smul_apply, smul_eq_mul, Pi.smul_apply, smul_eq_mul, hb₁1,
                  mul_zero, neg_nonpos]; exact mul_nonneg (sub_nonneg.mpr hr1) hx1)
            (by rw [hmul2, Pi.smul_apply, smul_eq_mul, Pi.smul_apply, smul_eq_mul,
                  Pi.smul_apply, smul_eq_mul, hb₁2]
                have hrem : (1 - r) * s = s - (1 - p.2) := by
                  calc
                    (1 - r) * s = s - r * s := by ring
                    _ = s - (1 - p.2) := by rw [hrs]
                linarith)
  have htight : IsTightFormulation
      (binaryDisjunction (A.halfspacePolyhedron b₀) (A.halfspacePolyhedron b₁))
      (balasPerspectiveSet A b₀ A b₁) :=
    isTightFormulation_iff.mpr heq
  let bigMLP : Set ((Fin 2 → ℝ) × ℝ) :=
    {p | 0 ≤ p.2 ∧ p.2 ≤ 1 ∧ 0 ≤ p.1 0 ∧ 0 ≤ p.1 1 ∧ p.1 0 + p.1 1 ≤ 2}
  have hbig_sub :
      binaryDisjunction (A.halfspacePolyhedron b₀) (A.halfspacePolyhedron b₁) ⊆ bigMLP := by
    intro p hp
    rcases mem_binaryDisjunction_iff.mp hp with ⟨hx₀, hp0⟩ | ⟨hx₁, hp1⟩
    · rw [Matrix.mem_halfspacePolyhedron_iff] at hx₀
      have h0 : -p.1 0 ≤ 0 := by simpa [hmul0, b₀] using hx₀ 0
      have h1 : -p.1 1 ≤ 0 := by simpa [hmul1, b₀] using hx₀ 1
      have h2 : p.1 0 + p.1 1 ≤ 1 := by simpa [hmul2, b₀] using hx₀ 2
      exact ⟨hp0 ▸ le_rfl, hp0 ▸ zero_le_one, by linarith, by linarith, by linarith⟩
    · rw [Matrix.mem_halfspacePolyhedron_iff] at hx₁
      have h0 : -p.1 0 ≤ 0 := by simpa [hmul0, b₁] using hx₁ 0
      have h1 : -p.1 1 ≤ 0 := by simpa [hmul1, b₁] using hx₁ 1
      have h2 : p.1 0 + p.1 1 ≤ 2 := by simpa [hmul2, b₁] using hx₁ 2
      exact ⟨hp1 ▸ zero_le_one, hp1 ▸ le_rfl, by linarith, by linarith, h2⟩
  have hbig_conv : Convex ℝ bigMLP := by
    rintro p hp q hq a b ha hb hab
    simp only [bigMLP, Set.mem_ofPred_eq, Prod.fst_add, Prod.snd_add, Pi.add_apply] at hp hq ⊢
    refine ⟨add_nonneg (mul_nonneg ha hp.1) (mul_nonneg hb hq.1), ?_,
      add_nonneg (mul_nonneg ha hp.2.2.1) (mul_nonneg hb hq.2.2.1),
      add_nonneg (mul_nonneg ha hp.2.2.2.1) (mul_nonneg hb hq.2.2.2.1), ?_⟩
    · calc
        a * p.2 + b * q.2 ≤ a * 1 + b * 1 :=
          add_le_add (mul_le_mul_of_nonneg_left hp.2.1 ha) (mul_le_mul_of_nonneg_left hq.2.1 hb)
        _ = 1 := by linarith
    · calc
        (a * p.1 0 + b * q.1 0) + (a * p.1 1 + b * q.1 1) =
            a * (p.1 0 + p.1 1) + b * (q.1 0 + q.1 1) := by ring
        _ ≤ a * 2 + b * 2 :=
          add_le_add (mul_le_mul_of_nonneg_left hp.2.2.2.2 ha)
            (mul_le_mul_of_nonneg_left hq.2.2.2.2 hb)
        _ = 2 := by linarith
  have hsep : ∃ p ∈ bigMLP, p ∉ balasPerspectiveSet A b₀ A b₁ := by
    refine ⟨(fun i ↦ if i = 0 then 2 else 0, 0),
      ⟨le_rfl, zero_le_one, by norm_num, by norm_num, by norm_num⟩, ?_⟩
    rw [hproj, Set.mem_ofPred_eq]
    norm_num
  exact ⟨heq, htight, hproj, htight.isTighterFormulation_of_exists hbig_sub hbig_conv hsep⟩

/-- Positive and negative witnesses for `exists_between_triple_iff` on `ℝ`. -/
theorem exists_between_triple_witnesses :
    (∃ t : ℝ, (0 : ℝ) ≤ t ∧ 1 / 2 ≤ t ∧ 1 / 3 ≤ t ∧ t ≤ 1 ∧ t ≤ 2 ∧ t ≤ 3 / 2) ∧
      ¬ (∃ t : ℝ, (0 : ℝ) ≤ t ∧ 2 ≤ t ∧ 1 / 3 ≤ t ∧ t ≤ 1 ∧ t ≤ 3 ∧ t ≤ 4) := by
  simp only [exists_between_triple_iff]
  constructor <;> norm_num

/-- Negative sharpness witness on `Fin 1 → ℝ`: the trivial-recession-cone hypothesis in
`convexHull_binaryDisjunction_halfspacePolyhedron_eq_balasPerspectiveSet` is strictly required.
Taking `P₀ = {0}` and `P₁ = [0, ∞)` (which has nontrivial recession ray `1`), the point
`(fun _ ↦ 1, 0)` belongs to `balasPerspectiveSet A₀ b₀ A₁ b₁` but lies outside
`convexHull ℝ (binaryDisjunction P₀ P₁)`. -/
theorem unboundedRay_balasPerspective_sharpness_fin1 :
    let A₀ : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 0 then 1 else -1
    let b₀ : Fin 2 → ℝ := 0
    let A₁ : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ -1
    let b₁ : Fin 1 → ℝ := 0
    let P₀ := A₀.halfspacePolyhedron b₀
    let P₁ := A₁.halfspacePolyhedron b₁
    P₀.Nonempty ∧ P₁.Nonempty ∧
      (fun _ : Fin 1 ↦ (1 : ℝ), (0 : ℝ)) ∈ balasPerspectiveSet A₀ b₀ A₁ b₁ ∧
      (fun _ : Fin 1 ↦ (1 : ℝ), (0 : ℝ)) ∉ convexHull ℝ (binaryDisjunction P₀ P₁) ∧
      convexHull ℝ (binaryDisjunction P₀ P₁) ≠ balasPerspectiveSet A₀ b₀ A₁ b₁ := by
  let A₀ : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 0 then 1 else -1
  let b₀ : Fin 2 → ℝ := 0
  let A₁ : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ -1
  let b₁ : Fin 1 → ℝ := 0
  have hmul₀0 (y : Fin 1 → ℝ) : (A₀ *ᵥ y) 0 = y 0 := by simp [A₀, Matrix.mulVec, dotProduct]
  have hmul₀1 (y : Fin 1 → ℝ) : (A₀ *ᵥ y) 1 = -y 0 := by simp [A₀, Matrix.mulVec, dotProduct]
  have hmul₁ (y : Fin 1 → ℝ) : (A₁ *ᵥ y) 0 = -y 0 := by simp [A₁, Matrix.mulVec, dotProduct]
  have hne₀ : (A₀.halfspacePolyhedron b₀).Nonempty := by
    refine ⟨0, ?_⟩
    rw [Matrix.mem_halfspacePolyhedron_iff]
    exact fin_two_cases (by simp [hmul₀0, b₀]) (by simp [hmul₀1, b₀])
  have hne₁ : (A₁.halfspacePolyhedron b₁).Nonempty := by
    refine ⟨0, ?_⟩
    rw [Matrix.mem_halfspacePolyhedron_iff]
    intro i
    fin_cases i
    simp [hmul₁, b₁]
  have hmem_persp : (fun _ : Fin 1 ↦ (1 : ℝ), (0 : ℝ)) ∈ balasPerspectiveSet A₀ b₀ A₁ b₁ := by
    refine mem_balasPerspectiveSet_iff.mpr ⟨le_rfl, zero_le_one, 0, fun _ ↦ 1, zero_add _, ?_, ?_⟩
    · exact fin_two_cases (by simp [hmul₀0, b₀]) (by simp [hmul₀1, b₀])
    · intro i
      fin_cases i
      simp [hmul₁, b₁]
  have hnot_mem_hull :
      (fun _ : Fin 1 ↦ (1 : ℝ), (0 : ℝ)) ∉
        convexHull ℝ
          (binaryDisjunction (A₀.halfspacePolyhedron b₀) (A₁.halfspacePolyhedron b₁)) := by
    rw [convexHull_binaryDisjunction_eq_balasJoin
      (A₀.convex_halfspacePolyhedron b₀) (A₁.convex_halfspacePolyhedron b₁) hne₀ hne₁,
      mem_balasJoin_iff]
    rintro ⟨_, _, x₀, hx₀, x₁, _, heq_fst⟩
    rw [Matrix.mem_halfspacePolyhedron_iff] at hx₀
    have hle : x₀ 0 ≤ 0 := by simpa [hmul₀0, b₀] using hx₀ 0
    have hev := congrFun heq_fst 0
    simp only [sub_zero, one_smul, zero_smul, add_zero] at hev
    linarith
  refine ⟨hne₀, hne₁, hmem_persp, hnot_mem_hull, fun heq ↦ hnot_mem_hull (heq ▸ hmem_persp)⟩

end Witnesses

end Optimization
