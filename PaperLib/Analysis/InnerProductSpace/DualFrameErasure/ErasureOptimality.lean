module

public import PaperLib.Analysis.InnerProductSpace.DualFrameErasure.DualFrame

/-!
# Weighted One-Erasure Error, Subspace Splitting Optimality, and Trace Rigidity

Worst-case weighted single-erasure reconstruction error `erasureError1` over finite dual frame pairs
in inner product spaces over `𝕜` (`[RCLike 𝕜]`), `1`-erasure optimal dual frames, maximal and
sub-maximal canonical Parseval weight sets and subspaces, the subspace-disjointness optimality
criterion for the canonical dual frame, the harmonic-sum trace lower bound and equality rigidity,
emptiness of the sub-maximal index set under normalized weights and complement linear independence,
probabilistic channel erasure weight laws, and concrete `2`-dimensional positive and negative
benchmark witnesses.

## Main declarations & source correspondence

* `def:weighted-one-erasure`:
  `PaperLib.FiniteFrame.erasureError1`, `PaperLib.FiniteFrame.erasureError1_def`,
  `PaperLib.FiniteFrame.le_erasureError1`, `PaperLib.FiniteFrame.erasureError1_le_iff`,
  `PaperLib.FiniteFrame.exists_eq_erasureError1`, `PaperLib.FiniteFrame.erasureError1_nonneg`,
  `PaperLib.FiniteFrame.erasureError1_comm`, `PaperLib.FiniteFrame.IsOptimalDual1`,
  `PaperLib.FiniteFrame.isOptimalDual1_def`, `PaperLib.FiniteFrame.isOptimalDual1_iff`,
  `PaperLib.FiniteFrame.IsOptimalDual1.isDual`,
  `PaperLib.FiniteFrame.IsOptimalDual1.erasureError1_le`,
  `PaperLib.FiniteFrame.IsOptimalDual1.erasureError1_eq_of_isOptimalDual1`,
  `PaperLib.FiniteFrame.isOptimalDual1_iff_erasureError1_eq`,
  `PaperLib.FiniteFrame.isOptimalDual1_iff_isLeast`,
  `PaperLib.FiniteFrame.maxWeightedParsevalNorm`,
  `PaperLib.FiniteFrame.maxWeightedParsevalNorm_def`,
  `PaperLib.FiniteFrame.le_maxWeightedParsevalNorm`,
  `PaperLib.FiniteFrame.maxWeightedParsevalNorm_le_iff`,
  `PaperLib.FiniteFrame.maxWeightedParsevalNorm_nonneg`,
  `PaperLib.FiniteFrame.maxWeightSet`, `PaperLib.FiniteFrame.maxWeightSet_def`,
  `PaperLib.FiniteFrame.mem_maxWeightSet_iff`, `PaperLib.FiniteFrame.subMaxWeightSet`,
  `PaperLib.FiniteFrame.subMaxWeightSet_def`, `PaperLib.FiniteFrame.mem_subMaxWeightSet_iff`,
  `PaperLib.FiniteFrame.mem_subMaxWeightSet_iff_lt`,
  `PaperLib.FiniteFrame.disjoint_maxWeightSet_subMaxWeightSet`,
  `PaperLib.FiniteFrame.maxWeightSet_union_subMaxWeightSet`,
  `PaperLib.FiniteFrame.maxWeightSpan`, `PaperLib.FiniteFrame.maxWeightSpan_def`,
  `PaperLib.FiniteFrame.mem_maxWeightSpan_of_mem`,
  `PaperLib.FiniteFrame.subMaxWeightSpan`, `PaperLib.FiniteFrame.subMaxWeightSpan_def`,
  `PaperLib.FiniteFrame.mem_subMaxWeightSpan_of_mem`,
  `PaperLib.FiniteFrame.maxWeightSpan_sup_subMaxWeightSpan`.
* `prop:canonical-dual-erasure-error`:
  `PaperLib.FiniteFrame.maxWeightSet_nonempty`,
  `PaperLib.FiniteFrame.IsFrame.maxWeightSpan_sup_subMaxWeightSpan`,
  `PaperLib.FiniteFrame.erasureError1_canonicalDual`,
  `PaperLib.FiniteFrame.mul_inner_canonicalDual_eq_sq_of_mem_maxWeightSet`,
  `PaperLib.FiniteFrame.IsTight.subMaxWeightSet_eq_empty_iff`.
* `thm:canonical-dual-optimal-of-disjoint`:
  `PaperLib.FiniteFrame.sum_maxWeightSet_eq_zero_of_disjoint`,
  `PaperLib.FiniteFrame.IsFrame.maxWeightedParsevalNorm_sq_le_erasureError1_of_disjoint`,
  `PaperLib.FiniteFrame.IsFrame.isOptimalDual1_canonicalDual_of_disjoint`.
* `thm:trace-lower-bound-and-equality`:
  `PaperLib.FiniteFrame.finrank_pos_of_sum_inv_eq`,
  `PaperLib.FiniteFrame.IsDual.one_le_erasureError1`,
  `PaperLib.FiniteFrame.IsDual.erasureError1_eq_one_iff`,
  `PaperLib.FiniteFrame.IsDual.im_eq_zero_and_re_nonneg_of_erasureError1_eq_one`,
  `PaperLib.FiniteFrame.isOptimalDual1_of_erasureError1_eq_one`,
  `PaperLib.FiniteFrame.isOptimalDual1_iff_forall_mul_inner_eq_one`,
  `PaperLib.FiniteFrame.IsFrame.isOptimalDual1_iff_forall_mul_inner_eq_one`.
* `thm:submax-empty-of-disjoint-indep`:
  `PaperLib.FiniteFrame.IsFrame.inner_canonicalDual_eq_ite_of_disjoint_of_linearIndependent`,
  `PaperLib.FiniteFrame.IsFrame.norm_canonicalParseval_sq_eq_one_of_mem_subMaxWeightSet`,
  `PaperLib.FiniteFrame.IsFrame.subMaxWeightSet_eq_empty_of_disjoint_of_linearIndependent`.
* `prop:probabilistic-erasure-weights`:
  `PaperLib.FiniteFrame.probErasureWeight`, `PaperLib.FiniteFrame.probErasureWeight_def`,
  `PaperLib.FiniteFrame.probErasureWeight_apply`, `PaperLib.FiniteFrame.sum_pos_of_lt_sum`,
  `PaperLib.FiniteFrame.probErasureWeight_pos`, `PaperLib.FiniteFrame.sum_inv_probErasureWeight`,
  `PaperLib.FiniteFrame.probErasureWeight_le_probErasureWeight_iff`,
  `PaperLib.FiniteFrame.probErasureWeight_lt_probErasureWeight_iff`,
  `PaperLib.FiniteFrame.one_le_probErasureWeight_iff`,
  `PaperLib.FiniteFrame.one_le_probErasureWeight_of_lt_card`.
* `prop:dual-frame-erasure-witnesses`:
  `PaperLib.FiniteFrame.tightErasureFrameFinTwo`,
  `PaperLib.FiniteFrame.tightErasureFrameFinTwo_def`,
  `PaperLib.FiniteFrame.tightErasureWeights`,
  `PaperLib.FiniteFrame.tightErasureWeights_def`,
  `PaperLib.FiniteFrame.optimalDualFamilyFinTwo`,
  `PaperLib.FiniteFrame.optimalDualFamilyFinTwo_def`,
  `PaperLib.FiniteFrame.tightErasureWeights_eq_probErasureWeight`,
  `PaperLib.FiniteFrame.sum_inv_tightErasureWeights`,
  `PaperLib.FiniteFrame.isTight_tightErasureFrameFinTwo`,
  `PaperLib.FiniteFrame.subMaxWeightSet_tightErasureFrameFinTwo`,
  `PaperLib.FiniteFrame.erasureError1_tightErasureFrameFinTwo_canonicalDual`,
  `PaperLib.FiniteFrame.isOptimalDual1_optimalDualFamilyFinTwo`,
  `PaperLib.FiniteFrame.isOptimalDual1_tightErasureFrameFinTwo_iff`,
  `PaperLib.FiniteFrame.injective_optimalDualFamilyFinTwo`,
  `PaperLib.FiniteFrame.not_subsingleton_optimalDual1_tightErasureFrameFinTwo`,
  `PaperLib.FiniteFrame.suboptimalCanonicalFrameFinTwo`,
  `PaperLib.FiniteFrame.betterDualFinTwo`,
  `PaperLib.FiniteFrame.isDual_suboptimalCanonicalFrameFinTwo_betterDual`,
  `PaperLib.FiniteFrame.isFrame_suboptimalCanonicalFrameFinTwo`,
  `PaperLib.FiniteFrame.canonicalDual_suboptimalCanonicalFrameFinTwo`,
  `PaperLib.FiniteFrame.not_disjoint_maxWeightSpan_suboptimalCanonicalFrameFinTwo`,
  `PaperLib.FiniteFrame.erasureError1_suboptimalCanonicalFrameFinTwo_canonicalDual`,
  `PaperLib.FiniteFrame.erasureError1_suboptimalCanonicalFrameFinTwo_betterDual`,
  `PaperLib.FiniteFrame.erasureError1_betterDualFinTwo_lt_canonicalDual`,
  `PaperLib.FiniteFrame.not_isOptimalDual1_canonicalDual_suboptimalCanonicalFrameFinTwo`.
-/

public section
noncomputable section

open Module (finrank)
open scoped InnerProductSpace InnerProduct

namespace PaperLib.FiniteFrame

open _root_.FiniteFrame

/-! ### Weighted `1`-Erasure Error, Optimal Duals, and Canonical Maximal Splitting -/

section ErasureErrorAndOptimalDual

variable {𝕜 E ι : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [Fintype ι] [Nonempty ι]

variable (𝕜) in
/-- Worst-case `q`-weighted single-erasure reconstruction error
`max_{i ∈ ι} q i * ‖⟪Φ i, Ψ i⟫_𝕜‖` of a pair of finite families `(Φ, Ψ)` over a nonempty finite
index type `ι`. -/
@[expose]
def erasureError1 (q : ι → ℝ) (Φ Ψ : ι → E) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun i ↦ q i * ‖⟪Φ i, Ψ i⟫_𝕜‖

variable (𝕜) in
/-- Definitional equation for `PaperLib.FiniteFrame.erasureError1`. -/
theorem erasureError1_def (q : ι → ℝ) (Φ Ψ : ι → E) :
    erasureError1 𝕜 q Φ Ψ =
      Finset.univ.sup' Finset.univ_nonempty fun i ↦ q i * ‖⟪Φ i, Ψ i⟫_𝕜‖ := rfl

variable (𝕜) in
/-- Each weighted diagonal cross-Gram modulus `q i * ‖⟪Φ i, Ψ i⟫_𝕜‖` is bounded above by
`erasureError1 𝕜 q Φ Ψ`. -/
theorem le_erasureError1 (q : ι → ℝ) (Φ Ψ : ι → E) (i : ι) :
    q i * ‖⟪Φ i, Ψ i⟫_𝕜‖ ≤ erasureError1 𝕜 q Φ Ψ :=
  Finset.le_sup' (fun j ↦ q j * ‖⟪Φ j, Ψ j⟫_𝕜‖) (Finset.mem_univ i)

/-- `erasureError1 𝕜 q Φ Ψ` is bounded above by `B` if and only if every coordinate error
`q i * ‖⟪Φ i, Ψ i⟫_𝕜‖` is bounded above by `B`. -/
@[grind =]
theorem erasureError1_le_iff {q : ι → ℝ} {Φ Ψ : ι → E} {B : ℝ} :
    erasureError1 𝕜 q Φ Ψ ≤ B ↔ ∀ i : ι, q i * ‖⟪Φ i, Ψ i⟫_𝕜‖ ≤ B := by
  simp [erasureError1_def]

variable (𝕜) in
/-- There exists an index `i : ι` attaining the maximum `erasureError1 𝕜 q Φ Ψ`. -/
theorem exists_eq_erasureError1 (q : ι → ℝ) (Φ Ψ : ι → E) :
    ∃ i : ι, q i * ‖⟪Φ i, Ψ i⟫_𝕜‖ = erasureError1 𝕜 q Φ Ψ := by
  obtain ⟨i, _, hi⟩ :=
    Finset.exists_mem_eq_sup' Finset.univ_nonempty fun j ↦ q j * ‖⟪Φ j, Ψ j⟫_𝕜‖
  exact ⟨i, hi.symm⟩

variable (𝕜) in
/-- Nonnegativity of `erasureError1 𝕜 q Φ Ψ` under nonnegative weights `0 ≤ q i`. -/
theorem erasureError1_nonneg {q : ι → ℝ} (hq : ∀ i, 0 ≤ q i) (Φ Ψ : ι → E) :
    0 ≤ erasureError1 𝕜 q Φ Ψ := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  exact (mul_nonneg (hq i₀) (norm_nonneg _)).trans (le_erasureError1 𝕜 q Φ Ψ i₀)

variable (𝕜) in
/-- Symmetry of `erasureError1` in the pair `(Φ, Ψ)`. -/
theorem erasureError1_comm (q : ι → ℝ) (Φ Ψ : ι → E) :
    erasureError1 𝕜 q Φ Ψ = erasureError1 𝕜 q Ψ Φ := by
  simp only [erasureError1_def]
  refine Finset.sup'_congr Finset.univ_nonempty rfl fun i _ ↦ ?_
  rw [norm_inner_symm]

variable (𝕜) in
/-- A family `Ψ : ι → E` is a `1`-erasure optimal dual of `Φ` with respect to weights `q` if
`(Φ, Ψ)` is a dual frame pair and `erasureError1 𝕜 q Φ Ψ ≤ erasureError1 𝕜 q Φ Ψ'` for every dual
`Ψ'` of `Φ`. -/
@[expose]
def IsOptimalDual1 (q : ι → ℝ) (Φ Ψ : ι → E) : Prop :=
  IsDual 𝕜 Φ Ψ ∧ ∀ Ψ' : ι → E, IsDual 𝕜 Φ Ψ' → erasureError1 𝕜 q Φ Ψ ≤ erasureError1 𝕜 q Φ Ψ'

variable (𝕜) in
/-- Definitional equation for `PaperLib.FiniteFrame.IsOptimalDual1`. -/
theorem isOptimalDual1_def (q : ι → ℝ) (Φ Ψ : ι → E) :
    IsOptimalDual1 𝕜 q Φ Ψ = (IsDual 𝕜 Φ Ψ ∧
      ∀ Ψ' : ι → E, IsDual 𝕜 Φ Ψ' → erasureError1 𝕜 q Φ Ψ ≤ erasureError1 𝕜 q Φ Ψ') := rfl

/-- Characterization of `PaperLib.FiniteFrame.IsOptimalDual1`. -/
@[grind =]
theorem isOptimalDual1_iff {q : ι → ℝ} {Φ Ψ : ι → E} :
    IsOptimalDual1 𝕜 q Φ Ψ ↔ IsDual 𝕜 Φ Ψ ∧
      ∀ Ψ' : ι → E, IsDual 𝕜 Φ Ψ' → erasureError1 𝕜 q Φ Ψ ≤ erasureError1 𝕜 q Φ Ψ' := Iff.rfl

/-- Every `1`-erasure optimal dual `Ψ` of `Φ` forms a dual pair `(Φ, Ψ)`. -/
theorem IsOptimalDual1.isDual {q : ι → ℝ} {Φ Ψ : ι → E} (h : IsOptimalDual1 𝕜 q Φ Ψ) :
    IsDual 𝕜 Φ Ψ := h.1

/-- An optimal dual minimizes `erasureError1 𝕜 q Φ` among all duals of `Φ`. -/
theorem IsOptimalDual1.erasureError1_le {q : ι → ℝ} {Φ Ψ Ψ' : ι → E}
    (h : IsOptimalDual1 𝕜 q Φ Ψ) (h' : IsDual 𝕜 Φ Ψ') :
    erasureError1 𝕜 q Φ Ψ ≤ erasureError1 𝕜 q Φ Ψ' := h.2 Ψ' h'

/-- Any two `1`-erasure optimal duals of `Φ` with respect to `q` have equal `erasureError1`. -/
theorem IsOptimalDual1.erasureError1_eq_of_isOptimalDual1 {q : ι → ℝ} {Φ Ψ₁ Ψ₂ : ι → E}
    (h₁ : IsOptimalDual1 𝕜 q Φ Ψ₁) (h₂ : IsOptimalDual1 𝕜 q Φ Ψ₂) :
    erasureError1 𝕜 q Φ Ψ₁ = erasureError1 𝕜 q Φ Ψ₂ :=
  le_antisymm (h₁.erasureError1_le h₂.isDual) (h₂.erasureError1_le h₁.isDual)

/-- Given a reference `1`-erasure optimal dual `Ψ₀`, a family `Ψ` is `1`-erasure optimal if and
only if `Ψ` is dual to `Φ` and attains the same erasure error as `Ψ₀`. -/
theorem isOptimalDual1_iff_erasureError1_eq {q : ι → ℝ} {Φ Ψ Ψ₀ : ι → E}
    (h₀ : IsOptimalDual1 𝕜 q Φ Ψ₀) :
    IsOptimalDual1 𝕜 q Φ Ψ ↔
      IsDual 𝕜 Φ Ψ ∧ erasureError1 𝕜 q Φ Ψ = erasureError1 𝕜 q Φ Ψ₀ := by
  refine ⟨fun h ↦ ⟨h.isDual, h.erasureError1_eq_of_isOptimalDual1 h₀⟩, fun ⟨hΨ, heq⟩ ↦ ⟨hΨ, ?_⟩⟩
  intro Ψ' hΨ'
  rw [heq]
  exact h₀.erasureError1_le hΨ'

/-- Order-theoretic characterization of `IsOptimalDual1` via `IsLeast` on the image of the set of
dual frames under `erasureError1 𝕜 q Φ`. -/
theorem isOptimalDual1_iff_isLeast {q : ι → ℝ} {Φ Ψ : ι → E} :
    IsOptimalDual1 𝕜 q Φ Ψ ↔
      IsDual 𝕜 Φ Ψ ∧
        IsLeast (erasureError1 𝕜 q Φ '' {Ψ' | IsDual 𝕜 Φ Ψ'}) (erasureError1 𝕜 q Φ Ψ) := by
  refine ⟨fun h ↦ ⟨h.isDual, ⟨Ψ, h.isDual, rfl⟩, ?_⟩, fun ⟨hΨ, _, hlb⟩ ↦ ⟨hΨ, fun Ψ' hΨ' ↦ ?_⟩⟩
  · rintro _ ⟨Ψ', hΨ', rfl⟩
    exact h.erasureError1_le hΨ'
  · exact hlb ⟨Ψ', hΨ', rfl⟩

end ErasureErrorAndOptimalDual

/-! ### Canonical Parseval Maximal-Weight Invariants and Tight-Frame Exhaustion -/

section MaximalWeightSubspaces

variable {𝕜 E ι : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [CompleteSpace E] [Algebra ℝ (E →L[𝕜] E)] [IsScalarTower ℝ 𝕜 (E →L[𝕜] E)]
  [Fintype ι] [Nonempty ι]

variable (𝕜) in
/-- Maximal `√q`-weighted canonical Parseval norm
`c = max_{i ∈ ι} √(q i) * ‖canonicalParseval 𝕜 Φ i‖` of `Φ : ι → E` (intended for nonnegative
weights `0 ≤ q i`, with `Real.sqrt` totalized to `0` on nonpositive inputs). -/
@[expose]
def maxWeightedParsevalNorm (q : ι → ℝ) (Φ : ι → E) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun i ↦ Real.sqrt (q i) * ‖canonicalParseval 𝕜 Φ i‖

variable (𝕜) in
/-- Definitional equation for `PaperLib.FiniteFrame.maxWeightedParsevalNorm`. -/
theorem maxWeightedParsevalNorm_def (q : ι → ℝ) (Φ : ι → E) :
    maxWeightedParsevalNorm 𝕜 q Φ =
      Finset.univ.sup' Finset.univ_nonempty fun i ↦
        Real.sqrt (q i) * ‖canonicalParseval 𝕜 Φ i‖ := rfl

variable (𝕜) in
/-- Each weighted canonical Parseval norm `√(q i) * ‖canonicalParseval 𝕜 Φ i‖` is bounded above by
`maxWeightedParsevalNorm 𝕜 q Φ`. -/
theorem le_maxWeightedParsevalNorm (q : ι → ℝ) (Φ : ι → E) (i : ι) :
    Real.sqrt (q i) * ‖canonicalParseval 𝕜 Φ i‖ ≤ maxWeightedParsevalNorm 𝕜 q Φ :=
  Finset.le_sup' (fun j ↦ Real.sqrt (q j) * ‖canonicalParseval 𝕜 Φ j‖) (Finset.mem_univ i)

/-- `maxWeightedParsevalNorm 𝕜 q Φ` is at most `B` if and only if every
`√(q i) * ‖canonicalParseval 𝕜 Φ i‖` is at most `B`. -/
@[grind =]
theorem maxWeightedParsevalNorm_le_iff {q : ι → ℝ} {Φ : ι → E} {B : ℝ} :
    maxWeightedParsevalNorm 𝕜 q Φ ≤ B ↔
      ∀ i : ι, Real.sqrt (q i) * ‖canonicalParseval 𝕜 Φ i‖ ≤ B := by
  simp [maxWeightedParsevalNorm_def]

variable (𝕜) in
/-- `maxWeightedParsevalNorm 𝕜 q Φ` is nonnegative (for intended weights `0 ≤ q i`, and
unconditionally via `0 ≤ Real.sqrt (q i)`). -/
theorem maxWeightedParsevalNorm_nonneg (q : ι → ℝ) (Φ : ι → E) :
    0 ≤ maxWeightedParsevalNorm 𝕜 q Φ := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  exact (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)).trans
    (le_maxWeightedParsevalNorm 𝕜 q Φ i₀)

variable (𝕜) in
/-- The maximal-weight index set `Λ₁ = {i : ι | √(q i) * ‖canonicalParseval 𝕜 Φ i‖ = c}`. -/
@[expose]
def maxWeightSet (q : ι → ℝ) (Φ : ι → E) : Set ι :=
  {i : ι | Real.sqrt (q i) * ‖canonicalParseval 𝕜 Φ i‖ = maxWeightedParsevalNorm 𝕜 q Φ}

variable (𝕜) in
/-- Definitional equation for `PaperLib.FiniteFrame.maxWeightSet`. -/
theorem maxWeightSet_def (q : ι → ℝ) (Φ : ι → E) :
    maxWeightSet 𝕜 q Φ =
      {i : ι | Real.sqrt (q i) * ‖canonicalParseval 𝕜 Φ i‖ = maxWeightedParsevalNorm 𝕜 q Φ} := rfl

/-- Membership characterization for `maxWeightSet 𝕜 q Φ`. -/
@[simp, grind =]
theorem mem_maxWeightSet_iff {q : ι → ℝ} {Φ : ι → E} {i : ι} :
    i ∈ maxWeightSet 𝕜 q Φ ↔
      Real.sqrt (q i) * ‖canonicalParseval 𝕜 Φ i‖ = maxWeightedParsevalNorm 𝕜 q Φ := Iff.rfl

variable (𝕜) in
/-- The sub-maximal index set `Λ₂ = (maxWeightSet 𝕜 q Φ)ᶜ`. -/
@[expose]
def subMaxWeightSet (q : ι → ℝ) (Φ : ι → E) : Set ι :=
  (maxWeightSet 𝕜 q Φ)ᶜ

variable (𝕜) in
/-- Definitional equation for `PaperLib.FiniteFrame.subMaxWeightSet`. -/
theorem subMaxWeightSet_def (q : ι → ℝ) (Φ : ι → E) :
    subMaxWeightSet 𝕜 q Φ = (maxWeightSet 𝕜 q Φ)ᶜ := rfl

/-- Membership characterization for `subMaxWeightSet 𝕜 q Φ` by disequality with
`maxWeightedParsevalNorm 𝕜 q Φ`. -/
@[simp, grind =]
theorem mem_subMaxWeightSet_iff {q : ι → ℝ} {Φ : ι → E} {i : ι} :
    i ∈ subMaxWeightSet 𝕜 q Φ ↔
      Real.sqrt (q i) * ‖canonicalParseval 𝕜 Φ i‖ ≠ maxWeightedParsevalNorm 𝕜 q Φ := by
  rw [subMaxWeightSet_def, Set.mem_compl_iff, mem_maxWeightSet_iff]

/-- Strict-inequality characterization of `subMaxWeightSet 𝕜 q Φ`: an index lies in `Λ₂` if and
only if its weighted canonical Parseval norm is strictly below `maxWeightedParsevalNorm 𝕜 q Φ`. -/
theorem mem_subMaxWeightSet_iff_lt {q : ι → ℝ} {Φ : ι → E} {i : ι} :
    i ∈ subMaxWeightSet 𝕜 q Φ ↔
      Real.sqrt (q i) * ‖canonicalParseval 𝕜 Φ i‖ < maxWeightedParsevalNorm 𝕜 q Φ := by
  rw [mem_subMaxWeightSet_iff]
  exact ⟨fun hne ↦ lt_of_le_of_ne (le_maxWeightedParsevalNorm 𝕜 q Φ i) hne, ne_of_lt⟩

variable (𝕜) in
/-- `maxWeightSet 𝕜 q Φ` and `subMaxWeightSet 𝕜 q Φ` are disjoint sets of indices. -/
theorem disjoint_maxWeightSet_subMaxWeightSet (q : ι → ℝ) (Φ : ι → E) :
    Disjoint (maxWeightSet 𝕜 q Φ) (subMaxWeightSet 𝕜 q Φ) :=
  disjoint_compl_right

variable (𝕜) in
/-- `maxWeightSet 𝕜 q Φ` and `subMaxWeightSet 𝕜 q Φ` partition `Set.univ`. -/
theorem maxWeightSet_union_subMaxWeightSet (q : ι → ℝ) (Φ : ι → E) :
    maxWeightSet 𝕜 q Φ ∪ subMaxWeightSet 𝕜 q Φ = Set.univ :=
  Set.union_compl_self (maxWeightSet 𝕜 q Φ)

variable (𝕜) in
/-- The `𝕜`-linear subspace `H₁ = span_𝕜 (Φ '' maxWeightSet 𝕜 q Φ)` spanned by maximal-weight frame
vectors. -/
@[expose]
def maxWeightSpan (q : ι → ℝ) (Φ : ι → E) : Submodule 𝕜 E :=
  Submodule.span 𝕜 (Φ '' maxWeightSet 𝕜 q Φ)

variable (𝕜) in
/-- Definitional equation for `PaperLib.FiniteFrame.maxWeightSpan`. -/
theorem maxWeightSpan_def (q : ι → ℝ) (Φ : ι → E) :
    maxWeightSpan 𝕜 q Φ = Submodule.span 𝕜 (Φ '' maxWeightSet 𝕜 q Φ) := rfl

/-- If `i ∈ maxWeightSet 𝕜 q Φ`, then `Φ i ∈ maxWeightSpan 𝕜 q Φ`. -/
theorem mem_maxWeightSpan_of_mem {q : ι → ℝ} {Φ : ι → E} {i : ι} (hi : i ∈ maxWeightSet 𝕜 q Φ) :
    Φ i ∈ maxWeightSpan 𝕜 q Φ :=
  Submodule.subset_span ⟨i, hi, rfl⟩

variable (𝕜) in
/-- The `𝕜`-linear subspace `H₂ = span_𝕜 (Φ '' subMaxWeightSet 𝕜 q Φ)` spanned by sub-maximal frame
vectors. -/
@[expose]
def subMaxWeightSpan (q : ι → ℝ) (Φ : ι → E) : Submodule 𝕜 E :=
  Submodule.span 𝕜 (Φ '' subMaxWeightSet 𝕜 q Φ)

variable (𝕜) in
/-- Definitional equation for `PaperLib.FiniteFrame.subMaxWeightSpan`. -/
theorem subMaxWeightSpan_def (q : ι → ℝ) (Φ : ι → E) :
    subMaxWeightSpan 𝕜 q Φ = Submodule.span 𝕜 (Φ '' subMaxWeightSet 𝕜 q Φ) := rfl

/-- If `i ∈ subMaxWeightSet 𝕜 q Φ`, then `Φ i ∈ subMaxWeightSpan 𝕜 q Φ`. -/
theorem mem_subMaxWeightSpan_of_mem {q : ι → ℝ} {Φ : ι → E} {i : ι}
    (hi : i ∈ subMaxWeightSet 𝕜 q Φ) :
    Φ i ∈ subMaxWeightSpan 𝕜 q Φ :=
  Submodule.subset_span ⟨i, hi, rfl⟩

variable (𝕜) in
/-- The supremum `H₁ ⊔ H₂` of the maximal and sub-maximal spans equals `span_𝕜 (Set.range Φ)`. -/
theorem maxWeightSpan_sup_subMaxWeightSpan (q : ι → ℝ) (Φ : ι → E) :
    maxWeightSpan 𝕜 q Φ ⊔ subMaxWeightSpan 𝕜 q Φ = Submodule.span 𝕜 (Set.range Φ) := by
  rw [maxWeightSpan_def, subMaxWeightSpan_def, ← Submodule.span_union, ← Set.image_union,
    maxWeightSet_union_subMaxWeightSet, Set.image_univ]

/-- For any finite frame `Φ`, the maximal and sub-maximal subspaces span the entire space `E`:
`maxWeightSpan 𝕜 q Φ ⊔ subMaxWeightSpan 𝕜 q Φ = ⊤`. -/
theorem IsFrame.maxWeightSpan_sup_subMaxWeightSpan {q : ι → ℝ} {Φ : ι → E} (hΦ : IsFrame 𝕜 Φ) :
    PaperLib.FiniteFrame.maxWeightSpan 𝕜 q Φ ⊔ subMaxWeightSpan 𝕜 q Φ = ⊤ := by
  rw [PaperLib.FiniteFrame.maxWeightSpan_sup_subMaxWeightSpan,
    (PaperLib.FiniteFrame.IsFrame.isDual_canonicalDual hΦ).span_range_left]

variable (𝕜) in
/-- The maximal-weight index set `maxWeightSet 𝕜 q Φ` is nonempty. -/
theorem maxWeightSet_nonempty (q : ι → ℝ) (Φ : ι → E) :
    (maxWeightSet 𝕜 q Φ).Nonempty := by
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    fun j ↦ Real.sqrt (q j) * ‖canonicalParseval 𝕜 Φ j‖
  exact ⟨i, hi.symm⟩

variable (𝕜) in
/-- **Canonical dual `1`-erasure error formula.** For nonnegative weights `0 ≤ q i`, the weighted
`1`-erasure error of `(Φ, canonicalDual 𝕜 Φ)` equals `maxWeightedParsevalNorm 𝕜 q Φ ^ 2`. -/
theorem erasureError1_canonicalDual {q : ι → ℝ} (hq : ∀ i, 0 ≤ q i) (Φ : ι → E) :
    erasureError1 𝕜 q Φ (canonicalDual 𝕜 Φ) = maxWeightedParsevalNorm 𝕜 q Φ ^ 2 := by
  have hterm : ∀ i : ι, q i * ‖⟪Φ i, canonicalDual 𝕜 Φ i⟫_𝕜‖ =
      (Real.sqrt (q i) * ‖canonicalParseval 𝕜 Φ i‖) ^ 2 := fun i ↦ by
    rw [norm_inner_canonicalDual_right, mul_pow, Real.sq_sqrt (hq i)]
  refine le_antisymm ?_ ?_
  · rw [erasureError1_le_iff]
    intro i
    rw [hterm i]
    exact pow_le_pow_left₀ (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
      (le_maxWeightedParsevalNorm 𝕜 q Φ i) 2
  · obtain ⟨i₀, hi₀⟩ := maxWeightSet_nonempty 𝕜 q Φ
    rw [← mem_maxWeightSet_iff.mp hi₀, ← hterm i₀]
    exact le_erasureError1 𝕜 q Φ (canonicalDual 𝕜 Φ) i₀

/-- On `maxWeightSet 𝕜 q Φ` under nonnegative weights `0 ≤ q i`, the weighted canonical diagonal
inner product `(q i : 𝕜) * ⟪Φ i, canonicalDual 𝕜 Φ i⟫_𝕜` equals
`((maxWeightedParsevalNorm 𝕜 q Φ ^ 2 : ℝ) : 𝕜)`. -/
theorem mul_inner_canonicalDual_eq_sq_of_mem_maxWeightSet {q : ι → ℝ} (hq : ∀ i, 0 ≤ q i)
    {Φ : ι → E} {i : ι} (hi : i ∈ maxWeightSet 𝕜 q Φ) :
    (q i : 𝕜) * ⟪Φ i, canonicalDual 𝕜 Φ i⟫_𝕜 = (maxWeightedParsevalNorm 𝕜 q Φ ^ 2 : 𝕜) := by
  rw [inner_canonicalDual_right, ← RCLike.ofReal_pow, ← RCLike.ofReal_mul, ← RCLike.ofReal_pow]
  congr 1
  rw [← Real.sq_sqrt (hq i), ← mul_pow, mem_maxWeightSet_iff.mp hi]

/-- **Tight-frame exhaustion of `maxWeightSet`.** For an `A`-tight frame `Φ`, the sub-maximal set
`subMaxWeightSet 𝕜 q Φ` is empty if and only if `√(q i) * ‖Φ i‖` is constant across `ι`. -/
theorem IsTight.subMaxWeightSet_eq_empty_iff {A : ℝ} {Φ : ι → E} (h : IsTight 𝕜 A Φ)
    {q : ι → ℝ} :
    subMaxWeightSet 𝕜 q Φ = ∅ ↔
      ∀ i j : ι, Real.sqrt (q i) * ‖Φ i‖ = Real.sqrt (q j) * ‖Φ j‖ := by
  have hsqrt_pos : 0 < Real.sqrt A := Real.sqrt_pos.mpr h.pos
  have hinv_ne : (Real.sqrt A)⁻¹ ≠ 0 := inv_ne_zero hsqrt_pos.ne'
  have hval : ∀ i : ι,
      Real.sqrt (q i) * ‖canonicalParseval 𝕜 Φ i‖ =
        (Real.sqrt A)⁻¹ * (Real.sqrt (q i) * ‖Φ i‖) := fun i ↦ by
    rw [PaperLib.FiniteFrame.IsTight.norm_canonicalParseval h i, mul_left_comm]
  rw [Set.eq_empty_iff_forall_notMem]
  simp only [mem_subMaxWeightSet_iff, not_not]
  refine ⟨fun hall i j ↦ ?_, fun hconst i ↦ ?_⟩
  · have hij : Real.sqrt (q i) * ‖canonicalParseval 𝕜 Φ i‖ =
        Real.sqrt (q j) * ‖canonicalParseval 𝕜 Φ j‖ := (hall i).trans (hall j).symm
    rw [hval i, hval j] at hij
    exact mul_left_cancel₀ hinv_ne hij
  · obtain ⟨i₀, hi₀⟩ := maxWeightSet_nonempty 𝕜 q Φ
    rw [mem_maxWeightSet_iff] at hi₀
    rw [← hi₀, hval i, hval i₀, hconst i i₀]

end MaximalWeightSubspaces

/-! ### Subspace-Disjointness Criterion for Canonical Dual Optimality -/

section SubspaceDisjointnessOptimality

attribute [local instance] Classical.propDecidable

variable {𝕜 E ι : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [CompleteSpace E] [Algebra ℝ (E →L[𝕜] E)] [IsScalarTower ℝ 𝕜 (E →L[𝕜] E)]
  [Fintype ι] [Nonempty ι]

private lemma sum_maxWeightSet_add_sum_subMaxWeightSet {M : Type*} [AddCommMonoid M]
    (q : ι → ℝ) (Φ : ι → E) (f : ι → M) :
    (∑ i : maxWeightSet 𝕜 q Φ, f i) + (∑ j : subMaxWeightSet 𝕜 q Φ, f j) = ∑ i : ι, f i := by
  have h₁ : ∑ i : maxWeightSet 𝕜 q Φ, f i =
      ∑ i ∈ Finset.univ.filter (· ∈ maxWeightSet 𝕜 q Φ), f i :=
    (Finset.sum_subtype _ (fun _ ↦ by simp) f).symm
  have h₂ : ∑ j : subMaxWeightSet 𝕜 q Φ, f j =
      ∑ j ∈ Finset.univ.filter (· ∉ maxWeightSet 𝕜 q Φ), f j :=
    (Finset.sum_subtype _ (fun j ↦ by simp [subMaxWeightSet_def]) f).symm
  rw [h₁, h₂, Finset.sum_filter_add_sum_filter_not]

/-- **Subspace-splitting zero-sum trace lemma.** If `maxWeightSpan 𝕜 q Φ` and
`subMaxWeightSpan 𝕜 q Φ` are disjoint and `∀ x, ∑ i, ⟪U i, x⟫_𝕜 • Φ i = 0`, then the synthesis sum
over `maxWeightSet 𝕜 q Φ` vanishes identically and `∑ i : maxWeightSet 𝕜 q Φ, ⟪Φ i, U i⟫_𝕜 = 0`
(with vanishing real part). -/
theorem sum_maxWeightSet_eq_zero_of_disjoint {q : ι → ℝ} {Φ U : ι → E}
    (hdisj : Disjoint (maxWeightSpan 𝕜 q Φ) (subMaxWeightSpan 𝕜 q Φ))
    (hU : ∀ x : E, ∑ i, ⟪U i, x⟫_𝕜 • Φ i = 0) :
    (∀ x : E, ∑ i : maxWeightSet 𝕜 q Φ, ⟪U i, x⟫_𝕜 • Φ i = 0) ∧
      (∑ i : maxWeightSet 𝕜 q Φ, ⟪Φ i, U i⟫_𝕜 = 0) ∧
      RCLike.re (∑ i : maxWeightSet 𝕜 q Φ, ⟪Φ i, U i⟫_𝕜) = 0 := by
  have hsmul : ∀ x : E, ∑ i : maxWeightSet 𝕜 q Φ, ⟪U i, x⟫_𝕜 • Φ i = 0 := fun x ↦ by
    have hsplit := sum_maxWeightSet_add_sum_subMaxWeightSet (𝕜 := 𝕜) q Φ fun i ↦ ⟪U i, x⟫_𝕜 • Φ i
    rw [hU x] at hsplit
    have hmem₁ : (∑ i : maxWeightSet 𝕜 q Φ, ⟪U i, x⟫_𝕜 • Φ i) ∈ maxWeightSpan 𝕜 q Φ :=
      Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (mem_maxWeightSpan_of_mem i.2)
    have hmem₂ : (∑ j : subMaxWeightSet 𝕜 q Φ, ⟪U j, x⟫_𝕜 • Φ j) ∈ subMaxWeightSpan 𝕜 q Φ :=
      Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (mem_subMaxWeightSpan_of_mem j.2)
    have heq_neg : (∑ i : maxWeightSet 𝕜 q Φ, ⟪U i, x⟫_𝕜 • Φ i) =
        -(∑ j : subMaxWeightSet 𝕜 q Φ, ⟪U j, x⟫_𝕜 • Φ j) := eq_neg_of_add_eq_zero_left hsplit
    have hmem₂' : (∑ i : maxWeightSet 𝕜 q Φ, ⟪U i, x⟫_𝕜 • Φ i) ∈ subMaxWeightSpan 𝕜 q Φ := by
      rw [heq_neg]
      exact Submodule.neg_mem _ hmem₂
    exact Submodule.disjoint_def.mp hdisj _ hmem₁ hmem₂'
  exact ⟨hsmul, sum_inner_eq_zero_of_forall_sum_inner_smul_eq_zero hsmul,
    re_sum_inner_eq_zero_of_forall_sum_inner_smul_eq_zero hsmul⟩

/-- **Subspace-disjointness lower bound for `1`-erasure error.** If `Φ` is a finite frame,
`0 ≤ q i` for all `i`, and `Disjoint (maxWeightSpan 𝕜 q Φ) (subMaxWeightSpan 𝕜 q Φ)`, then every
dual `Ψ` of `Φ` satisfies `maxWeightedParsevalNorm 𝕜 q Φ ^ 2 ≤ erasureError1 𝕜 q Φ Ψ`. -/
theorem IsFrame.maxWeightedParsevalNorm_sq_le_erasureError1_of_disjoint {q : ι → ℝ}
    (hq : ∀ i, 0 ≤ q i) {Φ Ψ : ι → E} (hΦ : IsFrame 𝕜 Φ) (hΨ : IsDual 𝕜 Φ Ψ)
    (hdisj : Disjoint (maxWeightSpan 𝕜 q Φ) (subMaxWeightSpan 𝕜 q Φ)) :
    maxWeightedParsevalNorm 𝕜 q Φ ^ 2 ≤ erasureError1 𝕜 q Φ Ψ := by
  set c : ℝ := maxWeightedParsevalNorm 𝕜 q Φ
  rcases eq_or_lt_of_le (maxWeightedParsevalNorm_nonneg 𝕜 q Φ) with hc0 | hc_pos
  · have hc0' : c = 0 := hc0.symm
    rw [hc0', zero_pow two_ne_zero]
    exact erasureError1_nonneg 𝕜 hq Φ Ψ
  · have hq_pos_max : ∀ i : maxWeightSet 𝕜 q Φ, 0 < q i := fun i ↦ by
      refine lt_of_le_of_ne (hq i) fun hqi0 ↦ ?_
      have hi := mem_maxWeightSet_iff.mp i.2
      rw [← hqi0, Real.sqrt_zero, zero_mul] at hi
      exact hc_pos.ne hi
    let U : ι → E := fun i ↦ Ψ i - canonicalDual 𝕜 Φ i
    have hU : ∀ x : E, ∑ i, ⟪U i, x⟫_𝕜 • Φ i = 0 :=
      (PaperLib.FiniteFrame.IsFrame.isDual_iff_sub_canonicalDual_left hΦ).mp hΨ
    have hre_zero : RCLike.re (∑ i : maxWeightSet 𝕜 q Φ, ⟪Φ i, U i⟫_𝕜) = 0 :=
      (sum_maxWeightSet_eq_zero_of_disjoint hdisj hU).2.2
    have hcan_re : ∀ i : maxWeightSet 𝕜 q Φ,
        RCLike.re ⟪Φ i, canonicalDual 𝕜 Φ i⟫_𝕜 = c ^ 2 * (q i)⁻¹ := fun i ↦ by
      have hm := mul_inner_canonicalDual_eq_sq_of_mem_maxWeightSet hq i.2
      have hre := congrArg RCLike.re hm
      simp only [RCLike.mul_re, RCLike.ofReal_re, RCLike.ofReal_im, zero_mul, sub_zero,
        ← RCLike.ofReal_pow] at hre
      calc RCLike.re ⟪Φ i, canonicalDual 𝕜 Φ i⟫_𝕜
          = (q i * RCLike.re ⟪Φ i, canonicalDual 𝕜 Φ i⟫_𝕜) * (q i)⁻¹ := by
            rw [mul_right_comm, mul_inv_cancel₀ (hq_pos_max i).ne', one_mul]
        _ = c ^ 2 * (q i)⁻¹ := by rw [hre]
    have hsum_re : ∑ i : maxWeightSet 𝕜 q Φ, RCLike.re ⟪Φ i, Ψ i⟫_𝕜 =
        c ^ 2 * ∑ i : maxWeightSet 𝕜 q Φ, (q i)⁻¹ := by
      have hdecomp : ∀ i : maxWeightSet 𝕜 q Φ,
          RCLike.re ⟪Φ i, Ψ i⟫_𝕜 =
            RCLike.re ⟪Φ i, canonicalDual 𝕜 Φ i⟫_𝕜 + RCLike.re ⟪Φ i, U i⟫_𝕜 := fun i ↦ by
        have hΨi : Ψ i = canonicalDual 𝕜 Φ i + U i := (add_sub_cancel _ _).symm
        rw [hΨi, inner_add_right, map_add]
      simp_rw [hdecomp, hcan_re]
      rw [Finset.sum_add_distrib, ← map_sum, hre_zero, add_zero, ← Finset.mul_sum]
    set S : ℝ := ∑ i : maxWeightSet 𝕜 q Φ, (q i)⁻¹
    obtain ⟨i₀, hi₀⟩ := maxWeightSet_nonempty 𝕜 q Φ
    have hne_sub : Nonempty (maxWeightSet 𝕜 q Φ) := ⟨⟨i₀, hi₀⟩⟩
    have hS_pos : 0 < S :=
      Finset.sum_pos (fun i _ ↦ inv_pos.mpr (hq_pos_max i)) Finset.univ_nonempty
    have hineq : c ^ 2 * S ≤ erasureError1 𝕜 q Φ Ψ * S := calc
      c ^ 2 * S = ∑ i : maxWeightSet 𝕜 q Φ, RCLike.re ⟪Φ i, Ψ i⟫_𝕜 := hsum_re.symm
      _ ≤ ∑ i : maxWeightSet 𝕜 q Φ, ‖⟪Φ i, Ψ i⟫_𝕜‖ :=
          Finset.sum_le_sum fun i _ ↦ RCLike.re_le_norm _
      _ = ∑ i : maxWeightSet 𝕜 q Φ, (q i)⁻¹ * (q i * ‖⟪Φ i, Ψ i⟫_𝕜‖) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [← mul_assoc, inv_mul_cancel₀ (hq_pos_max i).ne', one_mul]
      _ ≤ ∑ i : maxWeightSet 𝕜 q Φ, (q i)⁻¹ * erasureError1 𝕜 q Φ Ψ :=
          Finset.sum_le_sum fun i _ ↦
            mul_le_mul_of_nonneg_left (le_erasureError1 𝕜 q Φ Ψ i) (inv_nonneg.mpr (hq i))
      _ = S * erasureError1 𝕜 q Φ Ψ := (Finset.sum_mul _ _ _).symm
      _ = erasureError1 𝕜 q Φ Ψ * S := mul_comm _ _
    exact le_of_mul_le_mul_right hineq hS_pos

/-- **Subspace-disjointness optimality theorem.** For any finite frame `Φ` and nonnegative weights
`0 ≤ q i`, if `maxWeightSpan 𝕜 q Φ` and `subMaxWeightSpan 𝕜 q Φ` are disjoint (`H₁ ∩ H₂ = {0}`),
then `canonicalDual 𝕜 Φ` is a `1`-erasure optimal dual of `Φ`. -/
theorem IsFrame.isOptimalDual1_canonicalDual_of_disjoint {q : ι → ℝ} (hq : ∀ i, 0 ≤ q i)
    {Φ : ι → E} (hΦ : IsFrame 𝕜 Φ)
    (hdisj : Disjoint (maxWeightSpan 𝕜 q Φ) (subMaxWeightSpan 𝕜 q Φ)) :
    IsOptimalDual1 𝕜 q Φ (canonicalDual 𝕜 Φ) := by
  refine ⟨PaperLib.FiniteFrame.IsFrame.isDual_canonicalDual hΦ, fun Ψ' hΨ' ↦ ?_⟩
  rw [erasureError1_canonicalDual 𝕜 hq Φ]
  exact PaperLib.FiniteFrame.IsFrame.maxWeightedParsevalNorm_sq_le_erasureError1_of_disjoint
    hq hΦ hΨ' hdisj

end SubspaceDisjointnessOptimality

/-! ### Harmonic-Sum Trace Lower Bound and Equality Rigidity -/

section HarmonicTraceRigidity

variable {𝕜 E ι : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [Fintype ι] [Nonempty ι]

variable (𝕜 E) in
/-- If positive weights `0 < q i` over a nonempty finite index set satisfy
`∑ i, (q i)⁻¹ = Module.finrank 𝕜 E`, then `0 < Module.finrank 𝕜 E`. -/
theorem finrank_pos_of_sum_inv_eq {q : ι → ℝ} (hq_pos : ∀ i, 0 < q i)
    (hq_sum : ∑ i, (q i)⁻¹ = (Module.finrank 𝕜 E : ℝ)) :
    0 < Module.finrank 𝕜 E := by
  have hpos : (0 : ℝ) < ∑ i, (q i)⁻¹ :=
    Finset.sum_pos (fun i _ ↦ inv_pos.mpr (hq_pos i)) Finset.univ_nonempty
  rw [hq_sum] at hpos
  exact Nat.cast_pos.mp hpos

/-- **Universal harmonic-sum trace lower bound.** Whenever `0 < q i` for all `i` and
`∑ i, (q i)⁻¹ = Module.finrank 𝕜 E`, every dual frame pair `(Φ, Ψ)` on `E` satisfies
`1 ≤ erasureError1 𝕜 q Φ Ψ`. -/
theorem IsDual.one_le_erasureError1 {q : ι → ℝ} (hq_pos : ∀ i, 0 < q i)
    (hq_sum : ∑ i, (q i)⁻¹ = (Module.finrank 𝕜 E : ℝ)) {Φ Ψ : ι → E} (h : IsDual 𝕜 Φ Ψ) :
    1 ≤ erasureError1 𝕜 q Φ Ψ := by
  have hd_pos : (0 : ℝ) < (Module.finrank 𝕜 E : ℝ) :=
    Nat.cast_pos.mpr (finrank_pos_of_sum_inv_eq 𝕜 E hq_pos hq_sum)
  have hineq : (Module.finrank 𝕜 E : ℝ) * 1 ≤
      (Module.finrank 𝕜 E : ℝ) * erasureError1 𝕜 q Φ Ψ := calc
    (Module.finrank 𝕜 E : ℝ) * 1
        = RCLike.re (∑ i, ⟪Φ i, Ψ i⟫_𝕜) := by rw [mul_one, h.re_sum_inner_eq_finrank]
    _ = ∑ i, RCLike.re ⟪Φ i, Ψ i⟫_𝕜 := map_sum RCLike.re _ _
    _ ≤ ∑ i, ‖⟪Φ i, Ψ i⟫_𝕜‖ := Finset.sum_le_sum fun i _ ↦ RCLike.re_le_norm _
    _ = ∑ i, (q i)⁻¹ * (q i * ‖⟪Φ i, Ψ i⟫_𝕜‖) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [← mul_assoc, inv_mul_cancel₀ (hq_pos i).ne', one_mul]
    _ ≤ ∑ i, (q i)⁻¹ * erasureError1 𝕜 q Φ Ψ :=
          Finset.sum_le_sum fun i _ ↦
            mul_le_mul_of_nonneg_left (le_erasureError1 𝕜 q Φ Ψ i) (inv_nonneg.mpr (hq_pos i).le)
    _ = (∑ i, (q i)⁻¹) * erasureError1 𝕜 q Φ Ψ := (Finset.sum_mul _ _ _).symm
    _ = (Module.finrank 𝕜 E : ℝ) * erasureError1 𝕜 q Φ Ψ := by rw [hq_sum]
  exact le_of_mul_le_mul_left hineq hd_pos

/-- **Harmonic-sum trace equality rigidity.** Under `0 < q i` and
`∑ i, (q i)⁻¹ = Module.finrank 𝕜 E`, a dual pair `(Φ, Ψ)` attains `erasureError1 𝕜 q Φ Ψ = 1` if
and only if `(q i : 𝕜) * ⟪Φ i, Ψ i⟫_𝕜 = 1` for every `i : ι`. -/
theorem IsDual.erasureError1_eq_one_iff {q : ι → ℝ} (hq_pos : ∀ i, 0 < q i)
    (hq_sum : ∑ i, (q i)⁻¹ = (Module.finrank 𝕜 E : ℝ)) {Φ Ψ : ι → E} (h : IsDual 𝕜 Φ Ψ) :
    erasureError1 𝕜 q Φ Ψ = 1 ↔ ∀ i : ι, (q i : 𝕜) * ⟪Φ i, Ψ i⟫_𝕜 = 1 := by
  refine ⟨fun herr i ↦ ?_, fun hall ↦ ?_⟩
  · have hnorm_le : ∀ j : ι, ‖⟪Φ j, Ψ j⟫_𝕜‖ ≤ (q j)⁻¹ := fun j ↦ by
      have hj : q j * ‖⟪Φ j, Ψ j⟫_𝕜‖ ≤ 1 := herr ▸ le_erasureError1 𝕜 q Φ Ψ j
      calc ‖⟪Φ j, Ψ j⟫_𝕜‖ = (q j)⁻¹ * (q j * ‖⟪Φ j, Ψ j⟫_𝕜‖) := by
            rw [← mul_assoc, inv_mul_cancel₀ (hq_pos j).ne', one_mul]
        _ ≤ (q j)⁻¹ * 1 := mul_le_mul_of_nonneg_left hj (inv_nonneg.mpr (hq_pos j).le)
        _ = (q j)⁻¹ := mul_one _
    have hre_le : ∀ j : ι, RCLike.re ⟪Φ j, Ψ j⟫_𝕜 ≤ (q j)⁻¹ :=
      fun j ↦ (RCLike.re_le_norm _).trans (hnorm_le j)
    have hsub_nonneg : ∀ j : ι, 0 ≤ (q j)⁻¹ - RCLike.re ⟪Φ j, Ψ j⟫_𝕜 :=
      fun j ↦ sub_nonneg.mpr (hre_le j)
    have hsum_zero : ∑ j : ι, ((q j)⁻¹ - RCLike.re ⟪Φ j, Ψ j⟫_𝕜) = 0 := by
      rw [Finset.sum_sub_distrib, hq_sum, ← map_sum RCLike.re,
        h.re_sum_inner_eq_finrank, sub_self]
    have hterm_zero : (q i)⁻¹ - RCLike.re ⟪Φ i, Ψ i⟫_𝕜 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ hsub_nonneg j).mp hsum_zero i
        (Finset.mem_univ i)
    have hre_eq : RCLike.re ⟪Φ i, Ψ i⟫_𝕜 = (q i)⁻¹ := (sub_eq_zero.mp hterm_zero).symm
    have hnorm_eq : ‖⟪Φ i, Ψ i⟫_𝕜‖ = (q i)⁻¹ :=
      le_antisymm (hnorm_le i) (hre_eq ▸ RCLike.re_le_norm _)
    have him_sq : RCLike.im ⟪Φ i, Ψ i⟫_𝕜 * RCLike.im ⟪Φ i, Ψ i⟫_𝕜 = 0 := by
      have hsq := RCLike.norm_sq_eq_def (K := 𝕜) (z := ⟪Φ i, Ψ i⟫_𝕜)
      rw [hnorm_eq, hre_eq, sq] at hsq
      linarith
    have him_eq : RCLike.im ⟪Φ i, Ψ i⟫_𝕜 = 0 := mul_self_eq_zero.mp him_sq
    have hinner_eq : ⟪Φ i, Ψ i⟫_𝕜 = (((q i)⁻¹ : ℝ) : 𝕜) := by
      apply RCLike.ext
      · rw [hre_eq, RCLike.ofReal_re]
      · rw [him_eq, RCLike.ofReal_im]
    rw [hinner_eq, ← RCLike.ofReal_mul, mul_inv_cancel₀ (hq_pos i).ne', RCLike.ofReal_one]
  · have hterm : ∀ i : ι, q i * ‖⟪Φ i, Ψ i⟫_𝕜‖ = 1 := fun i ↦ by
      have hn := congrArg norm (hall i)
      rw [norm_mul, RCLike.norm_ofReal, abs_of_pos (hq_pos i), norm_one] at hn
      exact hn
    refine le_antisymm (erasureError1_le_iff.mpr fun i ↦ (hterm i).le) ?_
    obtain ⟨i₀⟩ := ‹Nonempty ι›
    exact (hterm i₀).symm.trans_le (le_erasureError1 𝕜 q Φ Ψ i₀)

/-- Phase-and-sign rigidity corollary at unit harmonic-normalized erasure error: every diagonal
inner product `⟪Φ i, Ψ i⟫_𝕜` has vanishing imaginary part and nonnegative real part. -/
theorem IsDual.im_eq_zero_and_re_nonneg_of_erasureError1_eq_one {q : ι → ℝ}
    (hq_pos : ∀ i, 0 < q i) (hq_sum : ∑ i, (q i)⁻¹ = (Module.finrank 𝕜 E : ℝ))
    {Φ Ψ : ι → E} (h : IsDual 𝕜 Φ Ψ) (herr : erasureError1 𝕜 q Φ Ψ = 1) (i : ι) :
    RCLike.im ⟪Φ i, Ψ i⟫_𝕜 = 0 ∧ 0 ≤ RCLike.re ⟪Φ i, Ψ i⟫_𝕜 := by
  have hi := (h.erasureError1_eq_one_iff hq_pos hq_sum).mp herr i
  have hqi_ne : (q i : 𝕜) ≠ 0 := RCLike.ofReal_ne_zero.mpr (hq_pos i).ne'
  have hinner : ⟪Φ i, Ψ i⟫_𝕜 = (((q i)⁻¹ : ℝ) : 𝕜) := by
    apply mul_left_cancel₀ hqi_ne
    rw [hi, ← RCLike.ofReal_mul, mul_inv_cancel₀ (hq_pos i).ne', RCLike.ofReal_one]
  rw [hinner, RCLike.ofReal_im, RCLike.ofReal_re]
  exact ⟨rfl, inv_nonneg.mpr (hq_pos i).le⟩

/-- Any dual `Ψ` of `Φ` attaining `erasureError1 𝕜 q Φ Ψ = 1` under harmonic weight normalization
is automatically `1`-erasure optimal. -/
theorem isOptimalDual1_of_erasureError1_eq_one {q : ι → ℝ} (hq_pos : ∀ i, 0 < q i)
    (hq_sum : ∑ i, (q i)⁻¹ = (Module.finrank 𝕜 E : ℝ)) {Φ Ψ : ι → E}
    (hΨ : IsDual 𝕜 Φ Ψ) (herr : erasureError1 𝕜 q Φ Ψ = 1) :
    IsOptimalDual1 𝕜 q Φ Ψ := by
  refine ⟨hΨ, fun Ψ' hΨ' ↦ ?_⟩
  rw [herr]
  exact hΨ'.one_le_erasureError1 hq_pos hq_sum

/-- When some dual `Ψ₀` of `Φ` attains `erasureError1 𝕜 q Φ Ψ₀ = 1` under harmonic weight
normalization, `Ψ` is `1`-erasure optimal if and only if `Ψ` is dual to `Φ` and
`(q i : 𝕜) * ⟪Φ i, Ψ i⟫_𝕜 = 1` for every `i`. -/
theorem isOptimalDual1_iff_forall_mul_inner_eq_one {q : ι → ℝ} (hq_pos : ∀ i, 0 < q i)
    (hq_sum : ∑ i, (q i)⁻¹ = (Module.finrank 𝕜 E : ℝ)) {Φ Ψ : ι → E}
    (h₀ : ∃ Ψ₀ : ι → E, IsDual 𝕜 Φ Ψ₀ ∧ erasureError1 𝕜 q Φ Ψ₀ = 1) :
    IsOptimalDual1 𝕜 q Φ Ψ ↔ IsDual 𝕜 Φ Ψ ∧ ∀ i : ι, (q i : 𝕜) * ⟪Φ i, Ψ i⟫_𝕜 = 1 := by
  obtain ⟨Ψ₀, hΨ₀, herr₀⟩ := h₀
  have hopt₀ : IsOptimalDual1 𝕜 q Φ Ψ₀ :=
    isOptimalDual1_of_erasureError1_eq_one hq_pos hq_sum hΨ₀ herr₀
  rw [isOptimalDual1_iff_erasureError1_eq hopt₀, herr₀]
  exact and_congr_right fun hΨ ↦ hΨ.erasureError1_eq_one_iff hq_pos hq_sum

/-- **Optimal-dual characterization at unit canonical error.** If `Φ` is a finite frame whose
canonical dual attains `erasureError1 𝕜 q Φ (canonicalDual 𝕜 Φ) = 1` under harmonic weight
normalization, then `Ψ` is `1`-erasure optimal if and only if `Ψ` is dual to `Φ` and
`(q i : 𝕜) * ⟪Φ i, Ψ i⟫_𝕜 = 1` for every `i`. -/
theorem IsFrame.isOptimalDual1_iff_forall_mul_inner_eq_one [CompleteSpace E]
    [Algebra ℝ (E →L[𝕜] E)] [IsScalarTower ℝ 𝕜 (E →L[𝕜] E)] {q : ι → ℝ}
    (hq_pos : ∀ i, 0 < q i) (hq_sum : ∑ i, (q i)⁻¹ = (Module.finrank 𝕜 E : ℝ))
    {Φ Ψ : ι → E} (hΦ : IsFrame 𝕜 Φ) (hc : erasureError1 𝕜 q Φ (canonicalDual 𝕜 Φ) = 1) :
    IsOptimalDual1 𝕜 q Φ Ψ ↔ IsDual 𝕜 Φ Ψ ∧ ∀ i : ι, (q i : 𝕜) * ⟪Φ i, Ψ i⟫_𝕜 = 1 :=
  PaperLib.FiniteFrame.isOptimalDual1_iff_forall_mul_inner_eq_one hq_pos hq_sum
    ⟨canonicalDual 𝕜 Φ, PaperLib.FiniteFrame.IsFrame.isDual_canonicalDual hΦ, hc⟩

end HarmonicTraceRigidity

/-! ### Emptiness of `subMaxWeightSet` Under Normalized Weights and Independent Complement -/

section SubMaxEmptyOfDisjointIndep

attribute [local instance] Classical.propDecidable

variable {𝕜 E ι : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [CompleteSpace E] [Algebra ℝ (E →L[𝕜] E)] [IsScalarTower ℝ 𝕜 (E →L[𝕜] E)] [Fintype ι]

private lemma inner_canonicalDual_symm (Φ : ι → E) (i j : ι) :
    ⟪canonicalDual 𝕜 Φ i, Φ j⟫_𝕜 = ⟪Φ i, canonicalDual 𝕜 Φ j⟫_𝕜 := by
  rw [canonicalDual_apply Φ i, canonicalDual_apply Φ j,
    ← ContinuousLinearMap.adjoint_inner_right, ContinuousLinearMap.adjoint_comp,
    ContinuousLinearMap.adjoint_invSqrt]

variable [Nonempty ι]

/-- **Biorthogonality of `canonicalDual` on an independent disjoint `subMaxWeightSet`.** If `Φ` is
a finite frame, `maxWeightSpan 𝕜 q Φ` and `subMaxWeightSpan 𝕜 q Φ` are disjoint, and
`j ↦ Φ j` is `𝕜`-linearly independent on `subMaxWeightSet 𝕜 q Φ`, then
`⟪Φ k, canonicalDual 𝕜 Φ j⟫_𝕜 = δ_{j, k}` for all `j, k : subMaxWeightSet 𝕜 q Φ`. -/
theorem IsFrame.inner_canonicalDual_eq_ite_of_disjoint_of_linearIndependent {q : ι → ℝ}
    {Φ : ι → E} (hΦ : IsFrame 𝕜 Φ)
    (hdisj : Disjoint (maxWeightSpan 𝕜 q Φ) (subMaxWeightSpan 𝕜 q Φ))
    (hind : LinearIndependent 𝕜 (fun j : subMaxWeightSet 𝕜 q Φ ↦ Φ j))
    (j k : subMaxWeightSet 𝕜 q Φ) :
    ⟪Φ k, canonicalDual 𝕜 Φ j⟫_𝕜 = if (j : ι) = (k : ι) then 1 else 0 := by
  have hexp : ∑ i : ι, ⟪Φ i, canonicalDual 𝕜 Φ j⟫_𝕜 • Φ i = Φ j := by
    simpa only [inner_canonicalDual_symm Φ _ j] using hΦ.sum_canonicalDual_inner_smul (Φ j)
  have hsplit := sum_maxWeightSet_add_sum_subMaxWeightSet (𝕜 := 𝕜) q Φ
    fun i ↦ ⟪Φ i, canonicalDual 𝕜 Φ j⟫_𝕜 • Φ i
  rw [hexp] at hsplit
  have hmem₁ : (∑ i : maxWeightSet 𝕜 q Φ, ⟪Φ i, canonicalDual 𝕜 Φ j⟫_𝕜 • Φ i) ∈
      maxWeightSpan 𝕜 q Φ :=
    Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (mem_maxWeightSpan_of_mem i.2)
  have hsub_eq : (∑ i : maxWeightSet 𝕜 q Φ, ⟪Φ i, canonicalDual 𝕜 Φ j⟫_𝕜 • Φ i) =
      Φ j - ∑ m : subMaxWeightSet 𝕜 q Φ, ⟪Φ m, canonicalDual 𝕜 Φ j⟫_𝕜 • Φ m :=
    eq_sub_of_add_eq hsplit
  have hmem₂ : (∑ i : maxWeightSet 𝕜 q Φ, ⟪Φ i, canonicalDual 𝕜 Φ j⟫_𝕜 • Φ i) ∈
      subMaxWeightSpan 𝕜 q Φ := by
    rw [hsub_eq]
    exact Submodule.sub_mem _ (mem_subMaxWeightSpan_of_mem j.2)
      (Submodule.sum_mem _ fun m _ ↦ Submodule.smul_mem _ _ (mem_subMaxWeightSpan_of_mem m.2))
  have hzero₁ : (∑ i : maxWeightSet 𝕜 q Φ, ⟪Φ i, canonicalDual 𝕜 Φ j⟫_𝕜 • Φ i) = 0 :=
    Submodule.disjoint_def.mp hdisj _ hmem₁ hmem₂
  have hsum_sub : ∑ m : subMaxWeightSet 𝕜 q Φ, ⟪Φ m, canonicalDual 𝕜 Φ j⟫_𝕜 • Φ m = Φ j :=
    (sub_eq_zero.mp (hsub_eq.symm.trans hzero₁)).symm
  have hsum_ite : ∑ m : subMaxWeightSet 𝕜 q Φ,
      (if (j : ι) = (m : ι) then (1 : 𝕜) else 0) • Φ m = Φ j := by
    have hcongr : ∀ m : subMaxWeightSet 𝕜 q Φ,
        (if (j : ι) = (m : ι) then (1 : 𝕜) else 0) • Φ m =
          if j = m then Φ m else 0 := fun m ↦ by
      by_cases hjm : j = m
      · subst hjm
        simp
      · have hne : (j : ι) ≠ (m : ι) := fun h ↦ hjm (Subtype.ext h)
        simp [hjm, hne]
    simp_rw [hcongr]
    simp
  have hlin_zero : ∑ m : subMaxWeightSet 𝕜 q Φ,
      (⟪Φ m, canonicalDual 𝕜 Φ j⟫_𝕜 - if (j : ι) = (m : ι) then (1 : 𝕜) else 0) • Φ m = 0 := by
    simp_rw [sub_smul]
    rw [Finset.sum_sub_distrib, hsum_sub, hsum_ite, sub_self]
  exact sub_eq_zero.mp (Fintype.linearIndependent_iff.mp hind _ hlin_zero k)

/-- Under disjointness `Disjoint (maxWeightSpan 𝕜 q Φ) (subMaxWeightSpan 𝕜 q Φ)` and linear
independence of `(Φ j)_{j ∈ subMaxWeightSet}`, every `j ∈ subMaxWeightSet 𝕜 q Φ` has unit squared
canonical Parseval norm `‖canonicalParseval 𝕜 Φ j‖ ^ 2 = 1`. -/
theorem IsFrame.norm_canonicalParseval_sq_eq_one_of_mem_subMaxWeightSet {q : ι → ℝ} {Φ : ι → E}
    (hΦ : IsFrame 𝕜 Φ) (hdisj : Disjoint (maxWeightSpan 𝕜 q Φ) (subMaxWeightSpan 𝕜 q Φ))
    (hind : LinearIndependent 𝕜 (fun j : subMaxWeightSet 𝕜 q Φ ↦ Φ j))
    {j : ι} (hj : j ∈ subMaxWeightSet 𝕜 q Φ) :
    ‖canonicalParseval 𝕜 Φ j‖ ^ 2 = 1 := by
  have hdiag :=
    PaperLib.FiniteFrame.IsFrame.inner_canonicalDual_eq_ite_of_disjoint_of_linearIndependent
      hΦ hdisj hind ⟨j, hj⟩ ⟨j, hj⟩
  simp only [↓reduceIte, inner_canonicalDual_right] at hdiag
  exact_mod_cast hdiag

/-- **Emptiness of `subMaxWeightSet` under normalized weights and independent complement.** If `Φ`
is a finite frame, `1 ≤ q i` for all `i`, `∑ i, (q i)⁻¹ = Module.finrank 𝕜 E`,
`maxWeightSpan 𝕜 q Φ` and `subMaxWeightSpan 𝕜 q Φ` are disjoint, and `(Φ j)_{j ∈ subMaxWeightSet}`
is linearly independent, then `subMaxWeightSet 𝕜 q Φ = ∅` and
`maxWeightedParsevalNorm 𝕜 q Φ = 1`. -/
theorem IsFrame.subMaxWeightSet_eq_empty_of_disjoint_of_linearIndependent {q : ι → ℝ}
    (hq_one : ∀ i, 1 ≤ q i) (hq_sum : ∑ i, (q i)⁻¹ = (Module.finrank 𝕜 E : ℝ))
    {Φ : ι → E} (hΦ : IsFrame 𝕜 Φ)
    (hdisj : Disjoint (maxWeightSpan 𝕜 q Φ) (subMaxWeightSpan 𝕜 q Φ))
    (hind : LinearIndependent 𝕜 (fun j : subMaxWeightSet 𝕜 q Φ ↦ Φ j)) :
    subMaxWeightSet 𝕜 q Φ = ∅ ∧ maxWeightedParsevalNorm 𝕜 q Φ = 1 := by
  have hq_pos : ∀ i, 0 < q i := fun i ↦ zero_lt_one.trans_le (hq_one i)
  set c : ℝ := maxWeightedParsevalNorm 𝕜 q Φ
  have hmax_sq : ∀ i : ι, i ∈ maxWeightSet 𝕜 q Φ →
      ‖canonicalParseval 𝕜 Φ i‖ ^ 2 = c ^ 2 * (q i)⁻¹ := fun i hi ↦ by
    have hmul : q i * ‖canonicalParseval 𝕜 Φ i‖ ^ 2 = c ^ 2 := by
      rw [← Real.sq_sqrt (hq_pos i).le, ← mul_pow, mem_maxWeightSet_iff.mp hi]
    calc ‖canonicalParseval 𝕜 Φ i‖ ^ 2
        = (q i * ‖canonicalParseval 𝕜 Φ i‖ ^ 2) * (q i)⁻¹ := by
          rw [mul_right_comm, mul_inv_cancel₀ (hq_pos i).ne', one_mul]
      _ = c ^ 2 * (q i)⁻¹ := by rw [hmul]
  have hempty : subMaxWeightSet 𝕜 q Φ = ∅ := by
    by_contra hne_empty
    obtain ⟨j₀, hj₀⟩ := Set.nonempty_iff_ne_empty.mpr hne_empty
    have hnorm_sq₀ : ‖canonicalParseval 𝕜 Φ j₀‖ ^ 2 = 1 :=
      PaperLib.FiniteFrame.IsFrame.norm_canonicalParseval_sq_eq_one_of_mem_subMaxWeightSet
        hΦ hdisj hind hj₀
    have hnorm₀ : ‖canonicalParseval 𝕜 Φ j₀‖ = 1 := by
      nlinarith [norm_nonneg (canonicalParseval 𝕜 Φ j₀)]
    have hsqrt_ge : 1 ≤ Real.sqrt (q j₀) := Real.one_le_sqrt.mpr (hq_one j₀)
    have hc_gt_one : 1 < c := by
      have hlt := mem_subMaxWeightSet_iff_lt.mp hj₀
      rw [hnorm₀, mul_one] at hlt
      exact hsqrt_ge.trans_lt hlt
    have hc_sq_gt : 1 < c ^ 2 := by nlinarith
    obtain ⟨i₀, hi₀⟩ := maxWeightSet_nonempty 𝕜 q Φ
    have hne_max : Nonempty (maxWeightSet 𝕜 q Φ) := ⟨⟨i₀, hi₀⟩⟩
    have hsum_inv_pos : 0 < ∑ i : maxWeightSet 𝕜 q Φ, (q i)⁻¹ :=
      Finset.sum_pos (fun i _ ↦ inv_pos.mpr (hq_pos i)) Finset.univ_nonempty
    have hlt₁ : (∑ i : maxWeightSet 𝕜 q Φ, (q i)⁻¹) <
        ∑ i : maxWeightSet 𝕜 q Φ, ‖canonicalParseval 𝕜 Φ i‖ ^ 2 := by
      have hrewrite : ∑ i : maxWeightSet 𝕜 q Φ, ‖canonicalParseval 𝕜 Φ i‖ ^ 2 =
          c ^ 2 * ∑ i : maxWeightSet 𝕜 q Φ, (q i)⁻¹ := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ hmax_sq i i.2
      rw [hrewrite]
      nlinarith
    have hle₂ : (∑ k : subMaxWeightSet 𝕜 q Φ, (q k)⁻¹) ≤
        ∑ k : subMaxWeightSet 𝕜 q Φ, ‖canonicalParseval 𝕜 Φ k‖ ^ 2 := by
      refine Finset.sum_le_sum fun k _ ↦ ?_
      rw [PaperLib.FiniteFrame.IsFrame.norm_canonicalParseval_sq_eq_one_of_mem_subMaxWeightSet
        hΦ hdisj hind k.2]
      exact inv_le_one_of_one_le₀ (hq_one k)
    have htot_lt : ∑ i : ι, (q i)⁻¹ < ∑ i : ι, ‖canonicalParseval 𝕜 Φ i‖ ^ 2 := by
      rw [← sum_maxWeightSet_add_sum_subMaxWeightSet (𝕜 := 𝕜) q Φ (fun i ↦ (q i)⁻¹),
        ← sum_maxWeightSet_add_sum_subMaxWeightSet (𝕜 := 𝕜) q Φ
          (fun i ↦ ‖canonicalParseval 𝕜 Φ i‖ ^ 2)]
      exact add_lt_add_of_lt_of_le hlt₁ hle₂
    rw [hq_sum, PaperLib.FiniteFrame.IsFrame.sum_norm_canonicalParseval_sq_eq_finrank hΦ] at htot_lt
    exact lt_irrefl _ htot_lt
  refine ⟨hempty, ?_⟩
  have hall_max : ∀ i : ι, i ∈ maxWeightSet 𝕜 q Φ := fun i ↦ by
    by_contra hi
    have hmem : i ∈ subMaxWeightSet 𝕜 q Φ := hi
    rw [hempty] at hmem
    exact hmem
  have htrace : (Module.finrank 𝕜 E : ℝ) = c ^ 2 * (Module.finrank 𝕜 E : ℝ) := calc
    (Module.finrank 𝕜 E : ℝ)
        = ∑ i : ι, ‖canonicalParseval 𝕜 Φ i‖ ^ 2 :=
          (PaperLib.FiniteFrame.IsFrame.sum_norm_canonicalParseval_sq_eq_finrank hΦ).symm
    _ = ∑ i : ι, c ^ 2 * (q i)⁻¹ := Finset.sum_congr rfl fun i _ ↦ hmax_sq i (hall_max i)
    _ = c ^ 2 * ∑ i : ι, (q i)⁻¹ := (Finset.mul_sum _ _ _).symm
    _ = c ^ 2 * (Module.finrank 𝕜 E : ℝ) := by rw [hq_sum]
  have hd_pos : (0 : ℝ) < (Module.finrank 𝕜 E : ℝ) :=
    Nat.cast_pos.mpr (finrank_pos_of_sum_inv_eq 𝕜 E hq_pos hq_sum)
  have hc_sq_eq : c ^ 2 = 1 := by nlinarith
  have hc_nonneg : 0 ≤ c := maxWeightedParsevalNorm_nonneg 𝕜 q Φ
  nlinarith

end SubMaxEmptyOfDisjointIndep

/-! ### Probabilistic `1`-Erasure Weights and Harmonic Normalization -/

section ProbabilisticErasureWeights

variable {ι : Type*} [Fintype ι]

/-- Normalized probabilistic `1`-erasure weight
`((∑ j, p j) / ((∑ j, p j) - p i)) * ((Fintype.card ι - 1) / N)` associated to channel erasure
weights `p : ι → ℝ` and target ambient dimension `N : ℕ`. -/
@[expose]
def probErasureWeight (N : ℕ) (p : ι → ℝ) (i : ι) : ℝ :=
  ((∑ j, p j) / ((∑ j, p j) - p i)) * (((Fintype.card ι : ℝ) - 1) / (N : ℝ))

/-- Definitional equation for `PaperLib.FiniteFrame.probErasureWeight`. -/
theorem probErasureWeight_def (N : ℕ) (p : ι → ℝ) :
    probErasureWeight N p = fun i ↦
      ((∑ j, p j) / ((∑ j, p j) - p i)) * (((Fintype.card ι : ℝ) - 1) / (N : ℝ)) := rfl

/-- Evaluation formula for `PaperLib.FiniteFrame.probErasureWeight`. -/
@[grind =]
theorem probErasureWeight_apply (N : ℕ) (p : ι → ℝ) (i : ι) :
    probErasureWeight N p i =
      ((∑ j, p j) / ((∑ j, p j) - p i)) * (((Fintype.card ι : ℝ) - 1) / (N : ℝ)) := rfl

/-- Over a nonempty finite index set, if `0 ≤ p i` and `p i < ∑ j, p j` for all `i`, then
`0 < ∑ j, p j`. -/
theorem sum_pos_of_lt_sum [Nonempty ι] {p : ι → ℝ} (hp_nonneg : ∀ i, 0 ≤ p i)
    (hp_lt : ∀ i, p i < ∑ j, p j) :
    0 < ∑ j, p j := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  exact (hp_nonneg i₀).trans_lt (hp_lt i₀)

/-- Strict positivity `0 < probErasureWeight N p i` when `1 < Fintype.card ι`, `0 < N`,
`0 ≤ p i`, and `p i < ∑ j, p j`. -/
theorem probErasureWeight_pos {N : ℕ} (hcard : 1 < Fintype.card ι) (hN : 0 < N) {p : ι → ℝ}
    (hp_nonneg : ∀ i, 0 ≤ p i) (hp_lt : ∀ i, p i < ∑ j, p j) (i : ι) :
    0 < probErasureWeight N p i := by
  have hne : Nonempty ι := Fintype.card_pos_iff.mp (zero_lt_one.trans hcard)
  have hP : 0 < ∑ j, p j := sum_pos_of_lt_sum hp_nonneg hp_lt
  have hsub : 0 < (∑ j, p j) - p i := sub_pos.mpr (hp_lt i)
  have hcard' : (0 : ℝ) < (Fintype.card ι : ℝ) - 1 :=
    sub_pos.mpr (by exact_mod_cast hcard)
  have hN' : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  rw [probErasureWeight_apply]
  exact mul_pos (div_pos hP hsub) (div_pos hcard' hN')

/-- Harmonic-sum identity `∑ i, (probErasureWeight N p i)⁻¹ = N`. -/
theorem sum_inv_probErasureWeight {N : ℕ} (hcard : 1 < Fintype.card ι) (hN : 0 < N) {p : ι → ℝ}
    (hp_nonneg : ∀ i, 0 ≤ p i) (hp_lt : ∀ i, p i < ∑ j, p j) :
    ∑ i, (probErasureWeight N p i)⁻¹ = (N : ℝ) := by
  have hne : Nonempty ι := Fintype.card_pos_iff.mp (zero_lt_one.trans hcard)
  have hP : 0 < ∑ j, p j := sum_pos_of_lt_sum hp_nonneg hp_lt
  have hcard' : (0 : ℝ) < (Fintype.card ι : ℝ) - 1 :=
    sub_pos.mpr (by exact_mod_cast hcard)
  have hN' : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hinv : ∀ i : ι, (probErasureWeight N p i)⁻¹ =
      ((N : ℝ) / ((∑ j, p j) * ((Fintype.card ι : ℝ) - 1))) * ((∑ j, p j) - p i) := fun i ↦ by
    rw [probErasureWeight_apply]
    have hsub : (∑ j, p j) - p i ≠ 0 := (sub_pos.mpr (hp_lt i)).ne'
    field_simp [hP.ne', hsub, hcard'.ne', hN'.ne']
  simp_rw [hinv]
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp [hP.ne', hcard'.ne']

/-- Non-strict monotonicity equivalence
`probErasureWeight N p i ≤ probErasureWeight N p j ↔ p i ≤ p j`. -/
theorem probErasureWeight_le_probErasureWeight_iff {N : ℕ} (hcard : 1 < Fintype.card ι)
    (hN : 0 < N) {p : ι → ℝ} (hp_nonneg : ∀ i, 0 ≤ p i) (hp_lt : ∀ i, p i < ∑ j, p j)
    (i j : ι) :
    probErasureWeight N p i ≤ probErasureWeight N p j ↔ p i ≤ p j := by
  have hne : Nonempty ι := Fintype.card_pos_iff.mp (zero_lt_one.trans hcard)
  have hP : 0 < ∑ k, p k := sum_pos_of_lt_sum hp_nonneg hp_lt
  have hcard' : (0 : ℝ) < (Fintype.card ι : ℝ) - 1 :=
    sub_pos.mpr (by exact_mod_cast hcard)
  have hN' : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hfac : 0 < (∑ k, p k) * (((Fintype.card ι : ℝ) - 1) / (N : ℝ)) :=
    mul_pos hP (div_pos hcard' hN')
  have hsub_i : 0 < (∑ k, p k) - p i := sub_pos.mpr (hp_lt i)
  have hsub_j : 0 < (∑ k, p k) - p j := sub_pos.mpr (hp_lt j)
  rw [probErasureWeight_apply, probErasureWeight_apply, div_mul_eq_mul_div, div_mul_eq_mul_div,
    div_le_div_iff₀ hsub_i hsub_j, mul_le_mul_iff_right₀ hfac]
  exact sub_le_sub_iff_left (∑ k, p k)

/-- Strict monotonicity equivalence
`probErasureWeight N p i < probErasureWeight N p j ↔ p i < p j`. -/
theorem probErasureWeight_lt_probErasureWeight_iff {N : ℕ} (hcard : 1 < Fintype.card ι)
    (hN : 0 < N) {p : ι → ℝ} (hp_nonneg : ∀ i, 0 ≤ p i) (hp_lt : ∀ i, p i < ∑ j, p j)
    (i j : ι) :
    probErasureWeight N p i < probErasureWeight N p j ↔ p i < p j := by
  rw [← not_le, probErasureWeight_le_probErasureWeight_iff hcard hN hp_nonneg hp_lt j i, not_le]

/-- Characterization of `1 ≤ probErasureWeight N p i` by the linear threshold
`((N + 1 : ℝ) - Fintype.card ι) * ∑ j, p j ≤ N * p i`. -/
theorem one_le_probErasureWeight_iff {N : ℕ} (hN : 0 < N) {p : ι → ℝ}
    (hp_lt : ∀ i, p i < ∑ j, p j) (i : ι) :
    1 ≤ probErasureWeight N p i ↔
      ((N + 1 : ℝ) - (Fintype.card ι : ℝ)) * (∑ j, p j) ≤ (N : ℝ) * p i := by
  have hsub : 0 < (∑ j, p j) - p i := sub_pos.mpr (hp_lt i)
  have hN' : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hden : 0 < ((∑ j, p j) - p i) * (N : ℝ) := mul_pos hsub hN'
  rw [probErasureWeight_apply, div_mul_div_comm, one_le_div hden]
  constructor <;> intro h <;> nlinarith

/-- In the redundant regime `N < Fintype.card ι` with `0 < N`, `0 ≤ p i`, and `p i < ∑ j, p j`,
every weight satisfies `1 ≤ probErasureWeight N p i`. -/
theorem one_le_probErasureWeight_of_lt_card {N : ℕ} (hN : 0 < N) (hcard : N < Fintype.card ι)
    {p : ι → ℝ} (hp_nonneg : ∀ i, 0 ≤ p i) (hp_lt : ∀ i, p i < ∑ j, p j) (i : ι) :
    1 ≤ probErasureWeight N p i := by
  rw [one_le_probErasureWeight_iff hN hp_lt i]
  have hne : Nonempty ι := Fintype.card_pos_iff.mp (hN.trans hcard)
  have hP : 0 ≤ (∑ j, p j) := (sum_pos_of_lt_sum hp_nonneg hp_lt).le
  have hle_card : (N + 1 : ℝ) ≤ (Fintype.card ι : ℝ) := by exact_mod_cast hcard
  have hlhs_nonpos : ((N + 1 : ℝ) - (Fintype.card ι : ℝ)) * (∑ j, p j) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hle_card) hP
  exact hlhs_nonpos.trans (mul_nonneg (Nat.cast_nonneg N) (hp_nonneg i))

end ProbabilisticErasureWeights

/-! ### Concrete Positive and Negative Benchmark Witnesses on `EuclideanSpace 𝕜 (Fin 2)` -/

section BenchmarkWitnesses

/-- `4`-element `3`-tight frame `([1, 0], [0, 1], [1, 1], [1, -1])` on
`EuclideanSpace ℂ (Fin 2)`. -/
@[expose]
def tightErasureFrameFinTwo : Fin 4 → EuclideanSpace ℂ (Fin 2)
  | 0 => WithLp.toLp 2 ![1, 0]
  | 1 => WithLp.toLp 2 ![0, 1]
  | 2 => WithLp.toLp 2 ![1, 1]
  | 3 => WithLp.toLp 2 ![1, -1]

/-- Definitional unfolding of `tightErasureFrameFinTwo`. -/
theorem tightErasureFrameFinTwo_def :
    tightErasureFrameFinTwo = fun i : Fin 4 ↦ match i with
      | 0 => WithLp.toLp 2 ![1, 0]
      | 1 => WithLp.toLp 2 ![0, 1]
      | 2 => WithLp.toLp 2 ![1, 1]
      | 3 => WithLp.toLp 2 ![1, -1] := by
  ext i; fin_cases i <;> rfl

/-- Harmonic-normalized weight family `(3, 3, 3 / 2, 3 / 2)` on `Fin 4` for
`tightErasureFrameFinTwo`. -/
@[expose]
def tightErasureWeights : Fin 4 → ℝ
  | 0 => 3
  | 1 => 3
  | 2 => 3 / 2
  | 3 => 3 / 2

/-- Definitional unfolding of `tightErasureWeights`. -/
theorem tightErasureWeights_def :
    tightErasureWeights = fun i : Fin 4 ↦ match i with
      | 0 => 3
      | 1 => 3
      | 2 => 3 / 2
      | 3 => 3 / 2 := by
  ext i; fin_cases i <;> rfl

/-- `ℂ`-parametrized affine line of `1`-erasure optimal duals of `tightErasureFrameFinTwo` with
respect to `tightErasureWeights`. -/
@[expose]
def optimalDualFamilyFinTwo (z : ℂ) : Fin 4 → EuclideanSpace ℂ (Fin 2)
  | 0 => WithLp.toLp 2 ![1 / 3, 2 * z]
  | 1 => WithLp.toLp 2 ![-2 * z, 1 / 3]
  | 2 => WithLp.toLp 2 ![1 / 3 + z, 1 / 3 - z]
  | 3 => WithLp.toLp 2 ![1 / 3 - z, -1 / 3 - z]

/-- Definitional unfolding of `optimalDualFamilyFinTwo`. -/
theorem optimalDualFamilyFinTwo_def (z : ℂ) :
    optimalDualFamilyFinTwo z = fun i : Fin 4 ↦ match i with
      | 0 => WithLp.toLp 2 ![1 / 3, 2 * z]
      | 1 => WithLp.toLp 2 ![-2 * z, 1 / 3]
      | 2 => WithLp.toLp 2 ![1 / 3 + z, 1 / 3 - z]
      | 3 => WithLp.toLp 2 ![1 / 3 - z, -1 / 3 - z] := by
  ext i; fin_cases i <;> rfl

/-- `tightErasureWeights` arises from `probErasureWeight 2 ![1, 1, 0, 0]`. -/
theorem tightErasureWeights_eq_probErasureWeight :
    tightErasureWeights = probErasureWeight 2 (![1, 1, 0, 0] : Fin 4 → ℝ) := by
  ext i
  fin_cases i <;>
    · simp [tightErasureWeights, probErasureWeight_apply, Fin.sum_univ_four]
      norm_num

/-- Harmonic sum
`∑ i, (tightErasureWeights i)⁻¹ = 2 = Module.finrank ℂ (EuclideanSpace ℂ (Fin 2))`. -/
theorem sum_inv_tightErasureWeights :
    ∑ i : Fin 4, (tightErasureWeights i)⁻¹ =
      (Module.finrank ℂ (EuclideanSpace ℂ (Fin 2)) : ℝ) := by
  rw [Fin.sum_univ_four, finrank_euclideanSpace, Fintype.card_fin]
  simp [tightErasureWeights]
  norm_num

/-- `tightErasureFrameFinTwo` is a `3`-tight frame on `EuclideanSpace ℂ (Fin 2)`. -/
theorem isTight_tightErasureFrameFinTwo : IsTight ℂ 3 tightErasureFrameFinTwo := by
  refine ⟨by norm_num, fun x ↦ ?_⟩
  rw [Fin.sum_univ_four, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  have h0 : ⟪tightErasureFrameFinTwo 0, x⟫_ℂ = x 0 := by
    simp [tightErasureFrameFinTwo, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
      Fin.sum_univ_two]
  have h1 : ⟪tightErasureFrameFinTwo 1, x⟫_ℂ = x 1 := by
    simp [tightErasureFrameFinTwo, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
      Fin.sum_univ_two]
  have h2 : ⟪tightErasureFrameFinTwo 2, x⟫_ℂ = x 0 + x 1 := by
    simp [tightErasureFrameFinTwo, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
      Fin.sum_univ_two]
  have h3 : ⟪tightErasureFrameFinTwo 3, x⟫_ℂ = x 0 - x 1 := by
    simp [tightErasureFrameFinTwo, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
      Fin.sum_univ_two, sub_eq_add_neg]
  rw [h0, h1, h2, h3]
  have hpar := parallelogram_law_with_norm ℂ (x 0) (x 1)
  nlinarith

/-- For `tightErasureFrameFinTwo` and `tightErasureWeights`, the sub-maximal index set `Λ₂` is
empty. -/
theorem subMaxWeightSet_tightErasureFrameFinTwo :
    subMaxWeightSet ℂ tightErasureWeights tightErasureFrameFinTwo = ∅ := by
  rw [PaperLib.FiniteFrame.IsTight.subMaxWeightSet_eq_empty_iff isTight_tightErasureFrameFinTwo]
  have hsq : ∀ i : Fin 4,
      (Real.sqrt (tightErasureWeights i) * ‖tightErasureFrameFinTwo i‖) ^ 2 = 3 := fun i ↦ by
    have hq_nonneg : 0 ≤ tightErasureWeights i := by
      fin_cases i <;> simp only [tightErasureWeights] <;> norm_num
    rw [mul_pow, Real.sq_sqrt hq_nonneg, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    fin_cases i <;> simp only [Fin.isValue, tightErasureWeights, tightErasureFrameFinTwo,
      Matrix.cons_val_zero, Matrix.cons_val_one, norm_one, norm_zero, norm_neg] <;> norm_num
  intro i j
  have hi_nonneg : 0 ≤ Real.sqrt (tightErasureWeights i) * ‖tightErasureFrameFinTwo i‖ :=
    mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)
  have hj_nonneg : 0 ≤ Real.sqrt (tightErasureWeights j) * ‖tightErasureFrameFinTwo j‖ :=
    mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)
  exact (pow_left_inj₀ hi_nonneg hj_nonneg two_ne_zero).mp ((hsq i).trans (hsq j).symm)

/-- The canonical dual of `tightErasureFrameFinTwo` attains the harmonic lower bound
`erasureError1 = 1`. -/
theorem erasureError1_tightErasureFrameFinTwo_canonicalDual :
    erasureError1 ℂ tightErasureWeights tightErasureFrameFinTwo
      (canonicalDual ℂ tightErasureFrameFinTwo) = 1 := by
  have hq_pos : ∀ i : Fin 4, 0 < tightErasureWeights i := by
    intro i; fin_cases i <;> simp only [tightErasureWeights] <;> norm_num
  refine (PaperLib.FiniteFrame.IsDual.erasureError1_eq_one_iff
    hq_pos sum_inv_tightErasureWeights
    (PaperLib.FiniteFrame.IsFrame.isDual_canonicalDual isTight_tightErasureFrameFinTwo.isFrame)).mpr
    fun i ↦ ?_
  rw [PaperLib.FiniteFrame.IsTight.canonicalDual_apply isTight_tightErasureFrameFinTwo i,
    inner_smul_right, inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow,
    EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  fin_cases i <;>
    · simp only [Fin.isValue, tightErasureWeights, tightErasureFrameFinTwo,
        Matrix.cons_val_zero, Matrix.cons_val_one, norm_one, norm_zero, norm_neg]
      norm_num

/-- Every member `optimalDualFamilyFinTwo z` (`z : ℂ`) is a `1`-erasure optimal dual of
`tightErasureFrameFinTwo` with respect to `tightErasureWeights`. -/
theorem isOptimalDual1_optimalDualFamilyFinTwo (z : ℂ) :
    IsOptimalDual1 ℂ tightErasureWeights tightErasureFrameFinTwo (optimalDualFamilyFinTwo z) := by
  have hq_pos : ∀ i : Fin 4, 0 < tightErasureWeights i := by
    intro i; fin_cases i <;> simp [tightErasureWeights]
  rw [PaperLib.FiniteFrame.IsFrame.isOptimalDual1_iff_forall_mul_inner_eq_one
    hq_pos sum_inv_tightErasureWeights isTight_tightErasureFrameFinTwo.isFrame
    erasureError1_tightErasureFrameFinTwo_canonicalDual]
  refine ⟨isDual_iff_forall_sum_inner_smul_right.mpr fun x ↦ ?_, fun i ↦ ?_⟩
  · ext j
    rw [Fin.sum_univ_four]
    fin_cases j <;>
      · simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, tightErasureFrameFinTwo,
          optimalDualFamilyFinTwo, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
          EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two,
          Matrix.cons_val_zero, Matrix.cons_val_one, Pi.star_apply, RCLike.star_def, map_one,
          map_zero, map_neg]
        ring
  · fin_cases i <;>
      · simp only [Fin.isValue, tightErasureWeights, tightErasureFrameFinTwo,
          optimalDualFamilyFinTwo, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
          Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Pi.star_apply,
          RCLike.star_def, map_one, map_zero, map_neg]
        push_cast
        ring

/-- Exhaustive classification of all `1`-erasure optimal duals of `tightErasureFrameFinTwo`: a
family `Ψ` is `1`-erasure optimal if and only if `Ψ ∈ Set.range optimalDualFamilyFinTwo`. -/
theorem isOptimalDual1_tightErasureFrameFinTwo_iff
    {Ψ : Fin 4 → EuclideanSpace ℂ (Fin 2)} :
    IsOptimalDual1 ℂ tightErasureWeights tightErasureFrameFinTwo Ψ ↔
      Ψ ∈ Set.range optimalDualFamilyFinTwo := by
  refine ⟨fun hΨ ↦ ?_, by rintro ⟨z, rfl⟩; exact isOptimalDual1_optimalDualFamilyFinTwo z⟩
  have hq_pos : ∀ i : Fin 4, 0 < tightErasureWeights i := by
    intro i; fin_cases i <;> simp [tightErasureWeights]
  obtain ⟨hdual, hdiag⟩ :=
    (PaperLib.FiniteFrame.IsFrame.isOptimalDual1_iff_forall_mul_inner_eq_one
      hq_pos sum_inv_tightErasureWeights isTight_tightErasureFrameFinTwo.isFrame
      erasureError1_tightErasureFrameFinTwo_canonicalDual).mp hΨ
  have hd0 := hdiag 0
  have hd1 := hdiag 1
  have hd2 := hdiag 2
  have hd3 := hdiag 3
  simp only [Fin.isValue, tightErasureWeights, tightErasureFrameFinTwo,
    EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, Pi.star_apply, RCLike.star_def, map_one, map_zero,
    map_neg] at hd0 hd1 hd2 hd3
  push_cast at hd0 hd1 hd2 hd3
  have he0 := hdual.sum_inner_smul_right (WithLp.toLp 2 ![1, 0])
  have he0_0 := congrArg (fun v : EuclideanSpace ℂ (Fin 2) ↦ v 0) he0
  have he0_1 := congrArg (fun v : EuclideanSpace ℂ (Fin 2) ↦ v 1) he0
  have he1 := hdual.sum_inner_smul_right (WithLp.toLp 2 ![0, 1])
  have he1_0 := congrArg (fun v : EuclideanSpace ℂ (Fin 2) ↦ v 0) he1
  have he1_1 := congrArg (fun v : EuclideanSpace ℂ (Fin 2) ↦ v 1) he1
  simp only [Fin.sum_univ_four, Fin.isValue, tightErasureFrameFinTwo, PiLp.add_apply,
    PiLp.smul_apply, smul_eq_mul, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
    Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Pi.star_apply, RCLike.star_def,
    map_one, map_zero, map_neg] at he0_0 he0_1 he1_0 he1_1
  set z : ℂ := Ψ 2 0 - 1 / 3
  have hΨ00 : Ψ 0 0 = 1 / 3 := by linear_combination (1 / 3 : ℂ) * hd0
  have hΨ11 : Ψ 1 1 = 1 / 3 := by linear_combination (1 / 3 : ℂ) * hd1
  have hΨ20 : Ψ 2 0 = 1 / 3 + z := by simp [z]
  have hΨ21 : Ψ 2 1 = 1 / 3 - z := by linear_combination (2 / 3 : ℂ) * hd2 - hΨ20
  have hΨ30 : Ψ 3 0 = 1 / 3 - z := by linear_combination he0_0 - hΨ00 - hΨ20
  have hΨ31 : Ψ 3 1 = -1 / 3 - z := by linear_combination -(2 / 3 : ℂ) * hd3 + hΨ30
  have hΨ01 : Ψ 0 1 = 2 * z := by linear_combination he0_1 - hΨ21 - hΨ31
  have hΨ10 : Ψ 1 0 = -2 * z := by linear_combination he1_0 - hΨ20 + hΨ30
  refine ⟨z, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [optimalDualFamilyFinTwo, hΨ00, hΨ01, hΨ10, hΨ11, hΨ20, hΨ21, hΨ30, hΨ31]

/-- Injectivity of `z ↦ optimalDualFamilyFinTwo z`. -/
theorem injective_optimalDualFamilyFinTwo : Function.Injective optimalDualFamilyFinTwo := by
  intro z w hzw
  have h01 := congrArg (fun v : EuclideanSpace ℂ (Fin 2) ↦ v 1) (congrFun hzw 0)
  simp only [optimalDualFamilyFinTwo, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero]
    at h01
  exact mul_left_cancel₀ two_ne_zero h01

/-- Non-uniqueness of `1`-erasure optimal duals: the type of `1`-erasure optimal duals of
`tightErasureFrameFinTwo` is not a subsingleton. -/
theorem not_subsingleton_optimalDual1_tightErasureFrameFinTwo :
    ¬ Subsingleton
        {Ψ // IsOptimalDual1 ℂ tightErasureWeights tightErasureFrameFinTwo Ψ} := by
  intro hsub
  have heq : (⟨optimalDualFamilyFinTwo 0, isOptimalDual1_optimalDualFamilyFinTwo 0⟩ :
      {Ψ // IsOptimalDual1 ℂ tightErasureWeights tightErasureFrameFinTwo Ψ}) =
      ⟨optimalDualFamilyFinTwo 1, isOptimalDual1_optimalDualFamilyFinTwo 1⟩ :=
    Subsingleton.elim _ _
  exact zero_ne_one (injective_optimalDualFamilyFinTwo (congrArg Subtype.val heq))

/-- `3`-element frame `([2, 0], [0, 1], [1, 1])` on `EuclideanSpace ℝ (Fin 2)` whose canonical dual
is strictly suboptimal for unit-weighted `1`-erasure error because `H₁ ∩ H₂ ≠ {0}`. -/
@[expose]
def suboptimalCanonicalFrameFinTwo : Fin 3 → EuclideanSpace ℝ (Fin 2)
  | 0 => WithLp.toLp 2 ![2, 0]
  | 1 => WithLp.toLp 2 ![0, 1]
  | 2 => WithLp.toLp 2 ![1, 1]

/-- Alternate dual `([7 / 18, -2 / 9], [-2 / 9, 5 / 9], [2 / 9, 4 / 9])` of
`suboptimalCanonicalFrameFinTwo`, obtained by perturbing the canonical dual along
`([-1 / 18, 0], [-1 / 9, 0], [1 / 9, 0])` to achieve strictly smaller `1`-erasure error `7 / 9`. -/
@[expose]
def betterDualFinTwo : Fin 3 → EuclideanSpace ℝ (Fin 2)
  | 0 => WithLp.toLp 2 ![7 / 18, -2 / 9]
  | 1 => WithLp.toLp 2 ![-2 / 9, 5 / 9]
  | 2 => WithLp.toLp 2 ![2 / 9, 4 / 9]

/-- `(suboptimalCanonicalFrameFinTwo, betterDualFinTwo)` is a dual frame pair on
`EuclideanSpace ℝ (Fin 2)`. -/
theorem isDual_suboptimalCanonicalFrameFinTwo_betterDual :
    IsDual ℝ suboptimalCanonicalFrameFinTwo betterDualFinTwo := by
  rw [isDual_iff_forall_sum_inner_smul_right]
  intro x
  ext j
  rw [Fin.sum_univ_three]
  fin_cases j <;>
    · simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, suboptimalCanonicalFrameFinTwo,
        betterDualFinTwo, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_two,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      ring

/-- `suboptimalCanonicalFrameFinTwo` is a finite frame on `EuclideanSpace ℝ (Fin 2)`. -/
theorem isFrame_suboptimalCanonicalFrameFinTwo : IsFrame ℝ suboptimalCanonicalFrameFinTwo :=
  isDual_suboptimalCanonicalFrameFinTwo_betterDual.isFrame_left

/-- Explicit coordinates of `canonicalDual ℝ suboptimalCanonicalFrameFinTwo`:
`([4 / 9, -2 / 9], [-1 / 9, 5 / 9], [1 / 9, 4 / 9])`. -/
theorem canonicalDual_suboptimalCanonicalFrameFinTwo :
    canonicalDual ℝ suboptimalCanonicalFrameFinTwo = fun i : Fin 3 ↦ match i with
      | 0 => WithLp.toLp 2 ![4 / 9, -2 / 9]
      | 1 => WithLp.toLp 2 ![-1 / 9, 5 / 9]
      | 2 => WithLp.toLp 2 ![1 / 9, 4 / 9] := by
  funext k
  set target : Fin 3 → EuclideanSpace ℝ (Fin 2) := fun i ↦ match i with
    | 0 => WithLp.toLp 2 ![4 / 9, -2 / 9]
    | 1 => WithLp.toLp 2 ![-1 / 9, 5 / 9]
    | 2 => WithLp.toLp 2 ![1 / 9, 4 / 9]
  have hcan : frameOp ℝ suboptimalCanonicalFrameFinTwo
      (canonicalDual ℝ suboptimalCanonicalFrameFinTwo k) = suboptimalCanonicalFrameFinTwo k := by
    rw [frameOp_apply]
    simpa only [inner_canonicalDual_symm suboptimalCanonicalFrameFinTwo _ k] using
      isFrame_suboptimalCanonicalFrameFinTwo.sum_canonicalDual_inner_smul
        (suboptimalCanonicalFrameFinTwo k)
  have htar : frameOp ℝ suboptimalCanonicalFrameFinTwo (target k) =
      suboptimalCanonicalFrameFinTwo k := by
    ext j
    rw [frameOp_apply, Fin.sum_univ_three]
    fin_cases k <;> fin_cases j <;>
      · simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, target,
          suboptimalCanonicalFrameFinTwo, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
          EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_two,
          Matrix.cons_val_zero, Matrix.cons_val_one]
        norm_num
  set diff : EuclideanSpace ℝ (Fin 2) :=
    canonicalDual ℝ suboptimalCanonicalFrameFinTwo k - target k
  have hdiff : frameOp ℝ suboptimalCanonicalFrameFinTwo diff = 0 := by
    rw [map_sub, hcan, htar, sub_self]
  have hsum0 : ∑ i : Fin 3, ‖⟪suboptimalCanonicalFrameFinTwo i, diff⟫_ℝ‖ ^ 2 = 0 := by
    rw [← re_inner_frameOp_self, hdiff, inner_zero_left, map_zero]
  have hana0 : TauCeti.analysisMap ℝ suboptimalCanonicalFrameFinTwo diff = 0 := by
    apply norm_eq_zero.mp
    apply sq_eq_zero_iff.mp
    rw [TauCeti.norm_analysisMap_sq]
    exact hsum0
  exact sub_eq_zero.mp
    (PaperLib.FiniteFrame.IsFrame.injective_analysisMap isFrame_suboptimalCanonicalFrameFinTwo
      (hana0.trans (map_zero _).symm))

/-- Unit-weighted `1`-erasure error of the canonical dual of `suboptimalCanonicalFrameFinTwo` is
`8 / 9`. -/
theorem erasureError1_suboptimalCanonicalFrameFinTwo_canonicalDual :
    erasureError1 ℝ (fun _ ↦ 1) suboptimalCanonicalFrameFinTwo
      (canonicalDual ℝ suboptimalCanonicalFrameFinTwo) = 8 / 9 := by
  have hdiag : ∀ i : Fin 3,
      (1 : ℝ) * ‖⟪suboptimalCanonicalFrameFinTwo i,
        canonicalDual ℝ suboptimalCanonicalFrameFinTwo i⟫_ℝ‖ =
        if i = 0 then 8 / 9 else 5 / 9 := fun i ↦ by
    rw [canonicalDual_suboptimalCanonicalFrameFinTwo, one_mul]
    fin_cases i <;>
      simp [suboptimalCanonicalFrameFinTwo, EuclideanSpace.inner_eq_star_dotProduct,
        dotProduct, Fin.sum_univ_two] <;>
      norm_num
  refine le_antisymm (erasureError1_le_iff.mpr fun i ↦ ?_) ?_
  · rw [hdiag i]
    split_ifs <;> norm_num
  · have h0 := le_erasureError1 ℝ (fun _ ↦ 1) suboptimalCanonicalFrameFinTwo
      (canonicalDual ℝ suboptimalCanonicalFrameFinTwo) 0
    have hdiag0 : (1 : ℝ) * ‖⟪suboptimalCanonicalFrameFinTwo 0,
        canonicalDual ℝ suboptimalCanonicalFrameFinTwo 0⟫_ℝ‖ = 8 / 9 := by
      simpa using hdiag 0
    rwa [hdiag0] at h0

/-- For `suboptimalCanonicalFrameFinTwo` with unit weights, `maxWeightSpan` and `subMaxWeightSpan`
are not disjoint (`H₁ ∩ H₂ ≠ {0}`). -/
theorem not_disjoint_maxWeightSpan_suboptimalCanonicalFrameFinTwo :
    ¬ Disjoint (maxWeightSpan ℝ (fun _ ↦ 1) suboptimalCanonicalFrameFinTwo)
        (subMaxWeightSpan ℝ (fun _ ↦ 1) suboptimalCanonicalFrameFinTwo) := by
  have hc_sq : maxWeightedParsevalNorm ℝ (fun _ ↦ 1) suboptimalCanonicalFrameFinTwo ^ 2 =
      8 / 9 := by
    rw [← erasureError1_canonicalDual ℝ (fun _ ↦ zero_le_one) suboptimalCanonicalFrameFinTwo]
    exact erasureError1_suboptimalCanonicalFrameFinTwo_canonicalDual
  have hc_nonneg := maxWeightedParsevalNorm_nonneg ℝ (fun _ ↦ 1) suboptimalCanonicalFrameFinTwo
  have hnorm_sq : ∀ i : Fin 3,
      ‖canonicalParseval ℝ suboptimalCanonicalFrameFinTwo i‖ ^ 2 =
        if i = 0 then 8 / 9 else 5 / 9 := fun i ↦ by
    rw [← norm_inner_canonicalDual_right, canonicalDual_suboptimalCanonicalFrameFinTwo]
    fin_cases i <;>
      simp [suboptimalCanonicalFrameFinTwo, EuclideanSpace.inner_eq_star_dotProduct,
        dotProduct, Fin.sum_univ_two] <;>
      norm_num
  have hmem0 : (0 : Fin 3) ∈ maxWeightSet ℝ (fun _ ↦ 1) suboptimalCanonicalFrameFinTwo := by
    rw [mem_maxWeightSet_iff, Real.sqrt_one, one_mul]
    have h0 : ‖canonicalParseval ℝ suboptimalCanonicalFrameFinTwo 0‖ ^ 2 = 8 / 9 := by
      simpa using hnorm_sq 0
    exact (pow_left_inj₀ (norm_nonneg _) hc_nonneg two_ne_zero).mp (h0.trans hc_sq.symm)
  have hmem1 : (1 : Fin 3) ∈ subMaxWeightSet ℝ (fun _ ↦ 1) suboptimalCanonicalFrameFinTwo := by
    rw [mem_subMaxWeightSet_iff, Real.sqrt_one, one_mul]
    intro heq
    have h1 : ‖canonicalParseval ℝ suboptimalCanonicalFrameFinTwo 1‖ ^ 2 = 5 / 9 := by
      simpa using hnorm_sq 1
    rw [heq, hc_sq] at h1
    norm_num at h1
  have hmem2 : (2 : Fin 3) ∈ subMaxWeightSet ℝ (fun _ ↦ 1) suboptimalCanonicalFrameFinTwo := by
    rw [mem_subMaxWeightSet_iff, Real.sqrt_one, one_mul]
    intro heq
    have h2 : ‖canonicalParseval ℝ suboptimalCanonicalFrameFinTwo 2‖ ^ 2 = 5 / 9 := by
      have h20 : (2 : Fin 3) ≠ 0 := by decide
      simpa [h20] using hnorm_sq 2
    rw [heq, hc_sq] at h2
    norm_num at h2
  intro hdisj
  have hv₁ : suboptimalCanonicalFrameFinTwo 0 ∈
      maxWeightSpan ℝ (fun _ ↦ 1) suboptimalCanonicalFrameFinTwo :=
    mem_maxWeightSpan_of_mem hmem0
  have hrel : suboptimalCanonicalFrameFinTwo 0 =
      (2 : ℝ) • suboptimalCanonicalFrameFinTwo 2 -
        (2 : ℝ) • suboptimalCanonicalFrameFinTwo 1 := by
    ext j
    fin_cases j <;> simp [suboptimalCanonicalFrameFinTwo]
  have hv₂ : suboptimalCanonicalFrameFinTwo 0 ∈
      subMaxWeightSpan ℝ (fun _ ↦ 1) suboptimalCanonicalFrameFinTwo := by
    rw [hrel]
    exact Submodule.sub_mem _
      (Submodule.smul_mem _ _ (mem_subMaxWeightSpan_of_mem hmem2))
      (Submodule.smul_mem _ _ (mem_subMaxWeightSpan_of_mem hmem1))
  have hv0 : suboptimalCanonicalFrameFinTwo 0 = 0 :=
    Submodule.disjoint_def.mp hdisj _ hv₁ hv₂
  have h20 : (suboptimalCanonicalFrameFinTwo 0) 0 = 0 :=
    congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hv0
  simp [suboptimalCanonicalFrameFinTwo] at h20

/-- Unit-weighted `1`-erasure error of `betterDualFinTwo` is `7 / 9`. -/
theorem erasureError1_suboptimalCanonicalFrameFinTwo_betterDual :
    erasureError1 ℝ (fun _ ↦ 1) suboptimalCanonicalFrameFinTwo betterDualFinTwo = 7 / 9 := by
  have h0 : (1 : ℝ) * ‖⟪suboptimalCanonicalFrameFinTwo 0, betterDualFinTwo 0⟫_ℝ‖ = 7 / 9 := by
    simp [suboptimalCanonicalFrameFinTwo, betterDualFinTwo,
      EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
    norm_num
  have h1 : (1 : ℝ) * ‖⟪suboptimalCanonicalFrameFinTwo 1, betterDualFinTwo 1⟫_ℝ‖ = 5 / 9 := by
    simp [suboptimalCanonicalFrameFinTwo, betterDualFinTwo,
      EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
  have h2 : (1 : ℝ) * ‖⟪suboptimalCanonicalFrameFinTwo 2, betterDualFinTwo 2⟫_ℝ‖ = 6 / 9 := by
    simp [suboptimalCanonicalFrameFinTwo, betterDualFinTwo,
      EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
    norm_num
  refine le_antisymm (erasureError1_le_iff.mpr fun i ↦ ?_) ?_
  · fin_cases i
    · rw [Fin.zero_eta, h0]
    · rw [Fin.mk_one, h1]; norm_num
    · change (1 : ℝ) * ‖⟪suboptimalCanonicalFrameFinTwo 2, betterDualFinTwo 2⟫_ℝ‖ ≤ 7 / 9
      rw [h2]; norm_num
  · exact h0 ▸ le_erasureError1 ℝ (fun _ ↦ 1) suboptimalCanonicalFrameFinTwo betterDualFinTwo 0

/-- Strict suboptimality inequality `erasureError1(betterDualFinTwo) < erasureError1(canonicalDual)`
(`7 / 9 < 8 / 9`) on `suboptimalCanonicalFrameFinTwo`. -/
theorem erasureError1_betterDualFinTwo_lt_canonicalDual :
    erasureError1 ℝ (fun _ ↦ 1) suboptimalCanonicalFrameFinTwo betterDualFinTwo <
      erasureError1 ℝ (fun _ ↦ 1) suboptimalCanonicalFrameFinTwo
        (canonicalDual ℝ suboptimalCanonicalFrameFinTwo) := by
  rw [erasureError1_suboptimalCanonicalFrameFinTwo_betterDual,
    erasureError1_suboptimalCanonicalFrameFinTwo_canonicalDual]
  norm_num

/-- Sharpness of `Disjoint (maxWeightSpan 𝕜 q Φ) (subMaxWeightSpan 𝕜 q Φ)`: the canonical dual of
`suboptimalCanonicalFrameFinTwo` is not `1`-erasure optimal for unit weights. -/
theorem not_isOptimalDual1_canonicalDual_suboptimalCanonicalFrameFinTwo :
    ¬ IsOptimalDual1 ℝ (fun _ ↦ 1) suboptimalCanonicalFrameFinTwo
        (canonicalDual ℝ suboptimalCanonicalFrameFinTwo) := by
  intro hopt
  exact not_le_of_gt erasureError1_betterDualFinTwo_lt_canonicalDual
    (hopt.erasureError1_le isDual_suboptimalCanonicalFrameFinTwo_betterDual)

end BenchmarkWitnesses

end PaperLib.FiniteFrame
