module

public import PaperLib.Statistics.OptimalDesign.MeasureKieferWolfowitz
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import Mathlib.Analysis.LocallyConvex.Separation

/-!
# Convex Pareto Scalarization and Cook–Wong Compound Optimal Designs

Develops two-criterion convex Pareto scalarization under Slater's constraint qualification and
instantiates it to Cook–Wong equivalence between constrained and compound optimal experimental
designs on finite-support discrete designs.

## Main declarations

* `Optimization.exists_paretoWeight_of_isMaxOn_constrained`,
  `Optimization.isMaxOn_constrained_of_compound`.
* `ProbabilityTheory.isConstrainedOptimalDesign`,
  `ProbabilityTheory.isConstrainedOptimalDesign_def`,
  `ProbabilityTheory.isConstrainedOptimalDesign_iff`,
  `ProbabilityTheory.isCompoundOptimalDesign`,
  `ProbabilityTheory.isCompoundOptimalDesign_def`,
  `ProbabilityTheory.isCompoundOptimalDesign_iff`.
* `ProbabilityTheory.exists_compoundOptimalDesign_of_constrained`,
  `ProbabilityTheory.isConstrainedOptimalDesign_of_compound`.
-/

public section

noncomputable section

open scoped BigOperators Matrix

/-! ### 1. General Two-Criterion Convex Pareto Scalarization -/

namespace Optimization

/-- **Slater-qualified two-criterion Pareto scalarization**: on a convex set `S`, if `x_star ∈ S`
maximizes a concave objective `φ₂` subject to `c ≤ φ₁ x` and Slater feasibility `c < φ₁ x₀`,
then there exists a scalarization weight `w ∈ [0, 1)` such that `x_star` maximizes
`w * φ₁ x + (1 - w) * φ₂ x` over `S` and satisfies complementary slackness
`w * (φ₁ x_star - c) = 0`. -/
theorem exists_paretoWeight_of_isMaxOn_constrained {E : Type*} [AddCommGroup E] [Module ℝ E]
    {S : Set E} (hS : Convex ℝ S) {φ₁ φ₂ : E → ℝ} (hφ₁ : ConcaveOn ℝ S φ₁)
    (hφ₂ : ConcaveOn ℝ S φ₂) {c : ℝ} {x_star : E} (hx_star : x_star ∈ S) (hc : c ≤ φ₁ x_star)
    (hmax : ∀ x ∈ S, c ≤ φ₁ x → φ₂ x ≤ φ₂ x_star) (hslater : ∃ x₀ ∈ S, c < φ₁ x₀) :
    ∃ w ∈ Set.Ico (0 : ℝ) 1,
      w * (φ₁ x_star - c) = 0 ∧
        ∀ x ∈ S, w * φ₁ x + (1 - w) * φ₂ x ≤ w * φ₁ x_star + (1 - w) * φ₂ x_star := by
  let K : Set (ℝ × ℝ) := ⋃ x : S, Set.Iio (φ₁ x.1) ×ˢ Set.Iio (φ₂ x.1)
  have hmem_K : ∀ {p : ℝ × ℝ}, p ∈ K ↔ ∃ x ∈ S, p.1 < φ₁ x ∧ p.2 < φ₂ x := by
    intro p
    simp only [K, Set.mem_iUnion, Set.mem_prod, Set.mem_Iio, Subtype.exists, exists_prop]
  have hK_open : IsOpen K := isOpen_iUnion fun _ ↦ isOpen_Iio.prod isOpen_Iio
  have hK_conv : Convex ℝ K := by
    refine convex_iff_forall_pos.mpr fun p hp q hq a b ha hb hab ↦ ?_
    obtain ⟨x, hx, hpx₁, hpx₂⟩ := hmem_K.mp hp
    obtain ⟨y, hy, hqy₁, hqy₂⟩ := hmem_K.mp hq
    refine hmem_K.mpr ⟨a • x + b • y, hS hx hy ha.le hb.le hab, ?_, ?_⟩
    · have hc₁ := hφ₁.2 hx hy ha.le hb.le hab
      simp only [smul_eq_mul] at hc₁
      exact (add_lt_add (mul_lt_mul_of_pos_left hpx₁ ha)
        (mul_lt_mul_of_pos_left hqy₁ hb)).trans_le hc₁
    · have hc₂ := hφ₂.2 hx hy ha.le hb.le hab
      simp only [smul_eq_mul] at hc₂
      exact (add_lt_add (mul_lt_mul_of_pos_left hpx₂ ha)
        (mul_lt_mul_of_pos_left hqy₂ hb)).trans_le hc₂
  have hnot_mem : (c, φ₂ x_star) ∉ K := by
    intro hmem
    obtain ⟨x, hx, hcx, hφx⟩ := hmem_K.mp hmem
    exact hφx.not_ge (hmax x hx hcx.le)
  obtain ⟨L, hL_sep⟩ := geometric_hahn_banach_open_point hK_conv hK_open hnot_mem
  let α₁ : ℝ := L (1, 0)
  let α₂ : ℝ := L (0, 1)
  have hL_eq (u v : ℝ) : L (u, v) = α₁ * u + α₂ * v := by
    have huv : (u, v) = u • ((1 : ℝ), (0 : ℝ)) + v • ((0 : ℝ), (1 : ℝ)) := by
      ext <;> simp
    conv_lhs => rw [huv]
    rw [L.map_add, L.map_smul, L.map_smul, smul_eq_mul, smul_eq_mul]
    ring
  have hsep (u v : ℝ) (h : (u, v) ∈ K) : α₁ * u + α₂ * v < α₁ * c + α₂ * φ₂ x_star := by
    simpa only [hL_eq] using hL_sep (u, v) h
  have hα₁ : 0 ≤ α₁ := by
    by_contra hlt; push Not at hlt
    let t : ℝ := max 1 ((α₁ * (φ₁ x_star - c) - α₂) / α₁)
    have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    have hK_pt : (φ₁ x_star - t, φ₂ x_star - 1) ∈ K :=
      hmem_K.mpr ⟨x_star, hx_star, by linarith, by linarith⟩
    have h1 := hsep _ _ hK_pt
    have h2 : α₁ * t ≤ α₁ * (φ₁ x_star - c) - α₂ := by
      have hle : (α₁ * (φ₁ x_star - c) - α₂) / α₁ ≤ t := le_max_right _ _
      have hmul := mul_le_mul_of_nonpos_left hle hlt.le
      rwa [mul_div_cancel₀ _ hlt.ne] at hmul
    linarith
  have hα₂ : 0 ≤ α₂ := by
    by_contra hlt; push Not at hlt
    let t : ℝ := max 1 (α₁ * (φ₁ x_star - 1 - c) / α₂)
    have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    have hK_pt : (φ₁ x_star - 1, φ₂ x_star - t) ∈ K :=
      hmem_K.mpr ⟨x_star, hx_star, by linarith, by linarith⟩
    have h1 := hsep _ _ hK_pt
    have h2 : α₂ * t ≤ α₁ * (φ₁ x_star - 1 - c) := by
      have hle : α₁ * (φ₁ x_star - 1 - c) / α₂ ≤ t := le_max_right _ _
      have hmul := mul_le_mul_of_nonpos_left hle hlt.le
      rwa [mul_div_cancel₀ _ hlt.ne] at hmul
    linarith
  have hα₂_pos : 0 < α₂ := by
    by_contra hle; push Not at hle
    have hα₂_zero : α₂ = 0 := le_antisymm hle hα₂
    obtain ⟨x₀, hx₀, hx₀_gt⟩ := hslater
    have hK_pt : ((c + φ₁ x₀) / 2, φ₂ x₀ - 1) ∈ K :=
      hmem_K.mpr ⟨x₀, hx₀, by linarith, by linarith⟩
    have h1 := hsep _ _ hK_pt
    rw [hα₂_zero, zero_mul, zero_mul, add_zero, add_zero] at h1
    nlinarith [mul_nonneg hα₁ (sub_pos.mpr hx₀_gt).le]
  have hden_pos : 0 < α₁ + α₂ := add_pos_of_nonneg_of_pos hα₁ hα₂_pos
  have hmain : ∀ x ∈ S, α₁ * φ₁ x + α₂ * φ₂ x ≤ α₁ * c + α₂ * φ₂ x_star := by
    intro x hx
    by_contra hgt; push Not at hgt
    let δ : ℝ := (α₁ * φ₁ x + α₂ * φ₂ x - (α₁ * c + α₂ * φ₂ x_star)) / (2 * (α₁ + α₂))
    have hδ_pos : 0 < δ := div_pos (sub_pos.mpr hgt) (by linarith)
    have hK_pt : (φ₁ x - δ, φ₂ x - δ) ∈ K :=
      hmem_K.mpr ⟨x, hx, sub_lt_self _ hδ_pos, sub_lt_self _ hδ_pos⟩
    have h1 := hsep _ _ hK_pt
    have h2 : (α₁ + α₂) * δ = (α₁ * φ₁ x + α₂ * φ₂ x - (α₁ * c + α₂ * φ₂ x_star)) / 2 := by
      dsimp only [δ]; field_simp [hden_pos.ne']
    linarith
  let w : ℝ := α₁ / (α₁ + α₂)
  have hw_mem : w ∈ Set.Ico (0 : ℝ) 1 :=
    ⟨div_nonneg hα₁ hden_pos.le, (div_lt_one hden_pos).mpr (lt_add_of_pos_right α₁ hα₂_pos)⟩
  have hw_sub : 1 - w = α₂ / (α₁ + α₂) := by
    dsimp only [w]; field_simp [hden_pos.ne']; ring
  have hw_bound : ∀ x ∈ S, w * φ₁ x + (1 - w) * φ₂ x ≤ w * c + (1 - w) * φ₂ x_star := by
    intro x hx
    rw [show w * φ₁ x + (1 - w) * φ₂ x = (α₁ * φ₁ x + α₂ * φ₂ x) / (α₁ + α₂) by
        dsimp only [w]; rw [hw_sub]; ring,
      show w * c + (1 - w) * φ₂ x_star = (α₁ * c + α₂ * φ₂ x_star) / (α₁ + α₂) by
        dsimp only [w]; rw [hw_sub]; ring]
    exact div_le_div_of_nonneg_right (hmain x hx) hden_pos.le
  have hslack : w * (φ₁ x_star - c) = 0 :=
    le_antisymm (by linarith [hw_bound x_star hx_star])
      (mul_nonneg hw_mem.1 (sub_nonneg.mpr hc))
  refine ⟨w, hw_mem, hslack, fun x hx ↦ ?_⟩
  have hwc : w * c = w * φ₁ x_star := by linarith
  linarith [hw_bound x hx]

/-- **Converse of two-criterion scalarization**: if `x_star ∈ S` maximizes `w * φ₁ + (1 - w) * φ₂`
over `S` for `w ∈ [0, 1)` and satisfies complementary slackness `w * (φ₁ x_star - c) = 0`, then
`x_star` maximizes `φ₂` subject to `c ≤ φ₁ x`. -/
theorem isMaxOn_constrained_of_compound {E : Type*} {S : Set E} {φ₁ φ₂ : E → ℝ} {c w : ℝ}
    {x_star : E} (hw : w ∈ Set.Ico (0 : ℝ) 1) (hslack : w * (φ₁ x_star - c) = 0)
    (hmax : ∀ x ∈ S, w * φ₁ x + (1 - w) * φ₂ x ≤ w * φ₁ x_star + (1 - w) * φ₂ x_star) :
    ∀ x ∈ S, c ≤ φ₁ x → φ₂ x ≤ φ₂ x_star := by
  intro x hx hcx
  have h1 : w * φ₁ x_star = w * c := by linarith
  have h2 : w * c ≤ w * φ₁ x := mul_le_mul_of_nonneg_left hcx hw.1
  have h3 : (1 - w) * φ₂ x ≤ (1 - w) * φ₂ x_star := by linarith [hmax x hx]
  exact le_of_mul_le_mul_left h3 (sub_pos.mpr hw.2)

end Optimization

/-! ### 2. Cook–Wong Constrained and Compound Optimal Experimental Designs -/

namespace ProbabilityTheory

section CompoundOptimalDesign

variable {X ι : Type*}

/-- A discrete design `ξ_star` is **constrained optimal** maximizing `φ₂ (infoMatrix f ξ)`
subject to `c ≤ φ₁ (infoMatrix f ξ)` over all discrete designs `ξ` with positive-definite
information matrix. -/
def isConstrainedOptimalDesign (φ₁ φ₂ : Matrix ι ι ℝ → ℝ) (f : X → ι → ℝ)
    (c : ℝ) (ξ_star : DiscreteDesign X) : Prop :=
  (infoMatrix f ξ_star).PosDef ∧ c ≤ φ₁ (infoMatrix f ξ_star) ∧
    ∀ ξ : DiscreteDesign X, (infoMatrix f ξ).PosDef → c ≤ φ₁ (infoMatrix f ξ) →
      φ₂ (infoMatrix f ξ) ≤ φ₂ (infoMatrix f ξ_star)

theorem isConstrainedOptimalDesign_def (φ₁ φ₂ : Matrix ι ι ℝ → ℝ) (f : X → ι → ℝ)
    (c : ℝ) (ξ_star : DiscreteDesign X) :
    isConstrainedOptimalDesign φ₁ φ₂ f c ξ_star =
      ((infoMatrix f ξ_star).PosDef ∧ c ≤ φ₁ (infoMatrix f ξ_star) ∧
        ∀ ξ : DiscreteDesign X, (infoMatrix f ξ).PosDef → c ≤ φ₁ (infoMatrix f ξ) →
          φ₂ (infoMatrix f ξ) ≤ φ₂ (infoMatrix f ξ_star)) := by rfl

theorem isConstrainedOptimalDesign_iff
    (φ₁ φ₂ : Matrix ι ι ℝ → ℝ) (f : X → ι → ℝ) (c : ℝ) (ξ_star : DiscreteDesign X) :
    isConstrainedOptimalDesign φ₁ φ₂ f c ξ_star ↔
      (infoMatrix f ξ_star).PosDef ∧ c ≤ φ₁ (infoMatrix f ξ_star) ∧
        ∀ ξ : DiscreteDesign X, (infoMatrix f ξ).PosDef → c ≤ φ₁ (infoMatrix f ξ) →
          φ₂ (infoMatrix f ξ) ≤ φ₂ (infoMatrix f ξ_star) := by rfl

/-- A discrete design `ξ_star` is **compound optimal** with weight `w` if `infoMatrix f ξ_star`
is positive definite and maximizes `w * φ₁ (infoMatrix f ξ) + (1 - w) * φ₂ (infoMatrix f ξ)` over
all discrete designs `ξ` with positive-definite information matrix. -/
def isCompoundOptimalDesign (φ₁ φ₂ : Matrix ι ι ℝ → ℝ) (f : X → ι → ℝ) (w : ℝ)
    (ξ_star : DiscreteDesign X) : Prop :=
  (infoMatrix f ξ_star).PosDef ∧
    ∀ ξ : DiscreteDesign X, (infoMatrix f ξ).PosDef →
      w * φ₁ (infoMatrix f ξ) + (1 - w) * φ₂ (infoMatrix f ξ) ≤
        w * φ₁ (infoMatrix f ξ_star) + (1 - w) * φ₂ (infoMatrix f ξ_star)

theorem isCompoundOptimalDesign_def (φ₁ φ₂ : Matrix ι ι ℝ → ℝ) (f : X → ι → ℝ)
    (w : ℝ) (ξ_star : DiscreteDesign X) :
    isCompoundOptimalDesign φ₁ φ₂ f w ξ_star =
      ((infoMatrix f ξ_star).PosDef ∧
        ∀ ξ : DiscreteDesign X, (infoMatrix f ξ).PosDef →
          w * φ₁ (infoMatrix f ξ) + (1 - w) * φ₂ (infoMatrix f ξ) ≤
            w * φ₁ (infoMatrix f ξ_star) + (1 - w) * φ₂ (infoMatrix f ξ_star)) := by rfl

theorem isCompoundOptimalDesign_iff
    (φ₁ φ₂ : Matrix ι ι ℝ → ℝ) (f : X → ι → ℝ) (w : ℝ) (ξ_star : DiscreteDesign X) :
    isCompoundOptimalDesign φ₁ φ₂ f w ξ_star ↔
      (infoMatrix f ξ_star).PosDef ∧
        ∀ ξ : DiscreteDesign X, (infoMatrix f ξ).PosDef →
          w * φ₁ (infoMatrix f ξ) + (1 - w) * φ₂ (infoMatrix f ξ) ≤
            w * φ₁ (infoMatrix f ξ_star) + (1 - w) * φ₂ (infoMatrix f ξ_star) := by rfl

/-- **Cook–Wong theorem (constrained to compound)**: if `φ₁` and `φ₂` are concave on the
positive-definite matrix cone, `ξ_star` is constrained optimal for `c`, and some positive-definite
design satisfies the strict Slater bound `c < φ₁ (infoMatrix f ξ₀)`, then there exists
`w ∈ [0, 1)` such that `ξ_star` is compound optimal with weight `w` and satisfies complementary
slackness `w * (φ₁ (infoMatrix f ξ_star) - c) = 0`. -/
theorem exists_compoundOptimalDesign_of_constrained {φ₁ φ₂ : Matrix ι ι ℝ → ℝ}
    (hφ₁ : ConcaveOn ℝ {M : Matrix ι ι ℝ | M.PosDef} φ₁)
    (hφ₂ : ConcaveOn ℝ {M : Matrix ι ι ℝ | M.PosDef} φ₂)
    {f : X → ι → ℝ} {c : ℝ} {ξ_star : DiscreteDesign X}
    (hopt : isConstrainedOptimalDesign φ₁ φ₂ f c ξ_star)
    (hslater : ∃ ξ₀ : DiscreteDesign X, (infoMatrix f ξ₀).PosDef ∧ c < φ₁ (infoMatrix f ξ₀)) :
    ∃ w ∈ Set.Ico (0 : ℝ) 1,
      w * (φ₁ (infoMatrix f ξ_star) - c) = 0 ∧
        isCompoundOptimalDesign φ₁ φ₂ f w ξ_star := by
  rw [isConstrainedOptimalDesign_iff] at hopt
  let S : Set (Matrix ι ι ℝ) := {M : Matrix ι ι ℝ | ∃ ξ : DiscreteDesign X,
    infoMatrix f ξ = M ∧ M.PosDef}
  have hS_sub : S ⊆ {M : Matrix ι ι ℝ | M.PosDef} := by
    rintro M ⟨_, _, hM⟩
    exact hM
  have hS_conv : Convex ℝ S := by
    refine convex_iff_forall_pos.mpr ?_
    rintro M₁ ⟨ξ₁, rfl, hM₁⟩ M₂ ⟨ξ₂, rfl, hM₂⟩ a b ha hb hab
    have hb1 : b ≤ 1 := by linarith
    refine ⟨DiscreteDesign.mix ξ₁ ξ₂ hb.le hb1, ?_, (hM₁.smul ha).add (hM₂.smul hb)⟩
    rw [infoMatrix_mix, show (1 : ℝ) - b = a by linarith]
  obtain ⟨ξ₀, hξ₀_pos, hξ₀_gt⟩ := hslater
  have hmax_S : ∀ M ∈ S, c ≤ φ₁ M → φ₂ M ≤ φ₂ (infoMatrix f ξ_star) := by
    rintro M ⟨ξ, rfl, hM⟩ hcM
    exact hopt.2.2 ξ hM hcM
  obtain ⟨w, hw, hslack, hcomp⟩ := Optimization.exists_paretoWeight_of_isMaxOn_constrained
    hS_conv (hφ₁.subset hS_sub hS_conv) (hφ₂.subset hS_sub hS_conv)
    ⟨ξ_star, rfl, hopt.1⟩ hopt.2.1 hmax_S ⟨infoMatrix f ξ₀, ⟨ξ₀, rfl, hξ₀_pos⟩, hξ₀_gt⟩
  refine ⟨w, hw, hslack, (isCompoundOptimalDesign_iff _ _ _ _ _).mpr ⟨hopt.1, fun ξ hξ ↦ ?_⟩⟩
  exact hcomp (infoMatrix f ξ) ⟨ξ, rfl, hξ⟩

/-- **Cook–Wong theorem (compound to constrained)**: if `w ∈ [0, 1)`,
`c ≤ φ₁ (infoMatrix f ξ_star)`, complementary slackness `w * (φ₁ (infoMatrix f ξ_star) - c) = 0`
holds, and `ξ_star` is compound optimal with weight `w`, then `ξ_star` is constrained optimal
for `c`. -/
theorem isConstrainedOptimalDesign_of_compound {φ₁ φ₂ : Matrix ι ι ℝ → ℝ}
    (f : X → ι → ℝ) {c w : ℝ} {ξ_star : DiscreteDesign X} (hw : w ∈ Set.Ico (0 : ℝ) 1)
    (hc : c ≤ φ₁ (infoMatrix f ξ_star)) (hslack : w * (φ₁ (infoMatrix f ξ_star) - c) = 0)
    (hopt : isCompoundOptimalDesign φ₁ φ₂ f w ξ_star) :
    isConstrainedOptimalDesign φ₁ φ₂ f c ξ_star := by
  rw [isCompoundOptimalDesign_iff] at hopt
  rw [isConstrainedOptimalDesign_iff]
  refine ⟨hopt.1, hc, fun ξ hξ hcξ ↦ ?_⟩
  let S : Set (Matrix ι ι ℝ) := {M : Matrix ι ι ℝ | ∃ η : DiscreteDesign X,
    infoMatrix f η = M ∧ M.PosDef}
  exact Optimization.isMaxOn_constrained_of_compound (S := S) hw hslack
    (fun M ⟨η, hη, hM⟩ ↦ hη ▸ hopt.2 η (hη ▸ hM)) (infoMatrix f ξ) ⟨ξ, rfl, hξ⟩ hcξ

end CompoundOptimalDesign

end ProbabilityTheory
