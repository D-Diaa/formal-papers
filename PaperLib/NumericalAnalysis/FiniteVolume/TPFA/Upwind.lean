module

public import PaperLib.Analysis.FixedPoint.SchaeferRetraction
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.Topology.Algebra.Module.FiniteDimension

import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Symmetric Two-Point Upwind Mobility, Flux Calculus, and Conductance Networks

Reusable TPFA upwind mobility and flux calculus, min/max-mobility dissipation bounds, connected
Dirichlet conductance network coercivity and bijectivity, graph-path pressure bounds, Schaefer
homotopy existence, and Crandall--Tartar monotone uniqueness on arbitrary finite cell and
Dirichlet boundary-face index types.

## Main declarations (`PaperLib.NumericalAnalysis.TPFA`)

- **Upwind calculus**: `upwindMobility`, `upwindFlux`, regime/symmetry/bound/affine/pos-part
  lemmas, `continuous_upwindFlux`, `exists_no_upwind_solution_of_discontinuous`,
  `monotone_upwindFlux_left`, `antitone_upwindFlux_right`.
- **Min/max dissipation**: `isGreatest_image_uIcc_of_monotone`, `isLeast_image_uIcc_of_monotone`,
  `upwindMobility_eq_hardy`, `upwindMobility_mul_eq_hardy`,
  `max_mobility_mul_le_upwindMobility_mul`, `max_mobility_sq_le_upwindMobility_mul_add`,
  `max_mobility_sq_le_upwindMobility_sq_add`.
- **Conductance networks**: `IsConnectedDirichletNetwork`, `lumpedDirWeight`, `dirichletEnergy`,
  `dirichletLaplacian`, `sum_mul_dirichletLaplacian_eq_dirichletEnergy`,
  `exists_coercive_const_dirichletEnergy`, `dirichletLaplacianEquiv`,
  `dirichletLaplacianContinuousEquiv`.
- **Bounds, existence, uniqueness**: `exists_lower_bound_of_edge_dissipation`,
  `exists_upper_bound_of_edge_dissipation`, `upwindResidual`, `upwindResidual_homotopy_eq`,
  `exists_upwindSolution_of_homotopy_bound`, `norm_le_of_homotopy_solution`, `eq_of_upwindSolution`.
- **Witnesses**: `isConnectedDirichletNetwork_finTwo`,
  `not_isConnectedDirichletNetwork_zeroDir_finTwo`, `exists_nonunique_pureNeumann_saturated_finTwo`.
-/

public section

namespace PaperLib.NumericalAnalysis.TPFA

section UpwindCalculus

/-- Symmetric two-point upwind mobility selecting the upstream value when potential heads differ
and their arithmetic mean on ties. -/
@[expose]
noncomputable def upwindMobility (ϑ₁ ϑ₂ m₁ m₂ : ℝ) : ℝ :=
  if ϑ₂ < ϑ₁ then m₁ else if ϑ₁ < ϑ₂ then m₂ else (m₁ + m₂) / 2

lemma upwindMobility_def (ϑ₁ ϑ₂ m₁ m₂ : ℝ) :
    upwindMobility ϑ₁ ϑ₂ m₁ m₂ =
      if ϑ₂ < ϑ₁ then m₁ else if ϑ₁ < ϑ₂ then m₂ else (m₁ + m₂) / 2 := rfl

@[simp, grind =] lemma upwindMobility_of_gt {ϑ₁ ϑ₂ : ℝ} (h : ϑ₂ < ϑ₁) (m₁ m₂ : ℝ) :
    upwindMobility ϑ₁ ϑ₂ m₁ m₂ = m₁ := by rw [upwindMobility_def]; split_ifs; rfl

@[simp, grind =] lemma upwindMobility_of_lt {ϑ₁ ϑ₂ : ℝ} (h : ϑ₁ < ϑ₂) (m₁ m₂ : ℝ) :
    upwindMobility ϑ₁ ϑ₂ m₁ m₂ = m₂ := by
  rw [upwindMobility_def]; split_ifs <;> first | rfl | linarith

@[simp, grind =] lemma upwindMobility_self (ϑ m₁ m₂ : ℝ) :
    upwindMobility ϑ ϑ m₁ m₂ = (m₁ + m₂) / 2 := by
  rw [upwindMobility_def]; split_ifs <;> first | rfl | linarith

lemma upwindMobility_symm (ϑ₁ ϑ₂ m₁ m₂ : ℝ) :
    upwindMobility ϑ₂ ϑ₁ m₂ m₁ = upwindMobility ϑ₁ ϑ₂ m₁ m₂ := by
  rcases lt_trichotomy ϑ₁ ϑ₂ with h | rfl | h <;> [simp [h]; simp [add_comm]; simp [h]]

lemma min_le_upwindMobility (ϑ₁ ϑ₂ m₁ m₂ : ℝ) : min m₁ m₂ ≤ upwindMobility ϑ₁ ϑ₂ m₁ m₂ := by
  rcases lt_trichotomy ϑ₁ ϑ₂ with h | rfl | h <;>
    [simp [h]; (rw [upwindMobility_self]; linarith [min_le_left m₁ m₂, min_le_right m₁ m₂]);
      simp [h]]

lemma upwindMobility_le_max (ϑ₁ ϑ₂ m₁ m₂ : ℝ) : upwindMobility ϑ₁ ϑ₂ m₁ m₂ ≤ max m₁ m₂ := by
  rcases lt_trichotomy ϑ₁ ϑ₂ with h | rfl | h <;>
    [simp [h]; (rw [upwindMobility_self]; linarith [le_max_left m₁ m₂, le_max_right m₁ m₂]);
      simp [h]]

lemma upwindMobility_nonneg {ϑ₁ ϑ₂ m₁ m₂ : ℝ} (hm₁ : 0 ≤ m₁) (hm₂ : 0 ≤ m₂) :
    0 ≤ upwindMobility ϑ₁ ϑ₂ m₁ m₂ := (le_min hm₁ hm₂).trans (min_le_upwindMobility _ _ _ _)

lemma upwindMobility_pos {ϑ₁ ϑ₂ m₁ m₂ : ℝ} (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) :
    0 < upwindMobility ϑ₁ ϑ₂ m₁ m₂ := (lt_min hm₁ hm₂).trans_le (min_le_upwindMobility _ _ _ _)

lemma upwindMobility_affine (ϑ₁ ϑ₂ γ c m₁ m₂ : ℝ) :
    upwindMobility ϑ₁ ϑ₂ ((1 - γ) * c + γ * m₁) ((1 - γ) * c + γ * m₂) =
      (1 - γ) * c + γ * upwindMobility ϑ₁ ϑ₂ m₁ m₂ := by
  rcases lt_trichotomy ϑ₁ ϑ₂ with h | rfl | h <;> [simp [h]; (simp; ring); simp [h]]

/-- Two-point upwind numerical flux `w * upwindMobility ϑ₁ ϑ₂ m₁ m₂ * (ϑ₁ - ϑ₂)`. -/
@[expose]
noncomputable def upwindFlux (w ϑ₁ ϑ₂ m₁ m₂ : ℝ) : ℝ :=
  w * upwindMobility ϑ₁ ϑ₂ m₁ m₂ * (ϑ₁ - ϑ₂)

lemma upwindFlux_def (w ϑ₁ ϑ₂ m₁ m₂ : ℝ) :
    upwindFlux w ϑ₁ ϑ₂ m₁ m₂ = w * upwindMobility ϑ₁ ϑ₂ m₁ m₂ * (ϑ₁ - ϑ₂) := rfl

@[simp, grind =] lemma upwindFlux_self (w ϑ m₁ m₂ : ℝ) : upwindFlux w ϑ ϑ m₁ m₂ = 0 := by
  simp [upwindFlux_def]

@[simp, grind =] lemma upwindFlux_zero_left (ϑ₁ ϑ₂ m₁ m₂ : ℝ) : upwindFlux 0 ϑ₁ ϑ₂ m₁ m₂ = 0 := by
  simp [upwindFlux_def]

@[simp, grind =] lemma upwindFlux_of_gt (w : ℝ) {ϑ₁ ϑ₂ : ℝ} (h : ϑ₂ < ϑ₁) (m₁ m₂ : ℝ) :
    upwindFlux w ϑ₁ ϑ₂ m₁ m₂ = w * m₁ * (ϑ₁ - ϑ₂) := by simp [upwindFlux_def, h]

@[simp, grind =] lemma upwindFlux_of_lt (w : ℝ) {ϑ₁ ϑ₂ : ℝ} (h : ϑ₁ < ϑ₂) (m₁ m₂ : ℝ) :
    upwindFlux w ϑ₁ ϑ₂ m₁ m₂ = w * m₂ * (ϑ₁ - ϑ₂) := by simp [upwindFlux_def, h]

lemma upwindFlux_skew (w ϑ₁ ϑ₂ m₁ m₂ : ℝ) :
    upwindFlux w ϑ₂ ϑ₁ m₂ m₁ = -upwindFlux w ϑ₁ ϑ₂ m₁ m₂ := by
  rw [upwindFlux_def, upwindFlux_def, upwindMobility_symm]; ring

lemma upwindFlux_affine (w ϑ₁ ϑ₂ γ c m₁ m₂ : ℝ) :
    upwindFlux w ϑ₁ ϑ₂ ((1 - γ) * c + γ * m₁) ((1 - γ) * c + γ * m₂) =
      (1 - γ) * (w * c * (ϑ₁ - ϑ₂)) + γ * upwindFlux w ϑ₁ ϑ₂ m₁ m₂ := by
  rw [upwindFlux_def, upwindFlux_def, upwindMobility_affine]; ring

lemma upwindFlux_eq_pos_part (w ϑ₁ ϑ₂ m₁ m₂ : ℝ) :
    upwindFlux w ϑ₁ ϑ₂ m₁ m₂ = w * (m₁ * max (ϑ₁ - ϑ₂) 0 - m₂ * max (ϑ₂ - ϑ₁) 0) := by
  rcases lt_trichotomy ϑ₁ ϑ₂ with h | rfl | h
  · rw [upwindFlux_of_lt w h, max_eq_right (sub_nonpos.mpr h.le),
      max_eq_left (sub_nonneg.mpr h.le)]; ring
  · simp
  · rw [upwindFlux_of_gt w h, max_eq_left (sub_nonneg.mpr h.le),
      max_eq_right (sub_nonpos.mpr h.le)]; ring

private lemma continuous_upwindFlux_comp {α : Type*} [TopologicalSpace α] (w ψ₁ ψ₂ : ℝ)
    {f₁ f₂ : α → ℝ} {μ₁ μ₂ : ℝ → ℝ} (hf₁ : Continuous f₁) (hf₂ : Continuous f₂)
    (hμ₁ : Continuous μ₁) (hμ₂ : Continuous μ₂) :
    Continuous (fun x ↦ upwindFlux w (f₁ x + ψ₁) (f₂ x + ψ₂) (μ₁ (f₁ x)) (μ₂ (f₂ x))) := by
  simp_rw [upwindFlux_eq_pos_part]
  exact continuous_const.mul
    (((hμ₁.comp hf₁).mul (((hf₁.add continuous_const).sub (hf₂.add continuous_const)).max
      continuous_const)).sub
     ((hμ₂.comp hf₂).mul (((hf₂.add continuous_const).sub (hf₁.add continuous_const)).max
      continuous_const)))

/-- Joint continuity of `(p₁, p₂) ↦ upwindFlux w (p₁ + ψ₁) (p₂ + ψ₂) (μ₁ p₁) (μ₂ p₂)`. -/
theorem continuous_upwindFlux (w ψ₁ ψ₂ : ℝ) {μ₁ μ₂ : ℝ → ℝ}
    (hμ₁ : Continuous μ₁) (hμ₂ : Continuous μ₂) :
    Continuous (fun p : ℝ × ℝ ↦ upwindFlux w (p.1 + ψ₁) (p.2 + ψ₂) (μ₁ p.1) (μ₂ p.2)) :=
  continuous_upwindFlux_comp w ψ₁ ψ₂ continuous_fst continuous_snd hμ₁ hμ₂

/-- Sharpness of mobility continuity: a strictly increasing discontinuous mobility `η` with
`η 0 = 0`, `η 1 = 1` and smooth strictly increasing `S : ℝ → (0, 1)` yield a scalar upwind balance
with no solution. -/
theorem exists_no_upwind_solution_of_discontinuous :
    ∃ (η S : ℝ → ℝ) (s₀ pD : ℝ),
      StrictMono η ∧ η 0 = 0 ∧ η 1 = 1 ∧
      ContDiff ℝ ⊤ S ∧ StrictMono S ∧ (∀ p, S p ∈ Set.Ioo (0 : ℝ) 1) ∧
      s₀ ∈ Set.Icc (0 : ℝ) 1 ∧
      ¬ ∃ p : ℝ, (S p - s₀) + upwindFlux 1 p pD (η (S p)) (η (S pD)) = 0 := by
  let η : ℝ → ℝ := fun s ↦ if s ≤ 1 / 2 then s / 2 else (s + 1) / 2
  let S : ℝ → ℝ := fun p ↦ (1 + Real.exp (-p))⁻¹
  have hS_mono : StrictMono S := fun a b hab ↦ inv_strictAnti₀ (by positivity)
    (by linarith [Real.exp_lt_exp.mpr (neg_lt_neg hab)])
  refine ⟨η, S, 1, -1, fun a b hab ↦ by dsimp only [η]; split_ifs <;> linarith,
    by norm_num [η], by norm_num [η],
    ContDiff.inv (contDiff_const.add (Real.contDiff_exp.comp contDiff_neg))
      fun p ↦ ne_of_gt (by positivity), hS_mono,
    fun p ↦ have := Real.exp_pos (-p);
      ⟨inv_pos.mpr (by linarith), inv_lt_one_iff₀.mpr (Or.inr (by linarith))⟩,
    ⟨zero_le_one, le_rfl⟩, ?_⟩
  rintro ⟨p, hp⟩
  have hS0 : S 0 = 1 / 2 := by norm_num [S]
  have hS_pos : ∀ x, 0 < S x := fun x ↦ inv_pos.mpr (by positivity)
  rcases le_or_gt p 0 with hp0 | hp0
  · have hSp_le : S p ≤ 1 / 2 := hS0 ▸ hS_mono.monotone hp0
    have hηp : η (S p) = S p / 2 := by dsimp only [η]; split_ifs; rfl
    rcases le_or_gt p (-1) with hp1 | hp1
    · have hη_nn : 0 ≤ η (S (-1)) := by dsimp only [η]; split_ifs <;> linarith [hS_pos (-1)]
      have hflux : upwindFlux 1 p (-1) (η (S p)) (η (S (-1))) ≤ 0 := by
        rw [upwindFlux_eq_pos_part, one_mul, max_eq_right (by linarith : p - -1 ≤ 0),
          mul_zero, zero_sub, neg_nonpos]; exact mul_nonneg hη_nn (le_max_right _ _)
      linarith
    · rw [upwindFlux_of_gt 1 hp1, one_mul, hηp] at hp; nlinarith [hS_pos p]
  · have hSp_gt : 1 / 2 < S p := hS0 ▸ hS_mono hp0
    have hηp : η (S p) = (S p + 1) / 2 := by dsimp only [η]; split_ifs <;> first | rfl | linarith
    rw [upwindFlux_of_gt 1 (by linarith : (-1 : ℝ) < p), one_mul, hηp] at hp; nlinarith

lemma monotone_upwindFlux_left {w : ℝ} (hw : 0 ≤ w) (ψ₁ ψ₂ p₂ : ℝ)
    {μ₁ μ₂ : ℝ → ℝ} (hμ₁ : Monotone μ₁) (hμ₁_nn : ∀ x, 0 ≤ μ₁ x) (hμ₂_nn : 0 ≤ μ₂ p₂) :
    Monotone (fun p₁ ↦ upwindFlux w (p₁ + ψ₁) (p₂ + ψ₂) (μ₁ p₁) (μ₂ p₂)) := fun a b hab ↦ by
  simp only [upwindFlux_eq_pos_part]
  exact mul_le_mul_of_nonneg_left (sub_le_sub
    (mul_le_mul (hμ₁ hab) (max_le_max_right 0 (by linarith)) (le_max_right _ _) (hμ₁_nn b))
    (mul_le_mul_of_nonneg_left (max_le_max_right 0 (by linarith)) hμ₂_nn)) hw

lemma antitone_upwindFlux_right {w : ℝ} (hw : 0 ≤ w) (ψ₁ ψ₂ p₁ : ℝ)
    {μ₁ μ₂ : ℝ → ℝ} (hμ₁_nn : 0 ≤ μ₁ p₁) (hμ₂ : Monotone μ₂) (hμ₂_nn : ∀ x, 0 ≤ μ₂ x) :
    Antitone (fun p₂ ↦ upwindFlux w (p₁ + ψ₁) (p₂ + ψ₂) (μ₁ p₁) (μ₂ p₂)) := fun a b hab ↦ by
  rw [← neg_le_neg_iff, ← upwindFlux_skew, ← upwindFlux_skew]
  exact monotone_upwindFlux_left hw ψ₂ ψ₁ p₁ hμ₂ hμ₂_nn hμ₁_nn hab

end UpwindCalculus

section MinMaxDissipation

lemma isGreatest_image_uIcc_of_monotone {η : ℝ → ℝ} (hη : Monotone η) (p₁ p₂ : ℝ) :
    IsGreatest (η '' Set.uIcc p₁ p₂) (η (max p₁ p₂)) :=
  ⟨Set.mem_image_of_mem η ⟨min_le_max, le_rfl⟩, by rintro _ ⟨p, hp, rfl⟩; exact hη hp.2⟩

lemma isLeast_image_uIcc_of_monotone {η : ℝ → ℝ} (hη : Monotone η) (p₁ p₂ : ℝ) :
    IsLeast (η '' Set.uIcc p₁ p₂) (η (min p₁ p₂)) :=
  ⟨Set.mem_image_of_mem η ⟨le_rfl, min_le_max⟩, by rintro _ ⟨p, hp, rfl⟩; exact hη hp.1⟩

/-- Pointwise equivalence between upwind min-mobility and the sign-of-product formula. -/
lemma upwindMobility_eq_hardy (η : ℝ → ℝ) (p₁ p₂ ϑ₁ ϑ₂ : ℝ) :
    upwindMobility ϑ₁ ϑ₂ (η p₁) (η p₂) =
      if 0 < (p₁ - p₂) * (ϑ₁ - ϑ₂) then η (max p₁ p₂)
      else if (p₁ - p₂) * (ϑ₁ - ϑ₂) < 0 then η (min p₁ p₂)
      else (η p₁ + η p₂) / 2 := by
  rcases lt_trichotomy p₁ p₂ with hp | rfl | hp <;>
    rcases lt_trichotomy ϑ₁ ϑ₂ with hϑ | rfl | hϑ
  · have h := mul_pos_of_neg_of_neg (sub_neg.mpr hp) (sub_neg.mpr hϑ)
    simp [hϑ, h, max_eq_right hp.le]
  · simp
  · have h := mul_neg_of_neg_of_pos (sub_neg.mpr hp) (sub_pos.mpr hϑ)
    simp [hϑ, h, not_lt.mpr h.le, min_eq_left hp.le]
  · simp [hϑ]
  · simp
  · simp [hϑ]
  · have h := mul_neg_of_pos_of_neg (sub_pos.mpr hp) (sub_neg.mpr hϑ)
    simp [hϑ, h, not_lt.mpr h.le, min_eq_right hp.le]
  · simp
  · have h := mul_pos (sub_pos.mpr hp) (sub_pos.mpr hϑ); simp [hϑ, h, max_eq_left hp.le]

lemma upwindMobility_mul_eq_hardy (η : ℝ → ℝ) (p₁ p₂ ϑ₁ ϑ₂ : ℝ) :
    upwindMobility ϑ₁ ϑ₂ (η p₁) (η p₂) * (p₁ - p₂) * (ϑ₁ - ϑ₂) =
      (if 0 < (p₁ - p₂) * (ϑ₁ - ϑ₂) then η (max p₁ p₂)
      else if (p₁ - p₂) * (ϑ₁ - ϑ₂) < 0 then η (min p₁ p₂)
      else (η p₁ + η p₂) / 2) * (p₁ - p₂) * (ϑ₁ - ϑ₂) := by rw [upwindMobility_eq_hardy]

lemma max_mobility_mul_le_upwindMobility_mul {η : ℝ → ℝ} (hη : Monotone η) (p₁ p₂ ϑ₁ ϑ₂ : ℝ) :
    η (max p₁ p₂) * (p₁ - p₂) * (ϑ₁ - ϑ₂) ≤
      upwindMobility ϑ₁ ϑ₂ (η p₁) (η p₂) * (p₁ - p₂) * (ϑ₁ - ϑ₂) := by
  rw [upwindMobility_mul_eq_hardy]
  rcases lt_trichotomy ((p₁ - p₂) * (ϑ₁ - ϑ₂)) 0 with h | h | h
  · simp only [not_lt.mpr h.le, ↓reduceIte, h, mul_assoc]
    exact mul_le_mul_of_nonpos_right (hη min_le_max) h.le
  · rw [mul_assoc, h, mul_zero, mul_assoc, h, mul_zero]
  · simp only [h, ↓reduceIte, le_rfl]

lemma max_mobility_sq_le_upwindMobility_mul_add {η : ℝ → ℝ} {M : ℝ} (hη : Monotone η)
    (hη_nn : ∀ x, 0 ≤ η x) (hη_le : ∀ x, η x ≤ M) (p₁ p₂ ψ₁ ψ₂ : ℝ) :
    (1 / 2 : ℝ) * η (max p₁ p₂) * (p₁ - p₂) ^ 2 ≤
      upwindMobility (p₁ + ψ₁) (p₂ + ψ₂) (η p₁) (η p₂) *
          (p₁ - p₂) * ((p₁ + ψ₁) - (p₂ + ψ₂)) + (1 / 2 : ℝ) * M * (ψ₁ - ψ₂) ^ 2 := by
  have h1 := max_mobility_mul_le_upwindMobility_mul hη p₁ p₂ (p₁ + ψ₁) (p₂ + ψ₂)
  have h2 := mul_le_mul_of_nonneg_left (show (1 / 2 : ℝ) * (p₁ - p₂) ^ 2 ≤
      (p₁ - p₂) * ((p₁ + ψ₁) - (p₂ + ψ₂)) + (1 / 2 : ℝ) * (ψ₁ - ψ₂) ^ 2 by
    nlinarith [sq_nonneg ((p₁ - p₂) + (ψ₁ - ψ₂))]) (hη_nn (max p₁ p₂))
  have h3 := mul_le_mul_of_nonneg_right (hη_le (max p₁ p₂))
    (by positivity : 0 ≤ (1 / 2 : ℝ) * (ψ₁ - ψ₂) ^ 2)
  linarith

lemma max_mobility_sq_le_upwindMobility_sq_add {η : ℝ → ℝ} {M : ℝ}
    (hη_nn : ∀ x, 0 ≤ η x) (hη_le : ∀ x, η x ≤ M) (p₁ p₂ ψ₁ ψ₂ : ℝ) :
    η (max p₁ p₂) * (p₁ - p₂) ^ 2 ≤
      upwindMobility (p₁ + ψ₁) (p₂ + ψ₂) (η p₁) (η p₂) * (p₁ - p₂) ^ 2 + M * (ψ₁ - ψ₂) ^ 2 := by
  have hm_nn := upwindMobility_nonneg (hη_nn p₁) (hη_nn p₂) (ϑ₁ := p₁ + ψ₁) (ϑ₂ := p₂ + ψ₂)
  have hM_nn : 0 ≤ M := (hη_nn 0).trans (hη_le 0)
  rcases lt_or_ge 0 ((p₁ - p₂) * ((p₁ + ψ₁) - (p₂ + ψ₂))) with hpos | hle
  · rw [upwindMobility_eq_hardy]; simp only [hpos, ↓reduceIte]
    linarith [mul_nonneg hM_nn (sq_nonneg (ψ₁ - ψ₂))]
  · have hsq : (p₁ - p₂) ^ 2 ≤ (ψ₁ - ψ₂) ^ 2 := by nlinarith [sq_nonneg ((p₁ - p₂) + (ψ₁ - ψ₂))]
    calc η (max p₁ p₂) * (p₁ - p₂) ^ 2 ≤ M * (p₁ - p₂) ^ 2 :=
          mul_le_mul_of_nonneg_right (hη_le _) (sq_nonneg _)
      _ ≤ M * (ψ₁ - ψ₂) ^ 2 := mul_le_mul_of_nonneg_left hsq hM_nn
      _ ≤ _ := by linarith [mul_nonneg hm_nn (sq_nonneg (p₁ - p₂))]

end MinMaxDissipation

section ConnectedNetwork

private lemma sum_nonneg_univ {α : Type*} [Fintype α] {f : α → ℝ} (hf : ∀ a, 0 ≤ f a) :
    0 ≤ ∑ a : α, f a := Finset.sum_nonneg fun a _ ↦ hf a

private lemma double_sum_nonneg {α : Type*} [Fintype α] {f : α → α → ℝ}
    (hf : ∀ a b, 0 ≤ f a b) : 0 ≤ ∑ a : α, ∑ b : α, f a b :=
  sum_nonneg_univ fun a ↦ sum_nonneg_univ fun b ↦ hf a b

private lemma single_le_double_sum {α : Type*} [Fintype α] {f : α → α → ℝ}
    (hf : ∀ a b, 0 ≤ f a b) (a b : α) : f a b ≤ ∑ x : α, ∑ y : α, f x y :=
  (Finset.single_le_sum (fun y _ ↦ hf a y) (Finset.mem_univ b)).trans
    (Finset.single_le_sum (fun x _ ↦ sum_nonneg_univ (hf x)) (Finset.mem_univ a))

/-- Connected Dirichlet conductance network predicate: `wInt` is nonnegative and symmetric,
`wDir` is nonnegative, and every cell has a positive-weight path to a cell `D` with `0 < wDir D`. -/
@[expose]
def IsConnectedDirichletNetwork {Cell : Type*} (wInt : Cell → Cell → ℝ) (wDir : Cell → ℝ) : Prop :=
  (∀ K L, 0 ≤ wInt K L) ∧ (∀ K L, wInt K L = wInt L K) ∧ (∀ K, 0 ≤ wDir K) ∧
    ∀ K : Cell, ∃ (D : Cell) (l : List Cell),
      l.head? = some K ∧ l.getLast? = some D ∧
      l.IsChain (fun A B ↦ 0 < wInt A B) ∧ 0 < wDir D

lemma isConnectedDirichletNetwork_def {Cell : Type*} (wInt : Cell → Cell → ℝ) (wDir : Cell → ℝ) :
    IsConnectedDirichletNetwork wInt wDir =
      ((∀ K L, 0 ≤ wInt K L) ∧ (∀ K L, wInt K L = wInt L K) ∧ (∀ K, 0 ≤ wDir K) ∧
        ∀ K : Cell, ∃ (D : Cell) (l : List Cell),
          l.head? = some K ∧ l.getLast? = some D ∧
          l.IsChain (fun A B ↦ 0 < wInt A B) ∧ 0 < wDir D) := rfl

@[grind =] lemma isConnectedDirichletNetwork_iff {Cell : Type*}
    {wInt : Cell → Cell → ℝ} {wDir : Cell → ℝ} :
    IsConnectedDirichletNetwork wInt wDir ↔
      (∀ K L, 0 ≤ wInt K L) ∧ (∀ K L, wInt K L = wInt L K) ∧ (∀ K, 0 ≤ wDir K) ∧
        ∀ K : Cell, ∃ (D : Cell) (l : List Cell),
          l.head? = some K ∧ l.getLast? = some D ∧
          l.IsChain (fun A B ↦ 0 < wInt A B) ∧ 0 < wDir D := Iff.rfl

/-- Lumped Dirichlet conductance on cell `K` summing boundary face conductances `wDir σ`. -/
@[expose]
noncomputable def lumpedDirWeight {Cell DirFace : Type*} [Fintype DirFace]
    (dirCell : DirFace → Cell) (wDir : DirFace → ℝ) (K : Cell) : ℝ := by
  classical
  exact ∑ σ : DirFace, if dirCell σ = K then wDir σ else 0

lemma lumpedDirWeight_def {Cell DirFace : Type*} [Fintype DirFace]
    (dirCell : DirFace → Cell) (wDir : DirFace → ℝ) (K : Cell) :
    lumpedDirWeight dirCell wDir K =
      let _ := Classical.decEq Cell; ∑ σ : DirFace, if dirCell σ = K then wDir σ else 0 := by
  classical
  rfl

@[simp, grind =] lemma lumpedDirWeight_apply {Cell DirFace : Type*} [Fintype DirFace]
    [DecidableEq Cell] (dirCell : DirFace → Cell) (wDir : DirFace → ℝ) (K : Cell) :
    lumpedDirWeight dirCell wDir K = ∑ σ : DirFace, if dirCell σ = K then wDir σ else 0 := by
  rw [lumpedDirWeight_def]; exact Finset.sum_congr rfl fun σ _ ↦ by congr!

lemma lumpedDirWeight_nonneg {Cell DirFace : Type*} [Fintype DirFace]
    (dirCell : DirFace → Cell) {wDir : DirFace → ℝ} (hwDir : ∀ σ, 0 ≤ wDir σ) (K : Cell) :
    0 ≤ lumpedDirWeight dirCell wDir K := by
  classical
  rw [lumpedDirWeight_apply]
  exact sum_nonneg_univ fun σ ↦ by split_ifs <;> [exact hwDir σ; exact le_rfl]

lemma exists_dirFace_of_lumpedDirWeight_pos {Cell DirFace : Type*} [Fintype DirFace]
    {dirCell : DirFace → Cell} {wDir : DirFace → ℝ} (hwDir : ∀ σ, 0 ≤ wDir σ)
    {K : Cell} (hK : 0 < lumpedDirWeight dirCell wDir K) :
    ∃ σ : DirFace, dirCell σ = K ∧ 0 < wDir σ := by
  classical
  rw [lumpedDirWeight_apply] at hK; by_contra hno; push Not at hno
  have hle : (∑ σ : DirFace, if dirCell σ = K then wDir σ else 0) ≤ 0 :=
    Finset.sum_nonpos fun σ _ ↦ by
      split_ifs with hσ <;> [exact (le_antisymm (hno σ hσ) (hwDir σ)).le; exact le_rfl]
  linarith

/-- Discrete Dirichlet quadratic energy. -/
@[expose]
noncomputable def dirichletEnergy {Cell : Type*} [Fintype Cell]
    (wInt : Cell → Cell → ℝ) (wDir : Cell → ℝ) (u : Cell → ℝ) : ℝ :=
  (1 / 2 : ℝ) * (∑ K : Cell, ∑ L : Cell, wInt K L * (u K - u L) ^ 2) +
    ∑ K : Cell, wDir K * (u K) ^ 2

lemma dirichletEnergy_def {Cell : Type*} [Fintype Cell] (wInt : Cell → Cell → ℝ) (wDir : Cell → ℝ)
    (u : Cell → ℝ) : dirichletEnergy wInt wDir u =
      (1 / 2 : ℝ) * (∑ K : Cell, ∑ L : Cell, wInt K L * (u K - u L) ^ 2) +
        ∑ K : Cell, wDir K * (u K) ^ 2 := rfl

@[simp, grind =] lemma dirichletEnergy_apply {Cell : Type*} [Fintype Cell]
    (wInt : Cell → Cell → ℝ) (wDir : Cell → ℝ) (u : Cell → ℝ) : dirichletEnergy wInt wDir u =
      (1 / 2 : ℝ) * (∑ K : Cell, ∑ L : Cell, wInt K L * (u K - u L) ^ 2) +
        ∑ K : Cell, wDir K * (u K) ^ 2 := rfl

/-- Linear discrete Dirichlet Laplacian operator. -/
@[expose]
def dirichletLaplacian {Cell : Type*} [Fintype Cell]
    (wInt : Cell → Cell → ℝ) (wDir : Cell → ℝ) : (Cell → ℝ) →ₗ[ℝ] (Cell → ℝ) where
  toFun u K := (∑ L : Cell, wInt K L * (u K - u L)) + wDir K * u K
  map_add' u v := by
    ext K; simp only [Pi.add_apply]
    rw [Finset.sum_congr rfl fun L _ ↦ (by ring :
      wInt K L * (u K + v K - (u L + v L)) = wInt K L * (u K - u L) + wInt K L * (v K - v L)),
      Finset.sum_add_distrib]; ring
  map_smul' c u := by
    ext K; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    rw [Finset.sum_congr rfl fun L _ ↦ (by ring :
      wInt K L * (c * u K - c * u L) = c * (wInt K L * (u K - u L))), ← Finset.mul_sum]; ring

lemma dirichletLaplacian_def {Cell : Type*} [Fintype Cell] (wInt : Cell → Cell → ℝ)
    (wDir : Cell → ℝ) (u : Cell → ℝ) :
    dirichletLaplacian wInt wDir u =
      fun K ↦ (∑ L : Cell, wInt K L * (u K - u L)) + wDir K * u K := rfl

@[simp, grind =] lemma dirichletLaplacian_apply {Cell : Type*} [Fintype Cell]
    (wInt : Cell → Cell → ℝ) (wDir : Cell → ℝ) (u : Cell → ℝ) (K : Cell) :
    dirichletLaplacian wInt wDir u K =
      (∑ L : Cell, wInt K L * (u K - u L)) + wDir K * u K := rfl

private lemma sum_mul_skew {Cell : Type*} [Fintype Cell] {F : Cell → Cell → ℝ}
    (hF : ∀ K L, F L K = -F K L) (u : Cell → ℝ) :
    ∑ K : Cell, u K * ∑ L : Cell, F K L =
      (1 / 2 : ℝ) * ∑ K : Cell, ∑ L : Cell, (u K - u L) * F K L := by
  have h1 : ∑ K : Cell, u K * ∑ L : Cell, F K L = ∑ K : Cell, ∑ L : Cell, u K * F K L :=
    Finset.sum_congr rfl fun K _ ↦ Finset.mul_sum _ _ _
  have h2 : ∑ K : Cell, ∑ L : Cell, u K * F K L = -∑ K : Cell, ∑ L : Cell, u L * F K L := by
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun K _ ↦ ?_; rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun L _ ↦ by rw [hF K L]; ring
  have hsub : ∑ K : Cell, ∑ L : Cell, (u K - u L) * F K L =
      (∑ K : Cell, ∑ L : Cell, u K * F K L) - (∑ K : Cell, ∑ L : Cell, u L * F K L) := by
    simp_rw [sub_mul, Finset.sum_sub_distrib]
  linarith

/-- Discrete Green's identity: pairing `u` against `dirichletLaplacian` equals `dirichletEnergy`. -/
theorem sum_mul_dirichletLaplacian_eq_dirichletEnergy {Cell : Type*} [Fintype Cell]
    {wInt : Cell → Cell → ℝ} (hwSymm : ∀ K L, wInt K L = wInt L K)
    (wDir : Cell → ℝ) (u : Cell → ℝ) :
    ∑ K : Cell, u K * dirichletLaplacian wInt wDir u K = dirichletEnergy wInt wDir u := by
  simp only [dirichletLaplacian_apply, dirichletEnergy_apply, mul_add, Finset.sum_add_distrib]
  rw [sum_mul_skew (F := fun K L ↦ wInt K L * (u K - u L)) (fun K L ↦ by rw [hwSymm K L]; ring)]
  congr 1
  · congr 1; exact Finset.sum_congr rfl fun K _ ↦ Finset.sum_congr rfl fun L _ ↦ by ring
  · exact Finset.sum_congr rfl fun K _ ↦ by ring

private lemma exists_sq_le_const_mul_dirichletEnergy_of_chain {Cell : Type*} [Fintype Cell]
    {wInt : Cell → Cell → ℝ} {wDir : Cell → ℝ}
    (hwInt : ∀ K L, 0 ≤ wInt K L) (hwDir : ∀ K, 0 ≤ wDir K) :
    ∀ (l : List Cell) (K D : Cell), l.head? = some K → l.getLast? = some D →
      l.IsChain (fun A B ↦ 0 < wInt A B) → 0 < wDir D →
      ∃ C : ℝ, 0 < C ∧ ∀ u : Cell → ℝ, (u K) ^ 2 ≤ C * dirichletEnergy wInt wDir u := by
  intro l; induction l with
  | nil => intro K _ h; simp at h
  | cons A t ih =>
    intro K D hhead hlast hchain hD
    simp only [List.head?_cons, Option.some.injEq] at hhead; subst hhead
    cases t with
    | nil =>
      simp only [List.getLast?_singleton, Option.some.injEq] at hlast; subst hlast
      refine ⟨1 / wDir A, one_div_pos.mpr hD, fun u ↦ ?_⟩
      have hterm : wDir A * (u A) ^ 2 ≤ dirichletEnergy wInt wDir u := by
        rw [dirichletEnergy_apply]
        linarith [mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)
          (double_sum_nonneg fun P Q ↦ mul_nonneg (hwInt P Q) (sq_nonneg (u P - u Q))),
          Finset.single_le_sum (f := fun P ↦ wDir P * (u P) ^ 2)
            (fun P _ ↦ mul_nonneg (hwDir P) (sq_nonneg _)) (Finset.mem_univ A)]
      exact (by field_simp [hD.ne'] : (u A) ^ 2 = (1 / wDir A) * (wDir A * (u A) ^ 2)).trans_le
        (mul_le_mul_of_nonneg_left hterm (one_div_nonneg.mpr hD.le))
    | cons B t' =>
      obtain ⟨hAB, htail⟩ := List.isChain_cons_cons.mp hchain
      obtain ⟨CB, _, hCB⟩ := ih B D rfl (by simpa using hlast) htail hD
      refine ⟨4 / wInt A B + 2 * CB, by positivity, fun u ↦ ?_⟩
      have hedge : wInt A B * (u A - u B) ^ 2 ≤ 2 * dirichletEnergy wInt wDir u := by
        rw [dirichletEnergy_apply]
        linarith [single_le_double_sum (fun P Q ↦ mul_nonneg (hwInt P Q) (sq_nonneg (u P - u Q)))
          A B, sum_nonneg_univ fun P ↦ mul_nonneg (hwDir P) (sq_nonneg (u P))]
      have hdiff : (u A - u B) ^ 2 ≤ (2 / wInt A B) * dirichletEnergy wInt wDir u :=
        (by field_simp [hAB.ne'] :
            (u A - u B) ^ 2 = (1 / wInt A B) * (wInt A B * (u A - u B) ^ 2)).trans_le <|
          (mul_le_mul_of_nonneg_left hedge (one_div_nonneg.mpr hAB.le)).trans_eq (by ring)
      have htri : (u A) ^ 2 ≤ 2 * (u A - u B) ^ 2 + 2 * (u B) ^ 2 := by
        nlinarith [sq_nonneg (u A - 2 * u B)]
      have hsum : 2 * ((2 / wInt A B) * dirichletEnergy wInt wDir u) +
          2 * (CB * dirichletEnergy wInt wDir u) =
          (4 / wInt A B + 2 * CB) * dirichletEnergy wInt wDir u := by ring
      linarith [hdiff, hCB u]

/-- Coercivity of `dirichletEnergy` on any connected Dirichlet conductance network. -/
theorem exists_coercive_const_dirichletEnergy {Cell : Type*} [Fintype Cell]
    {wInt : Cell → Cell → ℝ} {wDir : Cell → ℝ}
    (hNet : IsConnectedDirichletNetwork wInt wDir) :
    ∃ c : ℝ, 0 < c ∧ ∀ u : Cell → ℝ, c * ∑ K : Cell, (u K) ^ 2 ≤ dirichletEnergy wInt wDir u := by
  classical
  have hcell : ∀ K : Cell, ∃ C : ℝ, 0 < C ∧
      ∀ u : Cell → ℝ, (u K) ^ 2 ≤ C * dirichletEnergy wInt wDir u := fun K ↦ by
    obtain ⟨D, l, hhead, hlast, hchain, hD⟩ := hNet.2.2.2 K
    exact exists_sq_le_const_mul_dirichletEnergy_of_chain hNet.1 hNet.2.2.1 l K D
      hhead hlast hchain hD
  choose C hC_pos hC using hcell
  let S : ℝ := 1 + ∑ K : Cell, C K
  have hS_pos : 0 < S := by linarith [sum_nonneg_univ fun K ↦ (hC_pos K).le]
  refine ⟨1 / S, one_div_pos.mpr hS_pos, fun u ↦ ?_⟩
  have hE_nn : 0 ≤ dirichletEnergy wInt wDir u := add_nonneg
    (mul_nonneg (by norm_num) (double_sum_nonneg fun K L ↦ mul_nonneg (hNet.1 K L) (sq_nonneg _)))
    (sum_nonneg_univ fun K ↦ mul_nonneg (hNet.2.2.1 K) (sq_nonneg _))
  have hsum : ∑ K : Cell, (u K) ^ 2 ≤ S * dirichletEnergy wInt wDir u :=
    (Finset.sum_le_sum fun K _ ↦ hC K u).trans <| (Finset.sum_mul _ _ _).symm.trans_le <|
      mul_le_mul_of_nonneg_right (by dsimp only [S]; linarith) hE_nn
  exact (mul_le_mul_of_nonneg_left hsum (one_div_nonneg.mpr hS_pos.le)).trans_eq
    (by field_simp [hS_pos.ne'])

/-- Linear isomorphism `(Cell → ℝ) ≃ₗ[ℝ] (Cell → ℝ)` for the discrete Dirichlet Laplacian. -/
@[expose]
noncomputable def dirichletLaplacianEquiv {Cell : Type*} [Fintype Cell]
    {wInt : Cell → Cell → ℝ} {wDir : Cell → ℝ}
    (hNet : IsConnectedDirichletNetwork wInt wDir) : (Cell → ℝ) ≃ₗ[ℝ] (Cell → ℝ) :=
  LinearEquiv.ofInjectiveEndo (dirichletLaplacian wInt wDir) <| by
    rw [injective_iff_map_eq_zero]; intro u hu
    obtain ⟨c, hc_pos, hc⟩ := exists_coercive_const_dirichletEnergy hNet
    have hE : dirichletEnergy wInt wDir u = 0 := by
      rw [← sum_mul_dirichletLaplacian_eq_dirichletEnergy hNet.2.1 wDir u, hu]; simp
    have hsum_eq : ∑ K : Cell, (u K) ^ 2 = 0 := le_antisymm
      (nonpos_of_mul_nonpos_right (by linarith [hc u]) hc_pos) (sum_nonneg_univ fun K ↦ sq_nonneg _)
    ext K
    exact sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg (fun P _ ↦ sq_nonneg (u P))).mp
      hsum_eq K (Finset.mem_univ K))

@[simp, grind =] lemma dirichletLaplacianEquiv_apply {Cell : Type*} [Fintype Cell]
    {wInt : Cell → Cell → ℝ} {wDir : Cell → ℝ}
    (hNet : IsConnectedDirichletNetwork wInt wDir) (u : Cell → ℝ) :
    dirichletLaplacianEquiv hNet u = dirichletLaplacian wInt wDir u :=
  congrFun (LinearEquiv.coe_ofInjectiveEndo _ _) u

/-- Continuous linear isomorphism `(Cell → ℝ) ≃L[ℝ] (Cell → ℝ)` for the Dirichlet Laplacian. -/
@[expose]
noncomputable def dirichletLaplacianContinuousEquiv {Cell : Type*} [Fintype Cell]
    {wInt : Cell → Cell → ℝ} {wDir : Cell → ℝ}
    (hNet : IsConnectedDirichletNetwork wInt wDir) : (Cell → ℝ) ≃L[ℝ] (Cell → ℝ) :=
  (dirichletLaplacianEquiv hNet).toContinuousLinearEquiv

@[simp, grind =] lemma dirichletLaplacianContinuousEquiv_apply {Cell : Type*} [Fintype Cell]
    {wInt : Cell → Cell → ℝ} {wDir : Cell → ℝ}
    (hNet : IsConnectedDirichletNetwork wInt wDir) (u : Cell → ℝ) :
    dirichletLaplacianContinuousEquiv hNet u = dirichletLaplacian wInt wDir u :=
  dirichletLaplacianEquiv_apply hNet u

end ConnectedNetwork

section GraphPathBounds

private lemma edge_lower_bound {w D lb a b : ℝ} {η : ℝ → ℝ}
    (hw : 0 < w) (hη : Monotone η) (hη_pos : ∀ x, 0 < η x)
    (hdiss : w * η (max a b) * (a - b) ^ 2 ≤ D) (hb : lb ≤ b) :
    lb - Real.sqrt (D / (w * η lb)) ≤ a := by
  by_cases ha : lb ≤ a
  · linarith [Real.sqrt_nonneg (D / (w * η lb))]
  · have hsq : (b - a) ^ 2 ≤ D / (w * η lb) := by
      rw [le_div_iff₀ (mul_pos hw (hη_pos lb))]
      have := mul_le_mul_of_nonneg_left (hη (hb.trans (le_max_right a b)))
        (mul_nonneg hw.le (sq_nonneg (a - b)))
      linarith [show (b - a) ^ 2 * (w * η lb) = w * η lb * (a - b) ^ 2 by ring]
    linarith [Real.le_sqrt_of_sq_le hsq]

private lemma edge_upper_bound {w D ub pSat cSat a b : ℝ} {η : ℝ → ℝ}
    (hw : 0 < w) (hc : 0 < cSat) (hη_sat : ∀ x, pSat ≤ x → cSat ≤ η x)
    (hdiss : w * η (max a b) * (a - b) ^ 2 ≤ D) (hb : b ≤ ub) :
    a ≤ max ub pSat + Real.sqrt (D / (w * cSat)) := by
  by_cases ha : a ≤ max ub pSat
  · linarith [Real.sqrt_nonneg (D / (w * cSat))]
  · push Not at ha
    have hsq : (a - b) ^ 2 ≤ D / (w * cSat) := by
      rw [le_div_iff₀ (mul_pos hw hc)]
      have := mul_le_mul_of_nonneg_left
        (hη_sat _ ((le_max_right ub pSat).trans (ha.le.trans (le_max_left a b))))
        (mul_nonneg hw.le (sq_nonneg (a - b)))
      linarith
    linarith [Real.le_sqrt_of_sq_le hsq, le_max_left ub pSat]

private lemma network_bound_of_step {Cell DirFace : Type*} [Fintype DirFace]
    {dirCell : DirFace → Cell} {wInt : Cell → Cell → ℝ} {wDir : DirFace → ℝ}
    (hNet : IsConnectedDirichletNetwork wInt (lumpedDirWeight dirCell wDir))
    (hwDir : ∀ σ, 0 ≤ wDir σ) {P : (Cell → ℝ) → Prop} (rel : ℝ → ℝ → Prop)
    (hbase : ∀ σ, 0 < wDir σ → ∃ b : ℝ, ∀ p, P p → rel b (p (dirCell σ)))
    (hstep : ∀ A B, 0 < wInt A B → ∀ bB, ∃ bA, ∀ p, P p → rel bB (p B) → rel bA (p A)) :
    ∃ f : Cell → ℝ, ∀ p, P p → ∀ K, rel (f K) (p K) := by
  have hchain : ∀ (l : List Cell) (K Dcell : Cell), l.head? = some K → l.getLast? = some Dcell →
      l.IsChain (fun A B ↦ 0 < wInt A B) → 0 < lumpedDirWeight dirCell wDir Dcell →
      ∃ b : ℝ, ∀ p, P p → rel b (p K) := by
    intro l; induction l with
    | nil => intro K _ h; simp at h
    | cons A t ih =>
      intro K Dcell hhead hlast hch hDcell
      simp only [List.head?_cons, Option.some.injEq] at hhead; subst hhead
      cases t with
      | nil =>
        simp only [List.getLast?_singleton, Option.some.injEq] at hlast; subst hlast
        obtain ⟨σ, hσ, hwσ⟩ := exists_dirFace_of_lumpedDirWeight_pos hwDir hDcell
        obtain ⟨b, hb⟩ := hbase σ hwσ; exact ⟨b, fun p hp ↦ hσ ▸ hb p hp⟩
      | cons B t' =>
        obtain ⟨hAB, htail⟩ := List.isChain_cons_cons.mp hch
        obtain ⟨bB, hbB⟩ := ih B Dcell rfl (by simpa using hlast) htail hDcell
        obtain ⟨bA, hbA⟩ := hstep A B hAB bB; exact ⟨bA, fun p hp ↦ hbA p hp (hbB p hp)⟩
  have hK : ∀ K : Cell, ∃ b : ℝ, ∀ p, P p → rel b (p K) := fun K ↦ by
    obtain ⟨Dcell, l, hhead, hlast, hch, hDcell⟩ := hNet.2.2.2 K
    exact hchain l K Dcell hhead hlast hch hDcell
  choose f hf using hK; exact ⟨f, fun p hp K ↦ hf K p hp⟩

/-- Graph-path lower bound (`lem:Boundedness`): single-edge max-mobility dissipation bounds `≤ D`
imply a uniform cellwise lower bound `lb K ≤ p K`. -/
theorem exists_lower_bound_of_edge_dissipation {Cell DirFace : Type*} [Fintype DirFace]
    {dirCell : DirFace → Cell} {wInt : Cell → Cell → ℝ} {wDir : DirFace → ℝ}
    (hNet : IsConnectedDirichletNetwork wInt (lumpedDirWeight dirCell wDir))
    (hwDir : ∀ σ, 0 ≤ wDir σ) {ηEdge : Cell → Cell → ℝ → ℝ} {ηBdry : DirFace → ℝ → ℝ}
    (pDir : DirFace → ℝ) {D : ℝ} (hηE : ∀ K L, Monotone (ηEdge K L))
    (hηE_pos : ∀ K L x, 0 < ηEdge K L x) (hηB : ∀ σ, Monotone (ηBdry σ))
    (hηB_pos : ∀ σ x, 0 < ηBdry σ x) :
    ∃ lb : Cell → ℝ, ∀ p : Cell → ℝ,
      (∀ K L, 0 < wInt K L → wInt K L * ηEdge K L (max (p K) (p L)) * (p K - p L) ^ 2 ≤ D) →
      (∀ σ, 0 < wDir σ →
        wDir σ * ηBdry σ (max (p (dirCell σ)) (pDir σ)) * (p (dirCell σ) - pDir σ) ^ 2 ≤ D) →
      ∀ K, lb K ≤ p K := by
  obtain ⟨lb, hlb⟩ := network_bound_of_step hNet hwDir (P := fun p : Cell → ℝ ↦
      (∀ A B, 0 < wInt A B → wInt A B * ηEdge A B (max (p A) (p B)) * (p A - p B) ^ 2 ≤ D) ∧
      (∀ σ, 0 < wDir σ →
        wDir σ * ηBdry σ (max (p (dirCell σ)) (pDir σ)) * (p (dirCell σ) - pDir σ) ^ 2 ≤ D))
    (· ≤ ·)
    (fun σ hwσ ↦ ⟨pDir σ - Real.sqrt (D / (wDir σ * ηBdry σ (pDir σ))),
      fun p hp ↦ edge_lower_bound hwσ (hηB σ) (hηB_pos σ) (hp.2 σ hwσ) le_rfl⟩)
    (fun A B hAB bB ↦ ⟨bB - Real.sqrt (D / (wInt A B * ηEdge A B bB)),
      fun p hp hb ↦ edge_lower_bound hAB (hηE A B) (hηE_pos A B) (hp.1 A B hAB) hb⟩)
  exact ⟨lb, fun p hE hB K ↦ hlb p ⟨hE, hB⟩ K⟩

/-- Graph-path upper bound (`lem:Boundedness`): single-edge max-mobility dissipation bounds `≤ D`
with positive saturated mobilities `cSat ≤ η` above `pSat` imply `p K ≤ ub K`. -/
theorem exists_upper_bound_of_edge_dissipation {Cell DirFace : Type*} [Fintype DirFace]
    {dirCell : DirFace → Cell} {wInt : Cell → Cell → ℝ} {wDir : DirFace → ℝ}
    (hNet : IsConnectedDirichletNetwork wInt (lumpedDirWeight dirCell wDir))
    (hwDir : ∀ σ, 0 ≤ wDir σ) {ηEdge : Cell → Cell → ℝ → ℝ} {ηBdry : DirFace → ℝ → ℝ}
    (pDir : DirFace → ℝ) {D pSat cSat : ℝ} (hcSat : 0 < cSat)
    (hηE_sat : ∀ K L x, pSat ≤ x → cSat ≤ ηEdge K L x)
    (hηB_sat : ∀ σ x, pSat ≤ x → cSat ≤ ηBdry σ x) :
    ∃ ub : Cell → ℝ, ∀ p : Cell → ℝ,
      (∀ K L, 0 < wInt K L → wInt K L * ηEdge K L (max (p K) (p L)) * (p K - p L) ^ 2 ≤ D) →
      (∀ σ, 0 < wDir σ →
        wDir σ * ηBdry σ (max (p (dirCell σ)) (pDir σ)) * (p (dirCell σ) - pDir σ) ^ 2 ≤ D) →
      ∀ K, p K ≤ ub K := by
  obtain ⟨ub, hub⟩ := network_bound_of_step hNet hwDir (P := fun p : Cell → ℝ ↦
      (∀ A B, 0 < wInt A B → wInt A B * ηEdge A B (max (p A) (p B)) * (p A - p B) ^ 2 ≤ D) ∧
      (∀ σ, 0 < wDir σ →
        wDir σ * ηBdry σ (max (p (dirCell σ)) (pDir σ)) * (p (dirCell σ) - pDir σ) ^ 2 ≤ D))
    (fun b x ↦ x ≤ b)
    (fun σ hwσ ↦ ⟨max (pDir σ) pSat + Real.sqrt (D / (wDir σ * cSat)),
      fun p hp ↦ edge_upper_bound hwσ hcSat (hηB_sat σ) (hp.2 σ hwσ) le_rfl⟩)
    (fun A B hAB bB ↦ ⟨max bB pSat + Real.sqrt (D / (wInt A B * cSat)),
      fun p hp hb ↦ edge_upper_bound hAB hcSat (hηE_sat A B) (hp.1 A B hAB) hb⟩)
  exact ⟨ub, fun p hE hB K ↦ hub p ⟨hE, hB⟩ K⟩

end GraphPathBounds

section UpwindSchemes

variable {Cell DirFace : Type*} [Fintype Cell] [Fintype DirFace]

/-- Discrete TPFA upwind mass-balance residual at cell `K`. -/
@[expose]
noncomputable def upwindResidual (dirCell : DirFace → Cell) (wInt : Cell → Cell → ℝ)
    (wDir : DirFace → ℝ) (ψ : Cell → ℝ) (pDir ψDir : DirFace → ℝ) (acc : Cell → ℝ → ℝ)
    (μInt : Cell → Cell → ℝ → ℝ) (μDir : DirFace → ℝ → ℝ) (μDirBdry : DirFace → ℝ)
    (p : Cell → ℝ) (K : Cell) : ℝ := by
  classical
  exact acc K (p K) +
    (∑ L : Cell, upwindFlux (wInt K L) (p K + ψ K) (p L + ψ L) (μInt K L (p K)) (μInt L K (p L))) +
    ∑ σ : DirFace, if dirCell σ = K then
      upwindFlux (wDir σ) (p K + ψ K) (pDir σ + ψDir σ) (μDir σ (p K)) (μDirBdry σ) else 0

lemma upwindResidual_def (dirCell : DirFace → Cell) (wInt : Cell → Cell → ℝ) (wDir : DirFace → ℝ)
    (ψ : Cell → ℝ) (pDir ψDir : DirFace → ℝ) (acc : Cell → ℝ → ℝ) (μInt : Cell → Cell → ℝ → ℝ)
    (μDir : DirFace → ℝ → ℝ) (μDirBdry : DirFace → ℝ) (p : Cell → ℝ) (K : Cell) :
    upwindResidual dirCell wInt wDir ψ pDir ψDir acc μInt μDir μDirBdry p K =
      let _ := Classical.decEq Cell
      acc K (p K) +
        (∑ L : Cell,
          upwindFlux (wInt K L) (p K + ψ K) (p L + ψ L) (μInt K L (p K)) (μInt L K (p L))) +
        ∑ σ : DirFace, if dirCell σ = K then
          upwindFlux (wDir σ) (p K + ψ K) (pDir σ + ψDir σ) (μDir σ (p K)) (μDirBdry σ) else 0 :=
  rfl

@[simp, grind =] lemma upwindResidual_apply [DecidableEq Cell] (dirCell : DirFace → Cell)
    (wInt : Cell → Cell → ℝ) (wDir : DirFace → ℝ) (ψ : Cell → ℝ) (pDir ψDir : DirFace → ℝ)
    (acc : Cell → ℝ → ℝ) (μInt : Cell → Cell → ℝ → ℝ) (μDir : DirFace → ℝ → ℝ)
    (μDirBdry : DirFace → ℝ) (p : Cell → ℝ) (K : Cell) :
    upwindResidual dirCell wInt wDir ψ pDir ψDir acc μInt μDir μDirBdry p K =
      acc K (p K) +
        (∑ L : Cell,
          upwindFlux (wInt K L) (p K + ψ K) (p L + ψ L) (μInt K L (p K)) (μInt L K (p L))) +
        ∑ σ : DirFace, if dirCell σ = K then
          upwindFlux (wDir σ) (p K + ψ K) (pDir σ + ψDir σ) (μDir σ (p K)) (μDirBdry σ) else 0 := by
  rw [upwindResidual_def]; congr!

/-- Affine homotopy splitting of `upwindResidual`. -/
theorem upwindResidual_homotopy_eq [DecidableEq Cell] (dirCell : DirFace → Cell)
    (wInt : Cell → Cell → ℝ) (wDir : DirFace → ℝ) (ψ : Cell → ℝ) (pDir ψDir : DirFace → ℝ)
    (acc : Cell → ℝ → ℝ) (μInt : Cell → Cell → ℝ → ℝ) (μDir : DirFace → ℝ → ℝ)
    (μDirBdry : DirFace → ℝ) (γ c₀ : ℝ) (p : Cell → ℝ) (K : Cell) :
    upwindResidual dirCell wInt wDir ψ pDir ψDir
        (fun K x ↦ γ * acc K x) (fun K L x ↦ (1 - γ) * c₀ + γ * μInt K L x)
        (fun σ x ↦ (1 - γ) * c₀ + γ * μDir σ x) (fun σ ↦ (1 - γ) * c₀ + γ * μDirBdry σ) p K =
      (1 - γ) * (c₀ * dirichletLaplacian wInt (lumpedDirWeight dirCell wDir) p K -
        c₀ * ((∑ L : Cell, wInt K L * (ψ L - ψ K)) +
          ∑ σ : DirFace, if dirCell σ = K then wDir σ * (pDir σ + ψDir σ - ψ K) else 0)) +
      γ * upwindResidual dirCell wInt wDir ψ pDir ψDir acc μInt μDir μDirBdry p K := by
  simp only [upwindResidual_apply, dirichletLaplacian_apply, lumpedDirWeight_apply]
  have hInt : ∑ L : Cell, upwindFlux (wInt K L) (p K + ψ K) (p L + ψ L)
      ((1 - γ) * c₀ + γ * μInt K L (p K)) ((1 - γ) * c₀ + γ * μInt L K (p L)) =
      (1 - γ) * (c₀ * ∑ L : Cell, wInt K L * (p K - p L) -
        c₀ * ∑ L : Cell, wInt K L * (ψ L - ψ K)) +
      γ * ∑ L : Cell, upwindFlux (wInt K L) (p K + ψ K) (p L + ψ L)
        (μInt K L (p K)) (μInt L K (p L)) := by
    simp_rw [upwindFlux_affine, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [show ∑ L : Cell, wInt K L * c₀ * (p K + ψ K - (p L + ψ L)) =
      c₀ * ∑ L : Cell, wInt K L * (p K - p L) - c₀ * ∑ L : Cell, wInt K L * (ψ L - ψ K) by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun L _ ↦ by ring]
  have hDir : ∑ σ : DirFace, (if dirCell σ = K then upwindFlux (wDir σ) (p K + ψ K)
      (pDir σ + ψDir σ) ((1 - γ) * c₀ + γ * μDir σ (p K)) ((1 - γ) * c₀ + γ * μDirBdry σ)
      else 0) =
      (1 - γ) * (c₀ * ((∑ σ : DirFace, if dirCell σ = K then wDir σ else 0) * p K) -
        c₀ * ∑ σ : DirFace, if dirCell σ = K then wDir σ * (pDir σ + ψDir σ - ψ K) else 0) +
      γ * ∑ σ : DirFace, (if dirCell σ = K then upwindFlux (wDir σ) (p K + ψ K)
        (pDir σ + ψDir σ) (μDir σ (p K)) (μDirBdry σ) else 0) := by
    have hsplit : ∀ σ : DirFace, (if dirCell σ = K then upwindFlux (wDir σ) (p K + ψ K)
        (pDir σ + ψDir σ) ((1 - γ) * c₀ + γ * μDir σ (p K)) ((1 - γ) * c₀ + γ * μDirBdry σ)
        else 0) =
        (1 - γ) * (if dirCell σ = K then wDir σ * c₀ * (p K + ψ K - (pDir σ + ψDir σ)) else 0) +
        γ * (if dirCell σ = K then upwindFlux (wDir σ) (p K + ψ K) (pDir σ + ψDir σ)
          (μDir σ (p K)) (μDirBdry σ) else 0) := fun σ ↦ by
      split_ifs with h <;> [exact upwindFlux_affine _ _ _ _ _ _ _; ring]
    simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [show ∑ σ : DirFace, (if dirCell σ = K then
        wDir σ * c₀ * (p K + ψ K - (pDir σ + ψDir σ)) else 0) =
        c₀ * ((∑ σ : DirFace, if dirCell σ = K then wDir σ else 0) * p K) -
        c₀ * ∑ σ : DirFace, if dirCell σ = K then wDir σ * (pDir σ + ψDir σ - ψ K) else 0 by
      rw [Finset.sum_mul, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun σ _ ↦ by split_ifs <;> ring]
  rw [hInt, hDir]; ring

private lemma continuous_finset_sum_pi {α ι : Type*} [TopologicalSpace α]
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Existence of a solution to the nonlinear upwind balance (`prop:existence`) via
`SchaeferRetraction` (`exists_fixed_point_of_schaeferBounded`). -/
theorem exists_upwindSolution_of_homotopy_bound (dirCell : DirFace → Cell) (wInt : Cell → Cell → ℝ)
    (wDir : DirFace → ℝ) (hNet : IsConnectedDirichletNetwork wInt (lumpedDirWeight dirCell wDir))
    (ψ : Cell → ℝ) (pDir ψDir : DirFace → ℝ) (acc : Cell → ℝ → ℝ) (μInt : Cell → Cell → ℝ → ℝ)
    (μDir : DirFace → ℝ → ℝ) (μDirBdry : DirFace → ℝ) {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hacc : ∀ K, Continuous (acc K)) (hμInt : ∀ K L, Continuous (μInt K L))
    (hμDir : ∀ σ, Continuous (μDir σ))
    (hBound : ∃ R : ℝ, ∀ γ ∈ Set.Icc (0 : ℝ) 1, ∀ p : Cell → ℝ,
      (∀ K, upwindResidual dirCell wInt wDir ψ pDir ψDir
        (fun K x ↦ γ * acc K x) (fun K L x ↦ (1 - γ) * c₀ + γ * μInt K L x)
        (fun σ x ↦ (1 - γ) * c₀ + γ * μDir σ x)
        (fun σ ↦ (1 - γ) * c₀ + γ * μDirBdry σ) p K = 0) → ‖p‖ ≤ R) :
    ∃ p : Cell → ℝ, ∀ K,
      upwindResidual dirCell wInt wDir ψ pDir ψDir acc μInt μDir μDirBdry p K = 0 := by
  classical
  obtain ⟨R, hR⟩ := hBound
  let L₀ := dirichletLaplacianContinuousEquiv hNet
  let b₀ : Cell → ℝ := fun K ↦ c₀ * ((∑ L : Cell, wInt K L * (ψ L - ψ K)) +
    ∑ σ : DirFace, if dirCell σ = K then wDir σ * (pDir σ + ψDir σ - ψ K) else 0)
  let p₀ : Cell → ℝ := c₀⁻¹ • L₀.symm b₀
  let N := upwindResidual dirCell wInt wDir ψ pDir ψDir acc μInt μDir μDirBdry
  let V : (Cell → ℝ) → (Cell → ℝ) := fun u ↦ u - c₀⁻¹ • L₀.symm (N (p₀ + u))
  have hN_cont : Continuous N := continuous_pi fun K ↦ by
    simp only [N, upwindResidual_apply]
    refine (((hacc K).comp (continuous_apply K)).add
      (continuous_finset_sum_pi Finset.univ fun L _ ↦ continuous_upwindFlux_comp (wInt K L)
        (ψ K) (ψ L) (continuous_apply K) (continuous_apply L) (hμInt K L) (hμInt L K))).add
      (continuous_finset_sum_pi Finset.univ fun σ _ ↦ ?_)
    by_cases hσ : dirCell σ = K
    · simp only [hσ, ↓reduceIte]
      exact continuous_upwindFlux_comp (wDir σ) (ψ K) (ψDir σ) (continuous_apply K)
        (continuous_const (y := pDir σ)) (hμDir σ) (continuous_const (y := μDirBdry σ))
    · simp [hσ, continuous_const]
  have hV_cont : Continuous V := continuous_id.sub
    (Continuous.const_smul
      (L₀.symm.continuous.comp (hN_cont.comp (continuous_const.add continuous_id))) c₀⁻¹)
  let R' : ℝ := max (R + ‖p₀‖) 0
  have hS : SchaeferBounded V R' := fun u γ hγ0 hγ1 hu ↦ by
    have hL₀u : c₀ • L₀ u = γ • (c₀ • L₀ u - N (p₀ + u)) := by
      have h1 : L₀ u = γ • (L₀ u - c₀⁻¹ • N (p₀ + u)) := by
        simpa [V, map_smul, map_sub] using congrArg L₀ hu
      simpa [smul_sub, smul_smul, hc₀.ne', mul_comm c₀ γ, ← mul_assoc] using congrArg (c₀ • ·) h1
    have hhom : ∀ K, upwindResidual dirCell wInt wDir ψ pDir ψDir
        (fun K x ↦ γ * acc K x) (fun K L x ↦ (1 - γ) * c₀ + γ * μInt K L x)
        (fun σ x ↦ (1 - γ) * c₀ + γ * μDir σ x)
        (fun σ ↦ (1 - γ) * c₀ + γ * μDirBdry σ) (p₀ + u) K = 0 := fun K ↦ by
      rw [upwindResidual_homotopy_eq]
      have hp₀K : c₀ * L₀ p₀ K = b₀ K := by simp [p₀, map_smul, hc₀.ne']
      have hL₀_eq : c₀ * dirichletLaplacian wInt (lumpedDirWeight dirCell wDir) (p₀ + u) K -
          b₀ K = c₀ * L₀ u K := by
        have hsum : dirichletLaplacian wInt (lumpedDirWeight dirCell wDir) (p₀ + u) K =
            L₀ p₀ K + L₀ u K := by
          simp only [dirichletLaplacianContinuousEquiv_apply, L₀, map_add, Pi.add_apply]
        rw [hsum, mul_add, hp₀K]; ring
      have hLuK := congrFun hL₀u K; simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul] at hLuK
      change (1 - γ) * (c₀ * dirichletLaplacian wInt (lumpedDirWeight dirCell wDir) (p₀ + u) K -
        b₀ K) + γ * N (p₀ + u) K = 0
      rw [hL₀_eq]; linarith
    calc ‖u‖ = ‖(p₀ + u) - p₀‖ := by simp
      _ ≤ ‖p₀ + u‖ + ‖p₀‖ := norm_sub_le _ _
      _ ≤ R + ‖p₀‖ := by linarith [hR γ ⟨hγ0, hγ1⟩ (p₀ + u) hhom]
      _ ≤ R' := le_max_left _ _
  obtain ⟨u, -, hfp⟩ := exists_fixed_point_of_schaeferBounded (le_max_right _ _) hS hV_cont
    ((isCompact_closedBall (0 : Cell → ℝ) (R' + 1)).image hV_cont)
    fun v hv ↦ Set.mem_image_of_mem V hv
  refine ⟨p₀ + u, fun K ↦ ?_⟩
  have hL0 : L₀.symm (N (p₀ + u)) = 0 := by
    simpa [smul_smul, hc₀.ne'] using congrArg (c₀ • ·) (sub_eq_self.mp (show u - _ = u from hfp))
  exact congrFun (L₀.symm.injective (by simpa using hL0)) K

private lemma sum_dirFace_ite [DecidableEq Cell] (dirCell : DirFace → Cell) (f : DirFace → ℝ) :
    ∑ K : Cell, ∑ σ : DirFace, (if dirCell σ = K then f σ else 0) = ∑ σ : DirFace, f σ := by
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [Finset.sum_eq_single (dirCell σ)]
  · simp
  · intro K _ hK; simp [hK.symm]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma young_abs_bound {ε A x : ℝ} (hε : 0 < ε) :
    A * |x| ≤ (ε / 2) * x ^ 2 + A ^ 2 / (2 * ε) := by
  have h1 : 2 * ε * (A * |x|) ≤ ε ^ 2 * x ^ 2 + A ^ 2 := by
    nlinarith [sq_nonneg (ε * |x| - A), sq_abs x]
  exact le_of_mul_le_mul_left (h1.trans_eq (by field_simp [hε.ne'])) (by positivity)

private lemma homotopy_lo_term {w c₀ m M a u : ℝ} (hw : 0 ≤ w) (hm0 : c₀ / 2 ≤ m)
    (hmM : m ≤ M) (hc₀ : 0 ≤ c₀) :
    (c₀ / 4) * (w * a ^ 2) - (M / 2) * (w * u ^ 2) ≤ w * m * (a + u) * a := by
  have h2 := mul_le_mul_of_nonneg_left
    (show (1 / 2 : ℝ) * a ^ 2 - (1 / 2 : ℝ) * u ^ 2 ≤ (a + u) * a by nlinarith [sq_nonneg (a + u)])
    (le_trans (by positivity) hm0)
  have h3 := mul_le_mul_of_nonneg_right (show c₀ / 4 ≤ (1 / 2 : ℝ) * m by linarith) (sq_nonneg a)
  have h4 := mul_le_mul_of_nonneg_right hmM (by positivity : 0 ≤ (1 / 2 : ℝ) * u ^ 2)
  exact (by ring : _ = w * ((c₀ / 4) * a ^ 2 - (M / 2) * u ^ 2)).trans_le <|
    (mul_le_mul_of_nonneg_left (by linarith : _ ≤ m * (a + u) * a) hw).trans_eq (by ring)

private lemma homotopy_hi_term {w m M a u v : ℝ} (hw : 0 ≤ w) (hm0 : 0 ≤ m) (hmM : m ≤ M) :
    (1 / 2 : ℝ) * (w * m * a ^ 2) - ((M / 2) * (w * u ^ 2) + (M / 2) * (w * v ^ 2)) ≤
      w * m * (a + u) * (a - v) := by
  have h2 := mul_le_mul_of_nonneg_left
    (show (1 / 2 : ℝ) * a ^ 2 - (1 / 2 : ℝ) * (u ^ 2 + v ^ 2) ≤ (a + u) * (a - v) by
      nlinarith [sq_nonneg (a + u - v)]) hm0
  have h3 := mul_le_mul_of_nonneg_right hmM (by positivity : 0 ≤ (1 / 2 : ℝ) * (u ^ 2 + v ^ 2))
  exact (by ring : _ = w * ((1 / 2 : ℝ) * m * a ^ 2 - (M / 2) * (u ^ 2 + v ^ 2))).trans_le <|
    (mul_le_mul_of_nonneg_left (by linarith : _ ≤ m * (a + u) * (a - v)) hw).trans_eq (by ring)

private lemma homotopy_hi_diss_bound {w η m ψ₁ ψ₂ p₁ p₂ M c₀ γ μ₁ μ₂ η₁ η₂ : ℝ}
    (hw : 0 ≤ w) (hγ : 1 / 2 ≤ γ) (hc₀ : 0 ≤ c₀) (hγ1 : γ ≤ 1)
    (hη₁_nn : 0 ≤ η₁) (hη₂_nn : 0 ≤ η₂) (hη₁ : η₁ ≤ μ₁) (hη₂ : η₂ ≤ μ₂)
    (hη : η * (p₁ - p₂) ^ 2 ≤ upwindMobility (p₁ + ψ₁) (p₂ + ψ₂) η₁ η₂ * (p₁ - p₂) ^ 2 +
      M * (ψ₁ - ψ₂) ^ 2)
    (hm : m = upwindMobility (p₁ + ψ₁) (p₂ + ψ₂) ((1 - γ) * c₀ + γ * μ₁) ((1 - γ) * c₀ + γ * μ₂)) :
    w * η * (p₁ - p₂) ^ 2 ≤ 2 * (w * m * (p₁ - p₂) ^ 2) + M * (w * (ψ₁ - ψ₂) ^ 2) := by
  have hL : η₁ ≤ 2 * ((1 - γ) * c₀ + γ * μ₁) := by
    have : μ₁ ≤ 2 * γ * μ₁ := by nlinarith [hη₁_nn.trans hη₁]
    nlinarith [mul_nonneg (sub_nonneg.mpr hγ1) hc₀]
  have hR : η₂ ≤ 2 * ((1 - γ) * c₀ + γ * μ₂) := by
    have : μ₂ ≤ 2 * γ * μ₂ := by nlinarith [hη₂_nn.trans hη₂]
    nlinarith [mul_nonneg (sub_nonneg.mpr hγ1) hc₀]
  have hmob : upwindMobility (p₁ + ψ₁) (p₂ + ψ₂) η₁ η₂ ≤ 2 * m := by
    rw [hm]; dsimp only [upwindMobility]; split_ifs <;> linarith
  calc w * η * (p₁ - p₂) ^ 2 = w * (η * (p₁ - p₂) ^ 2) := by ring
    _ ≤ w * (2 * m * (p₁ - p₂) ^ 2 + M * (ψ₁ - ψ₂) ^ 2) := mul_le_mul_of_nonneg_left
        (hη.trans (add_le_add (mul_le_mul_of_nonneg_right hmob (sq_nonneg _)) le_rfl)) hw
    _ = 2 * (w * m * (p₁ - p₂) ^ 2) + M * (w * (ψ₁ - ψ₂) ^ 2) := by ring

private lemma homotopy_mob_bounds {ϑ₁ ϑ₂ γ c₀ M μ₁ μ₂ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (hc₀M : c₀ ≤ M) (hμ₁ : 0 ≤ μ₁ ∧ μ₁ ≤ M) (hμ₂ : 0 ≤ μ₂ ∧ μ₂ ≤ M) :
    (1 - γ) * c₀ ≤ upwindMobility ϑ₁ ϑ₂ ((1 - γ) * c₀ + γ * μ₁) ((1 - γ) * c₀ + γ * μ₂) ∧
      upwindMobility ϑ₁ ϑ₂ ((1 - γ) * c₀ + γ * μ₁) ((1 - γ) * c₀ + γ * μ₂) ≤ M :=
  ⟨(le_min (by nlinarith) (by nlinarith)).trans (min_le_upwindMobility _ _ _ _),
    (upwindMobility_le_max _ _ _ _).trans (max_le (by nlinarith) (by nlinarith))⟩

/-- Uniform `γ ∈ [0, 1]` a priori pressure bound (`prop:existence` / `eq:homotopy`). -/
theorem norm_le_of_homotopy_solution (dirCell : DirFace → Cell) (wInt : Cell → Cell → ℝ)
    (wDir : DirFace → ℝ) (hNet : IsConnectedDirichletNetwork wInt (lumpedDirWeight dirCell wDir))
    (hwDir : ∀ σ, 0 ≤ wDir σ) (ψ : Cell → ℝ) (pDir ψDir : DirFace → ℝ) (acc : Cell → ℝ → ℝ)
    (μInt : Cell → Cell → ℝ → ℝ) (μDir : DirFace → ℝ → ℝ) (μDirBdry : DirFace → ℝ)
    {c₀ M A E₀ pSat cSat : ℝ} (hc₀ : 0 < c₀) (hc₀_le : c₀ ≤ M) (hacc_bd : ∀ K x, |acc K x| ≤ A)
    (pRef : Cell → ℝ) (hacc_en : ∀ p : Cell → ℝ, -E₀ ≤ ∑ K : Cell, acc K (p K) * (p K - pRef K))
    (hμInt_bd : ∀ K L x, 0 ≤ μInt K L x ∧ μInt K L x ≤ M)
    (hμDir_bd : ∀ σ x, 0 ≤ μDir σ x ∧ μDir σ x ≤ M)
    (hμDirBdry_bd : ∀ σ, 0 ≤ μDirBdry σ ∧ μDirBdry σ ≤ M)
    {ηEdge : Cell → Cell → ℝ → ℝ} {ηBdry : DirFace → ℝ → ℝ} (hcSat : 0 < cSat)
    (hηE_mono : ∀ K L, Monotone (ηEdge K L)) (hηE_pos : ∀ K L x, 0 < ηEdge K L x)
    (hηE_sat : ∀ K L x, pSat ≤ x → cSat ≤ ηEdge K L x)
    (hηE_leL : ∀ K L x, ηEdge K L x ≤ μInt K L x) (hηE_leR : ∀ K L x, ηEdge K L x ≤ μInt L K x)
    (hηB_mono : ∀ σ, Monotone (ηBdry σ)) (hηB_pos : ∀ σ x, 0 < ηBdry σ x)
    (hηB_sat : ∀ σ x, pSat ≤ x → cSat ≤ ηBdry σ x)
    (hηB_leL : ∀ σ x, ηBdry σ x ≤ μDir σ x) (hηB_leR : ∀ σ, ηBdry σ (pDir σ) ≤ μDirBdry σ) :
    ∃ R : ℝ, ∀ γ ∈ Set.Icc (0 : ℝ) 1, ∀ p : Cell → ℝ,
      (∀ K, upwindResidual dirCell wInt wDir ψ pDir ψDir
        (fun K x ↦ γ * acc K x) (fun K L x ↦ (1 - γ) * c₀ + γ * μInt K L x)
        (fun σ x ↦ (1 - γ) * c₀ + γ * μDir σ x)
        (fun σ ↦ (1 - γ) * c₀ + γ * μDirBdry σ) p K = 0) → ‖p‖ ≤ R := by
  classical
  obtain ⟨cCoer, hcCoer, hCoer⟩ := exists_coercive_const_dirichletEnergy hNet
  let CψI : ℝ := ∑ K : Cell, ∑ L : Cell, wInt K L * (ψ K - ψ L) ^ 2
  let CψD : ℝ := ∑ σ : DirFace, wDir σ * (ψ (dirCell σ) - ψDir σ) ^ 2
  let Cg : ℝ := (1 / 2 : ℝ) * CψI + ∑ σ : DirFace, wDir σ * (pDir σ + ψDir σ - ψ (dirCell σ)) ^ 2
  let Cr : ℝ := (1 / 2 : ℝ) * (∑ K : Cell, ∑ L : Cell, wInt K L * (pRef K - pRef L) ^ 2) +
    ∑ σ : DirFace, wDir σ * (pRef (dirCell σ) - pDir σ) ^ 2
  let C₁ : ℝ := (M / 2) * Cg + ∑ _K : Cell, A ^ 2 / (2 * (cCoer * c₀ / 4))
  let R₁ : ℝ := Real.sqrt (max C₁ 0 / (cCoer * c₀ / 8))
  let C₂ : ℝ := max E₀ 0 + (M / 2) * ((1 / 2 : ℝ) * CψI + CψD + Cr)
  let D : ℝ := 8 * max C₂ 0 + M * (CψI + CψD)
  obtain ⟨lb, hlb⟩ := exists_lower_bound_of_edge_dissipation hNet hwDir pDir
    hηE_mono hηE_pos hηB_mono hηB_pos (D := D)
  obtain ⟨ub, hub⟩ := exists_upper_bound_of_edge_dissipation hNet hwDir pDir
    hcSat hηE_sat hηB_sat (D := D)
  let R₂ : ℝ := ∑ K : Cell, max |lb K| |ub K|
  refine ⟨max R₁ R₂, fun γ hγ p hp ↦ ?_⟩
  let mI (K L : Cell) := upwindMobility (p K + ψ K) (p L + ψ L)
    ((1 - γ) * c₀ + γ * μInt K L (p K)) ((1 - γ) * c₀ + γ * μInt L K (p L))
  let mD (σ : DirFace) := upwindMobility (p (dirCell σ) + ψ (dirCell σ)) (pDir σ + ψDir σ)
    ((1 - γ) * c₀ + γ * μDir σ (p (dirCell σ))) ((1 - γ) * c₀ + γ * μDirBdry σ)
  have htest : ∀ u : Cell → ℝ, γ * (∑ K : Cell, acc K (p K) * u K) +
      (1 / 2 : ℝ) * ∑ K : Cell, ∑ L : Cell,
        wInt K L * mI K L * ((p K + ψ K) - (p L + ψ L)) * (u K - u L) +
      ∑ σ : DirFace, wDir σ * mD σ *
        ((p (dirCell σ) + ψ (dirCell σ)) - (pDir σ + ψDir σ)) * u (dirCell σ) = 0 := fun u ↦ by
    have hsum := Finset.sum_eq_zero (s := (Finset.univ : Finset Cell)) fun K _ ↦
      (congrArg (u K * ·) (hp K)).trans (mul_zero _)
    simp only [upwindResidual_apply, mul_add, Finset.sum_add_distrib] at hsum
    rw [sum_mul_skew (fun K L ↦ by rw [hNet.2.1 K L, upwindFlux_skew])] at hsum
    have hD : (∑ K : Cell, u K * ∑ σ : DirFace, if dirCell σ = K then
        upwindFlux (wDir σ) (p K + ψ K) (pDir σ + ψDir σ)
          ((1 - γ) * c₀ + γ * μDir σ (p K)) ((1 - γ) * c₀ + γ * μDirBdry σ) else 0) =
        ∑ σ : DirFace, wDir σ * mD σ *
          ((p (dirCell σ) + ψ (dirCell σ)) - (pDir σ + ψDir σ)) * u (dirCell σ) := by
      rw [← sum_dirFace_ite dirCell]; refine Finset.sum_congr rfl fun K _ ↦ ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun σ _ ↦ ?_
      split_ifs with hσ <;> [subst hσ; ring]; simp [mD, upwindFlux_def]; ring
    have hA : ∑ K : Cell, u K * (γ * acc K (p K)) = γ * ∑ K : Cell, acc K (p K) * u K := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun K _ ↦ by ring
    have hI : (1 / 2 : ℝ) * ∑ K : Cell, ∑ L : Cell, (u K - u L) *
        upwindFlux (wInt K L) (p K + ψ K) (p L + ψ L)
          ((1 - γ) * c₀ + γ * μInt K L (p K)) ((1 - γ) * c₀ + γ * μInt L K (p L)) =
        (1 / 2 : ℝ) * ∑ K : Cell, ∑ L : Cell,
          wInt K L * mI K L * ((p K + ψ K) - (p L + ψ L)) * (u K - u L) := by
      congr 1; exact Finset.sum_congr rfl fun K _ ↦ Finset.sum_congr rfl fun L _ ↦ by
        rw [upwindFlux_def]; ring
    linarith
  have hmI_bd : ∀ K L, (1 - γ) * c₀ ≤ mI K L ∧ mI K L ≤ M := fun K L ↦
    homotopy_mob_bounds hγ.1 hγ.2 hc₀_le (hμInt_bd K L (p K)) (hμInt_bd L K (p L))
  have hmD_bd : ∀ σ, (1 - γ) * c₀ ≤ mD σ ∧ mD σ ≤ M := fun σ ↦
    homotopy_mob_bounds hγ.1 hγ.2 hc₀_le (hμDir_bd σ (p (dirCell σ))) (hμDirBdry_bd σ)
  rw [pi_norm_le_iff_of_nonneg (le_trans (Real.sqrt_nonneg _) (le_max_left R₁ R₂))]
  intro J
  rcases le_or_gt γ (1 / 2) with hγ_lo | hγ_hi
  · have hEq := htest p; have hc_lo : c₀ / 2 ≤ (1 - γ) * c₀ := by nlinarith
    have hInt : (c₀ / 4) * ((1 / 2 : ℝ) * ∑ K : Cell, ∑ L : Cell, wInt K L * (p K - p L) ^ 2) -
        (M / 2) * ((1 / 2 : ℝ) * CψI) ≤ (1 / 2 : ℝ) * ∑ K : Cell, ∑ L : Cell,
          wInt K L * mI K L * ((p K + ψ K) - (p L + ψ L)) * (p K - p L) := by
      have hs : ∑ K : Cell, ∑ L : Cell, ((c₀ / 4) * (wInt K L * (p K - p L) ^ 2) -
          (M / 2) * (wInt K L * (ψ K - ψ L) ^ 2)) ≤ ∑ K : Cell, ∑ L : Cell,
            wInt K L * mI K L * ((p K + ψ K) - (p L + ψ L)) * (p K - p L) :=
        Finset.sum_le_sum fun K _ ↦ Finset.sum_le_sum fun L _ ↦ by
          simpa [add_sub_add_comm] using homotopy_lo_term (hNet.1 K L)
            (hc_lo.trans (hmI_bd K L).1) (hmI_bd K L).2 hc₀.le (a := p K - p L) (u := ψ K - ψ L)
      simp only [Finset.sum_sub_distrib, ← Finset.mul_sum] at hs
      have := mul_le_mul_of_nonneg_left hs (by norm_num : (0 : ℝ) ≤ 1 / 2)
      dsimp only [CψI]; linarith
    have hDir : (c₀ / 4) * (∑ K : Cell, lumpedDirWeight dirCell wDir K * (p K) ^ 2) -
        (M / 2) * (∑ σ : DirFace, wDir σ * (pDir σ + ψDir σ - ψ (dirCell σ)) ^ 2) ≤
        ∑ σ : DirFace, wDir σ * mD σ *
          ((p (dirCell σ) + ψ (dirCell σ)) - (pDir σ + ψDir σ)) * p (dirCell σ) := by
      have hs : ∑ σ : DirFace, ((c₀ / 4) * (wDir σ * (p (dirCell σ)) ^ 2) -
          (M / 2) * (wDir σ * (pDir σ + ψDir σ - ψ (dirCell σ)) ^ 2)) ≤
          ∑ σ : DirFace, wDir σ * mD σ *
            ((p (dirCell σ) + ψ (dirCell σ)) - (pDir σ + ψDir σ)) * p (dirCell σ) :=
        Finset.sum_le_sum fun σ _ ↦ by
          have hq := homotopy_lo_term (hwDir σ) (hc_lo.trans (hmD_bd σ).1) (hmD_bd σ).2 hc₀.le
            (a := p (dirCell σ)) (u := ψ (dirCell σ) - (pDir σ + ψDir σ))
          rw [show (ψ (dirCell σ) - (pDir σ + ψDir σ)) ^ 2 =
            (pDir σ + ψDir σ - ψ (dirCell σ)) ^ 2 by ring] at hq
          simpa [sub_eq_add_neg, add_assoc] using hq
      have hl : ∑ K : Cell, lumpedDirWeight dirCell wDir K * (p K) ^ 2 =
          ∑ σ : DirFace, wDir σ * (p (dirCell σ)) ^ 2 := by
        rw [← sum_dirFace_ite dirCell (fun σ ↦ wDir σ * (p (dirCell σ)) ^ 2)]
        refine Finset.sum_congr rfl fun K _ ↦ ?_; rw [lumpedDirWeight_apply, Finset.sum_mul]
        exact Finset.sum_congr rfl fun σ _ ↦ by split_ifs with hσ <;> [subst hσ; simp]; rfl
      simp only [Finset.sum_sub_distrib, ← Finset.mul_sum] at hs; rw [hl]; exact hs
    have hAcc : -((cCoer * c₀ / 8) * ∑ K : Cell, (p K) ^ 2 +
        ∑ _K : Cell, A ^ 2 / (2 * (cCoer * c₀ / 4))) ≤ γ * ∑ K : Cell, acc K (p K) * p K := by
      have hs : ∑ K : Cell, -((cCoer * c₀ / 8) * (p K) ^ 2 +
          A ^ 2 / (2 * (cCoer * c₀ / 4))) ≤ ∑ K : Cell, γ * (acc K (p K) * p K) :=
        Finset.sum_le_sum fun K _ ↦ by
          have habs : |γ * (acc K (p K) * p K)| ≤ A * |p K| := by
            rw [abs_mul, abs_mul, abs_of_nonneg hγ.1]
            exact (mul_le_mul hγ.2 (mul_le_mul_of_nonneg_right (hacc_bd K (p K)) (abs_nonneg _))
              (by positivity) zero_le_one).trans_eq (one_mul _)
          have hy := young_abs_bound (A := A) (x := p K) (by positivity : 0 < cCoer * c₀ / 4)
          rw [show cCoer * c₀ / 4 / 2 = cCoer * c₀ / 8 by ring] at hy
          linarith [(neg_le_abs (γ * (acc K (p K) * p K))).trans habs]
      simp only [Finset.sum_neg_distrib, Finset.sum_add_distrib, ← Finset.mul_sum] at hs; exact hs
    have hE' := mul_le_mul_of_nonneg_left (hCoer p) (by positivity : 0 ≤ c₀ / 4)
    rw [dirichletEnergy_apply, mul_add,
      show c₀ / 4 * (cCoer * ∑ K, p K ^ 2) = (cCoer * c₀ / 4) * ∑ K, p K ^ 2 by ring] at hE'
    have hsq_sum : (cCoer * c₀ / 8) * ∑ K : Cell, (p K) ^ 2 ≤ C₁ := by dsimp only [C₁, Cg]; linarith
    have hJ : (p J) ^ 2 ≤ max C₁ 0 / (cCoer * c₀ / 8) := by
      rw [le_div_iff₀ (by positivity : 0 < cCoer * c₀ / 8)]
      linarith [mul_le_mul_of_nonneg_left (Finset.single_le_sum (f := fun K ↦ (p K) ^ 2)
        (fun K _ ↦ sq_nonneg _) (Finset.mem_univ J)) (by positivity : 0 ≤ cCoer * c₀ / 8),
        le_max_left C₁ 0]
    exact (Real.abs_le_sqrt hJ).trans (le_max_left R₁ R₂)
  · have hEq := htest (p - pRef)
    have hAcc : -max E₀ 0 ≤ γ * ∑ K : Cell, acc K (p K) * (p K - pRef K) := by
      have := mul_le_mul_of_nonneg_left (hacc_en p) hγ.1
      nlinarith [le_max_left E₀ 0, le_max_right E₀ 0, hγ.1, hγ.2]
    have hInt : (1 / 4 : ℝ) * (∑ K : Cell, ∑ L : Cell, wInt K L * mI K L * (p K - p L) ^ 2) -
        (M / 2) * ((1 / 2 : ℝ) * CψI +
          (1 / 2 : ℝ) * ∑ K : Cell, ∑ L : Cell, wInt K L * (pRef K - pRef L) ^ 2) ≤
        (1 / 2 : ℝ) * ∑ K : Cell, ∑ L : Cell, wInt K L * mI K L *
          ((p K + ψ K) - (p L + ψ L)) * (p K - pRef K - (p L - pRef L)) := by
      have hs : ∑ K : Cell, ∑ L : Cell, ((1 / 2 : ℝ) * (wInt K L * mI K L * (p K - p L) ^ 2) -
          ((M / 2) * (wInt K L * (ψ K - ψ L) ^ 2) +
            (M / 2) * (wInt K L * (pRef K - pRef L) ^ 2))) ≤
          ∑ K : Cell, ∑ L : Cell, wInt K L * mI K L * ((p K + ψ K) - (p L + ψ L)) *
            (p K - pRef K - (p L - pRef L)) :=
        Finset.sum_le_sum fun K _ ↦ Finset.sum_le_sum fun L _ ↦ by
          have hq := homotopy_hi_term (hNet.1 K L)
            ((mul_nonneg (by linarith [hγ.2]) hc₀.le).trans (hmI_bd K L).1) (hmI_bd K L).2
            (a := p K - p L) (u := ψ K - ψ L) (v := pRef K - pRef L)
          simpa [show p K - p L + (ψ K - ψ L) = (p K + ψ K) - (p L + ψ L) by ring,
            show p K - p L - (pRef K - pRef L) = p K - pRef K - (p L - pRef L) by ring] using hq
      simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum] at hs
      have := mul_le_mul_of_nonneg_left hs (by norm_num : (0 : ℝ) ≤ 1 / 2)
      dsimp only [CψI]; linarith
    have hDir : (1 / 2 : ℝ) * (∑ σ : DirFace, wDir σ * mD σ * (p (dirCell σ) - pDir σ) ^ 2) -
        (M / 2) * (CψD + ∑ σ : DirFace, wDir σ * (pRef (dirCell σ) - pDir σ) ^ 2) ≤
        ∑ σ : DirFace, wDir σ * mD σ * ((p (dirCell σ) + ψ (dirCell σ)) - (pDir σ + ψDir σ)) *
          (p (dirCell σ) - pRef (dirCell σ)) := by
      have hs : ∑ σ : DirFace, ((1 / 2 : ℝ) * (wDir σ * mD σ * (p (dirCell σ) - pDir σ) ^ 2) -
          ((M / 2) * (wDir σ * (ψ (dirCell σ) - ψDir σ) ^ 2) +
            (M / 2) * (wDir σ * (pRef (dirCell σ) - pDir σ) ^ 2))) ≤
          ∑ σ : DirFace, wDir σ * mD σ * ((p (dirCell σ) + ψ (dirCell σ)) - (pDir σ + ψDir σ)) *
            (p (dirCell σ) - pRef (dirCell σ)) :=
        Finset.sum_le_sum fun σ _ ↦ by
          have hq := homotopy_hi_term (hwDir σ)
            ((mul_nonneg (by linarith [hγ.2]) hc₀.le).trans (hmD_bd σ).1) (hmD_bd σ).2
            (a := p (dirCell σ) - pDir σ) (u := ψ (dirCell σ) - ψDir σ)
            (v := pRef (dirCell σ) - pDir σ)
          simpa [show p (dirCell σ) - pDir σ + (ψ (dirCell σ) - ψDir σ) =
              p (dirCell σ) + ψ (dirCell σ) - (pDir σ + ψDir σ) by ring,
            show p (dirCell σ) - pDir σ - (pRef (dirCell σ) - pDir σ) =
              p (dirCell σ) - pRef (dirCell σ) by ring] using hq
      simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum] at hs
      dsimp only [CψD]; linarith
    have hC₂ : (1 / 4 : ℝ) * (∑ K : Cell, ∑ L : Cell, wInt K L * mI K L * (p K - p L) ^ 2) +
        (1 / 2 : ℝ) * (∑ σ : DirFace, wDir σ * mD σ * (p (dirCell σ) - pDir σ) ^ 2) ≤ max C₂ 0 := by
      have hsub : ∀ K, (p - pRef) K = p K - pRef K := fun _ ↦ rfl
      simp_rw [hsub] at hEq
      exact (by dsimp only [C₂, Cr]; linarith : (1 / 4 : ℝ) * _ + (1 / 2 : ℝ) * _ ≤ C₂).trans
        (le_max_left _ _)
    have hmI_nn : ∀ K L, 0 ≤ wInt K L * mI K L * (p K - p L) ^ 2 := fun K L ↦ mul_nonneg
      (mul_nonneg (hNet.1 K L) ((mul_nonneg (by linarith [hγ.2]) hc₀.le).trans (hmI_bd K L).1))
      (sq_nonneg _)
    have hmD_nn : ∀ σ, 0 ≤ wDir σ * mD σ * (p (dirCell σ) - pDir σ) ^ 2 := fun σ ↦ mul_nonneg
      (mul_nonneg (hwDir σ) ((mul_nonneg (by linarith [hγ.2]) hc₀.le).trans (hmD_bd σ).1))
      (sq_nonneg _)
    have hM_nn : 0 ≤ M := hc₀.le.trans hc₀_le
    have hCψI_nn : 0 ≤ CψI := double_sum_nonneg fun P Q ↦ mul_nonneg (hNet.1 P Q) (sq_nonneg _)
    have hCψD_nn : 0 ≤ CψD := sum_nonneg_univ fun σ ↦ mul_nonneg (hwDir σ) (sq_nonneg _)
    have hD_eq : D = 8 * max C₂ 0 + M * CψI + M * CψD := by dsimp only [D]; ring
    have hE_diss : ∀ K L, 0 < wInt K L →
        wInt K L * ηEdge K L (max (p K) (p L)) * (p K - p L) ^ 2 ≤ D := fun K L hwKL ↦ by
      have hterm : wInt K L * mI K L * (p K - p L) ^ 2 ≤ 4 * max C₂ 0 := by
        linarith [single_le_double_sum hmI_nn K L, sum_nonneg_univ hmD_nn]
      have hbd := homotopy_hi_diss_bound hwKL.le hγ_hi.le hc₀.le hγ.2
        (hηE_pos K L (p K)).le (hηE_pos K L (p L)).le (hηE_leL K L (p K)) (hηE_leR K L (p L))
        (max_mobility_sq_le_upwindMobility_sq_add (fun x ↦ (hηE_pos K L x).le)
          (fun x ↦ (hηE_leL K L x).trans (hμInt_bd K L x).2) _ _ _ _) (m := mI K L) rfl
      have hψ_le : wInt K L * (ψ K - ψ L) ^ 2 ≤ CψI :=
        single_le_double_sum (fun P Q ↦ mul_nonneg (hNet.1 P Q) (sq_nonneg (ψ P - ψ Q))) K L
      linarith [hD_eq, mul_le_mul_of_nonneg_left hψ_le hM_nn, mul_nonneg hM_nn hCψD_nn]
    have hB_diss : ∀ σ, 0 < wDir σ →
        wDir σ * ηBdry σ (max (p (dirCell σ)) (pDir σ)) * (p (dirCell σ) - pDir σ) ^ 2 ≤ D :=
      fun σ hwσ ↦ by
        have hterm : wDir σ * mD σ * (p (dirCell σ) - pDir σ) ^ 2 ≤ 2 * max C₂ 0 := by
          linarith [Finset.single_le_sum (f := fun τ ↦ wDir τ * mD τ * (p (dirCell τ) - pDir τ) ^ 2)
            (fun τ _ ↦ hmD_nn τ) (Finset.mem_univ σ), double_sum_nonneg hmI_nn]
        have hbd := homotopy_hi_diss_bound hwσ.le hγ_hi.le hc₀.le hγ.2
          (hηB_pos σ _).le (hηB_pos σ _).le (hηB_leL σ _) (hηB_leR σ)
          (max_mobility_sq_le_upwindMobility_sq_add (fun x ↦ (hηB_pos σ x).le)
            (fun x ↦ (hηB_leL σ x).trans (hμDir_bd σ x).2) _ _ _ _) (m := mD σ) rfl
        have hψ_le : wDir σ * (ψ (dirCell σ) - ψDir σ) ^ 2 ≤ CψD :=
          Finset.single_le_sum (f := fun τ ↦ wDir τ * (ψ (dirCell τ) - ψDir τ) ^ 2)
            (fun τ _ ↦ mul_nonneg (hwDir τ) (sq_nonneg _)) (Finset.mem_univ σ)
        linarith [hD_eq, mul_le_mul_of_nonneg_left hψ_le hM_nn, mul_nonneg hM_nn hCψI_nn,
          le_max_right C₂ 0]
    have hJ_abs : |p J| ≤ max |lb J| |ub J| := abs_le.mpr
      ⟨by linarith [neg_le_abs (lb J), le_max_left |lb J| |ub J|, hlb p hE_diss hB_diss J],
        (hub p hE_diss hB_diss J).trans ((le_abs_self (ub J)).trans (le_max_right _ _))⟩
    exact (hJ_abs.trans (Finset.single_le_sum (f := fun K ↦ max |lb K| |ub K|)
      (fun K _ ↦ (abs_nonneg _).trans (le_max_left _ _)) (Finset.mem_univ J))).trans
      (le_max_right R₁ R₂)

private lemma max_sub_max_neg (x : ℝ) : max x 0 - max (-x) 0 = x := by
  rcases le_total x 0 with h | h <;> [rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h)];
    rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h)]] <;> ring

private lemma dirichlet_bdry_diff_bound {w mMax mMin mBdry xMax xMin d : ℝ}
    (hw : 0 ≤ w) (hx : xMin ≤ xMax) (hm : mMin ≤ mMax) :
    w * min mMin mBdry * (xMax - xMin) ≤
      upwindFlux w xMax d mMax mBdry - upwindFlux w xMin d mMin mBdry := by
  let a := xMax - d; let b := xMin - d
  have hba : b ≤ a := by dsimp only [a, b]; linarith
  have hident : (max a 0 - max b 0) + (max (-b) 0 - max (-a) 0) = xMax - xMin := by
    have ha := max_sub_max_neg a; have hb := max_sub_max_neg b; dsimp only [a, b] at ha hb; linarith
  have hR : upwindFlux w xMax d mMax mBdry - upwindFlux w xMin d mMin mBdry =
      w * ((mMax - mMin) * max a 0 + mMin * (max a 0 - max b 0) +
        mBdry * (max (-b) 0 - max (-a) 0)) := by
    simp only [upwindFlux_eq_pos_part]
    rw [show d - xMax = -a by dsimp only [a]; ring, show d - xMin = -b by dsimp only [b]; ring]
    change w * (mMax * max a 0 - mBdry * max (-a) 0) -
      w * (mMin * max b 0 - mBdry * max (-b) 0) = _; ring
  have ht1 : 0 ≤ (mMax - mMin) * max a 0 := mul_nonneg (sub_nonneg.mpr hm) (le_max_right _ _)
  have ht2 := mul_le_mul_of_nonneg_right (min_le_left mMin mBdry)
    (sub_nonneg.mpr (max_le_max_right 0 hba))
  have ht3 := mul_le_mul_of_nonneg_right (min_le_right mMin mBdry)
    (sub_nonneg.mpr (max_le_max_right 0 (neg_le_neg hba)))
  rw [hR, ← hident, mul_assoc]; exact mul_le_mul_of_nonneg_left (by linarith) hw

private lemma upwindFlux_pos_part_diff_eq_zero {w m₁ m₂ d₁ d₂ : ℝ}
    (hw : 0 < w) (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) (hd : d₂ ≤ d₁)
    (heq : upwindFlux w d₁ 0 m₁ m₂ - upwindFlux w d₂ 0 m₁ m₂ = 0) : d₁ = d₂ := by
  rw [upwindFlux_eq_pos_part, upwindFlux_eq_pos_part, sub_zero, sub_zero, zero_sub, zero_sub] at heq
  have h1 : 0 ≤ m₁ * (max d₁ 0 - max d₂ 0) :=
    mul_nonneg hm₁.le (sub_nonneg.mpr (max_le_max_right 0 hd))
  have h2 : 0 ≤ m₂ * (max (-d₂) 0 - max (-d₁) 0) :=
    mul_nonneg hm₂.le (sub_nonneg.mpr (max_le_max_right 0 (neg_le_neg hd)))
  have hsum0 : m₁ * (max d₁ 0 - max d₂ 0) + m₂ * (max (-d₂) 0 - max (-d₁) 0) = 0 :=
    (mul_eq_zero.mp (by linarith : w * _ = 0)).resolve_left hw.ne'
  have hm1 : max d₁ 0 = max d₂ 0 :=
    sub_eq_zero.mp ((mul_eq_zero.mp (by linarith)).resolve_left hm₁.ne')
  have hm2 : max (-d₂) 0 = max (-d₁) 0 :=
    sub_eq_zero.mp ((mul_eq_zero.mp (by linarith)).resolve_left hm₂.ne')
  linarith [max_sub_max_neg d₁, max_sub_max_neg d₂]

private lemma upwindResidual_le_of_neighbors {dirCell : DirFace → Cell} {wInt : Cell → Cell → ℝ}
    {wDir : DirFace → ℝ} {ψ : Cell → ℝ} {pDir ψDir : DirFace → ℝ} {acc : Cell → ℝ → ℝ}
    {μInt : Cell → Cell → ℝ → ℝ} {μDir : DirFace → ℝ → ℝ} {μDirBdry : DirFace → ℝ}
    (hwInt : ∀ K L, 0 ≤ wInt K L) (hμInt : ∀ K L, Monotone (μInt K L))
    (hμInt_pos : ∀ K L x, 0 < μInt K L x) {q₁ q₂ : Cell → ℝ} {K : Cell}
    (hK : q₁ K = q₂ K) (hle : ∀ L, q₂ L ≤ q₁ L) :
    upwindResidual dirCell wInt wDir ψ pDir ψDir acc μInt μDir μDirBdry q₁ K ≤
      upwindResidual dirCell wInt wDir ψ pDir ψDir acc μInt μDir μDirBdry q₂ K := by
  classical
  simp only [upwindResidual_apply, hK]
  exact add_le_add (add_le_add le_rfl (Finset.sum_le_sum fun L _ ↦
    antitone_upwindFlux_right (hwInt K L) (ψ K) (ψ L) (q₂ K) (hμInt_pos K L (q₂ K)).le
      (hμInt L K) (fun y ↦ (hμInt_pos L K y).le) (hle L))) le_rfl

/-- Crandall--Tartar monotone uniqueness (`prop:uniqueness`) for the discrete TPFA upwind scheme
on any connected Dirichlet conductance network. -/
theorem eq_of_upwindSolution (dirCell : DirFace → Cell) (wInt : Cell → Cell → ℝ)
    (wDir : DirFace → ℝ) (hNet : IsConnectedDirichletNetwork wInt (lumpedDirWeight dirCell wDir))
    (hwDir : ∀ σ, 0 ≤ wDir σ) (ψ : Cell → ℝ) (pDir ψDir : DirFace → ℝ) (acc : Cell → ℝ → ℝ)
    (μInt : Cell → Cell → ℝ → ℝ) (μDir : DirFace → ℝ → ℝ) (μDirBdry : DirFace → ℝ)
    (hacc : ∀ K, Monotone (acc K))
    (hμInt : ∀ K L, Monotone (μInt K L)) (hμInt_pos : ∀ K L x, 0 < μInt K L x)
    (hμDir : ∀ σ, Monotone (μDir σ)) (hμDir_pos : ∀ σ x, 0 < μDir σ x)
    (hμDirBdry_pos : ∀ σ, 0 < μDirBdry σ)
    (hCompat : ∀ K x y, acc K x = acc K y → ∀ L, μInt K L x = μInt K L y)
    {p p' : Cell → ℝ}
    (hp : ∀ K, upwindResidual dirCell wInt wDir ψ pDir ψDir acc μInt μDir μDirBdry p K = 0)
    (hp' : ∀ K, upwindResidual dirCell wInt wDir ψ pDir ψDir acc μInt μDir μDirBdry p' K = 0) :
    p = p' := by
  classical
  let pMax : Cell → ℝ := fun K ↦ max (p K) (p' K)
  let pMin : Cell → ℝ := fun K ↦ min (p K) (p' K)
  have hResMax : ∀ K,
      upwindResidual dirCell wInt wDir ψ pDir ψDir acc μInt μDir μDirBdry pMax K ≤ 0 := fun K ↦ by
    rcases le_total (p K) (p' K) with hle | hle
    · exact (upwindResidual_le_of_neighbors hNet.1 hμInt hμInt_pos
        (max_eq_right hle) fun L ↦ le_max_right _ _).trans (hp' K).le
    · exact (upwindResidual_le_of_neighbors hNet.1 hμInt hμInt_pos
        (max_eq_left hle) fun L ↦ le_max_left _ _).trans (hp K).le
  have hResMin : ∀ K,
      0 ≤ upwindResidual dirCell wInt wDir ψ pDir ψDir acc μInt μDir μDirBdry pMin K := fun K ↦ by
    rcases le_total (p K) (p' K) with hle | hle
    · exact (hp K).symm.le.trans (upwindResidual_le_of_neighbors hNet.1 hμInt hμInt_pos
        (min_eq_left hle).symm fun L ↦ min_le_left _ _)
    · exact (hp' K).symm.le.trans (upwindResidual_le_of_neighbors hNet.1 hμInt hμInt_pos
        (min_eq_right hle).symm fun L ↦ min_le_right _ _)
  let Rbdry (σ : DirFace) : ℝ :=
    upwindFlux (wDir σ) (pMax (dirCell σ) + ψ (dirCell σ)) (pDir σ + ψDir σ)
      (μDir σ (pMax (dirCell σ))) (μDirBdry σ) -
    upwindFlux (wDir σ) (pMin (dirCell σ) + ψ (dirCell σ)) (pDir σ + ψDir σ)
      (μDir σ (pMin (dirCell σ))) (μDirBdry σ)
  have hRbdry_ge : ∀ σ : DirFace,
      wDir σ * min (μDir σ (pMin (dirCell σ))) (μDirBdry σ) * |p (dirCell σ) - p' (dirCell σ)| ≤
        Rbdry σ := fun σ ↦ by
    have heq : (pMax (dirCell σ) + ψ (dirCell σ)) - (pMin (dirCell σ) + ψ (dirCell σ)) =
        |p (dirCell σ) - p' (dirCell σ)| := by
      trans max (p (dirCell σ)) (p' (dirCell σ)) - min (p (dirCell σ)) (p' (dirCell σ))
      · dsimp only [pMax, pMin]; ring
      · rw [max_sub_min_eq_abs, abs_sub_comm]
    rw [← heq]
    exact dirichlet_bdry_diff_bound (hwDir σ)
      (by dsimp only [pMin, pMax]; linarith [min_le_max (a := p (dirCell σ)) (b := p' (dirCell σ))])
      (hμDir σ min_le_max)
  have hRbdry_nn : ∀ σ, 0 ≤ Rbdry σ := fun σ ↦
    (mul_nonneg (mul_nonneg (hwDir σ) (le_min (hμDir_pos σ _).le (hμDirBdry_pos σ).le))
      (abs_nonneg _)).trans (hRbdry_ge σ)
  have hacc_nn : ∀ J, 0 ≤ acc J (pMax J) - acc J (pMin J) := fun J ↦
    sub_nonneg.mpr (hacc J min_le_max)
  have hzeroInt : ∀ q : Cell → ℝ, ∑ K : Cell, ∑ L : Cell,
      upwindFlux (wInt K L) (q K + ψ K) (q L + ψ L) (μInt K L (q K)) (μInt L K (q L)) = 0 :=
    fun q ↦ by
      simpa using sum_mul_skew (F := fun K L ↦ upwindFlux (wInt K L) (q K + ψ K) (q L + ψ L)
        (μInt K L (q K)) (μInt L K (q L))) (fun K L ↦ by rw [hNet.2.1 K L, upwindFlux_skew])
        (fun _ ↦ 1)
  have hsum_le : (∑ K : Cell, (acc K (pMax K) - acc K (pMin K))) + ∑ σ : DirFace, Rbdry σ ≤ 0 := by
    have hdiff : ∑ K : Cell,
        (upwindResidual dirCell wInt wDir ψ pDir ψDir acc μInt μDir μDirBdry pMax K -
         upwindResidual dirCell wInt wDir ψ pDir ψDir acc μInt μDir μDirBdry pMin K) ≤ 0 :=
      Finset.sum_nonpos fun K _ ↦ sub_nonpos.mpr ((hResMax K).trans (hResMin K))
    simp only [upwindResidual_apply, Finset.sum_sub_distrib, Finset.sum_add_distrib] at hdiff
    rw [hzeroInt pMax, hzeroInt pMin] at hdiff
    have hswap : ∀ q : Cell → ℝ, (∑ K : Cell, ∑ σ : DirFace, if dirCell σ = K then upwindFlux
        (wDir σ) (q K + ψ K) (pDir σ + ψDir σ) (μDir σ (q K)) (μDirBdry σ) else 0) =
        ∑ σ : DirFace, upwindFlux (wDir σ) (q (dirCell σ) + ψ (dirCell σ)) (pDir σ + ψDir σ)
          (μDir σ (q (dirCell σ))) (μDirBdry σ) := fun q ↦
      (Finset.sum_congr rfl fun K _ ↦ Finset.sum_congr rfl fun σ _ ↦ by
        split_ifs with h <;> [subst h; rfl]; rfl).trans (sum_dirFace_ite dirCell _)
    rw [hswap pMax, hswap pMin] at hdiff
    simp only [Rbdry, Finset.sum_sub_distrib]; linarith
  have hacc_eq : ∀ K, acc K (p K) = acc K (p' K) := fun K ↦ by
    have hsum_acc : ∑ J : Cell, (acc J (pMax J) - acc J (pMin J)) ≤ 0 := by
      linarith [sum_nonneg_univ hRbdry_nn]
    have h_eq : acc K (pMax K) = acc K (pMin K) := sub_eq_zero.mp <|
      (Finset.sum_eq_zero_iff_of_nonneg (fun J _ ↦ hacc_nn J)).mp
        (le_antisymm hsum_acc (sum_nonneg_univ hacc_nn)) K (Finset.mem_univ K)
    rcases le_total (p K) (p' K) with hle | hle
    · simp only [pMax, max_eq_right hle, pMin, min_eq_left hle] at h_eq; exact h_eq.symm
    · simp only [pMax, max_eq_left hle, pMin, min_eq_right hle] at h_eq; exact h_eq
  have hdir_eq : ∀ σ : DirFace, 0 < wDir σ → p (dirCell σ) = p' (dirCell σ) := fun σ hwσ ↦ by
    have hsum_R : ∑ τ : DirFace, Rbdry τ ≤ 0 := by linarith [sum_nonneg_univ hacc_nn]
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg (fun τ _ ↦ hRbdry_nn τ)).mp
      (le_antisymm hsum_R (sum_nonneg_univ hRbdry_nn)) σ (Finset.mem_univ σ)
    have hle := hRbdry_ge σ; rw [h0] at hle
    exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm (nonpos_of_mul_nonpos_right hle
      (mul_pos hwσ (lt_min (hμDir_pos σ _) (hμDirBdry_pos σ)))) (abs_nonneg _)))
  have hle_all : ∀ (q₁ q₂ : Cell → ℝ),
      (∀ K, upwindResidual dirCell wInt wDir ψ pDir ψDir acc μInt μDir μDirBdry q₁ K = 0) →
      (∀ K, upwindResidual dirCell wInt wDir ψ pDir ψDir acc μInt μDir μDirBdry q₂ K = 0) →
      (∀ K, acc K (q₁ K) = acc K (q₂ K)) →
      (∀ σ : DirFace, 0 < wDir σ → q₁ (dirCell σ) = q₂ (dirCell σ)) →
      ∀ K, q₁ K ≤ q₂ K := fun q₁ q₂ hq₁ hq₂ hq_acc hq_dir K₀ ↦ by
    let δ : Cell → ℝ := fun K ↦ q₁ K - q₂ K
    obtain ⟨Kmax, -, hKmax⟩ := Finset.exists_max_image Finset.univ δ
      (Finset.univ_nonempty_iff.mpr ⟨K₀⟩)
    have hprop : ∀ A B, 0 < wInt A B → (∀ L, δ L ≤ δ A) → δ A = δ B := fun A B hwAB hA ↦ by
      have hdiff := sub_eq_zero.mpr ((hq₁ A).trans (hq₂ A).symm)
      simp only [upwindResidual_apply] at hdiff
      have hsum_dir : (∑ σ : DirFace, if dirCell σ = A then upwindFlux (wDir σ) (q₁ A + ψ A)
          (pDir σ + ψDir σ) (μDir σ (q₁ A)) (μDirBdry σ) else 0) -
          (∑ σ : DirFace, if dirCell σ = A then upwindFlux (wDir σ) (q₂ A + ψ A)
          (pDir σ + ψDir σ) (μDir σ (q₂ A)) (μDirBdry σ) else 0) = 0 := by
        rw [← Finset.sum_sub_distrib]; refine Finset.sum_eq_zero fun σ _ ↦ ?_
        split_ifs with hσ
        · rcases eq_or_lt_of_le (hwDir σ) with hw0 | hwpos
          · simp [← hw0]
          · rw [← hσ, hq_dir σ hwpos]; ring
        · ring
      have hInt_eq : ∑ L : Cell, (upwindFlux (wInt A L) (q₁ A + ψ A) (q₁ L + ψ L)
          (μInt A L (q₁ A)) (μInt L A (q₁ L)) -
          upwindFlux (wInt A L) (q₂ A + ψ A) (q₂ L + ψ L)
            (μInt A L (q₁ A)) (μInt L A (q₁ L))) = 0 := by
        have hflux_sub : (∑ L : Cell, upwindFlux (wInt A L) (q₁ A + ψ A) (q₁ L + ψ L)
            (μInt A L (q₁ A)) (μInt L A (q₁ L))) -
            (∑ L : Cell, upwindFlux (wInt A L) (q₂ A + ψ A) (q₂ L + ψ L)
              (μInt A L (q₂ A)) (μInt L A (q₂ L))) = 0 := by
          have := sub_eq_zero.mpr (hq_acc A); linarith
        rw [← Finset.sum_sub_distrib] at hflux_sub
        exact hflux_sub.symm ▸ Finset.sum_congr rfl fun L _ ↦ by
          rw [(hCompat A _ _ (hq_acc A) L).symm, (hCompat L _ _ (hq_acc L) A).symm]
      have hterm_nn : ∀ L : Cell, 0 ≤ upwindFlux (wInt A L) (q₁ A + ψ A) (q₁ L + ψ L)
          (μInt A L (q₁ A)) (μInt L A (q₁ L)) -
          upwindFlux (wInt A L) (q₂ A + ψ A) (q₂ L + ψ L)
            (μInt A L (q₁ A)) (μInt L A (q₁ L)) := fun L ↦ by
        have hgap : q₂ A + ψ A - (q₂ L + ψ L) ≤ q₁ A + ψ A - (q₁ L + ψ L) := by
          have := hA L; dsimp only [δ] at this; linarith
        rw [show _ - _ = wInt A L * (μInt A L (q₁ A) * (max (q₁ A + ψ A - (q₁ L + ψ L)) 0 -
            max (q₂ A + ψ A - (q₂ L + ψ L)) 0) + μInt L A (q₁ L) *
            (max (q₂ L + ψ L - (q₂ A + ψ A)) 0 - max (q₁ L + ψ L - (q₁ A + ψ A)) 0)) by
          rw [upwindFlux_eq_pos_part, upwindFlux_eq_pos_part]; ring]
        exact mul_nonneg (hNet.1 A L) (add_nonneg
          (mul_nonneg (hμInt_pos A L (q₁ A)).le (sub_nonneg.mpr (max_le_max_right 0 hgap)))
          (mul_nonneg (hμInt_pos L A (q₁ L)).le
            (sub_nonneg.mpr (max_le_max_right 0 (by linarith)))))
      have hB0' : upwindFlux (wInt A B) (q₁ A + ψ A - (q₁ B + ψ B)) 0
          (μInt A B (q₁ A)) (μInt B A (q₁ B)) -
          upwindFlux (wInt A B) (q₂ A + ψ A - (q₂ B + ψ B)) 0
          (μInt A B (q₁ A)) (μInt B A (q₁ B)) = 0 := by
        simpa [upwindFlux_eq_pos_part] using
          (Finset.sum_eq_zero_iff_of_nonneg (fun L _ ↦ hterm_nn L)).mp hInt_eq B (Finset.mem_univ B)
      have hd_eq := upwindFlux_pos_part_diff_eq_zero hwAB (hμInt_pos A B (q₁ A))
        (hμInt_pos B A (q₁ B)) (by have := hA B; dsimp only [δ] at this; linarith) hB0'
      dsimp only [δ]; linarith
    have hchain : ∀ (l : List Cell) (A Dcell : Cell), l.head? = some A → l.getLast? = some Dcell →
        l.IsChain (fun X Y ↦ 0 < wInt X Y) → 0 < lumpedDirWeight dirCell wDir Dcell →
        (∀ L, δ L ≤ δ A) → δ A = 0 := by
      intro l; induction l with
      | nil => intro A _ h; simp at h
      | cons A t ih =>
        intro A' Dcell hhead hlast hchain hDcell hmax
        simp only [List.head?_cons, Option.some.injEq] at hhead; subst hhead
        cases t with
        | nil =>
          simp only [List.getLast?_singleton, Option.some.injEq] at hlast; subst hlast
          obtain ⟨σ, hσ, hwσ⟩ := exists_dirFace_of_lumpedDirWeight_pos hwDir hDcell
          have := hq_dir σ hwσ; rw [hσ] at this; dsimp only [δ]; linarith
        | cons B t' =>
          obtain ⟨hAB, htail⟩ := List.isChain_cons_cons.mp hchain
          have hAB_eq := hprop A B hAB hmax
          exact hAB_eq.trans (ih B Dcell rfl (by simpa using hlast) htail hDcell
            fun L ↦ (hmax L).trans_eq hAB_eq)
    obtain ⟨Dcell, l, hhead, hlast, hchain_l, hDcell⟩ := hNet.2.2.2 Kmax
    have hδmax := hchain l Kmax Dcell hhead hlast hchain_l hDcell
      fun L ↦ hKmax L (Finset.mem_univ L)
    have hδK₀ : δ K₀ ≤ 0 := (hKmax K₀ (Finset.mem_univ K₀)).trans_eq hδmax
    dsimp only [δ] at hδK₀; linarith
  ext K
  exact le_antisymm (hle_all p p' hp hp' hacc_eq hdir_eq K)
    (hle_all p' p hp' hp (fun J ↦ (hacc_eq J).symm) (fun σ h ↦ (hdir_eq σ h).symm) K)

end UpwindSchemes

section Witnesses

/-- Positive witness: a two-cell connected Dirichlet conductance network on `Fin 2`. -/
theorem isConnectedDirichletNetwork_finTwo :
    IsConnectedDirichletNetwork (fun i j : Fin 2 ↦ if i ≠ j then (1 : ℝ) else 0)
      (fun i : Fin 2 ↦ if i = 0 then (1 : ℝ) else 0) := by
  refine ⟨fun i j ↦ by dsimp only; split_ifs <;> norm_num,
    fun i j ↦ by dsimp only; split_ifs with h1 h2 h2 <;> simp_all,
    fun i ↦ by dsimp only; split_ifs <;> norm_num, fun i ↦ ?_⟩
  fin_cases i
  · exact ⟨0, [0], rfl, rfl, List.isChain_singleton 0, by norm_num⟩
  · refine ⟨0, [1, 0], rfl, rfl, ?_, by norm_num⟩; rw [List.isChain_pair]; norm_num

/-- Negative witness: a connected graph on `Fin 2` with zero Dirichlet conductance fails
`IsConnectedDirichletNetwork`. -/
theorem not_isConnectedDirichletNetwork_zeroDir_finTwo :
    ¬ IsConnectedDirichletNetwork (fun i j : Fin 2 ↦ if i ≠ j then (1 : ℝ) else 0)
      (fun _ : Fin 2 ↦ (0 : ℝ)) := by
  rintro ⟨-, -, -, h⟩; obtain ⟨D, -, -, -, -, hD⟩ := h 0; linarith

/-- Pure-Neumann (`DirFace = Empty`) non-uniqueness counterexample on saturated pressures: constant
pressures `0` and `1` both solve the `Fin 2` scheme. -/
theorem exists_nonunique_pureNeumann_saturated_finTwo :
    ∃ (wInt : Fin 2 → Fin 2 → ℝ) (acc : Fin 2 → ℝ → ℝ) (μInt : Fin 2 → Fin 2 → ℝ → ℝ)
      (p₁ p₂ : Fin 2 → ℝ), p₁ ≠ p₂ ∧
      (∀ K L, 0 ≤ wInt K L) ∧ (∀ K L, wInt K L = wInt L K) ∧
      (∀ K, Monotone (acc K)) ∧ (∀ K L x, 0 < μInt K L x) ∧
      (∀ K, upwindResidual Empty.elim wInt Empty.elim 0 Empty.elim Empty.elim
        acc μInt Empty.elim Empty.elim p₁ K = 0) ∧
      (∀ K, upwindResidual Empty.elim wInt Empty.elim 0 Empty.elim Empty.elim
        acc μInt Empty.elim Empty.elim p₂ K = 0) := by
  let wInt : Fin 2 → Fin 2 → ℝ := fun i j ↦ if i ≠ j then 1 else 0
  let S : ℝ → ℝ := fun x ↦ if x < 0 then Real.exp x else 1
  let acc : Fin 2 → ℝ → ℝ := fun _ x ↦ S x - 1
  let μInt : Fin 2 → Fin 2 → ℝ → ℝ := fun _ _ x ↦ (1 + S x) / 2
  refine ⟨wInt, acc, μInt, (fun _ ↦ 0), (fun _ ↦ 1),
    fun h ↦ by have := congrFun h 0; norm_num at this,
    fun i j ↦ by dsimp only [wInt]; split_ifs <;> norm_num,
    fun i j ↦ by dsimp only [wInt]; split_ifs with h1 h2 h2 <;> simp_all,
    fun _ a b hab ↦ ?_, fun _ _ x ↦ ?_, fun K ↦ ?_, fun K ↦ ?_⟩
  · dsimp only [acc, S]
    split_ifs with ha hb hb
    · linarith [Real.exp_le_exp.mpr hab]
    · linarith [Real.exp_le_one_iff.mpr (le_of_lt ha)]
    · linarith
    · exact le_rfl
  · dsimp only [μInt, S]; split_ifs <;> positivity
  · simp [upwindResidual_apply, acc, S]
  · simp [upwindResidual_apply, acc, S]; norm_num

end Witnesses

end PaperLib.NumericalAnalysis.TPFA
