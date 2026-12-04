module

public import PaperLib.Analysis.ODE.CoordBoxInvariance
public import PaperLib.LinearAlgebra.Matrix.MetzlerIrreducible

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Algebra.MetricSpace.Lipschitz
import TauCeti.AlgebraicTopology.Singular.BrouwerFixedPoint
import TauCeti.Analysis.ODE.ScalarComparison

/-!
# Lajmanovich–Yorke Endemic Equilibrium and Sub-Threshold Uniqueness

This module proves the Lajmanovich–Yorke endemic equilibrium existence theorem and sub-threshold
disease-free equilibrium uniqueness and global exponential decay for compartmental epidemic ODEs
`y'(t) = A *ᵥ y(t) + N(y(t))` on `ι → ℝ`:

1. **Lajmanovich–Yorke endemic equilibrium theorem**
   (`ODE.exists_endemic_equilibrium_lajmanovich_yorke`,
   `ODE.exists_endemic_equilibrium_coordBox`): when `C ⊆ {y : ι → ℝ | ∀ i, 0 ≤ y i}` is compact
   and convex with `0 ∈ C` and some nonzero `y₁ ∈ C`, `A : Matrix ι ι ℝ` is Metzler-irreducible
   with `0 < spectralAbscissa A`, and `N` is continuous on `C`, `o(‖y‖)` at `0`, and forward-Euler
   invariant on `C`, Brouwer's fixed-point theorem on a positive left-Perron slice yields a nonzero
   endemic equilibrium `y* ∈ C` solving `A *ᵥ y* + N y* = 0`.
2. **Sub-threshold equilibrium uniqueness and exponential decay**
   (`ODE.eq_zero_of_equilibrium_of_leftEigenvector`,
   `ODE.eq_zero_of_equilibrium_of_spectralAbscissa_neg`,
   `ODE.eq_zero_of_equilibrium_of_spectralAbscissa_neg_of_nonpos`,
   `ODE.tendsto_zero_of_sol_of_spectralAbscissa_neg`,
   `ODE.tendsto_zero_of_sol_of_spectralAbscissa_neg_of_nonpos`): when `spectralAbscissa A < 0` and
   `w ⬝ᵥ N y ≤ 0` on `C` for a positive left Perron eigenvector `w > 0` (in particular whenever
   `N y i ≤ 0`), `0` is the unique equilibrium in `C` and every trajectory in `C` converges to `0`.
3. **Two-group SIS epidemic witnesses** (`ODE.exists_endemic_equilibrium_sis_fin_two_witness`,
   `ODE.eq_zero_of_equilibrium_sis_subthreshold_fin_two_witness`): concrete `Fin 2` super-threshold
   and sub-threshold SIS epidemic models realizing both regimes.

## Main declarations

- `ODE.exists_endemic_equilibrium_lajmanovich_yorke`, `ODE.exists_endemic_equilibrium_coordBox`.
- `ODE.eq_zero_of_equilibrium_of_leftEigenvector`,
  `ODE.eq_zero_of_equilibrium_of_spectralAbscissa_neg`,
  `ODE.eq_zero_of_equilibrium_of_spectralAbscissa_neg_of_nonpos`,
  `ODE.tendsto_zero_of_sol_of_spectralAbscissa_neg`,
  `ODE.tendsto_zero_of_sol_of_spectralAbscissa_neg_of_nonpos`.
- `ODE.exists_endemic_equilibrium_sis_fin_two_witness`,
  `ODE.eq_zero_of_equilibrium_sis_subthreshold_fin_two_witness`.
-/

public section

open Filter Matrix Metric Set Topology
open scoped NNReal

namespace ODE

open PaperLib.Matrix (IsMetzlerIrreducible spectralAbscissa spectralAbscissa_transpose)

/-! ## Left Perron Eigenvector Inner-Product Bounds -/

section PerronBounds

private lemma dotProduct_mulVec_of_transpose_eigenvector {ι : Type*} [Fintype ι]
    {A : Matrix ι ι ℝ} {w : ι → ℝ} {s : ℝ} (hAw : Aᵀ *ᵥ w = s • w) (y : ι → ℝ) :
    w ⬝ᵥ (A *ᵥ y) = s * (w ⬝ᵥ y) := by
  rw [dotProduct_mulVec, ← mulVec_transpose, hAw, smul_dotProduct, smul_eq_mul]

private lemma exists_pos_mul_norm_le_dotProduct {ι : Type*} [Fintype ι] [Nonempty ι]
    {w : ι → ℝ} (hw : ∀ i, 0 < w i) :
    ∃ c > (0 : ℝ), ∀ y : ι → ℝ, (∀ i, 0 ≤ y i) → c * ‖y‖ ≤ w ⬝ᵥ y := by
  let wMinNN : ℝ≥0 := Finset.univ.inf' Finset.univ_nonempty fun i ↦ ⟨w i, (hw i).le⟩
  have hwMin_pos : 0 < (wMinNN : ℝ) := by
    obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
      fun i ↦ (⟨w i, (hw i).le⟩ : ℝ≥0)
    have hMin_eq : (wMinNN : ℝ) = w i₀ := congrArg Subtype.val hi₀
    exact hMin_eq.symm ▸ hw i₀
  refine ⟨(wMinNN : ℝ), hwMin_pos, fun y hy ↦ ?_⟩
  have hdot_nn : 0 ≤ w ⬝ᵥ y := Finset.sum_nonneg fun i _ ↦ mul_nonneg (hw i).le (hy i)
  rw [mul_comm, ← le_div_iff₀ hwMin_pos, pi_norm_le_iff_of_nonneg (div_nonneg hdot_nn hwMin_pos.le)]
  intro i
  rw [le_div_iff₀ hwMin_pos, Real.norm_eq_abs, abs_of_nonneg (hy i), mul_comm]
  have hle_w : (wMinNN : ℝ) ≤ w i :=
    Finset.inf'_le (f := fun j ↦ (⟨w j, (hw j).le⟩ : ℝ≥0)) (Finset.mem_univ i)
  calc (wMinNN : ℝ) * y i
      ≤ w i * y i := mul_le_mul_of_nonneg_right hle_w (hy i)
    _ ≤ ∑ j, w j * y j := Finset.single_le_sum (fun j _ ↦ mul_nonneg (hw j).le (hy j))
        (Finset.mem_univ i)

private lemma abs_dotProduct_le_sum_mul_norm {ι : Type*} [Fintype ι]
    {w : ι → ℝ} (hw : ∀ i, 0 < w i) (y : ι → ℝ) :
    |w ⬝ᵥ y| ≤ (∑ i, w i) * ‖y‖ := by
  calc |w ⬝ᵥ y|
      = |∑ i, w i * y i| := rfl
    _ ≤ ∑ i, |w i * y i| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i, w i * |y i| := Finset.sum_congr rfl fun i _ ↦ by
        rw [abs_mul, abs_of_pos (hw i)]
    _ ≤ ∑ i, w i * ‖y‖ := Finset.sum_le_sum fun i _ ↦
        mul_le_mul_of_nonneg_left (norm_le_pi_norm y i) (hw i).le
    _ = (∑ i, w i) * ‖y‖ := (Finset.sum_mul _ _ _).symm

end PerronBounds

/-! ## Lajmanovich–Yorke Endemic Equilibrium Theorem -/

section EndemicEquilibrium

/-- **Lajmanovich–Yorke Endemic Equilibrium Theorem**: let `C : Set (ι → ℝ)` be a compact convex
subset of the nonnegative cone `{y | ∀ i, 0 ≤ y i}` containing `0` and at least one nonzero point
`y₁ ≠ 0`. Let `A : Matrix ι ι ℝ` be Metzler-irreducible with `0 < spectralAbscissa A`, and let
`N : (ι → ℝ) → (ι → ℝ)` be continuous on `C`, satisfy `‖N y‖ = o(‖y‖)` on `C` as `y → 0`, and
satisfy small-step forward Euler invariance `y + h • (A *ᵥ y + N y) ∈ C` for all `y ∈ C` and all
`h ∈ Set.Ioc 0 h₀`. Then there exists a nonzero equilibrium `y* ∈ C` solving `A *ᵥ y* + N y* = 0`.
-/
theorem exists_endemic_equilibrium_lajmanovich_yorke
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {C : Set (ι → ℝ)} (hC_comp : IsCompact C) (hC_conv : Convex ℝ C)
    (h0C : (0 : ι → ℝ) ∈ C) (hC_nn : C ⊆ {y : ι → ℝ | ∀ i, 0 ≤ y i})
    (hC_ne0 : ∃ y₁ ∈ C, y₁ ≠ 0)
    {A : Matrix ι ι ℝ} (hA : IsMetzlerIrreducible A) (hA_pos : 0 < spectralAbscissa A)
    {N : (ι → ℝ) → (ι → ℝ)} (hN_cont : ContinuousOn N C)
    (hN_littleo : ∀ ε > 0, ∃ ρ > 0, ∀ y ∈ C, ‖y‖ ≤ ρ → ‖N y‖ ≤ ε * ‖y‖)
    (hC_inv : ∃ h₀ > (0 : ℝ), ∀ h ∈ Set.Ioc 0 h₀, ∀ y ∈ C, y + h • (A *ᵥ y + N y) ∈ C) :
    ∃ yStar ∈ C, yStar ≠ 0 ∧ A *ᵥ yStar + N yStar = 0 := by
  have := hA.nonempty
  obtain ⟨w, _, hw_pos, _, hAw, _, _, _⟩ := hA.transpose.exists_normalized_eigenvectors
  rw [spectralAbscissa_transpose] at hAw
  set s : ℝ := spectralAbscissa A
  obtain ⟨wMin, hwMin_pos, hwMin_le⟩ := exists_pos_mul_norm_le_dotProduct hw_pos
  set wSum : ℝ := ∑ i, w i
  have hwSum_pos : 0 < wSum := Finset.sum_pos (fun i _ ↦ hw_pos i) Finset.univ_nonempty
  set ε : ℝ := (s * wMin) / (2 * wSum)
  have hε_pos : 0 < ε := by positivity
  obtain ⟨ρ, hρ_pos, hN_bound⟩ := hN_littleo ε hε_pos
  obtain ⟨y₁, hy₁C, hy₁_ne⟩ := hC_ne0
  have hy₁_dot_pos : 0 < w ⬝ᵥ y₁ :=
    lt_of_lt_of_le (mul_pos hwMin_pos (norm_pos_iff.mpr hy₁_ne)) (hwMin_le y₁ (hC_nn hy₁C))
  set δ : ℝ := min (w ⬝ᵥ y₁) ((wMin * ρ) / 2)
  have hδ_pos : 0 < δ := lt_min hy₁_dot_pos (by positivity)
  let Cδ : Set (ι → ℝ) := C ∩ {y | δ ≤ w ⬝ᵥ y}
  have hCδ_ne : Cδ.Nonempty := ⟨y₁, hy₁C, (min_le_left _ _ : δ ≤ w ⬝ᵥ y₁)⟩
  have hCδ_closed_half : IsClosed {y : ι → ℝ | δ ≤ w ⬝ᵥ y} :=
    isClosed_Ici.preimage (continuous_const.dotProduct continuous_id)
  have hCδ_comp : IsCompact Cδ := hC_comp.inter_right hCδ_closed_half
  have hCδ_conv : Convex ℝ Cδ := by
    refine hC_conv.inter fun x hx y hy a b ha hb hab ↦ ?_
    change δ ≤ w ⬝ᵥ (a • x + b • y)
    rw [dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    have hx' : δ ≤ w ⬝ᵥ x := hx
    have hy' : δ ≤ w ⬝ᵥ y := hy
    nlinarith
  have hAy : Continuous fun y : ι → ℝ ↦ A *ᵥ y := continuous_const.matrix_mulVec continuous_id
  have hAN : ContinuousOn (fun y ↦ A *ᵥ y + N y) C := by fun_prop
  let g : (ι → ℝ) → ℝ := fun y ↦ w ⬝ᵥ (A *ᵥ y + N y)
  have hg_cont : ContinuousOn g C :=
    (continuous_const.dotProduct continuous_id).comp_continuousOn hAN
  obtain ⟨yMin, _, hyMin⟩ := hC_comp.exists_isMinOn ⟨0, h0C⟩ hg_cont
  set M : ℝ := max (-g yMin) 0
  have hM_nn : 0 ≤ M := le_max_right _ _
  have hg_lower : ∀ y ∈ C, -M ≤ g y := fun y hy ↦ by
    have h1 : g yMin ≤ g y := isMinOn_iff.mp hyMin y hy
    have h2 : -g yMin ≤ M := le_max_left _ _
    linarith
  obtain ⟨h₀, hh₀_pos, hh₀_inv⟩ := hC_inv
  set h : ℝ := min h₀ ((wMin * ρ) / (2 * (M + 1)))
  have hh_pos : 0 < h := lt_min hh₀_pos (by positivity)
  have hh_mem : h ∈ Set.Ioc 0 h₀ := ⟨hh_pos, min_le_left _ _⟩
  let F : (ι → ℝ) → (ι → ℝ) := fun y ↦ y + h • (A *ᵥ y + N y)
  have hF_cont : ContinuousOn F Cδ :=
    (by dsimp [F]; fun_prop : ContinuousOn F C).mono inter_subset_left
  have hF_maps : MapsTo F Cδ Cδ := by
    intro y hy
    refine ⟨hh₀_inv h hh_mem y hy.1, ?_⟩
    change δ ≤ w ⬝ᵥ (y + h • (A *ᵥ y + N y))
    rw [dotProduct_add, dotProduct_smul, smul_eq_mul]
    rcases le_or_gt ‖y‖ ρ with hy_le | hy_gt
    · have hN_dot : |w ⬝ᵥ N y| ≤ (s / 2) * (w ⬝ᵥ y) := calc
        |w ⬝ᵥ N y|
            ≤ wSum * ‖N y‖ := abs_dotProduct_le_sum_mul_norm hw_pos (N y)
        _ ≤ wSum * (ε * ‖y‖) := mul_le_mul_of_nonneg_left (hN_bound y hy.1 hy_le) hwSum_pos.le
        _ = (s / 2) * (wMin * ‖y‖) := by dsimp only [ε]; field_simp
        _ ≤ (s / 2) * (w ⬝ᵥ y) :=
            mul_le_mul_of_nonneg_left (hwMin_le y (hC_nn hy.1)) (by positivity)
      have hg_pos : 0 ≤ g y := by
        change 0 ≤ w ⬝ᵥ (A *ᵥ y + N y)
        rw [dotProduct_add, dotProduct_mulVec_of_transpose_eigenvector hAw]
        have habs := abs_le.mp hN_dot
        have hwy : 0 ≤ w ⬝ᵥ y := hδ_pos.le.trans hy.2
        nlinarith
      have hy_delta : δ ≤ w ⬝ᵥ y := hy.2
      nlinarith
    · have hwy_rho : wMin * ρ ≤ w ⬝ᵥ y :=
        (mul_le_mul_of_nonneg_left hy_gt.le hwMin_pos.le).trans (hwMin_le y (hC_nn hy.1))
      have hgy_ge : -(M + 1) ≤ g y := by linarith [hg_lower y hy.1]
      have hhM : h * (M + 1) ≤ (wMin * ρ) / 2 := by
        have h1 : h ≤ (wMin * ρ) / (2 * (M + 1)) := min_le_right _ _
        have h2 := (le_div_iff₀ (show (0 : ℝ) < 2 * (M + 1) by positivity)).mp h1
        linarith
      have hdelta_rho : δ ≤ (wMin * ρ) / 2 := min_le_right _ _
      have hmul_ge : -((wMin * ρ) / 2) ≤ h * g y := by nlinarith
      change δ ≤ w ⬝ᵥ y + h * g y
      linarith
  let f : C(Cδ, Cδ) := ⟨hF_maps.restrict F Cδ Cδ, hF_cont.mapsToRestrict hF_maps⟩
  obtain ⟨yStar, hyStar⟩ := TauCeti.brouwerFixedPoint_compactConvex hCδ_comp hCδ_conv hCδ_ne f
  have hyStar_eq : F yStar.1 = yStar.1 := congrArg Subtype.val hyStar
  have hyStar_ne : (yStar : ι → ℝ) ≠ 0 := fun hz ↦ by
    have hdot : δ ≤ w ⬝ᵥ (yStar : ι → ℝ) := yStar.2.2
    rw [hz, dotProduct_zero] at hdot
    linarith
  have hsmul0 : h • (A *ᵥ (yStar : ι → ℝ) + N yStar) = 0 := by
    have h1 : (yStar : ι → ℝ) + h • (A *ᵥ (yStar : ι → ℝ) + N yStar) = yStar := hyStar_eq
    exact add_eq_left.mp h1
  exact ⟨yStar, yStar.2.1, hyStar_ne, (smul_eq_zero.mp hsmul0).resolve_left hh_pos.ne'⟩

/-- **Coordinate-box specialization of the Lajmanovich–Yorke Endemic Equilibrium Theorem**:
on `C = ODE.coordBox 0 B` (with `∀ i, 0 < B i`), if `A : Matrix ι ι ℝ` is Metzler-irreducible
with `0 < spectralAbscissa A`, `N` satisfies `‖N y‖ = o(‖y‖)` on `coordBox 0 B` as `y → 0`, and
`y ↦ A *ᵥ y + N y` is Lipschitz on `coordBox 0 B` and inward-pointing on all faces of
`coordBox 0 B`, then there exists a nonzero equilibrium `y* ∈ coordBox 0 B` solving
`A *ᵥ y* + N y* = 0`. -/
theorem exists_endemic_equilibrium_coordBox
    {ι : Type*} [Fintype ι] [DecidableEq ι] {B : ι → ℝ} (hB : ∀ i, 0 < B i)
    {A : Matrix ι ι ℝ} (hA : IsMetzlerIrreducible A) (hA_pos : 0 < spectralAbscissa A)
    {L : ℝ≥0} {N : (ι → ℝ) → (ι → ℝ)}
    (hv_lip : LipschitzOnWith L (fun y ↦ A *ᵥ y + N y) (coordBox 0 B))
    (hv_inward : ∀ y ∈ coordBox 0 B, ∀ i,
      (y i = 0 → 0 ≤ (A *ᵥ y + N y) i) ∧ (y i = B i → (A *ᵥ y + N y) i ≤ 0))
    (hN_littleo : ∀ ε > 0, ∃ ρ > 0, ∀ y ∈ coordBox 0 B, ‖y‖ ≤ ρ → ‖N y‖ ≤ ε * ‖y‖) :
    ∃ yStar ∈ coordBox 0 B, yStar ≠ 0 ∧ A *ᵥ yStar + N yStar = 0 := by
  obtain ⟨i₀⟩ := hA.nonempty
  have hB_nn : ∀ i, 0 ≤ B i := fun i ↦ (hB i).le
  have hN_cont : ContinuousOn N (coordBox 0 B) := by
    have hv_cont : ContinuousOn (fun y ↦ A *ᵥ y + N y) (coordBox 0 B) := hv_lip.continuousOn
    have hAy : Continuous fun y : ι → ℝ ↦ A *ᵥ y := continuous_const.matrix_mulVec continuous_id
    have hsub : ContinuousOn (fun y : ι → ℝ ↦ (A *ᵥ y + N y) - A *ᵥ y) (coordBox 0 B) := by
      fun_prop
    simpa only [add_sub_cancel_left] using hsub
  exact exists_endemic_equilibrium_lajmanovich_yorke
    (isCompact_coordBox 0 B) (convex_coordBox 0 B) (zero_mem_coordBox hB_nn)
    (fun _ hy i ↦ (hy i).1) ⟨B, fun i ↦ ⟨hB_nn i, le_rfl⟩, fun h ↦ (hB i₀).ne' (congrFun h i₀)⟩
    hA hA_pos hN_cont hN_littleo
    (add_smul_mem_coordBox_of_lipschitzOnWith_of_inward hv_lip hv_inward)

end EndemicEquilibrium

/-! ## Sub-Threshold Equilibrium Uniqueness and Global Exponential Decay -/

section SubThreshold

/-- **Sub-threshold equilibrium uniqueness** with an explicit strictly positive left eigenvector:
if `C ⊆ {y : ι → ℝ | ∀ i, 0 ≤ y i}`, `spectralAbscissa A < 0`, `w > 0` satisfies
`Aᵀ *ᵥ w = spectralAbscissa A • w`, and `w ⬝ᵥ N y ≤ 0` for all `y ∈ C`, then any `y ∈ C` solving
`A *ᵥ y + N y = 0` equals `0`. -/
theorem eq_zero_of_equilibrium_of_leftEigenvector
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {C : Set (ι → ℝ)} (hC_nn : C ⊆ {y : ι → ℝ | ∀ i, 0 ≤ y i})
    {A : Matrix ι ι ℝ} (hA_neg : spectralAbscissa A < 0)
    {N : (ι → ℝ) → (ι → ℝ)} {w : ι → ℝ}
    (hw_pos : ∀ i, 0 < w i) (hAw : Aᵀ *ᵥ w = spectralAbscissa A • w)
    (hN_nonpos : ∀ y ∈ C, w ⬝ᵥ N y ≤ 0)
    {y : ι → ℝ} (hy : y ∈ C) (heq : A *ᵥ y + N y = 0) :
    y = 0 := by
  have hdot_zero : w ⬝ᵥ (A *ᵥ y + N y) = 0 := by rw [heq, dotProduct_zero]
  rw [dotProduct_add, dotProduct_mulVec_of_transpose_eigenvector hAw] at hdot_zero
  have hwy_le : w ⬝ᵥ y ≤ 0 := by
    have hmul_nn : 0 ≤ spectralAbscissa A * (w ⬝ᵥ y) := by linarith [hN_nonpos y hy]
    exact nonpos_of_mul_nonneg_right hmul_nn hA_neg
  have hwy_ge : 0 ≤ w ⬝ᵥ y := Finset.sum_nonneg fun i _ ↦ mul_nonneg (hw_pos i).le (hC_nn hy i)
  have hwy_eq : ∑ i, w i * y i = 0 := le_antisymm hwy_le hwy_ge
  have hterm0 : ∀ i ∈ (Finset.univ : Finset ι), w i * y i = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
      mul_nonneg (hw_pos i).le (hC_nn hy i)).mp hwy_eq
  ext i
  exact (mul_eq_zero.mp (hterm0 i (Finset.mem_univ i))).resolve_left (hw_pos i).ne'

/-- **Sub-threshold equilibrium uniqueness** for Metzler-irreducible systems: when
`IsMetzlerIrreducible A`, `spectralAbscissa A < 0`, `C ⊆ {y : ι → ℝ | ∀ i, 0 ≤ y i}`, and
`w ⬝ᵥ N y ≤ 0` for all `y ∈ C` for every strictly positive left Perron eigenvector `w > 0`, any
`y ∈ C` solving `A *ᵥ y + N y = 0` equals `0`. -/
theorem eq_zero_of_equilibrium_of_spectralAbscissa_neg
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {C : Set (ι → ℝ)} (hC_nn : C ⊆ {y : ι → ℝ | ∀ i, 0 ≤ y i})
    {A : Matrix ι ι ℝ} (hA : IsMetzlerIrreducible A) (hA_neg : spectralAbscissa A < 0)
    {N : (ι → ℝ) → (ι → ℝ)}
    (hN_nonpos : ∀ w : ι → ℝ, (∀ i, 0 < w i) → Aᵀ *ᵥ w = spectralAbscissa A • w →
      ∀ y ∈ C, w ⬝ᵥ N y ≤ 0)
    {y : ι → ℝ} (hy : y ∈ C) (heq : A *ᵥ y + N y = 0) :
    y = 0 := by
  obtain ⟨w, _, hw_pos, _, hAw, _, _, _⟩ := hA.transpose.exists_normalized_eigenvectors
  rw [spectralAbscissa_transpose] at hAw
  exact eq_zero_of_equilibrium_of_leftEigenvector hC_nn hA_neg hw_pos hAw
    (hN_nonpos w hw_pos hAw) hy heq

/-- **Sub-threshold equilibrium uniqueness** when `N` is coordinatewise nonpositive on `C`
(`∀ y ∈ C, ∀ i, N y i ≤ 0`): any `y ∈ C` solving `A *ᵥ y + N y = 0` equals `0`. -/
theorem eq_zero_of_equilibrium_of_spectralAbscissa_neg_of_nonpos
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {C : Set (ι → ℝ)} (hC_nn : C ⊆ {y : ι → ℝ | ∀ i, 0 ≤ y i})
    {A : Matrix ι ι ℝ} (hA : IsMetzlerIrreducible A) (hA_neg : spectralAbscissa A < 0)
    {N : (ι → ℝ) → (ι → ℝ)} (hN_nonpos : ∀ y ∈ C, ∀ i, N y i ≤ 0)
    {y : ι → ℝ} (hy : y ∈ C) (heq : A *ᵥ y + N y = 0) :
    y = 0 :=
  eq_zero_of_equilibrium_of_spectralAbscissa_neg hC_nn hA hA_neg
    (fun _ hw _ z hz ↦ Finset.sum_nonpos fun i _ ↦
      mul_nonpos_of_nonneg_of_nonpos (hw i).le (hN_nonpos z hz i))
    hy heq

/-- **Global exponential convergence to the disease-free equilibrium `0` in the sub-threshold
regime**: under `IsMetzlerIrreducible A`, `spectralAbscissa A < 0`, `C ⊆ {y | ∀ i, 0 ≤ y i}`, and
`w ⬝ᵥ N y ≤ 0` on `C` for a strictly positive left Perron eigenvector `w > 0`, every solution
`x` remaining in `C` for `t ≥ 0` satisfies `Tendsto x atTop (𝓝 0)`. -/
theorem tendsto_zero_of_sol_of_spectralAbscissa_neg
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {C : Set (ι → ℝ)} (hC_nn : C ⊆ {y : ι → ℝ | ∀ i, 0 ≤ y i})
    {A : Matrix ι ι ℝ} (hA : IsMetzlerIrreducible A) (hA_neg : spectralAbscissa A < 0)
    {N : (ι → ℝ) → (ι → ℝ)} {w : ι → ℝ}
    (hw_pos : ∀ i, 0 < w i) (hAw : Aᵀ *ᵥ w = spectralAbscissa A • w)
    (hN_nonpos : ∀ y ∈ C, w ⬝ᵥ N y ≤ 0)
    {x : ℝ → (ι → ℝ)} (hxC : ∀ t : ℝ, 0 ≤ t → x t ∈ C)
    (hx_deriv : ∀ t : ℝ, 0 ≤ t → HasDerivAt x (A *ᵥ x t + N (x t)) t) :
    Tendsto x atTop (𝓝 0) := by
  have := hA.nonempty
  obtain ⟨wMin, hwMin_pos, hwMin_le⟩ := exists_pos_mul_norm_le_dotProduct hw_pos
  let V : ℝ → ℝ := fun t ↦ ∑ i, w i * x t i
  have hV_eq : ∀ t, V t = w ⬝ᵥ x t := fun _ ↦ rfl
  have hV_deriv : ∀ t : ℝ, 0 ≤ t → HasDerivAt V (w ⬝ᵥ (A *ᵥ x t + N (x t))) t := fun t ht ↦
    HasDerivAt.fun_sum fun i _ ↦ ((hasDerivAt_pi.mp (hx_deriv t ht)) i).const_mul (w i)
  have hV_le : ∀ t : ℝ, 0 ≤ t → V t ≤ V 0 * Real.exp (spectralAbscissa A * t) := fun t ht ↦ by
    have hcmp := TauCeti.le_mul_exp_integral_of_deriv_le_mul
      (q := fun _ ↦ spectralAbscissa A) ht
      (fun s hs ↦ (hV_deriv s hs.1).continuousAt.continuousWithinAt)
      continuousOn_const intervalIntegrable_const
      (fun s hs ↦ hV_deriv s hs.1.le)
      (fun s hs ↦ by
        rw [dotProduct_add, dotProduct_mulVec_of_transpose_eigenvector hAw, ← hV_eq s]
        linarith [hN_nonpos (x s) (hxC s hs.1.le)])
    simpa [V, mul_comm t (spectralAbscissa A)] using hcmp
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simp only [sub_zero]
  have hlim_exp : Tendsto (fun t : ℝ ↦ (V 0 / wMin) * Real.exp (spectralAbscissa A * t))
      atTop (𝓝 0) := by
    have h1 : Tendsto (fun t : ℝ ↦ spectralAbscissa A * t) atTop atBot :=
      Tendsto.const_mul_atTop_of_neg hA_neg tendsto_id
    simpa only [Function.comp_def, mul_zero] using
      (Real.tendsto_exp_atBot.comp h1).const_mul (V 0 / wMin)
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hlim_exp
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  have h1 : wMin * ‖x t‖ ≤ V t := by rw [hV_eq]; exact hwMin_le (x t) (hC_nn (hxC t ht))
  have h2 : ‖x t‖ ≤ V t / wMin := (le_div_iff₀ hwMin_pos).mpr (by linarith)
  exact h2.trans (div_le_div_of_nonneg_right (hV_le t ht) hwMin_pos.le |>.trans_eq (by ring))

/-- **Global exponential convergence to `0` under coordinatewise nonpositive nonlinearity**: when
`IsMetzlerIrreducible A`, `spectralAbscissa A < 0`, `C ⊆ {y | ∀ i, 0 ≤ y i}`, and
`∀ y ∈ C, ∀ i, N y i ≤ 0`, every solution `x` remaining in `C` on `[0, ∞)` converges to `0`. -/
theorem tendsto_zero_of_sol_of_spectralAbscissa_neg_of_nonpos
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {C : Set (ι → ℝ)} (hC_nn : C ⊆ {y : ι → ℝ | ∀ i, 0 ≤ y i})
    {A : Matrix ι ι ℝ} (hA : IsMetzlerIrreducible A) (hA_neg : spectralAbscissa A < 0)
    {N : (ι → ℝ) → (ι → ℝ)} (hN_nonpos : ∀ y ∈ C, ∀ i, N y i ≤ 0)
    {x : ℝ → (ι → ℝ)} (hxC : ∀ t : ℝ, 0 ≤ t → x t ∈ C)
    (hx_deriv : ∀ t : ℝ, 0 ≤ t → HasDerivAt x (A *ᵥ x t + N (x t)) t) :
    Tendsto x atTop (𝓝 0) := by
  obtain ⟨w, _, hw_pos, _, hAw, _, _, _⟩ := hA.transpose.exists_normalized_eigenvectors
  rw [spectralAbscissa_transpose] at hAw
  exact tendsto_zero_of_sol_of_spectralAbscissa_neg hC_nn hA hA_neg hw_pos hAw
    (fun z hz ↦ Finset.sum_nonpos fun i _ ↦
      mul_nonpos_of_nonneg_of_nonpos (hw_pos i).le (hN_nonpos z hz i))
    hxC hx_deriv

end SubThreshold

/-! ## Concrete `Fin 2` Epidemic ODE Witnesses -/

section Witnesses

/-- Super-threshold two-group SIS epidemic witness on `C = coordBox 0 (fun _ ↦ 1)`:
with `A = Matrix.of ![![-2, 1], ![3, 0]]` (`IsMetzlerIrreducible A`, `spectralAbscissa A = 1 > 0`)
and `N y = ![-y 0 * (y 0 + y 1), -y 1 * (3 * y 0 + 2 * y 1)]`,
`ODE.exists_endemic_equilibrium_coordBox` yields a nonzero endemic equilibrium `y* ∈ C` solving
`A *ᵥ y* + N y* = 0`. -/
theorem exists_endemic_equilibrium_sis_fin_two_witness :
    let C : Set (Fin 2 → ℝ) := coordBox 0 (fun _ ↦ 1)
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(-2 : ℝ), 1], ![3, 0]]
    let N : (Fin 2 → ℝ) → (Fin 2 → ℝ) :=
      fun y ↦ ![-y 0 * (y 0 + y 1), -y 1 * (3 * y 0 + 2 * y 1)]
    IsMetzlerIrreducible A ∧ 0 < spectralAbscissa A ∧
      ∃ yStar ∈ C, yStar ≠ 0 ∧ A *ᵥ yStar + N yStar = 0 := by
  intro C A N
  have hA : IsMetzlerIrreducible A := by
    refine ⟨fun i j hij ↦ ?_, inferInstance, fun s hs hsu ↦ ?_⟩
    · fin_cases i <;> fin_cases j <;> simp [A] at hij ⊢
    · by_cases h0 : (0 : Fin 2) ∈ s <;> by_cases h1 : (1 : Fin 2) ∈ s
      · exfalso; apply hsu; ext x; fin_cases x <;> simp [h0, h1]
      · exact ⟨1, h1, 0, h0, by norm_num [A]⟩
      · exact ⟨0, h0, 1, h1, by norm_num [A]⟩
      · exfalso; obtain ⟨x, hx⟩ := hs; fin_cases x <;> contradiction
  have hB := hA.isIrreducible_add_smul_one (δ := 3) fun i ↦ by fin_cases i <;> norm_num [A]
  have hBv : (A + (3 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) *ᵥ ![(1 : ℝ), 3] =
      (4 : ℝ) • ![(1 : ℝ), 3] := by
    ext i; fin_cases i <;> norm_num [A, mulVec, dotProduct, Fin.sum_univ_two]
  have hs_eq : spectralAbscissa A = 1 := by
    rw [hA.spectralAbscissa_eq_perronRoot_sub hB,
      Matrix.perronRoot_eq_of_isIrreducible_mulVec hB (by norm_num)
        (fun i ↦ by fin_cases i <;> norm_num) hBv]
    norm_num
  have hA_pos : 0 < spectralAbscissa A := by linarith
  let v : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun y ↦ A *ᵥ y + N y
  have hv_eq : v = fun y ↦
      ![(-2 * y 0 + y 1) + -y 0 * (y 0 + y 1), 3 * y 0 + -y 1 * (3 * y 0 + 2 * y 1)] := by
    ext y i; fin_cases i <;> simp [v, A, N, dotProduct, Fin.sum_univ_two]
  have hv_smooth : ContDiff ℝ 1 v := by
    rw [hv_eq, contDiff_pi]; intro i; fin_cases i
    · change ContDiff ℝ 1 fun y : Fin 2 → ℝ ↦ (-2 * y 0 + y 1) + -y 0 * (y 0 + y 1); fun_prop
    · change ContDiff ℝ 1 fun y : Fin 2 → ℝ ↦ 3 * y 0 + -y 1 * (3 * y 0 + 2 * y 1); fun_prop
  obtain ⟨L, hv_lip⟩ :=
    hv_smooth.locallyLipschitz.locallyLipschitzOn.exists_lipschitzOnWith_of_compact
      (isCompact_coordBox 0 (fun _ ↦ 1))
  have hv_inward : ∀ y ∈ C, ∀ i, (y i = 0 → 0 ≤ v y i) ∧ (y i = 1 → v y i ≤ 0) := by
    intro y hy i
    have hy0_nn : 0 ≤ y 0 := (hy 0).1
    have hy0_le : y 0 ≤ 1 := (hy 0).2
    have hy1_nn : 0 ≤ y 1 := (hy 1).1
    have hy1_le : y 1 ≤ 1 := (hy 1).2
    rw [hv_eq]
    fin_cases i <;> refine ⟨fun hy0 ↦ ?_, fun hy1 ↦ ?_⟩
    · have hy_eq : y 0 = 0 := hy0
      change 0 ≤ (-2 * y 0 + y 1) + -y 0 * (y 0 + y 1); rw [hy_eq]; linarith
    · have hy_eq : y 0 = 1 := hy1
      change (-2 * y 0 + y 1) + -y 0 * (y 0 + y 1) ≤ 0; rw [hy_eq]; linarith
    · have hy_eq : y 1 = 0 := hy0
      change 0 ≤ 3 * y 0 + -y 1 * (3 * y 0 + 2 * y 1); rw [hy_eq]; linarith
    · have hy_eq : y 1 = 1 := hy1
      change 3 * y 0 + -y 1 * (3 * y 0 + 2 * y 1) ≤ 0; rw [hy_eq]; linarith
  have hN_littleo : ∀ ε > 0, ∃ ρ > 0, ∀ y ∈ C, ‖y‖ ≤ ρ → ‖N y‖ ≤ ε * ‖y‖ := by
    intro ε hε
    refine ⟨ε / 5, by positivity, fun y _ hy_norm ↦ ?_⟩
    rw [pi_norm_le_iff_of_nonneg (mul_nonneg hε.le (norm_nonneg y))]
    have hy0 : |y 0| ≤ ‖y‖ := norm_le_pi_norm y 0
    have hy1 : |y 1| ≤ ‖y‖ := norm_le_pi_norm y 1
    intro i; fin_cases i
    · change |(-y 0 * (y 0 + y 1))| ≤ ε * ‖y‖
      calc |(-y 0 * (y 0 + y 1))|
          = |y 0| * |y 0 + y 1| := by rw [abs_mul, abs_neg]
        _ ≤ |y 0| * (|y 0| + |y 1|) :=
            mul_le_mul_of_nonneg_left (abs_add_le _ _) (abs_nonneg _)
        _ ≤ ‖y‖ * (‖y‖ + ‖y‖) :=
            mul_le_mul hy0 (add_le_add hy0 hy1) (by positivity) (norm_nonneg _)
        _ ≤ 5 * (ε / 5) * ‖y‖ := by nlinarith [norm_nonneg y]
        _ = ε * ‖y‖ := by ring
    · change |(-y 1 * (3 * y 0 + 2 * y 1))| ≤ ε * ‖y‖
      calc |(-y 1 * (3 * y 0 + 2 * y 1))|
          = |y 1| * |3 * y 0 + 2 * y 1| := by rw [abs_mul, abs_neg]
        _ ≤ |y 1| * (3 * |y 0| + 2 * |y 1|) := by
            refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
            calc |3 * y 0 + 2 * y 1|
                ≤ |3 * y 0| + |2 * y 1| := abs_add_le _ _
              _ = 3 * |y 0| + 2 * |y 1| := by
                  rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3),
                    abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        _ ≤ ‖y‖ * (3 * ‖y‖ + 2 * ‖y‖) :=
            mul_le_mul hy1 (by linarith) (by positivity) (norm_nonneg _)
        _ ≤ 5 * (ε / 5) * ‖y‖ := by nlinarith [norm_nonneg y]
        _ = ε * ‖y‖ := by ring
  exact ⟨hA, hA_pos, exists_endemic_equilibrium_coordBox (fun _ ↦ zero_lt_one)
    hA hA_pos hv_lip hv_inward hN_littleo⟩

/-- Sub-threshold two-group SIS epidemic witness on `C = coordBox 0 (fun _ ↦ 1)`:
with `A = Matrix.of ![![-2, 1], ![1, -2]]` (`IsMetzlerIrreducible A`,
`spectralAbscissa A = -1 < 0`) and `N y = ![-y 0 * (y 0 + y 1), -y 1 * (y 0 + y 1)]`, `0` is the
unique equilibrium in `C`. -/
theorem eq_zero_of_equilibrium_sis_subthreshold_fin_two_witness :
    let C : Set (Fin 2 → ℝ) := coordBox 0 (fun _ ↦ 1)
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(-2 : ℝ), 1], ![1, -2]]
    let N : (Fin 2 → ℝ) → (Fin 2 → ℝ) :=
      fun y ↦ ![-y 0 * (y 0 + y 1), -y 1 * (y 0 + y 1)]
    IsMetzlerIrreducible A ∧ spectralAbscissa A < 0 ∧
      ∀ y ∈ C, A *ᵥ y + N y = 0 → y = 0 := by
  intro C A N
  have hA : IsMetzlerIrreducible A := by
    refine ⟨fun i j hij ↦ ?_, inferInstance, fun s hs hsu ↦ ?_⟩
    · fin_cases i <;> fin_cases j <;> simp [A] at hij ⊢
    · by_cases h0 : (0 : Fin 2) ∈ s <;> by_cases h1 : (1 : Fin 2) ∈ s
      · exfalso; apply hsu; ext x; fin_cases x <;> simp [h0, h1]
      · exact ⟨1, h1, 0, h0, by norm_num [A]⟩
      · exact ⟨0, h0, 1, h1, by norm_num [A]⟩
      · exfalso; obtain ⟨x, hx⟩ := hs; fin_cases x <;> contradiction
  have hB := hA.isIrreducible_add_smul_one (δ := 3) fun i ↦ by fin_cases i <;> norm_num [A]
  have hBv : (A + (3 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) *ᵥ ![(1 : ℝ), 1] =
      (2 : ℝ) • ![(1 : ℝ), 1] := by
    ext i; fin_cases i <;> norm_num [A, mulVec, dotProduct, Fin.sum_univ_two]
  have hs_eq : spectralAbscissa A = -1 := by
    rw [hA.spectralAbscissa_eq_perronRoot_sub hB,
      Matrix.perronRoot_eq_of_isIrreducible_mulVec hB (by norm_num)
        (fun i ↦ by fin_cases i <;> norm_num) hBv]
    norm_num
  have hA_neg : spectralAbscissa A < 0 := by linarith
  refine ⟨hA, hA_neg, fun y hy heq ↦ ?_⟩
  refine eq_zero_of_equilibrium_of_spectralAbscissa_neg_of_nonpos
    (fun _ hz i ↦ (hz i).1) hA hA_neg (fun z hz i ↦ ?_) hy heq
  have hz0 : 0 ≤ z 0 := (hz 0).1
  have hz1 : 0 ≤ z 1 := (hz 1).1
  fin_cases i
  · change -z 0 * (z 0 + z 1) ≤ 0; nlinarith
  · change -z 1 * (z 0 + z 1) ≤ 0; nlinarith

end Witnesses

end ODE
