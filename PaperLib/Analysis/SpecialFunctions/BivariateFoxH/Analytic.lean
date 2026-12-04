module

public import PaperLib.Analysis.SpecialFunctions.BivariateFoxH.Decay

import PaperLib.Analysis.MellinTransform.Asymptotics
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.NonIntegrable
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Analyticity, Contour Independence, and Mellin Inversion for Bivariate Fox's $H$-Function

Develops the analytic theory of `SpecialFunctions.bivariateFoxH` and
`SpecialFunctions.bivariateFoxHVertical`:

1. **Contour independence across pole-separating abscissae**:
   `bivariateFoxHVertical_ofReal_eq_of_isSeparatingAbscissa` proves contour independence on
   `MeasureTheory.posOrthant 2` via compact thickening of the line segment joining two separating
   abscissae and finitely many coordinatewise Cauchy contour shifts
   (`MeasureTheory.mvMellinInv_coord_shift_of_exp_decay`), and
   `bivariateFoxHVertical_eq_of_isSeparatingAbscissa` extends this to the full open polysector via
   coordinatewise complex analytic continuation
   (`AnalyticOnNhd.eqOn_of_preconnected_of_frequently_eq`).
   `bivariateFoxH_eq_vertical` and `bivariateFoxH_ofReal_eq_vertical` identify the canonical
   `bivariateFoxH P` with `bivariateFoxHVertical P σ` for every pole-separating abscissa `σ`.
2. **Polysectorial complex analyticity and real analyticity**:
   `analyticOnNhd_bivariateFoxHVertical_slitPlane`, `analyticOnNhd_bivariateFoxH_slitPlane`,
   `analyticOnNhd_bivariateFoxH`, `differentiableOn_bivariateFoxH`, and
   `analyticOnNhd_real_bivariateFoxH`.
3. **Multivariate Mellin inversion bridges**:
   `mvVerticalIntegrable_bivariateFoxHKernel`, `bivariateFoxH_eq_of_mvMellin`, and
   `hasMvMellin_bivariateFoxH_of_hasMvMellin`.
4. **Factorization, concrete closed forms, and pole-divergence witnesses**:
   `bivariateFoxH_factor_prod`, `expFoxHParams` / `isSeparatingDecayContour_expFoxHParams` /
   `bivariateFoxH_exp_witness`, `oneAddCpowFoxHParams` / `bivariateFoxH_one_add_cpow_witness`, and
   `not_mvVerticalIntegrable_expFoxHParams_zero`.

## Main declarations

- `SpecialFunctions.bivariateFoxHVertical_ofReal_eq_mvMellinInv`
- `SpecialFunctions.bivariateFoxHVertical_ofReal_eq_of_isSeparatingAbscissa`
- `SpecialFunctions.analyticOnNhd_bivariateFoxHVertical_slitPlane`
- `SpecialFunctions.bivariateFoxHVertical_eq_of_isSeparatingAbscissa`
- `SpecialFunctions.bivariateFoxH_eq_vertical`, `SpecialFunctions.bivariateFoxH_ofReal_eq_vertical`
- `SpecialFunctions.analyticOnNhd_bivariateFoxH_slitPlane`,
  `SpecialFunctions.analyticOnNhd_bivariateFoxH`,
  `SpecialFunctions.differentiableOn_bivariateFoxH`,
  `SpecialFunctions.analyticOnNhd_real_bivariateFoxH`
- `SpecialFunctions.mvVerticalIntegrable_bivariateFoxHKernel`,
  `SpecialFunctions.bivariateFoxH_eq_of_mvMellin`,
  `SpecialFunctions.hasMvMellin_bivariateFoxH_of_hasMvMellin`
- `SpecialFunctions.bivariateFoxH_factor_prod`,
  `SpecialFunctions.expFoxHParams`, `SpecialFunctions.isSeparatingDecayContour_expFoxHParams`,
  `SpecialFunctions.bivariateFoxH_exp_witness`,
  `SpecialFunctions.oneAddCpowFoxHParams`, `SpecialFunctions.bivariateFoxH_one_add_cpow_witness`,
  `SpecialFunctions.not_mvVerticalIntegrable_expFoxHParams_zero`
-/

public section

namespace SpecialFunctions

open Filter Set Real Complex Metric MeasureTheory PaperLib.MeasureTheory
open scoped Topology BigOperators

/-! ### 1. Contour Independence and Polysectorial Analyticity -/

section ContourAndAnalytic

private lemma aestronglyMeasurable_bivariateFoxHKernel_vertical {P : BivariateFoxHParams}
    {σ : Fin 2 → ℝ} (hσ : IsSeparatingAbscissa P σ) :
    AEStronglyMeasurable
      (fun t : Fin 2 → ℝ ↦
        bivariateFoxHKernel P (-(((-σ : Fin 2 → ℝ) 0 : ℂ) + (t 0 : ℂ) * Complex.I))
          (-(((-σ : Fin 2 → ℝ) 1 : ℂ) + (t 1 : ℂ) * Complex.I)))
      volume := by
  let φ : (Fin 2 → ℝ) → (Fin 2 → ℂ) := fun t i ↦
    -((((-σ : Fin 2 → ℝ) i : ℝ) : ℂ) + (t i : ℂ) * Complex.I)
  have hφ_cont : Continuous φ := by
    refine continuous_pi fun i ↦ ?_
    dsimp only [φ]
    fun_prop
  have hφ_mem : ∀ t : Fin 2 → ℝ,
      φ t ∈ {s : Fin 2 → ℂ | IsSeparatingAbscissa P fun i ↦ (s i).re} := fun t ↦ by
    have hre : (fun i : Fin 2 ↦ (φ t i).re) = σ := by
      ext i
      simp [φ]
    simpa only [Set.mem_ofPred_eq, hre] using hσ
  have hcont : Continuous fun t : Fin 2 → ℝ ↦ bivariateFoxHKernel P (φ t 0) (φ t 1) :=
    (continuousOn_bivariateFoxHKernel P).comp_continuous hφ_cont hφ_mem
  exact hcont.aestronglyMeasurable

/-- Positive-orthant specialization of `bivariateFoxHVertical` in terms of
`MeasureTheory.mvMellinInv`. -/
theorem bivariateFoxHVertical_ofReal_eq_mvMellinInv (P : BivariateFoxHParams) (σ : Fin 2 → ℝ)
    {x : Fin 2 → ℝ} (hx : x ∈ posOrthant 2) :
    bivariateFoxHVertical P σ (fun i ↦ (x i : ℂ)) =
      mvMellinInv (-σ) (fun u ↦ bivariateFoxHKernel P (-u 0) (-u 1)) x := by
  rw [bivariateFoxHVertical_apply, holomorphicMvMellinInv_ofReal_eq_mvMellinInv (-σ) _ hx]

private lemma bivariateFoxHVertical_ofReal_step_coord0 {P : BivariateFoxHParams}
    {σ₀ θ₀ : Fin 2 → ℝ} (hσ₀ : IsSeparatingDecayContour P σ₀ θ₀)
    {a₀ a₁ b₀ b₁ ε c₀ c₀' d : ℝ} (hε : 0 < ε) (ha : a₀ ≤ a₁) (hb : b₀ ≤ b₁)
    (hc₀ : c₀ ∈ Set.Icc a₀ a₁) (hc₀' : c₀' ∈ Set.Icc a₀ a₁) (hd : d ∈ Set.Icc b₀ b₁)
    (hsep : ∀ c : Fin 2 → ℝ, c 0 ∈ Set.Icc (a₀ - ε) (a₁ + ε) →
      c 1 ∈ Set.Icc (b₀ - ε) (b₁ + ε) → IsSeparatingAbscissa P c)
    {x : Fin 2 → ℝ} (hx : x ∈ posOrthant 2) :
    bivariateFoxHVertical P ![c₀, d] (fun i ↦ (x i : ℂ)) =
      bivariateFoxHVertical P ![c₀', d] (fun i ↦ (x i : ℂ)) := by
  rw [bivariateFoxHVertical_ofReal_eq_mvMellinInv P ![c₀, d] hx,
    bivariateFoxHVertical_ofReal_eq_mvMellinInv P ![c₀', d] hx]
  let F : (Fin 2 → ℂ) → ℂ := fun u ↦ bivariateFoxHKernel P (-u 0) (-u 1)
  let a : Fin 2 → ℝ := ![-c₀, -d]
  let η : Fin 2 → ℝ := fun i ↦ θ₀ i / 2
  have hθ₀ : ∀ i : Fin 2, 0 < θ₀ i := (isSeparatingDecayContour_def P σ₀ θ₀).mp hσ₀ |>.2.1
  have hη : ∀ i : Fin 2, 0 < η i ∧ η i < θ₀ i := fun i ↦
    ⟨half_pos (hθ₀ i), half_lt_self (hθ₀ i)⟩
  have hsep_box : ∀ c : Fin 2 → ℝ, c 0 ∈ Set.Icc a₀ a₁ → c 1 ∈ Set.Icc b₀ b₁ →
      IsSeparatingAbscissa P c := fun c h0 h1 ↦
    hsep c ⟨by linarith [h0.1], by linarith [h0.2]⟩ ⟨by linarith [h1.1], by linarith [h1.2]⟩
  obtain ⟨M, _, hbd⟩ := exists_strip_exp_decay_of_compact_box hσ₀ ha hb hsep_box hη
  have ha1 : Function.update a 0 (-c₀) = -![c₀, d] := by
    ext i; fin_cases i <;> simp [a]
  have ha2 : Function.update a 0 (-c₀') = -![c₀', d] := by
    ext i; fin_cases i <;> simp [a]
  rw [← ha1, ← ha2]
  refine mvMellinInv_coord_shift_of_exp_decay (s := 0) (a := a) (α := -(a₁ + ε))
    (β := -(a₀ - ε)) (c₁ := -c₀) (c₂ := -c₀') (M := M) (η := η) (F := F) (x := x)
    ⟨by linarith [hc₀.2], by linarith [hc₀.1]⟩ ⟨by linarith [hc₀'.2], by linarith [hc₀'.1]⟩
    hx (fun i ↦ (hη i).1) ?_ ?_ ?_ ?_
  · intro t
    let g : ℂ → Fin 2 → ℂ := fun z ↦
      Function.update (fun i ↦ (a i : ℂ) + (t i : ℂ) * Complex.I) 0 z
    have hg_diff : DifferentiableOn ℂ (fun z : ℂ ↦ -g z)
        {z : ℂ | -(a₁ + ε) < z.re ∧ z.re < -(a₀ - ε)} := by
      refine Differentiable.differentiableOn (differentiable_pi.mpr fun i ↦ ?_)
      fin_cases i <;> dsimp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Pi.neg_apply, g]
      · simp only [Function.update_self]; fun_prop
      · simp only [Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0)]; fun_prop
    have hg_mem : ∀ z ∈ {z : ℂ | -(a₁ + ε) < z.re ∧ z.re < -(a₀ - ε)},
        -g z ∈ {s : Fin 2 → ℂ | IsSeparatingAbscissa P fun i ↦ (s i).re} := by
      intro z hz
      have hre : (fun i : Fin 2 ↦ ((-g z) i).re) = ![-z.re, d] := by
        ext i; fin_cases i <;> simp [g, a]
      rw [Set.mem_ofPred_eq, hre]
      exact hsep ![-z.re, d]
        ⟨by dsimp; linarith [hz.2], by dsimp; linarith [hz.1]⟩
        ⟨by dsimp; linarith [hd.1], by dsimp; linarith [hd.2]⟩
    exact ((differentiableOn_bivariateFoxHKernel P).comp hg_diff hg_mem).congr fun _ _ ↦ rfl
  · rw [ha1]
    exact aestronglyMeasurable_bivariateFoxHKernel_vertical (hsep_box ![c₀, d] hc₀ hd)
  · rw [ha2]
    exact aestronglyMeasurable_bivariateFoxHKernel_vertical (hsep_box ![c₀', d] hc₀' hd)
  · intro σ hσ_mem t
    have hσ_box : -σ ∈ Set.Icc a₀ a₁ := by
      have hu : σ ∈ Set.Icc (-a₁) (-a₀) := Set.uIcc_subset_Icc
        ⟨by linarith [hc₀.2], by linarith [hc₀.1]⟩
        ⟨by linarith [hc₀'.2], by linarith [hc₀'.1]⟩ hσ_mem
      exact ⟨by linarith [hu.2], by linarith [hu.1]⟩
    have hneg : F (fun i ↦ (Function.update a 0 σ i : ℂ) + (t i : ℂ) * Complex.I) =
        bivariateFoxHKernel P (((-σ : ℝ) : ℂ) + Complex.I * ((-t 0 : ℝ) : ℂ))
          ((d : ℂ) + Complex.I * ((-t 1 : ℝ) : ℂ)) := by
      simp only [F, a, Fin.isValue, Function.update_self,
        Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0), Matrix.cons_val_one,
        Matrix.cons_val_fin_one, Complex.ofReal_neg]
      congr 1 <;> ring
    have hbd' := hbd ![-σ, d] hσ_box hd (-t)
    dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Pi.neg_apply] at hbd'
    rw [hneg]
    refine hbd'.trans_eq ?_
    congr 2
    simp [abs_neg]

private lemma bivariateFoxHVertical_ofReal_step_coord1 {P : BivariateFoxHParams}
    {σ₀ θ₀ : Fin 2 → ℝ} (hσ₀ : IsSeparatingDecayContour P σ₀ θ₀)
    {a₀ a₁ b₀ b₁ ε c d₀ d₀' : ℝ} (hε : 0 < ε) (ha : a₀ ≤ a₁) (hb : b₀ ≤ b₁)
    (hc : c ∈ Set.Icc a₀ a₁) (hd₀ : d₀ ∈ Set.Icc b₀ b₁) (hd₀' : d₀' ∈ Set.Icc b₀ b₁)
    (hsep : ∀ u : Fin 2 → ℝ, u 0 ∈ Set.Icc (a₀ - ε) (a₁ + ε) →
      u 1 ∈ Set.Icc (b₀ - ε) (b₁ + ε) → IsSeparatingAbscissa P u)
    {x : Fin 2 → ℝ} (hx : x ∈ posOrthant 2) :
    bivariateFoxHVertical P ![c, d₀] (fun i ↦ (x i : ℂ)) =
      bivariateFoxHVertical P ![c, d₀'] (fun i ↦ (x i : ℂ)) := by
  rw [bivariateFoxHVertical_ofReal_eq_mvMellinInv P ![c, d₀] hx,
    bivariateFoxHVertical_ofReal_eq_mvMellinInv P ![c, d₀'] hx]
  let F : (Fin 2 → ℂ) → ℂ := fun u ↦ bivariateFoxHKernel P (-u 0) (-u 1)
  let a : Fin 2 → ℝ := ![-c, -d₀]
  let η : Fin 2 → ℝ := fun i ↦ θ₀ i / 2
  have hθ₀ : ∀ i : Fin 2, 0 < θ₀ i := (isSeparatingDecayContour_def P σ₀ θ₀).mp hσ₀ |>.2.1
  have hη : ∀ i : Fin 2, 0 < η i ∧ η i < θ₀ i := fun i ↦
    ⟨half_pos (hθ₀ i), half_lt_self (hθ₀ i)⟩
  have hsep_box : ∀ u : Fin 2 → ℝ, u 0 ∈ Set.Icc a₀ a₁ → u 1 ∈ Set.Icc b₀ b₁ →
      IsSeparatingAbscissa P u := fun u h0 h1 ↦
    hsep u ⟨by linarith [h0.1], by linarith [h0.2]⟩ ⟨by linarith [h1.1], by linarith [h1.2]⟩
  obtain ⟨M, _, hbd⟩ := exists_strip_exp_decay_of_compact_box hσ₀ ha hb hsep_box hη
  have ha1 : Function.update a 1 (-d₀) = -![c, d₀] := by
    ext i; fin_cases i <;> simp [a]
  have ha2 : Function.update a 1 (-d₀') = -![c, d₀'] := by
    ext i; fin_cases i <;> simp [a]
  rw [← ha1, ← ha2]
  refine mvMellinInv_coord_shift_of_exp_decay (s := 1) (a := a) (α := -(b₁ + ε))
    (β := -(b₀ - ε)) (c₁ := -d₀) (c₂ := -d₀') (M := M) (η := η) (F := F) (x := x)
    ⟨by linarith [hd₀.2], by linarith [hd₀.1]⟩ ⟨by linarith [hd₀'.2], by linarith [hd₀'.1]⟩
    hx (fun i ↦ (hη i).1) ?_ ?_ ?_ ?_
  · intro t
    let g : ℂ → Fin 2 → ℂ := fun z ↦
      Function.update (fun i ↦ (a i : ℂ) + (t i : ℂ) * Complex.I) 1 z
    have hg_diff : DifferentiableOn ℂ (fun z : ℂ ↦ -g z)
        {z : ℂ | -(b₁ + ε) < z.re ∧ z.re < -(b₀ - ε)} := by
      refine Differentiable.differentiableOn (differentiable_pi.mpr fun i ↦ ?_)
      fin_cases i <;> dsimp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Pi.neg_apply, g]
      · simp only [Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1)]; fun_prop
      · simp only [Function.update_self]; fun_prop
    have hg_mem : ∀ z ∈ {z : ℂ | -(b₁ + ε) < z.re ∧ z.re < -(b₀ - ε)},
        -g z ∈ {s : Fin 2 → ℂ | IsSeparatingAbscissa P fun i ↦ (s i).re} := by
      intro z hz
      have hre : (fun i : Fin 2 ↦ ((-g z) i).re) = ![c, -z.re] := by
        ext i; fin_cases i <;> simp [g, a]
      rw [Set.mem_ofPred_eq, hre]
      exact hsep ![c, -z.re]
        ⟨by dsimp; linarith [hc.1], by dsimp; linarith [hc.2]⟩
        ⟨by dsimp; linarith [hz.2], by dsimp; linarith [hz.1]⟩
    exact ((differentiableOn_bivariateFoxHKernel P).comp hg_diff hg_mem).congr fun _ _ ↦ rfl
  · rw [ha1]
    exact aestronglyMeasurable_bivariateFoxHKernel_vertical (hsep_box ![c, d₀] hc hd₀)
  · rw [ha2]
    exact aestronglyMeasurable_bivariateFoxHKernel_vertical (hsep_box ![c, d₀'] hc hd₀')
  · intro σ hσ_mem t
    have hσ_box : -σ ∈ Set.Icc b₀ b₁ := by
      have hu : σ ∈ Set.Icc (-b₁) (-b₀) := Set.uIcc_subset_Icc
        ⟨by linarith [hd₀.2], by linarith [hd₀.1]⟩
        ⟨by linarith [hd₀'.2], by linarith [hd₀'.1]⟩ hσ_mem
      exact ⟨by linarith [hu.2], by linarith [hu.1]⟩
    have hneg : F (fun i ↦ (Function.update a 1 σ i : ℂ) + (t i : ℂ) * Complex.I) =
        bivariateFoxHKernel P ((c : ℂ) + Complex.I * ((-t 0 : ℝ) : ℂ))
          (((-σ : ℝ) : ℂ) + Complex.I * ((-t 1 : ℝ) : ℂ)) := by
      simp only [F, a, Fin.isValue, Function.update_self,
        Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1), Matrix.cons_val_zero,
        Complex.ofReal_neg]
      congr 1 <;> ring
    have hbd' := hbd ![c, -σ] hc hσ_box (-t)
    dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Pi.neg_apply] at hbd'
    rw [hneg]
    refine hbd'.trans_eq ?_
    congr 2
    simp [abs_neg]

/-- **Contour Independence on the Positive Orthant**: if `P` admits at least one separating
decay contour `(σ₀, θ₀)`, then `bivariateFoxHVertical P σ (fun i ↦ (x i : ℂ))` takes the same
value for all pole-separating abscissae `σ` and all `x ∈ posOrthant 2`. -/
theorem bivariateFoxHVertical_ofReal_eq_of_isSeparatingAbscissa {P : BivariateFoxHParams}
    {σ₀ θ₀ σ₁ σ₂ : Fin 2 → ℝ} (hσ₀ : IsSeparatingDecayContour P σ₀ θ₀)
    (hσ₁ : IsSeparatingAbscissa P σ₁) (hσ₂ : IsSeparatingAbscissa P σ₂)
    {x : Fin 2 → ℝ} (hx : x ∈ posOrthant 2) :
    bivariateFoxHVertical P σ₁ (fun i ↦ (x i : ℂ)) =
      bivariateFoxHVertical P σ₂ (fun i ↦ (x i : ℂ)) := by
  let γ : ℝ → Fin 2 → ℝ := fun t ↦ (1 - t) • σ₁ + t • σ₂
  have hγ_cont : Continuous γ := by
    refine continuous_pi fun i ↦ ?_
    dsimp only [γ, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    fun_prop
  let K : Set (Fin 2 → ℝ) := γ '' Set.Icc (0 : ℝ) 1
  have hK_comp : IsCompact K := isCompact_Icc.image hγ_cont
  have hK_sub : K ⊆ {σ : Fin 2 → ℝ | IsSeparatingAbscissa P σ} := by
    rintro _ ⟨t, ht, rfl⟩
    exact (convex_isSeparatingAbscissa P) hσ₁ hσ₂ (sub_nonneg.mpr ht.2) ht.1 (by ring)
  obtain ⟨δ, hδ, hthick⟩ :=
    hK_comp.exists_thickening_subset_open (isOpen_isSeparatingAbscissa P) hK_sub
  let D : ℝ := max |σ₂ 0 - σ₁ 0| |σ₂ 1 - σ₁ 1|
  obtain ⟨N, hN_gt⟩ := exists_nat_gt (4 * D / δ)
  let n : ℕ := max N 1
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hstep : D / (n : ℝ) < δ / 4 := by
    have hn_ge : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast le_max_left N 1
    have h1 : 4 * D / δ < (n : ℝ) := lt_of_lt_of_le hN_gt hn_ge
    rw [div_lt_iff₀ hn_pos]
    calc D = (4 * D / δ) * (δ / 4) := by field_simp
      _ < (n : ℝ) * (δ / 4) := mul_lt_mul_of_pos_right h1 (by positivity)
      _ = (δ / 4) * (n : ℝ) := by ring
  have hc_step : ∀ k : ℕ, k < n →
      bivariateFoxHVertical P (γ ((k : ℝ) / n)) (fun i ↦ (x i : ℂ)) =
        bivariateFoxHVertical P (γ (((k + 1 : ℕ) : ℝ) / n)) (fun i ↦ (x i : ℂ)) := by
    intro k hk
    let t₀ : ℝ := (k : ℝ) / n
    let t₁ : ℝ := ((k + 1 : ℕ) : ℝ) / n
    have ht₀ : t₀ ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨by positivity, div_le_one_of_le₀ (by exact_mod_cast hk.le) hn_pos.le⟩
    have hc₀_mem : γ t₀ ∈ K := ⟨t₀, ht₀, rfl⟩
    have hdiff_le : ∀ i : Fin 2, |γ t₁ i - γ t₀ i| < δ / 4 := fun i ↦ by
      have hid : γ t₁ i - γ t₀ i = (σ₂ i - σ₁ i) / n := by
        simp only [γ, t₀, t₁, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Nat.cast_add, Nat.cast_one]
        ring
      rw [hid, abs_div, abs_of_pos hn_pos]
      refine lt_of_le_of_lt ?_ hstep
      refine div_le_div_of_nonneg_right ?_ hn_pos.le
      fin_cases i
      · exact le_max_left _ _
      · exact le_max_right _ _
    let ε : ℝ := δ / 4
    have hε : 0 < ε := by dsimp [ε]; positivity
    let a₀ : ℝ := min (γ t₀ 0) (γ t₁ 0)
    let a₁ : ℝ := max (γ t₀ 0) (γ t₁ 0)
    let b₀ : ℝ := min (γ t₀ 1) (γ t₁ 1)
    let b₁ : ℝ := max (γ t₀ 1) (γ t₁ 1)
    have hsep_enlarged : ∀ u : Fin 2 → ℝ, u 0 ∈ Set.Icc (a₀ - ε) (a₁ + ε) →
        u 1 ∈ Set.Icc (b₀ - ε) (b₁ + ε) → IsSeparatingAbscissa P u := by
      intro u hu0 hu1
      apply hthick
      rw [Metric.mem_thickening_iff]
      refine ⟨γ t₀, hc₀_mem, ?_⟩
      rw [dist_pi_lt_iff hδ]
      intro i
      fin_cases i
      · dsimp only [Fin.zero_eta, Fin.isValue, ε] at hu0 ⊢
        rw [Real.dist_eq, abs_lt]
        have hd0 := abs_lt.mp (hdiff_le 0)
        have ha0_ge : γ t₀ 0 - δ / 4 < a₀ := lt_min (by linarith) (by linarith)
        have ha1_le : a₁ < γ t₀ 0 + δ / 4 := max_lt (by linarith) (by linarith)
        constructor <;> linarith [hu0.1, hu0.2]
      · dsimp only [Fin.mk_one, Fin.isValue, ε] at hu1 ⊢
        rw [Real.dist_eq, abs_lt]
        have hd1 := abs_lt.mp (hdiff_le 1)
        have hb0_ge : γ t₀ 1 - δ / 4 < b₀ := lt_min (by linarith) (by linarith)
        have hb1_le : b₁ < γ t₀ 1 + δ / 4 := max_lt (by linarith) (by linarith)
        constructor <;> linarith [hu1.1, hu1.2]
    have hstep0 := bivariateFoxHVertical_ofReal_step_coord0 hσ₀ hε
      min_le_max min_le_max ⟨min_le_left _ _, le_max_left _ _⟩
      ⟨min_le_right _ _, le_max_right _ _⟩ ⟨min_le_left _ _, le_max_left _ _⟩
      hsep_enlarged hx
    have hstep1 := bivariateFoxHVertical_ofReal_step_coord1 hσ₀ hε
      min_le_max min_le_max ⟨min_le_right _ _, le_max_right _ _⟩
      ⟨min_le_left _ _, le_max_left _ _⟩ ⟨min_le_right _ _, le_max_right _ _⟩
      hsep_enlarged hx
    have heq₀ : ![γ t₀ 0, γ t₀ 1] = γ t₀ := by ext i; fin_cases i <;> rfl
    have heq₁ : ![γ t₁ 0, γ t₁ 1] = γ t₁ := by ext i; fin_cases i <;> rfl
    rw [← heq₀, ← heq₁]
    exact hstep0.trans hstep1
  have hchain : ∀ m : ℕ, m ≤ n →
      bivariateFoxHVertical P (γ 0) (fun i ↦ (x i : ℂ)) =
        bivariateFoxHVertical P (γ ((m : ℝ) / n)) (fun i ↦ (x i : ℂ)) := by
    intro m hm
    induction m with
    | zero => simp
    | succ k ih =>
      exact (ih (Nat.le_of_succ_le hm)).trans (hc_step k (Nat.lt_of_succ_le hm))
  have h0_eq : γ 0 = σ₁ := by
    ext i; simp [γ]
  have h1_eq : γ ((n : ℝ) / n) = σ₂ := by
    ext i; simp [γ, div_self hn_pos.ne']
  rw [← h0_eq, ← h1_eq]
  exact hchain n le_rfl

/-- **Polysectorial Complex Analyticity of `bivariateFoxHVertical`**: whenever `P` admits at least
one separating decay contour `(σ₀, θ₀)` and `σ` is pole-separating, `bivariateFoxHVertical P σ` is
jointly complex-analytic (`AnalyticOnNhd ℂ`) on `{z : Fin 2 → ℂ | ∀ i, z i ∈ Complex.slitPlane ∧
|(z i).arg| < θ₀ i}`. -/
theorem analyticOnNhd_bivariateFoxHVertical_slitPlane {P : BivariateFoxHParams}
    {σ₀ θ₀ σ : Fin 2 → ℝ} (hσ₀ : IsSeparatingDecayContour P σ₀ θ₀)
    (hσ : IsSeparatingAbscissa P σ) :
    AnalyticOnNhd ℂ (bivariateFoxHVertical P σ)
      {z : Fin 2 → ℂ | ∀ i, z i ∈ Complex.slitPlane ∧ |(z i).arg| < θ₀ i} := by
  have heq : bivariateFoxHVertical P σ =
      holomorphicMvMellinInv (-σ) (fun u ↦ bivariateFoxHKernel P (-u 0) (-u 1)) := by
    ext z; exact bivariateFoxHVertical_apply P σ z
  rw [heq]
  refine analyticOnNhd_holomorphicMvMellinInv_slitPlane_of_exp_decay
    (a := -σ) (θ := θ₀) (F := fun u ↦ bivariateFoxHKernel P (-u 0) (-u 1)) ?_ ?_
  · simpa only [Pi.neg_apply] using aestronglyMeasurable_bivariateFoxHKernel_vertical hσ
  · intro η hη
    obtain ⟨M, _, hbd⟩ := exists_vertical_exp_decay_of_isSeparatingAbscissa hσ₀ hσ hη
    exact ⟨M, fun t ↦ by simpa only [Pi.neg_apply] using hbd t⟩

private lemma isPreconnected_slitSector {θ : ℝ} (hθ : 0 < θ) :
    IsPreconnected {w : ℂ | w ∈ Complex.slitPlane ∧ |w.arg| < θ} := by
  let S : Set ℂ := {w : ℂ | w ∈ Complex.slitPlane ∧ |w.arg| < θ}
  have h1 : (1 : ℂ) ∈ S := ⟨Complex.one_mem_slitPlane, by simp [hθ]⟩
  have hpc : IsPathConnected S := by
    refine ⟨1, h1, fun w hw ↦ ?_⟩
    have hw_slit : w ∈ Complex.slitPlane := hw.1
    have hw_ne : w ≠ 0 := Complex.slitPlane_ne_zero hw_slit
    have hw_norm_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw_ne
    have hw_arg_lt : |w.arg| < Real.pi := by
      have h1' := Complex.neg_pi_lt_arg w
      have h2' := (Complex.arg_le_pi w).lt_of_ne (Complex.mem_slitPlane_iff_arg.mp hw_slit).1
      exact abs_lt.mpr ⟨h1', h2'⟩
    let γ : ℝ → ℂ := fun t ↦
      ((1 - t + t * ‖w‖ : ℝ) : ℂ) *
        (Real.cos (t * w.arg) + Real.sin (t * w.arg) * Complex.I)
    refine JoinedIn.ofLine (f := γ) ?_ ?_ ?_ ?_
    · refine Continuous.continuousOn ?_
      fun_prop
    · simp [γ]
    · simp only [γ, sub_self, zero_add, one_mul]
      rw [Complex.ofReal_cos, Complex.ofReal_sin, ← Complex.exp_mul_I]
      exact Complex.norm_mul_exp_arg_mul_I w
    · rintro _ ⟨t, ht, rfl⟩
      have hr_pos : 0 < 1 - t + t * ‖w‖ := by
        rcases eq_or_lt_of_le ht.1 with rfl | ht0
        · norm_num
        · exact add_pos_of_nonneg_of_pos (sub_nonneg.mpr ht.2) (mul_pos ht0 hw_norm_pos)
      have harg_abs : |t * w.arg| ≤ |w.arg| := by
        rw [abs_mul, abs_of_nonneg ht.1]
        exact mul_le_of_le_one_left (abs_nonneg _) ht.2
      have harg_pi : t * w.arg ∈ Set.Ioc (-Real.pi) Real.pi := by
        have hlt := abs_lt.mp (harg_abs.trans_lt hw_arg_lt)
        exact ⟨hlt.1, hlt.2.le⟩
      have harg_lt_pi : t * w.arg < Real.pi := (abs_lt.mp (harg_abs.trans_lt hw_arg_lt)).2
      have hunit : (Real.cos (t * w.arg) + Real.sin (t * w.arg) * Complex.I) =
          Complex.exp ((t * w.arg : ℝ) * Complex.I) := by
        rw [Complex.exp_mul_I]; simp
      have hγ_ne : γ t ≠ 0 := by
        dsimp only [γ]
        rw [hunit]
        exact mul_ne_zero (Complex.ofReal_ne_zero.mpr hr_pos.ne') (Complex.exp_ne_zero _)
      have hγ_arg : (γ t).arg = t * w.arg := by
        dsimp only [γ]
        rw [Complex.arg_real_mul _ hr_pos, Complex.ofReal_cos, Complex.ofReal_sin,
          Complex.arg_cos_add_sin_mul_I harg_pi]
      refine ⟨Complex.mem_slitPlane_iff_arg.mpr ⟨?_, hγ_ne⟩, ?_⟩
      · rw [hγ_arg]; exact harg_lt_pi.ne
      · rw [hγ_arg]; exact harg_abs.trans_lt hw.2
  exact hpc.isConnected.isPreconnected

private lemma isOpen_slitSector (B : ℝ) :
    IsOpen {w : ℂ | w ∈ Complex.slitPlane ∧ |w.arg| < B} := by
  rw [Metric.isOpen_iff]
  rintro w₀ ⟨hw₀_s, hw₀_a⟩
  have hev_s : ∀ᶠ w : ℂ in 𝓝 w₀, w ∈ Complex.slitPlane :=
    Filter.eventually_mem_set.mpr (Complex.isOpen_slitPlane.mem_nhds hw₀_s)
  exact Metric.mem_nhds_iff.mp
    (hev_s.and ((Complex.continuousAt_arg hw₀_s).abs.eventually (Iio_mem_nhds hw₀_a)))

private lemma isOpen_slitPolysector2 (θ : Fin 2 → ℝ) :
    IsOpen {z : Fin 2 → ℂ | ∀ i, z i ∈ Complex.slitPlane ∧ |(z i).arg| < θ i} := by
  have heq : {z : Fin 2 → ℂ | ∀ i, z i ∈ Complex.slitPlane ∧ |(z i).arg| < θ i} =
      Set.univ.pi fun i ↦ {w : ℂ | w ∈ Complex.slitPlane ∧ |w.arg| < θ i} := by ext z; simp
  rw [heq]; exact isOpen_set_pi Set.finite_univ fun i _ ↦ isOpen_slitSector (θ i)

private lemma frequently_ofReal_Ioi_at_one :
    ∃ᶠ w : ℂ in 𝓝[≠] (1 : ℂ), w ∈ (fun r : ℝ ↦ (r : ℂ)) '' Set.Ioi (0 : ℝ) := by
  rw [Filter.frequently_iff]
  intro U hU
  rw [Metric.mem_nhdsWithin_iff] at hU
  obtain ⟨ε, hε, hball⟩ := hU
  let r : ℝ := 1 + min (ε / 2) (1 / 2)
  have hr_pos : 0 < r := by positivity
  have hr_ne : (r : ℂ) ≠ 1 := by
    intro h
    have hre := congrArg Complex.re h
    simp only [Complex.ofReal_re, Complex.one_re, r] at hre
    have hmin : 0 < min (ε / 2) (1 / 2) := lt_min (half_pos hε) one_half_pos
    linarith
  have hr_ball : (r : ℂ) ∈ Metric.ball (1 : ℂ) ε := by
    rw [Metric.mem_ball, Complex.dist_eq,
      show (r : ℂ) - 1 = ((min (ε / 2) (1 / 2) : ℝ) : ℂ) by push_cast [r]; ring,
      Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    exact (min_le_left _ _).trans_lt (half_lt_self hε)
  exact ⟨(r : ℂ), hball ⟨hr_ball, hr_ne⟩, ⟨r, hr_pos, rfl⟩⟩

private lemma analyticOnNhd_update_slice {f : (Fin 2 → ℂ) → ℂ} {U : Set (Fin 2 → ℂ)}
    (hf : AnalyticOnNhd ℂ f U) (z₀ : Fin 2 → ℂ) (k : Fin 2) {V : Set ℂ}
    (hV : ∀ w ∈ V, Function.update z₀ k w ∈ U) :
    AnalyticOnNhd ℂ (fun w : ℂ ↦ f (Function.update z₀ k w)) V := by
  intro w hw
  let L : ℂ →L[ℂ] (Fin 2 → ℂ) :=
    ContinuousLinearMap.pi fun i ↦ if i = k then ContinuousLinearMap.id ℂ ℂ else 0
  have hupd_eq : (fun ζ : ℂ ↦ Function.update z₀ k ζ) =
      fun ζ ↦ Function.update z₀ k w + L (ζ - w) := by
    ext ζ i
    by_cases hi : i = k
    · subst hi; simp [L]
    · simp [L, hi]
  have hana_map : AnalyticAt ℂ (fun ζ : ℂ ↦ Function.update z₀ k ζ) w := by
    rw [hupd_eq]
    have hsub : AnalyticAt ℂ (fun ζ : ℂ ↦ ζ - w) w := analyticAt_id.sub analyticAt_const
    have hL : AnalyticAt ℂ (fun ζ : ℂ ↦ L (ζ - w)) w :=
      AnalyticAt.comp (g := ⇑L) (f := fun ζ : ℂ ↦ ζ - w) (L.analyticAt (w - w)) hsub
    exact analyticAt_const.add hL
  exact (hf (Function.update z₀ k w) (hV w hw)).comp hana_map

private lemma eqOn_slitSector_of_eqOn_posOrthant {f g : (Fin 2 → ℂ) → ℂ} {θ : Fin 2 → ℝ}
    (hθ : ∀ i : Fin 2, 0 < θ i)
    (hf : AnalyticOnNhd ℂ f {w : Fin 2 → ℂ | ∀ i, w i ∈ Complex.slitPlane ∧ |(w i).arg| < θ i})
    (hg : AnalyticOnNhd ℂ g {w : Fin 2 → ℂ | ∀ i, w i ∈ Complex.slitPlane ∧ |(w i).arg| < θ i})
    (hpos : ∀ x : Fin 2 → ℝ, x ∈ posOrthant 2 → f (fun i ↦ (x i : ℂ)) = g (fun i ↦ (x i : ℂ)))
    {z : Fin 2 → ℂ} (hz : ∀ i : Fin 2, z i ∈ Complex.slitPlane ∧ |(z i).arg| < θ i) :
    f z = g z := by
  let U : Set (Fin 2 → ℂ) := {w : Fin 2 → ℂ | ∀ i, w i ∈ Complex.slitPlane ∧ |(w i).arg| < θ i}
  let S₀ : Set ℂ := {w : ℂ | w ∈ Complex.slitPlane ∧ |w.arg| < θ 0}
  let S₁ : Set ℂ := {w : ℂ | w ∈ Complex.slitPlane ∧ |w.arg| < θ 1}
  have h1_S₀ : (1 : ℂ) ∈ S₀ := ⟨Complex.one_mem_slitPlane, by simp [hθ 0]⟩
  have h1_S₁ : (1 : ℂ) ∈ S₁ := ⟨Complex.one_mem_slitPlane, by simp [hθ 1]⟩
  have h_pos_real : ∀ (r₁ : ℝ), 0 < r₁ → ∀ w₀ ∈ S₀, f ![w₀, (r₁ : ℂ)] = g ![w₀, (r₁ : ℂ)] := by
    intro r₁ hr₁ w₀ hw₀
    let base : Fin 2 → ℂ := ![1, (r₁ : ℂ)]
    have hV : ∀ w ∈ S₀, Function.update base 0 w ∈ U := by
      intro w hw i
      fin_cases i
      · exact hw
      · refine ⟨Complex.ofReal_mem_slitPlane.mpr hr₁, ?_⟩
        simp [base, Complex.arg_ofReal_of_nonneg hr₁.le, hθ 1]
    have hg1 := analyticOnNhd_update_slice hf base 0 hV
    have hg2 := analyticOnNhd_update_slice hg base 0 hV
    have hfreq : ∃ᶠ w in 𝓝[≠] (1 : ℂ),
        f (Function.update base 0 w) = g (Function.update base 0 w) := by
      refine frequently_ofReal_Ioi_at_one.mono ?_
      rintro w ⟨r₀, hr₀, rfl⟩
      have hx : ![r₀, r₁] ∈ posOrthant 2 := by
        rw [mem_posOrthant]
        intro i; fin_cases i <;> assumption
      have hupd : Function.update base 0 (r₀ : ℂ) = fun i ↦ ((![r₀, r₁] i : ℝ) : ℂ) := by
        ext i; fin_cases i <;> simp [base]
      rw [hupd]
      exact hpos ![r₀, r₁] hx
    have hEq := hg1.eqOn_of_preconnected_of_frequently_eq hg2
      (isPreconnected_slitSector (hθ 0)) h1_S₀ hfreq hw₀
    have hupd₀ : Function.update base 0 w₀ = ![w₀, (r₁ : ℂ)] := by
      ext i; fin_cases i <;> simp [base]
    simpa only [hupd₀] using hEq
  let base' : Fin 2 → ℂ := ![z 0, 1]
  have hV' : ∀ w ∈ S₁, Function.update base' 1 w ∈ U := by
    intro w hw i
    fin_cases i
    · exact hz 0
    · exact hw
  have hg1' := analyticOnNhd_update_slice hf base' 1 hV'
  have hg2' := analyticOnNhd_update_slice hg base' 1 hV'
  have hfreq' : ∃ᶠ w in 𝓝[≠] (1 : ℂ),
      f (Function.update base' 1 w) = g (Function.update base' 1 w) := by
    refine frequently_ofReal_Ioi_at_one.mono ?_
    rintro w ⟨r₁, hr₁, rfl⟩
    have hupd : Function.update base' 1 (r₁ : ℂ) = ![z 0, (r₁ : ℂ)] := by
      ext i; fin_cases i <;> simp [base']
    rw [hupd]
    exact h_pos_real r₁ hr₁ (z 0) (hz 0)
  have hEq' := hg1'.eqOn_of_preconnected_of_frequently_eq hg2'
    (isPreconnected_slitSector (hθ 1)) h1_S₁ hfreq' (hz 1)
  have hupd_z : Function.update base' 1 (z 1) = z := by
    ext i; fin_cases i <;> simp [base']
  simpa only [hupd_z] using hEq'

/-- **Polysectorial Contour Independence**: if `P` admits at least one separating decay contour
`(σ₀, θ₀)`, then `bivariateFoxHVertical P σ₁ z = bivariateFoxHVertical P σ₂ z` for all
pole-separating abscissae `σ₁, σ₂` and all `z` in the slit polysector
`{z : Fin 2 → ℂ | ∀ i, z i ∈ Complex.slitPlane ∧ |(z i).arg| < θ₀ i}`. -/
theorem bivariateFoxHVertical_eq_of_isSeparatingAbscissa {P : BivariateFoxHParams}
    {σ₀ θ₀ σ₁ σ₂ : Fin 2 → ℝ} (hσ₀ : IsSeparatingDecayContour P σ₀ θ₀)
    (hσ₁ : IsSeparatingAbscissa P σ₁) (hσ₂ : IsSeparatingAbscissa P σ₂)
    {z : Fin 2 → ℂ} (hz : ∀ i : Fin 2, z i ∈ Complex.slitPlane ∧ |(z i).arg| < θ₀ i) :
    bivariateFoxHVertical P σ₁ z = bivariateFoxHVertical P σ₂ z :=
  eqOn_slitSector_of_eqOn_posOrthant
    ((isSeparatingDecayContour_def P σ₀ θ₀).mp hσ₀).2.1
    (analyticOnNhd_bivariateFoxHVertical_slitPlane hσ₀ hσ₁)
    (analyticOnNhd_bivariateFoxHVertical_slitPlane hσ₀ hσ₂)
    (fun _ hx ↦ bivariateFoxHVertical_ofReal_eq_of_isSeparatingAbscissa hσ₀ hσ₁ hσ₂ hx) hz

/-- Evaluates the canonical `bivariateFoxH P z` along any pole-separating abscissa `σ` whenever `P`
admits at least one separating decay contour `(σ₀, θ₀)` and `z` lies in the slit polysector. -/
theorem bivariateFoxH_eq_vertical {P : BivariateFoxHParams} {σ₀ θ₀ σ : Fin 2 → ℝ}
    (hσ₀ : IsSeparatingDecayContour P σ₀ θ₀) (hσ : IsSeparatingAbscissa P σ)
    {z : Fin 2 → ℂ} (hz : ∀ i : Fin 2, z i ∈ Complex.slitPlane ∧ |(z i).arg| < θ₀ i) :
    bivariateFoxH P z = bivariateFoxHVertical P σ z := by
  classical
  have hex : ∃ σ', ∃ θ', IsSeparatingDecayContour P σ' θ' := ⟨σ₀, θ₀, hσ₀⟩
  let σc : Fin 2 → ℝ := Classical.epsilon (fun σ' ↦ ∃ θ', IsSeparatingDecayContour P σ' θ')
  have hσc_ex : ∃ θ', IsSeparatingDecayContour P σc θ' := Classical.epsilon_spec hex
  obtain ⟨θc, hσc_decay⟩ := hσc_ex
  have hσc : IsSeparatingAbscissa P σc :=
    ((isSeparatingDecayContour_def P σc θc).mp hσc_decay).1
  rw [bivariateFoxH_def]
  dsimp only
  split_ifs with hif
  · exact bivariateFoxHVertical_eq_of_isSeparatingAbscissa hσ₀ hσc hσ hz
  · exact absurd ⟨θc, hσc_decay⟩ hif

/-- Positive-orthant specialization of `bivariateFoxH_eq_vertical`. -/
theorem bivariateFoxH_ofReal_eq_vertical {P : BivariateFoxHParams} {σ₀ θ₀ σ : Fin 2 → ℝ}
    (hσ₀ : IsSeparatingDecayContour P σ₀ θ₀) (hσ : IsSeparatingAbscissa P σ)
    {x : Fin 2 → ℝ} (hx : x ∈ posOrthant 2) :
    bivariateFoxH P (fun i ↦ (x i : ℂ)) = bivariateFoxHVertical P σ (fun i ↦ (x i : ℂ)) := by
  have hθ₀ : ∀ i : Fin 2, 0 < θ₀ i := (isSeparatingDecayContour_def P σ₀ θ₀).mp hσ₀ |>.2.1
  refine bivariateFoxH_eq_vertical hσ₀ hσ fun i ↦ ?_
  have hxi : 0 < x i := mem_posOrthant.mp hx i
  exact ⟨Complex.ofReal_mem_slitPlane.mpr hxi,
    by rw [Complex.arg_ofReal_of_nonneg hxi.le, abs_zero]; exact hθ₀ i⟩

/-- **Slit-Polysector Analyticity of `bivariateFoxH`**: given a separating decay contour `(σ₀, θ₀)`,
`bivariateFoxH P` is jointly complex-analytic on
`{z : Fin 2 → ℂ | ∀ i, z i ∈ Complex.slitPlane ∧ |(z i).arg| < θ₀ i}`. -/
theorem analyticOnNhd_bivariateFoxH_slitPlane {P : BivariateFoxHParams}
    {σ₀ θ₀ : Fin 2 → ℝ} (hσ₀ : IsSeparatingDecayContour P σ₀ θ₀) :
    AnalyticOnNhd ℂ (bivariateFoxH P)
      {z : Fin 2 → ℂ | ∀ i, z i ∈ Complex.slitPlane ∧ |(z i).arg| < θ₀ i} := by
  have hσ₀_sep : IsSeparatingAbscissa P σ₀ :=
    ((isSeparatingDecayContour_def P σ₀ θ₀).mp hσ₀).1
  exact (analyticOnNhd_bivariateFoxHVertical_slitPlane hσ₀ hσ₀_sep).congr
    (isOpen_slitPolysector2 θ₀) fun _ hz ↦ (bivariateFoxH_eq_vertical hσ₀ hσ₀_sep hz).symm

/-- **Polysectorial Complex Analyticity of `bivariateFoxH`**: when `θ₀ i ≤ Real.pi`,
`bivariateFoxH P` is jointly complex-analytic on
`{z : Fin 2 → ℂ | ∀ i, z i ≠ 0 ∧ |(z i).arg| < θ₀ i}`. -/
theorem analyticOnNhd_bivariateFoxH {P : BivariateFoxHParams}
    {σ₀ θ₀ : Fin 2 → ℝ} (hσ₀ : IsSeparatingDecayContour P σ₀ θ₀)
    (hθ_le : ∀ i : Fin 2, θ₀ i ≤ Real.pi) :
    AnalyticOnNhd ℂ (bivariateFoxH P)
      {z : Fin 2 → ℂ | ∀ i, z i ≠ 0 ∧ |(z i).arg| < θ₀ i} := by
  refine (analyticOnNhd_bivariateFoxH_slitPlane hσ₀).mono fun z hz i ↦ ?_
  obtain ⟨hzi0, hzi_arg⟩ := hz i
  exact ⟨Complex.mem_slitPlane_iff_arg.mpr
    ⟨((le_abs_self (z i).arg).trans_lt (hzi_arg.trans_le (hθ_le i))).ne, hzi0⟩, hzi_arg⟩

/-- **Polysectorial Complex Differentiability of `bivariateFoxH`** when `θ₀ i ≤ Real.pi`. -/
theorem differentiableOn_bivariateFoxH {P : BivariateFoxHParams}
    {σ₀ θ₀ : Fin 2 → ℝ} (hσ₀ : IsSeparatingDecayContour P σ₀ θ₀)
    (hθ_le : ∀ i : Fin 2, θ₀ i ≤ Real.pi) :
    DifferentiableOn ℂ (bivariateFoxH P)
      {z : Fin 2 → ℂ | ∀ i, z i ≠ 0 ∧ |(z i).arg| < θ₀ i} :=
  (analyticOnNhd_bivariateFoxH hσ₀ hθ_le).differentiableOn

/-- **Real Analyticity of `bivariateFoxH` on `(0, ∞)^2`**: whenever `P` admits a separating decay
contour, `x ↦ bivariateFoxH P (fun i ↦ (x i : ℂ))` is jointly real-analytic on `posOrthant 2`. -/
theorem analyticOnNhd_real_bivariateFoxH {P : BivariateFoxHParams}
    {σ₀ θ₀ : Fin 2 → ℝ} (hσ₀ : IsSeparatingDecayContour P σ₀ θ₀) :
    AnalyticOnNhd ℝ (fun x : Fin 2 → ℝ ↦ bivariateFoxH P (fun i ↦ (x i : ℂ)))
      (posOrthant 2) := by
  have hθ₀ : ∀ i : Fin 2, 0 < θ₀ i := ((isSeparatingDecayContour_def P σ₀ θ₀).mp hσ₀).2.1
  let ι : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℂ) :=
    ContinuousLinearMap.pi fun i ↦ Complex.ofRealCLM.comp (ContinuousLinearMap.proj i)
  have hhol := analyticOnNhd_bivariateFoxH_slitPlane hσ₀
  intro x hx
  have hιx : ι x ∈ {z : Fin 2 → ℂ | ∀ i, z i ∈ Complex.slitPlane ∧ |(z i).arg| < θ₀ i} :=
    fun i ↦ by
      have hxi : 0 < x i := mem_posOrthant.mp hx i
      refine ⟨Complex.ofReal_mem_slitPlane.mpr hxi, ?_⟩
      dsimp only [ι, ContinuousLinearMap.pi_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.proj_apply, Complex.ofRealCLM_apply]
      rw [Complex.arg_ofReal_of_nonneg hxi.le, abs_zero]
      exact hθ₀ i
  exact (hhol (ι x) hιx).restrictScalars (𝕜 := ℝ) |>.comp (ι.analyticAt x)

end ContourAndAnalytic

/-! ### 2. Multivariate Mellin Inversion Bridges -/

section MellinBridges

/-- Vertical integrability of the reflected kernel `u ↦ bivariateFoxHKernel P (-u 0) (-u 1)`
along `Re(u) = -σ` for every pole-separating abscissa `σ` whenever `P` admits a separating decay
contour. -/
theorem mvVerticalIntegrable_bivariateFoxHKernel {P : BivariateFoxHParams}
    {σ₀ θ₀ σ : Fin 2 → ℝ} (hσ₀ : IsSeparatingDecayContour P σ₀ θ₀)
    (hσ : IsSeparatingAbscissa P σ) :
    MvVerticalIntegrable (fun u : Fin 2 → ℂ ↦ bivariateFoxHKernel P (-u 0) (-u 1)) (-σ) := by
  have hθ₀ : ∀ i : Fin 2, 0 < θ₀ i := ((isSeparatingDecayContour_def P σ₀ θ₀).mp hσ₀).2.1
  refine mvVerticalIntegrable_of_exp_decay (θ := θ₀) hθ₀
    (aestronglyMeasurable_bivariateFoxHKernel_vertical hσ) ?_
  intro η hη
  obtain ⟨M, _, hbd⟩ := exists_vertical_exp_decay_of_isSeparatingAbscissa hσ₀ hσ hη
  exact ⟨M, hbd⟩

/-- **Multivariate Mellin Inversion Evaluation for `bivariateFoxH`**: if `f : (Fin 2 → ℝ) → ℂ` is
multivariate Mellin-convergent along `-σ`, its multivariate Mellin transform matches
`bivariateFoxHKernel P (σ - I * t)` along `Re(u) = -σ`, and `f` is continuous at `x ∈ (0, ∞)^2`,
then `bivariateFoxH P (x₀, x₁) = f x`. -/
theorem bivariateFoxH_eq_of_mvMellin {P : BivariateFoxHParams} {σ₀ θ₀ σ : Fin 2 → ℝ}
    (hσ₀ : IsSeparatingDecayContour P σ₀ θ₀) (hσ : IsSeparatingAbscissa P σ)
    {f : (Fin 2 → ℝ) → ℂ} (hf_conv : MvMellinConvergent f (fun i ↦ (-σ i : ℂ)))
    (hf_eq : ∀ t : Fin 2 → ℝ,
      mvMellin f (fun i ↦ (-σ i : ℂ) + (t i : ℂ) * Complex.I) =
        bivariateFoxHKernel P ((σ 0 : ℂ) - (t 0 : ℂ) * Complex.I)
          ((σ 1 : ℂ) - (t 1 : ℂ) * Complex.I))
    {x : Fin 2 → ℝ} (hx : x ∈ posOrthant 2) (hfx : ContinuousAt f x) :
    bivariateFoxH P (fun i ↦ (x i : ℂ)) = f x := by
  let F : (Fin 2 → ℂ) → ℂ := fun u ↦ bivariateFoxHKernel P (-u 0) (-u 1)
  have hvi_F : MvVerticalIntegrable F (-σ) :=
    mvVerticalIntegrable_bivariateFoxHKernel hσ₀ hσ
  have hline : (fun t : Fin 2 → ℝ ↦
        mvMellin f (fun i ↦ ((-σ : Fin 2 → ℝ) i : ℂ) + (t i : ℂ) * Complex.I)) =
      (fun t : Fin 2 → ℝ ↦
        F (fun i ↦ ((-σ : Fin 2 → ℝ) i : ℂ) + (t i : ℂ) * Complex.I)) := by
    ext t
    simp only [Pi.neg_apply, ofReal_neg, F]
    rw [hf_eq t]
    congr 1 <;> ring
  have hvi_f : MvVerticalIntegrable (mvMellin f) (-σ) := by
    rw [mvVerticalIntegrable_iff]
    rw [mvVerticalIntegrable_iff] at hvi_F
    exact hline ▸ hvi_F
  have hinv_eq : mvMellinInv (-σ) F x = mvMellinInv (-σ) (mvMellin f) x := by
    rw [mvMellinInv_apply, mvMellinInv_apply]
    congr 1
    refine integral_congr_ae (.of_forall fun t ↦ ?_)
    have hpt := congrFun hline t
    dsimp only at hpt ⊢
    rw [hpt]
  have hfx_inv := mvMellinInv_mvMellin_eq (-σ) f hx
    (by simpa only [Pi.neg_apply, ofReal_neg] using hf_conv) hvi_f hfx
  rw [bivariateFoxH_ofReal_eq_vertical hσ₀ hσ hx,
    bivariateFoxHVertical_ofReal_eq_mvMellinInv P σ hx]
  exact hinv_eq.trans hfx_inv

/-- **Multivariate Mellin Transform Transfer for `bivariateFoxH`**: if a continuous function `f` on
`posOrthant 2` has `HasMvMellin f u (bivariateFoxHKernel P (-u 0) (-u 1))` along the vertical
slice `Re(u) = -σ`, then `x ↦ bivariateFoxH P (fun i ↦ (x i : ℂ))` agrees with `f` on
`posOrthant 2` and satisfies the exact same `HasMvMellin` identity. -/
theorem hasMvMellin_bivariateFoxH_of_hasMvMellin {P : BivariateFoxHParams}
    {σ₀ θ₀ σ : Fin 2 → ℝ} (hσ₀ : IsSeparatingDecayContour P σ₀ θ₀)
    (hσ : IsSeparatingAbscissa P σ) {f : (Fin 2 → ℝ) → ℂ}
    (hf_cont : ContinuousOn f (posOrthant 2))
    (hf_has : ∀ u : Fin 2 → ℂ, (∀ i : Fin 2, (u i).re = -σ i) →
      HasMvMellin f u (bivariateFoxHKernel P (-u 0) (-u 1))) :
    ∀ u : Fin 2 → ℂ, (∀ i : Fin 2, (u i).re = -σ i) →
      HasMvMellin (fun x : Fin 2 → ℝ ↦ bivariateFoxH P (fun i ↦ (x i : ℂ))) u
        (bivariateFoxHKernel P (-u 0) (-u 1)) := by
  have hf_conv : MvMellinConvergent f (fun i ↦ (-σ i : ℂ)) :=
    (hasMvMellin_iff.mp (hf_has (fun i ↦ (-σ i : ℂ)) fun i ↦ by simp)).1
  have hf_eq : ∀ t : Fin 2 → ℝ,
      mvMellin f (fun i ↦ (-σ i : ℂ) + (t i : ℂ) * Complex.I) =
        bivariateFoxHKernel P ((σ 0 : ℂ) - (t 0 : ℂ) * Complex.I)
          ((σ 1 : ℂ) - (t 1 : ℂ) * Complex.I) := by
    intro t
    have hval :=
      (hasMvMellin_iff.mp (hf_has (fun i ↦ (-σ i : ℂ) + (t i : ℂ) * Complex.I) fun i ↦ by simp)).2
    refine hval.trans ?_
    congr 1 <;> ring
  have hagree : EqOn (fun x : Fin 2 → ℝ ↦ bivariateFoxH P (fun i ↦ (x i : ℂ))) f
      (posOrthant 2) := fun x hx ↦
    bivariateFoxH_eq_of_mvMellin hσ₀ hσ hf_conv hf_eq hx
      (hf_cont.continuousAt ((isOpen_posOrthant 2).mem_nhds hx))
  intro u hu
  obtain ⟨hconv, hval⟩ := hasMvMellin_iff.mp (hf_has u hu)
  rw [hasMvMellin_iff]
  refine ⟨?_, ?_⟩
  · rw [mvMellinConvergent_iff] at hconv ⊢
    exact hconv.congr_fun
      (fun x hx ↦ by
        have hx_eq : bivariateFoxH P (fun i ↦ (x i : ℂ)) = f x := hagree hx
        dsimp only
        rw [hx_eq])
      (measurableSet_posOrthant 2)
  · rw [mvMellin_apply] at hval ⊢
    refine (setIntegral_congr_fun (measurableSet_posOrthant 2) fun x hx ↦ ?_).trans hval
    have hx_eq : bivariateFoxH P (fun i ↦ (x i : ℂ)) = f x := hagree hx
    rw [hx_eq]

end MellinBridges

/-! ### 3. Factorization, Concrete Witnesses, and Pole Divergence -/

section Witnesses

/-- **Separable Factorization Witness**: when `P.p₁ = 0` and `P.q₁ = 0` (so `foxHShared P = 1`),
`bivariateFoxH P z` factors as the product of the two univariate Mellin--Barnes integrals for
`foxHFirst P` and `foxHSecond P`. -/
theorem bivariateFoxH_factor_prod {P : BivariateFoxHParams} (hp₁ : P.p₁ = 0) (hq₁ : P.q₁ = 0)
    {σ₀ θ₀ σ : Fin 2 → ℝ} (hσ₀ : IsSeparatingDecayContour P σ₀ θ₀)
    (hσ : IsSeparatingAbscissa P σ) {z : Fin 2 → ℂ}
    (hz : ∀ i : Fin 2, z i ∈ Complex.slitPlane ∧ |(z i).arg| < θ₀ i) :
    bivariateFoxH P z =
      ((2 * Real.pi : ℂ)⁻¹ * ∫ τ₀ : ℝ,
        Complex.exp (((σ 0 : ℂ) + Complex.I * (τ₀ : ℂ)) * Complex.log (z 0)) *
          foxHFirst P ((σ 0 : ℂ) + Complex.I * (τ₀ : ℂ))) *
      ((2 * Real.pi : ℂ)⁻¹ * ∫ τ₁ : ℝ,
        Complex.exp (((σ 1 : ℂ) + Complex.I * (τ₁ : ℂ)) * Complex.log (z 1)) *
          foxHSecond P ((σ 1 : ℂ) + Complex.I * (τ₁ : ℂ))) := by
  have hshared : ∀ s₁ s₂ : ℂ, foxHShared P s₁ s₂ = 1 := fun s₁ s₂ ↦ by
    rcases P with ⟨m₁, n₁, p₁, q₁, m₂, n₂, p₂, q₂, m₃, n₃, p₃, q₃,
      hm₁, hn₁, hm₂, hn₂, hm₃, hn₃, uS, lS, uF, lF, uSec, lSec⟩
    dsimp only at hp₁ hq₁ hm₁ hn₁ ⊢
    subst hp₁ hq₁
    obtain rfl : m₁ = 0 := Nat.le_zero.mp hm₁
    obtain rfl : n₁ = 0 := Nat.le_zero.mp hn₁
    simp [foxHShared_apply]
  rw [bivariateFoxH_eq_vertical hσ₀ hσ hz, bivariateFoxHVertical_eq_integral_exp]
  have hint_eq :
      (fun τ : Fin 2 → ℝ ↦
        Complex.exp (((σ 0 : ℂ) + Complex.I * (τ 0 : ℂ)) * Complex.log (z 0)) *
          Complex.exp (((σ 1 : ℂ) + Complex.I * (τ 1 : ℂ)) * Complex.log (z 1)) *
          bivariateFoxHKernel P ((σ 0 : ℂ) + Complex.I * (τ 0 : ℂ))
            ((σ 1 : ℂ) + Complex.I * (τ 1 : ℂ))) =
      fun τ : Fin 2 → ℝ ↦
        (Complex.exp (((σ 0 : ℂ) + Complex.I * (τ 0 : ℂ)) * Complex.log (z 0)) *
          foxHFirst P ((σ 0 : ℂ) + Complex.I * (τ 0 : ℂ))) *
        (Complex.exp (((σ 1 : ℂ) + Complex.I * (τ 1 : ℂ)) * Complex.log (z 1)) *
          foxHSecond P ((σ 1 : ℂ) + Complex.I * (τ 1 : ℂ))) := by
    ext τ
    rw [bivariateFoxHKernel_apply, hshared, one_mul]
    ring
  rw [hint_eq]
  let g : Fin 2 → ℝ → ℂ := ![
    fun τ₀ ↦ Complex.exp (((σ 0 : ℂ) + Complex.I * (τ₀ : ℂ)) * Complex.log (z 0)) *
      foxHFirst P ((σ 0 : ℂ) + Complex.I * (τ₀ : ℂ)),
    fun τ₁ ↦ Complex.exp (((σ 1 : ℂ) + Complex.I * (τ₁ : ℂ)) * Complex.log (z 1)) *
      foxHSecond P ((σ 1 : ℂ) + Complex.I * (τ₁ : ℂ))]
  have hpi : (∫ τ : Fin 2 → ℝ, g 0 (τ 0) * g 1 (τ 1)) =
      (∫ τ₀ : ℝ, g 0 τ₀) * (∫ τ₁ : ℝ, g 1 τ₁) := by
    have heq := integral_fintype_prod_volume_eq_prod (E := fun _ : Fin 2 ↦ ℝ) g
    simpa only [Fin.prod_univ_two, g] using heq
  change (2 * Real.pi : ℂ)⁻¹ ^ 2 * ∫ τ : Fin 2 → ℝ, g 0 (τ 0) * g 1 (τ 1) =
    ((2 * Real.pi : ℂ)⁻¹ * ∫ τ₀ : ℝ, g 0 τ₀) * ((2 * Real.pi : ℂ)⁻¹ * ∫ τ₁ : ℝ, g 1 τ₁)
  rw [hpi]
  ring

/-- Canonical `BivariateFoxHParams` realizing `exp (-z₀ - z₁)` via
`Γ(-s₁) Γ(-s₂)` (so `m₂ = q₂ = 1`, `m₃ = q₃ = 1` with zero offsets and unit scales). -/
@[expose]
def expFoxHParams : BivariateFoxHParams where
  m₁ := 0
  n₁ := 0
  p₁ := 0
  q₁ := 0
  m₂ := 1
  n₂ := 0
  p₂ := 0
  q₂ := 1
  m₃ := 1
  n₃ := 0
  p₃ := 0
  q₃ := 1
  hm₁ := le_rfl
  hn₁ := le_rfl
  hm₂ := le_rfl
  hn₂ := le_rfl
  hm₃ := le_rfl
  hn₃ := le_rfl
  upperShared := Fin.elim0
  lowerShared := Fin.elim0
  upperFirst := Fin.elim0
  lowerFirst := ![⟨0, 1⟩]
  upperSecond := Fin.elim0
  lowerSecond := ![⟨0, 1⟩]

private lemma bivariateFoxHKernel_expFoxHParams (s₁ s₂ : ℂ) :
    bivariateFoxHKernel expFoxHParams s₁ s₂ = Complex.Gamma (-s₁) * Complex.Gamma (-s₂) := by
  unfold expFoxHParams
  rw [bivariateFoxHKernel_apply, foxHShared_apply, foxHFirst_apply, foxHSecond_apply]
  simp

private lemma isSeparatingAbscissa_expFoxHParams_iff (σ : Fin 2 → ℝ) :
    IsSeparatingAbscissa expFoxHParams σ ↔ σ 0 < 0 ∧ σ 1 < 0 := by
  rw [isSeparatingAbscissa_def]
  simp [expFoxHParams]

private lemma bivKernelHomRate_expFoxHParams (τ : Fin 2 → ℝ) :
    bivKernelHomRate expFoxHParams τ = (Real.pi / 2) * (|τ 0| + |τ 1|) := by
  rw [bivKernelHomRate_apply, foxHNumForms_def, foxHDenForms_def]
  simp [expFoxHParams]

/-- Separating decay contour witness for `expFoxHParams` at `σ = ![-1, -1]` and
`η = ![Real.pi / 4, Real.pi / 4]`. -/
theorem isSeparatingDecayContour_expFoxHParams :
    IsSeparatingDecayContour expFoxHParams ![-1, -1] ![Real.pi / 4, Real.pi / 4] := by
  refine isSeparatingDecayContour_of_homRate_le
    (θ₀ := ![Real.pi / 2, Real.pi / 2]) ?_ ?_ ?_
  · rw [isSeparatingAbscissa_expFoxHParams_iff]
    norm_num
  · intro i
    fin_cases i <;> dsimp <;> constructor <;> linarith [Real.pi_pos]
  · intro τ
    rw [bivKernelHomRate_expFoxHParams]
    dsimp
    linarith

/-- **Exponential Witness**: on the right-half-plane polysector `∀ i, 0 < (z i).re`,
`bivariateFoxH expFoxHParams z = Complex.exp (-z 0 - z 1)`. -/
theorem bivariateFoxH_exp_witness {z : Fin 2 → ℂ} (hz : ∀ i : Fin 2, 0 < (z i).re) :
    bivariateFoxH expFoxHParams z = Complex.exp (-z 0 - z 1) := by
  have hz_arg : ∀ i : Fin 2, |(z i).arg| < Real.pi / 2 := fun i ↦
    Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl (hz i))
  let r : ℝ := max |(z 0).arg| |(z 1).arg|
  have hr_lt : r < Real.pi / 2 := max_lt (hz_arg 0) (hz_arg 1)
  let η₀ : ℝ := (r + Real.pi / 2) / 2
  have hη₀_pos : 0 < η₀ := by
    have hr_nn : 0 ≤ r := le_max_of_le_left (abs_nonneg _)
    dsimp only [η₀]
    linarith [Real.pi_pos]
  have hη₀_lt : η₀ < Real.pi / 2 := by
    dsimp only [η₀]
    linarith
  let σ : Fin 2 → ℝ := ![-1, -1]
  let η : Fin 2 → ℝ := ![η₀, η₀]
  have hσ_decay : IsSeparatingDecayContour expFoxHParams σ η := by
    refine isSeparatingDecayContour_of_homRate_le (θ₀ := ![Real.pi / 2, Real.pi / 2]) ?_ ?_ ?_
    · rw [isSeparatingAbscissa_expFoxHParams_iff]; norm_num [σ]
    · intro i; fin_cases i <;> exact ⟨hη₀_pos, hη₀_lt⟩
    · intro τ
      rw [bivKernelHomRate_expFoxHParams]
      dsimp
      linarith
  have hσ_sep : IsSeparatingAbscissa expFoxHParams σ :=
    (isSeparatingAbscissa_expFoxHParams_iff σ).mpr (by norm_num [σ])
  let U : Set (Fin 2 → ℂ) :=
    {w : Fin 2 → ℂ | ∀ i : Fin 2, w i ∈ Complex.slitPlane ∧ |(w i).arg| < η i}
  have hf_ana : AnalyticOnNhd ℂ (bivariateFoxH expFoxHParams) U :=
    analyticOnNhd_bivariateFoxH_slitPlane hσ_decay
  have hg_ana : AnalyticOnNhd ℂ (fun w : Fin 2 → ℂ ↦ Complex.exp (-w 0 - w 1)) U := by
    intro w _
    have hlin : AnalyticAt ℂ (fun u : Fin 2 → ℂ ↦ -u 0 - u 1) w :=
      ((-ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 ↦ ℂ) 0 -
        ContinuousLinearMap.proj 1).analyticAt w)
    exact hlin.cexp
  have hreal : ∀ x : Fin 2 → ℝ, x ∈ posOrthant 2 →
      bivariateFoxH expFoxHParams (fun i ↦ (x i : ℂ)) =
        Complex.exp (-(x 0 : ℂ) - (x 1 : ℂ)) := by
    intro x hx
    let f : (Fin 2 → ℝ) → ℂ := fun y ↦ ∏ i : Fin 2, (Real.exp (-y i) : ℂ)
    have hf_conv : MvMellinConvergent f (fun i ↦ (-σ i : ℂ)) :=
      (hasMvMellin_iff.mp (hasMvMellin_prod_exp_neg (p := 2) (u := fun i ↦ (-σ i : ℂ))
        fun i ↦ by fin_cases i <;> simp [σ])).1
    have hf_eq : ∀ t : Fin 2 → ℝ,
        mvMellin f (fun i ↦ (-σ i : ℂ) + (t i : ℂ) * Complex.I) =
          bivariateFoxHKernel expFoxHParams ((σ 0 : ℂ) - (t 0 : ℂ) * Complex.I)
            ((σ 1 : ℂ) - (t 1 : ℂ) * Complex.I) := by
      intro t
      have hm := (hasMvMellin_iff.mp (hasMvMellin_prod_exp_neg (p := 2)
        (u := fun i ↦ (-σ i : ℂ) + (t i : ℂ) * Complex.I)
        fun i ↦ by fin_cases i <;> simp [σ])).2
      rw [hm, Fin.prod_univ_two, bivariateFoxHKernel_expFoxHParams]
      congr 2 <;> simp [σ] <;> ring
    have hf_cont : Continuous f := by
      simp only [f]
      exact continuous_finsetProd Finset.univ fun i _ ↦ by fun_prop
    rw [bivariateFoxH_eq_of_mvMellin hσ_decay hσ_sep hf_conv hf_eq hx hf_cont.continuousAt]
    dsimp only [f]
    rw [Fin.prod_univ_two, Complex.ofReal_exp, Complex.ofReal_exp, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hz_mem : ∀ i : Fin 2, z i ∈ Complex.slitPlane ∧ |(z i).arg| < η i := fun i ↦ by
    refine ⟨Complex.mem_slitPlane_iff.mpr (Or.inl (hz i)), ?_⟩
    fin_cases i
    · have h0 : |(z 0).arg| ≤ r := le_max_left _ _
      simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, η, η₀]
      linarith
    · have h1 : |(z 1).arg| ≤ r := le_max_right _ _
      simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_fin_one, η, η₀]
      linarith
  exact eqOn_slitSector_of_eqOn_posOrthant (fun i ↦ by fin_cases i <;> exact hη₀_pos)
    hf_ana hg_ana hreal hz_mem

/-- Canonical `BivariateFoxHParams` realizing `Γ w₀ * Γ w₁ * (1 + z₀)^(-w₀) * (1 + z₁)^(-w₁)`
for `0 < w₀.re, 0 < w₁.re`. -/
@[expose]
def oneAddCpowFoxHParams (w : Fin 2 → ℂ) : BivariateFoxHParams where
  m₁ := 0
  n₁ := 0
  p₁ := 0
  q₁ := 0
  m₂ := 1
  n₂ := 1
  p₂ := 1
  q₂ := 1
  m₃ := 1
  n₃ := 1
  p₃ := 1
  q₃ := 1
  hm₁ := le_rfl
  hn₁ := le_rfl
  hm₂ := le_rfl
  hn₂ := le_rfl
  hm₃ := le_rfl
  hn₃ := le_rfl
  upperShared := Fin.elim0
  lowerShared := Fin.elim0
  upperFirst := ![⟨1 - w 0, 1⟩]
  lowerFirst := ![⟨0, 1⟩]
  upperSecond := ![⟨1 - w 1, 1⟩]
  lowerSecond := ![⟨0, 1⟩]

private lemma bivariateFoxHKernel_oneAddCpowFoxHParams (w : Fin 2 → ℂ) (s₁ s₂ : ℂ) :
    bivariateFoxHKernel (oneAddCpowFoxHParams w) s₁ s₂ =
      Complex.Gamma (-s₁) * Complex.Gamma (w 0 + s₁) *
        (Complex.Gamma (-s₂) * Complex.Gamma (w 1 + s₂)) := by
  unfold oneAddCpowFoxHParams
  rw [bivariateFoxHKernel_apply, foxHShared_apply, foxHFirst_apply, foxHSecond_apply]
  simp

private lemma isSeparatingAbscissa_oneAddCpowFoxHParams_iff (w : Fin 2 → ℂ) (σ : Fin 2 → ℝ) :
    IsSeparatingAbscissa (oneAddCpowFoxHParams w) σ ↔
      (-(w 0).re < σ 0 ∧ σ 0 < 0) ∧ (-(w 1).re < σ 1 ∧ σ 1 < 0) := by
  suffices (σ 0 < 0 ∧ 0 < 1 - (1 - (w 0).re) + σ 0 ∧
      σ 1 < 0 ∧ 0 < 1 - (1 - (w 1).re) + σ 1) ↔
      (-(w 0).re < σ 0 ∧ σ 0 < 0) ∧ (-(w 1).re < σ 1 ∧ σ 1 < 0) by
    rw [isSeparatingAbscissa_def]
    simpa [oneAddCpowFoxHParams] using this
  constructor
  · rintro ⟨h0, h1, h2, h3⟩
    exact ⟨⟨by linarith, h0⟩, ⟨by linarith, h2⟩⟩
  · rintro ⟨⟨h0a, h0b⟩, ⟨h1a, h1b⟩⟩
    exact ⟨h0b, by linarith, h1b, by linarith⟩

private lemma bivKernelHomRate_oneAddCpowFoxHParams (w : Fin 2 → ℂ) (τ : Fin 2 → ℝ) :
    bivKernelHomRate (oneAddCpowFoxHParams w) τ = Real.pi * (|τ 0| + |τ 1|) := by
  suffices Real.pi / 2 * (|τ 0| + (|τ 0| + (|τ 1| + |τ 1|))) = Real.pi * (|τ 0| + |τ 1|) by
    rw [bivKernelHomRate_apply, foxHNumForms_def, foxHDenForms_def]
    simpa [oneAddCpowFoxHParams] using this
  ring

private lemma add_one_mem_slitPlane_of_mem_slitPlane {ζ : ℂ} (hζ : ζ ∈ Complex.slitPlane) :
    1 + ζ ∈ Complex.slitPlane := by
  rcases Complex.mem_slitPlane_iff.mp hζ with hre | him
  · exact Complex.mem_slitPlane_iff.mpr (Or.inl (by simp; linarith))
  · exact Complex.mem_slitPlane_iff.mpr (Or.inr (by simp [him]))

/-- **Euler Beta Witness**: for `∀ i, 0 < (w i).re` and `z` in the slit polysector
`∀ i, z i ∈ Complex.slitPlane`,
`bivariateFoxH (oneAddCpowFoxHParams w) z = Complex.Gamma (w 0) * Complex.Gamma (w 1) *
  (1 + z 0) ^ (-w 0) * (1 + z 1) ^ (-w 1)`. -/
theorem bivariateFoxH_one_add_cpow_witness {w : Fin 2 → ℂ} (hw : ∀ i : Fin 2, 0 < (w i).re)
    {z : Fin 2 → ℂ} (hz : ∀ i : Fin 2, z i ∈ Complex.slitPlane) :
    bivariateFoxH (oneAddCpowFoxHParams w) z =
      Complex.Gamma (w 0) * Complex.Gamma (w 1) * (1 + z 0) ^ (-w 0) * (1 + z 1) ^ (-w 1) := by
  have hz_arg : ∀ i : Fin 2, |(z i).arg| < Real.pi := fun i ↦
    abs_lt.mpr ⟨Complex.neg_pi_lt_arg _,
      (Complex.arg_le_pi _).lt_of_ne (Complex.mem_slitPlane_iff_arg.mp (hz i)).1⟩
  let r : ℝ := max |(z 0).arg| |(z 1).arg|
  have hr_lt : r < Real.pi := max_lt (hz_arg 0) (hz_arg 1)
  let η₀ : ℝ := (r + Real.pi) / 2
  have hη₀_pos : 0 < η₀ := by
    have hr_nn : 0 ≤ r := le_max_of_le_left (abs_nonneg _)
    dsimp only [η₀]
    linarith [Real.pi_pos]
  have hη₀_lt : η₀ < Real.pi := by
    dsimp only [η₀]
    linarith
  let σ : Fin 2 → ℝ := fun i ↦ -(w i).re / 2
  let η : Fin 2 → ℝ := ![η₀, η₀]
  have hσ_sep : IsSeparatingAbscissa (oneAddCpowFoxHParams w) σ := by
    rw [isSeparatingAbscissa_oneAddCpowFoxHParams_iff]
    exact ⟨⟨by dsimp [σ]; linarith [hw 0], by dsimp [σ]; linarith [hw 0]⟩,
      ⟨by dsimp [σ]; linarith [hw 1], by dsimp [σ]; linarith [hw 1]⟩⟩
  have hσ_decay : IsSeparatingDecayContour (oneAddCpowFoxHParams w) σ η := by
    refine isSeparatingDecayContour_of_homRate_le
      (θ₀ := ![Real.pi, Real.pi]) hσ_sep ?_ ?_
    · intro i; fin_cases i <;> exact ⟨hη₀_pos, hη₀_lt⟩
    · intro τ
      rw [bivKernelHomRate_oneAddCpowFoxHParams]
      dsimp
      linarith
  let U : Set (Fin 2 → ℂ) :=
    {v : Fin 2 → ℂ | ∀ i : Fin 2, v i ∈ Complex.slitPlane ∧ |(v i).arg| < η i}
  have hf_ana : AnalyticOnNhd ℂ (bivariateFoxH (oneAddCpowFoxHParams w)) U :=
    analyticOnNhd_bivariateFoxH_slitPlane hσ_decay
  have hg_ana : AnalyticOnNhd ℂ
      (fun v : Fin 2 → ℂ ↦
        Complex.Gamma (w 0) * Complex.Gamma (w 1) * (1 + v 0) ^ (-w 0) * (1 + v 1) ^ (-w 1))
      U := by
    intro v hv
    have hpow : ∀ i : Fin 2, AnalyticAt ℂ (fun u : Fin 2 → ℂ ↦ (1 + u i) ^ (-w i)) v := fun i ↦ by
      have harg : AnalyticAt ℂ (fun u : Fin 2 → ℂ ↦ 1 + u i) v :=
        analyticAt_const.add (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 ↦ ℂ) i
          |>.analyticAt v)
      exact harg.cpow analyticAt_const (add_one_mem_slitPlane_of_mem_slitPlane (hv i).1)
    exact (analyticAt_const.mul (hpow 0)).mul (hpow 1)
  have hreal : ∀ x : Fin 2 → ℝ, x ∈ posOrthant 2 →
      bivariateFoxH (oneAddCpowFoxHParams w) (fun i ↦ (x i : ℂ)) =
        Complex.Gamma (w 0) * Complex.Gamma (w 1) *
          (1 + (x 0 : ℂ)) ^ (-w 0) * (1 + (x 1 : ℂ)) ^ (-w 1) := by
    intro x hx
    let f : (Fin 2 → ℝ) → ℂ := fun y ↦ ∏ i : Fin 2, Complex.Gamma (w i) * (1 + (y i : ℂ)) ^ (-w i)
    have hfactor : ∀ (i : Fin 2) (t : ℝ),
        HasMellin (fun y : ℝ ↦ Complex.Gamma (w i) * (1 + (y : ℂ)) ^ (-w i))
          ((-σ i : ℂ) + (t : ℂ) * Complex.I)
          (Complex.Gamma ((-σ i : ℂ) + (t : ℂ) * Complex.I) *
            Complex.Gamma (w i - ((-σ i : ℂ) + (t : ℂ) * Complex.I))) := by
      intro i t
      have hu_lo : 0 < ((-σ i : ℂ) + (t : ℂ) * Complex.I).re := by
        simp [σ]; linarith [hw i]
      have hu_hi : ((-σ i : ℂ) + (t : ℂ) * Complex.I).re < (w i).re := by
        simp [σ]; linarith [hw i]
      have hm := hasMellin_one_add_cpow_neg hu_lo hu_hi
      have hconv : MellinConvergent
          (fun y : ℝ ↦ Complex.Gamma (w i) * (1 + (y : ℂ)) ^ (-w i))
          ((-σ i : ℂ) + (t : ℂ) * Complex.I) :=
        IntegrableOn.congr_fun (hm.1.const_mul (Complex.Gamma (w i)))
          (fun y _ ↦ by dsimp only [smul_eq_mul]; ring) measurableSet_Ioi
      refine ⟨hconv, ?_⟩
      have hmul : mellin (fun y : ℝ ↦ Complex.Gamma (w i) * (1 + (y : ℂ)) ^ (-w i))
          ((-σ i : ℂ) + (t : ℂ) * Complex.I) =
          Complex.Gamma (w i) * mellin (fun y : ℝ ↦ (1 + (y : ℂ)) ^ (-w i))
            ((-σ i : ℂ) + (t : ℂ) * Complex.I) := by
        simpa [smul_eq_mul] using
          mellin_const_smul (fun y : ℝ ↦ (1 + (y : ℂ)) ^ (-w i))
            ((-σ i : ℂ) + (t : ℂ) * Complex.I) (Complex.Gamma (w i))
      rw [hmul, hm.2, mul_div_cancel₀ _ (Complex.Gamma_ne_zero_of_re_pos (hw i))]
    have hf_conv : MvMellinConvergent f (fun i ↦ (-σ i : ℂ)) :=
      (hasMvMellin_iff.mp (hasMvMellin_prod fun i ↦ by simpa using hfactor i 0)).1
    have hf_eq : ∀ t : Fin 2 → ℝ,
        mvMellin f (fun i ↦ (-σ i : ℂ) + (t i : ℂ) * Complex.I) =
          bivariateFoxHKernel (oneAddCpowFoxHParams w) ((σ 0 : ℂ) - (t 0 : ℂ) * Complex.I)
            ((σ 1 : ℂ) - (t 1 : ℂ) * Complex.I) := by
      intro t
      have hm := (hasMvMellin_iff.mp (hasMvMellin_prod fun i ↦ hfactor i (t i))).2
      rw [hm, Fin.prod_univ_two, bivariateFoxHKernel_oneAddCpowFoxHParams]
      congr 1 <;> congr 1 <;> congr 1 <;> ring
    have hf_cont : ContinuousOn f (posOrthant 2) := by
      refine continuousOn_finsetProd Finset.univ fun i _ x hx ↦ ?_
      have harg_slit : 1 + (x i : ℂ) ∈ Complex.slitPlane :=
        add_one_mem_slitPlane_of_mem_slitPlane
          (Complex.ofReal_mem_slitPlane.mpr (mem_posOrthant.mp hx i))
      have hcp_1 : AnalyticAt ℂ (fun ζ : ℂ ↦ (1 + ζ) ^ (-w i)) (x i : ℂ) :=
        (analyticAt_const.add analyticAt_id).cpow analyticAt_const (by simpa using harg_slit)
      have hproj_cont : Continuous (fun y : Fin 2 → ℝ ↦ (y i : ℂ)) :=
        Complex.continuous_ofReal.comp (continuous_apply i)
      have hproj_at : ContinuousAt (fun y : Fin 2 → ℝ ↦ (y i : ℂ)) x := hproj_cont.continuousAt
      have hcp : ContinuousAt (fun y : Fin 2 → ℝ ↦ (1 + (y i : ℂ)) ^ (-w i)) x :=
        ContinuousAt.comp (g := fun ζ : ℂ ↦ (1 + ζ) ^ (-w i))
          (f := fun y : Fin 2 → ℝ ↦ (y i : ℂ)) hcp_1.continuousAt hproj_at
      exact (continuousAt_const.mul hcp).continuousWithinAt
    rw [bivariateFoxH_eq_of_mvMellin hσ_decay hσ_sep hf_conv hf_eq hx
      (hf_cont.continuousAt ((isOpen_posOrthant 2).mem_nhds hx))]
    simp only [f, Fin.prod_univ_two]
    ring
  have hz_mem : ∀ i : Fin 2, z i ∈ Complex.slitPlane ∧ |(z i).arg| < η i := fun i ↦ by
    refine ⟨hz i, ?_⟩
    fin_cases i
    · have h0 : |(z 0).arg| ≤ r := le_max_left _ _
      simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, η, η₀]
      linarith
    · have h1 : |(z 1).arg| ≤ r := le_max_right _ _
      simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_fin_one, η, η₀]
      linarith
  exact eqOn_slitSector_of_eqOn_posOrthant (fun i ↦ by fin_cases i <;> exact hη₀_pos)
    hf_ana hg_ana hreal hz_mem

/-- **Pole-Boundary Divergence Witness**: along the boundary abscissa `σ = 0` of `expFoxHParams`,
the reflected kernel fails to be vertically integrable on `ℝ²`. -/
theorem not_mvVerticalIntegrable_expFoxHParams_zero :
    ¬ MvVerticalIntegrable
      (fun u : Fin 2 → ℂ ↦ bivariateFoxHKernel expFoxHParams (-u 0) (-u 1)) 0 := by
  intro hvi
  rw [mvVerticalIntegrable_iff] at hvi
  let e := MeasurableEquiv.piFinTwo (fun _ : Fin 2 ↦ ℝ)
  have hmp := volume_preserving_piFinTwo (fun _ : Fin 2 ↦ ℝ)
  have hvi_prod : Integrable
      (fun q : ℝ × ℝ ↦
        Complex.Gamma (-(q.1 : ℂ) * Complex.I) * Complex.Gamma (-(q.2 : ℂ) * Complex.I))
      (volume.prod volume) := by
    have h1 := (hmp.symm.integrable_comp_emb e.symm.measurableEmbedding).mpr hvi.comp_neg
    refine h1.congr (.of_forall fun q ↦ ?_)
    simp only [Function.comp_apply, Pi.zero_apply, Pi.neg_apply, Complex.ofReal_zero,
      Complex.ofReal_neg, zero_add, bivariateFoxHKernel_expFoxHParams, neg_mul, neg_neg]
    rfl
  have hcont1 : ContinuousOn (fun t : ℝ ↦ ‖Complex.Gamma (1 - (t : ℂ) * Complex.I)‖)
      (Set.Icc (0 : ℝ) 1) := by
    refine ContinuousOn.norm fun t _ ↦ ?_
    have hd : DifferentiableAt ℂ Complex.Gamma (1 - (t : ℂ) * Complex.I) :=
      Complex.differentiableAt_Gamma _ fun m hm ↦ by
        have := congrArg Complex.re hm
        simp only [Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
          Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_self,
          sub_zero, Complex.neg_re, Complex.natCast_re] at this
        linarith [Nat.cast_nonneg (α := ℝ) m]
    have harg_cont : Continuous fun s : ℝ ↦ 1 - (s : ℂ) * Complex.I := by fun_prop
    have harg_at : ContinuousAt (fun s : ℝ ↦ 1 - (s : ℂ) * Complex.I) t := harg_cont.continuousAt
    exact (ContinuousAt.comp (g := Complex.Gamma)
      (f := fun s : ℝ ↦ 1 - (s : ℂ) * Complex.I) hd.continuousAt harg_at).continuousWithinAt
  obtain ⟨t₁_min, _ht₁_mem, ht₁_min⟩ := isCompact_Icc.exists_isMinOn
    ⟨0, left_mem_Icc.mpr zero_le_one⟩ hcont1
  let c₁ : ℝ := ‖Complex.Gamma (1 - (t₁_min : ℂ) * Complex.I)‖
  have hc₁ : 0 < c₁ := norm_pos_iff.mpr (Complex.Gamma_ne_zero_of_re_pos (by simp))
  have hcont2 : ContinuousOn (fun t : ℝ ↦ ‖Complex.Gamma (-(t : ℂ) * Complex.I)‖)
      (Set.Icc (1 : ℝ) 2) := by
    refine ContinuousOn.norm fun t ht ↦ ?_
    have hd : DifferentiableAt ℂ Complex.Gamma (-(t : ℂ) * Complex.I) :=
      Complex.differentiableAt_Gamma _ fun m hm ↦ by
        have := congrArg Complex.im hm
        simp only [Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.ofReal_re,
          Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_one, mul_zero, add_zero,
          Complex.natCast_im, neg_zero] at this
        linarith [ht.1]
    have harg_cont : Continuous fun s : ℝ ↦ -(s : ℂ) * Complex.I := by fun_prop
    have harg_at : ContinuousAt (fun s : ℝ ↦ -(s : ℂ) * Complex.I) t := harg_cont.continuousAt
    exact (ContinuousAt.comp (g := Complex.Gamma)
      (f := fun s : ℝ ↦ -(s : ℂ) * Complex.I) hd.continuousAt harg_at).continuousWithinAt
  obtain ⟨t₂_min, ht₂_mem, ht₂_min⟩ := isCompact_Icc.exists_isMinOn
    ⟨1, left_mem_Icc.mpr (by norm_num)⟩ hcont2
  let c₂ : ℝ := ‖Complex.Gamma (-(t₂_min : ℂ) * Complex.I)‖
  have hc₂ : 0 < c₂ := norm_pos_iff.mpr <| Complex.Gamma_ne_zero fun m hm ↦ by
    have := congrArg Complex.im hm
    simp only [Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_one, mul_zero, add_zero,
      Complex.natCast_im, neg_zero] at this
    linarith [ht₂_mem.1]
  let S : Set (ℝ × ℝ) := Set.Ioc 0 1 ×ˢ Set.Icc 1 2
  have hS_int : IntegrableOn (fun q : ℝ × ℝ ↦ q.1⁻¹) S (volume.prod volume) := by
    have hvi_S : IntegrableOn
        (fun q : ℝ × ℝ ↦
          ‖Complex.Gamma (-(q.1 : ℂ) * Complex.I) * Complex.Gamma (-(q.2 : ℂ) * Complex.I)‖)
        S (volume.prod volume) :=
      hvi_prod.norm.integrableOn
    have hmeas_inv : AEStronglyMeasurable (fun q : ℝ × ℝ ↦ q.1⁻¹)
        ((volume.prod volume).restrict S) :=
      (continuous_fst.measurable.inv.aestronglyMeasurable).restrict
    refine ((hvi_S.const_mul (c₁ * c₂)⁻¹).mono' hmeas_inv ?_)
    filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Icc)] with q hq
    obtain ⟨hq1, hq2⟩ := hq
    have hq1_pos : 0 < q.1 := hq1.1
    have hq1_icc : q.1 ∈ Set.Icc (0 : ℝ) 1 := ⟨hq1_pos.le, hq1.2⟩
    have hz1_ne : -(q.1 : ℂ) * Complex.I ≠ 0 :=
      mul_ne_zero (neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr hq1_pos.ne')) Complex.I_ne_zero
    have hg1_eq : Complex.Gamma (-(q.1 : ℂ) * Complex.I) =
        Complex.Gamma (1 - (q.1 : ℂ) * Complex.I) / (-(q.1 : ℂ) * Complex.I) := by
      have hadd := Complex.Gamma_add_one (-(q.1 : ℂ) * Complex.I) hz1_ne
      rw [show (-(q.1 : ℂ) * Complex.I) + 1 = 1 - (q.1 : ℂ) * Complex.I by ring] at hadd
      exact (eq_div_iff_mul_eq hz1_ne).mpr (by rw [mul_comm]; exact hadd.symm)
    have hn1 : c₁ * q.1⁻¹ ≤ ‖Complex.Gamma (-(q.1 : ℂ) * Complex.I)‖ := by
      rw [hg1_eq, norm_div, norm_mul, norm_neg, Complex.norm_real, Complex.norm_I, mul_one,
        Real.norm_of_nonneg hq1_pos.le, div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_right (ht₁_min hq1_icc) (inv_nonneg.mpr hq1_pos.le)
    have hn2 : c₂ ≤ ‖Complex.Gamma (-(q.2 : ℂ) * Complex.I)‖ := ht₂_min hq2
    have hprod_lo : c₁ * c₂ * q.1⁻¹ ≤
        ‖Complex.Gamma (-(q.1 : ℂ) * Complex.I) * Complex.Gamma (-(q.2 : ℂ) * Complex.I)‖ := by
      rw [norm_mul]
      calc c₁ * c₂ * q.1⁻¹ = (c₁ * q.1⁻¹) * c₂ := by ring
        _ ≤ ‖Complex.Gamma (-(q.1 : ℂ) * Complex.I)‖ *
              ‖Complex.Gamma (-(q.2 : ℂ) * Complex.I)‖ :=
            mul_le_mul hn1 hn2 hc₂.le (norm_nonneg _)
    rw [Real.norm_of_nonneg (inv_nonneg.mpr hq1_pos.le)]
    calc q.1⁻¹ = (c₁ * c₂)⁻¹ * (c₁ * c₂ * q.1⁻¹) := by
          rw [← mul_assoc, inv_mul_cancel₀ (mul_pos hc₁ hc₂).ne', one_mul]
      _ ≤ (c₁ * c₂)⁻¹ *
            ‖Complex.Gamma (-(q.1 : ℂ) * Complex.I) * Complex.Gamma (-(q.2 : ℂ) * Complex.I)‖ :=
          mul_le_mul_of_nonneg_left hprod_lo (inv_nonneg.mpr (mul_pos hc₁ hc₂).le)
  dsimp only [S] at hS_int
  rw [IntegrableOn, ← Measure.prod_restrict] at hS_int
  have h1_int : IntegrableOn (fun x : ℝ ↦ x⁻¹) (Set.Ioc 0 1) := by
    have hleft := hS_int.prod_left_ae
    have hpos : (volume.restrict (Set.Icc (1 : ℝ) 2)) ≠ 0 := by
      intro hzero
      have hu : (volume.restrict (Set.Icc (1 : ℝ) 2)) Set.univ = 0 := by simp [hzero]
      rw [Measure.restrict_apply_univ, Real.volume_Icc] at hu
      norm_num at hu
    have : Filter.NeBot (ae (volume.restrict (Set.Icc (1 : ℝ) 2))) := ae_neBot.mpr hpos
    obtain ⟨_, hmem⟩ := hleft.exists
    exact hmem
  have hiv : IntervalIntegrable (fun x : ℝ ↦ x⁻¹) volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr h1_int
  rw [intervalIntegrable_inv_iff, Set.uIcc_of_le zero_le_one] at hiv
  rcases hiv with h01 | hnot
  · norm_num at h01
  · exact hnot (Set.left_mem_Icc.mpr zero_le_one)

end Witnesses

end SpecialFunctions

end
