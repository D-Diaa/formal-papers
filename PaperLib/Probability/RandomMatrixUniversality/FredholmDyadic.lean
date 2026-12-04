module

public import PaperLib.Probability.RandomMatrixUniversality.AiryFredholmCore
public import PaperLib.Probability.RandomMatrixUniversality.AiryGoeDet

/-!
# Dyadic Step-Kernel Fredholm Multiplicativity and Block Determinants

This module establishes:
1. Dyadic step-kernel multiplicativity for Fredholm determinants on `(0, ∞)` and on
   `twBlockMeas₁ 0`, covering both continuous kernels and kernels with `skewSign (x - y)` jumps.
2. Exact Fredholm determinant formulas for strictly triangular block kernels, single-block
   diagonal kernels, and rank-1 / rank-2 kernels.
-/

open scoped BigOperators Topology
open MeasureTheory Set Filter

public section

noncomputable section

namespace ProbabilityTheory

/-! ### Section 1: Dyadic Step-Kernel Approximations and Multiplicativity -/

/-- The `i`-th dyadic cell `(i / 2^n, (i + 1) / 2^n]` covering `(0, 2^n]` for `i : Fin (4 ^ n)`. -/
def dyadicCell (n : ℕ) (i : Fin (4 ^ n)) : Set ℝ :=
  Ioc ((i : ℝ) / (2 : ℝ) ^ n) (((i : ℝ) + 1) / (2 : ℝ) ^ n)

/-- Right endpoint of the dyadic cell at level `n` containing `x > 0`. -/
def twDyadicR (n : ℕ) (x : ℝ) : ℝ :=
  (Nat.ceil ((2 : ℝ) ^ n * x) : ℝ) / (2 : ℝ) ^ n

/-- Definitional expansion of `ProbabilityTheory.dyadicCell`. -/
theorem dyadicCell_def (n : ℕ) (i : Fin (4 ^ n)) :
    dyadicCell n i = Ioc ((i : ℝ) / (2 : ℝ) ^ n) (((i : ℝ) + 1) / (2 : ℝ) ^ n) := (rfl)

/-- Definitional expansion of `ProbabilityTheory.twDyadicR`. -/
theorem dyadicRight_def (n : ℕ) (x : ℝ) :
    twDyadicR n x = (Nat.ceil ((2 : ℝ) ^ n * x) : ℝ) / (2 : ℝ) ^ n := (rfl)

/-- Enclosure `x ≤ twDyadicR n x < x + 1 / 2^n` for `x > 0`. -/
theorem dyadicRight_bounds {n : ℕ} {x : ℝ} (hx : 0 < x) :
    x ≤ twDyadicR n x ∧ twDyadicR n x < x + 1 / (2 : ℝ) ^ n := by
  have h2 : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have h1 : (2 : ℝ) ^ n * x ≤ (Nat.ceil ((2 : ℝ) ^ n * x) : ℝ) := Nat.le_ceil _
  have h2' : (Nat.ceil ((2 : ℝ) ^ n * x) : ℝ) < (2 : ℝ) ^ n * x + 1 :=
    Nat.ceil_lt_add_one (by positivity)
  rw [dyadicRight_def]
  refine ⟨(le_div_iff₀ h2).mpr (by linarith), (div_lt_iff₀ h2).mpr ?_⟩
  have hmul : (x + 1 / (2 : ℝ) ^ n) * (2 : ℝ) ^ n = (2 : ℝ) ^ n * x + 1 := by
    field_simp [h2.ne']
  linarith

/-- Pointwise convergence `twDyadicR n x → x` for `x > 0`. -/
theorem tendsto_dyadicRight {x : ℝ} (hx : 0 < x) :
    Tendsto (fun n ↦ twDyadicR n x) atTop (𝓝 x) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by
      have h : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) ^ n) atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
      simpa [one_div, inv_pow] using tendsto_const_nhds.add h)
    (fun n ↦ (dyadicRight_bounds hx).1) (fun n ↦ (dyadicRight_bounds hx).2.le)

/-- Dyadic step convergence of `skewSign (x - y)` at all positive pairs `(x, y)`, including
the discontinuity diagonal `x = y`. -/
theorem tendsto_skewSign_dyadicRight {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    Tendsto (fun n ↦ skewSign (twDyadicR n x - twDyadicR n y)) atTop
      (𝓝 (skewSign (x - y))) := by
  have hpow : Tendsto (fun n : ℕ ↦ 1 / (2 : ℝ) ^ n) atTop (𝓝 0) := by
    simpa [one_div, inv_pow] using
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  rcases lt_trichotomy x y with hlt | rfl | hgt
  · refine tendsto_const_nhds.congr' ((hpow.eventually (Iio_mem_nhds (sub_pos.mpr hlt))).mono
      fun n hn ↦ ?_)
    have hneg : twDyadicR n x - twDyadicR n y < 0 := by
      linarith [(dyadicRight_bounds (n := n) hx).2, (dyadicRight_bounds (n := n) hy).1]
    dsimp only
    rw [skewSign_def, skewSign_def, ite_eq_right (by linarith), ite_eq_left (by linarith),
      ite_eq_right (by linarith), ite_eq_left hneg]
  · exact tendsto_const_nhds.congr fun n ↦ by simp
  · refine tendsto_const_nhds.congr' ((hpow.eventually (Iio_mem_nhds (sub_pos.mpr hgt))).mono
      fun n hn ↦ ?_)
    have hpos : 0 < twDyadicR n x - twDyadicR n y := by
      linarith [(dyadicRight_bounds (n := n) hx).1, (dyadicRight_bounds (n := n) hy).2]
    dsimp only
    rw [skewSign_def, skewSign_def, ite_eq_left (by linarith), ite_eq_left hpos]

/-- Pairwise disjointness of the dyadic cells at level `n`. -/
theorem dyadicCell_pairwise_disjoint (n : ℕ) :
    Pairwise (fun i j : Fin (4 ^ n) ↦ Disjoint (dyadicCell n i) (dyadicCell n j)) := by
  intro i j hij
  rw [Set.disjoint_iff]
  intro x ⟨hxi, hxj⟩
  have h2 : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have hi1 : (i : ℝ) < (2 : ℝ) ^ n * x := by
    have := hxi.1; rw [div_lt_iff₀ h2] at this; linarith
  have hi2 : (2 : ℝ) ^ n * x ≤ (i : ℝ) + 1 := by
    have := hxi.2; rw [le_div_iff₀ h2] at this; linarith
  have hj1 : (j : ℝ) < (2 : ℝ) ^ n * x := by
    have := hxj.1; rw [div_lt_iff₀ h2] at this; linarith
  have hj2 : (2 : ℝ) ^ n * x ≤ (j : ℝ) + 1 := by
    have := hxj.2; rw [le_div_iff₀ h2] at this; linarith
  have hlt1 : (i : ℕ) < (j : ℕ) + 1 := by exact_mod_cast (show (i : ℝ) < (j : ℝ) + 1 by linarith)
  have hlt2 : (j : ℕ) < (i : ℕ) + 1 := by exact_mod_cast (show (j : ℝ) < (i : ℝ) + 1 by linarith)
  exact hij (Fin.ext (by omega))

/-- Every `x ∈ (0, 2^n]` lies in a dyadic cell with right endpoint `twDyadicR n x`. -/
theorem dyadicCell_mem_iff {n : ℕ} {x : ℝ} (hx : 0 < x) (hxb : x ≤ (2 : ℝ) ^ n) :
    ∃ i : Fin (4 ^ n), x ∈ dyadicCell n i ∧
      ((i : ℝ) + 1) / (2 : ℝ) ^ n = twDyadicR n x := by
  have h2 : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  set k := Nat.ceil ((2 : ℝ) ^ n * x)
  have hkpos : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr (by
    intro h0
    have h0' : (k : ℝ) = 0 := by exact_mod_cast h0
    have hpos : (0 : ℝ) < (2 : ℝ) ^ n * x := by positivity
    linarith [Nat.le_ceil ((2 : ℝ) ^ n * x)])
  have hkle : k ≤ 4 ^ n := by
    refine Nat.ceil_le.mpr ?_
    have h4 : ((4 ^ n : ℕ) : ℝ) = (2 : ℝ) ^ n * (2 : ℝ) ^ n := by
      rw [show (4 : ℕ) = 2 * 2 by norm_num, mul_pow, Nat.cast_mul, Nat.cast_pow]; norm_num
    rw [h4]; exact mul_le_mul_of_nonneg_left hxb h2.le
  refine ⟨⟨k - 1, by omega⟩, ?_, ?_⟩
  · have hcast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by rw [Nat.cast_sub hkpos, Nat.cast_one]
    constructor
    · rw [div_lt_iff₀ h2]; dsimp only [Fin.val_mk]; rw [hcast]
      linarith [Nat.ceil_lt_add_one (a := (2 : ℝ) ^ n * x) (by positivity)]
    · rw [le_div_iff₀ h2]; dsimp only [Fin.val_mk]; rw [hcast]
      linarith [Nat.le_ceil ((2 : ℝ) ^ n * x)]
  · dsimp only [Fin.val_mk, twDyadicR]; rw [Nat.cast_sub hkpos, Nat.cast_one]; ring

/-- Value of a dyadic step kernel on points in cells `i, j`. -/
theorem stepKernel_dyadic_eq_of_mem {n : ℕ} {M : Matrix (Fin (4 ^ n)) (Fin (4 ^ n)) ℝ}
    {x y : ℝ} {i j : Fin (4 ^ n)} (hx : x ∈ dyadicCell n i) (hy : y ∈ dyadicCell n j) :
    twStepKer (dyadicCell n) M x y = M i j := by
  rw [twStepKer_def]
  rw [Finset.sum_eq_single i (fun i' _ hi' ↦ Finset.sum_eq_zero fun j' _ ↦ by
    simp [Set.indicator_of_notMem
      (Set.disjoint_left.mp (dyadicCell_pairwise_disjoint n hi'.symm) hx)])
    (fun h ↦ absurd (Finset.mem_univ i) h)]
  rw [Finset.sum_eq_single j (fun j' _ hj' ↦ by
    simp [Set.indicator_of_notMem
      (Set.disjoint_left.mp (dyadicCell_pairwise_disjoint n hj'.symm) hy)])
    (fun h ↦ absurd (Finset.mem_univ j) h)]
  simp [Set.indicator_of_mem hx, Set.indicator_of_mem hy]

/-- A dyadic step kernel vanishes whenever either argument is nonpositive. -/
theorem stepKernel_dyadic_eq_zero_of_nonpos {n : ℕ}
    {M : Matrix (Fin (4 ^ n)) (Fin (4 ^ n)) ℝ} {x y : ℝ} (h : x ≤ 0 ∨ y ≤ 0) :
    twStepKer (dyadicCell n) M x y = 0 := by
  rw [twStepKer_def]
  refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
  have hnot : ∀ t : ℝ, t ≤ 0 → ∀ k : Fin (4 ^ n), t ∉ dyadicCell n k := fun t ht k hk ↦ by
    have h0 : (0 : ℝ) ≤ (k : ℝ) / (2 : ℝ) ^ n := by positivity
    linarith [hk.1]
  rcases h with hx | hy
  · simp [Set.indicator_of_notMem (hnot x hx i)]
  · simp [Set.indicator_of_notMem (hnot y hy j)]

private lemma ae_pos_blockMeasure : ∀ᵐ p ∂twBlockMeas₁ 0, (0 : ℝ) < p.1 := by
  rw [twBlockMeas_def₁, Measure.ae_prod_iff_ae_ae
    (measurableSet_lt measurable_const measurable_fst)]
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  exact Eventually.of_forall fun _ ↦ hx

/-- Fredholm determinants on `(0, ∞)` depend only on kernel values on `(0, ∞) × (0, ∞)`. -/
theorem measureFredholmDet_congr_ae_Ioi {A B : ℝ → ℝ → ℝ}
    (h : ∀ x > 0, ∀ y > 0, A x y = B x y) :
    measureFredholmDet (volume.restrict (Ioi (0 : ℝ))) A =
      measureFredholmDet (volume.restrict (Ioi (0 : ℝ))) B := by
  rw [measureFredholmDet_def, measureFredholmDet_def]
  congr 1; funext k; congr 1
  rw [measureFredholmTerm_def, measureFredholmTerm_def]
  refine integral_congr_ae ?_
  have hae : ∀ᵐ x ∂Measure.pi (fun _ : Fin k ↦ volume.restrict (Ioi (0 : ℝ))),
      ∀ i : Fin k, 0 < x i := by
    rw [ae_all_iff]; intro i; rw [ae_iff]
    have hsub : {x : Fin k → ℝ | ¬ (0 : ℝ) < x i} =
        Set.univ.pi (Function.update (fun _ : Fin k ↦ (Set.univ : Set ℝ)) i
          {t : ℝ | ¬ (0 : ℝ) < t}) := by ext x; simp [Function.update_apply]
    rw [hsub, Measure.pi_pi]
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    rw [Function.update_self]; exact ae_iff.mp (ae_restrict_mem measurableSet_Ioi)
  filter_upwards [hae] with x hx
  congr 1; ext i j; exact h (x i) (hx i) (x j) (hx j)

/-- Fredholm determinants on `twBlockMeas₁ 0` depend only on kernel values with positive first
coordinates. -/
theorem measureFredholmDet_congr_ae_block {A B : (ℝ × Fin 2) → (ℝ × Fin 2) → ℝ}
    (h : ∀ p q : ℝ × Fin 2, 0 < p.1 → 0 < q.1 → A p q = B p q) :
    measureFredholmDet (twBlockMeas₁ 0) A = measureFredholmDet (twBlockMeas₁ 0) B := by
  rw [measureFredholmDet_def, measureFredholmDet_def]
  congr 1; funext k; congr 1
  rw [measureFredholmTerm_def, measureFredholmTerm_def]
  refine integral_congr_ae ?_
  have hae : ∀ᵐ x ∂Measure.pi (fun _ : Fin k ↦ twBlockMeas₁ 0), ∀ i : Fin k, 0 < (x i).1 := by
    rw [ae_all_iff]; intro i; rw [ae_iff]
    have hsub : {x : Fin k → ℝ × Fin 2 | ¬ (0 : ℝ) < (x i).1} =
        Set.univ.pi (Function.update (fun _ : Fin k ↦ (Set.univ : Set (ℝ × Fin 2))) i
          {p : ℝ × Fin 2 | ¬ (0 : ℝ) < p.1}) := by ext x; simp [Function.update_apply]
    rw [hsub, Measure.pi_pi]
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    rw [Function.update_self]; exact ae_iff.mp ae_pos_blockMeasure
  filter_upwards [hae] with x hx
  congr 1; ext i j; exact h (x i) (x j) (hx i) (hx j)

private lemma stepKernel_dyadic_bound {K : ℝ → ℝ → ℝ} {C α : ℝ} (hC : 0 ≤ C) (hα : 0 < α)
    (hK : ∀ x > 0, ∀ y > 0, |K x y| ≤ C * Real.exp (-α * x) * Real.exp (-α * y))
    (n : ℕ) (x y : ℝ) :
    |twStepKer (dyadicCell n)
      (Matrix.of fun i j ↦ K (((i : ℝ) + 1) / (2 : ℝ) ^ n) (((j : ℝ) + 1) / (2 : ℝ) ^ n)) x y| ≤
      (C * Real.exp (-α * x)) * Real.exp (-α * y) := by
  by_cases hx : ∃ i : Fin (4 ^ n), x ∈ dyadicCell n i
  · rcases hx with ⟨i, hxi⟩
    by_cases hy : ∃ j : Fin (4 ^ n), y ∈ dyadicCell n j
    · rcases hy with ⟨j, hyj⟩
      rw [stepKernel_dyadic_eq_of_mem hxi hyj, Matrix.of_apply]
      refine (hK _ (by positivity) _ (by positivity)).trans ?_
      have he1 : Real.exp (-α * (((i : ℝ) + 1) / (2 : ℝ) ^ n)) ≤ Real.exp (-α * x) :=
        Real.exp_le_exp.mpr (by nlinarith [hxi.2])
      have he2 : Real.exp (-α * (((j : ℝ) + 1) / (2 : ℝ) ^ n)) ≤ Real.exp (-α * y) :=
        Real.exp_le_exp.mpr (by nlinarith [hyj.2])
      gcongr
    · push Not at hy
      rw [twStepKer_def, Finset.sum_eq_zero fun i' _ ↦ Finset.sum_eq_zero fun j' _ ↦ by
        simp [Set.indicator_of_notMem (hy j')], abs_zero]; positivity
  · push Not at hx
    rw [twStepKer_def, Finset.sum_eq_zero fun i' _ ↦ Finset.sum_eq_zero fun j' _ ↦ by
      simp [Set.indicator_of_notMem (hx i')], abs_zero]; positivity

private lemma stepKernel_dyadic_tendsto {K : ℝ → ℝ → ℝ}
    (hK : ∀ x > 0, ∀ y > 0,
      Tendsto (fun n ↦ K (twDyadicR n x) (twDyadicR n y)) atTop (𝓝 (K x y))) (x y : ℝ) :
    Tendsto (fun n ↦ twStepKer (dyadicCell n)
      (Matrix.of fun i j ↦ K (((i : ℝ) + 1) / (2 : ℝ) ^ n) (((j : ℝ) + 1) / (2 : ℝ) ^ n)) x y)
      atTop (𝓝 (if 0 < x ∧ 0 < y then K x y else 0)) := by
  by_cases hpos : 0 < x ∧ 0 < y
  · rcases hpos with ⟨hx, hy⟩
    rw [ite_eq_left ⟨hx, hy⟩]
    have hev : ∀ᶠ n : ℕ in atTop, max x y ≤ (2 : ℝ) ^ n :=
      (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)).eventually_ge_atTop _
    refine (hK x hx y hy).congr' (hev.mono fun n hn ↦ ?_)
    obtain ⟨i, hxi, hti⟩ := dyadicCell_mem_iff hx ((le_max_left x y).trans hn)
    obtain ⟨j, hyj, htj⟩ := dyadicCell_mem_iff hy ((le_max_right x y).trans hn)
    dsimp only; rw [stepKernel_dyadic_eq_of_mem hxi hyj, Matrix.of_apply, hti, htj]
  · rw [ite_eq_right hpos]
    have hle : x ≤ 0 ∨ y ≤ 0 := by by_contra hc; push Not at hc; exact hpos hc
    exact tendsto_const_nhds.congr fun n ↦ (stepKernel_dyadic_eq_zero_of_nonpos hle).symm

/-- Multiplicativity of Fredholm determinants on `(0, ∞)` for dyadic-approximable kernels with
exponential factorized majorants. -/
theorem measureFredholmDet_kernelCompSub_Ioi {A B : ℝ → ℝ → ℝ} {C α : ℝ}
    (hC : 0 ≤ C) (hα : 0 < α)
    (hA_bd : ∀ x > 0, ∀ y > 0, |A x y| ≤ C * Real.exp (-α * x) * Real.exp (-α * y))
    (hB_bd : ∀ x > 0, ∀ y > 0, |B x y| ≤ C * Real.exp (-α * x) * Real.exp (-α * y))
    (hA_lim : ∀ x > 0, ∀ y > 0,
      Tendsto (fun n ↦ A (twDyadicR n x) (twDyadicR n y)) atTop (𝓝 (A x y)))
    (hB_lim : ∀ x > 0, ∀ y > 0,
      Tendsto (fun n ↦ B (twDyadicR n x) (twDyadicR n y)) atTop (𝓝 (B x y))) :
    measureFredholmDet (volume.restrict (Ioi (0 : ℝ)))
        (kernelCompSub (volume.restrict (Ioi (0 : ℝ))) A B) =
      measureFredholmDet (volume.restrict (Ioi (0 : ℝ))) A *
        measureFredholmDet (volume.restrict (Ioi (0 : ℝ))) B := by
  let clamp : (ℝ → ℝ → ℝ) → ℝ → ℝ → ℝ := fun K x y ↦ if 0 < x ∧ 0 < y then K x y else 0
  let w₁ : ℝ → ℝ := fun x ↦ C * Real.exp (-α * x)
  let w₂ : ℝ → ℝ := fun y ↦ Real.exp (-α * y)
  have hint : Integrable (fun x ↦ w₁ x * w₂ x) (volume.restrict (Ioi (0 : ℝ))) := by
    have hf : (fun x ↦ w₁ x * w₂ x) = fun x ↦ C * Real.exp (-(2 * α) * x) := funext fun x ↦ by
      dsimp only [w₁, w₂]; rw [mul_assoc, ← Real.exp_add]; congr 2; ring
    rw [hf]; exact (integrableOn_exp_mul_Ioi (a := -(2 * α)) (by linarith) 0).const_mul C
  have hmain := measureFredholmDet_kernelCompSub_of_step_approx
    (μ := volume.restrict (Ioi (0 : ℝ))) (A := clamp A) (B := clamp B)
    (w₁ := w₁) (w₂ := w₂) (fun _ ↦ by dsimp only [w₁]; positivity)
    (fun _ ↦ (Real.exp_pos _).le) hint (E := dyadicCell)
    (fun _ _ ↦ measurableSet_Ioc) dyadicCell_pairwise_disjoint
    (fun _ _ ↦ ne_of_lt (lt_of_le_of_lt (Measure.restrict_apply_le _ _) (by simp [dyadicCell])))
    (M₁ := fun n ↦ Matrix.of fun i j ↦
      A (((i : ℝ) + 1) / (2 : ℝ) ^ n) (((j : ℝ) + 1) / (2 : ℝ) ^ n))
    (M₂ := fun n ↦ Matrix.of fun i j ↦
      B (((i : ℝ) + 1) / (2 : ℝ) ^ n) (((j : ℝ) + 1) / (2 : ℝ) ^ n))
    (stepKernel_dyadic_bound hC hα hA_bd) (stepKernel_dyadic_bound hC hα hB_bd)
    (stepKernel_dyadic_tendsto hA_lim) (stepKernel_dyadic_tendsto hB_lim)
  have hcomp_eq : measureFredholmDet (volume.restrict (Ioi (0 : ℝ)))
      (kernelCompSub (volume.restrict (Ioi (0 : ℝ))) (clamp A) (clamp B)) =
      measureFredholmDet (volume.restrict (Ioi (0 : ℝ)))
        (kernelCompSub (volume.restrict (Ioi (0 : ℝ))) A B) := by
    refine measureFredholmDet_congr_ae_Ioi fun x hx y hy ↦ ?_
    rw [kernelCompSub_def, kernelCompSub_def, kernelMul_def, kernelMul_def]
    rw [show clamp A x y = A x y from ite_eq_left ⟨hx, hy⟩,
      show clamp B x y = B x y from ite_eq_left ⟨hx, hy⟩]; congr 1
    refine setIntegral_congr_fun measurableSet_Ioi fun z hz ↦ ?_
    simp [clamp, hx, hy, hz.out]
  rw [← hcomp_eq, hmain,
    measureFredholmDet_congr_ae_Ioi (A := clamp A) (B := A)
      (fun x hx y hy ↦ ite_eq_left ⟨hx, hy⟩),
    measureFredholmDet_congr_ae_Ioi (A := clamp B) (B := B)
      (fun x hx y hy ↦ ite_eq_left ⟨hx, hy⟩)]

/-- Multiplicativity of Fredholm determinants on `twBlockMeas₁ 0` for dyadic-approximable
`2 × 2` block kernels with exponential factorized majorants. -/
theorem measureFredholmDet_kernelCompSub_block
    {A B : (ℝ × Fin 2) → (ℝ × Fin 2) → ℝ} {C α : ℝ} (hC : 0 ≤ C) (hα : 0 < α)
    (hA_bd : ∀ p q : ℝ × Fin 2, 0 < p.1 → 0 < q.1 →
      |A p q| ≤ C * Real.exp (-α * p.1) * Real.exp (-α * q.1))
    (hB_bd : ∀ p q : ℝ × Fin 2, 0 < p.1 → 0 < q.1 →
      |B p q| ≤ C * Real.exp (-α * p.1) * Real.exp (-α * q.1))
    (hA_lim : ∀ a b : Fin 2, ∀ x > 0, ∀ y > 0,
      Tendsto (fun n ↦ A (twDyadicR n x, a) (twDyadicR n y, b)) atTop (𝓝 (A (x, a) (y, b))))
    (hB_lim : ∀ a b : Fin 2, ∀ x > 0, ∀ y > 0,
      Tendsto (fun n ↦ B (twDyadicR n x, a) (twDyadicR n y, b)) atTop (𝓝 (B (x, a) (y, b)))) :
    measureFredholmDet (twBlockMeas₁ 0) (kernelCompSub (twBlockMeas₁ 0) A B) =
      measureFredholmDet (twBlockMeas₁ 0) A * measureFredholmDet (twBlockMeas₁ 0) B := by
  let clamp : ((ℝ × Fin 2) → (ℝ × Fin 2) → ℝ) → (ℝ × Fin 2) → (ℝ × Fin 2) → ℝ :=
    fun K p q ↦ if 0 < p.1 ∧ 0 < q.1 then K p q else 0
  let w₁ : ℝ × Fin 2 → ℝ := fun p ↦ C * Real.exp (-α * p.1)
  let w₂ : ℝ × Fin 2 → ℝ := fun q ↦ Real.exp (-α * q.1)
  let e : ∀ n, Fin (4 ^ n) × Fin 2 ≃ Fin (4 ^ n * 2) := fun _ ↦ finProdFinEquiv
  let E : ∀ n, Fin (4 ^ n * 2) → Set (ℝ × Fin 2) := fun n k ↦
    dyadicCell n ((e n).symm k).1 ×ˢ {((e n).symm k).2}
  have hEd : ∀ n, Pairwise (fun k l ↦ Disjoint (E n k) (E n l)) := fun n k l hkl ↦ by
    dsimp only; rw [Set.disjoint_iff]; rintro ⟨x, a⟩ ⟨⟨hx1, ha1⟩, ⟨hx2, ha2⟩⟩
    have ha : ((e n).symm k).2 = ((e n).symm l).2 := by simpa using ha1.symm.trans ha2
    have hi : ((e n).symm k).1 = ((e n).symm l).1 := by
      by_contra hne
      exact Set.disjoint_left.mp (dyadicCell_pairwise_disjoint n hne) hx1 hx2
    exact hkl ((e n).symm.injective (Prod.ext hi ha))
  let mkM : ((ℝ × Fin 2) → (ℝ × Fin 2) → ℝ) → ∀ n,
      Matrix (Fin (4 ^ n * 2)) (Fin (4 ^ n * 2)) ℝ := fun K n k l ↦
    K (((((e n).symm k).1 : ℝ) + 1) / (2 : ℝ) ^ n, ((e n).symm k).2)
      (((((e n).symm l).1 : ℝ) + 1) / (2 : ℝ) ^ n, ((e n).symm l).2)
  have hstep_mem : ∀ (K : (ℝ × Fin 2) → (ℝ × Fin 2) → ℝ) (n : ℕ) (p q : ℝ × Fin 2)
      {i j : Fin (4 ^ n)} (hp : p.1 ∈ dyadicCell n i) (hq : q.1 ∈ dyadicCell n j),
      twStepKer (E n) (mkM K n) p q =
        K (((i : ℝ) + 1) / (2 : ℝ) ^ n, p.2) (((j : ℝ) + 1) / (2 : ℝ) ^ n, q.2) :=
    fun K n p q i j hp hq ↦ by
      let k₀ := e n (i, p.2); let l₀ := e n (j, q.2)
      have hpk : p ∈ E n k₀ := by simp [E, k₀, hp]
      have hql : q ∈ E n l₀ := by simp [E, l₀, hq]
      rw [twStepKer_def, Finset.sum_eq_single k₀ (fun k _ hk ↦ Finset.sum_eq_zero fun l _ ↦ by
        simp [Set.indicator_of_notMem (Set.disjoint_left.mp (hEd n hk.symm) hpk)])
        (fun h ↦ absurd (Finset.mem_univ k₀) h),
        Finset.sum_eq_single l₀ (fun l _ hl ↦ by
          simp [Set.indicator_of_notMem (Set.disjoint_left.mp (hEd n hl.symm) hql)])
          (fun h ↦ absurd (Finset.mem_univ l₀) h)]
      simp [Set.indicator_of_mem hpk, Set.indicator_of_mem hql, mkM, k₀, l₀]
  have hstep_bd : ∀ (K : (ℝ × Fin 2) → (ℝ × Fin 2) → ℝ)
      (hK : ∀ p q : ℝ × Fin 2, 0 < p.1 → 0 < q.1 →
        |K p q| ≤ C * Real.exp (-α * p.1) * Real.exp (-α * q.1))
      (n : ℕ) (p q : ℝ × Fin 2), |twStepKer (E n) (mkM K n) p q| ≤ w₁ p * w₂ q :=
    fun K hK n p q ↦ by
      by_cases hp : ∃ i : Fin (4 ^ n), p.1 ∈ dyadicCell n i
      · rcases hp with ⟨i, hpi⟩
        by_cases hq : ∃ j : Fin (4 ^ n), q.1 ∈ dyadicCell n j
        · rcases hq with ⟨j, hqj⟩
          rw [hstep_mem K n p q hpi hqj]
          refine (hK _ _ (by positivity) (by positivity)).trans ?_
          have he1 : Real.exp (-α * (((i : ℝ) + 1) / (2 : ℝ) ^ n)) ≤ Real.exp (-α * p.1) :=
            Real.exp_le_exp.mpr (by nlinarith [hpi.2])
          have he2 : Real.exp (-α * (((j : ℝ) + 1) / (2 : ℝ) ^ n)) ≤ Real.exp (-α * q.1) :=
            Real.exp_le_exp.mpr (by nlinarith [hqj.2])
          dsimp only [w₁, w₂]; gcongr
        · push Not at hq
          rw [twStepKer_def, Finset.sum_eq_zero fun k _ ↦ Finset.sum_eq_zero fun l _ ↦ by
            simp [Set.indicator_of_notMem (fun h : q ∈ E n l ↦ hq _ h.1)], abs_zero]
          dsimp only [w₁, w₂]; positivity
      · push Not at hp
        rw [twStepKer_def, Finset.sum_eq_zero fun k _ ↦ Finset.sum_eq_zero fun l _ ↦ by
          simp [Set.indicator_of_notMem (fun h : p ∈ E n k ↦ hp _ h.1)], abs_zero]
        dsimp only [w₁, w₂]; positivity
  have hstep_lim : ∀ (K : (ℝ × Fin 2) → (ℝ × Fin 2) → ℝ)
      (hK : ∀ a b : Fin 2, ∀ x > 0, ∀ y > 0,
        Tendsto (fun n ↦ K (twDyadicR n x, a) (twDyadicR n y, b)) atTop (𝓝 (K (x, a) (y, b))))
      (p q : ℝ × Fin 2),
      Tendsto (fun n ↦ twStepKer (E n) (mkM K n) p q) atTop (𝓝 (clamp K p q)) :=
    fun K hK p q ↦ by
      by_cases hpos : 0 < p.1 ∧ 0 < q.1
      · rcases hpos with ⟨hp, hq⟩
        rw [show clamp K p q = K p q from ite_eq_left ⟨hp, hq⟩]
        have hev : ∀ᶠ n : ℕ in atTop, max p.1 q.1 ≤ (2 : ℝ) ^ n :=
          (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)).eventually_ge_atTop _
        refine (hK p.2 q.2 p.1 hp q.1 hq).congr' (hev.mono fun n hn ↦ ?_)
        obtain ⟨i, hpi, hti⟩ := dyadicCell_mem_iff hp ((le_max_left _ _).trans hn)
        obtain ⟨j, hqj, htj⟩ := dyadicCell_mem_iff hq ((le_max_right _ _).trans hn)
        dsimp only; rw [hstep_mem K n p q hpi hqj, hti, htj]
      · rw [show clamp K p q = 0 from ite_eq_right hpos]
        have hle : p.1 ≤ 0 ∨ q.1 ≤ 0 := by by_contra hc; push Not at hc; exact hpos hc
        refine tendsto_const_nhds.congr fun n ↦ ?_
        symm; rw [twStepKer_def]
        refine Finset.sum_eq_zero fun k _ ↦ Finset.sum_eq_zero fun l _ ↦ ?_
        rcases hle with hp | hq
        · have hnot : p ∉ E n k := fun h ↦ by
            have h0 : (0 : ℝ) ≤ (((e n).symm k).1 : ℝ) / (2 : ℝ) ^ n := by positivity
            linarith [h.1.1]
          simp [Set.indicator_of_notMem hnot]
        · have hnot : q ∉ E n l := fun h ↦ by
            have h0 : (0 : ℝ) ≤ (((e n).symm l).1 : ℝ) / (2 : ℝ) ^ n := by positivity
            linarith [h.1.1]
          simp [Set.indicator_of_notMem hnot]
  have hint : Integrable (fun p : ℝ × Fin 2 ↦ w₁ p * w₂ p) (twBlockMeas₁ 0) := by
    rw [twBlockMeas_def₁]
    have h1 : Integrable (fun x : ℝ ↦ C * Real.exp (-(2 * α) * x))
        (volume.restrict (Ioi (0 : ℝ))) :=
      (integrableOn_exp_mul_Ioi (a := -(2 * α)) (by linarith) 0).const_mul C
    refine (h1.mul_prod (integrable_const (1 : ℝ))).congr (Eventually.of_forall fun p ↦ ?_)
    dsimp only [w₁, w₂]; rw [mul_one, mul_assoc, ← Real.exp_add]; congr 2; ring
  have hmain := measureFredholmDet_kernelCompSub_of_step_approx
    (μ := twBlockMeas₁ 0) (A := clamp A) (B := clamp B) (w₁ := w₁) (w₂ := w₂)
    (fun _ ↦ by dsimp only [w₁]; positivity) (fun _ ↦ (Real.exp_pos _).le) hint (E := E)
    (fun n k ↦ measurableSet_Ioc.prod (measurableSet_singleton _)) hEd
    (fun n k ↦ by
      rw [twBlockMeas_def₁, Measure.prod_prod]
      have hfin : (volume.restrict (Ioi (0 : ℝ))) (dyadicCell n ((e n).symm k).1) ≠ ⊤ :=
        ne_of_lt (lt_of_le_of_lt (Measure.restrict_apply_le _ _) (by simp [dyadicCell]))
      exact ENNReal.mul_ne_top hfin (by simp))
    (M₁ := mkM A) (M₂ := mkM B) (hstep_bd A hA_bd) (hstep_bd B hB_bd)
    (hstep_lim A hA_lim) (hstep_lim B hB_lim)
  have hcomp_eq : measureFredholmDet (twBlockMeas₁ 0)
      (kernelCompSub (twBlockMeas₁ 0) (clamp A) (clamp B)) =
      measureFredholmDet (twBlockMeas₁ 0) (kernelCompSub (twBlockMeas₁ 0) A B) := by
    refine measureFredholmDet_congr_ae_block fun p q hp hq ↦ ?_
    rw [kernelCompSub_def, kernelCompSub_def, kernelMul_def, kernelMul_def]
    rw [show clamp A p q = A p q from ite_eq_left ⟨hp, hq⟩,
      show clamp B p q = B p q from ite_eq_left ⟨hp, hq⟩]; congr 1
    refine integral_congr_ae ?_
    filter_upwards [ae_pos_blockMeasure] with r hr
    simp [clamp, hp, hq, hr]
  rw [← hcomp_eq, hmain,
    measureFredholmDet_congr_ae_block (A := clamp A) (B := A)
      (fun p q hp hq ↦ ite_eq_left ⟨hp, hq⟩),
    measureFredholmDet_congr_ae_block (A := clamp B) (B := B)
      (fun p q hp hq ↦ ite_eq_left ⟨hp, hq⟩)]

/-! ### Section 2: Block-Triangular and Finite-Rank Fredholm Determinants -/

/-- A strictly lower-triangular `2 × 2` block kernel has Fredholm determinant `1`. -/
theorem measureFredholmDet_strictLower_block {K : (ℝ × Fin 2) → (ℝ × Fin 2) → ℝ}
    (hK : ∀ p q, p.2 = 0 ∨ q.2 = 1 → K p q = 0) :
    measureFredholmDet (twBlockMeas₁ 0) K = 1 := by
  rw [measureFredholmDet_def, tsum_eq_single 0]
  · simp
  · intro k hk
    rw [measureFredholmTerm_def]
    rcases Nat.exists_eq_succ_of_ne_zero hk with ⟨m, rfl⟩
    have hdet : ∀ x : Fin (m + 1) → ℝ × Fin 2,
        (Matrix.of fun i j ↦ K (x i) (x j)).det = 0 := fun x ↦ by
      by_cases h0 : ∃ i : Fin (m + 1), (x i).2 = 0
      · rcases h0 with ⟨i, hi⟩
        exact Matrix.det_eq_zero_of_row_eq_zero i fun j ↦ hK _ _ (Or.inl hi)
      · push Not at h0
        exact Matrix.det_eq_zero_of_column_eq_zero (0 : Fin (m + 1)) fun i ↦
          hK _ _ (Or.inr (by have := h0 0; omega))
    simp_rw [hdet]; rw [integral_zero, mul_zero]

/-- A strictly upper-triangular `2 × 2` block kernel has Fredholm determinant `1`. -/
theorem measureFredholmDet_strictUpper_block {K : (ℝ × Fin 2) → (ℝ × Fin 2) → ℝ}
    (hK : ∀ p q, p.2 = 1 ∨ q.2 = 0 → K p q = 0) :
    measureFredholmDet (twBlockMeas₁ 0) K = 1 := by
  rw [measureFredholmDet_def, tsum_eq_single 0]
  · simp
  · intro k hk
    rw [measureFredholmTerm_def]
    rcases Nat.exists_eq_succ_of_ne_zero hk with ⟨m, rfl⟩
    have hdet : ∀ x : Fin (m + 1) → ℝ × Fin 2,
        (Matrix.of fun i j ↦ K (x i) (x j)).det = 0 := fun x ↦ by
      by_cases h1 : ∃ i : Fin (m + 1), (x i).2 = 1
      · rcases h1 with ⟨i, hi⟩
        exact Matrix.det_eq_zero_of_row_eq_zero i fun j ↦ hK _ _ (Or.inl hi)
      · push Not at h1
        exact Matrix.det_eq_zero_of_column_eq_zero (0 : Fin (m + 1)) fun i ↦
          hK _ _ (Or.inr (by have := h1 0; omega))
    simp_rw [hdet]; rw [integral_zero, mul_zero]

/-- A block kernel supported on a single diagonal block `(c, c)` has the same Fredholm determinant
as its scalar kernel on `(0, ∞)`. -/
theorem measureFredholmDet_blockDiag_single (c : Fin 2) {W : ℝ → ℝ → ℝ}
    {K : (ℝ × Fin 2) → (ℝ × Fin 2) → ℝ} {C α : ℝ} (hC : 0 ≤ C) (hα : 0 < α)
    (hK : ∀ p q, 0 < p.1 → 0 < q.1 → K p q = if p.2 = c ∧ q.2 = c then W p.1 q.1 else 0)
    (hW_bd : ∀ x > 0, ∀ y > 0, |W x y| ≤ C * Real.exp (-α * x) * Real.exp (-α * y))
    (hW_lim : ∀ x > 0, ∀ y > 0,
      Tendsto (fun n ↦ W (twDyadicR n x) (twDyadicR n y)) atTop (𝓝 (W x y))) :
    measureFredholmDet (twBlockMeas₁ 0) K =
      measureFredholmDet (volume.restrict (Ioi (0 : ℝ))) W := by
  let Ec : ∀ n, Fin (4 ^ n) → Set (ℝ × Fin 2) := fun n i ↦ dyadicCell n i ×ˢ {c}
  let M : ∀ n, Matrix (Fin (4 ^ n)) (Fin (4 ^ n)) ℝ := fun n ↦
    Matrix.of fun i j ↦ W (((i : ℝ) + 1) / (2 : ℝ) ^ n) (((j : ℝ) + 1) / (2 : ℝ) ^ n)
  let clampW : ℝ → ℝ → ℝ := fun x y ↦ if 0 < x ∧ 0 < y then W x y else 0
  let clampK : (ℝ × Fin 2) → (ℝ × Fin 2) → ℝ := fun p q ↦
    if 0 < p.1 ∧ 0 < q.1 ∧ p.2 = c ∧ q.2 = c then W p.1 q.1 else 0
  have hEd : ∀ n, Pairwise (fun i j ↦ Disjoint (Ec n i) (Ec n j)) := fun n i j hij ↦ by
    dsimp only; rw [Set.disjoint_iff]; rintro ⟨x, _⟩ ⟨⟨h1, _⟩, ⟨h2, _⟩⟩
    exact Set.disjoint_left.mp (dyadicCell_pairwise_disjoint n hij) h1 h2
  have hstep_eq : ∀ n, measureFredholmDet (twBlockMeas₁ 0) (twStepKer (Ec n) (M n)) =
      measureFredholmDet (volume.restrict (Ioi (0 : ℝ))) (twStepKer (dyadicCell n) (M n)) :=
    fun n ↦ by
      have h1 := measureFredholmDet_step (μ := twBlockMeas₁ 0) (E := Ec n)
        (fun i ↦ measurableSet_Ioc.prod (measurableSet_singleton c)) (hEd n)
        (fun i ↦ by
          rw [twBlockMeas_def₁, Measure.prod_prod]
          exact ENNReal.mul_ne_top
            (ne_of_lt (lt_of_le_of_lt (Measure.restrict_apply_le _ _) (by simp [dyadicCell])))
            (by simp)) (M n)
      have h2 := measureFredholmDet_step (μ := volume.restrict (Ioi (0 : ℝ))) (E := dyadicCell n)
        (fun i ↦ measurableSet_Ioc) (dyadicCell_pairwise_disjoint n)
        (fun i ↦ ne_of_lt (lt_of_le_of_lt (Measure.restrict_apply_le _ _) (by simp [dyadicCell])))
        (M n)
      rw [h1, h2]; congr 2; ext i j; simp [twBlockMeas_def₁, Measure.prod_prod, Ec]
  have hstep_rel : ∀ n p q, twStepKer (Ec n) (M n) p q =
      if p.2 = c ∧ q.2 = c then twStepKer (dyadicCell n) (M n) p.1 q.1 else 0 := fun n p q ↦ by
    rw [twStepKer_def, twStepKer_def]
    by_cases hc : p.2 = c ∧ q.2 = c
    · rw [ite_eq_left hc]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      have h1 : (Ec n i).indicator (1 : ℝ × Fin 2 → ℝ) p = (dyadicCell n i).indicator 1 p.1 := by
        by_cases hx : p.1 ∈ dyadicCell n i <;> simp [Ec, hx, hc.1]
      have h2 : (Ec n j).indicator (1 : ℝ × Fin 2 → ℝ) q = (dyadicCell n j).indicator 1 q.1 := by
        by_cases hy : q.1 ∈ dyadicCell n j <;> simp [Ec, hy, hc.2]
      rw [h1, h2]
    · rw [ite_eq_right hc]
      refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
      by_cases hp : p.2 = c
      · simp [Ec, show q.2 ≠ c from fun h ↦ hc ⟨hp, h⟩]
      · simp [Ec, hp]
  have hSmW : ∀ n, Measurable (Function.uncurry (twStepKer (dyadicCell n) (M n))) := fun n ↦ by
    have hfun : Function.uncurry (twStepKer (dyadicCell n) (M n)) =
        fun p : ℝ × ℝ ↦ ∑ i : Fin (4 ^ n), ∑ j : Fin (4 ^ n),
          M n i j * (dyadicCell n i).indicator 1 p.1 * (dyadicCell n j).indicator 1 p.2 :=
      funext fun ⟨x, y⟩ ↦ twStepKer_def _ _ _ _
    rw [hfun]
    exact Finset.measurable_sum _ fun i _ ↦ Finset.measurable_sum _ fun j _ ↦
      (((measurable_const.indicator measurableSet_Ioc).comp measurable_fst).const_mul _).mul
        ((measurable_const.indicator measurableSet_Ioc).comp measurable_snd)
  have hSmK : ∀ n, Measurable (Function.uncurry (twStepKer (Ec n) (M n))) := fun n ↦ by
    have hfun : Function.uncurry (twStepKer (Ec n) (M n)) =
        fun p : (ℝ × Fin 2) × (ℝ × Fin 2) ↦ ∑ i : Fin (4 ^ n), ∑ j : Fin (4 ^ n),
          M n i j * (Ec n i).indicator 1 p.1 * (Ec n j).indicator 1 p.2 :=
      funext fun ⟨x, y⟩ ↦ twStepKer_def _ _ _ _
    rw [hfun]
    exact Finset.measurable_sum _ fun i _ ↦ Finset.measurable_sum _ fun j _ ↦
      (((measurable_const.indicator
        (measurableSet_Ioc.prod (measurableSet_singleton c))).comp measurable_fst).const_mul _).mul
        ((measurable_const.indicator
          (measurableSet_Ioc.prod (measurableSet_singleton c))).comp measurable_snd)
  have hintW : Integrable (fun x : ℝ ↦ (C * Real.exp (-α * x)) * Real.exp (-α * x))
      (volume.restrict (Ioi (0 : ℝ))) := by
    have hf : (fun x : ℝ ↦ (C * Real.exp (-α * x)) * Real.exp (-α * x)) =
        fun x ↦ C * Real.exp (-(2 * α) * x) := funext fun x ↦ by
      rw [mul_assoc, ← Real.exp_add]; congr 2; ring
    rw [hf]; exact (integrableOn_exp_mul_Ioi (a := -(2 * α)) (by linarith) 0).const_mul C
  have hintK : Integrable (fun p : ℝ × Fin 2 ↦ (C * Real.exp (-α * p.1)) * Real.exp (-α * p.1))
      (twBlockMeas₁ 0) := by
    rw [twBlockMeas_def₁]
    exact (hintW.mul_prod (integrable_const (1 : ℝ))).congr (Eventually.of_forall fun p ↦ by simp)
  have hlimW := tendsto_measureFredholmDet_of_dominated
    (K := fun n ↦ twStepKer (dyadicCell n) (M n)) (K₀ := clampW) hSmW
    (fun _ ↦ by positivity) (fun _ ↦ (Real.exp_pos _).le)
    (fun n x y ↦ stepKernel_dyadic_bound hC hα hW_bd n x y) hintW
    (fun x y ↦ stepKernel_dyadic_tendsto hW_lim x y)
  have hlimK := tendsto_measureFredholmDet_of_dominated
    (K := fun n ↦ twStepKer (Ec n) (M n)) (K₀ := clampK) hSmK
    (fun _ ↦ by positivity) (fun _ ↦ (Real.exp_pos _).le)
    (fun n p q ↦ by
      rw [hstep_rel]; split_ifs
      · exact stepKernel_dyadic_bound hC hα hW_bd n p.1 q.1
      · rw [abs_zero]; positivity)
    hintK (fun p q ↦ by
      simp_rw [hstep_rel]
      by_cases hc : p.2 = c ∧ q.2 = c
      · simp only [ite_eq_left hc]
        have hcl : clampK p q = clampW p.1 q.1 := by
          dsimp only [clampK, clampW]; by_cases h : 0 < p.1 ∧ 0 < q.1 <;> simp [h, hc]
        rw [hcl]; exact stepKernel_dyadic_tendsto hW_lim p.1 q.1
      · simp only [ite_eq_right hc]
        rw [show clampK p q = 0 from ite_eq_right fun h ↦ hc ⟨h.2.2.1, h.2.2.2⟩]
        exact tendsto_const_nhds)
  have h1 := tendsto_nhds_unique (hlimK.congr hstep_eq) hlimW
  rw [← measureFredholmDet_congr_ae_block (A := clampK) (B := K) (fun p q hp hq ↦ by
      rw [hK p q hp hq]; dsimp only [clampK]
      by_cases hc : p.2 = c ∧ q.2 = c <;> simp [hp, hq, hc]),
    h1, measureFredholmDet_congr_ae_Ioi (A := clampW) (B := W)
      (fun x hx y hy ↦ ite_eq_left ⟨hx, hy⟩)]

private lemma det_eq_zero_of_two_rows_dep {k : ℕ} {M : Matrix (Fin k) (Fin k) ℝ}
    {i0 i1 : Fin k} (hne : i0 ≠ i1) {r : ℝ} (h : ∀ j : Fin k, r * M i0 j - M i1 j = 0) :
    M.det = 0 := by
  let w : Fin k → ℝ := Function.update (Function.update 0 i0 r) i1 (-1)
  have hw : w ≠ 0 := by intro h0; have := congrFun h0 i1; simp [w] at this
  refine Matrix.exists_vecMul_eq_zero_iff.mp ⟨w, hw, ?_⟩
  ext j
  rw [Matrix.vecMul, dotProduct, ← Finset.add_sum_erase _ _ (Finset.mem_univ i0)]
  have hm1 : i1 ∈ Finset.univ.erase i0 := Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ _⟩
  rw [← Finset.add_sum_erase _ _ hm1]
  have hrest : ∑ i ∈ (Finset.univ.erase i0).erase i1, w i * M i j = 0 :=
    Finset.sum_eq_zero fun i hi ↦ by
      simp only [Finset.mem_erase] at hi; simp [w, hi.1, hi.2.1]
  rw [hrest, add_zero]; simp only [w, Function.update_apply, hne, ↓reduceIte, Pi.zero_apply]
  linear_combination h j

/-- Fredholm determinant of a rank-1 kernel `a ⊗ b` equals `1 - ∫ a * b ∂μ`. -/
theorem measureFredholmDet_rank1 {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [SigmaFinite μ] {a b : α → ℝ} :
    measureFredholmDet μ (fun x y ↦ a x * b y) = 1 - ∫ x, a x * b x ∂μ := by
  rw [measureFredholmDet_def]
  have hzero : ∀ k : ℕ, 2 ≤ k → measureFredholmTerm μ (fun x y ↦ a x * b y) k = 0 := fun k hk ↦ by
    rw [measureFredholmTerm_def]
    have hdet : ∀ x : Fin k → α, (Matrix.of fun i j ↦ a (x i) * b (x j)).det = 0 := fun x ↦ by
      let i0 : Fin k := ⟨0, by omega⟩; let i1 : Fin k := ⟨1, by omega⟩
      have hne : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
      by_cases ha0 : a (x i0) = 0
      · exact Matrix.det_eq_zero_of_row_eq_zero i0 fun j ↦ by simp [ha0]
      · exact det_eq_zero_of_two_rows_dep hne (r := a (x i1) / a (x i0)) fun j ↦ by
          simp only [Matrix.of_apply]; field_simp [ha0]; ring
    simp_rw [hdet]; exact integral_zero _ _
  rw [tsum_eq_sum (s := {0, 1}) fun k hk ↦ by
    have hk2 : 2 ≤ k := by simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk; omega
    rw [hzero k hk2, mul_zero]]
  simp [measureFredholmTerm_one, sub_eq_add_neg]

private lemma det_rank2_zero {k : ℕ} (hk : 3 ≤ k) (u₁ u₂ v₁ v₂ : Fin k → ℝ) :
    (Matrix.of fun i j ↦ u₁ i * v₁ j + u₂ i * v₂ j).det = 0 := by
  let M : Matrix (Fin k) (Fin k) ℝ := Matrix.of fun i j ↦ u₁ i * v₁ j + u₂ i * v₂ j
  let i0 : Fin k := ⟨0, by omega⟩; let i1 : Fin k := ⟨1, by omega⟩; let i2 : Fin k := ⟨2, by omega⟩
  have h01 : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
  have h02 : i0 ≠ i2 := by simp [i0, i2, Fin.ext_iff]
  have h12 : i1 ≠ i2 := by simp [i1, i2, Fin.ext_iff]
  let c0 : ℝ := u₁ i1 * u₂ i2 - u₁ i2 * u₂ i1
  let c1 : ℝ := u₁ i2 * u₂ i0 - u₁ i0 * u₂ i2
  let c2 : ℝ := u₁ i0 * u₂ i1 - u₁ i1 * u₂ i0
  have hlin1 : c0 * u₁ i0 + c1 * u₁ i1 + c2 * u₁ i2 = 0 := by dsimp only [c0, c1, c2]; ring
  have hlin2 : c0 * u₂ i0 + c1 * u₂ i1 + c2 * u₂ i2 = 0 := by dsimp only [c0, c1, c2]; ring
  by_cases hc : c0 = 0 ∧ c1 = 0 ∧ c2 = 0
  · rcases hc with ⟨_, _, hc2⟩
    by_cases h0 : u₁ i0 = 0 ∧ u₂ i0 = 0
    · exact Matrix.det_eq_zero_of_row_eq_zero i0 fun j ↦ by simp [h0.1, h0.2]
    · by_cases h1 : u₁ i0 = 0
      · have hu2 : u₂ i0 ≠ 0 := fun h2 ↦ h0 ⟨h1, h2⟩
        have hu11 : u₁ i1 = 0 := by
          have hm : u₁ i1 * u₂ i0 = 0 := by
            dsimp only [c2] at hc2; rw [h1, zero_mul] at hc2; linarith
          exact (mul_eq_zero.mp hm).resolve_right hu2
        exact det_eq_zero_of_two_rows_dep h01 (r := u₂ i1 / u₂ i0) fun j ↦ by
          simp only [Matrix.of_apply, h1, hu11, zero_mul, zero_add]; field_simp [hu2]; ring
      · exact det_eq_zero_of_two_rows_dep h01 (r := u₁ i1 / u₁ i0) fun j ↦ by
          simp only [Matrix.of_apply]
          have hdet2 : u₁ i0 * u₂ i1 = u₁ i1 * u₂ i0 := by dsimp only [c2] at hc2; linarith
          field_simp [h1]; linear_combination -v₂ j * hdet2
  · have hsum : ∀ j : Fin k, c0 * M i0 j + c1 * M i1 j + c2 * M i2 j = 0 := fun j ↦ by
      simp only [M, Matrix.of_apply]; linear_combination v₁ j * hlin1 + v₂ j * hlin2
    let w : Fin k → ℝ := Function.update (Function.update (Function.update 0 i0 c0) i1 c1) i2 c2
    have hw_ne : w ≠ 0 := by
      intro h0
      have e0 := congrFun h0 i0; have e1 := congrFun h0 i1; have e2 := congrFun h0 i2
      simp only [w, Function.update_apply, h02, h12, h01, ↓reduceIte, Pi.zero_apply] at e0 e1 e2
      exact hc ⟨e0, e1, e2⟩
    have hmul : Matrix.vecMul w M = 0 := by
      ext j
      rw [Matrix.vecMul, dotProduct, ← Finset.add_sum_erase _ _ (Finset.mem_univ i0)]
      have hm1 : i1 ∈ Finset.univ.erase i0 := Finset.mem_erase.mpr ⟨h01.symm, Finset.mem_univ _⟩
      rw [← Finset.add_sum_erase _ _ hm1]
      have hm2 : i2 ∈ (Finset.univ.erase i0).erase i1 :=
        Finset.mem_erase.mpr ⟨h12.symm, Finset.mem_erase.mpr ⟨h02.symm, Finset.mem_univ _⟩⟩
      rw [← Finset.add_sum_erase _ _ hm2]
      have hrest : ∑ i ∈ ((Finset.univ.erase i0).erase i1).erase i2, w i * M i j = 0 :=
        Finset.sum_eq_zero fun i hi ↦ by
          simp only [Finset.mem_erase] at hi; simp [w, hi.1, hi.2.1, hi.2.2.1]
      rw [hrest, add_zero]
      simp only [w, Function.update_apply, h02, h12, h01, ↓reduceIte, Pi.zero_apply]
      linear_combination hsum j
    exact Matrix.exists_vecMul_eq_zero_iff.mp ⟨w, hw_ne, hmul⟩

/-- Fredholm determinant of a rank-2 kernel `a₁ ⊗ b₁ + a₂ ⊗ b₂` equals the Sylvester `2 × 2`
determinant `(1 - ⟨a₁, b₁⟩)(1 - ⟨a₂, b₂⟩) - ⟨a₁, b₂⟩⟨a₂, b₁⟩`. -/
theorem measureFredholmDet_rank2 {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [SigmaFinite μ] {a₁ a₂ b₁ b₂ : α → ℝ}
    (h11 : Integrable (fun x ↦ a₁ x * b₁ x) μ) (h12 : Integrable (fun x ↦ a₁ x * b₂ x) μ)
    (h21 : Integrable (fun x ↦ a₂ x * b₁ x) μ) (h22 : Integrable (fun x ↦ a₂ x * b₂ x) μ) :
    measureFredholmDet μ (fun x y ↦ a₁ x * b₁ y + a₂ x * b₂ y) =
      (1 - ∫ x, a₁ x * b₁ x ∂μ) * (1 - ∫ x, a₂ x * b₂ x ∂μ) -
        (∫ x, a₁ x * b₂ x ∂μ) * (∫ x, a₂ x * b₁ x ∂μ) := by
  let K : α → α → ℝ := fun x y ↦ a₁ x * b₁ y + a₂ x * b₂ y
  rw [measureFredholmDet_def]
  have hzero : ∀ k : ℕ, 3 ≤ k → measureFredholmTerm μ K k = 0 := fun k hk ↦ by
    rw [measureFredholmTerm_def]
    simp_rw [show ∀ x : Fin k → α, (Matrix.of fun i j ↦ K (x i) (x j)).det = 0 from fun x ↦
      det_rank2_zero hk (a₁ ∘ x) (a₂ ∘ x) (b₁ ∘ x) (b₂ ∘ x)]
    exact integral_zero _ _
  rw [tsum_eq_sum (s := {0, 1, 2}) fun k hk ↦ by
    have hk3 : 3 ≤ k := by simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk; omega
    rw [hzero k hk3, mul_zero]]
  have h0 : (-1 : ℝ) ^ 0 / ((0 : ℕ).factorial : ℝ) * measureFredholmTerm μ K 0 = 1 := by simp
  have h1 : (-1 : ℝ) ^ 1 / ((1 : ℕ).factorial : ℝ) * measureFredholmTerm μ K 1 =
      -(∫ x, a₁ x * b₁ x ∂μ) - ∫ x, a₂ x * b₂ x ∂μ := by
    rw [measureFredholmTerm_one, integral_add h11 h22]; norm_num; ring
  have h2 : measureFredholmTerm μ K 2 =
      2 * ((∫ x, a₁ x * b₁ x ∂μ) * (∫ x, a₂ x * b₂ x ∂μ) -
        (∫ x, a₁ x * b₂ x ∂μ) * (∫ x, a₂ x * b₁ x ∂μ)) := by
    rw [measureFredholmTerm_def]
    let e2 : (Fin 2 → α) ≃ᵐ α × α := MeasurableEquiv.finTwoArrow
    have hmp : MeasurePreserving e2 (Measure.pi fun _ : Fin 2 ↦ μ) (μ.prod μ) :=
      measurePreserving_finTwoArrow μ
    have hdet2 : ∀ p : α × α,
        (Matrix.of fun i j : Fin 2 ↦ K (e2.symm p i) (e2.symm p j)).det =
          (a₁ p.1 * b₁ p.1) * (a₂ p.2 * b₂ p.2) + (a₂ p.1 * b₂ p.1) * (a₁ p.2 * b₁ p.2) -
          (a₁ p.1 * b₂ p.1) * (a₂ p.2 * b₁ p.2) - (a₂ p.1 * b₁ p.1) * (a₁ p.2 * b₂ p.2) := by
      rintro ⟨x, y⟩; rw [Matrix.det_fin_two]
      simp only [Matrix.of_apply, K, e2, MeasurableEquiv.finTwoArrow_symm_apply,
        Fin.cons_zero, Fin.cons_one]; ring
    have hcomp : ∫ x, (Matrix.of fun i j : Fin 2 ↦ K (x i) (x j)).det
        ∂Measure.pi (fun _ : Fin 2 ↦ μ) =
        ∫ p, (Matrix.of fun i j : Fin 2 ↦ K (e2.symm p i) (e2.symm p j)).det ∂μ.prod μ := by
      rw [← hmp.integral_comp']
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      simp only [e2.symm_apply_apply]
    rw [hcomp]; simp_rw [hdet2]
    have i1 := h11.mul_prod h22; have i2 := h22.mul_prod h11
    have i3 := h12.mul_prod h21; have i4 := h21.mul_prod h12
    have hsub1 := integral_sub ((i1.add i2).sub i3) i4
    have hsub2 := integral_sub (i1.add i2) i3
    have hadd := integral_add i1 i2
    simp only [Pi.sub_apply, Pi.add_apply] at hsub1 hsub2 hadd
    rw [hsub1, hsub2, hadd,
      integral_prod_mul (f := fun x ↦ a₁ x * b₁ x) (g := fun y ↦ a₂ y * b₂ y),
      integral_prod_mul (f := fun x ↦ a₂ x * b₂ x) (g := fun y ↦ a₁ y * b₁ y),
      integral_prod_mul (f := fun x ↦ a₁ x * b₂ x) (g := fun y ↦ a₂ y * b₁ y),
      integral_prod_mul (f := fun x ↦ a₂ x * b₁ x) (g := fun y ↦ a₁ y * b₂ y)]
    ring
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
    h0, h1, h2]
  norm_num; ring

end ProbabilityTheory

end
