module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Independence.Basic

import PaperLib.Probability.EmpiricalProcess.TalagrandInequality
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Probability.Moments.Basic
import TauCeti.MeasureTheory.Integral.Pi

/-!
# Countable-Class Talagrand Empirical Process Inequalities

Extends the finite-class product-space Talagrand Bennett and Bernstein concentration inequalities in
`PaperLib.Probability.EmpiricalProcess.TalagrandInequality` to arbitrary countable nonempty
classes `f : ι → S → ℝ` of uniformly bounded measurable functions and mutually independent random
variables `X : Fin n → Ω → S`, without centering assumptions, together with `[Nontrivial]`
witnesses verifying both the Ledoux–Talagrand variance comparison and Talagrand's inequalities.

## Main declarations

* `ProbabilityTheory.talagrand_empirical_upper_bennett`,
  `ProbabilityTheory.talagrand_empirical_lower_bennett`,
  `ProbabilityTheory.exists_talagrand_empirical_bennett`: Talagrand's two-sided Bennett
  concentration inequality for suprema of uncentered bounded empirical processes.
* `ProbabilityTheory.talagrand_empirical_upper_bernstein`,
  `ProbabilityTheory.talagrand_empirical_lower_bernstein`,
  `ProbabilityTheory.exists_talagrand_empirical_bernstein`: Talagrand's two-sided Bernstein
  concentration inequality with strong variance parameter `V = ∫ ω, (⨆ j, ∑ i, (f j (X i ω)) ^ 2)`.
* `ProbabilityTheory.exists_nontrivial_ledoux_talagrand_variance_witness`,
  `ProbabilityTheory.exists_nontrivial_talagrand_empirical_witness`: `[Nontrivial]` witnesses on
  genuine probability spaces.
-/

public section

open Filter MeasureTheory Real Set
open scoped BigOperators ENNReal NNReal Topology

namespace ProbabilityTheory

section Helpers

private lemma integrable_of_abs_le_const {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
    [IsProbabilityMeasure ν] {g : Ω → ℝ} {C : ℝ} (hg : Measurable g) (hC : ∀ x, |g x| ≤ C) :
    Integrable g ν :=
  Integrable.of_bound hg.aestronglyMeasurable C (ae_of_all _ fun x ↦ (Real.norm_eq_abs _).trans_le
    (hC x))

private lemma measurePreserving_pi_of_iIndepFun {n : ℕ} {Ω S : Type*}
    [MeasurableSpace Ω] [MeasurableSpace S] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Fin n → Ω → S} (hX_meas : ∀ i, Measurable (X i)) (hX_indep : iIndepFun X μ) :
    MeasurePreserving (fun ω i ↦ X i ω) μ (Measure.pi fun i ↦ μ.map (X i)) :=
  ⟨Measurable.of_eval hX_meas,
    (iIndepFun_iff_map_fun_eq_pi_map fun i ↦ (hX_meas i).aemeasurable).mp hX_indep⟩

private lemma integral_comp_mp {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {μ₁ : Measure Ω₁} {μ₂ : Measure Ω₂} {φ : Ω₁ → Ω₂} {g : Ω₂ → ℝ}
    (hφ : MeasurePreserving φ μ₁ μ₂) (hg : Measurable g) :
    ∫ ω, g (φ ω) ∂μ₁ = ∫ y, g y ∂μ₂ := by
  rw [← hφ.map_eq, integral_map hφ.measurable.aemeasurable hg.aestronglyMeasurable]

private lemma tendsto_finset_sup'_iSup {ι : Type*} [DecidableEq ι] [Nonempty ι] (u : ℕ → ι)
    (hu : Function.Surjective u) (g : ι → ℝ) (hbdd : BddAbove (range g)) :
    Tendsto (fun m ↦ ((Finset.range (m + 1)).image u).sup'
      (Finset.nonempty_range_add_one.image u) g) atTop (𝓝 (⨆ j, g j)) := by
  have hmono : Monotone fun m ↦ ((Finset.range (m + 1)).image u).sup'
      (Finset.nonempty_range_add_one.image u) g := fun m k hmk ↦
    Finset.sup'_mono g (Finset.image_subset_image (Finset.range_mono (Nat.add_le_add_right hmk 1)))
      (Finset.nonempty_range_add_one.image u)
  have hle (m : ℕ) : ((Finset.range (m + 1)).image u).sup'
      (Finset.nonempty_range_add_one.image u) g ≤ ⨆ j, g j :=
    (Finset.sup'_le_iff _ _).mpr fun j _ ↦ le_ciSup hbdd j
  have hsup : ⨆ m, ((Finset.range (m + 1)).image u).sup'
      (Finset.nonempty_range_add_one.image u) g = ⨆ j, g j :=
    le_antisymm (ciSup_le hle) <| ciSup_le fun j ↦ by
      obtain ⟨m, rfl⟩ := hu j
      exact (Finset.le_sup' g
        (Finset.mem_image_of_mem u (Finset.mem_range.mpr (Nat.lt_succ_self m)))).trans
          (le_ciSup ⟨⨆ k, g k, by rintro _ ⟨k, rfl⟩; exact hle k⟩ m)
  rw [← hsup]
  exact tendsto_atTop_ciSup hmono ⟨⨆ k, g k, by rintro _ ⟨k, rfl⟩; exact hle k⟩

private lemma tendsto_mul_one_sub_inv_add_two (t : ℝ) :
    Tendsto (fun k : ℕ ↦ t * (1 - 1 / ((k : ℝ) + 2))) atTop (𝓝 t) := by
  have h1 : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 2)) atTop (𝓝 0) := by
    have h0 : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    refine (h0.comp (tendsto_add_atTop_nat 1)).congr fun k ↦ ?_
    simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]
    ring
  have h2 : Tendsto (fun k : ℕ ↦ t * (1 - 1 / ((k : ℝ) + 2))) atTop (𝓝 (t * (1 - 0))) :=
    tendsto_const_nhds.mul (tendsto_const_nhds.sub h1)
  simpa using h2

private lemma bdd_sum_and_sq {n : ℕ} {S ι : Type*} [Nonempty ι] {f : ι → S → ℝ} {a : ℝ}
    (hf_bdd : ∀ j y, |f j y| ≤ a) (x : Fin n → S) :
    (BddAbove (range fun j ↦ ∑ i, f j (x i)) ∧
      BddAbove (range fun j ↦ ∑ i, (f j (x i)) ^ 2)) ∧
      (|⨆ j, ∑ i, f j (x i)| ≤ n * a ∧
      0 ≤ (⨆ j, ∑ i, (f j (x i)) ^ 2) ∧
      (⨆ j, ∑ i, (f j (x i)) ^ 2) ≤ n * a ^ 2) := by
  have h1 (j : ι) : |∑ i, f j (x i)| ≤ n * a :=
    (Finset.abs_sum_le_sum_abs _ _).trans <|
      (Finset.sum_le_sum (g := fun _ : Fin n ↦ a) fun i _ ↦ hf_bdd j (x i)).trans_eq (by simp)
  have h2 (j : ι) : ∑ i, (f j (x i)) ^ 2 ≤ n * a ^ 2 :=
    (Finset.sum_le_sum (g := fun _ : Fin n ↦ a ^ 2) fun i _ ↦ by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hf_bdd j (x i)) 2).trans_eq (by simp)
  have hb1 : BddAbove (range fun j ↦ ∑ i, f j (x i)) :=
    ⟨n * a, by rintro _ ⟨j, rfl⟩; exact (le_abs_self _).trans (h1 j)⟩
  have hb2 : BddAbove (range fun j ↦ ∑ i, (f j (x i)) ^ 2) :=
    ⟨n * a ^ 2, by rintro _ ⟨j, rfl⟩; exact h2 j⟩
  obtain ⟨j₀⟩ := ‹Nonempty ι›
  have hZ_abs : |⨆ j, ∑ i, f j (x i)| ≤ n * a :=
    abs_le.mpr ⟨(neg_le_of_abs_le (h1 j₀)).trans (le_ciSup hb1 j₀),
      ciSup_le fun j ↦ (le_abs_self _).trans (h1 j)⟩
  have hW_nn : 0 ≤ ⨆ j, ∑ i, (f j (x i)) ^ 2 :=
    (Finset.sum_nonneg fun i _ ↦ sq_nonneg _).trans (le_ciSup hb2 j₀)
  have hW_le : (⨆ j, ∑ i, (f j (x i)) ^ 2) ≤ n * a ^ 2 := ciSup_le h2
  exact ⟨⟨hb1, hb2⟩, ⟨hZ_abs, hW_nn, hW_le⟩⟩

/-- Elementary inequality `u / (1 + u) ≤ log (1 + u)` for `0 ≤ u`. -/
private lemma div_one_add_le_log_one_add {u : ℝ} (hu : 0 ≤ u) : u / (1 + u) ≤ log (1 + u) := by
  have h1 : 0 < 1 + u := by linarith
  have h := one_sub_inv_le_log_of_pos h1
  rwa [show 1 - (1 + u)⁻¹ = u / (1 + u) by field_simp [h1.ne']; ring] at h

/-- Bennett exponent dominates Bernstein exponent:
`(t / a) * log (1 + t * a / V) ≥ t ^ 2 / (V + a * t)` for `a, V > 0`, `t ≥ 0`. -/
private lemma bernstein_le_bennett_exponent {a V t : ℝ} (ha : 0 < a) (hV : 0 < V) (ht : 0 ≤ t) :
    t ^ 2 / (V + a * t) ≤ (t / a) * log (1 + t * a / V) := by
  have hu : 0 ≤ t * a / V := by positivity
  have h := mul_le_mul_of_nonneg_left (div_one_add_le_log_one_add hu) (show 0 ≤ t / a by positivity)
  refine le_trans ?_ h
  have hVa : 0 < V + a * t := by positivity
  have h1u : 1 + t * a / V = (V + a * t) / V := by field_simp [hV.ne']
  rw [h1u]
  exact le_of_eq (by field_simp [ha.ne', hV.ne', hVa.ne'])

private lemma talagrand_pi_setup {n : ℕ} {Ω S ι : Type*}
    [MeasurableSpace Ω] [MeasurableSpace S] [Countable ι] [Nonempty ι]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Fin n → Ω → S} {f : ι → S → ℝ} {a : ℝ}
    (hX_meas : ∀ i, Measurable (X i)) (hX_indep : iIndepFun X μ)
    (hf_meas : ∀ j, Measurable (f j)) (hf_bdd : ∀ j y, |f j y| ≤ a) :
    let P : Fin n → Measure S := fun i ↦ μ.map (X i)
    let ν : Measure (Fin n → S) := Measure.pi P
    let Z : (Fin n → S) → ℝ := fun x ↦ ⨆ j, ∑ i, f j (x i)
    let W : (Fin n → S) → ℝ := fun x ↦ ⨆ j, ∑ i, (f j (x i)) ^ 2
    (∀ i, IsProbabilityMeasure (P i)) ∧
    MeasurePreserving (fun ω i ↦ X i ω) μ ν ∧
    Measurable Z ∧ Measurable W ∧
    (∫ ω', (⨆ j, ∑ i, f j (X i ω')) ∂μ = ∫ x, Z x ∂ν) ∧
    (∫ ω, (⨆ j, ∑ i, (f j (X i ω)) ^ 2) ∂μ = ∫ x, W x ∂ν) ∧
    ∃ (sm : ℕ → Finset ι) (hsm : ∀ m, (sm m).Nonempty),
      let Zm : ℕ → (Fin n → S) → ℝ := fun m x ↦ (sm m).sup' (hsm m) fun j ↦ ∑ i, f j (x i)
      let Wm : ℕ → (Fin n → S) → ℝ := fun m x ↦ (sm m).sup' (hsm m) fun j ↦ ∑ i, (f j (x i)) ^ 2
      (∀ x, Monotone fun m ↦ Zm m x) ∧
      (∀ m x, Zm m x ≤ Z x) ∧
      (∀ x, Tendsto (fun m ↦ Zm m x) atTop (𝓝 (Z x))) ∧
      Tendsto (fun m ↦ ∫ x, Zm m x ∂ν) atTop (𝓝 (∫ x, Z x ∂ν)) ∧
      Tendsto (fun m ↦ ∫ x, Wm m x ∂ν) atTop (𝓝 (∫ x, W x ∂ν)) ∧
      (∀ m, 0 ≤ ∫ x, Wm m x ∂ν) ∧
      (∀ m, ∫ x, Wm m x ∂ν ≤ ∫ x, W x ∂ν) := by
  classical
  let P : Fin n → Measure S := fun i ↦ μ.map (X i)
  have hP : ∀ i, IsProbabilityMeasure (P i) := fun i ↦
    ⟨by rw [Measure.map_apply (hX_meas i) MeasurableSet.univ, preimage_univ, measure_univ]⟩
  have hmp := measurePreserving_pi_of_iIndepFun hX_meas hX_indep
  set ν : Measure (Fin n → S) := Measure.pi P
  set Z : (Fin n → S) → ℝ := fun x ↦ ⨆ j, ∑ i, f j (x i)
  set W : (Fin n → S) → ℝ := fun x ↦ ⨆ j, ∑ i, (f j (x i)) ^ 2
  have hZ_m : Measurable Z := Measurable.iSup fun j ↦
    Finset.measurable_sum _ fun i _ ↦ (hf_meas j).comp (measurable_pi_apply i)
  have hW_m : Measurable W := Measurable.iSup fun j ↦
    Finset.measurable_sum _ fun i _ ↦ ((hf_meas j).comp (measurable_pi_apply i)).pow_const 2
  obtain ⟨u, hu⟩ := exists_surjective_nat ι
  let sm (m : ℕ) : Finset ι := (Finset.range (m + 1)).image u
  have hsm (m : ℕ) : (sm m).Nonempty := Finset.nonempty_range_add_one.image u
  let Zm (m : ℕ) (x : Fin n → S) : ℝ := (sm m).sup' (hsm m) fun j ↦ ∑ i, f j (x i)
  let Wm (m : ℕ) (x : Fin n → S) : ℝ := (sm m).sup' (hsm m) fun j ↦ ∑ i, (f j (x i)) ^ 2
  have hZm_m (m : ℕ) : Measurable (Zm m) := by
    convert Finset.measurable_sup' (s := sm m) (hsm m)
      (f := fun j (x : Fin n → S) ↦ ∑ i, f j (x i)) fun j _ ↦
        Finset.measurable_sum _ fun i _ ↦ (hf_meas j).comp (measurable_pi_apply i) using 1
    ext x; simp [Zm, Finset.sup'_apply]
  have hWm_m (m : ℕ) : Measurable (Wm m) := by
    convert Finset.measurable_sup' (s := sm m) (hsm m)
      (f := fun j (x : Fin n → S) ↦ ∑ i, (f j (x i)) ^ 2) fun j _ ↦
        Finset.measurable_sum _ fun i _ ↦ ((hf_meas j).comp (measurable_pi_apply i)).pow_const 2
      using 1
    ext x; simp [Wm, Finset.sup'_apply]
  have hZm_bdd (m : ℕ) (x : Fin n → S) : |Zm m x| ≤ n * a := by
    obtain ⟨j₀, hj₀, hsup⟩ := (sm m).exists_mem_eq_sup' (hsm m) fun j ↦ ∑ i, f j (x i)
    dsimp only [Zm]; rw [hsup]
    exact (Finset.abs_sum_le_sum_abs _ _).trans <|
      (Finset.sum_le_sum (g := fun _ : Fin n ↦ a) fun i _ ↦ hf_bdd j₀ (x i)).trans_eq (by simp)
  have hWm_bdd (m : ℕ) (x : Fin n → S) : |Wm m x| ≤ n * a ^ 2 := by
    obtain ⟨j₀, hj₀, hsup⟩ := (sm m).exists_mem_eq_sup' (hsm m) fun j ↦ ∑ i, (f j (x i)) ^ 2
    dsimp only [Wm]; rw [hsup, abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
    exact (Finset.sum_le_sum (g := fun _ : Fin n ↦ a ^ 2) fun i _ ↦ by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hf_bdd j₀ (x i)) 2).trans_eq (by simp)
  have hZm_lim (x : Fin n → S) : Tendsto (fun m ↦ Zm m x) atTop (𝓝 (Z x)) :=
    tendsto_finset_sup'_iSup u hu (fun j ↦ ∑ i, f j (x i)) (bdd_sum_and_sq hf_bdd x).1.1
  have hWm_lim (x : Fin n → S) : Tendsto (fun m ↦ Wm m x) atTop (𝓝 (W x)) :=
    tendsto_finset_sup'_iSup u hu (fun j ↦ ∑ i, (f j (x i)) ^ 2) (bdd_sum_and_sq hf_bdd x).1.2
  refine ⟨hP, hmp, hZ_m, hW_m, integral_comp_mp hmp hZ_m, integral_comp_mp hmp hW_m, sm, hsm,
    fun x m k hmk ↦ Finset.sup'_mono _
      (Finset.image_subset_image (Finset.range_mono (Nat.add_le_add_right hmk 1))) _,
    fun m x ↦ (Finset.sup'_le_iff (hsm m) _).mpr fun j _ ↦
      le_ciSup (bdd_sum_and_sq hf_bdd x).1.1 j,
    hZm_lim,
    tendsto_integral_of_dominated_convergence (fun _ ↦ n * a)
      (fun m ↦ (hZm_m m).aestronglyMeasurable) (integrable_const _)
      (fun m ↦ ae_of_all _ fun x ↦ (Real.norm_eq_abs _).trans_le (hZm_bdd m x))
      (ae_of_all _ hZm_lim),
    tendsto_integral_of_dominated_convergence (fun _ ↦ n * a ^ 2)
      (fun m ↦ (hWm_m m).aestronglyMeasurable) (integrable_const _)
      (fun m ↦ ae_of_all _ fun x ↦ (Real.norm_eq_abs _).trans_le (hWm_bdd m x))
      (ae_of_all _ hWm_lim),
    fun m ↦ integral_nonneg fun x ↦ by
      obtain ⟨j₀, _, hsup⟩ := (sm m).exists_mem_eq_sup' (hsm m) fun j ↦ ∑ i, (f j (x i)) ^ 2
      dsimp only [Wm]; rw [hsup]; exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _,
    fun m ↦ integral_mono (integrable_of_abs_le_const (hWm_m m) (hWm_bdd m))
      (integrable_of_abs_le_const hW_m fun x ↦ by
        have h := (bdd_sum_and_sq hf_bdd x).2.2; rw [abs_of_nonneg h.1]; exact h.2)
      fun x ↦ (Finset.sup'_le_iff (hsm m) _).mpr fun j _ ↦
        le_ciSup (bdd_sum_and_sq hf_bdd x).1.2 j⟩

private lemma talagrand_lower_of_finset_bound {n : ℕ} {Ω S ι : Type*}
    [MeasurableSpace Ω] [MeasurableSpace S] [Countable ι] [Nonempty ι]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Fin n → Ω → S} {f : ι → S → ℝ} {a t : ℝ}
    {B : ℝ → ℝ} (hX_meas : ∀ i, Measurable (X i)) (hX_indep : iIndepFun X μ)
    (hf_meas : ∀ j, Measurable (f j)) (hf_bdd : ∀ j y, |f j y| ≤ a)
    (ht : 0 < t) (hcont : ContinuousAt B t)
    (hfin : ∀ (s : ℝ), 0 < s → s < t →
      ∀ (sm : Finset ι) (hsm : sm.Nonempty),
        let P : Fin n → Measure S := fun i ↦ μ.map (X i)
        (∀ i, IsProbabilityMeasure (P i)) →
        let ν : Measure (Fin n → S) := Measure.pi P
        (∫ ω, (⨆ j, ∑ i, (f j (X i ω)) ^ 2) ∂μ > 0 →
          0 < ∫ x, sm.sup' hsm (fun j ↦ ∑ i, (f j (x i)) ^ 2) ∂ν) →
        0 ≤ ∫ x, sm.sup' hsm (fun j ↦ ∑ i, (f j (x i)) ^ 2) ∂ν →
        ∫ x, sm.sup' hsm (fun j ↦ ∑ i, (f j (x i)) ^ 2) ∂ν ≤
          ∫ ω, (⨆ j, ∑ i, (f j (X i ω)) ^ 2) ∂μ →
        ν.real {x | sm.sup' hsm (fun j ↦ ∑ i, f j (x i)) ≤
          ∫ y, sm.sup' hsm (fun j ↦ ∑ i, f j (y i)) ∂ν - s} ≤ B s) :
    μ.real {ω | (⨆ j, ∑ i, f j (X i ω)) ≤ ∫ ω', (⨆ j, ∑ i, f j (X i ω')) ∂μ - t} ≤ B t := by
  obtain ⟨hP, hmp, hZ_m, _, hEZ, hV_eq, sm, hsm, _, hZm_le_Z, _, hEZm, hEWm, hWm_nn, hWm_le_V⟩ :=
    talagrand_pi_setup hX_meas hX_indep hf_meas hf_bdd
  let P : Fin n → Measure S := fun i ↦ μ.map (X i)
  set ν : Measure (Fin n → S) := Measure.pi P
  set Z : (Fin n → S) → ℝ := fun x ↦ ⨆ j, ∑ i, f j (x i)
  set W : (Fin n → S) → ℝ := fun x ↦ ⨆ j, ∑ i, (f j (x i)) ^ 2
  rw [hEZ]
  have hset : {ω | (⨆ j, ∑ i, f j (X i ω)) ≤ ∫ x, Z x ∂ν - t} =
      (fun ω i ↦ X i ω) ⁻¹' {x | Z x ≤ ∫ y, Z y ∂ν - t} := rfl
  rw [hset, measureReal_def,
    hmp.measure_preimage (measurableSet_le hZ_m measurable_const).nullMeasurableSet,
    ← measureReal_def]
  have hlt_bound : ∀ s, 0 < s → s < t → ν.real {x | Z x ≤ ∫ y, Z y ∂ν - t} ≤ B s := by
    intro s hs hst
    have hev_E : ∀ᶠ m in atTop, ∫ y, Z y ∂ν - (t - s) ≤
        ∫ y, (sm m).sup' (hsm m) (fun j ↦ ∑ i, f j (y i)) ∂ν :=
      hEZm.eventually (Ici_mem_nhds (by linarith))
    have hev_V : ∀ᶠ m in atTop,
        (0 < ∫ x, W x ∂ν → 0 < ∫ x, (sm m).sup' (hsm m) (fun j ↦ ∑ i, (f j (x i)) ^ 2) ∂ν) := by
      by_cases hV : 0 < ∫ x, W x ∂ν
      · exact (hEWm.eventually (Ioi_mem_nhds hV)).mono fun _ hm _ ↦ hm
      · exact Eventually.of_forall fun _ hpos ↦ absurd hpos hV
    obtain ⟨m, hEm, hVm⟩ := (hev_E.and hev_V).exists
    refine (measureReal_mono fun x hx ↦ ?_).trans
      (hfin s hs hst (sm m) (hsm m) hP (fun hpos ↦ hVm (hV_eq ▸ hpos)) (hWm_nn m)
        (hV_eq.symm ▸ hWm_le_V m))
    change (sm m).sup' (hsm m) (fun j ↦ ∑ i, f j (x i)) ≤
      ∫ y, (sm m).sup' (hsm m) (fun j ↦ ∑ i, f j (y i)) ∂ν - s
    change Z x ≤ ∫ y, Z y ∂ν - t at hx
    linarith [hZm_le_Z m x]
  refine ge_of_tendsto (hcont.tendsto.comp (tendsto_mul_one_sub_inv_add_two t))
    (Eventually.of_forall fun k ↦ hlt_bound _ ?_ ?_)
  · have hk : (0 : ℝ) < (k : ℝ) + 2 := by positivity
    have h1 : (1 : ℝ) / ((k : ℝ) + 2) < 1 :=
      (div_lt_one hk).mpr (by linarith [Nat.cast_nonneg (α := ℝ) k])
    nlinarith
  · have hk : (0 : ℝ) < (k : ℝ) + 2 := by positivity
    have h1 : (0 : ℝ) < 1 / ((k : ℝ) + 2) := div_pos one_pos hk
    nlinarith

end Helpers

/-! ### 1. Countable-Class Talagrand Bennett Inequalities -/

/-- **Talagrand's upper-tail Bennett inequality** for countable bounded empirical processes
(without centering): for mutually independent measurable `X : Fin n → Ω → S` and a countable
nonempty class `f : ι → S → ℝ` with `|f j y| ≤ a` (`0 < a`), writing
`Z ω = ⨆ j, ∑ i, f j (X i ω)` and `V = ∫ ω, (⨆ j, ∑ i, (f j (X i ω)) ^ 2) ∂μ`, if `0 < V` and
`0 ≤ t`, then
`μ.real {ω | ∫ ω', Z ω' ∂μ + t ≤ Z ω} ≤ exp (-(1 / 64) * (t / a) * log (1 + t * a / V))`. -/
theorem talagrand_empirical_upper_bennett {n : ℕ} {Ω S ι : Type*}
    [MeasurableSpace Ω] [MeasurableSpace S] [Countable ι] [Nonempty ι]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Fin n → Ω → S} {f : ι → S → ℝ} {a t : ℝ}
    (hX_meas : ∀ i, Measurable (X i)) (hX_indep : iIndepFun X μ)
    (hf_meas : ∀ j, Measurable (f j)) (ha : 0 < a) (hf_bdd : ∀ j y, |f j y| ≤ a)
    (hV : 0 < ∫ ω, (⨆ j, ∑ i, (f j (X i ω)) ^ 2) ∂μ) (ht : 0 ≤ t) :
    μ.real {ω | ∫ ω', (⨆ j, ∑ i, f j (X i ω')) ∂μ + t ≤ ⨆ j, ∑ i, f j (X i ω)} ≤
      exp (-(1 / 64) * (t / a) *
        log (1 + t * a / ∫ ω, (⨆ j, ∑ i, (f j (X i ω)) ^ 2) ∂μ)) := by
  rcases ht.eq_or_lt with rfl | ht_pos
  · simp only [zero_div, mul_zero, zero_mul, exp_zero]; exact measureReal_le_one
  obtain ⟨hP, hmp, hZ_m, _, hEZ, hV_eq, sm, hsm, hZm_mono, _, hZm_lim, hEZm, hEWm, _, hWm_le_V⟩ :=
    talagrand_pi_setup hX_meas hX_indep hf_meas hf_bdd
  let P : Fin n → Measure S := fun i ↦ μ.map (X i)
  set ν : Measure (Fin n → S) := Measure.pi P
  set Z : (Fin n → S) → ℝ := fun x ↦ ⨆ j, ∑ i, f j (x i)
  set W : (Fin n → S) → ℝ := fun x ↦ ⨆ j, ∑ i, (f j (x i)) ^ 2
  set Zm : ℕ → (Fin n → S) → ℝ := fun m x ↦ (sm m).sup' (hsm m) fun j ↦ ∑ i, f j (x i)
  set Wm : ℕ → (Fin n → S) → ℝ := fun m x ↦ (sm m).sup' (hsm m) fun j ↦ ∑ i, (f j (x i)) ^ 2
  rw [hV_eq] at hV; rw [hEZ, hV_eq]
  set V : ℝ := ∫ x, W x ∂ν
  have hset : {ω | ∫ x, Z x ∂ν + t ≤ ⨆ j, ∑ i, f j (X i ω)} =
      (fun ω i ↦ X i ω) ⁻¹' {x | ∫ y, Z y ∂ν + t ≤ Z x} := rfl
  rw [hset, measureReal_def,
    hmp.measure_preimage (measurableSet_le measurable_const hZ_m).nullMeasurableSet,
    ← measureReal_def]
  have hlt_bound : ∀ s, 0 < s → s < t →
      ν.real {x | ∫ y, Z y ∂ν + t ≤ Z x} ≤ exp (-(1 / 64) * (s / a) * log (1 + s * a / V)) := by
    intro s hs hst
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hEWm.eventually (Ioi_mem_nhds hV))
    have hstep : ∀ m (r : ℝ), 0 < r → s ≤ r →
        ν.real {x | ∫ y, Zm (m + N) y ∂ν + r ≤ Zm (m + N) x} ≤
          exp (-(1 / 64) * (s / a) * log (1 + s * a / V)) := by
      intro m r hr hsr
      have hVm : 0 < ∫ x, Wm (m + N) x ∂ν := hN (m + N) (Nat.le_add_left N m)
      have hfin := talagrand_upper_bennett_finset_pi P (hsm (m + N))
        (fun j _ ↦ hf_meas j) ha (fun j _ y ↦ hf_bdd j y) hVm hr.le
      refine hfin.trans (exp_le_exp.mpr ?_)
      have hlog : log (1 + s * a / V) ≤ log (1 + r * a / ∫ x, Wm (m + N) x ∂ν) :=
        log_le_log (by positivity) (add_le_add_right
          ((div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hsr ha.le) hV.le).trans
            (div_le_div_of_nonneg_left (by positivity) hVm (hWm_le_V (m + N)))) 1)
      have hprod : (s / a) * log (1 + s * a / V) ≤
          (r / a) * log (1 + r * a / ∫ x, Wm (m + N) x ∂ν) :=
        mul_le_mul (div_le_div_of_nonneg_right hsr ha.le) hlog
          (log_nonneg (by linarith [show 0 ≤ s * a / V by positivity])) (by positivity)
      linarith
    obtain ⟨M, hM⟩ := eventually_atTop.mp
      ((hEZm.comp (tendsto_add_atTop_nat N)).eventually
        (Iic_mem_nhds (show ∫ y, Z y ∂ν < ∫ y, Z y ∂ν + (t - s) / 2 by linarith)))
    have hsub : {x | ∫ y, Z y ∂ν + t ≤ Z x} ⊆
        ⋃ k : ℕ, {x | ∫ y, Z y ∂ν + (t + s) / 2 ≤ Zm (k + M + N) x} := by
      intro x hx
      have hlim : Tendsto (fun k ↦ Zm (k + M + N) x) atTop (𝓝 (Z x)) :=
        (hZm_lim x).comp ((tendsto_add_atTop_nat N).comp (tendsto_add_atTop_nat M))
      obtain ⟨k, hk⟩ := (hlim.eventually (Ioi_mem_nhds
        (show ∫ y, Z y ∂ν + (t + s) / 2 < Z x by
          change ∫ y, Z y ∂ν + t ≤ Z x at hx; linarith))).exists
      exact mem_iUnion.mpr ⟨k, le_of_lt hk⟩
    have hmon : Monotone fun k : ℕ ↦ {x | ∫ y, Z y ∂ν + (t + s) / 2 ≤ Zm (k + M + N) x} :=
      fun k l hkl x hx ↦ hx.trans (hZm_mono x (by omega))
    have hlim_m : Tendsto (fun k : ℕ ↦ ν.real {x | ∫ y, Z y ∂ν + (t + s) / 2 ≤ Zm (k + M + N) x})
        atTop (𝓝 (ν.real (⋃ k : ℕ, {x | ∫ y, Z y ∂ν + (t + s) / 2 ≤ Zm (k + M + N) x}))) :=
      (ENNReal.continuousAt_toReal (measure_ne_top ν _)).tendsto.comp
        (MeasureTheory.tendsto_measure_iUnion_atTop hmon)
    refine (measureReal_mono hsub).trans (le_of_tendsto hlim_m (Eventually.of_forall fun k ↦ ?_))
    refine (measureReal_mono fun x hx ↦ ?_).trans (hstep (k + M) s hs le_rfl)
    have hMk : ∫ y, Zm (k + M + N) y ∂ν ≤ ∫ y, Z y ∂ν + (t - s) / 2 :=
      hM (k + M) (Nat.le_add_left M k)
    change ∫ y, Zm (k + M + N) y ∂ν + s ≤ Zm (k + M + N) x
    change ∫ y, Z y ∂ν + (t + s) / 2 ≤ Zm (k + M + N) x at hx
    linarith
  have hcont : ContinuousAt (fun s : ℝ ↦ exp (-(1 / 64) * (s / a) * log (1 + s * a / V))) t := by
    have h1 : 1 + t * a / V ≠ 0 := by positivity
    fun_prop (disch := assumption)
  refine ge_of_tendsto (hcont.tendsto.comp (tendsto_mul_one_sub_inv_add_two t))
    (Eventually.of_forall fun k ↦ hlt_bound _ ?_ ?_)
  · have hk : (0 : ℝ) < (k : ℝ) + 2 := by positivity
    have h1 : (1 : ℝ) / ((k : ℝ) + 2) < 1 :=
      (div_lt_one hk).mpr (by linarith [Nat.cast_nonneg (α := ℝ) k])
    nlinarith
  · have hk : (0 : ℝ) < (k : ℝ) + 2 := by positivity
    have h1 : (0 : ℝ) < 1 / ((k : ℝ) + 2) := div_pos one_pos hk
    nlinarith

/-- **Talagrand's lower-tail Bennett inequality** for countable bounded empirical processes
(without centering): under the hypotheses of `talagrand_empirical_upper_bennett`,
`μ.real {ω | Z ω ≤ ∫ ω', Z ω' ∂μ - t} ≤ 2 * exp (-(1 / 10368) * (t / a) * log (1 + t * a / V))`. -/
theorem talagrand_empirical_lower_bennett {n : ℕ} {Ω S ι : Type*}
    [MeasurableSpace Ω] [MeasurableSpace S] [Countable ι] [Nonempty ι]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Fin n → Ω → S} {f : ι → S → ℝ} {a t : ℝ}
    (hX_meas : ∀ i, Measurable (X i)) (hX_indep : iIndepFun X μ)
    (hf_meas : ∀ j, Measurable (f j)) (ha : 0 < a) (hf_bdd : ∀ j y, |f j y| ≤ a)
    (hV : 0 < ∫ ω, (⨆ j, ∑ i, (f j (X i ω)) ^ 2) ∂μ) (ht : 0 ≤ t) :
    μ.real {ω | (⨆ j, ∑ i, f j (X i ω)) ≤ ∫ ω', (⨆ j, ∑ i, f j (X i ω')) ∂μ - t} ≤
      2 * exp (-(1 / 10368) * (t / a) *
        log (1 + t * a / ∫ ω, (⨆ j, ∑ i, (f j (X i ω)) ^ 2) ∂μ)) := by
  rcases ht.eq_or_lt with rfl | ht_pos
  · simp only [zero_div, mul_zero, zero_mul, exp_zero, mul_one]
    exact measureReal_le_one.trans (by norm_num)
  set V : ℝ := ∫ ω, (⨆ j, ∑ i, (f j (X i ω)) ^ 2) ∂μ
  refine talagrand_lower_of_finset_bound
    (B := fun s : ℝ ↦ 2 * exp (-(1 / 10368) * (s / a) * log (1 + s * a / V)))
    hX_meas hX_indep hf_meas hf_bdd ht_pos (by
    have h1 : 1 + t * a / V ≠ 0 := by positivity
    fun_prop (disch := assumption)) fun s hs _ sm hsm hP hVm _ hWm_le ↦ ?_
  have hVm' := hVm hV
  refine (talagrand_lower_bennett_finset_pi (fun i ↦ μ.map (X i)) hsm
    (fun j _ ↦ hf_meas j) ha (fun j _ y ↦ hf_bdd j y) hVm' hs.le).trans ?_
  refine mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) zero_le_two
  have hlog := log_le_log (by positivity : 0 < 1 + s * a / V) (add_le_add_right
    (div_le_div_of_nonneg_left (by positivity) hVm' hWm_le) 1)
  linarith [mul_le_mul_of_nonneg_left hlog (show 0 ≤ s / a by positivity)]

/-- **Talagrand's two-sided Bennett inequality** (existential constant form): there exist universal
positive constants `K₁, K₂ > 0` such that for any independent measurable random variables
`X : Fin n → Ω → S`, any countable nonempty bounded class `f : ι → S → ℝ` with `|f j y| ≤ a`
(`0 < a`), `0 < V = ∫ ω, (⨆ j, ∑ i, (f j (X i ω)) ^ 2) ∂μ`, and `0 ≤ t`,
`μ.real {ω | |Z ω - ∫ ω', Z ω' ∂μ| ≥ t} ≤ K₁ * exp (- (t / (K₂ * a)) * log (1 + t * a / V))`. -/
theorem exists_talagrand_empirical_bennett :
    ∃ K₁ K₂ : ℝ, 0 < K₁ ∧ 0 < K₂ ∧
      ∀ {n : ℕ} {Ω S ι : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
        [Countable ι] [Nonempty ι] {μ : Measure Ω} [IsProbabilityMeasure μ]
        {X : Fin n → Ω → S} {f : ι → S → ℝ} {a t : ℝ},
        (∀ i, Measurable (X i)) → iIndepFun X μ →
        (∀ j, Measurable (f j)) → 0 < a → (∀ j y, |f j y| ≤ a) →
        0 < ∫ ω, (⨆ j, ∑ i, (f j (X i ω)) ^ 2) ∂μ → 0 ≤ t →
        μ.real {ω | t ≤ |(⨆ j, ∑ i, f j (X i ω)) - ∫ ω', (⨆ j, ∑ i, f j (X i ω')) ∂μ|} ≤
          K₁ * exp (-(t / (K₂ * a)) *
            log (1 + t * a / ∫ ω, (⨆ j, ∑ i, (f j (X i ω)) ^ 2) ∂μ)) := by
  refine ⟨3, 10368, by norm_num, by norm_num, ?_⟩
  intro n Ω S ι _ _ _ _ μ _ X f a t hX_meas hX_indep hf_meas ha hf_bdd hV ht
  set Z : Ω → ℝ := fun ω ↦ ⨆ j, ∑ i, f j (X i ω)
  set V : ℝ := ∫ ω, (⨆ j, ∑ i, (f j (X i ω)) ^ 2) ∂μ
  have hsub : {ω | t ≤ |Z ω - ∫ ω', Z ω' ∂μ|} ⊆
      {ω | ∫ ω', Z ω' ∂μ + t ≤ Z ω} ∪ {ω | Z ω ≤ ∫ ω', Z ω' ∂μ - t} := by
    intro ω hω
    simp only [mem_union, mem_ofPred_eq] at hω ⊢
    rcases le_abs.mp hω with h1 | h2
    · left; linarith
    · right; linarith
  have hu := talagrand_empirical_upper_bennett hX_meas hX_indep hf_meas ha hf_bdd hV ht
  have hl := talagrand_empirical_lower_bennett hX_meas hX_indep hf_meas ha hf_bdd hV ht
  have hlog_nn : 0 ≤ (t / a) * log (1 + t * a / V) :=
    mul_nonneg (by positivity) (log_nonneg (by linarith [show 0 ≤ t * a / V by positivity]))
  have hexp_eq : -(t / (10368 * a)) * log (1 + t * a / V) =
      -(1 / 10368) * (t / a) * log (1 + t * a / V) := by ring
  have hu' : μ.real {ω | ∫ ω', Z ω' ∂μ + t ≤ Z ω} ≤
      exp (-(1 / 10368) * (t / a) * log (1 + t * a / V)) :=
    hu.trans (exp_le_exp.mpr (by linarith))
  rw [hexp_eq]
  linarith [(measureReal_mono (μ := μ) hsub).trans (measureReal_union_le _ _)]

/-! ### 2. Countable-Class Talagrand Bernstein Inequalities -/

/-- **Talagrand's upper-tail Bernstein inequality** for countable bounded empirical processes
(without centering): under the hypotheses of `talagrand_empirical_upper_bennett` (even for `V = 0`),
`μ.real {ω | ∫ ω', Z ω' ∂μ + t ≤ Z ω} ≤ exp (-(1 / 64) * (t ^ 2 / (V + a * t)))`. -/
theorem talagrand_empirical_upper_bernstein {n : ℕ} {Ω S ι : Type*}
    [MeasurableSpace Ω] [MeasurableSpace S] [Countable ι] [Nonempty ι]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Fin n → Ω → S} {f : ι → S → ℝ} {a t : ℝ}
    (hX_meas : ∀ i, Measurable (X i)) (hX_indep : iIndepFun X μ)
    (hf_meas : ∀ j, Measurable (f j)) (ha : 0 < a) (hf_bdd : ∀ j y, |f j y| ≤ a) (ht : 0 ≤ t) :
    μ.real {ω | ∫ ω', (⨆ j, ∑ i, f j (X i ω')) ∂μ + t ≤ ⨆ j, ∑ i, f j (X i ω)} ≤
      exp (-(1 / 64) * (t ^ 2 / ((∫ ω, (⨆ j, ∑ i, (f j (X i ω)) ^ 2) ∂μ) + a * t))) := by
  set V : ℝ := ∫ ω, (⨆ j, ∑ i, (f j (X i ω)) ^ 2) ∂μ
  have hV_nn : 0 ≤ V := integral_nonneg fun ω ↦ (bdd_sum_and_sq hf_bdd (fun i ↦ X i ω)).2.2.1
  rcases hV_nn.eq_or_lt with hV0 | hV_pos
  · rcases ht.eq_or_lt with rfl | ht_pos
    · simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, mul_zero,
        exp_zero]; exact measureReal_le_one
    have hW_int : Integrable (fun ω ↦ ⨆ j, ∑ i, (f j (X i ω)) ^ 2) μ :=
      integrable_of_abs_le_const (Measurable.iSup fun j ↦ Finset.measurable_sum _ fun i _ ↦
        ((hf_meas j).comp (hX_meas i)).pow_const 2) fun ω ↦ by
          have h := (bdd_sum_and_sq hf_bdd (fun i ↦ X i ω)).2.2
          rw [abs_of_nonneg h.1]; exact h.2
    have hW_ae : ∀ᵐ ω ∂μ, (⨆ j, ∑ i, (f j (X i ω)) ^ 2) = 0 :=
      (integral_eq_zero_iff_of_nonneg (fun ω ↦ (bdd_sum_and_sq hf_bdd (fun i ↦ X i ω)).2.2.1)
        hW_int).mp hV0.symm
    have hZ_ae : ∀ᵐ ω ∂μ, (⨆ j, ∑ i, f j (X i ω)) = 0 := hW_ae.mono fun ω hω ↦ by
      have h0 (j : ι) : ∑ i, f j (X i ω) = 0 := by
        have hsq : ∑ i, (f j (X i ω)) ^ 2 ≤ 0 :=
          (le_ciSup (bdd_sum_and_sq hf_bdd (fun i ↦ X i ω)).1.2 j).trans_eq hω
        have hsq_eq : ∑ i, (f j (X i ω)) ^ 2 = 0 :=
          le_antisymm hsq (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        have hfi : (f j (X i ω)) ^ 2 = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hsq_eq i (Finset.mem_univ i)
        exact sq_eq_zero_iff.mp hfi
      simp only [h0, ciSup_const]
    have hEZ0 : ∫ ω', (⨆ j, ∑ i, f j (X i ω')) ∂μ = 0 := by
      rw [integral_congr_ae hZ_ae, integral_zero]
    rw [hEZ0, zero_add]
    have hnull : μ {ω | t ≤ ⨆ j, ∑ i, f j (X i ω)} = 0 :=
      measure_mono_null (t := {ω | (⨆ j, ∑ i, f j (X i ω)) ≠ 0})
        (fun ω hω h0 ↦ by simp only [mem_ofPred_eq, h0] at hω; linarith)
        (ae_iff.mp hZ_ae)
    rw [measureReal_def, hnull, ENNReal.toReal_zero]
    exact (exp_pos _).le
  · refine (talagrand_empirical_upper_bennett hX_meas hX_indep hf_meas ha hf_bdd hV_pos ht).trans
      (exp_le_exp.mpr ?_)
    linarith [bernstein_le_bennett_exponent ha hV_pos ht]

/-- **Talagrand's lower-tail Bernstein inequality** for countable bounded empirical processes
(without centering): under the hypotheses of `talagrand_empirical_upper_bernstein`,
`μ.real {ω | Z ω ≤ ∫ ω', Z ω' ∂μ - t} ≤ exp (-(1 / 128) * (t ^ 2 / (V + a * t)))`. -/
theorem talagrand_empirical_lower_bernstein {n : ℕ} {Ω S ι : Type*}
    [MeasurableSpace Ω] [MeasurableSpace S] [Countable ι] [Nonempty ι]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Fin n → Ω → S} {f : ι → S → ℝ} {a t : ℝ}
    (hX_meas : ∀ i, Measurable (X i)) (hX_indep : iIndepFun X μ)
    (hf_meas : ∀ j, Measurable (f j)) (ha : 0 < a) (hf_bdd : ∀ j y, |f j y| ≤ a) (ht : 0 ≤ t) :
    μ.real {ω | (⨆ j, ∑ i, f j (X i ω)) ≤ ∫ ω', (⨆ j, ∑ i, f j (X i ω')) ∂μ - t} ≤
      exp (-(1 / 128) * (t ^ 2 / ((∫ ω, (⨆ j, ∑ i, (f j (X i ω)) ^ 2) ∂μ) + a * t))) := by
  rcases ht.eq_or_lt with rfl | ht_pos
  · simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, mul_zero,
      exp_zero]; exact measureReal_le_one
  set V : ℝ := ∫ ω, (⨆ j, ∑ i, (f j (X i ω)) ^ 2) ∂μ
  have hV_nn : 0 ≤ V := integral_nonneg fun ω ↦ (bdd_sum_and_sq hf_bdd (fun i ↦ X i ω)).2.2.1
  refine talagrand_lower_of_finset_bound
    (B := fun s : ℝ ↦ exp (-(1 / 128) * (s ^ 2 / (V + a * s))))
    hX_meas hX_indep hf_meas hf_bdd ht_pos (by
    have h1 : V + a * t ≠ 0 := by positivity
    fun_prop (disch := assumption)) fun s hs _ sm hsm hP _ hWm_nn hWm_le ↦ ?_
  refine (talagrand_lower_bernstein_finset_pi (fun i ↦ μ.map (X i)) hsm
    (fun j _ ↦ hf_meas j) ha (fun j _ y ↦ hf_bdd j y) hs.le).trans (exp_le_exp.mpr ?_)
  have hdiv := div_le_div_of_nonneg_left (sq_nonneg s) (by positivity)
    (show ∫ x, sm.sup' hsm (fun j ↦ ∑ i, (f j (x i)) ^ 2) ∂Measure.pi (fun i ↦ μ.map (X i)) +
      a * s ≤ V + a * s by linarith)
  linarith

/-- **Talagrand's two-sided Bernstein inequality** (existential constant form): there exist
universal positive constants `K₁, K₂ > 0` such that for any independent measurable random
variables `X : Fin n → Ω → S`, any countable nonempty bounded class `f : ι → S → ℝ` with
`|f j y| ≤ a` (`0 < a`), and `0 ≤ t`,
`μ.real {ω | t ≤ |Z ω - ∫ ω', Z ω' ∂μ|} ≤ K₁ * exp (-(1 / K₂) * (t ^ 2 / (V + a * t)))`. -/
theorem exists_talagrand_empirical_bernstein :
    ∃ K₁ K₂ : ℝ, 0 < K₁ ∧ 0 < K₂ ∧
      ∀ {n : ℕ} {Ω S ι : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
        [Countable ι] [Nonempty ι] {μ : Measure Ω} [IsProbabilityMeasure μ]
        {X : Fin n → Ω → S} {f : ι → S → ℝ} {a t : ℝ},
        (∀ i, Measurable (X i)) → iIndepFun X μ →
        (∀ j, Measurable (f j)) → 0 < a → (∀ j y, |f j y| ≤ a) → 0 ≤ t →
        μ.real {ω | t ≤ |(⨆ j, ∑ i, f j (X i ω)) - ∫ ω', (⨆ j, ∑ i, f j (X i ω')) ∂μ|} ≤
          K₁ * exp (-(1 / K₂) *
            (t ^ 2 / ((∫ ω, (⨆ j, ∑ i, (f j (X i ω)) ^ 2) ∂μ) + a * t))) := by
  refine ⟨2, 128, by norm_num, by norm_num, ?_⟩
  intro n Ω S ι _ _ _ _ μ _ X f a t hX_meas hX_indep hf_meas ha hf_bdd ht
  set Z : Ω → ℝ := fun ω ↦ ⨆ j, ∑ i, f j (X i ω)
  set V : ℝ := ∫ ω, (⨆ j, ∑ i, (f j (X i ω)) ^ 2) ∂μ
  have hsub : {ω | t ≤ |Z ω - ∫ ω', Z ω' ∂μ|} ⊆
      {ω | ∫ ω', Z ω' ∂μ + t ≤ Z ω} ∪ {ω | Z ω ≤ ∫ ω', Z ω' ∂μ - t} := by
    intro ω hω
    simp only [mem_union, mem_ofPred_eq] at hω ⊢
    rcases le_abs.mp hω with h1 | h2
    · left; linarith
    · right; linarith
  have hu := talagrand_empirical_upper_bernstein hX_meas hX_indep hf_meas ha hf_bdd ht
  have hl := talagrand_empirical_lower_bernstein hX_meas hX_indep hf_meas ha hf_bdd ht
  have hV_nn : 0 ≤ V := integral_nonneg fun ω ↦ (bdd_sum_and_sq hf_bdd (fun i ↦ X i ω)).2.2.1
  have hq_nn : 0 ≤ t ^ 2 / (V + a * t) := by positivity
  have hu' : μ.real {ω | ∫ ω', Z ω' ∂μ + t ≤ Z ω} ≤ exp (-(1 / 128) * (t ^ 2 / (V + a * t))) :=
    hu.trans (exp_le_exp.mpr (by linarith))
  linarith [(measureReal_mono (μ := μ) hsub).trans (measureReal_union_le _ _)]

/-! ### 3. `[Nontrivial]` Witnesses -/

/-- `[Nontrivial]` witness verifying the Ledoux–Talagrand weak-versus-strong variance comparison on
a genuine nontrivial probability space (`Bool` with fair coin measure). -/
theorem exists_nontrivial_ledoux_talagrand_variance_witness :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (_ : Nontrivial Ω) (μ : Measure Ω)
      (_ : IsProbabilityMeasure μ) (X : Fin 1 → Ω → Bool) (f : Unit → Bool → ℝ),
      (∀ i, Measurable (X i)) ∧ iIndepFun X μ ∧ (∀ j, Measurable (f j)) ∧
      (∀ j y, |f j y| ≤ 1) ∧ (∀ j i, ∫ ω, f j (X i ω) ∂μ = 0) ∧
      (⨆ j, ∑ i, ∫ ω, (f j (X i ω)) ^ 2 ∂μ) ≤ ∫ ω, (⨆ j, ∑ i, (f j (X i ω)) ^ 2) ∂μ ∧
      ∫ ω, (⨆ j, ∑ i, (f j (X i ω)) ^ 2) ∂μ ≤
        (⨆ j, ∑ i, ∫ ω, (f j (X i ω)) ^ 2 ∂μ) +
          8 * 1 * ∫ ω, (⨆ j, |∑ i, f j (X i ω)|) ∂μ := by
  let μ : Measure Bool := (1 / 2 : ℝ≥0∞) • Measure.dirac true +
    (1 / 2 : ℝ≥0∞) • Measure.dirac false
  have : IsProbabilityMeasure μ := ⟨by
    simp only [μ, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Measure.dirac_apply_of_mem (mem_univ _), mul_one]
    exact ENNReal.add_halves 1⟩
  let X : Fin 1 → Bool → Bool := fun _ b ↦ b
  let f : Unit → Bool → ℝ := fun _ b ↦ if b then 1 else -1
  have hX_m : ∀ i, Measurable (X i) := fun _ ↦ measurable_id
  have hX_ind : iIndepFun X μ := iIndepFun_iff_measure_inter_preimage_eq_mul.mpr fun s sets _ ↦ by
    rcases Finset.eq_empty_or_nonempty s with rfl | ⟨i, hi⟩
    · simp only [Finset.notMem_empty, iInter_of_empty, iInter_univ, Finset.prod_empty, measure_univ]
    · have hs : s = {i} :=
        Finset.eq_singleton_iff_unique_mem.mpr ⟨hi, fun j _ ↦ Subsingleton.elim j i⟩
      subst hs; simp
  have hf_m : ∀ j, Measurable (f j) := fun _ ↦ measurable_of_finite _
  have hf_b : ∀ j y, |f j y| ≤ 1 := fun _ b ↦ by cases b <;> norm_num [f]
  have hf_mean : ∀ j i, ∫ ω, f j (X i ω) ∂μ = 0 := fun _ _ ↦ by
    have : IsFiniteMeasure ((1 / 2 : ℝ≥0∞) • Measure.dirac true) := ⟨by simp⟩
    have : IsFiniteMeasure ((1 / 2 : ℝ≥0∞) • Measure.dirac false) := ⟨by simp⟩
    have h1 : Integrable (fun b : Bool ↦ f () b) ((1 / 2 : ℝ≥0∞) • Measure.dirac true) :=
      Integrable.of_finite
    have h2 : Integrable (fun b : Bool ↦ f () b) ((1 / 2 : ℝ≥0∞) • Measure.dirac false) :=
      Integrable.of_finite
    change ∫ b, f () b ∂μ = 0
    rw [integral_add_measure h1 h2, integral_smul_measure, integral_smul_measure,
      integral_dirac, integral_dirac]
    norm_num [f]
  refine ⟨Bool, inferInstance, inferInstance, μ, inferInstance, X, f,
    hX_m, hX_ind, hf_m, hf_b, hf_mean,
    iSup_sum_integral_sq_le_integral_iSup_sum_sq hX_m hf_m hf_b,
    integral_iSup_sum_sq_le_iSup_sum_integral_sq_add_eight_mul hX_m hX_ind hf_m zero_le_one hf_b
      hf_mean⟩

/-- `[Nontrivial]` witness verifying Talagrand's Bennett and Bernstein empirical process
inequalities on a genuine nontrivial probability space (`Bool` with fair coin measure). -/
theorem exists_nontrivial_talagrand_empirical_witness :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (_ : Nontrivial Ω) (μ : Measure Ω)
      (_ : IsProbabilityMeasure μ) (X : Fin 1 → Ω → Bool) (f : Unit → Bool → ℝ),
      (∀ i, Measurable (X i)) ∧ iIndepFun X μ ∧ (∀ j, Measurable (f j)) ∧
      (∀ j y, |f j y| ≤ 1) ∧ 0 < ∫ ω, (⨆ j, ∑ i, (f j (X i ω)) ^ 2) ∂μ ∧
      μ.real {ω | ∫ ω', (⨆ j, ∑ i, f j (X i ω')) ∂μ + 1 ≤ ⨆ j, ∑ i, f j (X i ω)} ≤
        exp (-(1 / 64) * (1 / 1) *
          log (1 + 1 * 1 / ∫ ω, (⨆ j, ∑ i, (f j (X i ω)) ^ 2) ∂μ)) ∧
      μ.real {ω | (⨆ j, ∑ i, f j (X i ω)) ≤ ∫ ω', (⨆ j, ∑ i, f j (X i ω')) ∂μ - 1} ≤
        exp (-(1 / 128) *
          (1 ^ 2 / ((∫ ω, (⨆ j, ∑ i, (f j (X i ω)) ^ 2) ∂μ) + 1 * 1))) := by
  let μ : Measure Bool := (1 / 2 : ℝ≥0∞) • Measure.dirac true +
    (1 / 2 : ℝ≥0∞) • Measure.dirac false
  have : IsProbabilityMeasure μ := ⟨by
    simp only [μ, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Measure.dirac_apply_of_mem (mem_univ _), mul_one]
    exact ENNReal.add_halves 1⟩
  let X : Fin 1 → Bool → Bool := fun _ b ↦ b
  let f : Unit → Bool → ℝ := fun _ b ↦ if b then 1 else -1
  have hX_m : ∀ i, Measurable (X i) := fun _ ↦ measurable_id
  have hX_ind : iIndepFun X μ := iIndepFun_iff_measure_inter_preimage_eq_mul.mpr fun s sets _ ↦ by
    rcases Finset.eq_empty_or_nonempty s with rfl | ⟨i, hi⟩
    · simp only [Finset.notMem_empty, iInter_of_empty, iInter_univ, Finset.prod_empty, measure_univ]
    · have hs : s = {i} :=
        Finset.eq_singleton_iff_unique_mem.mpr ⟨hi, fun j _ ↦ Subsingleton.elim j i⟩
      subst hs; simp
  have hf_m : ∀ j, Measurable (f j) := fun _ ↦ measurable_of_finite _
  have hf_b : ∀ j y, |f j y| ≤ 1 := fun _ b ↦ by cases b <;> norm_num [f]
  have hV : 0 < ∫ ω, (⨆ j, ∑ i, (f j (X i ω)) ^ 2) ∂μ := by
    have h1 : (fun ω : Bool ↦ ⨆ j : Unit, ∑ i : Fin 1, (f j (X i ω)) ^ 2) = fun _ ↦ 1 := by
      ext b; cases b <;> simp [f, X]
    rw [h1, integral_const, probReal_univ, smul_eq_mul, mul_one]
    exact zero_lt_one
  refine ⟨Bool, inferInstance, inferInstance, μ, inferInstance, X, f,
    hX_m, hX_ind, hf_m, hf_b, hV,
    talagrand_empirical_upper_bennett hX_m hX_ind hf_m zero_lt_one hf_b hV zero_le_one,
    talagrand_empirical_lower_bernstein hX_m hX_ind hf_m zero_lt_one hf_b zero_le_one⟩

end ProbabilityTheory
