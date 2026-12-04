module

public import PaperLib.MeasureTheory.Measure.OrbitCompactification.EuclideanMetric

import PaperLib.MeasureTheory.Measure.VagueCompactness
import Mathlib.MeasureTheory.Measure.FiniteMeasurePi
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-!
# Concentration-Compactness and Density on Euclidean Sub-Probability Orbits

Proves density of `ProbOrbit d` inside `(EuclideanOrbitComp d, metricSpace T)` (`d ≥ 1`) and
subsequential concentration-compactness for sequences of Borel sub-probability measures on
`EuclideanSpace ℝ (Fin d)`.

## Main declarations

- `MeasureTheory.EuclideanOrbitComp.denseRange_embedProbOrbit`
- `MeasureTheory.EuclideanOrbitComp.exists_subseq_tendsto_of_subProb`
-/

@[expose] public section

noncomputable section

open Filter Set Topology MeasureTheory
open scoped ENNReal NNReal BigOperators CompactlySupported BoundedContinuousFunction

namespace MeasureTheory

namespace EuclideanOrbitComp

section ConcentrationCompactness

variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)

private lemma integral_finset_sum_measure {α ι : Type*} [MeasurableSpace α]
    (s : Finset ι) (μ : ι → Measure α) (f : α → ℝ) (hf : ∀ i ∈ s, Integrable f (μ i)) :
    Integrable f (∑ i ∈ s, μ i) ∧ ∫ x, f x ∂(∑ i ∈ s, μ i) = ∑ i ∈ s, ∫ x, f x ∂(μ i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s has ih =>
    have hrest := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have ha := hf a (Finset.mem_insert_self a s)
    rw [Finset.sum_insert has, Finset.sum_insert has]
    exact ⟨integrable_add_measure.mpr ⟨ha, hrest.1⟩,
      (integral_add_measure ha hrest.1).trans (by rw [hrest.2])⟩

private lemma measure_finset_sum_apply {α ι : Type*} [MeasurableSpace α]
    (s : Finset ι) (ν : ι → Measure α) (A : Set α) : (∑ a ∈ s, ν a) A = ∑ a ∈ s, ν a A := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s has ih => rw [Finset.sum_insert has, Finset.sum_insert has, add_apply, ih]

private lemma measure_pi_sum {ι : Type*} [Fintype ι] {k : ℕ} (ν : ι → Measure E)
    [∀ a, IsFiniteMeasure (ν a)] :
    Measure.pi (fun _ : Fin k ↦ ∑ a : ι, ν a) =
      ∑ σ : Fin k → ι, Measure.pi (fun i ↦ ν (σ i)) := by
  have : IsFiniteMeasure (∑ a : ι, ν a) :=
    ⟨by rw [measure_finset_sum_apply]
        exact ENNReal.sum_lt_top.mpr fun a _ ↦ measure_lt_top (ν a) Set.univ⟩
  classical
  refine Measure.pi_eq fun s _ ↦ ?_
  simp only [measure_finset_sum_apply, Measure.pi_pi]
  exact (Fintype.prod_sum fun i a ↦ ν a (s i)).symm

private lemma abs_evalSubProb_sub_restrict_le {k : ℕ} (f : EuclidDiagC0 d k) (μ : SubProbMeasure d)
    {S : Set E} (hS : MeasurableSet S) :
    |evalSubProb f μ - evalSubProb f ⟨μ.1.restrict S, (Measure.restrict_le_self _).trans μ.2⟩| ≤
      f.supNorm * (k : ℝ) * (μ.1 Sᶜ).toReal := by
  classical
  let ν : Fin 2 → Measure E := ![μ.1.restrict S, μ.1.restrict Sᶜ]
  have : ∀ a, IsFiniteMeasure (ν a) := fun a ↦ by
    fin_cases a <;> exact ⟨lt_of_le_of_lt (Measure.restrict_le_self _) (measure_lt_top _ _)⟩
  have hsum : ∑ a : Fin 2, ν a = μ.1 := by
    simp [ν, Fin.sum_univ_two, Measure.restrict_add_restrict_compl hS]
  have hint : ∀ σ : Fin k → Fin 2, Integrable f (Measure.pi fun i ↦ ν (σ i)) := fun σ ↦
    Integrable.of_bound f.continuous_toFun.aestronglyMeasurable f.supNorm
      (ae_of_all _ fun x ↦ by rw [Real.norm_eq_abs]; exact f.abs_apply_le_supNorm x)
  have hpi : (Measure.pi fun _ : Fin k ↦ μ.1) =
      ∑ σ : Fin k → Fin 2, Measure.pi fun i ↦ ν (σ i) := by
    rw [← hsum, measure_pi_sum]
  rw [evalSubProb_def, evalSubProb_def, hpi, (integral_finset_sum_measure _ _ _ fun σ _ ↦ hint σ).2]
  let σ₀ : Fin k → Fin 2 := fun _ ↦ 0
  rw [show (∑ σ : Fin k → Fin 2, ∫ x, f x ∂(Measure.pi fun i ↦ ν (σ i))) -
      ∫ x, f x ∂(Measure.pi fun _ : Fin k ↦ μ.1.restrict S) =
      ∑ σ ∈ Finset.univ.erase σ₀, ∫ x, f x ∂(Measure.pi fun i ↦ ν (σ i)) by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ σ₀)]; simp [σ₀, ν]]
  have hterm : ∀ σ : Fin k → Fin 2,
      |∫ x, f x ∂(Measure.pi fun i ↦ ν (σ i))| ≤
        f.supNorm * ∏ i : Fin k, (ν (σ i)).real Set.univ := fun σ ↦ by
    rw [← Real.norm_eq_abs]
    have h := norm_integral_le_of_norm_le_const (μ := Measure.pi fun i ↦ ν (σ i)) (C := f.supNorm)
      (ae_of_all _ fun x ↦ by rw [Real.norm_eq_abs]; exact f.abs_apply_le_supNorm x)
    rwa [Measure.real, ← Set.pi_univ (Set.univ : Set (Fin k)), Measure.pi_pi,
      ENNReal.toReal_prod] at h
  have hprod_sum : ∑ σ ∈ Finset.univ.erase σ₀, ∏ i : Fin k, (ν (σ i)).real Set.univ =
      (mass μ) ^ k - ((μ.1 S).toReal) ^ k := by
    have hall := Finset.add_sum_erase (Finset.univ : Finset (Fin k → Fin 2))
      (fun σ ↦ ∏ i : Fin k, (ν (σ i)).real Set.univ) (Finset.mem_univ σ₀)
    have htot : ∑ σ : Fin k → Fin 2, ∏ i : Fin k, (ν (σ i)).real Set.univ = (mass μ) ^ k := by
      rw [← Fintype.sum_pow (fun a : Fin 2 ↦ (ν a).real Set.univ) k]; congr 1
      simp only [ν, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Measure.real,
        Measure.restrict_apply_univ, mass_def]
      rw [← ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _),
        measure_add_measure_compl hS]
    have h0 : ∏ _i : Fin k, (ν 0).real Set.univ = ((μ.1 S).toReal) ^ k := by simp [ν, Measure.real]
    linarith
  have hpow : ∀ (n : ℕ) {a b : ℝ}, 0 ≤ a → a ≤ b → b ≤ 1 → b ^ n - a ^ n ≤ (n : ℝ) * (b - a) := by
    intro n a b ha hab hb; induction n with
    | zero => simp
    | succ m ih =>
      have hbm : b ^ m ≤ 1 := pow_le_one₀ (ha.trans hab) hb
      have hnn : 0 ≤ b ^ m - a ^ m := sub_nonneg.mpr (pow_le_pow_left₀ ha hab m)
      have h1 : (b - a) * b ^ m + a * (b ^ m - a ^ m) ≤ (b - a) * 1 + 1 * ((m : ℝ) * (b - a)) := by
        have hba : 0 ≤ b - a := sub_nonneg.mpr hab
        exact add_le_add (mul_le_mul_of_nonneg_left hbm hba)
          (mul_le_mul (hab.trans hb) ih hnn zero_le_one)
      have hsp : b ^ (m + 1) - a ^ (m + 1) = (b - a) * b ^ m + a * (b ^ m - a ^ m) := by ring
      push_cast; linarith
  have hsub : mass μ - (μ.1 S).toReal = (μ.1 Sᶜ).toReal := by
    rw [mass_def, ← measure_add_measure_compl hS,
      ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]; ring
  calc |∑ σ ∈ Finset.univ.erase σ₀, ∫ x, f x ∂(Measure.pi fun i ↦ ν (σ i))|
      ≤ ∑ σ ∈ Finset.univ.erase σ₀, f.supNorm * ∏ i : Fin k, (ν (σ i)).real Set.univ :=
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun σ _ ↦ hterm σ)
    _ = f.supNorm * ((mass μ) ^ k - ((μ.1 S).toReal) ^ k) := by rw [← Finset.mul_sum, hprod_sum]
    _ ≤ f.supNorm * ((k : ℝ) * (mass μ - (μ.1 S).toReal)) := mul_le_mul_of_nonneg_left
        (hpow k ENNReal.toReal_nonneg (ENNReal.toReal_mono (measure_ne_top _ _)
          (measure_mono (subset_univ S))) (mass_le_one μ)) f.supNorm_nonneg
    _ = f.supNorm * (k : ℝ) * (μ.1 Sᶜ).toReal := by rw [hsub]; ring

private lemma tendsto_measure_compl_closedBall_zero (μ : SubProbMeasure d) :
    Tendsto (fun L : ℕ ↦ (μ.1 (Metric.closedBall (0 : E) (L : ℝ))ᶜ).toReal) atTop (𝓝 0) := by
  have hI := tendsto_measure_iInter_atTop (μ := μ.1)
    (s := fun L : ℕ ↦ (Metric.closedBall (0 : E) (L : ℝ))ᶜ)
    (fun _ ↦ (Metric.isClosed_closedBall.measurableSet.compl).nullMeasurableSet)
    (fun _ _ hab ↦ Set.compl_subset_compl.mpr
      (Metric.closedBall_subset_closedBall (Nat.cast_le.mpr hab)))
    ⟨0, measure_ne_top _ _⟩
  have hempty : (⋂ L : ℕ, (Metric.closedBall (0 : E) (L : ℝ))ᶜ) = ∅ := by
    ext x; simp only [mem_iInter, mem_compl_iff, Metric.mem_closedBall, dist_zero_right,
      mem_empty_iff_false, iff_false, not_forall, not_not]; exact exists_nat_ge ‖x‖
  rw [hempty, measure_empty] at hI
  have hres := (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp hI
  simpa only [Function.comp_def, ENNReal.toReal_zero] using hres

/-- For `d ≥ 1`, the probability orbits `ProbOrbit d` embed densely into
`(EuclideanOrbitComp d, metricSpace T)`. -/
theorem denseRange_embedProbOrbit [NeZero d] (T : EuclidDenseTestSeq d) :
    let _ : MetricSpace (EuclideanOrbitComp d) := metricSpace T
    DenseRange (embedProbOrbit (d := d)) := by
  classical
  let _ : MetricSpace (EuclideanOrbitComp d) := metricSpace T
  rw [Metric.denseRange_iff]; intro ξ ε hε
  obtain ⟨R₀, hR₀⟩ : ∃ R₀ : ℕ, 2 * (1 / 2 : ℝ) ^ R₀ < ε / 2 := by
    have ht : Tendsto (fun n : ℕ ↦ 2 * (1 / 2 : ℝ) ^ n) atTop (𝓝 0) := by
      simpa using tendsto_const_nhds.mul
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num : (1 / 2 : ℝ) < 1))
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp ht (ε / 2) (half_pos hε)
    exact ⟨N, by
      simpa [Real.dist_eq, abs_of_pos (by positivity : (0 : ℝ) < 2 * (1 / 2) ^ N)] using
        hN N le_rfl⟩
  let η : ℝ := ε / 4; have hη : 0 < η := by positivity
  let M : ℝ := 1 + ∑ r ∈ Finset.range R₀, T.supNorm r
  have hM_pos : 0 < M := by
    linarith [Finset.sum_nonneg fun r (_ : r ∈ Finset.range R₀) ↦ T.supNorm_nonneg r]
  have hsup_le_M : ∀ r ∈ Finset.range R₀, T.supNorm r ≤ M := fun r hr ↦ by
    linarith [Finset.single_le_sum (fun j _ ↦ T.supNorm_nonneg j) hr]
  let K : ℝ := 1 + ∑ r ∈ Finset.range R₀, (T.k r : ℝ)
  have hK_pos : 0 < K := by
    have : 0 ≤ ∑ r ∈ Finset.range R₀, (T.k r : ℝ) := Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
    linarith
  have hk_le_K : ∀ r ∈ Finset.range R₀, (T.k r : ℝ) ≤ K := fun r hr ↦ by
    linarith [Finset.single_le_sum
      (fun j (_ : j ∈ Finset.range R₀) ↦ (Nat.cast_nonneg (T.k j) : (0 : ℝ) ≤ _)) hr]
  obtain ⟨F, hF⟩ : ∃ F : Finset (NonzeroSubProbOrbit d),
      ∑' o : NonzeroSubProbOrbit d,
        (if o ∈ F then 0 else (ξ.mult o : ℝ) * o.mass) < η / (4 * M) := by
    have hlt : (∑' o, (ξ.mult o : ℝ) * o.mass) - η / (4 * M) < ∑' o, (ξ.mult o : ℝ) * o.mass :=
      sub_lt_self _ (div_pos hη (mul_pos (by norm_num) hM_pos))
    obtain ⟨F, hFgt⟩ : ∃ F : Finset (NonzeroSubProbOrbit d),
        (∑' o, (ξ.mult o : ℝ) * o.mass) - η / (4 * M) < ∑ o ∈ F, (ξ.mult o : ℝ) * o.mass := by
      have hnhds : Ioi ((∑' o, (ξ.mult o : ℝ) * o.mass) - η / (4 * M)) ∈
          𝓝 (∑' o, (ξ.mult o : ℝ) * o.mass) := Ioi_mem_nhds hlt
      obtain ⟨F, hF⟩ := Filter.eventually_atTop.mp (ξ.summable_mass.hasSum hnhds)
      exact ⟨F, hF F le_rfl⟩
    refine ⟨F, ?_⟩
    have hs1 : Summable fun o ↦ if o ∈ F then (ξ.mult o : ℝ) * o.mass else 0 :=
      summable_of_ne_finset_zero (s := F) fun o ho ↦ by simp [ho]
    have hs2 : Summable fun o ↦ if o ∈ F then (0 : ℝ) else (ξ.mult o : ℝ) * o.mass :=
      Summable.of_nonneg_of_le
        (fun o ↦ by by_cases h : o ∈ F <;> simp [h, mul_nonneg, Nat.cast_nonneg, o.mass_pos.le])
        (fun o ↦ by by_cases h : o ∈ F <;> simp [h, mul_nonneg, Nat.cast_nonneg, o.mass_pos.le])
        ξ.summable_mass
    have hsp : (∑ o ∈ F, (ξ.mult o : ℝ) * o.mass) +
        ∑' o, (if o ∈ F then 0 else (ξ.mult o : ℝ) * o.mass) = ∑' o, (ξ.mult o : ℝ) * o.mass := by
      rw [← show (∑' o, if o ∈ F then (ξ.mult o : ℝ) * o.mass else 0) =
          ∑ o ∈ F, (ξ.mult o : ℝ) * o.mass by
        rw [tsum_eq_sum (s := F) (fun o ho ↦ by simp [ho])]
        exact Finset.sum_congr rfl fun o ho ↦ by simp [ho],
        ← Summable.tsum_add hs1 hs2]
      congr 1; ext o; split_ifs <;> ring
    linarith
  let ι := Σ o : F, Fin (ξ.mult o.1)
  let α : ι → SubProbMeasure d := fun i ↦ i.1.1.rep
  have hsum_α_eval : ∀ r ∈ Finset.range R₀,
      |evalEuclidComp (T.f r) ξ - ∑ i : ι, evalSubProb (T.f r) (α i)| < η / 4 := fun r hr ↦ by
    have hsum_F : ∑ i : ι, evalSubProb (T.f r) (α i) =
        ∑ o ∈ F, (ξ.mult o : ℝ) * evalSubProb (T.f r) o.rep := by
      rw [Fintype.sum_sigma, Finset.univ_eq_attach, ← Finset.sum_attach F]
      exact Finset.sum_congr rfl fun o _ ↦ by simp [α]
    rw [hsum_F, evalEuclidComp_def]
    have hs1 : Summable fun o ↦ if o ∈ F then (ξ.mult o : ℝ) * evalSubProb (T.f r) o.rep else 0 :=
      summable_of_ne_finset_zero (s := F) fun o ho ↦ by simp [ho]
    have hsub : (∑' o, (ξ.mult o : ℝ) * evalSubProb (T.f r) o.rep) -
        ∑ o ∈ F, (ξ.mult o : ℝ) * evalSubProb (T.f r) o.rep =
        ∑' o, if o ∈ F then 0 else (ξ.mult o : ℝ) * evalSubProb (T.f r) o.rep := by
      rw [← show (∑' o, if o ∈ F then (ξ.mult o : ℝ) * evalSubProb (T.f r) o.rep else 0) =
          ∑ o ∈ F, (ξ.mult o : ℝ) * evalSubProb (T.f r) o.rep by
        rw [tsum_eq_sum (s := F) (fun o ho ↦ by simp [ho])]
        exact Finset.sum_congr rfl fun o ho ↦ by simp [ho],
        ← Summable.tsum_sub (summable_evalEuclidComp (T.f r) (by linarith [T.hk r]) ξ) hs1]
      congr 1; ext o; split_ifs <;> ring
    rw [hsub, ← Real.norm_eq_abs]
    have hle_o : ∀ o : NonzeroSubProbOrbit d,
        ‖if o ∈ F then (0 : ℝ) else (ξ.mult o : ℝ) * evalSubProb (T.f r) o.rep‖ ≤
          M * (if o ∈ F then 0 else (ξ.mult o : ℝ) * o.mass) := fun o ↦ by
      split_ifs
      · simp
      · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
        have h1 : |evalSubProb (T.f r) o.rep| ≤ M * o.mass := by
          have h2 : |evalSubProb (T.f r) o.rep| ≤ (T.f r).supNorm * o.mass ^ T.k r := by
            simpa only [NonzeroSubProbOrbit.mass_rep] using abs_evalSubProb_le (T.f r) o.rep
          have hsup' : (T.f r).supNorm ≤ M := hsup_le_M r hr
          exact h2.trans (mul_le_mul hsup' (pow_mass_le_mass (by linarith [T.hk r]) o)
            (pow_nonneg o.mass_pos.le _) hM_pos.le)
        calc (ξ.mult o : ℝ) * |evalSubProb (T.f r) o.rep| ≤ (ξ.mult o : ℝ) * (M * o.mass) :=
              mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)
          _ = M * ((ξ.mult o : ℝ) * o.mass) := by ring
    have hs_tail : Summable fun o ↦ if o ∈ F then (0 : ℝ) else (ξ.mult o : ℝ) * o.mass :=
      Summable.of_nonneg_of_le
        (fun o ↦ by by_cases h : o ∈ F <;> simp [h, mul_nonneg, Nat.cast_nonneg, o.mass_pos.le])
        (fun o ↦ by by_cases h : o ∈ F <;> simp [h, mul_nonneg, Nat.cast_nonneg, o.mass_pos.le])
        ξ.summable_mass
    have hs_f := Summable.of_norm_bounded (hs_tail.mul_left M) hle_o
    calc ‖∑' o, if o ∈ F then 0 else (ξ.mult o : ℝ) * evalSubProb (T.f r) o.rep‖
        ≤ ∑' o, M * (if o ∈ F then 0 else (ξ.mult o : ℝ) * o.mass) :=
          (norm_tsum_le_tsum_norm hs_f.norm).trans
            (Summable.tsum_le_tsum hle_o hs_f.norm (hs_tail.mul_left M))
      _ = M * ∑' o, (if o ∈ F then 0 else (ξ.mult o : ℝ) * o.mass) := tsum_mul_left
      _ < M * (η / (4 * M)) := mul_lt_mul_of_pos_left hF hM_pos
      _ = η / 4 := by field_simp
  have htend_L :
      Tendsto (fun L : ℕ ↦ ∑ i : ι, ((α i).1 (Metric.closedBall (0 : E) (L : ℝ))ᶜ).toReal)
        atTop (𝓝 0) := by
    have h0 : (0 : ℝ) = ∑ _i : ι, (0 : ℝ) := by simp
    rw [h0]; exact tendsto_finsetSum _ fun i _ ↦ tendsto_measure_compl_closedBall_zero (α i)
  obtain ⟨L₀, hL₀⟩ := Metric.tendsto_atTop.mp htend_L (η / (4 * M * K)) (by positivity)
  let L : ℕ := max L₀ 1
  have hL_lt :
      ∑ i : ι, ((α i).1 (Metric.closedBall (0 : E) (L : ℝ))ᶜ).toReal < η / (4 * M * K) := by
    have h1 := hL₀ L (le_max_left _ _)
    rwa [Real.dist_eq, sub_zero,
      abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg)] at h1
  let B_L : Set E := Metric.closedBall (0 : E) (L : ℝ)
  let β : ι → SubProbMeasure d :=
    fun i ↦ ⟨(α i).1.restrict B_L, (Measure.restrict_le_self _).trans (α i).2⟩
  have hsum_β_le : ∑ i : ι, mass (β i) ≤ 1 := by
    have h1 : ∑ i : ι, mass (β i) ≤ ∑ i : ι, mass (α i) := Finset.sum_le_sum fun i _ ↦
      ENNReal.toReal_mono (measure_ne_top _ _) (Measure.restrict_le_self _)
    have h2 : ∑ i : ι, mass (α i) = ∑ o ∈ F, (ξ.mult o : ℝ) * o.mass := by
      rw [Fintype.sum_sigma, Finset.univ_eq_attach, ← Finset.sum_attach F]
      exact Finset.sum_congr rfl fun o _ ↦ by simp [α]
    have h3 := ξ.summable_mass.sum_le_tsum F fun o _ ↦ mul_nonneg (Nat.cast_nonneg _) o.mass_pos.le
    linarith [ξ.totalMass_le_one]
  let m_rem : ℝ := 1 - ∑ i : ι, mass (β i)
  have hm_rem_nn : 0 ≤ m_rem := sub_nonneg.mpr hsum_β_le
  have hm_rem_le : m_rem ≤ 1 := by
    linarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) ↦ mass_nonneg (β i)]
  obtain ⟨P₀, hP₀⟩ := exists_nat_gt (4 * M / η)
  let P : ℕ := P₀ + 1; have hP_pos : (0 : ℝ) < (P : ℝ) := by positivity
  have hMP : M / (P : ℝ) < η / 4 := by
    rw [div_lt_iff₀ hP_pos]; have := (div_lt_iff₀ hη).mp hP₀; dsimp [P]; push_cast; nlinarith
  choose R_f hR_f_pos hR_f using fun r : ℕ ↦
    (T.f r).exists_radius_abs_lt (T.hk r) (by positivity : 0 < η / 4)
  let R : ℝ := 2 * (L : ℝ) + 1 + ∑ r ∈ Finset.range R₀, R_f r
  have hR_pos : 0 < R := by
    dsimp only [R]
    have hnn : 0 ≤ ∑ r ∈ Finset.range R₀, R_f r := Finset.sum_nonneg fun r _ ↦ (hR_f_pos r).le
    have hLnn : (0 : ℝ) ≤ (L : ℝ) := Nat.cast_nonneg L
    linarith
  let e₀ : E := EuclideanSpace.single ⟨0, Nat.pos_of_ne_zero (NeZero.ne d)⟩ (1 : ℝ)
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  let eqv := Fintype.equivFin (ι ⊕ Fin P)
  let center : ι ⊕ Fin P → E := fun a ↦ (((eqv a).1 : ℝ) * R) • e₀
  let ν : ι ⊕ Fin P → Measure E := Sum.elim (fun i ↦ translate (center (Sum.inl i)) (β i).1)
    (fun j ↦ ENNReal.ofReal (m_rem / (P : ℝ)) • Measure.dirac (center (Sum.inr j)))
  have : ∀ a, IsFiniteMeasure (ν a) := fun a ↦ by
    cases a with
    | inl i => dsimp [ν]; exact instIsFiniteMeasureTranslate _ _
    | inr j =>
      dsimp [ν]
      exact ⟨by
        rw [smul_apply, Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply,
          smul_eq_mul, mul_one]
        exact ENNReal.ofReal_lt_top⟩
  have hν_univ : (∑ a : ι ⊕ Fin P, ν a) Set.univ = 1 := by
    rw [measure_finset_sum_apply, Fintype.sum_sum_type]
    have h1 : ∑ i : ι, ν (Sum.inl i) Set.univ = ENNReal.ofReal (∑ i : ι, mass (β i)) := by
      rw [ENNReal.ofReal_sum_of_nonneg fun i _ ↦ mass_nonneg (β i)]
      exact Finset.sum_congr rfl fun i _ ↦ by
        simp [ν, mass_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
    have h2 : ∑ j : Fin P, ν (Sum.inr j) Set.univ = ENNReal.ofReal m_rem := by
      simp only [ν, Sum.elim_inr, smul_apply, smul_eq_mul,
        Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, mul_one,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
        mul_div_cancel₀ _ hP_pos.ne']
    rw [h1, h2, ← ENNReal.ofReal_add (Finset.sum_nonneg fun i _ ↦ mass_nonneg (β i)) hm_rem_nn,
      show (∑ i : ι, mass (β i)) + m_rem = 1 by dsimp [m_rem]; ring, ENNReal.ofReal_one]
  let μ : ProbMeasure d := ⟨⟨∑ a : ι ⊕ Fin P, ν a, le_of_eq hν_univ⟩, hν_univ⟩
  refine ⟨toProbOrbit μ, ?_⟩
  rw [dist_metricSpace, euclidMVDist_comm, euclidMVDist_def,
    ← (summable_euclidMVDist T (embedProbOrbit (toProbOrbit μ)) ξ).sum_add_tsum_nat_add R₀]
  have htail_dist : ∑' r : ℕ, (1 / 2 ^ (r + R₀ + 1) : ℝ) * (1 / (1 + T.supNorm (r + R₀))) *
      |evalEuclidComp (T.f (r + R₀)) (embedProbOrbit (toProbOrbit μ)) -
        evalEuclidComp (T.f (r + R₀)) ξ| < ε / 2 := by
    have hle := Summable.tsum_le_tsum
      (fun r ↦ euclidMVDist_term_le T (embedProbOrbit (toProbOrbit μ)) ξ (r + R₀))
      ((summable_euclidMVDist T (embedProbOrbit (toProbOrbit μ)) ξ).comp_injective
        (add_left_injective R₀))
      (summable_geometric_two.comp_injective (add_left_injective R₀))
    have hgeom : ∑' r : ℕ, (1 / 2 : ℝ) ^ (r + R₀) = 2 * (1 / 2 : ℝ) ^ R₀ := by
      simp_rw [pow_add, tsum_mul_right, tsum_geometric_two]
    linarith
  have hhead_bound : ∀ r ∈ Finset.range R₀,
      |evalEuclidComp (T.f r) (embedProbOrbit (toProbOrbit μ)) - evalEuclidComp (T.f r) ξ| < η := by
    intro r hr
    rw [evalEuclidComp_embedProbOrbit, evalSubProb_eq_of_toSubProbOrbit_eq (T.f r)
      (by change toSubProbOrbit (toProbOrbit μ).1.rep = toSubProbOrbit μ.1
          rw [SubProbOrbit.toSubProbOrbit_rep]; rfl)]
    have htrunc :
        |∑ i : ι, evalSubProb (T.f r) (β i) - ∑ i : ι, evalSubProb (T.f r) (α i)| < η / 4 := by
      rw [← Finset.sum_sub_distrib]
      calc |∑ i : ι, (evalSubProb (T.f r) (β i) - evalSubProb (T.f r) (α i))|
          ≤ ∑ i : ι, M * K * ((α i).1 B_Lᶜ).toReal := (Finset.abs_sum_le_sum_abs _ _).trans <|
            Finset.sum_le_sum fun i _ ↦ by
              rw [abs_sub_comm]
              exact (abs_evalSubProb_sub_restrict_le (T.f r) (α i)
                Metric.isClosed_closedBall.measurableSet).trans <|
                mul_le_mul_of_nonneg_right (mul_le_mul (hsup_le_M r hr) (hk_le_K r hr)
                  (Nat.cast_nonneg _) hM_pos.le) ENNReal.toReal_nonneg
        _ = M * K * ∑ i : ι, ((α i).1 B_Lᶜ).toReal := by rw [← Finset.mul_sum]
        _ < M * K * (η / (4 * M * K)) := mul_lt_mul_of_pos_left hL_lt (mul_pos hM_pos hK_pos)
        _ = η / 4 := by field_simp
    have hsep : |evalSubProb (T.f r) μ.1 - ∑ i : ι, evalSubProb (T.f r) (β i)| < η / 2 := by
      have hint_σ :
          ∀ σ : Fin (T.k r) → ι ⊕ Fin P, Integrable (T.f r) (Measure.pi fun b ↦ ν (σ b)) :=
        fun σ ↦ Integrable.of_bound (T.f r).continuous_toFun.aestronglyMeasurable (T.supNorm r)
          (ae_of_all _ fun x ↦ by rw [Real.norm_eq_abs]; exact (T.f r).abs_apply_le_supNorm x)
      rw [evalSubProb_def]; change |∫ x, T.f r x ∂(Measure.pi fun _ ↦ ∑ a, ν a) - _| < η / 2
      rw [measure_pi_sum, (integral_finset_sum_measure _ _ _ fun σ _ ↦ hint_σ σ).2]
      let cL : ι → Fin (T.k r) → ι ⊕ Fin P := fun i _ ↦ Sum.inl i
      let cR : Fin P → Fin (T.k r) → ι ⊕ Fin P := fun j _ ↦ Sum.inr j
      have hcL : Function.Injective cL :=
        fun _ _ h ↦ Sum.inl.inj (congrFun h ⟨0, by linarith [T.hk r]⟩)
      have hcR : Function.Injective cR :=
        fun _ _ h ↦ Sum.inr.inj (congrFun h ⟨0, by linarith [T.hk r]⟩)
      let S₁ := Finset.univ.image cL
      let S₂ := Finset.univ.image cR
      let S₃ := Finset.univ \ (S₁ ∪ S₂)
      have hdisj : Disjoint S₁ S₂ := Finset.disjoint_left.mpr fun σ h1 h2 ↦ by
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h1; obtain ⟨j, _, hj⟩ := Finset.mem_image.mp h2
        exact Sum.inl_ne_inr (congrFun hj ⟨0, by linarith [T.hk r]⟩).symm
      have hS₁ : ∑ σ ∈ S₁, ∫ x, T.f r x ∂(Measure.pi fun b ↦ ν (σ b)) =
          ∑ i : ι, evalSubProb (T.f r) (β i) := by
        rw [Finset.sum_image fun _ _ _ _ h ↦ hcL h]
        exact Finset.sum_congr rfl fun i _ ↦ by
          simpa [cL, ν, evalSubProb_def, translateSubProb_def] using
            evalSubProb_translateSubProb (T.f r) (center (Sum.inl i)) (β i)
      have hpart : (∑ σ : Fin (T.k r) → ι ⊕ Fin P, ∫ x, T.f r x ∂(Measure.pi fun b ↦ ν (σ b))) =
          (∑ σ ∈ S₁, ∫ x, T.f r x ∂(Measure.pi fun b ↦ ν (σ b))) +
          (∑ σ ∈ S₂, ∫ x, T.f r x ∂(Measure.pi fun b ↦ ν (σ b))) +
          ∑ σ ∈ S₃, ∫ x, T.f r x ∂(Measure.pi fun b ↦ ν (σ b)) := by
        rw [← Finset.sum_union hdisj, ← Finset.sum_sdiff (Finset.subset_univ (S₁ ∪ S₂))]
        dsimp only [S₃]; ring
      rw [hpart, hS₁, show ∀ a b c : ℝ, a + b + c - a = b + c by intros; ring]
      have hS₂ : |∑ σ ∈ S₂, ∫ x, T.f r x ∂(Measure.pi fun b ↦ ν (σ b))| < η / 4 := by
        rw [Finset.sum_image fun _ _ _ _ h ↦ hcR h]
        have hpow : (m_rem / (P : ℝ)) ^ T.k r ≤ (1 / (P : ℝ)) ^ 2 :=
          (pow_le_pow_left₀ (div_nonneg hm_rem_nn hP_pos.le)
            (div_le_div_of_nonneg_right hm_rem_le hP_pos.le) _).trans
            (pow_le_pow_of_le_one (by positivity)
              (by rw [div_le_one hP_pos]; exact_mod_cast Nat.succ_pos P₀) (T.hk r))
        calc |∑ j : Fin P, ∫ x, T.f r x ∂(Measure.pi fun _ ↦ ν (Sum.inr j))|
            ≤ ∑ _j : Fin P, T.supNorm r * (m_rem / (P : ℝ)) ^ T.k r :=
              (Finset.abs_sum_le_sum_abs _ _).trans <| Finset.sum_le_sum fun j _ ↦ by
                rw [← Real.norm_eq_abs]
                have hb := norm_integral_le_of_norm_le_const
                  (μ := Measure.pi fun _ : Fin (T.k r) ↦ ν (Sum.inr j)) (C := T.supNorm r)
                  (ae_of_all _ fun x ↦ by
                    rw [Real.norm_eq_abs]; exact (T.f r).abs_apply_le_supNorm x)
                rwa [Measure.real, ← Set.pi_univ (Set.univ : Set (Fin (T.k r))), Measure.pi_pi,
                  ENNReal.toReal_prod, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
                  show (ν (Sum.inr j) Set.univ).toReal = m_rem / (P : ℝ) by
                    simp [ν, ENNReal.toReal_ofReal (div_nonneg hm_rem_nn hP_pos.le)]] at hb
          _ = (P : ℝ) * (T.supNorm r * (m_rem / (P : ℝ)) ^ T.k r) := by simp
          _ ≤ (P : ℝ) * (M * (1 / (P : ℝ)) ^ 2) := mul_le_mul_of_nonneg_left
              (mul_le_mul (hsup_le_M r hr) hpow
                (pow_nonneg (div_nonneg hm_rem_nn hP_pos.le) _) hM_pos.le)
              hP_pos.le
          _ = M / (P : ℝ) := by field_simp
          _ < η / 4 := hMP
      have hS₃ : |∑ σ ∈ S₃, ∫ x, T.f r x ∂(Measure.pi fun b ↦ ν (σ b))| ≤ η / 4 := by
        have hsupp_ν :
            ∀ a : ι ⊕ Fin P, ν a (Metric.closedBall (center a) (L : ℝ))ᶜ = 0 := fun a ↦ by
          cases a with
          | inl i =>
            dsimp only [ν, Sum.elim_inl, β]
            rw [translate_def, Measure.map_apply
              (by fun_prop : Continuous fun x ↦ center (Sum.inl i) + x).measurable
              Metric.isClosed_closedBall.measurableSet.compl,
              Measure.restrict_apply
                ((by fun_prop : Continuous fun x ↦ center (Sum.inl i) + x).measurable
                  Metric.isClosed_closedBall.measurableSet.compl)]
            rw [show (fun x ↦ center (Sum.inl i) + x) ⁻¹'
                (Metric.closedBall (center (Sum.inl i)) (L : ℝ))ᶜ ∩ B_L = ∅ by
              ext x; simp [B_L], measure_empty]
          | inr j =>
            simp [ν, Measure.dirac_apply' _ Metric.isClosed_closedBall.measurableSet.compl]
        have hterm3 : ∀ σ ∈ S₃, |∫ x, T.f r x ∂(Measure.pi fun b ↦ ν (σ b))| ≤
            (η / 4) * ∏ b : Fin (T.k r), (ν (σ b)).real Set.univ := fun σ hσ ↦ by
          obtain ⟨b₁, b₂, hbne⟩ : ∃ b₁ b₂ : Fin (T.k r), σ b₁ ≠ σ b₂ := by
            by_contra hall; push Not at hall
            refine (Finset.mem_sdiff.mp hσ).2 ?_
            cases ha : σ ⟨0, by linarith [T.hk r]⟩ with
            | inl i => exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ i,
                funext fun b ↦ by change Sum.inl i = σ b; rw [← ha]; exact (hall b _).symm⟩)
            | inr j => exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨j, Finset.mem_univ j,
                funext fun b ↦ by change Sum.inr j = σ b; rw [← ha]; exact (hall b _).symm⟩)
          let box : Set (Fin (T.k r) → E) :=
            Set.univ.pi fun b ↦ Metric.closedBall (center (σ b)) (L : ℝ)
          have hbox0 : (Measure.pi fun b ↦ ν (σ b)) boxᶜ = 0 := by
            have hsub : boxᶜ ⊆ ⋃ b : Fin (T.k r), (fun x : Fin (T.k r) → E ↦ x b) ⁻¹'
                (Metric.closedBall (center (σ b)) (L : ℝ))ᶜ := fun x hx ↦ by
              simp only [box, mem_compl_iff, mem_univ_pi, not_forall] at hx
              obtain ⟨b, hb⟩ := hx; exact mem_iUnion.mpr ⟨b, hb⟩
            refine measure_mono_null hsub (measure_iUnion_null fun b ↦ ?_)
            rw [show (Measure.pi fun b' ↦ ν (σ b')) ((fun x : Fin (T.k r) → E ↦ x b) ⁻¹' _) =
                ((Measure.pi fun b' ↦ ν (σ b')).map (fun x ↦ x b)) _ from
                (Measure.map_apply (measurable_pi_apply b)
                  Metric.isClosed_closedBall.measurableSet.compl).symm,
              Measure.pi_map_eval, smul_apply, hsupp_ν (σ b), smul_zero]
          have hae : ∀ᵐ x ∂(Measure.pi fun b ↦ ν (σ b)), ‖T.f r x‖ ≤ η / 4 := by
            filter_upwards [compl_mem_ae_iff.mpr hbox0] with x hx
            have hx' : x ∈ box := not_not.mp hx
            rw [Real.norm_eq_abs]
            have hx1 : ‖x b₁ - center (σ b₁)‖ ≤ (L : ℝ) := by
              simpa [Metric.mem_closedBall, dist_eq_norm] using hx' b₁ (mem_univ _)
            have hx2 : ‖x b₂ - center (σ b₂)‖ ≤ (L : ℝ) := by
              simpa [Metric.mem_closedBall, dist_eq_norm] using hx' b₂ (mem_univ _)
            have hne_v : (eqv (σ b₁)).1 ≠ (eqv (σ b₂)).1 := fun h ↦ hbne (eqv.injective (Fin.ext h))
            have hdiff1 : (1 : ℝ) ≤ |((eqv (σ b₁)).1 : ℝ) - ((eqv (σ b₂)).1 : ℝ)| := by
              rcases lt_or_gt_of_ne hne_v with hlt | hgt
              · rw [abs_of_neg (sub_neg.mpr (Nat.cast_lt.mpr hlt))]
                have : ((eqv (σ b₁)).1 : ℝ) + 1 ≤ ((eqv (σ b₂)).1 : ℝ) := by exact_mod_cast hlt
                linarith
              · rw [abs_of_pos (sub_pos.mpr (Nat.cast_lt.mpr hgt))]
                have : ((eqv (σ b₂)).1 : ℝ) + 1 ≤ ((eqv (σ b₁)).1 : ℝ) := by exact_mod_cast hgt
                linarith
            have hcd : R ≤ ‖center (σ b₁) - center (σ b₂)‖ := by
              dsimp only [center]; rw [← sub_smul, norm_smul, he₀, mul_one, Real.norm_eq_abs,
                ← sub_mul, abs_mul, abs_of_pos hR_pos]; nlinarith
            have htri : ‖center (σ b₁) - center (σ b₂)‖ ≤
                ‖x b₁ - center (σ b₁)‖ + ‖x b₁ - x b₂‖ + ‖x b₂ - center (σ b₂)‖ := by
              rw [show center (σ b₁) - center (σ b₂) =
                -(x b₁ - center (σ b₁)) + (x b₁ - x b₂) + (x b₂ - center (σ b₂)) by abel]
              calc _ ≤ ‖-(x b₁ - center (σ b₁)) + (x b₁ - x b₂)‖ + ‖x b₂ - center (σ b₂)‖ :=
                    norm_add_le _ _
                _ ≤ ‖-(x b₁ - center (σ b₁))‖ + ‖x b₁ - x b₂‖ + ‖x b₂ - center (σ b₂)‖ := by
                    gcongr; exact norm_add_le _ _
                _ = _ := by rw [norm_neg]
            have hRf_le := Finset.single_le_sum (fun j _ ↦ (hR_f_pos j).le) hr
            exact (hR_f r x ⟨b₁, b₂, by linarith⟩).le
          rw [← Real.norm_eq_abs]
          have hb := norm_integral_le_of_norm_le_const (μ := Measure.pi fun b ↦ ν (σ b))
            (C := η / 4) hae
          rwa [Measure.real, ← Set.pi_univ (Set.univ : Set (Fin (T.k r))), Measure.pi_pi,
            ENNReal.toReal_prod] at hb
        calc |∑ σ ∈ S₃, ∫ x, T.f r x ∂(Measure.pi fun b ↦ ν (σ b))|
            ≤ ∑ σ ∈ S₃, (η / 4) * ∏ b : Fin (T.k r), (ν (σ b)).real Set.univ :=
              (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hterm3)
          _ ≤ ∑ σ : Fin (T.k r) → ι ⊕ Fin P, (η / 4) * ∏ b : Fin (T.k r), (ν (σ b)).real Set.univ :=
              Finset.sum_le_univ_sum_of_nonneg fun _ ↦
                mul_nonneg (by positivity) (Finset.prod_nonneg fun _ _ ↦ ENNReal.toReal_nonneg)
          _ = (η / 4) * (∑ a : ι ⊕ Fin P, (ν a).real Set.univ) ^ T.k r := by
              rw [← Finset.mul_sum, Fintype.sum_pow]
          _ = η / 4 := by
              have hs1 : ∑ a : ι ⊕ Fin P, (ν a).real Set.univ = 1 := by
                simp only [Measure.real]; rw [← ENNReal.toReal_sum fun a _ ↦ measure_ne_top _ _,
                  ← measure_finset_sum_apply, hν_univ, ENNReal.toReal_one]
              rw [hs1, one_pow, mul_one]
      linarith [abs_add_le (∑ σ ∈ S₂, ∫ x, T.f r x ∂(Measure.pi fun b ↦ ν (σ b)))
        (∑ σ ∈ S₃, ∫ x, T.f r x ∂(Measure.pi fun b ↦ ν (σ b)))]
    have h1 := hsum_α_eval r hr; rw [abs_sub_comm] at h1
    linarith [abs_sub_le (evalSubProb (T.f r) μ.1) (∑ i : ι, evalSubProb (T.f r) (β i))
        (evalEuclidComp (T.f r) ξ),
      abs_sub_le (∑ i : ι, evalSubProb (T.f r) (β i)) (∑ i : ι, evalSubProb (T.f r) (α i))
        (evalEuclidComp (T.f r) ξ)]
  have hhead_sum : ∑ r ∈ Finset.range R₀, (1 / 2 ^ (r + 1) : ℝ) * (1 / (1 + T.supNorm r)) *
      |evalEuclidComp (T.f r) (embedProbOrbit (toProbOrbit μ)) - evalEuclidComp (T.f r) ξ| ≤
      ε / 2 := by
    calc _ ≤ ∑ r ∈ Finset.range R₀, (1 / 2 ^ (r + 1) : ℝ) * η := Finset.sum_le_sum fun r hr ↦ by
            have h1 : 1 / (1 + T.supNorm r) ≤ 1 := div_le_one_of_le₀
              (by linarith [T.supNorm_nonneg r]) (by linarith [T.supNorm_nonneg r])
            rw [mul_assoc]; exact mul_le_mul_of_nonneg_left ((mul_le_mul h1 (hhead_bound r hr).le
              (abs_nonneg _) zero_le_one).trans_eq (one_mul _)) (by positivity)
      _ = (∑ r ∈ Finset.range R₀, (1 / 2 : ℝ) ^ (r + 1)) * η := by
          simp_rw [one_div_pow, ← Finset.sum_mul]
      _ ≤ 1 * η := mul_le_mul_of_nonneg_right (by
          have hle := (summable_geometric_two.mul_left (1 / 2)).sum_le_tsum
            (Finset.range R₀) fun _ _ ↦ by positivity
          have ht1 : ∑' r : ℕ, (1 / 2 : ℝ) ^ (r + 1) = 1 := by
            simp_rw [pow_succ', tsum_mul_left, tsum_geometric_two]; ring
          have hle' :
              ∑ r ∈ Finset.range R₀, (1 / 2 : ℝ) ^ (r + 1) ≤ ∑' r : ℕ, (1 / 2 : ℝ) ^ (r + 1) := by
            simpa only [pow_succ'] using hle
          linarith) hη.le
      _ ≤ ε / 2 := by dsimp [η]; linarith
  linarith

private def conc (ν : SubProbMeasure d) (r : ℝ) : ℝ :=
  ⨆ x : E, (ν.1 (Metric.closedBall x r)).toReal

private lemma conc_nonneg (ν : SubProbMeasure d) (r : ℝ) : 0 ≤ conc ν r :=
  Real.iSup_nonneg fun _ ↦ ENNReal.toReal_nonneg

private lemma conc_le_one (ν : SubProbMeasure d) (r : ℝ) : conc ν r ≤ 1 :=
  ciSup_le fun _ ↦ (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (subset_univ _))).trans
    (mass_le_one ν)

private def seqConc (ν : ℕ → SubProbMeasure d) : ℝ :=
  ⨆ r : ℕ, limsup (fun n ↦ conc (ν n) (r : ℝ)) atTop

private lemma seqConc_nonneg (ν : ℕ → SubProbMeasure d) : 0 ≤ seqConc ν :=
  Real.iSup_nonneg fun r ↦ le_limsup_of_frequently_le
    (Eventually.of_forall fun n ↦ conc_nonneg (ν n) (r : ℝ)).frequently
    ⟨1, eventually_map.mpr (Eventually.of_forall fun n ↦ conc_le_one (ν n) (r : ℝ))⟩

private lemma abs_evalSubProb_le_of_conc {k : ℕ} (hk : 2 ≤ k) (f : EuclidDiagC0 d k)
    (ν : SubProbMeasure d) {ε R : ℝ} (hε : 0 < ε)
    (hR : ∀ x : Fin k → E, (∃ i j : Fin k, R < ‖x i - x j‖) → |f x| < ε) :
    |evalSubProb f ν| ≤ ε + f.supNorm * conc ν R := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  let A : Set (Fin (m + 1) → E) := { x | ‖x ⟨1, by omega⟩ - x 0‖ ≤ R }
  have hA_meas : MeasurableSet A :=
    (isClosed_le ((continuous_apply (⟨1, by omega⟩ : Fin (m + 1))).sub (continuous_apply 0)).norm
      continuous_const).measurableSet
  have hbound : ∀ x : Fin (m + 1) → E, |f x| ≤ ε + A.indicator (fun _ ↦ f.supNorm) x := fun x ↦ by
    by_cases hx : x ∈ A
    · rw [Set.indicator_of_mem hx]; linarith [f.abs_apply_le_supNorm x]
    · rw [Set.indicator_of_notMem hx, add_zero]
      exact (hR x ⟨⟨1, by omega⟩, 0, not_le.mp hx⟩).le
  have hpiA : (Measure.pi fun _ : Fin (m + 1) ↦ ν.1) A ≤ ENNReal.ofReal (conc ν R) := by
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ E) 0
    have hmp := measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ ν.1) 0
    let S : Set (E × (Fin m → E)) := { p | p.1 ∈ Metric.closedBall (p.2 ⟨0, by omega⟩) R }
    have hS_meas : MeasurableSet S :=
      (isClosed_le (continuous_fst.dist ((continuous_apply _).comp continuous_snd))
        continuous_const).measurableSet
    have hpre : e ⁻¹' S = A := by
      ext x
      have h0 : (e x).1 = x 0 := rfl
      have h1 : (e x).2 ⟨0, by omega⟩ = x ⟨1, by omega⟩ := rfl
      simp only [mem_preimage, S, A, Set.mem_ofPred_eq, Metric.mem_closedBall, dist_eq_norm, h0, h1,
        norm_sub_rev]
    rw [← hpre, hmp.measure_preimage hS_meas.nullMeasurableSet, Measure.prod_apply_symm hS_meas]
    have hslice : ∀ y : Fin m → E, ν.1 ((·, y) ⁻¹' S) ≤ ENNReal.ofReal (conc ν R) := fun y ↦ by
      rw [show ((·, y) ⁻¹' S) = Metric.closedBall (y ⟨0, by omega⟩) R from rfl,
        ← ENNReal.ofReal_toReal (measure_ne_top _ _)]
      have hbdd : BddAbove (range fun x : E ↦ (ν.1 (Metric.closedBall x R)).toReal) :=
        ⟨1, by
          rintro _ ⟨z, rfl⟩
          exact (ENNReal.toReal_mono (measure_ne_top _ _)
            (measure_mono (subset_univ _))).trans (mass_le_one ν)⟩
      exact ENNReal.ofReal_le_ofReal (le_ciSup hbdd (y ⟨0, by omega⟩))
    calc ∫⁻ y, ν.1 ((·, y) ⁻¹' S) ∂(Measure.pi fun _ : Fin m ↦ ν.1)
        ≤ ENNReal.ofReal (conc ν R) * (Measure.pi fun _ : Fin m ↦ ν.1) Set.univ :=
          (lintegral_mono hslice).trans_eq (lintegral_const _)
      _ ≤ ENNReal.ofReal (conc ν R) * 1 := by
          gcongr
          rw [← Set.pi_univ (Set.univ : Set (Fin m)), Measure.pi_pi]
          exact Finset.prod_le_one fun _ _ ↦ ν.2
      _ = ENNReal.ofReal (conc ν R) := mul_one _
  have hpiA_real : (Measure.pi fun _ : Fin (m + 1) ↦ ν.1).real A ≤ conc ν R := by
    rw [Measure.real, ← ENNReal.toReal_ofReal (conc_nonneg ν R)]
    exact ENNReal.toReal_mono ENNReal.ofReal_ne_top hpiA
  refine (abs_integral_le_integral_abs (f := f)).trans ?_
  calc ∫ x, |f x| ∂(Measure.pi fun _ : Fin (m + 1) ↦ ν.1)
      ≤ ∫ x, (ε + A.indicator (fun _ ↦ f.supNorm) x) ∂(Measure.pi fun _ : Fin (m + 1) ↦ ν.1) :=
        integral_mono (f.integrable_pi ν).abs
          ((integrable_const ε).add ((integrable_const f.supNorm).indicator hA_meas)) hbound
    _ = ε * (mass ν) ^ (m + 1) + f.supNorm * (Measure.pi fun _ : Fin (m + 1) ↦ ν.1).real A := by
        rw [integral_add (integrable_const ε) ((integrable_const f.supNorm).indicator hA_meas),
          integral_const, integral_indicator_const _ hA_meas, smul_eq_mul, smul_eq_mul,
          pi_real_univ, mul_comm _ ε, mul_comm _ f.supNorm]
    _ ≤ ε * 1 + f.supNorm * conc ν R := add_le_add
        (mul_le_mul_of_nonneg_left (pow_le_one₀ (mass_nonneg ν) (mass_le_one ν)) hε.le)
        (mul_le_mul_of_nonneg_left hpiA_real f.supNorm_nonneg)
    _ = ε + f.supNorm * conc ν R := by ring

private lemma tendsto_evalSubProb_of_vague_and_mass {ρ : ℕ → SubProbMeasure d}
    {α : SubProbMeasure d} (hα_pos : 0 < mass α)
    (hvague : ∀ g : C_c(E, ℝ), Tendsto (fun n ↦ ∫ x, g x ∂(ρ n).1) atTop (𝓝 (∫ x, g x ∂α.1)))
    (hmass : Tendsto (fun n ↦ mass (ρ n)) atTop (𝓝 (mass α)))
    {k : ℕ} (f : EuclidDiagC0 d k) :
    Tendsto (fun n ↦ evalSubProb f (ρ n)) atTop (𝓝 (evalSubProb f α)) := by
  have hweak : ∀ g : E →ᵇ ℝ, Tendsto (fun n ↦ ∫ x, g x ∂(ρ n).1) atTop (𝓝 (∫ x, g x ∂α.1)) := by
    intro g; rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp (tendsto_measure_compl_closedBall_zero α)
      (ε / (4 * (‖g‖ + 1))) (by positivity)
    have hM_lt : (α.1 (Metric.closedBall (0 : E) (M : ℝ))ᶜ).toReal < ε / (4 * (‖g‖ + 1)) := by
      have h1 := hM M le_rfl
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg ENNReal.toReal_nonneg] at h1
    obtain ⟨χ0, hχ1, hχ2, _, hχ4⟩ := exists_continuousMap_one_of_isCompact_subset_isOpen
      (isCompact_closedBall (0 : E) (M : ℝ)) isOpen_univ (subset_univ _)
    let χ : C_c(E, ℝ) := ⟨χ0, hasCompactSupport_def.mpr hχ2⟩
    let gχ : C_c(E, ℝ) :=
      ⟨g.toContinuousMap * χ0, HasCompactSupport.mul_left (hasCompactSupport_def.mpr hχ2)⟩
    have hrem : ∀ ν : SubProbMeasure d,
        |∫ x, g x ∂ν.1 - ∫ x, gχ x ∂ν.1| ≤ ‖g‖ * (mass ν - ∫ x, χ x ∂ν.1) := by
      intro ν
      have hint_g : Integrable g ν.1 := Integrable.of_bound g.continuous.aestronglyMeasurable ‖g‖
        (ae_of_all _ fun x ↦ BoundedContinuousFunction.norm_coe_le_norm g x)
      rw [← integral_sub hint_g gχ.integrable, ← Real.norm_eq_abs]
      calc ‖∫ x, (g x - gχ x) ∂ν.1‖ ≤ ∫ x, ‖g x - gχ x‖ ∂ν.1 := norm_integral_le_integral_norm _
        _ ≤ ∫ x, ‖g‖ * (1 - χ x) ∂ν.1 := integral_mono (hint_g.sub gχ.integrable).norm
            (Integrable.const_mul ((integrable_const 1).sub χ.integrable) _) fun x ↦ by
              change |g x - g x * χ0 x| ≤ ‖g‖ * (1 - χ0 x)
              rw [show g x - g x * χ0 x = g x * (1 - χ0 x) by ring, abs_mul,
                abs_of_nonneg (sub_nonneg.mpr (hχ4 x).2)]
              exact mul_le_mul_of_nonneg_right
                (by simpa [Real.norm_eq_abs] using BoundedContinuousFunction.norm_coe_le_norm g x)
                (sub_nonneg.mpr (hχ4 x).2)
        _ = ‖g‖ * (mass ν - ∫ x, χ x ∂ν.1) := by
            rw [integral_const_mul, integral_sub (integrable_const 1) χ.integrable, integral_const,
              smul_eq_mul, mul_one, Measure.real, mass_def]
    have hα_rem : mass α - ∫ x, χ x ∂α.1 ≤ (α.1 (Metric.closedBall (0 : E) (M : ℝ))ᶜ).toReal := by
      have hge : (α.1 (Metric.closedBall (0 : E) (M : ℝ))).toReal ≤ ∫ x, χ x ∂α.1 := by
        rw [← Measure.real, ← integral_indicator_one Metric.isClosed_closedBall.measurableSet]
        exact integral_mono
          ((integrable_const 1).indicator Metric.isClosed_closedBall.measurableSet)
          χ.integrable fun x ↦ by
            by_cases hx : x ∈ Metric.closedBall (0 : E) (M : ℝ)
            · rw [Set.indicator_of_mem hx, Pi.one_apply]; exact (hχ1 hx).ge
            · rw [Set.indicator_of_notMem hx]; exact (hχ4 x).1
      have htot : mass α = (α.1 (Metric.closedBall (0 : E) (M : ℝ))).toReal +
          (α.1 (Metric.closedBall (0 : E) (M : ℝ))ᶜ).toReal := by
        rw [mass_def, ← measure_add_measure_compl Metric.isClosed_closedBall.measurableSet,
          ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
      linarith
    obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp (hvague gχ) (ε / 4) (by positivity)
    obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp (hmass.sub (hvague χ))
      (ε / (4 * (‖g‖ + 1))) (by positivity)
    refine ⟨max N₁ N₂, fun n hn ↦ ?_⟩
    have h1 : |∫ x, gχ x ∂(ρ n).1 - ∫ x, gχ x ∂α.1| < ε / 4 := by
      simpa only [Real.dist_eq] using hN₁ n ((le_max_left _ _).trans hn)
    have h2 :
        |(mass (ρ n) - ∫ x, χ x ∂(ρ n).1) - (mass α - ∫ x, χ x ∂α.1)| <
          ε / (4 * (‖g‖ + 1)) := by
      simpa only [Real.dist_eq] using hN₂ n ((le_max_right _ _).trans hn)
    have hnn_of : ∀ ν : SubProbMeasure d, 0 ≤ mass ν - ∫ x, χ x ∂ν.1 := fun ν ↦ by
      have hle := integral_mono χ.integrable (integrable_const (1 : ℝ)) (μ := ν.1) fun x ↦ (hχ4 x).2
      simp only [integral_const, smul_eq_mul, mul_one, Measure.real, ← mass_def] at hle; linarith
    have h3 : ‖g‖ * (mass α - ∫ x, χ x ∂α.1) ≤ ε / 4 := by
      have hne : (‖g‖ + 1) ≠ 0 := by positivity
      calc ‖g‖ * (mass α - ∫ x, χ x ∂α.1) ≤ (‖g‖ + 1) * (ε / (4 * (‖g‖ + 1))) :=
            mul_le_mul (by linarith) (hα_rem.trans hM_lt.le) (hnn_of α) (by positivity)
        _ = ε / 4 := by field_simp
    have h4 : ‖g‖ * (mass (ρ n) - ∫ x, χ x ∂(ρ n).1) < ε / 2 := by
      have hle : mass (ρ n) - ∫ x, χ x ∂(ρ n).1 < ε / (2 * (‖g‖ + 1)) := by
        have := (abs_lt.mp h2).2
        have hne : ‖g‖ + 1 ≠ 0 := by positivity
        linarith [show ε / (4 * (‖g‖ + 1)) + ε / (4 * (‖g‖ + 1)) = ε / (2 * (‖g‖ + 1)) by
          field_simp; ring]
      have hne : (‖g‖ + 1) ≠ 0 := by positivity
      calc ‖g‖ * (mass (ρ n) - ∫ x, χ x ∂(ρ n).1) ≤ (‖g‖ + 1) * (mass (ρ n) - ∫ x, χ x ∂(ρ n).1) :=
            mul_le_mul_of_nonneg_right (by linarith) (hnn_of (ρ n))
        _ < (‖g‖ + 1) * (ε / (2 * (‖g‖ + 1))) := mul_lt_mul_of_pos_left hle (by positivity)
        _ = ε / 2 := by field_simp
    rw [Real.dist_eq]
    have htri := abs_sub_le (∫ x, g x ∂(ρ n).1) (∫ x, gχ x ∂(ρ n).1) (∫ x, g x ∂α.1)
    have htri2 := abs_sub_le (∫ x, gχ x ∂(ρ n).1) (∫ x, gχ x ∂α.1) (∫ x, g x ∂α.1)
    rw [abs_sub_comm (∫ x, gχ x ∂α.1)] at htri2
    linarith [hrem (ρ n), hrem α]
  have hpi_smul : ∀ (c : ℝ≥0∞) (μ : Measure E), [IsFiniteMeasure μ] → c ≠ ⊤ →
      Measure.pi (fun _ : Fin k ↦ c • μ) = c ^ k • Measure.pi (fun _ : Fin k ↦ μ) :=
    fun c μ _ hc ↦ by
      have : IsFiniteMeasure (c • μ) :=
        ⟨by simp [ENNReal.mul_lt_top hc.lt_top (measure_lt_top μ _)]⟩
      refine Measure.pi_eq fun s _ ↦ ?_; simp [Measure.pi_pi, Finset.prod_mul_distrib]
  let mkProb : ∀ ν : SubProbMeasure d, 0 < mass ν → ProbabilityMeasure E := fun ν hν ↦
    ⟨(ν.1 Set.univ)⁻¹ • ν.1, ⟨by
      simp [ENNReal.inv_mul_cancel (Measure.measure_univ_eq_zero.not.mpr ((mass_pos_iff ν).mp hν))
        (measure_ne_top _ _)]⟩⟩
  let Pα := mkProb α hα_pos
  let Pn : ℕ → ProbabilityMeasure E := fun n ↦ if h : 0 < mass (ρ n) then mkProb (ρ n) h else Pα
  have hev_pos : ∀ᶠ n in atTop, 0 < mass (ρ n) := hmass.eventually (lt_mem_nhds hα_pos)
  have hP_tend : Tendsto Pn atTop (𝓝 Pα) := by
    rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]; intro g
    have h1 : Tendsto (fun n ↦ (mass (ρ n))⁻¹ * ∫ x, g x ∂(ρ n).1) atTop
        (𝓝 ((mass α)⁻¹ * ∫ x, g x ∂α.1)) := (hmass.inv₀ hα_pos.ne').mul (hweak g)
    have hPα_eq : ∫ x, g x ∂Pα = (mass α)⁻¹ * ∫ x, g x ∂α.1 := by
      change ∫ x, g x ∂((α.1 Set.univ)⁻¹ • α.1) = _
      rw [integral_smul_measure, ENNReal.toReal_inv, ← mass_def, smul_eq_mul]
    rw [hPα_eq]; refine h1.congr' ?_
    filter_upwards [hev_pos] with n hn
    change _ = ∫ x, g x ∂(Pn n : Measure E)
    simp only [Pn, hn, ↓reduceDIte, mkProb]
    change (mass (ρ n))⁻¹ * ∫ x, g x ∂(ρ n).1 = ∫ x, g x ∂(((ρ n).1 Set.univ)⁻¹ • (ρ n).1)
    rw [integral_smul_measure, ENNReal.toReal_inv, ← mass_def, smul_eq_mul]
  have hf_tend := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp
    (((ProbabilityMeasure.continuous_pi (α := fun _ : Fin k ↦ E)).tendsto (fun _ ↦ Pα)).comp
      (tendsto_pi_nhds.mpr fun _ ↦ hP_tend))) f.toBCF
  have heval_eq : ∀ (ν : SubProbMeasure d) (hν : 0 < mass ν),
      (mass ν) ^ k * ∫ x, f.toBCF x ∂(ProbabilityMeasure.pi fun _ : Fin k ↦ mkProb ν hν) =
        evalSubProb f ν := fun ν hν ↦ by
    have hinv_top : (ν.1 Set.univ)⁻¹ ≠ ⊤ :=
      ENNReal.inv_ne_top.mpr (Measure.measure_univ_eq_zero.not.mpr ((mass_pos_iff ν).mp hν))
    change (mass ν) ^ k * ∫ x, f x ∂(Measure.pi fun _ : Fin k ↦ (ν.1 Set.univ)⁻¹ • ν.1) =
      evalSubProb f ν
    rw [hpi_smul _ _ hinv_top, integral_smul_measure, ENNReal.toReal_pow, ENNReal.toReal_inv,
      ← mass_def, smul_eq_mul, inv_pow, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero k hν.ne'),
      one_mul, evalSubProb_def]
  have hmul := (hmass.pow k).mul hf_tend
  rw [heval_eq α hα_pos] at hmul
  refine hmul.congr' ?_; filter_upwards [hev_pos] with n hn
  change (mass (ρ n)) ^ k * ∫ x, f.toBCF x ∂(ProbabilityMeasure.pi fun _ : Fin k ↦ Pn n) = _
  simp only [Pn, hn, ↓reduceDIte]; exact heval_eq (ρ n) hn

private lemma exists_extract_step (ν : ℕ → SubProbMeasure d) :
    ∃ (ψ : ℕ → ℕ) (α : SubProbMeasure d) (σ : ℕ → SubProbMeasure d),
      StrictMono ψ ∧ seqConc ν ≤ 2 * mass α ∧
      Tendsto (fun n ↦ mass (ν (ψ n)) - mass (σ n)) atTop (𝓝 (mass α)) ∧
      ∀ (k : ℕ), 2 ≤ k → ∀ (f : EuclidDiagC0 d k),
        Tendsto (fun n ↦ evalSubProb f (ν (ψ n)) - evalSubProb f (σ n)) atTop
          (𝓝 (evalSubProb f α)) := by
  by_cases hq : seqConc ν ≤ 0
  · refine ⟨id, ⟨0, by simp⟩, ν, strictMono_id, by simp [mass_def]; linarith, by simp [mass_def],
      fun k hk f ↦ ?_⟩
    have h0 : evalSubProb f ⟨0, by simp⟩ = 0 := by
      have h := abs_evalSubProb_le f ⟨0, by simp⟩
      simpa [mass_def, zero_pow (by omega : k ≠ 0)] using h
    simp [h0]
  push Not at hq
  have hbdd_q : BddAbove (range fun r : ℕ ↦ limsup (fun n ↦ conc (ν n) (r : ℝ)) atTop) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨r, rfl⟩
    exact limsup_le_of_le
      (Filter.isCoboundedUnder_le_of_le atTop fun n ↦ conc_nonneg (ν n) (r : ℝ))
      (Eventually.of_forall fun n ↦ conc_le_one (ν n) (r : ℝ))
  obtain ⟨r₀, hr₀⟩ : ∃ r₀ : ℕ, seqConc ν / 2 < limsup (fun n ↦ conc (ν n) (r₀ : ℝ)) atTop := by
    have hlt : seqConc ν / 2 < seqConc ν := by linarith
    rwa [seqConc, lt_ciSup_iff hbdd_q] at hlt
  have hfreq : ∃ᶠ n in atTop, seqConc ν / 2 < conc (ν n) (r₀ : ℝ) :=
    Filter.frequently_lt_of_lt_limsup
      (Filter.isCoboundedUnder_le_of_le atTop fun n ↦ conc_nonneg (ν n) (r₀ : ℝ)) hr₀
  have hex_next : ∀ N : ℕ, ∃ m ≥ N, seqConc ν / 2 < conc (ν m) (r₀ : ℝ) := fun N ↦
    Filter.frequently_atTop.mp hfreq N
  let ψ₁ : ℕ → ℕ := Nat.rec (Classical.choose (hex_next 0))
    (fun _ prev ↦ Classical.choose (hex_next (prev + 1)))
  have hψ₁_mono : StrictMono ψ₁ := strictMono_nat_of_lt_succ fun n ↦
    Nat.lt_of_succ_le (Classical.choose_spec (hex_next (ψ₁ n + 1))).1
  have hψ₁_gt : ∀ n, seqConc ν / 2 < conc (ν (ψ₁ n)) (r₀ : ℝ) := fun n ↦ by
    cases n with
    | zero => exact (Classical.choose_spec (hex_next 0)).2
    | succ n => exact (Classical.choose_spec (hex_next (ψ₁ n + 1))).2
  have hx_ex : ∀ n : ℕ,
      ∃ x : E, seqConc ν / 2 < ((ν (ψ₁ n)).1 (Metric.closedBall x (r₀ : ℝ))).toReal :=
    fun n ↦ (lt_ciSup_iff ⟨1, by
      rintro _ ⟨z, rfl⟩
      exact (ENNReal.toReal_mono (measure_ne_top _ _)
        (measure_mono (subset_univ _))).trans (mass_le_one _)⟩).mp (hψ₁_gt n)
  choose x hx using hx_ex
  let ν' : ℕ → SubProbMeasure d := fun n ↦ translateSubProb (-x n) (ν (ψ₁ n))
  have hν'_ball : ∀ n,
      seqConc ν / 2 ≤ ((ν' n).1 (Metric.closedBall (0 : E) (r₀ : ℝ))).toReal := fun n ↦ by
    have hpre : (fun y : E ↦ -x n + y) ⁻¹' Metric.closedBall (0 : E) (r₀ : ℝ) =
        Metric.closedBall (x n) (r₀ : ℝ) := by
      ext y; simp [Metric.mem_closedBall, dist_eq_norm, neg_add_eq_sub]
    rw [translateSubProb_def, translate_def,
      Measure.map_apply (by fun_prop) Metric.isClosed_closedBall.measurableSet, hpre]
    exact (hx n).le
  obtain ⟨αm, τ, _, _, hα_le, hτ_mono, hvague⟩ :=
    MeasureTheory.exists_subseq_vague_tendsto (fun n ↦ (ν' n).1) ENNReal.one_ne_top fun n ↦ (ν' n).2
  let α : SubProbMeasure d := ⟨αm, hα_le⟩
  have hα_ge : seqConc ν / 2 ≤ mass α := by
    obtain ⟨χ0, hχ1, hχ2, _, hχ4⟩ := exists_continuousMap_one_of_isCompact_subset_isOpen
      (isCompact_closedBall (0 : E) (r₀ : ℝ)) isOpen_univ (subset_univ _)
    let χ : C_c(E, ℝ) := ⟨χ0, hasCompactSupport_def.mpr hχ2⟩
    have hle : ∀ n, seqConc ν / 2 ≤ ∫ y, χ y ∂(ν' (τ n)).1 := fun n ↦ by
      calc seqConc ν / 2 ≤ ((ν' (τ n)).1 (Metric.closedBall (0 : E) (r₀ : ℝ))).toReal :=
            hν'_ball (τ n)
        _ = ∫ y, (Metric.closedBall (0 : E) (r₀ : ℝ)).indicator (1 : E → ℝ) y ∂(ν' (τ n)).1 :=
            (integral_indicator_one Metric.isClosed_closedBall.measurableSet).symm
        _ ≤ ∫ y, χ y ∂(ν' (τ n)).1 := integral_mono
            ((integrable_const 1).indicator Metric.isClosed_closedBall.measurableSet) χ.integrable
            fun y ↦ by by_cases hy : y ∈ Metric.closedBall (0 : E) (r₀ : ℝ)
                       · rw [Set.indicator_of_mem hy, Pi.one_apply]; exact (hχ1 hy).ge
                       · rw [Set.indicator_of_notMem hy]; exact (hχ4 y).1
    have hlim : seqConc ν / 2 ≤ ∫ y, χ y ∂α.1 := ge_of_tendsto' (hvague χ) hle
    have htop : ∫ y, χ y ∂α.1 ≤ mass α := by
      simpa [Measure.real, mass_def] using
        integral_mono χ.integrable (integrable_const 1) fun y ↦ (hχ4 y).2
    exact hlim.trans htop
  have hα_pos : 0 < mass α := by linarith
  choose χm hχm1 hχm2 hχm3 hχm4 using fun m : ℕ ↦
    exists_continuousMap_one_of_isCompact_subset_isOpen
      (isCompact_closedBall (0 : E) ((m + 1 : ℕ) : ℝ)) Metric.isOpen_ball
      (Metric.closedBall_subset_ball (by
        push_cast; linarith : ((m + 1 : ℕ) : ℝ) < ((m + 2 : ℕ) : ℝ)))
  let χc : ℕ → C_c(E, ℝ) := fun m ↦ ⟨χm m, hasCompactSupport_def.mpr (hχm2 m)⟩
  have hex_N : ∀ m : ℕ, ∃ N : ℕ, ∀ n ≥ N,
      (α.1 (Metric.closedBall (0 : E) ((m + 1 : ℕ) : ℝ))).toReal - 1 / ((m : ℝ) + 1) <
        ((ν' (τ n)).1 (Metric.closedBall (0 : E) ((m + 2 : ℕ) : ℝ))).toReal ∧
      ((ν' (τ n)).1 (Metric.closedBall (0 : E) ((3 * (m + 2) : ℕ) : ℝ))).toReal <
        mass α + 1 / ((m : ℝ) + 1) := by
    intro m
    obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp (hvague (χc m)) (1 / ((m : ℝ) + 1)) (by positivity)
    obtain ⟨N₂, hN₂⟩ :=
      Metric.tendsto_atTop.mp (hvague (χc (3 * (m + 2)))) (1 / ((m : ℝ) + 1)) (by positivity)
    refine ⟨max N₁ N₂, fun n hn ↦ ⟨?_, ?_⟩⟩
    · have h1 :=
        (abs_lt.mp (by simpa only [Real.dist_eq] using hN₁ n ((le_max_left _ _).trans hn))).1
      have hα_le_int :
          (α.1 (Metric.closedBall (0 : E) ((m + 1 : ℕ) : ℝ))).toReal ≤ ∫ y, χc m y ∂αm := by
        change (αm (Metric.closedBall (0 : E) ((m + 1 : ℕ) : ℝ))).toReal ≤ ∫ y, χc m y ∂αm
        rw [← Measure.real, ← integral_indicator_one Metric.isClosed_closedBall.measurableSet]
        exact integral_mono
          ((integrable_const 1).indicator Metric.isClosed_closedBall.measurableSet)
          (χc m).integrable fun y ↦ by
            by_cases hy : y ∈ Metric.closedBall (0 : E) ((m + 1 : ℕ) : ℝ)
            · rw [Set.indicator_of_mem hy, Pi.one_apply]; exact (hχm1 m hy).ge
            · rw [Set.indicator_of_notMem hy]; exact (hχm4 m y).1
      have hint_le : ∫ y, χc m y ∂(ν' (τ n)).1 ≤
          ((ν' (τ n)).1 (Metric.closedBall (0 : E) ((m + 2 : ℕ) : ℝ))).toReal := by
        rw [← Measure.real, ← integral_indicator_one Metric.isClosed_closedBall.measurableSet]
        exact integral_mono (χc m).integrable
          ((integrable_const 1).indicator Metric.isClosed_closedBall.measurableSet) fun y ↦ by
            by_cases hy : y ∈ tsupport (χm m : E → ℝ)
            · rw [Set.indicator_of_mem (Metric.ball_subset_closedBall (hχm3 m hy))]
              exact (hχm4 m y).2
            · change (χm m : E → ℝ) y ≤ _; rw [image_eq_zero_of_notMem_tsupport hy]
              exact Set.indicator_nonneg (fun _ _ ↦ zero_le_one) y
      linarith
    · have h2 :=
        (abs_lt.mp (by simpa only [Real.dist_eq] using hN₂ n ((le_max_right _ _).trans hn))).2
      have hle_int : ((ν' (τ n)).1 (Metric.closedBall (0 : E) ((3 * (m + 2) : ℕ) : ℝ))).toReal ≤
          ∫ y, χc (3 * (m + 2)) y ∂(ν' (τ n)).1 := by
        rw [← Measure.real, ← integral_indicator_one Metric.isClosed_closedBall.measurableSet]
        exact integral_mono
          ((integrable_const 1).indicator Metric.isClosed_closedBall.measurableSet)
          (χc (3 * (m + 2))).integrable fun y ↦ by
            by_cases hy : y ∈ Metric.closedBall (0 : E) ((3 * (m + 2) : ℕ) : ℝ)
            · have hy' : y ∈ Metric.closedBall (0 : E) ((3 * (m + 2) + 1 : ℕ) : ℝ) :=
                Metric.closedBall_subset_closedBall (by push_cast; linarith) hy
              rw [Set.indicator_of_mem hy, Pi.one_apply]; exact (hχm1 (3 * (m + 2)) hy').ge
            · rw [Set.indicator_of_notMem hy]; exact (hχm4 (3 * (m + 2)) y).1
      have hint_le : ∫ y, χc (3 * (m + 2)) y ∂αm ≤ mass α := by
        simpa [Measure.real, mass_def] using
          integral_mono (χc (3 * (m + 2))).integrable (integrable_const 1) fun y ↦ (hχm4 _ y).2
      linarith
  choose N_seq hN_seq using hex_N
  let γ : ℕ → ℕ := Nat.rec (N_seq 0) (fun m prev ↦ max (prev + 1) (N_seq (m + 1)))
  have hγ_mono : StrictMono γ :=
    strictMono_nat_of_lt_succ fun m ↦ Nat.lt_of_succ_le (le_max_left _ _)
  have hγ_ge : ∀ m, N_seq m ≤ γ m := fun m ↦ by
    cases m with
    | zero => exact le_rfl
    | succ m => exact le_max_right _ _
  let μm : ℕ → SubProbMeasure d := fun m ↦ ν' (τ (γ m))
  let B₁ : ℕ → Set E := fun m ↦ Metric.closedBall (0 : E) ((m + 2 : ℕ) : ℝ)
  let B₂ : ℕ → Set E := fun m ↦ Metric.closedBall (0 : E) ((3 * (m + 2) : ℕ) : ℝ)
  let ρ : ℕ → SubProbMeasure d := fun m ↦
    ⟨(μm m).1.restrict (B₁ m), (Measure.restrict_le_self _).trans (μm m).2⟩
  let δm : ℕ → SubProbMeasure d := fun m ↦
    ⟨(μm m).1.restrict (B₂ m \ B₁ m), (Measure.restrict_le_self _).trans (μm m).2⟩
  let σ : ℕ → SubProbMeasure d := fun m ↦
    ⟨(μm m).1.restrict (B₂ m)ᶜ, (Measure.restrict_le_self _).trans (μm m).2⟩
  have hB_sub : ∀ m, B₁ m ⊆ B₂ m := fun m ↦
    Metric.closedBall_subset_closedBall (by push_cast; linarith)
  have hdecomp : ∀ m, (μm m).1 = (ρ m).1 + (δm m).1 + (σ m).1 := fun m ↦ by
    have h1 : (μm m).1.restrict (B₁ m) + (μm m).1.restrict (B₂ m \ B₁ m) =
        (μm m).1.restrict (B₂ m) := by
      rw [← Measure.restrict_union disjoint_sdiff_self_right
        (Metric.isClosed_closedBall.measurableSet.diff Metric.isClosed_closedBall.measurableSet),
        Set.union_sdiff_cancel (hB_sub m)]
    change (μm m).1 =
      (μm m).1.restrict (B₁ m) + (μm m).1.restrict (B₂ m \ B₁ m) + (μm m).1.restrict (B₂ m)ᶜ
    rw [h1, Measure.restrict_add_restrict_compl Metric.isClosed_closedBall.measurableSet]
  have hα_balls : Tendsto (fun m : ℕ ↦ (α.1 (Metric.closedBall (0 : E) ((m + 1 : ℕ) : ℝ))).toReal)
      atTop (𝓝 (mass α)) := by
    have hU := tendsto_measure_iUnion_atTop (μ := α.1)
      (s := fun m : ℕ ↦ Metric.closedBall (0 : E) ((m + 1 : ℕ) : ℝ))
      (fun a b hab ↦
        Metric.closedBall_subset_closedBall (by exact_mod_cast Nat.add_le_add_right hab 1))
    have huniv : (⋃ m : ℕ, Metric.closedBall (0 : E) ((m + 1 : ℕ) : ℝ)) = Set.univ := by
      ext y; simp only [mem_iUnion, Metric.mem_closedBall, dist_zero_right, mem_univ, iff_true]
      obtain ⟨m, hm⟩ := exists_nat_ge ‖y‖; exact ⟨m, hm.trans (by push_cast; linarith)⟩
    rw [huniv] at hU
    exact (ENNReal.continuousAt_toReal (measure_ne_top _ _)).tendsto.comp hU
  have h1div : Tendsto (fun m : ℕ ↦ (1 : ℝ) / ((m : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hρ_mass : Tendsto (fun m ↦ mass (ρ m)) atTop (𝓝 (mass α)) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le
      (by simpa only [sub_zero] using hα_balls.sub h1div)
      (by simpa only [add_zero] using (tendsto_const_nhds (x := mass α)).add h1div)
      (fun m ↦ by simpa [mass_def, ρ, B₁] using (hN_seq m (γ m) (hγ_ge m)).1.le) (fun m ↦ ?_)
    have hle : mass (ρ m) ≤ ((μm m).1 (B₂ m)).toReal := by
      simpa only [mass_def, ρ, Measure.restrict_apply_univ] using
        ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (hB_sub m))
    have hup : ((μm m).1 (B₂ m)).toReal ≤ mass α + 1 / ((m : ℝ) + 1) :=
      (hN_seq m (γ m) (hγ_ge m)).2.le
    exact hle.trans hup
  have hδ_mass : Tendsto (fun m ↦ mass (δm m)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa only [add_zero, sub_zero, sub_self] using
        ((tendsto_const_nhds (x := mass α)).add h1div).sub (hα_balls.sub h1div))
      (fun m ↦ mass_nonneg (δm m)) (fun m ↦ ?_)
    have hadd : mass (ρ m) + mass (δm m) = ((μm m).1 (B₂ m)).toReal := by
      simp only [mass_def, ρ, δm, Measure.restrict_apply_univ]
      rw [← ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _),
        ← measure_union disjoint_sdiff_self_right
          (Metric.isClosed_closedBall.measurableSet.diff Metric.isClosed_closedBall.measurableSet),
        Set.union_sdiff_cancel (hB_sub m)]
    have hlow :
        (α.1 (Metric.closedBall (0 : E) ((m + 1 : ℕ) : ℝ))).toReal - 1 / ((m : ℝ) + 1) <
          mass (ρ m) := by
      simpa [mass_def, ρ, B₁] using (hN_seq m (γ m) (hγ_ge m)).1
    have hup : ((μm m).1 (B₂ m)).toReal < mass α + 1 / ((m : ℝ) + 1) :=
      (hN_seq m (γ m) (hγ_ge m)).2
    linarith
  have hρ_vague :
      ∀ g : C_c(E, ℝ), Tendsto (fun m ↦ ∫ y, g y ∂(ρ m).1) atTop (𝓝 (∫ y, g y ∂α.1)) := by
    intro g
    obtain ⟨R, hR⟩ := g.hasCompactSupport.isBounded.subset_closedBall (0 : E)
    obtain ⟨M₀, hM₀⟩ := exists_nat_ge R
    refine ((hvague g).comp hγ_mono.tendsto_atTop).congr' ?_
    filter_upwards [Filter.eventually_ge_atTop M₀] with m hm
    have hsub : tsupport (g : E → ℝ) ⊆ B₁ m := hR.trans
      (Metric.closedBall_subset_closedBall (hM₀.trans (by exact_mod_cast (by omega : M₀ ≤ m + 2))))
    symm; change ∫ y, g y ∂(μm m).1.restrict (B₁ m) = ∫ y, g y ∂(μm m).1
    rw [← integral_indicator Metric.isClosed_closedBall.measurableSet]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    by_cases hy : y ∈ B₁ m
    · rw [Set.indicator_of_mem hy]
    · rw [Set.indicator_of_notMem hy, image_eq_zero_of_notMem_tsupport fun h ↦ hy (hsub h)]
  refine ⟨ψ₁ ∘ τ ∘ γ, α, σ, hψ₁_mono.comp (hτ_mono.comp hγ_mono), by linarith, ?_, fun k hk f ↦ ?_⟩
  · have heq : ∀ m, mass (ν (ψ₁ (τ (γ m)))) - mass (σ m) = mass (ρ m) + mass (δm m) := fun m ↦ by
      have hm1 : mass (ν (ψ₁ (τ (γ m)))) = mass (μm m) := (mass_translateSubProb _ _).symm
      rw [hm1, mass_def, hdecomp m]
      simp only [add_apply, mass_def]
      rw [ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _, measure_ne_top _ _⟩)
        (measure_ne_top _ _), ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
      ring
    simp_rw [Function.comp_apply, heq]
    simpa using hρ_mass.add hδ_mass
  · have hρ_eval := tendsto_evalSubProb_of_vague_and_mass hα_pos hρ_vague hρ_mass f
    suffices hcross :
        Tendsto (fun m ↦ evalSubProb f (μm m) - evalSubProb f (ρ m) - evalSubProb f (σ m))
          atTop (𝓝 0) by
      have htot := hcross.add hρ_eval
      simp only [zero_add] at htot
      refine htot.congr fun m ↦ ?_
      have hev : evalSubProb f (ν (ψ₁ (τ (γ m)))) = evalSubProb f (μm m) :=
        (evalSubProb_translateSubProb f _ _).symm
      simp only [Function.comp_apply]; rw [hev]; ring
    rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨Rf, _, hRf⟩ := f.exists_radius_abs_lt hk (half_pos hε)
    obtain ⟨M₁, hM₁⟩ := exists_nat_ge Rf
    have hδ_ev :=
      Metric.tendsto_atTop.mp hδ_mass (ε / (2 * ((3 ^ k : ℕ) : ℝ) * (f.supNorm + 1))) (by
        have h3 : (0 : ℝ) < (3 ^ k : ℕ) := by positivity
        have hf : 0 < f.supNorm + 1 := by linarith [f.supNorm_nonneg]
        positivity)
    obtain ⟨M₂, hM₂⟩ := hδ_ev
    refine ⟨max M₁ M₂, fun m hm ↦ ?_⟩
    classical
    let pieces : Fin 3 → Measure E := ![(ρ m).1, (δm m).1, (σ m).1]
    have : ∀ a, IsFiniteMeasure (pieces a) := fun a ↦ by
      fin_cases a <;> dsimp [pieces] <;> infer_instance
    have hsum_p : ∑ a : Fin 3, pieces a = (μm m).1 := by
      simp [pieces, Fin.sum_univ_three, hdecomp m, add_assoc]
    have hint_p : ∀ c : Fin k → Fin 3, Integrable f (Measure.pi fun i ↦ pieces (c i)) := fun c ↦
      Integrable.of_bound f.continuous_toFun.aestronglyMeasurable f.supNorm
        (ae_of_all _ fun x ↦ by rw [Real.norm_eq_abs]; exact f.abs_apply_le_supNorm x)
    have hexpand : evalSubProb f (μm m) - evalSubProb f (ρ m) - evalSubProb f (σ m) =
        ∑ c ∈ (Finset.univ.erase (fun _ : Fin k ↦ (0 : Fin 3))).erase (fun _ : Fin k ↦ (2 : Fin 3)),
          ∫ x, f x ∂(Measure.pi fun i ↦ pieces (c i)) := by
      have hpi : (Measure.pi fun _ : Fin k ↦ (μm m).1) =
          ∑ c : Fin k → Fin 3, Measure.pi fun i ↦ pieces (c i) := by rw [← hsum_p, measure_pi_sum]
      rw [evalSubProb_def, evalSubProb_def, evalSubProb_def, hpi,
        (integral_finset_sum_measure _ _ _ fun c _ ↦ hint_p c).2]
      let c0 : Fin k → Fin 3 := fun _ ↦ 0; let c2 : Fin k → Fin 3 := fun _ ↦ 2
      have hne02 : c2 ≠ c0 := fun h ↦ by
        have := congrFun h ⟨0, by omega⟩; simp [c0, c2] at this
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ c0),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne02, Finset.mem_univ c2⟩)]
      simp [c0, c2, pieces]
    rw [Real.dist_eq, sub_zero, hexpand]
    let rem := (Finset.univ.erase (fun _ : Fin k ↦ (0 : Fin 3))).erase (fun _ : Fin k ↦ (2 : Fin 3))
    let S_ann := rem.filter fun c ↦ ∃ i, c i = 1
    let S_mix := rem.filter fun c ↦ ¬ ∃ i, c i = 1
    rw [← Finset.sum_filter_add_sum_filter_not rem (fun c ↦ ∃ i, c i = 1)]
    have h_ann : |∑ c ∈ S_ann, ∫ x, f x ∂(Measure.pi fun i ↦ pieces (c i))| < ε / 2 := by
      have hδ_lt : mass (δm m) < ε / (2 * ((3 ^ k : ℕ) : ℝ) * (f.supNorm + 1)) := by
        have h1 := hM₂ m ((le_max_right _ _).trans hm)
        rwa [Real.dist_eq, sub_zero, abs_of_nonneg (mass_nonneg (δm m))] at h1
      calc |∑ c ∈ S_ann, ∫ x, f x ∂(Measure.pi fun i ↦ pieces (c i))|
          ≤ ∑ c ∈ S_ann, |∫ x, f x ∂(Measure.pi fun i ↦ pieces (c i))| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _c ∈ S_ann, f.supNorm * mass (δm m) := Finset.sum_le_sum fun c hc ↦ by
            obtain ⟨i₀, hi₀⟩ := (Finset.mem_filter.mp hc).2
            rw [← Real.norm_eq_abs]
            have hb := norm_integral_le_of_norm_le_const (μ := Measure.pi fun i ↦ pieces (c i))
              (C := f.supNorm)
              (ae_of_all _ fun x ↦ by rw [Real.norm_eq_abs]; exact f.abs_apply_le_supNorm x)
            rw [Measure.real, ← Set.pi_univ (Set.univ : Set (Fin k)), Measure.pi_pi,
              ENNReal.toReal_prod] at hb
            have hprod_le : ∏ i : Fin k, (pieces (c i) Set.univ).toReal ≤ mass (δm m) := by
              have h1 : ∀ i, (pieces (c i) Set.univ).toReal ≤ 1 := fun i ↦ by
                have hci := Fin.isLt (c i)
                interval_cases hcv : (c i).1
                · simp [pieces, show c i = 0 from Fin.ext hcv, ← mass_def, mass_le_one]
                · simp [pieces, show c i = 1 from Fin.ext hcv, ← mass_def, mass_le_one]
                · simp [pieces, show c i = 2 from Fin.ext hcv, ← mass_def, mass_le_one]
              rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i₀)]
              calc (pieces (c i₀) Set.univ).toReal * _ ≤ mass (δm m) * 1 := by
                    have hle1 : ∏ i ∈ Finset.univ.erase i₀, (pieces (c i) Set.univ).toReal ≤ 1 :=
                      Finset.prod_le_one₀ (fun _ _ ↦ ENNReal.toReal_nonneg) (fun i _ ↦ h1 i)
                    rw [hi₀]; exact mul_le_mul_of_nonneg_left hle1 ENNReal.toReal_nonneg
                _ = mass (δm m) := mul_one _
            exact hb.trans (mul_le_mul_of_nonneg_left hprod_le f.supNorm_nonneg)
        _ = (S_ann.card : ℝ) * (f.supNorm * mass (δm m)) := by simp
        _ ≤ ((3 ^ k : ℕ) : ℝ) * ((f.supNorm + 1) * mass (δm m)) := by
            have hcard : S_ann.card ≤ 3 ^ k := by
              have := Finset.card_le_univ S_ann
              simpa [Fintype.card_fun, Fintype.card_fin] using this
            exact mul_le_mul (by exact_mod_cast hcard)
              (mul_le_mul_of_nonneg_right (by linarith) (mass_nonneg _))
              (mul_nonneg f.supNorm_nonneg (mass_nonneg _)) (by positivity)
        _ < ((3 ^ k : ℕ) : ℝ) *
            ((f.supNorm + 1) * (ε / (2 * ((3 ^ k : ℕ) : ℝ) * (f.supNorm + 1)))) :=
            mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left hδ_lt (by linarith [f.supNorm_nonneg]))
              (by positivity)
        _ = ε / 2 := by
            have h3ne : ((3 ^ k : ℕ) : ℝ) ≠ 0 := by positivity
            have hfsne : f.supNorm + 1 ≠ 0 := by linarith [f.supNorm_nonneg]
            field_simp
    have h_mix : |∑ c ∈ S_mix, ∫ x, f x ∂(Measure.pi fun i ↦ pieces (c i))| ≤ ε / 2 := by
      have hterm_m : ∀ c ∈ S_mix, |∫ x, f x ∂(Measure.pi fun i ↦ pieces (c i))| ≤
          (ε / 2) * ∏ i : Fin k, (pieces (c i)).real Set.univ := fun c hc ↦ by
        obtain ⟨hc_rem, hno1⟩ := Finset.mem_filter.mp hc
        push Not at hno1
        have hhas0 : ∃ i₀, c i₀ = 0 := by
          by_contra h0; push Not at h0
          have hc2 : c = fun _ ↦ 2 := funext fun i ↦ by
            have := h0 i; have := hno1 i; omega
          exact (Finset.mem_erase.mp hc_rem).1 hc2
        have hhas2 : ∃ i₂, c i₂ = 2 := by
          by_contra h2; push Not at h2
          have hc0 : c = fun _ ↦ 0 := funext fun i ↦ by
            have := h2 i; have := hno1 i; omega
          exact (Finset.mem_erase.mp (Finset.mem_erase.mp hc_rem).2).1 hc0
        obtain ⟨i₀, hi₀⟩ := hhas0; obtain ⟨i₂, hi₂⟩ := hhas2
        let box : Set (Fin k → E) := Set.univ.pi fun i ↦
          if c i = 0 then B₁ m else if c i = 2 then (B₂ m)ᶜ else Set.univ
        have hbox0 : (Measure.pi fun i ↦ pieces (c i)) boxᶜ = 0 := by
          have hsub : boxᶜ ⊆ ⋃ i : Fin k, (fun x : Fin k → E ↦ x i) ⁻¹'
              (if c i = 0 then B₁ m else if c i = 2 then (B₂ m)ᶜ else Set.univ)ᶜ := by
            intro x hx; simp only [box, mem_compl_iff, mem_univ_pi, not_forall] at hx
            obtain ⟨i, hi⟩ := hx; exact mem_iUnion.mpr ⟨i, hi⟩
          refine measure_mono_null hsub (measure_iUnion_null fun i ↦ ?_)
          have hm_set : MeasurableSet
              (if c i = 0 then B₁ m else if c i = 2 then (B₂ m)ᶜ else Set.univ)ᶜ := by
            split_ifs
            · exact Metric.isClosed_closedBall.measurableSet.compl
            · exact Metric.isClosed_closedBall.measurableSet.compl.compl
            · exact MeasurableSet.univ.compl
          rw [show (Measure.pi fun j ↦ pieces (c j)) ((fun x : Fin k → E ↦ x i) ⁻¹' _) =
              ((Measure.pi fun j ↦ pieces (c j)).map (fun x ↦ x i)) _ from
              (Measure.map_apply (measurable_pi_apply i) hm_set).symm,
            Measure.pi_map_eval, smul_apply]
          have h0 : pieces (c i)
              (if c i = 0 then B₁ m else if c i = 2 then (B₂ m)ᶜ else Set.univ)ᶜ = 0 := by
            have hci := Fin.isLt (c i)
            interval_cases hcv : (c i).1
            · rw [show c i = 0 from Fin.ext hcv]; dsimp only [pieces, ρ]; simp only [↓reduceIte]
              change ((μm m).1.restrict (B₁ m)) (B₁ m)ᶜ = 0
              rw [Measure.restrict_apply Metric.isClosed_closedBall.measurableSet.compl,
                Set.compl_inter_self, measure_empty]
            · exact (hno1 i (Fin.ext hcv)).elim
            · rw [show c i = 2 from Fin.ext hcv]; dsimp only [pieces, σ]
              simp only [Fin.reduceEq, ↓reduceIte, compl_compl]
              change ((μm m).1.restrict (B₂ m)ᶜ) (B₂ m) = 0
              rw [Measure.restrict_apply Metric.isClosed_closedBall.measurableSet,
                Set.inter_compl_self, measure_empty]
          rw [h0, smul_zero]
        have hae : ∀ᵐ x ∂(Measure.pi fun i ↦ pieces (c i)), |f x| ≤ ε / 2 := by
          filter_upwards [compl_mem_ae_iff.mpr hbox0] with x hx
          have hx' : x ∈ box := not_not.mp hx
          have h0 : ‖x i₀‖ ≤ ((m + 2 : ℕ) : ℝ) := by
            have hmem := hx' i₀ (mem_univ _)
            simpa [hi₀, B₁, Metric.mem_closedBall, dist_zero_right] using hmem
          have h2 : ((3 * (m + 2) : ℕ) : ℝ) < ‖x i₂‖ := by
            have hmem := hx' i₂ (mem_univ _)
            simpa [hi₂, B₂, Metric.mem_closedBall, dist_zero_right] using hmem
          have hdist : Rf < ‖x i₂ - x i₀‖ := by
            have htri : ‖x i₂‖ - ‖x i₀‖ ≤ ‖x i₂ - x i₀‖ := by
              have := norm_add_le (x i₂ - x i₀) (x i₀)
              rw [sub_add_cancel] at this; linarith
            have hm1 : Rf ≤ (m : ℝ) := hM₁.trans (by exact_mod_cast (le_max_left _ _).trans hm)
            push_cast at h0 h2; linarith
          exact (hRf x ⟨i₂, i₀, hdist⟩).le
        rw [← Real.norm_eq_abs]
        have hb := norm_integral_le_of_norm_le_const (μ := Measure.pi fun i ↦ pieces (c i))
          (C := ε / 2) (hae.mono fun x hx ↦ by rwa [Real.norm_eq_abs])
        rwa [Measure.real, ← Set.pi_univ (Set.univ : Set (Fin k)), Measure.pi_pi,
          ENNReal.toReal_prod] at hb
      calc |∑ c ∈ S_mix, ∫ x, f x ∂(Measure.pi fun i ↦ pieces (c i))|
          ≤ ∑ c ∈ S_mix, |∫ x, f x ∂(Measure.pi fun i ↦ pieces (c i))| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ c ∈ S_mix, (ε / 2) * ∏ i : Fin k, (pieces (c i)).real Set.univ :=
            Finset.sum_le_sum hterm_m
        _ ≤ ∑ c : Fin k → Fin 3, (ε / 2) * ∏ i : Fin k, (pieces (c i)).real Set.univ :=
            Finset.sum_le_univ_sum_of_nonneg fun _ ↦
              mul_nonneg (by positivity) (Finset.prod_nonneg fun _ _ ↦ ENNReal.toReal_nonneg)
        _ = (ε / 2) * (∑ a : Fin 3, (pieces a).real Set.univ) ^ k := by
            rw [← Finset.mul_sum, Fintype.sum_pow]
        _ ≤ ε / 2 := by
            have hs : ∑ a : Fin 3, (pieces a).real Set.univ ≤ 1 := by
              simp only [Measure.real]
              rw [← ENNReal.toReal_sum fun a _ ↦ measure_ne_top _ _, ← measure_finset_sum_apply,
                hsum_p, ← mass_def]
              exact mass_le_one _
            have hnn : 0 ≤ ∑ a : Fin 3, (pieces a).real Set.univ :=
              Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg
            calc _ ≤ (ε / 2) * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ hnn hs) (by positivity)
              _ = ε / 2 := mul_one _
    linarith [abs_add_le (∑ c ∈ S_ann, ∫ x, f x ∂(Measure.pi fun i ↦ pieces (c i)))
      (∑ c ∈ S_mix, ∫ x, f x ∂(Measure.pi fun i ↦ pieces (c i)))]

/-- Subsequential concentration-compactness for sequences of Borel sub-probability measures on
`EuclideanSpace ℝ (Fin d)`. -/
lemma exists_subseq_tendsto_of_subProb (μ : ℕ → SubProbMeasure d) :
    ∃ (φ : ℕ → ℕ) (η : EuclideanOrbitComp d), StrictMono φ ∧
      ∀ (k : ℕ), 2 ≤ k → ∀ (f : EuclidDiagC0 d k),
        Tendsto (fun n ↦ evalSubProb f (μ (φ n))) atTop (𝓝 (evalEuclidComp f η)) := by
  classical
  let nextStep (ν : ℕ → SubProbMeasure d) :=
    let h := exists_extract_step ν
    (Classical.choose h, Classical.choose (Classical.choose_spec h),
      Classical.choose (Classical.choose_spec (Classical.choose_spec h)))
  let state : ℕ → (ℕ → ℕ) × (ℕ → SubProbMeasure d) := Nat.rec (id, μ) fun _ prev ↦
    let step := nextStep prev.2
    (prev.1 ∘ step.1, step.2.2)
  let φ_j : ℕ → ℕ → ℕ := fun j ↦ (state j).1
  let σ_j : ℕ → ℕ → SubProbMeasure d := fun j ↦ (state j).2
  let α : ℕ → SubProbMeasure d := fun j ↦ (nextStep (σ_j j)).2.1
  have hstep_spec : ∀ j, StrictMono (nextStep (σ_j j)).1 ∧ seqConc (σ_j j) ≤ 2 * mass (α j) ∧
      Tendsto (fun n ↦ mass (σ_j j ((nextStep (σ_j j)).1 n)) - mass (σ_j (j + 1) n))
        atTop (𝓝 (mass (α j))) ∧
      ∀ (k : ℕ), 2 ≤ k → ∀ (f : EuclidDiagC0 d k),
        Tendsto (fun n ↦ evalSubProb f (σ_j j ((nextStep (σ_j j)).1 n)) -
            evalSubProb f (σ_j (j + 1) n))
          atTop (𝓝 (evalSubProb f (α j))) := fun j ↦
    Classical.choose_spec (Classical.choose_spec
      (Classical.choose_spec (exists_extract_step (σ_j j))))
  have hφ_mono : ∀ j, StrictMono (φ_j j) := fun j ↦ by
    induction j with
    | zero => exact strictMono_id
    | succ j ih => exact ih.comp (hstep_spec j).1
  have hsub : ∀ j m, j ≤ m → ∃ ρ : ℕ → ℕ, StrictMono ρ ∧ φ_j m = φ_j j ∘ ρ := by
    intro j m hjm; induction hjm with
    | refl => exact ⟨id, strictMono_id, rfl⟩
    | @step m _ ih =>
      obtain ⟨ρ, hρm, hρe⟩ := ih
      exact ⟨ρ ∘ (nextStep (σ_j m)).1, hρm.comp (hstep_spec m).1, by
        change φ_j m ∘ (nextStep (σ_j m)).1 = _; rw [hρe]; rfl⟩
  have hmass_inv : ∀ j, Tendsto (fun n ↦ mass (μ (φ_j j n)) - mass (σ_j j n)) atTop
      (𝓝 (∑ i ∈ Finset.range j, mass (α i))) := by
    intro j; induction j with
    | zero =>
      simpa only [Finset.range_zero, Finset.sum_empty] using
        (tendsto_const_nhds (x := (0 : ℝ))).congr fun n ↦ by
          change 0 = mass (μ n) - mass (μ n); ring
    | succ j ih =>
      rw [Finset.sum_range_succ]
      refine ((ih.comp (hstep_spec j).1.tendsto_atTop).add (hstep_spec j).2.2.1).congr fun n ↦ ?_
      change mass (μ (φ_j j ((nextStep (σ_j j)).1 n))) - mass (σ_j j ((nextStep (σ_j j)).1 n)) +
        (mass (σ_j j ((nextStep (σ_j j)).1 n)) - mass (σ_j (j + 1) n)) =
        mass (μ (φ_j (j + 1) n)) - mass (σ_j (j + 1) n)
      have hφ_eq : φ_j (j + 1) n = φ_j j ((nextStep (σ_j j)).1 n) := rfl
      rw [hφ_eq]; ring
  have heval_inv : ∀ j (k : ℕ), 2 ≤ k → ∀ (f : EuclidDiagC0 d k),
      Tendsto (fun n ↦ evalSubProb f (μ (φ_j j n)) - evalSubProb f (σ_j j n)) atTop
        (𝓝 (∑ i ∈ Finset.range j, evalSubProb f (α i))) := by
    intro j k hk f; induction j with
    | zero =>
      simpa only [Finset.range_zero, Finset.sum_empty] using
        (tendsto_const_nhds (x := (0 : ℝ))).congr fun n ↦ by
          change 0 = evalSubProb f (μ n) - evalSubProb f (μ n); ring
    | succ j ih =>
      rw [Finset.sum_range_succ]
      refine ((ih.comp (hstep_spec j).1.tendsto_atTop).add
        ((hstep_spec j).2.2.2 k hk f)).congr fun n ↦ ?_
      change evalSubProb f (μ (φ_j j ((nextStep (σ_j j)).1 n))) -
          evalSubProb f (σ_j j ((nextStep (σ_j j)).1 n)) +
        (evalSubProb f (σ_j j ((nextStep (σ_j j)).1 n)) - evalSubProb f (σ_j (j + 1) n)) =
        evalSubProb f (μ (φ_j (j + 1) n)) - evalSubProb f (σ_j (j + 1) n)
      have hφ_eq : φ_j (j + 1) n = φ_j j ((nextStep (σ_j j)).1 n) := rfl
      rw [hφ_eq]; ring
  have hsum_le1 : ∀ j, ∑ i ∈ Finset.range j, mass (α i) ≤ 1 := fun j ↦
    le_of_tendsto' (hmass_inv j) fun n ↦ by
      linarith [mass_le_one (μ (φ_j j n)), mass_nonneg (σ_j j n)]
  have hα_summable : Summable (fun i ↦ mass (α i)) :=
    summable_of_sum_range_le (fun i ↦ mass_nonneg (α i)) hsum_le1
  have hα_tsum_le1 : ∑' i, mass (α i) ≤ 1 :=
    Real.tsum_le_of_sum_range_le (fun i ↦ mass_nonneg (α i)) hsum_le1
  have hq_zero : Tendsto (fun j ↦ seqConc (σ_j j)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using tendsto_const_nhds.mul hα_summable.tendsto_atTop_zero)
      (fun j ↦ seqConc_nonneg (σ_j j)) (fun j ↦ (hstep_spec j).2.1)
  have hfin_fiber : ∀ o : NonzeroSubProbOrbit d,
      { i : ℕ | toSubProbOrbit (α i) = o.1 }.Finite := fun o ↦ by
    refine Set.Finite.subset (s := { i : ℕ | o.mass ≤ mass (α i) }) ?_ fun i hi ↦ ?_
    · simpa only [Filter.eventually_cofinite, not_lt] using
        hα_summable.tendsto_cofinite_zero.eventually (gt_mem_nhds o.mass_pos)
    · change o.mass ≤ mass (α i); rw [← SubProbOrbit.mass_toSubProbOrbit, hi]; rfl
  let mult_η : NonzeroSubProbOrbit d → ℕ := fun o ↦ (hfin_fiber o).toFinset.card
  let P_pos : Set ℕ := { i : ℕ | 0 < mass (α i) }
  let proj : P_pos → NonzeroSubProbOrbit d := fun i ↦ ⟨toSubProbOrbit (α i.1), i.2⟩
  have hfiber_sum : ∀ (G : SubProbMeasure d → ℝ),
      (∀ ν₁ ν₂, toSubProbOrbit ν₁ = toSubProbOrbit ν₂ → G ν₁ = G ν₂) →
      (∀ ν, mass ν = 0 → G ν = 0) → Summable (fun i ↦ G (α i)) →
      Summable (fun o : NonzeroSubProbOrbit d ↦ (mult_η o : ℝ) * G o.rep) ∧
      ∑' o : NonzeroSubProbOrbit d, (mult_η o : ℝ) * G o.rep = ∑' i : ℕ, G (α i) := by
    intro G hG_inv hG_zero hG_sum
    have hsupp : Function.support (fun i : ℕ ↦ G (α i)) ⊆
        Set.range (fun a : P_pos ↦ (a : ℕ)) := by
      intro i hi; rw [Function.mem_support] at hi; rw [Subtype.range_coe]
      exact lt_of_le_of_ne (mass_nonneg _) fun h0 ↦ hi (hG_zero _ h0.symm)
    have hsub_has : HasSum (fun i : P_pos ↦ G (α i.1)) (∑' i : ℕ, G (α i)) := by
      have hinj : Function.Injective (fun a : P_pos ↦ (a : ℕ)) := Subtype.coe_injective
      have hsub_ne : ∀ i : ℕ, i ∉ Set.range (fun a : P_pos ↦ (a : ℕ)) → G (α i) = 0 :=
        fun i hi ↦ not_not.mp fun hne ↦ hi (hsupp hne)
      have hs := (hinj.summable_iff (f := fun i ↦ G (α i)) hsub_ne).mpr hG_sum
      rw [← hinj.tsum_eq hsupp]; exact hs.hasSum
    have hfib := hsub_has.tsum_fiberwise proj
    have hsome : ∀ o : NonzeroSubProbOrbit d,
        ∑' i : proj ⁻¹' {o}, G (α i.1.1) = (mult_η o : ℝ) * G o.rep := fun o ↦ by
      let S_o := (hfin_fiber o).toFinset
      let emb : { j // j ∈ S_o } ↪ proj ⁻¹' {o} :=
        ⟨fun x ↦
          have heq : toSubProbOrbit (α x.1) = o.1 := (hfin_fiber o).mem_toFinset.mp x.2
          have hpos : 0 < mass (α x.1) := by
            rw [← SubProbOrbit.mass_toSubProbOrbit, heq]; exact o.mass_pos
          ⟨⟨x.1, hpos⟩, Subtype.ext heq⟩,
         fun x y h ↦ Subtype.ext (congrArg (fun z : proj ⁻¹' {o} ↦ z.1.1) h)⟩
      rw [tsum_eq_sum (s := S_o.attach.map emb) fun z hz ↦ by
        exfalso; apply hz; refine Finset.mem_map.mpr ⟨⟨z.1.1, ?_⟩, Finset.mem_attach _ _, ?_⟩
        · exact (hfin_fiber o).mem_toFinset.mpr (congrArg Subtype.val z.2)
        · exact Subtype.ext (Subtype.ext rfl)]
      rw [Finset.sum_map, Finset.sum_attach S_o (fun j ↦ G (α j))]
      have hcongr : ∑ j ∈ S_o, G (α j) = ∑ _j ∈ S_o, G o.rep := Finset.sum_congr rfl fun j hj ↦
        hG_inv _ _ (((hfin_fiber o).mem_toFinset.mp hj).trans o.1.toSubProbOrbit_rep.symm)
      rw [hcongr, Finset.sum_const, nsmul_eq_mul]
    simp_rw [hsome] at hfib
    exact ⟨hfib.summable, hfib.tsum_eq⟩
  have hη_mass := hfiber_sum mass (fun _ _ h ↦ by rw [← SubProbOrbit.mass_toSubProbOrbit, h]; rfl)
    (fun _ h ↦ h) hα_summable
  let η : EuclideanOrbitComp d :=
    ⟨mult_η, by simpa using hη_mass.1, by simpa using hη_mass.2.le.trans hα_tsum_le1⟩
  let Φ : ℕ → ℕ := fun n ↦ φ_j n n
  have hΦ_mono : StrictMono Φ := strictMono_nat_of_lt_succ fun n ↦ by
    obtain ⟨ρ, hρm, hρe⟩ := hsub n (n + 1) (Nat.le_succ n)
    change φ_j n n < φ_j (n + 1) (n + 1)
    rw [hρe]; exact hφ_mono n (lt_of_lt_of_le (Nat.lt_succ_self n) (hρm.id_le (n + 1)))
  refine ⟨Φ, η, hΦ_mono, fun k hk f ↦ ?_⟩
  have hf_summable : Summable (fun i ↦ evalSubProb f (α i)) :=
    Summable.of_norm_bounded (hα_summable.mul_left f.supNorm) fun i ↦ by
      rw [Real.norm_eq_abs]
      calc |evalSubProb f (α i)| ≤ f.supNorm * (mass (α i)) ^ k := abs_evalSubProb_le f (α i)
        _ ≤ f.supNorm * mass (α i) := mul_le_mul_of_nonneg_left
            ((pow_le_pow_of_le_one (mass_nonneg _) (mass_le_one _) (by omega)).trans_eq (pow_one _))
            f.supNorm_nonneg
  have hη_eval : evalEuclidComp f η = ∑' i, evalSubProb f (α i) :=
    (hfiber_sum (evalSubProb f) (fun _ _ h ↦ evalSubProb_eq_of_toSubProbOrbit_eq f h)
      (fun ν hν ↦ by
        have h := abs_evalSubProb_le f ν; rw [hν, zero_pow (by omega), mul_zero] at h
        exact abs_nonpos_iff.mp h) hf_summable).2
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨Rf, _, hRf⟩ := f.exists_radius_abs_lt hk (by positivity : 0 < ε / 8)
  obtain ⟨Rnat, hRnat⟩ := exists_nat_ge Rf
  obtain ⟨J₁, hJ₁⟩ := Metric.tendsto_atTop.mp
    hf_summable.hasSum.tendsto_sum_nat (ε / 4) (by positivity)
  obtain ⟨J₂, hJ₂⟩ := Metric.tendsto_atTop.mp hq_zero (ε / (8 * (f.supNorm + 1))) (by
    have hsup : 0 < f.supNorm + 1 := by linarith [f.supNorm_nonneg]
    positivity)
  let j := max J₁ J₂
  have hj_part : |∑ i ∈ Finset.range j, evalSubProb f (α i) - evalEuclidComp f η| < ε / 4 := by
    rw [hη_eval]; simpa [Real.dist_eq] using hJ₁ j (le_max_left _ _)
  have hj_q : seqConc (σ_j j) < ε / (8 * (f.supNorm + 1)) := by
    have h1 := hJ₂ j (le_max_right _ _)
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (seqConc_nonneg _)] at h1
  have hbdd_σ : BddAbove (range fun r : ℕ ↦ limsup (fun m ↦ conc (σ_j j m) (r : ℝ)) atTop) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨r, rfl⟩
    exact limsup_le_of_le
      (Filter.isCoboundedUnder_le_of_le atTop fun m ↦ conc_nonneg _ _)
      (Eventually.of_forall fun m ↦ conc_le_one _ _)
  have hls_lt : limsup (fun m ↦ conc (σ_j j m) (Rnat : ℝ)) atTop < ε / (8 * (f.supNorm + 1)) :=
    lt_of_le_of_lt (le_ciSup hbdd_σ Rnat) hj_q
  obtain ⟨M₁, hM₁⟩ := Filter.eventually_atTop.mp (Filter.eventually_lt_of_limsup_lt hls_lt
    ⟨1, eventually_map.mpr (Eventually.of_forall fun m ↦ conc_le_one _ _)⟩)
  obtain ⟨M₂, hM₂⟩ := Metric.tendsto_atTop.mp (heval_inv j k hk f) (ε / 4) (by positivity)
  refine ⟨max j (max M₁ M₂), fun n hn ↦ ?_⟩
  obtain ⟨ρ, hρm, hρe⟩ := hsub j n ((le_max_left _ _).trans hn)
  have hΦ_eq : Φ n = φ_j j (ρ n) := by change φ_j n n = _; rw [hρe]; rfl
  have hρ_ge : max M₁ M₂ ≤ ρ n := ((le_max_right _ _).trans hn).trans (hρm.id_le n)
  have h1 : |evalSubProb f (μ (φ_j j (ρ n))) - evalSubProb f (σ_j j (ρ n)) -
      ∑ i ∈ Finset.range j, evalSubProb f (α i)| < ε / 4 := by
    simpa only [Real.dist_eq] using hM₂ (ρ n) ((le_max_right _ _).trans hρ_ge)
  have h2 : |evalSubProb f (σ_j j (ρ n))| < ε / 2 := by
    have hdust := abs_evalSubProb_le_of_conc hk f (σ_j j (ρ n)) (by positivity : 0 < ε / 8)
      (fun x ⟨i₁, i₂, hi⟩ ↦ hRf x ⟨i₁, i₂, hRnat.trans_lt hi⟩)
    have hc_lt := hM₁ (ρ n) ((le_max_left _ _).trans hρ_ge)
    have hne : f.supNorm + 1 ≠ 0 := by linarith [f.supNorm_nonneg]
    have hmul : f.supNorm * conc (σ_j j (ρ n)) (Rnat : ℝ) < ε / 8 := by
      calc f.supNorm * conc (σ_j j (ρ n)) (Rnat : ℝ)
          ≤ (f.supNorm + 1) * conc (σ_j j (ρ n)) (Rnat : ℝ) :=
            mul_le_mul_of_nonneg_right (by linarith) (conc_nonneg _ _)
        _ < (f.supNorm + 1) * (ε / (8 * (f.supNorm + 1))) :=
            mul_lt_mul_of_pos_left hc_lt (by linarith [f.supNorm_nonneg])
        _ = ε / 8 := by field_simp
    linarith
  rw [Real.dist_eq, hΦ_eq]
  rw [show evalSubProb f (μ (φ_j j (ρ n))) - evalEuclidComp f η =
      (evalSubProb f (μ (φ_j j (ρ n))) - evalSubProb f (σ_j j (ρ n)) -
        ∑ i ∈ Finset.range j, evalSubProb f (α i)) +
      (∑ i ∈ Finset.range j, evalSubProb f (α i) - evalEuclidComp f η) +
      evalSubProb f (σ_j j (ρ n)) by ring]
  linarith [abs_add_le (evalSubProb f (μ (φ_j j (ρ n))) - evalSubProb f (σ_j j (ρ n)) -
      ∑ i ∈ Finset.range j, evalSubProb f (α i) +
      (∑ i ∈ Finset.range j, evalSubProb f (α i) - evalEuclidComp f η))
      (evalSubProb f (σ_j j (ρ n))),
    abs_add_le (evalSubProb f (μ (φ_j j (ρ n))) - evalSubProb f (σ_j j (ρ n)) -
      ∑ i ∈ Finset.range j, evalSubProb f (α i))
      (∑ i ∈ Finset.range j, evalSubProb f (α i) - evalEuclidComp f η)]

end ConcentrationCompactness

end EuclideanOrbitComp

end MeasureTheory
