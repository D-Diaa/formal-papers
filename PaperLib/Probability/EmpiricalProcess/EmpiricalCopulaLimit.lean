module

public import PaperLib.Probability.EmpiricalProcess.EmpiricalCopula

import PaperLib.Probability.FunctionalLimit.PathConvergence
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-!
# Weak Convergence of the Multivariate Empirical Copula Process (Tsukahara 2005)

This module completes the empirical copula weak convergence pipeline from
`PaperLib.Probability.EmpiricalProcess.EmpiricalCopula` by assembling the weak convergence
in $\ell^\infty([0,1]^d)$ of the empirical copula process
$\sqrt{k_n}(\mathsf{C}_{k_n} - C)$ to the limiting Gaussian copula process
$\mathbb{G}_C(u) = \mathbb{B}_C(u) - \sum_{i=1}^d D_i C(u)\,\mathbb{B}_C(u^{(i)})$
under continuous first partial derivatives of $C$:

1. **Deterministic linearization bound**: combines the coordinate-telescoping MVT bound
   `abs_sub_linear_le_of_hasContinuousPartialDerivs` with `cubeEmpiricalCdf` at the empirical
   quantile vector `empQuantileVec`, controlling the supremum distance between the empirical
   copula process and the projected uniform empirical process `empCopulaProjOpLInf D`.
2. **Tsukahara's weak convergence theorem
   (`ProbabilityTheory.tendstoWeaklyLInf_empiricalCopulaProcess`)**:
   combines `tendstoWeaklyLInf_cubeEmpiricalProcess`, Vervaat's lemma
   `tendsto_measureReal_sup_abs_empQuantile_add`, continuous mapping
   `TendstoWeaklyLInf.continuous_map_comp`, and asymptotically negligible perturbation
   `TendstoWeaklyLInf.of_dist_le_measurable`.
3. **Non-vacuity witness
   (`ProbabilityTheory.exists_tendstoWeaklyLInf_empiricalCopulaProcess_indep`)**:
   instantiates the theorem under the `d`-dimensional independence copula
   `MultivariateCopula.indep d` (`1 ≤ d`).
-/

public section

universe u

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology ProbabilityTheory

namespace ProbabilityTheory

section EmpiricalCopulaWeakLimit

private lemma abs_sub_proj_le_of_vervaat {d : ℕ} [NeZero d] {C : MultivariateCopula d}
    {D : Fin d → Cube01 d → ℝ} (hD : HasContinuousPartialDerivs C D)
    {k : ℕ} (U : ℕ → Cube01 d)
    {W : C(Cube01 d, ℝ)} {δ ω_W ω_D R_v : ℝ}
    (hδ_pos : 0 < δ)
    (hD_osc : ∀ (i : Fin d) (u w : Cube01 d), dist w u ≤ δ → |D i w - D i u| ≤ ω_D)
    (hW_osc : ∀ u v : Cube01 d, dist u v ≤ δ → |W u - W v| ≤ ω_W)
    (hQ_dist : ∀ u : Cube01 d, dist (empQuantileVec k U u) u ≤ δ)
    (hV_bd : ∀ (j : Fin d) (t : unitInterval),
      |√(k : ℝ) * ((empQuantile k U j t : ℝ) - (t : ℝ)) +
        cubeEmpiricalProcess k (fun i _ ↦ U i) C () (Function.update 1 j t)| ≤ R_v)
    {D_app : ℝ}
    (hApp : ∀ x : Cube01 d,
      |cubeEmpiricalProcess k (fun i _ ↦ U i) C () x - W x| ≤ D_app)
    (hM_D : ∀ (i : Fin d) (u : Cube01 d),
      |D i u| ≤ ‖(⟨D i, hD.continuous_partial i⟩ : C(Cube01 d, ℝ))‖)
    (u : Cube01 d) :
    |√(k : ℝ) * (cubeEmpiricalCdf k (fun i _ ↦ U i) () (empQuantileVec k U u) - C u) -
        (cubeEmpiricalProcess k (fun i _ ↦ U i) C () u -
          ∑ i : Fin d, D i u * cubeEmpiricalProcess k (fun i _ ↦ U i) C ()
            (Function.update 1 i (u i)))| ≤
      2 * D_app + ω_W +
        (∑ i : Fin d, ‖(⟨D i, hD.continuous_partial i⟩ : C(Cube01 d, ℝ))‖) * R_v +
        (d : ℝ) * (R_v + ‖W‖ + D_app) * ω_D := by
  let q : Cube01 d := empQuantileVec k U u
  let G (x : Cube01 d) : ℝ := cubeEmpiricalProcess k (fun i _ ↦ U i) C () x
  have hsplit :
      √(k : ℝ) * (cubeEmpiricalCdf k (fun i _ ↦ U i) () q - C u) -
          (G u - ∑ i : Fin d, D i u * G (Function.update 1 i (u i))) =
        (G q - G u) +
          √(k : ℝ) * (C q - C u - ∑ i : Fin d, D i u * ((q i : ℝ) - (u i : ℝ))) +
          ∑ i : Fin d, D i u *
            (√(k : ℝ) * ((q i : ℝ) - (u i : ℝ)) + G (Function.update 1 i (u i))) := by
    have hsum_eq :
        ∑ i : Fin d, D i u *
          (√(k : ℝ) * ((q i : ℝ) - (u i : ℝ)) + G (Function.update 1 i (u i))) =
        √(k : ℝ) * (∑ i : Fin d, D i u * ((q i : ℝ) - (u i : ℝ))) +
          ∑ i : Fin d, D i u * G (Function.update 1 i (u i)) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hsum_eq]
    simp only [G, cubeEmpiricalProcess_def]
    ring
  rw [hsplit]
  have h1 : |G q - G u| ≤ 2 * D_app + ω_W := by
    have htri : |G q - G u| ≤ |G q - W q| + |W q - W u| + |W u - G u| := by
      have := abs_add_le (G q - W q) ((W q - W u) + (W u - G u))
      have := abs_add_le (W q - W u) (W u - G u)
      have heq : G q - G u = (G q - W q) + ((W q - W u) + (W u - G u)) := by ring
      linarith [heq ▸ ‹|G q - W q + (W q - W u + (W u - G u))| ≤ _›]
    have hWu : |W u - G u| = |G u - W u| := abs_sub_comm _ _
    linarith [hApp q, hApp u, hW_osc q u (hQ_dist u)]
  have h3 : |∑ i : Fin d, D i u *
      (√(k : ℝ) * ((q i : ℝ) - (u i : ℝ)) + G (Function.update 1 i (u i)))| ≤
      (∑ i : Fin d, ‖(⟨D i, hD.continuous_partial i⟩ : C(Cube01 d, ℝ))‖) * R_v := by
    calc |∑ i : Fin d, D i u *
            (√(k : ℝ) * ((q i : ℝ) - (u i : ℝ)) + G (Function.update 1 i (u i)))|
        ≤ ∑ i : Fin d, |D i u *
            (√(k : ℝ) * ((q i : ℝ) - (u i : ℝ)) + G (Function.update 1 i (u i)))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : Fin d, ‖(⟨D i, hD.continuous_partial i⟩ : C(Cube01 d, ℝ))‖ * R_v := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          rw [abs_mul]
          exact mul_le_mul (hM_D i u)
            (by simpa only [q, empQuantileVec_apply] using hV_bd i (u i))
            (abs_nonneg _) (norm_nonneg _)
      _ = (∑ i : Fin d, ‖(⟨D i, hD.continuous_partial i⟩ : C(Cube01 d, ℝ))‖) * R_v :=
          (Finset.sum_mul _ _ _).symm
  have h2 : |√(k : ℝ) * (C q - C u - ∑ i : Fin d, D i u * ((q i : ℝ) - (u i : ℝ)))| ≤
      (d : ℝ) * (R_v + ‖W‖ + D_app) * ω_D := by
    rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    have hmvt := abs_sub_linear_le_of_hasContinuousPartialDerivs_of_bound hD u q
      (ε := fun _ ↦ ω_D) (fun i w hw ↦ hD_osc i u w (hw.trans (hQ_dist u)))
    have hω_nn : 0 ≤ ω_D := (abs_nonneg (D 0 u - D 0 u)).trans
      (hD_osc 0 u u (by rw [dist_self]; exact hδ_pos.le))
    have hqi_bd (i : Fin d) : √(k : ℝ) * |(q i : ℝ) - (u i : ℝ)| ≤ R_v + ‖W‖ + D_app := by
      have hG_bd : |G (Function.update 1 i (u i))| ≤ ‖W‖ + D_app := by
        have hW_bd : |W (Function.update 1 i (u i))| ≤ ‖W‖ := by
          simpa [Real.norm_eq_abs] using W.norm_coe_le_norm (Function.update 1 i (u i))
        have htri := abs_sub_le (G (Function.update 1 i (u i))) (W (Function.update 1 i (u i))) 0
        simp only [sub_zero] at htri
        linarith [hApp (Function.update 1 i (u i))]
      have hsub : |√(k : ℝ) * ((q i : ℝ) - (u i : ℝ)) + G (Function.update 1 i (u i))| ≤ R_v :=
        by simpa only [q, empQuantileVec_apply] using hV_bd i (u i)
      have htri := abs_add_le
        (√(k : ℝ) * ((q i : ℝ) - (u i : ℝ)) + G (Function.update 1 i (u i)))
        (-G (Function.update 1 i (u i)))
      have heq : (√(k : ℝ) * ((q i : ℝ) - (u i : ℝ)) + G (Function.update 1 i (u i))) +
          (-G (Function.update 1 i (u i))) = √(k : ℝ) * ((q i : ℝ) - (u i : ℝ)) := by ring
      rw [heq, abs_neg, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)] at htri
      linarith
    calc √(k : ℝ) * |C q - C u - ∑ i : Fin d, D i u * ((q i : ℝ) - (u i : ℝ))|
        ≤ √(k : ℝ) * ∑ i : Fin d, |(q i : ℝ) - (u i : ℝ)| * ω_D :=
          mul_le_mul_of_nonneg_left hmvt (Real.sqrt_nonneg _)
      _ = ∑ i : Fin d, (√(k : ℝ) * |(q i : ℝ) - (u i : ℝ)|) * ω_D := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ by ring
      _ ≤ ∑ _i : Fin d, (R_v + ‖W‖ + D_app) * ω_D :=
          Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hqi_bd i) hω_nn
      _ = (d : ℝ) * (R_v + ‖W‖ + D_app) * ω_D := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
  have htri2 := abs_add_le
    ((G q - G u) + √(k : ℝ) * (C q - C u - ∑ i : Fin d, D i u * ((q i : ℝ) - (u i : ℝ))))
    (∑ i : Fin d, D i u * (√(k : ℝ) * ((q i : ℝ) - (u i : ℝ)) + G (Function.update 1 i (u i))))
  have htri1 := abs_add_le (G q - G u)
    (√(k : ℝ) * (C q - C u - ∑ i : Fin d, D i u * ((q i : ℝ) - (u i : ℝ))))
  linarith

private lemma tendsto_finset_sum_real {ι : Type*} (s : Finset ι) {f : ι → ℕ → ℝ} {a : ι → ℝ}
    (h : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 (a i))) :
    Tendsto (fun n ↦ ∑ i ∈ s, f i n) atTop (𝓝 (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert x s hx ih =>
    simp_rw [Finset.sum_insert hx]
    exact (h x (Finset.mem_insert_self x s)).add
      (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

private lemma measurable_sSup_countable_aux {α ι : Type*} [MeasurableSpace α] [Countable ι]
    [Nonempty ι] {f : ι → α → ℝ} (hf : ∀ i, Measurable (f i))
    (hbdd : ∀ x, BddAbove (Set.range fun i ↦ f i x)) :
    Measurable (fun x ↦ sSup (Set.range fun i ↦ f i x)) := by
  refine measurable_of_Iic fun c ↦ ?_
  have hset : (fun x ↦ sSup (Set.range fun i ↦ f i x)) ⁻¹' Set.Iic c =
      ⋂ i : ι, {x | f i x ≤ c} := by
    ext x
    simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_iInter, Set.mem_ofPred_eq]
    exact ⟨fun h i ↦ (le_csSup (hbdd x) ⟨i, rfl⟩).trans h,
      fun h ↦ csSup_le (Set.range_nonempty _) fun _ ⟨i, hi⟩ ↦ hi ▸ h i⟩
  rw [hset]
  exact MeasurableSet.iInter fun i ↦ measurableSet_le (hf i) measurable_const

private lemma measurable_vervaat_sup_aux {k d : ℕ} [NeZero d] {Ω : Type*} [MeasurableSpace Ω]
    {U : ℕ → Ω → Cube01 d} (hU : ∀ i < k, Measurable (U i)) (μ : Measure (Cube01 d))
    [IsProbabilityMeasure μ] :
    Measurable (fun ω ↦ sSup (Set.range fun p : Fin d × unitInterval ↦
      |√(k : ℝ) * ((empQuantile k (fun l ↦ U l ω) p.1 p.2 : ℝ) - (p.2 : ℝ)) +
        cubeEmpiricalProcess k U (cubeCdf μ) ω (Function.update 1 p.1 p.2)|)) := by
  classical
  -- Use countable dense set of rational points + 1 via right-continuity
  let f (ω : Ω) (j : Fin d) (t : unitInterval) : ℝ :=
    |√(k : ℝ) * ((empQuantile k (fun l ↦ U l ω) j t : ℝ) - (t : ℝ)) +
      cubeEmpiricalProcess k U (cubeCdf μ) ω (Function.update 1 j t)|
  have hbdd (ω : Ω) : BddAbove (Set.range fun p : Fin d × unitInterval ↦ f ω p.1 p.2) := by
    refine ⟨2 * √(k : ℝ), ?_⟩; rintro _ ⟨⟨j, t⟩, rfl⟩
    have h1 : |(empQuantile k (fun l ↦ U l ω) j t : ℝ) - (t : ℝ)| ≤ 1 := abs_le.mpr
      ⟨by linarith [(empQuantile k (fun l ↦ U l ω) j t).2.1, t.2.2],
       by linarith [(empQuantile k (fun l ↦ U l ω) j t).2.2, t.2.1]⟩
    have h2 : |cubeEmpiricalProcess k U (cubeCdf μ) ω (Function.update 1 j t)| ≤ √(k : ℝ) := by
      rw [cubeEmpiricalProcess_def, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
      exact mul_le_of_le_one_right (Real.sqrt_nonneg _) (abs_le.mpr
        ⟨by
          linarith [cubeEmpiricalCdf_nonneg k U ω (Function.update 1 j t),
            cubeCdf_le_one μ (Function.update 1 j t)],
         by
          linarith [cubeEmpiricalCdf_le_one k U ω (Function.update 1 j t),
            cubeCdf_nonneg μ (Function.update 1 j t)]⟩)
    have h3 : |√(k : ℝ) * ((empQuantile k (fun l ↦ U l ω) j t : ℝ) - (t : ℝ))| ≤ √(k : ℝ) := by
      rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
      exact mul_le_of_le_one_right (Real.sqrt_nonneg _) h1
    linarith [abs_add_le (√(k : ℝ) * ((empQuantile k (fun l ↦ U l ω) j t : ℝ) - (t : ℝ)))
      (cubeEmpiricalProcess k U (cubeCdf μ) ω (Function.update 1 j t))]
  -- Express via rational/dyadic approximation on Fin d × unitInterval
  let Qset : Set unitInterval := {t | (t : ℝ) ∈ Set.range ((↑) : ℚ → ℝ) ∪ {(1 : ℝ)}}
  have hQ_count : Countable Qset :=
    (((Set.countable_range ((↑) : ℚ → ℝ)).union (Set.countable_singleton 1)).preimage_of_injOn
      Subtype.val_injective.injOn).to_subtype
  have hQ_ne : Nonempty Qset := ⟨⟨1, Or.inr rfl⟩⟩
  have hmeas_q (j : Fin d) (t : unitInterval) : Measurable (fun ω ↦ f ω j t) := by
    refine continuous_abs.measurable.comp ?_
    have hmq : Measurable (fun ω ↦ (empQuantile k (fun l ↦ U l ω) j t : ℝ)) := by
      rw [funext fun ω ↦ congrArg Subtype.val (empQuantile_def k (fun l ↦ U l ω) j t)]
      by_cases hk0 : ⌊(k : ℝ) * (t : ℝ)⌋₊ = 0
      · simp [hk0]
      · simp only [hk0, ↓reduceDIte]
        exact continuous_subtype_val.measurable.comp ((TauCeti.measurable_orderStatistic _).comp
          (measurable_pi_iff.mpr fun l ↦ (measurable_pi_apply j).comp (hU l.1 l.2)))
    simp only [cubeEmpiricalProcess_def, cubeEmpiricalCdf_def]
    exact (measurable_const.mul (hmq.sub measurable_const)).add
      (measurable_const.mul ((measurable_const.mul (Finset.measurable_sum _ fun i hi ↦
        (measurable_cubeQuadrantIndicator _).comp (hU i (Finset.mem_range.mp hi)))).sub
          measurable_const))
  -- Right-continuity at t from Qset
  have hexists_anti (t : unitInterval) :
      ∃ s : ℕ → unitInterval, (∀ m, s m ∈ Qset) ∧ (∀ m, t ≤ s m) ∧
        Antitone s ∧ Tendsto (fun m ↦ (s m : ℝ)) atTop (𝓝 (t : ℝ)) := by
    by_cases ht1 : (t : ℝ) = 1
    · refine ⟨fun _ ↦ 1, fun _ ↦ Or.inr rfl, fun _ ↦ by rw [← Subtype.coe_le_coe, ht1]; rfl,
        antitone_const, by simp [ht1]⟩
    · have ht_lt : (t : ℝ) < 1 := lt_of_le_of_ne t.2.2 ht1
      have hrat (m : ℕ) : ∃ q : ℚ,
          (t : ℝ) ≤ (q : ℝ) ∧ (q : ℝ) < min 1 ((t : ℝ) + 1 / ((m : ℝ) + 1)) := by
        have hpos_m : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
        obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn
          (lt_min ht_lt (by linarith : (t : ℝ) < (t : ℝ) + 1 / ((m : ℝ) + 1)))
        exact ⟨q, hq1.le, hq2⟩
      choose q hq_ge hq_lt using hrat
      let s0 : ℕ → unitInterval := fun m ↦
        ⟨q m, t.2.1.trans (hq_ge m), (hq_lt m).le.trans (min_le_left _ _)⟩
      let s : ℕ → unitInterval := fun m ↦
        Finset.inf' (Finset.range (m + 1)) Finset.nonempty_range_add_one s0
      refine ⟨s, fun m ↦ ?_, fun m ↦ ?_, fun a b hab ↦ ?_, ?_⟩
      · obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_inf' Finset.nonempty_range_add_one s0
        rw [show s m = s0 i from hi]; exact Or.inl ⟨q i, rfl⟩
      · exact Finset.le_inf' _ _ fun i _ ↦ hq_ge i
      · exact Finset.inf'_mono s0
          (Finset.range_mono (Nat.add_le_add_right hab 1)) Finset.nonempty_range_add_one
      · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
          (by simpa using tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)))
          (fun m ↦ Subtype.coe_le_coe.mpr
            (Finset.le_inf' _ _ fun i _ ↦ Subtype.coe_le_coe.mp (hq_ge i)))
          (fun m ↦ (Subtype.coe_le_coe.mpr
            (Finset.inf'_le s0 (Finset.mem_range.mpr (Nat.lt_succ_self m)))).trans
            ((hq_lt m).le.trans (min_le_right _ _)))
  rw [show (fun ω ↦ sSup (Set.range fun p : Fin d × unitInterval ↦ f ω p.1 p.2)) =
      fun ω ↦ sSup (Set.range fun p : Fin d × Qset ↦ f ω p.1 p.2.1) from by
    ext ω
    have hbddQ : BddAbove (Set.range fun p : Fin d × Qset ↦ f ω p.1 p.2.1) :=
      (hbdd ω).mono (by rintro _ ⟨⟨j, q⟩, rfl⟩; exact ⟨(j, q.1), rfl⟩)
    refine le_antisymm (csSup_le (Set.range_nonempty _) fun _ ⟨⟨j, t⟩, ht⟩ ↦ ?_)
      (csSup_le ⟨_, ⟨(0, ⟨1, Or.inr rfl⟩), rfl⟩⟩ fun _ ⟨p, hp⟩ ↦
        hp ▸ le_csSup (hbdd ω) ⟨(p.1, p.2.1), rfl⟩)
    obtain ⟨s, hs_mem, hs_ge, hs_anti, hs_tend⟩ := hexists_anti t
    have hq_tend : Tendsto (fun m ↦ (empQuantile k (fun l ↦ U l ω) j (s m) : ℝ)) atTop
        (𝓝 (empQuantile k (fun l ↦ U l ω) j t : ℝ)) := by
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · simp [empQuantile_def]
      · let n₀ : ℕ := ⌊(k : ℝ) * (t : ℝ)⌋₊
        have hev : ∀ᶠ m in atTop, (k : ℝ) * (s m : ℝ) < (n₀ : ℝ) + 1 :=
          (tendsto_const_nhds.mul hs_tend).eventually (gt_mem_nhds (Nat.lt_floor_add_one _))
        refine tendsto_const_nhds.congr' (hev.mono fun m hm ↦ ?_)
        have hfl : ⌊(k : ℝ) * (s m : ℝ)⌋₊ = n₀ := (Nat.floor_eq_iff (mul_nonneg (Nat.cast_nonneg k)
          (s m).2.1)).mpr ⟨(Nat.floor_le (mul_nonneg (Nat.cast_nonneg k) t.2.1)).trans
            (mul_le_mul_of_nonneg_left (hs_ge m) (Nat.cast_nonneg k)), hm⟩
        simp only [empQuantile_def, hfl]; rfl
    have hecdf_tend : Tendsto (fun m ↦ cubeEmpiricalCdf k U ω (Function.update 1 j (s m))) atTop
        (𝓝 (cubeEmpiricalCdf k U ω (Function.update 1 j t))) := by
      simp only [cubeEmpiricalCdf_def]
      refine tendsto_const_nhds.mul (tendsto_finset_sum_real _ fun i _ ↦ ?_)
      by_cases hmem : U i ω ∈ cubeQuadrant (Function.update 1 j t)
      · refine tendsto_const_nhds.congr' (Eventually.of_forall fun m ↦ ?_)
        dsimp only
        rw [cubeQuadrantIndicator_of_mem hmem, cubeQuadrantIndicator_of_mem (fun r ↦ ?_)]
        rcases eq_or_ne r j with rfl | hrj
        · have hm := hmem r; simp only [Function.update_self] at hm ⊢; exact hm.trans (hs_ge m)
        · simpa [hrj] using hmem r
      · have hgt : (t : ℝ) < (U i ω j : ℝ) := by
          rw [mem_cubeQuadrant] at hmem; push Not at hmem
          obtain ⟨r, hr⟩ := hmem
          rcases eq_or_ne r j with rfl | hrj
          · simpa using hr
          · exfalso; rw [Function.update_of_ne hrj] at hr
            exact not_lt_of_ge unitInterval.le_one' hr
        refine tendsto_const_nhds.congr' ((hs_tend.eventually (gt_mem_nhds hgt)).mono fun m hm ↦ ?_)
        dsimp only
        rw [cubeQuadrantIndicator_of_notMem hmem, cubeQuadrantIndicator_of_notMem]
        intro hm'; have := hm' j; simp only [Function.update_self] at this
        exact not_le_of_gt hm this
    have hcdf_tend : Tendsto (fun m ↦ cubeCdf μ (Function.update 1 j (s m))) atTop
        (𝓝 (cubeCdf μ (Function.update 1 j t))) := by
      have hanti_q : Antitone (fun m ↦ cubeQuadrant (Function.update 1 j (s m))) :=
        fun a b hab x hx r ↦ by
          rcases eq_or_ne r j with rfl | hrj
          · have hxr := hx r; simp only [Function.update_self] at hxr ⊢
            exact hxr.trans (hs_anti hab)
          · simpa [hrj] using hx r
      have hinter : (⋂ m, cubeQuadrant (Function.update 1 j (s m))) =
          cubeQuadrant (Function.update 1 j t) := by
        ext x; simp only [Set.mem_iInter, mem_cubeQuadrant]
        refine ⟨fun h r ↦ ?_, fun h m r ↦ ?_⟩
        · rcases eq_or_ne r j with rfl | hrj
          · simp only [Function.update_self]
            exact Subtype.coe_le_coe.mp (ge_of_tendsto hs_tend
              (Eventually.of_forall fun m ↦ by simpa using Subtype.coe_le_coe.mpr (h m r)))
          · simpa [hrj] using h 0 r
        · rcases eq_or_ne r j with rfl | hrj
          · have hr := h r; simp only [Function.update_self] at hr ⊢; exact hr.trans (hs_ge m)
          · simpa [hrj] using h r
      have hlim := tendsto_measure_iInter_atTop
        (fun m ↦ (measurableSet_cubeQuadrant _).nullMeasurableSet) hanti_q ⟨0, measure_ne_top μ _⟩
      rw [hinter] at hlim
      simpa only [Function.comp_def, ← measureReal_def, ← cubeCdf_def] using
        (ENNReal.tendsto_toReal (measure_ne_top μ _)).comp hlim
    have hlim : Tendsto (fun m ↦ f ω j (s m)) atTop (𝓝 (f ω j t)) := by
      dsimp only [f]; simp only [cubeEmpiricalProcess_def]
      exact continuous_abs.continuousAt.tendsto.comp
        ((tendsto_const_nhds.mul (hq_tend.sub hs_tend)).add
          (tendsto_const_nhds.mul (hecdf_tend.sub hcdf_tend)))
    exact ht ▸ le_of_tendsto hlim
      (Eventually.of_forall fun m ↦ le_csSup hbddQ ⟨(j, ⟨s m, hs_mem m⟩), rfl⟩)]
  exact measurable_sSup_countable_aux (fun p : Fin d × Qset ↦ hmeas_q p.1 p.2.1)
    (fun ω ↦ (hbdd ω).mono (by rintro _ ⟨⟨j, q⟩, rfl⟩; exact ⟨(j, q.1), rfl⟩))

/-- **Tsukahara's Theorem (2005) — Weak convergence of the multivariate empirical copula process**:
for i.i.d. arrays `X n i : Ω n → (Fin d → ℝ)` with common continuous-marginal law `π` whose
copula `C := multivariateSklarCopula π` has continuous first partial derivatives `D`, the
empirical copula process `√(k n) * (C_{k n} - C)` converges weakly in `ℓ^∞(Cube01 d)` to the
Gaussian copula process law `empCopulaLimitLaw C D hD`. -/
theorem tendstoWeaklyLInf_empiricalCopulaProcess {d : ℕ} [NeZero d] {Ω : ℕ → Type u}
    [∀ n, MeasurableSpace (Ω n)] {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {k : ℕ → ℕ} (hk : Tendsto k atTop atTop) {X : (n : ℕ) → ℕ → Ω n → (Fin d → ℝ)}
    (hX_meas : ∀ n, ∀ i < k n, Measurable (X n i))
    (hindep : ∀ n, iIndepFun ((Finset.range (k n)).restrict (X n)) (P n))
    {π : Measure (Fin d → ℝ)} [IsProbabilityMeasure π]
    [∀ j : Fin d, NullSingletonClass (π.map (fun x ↦ x j))]
    (hmap : ∀ n, ∀ i < k n, (P n).map (X n i) = π)
    {D : Fin d → Cube01 d → ℝ}
    (hD : HasContinuousPartialDerivs (multivariateSklarCopula π) D) :
    TendstoWeaklyLInf
      (fun n ω ↦ empiricalCopulaProcessLInf (k n) (X n) (multivariateSklarCopula π) ω)
      P (empCopulaLimitLaw (multivariateSklarCopula π) D hD) := by
  let C : MultivariateCopula d := multivariateSklarCopula π
  let μ : Measure (Cube01 d) := C.unitProbMeasure
  let T : (Fin d → ℝ) → Cube01 d := fun x j ↦ cdfUnit (π.map (fun y ↦ y j)) (x j)
  have hT_meas : Measurable T := measurable_pi_iff.mpr fun j ↦ by
    have hcdf : Measurable (cdfUnit (π.map (fun y ↦ y j))) := by
      rw [show cdfUnit (π.map (fun y ↦ y j)) =
          fun x ↦ Set.projIcc 0 1 zero_le_one (cdf (π.map (fun y ↦ y j)) x) from
        funext fun x ↦ (projIcc_cdf _ x).symm]
      exact continuous_projIcc.measurable.comp (monotone_cdf _).measurable
    exact hcdf.comp (measurable_pi_apply j)
  let U : (n : ℕ) → ℕ → Ω n → Cube01 d := fun n i ω ↦ if i < k n then T (X n i ω) else 0
  have hU_meas_all : ∀ n i, Measurable (U n i) := fun n i ↦ by
    by_cases hi : i < k n
    · simp only [U, hi, ↓reduceIte]; exact hT_meas.comp (hX_meas n i hi)
    · simp only [U, hi, ↓reduceIte]; exact measurable_const
  have hU_meas : ∀ n, ∀ i < k n, Measurable (U n i) := fun n i _ ↦ hU_meas_all n i
  have hU_indep : ∀ n, iIndepFun ((Finset.range (k n)).restrict (U n)) (P n) := fun n ↦ by
    refine ((hindep n).comp (fun _ ↦ T) (fun _ ↦ hT_meas)).congr fun i ↦
      Eventually.of_forall fun ω ↦ ?_
    have hi : i.1 < k n := Finset.mem_range.mp i.2
    simp [U, hi]
  have hU_map : ∀ n, ∀ i < k n, (P n).map (U n i) = μ := fun n i hi ↦ by
    have heq : U n i = T ∘ X n i := funext fun ω ↦ by simp [U, hi]
    rw [heq, ← Measure.map_map hT_meas (hX_meas n i hi), hmap n i hi]
    exact map_cdfUnit_eq_unitProbMeasure π
  have hcont : Continuous (cubeCdf μ) := continuous_cubeCdf_unitProbMeasure C
  have hunif : ∀ (j : Fin d) (t : unitInterval), cubeMarginalCdf μ j t = (t : ℝ) := fun j t ↦ by
    rw [cubeMarginalCdf_def, cubeCdf_unitProbMeasure, C.uniform_margin]
  -- Base process: projected uniform empirical process converges weakly to empCopulaLimitLaw
  have hU_hiid : ∀ n, ∀ i < k n, (P n).map (U n i) = (P n).map (U n 0) := fun n i hi ↦ by
    rw [hU_map n i hi, hU_map n 0 (lt_of_le_of_lt (Nat.zero_le i) hi)]
  have hJ : TendstoUniformly (fun n ↦ cubeCdf ((P n).map (U n 0))) (cubeCdf μ) atTop :=
    Metric.tendstoUniformly_iff.mpr fun ρ hρ ↦ (hk.eventually (eventually_ge_atTop 1)).mono
      fun n hn x ↦ by rw [hU_map n 0 hn, dist_self]; exact hρ
  have hμ_bd : ∀ x : Cube01 d, |cubeCdf μ x| ≤ 1 := fun x ↦ by
    rw [abs_of_nonneg (cubeCdf_nonneg μ x)]; exact cubeCdf_le_one μ x
  have hU0_prob (n : ℕ) : IsProbabilityMeasure ((P n).map (U n 0)) :=
    (Measure.isProbabilityMeasure_map_iff (hU_meas_all n 0).aemeasurable).mpr inferInstance
  have hB_cdf : ∀ n (x : Cube01 d), |cubeCdf ((P n).map (U n 0)) x| ≤ 1 := fun n x ↦ by
    have := hU0_prob n
    rw [abs_of_nonneg (cubeCdf_nonneg _ x)]; exact cubeCdf_le_one _ x
  have hbase_emp : TendstoWeaklyLInf
      (fun n ω ↦ cubeEmpiricalProcessLInf (k n) (U n) (cubeCdf μ) hμ_bd ω) P
      (pinnedBridgeLaw μ hcont) := by
    have hraw := tendstoWeaklyLInf_cubeEmpiricalProcess hk hU_meas hU_indep hU_hiid hcont hJ hB_cdf
    refine hraw.of_dist_le_measurable
      (r := fun n _ ↦ if 1 ≤ k n then (0 : ℝ) else 2 * √(k n : ℝ))
      (fun _ ↦ measurable_const) ?_ ?_
    · intro n ω
      by_cases h1 : 1 ≤ k n
      · simp only [h1, ↓reduceIte]
        have heq : cubeEmpiricalProcessLInf (k n) (U n) (cubeCdf μ) hμ_bd ω =
            cubeEmpiricalProcessLInf (k n) (U n) (cubeCdf ((P n).map (U n 0))) (hB_cdf n) ω := by
          ext u; simp [cubeEmpiricalProcessLInf_apply, hU_map n 0 h1]
        rw [heq, dist_self]
      · have h0 : k n = 0 := by omega
        simp only [h0, Nat.cast_zero, Real.sqrt_zero, mul_zero]
        have heq : cubeEmpiricalProcessLInf 0 (U n) (cubeCdf μ) hμ_bd ω =
            cubeEmpiricalProcessLInf 0 (U n) (cubeCdf ((P n).map (U n 0))) (hB_cdf n) ω := by
          ext u; simp [cubeEmpiricalProcessLInf_apply, cubeEmpiricalProcess_def]
        rw [heq, dist_self]
        split_ifs <;> exact le_rfl
    · intro ε hε
      refine tendsto_const_nhds.congr' ((hk.eventually (eventually_ge_atTop 1)).mono fun n hn ↦ ?_)
      simp [hn, not_le.mpr hε]
  let ΦL := empCopulaProjOpLInf D (fun i ↦ hD.continuous_partial i)
  let ΦC := empCopulaProjOpCont D (fun i ↦ hD.continuous_partial i)
  have hproj_weak : TendstoWeaklyLInf
      (fun n ω ↦ ΦL (cubeEmpiricalProcessLInf (k n) (U n) (cubeCdf μ) hμ_bd ω)) P
      (empCopulaLimitLaw C D hD) := by
    rw [empCopulaLimitLaw_def]
    exact hbase_emp.continuous_map_comp ΦL.continuous ΦC.continuous
      (empCopulaProjOpLInf_cubeContinuousToLInf D (fun i ↦ hD.continuous_partial i))
  -- Now couple with continuous approximation + Vervaat to show sup-norm difference → 0 in prob
  obtain ⟨Θ, _, Q, _, W_hat, hW_meas, hW_dist, hdisc⟩ :=
    exists_coupled_continuous_approx_cube hk hU_meas hU_indep hU_hiid hcont hJ
  have hvervaat :=
    tendsto_measureReal_sup_abs_empQuantile_add hk hU_meas hU_indep hU_map hcont hunif
  -- Build a measurable upper bound on dist (empCopulaProcess) (ΦL (empProcess))
  have hproj_prod : TendstoWeaklyLInf
      (fun n (p : Ω n × Θ n) ↦ ΦL (cubeEmpiricalProcessLInf (k n) (U n) (cubeCdf μ) hμ_bd p.1))
      (fun n ↦ (P n).prod (Q n)) (empCopulaLimitLaw C D hD) := by
    rw [tendstoWeaklyLInf_def] at hproj_weak ⊢
    intro F
    have hF := hproj_weak F
    have hB (n : ℕ) (ω : Ω n) :
        |F (ΦL (cubeEmpiricalProcessLInf (k n) (U n) (cubeCdf μ) hμ_bd ω))| ≤ ‖F‖ :=
      F.norm_coe_le_norm _
    refine ⟨?_, ?_⟩
    · simpa only [Function.comp_def] using
        hF.1.congr fun n ↦ (outerExpectation_prod_fst (P n) (Q n) (hB n)).symm
    · simpa only [Function.comp_def] using
        hF.2.congr fun n ↦ (innerExpectation_prod_fst (P n) (Q n) (hB n)).symm
  -- Define measurable envelope on Ω n × Θ n using exact deterministic bound
  let M_D : ℝ := ∑ i : Fin d, ‖(⟨D i, hD.continuous_partial i⟩ : C(Cube01 d, ℝ))‖
  have hM_D_nn : 0 ≤ M_D := Finset.sum_nonneg fun i _ ↦ norm_nonneg _
  suffices hprod : TendstoWeaklyLInf
      (fun n (p : Ω n × Θ n) ↦ empiricalCopulaProcessLInf (k n) (X n) C p.1)
      (fun n ↦ (P n).prod (Q n)) (empCopulaLimitLaw C D hD) by
    rw [tendstoWeaklyLInf_def] at hprod ⊢
    intro F
    have hF := hprod F
    have hB (n : ℕ) (ω : Ω n) : |F (empiricalCopulaProcessLInf (k n) (X n) C ω)| ≤ ‖F‖ :=
      F.norm_coe_le_norm _
    exact ⟨by simpa only [Function.comp_def] using
        hF.1.congr fun n ↦ outerExpectation_prod_fst (P n) (Q n) (hB n),
      by simpa only [Function.comp_def] using
        hF.2.congr fun n ↦ innerExpectation_prod_fst (P n) (Q n) (hB n)⟩
  have hD_unif : ∀ ε > 0, ∃ δ > 0, ∀ (i : Fin d) (u w : Cube01 d), dist w u ≤ δ →
      |D i w - D i u| ≤ ε := fun ε hε ↦ by
    have huc (i : Fin d) : UniformContinuous (D i) :=
      uniformContinuousOn_univ.mp
        (isCompact_univ.uniformContinuousOn_of_continuous (hD.continuous_partial i).continuousOn)
    have hδi (i : Fin d) : ∃ δ > 0, ∀ u w : Cube01 d, dist w u ≤ δ → |D i w - D i u| ≤ ε := by
      obtain ⟨δ, hδ, hδ_uc⟩ := Metric.uniformContinuous_iff.mp (huc i) ε hε
      refine ⟨δ / 2, half_pos hδ, fun u w hw ↦ ?_⟩
      have hlt : dist w u < δ := lt_of_le_of_lt hw (half_lt_self hδ)
      simpa [Real.dist_eq] using (hδ_uc hlt).le
    choose δi hδi_pos hδi_bd using hδi
    refine ⟨Finset.univ.inf' Finset.univ_nonempty δi,
      (Finset.lt_inf'_iff _).mpr fun i _ ↦ hδi_pos i, fun i u w hw ↦
        hδi_bd i u w (hw.trans (Finset.inf'_le δi (Finset.mem_univ i)))⟩
  let eps (m : ℕ) : ℝ := 1 / ((m : ℝ) + 1)
  have heps_pos (m : ℕ) : 0 < eps m := by positivity
  -- Measurable components on Ω n × Θ n
  let R_v (n : ℕ) (ω : Ω n) : ℝ := sSup (Set.range fun p : Fin d × unitInterval ↦
    |√(k n : ℝ) * ((empQuantile (k n) (fun l ↦ U n l ω) p.1 p.2 : ℝ) - (p.2 : ℝ)) +
      cubeEmpiricalProcess (k n) (U n) (cubeCdf μ) ω (Function.update 1 p.1 p.2)|)
  have hRv_meas (n : ℕ) : Measurable (R_v n) := measurable_vervaat_sup_aux (hU_meas n) μ
  let D_app (n : ℕ) (p : Ω n × Θ n) : ℝ := sSup (Set.range fun x : Cube01 d ↦
    |cubeEmpiricalProcess (k n) (U n) (cubeCdf ((P n).map (U n 0))) p.1 x - W_hat n p x|)
  have hDapp_meas (n : ℕ) : Measurable (D_app n) := by
    classical
    let Qset : Set unitInterval := {t | (t : ℝ) ∈ Set.range ((↑) : ℚ → ℝ) ∪ {(1 : ℝ)}}
    have hQ_count : Countable Qset :=
      (((Set.countable_range ((↑) : ℚ → ℝ)).union (Set.countable_singleton 1)).preimage_of_injOn
        Subtype.val_injective.injOn).to_subtype
    have : Countable (Fin d → Qset) := inferInstance
    have : Nonempty (Fin d → Qset) := ⟨fun _ ↦ ⟨1, Or.inr rfl⟩⟩
    let μ0 := (P n).map (U n 0)
    have : IsProbabilityMeasure μ0 := hU0_prob n
    have hbdd (p : Ω n × Θ n) : BddAbove (Set.range fun x : Cube01 d ↦
        |cubeEmpiricalProcess (k n) (U n) (cubeCdf μ0) p.1 x - W_hat n p x|) := by
      refine ⟨√(k n : ℝ) + ‖W_hat n p‖, ?_⟩
      rintro _ ⟨x, rfl⟩
      have h1 : |cubeEmpiricalProcess (k n) (U n) (cubeCdf μ0) p.1 x| ≤ √(k n : ℝ) := by
        rw [cubeEmpiricalProcess_def, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
        exact mul_le_of_le_one_right (Real.sqrt_nonneg _) (abs_le.mpr
          ⟨by linarith [cubeEmpiricalCdf_nonneg (k n) (U n) p.1 x, cubeCdf_le_one μ0 x],
           by linarith [cubeEmpiricalCdf_le_one (k n) (U n) p.1 x, cubeCdf_nonneg μ0 x]⟩)
      have h2 : |W_hat n p x| ≤ ‖W_hat n p‖ := by
        simpa [Real.norm_eq_abs] using (W_hat n p).norm_coe_le_norm x
      linarith [abs_sub (cubeEmpiricalProcess (k n) (U n) (cubeCdf μ0) p.1 x) (W_hat n p x)]
    have hEq : D_app n = fun p ↦ sSup (Set.range fun q : Fin d → Qset ↦
        |cubeEmpiricalProcess (k n) (U n) (cubeCdf μ0) p.1 (fun j ↦ (q j).1) -
          W_hat n p (fun j ↦ (q j).1)|) := by
      ext p
      have hbddQ : BddAbove (Set.range fun q : Fin d → Qset ↦
          |cubeEmpiricalProcess (k n) (U n) (cubeCdf μ0) p.1 (fun j ↦ (q j).1) -
            W_hat n p (fun j ↦ (q j).1)|) :=
        (hbdd p).mono (by rintro _ ⟨q, rfl⟩; exact ⟨fun j ↦ (q j).1, rfl⟩)
      refine le_antisymm (csSup_le (Set.range_nonempty _) fun _ ⟨x, hx⟩ ↦ ?_)
        (csSup_le (Set.range_nonempty _) fun _ ⟨q, hq⟩ ↦
          hq ▸ le_csSup (hbdd p) ⟨fun j ↦ (q j).1, rfl⟩)
      -- Coordinatewise antitone approximation from Qset
      have hcoord (j : Fin d) : ∃ s : ℕ → unitInterval, (∀ m, s m ∈ Qset) ∧ (∀ m, x j ≤ s m) ∧
          Antitone s ∧ Tendsto (fun m ↦ (s m : ℝ)) atTop (𝓝 (x j : ℝ)) := by
        by_cases ht1 : (x j : ℝ) = 1
        · refine ⟨fun _ ↦ 1, fun _ ↦ Or.inr rfl, fun _ ↦ by rw [← Subtype.coe_le_coe, ht1]; rfl,
            antitone_const, by simp [ht1]⟩
        · have ht_lt : (x j : ℝ) < 1 := lt_of_le_of_ne (x j).2.2 ht1
          have hrat (m : ℕ) : ∃ q : ℚ, (x j : ℝ) ≤ (q : ℝ) ∧
              (q : ℝ) < min 1 ((x j : ℝ) + 1 / ((m : ℝ) + 1)) := by
            have hpos_m : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
            obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn
              (lt_min ht_lt (by linarith : (x j : ℝ) < (x j : ℝ) + 1 / ((m : ℝ) + 1)))
            exact ⟨q, hq1.le, hq2⟩
          choose q hq_ge hq_lt using hrat
          let s0 : ℕ → unitInterval := fun m ↦
            ⟨q m, (x j).2.1.trans (hq_ge m), (hq_lt m).le.trans (min_le_left _ _)⟩
          let s : ℕ → unitInterval := fun m ↦
            Finset.inf' (Finset.range (m + 1)) Finset.nonempty_range_add_one s0
          refine ⟨s, fun m ↦ ?_, fun m ↦ ?_, fun a b hab ↦ ?_, ?_⟩
          · obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_inf' Finset.nonempty_range_add_one s0
            rw [show s m = s0 i from hi]; exact Or.inl ⟨q i, rfl⟩
          · exact Finset.le_inf' _ _ fun i _ ↦ hq_ge i
          · exact Finset.inf'_mono s0
              (Finset.range_mono (Nat.add_le_add_right hab 1)) Finset.nonempty_range_add_one
          · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
              (by
                simpa using
                  tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)))
              (fun m ↦ Subtype.coe_le_coe.mpr
                (Finset.le_inf' _ _ fun i _ ↦ Subtype.coe_le_coe.mp (hq_ge i)))
              (fun m ↦ (Subtype.coe_le_coe.mpr
                (Finset.inf'_le s0 (Finset.mem_range.mpr (Nat.lt_succ_self m)))).trans
                ((hq_lt m).le.trans (min_le_right _ _)))
      choose sj hsj_mem hsj_ge hsj_anti hsj_tend using hcoord
      let xs : ℕ → Cube01 d := fun m j ↦ sj j m
      have hxs_tend : Tendsto xs atTop (𝓝 x) :=
        tendsto_pi_nhds.mpr fun j ↦ tendsto_subtype_rng.mpr (hsj_tend j)
      have hecdf_tend : Tendsto (fun m ↦ cubeEmpiricalCdf (k n) (U n) p.1 (xs m)) atTop
          (𝓝 (cubeEmpiricalCdf (k n) (U n) p.1 x)) := by
        simp only [cubeEmpiricalCdf_def]
        refine tendsto_const_nhds.mul (tendsto_finset_sum_real _ fun i _ ↦ ?_)
        by_cases hmem : U n i p.1 ∈ cubeQuadrant x
        · refine tendsto_const_nhds.congr' (Eventually.of_forall fun m ↦ ?_)
          dsimp only
          rw [cubeQuadrantIndicator_of_mem hmem,
            cubeQuadrantIndicator_of_mem (fun j ↦ (hmem j).trans (hsj_ge j m))]
        · rw [mem_cubeQuadrant] at hmem; push Not at hmem
          obtain ⟨j, hj⟩ := hmem
          refine tendsto_const_nhds.congr'
            (((hsj_tend j).eventually (gt_mem_nhds hj)).mono fun m hm ↦ ?_)
          dsimp only
          rw [cubeQuadrantIndicator_of_notMem (fun h ↦ not_lt_of_ge (h j) hj),
            cubeQuadrantIndicator_of_notMem (fun h ↦ not_le_of_gt hm (h j))]
      have hcdf_tend : Tendsto (fun m ↦ cubeCdf μ0 (xs m)) atTop (𝓝 (cubeCdf μ0 x)) := by
        have hanti_q : Antitone (fun m ↦ cubeQuadrant (xs m)) :=
          fun a b hab z hz j ↦ (hz j).trans (hsj_anti j hab)
        have hinter : (⋂ m, cubeQuadrant (xs m)) = cubeQuadrant x := by
          ext z; simp only [Set.mem_iInter, mem_cubeQuadrant]
          exact ⟨fun h j ↦ Subtype.coe_le_coe.mp (ge_of_tendsto (hsj_tend j)
              (Eventually.of_forall fun m ↦ Subtype.coe_le_coe.mpr (h m j))),
            fun h m j ↦ (h j).trans (hsj_ge j m)⟩
        have hlim := tendsto_measure_iInter_atTop
          (fun m ↦ (measurableSet_cubeQuadrant _).nullMeasurableSet) hanti_q
          ⟨0, measure_ne_top μ0 _⟩
        rw [hinter] at hlim
        simpa only [Function.comp_def, ← measureReal_def, ← cubeCdf_def] using
          (ENNReal.tendsto_toReal (measure_ne_top μ0 _)).comp hlim
      have hW_tend : Tendsto (fun m ↦ W_hat n p (xs m)) atTop (𝓝 (W_hat n p x)) :=
        ((W_hat n p).continuous.tendsto x).comp hxs_tend
      have hlim : Tendsto (fun m ↦
          |cubeEmpiricalProcess (k n) (U n) (cubeCdf μ0) p.1 (xs m) - W_hat n p (xs m)|) atTop
          (𝓝 |cubeEmpiricalProcess (k n) (U n) (cubeCdf μ0) p.1 x - W_hat n p x|) := by
        simp only [cubeEmpiricalProcess_def]
        exact continuous_abs.continuousAt.tendsto.comp
          ((tendsto_const_nhds.mul (hecdf_tend.sub hcdf_tend)).sub hW_tend)
      exact hx ▸ le_of_tendsto hlim (Eventually.of_forall fun m ↦
        le_csSup hbddQ ⟨fun j ↦ ⟨sj j m, hsj_mem j m⟩, rfl⟩)
    rw [hEq]
    refine measurable_sSup_countable_aux (fun q : Fin d → Qset ↦ continuous_abs.measurable.comp ?_)
      (fun p ↦ (hbdd p).mono (by rintro _ ⟨q, rfl⟩; exact ⟨fun j ↦ (q j).1, rfl⟩))
    have h1 : Measurable (fun p : Ω n × Θ n ↦
        cubeEmpiricalProcess (k n) (U n) (cubeCdf μ0) p.1 (fun j ↦ (q j).1)) := by
      simp only [cubeEmpiricalProcess_def, cubeEmpiricalCdf_def]
      exact measurable_const.mul ((measurable_const.mul (Finset.measurable_sum _ fun i hi ↦
        (measurable_cubeQuadrantIndicator _).comp
          ((hU_meas n i (Finset.mem_range.mp hi)).comp measurable_fst))).sub measurable_const)
    have h2 : Measurable (fun p : Ω n × Θ n ↦ W_hat n p (fun j ↦ (q j).1)) :=
      (continuous_eval_const (fun j ↦ (q j).1)).measurable.comp (hW_meas n)
    exact h1.sub h2
  let modD (δ : ℝ) : ℝ := sSup (Set.range fun t : Fin d × Cube01 d × Cube01 d ↦
    if dist t.2.1 t.2.2 ≤ δ then |D t.1 t.2.1 - D t.1 t.2.2| else 0)
  have hmodD_mono : Monotone modD := by
    intro a b hab
    have hbdd_b : BddAbove (Set.range fun t : Fin d × Cube01 d × Cube01 d ↦
        if dist t.2.1 t.2.2 ≤ b then |D t.1 t.2.1 - D t.1 t.2.2| else 0) := by
      refine ⟨2 * M_D, ?_⟩
      rintro _ ⟨⟨i, u, v⟩, rfl⟩
      dsimp only; split_ifs
      · have h1 : |D i u| ≤ M_D := by
          calc |D i u| ≤ ‖(⟨D i, hD.continuous_partial i⟩ : C(Cube01 d, ℝ))‖ := by
                simpa [Real.norm_eq_abs] using
                  (⟨D i, hD.continuous_partial i⟩ : C(Cube01 d, ℝ)).norm_coe_le_norm u
            _ ≤ M_D := Finset.single_le_sum
                (f := fun j : Fin d ↦ ‖(⟨D j, hD.continuous_partial j⟩ : C(Cube01 d, ℝ))‖)
                (fun j _ ↦ norm_nonneg _) (Finset.mem_univ i)
        have h2 : |D i v| ≤ M_D := by
          calc |D i v| ≤ ‖(⟨D i, hD.continuous_partial i⟩ : C(Cube01 d, ℝ))‖ := by
                simpa [Real.norm_eq_abs] using
                  (⟨D i, hD.continuous_partial i⟩ : C(Cube01 d, ℝ)).norm_coe_le_norm v
            _ ≤ M_D := Finset.single_le_sum
                (f := fun j : Fin d ↦ ‖(⟨D j, hD.continuous_partial j⟩ : C(Cube01 d, ℝ))‖)
                (fun j _ ↦ norm_nonneg _) (Finset.mem_univ i)
        linarith [abs_sub (D i u) (D i v)]
      · positivity
    refine csSup_le (Set.range_nonempty _) ?_
    rintro _ ⟨t, rfl⟩
    refine le_trans ?_ (le_csSup hbdd_b ⟨t, rfl⟩)
    by_cases hta : dist t.2.1 t.2.2 ≤ a
    · simp [hta, hta.trans hab]
    · simp only [hta, ↓reduceIte]; split_ifs <;> positivity
  have hmodD_bd (δ : ℝ) (i : Fin d) (u w : Cube01 d) (hw : dist w u ≤ δ) :
      |D i w - D i u| ≤ modD δ := by
    have hbdd : BddAbove (Set.range fun t : Fin d × Cube01 d × Cube01 d ↦
        if dist t.2.1 t.2.2 ≤ δ then |D t.1 t.2.1 - D t.1 t.2.2| else 0) := by
      refine ⟨2 * M_D, ?_⟩; rintro _ ⟨⟨j, a, b⟩, rfl⟩
      dsimp only; split_ifs
      · have h1 : |D j a| ≤ M_D := by
          calc |D j a| ≤ ‖(⟨D j, hD.continuous_partial j⟩ : C(Cube01 d, ℝ))‖ := by
                simpa [Real.norm_eq_abs] using
                  (⟨D j, hD.continuous_partial j⟩ : C(Cube01 d, ℝ)).norm_coe_le_norm a
            _ ≤ M_D := Finset.single_le_sum
                (f := fun r : Fin d ↦ ‖(⟨D r, hD.continuous_partial r⟩ : C(Cube01 d, ℝ))‖)
                (fun r _ ↦ norm_nonneg _) (Finset.mem_univ j)
        have h2 : |D j b| ≤ M_D := by
          calc |D j b| ≤ ‖(⟨D j, hD.continuous_partial j⟩ : C(Cube01 d, ℝ))‖ := by
                simpa [Real.norm_eq_abs] using
                  (⟨D j, hD.continuous_partial j⟩ : C(Cube01 d, ℝ)).norm_coe_le_norm b
            _ ≤ M_D := Finset.single_le_sum
                (f := fun r : Fin d ↦ ‖(⟨D r, hD.continuous_partial r⟩ : C(Cube01 d, ℝ))‖)
                (fun r _ ↦ norm_nonneg _) (Finset.mem_univ j)
        linarith [abs_sub (D j a) (D j b)]
      · positivity
    have hmem := le_csSup hbdd ⟨(i, w, u), rfl⟩
    simpa [hw] using hmem
  have hmodD_le {δ ε : ℝ} (hε : 0 ≤ ε)
      (h : ∀ (i : Fin d) (u w : Cube01 d), dist w u ≤ δ → |D i w - D i u| ≤ ε) :
      modD δ ≤ ε := by
    refine csSup_le (Set.range_nonempty _) ?_
    rintro _ ⟨⟨i, w, u⟩, rfl⟩
    dsimp only; split_ifs with hwu
    · exact h i u w hwu
    · exact hε
  -- Countable dense subset of Cube01 d for measurable modulus of W_hat
  let Qset : Set unitInterval := {t | (t : ℝ) ∈ Set.range ((↑) : ℚ → ℝ) ∪ {(1 : ℝ)}}
  have hQ_count : Countable Qset :=
    (((Set.countable_range ((↑) : ℚ → ℝ)).union (Set.countable_singleton 1)).preimage_of_injOn
      Subtype.val_injective.injOn).to_subtype
  have : Countable (Fin d → Qset) := inferInstance
  have : Nonempty (Fin d → Qset) := ⟨fun _ ↦ ⟨1, Or.inr rfl⟩⟩
  let qCoe (q : Fin d → Qset) : Cube01 d := fun j ↦ (q j).1
  have hq_dense : ∀ (u : Cube01 d) (r : ℝ), 0 < r → ∃ q : Fin d → Qset, dist (qCoe q) u < r := by
    intro u r hr
    have hcoord (j : Fin d) : ∃ q : Qset, |(q.1 : ℝ) - (u j : ℝ)| < r := by
      by_cases hu : (u j : ℝ) = 1
      · exact ⟨⟨1, Or.inr rfl⟩, by simp [hu, hr]⟩
      · have hlt : (u j : ℝ) < 1 := lt_of_le_of_ne (u j).2.2 hu
        obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn
          (lt_min hlt (by linarith : (u j : ℝ) < (u j : ℝ) + r))
        refine ⟨⟨⟨q, (u j).2.1.trans hq1.le, hq2.le.trans (min_le_left _ _)⟩, Or.inl ⟨q, rfl⟩⟩, ?_⟩
        rw [abs_of_nonneg (sub_nonneg.mpr hq1.le)]
        linarith [hq2.trans_le (min_le_right _ _)]
    choose q hq using hcoord
    refine ⟨q, (dist_pi_lt_iff hr).mpr fun j ↦ ?_⟩
    simpa [qCoe, Subtype.dist_eq, Real.dist_eq] using hq j
  let modW (f : C(Cube01 d, ℝ)) (δ : ℝ) : ℝ :=
    sSup (Set.range fun p : (Fin d → Qset) × (Fin d → Qset) ↦
      if dist (qCoe p.1) (qCoe p.2) < 2 * δ then |f (qCoe p.1) - f (qCoe p.2)| else 0)
  have hmodW_bdd (f : C(Cube01 d, ℝ)) (δ : ℝ) :
      BddAbove (Set.range fun p : (Fin d → Qset) × (Fin d → Qset) ↦
        if dist (qCoe p.1) (qCoe p.2) < 2 * δ then |f (qCoe p.1) - f (qCoe p.2)| else 0) := by
    refine ⟨2 * ‖f‖, ?_⟩; rintro _ ⟨p, rfl⟩
    dsimp only; split_ifs
    · have h1 : |f (qCoe p.1)| ≤ ‖f‖ := by simpa [Real.norm_eq_abs] using f.norm_coe_le_norm _
      have h2 : |f (qCoe p.2)| ≤ ‖f‖ := by simpa [Real.norm_eq_abs] using f.norm_coe_le_norm _
      linarith [abs_sub (f (qCoe p.1)) (f (qCoe p.2))]
    · positivity
  have hmodW_bd (f : C(Cube01 d, ℝ)) {δ : ℝ} (hδ : 0 < δ) (u v : Cube01 d) (huv : dist u v ≤ δ) :
      |f u - f v| ≤ modW f δ := by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨δ₁, hδ₁, hfu⟩ := Metric.continuous_iff.mp f.continuous u (ε / 2) (half_pos hε)
    obtain ⟨δ₂, hδ₂, hfv⟩ := Metric.continuous_iff.mp f.continuous v (ε / 2) (half_pos hε)
    let r : ℝ := min (min δ₁ δ₂) (δ / 2)
    have hr : 0 < r := lt_min (lt_min hδ₁ hδ₂) (half_pos hδ)
    obtain ⟨q₁, hq₁⟩ := hq_dense u r hr
    obtain ⟨q₂, hq₂⟩ := hq_dense v r hr
    have hdist_q : dist (qCoe q₁) (qCoe q₂) < 2 * δ := by
      have h1 : dist (qCoe q₁) u < δ / 2 := hq₁.trans_le (min_le_right _ _)
      have h2 : dist (qCoe q₂) v < δ / 2 := hq₂.trans_le (min_le_right _ _)
      calc dist (qCoe q₁) (qCoe q₂)
          ≤ dist (qCoe q₁) u + dist u (qCoe q₂) := dist_triangle _ _ _
        _ ≤ dist (qCoe q₁) u + (dist u v + dist v (qCoe q₂)) :=
            add_le_add le_rfl (dist_triangle _ _ _)
        _ = dist (qCoe q₁) u + dist u v + dist (qCoe q₂) v := by rw [dist_comm v]; ring
        _ < δ / 2 + δ + δ / 2 := by linarith
        _ = 2 * δ := by ring
    have hq_le : |f (qCoe q₁) - f (qCoe q₂)| ≤ modW f δ := by
      have hmem := le_csSup (hmodW_bdd f δ) ⟨(q₁, q₂), rfl⟩
      simpa [hdist_q] using hmem
    have hfu1 : |f (qCoe q₁) - f u| < ε / 2 := by
      simpa [Real.dist_eq] using
        hfu (qCoe q₁) (hq₁.trans_le ((min_le_left _ _).trans (min_le_left _ _)))
    have hfv1 : |f (qCoe q₂) - f v| < ε / 2 := by
      simpa [Real.dist_eq] using
        hfv (qCoe q₂) (hq₂.trans_le ((min_le_left _ _).trans (min_le_right _ _)))
    have htri : |f u - f v| ≤
        |f u - f (qCoe q₁)| + |f (qCoe q₁) - f (qCoe q₂)| + |f (qCoe q₂) - f v| := by
      have heq : f u - f v =
          (f u - f (qCoe q₁)) + ((f (qCoe q₁) - f (qCoe q₂)) + (f (qCoe q₂) - f v)) := by ring
      linarith [heq ▸ abs_add_le (f u - f (qCoe q₁))
          ((f (qCoe q₁) - f (qCoe q₂)) + (f (qCoe q₂) - f v)),
        abs_add_le (f (qCoe q₁) - f (qCoe q₂)) (f (qCoe q₂) - f v)]
    rw [abs_sub_comm (f u) (f (qCoe q₁))] at htri
    linarith
  -- Now define the measurable scale δ_n(p) and measurable bound d_bound(n, p)!
  let δ_n (n : ℕ) (p : Ω n × Θ n) : ℝ :=
    (R_v n p.1 + ‖W_hat n p‖ + D_app n p + 1) / √(k n : ℝ)
  have hδn_meas (n : ℕ) : Measurable (δ_n n) :=
    ((((hRv_meas n).comp measurable_fst).add (continuous_norm.measurable.comp (hW_meas n))).add
      (hDapp_meas n)).add measurable_const |>.div_const _
  let bad_tie (n : ℕ) : Set (Ω n × Θ n) :=
    Prod.fst ⁻¹' {ω | ¬ (∀ i < k n, ∀ l < k n, ∀ j : Fin d,
      ((i ≠ l → X n i ω j ≠ X n l ω j) ∧ (X n i ω j ≤ X n l ω j ↔ U n i ω j ≤ U n l ω j)) ∧
      (U n i ω j : ℝ) ∈ Set.Ioo (0 : ℝ) 1)}
  have hbad_tie_meas (n : ℕ) : MeasurableSet (bad_tie n) := by
    have hset : {ω : Ω n | ∀ i < k n, ∀ l < k n, ∀ j : Fin d,
        ((i ≠ l → X n i ω j ≠ X n l ω j) ∧ (X n i ω j ≤ X n l ω j ↔ U n i ω j ≤ U n l ω j)) ∧
        (U n i ω j : ℝ) ∈ Set.Ioo (0 : ℝ) 1} =
        ⋂ i ∈ Finset.range (k n), ⋂ l ∈ Finset.range (k n), ⋂ j : Fin d,
          (({ω | i ≠ l → X n i ω j ≠ X n l ω j} ∩
            {ω | X n i ω j ≤ X n l ω j ↔ U n i ω j ≤ U n l ω j}) ∩
            {ω | (U n i ω j : ℝ) ∈ Set.Ioo (0 : ℝ) 1}) := by
      ext ω; simp [Finset.mem_range]
    change MeasurableSet (Prod.fst ⁻¹' {ω : Ω n | ∀ i < k n, ∀ l < k n, ∀ j : Fin d,
        ((i ≠ l → X n i ω j ≠ X n l ω j) ∧ (X n i ω j ≤ X n l ω j ↔ U n i ω j ≤ U n l ω j)) ∧
        (U n i ω j : ℝ) ∈ Set.Ioo (0 : ℝ) 1}ᶜ)
    refine MeasurableSet.preimage (MeasurableSet.compl ?_) measurable_fst
    rw [hset]
    refine Finset.measurableSet_biInter _ fun i hi ↦ Finset.measurableSet_biInter _ fun l hl ↦
      MeasurableSet.iInter fun j ↦ MeasurableSet.inter (MeasurableSet.inter ?_ ?_) ?_
    · by_cases hil : i = l
      · simp [hil]
      · simp only [hil, ne_eq, not_false_eq_true, true_implies]
        exact (measurableSet_eq_fun
          ((measurable_pi_apply j).comp (hX_meas n i (Finset.mem_range.mp hi)))
          ((measurable_pi_apply j).comp (hX_meas n l (Finset.mem_range.mp hl)))).compl
    · have hm1 : MeasurableSet {ω : Ω n | X n i ω j ≤ X n l ω j} :=
        measurableSet_le ((measurable_pi_apply j).comp (hX_meas n i (Finset.mem_range.mp hi)))
          ((measurable_pi_apply j).comp (hX_meas n l (Finset.mem_range.mp hl)))
      have hm2 : MeasurableSet {ω : Ω n | U n i ω j ≤ U n l ω j} :=
        measurableSet_le ((measurable_pi_apply j).comp (hU_meas n i (Finset.mem_range.mp hi)))
          ((measurable_pi_apply j).comp (hU_meas n l (Finset.mem_range.mp hl)))
      rw [show {ω : Ω n | X n i ω j ≤ X n l ω j ↔ U n i ω j ≤ U n l ω j} =
          ({ω | X n i ω j ≤ X n l ω j} ∩ {ω | U n i ω j ≤ U n l ω j}) ∪
          ({ω | X n i ω j ≤ X n l ω j}ᶜ ∩ {ω | U n i ω j ≤ U n l ω j}ᶜ) from by
        ext ω; simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_ofPred_eq]
        tauto]
      exact (hm1.inter hm2).union (hm1.compl.inter hm2.compl)
    · exact measurableSet_Ioo.preimage
        (continuous_subtype_val.measurable.comp ((measurable_pi_apply j).comp
          (hU_meas n i (Finset.mem_range.mp hi))))
  classical
  let d_bound (n : ℕ) (p : Ω n × Θ n) : ℝ :=
    if k n = 0 then 0
    else if p ∈ bad_tie n then (2 + M_D) * √(k n : ℝ)
    else 2 * D_app n p + modW (W_hat n p) (δ_n n p) +
      M_D * R_v n p.1 + (d : ℝ) * (R_v n p.1 + ‖W_hat n p‖ + D_app n p) * modD (δ_n n p)
  have hd_bound_meas (n : ℕ) : Measurable (d_bound n) := by
    by_cases hk0 : k n = 0
    · simp only [d_bound, hk0, ↓reduceIte]; exact measurable_const
    · simp only [d_bound, hk0, ↓reduceIte]
      refine Measurable.ite (hbad_tie_meas n) measurable_const ?_
      have hmodW_m : Measurable (fun p : Ω n × Θ n ↦ modW (W_hat n p) (δ_n n p)) := by
        refine measurable_sSup_countable_aux
          (fun q : (Fin d → Qset) × (Fin d → Qset) ↦ ?_) (fun p ↦ hmodW_bdd _ _)
        exact Measurable.ite
          (measurableSet_lt measurable_const (measurable_const.mul (hδn_meas n)))
          (continuous_abs.measurable.comp
            (((continuous_eval_const (qCoe q.1)).measurable.comp (hW_meas n)).sub
              ((continuous_eval_const (qCoe q.2)).measurable.comp (hW_meas n))))
          measurable_const
      have hmodD_m : Measurable (fun p : Ω n × Θ n ↦ modD (δ_n n p)) :=
        hmodD_mono.measurable.comp (hδn_meas n)
      exact ((((measurable_const.mul (hDapp_meas n)).add hmodW_m).add
        (measurable_const.mul ((hRv_meas n).comp measurable_fst))).add
        ((measurable_const.mul ((((hRv_meas n).comp measurable_fst).add
          (continuous_norm.measurable.comp (hW_meas n))).add (hDapp_meas n))).mul hmodD_m))
  refine hproj_prod.of_dist_le_measurable hd_bound_meas ?_ ?_
  · -- Pointwise distance bound
    intro n ⟨ω, θ⟩
    rw [dist_eq_norm]
    by_cases hk0 : k n = 0
    · simp only [d_bound, hk0, ↓reduceIte]
      have hzero : empiricalCopulaProcessLInf 0 (X n) C ω -
          ΦL (cubeEmpiricalProcessLInf 0 (U n) (cubeCdf μ) hμ_bd ω) = 0 := by
        ext u
        simp [ΦL, empCopulaProjOpLInf_apply, empiricalCopulaProcessLInf_apply,
          cubeEmpiricalProcessLInf_apply, cubeEmpiricalProcess_def]
      rw [hzero, norm_zero]
    · have hk1 : 1 ≤ k n := Nat.pos_of_ne_zero hk0
      simp only [d_bound, hk0, ↓reduceIte]
      by_cases hbad : (ω, θ) ∈ bad_tie n
      · simp only [hbad, ↓reduceIte]
        refine lp.norm_le_of_forall_le (by positivity) fun u ↦ ?_
        rw [lp.coeFn_sub, Pi.sub_apply, Real.norm_eq_abs]
        have h1 : |empiricalCopulaProcessLInf (k n) (X n) C ω u| ≤ √(k n : ℝ) := by
          rw [empiricalCopulaProcessLInf_apply]
          exact abs_empiricalCopulaProcess_le (k n) (X n) C ω u
        have h2 : |ΦL (cubeEmpiricalProcessLInf (k n) (U n) (cubeCdf μ) hμ_bd ω) u| ≤
            (1 + M_D) * √(k n : ℝ) := by
          rw [empCopulaProjOpLInf_apply]
          have hB (x : Cube01 d) :
              |cubeEmpiricalProcessLInf (k n) (U n) (cubeCdf μ) hμ_bd ω x| ≤ √(k n : ℝ) := by
            rw [cubeEmpiricalProcessLInf_apply, cubeEmpiricalProcess_def, abs_mul,
              abs_of_nonneg (Real.sqrt_nonneg _)]
            exact mul_le_of_le_one_right (Real.sqrt_nonneg _) (abs_le.mpr
              ⟨by linarith [cubeEmpiricalCdf_nonneg (k n) (U n) ω x, cubeCdf_le_one μ x],
               by linarith [cubeEmpiricalCdf_le_one (k n) (U n) ω x, cubeCdf_nonneg μ x]⟩)
          have hsum : |∑ i : Fin d, D i u *
              cubeEmpiricalProcessLInf (k n) (U n) (cubeCdf μ) hμ_bd ω
                (Function.update 1 i (u i))| ≤
              M_D * √(k n : ℝ) := by
            calc _ ≤ ∑ i : Fin d, |D i u| *
                  |cubeEmpiricalProcessLInf (k n) (U n) (cubeCdf μ) hμ_bd ω
                    (Function.update 1 i (u i))| := by
                    have := Finset.abs_sum_le_sum_abs (s := Finset.univ)
                      (f := fun i : Fin d ↦ D i u *
                        cubeEmpiricalProcessLInf (k n) (U n) (cubeCdf μ) hμ_bd ω
                          (Function.update 1 i (u i)))
                    simpa only [abs_mul] using this
              _ ≤ ∑ i : Fin d, ‖(⟨D i, hD.continuous_partial i⟩ : C(Cube01 d, ℝ))‖ * √(k n : ℝ) :=
                    Finset.sum_le_sum fun i _ ↦ mul_le_mul
                      (by
                        simpa [Real.norm_eq_abs] using
                          (⟨D i, hD.continuous_partial i⟩ : C(Cube01 d, ℝ)).norm_coe_le_norm u)
                      (hB _) (abs_nonneg _) (norm_nonneg _)
              _ = M_D * √(k n : ℝ) := (Finset.sum_mul _ _ _).symm
          have htri := abs_sub (cubeEmpiricalProcessLInf (k n) (U n) (cubeCdf μ) hμ_bd ω u)
            (∑ i : Fin d, D i u *
              cubeEmpiricalProcessLInf (k n) (U n) (cubeCdf μ) hμ_bd ω
                (Function.update 1 i (u i)))
          linarith [hB u]
        have htri := abs_sub (empiricalCopulaProcessLInf (k n) (X n) C ω u)
          (ΦL (cubeEmpiricalProcessLInf (k n) (U n) (cubeCdf μ) hμ_bd ω) u)
        linarith
      · simp only [hbad, ↓reduceIte]
        have hgood : ∀ i < k n, ∀ l < k n, ∀ j : Fin d,
            ((i ≠ l → X n i ω j ≠ X n l ω j) ∧ (X n i ω j ≤ X n l ω j ↔ U n i ω j ≤ U n l ω j)) ∧
            (U n i ω j : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := by
          by_contra hnot; exact hbad hnot
        have hdist_U : ∀ i < k n, ∀ l < k n, i ≠ l → ∀ j : Fin d, U n i ω j ≠ U n l ω j := by
          intro i hi l hl hil j heq
          have hle1 := (hgood i hi l hl j).1.2.mpr heq.le
          have hle2 := (hgood l hl i hi j).1.2.mpr heq.symm.le
          exact (hgood i hi l hl j).1.1 hil (le_antisymm hle1 hle2)
        have hrank_eq : ∀ i < k n,
            normCoordRank (k n) (fun l ↦ X n l ω) i =
              normCoordRank (k n) (fun l j ↦ (U n l ω j : ℝ)) i := by
          intro i hi
          ext j
          simp only [normCoordRank_coe_apply hk1]
          congr 2
          simp only [coordRank_def]
          refine Finset.sum_congr rfl fun l hl ↦ ?_
          have hiff : X n l ω j ≤ X n i ω j ↔ (U n l ω j : ℝ) ≤ (U n i ω j : ℝ) :=
            (hgood l (Finset.mem_range.mp hl) i hi j).1.2
          classical
          rw [Set.indicator_apply, Set.indicator_apply]
          simp [hiff]
        -- Helper: empiricalCopula (k n) (X n) ω u = cubeEmpiricalCdf (k n) U ω (empQuantileVec ...)
        have hecop_eq (u : Cube01 d) :
            empiricalCopula (k n) (X n) ω u =
              cubeEmpiricalCdf (k n) (fun i _ ↦ U n i ω) ()
                (empQuantileVec (k n) (fun l ↦ U n l ω) u) := by
          rw [empiricalCopula_apply, cubeEmpiricalCdf_def]
          have hsum_eq : ∑ i ∈ Finset.range (k n),
                cubeQuadrantIndicator u (normCoordRank (k n) (fun l ↦ X n l ω) i) =
              ∑ i ∈ Finset.range (k n),
                cubeQuadrantIndicator u (normCoordRank (k n) (fun l j ↦ (U n l ω j : ℝ)) i) :=
            Finset.sum_congr rfl fun i hi ↦ by rw [hrank_eq i (Finset.mem_range.mp hi)]
          rw [hsum_eq]
          have hq := cubeEmpiricalCdf_normCoordRank_eq_empQuantile
            (fun l ↦ U n l ω) hdist_U (fun i hi j ↦ (hgood i hi i hi j).2) u
          simpa only [cubeEmpiricalCdf_def] using hq
        have hsqrt_pos : 0 < √(k n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hk1)
        have hRv_nn : 0 ≤ R_v n ω := by
          refine le_trans (abs_nonneg _) (le_csSup ?_ ⟨(0, 0), rfl⟩)
          refine ⟨2 * √(k n : ℝ), ?_⟩; rintro _ ⟨⟨j, t⟩, rfl⟩
          have h1 : |(empQuantile (k n) (fun l ↦ U n l ω) j t : ℝ) - (t : ℝ)| ≤ 1 := abs_le.mpr
            ⟨by linarith [(empQuantile (k n) (fun l ↦ U n l ω) j t).2.1, t.2.2],
             by linarith [(empQuantile (k n) (fun l ↦ U n l ω) j t).2.2, t.2.1]⟩
          have h2 : |cubeEmpiricalProcess (k n) (U n) (cubeCdf μ) ω (Function.update 1 j t)| ≤
              √(k n : ℝ) := by
            rw [cubeEmpiricalProcess_def, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
            exact mul_le_of_le_one_right (Real.sqrt_nonneg _) (abs_le.mpr
              ⟨by linarith [cubeEmpiricalCdf_nonneg (k n) (U n) ω (Function.update 1 j t),
                  cubeCdf_le_one μ (Function.update 1 j t)],
               by linarith [cubeEmpiricalCdf_le_one (k n) (U n) ω (Function.update 1 j t),
                  cubeCdf_nonneg μ (Function.update 1 j t)]⟩)
          have h3 : |√(k n : ℝ) * ((empQuantile (k n) (fun l ↦ U n l ω) j t : ℝ) - (t : ℝ))| ≤
              √(k n : ℝ) := by
            rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
            exact mul_le_of_le_one_right (Real.sqrt_nonneg _) h1
          linarith [abs_add_le
            (√(k n : ℝ) * ((empQuantile (k n) (fun l ↦ U n l ω) j t : ℝ) - (t : ℝ)))
            (cubeEmpiricalProcess (k n) (U n) (cubeCdf μ) ω (Function.update 1 j t))]
        have hDapp_nn : 0 ≤ D_app n (ω, θ) := by
          refine le_trans (abs_nonneg _) (le_csSup ?_ ⟨0, rfl⟩)
          refine ⟨√(k n : ℝ) + ‖W_hat n (ω, θ)‖, ?_⟩; rintro _ ⟨x, rfl⟩
          have h1 : |cubeEmpiricalProcess (k n) (U n) (cubeCdf ((P n).map (U n 0))) ω x| ≤
              √(k n : ℝ) := by
            have : IsProbabilityMeasure ((P n).map (U n 0)) := hU0_prob n
            rw [cubeEmpiricalProcess_def, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
            exact mul_le_of_le_one_right (Real.sqrt_nonneg _) (abs_le.mpr
              ⟨by linarith [cubeEmpiricalCdf_nonneg (k n) (U n) ω x,
                    cubeCdf_le_one ((P n).map (U n 0)) x],
               by linarith [cubeEmpiricalCdf_le_one (k n) (U n) ω x,
                    cubeCdf_nonneg ((P n).map (U n 0)) x]⟩)
          have h2 : |W_hat n (ω, θ) x| ≤ ‖W_hat n (ω, θ)‖ := by
            simpa [Real.norm_eq_abs] using (W_hat n (ω, θ)).norm_coe_le_norm x
          linarith [abs_sub (cubeEmpiricalProcess (k n) (U n) (cubeCdf ((P n).map (U n 0))) ω x)
            (W_hat n (ω, θ) x)]
        have hδ_pos : 0 < δ_n n (ω, θ) := by
          dsimp only [δ_n]
          exact div_pos (by linarith [norm_nonneg (W_hat n (ω, θ))]) hsqrt_pos
        have hV_bd : ∀ (j : Fin d) (t : unitInterval),
            |√(k n : ℝ) * ((empQuantile (k n) (fun l ↦ U n l ω) j t : ℝ) - (t : ℝ)) +
              cubeEmpiricalProcess (k n) (fun i _ ↦ U n i ω) C () (Function.update 1 j t)| ≤
              R_v n ω := by
          intro j t
          have hC_eq : cubeCdf μ = C := funext (cubeCdf_unitProbMeasure C)
          have hbdd : BddAbove (Set.range fun p : Fin d × unitInterval ↦
              |√(k n : ℝ) * ((empQuantile (k n) (fun l ↦ U n l ω) p.1 p.2 : ℝ) - (p.2 : ℝ)) +
                cubeEmpiricalProcess (k n) (U n) (cubeCdf μ) ω (Function.update 1 p.1 p.2)|) := by
            refine ⟨2 * √(k n : ℝ), ?_⟩; rintro _ ⟨⟨j', t'⟩, rfl⟩
            have h1 : |(empQuantile (k n) (fun l ↦ U n l ω) j' t' : ℝ) - (t' : ℝ)| ≤ 1 := abs_le.mpr
              ⟨by linarith [(empQuantile (k n) (fun l ↦ U n l ω) j' t').2.1, t'.2.2],
               by linarith [(empQuantile (k n) (fun l ↦ U n l ω) j' t').2.2, t'.2.1]⟩
            have h2 : |cubeEmpiricalProcess (k n) (U n) (cubeCdf μ) ω (Function.update 1 j' t')| ≤
                √(k n : ℝ) := by
              rw [cubeEmpiricalProcess_def, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
              exact mul_le_of_le_one_right (Real.sqrt_nonneg _) (abs_le.mpr
                ⟨by linarith [cubeEmpiricalCdf_nonneg (k n) (U n) ω (Function.update 1 j' t'),
                    cubeCdf_le_one μ (Function.update 1 j' t')],
                 by linarith [cubeEmpiricalCdf_le_one (k n) (U n) ω (Function.update 1 j' t'),
                    cubeCdf_nonneg μ (Function.update 1 j' t')]⟩)
            have h3 : |√(k n : ℝ) * ((empQuantile (k n) (fun l ↦ U n l ω) j' t' : ℝ) - (t' : ℝ))| ≤
                √(k n : ℝ) := by
              rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
              exact mul_le_of_le_one_right (Real.sqrt_nonneg _) h1
            linarith [abs_add_le
              (√(k n : ℝ) * ((empQuantile (k n) (fun l ↦ U n l ω) j' t' : ℝ) - (t' : ℝ)))
              (cubeEmpiricalProcess (k n) (U n) (cubeCdf μ) ω (Function.update 1 j' t'))]
          have hmem : |√(k n : ℝ) * ((empQuantile (k n) (fun l ↦ U n l ω) j t : ℝ) - (t : ℝ)) +
              cubeEmpiricalProcess (k n) (U n) (cubeCdf μ) ω (Function.update 1 j t)| ≤
              R_v n ω := le_csSup hbdd ⟨(j, t), rfl⟩
          rw [← hC_eq]; simpa only [cubeEmpiricalProcess_def, cubeEmpiricalCdf_def] using hmem
        have hApp : ∀ x : Cube01 d,
            |cubeEmpiricalProcess (k n) (fun i _ ↦ U n i ω) C () x - W_hat n (ω, θ) x| ≤
              D_app n (ω, θ) := by
          intro x
          have hC_eq : cubeCdf ((P n).map (U n 0)) = C := by
            rw [hU_map n 0 hk1]; exact funext (cubeCdf_unitProbMeasure C)
          have hbdd : BddAbove (Set.range fun y : Cube01 d ↦
              |cubeEmpiricalProcess (k n) (U n) (cubeCdf ((P n).map (U n 0))) ω y -
                W_hat n (ω, θ) y|) := by
            refine ⟨√(k n : ℝ) + ‖W_hat n (ω, θ)‖, ?_⟩; rintro _ ⟨y, rfl⟩
            have h1 : |cubeEmpiricalProcess (k n) (U n) (cubeCdf ((P n).map (U n 0))) ω y| ≤
                √(k n : ℝ) := by
              have : IsProbabilityMeasure ((P n).map (U n 0)) := hU0_prob n
              rw [cubeEmpiricalProcess_def, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
              exact mul_le_of_le_one_right (Real.sqrt_nonneg _) (abs_le.mpr
                ⟨by linarith [cubeEmpiricalCdf_nonneg (k n) (U n) ω y,
                      cubeCdf_le_one ((P n).map (U n 0)) y],
                 by linarith [cubeEmpiricalCdf_le_one (k n) (U n) ω y,
                      cubeCdf_nonneg ((P n).map (U n 0)) y]⟩)
            have h2 : |W_hat n (ω, θ) y| ≤ ‖W_hat n (ω, θ)‖ := by
              simpa [Real.norm_eq_abs] using (W_hat n (ω, θ)).norm_coe_le_norm y
            linarith [abs_sub (cubeEmpiricalProcess (k n) (U n) (cubeCdf ((P n).map (U n 0))) ω y)
              (W_hat n (ω, θ) y)]
          have hmem : |cubeEmpiricalProcess (k n) (U n) (cubeCdf ((P n).map (U n 0))) ω x -
              W_hat n (ω, θ) x| ≤ D_app n (ω, θ) := le_csSup hbdd ⟨x, rfl⟩
          rw [← hC_eq]; simpa only [cubeEmpiricalProcess_def, cubeEmpiricalCdf_def] using hmem
        have hQ_dist : ∀ u : Cube01 d,
            dist (empQuantileVec (k n) (fun l ↦ U n l ω) u) u ≤ δ_n n (ω, θ) := by
          intro u
          rw [dist_pi_le_iff hδ_pos.le]
          intro j
          rw [empQuantileVec_apply, Subtype.dist_eq, Real.dist_eq]
          have hG_bd : |cubeEmpiricalProcess (k n) (fun i _ ↦ U n i ω) C ()
              (Function.update 1 j (u j))| ≤ ‖W_hat n (ω, θ)‖ + D_app n (ω, θ) := by
            have hW_bd : |W_hat n (ω, θ) (Function.update 1 j (u j))| ≤ ‖W_hat n (ω, θ)‖ := by
              simpa [Real.norm_eq_abs] using (W_hat n (ω, θ)).norm_coe_le_norm _
            have htri := abs_sub_le
              (cubeEmpiricalProcess (k n) (fun i _ ↦ U n i ω) C () (Function.update 1 j (u j)))
              (W_hat n (ω, θ) (Function.update 1 j (u j))) 0
            simp only [sub_zero] at htri
            linarith [hApp (Function.update 1 j (u j))]
          have htri := abs_add_le
            (√(k n : ℝ) * ((empQuantile (k n) (fun l ↦ U n l ω) j (u j) : ℝ) - (u j : ℝ)) +
              cubeEmpiricalProcess (k n) (fun i _ ↦ U n i ω) C () (Function.update 1 j (u j)))
            (-cubeEmpiricalProcess (k n) (fun i _ ↦ U n i ω) C () (Function.update 1 j (u j)))
          have heq : (√(k n : ℝ) * ((empQuantile (k n) (fun l ↦ U n l ω) j (u j) : ℝ) - (u j : ℝ)) +
              cubeEmpiricalProcess (k n) (fun i _ ↦ U n i ω) C () (Function.update 1 j (u j))) +
              (-cubeEmpiricalProcess (k n) (fun i _ ↦ U n i ω) C () (Function.update 1 j (u j))) =
              √(k n : ℝ) * ((empQuantile (k n) (fun l ↦ U n l ω) j (u j) : ℝ) - (u j : ℝ)) := by
            ring
          rw [heq, abs_neg, abs_mul, abs_of_nonneg hsqrt_pos.le] at htri
          have hmul : √(k n : ℝ) * |(empQuantile (k n) (fun l ↦ U n l ω) j (u j) : ℝ) - (u j : ℝ)| ≤
              R_v n ω + ‖W_hat n (ω, θ)‖ + D_app n (ω, θ) + 1 := by
            linarith [hV_bd j (u j)]
          exact (le_div_iff₀ hsqrt_pos).mpr (by linarith)
        have hbd_nn : 0 ≤ 2 * D_app n (ω, θ) + modW (W_hat n (ω, θ)) (δ_n n (ω, θ)) +
            M_D * R_v n ω +
            (d : ℝ) * (R_v n ω + ‖W_hat n (ω, θ)‖ + D_app n (ω, θ)) * modD (δ_n n (ω, θ)) := by
          have hmodW_nn : 0 ≤ modW (W_hat n (ω, θ)) (δ_n n (ω, θ)) :=
            (abs_nonneg _).trans (hmodW_bd (W_hat n (ω, θ)) hδ_pos 0 0
              (by rw [dist_self]; exact hδ_pos.le))
          have hmodD_nn : 0 ≤ modD (δ_n n (ω, θ)) :=
            (abs_nonneg _).trans (hmodD_bd (δ_n n (ω, θ)) 0 0 0
              (by rw [dist_self]; exact hδ_pos.le))
          have h1 : 0 ≤ R_v n ω + ‖W_hat n (ω, θ)‖ + D_app n (ω, θ) := by
            linarith [norm_nonneg (W_hat n (ω, θ))]
          positivity
        refine lp.norm_le_of_forall_le hbd_nn fun u ↦ ?_
        rw [lp.coeFn_sub, Pi.sub_apply, Real.norm_eq_abs, empiricalCopulaProcessLInf_apply,
          empiricalCopulaProcess_def, hecop_eq u, empCopulaProjOpLInf_apply]
        have hC_eq : cubeCdf μ = C := funext (cubeCdf_unitProbMeasure C)
        have hproj_eq :
            cubeEmpiricalProcessLInf (k n) (U n) (cubeCdf μ) hμ_bd ω u -
              ∑ i : Fin d, D i u *
                cubeEmpiricalProcessLInf (k n) (U n) (cubeCdf μ) hμ_bd ω
                  (Function.update 1 i (u i)) =
            cubeEmpiricalProcess (k n) (fun i _ ↦ U n i ω) C () u -
              ∑ i : Fin d, D i u *
                cubeEmpiricalProcess (k n) (fun i _ ↦ U n i ω) C ()
                  (Function.update 1 i (u i)) := by
          simp only [cubeEmpiricalProcessLInf_apply, cubeEmpiricalProcess_def, cubeEmpiricalCdf_def,
            hC_eq]
        rw [hproj_eq]
        exact abs_sub_proj_le_of_vervaat hD (fun l ↦ U n l ω) hδ_pos
          (hmodD_bd (δ_n n (ω, θ))) (hmodW_bd (W_hat n (ω, θ)) hδ_pos) hQ_dist hV_bd hApp
          (fun i v ↦ by
            simpa [Real.norm_eq_abs] using
              (⟨D i, hD.continuous_partial i⟩ : C(Cube01 d, ℝ)).norm_coe_le_norm v) u
  · -- Convergence in probability of d_bound n → 0
    intro ε hε
    rw [Metric.tendsto_nhds]; intro η hη
    have hTight : IsTightMeasureSet (Set.range fun n ↦ ((P n).prod (Q n)).map (W_hat n)) :=
      (tendstoInDistribution_continuousMap_iff_isTightMeasureSet_and_forall_finset.mp hW_dist).1
    obtain ⟨K, hK_comp, hK_compl⟩ :=
      (isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp hTight)
        (ENNReal.ofReal (η / 6)) (ENNReal.ofReal_pos.mpr (by positivity))
    obtain ⟨R₀, hR₀⟩ := hK_comp.isBounded.subset_closedBall (0 : C(Cube01 d, ℝ))
    let R : ℝ := max 1 (R₀ + 1)
    have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    have hK_norm : ∀ f ∈ K, ‖f‖ < R := fun f hf ↦ by
      have hle : ‖f‖ ≤ R₀ := by simpa [Metric.mem_closedBall, dist_zero_right] using hR₀ hf
      linarith [le_max_right 1 (R₀ + 1)]
    obtain ⟨t, ht_cov⟩ := hK_comp.elim_finite_subcover
      (fun g : C(Cube01 d, ℝ) ↦ Metric.ball g (ε / 12)) (fun _ ↦ Metric.isOpen_ball)
      (fun g _ ↦ Set.mem_iUnion.mpr ⟨g, Metric.mem_ball_self (by positivity)⟩)
    have ht_uc (g : C(Cube01 d, ℝ)) : ∃ δ > 0, ∀ s u : Cube01 d,
        dist s u < δ → dist (g s) (g u) < ε / 12 :=
      Metric.uniformContinuous_iff.mp
        (uniformContinuousOn_univ.mp
          (isCompact_univ.uniformContinuousOn_of_continuous g.continuous.continuousOn))
        (ε / 12) (by positivity)
    choose δ_fun hδ_pos hδ_bd using ht_uc
    let t' : Finset C(Cube01 d, ℝ) := insert 0 t
    let δ_W : ℝ := t'.inf' (Finset.insert_nonempty 0 t) δ_fun
    have hδW_pos : 0 < δ_W := (Finset.lt_inf'_iff _).mpr fun g _ ↦ hδ_pos g
    have hK_osc : ∀ f ∈ K, ∀ s u : Cube01 d, dist s u < δ_W → dist (f s) (f u) < ε / 4 := by
      intro f hf s u hsu
      obtain ⟨g, hg_mem, hfg⟩ := Set.mem_iUnion₂.mp (ht_cov hf)
      have hfg_lt : dist f g < ε / 12 := by simpa [Metric.mem_ball] using hfg
      have hfs : dist (f s) (g s) < ε / 12 :=
        (ContinuousMap.dist_apply_le_dist s).trans_lt hfg_lt
      have hfu : dist (g u) (f u) < ε / 12 := by
        rw [dist_comm]; exact (ContinuousMap.dist_apply_le_dist u).trans_lt hfg_lt
      have hgu : dist (g s) (g u) < ε / 12 :=
        hδ_bd g s u (hsu.trans_le (Finset.inf'_le δ_fun (Finset.mem_insert_of_mem hg_mem)))
      calc dist (f s) (f u)
          ≤ dist (f s) (g s) + dist (g s) (f u) := dist_triangle _ _ _
        _ ≤ dist (f s) (g s) + (dist (g s) (g u) + dist (g u) (f u)) :=
            add_le_add le_rfl (dist_triangle _ _ _)
        _ < ε / 12 + (ε / 12 + ε / 12) := by linarith
        _ = ε / 4 := by ring
    have hK_real (n : ℕ) : ((P n).prod (Q n)).real ((W_hat n) ⁻¹' Kᶜ) ≤ η / 6 := by
      rw [measureReal_def,
        ← Measure.map_apply (hW_meas n) hK_comp.isClosed.isOpen_compl.measurableSet]
      exact ENNReal.toReal_le_of_le_ofReal (by positivity) (hK_compl _ ⟨n, rfl⟩)
    have hP_R (n : ℕ) : ((P n).prod (Q n)).real {p | R ≤ ‖W_hat n p‖} ≤ η / 6 :=
      (measureReal_mono (s₂ := (W_hat n) ⁻¹' Kᶜ)
        (fun p hp ↦ Set.mem_preimage.mpr fun hmem ↦ (not_le_of_gt (hK_norm _ hmem)) hp)
        (measure_ne_top _ _)).trans (hK_real n)
    have hP_osc (n : ℕ) : ((P n).prod (Q n)).real {p | ∃ s t : Cube01 d,
        dist s t < δ_W ∧ ε / 4 ≤ dist (W_hat n p s) (W_hat n p t)} ≤ η / 6 := by
      refine (measureReal_mono (s₂ := (W_hat n) ⁻¹' Kᶜ) ?_ (measure_ne_top _ _)).trans (hK_real n)
      rintro p ⟨s, u, hsu, hge⟩
      exact Set.mem_preimage.mpr fun hmem ↦ (not_le_of_gt (hK_osc _ hmem s u hsu)) hge
    let c_v : ℝ := min 1 (ε / (4 * (M_D + 1)))
    have hcv_pos : 0 < c_v := lt_min zero_lt_one (by positivity)
    let c_app : ℝ := min 1 (ε / 16)
    have hcapp_pos : 0 < c_app := lt_min zero_lt_one (by positivity)
    let ω_D_target : ℝ := ε / (4 * ((d : ℝ) * (c_v + R + c_app) + 1))
    have hωD_pos : 0 < ω_D_target := by positivity
    obtain ⟨δ_D, hδD_pos, hδD_bd⟩ := hD_unif ω_D_target hωD_pos
    let δ_0 : ℝ := min (δ_W / 2) δ_D
    have hδ0_pos : 0 < δ_0 := lt_min (half_pos hδW_pos) hδD_pos
    have hsqrt_tend : Tendsto (fun n ↦ √(k n : ℝ)) atTop atTop :=
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp
        (tendsto_natCast_atTop_atTop.comp hk) |> fun h ↦ by
          simpa only [Function.comp_def, Real.sqrt_eq_rpow] using h
    have hdel_tend : Tendsto (fun n ↦ (c_v + R + c_app + 1) / √(k n : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hsqrt_tend
    filter_upwards [hk.eventually (eventually_ge_atTop 1),
      hdel_tend.eventually (gt_mem_nhds hδ0_pos),
      (hdisc c_app hcapp_pos).eventually (gt_mem_nhds (by positivity : 0 < η / 6)),
      (hvervaat c_v hcv_pos).eventually (gt_mem_nhds (by positivity : 0 < η / 6))] with
      n hk1 hdel_lt hdisc_lt hv_lt
    let P_big : Measure (Ω n × Θ n) := (P n).prod (Q n)
    have hmp : MeasurePreserving Prod.fst P_big (P n) := measurePreserving_fst
    let E_disc : Set (Ω n × Θ n) := {p | c_app ≤ D_app n p}
    let E_v : Set (Ω n × Θ n) := Prod.fst ⁻¹' {ω | c_v ≤ R_v n ω}
    let E_R : Set (Ω n × Θ n) := {p | R ≤ ‖W_hat n p‖}
    let E_osc : Set (Ω n × Θ n) := {p | ∃ s t : Cube01 d,
      dist s t < δ_W ∧ ε / 4 ≤ dist (W_hat n p s) (W_hat n p t)}
    have hsub : {p : Ω n × Θ n | ε ≤ d_bound n p} ⊆
        bad_tie n ∪ E_disc ∪ E_v ∪ E_R ∪ E_osc := by
      intro p hp
      by_cases h0 : p ∈ bad_tie n; · exact Or.inl (Or.inl (Or.inl (Or.inl h0)))
      by_cases h1 : p ∈ E_disc; · exact Or.inl (Or.inl (Or.inl (Or.inr h1)))
      by_cases h2 : p ∈ E_v; · exact Or.inl (Or.inl (Or.inr h2))
      by_cases h3 : p ∈ E_R; · exact Or.inl (Or.inr h3)
      by_cases h4 : p ∈ E_osc; · exact Or.inr h4
      exfalso
      have hk0 : k n ≠ 0 := by omega
      have hDapp_lt : D_app n p < c_app := not_le.mp h1
      have hRv_lt : R_v n p.1 < c_v := not_le.mp h2
      have hW_lt : ‖W_hat n p‖ < R := not_le.mp h3
      have hW_osc : ∀ s t : Cube01 d, dist s t < δ_W → |W_hat n p s - W_hat n p t| < ε / 4 := by
        intro s t hst
        have hnot : ¬ (∃ s t : Cube01 d,
            dist s t < δ_W ∧ ε / 4 ≤ dist (W_hat n p s) (W_hat n p t)) := h4
        push Not at hnot; simpa [Real.dist_eq] using hnot s t hst
      have hδ_lt : δ_n n p < δ_0 := by
        have hnum : R_v n p.1 + ‖W_hat n p‖ + D_app n p + 1 < c_v + R + c_app + 1 := by linarith
        exact (div_lt_div_of_pos_right hnum
          (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hk1))).trans hdel_lt
      have hmodW_le : modW (W_hat n p) (δ_n n p) ≤ ε / 4 := by
        refine csSup_le (Set.range_nonempty _) ?_
        rintro _ ⟨q, rfl⟩
        dsimp only; split_ifs with hq
        · have h2δ : 2 * δ_n n p < δ_W := by
            have := hδ_lt.trans_le (min_le_left _ _); linarith
          exact (hW_osc (qCoe q.1) (qCoe q.2) (hq.trans h2δ)).le
        · positivity
      have hmodD_lt : modD (δ_n n p) ≤ ω_D_target :=
        hmodD_le hωD_pos.le fun i u w hw ↦
          hδD_bd i u w (hw.trans (hδ_lt.le.trans (min_le_right _ _)))
      have hterm1 : 2 * D_app n p < ε / 8 := by
        have : c_app ≤ ε / 16 := min_le_right _ _
        linarith
      have hterm3 : M_D * R_v n p.1 < ε / 4 := by
        have hcv_le : c_v ≤ ε / (4 * (M_D + 1)) := min_le_right _ _
        have h1 : M_D * R_v n p.1 ≤ M_D * c_v := mul_le_mul_of_nonneg_left hRv_lt.le hM_D_nn
        have h2 : M_D * c_v ≤ M_D * (ε / (4 * (M_D + 1))) :=
          mul_le_mul_of_nonneg_left hcv_le hM_D_nn
        have h3 : M_D * (ε / (4 * (M_D + 1))) < ε / 4 := by
          have hpos : 0 < 4 * (M_D + 1) := by positivity
          rw [mul_div_assoc', div_lt_div_iff₀ hpos zero_lt_four]
          nlinarith
        linarith
      have hterm4 : (d : ℝ) * (R_v n p.1 + ‖W_hat n p‖ + D_app n p) * modD (δ_n n p) < ε / 4 := by
        have h1 : (d : ℝ) * (R_v n p.1 + ‖W_hat n p‖ + D_app n p) <
            (d : ℝ) * (c_v + R + c_app) + 1 := by
          have : (d : ℝ) * (R_v n p.1 + ‖W_hat n p‖ + D_app n p) ≤
              (d : ℝ) * (c_v + R + c_app) :=
            mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg d)
          linarith
        have hsum_nn : 0 ≤ (d : ℝ) * (R_v n p.1 + ‖W_hat n p‖ + D_app n p) := by
          have hRv_nn : 0 ≤ R_v n p.1 := by
            refine le_trans (abs_nonneg _) (le_csSup ?_ ⟨(0, 0), rfl⟩)
            refine ⟨2 * √(k n : ℝ), ?_⟩; rintro _ ⟨⟨j, t⟩, rfl⟩
            have ha : |(empQuantile (k n) (fun l ↦ U n l p.1) j t : ℝ) - (t : ℝ)| ≤ 1 := abs_le.mpr
              ⟨by linarith [(empQuantile (k n) (fun l ↦ U n l p.1) j t).2.1, t.2.2],
               by linarith [(empQuantile (k n) (fun l ↦ U n l p.1) j t).2.2, t.2.1]⟩
            have hb : |cubeEmpiricalProcess (k n) (U n) (cubeCdf μ) p.1 (Function.update 1 j t)| ≤
                √(k n : ℝ) := by
              rw [cubeEmpiricalProcess_def, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
              exact mul_le_of_le_one_right (Real.sqrt_nonneg _) (abs_le.mpr
                ⟨by linarith [cubeEmpiricalCdf_nonneg (k n) (U n) p.1 (Function.update 1 j t),
                    cubeCdf_le_one μ (Function.update 1 j t)],
                 by linarith [cubeEmpiricalCdf_le_one (k n) (U n) p.1 (Function.update 1 j t),
                    cubeCdf_nonneg μ (Function.update 1 j t)]⟩)
            have hc : |√(k n : ℝ) * ((empQuantile (k n) (fun l ↦ U n l p.1) j t : ℝ) - (t : ℝ))| ≤
                √(k n : ℝ) := by
              rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
              exact mul_le_of_le_one_right (Real.sqrt_nonneg _) ha
            linarith [abs_add_le
              (√(k n : ℝ) * ((empQuantile (k n) (fun l ↦ U n l p.1) j t : ℝ) - (t : ℝ)))
              (cubeEmpiricalProcess (k n) (U n) (cubeCdf μ) p.1 (Function.update 1 j t))]
          have hDapp_nn : 0 ≤ D_app n p := by
            refine le_trans (abs_nonneg _) (le_csSup ?_ ⟨0, rfl⟩)
            refine ⟨√(k n : ℝ) + ‖W_hat n p‖, ?_⟩; rintro _ ⟨x, rfl⟩
            have ha : |cubeEmpiricalProcess (k n) (U n) (cubeCdf ((P n).map (U n 0))) p.1 x| ≤
                √(k n : ℝ) := by
              have : IsProbabilityMeasure ((P n).map (U n 0)) := hU0_prob n
              rw [cubeEmpiricalProcess_def, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
              exact mul_le_of_le_one_right (Real.sqrt_nonneg _) (abs_le.mpr
                ⟨by linarith [cubeEmpiricalCdf_nonneg (k n) (U n) p.1 x,
                      cubeCdf_le_one ((P n).map (U n 0)) x],
                 by linarith [cubeEmpiricalCdf_le_one (k n) (U n) p.1 x,
                      cubeCdf_nonneg ((P n).map (U n 0)) x]⟩)
            have hb : |W_hat n p x| ≤ ‖W_hat n p‖ := by
              simpa [Real.norm_eq_abs] using (W_hat n p).norm_coe_le_norm x
            linarith [abs_sub (cubeEmpiricalProcess (k n) (U n) (cubeCdf ((P n).map (U n 0))) p.1 x)
              (W_hat n p x)]
          have : 0 ≤ R_v n p.1 + ‖W_hat n p‖ + D_app n p := by linarith [norm_nonneg (W_hat n p)]
          positivity
        calc (d : ℝ) * (R_v n p.1 + ‖W_hat n p‖ + D_app n p) * modD (δ_n n p)
            ≤ (d : ℝ) * (R_v n p.1 + ‖W_hat n p‖ + D_app n p) * ω_D_target :=
              mul_le_mul_of_nonneg_left hmodD_lt hsum_nn
          _ < ((d : ℝ) * (c_v + R + c_app) + 1) * ω_D_target :=
              mul_lt_mul_of_pos_right h1 hωD_pos
          _ = ε / 4 := by
              dsimp only [ω_D_target]
              have hden : (d : ℝ) * (c_v + R + c_app) + 1 ≠ 0 := by positivity
              field_simp [hden]
      have hdb : d_bound n p = 2 * D_app n p + modW (W_hat n p) (δ_n n p) +
          M_D * R_v n p.1 + (d : ℝ) * (R_v n p.1 + ‖W_hat n p‖ + D_app n p) * modD (δ_n n p) := by
        simp [d_bound, hk0, h0]
      have hge : ε ≤ d_bound n p := hp
      linarith
    -- Show P_big.real (bad_tie n) = 0
    have hbad_zero : P_big.real (bad_tie n) = 0 := by
      have hmap_j : ∀ i < k n, ∀ j : Fin d,
          (P n).map (fun ω ↦ X n i ω j) = π.map (fun x ↦ x j) := fun i hi j ↦ by
        rw [show (fun ω ↦ X n i ω j) = (fun x : Fin d → ℝ ↦ x j) ∘ X n i from rfl,
          ← Measure.map_map (measurable_pi_apply j) (hX_meas n i hi), hmap n i hi]
      have hpair_j : ∀ i < k n, ∀ l < k n, i ≠ l →
          ∀ j : Fin d, IndepFun (fun ω ↦ X n i ω j) (fun ω ↦ X n l ω j) (P n) := by
        intro i hi l hl hil j
        have hne : (⟨i, Finset.mem_range.mpr hi⟩ : Finset.range (k n)) ≠
            ⟨l, Finset.mem_range.mpr hl⟩ := fun h ↦ hil (congrArg Subtype.val h)
        exact ((hindep n).indepFun hne).comp (measurable_pi_apply j) (measurable_pi_apply j)
      have hae1 := ae_pair_ne_and_cdf_le_iff_le (k n) (hX_meas n) hmap_j hpair_j
      have hae_good : ∀ᵐ ω ∂(P n), ∀ i < k n, ∀ l < k n, ∀ j : Fin d,
          ((i ≠ l → X n i ω j ≠ X n l ω j) ∧ (X n i ω j ≤ X n l ω j ↔ U n i ω j ≤ U n l ω j)) ∧
          (U n i ω j : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := by
        filter_upwards [hae1] with ω h1 i hi l hl j
        refine ⟨⟨fun hil ↦ ((h1 i hi l hl j).1 hil).1, ?_⟩, ?_⟩
        · simpa only [U, hi, hl, ↓reduceIte, T, ← Subtype.coe_le_coe, coe_cdfUnit] using
            (h1 l hl i hi j).2.2
        · simpa only [U, hi, ↓reduceIte, T, coe_cdfUnit] using (h1 i hi l hl j).2.1
      rw [measureReal_def, hmp.measure_preimage (NullMeasurableSet.of_null (ae_iff.mp hae_good)),
        ae_iff.mp hae_good, ENNReal.toReal_zero]
    have hdisc_real : P_big.real E_disc < η / 6 := by
      simpa [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg, E_disc] using hdisc_lt
    have hv_real : P_big.real E_v < η / 6 := by
      rw [measureReal_def, hmp.measure_preimage
        (measurableSet_le measurable_const (hRv_meas n)).nullMeasurableSet, ← measureReal_def]
      simpa [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg] using hv_lt
    have hreal_lt : P_big.real {p : Ω n × Θ n | ε ≤ d_bound n p} < η := by
      have h1 := (measureReal_mono hsub (measure_ne_top P_big _)).trans
        ((measureReal_union_le _ _).trans (add_le_add
          ((measureReal_union_le _ _).trans (add_le_add
            ((measureReal_union_le _ _).trans (add_le_add
              (measureReal_union_le _ _) le_rfl)) le_rfl)) le_rfl))
      linarith [hP_R n, hP_osc n]
    simpa [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg] using hreal_lt

/-- **Non-vacuity witness** for `tendstoWeaklyLInf_empiricalCopulaProcess`: in every dimension
`d ≥ 1`, an i.i.d. array drawn from the `d`-dimensional independence copula satisfies all
hypotheses of Tsukahara's empirical copula weak convergence theorem. -/
theorem exists_tendstoWeaklyLInf_empiricalCopulaProcess_indep (d : ℕ) [NeZero d] :
    ∃ (Ω : ℕ → Type) (_ : ∀ n, MeasurableSpace (Ω n)) (P : (n : ℕ) → Measure (Ω n))
      (_ : ∀ n, IsProbabilityMeasure (P n)) (X : (n : ℕ) → ℕ → Ω n → (Fin d → ℝ))
      (D : Fin d → Cube01 d → ℝ)
      (hD : HasContinuousPartialDerivs
        (multivariateSklarCopula (MultivariateCopula.indep d).measure) D),
      TendstoWeaklyLInf
        (fun n ω ↦ empiricalCopulaProcessLInf (n + 1) (X n)
          (multivariateSklarCopula (MultivariateCopula.indep d).measure) ω)
        P (empCopulaLimitLaw
          (multivariateSklarCopula (MultivariateCopula.indep d).measure) D hD) := by
  let π : Measure (Fin d → ℝ) := (MultivariateCopula.indep d).measure
  let Ω (n : ℕ) : Type := Fin (n + 1) → (Fin d → ℝ)
  let P (n : ℕ) : Measure (Ω n) := Measure.pi fun _ : Fin (n + 1) ↦ π
  let X (n : ℕ) (i : ℕ) (ω : Ω n) : Fin d → ℝ :=
    if hi : i < n + 1 then ω ⟨i, hi⟩ else 0
  let D : Fin d → Cube01 d → ℝ := fun i u ↦ ∏ j ∈ Finset.univ.erase i, (u j : ℝ)
  have hD : HasContinuousPartialDerivs (multivariateSklarCopula π) D := by
    rw [multivariateSklarCopula_measure]
    exact hasContinuousPartialDerivs_indep d
  refine ⟨Ω, inferInstance, P, inferInstance, X, D, hD, ?_⟩
  have hk : Tendsto (fun n : ℕ ↦ n + 1) atTop atTop := tendsto_add_atTop_nat 1
  have hX_meas : ∀ n, ∀ i < n + 1, Measurable (X n i) := fun n i hi ↦ by
    simp only [X, hi, ↓reduceDIte]; exact measurable_pi_apply (⟨i, hi⟩ : Fin (n + 1))
  have hindep : ∀ n, iIndepFun ((Finset.range (n + 1)).restrict (X n)) (P n) := by
    intro n
    have hbase : iIndepFun (fun (i : Fin (n + 1)) (ω : Ω n) ↦ ω i) (P n) :=
      iIndepFun_pi fun _ ↦ aemeasurable_id
    let e : {i // i ∈ Finset.range (n + 1)} ≃ Fin (n + 1) :=
      { toFun := fun i ↦ ⟨i.1, Finset.mem_range.mp i.2⟩
        invFun := fun i ↦ ⟨i.1, Finset.mem_range.mpr i.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    have hcomp := hbase.precomp e.injective
    refine hcomp.congr fun i ↦ Eventually.of_forall fun ω ↦ ?_
    have hi : i.1 < n + 1 := Finset.mem_range.mp i.2
    simp only [Finset.restrict_def, X, e, Equiv.coe_fn_mk, hi, ↓reduceDIte]
  have hmap : ∀ n, ∀ i < n + 1, (P n).map (X n i) = π := fun n i hi ↦ by
    simp only [X, hi, ↓reduceDIte]
    exact (measurePreserving_eval (fun _ : Fin (n + 1) ↦ π) ⟨i, hi⟩).map_eq
  exact tendstoWeaklyLInf_empiricalCopulaProcess hk hX_meas hindep hmap hD

end EmpiricalCopulaWeakLimit

end ProbabilityTheory
