module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Tactic
public import PaperLib.NumberTheory.Sieve.MaynardTaoFdn.MultidimSelbergWeights
public import PaperLib.NumberTheory.Sieve.MaynardTaoFdn.MultidimSelbergWeightsCore1
public import PaperLib.NumberTheory.Sieve.MaynardTaoFdn.MaynardSimplexRatioCore1

@[expose] public section

/-!
# Maynard-Tao Simplex Integrals and Explicit Variational Lower Bounds

This module formalizes the multidimensional simplex integrals `I_k(F)` and `J_k^{(m)}(F)`
associated with the Maynard-Tao sieve, connects them to the diagonalized multidimensional
Selberg sieve quadratic forms `quadFormS1` and `quadFormS2`, and proves unconditional lower
bounds on the variational supremum `M_k = sup (∑_m J_k^{(m)}(F) / I_k(F))`, including:
- the universal upper bound `simplexRatio k F ≤ k`,
- the constant-function lower bound `2k / (k + 1) ≤ M_k`,
- a general Chebyshev lower bound for product test functions `F(t) = ∏_i g(t_i)`,
- the asymptotic lower bound `log k - 2 log log k - 2 ≤ M_k` for all `k ≥ 2`,
- the explicit threshold `4 < M_k` for all `k ≥ 100000`, and `M_k → ∞` as `k → ∞`.
-/

namespace PaperLib.NumberTheory.Sieve.MaynardTaoFdn.MaynardSimplexRatio

open MeasureTheory
open PaperLib.NumberTheory.Sieve.MaynardTaoFdn.MultidimSelbergWeights

/-! ### Standard Simplex and Maynard-Tao Integrals -/

private lemma simplexIntegralJ_prodTestFn_ge {k : ℕ} (m : Fin k) {T : ℝ} {g : ℝ → ℝ}
    (hg : IsProductFactor T g)
    (hμ : ((k - 1 : ℕ) : ℝ) * factorMean T g < 1 - T) :
    (∫ t in (0 : ℝ)..T, g t) ^ 2 * (factorNormSq T g) ^ (k - 1) *
      (1 - ((k - 1 : ℕ) : ℝ) * factorVar T g /
        (1 - T - ((k - 1 : ℕ) : ℝ) * factorMean T g) ^ 2) ≤
      simplexIntegralJ k m (prodTestFn k g) := by
  rcases hg with ⟨hT, hg_meas, hg_nonneg, hg_supp, ⟨C, hg_bdd⟩, hγ_pos⟩
  let ι := {i : Fin k // i ≠ m}
  have hcard : Fintype.card ι = k - 1 := by
    dsimp only [ι]
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, Fintype.card_fin]
  let C₀ : ℝ := max C 0
  have hC₀_nonneg : 0 ≤ C₀ := le_max_right C 0
  have hg_le : ∀ t : ℝ, 0 ≤ t → g t ≤ C₀ := by
    intro t ht
    by_cases htT : t ≤ T
    · exact (hg_bdd t ⟨ht, htT⟩).trans (le_max_left C 0)
    · rw [hg_supp t (lt_of_not_ge htT)]
      exact hC₀_nonneg
  let g₀ : ℝ → ℝ := Set.indicator (Set.Ici 0) g
  have hg₀_meas : Measurable g₀ := hg_meas.indicator measurableSet_Ici
  have hg₀_int : ∀ a b : ℝ, IntervalIntegrable g₀ volume a b := by
    intro a b
    rw [intervalIntegrable_iff]
    refine (integrableOn_const (C := C₀) (hs := by simp [Real.volume_uIoc])).mono'
      hg₀_meas.aestronglyMeasurable ?_
    filter_upwards with t
    by_cases ht : 0 ≤ t
    · simp only [g₀, Set.indicator_of_mem (Set.mem_Ici.mpr ht), Real.norm_eq_abs,
        abs_of_nonneg (hg_nonneg t)]
      exact hg_le t ht
    · simp [g₀, Set.indicator_of_notMem (show t ∉ Set.Ici (0 : ℝ) from ht), hC₀_nonneg]
  have hg_eq_g₀ : ∀ a : ℝ, 0 ≤ a → ∫ u in (0 : ℝ)..a, g u = ∫ u in (0 : ℝ)..a, g₀ u := by
    intro a ha
    rw [intervalIntegral.integral_of_le ha, intervalIntegral.integral_of_le ha]
    refine setIntegral_congr_fun measurableSet_Ioc fun u hu => ?_
    simp [g₀, Set.indicator_of_mem (Set.mem_Ici.mpr (le_of_lt hu.1))]
  have hmarg_eq : ∀ x : ι → ℝ,
      simplexMarginal k m (prodTestFn k g) x =
        (∫ u in (0 : ℝ)..(1 - ∑ i : ι, x i), g u) * ∏ i : ι, g (x i) := by
    intro x
    unfold simplexMarginal prodTestFn
    have hpt : ∀ u : ℝ, (∏ i : Fin k, g (insertCoord m x u i)) = g u * ∏ i : ι, g (x i) := by
      intro u
      rw [Fintype.prod_eq_mul_prod_subtype_ne _ m]
      congr 1
      · simp [insertCoord]
      · refine Finset.prod_congr rfl fun i _ => ?_
        simp [insertCoord, i.2]
    simp_rw [hpt]
    exact intervalIntegral.integral_mul_const _ _
  let box : Set (ι → ℝ) := Set.pi Set.univ (fun _ : ι => Set.Icc (0 : ℝ) T)
  let S : Set (ι → ℝ) := {x ∈ box | ∑ i : ι, x i ≤ 1 - T}
  let B : Set (ι → ℝ) := {x ∈ box | 1 - T < ∑ i : ι, x i}
  have hbox_meas : MeasurableSet box := MeasurableSet.univ_pi fun _ => measurableSet_Icc
  have hS_meas : MeasurableSet S :=
    hbox_meas.inter (measurableSet_le (Finset.measurable_sum _ fun i _ => measurable_pi_apply i)
      measurable_const)
  have hB_meas : MeasurableSet B :=
    hbox_meas.inter (measurableSet_lt measurable_const
      (Finset.measurable_sum _ fun i _ => measurable_pi_apply i))
  have hS_sub_slice : S ⊆ sliceSimplex k m := by
    intro x hx
    refine ⟨fun i => (hx.1 i (Set.mem_univ i)).1, ?_⟩
    linarith [hx.2]
  have hslice_sub_cube : sliceSimplex k m ⊆ Set.pi Set.univ (fun _ : ι => Set.Icc (0 : ℝ) 1) := by
    intro x hx i _
    refine ⟨hx.1 i, ?_⟩
    have hle : x i ≤ ∑ j : ι, x j :=
      Finset.single_le_sum (fun j _ => hx.1 j) (Finset.mem_univ i)
    linarith [hx.2]
  have hslice_vol : volume (sliceSimplex k m) < ⊤ := by
    refine lt_of_le_of_lt (measure_mono hslice_sub_cube) ?_
    rw [volume_pi_pi]
    simp [Real.volume_Icc]
  have hbox_vol : volume box < ⊤ := by
    rw [volume_pi_pi]
    exact ENNReal.prod_lt_top fun _ _ => by simp [Real.volume_Icc]
  have hprod_meas : Measurable (fun x : ι → ℝ => ∏ i : ι, (g (x i)) ^ 2) :=
    Finset.measurable_prod _ fun i _ => (hg_meas.comp (measurable_pi_apply i)).pow_const 2
  have hprod_nonneg : ∀ x : ι → ℝ, 0 ≤ ∏ i : ι, (g (x i)) ^ 2 :=
    fun x => Finset.prod_nonneg fun i _ => sq_nonneg _
  have hprod_int_box : IntegrableOn (fun x : ι → ℝ => ∏ i : ι, (g (x i)) ^ 2) box volume := by
    refine (integrableOn_const (C := C₀ ^ (2 * Fintype.card ι)) (hs := hbox_vol.ne)).mono'
      hprod_meas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem hbox_meas] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (hprod_nonneg x)]
    calc ∏ i : ι, (g (x i)) ^ 2
        ≤ ∏ _i : ι, C₀ ^ 2 := by
          refine Finset.prod_le_prod₀ (fun i _ => sq_nonneg _) fun i _ => ?_
          exact pow_le_pow_left₀ (hg_nonneg _) (hg_le (x i) (hx i (Set.mem_univ i)).1) 2
      _ = C₀ ^ (2 * Fintype.card ι) := by
          rw [Finset.prod_const, Finset.card_univ, ← pow_mul]
  have hmarg_sq_int : IntegrableOn
      (fun x : ι → ℝ => (simplexMarginal k m (prodTestFn k g) x) ^ 2)
      (sliceSimplex k m) volume := by
    have hprim_cont : Continuous (fun a : ℝ => ∫ u in (0 : ℝ)..a, g₀ u) :=
      intervalIntegral.continuous_primitive hg₀_int 0
    have haux_meas : Measurable (fun x : ι → ℝ =>
        ((∫ u in (0 : ℝ)..(1 - ∑ i : ι, x i), g₀ u) * ∏ i : ι, g (x i)) ^ 2) := by
      refine (Measurable.mul ?_ ?_).pow_const 2
      · exact hprim_cont.measurable.comp
          (measurable_const.sub (Finset.measurable_sum _ fun i _ => measurable_pi_apply i))
      · exact Finset.measurable_prod _ fun i _ => hg_meas.comp (measurable_pi_apply i)
    have hslice_meas : MeasurableSet (sliceSimplex k m) := by
      have heq : sliceSimplex k m =
          (⋂ i : ι, {x : ι → ℝ | (0 : ℝ) ≤ x i}) ∩ {x : ι → ℝ | ∑ i : ι, x i ≤ 1} := by
        ext x
        simp only [sliceSimplex, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]
        rfl
      rw [heq]
      exact (MeasurableSet.iInter fun i =>
        measurableSet_le measurable_const (measurable_pi_apply i)).inter
        (measurableSet_le (Finset.measurable_sum _ fun i _ => measurable_pi_apply i)
          measurable_const)
    have hae_eq : (fun x : ι
        → ℝ => (simplexMarginal k m (prodTestFn k g) x) ^ 2) =ᵐ[volume.restrict (sliceSimplex k m)]
        (fun x : ι → ℝ => ((∫ u in (0 : ℝ)..(1 - ∑ i : ι, x i), g₀ u) * ∏ i : ι, g (x i)) ^ 2) := by
      filter_upwards [ae_restrict_mem hslice_meas] with x hx
      rw [hmarg_eq x, hg_eq_g₀ (1 - ∑ i : ι, x i) (by linarith [hx.2])]
    refine (integrableOn_const (C := (C₀ * C₀ ^ Fintype.card ι) ^ 2) (hs := hslice_vol.ne)).mono'
      (haux_meas.aestronglyMeasurable.congr hae_eq.symm) ?_
    filter_upwards [ae_restrict_mem hslice_meas] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), hmarg_eq x]
    have ha0 : 0 ≤ 1 - ∑ i : ι, x i := by linarith [hx.2]
    have ha1 : 1 - ∑ i : ι, x i ≤ 1 := by
      have : 0 ≤ ∑ i : ι, x i := Finset.sum_nonneg fun i _ => hx.1 i
      linarith
    have hint_nonneg : 0 ≤ ∫ u in (0 : ℝ)..(1 - ∑ i : ι, x i), g u := by
      rw [hg_eq_g₀ _ ha0]
      exact intervalIntegral.integral_nonneg ha0 fun u hu => by
        simp [g₀, Set.indicator_of_mem (Set.mem_Ici.mpr hu.1), hg_nonneg u]
    have hint_le : ∫ u in (0 : ℝ)..(1 - ∑ i : ι, x i), g u ≤ C₀ := by
      rw [hg_eq_g₀ _ ha0]
      calc ∫ u in (0 : ℝ)..(1 - ∑ i : ι, x i), g₀ u
          ≤ ∫ _u in (0 : ℝ)..(1 - ∑ i : ι, x i), C₀ := by
            refine intervalIntegral.integral_mono_on ha0 (hg₀_int _ _) intervalIntegrable_const
              fun u hu => ?_
            simp [g₀, Set.indicator_of_mem (Set.mem_Ici.mpr hu.1), hg_le u hu.1]
        _ = (1 - ∑ i : ι, x i) * C₀ := by simp
        _ ≤ 1 * C₀ := mul_le_mul_of_nonneg_right ha1 hC₀_nonneg
        _ = C₀ := one_mul _
    have hprod_le : ∏ i : ι, g (x i) ≤ C₀ ^ Fintype.card ι := by
      calc ∏ i : ι, g (x i)
          ≤ ∏ _i : ι, C₀
              := Finset.prod_le_prod₀ (fun i _ => hg_nonneg _) fun i _ => hg_le (x i) (hx.1 i)
        _ = C₀ ^ Fintype.card ι := by simp
    have hprod_nn : 0 ≤ ∏ i : ι, g (x i) := Finset.prod_nonneg fun i _ => hg_nonneg _
    exact pow_le_pow_left₀ (mul_nonneg hint_nonneg hprod_nn)
      (mul_le_mul hint_le hprod_le hprod_nn hC₀_nonneg) 2
  have hS_le_J : ∫ x in S, (simplexMarginal k m (prodTestFn k g) x) ^ 2 ≤
      simplexIntegralJ k m (prodTestFn k g) := by
    unfold simplexIntegralJ
    exact setIntegral_mono_set hmarg_sq_int (ae_of_all _ fun _ => sq_nonneg _)
      (Filter.Eventually.of_forall hS_sub_slice)
  have hS_eq : ∫ x in S, (simplexMarginal k m (prodTestFn k g) x) ^ 2 =
      (∫ u in (0 : ℝ)..T, g u) ^ 2 * ∫ x in S, ∏ i : ι, (g (x i)) ^ 2 := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun hS_meas fun x hx => ?_
    rw [hmarg_eq x, mul_pow, ← Finset.prod_pow]
    congr 2
    have hT_le : T ≤ 1 - ∑ i : ι, x i := by linarith [hx.2]
    rw [hg_eq_g₀ (1 - ∑ i : ι, x i) (le_trans (le_of_lt hT) hT_le), hg_eq_g₀ T (le_of_lt hT)]
    rw [← intervalIntegral.integral_add_adjacent_intervals (hg₀_int 0 T) (hg₀_int T (1 - ∑ i : ι,
        x i))]
    have hzero : ∫ u in T..(1 - ∑ i : ι, x i), g₀ u = 0 := by
      rw [intervalIntegral.integral_of_le hT_le]
      refine setIntegral_eq_zero_of_forall_eq_zero fun u hu => ?_
      have hu0 : 0 ≤ u := le_trans (le_of_lt hT) (le_of_lt hu.1)
      simp [g₀, Set.indicator_of_mem (Set.mem_Ici.mpr hu0), hg_supp u hu.1]
    rw [hzero, add_zero]
  have hbox_eq_union : box = S ∪ B := by
    ext x
    simp only [S, B, Set.mem_union, Set.mem_ofPred_eq]
    constructor
    · intro hx
      rcases le_or_gt (∑ i : ι, x i) (1 - T) with h | h
      · exact Or.inl ⟨hx, h⟩
      · exact Or.inr ⟨hx, h⟩
    · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
  have hSB_disj : Disjoint S B := by
    rw [Set.disjoint_left]
    intro x hxS hxB
    linarith [hxS.2, hxB.2]
  have hbox_split : ∫ x in box, ∏ i : ι, (g (x i)) ^ 2 =
      (∫ x in S, ∏ i : ι, (g (x i)) ^ 2) + ∫ x in B, ∏ i : ι, (g (x i)) ^ 2 := by
    rw [hbox_eq_union]
    exact setIntegral_union hSB_disj hB_meas
      (hprod_int_box.mono_set (fun x hx => hx.1))
      (hprod_int_box.mono_set (fun x hx => hx.1))
  have hbox_val : ∫ x in box, ∏ i : ι, (g (x i)) ^ 2 = (factorNormSq T g) ^ (k - 1) := by
    rw [integral_box_prod (Set.Icc (0 : ℝ) T) measurableSet_Icc (fun t => (g t) ^ 2), hcard]
    congr 1
    unfold factorNormSq
    rw [intervalIntegral.integral_of_le (le_of_lt hT), integral_Icc_eq_integral_Ioc]
  let μ : ℝ := factorMean T g
  let Δ : ℝ := 1 - T - ((k - 1 : ℕ) : ℝ) * μ
  have hΔ_pos : 0 < Δ := by dsimp only [Δ, μ]; linarith [hμ]
  have hμ_zero : ∫ t in (0 : ℝ)..T, (t - μ) * (g t) ^ 2 = 0 := by
    have hg2_int : IntervalIntegrable (fun t => (g t) ^ 2) volume 0 T := by
      rw [intervalIntegrable_iff]
      refine (integrableOn_const (C := C₀ ^ 2) (hs := by simp [Real.volume_uIoc])).mono'
        (hg_meas.pow_const 2).aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_uIoc] with t ht
      rw [Set.uIoc_of_le (le_of_lt hT)] at ht
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (hg_nonneg t) (hg_le t (le_of_lt ht.1)) 2
    have htg2_int : IntervalIntegrable (fun t => t * (g t) ^ 2) volume 0 T := by
      rw [intervalIntegrable_iff]
      refine (integrableOn_const (C := T * C₀ ^ 2) (hs := by simp [Real.volume_uIoc])).mono'
        (measurable_id.mul (hg_meas.pow_const 2)).aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_uIoc] with t ht
      rw [Set.uIoc_of_le (le_of_lt hT)] at ht
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (le_of_lt ht.1) (sq_nonneg _))]
      exact mul_le_mul ht.2 (pow_le_pow_left₀ (hg_nonneg t) (hg_le t (le_of_lt ht.1)) 2)
        (sq_nonneg _) (le_of_lt hT)
    have hsub : (fun t : ℝ => (t - μ) * (g t) ^ 2) =
        fun t : ℝ => t * (g t) ^ 2 - μ * (g t) ^ 2 := by
      funext t; ring
    rw [hsub, intervalIntegral.integral_sub htg2_int (hg2_int.const_mul μ),
      intervalIntegral.integral_const_mul]
    have hγ_ne : factorNormSq T g ≠ 0 := ne_of_gt hγ_pos
    dsimp only [μ, factorMean, factorNormSq] at hγ_ne ⊢
    field_simp [hγ_ne]
    ring
  have hcheb_int_box : IntegrableOn
      (fun x : ι → ℝ => (∑ i : ι, (x i - μ)) ^ 2 * ∏ i : ι, (g (x i)) ^ 2) box volume := by
    have hmeas : Measurable (fun x : ι → ℝ => (∑ i : ι, (x i - μ)) ^ 2 * ∏ i : ι, (g (x i)) ^ 2) :=
      ((Finset.measurable_sum _ fun i _ =>
        (measurable_pi_apply i).sub measurable_const).pow_const 2).mul hprod_meas
    let M : ℝ := (Fintype.card ι : ℝ) * (T + |μ|)
    have hM_nn : 0 ≤ M := mul_nonneg (Nat.cast_nonneg _) (add_nonneg (le_of_lt hT) (abs_nonneg _))
    refine (integrableOn_const (C := M ^ 2 * C₀ ^ (2 * Fintype.card ι)) (hs := hbox_vol.ne)).mono'
      hmeas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem hbox_meas] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (hprod_nonneg x))]
    have hsum_abs : |∑ i : ι, (x i - μ)| ≤ M := by
      calc |∑ i : ι, (x i - μ)|
          ≤ ∑ i : ι, |x i - μ| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _i : ι, (T + |μ|) := by
            refine Finset.sum_le_sum fun i _ => ?_
            have hxi := hx i (Set.mem_univ i)
            calc |x i - μ| ≤ |x i| + |μ| := abs_sub _ _
              _ ≤ T + |μ| := by rw [abs_of_nonneg hxi.1]; linarith [hxi.2]
        _ = M := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hsum_sq : (∑ i : ι, (x i - μ)) ^ 2 ≤ M ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) hsum_abs 2
    have hprod_le : ∏ i : ι, (g (x i)) ^ 2 ≤ C₀ ^ (2 * Fintype.card ι) := by
      calc ∏ i : ι, (g (x i)) ^ 2
          ≤ ∏ _i : ι, C₀ ^ 2 :=
            Finset.prod_le_prod₀ (fun i _ => sq_nonneg _) fun i _ =>
              pow_le_pow_left₀ (hg_nonneg _) (hg_le (x i) (hx i (Set.mem_univ i)).1) 2
        _ = C₀ ^ (2 * Fintype.card ι) := by
            rw [Finset.prod_const, Finset.card_univ, ← pow_mul]
    exact mul_le_mul hsum_sq hprod_le (hprod_nonneg x) (sq_nonneg M)
  have hB_bound : Δ ^ 2 * ∫ x in B, ∏ i : ι, (g (x i)) ^ 2 ≤
      ∫ x in box, (∑ i : ι, (x i - μ)) ^ 2 * ∏ i : ι, (g (x i)) ^ 2 := by
    rw [← integral_const_mul]
    have h1 : ∫ x in B, Δ ^ 2 * ∏ i : ι, (g (x i)) ^ 2 ≤
        ∫ x in B, (∑ i : ι, (x i - μ)) ^ 2 * ∏ i : ι, (g (x i)) ^ 2 := by
      refine setIntegral_mono_on
        ((hprod_int_box.mono_set (show B ⊆ box from fun x hx => hx.1)).const_mul (Δ ^ 2))
        (hcheb_int_box.mono_set (show B ⊆ box from fun x hx => hx.1)) hB_meas fun x hx => ?_
      have hsum_gt : Δ < ∑ i : ι, (x i - μ) := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard]
        dsimp only [Δ]
        linarith [hx.2]
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (le_of_lt hΔ_pos) (le_of_lt hsum_gt) 2) (hprod_nonneg x)
    exact h1.trans (setIntegral_mono_set hcheb_int_box
      (ae_of_all _ fun x => mul_nonneg (sq_nonneg _) (hprod_nonneg x))
      (Filter.Eventually.of_forall (show B ⊆ box from fun x hx => hx.1)))
  have hcheb_eq : ∫ x in box, (∑ i : ι, (x i - μ)) ^ 2 * ∏ i : ι, (g (x i)) ^ 2 =
      ((k - 1 : ℕ) : ℝ) * factorVar T g * (factorNormSq T g) ^ (k - 1) := by
    have hg_abs_bdd : ∃ C' : ℝ, ∀ t ∈ Set.Icc (0 : ℝ) T, |g t| ≤ C' := by
      refine ⟨C₀, fun t ht => ?_⟩
      rw [abs_of_nonneg (hg_nonneg t)]
      exact hg_le t ht.1
    rw [integral_box_sum_sub_sq hT hg_meas hg_abs_bdd hμ_zero, hcard]
    by_cases hk : k - 1 = 0
    · simp [hk]
    · have hk1 : 1 ≤ k - 1 := Nat.one_le_iff_ne_zero.mpr hk
      have hγ_ne : factorNormSq T g ≠ 0 := ne_of_gt hγ_pos
      unfold factorVar
      have hpow : (factorNormSq T g) ^ (k - 1) =
          (factorNormSq T g) * (factorNormSq T g) ^ (k - 1 - 1) := by
        conv_lhs => rw [← Nat.sub_add_cancel hk1, pow_succ']
      rw [hpow]
      dsimp only [μ, factorNormSq] at hγ_ne ⊢
      field_simp [hγ_ne]
  have hB_div : ∫ x in B, ∏ i : ι, (g (x i)) ^ 2 ≤
      ((k - 1 : ℕ) : ℝ) * factorVar T g * (factorNormSq T g) ^ (k - 1) / Δ ^ 2 := by
    rw [le_div_iff₀ (sq_pos_of_pos hΔ_pos)]
    linarith [hB_bound, hcheb_eq]
  have hS_ge : (factorNormSq T g) ^ (k - 1) *
      (1 - ((k - 1 : ℕ) : ℝ) * factorVar T g / Δ ^ 2) ≤
      ∫ x in S, ∏ i : ι, (g (x i)) ^ 2 := by
    have hsub : ∫ x in S, ∏ i : ι, (g (x i)) ^ 2 =
        (factorNormSq T g) ^ (k - 1) - ∫ x in B, ∏ i : ι, (g (x i)) ^ 2 := by
      linarith [hbox_split, hbox_val]
    rw [hsub]
    have hrew : (factorNormSq T g) ^ (k - 1) *
        (1 - ((k - 1 : ℕ) : ℝ) * factorVar T g / Δ ^ 2) =
        (factorNormSq T g) ^ (k - 1) -
          ((k - 1 : ℕ) : ℝ) * factorVar T g * (factorNormSq T g) ^ (k - 1) / Δ ^ 2 := by
      ring
    rw [hrew]
    linarith [hB_div]
  calc (∫ t in (0 : ℝ)..T, g t) ^ 2 * (factorNormSq T g) ^ (k - 1) *
        (1 - ((k - 1 : ℕ) : ℝ) * factorVar T g /
          (1 - T - ((k - 1 : ℕ) : ℝ) * factorMean T g) ^ 2)
      = (∫ t in (0 : ℝ)..T, g t) ^ 2 * ((factorNormSq T g) ^ (k - 1) *
          (1 - ((k - 1 : ℕ) : ℝ) * factorVar T g / Δ ^ 2)) := by ring
    _ ≤ (∫ t in (0 : ℝ)..T, g t) ^ 2 * ∫ x in S, ∏ i : ι, (g (x i)) ^ 2 :=
        mul_le_mul_of_nonneg_left hS_ge (sq_nonneg _)
    _ = ∫ x in S, (simplexMarginal k m (prodTestFn k g) x) ^ 2 := hS_eq.symm
    _ ≤ simplexIntegralJ k m (prodTestFn k g) := hS_le_J

/-- General variational lower bound on `M_k` from a nonnegative product test function `g`
supported on `[0, T]`. -/
theorem maynardSup_ge_prod_bound {k : ℕ} {T : ℝ} {g : ℝ → ℝ}
    (hg : IsProductFactor T g)
    (hμ : ((k - 1 : ℕ) : ℝ) * factorMean T g < 1 - T) :
    (k : ℝ) * ((∫ t in (0 : ℝ)..T, g t) ^ 2 / factorNormSq T g) *
      (1 - ((k - 1 : ℕ) : ℝ) * factorVar T g /
        (1 - T - ((k - 1 : ℕ) : ℝ) * factorMean T g) ^ 2) ≤
      maynardSup k := by
  have hM_nonneg : 0 ≤ maynardSup k :=
    le_trans (by positivity) (maynardSup_ge_two_mul_div k)
  set c : ℝ :=
    1 - ((k - 1 : ℕ) : ℝ) * factorVar T g /
      (1 - T - ((k - 1 : ℕ) : ℝ) * factorMean T g) ^ 2
  set Ig : ℝ := ∫ t in (0 : ℝ)..T, g t
  set γ : ℝ := factorNormSq T g
  have hγ_pos : 0 < γ := hg.2.2.2.2.2
  by_cases hk : k = 0
  · subst hk
    simpa using hM_nonneg
  have hk_pos : 0 < k := Nat.pos_of_ne_zero hk
  by_cases hIg : Ig = 0
  · rw [hIg]
    simpa using hM_nonneg
  by_cases hc : c ≤ 0
  · refine le_trans ?_ hM_nonneg
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) hc
  push Not at hc
  have hIg_sq_pos : 0 < Ig ^ 2 := sq_pos_of_ne_zero hIg
  set F : (Fin k → ℝ) → ℝ := prodTestFn k g
  have hF_meas : Measurable F :=
    Finset.measurable_prod _ fun i _ => hg.2.1.comp (measurable_pi_apply i)
  rcases hg.2.2.2.2.1 with ⟨C, hC⟩
  set C' : ℝ := max C 0
  have hC'_nonneg : 0 ≤ C' := le_max_right C 0
  have hg_bdd_nonneg : ∀ t : ℝ, 0 ≤ t → g t ≤ C' := by
    intro t ht
    by_cases htT : t ≤ T
    · exact le_trans (hC t ⟨ht, htT⟩) (le_max_left C 0)
    · rw [hg.2.2.2.1 t (lt_of_not_ge htT)]
      exact hC'_nonneg
  have hF_bdd : ∀ t ∈ standardSimplex k, |F t| ≤ C' ^ k := by
    intro t ht
    change |∏ i : Fin k, g (t i)| ≤ C' ^ k
    rw [abs_of_nonneg (Finset.prod_nonneg fun i _ => hg.2.2.1 (t i))]
    calc
      ∏ i : Fin k, g (t i) ≤ ∏ _i : Fin k, C' :=
        Finset.prod_le_prod₀ (fun i _ => hg.2.2.1 (t i)) (fun i _ => hg_bdd_nonneg (t i) (ht.1 i))
      _ = C' ^ k := by simp
  have hstd_meas : MeasurableSet (standardSimplex k) := by
    change MeasurableSet {t : Fin k → ℝ | (∀ i, 0 ≤ t i) ∧ ∑ i, t i ≤ 1}
    have h1 : {t : Fin k → ℝ | (∀ i, 0 ≤ t i) ∧ ∑ i, t i ≤ 1} =
        (⋂ i : Fin k, {t : Fin k → ℝ | (0 : ℝ) ≤ t i}) ∩
          {t : Fin k → ℝ | ∑ i : Fin k, t i ≤ 1} := by
      ext t; simp
    rw [h1]
    exact (MeasurableSet.iInter fun i =>
      measurableSet_le measurable_const (measurable_pi_apply i)).inter
      (measurableSet_le (Finset.measurable_sum _ fun i _ => measurable_pi_apply i)
        measurable_const)
  have hvol_std : volume (standardSimplex k) < ⊤ := by
    refine lt_of_le_of_lt
      (measure_mono (t := Set.pi Set.univ (fun _ : Fin k => Set.Icc (0 : ℝ) 1)) ?_) ?_
    · intro t ht i _
      exact ⟨ht.1 i,
        le_trans (Finset.single_le_sum (fun j _ => ht.1 j) (Finset.mem_univ i)) ht.2⟩
    · rw [volume_pi_pi]
      simp
  have hF2_int : IntegrableOn (fun t => (F t) ^ 2) (standardSimplex k) volume := by
    have : IsFiniteMeasure (volume.restrict (standardSimplex k)) := ⟨by simpa using hvol_std⟩
    refine Integrable.of_bound (hF_meas.pow_const 2).aestronglyMeasurable ((C' ^ k) ^ 2) ?_
    filter_upwards [ae_restrict_mem hstd_meas] with t ht
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have := hF_bdd t ht
    nlinarith [abs_nonneg (F t), sq_abs (F t)]
  have hI_pos : 0 < simplexIntegralI k F := by
    let m : Fin k := ⟨0, hk_pos⟩
    have hJ_pos : 0 < simplexIntegralJ k m F :=
      lt_of_lt_of_le (by positivity) (simplexIntegralJ_prodTestFn_ge m hg hμ)
    suffices hJI : simplexIntegralJ k m F ≤ simplexIntegralI k F from lt_of_lt_of_le hJ_pos hJI
    set g₀ : ℝ → ℝ := fun u => if 0 ≤ u then g u else 0
    have hg₀_meas : Measurable g₀ :=
      Measurable.ite (measurableSet_Ici) hg.2.1 measurable_const
    have hg₀_nonneg : ∀ u, 0 ≤ g₀ u := fun u => by
      dsimp [g₀]
      split_ifs
      · exact hg.2.2.1 u
      · exact le_rfl
    have hg₀_le : ∀ u, g₀ u ≤ C' := fun u => by
      dsimp [g₀]
      split_ifs with hu
      · exact hg_bdd_nonneg u hu
      · exact hC'_nonneg
    have hg₀_int : ∀ a b : ℝ, IntervalIntegrable g₀ volume a b := fun a b => by
      refine (IntegrableOn.of_bound ?_ hg₀_meas.aestronglyMeasurable C' ?_).intervalIntegrable
      · exact isCompact_uIcc.measure_lt_top
      · filter_upwards with u
        rw [Real.norm_eq_abs, abs_of_nonneg (hg₀_nonneg u)]
        exact hg₀_le u
    have hg₀2_int : ∀ a b : ℝ, IntervalIntegrable (fun u => (g₀ u) ^ 2) volume a b := fun a b => by
      refine (IntegrableOn.of_bound ?_ (hg₀_meas.pow_const 2).aestronglyMeasurable
        (C' ^ 2) ?_).intervalIntegrable
      · exact isCompact_uIcc.measure_lt_top
      · filter_upwards with u
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        nlinarith [hg₀_nonneg u, hg₀_le u]
    set P₁ : ℝ → ℝ := fun b => ∫ u in (0 : ℝ)..b, g₀ u
    set P₂ : ℝ → ℝ := fun b => ∫ u in (0 : ℝ)..b, (g₀ u) ^ 2
    have hP₁_cont : Continuous P₁ := intervalIntegral.continuous_primitive hg₀_int 0
    have hP₂_cont : Continuous P₂ := intervalIntegral.continuous_primitive hg₀2_int 0
    have hprod_ins : ∀ (x : {i : Fin k // i ≠ m} → ℝ) (u : ℝ),
        F (insertCoord m x u) = g u * ∏ i : {i : Fin k // i ≠ m}, g (x i) := by
      intro x u
      change ∏ j : Fin k, g (insertCoord m x u j) = g u * ∏ i : {i : Fin k // i ≠ m}, g (x i)
      rw [← Finset.mul_prod_erase Finset.univ (fun j => g (insertCoord m x u j))
        (Finset.mem_univ m)]
      have h1 : insertCoord m x u m = u := by simp [insertCoord]
      rw [h1]
      congr 1
      refine Finset.prod_bij (fun j hj => ⟨j, (Finset.mem_erase.mp hj).1⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun j₁ _ j₂ _ h => congrArg Subtype.val h)
        (fun i _ => ⟨i.1, Finset.mem_erase.mpr ⟨i.2, Finset.mem_univ _⟩, by ext; rfl⟩)
        (fun j hj => by simp [insertCoord, (Finset.mem_erase.mp hj).1])
    have hslice_meas : MeasurableSet (sliceSimplex k m) := by
      have h1 : sliceSimplex k m =
          (⋂ i : {i : Fin k // i ≠ m}, {x : {i : Fin k // i ≠ m} → ℝ | (0 : ℝ) ≤ x i}) ∩
            {x : {i : Fin k // i ≠ m} → ℝ | ∑ i, x i ≤ 1} := by
        ext x; simp [sliceSimplex]
      rw [h1]
      exact (MeasurableSet.iInter fun i =>
        measurableSet_le measurable_const (measurable_pi_apply i)).inter
        (measurableSet_le (Finset.measurable_sum _ fun i _ => measurable_pi_apply i)
          measurable_const)
    have hvol_slice : volume (sliceSimplex k m) < ⊤ := by
      refine lt_of_le_of_lt
        (measure_mono (t := Set.pi Set.univ
          (fun _ : {i : Fin k // i ≠ m} => Set.Icc (0 : ℝ) 1)) ?_) ?_
      · intro x hx i _
        exact ⟨hx.1 i,
          le_trans (Finset.single_le_sum (fun j _ => hx.1 j) (Finset.mem_univ i)) hx.2⟩
      · rw [volume_pi_pi]
        simp
    have hJ_eq : simplexIntegralJ k m F =
        ∫ x in sliceSimplex k m,
          ((∏ i : {i : Fin k // i ≠ m}, g (x i)) * P₁ (1 - ∑ i, x i)) ^ 2 := by
      refine setIntegral_congr_fun hslice_meas fun x hx => ?_
      have ha : 0 ≤ 1 - ∑ i, x i := sub_nonneg.mpr hx.2
      have hmarg : simplexMarginal k m F x =
          (∏ i : {i : Fin k // i ≠ m}, g (x i)) * P₁ (1 - ∑ i, x i) := by
        unfold simplexMarginal
        have hcongr : ∫ u in (0 : ℝ)..(1 - ∑ i, x i), F (insertCoord m x u) =
            ∫ u in (0 : ℝ)..(1 - ∑ i, x i),
              g₀ u * ∏ i : {i : Fin k // i ≠ m}, g (x i) := by
          refine intervalIntegral.integral_congr fun u hu => ?_
          rw [Set.uIcc_of_le ha] at hu
          dsimp only [g₀]
          rw [hprod_ins, ite_eq_left hu.1]
        rw [hcongr, intervalIntegral.integral_mul_const, mul_comm]
      rw [hmarg]
    have hI_eq : simplexIntegralI k F =
        ∫ x in sliceSimplex k m,
          (∏ i : {i : Fin k // i ≠ m}, (g (x i)) ^ 2) * P₂ (1 - ∑ i, x i) := by
      rw [simplexIntegralI, integral_standardSimplex_eq_slice m (fun t => (F t) ^ 2) hF2_int]
      refine setIntegral_congr_fun hslice_meas fun x hx => ?_
      have ha : 0 ≤ 1 - ∑ i, x i := sub_nonneg.mpr hx.2
      have hcongr : ∫ u in (0 : ℝ)..(1 - ∑ i, x i), (F (insertCoord m x u)) ^ 2 =
          ∫ u in (0 : ℝ)..(1 - ∑ i, x i),
            (g₀ u) ^ 2 * ∏ i : {i : Fin k // i ≠ m}, (g (x i)) ^ 2 := by
        refine intervalIntegral.integral_congr fun u hu => ?_
        rw [Set.uIcc_of_le ha] at hu
        dsimp only [g₀]
        rw [hprod_ins, mul_pow, ← Finset.prod_pow, ite_eq_left hu.1]
      rw [hcongr, intervalIntegral.integral_mul_const, mul_comm]
    rw [hJ_eq, hI_eq]
    have : IsFiniteMeasure (volume.restrict (sliceSimplex k m)) := ⟨by simpa using hvol_slice⟩
    have hP₁_bdd : ∀ b ∈ Set.Icc (0 : ℝ) 1, 0 ≤ P₁ b ∧ P₁ b ≤ C' := by
      intro b hb
      refine ⟨intervalIntegral.integral_nonneg hb.1 fun u _ => hg₀_nonneg u, ?_⟩
      calc
        ∫ u in (0 : ℝ)..b, g₀ u ≤ ∫ _u in (0 : ℝ)..b, C' :=
          intervalIntegral.integral_mono_on hb.1 (hg₀_int 0 b) intervalIntegrable_const
            fun u _ => hg₀_le u
        _ = b * C' := by simp
        _ ≤ 1 * C' := mul_le_mul_of_nonneg_right hb.2 hC'_nonneg
        _ = C' := one_mul C'
    have hP₂_bdd : ∀ b ∈ Set.Icc (0 : ℝ) 1, 0 ≤ P₂ b ∧ P₂ b ≤ C' ^ 2 := by
      intro b hb
      refine ⟨intervalIntegral.integral_nonneg hb.1 fun u _ => sq_nonneg _, ?_⟩
      calc
        ∫ u in (0 : ℝ)..b, (g₀ u) ^ 2 ≤ ∫ _u in (0 : ℝ)..b, C' ^ 2 :=
          intervalIntegral.integral_mono_on hb.1 (hg₀2_int 0 b) intervalIntegrable_const
            fun u _ => by nlinarith [hg₀_nonneg u, hg₀_le u]
        _ = b * C' ^ 2 := by simp
        _ ≤ 1 * C' ^ 2 := mul_le_mul_of_nonneg_right hb.2 (sq_nonneg _)
        _ = C' ^ 2 := one_mul _
    have hprod_le : ∀ x ∈ sliceSimplex k m,
        ∏ i : {i : Fin k // i ≠ m}, g (x i) ≤ C' ^ (k - 1) := by
      intro x hx
      calc
        ∏ i : {i : Fin k // i ≠ m}, g (x i) ≤ ∏ _i : {i : Fin k // i ≠ m}, C' :=
          Finset.prod_le_prod₀ (fun i _ => hg.2.2.1 (x i))
            (fun i _ => hg_bdd_nonneg (x i) (hx.1 i))
        _ = C' ^ Fintype.card {i : Fin k // i ≠ m} := by simp
        _ = C' ^ (k - 1) := by simp [Fintype.card_subtype_compl]
    have hmeas_sum : Measurable (fun x : {i : Fin k // i ≠ m} → ℝ => 1 - ∑ i, x i) :=
      measurable_const.sub (Finset.measurable_sum _ fun i _ => measurable_pi_apply i)
    have h_int1 : IntegrableOn
        (fun x : {i : Fin k // i ≠ m} → ℝ =>
          ((∏ i : {i : Fin k // i ≠ m}, g (x i)) * P₁ (1 - ∑ i, x i)) ^ 2)
        (sliceSimplex k m) volume := by
      refine Integrable.of_bound
        ((((Finset.measurable_prod _ fun i _ => hg.2.1.comp (measurable_pi_apply i)).mul
          (hP₁_cont.measurable.comp hmeas_sum)).pow_const 2).aestronglyMeasurable)
        ((C' ^ (k - 1) * C') ^ 2) ?_
      filter_upwards [ae_restrict_mem hslice_meas] with x hx
      have ha : 1 - ∑ i, x i ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨sub_nonneg.mpr hx.2, sub_le_self 1 (Finset.sum_nonneg fun i _ => hx.1 i)⟩
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      have h1 : 0 ≤ (∏ i, g (x i)) * P₁ (1 - ∑ i, x i) :=
        mul_nonneg (Finset.prod_nonneg fun i _ => hg.2.2.1 (x i)) (hP₁_bdd _ ha).1
      have h2 : (∏ i, g (x i)) * P₁ (1 - ∑ i, x i) ≤ C' ^ (k - 1) * C' :=
        mul_le_mul (hprod_le x hx) (hP₁_bdd _ ha).2 (hP₁_bdd _ ha).1 (pow_nonneg hC'_nonneg _)
      nlinarith
    have h_int2 : IntegrableOn
        (fun x : {i : Fin k // i ≠ m} → ℝ =>
          (∏ i : {i : Fin k // i ≠ m}, (g (x i)) ^ 2) * P₂ (1 - ∑ i, x i))
        (sliceSimplex k m) volume := by
      refine Integrable.of_bound
        (((Finset.measurable_prod _ fun i _ =>
          (hg.2.1.comp (measurable_pi_apply i)).pow_const 2).mul
          (hP₂_cont.measurable.comp hmeas_sum)).aestronglyMeasurable)
        ((C' ^ (k - 1)) ^ 2 * C' ^ 2) ?_
      filter_upwards [ae_restrict_mem hslice_meas] with x hx
      have ha : 1 - ∑ i, x i ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨sub_nonneg.mpr hx.2, sub_le_self 1 (Finset.sum_nonneg fun i _ => hx.1 i)⟩
      have hprod_nonneg : 0 ≤ ∏ i, (g (x i)) ^ 2 := Finset.prod_nonneg fun i _ => sq_nonneg _
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hprod_nonneg (hP₂_bdd _ ha).1)]
      have h1 : ∏ i, (g (x i)) ^ 2 ≤ (C' ^ (k - 1)) ^ 2 := by
        rw [Finset.prod_pow]
        have hp := hprod_le x hx
        have hpn : 0 ≤ ∏ i, g (x i) := Finset.prod_nonneg fun i _ => hg.2.2.1 (x i)
        nlinarith
      exact mul_le_mul h1 (hP₂_bdd _ ha).2 (hP₂_bdd _ ha).1 (sq_nonneg _)
    refine setIntegral_mono_on h_int1 h_int2 hslice_meas fun x hx => ?_
    have ha0 : 0 ≤ 1 - ∑ i, x i := sub_nonneg.mpr hx.2
    have ha1 : 1 - ∑ i, x i ≤ 1 := sub_le_self 1 (Finset.sum_nonneg fun i _ => hx.1 i)
    have hcs : (P₁ (1 - ∑ i, x i)) ^ 2 ≤ (1 - ∑ i, x i) * P₂ (1 - ∑ i, x i) :=
      sq_intervalIntegral_le_mul_intervalIntegral_sq ha0 (hg₀_int 0 _) (hg₀2_int 0 _)
    have hP₂_nonneg : 0 ≤ P₂ (1 - ∑ i, x i) := (hP₂_bdd _ ⟨ha0, ha1⟩).1
    have hcs1 : (P₁ (1 - ∑ i, x i)) ^ 2 ≤ P₂ (1 - ∑ i, x i) :=
      le_trans hcs (by nlinarith)
    rw [mul_pow, ← Finset.prod_pow]
    exact mul_le_mul_of_nonneg_left hcs1 (Finset.prod_nonneg fun i _ => sq_nonneg _)
  have hF : IsSimplexTestFn k F := ⟨hF_meas, ⟨C' ^ k, hF_bdd⟩, hI_pos⟩
  have hI_le : simplexIntegralI k F ≤ γ ^ k := simplexIntegralI_prodTestFn_le hg
  have hsum_J :
      (k : ℝ) * (Ig ^ 2 * γ ^ (k - 1) * c) ≤ ∑ m : Fin k, simplexIntegralJ k m F := by
    calc
      (k : ℝ) * (Ig ^ 2 * γ ^ (k - 1) * c)
          = ∑ _m : Fin k, (Ig ^ 2 * γ ^ (k - 1) * c) := by simp
      _ ≤ ∑ m : Fin k, simplexIntegralJ k m F :=
          Finset.sum_le_sum fun m _ => simplexIntegralJ_prodTestFn_ge m hg hμ
  have hγ_pow : γ ^ k = γ * γ ^ (k - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel hk_pos]
  have hnum_nonneg : 0 ≤ (k : ℝ) * (Ig ^ 2 * γ ^ (k - 1) * c) := by positivity
  calc
    (k : ℝ) * (Ig ^ 2 / γ) * c
        = ((k : ℝ) * (Ig ^ 2 * γ ^ (k - 1) * c)) / γ ^ k := by
          rw [hγ_pow]
          have hγ0 : γ ≠ 0 := ne_of_gt hγ_pos
          have hγp0 : γ ^ (k - 1) ≠ 0 := pow_ne_zero _ hγ0
          field_simp
    _ ≤ ((k : ℝ) * (Ig ^ 2 * γ ^ (k - 1) * c)) / simplexIntegralI k F :=
          div_le_div_of_nonneg_left hnum_nonneg hI_pos hI_le
    _ ≤ (∑ m : Fin k, simplexIntegralJ k m F) / simplexIntegralI k F :=
          div_le_div_of_nonneg_right hsum_J (le_of_lt hI_pos)
    _ = simplexRatio k F := rfl
    _ ≤ maynardSup k := simplexRatio_le_maynardSup hF

/-! ### Maynard's Test Function and Asymptotic / Explicit Lower Bounds -/

/-- Maynard's one-dimensional factor `g(t) = (1 + A t)⁻¹` for `t ∈ [0, T]` and `0` otherwise. -/
noncomputable def maynardG (A T : ℝ) (t : ℝ) : ℝ :=
  if 0 ≤ t ∧ t ≤ T then (1 + A * t)⁻¹ else 0

private lemma maynardG_integrals {A T : ℝ} (hA : 0 < A) (hT : 0 < T) :
    (∫ t in (0 : ℝ)..T, maynardG A T t = Real.log (1 + A * T) / A) ∧
    (factorNormSq T (maynardG A T) = T / (1 + A * T)) ∧
    (∫ t in (0 : ℝ)..T, t * (maynardG A T t) ^ 2 =
      (Real.log (1 + A * T) - A * T / (1 + A * T)) / A ^ 2) ∧
    (∫ t in (0 : ℝ)..T, t ^ 2 * (maynardG A T t) ^ 2 ≤ T / A ^ 2) := by
  have hpos : ∀ t ∈ Set.uIcc (0 : ℝ) T, 0 < 1 + A * t := by
    intro t ht
    rw [Set.uIcc_of_le hT.le] at ht
    nlinarith [ht.1]
  have hEq : ∀ t ∈ Set.uIcc (0 : ℝ) T, maynardG A T t = (1 + A * t)⁻¹ := by
    intro t ht
    rw [Set.uIcc_of_le hT.le] at ht
    simp [maynardG, ht.1, ht.2]
  have hcont_inv : ContinuousOn (fun t => (1 + A * t)⁻¹) (Set.uIcc (0 : ℝ) T) :=
    ((continuous_const.add (continuous_const.mul continuous_id)).continuousOn).inv₀
      (fun t ht => (hpos t ht).ne')
  have hderiv_lin : ∀ t : ℝ, HasDerivAt (fun x => 1 + A * x) A t := by
    intro t
    simpa using ((hasDerivAt_id t).const_mul A).const_add 1
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [intervalIntegral.integral_congr hEq]
    have hF : ∀ t ∈ Set.uIcc (0 : ℝ) T,
        HasDerivAt (fun x => Real.log (1 + A * x) / A) (1 + A * t)⁻¹ t := by
      intro t ht
      have h1 := ((hderiv_lin t).log (hpos t ht).ne').div_const A
      convert h1 using 1
      field_simp [hA.ne', (hpos t ht).ne']
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF hcont_inv.intervalIntegrable]
    simp
  · unfold factorNormSq
    rw [intervalIntegral.integral_congr (fun t ht => by rw [hEq t ht])]
    have hF : ∀ t ∈ Set.uIcc (0 : ℝ) T,
        HasDerivAt (fun x => -(A * (1 + A * x))⁻¹) (((1 + A * t)⁻¹) ^ 2) t := by
      intro t ht
      have h1 : HasDerivAt (fun x => A * (1 + A * x)) (A * A) t :=
        (hderiv_lin t).const_mul A
      have hne : A * (1 + A * t) ≠ 0 := mul_ne_zero hA.ne' (hpos t ht).ne'
      convert (h1.inv hne).neg using 1
      field_simp [hA.ne', (hpos t ht).ne']
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF (hcont_inv.pow 2).intervalIntegrable]
    have hTpos : 0 < 1 + A * T := by nlinarith
    simp only [mul_zero, add_zero, mul_one]
    field_simp [hA.ne', hTpos.ne']
    ring
  · rw [intervalIntegral.integral_congr (fun t ht => by rw [hEq t ht])]
    have hF : ∀ t ∈ Set.uIcc (0 : ℝ) T,
        HasDerivAt (fun x => (Real.log (1 + A * x) + (1 + A * x)⁻¹) / A ^ 2)
          (t * ((1 + A * t)⁻¹) ^ 2) t := by
      intro t ht
      have hne : 1 + A * t ≠ 0 := (hpos t ht).ne'
      have h1 := (((hderiv_lin t).log hne).add ((hderiv_lin t).inv hne)).div_const (A ^ 2)
      convert h1 using 1
      field_simp [hA.ne', hne]
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF
      (continuousOn_id.mul (hcont_inv.pow 2)).intervalIntegrable]
    have hTpos : 0 < 1 + A * T := by nlinarith
    simp only [mul_zero, add_zero, Real.log_one, inv_one, zero_add]
    field_simp [hA.ne', hTpos.ne']
    ring
  · rw [intervalIntegral.integral_congr (fun t ht => by rw [hEq t ht])]
    have hle : ∫ t in (0 : ℝ)..T, t ^ 2 * ((1 + A * t)⁻¹) ^ 2 ≤
        ∫ _t in (0 : ℝ)..T, (1 / A ^ 2) := by
      refine intervalIntegral.integral_mono_on hT.le
        ((continuousOn_id.pow 2).mul (hcont_inv.pow 2)).intervalIntegrable
        intervalIntegrable_const (fun t ht => ?_)
      have htp : 0 < 1 + A * t := by nlinarith [ht.1]
      rw [inv_pow, ← div_eq_mul_inv, div_le_div_iff₀ (sq_pos_of_pos htp) (sq_pos_of_pos hA)]
      nlinarith [ht.1]
    simpa [intervalIntegral.integral_const, smul_eq_mul, div_eq_mul_inv] using hle

/-- Maynard's factor `maynardG A T` is an admissible product factor for all `A > 0`, `T > 0`. -/
theorem isProductFactor_maynardG {A T : ℝ} (hA : 0 < A) (hT : 0 < T) :
    IsProductFactor T (maynardG A T) := by
  refine ⟨hT, ?_, ?_, ?_, ?_, ?_⟩
  · exact Measurable.ite measurableSet_Icc
      ((measurable_const.add (measurable_const.mul measurable_id)).inv) measurable_const
  · intro t
    unfold maynardG
    split_ifs with h
    · have h1 : 0 ≤ t := h.1
      positivity
    · exact le_rfl
  · intro t ht
    unfold maynardG
    exact ite_eq_right (fun h => not_le.mpr ht h.2)
  · refine ⟨1, fun t ht => ?_⟩
    simp only [maynardG, ht.1, ht.2, and_self, ↓reduceIte]
    exact inv_le_one_of_one_le₀ (by nlinarith [ht.1])
  · rw [(maynardG_integrals hA hT).2.1]
    positivity

private lemma log_sub_two_log_log_lt_four_thirds {k : ℕ} (hk2 : 2 ≤ k) (hk : k < 1000) :
    Real.log (k : ℝ) - 2 * Real.log (Real.log (k : ℝ)) - 2 ≤ 4 / 3 := by
  set u := Real.log (k : ℝ)
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have he_gt : (2.7 : ℝ) < Real.exp 1 := by
    have hsum := Real.sum_le_exp_of_nonneg (by positivity : (0 : ℝ) ≤ 1) 5
    norm_num [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at hsum
    linarith
  have he_lt : Real.exp 1 < (2.8 : ℝ) := by
    have h1 : (17 / 18 : ℝ) ≤ Real.exp (-(1 / 18 : ℝ)) := by
      have := Real.add_one_le_exp (-(1 / 18 : ℝ))
      linarith
    rw [Real.exp_neg] at h1
    have h2 : Real.exp (1 / 18 : ℝ) ≤ (18 / 17 : ℝ) := by
      have hpos : 0 < Real.exp (1 / 18 : ℝ) := Real.exp_pos _
      have hmul : (17 / 18 : ℝ) * Real.exp (1 / 18 : ℝ) ≤ 1 := by
        calc (17 / 18 : ℝ) * Real.exp (1 / 18 : ℝ)
            ≤ (Real.exp (1 / 18 : ℝ))⁻¹ * Real.exp (1 / 18 : ℝ) :=
              mul_le_mul_of_nonneg_right h1 hpos.le
          _ = 1 := inv_mul_cancel₀ hpos.ne'
      linarith
    have h3 : Real.exp 1 = Real.exp (1 / 18 : ℝ) ^ 18 := by
      rw [← Real.exp_nat_mul]
      norm_num
    rw [h3]
    calc Real.exp (1 / 18 : ℝ) ^ 18 ≤ (18 / 17 : ℝ) ^ 18 :=
          pow_le_pow_left₀ (Real.exp_pos _).le h2 18
      _ < (2.8 : ℝ) := by norm_num
  have hu_gt : (1 / 2 : ℝ) < u := by
    rw [Real.lt_log_iff_exp_lt hk_pos]
    have h2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
    have hsq : Real.exp (1 / 2) ^ 2 < 2 ^ 2 := by
      rw [← Real.exp_nat_mul]
      norm_num
      linarith
    have hexp : Real.exp (1 / 2) < 2 := by
      by_contra h
      push Not at h
      have : (2 : ℝ) ^ 2 ≤ Real.exp (1 / 2) ^ 2 := pow_le_pow_left₀ (by positivity) h 2
      linarith
    linarith
  have hu_pos : 0 < u := by linarith
  have hu_lt : u < 7 := by
    rw [Real.log_lt_iff_lt_exp hk_pos]
    have hk_lt : (k : ℝ) < 1000 := by exact_mod_cast hk
    have h7 : (1000 : ℝ) < Real.exp 7 := by
      have : Real.exp 7 = Real.exp 1 ^ 7 := by
        rw [← Real.exp_nat_mul]
        norm_num
      rw [this]
      calc (1000 : ℝ) < (2.7 : ℝ) ^ 7 := by norm_num
        _ ≤ Real.exp 1 ^ 7 := pow_le_pow_left₀ (by positivity) he_gt.le 7
    linarith
  by_cases h1 : u ≤ 1
  · have hlog : (-1 : ℝ) < Real.log u := by
      rw [Real.lt_log_iff_exp_lt hu_pos, Real.exp_neg]
      have hinv : (Real.exp 1)⁻¹ < (2 : ℝ)⁻¹ :=
        inv_strictAnti₀ (by positivity) (by linarith)
      linarith
    linarith
  · push Not at h1
    by_cases h2 : u ≤ 2
    · have hlog : 0 ≤ Real.log u := Real.log_nonneg h1.le
      linarith
    · push Not at h2
      have hmono : u - 2 * Real.log u ≤ 7 - 2 * Real.log 7 := by
        have hlog_div : Real.log (7 / u) ≤ 7 / u - 1 :=
          Real.log_le_sub_one_of_pos (by positivity)
        rw [Real.log_div (by norm_num) hu_pos.ne'] at hlog_div
        have hmul : 2 * (7 / u - 1) ≤ 7 - u := by
          have : 0 ≤ (u - 2) * (7 - u) := by nlinarith
          have hdiv : 2 * (7 / u - 1) = (2 * (7 - u)) / u := by field_simp
          rw [hdiv, div_le_iff₀ hu_pos]
          nlinarith
        linarith
      have hlog7 : (11 / 6 : ℝ) ≤ Real.log 7 := by
        rw [Real.le_log_iff_exp_le (by norm_num)]
        have hpow : Real.exp (11 / 6 : ℝ) ^ 6 ≤ (7 : ℝ) ^ 6 := by
          have hexp11 : Real.exp (11 / 6 : ℝ) ^ 6 = Real.exp 1 ^ 11 := by
            rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
            norm_num
          rw [hexp11]
          calc Real.exp 1 ^ 11 ≤ (2.8 : ℝ) ^ 11 :=
                pow_le_pow_left₀ (Real.exp_pos _).le he_lt.le 11
            _ ≤ (7 : ℝ) ^ 6 := by norm_num
        by_contra h
        push Not at h
        have : (7 : ℝ) ^ 6 < Real.exp (11 / 6 : ℝ) ^ 6 :=
          pow_lt_pow_left₀ h (by norm_num) (by norm_num)
        linarith
      linarith


private lemma maynardG_factorVar_le {A T : ℝ} (hA : 0 < A) (hT : 0 < T) :
    factorVar T (maynardG A T) ≤ (1 + A * T) / A ^ 2 := by
  set g := maynardG A T
  set μ := factorMean T g
  obtain ⟨_, hg2, _, hg4⟩ := maynardG_integrals hA hT
  have h1AT : 0 < 1 + A * T := by positivity
  have hg2_pos : 0 < factorNormSq T g := by rw [hg2]; positivity
  have hg_cont : ContinuousOn g (Set.Icc 0 T) := by
    have h_eq : Set.EqOn g (fun t => (1 + A * t)⁻¹) (Set.Icc 0 T) := by
      intro t ht
      simp only [g, maynardG, ht.1, ht.2, and_self, ↓reduceIte]
    refine ContinuousOn.congr ?_ h_eq
    refine ContinuousOn.inv₀ (by fun_prop) (fun t ht => ?_)
    have : 0 ≤ A * t := mul_nonneg hA.le ht.1
    linarith
  have hi0 : IntervalIntegrable (fun t => (g t) ^ 2) volume 0 T :=
    (hg_cont.pow 2).intervalIntegrable_of_Icc hT.le
  have hi1 : IntervalIntegrable (fun t => t * (g t) ^ 2) volume 0 T :=
    (continuousOn_id.mul (hg_cont.pow 2)).intervalIntegrable_of_Icc hT.le
  have hi2 : IntervalIntegrable (fun t => t ^ 2 * (g t) ^ 2) volume 0 T :=
    ((continuousOn_id.pow 2).mul (hg_cont.pow 2)).intervalIntegrable_of_Icc hT.le
  have hexpand : (fun t => (t - μ) ^ 2 * (g t) ^ 2) =
      (fun t => (t ^ 2 * (g t) ^ 2 - (2 * μ) * (t * (g t) ^ 2)) + μ ^ 2 * (g t) ^ 2) := by
    ext t; ring
  have hint_eq : ∫ t in (0 : ℝ)..T, (t - μ) ^ 2 * (g t) ^ 2 =
      (∫ t in (0 : ℝ)..T, t ^ 2 * (g t) ^ 2) - μ ^ 2 * factorNormSq T g := by
    rw [hexpand, intervalIntegral.integral_add (hi2.sub (hi1.const_mul (2 * μ)))
        (hi0.const_mul (μ ^ 2)),
      intervalIntegral.integral_sub hi2 (hi1.const_mul (2 * μ)),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    have hmean_mul : ∫ t in (0 : ℝ)..T, t * (g t) ^ 2 = μ * factorNormSq T g := by
      simp only [μ, factorMean]
      exact (div_mul_cancel₀ _ hg2_pos.ne').symm
    rw [hmean_mul]
    simp only [factorNormSq]
    ring
  have hint_le : ∫ t in (0 : ℝ)..T, (t - μ) ^ 2 * (g t) ^ 2 ≤ T / A ^ 2 := by
    rw [hint_eq]
    have : 0 ≤ μ ^ 2 * factorNormSq T g := mul_nonneg (sq_nonneg μ) hg2_pos.le
    linarith [hg4]
  unfold factorVar
  calc (∫ t in (0 : ℝ)..T, (t - μ) ^ 2 * (g t) ^ 2) / factorNormSq T g
      ≤ (T / A ^ 2) / factorNormSq T g := div_le_div_of_nonneg_right hint_le hg2_pos.le
    _ = (1 + A * T) / A ^ 2 := by rw [hg2]; field_simp

private lemma log_bounds_large {k : ℕ} (hk : 1000 ≤ k) :
    6 < Real.log (k : ℝ) ∧
    (1000 : ℝ) / 49 < (k : ℝ) / (Real.log (k : ℝ)) ^ 2 ∧
    3 < Real.log ((k : ℝ) / (Real.log (k : ℝ)) ^ 2) := by
  have hK : (1000 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  set K : ℝ := (k : ℝ)
  have hK_pos : (0 : ℝ) < K := by linarith
  have hexp1_hi : Real.exp 1 < 2.72 := by
    have h := Real.exp_bound' (x := (1 : ℝ)) (by norm_num) (by norm_num) (n := 5) (by norm_num)
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at h
    norm_num at h
    linarith
  have hexp1_lo : (2.71 : ℝ) < Real.exp 1 := by
    have h := Real.sum_le_exp_of_nonneg (x := (1 : ℝ)) (by norm_num) 6
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at h
    norm_num at h
    linarith
  have hlogK_gt6 : (6 : ℝ) < Real.log K := by
    rw [Real.lt_log_iff_exp_lt hK_pos]
    have h6 : Real.exp 6 = (Real.exp 1) ^ 6 := by rw [← Real.exp_nat_mul]; norm_num
    rw [h6]
    have hpow : (Real.exp 1) ^ 6 < (2.72 : ℝ) ^ 6 :=
      pow_lt_pow_left₀ hexp1_hi (Real.exp_pos 1).le (by norm_num)
    norm_num at hpow
    linarith
  have hlogK_pos : (0 : ℝ) < Real.log K := by linarith
  have hlog1000_lt7 : Real.log (1000 : ℝ) < 7 := by
    rw [Real.log_lt_iff_lt_exp (by norm_num)]
    have h7 : Real.exp 7 = (Real.exp 1) ^ 7 := by rw [← Real.exp_nat_mul]; norm_num
    rw [h7]
    have hpow : (2.71 : ℝ) ^ 7 < (Real.exp 1) ^ 7 :=
      pow_lt_pow_left₀ hexp1_lo (by norm_num) (by norm_num)
    norm_num at hpow
    linarith
  have h1B_gt : (1000 : ℝ) / 49 < K / (Real.log K) ^ 2 := by
    set x : ℝ := K / 1000
    have hx_ge1 : 1 ≤ x := by simp only [x]; linarith
    have hsqx_ge1 : 1 ≤ Real.sqrt x := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hx_ge1
    have hsqx_pos : 0 < Real.sqrt x := by linarith
    have hK_eq : K = 1000 * (Real.sqrt x) ^ 2 := by
      rw [Real.sq_sqrt (by linarith : 0 ≤ x)]; simp only [x]; ring
    have hlogK_lt : Real.log K < 7 * Real.sqrt x := by
      have h1 : Real.log K = Real.log 1000 + 2 * Real.log (Real.sqrt x) := by
        rw [hK_eq, Real.log_mul (by norm_num) (pow_ne_zero 2 hsqx_pos.ne'), Real.log_pow]
        ring
      have h2 : Real.log (Real.sqrt x) ≤ Real.sqrt x - 1 :=
        Real.log_le_sub_one_of_pos hsqx_pos
      linarith
    have hlogK_sq_lt : (Real.log K) ^ 2 < 49 * (K / 1000) := by
      have hsq : (Real.log K) ^ 2 < (7 * Real.sqrt x) ^ 2 :=
        pow_lt_pow_left₀ hlogK_lt hlogK_pos.le (by norm_num)
      calc (Real.log K) ^ 2 < (7 * Real.sqrt x) ^ 2 := hsq
        _ = 49 * (Real.sqrt x) ^ 2 := by ring
        _ = 49 * (K / 1000) := by rw [Real.sq_sqrt (by linarith : 0 ≤ x)]
    rw [div_lt_div_iff₀ (by norm_num) (pow_pos hlogK_pos 2)]
    linarith
  have hL_gt3 : (3 : ℝ) < Real.log (K / (Real.log K) ^ 2) := by
    rw [Real.lt_log_iff_exp_lt (div_pos hK_pos (pow_pos hlogK_pos 2))]
    have h3 : Real.exp 3 = (Real.exp 1) ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
    rw [h3]
    have hpow : (Real.exp 1) ^ 3 < (2.72 : ℝ) ^ 3 :=
      pow_lt_pow_left₀ hexp1_hi (Real.exp_pos 1).le (by norm_num)
    norm_num at hpow
    linarith
  exact ⟨hlogK_gt6, h1B_gt, hL_gt3⟩

private lemma maynardSup_ge_log_sub_large {k : ℕ} (hk : 1000 ≤ k) :
    Real.log (k : ℝ) - 2 * Real.log (Real.log (k : ℝ)) - 2 ≤ maynardSup k := by
  have hK : (1000 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hk1 : 1 ≤ k := by omega
  obtain ⟨K, hK_def⟩ : ∃ K : ℝ, K = (k : ℝ) := ⟨(k : ℝ), rfl⟩
  rw [← hK_def] at hK ⊢
  have hK_pos : (0 : ℝ) < K := by linarith
  obtain ⟨hlogK_gt6, h1B_gt', hL_gt3'⟩ := log_bounds_large hk
  rw [← hK_def] at hlogK_gt6 h1B_gt' hL_gt3'
  obtain ⟨logK, hlogK_def⟩ : ∃ logK : ℝ, logK = Real.log K := ⟨Real.log K, rfl⟩
  rw [← hlogK_def] at hlogK_gt6 h1B_gt' hL_gt3' ⊢
  have hlogK_pos : (0 : ℝ) < logK := by linarith
  obtain ⟨B, hB_def⟩ : ∃ B : ℝ, B = K / logK ^ 2 - 1 := ⟨_, rfl⟩
  have h1B_eq : 1 + B = K / logK ^ 2 := by rw [hB_def]; ring
  have h1B_gt : (1000 : ℝ) / 49 < 1 + B := by rw [h1B_eq]; exact h1B_gt'
  have hB_pos : 0 < B := by linarith
  have h1B_pos : 0 < 1 + B := by linarith
  obtain ⟨L, hL_def⟩ : ∃ L : ℝ, L = Real.log (1 + B) := ⟨_, rfl⟩
  have hL_eq : L = logK - 2 * Real.log logK := by
    rw [hL_def, h1B_eq, Real.log_div hK_pos.ne' (pow_ne_zero 2 hlogK_pos.ne'), Real.log_pow,
      ← hlogK_def]
    ring
  have hL_gt3 : (3 : ℝ) < L := by rw [hL_def, h1B_eq]; exact hL_gt3'
  have hL_pos : 0 < L := by linarith
  have hL_lt_logK : L < logK := by
    rw [hL_def, h1B_eq]
    calc Real.log (K / logK ^ 2) < Real.log K := by
          apply Real.log_lt_log (div_pos hK_pos (pow_pos hlogK_pos 2))
          rw [div_lt_iff₀ (pow_pos hlogK_pos 2)]
          have hsq1 : (1 : ℝ) < logK ^ 2 := by nlinarith [hlogK_gt6]
          exact lt_mul_of_one_lt_right hK_pos hsq1
      _ = logK := hlogK_def.symm
  obtain ⟨ε, hε_def⟩ : ∃ ε : ℝ, ε = 3 / (2 * L) := ⟨_, rfl⟩
  have hε_pos : 0 < ε := by rw [hε_def]; positivity
  have hε_lt_half : ε < 1 / 2 := by
    rw [hε_def, div_lt_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have h1mε_pos : 0 < 1 - ε := by linarith
  obtain ⟨c, hc_def⟩ : ∃ c : ℝ, c = (1 + B) / B * L - 1 := ⟨_, rfl⟩
  have hc_gt : L - 1 < c := by
    have h1 : (1 : ℝ) < (1 + B) / B := by rw [one_lt_div hB_pos]; linarith
    have h2 : L < (1 + B) / B * L := lt_mul_of_one_lt_left hL_pos h1
    linarith [hc_def]
  have hc_gt2 : 2 < c := by linarith
  have hc_pos : 0 < c := by linarith
  have hc_lt_L : c < L := by
    have hlog_lt : L < B := by
      have h := Real.log_lt_sub_one_of_pos h1B_pos (by linarith : (1 + B) ≠ 1)
      linarith [hL_def]
    have hLB : L / B < 1 := (div_lt_one hB_pos).2 hlog_lt
    have hc_eq : c = L + L / B - 1 := by rw [hc_def]; field_simp; ring
    linarith
  have hLc_gt1 : 1 < L / c := (one_lt_div hc_pos).2 hc_lt_L
  have hLc_lt : L / c < 3 / 2 := by
    rw [div_lt_div_iff₀ hc_pos (by norm_num)]
    linarith
  obtain ⟨A, hA_def⟩ : ∃ A : ℝ, A = K * c / (1 - ε) := ⟨_, rfl⟩
  have hA_pos : 0 < A := by rw [hA_def]; positivity
  obtain ⟨T, hT_def⟩ : ∃ T : ℝ, T = B / A := ⟨_, rfl⟩
  have hT_pos : 0 < T := by rw [hT_def]; positivity
  have hAT : A * T = B := by rw [hT_def]; exact mul_div_cancel₀ B hA_pos.ne'
  have hg : IsProductFactor T (maynardG A T) := isProductFactor_maynardG hA_pos hT_pos
  obtain ⟨hg1, hg2, hg3, _⟩ := maynardG_integrals hA_pos hT_pos
  rw [hAT] at hg1 hg2 hg3
  rw [← hL_def] at hg1 hg3
  have hg2_pos : 0 < factorNormSq T (maynardG A T) := by rw [hg2]; positivity
  have hμ_eq : factorMean T (maynardG A T) = c / A := by
    unfold factorMean
    rw [hg3, hg2, hT_def, hc_def]
    field_simp
  have hT_lt : T < ε / 2 := by
    have hT_eq : T = B * (1 - ε) / (K * c) := by rw [hT_def, hA_def]; field_simp
    have h1 : T < 1 / (2 * logK ^ 2) := by
      rw [hT_eq, div_lt_div_iff₀ (by positivity) (by positivity)]
      have hB_lt : B * (1 - ε) < 1 + B := by
        have h1 : B * (1 - ε) < B * 1 := mul_lt_mul_of_pos_left (by linarith) hB_pos
        linarith
      have h1B_K : (1 + B) * logK ^ 2 = K := by
        rw [h1B_eq]; exact div_mul_cancel₀ K (pow_ne_zero 2 hlogK_pos.ne')
      have hKc : 2 * K < K * c := by linarith [mul_lt_mul_of_pos_left hc_gt2 hK_pos]
      have hmul : B * (1 - ε) * (2 * logK ^ 2) < (1 + B) * (2 * logK ^ 2) :=
        mul_lt_mul_of_pos_right hB_lt (by positivity)
      linarith
    have h2 : 1 / (2 * logK ^ 2) < 3 / (4 * logK) := by
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]
      have : logK < logK ^ 2 := by nlinarith [hlogK_gt6]
      linarith
    have h3 : 3 / (4 * logK) < ε / 2 := by
      have hε2 : ε / 2 = 3 / (4 * L) := by rw [hε_def]; ring
      rw [hε2, div_lt_div_iff₀ (by positivity) (by positivity)]
      linarith
    linarith
  have hk_sub : ((k - 1 : ℕ) : ℝ) = K - 1 := by
    rw [Nat.cast_sub hk1, Nat.cast_one, ← hK_def]
  have hden_gt : ε / 2 < 1 - T - ((k - 1 : ℕ) : ℝ) * factorMean T (maynardG A T) := by
    rw [hk_sub, hμ_eq]
    have hKA : K * (c / A) = 1 - ε := by rw [hA_def]; field_simp
    have hcA_pos : 0 < c / A := by positivity
    have hring : 1 - T - (K - 1) * (c / A) = 1 - K * (c / A) - T + c / A := by ring
    rw [hring, hKA]
    linarith
  have hμ : ((k - 1 : ℕ) : ℝ) * factorMean T (maynardG A T) < 1 - T := by linarith
  have hvar_le : factorVar T (maynardG A T) ≤ (1 + B) / A ^ 2 := by
    simpa only [hAT] using maynardG_factorVar_le hA_pos hT_pos
  have hvar_nonneg : 0 ≤ factorVar T (maynardG A T) := by
    unfold factorVar
    exact div_nonneg (intervalIntegral.integral_nonneg hT_pos.le (fun t _ => by positivity))
      hg2_pos.le
  have hbound := maynardSup_ge_prod_bound (k := k) hg hμ
  rw [← hK_def] at hbound
  obtain ⟨M, hM_def⟩ : ∃ M : ℝ, M = K * ((∫ t in (0 : ℝ)..T, maynardG A T t) ^ 2 /
      factorNormSq T (maynardG A T)) := ⟨_, rfl⟩
  obtain ⟨D, hD_def⟩ : ∃ D : ℝ, D = ((k - 1 : ℕ) : ℝ) * factorVar T (maynardG A T) /
      (1 - T - ((k - 1 : ℕ) : ℝ) * factorMean T (maynardG A T)) ^ 2 := ⟨_, rfl⟩
  rw [← hM_def, ← hD_def] at hbound
  have hM_eq : M = (1 - ε) * (L + L / c) := by
    have hc1 : (1 + B) * L = B * (c + 1) := by
      rw [hc_def]; field_simp; ring
    have hM1 : M = (1 - ε) * ((1 + B) * L ^ 2) / (B * c) := by
      rw [hM_def, hg1, hg2, hT_def, hA_def]; field_simp
    rw [hM1]
    have hnum : (1 + B) * L ^ 2 = B * (c + 1) * L := by
      calc (1 + B) * L ^ 2 = ((1 + B) * L) * L := by ring
        _ = B * (c + 1) * L := by rw [hc1]
    rw [hnum]
    field_simp
  have hM_gt : L - 1 < M := by
    rw [hM_eq]
    have h1 : (1 - ε) * (L + 1) < (1 - ε) * (L + L / c) :=
      mul_lt_mul_of_pos_left (by linarith) h1mε_pos
    have h2 : (1 - ε) * (L + 1) = L - 1 / 2 - 3 / (2 * L) := by
      rw [hε_def]; field_simp; ring
    have h3 : 3 / (2 * L) < 1 / 2 := by
      rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith
    linarith
  have hM_pos : 0 < M := by linarith
  have hM_lt : M < 3 / 2 * logK := by
    rw [hM_eq]
    have h1 : (1 - ε) * (L + L / c) < 1 * (L + L / c) :=
      mul_lt_mul_of_pos_right (by linarith) (by positivity)
    linarith
  have hD_lt : D < 4 / logK ^ 2 := by
    have hnum_le : ((k - 1 : ℕ) : ℝ) * factorVar T (maynardG A T) ≤
        (1 - ε) ^ 2 / (logK ^ 2 * c ^ 2) := by
      calc ((k - 1 : ℕ) : ℝ) * factorVar T (maynardG A T)
          ≤ K * factorVar T (maynardG A T) := by
            rw [hk_sub]
            exact mul_le_mul_of_nonneg_right (by linarith) hvar_nonneg
        _ ≤ K * ((1 + B) / A ^ 2) := mul_le_mul_of_nonneg_left hvar_le hK_pos.le
        _ = (1 - ε) ^ 2 / (logK ^ 2 * c ^ 2) := by
            rw [hA_def, h1B_eq]; field_simp
    have hden_sq : (ε / 2) ^ 2 < (1 - T - ((k - 1 : ℕ) : ℝ) * factorMean T (maynardG A T)) ^ 2 :=
      pow_lt_pow_left₀ hden_gt (by positivity) (by norm_num)
    have hden_pos : 0 < (1 - T - ((k - 1 : ℕ) : ℝ) * factorMean T (maynardG A T)) ^ 2 := by
      positivity
    calc D = ((k - 1 : ℕ) : ℝ) * factorVar T (maynardG A T) /
            (1 - T - ((k - 1 : ℕ) : ℝ) * factorMean T (maynardG A T)) ^ 2 := hD_def
      _ ≤ ((1 - ε) ^ 2 / (logK ^ 2 * c ^ 2)) /
            (1 - T - ((k - 1 : ℕ) : ℝ) * factorMean T (maynardG A T)) ^ 2 :=
          div_le_div_of_nonneg_right hnum_le hden_pos.le
      _ < ((1 - ε) ^ 2 / (logK ^ 2 * c ^ 2)) / (ε / 2) ^ 2 :=
          div_lt_div_of_pos_left (by positivity) (by positivity) hden_sq
      _ = (16 / 9) * (1 - ε) ^ 2 * (L / c) ^ 2 / logK ^ 2 := by
          rw [hε_def]; field_simp; ring
      _ < (16 / 9) * 1 * (3 / 2) ^ 2 / logK ^ 2 := by
          have h1 : (1 - ε) ^ 2 < 1 := by
            have := pow_lt_pow_left₀ (by linarith : 1 - ε < 1) h1mε_pos.le (by norm_num : 2 ≠ 0)
            simpa using this
          have h2 : (L / c) ^ 2 < (3 / 2) ^ 2 :=
            pow_lt_pow_left₀ hLc_lt (by positivity) (by norm_num)
          have h3 : (1 - ε) ^ 2 * (L / c) ^ 2 < 1 * (3 / 2) ^ 2 :=
            mul_lt_mul'' h1 h2 (sq_nonneg _) (sq_nonneg _)
          have h4 : (16 / 9 : ℝ) * (1 - ε) ^ 2 * (L / c) ^ 2 <
              (16 / 9) * 1 * (3 / 2) ^ 2 := by
            linarith
          exact div_lt_div_of_pos_right h4 (pow_pos hlogK_pos 2)
      _ = 4 / logK ^ 2 := by ring
  have hD_nonneg : 0 ≤ D := by
    rw [hD_def]
    exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) hvar_nonneg) (sq_nonneg _)
  have hMD_lt : M * D < 1 := by
    have h1 : M * D < (3 / 2 * logK) * (4 / logK ^ 2) :=
      mul_lt_mul'' hM_lt hD_lt hM_pos.le hD_nonneg
    have h2 : (3 / 2 * logK) * (4 / logK ^ 2) = 6 / logK := by field_simp; ring
    have h3 : 6 / logK < 1 := (div_lt_one hlogK_pos).2 hlogK_gt6
    linarith
  have hfinal : L - 2 ≤ M * (1 - D) := by
    have : M * (1 - D) = M - M * D := by ring
    linarith
  rw [← hL_eq]
  exact hfinal.trans hbound

/-- Unconditional asymptotic lower bound on the Maynard-Tao variational supremum:
`log k - 2 log log k - 2 ≤ M_k` for all `k ≥ 2`. -/
theorem maynardSup_ge_log_sub {k : ℕ} (hk : 2 ≤ k) :
    Real.log (k : ℝ) - 2 * Real.log (Real.log (k : ℝ)) - 2 ≤ maynardSup k := by
  by_cases h : k < 1000
  · have h1 := log_sub_two_log_log_lt_four_thirds hk h
    have h2 := maynardSup_ge_two_mul_div k
    have hk' : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have h3 : (4 : ℝ) / 3 ≤ (2 * (k : ℝ)) / ((k : ℝ) + 1) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      linarith
    linarith
  · exact maynardSup_ge_log_sub_large (by omega)

/-- Explicit threshold exceeding the Bombieri-Vinogradov barrier `4`:
`4 < M_k` for all `k ≥ 100000`. -/
theorem maynardSup_gt_four_of_ge {k : ℕ} (hk : 100000 ≤ k) :
    4 < maynardSup k := by
  have hk2 : 2 ≤ k := by omega
  have hge := maynardSup_ge_log_sub hk2
  set L : ℝ := Real.log (k : ℝ)
  have hexp1_le : Real.exp (1 / 20 : ℝ) ≤ 20 / 19 := by
    have h1 := Real.add_one_le_exp (-(1 / 20 : ℝ))
    rw [Real.exp_neg] at h1
    have hpos : 0 < Real.exp (1 / 20 : ℝ) := Real.exp_pos _
    rw [le_inv_comm₀ (by norm_num) hpos] at h1
    linarith
  have hexp1 : Real.exp 1 < 28 / 10 := by
    have h1 : Real.exp 1 = (Real.exp (1 / 20 : ℝ)) ^ 20 := by
      rw [← Real.exp_nat_mul]
      norm_num
    rw [h1]
    have h2 : (Real.exp (1 / 20 : ℝ)) ^ 20 ≤ (20 / 19 : ℝ) ^ 20 :=
      pow_le_pow_left₀ (Real.exp_pos _).le hexp1_le 20
    have h3 : (20 / 19 : ℝ) ^ 20 < 28 / 10 := by norm_num
    linarith
  have hL : 11 < L := by
    have h1 : Real.exp 11 = (Real.exp 1) ^ 11 := by
      rw [← Real.exp_nat_mul]
      norm_num
    have h2 : (Real.exp 1) ^ 11 < (28 / 10 : ℝ) ^ 11 :=
      pow_lt_pow_left₀ hexp1 (Real.exp_pos _).le (by norm_num)
    have h3 : (28 / 10 : ℝ) ^ 11 < 100000 := by norm_num
    have hk_cast : (100000 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hexp11 : Real.exp 11 < (k : ℝ) := by linarith
    have hlog := Real.log_lt_log (Real.exp_pos 11) hexp11
    rw [Real.log_exp] at hlog
    exact hlog
  have hexp52 : 11 < Real.exp (5 / 2 : ℝ) := by
    have h1 : (13 / 12 : ℝ) ≤ Real.exp (1 / 12 : ℝ) := by
      have := Real.add_one_le_exp (1 / 12 : ℝ)
      linarith
    have h2 : (13 / 12 : ℝ) ^ 30 ≤ (Real.exp (1 / 12 : ℝ)) ^ 30 :=
      pow_le_pow_left₀ (by norm_num) h1 30
    have h3 : (Real.exp (1 / 12 : ℝ)) ^ 30 = Real.exp (5 / 2 : ℝ) := by
      rw [← Real.exp_nat_mul]
      norm_num
    have h4 : (11 : ℝ) < (13 / 12 : ℝ) ^ 30 := by norm_num
    linarith
  have hL_pos : 0 < L := by linarith
  have hlogL : Real.log L < L / 11 + 3 / 2 := by
    have hdiv_pos : 0 < L / Real.exp (5 / 2 : ℝ) := div_pos hL_pos (Real.exp_pos _)
    have h1 := Real.log_le_sub_one_of_pos hdiv_pos
    rw [Real.log_div hL_pos.ne' (Real.exp_pos _).ne', Real.log_exp] at h1
    have h2 : L / Real.exp (5 / 2 : ℝ) < L / 11 :=
      div_lt_div_of_pos_left hL_pos (by norm_num) hexp52
    linarith
  linarith

/-- The Maynard-Tao variational supremum `M_k` diverges to `+∞` as `k → ∞`. -/
theorem tendsto_maynardSup_atTop :
    Filter.Tendsto maynardSup Filter.atTop Filter.atTop := by
  rw [Filter.tendsto_atTop]
  intro b
  rw [Filter.eventually_atTop]
  refine ⟨max 2 (Nat.ceil (Real.exp (2 * (b + 6)))), fun k hk => ?_⟩
  have hk2 : 2 ≤ k := le_trans (le_max_left _ _) hk
  have hk_exp : Real.exp (2 * (b + 6)) ≤ (k : ℝ) := by
    calc
      Real.exp (2 * (b + 6)) ≤ (Nat.ceil (Real.exp (2 * (b + 6))) : ℝ) := Nat.le_ceil _
      _ ≤ (k : ℝ) := by exact_mod_cast le_trans (le_max_right _ _) hk
  have hy_pos : 0 < Real.log (k : ℝ) := by
    apply Real.log_pos
    have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
    linarith
  have hlog_div : Real.log (Real.log (k : ℝ) / 4) ≤ Real.log (k : ℝ) / 4 - 1 :=
    Real.log_le_sub_one_of_pos (by positivity)
  rw [Real.log_div hy_pos.ne' (by norm_num)] at hlog_div
  have hlog4 : Real.log (4 : ℝ) ≤ 3 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4)
    linarith
  have hy_ge : 2 * (b + 6) ≤ Real.log (k : ℝ) := by
    have h := Real.log_le_log (Real.exp_pos _) hk_exp
    rwa [Real.log_exp] at h
  have hsup := maynardSup_ge_log_sub hk2
  linarith

end PaperLib.NumberTheory.Sieve.MaynardTaoFdn.MaynardSimplexRatio
