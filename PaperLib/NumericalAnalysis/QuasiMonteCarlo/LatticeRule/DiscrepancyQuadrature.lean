module

public import PaperLib.NumberTheory.Discrepancy.Sequence
public import PaperLib.NumericalAnalysis.Approximation.Lagrange
public import PaperLib.NumericalAnalysis.Quadrature.LagrangeInterpolation

import Mathlib.Analysis.Calculus.Taylor

/-!
# Discrepancy-Driven Equal-Weight Quadrature and Smooth Cell-Average Interpolation

Equal-weight quadrature rules, multidimensional Weyl–Riemann integration convergence from vanishing
normalized $L_\infty$ star discrepancy on axis-aligned boxes and $[0, 1]^d$, sharp equidistant
Lobatto and left-endpoint nodal product bounds with Cauchy–Rolle remainders, and uniform convergence
of Lagrange interpolation of cell-averaged values for smooth functions on $[0, 1]$.

## Main definitions

* `PaperLib.Quadrature.equalWeightRule`: equal-weight quadrature functional
  $(\sum_{i : \iota} f(P_i)) / |\iota|$ on finite sample configurations `P : ι → α`.
* `PaperLib.Quadrature.leftEquidistantNodes`: left-endpoint equidistant nodes `k ↦ k / n` on
  `[0, 1)`.
* `PaperLib.Quadrature.cellAverageVal`: equidistant cell averages
  `n * ∫ u in (k / n)..((k + 1) / n), g u` on `[k / n, (k + 1) / n]`.
* `PaperLib.Lagrange.cellAverageInterpMap`: cell-average Lagrange reconstruction on `M + 1`
  left-equidistant nodes as a continuous map on `[0, 1]`.

## Main results

* `PaperLib.Quadrature.tendsto_indicator_axisBox_sum_div_of_tendsto_linfStarDiscrepancy`,
  `PaperLib.Quadrature.tendsto_equalWeightRule_Icc_of_tendsto_linfStarDiscrepancy`,
  `PaperLib.Quadrature.tendsto_indicator_axisBox_seqPrefix_of_isUniformlyDistributedCube`,
  `PaperLib.Quadrature.tendsto_equalWeightRule_seqPrefix_of_isUniformlyDistributedCube`,
  `PaperLib.Quadrature.tendsto_equalWeightRule_haltonSeq`: multidimensional Weyl–Riemann box and
  unit-cube quadrature convergence from vanishing normalized $L_\infty$ star discrepancy.
* `PaperLib.Lagrange.prod_abs_sub_equidistantUnitNodes_le`,
  `PaperLib.Lagrange.abs_sub_nodalReconstruct_equidistantUnitNodes_le`,
  `PaperLib.Lagrange.prod_abs_sub_leftEquidistantNodes_le`,
  `PaperLib.Lagrange.prod_abs_one_sub_leftEquidistantNodes`,
  `PaperLib.Lagrange.abs_sub_nodalReconstruct_leftEquidistantNodes_le`: sharp Cheney–Kincaid
  closed Lobatto and left-endpoint equidistant nodal product bounds and uniform Cauchy–Rolle
  interpolation remainders.
* `PaperLib.Lagrange.tendsto_cellAverage_nodalReconstruct_continuousMap`,
  `PaperLib.Lagrange.eventually_abs_sub_cellAverage_nodalReconstruct_lt`,
  `PaperLib.Lagrange.tendsto_sup_abs_sub_cellAverage_nodalReconstruct`,
  `PaperLib.Lagrange.tendsto_bestUniformError_of_cellAverage`,
  `PaperLib.Lagrange.tendsto_cellAverage_nodalReconstruct_sin`: uniform convergence in
  $C([0, 1], \mathbb{R})$ of Lagrange polynomials interpolating equidistant cell averages.

## References

* Harald Niederreiter, *Random Number Generation and Quasi-Monte Carlo Methods*, SIAM, 1992.
* Lauwerens Kuipers and Harald Niederreiter, *Uniform Distribution of Sequences*, John Wiley & Sons,
  1974.
* E. Ward Cheney and David R. Kincaid, *Numerical Mathematics and Computing*, Brooks/Cole, 1980.
* Walter Gautschi, *Numerical Analysis*, 2nd ed., Birkhäuser, 2011.
-/

public section
open MeasureTheory Set NumberTheory.Discrepancy
open PaperLib.MeasureTheory
open scoped BigOperators ENNReal Polynomial

namespace PaperLib.Quadrature
/-! ### 1. Equal-weight quadrature rules -/
section EqualWeightRule
variable {ι' ι α : Type*} [Fintype ι'] [Fintype ι]
/-- Equal-weight quadrature functional $(\sum_{i : \iota} f(P_i)) / |\iota|$ on `P : ι → α`. -/
noncomputable def equalWeightRule (P : ι → α) (f : α → ℝ) : ℝ :=
  (∑ i : ι, f (P i)) / (Fintype.card ι : ℝ)

theorem equalWeightRule_def (P : ι → α) (f : α → ℝ) :
    equalWeightRule P f = (∑ i : ι, f (P i)) / (Fintype.card ι : ℝ) := by rfl

@[simp, grind =] theorem equalWeightRule_zero (P : ι → α) : equalWeightRule P 0 = 0 := by
  simp [equalWeightRule_def]

@[simp, grind =] theorem equalWeightRule_add (P : ι → α) (f g : α → ℝ) :
    equalWeightRule P (f + g) = equalWeightRule P f + equalWeightRule P g := by
  simp [equalWeightRule_def, Finset.sum_add_distrib, add_div]

@[simp, grind =] theorem equalWeightRule_neg (P : ι → α) (f : α → ℝ) :
    equalWeightRule P (-f) = -equalWeightRule P f := by simp [equalWeightRule_def, neg_div]

@[simp, grind =] theorem equalWeightRule_sub (P : ι → α) (f g : α → ℝ) :
    equalWeightRule P (f - g) = equalWeightRule P f - equalWeightRule P g := by
  simp [equalWeightRule_def, Finset.sum_sub_distrib, sub_div]

@[simp, grind =] theorem equalWeightRule_smul (P : ι → α) (c : ℝ) (f : α → ℝ) :
    equalWeightRule P (c • f) = c * equalWeightRule P f := by
  simp [equalWeightRule_def, mul_div_assoc', Finset.mul_sum]

@[simp] theorem equalWeightRule_const [Nonempty ι] (P : ι → α) (c : ℝ) :
    equalWeightRule P (fun _ ↦ c) = c := by
  rw [equalWeightRule_def, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    mul_div_cancel_left₀ c (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)]

/-- Pointwise monotonicity of `PaperLib.Quadrature.equalWeightRule` on the sample points `P i`. -/
theorem equalWeightRule_mono (P : ι → α) {f g : α → ℝ} (hfg : ∀ i : ι, f (P i) ≤ g (P i)) :
    equalWeightRule P f ≤ equalWeightRule P g :=
  div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ ↦ hfg i) (Nat.cast_nonneg _)

@[simp, grind =] theorem equalWeightRule_comp_equiv (P : ι → α) (f : α → ℝ) (e : ι' ≃ ι) :
    equalWeightRule (P ∘ e) f = equalWeightRule P f := by
  rw [equalWeightRule_def, equalWeightRule_def, Fintype.card_congr e]
  exact congrArg (· / (Fintype.card ι : ℝ)) (e.sum_comp fun i ↦ f (P i))
end EqualWeightRule

/-! ### 2. Multidimensional Weyl–Riemann box and unit-cube quadrature convergence -/
private noncomputable def boxSubNode (a b : ℝ) (M k : ℕ) : ℝ := a + (k : ℝ) / (M : ℝ) * (b - a)

private lemma boxSubNode_mono {a b : ℝ} (hab : a ≤ b) {M k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    boxSubNode a b M k₁ ≤ boxSubNode a b M k₂ := by
  dsimp only [boxSubNode]; have := sub_nonneg.mpr hab; have : (k₁ : ℝ) ≤ k₂ := Nat.cast_le.mpr hk
  gcongr

private lemma disjoint_Ico_boxSubNode {a b : ℝ} (hab : a ≤ b) {M : ℕ} {k₁ k₂ : Fin M}
    (hne : k₁ ≠ k₂) : Disjoint (Set.Ico (boxSubNode a b M k₁.val) (boxSubNode a b M (k₁.val + 1)))
      (Set.Ico (boxSubNode a b M k₂.val) (boxSubNode a b M (k₂.val + 1))) := by
  rw [Set.disjoint_left]; intro x hx₁ hx₂
  rcases lt_trichotomy k₁.val k₂.val with hlt | heq | hgt
  · linarith [hx₁.2, hx₂.1, boxSubNode_mono hab (Nat.succ_le_of_lt hlt) (M := M)]
  · exact hne (Fin.ext heq)
  · linarith [hx₂.2, hx₁.1, boxSubNode_mono hab (Nat.succ_le_of_lt hgt) (M := M)]

private lemma mem_Ico_iff_exists_boxSubNode {a b : ℝ} (hab : a ≤ b) {M : ℕ} (hM : 1 ≤ M) (x : ℝ) :
    x ∈ Set.Ico a b ↔
      ∃ k : Fin M, x ∈ Set.Ico (boxSubNode a b M k.val) (boxSubNode a b M (k.val + 1)) := by
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  refine ⟨fun hx ↦ ?_, fun ⟨k, hk₁, hk₂⟩ ↦ ?_⟩
  · have hba : 0 < b - a := by linarith [hx.1, hx.2]
    let t : ℝ := (x - a) / (b - a) * (M : ℝ)
    have ht0 : 0 ≤ t := by positivity [sub_nonneg.mpr hx.1]
    have htM : t < (M : ℝ) := by
      have := (div_lt_one hba).mpr (by linarith [hx.2] : x - a < b - a); dsimp only [t]; nlinarith
    have hsimp : t * ((b - a) / (M : ℝ)) = x - a := by dsimp [t]; field_simp [hba.ne', hMpos.ne']
    refine ⟨⟨⌊t⌋₊, (Nat.floor_lt ht0).mpr htM⟩, ?_, ?_⟩
    · have hmul := mul_le_mul_of_nonneg_right (Nat.floor_le ht0) (div_nonneg hba.le hMpos.le)
      dsimp only [boxSubNode]; linarith [show (⌊t⌋₊ : ℝ) * ((b - a) / (M : ℝ)) =
        (⌊t⌋₊ : ℝ) / (M : ℝ) * (b - a) by ring]
    · have hmul := mul_lt_mul_of_pos_right (Nat.lt_floor_add_one t) (div_pos hba hMpos)
      dsimp only [boxSubNode]; push_cast; linarith [show ((⌊t⌋₊ : ℝ) + 1) * ((b - a) / (M : ℝ)) =
        ((⌊t⌋₊ : ℝ) + 1) / (M : ℝ) * (b - a) by ring]
  · have ha : a ≤ boxSubNode a b M k.val := by
      simpa [boxSubNode] using boxSubNode_mono hab (Nat.zero_le k.val) (M := M)
    have htop : boxSubNode a b M M = b := by dsimp only [boxSubNode]; field_simp [hMpos.ne']; ring
    exact ⟨ha.trans hk₁,
      hk₂.trans_le ((boxSubNode_mono hab (Nat.succ_le_of_lt k.isLt)).trans_eq htop)⟩

private lemma axisBox_subset_Icc {d : ℕ} (u v : Fin d → ℝ) : axisBox u v ⊆ Set.Icc u v :=
  fun _ hz ↦ ⟨fun i ↦ (mem_axisBox.mp hz i).1, fun i ↦ ((mem_axisBox.mp hz i).2).le⟩

private lemma axisBox_ae_eq_Icc {d : ℕ} (u v : Fin d → ℝ) : axisBox u v =ᵐ[volume] Set.Icc u v :=
  ae_eq_of_subset_of_measure_ge (axisBox_subset_Icc u v)
    (by rw [Real.volume_Icc_pi, axisBox_def, Real.volume_pi_Ico])
    (measurableSet_axisBox u v).nullMeasurableSet isCompact_Icc.measure_lt_top.ne

/-- **Multidimensional Weyl–Riemann box-indicator convergence**: for `axisBox u v ⊆ [0, 1]^d`, `f`
continuous on `[0, 1]^d`, and `P m : Fin (N m) → ℝ^d` (`1 ≤ N m` eventually) with
`linfStarDiscrepancy (P m) / N m → 0`, the empirical average of `(axisBox u v).indicator f`
converges to `∫ x in axisBox u v, f x`. -/
theorem tendsto_indicator_axisBox_sum_div_of_tendsto_linfStarDiscrepancy {d : ℕ} {N : ℕ → ℕ}
    {P : ∀ m, Fin (N m) → Fin d → ℝ} {u v : Fin d → ℝ}
    (hu : u ∈ Set.Icc (0 : Fin d → ℝ) 1) (hv : v ∈ Set.Icc (0 : Fin d → ℝ) 1)
    (huv : ∀ i, u i ≤ v i) {f : (Fin d → ℝ) → ℝ}
    (hf : ContinuousOn f (Set.Icc (0 : Fin d → ℝ) 1)) (hN : ∀ᶠ m in Filter.atTop, 1 ≤ N m)
    (hdisc : Filter.Tendsto (fun m ↦ linfStarDiscrepancy (P m) / (N m : ℝ)) Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun m ↦ (∑ i : Fin (N m), (axisBox u v).indicator f (P m i)) / (N m : ℝ))
      Filter.atTop (nhds (∫ x in axisBox u v, f x)) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨δ, hδ, hδ_uc⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hf) (ε / 3) (by positivity)
  obtain ⟨M, hM_gt⟩ := exists_nat_gt (1 / δ)
  have hM1 : 1 ≤ M := by
    by_contra h; obtain rfl : M = 0 := by omega
    linarith [show (0 : ℝ) < 1 / δ by positivity, show ((0 : ℕ) : ℝ) = 0 by norm_num]
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM1
  have hinvM : 1 / (M : ℝ) < δ :=
    (div_lt_iff₀ hMpos).mpr ((div_lt_iff₀ hδ).mp hM_gt |>.trans_eq (mul_comm _ _))
  let lo (g : Fin d → Fin M) (i : Fin d) : ℝ := boxSubNode (u i) (v i) M (g i).val
  let hi (g : Fin d → Fin M) (i : Fin d) : ℝ := boxSubNode (u i) (v i) M ((g i).val + 1)
  let Q (g : Fin d → Fin M) := axisBox (lo g) (hi g)
  let S (x : Fin d → ℝ) : ℝ := ∑ g : Fin d → Fin M, f (lo g) * (Q g).indicator 1 x
  have hlohi (g : Fin d → Fin M) (i : Fin d) : lo g i ≤ hi g i :=
    boxSubNode_mono (huv i) (Nat.le_succ _)
  have hlo_u (g : Fin d → Fin M) (i : Fin d) : u i ≤ lo g i := by
    simpa [lo, boxSubNode] using boxSubNode_mono (huv i) (Nat.zero_le (g i).val) (M := M)
  have hhi_v (g : Fin d → Fin M) (i : Fin d) : hi g i ≤ v i :=
    (boxSubNode_mono (huv i) (Nat.succ_le_of_lt (g i).isLt)).trans_eq
      (by dsimp only [boxSubNode]; field_simp [hMpos.ne']; ring)
  have hlo_mem (g : Fin d → Fin M) : lo g ∈ Set.Icc (0 : Fin d → ℝ) 1 :=
    ⟨fun i ↦ (hu.1 i).trans (hlo_u g i), fun i ↦ (hlohi g i).trans ((hhi_v g i).trans (hv.2 i))⟩
  have hhi_mem (g : Fin d → Fin M) : hi g ∈ Set.Icc (0 : Fin d → ℝ) 1 :=
    ⟨fun i ↦ (hlo_mem g).1 i |>.trans (hlohi g i), fun i ↦ (hhi_v g i).trans (hv.2 i)⟩
  have hQ_sub (g : Fin d → Fin M) : Q g ⊆ axisBox u v := fun z hz ↦
    mem_axisBox.mpr fun i ↦ ⟨(hlo_u g i).trans (mem_axisBox.mp hz i).1,
      ((mem_axisBox.mp hz i).2).trans_le (hhi_v g i)⟩
  have hbox_Icc : axisBox u v ⊆ Set.Icc (0 : Fin d → ℝ) 1 :=
    (axisBox_subset_Icc u v).trans (Set.Icc_subset_Icc hu.1 hv.2)
  have hpointwise (x : Fin d → ℝ) : |(axisBox u v).indicator f x - S x| ≤ ε / 3 := by
    by_cases hx : x ∈ axisBox u v
    · choose g₀ hg₀ using fun i ↦ (mem_Ico_iff_exists_boxSubNode (huv i) hM1 (x i)).mp
        (mem_axisBox.mp hx i)
      dsimp only [S]
      rw [Set.indicator_of_mem hx, Finset.sum_eq_single g₀ (fun g _ hne ↦ by
        obtain ⟨i, hi_ne⟩ : ∃ i, g i ≠ g₀ i := by
          by_contra hall; push Not at hall; exact hne (funext hall)
        rw [Set.indicator_of_notMem (fun hz ↦ Set.disjoint_left.mp
          (disjoint_Ico_boxSubNode (huv i) hi_ne) (mem_axisBox.mp hz i) (hg₀ i)), mul_zero])
        (fun hnot ↦ absurd (Finset.mem_univ g₀) hnot),
        Set.indicator_of_mem (mem_axisBox.mpr hg₀), Pi.one_apply, mul_one]
      have hdist : dist x (lo g₀) < δ := (dist_pi_lt_iff hδ).mpr fun i ↦ by
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (hg₀ i).1)]
        have hu0 : 0 ≤ u i := hu.1 i; have hv1 : v i ≤ 1 := hv.2 i
        have hlen : hi g₀ i - lo g₀ i = (v i - u i) / (M : ℝ) := by
          dsimp only [hi, lo, boxSubNode]; push_cast; ring
        have := hlen ▸ div_le_div_of_nonneg_right (by linarith : v i - u i ≤ 1) hMpos.le
        linarith [(hg₀ i).2]
      exact (Real.dist_eq (f x) (f (lo g₀)) ▸ hδ_uc x (hbox_Icc hx) (lo g₀) (hlo_mem g₀) hdist).le
    · dsimp only [S]; rw [Set.indicator_of_notMem hx, Finset.sum_eq_zero fun g _ ↦ by
        rw [Set.indicator_of_notMem (fun hxg ↦ hx (hQ_sub g hxg)), mul_zero], sub_self, abs_zero]
      positivity
  have hvol_lt : volume (axisBox u v) < ⊤ :=
    (measure_mono hbox_Icc).trans_lt isCompact_Icc.measure_lt_top
  have hQ_int (g : Fin d → Fin M) : IntegrableOn ((Q g).indicator (1 : (Fin d → ℝ) → ℝ))
      (axisBox u v) volume := (integrableOn_const hvol_lt.ne).indicator (measurableSet_axisBox _ _)
  have hS_int : IntegrableOn S (axisBox u v) volume :=
    integrable_finsetSum Finset.univ fun g _ ↦ (hQ_int g).const_mul (f (lo g))
  have hS_integral : ∫ x in axisBox u v, S x =
      ∑ g : Fin d → Fin M, f (lo g) * volume.real (Q g) := by
    dsimp only [S]; rw [integral_finsetSum Finset.univ fun g _ ↦ (hQ_int g).const_mul (f (lo g))]
    refine Finset.sum_congr rfl fun g _ ↦ ?_
    rw [integral_const_mul, setIntegral_indicator (measurableSet_axisBox _ _),
      Set.inter_eq_right.mpr (hQ_sub g)]
    simp only [Pi.one_apply, setIntegral_const, smul_eq_mul, mul_one]
  have hint_diff : |(∫ x in axisBox u v, f x) - ∫ x in axisBox u v, S x| ≤ ε / 3 := by
    rw [← integral_sub (hf.integrableOn_Icc.mono_set hbox_Icc) hS_int, ← Real.norm_eq_abs]
    have hvol_le : volume.real (axisBox u v) ≤ 1 := (volume_real_axisBox huv).trans_le
      (Finset.prod_le_one₀ (fun i _ ↦ sub_nonneg.mpr (huv i)) fun i _ ↦ by
        have hu0 : 0 ≤ u i := hu.1 i; have hv1 : v i ≤ 1 := hv.2 i; linarith)
    exact (norm_setIntegral_le_of_norm_le_const hvol_lt fun x hx ↦ by
      rw [Real.norm_eq_abs, ← Set.indicator_of_mem hx f]; exact hpointwise x).trans (by nlinarith)
  let W : ℝ := (∑ g : Fin d → Fin M, |f (lo g)|) * (2 : ℝ) ^ d
  have hW_lim : Filter.Tendsto (fun m ↦ W * (linfStarDiscrepancy (P m) / (N m : ℝ)))
      Filter.atTop (nhds 0) := by simpa only [mul_zero] using hdisc.const_mul W
  obtain ⟨m₀, hm₀⟩ := Filter.eventually_atTop.mp (hN.and (Filter.eventually_atTop.mpr
    (Metric.tendsto_atTop.mp hW_lim (ε / 3) (by positivity))))
  refine ⟨m₀, fun m hm ↦ ?_⟩
  obtain ⟨hNm1, hWm⟩ := hm₀ m hm; have hNm_pos : (0 : ℝ) < (N m : ℝ) := by exact_mod_cast hNm1
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (mul_nonneg
    (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (by positivity))
    (div_nonneg (linfStarDiscrepancy_nonneg _) hNm_pos.le))] at hWm
  have hemp_diff : |(∑ i : Fin (N m), (axisBox u v).indicator f (P m i)) / (N m : ℝ) -
      (∑ i : Fin (N m), S (P m i)) / (N m : ℝ)| ≤ ε / 3 := by
    rw [← sub_div, ← Finset.sum_sub_distrib, abs_div, abs_of_pos hNm_pos]
    exact (div_le_div_of_nonneg_right ((Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun i _ ↦ hpointwise (P m i))) hNm_pos.le).trans_eq
      (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        mul_div_cancel_left₀ _ hNm_pos.ne'])
  have hS_emp_eq : (∑ i : Fin (N m), S (P m i)) / (N m : ℝ) = ∑ g : Fin d → Fin M,
      f (lo g) * ((pointCount (P m) (Q g) : ℝ) / (N m : ℝ)) := by
    dsimp only [S]; rw [Finset.sum_comm, Finset.sum_div]
    exact Finset.sum_congr rfl fun g _ ↦ by
      rw [← Finset.mul_sum, mul_div_assoc, cast_pointCount_eq_sum_indicator]
  have hS_disc : |(∑ i : Fin (N m), S (P m i)) / (N m : ℝ) - ∫ x in axisBox u v, S x| < ε / 3 := by
    rw [hS_emp_eq, hS_integral, ← Finset.sum_sub_distrib]
    refine ((Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum (g := fun g ↦ |f (lo g)| * (linfExtremeDiscrepancy (P m) / (N m : ℝ)))
        fun g _ ↦ ?_)).trans_lt ?_
    · rw [← mul_sub, abs_mul,
        show (pointCount (P m) (Q g) : ℝ) / (N m : ℝ) - volume.real (Q g) =
          localDiscrepancy (P m) (Q g) / (N m : ℝ) by
          rw [localDiscrepancy_def]; field_simp [hNm_pos.ne'], abs_div, abs_of_pos hNm_pos]
      exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
        (abs_localDiscrepancy_le_linfExtremeDiscrepancy (P m) (hlo_mem g) (hhi_mem g) (hlohi g))
        hNm_pos.le) (abs_nonneg _)
    · rw [← Finset.sum_mul]
      exact ((mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
        (linfExtremeDiscrepancy_le_two_pow_mul_star (P m)) hNm_pos.le)
        (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)).trans_eq (by ring)).trans_lt hWm
  rw [Real.dist_eq]
  have htri1 := abs_sub_le ((∑ i : Fin (N m), (axisBox u v).indicator f (P m i)) / (N m : ℝ))
    ((∑ i : Fin (N m), S (P m i)) / (N m : ℝ)) (∫ x in axisBox u v, f x)
  have htri2 := abs_sub_le ((∑ i : Fin (N m), S (P m i)) / (N m : ℝ))
    (∫ x in axisBox u v, S x) (∫ x in axisBox u v, f x)
  rw [abs_sub_comm (∫ x in axisBox u v, S x)] at htri2; linarith

/-- **Unit-cube equal-weight quadrature convergence**: for `f` continuous on `[0, 1]^d` and
`P m : Fin (N m) → ℝ^d` eventually nonempty in `[0, 1]^d` with `linfStarDiscrepancy (P m) / N m`
tending to `0`, `equalWeightRule (P m) f` converges to `∫ x in Set.Icc 0 1, f x`. -/
theorem tendsto_equalWeightRule_Icc_of_tendsto_linfStarDiscrepancy {d : ℕ} {N : ℕ → ℕ}
    {P : ∀ m, Fin (N m) → Fin d → ℝ} {f : (Fin d → ℝ) → ℝ}
    (hf : ContinuousOn f (Set.Icc (0 : Fin d → ℝ) 1)) (hN : ∀ᶠ m in Filter.atTop, 1 ≤ N m)
    (hmem : ∀ᶠ m in Filter.atTop, ∀ i, P m i ∈ Set.Icc (0 : Fin d → ℝ) 1)
    (hdisc : Filter.Tendsto (fun m ↦ linfStarDiscrepancy (P m) / (N m : ℝ)) Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun m ↦ equalWeightRule (P m) f) Filter.atTop
      (nhds (∫ x in Set.Icc (0 : Fin d → ℝ) 1, f x)) := by
  have h0_mem : (0 : Fin d → ℝ) ∈ Set.Icc (0 : Fin d → ℝ) 1 := ⟨le_rfl, fun _ ↦ zero_le_one⟩
  have h1_mem : (1 : Fin d → ℝ) ∈ Set.Icc (0 : Fin d → ℝ) 1 := ⟨fun _ ↦ zero_le_one, le_rfl⟩
  have h01_le : ∀ i : Fin d, (0 : Fin d → ℝ) i ≤ (1 : Fin d → ℝ) i := fun _ ↦ zero_le_one
  have hbox_lim := tendsto_indicator_axisBox_sum_div_of_tendsto_linfStarDiscrepancy
    h0_mem h1_mem h01_le hf hN hdisc
  rw [setIntegral_congr_set (axisBox_ae_eq_Icc 0 1)] at hbox_lim
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0 h0_mem)
  have hdiff_zero : Filter.Tendsto (fun m ↦ equalWeightRule (P m) f -
      (∑ i : Fin (N m), (axisBox 0 1).indicator f (P m i)) / (N m : ℝ)) Filter.atTop (nhds 0) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hupper : Filter.Tendsto (fun m ↦ B * (linfStarDiscrepancy (P m) / (N m : ℝ)))
        Filter.atTop (nhds 0) := by simpa only [mul_zero] using hdisc.const_mul B
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
      (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
      ((hN.and hmem).mono fun m ⟨hNm1, hmI⟩ ↦ ?_)
    have hNm_pos : (0 : ℝ) < (N m : ℝ) := by exact_mod_cast hNm1
    rw [sub_zero, Real.norm_eq_abs, equalWeightRule_def, Fintype.card_fin, ← sub_div,
      ← Finset.sum_sub_distrib, abs_div, abs_of_pos hNm_pos]
    have hpt (i : Fin (N m)) : |f (P m i) - (axisBox 0 1).indicator f (P m i)| ≤
        B * (1 - (axisBox (0 : Fin d → ℝ) 1).indicator 1 (P m i)) := by
      by_cases hi : P m i ∈ axisBox (0 : Fin d → ℝ) 1
      · simp [hi]
      · rw [Set.indicator_of_notMem hi, Set.indicator_of_notMem hi, sub_zero, sub_zero, mul_one,
          ← Real.norm_eq_abs]; exact hB (P m i) (hmI i)
    have hcnt_diff : (N m : ℝ) - (pointCount (P m) (axisBox (0 : Fin d → ℝ) 1) : ℝ) ≤
        linfStarDiscrepancy (P m) := by
      have hloc : localDiscrepancy (P m) (axisBox (0 : Fin d → ℝ) 1) =
          (pointCount (P m) (axisBox (0 : Fin d → ℝ) 1) : ℝ) - (N m : ℝ) := by
        rw [localDiscrepancy_def, volume_real_axisBox_zero h01_le]; simp
      linarith [(abs_le.mp (abs_localDiscrepancy_le_linfStarDiscrepancy (P m) h1_mem)).1]
    exact (div_le_div_of_nonneg_right ((Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun i _ ↦ hpt i)) hNm_pos.le).trans
      (by rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul, mul_one, ← cast_pointCount_eq_sum_indicator,
            mul_div_assoc]
          exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hcnt_diff hNm_pos.le) hB0)
  simpa only [add_zero, add_sub_cancel] using hbox_lim.add hdiff_zero

/-- Sequence corollary of `tendsto_indicator_axisBox_sum_div_of_tendsto_linfStarDiscrepancy`. -/
theorem tendsto_indicator_axisBox_seqPrefix_of_isUniformlyDistributedCube {d : ℕ}
    {ω : ℕ → Fin d → ℝ} (hω : IsUniformlyDistributedCube ω) {u v : Fin d → ℝ}
    (hu : u ∈ Set.Icc (0 : Fin d → ℝ) 1) (hv : v ∈ Set.Icc (0 : Fin d → ℝ) 1)
    (huv : ∀ i, u i ≤ v i) {f : (Fin d → ℝ) → ℝ} (hf : ContinuousOn f (Set.Icc (0 : Fin d → ℝ) 1)) :
    Filter.Tendsto (fun N : ℕ ↦ (∑ i : Fin N,
      (axisBox u v).indicator f (seqPrefix ω N i)) / (N : ℝ))
      Filter.atTop (nhds (∫ x in axisBox u v, f x)) := by
  have hdisc := (isUniformlyDistributedCube_iff_tendsto_seqStarDiscrepancy ω).mp hω
  rw [show seqStarDiscrepancy ω = fun N ↦ linfStarDiscrepancy (seqPrefix ω N) / (N : ℝ) from
    funext (seqStarDiscrepancy_def ω)] at hdisc
  exact tendsto_indicator_axisBox_sum_div_of_tendsto_linfStarDiscrepancy hu hv huv hf
    (Filter.eventually_ge_atTop 1) hdisc

/-- Sequence corollary of `tendsto_equalWeightRule_Icc_of_tendsto_linfStarDiscrepancy`. -/
theorem tendsto_equalWeightRule_seqPrefix_of_isUniformlyDistributedCube {d : ℕ}
    {ω : ℕ → Fin d → ℝ} (hω : IsUniformlyDistributedCube ω)
    (hmem : ∀ n, 1 ≤ n → ω n ∈ Set.Icc (0 : Fin d → ℝ) 1)
    {f : (Fin d → ℝ) → ℝ} (hf : ContinuousOn f (Set.Icc (0 : Fin d → ℝ) 1)) :
    Filter.Tendsto (fun N : ℕ ↦ equalWeightRule (seqPrefix ω N) f)
      Filter.atTop (nhds (∫ x in Set.Icc (0 : Fin d → ℝ) 1, f x)) := by
  have hdisc := (isUniformlyDistributedCube_iff_tendsto_seqStarDiscrepancy ω).mp hω
  rw [show seqStarDiscrepancy ω = fun N ↦ linfStarDiscrepancy (seqPrefix ω N) / (N : ℝ) from
    funext (seqStarDiscrepancy_def ω)] at hdisc
  refine tendsto_equalWeightRule_Icc_of_tendsto_linfStarDiscrepancy hf
    (Filter.eventually_ge_atTop 1) (Filter.Eventually.of_forall fun N i ↦ ?_) hdisc
  rw [seqPrefix_apply]; exact hmem (i.val + 1) (Nat.le_add_left 1 i.val)

/-- Non-vacuity witness: the `d`-dimensional Halton sequence achieves equal-weight quadrature
convergence on every continuous `f` on `[0, 1]^d`. -/
theorem tendsto_equalWeightRule_haltonSeq (d : ℕ) {f : (Fin d → ℝ) → ℝ}
    (hf : ContinuousOn f (Set.Icc (0 : Fin d → ℝ) 1)) :
    Filter.Tendsto (fun N : ℕ ↦ equalWeightRule (seqPrefix (haltonSeq d) N) f)
      Filter.atTop (nhds (∫ x in Set.Icc (0 : Fin d → ℝ) 1, f x)) :=
  tendsto_equalWeightRule_seqPrefix_of_isUniformlyDistributedCube
    (isUniformlyDistributedCube_haltonSeq d) (fun n _ ↦ by
      have h := haltonSeq_mem_unitCube d n
      exact ⟨fun i ↦ (mem_unitCube.mp h i).1, fun i ↦ ((mem_unitCube.mp h i).2).le⟩) hf

/-! ### 3. Left-endpoint equidistant nodes and cell-average values -/

/-- Left-endpoint equidistant nodes `k ↦ k / n` on `[0, 1)` for `k : Fin n`. -/
noncomputable def leftEquidistantNodes (n : ℕ) (k : Fin n) : ℝ := (k.val : ℝ) / (n : ℝ)

theorem leftEquidistantNodes_def (n : ℕ) :
    leftEquidistantNodes n = fun k : Fin n ↦ (k.val : ℝ) / (n : ℝ) := by rfl

@[simp, grind =] theorem leftEquidistantNodes_apply (n : ℕ) (k : Fin n) :
    leftEquidistantNodes n k = (k.val : ℝ) / (n : ℝ) := by rfl

/-- The left-endpoint equidistant nodes `leftEquidistantNodes n` are strictly increasing. -/
theorem strictMono_leftEquidistantNodes (n : ℕ) : StrictMono (leftEquidistantNodes n) :=
  fun i _ hij ↦ div_lt_div_of_pos_right (Nat.cast_lt.mpr hij)
    (Nat.cast_pos.mpr (Nat.zero_lt_of_lt i.isLt))

/-- The left-endpoint equidistant nodes `leftEquidistantNodes n` are pairwise distinct. -/
theorem injective_leftEquidistantNodes (n : ℕ) : Function.Injective (leftEquidistantNodes n) :=
  (strictMono_leftEquidistantNodes n).injective

/-- Every left-endpoint equidistant node lies in `[0, 1)`. -/
theorem leftEquidistantNodes_mem_Ico (n : ℕ) (k : Fin n) :
    leftEquidistantNodes n k ∈ Set.Ico (0 : ℝ) 1 := by
  have hn : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt k.isLt)
  exact ⟨div_nonneg (Nat.cast_nonneg _) hn.le, (div_lt_one hn).mpr (Nat.cast_lt.mpr k.isLt)⟩

/-- Every left-endpoint equidistant node lies in `[0, 1]`. -/
theorem leftEquidistantNodes_mem_Icc (n : ℕ) (k : Fin n) :
    leftEquidistantNodes n k ∈ Set.Icc (0 : ℝ) 1 :=
  Set.Ico_subset_Icc_self (leftEquidistantNodes_mem_Ico n k)

/-- Cell-average values `n * ∫ u in (k / n)..((k + 1) / n), g u` on `[k / n, (k + 1) / n]`. -/
noncomputable def cellAverageVal (n : ℕ) (g : ℝ → ℝ) (k : Fin n) : ℝ :=
  (n : ℝ) * ∫ u in ((k.val : ℝ) / (n : ℝ))..(((k.val + 1 : ℕ) : ℝ) / (n : ℝ)), g u

theorem cellAverageVal_def (n : ℕ) (g : ℝ → ℝ) : cellAverageVal n g = fun k : Fin n ↦
    (n : ℝ) * ∫ u in ((k.val : ℝ) / (n : ℝ))..(((k.val + 1 : ℕ) : ℝ) / (n : ℝ)), g u := by rfl

@[simp, grind =] theorem cellAverageVal_apply (n : ℕ) (g : ℝ → ℝ) (k : Fin n) :
    cellAverageVal n g k =
      (n : ℝ) * ∫ u in ((k.val : ℝ) / (n : ℝ))..(((k.val + 1 : ℕ) : ℝ) / (n : ℝ)), g u := by rfl

/-- Affine unit-interval representation `cellAverageVal n g k = ∫ u in 0..1, g (k / n + u / n)`. -/
theorem cellAverageVal_eq_integral_unit (n : ℕ) (g : ℝ → ℝ) (k : Fin n) :
    cellAverageVal n g k = ∫ u in (0 : ℝ)..1, g (leftEquidistantNodes n k + u / (n : ℝ)) := by
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp (Nat.zero_lt_of_lt k.isLt))
  have hcomp := intervalIntegral.integral_comp_mul_add (a := 0) (b := 1) (f := g)
    (one_div_ne_zero hn) ((k.val : ℝ) / (n : ℝ))
  have hrw : (∫ u in (0 : ℝ)..1, g (leftEquidistantNodes n k + u / (n : ℝ))) =
      ∫ u in (0 : ℝ)..1, g (1 / (n : ℝ) * u + (k.val : ℝ) / (n : ℝ)) :=
    intervalIntegral.integral_congr fun u _ ↦ congrArg g (by rw [leftEquidistantNodes_apply]; ring)
  have hb_end : 1 / (n : ℝ) * 1 + (k.val : ℝ) / (n : ℝ) = ((k.val + 1 : ℕ) : ℝ) / (n : ℝ) := by
    push_cast; ring
  rw [hrw, hcomp, mul_zero, zero_add, hb_end, one_div, inv_inv, smul_eq_mul, cellAverageVal_apply]

/-- Cell averages reproduce constant functions on every cell. -/
theorem cellAverageVal_const (n : ℕ) (c : ℝ) (k : Fin n) :
    cellAverageVal n (fun _ ↦ c) k = c := by
  rw [cellAverageVal_eq_integral_unit, intervalIntegral.integral_const, sub_zero, smul_eq_mul,
    one_mul]

end PaperLib.Quadrature

namespace PaperLib.Lagrange

open _root_.Lagrange _root_.Quadrature PaperLib.Quadrature

/-! ### 4. Equidistant nodal product bounds and interpolation remainders -/

private lemma add_one_le_choose_succ :
    ∀ {M r : ℕ}, 1 ≤ r → r ≤ M → M + 1 ≤ (M + 1).choose r
  | 0, _, hr1, hr0 => absurd (hr1.trans hr0) (by omega)
  | m + 1, r, hr1, hrM => by
      rcases eq_or_lt_of_le hr1 with rfl | _
      · simp
      · rcases eq_or_lt_of_le hrM with rfl | _
        · rw [Nat.choose_succ_self_right]
        · obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
          rw [show m + 1 + 1 = (m + 1) + 1 by rfl, Nat.choose_succ_succ' (m + 1) r']
          have := add_one_le_choose_succ (M := m) (r := r') (by omega) (by omega)
          have := add_one_le_choose_succ (M := m) (r := r' + 1) (by omega) (by omega); omega

private lemma factorial_succ_mul_factorial_sub_le {M j : ℕ} (hj : j < M) :
    (j + 1).factorial * (M - j).factorial ≤ M.factorial := by
  have hch := add_one_le_choose_succ (Nat.succ_pos j) (Nat.succ_le_of_lt hj)
  have hid := Nat.choose_mul_factorial_mul_factorial (n := M + 1) (k := j + 1)
    (Nat.succ_le_succ hj.le)
  rw [Nat.succ_sub_succ, Nat.factorial_succ M] at hid
  exact Nat.le_of_mul_le_mul_left ((Nat.mul_le_mul_right _ hch).trans_eq (by rw [← mul_assoc, hid]))
    (Nat.succ_pos M)

private lemma prod_range_sub_eq_factorial (n : ℕ) :
    ∏ k ∈ Finset.range n, (((n - k : ℕ) : ℝ)) = (n.factorial : ℝ) := by
  have h := congrArg (Nat.cast (R := ℝ)) (Finset.prod_range_add_one_eq_factorial n)
  rw [← Finset.prod_range_reflect (fun i ↦ i + 1) n, Nat.cast_prod] at h
  exact (Finset.prod_congr rfl fun k hk ↦ by
    congr 1; have := Finset.mem_range.mp hk; omega).trans h

private lemma prod_range_abs_sub_le_factorial_div_four {M : ℕ} {s : ℝ}
    (hs0 : 0 ≤ s) (hsM : s ≤ (M : ℝ)) :
    ∏ k ∈ Finset.range (M + 1), |s - (k : ℝ)| ≤ (M.factorial : ℝ) / 4 := by
  rcases eq_or_lt_of_le hsM with rfl | hs_lt
  · rw [Finset.prod_eq_zero (Finset.mem_range.mpr (Nat.lt_succ_self M)) (by simp)]; positivity
  · let j : ℕ := ⌊s⌋₊; have hj_lt : j < M := (Nat.floor_lt hs0).mpr hs_lt
    have hjs : (j : ℝ) ≤ s := Nat.floor_le hs0
    have hsj1 : s < (j : ℝ) + 1 := Nat.lt_floor_add_one s
    let u : ℝ := s - (j : ℝ)
    have hmid : |s - (j : ℝ)| * |s - ((j + 1 : ℕ) : ℝ)| ≤ 1 / 4 := by
      rw [show |s - (j : ℝ)| = u from abs_of_nonneg (sub_nonneg.mpr hjs),
        show |s - ((j + 1 : ℕ) : ℝ)| = 1 - u by
          rw [Nat.cast_add, Nat.cast_one, abs_of_neg (by linarith)]; dsimp only [u]; ring]
      nlinarith [sq_nonneg (u - 1 / 2)]
    rw [← Finset.prod_range_mul_prod_Ico _ (by omega : j + 2 ≤ M + 1), Finset.prod_range_succ,
      Finset.prod_range_succ, mul_assoc (∏ k ∈ Finset.range j, |s - (k : ℝ)|)]
    have hleft : ∏ k ∈ Finset.range j, |s - (k : ℝ)| ≤ ((j + 1).factorial : ℝ) := by
      have hid := prod_range_sub_eq_factorial (j + 1)
      rw [Finset.prod_range_succ, Nat.add_sub_self_left, Nat.cast_one, mul_one] at hid
      rw [← hid]; gcongr with k hk; have hk_lt : k < j := Finset.mem_range.mp hk
      rw [abs_of_nonneg (sub_nonneg.mpr ((Nat.cast_le.mpr hk_lt.le).trans hjs)),
        Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]; linarith
    have hright : ∏ k ∈ Finset.Ico (j + 2) (M + 1), |s - (k : ℝ)| ≤ ((M - j).factorial : ℝ) := by
      have hid := congrArg (Nat.cast (R := ℝ)) (Finset.prod_range_add_one_eq_factorial (M - j))
      rw [show M - j = (M + 1 - (j + 2)) + 1 by omega, Finset.prod_range_succ', Nat.zero_add,
        Nat.cast_mul, Nat.cast_one, mul_one, Nat.cast_prod] at hid
      rw [Finset.prod_Ico_eq_prod_range, show M - j = (M + 1 - (j + 2)) + 1 by omega, ← hid]
      gcongr with m _
      have hs_le_k : s ≤ ((j + 2 + m : ℕ) : ℝ) := by push_cast; linarith
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hs_le_k)]; push_cast; linarith
    have hfac : ((j + 1).factorial : ℝ) * ((M - j).factorial : ℝ) ≤ (M.factorial : ℝ) := by
      exact_mod_cast factorial_succ_mul_factorial_sub_le hj_lt
    exact (mul_le_mul (mul_le_mul hleft hmid (by positivity) (by positivity)) hright
      (Finset.prod_nonneg fun _ _ ↦ abs_nonneg _) (by positivity)).trans (by linarith)

/-- **Cheney–Kincaid equidistant Lobatto nodal product bound** on `[0, 1]` (`M ≥ 1`). -/
theorem prod_abs_sub_equidistantUnitNodes_le {M : ℕ} (hM : 1 ≤ M) {z : ℝ}
    (hz : z ∈ Set.Icc (0 : ℝ) 1) : ∏ k : Fin (M + 1), |z - equidistantUnitNodes M k| ≤
      (M.factorial : ℝ) / 4 * (1 / (M : ℝ)) ^ (M + 1) := by
  have hM0 : M ≠ 0 := Nat.one_le_iff_ne_zero.mp hM
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  let s : ℝ := z * (M : ℝ)
  have hterm (k : ℕ) : |z - if M = 0 then (0 : ℝ) else (k : ℝ) / (M : ℝ)| =
      |s - (k : ℝ)| * (1 / (M : ℝ)) := by
    simp only [hM0, ↓reduceIte]; rw [show z - (k : ℝ) / (M : ℝ) = (s - (k : ℝ)) * (1 / (M : ℝ)) by
      dsimp only [s]; field_simp [hMpos.ne'], abs_mul, abs_of_pos (one_div_pos.mpr hMpos)]
  simp_rw [equidistantUnitNodes_apply]
  rw [Fin.prod_univ_eq_prod_range
    (fun k : ℕ ↦ |z - if M = 0 then (0 : ℝ) else (k : ℝ) / (M : ℝ)|) (M + 1)]
  simp_rw [hterm, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
  exact mul_le_mul_of_nonneg_right (prod_range_abs_sub_le_factorial_div_four
    (mul_nonneg hz.1 hMpos.le) (by dsimp only [s]; nlinarith [hz.2])) (by positivity)

/-- **Uniform Lagrange interpolation remainder on equidistant Lobatto nodes** (`M ≥ 1`). -/
theorem abs_sub_nodalReconstruct_equidistantUnitNodes_le {M : ℕ} (hM : 1 ≤ M) {B : ℝ}
    {g : ℝ → ℝ} (hg : ContDiffOn ℝ (M + 1) g (Set.Icc 0 1))
    (hB : ∀ s ∈ Set.Icc (0 : ℝ) 1, |iteratedDerivWithin (M + 1) g (Set.Icc 0 1) s| ≤ B)
    {z : ℝ} (hz : z ∈ Set.Icc (0 : ℝ) 1) :
    |g z - nodalReconstruct (equidistantUnitNodes M) (fun k ↦ g (equidistantUnitNodes M k)) z| ≤
      B / (4 * ((M + 1 : ℕ) : ℝ) * (M : ℝ) ^ (M + 1)) := by
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0 ⟨le_rfl, zero_le_one⟩)
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hfac_ne : (M.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero M)
  have hMp1_ne : ((M + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero M)
  have hrem := norm_sub_nodalReconstruct_le (E := ℝ) zero_lt_one (injective_equidistantUnitNodes M)
    (equidistantUnitNodes_mem_Icc M) hg (fun s hs ↦ by simpa [Real.norm_eq_abs] using hB s hs) hz
  rw [Real.norm_eq_abs] at hrem
  refine (hrem.trans (mul_le_mul_of_nonneg_left (prod_abs_sub_equidistantUnitNodes_le hM hz)
    (by positivity))).trans_eq ?_
  rw [Nat.factorial_succ, Nat.cast_mul, one_div, inv_pow]; field_simp [hfac_ne, hMp1_ne, hMpos.ne']

/-- **Left-endpoint equidistant nodal product bound** `∏ k, |z - k / n| ≤ n! / n ^ n` (`n ≥ 1`). -/
theorem prod_abs_sub_leftEquidistantNodes_le {n : ℕ} (hn : 1 ≤ n) {z : ℝ}
    (hz : z ∈ Set.Icc (0 : ℝ) 1) :
    ∏ k : Fin n, |z - leftEquidistantNodes n k| ≤ (n.factorial : ℝ) / (n : ℝ) ^ n := by
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  let s : ℝ := z * (n : ℝ)
  have hs0 : 0 ≤ s := mul_nonneg hz.1 hnpos.le
  have hsn : s ≤ (n : ℝ) := by dsimp only [s]; nlinarith [hz.2]
  have hterm (k : ℕ) : |z - (k : ℝ) / (n : ℝ)| = |s - (k : ℝ)| / (n : ℝ) := by
    rw [show z - (k : ℝ) / (n : ℝ) = (s - (k : ℝ)) / (n : ℝ) by
        dsimp only [s]; field_simp [hnpos.ne'], abs_div, abs_of_pos hnpos]
  simp_rw [leftEquidistantNodes_apply]
  rw [Fin.prod_univ_eq_prod_range (fun k : ℕ ↦ |z - (k : ℝ) / (n : ℝ)|) n]
  simp_rw [hterm, Finset.prod_div_distrib, Finset.prod_const, Finset.card_range]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  by_cases hhi : ((n - 1 : ℕ) : ℝ) ≤ s
  · rw [← prod_range_sub_eq_factorial n]; gcongr with k hk
    have hk_lt : k < n := Finset.mem_range.mp hk
    have hk_le : (k : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_sub_one_of_lt hk_lt
    rw [abs_of_nonneg (sub_nonneg.mpr (hk_le.trans hhi)), Nat.cast_sub hk_lt.le]; linarith
  · push Not at hhi
    have hn2 : 2 ≤ n := by by_contra hlt; obtain rfl : n = 1 := (by omega); simp at hhi; linarith
    obtain ⟨M, rfl⟩ : ∃ M, n = M + 1 := ⟨n - 1, by omega⟩
    have hlob := prod_range_abs_sub_le_factorial_div_four hs0 (by simpa using hhi.le)
    have hfac : (M.factorial : ℝ) ≤ ((M + 1).factorial : ℝ) := by
      exact_mod_cast Nat.factorial_le (Nat.le_succ M)
    linarith [Nat.cast_nonneg (α := ℝ) M.factorial]

/-- **Sharpness at `z = 1` of the left-equidistant nodal product** (`n ≥ 1`). -/
theorem prod_abs_one_sub_leftEquidistantNodes {n : ℕ} (hn : 1 ≤ n) :
    ∏ k : Fin n, |(1 : ℝ) - leftEquidistantNodes n k| = (n.factorial : ℝ) / (n : ℝ) ^ n := by
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  simp_rw [leftEquidistantNodes_apply]
  rw [Fin.prod_univ_eq_prod_range (fun k : ℕ ↦ |(1 : ℝ) - (k : ℝ) / (n : ℝ)|) n]
  have hterm : ∀ k ∈ Finset.range n,
      |(1 : ℝ) - (k : ℝ) / (n : ℝ)| = (((n - k : ℕ) : ℝ)) / (n : ℝ) := fun k hk ↦ by
    rw [show (1 : ℝ) - (k : ℝ) / (n : ℝ) = ((n : ℝ) - (k : ℝ)) / (n : ℝ) by
        field_simp [hnpos.ne'], ← Nat.cast_sub (Finset.mem_range.mp hk).le,
      abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) hnpos.le)]
  rw [Finset.prod_congr rfl hterm, Finset.prod_div_distrib, Finset.prod_const,
    Finset.card_range, prod_range_sub_eq_factorial]

/-- **Uniform Lagrange interpolation remainder on `(M + 1)` left-equidistant nodes**. -/
theorem abs_sub_nodalReconstruct_leftEquidistantNodes_le {M : ℕ} {B : ℝ}
    {g : ℝ → ℝ} (hg : ContDiffOn ℝ (M + 1) g (Set.Icc 0 1))
    (hB : ∀ s ∈ Set.Icc (0 : ℝ) 1, |iteratedDerivWithin (M + 1) g (Set.Icc 0 1) s| ≤ B)
    {z : ℝ} (hz : z ∈ Set.Icc (0 : ℝ) 1) :
    |g z - nodalReconstruct (leftEquidistantNodes (M + 1))
        (fun k ↦ g (leftEquidistantNodes (M + 1) k)) z| ≤ B / ((M + 1 : ℕ) : ℝ) ^ (M + 1) := by
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0 ⟨le_rfl, zero_le_one⟩)
  have hfac_ne : ((M + 1).factorial : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (M + 1))
  have hrem := norm_sub_nodalReconstruct_le (E := ℝ) zero_lt_one
    (injective_leftEquidistantNodes (M + 1)) (leftEquidistantNodes_mem_Icc (M + 1))
    hg (fun s hs ↦ by simpa only [Real.norm_eq_abs] using hB s hs) hz
  rw [Real.norm_eq_abs] at hrem
  exact (hrem.trans (mul_le_mul_of_nonneg_left
    (prod_abs_sub_leftEquidistantNodes_le (Nat.succ_pos M) hz) (by positivity))).trans_eq
    (by field_simp [hfac_ne])

/-! ### 5. Smooth cell-average polynomial interpolation convergence -/

/-- Cell-average Lagrange reconstruction on `M + 1` left-equidistant nodes in `C([0, 1], ℝ)`. -/
noncomputable def cellAverageInterpMap (M : ℕ) (g : ℝ → ℝ) : C(Set.Icc (0 : ℝ) 1, ℝ) :=
  ContinuousMap.restrict (Set.Icc (0 : ℝ) 1) ⟨nodalReconstruct (leftEquidistantNodes (M + 1))
    (cellAverageVal (M + 1) g), (contDiff_nodalReconstruct _ _ 0).continuous⟩

theorem cellAverageInterpMap_def (M : ℕ) (g : ℝ → ℝ) : cellAverageInterpMap M g =
    ContinuousMap.restrict (Set.Icc (0 : ℝ) 1) ⟨nodalReconstruct (leftEquidistantNodes (M + 1))
      (cellAverageVal (M + 1) g), (contDiff_nodalReconstruct _ _ 0).continuous⟩ := by rfl

@[simp, grind =] theorem cellAverageInterpMap_apply (M : ℕ) (g : ℝ → ℝ) (z : Set.Icc (0 : ℝ) 1) :
    cellAverageInterpMap M g z =
      nodalReconstruct (leftEquidistantNodes (M + 1)) (cellAverageVal (M + 1) g) z.1 := by rfl

private noncomputable def taylorSplice (n : ℕ) (g : ℝ → ℝ) (x : ℝ) : ℝ :=
  if x ≤ 1 then g x else taylorWithinEval g n (Set.Icc (0 : ℝ) 1) 1 x

private lemma taylorSplice_of_le {n : ℕ} {g : ℝ → ℝ} {x : ℝ} (hx : x ≤ 1) :
    taylorSplice n g x = g x := by simp [taylorSplice, hx]

private lemma taylorSplice_eq_taylor_on_Ici (n : ℕ) (g : ℝ → ℝ) {x : ℝ} (hx : 1 ≤ x) :
    taylorSplice n g x = taylorWithinEval g n (Set.Icc (0 : ℝ) 1) 1 x := by
  dsimp only [taylorSplice]; split_ifs with hle
  · exact le_antisymm hle hx ▸ (taylorWithinEval_self g n (Set.Icc (0 : ℝ) 1) 1).symm
  · rfl

private lemma Icc_zero_two_eq_union : Set.Icc (0 : ℝ) 2 = Set.Icc (0 : ℝ) 1 ∪ Set.Icc (1 : ℝ) 2 :=
  (Set.Icc_union_Icc_eq_Icc zero_le_one one_le_two).symm

private lemma hasDerivWithinAt_Icc_zero_two_of_pieces {F F' : ℝ → ℝ}
    (h1 : ∀ x ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt F (F' x) (Set.Icc (0 : ℝ) 1) x)
    (h2 : ∀ x ∈ Set.Icc (1 : ℝ) 2, HasDerivWithinAt F (F' x) (Set.Icc (1 : ℝ) 2) x)
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 2) : HasDerivWithinAt F (F' x) (Set.Icc (0 : ℝ) 2) x := by
  rcases lt_trichotomy x 1 with hlt | rfl | hgt
  · exact (h1 x ⟨hx.1, hlt.le⟩).mono_of_mem_nhdsWithin (mem_nhdsWithin.mpr
      ⟨Set.Iio 1, isOpen_Iio, hlt, fun y ⟨hy1, hy2⟩ ↦ ⟨hy2.1, hy1.le⟩⟩)
  · rw [Icc_zero_two_eq_union]; exact (h1 1 ⟨zero_le_one, le_rfl⟩).union (h2 1 ⟨le_rfl, one_le_two⟩)
  · exact (h2 x ⟨hgt.le, hx.2⟩).mono_of_mem_nhdsWithin (mem_nhdsWithin.mpr
      ⟨Set.Ioi 1, isOpen_Ioi, hgt, fun y ⟨hy1, hy2⟩ ↦ ⟨hy1.le, hy2.2⟩⟩)

private lemma contDiffOn_and_iteratedDerivWithin_taylorSplice :
    ∀ (n : ℕ) {g : ℝ → ℝ}, ContDiffOn ℝ n g (Set.Icc (0 : ℝ) 1) →
      ContDiffOn ℝ n (taylorSplice n g) (Set.Icc (0 : ℝ) 2) ∧
      ∀ x ∈ Set.Icc (0 : ℝ) 2, iteratedDerivWithin n (taylorSplice n g) (Set.Icc (0 : ℝ) 2) x =
        if x ≤ 1 then iteratedDerivWithin n g (Set.Icc (0 : ℝ) 1) x
        else iteratedDerivWithin n g (Set.Icc (0 : ℝ) 1) 1
  | 0, g, hg => ⟨by
      rw [Nat.cast_zero, contDiffOn_zero, Icc_zero_two_eq_union]
      exact (hg.continuousOn.congr fun x hx ↦ taylorSplice_of_le hx.2).union_of_isClosed
        (continuousOn_const.congr fun x hx ↦ by
          rw [taylorSplice_eq_taylor_on_Ici 0 g hx.1, taylor_within_zero_eval])
        isClosed_Icc isClosed_Icc, fun x _ ↦ by simp [taylorSplice, taylor_within_zero_eval]⟩
  | n + 1, g, hg => by
      let g' : ℝ → ℝ := derivWithin g (Set.Icc (0 : ℝ) 1)
      obtain ⟨hcd_ih, hderiv_ih⟩ := contDiffOn_and_iteratedDerivWithin_taylorSplice n
        (hg.derivWithin (uniqueDiffOn_Icc zero_lt_one) (by norm_cast))
      have hhas : ∀ x ∈ Set.Icc (0 : ℝ) 2,
          HasDerivWithinAt (taylorSplice (n + 1) g) (taylorSplice n g' x) (Set.Icc (0 : ℝ) 2) x :=
        fun x hx ↦ hasDerivWithinAt_Icc_zero_two_of_pieces
          (fun x hx ↦ taylorSplice_of_le (n := n) (g := g') hx.2 ▸
            ((hg.differentiableOn (by norm_cast)) x hx).hasDerivWithinAt.congr
              (fun y hy ↦ taylorSplice_of_le hy.2) (taylorSplice_of_le hx.2))
          (fun x hx ↦ taylorSplice_eq_taylor_on_Ici n g' hx.1 ▸
            (hasDerivAt_taylorWithinEval_succ g n).hasDerivWithinAt.congr
              (fun y hy ↦ taylorSplice_eq_taylor_on_Ici (n + 1) g hy.1)
              (taylorSplice_eq_taylor_on_Ici (n + 1) g hx.1)) hx
      have hu02 : UniqueDiffOn ℝ (Set.Icc (0 : ℝ) 2) := uniqueDiffOn_Icc (by norm_num)
      have hd_eq : Set.EqOn (derivWithin (taylorSplice (n + 1) g) (Set.Icc (0 : ℝ) 2))
          (taylorSplice n g') (Set.Icc (0 : ℝ) 2) := fun x hx ↦ (hhas x hx).derivWithin (hu02 x hx)
      refine ⟨(contDiffOn_succ_iff_derivWithin hu02).mpr
        ⟨fun x hx ↦ (hhas x hx).differentiableWithinAt, fun h ↦ by simp at h,
          hcd_ih.congr hd_eq⟩, fun x hx ↦ ?_⟩
      rw [iteratedDerivWithin_succ', iteratedDerivWithin_congr hd_eq hx, hderiv_ih x hx]
      simp only [← iteratedDerivWithin_succ']

private lemma iteratedDerivWithin_shift_Icc {c : ℝ} (hc : c ∈ Set.Icc (0 : ℝ) 1) :
    ∀ (k : ℕ) {F : ℝ → ℝ}, ContDiffOn ℝ k F (Set.Icc (0 : ℝ) 2) → ∀ z ∈ Set.Icc (0 : ℝ) 1,
      iteratedDerivWithin k (fun t ↦ F (t + c)) (Set.Icc (0 : ℝ) 1) z =
        iteratedDerivWithin k F (Set.Icc (0 : ℝ) 2) (z + c)
  | 0, _, _, _, _ => rfl
  | k + 1, F, hF, z, hz => by
      have hmaps : Set.MapsTo (fun t : ℝ ↦ t + c) (Set.Icc (0 : ℝ) 1) (Set.Icc (0 : ℝ) 2) :=
        fun t ht ↦ ⟨by linarith [ht.1, hc.1], by linarith [ht.2, hc.2]⟩
      have hu01 : UniqueDiffOn ℝ (Set.Icc (0 : ℝ) 1) := uniqueDiffOn_Icc zero_lt_one
      have hu02 : UniqueDiffOn ℝ (Set.Icc (0 : ℝ) 2) := uniqueDiffOn_Icc (by norm_num)
      have hd_congr : Set.EqOn (derivWithin (fun t ↦ F (t + c)) (Set.Icc (0 : ℝ) 1))
          (fun t ↦ derivWithin F (Set.Icc (0 : ℝ) 2) (t + c)) (Set.Icc (0 : ℝ) 1) := fun t ht ↦ by
        have hFt := ((hF.differentiableOn (by norm_cast)) (t + c) (hmaps ht)).hasDerivWithinAt
        simpa only [Function.comp_def, id_eq, mul_one, one_smul] using
          (HasDerivWithinAt.comp t hFt ((hasDerivAt_id t).add_const c).hasDerivWithinAt
            hmaps).derivWithin (hu01 t ht)
      rw [iteratedDerivWithin_succ', iteratedDerivWithin_congr hd_congr hz,
        iteratedDerivWithin_shift_Icc hc k (hF.derivWithin hu02 (by norm_cast)) z hz,
        ← iteratedDerivWithin_succ']

private lemma two_pow_le_succ_factorial : ∀ k : ℕ, 2 ^ k ≤ (k + 1).factorial
  | 0 => by simp
  | k + 1 => (by ring : 2 ^ (k + 1) = 2 * 2 ^ k).trans_le
      ((Nat.mul_le_mul (by omega) (two_pow_le_succ_factorial k)).trans_eq
        (Nat.factorial_succ (k + 1)).symm)

private lemma tendsto_taylor_tail_sum {C : ℕ → ℝ} (hC0 : ∀ r, 1 ≤ r → 0 ≤ C r)
    (hC : Filter.Tendsto (fun r : ℕ ↦ C r / ((r - 1 : ℕ) : ℝ) ^ r) Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun n : ℕ ↦ ∑ k ∈ Finset.range n,
      C (k + 1) / ((k + 1).factorial : ℝ) * (1 / (n : ℝ)) ^ (k + 1)) Filter.atTop (nhds 0) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨R₀, hR₀⟩ := Metric.tendsto_atTop.mp hC (ε / 4) (by positivity)
  let K : ℕ := max R₀ 1; let H : ℝ := ∑ k ∈ Finset.range K, C (k + 1) / ((k + 1).factorial : ℝ)
  obtain ⟨N₁, hN₁⟩ := exists_nat_gt (H / (ε / 2))
  refine ⟨max N₁ K, fun n hn ↦ ?_⟩
  have hnN₁ : N₁ ≤ n := (le_max_left N₁ K).trans hn
  have hnK : K ≤ n := (le_max_right N₁ K).trans hn
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hnn (k : ℕ) : 0 ≤ C (k + 1) / ((k + 1).factorial : ℝ) * (1 / (n : ℝ)) ^ (k + 1) := by
    have := hC0 (k + 1) (Nat.succ_pos k); positivity
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (Finset.sum_nonneg fun k _ ↦ hnn k),
    ← Finset.sum_range_add_sum_Ico _ hnK]
  have hhead_lt : ∑ k ∈ Finset.range K,
      C (k + 1) / ((k + 1).factorial : ℝ) * (1 / (n : ℝ)) ^ (k + 1) < ε / 2 := by
    have hinv1 : 1 / (n : ℝ) ≤ 1 := (div_le_one hnpos).mpr (by exact_mod_cast (by omega : 1 ≤ n))
    have hle : ∑ k ∈ Finset.range K,
        C (k + 1) / ((k + 1).factorial : ℝ) * (1 / (n : ℝ)) ^ (k + 1) ≤ H / (n : ℝ) := by
      rw [div_eq_mul_one_div H, Finset.sum_mul]
      exact Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left
        (pow_le_of_le_one (by positivity) hinv1 (Nat.succ_ne_zero k))
        (div_nonneg (hC0 (k + 1) (Nat.succ_pos k)) (Nat.cast_nonneg _))
    exact hle.trans_lt ((div_lt_iff₀ hnpos).mpr
      ((div_lt_iff₀ (by positivity : 0 < ε / 2)).mp (hN₁.trans_le (Nat.cast_le.mpr hnN₁))
        |>.trans_eq (mul_comm _ _)))
  have htail_le : ∑ k ∈ Finset.Ico K n,
      C (k + 1) / ((k + 1).factorial : ℝ) * (1 / (n : ℝ)) ^ (k + 1) ≤ ε / 2 := by
    refine (Finset.sum_le_sum (g := fun k ↦ (ε / 4) * (1 / 2 : ℝ) ^ k) fun k hk ↦ ?_).trans ?_
    · obtain ⟨hkK, hkn⟩ := Finset.mem_Ico.mp hk
      have hk1 : 1 ≤ k := (le_max_right R₀ 1).trans hkK
      have hk_pos : (0 : ℝ) < (k : ℝ) ^ (k + 1) := by positivity
      have hCr_lt := hR₀ (k + 1) (by have := (le_max_left R₀ 1).trans hkK; omega)
      rw [Nat.add_sub_cancel, Real.dist_eq, sub_zero,
        abs_of_nonneg (div_nonneg (hC0 (k + 1) (Nat.succ_pos k)) hk_pos.le)] at hCr_lt
      have hCr_le : C (k + 1) ≤ (ε / 4) * (k : ℝ) ^ (k + 1) := (div_lt_iff₀ hk_pos).mp hCr_lt |>.le
      have hratio_le : ((k : ℝ) / (n : ℝ)) ^ (k + 1) ≤ 1 :=
        pow_le_one₀ (by positivity) ((div_le_one hnpos).mpr (Nat.cast_le.mpr hkn.le))
      have hfac_inv : (1 : ℝ) / ((k + 1).factorial : ℝ) ≤ (1 / 2 : ℝ) ^ k := by
        rw [one_div_pow]
        exact one_div_le_one_div_of_le (by positivity)
          (by exact_mod_cast two_pow_le_succ_factorial k)
      refine (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hCr_le (by positivity))
        (by positivity)).trans ?_
      rw [show ((ε / 4) * (k : ℝ) ^ (k + 1)) / ((k + 1).factorial : ℝ) * (1 / (n : ℝ)) ^ (k + 1) =
        (ε / 4) * ((k : ℝ) / (n : ℝ)) ^ (k + 1) * ((1 : ℝ) / ((k + 1).factorial : ℝ)) by
          rw [one_div_pow, div_pow]; ring]
      exact (mul_le_mul (mul_le_of_le_one_right (by positivity) hratio_le) hfac_inv
        (by positivity) (by positivity))
    · rw [← Finset.mul_sum]
      have hgeom : ∑ k ∈ Finset.Ico K n, (1 / 2 : ℝ) ^ k ≤ 2 :=
        (Finset.sum_le_sum_of_subset_of_nonneg
          (fun k hk ↦ Finset.mem_range.mpr (Finset.mem_Ico.mp hk).2)
          (fun _ _ _ ↦ by positivity)).trans (by
          rw [geom_sum_eq (by norm_num),
            show ((1 / 2 : ℝ) ^ n - 1) / (1 / 2 - 1) = 2 - 2 * (1 / 2 : ℝ) ^ n by ring]
          linarith [show (0 : ℝ) ≤ (1 / 2 : ℝ) ^ n by positivity])
      exact (mul_le_mul_of_nonneg_left hgeom (by positivity)).trans_eq (by ring)
  linarith

private lemma abs_sub_taylorSplice_shift_le {n : ℕ} (hn1 : 1 ≤ n) {C : ℕ → ℝ} {g : ℝ → ℝ}
    (hg : ContDiffOn ℝ n g (Set.Icc 0 1)) (hC : ∀ r, 1 ≤ r → r ≤ n → ∀ ξ ∈ Set.Icc (0 : ℝ) 1,
      |iteratedDerivWithin r g (Set.Icc (0 : ℝ) 1) ξ| ≤ C r)
    {z u : ℝ} (hz : z ∈ Set.Icc (0 : ℝ) 1) (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    |g z - taylorSplice n g (z + u / (n : ℝ))| ≤ C 1 / (n : ℝ) +
      ∑ k ∈ Finset.range n, C (k + 1) / ((k + 1).factorial : ℝ) * (1 / (n : ℝ)) ^ (k + 1) := by
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hCr0 (r : ℕ) (hr1 : 1 ≤ r) (hrn : r ≤ n) : 0 ≤ C r :=
    (abs_nonneg _).trans (hC r hr1 hrn 1 ⟨zero_le_one, le_rfl⟩)
  have hg_lip : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1, |g y - g x| ≤ C 1 * |y - x| :=
    fun x hx y hy ↦ by
      simpa only [Real.norm_eq_abs] using
        (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_derivWithin_le
          ((hg.of_le (by exact_mod_cast hn1)).differentiableOn one_ne_zero)
          (fun ξ hξ ↦ by
            simpa [Real.norm_eq_abs, iteratedDerivWithin_one] using hC 1 le_rfl hn1 ξ hξ) hx hy
  let T : ℝ := ∑ k ∈ Finset.range n, C (k + 1) / ((k + 1).factorial : ℝ) * (1 / (n : ℝ)) ^ (k + 1)
  have hT0 : 0 ≤ T := Finset.sum_nonneg fun k hk ↦ by
    have := hCr0 (k + 1) (Nat.succ_pos k) (Nat.succ_le_of_lt (Finset.mem_range.mp hk)); positivity
  have hu_le : u / (n : ℝ) ≤ 1 / (n : ℝ) := div_le_div_of_nonneg_right hu.2 hnpos.le
  by_cases hle1 : z + u / (n : ℝ) ≤ 1
  · rw [taylorSplice_of_le hle1, abs_sub_comm]
    have h1 := hg_lip z hz (z + u / (n : ℝ)) ⟨by linarith [hz.1, div_nonneg hu.1 hnpos.le], hle1⟩
    rw [add_sub_cancel_left, abs_of_nonneg (div_nonneg hu.1 hnpos.le)] at h1
    linarith [(mul_le_mul_of_nonneg_left hu_le (hCr0 1 le_rfl hn1)).trans_eq
      (by ring : C 1 * (1 / (n : ℝ)) = C 1 / (n : ℝ))]
  · push Not at hle1
    have hgz_g1 : |g z - g 1| ≤ C 1 / (n : ℝ) := by
      rw [abs_sub_comm]
      have hz1 : |1 - z| ≤ 1 / (n : ℝ) := by rw [abs_of_nonneg (sub_nonneg.mpr hz.2)]; linarith
      exact (hg_lip z hz 1 ⟨zero_le_one, le_rfl⟩).trans
        ((mul_le_mul_of_nonneg_left hz1 (hCr0 1 le_rfl hn1)).trans_eq (by ring))
    have hg1_sp : |g 1 - taylorSplice n g (z + u / (n : ℝ))| ≤ T := by
      rw [taylorSplice_eq_taylor_on_Ici n g hle1.le, taylor_within_apply,
        Finset.sum_range_succ', Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero, mul_one,
        iteratedDerivWithin_zero, smul_eq_mul, one_mul, sub_add_cancel_right, abs_neg]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k hk ↦ ?_)
      have hkn : k + 1 ≤ n := Nat.succ_le_of_lt (Finset.mem_range.mp hk)
      have ht_nn : 0 ≤ z + u / (n : ℝ) - 1 := by linarith
      have ht_le : z + u / (n : ℝ) - 1 ≤ 1 / (n : ℝ) := by linarith [hz.2]
      rw [smul_eq_mul, abs_mul, abs_of_nonneg (by positivity)]
      exact (mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht_nn ht_le (k + 1))
        (by positivity)) (hC (k + 1) (Nat.succ_pos k) hkn 1 ⟨zero_le_one, le_rfl⟩)
        (abs_nonneg _) (by positivity)).trans_eq (by ring)
    linarith [abs_sub_le (g z) (g 1) (taylorSplice n g (z + u / (n : ℝ)))]

private lemma abs_intervalIntegral_zero_one_sub_le {f₁ f₂ : ℝ → ℝ} {B : ℝ}
    (hf₁ : ContinuousOn f₁ (Set.Icc 0 1)) (hf₂ : ContinuousOn f₂ (Set.Icc 0 1))
    (hB : ∀ u ∈ Set.Icc (0 : ℝ) 1, |f₁ u - f₂ u| ≤ B) :
    |(∫ u in (0 : ℝ)..1, f₁ u) - ∫ u in (0 : ℝ)..1, f₂ u| ≤ B := by
  rw [← intervalIntegral.integral_sub (hf₁.intervalIntegrable_of_Icc zero_le_one)
    (hf₂.intervalIntegrable_of_Icc zero_le_one)]
  simpa [Real.norm_eq_abs] using intervalIntegral.norm_integral_le_of_norm_le_const
    (a := (0 : ℝ)) (b := 1) (C := B) (f := fun u ↦ f₁ u - f₂ u) fun u hu ↦ by
      rw [Set.uIoc_of_le zero_le_one] at hu; rw [Real.norm_eq_abs]
      exact hB u (Set.Ioc_subset_Icc_self hu)

private lemma abs_sub_cellAverage_nodalReconstruct_le {M : ℕ} {C : ℕ → ℝ} {g : ℝ → ℝ}
    (hg : ContDiffOn ℝ (M + 1) g (Set.Icc 0 1)) (hC : ∀ r, 1 ≤ r → r ≤ M + 1 →
      ∀ ξ ∈ Set.Icc (0 : ℝ) 1, |iteratedDerivWithin r g (Set.Icc 0 1) ξ| ≤ C r)
    {z : ℝ} (hz : z ∈ Set.Icc (0 : ℝ) 1) :
    |g z - nodalReconstruct (leftEquidistantNodes (M + 1)) (cellAverageVal (M + 1) g) z| ≤
      C 1 / ((M + 1 : ℕ) : ℝ) + (∑ k ∈ Finset.range (M + 1),
        C (k + 1) / ((k + 1).factorial : ℝ) * (1 / ((M + 1 : ℕ) : ℝ)) ^ (k + 1)) +
        C (M + 1) / ((M + 1 : ℕ) : ℝ) ^ (M + 1) := by
  let n : ℕ := M + 1; have hn1 : 1 ≤ n := Nat.succ_pos M
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  obtain ⟨hsp_cd, hsp_deriv⟩ := contDiffOn_and_iteratedDerivWithin_taylorSplice n hg
  have hinterp_pt : ∀ u ∈ Set.Icc (0 : ℝ) 1, |taylorSplice n g (z + u / (n : ℝ)) -
      nodalReconstruct (leftEquidistantNodes n) (fun k ↦ g (leftEquidistantNodes n k + u / n)) z| ≤
      C n / (n : ℝ) ^ n := fun u hu ↦ by
    have hc_mem : u / (n : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨div_nonneg hu.1 hnpos.le, (div_le_one hnpos).mpr (hu.2.trans (by exact_mod_cast hn1))⟩
    have hnodes_eq : (fun k : Fin n ↦ g (leftEquidistantNodes n k + u / (n : ℝ))) =
        fun k ↦ taylorSplice n g (leftEquidistantNodes n k + u / (n : ℝ)) := by
      ext k; refine (taylorSplice_of_le ?_).symm
      rw [leftEquidistantNodes_apply, ← add_div, div_le_one hnpos]
      have hk1 : (k.val : ℝ) + 1 ≤ (n : ℝ) := (by exact_mod_cast k.isLt); linarith [hu.2]
    rw [hnodes_eq]
    exact abs_sub_nodalReconstruct_leftEquidistantNodes_le (M := M)
      (g := fun t ↦ taylorSplice n g (t + u / (n : ℝ)))
      (hsp_cd.comp (contDiff_fun_id.add contDiff_const).contDiffOn fun t ht ↦
        ⟨by linarith [ht.1, hc_mem.1], by linarith [ht.2, hc_mem.2]⟩)
      (fun s hs ↦ by
        rw [show M + 1 = n by rfl, iteratedDerivWithin_shift_Icc hc_mem n hsp_cd s hs,
          hsp_deriv _ ⟨by linarith [hs.1, hc_mem.1], by linarith [hs.2, hc_mem.2]⟩]
        split_ifs with hle <;> [exact hC n hn1 le_rfl _ ⟨by linarith [hs.1, hc_mem.1], hle⟩;
          exact hC n hn1 le_rfl 1 ⟨zero_le_one, le_rfl⟩]) hz
  have hsp_u : ContinuousOn (fun u : ℝ ↦ taylorSplice n g (z + u / (n : ℝ))) (Set.Icc 0 1) :=
    hsp_cd.continuousOn.comp (continuousOn_const.add (continuousOn_id.div_const (n : ℝ)))
      fun u hu ↦ ⟨by have := div_nonneg hu.1 hnpos.le; linarith [hz.1],
        by have := (div_le_one hnpos).mpr (hu.2.trans (by exact_mod_cast hn1)); linarith [hz.2]⟩
  have hnode_u (k : Fin n) :
      ContinuousOn (fun u : ℝ ↦ g (leftEquidistantNodes n k + u / (n : ℝ))) (Set.Icc 0 1) :=
    hg.continuousOn.comp (continuousOn_const.add (continuousOn_id.div_const (n : ℝ))) fun u hu ↦ by
      rw [leftEquidistantNodes_apply]; refine ⟨by positivity [hu.1], ?_⟩
      rw [← add_div, div_le_one hnpos]
      have hk1 : (k.val : ℝ) + 1 ≤ (n : ℝ) := (by exact_mod_cast k.isLt); linarith [hu.2]
  have hrecon_eq : (∫ u in (0 : ℝ)..1, nodalReconstruct (leftEquidistantNodes n)
      (fun k ↦ g (leftEquidistantNodes n k + u / (n : ℝ))) z) =
      nodalReconstruct (leftEquidistantNodes n) (cellAverageVal n g) z := by
    simp_rw [nodalReconstruct_apply, smul_eq_mul]
    rw [intervalIntegral.integral_finsetSum fun k _ ↦
      ((hnode_u k).const_mul _).intervalIntegrable_of_Icc zero_le_one]
    exact Finset.sum_congr rfl fun k _ ↦ by
      rw [intervalIntegral.integral_const_mul, cellAverageVal_eq_integral_unit]
  have hbias_int := abs_intervalIntegral_zero_one_sub_le continuousOn_const hsp_u
    fun u hu ↦ abs_sub_taylorSplice_shift_le hn1 hg hC hz hu
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, one_mul] at hbias_int
  have hinterp_int := hrecon_eq ▸ abs_intervalIntegral_zero_one_sub_le hsp_u
    (by simp_rw [nodalReconstruct_apply, smul_eq_mul]
        exact continuousOn_finsetSum Finset.univ fun k _ ↦ continuousOn_const.mul (hnode_u k))
    hinterp_pt
  have htri := abs_sub_le (g z) (∫ u in (0 : ℝ)..1, taylorSplice n g (z + u / (n : ℝ)))
    (nodalReconstruct (leftEquidistantNodes n) (cellAverageVal n g) z)
  dsimp only [n] at hbias_int hinterp_int htri; linarith

/-- **Banach-space convergence in `C([0, 1], ℝ)` of cell-average Lagrange interpolation**. -/
theorem tendsto_cellAverage_nodalReconstruct_continuousMap {C : ℕ → ℝ} {g : ℝ → ℝ}
    (hg : ContDiffOn ℝ ⊤ g (Set.Icc (0 : ℝ) 1))
    (hC : ∀ n, 1 ≤ n → ∀ ξ ∈ Set.Icc (0 : ℝ) 1,
      |iteratedDerivWithin n g (Set.Icc (0 : ℝ) 1) ξ| ≤ C n)
    (hC_lim : Filter.Tendsto (fun n : ℕ ↦ C n / ((n - 1 : ℕ) : ℝ) ^ n) Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun M : ℕ ↦ cellAverageInterpMap M g) Filter.atTop
      (nhds ⟨(Set.Icc (0 : ℝ) 1).domRestrict g, hg.continuousOn.domRestrict⟩) := by
  have hC0 : ∀ n, 1 ≤ n → 0 ≤ C n := fun n hn ↦
    (abs_nonneg _).trans (hC n hn 0 ⟨le_rfl, zero_le_one⟩)
  have h1 : Filter.Tendsto (fun M : ℕ ↦ C 1 / ((M + 1 : ℕ) : ℝ)) Filter.atTop (nhds 0) := by
    have hinv := ((tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
      (Filter.tendsto_add_atTop_nat 1)).const_mul (C 1)
    rw [mul_zero] at hinv; exact hinv.congr fun M ↦ by dsimp only [Function.comp_apply]; ring
  have h2 : Filter.Tendsto (fun M : ℕ ↦ ∑ k ∈ Finset.range (M + 1),
      C (k + 1) / ((k + 1).factorial : ℝ) * (1 / ((M + 1 : ℕ) : ℝ)) ^ (k + 1))
      Filter.atTop (nhds 0) :=
    ((tendsto_taylor_tail_sum hC0 hC_lim).comp (Filter.tendsto_add_atTop_nat 1)).congr fun _ ↦ rfl
  have h3 : Filter.Tendsto
      (fun M : ℕ ↦ C (M + 1) / ((M + 1 : ℕ) : ℝ) ^ (M + 1)) Filter.atTop (nhds 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (hC_lim.comp (Filter.tendsto_add_atTop_nat 1))
      (Filter.Eventually.of_forall fun M ↦
        div_nonneg (hC0 (M + 1) (Nat.succ_pos M)) (by positivity))
      ((Filter.eventually_ge_atTop 1).mono fun M hM1 ↦ ?_)
    dsimp only [Function.comp_apply]; rw [Nat.add_sub_cancel]
    have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM1
    exact div_le_div_of_nonneg_left (hC0 (M + 1) (Nat.succ_pos M)) (by positivity)
      (pow_le_pow_left₀ hMpos.le (Nat.cast_le.mpr (Nat.le_succ M)) (M + 1))
  have herr : Filter.Tendsto (fun M : ℕ ↦ C 1 / ((M + 1 : ℕ) : ℝ) + (∑ k ∈ Finset.range (M + 1),
      C (k + 1) / ((k + 1).factorial : ℝ) * (1 / ((M + 1 : ℕ) : ℝ)) ^ (k + 1)) +
      C (M + 1) / ((M + 1 : ℕ) : ℝ) ^ (M + 1)) Filter.atTop (nhds 0) := by
    simpa only [add_zero] using (h1.add h2).add h3
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun M ↦ ?_) herr
  have hgm : ContDiffOn ℝ (M + 1) g (Set.Icc (0 : ℝ) 1) := hg.of_le le_top
  have h0 := (abs_nonneg _).trans (abs_sub_cellAverage_nodalReconstruct_le (M := M) hgm
    (fun r hr1 _ ξ hξ ↦ hC r hr1 ξ hξ) (z := 0) ⟨le_rfl, zero_le_one⟩)
  refine (ContinuousMap.norm_le _ h0).mpr fun z ↦ ?_
  rw [ContinuousMap.sub_apply, cellAverageInterpMap_apply, Real.norm_eq_abs, abs_sub_comm]
  exact abs_sub_cellAverage_nodalReconstruct_le (M := M) hgm (fun r hr1 _ ξ hξ ↦ hC r hr1 ξ hξ) z.2

/-- **Uniform convergence of cell-average Lagrange interpolation (`ε`-form)** on `[0, 1]`. -/
theorem eventually_abs_sub_cellAverage_nodalReconstruct_lt {C : ℕ → ℝ} {g : ℝ → ℝ}
    (hg : ContDiffOn ℝ ⊤ g (Set.Icc (0 : ℝ) 1))
    (hC : ∀ n, 1 ≤ n → ∀ ξ ∈ Set.Icc (0 : ℝ) 1,
      |iteratedDerivWithin n g (Set.Icc (0 : ℝ) 1) ξ| ≤ C n)
    (hC_lim : Filter.Tendsto (fun n : ℕ ↦ C n / ((n - 1 : ℕ) : ℝ) ^ n) Filter.atTop (nhds 0)) :
    ∀ ε > 0, ∀ᶠ M in Filter.atTop, ∀ z ∈ Set.Icc (0 : ℝ) 1,
      |g z - nodalReconstruct (leftEquidistantNodes (M + 1)) (cellAverageVal (M + 1) g) z| < ε := by
  have hlim := tendsto_iff_norm_sub_tendsto_zero.mp
    (tendsto_cellAverage_nodalReconstruct_continuousMap hg hC hC_lim)
  intro ε hε
  refine (Filter.eventually_atTop.mpr (Metric.tendsto_atTop.mp hlim ε hε)).mono fun M hM z hz ↦ ?_
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hM
  have hle := ContinuousMap.norm_coe_le_norm (cellAverageInterpMap M g -
    ⟨(Set.Icc (0 : ℝ) 1).domRestrict g, hg.continuousOn.domRestrict⟩) ⟨z, hz⟩
  rw [ContinuousMap.sub_apply, cellAverageInterpMap_apply, Real.norm_eq_abs, abs_sub_comm] at hle
  exact hle.trans_lt hM

/-- Boundedness above of the uniform error image on `[0, 1]` for any continuous `g`. -/
theorem bddAbove_image_abs_sub_nodalReconstruct {M : ℕ} {g : ℝ → ℝ}
    (hg : ContinuousOn g (Set.Icc (0 : ℝ) 1)) (ξ : Fin (M + 1) → ℝ) (v : Fin (M + 1) → ℝ) :
    BddAbove ((fun z ↦ |g z - nodalReconstruct ξ v z|) '' Set.Icc (0 : ℝ) 1) :=
  (isCompact_Icc.image_of_continuousOn
    (hg.sub (contDiff_nodalReconstruct ξ v 0).continuous.continuousOn).abs).bddAbove

/-- **Uniform supremum convergence of cell-average Lagrange interpolation** on `[0, 1]`. -/
theorem tendsto_sup_abs_sub_cellAverage_nodalReconstruct {C : ℕ → ℝ} {g : ℝ → ℝ}
    (hg : ContDiffOn ℝ ⊤ g (Set.Icc (0 : ℝ) 1))
    (hC : ∀ n, 1 ≤ n → ∀ ξ ∈ Set.Icc (0 : ℝ) 1,
      |iteratedDerivWithin n g (Set.Icc (0 : ℝ) 1) ξ| ≤ C n)
    (hC_lim : Filter.Tendsto (fun n : ℕ ↦ C n / ((n - 1 : ℕ) : ℝ) ^ n) Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun M : ℕ ↦ sSup ((fun z ↦ |g z - nodalReconstruct
      (leftEquidistantNodes (M + 1)) (cellAverageVal (M + 1) g) z|) '' Set.Icc (0 : ℝ) 1))
      Filter.atTop (nhds 0) := by
  have hlim := tendsto_iff_norm_sub_tendsto_zero.mp
    (tendsto_cellAverage_nodalReconstruct_continuousMap hg hC hC_lim)
  refine squeeze_zero (fun M ↦ (abs_nonneg _).trans
    (le_csSup (bddAbove_image_abs_sub_nodalReconstruct hg.continuousOn _ _)
      ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩)) (fun M ↦ ?_) hlim
  refine csSup_le ⟨_, 0, ⟨le_rfl, zero_le_one⟩, rfl⟩ fun _ ⟨z, hz, hEq⟩ ↦ hEq ▸ ?_
  have hle := ContinuousMap.norm_coe_le_norm (cellAverageInterpMap M g -
    ⟨(Set.Icc (0 : ℝ) 1).domRestrict g, hg.continuousOn.domRestrict⟩) ⟨z, hz⟩
  rwa [ContinuousMap.sub_apply, cellAverageInterpMap_apply, Real.norm_eq_abs, abs_sub_comm] at hle

private lemma tendsto_const_div_sub_one_pow (C₀ : ℝ) :
    Filter.Tendsto (fun n : ℕ ↦ C₀ / ((n - 1 : ℕ) : ℝ) ^ n) Filter.atTop (nhds 0) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hgeom : Filter.Tendsto (fun n : ℕ ↦ |C₀| * (1 / 2 : ℝ) ^ n) Filter.atTop (nhds 0) := by
    simpa only [mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)).const_mul |C₀|
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hgeom
    (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
    ((Filter.eventually_ge_atTop 3).mono fun n hn3 ↦ ?_)
  rw [sub_zero, Real.norm_eq_abs, abs_div]
  have hpow : (2 : ℝ) ^ n ≤ ((n - 1 : ℕ) : ℝ) ^ n :=
    pow_le_pow_left₀ (by positivity) (by exact_mod_cast (by omega : 2 ≤ n - 1)) n
  rw [abs_of_pos (lt_of_lt_of_le (by positivity) hpow), one_div_pow, mul_one_div]
  exact div_le_div_of_nonneg_left (abs_nonneg C₀) (by positivity) hpow

/-- Constant-bound specialization (`ε`-form) of uniform cell-average interpolation convergence. -/
theorem eventually_abs_sub_cellAverage_nodalReconstruct_lt_of_const_bound {C₀ : ℝ} {g : ℝ → ℝ}
    (hg : ContDiffOn ℝ ⊤ g (Set.Icc (0 : ℝ) 1))
    (hC₀ : ∀ n, 1 ≤ n → ∀ ξ ∈ Set.Icc (0 : ℝ) 1,
      |iteratedDerivWithin n g (Set.Icc (0 : ℝ) 1) ξ| ≤ C₀) :
    ∀ ε > 0, ∀ᶠ M in Filter.atTop, ∀ z ∈ Set.Icc (0 : ℝ) 1,
      |g z - nodalReconstruct (leftEquidistantNodes (M + 1)) (cellAverageVal (M + 1) g) z| < ε :=
  eventually_abs_sub_cellAverage_nodalReconstruct_lt hg (C := fun _ ↦ C₀)
    (fun n hn ξ hξ ↦ hC₀ n hn ξ hξ) (tendsto_const_div_sub_one_pow C₀)

/-- Constant-bound specialization (supremum form) of cell-average interpolation convergence. -/
theorem tendsto_sup_abs_sub_cellAverage_nodalReconstruct_of_const_bound {C₀ : ℝ} {g : ℝ → ℝ}
    (hg : ContDiffOn ℝ ⊤ g (Set.Icc (0 : ℝ) 1))
    (hC₀ : ∀ n, 1 ≤ n → ∀ ξ ∈ Set.Icc (0 : ℝ) 1,
      |iteratedDerivWithin n g (Set.Icc (0 : ℝ) 1) ξ| ≤ C₀) :
    Filter.Tendsto (fun M : ℕ ↦ sSup ((fun z ↦ |g z - nodalReconstruct
      (leftEquidistantNodes (M + 1)) (cellAverageVal (M + 1) g) z|) '' Set.Icc (0 : ℝ) 1))
      Filter.atTop (nhds 0) :=
  tendsto_sup_abs_sub_cellAverage_nodalReconstruct hg (C := fun _ ↦ C₀)
    (fun n hn ξ hξ ↦ hC₀ n hn ξ hξ) (tendsto_const_div_sub_one_pow C₀)

/-- Constant-bound specialization (`ContinuousMap` form) of cell-average convergence. -/
theorem tendsto_cellAverage_nodalReconstruct_continuousMap_of_const_bound {C₀ : ℝ} {g : ℝ → ℝ}
    (hg : ContDiffOn ℝ ⊤ g (Set.Icc (0 : ℝ) 1))
    (hC₀ : ∀ n, 1 ≤ n → ∀ ξ ∈ Set.Icc (0 : ℝ) 1,
      |iteratedDerivWithin n g (Set.Icc (0 : ℝ) 1) ξ| ≤ C₀) :
    Filter.Tendsto (fun M : ℕ ↦ cellAverageInterpMap M g) Filter.atTop
      (nhds ⟨(Set.Icc (0 : ℝ) 1).domRestrict g, hg.continuousOn.domRestrict⟩) :=
  tendsto_cellAverage_nodalReconstruct_continuousMap hg (C := fun _ ↦ C₀)
    (fun n hn ξ hξ ↦ hC₀ n hn ξ hξ) (tendsto_const_div_sub_one_pow C₀)

/-- Under `C n / (n - 1) ^ n → 0`, `Polynomial.bestUniformError 0 1 M` of `g|_{[0, 1]}` tends to
`0`. -/
theorem tendsto_bestUniformError_of_cellAverage {C : ℕ → ℝ} {g : ℝ → ℝ}
    (hg : ContDiffOn ℝ ⊤ g (Set.Icc (0 : ℝ) 1))
    (hC : ∀ n, 1 ≤ n → ∀ ξ ∈ Set.Icc (0 : ℝ) 1,
      |iteratedDerivWithin n g (Set.Icc (0 : ℝ) 1) ξ| ≤ C n)
    (hC_lim : Filter.Tendsto (fun n : ℕ ↦ C n / ((n - 1 : ℕ) : ℝ) ^ n) Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun M : ℕ ↦ Polynomial.bestUniformError 0 1 M
      ⟨(Set.Icc (0 : ℝ) 1).domRestrict g, hg.continuousOn.domRestrict⟩) Filter.atTop (nhds 0) := by
  let gMap : C(Set.Icc (0 : ℝ) 1, ℝ) :=
    ⟨(Set.Icc (0 : ℝ) 1).domRestrict g, hg.continuousOn.domRestrict⟩
  have hnorm_lim := (tendsto_iff_norm_sub_tendsto_zero.mp
    (tendsto_cellAverage_nodalReconstruct_continuousMap hg hC hC_lim)).congr fun _ ↦
    norm_sub_rev _ gMap
  refine squeeze_zero (fun M ↦ Polynomial.bestUniformError_nonneg 0 1 M gMap) (fun M ↦ ?_) hnorm_lim
  let p : ℝ[X] := _root_.Lagrange.interpolate Finset.univ (leftEquidistantNodes (M + 1))
    (cellAverageVal (M + 1) g)
  have hp_deg : p ∈ Polynomial.degreeLE ℝ M := by
    rw [← Polynomial.degreeLT_succ_eq_degreeLE, Polynomial.mem_degreeLT]
    have hlt : p.degree < ((Finset.univ : Finset (Fin (M + 1))).card : WithBot ℕ) :=
      _root_.Lagrange.degree_interpolate_lt (cellAverageVal (M + 1) g)
        (injective_leftEquidistantNodes (M + 1)).injOn
    simpa using hlt
  have hp_eq : p.toContinuousMapOn (Set.Icc (0 : ℝ) 1) = cellAverageInterpMap M g := by
    ext z; simp [p, _root_.Lagrange.interpolate_apply, Polynomial.eval_finsetSum, mul_comm]
  rw [← hp_eq]; exact Polynomial.bestUniformError_le_of_mem_degreeLE gMap hp_deg

private lemma abs_iteratedDeriv_sin_cos_le_one :
    ∀ (k : ℕ) (x : ℝ), |iteratedDeriv k Real.sin x| ≤ 1 ∧ |iteratedDeriv k Real.cos x| ≤ 1
  | 0, x => ⟨Real.abs_sin_le_one x, Real.abs_cos_le_one x⟩
  | k + 1, x => by
      rw [iteratedDeriv_succ', iteratedDeriv_succ', Real.deriv_sin,
        show deriv Real.cos = -Real.sin from funext fun _ ↦ Real.deriv_cos,
        iteratedDeriv_neg, abs_neg]
      exact ⟨(abs_iteratedDeriv_sin_cos_le_one k x).2, (abs_iteratedDeriv_sin_cos_le_one k x).1⟩

/-- Transcendental non-vacuity witness: cell-average Lagrange interpolants of `Real.sin` converge
uniformly on `[0, 1]`. -/
theorem tendsto_cellAverage_nodalReconstruct_sin :
    Filter.Tendsto (fun M : ℕ ↦ cellAverageInterpMap M Real.sin) Filter.atTop
      (nhds ⟨(Set.Icc (0 : ℝ) 1).domRestrict Real.sin,
        Real.continuous_sin.continuousOn.domRestrict⟩) :=
  tendsto_cellAverage_nodalReconstruct_continuousMap_of_const_bound (C₀ := 1)
    Real.contDiff_sin.contDiffOn fun n _ ξ hξ ↦ by
      rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc zero_lt_one)
        Real.contDiff_sin.contDiffAt hξ]
      exact (abs_iteratedDeriv_sin_cos_le_one n ξ).1
end PaperLib.Lagrange
