module

public import PaperLib.Dynamics.HybridSystem.BasicCondition
public import PaperLib.Optimization.IntegerProgramming.MixedIntegerQuadratic.Defs

import PaperLib.Optimization.IntegerProgramming.IntegerHull.MinkowskiWeyl
import PaperLib.Optimization.IntegerProgramming.MixedIntegerQuadratic.ConstraintStability
import PaperLib.Optimization.IntegerProgramming.MixedIntegerQuadratic.RecessionCone
import Mathlib.NumberTheory.Real.Irrational

/-!
# Parametric MIQP Sublevel Stability, Coercive & Bounded-Recession Criteria, and Counterexamples

Sublevel upper semicontinuity theory for parametric mixed-integer quadratic programs (MIQPs) over
finite coordinate types `ι` and `κ` with an arbitrary integer-constrained coordinate subset
`S : Set ι`:
$$\min_{y \in \mathbb{R}^\iota} \; y^\top Q y + c^\top y
\qquad \text{subject to} \qquad A y \le \eta,\quad y_i \in \mathbb{Z}\ \forall i \in S.$$

1. **Bank–Hansel sublevel upper semicontinuity under rational `Q` and `A`**: pointwise and
   domain-wide upper semicontinuity of `mixedIntQuadSublevel Q A S` without symmetry or convexity of
   `Q`, plus sequential open-thickening and Minkowski closed-ball formulations.
2. **Coercive, bounded-recession, MILP (`Q = 0`), and `ε`-optimal composition stability**:
   compactness, local boundedness, and upper semicontinuity under quadratic coercivity (without
   rationality of `Q` or `A`), under `mixedIntFeasibleSet A S 0 ⊆ {0}` and `IsRational A` (for
   arbitrary real `Q`), MILP (`Q = 0`) specialization, and a general composition bridge to
   `mixedIntQuadEpsOptSet`.
3. **Irrational `Q` Pell failure counterexample and non-vacuity witnesses (`Fin 2`)**:
   counterexample refuting sublevel USC for rational `A = -1`, `S = Set.univ`, and symmetric PSD
   irrational `Q`, plus nontrivial coercive irrational and bounded-recession witnesses.

## Main declarations

All main declarations live in `namespace PaperLib.Optimization`:

- `isOuterSemicontinuousOn_mixedIntQuadSublevel`
- `isUpperSemicontinuousSetValuedWithinAt_mixedIntQuadSublevel_of_isRational`,
  `isUpperSemicontinuousSetValuedOn_mixedIntQuadSublevel_of_isRational`,
  `eventually_mixedIntQuadSublevel_subset_thickening_of_isRational`,
  `eventually_mixedIntQuadSublevel_subset_add_closedBall_of_isRational`
- Coercive & bounded-recession sublevel stability:
  `isCompact_mixedIntQuadSublevel_of_coercive`,
  `isLocallyBoundedSetValuedOn_mixedIntQuadSublevel_of_coercive`,
  `isUpperSemicontinuousSetValuedAt_mixedIntQuadSublevel_of_coercive`,
  `isUpperSemicontinuousSetValuedOn_mixedIntQuadSublevel_of_coercive`,
  `isCompact_mixedIntFeasibleSet_of_recession_subset_zero`,
  `isCompact_mixedIntQuadSublevel_of_recession_subset_zero`,
  `isLocallyBoundedSetValuedOn_mixedIntQuadSublevel_of_recession_subset_zero`,
  `isUpperSemicontinuousSetValuedAt_mixedIntQuadSublevel_of_recession_subset_zero`,
  `isUpperSemicontinuousSetValuedOn_mixedIntQuadSublevel_of_recession_subset_zero`
- `isUpperSemicontinuousSetValuedOn_mixedIntQuadSublevel_zero`,
  `isUpperSemicontinuousSetValuedOn_mixedIntQuadEpsOptSet_of_continuousOn_val`
- Counterexamples & witnesses (`Fin 2`):
  `not_eventually_mixedIntQuadSublevel_subset_thickening_irrational_fin_two`,
  `exists_con_isRational_not_isUpperSemicontinuousSetValuedOn_sublevel_fin_two`,
  `exists_coercive_irrational_sublevel_usc_fin_two`,
  `exists_recession_subset_zero_irrational_sublevel_usc_fin_two`
-/

public section

open Filter Matrix Metric Set Topology
open scoped BigOperators Pointwise

namespace PaperLib.Optimization

open _root_.Optimization
open PaperLib.Matrix

/-! ### General Outer Semicontinuity and Recession Helpers -/

section OuterSemicontinuityAndRecession

variable {ι κ : Type*} [Fintype ι]

/-- For arbitrary real `Q`, `A`, and `S`, the sublevel multifunction
`q ↦ mixedIntQuadSublevel Q A S q.1 q.2.1 q.2.2` is outer semicontinuous everywhere. -/
theorem isOuterSemicontinuousOn_mixedIntQuadSublevel
    (Q : Matrix ι ι ℝ) (A : Matrix κ ι ℝ) (S : Set ι) :
    Dynamics.IsOuterSemicontinuousOn
      (fun q : (ι → ℝ) × (κ → ℝ) × ℝ ↦ mixedIntQuadSublevel Q A S q.1 q.2.1 q.2.2)
      Set.univ := by
  intro q₀ _ qk yk y₀ _ hq_lim hy_mem hy_lim
  have hc_lim := continuous_fst.continuousAt.tendsto.comp hq_lim
  have hη_lim := (continuous_fst.comp continuous_snd).continuousAt.tendsto.comp hq_lim
  have ha_lim := (continuous_snd.comp continuous_snd).continuousAt.tendsto.comp hq_lim
  have hAy₀ : A *ᵥ y₀ ≤ q₀.2.1 := fun i ↦ by
    have hrow : Continuous fun y : ι → ℝ ↦ (A *ᵥ y) i :=
      continuous_finsetSum _ fun j _ ↦ continuous_const.mul (continuous_apply j)
    exact le_of_tendsto_of_tendsto (hrow.continuousAt.tendsto.comp hy_lim)
      ((continuous_apply i).continuousAt.tendsto.comp hη_lim)
      (Eventually.of_forall fun k ↦ (hy_mem k).1.1 i)
  have hy₀_int : y₀ ∈ mixedIntPoints S :=
    (isClosed_mixedIntPoints S).mem_of_tendsto hy_lim (Eventually.of_forall fun k ↦ (hy_mem k).1.2)
  have hobj_lim : Tendsto (fun k ↦ mixedIntQuadObj Q (qk k).1 (yk k)) atTop
      (𝓝 (mixedIntQuadObj Q q₀.1 y₀)) :=
    (continuous_mixedIntQuadObj_uncurry Q).continuousAt.tendsto.comp (hc_lim.prodMk_nhds hy_lim)
  have hy₀_le : mixedIntQuadObj Q q₀.1 y₀ ≤ q₀.2.2 :=
    le_of_tendsto_of_tendsto hobj_lim ha_lim (Eventually.of_forall fun k ↦ (hy_mem k).2)
  exact ⟨⟨hAy₀, hy₀_int⟩, hy₀_le⟩

private lemma add_mem_mixedIntFeasibleSet_zero {A : Matrix κ ι ℝ} {S : Set ι} {η : κ → ℝ}
    {y d : ι → ℝ} (hy : y ∈ mixedIntFeasibleSet A S η) (hd : d ∈ mixedIntFeasibleSet A S 0) :
    y + d ∈ mixedIntFeasibleSet A S η := by
  refine ⟨fun i ↦ ?_, fun i hi ↦ ?_⟩
  · have hyi : (A *ᵥ y) i ≤ η i := hy.1 i
    have hdi : (A *ᵥ d) i ≤ 0 := hd.1 i
    rw [Matrix.mulVec_add, Pi.add_apply]; linarith
  · obtain ⟨zy, hzy⟩ := hy.2 i hi
    obtain ⟨zd, hzd⟩ := hd.2 i hi
    exact ⟨zy + zd, by simp [hzy, hzd]⟩

private lemma natCast_smul_mem_mixedIntFeasibleSet_zero {A : Matrix κ ι ℝ} {S : Set ι}
    {d : ι → ℝ} (hd : d ∈ mixedIntFeasibleSet A S 0) (k : ℕ) :
    (k : ℝ) • d ∈ mixedIntFeasibleSet A S 0 := by
  refine ⟨fun i ↦ ?_, fun i hi ↦ ?_⟩
  · rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    exact mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg k) (hd.1 i)
  · obtain ⟨z, hz⟩ := hd.2 i hi
    exact ⟨(k : ℤ) * z, by simp [hz]⟩

private lemma sum_natCast_smul_mem_mixedIntFeasibleSet_zero {A : Matrix κ ι ℝ} {S : Set ι}
    (Z : Finset (ι → ℝ)) (m : (ι → ℝ) → ℕ) (hZ : ∀ z ∈ Z, z ∈ mixedIntFeasibleSet A S 0) :
    (∑ z ∈ Z, (m z : ℝ) • z) ∈ mixedIntFeasibleSet A S 0 := by
  classical
  induction Z using Finset.induction_on with
  | empty => simpa using zero_mem_mixedIntFeasibleSet_zero A S
  | @insert z Z hz ih =>
    rw [Finset.sum_insert hz]
    exact add_mem_mixedIntFeasibleSet_zero
      (natCast_smul_mem_mixedIntFeasibleSet_zero (hZ z (Finset.mem_insert_self z Z)) (m z))
      (ih fun w hw ↦ hZ w (Finset.mem_insert_of_mem hw))

private lemma dotProduct_mulVec_nonneg_of_mem_dom {Q : Matrix ι ι ℝ} {A : Matrix κ ι ℝ}
    {S : Set ι} {c : ι → ℝ} {η : κ → ℝ} (hdom : (c, η) ∈ mixedIntQuadDom Q A S)
    {d : ι → ℝ} (hd : d ∈ mixedIntFeasibleSet A S 0) : 0 ≤ d ⬝ᵥ (Q *ᵥ d) := by
  obtain ⟨⟨y, hy⟩, B, hB⟩ := hdom
  by_contra hneg; push Not at hneg
  set a : ℝ := -(d ⬝ᵥ (Q *ᵥ d)); have ha : 0 < a := neg_pos.mpr hneg
  let g : ℝ := mixedIntQuadGradVec Q c y ⬝ᵥ d
  obtain ⟨k, hk⟩ := exists_nat_gt (max 1 ((|g| + |mixedIntQuadObj Q c y| + |B| + 1) / a))
  have hk_ge1 : (1 : ℝ) ≤ k := (le_max_left _ _).trans hk.le
  have hk_pos : (0 : ℝ) < k := zero_lt_one.trans_le hk_ge1
  have hge : B ≤ mixedIntQuadObj Q c (y + (k : ℝ) • d) := hB ⟨_,
    add_mem_mixedIntFeasibleSet_zero hy (natCast_smul_mem_mixedIntFeasibleSet_zero hd k), rfl⟩
  rw [mixedIntQuadObj_add_eq_gradVec, dotProduct_smul, mulVec_smul, smul_dotProduct,
    dotProduct_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul] at hge
  have hka : (k : ℝ) * (|g| + |mixedIntQuadObj Q c y| + |B| + 1) < (k : ℝ) * ((k : ℝ) * a) :=
    mul_lt_mul_of_pos_left ((div_lt_iff₀ ha).mp ((le_max_right _ _).trans_lt hk)) hk_pos
  have hle_k : |g| * (k : ℝ) + |mixedIntQuadObj Q c y| + |B| + 1 ≤
      (k : ℝ) * (|g| + |mixedIntQuadObj Q c y| + |B| + 1) := by
    nlinarith [abs_nonneg (mixedIntQuadObj Q c y), abs_nonneg B]
  have hgt_g : g * (k : ℝ) ≤ |g| * (k : ℝ) := mul_le_mul_of_nonneg_right (le_abs_self g) hk_pos.le
  rw [show d ⬝ᵥ (Q *ᵥ d) = -a by dsimp [a]; ring] at hge
  dsimp only [g] at hgt_g hle_k hka
  linarith [le_abs_self (mixedIntQuadObj Q c y), neg_abs_le B]

private lemma quadGradVec_dot_nonneg_of_mem_dom {Q : Matrix ι ι ℝ} {A : Matrix κ ι ℝ}
    {S : Set ι} {c : ι → ℝ} {η : κ → ℝ} (hdom : (c, η) ∈ mixedIntQuadDom Q A S)
    {y : ι → ℝ} (hy : y ∈ mixedIntFeasibleSet A S η)
    {d : ι → ℝ} (hd : d ∈ mixedIntFeasibleSet A S 0) (hdQ : d ⬝ᵥ (Q *ᵥ d) = 0) :
    0 ≤ mixedIntQuadGradVec Q c y ⬝ᵥ d := by
  obtain ⟨_, B, hB⟩ := hdom
  by_contra hneg; push Not at hneg
  set b : ℝ := -(mixedIntQuadGradVec Q c y ⬝ᵥ d); have hb : 0 < b := neg_pos.mpr hneg
  obtain ⟨k, hk⟩ := exists_nat_gt ((|mixedIntQuadObj Q c y - B| + 1) / b)
  have hge : B ≤ mixedIntQuadObj Q c (y + (k : ℝ) • d) := hB ⟨_,
    add_mem_mixedIntFeasibleSet_zero hy (natCast_smul_mem_mixedIntFeasibleSet_zero hd k), rfl⟩
  rw [mixedIntQuadObj_add_eq_gradVec, dotProduct_smul, mulVec_smul, smul_dotProduct,
    dotProduct_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul, hdQ, mul_zero, mul_zero,
    add_zero] at hge
  have hkb : |mixedIntQuadObj Q c y - B| + 1 < (k : ℝ) * b := (div_lt_iff₀ hb).mp hk
  have hneg_b : mixedIntQuadGradVec Q c y ⬝ᵥ d = -b := by dsimp [b]; ring
  rw [hneg_b] at hge
  linarith [le_abs_self (mixedIntQuadObj Q c y - B)]

private lemma copos_of_mem_dom_of_con_isRational [Finite κ] {Q : Matrix ι ι ℝ}
    {A : Matrix κ ι ℝ} (hA : IsRational A) {S : Set ι} {c : ι → ℝ} {η : κ → ℝ}
    (hdom : (c, η) ∈ mixedIntQuadDom Q A S) :
    ∀ d ∈ A.halfspacePolyhedron 0, 0 ≤ d ⬝ᵥ (Q *ᵥ d) := by
  classical
  cases nonempty_fintype κ
  obtain ⟨_, R, _, _, hR_int, _, hrec₀⟩ := exists_finset_conv_add_cone_of_isRationalPolyhedron
    hA.isRationalPolyhedron_halfspacePolyhedron_zero ⟨0, by simp⟩
  rw [Matrix.recessionCone_halfspacePolyhedron ⟨0, by simp⟩] at hrec₀
  have hR_cone (r : ι → ℝ) (hr : r ∈ R) : r ∈ A.halfspacePolyhedron 0 :=
    hrec₀ ▸ PointedCone.subset_hull hr
  have hrat_nn (d : ι → ℝ) (hd : d ∈ A.halfspacePolyhedron 0) (hd_rat : d ∈ ratPoints ι) :
      0 ≤ d ⬝ᵥ (Q *ᵥ d) := by
    choose q hq using hd_rat
    let D : ℕ := ∏ j : ι, (q j).den
    have hD_pos : 0 < (D : ℝ) := Nat.cast_pos.mpr (Finset.prod_pos fun j _ ↦ (q j).pos)
    have hDd_int : (D : ℝ) • d ∈ intPoints ι := mem_intPoints_iff.mpr fun i ↦ by
      obtain ⟨k, hk⟩ := Finset.dvd_prod_of_mem (fun j : ι ↦ (q j).den) (Finset.mem_univ i)
      have hk' : (D : ℝ) = ((q i).den : ℝ) * (k : ℝ) := by dsimp [D]; exact_mod_cast hk
      have hq_eq : ((q i : ℚ) : ℝ) = ((q i).num : ℝ) / ((q i).den : ℝ) := by
        exact_mod_cast (Rat.num_div_den (q i)).symm
      have hden_ne : ((q i).den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (q i).pos.ne'
      refine ⟨(k : ℤ) * (q i).num, ?_⟩
      rw [Pi.smul_apply, smul_eq_mul, ← hq i, hq_eq, hk', Int.cast_mul, Int.cast_natCast]
      field_simp [hden_ne]
    have hDd_cone : (D : ℝ) • d ∈ A.halfspacePolyhedron 0 := fun i ↦ by
      rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      exact mul_nonpos_of_nonneg_of_nonpos hD_pos.le (hd i)
    have hnn := dotProduct_mulVec_nonneg_of_mem_dom hdom
      ⟨hDd_cone, fun i _ ↦ mem_intPoints_iff.mp hDd_int i⟩
    rw [Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul] at hnn
    exact nonneg_of_mul_nonneg_right (show 0 ≤ (D : ℝ) ^ 2 * (d ⬝ᵥ (Q *ᵥ d)) by linarith)
      (sq_pos_of_pos hD_pos)
  intro d hd
  have hd_hull : d ∈ PointedCone.hull ℝ (R : Set (ι → ℝ)) := by
    rw [← SetLike.mem_coe, ← hrec₀]; exact hd
  obtain ⟨μ, -, hμ⟩ := Submodule.mem_span_finset.mp hd_hull
  have hμ_eq : ∑ r ∈ R, (μ r : ℝ) • r = d := by simpa only [← Nonneg.coe_smul] using hμ
  let dSeq : ℕ → ι → ℝ := fun k ↦
    ∑ r ∈ R, (((⌊((k + 1 : ℕ) : ℝ) * (μ r : ℝ)⌋ : ℚ) / (k + 1 : ℚ) : ℚ) : ℝ) • r
  have hsum_rat (s : Finset (ι → ℝ)) (f : (ι → ℝ) → ℚ) (hs : ∀ r ∈ s, r ∈ ratPoints ι) :
      (∑ r ∈ s, (f r : ℝ) • r) ∈ ratPoints ι := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert r s hr ih =>
      rw [Finset.sum_insert hr]
      exact add_mem_ratPoints (rat_smul_mem_ratPoints (hs r (Finset.mem_insert_self r s)) (f r))
        (ih fun w hw ↦ hs w (Finset.mem_insert_of_mem hw))
  have hdSeq_rat (k : ℕ) : dSeq k ∈ ratPoints ι :=
    hsum_rat R _ fun r hr ↦ intPoints_subset_ratPoints ι (hR_int hr)
  have hdSeq_cone (k : ℕ) : dSeq k ∈ A.halfspacePolyhedron 0 := fun i ↦ by
    simp only [dSeq, Matrix.mulVec_sum, Matrix.mulVec_smul, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, Pi.zero_apply]
    refine Finset.sum_nonpos fun r hr ↦ mul_nonpos_of_nonneg_of_nonpos ?_ (hR_cone r hr i)
    have hfl : (0 : ℤ) ≤ ⌊((k + 1 : ℕ) : ℝ) * (μ r : ℝ)⌋ :=
      Int.floor_nonneg.mpr (mul_nonneg (Nat.cast_nonneg _) (μ r).2)
    have hfl_q : (0 : ℚ) ≤ (⌊((k + 1 : ℕ) : ℝ) * (μ r : ℝ)⌋ : ℚ) := by exact_mod_cast hfl
    exact_mod_cast div_nonneg hfl_q (by positivity : (0 : ℚ) ≤ k + 1)
  have hdSeq_lim : Tendsto dSeq atTop (𝓝 d) := by
    rw [← hμ_eq]
    refine tendsto_finsetSum R fun r _ ↦ Tendsto.smul (Metric.tendsto_atTop.mpr fun ε hε ↦ ?_)
      tendsto_const_nhds
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
    refine ⟨N, fun k hk ↦ ?_⟩
    have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hq_cast : (((⌊((k + 1 : ℕ) : ℝ) * (μ r : ℝ)⌋ : ℚ) / (k + 1 : ℚ) : ℚ) : ℝ) =
        (⌊((k : ℝ) + 1) * (μ r : ℝ)⌋ : ℝ) / ((k : ℝ) + 1) := by push_cast; rfl
    have hdiv : (⌊((k : ℝ) + 1) * (μ r : ℝ)⌋ : ℝ) / ((k : ℝ) + 1) - (μ r : ℝ) =
        ((⌊((k : ℝ) + 1) * (μ r : ℝ)⌋ : ℝ) - ((k : ℝ) + 1) * (μ r : ℝ)) / ((k : ℝ) + 1) := by
      field_simp [hk_pos.ne']
    have habs_num : |(⌊((k : ℝ) + 1) * (μ r : ℝ)⌋ : ℝ) - ((k : ℝ) + 1) * (μ r : ℝ)| < 1 :=
      abs_lt.mpr ⟨by linarith [Int.lt_floor_add_one (((k : ℝ) + 1) * (μ r : ℝ))],
        by linarith [Int.floor_le (((k : ℝ) + 1) * (μ r : ℝ))]⟩
    rw [Real.dist_eq, hq_cast, hdiv, abs_div, abs_of_pos hk_pos]
    refine (div_lt_div_of_pos_right habs_num hk_pos).trans ?_
    rw [div_lt_iff₀ hk_pos]
    have hNk : (N : ℝ) ≤ k := by exact_mod_cast hk
    nlinarith [(div_lt_iff₀ hε).mp hN]
  have hq_cont : Continuous fun v : ι → ℝ ↦ v ⬝ᵥ (Q *ᵥ v) := by
    have heq : (fun v : ι → ℝ ↦ v ⬝ᵥ (Q *ᵥ v)) = mixedIntQuadObj Q 0 := by
      ext v; simp [mixedIntQuadObj_def]
    rw [heq]; exact continuous_mixedIntQuadObj Q 0
  exact ge_of_tendsto (hq_cont.continuousAt.tendsto.comp hdSeq_lim)
    (Eventually.of_forall fun k ↦ hrat_nn (dSeq k) (hdSeq_cone k) (hdSeq_rat k))

end OuterSemicontinuityAndRecession

/-! ### Bank–Hansel Sublevel Upper Semicontinuity Under Rational `Q` and `A` -/

section RationalSublevelUSC

variable {ι κ : Type*} [Fintype ι]

private lemma dotProduct_symmHalf_comm (Q : Matrix ι ι ℝ) (x y : ι → ℝ) :
    x ⬝ᵥ (((1 / 2 : ℝ) • (Q + Qᵀ)) *ᵥ y) = y ⬝ᵥ (((1 / 2 : ℝ) • (Q + Qᵀ)) *ᵥ x) := by
  have htr (M : Matrix ι ι ℝ) : x ⬝ᵥ (Mᵀ *ᵥ y) = y ⬝ᵥ (M *ᵥ x) := by
    rw [dotProduct_mulVec, ← mulVec_transpose, transpose_transpose, dotProduct_comm]
  simp only [smul_mulVec, add_mulVec, dotProduct_smul, dotProduct_add, smul_eq_mul]
  rw [htr Q, ← htr Qᵀ, transpose_transpose]; ring

private lemma dotProduct_symmHalf_self (Q : Matrix ι ι ℝ) (x : ι → ℝ) :
    x ⬝ᵥ (((1 / 2 : ℝ) • (Q + Qᵀ)) *ᵥ x) = x ⬝ᵥ (Q *ᵥ x) := by
  have htr : x ⬝ᵥ (Qᵀ *ᵥ x) = x ⬝ᵥ (Q *ᵥ x) := by
    rw [dotProduct_mulVec, ← mulVec_transpose, transpose_transpose, dotProduct_comm]
  simp only [smul_mulVec, add_mulVec, dotProduct_smul, dotProduct_add, smul_eq_mul, htr]; ring

private lemma dotProduct_symmHalf_nonneg_of_copos {Q : Matrix ι ι ℝ} {M : Matrix κ ι ℝ}
    (hcopos : ∀ d ∈ M.halfspacePolyhedron 0, 0 ≤ d ⬝ᵥ (Q *ᵥ d))
    {u z : ι → ℝ} (hu : u ∈ M.halfspacePolyhedron 0) (hz : z ∈ M.halfspacePolyhedron 0)
    (hzQ : z ⬝ᵥ (Q *ᵥ z) = 0) :
    0 ≤ u ⬝ᵥ (((1 / 2 : ℝ) • (Q + Qᵀ)) *ᵥ z) := by
  by_contra hneg; push Not at hneg
  set b : ℝ := -(u ⬝ᵥ (((1 / 2 : ℝ) • (Q + Qᵀ)) *ᵥ z)); have hb : 0 < b := neg_pos.mpr hneg
  let t : ℝ := (|u ⬝ᵥ (Q *ᵥ u)| + 1) / (2 * b)
  have ht_pos : 0 < t := div_pos (by positivity) (by positivity)
  have hmem : u + t • z ∈ M.halfspacePolyhedron 0 := fun i ↦ by
    rw [mulVec_add, mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    exact add_nonpos (hu i) (mul_nonpos_of_nonneg_of_nonpos ht_pos.le (hz i))
  have hnn : 0 ≤ mixedIntQuadObj Q 0 (u + t • z) := by
    simpa [mixedIntQuadObj_zero_lin] using hcopos (u + t • z) hmem
  rw [mixedIntQuadObj_add_eq_gradVec, mixedIntQuadObj_zero_lin, dotProduct_smul, mulVec_smul,
    smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul, hzQ, mul_zero,
    mul_zero, add_zero] at hnn
  have hcross : mixedIntQuadGradVec Q 0 u ⬝ᵥ z =
      2 * (u ⬝ᵥ (((1 / 2 : ℝ) • (Q + Qᵀ)) *ᵥ z)) := by
    rw [mixedIntQuadGradVec_def, add_zero, dotProduct_comm, dotProduct_symmHalf_comm]
    simp only [smul_mulVec, dotProduct_smul, smul_eq_mul]; ring
  rw [hcross] at hnn
  have hcancel : 2 * (t * (u ⬝ᵥ (((1 / 2 : ℝ) • (Q + Qᵀ)) *ᵥ z))) = -(|u ⬝ᵥ (Q *ᵥ u)| + 1) := by
    rw [show u ⬝ᵥ (((1 / 2 : ℝ) • (Q + Qᵀ)) *ᵥ z) = -b by dsimp [b]; ring]
    dsimp [t]; field_simp [hb.ne']
  linarith [le_abs_self (u ⬝ᵥ (Q *ᵥ u))]

private lemma exists_active_cone_step [Finite κ] {A : Matrix κ ι ℝ} {d : ι → ℝ}
    (hd : d ∈ A.halfspacePolyhedron 0) {u : ι → ℝ}
    (hu : ∀ i, (A *ᵥ d) i = 0 → (A *ᵥ u) i = 0) :
    ∃ δ > 0, ∀ i, (A *ᵥ d) i + δ * |(A *ᵥ u) i| ≤ 0 := by
  classical
  cases nonempty_fintype κ
  let J : Finset κ := Finset.univ.filter fun i ↦ (A *ᵥ d) i < 0
  by_cases hJ : J.Nonempty
  · let δ : ℝ := J.inf' hJ fun i ↦ (-(A *ᵥ d) i) / (|(A *ᵥ u) i| + 1)
    have hδ_pos : 0 < δ := (Finset.lt_inf'_iff hJ).mpr fun i hi ↦
      div_pos (neg_pos.mpr (Finset.mem_filter.mp hi).2) (by positivity)
    refine ⟨δ, hδ_pos, fun i ↦ ?_⟩
    by_cases hiJ : i ∈ J
    · have hle : δ ≤ (-(A *ᵥ d) i) / (|(A *ᵥ u) i| + 1) :=
        Finset.inf'_le (fun i ↦ (-(A *ᵥ d) i) / (|(A *ᵥ u) i| + 1)) hiJ
      linarith [(le_div_iff₀ (by positivity : 0 < |(A *ᵥ u) i| + 1)).mp hle]
    · have hi0 : (A *ᵥ d) i = 0 := le_antisymm (hd i) (not_lt.mp fun hlt ↦
        hiJ (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hlt⟩))
      rw [hi0, hu i hi0, abs_zero, mul_zero, add_zero]
  · rw [Finset.not_nonempty_iff_eq_empty] at hJ
    refine ⟨1, zero_lt_one, fun i ↦ ?_⟩
    have hi0 : (A *ᵥ d) i = 0 := le_antisymm (hd i) (not_lt.mp fun hlt ↦
      Finset.notMem_empty i (hJ ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ i, hlt⟩))
    rw [hi0, hu i hi0, abs_zero, mul_zero, add_zero]

private lemma dotProduct_symmHalf_eq_zero_of_active [Finite κ] {Q : Matrix ι ι ℝ}
    {A : Matrix κ ι ℝ} (hcopos : ∀ d ∈ A.halfspacePolyhedron 0, 0 ≤ d ⬝ᵥ (Q *ᵥ d))
    {d : ι → ℝ} (hd : d ∈ A.halfspacePolyhedron 0) (hdQ : d ⬝ᵥ (Q *ᵥ d) = 0)
    {u : ι → ℝ} (hu : ∀ i, (A *ᵥ d) i = 0 → (A *ᵥ u) i = 0) :
    u ⬝ᵥ (((1 / 2 : ℝ) • (Q + Qᵀ)) *ᵥ d) = 0 := by
  obtain ⟨δ, hδ_pos, hδ⟩ := exists_active_cone_step hd hu
  have hmem (s : ℝ) (hs : |s| ≤ δ) : d + s • u ∈ A.halfspacePolyhedron 0 := fun i ↦ by
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Pi.zero_apply]
    have h1 : s * (A *ᵥ u) i ≤ δ * |(A *ᵥ u) i| := (le_abs_self _).trans
      ((abs_mul s _).trans_le (mul_le_mul_of_nonneg_right hs (abs_nonneg _)))
    linarith [hδ i]
  have hpos := dotProduct_symmHalf_nonneg_of_copos hcopos
    (hmem δ (by simp [abs_of_pos hδ_pos])) hd hdQ
  have hneg := dotProduct_symmHalf_nonneg_of_copos hcopos
    (hmem (-δ) (by simp [abs_neg, abs_of_pos hδ_pos])) hd hdQ
  have hdS : d ⬝ᵥ (((1 / 2 : ℝ) • (Q + Qᵀ)) *ᵥ d) = 0 := by rwa [dotProduct_symmHalf_self]
  rw [add_dotProduct, smul_dotProduct, smul_eq_mul, hdS, zero_add] at hpos hneg
  exact le_antisymm (by nlinarith) (nonneg_of_mul_nonneg_right hpos hδ_pos)

private lemma exists_int_zero_ray_of_isRational {κ : Type} [Finite κ] {Q : Matrix ι ι ℝ}
    {B : Matrix κ ι ℝ} (hQ : IsRational Q) (hB : IsRational B)
    (hcopos : ∀ d ∈ B.halfspacePolyhedron 0, 0 ≤ d ⬝ᵥ (Q *ᵥ d))
    (hex : ∃ d ∈ B.halfspacePolyhedron 0, d ≠ 0 ∧ d ⬝ᵥ (Q *ᵥ d) = 0) :
    ∃ z₀ ∈ B.halfspacePolyhedron 0, z₀ ∈ intPoints ι ∧ z₀ ≠ 0 ∧ z₀ ⬝ᵥ (Q *ᵥ z₀) = 0 := by
  classical
  cases nonempty_fintype κ
  obtain ⟨d₀, hd₀_B, hd₀_ne, hd₀_Q⟩ := hex
  let I : Finset κ := Finset.univ.filter fun i ↦ (B *ᵥ d₀) i = 0
  let B_W : Matrix (I ⊕ I) ι ℝ := Matrix.of fun idx ↦ match idx with
    | Sum.inl i => B i.1 | Sum.inr i => -B i.1
  have hB_W_rat : IsRational B_W := Matrix.isRational_iff_forall_exists_rat.mpr fun idx j ↦ by
    rcases idx with i | i
    · exact Matrix.isRational_iff_forall_exists_rat.mp hB i.1 j
    · obtain ⟨q, hq⟩ := Matrix.isRational_iff_forall_exists_rat.mp hB i.1 j
      exact ⟨-q, by simp [B_W, hq]⟩
  have hB_W_iff (u : ι → ℝ) : u ∈ B_W.halfspacePolyhedron 0 ↔ ∀ i ∈ I, (B *ᵥ u) i = 0 := by
    rw [Matrix.mem_halfspacePolyhedron_iff, Pi.le_def]
    simp only [Sum.forall, Subtype.forall, B_W, Matrix.mulVec, Matrix.of_apply, Pi.zero_apply,
      neg_dotProduct]
    exact ⟨fun ⟨h1, h2⟩ i hi ↦ le_antisymm (h1 i hi) (by linarith [h2 i hi]),
      fun h ↦ ⟨fun i hi ↦ (h i hi).le, fun i hi ↦ by linarith [h i hi]⟩⟩
  obtain ⟨_, R_W, _, _, hR_W_int, _, hrec_W⟩ := exists_finset_conv_add_cone_of_isRationalPolyhedron
    hB_W_rat.isRationalPolyhedron_halfspacePolyhedron_zero ⟨0, by simp⟩
  rw [Matrix.recessionCone_halfspacePolyhedron ⟨0, by simp⟩] at hrec_W
  have hR_W_mem (r : ι → ℝ) (hr : r ∈ R_W) : ∀ i ∈ I, (B *ᵥ r) i = 0 :=
    (hB_W_iff r).mp (hrec_W ▸ PointedCone.subset_hull hr)
  have hQ_half : IsRational ((1 / 2 : ℝ) • (Q + Qᵀ)) := by
    have h12 : ((1 / 2 : ℚ) : ℝ) = (1 / 2 : ℝ) := by norm_num
    rw [← h12]; exact (hQ.add hQ.transpose).smul_ratCast (1 / 2)
  let B_FN : Matrix (κ ⊕ I ⊕ R_W ⊕ R_W) ι ℝ := Matrix.of fun idx ↦ match idx with
    | Sum.inl i => B i | Sum.inr (Sum.inl i) => -B i.1
    | Sum.inr (Sum.inr (Sum.inl r)) => ((1 / 2 : ℝ) • (Q + Qᵀ)) *ᵥ r.1
    | Sum.inr (Sum.inr (Sum.inr r)) => -(((1 / 2 : ℝ) • (Q + Qᵀ)) *ᵥ r.1)
  have hB_FN_rat : IsRational B_FN := Matrix.isRational_iff_forall_exists_rat.mpr fun idx j ↦ by
    rcases idx with i | i | r | r
    · exact Matrix.isRational_iff_forall_exists_rat.mp hB i j
    · obtain ⟨q, hq⟩ := Matrix.isRational_iff_forall_exists_rat.mp hB i.1 j
      exact ⟨-q, by simp [B_FN, hq]⟩
    · obtain ⟨S_q, hS_q⟩ := hQ_half; obtain ⟨z_r, hz_r⟩ := hR_W_int r.2
      refine ⟨(S_q *ᵥ fun k ↦ (z_r k : ℚ)) j, ?_⟩
      simp only [B_FN, Matrix.of_apply, hS_q, ← hz_r, Matrix.mulVec, dotProduct, Matrix.map_apply,
        Pi.intCastAddMonoidHom_apply]; push_cast; rfl
    · obtain ⟨S_q, hS_q⟩ := hQ_half; obtain ⟨z_r, hz_r⟩ := hR_W_int r.2
      refine ⟨-((S_q *ᵥ fun k ↦ (z_r k : ℚ)) j), ?_⟩
      simp only [B_FN, Matrix.of_apply, Pi.neg_apply, hS_q, ← hz_r, Matrix.mulVec, dotProduct,
        Matrix.map_apply, Pi.intCastAddMonoidHom_apply]; push_cast; rfl
  have hB_FN_iff (v : ι → ℝ) : v ∈ B_FN.halfspacePolyhedron 0 ↔
      v ∈ B.halfspacePolyhedron 0 ∧ (∀ i ∈ I, (B *ᵥ v) i = 0) ∧
        ∀ r ∈ R_W, (((1 / 2 : ℝ) • (Q + Qᵀ)) *ᵥ r) ⬝ᵥ v = 0 := by
    rw [Matrix.mem_halfspacePolyhedron_iff, Matrix.mem_halfspacePolyhedron_iff,
      Pi.le_def, Pi.le_def]
    simp only [Sum.forall, Subtype.forall, B_FN, Matrix.mulVec, Matrix.of_apply, Pi.zero_apply,
      neg_dotProduct]
    exact ⟨fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h1, fun i hi ↦ le_antisymm (h1 i) (by linarith [h2 i hi]),
      fun r hr ↦ le_antisymm (h3 r hr) (by linarith [h4 r hr])⟩, fun ⟨h1, h2, h3⟩ ↦
      ⟨h1, fun i hi ↦ by linarith [h2 i hi], fun r hr ↦ (h3 r hr).le,
        fun r hr ↦ by linarith [h3 r hr]⟩⟩
  have hd₀_FN : d₀ ∈ B_FN.halfspacePolyhedron 0 := (hB_FN_iff d₀).mpr ⟨hd₀_B,
    fun i hi ↦ (Finset.mem_filter.mp hi).2, fun r hr ↦ by
      rw [dotProduct_comm, dotProduct_symmHalf_comm]
      exact dotProduct_symmHalf_eq_zero_of_active hcopos hd₀_B hd₀_Q fun i hi0 ↦
        hR_W_mem r hr i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi0⟩)⟩
  obtain ⟨_, R_FN, _, _, hR_FN_int, _, hrec_FN⟩ :=
    exists_finset_conv_add_cone_of_isRationalPolyhedron
      hB_FN_rat.isRationalPolyhedron_halfspacePolyhedron_zero ⟨0, by simp⟩
  rw [Matrix.recessionCone_halfspacePolyhedron ⟨0, by simp⟩] at hrec_FN
  have hd₀_hull : d₀ ∈ PointedCone.hull ℝ (R_FN : Set (ι → ℝ)) := by
    rw [← SetLike.mem_coe, ← hrec_FN]; exact hd₀_FN
  obtain ⟨μ, -, hμ⟩ := Submodule.mem_span_finset.mp hd₀_hull
  have hμ_eq : ∑ r ∈ R_FN, (μ r : ℝ) • r = d₀ := by simpa only [← Nonneg.coe_smul] using hμ
  have hex_nz : ∃ z₀ ∈ R_FN, z₀ ≠ 0 := by
    by_contra hzero; push Not at hzero
    exact hd₀_ne (hμ_eq ▸ Finset.sum_eq_zero fun r hr ↦ by rw [hzero r hr, smul_zero])
  obtain ⟨z₀, hz₀_R, hz₀_ne⟩ := hex_nz
  obtain ⟨hz₀_B, hz₀_I, hz₀_orth⟩ :=
    (hB_FN_iff z₀).mp (hrec_FN ▸ PointedCone.subset_hull hz₀_R)
  have hz₀_W : z₀ ∈ PointedCone.hull ℝ (R_W : Set (ι → ℝ)) := by
    rw [← SetLike.mem_coe, ← hrec_W]; exact (hB_W_iff z₀).mpr hz₀_I
  obtain ⟨ν, -, hν⟩ := Submodule.mem_span_finset.mp hz₀_W
  have hν_eq : ∑ r ∈ R_W, (ν r : ℝ) • r = z₀ := by simpa only [← Nonneg.coe_smul] using hν
  refine ⟨z₀, hz₀_B, hR_FN_int hz₀_R, hz₀_ne, ?_⟩
  rw [← dotProduct_symmHalf_self]
  nth_rw 1 [← hν_eq]
  rw [sum_dotProduct]
  exact Finset.sum_eq_zero fun r hr ↦ by
    rw [smul_dotProduct, smul_eq_mul, dotProduct_symmHalf_comm, dotProduct_comm,
      hz₀_orth r hr, mul_zero]

private lemma exists_recession_quad_cone_decomp_int [Finite κ]
    {Q : Matrix ι ι ℝ} {A : Matrix κ ι ℝ} (hQ : IsRational Q) (hA : IsRational A)
    (hcopos : ∀ d ∈ A.halfspacePolyhedron 0, 0 ≤ d ⬝ᵥ (Q *ᵥ d)) :
    ∃ (γ : ℝ) (L : List (Finset (ι → ℝ))), 0 < γ ∧
      (∀ Z ∈ L, (∀ z ∈ Z, z ∈ A.halfspacePolyhedron 0 ∧ z ∈ intPoints ι ∧ z ⬝ᵥ (Q *ᵥ z) = 0) ∧
        (∀ z₁ ∈ Z, ∀ z₂ ∈ Z, z₁ ⬝ᵥ (((1 / 2 : ℝ) • (Q + Qᵀ)) *ᵥ z₂) = 0)) ∧
      ∀ d ∈ A.halfspacePolyhedron 0,
        ∃ Z ∈ L, ∃ p ∈ A.halfspacePolyhedron 0, ∃ β : (ι → ℝ) → ℝ,
          γ * ‖p‖ ^ 2 ≤ p ⬝ᵥ (Q *ᵥ p) ∧ (∀ z ∈ Z, 0 ≤ β z) ∧
          d = p + ∑ z ∈ Z, β z • z := by
  classical
  obtain ⟨k, ⟨eκ⟩⟩ := Finite.exists_equiv_fin κ
  let A' : Matrix (Fin k) ι ℝ := A.submatrix eκ.symm id
  have hA'_rat : IsRational A' := hA.submatrix eκ.symm id
  have hA'_eq : A'.halfspacePolyhedron 0 = A.halfspacePolyhedron 0 := by
    ext d; simp only [Matrix.mem_halfspacePolyhedron_iff, Pi.le_def, Pi.zero_apply, A',
      Matrix.mulVec, dotProduct, Matrix.submatrix_apply, id_eq]
    exact ⟨fun h i ↦ by simpa using h (eκ i), fun h i ↦ h (eκ.symm i)⟩
  obtain ⟨γ, L, hγ, hL_good, hL_decomp⟩ :=
    exists_cone_decomp_of_step (Q := Q) (VecAdm := fun v ↦ v ∈ intPoints ι)
      (fun B ↦ IsRational B)
      (fun B v hB hv ↦ Matrix.isRational_iff_forall_exists_rat.mpr fun idx j ↦ by
        rcases idx with i | b
        · exact Matrix.isRational_iff_forall_exists_rat.mp hB i j
        · obtain ⟨z, hz⟩ := mem_intPoints_iff.mp hv j
          cases b with
          | true => exact ⟨(z : ℚ), by simp [hz]⟩
          | false => exact ⟨-(z : ℚ), by simp [hz]⟩)
      (fun B i hB ↦ Matrix.isRational_iff_forall_exists_rat.mpr fun idx j ↦ by
        rcases idx with j₀ | ⟨⟩
        · exact Matrix.isRational_iff_forall_exists_rat.mp hB j₀ j
        · obtain ⟨q, hq⟩ := Matrix.isRational_iff_forall_exists_rat.mp hB i j
          exact ⟨-q, by simp [hq]⟩)
      (fun B hB hcop hex ↦ exists_int_zero_ray_of_isRational hQ hB hcop hex)
      (fun _ hv ↦ neg_mem_intPoints hv)
      (Module.finrank ℝ (Submodule.span ℝ (A'.halfspacePolyhedron 0))) A' hA'_rat le_rfl
      (fun d hd ↦ hcopos d (Matrix.mem_halfspacePolyhedron_iff.mp (hA'_eq ▸ hd)))
  refine ⟨γ, L, hγ, fun Z hZ ↦ ⟨fun z hz ↦ ?_, (hL_good Z hZ).2⟩, fun d hd ↦ ?_⟩
  · have h := (hL_good Z hZ).1 z hz; exact ⟨hA'_eq ▸ h.1, h.2⟩
  · obtain ⟨Z, hZ, p, hp, β, hpQ, hβ, heq⟩ := hL_decomp d (hA'_eq.symm ▸ hd)
    exact ⟨Z, hZ, p, hA'_eq ▸ hp, β, hpQ, hβ, heq⟩

private noncomputable def maxPieceNormSum (L : List (Finset (ι → ℝ))) : ℝ :=
  L.foldr (fun Z acc ↦ max (∑ z ∈ Z, ‖z‖) acc) 0

private lemma maxPieceNormSum_nonneg (L : List (Finset (ι → ℝ))) : 0 ≤ maxPieceNormSum L := by
  dsimp [maxPieceNormSum]; induction L with
  | nil => exact le_rfl
  | cons _ _ ih => exact ih.trans (le_max_right _ _)

private lemma sum_norm_le_maxPieceNormSum {L : List (Finset (ι → ℝ))} {Z : Finset (ι → ℝ)}
    (hZ : Z ∈ L) : ∑ z ∈ Z, ‖z‖ ≤ maxPieceNormSum L := by
  dsimp [maxPieceNormSum]; induction L with
  | nil => exact (List.not_mem_nil hZ).elim
  | cons _ _ ih =>
    rcases List.mem_cons.mp hZ with rfl | hl
    · exact le_max_left _ _
    · exact (ih hl).trans (le_max_right _ _)

private lemma exists_fract_add_natCast_ray_sum {Q : Matrix ι ι ℝ} {A : Matrix κ ι ℝ}
    {Z : Finset (ι → ℝ)} (hZ_mem : ∀ z ∈ Z, z ∈ A.halfspacePolyhedron 0 ∧ z ⬝ᵥ (Q *ᵥ z) = 0)
    {β : (ι → ℝ) → ℝ} (hβ_nn : ∀ z ∈ Z, 0 ≤ β z) :
    ∃ (fVec : ι → ℝ) (mZ : (ι → ℝ) → ℕ),
      fVec ∈ A.halfspacePolyhedron 0 ∧ ‖fVec‖ ≤ ∑ z ∈ Z, ‖z‖ ∧
      ∑ z ∈ Z, β z • z = fVec + ∑ z ∈ Z, (mZ z : ℝ) • z := by
  let mZ : (ι → ℝ) → ℕ := fun z ↦ ⌊β z⌋.toNat
  refine ⟨∑ z ∈ Z, Int.fract (β z) • z, mZ, fun i ↦ ?_, ?_, ?_⟩
  · simp only [Matrix.mulVec_sum, Matrix.mulVec_smul, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, Pi.zero_apply]
    exact Finset.sum_nonpos fun z hz ↦
      mul_nonpos_of_nonneg_of_nonpos (Int.fract_nonneg _) ((hZ_mem z hz).1 i)
  · calc ‖∑ z ∈ Z, Int.fract (β z) • z‖ ≤ ∑ z ∈ Z, ‖Int.fract (β z) • z‖ := norm_sum_le _ _
      _ ≤ ∑ z ∈ Z, 1 * ‖z‖ := Finset.sum_le_sum fun z _ ↦ by
          rw [norm_smul, Real.norm_of_nonneg (Int.fract_nonneg _)]
          exact mul_le_mul_of_nonneg_right (Int.fract_lt_one _).le (norm_nonneg _)
      _ = ∑ z ∈ Z, ‖z‖ := by simp
  · rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun z hz ↦ ?_
    have hm_cast : ((mZ z : ℕ) : ℝ) = (⌊β z⌋ : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg (Int.floor_nonneg.mpr (hβ_nn z hz))
    rw [← add_smul, hm_cast]; congr 1; linarith [Int.floor_add_fract (β z)]

private lemma quad_sum_eq_zero_of_orth (Q : Matrix ι ι ℝ) (Z : Finset (ι → ℝ))
    (w : (ι → ℝ) → ℝ)
    (hZ : ∀ z₁ ∈ Z, ∀ z₂ ∈ Z, z₁ ⬝ᵥ (((1 / 2 : ℝ) • (Q + Qᵀ)) *ᵥ z₂) = 0) :
    (∑ z ∈ Z, w z • z) ⬝ᵥ (Q *ᵥ (∑ z ∈ Z, w z • z)) = 0 := by
  rw [← dotProduct_symmHalf_self, mulVec_sum, sum_dotProduct]
  refine Finset.sum_eq_zero fun z₁ hz₁ ↦ ?_; rw [dotProduct_sum]
  refine Finset.sum_eq_zero fun z₂ hz₂ ↦ ?_
  rw [mulVec_smul, smul_dotProduct, dotProduct_smul, hZ z₁ hz₁ z₂ hz₂]; simp

private lemma abs_apply_le_norm (x : ι → ℝ) (j : ι) : |x j| ≤ ‖x‖ := by
  simpa [Real.norm_eq_abs] using norm_le_pi_norm x j

private lemma exists_norm_le_of_obj_add_le (Q : Matrix ι ι ℝ) {γ Rc Rq : ℝ}
    (hγ : 0 < γ) (hRc : 0 ≤ Rc) (hRq : 0 ≤ Rq) (Ra : ℝ) :
    ∃ R ≥ 0, ∀ (c q p : ι → ℝ), ‖c‖ ≤ Rc → ‖q‖ ≤ Rq → γ * ‖p‖ ^ 2 ≤ p ⬝ᵥ (Q *ᵥ p) →
      mixedIntQuadObj Q c (q + p) ≤ Ra → ‖q + p‖ ≤ R := by
  let CQ : ℝ := ∑ i : ι, ∑ j : ι, |Q i j|
  let CS : ℝ := ∑ i : ι, ∑ j : ι, |(Q + Qᵀ) i j|
  let B₀ : ℝ := CQ * Rq ^ 2 + (Fintype.card ι : ℝ) * Rc * Rq
  let B₁ : ℝ := (Fintype.card ι : ℝ) * (CS * Rq + Rc)
  let K : ℝ := max 0 ((Ra + B₀ + B₁ ^ 2 / (2 * γ)) / (γ / 2))
  refine ⟨Rq + Real.sqrt K, add_nonneg hRq (Real.sqrt_nonneg K), fun c q p hc hq hpQ hle ↦ ?_⟩
  have hq_c (j : ι) : |q j| ≤ Rq := (abs_apply_le_norm q j).trans hq
  have hc_c (j : ι) : |c j| ≤ Rc := (abs_apply_le_norm c j).trans hc
  have hq_quad : |q ⬝ᵥ (Q *ᵥ q)| ≤ CQ * Rq ^ 2 := by
    simp only [dotProduct, mulVec]
    calc |∑ i : ι, q i * ∑ j : ι, Q i j * q j|
        ≤ ∑ i : ι, |q i * ∑ j : ι, Q i j * q j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : ι, Rq * ((∑ j : ι, |Q i j|) * Rq) := Finset.sum_le_sum fun i _ ↦ by
          rw [abs_mul]; refine mul_le_mul (hq_c i) ?_ (abs_nonneg _) hRq
          calc |∑ j : ι, Q i j * q j| ≤ ∑ j : ι, |Q i j * q j| := Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ j : ι, |Q i j| * Rq := Finset.sum_le_sum fun j _ ↦ by
                rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hq_c j) (abs_nonneg _)
            _ = (∑ j : ι, |Q i j|) * Rq := (Finset.sum_mul _ _ Rq).symm
      _ = CQ * Rq ^ 2 := by
          dsimp only [CQ]; simp_rw [← mul_assoc, mul_comm Rq _, mul_assoc, ← sq, ← Finset.sum_mul]
  have hq_lin : |c ⬝ᵥ q| ≤ (Fintype.card ι : ℝ) * Rc * Rq := by
    simp only [dotProduct]
    calc |∑ i : ι, c i * q i| ≤ ∑ i : ι, |c i * q i| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : ι, Rc * Rq := Finset.sum_le_sum fun i _ ↦ by
          rw [abs_mul]; exact mul_le_mul (hc_c i) (hq_c i) (abs_nonneg _) hRc
      _ = (Fintype.card ι : ℝ) * Rc * Rq := by simp [mul_assoc]
  have hgrad_norm : ‖mixedIntQuadGradVec Q c q‖ ≤ CS * Rq + Rc := by
    refine (pi_norm_le_iff_of_nonneg (add_nonneg (mul_nonneg
      (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) hRq) hRc)).mpr
      fun i ↦ ?_
    rw [mixedIntQuadGradVec_apply, Real.norm_eq_abs]
    have hrow : |((Q + Qᵀ) *ᵥ q) i| ≤ (∑ j : ι, |(Q + Qᵀ) i j|) * Rq := by
      simp only [mulVec, dotProduct]
      calc |∑ j : ι, (Q + Qᵀ) i j * q j|
          ≤ ∑ j : ι, |(Q + Qᵀ) i j * q j| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ j : ι, |(Q + Qᵀ) i j| * Rq := Finset.sum_le_sum fun j _ ↦ by
            rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hq_c j) (abs_nonneg _)
        _ = (∑ j : ι, |(Q + Qᵀ) i j|) * Rq := (Finset.sum_mul _ _ Rq).symm
    have hall : ∑ j : ι, |(Q + Qᵀ) i j| ≤ CS :=
      Finset.single_le_sum (f := fun i' : ι ↦ ∑ j : ι, |(Q + Qᵀ) i' j|)
        (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i)
    exact ((abs_add_le _ _).trans (add_le_add hrow (hc_c i))).trans
      (add_le_add_left (mul_le_mul_of_nonneg_right hall hRq) _)
  have hcs : |mixedIntQuadGradVec Q c q ⬝ᵥ p| ≤ B₁ * ‖p‖ := by
    have h1 : |mixedIntQuadGradVec Q c q ⬝ᵥ p| ≤
        (Fintype.card ι : ℝ) * ‖mixedIntQuadGradVec Q c q‖ * ‖p‖ := by
      simp only [dotProduct]
      calc |∑ i : ι, mixedIntQuadGradVec Q c q i * p i|
          ≤ ∑ i : ι, |mixedIntQuadGradVec Q c q i * p i| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _i : ι, ‖mixedIntQuadGradVec Q c q‖ * ‖p‖ := Finset.sum_le_sum fun i _ ↦ by
            rw [abs_mul]; exact mul_le_mul (abs_apply_le_norm _ i) (abs_apply_le_norm p i)
              (abs_nonneg _) (norm_nonneg _)
        _ = (Fintype.card ι : ℝ) * ‖mixedIntQuadGradVec Q c q‖ * ‖p‖ := by simp [mul_assoc]
    exact h1.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hgrad_norm (Nat.cast_nonneg _)) (norm_nonneg _))
  have hlow : -B₀ + (γ * ‖p‖ ^ 2 - B₁ * ‖p‖) ≤ mixedIntQuadObj Q c (q + p) := by
    rw [mixedIntQuadObj_add_eq_gradVec, mixedIntQuadObj_def]
    linarith [neg_abs_le (q ⬝ᵥ (Q *ᵥ q)), neg_abs_le (c ⬝ᵥ q),
      neg_abs_le (mixedIntQuadGradVec Q c q ⬝ᵥ p)]
  have hcomp : (γ / 2) * ‖p‖ ^ 2 - B₁ ^ 2 / (2 * γ) ≤ γ * ‖p‖ ^ 2 - B₁ * ‖p‖ := by
    have hsq : 0 ≤ (γ * ‖p‖ - B₁) ^ 2 / (2 * γ) := div_nonneg (sq_nonneg _) (by positivity)
    have hid : (γ * ‖p‖ ^ 2 - B₁ * ‖p‖) - ((γ / 2) * ‖p‖ ^ 2 - B₁ ^ 2 / (2 * γ)) =
        (γ * ‖p‖ - B₁) ^ 2 / (2 * γ) := by field_simp [hγ.ne']; ring
    linarith
  have hp_sq_le : ‖p‖ ^ 2 ≤ K := ((le_div_iff₀' (half_pos hγ)).mpr (by linarith)).trans
    (le_max_right _ _)
  have hp_le : ‖p‖ ≤ Real.sqrt K := by
    rw [← Real.sqrt_sq (norm_nonneg p)]; exact Real.sqrt_le_sqrt hp_sq_le
  exact (norm_add_le q p).trans (add_le_add hq hp_le)

private lemma exists_bounded_add_int_zero_ray_sum_of_isRational [Fintype κ]
    {Q : Matrix ι ι ℝ} {A : Matrix κ ι ℝ} (hQ : IsRational Q) (hA : IsRational A)
    (hcopos : ∀ d ∈ A.halfspacePolyhedron 0, 0 ≤ d ⬝ᵥ (Q *ᵥ d)) (S : Set ι) :
    ∃ L : List (Finset (ι → ℝ)),
      (∀ Z ∈ L, (∀ z ∈ Z, z ∈ mixedIntFeasibleSet A S 0 ∧ z ⬝ᵥ (Q *ᵥ z) = 0) ∧
        (∀ z₁ ∈ Z, ∀ z₂ ∈ Z, z₁ ⬝ᵥ (((1 / 2 : ℝ) • (Q + Qᵀ)) *ᵥ z₂) = 0)) ∧
      ∀ {Rc Rη : ℝ}, 0 ≤ Rc → 0 ≤ Rη → ∀ Ra : ℝ,
        ∃ R ≥ 0, ∀ {c : ι → ℝ} {η : κ → ℝ} {a : ℝ},
          (c, η) ∈ mixedIntQuadDom Q A S → ‖c‖ ≤ Rc → ‖η‖ ≤ Rη → a ≤ Ra →
          ∀ x ∈ mixedIntQuadSublevel Q A S c η a,
            ∃ Z ∈ L, ∃ y ∈ mixedIntFeasibleSet A S η, ∃ mZ : (ι → ℝ) → ℕ,
              ‖y‖ ≤ R ∧ mixedIntQuadObj Q c y ≤ mixedIntQuadObj Q c x ∧
              x = y + ∑ z ∈ Z, (mZ z : ℝ) • z := by
  obtain ⟨γ, L, hγ_pos, hL_good, hL_decomp⟩ :=
    exists_recession_quad_cone_decomp_int hQ hA hcopos
  obtain ⟨C, hC_pos, hC_decomp⟩ := exists_bounded_add_recession_halfspacePolyhedron A
  refine ⟨L, fun Z hZ ↦ ⟨fun z hz ↦
    ⟨⟨((hL_good Z hZ).1 z hz).1, fun i _ ↦ mem_intPoints_iff.mp ((hL_good Z hZ).1 z hz).2.1 i⟩,
      ((hL_good Z hZ).1 z hz).2.2⟩, (hL_good Z hZ).2⟩, fun {Rc Rη} hRc hRη Ra ↦ ?_⟩
  let Rq : ℝ := C * Rη + maxPieceNormSum L
  obtain ⟨R, hR_nn, hR⟩ := exists_norm_le_of_obj_add_le Q hγ_pos hRc
    (add_nonneg (mul_nonneg hC_pos.le hRη) (maxPieceNormSum_nonneg L)) Ra
  refine ⟨R, hR_nn, fun {c η a} hdom hc hη ha x hx ↦ ?_⟩
  have hx_sub := mem_mixedIntQuadSublevel_iff.mp hx
  obtain ⟨p_poly, hp_poly_feas, d, hd_rec, hx_eq, hp_poly_norm⟩ := hC_decomp η x hx_sub.1.1
  obtain ⟨Z, hZ_L, p_coerc, hp_coerc_rec, β, hp_coerc_Q, hβ_nn, hd_eq⟩ := hL_decomp d hd_rec
  obtain ⟨hZ_mem, hZ_orth⟩ := hL_good Z hZ_L
  obtain ⟨fVec, mZ, hf_rec, hf_norm, hβ_sum⟩ :=
    exists_fract_add_natCast_ray_sum (fun z hz ↦ ⟨(hZ_mem z hz).1, (hZ_mem z hz).2.2⟩) hβ_nn
  set u : ι → ℝ := ∑ z ∈ Z, (mZ z : ℝ) • z
  let q : ι → ℝ := p_poly + fVec
  let y : ι → ℝ := q + p_coerc
  have hx_yu : x = y + u := by rw [hx_eq, hd_eq, hβ_sum]; dsimp [y, q, u]; abel
  have hu_feas : u ∈ mixedIntFeasibleSet A S 0 :=
    sum_natCast_smul_mem_mixedIntFeasibleSet_zero Z mZ fun z hz ↦
      ⟨(hZ_mem z hz).1, fun i _ ↦ mem_intPoints_iff.mp (hZ_mem z hz).2.1 i⟩
  have hu_Q : u ⬝ᵥ (Q *ᵥ u) = 0 := quad_sum_eq_zero_of_orth Q Z (fun z ↦ (mZ z : ℝ)) hZ_orth
  have hy_half : y ∈ A.halfspacePolyhedron η := fun i ↦ by
    have h1 : (A *ᵥ p_poly) i ≤ η i := hp_poly_feas i
    have h2 : (A *ᵥ fVec) i ≤ 0 := hf_rec i
    have h3 : (A *ᵥ p_coerc) i ≤ 0 := hp_coerc_rec i
    simp only [y, q, Matrix.mulVec_add, Pi.add_apply]; linarith
  have hy_int : y ∈ mixedIntPoints S := fun i hi ↦ by
    obtain ⟨zx, hzx⟩ := hx_sub.1.2 i hi
    obtain ⟨zu, hzu⟩ := hu_feas.2 i hi
    refine ⟨zx - zu, ?_⟩
    have hyi : y i = x i - u i := by rw [hx_yu]; simp
    rw [Int.cast_sub, hzx, hzu, hyi]
  have hy_feas : y ∈ mixedIntFeasibleSet A S η := ⟨hy_half, hy_int⟩
  have hy_obj_le : mixedIntQuadObj Q c y ≤ mixedIntQuadObj Q c x := by
    have hexp := mixedIntQuadObj_add_eq_gradVec Q c y u; rw [hu_Q, add_zero] at hexp
    rw [hx_yu, hexp]
    linarith [quadGradVec_dot_nonneg_of_mem_dom hdom hy_feas hu_feas hu_Q]
  have hq_norm : ‖q‖ ≤ Rq := (norm_add_le _ _).trans (add_le_add
    (hp_poly_norm.trans (mul_le_mul_of_nonneg_left hη hC_pos.le))
    (hf_norm.trans (sum_norm_le_maxPieceNormSum hZ_L)))
  exact ⟨Z, hZ_L, y, hy_feas, mZ,
    hR c q p_coerc hc hq_norm hp_coerc_Q (hy_obj_le.trans (hx_sub.2.trans ha)), hy_obj_le, hx_yu⟩

private lemma exists_strictMono_const_of_finite {α : Type*} [Finite α] (f : ℕ → α) :
    ∃ (a : α) (φ : ℕ → ℕ), StrictMono φ ∧ ∀ k, f (φ k) = a := by
  obtain ⟨a, ha⟩ := Finite.exists_infinite_fiber f
  have ha_inf : Set.Infinite (f ⁻¹' {a}) := Set.infinite_coe_iff.mp ha
  have hinf : ∀ n : ℕ, ∃ m > n, f m = a := fun n ↦ by
    by_contra hno; push Not at hno
    exact ha_inf ((Set.finite_Iic n).subset fun m hm ↦ by
      by_contra hgt; exact hno m (not_le.mp hgt) hm)
  choose next hnext_gt hnext_eq using hinf; obtain ⟨m₀, hm₀⟩ := ha_inf.nonempty
  let φ : ℕ → ℕ := Nat.rec m₀ fun _ prev ↦ next prev
  refine ⟨a, φ, strictMono_nat_of_lt_succ fun k ↦ hnext_gt (φ k), fun k ↦ ?_⟩
  cases k with | zero => exact hm₀ | succ k => exact hnext_eq (φ k)

private lemma exists_strictMono_const_on_finset_of_bdd {α : Type*} (Z : Finset α)
    (m : ℕ → α → ℕ) (hbdd : ∀ z ∈ Z, ∃ M : ℕ, ∀ᶠ k in atTop, m k z ≤ M) :
    ∃ (mStar : α → ℕ) (φ : ℕ → ℕ), StrictMono φ ∧ ∀ k, ∀ z ∈ Z, m (φ k) z = mStar z := by
  classical
  choose M hM using fun z : Z ↦ hbdd z.1 z.2
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp (Filter.eventually_all.mpr hM)
  let g : ℕ → (z : Z) → Fin (M z + 1) := fun k z ↦
    ⟨m (k + N₀) z.1, Nat.lt_succ_of_le (hN₀ (k + N₀) (Nat.le_add_left N₀ k) z)⟩
  obtain ⟨cStar, ψ, hψ_mono, hcStar⟩ := exists_strictMono_const_of_finite g
  refine ⟨fun z ↦ if hz : z ∈ Z then (cStar ⟨z, hz⟩).1 else 0, fun k ↦ ψ k + N₀,
    fun a b hab ↦ Nat.add_lt_add_right (hψ_mono hab) N₀, fun k z hz ↦ ?_⟩
  simpa [hz, g] using congrArg Fin.val (congrFun (hcStar k) ⟨z, hz⟩)

private lemma exists_mem_sublevel_dist_lt_of_isRational {Q : Matrix ι ι ℝ} {A : Matrix κ ι ℝ}
    {S : Set ι} {c₀ : ι → ℝ} {η₀ : κ → ℝ} {a₀ : ℝ} (hdom₀ : (c₀, η₀) ∈ mixedIntQuadDom Q A S)
    {Z : Finset (ι → ℝ)}
    (hZ_mem : ∀ z ∈ Z, z ∈ mixedIntFeasibleSet A S 0 ∧ z ⬝ᵥ (Q *ᵥ z) = 0)
    (hZ_orth : ∀ z₁ ∈ Z, ∀ z₂ ∈ Z, z₁ ⬝ᵥ (((1 / 2 : ℝ) • (Q + Qᵀ)) *ᵥ z₂) = 0)
    {ck : ℕ → ι → ℝ} {ηk : ℕ → κ → ℝ} {ak : ℕ → ℝ}
    (hqk_dom : ∀ k, (ck k, ηk k) ∈ mixedIntQuadDom Q A S)
    (hc_lim : Tendsto ck atTop (𝓝 c₀)) (hη_lim : Tendsto ηk atTop (𝓝 η₀))
    (ha_lim : Tendsto ak atTop (𝓝 a₀))
    {yk xk : ℕ → ι → ℝ} {yStar : ι → ℝ}
    (hyk_feas : ∀ k, yk k ∈ mixedIntFeasibleSet A S (ηk k))
    (hy_lim : Tendsto yk atTop (𝓝 yStar))
    {mk : ℕ → (ι → ℝ) → ℕ} (hxk_eq : ∀ k, xk k = yk k + ∑ z ∈ Z, (mk k z : ℝ) • z)
    (hxk_le : ∀ k, mixedIntQuadObj Q (ck k) (xk k) ≤ ak k) {ε : ℝ} (hε : 0 < ε) :
    ∃ (k₀ : ℕ) (w₀ : ι → ℝ), w₀ ∈ mixedIntQuadSublevel Q A S c₀ η₀ a₀ ∧ dist (xk k₀) w₀ < ε := by
  classical
  have hyStar_feas : yStar ∈ mixedIntFeasibleSet A S η₀ := by
    refine ⟨fun i ↦ le_of_tendsto_of_tendsto
      ((continuous_finsetSum _ fun j _ ↦ continuous_const.mul (continuous_apply j))
        |>.continuousAt.tendsto.comp hy_lim)
      ((continuous_apply i).continuousAt.tendsto.comp hη_lim)
      (Eventually.of_forall fun k ↦ (hyk_feas k).1 i),
      (isClosed_mixedIntPoints S).mem_of_tendsto hy_lim
        (Eventually.of_forall fun k ↦ (hyk_feas k).2)⟩
  have hgrad₀_nn : ∀ z ∈ Z, 0 ≤ mixedIntQuadGradVec Q c₀ yStar ⬝ᵥ z := fun z hz ↦
    quadGradVec_dot_nonneg_of_mem_dom hdom₀ hyStar_feas (hZ_mem z hz).1 (hZ_mem z hz).2
  have hobj_y_lim : Tendsto (fun k ↦ mixedIntQuadObj Q (ck k) (yk k)) atTop
      (𝓝 (mixedIntQuadObj Q c₀ yStar)) :=
    (continuous_mixedIntQuadObj_uncurry Q).continuousAt.tendsto.comp (hc_lim.prodMk_nhds hy_lim)
  have hgrad_lim (z : ι → ℝ) : Tendsto (fun k ↦ mixedIntQuadGradVec Q (ck k) (yk k) ⬝ᵥ z) atTop
      (𝓝 (mixedIntQuadGradVec Q c₀ yStar ⬝ᵥ z)) :=
    (continuous_finsetSum _ fun j _ ↦ (continuous_apply j).mul continuous_const)
      |>.continuousAt.tendsto.comp
      ((continuous_mixedIntQuadGradVec_uncurry Q).continuousAt.tendsto.comp
        (hc_lim.prodMk_nhds hy_lim))
  have hadd_obj (c y : ι → ℝ) (mZ : (ι → ℝ) → ℕ) :
      mixedIntQuadObj Q c (y + ∑ z ∈ Z, (mZ z : ℝ) • z) =
        mixedIntQuadObj Q c y + ∑ z ∈ Z, (mZ z : ℝ) * (mixedIntQuadGradVec Q c y ⬝ᵥ z) := by
    rw [mixedIntQuadObj_add_eq_gradVec,
      quad_sum_eq_zero_of_orth Q Z (fun z ↦ (mZ z : ℝ)) hZ_orth, add_zero]
    simp only [dotProduct_sum, dotProduct_smul, smul_eq_mul]
  let mkPos : ℕ → (ι → ℝ) → ℕ :=
    fun k z ↦ if 0 < mixedIntQuadGradVec Q c₀ yStar ⬝ᵥ z then mk k z else 0
  have hbdd_pos : ∀ z ∈ Z, ∃ M : ℕ, ∀ᶠ k in atTop, mkPos k z ≤ M := fun z hzZ ↦ by
    by_cases hδ_pos : 0 < mixedIntQuadGradVec Q c₀ yStar ⬝ᵥ z
    · let δ : ℝ := mixedIntQuadGradVec Q c₀ yStar ⬝ᵥ z
      have hev := ((hgrad_lim z).eventually (lt_mem_nhds (half_lt_self hδ_pos))).and
        ((hobj_y_lim.eventually (lt_mem_nhds (sub_lt_self _ zero_lt_one))).and
          (ha_lim.eventually (gt_mem_nhds (lt_add_one _))))
      obtain ⟨M, hM⟩ := exists_nat_gt ((a₀ - mixedIntQuadObj Q c₀ yStar + 2) / (δ / 2))
      refine ⟨M, hev.mono fun k ⟨h1, h2, h3⟩ ↦ ?_⟩
      have hterm_nn : ∀ z' ∈ Z,
          0 ≤ (mk k z' : ℝ) * (mixedIntQuadGradVec Q (ck k) (yk k) ⬝ᵥ z') := fun z' hz' ↦
        mul_nonneg (Nat.cast_nonneg _)
          (quadGradVec_dot_nonneg_of_mem_dom (hqk_dom k) (hyk_feas k)
            (hZ_mem z' hz').1 (hZ_mem z' hz').2)
      have hsingle : (mk k z : ℝ) * (δ / 2) ≤
          ∑ z' ∈ Z, (mk k z' : ℝ) * (mixedIntQuadGradVec Q (ck k) (yk k) ⬝ᵥ z') :=
        (mul_le_mul_of_nonneg_left h1.le (Nat.cast_nonneg _)).trans
          (Finset.single_le_sum hterm_nn hzZ)
      have hx_le := hxk_le k; rw [hxk_eq k, hadd_obj] at hx_le
      have hmk_le : mk k z ≤ M :=
        (Nat.cast_lt.mp (((le_div_iff₀ (half_pos hδ_pos)).mpr
          (hsingle.trans (by linarith))).trans_lt hM)).le
      simpa only [mkPos, hδ_pos, ↓reduceIte] using hmk_le
    · exact ⟨0, Eventually.of_forall fun k ↦ by simp [mkPos, hδ_pos]⟩
  obtain ⟨mStar, φ, hφ_mono, hm_const⟩ := exists_strictMono_const_on_finset_of_bdd Z mkPos hbdd_pos
  have hpos_le (k : ℕ) : mixedIntQuadObj Q (ck (φ k)) (yk (φ k)) +
      ∑ z ∈ Z, (mStar z : ℝ) * (mixedIntQuadGradVec Q (ck (φ k)) (yk (φ k)) ⬝ᵥ z) ≤ ak (φ k) := by
    have hx_le := hxk_le (φ k); rw [hxk_eq (φ k), hadd_obj] at hx_le
    have hsub : ∑ z ∈ Z, (mStar z : ℝ) * (mixedIntQuadGradVec Q (ck (φ k)) (yk (φ k)) ⬝ᵥ z) ≤
        ∑ z ∈ Z, (mk (φ k) z : ℝ) * (mixedIntQuadGradVec Q (ck (φ k)) (yk (φ k)) ⬝ᵥ z) :=
      Finset.sum_le_sum fun z hzZ ↦ mul_le_mul_of_nonneg_right
        (by rw [← hm_const k z hzZ]; dsimp only [mkPos]; split_ifs <;> simp [Nat.cast_nonneg])
        (quadGradVec_dot_nonneg_of_mem_dom (hqk_dom (φ k)) (hyk_feas (φ k))
          (hZ_mem z hzZ).1 (hZ_mem z hzZ).2)
    linarith
  have hlhs_lim : Tendsto (fun k ↦ mixedIntQuadObj Q (ck (φ k)) (yk (φ k)) +
      ∑ z ∈ Z, (mStar z : ℝ) * (mixedIntQuadGradVec Q (ck (φ k)) (yk (φ k)) ⬝ᵥ z)) atTop
      (𝓝 (mixedIntQuadObj Q c₀ yStar +
        ∑ z ∈ Z, (mStar z : ℝ) * (mixedIntQuadGradVec Q c₀ yStar ⬝ᵥ z))) :=
    (hobj_y_lim.comp hφ_mono.tendsto_atTop).add
      (tendsto_finsetSum _ fun z _ ↦ tendsto_const_nhds.mul
        ((hgrad_lim z).comp hφ_mono.tendsto_atTop))
  have hlim_le_a₀ := le_of_tendsto_of_tendsto hlhs_lim (ha_lim.comp hφ_mono.tendsto_atTop)
    (Eventually.of_forall hpos_le)
  obtain ⟨j, hj_dist⟩ := (Metric.tendsto_nhds.mp (hy_lim.comp hφ_mono.tendsto_atTop) ε hε).exists
  set u₀ : ι → ℝ := ∑ z ∈ Z, (mk (φ j) z : ℝ) • z
  have hu₀_feas : u₀ ∈ mixedIntFeasibleSet A S 0 :=
    sum_natCast_smul_mem_mixedIntFeasibleSet_zero Z (mk (φ j)) fun z hz ↦ (hZ_mem z hz).1
  refine ⟨φ j, yStar + u₀, mem_mixedIntQuadSublevel_iff.mpr
    ⟨add_mem_mixedIntFeasibleSet_zero hyStar_feas hu₀_feas, ?_⟩, ?_⟩
  · have hsum_eq : ∑ z ∈ Z, (mk (φ j) z : ℝ) * (mixedIntQuadGradVec Q c₀ yStar ⬝ᵥ z) =
        ∑ z ∈ Z, (mStar z : ℝ) * (mixedIntQuadGradVec Q c₀ yStar ⬝ᵥ z) :=
      Finset.sum_congr rfl fun z hzZ ↦ by
        by_cases hpos : 0 < mixedIntQuadGradVec Q c₀ yStar ⬝ᵥ z
        · have heq := hm_const j z hzZ; simp only [mkPos, hpos, ↓reduceIte] at heq; rw [heq]
        · rw [le_antisymm (not_lt.mp hpos) (hgrad₀_nn z hzZ), mul_zero, mul_zero]
    rw [show u₀ = ∑ z ∈ Z, (mk (φ j) z : ℝ) • z from rfl, hadd_obj c₀ yStar (mk (φ j)), hsum_eq]
    exact hlim_le_a₀
  · rw [hxk_eq (φ j), show (∑ z ∈ Z, (mk (φ j) z : ℝ) • z) = u₀ from rfl, dist_add_right]
    exact hj_dist

private lemma norm_le_add_one_of_dist_le_one {E : Type*} [SeminormedAddCommGroup E] {x x₀ : E}
    (h : dist x x₀ ≤ 1) : ‖x‖ ≤ ‖x₀‖ + 1 := by
  rw [dist_eq_norm] at h
  have htri := norm_add_le (x - x₀) x₀; rw [sub_add_cancel] at htri; linarith

/-- **Pointwise sublevel multifunction upper semicontinuity under rational `Q` and `A`**
(without symmetry or convexity assumptions on `Q`): at every `q₀ ∈ mixedIntQuadSublevelDom Q A S`,
`q ↦ mixedIntQuadSublevel Q A S q.1 q.2.1 q.2.2` is upper semicontinuous within
`mixedIntQuadSublevelDom Q A S`. -/
theorem isUpperSemicontinuousSetValuedWithinAt_mixedIntQuadSublevel_of_isRational [Fintype κ]
    {Q : Matrix ι ι ℝ} {A : Matrix κ ι ℝ} (hQ : IsRational Q) (hA : IsRational A)
    (S : Set ι) {q₀ : (ι → ℝ) × (κ → ℝ) × ℝ} (hq₀ : q₀ ∈ mixedIntQuadSublevelDom Q A S) :
    Dynamics.IsUpperSemicontinuousSetValuedWithinAt
      (fun q : (ι → ℝ) × (κ → ℝ) × ℝ ↦ mixedIntQuadSublevel Q A S q.1 q.2.1 q.2.2)
      (mixedIntQuadSublevelDom Q A S) q₀ := by
  have hcopos : ∀ d ∈ A.halfspacePolyhedron 0, 0 ≤ d ⬝ᵥ (Q *ᵥ d) :=
    copos_of_mem_dom_of_con_isRational hA hq₀.1
  by_contra hnot; rw [Dynamics.isUpperSemicontinuousSetValuedWithinAt_iff] at hnot
  push Not at hnot; obtain ⟨ε, hε, hbad⟩ := hnot
  have hex_seq : ∀ k : ℕ, ∃ q ∈ mixedIntQuadSublevelDom Q A S,
      dist q q₀ < 1 / ((k : ℝ) + 1) ∧
      ∃ x ∈ mixedIntQuadSublevel Q A S q.1 q.2.1 q.2.2,
        ∀ w ∈ mixedIntQuadSublevel Q A S q₀.1 q₀.2.1 q₀.2.2, ε ≤ dist x w := fun k ↦ by
    obtain ⟨q, hq_dom, hq_dist, hnsub⟩ := hbad (1 / ((k : ℝ) + 1)) (by positivity)
    obtain ⟨x, hx_mem, hx_far⟩ := Set.not_subset.mp hnsub
    rw [Metric.mem_thickening_iff] at hx_far; push Not at hx_far
    exact ⟨q, hq_dom, hq_dist, x, hx_mem, hx_far⟩
  choose qk hqk_dom hqk_dist xk hxk_mem hxk_far using hex_seq
  have hqk_lim : Tendsto qk atTop (𝓝 q₀) :=
    tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ ↦ dist_nonneg)
      (fun k ↦ (hqk_dist k).le) tendsto_one_div_add_atTop_nhds_zero_nat)
  obtain ⟨L, hL_good, hL_ex⟩ := exists_bounded_add_int_zero_ray_sum_of_isRational hQ hA hcopos S
  obtain ⟨R, _, hR⟩ := hL_ex (by positivity : 0 ≤ ‖q₀.1‖ + 1)
    (by positivity : 0 ≤ ‖q₀.2.1‖ + 1) (q₀.2.2 + 1)
  have hdecomp : ∀ k : ℕ, ∃ Z ∈ L, ∃ y ∈ mixedIntFeasibleSet A S (qk k).2.1,
      ∃ mZ : (ι → ℝ) → ℕ, ‖y‖ ≤ R ∧ xk k = y + ∑ z ∈ Z, (mZ z : ℝ) • z := fun k ↦ by
    have hle1 : dist (qk k) q₀ ≤ 1 := (hqk_dist k).le.trans
      (div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) k]) (by positivity))
    have hsnd : dist (qk k).2 q₀.2 ≤ 1 :=
      ((le_max_right _ _).trans_eq Prod.dist_eq.symm).trans hle1
    have hc := norm_le_add_one_of_dist_le_one
      (((le_max_left _ _).trans_eq Prod.dist_eq.symm).trans hle1)
    have hη := norm_le_add_one_of_dist_le_one
      (((le_max_left _ _).trans_eq Prod.dist_eq.symm).trans hsnd)
    have ha : (qk k).2.2 ≤ q₀.2.2 + 1 := by
      have hd : |(qk k).2.2 - q₀.2.2| ≤ 1 := by
        rw [← Real.dist_eq]; exact ((le_max_right _ _).trans_eq Prod.dist_eq.symm).trans hsnd
      linarith [(abs_le.mp hd).2]
    obtain ⟨Z, hZ_L, y, hy_feas, mZ, hy_norm, _, hx_eq⟩ :=
      hR (hqk_dom k).1 hc hη ha (xk k) (hxk_mem k)
    exact ⟨Z, hZ_L, y, hy_feas, mZ, hy_norm, hx_eq⟩
  choose Zk hZk_L yk hyk_feas mk hyk_norm hxk_eq using hdecomp
  have : Finite {Z // Z ∈ L} := List.finite_toSet L
  obtain ⟨⟨Z, hZ_L⟩, φ₁, hφ₁_mono, hφ₁_Z⟩ :=
    exists_strictMono_const_of_finite (fun k ↦ (⟨Zk k, hZk_L k⟩ : {Z // Z ∈ L}))
  obtain ⟨hZ_mem, hZ_orth⟩ := hL_good Z hZ_L
  obtain ⟨yStar, _, φ₂, hφ₂_mono, hy_lim⟩ :=
    (isCompact_closedBall (0 : ι → ℝ) R).tendsto_subseq fun k ↦ by
      rw [mem_closedBall_zero_iff]; exact hyk_norm (φ₁ k)
  let ψ : ℕ → ℕ := fun k ↦ φ₁ (φ₂ k)
  have hZ_eq (k : ℕ) : Zk (ψ k) = Z := congrArg Subtype.val (hφ₁_Z (φ₂ k))
  have hqψ_lim : Tendsto (fun k ↦ qk (ψ k)) atTop (𝓝 q₀) :=
    hqk_lim.comp (hφ₁_mono.comp hφ₂_mono).tendsto_atTop
  obtain ⟨k₀, w₀, hw₀_mem, hdist_lt⟩ :=
    exists_mem_sublevel_dist_lt_of_isRational hq₀.1 hZ_mem hZ_orth
      (ck := fun k ↦ (qk (ψ k)).1) (ηk := fun k ↦ (qk (ψ k)).2.1) (ak := fun k ↦ (qk (ψ k)).2.2)
      (fun k ↦ (hqk_dom (ψ k)).1)
      (continuous_fst.continuousAt.tendsto.comp hqψ_lim)
      ((continuous_fst.comp continuous_snd).continuousAt.tendsto.comp hqψ_lim)
      ((continuous_snd.comp continuous_snd).continuousAt.tendsto.comp hqψ_lim)
      (fun k ↦ hyk_feas (ψ k)) hy_lim (mk := fun k ↦ mk (ψ k))
      (fun k ↦ by simpa only [hZ_eq k] using hxk_eq (ψ k))
      (fun k ↦ (hxk_mem (ψ k)).2) hε
  exact (not_le_of_gt hdist_lt) (hxk_far (ψ k₀) w₀ hw₀_mem)

/-- **Domain-wide sublevel multifunction upper semicontinuity under rational `Q` and `A`**
(without symmetry or convexity assumptions on `Q`). -/
theorem isUpperSemicontinuousSetValuedOn_mixedIntQuadSublevel_of_isRational [Fintype κ]
    {Q : Matrix ι ι ℝ} {A : Matrix κ ι ℝ} (hQ : IsRational Q) (hA : IsRational A)
    (S : Set ι) :
    Dynamics.IsUpperSemicontinuousSetValuedOn
      (fun q : (ι → ℝ) × (κ → ℝ) × ℝ ↦ mixedIntQuadSublevel Q A S q.1 q.2.1 q.2.2)
      (mixedIntQuadSublevelDom Q A S) :=
  fun _ hq₀ ↦ isUpperSemicontinuousSetValuedWithinAt_mixedIntQuadSublevel_of_isRational hQ hA S hq₀

/-- **Sequential open-thickening sublevel upper semicontinuity under rational `Q` and `A`**:
for any sequence `qSeq t ∈ mixedIntQuadSublevelDom Q A S` converging to `q₀` in the domain and
any `ε > 0`, eventually `N(c_t, η_t, a_t) ⊆ Metric.thickening ε N(c₀, η₀, a₀)`. -/
theorem eventually_mixedIntQuadSublevel_subset_thickening_of_isRational [Finite κ]
    {Q : Matrix ι ι ℝ} {A : Matrix κ ι ℝ} (hQ : IsRational Q) (hA : IsRational A)
    {S : Set ι} {qSeq : ℕ → (ι → ℝ) × (κ → ℝ) × ℝ} {q₀ : (ι → ℝ) × (κ → ℝ) × ℝ}
    (hseq : ∀ t : ℕ, qSeq t ∈ mixedIntQuadSublevelDom Q A S)
    (hq₀ : q₀ ∈ mixedIntQuadSublevelDom Q A S)
    (hlim : Tendsto qSeq atTop (𝓝 q₀)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t in atTop,
      mixedIntQuadSublevel Q A S (qSeq t).1 (qSeq t).2.1 (qSeq t).2.2 ⊆
        Metric.thickening ε (mixedIntQuadSublevel Q A S q₀.1 q₀.2.1 q₀.2.2) := by
  cases nonempty_fintype κ
  obtain ⟨δ, hδ, hsub⟩ :=
    isUpperSemicontinuousSetValuedWithinAt_mixedIntQuadSublevel_of_isRational hQ hA S hq₀ ε hε
  obtain ⟨T, hT⟩ := Metric.tendsto_atTop.mp hlim δ hδ
  exact Filter.eventually_atTop.mpr ⟨T, fun t ht ↦ hsub (qSeq t) (hseq t) (hT t ht)⟩

/-- **Sequential Minkowski closed-ball sublevel upper semicontinuity under rational `Q` and `A`**:
for any sequence `qSeq t ∈ mixedIntQuadSublevelDom Q A S` converging to `q₀` in the domain and
any `ε > 0`, eventually `N(c_t, η_t, a_t) ⊆ N(c₀, η₀, a₀) + Metric.closedBall 0 ε`. -/
theorem eventually_mixedIntQuadSublevel_subset_add_closedBall_of_isRational [Finite κ]
    {Q : Matrix ι ι ℝ} {A : Matrix κ ι ℝ} (hQ : IsRational Q) (hA : IsRational A)
    {S : Set ι} {qSeq : ℕ → (ι → ℝ) × (κ → ℝ) × ℝ} {q₀ : (ι → ℝ) × (κ → ℝ) × ℝ}
    (hseq : ∀ t : ℕ, qSeq t ∈ mixedIntQuadSublevelDom Q A S)
    (hq₀ : q₀ ∈ mixedIntQuadSublevelDom Q A S)
    (hlim : Tendsto qSeq atTop (𝓝 q₀)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t in atTop,
      mixedIntQuadSublevel Q A S (qSeq t).1 (qSeq t).2.1 (qSeq t).2.2 ⊆
        mixedIntQuadSublevel Q A S q₀.1 q₀.2.1 q₀.2.2 + Metric.closedBall 0 ε := by
  cases nonempty_fintype κ
  obtain ⟨δ, hδ, hsub⟩ :=
    (Dynamics.isUpperSemicontinuousSetValuedWithinAt_iff_add_closedBall.mp
      (isUpperSemicontinuousSetValuedWithinAt_mixedIntQuadSublevel_of_isRational hQ hA S hq₀))
      ε hε
  obtain ⟨T, hT⟩ := Metric.tendsto_atTop.mp hlim δ hδ
  exact Filter.eventually_atTop.mpr ⟨T, fun t ht ↦ hsub (qSeq t) (hseq t) (hT t ht).le⟩

end RationalSublevelUSC

/-! ### Coercive, Bounded-Recession, MILP (`Q = 0`), and `ε`-Optimal Composition Stability -/

section CoerciveBoundedRecessionAndComposition

variable {ι κ : Type*} [Fintype ι]

private lemma norm_le_of_coercive_sublevel {Q : Matrix ι ι ℝ} {μ Rc : ℝ} (hμ : 0 < μ)
    (hcoerc : ∀ y : ι → ℝ, μ * ‖y‖ ^ 2 ≤ y ⬝ᵥ (Q *ᵥ y)) (hRc : 0 ≤ Rc) (Ra : ℝ) :
    ∃ R ≥ 0, ∀ (c y : ι → ℝ), ‖c‖ ≤ Rc → mixedIntQuadObj Q c y ≤ Ra → ‖y‖ ≤ R := by
  let B : ℝ := (Fintype.card ι : ℝ) * Rc
  let R : ℝ := Real.sqrt (max 0 ((Ra + B ^ 2 / (2 * μ)) / (μ / 2)))
  refine ⟨R, Real.sqrt_nonneg _, fun c y hc hle ↦ ?_⟩
  have hlin : |c ⬝ᵥ y| ≤ B * ‖y‖ := by
    simp only [dotProduct]
    calc |∑ i : ι, c i * y i| ≤ ∑ i : ι, |c i * y i| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : ι, Rc * ‖y‖ := Finset.sum_le_sum fun i _ ↦ by
          rw [abs_mul]
          exact mul_le_mul ((abs_apply_le_norm c i).trans hc) (abs_apply_le_norm y i)
            (abs_nonneg _) hRc
      _ = B * ‖y‖ := by simp [B, mul_assoc]
  have hquad := hcoerc y
  have hlow : μ * ‖y‖ ^ 2 - B * ‖y‖ ≤ mixedIntQuadObj Q c y := by
    rw [mixedIntQuadObj_def]; linarith [neg_abs_le (c ⬝ᵥ y)]
  have hcomp : (μ / 2) * ‖y‖ ^ 2 - B ^ 2 / (2 * μ) ≤ μ * ‖y‖ ^ 2 - B * ‖y‖ := by
    have hsq : 0 ≤ (μ * ‖y‖ - B) ^ 2 / (2 * μ) := div_nonneg (sq_nonneg _) (by positivity)
    have hid : (μ * ‖y‖ ^ 2 - B * ‖y‖) - ((μ / 2) * ‖y‖ ^ 2 - B ^ 2 / (2 * μ)) =
        (μ * ‖y‖ - B) ^ 2 / (2 * μ) := by field_simp [hμ.ne']; ring
    linarith
  have hsq_le : ‖y‖ ^ 2 ≤ max 0 ((Ra + B ^ 2 / (2 * μ)) / (μ / 2)) :=
    ((le_div_iff₀' (half_pos hμ)).mpr (by linarith)).trans (le_max_right _ _)
  rw [← Real.sqrt_sq (norm_nonneg y)]
  exact Real.sqrt_le_sqrt hsq_le

/-- **Compactness of sublevel sets under quadratic coercivity** (for arbitrary real `Q`, `A`, and
`S`, without rationality or symmetry). -/
theorem isCompact_mixedIntQuadSublevel_of_coercive {Q : Matrix ι ι ℝ}
    (hcoerc : ∃ μ > 0, ∀ y : ι → ℝ, μ * ‖y‖ ^ 2 ≤ y ⬝ᵥ (Q *ᵥ y))
    (A : Matrix κ ι ℝ) (S : Set ι) (c : ι → ℝ) (η : κ → ℝ) (a : ℝ) :
    IsCompact (mixedIntQuadSublevel Q A S c η a) := by
  obtain ⟨μ, hμ, hQ⟩ := hcoerc
  obtain ⟨R, _, hR⟩ := norm_le_of_coercive_sublevel hμ hQ (norm_nonneg c) a
  exact (isCompact_closedBall (0 : ι → ℝ) R).of_isClosed_subset
    (isClosed_mixedIntQuadSublevel Q A S c η a) fun y hy ↦ by
      rw [Metric.mem_closedBall, dist_zero_right]; exact hR c y le_rfl hy.2

/-- **Local boundedness of the sublevel multifunction under quadratic coercivity** (without
rationality of `Q` or `A`). -/
theorem isLocallyBoundedSetValuedOn_mixedIntQuadSublevel_of_coercive
    {Q : Matrix ι ι ℝ} (hcoerc : ∃ μ > 0, ∀ y : ι → ℝ, μ * ‖y‖ ^ 2 ≤ y ⬝ᵥ (Q *ᵥ y))
    (A : Matrix κ ι ℝ) (S : Set ι) :
    Dynamics.IsLocallyBoundedSetValuedOn
      (fun q : (ι → ℝ) × (κ → ℝ) × ℝ ↦ mixedIntQuadSublevel Q A S q.1 q.2.1 q.2.2)
      Set.univ := by
  obtain ⟨μ, hμ, hQ⟩ := hcoerc
  intro q₀ _
  rw [Dynamics.isLocallyBoundedSetValuedWithinAt_iff_norm]
  obtain ⟨R, _, hR⟩ := norm_le_of_coercive_sublevel hμ hQ (by positivity : 0 ≤ ‖q₀.1‖ + 1)
    (q₀.2.2 + 1)
  refine ⟨Metric.ball q₀.1 1 ×ˢ ((Set.univ : Set (κ → ℝ)) ×ˢ Metric.ball q₀.2.2 1),
    (Metric.isOpen_ball.prod (isOpen_univ.prod Metric.isOpen_ball)).mem_nhds
      ⟨Metric.mem_ball_self zero_lt_one, Set.mem_univ _, Metric.mem_ball_self zero_lt_one⟩,
    R, fun q hq y hy ↦ ?_⟩
  have hc : ‖q.1‖ ≤ ‖q₀.1‖ + 1 :=
    norm_le_add_one_of_dist_le_one (Metric.mem_ball.mp hq.1.1).le
  have ha : q.2.2 ≤ q₀.2.2 + 1 := by
    have hd : |q.2.2 - q₀.2.2| ≤ 1 := by
      rw [← Real.dist_eq]; exact (Metric.mem_ball.mp hq.1.2.2).le
    linarith [(abs_le.mp hd).2]
  exact hR q.1 y hc (hy.2.trans ha)

/-- **Pointwise sublevel upper semicontinuity under quadratic coercivity** at every parameter
`q₀` (without rationality of `Q` or `A`). -/
theorem isUpperSemicontinuousSetValuedAt_mixedIntQuadSublevel_of_coercive [Fintype κ]
    {Q : Matrix ι ι ℝ} (hcoerc : ∃ μ > 0, ∀ y : ι → ℝ, μ * ‖y‖ ^ 2 ≤ y ⬝ᵥ (Q *ᵥ y))
    (A : Matrix κ ι ℝ) (S : Set ι) (q₀ : (ι → ℝ) × (κ → ℝ) × ℝ) :
    Dynamics.IsUpperSemicontinuousSetValuedAt
      (fun q : (ι → ℝ) × (κ → ℝ) × ℝ ↦ mixedIntQuadSublevel Q A S q.1 q.2.1 q.2.2)
      q₀ :=
  Dynamics.isUpperSemicontinuousSetValuedWithinAt_univ_iff.mp
    ((isOuterSemicontinuousOn_mixedIntQuadSublevel Q A S q₀
      (Set.mem_univ _)).isUpperSemicontinuousSetValuedWithinAt
      (isLocallyBoundedSetValuedOn_mixedIntQuadSublevel_of_coercive hcoerc A S q₀ (Set.mem_univ _)))

/-- **Domain-wide sublevel upper semicontinuity under quadratic coercivity** on
`mixedIntQuadSublevelDom Q A S` (without rationality of `Q` or `A`). -/
theorem isUpperSemicontinuousSetValuedOn_mixedIntQuadSublevel_of_coercive [Fintype κ]
    {Q : Matrix ι ι ℝ} (hcoerc : ∃ μ > 0, ∀ y : ι → ℝ, μ * ‖y‖ ^ 2 ≤ y ⬝ᵥ (Q *ᵥ y))
    (A : Matrix κ ι ℝ) (S : Set ι) :
    Dynamics.IsUpperSemicontinuousSetValuedOn
      (fun q : (ι → ℝ) × (κ → ℝ) × ℝ ↦ mixedIntQuadSublevel Q A S q.1 q.2.1 q.2.2)
      (mixedIntQuadSublevelDom Q A S) :=
  fun q₀ _ ↦ (Dynamics.isUpperSemicontinuousSetValuedWithinAt_univ_iff.mpr
    (isUpperSemicontinuousSetValuedAt_mixedIntQuadSublevel_of_coercive hcoerc A S q₀)).mono
    (Set.subset_univ _)

/-- **Compactness of feasible sets under bounded mixed-integer recession and rational `A`**:
if `IsRational A` and `mixedIntFeasibleSet A S 0 ⊆ {0}`, then `mixedIntFeasibleSet A S η` is
compact for every `η`. -/
theorem isCompact_mixedIntFeasibleSet_of_recession_subset_zero [Finite κ]
    {A : Matrix κ ι ℝ} (hA : IsRational A) {S : Set ι}
    (hrec : mixedIntFeasibleSet A S 0 ⊆ {0}) (η : κ → ℝ) :
    IsCompact (mixedIntFeasibleSet A S η) := by
  cases nonempty_fintype κ
  obtain ⟨C₀, C₁, _, _, hdecomp⟩ := exists_bounded_add_zero_of_isRational hA S
  refine (isCompact_closedBall (0 : ι → ℝ) (C₀ + C₁ * ‖η‖)).of_isClosed_subset
    (isClosed_mixedIntFeasibleSet A S η) fun y hy ↦ ?_
  obtain ⟨k, _, d, hd, rfl, hk_norm⟩ := hdecomp η y hy
  have hd0 : d = 0 := hrec hd
  rw [hd0, add_zero, Metric.mem_closedBall, dist_zero_right]
  exact hk_norm

/-- **Compactness of sublevel sets under bounded mixed-integer recession and rational `A`** (for
arbitrary real `Q`). -/
theorem isCompact_mixedIntQuadSublevel_of_recession_subset_zero [Finite κ]
    (Q : Matrix ι ι ℝ) {A : Matrix κ ι ℝ} (hA : IsRational A) {S : Set ι}
    (hrec : mixedIntFeasibleSet A S 0 ⊆ {0}) (c : ι → ℝ) (η : κ → ℝ) (a : ℝ) :
    IsCompact (mixedIntQuadSublevel Q A S c η a) :=
  (isCompact_mixedIntFeasibleSet_of_recession_subset_zero hA hrec η).of_isClosed_subset
    (isClosed_mixedIntQuadSublevel Q A S c η a) (mixedIntQuadSublevel_subset_feasible Q A S c η a)

/-- **Local boundedness of the sublevel multifunction under bounded mixed-integer recession and
rational `A`** (for arbitrary real `Q`). -/
theorem isLocallyBoundedSetValuedOn_mixedIntQuadSublevel_of_recession_subset_zero [Finite κ]
    (Q : Matrix ι ι ℝ) {A : Matrix κ ι ℝ} (hA : IsRational A) {S : Set ι}
    (hrec : mixedIntFeasibleSet A S 0 ⊆ {0}) :
    Dynamics.IsLocallyBoundedSetValuedOn
      (fun q : (ι → ℝ) × (κ → ℝ) × ℝ ↦ mixedIntQuadSublevel Q A S q.1 q.2.1 q.2.2)
      Set.univ := by
  cases nonempty_fintype κ
  obtain ⟨C₀, C₁, _, hC₁_nn, hdecomp⟩ := exists_bounded_add_zero_of_isRational hA S
  intro q₀ _
  rw [Dynamics.isLocallyBoundedSetValuedWithinAt_iff_norm]
  refine ⟨Metric.ball q₀ 1, Metric.ball_mem_nhds q₀ zero_lt_one, C₀ + C₁ * (‖q₀.2.1‖ + 1),
    fun q hq y hy ↦ ?_⟩
  have hdist : dist q q₀ ≤ 1 := (Metric.mem_ball.mp hq.1).le
  have hsnd : dist q.2 q₀.2 ≤ 1 := ((le_max_right _ _).trans_eq Prod.dist_eq.symm).trans hdist
  have hη : ‖q.2.1‖ ≤ ‖q₀.2.1‖ + 1 :=
    norm_le_add_one_of_dist_le_one (((le_max_left _ _).trans_eq Prod.dist_eq.symm).trans hsnd)
  obtain ⟨k, _, d, hd, rfl, hk_norm⟩ := hdecomp q.2.1 y hy.1
  have hd0 : d = 0 := hrec hd
  rw [hd0, add_zero]
  exact hk_norm.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hη hC₁_nn))

/-- **Pointwise sublevel upper semicontinuity under bounded mixed-integer recession and rational
`A`** at every parameter `q₀` (for arbitrary real `Q`). -/
theorem isUpperSemicontinuousSetValuedAt_mixedIntQuadSublevel_of_recession_subset_zero [Fintype κ]
    (Q : Matrix ι ι ℝ) {A : Matrix κ ι ℝ} (hA : IsRational A) {S : Set ι}
    (hrec : mixedIntFeasibleSet A S 0 ⊆ {0}) (q₀ : (ι → ℝ) × (κ → ℝ) × ℝ) :
    Dynamics.IsUpperSemicontinuousSetValuedAt
      (fun q : (ι → ℝ) × (κ → ℝ) × ℝ ↦ mixedIntQuadSublevel Q A S q.1 q.2.1 q.2.2)
      q₀ :=
  Dynamics.isUpperSemicontinuousSetValuedWithinAt_univ_iff.mp
    ((isOuterSemicontinuousOn_mixedIntQuadSublevel Q A S q₀
      (Set.mem_univ _)).isUpperSemicontinuousSetValuedWithinAt
      (isLocallyBoundedSetValuedOn_mixedIntQuadSublevel_of_recession_subset_zero Q hA hrec q₀
        (Set.mem_univ _)))

/-- **Domain-wide sublevel upper semicontinuity under bounded mixed-integer recession and rational
`A`** on `mixedIntQuadSublevelDom Q A S` (for arbitrary real `Q`). -/
theorem isUpperSemicontinuousSetValuedOn_mixedIntQuadSublevel_of_recession_subset_zero [Fintype κ]
    (Q : Matrix ι ι ℝ) {A : Matrix κ ι ℝ} (hA : IsRational A) {S : Set ι}
    (hrec : mixedIntFeasibleSet A S 0 ⊆ {0}) :
    Dynamics.IsUpperSemicontinuousSetValuedOn
      (fun q : (ι → ℝ) × (κ → ℝ) × ℝ ↦ mixedIntQuadSublevel Q A S q.1 q.2.1 q.2.2)
      (mixedIntQuadSublevelDom Q A S) :=
  fun q₀ _ ↦ (Dynamics.isUpperSemicontinuousSetValuedWithinAt_univ_iff.mpr
    (isUpperSemicontinuousSetValuedAt_mixedIntQuadSublevel_of_recession_subset_zero Q hA hrec
      q₀)).mono (Set.subset_univ _)

/-- **MILP (`Q = 0`) sublevel upper semicontinuity under rational `A`**. -/
theorem isUpperSemicontinuousSetValuedOn_mixedIntQuadSublevel_zero [Fintype κ]
    {A : Matrix κ ι ℝ} (hA : IsRational A) (S : Set ι) :
    Dynamics.IsUpperSemicontinuousSetValuedOn
      (fun q : (ι → ℝ) × (κ → ℝ) × ℝ ↦ mixedIntQuadSublevel 0 A S q.1 q.2.1 q.2.2)
      (mixedIntQuadSublevelDom 0 A S) :=
  isUpperSemicontinuousSetValuedOn_mixedIntQuadSublevel_of_isRational Matrix.isRational_zero hA S

/-- **Generic `ε`-optimal solution-set upper semicontinuity composition bridge**: if `EStar ⊆
mixedIntQuadDom Q A S`, `mixedIntQuadVal Q A S` is continuous on `EStar`, `(c, η, V(c, η) + ε) ∈
mixedIntQuadSublevelDom Q A S` for every `(c, η) ∈ EStar` and `ε ≥ 0`, and `mixedIntQuadSublevel`
is upper semicontinuous on `mixedIntQuadSublevelDom Q A S`, then `mixedIntQuadEpsOptSet` is upper
semicontinuous on `EStar ×ˢ Set.Ici 0`. -/
theorem isUpperSemicontinuousSetValuedOn_mixedIntQuadEpsOptSet_of_continuousOn_val [Fintype κ]
    {Q : Matrix ι ι ℝ} {A : Matrix κ ι ℝ} {S : Set ι}
    {EStar : Set ((ι → ℝ) × (κ → ℝ))}
    (hsub : EStar ⊆ mixedIntQuadDom Q A S)
    (hcont : ContinuousOn (fun p : (ι → ℝ) × (κ → ℝ) ↦ mixedIntQuadVal Q A S p.1 p.2) EStar)
    (hmem : ∀ p ∈ EStar, ∀ ε : ℝ, 0 ≤ ε →
      (p.1, p.2, mixedIntQuadVal Q A S p.1 p.2 + ε) ∈ mixedIntQuadSublevelDom Q A S)
    (husc : Dynamics.IsUpperSemicontinuousSetValuedOn
      (fun q : (ι → ℝ) × (κ → ℝ) × ℝ ↦ mixedIntQuadSublevel Q A S q.1 q.2.1 q.2.2)
      (mixedIntQuadSublevelDom Q A S)) :
    Dynamics.IsUpperSemicontinuousSetValuedOn
      (fun w : ((ι → ℝ) × (κ → ℝ)) × ℝ ↦ mixedIntQuadEpsOptSet Q A S w.1.1 w.1.2 w.2)
      (EStar ×ˢ Set.Ici 0) := by
  let g : ((ι → ℝ) × (κ → ℝ)) × ℝ → (ι → ℝ) × (κ → ℝ) × ℝ :=
    fun w ↦ (w.1.1, w.1.2, mixedIntQuadVal Q A S w.1.1 w.1.2 + w.2)
  have hmaps : Set.MapsTo g (EStar ×ˢ Set.Ici 0) (mixedIntQuadSublevelDom Q A S) :=
    fun w hw ↦ hmem w.1 hw.1 w.2 (Set.mem_Ici.mp hw.2)
  intro w₀ hw₀
  have hval_cont : ContinuousWithinAt
      (fun w : ((ι → ℝ) × (κ → ℝ)) × ℝ ↦ mixedIntQuadVal Q A S w.1.1 w.1.2)
      (EStar ×ˢ Set.Ici 0) w₀ :=
    (hcont w₀.1 hw₀.1).comp continuous_fst.continuousWithinAt fun _ hw ↦ hw.1
  have hg_cont : ContinuousWithinAt g (EStar ×ˢ Set.Ici 0) w₀ :=
    (continuous_fst.comp continuous_fst).continuousWithinAt.prodMk
      ((continuous_snd.comp continuous_fst).continuousWithinAt.prodMk
        (hval_cont.add continuous_snd.continuousWithinAt))
  have hsub_usc := (husc (g w₀) (hmaps hw₀)).comp_continuousWithinAt hg_cont hmaps
  intro ν hν
  obtain ⟨δ, hδ, hM⟩ := hsub_usc ν hν
  refine ⟨δ, hδ, fun w hw hdist ↦ ?_⟩
  change mixedIntQuadEpsOptSet Q A S w.1.1 w.1.2 w.2 ⊆
    Metric.thickening ν (mixedIntQuadEpsOptSet Q A S w₀.1.1 w₀.1.2 w₀.2)
  rw [mixedIntQuadEpsOptSet_eq_sublevel (hsub hw.1) w.2,
    mixedIntQuadEpsOptSet_eq_sublevel (hsub hw₀.1) w₀.2]
  exact hM w hw hdist

end CoerciveBoundedRecessionAndComposition

/-! ### Irrational `Q` Sharpness Counterexample and Non-Vacuity Witnesses (`Fin 2`) -/

section CounterexamplesAndWitnesses

/-- **Counterexample to sublevel upper semicontinuity without rationality of `Q`**: for rational
`A = -1`, `S = Set.univ`, and symmetric positive semidefinite irrational `Q` with quadratic form
`y ⬝ᵥ (Q *ᵥ y) = (y 0 - √2 * y 1) ^ 2`, the sequence `qSeq t = (0, 0, 1 / (t + 1))` in
`mixedIntQuadSublevelDom Q A Set.univ` converges to `q₀ = (0, 0, 0)` (where `N(0, 0, 0) = {0}`),
yet Pell approximations `(p_t, q_t) ∈ N(0, 0, 1 / (t + 1))` stay at distance `≥ 1 > 1 / 2` from
`N(0, 0, 0)` for all `t`. -/
theorem not_eventually_mixedIntQuadSublevel_subset_thickening_irrational_fin_two :
    ∃ (Q A : Matrix (Fin 2) (Fin 2) ℝ)
      (qSeq : ℕ → (Fin 2 → ℝ) × (Fin 2 → ℝ) × ℝ)
      (q₀ : (Fin 2 → ℝ) × (Fin 2 → ℝ) × ℝ),
      Q.PosSemidef ∧ IsRational A ∧ ¬ IsRational Q ∧
      (∀ t : ℕ, qSeq t ∈ mixedIntQuadSublevelDom Q A Set.univ) ∧
      q₀ ∈ mixedIntQuadSublevelDom Q A Set.univ ∧
      Tendsto qSeq atTop (𝓝 q₀) ∧
      ¬ ∀ᶠ t in atTop,
        mixedIntQuadSublevel Q A Set.univ (qSeq t).1 (qSeq t).2.1 (qSeq t).2.2 ⊆
          Metric.thickening (1 / 2) (mixedIntQuadSublevel Q A Set.univ q₀.1 q₀.2.1 q₀.2.2) := by
  let Q : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j : Fin 2 ↦
    if i = 0 ∧ j = 0 then 1 else if i = 1 ∧ j = 1 then 2 else -Real.sqrt 2
  let A : Matrix (Fin 2) (Fin 2) ℝ := -1
  let q₀ : (Fin 2 → ℝ) × (Fin 2 → ℝ) × ℝ := (0, 0, 0)
  let qSeq : ℕ → (Fin 2 → ℝ) × (Fin 2 → ℝ) × ℝ := fun t ↦ (0, 0, 1 / ((t : ℝ) + 1))
  have hQ_eval (y : Fin 2 → ℝ) : mixedIntQuadObj Q 0 y = (y 0 - Real.sqrt 2 * y 1) ^ 2 := by
    have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    simp only [mixedIntQuadObj_zero_lin, dotProduct, mulVec, Fin.sum_univ_two, Q, Matrix.of_apply]
    norm_num; ring_nf; rw [hsq2]; ring
  have hQ_psd : Q.PosSemidef :=
    Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
      (by ext i j; fin_cases i <;> fin_cases j <;> simp [Q])
      fun y ↦ by rw [star_trivial, ← mixedIntQuadObj_zero_lin, hQ_eval y]; exact sq_nonneg _
  have hnQ : ¬ IsRational Q := fun hQ ↦ by
    obtain ⟨q, hq⟩ := Matrix.isRational_iff_forall_exists_rat.mp hQ 0 1
    have hq' : (-Real.sqrt 2 : ℝ) = (q : ℝ) := by simpa [Q] using hq
    exact irrational_sqrt_two ⟨-q, by push_cast; linarith⟩
  have h0_dom : ((0 : Fin 2 → ℝ), (0 : Fin 2 → ℝ)) ∈ mixedIntQuadDom Q A Set.univ :=
    ⟨zero_mem_mixedIntFeasibleDom A Set.univ, 0, fun _ ⟨y, _, hy⟩ ↦
      hy ▸ by rw [hQ_eval y]; positivity⟩
  have h0_sub : (0 : Fin 2 → ℝ) ∈ mixedIntQuadSublevel Q A Set.univ 0 0 0 :=
    mem_mixedIntQuadSublevel_iff.mpr ⟨zero_mem_mixedIntFeasibleSet_zero A Set.univ,
      by rw [hQ_eval 0]; simp⟩
  have hq₀_mem : q₀ ∈ mixedIntQuadSublevelDom Q A Set.univ := ⟨h0_dom, ⟨0, h0_sub⟩⟩
  have hqSeq_mem : ∀ t : ℕ, qSeq t ∈ mixedIntQuadSublevelDom Q A Set.univ := fun t ↦
    ⟨h0_dom, ⟨0, mixedIntQuadSublevel_mono_level (by dsimp [qSeq]; positivity) h0_sub⟩⟩
  have hq_lim : Tendsto qSeq atTop (𝓝 q₀) :=
    tendsto_const_nhds.prodMk_nhds
      (tendsto_const_nhds.prodMk_nhds tendsto_one_div_add_atTop_nhds_zero_nat)
  let pell : ℕ → ℕ × ℕ := fun k ↦ Nat.rec (1, 1) (fun _ pq ↦ (pq.1 + 2 * pq.2, pq.1 + pq.2)) k
  have hpell : ∀ k : ℕ, 1 ≤ (pell k).1 ∧ k + 1 ≤ (pell k).2 ∧
      (((pell k).1 : ℝ) ^ 2 - 2 * ((pell k).2 : ℝ) ^ 2) ^ 2 = 1 := fun k ↦ by
    induction k with
    | zero => refine ⟨le_rfl, le_rfl, by norm_num [pell]⟩
    | succ k ih =>
      obtain ⟨h1, h2, h3⟩ := ih
      change 1 ≤ (pell k).1 + 2 * (pell k).2 ∧ k + 1 + 1 ≤ (pell k).1 + (pell k).2 ∧ _
      refine ⟨by omega, by omega, ?_⟩
      dsimp only [pell]; push_cast; linear_combination h3
  refine ⟨Q, A, qSeq, q₀, hQ_psd, Matrix.isRational_one.neg, hnQ, hqSeq_mem, hq₀_mem,
    hq_lim, fun hev ↦ ?_⟩
  obtain ⟨t, ht⟩ := Filter.eventually_atTop.mp hev; have hsub := ht t le_rfl
  let p : ℝ := (pell t).1; let q : ℝ := (pell t).2
  let yPell : Fin 2 → ℝ := fun i ↦ if i = 0 then p else q
  obtain ⟨hp1, hq_ge, hunit⟩ := hpell t
  have hq_ge1 : (1 : ℝ) ≤ q := by dsimp [q]; exact_mod_cast (Nat.le_add_left 1 t).trans hq_ge
  have hyPell_feas : yPell ∈ mixedIntFeasibleSet A Set.univ 0 := by
    refine mem_mixedIntFeasibleSet_iff.mpr ⟨fun i ↦ ?_, fun j _ ↦ ?_⟩
    · have hp_ge1 : (1 : ℝ) ≤ p := by dsimp [p]; exact_mod_cast hp1
      fin_cases i <;> simp [yPell, A, neg_mulVec] <;> linarith
    · fin_cases j
      · exact ⟨(pell t).1, by simp [yPell, p]⟩
      · exact ⟨(pell t).2, by simp [yPell, q]⟩
  have hyPell_sub : yPell ∈ mixedIntQuadSublevel Q A Set.univ 0 0 (1 / ((t : ℝ) + 1)) := by
    refine mem_mixedIntQuadSublevel_iff.mpr ⟨hyPell_feas, ?_⟩
    rw [hQ_eval yPell]; have hp_nn : 0 ≤ p := by positivity
    have hsum_ge : (t : ℝ) + 1 ≤ p + Real.sqrt 2 * q := by
      have hq_r : (t : ℝ) + 1 ≤ q := by dsimp [q]; exact_mod_cast hq_ge
      have hsqrt_ge : (1 : ℝ) ≤ Real.sqrt 2 := by
        rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
      nlinarith
    have hsum_pos : 0 < p + Real.sqrt 2 * q := by positivity
    have hprod_sq : (p - Real.sqrt 2 * q) ^ 2 * (p + Real.sqrt 2 * q) ^ 2 = 1 := by
      rw [show (p - Real.sqrt 2 * q) ^ 2 * (p + Real.sqrt 2 * q) ^ 2 =
        (p ^ 2 - Real.sqrt 2 ^ 2 * q ^ 2) ^ 2 by ring, Real.sq_sqrt (by norm_num)]
      exact hunit
    have hdiff_eq : (p - Real.sqrt 2 * q) ^ 2 = 1 / (p + Real.sqrt 2 * q) ^ 2 :=
      (eq_div_iff (sq_pos_of_pos hsum_pos).ne').mpr hprod_sq
    have htk : (t : ℝ) + 1 ≤ (p + Real.sqrt 2 * q) ^ 2 := by nlinarith
    rw [show yPell 0 = p by simp [yPell], show yPell 1 = q by simp [yPell], hdiff_eq]
    exact one_div_le_one_div_of_le (by positivity) htk
  obtain ⟨w₀, hw₀_sub, hdist_lt⟩ := Metric.mem_thickening_iff.mp (hsub hyPell_sub)
  obtain ⟨hw₀_feas, hw₀_le0⟩ := mem_mixedIntQuadSublevel_iff.mp hw₀_sub
  dsimp only [q₀] at hw₀_le0; rw [hQ_eval w₀] at hw₀_le0
  have hdiff0 : w₀ 0 - Real.sqrt 2 * w₀ 1 = 0 :=
    sq_eq_zero_iff.mp (le_antisymm hw₀_le0 (sq_nonneg _))
  have hw₀_1_zero : w₀ 1 = 0 := by
    by_contra hw1_ne
    obtain ⟨z₀, hz₀⟩ := hw₀_feas.2 0 (Set.mem_univ 0)
    obtain ⟨z₁, hz₁⟩ := hw₀_feas.2 1 (Set.mem_univ 1)
    have hz₁_ne : (z₁ : ℝ) ≠ 0 := by rwa [hz₁]
    exact irrational_sqrt_two ⟨(z₀ : ℚ) / (z₁ : ℚ), by
      push_cast; rw [div_eq_iff hz₁_ne, hz₀, hz₁]; linarith⟩
  have hcoord1 : |yPell 1 - w₀ 1| ≤ dist yPell w₀ :=
    dist_eq_norm yPell w₀ ▸ abs_apply_le_norm (yPell - w₀) 1
  rw [show yPell 1 = q by simp [yPell], hw₀_1_zero, sub_zero,
    abs_of_nonneg (by linarith)] at hcoord1
  linarith

/-- **Refutation of sublevel upper semicontinuity on `mixedIntQuadSublevelDom` when `Q` is
irrational**, even when `Q.PosSemidef` and `IsRational A` on `Fin 2`. -/
theorem exists_con_isRational_not_isUpperSemicontinuousSetValuedOn_sublevel_fin_two :
    ∃ (Q A : Matrix (Fin 2) (Fin 2) ℝ),
      Q.PosSemidef ∧ IsRational A ∧ ¬ IsRational Q ∧
      ¬ Dynamics.IsUpperSemicontinuousSetValuedOn
        (fun q : (Fin 2 → ℝ) × (Fin 2 → ℝ) × ℝ ↦
          mixedIntQuadSublevel Q A Set.univ q.1 q.2.1 q.2.2)
        (mixedIntQuadSublevelDom Q A Set.univ) := by
  obtain ⟨Q, A, qSeq, q₀, hpsd, hA, hnQ, hseq_mem, hq₀_mem, hlim, hfail⟩ :=
    not_eventually_mixedIntQuadSublevel_subset_thickening_irrational_fin_two
  refine ⟨Q, A, hpsd, hA, hnQ, fun husc ↦ hfail ?_⟩
  obtain ⟨δ, hδ, hsub⟩ := husc q₀ hq₀_mem (1 / 2) (by norm_num)
  obtain ⟨T, hT⟩ := Metric.tendsto_atTop.mp hlim δ hδ
  exact Filter.eventually_atTop.mpr ⟨T, fun t ht ↦ hsub (qSeq t) (hseq_mem t) (hT t ht)⟩

/-- `[Nontrivial]` `Fin 2` positive witness for coercive sublevel upper semicontinuity with
**irrational** `Q` and **irrational** `A`. -/
theorem exists_coercive_irrational_sublevel_usc_fin_two :
    ∃ (Q A : Matrix (Fin 2) (Fin 2) ℝ),
      Nontrivial (Fin 2 → ℝ) ∧ ¬ IsRational Q ∧ ¬ IsRational A ∧
      (∃ μ > 0, ∀ y : Fin 2 → ℝ, μ * ‖y‖ ^ 2 ≤ y ⬝ᵥ (Q *ᵥ y)) ∧
      Dynamics.IsUpperSemicontinuousSetValuedOn
        (fun q : (Fin 2 → ℝ) × (Fin 2 → ℝ) × ℝ ↦
          mixedIntQuadSublevel Q A Set.univ q.1 q.2.1 q.2.2)
        (mixedIntQuadSublevelDom Q A Set.univ) := by
  let Q : Matrix (Fin 2) (Fin 2) ℝ := Real.sqrt 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ)
  let A : Matrix (Fin 2) (Fin 2) ℝ := Real.sqrt 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ)
  have hsqrt_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr zero_lt_two
  have hnrat : ¬ IsRational Q := fun hQ ↦ by
    obtain ⟨q, hq⟩ := Matrix.isRational_iff_forall_exists_rat.mp hQ 0 0
    exact irrational_sqrt_two ⟨q, by simpa [Q] using hq.symm⟩
  have hcoerc : ∃ μ > 0, ∀ y : Fin 2 → ℝ, μ * ‖y‖ ^ 2 ≤ y ⬝ᵥ (Q *ᵥ y) := by
    refine ⟨Real.sqrt 2, hsqrt_pos, fun y ↦ ?_⟩
    rw [show y ⬝ᵥ (Q *ᵥ y) = Real.sqrt 2 * (y 0 ^ 2 + y 1 ^ 2) by
      simp [Q, smul_mulVec, one_mulVec, dotProduct, Fin.sum_univ_two, sq]; ring]
    refine mul_le_mul_of_nonneg_left ?_ hsqrt_pos.le
    have hnorm_le : ‖y‖ ≤ Real.sqrt (y 0 ^ 2 + y 1 ^ 2) :=
      (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr fun i ↦ by
        rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
        fin_cases i <;>
          exact Real.sqrt_le_sqrt (by dsimp; linarith [sq_nonneg (y 0), sq_nonneg (y 1)])
    calc ‖y‖ ^ 2 ≤ Real.sqrt (y 0 ^ 2 + y 1 ^ 2) ^ 2 :=
          sq_le_sq' (by linarith [norm_nonneg y, Real.sqrt_nonneg (y 0 ^ 2 + y 1 ^ 2)]) hnorm_le
      _ = y 0 ^ 2 + y 1 ^ 2 := Real.sq_sqrt (by positivity)
  exact ⟨Q, A, inferInstance, hnrat, hnrat, hcoerc,
    isUpperSemicontinuousSetValuedOn_mixedIntQuadSublevel_of_coercive hcoerc A Set.univ⟩

/-- `[Nontrivial]` `Fin 2` positive witness for bounded-recession sublevel upper semicontinuity
with **rational** `A`, `mixedIntFeasibleSet A Set.univ 0 ⊆ {0}`, and **indefinite irrational**
`Q`. -/
theorem exists_recession_subset_zero_irrational_sublevel_usc_fin_two :
    ∃ (Q : Matrix (Fin 2) (Fin 2) ℝ) (A : Matrix (Fin 4) (Fin 2) ℝ),
      Nontrivial (Fin 2 → ℝ) ∧ ¬ IsRational Q ∧ IsRational A ∧
      ¬ Q.PosSemidef ∧ mixedIntFeasibleSet A Set.univ 0 ⊆ {0} ∧
      Dynamics.IsUpperSemicontinuousSetValuedOn
        (fun q : (Fin 2 → ℝ) × (Fin 4 → ℝ) × ℝ ↦
          mixedIntQuadSublevel Q A Set.univ q.1 q.2.1 q.2.2)
        (mixedIntQuadSublevelDom Q A Set.univ) := by
  let Q : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j : Fin 2 ↦
    if i = 0 ∧ j = 0 then Real.sqrt 2 else if i = 1 ∧ j = 1 then -Real.sqrt 2 else 0
  let A : Matrix (Fin 4) (Fin 2) ℝ := Matrix.of fun i j ↦
    if i = 0 ∧ j = 0 then 1 else if i = 1 ∧ j = 0 then -1
    else if i = 2 ∧ j = 1 then 1 else if i = 3 ∧ j = 1 then -1 else 0
  have hnQ : ¬ IsRational Q := fun hQ ↦ by
    obtain ⟨q, hq⟩ := Matrix.isRational_iff_forall_exists_rat.mp hQ 0 0
    exact irrational_sqrt_two ⟨q, by simpa [Q] using hq.symm⟩
  have hA : IsRational A := Matrix.isRational_iff_forall_exists_rat.mpr fun i j ↦
    ⟨if i = 0 ∧ j = 0 then 1 else if i = 1 ∧ j = 0 then -1
     else if i = 2 ∧ j = 1 then 1 else if i = 3 ∧ j = 1 then -1 else 0,
     by dsimp [A]; split_ifs <;> norm_num⟩
  have hnpsd : ¬ Q.PosSemidef := fun hpsd ↦ by
    have h1 := hpsd.dotProduct_mulVec_nonneg (fun i : Fin 2 ↦ if i = 0 then (0 : ℝ) else 1)
    simp [Q, mulVec, dotProduct, Fin.sum_univ_two] at h1
    linarith [Real.sqrt_pos.mpr zero_lt_two]
  have hrec : mixedIntFeasibleSet A Set.univ 0 ⊆ {0} := fun d hd ↦ by
    have h0 := hd.1 0; have h1 := hd.1 1; have h2 := hd.1 2; have h3 := hd.1 3
    simp [A, mulVec, dotProduct] at h0 h1 h2 h3
    ext j; fin_cases j <;> simp <;> linarith
  exact ⟨Q, A, inferInstance, hnQ, hA, hnpsd, hrec,
    isUpperSemicontinuousSetValuedOn_mixedIntQuadSublevel_of_recession_subset_zero Q hA hrec⟩

end CounterexamplesAndWitnesses

end PaperLib.Optimization
