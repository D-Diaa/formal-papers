module

public import PaperLib.Dynamics.IteratedFunctionSystem.HutchinsonMoranOSC.HutchinsonMoranDimension
public import Mathlib.Analysis.Real.Sqrt

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Classical Self-Similar Fractals under the Open Set Condition and Overlapping Sharpness

Explicit `Dynamics.ContractionIFS` constructions, Open Set Condition proofs, exact Hausdorff measure
positivity/finiteness, and Hausdorff/box dimensions for the middle-$\alpha$ Cantor sets, the
equilateral Sierpiński gasket, and the von Koch curve, together with an overlapping negative
sharpness witness where $\dim_{\mathrm{H}}(K) < s$ and OSC fails. All proofs use standard Lean
axioms only.

## Main declarations

- `Dynamics.middleAlphaCantorIFS`, `Dynamics.middleAlphaCantorIFS_dimension`,
  `Dynamics.middleThirdCantorIFS_dimension`
- `Dynamics.sierpinskiGasketIFS`, `Dynamics.sierpinskiGasketIFS_dimension`
- `Dynamics.vonKochCurveIFS`, `Dynamics.vonKochCurveIFS_dimension`
- `Dynamics.overlapContractionIFS`, `Dynamics.similarityDim_overlapContractionIFS`,
  `Dynamics.dimH_attractor_overlapContractionIFS_lt_similarityDim`,
  `Dynamics.not_satisfiesOSC_overlapContractionIFS`
-/

public section

namespace Dynamics

open Set Metric MeasureTheory ENNReal
open scoped NNReal ENNReal

/-! ### Classical Instantiations and Sharpness Witnesses -/

section ClassicalWitnesses

private lemma toLp_fin2_zero (a b : ℝ) : (WithLp.toLp 2 ![a, b]) 0 = a := rfl

private lemma toLp_fin2_one (a b : ℝ) : (WithLp.toLp 2 ![a, b]) 1 = b := rfl

private lemma lipschitzWith_smul_add {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {r : ℝ≥0} (f : V → V) (b : V) (hf : f = fun x ↦ (r : ℝ) • x + b) : LipschitzWith r f := by
  subst hf; refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_; change dist _ _ ≤ (r : ℝ) * dist x y
  simp [dist_eq_norm, ← smul_sub, norm_smul, Real.norm_of_nonneg r.coe_nonneg]

private lemma isContractingSimilarity_smul_add {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (b : V) :
    Dynamics.IsContractingSimilarity r (fun x ↦ r • x + b) :=
  ⟨hr0, hr1, fun x y ↦ by simp [dist_eq_norm, ← smul_sub, norm_smul, Real.norm_of_nonneg hr0.le]⟩

private lemma euclideanFin2_norm_sq (x : EuclideanSpace ℝ (Fin 2)) :
    ‖x‖ ^ 2 = (x 0) ^ 2 + (x 1) ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
    Fin.sum_univ_two]; simp only [Real.norm_eq_abs, sq_abs]

private lemma euclideanFin2_dist_eq_of_sq_eq {c : ℝ} (hc : 0 ≤ c)
    {x y u v : EuclideanSpace ℝ (Fin 2)}
    (hsq : (u 0 - v 0) ^ 2 + (u 1 - v 1) ^ 2 = c ^ 2 * ((x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2)) :
    dist u v = c * dist x y := by
  have h1 : dist u v ^ 2 = (c * dist x y) ^ 2 := by
    rw [dist_eq_norm, dist_eq_norm, euclideanFin2_norm_sq, mul_pow, euclideanFin2_norm_sq]
    simpa only [PiLp.sub_apply] using hsq
  nlinarith [sq_nonneg (dist u v - c * dist x y), dist_nonneg (x := u) (y := v),
    mul_nonneg hc (dist_nonneg (x := x) (y := y))]

private lemma fin2_bounded_of_box {U : Set (EuclideanSpace ℝ (Fin 2))}
    (h : ∀ x ∈ U, 0 < x 0 ∧ x 0 < 1 ∧ 0 < x 1 ∧ x 1 < 1) : Bornology.IsBounded U :=
  (Metric.isBounded_iff_subset_closedBall 0).mpr ⟨2, fun x hx ↦ by
    obtain ⟨h0, h1, h2, h3⟩ := h x hx; rw [Metric.mem_closedBall, dist_zero_right]
    have hnsq : ‖x‖ ^ 2 ≤ 2 ^ 2 := by rw [euclideanFin2_norm_sq]; nlinarith
    nlinarith [norm_nonneg x]⟩

/-! #### 1. Middle-$\alpha$ Cantor Set on $\mathbb{R}^1$ -/

/-- Middle-$\alpha$ Cantor IFS on $\mathbb{R}^1$ ($\alpha \in (0, 1)$) with ratio $(1-\alpha)/2$. -/
noncomputable def middleAlphaCantorIFS (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1) :
    ContractionIFS (Fin 2) (EuclideanSpace ℝ (Fin 1)) where
  map i x := ((1 - α) / 2 : ℝ) • x +
    if i = 0 then 0 else EuclideanSpace.single (0 : Fin 1) ((1 + α) / 2 : ℝ)
  ratio _ := ⟨(1 - α) / 2, by linarith⟩
  ratio_lt_one _ := by change ((1 - α) / 2 : ℝ) < 1; linarith
  lipschitzWith i := lipschitzWith_smul_add _ _ rfl

/-- Branch map evaluation for `middleAlphaCantorIFS`. -/
@[simp] theorem middleAlphaCantorIFS_map (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1) (i : Fin 2)
    (x : EuclideanSpace ℝ (Fin 1)) :
    (middleAlphaCantorIFS α hα0 hα1).map i x = ((1 - α) / 2 : ℝ) • x +
      if i = 0 then 0 else EuclideanSpace.single (0 : Fin 1) ((1 + α) / 2 : ℝ) := by rfl

/-- Branch contraction ratio for `middleAlphaCantorIFS`. -/
@[simp] theorem middleAlphaCantorIFS_ratio (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1) (i : Fin 2) :
    ((middleAlphaCantorIFS α hα0 hα1).ratio i : ℝ) = (1 - α) / 2 := by rfl

/-- Every branch of `middleAlphaCantorIFS` is a contracting similarity of ratio $(1 - \alpha)/2$. -/
theorem isSimilarityIFS_middleAlphaCantorIFS (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1) :
    IsSimilarityIFS (middleAlphaCantorIFS α hα0 hα1) :=
  isSimilarityIFS_iff.mpr fun _ ↦ by
    rw [middleAlphaCantorIFS_ratio]
    exact isContractingSimilarity_smul_add (by linarith) (by linarith) _

/-- `middleAlphaCantorIFS` satisfies the Open Set Condition via the open unit interval $(0, 1)$. -/
theorem satisfiesOSC_middleAlphaCantorIFS (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1) :
    Dynamics.SatisfiesOSC (middleAlphaCantorIFS α hα0 hα1).map := by
  let U : Set (EuclideanSpace ℝ (Fin 1)) := {x | 0 < x 0 ∧ x 0 < 1}
  have hc := PiLp.continuous_apply (p := 2) (fun _ : Fin 1 ↦ ℝ) 0
  have hcoord (i : Fin 2) (x : EuclideanSpace ℝ (Fin 1)) :
      ((middleAlphaCantorIFS α hα0 hα1).map i x) 0 =
        ((1 - α) / 2 : ℝ) * x 0 + if i = 0 then 0 else (1 + α) / 2 := by
    simp only [middleAlphaCantorIFS_map, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    split_ifs <;> simp
  refine ⟨U, (isOpen_lt continuous_const hc).inter (isOpen_lt hc continuous_const),
    (Metric.isBounded_iff_subset_closedBall 0).mpr ⟨1, fun x hx ↦ by
      rw [Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq]
      simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
        Real.norm_eq_abs, sq_abs, Real.sqrt_sq_eq_abs]
      exact abs_le.mpr ⟨by linarith [hx.1], hx.2.le⟩⟩,
    ⟨EuclideanSpace.single 0 (1 / 2), by simp [U]; norm_num⟩, ?_, ?_⟩
  · rintro i _ ⟨x, hxU, rfl⟩; change 0 < _ ∧ _ < 1; rw [hcoord]
    fin_cases i <;> simp <;> constructor <;> nlinarith [hxU.1, hxU.2]
  · intro i j hij; rw [Set.disjoint_left]; rintro _ ⟨x, hxU, rfl⟩ ⟨y, hyU, hxy⟩
    have h0 := congrArg (fun z : EuclideanSpace ℝ (Fin 1) ↦ z 0) hxy; rw [hcoord, hcoord] at h0
    fin_cases i <;> fin_cases j <;> simp at h0
    · exact hij rfl
    · nlinarith [hxU.2, hyU.1]
    · nlinarith [hxU.1, hyU.2]
    · exact hij rfl

/-- Similarity dimension of `middleAlphaCantorIFS`: $\log 2 / (-\log((1 - \alpha)/2))$. -/
theorem similarityDim_middleAlphaCantorIFS (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1) :
    Dynamics.similarityDim (fun i ↦ ((middleAlphaCantorIFS α hα0 hα1).ratio i : ℝ)) =
      Real.log 2 / (-Real.log ((1 - α) / 2)) := by
  simp only [middleAlphaCantorIFS_ratio]
  rw [Dynamics.similarityDim_const (by linarith) (by linarith), Fintype.card_fin, Nat.cast_ofNat]

/-- Exact Hausdorff measure positivity/finiteness and Hausdorff/box dimensions of the
middle-$\alpha$ Cantor attractor. -/
theorem middleAlphaCantorIFS_dimension (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1) :
    let s := Real.log 2 / (-Real.log ((1 - α) / 2))
    let K := ((middleAlphaCantorIFS α hα0 hα1).attractor : Set (EuclideanSpace ℝ (Fin 1)))
    0 < μH[s] K ∧ μH[s] K < ⊤ ∧ dimH K = ENNReal.ofReal s ∧
      Metric.lowerBoxDim K = ENNReal.ofReal s ∧ Metric.upperBoxDim K = ENNReal.ofReal s := by
  simpa only [similarityDim_middleAlphaCantorIFS α hα0 hα1] using
    moranHutchinson_openSetCondition_hausdorffDim (middleAlphaCantorIFS α hα0 hα1)
      (isSimilarityIFS_middleAlphaCantorIFS α hα0 hα1) (satisfiesOSC_middleAlphaCantorIFS α hα0 hα1)

/-- At $\alpha = 1/3$, the middle-third Cantor attractor has dimension $\log 2 / \log 3$. -/
theorem middleThirdCantorIFS_dimension :
    let s := Real.log 2 / Real.log 3
    let K := ((middleAlphaCantorIFS (1 / 3) (by norm_num) (by norm_num)).attractor :
      Set (EuclideanSpace ℝ (Fin 1)))
    0 < μH[s] K ∧ μH[s] K < ⊤ ∧ dimH K = ENNReal.ofReal s ∧
      Metric.lowerBoxDim K = ENNReal.ofReal s ∧ Metric.upperBoxDim K = ENNReal.ofReal s := by
  simpa only [show Real.log 2 / (-Real.log ((1 - (1 / 3 : ℝ)) / 2)) = Real.log 2 / Real.log 3 by
    rw [show (1 - (1 / 3 : ℝ)) / 2 = (3 : ℝ)⁻¹ by norm_num, Real.log_inv, neg_neg]] using
    middleAlphaCantorIFS_dimension (1 / 3) (by norm_num) (by norm_num)

/-! #### 2. Equilateral Sierpiński Gasket on $\mathbb{R}^2$ -/

/-- Equilateral Sierpiński gasket IFS on $\mathbb{R}^2$ with uniform contraction ratio $1/2$. -/
noncomputable def sierpinskiGasketIFS : ContractionIFS (Fin 3) (EuclideanSpace ℝ (Fin 2)) where
  map i x := (1 / 2 : ℝ) • x + match i with
    | ⟨0, _⟩ => 0 | ⟨1, _⟩ => WithLp.toLp 2 ![1 / 2, 0]
    | ⟨2, _⟩ => WithLp.toLp 2 ![1 / 4, Real.sqrt 3 / 4]
  ratio _ := ⟨1 / 2, by norm_num⟩
  ratio_lt_one _ := by change (1 / 2 : ℝ) < 1; norm_num
  lipschitzWith i := lipschitzWith_smul_add _ _ rfl

/-- Branch map evaluation for `sierpinskiGasketIFS`. -/
@[simp] theorem sierpinskiGasketIFS_map (i : Fin 3) (x : EuclideanSpace ℝ (Fin 2)) :
    sierpinskiGasketIFS.map i x = (1 / 2 : ℝ) • x + match i with
      | ⟨0, _⟩ => 0 | ⟨1, _⟩ => WithLp.toLp 2 ![1 / 2, 0]
      | ⟨2, _⟩ => WithLp.toLp 2 ![1 / 4, Real.sqrt 3 / 4] := by rfl

/-- Branch contraction ratio for `sierpinskiGasketIFS`. -/
@[simp] theorem sierpinskiGasketIFS_ratio (i : Fin 3) :
    (sierpinskiGasketIFS.ratio i : ℝ) = 1 / 2 := by rfl

/-- Every branch of `sierpinskiGasketIFS` is a contracting similarity of ratio $1/2$. -/
theorem isSimilarityIFS_sierpinskiGasketIFS : IsSimilarityIFS sierpinskiGasketIFS :=
  isSimilarityIFS_iff.mpr fun _ ↦ by
    rw [sierpinskiGasketIFS_ratio]
    exact isContractingSimilarity_smul_add (by norm_num) (by norm_num) _

/-- `sierpinskiGasketIFS` satisfies the Open Set Condition via the open equilateral triangle. -/
theorem satisfiesOSC_sierpinskiGasketIFS : Dynamics.SatisfiesOSC sierpinskiGasketIFS.map := by
  let s3 := Real.sqrt 3; have hs3_pos : 0 < s3 := Real.sqrt_pos.mpr (by norm_num)
  have hs3_sq : s3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  let U : Set (EuclideanSpace ℝ (Fin 2)) := {x | 0 < x 1 ∧ x 1 < s3 * x 0 ∧ x 1 < s3 * (1 - x 0)}
  have h0c := PiLp.continuous_apply (p := 2) (fun _ : Fin 2 ↦ ℝ) 0
  have h1c := PiLp.continuous_apply (p := 2) (fun _ : Fin 2 ↦ ℝ) 1
  have hx_box (x : EuclideanSpace ℝ (Fin 2)) (hx : x ∈ U) :
      0 < x 0 ∧ x 0 < 1 ∧ 0 < x 1 ∧ x 1 < s3 / 2 :=
    ⟨by nlinarith [hx.1, hx.2.1, hs3_pos], by nlinarith [hx.1, hx.2.2, hs3_pos],
      hx.1, by linarith [hx.2.1, hx.2.2]⟩
  have hc0 (i : Fin 3) (x : EuclideanSpace ℝ (Fin 2)) : (sierpinskiGasketIFS.map i x) 0 =
      x 0 / 2 + match i with | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 1 / 2 | ⟨2, _⟩ => 1 / 4 := by
    rw [sierpinskiGasketIFS_map, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    fin_cases i <;> dsimp only
    · rw [PiLp.zero_apply, add_zero]; ring
    · rw [show (![1 / 2, 0] : Fin 2 → ℝ) 0 = 1 / 2 from rfl]; ring
    · rw [show (![1 / 4, Real.sqrt 3 / 4] : Fin 2 → ℝ) 0 = 1 / 4 from rfl]; ring
  have hc1 (i : Fin 3) (x : EuclideanSpace ℝ (Fin 2)) : (sierpinskiGasketIFS.map i x) 1 =
      x 1 / 2 + match i with | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 0 | ⟨2, _⟩ => s3 / 4 := by
    rw [sierpinskiGasketIFS_map, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    fin_cases i <;> dsimp only
    · rw [PiLp.zero_apply, add_zero]; ring
    · rw [show (![1 / 2, 0] : Fin 2 → ℝ) 1 = 0 from rfl]; ring
    · rw [show (![1 / 4, Real.sqrt 3 / 4] : Fin 2 → ℝ) 1 = s3 / 4 from rfl]; ring
  refine ⟨U, (isOpen_lt continuous_const h1c).inter ((isOpen_lt h1c
    (continuous_const.mul h0c)).inter (isOpen_lt h1c (continuous_const.mul
    (continuous_const.sub h0c)))), fin2_bounded_of_box fun x hx ↦ by
      obtain ⟨h0, h1, h2, h3⟩ := hx_box x hx; exact ⟨h0, h1, h2, by nlinarith [hs3_sq, hs3_pos]⟩,
    ⟨WithLp.toLp 2 ![1 / 2, s3 / 4],
      show 0 < s3 / 4 ∧ s3 / 4 < s3 * (1 / 2) ∧ s3 / 4 < s3 * (1 - 1 / 2) from
        ⟨by linarith, by linarith, by linarith⟩⟩, ?_, ?_⟩
  · rintro i _ ⟨x, hxU, rfl⟩; change 0 < _ ∧ _ < _ ∧ _ < _; rw [hc0, hc1]
    obtain ⟨hx1_pos, hx_l, hx_r⟩ := hxU
    fin_cases i <;> dsimp only <;>
      exact ⟨by nlinarith [hs3_pos], by nlinarith [hs3_pos], by nlinarith [hs3_pos]⟩
  · intro i j hij; rw [Set.disjoint_left]; rintro _ ⟨x, hxU, rfl⟩ ⟨y, hyU, hxy⟩
    obtain ⟨hx0, hx0', hx1, hx1'⟩ := hx_box x hxU; obtain ⟨hy0, hy0', hy1, hy1'⟩ := hx_box y hyU
    have h0 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) hxy
    have h1 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1) hxy
    rw [hc0, hc0] at h0; rw [hc1, hc1] at h1
    fin_cases i <;> fin_cases j <;> dsimp only at h0 h1
    all_goals first | exact absurd rfl hij | linarith

/-- Similarity dimension of the equilateral Sierpiński gasket: $\log 3 / \log 2$. -/
theorem similarityDim_sierpinskiGasketIFS :
    Dynamics.similarityDim (fun i ↦ (sierpinskiGasketIFS.ratio i : ℝ)) =
      Real.log 3 / Real.log 2 := by
  simp only [sierpinskiGasketIFS_ratio]
  rw [Dynamics.similarityDim_const (by norm_num) (by norm_num), Fintype.card_fin, Nat.cast_ofNat,
    one_div, Real.log_inv, neg_neg]

/-- Exact Hausdorff measure positivity/finiteness and Hausdorff/box dimensions of the equilateral
Sierpiński gasket ($\log 3 / \log 2$). -/
theorem sierpinskiGasketIFS_dimension :
    let s := Real.log 3 / Real.log 2
    let K := (sierpinskiGasketIFS.attractor : Set (EuclideanSpace ℝ (Fin 2)))
    0 < μH[s] K ∧ μH[s] K < ⊤ ∧ dimH K = ENNReal.ofReal s ∧
      Metric.lowerBoxDim K = ENNReal.ofReal s ∧ Metric.upperBoxDim K = ENNReal.ofReal s := by
  simpa only [similarityDim_sierpinskiGasketIFS] using
    moranHutchinson_openSetCondition_hausdorffDim sierpinskiGasketIFS
      isSimilarityIFS_sierpinskiGasketIFS satisfiesOSC_sierpinskiGasketIFS

/-! #### 3. von Koch Curve on $\mathbb{R}^2$ -/

private noncomputable def vonKochMap (i : Fin 4) (p : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  let s3 := Real.sqrt 3
  match i with
  | ⟨0, _⟩ => WithLp.toLp 2 ![p 0 / 3, p 1 / 3]
  | ⟨1, _⟩ => WithLp.toLp 2 ![1 / 3 + p 0 / 6 - s3 * p 1 / 6, s3 * p 0 / 6 + p 1 / 6]
  | ⟨2, _⟩ => WithLp.toLp 2 ![1 / 2 + p 0 / 6 + s3 * p 1 / 6, s3 / 6 - s3 * p 0 / 6 + p 1 / 6]
  | ⟨3, _⟩ => WithLp.toLp 2 ![2 / 3 + p 0 / 3, p 1 / 3]

private lemma dist_vonKochMap (i : Fin 4) (p q : EuclideanSpace ℝ (Fin 2)) :
    dist (vonKochMap i p) (vonKochMap i q) = (1 / 3 : ℝ) * dist p q := by
  have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  refine euclideanFin2_dist_eq_of_sq_eq (by norm_num) ?_
  fin_cases i <;> simp only [vonKochMap, toLp_fin2_zero, toLp_fin2_one] <;> nlinarith [hs3]

/-- Four-branch von Koch curve IFS on $\mathbb{R}^2$ with uniform contraction ratio $1/3$. -/
noncomputable def vonKochCurveIFS : ContractionIFS (Fin 4) (EuclideanSpace ℝ (Fin 2)) where
  map := vonKochMap
  ratio _ := ⟨1 / 3, by norm_num⟩
  ratio_lt_one _ := by change (1 / 3 : ℝ) < 1; norm_num
  lipschitzWith i := LipschitzWith.of_dist_le_mul fun p q ↦ (dist_vonKochMap i p q).le

/-- Branch map evaluation for `vonKochCurveIFS`. -/
@[simp] theorem vonKochCurveIFS_map (i : Fin 4) (p : EuclideanSpace ℝ (Fin 2)) :
    vonKochCurveIFS.map i p = match i with
      | ⟨0, _⟩ => WithLp.toLp 2 ![p 0 / 3, p 1 / 3]
      | ⟨1, _⟩ => WithLp.toLp 2
          ![1 / 3 + p 0 / 6 - Real.sqrt 3 * p 1 / 6, Real.sqrt 3 * p 0 / 6 + p 1 / 6]
      | ⟨2, _⟩ => WithLp.toLp 2 ![1 / 2 + p 0 / 6 + Real.sqrt 3 * p 1 / 6,
          Real.sqrt 3 / 6 - Real.sqrt 3 * p 0 / 6 + p 1 / 6]
      | ⟨3, _⟩ => WithLp.toLp 2 ![2 / 3 + p 0 / 3, p 1 / 3] := by rfl

/-- Branch contraction ratio for `vonKochCurveIFS`. -/
@[simp] theorem vonKochCurveIFS_ratio (i : Fin 4) : (vonKochCurveIFS.ratio i : ℝ) = 1 / 3 := by rfl

/-- Every branch of `vonKochCurveIFS` is a contracting similarity of ratio $1/3$. -/
theorem isSimilarityIFS_vonKochCurveIFS : IsSimilarityIFS vonKochCurveIFS :=
  isSimilarityIFS_iff.mpr fun i ↦ by
    rw [vonKochCurveIFS_ratio]
    exact ⟨by norm_num, by norm_num, dist_vonKochMap i⟩

/-- `vonKochCurveIFS` satisfies the Open Set Condition via the open isosceles triangle. -/
theorem satisfiesOSC_vonKochCurveIFS : Dynamics.SatisfiesOSC vonKochCurveIFS.map := by
  let s3 := Real.sqrt 3; have hs3_pos : 0 < s3 := Real.sqrt_pos.mpr (by norm_num)
  have hs3_sq : s3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  let U : Set (EuclideanSpace ℝ (Fin 2)) := {p | 0 < p 1 ∧ s3 * p 1 < p 0 ∧ s3 * p 1 < 1 - p 0}
  have h0c := PiLp.continuous_apply (p := 2) (fun _ : Fin 2 ↦ ℝ) 0
  have h1c := PiLp.continuous_apply (p := 2) (fun _ : Fin 2 ↦ ℝ) 1
  have hp_box (p : EuclideanSpace ℝ (Fin 2)) (hp : p ∈ U) : 0 < p 0 ∧ p 0 < 1 :=
    ⟨by nlinarith [hp.1, hp.2.1, hs3_pos], by nlinarith [hp.1, hp.2.2, hs3_pos]⟩
  have hc0 (i : Fin 4) (p : EuclideanSpace ℝ (Fin 2)) : (vonKochCurveIFS.map i p) 0 = match i with
      | ⟨0, _⟩ => p 0 / 3 | ⟨1, _⟩ => 1 / 3 + p 0 / 6 - s3 * p 1 / 6
      | ⟨2, _⟩ => 1 / 2 + p 0 / 6 + s3 * p 1 / 6 | ⟨3, _⟩ => 2 / 3 + p 0 / 3 := by
    rw [vonKochCurveIFS_map]; fin_cases i <;> exact toLp_fin2_zero _ _
  have hc1 (i : Fin 4) (p : EuclideanSpace ℝ (Fin 2)) : (vonKochCurveIFS.map i p) 1 = match i with
      | ⟨0, _⟩ => p 1 / 3 | ⟨1, _⟩ => s3 * p 0 / 6 + p 1 / 6
      | ⟨2, _⟩ => s3 / 6 - s3 * p 0 / 6 + p 1 / 6 | ⟨3, _⟩ => p 1 / 3 := by
    rw [vonKochCurveIFS_map]; fin_cases i <;> exact toLp_fin2_one _ _
  refine ⟨U, (isOpen_lt continuous_const h1c).inter ((isOpen_lt (continuous_const.mul h1c)
    h0c).inter (isOpen_lt (continuous_const.mul h1c) (continuous_const.sub h0c))),
    fin2_bounded_of_box fun p hp ↦ ⟨(hp_box p hp).1, (hp_box p hp).2, hp.1,
      by nlinarith [hp.2.1, hp.2.2, hs3_pos, hs3_sq]⟩, ⟨WithLp.toLp 2 ![1 / 2, s3 / 12],
      show 0 < s3 / 12 ∧ s3 * (s3 / 12) < 1 / 2 ∧ s3 * (s3 / 12) < 1 - 1 / 2 from
        ⟨by linarith, by nlinarith [hs3_sq], by nlinarith [hs3_sq]⟩⟩, ?_, ?_⟩
  · rintro i _ ⟨p, hpU, rfl⟩; obtain ⟨hp0, hp0'⟩ := hp_box p hpU; obtain ⟨hp1, hpl, hpr⟩ := hpU
    change 0 < _ ∧ _ < _ ∧ _ < _; rw [hc0, hc1]
    fin_cases i <;> dsimp only <;>
      exact ⟨by nlinarith [hs3_pos, hs3_sq], by nlinarith [hs3_pos, hs3_sq],
        by nlinarith [hs3_pos, hs3_sq]⟩
  · intro i j hij; rw [Set.disjoint_left]; rintro _ ⟨p, hpU, rfl⟩ ⟨q, hqU, hpq⟩
    obtain ⟨hp0, hp0'⟩ := hp_box p hpU; obtain ⟨hq0, hq0'⟩ := hp_box q hqU
    obtain ⟨hp1, hpl, hpr⟩ := hpU; obtain ⟨hq1, hql, hqr⟩ := hqU
    have h0 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) hpq
    have h1 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1) hpq
    rw [hc0, hc0] at h0; rw [hc1, hc1] at h1
    fin_cases i <;> fin_cases j <;> dsimp only at h0 h1
    all_goals first | exact absurd rfl hij | nlinarith [hs3_pos, hs3_sq]

/-- Similarity dimension of the von Koch curve: $\log 4 / \log 3$. -/
theorem similarityDim_vonKochCurveIFS :
    Dynamics.similarityDim (fun i ↦ (vonKochCurveIFS.ratio i : ℝ)) = Real.log 4 / Real.log 3 := by
  simp only [vonKochCurveIFS_ratio]
  rw [Dynamics.similarityDim_const (by norm_num) (by norm_num), Fintype.card_fin, Nat.cast_ofNat,
    one_div, Real.log_inv, neg_neg]

/-- Exact Hausdorff measure positivity/finiteness and Hausdorff/box dimensions of the von Koch
curve ($\log 4 / \log 3$). -/
theorem vonKochCurveIFS_dimension :
    let s := Real.log 4 / Real.log 3
    let K := (vonKochCurveIFS.attractor : Set (EuclideanSpace ℝ (Fin 2)))
    0 < μH[s] K ∧ μH[s] K < ⊤ ∧ dimH K = ENNReal.ofReal s ∧
      Metric.lowerBoxDim K = ENNReal.ofReal s ∧ Metric.upperBoxDim K = ENNReal.ofReal s := by
  simpa only [similarityDim_vonKochCurveIFS] using
    moranHutchinson_openSetCondition_hausdorffDim vonKochCurveIFS
      isSimilarityIFS_vonKochCurveIFS satisfiesOSC_vonKochCurveIFS

/-! #### 4. Negative Sharpness Witness: Overlapping Similarity IFS -/

/-- Overlapping two-branch similarity IFS on $\mathbb{R}^1$ with ratio $2/3$. -/
noncomputable def overlapContractionIFS : ContractionIFS (Fin 2) (EuclideanSpace ℝ (Fin 1)) where
  map i x := (2 / 3 : ℝ) • x + if i = 0 then 0 else EuclideanSpace.single (0 : Fin 1) (1 / 3 : ℝ)
  ratio _ := ⟨2 / 3, by norm_num⟩
  ratio_lt_one _ := by change (2 / 3 : ℝ) < 1; norm_num
  lipschitzWith i := lipschitzWith_smul_add _ _ rfl

/-- Branch map evaluation for `overlapContractionIFS`. -/
@[simp] theorem overlapContractionIFS_map (i : Fin 2) (x : EuclideanSpace ℝ (Fin 1)) :
    overlapContractionIFS.map i x = (2 / 3 : ℝ) • x +
      if i = 0 then 0 else EuclideanSpace.single (0 : Fin 1) (1 / 3 : ℝ) := by rfl

/-- Branch contraction ratio for `overlapContractionIFS`. -/
@[simp] theorem overlapContractionIFS_ratio (i : Fin 2) :
    (overlapContractionIFS.ratio i : ℝ) = 2 / 3 := by rfl

/-- Every branch of `overlapContractionIFS` is a contracting similarity of ratio $2/3$. -/
theorem isSimilarityIFS_overlapContractionIFS : IsSimilarityIFS overlapContractionIFS :=
  isSimilarityIFS_iff.mpr fun _ ↦ by
    rw [overlapContractionIFS_ratio]
    exact isContractingSimilarity_smul_add (by norm_num) (by norm_num) _

/-- Similarity dimension of `overlapContractionIFS`: $\log 2 / \log(3/2)$. -/
theorem similarityDim_overlapContractionIFS :
    Dynamics.similarityDim (fun i ↦ (overlapContractionIFS.ratio i : ℝ)) =
      Real.log 2 / Real.log (3 / 2) := by
  simp only [overlapContractionIFS_ratio]
  rw [Dynamics.similarityDim_const (by norm_num : (0 : ℝ) < 2 / 3) (by norm_num),
    Fintype.card_fin, Nat.cast_ofNat, ← Real.log_inv (2 / 3 : ℝ), inv_div]

/-- Negative sharpness witness: for `overlapContractionIFS`, $\dim_{\mathrm{H}}(K) < s$. -/
theorem dimH_attractor_overlapContractionIFS_lt_similarityDim :
    dimH (overlapContractionIFS.attractor : Set (EuclideanSpace ℝ (Fin 1))) <
      ENNReal.ofReal (Dynamics.similarityDim fun i ↦ (overlapContractionIFS.ratio i : ℝ)) := by
  have hdim_le : dimH (overlapContractionIFS.attractor : Set (EuclideanSpace ℝ (Fin 1))) ≤ 1 := calc
    dimH _ ≤ dimH (Set.univ : Set (EuclideanSpace ℝ (Fin 1))) := dimH_mono (subset_univ _)
    _ = Module.finrank ℝ (EuclideanSpace ℝ (Fin 1)) := Real.dimH_univ_eq_finrank _
    _ = 1 := by norm_cast; exact finrank_euclideanSpace_fin
  have hgt_one : (1 : ℝ) < Real.log 2 / Real.log (3 / 2) := by
    rw [one_lt_div (Real.log_pos (by norm_num))]; exact Real.log_lt_log (by norm_num) (by norm_num)
  rw [similarityDim_overlapContractionIFS]
  exact hdim_le.trans_lt (by simpa using (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr hgt_one)

/-- Negative sharpness witness: `overlapContractionIFS` fails the Open Set Condition. -/
theorem not_satisfiesOSC_overlapContractionIFS :
    ¬ Dynamics.SatisfiesOSC overlapContractionIFS.map := fun hosc ↦
  not_le_of_gt dimH_attractor_overlapContractionIFS_lt_similarityDim
    (moranHutchinson_openSetCondition_hausdorffDim overlapContractionIFS
      isSimilarityIFS_overlapContractionIFS hosc).2.2.1.symm.le

end ClassicalWitnesses

end Dynamics
