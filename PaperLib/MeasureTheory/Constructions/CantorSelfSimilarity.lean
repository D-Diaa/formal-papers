/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.MeasureTheory.Constructions.CantorMeasure
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Basic

/-!
# Self-Similarity, Cylinder Integration, and Moments of the Cantor Measure

Contractive ternary similarity maps, self-similarity and uniqueness of the Cantor--Lebesgue
function and measure `TauCeti.cantorStieltjesFunction.measure`, finite moments, ball positivity,
cylinder integration scaling formulas, and exact first and second moments (including cylinder
parallel-axis formulas) for the middle-thirds Cantor distribution. All results are proved under
standard Lean axioms.

## Main definitions

- `MeasureTheory.cantorLeftMap`, `MeasureTheory.cantorRightMap`,
  `MeasureTheory.cantorBranchMap`, `MeasureTheory.cantorWordMap`: left/right ternary contractions
  $T_0(x) = x / 3$, $T_1(x) = x / 3 + 2 / 3$, branch selector $T_b$, and iterated word
  contractions $T_w = T_{w_0} \circ \dots \circ T_{w_{k-1}}$.

## Main results

- `MeasureTheory.cantorWordMap_eq_cantorWordVal_add`, `MeasureTheory.image_Icc_cantorWordMap`:
  affine representation $T_w(x) = \mathrm{val}(w) + x / 3^k$ and cylinder image
  $T_w([0, 1]) = I_w$.
- `MeasureTheory.cantorFunction_selfSimilar`, `MeasureTheory.cantorMeasure_selfSimilar`,
  `MeasureTheory.eq_cantorMeasure_of_selfSimilar`: self-similarity of the Cantor--Lebesgue
  function and measure, and uniqueness among Borel probability measures on $\mathbb{R}$.
- `MeasureTheory.cantorMeasure_Icc_compl`, `MeasureTheory.cantorMeasure_Ioo_zero_one`,
  `MeasureTheory.cantorMeasure_hasFiniteMoment`, `MeasureTheory.cantorMeasure_ball_pos`,
  `MeasureTheory.cantorMeasure_eq_sum_map_cantorWordMap`,
  `MeasureTheory.cantorMeasure_restrict_cantorCylinder`: support, finite $p$-th moments,
  ball positivity on `cantorSet`, and level-$k$ cylinder pushforward decomposition.
- `MeasureTheory.lintegral_cantorMeasure_eq_sum`, `MeasureTheory.integrable_comp_cantorWordMap`,
  `MeasureTheory.integral_cantorMeasure_eq_sum`, `MeasureTheory.setIntegral_cantorCylinder_eq`,
  `MeasureTheory.integral_cantorMeasure_eq_sum_cantorCylinder`: Lebesgue and Bochner integration
  scaling formulas over ternary cylinders.
- `MeasureTheory.integral_id_cantorMeasure`, `MeasureTheory.integral_sq_sub_half_cantorMeasure`,
  `MeasureTheory.integral_sq_sub_cantorMeasure`, `MeasureTheory.setIntegral_id_cantorCylinder`,
  `MeasureTheory.setIntegral_sq_sub_cantorCylinder`: exact global and cylinder mean, variance,
  and parallel-axis second moments.

## Implementation notes

All proofs use standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) and build
directly on `TauCeti.cantorStieltjesFunction.measure` and
`PaperLib.MeasureTheory.Constructions.CantorMeasure`.

## References

- S. Graf and H. Luschgy, *Foundations of Quantization for Probability Distributions*,
  Lecture Notes in Math. 1730, Springer, 2000.
- J. E. Hutchinson, *Fractals and self similarity*, Indiana Univ. Math. J. **30** (1981),
  713–747.
- K. Falconer, *Fractal Geometry: Mathematical Foundations and Applications*, 3rd ed.,
  John Wiley & Sons, 2014.
- P. Mattila, *Geometry of Sets and Measures in Euclidean Spaces*, Cambridge Univ. Press, 1995.

## Tags

Cantor measure, self-similar measure, iterated function system, ternary cylinder, moments
-/

public section

open Filter Metric Real Set
open scoped ENNReal NNReal Topology

namespace MeasureTheory

/-! ### 1. Contractive Similarity Maps for the Middle-Thirds Cantor Set -/

section SimilarityMaps

/-- Left ternary contraction $T_0(x) = x / 3$ mapping $[0, 1]$ onto $[0, 1/3]$. -/
noncomputable def cantorLeftMap (x : ℝ) : ℝ := x / 3

/-- Definitional unfolding of `MeasureTheory.cantorLeftMap`. -/
theorem cantorLeftMap_def : cantorLeftMap = fun x ↦ x / 3 := by rfl

/-- Pointwise evaluation of `MeasureTheory.cantorLeftMap`. -/
@[simp, grind =] theorem cantorLeftMap_apply (x : ℝ) : cantorLeftMap x = x / 3 := by rfl

/-- `MeasureTheory.cantorLeftMap` is continuous. -/
@[fun_prop] theorem continuous_cantorLeftMap : Continuous cantorLeftMap := by
  rw [cantorLeftMap_def]; fun_prop

/-- `MeasureTheory.cantorLeftMap` is Borel measurable. -/
@[fun_prop] theorem measurable_cantorLeftMap : Measurable cantorLeftMap :=
  continuous_cantorLeftMap.measurable

/-- Right ternary contraction $T_1(x) = x / 3 + 2 / 3$ mapping $[0, 1]$ onto $[2/3, 1]$. -/
noncomputable def cantorRightMap (x : ℝ) : ℝ := x / 3 + 2 / 3

/-- Definitional unfolding of `MeasureTheory.cantorRightMap`. -/
theorem cantorRightMap_def : cantorRightMap = fun x ↦ x / 3 + 2 / 3 := by rfl

/-- Pointwise evaluation of `MeasureTheory.cantorRightMap`. -/
@[simp, grind =] theorem cantorRightMap_apply (x : ℝ) : cantorRightMap x = x / 3 + 2 / 3 := by rfl

/-- `MeasureTheory.cantorRightMap` is continuous. -/
@[fun_prop] theorem continuous_cantorRightMap : Continuous cantorRightMap := by
  rw [cantorRightMap_def]; fun_prop

/-- `MeasureTheory.cantorRightMap` is Borel measurable. -/
@[fun_prop] theorem measurable_cantorRightMap : Measurable cantorRightMap :=
  continuous_cantorRightMap.measurable

/-- Branch similarity map $T_b$ selecting `cantorLeftMap` for `false` and `cantorRightMap`
for `true`. -/
noncomputable def cantorBranchMap (b : Bool) (x : ℝ) : ℝ :=
  if b then cantorRightMap x else cantorLeftMap x

/-- Definitional unfolding of `MeasureTheory.cantorBranchMap`. -/
theorem cantorBranchMap_def :
    cantorBranchMap = fun b x ↦ if b then cantorRightMap x else cantorLeftMap x := by rfl

/-- Unapplied identification of the `false` branch with `MeasureTheory.cantorLeftMap`. -/
theorem cantorBranchMap_false : cantorBranchMap false = cantorLeftMap := by rfl

/-- Unapplied identification of the `true` branch with `MeasureTheory.cantorRightMap`. -/
theorem cantorBranchMap_true : cantorBranchMap true = cantorRightMap := by rfl

/-- Evaluation of `MeasureTheory.cantorBranchMap` on the left branch `false`. -/
@[simp, grind =] theorem cantorBranchMap_apply_false (x : ℝ) :
    cantorBranchMap false x = x / 3 := by rfl

/-- Evaluation of `MeasureTheory.cantorBranchMap` on the right branch `true`. -/
@[simp, grind =] theorem cantorBranchMap_apply_true (x : ℝ) :
    cantorBranchMap true x = x / 3 + 2 / 3 := by rfl

/-- `MeasureTheory.cantorBranchMap b` is continuous for every branch `b : Bool`. -/
@[fun_prop] theorem continuous_cantorBranchMap (b : Bool) : Continuous (cantorBranchMap b) := by
  cases b <;> [exact continuous_cantorLeftMap; exact continuous_cantorRightMap]

/-- `MeasureTheory.cantorBranchMap b` is Borel measurable for every branch `b : Bool`. -/
@[fun_prop] theorem measurable_cantorBranchMap (b : Bool) :
    Measurable (cantorBranchMap b) :=
  (continuous_cantorBranchMap b).measurable

/-- Iterated ternary contraction $T_w = T_{w_0} \circ \dots \circ T_{w_{k-1}}$ indexed by a
binary word $w : \mathrm{Fin}\ k \to \mathrm{Bool}$. -/
noncomputable def cantorWordMap : {k : ℕ} → (Fin k → Bool) → ℝ → ℝ
  | 0, _, x => x
  | _ + 1, w, x => cantorBranchMap (w 0) (cantorWordMap (Fin.tail w) x)

/-- Base case: the empty word induces the identity map. -/
@[simp, grind =] theorem cantorWordMap_zero (w : Fin 0 → Bool) (x : ℝ) :
    cantorWordMap w x = x := by rfl

/-- Unapplied base case for `MeasureTheory.cantorWordMap`. -/
theorem cantorWordMap_zero_def (w : Fin 0 → Bool) : cantorWordMap w = id := by rfl

/-- Inductive step: prepending `w 0` composes `cantorBranchMap (w 0)` outside
`cantorWordMap (Fin.tail w)`. -/
theorem cantorWordMap_succ {k : ℕ} (w : Fin (k + 1) → Bool) (x : ℝ) :
    cantorWordMap w x = cantorBranchMap (w 0) (cantorWordMap (Fin.tail w) x) := by rfl

/-- Unapplied inductive step for `MeasureTheory.cantorWordMap`. -/
theorem cantorWordMap_succ_def {k : ℕ} (w : Fin (k + 1) → Bool) :
    cantorWordMap w = cantorBranchMap (w 0) ∘ cantorWordMap (Fin.tail w) := by rfl

/-- Left-cons formula for `MeasureTheory.cantorWordMap`. -/
theorem cantorWordMap_cons {k : ℕ} (b : Bool) (v : Fin k → Bool) (x : ℝ) :
    cantorWordMap (Fin.cons b v) x = cantorBranchMap b (cantorWordMap v x) := by
  rw [cantorWordMap_succ, Fin.cons_zero, Fin.tail_cons]

/-- Explicit affine formula $T_w(x) = \mathrm{val}(w) + x / 3^k$ for
`MeasureTheory.cantorWordMap`. -/
theorem cantorWordMap_eq_cantorWordVal_add {k : ℕ} (w : Fin k → Bool) (x : ℝ) :
    cantorWordMap w x = cantorWordVal w + x / (3 : ℝ) ^ k := by
  induction k with
  | zero => simp [cantorWordMap_zero, cantorWordVal_zero]
  | succ k ih =>
    rw [cantorWordMap_succ, ih (Fin.tail w)]
    have hval : cantorWordVal w =
        (if w 0 then (2 : ℝ) else 0) / 3 + cantorWordVal (Fin.tail w) / 3 := by
      rw [cantorWordVal_def, cantorWordVal_def, Fin.sum_univ_succ, Finset.sum_div]
      simp only [Fin.val_zero, zero_add, pow_one, Fin.val_succ]
      congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
      change (if w i.succ then (2 : ℝ) else 0) / (3 : ℝ) ^ (i.1 + 1 + 1) =
        (if w i.succ then (2 : ℝ) else 0) / (3 : ℝ) ^ (i.1 + 1) / 3
      rw [div_div, pow_succ]
    rw [hval]; cases hw0 : w 0
    · simp only [cantorBranchMap_apply_false, Bool.false_eq_true, ↓reduceIte, zero_div, zero_add,
        pow_succ']; ring
    · simp only [cantorBranchMap_apply_true, ↓reduceIte, pow_succ']; ring

/-- Unapplied affine formula for `MeasureTheory.cantorWordMap`. -/
theorem cantorWordMap_def {k : ℕ} (w : Fin k → Bool) :
    cantorWordMap w = fun x ↦ cantorWordVal w + x / (3 : ℝ) ^ k :=
  funext (cantorWordMap_eq_cantorWordVal_add w)

/-- Every word contraction `cantorWordMap w` maps $[0, 1]$ onto `cantorCylinder w`. -/
@[simp, grind =] theorem image_Icc_cantorWordMap {k : ℕ} (w : Fin k → Bool) :
    cantorWordMap w '' Set.Icc 0 1 = cantorCylinder w := by
  ext y; rw [cantorCylinder_def, Set.mem_image, Set.mem_Icc]
  constructor
  · rintro ⟨x, ⟨hx0, hx1⟩, rfl⟩
    rw [cantorWordMap_eq_cantorWordVal_add]
    have hpow : (0 : ℝ) < (3 : ℝ) ^ k := by positivity
    refine ⟨le_add_of_nonneg_right (div_nonneg hx0 hpow.le), ?_⟩
    rw [add_le_add_iff_left, div_eq_mul_inv]
    exact mul_le_of_le_one_left (inv_nonneg.mpr hpow.le) hx1
  · rintro ⟨hy0, hy1⟩
    refine ⟨(3 : ℝ) ^ k * (y - cantorWordVal w), ⟨mul_nonneg (by positivity)
      (sub_nonneg.mpr hy0), ?_⟩, ?_⟩
    · have hpow : (0 : ℝ) < (3 : ℝ) ^ k := by positivity
      calc (3 : ℝ) ^ k * (y - cantorWordVal w)
          ≤ (3 : ℝ) ^ k * ((3 : ℝ) ^ k)⁻¹ := by gcongr; linarith
        _ = 1 := mul_inv_cancel₀ hpow.ne'
    · rw [cantorWordMap_eq_cantorWordVal_add, mul_div_cancel_left₀ _ (by positivity),
        add_sub_cancel]

/-- Every word contraction `cantorWordMap w` is injective. -/
theorem cantorWordMap_injective {k : ℕ} (w : Fin k → Bool) :
    Function.Injective (cantorWordMap w) := fun _ _ hxy ↦ by
  rw [cantorWordMap_eq_cantorWordVal_add, cantorWordMap_eq_cantorWordVal_add] at hxy
  exact (div_left_inj₀ (by positivity : (3 : ℝ) ^ k ≠ 0)).mp (add_left_cancel hxy)

/-- Every word contraction `cantorWordMap w` is continuous. -/
@[fun_prop] theorem continuous_cantorWordMap {k : ℕ} (w : Fin k → Bool) :
    Continuous (cantorWordMap w) := by rw [cantorWordMap_def]; fun_prop

/-- Every word contraction `cantorWordMap w` is Borel measurable. -/
@[fun_prop] theorem measurable_cantorWordMap {k : ℕ} (w : Fin k → Bool) :
    Measurable (cantorWordMap w) := (continuous_cantorWordMap w).measurable

end SimilarityMaps

/-! ### 2. Self-Similarity and Uniqueness of the Cantor Function and Measure -/

section SelfSimilarity

private lemma two_thirds_mem_cantorSet : (2 / 3 : ℝ) ∈ cantorSet := by
  simpa [cantorWordVal_def] using cantorWordVal_mem_cantorSet (fun _ : Fin 1 ↦ true)

private lemma cantorMeasure_Iic (x : ℝ) :
    TauCeti.cantorStieltjesFunction.measure (Set.Iic x) =
      ENNReal.ofReal (TauCeti.cantorFunction x) := by
  have htend : Tendsto (⇑TauCeti.cantorStieltjesFunction) atBot (𝓝 0) := by
    rw [TauCeti.coe_cantorStieltjesFunction]
    exact tendsto_const_nhds.congr' ((eventually_le_atBot 0).mono fun _ hx ↦
      (TauCeti.cantorFunction_of_nonpos hx).symm)
  rw [StieltjesFunction.measure_Iic TauCeti.cantorStieltjesFunction htend x,
    TauCeti.coe_cantorStieltjesFunction, sub_zero]

private lemma cantorFunction_one_third : TauCeti.cantorFunction (1 / 3) = 1 / 2 := by
  have hcyl : cantorCylinder (fun _ : Fin 1 ↦ false) = Set.Icc (0 : ℝ) (1 / 3) := by
    simp [cantorCylinder_def, cantorWordVal_def]
  have hm := cantorMeasure_cantorCylinder (fun _ : Fin 1 ↦ false)
  rw [hcyl, StieltjesFunction.measure_Icc, TauCeti.coe_cantorStieltjesFunction,
    TauCeti.continuous_cantorFunction.continuousWithinAt.leftLim_eq,
    TauCeti.cantorFunction_zero, sub_zero, pow_one] at hm
  have hreal := congrArg ENNReal.toReal hm
  rw [ENNReal.toReal_ofReal (TauCeti.cantorFunction_nonneg _), ENNReal.toReal_inv,
    ENNReal.toReal_ofNat] at hreal
  linarith

private lemma cantorFunction_two_thirds : TauCeti.cantorFunction (2 / 3) = 1 / 2 := by
  have hcyl : cantorCylinder (fun _ : Fin 1 ↦ true) = Set.Icc (2 / 3 : ℝ) 1 := by
    rw [cantorCylinder_def]
    have hv : cantorWordVal (fun _ : Fin 1 ↦ true) = 2 / 3 := by simp [cantorWordVal_def]
    rw [hv]; norm_num
  have hm := cantorMeasure_cantorCylinder (fun _ : Fin 1 ↦ true)
  rw [hcyl, StieltjesFunction.measure_Icc, TauCeti.coe_cantorStieltjesFunction,
    TauCeti.continuous_cantorFunction.continuousWithinAt.leftLim_eq,
    TauCeti.cantorFunction_one, pow_one] at hm
  have hreal := congrArg ENNReal.toReal hm
  rw [ENNReal.toReal_ofReal (sub_nonneg.mpr (TauCeti.cantorFunction_le_one _)),
    ENNReal.toReal_inv, ENNReal.toReal_ofNat] at hreal
  linarith

private lemma cantorFunction_of_mem_cantorSet_branch {x : ℝ} (b : Bool)
    (hy_mem : 3 * x - (if b then 2 else 0) ∈ cantorSet) :
    TauCeti.cantorFunction x =
      (if b then 2⁻¹ else 0) +
        2⁻¹ * TauCeti.cantorFunction (3 * x - (if b then 2 else 0)) := by
  let y := 3 * x - (if b then 2 else 0)
  let s : ℕ → Bool := cantorSetEquivNatToBool ⟨y, hy_mem⟩
  let s' : ℕ → Bool := fun i ↦ match i with | 0 => b | j + 1 => s j
  have htail3 : (fun i : ℕ ↦ cond (s' (i + 1)) (2 : Fin 3) 0) =
      fun i : ℕ ↦ cond (s i) (2 : Fin 3) 0 := rfl
  have htail2 : (fun i : ℕ ↦ cond (s' (i + 1)) (1 : Fin 2) 0) =
      fun i : ℕ ↦ cond (s i) (1 : Fin 2) 0 := rfl
  have hs_eq : Real.ofDigits (fun i ↦ cond (s i) (2 : Fin 3) 0) = y := by
    change (cantorSetEquivNatToBool.symm s : ℝ) = y; simp [s]
  have h0_3 : Real.ofDigitsTerm (fun i ↦ cond (s' i) (2 : Fin 3) 0) 0 =
      (if b then (2 : ℝ) / 3 else 0) := by
    cases b
    · simp [s', Real.ofDigitsTerm]
    · simp [s', Real.ofDigitsTerm]; norm_num
  have h0_2 : Real.ofDigitsTerm (fun i ↦ cond (s' i) (1 : Fin 2) 0) 0 =
      (if b then (1 : ℝ) / 2 else 0) := by
    cases b <;> simp [s', Real.ofDigitsTerm]
  have hter : (cantorSetEquivNatToBool.symm s' : ℝ) = x := by
    change Real.ofDigits (fun i ↦ cond (s' i) (2 : Fin 3) 0) = x
    rw [Real.ofDigits_eq_sum_add_ofDigits _ 1, Finset.range_one, Finset.sum_singleton, h0_3,
      htail3, hs_eq]
    cases b <;> simp only [↓reduceIte, Bool.false_eq_true, y] <;> ring
  have hf := TauCeti.cantorFunction_cantorSetEquivNatToBool_symm s'
  rw [hter] at hf
  rw [hf, Real.ofDigits_eq_sum_add_ofDigits _ 1, Finset.range_one, Finset.sum_singleton, h0_2,
    htail2, ← TauCeti.cantorFunction_of_mem_cantorSet hy_mem]
  cases b <;> simp only [↓reduceIte, Bool.false_eq_true] <;> ring

private lemma cantorFunction_eq_sSup_left_floor {x : ℝ} (hx0 : 0 ≤ x) :
    ∃ a, a ∈ cantorSet ∧ a ≤ x ∧ (∀ z ∈ cantorSet, z ≤ x → z ≤ a) ∧
      TauCeti.cantorFunction x = TauCeti.cantorFunction a := by
  have hne : (cantorSet ∩ Set.Iic x).Nonempty := ⟨0, zero_mem_cantorSet, hx0⟩
  have hbdd : BddAbove (cantorSet ∩ Set.Iic x) := ⟨x, fun _ hz ↦ hz.2⟩
  have ha_mem := (isClosed_cantorSet.inter isClosed_Iic).csSup_mem hne hbdd
  refine ⟨_, ha_mem.1, ha_mem.2, fun z hz hzx ↦ le_csSup hbdd ⟨hz, hzx⟩, ?_⟩
  rw [TauCeti.cantorFunction_eq_sSup, TauCeti.cantorFunction_eq_sSup]
  congr 2; ext s; simp only [Set.mem_ofPred_eq]
  exact ⟨fun hs ↦ le_csSup hbdd ⟨(cantorSetEquivNatToBool.symm s).2, hs⟩,
    fun hs ↦ hs.trans ha_mem.2⟩

/-- Self-similarity functional equation for the Cantor--Lebesgue function:
$C(x) = \frac{1}{2} C(3x) + \frac{1}{2} C(3x - 2)$ for all $x \in \mathbb{R}$. -/
theorem cantorFunction_selfSimilar (x : ℝ) :
    TauCeti.cantorFunction x =
      2⁻¹ * TauCeti.cantorFunction (3 * x) + 2⁻¹ * TauCeti.cantorFunction (3 * x - 2) := by
  by_cases hx0 : x ≤ 0
  · rw [TauCeti.cantorFunction_of_nonpos hx0, TauCeti.cantorFunction_of_nonpos (by linarith),
      TauCeti.cantorFunction_of_nonpos (by linarith)]; ring
  push Not at hx0
  by_cases hx1 : 1 ≤ x
  · rw [TauCeti.cantorFunction_of_one_le hx1, TauCeti.cantorFunction_of_one_le (by linarith),
      TauCeti.cantorFunction_of_one_le (by linarith)]; ring
  push Not at hx1
  by_cases hx_mid : 1 / 3 ≤ x ∧ x ≤ 2 / 3
  · have hx_val : TauCeti.cantorFunction x = 1 / 2 := le_antisymm
      (cantorFunction_two_thirds ▸ TauCeti.monotone_cantorFunction hx_mid.2)
      (cantorFunction_one_third ▸ TauCeti.monotone_cantorFunction hx_mid.1)
    rw [hx_val, TauCeti.cantorFunction_of_one_le (by linarith [hx_mid.1]),
      TauCeti.cantorFunction_of_nonpos (by linarith [hx_mid.2])]; ring
  obtain ⟨a, ha_mem, ha_le, ha_max, hca⟩ := cantorFunction_eq_sSup_left_floor hx0.le
  rw [not_and_or] at hx_mid
  rcases hx_mid with hx_left | hx_right
  · push Not at hx_left
    have ha_lt : a < 1 / 3 := ha_le.trans_lt hx_left
    have h3a_mem : 3 * a - (if false then (2 : ℝ) else 0) ∈ cantorSet := by
      simp only [Bool.false_eq_true, ↓reduceIte, sub_zero]
      rw [cantorSet_eq_union_halves] at ha_mem
      rcases ha_mem with ⟨y, hy, hy_eq⟩ | ⟨y, hy, hy_eq⟩
      · rwa [show 3 * a = y by linarith]
      · linarith [(cantorSet_subset_unitInterval hy).1]
    have h3x_eq : TauCeti.cantorFunction (3 * x) = TauCeti.cantorFunction (3 * a) := by
      rw [TauCeti.cantorFunction_eq_sSup, TauCeti.cantorFunction_eq_sSup]
      congr 2; ext s; simp only [Set.mem_ofPred_eq]
      refine ⟨fun hs ↦ ?_, fun hs ↦ by linarith⟩
      have hy_mem : (cantorSetEquivNatToBool.symm s : ℝ) / 3 ∈ cantorSet :=
        cantorSet_eq_union_halves.superset (Or.inl ⟨_, (cantorSetEquivNatToBool.symm s).2, rfl⟩)
      linarith [ha_max _ hy_mem (by linarith)]
    have hbranch := cantorFunction_of_mem_cantorSet_branch false h3a_mem
    simp only [Bool.false_eq_true, ↓reduceIte, sub_zero, zero_add] at hbranch
    rw [hca, hbranch, h3x_eq, TauCeti.cantorFunction_of_nonpos (x := 3 * x - 2) (by linarith)]
    ring
  · push Not at hx_right
    have ha_ge : 2 / 3 ≤ a := ha_max (2 / 3) two_thirds_mem_cantorSet hx_right.le
    have h3a_mem : 3 * a - (if true then (2 : ℝ) else 0) ∈ cantorSet := by
      simp only [↓reduceIte]; rw [cantorSet_eq_union_halves] at ha_mem
      rcases ha_mem with ⟨y, hy, hy_eq⟩ | ⟨y, hy, hy_eq⟩
      · linarith [(cantorSet_subset_unitInterval hy).2]
      · rwa [show 3 * a - 2 = y by linarith]
    have h3x_eq : TauCeti.cantorFunction (3 * x - 2) = TauCeti.cantorFunction (3 * a - 2) := by
      rw [TauCeti.cantorFunction_eq_sSup, TauCeti.cantorFunction_eq_sSup]
      congr 2; ext s; simp only [Set.mem_ofPred_eq]
      refine ⟨fun hs ↦ ?_, fun hs ↦ by linarith⟩
      have hy_mem : (2 + (cantorSetEquivNatToBool.symm s : ℝ)) / 3 ∈ cantorSet :=
        cantorSet_eq_union_halves.superset (Or.inr ⟨_, (cantorSetEquivNatToBool.symm s).2, rfl⟩)
      linarith [ha_max _ hy_mem (by linarith)]
    have hbranch := cantorFunction_of_mem_cantorSet_branch true h3a_mem
    simp only [↓reduceIte] at hbranch
    rw [hca, hbranch, h3x_eq, TauCeti.cantorFunction_of_one_le (x := 3 * x) (by linarith)]
    ring

private lemma preimage_cantorLeftMap_Iic (x : ℝ) :
    cantorLeftMap ⁻¹' Set.Iic x = Set.Iic (3 * x) := by
  ext y; simp only [Set.mem_preimage, Set.mem_Iic, cantorLeftMap_apply]
  constructor <;> intro h <;> linarith

private lemma preimage_cantorRightMap_Iic (x : ℝ) :
    cantorRightMap ⁻¹' Set.Iic x = Set.Iic (3 * x - 2) := by
  ext y; simp only [Set.mem_preimage, Set.mem_Iic, cantorRightMap_apply]
  constructor <;> intro h <;> linarith

/-- Self-similarity of the Cantor--Lebesgue measure:
$\mu = \frac{1}{2} (T_0)_* \mu + \frac{1}{2} (T_1)_* \mu$. -/
theorem cantorMeasure_selfSimilar :
    TauCeti.cantorStieltjesFunction.measure =
      (2⁻¹ : ℝ≥0∞) • (TauCeti.cantorStieltjesFunction.measure.map cantorLeftMap) +
      (2⁻¹ : ℝ≥0∞) • (TauCeti.cantorStieltjesFunction.measure.map cantorRightMap) := by
  have : IsFiniteMeasure
      ((2⁻¹ : ℝ≥0∞) • (TauCeti.cantorStieltjesFunction.measure.map cantorLeftMap) +
        (2⁻¹ : ℝ≥0∞) • (TauCeti.cantorStieltjesFunction.measure.map cantorRightMap)) := by
    refine ⟨?_⟩
    simp only [add_apply, smul_apply, smul_eq_mul,
      Measure.map_apply measurable_cantorLeftMap MeasurableSet.univ,
      Measure.map_apply measurable_cantorRightMap MeasurableSet.univ, Set.preimage_univ,
      measure_univ, mul_one]
    exact lt_top_iff_ne_top.mpr (by simp)
  refine Measure.ext_of_Iic _ _ fun x ↦ ?_
  rw [add_apply, smul_apply, smul_apply,
    Measure.map_apply measurable_cantorLeftMap measurableSet_Iic,
    Measure.map_apply measurable_cantorRightMap measurableSet_Iic,
    preimage_cantorLeftMap_Iic, preimage_cantorRightMap_Iic,
    cantorMeasure_Iic, cantorMeasure_Iic, cantorMeasure_Iic, smul_eq_mul, smul_eq_mul,
    ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_inv_of_pos two_pos,
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_add (mul_nonneg (by positivity) (TauCeti.cantorFunction_nonneg _))
      (mul_nonneg (by positivity) (TauCeti.cantorFunction_nonneg _)),
    ← cantorFunction_selfSimilar]

private lemma selfSimilar_measureReal_eval {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : μ = (2⁻¹ : ℝ≥0∞) • (μ.map cantorLeftMap) +
      (2⁻¹ : ℝ≥0∞) • (μ.map cantorRightMap)) {s : Set ℝ} (hs : MeasurableSet s) :
    μ.real s =
      2⁻¹ * μ.real (cantorLeftMap ⁻¹' s) + 2⁻¹ * μ.real (cantorRightMap ⁻¹' s) := by
  have h := congrArg (fun ν : Measure ℝ ↦ ν s) hμ
  rw [add_apply, smul_apply, smul_apply, Measure.map_apply measurable_cantorLeftMap hs,
    Measure.map_apply measurable_cantorRightMap hs, smul_eq_mul, smul_eq_mul] at h
  have hreal := congrArg ENNReal.toReal h
  rw [ENNReal.toReal_add (ENNReal.mul_ne_top (by simp) (measure_ne_top _ _))
    (ENNReal.mul_ne_top (by simp) (measure_ne_top _ _)),
    ENNReal.toReal_mul, ENNReal.toReal_mul] at hreal
  simpa [measureReal_def] using hreal

private lemma selfSimilar_measure_eq_zero_of_le_tail {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {t : Set ℝ} {s : ℕ → Set ℝ} (hsm : ∀ n, MeasurableSet (s n)) (hanti : Antitone s)
    (hinter : (⋂ n, s n) = ∅) (hle : ∀ n, μ.real t ≤ μ.real (s n)) : μ t = 0 := by
  have hlim : Tendsto (⇑μ ∘ s) atTop (𝓝 0) := by
    simpa [hinter] using tendsto_measure_iInter_atTop (μ := μ)
      (fun n ↦ (hsm n).nullMeasurableSet) hanti ⟨0, measure_ne_top μ _⟩
  have hle_zero := le_of_tendsto_of_tendsto' tendsto_const_nhds
    ((ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp hlim) hle
  exact (measureReal_eq_zero_iff (measure_ne_top μ _)).mp
    (le_antisymm hle_zero measureReal_nonneg)

private lemma selfSimilar_measure_Iio_zero {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : μ = (2⁻¹ : ℝ≥0∞) • (μ.map cantorLeftMap) +
      (2⁻¹ : ℝ≥0∞) • (μ.map cantorRightMap)) :
    μ (Set.Iio 0) = 0 := by
  have heval : ∀ a : ℝ, μ.real (Set.Iio a) =
      2⁻¹ * μ.real (Set.Iio (3 * a)) + 2⁻¹ * μ.real (Set.Iio (3 * a - 2)) := fun a ↦ by
    have h := selfSimilar_measureReal_eval hμ measurableSet_Iio (s := Set.Iio a)
    rwa [show cantorLeftMap ⁻¹' Set.Iio a = Set.Iio (3 * a) by
        ext y; simp only [Set.mem_preimage, Set.mem_Iio, cantorLeftMap_apply]
        exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩,
      show cantorRightMap ⁻¹' Set.Iio a = Set.Iio (3 * a - 2) by
        ext y; simp only [Set.mem_preimage, Set.mem_Iio, cantorRightMap_apply]
        exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩] at h
  have h0 : μ.real (Set.Iio 0) = μ.real (Set.Iio (-2)) := by
    have h := heval 0; norm_num at h; linarith
  have hpow : ∀ n : ℕ, μ.real (Set.Iio 0) ≤ μ.real (Set.Iio (-2 * (3 : ℝ) ^ n)) := fun n ↦ by
    rw [h0]; induction n with
    | zero => norm_num
    | succ n ih =>
      have hsub : μ.real (Set.Iio (3 * (-2 * (3 : ℝ) ^ n) - 2)) ≤
          μ.real (Set.Iio (3 * (-2 * (3 : ℝ) ^ n))) :=
        measureReal_mono (Set.Iio_subset_Iio (by linarith))
      have hstep := heval (-2 * (3 : ℝ) ^ n)
      rw [show 3 * (-2 * (3 : ℝ) ^ n) = -2 * (3 : ℝ) ^ (n + 1) by ring] at hstep hsub
      linarith
  refine selfSimilar_measure_eq_zero_of_le_tail (fun _ ↦ measurableSet_Iio)
    (fun _ _ hmn ↦ Set.Iio_subset_Iio (by
      have := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 3) hmn; linarith)) ?_ hpow
  ext y; simp only [Set.mem_iInter, Set.mem_Iio, Set.mem_empty_iff_false, iff_false, not_forall,
    not_lt]
  obtain ⟨n, hn⟩ := exists_nat_gt (-y)
  have h3 : (n : ℝ) ≤ (3 : ℝ) ^ n := by exact_mod_cast (Nat.lt_pow_self (by norm_num : 1 < 3)).le
  exact ⟨n, by linarith⟩

private lemma selfSimilar_measure_Ioi_one {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : μ = (2⁻¹ : ℝ≥0∞) • (μ.map cantorLeftMap) +
      (2⁻¹ : ℝ≥0∞) • (μ.map cantorRightMap)) :
    μ (Set.Ioi 1) = 0 := by
  have heval : ∀ a : ℝ, μ.real (Set.Ioi a) =
      2⁻¹ * μ.real (Set.Ioi (3 * a)) + 2⁻¹ * μ.real (Set.Ioi (3 * a - 2)) := fun a ↦ by
    have h := selfSimilar_measureReal_eval hμ measurableSet_Ioi (s := Set.Ioi a)
    rwa [show cantorLeftMap ⁻¹' Set.Ioi a = Set.Ioi (3 * a) by
        ext y; simp only [Set.mem_preimage, Set.mem_Ioi, cantorLeftMap_apply]
        exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩,
      show cantorRightMap ⁻¹' Set.Ioi a = Set.Ioi (3 * a - 2) by
        ext y; simp only [Set.mem_preimage, Set.mem_Ioi, cantorRightMap_apply]
        exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩] at h
  have h1 : μ.real (Set.Ioi 1) = μ.real (Set.Ioi 3) := by
    have h := heval 1; norm_num at h; linarith
  have hpow : ∀ n : ℕ, μ.real (Set.Ioi 1) ≤ μ.real (Set.Ioi (2 * (3 : ℝ) ^ n + 1)) := fun n ↦ by
    rw [h1]; induction n with
    | zero => norm_num
    | succ n ih =>
      have hsub : μ.real (Set.Ioi (3 * (2 * (3 : ℝ) ^ n + 1))) ≤
          μ.real (Set.Ioi (3 * (2 * (3 : ℝ) ^ n + 1) - 2)) :=
        measureReal_mono (Set.Ioi_subset_Ioi (by linarith))
      have hstep := heval (2 * (3 : ℝ) ^ n + 1)
      rw [show 3 * (2 * (3 : ℝ) ^ n + 1) - 2 = 2 * (3 : ℝ) ^ (n + 1) + 1 by ring] at hstep hsub
      linarith
  refine selfSimilar_measure_eq_zero_of_le_tail (fun _ ↦ measurableSet_Ioi)
    (fun _ _ hmn ↦ Set.Ioi_subset_Ioi (by
      have := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 3) hmn; linarith)) ?_ hpow
  ext y; simp only [Set.mem_iInter, Set.mem_Ioi, Set.mem_empty_iff_false, iff_false, not_forall,
    not_lt]
  obtain ⟨n, hn⟩ := exists_nat_gt y
  have h3 : (n : ℝ) ≤ (3 : ℝ) ^ n := by exact_mod_cast (Nat.lt_pow_self (by norm_num : 1 < 3)).le
  exact ⟨n, by linarith⟩

private lemma selfSimilar_measure_singleton_zero {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : μ = (2⁻¹ : ℝ≥0∞) • (μ.map cantorLeftMap) +
      (2⁻¹ : ℝ≥0∞) • (μ.map cantorRightMap)) :
    μ {0} = 0 := by
  have hm2 : μ {(-2 : ℝ)} = 0 := measure_mono_null (by simp) (selfSimilar_measure_Iio_zero hμ)
  have h := selfSimilar_measureReal_eval hμ (measurableSet_singleton 0) (s := {(0 : ℝ)})
  rw [show cantorLeftMap ⁻¹' {(0 : ℝ)} = {(0 : ℝ)} by ext y; simp [cantorLeftMap_apply],
    show cantorRightMap ⁻¹' {(0 : ℝ)} = {(-2 : ℝ)} by
      ext y; simp only [Set.mem_preimage, Set.mem_singleton_iff, cantorRightMap_apply]
      exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩] at h
  have hm2_real : μ.real {(-2 : ℝ)} = 0 := by simp [measureReal_def, hm2]
  rw [hm2_real, mul_zero, add_zero] at h
  exact (measureReal_eq_zero_iff (measure_ne_top μ _)).mp (by linarith)

/-- Uniqueness of the self-similar probability measure: any Borel probability measure $\mu$ on
$\mathbb{R}$ satisfying $\mu = \frac{1}{2} (T_0)_* \mu + \frac{1}{2} (T_1)_* \mu$ coincides with
`TauCeti.cantorStieltjesFunction.measure`. -/
theorem eq_cantorMeasure_of_selfSimilar {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : μ = (2⁻¹ : ℝ≥0∞) • (μ.map cantorLeftMap) +
      (2⁻¹ : ℝ≥0∞) • (μ.map cantorRightMap)) :
    μ = TauCeti.cantorStieltjesFunction.measure := by
  have hIio := selfSimilar_measure_Iio_zero hμ
  have hIoi := selfSimilar_measure_Ioi_one hμ
  have h0 := selfSimilar_measure_singleton_zero hμ
  let g : ℝ → ℝ := fun x ↦ |μ.real (Set.Iic x) - TauCeti.cantorFunction x|
  have hg_out : ∀ x : ℝ, x ∉ Set.Ioo 0 1 → g x = 0 := by
    intro x hx; simp only [Set.mem_Ioo, not_and_or, not_lt] at hx
    rcases hx with hx0 | hx1
    · have hIic : μ (Set.Iic x) = 0 := measure_mono_null
        (fun y hy ↦ (eq_or_lt_of_le (hy.trans hx0)).elim Or.inr Or.inl)
        (measure_union_null hIio h0)
      simp [g, measureReal_def, hIic, TauCeti.cantorFunction_of_nonpos hx0]
    · have hc0 : μ (Set.Iic x)ᶜ = 0 :=
        measure_mono_null (fun y hy ↦ hx1.trans_lt (not_le.mp hy)) hIoi
      have hIic : μ (Set.Iic x) = 1 := by
        have hunion := measure_add_measure_compl (s := Set.Iic x) (μ := μ) measurableSet_Iic
        rwa [hc0, add_zero, measure_univ] at hunion
      simp [g, measureReal_def, hIic, TauCeti.cantorFunction_of_one_le hx1]
  have hg_rec : ∀ x : ℝ, g x ≤ 2⁻¹ * g (3 * x) + 2⁻¹ * g (3 * x - 2) := fun x ↦ by
    have hIic_rec := selfSimilar_measureReal_eval hμ measurableSet_Iic (s := Set.Iic x)
    rw [preimage_cantorLeftMap_Iic, preimage_cantorRightMap_Iic] at hIic_rec
    have hdiff : μ.real (Set.Iic x) - TauCeti.cantorFunction x =
        2⁻¹ * (μ.real (Set.Iic (3 * x)) - TauCeti.cantorFunction (3 * x)) +
        2⁻¹ * (μ.real (Set.Iic (3 * x - 2)) - TauCeti.cantorFunction (3 * x - 2)) := by
      rw [hIic_rec, cantorFunction_selfSimilar x]; ring
    simpa only [g, hdiff, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2⁻¹)] using
      abs_add_le (2⁻¹ * (μ.real (Set.Iic (3 * x)) - TauCeti.cantorFunction (3 * x)))
        (2⁻¹ * (μ.real (Set.Iic (3 * x - 2)) - TauCeti.cantorFunction (3 * x - 2)))
  have hbdd : BddAbove (Set.range g) := ⟨1, by
    rintro _ ⟨x, rfl⟩
    exact abs_le.mpr ⟨by linarith [measureReal_nonneg (μ := μ) (s := Set.Iic x),
      TauCeti.cantorFunction_le_one x],
      by linarith [measureReal_le_one (μ := μ) (s := Set.Iic x),
        TauCeti.cantorFunction_nonneg x]⟩⟩
  set M := sSup (Set.range g)
  have hM_le : M ≤ 2⁻¹ * M := csSup_le (Set.range_nonempty g) (by
    rintro _ ⟨x, rfl⟩
    by_cases hx3 : 3 * x ∈ Set.Ioo 0 1
    · have hg0 : g (3 * x - 2) = 0 := hg_out _ fun h ↦ by linarith [hx3.2, h.1]
      linarith [hg_rec x, le_csSup hbdd ⟨3 * x, rfl⟩]
    · have hg0 : g (3 * x) = 0 := hg_out _ hx3
      linarith [hg_rec x, le_csSup hbdd ⟨3 * x - 2, rfl⟩])
  have hM_zero : M = 0 := le_antisymm (by linarith)
    (le_trans (abs_nonneg _) (le_csSup hbdd ⟨0, rfl⟩))
  refine Measure.ext_of_Iic _ _ fun x ↦ ?_
  have hgx : g x = 0 := le_antisymm ((le_csSup hbdd ⟨x, rfl⟩).trans_eq hM_zero) (abs_nonneg _)
  have hreal : μ.real (Set.Iic x) = TauCeti.cantorFunction x :=
    sub_eq_zero.mp (abs_eq_zero.mp hgx)
  rw [cantorMeasure_Iic, ← hreal, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top μ _)]

end SelfSimilarity

/-! ### 3. Support, Finite Moments, Ball Positivity, and Cylinder Decomposition -/

section SupportAndDecomposition

/-- The complement of $[0, 1]$ has Cantor measure zero. -/
theorem cantorMeasure_Icc_compl :
    TauCeti.cantorStieltjesFunction.measure (Set.Icc (0 : ℝ) 1)ᶜ = 0 :=
  measure_mono_null (Set.compl_subset_compl.mpr cantorSet_subset_unitInterval)
    TauCeti.cantorStieltjesFunction_measure_compl_cantorSet

/-- The open unit interval $(0, 1)$ has Cantor measure $1$. -/
theorem cantorMeasure_Ioo_zero_one :
    TauCeti.cantorStieltjesFunction.measure (Set.Ioo (0 : ℝ) 1) = 1 := by
  rw [StieltjesFunction.measure_Ioo, TauCeti.coe_cantorStieltjesFunction,
    TauCeti.continuous_cantorFunction.continuousWithinAt.leftLim_eq,
    TauCeti.cantorFunction_one, TauCeti.cantorFunction_zero, sub_zero, ENNReal.ofReal_one]

/-- The Cantor measure has finite $p$-th moment for every exponent $p \in [0, \infty]$. -/
theorem cantorMeasure_hasFiniteMoment (p : ℝ≥0∞) :
    TauCeti.HasFiniteMoment p TauCeti.cantorStieltjesFunction.measure :=
  TauCeti.hasFiniteMoment_of_ae_mem_of_isBounded (0 : ℝ) (Metric.isBounded_Icc 0 1)
    (ae_iff.mpr cantorMeasure_Icc_compl)

/-- Every open ball of positive radius centered at a point of `cantorSet` has strictly positive
Cantor measure. -/
theorem cantorMeasure_ball_pos {x : ℝ} (hx : x ∈ cantorSet) {r : ℝ} (hr : 0 < r) :
    0 < TauCeti.cantorStieltjesFunction.measure (Metric.ball x r) := by
  have hr' : 0 < min r 1 := lt_min hr zero_lt_one
  have hle3 : min r 1 ≤ 3 := (min_le_right r 1).trans (by norm_num)
  have hpos : 0 < ENNReal.ofReal ((1 / 2 : ℝ) * (min r 1) ^ cantorDim) :=
    ENNReal.ofReal_pos.mpr (by positivity)
  exact hpos.trans_le ((le_cantorMeasure_ball hx hr' hle3).trans
    (measure_mono (Metric.ball_subset_ball (min_le_left r 1))))

/-- Cylinder pushforward decomposition of the Cantor measure at level $k$:
$\mu = \sum_{w : \mathrm{Fin}\ k \to \mathrm{Bool}} 2^{-k} (T_w)_* \mu$. -/
theorem cantorMeasure_eq_sum_map_cantorWordMap (k : ℕ) :
    TauCeti.cantorStieltjesFunction.measure =
      ∑ w : Fin k → Bool, ((2 : ℝ≥0∞) ^ k)⁻¹ •
        TauCeti.cantorStieltjesFunction.measure.map (cantorWordMap w) := by
  induction k with
  | zero => rw [Fintype.sum_unique]; simp [cantorWordMap_zero_def]
  | succ k ih =>
    let μ := TauCeti.cantorStieltjesFunction.measure
    have hbranch : ∀ b : Bool, (2⁻¹ : ℝ≥0∞) • (μ.map (cantorBranchMap b)) =
        ∑ v : Fin k → Bool, ((2 : ℝ≥0∞) ^ (k + 1))⁻¹ •
          μ.map (cantorWordMap (Fin.cons b v)) := fun b ↦ by
      calc (2⁻¹ : ℝ≥0∞) • (μ.map (cantorBranchMap b))
          = (2⁻¹ : ℝ≥0∞) • ((∑ v : Fin k → Bool, ((2 : ℝ≥0∞) ^ k)⁻¹ •
              μ.map (cantorWordMap v)).map (cantorBranchMap b)) := by
            conv_lhs => rw [show μ = ∑ v : Fin k → Bool, ((2 : ℝ≥0∞) ^ k)⁻¹ •
              μ.map (cantorWordMap v) from ih]
        _ = (2⁻¹ : ℝ≥0∞) • ∑ v : Fin k → Bool, ((2 : ℝ≥0∞) ^ k)⁻¹ •
              (μ.map (cantorWordMap v)).map (cantorBranchMap b) := by
            rw [Measure.map_finset_sum (measurable_cantorBranchMap b).aemeasurable]
            congr 1; refine Finset.sum_congr rfl fun v _ ↦
              Measure.map_smul _ (measurable_cantorBranchMap b).aemeasurable
        _ = ∑ v : Fin k → Bool, ((2 : ℝ≥0∞) ^ (k + 1))⁻¹ •
              μ.map (cantorWordMap (Fin.cons b v)) := by
            rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun v _ ↦ ?_
            rw [Measure.map_map (measurable_cantorBranchMap b) (measurable_cantorWordMap v),
              smul_smul, pow_succ', ENNReal.mul_inv (Or.inl two_ne_zero)
                (Or.inl ENNReal.ofNat_ne_top)]
            rfl
    calc μ = (2⁻¹ : ℝ≥0∞) • (μ.map (cantorBranchMap false)) +
            (2⁻¹ : ℝ≥0∞) • (μ.map (cantorBranchMap true)) := cantorMeasure_selfSimilar
      _ = (∑ v : Fin k → Bool, ((2 : ℝ≥0∞) ^ (k + 1))⁻¹ •
              μ.map (cantorWordMap (Fin.cons false v))) +
            (∑ v : Fin k → Bool, ((2 : ℝ≥0∞) ^ (k + 1))⁻¹ •
              μ.map (cantorWordMap (Fin.cons true v))) := by rw [hbranch false, hbranch true]
      _ = ∑ p : Bool × (Fin k → Bool), ((2 : ℝ≥0∞) ^ (k + 1))⁻¹ •
            μ.map (cantorWordMap (Fin.consEquiv (fun _ ↦ Bool) p)) := by
          rw [Fintype.sum_prod_type, Fintype.sum_bool, add_comm]; rfl
      _ = ∑ w : Fin (k + 1) → Bool, ((2 : ℝ≥0∞) ^ (k + 1))⁻¹ • μ.map (cantorWordMap w) :=
          Fintype.sum_equiv (Fin.consEquiv (fun _ ↦ Bool)) _ _ fun _ ↦ rfl

/-- Restricting the Cantor measure to a level-$k$ cylinder $I_w$ isolates the single pushforward
summand $2^{-k} (T_w)_* \mu$. -/
theorem cantorMeasure_restrict_cantorCylinder {k : ℕ} (w : Fin k → Bool) :
    TauCeti.cantorStieltjesFunction.measure.restrict (cantorCylinder w) =
      ((2 : ℝ≥0∞) ^ k)⁻¹ • TauCeti.cantorStieltjesFunction.measure.map (cantorWordMap w) := by
  let μ := TauCeti.cantorStieltjesFunction.measure
  have hcompl : μ.map (cantorWordMap w) (cantorCylinder w)ᶜ = 0 := by
    rw [Measure.map_apply (measurable_cantorWordMap w) (measurableSet_cantorCylinder w).compl]
    refine measure_mono_null ?_ cantorMeasure_Icc_compl
    intro x hx hxI; exact hx (image_Icc_cantorWordMap w ▸ Set.mem_image_of_mem _ hxI)
  have hself : (μ.map (cantorWordMap w)).restrict (cantorCylinder w) =
      μ.map (cantorWordMap w) := Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr hcompl)
  have hother : ∀ v : Fin k → Bool, v ≠ w →
      (μ.map (cantorWordMap v)).restrict (cantorCylinder w) = 0 := fun v hvw ↦ by
    rw [Measure.restrict_eq_zero, Measure.map_apply (measurable_cantorWordMap v)
      (measurableSet_cantorCylinder w)]
    refine measure_mono_null ?_ cantorMeasure_Icc_compl
    intro x hx hxI
    exact Set.disjoint_left.mp (disjoint_cantorCylinder_of_ne hvw)
      (image_Icc_cantorWordMap v ▸ Set.mem_image_of_mem _ hxI) hx
  nth_rewrite 1 [cantorMeasure_eq_sum_map_cantorWordMap k, ← Measure.sum_fintype]
  rw [Measure.restrict_sum _ (measurableSet_cantorCylinder w), Measure.sum_fintype,
    Finset.sum_eq_single w]
  · rw [Measure.restrict_smul, hself]
  · intro v _ hvw
    rw [Measure.restrict_smul, hother v hvw, smul_zero]
  · exact fun hw_abs ↦ absurd (Finset.mem_univ w) hw_abs

end SupportAndDecomposition

/-! ### 4. Change-of-Variables and Cylinder Integration Scaling -/

section IntegrationScaling

private lemma cantorMeasure_smul_map_le {k : ℕ} (w : Fin k → Bool) :
    ((2 : ℝ≥0∞) ^ k)⁻¹ • TauCeti.cantorStieltjesFunction.measure.map (cantorWordMap w) ≤
      TauCeti.cantorStieltjesFunction.measure := by
  nth_rewrite 2 [cantorMeasure_eq_sum_map_cantorWordMap k]
  exact Finset.single_le_sum (f := fun v : Fin k → Bool ↦
    ((2 : ℝ≥0∞) ^ k)⁻¹ • TauCeti.cantorStieltjesFunction.measure.map (cantorWordMap v))
    (fun _ _ ↦ bot_le) (Finset.mem_univ w)

/-- Lebesgue integral scaling across all level-$k$ ternary contractions:
$\int^- f\,\mathrm{d}\mu = \sum_{w : \mathrm{Fin}\ k \to \mathrm{Bool}}
2^{-k} \int^- f \circ T_w\,\mathrm{d}\mu$. -/
theorem lintegral_cantorMeasure_eq_sum {f : ℝ → ℝ≥0∞} (hf : Measurable f) (k : ℕ) :
    ∫⁻ x, f x ∂TauCeti.cantorStieltjesFunction.measure =
      ∑ w : Fin k → Bool, ((2 : ℝ≥0∞) ^ k)⁻¹ *
        ∫⁻ x, f (cantorWordMap w x) ∂TauCeti.cantorStieltjesFunction.measure := by
  nth_rewrite 1 [cantorMeasure_eq_sum_map_cantorWordMap k]
  rw [lintegral_finsetSum_measure]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  rw [lintegral_smul_measure, smul_eq_mul, lintegral_map hf (measurable_cantorWordMap w)]

/-- Integrability of `f ∘ cantorWordMap w` whenever `f` is integrable with respect to the
Cantor measure. -/
theorem integrable_comp_cantorWordMap {F : Type*} [NormedAddCommGroup F] {k : ℕ}
    (w : Fin k → Bool) {f : ℝ → F}
    (hf : Integrable f TauCeti.cantorStieltjesFunction.measure) :
    Integrable (fun x ↦ f (cantorWordMap w x)) TauCeti.cantorStieltjesFunction.measure := by
  have hmap : Integrable f (TauCeti.cantorStieltjesFunction.measure.map (cantorWordMap w)) :=
    (integrable_smul_measure (by simp) (by simp)).mp
      (hf.mono_measure (cantorMeasure_smul_map_le w))
  exact hmap.comp_measurable (measurable_cantorWordMap w)

/-- Bochner integral scaling across all level-$k$ ternary contractions:
$\int f\,\mathrm{d}\mu = \sum_{w : \mathrm{Fin}\ k \to \mathrm{Bool}}
2^{-k} \int f \circ T_w\,\mathrm{d}\mu$. -/
theorem integral_cantorMeasure_eq_sum {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℝ → F} (hf : Integrable f TauCeti.cantorStieltjesFunction.measure) (k : ℕ) :
    ∫ x, f x ∂TauCeti.cantorStieltjesFunction.measure =
      ∑ w : Fin k → Bool, ((2 : ℝ) ^ k)⁻¹ •
        ∫ x, f (cantorWordMap w x) ∂TauCeti.cantorStieltjesFunction.measure := by
  have hfi : ∀ w : Fin k → Bool, Integrable f (((2 : ℝ≥0∞) ^ k)⁻¹ •
      TauCeti.cantorStieltjesFunction.measure.map (cantorWordMap w)) := fun w ↦
    hf.mono_measure (cantorMeasure_smul_map_le w)
  nth_rewrite 1 [cantorMeasure_eq_sum_map_cantorWordMap k]
  rw [integral_finsetSum_measure (fun w _ ↦ hfi w)]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  have hmap : Integrable f (TauCeti.cantorStieltjesFunction.measure.map (cantorWordMap w)) :=
    (integrable_smul_measure (by simp) (by simp)).mp (hfi w)
  rw [integral_smul_measure, ENNReal.toReal_inv, ENNReal.toReal_pow, ENNReal.toReal_ofNat,
    integral_map (measurable_cantorWordMap w).aemeasurable hmap.aestronglyMeasurable]

/-- Set Bochner integral over a level-$k$ ternary cylinder via contraction scaling:
$\int_{I_w} f\,\mathrm{d}\mu = 2^{-k} \int f \circ T_w\,\mathrm{d}\mu$. -/
theorem setIntegral_cantorCylinder_eq {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {k : ℕ} (w : Fin k → Bool) {f : ℝ → F}
    (hf : IntegrableOn f (cantorCylinder w) TauCeti.cantorStieltjesFunction.measure) :
    ∫ x in cantorCylinder w, f x ∂TauCeti.cantorStieltjesFunction.measure =
      ((2 : ℝ) ^ k)⁻¹ •
        ∫ x, f (cantorWordMap w x) ∂TauCeti.cantorStieltjesFunction.measure := by
  have hf' : Integrable f
      (((2 : ℝ≥0∞) ^ k)⁻¹ • TauCeti.cantorStieltjesFunction.measure.map (cantorWordMap w)) := by
    simpa [IntegrableOn, cantorMeasure_restrict_cantorCylinder w] using hf
  have hmap : Integrable f (TauCeti.cantorStieltjesFunction.measure.map (cantorWordMap w)) :=
    (integrable_smul_measure (by simp) (by simp)).mp hf'
  rw [cantorMeasure_restrict_cantorCylinder w, integral_smul_measure, ENNReal.toReal_inv,
    ENNReal.toReal_pow, ENNReal.toReal_ofNat,
    integral_map (measurable_cantorWordMap w).aemeasurable hmap.aestronglyMeasurable]

/-- Decomposition of a Cantor-measure Bochner integral into level-$k$ cylinder set integrals:
$\int f\,\mathrm{d}\mu = \sum_{w : \mathrm{Fin}\ k \to \mathrm{Bool}}
\int_{I_w} f\,\mathrm{d}\mu$. -/
theorem integral_cantorMeasure_eq_sum_cantorCylinder {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {f : ℝ → F}
    (hf : Integrable f TauCeti.cantorStieltjesFunction.measure) (k : ℕ) :
    ∫ x, f x ∂TauCeti.cantorStieltjesFunction.measure =
      ∑ w : Fin k → Bool,
        ∫ x in cantorCylinder w, f x ∂TauCeti.cantorStieltjesFunction.measure := by
  rw [integral_cantorMeasure_eq_sum hf k]
  exact Finset.sum_congr rfl fun w _ ↦ (setIntegral_cantorCylinder_eq w hf.integrableOn).symm

end IntegrationScaling

/-! ### 5. Mean, Variance, and Parallel-Axis Cylinder Moments -/

section Moments

private lemma integrable_of_continuous_cantorMeasure {f : ℝ → ℝ} (hf : Continuous f) :
    Integrable f TauCeti.cantorStieltjesFunction.measure := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hf.continuousOn
  refine Integrable.of_bound hf.aestronglyMeasurable C ?_
  filter_upwards [ae_iff.mpr cantorMeasure_Icc_compl] with x hx; exact hC x hx

private lemma integral_cantorMeasure_one {f : ℝ → ℝ}
    (hf : Integrable f TauCeti.cantorStieltjesFunction.measure) :
    ∫ x, f x ∂TauCeti.cantorStieltjesFunction.measure =
      2⁻¹ * ∫ x, f (x / 3) ∂TauCeti.cantorStieltjesFunction.measure +
      2⁻¹ * ∫ x, f (x / 3 + 2 / 3) ∂TauCeti.cantorStieltjesFunction.measure := by
  have h1 := integral_cantorMeasure_eq_sum hf 1
  rw [← Fintype.sum_equiv (Equiv.funUnique (Fin 1) Bool).symm
      (fun b : Bool ↦ ((2 : ℝ) ^ 1)⁻¹ • ∫ x, f (cantorWordMap (fun _ ↦ b) x)
        ∂TauCeti.cantorStieltjesFunction.measure)
      _ (fun _ ↦ rfl),
    Fintype.sum_bool, add_comm] at h1
  simpa [cantorWordMap_succ, cantorWordMap_zero] using h1

/-- The mean (first moment) of the Cantor distribution is $1/2$:
$\int x\,\mathrm{d}\mu(x) = 1/2$. -/
theorem integral_id_cantorMeasure :
    ∫ x : ℝ, x ∂TauCeti.cantorStieltjesFunction.measure = 1 / 2 := by
  have hint : Integrable (fun x : ℝ ↦ x) TauCeti.cantorStieltjesFunction.measure :=
    integrable_of_continuous_cantorMeasure continuous_id
  have h1 := integral_cantorMeasure_one hint
  have hdiv : (∫ x : ℝ, x / 3 ∂TauCeti.cantorStieltjesFunction.measure) =
      (∫ x : ℝ, x ∂TauCeti.cantorStieltjesFunction.measure) / 3 := integral_div 3 _
  have hadd : (∫ x : ℝ, x / 3 + 2 / 3 ∂TauCeti.cantorStieltjesFunction.measure) =
      (∫ x : ℝ, x ∂TauCeti.cantorStieltjesFunction.measure) / 3 + 2 / 3 := by
    rw [integral_add (hint.div_const 3) (integrable_const _), hdiv, integral_const, probReal_univ]
    simp
  rw [hdiv, hadd] at h1; linarith

/-- The variance (centered second moment about the mean $1/2$) of the Cantor distribution is
$1/8$: $\int (x - 1/2)^2\,\mathrm{d}\mu(x) = 1/8$. -/
theorem integral_sq_sub_half_cantorMeasure :
    ∫ x : ℝ, (x - 1 / 2) ^ 2 ∂TauCeti.cantorStieltjesFunction.measure = 1 / 8 := by
  have hint := integrable_of_continuous_cantorMeasure (f := fun x : ℝ ↦ (x - 1 / 2) ^ 2)
    (by fun_prop)
  have h1 := integral_cantorMeasure_one hint
  have hint0 := integrable_of_continuous_cantorMeasure (f := fun x : ℝ ↦ (x / 3 - 1 / 2) ^ 2)
    (by fun_prop)
  have hint1 := integrable_of_continuous_cantorMeasure
    (f := fun x : ℝ ↦ (x / 3 + 2 / 3 - 1 / 2) ^ 2) (by fun_prop)
  have hsum :
      2⁻¹ * ∫ x : ℝ, (x / 3 - 1 / 2) ^ 2 ∂TauCeti.cantorStieltjesFunction.measure +
        2⁻¹ * ∫ x : ℝ, (x / 3 + 2 / 3 - 1 / 2) ^ 2 ∂TauCeti.cantorStieltjesFunction.measure =
      ∫ x : ℝ, (2⁻¹ * (x / 3 - 1 / 2) ^ 2 + 2⁻¹ * (x / 3 + 2 / 3 - 1 / 2) ^ 2)
        ∂TauCeti.cantorStieltjesFunction.measure := by
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_add (hint0.const_mul _) (hint1.const_mul _)]
  have hpt :
      (fun x : ℝ ↦ 2⁻¹ * (x / 3 - 1 / 2) ^ 2 + 2⁻¹ * (x / 3 + 2 / 3 - 1 / 2) ^ 2) =
        fun x : ℝ ↦ 9⁻¹ * (x - 1 / 2) ^ 2 + 9⁻¹ := by ext x; ring
  rw [hsum, hpt, integral_add (hint.const_mul _) (integrable_const _), integral_const_mul,
    integral_const, probReal_univ, one_smul] at h1
  linarith

/-- Parallel-axis second moment formula for the Cantor distribution about any center
$x_0 \in \mathbb{R}$: $\int (x - x_0)^2\,\mathrm{d}\mu(x) = 1/8 + (x_0 - 1/2)^2$. -/
theorem integral_sq_sub_cantorMeasure (x₀ : ℝ) :
    ∫ x : ℝ, (x - x₀) ^ 2 ∂TauCeti.cantorStieltjesFunction.measure =
      1 / 8 + (x₀ - 1 / 2) ^ 2 := by
  have hint_id : Integrable (fun x : ℝ ↦ x) TauCeti.cantorStieltjesFunction.measure :=
    integrable_of_continuous_cantorMeasure continuous_id
  have hint_sq := integrable_of_continuous_cantorMeasure (f := fun x : ℝ ↦ (x - 1 / 2) ^ 2)
    (by fun_prop)
  have hint_lin : Integrable (fun x : ℝ ↦ 2 * (1 / 2 - x₀) * (x - 1 / 2))
      TauCeti.cantorStieltjesFunction.measure :=
    (hint_id.sub (integrable_const (1 / 2 : ℝ))).const_mul (2 * (1 / 2 - x₀))
  have hint_sum : Integrable (fun x : ℝ ↦ (x - 1 / 2) ^ 2 + 2 * (1 / 2 - x₀) * (x - 1 / 2))
      TauCeti.cantorStieltjesFunction.measure := hint_sq.add hint_lin
  have hexpand : (fun x : ℝ ↦ (x - x₀) ^ 2) =
      fun x : ℝ ↦ ((x - 1 / 2) ^ 2 + 2 * (1 / 2 - x₀) * (x - 1 / 2)) + (x₀ - 1 / 2) ^ 2 := by
    ext x; ring
  rw [hexpand, integral_add hint_sum (integrable_const _),
    integral_add hint_sq hint_lin, integral_const_mul, integral_sub hint_id (integrable_const _),
    integral_const, integral_const, integral_id_cantorMeasure, integral_sq_sub_half_cantorMeasure,
    probReal_univ]
  simp

/-- First moment of the Cantor measure restricted to a level-$k$ cylinder $I_w$:
$\int_{I_w} x\,\mathrm{d}\mu(x) = 2^{-k} T_w(1/2)$. -/
theorem setIntegral_id_cantorCylinder {k : ℕ} (w : Fin k → Bool) :
    ∫ x in cantorCylinder w, x ∂TauCeti.cantorStieltjesFunction.measure =
      ((2 : ℝ) ^ k)⁻¹ * cantorWordMap w (1 / 2) := by
  have hint : Integrable (fun x : ℝ ↦ x) TauCeti.cantorStieltjesFunction.measure :=
    integrable_of_continuous_cantorMeasure continuous_id
  rw [setIntegral_cantorCylinder_eq w hint.integrableOn, smul_eq_mul]
  congr 1; simp_rw [cantorWordMap_eq_cantorWordVal_add]
  rw [integral_add (integrable_const _) (hint.div_const _), integral_const, integral_div,
    integral_id_cantorMeasure, probReal_univ]
  simp

/-- Second moment of the Cantor measure restricted to a level-$k$ cylinder $I_w$ about any center
$x_0 \in \mathbb{R}$: $\int_{I_w} (x - x_0)^2\,\mathrm{d}\mu(x) =
2^{-k} (9^{-k} \cdot \frac{1}{8} + (T_w(1/2) - x_0)^2)$. -/
theorem setIntegral_sq_sub_cantorCylinder {k : ℕ} (w : Fin k → Bool) (x₀ : ℝ) :
    ∫ x in cantorCylinder w, (x - x₀) ^ 2 ∂TauCeti.cantorStieltjesFunction.measure =
      ((2 : ℝ) ^ k)⁻¹ * (((9 : ℝ) ^ k)⁻¹ * (1 / 8) + (cantorWordMap w (1 / 2) - x₀) ^ 2) := by
  have hint := integrable_of_continuous_cantorMeasure (f := fun x : ℝ ↦ (x - x₀) ^ 2)
    (by fun_prop)
  rw [setIntegral_cantorCylinder_eq w hint.integrableOn, smul_eq_mul]
  congr 1
  let y₀ : ℝ := (3 : ℝ) ^ k * (x₀ - cantorWordVal w)
  have hpow_ne : (3 : ℝ) ^ k ≠ 0 := by positivity
  have h9 : (9 : ℝ) ^ k = ((3 : ℝ) ^ k) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have hpt : (fun x : ℝ ↦ (cantorWordMap w x - x₀) ^ 2) =
      fun x : ℝ ↦ ((9 : ℝ) ^ k)⁻¹ * (x - y₀) ^ 2 := by
    ext x; rw [cantorWordMap_eq_cantorWordVal_add, h9]; dsimp only [y₀]
    field_simp [hpow_ne]; ring
  rw [hpt, integral_const_mul, integral_sq_sub_cantorMeasure y₀]
  have hy₀ : y₀ - 1 / 2 = (3 : ℝ) ^ k * (x₀ - cantorWordMap w (1 / 2)) := by
    rw [cantorWordMap_eq_cantorWordVal_add]; dsimp only [y₀]; field_simp [hpow_ne]; ring
  rw [hy₀, mul_pow, ← h9, mul_add, ← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul,
    sub_sq, sub_sq (cantorWordMap w (1 / 2)) x₀]
  ring

end Moments

end MeasureTheory
