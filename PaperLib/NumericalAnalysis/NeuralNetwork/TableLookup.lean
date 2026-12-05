module

public import PaperLib.NumericalAnalysis.NeuralNetwork.ReluArithmetic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Grid Discretization off a Trifling Set and Constant-Depth ReLU Table Lookup

This module constructs two core ingredients for minimax-optimal deep ReLU approximation:

1. **Grid discretization off a trifling set**: the 1D and `z`-dimensional trifling sets
   `triflingSet1D`, `triflingSet` with Lebesgue measure bounds `volume_triflingSet1D_le` and
   `volume_triflingSet_le`, the depth-2 stair network `ANN.stepCoordRelu`, and the depth-2
   multivariate grid-index and local-offset network `ANN.gridDiscretizeRelu` (with parameter count
   linear in `K`).
2. **Constant-depth exact `W × W` table lookup**: the depth-5 multi-output lookup network
   `ANN.multiTableLookupRelu` (`ℝ¹ → ℝ^M`, parameter count `O((M + 1) * W^2)`) and its scalar
   specialization `ANN.tableLookupRelu` (`ℝ¹ → ℝ¹`, hidden width `≤ 4 * W + 2`).

## Main declarations

- Unit cube and trifling sets: `NeuralNetwork.unitCube`, `NeuralNetwork.triflingSet1D`,
  `NeuralNetwork.volume_triflingSet1D_le`, `NeuralNetwork.triflingSet`,
  `NeuralNetwork.volume_triflingSet_le`, `NeuralNetwork.gridIdx`, `NeuralNetwork.flatGridIndex`,
  `NeuralNetwork.decodeGridIndex`.
- Discretization networks: `NeuralNetwork.ANN.stepCoordRelu`,
  `NeuralNetwork.ANN.realizeAt_stepCoordRelu`, `NeuralNetwork.ANN.gridDiscretizeRelu`,
  `NeuralNetwork.ANN.realizeAt_gridDiscretizeRelu`.
- Table-lookup networks: `NeuralNetwork.ANN.multiTableLookupRelu`,
  `NeuralNetwork.ANN.realizeAt_multiTableLookupRelu`, `NeuralNetwork.ANN.tableLookupRelu`,
  `NeuralNetwork.ANN.realizeAt_tableLookupRelu`.
-/

@[expose] public section

namespace NeuralNetwork

open MeasureTheory

/-! ### Grid Discretization off a Trifling Set -/

/-- One-dimensional trifling set `⋃_{r=1}^{K-1} (r / K - δ, r / K) ⊆ ℝ` where the continuous
piecewise-linear stair `stepCoordRelu` transitions between consecutive grid indices. -/
noncomputable def triflingSet1D (K : ℕ) (δ : ℝ) : Set ℝ :=
  ⋃ r ∈ Finset.Ico 1 K, Set.Ioo (((r : ℝ) / K) - δ) ((r : ℝ) / K)

lemma triflingSet1D_def (K : ℕ) (δ : ℝ) :
    triflingSet1D K δ = ⋃ r ∈ Finset.Ico 1 K, Set.Ioo (((r : ℝ) / K) - δ) ((r : ℝ) / K) := rfl

lemma measurableSet_triflingSet1D (K : ℕ) (δ : ℝ) : MeasurableSet (triflingSet1D K δ) :=
  Finset.measurableSet_biUnion _ fun _ _ ↦ measurableSet_Ioo

/-- Lebesgue measure of the 1D trifling set is at most `K * δ`. -/
theorem volume_triflingSet1D_le (K : ℕ) (δ : ℝ) :
    volume (triflingSet1D K δ) ≤ ENNReal.ofReal ((K : ℝ) * δ) := by
  calc volume (triflingSet1D K δ)
      ≤ ∑ r ∈ Finset.Ico 1 K, volume (Set.Ioo (((r : ℝ) / K) - δ) ((r : ℝ) / K)) :=
        measure_biUnion_finset_le _ _
    _ = ∑ _r ∈ Finset.Ico 1 K, ENNReal.ofReal δ := by
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [Real.volume_Ioo]; ring_nf
    _ = ((Finset.Ico 1 K).card : ENNReal) * ENNReal.ofReal δ := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (K : ENNReal) * ENNReal.ofReal δ := by
        gcongr
        have : (Finset.Ico 1 K).card ≤ K := by rw [Nat.card_Ico]; omega
        exact_mod_cast this
    _ = ENNReal.ofReal ((K : ℝ) * δ) := by
        rw [ENNReal.ofReal_mul (Nat.cast_nonneg K), ENNReal.ofReal_natCast]

/-- Clamped grid index `min (⌊K * t⌋₊) (K - 1)` mapping `[0, 1]` into `{0, ..., K - 1}`. -/
noncomputable def gridIdx (K : ℕ) (t : ℝ) : ℕ :=
  min (Nat.floor ((K : ℝ) * t)) (K - 1)

theorem gridIdx_def (K : ℕ) (t : ℝ) : gridIdx K t = min (Nat.floor ((K : ℝ) * t)) (K - 1) := rfl

lemma gridIdx_lt {K : ℕ} (hK : 1 ≤ K) (t : ℝ) : gridIdx K t < K := by
  rw [gridIdx_def]; omega

/-- Helper ramp `relu ((t - (a - δ)) / δ) - relu ((t - a) / δ)` transitioning from `0` to `1` on
`(a - δ, a)`. -/
private noncomputable def stepRamp (a δ t : ℝ) : ℝ :=
  relu ((t - (a - δ)) / δ) - relu ((t - a) / δ)

private lemma stepRamp_eq_zero {a δ t : ℝ} (hδ : 0 < δ) (ht : t ≤ a - δ) :
    stepRamp a δ t = 0 := by
  unfold stepRamp
  rw [relu_eq_zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (le_of_lt hδ)),
    relu_eq_zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (le_of_lt hδ)), sub_self]

private lemma stepRamp_eq_one {a δ t : ℝ} (hδ : 0 < δ) (ht : a ≤ t) :
    stepRamp a δ t = 1 := by
  have hδne : δ ≠ 0 := ne_of_gt hδ
  unfold stepRamp
  rw [relu_eq_self_of_nonneg (div_nonneg (by linarith) (le_of_lt hδ)),
    relu_eq_self_of_nonneg (div_nonneg (by linarith) (le_of_lt hδ))]
  field_simp; ring

private lemma sum_stepRamp_eq_gridIdx {K : ℕ} (hK : 1 ≤ K) {δ : ℝ} (hδ : 0 < δ)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) (htr : t ∉ triflingSet1D K δ) :
    ∑ r ∈ Finset.Ico 1 K, stepRamp ((r : ℝ) / K) δ t = (gridIdx K t : ℝ) := by
  have hKpos : (0 : ℝ) < K := by positivity
  set q : ℕ := gridIdx K t
  have hq_lt : q < K := gridIdx_lt hK t
  have hq_le : (q : ℝ) / K ≤ t := by
    rw [div_le_iff₀ hKpos, mul_comm]
    have hfl : (Nat.floor ((K : ℝ) * t) : ℝ) ≤ (K : ℝ) * t :=
      Nat.floor_le (mul_nonneg (le_of_lt hKpos) ht.1)
    have hqm : (q : ℝ) ≤ (Nat.floor ((K : ℝ) * t) : ℝ) := by exact_mod_cast min_le_left _ _
    linarith
  have ht_lt : ∀ r ∈ Finset.Ico 1 K, q < r → t ≤ (r : ℝ) / K - δ := fun r hr hqr ↦ by
    have hnot : t ∉ Set.Ioo (((r : ℝ) / K) - δ) ((r : ℝ) / K) := fun hmem ↦
      htr (Set.mem_biUnion hr hmem)
    have hr_gt : t < (r : ℝ) / K := by
      have hrK : r < K := (Finset.mem_Ico.mp hr).2
      have hq_eq : q = Nat.floor ((K : ℝ) * t) := by
        have hqdef : q = min (Nat.floor ((K : ℝ) * t)) (K - 1) := rfl
        omega
      rw [lt_div_iff₀ hKpos, mul_comm]
      have h1 : (K : ℝ) * t < (Nat.floor ((K : ℝ) * t) : ℝ) + 1 := Nat.lt_floor_add_one _
      have h2 : (Nat.floor ((K : ℝ) * t) : ℝ) + 1 ≤ (r : ℝ) := by
        exact_mod_cast (by omega : Nat.floor ((K : ℝ) * t) + 1 ≤ r)
      linarith
    by_contra hlt
    push Not at hlt
    exact hnot ⟨hlt, hr_gt⟩
  have hsplit : ∑ r ∈ Finset.Ico 1 K, stepRamp ((r : ℝ) / K) δ t =
      ∑ r ∈ Finset.Ico 1 K, if r ≤ q then (1 : ℝ) else 0 := by
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    split_ifs with hle
    · apply stepRamp_eq_one hδ
      exact le_trans (div_le_div_of_nonneg_right (by exact_mod_cast hle) (le_of_lt hKpos)) hq_le
    · exact stepRamp_eq_zero hδ (ht_lt r hr (by omega))
  rw [hsplit, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
    mul_one]
  have hfilt : (Finset.Ico 1 K).filter (fun r ↦ r ≤ q) = Finset.Ico 1 (q + 1) := by
    ext r; simp only [Finset.mem_filter, Finset.mem_Ico]; omega
  rw [hfilt, Nat.card_Ico]
  simp

lemma abs_sub_gridIdx_div_le {K : ℕ} (hK : 1 ≤ K) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    |t - (gridIdx K t : ℝ) / K| ≤ 1 / K := by
  have hKpos : (0 : ℝ) < K := by positivity
  set q : ℕ := gridIdx K t
  have hlo : (q : ℝ) / K ≤ t := by
    rw [div_le_iff₀ hKpos, mul_comm]
    have hfl : (Nat.floor ((K : ℝ) * t) : ℝ) ≤ (K : ℝ) * t :=
      Nat.floor_le (mul_nonneg (le_of_lt hKpos) ht.1)
    have hqm : (q : ℝ) ≤ (Nat.floor ((K : ℝ) * t) : ℝ) := by exact_mod_cast min_le_left _ _
    linarith
  have hhi : t ≤ ((q : ℝ) + 1) / K := by
    rw [le_div_iff₀ hKpos, mul_comm]
    by_cases htop : Nat.floor ((K : ℝ) * t) ≤ K - 1
    · have hq : q = Nat.floor ((K : ℝ) * t) := by dsimp only [q]; rw [gridIdx_def]; omega
      rw [hq]; exact le_of_lt (Nat.lt_floor_add_one _)
    · have hq : q = K - 1 := by dsimp only [q]; rw [gridIdx_def]; omega
      have hq1 : (q : ℝ) + 1 = (K : ℝ) := by rw [hq, Nat.cast_sub hK]; simp
      rw [hq1]; nlinarith [ht.2]
  rw [abs_of_nonneg (by linarith)]
  have : ((q : ℝ) + 1) / K - (q : ℝ) / K = 1 / K := by ring
  linarith

namespace ANN

/-- First affine layer of `stepCoordRelu K δ` with width `2 * (K - 1)` (at most `2 * K`). -/
noncomputable def stepCoordLayer₁ (K : ℕ) (δ : ℝ) : AffineLayer 1 (2 * (K - 1)) where
  weight := Matrix.of fun _ _ ↦ δ⁻¹
  bias := fun idx ↦
    let r : ℕ := idx.val / 2 + 1
    if idx.val % 2 = 0 then -((((r : ℝ) / K) - δ) / δ) else -(((r : ℝ) / K) / δ)

/-- Second affine layer of `stepCoordRelu K δ` summing the alternating ramp differences. -/
def stepCoordLayer₂ (K : ℕ) : AffineLayer (2 * (K - 1)) 1 where
  weight := Matrix.of fun _ idx ↦ if idx.val % 2 = 0 then 1 else -1
  bias := 0

/-- Depth-2 chain realizing the 1D grid step function `stepCoordRelu K δ`. -/
noncomputable def stepCoordChain (K : ℕ) (δ : ℝ) : ANNChain 1 1 :=
  ANNChain.cons (stepCoordLayer₁ K δ) (ANNChain.single (stepCoordLayer₂ K))

/-- Depth-2 ReLU network `stepCoordRelu K δ` of hidden width `2 * (K - 1) ≤ 2 * K` realizing
`t ↦ ∑_{r=1}^{K-1} (relu ((t - (r/K - δ))/δ) - relu ((t - r/K)/δ))`. -/
noncomputable def stepCoordRelu (K : ℕ) (δ : ℝ) : ANN :=
  ANN.mk 1 1 (stepCoordChain K δ)

@[simp, grind =] lemma inDim_stepCoordRelu (K : ℕ) (δ : ℝ) : (stepCoordRelu K δ).inDim = 1 := rfl

@[simp, grind =] lemma outDim_stepCoordRelu (K : ℕ) (δ : ℝ) : (stepCoordRelu K δ).outDim = 1 := rfl

@[simp, grind =] lemma length_stepCoordRelu (K : ℕ) (δ : ℝ) : (stepCoordRelu K δ).length = 2 := rfl

lemma maxHiddenWidth_stepCoordRelu (K : ℕ) (δ : ℝ) :
    (stepCoordRelu K δ).maxHiddenWidth = 2 * (K - 1) := by
  have hlen : (stepCoordRelu K δ).length = 2 := rfl
  rw [maxHiddenWidth_def, hlen]
  have hset : Finset.Ico 1 2 = {1} := by decide
  rw [hset, Finset.sup_singleton]; rfl

lemma maxHiddenWidth_stepCoordRelu_le (K : ℕ) (δ : ℝ) :
    (stepCoordRelu K δ).maxHiddenWidth ≤ 2 * K := by
  rw [maxHiddenWidth_stepCoordRelu]; omega

private lemma realize_stepCoordChain_eq_sum (K : ℕ) (δ : ℝ) (x : Fin 1 → ℝ) :
    (stepCoordChain K δ).realize relu x 0 =
      ∑ r ∈ Finset.Ico 1 K, stepRamp ((r : ℝ) / K) δ (x 0) := by
  rw [stepCoordChain, ANNChain.realize_cons, ANNChain.realize_single]
  simp only [stepCoordLayer₁, stepCoordLayer₂, AffineLayer.eval_def, Matrix.mulVec, dotProduct,
    Matrix.of_apply, Pi.add_apply, Pi.zero_apply, multidimAct_apply, Fin.sum_univ_one, add_zero]
  have hbij : ∀ (f : Fin (2 * (K - 1)) → ℝ),
      ∑ idx : Fin (2 * (K - 1)), f idx =
        ∑ j : Fin (K - 1),
          (f ⟨2 * j.val, by omega⟩ + f ⟨2 * j.val + 1, by omega⟩) := fun f ↦ by
    rw [← Equiv.sum_comp (finProdFinEquiv.trans (finCongr (Nat.mul_comm (K - 1) 2))),
      Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Fin.sum_univ_two]
    congr 1
    · congr 1; apply Fin.ext; simp [finProdFinEquiv_apply_val]
    · congr 1; apply Fin.ext; simp [finProdFinEquiv_apply_val, Nat.add_comm]
  rw [hbij]
  have hsum : ∑ j : Fin (K - 1),
      ((if (2 * j.val) % 2 = 0 then (1 : ℝ) else -1) *
          relu (δ⁻¹ * x 0 +
            if (2 * j.val) % 2 = 0 then -((((((2 * j.val) / 2 + 1 : ℕ) : ℝ) / K) - δ) / δ)
            else -(((((2 * j.val) / 2 + 1 : ℕ) : ℝ) / K) / δ)) +
        (if (2 * j.val + 1) % 2 = 0 then (1 : ℝ) else -1) *
          relu (δ⁻¹ * x 0 +
            if (2 * j.val + 1) % 2 = 0 then -((((((2 * j.val + 1) / 2 + 1 : ℕ) : ℝ) / K) - δ) / δ)
            else -(((((2 * j.val + 1) / 2 + 1 : ℕ) : ℝ) / K) / δ))) =
      ∑ j : Fin (K - 1), stepRamp (((j.val + 1 : ℕ) : ℝ) / K) δ (x 0) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have h0 : (2 * j.val) % 2 = 0 := by omega
    have h1 : (2 * j.val + 1) % 2 ≠ 0 := by omega
    have hd0 : (2 * j.val) / 2 = j.val := by omega
    have hd1 : (2 * j.val + 1) / 2 = j.val := by omega
    simp only [h0, h1, hd0, hd1, ↓reduceIte, one_mul, neg_mul, stepRamp]
    have ha : δ⁻¹ * x 0 + -(((((j.val + 1 : ℕ) : ℝ) / K) - δ) / δ) =
        (x 0 - ((((j.val + 1 : ℕ) : ℝ) / K) - δ)) / δ := by ring
    have hb : δ⁻¹ * x 0 + -((((j.val + 1 : ℕ) : ℝ) / K) / δ) =
        (x 0 - (((j.val + 1 : ℕ) : ℝ) / K)) / δ := by ring
    rw [ha, hb, ← sub_eq_add_neg]
  rw [hsum, Fin.sum_univ_eq_sum_range (fun j ↦ stepRamp (((j + 1 : ℕ) : ℝ) / K) δ (x 0))]
  cases K with
  | zero => simp
  | succ K' =>
    rw [Nat.succ_sub_one, Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [Nat.add_comm]

/-- Off `triflingSet1D K δ`, `ANN.stepCoordRelu K δ` evaluates identically to `gridIdx K t`. -/
theorem realizeAt_stepCoordRelu {K : ℕ} (hK : 1 ≤ K) {δ : ℝ} (hδ : 0 < δ) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) (htr : t ∉ triflingSet1D K δ) :
    (stepCoordRelu K δ).realizeAt relu (inDim_stepCoordRelu K δ) (outDim_stepCoordRelu K δ)
      ![t] 0 = (gridIdx K t : ℝ) := by
  change (stepCoordChain K δ).realize relu ![t] 0 = _
  rw [realize_stepCoordChain_eq_sum]
  exact sum_stepRamp_eq_gridIdx hK hδ ht htr

end ANN

/-- Unit cube `[0, 1]^z` in `EuclideanSpace ℝ (Fin z)`. -/
def unitCube (z : ℕ) : Set (EuclideanSpace ℝ (Fin z)) :=
  {x | ∀ i : Fin z, x i ∈ Set.Icc (0 : ℝ) 1}

lemma unitCube_def (z : ℕ) :
    unitCube z = {x : EuclideanSpace ℝ (Fin z) | ∀ i : Fin z, x i ∈ Set.Icc (0 : ℝ) 1} := rfl

@[simp] lemma mem_unitCube_iff {z : ℕ} {x : EuclideanSpace ℝ (Fin z)} :
    x ∈ unitCube z ↔ ∀ i : Fin z, x i ∈ Set.Icc (0 : ℝ) 1 := Iff.rfl

/-- `z`-dimensional trifling set `{x ∈ [0, 1]^z | ∃ i, x i ∈ triflingSet1D K δ}`. -/
noncomputable def triflingSet (z K : ℕ) (δ : ℝ) : Set (EuclideanSpace ℝ (Fin z)) :=
  unitCube z ∩ ⋃ i : Fin z, {x : EuclideanSpace ℝ (Fin z) | x i ∈ triflingSet1D K δ}

lemma triflingSet_def (z K : ℕ) (δ : ℝ) :
    triflingSet z K δ =
      unitCube z ∩ ⋃ i : Fin z, {x : EuclideanSpace ℝ (Fin z) | x i ∈ triflingSet1D K δ} := rfl

lemma triflingSet_subset_unitCube (z K : ℕ) (δ : ℝ) :
    triflingSet z K δ ⊆ unitCube z := Set.inter_subset_left

lemma measurableSet_unitCube (z : ℕ) : MeasurableSet (unitCube z) := by
  have heq : unitCube z =
      ⋂ i : Fin z, (fun x : EuclideanSpace ℝ (Fin z) ↦ x i) ⁻¹' Set.Icc 0 1 := by
    ext x; simp [unitCube]
  rw [heq]
  exact MeasurableSet.iInter fun i ↦
    measurableSet_Icc.preimage (PiLp.continuous_apply 2 (fun _ : Fin z ↦ ℝ) i).measurable

lemma measurableSet_triflingSet (z K : ℕ) (δ : ℝ) : MeasurableSet (triflingSet z K δ) := by
  refine (measurableSet_unitCube z).inter (MeasurableSet.iUnion fun i ↦ ?_)
  exact (measurableSet_triflingSet1D K δ).preimage
    (PiLp.continuous_apply 2 (fun _ : Fin z ↦ ℝ) i).measurable

/-- Lebesgue measure of the `z`-dimensional trifling set is at most `z * K * δ`. -/
theorem volume_triflingSet_le (z K : ℕ) (δ : ℝ) :
    volume (triflingSet z K δ) ≤ ENNReal.ofReal ((z : ℝ) * (K : ℝ) * δ) := by
  have hsub : triflingSet z K δ ⊆
      ⋃ i : Fin z, {x : EuclideanSpace ℝ (Fin z) |
        x i ∈ triflingSet1D K δ ∧ ∀ j : Fin z, j ≠ i → x j ∈ Set.Icc (0 : ℝ) 1} := by
    intro x ⟨hxc, hxu⟩
    rcases Set.mem_iUnion.mp hxu with ⟨i, hi⟩
    exact Set.mem_iUnion.mpr ⟨i, hi, fun j _ ↦ hxc j⟩
  have hpiece : ∀ i : Fin z,
      volume {x : EuclideanSpace ℝ (Fin z) |
        x i ∈ triflingSet1D K δ ∧ ∀ j : Fin z, j ≠ i → x j ∈ Set.Icc (0 : ℝ) 1} ≤
      ENNReal.ofReal ((K : ℝ) * δ) := fun i ↦ by
    let S : Fin z → Set ℝ := fun j ↦ if j = i then triflingSet1D K δ else Set.Icc (0 : ℝ) 1
    have hpre : {x : EuclideanSpace ℝ (Fin z) |
        x i ∈ triflingSet1D K δ ∧ ∀ j : Fin z, j ≠ i → x j ∈ Set.Icc (0 : ℝ) 1} =
        (@WithLp.ofLp 2 (Fin z → ℝ)) ⁻¹' (Set.univ.pi S) := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies, S]
      constructor
      · rintro ⟨hi, hrest⟩ j; split_ifs with hji
        · subst hji; exact hi
        · exact hrest j hji
      · intro hall; refine ⟨by simpa using hall i, fun j hji ↦ by simpa [hji] using hall j⟩
    rw [hpre, (PiLp.volume_preserving_ofLp (Fin z)).measure_preimage
      (MeasurableSet.univ_pi fun j ↦ by
        dsimp [S]; split_ifs
        · exact measurableSet_triflingSet1D K δ
        · exact measurableSet_Icc).nullMeasurableSet,
      MeasureTheory.volume_pi_pi]
    rw [Fintype.prod_eq_single i (fun j hji ↦ by simp [S, hji])]
    simp only [S, ↓reduceIte]
    exact volume_triflingSet1D_le K δ
  calc volume (triflingSet z K δ)
      ≤ volume (⋃ i : Fin z, {x : EuclideanSpace ℝ (Fin z) |
          x i ∈ triflingSet1D K δ ∧ ∀ j : Fin z, j ≠ i → x j ∈ Set.Icc (0 : ℝ) 1}) :=
        measure_mono hsub
    _ ≤ ∑ i : Fin z, volume {x : EuclideanSpace ℝ (Fin z) |
          x i ∈ triflingSet1D K δ ∧ ∀ j : Fin z, j ≠ i → x j ∈ Set.Icc (0 : ℝ) 1} :=
        measure_iUnion_fintype_le _ _
    _ ≤ ∑ _i : Fin z, ENNReal.ofReal ((K : ℝ) * δ) := Finset.sum_le_sum fun i _ ↦ hpiece i
    _ = (z : ENNReal) * ENNReal.ofReal ((K : ℝ) * δ) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    _ = ENNReal.ofReal ((z : ℝ) * (K : ℝ) * δ) := by
        rw [mul_assoc, ENNReal.ofReal_mul (Nat.cast_nonneg z), ENNReal.ofReal_natCast]

/-- Base-`K` flat grid index `∑ i : Fin z, q i * K ^ i.val` in `{0, ..., K^z - 1}`. -/
def flatGridIndex {z : ℕ} (K : ℕ) (q : Fin z → ℕ) : ℕ :=
  ∑ i : Fin z, q i * K ^ i.val

theorem flatGridIndex_def {z : ℕ} (K : ℕ) (q : Fin z → ℕ) :
    flatGridIndex K q = ∑ i : Fin z, q i * K ^ i.val := rfl

lemma flatGridIndex_lt {z K : ℕ} {q : Fin z → ℕ} (hq : ∀ i, q i < K) :
    flatGridIndex K q < K ^ z := by
  induction z with
  | zero => simp [flatGridIndex_def]
  | succ z ih =>
    have hq' : ∀ i : Fin z, q i.castSucc < K := fun i ↦ hq i.castSucc
    have hrec : flatGridIndex K q =
        flatGridIndex K (fun i : Fin z ↦ q i.castSucc) + q (Fin.last z) * K ^ z := by
      rw [flatGridIndex_def, flatGridIndex_def, Fin.sum_univ_castSucc]; simp
    rw [hrec]
    have h1 := ih hq'
    have h2 : q (Fin.last z) + 1 ≤ K := hq (Fin.last z)
    calc flatGridIndex K (fun i : Fin z ↦ q i.castSucc) + q (Fin.last z) * K ^ z
        < K ^ z + q (Fin.last z) * K ^ z := Nat.add_lt_add_right h1 _
      _ = (q (Fin.last z) + 1) * K ^ z := by ring
      _ ≤ K * K ^ z := Nat.mul_le_mul_right _ h2
      _ = K ^ (z + 1) := by rw [pow_succ']

/-- Decode a flat index `n : ℕ` back into its `z` base-`K` digits. -/
def decodeGridIndex (z K n : ℕ) (i : Fin z) : ℕ :=
  (n / K ^ i.val) % K

theorem decodeGridIndex_def (z K n : ℕ) (i : Fin z) :
    decodeGridIndex z K n i = (n / K ^ i.val) % K := rfl

lemma decodeGridIndex_flatGridIndex {z K : ℕ} {q : Fin z → ℕ} (hq : ∀ i, q i < K) (i : Fin z) :
    decodeGridIndex z K (flatGridIndex K q) i = q i := by
  induction z with
  | zero => exact Fin.elim0 i
  | succ z ih =>
    have hKpos : 0 < K := Nat.pos_of_ne_zero (by intro h0; have := hq i; omega)
    have hrec : flatGridIndex K q =
        flatGridIndex K (fun j : Fin z ↦ q j.castSucc) + q (Fin.last z) * K ^ z := by
      rw [flatGridIndex_def, flatGridIndex_def, Fin.sum_univ_castSucc]; simp
    have hlt := flatGridIndex_lt (q := fun j : Fin z ↦ q j.castSucc) (fun j ↦ hq j.castSucc)
    refine Fin.lastCases ?_ (fun i' ↦ ?_) i
    · rw [decodeGridIndex_def]
      rw [hrec, Fin.val_last, Nat.add_mul_div_right _ _ (pow_pos hKpos z),
        Nat.div_eq_of_lt hlt, zero_add, Nat.mod_eq_of_lt (hq (Fin.last z))]
    · rw [decodeGridIndex_def]
      have hdiv : K ^ z = K ^ (i' : ℕ) * K ^ (z - (i' : ℕ)) := by
        rw [← pow_add, Nat.add_sub_of_le (le_of_lt i'.isLt)]
      have hmod1 : K ^ (z - (i' : ℕ)) = K * K ^ (z - (i' : ℕ) - 1) := by
        have hpos : 1 ≤ z - (i' : ℕ) := by omega
        conv_lhs => rw [← Nat.sub_add_cancel hpos, pow_succ']
      rw [hrec, Fin.val_castSucc, hdiv, ← mul_assoc, mul_comm (q (Fin.last z)), mul_assoc,
        Nat.add_mul_div_left _ _ (pow_pos hKpos _), hmod1, ← mul_assoc, mul_comm (q (Fin.last z)),
        mul_assoc, Nat.add_mul_mod_self_left]
      exact ih (fun j ↦ hq j.castSucc) i'

namespace ANN

/-- Depth-2 grid discretization chain `ℝ^z → ℝ^{z + 1}` mapping `x` to `(idx, x - c(x))`, where
`idx = flatGridIndex K (gridIdx K ∘ x)` and `c(x)_i = gridIdx K (x_i) / K`, with hidden width
`2 * z * (K - 1) + 2 * z ≤ 2 * z * K`. -/
noncomputable def gridDiscretizeChain (z K : ℕ) (δ : ℝ) : ANNChain z (z + 1) :=
  let hW : ℕ := z * (2 * (K - 1)) + z * 2
  let L₁ : AffineLayer z hW :=
    { weight := Matrix.of fun row col ↦
        Fin.addCases
          (fun a ↦
            let p := finProdFinEquiv.symm a
            if p.1 = col then δ⁻¹ else 0)
          (fun b ↦
            let p := finProdFinEquiv.symm b
            if p.1 = col then (if p.2 = (0 : Fin 2) then 1 else -1) else 0)
          row
      bias := fun row ↦
        Fin.addCases
          (fun a ↦
            let p := finProdFinEquiv.symm a
            (stepCoordLayer₁ K δ).bias p.2)
          (fun _ ↦ 0)
          row }
  let L₂ : AffineLayer hW (z + 1) :=
    { weight := Matrix.of fun out row ↦
        Fin.cases
          (Fin.addCases
            (fun a ↦
              let p := finProdFinEquiv.symm a
              ((K : ℝ) ^ p.1.val) * (stepCoordLayer₂ K).weight 0 p.2)
            (fun _ ↦ 0)
            row)
          (fun j ↦
            Fin.addCases
              (fun a ↦
                let p := finProdFinEquiv.symm a
                if p.1 = j then -(K : ℝ)⁻¹ * (stepCoordLayer₂ K).weight 0 p.2 else 0)
              (fun b ↦
                let p := finProdFinEquiv.symm b
                if p.1 = j then (if p.2 = (0 : Fin 2) then 1 else -1) else 0)
              row)
          out
      bias := 0 }
  ANNChain.cons L₁ (ANNChain.single L₂)

/-- Depth-2 grid discretization ReLU network `ℝ^z → ℝ^{z + 1}` with hidden width `2 * z * K` and
parameter count linear in `K`: `paramCount ≤ 4 * z * (z + 1) * K + (z + 1)`. -/
noncomputable def gridDiscretizeRelu (z K : ℕ) (δ : ℝ) : ANN :=
  ANN.mk z (z + 1) (gridDiscretizeChain z K δ)

@[simp, grind =] lemma inDim_gridDiscretizeRelu (z K : ℕ) (δ : ℝ) :
    (gridDiscretizeRelu z K δ).inDim = z := rfl

@[simp, grind =] lemma outDim_gridDiscretizeRelu (z K : ℕ) (δ : ℝ) :
    (gridDiscretizeRelu z K δ).outDim = z + 1 := rfl

@[simp, grind =] lemma length_gridDiscretizeRelu (z K : ℕ) (δ : ℝ) :
    (gridDiscretizeRelu z K δ).length = 2 := rfl

lemma maxHiddenWidth_gridDiscretizeRelu_le {z K : ℕ} (hK : 1 ≤ K) (δ : ℝ) :
    (gridDiscretizeRelu z K δ).maxHiddenWidth ≤ 2 * z * K := by
  have hlen : (gridDiscretizeRelu z K δ).length = 2 := rfl
  rw [maxHiddenWidth_def, hlen]
  have hset : Finset.Ico 1 2 = {1} := by decide
  rw [hset, Finset.sup_singleton]
  change z * (2 * (K - 1)) + z * 2 ≤ 2 * z * K
  have : 2 * (K - 1) + 2 = 2 * K := by omega
  nlinarith

lemma paramCount_gridDiscretizeRelu_le {z K : ℕ} (hK : 1 ≤ K) (δ : ℝ) :
    (gridDiscretizeRelu z K δ).paramCount ≤ 4 * z * (z + 1) * K + (z + 1) := by
  have hlen : (gridDiscretizeRelu z K δ).hiddenLength = 1 := rfl
  have hgen := (gridDiscretizeRelu z K δ).paramCount_le_of_maxHiddenWidth_gen (by omega)
  have hw := maxHiddenWidth_gridDiscretizeRelu_le (z := z) hK δ
  rw [hlen, inDim_gridDiscretizeRelu, outDim_gridDiscretizeRelu] at hgen
  simp only [Nat.sub_self, mul_zero, add_zero] at hgen
  nlinarith

/-- Off `triflingSet z K δ`, `gridDiscretizeRelu z K δ` computes the exact flat cell index in
coordinate `0` and the exact local offset `x j - gridIdx K (x j) / K` in coordinate `j.succ`. -/
theorem realizeAt_gridDiscretizeRelu {z K : ℕ} (hK : 1 ≤ K) {δ : ℝ} (hδ : 0 < δ)
    (x : EuclideanSpace ℝ (Fin z)) (hx : x ∈ unitCube z) (htr : x ∉ triflingSet z K δ) :
    (gridDiscretizeRelu z K δ).realizeAt relu (inDim_gridDiscretizeRelu z K δ)
        (outDim_gridDiscretizeRelu z K δ) x.ofLp 0 =
      (flatGridIndex K (fun i ↦ gridIdx K (x i)) : ℝ) ∧
    ∀ j : Fin z,
      (gridDiscretizeRelu z K δ).realizeAt relu (inDim_gridDiscretizeRelu z K δ)
          (outDim_gridDiscretizeRelu z K δ) x.ofLp j.succ =
        x j - (gridIdx K (x j) : ℝ) / K := by
  have hnot1 : ∀ i : Fin z, x i ∉ triflingSet1D K δ := fun i hi ↦
    htr ⟨hx, Set.mem_iUnion.mpr ⟨i, hi⟩⟩
  have hstep : ∀ i : Fin z,
      ∑ k : Fin (2 * (K - 1)),
        (stepCoordLayer₂ K).weight 0 k *
          relu (δ⁻¹ * x i + (stepCoordLayer₁ K δ).bias k) =
      (gridIdx K (x i) : ℝ) := fun i ↦ by
    have h1 := realizeAt_stepCoordRelu hK hδ (hx i) (hnot1 i)
    have h2 : (stepCoordChain K δ).realize relu ![x i] 0 =
        ∑ k : Fin (2 * (K - 1)),
          (stepCoordLayer₂ K).weight 0 k *
            relu (δ⁻¹ * x i + (stepCoordLayer₁ K δ).bias k) := by
      rw [stepCoordChain, ANNChain.realize_cons, ANNChain.realize_single]
      simp only [AffineLayer.eval_def, Matrix.mulVec, dotProduct, stepCoordLayer₁, stepCoordLayer₂,
        Matrix.of_apply, Pi.add_apply, Pi.zero_apply, multidimAct_apply, Fin.sum_univ_one,
        Matrix.cons_val_zero, add_zero]
    rw [← h2]; exact h1
  change (gridDiscretizeChain z K δ).realize relu x.ofLp 0 = _ ∧
    ∀ j : Fin z, (gridDiscretizeChain z K δ).realize relu x.ofLp j.succ = _
  constructor
  · rw [gridDiscretizeChain, ANNChain.realize_cons, ANNChain.realize_single]
    simp only [AffineLayer.eval_def, Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.add_apply,
      Pi.zero_apply, multidimAct_apply, Fin.sum_univ_add, Fin.cases_zero, Fin.addCases_left,
      Fin.addCases_right, zero_mul, Finset.sum_const_zero, add_zero]
    rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
    simp only [Equiv.symm_apply_apply]
    have hinner : ∀ i : Fin z,
        ∑ k : Fin (2 * (K - 1)),
          ((K : ℝ) ^ i.val * (stepCoordLayer₂ K).weight 0 k) *
            relu ((∑ c : Fin z, (if i = c then δ⁻¹ else 0) * x.ofLp c) +
              (stepCoordLayer₁ K δ).bias k) =
        (gridIdx K (x i) : ℝ) * (K : ℝ) ^ i.val := fun i ↦ by
      have hs : ∑ c : Fin z, (if i = c then δ⁻¹ else 0) * x.ofLp c = δ⁻¹ * x i := by
        simp [Finset.sum_ite_eq]
      simp_rw [hs, mul_assoc]
      rw [← Finset.mul_sum, hstep i, mul_comm]
    simp_rw [hinner]
    rw [flatGridIndex_def]; push_cast; rfl
  · intro j
    rw [gridDiscretizeChain, ANNChain.realize_cons, ANNChain.realize_single]
    simp only [AffineLayer.eval_def, Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.add_apply,
      Pi.zero_apply, multidimAct_apply, Fin.sum_univ_add, Fin.cases_succ, Fin.addCases_left,
      Fin.addCases_right, add_zero]
    rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type,
      ← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
    simp only [Equiv.symm_apply_apply]
    have hleft :
        ∑ i : Fin z, ∑ k : Fin (2 * (K - 1)),
          (if i = j then -(K : ℝ)⁻¹ * (stepCoordLayer₂ K).weight 0 k else 0) *
            relu ((∑ c : Fin z, (if i = c then δ⁻¹ else 0) * x.ofLp c) +
              (stepCoordLayer₁ K δ).bias k) =
        -((gridIdx K (x j) : ℝ) / K) := by
      rw [Finset.sum_eq_single j]
      · simp only [↓reduceIte]
        have hs : ∑ c : Fin z, (if j = c then δ⁻¹ else 0) * x.ofLp c = δ⁻¹ * x j := by
          simp [Finset.sum_ite_eq]
        simp_rw [hs, mul_assoc]
        rw [← Finset.mul_sum, hstep j]; ring
      · intro i _ hij; simp [hij]
      · intro hj; exact (hj (Finset.mem_univ j)).elim
    have hright :
        ∑ i : Fin z, ∑ b : Fin 2,
          (if i = j then (if b = (0 : Fin 2) then (1 : ℝ) else -1) else 0) *
            relu (∑ c : Fin z,
              (if i = c then (if b = (0 : Fin 2) then (1 : ℝ) else -1) else 0) * x.ofLp c) =
        x j := by
      rw [Finset.sum_eq_single j]
      · simp only [↓reduceIte, Fin.sum_univ_two, Fin.isValue, Fin.one_eq_zero_iff, Nat.reduceEqDiff]
        have hs0 : ∑ c : Fin z, (if j = c then (1 : ℝ) else 0) * x.ofLp c = x j := by
          simp [Finset.sum_ite_eq]
        have hs1 : ∑ c : Fin z, (if j = c then (-1 : ℝ) else 0) * x.ofLp c = -x j := by
          simp [Finset.sum_ite_eq]
        rw [hs0, hs1, one_mul, neg_one_mul, ← sub_eq_add_neg, relu_sub_relu_neg]
      · intro i _ hij; simp [hij]
      · intro hj; exact (hj (Finset.mem_univ j)).elim
    rw [hleft, hright]; ring

end ANN

/-! ### Exact Constant-Depth `W × W` Table-Lookup Network -/

private lemma int_interval_indicator {a b n : ℕ} (hab : a ≤ b) :
    relu ((n : ℝ) - ((a : ℝ) - 1)) - relu ((n : ℝ) - (a : ℝ)) -
      relu ((n : ℝ) - (b : ℝ)) + relu ((n : ℝ) - ((b : ℝ) + 1)) =
      if a ≤ n ∧ n ≤ b then 1 else 0 := by
  have hab' : (a : ℝ) ≤ (b : ℝ) := by exact_mod_cast hab
  by_cases h1 : n < a
  · have h1r : (n : ℝ) ≤ (a : ℝ) - 1 := by
      have : (n : ℝ) + 1 ≤ (a : ℝ) := by exact_mod_cast h1
      linarith
    have hnot : ¬ (a ≤ n ∧ n ≤ b) := by omega
    simp only [hnot, ↓reduceIte]
    rw [relu_eq_zero_of_nonpos (by linarith), relu_eq_zero_of_nonpos (by linarith),
      relu_eq_zero_of_nonpos (by linarith), relu_eq_zero_of_nonpos (by linarith)]
    ring
  · by_cases h2 : n ≤ b
    · have ha : (a : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : a ≤ n)
      have hb : (n : ℝ) ≤ (b : ℝ) := by exact_mod_cast h2
      have hmem : a ≤ n ∧ n ≤ b := ⟨by omega, h2⟩
      simp only [hmem, and_self, ↓reduceIte]
      rw [relu_eq_self_of_nonneg (by linarith),
        relu_eq_self_of_nonneg (by linarith), relu_eq_zero_of_nonpos (by linarith),
        relu_eq_zero_of_nonpos (by linarith)]
      ring
    · have ha : (a : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : a ≤ n)
      have hb1 : (b : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast (by omega : b + 1 ≤ n)
      have hnot : ¬ (a ≤ n ∧ n ≤ b) := by omega
      simp only [hnot, ↓reduceIte]
      rw [relu_eq_self_of_nonneg (by linarith),
        relu_eq_self_of_nonneg (by linarith), relu_eq_self_of_nonneg (by linarith),
        relu_eq_self_of_nonneg (by linarith)]
      ring

private lemma int_point_indicator (b n : ℕ) :
    relu ((n : ℝ) - ((b : ℝ) - 1)) - 2 * relu ((n : ℝ) - (b : ℝ)) +
      relu ((n : ℝ) - ((b : ℝ) + 1)) = if n = b then 1 else 0 := by
  have h := int_interval_indicator (a := b) (b := b) (n := n) le_rfl
  have heq : (b ≤ n ∧ n ≤ b) ↔ n = b := by omega
  simp only [heq] at h
  linarith

namespace ANN

/-- Constant-depth (`length = 5`) multi-output `W × W` table-lookup chain `ℝ¹ → ℝ^M`.
Given `W ≥ 1`, `C ≥ 0`, and `M` tables `T : Fin M → Fin W → Fin W → ℝ` with `|T r i j| ≤ C`,
this chain shares the `O(W)`-wide row/column one-hot decoders across all `M` outputs, achieving
hidden widths `4 * W + 2`, `W + 2`, `4 * W`, and `M * W`, hence `paramCount = O((M + 1) * W^2)`! -/
def multiTableLookupChain {W M : ℕ} (C : ℝ) (T : Fin M → Fin W → Fin W → ℝ) : ANNChain 1 M :=
  -- Layer 1: 1 → 4 * W + 2 (4 ReLUs per row block a : Fin W, plus +idx, -idx)
  let L₁ : AffineLayer 1 (W * 4 + 2) :=
    { weight := Matrix.of fun row _ ↦
        Fin.addCases (fun _ ↦ 1) (fun c ↦ if c = (0 : Fin 2) then 1 else -1) row
      bias := fun row ↦
        Fin.addCases
          (fun a4 ↦
            let p := finProdFinEquiv.symm a4
            let lo : ℝ := ((p.1.val * W : ℕ) : ℝ)
            let hi : ℝ := (((p.1.val + 1) * W - 1 : ℕ) : ℝ)
            if p.2 = (0 : Fin 4) then -(lo - 1)
            else if p.2 = 1 then -lo
            else if p.2 = 2 then -hi
            else -(hi + 1))
          (fun _ ↦ 0)
          row }
  -- Layer 2: 4 * W + 2 → W + 2 (outputs (e_i(0),...,e_i(W-1), j, -j) where j = idx - ∑ a W e_i(a))
  let L₂ : AffineLayer (W * 4 + 2) (W + 2) :=
    { weight := Matrix.of fun out row ↦
        Fin.addCases
          (fun a ↦
            Fin.addCases
              (fun a4 ↦
                let p := finProdFinEquiv.symm a4
                if p.1 = a then
                  (if p.2 = (0 : Fin 4) then 1 else if p.2 = 1 then -1
                    else if p.2 = 2 then -1 else 1)
                else 0)
              (fun _ ↦ 0)
              row)
          (fun c ↦
            let s : ℝ := if c = (0 : Fin 2) then 1 else -1
            Fin.addCases
              (fun a4 ↦
                let p := finProdFinEquiv.symm a4
                let w : ℝ :=
                  if p.2 = (0 : Fin 4) then 1 else if p.2 = 1 then -1
                  else if p.2 = 2 then -1 else 1;
                -(s * ((p.1.val * W : ℕ) : ℝ) * w))
              (fun d ↦ s * (if d = (0 : Fin 2) then 1 else -1))
              row)
          out
      bias := 0 }
  -- Layer 3: W + 2 → W + 3 * W (passes e_i(a) ≥ 0, computes 3 ReLUs per column b : Fin W)
  let L₃ : AffineLayer (W + 2) (W + W * 3) :=
    { weight := Matrix.of fun out inp ↦
        Fin.addCases
          (fun a ↦ Fin.addCases (fun a' ↦ if a' = a then 1 else 0) (fun _ ↦ 0) inp)
          (fun _ ↦
            Fin.addCases (fun _ ↦ 0) (fun c ↦ if c = (0 : Fin 2) then 1 else -1) inp)
          out
      bias := fun out ↦
        Fin.addCases
          (fun _ ↦ 0)
          (fun b3 ↦
            let p := finProdFinEquiv.symm b3
            let b : ℝ := (p.1.val : ℝ)
            if p.2 = (0 : Fin 3) then -(b - 1) else if p.2 = 1 then -b else -(b + 1))
          out }
  -- Layer 4: W + 3 * W → M * W
  -- computes g_{r, a} = relu(∑_b (T r a b + C) e_j(b) + 2C e_i(a) - 2C)
  let L₄ : AffineLayer (W + W * 3) (M * W) :=
    { weight := Matrix.of fun ra inp ↦
        let p := finProdFinEquiv.symm ra
        let r : Fin M := p.1
        let a : Fin W := p.2
        Fin.addCases
          (fun a' ↦ if a' = a then 2 * C else 0)
          (fun b3 ↦
            let q := finProdFinEquiv.symm b3
            let w : ℝ := if q.2 = (0 : Fin 3) then 1 else if q.2 = 1 then -2 else 1
            (T r a q.1 + C) * w)
          inp
      bias := fun _ ↦ -(2 * C) }
  -- Layer 5: M * W → M (sums g_{r, a} over a : Fin W and subtracts C)
  let L₅ : AffineLayer (M * W) M :=
    { weight := Matrix.of fun r ra ↦
        let p := finProdFinEquiv.symm ra
        if p.1 = r then 1 else 0
      bias := fun _ ↦ -C }
  ANNChain.cons L₁ (ANNChain.cons L₂ (ANNChain.cons L₃ (ANNChain.cons L₄ (ANNChain.single L₅))))

/-- Constant-depth (`length = 5`) multi-output `W × W` table-lookup ReLU network `ℝ¹ → ℝ^M`. -/
def multiTableLookupRelu {W M : ℕ} (C : ℝ) (T : Fin M → Fin W → Fin W → ℝ) : ANN :=
  ANN.mk 1 M (multiTableLookupChain C T)

@[simp, grind =] lemma inDim_multiTableLookupRelu {W M : ℕ} (C : ℝ)
    (T : Fin M → Fin W → Fin W → ℝ) : (multiTableLookupRelu C T).inDim = 1 := rfl

@[simp, grind =] lemma outDim_multiTableLookupRelu {W M : ℕ} (C : ℝ)
    (T : Fin M → Fin W → Fin W → ℝ) : (multiTableLookupRelu C T).outDim = M := rfl

@[simp, grind =] lemma length_multiTableLookupRelu {W M : ℕ} (C : ℝ)
    (T : Fin M → Fin W → Fin W → ℝ) : (multiTableLookupRelu C T).length = 5 := rfl

lemma maxHiddenWidth_multiTableLookupRelu_le {W M : ℕ} (C : ℝ)
    (T : Fin M → Fin W → Fin W → ℝ) :
    (multiTableLookupRelu C T).maxHiddenWidth ≤ (M + 4) * W + 2 := by
  rw [maxHiddenWidth_le_iff]; intro k hk₁ hk₂
  rw [length_multiTableLookupRelu] at hk₂
  have hk : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
  rcases hk with rfl | rfl | rfl | rfl
  · change W * 4 + 2 ≤ _; nlinarith
  · change W + 2 ≤ _; nlinarith
  · change W + W * 3 ≤ _; nlinarith
  · change M * W ≤ _; nlinarith

lemma paramCount_multiTableLookupRelu_le {W M : ℕ} (C : ℝ)
    (T : Fin M → Fin W → Fin W → ℝ) :
    (multiTableLookupRelu C T).paramCount ≤
      (4 * M + 8) * W ^ 2 + (M ^ 2 + M + 32) * W + (M + 10) := by
  have hpc : (multiTableLookupRelu C T).paramCount =
      (W * 4 + 2) * (1 + 1) + ((W + 2) * (W * 4 + 2 + 1) +
        ((W + W * 3) * (W + 2 + 1) + ((M * W) * (W + W * 3 + 1) + M * (M * W + 1)))) := rfl
  rw [hpc]
  nlinarith

/-- Exact realization of `multiTableLookupRelu C T` on every integer index `i * W + j` when
`∀ r a b, |T r a b| ≤ C`. -/
theorem realizeAt_multiTableLookupRelu {W M : ℕ} {C : ℝ}
    (T : Fin M → Fin W → Fin W → ℝ) (hT : ∀ r a b, |T r a b| ≤ C)
    (i j : Fin W) (r : Fin M) :
    (multiTableLookupRelu C T).realizeAt relu (inDim_multiTableLookupRelu C T)
        (outDim_multiTableLookupRelu C T) ![((i.val * W + j.val : ℕ) : ℝ)] r =
      T r i j := by
  have hWpos : 0 < W := Nat.pos_of_ne_zero (by intro h0; have := i.isLt; omega)
  set n : ℕ := i.val * W + j.val
  set x : Fin 1 → ℝ := ![(n : ℝ)]
  -- Layer 1 output after ReLU:
  let h1 : Fin (W * 4 + 2) → ℝ :=
    Fin.append
      (fun a4 ↦
        let p := finProdFinEquiv.symm a4
        let lo : ℝ := ((p.1.val * W : ℕ) : ℝ)
        let hi : ℝ := (((p.1.val + 1) * W - 1 : ℕ) : ℝ)
        relu ((n : ℝ) + (if p.2 = (0 : Fin 4) then -(lo - 1)
          else if p.2 = 1 then -lo else if p.2 = 2 then -hi else -(hi + 1))))
      (fun c ↦ relu (if c = (0 : Fin 2) then (n : ℝ) else -(n : ℝ)))
  have hrow_ind : ∀ a : Fin W,
      ∑ k : Fin 4,
        (if k = (0 : Fin 4) then (1 : ℝ) else if k = 1 then -1
          else if k = 2 then -1 else 1) *
        h1 (Fin.castAdd 2 (finProdFinEquiv (a, k))) =
      if a = i then 1 else 0 := fun a ↦ by
    have hab : a.val * W ≤ (a.val + 1) * W - 1 := by
      have : (a.val + 1) * W = a.val * W + W := by ring
      omega
    have hiff : (a.val * W ≤ n ∧ n ≤ (a.val + 1) * W - 1) ↔ a = i := by
      constructor
      · intro ⟨hlo, hhi⟩
        apply Fin.ext
        have hlt : j.val < W := j.isLt
        have : (a.val + 1) * W = a.val * W + W := by ring
        have h1 : a.val * W ≤ i.val * W + j.val := hlo
        have h2 : i.val * W + j.val < (a.val + 1) * W := by omega
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt' | hgt'
        · have : (a.val + 1) * W ≤ i.val * W := Nat.mul_le_mul_right W hlt'
          omega
        · have : (i.val + 1) * W ≤ a.val * W := Nat.mul_le_mul_right W hgt'
          have : (i.val + 1) * W = i.val * W + W := by ring
          omega
      · rintro rfl
        have hlt : j.val < W := j.isLt
        have : (a.val + 1) * W = a.val * W + W := by ring
        omega
    simp only [h1, Fin.append_left, Equiv.symm_apply_apply, Fin.sum_univ_four, Fin.isValue,
      ↓reduceIte, Fin.reduceEq, one_mul, neg_one_mul, ← sub_eq_add_neg]
    have hint := int_interval_indicator (n := n) hab
    simp only [hiff] at hint
    linarith
  -- Connect layers explicitly by defining the 5 layers of `multiTableLookupChain`
  change (multiTableLookupChain C T).realize relu x r = T r i j
  unfold multiTableLookupChain
  simp only [ANNChain.realize_cons, ANNChain.realize_single]
  -- Layer 1 output after ReLU:
  let L₁ : AffineLayer 1 (W * 4 + 2) :=
    { weight := Matrix.of fun row _ ↦
        Fin.addCases (fun _ ↦ 1) (fun c ↦ if c = (0 : Fin 2) then 1 else -1) row
      bias := fun row ↦
        Fin.addCases
          (fun a4 ↦
            let p := finProdFinEquiv.symm a4
            let lo : ℝ := ((p.1.val * W : ℕ) : ℝ)
            let hi : ℝ := (((p.1.val + 1) * W - 1 : ℕ) : ℝ)
            if p.2 = (0 : Fin 4) then -(lo - 1)
            else if p.2 = 1 then -lo
            else if p.2 = 2 then -hi
            else -(hi + 1))
          (fun _ ↦ 0)
          row }
  let L₂ : AffineLayer (W * 4 + 2) (W + 2) :=
    { weight := Matrix.of fun out row ↦
        Fin.addCases
          (fun a ↦
            Fin.addCases
              (fun a4 ↦
                let p := finProdFinEquiv.symm a4
                if p.1 = a then
                  (if p.2 = (0 : Fin 4) then 1 else if p.2 = 1 then -1
                    else if p.2 = 2 then -1 else 1)
                else 0)
              (fun _ ↦ 0)
              row)
          (fun c ↦
            let s : ℝ := if c = (0 : Fin 2) then 1 else -1
            Fin.addCases
              (fun a4 ↦
                let p := finProdFinEquiv.symm a4
                let w : ℝ :=
                  if p.2 = (0 : Fin 4) then 1 else if p.2 = 1 then -1
                  else if p.2 = 2 then -1 else 1;
                -(s * ((p.1.val * W : ℕ) : ℝ) * w))
              (fun d ↦ s * (if d = (0 : Fin 2) then 1 else -1))
              row)
          out
      bias := 0 }
  let L₃ : AffineLayer (W + 2) (W + W * 3) :=
    { weight := Matrix.of fun out inp ↦
        Fin.addCases
          (fun a ↦ Fin.addCases (fun a' ↦ if a' = a then 1 else 0) (fun _ ↦ 0) inp)
          (fun _ ↦
            Fin.addCases (fun _ ↦ 0) (fun c ↦ if c = (0 : Fin 2) then 1 else -1) inp)
          out
      bias := fun out ↦
        Fin.addCases
          (fun _ ↦ 0)
          (fun b3 ↦
            let p := finProdFinEquiv.symm b3
            let b : ℝ := (p.1.val : ℝ)
            if p.2 = (0 : Fin 3) then -(b - 1) else if p.2 = 1 then -b else -(b + 1))
          out }
  let L₄ : AffineLayer (W + W * 3) (M * W) :=
    { weight := Matrix.of fun ra inp ↦
        let p := finProdFinEquiv.symm ra
        let r' : Fin M := p.1
        let a : Fin W := p.2
        Fin.addCases
          (fun a' ↦ if a' = a then 2 * C else 0)
          (fun b3 ↦
            let q := finProdFinEquiv.symm b3
            let w : ℝ := if q.2 = (0 : Fin 3) then 1 else if q.2 = 1 then -2 else 1
            (T r' a q.1 + C) * w)
          inp
      bias := fun _ ↦ -(2 * C) }
  let L₅ : AffineLayer (M * W) M :=
    { weight := Matrix.of fun r' ra ↦
        let p := finProdFinEquiv.symm ra
        if p.1 = r' then 1 else 0
      bias := fun _ ↦ -C }
  change L₅.eval (multidimAct relu (L₄.eval (multidimAct relu
    (L₃.eval (multidimAct relu (L₂.eval (multidimAct relu (L₁.eval x)))))))) r = T r i j
  let h2 : Fin (W + 2) → ℝ :=
    Fin.append
      (fun a ↦ if a = i then (1 : ℝ) else 0)
      (fun c ↦ if c = (0 : Fin 2) then (j.val : ℝ) else 0)
  let h3 : Fin (W + W * 3) → ℝ :=
    Fin.append
      (fun a ↦ if a = i then (1 : ℝ) else 0)
      (fun b3 ↦
        let p := finProdFinEquiv.symm b3
        let b : ℝ := (p.1.val : ℝ)
        relu ((j.val : ℝ) + (if p.2 = (0 : Fin 3) then -(b - 1)
          else if p.2 = 1 then -b else -(b + 1))))
  have hcol_ind : ∀ b : Fin W,
      ∑ k : Fin 3,
        (if k = (0 : Fin 3) then (1 : ℝ) else if k = 1 then -2 else 1) *
        h3 (Fin.natAdd W (finProdFinEquiv (b, k))) =
      if b = j then 1 else 0 := fun b ↦ by
    simp only [h3, Fin.append_right, Equiv.symm_apply_apply, Fin.sum_univ_three, Fin.isValue,
      ↓reduceIte, Fin.reduceEq, one_mul, ← sub_eq_add_neg]
    have hp := int_point_indicator b.val j.val
    have hiff : (j.val = b.val) ↔ b = j := by
      constructor
      · intro h; exact Fin.ext h.symm
      · intro h; exact congrArg Fin.val h.symm
    simp only [hiff] at hp
    linarith
  let h4 : Fin (M * W) → ℝ :=
    fun ra ↦
      let p := finProdFinEquiv.symm ra
      if p.2 = i then T p.1 i j + C else 0
  have h1_eq : multidimAct relu (L₁.eval x) = h1 := by
    ext row
    refine Fin.addCases (fun a4 ↦ ?_) (fun c ↦ ?_) row
    · simp only [L₁, multidimAct_apply, AffineLayer.eval_def, Matrix.mulVec, dotProduct,
        Matrix.of_apply, Pi.add_apply, Fin.sum_univ_one, Fin.addCases_left, one_mul, h1,
        Fin.append_left, x, Matrix.cons_val_zero]
    · simp only [L₁, multidimAct_apply, AffineLayer.eval_def, Matrix.mulVec, dotProduct,
        Matrix.of_apply, Pi.add_apply, Fin.sum_univ_one, Fin.addCases_right, h1,
        Fin.append_right, x, Matrix.cons_val_zero, add_zero]
      split_ifs <;> ring_nf
  have h2_eq : multidimAct relu (L₂.eval h1) = h2 := by
    ext out
    refine Fin.addCases (fun a ↦ ?_) (fun c ↦ ?_) out
    · simp only [L₂, multidimAct_apply, AffineLayer.eval_def, Matrix.mulVec, dotProduct,
        Matrix.of_apply, Fin.sum_univ_add, Fin.addCases_left, Fin.addCases_right, zero_mul,
        Finset.sum_const_zero, add_zero, h2, Fin.append_left]
      rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
      simp only [Equiv.symm_apply_apply]
      rw [Finset.sum_eq_single a]
      · simp only [↓reduceIte]
        rw [hrow_ind a]
        split_ifs <;> simp [relu_def]
      · intro a' _ ha'; simp [ha']
      · intro ha; exact (ha (Finset.mem_univ a)).elim
    · simp only [L₂, multidimAct_apply, AffineLayer.eval_def, Matrix.mulVec, dotProduct,
        Matrix.of_apply, Fin.sum_univ_add, Fin.addCases_left, Fin.addCases_right, add_zero, h2,
        Fin.append_right]
      set s : ℝ := if c = (0 : Fin 2) then 1 else -1
      have hleft :
          ∑ a4 : Fin (W * 4),
            -(s * (((finProdFinEquiv.symm a4).1.val * W : ℕ) : ℝ) *
              (if (finProdFinEquiv.symm a4).2 = (0 : Fin 4) then 1
                else if (finProdFinEquiv.symm a4).2 = 1 then -1
                else if (finProdFinEquiv.symm a4).2 = 2 then -1 else 1)) *
            h1 (Fin.castAdd 2 a4) =
          -s * ((i.val * W : ℕ) : ℝ) := by
        rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
        simp only [Equiv.symm_apply_apply]
        have hfact : ∀ a : Fin W,
            ∑ k : Fin 4,
              -(s * ((a.val * W : ℕ) : ℝ) *
                (if k = (0 : Fin 4) then (1 : ℝ) else if k = 1 then -1
                  else if k = 2 then -1 else 1)) *
              h1 (Fin.castAdd 2 (finProdFinEquiv (a, k))) =
            -s * ((a.val * W : ℕ) : ℝ) * (if a = i then 1 else 0) := fun a ↦ by
          have : ∀ k : Fin 4,
              -(s * ((a.val * W : ℕ) : ℝ) *
                (if k = (0 : Fin 4) then (1 : ℝ) else if k = 1 then -1
                  else if k = 2 then -1 else 1)) *
                h1 (Fin.castAdd 2 (finProdFinEquiv (a, k))) =
              (-s * ((a.val * W : ℕ) : ℝ)) *
                ((if k = (0 : Fin 4) then (1 : ℝ) else if k = 1 then -1
                  else if k = 2 then -1 else 1) *
                h1 (Fin.castAdd 2 (finProdFinEquiv (a, k)))) := fun k ↦ by ring
          simp_rw [this, ← Finset.mul_sum, hrow_ind a]
        simp_rw [hfact]
        simp [Finset.sum_ite_eq']
      have hright :
          ∑ d : Fin 2, (s * (if d = (0 : Fin 2) then (1 : ℝ) else -1)) * h1 (Fin.natAdd (W * 4) d) =
          s * (n : ℝ) := by
        simp only [Fin.sum_univ_two, Fin.isValue, ↓reduceIte, Fin.one_eq_zero_iff, Nat.reduceEqDiff,
          h1, Fin.append_right, mul_one, mul_neg]
        have hrel := relu_sub_relu_neg (n : ℝ)
        calc s * relu (n : ℝ) + -s * relu (-(n : ℝ))
            = s * (relu (n : ℝ) - relu (-(n : ℝ))) := by ring
          _ = s * (n : ℝ) := by rw [hrel]
      rw [hleft, hright]
      have hsub : -s * ((i.val * W : ℕ) : ℝ) + s * (n : ℝ) = s * (j.val : ℝ) := by
        have hn : (n : ℝ) = ((i.val * W : ℕ) : ℝ) + (j.val : ℝ) := by unfold n; push_cast; ring
        rw [hn]; ring
      rw [hsub]
      by_cases hc : c = (0 : Fin 2)
      · simp only [s, hc, ↓reduceIte, one_mul]
        exact relu_eq_self_of_nonneg (Nat.cast_nonneg j.val)
      · simp only [s, hc, ↓reduceIte, neg_one_mul]
        exact relu_eq_zero_of_nonpos (neg_nonpos.mpr (Nat.cast_nonneg j.val))
  have h3_eq : multidimAct relu (L₃.eval h2) = h3 := by
    ext out
    refine Fin.addCases (fun a ↦ ?_) (fun b3 ↦ ?_) out
    · simp only [L₃, multidimAct_apply, AffineLayer.eval_def, Matrix.mulVec, dotProduct,
        Matrix.of_apply, Pi.add_apply, Fin.sum_univ_add, Fin.addCases_left, Fin.addCases_right,
        zero_mul, Finset.sum_const_zero, add_zero, h2, h3, Fin.append_left]
      rw [Finset.sum_eq_single a]
      · simp only [↓reduceIte, one_mul]; split_ifs <;> simp [relu_def]
      · intro a' _ ha'; simp [ha']
      · intro ha; exact (ha (Finset.mem_univ a)).elim
    · simp only [L₃, multidimAct_apply, AffineLayer.eval_def, Matrix.mulVec, dotProduct,
        Matrix.of_apply, Pi.add_apply, Fin.sum_univ_add, Fin.addCases_left, Fin.addCases_right,
        zero_mul, Finset.sum_const_zero, zero_add, Fin.sum_univ_two, Fin.isValue, ↓reduceIte,
        Fin.one_eq_zero_iff, Nat.reduceEqDiff, h2, h3, Fin.append_right, one_mul, mul_zero,
        add_zero]
  have h4_eq : multidimAct relu (L₄.eval h3) = h4 := by
    ext ra
    obtain ⟨⟨r', a⟩, rfl⟩ := finProdFinEquiv.surjective ra
    simp only [L₄, multidimAct_apply, AffineLayer.eval_def, Matrix.mulVec, dotProduct,
      Matrix.of_apply, Pi.add_apply, Fin.sum_univ_add, Fin.addCases_left, Fin.addCases_right, h4,
      Equiv.symm_apply_apply]
    have hleft :
        ∑ a' : Fin W, (if a' = a then 2 * C else 0) * h3 (Fin.castAdd (W * 3) a') =
        if a = i then 2 * C else 0 := by
      rw [Finset.sum_eq_single a]
      · simp only [↓reduceIte, h3, Fin.append_left]; split_ifs <;> ring
      · intro a' _ ha'; simp [ha']
      · intro ha; exact (ha (Finset.mem_univ a)).elim
    have hright :
        ∑ b3 : Fin (W * 3),
          ((T r' a (finProdFinEquiv.symm b3).1 + C) *
            (if (finProdFinEquiv.symm b3).2 = (0 : Fin 3) then 1
              else if (finProdFinEquiv.symm b3).2 = 1 then -2 else 1)) *
          h3 (Fin.natAdd W b3) =
        T r' a j + C := by
      rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
      simp only [Equiv.symm_apply_apply]
      have hfact : ∀ b : Fin W,
          ∑ k : Fin 3,
            ((T r' a b + C) *
              (if k = (0 : Fin 3) then (1 : ℝ) else if k = 1 then -2 else 1)) *
            h3 (Fin.natAdd W (finProdFinEquiv (b, k))) =
          (T r' a b + C) * (if b = j then 1 else 0) := fun b ↦ by
        simp_rw [mul_assoc, ← Finset.mul_sum, hcol_ind b]
      simp_rw [hfact]
      simp [Finset.sum_ite_eq']
    rw [hleft, hright]
    have hTb := abs_le.mp (hT r' a j)
    split_ifs with hai
    · subst hai
      have harg : 2 * C + (T r' a j + C) + -(2 * C) = T r' a j + C := by ring
      rw [harg]
      exact relu_eq_self_of_nonneg (by linarith [hTb.1])
    · have harg : 0 + (T r' a j + C) + -(2 * C) = T r' a j - C := by ring
      rw [harg]
      exact relu_eq_zero_of_nonpos (by linarith [hTb.2])
  rw [h1_eq, h2_eq, h3_eq, h4_eq]
  simp only [L₅, AffineLayer.eval_def, Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.add_apply]
  rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
  simp only [Equiv.symm_apply_apply, h4]
  rw [Finset.sum_eq_single r]
  · simp only [↓reduceIte, one_mul]
    rw [Finset.sum_eq_single i]
    · simp
    · intro a _ hai; simp [hai]
    · intro hi; exact (hi (Finset.mem_univ i)).elim
  · intro r' _ hr'; simp [hr']
  · intro hr; exact (hr (Finset.mem_univ r)).elim

/-- Constant-depth (`length = 5`) scalar `W × W` table-lookup ReLU network `ℝ¹ → ℝ¹` of hidden
width `≤ 4 * W + 2` and `paramCount ≤ 12 * W^2 + 34 * W + 11`. -/
def tableLookupRelu {W : ℕ} (C : ℝ) (T : Fin W → Fin W → ℝ) : ANN :=
  multiTableLookupRelu (M := 1) C (fun _ ↦ T)

@[simp, grind =] lemma inDim_tableLookupRelu {W : ℕ} (C : ℝ) (T : Fin W → Fin W → ℝ) :
    (tableLookupRelu C T).inDim = 1 := rfl

@[simp, grind =] lemma outDim_tableLookupRelu {W : ℕ} (C : ℝ) (T : Fin W → Fin W → ℝ) :
    (tableLookupRelu C T).outDim = 1 := rfl

@[simp, grind =] lemma length_tableLookupRelu {W : ℕ} (C : ℝ) (T : Fin W → Fin W → ℝ) :
    (tableLookupRelu C T).length = 5 := rfl

lemma maxHiddenWidth_tableLookupRelu_le {W : ℕ} (C : ℝ) (T : Fin W → Fin W → ℝ) :
    (tableLookupRelu C T).maxHiddenWidth ≤ 4 * W + 2 := by
  rw [maxHiddenWidth_le_iff]; intro k hk₁ hk₂
  rw [length_tableLookupRelu] at hk₂
  have hk : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
  rcases hk with rfl | rfl | rfl | rfl
  · change W * 4 + 2 ≤ _; omega
  · change W + 2 ≤ _; omega
  · change W + W * 3 ≤ _; omega
  · change 1 * W ≤ _; omega

lemma paramCount_tableLookupRelu_le {W : ℕ} (C : ℝ) (T : Fin W → Fin W → ℝ) :
    (tableLookupRelu C T).paramCount ≤ 12 * W ^ 2 + 34 * W + 11 := by
  have h := paramCount_multiTableLookupRelu_le (M := 1) C (fun _ ↦ T)
  simpa [tableLookupRelu] using h

/-- Exact realization of `tableLookupRelu C T` on every integer `i * W + j`. -/
theorem realizeAt_tableLookupRelu {W : ℕ} {C : ℝ}
    (T : Fin W → Fin W → ℝ) (hT : ∀ a b, |T a b| ≤ C) (i j : Fin W) :
    (tableLookupRelu C T).realizeAt relu (inDim_tableLookupRelu C T) (outDim_tableLookupRelu C T)
        ![((i.val * W + j.val : ℕ) : ℝ)] 0 =
      T i j :=
  realizeAt_multiTableLookupRelu (fun _ ↦ T) (fun _ ↦ hT) i j 0

end ANN

end NeuralNetwork
