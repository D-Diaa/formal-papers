module

public import PaperLib.Analysis.Approximation.ReluNetwork.Combinators
public import PaperLib.Analysis.Approximation.ReluNetwork.Parallel
public import PaperLib.NumericalAnalysis.NeuralNetwork.ReluArithmetic

/-!
# Deep ReLU Neural Networks: Weight-Bounded Squaring, Multiplication, and Products

Constructs `1`-weight-bounded (`IsWeightBounded _ 1`) deep ReLU networks realizing the symmetric
tent map, Yarotsky's recursive squaring approximation, bivariate multiplication on `[-B, B]^2`, and
multi-factor products on `[0, 1]^k`, with explicit depth, width, sparsity, and uniform `L^∞`
bounds in `ReluNetwork.networkClass`.

## Main declarations

* Tent: `tentRow`, `tentShift`, `tent1Params`, `eval_tent1Params`, `tent1Params_mem_networkClass`.
* Squaring: `squareArch*`, `squareParams`, `eval_squareParams*`, `abs_eval_squareParams_sub_sq_le`,
  `squareParams_mem_networkClass`, `exists_squareParams_approx_half`.
* Multiplication: `castDepthArch`, `mulCopyArch`, `unitMulArch*`, `unitMulParams`,
  `eval_unitMulParams*`, `unitMulParams_mem_networkClass`, `mulArch*`, `mulParams`,
  `eval_mulParams`, `abs_eval_mulParams*`, `mulParams_mem_networkClass`.
* Multi-factor products: `treeDepth`, `prodTreeBaseArch`, `prodTreeArch`, `prodUnitDepth*`,
  `prodUnitArch*`, `prodUnitParams`, `eval_prodUnitParams*`, `abs_eval_prodUnitParams_sub_prod_le`,
  `prodUnitParams_mem_networkClass`.
-/

public section

noncomputable section

namespace ReluNetwork

/-! ### Shared Depth-1 and Depth-Transport Helpers -/

private lemma real_relu_eq_nn_relu (x : ℝ) : Real.relu x = NeuralNetwork.relu x := by
  rw [Real.relu_def, NeuralNetwork.relu_def, max_comm]

private def depthOneParams {d h r : ℕ} (W₀ : Matrix (Fin h) (Fin d) ℝ) (v : Fin h → ℝ)
    (W₁ : Matrix (Fin r) (Fin h) ℝ) : Params 1 ![d, h, r] where
  weights := Fin.cases (motive := fun j : Fin 2 ↦
      Matrix (Fin (![d, h, r] j.succ)) (Fin (![d, h, r] j.castSucc)) ℝ)
    W₀ (Fin.cases W₁ fun j ↦ j.elim0)
  shifts := Fin.cases (motive := fun j : Fin 1 ↦ Fin (![d, h, r] j.succ.castSucc) → ℝ)
    v fun j ↦ j.elim0

private lemma eval_depthOneParams {d h r : ℕ} (W₀ : Matrix (Fin h) (Fin d) ℝ) (v : Fin h → ℝ)
    (W₁ : Matrix (Fin r) (Fin h) ℝ) (z : Fin d → ℝ) :
    eval (depthOneParams W₀ v W₁) z = W₁.mulVec (reluVec v (W₀.mulVec z)) := by
  let z' : Fin (![d, h, r] 0) → ℝ := z
  have h1 := eval_succ (depthOneParams W₀ v W₁) z'
  rw [eval_zero, initParams_weights] at h1; exact h1.trans rfl

private lemma isWeightBounded_depthOneParams {d h r : ℕ} {W₀ : Matrix (Fin h) (Fin d) ℝ}
    {v : Fin h → ℝ} {W₁ : Matrix (Fin r) (Fin h) ℝ} {B : ℝ}
    (h0 : ∀ i k, |W₀ i k| ≤ B) (hv : ∀ i, |v i| ≤ B) (h1 : ∀ i k, |W₁ i k| ≤ B) :
    IsWeightBounded (depthOneParams W₀ v W₁) B :=
  ⟨fun j i k ↦ by fin_cases j <;> [exact h0 i k; exact h1 i k],
    fun j i ↦ by obtain rfl : j = 0 := Fin.eq_zero j; exact hv i⟩
private lemma totalSparsity_depthOneParams_le {d h r : ℕ} (W₀ : Matrix (Fin h) (Fin d) ℝ)
    (v : Fin h → ℝ) (W₁ : Matrix (Fin r) (Fin h) ℝ) :
    totalSparsity (depthOneParams W₀ v W₁) ≤ h * d + r * h + h := by
  rw [totalSparsity_def, hiddenSparsity_def, Fin.sum_univ_one]
  have h0 : matrixSparsity ((depthOneParams W₀ v W₁).weights 0) ≤ h * d := matrixSparsity_le _
  have h1 : matrixSparsity ((depthOneParams W₀ v W₁).weights (0 : Fin 1).succ) ≤ r * h :=
    matrixSparsity_le _
  have hv : vecSparsity ((depthOneParams W₀ v W₁).shifts 0) ≤ h := vecSparsity_le _; omega
private lemma totalSparsity_scaleOutputParams_le {L : ℕ} {p : Fin (L + 2) → ℕ} (c : ℝ)
    (θ : Params L p) : totalSparsity (scaleOutputParams c θ) ≤ totalSparsity θ := by
  rw [totalSparsity_def, totalSparsity_def]
  have hh := hiddenSparsity_scaleOutputParams_le c θ
  have hw : matrixSparsity ((scaleOutputParams c θ).weights 0) ≤
      matrixSparsity (θ.weights 0) := by
    rw [scaleOutputParams_weights]; split_ifs <;> [exact matrixSparsity_smul_le c _; exact le_rfl]
  omega

/-- Transport a width profile `p` across a provably equal depth `hL : L₁ = L₂`. -/
@[expose] def castDepthArch {L₁ L₂ : ℕ} (hL : L₁ = L₂) (p : Fin (L₁ + 2) → ℕ) :
    Fin (L₂ + 2) → ℕ := fun j ↦ p (Fin.cast (congrArg (· + 2) hL.symm) j)
private lemma castDepthArch_zero {L₁ L₂ : ℕ} (hL : L₁ = L₂) (p : Fin (L₁ + 2) → ℕ) :
    castDepthArch hL p 0 = p 0 := by subst hL; rfl
private lemma castDepthArch_last {L₁ L₂ : ℕ} (hL : L₁ = L₂) (p : Fin (L₁ + 2) → ℕ) :
    castDepthArch hL p (Fin.last (L₂ + 1)) = p (Fin.last (L₁ + 1)) := by subst hL; rfl
private lemma castDepthArch_rfl {L : ℕ} (p : Fin (L + 2) → ℕ) (j : Fin (L + 2)) :
    castDepthArch rfl p j = p j := rfl
private def transportParams : ∀ {L₁ L₂ : ℕ} (hL : L₁ = L₂) {p : Fin (L₁ + 2) → ℕ}
    {q : Fin (L₂ + 2) → ℕ}, Params L₁ p → (∀ j, castDepthArch hL p j = q j) → Params L₂ q
  | _, _, rfl, _, _, θ, hq => castArch θ fun j ↦ (castDepthArch_rfl _ j).symm.trans (hq j)
private lemma eval_transportParams {L₁ L₂ : ℕ} (hL : L₁ = L₂) {p : Fin (L₁ + 2) → ℕ}
    {q : Fin (L₂ + 2) → ℕ} (θ : Params L₁ p) (hq : ∀ j, castDepthArch hL p j = q j)
    (z : Fin (q 0) → ℝ) (i : Fin (q (Fin.last (L₂ + 1)))) :
    eval (transportParams hL θ hq) z i =
      eval θ (castVec ((hq 0).symm.trans (castDepthArch_zero hL p)) z)
        (Fin.cast ((hq (Fin.last (L₂ + 1))).symm.trans (castDepthArch_last hL p)) i) := by
  subst hL; rw [transportParams]
  exact (congrFun (eval_castArch θ _ z) i).trans (by rw [castVec_apply])
private lemma isWeightBounded_transportParams {L₁ L₂ : ℕ} (hL : L₁ = L₂)
    {p : Fin (L₁ + 2) → ℕ} {q : Fin (L₂ + 2) → ℕ} {θ : Params L₁ p}
    (hq : ∀ j, castDepthArch hL p j = q j) {B : ℝ} (hθ : IsWeightBounded θ B) :
    IsWeightBounded (transportParams hL θ hq) B := by
  subst hL; exact (isWeightBounded_castArch θ _ B).mpr hθ
private lemma totalSparsity_transportParams {L₁ L₂ : ℕ} (hL : L₁ = L₂)
    {p : Fin (L₁ + 2) → ℕ} {q : Fin (L₂ + 2) → ℕ} (θ : Params L₁ p)
    (hq : ∀ j, castDepthArch hL p j = q j) :
    totalSparsity (transportParams hL θ hq) = totalSparsity θ := by
  subst hL; exact totalSparsity_castArch θ _

/-! ### 1. Weight-Bounded Tent Network -/

section Tent

/-- Weight row `(1/2, -1, 1/2)` repeated four times across `Fin 12`. -/
def tentRow (i : Fin 12) : ℝ := if i.val % 3 = 1 then -1 else (2⁻¹ : ℝ)
/-- Definitional equation for `ReluNetwork.tentRow`. -/
theorem tentRow_def :
    tentRow = fun i : Fin 12 ↦ if i.val % 3 = 1 then -1 else (2⁻¹ : ℝ) := by rfl
@[simp, grind =] theorem tentRow_apply (i : Fin 12) :
    tentRow i = if i.val % 3 = 1 then -1 else (2⁻¹ : ℝ) := by rfl

/-- Shift vector `(0, 1/2, 1)` repeated four times across `Fin 12`. -/
def tentShift (i : Fin 12) : ℝ :=
  if i.val % 3 = 0 then 0 else if i.val % 3 = 1 then (2⁻¹ : ℝ) else 1
/-- Definitional equation for `ReluNetwork.tentShift`. -/
theorem tentShift_def :
    tentShift = fun i : Fin 12 ↦
      if i.val % 3 = 0 then 0 else if i.val % 3 = 1 then (2⁻¹ : ℝ) else 1 := by rfl
@[simp, grind =] theorem tentShift_apply (i : Fin 12) :
    tentShift i = if i.val % 3 = 0 then 0 else if i.val % 3 = 1 then (2⁻¹ : ℝ) else 1 := by rfl

/-- Every entry of `tentRow` has absolute value at most `1`. -/
theorem abs_tentRow_le_one (i : Fin 12) : |tentRow i| ≤ 1 := by
  rw [tentRow_apply]; split_ifs <;> norm_num
/-- Every entry of `tentShift` has absolute value at most `1`. -/
theorem abs_tentShift_le_one (i : Fin 12) : |tentShift i| ≤ 1 := by
  rw [tentShift_apply]; split_ifs <;> norm_num

/-- Summing the twelve quarter-tent neurons recovers `NeuralNetwork.tentMap y` for all `y : ℝ`. -/
theorem sum_tentRow_mul_relu_eq_tentMap (y : ℝ) :
    ∑ i : Fin 12, tentRow i * Real.relu (y - tentShift i) = NeuralNetwork.tentMap y := by
  iterate 11 rw [Fin.sum_univ_succ]
  rw [Fin.sum_univ_one]
  simp only [tentRow_apply, tentShift_apply, NeuralNetwork.tentMap_def, real_relu_eq_nn_relu]
  norm_num; ring

private lemma tentMap_mem_Icc_univ (x : ℝ) : NeuralNetwork.tentMap x ∈ Set.Icc (0 : ℝ) 1 := by
  rcases le_total x 0 with h0 | h0
  · simp [NeuralNetwork.tentMap_def, NeuralNetwork.relu_eq_zero_of_nonpos h0,
      NeuralNetwork.relu_eq_zero_of_nonpos (by linarith : x - 2⁻¹ ≤ 0),
      NeuralNetwork.relu_eq_zero_of_nonpos (by linarith : x - 1 ≤ 0)]
  · rcases le_total x 1 with h1 | h1
    · exact NeuralNetwork.tentMap_mem_Icc ⟨h0, h1⟩
    · simp [NeuralNetwork.tentMap_def, NeuralNetwork.relu_eq_self_of_nonneg h0,
        NeuralNetwork.relu_eq_self_of_nonneg (by linarith : 0 ≤ x - 2⁻¹),
        NeuralNetwork.relu_eq_self_of_nonneg (by linarith : 0 ≤ x - 1)]
      constructor <;> linarith

/-- Depth-`1`, width-`12`, `1`-weight-bounded ReLU network realizing `NeuralNetwork.tentMap`. -/
def tent1Params : Params 1 ![1, 12, 1] :=
  depthOneParams (Matrix.of fun (_ : Fin 12) (_ : Fin 1) ↦ (1 : ℝ)) tentShift
    (Matrix.of fun (_ : Fin 1) (k : Fin 12) ↦ tentRow k)

/-- `tent1Params` realizes `z ↦ NeuralNetwork.tentMap (z 0)` on all of `ℝ`. -/
@[simp, grind =] theorem eval_tent1Params (z : Fin 1 → ℝ) (i : Fin 1) :
    eval tent1Params z i = NeuralNetwork.tentMap (z 0) := by
  rw [tent1Params, eval_depthOneParams, Matrix.mulVec_apply_eq_sum]
  have hcol : (Matrix.of fun (_ : Fin 12) (_ : Fin 1) ↦ (1 : ℝ)).mulVec z = fun _ ↦ z 0 := by
    ext r; simp [Matrix.mulVec_apply_eq_sum]
  rw [hcol]; simp only [Matrix.of_apply, reluVec_apply]
  exact sum_tentRow_mul_relu_eq_tentMap (z 0)

/-- `tent1Params` is `1`-weight-bounded. -/
theorem isWeightBounded_tent1Params : IsWeightBounded tent1Params 1 :=
  isWeightBounded_depthOneParams (fun _ _ ↦ by norm_num) abs_tentShift_le_one
    (fun _ k ↦ abs_tentRow_le_one k)

/-- `hiddenSparsity tent1Params = 20`. -/
theorem hiddenSparsity_tent1Params : hiddenSparsity tent1Params = 20 := by
  rw [hiddenSparsity_def, Fin.sum_univ_one]
  change matrixSparsity (Matrix.of fun (_ : Fin 1) (k : Fin 12) ↦ tentRow k) +
      vecSparsity tentShift = 20
  have hw1 : matrixSparsity (Matrix.of fun (_ : Fin 1) (k : Fin 12) ↦ tentRow k) = 12 := by
    rw [matrixSparsity_def, show {idx : Fin 1 × Fin 12 |
        (Matrix.of fun (_ : Fin 1) (k : Fin 12) ↦ tentRow k) idx.1 idx.2 ≠ 0} = Set.univ from by
      ext ⟨r, c⟩; simp [tentRow_apply]; split_ifs <;> norm_num]
    simp
  have hv0 : vecSparsity tentShift = 8 := by
    rw [vecSparsity_def, show {k : Fin 12 | tentShift k ≠ 0} =
        ↑(Finset.univ.filter fun k : Fin 12 ↦ k.val % 3 ≠ 0) from by
      ext k; simp [tentShift_apply]; split_ifs <;> simp_all, Set.ncard_coe_finset]; decide
  rw [hw1, hv0]

/-- `totalSparsity tent1Params = 32`. -/
theorem totalSparsity_tent1Params : totalSparsity tent1Params = 32 := by
  rw [totalSparsity_def, hiddenSparsity_tent1Params]
  have hw0 : matrixSparsity (tent1Params.weights 0) = 12 := by
    change matrixSparsity (Matrix.of fun (_ : Fin 12) (_ : Fin 1) ↦ (1 : ℝ)) = 12
    rw [matrixSparsity_def, show {idx : Fin 12 × Fin 1 |
        (Matrix.of fun (_ : Fin 12) (_ : Fin 1) ↦ (1 : ℝ)) idx.1 idx.2 ≠ 0} = Set.univ from by
      ext ⟨r, c⟩; simp]
    simp
  rw [hw0]

/-- `eval tent1Params` belongs to `networkClass 1 ![1, 12, 1] 20 1`. -/
theorem tent1Params_mem_networkClass : eval tent1Params ∈ networkClass 1 ![1, 12, 1] 20 1 := by
  refine ⟨tent1Params, rfl, isWeightBounded_tent1Params, hiddenSparsity_tent1Params.le,
    fun z i ↦ ?_⟩
  let z' : Fin 1 → ℝ := z; let i' : Fin 1 := i
  change |eval tent1Params z' i'| ≤ 1; rw [eval_tent1Params]
  have hm := tentMap_mem_Icc_univ (z' 0); rw [abs_le]; exact ⟨by linarith [hm.1], hm.2⟩

end Tent

/-! ### 2. Weight-Bounded Yarotsky Squaring Network -/

section Square

/-- Architecture profile for the `m`-step `1`-weight-bounded Yarotsky squaring network:
depth `m + 1`, input `1`, first hidden `2`, `m` hidden layers of width `13`, output `1`. -/
@[expose] def squareArch (m : ℕ) (j : Fin (m + 3)) : ℕ :=
  if j.val = 0 then 1 else if j.val = 1 then 2 else if j.val = m + 2 then 1 else 13

@[simp, grind =] theorem squareArch_zero (m : ℕ) : squareArch m 0 = 1 := rfl
theorem squareArch_one (m : ℕ) : squareArch m ⟨1, by omega⟩ = 2 := by simp [squareArch]
@[simp, grind =] theorem squareArch_last (m : ℕ) : squareArch m (Fin.last (m + 2)) = 1 := by
  simp [squareArch]
theorem squareArch_mid (m : ℕ) {k : ℕ} (hk1 : 2 ≤ k) (hk2 : k ≤ m + 1) :
    squareArch m ⟨k, by omega⟩ = 13 := by dsimp only [squareArch]; split_ifs <;> omega
theorem squareArch_le (m : ℕ) (j : Fin (m + 3)) : squareArch m j ≤ 13 := by
  dsimp only [squareArch]; split_ifs <;> omega

private def clipScalar (x : ℝ) : ℝ := Real.relu x - Real.relu (x - 1)
private lemma clipScalar_mem_Icc (x : ℝ) : clipScalar x ∈ Set.Icc (0 : ℝ) 1 := by
  rw [clipScalar, Real.relu_def, Real.relu_def]
  rcases le_total x 0 with hx0 | hx0
  · rw [max_eq_left hx0, max_eq_left (by linarith), sub_zero]; norm_num
  · rcases le_total x 1 with hx1 | hx1
    · rw [max_eq_right hx0, max_eq_left (by linarith), sub_zero]; exact ⟨hx0, hx1⟩
    · rw [max_eq_right hx0, max_eq_right (by linarith)]; norm_num
private lemma clipScalar_eq_self {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) : clipScalar x = x := by
  rw [clipScalar, Real.relu_def, Real.relu_def, max_eq_right hx.1,
    max_eq_left (by linarith [hx.2]), sub_zero]
private lemma clipScalar_contractive {t u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    |clipScalar t - u| ≤ |t - u| := by
  rw [clipScalar, Real.relu_def, Real.relu_def]
  rcases le_total t 0 with ht0 | ht0
  · rw [max_eq_left ht0, max_eq_left (by linarith), sub_zero, zero_sub, abs_neg,
      abs_of_nonneg hu.1, abs_of_nonpos (by linarith [hu.1])]; linarith
  · rcases le_total t 1 with ht1 | ht1
    · rw [max_eq_right ht0, max_eq_left (by linarith), sub_zero]
    · rw [max_eq_right ht0, max_eq_right (by linarith), show t - (t - 1) = 1 from by ring,
        abs_of_nonneg (by linarith [hu.2]), abs_of_nonneg (by linarith [hu.2])]; linarith
private lemma yarotsky_state_mem_Icc (k : ℕ) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    x - ∑ r ∈ Finset.range k, (4⁻¹ : ℝ) ^ (r + 1) * NeuralNetwork.sawtooth (r + 1) x ∈
      Set.Icc (0 : ℝ) 1 := by
  have hy := NeuralNetwork.yarotsky_sum_sub_sq k hx
  have hs := NeuralNetwork.sawtooth_mem_Icc k hx
  have h2 : 0 ≤ (4⁻¹ : ℝ) ^ k * (NeuralNetwork.sawtooth k x - (NeuralNetwork.sawtooth k x) ^ 2) :=
    mul_nonneg (by positivity) (by nlinarith [hs.1, hs.2])
  have hsum : 0 ≤ ∑ r ∈ Finset.range k, (4⁻¹ : ℝ) ^ (r + 1) * NeuralNetwork.sawtooth (r + 1) x :=
    Finset.sum_nonneg fun r _ ↦ mul_nonneg (by positivity) (NeuralNetwork.sawtooth_mem_Icc _ hx).1
  exact ⟨by linarith [sq_nonneg x], by linarith [hx.2]⟩
private def squareStateShift : Fin 13 → ℝ :=
  fun i ↦ if hi : i.val < 12 then tentShift ⟨i.val, hi⟩ else 0
private def squareStepMatrix (c : ℝ) : Matrix (Fin 13) (Fin 13) ℝ :=
  Matrix.of fun i k ↦ if hk : k.val < 12 then
    if i.val < 12 then tentRow ⟨k.val, hk⟩ else -c * tentRow ⟨k.val, hk⟩
  else if i.val < 12 then 0 else 1
private def squareOutMatrix (c : ℝ) : Matrix (Fin 1) (Fin 13) ℝ :=
  Matrix.of fun _ k ↦ if hk : k.val < 12 then -c * tentRow ⟨k.val, hk⟩ else 1
private lemma abs_squareStateShift_le_one (i : Fin 13) : |squareStateShift i| ≤ 1 := by
  dsimp only [squareStateShift]; split_ifs <;> [exact abs_tentShift_le_one _; norm_num]
private lemma abs_squareStepMatrix_le_one {c : ℝ} (hc : |c| ≤ 1) (i k : Fin 13) :
    |squareStepMatrix c i k| ≤ 1 := by
  dsimp only [squareStepMatrix, Matrix.of_apply]; split_ifs
  · exact abs_tentRow_le_one _
  · rw [abs_mul, abs_neg]
    exact (mul_le_mul hc (abs_tentRow_le_one _) (abs_nonneg _) zero_le_one).trans (by norm_num)
  all_goals norm_num
private lemma squareState_step {c y s : ℝ} (hs : 0 ≤ s) :
    let v := reluVec squareStateShift (fun i : Fin 13 ↦ if i.val < 12 then y else s)
    (squareStepMatrix c).mulVec v = fun i : Fin 13 ↦
      if i.val < 12 then NeuralNetwork.tentMap y else s - c * NeuralNetwork.tentMap y := by
  intro v; have h12 := sum_tentRow_mul_relu_eq_tentMap y
  have hv12 : ∀ k : Fin 12, v k.castSucc = Real.relu (y - tentShift k) := fun k ↦ by
    simp [v, reluVec_apply, squareStateShift]
  have hvlast : v (Fin.last 12) = s := by
    simp [v, reluVec_apply, squareStateShift, Real.relu_of_nonneg hs]
  ext i; rw [Matrix.mulVec_apply_eq_sum, Fin.sum_univ_castSucc, hvlast]
  have hsum : ∑ k : Fin 12, squareStepMatrix c i k.castSucc * v k.castSucc =
      if i.val < 12 then NeuralNetwork.tentMap y else -c * NeuralNetwork.tentMap y := by
    split_ifs with hi
    · exact (Finset.sum_congr rfl fun k _ ↦ by simp [squareStepMatrix, hi, hv12 k]).trans h12
    · rw [Finset.sum_congr rfl fun k _ ↦ show squareStepMatrix c i k.castSucc * v k.castSucc =
          (-c) * (tentRow k * Real.relu (y - tentShift k)) by
        simp [squareStepMatrix, hi, hv12 k, mul_assoc], ← Finset.mul_sum, h12]
  have hlast : squareStepMatrix c i (Fin.last 12) * s = if i.val < 12 then 0 else s := by
    simp only [squareStepMatrix, Matrix.of_apply, Fin.val_last, lt_self_iff_false, ↓reduceDIte]
    split_ifs <;> ring
  rw [hsum, hlast]; split_ifs <;> ring
private lemma squareOut_step {c y s : ℝ} (hs : 0 ≤ s) :
    let v := reluVec squareStateShift (fun i : Fin 13 ↦ if i.val < 12 then y else s)
    (squareOutMatrix c).mulVec v 0 = s - c * NeuralNetwork.tentMap y := by
  intro v
  exact (show (squareOutMatrix c).mulVec v 0 = (squareStepMatrix c).mulVec v (Fin.last 12) from
    rfl).trans (by rw [squareState_step hs]; simp)
private lemma squareArch_eq_1 {m : ℕ} {j : Fin (m + 3)} (hj : j.val = 0 ∨ j.val = m + 2) :
    1 = squareArch m j := by rcases hj with h | h <;> dsimp only [squareArch] <;> simp_all
private lemma squareArch_eq_2 {m : ℕ} {j : Fin (m + 3)} (hj : j.val = 1) :
    2 = squareArch m j := by dsimp only [squareArch]; simp_all
private lemma squareArch_eq_13 {m : ℕ} {j : Fin (m + 3)}
    (hj0 : j.val ≠ 0) (hj1 : j.val ≠ 1) (hjm : j.val ≠ m + 2) : 13 = squareArch m j := by
  dsimp only [squareArch]; simp_all

/-- Depth-`(m + 1)`, constant-width (`≤ 13`), `1`-weight-bounded Yarotsky squaring network
realizing `x' - ∑_{k=0}^{m-1} 4^{-(k+1)} sawtooth (k+1) x'` where `x' = relu(z 0) - relu(z 0 - 1)`
clips the input to `[0, 1]`. -/
def squareParams (m : ℕ) : Params (m + 1) (squareArch m) where
  weights j :=
    if hj0 : j.val = 0 then
      castMatrix (squareArch_eq_2 (by simp [hj0]))
        (squareArch_eq_1 (Or.inl (by simp [hj0])))
        (Matrix.of fun (_ : Fin 2) (_ : Fin 1) ↦ (1 : ℝ))
    else if hjl : j.val = m + 1 then
      if hm : m = 0 then
        castMatrix (squareArch_eq_1 (Or.inr (by simp [hjl])))
          (squareArch_eq_2 (by simp [hjl, hm]))
          (Matrix.of fun (_ : Fin 1) (k : Fin 2) ↦ if k.val = 0 then (1 : ℝ) else -1)
      else castMatrix (squareArch_eq_1 (Or.inr (by simp [hjl])))
        (squareArch_eq_13 (by simp [hjl]) (by simp [hjl, hm]) (by simp; omega))
        (squareOutMatrix ((4⁻¹ : ℝ) ^ m))
    else if hj1 : j.val = 1 then
      castMatrix (squareArch_eq_13 (by simp) (by simp [hj1]) (by simp only [Fin.val_succ]; omega))
        (squareArch_eq_2 (by simp [hj1]))
        (Matrix.of fun (_ : Fin 13) (k : Fin 2) ↦ if k.val = 0 then (1 : ℝ) else -1)
    else castMatrix
      (squareArch_eq_13 (by simp) (by simp [hj0]) (by simp only [Fin.val_succ]; omega))
      (squareArch_eq_13 (by simp [hj0]) (by simp [hj1]) (by simp only [Fin.val_castSucc]; omega))
      (squareStepMatrix ((4⁻¹ : ℝ) ^ (j.val - 1)))
  shifts j :=
    if hj0 : j.val = 0 then castVec (squareArch_eq_2 (by simp [hj0])) (![0, 1] : Fin 2 → ℝ)
    else castVec (squareArch_eq_13 (by simp) (by simp [hj0])
        (by simp only [Fin.val_castSucc, Fin.val_succ]; omega)) squareStateShift

private lemma layerEval_squareParams_zero (m : ℕ) (z : Fin (squareArch m 0) → ℝ) :
    layerEval (squareParams m) 0 z =
      castVec (squareArch_eq_2 (j := (0 : Fin (m + 2)).succ) (by simp))
        (fun _ : Fin 2 ↦ castVec (squareArch_zero m) z 0) := by
  have hw0 : (squareParams m).weights 0 = castMatrix
      (squareArch_eq_2 (j := (0 : Fin (m + 2)).succ) (by simp))
      (squareArch_eq_1 (j := (0 : Fin (m + 2)).castSucc) (Or.inl (by simp)))
      (Matrix.of fun (_ : Fin 2) (_ : Fin 1) ↦ (1 : ℝ)) := by
    dsimp only [squareParams]; rw [dite_eq_left (Fin.val_zero _)]
  let z' : Fin (squareArch m (0 : Fin (m + 2)).castSucc) → ℝ := z
  refine (layerEval_zero (squareParams m) z').trans ?_
  rw [hw0, castMatrix_mulVec]; ext i
  simp only [castVec_apply, Matrix.mulVec_apply_eq_sum, Matrix.of_apply, Fin.sum_univ_one,
    one_mul]; rfl
private lemma squareParams_shifts_pos {m : ℕ} {j : Fin (m + 1)} (hj : j.val ≠ 0) :
    (squareParams m).shifts j = castVec (squareArch_eq_13 (j := j.succ.castSucc) (by simp)
      (by simp [hj]) (by simp only [Fin.val_castSucc, Fin.val_succ]; omega))
      squareStateShift := by dsimp only [squareParams]; rw [dite_eq_right hj]
private lemma square_clip_step {m r : ℕ} {j1 j2 : Fin (m + 3)} (h1 : r = squareArch m j1)
    (h2 : 2 = squareArch m j2) (x : ℝ) (v : Fin (squareArch m j2) → ℝ)
    (hv : v = castVec h2 (fun _ : Fin 2 ↦ x)) :
    (castMatrix h1 h2 (Matrix.of fun (_ : Fin r) (k : Fin 2) ↦
        if k.val = 0 then (1 : ℝ) else -1)).mulVec
      (reluVec (castVec h2 (![0, 1] : Fin 2 → ℝ)) v) =
    castVec h1 (fun _ : Fin r ↦ clipScalar x) := by
  subst hv; rw [reluVec_castVec, castMatrix_mulVec_castVec]; ext i
  simp [Matrix.mulVec_apply_eq_sum, Fin.sum_univ_two, clipScalar]; ring

private lemma layerEval_squareParams_invariant (m : ℕ) (z : Fin 1 → ℝ) :
    ∀ k (hk : k < m), layerEval (squareParams m) ⟨k + 1, by omega⟩ z =
      castVec (squareArch_mid m (by omega) (by omega)).symm
        (fun i : Fin 13 ↦ if i.val < 12 then NeuralNetwork.sawtooth k (clipScalar (z 0))
          else clipScalar (z 0) - ∑ r ∈ Finset.range k,
            (4⁻¹ : ℝ) ^ (r + 1) * NeuralNetwork.sawtooth (r + 1) (clipScalar (z 0))) := by
  let z' : Fin (squareArch m 0) → ℝ := z
  change ∀ k (hk : k < m), layerEval (squareParams m) ⟨k + 1, by omega⟩ z' = _
  intro k; induction k with
  | zero =>
    intro hk; let j : Fin (m + 1) := ⟨0, by omega⟩
    rw [layerEval_congr_idx (squareParams m) (Fin.ext rfl : (⟨0 + 1, _⟩ : Fin (m + 2)) = j.succ),
      layerEval_succ]
    have hj0 : layerEval (squareParams m) j.castSucc z' =
        castVec (squareArch_eq_2 (j := j.succ.castSucc) (by simp [j])) (fun _ : Fin 2 ↦ z 0) := by
      rw [layerEval_congr_idx (squareParams m) (Fin.ext (by simp [j]) : j.castSucc = 0) z',
        layerEval_squareParams_zero]; ext i; simp [castVec_apply]; rfl
    have hs1 : (squareParams m).shifts j =
        castVec (squareArch_eq_2 (j := j.succ.castSucc) (by simp [j])) (![0, 1] : Fin 2 → ℝ) := by
      dsimp only [squareParams]; rw [dite_eq_left (by simp [j])]
    have hw1 : (squareParams m).weights j.succ = castMatrix
        (squareArch_eq_13 (j := j.succ.succ) (by simp)
          (by simp only [Fin.val_succ, j]; decide) (by simp only [Fin.val_succ, j]; omega))
        (squareArch_eq_2 (j := j.succ.castSucc) (by simp [j]))
        (Matrix.of fun (_ : Fin 13) (k : Fin 2) ↦ if k.val = 0 then (1 : ℝ) else -1) := by
      dsimp only [squareParams]
      rw [dite_eq_right (by simp [j]), dite_eq_right (by simp [j]; omega),
        dite_eq_left (by simp [j])]
    rw [hs1, hw1, square_clip_step _ _ (z 0) _ hj0]
    ext i; simp only [castVec_apply, NeuralNetwork.sawtooth_zero, Finset.range_zero,
      Finset.sum_empty, sub_zero]; split_ifs <;> rfl
  | succ k ih =>
    intro hk; have ihk := ih (by omega); let j : Fin (m + 1) := ⟨k + 1, by omega⟩
    rw [layerEval_congr_idx (squareParams m)
      (Fin.ext (by simp [j]) : (⟨k + 1 + 1, _⟩ : Fin (m + 2)) = j.succ), layerEval_succ]
    change ((squareParams m).weights j.succ).mulVec (reluVec ((squareParams m).shifts j)
      (layerEval (squareParams m) ⟨k + 1, by omega⟩ z')) = _; rw [ihk]
    have hwj : (squareParams m).weights j.succ = castMatrix
        (squareArch_eq_13 (j := j.succ.succ) (by simp) (by simp [j]) (by simp [j]; omega))
        (squareArch_eq_13 (j := j.succ.castSucc) (by simp [j]) (by simp [j]) (by simp [j]; omega))
        (squareStepMatrix ((4⁻¹ : ℝ) ^ (k + 1))) := by
      dsimp only [squareParams]
      rw [dite_eq_right (by simp [j]), dite_eq_right (by simp [j]; omega),
        dite_eq_right (by simp [j])]; simp [j]
    rw [squareParams_shifts_pos (by simp [j]), hwj, reluVec_castVec, castMatrix_mulVec_castVec,
      squareState_step (c := (4⁻¹ : ℝ) ^ (k + 1))
        (yarotsky_state_mem_Icc k (clipScalar_mem_Icc (z 0))).1]
    ext i; simp only [castVec_apply, Fin.val_cast]
    split_ifs <;> [rw [NeuralNetwork.sawtooth_succ];
      (rw [Finset.sum_range_succ, NeuralNetwork.sawtooth_succ]; ring)]

/-- Exact realization formula for `squareParams m`: outputs the `m`-step Yarotsky approximation
to `(clipScalar (z 0))^2` on all of `ℝ`. -/
theorem eval_squareParams (m : ℕ) (z : Fin 1 → ℝ) (i : Fin (squareArch m (Fin.last (m + 2)))) :
    eval (squareParams m) z i =
      let x := Real.relu (z 0) - Real.relu (z 0 - 1)
      x - ∑ k ∈ Finset.range m, (4⁻¹ : ℝ) ^ (k + 1) * NeuralNetwork.sawtooth (k + 1) x := by
  let x' := clipScalar (z 0); let z' : Fin (squareArch m 0) → ℝ := z
  have hev : eval (squareParams m) z' = ((squareParams m).weights (Fin.last (m + 1))).mulVec
      (reluVec ((squareParams m).shifts (Fin.last m))
        (layerEval (squareParams m) (Fin.last m).castSucc z')) :=
    (eval_def _ z').trans (layerEval_succ (squareParams m) (Fin.last m) z')
  change eval (squareParams m) z' i = _; cases m with
  | zero =>
    have h0' : layerEval (squareParams 0) (Fin.last 0).castSucc z' =
        castVec (squareArch_eq_2 (j := (Fin.last 1).castSucc) (by simp))
          (fun _ : Fin 2 ↦ z 0) := by
      rw [layerEval_congr_idx (squareParams 0)
        (Fin.ext rfl : (Fin.last 0 : Fin 1).castSucc = 0) z', layerEval_squareParams_zero]
      ext t; simp [castVec_apply]; rfl
    have hs0 : (squareParams 0).shifts (Fin.last 0) =
        castVec (squareArch_eq_2 (j := (Fin.last 1).castSucc) (by simp))
          (![0, 1] : Fin 2 → ℝ) := by dsimp only [squareParams]; rw [dite_eq_left (by simp)]
    have hw1 : (squareParams 0).weights (Fin.last 1) = castMatrix
        (by simp [squareArch]) (by simp [squareArch])
        (Matrix.of fun (_ : Fin 1) (k : Fin 2) ↦ if k.val = 0 then (1 : ℝ) else -1) := by
      dsimp only [squareParams]
      rw [dite_eq_right (by simp), dite_eq_left (by simp), dite_eq_left rfl]
    rw [hs0, hw1, square_clip_step _ _ (z 0) _ h0'] at hev
    rw [congrFun hev i, castVec_apply]; simp [clipScalar]
  | succ m' =>
    have hprev := (layerEval_congr_idx (squareParams (m' + 1))
      (Fin.ext (by simp) : (Fin.last (m' + 1) : Fin (m' + 2)).castSucc = ⟨m' + 1, by omega⟩)
      z').trans (layerEval_squareParams_invariant (m' + 1) z m' (Nat.lt_succ_self m'))
    have hw : (squareParams (m' + 1)).weights (Fin.last (m' + 2)) = castMatrix
        (squareArch_eq_1 (j := (Fin.last (m' + 2)).succ) (Or.inr (by simp)))
        (squareArch_eq_13 (j := (Fin.last (m' + 2)).castSucc) (by simp) (by simp) (by simp))
        (squareOutMatrix ((4⁻¹ : ℝ) ^ (m' + 1))) := by
      dsimp only [squareParams]
      rw [dite_eq_right (by simp), dite_eq_left (by simp), dite_eq_right (Nat.succ_ne_zero m')]
    rw [hprev, squareParams_shifts_pos (by simp), hw, reluVec_castVec,
      castMatrix_mulVec_castVec] at hev
    rw [congrFun hev i, castVec_apply, show Fin.cast _ i = (0 : Fin 1) from Fin.eq_zero _,
      squareOut_step (c := (4⁻¹ : ℝ) ^ (m' + 1)) (y := NeuralNetwork.sawtooth m' x')
        (yarotsky_state_mem_Icc m' (clipScalar_mem_Icc (z 0))).1]
    dsimp only [x', clipScalar]; rw [Finset.sum_range_succ, NeuralNetwork.sawtooth_succ]; ring

/-- The output of `squareParams m` lies in `[0, 1]` for every `z : Fin 1 → ℝ`. -/
theorem eval_squareParams_mem_Icc (m : ℕ) (z : Fin 1 → ℝ)
    (i : Fin (squareArch m (Fin.last (m + 2)))) :
    eval (squareParams m) z i ∈ Set.Icc (0 : ℝ) 1 := by
  rw [eval_squareParams]; exact yarotsky_state_mem_Icc m (clipScalar_mem_Icc (z 0))

/-- Signed approximation residual of `squareParams m` on `[0, 1]`:
`eval (squareParams m) ![x] i - x^2 ∈ [0, 4^{-(m+1)}]`. -/
theorem eval_squareParams_sub_sq_mem_Icc (m : ℕ) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1)
    (i : Fin (squareArch m (Fin.last (m + 2)))) :
    eval (squareParams m) ![x] i - x ^ 2 ∈ Set.Icc (0 : ℝ) ((4⁻¹ : ℝ) ^ (m + 1)) := by
  rw [eval_squareParams, show (![x] : Fin 1 → ℝ) 0 = x from rfl]
  change clipScalar x - ∑ k ∈ Finset.range m,
      (4⁻¹ : ℝ) ^ (k + 1) * NeuralNetwork.sawtooth (k + 1) (clipScalar x) - x ^ 2 ∈ _
  rw [clipScalar_eq_self hx, NeuralNetwork.yarotsky_sum_sub_sq m hx, pow_succ]
  have hy := NeuralNetwork.sawtooth_mem_Icc m hx
  have hpow : (0 : ℝ) ≤ (4⁻¹ : ℝ) ^ m := by positivity
  exact ⟨mul_nonneg hpow (by nlinarith [hy.1, hy.2]),
    mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (NeuralNetwork.sawtooth m x - 2⁻¹)]) hpow⟩

/-- Uniform approximation error of `squareParams m` on `[0, 1]`:
`|eval (squareParams m) ![x] i - x^2| ≤ 4^{-(m+1)}`. -/
theorem abs_eval_squareParams_sub_sq_le (m : ℕ) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1)
    (i : Fin (squareArch m (Fin.last (m + 2)))) :
    |eval (squareParams m) ![x] i - x ^ 2| ≤ (4⁻¹ : ℝ) ^ (m + 1) := by
  have hm := eval_squareParams_sub_sq_mem_Icc m hx i; rw [abs_of_nonneg hm.1]; exact hm.2

/-- `squareParams m` is `1`-weight-bounded for every `m : ℕ`. -/
theorem isWeightBounded_squareParams (m : ℕ) : IsWeightBounded (squareParams m) 1 := by
  have hpow : ∀ n : ℕ, |(4⁻¹ : ℝ) ^ n| ≤ 1 := fun n ↦ by
    rw [abs_of_nonneg (by positivity)]; exact pow_le_one₀ (by norm_num) (by norm_num)
  refine ⟨fun j i k ↦ ?_, fun j i ↦ ?_⟩
  · dsimp only [squareParams]; split_ifs
    · rw [castMatrix_apply, Matrix.of_apply]; norm_num
    · rw [castMatrix_apply, Matrix.of_apply]; split_ifs <;> norm_num
    · rw [castMatrix_apply]; exact abs_squareStepMatrix_le_one (hpow m) (Fin.last 12) _
    · rw [castMatrix_apply, Matrix.of_apply]; split_ifs <;> norm_num
    · rw [castMatrix_apply]; exact abs_squareStepMatrix_le_one (hpow _) _ _
  · dsimp only [squareParams]; split_ifs
    · rw [castVec_apply]; generalize Fin.cast _ i = t; fin_cases t <;> norm_num
    · rw [castVec_apply]; exact abs_squareStateShift_le_one _

/-- `hiddenSparsity (squareParams m) ≤ 182 * (m + 1)`. -/
theorem hiddenSparsity_squareParams_le (m : ℕ) :
    hiddenSparsity (squareParams m) ≤ 182 * (m + 1) := by
  rw [hiddenSparsity_def]
  calc ∑ j : Fin (m + 1),
      (matrixSparsity ((squareParams m).weights j.succ) + vecSparsity ((squareParams m).shifts j))
      ≤ ∑ _ : Fin (m + 1), 182 := Finset.sum_le_sum fun j _ ↦ by
        have h1 := matrixSparsity_le ((squareParams m).weights j.succ)
        have h2 := vecSparsity_le ((squareParams m).shifts j)
        have hm := Nat.mul_le_mul (squareArch_le m j.succ.succ) (squareArch_le m j.succ.castSucc)
        have hb := squareArch_le m j.succ.castSucc; omega
    _ = 182 * (m + 1) := by simp [mul_comm]

/-- `totalSparsity (squareParams m) ≤ 184 * (m + 1)`. -/
theorem totalSparsity_squareParams_le (m : ℕ) :
    totalSparsity (squareParams m) ≤ 184 * (m + 1) := by
  rw [totalSparsity_def]
  have h0 := matrixSparsity_le ((squareParams m).weights 0)
  have hmul : squareArch m (0 : Fin (m + 2)).succ * squareArch m (0 : Fin (m + 2)).castSucc = 2 :=
    by simp [squareArch]
  have hh := hiddenSparsity_squareParams_le m; omega

/-- `eval (squareParams m)` belongs to `networkClass (m + 1) (squareArch m) (182 * (m + 1)) 1`. -/
theorem squareParams_mem_networkClass (m : ℕ) :
    eval (squareParams m) ∈ networkClass (m + 1) (squareArch m) (182 * (m + 1)) 1 :=
  ⟨squareParams m, rfl, isWeightBounded_squareParams m, hiddenSparsity_squareParams_le m,
    fun z i ↦ by
      have hm := eval_squareParams_mem_Icc m z i; rw [abs_le]; exact ⟨by linarith [hm.1], hm.2⟩⟩

end Square

/-! ### 3. Weight-Bounded Bivariate Multiplication Networks -/

section Multiplication

private def absLinearParams (a b : ℝ) : Params 1 ![2, 2, 1] :=
  depthOneParams (Matrix.of fun (i k : Fin 2) ↦
    if i.val = 0 then (if k.val = 0 then a else b) else (if k.val = 0 then -a else -b))
    0 (Matrix.of fun (_ : Fin 1) (_ : Fin 2) ↦ (1 : ℝ))
private lemma eval_absLinearParams (a b : ℝ) (z : Fin 2 → ℝ) (i : Fin 1) :
    eval (absLinearParams a b) z i = |a * z 0 + b * z 1| := by
  rw [absLinearParams, eval_depthOneParams]
  have hW0 : (Matrix.of fun (i k : Fin 2) ↦ if i.val = 0 then (if k.val = 0 then a else b)
      else (if k.val = 0 then -a else -b)).mulVec z =
      ![a * z 0 + b * z 1, -(a * z 0 + b * z 1)] := by
    ext r; fin_cases r <;> [simp [Matrix.mulVec_apply_eq_sum, Fin.sum_univ_two];
      (simp [Matrix.mulVec_apply_eq_sum, Fin.sum_univ_two]; ring)]
  rw [hW0, Matrix.mulVec_apply_eq_sum, Fin.sum_univ_two]
  simp only [Matrix.of_apply, reluVec_apply, Pi.zero_apply, sub_zero, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, one_mul]
  rcases le_total 0 (a * z 0 + b * z 1) with ht | ht <;>
    [rw [Real.relu_of_nonneg ht, Real.relu_of_nonpos (by linarith), abs_of_nonneg ht];
     rw [Real.relu_of_nonpos ht, Real.relu_of_nonneg (by linarith), abs_of_nonpos ht]] <;> ring
private lemma isWeightBounded_absLinearParams {a b : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1) :
    IsWeightBounded (absLinearParams a b) 1 := by
  refine isWeightBounded_depthOneParams (fun i k ↦ ?_) (fun _ ↦ by norm_num)
    (fun _ _ ↦ by norm_num)
  dsimp only [Matrix.of_apply]; split_ifs <;> simpa [abs_neg] using ‹_›
private def unitClipParams : Params 1 ![1, 2, 1] :=
  depthOneParams (Matrix.of fun (_ : Fin 2) (_ : Fin 1) ↦ (1 : ℝ)) ![0, 1]
    (Matrix.of fun (_ : Fin 1) (k : Fin 2) ↦ if k.val = 0 then (1 : ℝ) else -1)
private lemma eval_unitClipParams (z : Fin 1 → ℝ) (i : Fin 1) :
    eval unitClipParams z i = clipScalar (z 0) := by
  rw [unitClipParams, eval_depthOneParams, Matrix.mulVec_apply_eq_sum]
  have hcol : (Matrix.of fun (_ : Fin 2) (_ : Fin 1) ↦ (1 : ℝ)).mulVec z = fun _ ↦ z 0 := by
    ext r; simp [Matrix.mulVec_apply_eq_sum]
  rw [hcol]; simp [reluVec_apply, Fin.sum_univ_two, clipScalar]; ring
private lemma isWeightBounded_unitClipParams : IsWeightBounded unitClipParams 1 :=
  isWeightBounded_depthOneParams (fun _ _ ↦ by norm_num) (fun i ↦ by fin_cases i <;> norm_num)
    (fun _ _ ↦ by simp only [Matrix.of_apply]; split_ifs <;> norm_num)
private lemma arch221_last : ![2, 2, 1] (Fin.last (1 + 1)) = 1 := rfl
private abbrev sqAbsArch (m : ℕ) := compArch ![2, 2, 1] (squareArch m)
private def sqAbsBranch (a b : ℝ) (m : ℕ) : Params (1 + 1 + (m + 1)) (sqAbsArch m) :=
  compParams (absLinearParams a b) (squareParams m) (arch221_last.trans (squareArch_zero m).symm)
private lemma sqAbsArch_le (m : ℕ) (j : Fin ((1 + 1 + (m + 1)) + 2)) : sqAbsArch m j ≤ 13 := by
  obtain ⟨v, hv⟩ := j; dsimp only [sqAbsArch]
  rcases lt_trichotomy v 2 with hlt | heq | hgt
  · have h3 : ∀ t : Fin 3, ![2, 2, 1] t ≤ 2 := fun t ↦ by fin_cases t <;> simp
    exact (compArch_lt ![2, 2, 1] (squareArch m) (k := v) (by omega)).le.trans
      ((h3 _).trans (by omega))
  · rw [show (⟨v, hv⟩ : Fin _) = ⟨1 + 1, by omega⟩ from Fin.ext heq, compArch_mid]
    simp [squareArch]
  · rw [show (⟨v, hv⟩ : Fin _) = ⟨1 + 1 + (v - 2), by omega⟩ from Fin.ext (by simp; omega),
      compArch_right _ _ (by omega) (by omega)]; exact squareArch_le m _
private lemma eval_sqAbsBranch (a b : ℝ) (m : ℕ) (z : Fin 2 → ℝ)
    (i : Fin (sqAbsArch m (Fin.last ((1 + 1 + (m + 1)) + 1)))) :
    eval (sqAbsBranch a b m) z i =
      eval (squareParams m) ![|a * z 0 + b * z 1|] (Fin.cast (squareArch_last m).symm 0) := by
  let z' : Fin (![2, 2, 1] 0) → ℝ := z
  have hc := congrFun (eval_compParams (absLinearParams a b) (squareParams m)
    (arch221_last.trans (squareArch_zero m).symm) z') i
  change eval (sqAbsBranch a b m) z i = _ at hc; rw [hc, castVec_apply]
  have hs : castVec (arch221_last.trans (squareArch_zero m).symm)
      (eval (absLinearParams a b) z') = ![|a * z 0 + b * z 1|] := by
    ext k; rw [castVec_apply]
    exact (eval_absLinearParams a b z' _).trans (by simp [Fin.eq_zero k]; rfl)
  rw [hs]; congr 1; exact Fin.ext (by
    have := (Fin.cast (compArch_last _ _) i).isLt.trans_eq (squareArch_last m)
    have := (Fin.cast (squareArch_last m).symm 0).isLt.trans_eq (squareArch_last m); omega)
private lemma totalSparsity_sqAbsBranch_le (a b : ℝ) (m : ℕ) :
    totalSparsity (sqAbsBranch a b m) ≤ 384 * (m + 1) := by
  have hc := totalSparsity_compParams_le (absLinearParams a b) (squareParams m)
    (arch221_last.trans (squareArch_zero m).symm)
  have ha : totalSparsity (absLinearParams a b) ≤ 8 :=
    (totalSparsity_depthOneParams_le _ _ _).trans (by decide)
  have hs := totalSparsity_squareParams_le m; dsimp only [sqAbsBranch] at *; omega

/-- Architecture profile for a single normalized polarization copy inside `mulParams`. -/
@[expose] def mulCopyArch (m : ℕ) : Fin (m + 5) → ℕ :=
  castDepthArch (L₁ := (1 + 1 + m) + 1) (L₂ := m + 3) (by omega)
    (sumArch (compArch ![2, 2, 1] (squareArch m)) (compArch ![2, 2, 1] (squareArch m)))
private lemma mulCopyDepth_eq (m : ℕ) : (1 + 1 + m) + 1 = m + 3 := by omega
private lemma mulCopyArch_eq (m : ℕ) (j : Fin (m + 5)) :
    castDepthArch (mulCopyDepth_eq m) (sumArch (sqAbsArch m) (sqAbsArch m)) j =
      mulCopyArch m j := rfl
private def mulCopyParams (B : ℝ) (m : ℕ) : Params (m + 3) (mulCopyArch m) :=
  transportParams (mulCopyDepth_eq m)
    (scaleOutputParams (B ^ 2 / (Nat.ceil (B ^ 2) : ℝ))
      (sumParams (L := 1 + 1 + m) (sqAbsBranch (2 * B)⁻¹ (2 * B)⁻¹ m)
        (scaleOutputParams (-1) (sqAbsBranch (2 * B)⁻¹ (-(2 * B)⁻¹) m)) rfl rfl))
    (mulCopyArch_eq m)
private lemma mulCopyArch_zero (m : ℕ) : mulCopyArch m 0 = 2 := by
  rw [mulCopyArch, castDepthArch_zero, sumArch_zero]; rfl
private lemma mulCopyArch_last (m : ℕ) : mulCopyArch m (Fin.last (m + 4)) = 1 := by
  rw [mulCopyArch, castDepthArch_last, sumArch_last]
  exact (compArch_last _ _).trans (squareArch_last m)
private lemma mulCopyArch_le (m : ℕ) (j : Fin (m + 5)) : mulCopyArch m j ≤ 26 := by
  rw [mulCopyArch, castDepthArch]; cases Fin.cast _ j using Fin.cases with
  | zero =>
    rw [sumArch_zero]
    exact (compArch_lt ![2, 2, 1] (squareArch m) (Nat.zero_le _)).le.trans (by decide)
  | succ r =>
    cases r using Fin.lastCases with
    | last =>
      change sumArch (sqAbsArch m) (sqAbsArch m) (Fin.last ((1 + 1 + m) + 2)) ≤ 26
      rw [sumArch_last (L := 1 + 1 + m), show sqAbsArch m (Fin.last ((1 + 1 + m) + 2)) = 1 from
        (compArch_last ![2, 2, 1] (squareArch m)).trans (squareArch_last m)]; omega
    | cast r' =>
      rw [sumArch_castSucc_succ]; have h := sqAbsArch_le m r'.castSucc.succ
      dsimp only [sqAbsArch] at h; omega
private lemma eval_mulCopyParams {B : ℝ} (hB : 0 < B) (m : ℕ) (z : Fin (mulCopyArch m 0) → ℝ)
    (i : Fin (mulCopyArch m (Fin.last (m + 4)))) :
    let w := castVec (mulCopyArch_zero m) z
    eval (mulCopyParams B m) z i = (B ^ 2 / (Nat.ceil (B ^ 2) : ℝ)) *
      (eval (squareParams m) ![|w 0 + w 1| / (2 * B)] (Fin.cast (squareArch_last m).symm 0) -
        eval (squareParams m) ![|w 0 - w 1| / (2 * B)] (Fin.cast (squareArch_last m).symm 0)) := by
  let p := sumArch (sqAbsArch m) (sqAbsArch m)
  let θ := scaleOutputParams (B ^ 2 / (Nat.ceil (B ^ 2) : ℝ))
    (sumParams (L := 1 + 1 + m) (sqAbsBranch (2 * B)⁻¹ (2 * B)⁻¹ m)
      (scaleOutputParams (-1) (sqAbsBranch (2 * B)⁻¹ (-(2 * B)⁻¹) m)) rfl rfl)
  let z' :=
    castVec ((mulCopyArch_eq m 0).symm.trans (castDepthArch_zero (mulCopyDepth_eq m) p)) z
  let i' := Fin.cast ((mulCopyArch_eq m (Fin.last (m + 4))).symm.trans
    (castDepthArch_last (mulCopyDepth_eq m) p)) i
  have htr := eval_transportParams (mulCopyDepth_eq m) θ (mulCopyArch_eq m) z i
  change eval (mulCopyParams B m) z i = _ at htr
  have hsum := eval_sumParams_apply (L := 1 + 1 + m) (sqAbsBranch (2 * B)⁻¹ (2 * B)⁻¹ m)
    (scaleOutputParams (-1) (sqAbsBranch (2 * B)⁻¹ (-(2 * B)⁻¹) m)) rfl rfl z' i'
  change eval (sumParams (L := 1 + 1 + m) _ _ rfl rfl) z' i' = _ at hsum
  rw [htr, eval_scaleOutputParams, Pi.smul_apply, smul_eq_mul, hsum]
  simp only [eval_scaleOutputParams, Pi.smul_apply, smul_eq_mul, neg_one_mul]
  let z2 : Fin 2 → ℝ := z'
  change _ * (eval (sqAbsBranch (2 * B)⁻¹ (2 * B)⁻¹ m) z2 _ -
    eval (sqAbsBranch (2 * B)⁻¹ (-(2 * B)⁻¹) m) z2 _) = _
  rw [eval_sqAbsBranch, eval_sqAbsBranch,
    show (2 * B)⁻¹ * z2 0 + (2 * B)⁻¹ * z2 1 = (z2 0 + z2 1) / (2 * B) from by ring,
    show (2 * B)⁻¹ * z2 0 + -(2 * B)⁻¹ * z2 1 = (z2 0 - z2 1) / (2 * B) from by ring,
    abs_div, abs_div, abs_of_pos (by linarith : 0 < 2 * B)]; rfl
private lemma isWeightBounded_mulCopyParams {B : ℝ} (hB : (2⁻¹ : ℝ) ≤ B) (m : ℕ) :
    IsWeightBounded (mulCopyParams B m) 1 := by
  have hpos : 0 < 2 * B := by linarith
  have hinv : |(2 * B)⁻¹| ≤ 1 := by rw [abs_inv, abs_of_pos hpos, inv_le_one₀ hpos]; linarith
  have hneg : |-(2 * B)⁻¹| ≤ 1 := by simpa [abs_neg] using hinv
  have hcp : (0 : ℝ) < (Nat.ceil (B ^ 2) : ℝ) := by
    exact_mod_cast Nat.ceil_pos.mpr (sq_pos_of_pos (by linarith))
  have hc : |B ^ 2 / (Nat.ceil (B ^ 2) : ℝ)| ≤ 1 := by
    rw [abs_of_nonneg (div_nonneg (sq_nonneg B) hcp.le)]
    exact (div_le_one hcp).mpr (Nat.le_ceil _)
  exact isWeightBounded_transportParams _ _ (isWeightBounded_scaleOutputParams hc
    (isWeightBounded_sumParams rfl rfl zero_le_one
      (isWeightBounded_compParams _ zero_le_one (isWeightBounded_absLinearParams hinv hinv)
        (isWeightBounded_squareParams m))
      (isWeightBounded_scaleOutputParams (by norm_num) (isWeightBounded_compParams _ zero_le_one
        (isWeightBounded_absLinearParams hinv hneg) (isWeightBounded_squareParams m)))))
private lemma totalSparsity_mulCopyParams_le (B : ℝ) (m : ℕ) :
    totalSparsity (mulCopyParams B m) ≤ 768 * (m + 1) := by
  rw [mulCopyParams, totalSparsity_transportParams]
  have hsc := (totalSparsity_scaleOutputParams_le (B ^ 2 / (Nat.ceil (B ^ 2) : ℝ))
    (sumParams (L := 1 + 1 + m) (sqAbsBranch (2 * B)⁻¹ (2 * B)⁻¹ m)
      (scaleOutputParams (-1) (sqAbsBranch (2 * B)⁻¹ (-(2 * B)⁻¹) m)) rfl rfl)).trans_eq
    (totalSparsity_sumParams _ _ rfl rfl)
  have h1 := totalSparsity_sqAbsBranch_le (2 * B)⁻¹ (2 * B)⁻¹ m
  have h2 := (totalSparsity_scaleOutputParams_le (-1)
    (sqAbsBranch (2 * B)⁻¹ (-(2 * B)⁻¹) m)).trans (totalSparsity_sqAbsBranch_le _ _ m)
  omega

/-- Architecture profile for the `[0, 1]`-clipped unit-interval multiplication network
`unitMulParams m`: depth `m + 5`, input width `2`, hidden width `≤ 26`, output width `1`. -/
@[expose] def unitMulArch (m : ℕ) : Fin (m + 7) → ℕ := compArch (mulCopyArch m) ![1, 2, 1]
theorem unitMulArch_zero (m : ℕ) : unitMulArch m 0 = 2 :=
  (compArch_lt (mulCopyArch m) ![1, 2, 1] (Nat.zero_le _)).trans (mulCopyArch_zero m)
theorem unitMulArch_last (m : ℕ) : unitMulArch m (Fin.last (m + 6)) = 1 := compArch_last _ _
theorem unitMulArch_le (m : ℕ) (j : Fin (m + 7)) : unitMulArch m j ≤ 26 := by
  obtain ⟨v, hv⟩ := j; dsimp only [unitMulArch]
  rcases lt_trichotomy v ((m + 3) + 1) with hlt | heq | hgt
  · rw [compArch_lt _ _ (by omega)]; exact mulCopyArch_le m _
  · rw [show (⟨v, hv⟩ : Fin (m + 7)) = ⟨(m + 3) + 1, by omega⟩ from Fin.ext heq, compArch_mid]
    simp
  · rw [show (⟨v, hv⟩ : Fin (m + 7)) = ⟨(m + 3) + 1 + (v - (m + 4)), by omega⟩ from
      Fin.ext (by simp; omega), compArch_right _ _ (by omega) (by omega)]
    have h3 : ∀ t : Fin 3, ![1, 2, 1] t ≤ 2 := fun t ↦ by fin_cases t <;> simp
    exact (h3 _).trans (by omega)
private lemma mulCopyArch_last_clip (m : ℕ) :
    mulCopyArch m (Fin.last (m + 4)) = ![1, 2, 1] 0 := mulCopyArch_last m
private lemma unitMulArch_eq (m : ℕ) (j : Fin (m + 7)) :
    compArch (mulCopyArch m) ![1, 2, 1] j = unitMulArch m j := rfl

/-- Depth-`(m + 5)`, width-`(≤ 26)`, `1`-weight-bounded network realizing `[0, 1]`-clipped
multiplication on `[0, 1]^2` to accuracy `(4⁻¹)^(m + 1)`. -/
def unitMulParams (m : ℕ) : Params (m + 5) (unitMulArch m) :=
  castArch (compParams (mulCopyParams 1 m) unitClipParams (mulCopyArch_last_clip m))
    (unitMulArch_eq m)

/-- Exact realization formula for `unitMulParams m`. -/
theorem eval_unitMulParams (m : ℕ) (z : Fin (unitMulArch m 0) → ℝ)
    (i : Fin (unitMulArch m (Fin.last (m + 6)))) :
    let w := castVec (unitMulArch_zero m) z
    let diff := eval (squareParams m) ![|w 0 + w 1| / 2] (Fin.cast (squareArch_last m).symm 0) -
      eval (squareParams m) ![|w 0 - w 1| / 2] (Fin.cast (squareArch_last m).symm 0)
    eval (unitMulParams m) z i = Real.relu diff - Real.relu (diff - 1) := by
  let z0 : Fin (mulCopyArch m 0) → ℝ := castVec (unitMulArch_eq m 0).symm z
  have hca := congrFun (eval_castArch (compParams (mulCopyParams 1 m) unitClipParams
    (mulCopyArch_last_clip m)) (unitMulArch_eq m) z) i
  have hcp := congrFun (eval_compParams (mulCopyParams 1 m) unitClipParams
    (mulCopyArch_last_clip m) z0) (Fin.cast (unitMulArch_eq m (Fin.last (m + 6))).symm i)
  have hm := eval_mulCopyParams zero_lt_one m z0 (Fin.cast (mulCopyArch_last m).symm 0)
  norm_num at hm
  have hc : castVec (mulCopyArch_last_clip m) (eval (mulCopyParams 1 m) z0)
      (Fin.cast (show 1 = ![1, 2, 1] 0 from rfl) 0) =
      eval (mulCopyParams 1 m) z0 (Fin.cast (mulCopyArch_last m).symm 0) := by
    rw [castVec_apply]; congr 1
  exact hca.trans ((castVec_apply _ _ _).trans (hcp.trans ((castVec_apply _ _ _).trans
    ((eval_unitClipParams _ _).trans (congrArg clipScalar (hc.trans hm))))))

/-- `eval (unitMulParams m) z i` lies in `[0, 1]` for every `z`. -/
theorem eval_unitMulParams_mem_Icc (m : ℕ) (z : Fin (unitMulArch m 0) → ℝ)
    (i : Fin (unitMulArch m (Fin.last (m + 6)))) :
    eval (unitMulParams m) z i ∈ Set.Icc (0 : ℝ) 1 := by
  rw [eval_unitMulParams]; exact clipScalar_mem_Icc _

/-- Exact zero preservation of `unitMulParams m` when the first input coordinate vanishes. -/
theorem eval_unitMulParams_zero_left (m : ℕ) (y : ℝ)
    (i : Fin (unitMulArch m (Fin.last (m + 6)))) :
    eval (unitMulParams m) (castVec (unitMulArch_zero m).symm ![0, y]) i = 0 := by
  rw [eval_unitMulParams, show castVec (unitMulArch_zero m) _ 0 = 0 from rfl,
    show castVec (unitMulArch_zero m) _ 1 = y from rfl, zero_add, zero_sub, abs_neg, sub_self]
  simp [Real.relu_def]

/-- Exact zero preservation of `unitMulParams m` when the second input coordinate vanishes. -/
theorem eval_unitMulParams_zero_right (m : ℕ) (x : ℝ)
    (i : Fin (unitMulArch m (Fin.last (m + 6)))) :
    eval (unitMulParams m) (castVec (unitMulArch_zero m).symm ![x, 0]) i = 0 := by
  rw [eval_unitMulParams, show castVec (unitMulArch_zero m) _ 0 = x from rfl,
    show castVec (unitMulArch_zero m) _ 1 = 0 from rfl, add_zero, sub_zero, sub_self]
  simp [Real.relu_def]

private lemma diff_sq_sub_mul_le {B : ℝ} (hB : 0 < B) (m : ℕ) {x y : ℝ}
    (hx : |x| ≤ B) (hy : |y| ≤ B) :
    |B ^ 2 * (eval (squareParams m) ![|x + y| / (2 * B)] (Fin.cast (squareArch_last m).symm 0) -
        eval (squareParams m) ![|x - y| / (2 * B)] (Fin.cast (squareArch_last m).symm 0)) -
        x * y| ≤ B ^ 2 * (4⁻¹ : ℝ) ^ (m + 1) := by
  set a : ℝ := |x + y| / (2 * B); set b : ℝ := |x - y| / (2 * B)
  have ha : a ∈ Set.Icc (0 : ℝ) 1 := ⟨div_nonneg (abs_nonneg _) (by linarith),
    (div_le_one (by linarith)).mpr ((abs_add_le x y).trans (by linarith))⟩
  have hb : b ∈ Set.Icc (0 : ℝ) 1 := ⟨div_nonneg (abs_nonneg _) (by linarith),
    (div_le_one (by linarith)).mpr ((abs_sub x y).trans (by linarith))⟩
  have hpol : B ^ 2 * (a ^ 2 - b ^ 2) = x * y := by
    have hBne : B ≠ 0 := ne_of_gt hB; simp only [a, b, div_pow, sq_abs]; field_simp; ring
  have h1 := eval_squareParams_sub_sq_mem_Icc m ha (Fin.cast (squareArch_last m).symm 0)
  have h2 := eval_squareParams_sub_sq_mem_Icc m hb (Fin.cast (squareArch_last m).symm 0)
  rw [← hpol, ← mul_sub, abs_mul, abs_of_nonneg (sq_nonneg B)]
  exact mul_le_mul_of_nonneg_left
    (abs_le.mpr ⟨by linarith [h1.1, h2.2], by linarith [h1.2, h2.1]⟩) (sq_nonneg B)

/-- Uniform approximation error of `unitMulParams m` on `[0, 1]^2`:
`|eval (unitMulParams m) (castVec _ ![x, y]) i - x * y| ≤ 4^{-(m+1)}`. -/
theorem abs_eval_unitMulParams_sub_mul_le (m : ℕ) {x y : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1)
    (i : Fin (unitMulArch m (Fin.last (m + 6)))) :
    |eval (unitMulParams m) (castVec (unitMulArch_zero m).symm ![x, y]) i - x * y| ≤
      (4⁻¹ : ℝ) ^ (m + 1) := by
  rw [eval_unitMulParams, show castVec (unitMulArch_zero m) _ 0 = x from rfl,
    show castVec (unitMulArch_zero m) _ 1 = y from rfl]
  have hdiff := diff_sq_sub_mul_le zero_lt_one m
    (abs_le.mpr ⟨by linarith [hx.1], hx.2⟩) (abs_le.mpr ⟨by linarith [hy.1], hy.2⟩)
  rw [one_pow, one_mul, one_mul, mul_one] at hdiff
  have hxy : x * y ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨mul_nonneg hx.1 hy.1, (mul_le_mul hx.2 hy.2 hy.1 zero_le_one).trans_eq (one_mul 1)⟩
  exact (clipScalar_contractive hxy).trans hdiff

/-- `unitMulParams m` is `1`-weight-bounded for every `m : ℕ`. -/
theorem isWeightBounded_unitMulParams (m : ℕ) : IsWeightBounded (unitMulParams m) 1 :=
  (isWeightBounded_castArch _ (unitMulArch_eq m) 1).mpr (isWeightBounded_compParams _ zero_le_one
    (isWeightBounded_mulCopyParams (by norm_num) m) isWeightBounded_unitClipParams)

/-- `totalSparsity (unitMulParams m) ≤ 1550 * (m + 1)`. -/
theorem totalSparsity_unitMulParams_le (m : ℕ) :
    totalSparsity (unitMulParams m) ≤ 1550 * (m + 1) := by
  rw [unitMulParams, totalSparsity_castArch]
  have hc :=
    totalSparsity_compParams_le (mulCopyParams 1 m) unitClipParams (mulCopyArch_last_clip m)
  have hm := totalSparsity_mulCopyParams_le 1 m
  have hu : totalSparsity unitClipParams ≤ 6 :=
    (totalSparsity_depthOneParams_le _ _ _).trans (by decide)
  omega
/-- `hiddenSparsity (unitMulParams m) ≤ 1550 * (m + 1)`. -/
theorem hiddenSparsity_unitMulParams_le (m : ℕ) :
    hiddenSparsity (unitMulParams m) ≤ 1550 * (m + 1) :=
  (hiddenSparsity_le_totalSparsity _).trans (totalSparsity_unitMulParams_le m)

/-- `eval (unitMulParams m)` belongs to
`networkClass (m + 5) (unitMulArch m) (1550 * (m + 1)) 1`. -/
theorem unitMulParams_mem_networkClass (m : ℕ) :
    eval (unitMulParams m) ∈ networkClass (m + 5) (unitMulArch m) (1550 * (m + 1)) 1 :=
  ⟨unitMulParams m, rfl, isWeightBounded_unitMulParams m, hiddenSparsity_unitMulParams_le m,
    fun z i ↦ by
      have hm := eval_unitMulParams_mem_Icc m z i; rw [abs_le]; exact ⟨by linarith [hm.1], hm.2⟩⟩

/-- Architecture profile for the general bivariate multiplication network `mulParams B m` on
`[-B, B]^2`: depth `m + 3`, input width `2`, hidden width `≤ 26 * Nat.ceil (B^2) + 2`, and
output width `1`. -/
@[expose] def mulArch (B : ℝ) (m : ℕ) : Fin (m + 5) → ℕ :=
  sumFinArch 2 1 (fun _ : Fin (Nat.ceil (B ^ 2)) ↦ mulCopyArch m)
theorem mulArch_zero (B : ℝ) (m : ℕ) : mulArch B m 0 = 2 := sumFinArch_zero _
theorem mulArch_last (B : ℝ) (m : ℕ) : mulArch B m (Fin.last (m + 4)) = 1 :=
  sumFinArch_last _ fun _ ↦ mulCopyArch_last m
theorem mulArch_le (B : ℝ) (m : ℕ) (j : Fin (m + 5)) :
    mulArch B m j ≤ 26 * Nat.ceil (B ^ 2) + 2 := by
  cases j using Fin.cases with
  | zero => rw [mulArch_zero]; omega
  | succ r =>
    cases r using Fin.lastCases with
    | last => exact (mulArch_last B m).le.trans (by omega)
    | cast r' =>
      rw [mulArch, sumFinArch_hidden_eq, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        smul_eq_mul]
      have h := mulCopyArch_le m r'.castSucc.succ; nlinarith
private lemma mulArch_eq (B : ℝ) (m : ℕ) (j : Fin (m + 5)) :
    sumFinArch 2 1 (fun _ : Fin (Nat.ceil (B ^ 2)) ↦ mulCopyArch m) j = mulArch B m j := rfl

/-- Depth-`(m + 3)`, `1`-weight-bounded network approximating `(x, y) ↦ x * y` on `[-B, B]^2`
(for `2⁻¹ ≤ B`) to uniform accuracy `B^2 * 4^{-(m+1)}`, with global bound `|eval| ≤ B^2`. -/
def mulParams (B : ℝ) (m : ℕ) : Params (m + 3) (mulArch B m) :=
  castArch (sumFinParams (L := m + 2) (fun _ : Fin (Nat.ceil (B ^ 2)) ↦ mulCopyParams B m)
    (fun _ ↦ mulCopyArch_zero m) (fun _ ↦ mulCopyArch_last m)) (mulArch_eq B m)

/-- Exact realization formula for `mulParams B m` when `0 < B`. -/
theorem eval_mulParams {B : ℝ} (hB : 0 < B) (m : ℕ) (z : Fin (mulArch B m 0) → ℝ)
    (i : Fin (mulArch B m (Fin.last (m + 4)))) :
    let w := castVec (mulArch_zero B m) z
    eval (mulParams B m) z i = B ^ 2 *
      (eval (squareParams m) ![|w 0 + w 1| / (2 * B)] (Fin.cast (squareArch_last m).symm 0) -
        eval (squareParams m) ![|w 0 - w 1| / (2 * B)] (Fin.cast (squareArch_last m).symm 0)) := by
  have hceil_ne : (Nat.ceil (B ^ 2) : ℝ) ≠ 0 :=
    ne_of_gt (by exact_mod_cast Nat.ceil_pos.mpr (sq_pos_of_pos hB))
  have hca := eval_castArch (sumFinParams (L := m + 2)
    (fun _ : Fin (Nat.ceil (B ^ 2)) ↦ mulCopyParams B m)
    (fun _ ↦ mulCopyArch_zero m) (fun _ ↦ mulCopyArch_last m)) (mulArch_eq B m) z
  have hsf := eval_sumFinParams_apply (L := m + 2)
    (fun _ : Fin (Nat.ceil (B ^ 2)) ↦ mulCopyParams B m)
    (fun _ ↦ mulCopyArch_zero m) (fun _ ↦ mulCopyArch_last m)
    (castVec (mulArch_eq B m 0).symm z) (Fin.cast (mulArch_eq B m (Fin.last (m + 4))).symm i)
  rw [mulParams, hca, castVec_apply, hsf]
  refine (Finset.sum_congr rfl fun _ _ ↦ by rw [eval_mulCopyParams hB m]).trans ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
    mul_div_cancel₀ _ hceil_ne]; rfl

/-- Global `L^∞` bound `|eval (mulParams B m) z i| ≤ B^2` valid for all `z` when `0 < B`. -/
theorem abs_eval_mulParams_le {B : ℝ} (hB : 0 < B) (m : ℕ) (z : Fin (mulArch B m 0) → ℝ)
    (i : Fin (mulArch B m (Fin.last (m + 4)))) : |eval (mulParams B m) z i| ≤ B ^ 2 := by
  let w := castVec (mulArch_zero B m) z
  rw [eval_mulParams hB, abs_mul, abs_of_nonneg (sq_nonneg B)]
  have h1 :=
    eval_squareParams_mem_Icc m ![|w 0 + w 1| / (2 * B)] (Fin.cast (squareArch_last m).symm 0)
  have h2 :=
    eval_squareParams_mem_Icc m ![|w 0 - w 1| / (2 * B)] (Fin.cast (squareArch_last m).symm 0)
  exact mul_le_of_le_one_right (sq_nonneg B)
    (abs_le.mpr ⟨by linarith [h1.1, h2.2], by linarith [h1.2, h2.1]⟩)

/-- Uniform approximation error of `mulParams B m` on `[-B, B]^2` for `0 < B`:
`|eval (mulParams B m) (castVec _ ![x, y]) i - x * y| ≤ B^2 * 4^{-(m+1)}`. -/
theorem abs_eval_mulParams_sub_mul_le {B : ℝ} (hB : 0 < B) (m : ℕ) {x y : ℝ}
    (hx : |x| ≤ B) (hy : |y| ≤ B) (i : Fin (mulArch B m (Fin.last (m + 4)))) :
    |eval (mulParams B m) (castVec (mulArch_zero B m).symm ![x, y]) i - x * y| ≤
      B ^ 2 * (4⁻¹ : ℝ) ^ (m + 1) := by
  rw [eval_mulParams hB, show castVec (mulArch_zero B m) _ 0 = x from rfl,
    show castVec (mulArch_zero B m) _ 1 = y from rfl]; exact diff_sq_sub_mul_le hB m hx hy

/-- `mulParams B m` is `1`-weight-bounded whenever `2⁻¹ ≤ B`. -/
theorem isWeightBounded_mulParams {B : ℝ} (hB : (2⁻¹ : ℝ) ≤ B) (m : ℕ) :
    IsWeightBounded (mulParams B m) 1 :=
  (isWeightBounded_castArch _ (mulArch_eq B m) 1).mpr
    (isWeightBounded_sumFinParams zero_le_one _ _ fun _ ↦ isWeightBounded_mulCopyParams hB m)

/-- `totalSparsity (mulParams B m) ≤ 768 * Nat.ceil (B ^ 2) * (m + 1)`. -/
theorem totalSparsity_mulParams_le (B : ℝ) (m : ℕ) :
    totalSparsity (mulParams B m) ≤ 768 * Nat.ceil (B ^ 2) * (m + 1) := by
  rw [mulParams, totalSparsity_castArch, totalSparsity_sumFinParams_eq, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  have h := totalSparsity_mulCopyParams_le B m; nlinarith
/-- `hiddenSparsity (mulParams B m) ≤ 768 * Nat.ceil (B ^ 2) * (m + 1)`. -/
theorem hiddenSparsity_mulParams_le (B : ℝ) (m : ℕ) :
    hiddenSparsity (mulParams B m) ≤ 768 * Nat.ceil (B ^ 2) * (m + 1) :=
  (hiddenSparsity_le_totalSparsity _).trans (totalSparsity_mulParams_le B m)

/-- `eval (mulParams B m)` belongs to
`networkClass (m + 3) (mulArch B m) (768 * Nat.ceil (B ^ 2) * (m + 1)) (B ^ 2)` for `2⁻¹ ≤ B`. -/
theorem mulParams_mem_networkClass {B : ℝ} (hB : (2⁻¹ : ℝ) ≤ B) (m : ℕ) :
    eval (mulParams B m) ∈
      networkClass (m + 3) (mulArch B m) (768 * Nat.ceil (B ^ 2) * (m + 1)) (B ^ 2) :=
  ⟨mulParams B m, rfl, isWeightBounded_mulParams hB m, hiddenSparsity_mulParams_le B m,
    fun z i ↦ abs_eval_mulParams_le (by linarith) m z i⟩

end Multiplication

/-! ### 4. Multi-Factor Unit-Cube Product Network -/

section Product

/-- Depth of the balanced binary product tree at height `r` and squaring precision `m`. -/
@[expose] def treeDepth (r m : ℕ) : ℕ := 1 + r * (m + 7)
private lemma treeDepth_zero (m : ℕ) : 1 = treeDepth 0 m := by simp [treeDepth]
private lemma treeDepth_succ_pad (r m : ℕ) :
    1 + (treeDepth (r + 1) m - 1) = treeDepth (r + 1) m := by simp [treeDepth]
private lemma treeDepth_succ_comp (r m : ℕ) :
    0 + 1 + treeDepth r m + 1 + (m + 5) = treeDepth (r + 1) m := by simp [treeDepth]; ring

/-- Base depth-`1` architecture for `k = 0` or `k = 1` factors in the product tree. -/
@[expose] def prodTreeBaseArch (k : ℕ) : Fin 3 → ℕ := if k = 1 then ![1, 2, 1] else ![k, 1, 1]
private lemma prodTreeBaseArch_zero (k : ℕ) : prodTreeBaseArch k 0 = k := by
  dsimp only [prodTreeBaseArch]; split_ifs with h <;> simp [h]
private lemma prodTreeBaseArch_last (k : ℕ) : prodTreeBaseArch k (Fin.last 2) = 1 := by
  dsimp only [prodTreeBaseArch]; split_ifs <;> rfl
private lemma prodTreeBaseArch_le (k : ℕ) (j : Fin 3) : prodTreeBaseArch k j ≤ 52 * max k 1 := by
  dsimp only [prodTreeBaseArch]; split_ifs <;> · fin_cases j <;> simp <;> omega

/-- Architecture profile for the balanced binary product tree at height `r` on `k` inputs. -/
def prodTreeArch (r k m : ℕ) : Fin (treeDepth r m + 2) → ℕ :=
  Nat.rec (motive := fun r ↦ (k : ℕ) → Fin (treeDepth r m + 2) → ℕ)
    (fun k ↦ castDepthArch (treeDepth_zero m) (prodTreeBaseArch k))
    (fun r ih k ↦ if k ≤ 1 then castDepthArch (treeDepth_succ_pad r m)
        (padArch (prodTreeBaseArch k) (treeDepth (r + 1) m - 1))
      else castDepthArch (treeDepth_succ_comp r m)
        (compArch (parallelArch (compArch ![k, k / 2] (ih (k / 2)))
          (compArch ![k, k - k / 2] (ih (k - k / 2)))) (unitMulArch m))) r k
private lemma prodTreeArch_zero_depth (k m : ℕ) :
    prodTreeArch 0 k m = castDepthArch (treeDepth_zero m) (prodTreeBaseArch k) := rfl
private lemma prodTreeArch_succ_pos {r k m : ℕ} (hk : k ≤ 1) :
    prodTreeArch (r + 1) k m = castDepthArch (treeDepth_succ_pad r m)
      (padArch (prodTreeBaseArch k) (treeDepth (r + 1) m - 1)) := by
  simp only [prodTreeArch, hk, ↓reduceIte]
private lemma prodTreeArch_succ_neg {r k m : ℕ} (hk : ¬ k ≤ 1) :
    prodTreeArch (r + 1) k m = castDepthArch (treeDepth_succ_comp r m)
      (compArch (parallelArch (compArch ![k, k / 2] (prodTreeArch r (k / 2) m))
        (compArch ![k, k - k / 2] (prodTreeArch r (k - k / 2) m))) (unitMulArch m)) := by
  simp only [prodTreeArch, hk, ↓reduceIte]
private lemma prodTreeArch_zero : ∀ (r k m : ℕ), prodTreeArch r k m 0 = k
  | 0, k, m => by rw [prodTreeArch_zero_depth, castDepthArch_zero, prodTreeBaseArch_zero]
  | r + 1, k, m => by
    by_cases hk : k ≤ 1
    · rw [prodTreeArch_succ_pos hk, castDepthArch_zero, padArch_zero_idx, prodTreeBaseArch_zero]
    · rw [prodTreeArch_succ_neg hk, castDepthArch_zero]; rfl
private lemma prodTreeArch_last :
    ∀ (r k m : ℕ), prodTreeArch r k m (Fin.last (treeDepth r m + 1)) = 1
  | 0, k, m => by rw [prodTreeArch_zero_depth, castDepthArch_last]; exact prodTreeBaseArch_last k
  | r + 1, k, m => by
    by_cases hk : k ≤ 1
    · rw [prodTreeArch_succ_pos hk, castDepthArch_last, padArch_last]
      exact prodTreeBaseArch_last k
    · rw [prodTreeArch_succ_neg hk, castDepthArch_last, compArch_last, unitMulArch_last]
private lemma padArch_le_max {L k : ℕ} (t : ℕ) (p : Fin (L + 2) → ℕ)
    (hmax : ∀ l, p l ≤ 52 * max k 1) (hlast : p (Fin.last (L + 1)) = 1)
    (l : Fin (L + t + 2)) : padArch p t l ≤ 52 * max k 1 := by
  have hm52 : 2 ≤ 52 * max k 1 := by have := le_max_right k 1; omega
  induction t with
  | zero => exact hmax l
  | succ t iht =>
    have hpl : padArch p t (Fin.last (L + t + 1)) = 1 := (padArch_last p t).trans hlast
    change compArch (padArch p t)
      ![padArch p t (Fin.last (L + t + 1)), padArch p t (Fin.last (L + t + 1))] l ≤ 52 * max k 1
    rcases lt_trichotomy l.val (L + t + 1) with hl | hl | hl
    · rw [show l = ⟨l.val, by omega⟩ from Fin.ext rfl, compArch_lt _ _ (by omega)]; exact iht _
    · rw [show l = ⟨L + t + 1, by omega⟩ from Fin.ext hl, compArch_mid, hpl]; dsimp; omega
    · have := l.isLt; rw [show l = Fin.last (L + t + 2) from Fin.ext (by simp; omega),
        compArch_last]; change padArch p t (Fin.last (L + t + 1)) ≤ _; rw [hpl]; omega
private abbrev prodTreeStepArch (k r m : ℕ) :=
  compArch (parallelArch (compArch ![k, k / 2] (prodTreeArch r (k / 2) m))
    (compArch ![k, k - k / 2] (prodTreeArch r (k - k / 2) m))) (unitMulArch m)
private lemma prodTreeStepArch_le {r k m : ℕ} (hk : ¬ k ≤ 1)
    (h1 : ∀ j, prodTreeArch r (k / 2) m j ≤ 52 * max (k / 2) 1)
    (h2 : ∀ j, prodTreeArch r (k - k / 2) m j ≤ 52 * max (k - k / 2) 1)
    (j' : Fin (0 + 1 + treeDepth r m + 1 + (m + 5) + 2)) :
    prodTreeStepArch k r m j' ≤ 52 * max k 1 := by
  have hcomp : ∀ (s : ℕ), 1 ≤ s → ∀ (q : Fin (treeDepth r m + 2) → ℕ), q 0 = s →
      (∀ l, q l ≤ 52 * max s 1) → ∀ (i' : Fin (1 + treeDepth r m + 2)), i'.val ≠ 0 →
      compArch ![k, s] q i' ≤ 52 * s := fun s hs1 q hq0 hq i' hi0 ↦ by
    have := i'.isLt; rcases lt_trichotomy i'.val 1 with hi | hi | hi
    · omega
    · rw [show i' = ⟨1, by omega⟩ from Fin.ext hi, compArch_mid, hq0]; omega
    · rw [show i' = ⟨1 + (i'.val - 1), by omega⟩ from Fin.ext (by simp; omega),
        compArch_right _ _ (by omega) (by omega)]
      exact (hq _).trans (by simp [Nat.max_eq_left hs1])
  have hj't := j'.isLt; dsimp only [prodTreeStepArch]
  rcases lt_trichotomy j'.val (treeDepth r m + 2) with hj | hj | hj
  · by_cases hj0 : j'.val = 0
    · rw [show j' = 0 from Fin.ext hj0]
      refine (compArch_lt _ (unitMulArch m) (Nat.zero_le _)).le.trans ?_
      rw [show (⟨0, by omega⟩ : Fin (0 + 1 + treeDepth r m + 2)) = 0 from rfl, parallelArch_zero]
      exact (compArch_lt _ _ (Nat.zero_le _)).le.trans (by dsimp; omega)
    · rw [show j' = ⟨j'.val, by omega⟩ from rfl, compArch_lt _ _ (by omega)]
      let r' : Fin (0 + 1 + treeDepth r m + 1) := ⟨j'.val - 1, by omega⟩
      rw [show (⟨j'.val, by omega⟩ : Fin (0 + 1 + treeDepth r m + 2)) = r'.succ from
        Fin.ext (by simp [r']; omega), parallelArch_succ]
      have ha := hcomp (k / 2) (by omega) _ (prodTreeArch_zero r _ m) h1 r'.succ (by simp)
      have hb := hcomp (k - k / 2) (by omega) _ (prodTreeArch_zero r _ m) h2 r'.succ (by simp)
      omega
  · rw [show j' = ⟨0 + 1 + treeDepth r m + 1, by omega⟩ from Fin.ext (by simp; omega),
      compArch_mid, unitMulArch_zero]; omega
  · rw [show j' = ⟨0 + 1 + treeDepth r m + 1 + (j'.val - (0 + 1 + treeDepth r m + 1)), by omega⟩
      from Fin.ext (by simp; omega), compArch_right _ _ (by omega) (by omega)]
    exact (unitMulArch_le m _).trans (by omega)
private lemma prodTreeArch_le :
    ∀ (r k m : ℕ) (j : Fin (treeDepth r m + 2)), prodTreeArch r k m j ≤ 52 * max k 1
  | 0, k, m, _ => by rw [prodTreeArch_zero_depth, castDepthArch]; exact prodTreeBaseArch_le k _
  | r + 1, k, m, _ => by
    by_cases hk : k ≤ 1
    · rw [prodTreeArch_succ_pos hk, castDepthArch]
      exact padArch_le_max _ _ (prodTreeBaseArch_le k) (prodTreeBaseArch_last k) _
    · rw [prodTreeArch_succ_neg hk, castDepthArch]
      exact prodTreeStepArch_le hk
        (prodTreeArch_le r (k / 2) m) (prodTreeArch_le r (k - k / 2) m) _
private def prodTreeBaseParams (k : ℕ) : Params 1 (prodTreeBaseArch k) :=
  if hk1 : k = 1 then
    castArch unitClipParams (fun _ ↦ by subst hk1; dsimp only [prodTreeBaseArch]; simp)
  else castArch (constParams k (fun _ : Fin 1 ↦ (1 : ℝ)))
    (fun _ ↦ by dsimp only [prodTreeBaseArch]; simp [hk1])
private lemma eval_prodTreeBaseParams_one (z : Fin (prodTreeBaseArch 1 0) → ℝ)
    (i : Fin (prodTreeBaseArch 1 (Fin.last 2))) :
    eval (prodTreeBaseParams 1) z i =
      clipScalar (z (Fin.cast (prodTreeBaseArch_zero 1).symm 0)) := by
  rw [prodTreeBaseParams, dite_eq_left rfl, eval_castArch, castVec_apply]
  exact (eval_unitClipParams (castVec (by rw [prodTreeBaseArch_zero]) z) _).trans rfl
private lemma eval_prodTreeBaseParams_zero {k : ℕ} (hk1 : k ≠ 1)
    (z : Fin (prodTreeBaseArch k 0) → ℝ) (i : Fin (prodTreeBaseArch k (Fin.last 2))) :
    eval (prodTreeBaseParams k) z i = 1 := by
  rw [prodTreeBaseParams, dite_eq_right hk1, eval_castArch, castVec_apply]
  exact congrFun (eval_constParams k _ _) _
private lemma eval_prodTreeBaseParams_mem_Icc (k : ℕ) (z : Fin (prodTreeBaseArch k 0) → ℝ)
    (i : Fin (prodTreeBaseArch k (Fin.last 2))) :
    eval (prodTreeBaseParams k) z i ∈ Set.Icc (0 : ℝ) 1 := by
  by_cases hk1 : k = 1
  · subst hk1; rw [eval_prodTreeBaseParams_one]; exact clipScalar_mem_Icc _
  · rw [eval_prodTreeBaseParams_zero hk1]; norm_num
private lemma eval_prodTreeBaseParams_cases {k : ℕ} (hk : k ≤ 1) (z : Fin k → ℝ)
    (i : Fin (prodTreeBaseArch k (Fin.last 2))) :
    (k = 0 → eval (prodTreeBaseParams k) (castVec (prodTreeBaseArch_zero k).symm z) i = 1) ∧
    (∀ hk1 : k = 1, eval (prodTreeBaseParams k) (castVec (prodTreeBaseArch_zero k).symm z) i =
      clipScalar (z (Fin.cast hk1.symm 0))) := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hk with rfl | rfl
  · exact ⟨fun _ ↦ eval_prodTreeBaseParams_zero (by decide) _ _, fun h ↦ by omega⟩
  · exact ⟨fun h ↦ by omega,
      fun _ ↦ by rw [eval_prodTreeBaseParams_one]; simp only [castVec_apply]; congr 2⟩
private lemma prodTreeBranch_zero (k s r m : ℕ) :
    compArch ![k, s] (prodTreeArch r s m) 0 = k := rfl
private lemma prodTreeStepBridge (k r m : ℕ) :
    parallelArch (compArch ![k, k / 2] (prodTreeArch r (k / 2) m))
      (compArch ![k, k - k / 2] (prodTreeArch r (k - k / 2) m))
      (Fin.last (0 + 1 + treeDepth r m + 1)) = unitMulArch m 0 := by
  rw [show (Fin.last (0 + 1 + treeDepth r m + 1) : Fin (0 + 1 + treeDepth r m + 2)) =
      (Fin.last (0 + 1 + treeDepth r m)).succ from rfl, parallelArch_succ,
    show (Fin.last (0 + 1 + treeDepth r m) : Fin (0 + 1 + treeDepth r m + 1)).succ =
      Fin.last (0 + 1 + treeDepth r m + 1) from rfl,
    compArch_last, prodTreeArch_last, compArch_last, prodTreeArch_last, unitMulArch_zero]
private def prodTreeStep {r k m : ℕ} (_hk : ¬ k ≤ 1)
    (θ₁ : Params (treeDepth r m) (prodTreeArch r (k / 2) m))
    (θ₂ : Params (treeDepth r m) (prodTreeArch r (k - k / 2) m)) :
    Params (0 + 1 + treeDepth r m + 1 + (m + 5)) (prodTreeStepArch k r m) :=
  compParams (parallelParams
    (compParams (coordParams (fun i : Fin (k / 2) ↦ (⟨i.val, by omega⟩ : Fin k)))
      θ₁ (prodTreeArch_zero r (k / 2) m).symm)
    (compParams (coordParams
        (fun i : Fin (k - k / 2) ↦ (⟨k / 2 + i.val, by have := i.isLt; omega⟩ : Fin k)))
      θ₂ (prodTreeArch_zero r (k - k / 2) m).symm)
    ((prodTreeBranch_zero k (k / 2) r m).trans (prodTreeBranch_zero k (k - k / 2) r m).symm))
    (unitMulParams m) (prodTreeStepBridge k r m)
private lemma eval_coordComp {k s L : ℕ} {q : Fin (L + 2) → ℕ} (idx : Fin s → Fin k)
    (θ : Params L q) (hq0 : s = q 0) (hqL : q (Fin.last (L + 1)) = 1) (z : Fin k → ℝ) :
    eval (compParams (coordParams idx) θ hq0) z
        (Fin.cast (compArch_last ![k, s] q).symm (Fin.cast hqL.symm 0)) =
      eval θ (castVec hq0 fun j ↦ z (idx j)) (Fin.cast hqL.symm 0) := by
  let z0 : Fin (![k, s] 0) → ℝ := z; have hq0' : ![k, s] (Fin.last (0 + 1)) = q 0 := hq0
  have hc := congrFun (eval_compParams (coordParams idx) θ hq0 z0)
    (Fin.cast (compArch_last ![k, s] q).symm (Fin.cast hqL.symm 0))
  rw [hc, castVec_apply]; congr 1; ext j; rw [castVec_apply]
  exact (eval_coordParams idx z (Fin.cast hq0'.symm j)).trans rfl
private lemma eval_prodTreeStep {r k m : ℕ} (hk : ¬ k ≤ 1)
    (θ₁ : Params (treeDepth r m) (prodTreeArch r (k / 2) m))
    (θ₂ : Params (treeDepth r m) (prodTreeArch r (k - k / 2) m))
    (z : Fin k → ℝ) (i : Fin (prodTreeStepArch k r m (Fin.last _))) :
    let p₁ := eval θ₁ (castVec (prodTreeArch_zero r (k / 2) m).symm
      fun j ↦ z ⟨j.val, by omega⟩) (Fin.cast (prodTreeArch_last r (k / 2) m).symm 0)
    let p₂ := eval θ₂ (castVec (prodTreeArch_zero r (k - k / 2) m).symm
      fun j ↦ z ⟨k / 2 + j.val, by have := j.isLt; omega⟩)
      (Fin.cast (prodTreeArch_last r (k - k / 2) m).symm 0)
    eval (prodTreeStep hk θ₁ θ₂) z i = eval (unitMulParams m)
      (castVec (unitMulArch_zero m).symm ![p₁, p₂]) (Fin.cast (unitMulArch_last m).symm 0) := by
  intro p₁ p₂
  let idx₁ : Fin (k / 2) → Fin k := fun j ↦ ⟨j.val, by omega⟩
  let idx₂ : Fin (k - k / 2) → Fin k := fun j ↦ ⟨k / 2 + j.val, by have := j.isLt; omega⟩
  let left := compParams (coordParams idx₁) θ₁ (prodTreeArch_zero r (k / 2) m).symm
  let right := compParams (coordParams idx₂) θ₂ (prodTreeArch_zero r (k - k / 2) m).symm
  let hpar0 := (prodTreeBranch_zero k (k / 2) r m).trans
    (prodTreeBranch_zero k (k - k / 2) r m).symm
  let zl : Fin (compArch ![k, k / 2] (prodTreeArch r (k / 2) m) 0) → ℝ := z
  have hl1 : compArch ![k, k / 2] (prodTreeArch r (k / 2) m)
      (Fin.last (0 + 1 + treeDepth r m + 1)) = 1 :=
    (compArch_last _ _).trans (prodTreeArch_last _ _ _)
  have hl2 : compArch ![k, k - k / 2] (prodTreeArch r (k - k / 2) m)
      (Fin.last (0 + 1 + treeDepth r m + 1)) = 1 :=
    (compArch_last _ _).trans (prodTreeArch_last _ _ _)
  have hpair2 : castVec (unitMulArch_zero m) (castVec (prodTreeStepBridge k r m)
      (eval (parallelParams left right hpar0) zl)) = ![p₁, p₂] := by
    ext idx; rw [castVec_apply, castVec_apply]
    rw [congrFun (eval_parallelParams left right hpar0 zl) _, castVec_apply]
    cases idx using Fin.cases with
    | zero =>
      rw [show Fin.cast (parallelArch_succ _ _ (Fin.last (0 + 1 + treeDepth r m))) (Fin.cast _
        (Fin.cast _ 0)) = Fin.castAdd _ (Fin.cast hl1.symm 0) from Fin.ext rfl]
      exact (Fin.append_left _ _ _).trans (eval_coordComp idx₁ θ₁ _ (prodTreeArch_last r _ m) z)
    | succ idx' =>
      obtain rfl : idx' = 0 := Fin.eq_zero idx'
      rw [show Fin.cast (parallelArch_succ _ _ (Fin.last (0 + 1 + treeDepth r m))) (Fin.cast _
          (Fin.cast _ (0 : Fin 1).succ)) = Fin.natAdd _ (Fin.cast hl2.symm 0) from
        Fin.ext (by change 1 = compArch ![k, k / 2] _ (Fin.last _) + 0; rw [hl1])]
      exact (Fin.append_right _ _ _).trans ((congrArg (fun u ↦ eval right u _)
        (by ext t; rw [castVec_apply]; rfl)).trans
          (eval_coordComp idx₂ θ₂ _ (prodTreeArch_last r _ m) z))
  have hc := congrFun (eval_compParams (parallelParams left right hpar0) (unitMulParams m)
    (prodTreeStepBridge k r m) zl) i
  change eval (prodTreeStep hk θ₁ θ₂) z i = _ at hc
  rw [hc, castVec_apply, show castVec (prodTreeStepBridge k r m)
    (eval (parallelParams left right hpar0) zl) = castVec (unitMulArch_zero m).symm ![p₁, p₂] from
    by rw [← hpair2, castVec_castVec, castVec_castVec]]
  congr 1; exact Fin.ext (by
    have h1 := (Fin.cast (compArch_last _ _) i).isLt.trans_eq (unitMulArch_last m)
    have h2 := (Fin.cast (unitMulArch_last m).symm 0).isLt.trans_eq (unitMulArch_last m); omega)
private lemma totalSparsity_prodTreeStep_le {r k m : ℕ} (hk : ¬ k ≤ 1)
    (θ₁ : Params (treeDepth r m) (prodTreeArch r (k / 2) m))
    (θ₂ : Params (treeDepth r m) (prodTreeArch r (k - k / 2) m)) :
    totalSparsity (prodTreeStep hk θ₁ θ₂) ≤
      4 * k + 4 * totalSparsity θ₁ + 4 * totalSparsity θ₂ + 3100 * (m + 1) := by
  let idx₁ : Fin (k / 2) → Fin k := fun i ↦ ⟨i.val, by omega⟩
  let idx₂ : Fin (k - k / 2) → Fin k := fun i ↦ ⟨k / 2 + i.val, by have := i.isLt; omega⟩
  let left := compParams (coordParams idx₁) θ₁ (prodTreeArch_zero r (k / 2) m).symm
  let right := compParams (coordParams idx₂) θ₂ (prodTreeArch_zero r (k - k / 2) m).symm
  let hpar0 :=
    (prodTreeBranch_zero k (k / 2) r m).trans (prodTreeBranch_zero k (k - k / 2) r m).symm
  have hcm := totalSparsity_compParams_le (parallelParams left right hpar0)
    (unitMulParams m) (prodTreeStepBridge k r m)
  have hpar := totalSparsity_parallelParams left right hpar0
  have hcl := totalSparsity_compParams_le (coordParams idx₁) θ₁ (prodTreeArch_zero r (k / 2) m).symm
  have hcr := totalSparsity_compParams_le
    (coordParams idx₂) θ₂ (prodTreeArch_zero r (k - k / 2) m).symm
  simp only [totalSparsity_coordParams] at hcl hcr
  have hm := totalSparsity_unitMulParams_le m
  dsimp only [idx₁, idx₂, left, right, prodTreeStep] at *; omega
private def prodTreeParams (r k m : ℕ) : Params (treeDepth r m) (prodTreeArch r k m) :=
  Nat.rec (motive := fun r ↦ (k : ℕ) → Params (treeDepth r m) (prodTreeArch r k m))
    (fun k ↦ transportParams (q := prodTreeArch 0 k m) (treeDepth_zero m)
      (prodTreeBaseParams k) (fun _ ↦ by rw [prodTreeArch_zero_depth]))
    (fun r ih k ↦ if hk : k ≤ 1 then
      transportParams (q := prodTreeArch (r + 1) k m) (treeDepth_succ_pad r m)
        (padDepth (prodTreeBaseParams k) (treeDepth (r + 1) m - 1))
        (fun _ ↦ by rw [prodTreeArch_succ_pos hk])
    else transportParams (q := prodTreeArch (r + 1) k m) (treeDepth_succ_comp r m)
      (prodTreeStep hk (ih (k / 2)) (ih (k - k / 2)))
      (fun _ ↦ by rw [prodTreeArch_succ_neg hk])) r k
private lemma prodTreeParams_zero (k m : ℕ) :
    prodTreeParams 0 k m = transportParams (q := prodTreeArch 0 k m) (treeDepth_zero m)
      (prodTreeBaseParams k) (fun _ ↦ by rw [prodTreeArch_zero_depth]) := rfl
private lemma prodTreeParams_succ_pos {r k m : ℕ} (hk : k ≤ 1) :
    prodTreeParams (r + 1) k m = transportParams (q := prodTreeArch (r + 1) k m)
      (treeDepth_succ_pad r m) (padDepth (prodTreeBaseParams k) (treeDepth (r + 1) m - 1))
      (fun _ ↦ by rw [prodTreeArch_succ_pos hk]) := dite_eq_left hk
private lemma prodTreeParams_succ_neg {r k m : ℕ} (hk : ¬ k ≤ 1) :
    prodTreeParams (r + 1) k m = transportParams (q := prodTreeArch (r + 1) k m)
      (treeDepth_succ_comp r m)
      (prodTreeStep hk (prodTreeParams r (k / 2) m) (prodTreeParams r (k - k / 2) m))
      (fun _ ↦ by rw [prodTreeArch_succ_neg hk]) := dite_eq_right hk
private lemma eval_prodTreeParams_split {r k m : ℕ} (hk : ¬ k ≤ 1) (z : Fin k → ℝ)
    (i : Fin (prodTreeArch (r + 1) k m (Fin.last (treeDepth (r + 1) m + 1)))) :
    let p₁ := eval (prodTreeParams r (k / 2) m)
      (castVec (prodTreeArch_zero r (k / 2) m).symm fun j ↦ z ⟨j.val, by omega⟩)
      (Fin.cast (prodTreeArch_last r (k / 2) m).symm 0)
    let p₂ := eval (prodTreeParams r (k - k / 2) m)
      (castVec (prodTreeArch_zero r (k - k / 2) m).symm
        fun j ↦ z ⟨k / 2 + j.val, by have := j.isLt; omega⟩)
      (Fin.cast (prodTreeArch_last r (k - k / 2) m).symm 0)
    eval (prodTreeParams (r + 1) k m) (castVec (prodTreeArch_zero (r + 1) k m).symm z) i =
      eval (unitMulParams m) (castVec (unitMulArch_zero m).symm ![p₁, p₂])
        (Fin.cast (unitMulArch_last m).symm 0) := by
  rw [prodTreeParams_succ_neg hk, eval_transportParams]
  exact (congrArg (fun u ↦ eval (prodTreeStep hk _ _) u _)
    (by ext j; simp only [castVec_apply]; rfl)).trans (eval_prodTreeStep hk _ _ z _)
private lemma eval_prodTreeParams_mem_Icc : ∀ (r k m : ℕ) (z : Fin (prodTreeArch r k m 0) → ℝ)
    (i : Fin (prodTreeArch r k m (Fin.last (treeDepth r m + 1)))),
    eval (prodTreeParams r k m) z i ∈ Set.Icc (0 : ℝ) 1
  | 0, k, m, _, _ => by
    rw [prodTreeParams_zero, eval_transportParams]; exact eval_prodTreeBaseParams_mem_Icc k _ _
  | r + 1, k, m, z, i => by
    by_cases hk : k ≤ 1
    · rw [prodTreeParams_succ_pos hk, eval_transportParams, eval_padDepth, castVec_apply]
      exact eval_prodTreeBaseParams_mem_Icc k _ _
    · rw [show z = castVec (prodTreeArch_zero (r + 1) k m).symm
          (castVec (prodTreeArch_zero (r + 1) k m) z) from (castVec_castVec _ _ z).symm,
        eval_prodTreeParams_split hk]
      exact eval_unitMulParams_mem_Icc m _ _
private lemma eval_prodTreeParams_le_one : ∀ (r k m : ℕ), k ≤ 1 → ∀ (z : Fin k → ℝ)
    (i : Fin (prodTreeArch r k m (Fin.last (treeDepth r m + 1)))),
    (k = 0 → eval (prodTreeParams r k m) (castVec (prodTreeArch_zero r k m).symm z) i = 1) ∧
    (∀ hk1 : k = 1, eval (prodTreeParams r k m) (castVec (prodTreeArch_zero r k m).symm z) i =
      clipScalar (z (Fin.cast hk1.symm 0)))
  | 0, k, m, hk, _, _ => by
    rw [prodTreeParams_zero, eval_transportParams]; exact eval_prodTreeBaseParams_cases hk _ _
  | r + 1, k, m, hk, _, _ => by
    rw [prodTreeParams_succ_pos hk, eval_transportParams, eval_padDepth, castVec_apply]
    exact eval_prodTreeBaseParams_cases hk _ _
private lemma prod_fin_split {k : ℕ} (hk : ¬ k ≤ 1) (z : Fin k → ℝ) :
    ∏ i : Fin k, z i = (∏ i : Fin (k / 2), z ⟨i.val, by omega⟩) *
      (∏ i : Fin (k - k / 2), z ⟨k / 2 + i.val, by omega⟩) := by
  let e : Fin (k / 2 + (k - k / 2)) ≃ Fin k := (Fin.castOrderIso (by omega)).toEquiv
  rw [← Fintype.prod_equiv e (fun x ↦ z (e x)) z (fun _ ↦ rfl), Fin.prod_univ_add]; congr 1
private lemma abs_prod_Icc_le_one {k : ℕ} (z : Fin k → ℝ) (hz : ∀ i, z i ∈ Set.Icc (0 : ℝ) 1) :
    ∏ i : Fin k, z i ∈ Set.Icc (0 : ℝ) 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 := ih (fun i ↦ z i.castSucc) (fun i ↦ hz i.castSucc); have h2 := hz (Fin.last k)
    rw [Fin.prod_univ_castSucc]
    exact ⟨mul_nonneg h1.1 h2.1, (mul_le_mul h1.2 h2.2 h2.1 zero_le_one).trans_eq (one_mul 1)⟩
private lemma eval_prodTreeParams_eq_zero_of_exists_zero :
    ∀ (r k m : ℕ), k ≤ 2 ^ r → ∀ {z : Fin k → ℝ}, (∃ j : Fin k, z j = 0) →
      ∀ (i : Fin (prodTreeArch r k m (Fin.last (treeDepth r m + 1)))),
      eval (prodTreeParams r k m) (castVec (prodTreeArch_zero r k m).symm z) i = 0
  | r, k, m, hk, z, ⟨j, hj⟩, i => by
    by_cases hk1 : k ≤ 1
    · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hk1 with rfl | rfl
      · exact j.elim0
      · obtain rfl : j = 0 := Fin.eq_zero j
        rw [(eval_prodTreeParams_le_one r 1 m hk1 z i).2 rfl]
        change clipScalar (z 0) = 0; rw [hj]; simp [clipScalar, Real.relu_def]
    · cases r with
      | zero => exact absurd (by simpa using hk) hk1
      | succ r' =>
        rw [eval_prodTreeParams_split hk1 z i]
        rcases lt_or_ge j.val (k / 2) with hlt | hge
        · rw [eval_prodTreeParams_eq_zero_of_exists_zero r' (k / 2) m (by omega)
            (z := fun t ↦ z ⟨t.val, by omega⟩) ⟨⟨j.val, hlt⟩, hj⟩ _]
          exact eval_unitMulParams_zero_left m _ _
        · rw [eval_prodTreeParams_eq_zero_of_exists_zero r' (k - k / 2) m (by omega)
            (z := fun t ↦ z ⟨k / 2 + t.val, by have := t.isLt; omega⟩)
            ⟨⟨j.val - k / 2, by omega⟩, by simpa [Nat.add_sub_cancel' hge] using hj⟩ _]
          exact eval_unitMulParams_zero_right m _ _
private lemma abs_eval_prodTreeParams_sub_prod_le :
    ∀ (r k m : ℕ), k ≤ 2 ^ r → ∀ (z : Fin k → ℝ), (∀ i, z i ∈ Set.Icc (0 : ℝ) 1) →
      ∀ (i : Fin (prodTreeArch r k m (Fin.last (treeDepth r m + 1)))),
      |eval (prodTreeParams r k m) (castVec (prodTreeArch_zero r k m).symm z) i -
          ∏ j : Fin k, z j| ≤ ((k - 1 : ℕ) : ℝ) * (4⁻¹ : ℝ) ^ (m + 1)
  | r, k, m, hk, z, hz, i => by
    by_cases hk1 : k ≤ 1
    · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hk1 with rfl | rfl
      · rw [(eval_prodTreeParams_le_one r 0 m hk1 z i).1 rfl]; simp
      · rw [(eval_prodTreeParams_le_one r 1 m hk1 z i).2 rfl]
        change |clipScalar (z 0) - ∏ j : Fin 1, z j| ≤ _; rw [clipScalar_eq_self (hz 0)]; simp
    · cases r with
      | zero => exact absurd (by simpa using hk) hk1
      | succ r' =>
        rw [eval_prodTreeParams_split hk1 z i, prod_fin_split hk1]
        set k₁ := k / 2; set k₂ := k - k / 2
        let z₁ : Fin k₁ → ℝ := fun j ↦ z ⟨j.val, by omega⟩
        let z₂ : Fin k₂ → ℝ := fun j ↦ z ⟨k₁ + j.val, by have := j.isLt; omega⟩
        let o₁ := Fin.cast (prodTreeArch_last r' k₁ m).symm (0 : Fin 1)
        let o₂ := Fin.cast (prodTreeArch_last r' k₂ m).symm (0 : Fin 1)
        let ou := Fin.cast (unitMulArch_last m).symm (0 : Fin 1)
        set p₁ := eval (prodTreeParams r' k₁ m) (castVec (prodTreeArch_zero r' k₁ m).symm z₁) o₁
        set p₂ := eval (prodTreeParams r' k₂ m) (castVec (prodTreeArch_zero r' k₂ m).symm z₂) o₂
        have hp₁ : p₁ ∈ Set.Icc (0 : ℝ) 1 := eval_prodTreeParams_mem_Icc r' k₁ m _ o₁
        have hp₂ : p₂ ∈ Set.Icc (0 : ℝ) 1 := eval_prodTreeParams_mem_Icc r' k₂ m _ o₂
        have herr₁ := abs_eval_prodTreeParams_sub_prod_le r' k₁ m (by omega) z₁ (fun _ ↦ hz _) o₁
        have herr₂ := abs_eval_prodTreeParams_sub_prod_le r' k₂ m (by omega) z₂ (fun _ ↦ hz _) o₂
        set P₁ := ∏ j : Fin k₁, z₁ j; set P₂ := ∏ j : Fin k₂, z₂ j
        have hP₁ : P₁ ∈ Set.Icc (0 : ℝ) 1 := abs_prod_Icc_le_one z₁ (fun _ ↦ hz _)
        have hmul := abs_eval_unitMulParams_sub_mul_le m hp₁ hp₂ ou
        have htri := (abs_sub_le _ (p₁ * p₂) _).trans (add_le_add hmul (by
          simpa [show (p₁ - P₁) * p₂ + P₁ * (p₂ - P₂) = p₁ * p₂ - P₁ * P₂ by ring, abs_mul,
            abs_of_nonneg hp₂.1, abs_of_nonneg hP₁.1] using
            abs_add_le ((p₁ - P₁) * p₂) (P₁ * (p₂ - P₂))))
        have hprod : |p₁ - P₁| * p₂ + P₁ * |p₂ - P₂| ≤ |p₁ - P₁| + |p₂ - P₂| := by
          nlinarith [abs_nonneg (p₁ - P₁), abs_nonneg (p₂ - P₂), hp₂.2, hP₁.2]
        have hkid : (1 : ℝ) + ((k₁ - 1 : ℕ) : ℝ) + ((k₂ - 1 : ℕ) : ℝ) = ((k - 1 : ℕ) : ℝ) := by
          exact_mod_cast (show 1 + (k₁ - 1) + (k₂ - 1) = k - 1 by omega)
        dsimp only [ou] at htri
        calc |eval (unitMulParams m) (castVec (unitMulArch_zero m).symm ![p₁, p₂])
              (Fin.cast (unitMulArch_last m).symm 0) - P₁ * P₂|
            ≤ (4⁻¹ : ℝ) ^ (m + 1) + (|p₁ - P₁| * p₂ + P₁ * |p₂ - P₂|) := htri
          _ ≤ (4⁻¹ : ℝ) ^ (m + 1) + (|p₁ - P₁| + |p₂ - P₂|) := by linarith
          _ ≤ (4⁻¹ : ℝ) ^ (m + 1) + (((k₁ - 1 : ℕ) : ℝ) * (4⁻¹ : ℝ) ^ (m + 1) +
              ((k₂ - 1 : ℕ) : ℝ) * (4⁻¹ : ℝ) ^ (m + 1)) := by linarith
          _ = ((k - 1 : ℕ) : ℝ) * (4⁻¹ : ℝ) ^ (m + 1) := by rw [← hkid]; ring
private lemma isWeightBounded_prodTreeBaseParams (k : ℕ) :
    IsWeightBounded (prodTreeBaseParams k) 1 := by
  dsimp only [prodTreeBaseParams]; split_ifs <;> rw [isWeightBounded_castArch]
  exacts [isWeightBounded_unitClipParams,
    isWeightBounded_constParams k _ le_rfl (fun _ ↦ by norm_num)]
private lemma isWeightBounded_prodTreeParams :
    ∀ (r k m : ℕ), IsWeightBounded (prodTreeParams r k m) 1
  | 0, k, m => isWeightBounded_transportParams _ _ (isWeightBounded_prodTreeBaseParams k)
  | r + 1, k, m => by
    by_cases hk : k ≤ 1
    · rw [prodTreeParams_succ_pos hk]; exact isWeightBounded_transportParams _ _
        (isWeightBounded_padDepth _ le_rfl (isWeightBounded_prodTreeBaseParams k))
    · rw [prodTreeParams_succ_neg hk]; exact isWeightBounded_transportParams _ _
        (isWeightBounded_compParams _ zero_le_one (isWeightBounded_parallelParams _ zero_le_one
          (isWeightBounded_compParams _ zero_le_one (isWeightBounded_coordParams _ le_rfl)
            (isWeightBounded_prodTreeParams r (k / 2) m))
          (isWeightBounded_compParams _ zero_le_one (isWeightBounded_coordParams _ le_rfl)
            (isWeightBounded_prodTreeParams r (k - k / 2) m))) (isWeightBounded_unitMulParams m))
private lemma totalSparsity_prodTreeBaseParams_le (k : ℕ) :
    totalSparsity (prodTreeBaseParams k) ≤ 6 := by
  dsimp only [prodTreeBaseParams]; split_ifs
  · rw [totalSparsity_castArch]; exact (totalSparsity_depthOneParams_le _ _ _).trans (by decide)
  · rw [totalSparsity_castArch, totalSparsity_constParams]
    have := vecSparsity_le (fun _ : Fin 1 ↦ (1 : ℝ)); omega
private lemma add_one_le_nine_pow (r : ℕ) : r + 1 ≤ 9 ^ r := by
  induction r with | zero => simp | succ r ih => rw [pow_succ]; omega
private lemma totalSparsity_prodTreeParams_le :
    ∀ (r k m : ℕ), k ≤ 2 ^ r → totalSparsity (prodTreeParams r k m) ≤ 3200 * 9 ^ r * (m + 1)
  | 0, k, m, _ => by
    rw [prodTreeParams_zero, totalSparsity_transportParams]
    exact (totalSparsity_prodTreeBaseParams_le k).trans (by simp; omega)
  | r + 1, k, m, hk => by
    have h9 : 9 ^ (r + 1) = 9 * 9 ^ r := by ring
    by_cases hk1 : k ≤ 1
    · rw [prodTreeParams_succ_pos hk1, totalSparsity_transportParams]
      have hp := totalSparsity_padDepth_le (prodTreeBaseParams k) (treeDepth (r + 1) m - 1)
      have hb := totalSparsity_prodTreeBaseParams_le k
      have htd : treeDepth (r + 1) m - 1 = (r + 1) * (m + 7) := by simp [treeDepth]
      have hmul := Nat.mul_le_mul (add_one_le_nine_pow r) (by omega : m + 7 ≤ 9 * (m + 1))
      rw [prodTreeBaseArch_last, htd, mul_one, ← htd] at hp; nlinarith
    · rw [prodTreeParams_succ_neg hk1, totalSparsity_transportParams]
      have hs := totalSparsity_prodTreeStep_le hk1
        (prodTreeParams r (k / 2) m) (prodTreeParams r (k - k / 2) m)
      have ih1 := totalSparsity_prodTreeParams_le r (k / 2) m (by omega)
      have ih2 := totalSparsity_prodTreeParams_le r (k - k / 2) m (by omega)
      have h19 : 1 ≤ 9 ^ r := Nat.one_le_pow r 9 (by omega)
      have hkpow : k ≤ 2 * 9 ^ r := hk.trans (by
        rw [pow_succ']; exact Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left (by omega) r))
      have hkle : 4 * k ≤ 8 * 9 ^ r * (m + 1) := by nlinarith
      nlinarith

/-- Depth of the balanced binary unit-cube product network on `k` inputs at precision `m`:
`1 + Nat.clog 2 k * (m + 7)`. -/
@[expose] def prodUnitDepth (k m : ℕ) : ℕ := treeDepth (Nat.clog 2 k) m
theorem prodUnitDepth_eq (k m : ℕ) : prodUnitDepth k m = 1 + Nat.clog 2 k * (m + 7) := rfl
theorem prodUnitDepth_le (k m : ℕ) : prodUnitDepth k m ≤ 1 + (k + 1) * (m + 7) := by
  have hcl : Nat.clog 2 k ≤ k := (Nat.clog_le_iff_le_pow (by decide)).mpr Nat.lt_two_pow_self.le
  rw [prodUnitDepth_eq]; nlinarith

/-- Architecture profile for the `k`-factor unit-cube product network `prodUnitParams k m`. -/
def prodUnitArch (k m : ℕ) : Fin (prodUnitDepth k m + 2) → ℕ := prodTreeArch (Nat.clog 2 k) k m
theorem prodUnitArch_zero (k m : ℕ) : prodUnitArch k m 0 = k := prodTreeArch_zero _ k m
theorem prodUnitArch_last (k m : ℕ) : prodUnitArch k m (Fin.last (prodUnitDepth k m + 1)) = 1 :=
  prodTreeArch_last _ k m
theorem prodUnitArch_le (k m : ℕ) (j : Fin (prodUnitDepth k m + 2)) :
    prodUnitArch k m j ≤ 52 * max k 1 := prodTreeArch_le _ k m j

/-- Balanced binary product network on `[0, 1]^k` with depth `1 + Nat.clog 2 k * (m + 7)`,
width `≤ 52 * max k 1`, `1`-weight-boundedness, global output in `[0, 1]`, and error
`≤ k * 4^{-(m+1)}` on `[0, 1]^k`. -/
def prodUnitParams (k m : ℕ) : Params (prodUnitDepth k m) (prodUnitArch k m) :=
  prodTreeParams (Nat.clog 2 k) k m

/-- Global `[0, 1]` range bound for `prodUnitParams k m`. -/
theorem eval_prodUnitParams_mem_Icc (k m : ℕ) (z : Fin (prodUnitArch k m 0) → ℝ)
    (i : Fin (prodUnitArch k m (Fin.last (prodUnitDepth k m + 1)))) :
    eval (prodUnitParams k m) z i ∈ Set.Icc (0 : ℝ) 1 :=
  eval_prodTreeParams_mem_Icc (Nat.clog 2 k) k m z i

/-- Exact zero preservation of `prodUnitParams k m`: if any input coordinate vanishes, then the
network output is exactly `0`. -/
theorem eval_prodUnitParams_eq_zero_of_exists_zero (k m : ℕ) {z : Fin k → ℝ}
    (hz : ∃ j : Fin k, z j = 0)
    (i : Fin (prodUnitArch k m (Fin.last (prodUnitDepth k m + 1)))) :
    eval (prodUnitParams k m) (castVec (prodUnitArch_zero k m).symm z) i = 0 :=
  eval_prodTreeParams_eq_zero_of_exists_zero (Nat.clog 2 k) k m
    (Nat.le_pow_clog (by decide) k) hz i

/-- Uniform approximation error of `prodUnitParams k m` on `[0, 1]^k`:
`|eval (prodUnitParams k m) (castVec _ z) i - ∏ j, z j| ≤ k * 4^{-(m+1)}`. -/
theorem abs_eval_prodUnitParams_sub_prod_le (k m : ℕ) {z : Fin k → ℝ}
    (hz : ∀ j, z j ∈ Set.Icc (0 : ℝ) 1)
    (i : Fin (prodUnitArch k m (Fin.last (prodUnitDepth k m + 1)))) :
    |eval (prodUnitParams k m) (castVec (prodUnitArch_zero k m).symm z) i - ∏ j : Fin k, z j| ≤
      (k : ℝ) * (4⁻¹ : ℝ) ^ (m + 1) :=
  (abs_eval_prodTreeParams_sub_prod_le (Nat.clog 2 k) k m (Nat.le_pow_clog (by decide) k) z hz i
    ).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le k 1) (by positivity))

/-- `prodUnitParams k m` is `1`-weight-bounded for all `k, m : ℕ`. -/
theorem isWeightBounded_prodUnitParams (k m : ℕ) : IsWeightBounded (prodUnitParams k m) 1 :=
  isWeightBounded_prodTreeParams (Nat.clog 2 k) k m

/-- `totalSparsity (prodUnitParams k m) ≤ 51200 * (k + 1) ^ 4 * (m + 1)`. -/
theorem totalSparsity_prodUnitParams_le (k m : ℕ) :
    totalSparsity (prodUnitParams k m) ≤ 51200 * (k + 1) ^ 4 * (m + 1) := by
  have htree := totalSparsity_prodTreeParams_le (Nat.clog 2 k) k m (Nat.le_pow_clog (by decide) k)
  have h2pow : 2 ^ Nat.clog 2 k ≤ 2 * (k + 1) := by
    rcases le_or_gt k 1 with hk | hk
    · rw [Nat.clog_of_right_le_one hk 2]; omega
    · have hlt := Nat.pow_pred_clog_lt_self 2 hk
      rw [Nat.pred_eq_sub_one] at hlt
      have : 2 ^ Nat.clog 2 k = 2 * 2 ^ (Nat.clog 2 k - 1) := by
        rw [← pow_succ', Nat.sub_add_cancel (Nat.clog_pos (by decide) hk)]
      omega
  have hpow9 : 9 ^ Nat.clog 2 k ≤ 16 * (k + 1) ^ 4 := by
    calc 9 ^ Nat.clog 2 k ≤ (2 ^ 4) ^ Nat.clog 2 k := Nat.pow_le_pow_left (by omega) _
      _ = (2 ^ Nat.clog 2 k) ^ 4 := by rw [← pow_mul, ← pow_mul, mul_comm]
      _ ≤ (2 * (k + 1)) ^ 4 := Nat.pow_le_pow_left h2pow 4
      _ = 16 * (k + 1) ^ 4 := by ring
  exact htree.trans
    ((Nat.mul_le_mul_right (m + 1) (Nat.mul_le_mul_left 3200 hpow9)).trans_eq (by ring))
/-- `hiddenSparsity (prodUnitParams k m) ≤ 51200 * (k + 1) ^ 4 * (m + 1)`. -/
theorem hiddenSparsity_prodUnitParams_le (k m : ℕ) :
    hiddenSparsity (prodUnitParams k m) ≤ 51200 * (k + 1) ^ 4 * (m + 1) :=
  (hiddenSparsity_le_totalSparsity _).trans (totalSparsity_prodUnitParams_le k m)

/-- `eval (prodUnitParams k m)` belongs to
`networkClass (prodUnitDepth k m) (prodUnitArch k m) (51200 * (k + 1) ^ 4 * (m + 1)) 1`. -/
theorem prodUnitParams_mem_networkClass (k m : ℕ) :
    eval (prodUnitParams k m) ∈
      networkClass (prodUnitDepth k m) (prodUnitArch k m) (51200 * (k + 1) ^ 4 * (m + 1)) 1 :=
  ⟨prodUnitParams k m, rfl, isWeightBounded_prodUnitParams k m,
    hiddenSparsity_prodUnitParams_le k m, fun z i ↦ abs_le.mpr
      ⟨by linarith [(eval_prodUnitParams_mem_Icc k m z i).1],
        (eval_prodUnitParams_mem_Icc k m z i).2⟩⟩

end Product

/-! ### 5. Explicit Quantitative Approximation Witness -/
section Witnesses
/-- Quantitative witness at `m = 1`: `squareParams 1` approximates `(1/2)^2 = 1/4` within `1/16`. -/
theorem exists_squareParams_approx_half :
    ∃ m : ℕ, |eval (squareParams m) ![2⁻¹] (Fin.cast (squareArch_last m).symm 0) -
      (2⁻¹ : ℝ) ^ 2| ≤ 16⁻¹ :=
  ⟨1, (abs_eval_squareParams_sub_sq_le 1 (by norm_num) _).trans (by norm_num)⟩
end Witnesses
end ReluNetwork
