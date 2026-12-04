module

public import PaperLib.Analysis.Approximation.ReluNetwork.Basic

/-!
# Deep ReLU Neural Networks: Affine, Widening, Composition, and Depth Combinators

Builds foundational structural combinators on top of
`PaperLib.Analysis.Approximation.ReluNetwork.Basic`:

1. **Affine, projection, constant, and scaling combinators**: `linearParams`, `coordProjMatrix`,
   `coordParams`, `singleCoordParams`, `constParams`, `scaleOutputParams`, `neg_mem_networkClass`.
2. **Architecture transport and width padding**: `castArch`, `widenMatrix`, `widenVec`,
   `widenParams`, `mem_networkClass_widen`.
3. **Composition and depth padding**: `compArch`, `compParams`, `eval_compParams`,
   `addLayerArch`, `addLayerParams`, `padArch`, `padDepth` with sharp entrywise weight bounds
   (no `max B 1` blowup) and explicit sparsity bounds.

## Main declarations

* `ReluNetwork.linearParams`, `ReluNetwork.coordProjMatrix`, `ReluNetwork.coordParams`,
  `ReluNetwork.singleCoordParams`, `ReluNetwork.constParams`, `ReluNetwork.const_mem_networkClass`,
  `ReluNetwork.scaleOutputParams`, `ReluNetwork.neg_mem_networkClass`.
* `ReluNetwork.castArch`, `ReluNetwork.widenParams`, `ReluNetwork.mem_networkClass_widen`.
* `ReluNetwork.compArch`, `ReluNetwork.compParams`, `ReluNetwork.eval_compParams`,
  `ReluNetwork.isWeightBounded_compParams`, `ReluNetwork.hiddenSparsity_compParams_le`,
  `ReluNetwork.totalSparsity_compParams_le`, `ReluNetwork.addLayerArch`,
  `ReluNetwork.addLayerParams`, `ReluNetwork.padArch`, `ReluNetwork.padDepth`,
  `ReluNetwork.hiddenSparsity_padDepth_le`, `ReluNetwork.totalSparsity_padDepth_le`.
-/

public section

noncomputable section

namespace ReluNetwork

/-! ### 1. Affine, Projection, Constant, and Scaling Combinators -/

section BasicCombinators

/-- Depth-`0` linear ReLU network realizing `z ↦ A.mulVec z`. -/
def linearParams {d m : ℕ} (A : Matrix (Fin m) (Fin d) ℝ) : Params 0 ![d, m] where
  weights j := castMatrix
    (show m = ![d, m] j.succ from by obtain rfl : j = 0 := Fin.eq_zero j; rfl)
    (show d = ![d, m] j.castSucc from by obtain rfl : j = 0 := Fin.eq_zero j; rfl) A
  shifts j := j.elim0

@[simp, grind =] theorem linearParams_weights_zero {d m : ℕ} (A : Matrix (Fin m) (Fin d) ℝ) :
    (linearParams A).weights 0 =
      castMatrix (show m = ![d, m] (0 : Fin 1).succ from rfl)
        (show d = ![d, m] (0 : Fin 1).castSucc from rfl) A := by rfl

@[simp, grind =] theorem eval_linearParams {d m : ℕ} (A : Matrix (Fin m) (Fin d) ℝ)
    (z : Fin d → ℝ) :
    eval (linearParams A) z = A.mulVec z := by
  let z' : Fin (![d, m] 0) → ℝ := z
  have hz : eval (linearParams A) z' = ((linearParams A).weights 0).mulVec z' :=
    eval_zero (linearParams A) z'
  rw [linearParams_weights_zero, castMatrix_mulVec] at hz
  exact hz.trans rfl

/-- Weight boundedness criterion for `linearParams A`. -/
theorem isWeightBounded_linearParams_iff {d m : ℕ} (A : Matrix (Fin m) (Fin d) ℝ) (B : ℝ) :
    IsWeightBounded (linearParams A) B ↔ ∀ i k, |A i k| ≤ B := by
  constructor
  · intro h i k
    have h0 := h.1 0 (Fin.cast (show m = ![d, m] (0 : Fin 1).succ from rfl) i)
      (Fin.cast (show d = ![d, m] (0 : Fin 1).castSucc from rfl) k)
    rw [linearParams_weights_zero, castMatrix_apply] at h0
    exact h0
  · intro h; refine ⟨fun j i k ↦ ?_, fun j ↦ j.elim0⟩
    obtain rfl : j = 0 := Fin.eq_zero j
    rw [linearParams_weights_zero, castMatrix_apply]
    exact h _ _

@[simp, grind =] theorem totalSparsity_linearParams {d m : ℕ} (A : Matrix (Fin m) (Fin d) ℝ) :
    totalSparsity (linearParams A) = matrixSparsity A := by
  rw [totalSparsity_def, hiddenSparsity_zero, add_zero, linearParams_weights_zero,
    matrixSparsity_castMatrix]

/-- Coordinate selection matrix `M_{i, k} = 1` if `k = idx i` else `0`. -/
def coordProjMatrix {d m : ℕ} (idx : Fin m → Fin d) : Matrix (Fin m) (Fin d) ℝ :=
  Matrix.of fun i k ↦ by classical exact if k = idx i then 1 else 0

/-- Depth-`0` network realizing the coordinate selection `z ↦ fun i ↦ z (idx i)`. -/
def coordParams {d m : ℕ} (idx : Fin m → Fin d) : Params 0 ![d, m] :=
  linearParams (coordProjMatrix idx)

@[simp, grind =] theorem eval_coordParams {d m : ℕ} (idx : Fin m → Fin d) (z : Fin d → ℝ)
    (i : Fin m) :
    eval (coordParams idx) z i = z (idx i) := by
  classical
  rw [coordParams, eval_linearParams, Matrix.mulVec_apply_eq_sum]
  simp [coordProjMatrix]

/-- `coordParams idx` has all entries in `{0, 1}`, hence is weight-bounded by any `B ≥ 1`. -/
theorem isWeightBounded_coordParams {d m : ℕ} (idx : Fin m → Fin d) {B : ℝ} (hB : 1 ≤ B) :
    IsWeightBounded (coordParams idx) B := by
  classical
  rw [coordParams, isWeightBounded_linearParams_iff]
  intro i k; simp only [coordProjMatrix, Matrix.of_apply]
  split_ifs
  · simpa using hB
  · simpa using zero_le_one.trans hB

/-- `totalSparsity (coordParams idx) = m`. -/
@[simp, grind =] theorem totalSparsity_coordParams {d m : ℕ} (idx : Fin m → Fin d) :
    totalSparsity (coordParams idx) = m := by
  classical
  rw [coordParams, totalSparsity_linearParams, matrixSparsity_eq_sum_rows]
  have hrow : ∀ i : Fin m, vecSparsity ((coordProjMatrix idx) i) = 1 := fun i ↦ by
    have hs : {k : Fin d | (coordProjMatrix idx) i k ≠ 0} = {idx i} := by
      ext k; simp [coordProjMatrix]
    rw [vecSparsity_def, hs, Set.ncard_singleton]
  simp [hrow]

/-- Depth-`0` single-coordinate projection `z ↦ fun _ ↦ z i₀`. -/
def singleCoordParams (d : ℕ) (i₀ : Fin d) : Params 0 ![d, 1] :=
  coordParams fun _ ↦ i₀

@[simp, grind =] theorem eval_singleCoordParams (d : ℕ) (i₀ : Fin d) (z : Fin d → ℝ)
    (i : Fin 1) :
    eval (singleCoordParams d i₀) z i = z i₀ :=
  eval_coordParams (fun _ ↦ i₀) z i

/-- Depth-`1` constant network realizing `z ↦ c` via `W₀ = 0`, `v₁ = -1` (so `relu (0 - (-1)) = 1`),
and `W₁ = fun i _ ↦ c i`. -/
def constParams (d : ℕ) {m : ℕ} (c : Fin m → ℝ) : Params 1 ![d, 1, m] where
  weights := Fin.cases (motive := fun j : Fin 2 ↦
      Matrix (Fin (![d, 1, m] j.succ)) (Fin (![d, 1, m] j.castSucc)) ℝ)
    (castMatrix (show 1 = ![d, 1, m] (0 : Fin 2).succ from rfl)
      (show d = ![d, 1, m] (0 : Fin 2).castSucc from rfl) (0 : Matrix (Fin 1) (Fin d) ℝ))
    (Fin.cases (motive := fun j : Fin 1 ↦
      Matrix (Fin (![d, 1, m] j.succ.succ)) (Fin (![d, 1, m] j.succ.castSucc)) ℝ)
      (castMatrix (show m = ![d, 1, m] (0 : Fin 1).succ.succ from rfl)
        (show 1 = ![d, 1, m] (0 : Fin 1).succ.castSucc from rfl)
        (Matrix.of fun i (_ : Fin 1) ↦ c i))
      fun j ↦ j.elim0)
  shifts j := castVec (by obtain rfl : j = 0 := Fin.eq_zero j; rfl) (fun _ : Fin 1 ↦ (-1 : ℝ))

@[simp, grind =] theorem constParams_weights_zero (d : ℕ) {m : ℕ} (c : Fin m → ℝ) :
    (constParams d c).weights 0 =
      castMatrix (show 1 = ![d, 1, m] (0 : Fin 2).succ from rfl)
        (show d = ![d, 1, m] (0 : Fin 2).castSucc from rfl) (0 : Matrix (Fin 1) (Fin d) ℝ) :=
  by rfl

@[simp, grind =] theorem constParams_weights_one (d : ℕ) {m : ℕ} (c : Fin m → ℝ) :
    (constParams d c).weights 1 =
      castMatrix (show m = ![d, 1, m] (1 : Fin 2).succ from rfl)
        (show 1 = ![d, 1, m] (1 : Fin 2).castSucc from rfl)
        (Matrix.of fun i (_ : Fin 1) ↦ c i) := by rfl

@[simp, grind =] theorem constParams_shifts_zero (d : ℕ) {m : ℕ} (c : Fin m → ℝ) :
    (constParams d c).shifts 0 =
      castVec (show 1 = ![d, 1, m] (0 : Fin 1).succ.castSucc from rfl)
        (fun _ : Fin 1 ↦ (-1 : ℝ)) := by rfl

@[simp, grind =] theorem eval_constParams (d : ℕ) {m : ℕ} (c : Fin m → ℝ) (z : Fin d → ℝ) :
    eval (constParams d c) z = c := by
  let z' : Fin (![d, 1, m] 0) → ℝ := z
  have hev : eval (constParams d c) z' =
      ((constParams d c).weights (Fin.last 1)).mulVec
        (reluVec ((constParams d c).shifts (Fin.last 0))
          (layerEval (constParams d c) (Fin.last 0).castSucc z')) :=
    eval_succ (constParams d c) z'
  have h0 : layerEval (constParams d c) (Fin.last 0).castSucc z' =
      ((constParams d c).weights 0).mulVec z' := by
    change layerEval (constParams d c) 0 z' = _
    exact layerEval_zero (constParams d c) z'
  have hW0 : ((constParams d c).weights 0).mulVec z' =
      castVec (show 1 = ![d, 1, m] (0 : Fin 2).succ from rfl) (0 : Fin 1 → ℝ) := by
    rw [constParams_weights_zero, castMatrix_mulVec, Matrix.zero_mulVec]
  have hrelu : reluVec ((constParams d c).shifts (Fin.last 0))
      (castVec (show 1 = ![d, 1, m] (0 : Fin 2).succ from rfl) (0 : Fin 1 → ℝ)) =
      castVec (show 1 = ![d, 1, m] (1 : Fin 2).castSucc from rfl)
        (fun _ : Fin 1 ↦ (1 : ℝ)) := by
    have hs0 : (constParams d c).shifts (Fin.last 0) = (constParams d c).shifts 0 := rfl
    rw [hs0, constParams_shifts_zero]
    change reluVec (castVec (show 1 = ![d, 1, m] (0 : Fin 1).succ.castSucc from rfl) _)
      (castVec (show 1 = ![d, 1, m] (0 : Fin 1).succ.castSucc from rfl) _) = _
    rw [reluVec_castVec]
    congr 1; ext k; simp [Real.relu_of_nonneg]
  have hw1 : (constParams d c).weights (Fin.last 1) = (constParams d c).weights 1 := rfl
  rw [h0, hW0, hrelu, hw1, constParams_weights_one, castMatrix_mulVec_castVec] at hev
  ext i
  have hi : eval (constParams d c) z i =
      (castVec (show m = ![d, 1, m] (1 : Fin 2).succ from rfl)
        ((Matrix.of fun i (_ : Fin 1) ↦ c i).mulVec (fun _ : Fin 1 ↦ (1 : ℝ))))
        (Fin.cast (show m = ![d, 1, m] (1 : Fin 2).succ from rfl) i) := by
    change eval (constParams d c) z'
      (Fin.cast (show m = ![d, 1, m] (1 : Fin 2).succ from rfl) i) = _
    rw [hev]
  rw [hi, castVec_apply, Matrix.mulVec_apply_eq_sum]
  simp; rfl

/-- Weight boundedness for `constParams d c`: holds whenever `1 ≤ B` and `∀ i, |c i| ≤ B`. -/
theorem isWeightBounded_constParams (d : ℕ) {m : ℕ} (c : Fin m → ℝ) {B : ℝ} (hB : 1 ≤ B)
    (hc : ∀ i, |c i| ≤ B) :
    IsWeightBounded (constParams d c) B := by
  refine ⟨fun j i k ↦ ?_, fun j i ↦ ?_⟩
  · fin_cases j
    · change |(constParams d c).weights 0 i k| ≤ B
      rw [constParams_weights_zero, castMatrix_apply, Matrix.zero_apply, abs_zero]
      exact zero_le_one.trans hB
    · change |(constParams d c).weights 1 i k| ≤ B
      rw [constParams_weights_one, castMatrix_apply, Matrix.of_apply]
      exact hc _
  · obtain rfl : j = 0 := Fin.eq_zero j
    rw [constParams_shifts_zero, castVec_apply]
    simpa using hB

/-- `hiddenSparsity (constParams d c) = vecSparsity c + 1`. -/
theorem hiddenSparsity_constParams (d : ℕ) {m : ℕ} (c : Fin m → ℝ) :
    hiddenSparsity (constParams d c) = vecSparsity c + 1 := by
  rw [hiddenSparsity_def, Fin.sum_univ_one]
  have h0 : (0 : Fin 1).succ = (1 : Fin 2) := rfl
  have hW1 : matrixSparsity ((constParams d c).weights (0 : Fin 1).succ) = vecSparsity c := by
    rw [h0, constParams_weights_one, matrixSparsity_castMatrix, matrixSparsity_eq_sum_rows]
    have hrow : ∀ i : Fin m, vecSparsity ((Matrix.of fun i' (_ : Fin 1) ↦ c i') i) =
        if c i = 0 then 0 else 1 := fun i ↦ by
      classical
      split_ifs with hi
      · have hz : (Matrix.of fun i' (_ : Fin 1) ↦ c i') i = 0 := by ext k; simp [hi]
        rw [hz, vecSparsity_zero]
      · have hset : {k : Fin 1 | (Matrix.of fun i' (_ : Fin 1) ↦ c i') i k ≠ 0} = Set.univ := by
          ext k; simp [hi]
        rw [vecSparsity_def, hset, Set.ncard_univ, Nat.card_fin]
    classical
    simp_rw [hrow]
    have hcard : {i : Fin m | c i ≠ 0}.ncard = ∑ i : Fin m, if c i = 0 then 0 else 1 := by
      have hset : ((Finset.univ.filter fun i : Fin m ↦ c i ≠ 0) : Set (Fin m)) =
          {i : Fin m | c i ≠ 0} := by
        ext i; simp
      rw [← hset, Set.ncard_coe_finset, Finset.card_filter]
      exact Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> simp_all
    rw [vecSparsity_def, hcard]
  have hv1 : vecSparsity ((constParams d c).shifts 0) = 1 := by
    rw [constParams_shifts_zero, vecSparsity_castVec]
    have hs : {k : Fin 1 | (-1 : ℝ) ≠ 0} = Set.univ := by ext k; simp
    rw [vecSparsity_def, hs, Set.ncard_univ, Nat.card_fin]
  rw [hW1, hv1]

/-- `totalSparsity (constParams d c) = vecSparsity c + 1`. -/
theorem totalSparsity_constParams (d : ℕ) {m : ℕ} (c : Fin m → ℝ) :
    totalSparsity (constParams d c) = vecSparsity c + 1 := by
  rw [totalSparsity_def, constParams_weights_zero, matrixSparsity_castMatrix,
    matrixSparsity_zero, zero_add, hiddenSparsity_constParams]

/-- Constant map `z ↦ c` lies in `networkClass 1 ![d, 1, m] (m + 1) F` whenever `∀ i, |c i| ≤ 1`
and `∀ i, |c i| ≤ F`. -/
theorem const_mem_networkClass {d m : ℕ} {c : Fin m → ℝ} {F : ℝ}
    (hc1 : ∀ i, |c i| ≤ 1) (hcF : ∀ i, |c i| ≤ F) :
    (fun _ : Fin d → ℝ ↦ c) ∈ networkClass 1 ![d, 1, m] (m + 1) F :=
  ⟨constParams d c, funext (eval_constParams d c),
    isWeightBounded_constParams d c le_rfl hc1,
    (hiddenSparsity_constParams d c).le.trans (Nat.add_le_add_right (vecSparsity_le c) 1),
    fun _ _ ↦ hcF _⟩

/-- Scale the final weight matrix of `θ` by `c : ℝ`, realizing `z ↦ c • eval θ z`. -/
def scaleOutputParams {L : ℕ} {p : Fin (L + 2) → ℕ} (c : ℝ) (θ : Params L p) : Params L p where
  weights j := if j = Fin.last L then c • θ.weights j else θ.weights j
  shifts := θ.shifts

@[simp, grind =] theorem scaleOutputParams_weights {L : ℕ} {p : Fin (L + 2) → ℕ} (c : ℝ)
    (θ : Params L p) (j : Fin (L + 1)) :
    (scaleOutputParams c θ).weights j =
      if j = Fin.last L then c • θ.weights j else θ.weights j := by rfl

@[simp, grind =] theorem scaleOutputParams_shifts {L : ℕ} {p : Fin (L + 2) → ℕ} (c : ℝ)
    (θ : Params L p) (j : Fin L) :
    (scaleOutputParams c θ).shifts j = θ.shifts j := by rfl

/-- `eval (scaleOutputParams c θ) z = c • eval θ z`. -/
@[simp, grind =] theorem eval_scaleOutputParams {L : ℕ} {p : Fin (L + 2) → ℕ} (c : ℝ)
    (θ : Params L p) (z : Fin (p 0) → ℝ) :
    eval (scaleOutputParams c θ) z = c • eval θ z := by
  cases L with
  | zero =>
    rw [eval_zero, eval_zero]; ext i
    simp [Matrix.mulVec_apply_eq_sum, Finset.mul_sum, mul_assoc]
  | succ L' =>
    rw [eval_succ, eval_succ]
    have hinit : initParams (scaleOutputParams c θ) = initParams θ := by
      ext j r c'
      · rw [initParams_weights, initParams_weights, scaleOutputParams_weights]
        have hj : j.castSucc ≠ Fin.last (L' + 1) := Fin.castSucc_ne_last j
        rw [ite_eq_right hj]
      · rw [initParams_shifts, initParams_shifts, scaleOutputParams_shifts]
    have hinitEval : ∀ w, eval (initParams (scaleOutputParams c θ)) w = eval (initParams θ) w :=
      fun w ↦ by rw [hinit]
    rw [hinitEval z, scaleOutputParams_weights, ite_eq_left rfl, scaleOutputParams_shifts]
    ext i
    simp [Matrix.mulVec_apply_eq_sum, Finset.mul_sum, mul_assoc]

/-- Weight boundedness for `scaleOutputParams c θ` when `|c| ≤ 1`. -/
theorem isWeightBounded_scaleOutputParams {L : ℕ} {p : Fin (L + 2) → ℕ} {c B : ℝ}
    (hc : |c| ≤ 1) {θ : Params L p} (hθ : IsWeightBounded θ B) :
    IsWeightBounded (scaleOutputParams c θ) B := by
  refine ⟨fun j i k ↦ ?_, hθ.2⟩
  rw [scaleOutputParams_weights]
  split_ifs
  · rw [Matrix.smul_apply, smul_eq_mul, abs_mul]
    exact (mul_le_mul hc (hθ.1 j i k) (abs_nonneg _) zero_le_one).trans (by rw [one_mul])
  · exact hθ.1 j i k

/-- `hiddenSparsity (scaleOutputParams c θ) ≤ hiddenSparsity θ`. -/
theorem hiddenSparsity_scaleOutputParams_le {L : ℕ} {p : Fin (L + 2) → ℕ} (c : ℝ)
    (θ : Params L p) :
    hiddenSparsity (scaleOutputParams c θ) ≤ hiddenSparsity θ := by
  rw [hiddenSparsity_def, hiddenSparsity_def]
  refine Finset.sum_le_sum fun j _ ↦ Nat.add_le_add ?_ le_rfl
  rw [scaleOutputParams_weights]; split_ifs
  · exact matrixSparsity_smul_le c _
  · exact le_rfl

/-- Negation closure of `networkClass`. -/
theorem neg_mem_networkClass {L : ℕ} {p : Fin (L + 2) → ℕ} {s : ℕ} {F : ℝ}
    {f : (Fin (p 0) → ℝ) → (Fin (p (Fin.last (L + 1))) → ℝ)}
    (hf : f ∈ networkClass L p s F) :
    -f ∈ networkClass L p s F := by
  rcases hf with ⟨θ, rfl, hbd, hsp, hF⟩
  refine ⟨scaleOutputParams (-1) θ, funext fun z ↦ by simp,
    isWeightBounded_scaleOutputParams (by norm_num) hbd,
    (hiddenSparsity_scaleOutputParams_le _ _).trans hsp, fun z i ↦ by simpa using hF z i⟩

end BasicCombinators

/-! ### 2. Architecture Transport and Width Widening -/

section WidthWidening

/-- Transport `θ : Params L p` along a pointwise equality `hp : ∀ j, p j = q j`. -/
def castArch {L : ℕ} {p q : Fin (L + 2) → ℕ} (θ : Params L p) (hp : ∀ j, p j = q j) :
    Params L q where
  weights j := castMatrix (hp j.succ) (hp j.castSucc) (θ.weights j)
  shifts j := castVec (hp j.succ.castSucc) (θ.shifts j)

@[simp, grind =] theorem castArch_weights {L : ℕ} {p q : Fin (L + 2) → ℕ} (θ : Params L p)
    (hp : ∀ j, p j = q j) (j : Fin (L + 1)) :
    (castArch θ hp).weights j = castMatrix (hp j.succ) (hp j.castSucc) (θ.weights j) := by rfl

@[simp, grind =] theorem castArch_shifts {L : ℕ} {p q : Fin (L + 2) → ℕ} (θ : Params L p)
    (hp : ∀ j, p j = q j) (j : Fin L) :
    (castArch θ hp).shifts j = castVec (hp j.succ.castSucc) (θ.shifts j) := by rfl

/-- Evaluation of `castArch θ hp` transports `eval θ` via `Fin.cast`. -/
theorem eval_castArch {L : ℕ} {p q : Fin (L + 2) → ℕ} (θ : Params L p) (hp : ∀ j, p j = q j)
    (z : Fin (q 0) → ℝ) :
    eval (castArch θ hp) z =
      castVec (hp (Fin.last (L + 1))) (eval θ (castVec (hp 0).symm z)) := by
  rw [eval_def, eval_def]
  suffices h : ∀ j : Fin (L + 1), layerEval (castArch θ hp) j z =
      castVec (hp j.succ) (layerEval θ j (castVec (hp 0).symm z)) from h (Fin.last L)
  refine Fin.induction ?_ ?_
  · rw [layerEval_zero, layerEval_zero, castArch_weights]
    exact castMatrix_mulVec (hp (0 : Fin (L + 1)).succ) (hp (0 : Fin (L + 1)).castSucc)
      (θ.weights 0) z
  · intro j ih
    rw [layerEval_succ, layerEval_succ, ih, castArch_weights, castArch_shifts]
    change (castMatrix (hp j.succ.succ) (hp j.succ.castSucc) (θ.weights j.succ)).mulVec
      (reluVec (castVec (hp j.succ.castSucc) (θ.shifts j))
        (castVec (hp j.castSucc.succ) _)) = _
    rw [reluVec_castVec (hp j.succ.castSucc), castMatrix_mulVec_castVec]

/-- Weight boundedness is preserved by `castArch`. -/
theorem isWeightBounded_castArch {L : ℕ} {p q : Fin (L + 2) → ℕ} (θ : Params L p)
    (hp : ∀ j, p j = q j) (B : ℝ) :
    IsWeightBounded (castArch θ hp) B ↔ IsWeightBounded θ B := by
  constructor
  · rintro ⟨hw, hs⟩; refine ⟨fun j i k ↦ ?_, fun j i ↦ ?_⟩
    · simpa [castArch_weights, castMatrix_apply] using
        hw j (Fin.cast (hp j.succ) i) (Fin.cast (hp j.castSucc) k)
    · simpa [castArch_shifts, castVec_apply] using hs j (Fin.cast (hp j.succ.castSucc) i)
  · rintro ⟨hw, hs⟩; exact ⟨fun j i k ↦ hw j _ _, fun j i ↦ hs j _⟩

/-- `hiddenSparsity (castArch θ hp) = hiddenSparsity θ`. -/
@[simp, grind =] theorem hiddenSparsity_castArch {L : ℕ} {p q : Fin (L + 2) → ℕ}
    (θ : Params L p) (hp : ∀ j, p j = q j) :
    hiddenSparsity (castArch θ hp) = hiddenSparsity θ := by
  simp only [hiddenSparsity_def, castArch_weights, castArch_shifts]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [matrixSparsity_castMatrix, vecSparsity_castVec]

/-- `totalSparsity (castArch θ hp) = totalSparsity θ`. -/
@[simp, grind =] theorem totalSparsity_castArch {L : ℕ} {p q : Fin (L + 2) → ℕ}
    (θ : Params L p) (hp : ∀ j, p j = q j) :
    totalSparsity (castArch θ hp) = totalSparsity θ := by
  rw [totalSparsity_def, totalSparsity_def, hiddenSparsity_castArch, castArch_weights]
  exact congrArg (· + hiddenSparsity θ) (matrixSparsity_castMatrix _ _ _)

/-- Zero-pad a matrix `W` from `Fin m₁ × Fin n₁` to `Fin m₂ × Fin n₂`. -/
def widenMatrix {m₁ m₂ n₁ n₂ : ℕ} (_hm : m₁ ≤ m₂) (_hn : n₁ ≤ n₂)
    (W : Matrix (Fin m₁) (Fin n₁) ℝ) : Matrix (Fin m₂) (Fin n₂) ℝ :=
  Matrix.of fun i k ↦
    if hi : i.val < m₁ then if hk : k.val < n₁ then W ⟨i.val, hi⟩ ⟨k.val, hk⟩ else 0 else 0

/-- Zero-pad a vector `v` from `Fin m` to `Fin n`. -/
def widenVec {m n : ℕ} (_h : m ≤ n) (v : Fin m → ℝ) : Fin n → ℝ :=
  fun i ↦ if hi : i.val < m then v ⟨i.val, hi⟩ else 0

@[simp, grind =] theorem widenMatrix_apply {m₁ m₂ n₁ n₂ : ℕ} (hm : m₁ ≤ m₂) (hn : n₁ ≤ n₂)
    (W : Matrix (Fin m₁) (Fin n₁) ℝ) (i : Fin m₂) (k : Fin n₂) :
    widenMatrix hm hn W i k =
      if hi : i.val < m₁ then if hk : k.val < n₁ then W ⟨i.val, hi⟩ ⟨k.val, hk⟩ else 0 else 0 :=
  by rfl

@[simp, grind =] theorem widenVec_apply {m n : ℕ} (h : m ≤ n) (v : Fin m → ℝ) (i : Fin n) :
    widenVec h v i = if hi : i.val < m then v ⟨i.val, hi⟩ else 0 := by rfl

private lemma widenMatrix_mulVec_widenVec {m₁ m₂ n₁ n₂ : ℕ} (hm : m₁ ≤ m₂) (hn : n₁ ≤ n₂)
    (W : Matrix (Fin m₁) (Fin n₁) ℝ) (v : Fin n₁ → ℝ) :
    (widenMatrix hm hn W).mulVec (widenVec hn v) = widenVec hm (W.mulVec v) := by
  ext i
  by_cases hi : i.val < m₁
  · simp only [Matrix.mulVec_apply_eq_sum, widenMatrix_apply, widenVec_apply, hi, ↓reduceDIte]
    have hsub : ∑ k ∈ Finset.univ.map (Fin.castLEEmb hn),
        (if hk : k.val < n₁ then W ⟨i.val, hi⟩ ⟨k.val, hk⟩ else 0) *
          (if hk : k.val < n₁ then v ⟨k.val, hk⟩ else 0) =
        ∑ k : Fin n₂,
          (if hk : k.val < n₁ then W ⟨i.val, hi⟩ ⟨k.val, hk⟩ else 0) *
            (if hk : k.val < n₁ then v ⟨k.val, hk⟩ else 0) := by
      refine Finset.sum_subset (Finset.subset_univ _) fun k _ hk ↦ ?_
      have hge : ¬ k.val < n₁ := fun hlt ↦
        hk (Finset.mem_map.mpr ⟨⟨k.val, hlt⟩, Finset.mem_univ _, rfl⟩)
      simp [hge]
    rw [← hsub, Finset.sum_map]
    exact Finset.sum_congr rfl fun k _ ↦ by simp
  · simp [Matrix.mulVec_apply_eq_sum, widenMatrix_apply, widenVec_apply, hi]

private lemma reluVec_widenVec {m n : ℕ} (h : m ≤ n) (v z : Fin m → ℝ) :
    reluVec (widenVec h v) (widenVec h z) = widenVec h (reluVec v z) := by
  ext i; by_cases hi : i.val < m <;> simp [widenVec_apply, hi]

private lemma matrixSparsity_widenMatrix {m₁ m₂ n₁ n₂ : ℕ} (hm : m₁ ≤ m₂) (hn : n₁ ≤ n₂)
    (W : Matrix (Fin m₁) (Fin n₁) ℝ) :
    matrixSparsity (widenMatrix hm hn W) = matrixSparsity W := by
  let f : Fin m₁ × Fin n₁ → Fin m₂ × Fin n₂ := fun p ↦ (Fin.castLE hm p.1, Fin.castLE hn p.2)
  have hinj : Function.Injective f := fun ⟨_, _⟩ ⟨_, _⟩ h ↦
    Prod.ext (Fin.ext (congrArg (fun p ↦ p.1.val) h)) (Fin.ext (congrArg (fun p ↦ p.2.val) h))
  have him : {idx : Fin m₂ × Fin n₂ | widenMatrix hm hn W idx.1 idx.2 ≠ 0} =
      f '' {idx : Fin m₁ × Fin n₁ | W idx.1 idx.2 ≠ 0} := by
    ext ⟨i, k⟩; constructor
    · intro hik; simp only [Set.mem_ofPred_eq, widenMatrix_apply] at hik
      split_ifs at hik with hi hk
      · exact ⟨(⟨i.val, hi⟩, ⟨k.val, hk⟩), hik, by ext <;> rfl⟩
      · exact absurd rfl hik
      · exact absurd rfl hik
    · rintro ⟨⟨i₁, k₁⟩, hik, h⟩
      have hi : i = Fin.castLE hm i₁ := (congrArg Prod.fst h).symm
      have hk : k = Fin.castLE hn k₁ := (congrArg Prod.snd h).symm
      subst hi hk; simpa [widenMatrix_apply] using hik
  rw [matrixSparsity_def, him, Set.ncard_image_of_injective _ hinj, matrixSparsity_def]

private lemma vecSparsity_widenVec {m n : ℕ} (h : m ≤ n) (v : Fin m → ℝ) :
    vecSparsity (widenVec h v) = vecSparsity v := by
  have him : {i : Fin n | widenVec h v i ≠ 0} = Fin.castLE h '' {i : Fin m | v i ≠ 0} := by
    ext i; constructor
    · intro hi; simp only [Set.mem_ofPred_eq, widenVec_apply] at hi
      split_ifs at hi with him'
      · exact ⟨⟨i.val, him'⟩, hi, rfl⟩
      · exact absurd rfl hi
    · rintro ⟨_, hi₁, rfl⟩; simpa [widenVec_apply] using hi₁
  rw [vecSparsity_def, him, Set.ncard_image_of_injective _ (Fin.castLE_injective h),
    vecSparsity_def]

/-- Zero-pad every hidden layer of `θ : Params L p` from width profile `p` to a wider profile
`q` (`∀ j, p j ≤ q j`), keeping input and output dimensions equal (`p 0 = q 0` and
`p (Fin.last (L + 1)) = q (Fin.last (L + 1))`). -/
def widenParams {L : ℕ} {p q : Fin (L + 2) → ℕ} (θ : Params L p) (hle : ∀ j, p j ≤ q j) :
    Params L q where
  weights j := widenMatrix (hle j.succ) (hle j.castSucc) (θ.weights j)
  shifts j := widenVec (hle j.succ.castSucc) (θ.shifts j)

@[simp, grind =] theorem widenParams_weights {L : ℕ} {p q : Fin (L + 2) → ℕ} (θ : Params L p)
    (hle : ∀ j, p j ≤ q j) (j : Fin (L + 1)) :
    (widenParams θ hle).weights j = widenMatrix (hle j.succ) (hle j.castSucc) (θ.weights j) :=
  by rfl

@[simp, grind =] theorem widenParams_shifts {L : ℕ} {p q : Fin (L + 2) → ℕ} (θ : Params L p)
    (hle : ∀ j, p j ≤ q j) (j : Fin L) :
    (widenParams θ hle).shifts j = widenVec (hle j.succ.castSucc) (θ.shifts j) := by rfl

/-- Evaluation is preserved by `widenParams` up to endpoint equality casts. -/
theorem eval_widenParams {L : ℕ} {p q : Fin (L + 2) → ℕ} (θ : Params L p)
    (hle : ∀ j, p j ≤ q j) (h0 : p 0 = q 0) (hlast : p (Fin.last (L + 1)) = q (Fin.last (L + 1)))
    (z : Fin (q 0) → ℝ) :
    eval (widenParams θ hle) z = castVec hlast (eval θ (castVec h0.symm z)) := by
  have hw0 : z = widenVec (hle 0) (castVec h0.symm z) := by
    ext k; simp [widenVec_apply, castVec_apply, h0]
  have hlayer : ∀ j : Fin (L + 1), layerEval (widenParams θ hle) j z =
      widenVec (hle j.succ) (layerEval θ j (castVec h0.symm z)) := by
    refine Fin.induction ?_ ?_
    · rw [layerEval_zero, layerEval_zero, widenParams_weights]
      nth_rw 1 [hw0]
      exact widenMatrix_mulVec_widenVec (hle _) (hle 0) (θ.weights 0) (castVec h0.symm z)
    · intro j ih; rw [layerEval_succ, layerEval_succ, ih, widenParams_weights, widenParams_shifts]
      change (widenMatrix (hle j.succ.succ) (hle j.succ.castSucc) (θ.weights j.succ)).mulVec
        (reluVec (widenVec (hle j.succ.castSucc) (θ.shifts j))
          (widenVec (hle j.castSucc.succ) _)) = _
      rw [reluVec_widenVec (hle j.succ.castSucc), widenMatrix_mulVec_widenVec]
  rw [eval_def, eval_def, hlayer (Fin.last L)]
  ext i
  have hi : i.val < p (Fin.last L).succ := by
    have hlt := i.isLt
    change i.val < q (Fin.last (L + 1)) at hlt
    rw [← hlast] at hlt
    exact hlt
  simp only [widenVec_apply, castVec_apply, hi, ↓reduceDIte]
  congr 1

/-- Weight boundedness is preserved by `widenParams` for `B ≥ 0`. -/
theorem isWeightBounded_widenParams {L : ℕ} {p q : Fin (L + 2) → ℕ} {θ : Params L p}
    (hle : ∀ j, p j ≤ q j) {B : ℝ} (hB : 0 ≤ B) (hθ : IsWeightBounded θ B) :
    IsWeightBounded (widenParams θ hle) B := by
  refine ⟨fun j i k ↦ ?_, fun j i ↦ ?_⟩
  · rw [widenParams_weights, widenMatrix_apply]
    split_ifs
    · exact hθ.1 j _ _
    · simpa using hB
    · simpa using hB
  · rw [widenParams_shifts, widenVec_apply]; split_ifs
    · exact hθ.2 j _
    · simpa using hB

/-- `hiddenSparsity (widenParams θ hle) = hiddenSparsity θ`. -/
@[simp, grind =] theorem hiddenSparsity_widenParams {L : ℕ} {p q : Fin (L + 2) → ℕ}
    (θ : Params L p) (hle : ∀ j, p j ≤ q j) :
    hiddenSparsity (widenParams θ hle) = hiddenSparsity θ := by
  simp only [hiddenSparsity_def, widenParams_weights, widenParams_shifts]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [matrixSparsity_widenMatrix, vecSparsity_widenVec]

/-- `totalSparsity (widenParams θ hle) = totalSparsity θ`. -/
@[simp, grind =] theorem totalSparsity_widenParams {L : ℕ} {p q : Fin (L + 2) → ℕ}
    (θ : Params L p) (hle : ∀ j, p j ≤ q j) :
    totalSparsity (widenParams θ hle) = totalSparsity θ := by
  rw [totalSparsity_def, totalSparsity_def, hiddenSparsity_widenParams, widenParams_weights]
  exact congrArg (· + hiddenSparsity θ) (matrixSparsity_widenMatrix _ _ _)

/-- Layer-width monotonicity of `networkClass` when endpoints coincide (`q 0 = p 0` and
`q (Fin.last (L + 1)) = p (Fin.last (L + 1))`) and `∀ j, p j ≤ q j`. -/
theorem mem_networkClass_widen {L : ℕ} {p q : Fin (L + 2) → ℕ} {s : ℕ} {F : ℝ}
    (hle : ∀ j, p j ≤ q j) (h0 : p 0 = q 0) (hlast : p (Fin.last (L + 1)) = q (Fin.last (L + 1)))
    {f : (Fin (p 0) → ℝ) → (Fin (p (Fin.last (L + 1))) → ℝ)} (hf : f ∈ networkClass L p s F) :
    (fun z ↦ castVec hlast (f (castVec h0.symm z))) ∈ networkClass L q s F := by
  rcases hf with ⟨θ, rfl, hbd, hsp, hF⟩
  refine ⟨widenParams θ hle, funext (eval_widenParams θ hle h0 hlast),
    isWeightBounded_widenParams hle zero_le_one hbd,
    by rw [hiddenSparsity_widenParams]; exact hsp, fun z i ↦ ?_⟩
  simpa [castVec_apply] using hF (castVec h0.symm z) (Fin.cast hlast.symm i)

end WidthWidening

/-! ### 3. Composition and Depth Padding -/

section CompositionAndDepth

/-- Architecture profile for composing a depth-`L₁` network `p₁` followed by a depth-`L₂` network
`p₂` through a `2 * p₂ 0` ReLU identity interface layer: total depth `L₁ + 1 + L₂`. -/
@[expose] def compArch {L₁ L₂ : ℕ} (p₁ : Fin (L₁ + 2) → ℕ) (p₂ : Fin (L₂ + 2) → ℕ) :
    Fin (L₁ + 1 + L₂ + 2) → ℕ :=
  Fin.cases (p₁ 0) fun j : Fin (L₁ + 1 + L₂ + 1) ↦
    if _ : j.val < L₁ then p₁ ⟨j.val + 1, by omega⟩
    else if _ : j.val = L₁ then p₂ 0 + p₂ 0
    else p₂ ⟨j.val - L₁, by omega⟩

/-- Prefix values of `compArch p₁ p₂` agree with `p₁`. -/
theorem compArch_lt {L₁ L₂ : ℕ} (p₁ : Fin (L₁ + 2) → ℕ) (p₂ : Fin (L₂ + 2) → ℕ)
    {k : ℕ} (hk : k ≤ L₁) : compArch p₁ p₂ ⟨k, by omega⟩ = p₁ ⟨k, by omega⟩ := by
  cases k with
  | zero => rfl
  | succ k' =>
    have hk' : k' < L₁ := by omega
    rw [show (⟨k' + 1, by omega⟩ : Fin (L₁ + 1 + L₂ + 2)) = Fin.succ ⟨k', by omega⟩ from rfl,
      compArch, Fin.cases_succ]; simp [hk']

/-- Middle identity-interface width of `compArch p₁ p₂` is `p₂ 0 + p₂ 0`. -/
theorem compArch_mid {L₁ L₂ : ℕ} (p₁ : Fin (L₁ + 2) → ℕ) (p₂ : Fin (L₂ + 2) → ℕ) :
    compArch p₁ p₂ ⟨L₁ + 1, by omega⟩ = p₂ 0 + p₂ 0 := by
  rw [show (⟨L₁ + 1, by omega⟩ : Fin (L₁ + 1 + L₂ + 2)) = Fin.succ ⟨L₁, by omega⟩ from rfl,
    compArch, Fin.cases_succ]; simp

/-- Suffix values of `compArch p₁ p₂` agree with `p₂`. -/
theorem compArch_right {L₁ L₂ : ℕ} (p₁ : Fin (L₁ + 2) → ℕ) (p₂ : Fin (L₂ + 2) → ℕ)
    {m : ℕ} (hm : 1 ≤ m) (hm' : m ≤ L₂ + 1) :
    compArch p₁ p₂ ⟨L₁ + 1 + m, by omega⟩ = p₂ ⟨m, by omega⟩ := by
  rw [show (⟨L₁ + 1 + m, by omega⟩ : Fin (L₁ + 1 + L₂ + 2)) = Fin.succ ⟨L₁ + m, by omega⟩ from
    Fin.ext (by simp; omega), compArch, Fin.cases_succ]
  simp only [show ¬ L₁ + m < L₁ by omega, ↓reduceDIte, show L₁ + m ≠ L₁ by omega]
  congr 1; ext; simp

/-- Endpoint output dimension of `compArch p₁ p₂` equals `p₂ (Fin.last (L₂ + 1))`. -/
theorem compArch_last {L₁ L₂ : ℕ} (p₁ : Fin (L₁ + 2) → ℕ) (p₂ : Fin (L₂ + 2) → ℕ) :
    compArch p₁ p₂ (Fin.last (L₁ + 1 + L₂ + 1)) = p₂ (Fin.last (L₂ + 1)) := by
  rw [show (Fin.last (L₁ + 1 + L₂ + 1) : Fin (L₁ + 1 + L₂ + 2)) =
    ⟨L₁ + 1 + (L₂ + 1), by omega⟩ from Fin.ext (by simp; omega),
    compArch_right p₁ p₂ (by omega) (le_refl _)]
  rfl

private lemma compArch_mid_succ {L₁ L₂ : ℕ} (p₁ : Fin (L₁ + 2) → ℕ) (p₂ : Fin (L₂ + 2) → ℕ)
    (j : Fin (L₁ + 1 + L₂ + 1)) (hj : j.val = L₁) :
    p₂ 0 + p₂ 0 = compArch p₁ p₂ j.succ := by
  have h1 : j.succ = (⟨L₁ + 1, by omega⟩ : Fin (L₁ + 1 + L₂ + 2)) := Fin.ext (by simp [hj])
  rw [h1, compArch_mid]

private lemma compArch_mid_castSucc {L₁ L₂ : ℕ} (p₁ : Fin (L₁ + 2) → ℕ) (p₂ : Fin (L₂ + 2) → ℕ)
    (j : Fin (L₁ + 1 + L₂ + 1)) (hj : j.val = L₁) :
    p₁ (Fin.last L₁).castSucc = compArch p₁ p₂ j.castSucc := by
  have h1 : j.castSucc = (⟨L₁, by omega⟩ : Fin (L₁ + 1 + L₂ + 2)) := Fin.ext (by simp [hj])
  rw [h1, compArch_lt p₁ p₂ le_rfl]; rfl

private lemma compArch_bridge_succ {L₁ L₂ : ℕ} (p₁ : Fin (L₁ + 2) → ℕ) (p₂ : Fin (L₂ + 2) → ℕ)
    (j : Fin (L₁ + 1 + L₂ + 1)) (hj : j.val = L₁ + 1) :
    p₂ (0 : Fin (L₂ + 1)).succ = compArch p₁ p₂ j.succ := by
  have h1 : j.succ = (⟨L₁ + 1 + 1, by omega⟩ : Fin (L₁ + 1 + L₂ + 2)) := Fin.ext (by simp [hj])
  rw [h1, compArch_right p₁ p₂ le_rfl (by omega)]; rfl

private lemma compArch_bridge_castSucc {L₁ L₂ : ℕ} (p₁ : Fin (L₁ + 2) → ℕ)
    (p₂ : Fin (L₂ + 2) → ℕ) (j : Fin (L₁ + 1 + L₂ + 1)) (hj : j.val = L₁ + 1) :
    p₂ 0 + p₂ 0 = compArch p₁ p₂ j.castSucc := by
  have h1 : j.castSucc = (⟨L₁ + 1, by omega⟩ : Fin (L₁ + 1 + L₂ + 2)) := Fin.ext (by simp [hj])
  rw [h1, compArch_mid]

private lemma compArch_right_succ {L₁ L₂ : ℕ} (p₁ : Fin (L₁ + 2) → ℕ) (p₂ : Fin (L₂ + 2) → ℕ)
    (j : Fin (L₁ + 1 + L₂ + 1)) (hj : L₁ + 1 < j.val) :
    p₂ (⟨j.val - (L₁ + 1), by omega⟩ : Fin (L₂ + 1)).succ = compArch p₁ p₂ j.succ := by
  have h1 : j.succ = (⟨L₁ + 1 + (j.val - L₁), by omega⟩ : Fin (L₁ + 1 + L₂ + 2)) :=
    Fin.ext (by simp; omega)
  rw [h1, compArch_right p₁ p₂ (m := j.val - L₁) (by omega) (by omega)]
  exact congrArg p₂ (Fin.ext (by simp; omega))

private lemma compArch_right_castSucc {L₁ L₂ : ℕ} (p₁ : Fin (L₁ + 2) → ℕ)
    (p₂ : Fin (L₂ + 2) → ℕ) (j : Fin (L₁ + 1 + L₂ + 1)) (hj : L₁ + 1 < j.val) :
    p₂ (⟨j.val - (L₁ + 1), by omega⟩ : Fin (L₂ + 1)).castSucc = compArch p₁ p₂ j.castSucc := by
  have h1 : j.castSucc = (⟨L₁ + 1 + (j.val - (L₁ + 1)), by omega⟩ : Fin (L₁ + 1 + L₂ + 2)) :=
    Fin.ext (by simp; omega)
  rw [h1, compArch_right p₁ p₂ (m := j.val - (L₁ + 1)) (by omega) (by omega)]
  rfl

private lemma compArch_right_shift {L₁ L₂ : ℕ} (p₁ : Fin (L₁ + 2) → ℕ) (p₂ : Fin (L₂ + 2) → ℕ)
    (j : Fin (L₁ + 1 + L₂)) (hj : L₁ + 1 ≤ j.val) :
    p₂ (⟨j.val - (L₁ + 1), by omega⟩ : Fin L₂).succ.castSucc = compArch p₁ p₂ j.succ.castSucc := by
  have h1 : j.succ.castSucc = (⟨L₁ + 1 + (j.val - L₁), by omega⟩ : Fin (L₁ + 1 + L₂ + 2)) :=
    Fin.ext (by simp; omega)
  rw [h1, compArch_right p₁ p₂ (m := j.val - L₁) (by omega) (by omega)]
  exact congrArg p₂ (Fin.ext (by simp; omega))

private lemma castMatrix_weights_eq {L : ℕ} {p : Fin (L + 2) → ℕ} {θ : Params L p}
    {m n : ℕ} {j₁ j₂ : Fin (L + 1)} (hj : j₁ = j₂)
    (hm₁ : p j₁.succ = m) (hn₁ : p j₁.castSucc = n)
    (hm₂ : p j₂.succ = m) (hn₂ : p j₂.castSucc = n) :
    castMatrix hm₁ hn₁ (θ.weights j₁) = castMatrix hm₂ hn₂ (θ.weights j₂) := by
  subst hj; rfl

private lemma castVec_shifts_eq {L : ℕ} {p : Fin (L + 2) → ℕ} {θ : Params L p}
    {m : ℕ} {j₁ j₂ : Fin L} (hj : j₁ = j₂)
    (hm₁ : p j₁.succ.castSucc = m) (hm₂ : p j₂.succ.castSucc = m) :
    castVec hm₁ (θ.shifts j₁) = castVec hm₂ (θ.shifts j₂) := by
  subst hj; rfl

private lemma matrixSparsity_weights_congr {L : ℕ} {p : Fin (L + 2) → ℕ} (θ : Params L p)
    {j₁ j₂ : Fin (L + 1)} (h : j₁ = j₂) :
    matrixSparsity (θ.weights j₁) = matrixSparsity (θ.weights j₂) := by
  subst h; rfl

private lemma vecSparsity_shifts_congr {L : ℕ} {p : Fin (L + 2) → ℕ} (θ : Params L p)
    {j₁ j₂ : Fin L} (h : j₁ = j₂) :
    vecSparsity (θ.shifts j₁) = vecSparsity (θ.shifts j₂) := by
  subst h; rfl

/-- Composition of ReLU networks `θ₁` followed by `θ₂` (assuming `h : p₁ (Fin.last (L₁ + 1)) =
p₂ 0`) via a `2 * p₂ 0` ReLU identity layer `x = relu x - relu (-x)`. Preserves entrywise weight
bounds without requiring `max B 1`. -/
def compParams {L₁ L₂ : ℕ} {p₁ : Fin (L₁ + 2) → ℕ} {p₂ : Fin (L₂ + 2) → ℕ}
    (θ₁ : Params L₁ p₁) (θ₂ : Params L₂ p₂) (h : p₁ (Fin.last (L₁ + 1)) = p₂ 0) :
    Params (L₁ + 1 + L₂) (compArch p₁ p₂) where
  weights j :=
    if hj1 : j.val < L₁ then
      castMatrix (compArch_lt p₁ p₂ (k := j.val + 1) (by omega)).symm
        (compArch_lt p₁ p₂ (k := j.val) (by omega)).symm
        (θ₁.weights ⟨j.val, by omega⟩)
    else if hj2 : j.val = L₁ then
      let W := castMatrix h rfl (θ₁.weights (Fin.last L₁))
      castMatrix (compArch_mid_succ p₁ p₂ j hj2) (compArch_mid_castSucc p₁ p₂ j hj2)
        (stackMatrix W (-W))
    else if hj3 : j.val = L₁ + 1 then
      castMatrix (compArch_bridge_succ p₁ p₂ j hj3) (compArch_bridge_castSucc p₁ p₂ j hj3)
        (rowConcatMatrix
          (castMatrix rfl (show p₂ (0 : Fin (L₂ + 1)).castSucc = p₂ 0 from rfl) (θ₂.weights 0))
          (-(castMatrix rfl (show p₂ (0 : Fin (L₂ + 1)).castSucc = p₂ 0 from rfl)
            (θ₂.weights 0))))
    else
      have hjgt : L₁ + 1 < j.val := by omega
      castMatrix (compArch_right_succ p₁ p₂ j hjgt) (compArch_right_castSucc p₁ p₂ j hjgt)
        (θ₂.weights ⟨j.val - (L₁ + 1), by omega⟩)
  shifts j :=
    if hj1 : j.val < L₁ then
      castVec
        (show p₁ (⟨j.val, hj1⟩ : Fin L₁).succ.castSucc = compArch p₁ p₂ j.succ.castSucc from
          (compArch_lt p₁ p₂ (k := j.val + 1) (by omega)).symm)
        (θ₁.shifts ⟨j.val, hj1⟩)
    else if _ : j.val = L₁ then 0
    else
      have hjgt : L₁ + 1 ≤ j.val := by omega
      castVec (compArch_right_shift p₁ p₂ j hjgt) (θ₂.shifts ⟨j.val - (L₁ + 1), by omega⟩)

private lemma compParams_weights_lt {L₁ L₂ : ℕ} {p₁ : Fin (L₁ + 2) → ℕ} {p₂ : Fin (L₂ + 2) → ℕ}
    (θ₁ : Params L₁ p₁) (θ₂ : Params L₂ p₂) (h : p₁ (Fin.last (L₁ + 1)) = p₂ 0)
    (j : Fin (L₁ + 1 + L₂ + 1)) (hj : j.val < L₁) :
    (compParams θ₁ θ₂ h).weights j =
      castMatrix (compArch_lt p₁ p₂ (k := j.val + 1) (by omega)).symm
        (compArch_lt p₁ p₂ (k := j.val) (by omega)).symm
        (θ₁.weights ⟨j.val, by omega⟩) := by
  dsimp only [compParams]
  rw [dite_eq_left_of_eq_true (eq_true hj)]

private lemma compParams_weights_mid {L₁ L₂ : ℕ} {p₁ : Fin (L₁ + 2) → ℕ} {p₂ : Fin (L₂ + 2) → ℕ}
    (θ₁ : Params L₁ p₁) (θ₂ : Params L₂ p₂) (h : p₁ (Fin.last (L₁ + 1)) = p₂ 0) :
    (compParams θ₁ θ₂ h).weights ⟨L₁, by omega⟩ =
      castMatrix (compArch_mid_succ p₁ p₂ ⟨L₁, by omega⟩ rfl)
        (compArch_mid_castSucc p₁ p₂ ⟨L₁, by omega⟩ rfl)
        (stackMatrix (castMatrix h rfl (θ₁.weights (Fin.last L₁)))
          (-(castMatrix h rfl (θ₁.weights (Fin.last L₁))))) := by
  dsimp only [compParams]
  rw [dite_eq_right_of_eq_false (eq_false (lt_irrefl L₁)), dite_eq_left_of_eq_true (eq_true rfl)]

private lemma compParams_weights_mid_zero {L₂ : ℕ} {p₁ : Fin 2 → ℕ} {p₂ : Fin (L₂ + 2) → ℕ}
    (θ₁ : Params 0 p₁) (θ₂ : Params L₂ p₂) (h : p₁ (Fin.last 1) = p₂ 0) :
    (compParams θ₁ θ₂ h).weights 0 =
      castMatrix (compArch_mid_succ p₁ p₂ 0 (by simp))
        (compArch_mid_castSucc p₁ p₂ 0 (by simp))
        (stackMatrix (castMatrix h rfl (θ₁.weights (Fin.last 0)))
          (-(castMatrix h rfl (θ₁.weights (Fin.last 0))))) := by
  dsimp only [compParams]
  split_ifs with h1 h2 h3
  · exact absurd h1 (by simp)
  · rfl
  · exact absurd h2 (by simp)
  · exact absurd h2 (by simp)

private lemma compParams_weights_bridge {L₁ L₂ : ℕ} {p₁ : Fin (L₁ + 2) → ℕ} {p₂ : Fin (L₂ + 2) → ℕ}
    (θ₁ : Params L₁ p₁) (θ₂ : Params L₂ p₂) (h : p₁ (Fin.last (L₁ + 1)) = p₂ 0) :
    (compParams θ₁ θ₂ h).weights (Fin.succ ⟨L₁, by omega⟩) =
      castMatrix (compArch_bridge_succ p₁ p₂ (Fin.succ ⟨L₁, by omega⟩) rfl)
        (compArch_bridge_castSucc p₁ p₂ (Fin.succ ⟨L₁, by omega⟩) rfl)
        (rowConcatMatrix
          (castMatrix rfl (show p₂ (0 : Fin (L₂ + 1)).castSucc = p₂ 0 from rfl) (θ₂.weights 0))
          (-(castMatrix rfl (show p₂ (0 : Fin (L₂ + 1)).castSucc = p₂ 0 from rfl)
            (θ₂.weights 0)))) := by
  dsimp only [compParams]
  split_ifs with h1 h2 h3
  · exact absurd h1 (by simp)
  · exact absurd h2 (by simp)
  · rfl
  · exact absurd h3 (by simp)

private lemma compParams_weights_right {L₁ L₂ : ℕ} {p₁ : Fin (L₁ + 2) → ℕ} {p₂ : Fin (L₂ + 2) → ℕ}
    (θ₁ : Params L₁ p₁) (θ₂ : Params L₂ p₂) (h : p₁ (Fin.last (L₁ + 1)) = p₂ 0)
    (m : ℕ) (hm : m < L₂) :
    (compParams θ₁ θ₂ h).weights (Fin.succ ⟨L₁ + 1 + m, by omega⟩) =
      castMatrix
        (show p₂ (Fin.succ ⟨m, hm⟩).succ =
            compArch p₁ p₂ (Fin.succ ⟨L₁ + 1 + m, by omega⟩ : Fin (L₁ + 1 + L₂ + 1)).succ from
          (congrArg p₂ (Fin.ext (by simp; omega))).trans
            (compArch_right_succ p₁ p₂ (Fin.succ ⟨L₁ + 1 + m, by omega⟩) (by simp)))
        (show p₂ (Fin.succ ⟨m, hm⟩).castSucc =
            compArch p₁ p₂ (Fin.succ ⟨L₁ + 1 + m, by omega⟩ : Fin (L₁ + 1 + L₂ + 1)).castSucc from
          (congrArg p₂ (Fin.ext (by simp; omega))).trans
            (compArch_right_castSucc p₁ p₂ (Fin.succ ⟨L₁ + 1 + m, by omega⟩) (by simp)))
        (θ₂.weights (Fin.succ ⟨m, hm⟩)) := by
  dsimp only [compParams]
  split_ifs with h1 h2 h3
  · exfalso; simp only [Fin.val_succ] at h1; omega
  · exfalso; simp only [Fin.val_succ] at h2; omega
  · exfalso; simp only [Fin.val_succ] at h3; omega
  · exact castMatrix_weights_eq (Fin.ext (by simp; omega)) _ _ _ _

private lemma compParams_shifts_lt {L₁ L₂ : ℕ} {p₁ : Fin (L₁ + 2) → ℕ} {p₂ : Fin (L₂ + 2) → ℕ}
    (θ₁ : Params L₁ p₁) (θ₂ : Params L₂ p₂) (h : p₁ (Fin.last (L₁ + 1)) = p₂ 0)
    (j : Fin (L₁ + 1 + L₂)) (hj : j.val < L₁) :
    (compParams θ₁ θ₂ h).shifts j =
      castVec (show p₁ (⟨j.val, hj⟩ : Fin L₁).succ.castSucc = compArch p₁ p₂ j.succ.castSucc from
          (compArch_lt p₁ p₂ (k := j.val + 1) (by omega)).symm)
        (θ₁.shifts ⟨j.val, hj⟩) := by
  dsimp only [compParams]
  rw [dite_eq_left_of_eq_true (eq_true hj)]

private lemma compParams_shifts_mid {L₁ L₂ : ℕ} {p₁ : Fin (L₁ + 2) → ℕ} {p₂ : Fin (L₂ + 2) → ℕ}
    (θ₁ : Params L₁ p₁) (θ₂ : Params L₂ p₂) (h : p₁ (Fin.last (L₁ + 1)) = p₂ 0) :
    (compParams θ₁ θ₂ h).shifts ⟨L₁, by omega⟩ = 0 := by
  dsimp only [compParams]
  rw [dite_eq_right_of_eq_false (eq_false (lt_irrefl L₁)), dite_eq_left_of_eq_true (eq_true rfl)]

private lemma compParams_shifts_right {L₁ L₂ : ℕ} {p₁ : Fin (L₁ + 2) → ℕ} {p₂ : Fin (L₂ + 2) → ℕ}
    (θ₁ : Params L₁ p₁) (θ₂ : Params L₂ p₂) (h : p₁ (Fin.last (L₁ + 1)) = p₂ 0)
    (m : ℕ) (hm : m < L₂) :
    (compParams θ₁ θ₂ h).shifts ⟨L₁ + 1 + m, by omega⟩ =
      castVec
        (show p₂ (⟨m, hm⟩ : Fin L₂).succ.castSucc =
            compArch p₁ p₂ (⟨L₁ + 1 + m, by omega⟩ : Fin (L₁ + 1 + L₂)).succ.castSucc from
          (congrArg p₂ (Fin.ext (by simp))).trans
            (compArch_right_shift p₁ p₂ ⟨L₁ + 1 + m, by omega⟩ (by simp)))
        (θ₂.shifts ⟨m, hm⟩) := by
  dsimp only [compParams]
  split_ifs with h1 h2
  · exfalso; change L₁ + 1 + m < L₁ at h1; omega
  · exfalso; change L₁ + 1 + m = L₁ at h2; omega
  · exact castVec_shifts_eq (Fin.ext (by simp)) _ _

private lemma layerEval_compParams_lt {L₁ L₂ : ℕ} {p₁ : Fin (L₁ + 2) → ℕ} {p₂ : Fin (L₂ + 2) → ℕ}
    (θ₁ : Params L₁ p₁) (θ₂ : Params L₂ p₂) (h : p₁ (Fin.last (L₁ + 1)) = p₂ 0)
    (z : Fin (p₁ 0) → ℝ) :
    ∀ k (hk : k < L₁), layerEval (compParams θ₁ θ₂ h) ⟨k, by omega⟩ z =
      castVec (compArch_lt p₁ p₂ (k := k + 1) (by omega)).symm
        (layerEval θ₁ ⟨k, by omega⟩ z) := by
  let z' : Fin (compArch p₁ p₂ 0) → ℝ := z
  change ∀ k (hk : k < L₁), layerEval (compParams θ₁ θ₂ h) ⟨k, by omega⟩ z' =
    castVec (compArch_lt p₁ p₂ (k := k + 1) (by omega)).symm (layerEval θ₁ ⟨k, by omega⟩ z)
  intro k; induction k with
  | zero =>
    intro hk
    change layerEval (compParams θ₁ θ₂ h) 0 z' = castVec _ (layerEval θ₁ 0 z)
    rw [layerEval_zero, layerEval_zero, compParams_weights_lt θ₁ θ₂ h 0 hk]
    exact castMatrix_mulVec _ _ _ z'
  | succ k ih =>
    intro hk; have hk' : k < L₁ := by omega
    change layerEval (compParams θ₁ θ₂ h) (Fin.succ ⟨k, by omega⟩) z' =
      castVec _ (layerEval θ₁ (Fin.succ ⟨k, hk'⟩) z)
    rw [layerEval_succ, layerEval_succ]
    have ihk : layerEval (compParams θ₁ θ₂ h)
        (⟨k, by omega⟩ : Fin (L₁ + 1 + L₂)).castSucc z' =
        castVec (compArch_lt p₁ p₂ (k := k + 1) (by omega)).symm
          (layerEval θ₁ (⟨k, hk'⟩ : Fin L₁).castSucc z) := ih hk'
    rw [ihk, compParams_weights_lt θ₁ θ₂ h (Fin.succ ⟨k, by omega⟩) (by simpa using hk),
      compParams_shifts_lt θ₁ θ₂ h ⟨k, by omega⟩ hk']
    change (castMatrix _ _ (θ₁.weights ⟨k + 1, by omega⟩)).mulVec
      (reluVec (castVec _ (θ₁.shifts ⟨k, hk'⟩)) (castVec _ _)) = _
    rw [reluVec_castVec (show p₁ (⟨k, hk'⟩ : Fin L₁).succ.castSucc =
        compArch p₁ p₂ (⟨k, by omega⟩ : Fin (L₁ + 1 + L₂)).succ.castSucc from
      (compArch_lt p₁ p₂ (k := k + 1) (by omega)).symm), castMatrix_mulVec_castVec]
    rfl

private lemma layerEval_compParams_mid {L₁ L₂ : ℕ} {p₁ : Fin (L₁ + 2) → ℕ} {p₂ : Fin (L₂ + 2) → ℕ}
    (θ₁ : Params L₁ p₁) (θ₂ : Params L₂ p₂) (h : p₁ (Fin.last (L₁ + 1)) = p₂ 0)
    (z : Fin (p₁ 0) → ℝ) :
    layerEval (compParams θ₁ θ₂ h) ⟨L₁, by omega⟩ z =
      castVec (compArch_mid p₁ p₂).symm
        (Fin.append (castVec h (eval θ₁ z)) (-(castVec h (eval θ₁ z)))) := by
  let z' : Fin (compArch p₁ p₂ 0) → ℝ := z
  change layerEval (compParams θ₁ θ₂ h) ⟨L₁, by omega⟩ z' = _
  let W := castMatrix h rfl (θ₁.weights (Fin.last L₁))
  have hmul_stack : ∀ u : Fin (p₁ (Fin.last L₁).castSucc) → ℝ,
      (stackMatrix W (-W)).mulVec u =
        Fin.append (castVec h ((θ₁.weights (Fin.last L₁)).mulVec u))
          (-(castVec h ((θ₁.weights (Fin.last L₁)).mulVec u))) := fun u ↦ by
    rw [stackMatrix_mulVec]
    have hWmul : W.mulVec u = castVec h ((θ₁.weights (Fin.last L₁)).mulVec u) := by
      simpa [W] using castMatrix_mulVec h rfl (θ₁.weights (Fin.last L₁)) u
    have hneg : (-W).mulVec u = -(W.mulVec u) := by ext i; simp [Matrix.mulVec_apply_eq_sum]
    rw [hneg, hWmul]
  cases L₁ with
  | zero =>
    change layerEval (compParams θ₁ θ₂ h) 0 z' = _
    have hmul := castMatrix_mulVec (compArch_mid_succ p₁ p₂ 0 (by simp))
      (compArch_mid_castSucc p₁ p₂ 0 (by simp))
      (stackMatrix (castMatrix h rfl (θ₁.weights (Fin.last 0)))
        (-(castMatrix h rfl (θ₁.weights (Fin.last 0))))) z'
    rw [layerEval_zero, compParams_weights_mid_zero θ₁ θ₂ h, hmul, eval_zero, hmul_stack]
    rfl
  | succ L₁' =>
    change layerEval (compParams θ₁ θ₂ h) (Fin.succ ⟨L₁', by omega⟩) z' = _
    rw [layerEval_succ]
    have hprev : layerEval (compParams θ₁ θ₂ h)
        (⟨L₁', by omega⟩ : Fin (L₁' + 1 + 1 + L₂)).castSucc z' =
        castVec (compArch_lt p₁ p₂ (k := L₁' + 1) le_rfl).symm
          (layerEval θ₁ (⟨L₁', by omega⟩ : Fin (L₁' + 1)).castSucc z) :=
      layerEval_compParams_lt θ₁ θ₂ h z L₁' (by omega)
    have hW' : (compParams θ₁ θ₂ h).weights (Fin.succ ⟨L₁', by omega⟩) =
        castMatrix (compArch_mid_succ p₁ p₂ ⟨L₁' + 1, by omega⟩ rfl)
          (compArch_mid_castSucc p₁ p₂ ⟨L₁' + 1, by omega⟩ rfl)
          (stackMatrix W (-W)) :=
      compParams_weights_mid θ₁ θ₂ h
    rw [hprev, hW', compParams_shifts_lt θ₁ θ₂ h ⟨L₁', by omega⟩ (by simp)]
    change (castMatrix _ _ (stackMatrix W (-W))).mulVec
      (reluVec (castVec _ (θ₁.shifts ⟨L₁', by omega⟩)) (castVec _ _)) = _
    rw [reluVec_castVec (show p₁ (⟨L₁', by omega⟩ : Fin (L₁' + 1)).succ.castSucc =
        compArch p₁ p₂ (⟨L₁', by omega⟩ : Fin (L₁' + 1 + 1 + L₂)).succ.castSucc from
      (compArch_lt p₁ p₂ (k := L₁' + 1) le_rfl).symm), castMatrix_mulVec_castVec, hmul_stack,
      eval_def]
    have hlast_eq : layerEval θ₁ (Fin.last (L₁' + 1)) z =
        (θ₁.weights (Fin.last (L₁' + 1))).mulVec
          (reluVec (θ₁.shifts ⟨L₁', by omega⟩)
            (layerEval θ₁ (⟨L₁', by omega⟩ : Fin (L₁' + 1)).castSucc z)) :=
      layerEval_succ θ₁ (Fin.last L₁') z
    rw [hlast_eq]

private lemma layerEval_compParams_right {L₁ L₂ : ℕ} {p₁ : Fin (L₁ + 2) → ℕ} {p₂ : Fin (L₂ + 2) → ℕ}
    (θ₁ : Params L₁ p₁) (θ₂ : Params L₂ p₂) (h : p₁ (Fin.last (L₁ + 1)) = p₂ 0)
    (z : Fin (p₁ 0) → ℝ) :
    ∀ m (hm : m ≤ L₂), layerEval (compParams θ₁ θ₂ h) ⟨L₁ + 1 + m, by omega⟩ z =
      castVec (compArch_right p₁ p₂ (m := m + 1) (by omega) (by omega)).symm
        (layerEval θ₂ ⟨m, by omega⟩ (castVec h (eval θ₁ z))) := by
  let z' : Fin (compArch p₁ p₂ 0) → ℝ := z
  change ∀ m (hm : m ≤ L₂), layerEval (compParams θ₁ θ₂ h) ⟨L₁ + 1 + m, by omega⟩ z' =
    castVec (compArch_right p₁ p₂ (m := m + 1) (by omega) (by omega)).symm
      (layerEval θ₂ ⟨m, by omega⟩ (castVec h (eval θ₁ z)))
  intro m; induction m with
  | zero =>
    intro _
    change layerEval (compParams θ₁ θ₂ h) (Fin.succ ⟨L₁, by omega⟩) z' =
      castVec (compArch_right p₁ p₂ (m := 1) le_rfl (by omega)).symm
        (layerEval θ₂ 0 (castVec h (eval θ₁ z)))
    rw [layerEval_succ]
    have hmid : layerEval (compParams θ₁ θ₂ h) (⟨L₁, by omega⟩ : Fin (L₁ + 1 + L₂)).castSucc z' =
        castVec (compArch_mid p₁ p₂).symm
          (Fin.append (castVec h (eval θ₁ z)) (-(castVec h (eval θ₁ z)))) :=
      layerEval_compParams_mid θ₁ θ₂ h z
    rw [hmid, layerEval_zero, compParams_weights_bridge θ₁ θ₂ h]
    have hv : (compParams θ₁ θ₂ h).shifts ⟨L₁, by omega⟩ =
        castVec (compArch_mid p₁ p₂).symm (0 : Fin (p₂ 0 + p₂ 0) → ℝ) := by
      rw [compParams_shifts_mid]; rfl
    rw [hv, reluVec_castVec, castMatrix_mulVec_castVec]; congr 1
    have h0app : (0 : Fin (p₂ 0 + p₂ 0) → ℝ) = Fin.append 0 0 := by
      ext i; refine Fin.addCases (fun i₁ ↦ ?_) (fun i₂ ↦ ?_) i
      · rw [Fin.append_left]; rfl
      · rw [Fin.append_right]; rfl
    rw [h0app, reluVec_append, rowConcatMatrix_mulVec]
    have hneg : (-(castMatrix rfl (show p₂ (0 : Fin (L₂ + 1)).castSucc = p₂ 0 from rfl)
        (θ₂.weights 0))).mulVec (reluVec 0 (-(castVec h (eval θ₁ z)))) =
        -((castMatrix rfl (show p₂ (0 : Fin (L₂ + 1)).castSucc = p₂ 0 from rfl)
          (θ₂.weights 0)).mulVec (reluVec 0 (-(castVec h (eval θ₁ z))))) := by
      exact Matrix.neg_mulVec _ _
    rw [hneg, ← sub_eq_add_neg, ← Matrix.mulVec_sub, reluVec_sub_reluVec_neg,
      castMatrix_mulVec]
    rfl
  | succ m ih =>
    intro hm
    change layerEval (compParams θ₁ θ₂ h) (Fin.succ ⟨L₁ + 1 + m, by omega⟩) z' =
      castVec _ (layerEval θ₂ (Fin.succ ⟨m, by omega⟩) (castVec h (eval θ₁ z)))
    rw [layerEval_succ, layerEval_succ]
    have ih' : layerEval (compParams θ₁ θ₂ h)
        (⟨L₁ + 1 + m, by omega⟩ : Fin (L₁ + 1 + L₂)).castSucc z' =
        castVec (compArch_right p₁ p₂ (m := m + 1) (by omega) (by omega)).symm
          (layerEval θ₂ (⟨m, by omega⟩ : Fin L₂).castSucc (castVec h (eval θ₁ z))) :=
      ih (by omega)
    rw [ih', compParams_weights_right θ₁ θ₂ h m (by omega),
      compParams_shifts_right θ₁ θ₂ h m (by omega)]
    change (castMatrix _ _ (θ₂.weights (Fin.succ ⟨m, hm⟩))).mulVec
      (reluVec (castVec _ (θ₂.shifts ⟨m, hm⟩)) (castVec _ _)) = _
    rw [reluVec_castVec, castMatrix_mulVec_castVec]

/-- `eval (compParams θ₁ θ₂ h)` realizes the exact function composition `eval θ₂ ∘ eval θ₁`
(up to the endpoint dimension casts). -/
theorem eval_compParams {L₁ L₂ : ℕ} {p₁ : Fin (L₁ + 2) → ℕ} {p₂ : Fin (L₂ + 2) → ℕ}
    (θ₁ : Params L₁ p₁) (θ₂ : Params L₂ p₂) (h : p₁ (Fin.last (L₁ + 1)) = p₂ 0)
    (z : Fin (p₁ 0) → ℝ) :
    eval (compParams θ₁ θ₂ h) z =
      castVec (compArch_last p₁ p₂).symm (eval θ₂ (castVec h (eval θ₁ z))) := by
  let z' : Fin (compArch p₁ p₂ 0) → ℝ := z
  change eval (compParams θ₁ θ₂ h) z' = _
  rw [eval_def, eval_def, layerEval_congr_idx (compParams θ₁ θ₂ h)
    (Fin.ext (by simp) : (Fin.last (L₁ + 1 + L₂) : Fin (L₁ + 1 + L₂ + 1)) =
      ⟨L₁ + 1 + L₂, by omega⟩) z',
    layerEval_compParams_right θ₁ θ₂ h z L₂ (le_refl _)]
  ext i
  rw [castVec_apply, castVec_apply]
  have heq : (⟨L₂, by omega⟩ : Fin (L₂ + 1)) = Fin.last L₂ := Fin.ext rfl
  rw [layerEval_congr_idx θ₂ heq (castVec h (eval θ₁ z)), castVec_apply]
  congr 1

/-- `compParams θ₁ θ₂ h` preserves `IsWeightBounded _ B` for every `B ≥ 0` (even `B < 1`). -/
theorem isWeightBounded_compParams {L₁ L₂ : ℕ} {p₁ : Fin (L₁ + 2) → ℕ} {p₂ : Fin (L₂ + 2) → ℕ}
    {θ₁ : Params L₁ p₁} {θ₂ : Params L₂ p₂} (h : p₁ (Fin.last (L₁ + 1)) = p₂ 0) {B : ℝ}
    (hB : 0 ≤ B) (hθ₁ : IsWeightBounded θ₁ B) (hθ₂ : IsWeightBounded θ₂ B) :
    IsWeightBounded (compParams θ₁ θ₂ h) B := by
  refine ⟨fun j i k ↦ ?_, fun j i ↦ ?_⟩
  · dsimp only [compParams]; split_ifs
    · exact hθ₁.1 _ _ _
    · simp only [castMatrix_apply]
      refine Fin.addCases (fun r ↦ ?_) (fun r ↦ ?_) (Fin.cast _ i)
      · rw [stackMatrix_apply_left, castMatrix_apply]; exact hθ₁.1 _ _ _
      · rw [stackMatrix_apply_right, Matrix.neg_apply, abs_neg, castMatrix_apply]
        exact hθ₁.1 _ _ _
    · simp only [castMatrix_apply]
      refine Fin.addCases (fun c ↦ ?_) (fun c ↦ ?_) (Fin.cast _ k)
      · rw [rowConcatMatrix_apply_left, castMatrix_apply]; exact hθ₂.1 _ _ _
      · rw [rowConcatMatrix_apply_right, Matrix.neg_apply, abs_neg, castMatrix_apply]
        exact hθ₂.1 _ _ _
    · exact hθ₂.1 _ _ _
  · dsimp only [compParams]; split_ifs
    · exact hθ₁.2 _ _
    · simpa using hB
    · exact hθ₂.2 _ _

private lemma hiddenSparsity_compParams_exact {L₁ L₂ : ℕ} {p₁ : Fin (L₁ + 2) → ℕ}
    {p₂ : Fin (L₂ + 2) → ℕ} (θ₁ : Params L₁ p₁) (θ₂ : Params L₂ p₂)
    (h : p₁ (Fin.last (L₁ + 1)) = p₂ 0) :
    hiddenSparsity (compParams θ₁ θ₂ h) =
      hiddenSparsity θ₁ +
        (if L₁ = 0 then 0 else matrixSparsity (θ₁.weights (Fin.last L₁))) +
        2 * matrixSparsity (θ₂.weights 0) + hiddenSparsity θ₂ := by
  rw [hiddenSparsity_def]
  let e : Fin L₁ ⊕ Fin 1 ⊕ Fin L₂ ≃ Fin (L₁ + 1 + L₂) :=
    (Equiv.sumAssoc (Fin L₁) (Fin 1) (Fin L₂)).symm.trans
      ((finSumFinEquiv.sumCongr (Equiv.refl _)).trans finSumFinEquiv)
  let g : Fin (L₁ + 1 + L₂) → ℕ := fun j ↦
    matrixSparsity ((compParams θ₁ θ₂ h).weights j.succ) +
      vecSparsity ((compParams θ₁ θ₂ h).shifts j)
  change (∑ j : Fin (L₁ + 1 + L₂), g j) = _
  rw [← Fintype.sum_equiv e (fun x ↦ g (e x)) g fun _ ↦ rfl,
    Fintype.sum_sum_type, Fintype.sum_sum_type, Fin.sum_univ_one]
  have he1 : ∀ j : Fin L₁, e (Sum.inl j) = ⟨j.val, by omega⟩ := fun j ↦ by ext; simp [e]
  have he2 : e (Sum.inr (Sum.inl 0)) = ⟨L₁, by omega⟩ := by ext; simp [e]
  have he3 : ∀ m : Fin L₂, e (Sum.inr (Sum.inr m)) = ⟨L₁ + 1 + m.val, by omega⟩ :=
    fun m ↦ by ext; simp [e]
  simp_rw [he1, he2, he3]
  have hmid : g ⟨L₁, by omega⟩ = 2 * matrixSparsity (θ₂.weights 0) := by
    have hv : (compParams θ₁ θ₂ h).shifts ⟨L₁, by omega⟩ = 0 := compParams_shifts_mid θ₁ θ₂ h
    change matrixSparsity ((compParams θ₁ θ₂ h).weights (Fin.succ ⟨L₁, by omega⟩)) +
      vecSparsity ((compParams θ₁ θ₂ h).shifts ⟨L₁, by omega⟩) = _
    rw [compParams_weights_bridge, hv, matrixSparsity_castMatrix, matrixSparsity_rowConcatMatrix,
      matrixSparsity_neg, matrixSparsity_castMatrix, vecSparsity_zero, add_zero]; ring
  have hright : (∑ m : Fin L₂, g ⟨L₁ + 1 + m.val, by omega⟩) = hiddenSparsity θ₂ := by
    rw [hiddenSparsity_def]; refine Finset.sum_congr rfl fun m _ ↦ ?_
    change matrixSparsity ((compParams θ₁ θ₂ h).weights (Fin.succ ⟨L₁ + 1 + m.val, by omega⟩)) +
      vecSparsity ((compParams θ₁ θ₂ h).shifts ⟨L₁ + 1 + m.val, by omega⟩) = _
    rw [compParams_weights_right θ₁ θ₂ h m.val m.isLt,
      compParams_shifts_right θ₁ θ₂ h m.val m.isLt,
      matrixSparsity_castMatrix, vecSparsity_castVec]
  have hleft : (∑ j : Fin L₁, g ⟨j.val, by omega⟩) =
      hiddenSparsity θ₁ + (if L₁ = 0 then 0 else matrixSparsity (θ₁.weights (Fin.last L₁))) := by
    cases L₁ with
    | zero => simp
    | succ L₁' =>
      rw [Fin.sum_univ_castSucc, hiddenSparsity_def, Fin.sum_univ_castSucc]
      have hbody : ∀ j : Fin L₁', g ⟨j.castSucc.val, by omega⟩ =
          matrixSparsity (θ₁.weights j.castSucc.succ) + vecSparsity (θ₁.shifts j.castSucc) :=
        fun j ↦ by
          change matrixSparsity ((compParams θ₁ θ₂ h).weights (Fin.succ ⟨j.val, by omega⟩)) +
            vecSparsity ((compParams θ₁ θ₂ h).shifts ⟨j.val, by omega⟩) = _
          rw [compParams_weights_lt θ₁ θ₂ h (Fin.succ ⟨j.val, by omega⟩) (by simp),
            compParams_shifts_lt θ₁ θ₂ h ⟨j.val, by omega⟩ (by simp),
            matrixSparsity_castMatrix, vecSparsity_castVec,
            matrixSparsity_weights_congr θ₁
              (Fin.ext (by simp) :
                (⟨(Fin.succ ⟨j.val, by omega⟩ : Fin (L₁' + 1 + 1 + L₂ + 1)).val, by simp⟩ :
                  Fin (L₁' + 2)) = j.castSucc.succ),
            vecSparsity_shifts_congr θ₁
              (Fin.ext (by simp) : (⟨j.val, by omega⟩ : Fin (L₁' + 1)) = j.castSucc)]
      have hlast : g ⟨(Fin.last L₁').val, by omega⟩ =
          2 * matrixSparsity (θ₁.weights (Fin.last (L₁' + 1))) +
            vecSparsity (θ₁.shifts (Fin.last L₁')) := by
        change matrixSparsity ((compParams θ₁ θ₂ h).weights ⟨L₁' + 1, by omega⟩) +
          vecSparsity ((compParams θ₁ θ₂ h).shifts ⟨L₁', by omega⟩) = _
        have hfl : (⟨L₁', by omega⟩ : Fin (L₁' + 1)) = Fin.last L₁' := Fin.ext (by simp)
        rw [compParams_weights_mid θ₁ θ₂ h,
          compParams_shifts_lt θ₁ θ₂ h ⟨L₁', by omega⟩ (by simp),
          matrixSparsity_castMatrix, matrixSparsity_stackMatrix, matrixSparsity_neg,
          matrixSparsity_castMatrix, vecSparsity_castVec,
          vecSparsity_shifts_congr θ₁ hfl]
        ring
      rw [Finset.sum_congr rfl (fun j _ ↦ hbody j), hlast]
      have hmw : matrixSparsity (θ₁.weights (Fin.last L₁').succ) =
          matrixSparsity (θ₁.weights (Fin.last (L₁' + 1))) :=
        matrixSparsity_weights_congr θ₁ rfl
      rw [ite_eq_right (Nat.succ_ne_zero L₁'), hmw]; omega
  rw [hleft, hmid, hright]; omega

/-- Hidden-layer sparsity bound for `compParams`:
`hiddenSparsity (compParams θ₁ θ₂ h) ≤ 2 * hiddenSparsity θ₁ + 2 * totalSparsity θ₂`. -/
theorem hiddenSparsity_compParams_le {L₁ L₂ : ℕ} {p₁ : Fin (L₁ + 2) → ℕ} {p₂ : Fin (L₂ + 2) → ℕ}
    (θ₁ : Params L₁ p₁) (θ₂ : Params L₂ p₂) (h : p₁ (Fin.last (L₁ + 1)) = p₂ 0) :
    hiddenSparsity (compParams θ₁ θ₂ h) ≤ 2 * hiddenSparsity θ₁ + 2 * totalSparsity θ₂ := by
  rw [hiddenSparsity_compParams_exact]
  have h1 : (if L₁ = 0 then 0 else matrixSparsity (θ₁.weights (Fin.last L₁))) ≤
      hiddenSparsity θ₁ := by
    cases L₁ with
    | zero => simp
    | succ L₁' =>
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, hiddenSparsity_def]
      have hfl : (Fin.last L₁').succ = Fin.last (L₁' + 1) := rfl
      rw [← hfl]
      exact (Nat.le_add_right _ _).trans
        (Finset.single_le_sum
          (f := fun j : Fin (L₁' + 1) ↦ matrixSparsity (θ₁.weights j.succ) +
            vecSparsity (θ₁.shifts j))
          (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ (Fin.last L₁')))
  rw [totalSparsity_def]; omega

/-- Total sparsity bound for `compParams`:
`totalSparsity (compParams θ₁ θ₂ h) ≤ 2 * totalSparsity θ₁ + 2 * totalSparsity θ₂`. -/
theorem totalSparsity_compParams_le {L₁ L₂ : ℕ} {p₁ : Fin (L₁ + 2) → ℕ} {p₂ : Fin (L₂ + 2) → ℕ}
    (θ₁ : Params L₁ p₁) (θ₂ : Params L₂ p₂) (h : p₁ (Fin.last (L₁ + 1)) = p₂ 0) :
    totalSparsity (compParams θ₁ θ₂ h) ≤ 2 * totalSparsity θ₁ + 2 * totalSparsity θ₂ := by
  rw [totalSparsity_def, hiddenSparsity_compParams_exact]
  cases L₁ with
  | zero =>
    have hw0 := compParams_weights_mid_zero θ₁ θ₂ h
    rw [hw0, matrixSparsity_castMatrix, matrixSparsity_stackMatrix, matrixSparsity_neg,
      matrixSparsity_castMatrix, ite_eq_left rfl,
      matrixSparsity_weights_congr θ₁ (show (Fin.last 0 : Fin 1) = 0 from rfl),
      totalSparsity_def, hiddenSparsity_zero, add_zero, totalSparsity_def]
    omega
  | succ L₁' =>
    have hw0 := compParams_weights_lt θ₁ θ₂ h 0 (by simp)
    rw [hw0, matrixSparsity_castMatrix,
      matrixSparsity_weights_congr θ₁
        (Fin.ext (by simp) : (⟨(0 : Fin (L₁' + 1 + 1 + L₂ + 1)).val, by simp⟩ : Fin (L₁' + 2)) =
          0)]
    have hlast : matrixSparsity (θ₁.weights (Fin.last (L₁' + 1))) ≤ hiddenSparsity θ₁ := by
      rw [hiddenSparsity_def]
      have hfl : (Fin.last L₁').succ = Fin.last (L₁' + 1) := rfl
      rw [← hfl]
      exact (Nat.le_add_right _ _).trans
        (Finset.single_le_sum
          (f := fun j : Fin (L₁' + 1) ↦ matrixSparsity (θ₁.weights j.succ) +
            vecSparsity (θ₁.shifts j))
          (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ (Fin.last L₁')))
    rw [totalSparsity_def, totalSparsity_def, ite_eq_right (Nat.succ_ne_zero L₁')]
    omega

/-- Architecture obtained by appending one ReLU identity layer at the output of `p`. -/
@[expose] def addLayerArch {L : ℕ} (p : Fin (L + 2) → ℕ) : Fin (L + 3) → ℕ :=
  compArch p ![p (Fin.last (L + 1)), p (Fin.last (L + 1))]

private theorem idArch_zero (m : ℕ) : m = ![m, m] 0 := rfl

private theorem idArch_last (m : ℕ) : ![m, m] (Fin.last 1) = m := rfl

/-- Append one ReLU identity layer `x = relu x - relu (-x)` at the output of `θ`, increasing depth
by `1` while preserving `eval` and `IsWeightBounded _ B` (`1 ≤ B`). -/
def addLayerParams {L : ℕ} {p : Fin (L + 2) → ℕ} (θ : Params L p) :
    Params (L + 1) (addLayerArch p) :=
  compParams θ
    (linearParams (1 : Matrix (Fin (p (Fin.last (L + 1)))) (Fin (p (Fin.last (L + 1)))) ℝ))
    (idArch_zero (p (Fin.last (L + 1))))

/-- Endpoint output dimension of `addLayerArch p` equals `p (Fin.last (L + 1))`. -/
theorem addLayerArch_last {L : ℕ} (p : Fin (L + 2) → ℕ) :
    addLayerArch p (Fin.last (L + 2)) = p (Fin.last (L + 1)) :=
  compArch_last p ![p (Fin.last (L + 1)), p (Fin.last (L + 1))]

/-- `eval (addLayerParams θ) z` coincides with `eval θ z` up to the endpoint cast. -/
theorem eval_addLayerParams {L : ℕ} {p : Fin (L + 2) → ℕ} (θ : Params L p) (z : Fin (p 0) → ℝ) :
    eval (addLayerParams θ) z = castVec (addLayerArch_last p).symm (eval θ z) := by
  let lin :=
    linearParams (1 : Matrix (Fin (p (Fin.last (L + 1)))) (Fin (p (Fin.last (L + 1)))) ℝ)
  have h := eval_compParams θ lin (idArch_zero (p (Fin.last (L + 1)))) z
  change eval (compParams θ lin (idArch_zero _)) z = _
  rw [h]; ext i
  have hlin : ∀ (w : Fin (![p (Fin.last (L + 1)), p (Fin.last (L + 1))] 0) → ℝ) k,
      eval lin w k =
        w (Fin.cast ((idArch_last (p (Fin.last (L + 1)))).trans
          (idArch_zero (p (Fin.last (L + 1))))) k) := fun w k ↦ by
    dsimp only [lin]
    rw [eval_zero, linearParams_weights_zero, castMatrix_mulVec, Matrix.one_mulVec,
      castVec_apply, castVec_apply]
    rfl
  rw [castVec_apply, hlin, castVec_apply]
  congr 1

/-- `addLayerParams θ` preserves `IsWeightBounded _ B` whenever `1 ≤ B`. -/
theorem isWeightBounded_addLayerParams {L : ℕ} {p : Fin (L + 2) → ℕ} {θ : Params L p} {B : ℝ}
    (hB : 1 ≤ B) (hθ : IsWeightBounded θ B) :
    IsWeightBounded (addLayerParams θ) B := by
  refine isWeightBounded_compParams (idArch_zero (p (Fin.last (L + 1))))
    (zero_le_one.trans hB) hθ ?_
  rw [isWeightBounded_linearParams_iff]; intro i k
  by_cases hik : i = k <;> simp [Matrix.one_apply, hik, hB, zero_le_one.trans hB]

/-- Hidden sparsity of `addLayerParams θ`:
`hiddenSparsity (addLayerParams θ) ≤ 2 * hiddenSparsity θ + 2 * p (Fin.last (L + 1))`. -/
theorem hiddenSparsity_addLayerParams_le {L : ℕ} {p : Fin (L + 2) → ℕ} (θ : Params L p) :
    hiddenSparsity (addLayerParams θ) ≤ 2 * hiddenSparsity θ + 2 * p (Fin.last (L + 1)) := by
  have h := hiddenSparsity_compParams_le θ
    (linearParams (1 : Matrix (Fin (p (Fin.last (L + 1)))) (Fin (p (Fin.last (L + 1)))) ℝ))
    (idArch_zero (p (Fin.last (L + 1))))
  rwa [totalSparsity_linearParams, matrixSparsity_one] at h

/-- Total sparsity bound for `addLayerParams θ`. -/
theorem totalSparsity_addLayerParams_le {L : ℕ} {p : Fin (L + 2) → ℕ} (θ : Params L p) :
    totalSparsity (addLayerParams θ) ≤ 2 * totalSparsity θ + 2 * p (Fin.last (L + 1)) := by
  have h := totalSparsity_compParams_le θ
    (linearParams (1 : Matrix (Fin (p (Fin.last (L + 1)))) (Fin (p (Fin.last (L + 1)))) ℝ))
    (idArch_zero (p (Fin.last (L + 1))))
  rwa [totalSparsity_linearParams, matrixSparsity_one] at h

/-- Architecture obtained by padding `p` with `k` ReLU identity layers at the output. -/
@[expose] def padArch {L : ℕ} (p : Fin (L + 2) → ℕ) : (k : ℕ) → Fin (L + k + 2) → ℕ
  | 0 => p
  | k + 1 => addLayerArch (padArch p k)

/-- Pad the depth of `θ : Params L p` by `k` identity layers at the output. -/
def padDepth {L : ℕ} {p : Fin (L + 2) → ℕ} (θ : Params L p) :
    (k : ℕ) → Params (L + k) (padArch p k)
  | 0 => θ
  | k + 1 => addLayerParams (padDepth θ k)

/-- Input width of `padArch p k` equals `p 0` definitionally. -/
theorem padArch_zero_idx {L : ℕ} (p : Fin (L + 2) → ℕ) (k : ℕ) : padArch p k 0 = p 0 := by
  induction k with
  | zero => rfl
  | succ k ih => exact ih

/-- Output width of `padArch p k` equals `p (Fin.last (L + 1))`. -/
theorem padArch_last {L : ℕ} (p : Fin (L + 2) → ℕ) (k : ℕ) :
    padArch p k (Fin.last (L + k + 1)) = p (Fin.last (L + 1)) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change addLayerArch (padArch p k) (Fin.last (L + k + 2)) = _
    rw [addLayerArch_last, ih]

/-- `padDepth θ k` computes the same function as `θ` (up to endpoint casts). -/
theorem eval_padDepth {L : ℕ} {p : Fin (L + 2) → ℕ} (θ : Params L p) (k : ℕ)
    (z : Fin (padArch p k 0) → ℝ) :
    eval (padDepth θ k) z =
      castVec (padArch_last p k).symm (eval θ (castVec (padArch_zero_idx p k) z)) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    let z' : Fin (addLayerArch (padArch p k) 0) → ℝ := z
    have h := eval_addLayerParams (padDepth θ k) z'
    change eval (addLayerParams (padDepth θ k)) z' = _
    have hih : eval (padDepth θ k) (z' : Fin (padArch p k 0) → ℝ) =
        castVec (padArch_last p k).symm (eval θ (castVec (padArch_zero_idx p k) z')) := ih z'
    rw [h, hih]; ext i
    simp only [castVec_apply]
    rfl

/-- `padDepth θ k` preserves `IsWeightBounded _ B` whenever `1 ≤ B`. -/
theorem isWeightBounded_padDepth {L : ℕ} {p : Fin (L + 2) → ℕ} {θ : Params L p} (k : ℕ)
    {B : ℝ} (hB : 1 ≤ B) (hθ : IsWeightBounded θ B) :
    IsWeightBounded (padDepth θ k) B := by
  induction k with
  | zero => exact hθ
  | succ _ ih => exact isWeightBounded_addLayerParams hB ih

private lemma matrixSparsity_last_addLayerParams {L : ℕ} {p : Fin (L + 2) → ℕ} (θ : Params L p) :
    matrixSparsity ((addLayerParams θ).weights (Fin.last (L + 1))) = 2 * p (Fin.last (L + 1)) := by
  let lin := linearParams (1 : Matrix (Fin (p (Fin.last (L + 1)))) (Fin (p (Fin.last (L + 1)))) ℝ)
  have hw := compParams_weights_bridge θ lin (idArch_zero (p (Fin.last (L + 1))))
  have hfl : (Fin.last (L + 1) : Fin (L + 1 + 0 + 1)) =
      Fin.succ (⟨L, by omega⟩ : Fin (L + 1 + 0)) := Fin.ext (by simp)
  change matrixSparsity ((compParams θ lin (idArch_zero _)).weights (Fin.last (L + 1))) = _
  rw [matrixSparsity_weights_congr (compParams θ lin (idArch_zero _)) hfl, hw,
    matrixSparsity_castMatrix, matrixSparsity_rowConcatMatrix, matrixSparsity_neg,
    matrixSparsity_castMatrix, linearParams_weights_zero, matrixSparsity_castMatrix,
    matrixSparsity_one]
  ring

private lemma matrixSparsity_zero_addLayerParams {L : ℕ} {p : Fin (L + 2) → ℕ} (θ : Params L p) :
    matrixSparsity ((addLayerParams θ).weights 0) =
      if L = 0 then 2 * matrixSparsity (θ.weights 0) else matrixSparsity (θ.weights 0) := by
  cases L with
  | zero =>
    let lin := linearParams (1 : Matrix (Fin (p (Fin.last 1))) (Fin (p (Fin.last 1))) ℝ)
    change matrixSparsity ((compParams θ lin (idArch_zero _)).weights 0) = _
    have hw := compParams_weights_mid_zero θ lin (idArch_zero (p (Fin.last 1)))
    rw [hw, matrixSparsity_castMatrix, matrixSparsity_stackMatrix, matrixSparsity_neg,
      matrixSparsity_castMatrix,
      matrixSparsity_weights_congr θ (show (Fin.last 0 : Fin 1) = 0 from rfl),
      ite_eq_left rfl]
    ring
  | succ L' =>
    let lin := linearParams
      (1 : Matrix (Fin (p (Fin.last (L' + 2)))) (Fin (p (Fin.last (L' + 2)))) ℝ)
    change matrixSparsity ((compParams θ lin (idArch_zero _)).weights 0) = _
    have hw := compParams_weights_lt θ lin (idArch_zero (p (Fin.last (L' + 2)))) 0 (by simp)
    rw [hw, matrixSparsity_castMatrix,
      matrixSparsity_weights_congr θ
        (Fin.ext (by simp) : (⟨(0 : Fin (L' + 1 + 1 + 0 + 1)).val, by simp⟩ : Fin (L' + 2)) = 0),
      ite_eq_right (Nat.succ_ne_zero L')]

/-- Additive hidden-sparsity bound for `padDepth θ k`:
`hiddenSparsity (padDepth θ k) ≤ 2 * hiddenSparsity θ + 4 * k * p (Fin.last (L + 1))`. -/
theorem hiddenSparsity_padDepth_le {L : ℕ} {p : Fin (L + 2) → ℕ} (θ : Params L p) (k : ℕ) :
    hiddenSparsity (padDepth θ k) ≤ 2 * hiddenSparsity θ + 4 * k * p (Fin.last (L + 1)) := by
  cases k with
  | zero => change hiddenSparsity θ ≤ 2 * hiddenSparsity θ + 4 * 0 * _; omega
  | succ k =>
    suffices h : ∀ m : ℕ, hiddenSparsity (padDepth θ (m + 1)) ≤
        2 * hiddenSparsity θ + (4 * m + 2) * p (Fin.last (L + 1)) by
      refine (h k).trans ?_; nlinarith
    intro m; induction m with
    | zero =>
      change hiddenSparsity (addLayerParams θ) ≤ _
      exact (hiddenSparsity_addLayerParams_le θ).trans (by omega)
    | succ m ih =>
      set ψ := padDepth θ (m + 1)
      let lin := linearParams
        (1 : Matrix (Fin (padArch p (m + 1) (Fin.last (L + (m + 1) + 1))))
          (Fin (padArch p (m + 1) (Fin.last (L + (m + 1) + 1)))) ℝ)
      have hstep : hiddenSparsity (addLayerParams ψ) =
          hiddenSparsity ψ + matrixSparsity (ψ.weights (Fin.last (L + m + 1))) +
            2 * padArch p (m + 1) (Fin.last (L + m + 2)) := by
        have he := hiddenSparsity_compParams_exact ψ lin (idArch_zero _)
        change hiddenSparsity (compParams ψ lin (idArch_zero _)) = _
        rw [he, hiddenSparsity_zero, add_zero]
        have hlin0 : matrixSparsity (lin.weights 0) =
            padArch p (m + 1) (Fin.last (L + (m + 1) + 1)) := by
          dsimp only [lin]
          rw [linearParams_weights_zero, matrixSparsity_castMatrix, matrixSparsity_one]
        rw [hlin0, ite_eq_right (by omega)]; rfl
      have hlast := matrixSparsity_last_addLayerParams (padDepth θ m)
      rw [padArch_last] at hlast
      change hiddenSparsity (addLayerParams ψ) ≤ _
      rw [hstep]
      have hlast' : matrixSparsity (ψ.weights (Fin.last (L + m + 1))) = 2 * p (Fin.last (L + 1)) :=
        hlast
      have hpad' : padArch p (m + 1) (Fin.last (L + m + 2)) = p (Fin.last (L + 1)) :=
        padArch_last p (m + 1)
      rw [hlast', hpad']; linarith

/-- Total sparsity bound for `padDepth θ k`:
`totalSparsity (padDepth θ k) ≤ 2 * totalSparsity θ + 4 * k * p (Fin.last (L + 1))`. -/
theorem totalSparsity_padDepth_le {L : ℕ} {p : Fin (L + 2) → ℕ} (θ : Params L p) (k : ℕ) :
    totalSparsity (padDepth θ k) ≤ 2 * totalSparsity θ + 4 * k * p (Fin.last (L + 1)) := by
  cases k with
  | zero => change totalSparsity θ ≤ 2 * totalSparsity θ + 4 * 0 * _; omega
  | succ k =>
    have h0 : matrixSparsity ((padDepth θ (k + 1)).weights 0) ≤
        2 * matrixSparsity (θ.weights 0) := by
      induction k with
      | zero =>
        change matrixSparsity ((addLayerParams θ).weights 0) ≤ _
        rw [matrixSparsity_zero_addLayerParams]
        split_ifs <;> omega
      | succ k ihk =>
        change matrixSparsity ((addLayerParams (padDepth θ (k + 1))).weights 0) ≤ _
        rw [matrixSparsity_zero_addLayerParams, ite_eq_right (by omega)]
        exact ihk
    have hhid := hiddenSparsity_padDepth_le θ (k + 1)
    rw [totalSparsity_def, totalSparsity_def] at *; omega

end CompositionAndDepth

end ReluNetwork
