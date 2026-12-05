module

public import PaperLib.Analysis.Approximation.ReluNetwork.HolderSpace
public import PaperLib.Analysis.Approximation.ReluNetwork.Multiplication

/-!
# Deep ReLU Neural Networks: Doubling, Affine Scaling, Clipping, and Partitions of Unity

Constructs `1`-weight-bounded (`IsWeightBounded _ 1`) ReLU networks on `[0, 1]^d` (standard Lean
axioms): power-of-`2` doubling (`scaleByTwoPowParams`), affine scaling and interval clipping
(`affine1DParams`, `clipIccParams`), univariate grid hats (`hatFun`, `hatGridParams`),
multivariate tensor-product partitions of unity (`pouExact`, `activePouSet`, `pouBranchParams`),
and non-vacuity witnesses (`exists_hatGridParams_witness`, `exists_pouBranchParams_witness`).
-/

public section

noncomputable section

namespace ReluNetwork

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
  have h1 := eval_succ (depthOneParams W₀ v W₁) z'; rw [eval_zero, initParams_weights] at h1
  exact h1.trans rfl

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

private lemma vecSparsity_le_card {n : ℕ} {v : Fin n → ℝ} {S : Finset (Fin n)}
    (h : ∀ k, v k ≠ 0 → k ∈ S) : vecSparsity v ≤ S.card :=
  (Set.ncard_le_ncard fun k hk ↦ Finset.mem_coe.mpr (h k hk)).trans_eq (Set.ncard_coe_finset S)

private lemma compArch_le_of_le {L₁ L₂ B : ℕ} {p₁ : Fin (L₁ + 2) → ℕ} {p₂ : Fin (L₂ + 2) → ℕ}
    (h1 : ∀ j, p₁ j ≤ B) (hmid : p₂ 0 + p₂ 0 ≤ B) (h2 : ∀ j, p₂ j ≤ B)
    (j : Fin (L₁ + 1 + L₂ + 2)) : compArch p₁ p₂ j ≤ B := by
  obtain ⟨v, hv⟩ := j; rcases lt_trichotomy v (L₁ + 1) with hlt | heq | hgt
  · rw [show (⟨v, hv⟩ : Fin _) = ⟨v, by omega⟩ from rfl, compArch_lt _ _ (by omega)]; exact h1 _
  · rw [show (⟨v, hv⟩ : Fin _) = ⟨L₁ + 1, by omega⟩ from Fin.ext heq, compArch_mid]; exact hmid
  · rw [show (⟨v, hv⟩ : Fin _) = ⟨L₁ + 1 + (v - (L₁ + 1)), by omega⟩ from
      Fin.ext (by simp; omega), compArch_right _ _ (by omega) (by omega)]; exact h2 _

/-! ### 1. Power-of-2 Doubling Network -/
section Doubling

/-- Architecture profile for the depth-`k`, width-`(≤ 4r)` power-of-`2` doubling network. -/
@[expose] def scaleByTwoPowArch (r k : ℕ) (j : Fin (k + 2)) : ℕ :=
  if j.val = 0 then r else if j.val = k + 1 then r else 4 * r

/-- Input width of `scaleByTwoPowArch r k` equals `r`. -/
@[simp, grind =] theorem scaleByTwoPowArch_zero (r k : ℕ) : scaleByTwoPowArch r k 0 = r := rfl

/-- Output width of `scaleByTwoPowArch r k` equals `r`. -/
@[simp, grind =] theorem scaleByTwoPowArch_last (r k : ℕ) :
    scaleByTwoPowArch r k (Fin.last (k + 1)) = r := by
  simp only [scaleByTwoPowArch, Fin.val_last]; split_ifs <;> rfl

/-- Every layer width of `scaleByTwoPowArch r k` is at most `4 * r`. -/
theorem scaleByTwoPowArch_le (r k : ℕ) (j : Fin (k + 2)) : scaleByTwoPowArch r k j ≤ 4 * r := by
  dsimp only [scaleByTwoPowArch]; split_ifs <;> omega

private lemma scaleByTwoPowArch_eq_r {r k : ℕ} {j : Fin (k + 2)}
    (hj : j.val = 0 ∨ j.val = k + 1) : r = scaleByTwoPowArch r k j := by
  rcases hj with h | h <;> dsimp only [scaleByTwoPowArch] <;> split_ifs <;> omega

private lemma scaleByTwoPowArch_eq_4r {r k : ℕ} {j : Fin (k + 2)}
    (hj0 : j.val ≠ 0) (hjl : j.val ≠ k + 1) : 4 * r = scaleByTwoPowArch r k j := by
  dsimp only [scaleByTwoPowArch]; split_ifs <;> omega

private def halfSign (r i : ℕ) : ℝ := if i < 2 * r then 1 else -1

private lemma abs_halfSign_le_one (r i : ℕ) : |halfSign r i| ≤ 1 := by
  dsimp only [halfSign]; split_ifs <;> norm_num

private lemma finProd4_mod (r : ℕ) (q : Fin 4) (m : Fin r) :
    (finProdFinEquiv (q, m)).val % r = m.val := by
  change (m.val + r * q.val) % r = m.val; rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt m.isLt]

private lemma finProd4_lt (r : ℕ) (q : Fin 4) (m : Fin r) :
    (finProdFinEquiv (q, m)).val < 2 * r ↔ q.val < 2 := by
  change m.val + r * q.val < 2 * r ↔ q.val < 2; have := m.isLt
  constructor <;> intro h <;> nlinarith

private def splitVec (r : ℕ) (t : Fin r → ℝ) : Fin (4 * r) → ℝ := fun i ↦ halfSign r i.val *
  t ⟨i.val % r, Nat.mod_lt i.val (Nat.pos_of_ne_zero fun h ↦ by subst h; exact i.elim0)⟩

private def dblOutMat (r : ℕ) : Matrix (Fin r) (Fin (4 * r)) ℝ :=
  Matrix.of fun i k ↦ if k.val % r = i.val then halfSign r k.val else 0

private def dblMidMat (r : ℕ) : Matrix (Fin (4 * r)) (Fin (4 * r)) ℝ :=
  Matrix.of fun i k ↦ if k.val % r = i.val % r then halfSign r i.val * halfSign r k.val else 0

private lemma dblSplitMat_mulVec (r : ℕ) (t : Fin r → ℝ) :
    (dblOutMat r).transpose.mulVec t = splitVec r t := by
  ext i; have hr : 0 < r := Nat.pos_of_ne_zero fun h ↦ by subst h; exact i.elim0
  rw [Matrix.mulVec_apply_eq_sum, Finset.sum_eq_single ⟨i.val % r, Nat.mod_lt i.val hr⟩
    (fun k _ hk ↦ by simp [dblOutMat, show i.val % r ≠ k.val from fun h ↦ hk (Fin.ext h.symm)])
    (by simp)]; simp [dblOutMat, splitVec]

private lemma dblOutMat_mulVec_split (r : ℕ) (t : Fin r → ℝ) :
    (dblOutMat r).mulVec (reluVec 0 (splitVec r t)) = (2 : ℝ) • t := by
  ext i; rw [Matrix.mulVec_apply_eq_sum, ← Fintype.sum_equiv (finProdFinEquiv (m := 4) (n := r))
    (fun p ↦ dblOutMat r i (finProdFinEquiv p) * reluVec 0 (splitVec r t) (finProdFinEquiv p)) _
    (fun _ ↦ rfl), Fintype.sum_prod_type]
  have hsum (q : Fin 4) : ∑ m : Fin r, dblOutMat r i (finProdFinEquiv (q, m)) *
      reluVec 0 (splitVec r t) (finProdFinEquiv (q, m)) = (if q.val < 2 then (1 : ℝ) else -1) *
      Real.relu ((if q.val < 2 then 1 else -1) * t i) := by
    rw [Finset.sum_eq_single i (fun m _ hm ↦ by
      rw [dblOutMat, Matrix.of_apply, ite_eq_right_iff.mpr fun h ↦
        absurd (Fin.ext ((finProd4_mod r q m).symm.trans h)) hm, zero_mul]) (by simp)]
    simp only [dblOutMat, Matrix.of_apply, halfSign, finProd4_mod, finProd4_lt, ↓reduceIte,
      reluVec_apply, Pi.zero_apply, sub_zero, splitVec]
  simp_rw [hsum, Fin.sum_univ_four, Fin.val_zero, Fin.val_one, Fin.val_two,
    show (3 : Fin 4).val = 3 from rfl]; have := Real.relu_sub_relu_neg (t i); norm_num; linarith

private lemma dblMidMat_mulVec_split (r : ℕ) (t : Fin r → ℝ) :
    (dblMidMat r).mulVec (reluVec 0 (splitVec r t)) = splitVec r ((2 : ℝ) • t) := by
  ext i; have hr : 0 < r := Nat.pos_of_ne_zero fun h ↦ by subst h; exact i.elim0
  let m : Fin r := ⟨i.val % r, Nat.mod_lt i.val hr⟩
  have hrow : (dblMidMat r).mulVec (reluVec 0 (splitVec r t)) i =
      halfSign r i.val * (dblOutMat r).mulVec (reluVec 0 (splitVec r t)) m := by
    rw [Matrix.mulVec_apply_eq_sum, Matrix.mulVec_apply_eq_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by simp [dblMidMat, dblOutMat, m]; split_ifs <;> ring
  rw [hrow, dblOutMat_mulVec_split, splitVec, Pi.smul_apply, smul_eq_mul]

private lemma vecSparsity_dblOutMat_row_le (r : ℕ) (i : Fin r) :
    vecSparsity (dblOutMat r i) ≤ 4 := by
  refine (vecSparsity_le_card (S := Finset.univ.image fun q : Fin 4 ↦
    finProdFinEquiv (q, i)) fun k hk ↦ ?_).trans (Finset.card_image_le.trans (by simp))
  simp only [dblOutMat, Matrix.of_apply, ne_eq, ite_eq_right_iff, not_forall] at hk
  let p := (finProdFinEquiv (m := 4) (n := r)).symm k
  have hp : finProdFinEquiv p = k := (finProdFinEquiv (m := 4) (n := r)).apply_symm_apply k
  have hm : p.2 = i := Fin.ext ((finProd4_mod r p.1 p.2).symm.trans (by rw [hp, hk.1]))
  exact Finset.mem_image.mpr ⟨p.1, Finset.mem_univ _, by rw [← hm]; exact hp⟩

private lemma matrixSparsity_dblMidMat_le (r : ℕ) : matrixSparsity (dblMidMat r) ≤ 16 * r := by
  rw [matrixSparsity_eq_sum_rows]
  refine (Finset.sum_le_sum (g := fun _ ↦ 4) fun i _ ↦ ?_).trans_eq (by simp; ring)
  have hr : 0 < r := Nat.pos_of_ne_zero fun h ↦ by subst h; exact i.elim0
  let m : Fin r := ⟨i.val % r, Nat.mod_lt i.val hr⟩
  refine (Set.ncard_le_ncard (t := {k : Fin (4 * r) | dblOutMat r m k ≠ 0}) fun k hk ↦ ?_).trans
    (vecSparsity_dblOutMat_row_le r m)
  simp only [Set.mem_ofPred_eq, dblMidMat, dblOutMat, Matrix.of_apply, ne_eq, m] at hk ⊢
  intro h0; exact hk (by split_ifs at h0 ⊢ <;> simp_all)

/-- Depth-`k`, width-`(≤ 4r)`, `1`-weight-bounded ReLU network realizing `z ↦ (2 : ℝ)^k • z`
on `Fin r → ℝ` using only `{-1, 0, 1}` weights and zero shifts. -/
def scaleByTwoPowParams (r : ℕ) : (k : ℕ) → Params k (scaleByTwoPowArch r k)
  | 0 => castArch (linearParams (1 : Matrix (Fin r) (Fin r) ℝ)) fun j ↦ by
      fin_cases j <;> simp [scaleByTwoPowArch]
  | k' + 1 =>
    { weights j :=
        if hj0 : j.val = 0 then castMatrix (scaleByTwoPowArch_eq_4r (by simp [hj0]) (by simp [hj0]))
          (scaleByTwoPowArch_eq_r (Or.inl (by simp [hj0]))) (dblOutMat r).transpose
        else if hjl : j.val = k' + 1 then castMatrix (scaleByTwoPowArch_eq_r
          (Or.inr (by simp [hjl]))) (scaleByTwoPowArch_eq_4r (by simp [hjl]) (by simp [hjl]))
          (dblOutMat r)
        else castMatrix (scaleByTwoPowArch_eq_4r (by simp) (by simp only [Fin.val_succ]; omega))
          (scaleByTwoPowArch_eq_4r (by simp [hj0]) (by simp only [Fin.val_castSucc]; omega))
          (dblMidMat r)
      shifts _ := 0 }

private lemma reluVec_zero_castVec {m n : ℕ} (h : m = n) (v : Fin m → ℝ) :
    reluVec (0 : Fin n → ℝ) (castVec h v) = castVec h (reluVec 0 v) := by
  ext i; simp [castVec_apply, reluVec_apply]

private lemma layerEval_scaleByTwoPowParams_inv {r k' : ℕ} (z : Fin r → ℝ) :
    ∀ t (_ht : t ≤ k'), layerEval (scaleByTwoPowParams r (k' + 1)) ⟨t, by omega⟩ z =
      castVec (scaleByTwoPowArch_eq_4r (j := (⟨t, by omega⟩ : Fin (k' + 2)).succ)
        (by simp) (by simp; omega)) (splitVec r (((2 : ℝ) ^ t) • z)) := by
  let z' : Fin (scaleByTwoPowArch r (k' + 1) 0) → ℝ := z
  change ∀ t (_ht : t ≤ k'), layerEval (scaleByTwoPowParams r (k' + 1)) ⟨t, by omega⟩ z' = _
  intro t; induction t with
  | zero =>
    intro _; change layerEval (scaleByTwoPowParams r (k' + 1)) 0 z' = _; rw [layerEval_zero]
    let z0 : Fin (scaleByTwoPowArch r (k' + 1) (0 : Fin (k' + 2)).castSucc) → ℝ := z
    change ((scaleByTwoPowParams r (k' + 1)).weights 0).mulVec z0 = _
    dsimp only [scaleByTwoPowParams]; rw [dite_eq_left (by simp), castMatrix_mulVec,
      dblSplitMat_mulVec]; ext i; simp [z0]
  | succ t ih =>
    intro ht; let j : Fin (k' + 1) := ⟨t, by omega⟩
    rw [layerEval_congr_idx _ (Fin.ext rfl : (⟨t + 1, by omega⟩ : Fin (k' + 2)) = j.succ) z',
      layerEval_succ]; change _ = _
    rw [show layerEval (scaleByTwoPowParams r (k' + 1)) j.castSucc z' =
      layerEval (scaleByTwoPowParams r (k' + 1)) ⟨t, by omega⟩ z' from rfl, ih (by omega)]
    dsimp only [scaleByTwoPowParams]; rw [dite_eq_right (by simp [j]),
      dite_eq_right (by simp [j]; omega), reluVec_zero_castVec, castMatrix_mulVec_castVec,
      dblMidMat_mulVec_split]; ext i; simp only [castVec_apply, smul_smul, pow_succ']; rfl

/-- Exact realization formula for `scaleByTwoPowParams r k`. -/
theorem eval_scaleByTwoPowParams (r k : ℕ) (z : Fin r → ℝ) :
    eval (scaleByTwoPowParams r k) z =
      castVec (scaleByTwoPowArch_last r k).symm (((2 : ℝ) ^ k) • z) := by
  cases k with
  | zero =>
    let z' : Fin (scaleByTwoPowArch r 0 0) → ℝ := z; change eval (scaleByTwoPowParams r 0) z' = _
    rw [scaleByTwoPowParams, eval_castArch]
    have hl (v : Fin (![r, r] 0) → ℝ) : eval (linearParams (1 : Matrix (Fin r) (Fin r) ℝ)) v =
        (1 : Matrix (Fin r) (Fin r) ℝ).mulVec v := eval_linearParams _ v
    have hm (v : Fin (![r, r] 0) → ℝ) :
        (1 : Matrix (Fin r) (Fin r) ℝ).mulVec v = v := Matrix.one_mulVec v
    rw [hl _, hm _]; ext i; simp [castVec_apply]; rfl
  | succ k' =>
    let z' : Fin (scaleByTwoPowArch r (k' + 1) 0) → ℝ := z
    have hprev := (layerEval_congr_idx (scaleByTwoPowParams r (k' + 1))
      (Fin.ext (by simp) : (Fin.last k' : Fin (k' + 1)).castSucc = ⟨k', by omega⟩) z').trans
      (layerEval_scaleByTwoPowParams_inv z k' le_rfl)
    change eval (scaleByTwoPowParams r (k' + 1)) z' = _
    rw [eval_def, layerEval_congr_idx _ (Fin.ext rfl : Fin.last (k' + 1) = (Fin.last k').succ) z',
      layerEval_succ, hprev]; dsimp only [scaleByTwoPowParams]
    rw [dite_eq_right (by simp), dite_eq_left (by simp), reluVec_zero_castVec,
      castMatrix_mulVec_castVec, dblOutMat_mulVec_split]
    ext i; simp only [castVec_apply, Fin.cast_cast, Pi.smul_apply, smul_eq_mul, pow_succ']; ring

/-- `scaleByTwoPowParams r k` is `1`-weight-bounded for all `r, k : ℕ`. -/
theorem isWeightBounded_scaleByTwoPowParams (r : ℕ) :
    ∀ k : ℕ, IsWeightBounded (scaleByTwoPowParams r k) 1
  | 0 => (isWeightBounded_castArch _ _ 1).mpr ((isWeightBounded_linearParams_iff _ 1).mpr
      fun i k ↦ by rw [Matrix.one_apply]; split_ifs <;> norm_num)
  | k' + 1 => ⟨fun j i l ↦ by
      dsimp only [scaleByTwoPowParams]; split_ifs <;> rw [castMatrix_apply] <;>
        dsimp only [Matrix.transpose_apply, dblOutMat, dblMidMat, Matrix.of_apply] <;> split_ifs
      all_goals first
        | exact abs_halfSign_le_one r _
        | (rw [abs_mul]; exact (mul_le_mul (abs_halfSign_le_one r _) (abs_halfSign_le_one r _)
            (abs_nonneg _) zero_le_one).trans_eq (one_mul 1))
        | norm_num,
      fun _ _ ↦ by simp [scaleByTwoPowParams]⟩

/-- Linear-in-`k` hidden sparsity bound: `hiddenSparsity (scaleByTwoPowParams r k) ≤ 16 * r * k`. -/
theorem hiddenSparsity_scaleByTwoPowParams_le (r : ℕ) :
    ∀ k : ℕ, hiddenSparsity (scaleByTwoPowParams r k) ≤ 16 * r * k
  | 0 => by simp
  | k' + 1 => by
    rw [hiddenSparsity_def]
    refine (Finset.sum_le_sum (g := fun _ ↦ 16 * r) fun j _ ↦ ?_).trans_eq (by simp [mul_comm])
    have hsv : vecSparsity ((scaleByTwoPowParams r (k' + 1)).shifts j) = 0 := by
      simp [scaleByTwoPowParams]
    have hsw : matrixSparsity ((scaleByTwoPowParams r (k' + 1)).weights j.succ) ≤ 16 * r := by
      dsimp only [scaleByTwoPowParams]; rw [dite_eq_right (by simp)]; split_ifs <;>
        rw [matrixSparsity_castMatrix]
      · rw [matrixSparsity_eq_sum_rows]
        exact (Finset.sum_le_sum fun i _ ↦ vecSparsity_dblOutMat_row_le r i).trans (by simp; omega)
      · exact matrixSparsity_dblMidMat_le r
    omega

/-- Total sparsity bound: `totalSparsity (scaleByTwoPowParams r k) ≤ 16 * r * k + 4 * r`. -/
theorem totalSparsity_scaleByTwoPowParams_le (r : ℕ) :
    ∀ k : ℕ, totalSparsity (scaleByTwoPowParams r k) ≤ 16 * r * k + 4 * r
  | 0 => by rw [scaleByTwoPowParams, totalSparsity_castArch, totalSparsity_linearParams,
      matrixSparsity_one]; omega
  | k' + 1 => by
    rw [totalSparsity_def]
    have hw0 : matrixSparsity ((scaleByTwoPowParams r (k' + 1)).weights 0) ≤ 4 * r := by
      dsimp only [scaleByTwoPowParams]; rw [dite_eq_left (by simp), matrixSparsity_castMatrix,
        matrixSparsity_eq_sum_rows]
      refine (Finset.sum_le_sum (g := fun _ ↦ 1) fun i _ ↦ ?_).trans_eq (by simp)
      have hr : 0 < r := Nat.pos_of_ne_zero fun h ↦ by subst h; exact i.elim0
      refine (vecSparsity_le_card (S := {⟨i.val % r, Nat.mod_lt i.val hr⟩}) fun k hk ↦
        Finset.mem_singleton.mpr (Fin.ext ?_)).trans (by simp)
      simp only [Matrix.transpose_apply, dblOutMat, Matrix.of_apply, ne_eq, ite_eq_right_iff,
        not_forall] at hk; exact hk.1.symm
    have hh := hiddenSparsity_scaleByTwoPowParams_le r (k' + 1); omega

end Doubling

/-! ### 2. Bounded-Weight Affine Scaling and Box Clipping -/
section AffineAndClip

private lemma affineScalePow_bound (c b : ℝ) :
    let k := Nat.clog 2 (Nat.ceil (max |c| |b|) + 1); |c| ≤ (2 : ℝ) ^ k ∧ |b| ≤ (2 : ℝ) ^ k := by
  intro k; have h : max |c| |b| ≤ (2 : ℝ) ^ k := (show max |c| |b| ≤
    ((Nat.ceil (max |c| |b|) + 1 : ℕ) : ℝ) by push_cast; linarith [Nat.le_ceil (max |c| |b|)]).trans
      (by exact_mod_cast Nat.le_pow_clog (by decide) (Nat.ceil (max |c| |b|) + 1))
  exact ⟨(le_max_left _ _).trans h, (le_max_right _ _).trans h⟩

private lemma abs_mul_inv_two_pow_le_one {x : ℝ} {k : ℕ} (hx : |x| ≤ (2 : ℝ) ^ k) :
    |x * ((2 : ℝ) ^ k)⁻¹| ≤ 1 := by
  have h2 : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  rw [abs_mul, abs_inv, abs_of_pos h2]; exact (div_le_one h2).mpr hx

private def scalar131 (w₀ v w₁ : Fin 3 → ℝ) : Params 1 ![1, 3, 1] :=
  depthOneParams (Matrix.of fun i (_ : Fin 1) ↦ w₀ i) v (Matrix.of fun (_ : Fin 1) i ↦ w₁ i)

private lemma eval_scalar131 (w₀ v w₁ : Fin 3 → ℝ) (z : Fin 1 → ℝ) :
    eval (scalar131 w₀ v w₁) z = fun _ ↦ ∑ i : Fin 3, w₁ i * Real.relu (w₀ i * z 0 - v i) := by
  rw [scalar131, eval_depthOneParams]; ext _; simp [Matrix.mulVec_apply_eq_sum]

private lemma isWeightBounded_scalar131 {w₀ v w₁ : Fin 3 → ℝ}
    (h0 : ∀ i, |w₀ i| ≤ 1) (hv : ∀ i, |v i| ≤ 1) (h1 : ∀ i, |w₁ i| ≤ 1) :
    IsWeightBounded (scalar131 w₀ v w₁) 1 :=
  isWeightBounded_depthOneParams (fun i _ ↦ h0 i) hv (fun _ i ↦ h1 i)

private abbrev scaled131Arch (k : ℕ) := compArch ![1, 3, 1] (scaleByTwoPowArch 1 k)

private lemma scaled131Arch_le (k : ℕ) (j : Fin (1 + 1 + k + 2)) : scaled131Arch k j ≤ 4 :=
  compArch_le_of_le (fun t ↦ by fin_cases t <;> decide) (by simp) (scaleByTwoPowArch_le 1 k) j

private def scaled131Params (θ : Params 1 ![1, 3, 1]) (k : ℕ) :
    Params (1 + 1 + k) (scaled131Arch k) := compParams θ (scaleByTwoPowParams 1 k) rfl

private lemma eval_scaled131Params_eq (θ : Params 1 ![1, 3, 1]) (k : ℕ) (f : ℝ → ℝ)
    (hf : ∀ v : Fin 1 → ℝ, eval θ v = fun _ ↦ f (v 0) * ((2 : ℝ) ^ k)⁻¹)
    (z : Fin (scaled131Arch k 0) → ℝ) (i : Fin (scaled131Arch k (Fin.last (1 + 1 + k + 1)))) :
    eval (scaled131Params θ k) z i =
      f (z (Fin.cast (show (1 : ℕ) = scaled131Arch k 0 from rfl).symm (0 : Fin 1))) := by
  let z' : Fin (![1, 3, 1] 0) → ℝ := z
  let hbr : ![1, 3, 1] (Fin.last (1 + 1)) = scaleByTwoPowArch 1 k 0 := rfl
  have hc := congrFun (eval_compParams θ (scaleByTwoPowParams 1 k) hbr z') i
  change eval (scaled131Params θ k) z i = _ at hc
  have hs (v : Fin (scaleByTwoPowArch 1 k 0) → ℝ)
      (j : Fin (scaleByTwoPowArch 1 k (Fin.last (k + 1)))) : eval (scaleByTwoPowParams 1 k) v j =
        (2 : ℝ) ^ k * v (Fin.cast ((scaleByTwoPowArch_last 1 k).trans
          (scaleByTwoPowArch_zero 1 k).symm) j) :=
    (congrFun (eval_scaleByTwoPowParams 1 k v) j).trans (by rw [castVec_apply]; rfl)
  have hb (v : Fin (![1, 3, 1] 0) → ℝ) : eval θ v = fun _ ↦
      f (v (Fin.cast (show 1 = ![1, 3, 1] 0 from rfl).symm (0 : Fin 1))) * ((2 : ℝ) ^ k)⁻¹ := hf v
  rw [hc, castVec_apply, hs _, castVec_apply hbr, hb z']
  have h2 : (2 : ℝ) ^ k ≠ 0 := by positivity
  rw [show z' (Fin.cast (show 1 = ![1, 3, 1] 0 from rfl).symm (0 : Fin 1)) =
    z (Fin.cast (show (1 : ℕ) = scaled131Arch k 0 from rfl).symm (0 : Fin 1)) from
    congrArg z (Fin.ext rfl)]; field_simp [h2]

private lemma totalSparsity_scaled131Params_le (θ : Params 1 ![1, 3, 1])
    (hθ : totalSparsity θ ≤ 9) (k : ℕ) : totalSparsity (scaled131Params θ k) ≤ 32 * (k + 1) := by
  have hc := totalSparsity_compParams_le θ (scaleByTwoPowParams 1 k) rfl
  have h2 := totalSparsity_scaleByTwoPowParams_le 1 k
  change totalSparsity (scaled131Params θ k) ≤ _ at hc; omega

private lemma hiddenSparsity_scaled131Params_le (θ : Params 1 ![1, 3, 1])
    (hθ : totalSparsity θ ≤ 9) (k : ℕ) : hiddenSparsity (scaled131Params θ k) ≤ 32 * (k + 1) :=
  (hiddenSparsity_le_totalSparsity _).trans (totalSparsity_scaled131Params_le θ hθ k)

/-- Shared depth `1 + 1 + Nat.clog 2 (Nat.ceil (max |a| |b|) + 1)` of `affine1DParams` and
`clipIccParams`. -/
@[expose] def affineClipDepth (a b : ℝ) : ℕ := 1 + 1 + Nat.clog 2 (Nat.ceil (max |a| |b|) + 1)

/-- Closed-form formula `affineClipDepth a b = Nat.clog 2 (Nat.ceil (max |a| |b|) + 1) + 2`. -/
theorem affineClipDepth_eq (a b : ℝ) :
    affineClipDepth a b = Nat.clog 2 (Nat.ceil (max |a| |b|) + 1) + 2 := by
  rw [affineClipDepth]; omega

/-- Shared architecture profile for `affine1DParams` and `clipIccParams` with widths `≤ 4`. -/
@[expose] def affineClipArch (a b : ℝ) : Fin (affineClipDepth a b + 2) → ℕ :=
  compArch ![1, 3, 1] (scaleByTwoPowArch 1 (Nat.clog 2 (Nat.ceil (max |a| |b|) + 1)))

/-- Input width of `affineClipArch a b` equals `1`. -/
@[simp, grind =] theorem affineClipArch_zero (a b : ℝ) : affineClipArch a b 0 = 1 := rfl

/-- Output width of `affineClipArch a b` equals `1`. -/
@[simp, grind =] theorem affineClipArch_last (a b : ℝ) :
    affineClipArch a b (Fin.last (affineClipDepth a b + 1)) = 1 :=
  (compArch_last _ _).trans (scaleByTwoPowArch_last 1 _)

/-- Every layer width of `affineClipArch a b` is at most `4`. -/
theorem affineClipArch_le (a b : ℝ) (j : Fin (affineClipDepth a b + 2)) :
    affineClipArch a b j ≤ 4 := scaled131Arch_le _ j

private def affine1DBase (k : ℕ) (c b : ℝ) : Params 1 ![1, 3, 1] :=
  let s := ((2 : ℝ) ^ k)⁻¹; scalar131 ![1, -1, 0] ![0, 0, -1] ![c * s, -(c * s), b * s]

private lemma eval_affine1DBase (k : ℕ) (c b : ℝ) (z : Fin 1 → ℝ) :
    eval (affine1DBase k c b) z = fun _ ↦ (c * z 0 + b) * ((2 : ℝ) ^ k)⁻¹ := by
  rw [affine1DBase, eval_scalar131]; ext _; rw [Fin.sum_univ_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, one_mul, neg_one_mul,
    zero_mul, sub_zero, zero_sub, neg_neg, Real.relu_of_nonneg zero_le_one, mul_one]
  linear_combination (c * ((2 : ℝ) ^ k)⁻¹) * Real.relu_sub_relu_neg (z 0)

private lemma isWeightBounded_affine1DBase {k : ℕ} {c b : ℝ} (hc : |c| ≤ (2 : ℝ) ^ k)
    (hb : |b| ≤ (2 : ℝ) ^ k) : IsWeightBounded (affine1DBase k c b) 1 :=
  isWeightBounded_scalar131 (fun i ↦ by fin_cases i <;> norm_num)
    (fun i ↦ by fin_cases i <;> norm_num)    (fun i ↦ by
      fin_cases i
      · exact abs_mul_inv_two_pow_le_one hc
      · change |-(c * ((2 : ℝ) ^ k)⁻¹)| ≤ 1; rw [abs_neg]; exact abs_mul_inv_two_pow_le_one hc
      · exact abs_mul_inv_two_pow_le_one hb)

/-- `1`-weight-bounded ReLU network realizing `z ↦ fun _ ↦ c * z 0 + b`. -/
def affine1DParams (c b : ℝ) : Params (affineClipDepth c b) (affineClipArch c b) :=
  let k := Nat.clog 2 (Nat.ceil (max |c| |b|) + 1); scaled131Params (affine1DBase k c b) k

/-- Exact evaluation formula for `affine1DParams c b`. -/
theorem eval_affine1DParams (c b : ℝ) (z : Fin (affineClipArch c b 0) → ℝ)
    (i : Fin (affineClipArch c b (Fin.last (affineClipDepth c b + 1)))) :
    eval (affine1DParams c b) z i = c * z (Fin.cast (affineClipArch_zero c b).symm 0) + b := by
  rw [affine1DParams]; exact eval_scaled131Params_eq _ _ (fun x ↦ c * x + b)
    (eval_affine1DBase _ c b) z i

/-- `affine1DParams c b` is `1`-weight-bounded for all `c, b : ℝ`. -/
theorem isWeightBounded_affine1DParams (c b : ℝ) : IsWeightBounded (affine1DParams c b) 1 :=
  isWeightBounded_compParams _ zero_le_one
    (isWeightBounded_affine1DBase (affineScalePow_bound c b).1 (affineScalePow_bound c b).2)
    (isWeightBounded_scaleByTwoPowParams 1 _)

/-- Hidden sparsity bound for `affine1DParams c b`. -/
theorem hiddenSparsity_affine1DParams_le (c b : ℝ) :
    hiddenSparsity (affine1DParams c b) ≤ 32 * (Nat.clog 2 (Nat.ceil (max |c| |b|) + 1) + 1) :=
  hiddenSparsity_scaled131Params_le _ ((totalSparsity_depthOneParams_le _ _ _).trans (by decide)) _

private def clipIccBase (k : ℕ) (a b : ℝ) : Params 1 ![1, 3, 1] :=
  let s := ((2 : ℝ) ^ k)⁻¹; scalar131 ![s, s, 0] ![a * s, b * s, -1] ![1, -1, a * s]

private lemma relu_inv_two_pow_mul (k : ℕ) (t : ℝ) :
    Real.relu (((2 : ℝ) ^ k)⁻¹ * t) = ((2 : ℝ) ^ k)⁻¹ * Real.relu t := by
  have h : (0 : ℝ) ≤ ((2 : ℝ) ^ k)⁻¹ := by positivity
  rcases le_total 0 t with ht | ht
  · rw [Real.relu_of_nonneg (mul_nonneg h ht), Real.relu_of_nonneg ht]
  · rw [Real.relu_of_nonpos (mul_nonpos_of_nonneg_of_nonpos h ht), Real.relu_of_nonpos ht, mul_zero]

private lemma eval_clipIccBase (k : ℕ) (a b : ℝ) (z : Fin 1 → ℝ) : eval (clipIccBase k a b) z =
    fun _ ↦ (a + Real.relu (z 0 - a) - Real.relu (z 0 - b)) * ((2 : ℝ) ^ k)⁻¹ := by
  rw [clipIccBase, eval_scalar131]; ext _; rw [Fin.sum_univ_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, one_mul, neg_one_mul,
    zero_mul, zero_sub, neg_neg, Real.relu_of_nonneg zero_le_one, mul_one]
  rw [show ((2 : ℝ) ^ k)⁻¹ * z 0 - a * ((2 : ℝ) ^ k)⁻¹ = ((2 : ℝ) ^ k)⁻¹ * (z 0 - a) by ring,
    show ((2 : ℝ) ^ k)⁻¹ * z 0 - b * ((2 : ℝ) ^ k)⁻¹ = ((2 : ℝ) ^ k)⁻¹ * (z 0 - b) by ring,
    relu_inv_two_pow_mul, relu_inv_two_pow_mul]; ring

private lemma clip_relu_eq_max_min {a b x : ℝ} (hab : a ≤ b) :
    a + Real.relu (x - a) - Real.relu (x - b) = max a (min b x) := by
  rcases le_total x a with hxa | hax <;> rcases le_total x b with hxb | hbx
  · rw [Real.relu_of_nonpos (sub_nonpos.mpr hxa), Real.relu_of_nonpos (sub_nonpos.mpr hxb),
      min_eq_right hxb, max_eq_left hxa]; ring
  · have hxa' : x = a := le_antisymm hxa (hab.trans hbx)
    have hxb' : x = b := le_antisymm (hxa.trans hab) hbx
    subst hxa'; rw [← hxb', sub_self, Real.relu_zero, sub_zero, add_zero, min_self, max_self]
  · rw [Real.relu_of_nonneg (sub_nonneg.mpr hax), Real.relu_of_nonpos (sub_nonpos.mpr hxb),
      min_eq_right hxb, max_eq_right hax]; ring
  · rw [Real.relu_of_nonneg (sub_nonneg.mpr hax), Real.relu_of_nonneg (sub_nonneg.mpr hbx),
      min_eq_left hbx, max_eq_right hab]; ring

/-- `1`-weight-bounded ReLU network realizing `z ↦ fun _ ↦ a + relu (z 0 - a) - relu (z 0 - b)`. -/
def clipIccParams (a b : ℝ) : Params (affineClipDepth a b) (affineClipArch a b) :=
  let k := Nat.clog 2 (Nat.ceil (max |a| |b|) + 1); scaled131Params (clipIccBase k a b) k

/-- Exact clipping identity for `clipIccParams a b` when `a ≤ b`. -/
theorem eval_clipIccParams {a b : ℝ} (hab : a ≤ b) (z : Fin (affineClipArch a b 0) → ℝ)
    (i : Fin (affineClipArch a b (Fin.last (affineClipDepth a b + 1)))) :
    eval (clipIccParams a b) z i =
      max a (min b (z (Fin.cast (affineClipArch_zero a b).symm 0))) := by
  rw [clipIccParams]
  exact (eval_scaled131Params_eq _ _ (fun x ↦ a + Real.relu (x - a) - Real.relu (x - b))
    (eval_clipIccBase _ a b) z i).trans (clip_relu_eq_max_min hab)

/-- Whenever `a ≤ b`, `eval (clipIccParams a b) z i ∈ Set.Icc a b`. -/
theorem eval_clipIccParams_mem_Icc {a b : ℝ} (hab : a ≤ b) (z : Fin (affineClipArch a b 0) → ℝ)
    (i : Fin (affineClipArch a b (Fin.last (affineClipDepth a b + 1)))) :
    eval (clipIccParams a b) z i ∈ Set.Icc a b := by
  rw [eval_clipIccParams hab]; exact ⟨le_max_left _ _, max_le hab (min_le_left _ _)⟩

/-- Clipping to `[a, b]` is contractive relative to any `w ∈ Set.Icc a b`. -/
theorem abs_eval_clipIccParams_sub_le {a b w : ℝ} (hab : a ≤ b) (hw : w ∈ Set.Icc a b)
    (z : Fin (affineClipArch a b 0) → ℝ)
    (i : Fin (affineClipArch a b (Fin.last (affineClipDepth a b + 1)))) :
    |eval (clipIccParams a b) z i - w| ≤ |z (Fin.cast (affineClipArch_zero a b).symm 0) - w| := by
  rw [eval_clipIccParams hab]; obtain ⟨_, _⟩ := hw; simp only [abs, min_def, max_def]
  split_ifs <;> linarith

/-- `clipIccParams a b` is `1`-weight-bounded for all `a, b : ℝ`. -/
theorem isWeightBounded_clipIccParams (a b : ℝ) : IsWeightBounded (clipIccParams a b) 1 := by
  have hinv := abs_mul_inv_two_pow_le_one (x := (1 : ℝ))
    (k := Nat.clog 2 (Nat.ceil (max |a| |b|) + 1))
    (by rw [abs_one]; exact_mod_cast Nat.one_le_two_pow)
  rw [one_mul] at hinv
  exact isWeightBounded_compParams _ zero_le_one (isWeightBounded_scalar131
    (fun i ↦ by fin_cases i <;> [exact hinv; exact hinv; norm_num])
    (fun i ↦ by fin_cases i <;> [exact abs_mul_inv_two_pow_le_one (affineScalePow_bound a b).1;
      exact abs_mul_inv_two_pow_le_one (affineScalePow_bound a b).2; norm_num])
    (fun i ↦ by fin_cases i <;> [norm_num; norm_num;
      exact abs_mul_inv_two_pow_le_one (affineScalePow_bound a b).1]))
    (isWeightBounded_scaleByTwoPowParams 1 _)

/-- Hidden sparsity bound for `clipIccParams a b`. -/
theorem hiddenSparsity_clipIccParams_le (a b : ℝ) :
    hiddenSparsity (clipIccParams a b) ≤ 32 * (Nat.clog 2 (Nat.ceil (max |a| |b|) + 1) + 1) :=
  hiddenSparsity_scaled131Params_le _ ((totalSparsity_depthOneParams_le _ _ _).trans (by decide)) _

end AffineAndClip

/-! ### 3. Univariate Hat Function and Uniform-Depth Grid Networks -/
section UnivariateHat

/-- Centered unit hat function `relu (u + 1) - 2 * relu u + relu (u - 1)` on `[-1, 1]`. -/
def hatFun (u : ℝ) : ℝ := Real.relu (u + 1) - 2 * Real.relu u + Real.relu (u - 1)

/-- Definitional expansion of `ReluNetwork.hatFun`. -/
theorem hatFun_def (u : ℝ) :
    hatFun u = Real.relu (u + 1) - 2 * Real.relu u + Real.relu (u - 1) := by rfl

/-- Closed-form identification `hatFun u = max 0 (1 - |u|)`. -/
theorem hatFun_eq_max (u : ℝ) : hatFun u = max 0 (1 - |u|) := by
  rw [hatFun_def, Real.relu_def, Real.relu_def, Real.relu_def]
  simp only [abs, max_def]; split_ifs <;> linarith

/-- `0 ≤ hatFun u` for all `u : ℝ`. -/
theorem hatFun_nonneg (u : ℝ) : 0 ≤ hatFun u := by rw [hatFun_eq_max]; exact le_max_left _ _

/-- `hatFun u ≤ 1` for all `u : ℝ`. -/
theorem hatFun_le_one (u : ℝ) : hatFun u ≤ 1 := by
  rw [hatFun_eq_max]; exact max_le zero_le_one (by linarith [abs_nonneg u])

/-- `hatFun u ∈ Set.Icc 0 1` for all `u : ℝ`. -/
theorem hatFun_mem_Icc (u : ℝ) : hatFun u ∈ Set.Icc (0 : ℝ) 1 := ⟨hatFun_nonneg u, hatFun_le_one u⟩

/-- `hatFun 0 = 1`. -/
@[simp, grind =] theorem hatFun_zero : hatFun 0 = 1 := by rw [hatFun_eq_max]; simp

/-- Symmetry `hatFun (-u) = hatFun u`. -/
@[simp, grind =] theorem hatFun_neg (u : ℝ) : hatFun (-u) = hatFun u := by
  rw [hatFun_eq_max, hatFun_eq_max, abs_neg]

/-- `hatFun u = 0` whenever `1 ≤ |u|`. -/
theorem hatFun_eq_zero_of_abs_ge_one {u : ℝ} (hu : 1 ≤ |u|) : hatFun u = 0 := by
  rw [hatFun_eq_max, max_eq_left (by linarith)]

/-- `hatFun u = 0` whenever `1 ≤ u`. -/
theorem hatFun_eq_zero_of_one_le {u : ℝ} (hu : 1 ≤ u) : hatFun u = 0 :=
  hatFun_eq_zero_of_abs_ge_one (hu.trans (le_abs_self u))

/-- `hatFun` is `1`-Lipschitz on `ℝ`: `|hatFun u - hatFun v| ≤ |u - v|`. -/
theorem abs_hatFun_sub_le (u v : ℝ) : |hatFun u - hatFun v| ≤ |u - v| := by
  rw [hatFun_eq_max, hatFun_eq_max, ← Real.relu_def, ← Real.relu_def]
  refine (Real.abs_relu_sub_relu_le (1 - |u|) (1 - |v|)).trans ?_
  rw [show (1 - |u|) - (1 - |v|) = |v| - |u| by ring, abs_sub_comm]
  exact abs_abs_sub_abs_le_abs_sub u v

/-- Exact univariate partition of unity on `[0, 1]` at grid size `M ≥ 1`. -/
theorem sum_hatFun_eq_one {M : ℕ} (hM : 1 ≤ M) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    ∑ a : Fin (M + 1), hatFun ((M : ℝ) * x - (a : ℝ)) = 1 := by
  set t := (M : ℝ) * x; have ht0 : 0 ≤ t := mul_nonneg (Nat.cast_nonneg M) hx.1
  have htM : t ≤ (M : ℝ) := by simpa [t] using mul_le_of_le_one_right (Nat.cast_nonneg M) hx.2
  set k := min (Nat.floor t) (M - 1)
  have hk_le : (k : ℝ) ≤ t := by
    exact_mod_cast (Nat.cast_le.mpr (min_le_left _ _)).trans (Nat.floor_le ht0)
  have ht_le : t ≤ (k : ℝ) + 1 := by
    rcases le_total (Nat.floor t) (M - 1) with hle | hle
    · rw [show k = Nat.floor t from min_eq_left hle]; exact (Nat.lt_floor_add_one t).le
    · rw [show k = M - 1 from min_eq_right hle]
      exact htM.trans (le_of_eq (by exact_mod_cast (by omega : M = M - 1 + 1)))
  let a₀ : Fin (M + 1) := ⟨k, by omega⟩; let a₁ : Fin (M + 1) := ⟨k + 1, by omega⟩
  have hsub : ∑ a : Fin (M + 1), hatFun (t - (a : ℝ)) =
      ∑ a ∈ ({a₀, a₁} : Finset (Fin (M + 1))), hatFun (t - (a : ℝ)) := by
    refine (Finset.sum_subset (Finset.subset_univ _) fun a _ ha ↦ ?_).symm
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ha
    refine hatFun_eq_zero_of_abs_ge_one ?_
    rcases lt_or_gt_of_ne (fun h ↦ ha.1 (Fin.ext h)) with hlt | hgt
    · have : (a.val : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hlt
      exact (by linarith : 1 ≤ t - (a.val : ℝ)).trans (le_abs_self _)
    · have : (k : ℝ) + 2 ≤ (a.val : ℝ) :=
        by exact_mod_cast Nat.succ_le_of_lt (lt_of_le_of_ne hgt fun h ↦ ha.2 (Fin.ext h.symm))
      exact (by linarith : 1 ≤ -(t - (a.val : ℝ))).trans (neg_le_abs _)
  rw [hsub, Finset.sum_pair (fun h ↦ by have := congrArg Fin.val h; simp [a₀, a₁] at this),
    show hatFun (t - (a₀ : ℝ)) = 1 - (t - k) from by
      rw [hatFun_eq_max, abs_of_nonneg (by linarith), max_eq_right (by linarith)],
    show hatFun (t - (a₁ : ℝ)) = t - k from by
      dsimp only [a₁]; rw [hatFun_eq_max, abs_of_nonpos (by push_cast; linarith),
        max_eq_right (by push_cast; linarith)]; push_cast; ring]; ring

private def hatUnitParams : Params 1 ![1, 4, 1] :=
  depthOneParams (Matrix.of fun (_ : Fin 4) (_ : Fin 1) ↦ (1 : ℝ)) ![-1, 0, 0, 1]
    (Matrix.of fun (_ : Fin 1) k ↦ ![1, -1, -1, 1] k)

private lemma eval_hatUnitParams (z : Fin 1 → ℝ) : eval hatUnitParams z = fun _ ↦ hatFun (z 0) := by
  rw [hatUnitParams, eval_depthOneParams, show (Matrix.of fun (_ : Fin 4) (_ : Fin 1) ↦
    (1 : ℝ)).mulVec z = fun _ ↦ z 0 from by ext; simp [Matrix.mulVec_apply_eq_sum]]
  ext; rw [Matrix.mulVec_apply_eq_sum, Fin.sum_univ_four]
  change 1 * Real.relu (z 0 - (-1)) + (-1) * Real.relu (z 0 - 0) +
    (-1) * Real.relu (z 0 - 0) + 1 * Real.relu (z 0 - 1) = hatFun (z 0)
  rw [sub_neg_eq_add, sub_zero, hatFun_def]; ring

private lemma isWeightBounded_hatUnitParams : IsWeightBounded hatUnitParams 1 :=
  isWeightBounded_depthOneParams (fun _ _ ↦ by norm_num) (fun i ↦ by fin_cases i <;> norm_num)
    (fun _ k ↦ by fin_cases k <;> norm_num)

private lemma hatGridBridge (k : ℕ) : scaled131Arch k (Fin.last (1 + 1 + k + 1)) = ![1, 4, 1] 0 :=
  (compArch_last _ _).trans (scaleByTwoPowArch_last 1 _)

/-- Uniform-in-`a` depth of `hatGridParams M a`: `1 + 1 + Nat.clog 2 (max M 1) + 1 + 1`. -/
@[expose] def hatGridDepth (M : ℕ) : ℕ := (1 + 1 + Nat.clog 2 (max M 1)) + 1 + 1

/-- Closed-form formula `hatGridDepth M = Nat.clog 2 (max M 1) + 4`. -/
theorem hatGridDepth_eq (M : ℕ) : hatGridDepth M = Nat.clog 2 (max M 1) + 4 := by
  rw [hatGridDepth]; omega

/-- Uniform-in-`a` architecture profile for `hatGridParams M a` with widths `≤ 4`. -/
@[expose] def hatGridArch (M : ℕ) : Fin (hatGridDepth M + 2) → ℕ :=
  compArch (compArch ![1, 3, 1] (scaleByTwoPowArch 1 (Nat.clog 2 (max M 1)))) ![1, 4, 1]

/-- Input width of `hatGridArch M` equals `1`. -/
@[simp, grind =] theorem hatGridArch_zero (M : ℕ) : hatGridArch M 0 = 1 := rfl

/-- Output width of `hatGridArch M` equals `1`. -/
@[simp, grind =] theorem hatGridArch_last (M : ℕ) :
    hatGridArch M (Fin.last (hatGridDepth M + 1)) = 1 := compArch_last _ _

/-- Every layer width of `hatGridArch M` is at most `4`. -/
theorem hatGridArch_le (M : ℕ) (j : Fin (hatGridDepth M + 2)) : hatGridArch M j ≤ 4 :=
  compArch_le_of_le (scaled131Arch_le _) (by decide) (fun t ↦ by fin_cases t <;> decide) j

/-- Uniform-architecture, `1`-weight-bounded ReLU network realizing
`z ↦ fun _ ↦ hatFun (M * z 0 - a)`. -/
def hatGridParams (M : ℕ) (a : Fin (M + 1)) : Params (hatGridDepth M) (hatGridArch M) :=
  let k := Nat.clog 2 (max M 1)
  compParams (scaled131Params (affine1DBase k (M : ℝ) (-(a : ℝ))) k) hatUnitParams (hatGridBridge k)

/-- Exact evaluation formula for `hatGridParams M a`. -/
theorem eval_hatGridParams (M : ℕ) (a : Fin (M + 1)) (z : Fin (hatGridArch M 0) → ℝ)
    (i : Fin (hatGridArch M (Fin.last (hatGridDepth M + 1)))) : eval (hatGridParams M a) z i =
      hatFun ((M : ℝ) * z (Fin.cast (hatGridArch_zero M).symm 0) - (a : ℝ)) := by
  set k := Nat.clog 2 (max M 1); let z0 : Fin (scaled131Arch k 0) → ℝ := z
  let i0 : Fin (compArch (scaled131Arch k) ![1, 4, 1] (Fin.last (1 + 1 + k + 1 + 1 + 1))) := i
  change eval (compParams (scaled131Params (affine1DBase k (M : ℝ) (-(a : ℝ))) k)
    hatUnitParams (hatGridBridge k)) z0 i0 = _
  have hu (v : Fin (![1, 4, 1] 0) → ℝ) : eval hatUnitParams v = fun _ ↦
      hatFun (v (Fin.cast (show 1 = ![1, 4, 1] 0 from rfl).symm (0 : Fin 1))) :=
    eval_hatUnitParams v
  rw [eval_compParams, castVec_apply, hu _, castVec_apply,
    eval_scaled131Params_eq _ k (fun x ↦ (M : ℝ) * x + -(a : ℝ))
      (eval_affine1DBase k (M : ℝ) (-(a : ℝ)))]; rfl

/-- `hatGridParams M a` is `1`-weight-bounded for all `M : ℕ` and `a : Fin (M + 1)`. -/
theorem isWeightBounded_hatGridParams (M : ℕ) (a : Fin (M + 1)) :
    IsWeightBounded (hatGridParams M a) 1 := by
  set k := Nat.clog 2 (max M 1)
  have hM : |(M : ℝ)| ≤ (2 : ℝ) ^ k := by
    rw [abs_of_nonneg (Nat.cast_nonneg M)]
    exact_mod_cast (le_max_left M 1).trans (Nat.le_pow_clog (by decide) (max M 1))
  have ha : |-(a : ℝ)| ≤ (2 : ℝ) ^ k := by
    rw [abs_neg, abs_of_nonneg (Nat.cast_nonneg a.val)]
    exact (by exact_mod_cast Nat.lt_succ_iff.mp a.isLt : (a.val : ℝ) ≤ M).trans
      (by rwa [abs_of_nonneg (Nat.cast_nonneg M)] at hM)
  exact isWeightBounded_compParams _ zero_le_one (isWeightBounded_compParams _ zero_le_one
    (isWeightBounded_affine1DBase hM ha) (isWeightBounded_scaleByTwoPowParams 1 k))
    isWeightBounded_hatUnitParams

/-- Total sparsity bound for `hatGridParams M a`. -/
theorem totalSparsity_hatGridParams_le (M : ℕ) (a : Fin (M + 1)) :
    totalSparsity (hatGridParams M a) ≤ 88 * (Nat.clog 2 (max M 1) + 1) := by
  set k := Nat.clog 2 (max M 1)
  have hc := totalSparsity_compParams_le (scaled131Params (affine1DBase k (M : ℝ) (-(a : ℝ))) k)
    hatUnitParams (hatGridBridge k)
  have h1 := totalSparsity_scaled131Params_le (affine1DBase k (M : ℝ) (-(a : ℝ)))
    ((totalSparsity_depthOneParams_le _ _ _).trans (by decide)) k
  have h2 : totalSparsity hatUnitParams ≤ 12 :=
    (totalSparsity_depthOneParams_le _ _ _).trans (by decide)
  change totalSparsity (hatGridParams M a) ≤ _ at hc; omega

/-- Hidden sparsity bound for `hatGridParams M a`. -/
theorem hiddenSparsity_hatGridParams_le (M : ℕ) (a : Fin (M + 1)) :
    hiddenSparsity (hatGridParams M a) ≤ 88 * (Nat.clog 2 (max M 1) + 1) :=
  (hiddenSparsity_le_totalSparsity _).trans (totalSparsity_hatGridParams_le M a)

end UnivariateHat

/-! ### 4. Multivariate Tensor-Product Partition of Unity -/
section MultivariatePOU

/-- Exact multivariate tensor-product hat function `∏ j, hatFun (M * z j - a j)`. -/
def pouExact (d M : ℕ) (a : Fin d → Fin (M + 1)) (z : Fin d → ℝ) : ℝ :=
  ∏ j : Fin d, hatFun ((M : ℝ) * z j - (a j : ℝ))

/-- Definitional expansion of `ReluNetwork.pouExact`. -/
theorem pouExact_def (d M : ℕ) (a : Fin d → Fin (M + 1)) (z : Fin d → ℝ) :
    pouExact d M a z = ∏ j : Fin d, hatFun ((M : ℝ) * z j - (a j : ℝ)) := by rfl

/-- `0 ≤ pouExact d M a z` for all `d, M, a, z`. -/
theorem pouExact_nonneg (d M : ℕ) (a : Fin d → Fin (M + 1)) (z : Fin d → ℝ) :
    0 ≤ pouExact d M a z := by
  rw [pouExact_def]; exact Finset.prod_nonneg fun _ _ ↦ hatFun_nonneg _

/-- `pouExact d M a z ≤ 1` for all `d, M, a, z`. -/
theorem pouExact_le_one (d M : ℕ) (a : Fin d → Fin (M + 1)) (z : Fin d → ℝ) :
    pouExact d M a z ≤ 1 := by
  rw [pouExact_def]
  exact Finset.prod_le_one₀ (fun _ _ ↦ hatFun_nonneg _) (fun _ _ ↦ hatFun_le_one _)

/-- `pouExact d M a z ∈ Set.Icc 0 1` for all `d, M, a, z`. -/
theorem pouExact_mem_Icc (d M : ℕ) (a : Fin d → Fin (M + 1)) (z : Fin d → ℝ) :
    pouExact d M a z ∈ Set.Icc (0 : ℝ) 1 := ⟨pouExact_nonneg d M a z, pouExact_le_one d M a z⟩

/-- `pouExact d M a z = 0` whenever some coordinate satisfies `1 ≤ |M * z j - a j|`. -/
theorem pouExact_eq_zero_of_exists_abs_ge_one {d M : ℕ} {a : Fin d → Fin (M + 1)} {z : Fin d → ℝ}
    (hz : ∃ j : Fin d, 1 ≤ |(M : ℝ) * z j - (a j : ℝ)|) : pouExact d M a z = 0 := by
  rcases hz with ⟨j, hj⟩; rw [pouExact_def]
  exact Finset.prod_eq_zero (Finset.mem_univ j) (hatFun_eq_zero_of_abs_ge_one hj)

/-- `pouExact d M a z = 0` whenever `1 ≤ M` and some coordinate satisfies
`1 / M ≤ |z j - a j / M|`. -/
theorem pouExact_eq_zero_of_exists_abs_ge {d M : ℕ} (hM : 1 ≤ M) {a : Fin d → Fin (M + 1)}
    {z : Fin d → ℝ} (hz : ∃ j : Fin d, (1 : ℝ) / (M : ℝ) ≤ |z j - (a j : ℝ) / (M : ℝ)|) :
    pouExact d M a z = 0 := by
  rcases hz with ⟨j, hj⟩; have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hm := mul_le_mul_of_nonneg_left hj hMpos.le
  rw [mul_one_div_cancel hMpos.ne', ← abs_of_pos hMpos, ← abs_mul] at hm
  exact pouExact_eq_zero_of_exists_abs_ge_one
    ⟨j, by simpa [mul_sub, mul_div_cancel₀ _ hMpos.ne'] using hm⟩

/-- Exact multivariate partition of unity on `unitCubeSet d = [0, 1]^d` for `1 ≤ M`. -/
theorem sum_pouExact_eq_one {d M : ℕ} (hM : 1 ≤ M) {z : Fin d → ℝ} (hz : z ∈ unitCubeSet d) :
    ∑ a : Fin d → Fin (M + 1), pouExact d M a z = 1 := by
  simp_rw [pouExact_def]; rw [← Fintype.prod_sum
    (fun (j : Fin d) (b : Fin (M + 1)) ↦ hatFun ((M : ℝ) * z j - (b : ℝ)))]
  exact Finset.prod_eq_one fun j _ ↦ sum_hatFun_eq_one hM (mem_unitCubeSet.mp hz j)

/-- Active multi-indices `a : Fin d → Fin (M + 1)` at `z` with `∀ j, |M * z j - a j| < 1`. -/
def activePouSet (d M : ℕ) (z : Fin d → ℝ) : Finset (Fin d → Fin (M + 1)) := by
  classical exact Finset.univ.filter fun a ↦ ∀ j : Fin d, |(M : ℝ) * z j - (a j : ℝ)| < 1

/-- Membership characterization for `ReluNetwork.activePouSet`. -/
@[simp, grind =] theorem mem_activePouSet {d M : ℕ} {z : Fin d → ℝ} {a : Fin d → Fin (M + 1)} :
    a ∈ activePouSet d M z ↔ ∀ j : Fin d, |(M : ℝ) * z j - (a j : ℝ)| < 1 := by
  classical rw [activePouSet]; simp

/-- At most `2 ^ d` grid multi-indices are active at any point `z : Fin d → ℝ`. -/
theorem activePouSet_card_le (d M : ℕ) (z : Fin d → ℝ) : (activePouSet d M z).card ≤ 2 ^ d := by
  classical
  let S : Fin d → Finset (Fin (M + 1)) :=
    fun j ↦ Finset.univ.filter fun b : Fin (M + 1) ↦ |(M : ℝ) * z j - (b : ℝ)| < 1
  have hcard (j : Fin d) : (S j).card ≤ 2 := by
    by_cases hne : (S j).Nonempty
    · let b₀ := (S j).min' hne
      have hb₀ := abs_lt.mp (Finset.mem_filter.mp ((S j).min'_mem hne)).2
      have him : (S j).image Fin.val ⊆ {b₀.val, b₀.val + 1} := fun n hn ↦ by
        rcases Finset.mem_image.mp hn with ⟨b, hb, rfl⟩
        have hb' := abs_lt.mp (Finset.mem_filter.mp hb).2; have hle := (S j).min'_le b hb
        have : b.val < b₀.val + 2 := by exact_mod_cast (by linarith : (b.val : ℝ) < b₀.val + 2)
        simp only [Finset.mem_insert, Finset.mem_singleton]; omega
      exact (Finset.card_image_of_injective _ Fin.val_injective).symm.trans_le
        ((Finset.card_le_card him).trans Finset.card_le_two)
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]; decide
  rw [show activePouSet d M z = Fintype.piFinset S from by
    ext a; simp [mem_activePouSet, Fintype.mem_piFinset, S], Fintype.card_piFinset]
  exact (Finset.prod_le_prod fun j _ ↦ hcard j).trans_eq (by simp)

/-- `pouExact d M a z = 0` for every multi-index `a ∉ activePouSet d M z`. -/
theorem pouExact_eq_zero_of_not_mem_activePouSet {d M : ℕ} {z : Fin d → ℝ}
    {a : Fin d → Fin (M + 1)} (ha : a ∉ activePouSet d M z) : pouExact d M a z = 0 := by
  rw [mem_activePouSet, not_forall] at ha
  exact pouExact_eq_zero_of_exists_abs_ge_one (ha.imp fun _ h ↦ not_lt.mp h)

/-- Sum of `pouExact d M a z` restricted to `activePouSet d M z` equals `1` on `unitCubeSet d`. -/
theorem sum_activePouSet_pouExact_eq_one {d M : ℕ} (hM : 1 ≤ M) {z : Fin d → ℝ}
    (hz : z ∈ unitCubeSet d) : ∑ a ∈ activePouSet d M z, pouExact d M a z = 1 := by
  rw [← sum_pouExact_eq_one hM hz]; exact Finset.sum_subset (Finset.subset_univ _)
    fun a _ ha ↦ pouExact_eq_zero_of_not_mem_activePouSet ha

private lemma coordHatBridge (d M : ℕ) : ![d, 1] (Fin.last 1) = hatGridArch M 0 :=
  (hatGridArch_zero M).symm

private def coordHatBranch (d M : ℕ) (j : Fin d) (b : Fin (M + 1)) :
    Params (0 + 1 + hatGridDepth M) (compArch ![d, 1] (hatGridArch M)) :=
  compParams (coordParams fun _ : Fin 1 ↦ j) (hatGridParams M b) (coordHatBridge d M)

private lemma coordHatBranch_zero (d M : ℕ) : compArch ![d, 1] (hatGridArch M) 0 = d := rfl

private lemma coordHatBranch_last (d M : ℕ) :
    compArch ![d, 1] (hatGridArch M) (Fin.last (0 + 1 + hatGridDepth M + 1)) = 1 :=
  (compArch_last _ _).trans (hatGridArch_last M)

private lemma eval_coordHatBranch (d M : ℕ) (j : Fin d) (b : Fin (M + 1)) (z : Fin d → ℝ)
    (i : Fin (compArch ![d, 1] (hatGridArch M) (Fin.last (0 + 1 + hatGridDepth M + 1)))) :
    eval (coordHatBranch d M j b) z i = hatFun ((M : ℝ) * z j - (b : ℝ)) := by
  let z0 : Fin (![d, 1] 0) → ℝ := z
  have hc := congrFun (eval_compParams (coordParams fun _ : Fin 1 ↦ j) (hatGridParams M b)
    (coordHatBridge d M) z0) i
  change eval (coordHatBranch d M j b) z i = _ at hc
  have hg (v : Fin (hatGridArch M 0) → ℝ) (o) := eval_hatGridParams M b v o
  rw [hc, castVec_apply, hg _, castVec_apply]
  exact congrArg (fun x ↦ hatFun ((M : ℝ) * x - (b : ℝ))) (eval_coordParams _ z0 _)

private def pouHatBank (d M : ℕ) (a : Fin d → Fin (M + 1)) : Params (0 + 1 + hatGridDepth M)
    (parallelFinArch d (fun _ : Fin d ↦ compArch ![d, 1] (hatGridArch M))) :=
  parallelFinParams (fun j ↦ coordHatBranch d M j (a j)) fun _ ↦ coordHatBranch_zero d M

private lemma pouHatBank_last (d M m : ℕ) : parallelFinArch d (fun _ : Fin d ↦
    compArch ![d, 1] (hatGridArch M)) (Fin.last (0 + 1 + hatGridDepth M + 1)) =
      prodUnitArch d m 0 := by
  rw [show (Fin.last (0 + 1 + hatGridDepth M + 1) : Fin (0 + 1 + hatGridDepth M + 2)) =
    (Fin.last (0 + 1 + hatGridDepth M)).succ from rfl, parallelFinArch_succ]
  simp_rw [show (Fin.last (0 + 1 + hatGridDepth M)).succ =
    (Fin.last (0 + 1 + hatGridDepth M + 1) : Fin (0 + 1 + hatGridDepth M + 2)) from rfl,
    coordHatBranch_last, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
    mul_one, prodUnitArch_zero]

/-- Depth of `pouBranchParams d M m a`, independent of `a`. -/
@[expose] def pouDepth (d M m : ℕ) : ℕ := 0 + 1 + hatGridDepth M + 1 + prodUnitDepth d m

/-- Closed-form formula `pouDepth d M m = Nat.clog 2 (max M 1) + Nat.clog 2 d * (m + 7) + 7`. -/
theorem pouDepth_eq (d M m : ℕ) :
    pouDepth d M m = Nat.clog 2 (max M 1) + Nat.clog 2 d * (m + 7) + 7 := by
  have := hatGridDepth_eq M; have := prodUnitDepth_eq d m; rw [pouDepth]; omega

/-- Polynomial-in-`d`, logarithmic-in-`M` upper bound for `pouDepth d M m`. -/
theorem pouDepth_le (d M m : ℕ) :
    pouDepth d M m ≤ Nat.clog 2 (max M 1) + (d + 1) * (m + 7) + 7 := by
  have := hatGridDepth_eq M; have := prodUnitDepth_le d m; rw [pouDepth]; omega

/-- Uniform-in-`a` architecture profile for `pouBranchParams d M m a`. -/
@[expose] def pouArch (d M m : ℕ) : Fin (pouDepth d M m + 2) → ℕ :=
  compArch (parallelFinArch d (fun _ : Fin d ↦ compArch ![d, 1] (hatGridArch M))) (prodUnitArch d m)

/-- Input width of `pouArch d M m` equals `d`. -/
@[simp, grind =] theorem pouArch_zero (d M m : ℕ) : pouArch d M m 0 = d :=
  (compArch_lt _ _ (Nat.zero_le _)).trans (parallelFinArch_zero _)

/-- Output width of `pouArch d M m` equals `1`. -/
@[simp, grind =] theorem pouArch_last (d M m : ℕ) :
    pouArch d M m (Fin.last (pouDepth d M m + 1)) = 1 :=
  (compArch_last _ _).trans (prodUnitArch_last d m)

/-- Every layer width of `pouArch d M m` is bounded uniformly by `52 * (d + 1) ^ 2`. -/
theorem pouArch_le (d M m : ℕ) (j : Fin (pouDepth d M m + 2)) :
    pouArch d M m j ≤ 52 * (d + 1) ^ 2 := by
  have hsq : (d + 1) ^ 2 = (d + 1) * (d + 1) := sq (d + 1)
  have hbank (k : Fin (0 + 1 + hatGridDepth M + 2)) : parallelFinArch d
      (fun _ : Fin d ↦ compArch ![d, 1] (hatGridArch M)) k ≤ 52 * (d + 1) ^ 2 := by
    cases k using Fin.cases with
    | zero => rw [parallelFinArch_zero]; nlinarith
    | succ r =>
      rw [parallelFinArch_succ, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      have hbr : compArch ![d, 1] (hatGridArch M) r.succ ≤ max d 4 := compArch_le_of_le
        (fun t ↦ by fin_cases t <;> dsimp <;> omega) (by simp only [hatGridArch_zero]; omega)
        (fun t ↦ (hatGridArch_le M t).trans (le_max_right d 4)) r.succ
      have := max_le (show d ≤ 52 * (d + 1) by omega) (show 4 ≤ 52 * (d + 1) by omega)
      exact (Nat.mul_le_mul_left d hbr).trans (by nlinarith)
  have hprod (k : Fin (prodUnitDepth d m + 2)) : prodUnitArch d m k ≤ 52 * (d + 1) ^ 2 :=
    (prodUnitArch_le d m k).trans (by
      have := max_le (show d ≤ (d + 1) ^ 2 by nlinarith) (show 1 ≤ (d + 1) ^ 2 by nlinarith)
      nlinarith)
  exact compArch_le_of_le hbank (by rw [prodUnitArch_zero]; nlinarith) hprod j

/-- Uniform-architecture, `1`-weight-bounded ReLU network approximating `pouExact d M a`
on `ℝ^d`. -/
def pouBranchParams (d M m : ℕ) (a : Fin d → Fin (M + 1)) :
    Params (pouDepth d M m) (pouArch d M m) :=
  compParams (pouHatBank d M a) (prodUnitParams d m) (pouHatBank_last d M m)

private lemma eval_pouBranchParams_eq_prodUnit (d M m : ℕ) (a : Fin d → Fin (M + 1))
    (z : Fin (pouArch d M m 0) → ℝ) (i : Fin (pouArch d M m (Fin.last (pouDepth d M m + 1)))) :
    eval (pouBranchParams d M m a) z i =
      eval (prodUnitParams d m) (castVec (prodUnitArch_zero d m).symm
        (fun j : Fin d ↦ hatFun ((M : ℝ) * z (Fin.cast (pouArch_zero d M m).symm j) - (a j : ℝ))))
        (Fin.cast ((pouArch_last d M m).trans (prodUnitArch_last d m).symm) i) := by
  let z0 : Fin (parallelFinArch d (fun _ : Fin d ↦ compArch ![d, 1] (hatGridArch M)) 0) → ℝ := z
  let i0 : Fin (compArch (parallelFinArch d (fun _ : Fin d ↦ compArch ![d, 1] (hatGridArch M)))
    (prodUnitArch d m) (Fin.last (0 + 1 + hatGridDepth M + 1 + prodUnitDepth d m + 1))) := i
  change eval (compParams (pouHatBank d M a) (prodUnitParams d m) (pouHatBank_last d M m)) z0 i0 = _
  rw [eval_compParams, castVec_apply]
  have hvec : castVec (pouHatBank_last d M m) (eval (pouHatBank d M a) z0) =
      castVec (prodUnitArch_zero d m).symm (fun j : Fin d ↦
        hatFun ((M : ℝ) * z (Fin.cast (pouArch_zero d M m).symm j) - (a j : ℝ))) := by
    ext k; let j : Fin d := Fin.cast (prodUnitArch_zero d m) k; rw [castVec_apply, castVec_apply]
    exact ((congrArg (eval (pouHatBank d M a) z0) (Fin.ext rfl)).trans
      (eval_parallelFinParams_unit (fun j ↦ coordHatBranch d M j (a j))
        (fun _ ↦ coordHatBranch_zero d M) (fun _ ↦ coordHatBranch_last d M) z0 j)).trans
      ((eval_coordHatBranch d M j (a j) _ _).trans rfl)
  rw [hvec]; congr 1

/-- `pouBranchParams d M m a` is `1`-weight-bounded for all `d, M, m, a`. -/
theorem isWeightBounded_pouBranchParams (d M m : ℕ) (a : Fin d → Fin (M + 1)) :
    IsWeightBounded (pouBranchParams d M m a) 1 :=
  isWeightBounded_compParams _ zero_le_one (isWeightBounded_parallelFinParams zero_le_one _ fun _ ↦
    isWeightBounded_compParams _ zero_le_one (isWeightBounded_coordParams _ le_rfl)
      (isWeightBounded_hatGridParams M _)) (isWeightBounded_prodUnitParams d m)

/-- Range bound: `eval (pouBranchParams d M m a) z i ∈ Set.Icc 0 1` on all of `ℝ^d`. -/
theorem eval_pouBranchParams_mem_Icc (d M m : ℕ) (a : Fin d → Fin (M + 1))
    (z : Fin (pouArch d M m 0) → ℝ) (i : Fin (pouArch d M m (Fin.last (pouDepth d M m + 1)))) :
    eval (pouBranchParams d M m a) z i ∈ Set.Icc (0 : ℝ) 1 := by
  rw [eval_pouBranchParams_eq_prodUnit]; exact eval_prodUnitParams_mem_Icc d m _ _

/-- Exact outer-support vanishing: if some coordinate satisfies `1 ≤ |M * z j - a j|`, then
`eval (pouBranchParams d M m a) z i = 0`. -/
theorem eval_pouBranchParams_eq_zero_of_outside (d M m : ℕ) (a : Fin d → Fin (M + 1))
    {z : Fin (pouArch d M m 0) → ℝ}
    (hz : ∃ j : Fin d, 1 ≤ |(M : ℝ) * z (Fin.cast (pouArch_zero d M m).symm j) - (a j : ℝ)|)
    (i : Fin (pouArch d M m (Fin.last (pouDepth d M m + 1)))) :
    eval (pouBranchParams d M m a) z i = 0 := by
  rw [eval_pouBranchParams_eq_prodUnit]; exact eval_prodUnitParams_eq_zero_of_exists_zero d m
    (hz.imp fun _ hj ↦ hatFun_eq_zero_of_abs_ge_one hj) _

/-- Exact vanishing for multi-indices outside `activePouSet d M z`. -/
theorem eval_pouBranchParams_eq_zero_of_not_mem_activePouSet (d M m : ℕ)
    {z : Fin d → ℝ} {a : Fin d → Fin (M + 1)} (ha : a ∉ activePouSet d M z)
    (i : Fin (pouArch d M m (Fin.last (pouDepth d M m + 1)))) :
    eval (pouBranchParams d M m a) (castVec (pouArch_zero d M m).symm z) i = 0 := by
  rw [mem_activePouSet, not_forall] at ha
  refine eval_pouBranchParams_eq_zero_of_outside d M m a (ha.imp fun j hj ↦ ?_) i
  simpa [castVec_apply] using not_lt.mp hj

/-- Uniform global approximation error on all of `ℝ^d`:
`|eval (pouBranchParams d M m a) z i - pouExact d M a (castVec _ z)| ≤ d * 4^{-(m+1)}`. -/
theorem abs_eval_pouBranchParams_sub_pouExact_le (d M m : ℕ) (a : Fin d → Fin (M + 1))
    (z : Fin (pouArch d M m 0) → ℝ) (i : Fin (pouArch d M m (Fin.last (pouDepth d M m + 1)))) :
    |eval (pouBranchParams d M m a) z i - pouExact d M a (castVec (pouArch_zero d M m) z)| ≤
      (d : ℝ) * (4⁻¹ : ℝ) ^ (m + 1) := by
  rw [eval_pouBranchParams_eq_prodUnit, pouExact_def]
  exact abs_eval_prodUnitParams_sub_prod_le d m (fun _ ↦ hatFun_mem_Icc _) _

/-- Total sparsity bound for `pouBranchParams d M m a`. -/
theorem totalSparsity_pouBranchParams_le (d M m : ℕ) (a : Fin d → Fin (M + 1)) :
    totalSparsity (pouBranchParams d M m a) ≤
      102800 * (d + 1) ^ 4 * (Nat.clog 2 (max M 1) + m + 1) := by
  set k := Nat.clog 2 (max M 1)
  have hc := totalSparsity_compParams_le (pouHatBank d M a) (prodUnitParams d m)
    (pouHatBank_last d M m)
  have hbank : totalSparsity (pouHatBank d M a) ≤ 178 * d * (k + 1) := by
    rw [pouHatBank, totalSparsity_parallelFinParams_eq]
    refine (Finset.sum_le_sum (g := fun _ ↦ 178 * (k + 1)) fun j _ ↦ ?_).trans_eq (by simp; ring)
    have hcb := totalSparsity_compParams_le (coordParams fun _ : Fin 1 ↦ j)
      (hatGridParams M (a j)) (coordHatBridge d M)
    have := totalSparsity_coordParams (fun _ : Fin 1 ↦ j)
    have := totalSparsity_hatGridParams_le M (a j)
    change totalSparsity (coordHatBranch d M j (a j)) ≤ _ at hcb; omega
  have hprod := totalSparsity_prodUnitParams_le d m
  have hd4 : d ≤ (d + 1) ^ 4 := (Nat.le_succ d).trans (Nat.le_self_pow (by decide) _)
  change totalSparsity (compParams (pouHatBank d M a) (prodUnitParams d m)
    (pouHatBank_last d M m)) ≤ _
  nlinarith [show k + 1 ≤ k + m + 1 by omega, show m + 1 ≤ k + m + 1 by omega,
    Nat.mul_le_mul_right (k + 1) hd4]

/-- Hidden sparsity bound for `pouBranchParams d M m a`. -/
theorem hiddenSparsity_pouBranchParams_le (d M m : ℕ) (a : Fin d → Fin (M + 1)) :
    hiddenSparsity (pouBranchParams d M m a) ≤
      102800 * (d + 1) ^ 4 * (Nat.clog 2 (max M 1) + m + 1) :=
  (hiddenSparsity_le_totalSparsity _).trans (totalSparsity_pouBranchParams_le d M m a)

/-- `eval (pouBranchParams d M m a)` belongs to `networkClass`. -/
theorem pouBranchParams_mem_networkClass (d M m : ℕ) (a : Fin d → Fin (M + 1)) :
    eval (pouBranchParams d M m a) ∈ networkClass (pouDepth d M m) (pouArch d M m)
        (102800 * (d + 1) ^ 4 * (Nat.clog 2 (max M 1) + m + 1)) 1 :=
  ⟨pouBranchParams d M m a, rfl, isWeightBounded_pouBranchParams d M m a,
    hiddenSparsity_pouBranchParams_le d M m a, fun z i ↦ abs_le.mpr
      ⟨by linarith [(eval_pouBranchParams_mem_Icc d M m a z i).1],
        (eval_pouBranchParams_mem_Icc d M m a z i).2⟩⟩

end MultivariatePOU

/-! ### 5. Explicit Non-Vacuity Witnesses -/
section Witnesses

/-- Concrete non-vacuity witness for `hatGridParams 2 1`. -/
theorem exists_hatGridParams_witness :
    ∃ (θ : Params (hatGridDepth 2) (hatGridArch 2)),
      IsWeightBounded θ 1 ∧ hiddenSparsity θ ≤ 88 * (Nat.clog 2 (max 2 1) + 1) ∧
      eval θ (castVec (hatGridArch_zero 2).symm ![2⁻¹])
        (Fin.cast (hatGridArch_last 2).symm 0) = 1 ∧
      eval θ (castVec (hatGridArch_zero 2).symm ![0])
        (Fin.cast (hatGridArch_last 2).symm 0) = 0 := by
  refine ⟨hatGridParams 2 1, isWeightBounded_hatGridParams 2 1, hiddenSparsity_hatGridParams_le 2 1,
    by rw [eval_hatGridParams]; simp,
    by rw [eval_hatGridParams]; exact hatFun_eq_zero_of_abs_ge_one (by simp)⟩

/-- Concrete non-vacuity witness for `pouBranchParams 2 2 1`. -/
theorem exists_pouBranchParams_witness :
    ∃ (a : Fin 2 → Fin 3),
      eval (pouBranchParams 2 2 1 a) ∈ networkClass (pouDepth 2 2 1) (pouArch 2 2 1)
          (102800 * (2 + 1) ^ 4 * (Nat.clog 2 (max 2 1) + 1 + 1)) 1 ∧
      |eval (pouBranchParams 2 2 1 a) (castVec (pouArch_zero 2 2 1).symm (fun _ ↦ 2⁻¹))
        (Fin.cast (pouArch_last 2 2 1).symm 0) - 1| ≤ 8⁻¹ ∧
      eval (pouBranchParams 2 2 1 a) (castVec (pouArch_zero 2 2 1).symm 0)
        (Fin.cast (pouArch_last 2 2 1).symm 0) = 0 ∧
      (activePouSet 2 2 (fun _ ↦ (2⁻¹ : ℝ))).card ≤ 4 := by
  refine ⟨fun _ ↦ 1, pouBranchParams_mem_networkClass 2 2 1 _, ?_,
    eval_pouBranchParams_eq_zero_of_outside 2 2 1 (fun _ ↦ 1) ⟨0, by simp⟩ _,
    (activePouSet_card_le 2 2 (fun _ ↦ 2⁻¹)).trans (by norm_num)⟩
  have herr := abs_eval_pouBranchParams_sub_pouExact_le 2 2 1 (fun _ ↦ (1 : Fin 3))
    (castVec (pouArch_zero 2 2 1).symm (fun _ ↦ 2⁻¹)) (Fin.cast (pouArch_last 2 2 1).symm 0)
  have hpou : pouExact 2 2 (fun _ ↦ (1 : Fin 3)) (castVec (pouArch_zero 2 2 1)
      (castVec (pouArch_zero 2 2 1).symm (fun _ ↦ 2⁻¹))) = 1 := by
    rw [castVec_castVec, castVec_rfl, pouExact_def]; exact Finset.prod_eq_one fun _ _ ↦ by simp
  rw [hpou] at herr; exact herr.trans (by norm_num)

end Witnesses

end ReluNetwork
