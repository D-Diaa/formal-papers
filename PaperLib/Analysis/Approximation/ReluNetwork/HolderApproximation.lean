module

public import PaperLib.Analysis.Approximation.ReluNetwork.TaylorBranch

/-!
# ReLU Network Approximation of Multivariate Hölder Functions on Hyperboxes

Constructs explicit `1`-weight-bounded (`IsWeightBounded _ 1`) deep ReLU networks with uniform
width profiles and polynomial-in-`M^d` sparsity approximating multivariate Hölder-ball functions
`f ∈ IsHolderBall d β K (openBox d a b)` via partition-of-unity local Taylor polynomials:

1. **Unit-cube Hölder approximation (`[0, 1]^d`)**: `holderApproxParams` and
   `exists_networkClass_approx_holder_unitCube`.
2. **General closed-box approximation (`[a, b]^d`) and range clipping**:
   `boxExtend_affineFromUnit`, `exists_networkClass_approx_holder_closedBox_mem_Icc`, and
   `exists_networkClass_approx_holder_closedBox`.
3. **Non-vacuity witness**: `exists_holderApprox_unitCube_witness`.

All theorems are proved under standard Lean axioms.
-/

public section
noncomputable section
open Filter Topology
namespace ReluNetwork

/-! ### 1. Unit-Cube Hölder Approximation (`[0, 1]^d`) -/
section UnitCubeApprox

private abbrev BranchIdx (d s M : ℕ) := (Fin d → Fin (M + 1)) × TaylorTermIdx d s

private lemma card_branchIdx_le (d s M : ℕ) :
    Fintype.card (BranchIdx d s M) ≤ (M + 1) ^ d * ((s + 1) * (2 * d + 1) ^ s) := by
  rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  exact Nat.mul_le_mul_left _ (card_taylorTermIdx_le d s)

private lemma prod_idx_pos (d s M : ℕ) : 1 ≤ (s + 1) * (2 * d + 1) ^ s * (M + 1) ^ d :=
  Nat.mul_pos (Nat.mul_pos (Nat.succ_pos s) (Nat.pow_pos (Nat.succ_pos _)))
    (Nat.pow_pos (Nat.succ_pos M))

private lemma err_combine_le {K s_inv c_m β : ℝ} (hK : 0 ≤ K) (hs : 0 ≤ s_inv) (hc : 0 ≤ c_m)
    (M m : ℕ) : K * s_inv * (M : ℝ) ^ (-β) + c_m * K * (4⁻¹ : ℝ) ^ (m + 1) ≤
      K * (s_inv + c_m) * ((M : ℝ) ^ (-β) + (4⁻¹ : ℝ) ^ (m + 1)) := by
  have : 0 ≤ K * s_inv * (4⁻¹ : ℝ) ^ (m + 1) := by positivity
  have : 0 ≤ K * c_m * (M : ℝ) ^ (-β) :=
    mul_nonneg (mul_nonneg hK hc) (Real.rpow_nonneg (Nat.cast_nonneg M) _)
  linarith

/-- Doubling exponent `Nat.clog 2 (Nat.ceil (max K 1) + 1) + 1` normalizing `|c| ≤ K`. -/
@[expose] def holderApproxScaleExp (K : ℝ) : ℕ := Nat.clog 2 (Nat.ceil (max K 1) + 1) + 1

/-- `1 ≤ holderApproxScaleExp K` for all `K : ℝ`. -/
theorem one_le_holderApproxScaleExp (K : ℝ) : 1 ≤ holderApproxScaleExp K := by
  rw [holderApproxScaleExp]; omega

private lemma le_two_pow_holderApproxScaleExp (K : ℝ) : K ≤ (2 : ℝ) ^ holderApproxScaleExp K := by
  have h1 : K ≤ ((Nat.ceil (max K 1) + 1 : ℕ) : ℝ) := by
    push_cast; linarith [le_max_left K 1, Nat.le_ceil (max K 1)]
  have h2 : Nat.ceil (max K 1) + 1 ≤ 2 ^ holderApproxScaleExp K := by
    rw [holderApproxScaleExp]
    exact (Nat.le_pow_clog (by decide) _).trans (Nat.pow_le_pow_right (by decide) (Nat.le_succ _))
  exact h1.trans (by exact_mod_cast h2)

/-- Depth of `holderApproxParams d s K M m`, independent of `f`. -/
@[expose] def holderApproxDepth (d s : ℕ) (K : ℝ) (M m : ℕ) : ℕ :=
  (0 + 1 + hatGridDepth M + prodUnitDepth (d + s) m + 1) + 1 +
    (holderApproxScaleExp K + 1 + (1 + 1 + holderApproxScaleExp K))

/-- `1 ≤ holderApproxDepth d s K M m` for all parameters. -/
theorem one_le_holderApproxDepth (d s : ℕ) (K : ℝ) (M m : ℕ) :
    1 ≤ holderApproxDepth d s K M m := by rw [holderApproxDepth]; omega

/-- Logarithmic-in-`M`, linear-in-`m` upper bound for `holderApproxDepth d s K M m`. -/
theorem holderApproxDepth_le (d s : ℕ) (K : ℝ) (M m : ℕ) : holderApproxDepth d s K M m ≤
    (7 * (d + s + 1) + 2 * holderApproxScaleExp K + 12) * (Nat.clog 2 (max M 1) + m + 1) := by
  have := taylorBranchDepth_le d s M m
  have hbd : 0 + 1 + hatGridDepth M + prodUnitDepth (d + s) m + 1 = taylorBranchDepth d s M m := by
    rw [taylorBranchDepth_def]; omega
  rw [holderApproxDepth, hbd]; nlinarith [show 1 ≤ Nat.clog 2 (max M 1) + m + 1 by omega]

private abbrev holderApproxSumArch (d s M m : ℕ) :
    Fin (0 + 1 + hatGridDepth M + prodUnitDepth (d + s) m + 1 + 2) → ℕ :=
  sumFinArch d 1 fun _ : Fin (Fintype.card (BranchIdx d s M)) ↦
    castDepthArch (show taylorBranchDepth d s M m =
        0 + 1 + hatGridDepth M + prodUnitDepth (d + s) m + 1 by rw [taylorBranchDepth_def]; omega)
      (taylorBranchArch d s M m)

/-- Uniform architecture profile for `holderApproxParams d s K M m f`. -/
@[expose] def holderApproxArch (d s : ℕ) (K : ℝ) (M m : ℕ) :
    Fin (holderApproxDepth d s K M m + 2) → ℕ :=
  Fin.cases d fun k : Fin (holderApproxDepth d s K M m + 1) ↦
    compArch (sumFinArch d 1
      fun _ : Fin (Fintype.card ((Fin d → Fin (M + 1)) × TaylorTermIdx d s)) ↦
        castDepthArch (show taylorBranchDepth d s M m =
            0 + 1 + hatGridDepth M + prodUnitDepth (d + s) m + 1 by
          rw [taylorBranchDepth_def]; omega) (taylorBranchArch d s M m))
      (compArch (scaleByTwoPowArch 1 (holderApproxScaleExp K))
        (affine1DUnifArch (holderApproxScaleExp K))) k.succ

/-- Input width of `holderApproxArch d s K M m` equals `d`. -/
@[simp, grind =] theorem holderApproxArch_zero (d s : ℕ) (K : ℝ) (M m : ℕ) :
    holderApproxArch d s K M m 0 = d := rfl

/-- Output width of `holderApproxArch d s K M m` equals `1`. -/
@[simp, grind =] theorem holderApproxArch_last (d s : ℕ) (K : ℝ) (M m : ℕ) :
    holderApproxArch d s K M m (Fin.last (holderApproxDepth d s K M m + 1)) = 1 := by
  rw [holderApproxArch, show (Fin.last (holderApproxDepth d s K M m + 1) :
    Fin (holderApproxDepth d s K M m + 2)) = (Fin.last _).succ from rfl, Fin.cases_succ]
  exact (compArch_last _ _).trans ((compArch_last _ _).trans (affine1DUnifArch_last _))

/-- Output width of `holderApproxArch d s K M m` is nonzero. -/
instance instNeZeroHolderApproxArchLast (d s : ℕ) (K : ℝ) (M m : ℕ) :
    NeZero (holderApproxArch d s K M m (Fin.last (holderApproxDepth d s K M m + 1))) :=
  ⟨by rw [holderApproxArch_last]; exact Nat.one_ne_zero⟩

/-- Every layer width of `holderApproxArch d s K M m` is at most
`52 * (d + s + 1) * (s + 1) * (2 * d + 1) ^ s * (M + 1) ^ d`. -/
theorem holderApproxArch_le (d s : ℕ) (K : ℝ) (M m : ℕ)
    (j : Fin (holderApproxDepth d s K M m + 2)) :
    holderApproxArch d s K M m j ≤ 52 * (d + s + 1) * (s + 1) * (2 * d + 1) ^ s * (M + 1) ^ d := by
  have hp1 := prod_idx_pos d s M
  have hB : 4 ≤ 52 * (d + s + 1) * (s + 1) * (2 * d + 1) ^ s * (M + 1) ^ d := by
    have : 52 ≤ 52 * (d + s + 1) := Nat.le_mul_of_pos_right 52 (Nat.succ_pos _); nlinarith
  cases j using Fin.cases with
  | zero => rw [holderApproxArch_zero]; nlinarith
  | succ k =>
    dsimp only [holderApproxArch]; rw [Fin.cases_succ]
    change compArch (holderApproxSumArch d s M m) _ k.succ ≤ _
    let L0 := 0 + 1 + hatGridDepth M + prodUnitDepth (d + s) m
    have hL : taylorBranchDepth d s M m = L0 + 1 := by rw [taylorBranchDepth_def]; omega
    have hsum : ∀ t : Fin (0 + 1 + hatGridDepth M + prodUnitDepth (d + s) m + 1 + 2),
        holderApproxSumArch d s M m t ≤
          52 * (d + s + 1) * (s + 1) * (2 * d + 1) ^ s * (M + 1) ^ d := by
      intro t
      refine Fin.cases (motive := fun t ↦ holderApproxSumArch d s M m t ≤ _) ?_ (fun r ↦ ?_) t
      · dsimp only [holderApproxSumArch]; rw [sumFinArch_zero]; nlinarith
      · refine Fin.lastCases (motive := fun r ↦ holderApproxSumArch d s M m r.succ ≤ _) ?_
          (fun r' ↦ ?_) r
        · dsimp only [holderApproxSumArch]
          rw [show (Fin.last (L0 + 1)).succ = Fin.last (L0 + 2) from rfl, sumFinArch_last
            _ fun _ ↦ (castDepthArch_last hL _).trans (taylorBranchArch_last d s M m)]; omega
        · dsimp only [holderApproxSumArch]
          rw [sumFinArch_hidden_eq, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            smul_eq_mul]
          exact (Nat.mul_le_mul (card_branchIdx_le d s M)
            (le_of_castDepthArch hL (taylorBranchArch_le d s M m) r'.castSucc.succ)).trans_eq
            (by ring)
    exact compArch_le_of_le hsum (by
      rw [compArch_zero, scaleByTwoPowArch_zero]; omega)
      (fun t ↦ (compArch_le_of_le (scaleByTwoPowArch_le 1 (holderApproxScaleExp K))
        (by rw [affine1DUnifArch_zero]; decide)
        (affine1DUnifArch_le (holderApproxScaleExp K)) t).trans hB) k.succ

/-- Explicit sparsity upper bound for `holderApproxParams d s K M m f`. -/
def holderApproxSparsityBound (d s : ℕ) (K : ℝ) (M m : ℕ) : ℕ :=
  (205600 * (d + s + 1) ^ 4 + 192 * (holderApproxScaleExp K + 1)) *
    (s + 1) * (2 * d + 1) ^ s * (M + 1) ^ d * (Nat.clog 2 (max M 1) + m + 1)

private def holderApproxSumParams (d s : ℕ) (K : ℝ) (M m : ℕ) (f : (Fin d → ℝ) → ℝ) :
    Params (0 + 1 + hatGridDepth M + prodUnitDepth (d + s) m + 1) (holderApproxSumArch d s M m) :=
  let e := (Fintype.equivFin (BranchIdx d s M)).symm
  let hL : taylorBranchDepth d s M m = 0 + 1 + hatGridDepth M + prodUnitDepth (d + s) m + 1 := by
    rw [taylorBranchDepth_def]; omega
  sumFinParams (fun i ↦ scaleOutputParams
      (taylorTermCoeff f (taylorGridPoint d M (e i).1) (e i).2 / (2 : ℝ) ^ holderApproxScaleExp K)
      (transportParams hL (taylorBranchParams d s M m (e i).1 (e i).2) (fun _ ↦ rfl)))
    (fun _ ↦ (castDepthArch_zero hL _).trans (taylorBranchArch_zero d s M m))
    (fun _ ↦ (castDepthArch_last hL _).trans (taylorBranchArch_last d s M m))

private lemma holderApproxDepth_eq_raw (d s : ℕ) (K : ℝ) (M m : ℕ) :
    (0 + 1 + hatGridDepth M + prodUnitDepth (d + s) m + 1) + 1 +
      (holderApproxScaleExp K + 1 + (1 + 1 + holderApproxScaleExp K)) =
      holderApproxDepth d s K M m := by rw [holderApproxDepth]

private lemma holderApproxSumBridge (d s K_exp M m : ℕ) :
    holderApproxSumArch d s M m (Fin.last (0 + 1 + hatGridDepth M + prodUnitDepth (d + s) m + 2)) =
      compArch (scaleByTwoPowArch 1 K_exp) (affine1DUnifArch K_exp) 0 :=
  (sumFinArch_last _ fun _ ↦ (castDepthArch_last _ _).trans (taylorBranchArch_last d s M m)).trans
    ((compArch_lt _ _ (Nat.zero_le _)).trans (scaleByTwoPowArch_zero 1 K_exp)).symm

private def holderApproxRaw (d s : ℕ) (K : ℝ) (M m : ℕ) (f : (Fin d → ℝ) → ℝ) :
    Params ((0 + 1 + hatGridDepth M + prodUnitDepth (d + s) m + 1) + 1 +
        (holderApproxScaleExp K + 1 + (1 + 1 + holderApproxScaleExp K)))
      (compArch (holderApproxSumArch d s M m)
        (compArch (scaleByTwoPowArch 1 (holderApproxScaleExp K))
          (affine1DUnifArch (holderApproxScaleExp K)))) :=
  compParams (holderApproxSumParams d s K M m f)
    (compParams (scaleByTwoPowParams 1 (holderApproxScaleExp K))
      (clipIccParamsUnif (holderApproxScaleExp K) (-K) K)
      ((scaleByTwoPowArch_last 1 _).trans (affine1DUnifArch_zero _).symm))
    (holderApproxSumBridge d s (holderApproxScaleExp K) M m)

private lemma holderApproxRaw_eq (d s : ℕ) (K : ℝ) (M m : ℕ)
    (j : Fin (holderApproxDepth d s K M m + 2)) :
    castDepthArch (holderApproxDepth_eq_raw d s K M m)
      (compArch (holderApproxSumArch d s M m)
        (compArch (scaleByTwoPowArch 1 (holderApproxScaleExp K))
          (affine1DUnifArch (holderApproxScaleExp K)))) j = holderApproxArch d s K M m j := by
  rw [castDepthArch_eq_finCast]; cases j using Fin.cases with
  | zero => exact (compArch_lt _ _ (Nat.zero_le _)).trans (sumFinArch_zero _)
  | succ k => dsimp only [holderApproxArch]; rw [Fin.cases_succ]; exact congrArg _ (Fin.ext rfl)

/-- Uniform-architecture ReLU network approximating `f` on `unitCubeSet d` via degree-`s`
partition-of-unity local Taylor polynomials, clipped to `[-K, K]`. -/
def holderApproxParams (d s : ℕ) (K : ℝ) (M m : ℕ) (f : (Fin d → ℝ) → ℝ) :
    Params (holderApproxDepth d s K M m) (holderApproxArch d s K M m) :=
  transportParams (holderApproxDepth_eq_raw d s K M m) (holderApproxRaw d s K M m f)
    (holderApproxRaw_eq d s K M m)

private lemma eval_holderApproxParams (d s : ℕ) {K : ℝ} (hK : 0 ≤ K) (M m : ℕ)
    (f : (Fin d → ℝ) → ℝ) (z : Fin d → ℝ) :
    eval (holderApproxParams d s K M m f) z 0 = max (-K) (min K (∑ p : BranchIdx d s M,
      taylorTermCoeff f (taylorGridPoint d M p.1) p.2 *
        eval (taylorBranchParams d s M m p.1 p.2) (castVec (taylorBranchArch_zero d s M m).symm z)
          (Fin.cast (taylorBranchArch_last d s M m).symm 0))) := by
  let kC := holderApproxScaleExp K
  have hL : taylorBranchDepth d s M m = 0 + 1 + hatGridDepth M + prodUnitDepth (d + s) m + 1 := by
    rw [taylorBranchDepth_def]; omega
  have hl_sum : holderApproxSumArch d s M m
      (Fin.last (0 + 1 + hatGridDepth M + prodUnitDepth (d + s) m + 2)) = 1 :=
    sumFinArch_last _ fun _ ↦ (castDepthArch_last hL _).trans (taylorBranchArch_last d s M m)
  change eval (holderApproxParams d s K M m f) (castVec (holderApproxArch_zero d s K M m).symm z)
    (Fin.cast (holderApproxArch_last d s K M m).symm 0) = _
  rw [holderApproxParams, eval_transportParams _ _ _ ((holderApproxArch_zero d s K M m).trans
      ((compArch_lt _ _ (Nat.zero_le _)).trans (sumFinArch_zero _)).symm)
      ((holderApproxArch_last d s K M m).trans ((compArch_last _ _).trans
        ((compArch_last _ _).trans (affine1DUnifArch_last kC))).symm),
    holderApproxRaw, eval_comp_apply, eval_comp_apply, eval_clipIccParamsUnif (by linarith)]
  congr 2; rw [castVec_apply, eval_scaleByTwoPowParams_apply, castVec_apply, castVec_apply,
    holderApproxSumParams]
  let e := (Fintype.equivFin (BranchIdx d s M)).symm
  change (2 : ℝ) ^ kC * eval (sumFinParams _ _ _) (castVec (compArch_zero _ _) _)
      (Fin.cast hl_sum.symm 0) = _
  rw [eval_sumFinParams_apply, Finset.mul_sum, ← Fintype.sum_equiv e _ fun p ↦ _]
  intro i
  rw [eval_scaleOutputParams, Pi.smul_apply, smul_eq_mul, eval_transportParams hL _ (fun _ ↦ rfl)
    (castDepthArch_zero hL _) (castDepthArch_last hL _), ← mul_assoc]
  have h2ne : (2 : ℝ) ^ kC ≠ 0 := by positivity
  rw [show (2 : ℝ) ^ kC * (taylorTermCoeff f (taylorGridPoint d M (e i).1)
    (e i).2 / (2 : ℝ) ^ kC) = taylorTermCoeff f (taylorGridPoint d M (e i).1) (e i).2 by
      field_simp [h2ne]]
  congr 2

/-- `holderApproxParams` is `1`-weight-bounded whenever all Taylor monomial coefficients are
bounded in absolute value by `K` (and `0 ≤ K`). -/
theorem isWeightBounded_holderApproxParams_of_bound (d s : ℕ) {K : ℝ} (hK : 0 ≤ K) (M m : ℕ)
    {f : (Fin d → ℝ) → ℝ} (hcoeff : ∀ a (idx : TaylorTermIdx d s),
      |taylorTermCoeff f (taylorGridPoint d M a) idx| ≤ K) :
    IsWeightBounded (holderApproxParams d s K M m f) 1 := by
  set kC := holderApproxScaleExp K; rw [holderApproxParams]
  refine isWeightBounded_transportParams _ _ (isWeightBounded_compParams _ zero_le_one
    (isWeightBounded_sumFinParams zero_le_one _ _ fun i ↦ ?_)
    (isWeightBounded_compParams _ zero_le_one (isWeightBounded_scaleByTwoPowParams 1 kC)
      (isWeightBounded_clipIccParamsUnif
        (by rw [abs_neg, abs_of_nonneg hK]; exact le_two_pow_holderApproxScaleExp K)
        (by rw [abs_of_nonneg hK]; exact le_two_pow_holderApproxScaleExp K))))
  set p := (Fintype.equivFin (BranchIdx d s M)).symm i
  refine isWeightBounded_scaleOutputParams ?_ (isWeightBounded_transportParams _ _
    (isWeightBounded_taylorBranchParams d s M m p.1 p.2))
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ kC := by positivity
  rw [abs_div, abs_of_pos h2pos]
  exact (div_le_one h2pos).mpr ((hcoeff p.1 p.2).trans (le_two_pow_holderApproxScaleExp K))

/-- For `f ∈ IsHolderBall d β K (openBox d 0 1)` and `1 ≤ M`, `holderApproxParams` is
`1`-weight-bounded. -/
theorem isWeightBounded_holderApproxParams (d : ℕ) {β K : ℝ} {f : (Fin d → ℝ) → ℝ}
    (hf : IsHolderBall d β K (openBox d 0 1) f) {M : ℕ} (hM : 1 ≤ M) (m : ℕ) :
    IsWeightBounded (holderApproxParams d (holderOrder β) K M m f) 1 :=
  isWeightBounded_holderApproxParams_of_bound d (holderOrder β)
    (hf.nonneg_radius (nonempty_openBox zero_lt_one)) M m fun a idx ↦
      abs_taylorTermCoeff_le_of_isHolderBall hf (taylorGridPoint_mem_openBox hM a) idx

/-- Global range bound: `eval (holderApproxParams d s K M m f) z i ∈ Set.Icc (-K) K`
when `0 ≤ K`. -/
theorem eval_holderApproxParams_mem_Icc (d s : ℕ) {K : ℝ} (hK : 0 ≤ K) (M m : ℕ)
    (f : (Fin d → ℝ) → ℝ) (z : Fin (holderApproxArch d s K M m 0) → ℝ)
    (i : Fin (holderApproxArch d s K M m (Fin.last (holderApproxDepth d s K M m + 1)))) :
    eval (holderApproxParams d s K M m f) z i ∈ Set.Icc (-K) K := by
  obtain rfl : i = 0 := Fin.ext (Nat.lt_one_iff.mp (lt_of_lt_of_eq i.isLt
    (holderApproxArch_last d s K M m)))
  let z' : Fin d → ℝ := z; change eval (holderApproxParams d s K M m f) z' 0 ∈ _
  rw [eval_holderApproxParams d s hK M m f z']
  exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

/-- Total sparsity bound for `holderApproxParams d s K M m f`. -/
theorem totalSparsity_holderApproxParams_le (d s : ℕ) (K : ℝ) (M m : ℕ) (f : (Fin d → ℝ) → ℝ) :
    totalSparsity (holderApproxParams d s K M m f) ≤ holderApproxSparsityBound d s K M m := by
  set kC := holderApproxScaleExp K; set kM := Nat.clog 2 (max M 1)
  rw [holderApproxParams, totalSparsity_transportParams]; dsimp only [holderApproxRaw]
  have hc := totalSparsity_compParams_le (holderApproxSumParams d s K M m f)
    (compParams (scaleByTwoPowParams 1 kC) (clipIccParamsUnif kC (-K) K)
      ((scaleByTwoPowArch_last 1 kC).trans (affine1DUnifArch_zero kC).symm))
    (holderApproxSumBridge d s kC M m)
  have hsum : totalSparsity (holderApproxSumParams d s K M m f) ≤
      (M + 1) ^ d * ((s + 1) * (2 * d + 1) ^ s) * (102800 * (d + s + 1) ^ 4 * (kM + m + 1)) := by
    rw [holderApproxSumParams, totalSparsity_sumFinParams_eq]
    refine ((Finset.sum_le_sum (g := fun _ ↦ 102800 * (d + s + 1) ^ 4 * (kM + m + 1)) fun i _ ↦
      (totalSparsity_scaleOutputParams_le _ _).trans (by
        rw [totalSparsity_transportParams]
        exact totalSparsity_taylorBranchParams_le _ _ _ _ _ _)).trans_eq (by simp)).trans
      (Nat.mul_le_mul_right _ (card_branchIdx_le d s M))
  have htail : totalSparsity (compParams (scaleByTwoPowParams 1 kC) (clipIccParamsUnif kC (-K) K)
      ((scaleByTwoPowArch_last 1 kC).trans (affine1DUnifArch_zero kC).symm)) ≤ 96 * (kC + 1) := by
    have := totalSparsity_compParams_le (scaleByTwoPowParams 1 kC) (clipIccParamsUnif kC (-K) K)
      ((scaleByTwoPowArch_last 1 kC).trans (affine1DUnifArch_zero kC).symm)
    have := totalSparsity_scaleByTwoPowParams_le 1 kC
    have := totalSparsity_clipIccParamsUnif_le kC (-K) K; omega
  have h192 : 192 * (kC + 1) ≤
      192 * (kC + 1) * ((s + 1) * (2 * d + 1) ^ s * (M + 1) ^ d * (kM + m + 1)) :=
    Nat.le_mul_of_pos_right _ (Nat.mul_pos (prod_idx_pos d s M) (Nat.succ_pos _))
  rw [holderApproxSparsityBound]; nlinarith [hc, hsum, htail, h192]

/-- Hidden sparsity bound for `holderApproxParams d s K M m f`. -/
theorem hiddenSparsity_holderApproxParams_le (d s : ℕ) (K : ℝ) (M m : ℕ) (f : (Fin d → ℝ) → ℝ) :
    hiddenSparsity (holderApproxParams d s K M m f) ≤ holderApproxSparsityBound d s K M m :=
  (hiddenSparsity_le_totalSparsity _).trans (totalSparsity_holderApproxParams_le d s K M m f)

private lemma abs_clip_sub_le {lo hi w x : ℝ} (hw : w ∈ Set.Icc lo hi) :
    |max lo (min hi x) - w| ≤ |x - w| := by
  obtain ⟨_, _⟩ := hw; simp only [abs, min_def, max_def]; split_ifs <;> linarith

/-- Uniform approximation error of `holderApproxParams` on `unitCubeSet d`. -/
theorem abs_eval_holderApproxParams_sub_le {d : ℕ} {β K : ℝ} {f : (Fin d → ℝ) → ℝ}
    (hf : IsHolderBall d β K (openBox d 0 1) f) {M : ℕ} (hM : 1 ≤ M) (m : ℕ)
    {z : Fin d → ℝ} (hz : z ∈ unitCubeSet d) :
    |eval (holderApproxParams d (holderOrder β) K M m f) z 0 - boxExtend d 0 1 f z| ≤
      K * ((holderOrder β).factorial : ℝ)⁻¹ * (M : ℝ) ^ (-β) +
        (2 : ℝ) ^ d * ((holderOrder β + 1 : ℕ) : ℝ) * ((2 * d + 1 : ℕ) : ℝ) ^ holderOrder β *
          K * ((d + holderOrder β : ℕ) : ℝ) * (4⁻¹ : ℝ) ^ (m + 1) := by
  have hK0 : 0 ≤ K := hf.nonneg_radius (nonempty_openBox zero_lt_one)
  have hβ : 0 < β := ((isHolderBall_iff _ _ _ _ _).mp hf).1; set s := holderOrder β
  have hz_closed : z ∈ closedBox d 0 1 := by rwa [closedBox_zero_one_eq_unitCubeSet]
  rw [eval_holderApproxParams d s hK0 M m f z]
  refine (abs_clip_sub_le (abs_le.mp (hf.abs_boxExtend_le zero_lt_one hz_closed))).trans ?_
  have hsum_active : ∑ p : BranchIdx d s M, taylorTermCoeff f (taylorGridPoint d M p.1) p.2 *
        eval (taylorBranchParams d s M m p.1 p.2) (castVec (taylorBranchArch_zero d s M m).symm z)
          (Fin.cast (taylorBranchArch_last d s M m).symm 0) =
      ∑ a ∈ activePouSet d M z, ∑ idx : TaylorTermIdx d s, taylorTermCoeff f
        (taylorGridPoint d M a) idx * eval (taylorBranchParams d s M m a idx)
          (castVec (taylorBranchArch_zero d s M m).symm z)
          (Fin.cast (taylorBranchArch_last d s M m).symm 0) := by
    rw [Fintype.sum_prod_type]
    exact (Finset.sum_subset (Finset.subset_univ _) fun a _ ha ↦ Finset.sum_eq_zero fun idx _ ↦
      by rw [eval_taylorBranchParams_eq_zero_of_not_mem_activePouSet d s M m ha, mul_zero]).symm
  have hpou : boxExtend d 0 1 f z =
      ∑ a ∈ activePouSet d M z, pouExact d M a z * boxExtend d 0 1 f z := by
    rw [← Finset.sum_mul, sum_activePouSet_pouExact_eq_one hM hz, one_mul]
  let poly := fun a : Fin d → Fin (M + 1) ↦ ∑ k ∈ Finset.range (s + 1),
    (k.factorial : ℝ)⁻¹ * iteratedFDeriv ℝ k f (taylorGridPoint d M a)
      (fun _ ↦ z - taylorGridPoint d M a)
  have hpoly : ∀ a, pouExact d M a z * poly a = ∑ idx : TaylorTermIdx d s, taylorTermCoeff f
      (taylorGridPoint d M a) idx * (pouExact d M a z * taylorMonomialProd idx.2.1 idx.2.2 z) :=
    fun a ↦ by
      dsimp only [poly]; rw [sum_taylorTermCoeff_mul_prod, Finset.mul_sum]; congr; ext; ring
  rw [hsum_active, show ∑ a ∈ activePouSet d M z, ∑ idx : TaylorTermIdx d s,
        taylorTermCoeff f (taylorGridPoint d M a) idx * eval (taylorBranchParams d s M m a idx)
          (castVec (taylorBranchArch_zero d s M m).symm z)
          (Fin.cast (taylorBranchArch_last d s M m).symm 0) - boxExtend d 0 1 f z =
      (∑ a ∈ activePouSet d M z, pouExact d M a z * (poly a - boxExtend d 0 1 f z)) +
        ∑ a ∈ activePouSet d M z, ∑ idx : TaylorTermIdx d s, taylorTermCoeff f
          (taylorGridPoint d M a) idx * (eval (taylorBranchParams d s M m a idx)
            (castVec (taylorBranchArch_zero d s M m).symm z)
            (Fin.cast (taylorBranchArch_last d s M m).symm 0) -
            pouExact d M a z * taylorMonomialProd idx.2.1 idx.2.2 z) by
      conv_lhs => rw [hpou]
      simp_rw [← Finset.sum_sub_distrib, mul_sub, hpoly, Finset.sum_sub_distrib]; ring]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum (g := fun a ↦
      pouExact d M a z * (K * (s.factorial : ℝ)⁻¹ * (M : ℝ) ^ (-β))) fun a ha ↦ ?_).trans
      (by rw [← Finset.sum_mul, sum_activePouSet_pouExact_eq_one hM hz, one_mul]))
    rw [abs_mul, abs_of_nonneg (pouExact_nonneg d M a z)]
    refine mul_le_mul_of_nonneg_left ?_ (pouExact_nonneg d M a z); rw [abs_sub_comm]
    have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
    have hdist : ‖z - taylorGridPoint d M a‖ ^ β ≤ (M : ℝ) ^ (-β) :=
      (Real.rpow_le_rpow (norm_nonneg _) (norm_sub_taylorGridPoint_le hM hz ha) hβ.le).trans_eq
        (by rw [Real.inv_rpow hMpos.le, Real.rpow_neg hMpos.le])
    exact ((hf.taylor_remainder_boxExtend zero_lt_one (taylorGridPoint_mem_openBox hM a)
      hz_closed).trans (mul_le_mul_of_nonneg_left hdist (by positivity))).trans_eq (by ring)
  · have hcard : (Fintype.card (TaylorTermIdx d s) : ℝ) ≤
        ((s + 1 : ℕ) : ℝ) * ((2 * d + 1 : ℕ) : ℝ) ^ s := by
      exact_mod_cast card_taylorTermIdx_le d s
    have hact : ((activePouSet d M z).card : ℝ) ≤ (2 : ℝ) ^ d := by
      exact_mod_cast activePouSet_card_le d M z
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum (g := fun _ ↦
      ((s + 1 : ℕ) : ℝ) * ((2 * d + 1 : ℕ) : ℝ) ^ s * K * ((d + s : ℕ) : ℝ) *
      (4⁻¹ : ℝ) ^ (m + 1)) fun a _ ↦ ?_).trans ?_)
    · refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum (g := fun _ ↦
        K * (((d + s : ℕ) : ℝ) * (4⁻¹ : ℝ) ^ (m + 1))) fun idx _ ↦ by
          rw [abs_mul]; exact mul_le_mul (abs_taylorTermCoeff_le_of_isHolderBall hf
            (taylorGridPoint_mem_openBox hM a) idx)
            (abs_eval_taylorBranchParams_sub_le d s M m a idx hz _) (abs_nonneg _) hK0).trans ?_)
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      exact (mul_le_mul_of_nonneg_right hcard (by positivity)).trans_eq (by ring)
    · rw [Finset.sum_const, nsmul_eq_mul]
      exact (mul_le_mul_of_nonneg_right hact (by positivity)).trans_eq (by ring)

/-- Existential ReLU approximation theorem for `IsHolderBall d β K (openBox d 0 1)` on
`unitCubeSet d`. -/
theorem exists_networkClass_approx_holder_unitCube (d : ℕ) {β K : ℝ} (_hβ : 0 < β) (hK : 0 ≤ K)
    (M m : ℕ) (hM : 1 ≤ M) :
    1 ≤ holderApproxDepth d (holderOrder β) K M m ∧
    holderApproxDepth d (holderOrder β) K M m ≤
      (7 * (d + holderOrder β + 1) + 2 * holderApproxScaleExp K + 12) *
        (Nat.clog 2 (max M 1) + m + 1) ∧
    (∀ j, holderApproxArch d (holderOrder β) K M m j ≤
      52 * (d + holderOrder β + 1) * (holderOrder β + 1) * (2 * d + 1) ^ holderOrder β *
        (M + 1) ^ d) ∧
    holderApproxSparsityBound d (holderOrder β) K M m ≤
      (205600 * (d + holderOrder β + 1) ^ 4 + 192 * (holderApproxScaleExp K + 1)) *
        (holderOrder β + 1) * (2 * d + 1) ^ holderOrder β * (M + 1) ^ d *
        (Nat.clog 2 (max M 1) + m + 1) ∧
    ∀ f, IsHolderBall d β K (openBox d 0 1) f →
      ∃ g ∈ networkClass (holderApproxDepth d (holderOrder β) K M m)
          (holderApproxArch d (holderOrder β) K M m)
          (holderApproxSparsityBound d (holderOrder β) K M m) K,
        ∀ z ∈ unitCubeSet d,
          |g z 0 - boxExtend d 0 1 f z| ≤ K * (((holderOrder β).factorial : ℝ)⁻¹ +
            (2 : ℝ) ^ d * ((holderOrder β + 1 : ℕ) : ℝ) * ((2 * d + 1 : ℕ) : ℝ) ^ holderOrder β *
              ((d + holderOrder β : ℕ) : ℝ)) * ((M : ℝ) ^ (-β) + (4⁻¹ : ℝ) ^ (m + 1)) := by
  set s := holderOrder β
  refine ⟨one_le_holderApproxDepth d s K M m, holderApproxDepth_le d s K M m,
    holderApproxArch_le d s K M m, le_rfl, fun f hf ↦ ?_⟩
  refine ⟨eval (holderApproxParams d s K M m f), ⟨holderApproxParams d s K M m f, rfl,
      isWeightBounded_holderApproxParams d hf hM m,
      hiddenSparsity_holderApproxParams_le d s K M m f,
      fun z i ↦ abs_le.mpr (eval_holderApproxParams_mem_Icc d s hK M m f z i)⟩,
    fun z hz ↦ (abs_eval_holderApproxParams_sub_le hf hM m hz).trans ?_⟩
  convert err_combine_le hK (inv_nonneg.mpr (Nat.cast_nonneg s.factorial))
    (by positivity : 0 ≤ (2 : ℝ) ^ d * ((s + 1 : ℕ) : ℝ) * ((2 * d + 1 : ℕ) : ℝ) ^ s *
      ((d + s : ℕ) : ℝ)) (β := β) M m using 1; ring

end UnitCubeApprox

/-! ### 2. Affine Box Extension `[a, b]^d` and Cutoff Approximation -/
section BoxApprox

/-- Rescaling identity relating `boxExtend d a b f` on `closedBox d a b` to
`boxExtend d 0 1 (f ∘ affineFromUnit d a b)` on `unitCubeSet d`. -/
theorem boxExtend_affineFromUnit {d : ℕ} {β K a b : ℝ} {f : (Fin d → ℝ) → ℝ}
    (hab : a < b) (hf : IsHolderBall d β K (openBox d a b) f) {z : Fin d → ℝ}
    (hz : z ∈ closedBox d a b) :
    boxExtend d a b f z = boxExtend d 0 1 (f ∘ affineFromUnit d a b) (affineToUnit d a b z) := by
  have hu : affineToUnit d a b z ∈ closedBox d 0 1 := by
    rw [closedBox_zero_one_eq_unitCubeSet]; exact mapsTo_affineToUnit_closedBox hab hz
  have ht_aff : ContinuousAt (affineFromUnit d a b) (affineToUnit d a b z) :=
    continuousAt_pi.mpr fun i ↦ by
      simp_rw [affineFromUnit_apply]; exact continuousAt_const.add (continuousAt_const.mul
        (continuousAt_apply i _))
  have ht_map : Tendsto (affineFromUnit d a b) (𝓝[openBox d 0 1] affineToUnit d a b z)
      (𝓝[openBox d a b] z) := tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
    (by simpa [affineFromUnit_affineToUnit hab.ne z] using
      ht_aff.tendsto.mono_left nhdsWithin_le_nhds)
    (eventually_nhdsWithin_of_forall fun _ hu ↦ mapsTo_affineFromUnit_openBox hab hu)
  have hne : (𝓝[openBox d 0 1] affineToUnit d a b z).NeBot := by
    rw [← mem_closure_iff_nhdsWithin_neBot, closure_openBox zero_lt_one]; exact hu
  exact tendsto_nhds_unique ((hf.tendsto_boxExtend hab hz).comp ht_map)
    ((hf.rescale_to_unit hab).tendsto_boxExtend zero_lt_one hu)

/-- Rescaled Hölder radius `K * (max 1 (2 * K)) ^ (s + 1)` covering `[a, b]^d ⊆ [-K, K]^d`. -/
@[expose] def rescaledHolderRadius (K : ℝ) (s : ℕ) : ℝ := K * (max 1 (2 * K)) ^ (s + 1)

/-- `0 ≤ rescaledHolderRadius K s` whenever `0 ≤ K`. -/
theorem rescaledHolderRadius_nonneg {K : ℝ} (hK : 0 ≤ K) (s : ℕ) :
    0 ≤ rescaledHolderRadius K s :=
  mul_nonneg hK (pow_nonneg (zero_le_one.trans (le_max_left _ _)) _)

/-- `K ≤ rescaledHolderRadius K s` whenever `0 ≤ K`. -/
theorem le_rescaledHolderRadius {K : ℝ} (hK : 0 ≤ K) (s : ℕ) :
    K ≤ rescaledHolderRadius K s :=
  (mul_one K).symm.trans_le (mul_le_mul_of_nonneg_left (one_le_pow₀ (le_max_left _ _)) hK)

/-- Doubling exponent for affine rescaling from `[a, b]` (`b - a > δ_scale`, `|a|, |b| ≤ K`)
to `[0, 1]`. -/
@[expose] def holderBoxAffExp (K δ_scale : ℝ) : ℕ :=
  Nat.clog 2 (Nat.ceil (max δ_scale⁻¹ (K * δ_scale⁻¹)) + 1)

private lemma le_two_pow_holderBoxAffExp {K δ_scale : ℝ} :
    δ_scale⁻¹ ≤ (2 : ℝ) ^ holderBoxAffExp K δ_scale ∧
      K * δ_scale⁻¹ ≤ (2 : ℝ) ^ holderBoxAffExp K δ_scale := by
  have h1 : max δ_scale⁻¹ (K * δ_scale⁻¹) ≤
      ((Nat.ceil (max δ_scale⁻¹ (K * δ_scale⁻¹)) + 1 : ℕ) : ℝ) := by
    push_cast; linarith [Nat.le_ceil (max δ_scale⁻¹ (K * δ_scale⁻¹))]
  have h2 : Nat.ceil (max δ_scale⁻¹ (K * δ_scale⁻¹)) + 1 ≤ 2 ^ holderBoxAffExp K δ_scale :=
    Nat.le_pow_clog (by decide) _
  have hmax : max δ_scale⁻¹ (K * δ_scale⁻¹) ≤ (2 : ℝ) ^ holderBoxAffExp K δ_scale :=
    h1.trans (by exact_mod_cast h2)
  exact ⟨(le_max_left _ _).trans hmax, (le_max_right _ _).trans hmax⟩

/-- Uniform depth of the general closed-box Hölder approximator. -/
@[expose] def holderBoxDepth (d s : ℕ) (K : ℝ) (k_aff M m : ℕ) : ℕ :=
  ((0 + 1 + (1 + 1 + k_aff)) + 1 + holderApproxDepth d s (rescaledHolderRadius K s) M m) + 1 +
    (1 + 1 + holderApproxScaleExp K)

/-- `1 ≤ holderBoxDepth d s K k_aff M m` for all parameters. -/
theorem one_le_holderBoxDepth (d s : ℕ) (K : ℝ) (k_aff M m : ℕ) :
    1 ≤ holderBoxDepth d s K k_aff M m := by rw [holderBoxDepth]; omega

/-- Explicit upper bound on `holderBoxDepth d s K k_aff M m`. -/
theorem holderBoxDepth_le (d s : ℕ) (K : ℝ) (k_aff M m : ℕ) :
    holderBoxDepth d s K k_aff M m ≤
      (7 * (d + s + 1) + 2 * holderApproxScaleExp (rescaledHolderRadius K s) +
        holderApproxScaleExp K + k_aff + 19) * (Nat.clog 2 (max M 1) + m + 1) := by
  have := holderApproxDepth_le d s (rescaledHolderRadius K s) M m
  rw [holderBoxDepth]; nlinarith [show 1 ≤ Nat.clog 2 (max M 1) + m + 1 by omega]

/-- Additive-in-`k_aff` sharp upper bound on `holderBoxDepth d s K k_aff M m`. -/
theorem holderBoxDepth_le_add (d s : ℕ) (K : ℝ) (k_aff M m : ℕ) :
    holderBoxDepth d s K k_aff M m ≤
      (7 * (d + s + 1) + 2 * holderApproxScaleExp (rescaledHolderRadius K s) + 12) *
        (Nat.clog 2 (max M 1) + m + 1) + k_aff + holderApproxScaleExp K + 7 := by
  have := holderApproxDepth_le d s (rescaledHolderRadius K s) M m
  rw [holderBoxDepth]; omega

private abbrev affineBankArch (d k_aff : ℕ) : Fin (0 + 1 + (1 + 1 + k_aff) + 2) → ℕ :=
  parallelFinArch d fun _ : Fin d ↦ compArch ![d, 1] (affine1DUnifArch k_aff)

private lemma affineBankArch_last (d k_aff : ℕ) :
    affineBankArch d k_aff (Fin.last (0 + 1 + (1 + 1 + k_aff) + 1)) = d := by
  rw [show (Fin.last (0 + 1 + (1 + 1 + k_aff) + 1) : Fin _) =
    (Fin.last (0 + 1 + (1 + 1 + k_aff))).succ from rfl, affineBankArch, parallelFinArch_succ]
  simp [compArch_last, affine1DUnifArch_last]

private lemma affineBankArch_le (d k_aff : ℕ) (j : Fin (0 + 1 + (1 + 1 + k_aff) + 2)) :
    affineBankArch d k_aff j ≤ 4 * d := by
  dsimp only [affineBankArch]; cases j using Fin.cases with
  | zero => rw [parallelFinArch_zero]; omega
  | succ r =>
    rw [parallelFinArch_succ, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    have hbr : compArch ![d, 1] (affine1DUnifArch k_aff) r.succ ≤ 4 := by
      obtain ⟨rv, hrv⟩ := r; rcases eq_or_ne rv 0 with rfl | hr0
      · rw [show (⟨0, hrv⟩ : Fin _).succ = ⟨1, by omega⟩ from Fin.ext rfl, compArch_mid,
          affine1DUnifArch_zero]; decide
      · rw [show (⟨rv, hrv⟩ : Fin _).succ = ⟨0 + 1 + rv, by omega⟩ from Fin.ext (by simp; omega),
          compArch_right _ _ (by omega) (by omega)]; exact affine1DUnifArch_le k_aff _
    exact (Nat.mul_le_mul_left d hbr).trans_eq (Nat.mul_comm d 4)

/-- Uniform architecture profile for the general closed-box Hölder approximator, matching
width `d` at input, `1` at output, and at least `4` in every hidden layer. -/
@[expose] def holderBoxArch (d s : ℕ) (K : ℝ) (k_aff M m : ℕ) :
    Fin (holderBoxDepth d s K k_aff M m + 2) → ℕ :=
  fun j ↦ if j.val = 0 then d else if j.val = holderBoxDepth d s K k_aff M m + 1 then 1
    else max (compArch (compArch (parallelFinArch d fun _ : Fin d ↦
        compArch ![d, 1] (affine1DUnifArch k_aff))
      (holderApproxArch d s (rescaledHolderRadius K s) M m))
      (affine1DUnifArch (holderApproxScaleExp K)) j) 4

/-- Input width of `holderBoxArch` equals `d`. -/
@[simp, grind =] theorem holderBoxArch_zero (d s : ℕ) (K : ℝ) (k_aff M m : ℕ) :
    holderBoxArch d s K k_aff M m 0 = d := rfl

/-- Output width of `holderBoxArch` equals `1`. -/
@[simp, grind =] theorem holderBoxArch_last (d s : ℕ) (K : ℝ) (k_aff M m : ℕ) :
    holderBoxArch d s K k_aff M m (Fin.last (holderBoxDepth d s K k_aff M m + 1)) = 1 := by
  simp [holderBoxArch]

/-- Output width of `holderBoxArch` is nonzero. -/
instance instNeZeroHolderBoxArchLast (d s : ℕ) (K : ℝ) (k_aff M m : ℕ) :
    NeZero (holderBoxArch d s K k_aff M m (Fin.last (holderBoxDepth d s K k_aff M m + 1))) :=
  ⟨by rw [holderBoxArch_last]; exact Nat.one_ne_zero⟩

/-- Every layer width of `holderBoxArch d s K k_aff M m` is at most
`52 * (d + s + 1) * (s + 1) * (2 * d + 1) ^ s * (M + 1) ^ d`. -/
theorem holderBoxArch_le (d s : ℕ) (K : ℝ) (k_aff M m : ℕ)
    (j : Fin (holderBoxDepth d s K k_aff M m + 2)) :
    holderBoxArch d s K k_aff M m j ≤
      52 * (d + s + 1) * (s + 1) * (2 * d + 1) ^ s * (M + 1) ^ d := by
  have hp1 := prod_idx_pos d s M
  have h52 : 52 ≤ 52 * (d + s + 1) := Nat.le_mul_of_pos_right 52 (Nat.succ_pos _)
  have hB1 : 4 * d ≤ 52 * (d + s + 1) * (s + 1) * (2 * d + 1) ^ s * (M + 1) ^ d := by
    have : 4 * d ≤ 52 * (d + s + 1) := by omega
    nlinarith
  have hB2 : 4 ≤ 52 * (d + s + 1) * (s + 1) * (2 * d + 1) ^ s * (M + 1) ^ d := by nlinarith
  have hraw := compArch_le_of_le (compArch_le_of_le
      (fun t ↦ (affineBankArch_le d k_aff t).trans hB1) (by rw [holderApproxArch_zero]; omega)
      (holderApproxArch_le d s (rescaledHolderRadius K s) M m))
    (by rw [affine1DUnifArch_zero]; omega) (fun t ↦ (affine1DUnifArch_le _ t).trans hB2) j
  dsimp only [holderBoxArch]; split_ifs <;> [nlinarith; nlinarith; exact max_le hraw hB2]

/-- Explicit sparsity bound for the general closed-box Hölder approximator. -/
def holderBoxSparsityBound (d s : ℕ) (K : ℝ) (k_aff M m : ℕ) : ℕ :=
  4 * holderApproxSparsityBound d s (rescaledHolderRadius K s) M m +
    264 * d * (k_aff + 1) + 128 * (holderApproxScaleExp K + 1) +
    4 * holderBoxDepth d s K k_aff M m

/-- Polynomial-in-`(M + 1)^d * (log M + m)` upper bound for `holderBoxSparsityBound`. -/
theorem holderBoxSparsityBound_le (d s : ℕ) (K : ℝ) (k_aff M m : ℕ) :
    holderBoxSparsityBound d s K k_aff M m ≤
      (4 * (205600 * (d + s + 1) ^ 4 +
        192 * (holderApproxScaleExp (rescaledHolderRadius K s) + 1)) * (s + 1) * (2 * d + 1) ^ s +
        264 * d * (k_aff + 1) + 128 * (holderApproxScaleExp K + 1) +
        4 * (7 * (d + s + 1) + 2 * holderApproxScaleExp (rescaledHolderRadius K s) +
          holderApproxScaleExp K + k_aff + 19)) * (M + 1) ^ d * (Nat.clog 2 (max M 1) + m + 1) := by
  set kM := Nat.clog 2 (max M 1); have hpos : 0 < (M + 1) ^ d := by positivity
  have h1 : 1 ≤ (M + 1) ^ d * (kM + m + 1) := Nat.mul_pos hpos (Nat.succ_pos _)
  have hdep := Nat.mul_le_mul_left 4 ((holderBoxDepth_le d s K k_aff M m).trans
    (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left (kM + m + 1) hpos)))
  have := Nat.le_mul_of_pos_right (264 * d * (k_aff + 1)) h1
  have := Nat.le_mul_of_pos_right (128 * (holderApproxScaleExp K + 1)) h1
  rw [holderBoxSparsityBound, holderApproxSparsityBound]; linarith

/-- Additive-in-`k_aff` upper bound for `holderBoxSparsityBound d s K k_aff M m`. -/
theorem holderBoxSparsityBound_le_add (d s : ℕ) (K : ℝ) (k_aff M m : ℕ) :
    holderBoxSparsityBound d s K k_aff M m ≤
      (4 * (205600 * (d + s + 1) ^ 4 +
          192 * (holderApproxScaleExp (rescaledHolderRadius K s) + 1)) * (s + 1) * (2 * d + 1) ^ s +
        4 * (7 * (d + s + 1) + 2 * holderApproxScaleExp (rescaledHolderRadius K s) + 12)) *
          (M + 1) ^ d * (Nat.clog 2 (max M 1) + m + 1) +
        (264 * d + 4) * (k_aff + 1) + 132 * (holderApproxScaleExp K + 1) + 28 := by
  have hpos : 0 < (M + 1) ^ d := by positivity
  have hdep := Nat.mul_le_mul_left 4 (holderBoxDepth_le_add d s K k_aff M m)
  have hmul : 4 * (7 * (d + s + 1) + 2 * holderApproxScaleExp (rescaledHolderRadius K s) + 12) *
      (Nat.clog 2 (max M 1) + m + 1) ≤
      4 * (7 * (d + s + 1) + 2 * holderApproxScaleExp (rescaledHolderRadius K s) + 12) *
        (M + 1) ^ d * (Nat.clog 2 (max M 1) + m + 1) := by
    rw [mul_assoc _ ((M + 1) ^ d)]
    exact Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ hpos)
  rw [holderBoxSparsityBound, holderApproxSparsityBound]; nlinarith

private abbrev boxRawArch (d s : ℕ) (K : ℝ) (k_aff M m : ℕ) :=
  compArch (compArch (affineBankArch d k_aff)
    (holderApproxArch d s (rescaledHolderRadius K s) M m))
    (affine1DUnifArch (holderApproxScaleExp K))

private lemma cast_rawArch_le (d s : ℕ) (K : ℝ) (k_aff M m : ℕ)
    (hL : (0 + 1 + (1 + 1 + k_aff)) + 1 + holderApproxDepth d s (rescaledHolderRadius K s) M m +
      1 + (1 + 1 + holderApproxScaleExp K) = holderBoxDepth d s K k_aff M m)
    (j : Fin (holderBoxDepth d s K k_aff M m + 2)) :
    castDepthArch hL (boxRawArch d s K k_aff M m) j ≤ holderBoxArch d s K k_aff M m j := by
  rw [castDepthArch_eq_finCast]; dsimp only [holderBoxArch, boxRawArch]; split_ifs with h0 h1
  · exact le_of_eq ((congrArg (compArch _ _) (Fin.ext (by simp [h0]))).trans ((compArch_lt _ _
      (Nat.zero_le _)).trans ((compArch_lt _ _ (Nat.zero_le _)).trans (parallelFinArch_zero _))))
  · exact le_of_eq ((congrArg (compArch _ _) (Fin.ext (by simp [h1, holderBoxDepth]))).trans
      ((compArch_last _ _).trans (affine1DUnifArch_last _)))
  · exact (le_of_eq (congrArg _ (Fin.ext rfl))).trans (le_max_left _ _)

private lemma boxConstBranch (d s : ℕ) (K : ℝ) (k_aff M m : ℕ) (c₀ : ℝ) (hc₀ : |c₀| ≤ K) :
    ∃ θ : Params (holderBoxDepth d s K k_aff M m) (holderBoxArch d s K k_aff M m),
      (∀ z : Fin d → ℝ, eval θ z 0 = c₀) ∧ IsWeightBounded θ 1 ∧
      hiddenSparsity θ ≤ holderBoxSparsityBound d s K k_aff M m := by
  let kK := holderApproxScaleExp K; have hkK2 : (0 : ℝ) < (2 : ℝ) ^ kK := by positivity
  let hbr : ![d, 1, 1] (Fin.last (1 + 1)) = scaleByTwoPowArch 1 kK 0 :=
    (scaleByTwoPowArch_zero 1 kK).symm
  let core := compParams (constParams d fun _ : Fin 1 ↦ c₀ * ((2 : ℝ) ^ kK)⁻¹)
    (scaleByTwoPowParams 1 kK) hbr
  let padLen := (0 + 1 + (1 + 1 + k_aff)) + 1 +
    holderApproxDepth d s (rescaledHolderRadius K s) M m + 1
  have hL : 1 + 1 + kK + padLen = holderBoxDepth d s K k_aff M m := by
    rw [holderBoxDepth]; dsimp [padLen]; omega
  have hcore_le : ∀ t : Fin (1 + 1 + kK + 2), t.val ≠ 0 →
      compArch ![d, 1, 1] (scaleByTwoPowArch 1 kK) t ≤ 4 := fun ⟨tv, htv⟩ ht0 ↦ by
    dsimp only at ht0; rcases lt_trichotomy tv 2 with hlt | heq | hgt
    · have : tv = 1 := by omega
      subst this; rw [compArch_lt _ _ (by omega)]; norm_num
    · rw [show (⟨tv, htv⟩ : Fin _) = ⟨1 + 1, by omega⟩ from Fin.ext heq, compArch_mid,
        scaleByTwoPowArch_zero]; norm_num
    · rw [show (⟨tv, htv⟩ : Fin _) = ⟨1 + 1 + (tv - 2), by omega⟩ from Fin.ext (by simp; omega),
        compArch_right _ _ (by omega) (by omega)]; exact scaleByTwoPowArch_le 1 kK _
  have hcore_last : compArch ![d, 1, 1] (scaleByTwoPowArch 1 kK) (Fin.last (1 + 1 + kK + 1)) = 1 :=
    (compArch_last _ _).trans (scaleByTwoPowArch_last 1 kK)
  have hpad0 := padArch_zero_idx (compArch ![d, 1, 1] (scaleByTwoPowArch 1 kK)) padLen
  have hpadl := (padArch_last (compArch ![d, 1, 1] (scaleByTwoPowArch 1 kK)) padLen).trans
    hcore_last
  have hq0 : castDepthArch hL (padArch (compArch ![d, 1, 1] (scaleByTwoPowArch 1 kK)) padLen) 0 =
      d := (castDepthArch_zero hL _).trans hpad0
  have hql : castDepthArch hL (padArch (compArch ![d, 1, 1] (scaleByTwoPowArch 1 kK)) padLen)
      (Fin.last (holderBoxDepth d s K k_aff M m + 1)) = 1 :=
    (castDepthArch_last hL _).trans hpadl
  have hle : ∀ j, castDepthArch hL (padArch (compArch ![d, 1, 1] (scaleByTwoPowArch 1 kK)) padLen)
      j ≤ holderBoxArch d s K k_aff M m j := fun j ↦ by
    dsimp only [holderBoxArch]; split_ifs with h0 h1
    · exact (congrArg _ (Fin.ext h0)).trans_le hq0.le
    · exact (congrArg _ (Fin.ext h1)).trans_le hql.le
    · refine le_trans ?_ (le_max_right _ _)
      rw [castDepthArch_eq_finCast]
      exact padArch_le_of_le (by decide) hcore_le hcore_last padLen ⟨j.val, by omega⟩
        (by simpa using h0)
  let θ := widenParams (transportParams hL (padDepth core padLen) (fun _ ↦ rfl)) hle
  refine ⟨θ, fun z ↦ ?_, isWeightBounded_widenParams _ zero_le_one
      (isWeightBounded_transportParams _ _ (isWeightBounded_padDepth _ le_rfl
        (isWeightBounded_compParams _ zero_le_one
          (isWeightBounded_constParams _ _ le_rfl fun _ ↦ abs_mul_inv_two_pow_le_one
            (hc₀.trans (le_two_pow_holderApproxScaleExp K)))
          (isWeightBounded_scaleByTwoPowParams 1 kK)))), ?_⟩
  · change eval θ (castVec (holderBoxArch_zero d s K k_aff M m).symm z)
      (Fin.cast (holderBoxArch_last d s K k_aff M m).symm 0) = _
    dsimp only [θ, core]; rw [eval_widen_apply _ _ (hq0.trans (holderBoxArch_zero _ _ _ _ _ _).symm)
        (hql.trans (holderBoxArch_last _ _ _ _ _ _).symm), eval_transportParams _ _ _
        (hq0.trans hpad0.symm) (hql.trans hpadl.symm), eval_pad_apply, eval_comp_apply,
      eval_scaleByTwoPowParams_apply, castVec_apply]
    trans (2 : ℝ) ^ kK * (c₀ * ((2 : ℝ) ^ kK)⁻¹)
    · congr 1; exact congrFun (eval_constParams d _ _) _
    · field_simp [hkK2.ne']
  · dsimp only [θ]; rw [hiddenSparsity_widenParams]
    refine (hiddenSparsity_le_totalSparsity _).trans ?_; rw [totalSparsity_transportParams]
    have hp := totalSparsity_padDepth_le core padLen
    have hc1 := totalSparsity_compParams_le (constParams d fun _ : Fin 1 ↦ c₀ * ((2 : ℝ) ^ kK)⁻¹)
      (scaleByTwoPowParams 1 kK) hbr
    have := totalSparsity_const1_le (d := d) (c₀ * ((2 : ℝ) ^ kK)⁻¹)
    have := totalSparsity_scaleByTwoPowParams_le 1 kK
    have : padLen ≤ holderBoxDepth d s K k_aff M m := by dsimp [padLen]; rw [holderBoxDepth]; omega
    change totalSparsity core ≤ _ at hc1; rw [hcore_last, mul_one] at hp
    rw [holderBoxSparsityBound]; omega

private lemma isHolderBall_rescale_unit {d : ℕ} {β K a b : ℝ} (hβ : 0 < β) (hK : 0 ≤ K)
    (hab : a < b) (ha : |a| ≤ K) (hb : |b| ≤ K) {f : (Fin d → ℝ) → ℝ}
    (hf : IsHolderBall d β K (openBox d a b) f) : IsHolderBall d β
      (rescaledHolderRadius K (holderOrder β)) (openBox d 0 1) (f ∘ affineFromUnit d a b) := by
  refine (hf.rescale_to_unit hab).mono_radius ?_
  have hba_le : b - a ≤ 2 * K := by have := abs_le.mp ha; have := abs_le.mp hb; linarith
  rw [← holderOrder_add_one_eq_ceil hβ]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (zero_le_one.trans (le_max_left _ _))
    (max_le_max le_rfl hba_le) _) hK

private lemma boxMainBranch (d : ℕ) {K δ_scale lo hi : ℝ} (hK : 0 ≤ K) (hδ : 0 < δ_scale)
    (hlo : -K ≤ lo) (hlohi : lo ≤ hi) (hhi : hi ≤ K) {k_aff : ℕ}
    (hk1 : δ_scale⁻¹ ≤ (2 : ℝ) ^ k_aff) (hk2 : K * δ_scale⁻¹ ≤ (2 : ℝ) ^ k_aff)
    (M m : ℕ) (hM : 1 ≤ M) {a b : ℝ} (hab : a < b) (hδ_lt : δ_scale < b - a)
    (ha : |a| ≤ K) (hb : |b| ≤ K) {β : ℝ} (hβ : 0 < β)
    {f : (Fin d → ℝ) → ℝ} (hf : IsHolderBall d β K (openBox d a b) f) :
    ∃ θ : Params (holderBoxDepth d (holderOrder β) K k_aff M m)
        (holderBoxArch d (holderOrder β) K k_aff M m),
      (∀ z : Fin d → ℝ, eval θ z 0 = max lo (min hi (eval (holderApproxParams d (holderOrder β)
        (rescaledHolderRadius K (holderOrder β)) M m (f ∘ affineFromUnit d a b)) (castVec
          (holderApproxArch_zero d (holderOrder β)
            (rescaledHolderRadius K (holderOrder β)) M m).symm
          (affineToUnit d a b z)) 0))) ∧
      IsWeightBounded θ 1 ∧
      hiddenSparsity θ ≤ holderBoxSparsityBound d (holderOrder β) K k_aff M m := by
  set s := holderOrder β; set K' := rescaledHolderRadius K s; set kK := holderApproxScaleExp K
  have hba_pos : 0 < b - a := sub_pos.mpr hab
  have hlo2 : |lo| ≤ (2 : ℝ) ^ kK := (abs_le.mpr ⟨hlo, hlohi.trans hhi⟩).trans
    (le_two_pow_holderApproxScaleExp K)
  have hhi2 : |hi| ≤ (2 : ℝ) ^ kK := (abs_le.mpr ⟨hlo.trans hlohi, hhi⟩).trans
    (le_two_pow_holderApproxScaleExp K)
  have haff0 : ∀ _ : Fin d, compArch ![d, 1] (affine1DUnifArch k_aff) 0 = d := fun _ ↦ rfl
  let haffBr : ![d, 1] (Fin.last (0 + 1)) = affine1DUnifArch k_aff 0 :=
    (affine1DUnifArch_zero k_aff).symm
  let aff := fun j : Fin d ↦ compParams (coordParams fun _ : Fin 1 ↦ j)
    (affine1DParamsUnif k_aff (b - a)⁻¹ (-a / (b - a))) haffBr
  let bank : Params (0 + 1 + (1 + 1 + k_aff)) (affineBankArch d k_aff) :=
    parallelFinParams aff haff0
  have hbank_last : affineBankArch d k_aff (Fin.last _) = holderApproxArch d s K' M m 0 :=
    (affineBankArch_last d k_aff).trans (holderApproxArch_zero d s K' M m).symm
  let mid := compParams bank (holderApproxParams d s K' M m (f ∘ affineFromUnit d a b)) hbank_last
  have hbr_end : compArch (affineBankArch d k_aff) (holderApproxArch d s K' M m)
      (Fin.last ((0 + 1 + (1 + 1 + k_aff)) + 1 + holderApproxDepth d s K' M m + 1)) =
      affine1DUnifArch kK 0 :=
    (compArch_last _ _).trans
      ((holderApproxArch_last d s K' M m).trans (affine1DUnifArch_zero _).symm)
  let raw := compParams mid (clipIccParamsUnif kK lo hi) hbr_end
  have hL : (0 + 1 + (1 + 1 + k_aff)) + 1 + holderApproxDepth d s K' M m + 1 + (1 + 1 + kK) =
      holderBoxDepth d s K k_aff M m := by rw [holderBoxDepth]
  have hraw0 : boxRawArch d s K k_aff M m 0 = d :=
    (compArch_lt _ _ (Nat.zero_le _)).trans ((compArch_lt _ _ (Nat.zero_le _)).trans
      (parallelFinArch_zero _))
  have hrawl : boxRawArch d s K k_aff M m (Fin.last _) = 1 :=
    (compArch_last _ _).trans (affine1DUnifArch_last _)
  have hq0 := (castDepthArch_zero hL (boxRawArch d s K k_aff M m)).trans hraw0
  have hql := (castDepthArch_last hL (boxRawArch d s K k_aff M m)).trans hrawl
  let θ := widenParams (transportParams hL raw (fun _ ↦ rfl)) (cast_rawArch_le d s K k_aff M m hL)
  refine ⟨θ, fun z ↦ ?_, ?_, ?_⟩
  · change eval θ (castVec (holderBoxArch_zero d s K k_aff M m).symm z)
      (Fin.cast (holderBoxArch_last d s K k_aff M m).symm 0) = _
    dsimp only [θ, raw, mid]
    rw [eval_widen_apply _ _ (hq0.trans (holderBoxArch_zero d s K k_aff M m).symm)
        (hql.trans (holderBoxArch_last d s K k_aff M m).symm),
      eval_transportParams _ _ _ (hq0.trans hraw0.symm) (hql.trans hrawl.symm),
      eval_comp_apply, eval_clipIccParamsUnif hlohi]; congr 2
    rw [castVec_apply, eval_comp_apply]
    have hbank_ev : ∀ v : Fin (affineBankArch d k_aff 0) → ℝ,
        (∀ j : Fin d, v (Fin.cast (parallelFinArch_zero _).symm j) = z j) →
        castVec hbank_last (eval bank v) =
          castVec (holderApproxArch_zero d s K' M m).symm (affineToUnit d a b z) := fun v hv ↦ by
      ext j; rw [castVec_apply]; let j' : Fin d := Fin.cast (holderApproxArch_zero d s K' M m) j
      have hp := eval_parallelFinParams_unit aff haff0
        (fun _ ↦ (compArch_last _ _).trans (affine1DUnifArch_last k_aff)) v j'
      refine ((congrArg (eval bank v) (Fin.ext rfl)).trans hp).trans ?_
      dsimp only [aff]; rw [eval_comp_apply, eval_affine1DParamsUnif, castVec_apply]
      have hco : ∀ (w : Fin (![d, 1] 0) → ℝ) (i : Fin (![d, 1] (Fin.last (0 + 1)))),
          eval (coordParams fun _ : Fin 1 ↦ j') w i =
            w (Fin.cast (show d = ![d, 1] 0 from rfl) j') :=
        fun w i ↦ (eval_coordParams (fun _ : Fin 1 ↦ j') w i).trans rfl
      rw [hco]; simp only [castVec_apply, affineToUnit_apply]
      trans (b - a)⁻¹ * z j' + -a / (b - a)
      · congr 2; exact (congrArg v (Fin.ext rfl)).trans (hv j')
      · have hz : z j' = z (Fin.cast _ j) := congrArg z (Fin.ext rfl); rw [hz]; ring
    rw [hbank_ev _ (fun j ↦ by rw [castVec_apply]; rfl)]; rfl
  · refine isWeightBounded_widenParams _ zero_le_one (isWeightBounded_transportParams _ _
      (isWeightBounded_compParams _ zero_le_one (isWeightBounded_compParams _ zero_le_one
        (isWeightBounded_parallelFinParams zero_le_one _ fun _ ↦
          isWeightBounded_compParams _ zero_le_one (isWeightBounded_coordParams _ le_rfl)
            (isWeightBounded_affine1DParamsUnif (by
              rw [abs_inv, abs_of_pos hba_pos]
              exact ((inv_le_inv₀ hba_pos hδ).mpr hδ_lt.le).trans hk1)
              (by rw [abs_div, abs_neg, abs_of_pos hba_pos, div_eq_mul_inv]
                  exact ((mul_le_mul_of_nonneg_right ha (inv_nonneg.mpr hba_pos.le)).trans
                    (mul_le_mul_of_nonneg_left ((inv_le_inv₀ hba_pos hδ).mpr hδ_lt.le) hK)).trans
                    hk2)))
        (isWeightBounded_holderApproxParams d (isHolderBall_rescale_unit hβ hK hab ha hb hf) hM m))
        (isWeightBounded_clipIccParamsUnif hlo2 hhi2)))
  · dsimp only [θ, raw, mid]; rw [hiddenSparsity_widenParams]
    refine (hiddenSparsity_le_totalSparsity _).trans ?_; rw [totalSparsity_transportParams]
    have hc2 := totalSparsity_compParams_le mid (clipIccParamsUnif kK lo hi) hbr_end
    have hc1 := totalSparsity_compParams_le bank (holderApproxParams d s K' M m
      (f ∘ affineFromUnit d a b)) hbank_last
    have hbank_sp : totalSparsity bank ≤ 66 * d * (k_aff + 1) := by
      dsimp only [bank]; rw [totalSparsity_parallelFinParams_eq]
      refine (Finset.sum_le_sum (g := fun _ ↦ 66 * (k_aff + 1)) fun j _ ↦ ?_).trans_eq
        (by simp; ring)
      have haff_j := totalSparsity_compParams_le (coordParams fun _ : Fin 1 ↦ j)
        (affine1DParamsUnif k_aff (b - a)⁻¹ (-a / (b - a))) haffBr
      have := totalSparsity_coordParams (fun _ : Fin 1 ↦ j)
      have := totalSparsity_affine1DParamsUnif_le k_aff (b - a)⁻¹ (-a / (b - a))
      change totalSparsity (aff j) ≤ _ at haff_j; omega
    have := totalSparsity_holderApproxParams_le d s K' M m (f ∘ affineFromUnit d a b)
    have := totalSparsity_clipIccParamsUnif_le kK lo hi; rw [holderBoxSparsityBound]; linarith

private lemma exists_networkClass_approx_holder_closedBox_core {d : ℕ} {β K δ_scale lo hi : ℝ}
    (hβ : 0 < β) (hK : 0 ≤ K) (hδ : 0 < δ_scale) (hlo : -K ≤ lo) (hlohi : lo ≤ hi) (hhi : hi ≤ K)
    {k_aff : ℕ} (hk1 : δ_scale⁻¹ ≤ (2 : ℝ) ^ k_aff) (hk2 : K * δ_scale⁻¹ ≤ (2 : ℝ) ^ k_aff)
    (M m : ℕ) (hM : 1 ≤ M) {a b : ℝ} (hab : a < b) (ha : |a| ≤ K) (hb : |b| ≤ K)
    {f : (Fin d → ℝ) → ℝ} (hf : IsHolderBall d β K (openBox d a b) f)
    (hbox : ∀ z ∈ closedBox d a b, boxExtend d a b f z ∈ Set.Icc lo hi) :
    ∃ g ∈ networkClass (holderBoxDepth d (holderOrder β) K k_aff M m)
        (holderBoxArch d (holderOrder β) K k_aff M m)
        (holderBoxSparsityBound d (holderOrder β) K k_aff M m) K,
      (∀ z : Fin d → ℝ, g z 0 ∈ Set.Icc lo hi) ∧ ∀ z ∈ closedBox d a b,
        |g z 0 - boxExtend d a b f z| ≤ K * δ_scale ^ min β 1 +
          rescaledHolderRadius K (holderOrder β) * (((holderOrder β).factorial : ℝ)⁻¹ +
            (2 : ℝ) ^ d * ((holderOrder β + 1 : ℕ) : ℝ) * ((2 * d + 1 : ℕ) : ℝ) ^ holderOrder β *
              ((d + holderOrder β : ℕ) : ℝ)) * ((M : ℝ) ^ (-β) + (4⁻¹ : ℝ) ^ (m + 1)) := by
  set s := holderOrder β
  have hfin : ∀ (θ : Params (holderBoxDepth d s K k_aff M m) (holderBoxArch d s K k_aff M m)),
      (∀ z : Fin d → ℝ, eval θ z 0 ∈ Set.Icc lo hi) →
      ∀ z i, |eval θ z i| ≤ K := fun θ hmem z i ↦ by
    obtain rfl : i = 0 := Fin.ext (Nat.lt_one_iff.mp (lt_of_lt_of_eq i.isLt
      (holderBoxArch_last d s K k_aff M m)))
    exact abs_le.mpr ⟨hlo.trans (hmem z).1, (hmem z).2.trans hhi⟩
  by_cases hsmall : b - a ≤ δ_scale
  · let zmid : Fin d → ℝ := fun _ ↦ (a + b) / 2
    have hzmid : zmid ∈ closedBox d a b := mem_closedBox.mpr fun _ ↦ by
      dsimp only [zmid]; constructor <;> linarith
    obtain ⟨θ, heval, hwb, hsp⟩ := boxConstBranch d s K k_aff M m _ (hf.abs_boxExtend_le hab hzmid)
    have hmem : ∀ z : Fin d → ℝ, eval θ z 0 ∈ Set.Icc lo hi := fun z ↦ by
      rw [heval]; exact hbox zmid hzmid
    refine ⟨eval θ, ⟨θ, rfl, hwb, hsp, hfin θ hmem⟩, hmem, fun z hz ↦ ?_⟩
    rw [heval]
    have hdist : ‖zmid - z‖ ≤ δ_scale := (pi_norm_le_iff_of_nonneg hδ.le).mpr fun j ↦ by
      have hzj := mem_closedBox.mp hz j
      rw [Real.norm_eq_abs, Pi.sub_apply, abs_le]; dsimp only [zmid]
      constructor <;> linarith [hzj.1, hzj.2, hsmall]
    exact ((hf.abs_boxExtend_sub_le hab hzmid hz).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (norm_nonneg _) hdist (le_min hβ.le zero_le_one)) hK)).trans
      (le_add_of_nonneg_right (mul_nonneg (mul_nonneg (rescaledHolderRadius_nonneg hK s)
        (by positivity)) (add_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (by positivity))))
  · obtain ⟨θ, heval, hwb, hsp⟩ := boxMainBranch d hK hδ hlo hlohi hhi hk1 hk2 M m hM hab
      (lt_of_not_ge hsmall) ha hb hβ hf
    have hmem : ∀ z : Fin d → ℝ, eval θ z 0 ∈ Set.Icc lo hi := fun z ↦ by
      rw [heval]; exact ⟨le_max_left _ _, max_le hlohi (min_le_left _ _)⟩
    refine ⟨eval θ, ⟨θ, rfl, hwb, hsp, hfin θ hmem⟩, hmem, fun z hz ↦ ?_⟩
    rw [heval, boxExtend_affineFromUnit hab hf hz]
    have hbox_unit : boxExtend d 0 1 (f ∘ affineFromUnit d a b) (affineToUnit d a b z) ∈
        Set.Icc lo hi := by rw [← boxExtend_affineFromUnit hab hf hz]; exact hbox z hz
    refine (abs_clip_sub_le hbox_unit).trans ((abs_eval_holderApproxParams_sub_le
      (isHolderBall_rescale_unit hβ hK hab ha hb hf) hM m
      (mapsTo_affineToUnit_closedBox hab hz)).trans ?_)
    have hcomb := err_combine_le (rescaledHolderRadius_nonneg hK s)
      (inv_nonneg.mpr (Nat.cast_nonneg s.factorial))
      (by positivity : 0 ≤ (2 : ℝ) ^ d * ((s + 1 : ℕ) : ℝ) * ((2 * d + 1 : ℕ) : ℝ) ^ s *
        ((d + s : ℕ) : ℝ)) (β := β) M m
    exact ((le_of_eq (by ring)).trans (hcomb.trans_eq (by ring))).trans
      (le_add_of_nonneg_left (mul_nonneg hK (Real.rpow_nonneg hδ.le _)))

/-- General closed-box ReLU approximation with global `[lo, hi]` range clipping and explicit
affine-scaling exponent `k_aff`. -/
theorem exists_networkClass_approx_holder_closedBox_mem_Icc_of_exp {d : ℕ}
    {β K δ_scale lo hi : ℝ} (hβ : 0 < β) (hK : 0 ≤ K) (hδ : 0 < δ_scale)
    (hlo : -K ≤ lo) (hlohi : lo ≤ hi) (hhi : hi ≤ K)
    {k_aff : ℕ} (hk1 : δ_scale⁻¹ ≤ (2 : ℝ) ^ k_aff) (hk2 : K * δ_scale⁻¹ ≤ (2 : ℝ) ^ k_aff)
    (M m : ℕ) (hM : 1 ≤ M) {a b : ℝ} (hab : a < b) (ha : |a| ≤ K) (hb : |b| ≤ K)
    {f : (Fin d → ℝ) → ℝ} (hf : IsHolderBall d β K (openBox d a b) f)
    (hmem : ∀ u ∈ openBox d a b, f u ∈ Set.Ioo lo hi) :
    ∃ g ∈ networkClass (holderBoxDepth d (holderOrder β) K k_aff M m)
        (holderBoxArch d (holderOrder β) K k_aff M m)
        (holderBoxSparsityBound d (holderOrder β) K k_aff M m) K,
      (∀ z : Fin d → ℝ, g z 0 ∈ Set.Icc lo hi) ∧ ∀ z ∈ closedBox d a b,
        |g z 0 - boxExtend d a b f z| ≤ K * δ_scale ^ min β 1 +
          rescaledHolderRadius K (holderOrder β) * (((holderOrder β).factorial : ℝ)⁻¹ +
            (2 : ℝ) ^ d * ((holderOrder β + 1 : ℕ) : ℝ) * ((2 * d + 1 : ℕ) : ℝ) ^ holderOrder β *
              ((d + holderOrder β : ℕ) : ℝ)) * ((M : ℝ) ^ (-β) + (4⁻¹ : ℝ) ^ (m + 1)) :=
  exists_networkClass_approx_holder_closedBox_core hβ hK hδ hlo hlohi hhi hk1 hk2 M m hM hab ha hb
    hf fun _ hz ↦ hf.boxExtend_mem_Icc hab hmem hz

/-- General closed-box ReLU approximation with global `[lo, hi]` range clipping at
`k_aff := holderBoxAffExp K δ_scale`. -/
theorem exists_networkClass_approx_holder_closedBox_mem_Icc {d : ℕ} {β K δ_scale lo hi : ℝ}
    (hβ : 0 < β) (hK : 0 ≤ K) (hδ : 0 < δ_scale) (hlo : -K ≤ lo) (hlohi : lo ≤ hi) (hhi : hi ≤ K)
    (M m : ℕ) (hM : 1 ≤ M) :
    1 ≤ holderBoxDepth d (holderOrder β) K (holderBoxAffExp K δ_scale) M m ∧
    holderBoxDepth d (holderOrder β) K (holderBoxAffExp K δ_scale) M m ≤
      (7 * (d + holderOrder β + 1) + 2 * holderApproxScaleExp
        (rescaledHolderRadius K (holderOrder β)) + holderApproxScaleExp K +
        holderBoxAffExp K δ_scale + 19) * (Nat.clog 2 (max M 1) + m + 1) ∧
    (∀ j, holderBoxArch d (holderOrder β) K (holderBoxAffExp K δ_scale) M m j ≤
      52 * (d + holderOrder β + 1) * (holderOrder β + 1) * (2 * d + 1) ^ holderOrder β *
        (M + 1) ^ d) ∧
    holderBoxSparsityBound d (holderOrder β) K (holderBoxAffExp K δ_scale) M m ≤
      (4 * (205600 * (d + holderOrder β + 1) ^ 4 + 192 * (holderApproxScaleExp
          (rescaledHolderRadius K (holderOrder β)) + 1)) * (holderOrder β + 1) *
          (2 * d + 1) ^ holderOrder β + 264 * d * (holderBoxAffExp K δ_scale + 1) +
        128 * (holderApproxScaleExp K + 1) + 4 * (7 * (d + holderOrder β + 1) +
          2 * holderApproxScaleExp (rescaledHolderRadius K (holderOrder β)) +
          holderApproxScaleExp K + holderBoxAffExp K δ_scale + 19)) *
        (M + 1) ^ d * (Nat.clog 2 (max M 1) + m + 1) ∧
    ∀ a b : ℝ, a < b → |a| ≤ K → |b| ≤ K → ∀ f, IsHolderBall d β K (openBox d a b) f →
      (∀ u ∈ openBox d a b, f u ∈ Set.Ioo lo hi) →
      ∃ g ∈ networkClass (holderBoxDepth d (holderOrder β) K (holderBoxAffExp K δ_scale) M m)
          (holderBoxArch d (holderOrder β) K (holderBoxAffExp K δ_scale) M m)
          (holderBoxSparsityBound d (holderOrder β) K (holderBoxAffExp K δ_scale) M m) K,
        (∀ z : Fin d → ℝ, g z 0 ∈ Set.Icc lo hi) ∧ ∀ z ∈ closedBox d a b,
          |g z 0 - boxExtend d a b f z| ≤ K * δ_scale ^ min β 1 +
            rescaledHolderRadius K (holderOrder β) * (((holderOrder β).factorial : ℝ)⁻¹ +
              (2 : ℝ) ^ d * ((holderOrder β + 1 : ℕ) : ℝ) *
              ((2 * d + 1 : ℕ) : ℝ) ^ holderOrder β * ((d + holderOrder β : ℕ) : ℝ)) *
              ((M : ℝ) ^ (-β) + (4⁻¹ : ℝ) ^ (m + 1)) := by
  have ⟨hk1, hk2⟩ := le_two_pow_holderBoxAffExp (K := K) (δ_scale := δ_scale)
  exact ⟨one_le_holderBoxDepth _ _ _ _ _ _, holderBoxDepth_le _ _ _ _ _ _,
    holderBoxArch_le _ _ _ _ _ _, holderBoxSparsityBound_le _ _ _ _ _ _,
    fun a b hab ha hb f hf hmem ↦ exists_networkClass_approx_holder_closedBox_mem_Icc_of_exp
      hβ hK hδ hlo hlohi hhi hk1 hk2 M m hM hab ha hb hf hmem⟩

/-- General closed-box ReLU approximation for `IsHolderBall d β K (openBox d a b)` on
`closedBox d a b` (`|a|, |b| ≤ K`). -/
theorem exists_networkClass_approx_holder_closedBox {d : ℕ} {β K δ_scale : ℝ}
    (hβ : 0 < β) (hK : 0 ≤ K) (hδ : 0 < δ_scale) (M m : ℕ) (hM : 1 ≤ M) :
    1 ≤ holderBoxDepth d (holderOrder β) K (holderBoxAffExp K δ_scale) M m ∧
    holderBoxDepth d (holderOrder β) K (holderBoxAffExp K δ_scale) M m ≤
      (7 * (d + holderOrder β + 1) + 2 * holderApproxScaleExp
        (rescaledHolderRadius K (holderOrder β)) + holderApproxScaleExp K +
        holderBoxAffExp K δ_scale + 19) * (Nat.clog 2 (max M 1) + m + 1) ∧
    (∀ j, holderBoxArch d (holderOrder β) K (holderBoxAffExp K δ_scale) M m j ≤
      52 * (d + holderOrder β + 1) * (holderOrder β + 1) * (2 * d + 1) ^ holderOrder β *
        (M + 1) ^ d) ∧
    holderBoxSparsityBound d (holderOrder β) K (holderBoxAffExp K δ_scale) M m ≤
      (4 * (205600 * (d + holderOrder β + 1) ^ 4 + 192 * (holderApproxScaleExp
          (rescaledHolderRadius K (holderOrder β)) + 1)) * (holderOrder β + 1) *
          (2 * d + 1) ^ holderOrder β + 264 * d * (holderBoxAffExp K δ_scale + 1) +
        128 * (holderApproxScaleExp K + 1) + 4 * (7 * (d + holderOrder β + 1) +
          2 * holderApproxScaleExp (rescaledHolderRadius K (holderOrder β)) +
          holderApproxScaleExp K + holderBoxAffExp K δ_scale + 19)) *
        (M + 1) ^ d * (Nat.clog 2 (max M 1) + m + 1) ∧
    ∀ a b : ℝ, a < b → |a| ≤ K → |b| ≤ K → ∀ f, IsHolderBall d β K (openBox d a b) f →
      ∃ g ∈ networkClass (holderBoxDepth d (holderOrder β) K (holderBoxAffExp K δ_scale) M m)
          (holderBoxArch d (holderOrder β) K (holderBoxAffExp K δ_scale) M m)
          (holderBoxSparsityBound d (holderOrder β) K (holderBoxAffExp K δ_scale) M m) K,
        ∀ z ∈ closedBox d a b, |g z 0 - boxExtend d a b f z| ≤ K * δ_scale ^ min β 1 +
          rescaledHolderRadius K (holderOrder β) * (((holderOrder β).factorial : ℝ)⁻¹ +
            (2 : ℝ) ^ d * ((holderOrder β + 1 : ℕ) : ℝ) * ((2 * d + 1 : ℕ) : ℝ) ^ holderOrder β *
              ((d + holderOrder β : ℕ) : ℝ)) * ((M : ℝ) ^ (-β) + (4⁻¹ : ℝ) ^ (m + 1)) := by
  have ⟨hk1, hk2⟩ := le_two_pow_holderBoxAffExp (K := K) (δ_scale := δ_scale)
  refine ⟨one_le_holderBoxDepth _ _ _ _ _ _, holderBoxDepth_le _ _ _ _ _ _,
    holderBoxArch_le _ _ _ _ _ _, holderBoxSparsityBound_le _ _ _ _ _ _,
    fun a b hab ha hb f hf ↦ ?_⟩
  obtain ⟨g, hg, _, happrox⟩ := exists_networkClass_approx_holder_closedBox_core hβ hK hδ le_rfl
    (by linarith) le_rfl hk1 hk2 M m hM hab ha hb hf
    fun _ hz ↦ abs_le.mp (hf.abs_boxExtend_le hab hz)
  exact ⟨g, hg, happrox⟩

end BoxApprox

/-! ### 3. Non-Vacuity Witness -/
section Witness

/-- Concrete non-vacuity witness instantiating `exists_networkClass_approx_holder_unitCube` on
`f z = 1/4 + (1/2) * z 0` in `IsHolderBall 2 (3/2) 1 (openBox 2 0 1)` with explicit `M, m` and
approximation error at most `1 / 8`. -/
theorem exists_holderApprox_unitCube_witness :
    ∃ (M m : ℕ) (g : _), 1 ≤ M ∧
      g ∈ networkClass (holderApproxDepth 2 (holderOrder (3 / 2 : ℝ)) 1 M m)
        (holderApproxArch 2 (holderOrder (3 / 2 : ℝ)) 1 M m)
        (holderApproxSparsityBound 2 (holderOrder (3 / 2 : ℝ)) 1 M m) 1 ∧
      (∀ z ∈ unitCubeSet 2, |g z 0 - ((1 / 4 : ℝ) + (1 / 2 : ℝ) * z 0)| ≤ 8⁻¹) ∧ g ≠ 0 := by
  have hord : holderOrder (3 / 2 : ℝ) = 1 := by
    rw [holderOrder_def, (Nat.ceil_eq_iff (n := 2) (by norm_num)).mpr (by norm_num)]
  let L0 : (Fin 2 → ℝ) →L[ℝ] ℝ := (1 / 2 : ℝ) • ContinuousLinearMap.proj 0
  let f : (Fin 2 → ℝ) → ℝ := fun z ↦ (1 / 4 : ℝ) + L0 z
  have hL0 : ‖L0‖ ≤ 1 := L0.opNorm_le_bound zero_le_one fun z ↦ by
    have h0 := norm_le_pi_norm z 0; rw [Real.norm_eq_abs] at h0
    simp only [L0, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul, Real.norm_eq_abs,
      abs_mul, one_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    linarith [h0, norm_nonneg z]
  have hf_cd : ContDiff ℝ ⊤ f := contDiff_const.add L0.contDiff
  have hdw : ∀ x ∈ openBox 2 0 1, fderivWithin ℝ f (openBox 2 0 1) x = L0 := fun x hx ↦ by
    rw [fderivWithin_eq_fderiv (uniqueDiffOn_openBox 2 0 1 x hx)
      (hf_cd.contDiffAt.differentiableAt (by simp)), (L0.hasFDerivAt.const_add _).fderiv]
  have hf : IsHolderBall 2 (3 / 2 : ℝ) 1 (openBox 2 0 1) f := by
    rw [isHolderBall_iff]
    refine ⟨by norm_num, hf_cd.contDiffOn.of_le le_top, fun k hk x hx ↦ ?_, fun x hx y hy ↦ ?_⟩
    · rw [hord] at hk; interval_cases k
      · rw [norm_iteratedFDerivWithin_zero, Real.norm_eq_abs, abs_le]
        have hx0 := mem_openBox.mp hx 0
        simp only [f, L0, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
        constructor <;> linarith [hx0.1, hx0.2]
      · rw [norm_iteratedFDerivWithin_one f (uniqueDiffOn_openBox 2 0 1 x hx), hdw x hx]; exact hL0
    · rw [hord, show iteratedFDerivWithin ℝ 1 f (openBox 2 0 1) x -
          iteratedFDerivWithin ℝ 1 f (openBox 2 0 1) y = 0 from by
        ext v; simp [iteratedFDerivWithin_one_apply (uniqueDiffOn_openBox 2 0 1 x hx),
          iteratedFDerivWithin_one_apply (uniqueDiffOn_openBox 2 0 1 y hy), hdw x hx, hdw y hy],
        norm_zero]; positivity
  obtain ⟨g, hg, herr⟩ := (exists_networkClass_approx_holder_unitCube 2
    (by norm_num : (0 : ℝ) < 3 / 2) zero_le_one 65536 10 (by omega)).2.2.2.2 f hf
  have hnum : 1 * (((holderOrder (3 / 2 : ℝ)).factorial : ℝ)⁻¹ +
      (2 : ℝ) ^ 2 * ((holderOrder (3 / 2 : ℝ) + 1 : ℕ) : ℝ) *
      ((2 * 2 + 1 : ℕ) : ℝ) ^ holderOrder (3 / 2 : ℝ) *
      ((2 + holderOrder (3 / 2 : ℝ) : ℕ) : ℝ)) *
      (((65536 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) + (4⁻¹ : ℝ) ^ (10 + 1)) ≤ (8⁻¹ : ℝ) := by
    rw [hord, show ((65536 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) = ((256 : ℝ) ^ (3 : ℕ))⁻¹ by
      rw [show ((65536 : ℕ) : ℝ) = (256 : ℝ) ^ (2 : ℕ) by norm_num,
        ← Real.rpow_natCast (256 : ℝ) 2, ← Real.rpow_mul (by norm_num)]
      norm_num [Real.rpow_neg, Real.rpow_natCast]]
    norm_num
  have hbox : ∀ z ∈ unitCubeSet 2, boxExtend 2 0 1 f z = f z := fun z hz ↦
    boxExtend_eq_of_continuousOn zero_lt_one hf_cd.continuous.continuousOn
      (by rwa [closedBox_zero_one_eq_unitCubeSet])
  refine ⟨65536, 10, g, by omega, hg, fun z hz ↦ ?_, fun hg0 ↦ ?_⟩
  · have hfz : f z = (1 / 4 : ℝ) + (1 / 2 : ℝ) * z 0 := by simp [f, L0]
    rw [← hfz, ← hbox z hz]; exact (herr z hz).trans hnum
  · let z1 : Fin 2 → ℝ := fun _ ↦ 3 / 4
    have hz1 : z1 ∈ unitCubeSet 2 := mem_unitCubeSet.mpr fun _ ↦ by norm_num
    have h1 := (herr z1 hz1).trans hnum
    rw [show g z1 0 = 0 from by rw [hg0]; rfl, hbox z1 hz1] at h1
    simp only [f, L0, z1, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul] at h1
    norm_num at h1

end Witness

end ReluNetwork
