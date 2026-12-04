module

public import PaperLib.Analysis.PDE.KlainermanWave.NullFrame

/-!
# Klainerman Pointwise Decay and Tangential Decoupling Estimates

This module establishes quantitative pointwise decay and tangential derivative decoupling
inequalities on flat `(1 + n)`-dimensional Minkowski space `Spacetime n`, under standard Lean
axioms:

* Full and light-cone tangential covariant derivative decay bounds
  `one_add_abs_retardedQ_mul_tensorNorm_covDeriv_le` and
  `one_add_time_add_abs_retardedQ_mul_tangGradNorm_le` controlling `covDeriv T` with weight
  `1 + |q|` and `tangGradNorm T` with weight `1 + t + |q|` in terms of `T` and its first-order
  Klainerman Lie derivatives `lieDeriv Z T` for `t ≥ 0`.
* Arbitrary-rank and `2`-tensor tangential decoupling inequalities
  `nullFrame_covDeriv_decoupling_le` and `tangential_decoupling_twoTensor_le` bounding full
  coordinate gradients of null-frame components by `(1 + t + |q|)⁻¹` times full Klainerman norms
  plus `(1 + |q|)⁻¹` times frame-evaluated Klainerman norms.

## Main declarations

* `KlainermanWave.one_add_abs_retardedQ_mul_tensorNorm_covDeriv_le`,
  `KlainermanWave.one_add_time_add_abs_retardedQ_mul_tangGradNorm_le`
* `KlainermanWave.nullFrame_covDeriv_decoupling_le`,
  `KlainermanWave.tangential_decoupling_twoTensor_le`
-/

public section

noncomputable section

universe u

open Finset
open scoped InnerProductSpace

namespace KlainermanWave

/-! ### 1. Klainerman Pointwise Full and Tangential Derivative Decay Bounds -/

private lemma abs_coord_le_norm {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (j : Fin n) :
    |x j| ≤ ‖x‖ := by
  simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le x j

private lemma abs_coord_div_norm_le_one {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (j : Fin n) :
    |x j / ‖x‖| ≤ 1 := by
  rcases eq_or_ne ‖x‖ 0 with h0 | hne
  · simp [h0]
  · have hpos : 0 < ‖x‖ := lt_of_le_of_ne (norm_nonneg x) hne.symm
    rw [abs_div, abs_of_pos hpos, div_le_one hpos]; exact abs_coord_le_norm x j

private lemma sum_fin_le {m : ℕ} {f : Fin m → ℝ} {B : ℝ} (hf : ∀ i, f i ≤ B) :
    ∑ i : Fin m, f i ≤ (m : ℝ) * B :=
  (Finset.sum_le_sum fun i _ ↦ hf i).trans_eq (by simp)

private lemma sqrt_sum_sq_le_sum {ι : Type*} (s : Finset ι) {f : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) : Real.sqrt (∑ i ∈ s, f i ^ 2) ≤ ∑ i ∈ s, f i := by
  classical
  refine Real.sqrt_le_iff.mpr ⟨Finset.sum_nonneg hf, ?_⟩
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    have ha0 := hf a (Finset.mem_insert_self a s)
    have hs0 := Finset.sum_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have ih' := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    rw [Finset.sum_insert ha, Finset.sum_insert ha]; nlinarith

private lemma prod_le_pow_card {ι : Type*} (s : Finset ι) {f : ι → ℝ} {c : ℝ}
    (hc : 0 ≤ c) (hf0 : ∀ i ∈ s, 0 ≤ f i) (hf : ∀ i ∈ s, f i ≤ c) :
    ∏ i ∈ s, f i ≤ c ^ s.card := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, pow_succ']
    exact mul_le_mul (hf a (Finset.mem_insert_self a s))
      (ih (fun i hi ↦ hf0 i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)))
      (Finset.prod_nonneg fun i hi ↦ hf0 i (Finset.mem_insert_of_mem hi)) hc

private lemma euclNorm_le_two_of_l1 {n : ℕ} {v : Spacetime n} (h : |v.1| + ‖v.2‖ ≤ 2) :
    Real.sqrt (v.1 ^ 2 + ‖v.2‖ ^ 2) ≤ 2 := by
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  nlinarith [abs_nonneg v.1, norm_nonneg v.2, sq_abs v.1]

private lemma euclNorm_basisVec {n : ℕ} (ν : Fin (n + 1)) :
    Real.sqrt ((basisVec n ν).1 ^ 2 + ‖(basisVec n ν).2‖ ^ 2) = 1 :=
  Fin.cases (by simp) (fun _ ↦ by simp [PiLp.norm_single]) ν

private lemma euclNorm_basisVec_le {n : ℕ} (ν : Fin (n + 1)) :
    Real.sqrt ((basisVec n ν).1 ^ 2 + ‖(basisVec n ν).2‖ ^ 2) ≤ 2 := by
  rw [euclNorm_basisVec]; norm_num

private lemma abs_loweredCoord_basisVec_le {n : ℕ} (α ν : Fin (n + 1)) :
    |loweredCoord n α (basisVec n ν)| ≤ 1 := by
  simp only [loweredCoord_def, smul_apply, coord_basisVec, smul_eq_mul]
  split_ifs
  · exact Fin.cases (by norm_num) (fun _ ↦ by norm_num) α
  · norm_num

private lemma euclNorm_genLinMap_basisVec_le {n : ℕ} (Z : KlainermanGen n) (ν : Fin (n + 1)) :
    Real.sqrt ((genLinMap n Z (basisVec n ν)).1 ^ 2 +
      ‖(genLinMap n Z (basisVec n ν)).2‖ ^ 2) ≤ 2 := by
  cases Z with
  | trans μ => simp [genLinMap_trans]
  | scaling => rw [genLinMap_scaling, ContinuousLinearMap.id_apply]; exact euclNorm_basisVec_le ν
  | lorentz α β =>
    rw [genLinMap_lorentz_apply]
    set a := loweredCoord n β (basisVec n ν)
    set b := loweredCoord n α (basisVec n ν)
    have ha := abs_loweredCoord_basisVec_le β ν
    have hb := abs_loweredCoord_basisVec_le α ν
    have hbasis (γ : Fin (n + 1)) : |(basisVec n γ).1| + ‖(basisVec n γ).2‖ = 1 :=
      Fin.cases (by simp) (fun _ ↦ by simp [PiLp.norm_single]) γ
    have hf : |(a • basisVec n α - b • basisVec n β).1| ≤
        |a| * |(basisVec n α).1| + |b| * |(basisVec n β).1| := by
      simpa [abs_mul] using abs_sub (a * (basisVec n α).1) (b * (basisVec n β).1)
    have hs : ‖(a • basisVec n α - b • basisVec n β).2‖ ≤
        |a| * ‖(basisVec n α).2‖ + |b| * ‖(basisVec n β).2‖ := by
      simpa [norm_smul] using norm_sub_le (a • (basisVec n α).2) (b • (basisVec n β).2)
    refine euclNorm_le_two_of_l1 ?_
    nlinarith [hbasis α, hbasis β, abs_nonneg (basisVec n α).1, norm_nonneg (basisVec n α).2,
      abs_nonneg (basisVec n β).1, norm_nonneg (basisVec n β).2]

section DecayHelpers

variable {n k : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

private lemma covDerivDir_add_dir (X Y : Spacetime n) (T : TensorField n k F) :
    covDerivDir (X + Y) T = covDerivDir X T + covDerivDir Y T := by
  ext q v; simp [covDerivDir_apply, map_add]

private lemma covDerivDir_sub_dir (X Y : Spacetime n) (T : TensorField n k F) :
    covDerivDir (X - Y) T = covDerivDir X T - covDerivDir Y T := by
  ext q v; simp [covDerivDir_apply, map_sub]

private lemma covDerivDir_smul_dir (c : ℝ) (X : Spacetime n) (T : TensorField n k F) :
    covDerivDir (c • X) T = c • covDerivDir X T := by
  ext q v; simp [covDerivDir_apply]

private lemma covDerivDir_sum_dir {ι : Type*} (s : Finset ι) (f : ι → Spacetime n)
    (T : TensorField n k F) :
    covDerivDir (∑ i ∈ s, f i) T = ∑ i ∈ s, covDerivDir (f i) T := by
  classical
  induction s using Finset.induction with
  | empty => ext q v; simp [covDerivDir_apply]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, covDerivDir_add_dir, ih]

private lemma tensorNorm_sub_le (T S : TensorField n k F) (p : Spacetime n) :
    tensorNorm (T - S) p ≤ tensorNorm T p + tensorNorm S p :=
  sub_eq_add_neg T S ▸ (tensorNorm_add_le T (-S) p).trans_eq (by rw [tensorNorm_neg])

private lemma tensorNorm_sum_le {ι : Type*} (s : Finset ι) (f : ι → TensorField n k F)
    (p : Spacetime n) : tensorNorm (∑ i ∈ s, f i) p ≤ ∑ i ∈ s, tensorNorm (f i) p := by
  classical
  induction s using Finset.induction with
  | empty => simp [tensorNorm_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (tensorNorm_add_le (f a) _ p).trans (add_le_add_right ih _)

private lemma tensorNorm_covDerivDir_field_eq (V : Spacetime n → Spacetime n)
    (T : TensorField n k F) (p : Spacetime n) :
    tensorNorm (fun q ↦ covDerivDir (V q) T q) p = tensorNorm (covDerivDir (V p) T) p := by
  simp only [tensorNorm_def, tensorNormSq_def, covDerivDir_apply]

private lemma tensorNormSq_covDeriv_eq_sum (T : TensorField n k F) (p : Spacetime n) :
    tensorNormSq (covDeriv T) p =
      ∑ μ : Fin (n + 1), tensorNormSq (covDerivDir (basisVec n μ) T) p := by
  rw [tensorNormSq_def]
  let eqv : Fin (n + 1) × (Fin k → Fin (n + 1)) ≃ (Fin (k + 1) → Fin (n + 1)) :=
    { toFun := fun x ↦ Fin.cons x.1 x.2
      invFun := fun β ↦ (β 0, Fin.tail β)
      left_inv := fun ⟨_, _⟩ ↦ by simp
      right_inv := fun β ↦ Fin.cons_self_tail β }
  rw [← eqv.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  rw [tensorNormSq_def]; refine Finset.sum_congr rfl fun α _ ↦ ?_
  have hfun : (fun i ↦ basisVec n (eqv (μ, α) i)) =
      Fin.cons (basisVec n μ) (fun i ↦ basisVec n (α i)) := by
    ext i : 1; exact Fin.cases rfl (fun _ ↦ rfl) i
  rw [hfun, covDeriv_apply, Fin.cons_zero, Fin.tail_cons, covDerivDir_apply]

private lemma tensorNorm_covDerivDir_basisVec_le (T : TensorField n k F) (p : Spacetime n)
    (μ : Fin (n + 1)) :
    tensorNorm (covDerivDir (basisVec n μ) T) p ≤ tensorNorm (covDeriv T) p := by
  rw [tensorNorm_def, tensorNorm_def, tensorNormSq_covDeriv_eq_sum]
  exact Real.sqrt_le_sqrt (Finset.single_le_sum
    (f := fun ν ↦ tensorNormSq (covDerivDir (basisVec n ν) T) p)
    (fun _ _ ↦ tensorNormSq_nonneg _ p) (Finset.mem_univ μ))

private lemma tensorNorm_covDeriv_le_sum_basisVec (T : TensorField n k F) (p : Spacetime n) :
    tensorNorm (covDeriv T) p ≤
      ∑ μ : Fin (n + 1), tensorNorm (covDerivDir (basisVec n μ) T) p := by
  rw [tensorNorm_def, tensorNormSq_covDeriv_eq_sum]
  simp_rw [← tensorNorm_sq_eq]
  exact sqrt_sum_sq_le_sum Finset.univ fun _ _ ↦ tensorNorm_nonneg _ p

private lemma tensorNorm_covDeriv_le_sum_lieDeriv (T : TensorField n k F) (p : Spacetime n) :
    tensorNorm (covDeriv T) p ≤ ∑ Z : KlainermanGen n, tensorNorm (lieDeriv Z T) p := by
  have heq (μ : Fin (n + 1)) :
      tensorNorm (covDerivDir (basisVec n μ) T) p = tensorNorm (lieDeriv (.trans μ) T) p := by
    simp only [tensorNorm_def, tensorNormSq_def]; congr 1; refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [lieDeriv_trans_eq_covDeriv, covDeriv_apply, Fin.cons_zero, Fin.tail_cons,
      covDerivDir_apply]
  have hinj : Function.Injective (KlainermanGen.trans : Fin (n + 1) → KlainermanGen n) :=
    fun _ _ h ↦ by cases h; rfl
  refine (tensorNorm_covDeriv_le_sum_basisVec T p).trans ?_
  simp_rw [heq]
  rw [← Finset.sum_image (f := fun Z ↦ tensorNorm (lieDeriv Z T) p) fun _ _ _ _ h ↦ hinj h]
  exact Finset.sum_le_univ_sum_of_nonneg fun _ ↦ tensorNorm_nonneg _ p

private lemma tensorNorm_covDerivDir_genVecField_le (Z : KlainermanGen n) (T : TensorField n k F)
    (p : Spacetime n) :
    tensorNorm (covDerivDir (genVecField n Z p) T) p ≤
      (1 + 2 * (k : ℝ) * (n + 1 : ℝ) ^ k) *
        (tensorNorm T p + ∑ W : KlainermanGen n, tensorNorm (lieDeriv W T) p) := by
  let R : TensorField n k F := covDerivDir (genVecField n Z p) T - lieDeriv Z T
  have hR_eval (α : Fin k → Fin (n + 1)) :
      ‖R p (fun s ↦ basisVec n (α s))‖ ≤ 2 * (k : ℝ) * tensorNorm T p := by
    have hsub : R p (fun s ↦ basisVec n (α s)) =
        -∑ r : Fin k, T p (Function.update (fun s ↦ basisVec n (α s)) r
          (genLinMap n Z (basisVec n (α r)))) := by
      change covDerivDir (genVecField n Z p) T p _ - lieDeriv Z T p _ = _
      rw [covDerivDir_genVecField_apply]; abel
    rw [hsub, norm_neg]
    refine (norm_sum_le _ _).trans ((sum_fin_le (B := 2 * tensorNorm T p) fun r ↦ ?_).trans_eq
      (by ring))
    refine (norm_eval_le_tensorNorm T p _).trans
      (mul_le_mul_of_nonneg_right ?_ (tensorNorm_nonneg T p))
    classical
    rw [← Finset.prod_erase_mul Finset.univ _ (Finset.mem_univ r)]
    have herase : ∏ s ∈ Finset.univ.erase r,
        Real.sqrt (((Function.update (fun s ↦ basisVec n (α s)) r
          (genLinMap n Z (basisVec n (α r)))) s).1 ^ 2 +
          ‖((Function.update (fun s ↦ basisVec n (α s)) r
            (genLinMap n Z (basisVec n (α r)))) s).2‖ ^ 2) = 1 :=
      Finset.prod_eq_one fun s hs ↦ by
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hs), euclNorm_basisVec]
    rw [herase, one_mul, Function.update_self]; exact euclNorm_genLinMap_basisVec_le Z (α r)
  have hR_norm : tensorNorm R p ≤ 2 * (k : ℝ) * (n + 1 : ℝ) ^ k * tensorNorm T p := by
    rw [tensorNorm_def, tensorNormSq_def]
    refine Real.sqrt_le_iff.mpr ⟨mul_nonneg (by positivity) (tensorNorm_nonneg T p), ?_⟩
    refine (Finset.sum_le_sum fun α _ ↦ pow_le_pow_left₀ (norm_nonneg _) (hR_eval α) 2).trans ?_
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_pi, Fintype.card_fin,
      Finset.prod_const, nsmul_eq_mul, Nat.cast_pow, Nat.cast_add, Nat.cast_one]
    have h1 : (1 : ℝ) ≤ (n + 1 : ℝ) ^ k := one_le_pow₀ (by linarith)
    nlinarith [sq_nonneg (2 * (k : ℝ) * tensorNorm T p)]
  have hZ_le : tensorNorm (lieDeriv Z T) p ≤ ∑ W : KlainermanGen n, tensorNorm (lieDeriv W T) p :=
    Finset.single_le_sum (f := fun W ↦ tensorNorm (lieDeriv W T) p)
      (fun _ _ ↦ tensorNorm_nonneg _ p) (Finset.mem_univ Z)
  have hadd : covDerivDir (genVecField n Z p) T = R + lieDeriv Z T := by simp [R]
  rw [hadd]; refine (tensorNorm_add_le R (lieDeriv Z T) p).trans ?_
  have hM_ge : (0 : ℝ) ≤ 2 * (k : ℝ) * (n + 1 : ℝ) ^ k := by positivity
  have hS0 := Finset.sum_nonneg fun W (_ : W ∈ Finset.univ) ↦ tensorNorm_nonneg (lieDeriv W T) p
  nlinarith [tensorNorm_nonneg T p]

private lemma tensorNorm_covDerivDir_smul_gen_le {c B : ℝ} (hB0 : 0 ≤ B) (hc : |c| ≤ B)
    (Z : KlainermanGen n) (T : TensorField n k F) (p : Spacetime n) :
    tensorNorm (covDerivDir (c • genVecField n Z p) T) p ≤
      B * ((1 + 2 * (k : ℝ) * (n + 1 : ℝ) ^ k) *
        (tensorNorm T p + ∑ W : KlainermanGen n, tensorNorm (lieDeriv W T) p)) := by
  rw [covDerivDir_smul_dir, tensorNorm_smul]
  exact mul_le_mul hc (tensorNorm_covDerivDir_genVecField_le Z T p) (tensorNorm_nonneg _ p) hB0

private lemma tensorNorm_covDerivDir_sum_smul_gen_le {m : ℕ} {c : Fin m → ℝ} {B : ℝ}
    (hB0 : 0 ≤ B) (hc : ∀ j, |c j| ≤ B) (Z : Fin m → KlainermanGen n) (T : TensorField n k F)
    (p : Spacetime n) :
    tensorNorm (covDerivDir (∑ j : Fin m, c j • genVecField n (Z j) p) T) p ≤
      (m : ℝ) * B * ((1 + 2 * (k : ℝ) * (n + 1 : ℝ) ^ k) *
        (tensorNorm T p + ∑ W : KlainermanGen n, tensorNorm (lieDeriv W T) p)) := by
  rw [covDerivDir_sum_dir]
  exact (tensorNorm_sum_le Finset.univ _ p).trans
    ((sum_fin_le fun j ↦ tensorNorm_covDerivDir_smul_gen_le hB0 (hc j) (Z j) T p).trans_eq
      (by ring))

private lemma tensorNorm_outgoingNull_le_tangGradNorm (T : TensorField n k F) (p : Spacetime n) :
    tensorNorm (covDerivDir (outgoingNull n p) T) p ≤ tangGradNorm T p := by
  rw [← tensorNorm_covDerivDir_field_eq, tensorNorm_def, tangGradNorm_def, tangGradNormSq_def]
  exact Real.sqrt_le_sqrt
    (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ tensorNormSq_nonneg _ p))

private lemma tensorNorm_angVec_le_tangGradNorm (T : TensorField n k F) (p : Spacetime n)
    (i : Fin n) : tensorNorm (covDerivDir (angVec n i p) T) p ≤ tangGradNorm T p := by
  have heq : tensorNorm (covDerivDir (angVec n i p) T) p = tensorNorm (angCovDeriv i T) p := by
    simp only [angCovDeriv_def, tensorNorm_def, tensorNormSq_def, covDerivDir_apply]
  rw [heq, tensorNorm_def, tangGradNorm_def, tangGradNormSq_def]
  refine Real.sqrt_le_sqrt ?_
  have hi : tensorNormSq (angCovDeriv i T) p ≤ ∑ j : Fin n, tensorNormSq (angCovDeriv j T) p :=
    Finset.single_le_sum (f := fun j ↦ tensorNormSq (angCovDeriv j T) p)
      (fun _ _ ↦ tensorNormSq_nonneg _ p) (Finset.mem_univ i)
  linarith [tensorNormSq_nonneg (fun q ↦ covDerivDir (outgoingNull n q) T q) p]

end DecayHelpers

private lemma radialDir_eq_sum_basisVec_succ {n : ℕ} (p : Spacetime n) :
    radialDir n p = ∑ j : Fin n, (p.2 j / ‖p.2‖) • basisVec n (Fin.succ j) := by
  conv_lhs => rw [← spacetime_eq_sum_coord_basisVec (radialDir n p), Fin.sum_univ_succ]
  simp [div_eq_inv_mul]

/-- Full covariant derivative Klainerman decay estimate: for `t = p.1 ≥ 0` and retarded coordinate
`q = |x| - t`, `(1 + |q|) |∇ T|_p` is bounded up to a constant depending only on `(n, k)` by
`|T|_p + ∑_Z |ℒ_Z T|_p`. -/
theorem one_add_abs_retardedQ_mul_tensorNorm_covDeriv_le (n k : ℕ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {F : Type u} [NormedAddCommGroup F] [NormedSpace ℝ F]
        {p : Spacetime n}, 0 ≤ p.1 → ∀ (T : TensorField n k F),
        (1 + |retardedQ n p|) * tensorNorm (covDeriv T) p ≤
          C * (tensorNorm T p + ∑ Z : KlainermanGen n, tensorNorm (lieDeriv Z T) p) := by
  set M : ℝ := 1 + 2 * (k : ℝ) * (n + 1 : ℝ) ^ k
  refine ⟨1 + (n + 1 : ℝ) * (n + 2 : ℝ) * M, by positivity, ?_⟩
  intro F _ _ p hp0 T
  set R : ℝ := tensorNorm T p + ∑ Z : KlainermanGen n, tensorNorm (lieDeriv Z T) p
  have hR0 : 0 ≤ R :=
    add_nonneg (tensorNorm_nonneg T p) (Finset.sum_nonneg fun _ _ ↦ tensorNorm_nonneg _ p)
  have hMR0 : 0 ≤ M * R := mul_nonneg (by positivity) hR0
  have h1 : tensorNorm (covDeriv T) p ≤ R :=
    (tensorNorm_covDeriv_le_sum_lieDeriv T p).trans
      (le_add_of_nonneg_left (tensorNorm_nonneg T p))
  have hq : |retardedQ n p| * tensorNorm (covDeriv T) p ≤ (n + 1 : ℝ) * (n + 2 : ℝ) * M * R := by
    have hr0 : 0 ≤ ‖p.2‖ := norm_nonneg p.2
    rcases eq_or_lt_of_le (add_nonneg hp0 hr0) with htr0 | htr_pos
    · have hp1 : p.1 = 0 := by linarith
      have hp2 : ‖p.2‖ = 0 := by linarith
      rw [retardedQ_apply, hp1, hp2, sub_zero, abs_zero, zero_mul]; positivity
    · have hcx (j : Fin n) : |p.2 j| ≤ p.1 + ‖p.2‖ :=
        (abs_coord_le_norm p.2 j).trans (le_add_of_nonneg_left hp0)
      have hct : |p.1| ≤ p.1 + ‖p.2‖ := by rw [abs_of_nonneg hp0]; linarith
      have hμ (μ : Fin (n + 1)) :
          |retardedQ n p| * tensorNorm (covDerivDir (basisVec n μ) T) p ≤
            (n + 2 : ℝ) * M * R := by
        have hprod : |‖p.2‖ ^ 2 - p.1 ^ 2| = (p.1 + ‖p.2‖) * |retardedQ n p| := by
          have hfac : ‖p.2‖ ^ 2 - p.1 ^ 2 = (p.1 + ‖p.2‖) * retardedQ n p := by
            rw [retardedQ_apply]; ring
          rw [hfac, abs_mul, abs_of_pos htr_pos]
        refine le_of_mul_le_mul_left ?_ htr_pos
        rw [← mul_assoc, ← hprod, ← tensorNorm_smul, ← covDerivDir_smul_dir]
        refine Fin.cases ?_ (fun i ↦ ?_) μ
        · rw [sub_sq_smul_basisVec_zero, covDerivDir_sub_dir]
          have hs := tensorNorm_covDerivDir_sum_smul_gen_le htr_pos.le hcx
            (fun j ↦ .lorentz 0 (Fin.succ j)) T p
          have hsc := tensorNorm_covDerivDir_smul_gen_le htr_pos.le hct .scaling T p
          have hsub := tensorNorm_sub_le
            (covDerivDir (∑ j : Fin n, p.2 j • genVecField n (.lorentz 0 (Fin.succ j)) p) T)
            (covDerivDir (p.1 • genVecField n .scaling p) T) p
          nlinarith
        · rw [sub_sq_smul_basisVec_succ, covDerivDir_add_dir, covDerivDir_sub_dir]
          have hsc := tensorNorm_covDerivDir_smul_gen_le htr_pos.le (hcx i) .scaling T p
          have hbst := tensorNorm_covDerivDir_smul_gen_le htr_pos.le hct
            (.lorentz 0 (Fin.succ i)) T p
          have hrot := tensorNorm_covDerivDir_sum_smul_gen_le htr_pos.le hcx
            (fun j ↦ .lorentz (Fin.succ i) (Fin.succ j)) T p
          have h12 := (tensorNorm_sub_le (covDerivDir (p.2 i • genVecField n .scaling p) T)
            (covDerivDir (p.1 • genVecField n (.lorentz 0 (Fin.succ i)) p) T) p).trans
            (add_le_add hsc hbst)
          have hadd := tensorNorm_add_le
            (covDerivDir (p.2 i • genVecField n .scaling p) T -
              covDerivDir (p.1 • genVecField n (.lorentz 0 (Fin.succ i)) p) T)
            (covDerivDir (∑ j : Fin n,
              p.2 j • genVecField n (.lorentz (Fin.succ i) (Fin.succ j)) p) T) p
          nlinarith
      refine (mul_le_mul_of_nonneg_left (tensorNorm_covDeriv_le_sum_basisVec T p)
        (abs_nonneg _)).trans ?_
      rw [Finset.mul_sum]; exact (sum_fin_le hμ).trans_eq (by push_cast; ring)
  nlinarith

/-- Light-cone tangential covariant derivative Klainerman decay estimate: for `t = p.1 ≥ 0`,
`p.2 ≠ 0`, and `q = |x| - t`, `(1 + t + |q|) |∂̄ T|_p` is bounded up to a constant depending only
on `(n, k)` by `|T|_p + ∑_Z |ℒ_Z T|_p`. -/
theorem one_add_time_add_abs_retardedQ_mul_tangGradNorm_le (n k : ℕ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {F : Type u} [NormedAddCommGroup F] [NormedSpace ℝ F]
        {p : Spacetime n}, 0 ≤ p.1 → p.2 ≠ 0 → ∀ (T : TensorField n k F),
        (1 + p.1 + |retardedQ n p|) * tangGradNorm T p ≤
          C * (tensorNorm T p + ∑ Z : KlainermanGen n, tensorNorm (lieDeriv Z T) p) := by
  set M : ℝ := 1 + 2 * (k : ℝ) * (n + 1 : ℝ) ^ k
  refine ⟨(n + 1 : ℝ) ^ 2 + 2 * ((n + 1 : ℝ) + (n : ℝ) * (2 * (n : ℝ) + 1)) * M,
    by positivity, ?_⟩
  intro F _ _ p hp0 hp T
  set R : ℝ := tensorNorm T p + ∑ Z : KlainermanGen n, tensorNorm (lieDeriv Z T) p
  have hR0 : 0 ≤ R :=
    add_nonneg (tensorNorm_nonneg T p) (Finset.sum_nonneg fun _ _ ↦ tensorNorm_nonneg _ p)
  have hM0 : 0 ≤ M := by positivity
  have hr_pos : 0 < ‖p.2‖ := norm_pos_iff.mpr hp
  have htr_nonneg : 0 ≤ p.1 + ‖p.2‖ := add_nonneg hp0 hr_pos.le
  have hrad_norm : tensorNorm (covDerivDir (radialDir n p) T) p ≤
      (n : ℝ) * tensorNorm (covDeriv T) p := by
    rw [radialDir_eq_sum_basisVec_succ p, covDerivDir_sum_dir]
    refine (tensorNorm_sum_le Finset.univ _ p).trans
      (sum_fin_le (B := tensorNorm (covDeriv T) p) fun j ↦ ?_)
    rw [covDerivDir_smul_dir, tensorNorm_smul]
    simpa using mul_le_mul (abs_coord_div_norm_le_one p.2 j)
      (tensorNorm_covDerivDir_basisVec_le T p (Fin.succ j)) (tensorNorm_nonneg _ p) zero_le_one
  have htang_sum : tangGradNorm T p ≤
      tensorNorm (covDerivDir (outgoingNull n p) T) p +
        ∑ i : Fin n, tensorNorm (covDerivDir (angVec n i p) T) p := by
    rw [tangGradNorm_def, tangGradNormSq_def]
    have hL_sq : tensorNormSq (fun q ↦ covDerivDir (outgoingNull n q) T q) p =
        tensorNorm (covDerivDir (outgoingNull n p) T) p ^ 2 := by
      rw [← tensorNorm_sq_eq, tensorNorm_covDerivDir_field_eq]
    have hang_sq (i : Fin n) : tensorNormSq (angCovDeriv i T) p =
        tensorNorm (covDerivDir (angVec n i p) T) p ^ 2 := by
      rw [← tensorNorm_sq_eq]; congr 1
      simp only [angCovDeriv_def, tensorNorm_def, tensorNormSq_def, covDerivDir_apply]
    simp_rw [hL_sq, hang_sq]
    have hs0 : 0 ≤ ∑ i : Fin n, tensorNorm (covDerivDir (angVec n i p) T) p :=
      Finset.sum_nonneg fun _ _ ↦ tensorNorm_nonneg _ p
    refine Real.sqrt_le_iff.mpr ⟨add_nonneg (tensorNorm_nonneg _ p) hs0, ?_⟩
    have hsub_sq := (Real.sqrt_le_iff.mp (sqrt_sum_sq_le_sum (s := Finset.univ)
      (f := fun i : Fin n ↦ tensorNorm (covDerivDir (angVec n i p) T) p)
      (fun _ _ ↦ tensorNorm_nonneg _ p))).2
    nlinarith [tensorNorm_nonneg (covDerivDir (outgoingNull n p) T) p]
  have h1 : tangGradNorm T p ≤ (n + 1 : ℝ) ^ 2 * R := by
    have hL1 : tensorNorm (covDerivDir (outgoingNull n p) T) p ≤
        (n + 1 : ℝ) * tensorNorm (covDeriv T) p := by
      rw [outgoingNull_apply, covDerivDir_add_dir]
      linarith [tensorNorm_covDerivDir_basisVec_le T p 0,
        tensorNorm_add_le (covDerivDir (basisVec n 0) T) (covDerivDir (radialDir n p) T) p]
    have hang1 (i : Fin n) : tensorNorm (covDerivDir (angVec n i p) T) p ≤
        (n + 1 : ℝ) * tensorNorm (covDeriv T) p := by
      rw [angVec_apply, covDerivDir_sub_dir, covDerivDir_smul_dir]
      have hr : tensorNorm ((p.2 i / ‖p.2‖) • covDerivDir (radialDir n p) T) p ≤
          (n : ℝ) * tensorNorm (covDeriv T) p := by
        rw [tensorNorm_smul]
        simpa using mul_le_mul (abs_coord_div_norm_le_one p.2 i) hrad_norm
          (tensorNorm_nonneg _ p) zero_le_one
      linarith [tensorNorm_covDerivDir_basisVec_le T p (Fin.succ i),
        tensorNorm_sub_le (covDerivDir (basisVec n (Fin.succ i)) T)
          ((p.2 i / ‖p.2‖) • covDerivDir (radialDir n p) T) p]
    have hcovR : tensorNorm (covDeriv T) p ≤ R :=
      (tensorNorm_covDeriv_le_sum_lieDeriv T p).trans
        (le_add_of_nonneg_left (tensorNorm_nonneg T p))
    have hsum_ang := sum_fin_le hang1
    nlinarith
  have hL_w : (p.1 + ‖p.2‖) * tensorNorm (covDerivDir (outgoingNull n p) T) p ≤
      (n + 1 : ℝ) * M * R := by
    rw [← abs_of_nonneg htr_nonneg, ← tensorNorm_smul, ← covDerivDir_smul_dir,
      add_spatialRadius_smul_outgoingNull hp, covDerivDir_add_dir]
    have hs1 := tensorNorm_covDerivDir_genVecField_le .scaling T p
    have hs2 := tensorNorm_covDerivDir_sum_smul_gen_le zero_le_one
      (abs_coord_div_norm_le_one p.2) (fun j ↦ .lorentz 0 (Fin.succ j)) T p
    let S_bst := ∑ j : Fin n, (p.2 j / ‖p.2‖) • genVecField n (.lorentz 0 (Fin.succ j)) p
    linarith [tensorNorm_add_le (covDerivDir (genVecField n .scaling p) T)
      (covDerivDir S_bst T) p]
  have hang_r (i : Fin n) : ‖p.2‖ * tensorNorm (covDerivDir (angVec n i p) T) p ≤
      (n : ℝ) * M * R := by
    have hvec : ‖p.2‖ • angVec n i p =
        ∑ j : Fin n, (p.2 j / ‖p.2‖) • genVecField n (.lorentz (Fin.succ i) (Fin.succ j)) p := by
      rw [angVec_eq_sum_lorentz_spatial hp i, Finset.smul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [smul_smul]; congr 1; field_simp [hr_pos.ne']
    rw [← abs_of_pos hr_pos, ← tensorNorm_smul, ← covDerivDir_smul_dir, hvec]
    have hs := tensorNorm_covDerivDir_sum_smul_gen_le zero_le_one
      (abs_coord_div_norm_le_one p.2) (fun j ↦ .lorentz (Fin.succ i) (Fin.succ j)) T p
    linarith
  have hang_t (i : Fin n) : p.1 * tensorNorm (covDerivDir (angVec n i p) T) p ≤
      ((n : ℝ) + 1) * M * R := by
    rcases eq_or_lt_of_le hp0 with ht0 | ht_pos
    · rw [← ht0, zero_mul]; positivity
    · let S_bst := ∑ j : Fin n, (p.2 j / ‖p.2‖) • genVecField n (.lorentz 0 (Fin.succ j)) p
      have hvec : p.1 • angVec n i p =
          genVecField n (.lorentz 0 (Fin.succ i)) p - (p.2 i / ‖p.2‖) • S_bst := by
        rw [angVec_eq_lorentz_boost hp ht_pos.ne' i, smul_smul, mul_inv_cancel₀ ht_pos.ne',
          one_smul]
      rw [← abs_of_pos ht_pos, ← tensorNorm_smul, ← covDerivDir_smul_dir, hvec,
        covDerivDir_sub_dir, covDerivDir_smul_dir]
      have hb1 := tensorNorm_covDerivDir_genVecField_le (.lorentz 0 (Fin.succ i)) T p
      have hsum := tensorNorm_covDerivDir_sum_smul_gen_le zero_le_one
        (abs_coord_div_norm_le_one p.2) (fun j ↦ .lorentz 0 (Fin.succ j)) T p
      have hb2 : tensorNorm ((p.2 i / ‖p.2‖) • covDerivDir S_bst T) p ≤ (n : ℝ) * (M * R) := by
        rw [tensorNorm_smul]
        exact (mul_le_mul (abs_coord_div_norm_le_one p.2 i) hsum
          (tensorNorm_nonneg _ p) zero_le_one).trans_eq (by ring)
      linarith [tensorNorm_sub_le (covDerivDir (genVecField n (.lorentz 0 (Fin.succ i)) p) T)
        ((p.2 i / ‖p.2‖) • covDerivDir S_bst T) p]
  have hang_tr : ∑ i : Fin n, (p.1 + ‖p.2‖) * tensorNorm (covDerivDir (angVec n i p) T) p ≤
      (n : ℝ) * ((2 * (n : ℝ) + 1) * M * R) :=
    sum_fin_le (B := (2 * (n : ℝ) + 1) * M * R) fun i ↦ by linarith [hang_t i, hang_r i]
  have htr_tang : (p.1 + ‖p.2‖) * tangGradNorm T p ≤
      ((n + 1 : ℝ) + (n : ℝ) * (2 * (n : ℝ) + 1)) * M * R := by
    refine (mul_le_mul_of_nonneg_left htang_sum htr_nonneg).trans ?_
    rw [mul_add, Finset.mul_sum]; linarith
  have hweight : 1 + p.1 + |retardedQ n p| ≤ 1 + 2 * (p.1 + ‖p.2‖) := by
    rw [retardedQ_apply]
    have habs : |‖p.2‖ - p.1| ≤ ‖p.2‖ + p.1 := by
      simpa [abs_of_nonneg hr_pos.le, abs_of_nonneg hp0] using abs_sub ‖p.2‖ p.1
    linarith
  nlinarith [tangGradNorm_nonneg T p]

/-! ### 2. Tangential Decoupling Inequality for Null-Frame Components -/

private lemma euclNorm_outgoingNull_le {n : ℕ} {p : Spacetime n} (hp : p.2 ≠ 0) :
    Real.sqrt ((outgoingNull n p).1 ^ 2 + ‖(outgoingNull n p).2‖ ^ 2) ≤ 2 := by
  have hunit : ‖‖p.2‖⁻¹ • p.2‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hp)]
  refine euclNorm_le_two_of_l1 ?_
  simp only [outgoingNull_apply, radialDir_apply, basisVec_zero, Prod.fst_add, Prod.snd_add,
    add_zero, zero_add, hunit]; norm_num

private lemma euclNorm_ingoingNull_le {n : ℕ} {p : Spacetime n} (hp : p.2 ≠ 0) :
    Real.sqrt ((ingoingNull n p).1 ^ 2 + ‖(ingoingNull n p).2‖ ^ 2) ≤ 2 := by
  have hunit : ‖‖p.2‖⁻¹ • p.2‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hp)]
  refine euclNorm_le_two_of_l1 ?_
  simp only [ingoingNull_apply, radialDir_apply, basisVec_zero, Prod.fst_sub, Prod.snd_sub,
    sub_zero, zero_sub, norm_neg, hunit]; norm_num

private lemma euclNorm_sphereTangentVec_le {n : ℕ} {x : EuclideanSpace ℝ (Fin n)}
    {e : Fin (n - 1) → EuclideanSpace ℝ (Fin n)} (he : IsSphereTangentFrame n x e)
    (A : Fin (n - 1)) :
    Real.sqrt ((sphereTangentVec n e A).1 ^ 2 + ‖(sphereTangentVec n e A).2‖ ^ 2) ≤ 2 :=
  euclNorm_le_two_of_l1 (by simp [sphereTangentVec_apply, he.orthonormal.1 A])

private lemma euclNorm_nullFrameVec_le {n : ℕ} {p : Spacetime n} (hp : p.2 ≠ 0)
    {e : Fin (n - 1) → EuclideanSpace ℝ (Fin n)} (he : IsSphereTangentFrame n p.2 e)
    (U : NullFrameIdx n) :
    Real.sqrt ((nullFrameVec n p e U).1 ^ 2 + ‖(nullFrameVec n p e U).2‖ ^ 2) ≤ 2 := by
  cases U with
  | Lb => rw [nullFrameVec_Lb]; exact euclNorm_ingoingNull_le hp
  | tang W =>
    cases W with
    | L => rw [nullFrameVec_tang, tangFrameVec_L]; exact euclNorm_outgoingNull_le hp
    | sph A => rw [nullFrameVec_tang, tangFrameVec_sph]; exact euclNorm_sphereTangentVec_le he A

private lemma tensor_eval_le_two_pow {n k : ℕ} {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (M : TensorField n k F) (p : Spacetime n) {v : Fin k → Spacetime n}
    (hv : ∀ i, Real.sqrt ((v i).1 ^ 2 + ‖(v i).2‖ ^ 2) ≤ 2) :
    ‖M p v‖ ≤ (2 : ℝ) ^ k * tensorNorm M p := by
  refine (norm_eval_le_tensorNorm M p v).trans
    (mul_le_mul_of_nonneg_right ?_ (tensorNorm_nonneg M p))
  simpa using prod_le_pow_card Finset.univ zero_le_two
    (fun i _ ↦ Real.sqrt_nonneg _) (fun i _ ↦ hv i)

private def evalSlot {n k : ℕ} {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (M : TensorVal n k G) (v : Fin k → Spacetime n) (r : Fin k) : Spacetime n →ₗ[ℝ] G where
  toFun w := M (Function.update v r w)
  map_add' w₁ w₂ := by
    simpa only [Function.update_idem] using M.map_update_add (Function.update v r w₁) r w₁ w₂
  map_smul' c w := by
    simpa only [Function.update_idem, RingHom.id_apply] using
      M.map_update_smul (Function.update v r w) r c w

private lemma sum_boost_genLinMap_apply {n : ℕ} (p w : Spacetime n) :
    (∑ j : Fin n, (p.2 j / ‖p.2‖) • genLinMap n (.lorentz 0 (Fin.succ j)) w) =
      (@inner ℝ (EuclideanSpace ℝ (Fin n)) _ (‖p.2‖⁻¹ • p.2) w.2) • basisVec n 0 +
        w.1 • radialDir n p := by
  have hexp (j : Fin n) : genLinMap n (.lorentz 0 (Fin.succ j)) w =
      w.2 j • basisVec n 0 + w.1 • basisVec n (Fin.succ j) := by
    rw [genLinMap_lorentz_apply, loweredCoord_succ_apply, loweredCoord_zero_apply, neg_smul,
      sub_neg_eq_add]
  simp_rw [hexp, smul_add, Finset.sum_add_distrib, smul_smul]
  congr 1
  · rw [← Finset.sum_smul, PiLp.inner_apply]
    congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by simp [div_eq_inv_mul]; ring
  · rw [radialDir_eq_sum_basisVec_succ p, Finset.smul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by rw [smul_smul, mul_comm]

private lemma boost_genLinMap_nullFrameVec_eigen {n : ℕ} {p : Spacetime n} (hp : p.2 ≠ 0)
    {e : Fin (n - 1) → EuclideanSpace ℝ (Fin n)} (he : IsSphereTangentFrame n p.2 e)
    (idx : NullFrameIdx n) :
    ∃ c : ℝ, |c| ≤ 1 ∧
      (∑ j : Fin n, (p.2 j / ‖p.2‖) •
        genLinMap n (.lorentz 0 (Fin.succ j)) (nullFrameVec n p e idx)) =
      c • nullFrameVec n p e idx := by
  have hr_ne : ‖p.2‖ ≠ 0 := norm_ne_zero_iff.mpr hp
  have hunit : ⟪‖p.2‖⁻¹ • p.2, ‖p.2‖⁻¹ • p.2⟫_ℝ = 1 := by
    rw [real_inner_self_eq_norm_sq, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
      inv_mul_cancel₀ hr_ne, one_pow]
  cases idx with
  | Lb =>
    refine ⟨-1, by norm_num, ?_⟩
    rw [nullFrameVec_Lb, sum_boost_genLinMap_apply]
    simp only [ingoingNull_apply, radialDir_apply, basisVec_zero, Prod.fst_sub, Prod.snd_sub,
      sub_zero, zero_sub, inner_neg_right, hunit]
    module
  | tang W =>
    cases W with
    | L =>
      refine ⟨1, by norm_num, ?_⟩
      rw [nullFrameVec_tang, tangFrameVec_L, sum_boost_genLinMap_apply]
      simp only [outgoingNull_apply, radialDir_apply, basisVec_zero, Prod.fst_add, Prod.snd_add,
        add_zero, zero_add, hunit, one_smul]
    | sph A =>
      refine ⟨0, by norm_num, ?_⟩
      rw [nullFrameVec_tang, tangFrameVec_sph, sum_boost_genLinMap_apply]
      have horth : ⟪‖p.2‖⁻¹ • p.2, e A⟫_ℝ = 0 := by
        rw [real_inner_smul_left, real_inner_comm, he.orth_radial A, mul_zero]
      simp [sphereTangentVec_apply, horth]

private lemma abs_retardedQ_mul_ingoingNull_eval_le {n k : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {p : Spacetime n} (hp : p.2 ≠ 0)
    {e : Fin (n - 1) → EuclideanSpace ℝ (Fin n)} (he : IsSphereTangentFrame n p.2 e)
    (Ψ : TensorField n k F) (u : Fin k → NullFrameIdx n) :
    |retardedQ n p| * ‖covDerivDir (ingoingNull n p) Ψ p (fun i ↦ nullFrameVec n p e (u i))‖ ≤
      (2 * (k : ℝ) + (n : ℝ) + 1) *
        (‖Ψ p (fun i ↦ nullFrameVec n p e (u i))‖ +
          ∑ Z : KlainermanGen n, ‖lieDeriv Z Ψ p (fun i ↦ nullFrameVec n p e (u i))‖) := by
  let v : Fin k → Spacetime n := fun i ↦ nullFrameVec n p e (u i)
  let R_comp : ℝ := ‖Ψ p v‖ + ∑ Z : KlainermanGen n, ‖lieDeriv Z Ψ p v‖
  have hsmul : |retardedQ n p| * ‖covDerivDir (ingoingNull n p) Ψ p v‖ =
      ‖covDerivDir ((p.1 - ‖p.2‖) • ingoingNull n p) Ψ p v‖ := by
    rw [covDerivDir_smul_dir]
    change |retardedQ n p| * _ = ‖(p.1 - ‖p.2‖) • covDerivDir (ingoingNull n p) Ψ p v‖
    rw [norm_smul, Real.norm_eq_abs, retardedQ_apply, abs_sub_comm]
  rw [hsmul, sub_spatialRadius_smul_ingoingNull hp, covDerivDir_sub_dir, covDerivDir_sum_dir]
  let a_vec : F := covDerivDir (genVecField n .scaling p) Ψ p v
  let b_vec : F := (∑ j : Fin n,
    covDerivDir ((p.2 j / ‖p.2‖) • genVecField n (.lorentz 0 (Fin.succ j)) p) Ψ) p v
  change ‖a_vec - b_vec‖ ≤ (2 * (k : ℝ) + (n : ℝ) + 1) * R_comp
  have hsc : ‖a_vec‖ ≤ ‖lieDeriv .scaling Ψ p v‖ + (k : ℝ) * ‖Ψ p v‖ := by
    dsimp [a_vec]; rw [covDerivDir_genVecField_apply]
    have hupd : ∑ r : Fin k, Ψ p (Function.update v r (genLinMap n .scaling (v r))) =
        (k : ℝ) • Ψ p v := by
      have hr (r : Fin k) :
          Ψ p (Function.update v r (genLinMap n .scaling (v r))) = Ψ p v := by
        rw [genLinMap_scaling, ContinuousLinearMap.id_apply,
          Function.update_eq_self_iff.mpr rfl]
      simp_rw [hr, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        Nat.cast_smul_eq_nsmul]
    rw [hupd]; refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg k)]
  have hbst : ‖b_vec‖ ≤
      (∑ j : Fin n, ‖lieDeriv (.lorentz 0 (Fin.succ j)) Ψ p v‖) + (k : ℝ) * ‖Ψ p v‖ := by
    have hexp : b_vec =
        (∑ j : Fin n, (p.2 j / ‖p.2‖) • lieDeriv (.lorentz 0 (Fin.succ j)) Ψ p v) -
          ∑ r : Fin k, Ψ p (Function.update v r (∑ j : Fin n, (p.2 j / ‖p.2‖) •
            genLinMap n (.lorentz 0 (Fin.succ j)) (v r))) := by
      dsimp [b_vec]; rw [Finset.sum_apply, sum_apply]
      have hj (j : Fin n) :
          covDerivDir ((p.2 j / ‖p.2‖) • genVecField n (.lorentz 0 (Fin.succ j)) p) Ψ p v =
            (p.2 j / ‖p.2‖) • lieDeriv (.lorentz 0 (Fin.succ j)) Ψ p v -
              ∑ r : Fin k, (p.2 j / ‖p.2‖) • Ψ p (Function.update v r
                (genLinMap n (.lorentz 0 (Fin.succ j)) (v r))) := by
        rw [covDerivDir_smul_dir]
        change (p.2 j / ‖p.2‖) •
          covDerivDir (genVecField n (.lorentz 0 (Fin.succ j)) p) Ψ p v = _
        rw [covDerivDir_genVecField_apply, smul_sub, Finset.smul_sum]
      simp_rw [hj, Finset.sum_sub_distrib]; congr 1; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      change ∑ j : Fin n, (p.2 j / ‖p.2‖) •
          evalSlot (Ψ p) v r (genLinMap n (.lorentz 0 (Fin.succ j)) (v r)) =
        evalSlot (Ψ p) v r
          (∑ j : Fin n, (p.2 j / ‖p.2‖) • genLinMap n (.lorentz 0 (Fin.succ j)) (v r))
      rw [map_sum]; exact Finset.sum_congr rfl fun _ _ ↦ (map_smul _ _ _).symm
    rw [hexp]; refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
    · refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
      rw [norm_smul, Real.norm_eq_abs]
      simpa using mul_le_mul (abs_coord_div_norm_le_one p.2 j) le_rfl (norm_nonneg _) zero_le_one
    · refine (norm_sum_le _ _).trans (sum_fin_le (B := ‖Ψ p v‖) fun r ↦ ?_)
      obtain ⟨c, hc, hceig⟩ := boost_genLinMap_nullFrameVec_eigen hp he (u r)
      change ‖evalSlot (Ψ p) v r _‖ ≤ ‖Ψ p v‖
      rw [hceig, map_smul]
      have hvself : evalSlot (Ψ p) v r (v r) = Ψ p v := by
        change Ψ p (Function.update v r (v r)) = Ψ p v
        rw [Function.update_eq_self_iff.mpr rfl]
      rw [hvself, norm_smul, Real.norm_eq_abs]
      simpa using mul_le_mul hc le_rfl (norm_nonneg _) zero_le_one
  have hsc_le : ‖lieDeriv .scaling Ψ p v‖ ≤ R_comp :=
    (Finset.single_le_sum (f := fun Z ↦ ‖lieDeriv Z Ψ p v‖)
      (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ .scaling)).trans
      (le_add_of_nonneg_left (norm_nonneg _))
  have hbst_sum_le : ∑ j : Fin n, ‖lieDeriv (.lorentz 0 (Fin.succ j)) Ψ p v‖ ≤
      (n : ℝ) * R_comp :=
    sum_fin_le (B := R_comp) fun j ↦
      (Finset.single_le_sum (f := fun Z ↦ ‖lieDeriv Z Ψ p v‖)
        (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ _)).trans
        (le_add_of_nonneg_left (norm_nonneg _))
  have hkΨ : (k : ℝ) * ‖Ψ p v‖ ≤ (k : ℝ) * R_comp :=
    mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)) (Nat.cast_nonneg k)
  exact ((norm_sub_le a_vec b_vec).trans
    (add_le_add (hsc.trans (add_le_add hsc_le hkΨ))
      (hbst.trans (add_le_add hbst_sum_le hkΨ)))).trans_eq (by ring)

/-- Arbitrary-rank tangential decoupling inequality: for `t = p.1 ≥ 0`, `p.2 ≠ 0`, any spherical
tangent frame `{e_A}` at `p.2`, any `k`-covariant tensor field `Ψ`, and any null-frame multi-index
`u : Fin k → NullFrameIdx n`, the full coordinate gradient norm of `Ψ` evaluated at `u` is bounded
up to a constant depending only on `(n, k)` by `(1 + t + |q|)⁻¹ (|Ψ|_p + ∑_Z |ℒ_Z Ψ|_p)` plus
`(1 + |q|)⁻¹ (|Ψ_u|_p + ∑_Z |(ℒ_Z Ψ)_u|_p)`. -/
theorem nullFrame_covDeriv_decoupling_le (n k : ℕ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {F : Type u} [NormedAddCommGroup F] [NormedSpace ℝ F]
        {p : Spacetime n}, 0 ≤ p.1 → p.2 ≠ 0 →
        ∀ {e : Fin (n - 1) → EuclideanSpace ℝ (Fin n)}, IsSphereTangentFrame n p.2 e →
        ∀ (Ψ : TensorField n k F) (u : Fin k → NullFrameIdx n),
          Real.sqrt (∑ μ : Fin (n + 1),
              ‖covDeriv Ψ p (Fin.cons (basisVec n μ) (fun i ↦ nullFrameVec n p e (u i)))‖ ^ 2) ≤
            C * ((1 + p.1 + |retardedQ n p|)⁻¹ *
                (tensorNorm Ψ p + ∑ Z : KlainermanGen n, tensorNorm (lieDeriv Z Ψ) p) +
              (1 + |retardedQ n p|)⁻¹ *
                (‖Ψ p (fun i ↦ nullFrameVec n p e (u i))‖ +
                  ∑ Z : KlainermanGen n,
                    ‖lieDeriv Z Ψ p (fun i ↦ nullFrameVec n p e (u i))‖)) := by
  obtain ⟨C_tg, hC_tg_pos, hC_tg⟩ := one_add_time_add_abs_retardedQ_mul_tangGradNorm_le n k
  let C_Lb : ℝ := 2 * (2 * (k : ℝ) + (n : ℝ) + 1)
  refine ⟨2 + (n + 1 : ℝ) * (2 * (2 : ℝ) ^ k * C_tg + C_Lb), by positivity, ?_⟩
  intro F _ _ p hp0 hp e he Ψ u
  let v : Fin k → Spacetime n := fun i ↦ nullFrameVec n p e (u i)
  let R_full : ℝ := tensorNorm Ψ p + ∑ Z : KlainermanGen n, tensorNorm (lieDeriv Z Ψ) p
  let R_comp : ℝ := ‖Ψ p v‖ + ∑ Z : KlainermanGen n, ‖lieDeriv Z Ψ p v‖
  let term1 : ℝ := (1 + p.1 + |retardedQ n p|)⁻¹ * R_full
  let term2 : ℝ := (1 + |retardedQ n p|)⁻¹ * R_comp
  let W : ℝ := term1 + term2
  have hRf0 : 0 ≤ R_full :=
    add_nonneg (tensorNorm_nonneg Ψ p) (Finset.sum_nonneg fun _ _ ↦ tensorNorm_nonneg _ p)
  have hRc0 : 0 ≤ R_comp :=
    add_nonneg (norm_nonneg _) (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
  have hw1_pos : 0 < 1 + p.1 + |retardedQ n p| := by linarith [abs_nonneg (retardedQ n p)]
  have hw2_pos : 0 < 1 + |retardedQ n p| := by linarith [abs_nonneg (retardedQ n p)]
  have hterm1_0 : 0 ≤ term1 := by positivity
  have hterm2_0 : 0 ≤ term2 := by positivity
  have hW0 : 0 ≤ W := add_nonneg hterm1_0 hterm2_0
  have hterm1_W : term1 ≤ W := le_add_of_nonneg_right hterm2_0
  have hterm2_W : term2 ≤ W := le_add_of_nonneg_left hterm1_0
  have hlhs_le_sum :
      Real.sqrt (∑ μ : Fin (n + 1), ‖covDeriv Ψ p (Fin.cons (basisVec n μ) v)‖ ^ 2) ≤
        ∑ μ : Fin (n + 1), ‖covDeriv Ψ p (Fin.cons (basisVec n μ) v)‖ :=
    sqrt_sum_sq_le_sum Finset.univ fun _ _ ↦ norm_nonneg _
  rcases le_total |retardedQ n p| 1 with hq_le | hq_ge
  · have hinv_ge : 1 ≤ 2 * (1 + |retardedQ n p|)⁻¹ := by
      have hm := mul_le_mul_of_nonneg_right (by linarith : 1 + |retardedQ n p| ≤ 2)
        (inv_nonneg.mpr hw2_pos.le)
      rwa [mul_inv_cancel₀ hw2_pos.ne'] at hm
    have hinj : Function.Injective (KlainermanGen.trans : Fin (n + 1) → KlainermanGen n) :=
      fun _ _ h ↦ by cases h; rfl
    have hsum_trans :
        ∑ μ : Fin (n + 1), ‖covDeriv Ψ p (Fin.cons (basisVec n μ) v)‖ ≤ R_comp := by
      simp_rw [← lieDeriv_trans_eq_covDeriv _ Ψ p v]
      rw [← Finset.sum_image (f := fun Z ↦ ‖lieDeriv Z Ψ p v‖) fun _ _ _ _ h ↦ hinj h]
      exact (Finset.sum_le_univ_sum_of_nonneg fun _ ↦ norm_nonneg _).trans
        (le_add_of_nonneg_left (norm_nonneg _))
    have hmain : Real.sqrt (∑ μ : Fin (n + 1), ‖covDeriv Ψ p (Fin.cons (basisVec n μ) v)‖ ^ 2) ≤
        2 * W := by
      have h1 := hlhs_le_sum.trans hsum_trans
      have h2 := mul_le_mul_of_nonneg_right hinv_ge hRc0
      dsimp [term2] at hterm2_W; linarith
    exact hmain.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) hW0)
  · have hq_pos : 0 < |retardedQ n p| := lt_of_lt_of_le zero_lt_one hq_ge
    have hinv_q : |retardedQ n p|⁻¹ ≤ 2 * (1 + |retardedQ n p|)⁻¹ := by
      have hm := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (by linarith : 1 + |retardedQ n p| ≤ 2 * |retardedQ n p|)
          (inv_nonneg.mpr hw2_pos.le))
        (inv_nonneg.mpr hq_pos.le)
      rw [mul_inv_cancel₀ hw2_pos.ne', mul_one] at hm
      exact hm.trans_eq (by
        calc |retardedQ n p|⁻¹ * (2 * |retardedQ n p| * (1 + |retardedQ n p|)⁻¹)
            = 2 * (|retardedQ n p|⁻¹ * |retardedQ n p|) * (1 + |retardedQ n p|)⁻¹ := by ring
          _ = 2 * (1 + |retardedQ n p|)⁻¹ := by rw [inv_mul_cancel₀ hq_pos.ne', mul_one])
    have heval_v (M : TensorField n k F) : ‖M p v‖ ≤ (2 : ℝ) ^ k * tensorNorm M p :=
      tensor_eval_le_two_pow M p fun i ↦ euclNorm_nullFrameVec_le hp he (u i)
    have hcoord_le (μ : Fin (n + 1)) :
        ‖covDeriv Ψ p (Fin.cons (basisVec n μ) v)‖ ≤
          2 * (2 : ℝ) ^ k * tangGradNorm Ψ p + ‖covDerivDir (ingoingNull n p) Ψ p v‖ := by
      rw [covDeriv_apply, Fin.cons_zero, Fin.tail_cons, ← covDerivDir_apply]
      have hL_v : ‖covDerivDir (outgoingNull n p) Ψ p v‖ ≤ (2 : ℝ) ^ k * tangGradNorm Ψ p :=
        (heval_v _).trans (mul_le_mul_of_nonneg_left
          (tensorNorm_outgoingNull_le_tangGradNorm Ψ p) (by positivity))
      refine Fin.cases ?_ (fun i ↦ ?_) μ
      · rw [basisVec_zero_eq_outgoingNull_add_ingoingNull p, covDerivDir_smul_dir,
          covDerivDir_add_dir]
        change ‖(1 / 2 : ℝ) • (covDerivDir (outgoingNull n p) Ψ p v +
          covDerivDir (ingoingNull n p) Ψ p v)‖ ≤ _
        rw [norm_smul, Real.norm_eq_abs, show |(1 / 2 : ℝ)| = 1 / 2 by norm_num]
        linarith [norm_add_le (covDerivDir (outgoingNull n p) Ψ p v)
          (covDerivDir (ingoingNull n p) Ψ p v),
          norm_nonneg (covDerivDir (ingoingNull n p) Ψ p v),
          mul_nonneg (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ k) (tangGradNorm_nonneg Ψ p)]
      · rw [basisVec_succ_eq_angVec_add_radialDir i p,
          radialDir_eq_outgoingNull_sub_ingoingNull p,
          covDerivDir_add_dir, covDerivDir_smul_dir, covDerivDir_smul_dir, covDerivDir_sub_dir]
        change ‖covDerivDir (angVec n i p) Ψ p v +
          (p.2 i / ‖p.2‖) • (1 / 2 : ℝ) •
            (covDerivDir (outgoingNull n p) Ψ p v - covDerivDir (ingoingNull n p) Ψ p v)‖ ≤ _
        have hang_v : ‖covDerivDir (angVec n i p) Ψ p v‖ ≤ (2 : ℝ) ^ k * tangGradNorm Ψ p :=
          (heval_v _).trans (mul_le_mul_of_nonneg_left
            (tensorNorm_angVec_le_tangGradNorm Ψ p i) (by positivity))
        have hrad_v : ‖(p.2 i / ‖p.2‖) • (1 / 2 : ℝ) •
            (covDerivDir (outgoingNull n p) Ψ p v - covDerivDir (ingoingNull n p) Ψ p v)‖ ≤
            (1 / 2 : ℝ) * (‖covDerivDir (outgoingNull n p) Ψ p v‖ +
              ‖covDerivDir (ingoingNull n p) Ψ p v‖) := by
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
            show |(1 / 2 : ℝ)| = 1 / 2 by norm_num]
          simpa using mul_le_mul (abs_coord_div_norm_le_one p.2 i)
            (mul_le_mul_of_nonneg_left (norm_sub_le _ _) (by norm_num))
            (by positivity) zero_le_one
        linarith [norm_add_le (covDerivDir (angVec n i p) Ψ p v)
          ((p.2 i / ‖p.2‖) • (1 / 2 : ℝ) •
            (covDerivDir (outgoingNull n p) Ψ p v - covDerivDir (ingoingNull n p) Ψ p v)),
          norm_nonneg (covDerivDir (outgoingNull n p) Ψ p v),
          norm_nonneg (covDerivDir (ingoingNull n p) Ψ p v)]
    have hLb_bound : ‖covDerivDir (ingoingNull n p) Ψ p v‖ ≤ C_Lb * W := by
      have hdiv : ‖covDerivDir (ingoingNull n p) Ψ p v‖ ≤
          |retardedQ n p|⁻¹ * ((2 * (k : ℝ) + (n : ℝ) + 1) * R_comp) := by
        have hm := mul_le_mul_of_nonneg_left
          (abs_retardedQ_mul_ingoingNull_eval_le hp he Ψ u) (inv_nonneg.mpr hq_pos.le)
        rwa [← mul_assoc, inv_mul_cancel₀ hq_pos.ne', one_mul] at hm
      have hmul_inv :
          |retardedQ n p|⁻¹ * ((2 * (k : ℝ) + (n : ℝ) + 1) * R_comp) ≤ C_Lb * term2 :=
        (mul_le_mul_of_nonneg_right hinv_q
          (mul_nonneg (by positivity : (0 : ℝ) ≤ 2 * (k : ℝ) + (n : ℝ) + 1) hRc0)).trans_eq
          (by ring)
      exact (hdiv.trans hmul_inv).trans
        (mul_le_mul_of_nonneg_left hterm2_W (by positivity : 0 ≤ C_Lb))
    have htg_le : tangGradNorm Ψ p ≤ C_tg * W := by
      have hm := mul_le_mul_of_nonneg_left (hC_tg hp0 hp Ψ) (inv_nonneg.mpr hw1_pos.le)
      rw [← mul_assoc, inv_mul_cancel₀ hw1_pos.ne', one_mul] at hm
      exact (hm.trans_eq (by dsimp [term1]; ring)).trans
        (mul_le_mul_of_nonneg_left hterm1_W hC_tg_pos.le)
    have hsum_all : ∑ μ : Fin (n + 1), ‖covDeriv Ψ p (Fin.cons (basisVec n μ) v)‖ ≤
        (n + 1 : ℝ) * (2 * (2 : ℝ) ^ k * tangGradNorm Ψ p +
          ‖covDerivDir (ingoingNull n p) Ψ p v‖) :=
      (sum_fin_le hcoord_le).trans_eq (by push_cast; ring)
    have hcomb : (n + 1 : ℝ) * (2 * (2 : ℝ) ^ k * tangGradNorm Ψ p +
        ‖covDerivDir (ingoingNull n p) Ψ p v‖) ≤
        ((n + 1 : ℝ) * (2 * (2 : ℝ) ^ k * C_tg + C_Lb)) * W :=
      (mul_le_mul_of_nonneg_left
        (add_le_add (mul_le_mul_of_nonneg_left htg_le (by positivity)) hLb_bound)
        (by positivity)).trans_eq (by ring)
    exact ((hlhs_le_sum.trans hsum_all).trans hcomb).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_two) hW0)

/-- Two-tensor tangential decoupling inequality: for `t = p.1 ≥ 0`, `p.2 ≠ 0`, any spherical
tangent frame `{e_A}` at `p.2`, `Ψ : TensorField n 2 F`, `U : NullFrameIdx n`, and
`V : TangFrameIdx n`, the Euclidean coordinate gradient norm of `Ψ(U, V)` is bounded up to a
constant depending only on `n` by `(1 + t + |q|)⁻¹ (|Ψ|_p + ∑_Z |ℒ_Z Ψ|_p)` plus
`(1 + |q|)⁻¹ ∑_{U', V'} (|Ψ(U', V')| + ∑_Z |(ℒ_Z Ψ)(U', V')|)`. -/
theorem tangential_decoupling_twoTensor_le (n : ℕ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {F : Type u} [NormedAddCommGroup F] [NormedSpace ℝ F]
        {p : Spacetime n}, 0 ≤ p.1 → p.2 ≠ 0 →
        ∀ {e : Fin (n - 1) → EuclideanSpace ℝ (Fin n)}, IsSphereTangentFrame n p.2 e →
        ∀ (Ψ : TensorField n 2 F) (U : NullFrameIdx n) (V : TangFrameIdx n),
          Real.sqrt (∑ μ : Fin (n + 1),
              ‖covDeriv Ψ p ![basisVec n μ, nullFrameVec n p e U, tangFrameVec n p e V]‖ ^ 2) ≤
            C * ((1 + p.1 + |retardedQ n p|)⁻¹ *
                (tensorNorm Ψ p + ∑ Z : KlainermanGen n, tensorNorm (lieDeriv Z Ψ) p) +
              (1 + |retardedQ n p|)⁻¹ *
                ∑ U' : NullFrameIdx n, ∑ V' : TangFrameIdx n,
                  (‖Ψ p ![nullFrameVec n p e U', tangFrameVec n p e V']‖ +
                    ∑ Z : KlainermanGen n,
                      ‖lieDeriv Z Ψ p ![nullFrameVec n p e U', tangFrameVec n p e V']‖)) := by
  obtain ⟨C, hC_pos, hC⟩ := nullFrame_covDeriv_decoupling_le n 2
  refine ⟨C, hC_pos, ?_⟩
  intro F _ _ p hp0 hp e he Ψ U V
  have hmain := hC hp0 hp he Ψ ![U, .tang V]
  have htuple : (fun i : Fin 2 ↦ nullFrameVec n p e (![U, .tang V] i)) =
      ![nullFrameVec n p e U, tangFrameVec n p e V] := by
    ext i : 1; fin_cases i <;> simp
  have hcons (μ : Fin (n + 1)) :
      Fin.cons (basisVec n μ) ![nullFrameVec n p e U, tangFrameVec n p e V] =
        ![basisVec n μ, nullFrameVec n p e U, tangFrameVec n p e V] := by
    ext i : 1; fin_cases i <;> rfl
  rw [htuple] at hmain; simp_rw [hcons] at hmain
  refine hmain.trans (mul_le_mul_of_nonneg_left (add_le_add_right ?_ _) hC_pos.le)
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (by linarith [abs_nonneg (retardedQ n p)]))
  let term (U' : NullFrameIdx n) (V' : TangFrameIdx n) : ℝ :=
    ‖Ψ p ![nullFrameVec n p e U', tangFrameVec n p e V']‖ +
      ∑ Z : KlainermanGen n, ‖lieDeriv Z Ψ p ![nullFrameVec n p e U', tangFrameVec n p e V']‖
  have hterm0 (U' : NullFrameIdx n) (V' : TangFrameIdx n) : 0 ≤ term U' V' :=
    add_nonneg (norm_nonneg _) (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
  exact (Finset.single_le_sum (fun V' _ ↦ hterm0 U V') (Finset.mem_univ V)).trans
    (Finset.single_le_sum (fun U' _ ↦ Finset.sum_nonneg fun V' _ ↦ hterm0 U' V')
      (Finset.mem_univ U))

end KlainermanWave
