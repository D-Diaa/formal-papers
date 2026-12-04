/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.NonlinearPotentialPDE.BallHessianBounds

import PaperLib.Analysis.NonlinearPotentialPDE.BallHolderSpace
import PaperLib.Analysis.NonlinearPotentialPDE.InteriorEvansKrylov
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Orthogonal Frames and Radial Derivative Identities on the Unit Ball

This module completes the global $C^2(\overline{B_1})$ a priori estimate for classical solutions
$v \in C^4(B_1) \cap C^2(\overline{B_1})$ of $S_k(D^2 v)^{1/k} = g > 0$ on `ball (0 : ℝ^{n+1}) 1`
with smooth boundary data $v = \varphi$ on `sphere (0 : ℝ^{n+1}) 1`:

1. Orthogonal-frame invariants (`rotateToE0`, `newtonTensor_conj_orth`, `mem_kHessianCone_of_limit`,
   spectral/Newton-tensor bounds, and symmetric bilinear polarization).
2. Radial-derivative PDE identity `∑ a_{ab} ∂_{ab}(Dv(x)(x)) = 2 g(x) + Dg(x)(x)` and smooth
   local tangent frames near `e₀`.
3. Boundary pure normal $C^2$ bound (`ball_kHessian_bdry_normal_c2_bound`) via the
   Ivochkina–CNS–Trudinger barrier at a boundary minimizer of $q \mapsto q^\top T_{k-1} q$.
4. Global $C^2$ a priori bound (`exists_ball_kHessian_apriori_c2`) combining boundary $C^2$
   reconstruction, interior pure directional upper bounds via concavity of $S_k^{1/k}$, lower bounds
   via $S_1 > 0$, and polarization.
-/

public section

noncomputable section

open Filter Matrix Metric Set Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace TauCeti.PDE

variable {n : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin (n + 1))
local notation "Bilin" => (EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ]
  EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] ℝ)

/-! ### 1. Orthogonal Frames, Boundary Cone Membership, and Spectral Bounds -/

/-- Orthogonal linear isometry equivalence mapping `e₀` to a given unit vector `q`. -/
def rotateToE0 (q : E) (hq : ‖q‖ = 1) : E ≃ₗᵢ[ℝ] E :=
  (rotateToNegE0 (-q) (by simpa using hq)).symm

theorem rotateToE0_apply_zero {q : E} (hq : ‖q‖ = 1) :
    rotateToE0 q hq (EuclideanSpace.single (0 : Fin (n + 1)) 1) = q := by
  have h1 : rotateToNegE0 (-q) (by simpa using hq) (-q) =
      -EuclideanSpace.single (0 : Fin (n + 1)) 1 :=
    rotateToNegE0_apply_self (by simpa using hq)
  have h2 : rotateToNegE0 (-q) (by simpa using hq) q =
      EuclideanSpace.single (0 : Fin (n + 1)) 1 := by
    have := congrArg Neg.neg h1
    simpa [map_neg] using this
  simpa [rotateToE0] using
    (congrArg (rotateToNegE0 (-q) (by simpa using hq)).symm h2).symm

/-- Coordinate matrix of a linear isometry `Q : E ≃ₗᵢ[ℝ] E` in the standard basis. -/
def frameOrthMat (Q : E ≃ₗᵢ[ℝ] E) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  Matrix.of fun i j => Q (EuclideanSpace.single j 1) i

@[simp]
theorem frameOrthMat_apply (Q : E ≃ₗᵢ[ℝ] E) (i j : Fin (n + 1)) :
    frameOrthMat Q i j = Q (EuclideanSpace.single j 1) i := by rfl

theorem frameOrthMat_transpose_mul (Q : E ≃ₗᵢ[ℝ] E) :
    (frameOrthMat Q)ᵀ * frameOrthMat Q = 1 := by
  ext a b
  simp only [Matrix.mul_apply, Matrix.transpose_apply, frameOrthMat, Matrix.of_apply,
    Matrix.one_apply]
  have h1 : ∑ i : Fin (n + 1), Q (EuclideanSpace.single a 1) i *
      Q (EuclideanSpace.single b 1) i =
      ⟪Q (EuclideanSpace.single a 1), Q (EuclideanSpace.single b 1)⟫ := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp [dotProduct, mul_comm]
  rw [h1, Q.inner_map_map]
  by_cases hab : a = b
  · subst hab
    rw [real_inner_self_eq_norm_sq, PiLp.norm_single]
    simp
  · rw [EuclideanSpace.inner_single_left]
    simp [hab]

theorem symMat_conjBilin_eq (Q : E ≃ₗᵢ[ℝ] E) (B : Bilin) :
    symMat (conjBilin Q B) = (frameOrthMat Q)ᵀ * symMat B * frameOrthMat Q := by
  have hexp : ∀ u v : E, B u v = ∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
      u i * v j * B (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := fun u v => by
    conv_lhs =>
      rw [← (EuclideanSpace.basisFun (Fin (n + 1)) ℝ).sum_repr u,
        ← (EuclideanSpace.basisFun (Fin (n + 1)) ℝ).sum_repr v]
    simp only [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply, map_sum, map_smul,
      _root_.sum_apply, _root_.smul_apply, smul_eq_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  ext a b
  simp only [symMat_apply, conjBilin_apply, Matrix.mul_apply, Matrix.transpose_apply,
    frameOrthMat_apply]
  rw [hexp (Q (EuclideanSpace.single a 1)) (Q (EuclideanSpace.single b 1)),
    hexp (Q (EuclideanSpace.single b 1)) (Q (EuclideanSpace.single a 1))]
  have hL : (1 / 2 : ℝ) *
      ((∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
          Q (EuclideanSpace.single a 1) i * Q (EuclideanSpace.single b 1) j *
            B (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) +
        ∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
          Q (EuclideanSpace.single b 1) i * Q (EuclideanSpace.single a 1) j *
            B (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) =
      ∑ j : Fin (n + 1), ∑ i : Fin (n + 1),
        Q (EuclideanSpace.single a 1) i *
          ((1 / 2 : ℝ) * (B (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) +
            B (EuclideanSpace.single j 1) (EuclideanSpace.single i 1))) *
          Q (EuclideanSpace.single b 1) j := by
    rw [mul_add, Finset.mul_sum, Finset.mul_sum]
    simp_rw [Finset.mul_sum]
    conv_lhs => arg 1; rw [Finset.sum_comm]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => by ring
  rw [hL]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_mul]

/-- Orthogonal invariance of `elemSymmMatrix` on `symMat (conjBilin Q B)`. -/
theorem elemSymmMatrix_symMat_conjBilin (j : ℕ) (Q : E ≃ₗᵢ[ℝ] E) (B : Bilin) :
    elemSymmMatrix j (symMat (conjBilin Q B)) = elemSymmMatrix j (symMat B) := by
  rw [symMat_conjBilin_eq, elemSymmMatrix_conj_orth j (frameOrthMat_transpose_mul Q)]

/-- Orthogonal invariance of membership in `kHessianCone k`. -/
theorem conjBilin_mem_kHessianCone {k : ℕ} (Q : E ≃ₗᵢ[ℝ] E) {B : Bilin}
    (hB : B ∈ kHessianCone (n := n) k) :
    conjBilin Q B ∈ kHessianCone (n := n) k := by
  refine ⟨symMat_isHermitian _, fun j hj1 hjk => ?_⟩
  rw [elemSymmMatrix_symMat_conjBilin]
  exact hB.2 j hj1 hjk

/-- Basis-independent identity `S_m(subMat0 (Oᵀ A O)) = qᵀ T_m(A) q` whenever `O` is orthogonal
with first column `q`. -/
theorem elemSymmMatrix_subMat0_conj_orth {m : ℕ} (hm : m ≤ n)
    {A O : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} (hO : Oᵀ * O = 1)
    {q : E} (hq : ∀ i : Fin (n + 1), O i 0 = q i) :
    elemSymmMatrix m (subMat0 (Oᵀ * A * O)) = q.ofLp ⬝ᵥ (newtonTensor m A *ᵥ q.ofLp) := by
  have hconj := newtonTensor_conj_orth m (A := A) (U := Oᵀ)
    (by simpa [Matrix.transpose_transpose] using hO)
  rw [Matrix.transpose_transpose] at hconj
  rw [elemSymmMatrix_subMat0_eq_newtonTensor_zero hm, hconj]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, dotProduct, Matrix.mulVec,
    Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [hq i, hq j]
  ring

/-- Passing interior cone membership `D2v x ∈ Γ_k` and lower bound `c_g ≤ F_k(D2v x)` to
every point of `closedBall 0 1` by continuity and Maclaurin's inequality. -/
theorem mem_kHessianCone_closedBall_of_ball {k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ n + 1)
    {D2v : E → Bilin} {c_g : ℝ} (hcg : 0 < c_g)
    (hD2v_cont : ContinuousOn D2v (closedBall (0 : E) 1))
    (hcone : ∀ x ∈ ball (0 : E) 1, D2v x ∈ kHessianCone (n := n) k)
    (hlower : ∀ x ∈ ball (0 : E) 1, c_g ≤ kHessianRoot k (D2v x))
    {q : E} (hq : q ∈ closedBall (0 : E) 1) :
    D2v q ∈ kHessianCone (n := n) k ∧ c_g ≤ kHessianRoot k (D2v q) := by
  have hseq_mem : ∀ m : ℕ,
      (1 - (1 : ℝ) / ((m : ℝ) + 2)) • q ∈ ball (0 : E) 1 := fun m => by
    have hm : (0 : ℝ) < (m : ℝ) + 2 := by positivity
    have hlt1 : (1 : ℝ) / ((m : ℝ) + 2) < 1 := by rw [div_lt_one hm]; linarith
    rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg (by linarith)]
    have hq1 : ‖q‖ ≤ 1 := mem_closedBall_zero_iff.1 hq
    have hpos : 0 < (1 : ℝ) / ((m : ℝ) + 2) := div_pos one_pos hm
    nlinarith [norm_nonneg q]
  have hrad : Tendsto (fun m : ℕ => (1 - (1 : ℝ) / ((m : ℝ) + 2)) • q) atTop
      (𝓝[closedBall (0 : E) 1] q) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
      (Eventually.of_forall fun m => ball_subset_closedBall (hseq_mem m))
    have h1 : Tendsto (fun m : ℕ => (1 : ℝ) / ((m : ℝ) + 2)) atTop (𝓝 0) :=
      (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)).congr fun m => by
        simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]; ring
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub h1).smul_const q
  have hD2_lim : Tendsto (fun m : ℕ => D2v ((1 - (1 : ℝ) / ((m : ℝ) + 2)) • q)) atTop
      (𝓝 (D2v q)) :=
    (hD2v_cont q hq).tendsto.comp hrad
  have hsym_cont : Continuous (symMat (n := n)) :=
    continuous_matrix fun i j => by
      have hev : ∀ a b : E, Continuous (fun B : Bilin => B a b) := fun a b =>
        (ContinuousLinearMap.apply ℝ ℝ b).continuous.comp
          (ContinuousLinearMap.apply ℝ (E →L[ℝ] ℝ) a).continuous
      have heq : (fun B : Bilin => symMat B i j) =
          (fun _ : Bilin => (2 : ℝ)⁻¹) *
            ((fun B : Bilin => B (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) +
              (fun B : Bilin => B (EuclideanSpace.single j 1) (EuclideanSpace.single i 1))) := by
        ext B; simp [symMat_apply]
      rw [heq]
      exact continuous_const.mul ((hev _ _).add (hev _ _))
  have hadm : IsKAdmissibleMatrix k (symMat (D2v q)) :=
    (isClosed_isKAdmissibleMatrix k).mem_of_tendsto (hsym_cont.tendsto _ |>.comp hD2_lim)
      (Eventually.of_forall fun m => (hcone _ (hseq_mem m)).isKAdmissible)
  have hadm' := (isKAdmissibleMatrix_iff k (symMat (D2v q))).1 hadm
  have hF_ge : c_g ≤ kHessianRoot k (D2v q) :=
    ge_of_tendsto ((continuous_kHessianRoot k).tendsto _ |>.comp hD2_lim)
      (Eventually.of_forall fun m => hlower _ (hseq_mem m))
  have hSk_pos : 0 < elemSymmMatrix k (symMat (D2v q)) := by
    have hSk_nn : 0 ≤ elemSymmMatrix k (symMat (D2v q)) := hadm'.2 k hk1 le_rfl
    have hcg_pos : 0 < kHessianRoot k (D2v q) := hcg.trans_le hF_ge
    by_contra hle
    have h0 : elemSymmMatrix k (symMat (D2v q)) = 0 := le_antisymm (not_lt.1 hle) hSk_nn
    have hk_ne : ((1 : ℝ) / k) ≠ 0 := by positivity
    rw [kHessianRoot_apply, h0, Real.zero_rpow hk_ne] at hcg_pos
    exact lt_irrefl 0 hcg_pos
  refine ⟨⟨symMat_isHermitian _, fun j hj1 hjk => ?_⟩, hF_ge⟩
  have hCk_pos : (0 : ℝ) < (Nat.choose (n + 1) k : ℝ) := Nat.cast_pos.2 (Nat.choose_pos hkN)
  have hCj_pos : (0 : ℝ) < (Nat.choose (n + 1) j : ℝ) :=
    Nat.cast_pos.2 (Nat.choose_pos (hjk.trans hkN))
  have hmac := maclaurin_ineq hj1 hjk hkN hadm
  have hlhs_pos : 0 < (elemSymmMatrix k (symMat (D2v q)) / (Nat.choose (n + 1) k : ℝ)) ^
      ((1 : ℝ) / k) := Real.rpow_pos_of_pos (div_pos hSk_pos hCk_pos) _
  have hrhs_pos : 0 < (elemSymmMatrix j (symMat (D2v q)) / (Nat.choose (n + 1) j : ℝ)) ^
      ((1 : ℝ) / j) := hlhs_pos.trans_le hmac
  by_contra hle
  have h0 : elemSymmMatrix j (symMat (D2v q)) = 0 :=
    le_antisymm (not_lt.1 hle) (hadm'.2 j hj1 hjk)
  have hj_ne : ((1 : ℝ) / j) ≠ 0 := by positivity
  rw [h0, zero_div, Real.zero_rpow hj_ne] at hrhs_pos
  exact lt_irrefl 0 hrhs_pos

/-- Elementary symmetric function bound from an entrywise matrix bound:
`|S_r(A)| ≤ C(m, r) * (m * M)^r`. -/
theorem abs_elemSymmMatrix_le_of_entry_le {m : ℕ} (r : ℕ) {A : Matrix (Fin m) (Fin m) ℝ}
    (hA : A.IsHermitian) {M : ℝ} (hM : 0 ≤ M) (hbd : ∀ i j : Fin m, |A i j| ≤ M) :
    |elemSymmMatrix r A| ≤ (Nat.choose m r : ℝ) * ((m : ℝ) * M) ^ r := by
  rw [elemSymmMatrix_eq_esymm_eigenvalues_pub hA]
  have hprod : ∀ t : Finset (Fin m),
      ∏ i ∈ t, |hA.eigenvalues i| ≤ ∏ _i ∈ t, ((m : ℝ) * M) := by
    intro t
    induction t using Finset.induction with
    | empty => simp
    | @insert a t ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha]
      exact mul_le_mul (abs_eigenvalues_le_of_entry_le hA hM hbd a) ih
        (Finset.prod_nonneg fun _ _ => abs_nonneg _) (by positivity)
  calc |∑ s ∈ (Finset.univ : Finset (Fin m)).powersetCard r, ∏ i ∈ s, hA.eigenvalues i|
      ≤ ∑ s ∈ (Finset.univ : Finset (Fin m)).powersetCard r,
          |∏ i ∈ s, hA.eigenvalues i| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _s ∈ (Finset.univ : Finset (Fin m)).powersetCard r, ((m : ℝ) * M) ^ r := by
        refine Finset.sum_le_sum fun s hs => ?_
        rw [Finset.abs_prod, ← (Finset.mem_powersetCard.1 hs).2]
        calc ∏ i ∈ s, |hA.eigenvalues i|
            ≤ ∏ _i ∈ s, ((m : ℝ) * M) := hprod s
          _ = ((m : ℝ) * M) ^ s.card := by simp
    _ = (Nat.choose m r : ℝ) * ((m : ℝ) * M) ^ r := by
        simp [Finset.card_powersetCard, Fintype.card_fin]

/-- Positive definiteness of `newtonTensor (k - 2) A` for `2 ≤ k ≤ n + 1` and
`A ∈ Γ_{k-1}(ℝ^n)`. -/
theorem newtonTensor_pred_posDef {k : ℕ} (hk2 : 2 ≤ k) (hkN : k ≤ n + 1)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : IsStrictKAdmPV (k - 1) A) :
    (newtonTensor (k - 2) A).PosDef := by
  rcases eq_or_lt_of_le hk2 with rfl | hk3
  · rw [Nat.sub_self, newtonTensor_zero]
    refine ⟨Matrix.isHermitian_one, fun x hx => ?_⟩
    have hsum : (x.sum fun i xi => x.sum fun j xj =>
        star xi * (1 : Matrix (Fin n) (Fin n) ℝ) i j * xj) =
        ∑ i ∈ x.support, (x i) ^ 2 := by
      simp only [star_trivial, Matrix.one_apply, Finsupp.sum, mul_ite, mul_one, mul_zero,
        ite_mul, zero_mul]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [Finset.sum_eq_single i]
      · simp [sq]
      · intro j _ hji; simp [hji.symm]
      · intro h; exact absurd hi h
    rw [hsum]
    have hne : x.support.Nonempty := Finsupp.support_nonempty_iff.2 hx
    exact Finset.sum_pos (fun i hi => sq_pos_of_ne_zero (Finsupp.mem_support_iff.1 hi)) hne
  · have heq : k - 2 = (k - 1) - 1 := by omega
    rw [heq]
    exact newtonTensor_posDef (k := k - 1) (by omega) (by omega) hA

/-- Upper bound on the quadratic form `bᵀ T_{k-2}(A) b` for `2 ≤ k ≤ n + 1` and
`A ∈ Γ_{k-1}(ℝ^n)`, with entrywise bounds `|A_{ij}| ≤ M` and `|b_j| ≤ B`. -/
theorem dotProduct_newtonTensor_pred_le {k : ℕ} (hk2 : 2 ≤ k) (hkN : k ≤ n + 1)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : IsStrictKAdmPV (k - 1) A)
    {M B : ℝ} (hM : 0 ≤ M) (hB : 0 ≤ B)
    (hAbd : ∀ i j : Fin n, |A i j| ≤ M) {b : Fin n → ℝ}
    (hbbd : ∀ j : Fin n, |b j| ≤ B) :
    b ⬝ᵥ (newtonTensor (k - 2) A *ᵥ b) ≤
      (n : ℝ) ^ 3 * B ^ 2 * ((Nat.choose n (k - 2) : ℝ) * ((n : ℝ) * M) ^ (k - 2)) := by
  set T : Matrix (Fin n) (Fin n) ℝ := newtonTensor (k - 2) A
  have hT_psd : T.PosSemidef := (newtonTensor_pred_posDef hk2 hkN hA).posSemidef
  have hT_tr : T.trace ≤
      (n : ℝ) * ((Nat.choose n (k - 2) : ℝ) * ((n : ℝ) * M) ^ (k - 2)) := by
    rcases eq_or_lt_of_le hk2 with rfl | hk3
    · simp only [T, Nat.sub_self, newtonTensor_zero, Matrix.trace_one, Fintype.card_fin,
        Nat.choose_zero_right, Nat.cast_one, pow_zero, mul_one, le_refl]
    · have heq : k - 2 = (k - 1) - 1 := by omega
      have htr := trace_newtonTensor (k := k - 1) (by omega) (by omega) A
      have hSk2 := abs_elemSymmMatrix_le_of_entry_le (k - 2) hA.1 hM hAbd
      have hle_n : ((n - (k - 1) + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by
        exact_mod_cast (show n - (k - 1) + 1 ≤ n by omega)
      have hS_nn : 0 ≤ elemSymmMatrix (k - 2) A := by
        have := hA.2 (k - 2) (by omega) (by omega)
        exact this.le
      calc T.trace = (newtonTensor ((k - 1) - 1) A).trace := by rw [← heq]
        _ = ((n - (k - 1) + 1 : ℕ) : ℝ) * elemSymmMatrix ((k - 1) - 1) A := htr
        _ = ((n - (k - 1) + 1 : ℕ) : ℝ) * elemSymmMatrix (k - 2) A := by rw [← heq]
        _ ≤ (n : ℝ) * ((Nat.choose n (k - 2) : ℝ) * ((n : ℝ) * M) ^ (k - 2)) := by
            exact mul_le_mul hle_n ((le_abs_self _).trans hSk2) hS_nn (Nat.cast_nonneg n)
  have hquad : b ⬝ᵥ (T *ᵥ b) ≤ (n : ℝ) ^ 2 * B ^ 2 * T.trace := by
    have htr_nn : 0 ≤ T.trace := by
      have hdiag : ∀ i : Fin n, 0 ≤ T i i := fun i => by
        simpa using hT_psd.2 (Finsupp.single i (1 : ℝ))
      exact Finset.sum_nonneg fun i _ => hdiag i
    calc b ⬝ᵥ (T *ᵥ b)
        ≤ |b ⬝ᵥ (T *ᵥ b)| := le_abs_self _
      _ = |∑ i : Fin n, ∑ j : Fin n, b i * (T i j * b j)| := by
          simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
      _ ≤ ∑ i : Fin n, ∑ j : Fin n, |b i * (T i j * b j)| :=
          (Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _)
      _ ≤ ∑ _i : Fin n, ∑ _j : Fin n, B ^ 2 * T.trace := by
          refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
          rw [abs_mul, abs_mul]
          calc |b i| * (|T i j| * |b j|) = (|b i| * |b j|) * |T i j| := by ring
            _ ≤ (B * B) * T.trace :=
                mul_le_mul (mul_le_mul (hbbd i) (hbbd j) (abs_nonneg _) hB)
                  (psd_entry_abs_le_trace hT_psd i j) (abs_nonneg _) (by positivity)
            _ = B ^ 2 * T.trace := by ring
      _ = (n : ℝ) ^ 2 * B ^ 2 * T.trace := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
  calc b ⬝ᵥ (T *ᵥ b) ≤ (n : ℝ) ^ 2 * B ^ 2 * T.trace := hquad
    _ ≤ (n : ℝ) ^ 2 * B ^ 2 *
          ((n : ℝ) * ((Nat.choose n (k - 2) : ℝ) * ((n : ℝ) * M) ^ (k - 2))) :=
        mul_le_mul_of_nonneg_left hT_tr (by positivity)
    _ = (n : ℝ) ^ 3 * B ^ 2 *
          ((Nat.choose n (k - 2) : ℝ) * ((n : ℝ) * M) ^ (k - 2)) := by ring

/-- Symmetric bilinear operator norm bound via polarization: if `|B γ γ| ≤ M` for all unit
vectors `γ`, then `‖B‖ ≤ M`. -/
theorem opNorm_le_of_symm_quad_le {B : Bilin} (hB : ∀ u w : E, B u w = B w u)
    {M : ℝ} (hM : 0 ≤ M) (hquad : ∀ γ : E, ‖γ‖ = 1 → |B γ γ| ≤ M) :
    ‖B‖ ≤ M := by
  have hall : ∀ u : E, |B u u| ≤ M * ‖u‖ ^ 2 := fun u => by
    by_cases hu : u = 0
    · simp [hu]
    · have hnp : 0 < ‖u‖ := norm_pos_iff.2 hu
      set γ : E := ‖u‖⁻¹ • u
      have hγ : ‖γ‖ = 1 := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hnp.le), inv_mul_cancel₀ hnp.ne']
      have hu_eq : u = ‖u‖ • γ := by
        simp only [γ, smul_smul, mul_inv_cancel₀ hnp.ne', one_smul]
      conv_lhs => rw [hu_eq]
      simp only [map_smul, smul_apply, smul_eq_mul, abs_mul, abs_of_pos hnp]
      calc ‖u‖ * (‖u‖ * |B γ γ|) = |B γ γ| * ‖u‖ ^ 2 := by ring
        _ ≤ M * ‖u‖ ^ 2 := mul_le_mul_of_nonneg_right (hquad γ hγ) (sq_nonneg _)
  refine ContinuousLinearMap.opNorm_le_bound _ hM fun a => ?_
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hM (norm_nonneg a)) fun b => ?_
  rw [Real.norm_eq_abs]
  by_cases ha : a = 0
  · simp [ha]
  · by_cases hb : b = 0
    · simp [hb]
    · have hap : 0 < ‖a‖ := norm_pos_iff.2 ha
      have hbp : 0 < ‖b‖ := norm_pos_iff.2 hb
      set a₀ : E := ‖a‖⁻¹ • a
      set b₀ : E := ‖b‖⁻¹ • b
      have ha₀ : ‖a₀‖ = 1 := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hap.le), inv_mul_cancel₀ hap.ne']
      have hb₀ : ‖b₀‖ = 1 := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hbp.le), inv_mul_cancel₀ hbp.ne']
      have hpol : B a₀ b₀ =
          (1 / 4 : ℝ) * (B (a₀ + b₀) (a₀ + b₀) - B (a₀ - b₀) (a₀ - b₀)) := by
        simp only [map_add, map_sub, add_apply, sub_apply, hB b₀ a₀]
        ring
      have hab₀ : |B a₀ b₀| ≤ M := by
        rw [hpol, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
        have hpar : ‖a₀ + b₀‖ ^ 2 + ‖a₀ - b₀‖ ^ 2 = 4 := by
          have := parallelogram_law_with_norm ℝ a₀ b₀
          rw [ha₀, hb₀] at this
          linarith
        calc (1 / 4 : ℝ) * |B (a₀ + b₀) (a₀ + b₀) - B (a₀ - b₀) (a₀ - b₀)|
            ≤ (1 / 4 : ℝ) *
                (|B (a₀ + b₀) (a₀ + b₀)| + |B (a₀ - b₀) (a₀ - b₀)|) := by
              gcongr; exact abs_sub _ _
          _ ≤ (1 / 4 : ℝ) * (M * ‖a₀ + b₀‖ ^ 2 + M * ‖a₀ - b₀‖ ^ 2) := by
              gcongr
              · exact hall (a₀ + b₀)
              · exact hall (a₀ - b₀)
          _ = M := by nlinarith
      have ha_eq : a = ‖a‖ • a₀ := by simp [a₀, smul_smul, mul_inv_cancel₀ hap.ne']
      have hb_eq : b = ‖b‖ • b₀ := by simp [b₀, smul_smul, mul_inv_cancel₀ hbp.ne']
      conv_lhs => rw [ha_eq, hb_eq]
      simp only [map_smul, smul_apply, smul_eq_mul, abs_mul, abs_of_pos hap, abs_of_pos hbp]
      calc ‖b‖ * (‖a‖ * |B a₀ b₀|) = |B a₀ b₀| * ‖a‖ * ‖b‖ := by ring
        _ ≤ M * ‖a‖ * ‖b‖ := by gcongr

/-! ### 2. Radial Derivative PDE Identity and Smooth Local Tangent Frame Near `e₀` -/

private def flipL (Y : Type*) [NormedAddCommGroup Y] [NormedSpace ℝ Y] :
    (E →L[ℝ] E →L[ℝ] Y) →L[ℝ] (E →L[ℝ] E →L[ℝ] Y) :=
  LinearMap.mkContinuous
    { toFun := ContinuousLinearMap.flip
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    1 fun B => by
      change ‖B.flip‖ ≤ 1 * ‖B‖
      simp [ContinuousLinearMap.opNorm_flip]

@[simp] private theorem flipL_apply {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (B : E →L[ℝ] E →L[ℝ] Y) : flipL (n := n) Y B = B.flip := rfl

/-- Radial derivative `x ↦ Dv x x` associated with a first-derivative field `Dv`. -/
@[expose] def radDeriv (Dv : E → E →L[ℝ] ℝ) (x : E) : ℝ :=
  Dv x x

theorem radDeriv_apply (Dv : E → E →L[ℝ] ℝ) (x : E) :
    radDeriv Dv x = Dv x x := rfl

/-- First-derivative field `x ↦ (D2v x).flip x + Dv x` of `radDeriv Dv`. -/
@[expose] def radDerivFDeriv (Dv : E → E →L[ℝ] ℝ) (D2v : E → Bilin)
    (x : E) : E →L[ℝ] ℝ :=
  (D2v x).flip x + Dv x

theorem radDerivFDeriv_apply (Dv : E → E →L[ℝ] ℝ) (D2v : E → Bilin) (x : E) :
    radDerivFDeriv Dv D2v x = (D2v x).flip x + Dv x := rfl

theorem continuousOn_radDeriv {Dv : E → E →L[ℝ] ℝ} {s : Set E} (hDv : ContinuousOn Dv s) :
    ContinuousOn (radDeriv Dv) s :=
  hDv.clm_apply continuousOn_id

theorem continuousOn_radDerivFDeriv {Dv : E → E →L[ℝ] ℝ} {D2v : E → Bilin} {s : Set E}
    (hDv : ContinuousOn Dv s) (hD2v : ContinuousOn D2v s) :
    ContinuousOn (radDerivFDeriv Dv D2v) s :=
  ((flipL (n := n) ℝ).continuous.comp_continuousOn hD2v).clm_apply continuousOn_id |>.add hDv

theorem hasFDerivAt_radDeriv {Dv : E → E →L[ℝ] ℝ} {D2v : E → Bilin} {x : E}
    (hD2 : HasFDerivAt Dv (D2v x) x) :
    HasFDerivAt (radDeriv Dv) (radDerivFDeriv Dv D2v x) x := by
  have hc := hD2.clm_apply (hasFDerivAt_id x)
  exact hc.congr_fderiv (by ext u; simp [radDerivFDeriv, ContinuousLinearMap.flip_apply, add_comm])

/-- Exact second-derivative identity for the radial derivative `x ↦ Dv(x)(x)` of a `C³` function:
`D²(radDeriv (fderiv v))(x)(u, w) = 2 D²v(x)(u, w) + D³v(x)(x, u, w)`. -/
theorem fderiv_fderiv_radDeriv {v : E → ℝ} {x : E} (hv : ContDiffAt ℝ 3 v x) (u w : E) :
    _root_.fderiv ℝ (_root_.fderiv ℝ (radDeriv (_root_.fderiv ℝ v))) x u w =
      2 * _root_.fderiv ℝ (_root_.fderiv ℝ v) x u w +
      _root_.fderiv ℝ (_root_.fderiv ℝ (_root_.fderiv ℝ v)) x x u w := by
  have hD1_cd : ContDiffAt ℝ 2 (_root_.fderiv ℝ v) x := hv.fderiv_right (m := 2) (by norm_num)
  have hD2_cd : ContDiffAt ℝ 1 (_root_.fderiv ℝ (_root_.fderiv ℝ v)) x :=
    hD1_cd.fderiv_right (m := 1) (by norm_num)
  have hD2_at : HasFDerivAt (_root_.fderiv ℝ (_root_.fderiv ℝ v))
      (_root_.fderiv ℝ (_root_.fderiv ℝ (_root_.fderiv ℝ v)) x) x :=
    (hD2_cd.differentiableAt one_ne_zero).hasFDerivAt
  have hD1_at : HasFDerivAt (_root_.fderiv ℝ v) (_root_.fderiv ℝ (_root_.fderiv ℝ v) x) x :=
    (hD1_cd.differentiableAt (by norm_num)).hasFDerivAt
  have hev : ∀ᶠ y in 𝓝 x,
      _root_.fderiv ℝ (radDeriv (_root_.fderiv ℝ v)) y =
        radDerivFDeriv (_root_.fderiv ℝ v) (_root_.fderiv ℝ (_root_.fderiv ℝ v)) y := by
    filter_upwards [hv.eventually (by norm_num)] with y hy
    have hyD1 : HasFDerivAt (_root_.fderiv ℝ v) (_root_.fderiv ℝ (_root_.fderiv ℝ v) y) y :=
      (((hy.fderiv_right (m := 2) (by norm_num)).differentiableAt (by norm_num))).hasFDerivAt
    exact (hasFDerivAt_radDeriv hyD1).fderiv
  have hflip_clm : HasFDerivAt (fun y => (_root_.fderiv ℝ (_root_.fderiv ℝ v) y).flip)
      ((flipL (n := n) ℝ).comp
        (_root_.fderiv ℝ (_root_.fderiv ℝ (_root_.fderiv ℝ v)) x)) x :=
    (flipL (n := n) ℝ).hasFDerivAt.comp x hD2_at
  have hrad_fd : HasFDerivAt
      (radDerivFDeriv (_root_.fderiv ℝ v) (_root_.fderiv ℝ (_root_.fderiv ℝ v)))
      (((flipL (n := n) ℝ).comp
          (_root_.fderiv ℝ (_root_.fderiv ℝ (_root_.fderiv ℝ v)) x)).flip x +
        (_root_.fderiv ℝ (_root_.fderiv ℝ v) x).flip +
        _root_.fderiv ℝ (_root_.fderiv ℝ v) x) x := by
    have h1 := hflip_clm.clm_apply (hasFDerivAt_id x)
    have h2 := h1.add hD1_at
    exact h2.congr_fderiv (by ext a b; simp [add_comm])
  have hfinal := hrad_fd.congr_of_eventuallyEq hev
  rw [hfinal.fderiv]
  simp only [add_apply, ContinuousLinearMap.flip_apply,
    ContinuousLinearMap.comp_apply, flipL_apply]
  have hsym2 : _root_.fderiv ℝ (_root_.fderiv ℝ v) x w u =
      _root_.fderiv ℝ (_root_.fderiv ℝ v) x u w :=
    (hv.of_le (m := 2) (by norm_num)).isSymmSndFDerivAt (by simp) w u
  have hsym3 : _root_.fderiv ℝ (_root_.fderiv ℝ (_root_.fderiv ℝ v)) x u w x =
      _root_.fderiv ℝ (_root_.fderiv ℝ (_root_.fderiv ℝ v)) x x u w := by
    calc _root_.fderiv ℝ (_root_.fderiv ℝ (_root_.fderiv ℝ v)) x u w x
        = _root_.fderiv ℝ (_root_.fderiv ℝ (_root_.fderiv ℝ v)) x u x w :=
          thirdFDeriv_swap_23 hv u w x
      _ = _root_.fderiv ℝ (_root_.fderiv ℝ (_root_.fderiv ℝ v)) x x u w :=
          thirdFDeriv_swap_12 hv u x w
  rw [hsym2, hsym3]
  ring

/-- **Radial-derivative PDE identity**: if `v ∈ C³(Ω)` solves `kHessianRoot k (D²v) = g`, then
`∑_{a,b} a_{ab}(x) ∂_{ab}(Dv(x)(x)) = 2 g(x) + Dg(x)(x)`. -/
theorem sum_gradMat_kHessianRoot_fderiv_fderiv_radDeriv {k : ℕ}
    (hk1 : 1 ≤ k) (hkN : k ≤ n + 1)
    {Ω : Set E} (hΩ : IsOpen Ω) {v g : E → ℝ} {x : E}
    (hv : ContDiffOn ℝ 3 v Ω)
    (hv_cone : ∀ y ∈ Ω, _root_.fderiv ℝ (_root_.fderiv ℝ v) y ∈ kHessianCone (n := n) k)
    (hg_diff : DifferentiableAt ℝ g x)
    (hpde : ∀ y ∈ Ω, kHessianRoot k (_root_.fderiv ℝ (_root_.fderiv ℝ v) y) = g y)
    (hx : x ∈ Ω) :
    ∑ a : Fin (n + 1), ∑ b : Fin (n + 1),
      gradMat (kHessianRoot k) (_root_.fderiv ℝ (_root_.fderiv ℝ v) x) a b *
        _root_.fderiv ℝ (_root_.fderiv ℝ (radDeriv (_root_.fderiv ℝ v))) x
          (EuclideanSpace.single a 1) (EuclideanSpace.single b 1) =
      2 * g x + _root_.fderiv ℝ g x x := by
  have hv_at : ContDiffAt ℝ 3 v x := hv.contDiffAt (hΩ.mem_nhds hx)
  have h1 := sum_gradMat_kHessianRoot_fderiv_fderiv_eq hk1 hkN (hv_at.of_le (by norm_num))
    (hv_cone x hx) (hpde x hx)
  have h2 : ∑ a : Fin (n + 1), ∑ b : Fin (n + 1),
      gradMat (kHessianRoot k) (_root_.fderiv ℝ (_root_.fderiv ℝ v) x) a b *
        _root_.fderiv ℝ (_root_.fderiv ℝ (_root_.fderiv ℝ v)) x x
          (EuclideanSpace.single a 1) (EuclideanSpace.single b 1) =
      _root_.fderiv ℝ g x x := by
    have hx_rep : x = ∑ s : Fin (n + 1), x s • EuclideanSpace.single s (1 : ℝ) := by
      ext i; simp [Pi.single_apply]
    have hD2_part : ∀ (s a b : Fin (n + 1)),
        _root_.fderiv ℝ (_root_.fderiv ℝ (fun y => _root_.fderiv ℝ v y
          (EuclideanSpace.single s 1))) x (EuclideanSpace.single a 1)
          (EuclideanSpace.single b 1) =
        _root_.fderiv ℝ (_root_.fderiv ℝ (_root_.fderiv ℝ v)) x (EuclideanSpace.single s 1)
          (EuclideanSpace.single a 1) (EuclideanSpace.single b 1) := by
      intro s a b
      have hD1_cd : ContDiffAt ℝ 2 (_root_.fderiv ℝ v) x :=
        hv_at.fderiv_right (m := 2) (by norm_num)
      have hD2_at : HasFDerivAt (_root_.fderiv ℝ (_root_.fderiv ℝ v))
          (_root_.fderiv ℝ (_root_.fderiv ℝ (_root_.fderiv ℝ v)) x) x :=
        ((hD1_cd.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
      have hev : ∀ᶠ y in 𝓝 x,
          _root_.fderiv ℝ (fun z => _root_.fderiv ℝ v z (EuclideanSpace.single s 1)) y =
            (_root_.fderiv ℝ (_root_.fderiv ℝ v) y).flip (EuclideanSpace.single s 1) := by
        filter_upwards [hv_at.eventually (by norm_num)] with y hy
        have hyD1 : HasFDerivAt (_root_.fderiv ℝ v)
            (_root_.fderiv ℝ (_root_.fderiv ℝ v) y) y :=
          ((hy.fderiv_right (m := 2) (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt
        have hc := hyD1.clm_apply (hasFDerivAt_const (EuclideanSpace.single s (1 : ℝ)) y)
        rw [hc.fderiv]; ext u; simp
      have hfl : HasFDerivAt
          (fun y => (_root_.fderiv ℝ (_root_.fderiv ℝ v) y).flip (EuclideanSpace.single s 1))
          (((flipL (n := n) ℝ).comp
            (_root_.fderiv ℝ (_root_.fderiv ℝ (_root_.fderiv ℝ v)) x)).flip
            (EuclideanSpace.single s 1)) x := by
        have hfl0 := (flipL (n := n) ℝ).hasFDerivAt.comp x hD2_at
        have hc := hfl0.clm_apply (hasFDerivAt_const (EuclideanSpace.single s (1 : ℝ)) x)
        exact hc.congr_fderiv (by ext u w; simp)
      rw [(hfl.congr_of_eventuallyEq hev).fderiv]
      simp only [ContinuousLinearMap.flip_apply, ContinuousLinearMap.comp_apply, flipL_apply]
      calc _root_.fderiv ℝ (_root_.fderiv ℝ (_root_.fderiv ℝ v)) x
              (EuclideanSpace.single a 1) (EuclideanSpace.single b 1) (EuclideanSpace.single s 1)
          = _root_.fderiv ℝ (_root_.fderiv ℝ (_root_.fderiv ℝ v)) x
              (EuclideanSpace.single a 1) (EuclideanSpace.single s 1)
              (EuclideanSpace.single b 1) := thirdFDeriv_swap_23 hv_at _ _ _
        _ = _root_.fderiv ℝ (_root_.fderiv ℝ (_root_.fderiv ℝ v)) x
              (EuclideanSpace.single s 1) (EuclideanSpace.single a 1)
              (EuclideanSpace.single b 1) := thirdFDeriv_swap_12 hv_at _ _ _
    have hlin : ∀ (L : E →L[ℝ] ℝ),
        L x = ∑ s : Fin (n + 1), x s * L (EuclideanSpace.single s 1) := fun L => by
      conv_lhs => rw [hx_rep]
      simp [map_sum, map_smul, smul_eq_mul]
    have h3x : ∀ a b : Fin (n + 1),
        _root_.fderiv ℝ (_root_.fderiv ℝ (_root_.fderiv ℝ v)) x x
          (EuclideanSpace.single a 1) (EuclideanSpace.single b 1) =
        ∑ s : Fin (n + 1), x s *
          _root_.fderiv ℝ (_root_.fderiv ℝ (_root_.fderiv ℝ v)) x (EuclideanSpace.single s 1)
            (EuclideanSpace.single a 1) (EuclideanSpace.single b 1) := fun a b => by
      let L : E →L[ℝ] ℝ :=
        (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single b 1)).comp
          ((ContinuousLinearMap.apply ℝ (E →L[ℝ] ℝ) (EuclideanSpace.single a 1)).comp
            (_root_.fderiv ℝ (_root_.fderiv ℝ (_root_.fderiv ℝ v)) x))
      simpa [L] using hlin L
    have hrhs : _root_.fderiv ℝ g x x =
        ∑ s : Fin (n + 1), x s * _root_.fderiv ℝ g x (EuclideanSpace.single s 1) :=
      hlin (_root_.fderiv ℝ g x)
    calc ∑ a : Fin (n + 1), ∑ b : Fin (n + 1),
          gradMat (kHessianRoot k) (_root_.fderiv ℝ (_root_.fderiv ℝ v) x) a b *
            _root_.fderiv ℝ (_root_.fderiv ℝ (_root_.fderiv ℝ v)) x x
              (EuclideanSpace.single a 1) (EuclideanSpace.single b 1)
        = ∑ a : Fin (n + 1), ∑ b : Fin (n + 1), ∑ s : Fin (n + 1),
            gradMat (kHessianRoot k) (_root_.fderiv ℝ (_root_.fderiv ℝ v) x) a b *
              (x s * _root_.fderiv ℝ (_root_.fderiv ℝ (_root_.fderiv ℝ v)) x
                (EuclideanSpace.single s 1) (EuclideanSpace.single a 1)
                (EuclideanSpace.single b 1)) := by
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
          rw [h3x a b, Finset.mul_sum]
      _ = ∑ s : Fin (n + 1), ∑ a : Fin (n + 1), ∑ b : Fin (n + 1),
            gradMat (kHessianRoot k) (_root_.fderiv ℝ (_root_.fderiv ℝ v) x) a b *
              (x s * _root_.fderiv ℝ (_root_.fderiv ℝ (_root_.fderiv ℝ v)) x
                (EuclideanSpace.single s 1) (EuclideanSpace.single a 1)
                (EuclideanSpace.single b 1)) := by
          conv_lhs => arg 2; ext a; rw [Finset.sum_comm]
          rw [Finset.sum_comm]
      _ = ∑ s : Fin (n + 1), x s * _root_.fderiv ℝ g x (EuclideanSpace.single s 1) := by
          refine Finset.sum_congr rfl fun s _ => ?_
          have hps := sum_gradMat_kHessianRoot_fderiv_fderiv_partial hk1 hΩ hv hv_cone hg_diff
            hpde hx (EuclideanSpace.single s 1)
          rw [← hps, Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [hD2_part s a b]
          ring
      _ = _root_.fderiv ℝ g x x := hrhs.symm
  calc ∑ a : Fin (n + 1), ∑ b : Fin (n + 1),
        gradMat (kHessianRoot k) (_root_.fderiv ℝ (_root_.fderiv ℝ v) x) a b *
          _root_.fderiv ℝ (_root_.fderiv ℝ (radDeriv (_root_.fderiv ℝ v))) x
            (EuclideanSpace.single a 1) (EuclideanSpace.single b 1)
      = ∑ a : Fin (n + 1), ∑ b : Fin (n + 1),
          (gradMat (kHessianRoot k) (_root_.fderiv ℝ (_root_.fderiv ℝ v) x) a b *
            (2 * _root_.fderiv ℝ (_root_.fderiv ℝ v) x
              (EuclideanSpace.single a 1) (EuclideanSpace.single b 1)) +
          gradMat (kHessianRoot k) (_root_.fderiv ℝ (_root_.fderiv ℝ v) x) a b *
            _root_.fderiv ℝ (_root_.fderiv ℝ (_root_.fderiv ℝ v)) x x
              (EuclideanSpace.single a 1) (EuclideanSpace.single b 1)) := by
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
        rw [fderiv_fderiv_radDeriv hv_at, mul_add]
    _ = 2 * (∑ a : Fin (n + 1), ∑ b : Fin (n + 1),
          gradMat (kHessianRoot k) (_root_.fderiv ℝ (_root_.fderiv ℝ v) x) a b *
            _root_.fderiv ℝ (_root_.fderiv ℝ v) x
              (EuclideanSpace.single a 1) (EuclideanSpace.single b 1)) +
        (∑ a : Fin (n + 1), ∑ b : Fin (n + 1),
          gradMat (kHessianRoot k) (_root_.fderiv ℝ (_root_.fderiv ℝ v) x) a b *
            _root_.fderiv ℝ (_root_.fderiv ℝ (_root_.fderiv ℝ v)) x x
              (EuclideanSpace.single a 1) (EuclideanSpace.single b 1)) := by
        simp only [Finset.sum_add_distrib, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
    _ = 2 * g x + _root_.fderiv ℝ g x x := by rw [h1, h2]

/-- Smooth parallel-transport tangent frame vector `E_α(x)` on `{x : 1 + x₀ > 0}` with
`E_α(e₀) = e_{α+1}` forming an orthonormal basis of `q⊥` on `∂B₁(0)` near `e₀`. -/
@[expose] def frameVec (α : Fin n) (x : E) : E :=
  EuclideanSpace.single α.succ 1 -
    (x α.succ / (1 + x 0)) • (x + EuclideanSpace.single (0 : Fin (n + 1)) 1)

theorem frameVec_at_e0 (α : Fin n) :
    frameVec α (EuclideanSpace.single (0 : Fin (n + 1)) 1) =
      EuclideanSpace.single α.succ 1 := by
  simp [frameVec, EuclideanSpace.single, Fin.succ_ne_zero]

theorem one_add_coord0_pos_of_mem_ball_e0 {x : E}
    (hx : x ∈ ball (EuclideanSpace.single (0 : Fin (n + 1)) 1) (3 / 4)) :
    0 < 1 + x 0 := by
  have h1 : |x 0 - 1| < 3 / 4 := by
    have hlt := mem_ball.1 hx
    rw [dist_eq_norm] at hlt
    have hcoord := PiLp.norm_apply_le (x - EuclideanSpace.single (0 : Fin (n + 1)) 1) 0
    have he00 : (EuclideanSpace.single (0 : Fin (n + 1)) (1 : ℝ)) 0 = 1 := by
      simp [EuclideanSpace.single]
    rw [PiLp.sub_apply, he00, Real.norm_eq_abs] at hcoord
    exact hcoord.trans_lt hlt
  linarith [(abs_lt.1 h1).1]

theorem inner_frameVec_self {q : E} (hq : ‖q‖ = 1) (hq0 : 1 + q 0 ≠ 0) (α : Fin n) :
    ⟪frameVec α q, q⟫ = 0 := by
  have hqsq : ⟪q, q⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hq, one_pow]
  have heq : ⟪q + EuclideanSpace.single (0 : Fin (n + 1)) 1, q⟫ = 1 + q 0 := by
    rw [inner_add_left, hqsq, EuclideanSpace.inner_single_left]
    simp
  rw [frameVec, inner_sub_left, real_inner_smul_left, EuclideanSpace.inner_single_left, heq]
  simp only [starRingEnd_apply, star_trivial, one_mul]
  field_simp [hq0]
  ring

theorem inner_frameVec_frameVec {q : E} (hq : ‖q‖ = 1) (hq0 : 1 + q 0 ≠ 0) (α β : Fin n) :
    ⟪frameVec α q, frameVec β q⟫ = if α = β then 1 else 0 := by
  have hqsq : ⟪q, q⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hq, one_pow]
  have hnorm_sum : ⟪q + EuclideanSpace.single (0 : Fin (n + 1)) 1,
      q + EuclideanSpace.single (0 : Fin (n + 1)) 1⟫ = 2 * (1 + q 0) := by
    have he00 : (EuclideanSpace.single (0 : Fin (n + 1)) (1 : ℝ)) 0 = 1 := by
      simp [EuclideanSpace.single]
    rw [inner_add_left, inner_add_right, inner_add_right, hqsq,
      EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_right,
      EuclideanSpace.inner_single_left, he00]
    simp only [starRingEnd_apply, star_trivial, one_mul]
    ring
  have hinner_e : ∀ γ : Fin n,
      ⟪EuclideanSpace.single γ.succ (1 : ℝ), q + EuclideanSpace.single (0 : Fin (n + 1)) 1⟫ =
        q γ.succ := fun γ => by
    rw [inner_add_right, EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_left]
    simp [EuclideanSpace.single, Fin.succ_ne_zero]
  have hinner_e' : ∀ γ : Fin n,
      ⟪q + EuclideanSpace.single (0 : Fin (n + 1)) 1, EuclideanSpace.single γ.succ (1 : ℝ)⟫ =
        q γ.succ := fun γ => by
    rw [real_inner_comm]; exact hinner_e γ
  have hinner_ee :
      ⟪EuclideanSpace.single α.succ (1 : ℝ), EuclideanSpace.single β.succ (1 : ℝ)⟫ =
      if α = β then 1 else 0 := by
    rw [EuclideanSpace.inner_single_left]
    by_cases h : α = β
    · subst h; simp [EuclideanSpace.single]
    · simp [h, EuclideanSpace.single]
  rw [frameVec, frameVec, inner_sub_left, inner_sub_right, inner_sub_right,
    real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
    hinner_ee, hinner_e α, hinner_e' β, hnorm_sum]
  have hcancel : (q α.succ / (1 + q 0)) * q β.succ + (q β.succ / (1 + q 0)) * q α.succ -
      (q α.succ / (1 + q 0)) * ((q β.succ / (1 + q 0)) * (2 * (1 + q 0))) = 0 := by
    field_simp [hq0]
    ring
  linarith

theorem contDiffOn_frameVec (α : Fin n) :
    ContDiffOn ℝ 2 (frameVec (n := n) α)
      (ball (EuclideanSpace.single (0 : Fin (n + 1)) 1) (3 / 4)) := by
  set U : Set E := ball (EuclideanSpace.single (0 : Fin (n + 1)) 1) (3 / 4)
  have hcoord : ∀ i : Fin (n + 1), ContDiffOn ℝ 2 (fun x : E => x i) U := fun i =>
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.contDiffOn
  have hdenom : ContDiffOn ℝ 2 (fun x : E => 1 + x 0) U := contDiffOn_const.add (hcoord 0)
  have hquot : ContDiffOn ℝ 2 (fun x : E => x α.succ / (1 + x 0)) U :=
    (hcoord α.succ).div hdenom fun x hx => (one_add_coord0_pos_of_mem_ball_e0 hx).ne'
  have hvec : ContDiffOn ℝ 2 (fun x : E => x + EuclideanSpace.single (0 : Fin (n + 1)) 1) U :=
    contDiffOn_id.add contDiffOn_const
  exact contDiffOn_const.sub (hquot.smul hvec)

/-- Compactness $C^2$ bounds on the local tangent frame `frameVec α` over `closedBall e₀ (1/2)`,
depending only on the dimension `n`. -/
theorem exists_frameVec_bounds (n : ℕ) :
    ∃ C_F : ℝ, 0 ≤ C_F ∧
      ∀ (α : Fin n) (x : EuclideanSpace ℝ (Fin (n + 1))),
        x ∈ closedBall (EuclideanSpace.single (0 : Fin (n + 1)) 1) (1 / 2) →
          ‖frameVec α x‖ ≤ C_F ∧
          ‖_root_.fderiv ℝ (frameVec α) x‖ ≤ C_F ∧
          ‖_root_.fderiv ℝ (_root_.fderiv ℝ (frameVec α)) x‖ ≤ C_F := by
  set e0 : EuclideanSpace ℝ (Fin (n + 1)) := EuclideanSpace.single (0 : Fin (n + 1)) 1
  set K : Set (EuclideanSpace ℝ (Fin (n + 1))) := closedBall e0 (1 / 2)
  set U : Set (EuclideanSpace ℝ (Fin (n + 1))) := ball e0 (3 / 4)
  have hKU : K ⊆ U := closedBall_subset_ball (by norm_num)
  have hK : IsCompact K := isCompact_closedBall e0 (1 / 2)
  have hper : ∀ α : Fin n, ∃ C : ℝ, 0 ≤ C ∧
      ∀ x ∈ K, ‖frameVec α x‖ ≤ C ∧
        ‖_root_.fderiv ℝ (frameVec α) x‖ ≤ C ∧
        ‖_root_.fderiv ℝ (_root_.fderiv ℝ (frameVec α)) x‖ ≤ C := fun α => by
    have hcd : ContDiffOn ℝ 2 (frameVec α) U := contDiffOn_frameVec α
    have hc0 : ContinuousOn (frameVec α) K := hcd.continuousOn.mono hKU
    have hc1 : ContinuousOn (_root_.fderiv ℝ (frameVec α)) K :=
      (hcd.fderiv_of_isOpen isOpen_ball (m := 1) (by norm_num)).continuousOn.mono hKU
    have hc2 : ContinuousOn (_root_.fderiv ℝ (_root_.fderiv ℝ (frameVec α))) K :=
      ((hcd.fderiv_of_isOpen isOpen_ball (m := 1) (by norm_num)).fderiv_of_isOpen isOpen_ball
        (m := 0) (by norm_num)).continuousOn.mono hKU
    obtain ⟨C0, hC0⟩ := hK.exists_bound_of_continuousOn hc0
    obtain ⟨C1, hC1⟩ := hK.exists_bound_of_continuousOn hc1
    obtain ⟨C2, hC2⟩ := hK.exists_bound_of_continuousOn hc2
    refine ⟨max 0 (max C0 (max C1 C2)), le_max_left _ _, fun x hx => ?_⟩
    exact ⟨(hC0 x hx).trans ((le_max_left _ _).trans (le_max_right _ _)),
      (hC1 x hx).trans (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)),
      (hC2 x hx).trans (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _))⟩
  choose f hf_nn hf_bd using hper
  refine ⟨∑ α : Fin n, f α, Finset.sum_nonneg fun α _ => hf_nn α, fun α x hx => ?_⟩
  have hle : f α ≤ ∑ β : Fin n, f β :=
    Finset.single_le_sum (fun β _ => hf_nn β) (Finset.mem_univ α)
  exact ⟨(hf_bd α x hx).1.trans hle, (hf_bd α x hx).2.1.trans hle,
    (hf_bd α x hx).2.2.trans hle⟩

private theorem norm_fderiv_clm_apply_le {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {F : E → E →L[ℝ] Y} {u : E → E} {x : E}
    (hF : ContDiffAt ℝ 2 F x) (hu : ContDiffAt ℝ 2 u x)
    {MF0 MF1 MF2 Mu : ℝ}
    (hF0 : ‖F x‖ ≤ MF0) (hF1 : ‖_root_.fderiv ℝ F x‖ ≤ MF1)
    (hF2 : ‖_root_.fderiv ℝ (_root_.fderiv ℝ F) x‖ ≤ MF2)
    (hu0 : ‖u x‖ ≤ Mu) (hu1 : ‖_root_.fderiv ℝ u x‖ ≤ Mu)
    (hu2 : ‖_root_.fderiv ℝ (_root_.fderiv ℝ u) x‖ ≤ Mu) :
    let g : E → Y := fun y => F y (u y)
    ‖g x‖ ≤ MF0 * Mu ∧
    ‖_root_.fderiv ℝ g x‖ ≤ (MF1 + MF0) * Mu ∧
    ‖_root_.fderiv ℝ (_root_.fderiv ℝ g) x‖ ≤ (MF2 + 2 * MF1 + MF0) * Mu := by
  intro g
  have hMu : 0 ≤ Mu := (norm_nonneg (u x)).trans hu0
  have hMF0 : 0 ≤ MF0 := (norm_nonneg (F x)).trans hF0
  have hMF1 : 0 ≤ MF1 := (norm_nonneg (_root_.fderiv ℝ F x)).trans hF1
  have hMF2 : 0 ≤ MF2 := (norm_nonneg (_root_.fderiv ℝ (_root_.fderiv ℝ F) x)).trans hF2
  have h0 : ‖g x‖ ≤ MF0 * Mu := by
    calc ‖F x (u x)‖ ≤ ‖F x‖ * ‖u x‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ MF0 * Mu := by gcongr
  have hfd_ev : ∀ᶠ y in 𝓝 x, _root_.fderiv ℝ g y =
      ((fun z => (F z).comp (_root_.fderiv ℝ u z)) +
        (fun z => (_root_.fderiv ℝ F z).flip (u z))) y := by
    filter_upwards [hF.eventually (by norm_num), hu.eventually (by norm_num)] with y hFy huy
    have hc := (hFy.differentiableAt (by norm_num)).hasFDerivAt.clm_apply
      (huy.differentiableAt (by norm_num)).hasFDerivAt
    exact hc.fderiv
  have h1 : ‖_root_.fderiv ℝ g x‖ ≤ (MF1 + MF0) * Mu := by
    rw [hfd_ev.self_of_nhds, Pi.add_apply]
    calc ‖(F x).comp (_root_.fderiv ℝ u x) + (_root_.fderiv ℝ F x).flip (u x)‖
        ≤ ‖(F x).comp (_root_.fderiv ℝ u x)‖ + ‖(_root_.fderiv ℝ F x).flip (u x)‖ :=
          norm_add_le _ _
      _ ≤ ‖F x‖ * ‖_root_.fderiv ℝ u x‖ +
            ‖(_root_.fderiv ℝ F x).flip‖ * ‖u x‖ := by
          gcongr
          · exact ContinuousLinearMap.opNorm_comp_le _ _
          · exact ContinuousLinearMap.le_opNorm _ _
      _ = ‖F x‖ * ‖_root_.fderiv ℝ u x‖ + ‖_root_.fderiv ℝ F x‖ * ‖u x‖ := by
          rw [ContinuousLinearMap.opNorm_flip]
      _ ≤ MF0 * Mu + MF1 * Mu := by gcongr
      _ = (MF1 + MF0) * Mu := by ring
  have h2 : ‖_root_.fderiv ℝ (_root_.fderiv ℝ g) x‖ ≤ (MF2 + 2 * MF1 + MF0) * Mu := by
    have hD1F : HasFDerivAt (_root_.fderiv ℝ F) (_root_.fderiv ℝ (_root_.fderiv ℝ F) x) x :=
      ((hF.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
    have hD0F : HasFDerivAt F (_root_.fderiv ℝ F x) x :=
      (hF.differentiableAt (by norm_num)).hasFDerivAt
    have hD1u : HasFDerivAt (_root_.fderiv ℝ u) (_root_.fderiv ℝ (_root_.fderiv ℝ u) x) x :=
      ((hu.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
    have hD0u : HasFDerivAt u (_root_.fderiv ℝ u x) x :=
      (hu.differentiableAt (by norm_num)).hasFDerivAt
    let hcomp_blm := ContinuousLinearMap.compL ℝ E E Y
    have hterm1 := (hcomp_blm.hasFDerivAt.comp x hD0F).clm_apply hD1u
    have hflip1 : HasFDerivAt (fun y => (_root_.fderiv ℝ F y).flip)
        ((flipL (n := n) Y).comp (_root_.fderiv ℝ (_root_.fderiv ℝ F) x)) x :=
      (flipL (n := n) Y).hasFDerivAt.comp x hD1F
    have hterm2 := hflip1.clm_apply hD0u
    have hfd_ev' : _root_.fderiv ℝ g =ᶠ[𝓝 x]
        ((fun y => ((hcomp_blm ∘ F) y) (_root_.fderiv ℝ u y)) +
          fun y => (_root_.fderiv ℝ F y).flip (u y)) :=
      hfd_ev.mono fun y hy => by simpa [hcomp_blm] using hy
    have hsum := (hterm1.add hterm2).congr_of_eventuallyEq hfd_ev'
    rw [hsum.fderiv]
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun h => ?_
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun a => ?_
    simp only [hcomp_blm, add_apply, ContinuousLinearMap.flip_apply,
      ContinuousLinearMap.comp_apply, flipL_apply, ContinuousLinearMap.compL_apply,
      Function.comp_apply]
    have ht1 : ‖F x (_root_.fderiv ℝ (_root_.fderiv ℝ u) x h a)‖ ≤
        MF0 * Mu * ‖h‖ * ‖a‖ := by
      calc ‖F x (_root_.fderiv ℝ (_root_.fderiv ℝ u) x h a)‖
          ≤ ‖F x‖ * ‖_root_.fderiv ℝ (_root_.fderiv ℝ u) x h a‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ ≤ MF0 * (‖_root_.fderiv ℝ (_root_.fderiv ℝ u) x h‖ * ‖a‖) := by
            gcongr; exact ContinuousLinearMap.le_opNorm _ _
        _ ≤ MF0 * ((‖_root_.fderiv ℝ (_root_.fderiv ℝ u) x‖ * ‖h‖) * ‖a‖) := by
            gcongr; exact ContinuousLinearMap.le_opNorm _ _
        _ ≤ MF0 * ((Mu * ‖h‖) * ‖a‖) := by gcongr
        _ = MF0 * Mu * ‖h‖ * ‖a‖ := by ring
    have ht2 : ‖_root_.fderiv ℝ F x h (_root_.fderiv ℝ u x a)‖ ≤
        MF1 * Mu * ‖h‖ * ‖a‖ := by
      calc ‖_root_.fderiv ℝ F x h (_root_.fderiv ℝ u x a)‖
          ≤ ‖_root_.fderiv ℝ F x h‖ * ‖_root_.fderiv ℝ u x a‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ ≤ (‖_root_.fderiv ℝ F x‖ * ‖h‖) *
              (‖_root_.fderiv ℝ u x‖ * ‖a‖) := by
            gcongr
            · exact ContinuousLinearMap.le_opNorm _ _
            · exact ContinuousLinearMap.le_opNorm _ _
        _ ≤ (MF1 * ‖h‖) * (Mu * ‖a‖) := by gcongr
        _ = MF1 * Mu * ‖h‖ * ‖a‖ := by ring
    have ht3 : ‖_root_.fderiv ℝ F x a (_root_.fderiv ℝ u x h)‖ ≤
        MF1 * Mu * ‖h‖ * ‖a‖ := by
      calc ‖_root_.fderiv ℝ F x a (_root_.fderiv ℝ u x h)‖
          ≤ ‖_root_.fderiv ℝ F x a‖ * ‖_root_.fderiv ℝ u x h‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ ≤ (‖_root_.fderiv ℝ F x‖ * ‖a‖) *
              (‖_root_.fderiv ℝ u x‖ * ‖h‖) := by
            gcongr
            · exact ContinuousLinearMap.le_opNorm _ _
            · exact ContinuousLinearMap.le_opNorm _ _
        _ ≤ (MF1 * ‖a‖) * (Mu * ‖h‖) := by gcongr
        _ = MF1 * Mu * ‖h‖ * ‖a‖ := by ring
    have ht4 : ‖_root_.fderiv ℝ (_root_.fderiv ℝ F) x h a (u x)‖ ≤
        MF2 * Mu * ‖h‖ * ‖a‖ := by
      calc ‖_root_.fderiv ℝ (_root_.fderiv ℝ F) x h a (u x)‖
          ≤ ‖_root_.fderiv ℝ (_root_.fderiv ℝ F) x h a‖ * ‖u x‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ ≤ (‖_root_.fderiv ℝ (_root_.fderiv ℝ F) x h‖ * ‖a‖) * ‖u x‖ := by
            gcongr; exact ContinuousLinearMap.le_opNorm _ _
        _ ≤ ((‖_root_.fderiv ℝ (_root_.fderiv ℝ F) x‖ * ‖h‖) * ‖a‖) *
              ‖u x‖ := by
            gcongr; exact ContinuousLinearMap.le_opNorm _ _
        _ ≤ ((MF2 * ‖h‖) * ‖a‖) * Mu := by gcongr
        _ = MF2 * Mu * ‖h‖ * ‖a‖ := by ring
    calc ‖F x (_root_.fderiv ℝ (_root_.fderiv ℝ u) x h a) +
            _root_.fderiv ℝ F x h (_root_.fderiv ℝ u x a) +
            (_root_.fderiv ℝ F x a (_root_.fderiv ℝ u x h) +
              _root_.fderiv ℝ (_root_.fderiv ℝ F) x h a (u x))‖
        ≤ ‖F x (_root_.fderiv ℝ (_root_.fderiv ℝ u) x h a) +
            _root_.fderiv ℝ F x h (_root_.fderiv ℝ u x a)‖ +
          ‖_root_.fderiv ℝ F x a (_root_.fderiv ℝ u x h) +
            _root_.fderiv ℝ (_root_.fderiv ℝ F) x h a (u x)‖ := norm_add_le _ _
      _ ≤ (‖F x (_root_.fderiv ℝ (_root_.fderiv ℝ u) x h a)‖ +
            ‖_root_.fderiv ℝ F x h (_root_.fderiv ℝ u x a)‖) +
          (‖_root_.fderiv ℝ F x a (_root_.fderiv ℝ u x h)‖ +
            ‖_root_.fderiv ℝ (_root_.fderiv ℝ F) x h a (u x)‖) :=
          add_le_add (norm_add_le _ _) (norm_add_le _ _)
      _ ≤ (MF0 * Mu * ‖h‖ * ‖a‖ + MF1 * Mu * ‖h‖ * ‖a‖) +
          (MF1 * Mu * ‖h‖ * ‖a‖ + MF2 * Mu * ‖h‖ * ‖a‖) := by linarith
      _ = (MF2 + 2 * MF1 + MF0) * Mu * ‖h‖ * ‖a‖ := by ring
  exact ⟨h0, h1, h2⟩

/-- First- and second-derivative norm bounds for `x ↦ B x (u x) (w x)` at a point `x` where
`B : E → Bilin`, `u, w : E → E` are `C²`. -/
theorem norm_fderiv_bilin_eval_le {B : E → Bilin} {u w : E → E} {x : E}
    (hB : ContDiffAt ℝ 2 B x) (hu : ContDiffAt ℝ 2 u x) (hw : ContDiffAt ℝ 2 w x)
    {MB0 MB1 MB2 MF : ℝ}
    (hB0 : ‖B x‖ ≤ MB0) (hB1 : ‖_root_.fderiv ℝ B x‖ ≤ MB1)
    (hB2 : ‖_root_.fderiv ℝ (_root_.fderiv ℝ B) x‖ ≤ MB2)
    (hu0 : ‖u x‖ ≤ MF) (hu1 : ‖_root_.fderiv ℝ u x‖ ≤ MF)
    (hu2 : ‖_root_.fderiv ℝ (_root_.fderiv ℝ u) x‖ ≤ MF)
    (hw0 : ‖w x‖ ≤ MF) (hw1 : ‖_root_.fderiv ℝ w x‖ ≤ MF)
    (hw2 : ‖_root_.fderiv ℝ (_root_.fderiv ℝ w) x‖ ≤ MF) :
    let f : E → ℝ := fun y => B y (u y) (w y)
    ‖_root_.fderiv ℝ f x‖ ≤ (MB1 + 2 * MB0) * MF ^ 2 ∧
    ‖_root_.fderiv ℝ (_root_.fderiv ℝ f) x‖ ≤ (MB2 + 4 * MB1 + 4 * MB0) * MF ^ 2 := by
  intro f
  have h1 := norm_fderiv_clm_apply_le (Y := E →L[ℝ] ℝ) hB hu hB0 hB1 hB2 hu0 hu1 hu2
  have h2 := norm_fderiv_clm_apply_le (Y := ℝ) (hB.clm_apply hu) hw h1.1 h1.2.1 h1.2.2
    hw0 hw1 hw2
  refine ⟨?_, ?_⟩
  · calc ‖_root_.fderiv ℝ f x‖ ≤ ((MB1 + MB0) * MF + MB0 * MF) * MF := h2.2.1
      _ = (MB1 + 2 * MB0) * MF ^ 2 := by ring
  · calc ‖_root_.fderiv ℝ (_root_.fderiv ℝ f) x‖
        ≤ ((MB2 + 2 * MB1 + MB0) * MF + 2 * ((MB1 + MB0) * MF) + MB0 * MF) * MF := h2.2.2
      _ = (MB2 + 4 * MB1 + 4 * MB0) * MF ^ 2 := by ring

end TauCeti.PDE
