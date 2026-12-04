module

public import PaperLib.LinearAlgebra.Matrix.CompanionMatrix
public import PaperLib.Optimization.Control.Controllability.ContinuousGramian
public import PaperLib.Optimization.Control.Controllability.Hautus
public import PaperLib.Optimization.Control.Riccati.Kleinman

import PaperLib.Analysis.ODE.RouthHurwitz
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

/-!
# Kalman Rank Criteria, Continuous-Time LTI Response, and Pole Placement

This module develops continuous-time linear time-invariant (LTI) state and output response
formulas, Kalman controllability and observability rank criteria over fields, single-input
controllable canonical form, Heymann's cyclic-vector reduction, and full state-feedback and
observer pole placement:

1. **Kalman controllability and observability rank criteria**:
   `Matrix.isControllable_iff_rank_controllabilityMatrix_eq` and
   `Matrix.isObservable_iff_rank_observabilityMatrix_eq` over arbitrary fields.
2. **Continuous-time Hurwitz stabilizability and detectability**: dot-notation constructors
   `Matrix.IsHurwitzStabilizable.of_isHurwitzStable` and
   `Matrix.IsHurwitzDetectable.of_isHurwitzStable` complementing the Hurwitz stabilizability and
   detectability API of `PaperLib.Optimization.Control.Riccati.Kleinman`.
3. **Continuous-time LTI state and output variation-of-constants response**:
   `Matrix.ltiStateResponse` and `Matrix.ltiOutputResponse`, initial-value and zero-input
   evaluations (`Matrix.ltiStateResponse_zero`, `Matrix.ltiStateResponse_zero_input`), and the
   linear state-space ODE derivative `Matrix.hasDerivAt_ltiStateResponse`.
4. **Single-input controllable canonical form, Heymann's lemma, and pole placement**:
   `Matrix.exists_singleInput_feedback_charpoly_eq`,
   `Matrix.exists_cyclic_feedback_of_isControllable`, `Matrix.exists_feedback_charpoly_eq`,
   `Matrix.exists_feedback_real_poles`, `Matrix.IsControllable.isHurwitzStabilizable`, and the
   dual observer theorems `Matrix.exists_observer_charpoly_eq`,
   `Matrix.exists_observer_real_poles`, and `Matrix.IsObservable.isHurwitzDetectable`.
5. **Non-vacuity and sharpness witnesses**: 2D double-integrator controllability, Hurwitz
   stabilizability, and pole placement to `(X + 1) ^ 2`
   (`Matrix.exists_doubleIntegrator_polePlacement_witness`), paired with the uncontrollable
   non-stabilizable witness `Matrix.exists_uncontrollable_not_isHurwitzStabilizable_witness`.

## Main declarations

- `Matrix.isControllable_iff_rank_controllabilityMatrix_eq`,
  `Matrix.isObservable_iff_rank_observabilityMatrix_eq`.
- `Matrix.IsHurwitzStabilizable.of_isHurwitzStable`,
  `Matrix.IsHurwitzDetectable.of_isHurwitzStable`.
- `Matrix.ltiStateResponse`, `Matrix.ltiOutputResponse`, `Matrix.ltiStateResponse_zero`,
  `Matrix.ltiStateResponse_zero_input`, `Matrix.hasDerivAt_ltiStateResponse`.
- `Matrix.exists_singleInput_feedback_charpoly_eq`,
  `Matrix.exists_cyclic_feedback_of_isControllable`, `Matrix.exists_feedback_charpoly_eq`,
  `Matrix.exists_feedback_real_poles`, `Matrix.IsControllable.isHurwitzStabilizable`.
- `Matrix.exists_observer_charpoly_eq`, `Matrix.exists_observer_real_poles`,
  `Matrix.IsObservable.isHurwitzDetectable`.
- `Matrix.exists_doubleIntegrator_polePlacement_witness`,
  `Matrix.exists_uncontrollable_not_isHurwitzStabilizable_witness`.

## Verification

Proved using standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

@[expose] public section


open PaperLib PaperLib.Matrix
open Filter Polynomial Topology

namespace Matrix

/-! ### 1. Kalman Controllability and Observability Rank Characterizations -/

section KalmanRankCriteria

/-- **Kalman controllability rank criterion**: over any field `K`, a pair `(A, B)` is
controllable if and only if its controllability matrix has full row rank `Fintype.card n`. -/
theorem isControllable_iff_rank_controllabilityMatrix_eq {K n m : Type*} [Field K]
    [Fintype n] [DecidableEq n] [Fintype m]
    {A : Matrix n n K} {B : Matrix n m K} :
    IsControllable A B ↔ (controllabilityMatrix A B).rank = Fintype.card n := by
  rw [← controllabilityRank_eq_card_iff_isControllable, controllabilityRank_eq_rank]

/-- **Kalman observability rank criterion**: over any field `K`, a pair `(A, C)` is
observable if and only if its observability matrix has full column rank `Fintype.card n`. -/
theorem isObservable_iff_rank_observabilityMatrix_eq {K n p : Type*} [Field K]
    [Fintype n] [DecidableEq n] [Finite p]
    {A : Matrix n n K} {C : Matrix p n K} :
    IsObservable A C ↔ (observabilityMatrix A C).rank = Fintype.card n := by
  have : Fintype p := Fintype.ofFinite p
  rw [← observabilityRank_eq_card_iff_isObservable, observabilityRank_eq_rank]

end KalmanRankCriteria

/-! ### 2. Continuous-Time Hurwitz Stabilizability and Detectability -/

section HurwitzStabilizabilityHelpers

/-- Every Hurwitz-stable matrix `A` makes `(A, B)` Hurwitz stabilizable via zero feedback. -/
theorem IsHurwitzStabilizable.of_isHurwitzStable {n m : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] {A : Matrix n n ℝ} (hA : A.IsHurwitzStable) (B : Matrix n m ℝ) :
    A.IsHurwitzStabilizable B :=
  hA.isHurwitzStabilizable B

/-- Every Hurwitz-stable matrix `A` makes `(A, C)` Hurwitz detectable via zero output
injection. -/
theorem IsHurwitzDetectable.of_isHurwitzStable {n p : Type*} [Fintype n] [DecidableEq n]
    [Fintype p] {A : Matrix n n ℝ} (hA : A.IsHurwitzStable) (C : Matrix p n ℝ) :
    A.IsHurwitzDetectable C :=
  hA.isHurwitzDetectable C

end HurwitzStabilizabilityHelpers

/-! ### 3. Continuous-Time LTI State and Output Variation-of-Constants Response -/

section ContinuousLTIResponse

open scoped Matrix.Norms.Operator

variable {n m p : Type*} [Fintype n] [DecidableEq n] [Fintype m]

/-- Continuous-time LTI state trajectory
$x(t) = e^{tA} x_0 + \int_0^t e^{(t - \tau) A} B u(\tau)\,d\tau$
solving $\dot{x}(t) = A x(t) + B u(t)$ with initial state $x(0) = x_0$. -/
noncomputable def ltiStateResponse (A : Matrix n n ℝ) (B : Matrix n m ℝ) (x₀ : n → ℝ)
    (u : ℝ → m → ℝ) (t : ℝ) : n → ℝ :=
  NormedSpace.exp (t • A) *ᵥ x₀ +
    ∫ τ in (0 : ℝ)..t, NormedSpace.exp ((t - τ) • A) *ᵥ (B *ᵥ u τ)

/-- Definitional unfolding of `Matrix.ltiStateResponse`. -/
theorem ltiStateResponse_def (A : Matrix n n ℝ) (B : Matrix n m ℝ) (x₀ : n → ℝ)
    (u : ℝ → m → ℝ) (t : ℝ) :
    ltiStateResponse A B x₀ u t =
      NormedSpace.exp (t • A) *ᵥ x₀ +
        ∫ τ in (0 : ℝ)..t, NormedSpace.exp ((t - τ) • A) *ᵥ (B *ᵥ u τ) :=
  rfl

/-- Pointwise evaluation of `Matrix.ltiStateResponse`. -/
@[simp, grind =]
theorem ltiStateResponse_apply (A : Matrix n n ℝ) (B : Matrix n m ℝ) (x₀ : n → ℝ)
    (u : ℝ → m → ℝ) (t : ℝ) :
    ltiStateResponse A B x₀ u t =
      NormedSpace.exp (t • A) *ᵥ x₀ +
        ∫ τ in (0 : ℝ)..t, NormedSpace.exp ((t - τ) • A) *ᵥ (B *ᵥ u τ) :=
  rfl

/-- `Matrix.ltiStateResponse` coincides with `Matrix.linearVariationOfConstants` from `0` with
forcing `τ ↦ B *ᵥ u τ`. -/
theorem ltiStateResponse_eq_linearVariationOfConstants (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (x₀ : n → ℝ) (u : ℝ → m → ℝ) (t : ℝ) :
    ltiStateResponse A B x₀ u t =
      linearVariationOfConstants A (fun τ ↦ B *ᵥ u τ) 0 x₀ t := by
  simp [linearVariationOfConstants_def]

/-- Continuous-time LTI output trajectory $y(t) = C x(t)$ associated with
`Matrix.ltiStateResponse`. -/
noncomputable def ltiOutputResponse (A : Matrix n n ℝ) (B : Matrix n m ℝ) (C : Matrix p n ℝ)
    (x₀ : n → ℝ) (u : ℝ → m → ℝ) (t : ℝ) : p → ℝ :=
  C *ᵥ ltiStateResponse A B x₀ u t

/-- Definitional unfolding of `Matrix.ltiOutputResponse`. -/
theorem ltiOutputResponse_def (A : Matrix n n ℝ) (B : Matrix n m ℝ) (C : Matrix p n ℝ)
    (x₀ : n → ℝ) (u : ℝ → m → ℝ) (t : ℝ) :
    ltiOutputResponse A B C x₀ u t = C *ᵥ ltiStateResponse A B x₀ u t :=
  rfl

/-- Pointwise evaluation of `Matrix.ltiOutputResponse`. -/
@[simp, grind =]
theorem ltiOutputResponse_apply (A : Matrix n n ℝ) (B : Matrix n m ℝ) (C : Matrix p n ℝ)
    (x₀ : n → ℝ) (u : ℝ → m → ℝ) (t : ℝ) :
    ltiOutputResponse A B C x₀ u t = C *ᵥ ltiStateResponse A B x₀ u t :=
  rfl

/-- Initial-state evaluation `ltiStateResponse A B x₀ u 0 = x₀`. -/
theorem ltiStateResponse_zero (A : Matrix n n ℝ) (B : Matrix n m ℝ) (x₀ : n → ℝ)
    (u : ℝ → m → ℝ) :
    ltiStateResponse A B x₀ u 0 = x₀ := by
  simp

/-- Zero-input evaluation `ltiStateResponse A B x₀ 0 t = exp (t • A) *ᵥ x₀`. -/
theorem ltiStateResponse_zero_input (A : Matrix n n ℝ) (B : Matrix n m ℝ) (x₀ : n → ℝ)
    (t : ℝ) :
    ltiStateResponse A B x₀ 0 t = NormedSpace.exp (t • A) *ᵥ x₀ := by
  simp

private lemma exp_smul_add_eq_mul (A : Matrix n n ℝ) (s t : ℝ) :
    NormedSpace.exp ((s + t) • A) = NormedSpace.exp (s • A) * NormedSpace.exp (t • A) := by
  rw [add_smul]
  exact Matrix.exp_add_of_commute (s • A) (t • A) (((Commute.refl A).smul_left s).smul_right t)

private lemma exp_smul_sub_eq_mul (A : Matrix n n ℝ) (s t : ℝ) :
    NormedSpace.exp ((s - t) • A) = NormedSpace.exp (s • A) * NormedSpace.exp ((-t) • A) := by
  rw [sub_eq_add_neg, exp_smul_add_eq_mul]

private lemma exp_smul_mul_exp_neg_eq_one (A : Matrix n n ℝ) (t : ℝ) :
    NormedSpace.exp (t • A) * NormedSpace.exp ((-t) • A) = 1 := by
  rw [← exp_smul_add_eq_mul, add_neg_cancel, zero_smul, NormedSpace.exp_zero]

private lemma continuous_exp_smul_mat (A : Matrix n n ℝ) :
    Continuous fun s : ℝ ↦ NormedSpace.exp (s • A) :=
  continuous_iff_continuousAt.mpr fun t ↦ (hasDerivAt_exp_smul_const A t).continuousAt

/-- **Differentiation of the continuous-time LTI state response**: for any continuous input
`u : ℝ → m → ℝ`, `ltiStateResponse A B x₀ u` is everywhere differentiable with derivative
`A *ᵥ ltiStateResponse A B x₀ u t + B *ᵥ u t`. -/
theorem hasDerivAt_ltiStateResponse (A : Matrix n n ℝ) (B : Matrix n m ℝ) (x₀ : n → ℝ)
    {u : ℝ → m → ℝ} (hu : Continuous u) (t : ℝ) :
    HasDerivAt (ltiStateResponse A B x₀ u)
      (A *ᵥ ltiStateResponse A B x₀ u t + B *ᵥ u t) t := by
  let g : ℝ → n → ℝ := fun τ ↦ NormedSpace.exp ((-τ) • A) *ᵥ (B *ᵥ u τ)
  have hg_cont : Continuous g := by
    refine continuous_pi fun i ↦ ?_
    change Continuous fun τ : ℝ ↦
      ∑ j : n, (NormedSpace.exp ((-τ) • A)) i j * (B *ᵥ u τ) j
    have hE : ∀ j : n, Continuous fun τ : ℝ ↦ (NormedSpace.exp ((-τ) • A)) i j := fun j ↦
      (continuous_apply j).comp
        ((continuous_apply i).comp
          ((continuous_exp_smul_mat A).comp continuous_neg))
    have hBu : ∀ j : n, Continuous fun τ : ℝ ↦ (B *ᵥ u τ) j := fun j ↦ by
      change Continuous fun τ : ℝ ↦ ∑ k : m, B j k * u τ k
      have hk : ∀ k : m, Continuous fun τ : ℝ ↦ B j k * u τ k := fun k ↦
        continuous_const.mul ((continuous_apply k).comp hu)
      fun_prop
    fun_prop
  let J : ℝ → n → ℝ := fun s ↦ x₀ + ∫ τ in (0 : ℝ)..s, g τ
  have hfactor : ∀ s : ℝ, ltiStateResponse A B x₀ u s = NormedSpace.exp (s • A) *ᵥ J s := by
    intro s
    have hcomm :
        (∫ τ in (0 : ℝ)..s, NormedSpace.exp (s • A) *ᵥ g τ) =
          NormedSpace.exp (s • A) *ᵥ (∫ τ in (0 : ℝ)..s, g τ) :=
      (NormedSpace.exp (s • A)).mulVecLin.toContinuousLinearMap.intervalIntegral_comp_comm
        (hg_cont.intervalIntegrable 0 s)
    rw [ltiStateResponse_def, mulVec_add, ← hcomm]
    congr 1
    refine intervalIntegral.integral_congr fun τ _ ↦ ?_
    simp only [g, mulVec_mulVec, exp_smul_sub_eq_mul, Matrix.mul_assoc]
  have hJ_deriv : HasDerivAt J (g t) t := by
    have hint_deriv : HasDerivAt (fun s : ℝ ↦ ∫ τ in (0 : ℝ)..s, g τ) (g t) t :=
      intervalIntegral.integral_hasDerivAt_right (hg_cont.intervalIntegrable 0 t)
        hg_cont.aestronglyMeasurable.stronglyMeasurableAtFilter hg_cont.continuousAt
    simpa [J] using hint_deriv.const_add x₀
  have hE_deriv :
      HasDerivAt (fun s : ℝ ↦ NormedSpace.exp (s • A)) (A * NormedSpace.exp (t • A)) t :=
    hasDerivAt_exp_smul_left A t
  have hcoord : ∀ i : n,
      HasDerivAt (fun s : ℝ ↦ (NormedSpace.exp (s • A) *ᵥ J s) i)
        ((A *ᵥ ltiStateResponse A B x₀ u t + B *ᵥ u t) i) t := by
    intro i
    have hsum :
        HasDerivAt (fun s : ℝ ↦ ∑ j : n, (NormedSpace.exp (s • A)) i j * J s j)
          (∑ j : n, ((A * NormedSpace.exp (t • A)) i j * J t j +
            (NormedSpace.exp (t • A)) i j * g t j)) t := by
      refine HasDerivAt.fun_sum fun j _ ↦ ?_
      let proj_ij : Matrix n n ℝ →L[ℝ] ℝ :=
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : n ↦ ℝ) j).comp
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : n ↦ n → ℝ) i)
      have hEij :
          HasDerivAt (fun s : ℝ ↦ (NormedSpace.exp (s • A)) i j)
            ((A * NormedSpace.exp (t • A)) i j) t :=
        proj_ij.hasFDerivAt.comp_hasDerivAt t hE_deriv
      have hJj : HasDerivAt (fun s : ℝ ↦ J s j) (g t j) t :=
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : n ↦ ℝ) j).hasFDerivAt.comp_hasDerivAt
          t hJ_deriv
      exact hEij.mul hJj
    refine hsum.congr_deriv ?_
    rw [Finset.sum_add_distrib]
    have h1 :
        ∑ j : n, (A * NormedSpace.exp (t • A)) i j * J t j =
          (A *ᵥ ltiStateResponse A B x₀ u t) i := by
      rw [hfactor t, mulVec_mulVec]
      rfl
    have h2 : ∑ j : n, (NormedSpace.exp (t • A)) i j * g t j = (B *ᵥ u t) i := by
      have hvec : NormedSpace.exp (t • A) *ᵥ g t = B *ᵥ u t := by
        dsimp only [g]
        rw [mulVec_mulVec, exp_smul_mul_exp_neg_eq_one, one_mulVec]
      exact congrFun hvec i
    rw [h1, h2, Pi.add_apply]
  have hfderiv :
      HasFDerivAt (fun s : ℝ ↦ NormedSpace.exp (s • A) *ᵥ J s)
        (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ)
          (A *ᵥ ltiStateResponse A B x₀ u t + B *ᵥ u t)) t :=
    hasFDerivAt_pi.mpr fun i ↦ (hcoord i).hasFDerivAt
  simpa using hfderiv.hasDerivAt.congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun s ↦ hfactor s)

end ContinuousLTIResponse

/-! ### 4. Controllable Canonical Form, Heymann's Lemma, and Pole Placement -/

section PolePlacement

private lemma charpoly_conj_of_inv {R : Type*} [CommRing R] {d : ℕ}
    (P Pinv M : Matrix (Fin d) (Fin d) R) (hinv : Pinv * P = 1) :
    (P * M * Pinv).charpoly = M.charpoly := by
  rw [Matrix.charpoly_mul_comm (P * M) Pinv, ← Matrix.mul_assoc, hinv, Matrix.one_mul]

private def cyclicVecMat {R : Type*} [CommRing R] {d : ℕ}
    (A : Matrix (Fin d) (Fin d) R) (b : Fin d → R) :
    Matrix (Fin d) (Fin d) R :=
  Matrix.of fun i j ↦ (A ^ (j : ℕ) *ᵥ b) i

private lemma isUnit_det_cyclicVecMat_of_isControllable {K : Type*} [Field K]
    {d : ℕ} {A : Matrix (Fin d) (Fin d) K} {b : Fin d → K}
    (hctrl : IsControllable A (replicateCol (Fin 1) b)) :
    IsUnit (cyclicVecMat A b).det := by
  have hsub :
      controllabilityVectorMatrix A b =
        Matrix.reindex (Equiv.refl (Fin d)) (finCongr (Fintype.card_fin d)).symm
          (cyclicVecMat A b) := by
    ext i t
    rfl
  have hrank : (cyclicVecMat A b).rank = Fintype.card (Fin d) := by
    have h1 : (controllabilityVectorMatrix A b).rank = Fintype.card (Fin d) := by
      rw [← controllabilityRank_replicateCol_eq_rank_controllabilityVectorMatrix,
        controllabilityRank_eq_card_iff_isControllable]
      exact hctrl
    rwa [hsub, Matrix.rank_reindex] at h1
  have htop : LinearMap.range (cyclicVecMat A b).mulVecLin = ⊤ := by
    refine Submodule.eq_top_of_finrank_eq ?_
    rw [Module.finrank_fintype_fun_eq_card]
    exact hrank
  have hsurj : Function.Surjective (cyclicVecMat A b).mulVecLin :=
    LinearMap.range_eq_top.mp htop
  have hinj : Function.Injective (cyclicVecMat A b).mulVecLin :=
    LinearMap.injective_iff_surjective.mpr hsurj
  exact (Matrix.isUnit_iff_isUnit_det _).mp (Matrix.mulVec_injective_iff_isUnit.mp hinj)

private lemma mul_cyclicVecMat_eq_mul_companion {R : Type*} [CommRing R]
    {d' : ℕ} (A : Matrix (Fin (d' + 1)) (Fin (d' + 1)) R) (b : Fin (d' + 1) → R) :
    A * cyclicVecMat A b = cyclicVecMat A b * companion (d' + 1) A.charpoly := by
  rcases subsingleton_or_nontrivial R with hR | hR
  · exact Subsingleton.elim _ _
  let T := cyclicVecMat A b
  let Ac := companion (d' + 1) A.charpoly
  ext i j
  have hTc : ∀ c : Fin (d' + 1), T *ᵥ Pi.single c 1 = A ^ (c : ℕ) *ᵥ b := by
    intro c
    ext r
    rw [Matrix.mulVec, dotProduct,
      Fintype.sum_eq_single c (fun x hx ↦ by simp [Pi.single_eq_of_ne hx])]
    simp [T, cyclicVecMat]
  have hcol : ∀ c : Fin (d' + 1), (A * T) *ᵥ Pi.single c 1 = (T * Ac) *ᵥ Pi.single c 1 := by
    intro c
    refine Fin.lastCases ?_ (fun r ↦ ?_) c
    · conv_lhs => rw [← mulVec_mulVec, hTc (Fin.last d'), mulVec_mulVec, ← pow_succ']
      conv_rhs => rw [← mulVec_mulVec, companion_mulVec_single_last]
      have hchar :
          A ^ (d' + 1) = -∑ k : Fin (d' + 1), A.charpoly.coeff (k : ℕ) • A ^ (k : ℕ) := by
        have heval := Matrix.aeval_self_charpoly A
        rw [Polynomial.aeval_eq_sum_range, A.charpoly_natDegree_eq_dim, Fintype.card_fin,
          Finset.sum_range_succ] at heval
        have hlead : A.charpoly.coeff (d' + 1) = 1 := by
          have hd : A.charpoly.natDegree = d' + 1 := by
            rw [A.charpoly_natDegree_eq_dim, Fintype.card_fin]
          have h1 : A.charpoly.coeff A.charpoly.natDegree = 1 := by
            rw [Polynomial.coeff_natDegree, A.charpoly_monic.leadingCoeff]
          rwa [hd] at h1
        rw [hlead, one_smul] at heval
        have hsum_fin :
            ∑ k : Fin (d' + 1), A.charpoly.coeff (k : ℕ) • A ^ (k : ℕ) =
              ∑ x ∈ Finset.range (d' + 1), A.charpoly.coeff x • A ^ x :=
          Fin.sum_univ_eq_sum_range (fun x ↦ A.charpoly.coeff x • A ^ x) (d' + 1)
        rw [hsum_fin]
        exact eq_neg_of_add_eq_zero_right heval
      rw [Fin.val_last, hchar, neg_mulVec, sum_mulVec]
      ext row
      simp only [T, cyclicVecMat, Matrix.mulVec, dotProduct, Matrix.of_apply,
        Pi.neg_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, smul_mulVec]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun x _ ↦ by ring
    · conv_lhs => rw [← mulVec_mulVec, hTc r.castSucc, mulVec_mulVec, ← pow_succ']
      conv_rhs => rw [← mulVec_mulVec, companion_mulVec_single_castSucc]
      rw [hTc r.succ, Fin.val_castSucc, Fin.val_succ]
  have h1 := congrFun (hcol j) i
  rw [Matrix.mulVec, dotProduct,
    Fintype.sum_eq_single j (fun x hx ↦ by simp [Pi.single_eq_of_ne hx])] at h1
  rw [Matrix.mulVec, dotProduct,
    Fintype.sum_eq_single j (fun x hx ↦ by simp [Pi.single_eq_of_ne hx])] at h1
  simpa using h1

private lemma cyclicVecMat_mulVec_single_zero {R : Type*} [CommRing R]
    {d' : ℕ} (A : Matrix (Fin (d' + 1)) (Fin (d' + 1)) R) (b : Fin (d' + 1) → R) :
    cyclicVecMat A b *ᵥ Pi.single 0 1 = b := by
  ext i
  rw [Matrix.mulVec, dotProduct,
    Fintype.sum_eq_single (0 : Fin (d' + 1)) (fun k hk ↦ by simp [Pi.single_eq_of_ne hk])]
  simp [cyclicVecMat]

private def reversePermMatrix (R : Type*) [Semiring R] (n : ℕ) :
    Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j ↦ if i.1 + j.1 + 1 = n then 1 else 0

private lemma reversePermMatrix_mul_self (R : Type*) [Semiring R] (n : ℕ) :
    reversePermMatrix R n * reversePermMatrix R n = 1 := by
  ext i j
  simp only [reversePermMatrix, Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply]
  have hk : (⟨n - 1 - i.1, by omega⟩ : Fin n) ∈ Finset.univ := Finset.mem_univ _
  rw [Finset.sum_eq_single ⟨n - 1 - i.1, by omega⟩]
  · by_cases hij : i = j
    · subst hij
      simp [show i.1 + (n - 1 - i.1) + 1 = n by omega,
        show n - 1 - i.1 + i.1 + 1 = n by omega]
    · have hne : ¬ (n - 1 - i.1 + j.1 + 1 = n) := by
        intro h
        apply hij
        ext
        omega
      simp [hij, hne]
  · intro k _ hne
    have hne' : ¬ (i.1 + k.1 + 1 = n) := by
      intro h
      apply hne
      ext
      simp only
      omega
    simp [hne']
  · intro hmem
    exact absurd hk hmem

private def lowerCompanion (R : Type*) [Ring R] (n : ℕ) (p : R[X]) :
    Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j ↦
    if i.1 = 0 then -p.coeff (n - 1 - j.1) else (if j.1 + 1 = i.1 then 1 else 0)

private lemma reversePerm_mul_companionTranspose_mul_reversePerm {R : Type*} [Ring R]
    (d' : ℕ) (p : R[X]) :
    reversePermMatrix R (d' + 1) * (companion (d' + 1) p)ᵀ * reversePermMatrix R (d' + 1) =
      lowerCompanion R (d' + 1) p := by
  ext i j
  rw [Matrix.mul_assoc, Matrix.mul_apply]
  have ha : (⟨d' - i.1, by omega⟩ : Fin (d' + 1)) ∈ Finset.univ := Finset.mem_univ _
  rw [Finset.sum_eq_single ⟨d' - i.1, by omega⟩]
  · rw [Matrix.mul_apply]
    have hb : (⟨d' - j.1, by omega⟩ : Fin (d' + 1)) ∈ Finset.univ := Finset.mem_univ _
    rw [Finset.sum_eq_single ⟨d' - j.1, by omega⟩]
    · simp only [reversePermMatrix, lowerCompanion, Matrix.transpose_apply, companion_apply,
        Matrix.of_apply]
      have hi1 : i.1 + (d' - i.1) + 1 = d' + 1 := by omega
      have hj1 : (d' - j.1) + j.1 + 1 = d' + 1 := by omega
      simp only [hi1, hj1, ↓reduceIte, one_mul, mul_one]
      by_cases hi0 : i.1 = 0
      · have hnot : ¬ (d' - i.1 + 1 < d' + 1) := by omega
        rw [ite_eq_left hi0, ite_eq_right hnot]
        simp only [Nat.add_sub_cancel]
      · have hlt : d' - i.1 + 1 < d' + 1 := by omega
        have heq : (d' - j.1 = d' - i.1 + 1) ↔ (j.1 + 1 = i.1) := by omega
        rw [ite_eq_right hi0, ite_eq_left hlt]
        simp only [heq]
    · intro b _ hne
      have hne' : ¬ (b.1 + j.1 + 1 = d' + 1) := by
        intro h
        apply hne
        ext
        simp only
        omega
      simp only [reversePermMatrix, Matrix.of_apply, ite_eq_right hne', mul_zero]
    · intro hmem
      exact absurd hb hmem
  · intro a _ hne
    have hne' : ¬ (i.1 + a.1 + 1 = d' + 1) := by
      intro h
      apply hne
      ext
      simp only
      omega
    simp only [reversePermMatrix, Matrix.of_apply, ite_eq_right hne', zero_mul]
  · intro hmem
    exact absurd ha hmem

private lemma charpoly_lowerCompanion {R : Type*} [CommRing R] {d' : ℕ} {p : R[X]}
    (hmonic : p.Monic) (hdeg : p.natDegree = d' + 1) :
    (lowerCompanion R (d' + 1) p).charpoly = p := by
  rw [← reversePerm_mul_companionTranspose_mul_reversePerm,
    charpoly_conj_of_inv (reversePermMatrix R (d' + 1)) (reversePermMatrix R (d' + 1))
      (companion (d' + 1) p)ᵀ (reversePermMatrix_mul_self R (d' + 1)),
    Matrix.charpoly_transpose]
  refine charpoly_companion_of_coeff ?_ ?_
  · have h1 : p.coeff p.natDegree = 1 := by
      rw [Polynomial.coeff_natDegree, hmonic.leadingCoeff]
    rwa [hdeg] at h1
  · rw [Polynomial.degree_le_iff_coeff_zero]
    intro k hk
    have hgt : p.natDegree < k := by
      rw [hdeg]
      exact WithBot.coe_lt_coe.mp hk
    exact Polynomial.coeff_eq_zero_of_natDegree_lt hgt

private lemma lowerCompanion_pow_mulVec_single_zero_diag {R : Type*} [CommRing R]
    (d' : ℕ) (p : R[X]) :
    ∀ k : ℕ, (hk : k < d' + 1) →
      ((lowerCompanion R (d' + 1) p ^ k) *ᵥ Pi.single 0 1) ⟨k, hk⟩ = 1 ∧
        ∀ i : Fin (d' + 1), k < i.1 →
          ((lowerCompanion R (d' + 1) p ^ k) *ᵥ Pi.single 0 1) i = 0 := by
  intro k
  induction k with
  | zero =>
    intro hk
    refine ⟨?_, fun i hi ↦ ?_⟩
    · simp
    · rw [pow_zero, one_mulVec, Pi.single_eq_of_ne]
      intro h
      rw [h] at hi
      simp at hi
  | succ k ih =>
    intro hk
    obtain ⟨hdiag, hbelow⟩ := ih (Nat.lt_of_succ_lt hk)
    let v : Fin (d' + 1) → R := (lowerCompanion R (d' + 1) p ^ k) *ᵥ Pi.single 0 1
    have hstep :
        (lowerCompanion R (d' + 1) p ^ (k + 1)) *ᵥ Pi.single 0 1 =
          lowerCompanion R (d' + 1) p *ᵥ v := by
      rw [pow_succ', ← mulVec_mulVec]
    have hrow : ∀ r : Fin (d' + 1), r.1 ≠ 0 →
        (lowerCompanion R (d' + 1) p *ᵥ v) r = v ⟨r.1 - 1, by omega⟩ := by
      intro r hr0
      rw [Matrix.mulVec, dotProduct]
      have hm : (⟨r.1 - 1, by omega⟩ : Fin (d' + 1)) ∈ Finset.univ := Finset.mem_univ _
      rw [Finset.sum_eq_single ⟨r.1 - 1, by omega⟩]
      · simp only [lowerCompanion, Matrix.of_apply, ite_eq_right hr0,
          show r.1 - 1 + 1 = r.1 by omega, ↓reduceIte, one_mul]
      · intro j _ hne
        have hne' : ¬ (j.1 + 1 = r.1) := by
          intro h
          apply hne
          ext
          simp only
          omega
        simp only [lowerCompanion, Matrix.of_apply, ite_eq_right hr0, ite_eq_right hne', zero_mul]
      · intro hmem
        exact absurd hm hmem
    refine ⟨?_, fun i hi ↦ ?_⟩
    · rw [hstep, hrow ⟨k + 1, hk⟩ (by simp)]
      have hidx : (⟨k + 1 - 1, by omega⟩ : Fin (d' + 1)) = ⟨k, Nat.lt_of_succ_lt hk⟩ := by
        ext
        simp
      rw [hidx]
      exact hdiag
    · rw [hstep, hrow i (by omega)]
      have hlt_sub : k < i.1 - 1 := by
        have : k + 1 < i.1 := hi
        omega
      exact hbelow ⟨i.1 - 1, by omega⟩ hlt_sub

private lemma isUnit_det_cyclicVecMat_lowerCompanion {R : Type*} [CommRing R]
    (d' : ℕ) (p : R[X]) :
    IsUnit (cyclicVecMat (lowerCompanion R (d' + 1) p) (Pi.single 0 1)).det := by
  let U := cyclicVecMat (lowerCompanion R (d' + 1) p) (Pi.single 0 1)
  have htri : U.BlockTriangular id := by
    intro i j hij
    simp only [id_eq] at hij
    exact (lowerCompanion_pow_mulVec_single_zero_diag d' p j.1 j.2).2 i hij
  rw [Matrix.det_of_isUpperTriangular htri]
  have hprod : ∏ i : Fin (d' + 1), U i i = 1 := by
    refine Finset.prod_eq_one fun i _ ↦ ?_
    exact (lowerCompanion_pow_mulVec_single_zero_diag d' p i.1 i.2).1
  rw [hprod]
  exact isUnit_one

/-- **Single-input pole placement over any field**: if `(A, b)` is controllable on `Fin d`, then
for any monic polynomial `p` of degree `d`, there exists a row feedback gain `k` such that
`(A - replicateCol (Fin 1) b * replicateRow (Fin 1) k).charpoly = p`. -/
theorem exists_singleInput_feedback_charpoly_eq {K : Type*} [Field K] {d : ℕ}
    {A : Matrix (Fin d) (Fin d) K} {b : Fin d → K}
    (hctrl : IsControllable A (replicateCol (Fin 1) b))
    {p : Polynomial K} (hmonic : p.Monic) (hdeg : p.natDegree = d) :
    ∃ k : Fin d → K,
      (A - replicateCol (Fin 1) b * replicateRow (Fin 1) k).charpoly = p := by
  cases d with
  | zero =>
    refine ⟨0, ?_⟩
    let M := A - replicateCol (Fin 1) b * replicateRow (Fin 1) (0 : Fin 0 → K)
    have hdegM : M.charpoly.natDegree = 0 := by
      rw [M.charpoly_natDegree_eq_dim, Fintype.card_fin]
    rw [Polynomial.eq_one_of_monic_natDegree_zero M.charpoly_monic hdegM]
    exact (Polynomial.eq_one_of_monic_natDegree_zero hmonic hdeg).symm
  | succ d' =>
    let T := cyclicVecMat A b
    have hT : IsUnit T.det := isUnit_det_cyclicVecMat_of_isControllable hctrl
    let M := lowerCompanion K (d' + 1) A.charpoly
    have hM_char : M.charpoly = A.charpoly :=
      charpoly_lowerCompanion A.charpoly_monic
        (by rw [A.charpoly_natDegree_eq_dim, Fintype.card_fin])
    let U := cyclicVecMat M (Pi.single 0 1)
    have hU : IsUnit U.det := isUnit_det_cyclicVecMat_lowerCompanion d' A.charpoly
    let Ac := companion (d' + 1) A.charpoly
    have hAT : A * T = T * Ac := mul_cyclicVecMat_eq_mul_companion A b
    have hMU : M * U = U * Ac := by
      have h := mul_cyclicVecMat_eq_mul_companion M (Pi.single 0 1)
      rwa [hM_char] at h
    let P := T * U⁻¹
    let Pinv := U * T⁻¹
    have hPPinv : P * Pinv = 1 := by
      calc
        T * U⁻¹ * (U * T⁻¹) = T * (U⁻¹ * U) * T⁻¹ := by simp only [Matrix.mul_assoc]
        _ = T * 1 * T⁻¹ := by rw [Matrix.nonsing_inv_mul U hU]
        _ = 1 := by rw [Matrix.mul_one, Matrix.mul_nonsing_inv T hT]
    have hPinvP : Pinv * P = 1 := by
      calc
        U * T⁻¹ * (T * U⁻¹) = U * (T⁻¹ * T) * U⁻¹ := by simp only [Matrix.mul_assoc]
        _ = U * 1 * U⁻¹ := by rw [Matrix.nonsing_inv_mul T hT]
        _ = 1 := by rw [Matrix.mul_one, Matrix.mul_nonsing_inv U hU]
    have hPAP : Pinv * A * P = M := by
      calc
        U * T⁻¹ * A * (T * U⁻¹) = U * (T⁻¹ * (A * T)) * U⁻¹ := by
          simp only [Matrix.mul_assoc]
        _ = U * (T⁻¹ * (T * Ac)) * U⁻¹ := by rw [hAT]
        _ = U * Ac * U⁻¹ := by
          rw [← Matrix.mul_assoc T⁻¹ T Ac, Matrix.nonsing_inv_mul T hT, Matrix.one_mul]
        _ = M * U * U⁻¹ := by rw [hMU]
        _ = M := by rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv U hU, Matrix.mul_one]
    have hPb : Pinv *ᵥ b = Pi.single 0 1 := by
      have hTb : T⁻¹ *ᵥ b = Pi.single 0 1 := by
        rw [← cyclicVecMat_mulVec_single_zero A b, mulVec_mulVec,
          Matrix.nonsing_inv_mul T hT, one_mulVec]
      change (U * T⁻¹) *ᵥ b = Pi.single 0 1
      rw [← mulVec_mulVec, hTb]
      exact cyclicVecMat_mulVec_single_zero M (Pi.single 0 1)
    let kc : Fin (d' + 1) → K :=
      fun j ↦ p.coeff (d' - j.1) - A.charpoly.coeff (d' - j.1)
    let k : Fin (d' + 1) → K := kc ᵥ* Pinv
    refine ⟨k, ?_⟩
    let bk : Matrix (Fin (d' + 1)) (Fin (d' + 1)) K :=
      (replicateCol (Fin 1) b : Matrix (Fin (d' + 1)) (Fin 1) K) *
        (replicateRow (Fin 1) k : Matrix (Fin 1) (Fin (d' + 1)) K)
    have hrank1 :
        Pinv * bk * P =
          (replicateCol (Fin 1) (Pi.single 0 1) : Matrix (Fin (d' + 1)) (Fin 1) K) *
            (replicateRow (Fin 1) kc : Matrix (Fin 1) (Fin (d' + 1)) K) := by
      have hkP : k ᵥ* P = kc := by
        dsimp only [k]
        rw [vecMul_vecMul, hPinvP, vecMul_one]
      ext i j
      rw [Matrix.mul_apply, Matrix.mul_apply]
      simp only [bk, Matrix.mul_apply, replicateCol_apply, replicateRow_apply,
        Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
      have hsum :
          (∑ c : Fin (d' + 1), (∑ a : Fin (d' + 1), Pinv i a * (b a * k c)) * P c j) =
            (Pinv *ᵥ b) i * (k ᵥ* P) j := by
        simp only [Matrix.mulVec, Matrix.vecMul, dotProduct, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
        ring
      rw [hsum, hPb, hkP]
    have hsub : Pinv * (A - bk) * P = lowerCompanion K (d' + 1) p := by
      rw [Matrix.mul_sub, Matrix.sub_mul, hPAP, hrank1]
      ext i j
      simp only [M, lowerCompanion, Matrix.sub_apply, Matrix.of_apply, Matrix.mul_apply,
        replicateCol_apply, replicateRow_apply, Finset.univ_unique, Fin.default_eq_zero,
        Finset.sum_singleton, Pi.single_apply, kc]
      by_cases hi0 : i = 0
      · subst hi0
        simp only [Fin.val_zero, ↓reduceIte, one_mul, Nat.add_sub_cancel]
        ring
      · have hi0' : i.1 ≠ 0 := fun h ↦ hi0 (Fin.ext h)
        simp [hi0, hi0']
    change (A - bk).charpoly = p
    rw [← charpoly_conj_of_inv Pinv P (A - bk) hPPinv, hsub]
    exact charpoly_lowerCompanion hmonic hdeg

private lemma linearIndependent_fin_snoc {K : Type*} [Field K] {V : Type*} [AddCommGroup V]
    [Module K V] {r : ℕ} {v : Fin r → V} (hv : LinearIndependent K v) {w : V}
    (hw : w ∉ Submodule.span K (Set.range v)) :
    LinearIndependent K (Fin.snoc v w) := by
  rw [Fintype.linearIndependent_iff] at hv ⊢
  intro g hg
  rw [Fin.sum_univ_castSucc] at hg
  simp only [Fin.snoc_castSucc, Fin.snoc_last] at hg
  have hglast : g (Fin.last r) = 0 := by
    by_contra hne
    have hw_mem : w ∈ Submodule.span K (Set.range v) := by
      have hw_eq : w = (-g (Fin.last r))⁻¹ • ∑ i : Fin r, g i.castSucc • v i := by
        have h1 : g (Fin.last r) • w = -(∑ i : Fin r, g i.castSucc • v i) :=
          eq_neg_of_add_eq_zero_right hg
        calc
          w = (g (Fin.last r))⁻¹ • (g (Fin.last r) • w) := by
            rw [smul_smul, inv_mul_cancel₀ hne, one_smul]
          _ = (g (Fin.last r))⁻¹ • (-(∑ i : Fin r, g i.castSucc • v i)) := by rw [h1]
          _ = (-g (Fin.last r))⁻¹ • ∑ i : Fin r, g i.castSucc • v i := by
            rw [smul_neg, inv_neg, neg_smul]
      rw [hw_eq]
      exact Submodule.smul_mem _ _ (Submodule.sum_mem _ fun i _ ↦
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩))
    exact hw hw_mem
  rw [hglast, zero_smul, add_zero] at hg
  have hgcast := hv (fun i ↦ g i.castSucc) hg
  refine Fin.lastCases hglast (fun i ↦ hgcast i)

private lemma exists_cyclic_chain {K : Type*} [Field K] {d : ℕ} {m : Type*} [Fintype m]
    {A : Matrix (Fin d) (Fin d) K} {B : Matrix (Fin d) m K}
    (hctrl : IsControllable A B) (r : ℕ) (hr1 : 1 ≤ r) (hrd : r ≤ d) :
    ∃ (v : Fin r → (Fin d → K)) (u : Fin r → (m → K)),
      LinearIndependent K v ∧
      v ⟨0, by omega⟩ = B *ᵥ u ⟨0, by omega⟩ ∧
      ∀ j : ℕ, (hj : j + 1 < r) →
        v ⟨j + 1, hj⟩ = A *ᵥ v ⟨j, by omega⟩ + B *ᵥ u ⟨j + 1, hj⟩ := by
  induction r, hr1 using Nat.le_induction with
  | base =>
    have hB : ∃ u₀ : m → K, B *ᵥ u₀ ≠ 0 := by
      by_contra hall
      push Not at hall
      have hbot : reachableSubmodule A B = ⊥ := by
        rw [reachableSubmodule_def, iSup_eq_bot]
        intro k
        rw [LinearMap.range_eq_bot]
        ext w
        simp [hall w]
      have hbot_top : (⊥ : Submodule K (Fin d → K)) = ⊤ := by
        rw [← hbot, ← isControllable_iff]
        exact hctrl
      have h1 : (1 : Fin d → K) ∈ (⊥ : Submodule K (Fin d → K)) :=
        hbot_top ▸ Submodule.mem_top
      rw [Submodule.mem_bot] at h1
      have h0 := congrFun h1 ⟨0, hrd⟩
      simp at h0
    obtain ⟨u₀, hu₀⟩ := hB
    have hli1 : LinearIndependent K (fun _ : Fin 1 ↦ B *ᵥ u₀) := by
      rw [Fintype.linearIndependent_iff]
      intro g hg
      rw [Fin.sum_univ_one] at hg
      intro i
      fin_cases i
      exact (smul_eq_zero.mp hg).resolve_right hu₀
    refine ⟨fun _ ↦ B *ᵥ u₀, fun _ ↦ u₀, hli1, rfl, fun j hj ↦ by omega⟩
  | succ r hr1 ih =>
    obtain ⟨v, u, hv_li, hv0, hv_step⟩ := ih (Nat.le_of_succ_le hrd)
    let V : Submodule K (Fin d → K) := Submodule.span K (Set.range v)
    have hV_ne_top : V ≠ ⊤ := by
      intro htop
      have hfin : Module.finrank K V = r := by
        rw [finrank_span_eq_card hv_li, Fintype.card_fin]
      have htop_fin : Module.finrank K V = d := by
        rw [htop, finrank_top, Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
      omega
    have hstep_choice : ∃ u_next : m → K,
        A *ᵥ v ⟨r - 1, by omega⟩ + B *ᵥ u_next ∉ V := by
      by_cases hAv : A *ᵥ v ⟨r - 1, by omega⟩ ∈ V
      · have hBu : ∃ w : m → K, B *ᵥ w ∉ V := by
          by_contra hall
          push Not at hall
          have hA_inv : ∀ i : Fin r, A *ᵥ v i ∈ V := by
            intro i
            by_cases hi : i.1 + 1 < r
            · have heq : A *ᵥ v i = v ⟨i.1 + 1, hi⟩ - B *ᵥ u ⟨i.1 + 1, hi⟩ := by
                have hs := hv_step i.1 hi
                have hi' : (⟨i.1, by omega⟩ : Fin r) = i := Fin.ext rfl
                rw [hi'] at hs
                exact eq_sub_of_add_eq hs.symm
              rw [heq]
              exact V.sub_mem (Submodule.subset_span ⟨⟨i.1 + 1, hi⟩, rfl⟩) (hall _)
            · have hnot : ¬ (i.1 + 1 < r) := hi
              have hi_lt : i.1 < r := i.2
              have hi_eq : i = ⟨r - 1, by omega⟩ := by
                ext
                simp only
                omega
              rwa [hi_eq]
          have hmap : Submodule.map A.mulVecLin V ≤ V := by
            rw [Submodule.map_le_iff_le_comap, Submodule.span_le]
            rintro _ ⟨i, rfl⟩
            exact hA_inv i
          have hreach : reachableSubmodule A B ≤ V := by
            rw [reachableSubmodule_def]
            refine iSup_le fun k ↦ ?_
            rintro _ ⟨w, rfl⟩
            induction k with
            | zero => simpa using hall w
            | succ k ihk =>
              change (A ^ (k + 1) * B) *ᵥ w ∈ V
              rw [pow_succ', Matrix.mul_assoc, ← mulVec_mulVec]
              exact hmap ⟨_, ihk, rfl⟩
          rw [isControllable_iff] at hctrl
          exact hV_ne_top (top_le_iff.mp (hctrl ▸ hreach))
        obtain ⟨w, hw⟩ := hBu
        refine ⟨w, fun hmem ↦ hw ?_⟩
        have hsub := V.sub_mem hmem hAv
        rwa [add_sub_cancel_left] at hsub
      · refine ⟨0, ?_⟩
        simpa using hAv
    obtain ⟨u_next, hu_next⟩ := hstep_choice
    refine ⟨Fin.snoc v (A *ᵥ v ⟨r - 1, by omega⟩ + B *ᵥ u_next), Fin.snoc u u_next,
      linearIndependent_fin_snoc hv_li hu_next, ?_, ?_⟩
    · have h0 : (⟨0, by omega⟩ : Fin (r + 1)) = (⟨0, by omega⟩ : Fin r).castSucc := rfl
      rw [h0, Fin.snoc_castSucc, Fin.snoc_castSucc, hv0]
    · intro j hj
      by_cases hjr : j + 1 < r
      · have hj1 : (⟨j + 1, hj⟩ : Fin (r + 1)) = (⟨j + 1, hjr⟩ : Fin r).castSucc := rfl
        have hj0 : (⟨j, by omega⟩ : Fin (r + 1)) = (⟨j, by omega⟩ : Fin r).castSucc := rfl
        rw [hj1, hj0, Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc, hv_step j hjr]
      · have hj_eq : j = r - 1 := by omega
        subst hj_eq
        have hlast : (⟨r - 1 + 1, hj⟩ : Fin (r + 1)) = Fin.last r := by
          ext
          simp only [Fin.val_last]
          omega
        have hprev : (⟨r - 1, by omega⟩ : Fin (r + 1)) = (⟨r - 1, by omega⟩ : Fin r).castSucc :=
          rfl
        rw [hlast, hprev, Fin.snoc_last, Fin.snoc_last, Fin.snoc_castSucc]

/-- **Heymann's Lemma (cyclic vector reduction)**: over any field `K`, if `(A, B)` is
controllable on `Fin d`, then there exist a state-feedback matrix `F : Matrix m (Fin d) K` and
an input vector `u₀ : m → K` such that the single-input pair `(A + B * F, B *ᵥ u₀)` is
controllable. -/
theorem exists_cyclic_feedback_of_isControllable {K : Type*} [Field K] {d : ℕ} {m : Type*}
    [Fintype m] {A : Matrix (Fin d) (Fin d) K} {B : Matrix (Fin d) m K}
    (hctrl : IsControllable A B) :
    ∃ (F : Matrix m (Fin d) K) (u₀ : m → K),
      IsControllable (A + B * F) (replicateCol (Fin 1) (B *ᵥ u₀)) := by
  cases d with
  | zero =>
    refine ⟨0, 0, ?_⟩
    rw [isControllable_iff, Submodule.eq_top_iff']
    intro x
    have hx : x = 0 := Subsingleton.elim x 0
    rw [hx]
    exact Submodule.zero_mem _
  | succ d' =>
    obtain ⟨v, u, hv_li, hv0, hv_step⟩ :=
      exists_cyclic_chain hctrl (d' + 1) (by omega) le_rfl
    let bBasis : Module.Basis (Fin (d' + 1)) K (Fin (d' + 1) → K) :=
      basisOfLinearIndependentOfCardEqFinrank hv_li
        (by simp [Module.finrank_fintype_fun_eq_card])
    have hb_apply : ∀ i : Fin (d' + 1), bBasis i = v i := fun i ↦ by
      simp [bBasis, coe_basisOfLinearIndependentOfCardEqFinrank]
    let L : (Fin (d' + 1) → K) →ₗ[K] (m → K) :=
      bBasis.constr K fun i : Fin (d' + 1) ↦
        if h : i.1 + 1 < d' + 1 then u ⟨i.1 + 1, h⟩ else 0
    let F : Matrix m (Fin (d' + 1)) K := LinearMap.toMatrix' L
    have hF_mulVec : ∀ x : Fin (d' + 1) → K, F *ᵥ x = L x := fun x ↦ by
      simp [F, LinearMap.toMatrix'_mulVec]
    have hpow : ∀ k : ℕ, (hk : k < d' + 1) →
        ((A + B * F) ^ k) *ᵥ (B *ᵥ u ⟨0, by omega⟩) = v ⟨k, hk⟩ := by
      intro k
      induction k with
      | zero =>
        intro hk
        rw [pow_zero, one_mulVec]
        exact hv0.symm
      | succ k ih =>
        intro hk
        rw [pow_succ', ← mulVec_mulVec, ih (Nat.lt_of_succ_lt hk), add_mulVec, ← mulVec_mulVec,
          hF_mulVec, ← hb_apply ⟨k, Nat.lt_of_succ_lt hk⟩]
        simp only [L, Module.Basis.constr_basis, hk, ↓reduceDIte]
        rw [hb_apply, ← hv_step k hk]
    refine ⟨F, u ⟨0, by omega⟩, ?_⟩
    rw [isControllable_iff, Submodule.eq_top_iff']
    intro x
    have hx_repr : x = ∑ i : Fin (d' + 1), bBasis.repr x i • v i := by
      conv_lhs => rw [← bBasis.sum_repr x]
      simp [hb_apply]
    rw [hx_repr]
    refine Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ ?_
    rw [← hpow i.1 i.2]
    have hcol :
        (((A + B * F) ^ i.1) * replicateCol (Fin 1) (B *ᵥ u ⟨0, by omega⟩)) *ᵥ
            Pi.single (0 : Fin 1) 1 =
          ((A + B * F) ^ i.1) *ᵥ (B *ᵥ u ⟨0, by omega⟩) := by
      rw [← mulVec_mulVec]
      congr 1
      ext r
      simp [Matrix.mulVec, dotProduct]
    rw [← hcol]
    exact pow_mul_mulVec_mem_reachableSubmodule (A + B * F) _ i.1 (Pi.single 0 1)

/-- **Pole Placement Theorem (arbitrary monic characteristic polynomial)**: if `(A, B)` is
controllable on `Fin d` over `ℝ`, then for any monic polynomial `p : ℝ[X]` of degree `d`, there
exists a state-feedback gain `K : Matrix m (Fin d) ℝ` such that `(A - B * K).charpoly = p`. -/
theorem exists_feedback_charpoly_eq {d : ℕ} {m : Type*} [Fintype m]
    {A : Matrix (Fin d) (Fin d) ℝ} {B : Matrix (Fin d) m ℝ}
    (hctrl : IsControllable A B) {p : Polynomial ℝ}
    (hmonic : p.Monic) (hdeg : p.natDegree = d) :
    ∃ K : Matrix m (Fin d) ℝ, (A - B * K).charpoly = p := by
  obtain ⟨F, u₀, hcyc⟩ := exists_cyclic_feedback_of_isControllable hctrl
  obtain ⟨k, hk⟩ := exists_singleInput_feedback_charpoly_eq hcyc hmonic hdeg
  let K₁ : Matrix m (Fin d) ℝ := Matrix.of fun r j ↦ u₀ r * k j
  refine ⟨K₁ - F, ?_⟩
  have hBK₁ : B * K₁ = replicateCol (Fin 1) (B *ᵥ u₀) * replicateRow (Fin 1) k := by
    ext i j
    simp [K₁, Matrix.mul_apply, Matrix.mulVec, dotProduct, Finset.sum_mul, mul_assoc]
  have hcl : A - B * (K₁ - F) =
      (A + B * F) - replicateCol (Fin 1) (B *ᵥ u₀) * replicateRow (Fin 1) k := by
    rw [Matrix.mul_sub, ← hBK₁]
    abel
  rw [hcl, hk]

/-- **Pole Placement Theorem (arbitrary real closed-loop eigenvalues)**: if `(A, B)` is
controllable on `Fin d` over `ℝ`, then for any tuple `μ : Fin d → ℝ` of desired closed-loop
poles, there exists `K : Matrix m (Fin d) ℝ` with
`(A - B * K).charpoly = ∏ i : Fin d, (X - C (μ i))`. -/
theorem exists_feedback_real_poles {d : ℕ} {m : Type*} [Fintype m]
    {A : Matrix (Fin d) (Fin d) ℝ} {B : Matrix (Fin d) m ℝ}
    (hctrl : IsControllable A B) (μ : Fin d → ℝ) :
    ∃ K : Matrix m (Fin d) ℝ,
      (A - B * K).charpoly = ∏ i : Fin d, (Polynomial.X - Polynomial.C (μ i)) := by
  refine exists_feedback_charpoly_eq hctrl ?_ ?_
  · exact Polynomial.monic_prod_of_monic _ _ fun i _ ↦ Polynomial.monic_X_sub_C (μ i)
  · rw [Polynomial.natDegree_prod_of_monic _ _ fun i _ ↦ Polynomial.monic_X_sub_C (μ i)]
    simp

private lemma isControllable_reindex_of_isControllable {n n' m : Type*} [Fintype n] [DecidableEq n]
    [Fintype n'] [DecidableEq n'] [Fintype m] (e : n ≃ n')
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} (hctrl : IsControllable A B) :
    IsControllable (Matrix.reindex e e A) (Matrix.reindex e (Equiv.refl m) B) := by
  rw [isControllable_iff, reachableSubmodule_def, Submodule.eq_top_iff'] at hctrl ⊢
  intro y
  let A' := Matrix.reindex e e A
  let B' := Matrix.reindex e (Equiv.refl m) B
  let R' : Submodule ℝ (n' → ℝ) := ⨆ k : ℕ, LinearMap.range ((A' ^ k * B').mulVecLin)
  let Φ : (n → ℝ) ≃ₗ[ℝ] (n' → ℝ) := LinearEquiv.funCongrLeft ℝ ℝ e.symm
  have hmem : y ∘ e ∈ ⨆ k : ℕ, LinearMap.range ((A ^ k * B).mulVecLin) := hctrl (y ∘ e)
  rw [Submodule.mem_iSup] at hmem
  have hΦy : Φ (y ∘ e) ∈ R' := by
    refine hmem (R'.comap Φ.toLinearMap) fun k ↦ ?_
    rintro _ ⟨w, rfl⟩
    rw [Submodule.mem_comap, LinearEquiv.coe_coe]
    refine Submodule.mem_iSup_of_mem k ⟨w, ?_⟩
    have hpow : A' ^ k = Matrix.reindex e e (A ^ k) := by
      induction k with
      | zero =>
        ext a b
        simp [A', Matrix.one_apply]
      | succ k ih =>
        rw [pow_succ, ih, pow_succ]
        ext a b
        simp only [A', Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.mul_apply]
        exact Equiv.sum_comp e.symm fun x ↦ (A ^ k) (e.symm a) x * A x (e.symm b)
    ext i
    rw [Matrix.mulVecLin_apply, hpow]
    simp only [Φ, LinearEquiv.funCongrLeft_apply, B',
      Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.refl_symm, Equiv.coe_refl, id_eq,
      Matrix.mulVec, dotProduct, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun j _ ↦ congrArg (· * w j) ?_
    exact Equiv.sum_comp e.symm fun x ↦ (A ^ k) (e.symm i) x * B x j
  have hΦeq : Φ (y ∘ e) = y := by
    ext i
    simp [Φ]
  rwa [hΦeq] at hΦy

/-- **Controllability implies continuous-time Hurwitz stabilizability**: every controllable real
pair `(A, B)` is Hurwitz stabilizable via state feedback. -/
theorem IsControllable.isHurwitzStabilizable {n m : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] {A : Matrix n n ℝ} {B : Matrix n m ℝ}
    (hctrl : IsControllable A B) : A.IsHurwitzStabilizable B := by
  let e : n ≃ Fin (Fintype.card n) := Fintype.equivFin n
  have hctrl' :
      IsControllable (Matrix.reindex e e A) (Matrix.reindex e (Equiv.refl m) B) :=
    isControllable_reindex_of_isControllable e hctrl
  obtain ⟨K', hK'⟩ := exists_feedback_real_poles hctrl' (fun _ ↦ (-1 : ℝ))
  let K : Matrix m n ℝ := Matrix.reindex (Equiv.refl m) e.symm K'
  rw [isHurwitzStabilizable_iff]
  refine ⟨K, ?_⟩
  have hconj :
      Matrix.reindex e e (A - B * K) =
        Matrix.reindex e e A - Matrix.reindex e (Equiv.refl m) B * K' := by
    ext i j
    simp [K, Matrix.mul_apply]
  have hchar :
      (A - B * K).charpoly =
        ∏ _ : Fin (Fintype.card n), (Polynomial.X - Polynomial.C (-1 : ℝ)) := by
    rw [← Matrix.charpoly_reindex e (A - B * K), hconj, hK']
  rw [isHurwitzStable_iff]
  intro z hz
  rw [hchar, map_prod] at hz
  simp only [map_neg, map_one, sub_neg_eq_add, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin] at hz
  have hz1 : (aeval z) (Polynomial.X + 1) = 0 := eq_zero_of_pow_eq_zero hz
  simp only [map_add, aeval_X, map_one] at hz1
  have hz_eq : z = -1 := eq_neg_of_add_eq_zero_left hz1
  rw [hz_eq]
  norm_num

/-- **Dual Observer Pole Placement Theorem (arbitrary monic characteristic polynomial)**: if
`(A, C)` is observable on `Fin d` over `ℝ`, then for any monic polynomial `p : ℝ[X]` of degree
`d`, there exists an output-injection gain `L : Matrix (Fin d) q ℝ` such that
`(A - L * C).charpoly = p`. -/
theorem exists_observer_charpoly_eq {d : ℕ} {q : Type*} [Fintype q]
    {A : Matrix (Fin d) (Fin d) ℝ} {C : Matrix q (Fin d) ℝ}
    (hobs : IsObservable A C) {p : Polynomial ℝ}
    (hmonic : p.Monic) (hdeg : p.natDegree = d) :
    ∃ L : Matrix (Fin d) q ℝ, (A - L * C).charpoly = p := by
  have hctrl : IsControllable Aᵀ Cᵀ := isObservable_iff_isControllable_transpose_field.mp hobs
  obtain ⟨K, hK⟩ := exists_feedback_charpoly_eq hctrl hmonic hdeg
  refine ⟨Kᵀ, ?_⟩
  rw [← Matrix.charpoly_transpose, Matrix.transpose_sub, Matrix.transpose_mul,
    Matrix.transpose_transpose, hK]

/-- **Dual Observer Pole Placement Theorem (arbitrary real closed-loop eigenvalues)**: if
`(A, C)` is observable on `Fin d` over `ℝ`, then for any tuple `μ : Fin d → ℝ` of desired
observer error eigenvalues, there exists `L : Matrix (Fin d) q ℝ` with
`(A - L * C).charpoly = ∏ i : Fin d, (X - C (μ i))`. -/
theorem exists_observer_real_poles {d : ℕ} {q : Type*} [Fintype q]
    {A : Matrix (Fin d) (Fin d) ℝ} {C : Matrix q (Fin d) ℝ}
    (hobs : IsObservable A C) (μ : Fin d → ℝ) :
    ∃ L : Matrix (Fin d) q ℝ,
      (A - L * C).charpoly = ∏ i : Fin d, (Polynomial.X - Polynomial.C (μ i)) := by
  refine exists_observer_charpoly_eq hobs ?_ ?_
  · exact Polynomial.monic_prod_of_monic _ _ fun i _ ↦ Polynomial.monic_X_sub_C (μ i)
  · rw [Polynomial.natDegree_prod_of_monic _ _ fun i _ ↦ Polynomial.monic_X_sub_C (μ i)]
    simp

/-- **Observability implies continuous-time Hurwitz detectability**: every observable real pair
`(A, C)` is Hurwitz detectable via output injection. -/
theorem IsObservable.isHurwitzDetectable {n q : Type*} [Fintype n] [DecidableEq n]
    [Fintype q] {A : Matrix n n ℝ} {C : Matrix q n ℝ}
    (hobs : IsObservable A C) : A.IsHurwitzDetectable C := by
  rw [isHurwitzDetectable_iff]
  exact (isObservable_iff_isControllable_transpose_field.mp hobs).isHurwitzStabilizable

end PolePlacement

/-! ### 5. Non-Vacuity and Sharpness Witnesses -/

section PolePlacementWitnesses

/-- **2D Double-Integrator Pole Placement Witness**: for `A = !![0, 1; 0, 0]` and `B = !![0; 1]`,
the pair `(A, B)` is controllable and Hurwitz stabilizable, and feedback gain `K = !![1, 2]`
places both closed-loop poles at `-1` with characteristic polynomial `(X + 1) ^ 2`. -/
theorem exists_doubleIntegrator_polePlacement_witness :
    let A : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 0, 0]
    let B : Matrix (Fin 2) (Fin 1) ℝ := !![0; 1]
    IsControllable A B ∧
      A.IsHurwitzStabilizable B ∧
      ∃ K : Matrix (Fin 1) (Fin 2) ℝ,
        (A - B * K).charpoly = (Polynomial.X + 1) ^ 2 ∧ (A - B * K).IsHurwitzStable := by
  intro A B
  have hctrl : IsControllable A B := by
    rw [isControllable_real_iff_pbh]
    intro lam v hv hAv hBv
    have hv1 : v 1 = 0 := by
      have h0 := congrFun hBv 0
      simpa [B, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using h0
    have hv0 : v 0 = 0 := by
      have h1 := congrFun hAv 1
      simpa [A, hv1, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using h1
    apply hv
    ext i
    fin_cases i
    · exact hv0
    · exact hv1
  let K : Matrix (Fin 1) (Fin 2) ℝ := !![1, 2]
  have hcl : A - B * K = !![(0 : ℝ), 1; -1, -2] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [A, B, K]
  have hchar : (A - B * K).charpoly = (Polynomial.X + 1) ^ 2 := by
    rw [hcl, Matrix.charpoly_fin_two]
    have htr : (!![(0 : ℝ), 1; -1, -2]).trace = -2 := by
      simp [Matrix.trace, Fin.sum_univ_two]
    have hdet : (!![(0 : ℝ), 1; -1, -2]).det = 1 := by
      simp [Matrix.det_fin_two]
    rw [htr, hdet]
    simp only [map_neg, map_ofNat, map_one]
    ring
  have hhurw : (A - B * K).IsHurwitzStable := by
    rw [hcl, isHurwitzStable_fin_two_iff]
    constructor
    · simp [Matrix.trace, Fin.sum_univ_two]
    · simp [Matrix.det_fin_two]
  exact ⟨hctrl, hctrl.isHurwitzStabilizable, K, hchar, hhurw⟩

/-- **Uncontrollable Non-Stabilizable Sharpness Witness**: for `A = 1` and `B = 0` on `Fin 2`,
`(A, B)` is neither controllable nor Hurwitz stabilizable. -/
theorem exists_uncontrollable_not_isHurwitzStabilizable_witness :
    let A : Matrix (Fin 2) (Fin 2) ℝ := 1
    let B : Matrix (Fin 2) (Fin 1) ℝ := 0
    ¬ IsControllable A B ∧ ¬ A.IsHurwitzStabilizable B := by
  intro A B
  refine ⟨?_, not_isHurwitzStabilizable_one_zero_fin_two⟩
  rw [isControllable_iff]
  have hbot : reachableSubmodule A B = ⊥ := by
    rw [reachableSubmodule_def, iSup_eq_bot]
    intro k
    simp [B]
  intro htop
  have hbot_top : (⊥ : Submodule ℝ (Fin 2 → ℝ)) = ⊤ := hbot.symm.trans htop
  have h1 : (1 : Fin 2 → ℝ) ∈ (⊥ : Submodule ℝ (Fin 2 → ℝ)) :=
    hbot_top ▸ Submodule.mem_top
  rw [Submodule.mem_bot] at h1
  have h0 := congrFun h1 0
  simp at h0

end PolePlacementWitnesses

end Matrix
