module

public import PaperLib.NumericalAnalysis.NeuralNetwork.WideNTKBounds

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Directional Derivatives and Gradient/Hessian Bounds for Wide Neural Tangent Kernels

Under standard Lean axioms, this internal support module proves:
1. Exact 1D directional first and second derivatives along `t ↦ θ + t • w`
   (`hasDerivAt_ntkHidden_line`, `secondDeriv_ntkEval_line_eq`).
2. Telescoping first- and second-derivative formulas (`ntkEvalD1_eq_sum`, `ntkEvalD2_eq_sum`),
   gradient norm bounds (`norm_ntkGrad_le_of_ball`), and unit-direction Hessian bounds
   (`abs_ntkEvalD2_le_balanced`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix Real Set
open scoped BigOperators NNReal RealInnerProductSpace

namespace NeuralNetwork

section InternalBounds

private lemma hessian_setup_nonneg {ρ : ℝ → ℝ} {L : ℕ} {d : Fin (L + 1) → ℕ} (hL : 0 < L)
    (hd : ∀ l, 0 < d l) {κ B₀ B₁ Bₓ Λ₀ R : ℝ} (hκ : 1 ≤ κ)
    (hB₀ : |ρ 0| ≤ B₀) (hB₁ : ∀ z, |deriv ρ z| ≤ B₁)
    {θ₀ : NTKParamSpace d}
    (hΛ : ∀ l : Fin L,
      ‖(θ₀ l).weight.toEuclideanLin.toContinuousLinearMap‖ ≤
        Λ₀ * Real.sqrt (max (d l.castSucc) (d l.succ)) ∧
      ‖(θ₀ l).bias‖ ≤ Λ₀ * Real.sqrt (max (d l.castSucc) (d l.succ)))
    (hR : 0 ≤ R) {x : EuclideanSpace ℝ (Fin (d 0))} (hx : ‖x‖ ≤ Bₓ) :
    0 ≤ κ ∧ 0 ≤ B₀ ∧ 0 ≤ B₁ ∧ 0 ≤ Bₓ ∧ 0 ≤ Λ₀ ∧ 0 ≤ Λ₀ + R := by
  refine ⟨zero_le_one.trans hκ, (abs_nonneg _).trans hB₀, (abs_nonneg _).trans (hB₁ 0),
    (norm_nonneg _).trans hx, ?_, ?_⟩
  · let l0 : Fin L := ⟨0, hL⟩
    have hsq_pos : 0 < Real.sqrt (max (d l0.castSucc : ℝ) (d l0.succ)) :=
      Real.sqrt_pos.mpr (lt_of_lt_of_le (by exact_mod_cast hd l0.castSucc) (le_max_left _ _))
    exact nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (hΛ l0).1) hsq_pos
  · let l0 : Fin L := ⟨0, hL⟩
    have hsq_pos : 0 < Real.sqrt (max (d l0.castSucc : ℝ) (d l0.succ)) :=
      Real.sqrt_pos.mpr (lt_of_lt_of_le (by exact_mod_cast hd l0.castSucc) (le_max_left _ _))
    have hΛ₀ : 0 ≤ Λ₀ := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (hΛ l0).1) hsq_pos
    exact add_nonneg hΛ₀ hR

/-! #### Directional 1st and 2nd derivatives along parameter lines -/

/-- Directional first derivative of the NTK pre-activation `z = m⁻¹/² (W h + b)` along
`θ + t • w`. -/
noncomputable def ntkPreActD1 {m n : ℕ} (θ w : NTKLayer m n)
    (h dh : EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin n) :=
  ((m : ℝ)⁻¹).sqrt •
    (w.weight.toEuclideanLin.toContinuousLinearMap h + w.bias +
      θ.weight.toEuclideanLin.toContinuousLinearMap dh)

/-- Directional second derivative of the NTK pre-activation `z = m⁻¹/² (W h + b)` along
`θ + t • w`. -/
noncomputable def ntkPreActD2 {m n : ℕ} (θ w : NTKLayer m n)
    (dh ddh : EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin n) :=
  ((m : ℝ)⁻¹).sqrt •
    ((2 : ℝ) • w.weight.toEuclideanLin.toContinuousLinearMap dh +
      θ.weight.toEuclideanLin.toContinuousLinearMap ddh)

lemma ntkPreActD1_apply {m n : ℕ} (θ w : NTKLayer m n)
    (h dh : EuclideanSpace ℝ (Fin m)) (r : Fin n) :
    ntkPreActD1 θ w h dh r =
      ((m : ℝ)⁻¹).sqrt *
        ((∑ j : Fin m, w.weight r j * h j) + w.bias r +
          ∑ j : Fin m, θ.weight r j * dh j) := by
  simp only [ntkPreActD1, PiLp.smul_apply, PiLp.add_apply, LinearMap.coe_toContinuousLinearMap',
    Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, smul_eq_mul]

lemma ntkPreActD2_apply {m n : ℕ} (θ w : NTKLayer m n)
    (dh ddh : EuclideanSpace ℝ (Fin m)) (r : Fin n) :
    ntkPreActD2 θ w dh ddh r =
      ((m : ℝ)⁻¹).sqrt *
        (2 * (∑ j : Fin m, w.weight r j * dh j) +
          ∑ j : Fin m, θ.weight r j * ddh j) := by
  simp only [ntkPreActD2, PiLp.smul_apply, PiLp.add_apply, LinearMap.coe_toContinuousLinearMap',
    Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, smul_eq_mul]

/-- Paired directional first and second derivatives `(∂_t h^{(l)}, ∂_t^2 h^{(l)})` of hidden
activations along `t ↦ θ + t • w` evaluated at `t = 0`. -/
noncomputable def ntkHiddenDerivPair (ρ : ℝ → ℝ) {L : ℕ} (d : Fin (L + 1) → ℕ)
    (θ w : NTKParamSpace d) (x : EuclideanSpace ℝ (Fin (d 0)))
    (l : Fin (L + 1)) :
    EuclideanSpace ℝ (Fin (d l)) × EuclideanSpace ℝ (Fin (d l)) :=
  Fin.induction (0, 0)
    (fun (i : Fin L) (prev : EuclideanSpace ℝ (Fin (d i.castSucc)) ×
        EuclideanSpace ℝ (Fin (d i.castSucc))) ↦
      let h := ntkHidden ρ d θ x i.castSucc
      let z := ntkPreAct (θ i) h
      let dz := ntkPreActD1 (θ i) (w i) h prev.1
      let ddz := ntkPreActD2 (θ i) (w i) prev.1 prev.2
      if i.val + 1 < L then
        (WithLp.toLp 2 fun r ↦ deriv ρ (z r) * dz r,
         WithLp.toLp 2 fun r ↦
           deriv (deriv ρ) (z r) * dz r * dz r + deriv ρ (z r) * ddz r)
      else (dz, ddz))
    l

private lemma ntkHiddenDerivPair_succ (ρ : ℝ → ℝ) {L : ℕ} (d : Fin (L + 1) → ℕ)
    (θ w : NTKParamSpace d) (x : EuclideanSpace ℝ (Fin (d 0))) (i : Fin L) :
    ntkHiddenDerivPair ρ d θ w x i.succ =
      let h := ntkHidden ρ d θ x i.castSucc
      let z := ntkPreAct (θ i) h
      let prev := ntkHiddenDerivPair ρ d θ w x i.castSucc
      let dz := ntkPreActD1 (θ i) (w i) h prev.1
      let ddz := ntkPreActD2 (θ i) (w i) prev.1 prev.2
      if i.val + 1 < L then
        (WithLp.toLp 2 fun r ↦ deriv ρ (z r) * dz r,
         WithLp.toLp 2 fun r ↦
           deriv (deriv ρ) (z r) * dz r * dz r + deriv ρ (z r) * ddz r)
      else (dz, ddz) :=
  Fin.induction_succ (motive := fun l : Fin (L + 1) ↦
    EuclideanSpace ℝ (Fin (d l)) × EuclideanSpace ℝ (Fin (d l))) (0, 0) _ i

/-- Directional first derivative of the hidden activation `ntkHidden ρ d (θ + t • w) x l` at
`t = 0`. -/
noncomputable def ntkHiddenD1 (ρ : ℝ → ℝ) {L : ℕ} (d : Fin (L + 1) → ℕ)
    (θ w : NTKParamSpace d) (x : EuclideanSpace ℝ (Fin (d 0)))
    (l : Fin (L + 1)) : EuclideanSpace ℝ (Fin (d l)) :=
  (ntkHiddenDerivPair ρ d θ w x l).1

/-- Directional second derivative of the hidden activation `ntkHidden ρ d (θ + t • w) x l` at
`t = 0`. -/
noncomputable def ntkHiddenD2 (ρ : ℝ → ℝ) {L : ℕ} (d : Fin (L + 1) → ℕ)
    (θ w : NTKParamSpace d) (x : EuclideanSpace ℝ (Fin (d 0)))
    (l : Fin (L + 1)) : EuclideanSpace ℝ (Fin (d l)) :=
  (ntkHiddenDerivPair ρ d θ w x l).2

@[simp]
lemma ntkHiddenD1_zero (ρ : ℝ → ℝ) {L : ℕ} (d : Fin (L + 1) → ℕ)
    (θ w : NTKParamSpace d) (x : EuclideanSpace ℝ (Fin (d 0))) :
    ntkHiddenD1 ρ d θ w x 0 = 0 := rfl

@[simp]
lemma ntkHiddenD2_zero (ρ : ℝ → ℝ) {L : ℕ} (d : Fin (L + 1) → ℕ)
    (θ w : NTKParamSpace d) (x : EuclideanSpace ℝ (Fin (d 0))) :
    ntkHiddenD2 ρ d θ w x 0 = 0 := rfl

lemma ntkHiddenD1_succ (ρ : ℝ → ℝ) {L : ℕ} (d : Fin (L + 1) → ℕ)
    (θ w : NTKParamSpace d) (x : EuclideanSpace ℝ (Fin (d 0))) (i : Fin L) :
    ntkHiddenD1 ρ d θ w x i.succ =
      if i.val + 1 < L then
        WithLp.toLp 2 fun r ↦
          deriv ρ (ntkPreAct (θ i) (ntkHidden ρ d θ x i.castSucc) r) *
            ntkPreActD1 (θ i) (w i) (ntkHidden ρ d θ x i.castSucc)
              (ntkHiddenD1 ρ d θ w x i.castSucc) r
      else
        ntkPreActD1 (θ i) (w i) (ntkHidden ρ d θ x i.castSucc)
          (ntkHiddenD1 ρ d θ w x i.castSucc) := by
  dsimp [ntkHiddenD1]
  rw [ntkHiddenDerivPair_succ]
  split_ifs <;> rfl

lemma ntkHiddenD2_succ (ρ : ℝ → ℝ) {L : ℕ} (d : Fin (L + 1) → ℕ)
    (θ w : NTKParamSpace d) (x : EuclideanSpace ℝ (Fin (d 0))) (i : Fin L) :
    ntkHiddenD2 ρ d θ w x i.succ =
      if i.val + 1 < L then
        WithLp.toLp 2 fun r ↦
          deriv (deriv ρ) (ntkPreAct (θ i) (ntkHidden ρ d θ x i.castSucc) r) *
            ntkPreActD1 (θ i) (w i) (ntkHidden ρ d θ x i.castSucc)
              (ntkHiddenD1 ρ d θ w x i.castSucc) r *
            ntkPreActD1 (θ i) (w i) (ntkHidden ρ d θ x i.castSucc)
              (ntkHiddenD1 ρ d θ w x i.castSucc) r +
          deriv ρ (ntkPreAct (θ i) (ntkHidden ρ d θ x i.castSucc) r) *
            ntkPreActD2 (θ i) (w i) (ntkHiddenD1 ρ d θ w x i.castSucc)
              (ntkHiddenD2 ρ d θ w x i.castSucc) r
      else
        ntkPreActD2 (θ i) (w i) (ntkHiddenD1 ρ d θ w x i.castSucc)
          (ntkHiddenD2 ρ d θ w x i.castSucc) := by
  dsimp [ntkHiddenD2, ntkHiddenD1]
  rw [ntkHiddenDerivPair_succ]
  split_ifs <;> rfl

lemma hasDerivAt_ntkHidden_line {ρ : ℝ → ℝ} (hρ : ContDiff ℝ 2 ρ)
    {L : ℕ} (d : Fin (L + 1) → ℕ) (θ w : NTKParamSpace d)
    (x : EuclideanSpace ℝ (Fin (d 0))) (l : Fin (L + 1)) (t : ℝ) (r : Fin (d l)) :
    HasDerivAt (fun s : ℝ ↦ ntkHidden ρ d (θ + s • w) x l r)
      (ntkHiddenD1 ρ d (θ + t • w) w x l r) t ∧
    HasDerivAt (fun s : ℝ ↦ ntkHiddenD1 ρ d (θ + s • w) w x l r)
      (ntkHiddenD2 ρ d (θ + t • w) w x l r) t := by
  have hdiff1 : Differentiable ℝ ρ := hρ.differentiable (by decide)
  have hdiff2 : Differentiable ℝ (deriv ρ) := hρ.differentiable_deriv_two
  induction l using Fin.induction generalizing t with
  | zero =>
    simp only [ntkHidden_zero, ntkHiddenD1_zero, ntkHiddenD2_zero, PiLp.zero_apply]
    exact ⟨hasDerivAt_const t (x r), hasDerivAt_const t 0⟩
  | @succ i ih =>
    let z : ℝ → Fin (d i.succ) → ℝ := fun s q ↦
      ntkPreAct ((θ + s • w) i) (ntkHidden ρ d (θ + s • w) x i.castSucc) q
    let dz : ℝ → Fin (d i.succ) → ℝ := fun s q ↦
      ntkPreActD1 ((θ + s • w) i) (w i) (ntkHidden ρ d (θ + s • w) x i.castSucc)
        (ntkHiddenD1 ρ d (θ + s • w) w x i.castSucc) q
    let ddz : ℝ → Fin (d i.succ) → ℝ := fun s q ↦
      ntkPreActD2 ((θ + s • w) i) (w i) (ntkHiddenD1 ρ d (θ + s • w) w x i.castSucc)
        (ntkHiddenD2 ρ d (θ + s • w) w x i.castSucc) q
    have hz_deriv : ∀ q, HasDerivAt (fun s ↦ z s q) (dz t q) t := by
      intro q
      have hz_eq : (fun s ↦ z s q) = fun s ↦ ((d i.castSucc : ℝ)⁻¹).sqrt *
          ((∑ j : Fin (d i.castSucc),
              ((θ i).weight q j + s * (w i).weight q j) *
                ntkHidden ρ d (θ + s • w) x i.castSucc j) +
            ((θ i).bias q + s * (w i).bias q)) := by
        ext s
        simp [z, ntkPreAct_apply]
      rw [hz_eq]
      have hterm : ∀ j : Fin (d i.castSucc),
          HasDerivAt (fun s ↦ ((θ i).weight q j + s * (w i).weight q j) *
              ntkHidden ρ d (θ + s • w) x i.castSucc j)
            ((w i).weight q j * ntkHidden ρ d (θ + t • w) x i.castSucc j +
              ((θ i).weight q j + t * (w i).weight q j) *
                ntkHiddenD1 ρ d (θ + t • w) w x i.castSucc j) t := by
        intro j
        have hlin : HasDerivAt (fun s ↦ (θ i).weight q j + s * (w i).weight q j)
            ((w i).weight q j) t := by
          simpa using ((hasDerivAt_id t).mul_const ((w i).weight q j)).const_add
            ((θ i).weight q j)
        exact hlin.mul (ih t j).1
      have hsum := HasDerivAt.fun_sum (u := Finset.univ) fun j _ ↦ hterm j
      have hbias : HasDerivAt (fun s ↦ (θ i).bias q + s * (w i).bias q) ((w i).bias q) t := by
        simpa using ((hasDerivAt_id t).mul_const ((w i).bias q)).const_add ((θ i).bias q)
      have hfull := (hsum.add hbias).const_mul ((d i.castSucc : ℝ)⁻¹).sqrt
      refine hfull.congr_deriv ?_
      simp only [dz, ntkPreActD1_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        NTKLayer.weight_add, NTKLayer.weight_smul, Matrix.add_apply, Matrix.smul_apply,
        Finset.sum_add_distrib]
      ring
    have hdz_deriv : ∀ q, HasDerivAt (fun s ↦ dz s q) (ddz t q) t := by
      intro q
      have hdz_eq : (fun s ↦ dz s q) = fun s ↦ ((d i.castSucc : ℝ)⁻¹).sqrt *
          ((∑ j : Fin (d i.castSucc),
              (w i).weight q j * ntkHidden ρ d (θ + s • w) x i.castSucc j) +
            (w i).bias q +
            ∑ j : Fin (d i.castSucc),
              ((θ i).weight q j + s * (w i).weight q j) *
                ntkHiddenD1 ρ d (θ + s • w) w x i.castSucc j) := by
        ext s
        simp [dz, ntkPreActD1_apply]
      rw [hdz_eq]
      have ht1 : ∀ j : Fin (d i.castSucc),
          HasDerivAt (fun s ↦ (w i).weight q j * ntkHidden ρ d (θ + s • w) x i.castSucc j)
            ((w i).weight q j * ntkHiddenD1 ρ d (θ + t • w) w x i.castSucc j) t :=
        fun j ↦ (ih t j).1.const_mul ((w i).weight q j)
      have ht2 : ∀ j : Fin (d i.castSucc),
          HasDerivAt (fun s ↦ ((θ i).weight q j + s * (w i).weight q j) *
              ntkHiddenD1 ρ d (θ + s • w) w x i.castSucc j)
            ((w i).weight q j * ntkHiddenD1 ρ d (θ + t • w) w x i.castSucc j +
              ((θ i).weight q j + t * (w i).weight q j) *
                ntkHiddenD2 ρ d (θ + t • w) w x i.castSucc j) t := by
        intro j
        have hlin : HasDerivAt (fun s ↦ (θ i).weight q j + s * (w i).weight q j)
            ((w i).weight q j) t := by
          simpa using ((hasDerivAt_id t).mul_const ((w i).weight q j)).const_add
            ((θ i).weight q j)
        exact hlin.mul (ih t j).2
      have hsum1 := (HasDerivAt.fun_sum (u := Finset.univ) fun j _ ↦ ht1 j).add_const ((w i).bias q)
      have hsum2 := HasDerivAt.fun_sum (u := Finset.univ) fun j _ ↦ ht2 j
      have hfull := (hsum1.add hsum2).const_mul ((d i.castSucc : ℝ)⁻¹).sqrt
      refine hfull.congr_deriv ?_
      simp only [ddz, ntkPreActD2_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        NTKLayer.weight_add, NTKLayer.weight_smul, Matrix.add_apply, Matrix.smul_apply,
        Finset.sum_add_distrib]
      ring
    by_cases hi : i.val + 1 < L
    · have hf1 : (fun s : ℝ ↦ ntkHidden ρ d (θ + s • w) x i.succ r) =
          fun s ↦ ρ (z s r) := by
        ext s
        rw [ntkHidden_succ_of_lt _ _ _ _ i hi]
        rfl
      have hf2 : (fun s : ℝ ↦ ntkHiddenD1 ρ d (θ + s • w) w x i.succ r) =
          fun s ↦ deriv ρ (z s r) * dz s r := by
        ext s
        simp only [ntkHiddenD1_succ, hi, ↓reduceIte]
        rfl
      rw [hf1, hf2]
      simp only [ntkHiddenD1_succ, ntkHiddenD2_succ, hi, ↓reduceIte]
      refine ⟨?_, ?_⟩
      · exact (hdiff1.differentiableAt.hasDerivAt).comp t (hz_deriv r)
      · have hd_z : HasDerivAt (fun s ↦ deriv ρ (z s r))
            (deriv (deriv ρ) (z t r) * dz t r) t :=
          HasDerivAt.comp t (hdiff2.differentiableAt.hasDerivAt) (hz_deriv r)
        have hcomp := hd_z.mul (hdz_deriv r)
        convert hcomp using 1
    · have hieq : i.val + 1 = L := by omega
      have hf1 : (fun s : ℝ ↦ ntkHidden ρ d (θ + s • w) x i.succ r) = fun s ↦ z s r := by
        ext s
        rw [ntkHidden_succ_of_eq _ _ _ _ i hieq]
      have hf2 : (fun s : ℝ ↦ ntkHiddenD1 ρ d (θ + s • w) w x i.succ r) = fun s ↦ dz s r := by
        ext s
        simp only [ntkHiddenD1_succ, hi, ↓reduceIte]
        rfl
      rw [hf1, hf2]
      simp only [ntkHiddenD1_succ, ntkHiddenD2_succ, hi, ↓reduceIte]
      exact ⟨hz_deriv r, hdz_deriv r⟩

lemma secondDeriv_ntkEval_line_eq {ρ : ℝ → ℝ} (hρ : ContDiff ℝ 2 ρ)
    {L : ℕ} (_hL : 1 ≤ L) {d : Fin (L + 1) → ℕ} (hd_out : d (Fin.last L) = 1)
    (θ w : NTKParamSpace d) (x : EuclideanSpace ℝ (Fin (d 0))) :
    deriv (deriv (fun s : ℝ ↦ ntkEval ρ d (θ + s • w) x)) 0 =
      ntkHiddenD2 ρ d θ w x (Fin.last L) ⟨0, by omega⟩ := by
  have h1 : ∀ s : ℝ, HasDerivAt (fun t : ℝ ↦ ntkEval ρ d (θ + t • w) x)
      (ntkHiddenD1 ρ d (θ + s • w) w x (Fin.last L) ⟨0, by omega⟩) s := by
    intro s
    have hev : (fun t : ℝ ↦ ntkEval ρ d (θ + t • w) x) =
        fun t : ℝ ↦ ntkHidden ρ d (θ + t • w) x (Fin.last L) ⟨0, by omega⟩ := by
      ext t
      exact ntkEval_eq_of_pos ρ (by omega) (θ + t • w) x
    rw [hev]
    exact (hasDerivAt_ntkHidden_line hρ d θ w x (Fin.last L) s ⟨0, by omega⟩).1
  have hderiv1 : deriv (fun t : ℝ ↦ ntkEval ρ d (θ + t • w) x) =
      fun s : ℝ ↦ ntkHiddenD1 ρ d (θ + s • w) w x (Fin.last L) ⟨0, by omega⟩ :=
    funext fun s ↦ (h1 s).deriv
  rw [hderiv1]
  simpa using (hasDerivAt_ntkHidden_line hρ d θ w x (Fin.last L) 0 ⟨0, by omega⟩).2.deriv

private lemma fin_telescope : ∀ {L : ℕ} (f : Fin (L + 1) → ℝ),
    (∑ i : Fin L, (f i.succ - f i.castSucc)) = f (Fin.last L) - f 0
  | 0, f => by simp
  | L + 1, f => by
    rw [Fin.sum_univ_castSucc]
    have ih := fin_telescope (fun k : Fin (L + 1) ↦ f k.castSucc)
    simp only [Fin.succ_castSucc, Fin.castSucc_zero] at ih ⊢
    rw [ih, Fin.succ_last L]
    ring

lemma ntkEvalD1_eq_sum {ρ : ℝ → ℝ} {L : ℕ} (_hL : 1 ≤ L) {d : Fin (L + 1) → ℕ}
    (hd_out : d (Fin.last L) = 1) (θ w : NTKParamSpace d)
    (x : EuclideanSpace ℝ (Fin (d 0))) :
    ntkHiddenD1 ρ d θ w x (Fin.last L) ⟨0, by omega⟩ =
      ∑ i : Fin L, ((d i.castSucc : ℝ)⁻¹).sqrt *
        ⟪ntkAdjPre ρ d θ x i,
          (w i).weight.toEuclideanLin.toContinuousLinearMap (ntkHidden ρ d θ x i.castSucc) +
            (w i).bias⟫ := by
  let Φ : Fin (L + 1) → ℝ := fun l ↦ ⟪ntkBackHidden ρ d θ x l, ntkHiddenD1 ρ d θ w x l⟫
  have h0 : Φ 0 = 0 := by simp [Φ]
  have hL_eq : Φ (Fin.last L) = ntkHiddenD1 ρ d θ w x (Fin.last L) ⟨0, by omega⟩ := by
    simp only [Φ, PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
    rw [Finset.sum_eq_single ⟨0, by omega⟩]
    · simp [ntkBackHidden_last]
    · intro r _ hr
      have hr' : r.val ≠ 0 := fun h ↦ hr (Fin.ext h)
      simp [ntkBackHidden_last, hr']
    · intro hm; exact False.elim (hm (Finset.mem_univ _))
  have hstep : ∀ i : Fin L, Φ i.succ - Φ i.castSucc =
      ((d i.castSucc : ℝ)⁻¹).sqrt *
        ⟪ntkAdjPre ρ d θ x i,
          (w i).weight.toEuclideanLin.toContinuousLinearMap (ntkHidden ρ d θ x i.castSucc) +
            (w i).bias⟫ := by
    intro i
    let h := ntkHidden ρ d θ x i.castSucc
    let dh := ntkHiddenD1 ρ d θ w x i.castSucc
    let dz := ntkPreActD1 (θ i) (w i) h dh
    have hsucc : ∑ r : Fin (d i.succ),
        ntkBackHidden ρ d θ x i.succ r * ntkHiddenD1 ρ d θ w x i.succ r =
        ∑ r : Fin (d i.succ), ntkAdjPre ρ d θ x i r * dz r := by
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      by_cases hi : i.val + 1 < L
      · simp only [ntkHiddenD1_succ, ntkAdjPre_apply, hi, ↓reduceIte, h, dh, dz]
        ring
      · simp only [ntkHiddenD1_succ, ntkAdjPre_apply, hi, ↓reduceIte, h, dh, dz]
    have hcast : (∑ r : Fin (d i.succ), ntkAdjPre ρ d θ x i r * dz r) =
        ((d i.castSucc : ℝ)⁻¹).sqrt *
          ⟪ntkAdjPre ρ d θ x i,
            (w i).weight.toEuclideanLin.toContinuousLinearMap h + (w i).bias⟫ +
        Φ i.castSucc := by
      have ht1 : (∑ r : Fin (d i.succ), ntkAdjPre ρ d θ x i r *
            (((d i.castSucc : ℝ)⁻¹).sqrt *
              ((∑ j : Fin (d i.castSucc), (w i).weight r j * h j) + (w i).bias r))) =
          ((d i.castSucc : ℝ)⁻¹).sqrt *
            ⟪ntkAdjPre ρ d θ x i,
              (w i).weight.toEuclideanLin.toContinuousLinearMap h + (w i).bias⟫ := by
        simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, PiLp.add_apply,
          LinearMap.coe_toContinuousLinearMap', Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
          Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        ring
      have ht2 : (∑ r : Fin (d i.succ), ntkAdjPre ρ d θ x i r *
            (((d i.castSucc : ℝ)⁻¹).sqrt *
              ∑ j : Fin (d i.castSucc), (θ i).weight r j * dh j)) =
          Φ i.castSucc := by
        simp only [Φ, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
          ntkBackHidden_castSucc, ntkAdjPre_apply, PiLp.toLp_apply]
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun r _ ↦ ?_
        ring
      have hdz_sum : (∑ r : Fin (d i.succ), ntkAdjPre ρ d θ x i r * dz r) =
          (∑ r : Fin (d i.succ), ntkAdjPre ρ d θ x i r *
            (((d i.castSucc : ℝ)⁻¹).sqrt *
              ((∑ j : Fin (d i.castSucc), (w i).weight r j * h j) + (w i).bias r))) +
          (∑ r : Fin (d i.succ), ntkAdjPre ρ d θ x i r *
            (((d i.castSucc : ℝ)⁻¹).sqrt *
              ∑ j : Fin (d i.castSucc), (θ i).weight r j * dh j)) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [ntkPreActD1_apply]
        ring
      rw [hdz_sum, ht1, ht2]
    have hΦ : Φ i.succ = ∑ r : Fin (d i.succ),
        ntkBackHidden ρ d θ x i.succ r * ntkHiddenD1 ρ d θ w x i.succ r := by
      simp only [Φ, PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
      refine Finset.sum_congr rfl fun r _ ↦ mul_comm _ _
    linarith
  have htel := fin_telescope Φ
  rw [hL_eq, h0, sub_zero] at htel
  rw [← htel]
  exact Finset.sum_congr rfl fun i _ ↦ hstep i

private lemma sqrt_max_div_sqrt_le_kappa {L : ℕ} {d : Fin (L + 1) → ℕ}
    (hd : ∀ l, 0 < d l) (hd_out : d (Fin.last L) = 1) {κ : ℝ} (hκ : 1 ≤ κ)
    (hbal : ∀ l : Fin (L + 1), 0 < l.val → l.val < L → (d l : ℝ) ≤ κ * minHiddenWidth d)
    (i : Fin L) (hi0 : 0 < i.val) :
    Real.sqrt (max (d i.castSucc : ℝ) (d i.succ)) / Real.sqrt (d i.castSucc) ≤ κ := by
  by_cases hi1 : i.val + 1 < L
  · have h1 := sqrt_max_div_sqrt_le_of_balanced hd hκ hbal i hi0 hi1
    have h2 : Real.sqrt κ ≤ κ := by
      calc Real.sqrt κ
          ≤ Real.sqrt (κ ^ 2) := Real.sqrt_le_sqrt (le_self_pow₀ hκ (by decide))
        _ = κ := Real.sqrt_sq (zero_le_one.trans hκ)
    exact h1.trans h2
  · have hisucc : i.succ = Fin.last L := Fin.ext (by simp; omega)
    rw [hisucc, hd_out, Nat.cast_one]
    have hd1 : (1 : ℝ) ≤ (d i.castSucc : ℝ) := by exact_mod_cast hd i.castSucc
    rw [max_eq_left hd1, div_self (Real.sqrt_pos.mpr (by positivity)).ne']
    exact hκ

lemma norm_ntkGrad_le_of_ball {ρ : ℝ → ℝ} {L : ℕ} (hL : 2 ≤ L) {d : Fin (L + 1) → ℕ}
    (hd : ∀ l, 0 < d l) (hd_out : d (Fin.last L) = 1) {κ B₀ B₁ Bₓ Λ₀ : ℝ} (hκ : 1 ≤ κ)
    (hbal : ∀ l : Fin (L + 1), 0 < l.val → l.val < L → (d l : ℝ) ≤ κ * minHiddenWidth d)
    (hρ : ContDiff ℝ 2 ρ) (hB₀ : |ρ 0| ≤ B₀) (hB₁ : ∀ z, |deriv ρ z| ≤ B₁)
    {θ₀ : NTKParamSpace d}
    (hΛ : ∀ l : Fin L,
      ‖(θ₀ l).weight.toEuclideanLin.toContinuousLinearMap‖ ≤
        Λ₀ * Real.sqrt (max (d l.castSucc) (d l.succ)) ∧
      ‖(θ₀ l).bias‖ ≤ Λ₀ * Real.sqrt (max (d l.castSucc) (d l.succ)))
    {x : EuclideanSpace ℝ (Fin (d 0))} (hx : ‖x‖ ≤ Bₓ) :
    ‖ntkGrad ρ d θ₀ x‖ ≤ ntkGradBoundBalanced L κ B₀ B₁ Bₓ Λ₀ := by
  obtain ⟨hκ_nn, hB₀_nn, hB₁_nn, hBₓ_nn, hΛ₀_nn, _⟩ :=
    hessian_setup_nonneg (by omega) hd hκ hB₀ hB₁ hΛ le_rfl hx
  have hθ₀ : θ₀ ∈ Metric.closedBall θ₀ 0 := Metric.mem_closedBall_self le_rfl
  rw [ntkGrad_def, LinearIsometryEquiv.norm_map]
  refine ContinuousLinearMap.opNorm_le_bound _
    (ntkGradBoundBalanced_nonneg L hκ_nn hB₀_nn hB₁_nn hBₓ_nn hΛ₀_nn) fun w ↦ ?_
  have hd_val : (fderiv ℝ (fun ϑ ↦ ntkEval ρ d ϑ x) θ₀) w =
      ntkHiddenD1 ρ d θ₀ w x (Fin.last L) ⟨0, by omega⟩ := by
    have hF := contDiff_ntkEval_param d hρ x
    have hhas : HasDerivAt (fun s : ℝ ↦ ntkEval ρ d (θ₀ + s • w) x)
        ((fderiv ℝ (fun ϑ ↦ ntkEval ρ d ϑ x) θ₀) w) 0 := by
      have hline : HasDerivAt (fun s : ℝ ↦ θ₀ + s • w) w 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add θ₀
      have hz : θ₀ + (0 : ℝ) • w = θ₀ := by rw [zero_smul, add_zero]
      have hdF := ((hF.differentiable (by decide)) θ₀).hasFDerivAt
      conv at hdF => arg 3; rw [← hz]
      exact hdF.comp_hasDerivAt 0 hline
    have hhas2 : HasDerivAt (fun s : ℝ ↦ ntkEval ρ d (θ₀ + s • w) x)
        (ntkHiddenD1 ρ d θ₀ w x (Fin.last L) ⟨0, by omega⟩) 0 := by
      have hev : (fun s : ℝ ↦ ntkEval ρ d (θ₀ + s • w) x) =
          fun s : ℝ ↦ ntkHidden ρ d (θ₀ + s • w) x (Fin.last L) ⟨0, by omega⟩ := by
        ext s; exact ntkEval_eq_of_pos ρ (by omega) (θ₀ + s • w) x
      rw [hev]
      simpa using (hasDerivAt_ntkHidden_line hρ d θ₀ w x (Fin.last L) 0 ⟨0, by omega⟩).1
    exact hhas.unique hhas2
  rw [hd_val, ntkEvalD1_eq_sum (by omega) hd_out, Real.norm_eq_abs]
  set H₀ := ntkHiddenFactor κ B₀ B₁ Bₓ Λ₀ L
  set G₀ := ntkAdjNormBound κ B₁ Λ₀ L
  have hH₀_nn : 0 ≤ H₀ := ntkHiddenFactor_nonneg hκ_nn hB₀_nn hB₁_nn hBₓ_nn hΛ₀_nn L
  have hG₀_nn : 0 ≤ G₀ := ntkAdjNormBound_nonneg hκ_nn hB₁_nn hΛ₀_nn L
  have hterm : ∀ i : Fin L,
      |((d i.castSucc : ℝ)⁻¹).sqrt *
          ⟪ntkAdjPre ρ d θ₀ x i,
            (w i).weight.toEuclideanLin.toContinuousLinearMap (ntkHidden ρ d θ₀ x i.castSucc) +
              (w i).bias⟫| ≤ G₀ * (H₀ + 1) * ‖w‖ := by
    intro i
    have hhi : ‖ntkHidden ρ d θ₀ x i.castSucc‖ ≤ H₀ * Real.sqrt (d i.castSucc) := by
      have h1 : ‖ntkHidden ρ d θ₀ x i.castSucc‖ ≤
          ntkHiddenFactor κ B₀ B₁ Bₓ Λ₀ i.castSucc.val * Real.sqrt (d i.castSucc) := by
        simpa only [add_zero] using norm_ntkHidden_le_of_ball hd hκ hbal
          (hρ.differentiable (by decide)) hB₀ hB₁ hΛ hθ₀ hx i.castSucc (by simp)
      have h2 := ntkHiddenFactor_mono hκ_nn hB₀_nn hB₁_nn hBₓ_nn hΛ₀_nn
        (by simp : i.castSucc.val ≤ L)
      exact h1.trans (mul_le_mul_of_nonneg_right h2 (Real.sqrt_nonneg _))
    have hgi : ‖ntkAdjPre ρ d θ₀ x i‖ ≤ G₀ := by
      have h1 : ‖ntkAdjPre ρ d θ₀ x i‖ ≤ ntkAdjNormBound κ B₁ Λ₀ (L - 1 - i.val) := by
        simpa only [add_zero] using
          norm_ntkAdjPre_le_of_ball hL hd hd_out hκ hbal hB₁ hΛ le_rfl hθ₀ x i
      have h2 := ntkAdjNormBound_mono hκ_nn hB₁_nn hΛ₀_nn (by omega : L - 1 - i.val ≤ L)
      exact h1.trans h2
    have hwi : ‖w i‖ ≤ ‖w‖ := PiLp.norm_apply_le w i
    have hW := (opNorm_weight_le (w i)).trans hwi
    have hb := (norm_bias_le (w i)).trans hwi
    have hinv_le : ((d i.castSucc : ℝ)⁻¹).sqrt ≤ 1 := by
      rw [Real.sqrt_inv]
      exact inv_le_one_of_one_le₀ (Real.one_le_sqrt.mpr (by exact_mod_cast hd i.castSucc))
    have hinv_mul : ((d i.castSucc : ℝ)⁻¹).sqrt * Real.sqrt (d i.castSucc) = 1 := by
      rw [Real.sqrt_inv, inv_mul_cancel₀
        (Real.sqrt_pos.mpr (by exact_mod_cast hd i.castSucc)).ne']
    have hvec : ‖(w i).weight.toEuclideanLin.toContinuousLinearMap
          (ntkHidden ρ d θ₀ x i.castSucc) + (w i).bias‖ ≤
        (H₀ * Real.sqrt (d i.castSucc) + 1) * ‖w‖ := by
      have t1 : ‖(w i).weight.toEuclideanLin.toContinuousLinearMap
            (ntkHidden ρ d θ₀ x i.castSucc)‖ ≤ ‖w‖ * (H₀ * Real.sqrt (d i.castSucc)) :=
        (ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_mul hW hhi (norm_nonneg _) (norm_nonneg w))
      linarith [norm_add_le
        ((w i).weight.toEuclideanLin.toContinuousLinearMap (ntkHidden ρ d θ₀ x i.castSucc))
        (w i).bias]
    have hcs : |⟪ntkAdjPre ρ d θ₀ x i,
          (w i).weight.toEuclideanLin.toContinuousLinearMap (ntkHidden ρ d θ₀ x i.castSucc) +
            (w i).bias⟫| ≤ G₀ * ((H₀ * Real.sqrt (d i.castSucc) + 1) * ‖w‖) :=
      (abs_real_inner_le_norm _ _).trans (mul_le_mul hgi hvec (norm_nonneg _) hG₀_nn)
    rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    calc ((d i.castSucc : ℝ)⁻¹).sqrt * _
        ≤ ((d i.castSucc : ℝ)⁻¹).sqrt * (G₀ * ((H₀ * Real.sqrt (d i.castSucc) + 1) * ‖w‖)) :=
          mul_le_mul_of_nonneg_left hcs (Real.sqrt_nonneg _)
      _ = G₀ * (H₀ * (((d i.castSucc : ℝ)⁻¹).sqrt * Real.sqrt (d i.castSucc)) +
            ((d i.castSucc : ℝ)⁻¹).sqrt) * ‖w‖ := by ring
      _ = G₀ * (H₀ * 1 + ((d i.castSucc : ℝ)⁻¹).sqrt) * ‖w‖ := by rw [hinv_mul]
      _ ≤ G₀ * (H₀ * 1 + 1) * ‖w‖ := by gcongr
      _ = G₀ * (H₀ + 1) * ‖w‖ := by ring
  calc |∑ i : Fin L, ((d i.castSucc : ℝ)⁻¹).sqrt *
          ⟪ntkAdjPre ρ d θ₀ x i,
            (w i).weight.toEuclideanLin.toContinuousLinearMap (ntkHidden ρ d θ₀ x i.castSucc) +
              (w i).bias⟫|
      ≤ ∑ i : Fin L, |((d i.castSucc : ℝ)⁻¹).sqrt *
          ⟪ntkAdjPre ρ d θ₀ x i,
            (w i).weight.toEuclideanLin.toContinuousLinearMap (ntkHidden ρ d θ₀ x i.castSucc) +
              (w i).bias⟫| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin L, G₀ * (H₀ + 1) * ‖w‖ := Finset.sum_le_sum fun i _ ↦ hterm i
    _ = (L : ℝ) * G₀ * (H₀ + 1) * ‖w‖ := by
        simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]

lemma ntkEvalD2_eq_sum {ρ : ℝ → ℝ} {L : ℕ} (_hL : 1 ≤ L) {d : Fin (L + 1) → ℕ}
    (hd_out : d (Fin.last L) = 1) (θ w : NTKParamSpace d)
    (x : EuclideanSpace ℝ (Fin (d 0))) :
    ntkHiddenD2 ρ d θ w x (Fin.last L) ⟨0, by omega⟩ =
      ∑ i : Fin L,
        ((if i.val + 1 < L then
            ∑ r : Fin (d i.succ),
              deriv (deriv ρ) (ntkPreAct (θ i) (ntkHidden ρ d θ x i.castSucc) r) *
                ntkBackHidden ρ d θ x i.succ r *
                (ntkPreActD1 (θ i) (w i) (ntkHidden ρ d θ x i.castSucc)
                  (ntkHiddenD1 ρ d θ w x i.castSucc) r) ^ 2
          else 0) +
          2 * ((d i.castSucc : ℝ)⁻¹).sqrt *
            ⟪ntkAdjPre ρ d θ x i,
              (w i).weight.toEuclideanLin.toContinuousLinearMap
                (ntkHiddenD1 ρ d θ w x i.castSucc)⟫) := by
  let Φ : Fin (L + 1) → ℝ := fun l ↦ ⟪ntkBackHidden ρ d θ x l, ntkHiddenD2 ρ d θ w x l⟫
  have h0 : Φ 0 = 0 := by simp [Φ]
  have hL_eq : Φ (Fin.last L) = ntkHiddenD2 ρ d θ w x (Fin.last L) ⟨0, by omega⟩ := by
    simp only [Φ, PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
    rw [Finset.sum_eq_single ⟨0, by omega⟩]
    · simp [ntkBackHidden_last]
    · intro r _ hr
      have hr' : r.val ≠ 0 := fun h ↦ hr (Fin.ext h)
      simp [ntkBackHidden_last, hr']
    · intro hm; exact False.elim (hm (Finset.mem_univ _))
  have hstep : ∀ i : Fin L, Φ i.succ - Φ i.castSucc =
      (if i.val + 1 < L then
          ∑ r : Fin (d i.succ),
            deriv (deriv ρ) (ntkPreAct (θ i) (ntkHidden ρ d θ x i.castSucc) r) *
              ntkBackHidden ρ d θ x i.succ r *
              (ntkPreActD1 (θ i) (w i) (ntkHidden ρ d θ x i.castSucc)
                (ntkHiddenD1 ρ d θ w x i.castSucc) r) ^ 2
        else 0) +
      2 * ((d i.castSucc : ℝ)⁻¹).sqrt *
        ⟪ntkAdjPre ρ d θ x i,
          (w i).weight.toEuclideanLin.toContinuousLinearMap
            (ntkHiddenD1 ρ d θ w x i.castSucc)⟫ := by
    intro i
    let h := ntkHidden ρ d θ x i.castSucc
    let z := ntkPreAct (θ i) h
    let dh := ntkHiddenD1 ρ d θ w x i.castSucc
    let ddh := ntkHiddenD2 ρ d θ w x i.castSucc
    let dz := ntkPreActD1 (θ i) (w i) h dh
    let ddz := ntkPreActD2 (θ i) (w i) dh ddh
    have hsucc : ∑ r : Fin (d i.succ),
        ntkBackHidden ρ d θ x i.succ r * ntkHiddenD2 ρ d θ w x i.succ r =
        (if i.val + 1 < L then
          ∑ r : Fin (d i.succ),
            deriv (deriv ρ) (z r) * ntkBackHidden ρ d θ x i.succ r * (dz r) ^ 2
        else 0) +
        ∑ r : Fin (d i.succ), ntkAdjPre ρ d θ x i r * ddz r := by
      by_cases hi : i.val + 1 < L
      · simp only [ntkHiddenD2_succ, ntkAdjPre_apply, hi, ↓reduceIte, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        simp only [h, z, dh, ddh, dz, ddz]
        ring
      · simp only [ntkHiddenD2_succ, ntkAdjPre_apply, hi, ↓reduceIte, zero_add, ddz, dh, ddh]
    have hcast : (∑ r : Fin (d i.succ), ntkAdjPre ρ d θ x i r * ddz r) =
        2 * ((d i.castSucc : ℝ)⁻¹).sqrt *
          ⟪ntkAdjPre ρ d θ x i,
            (w i).weight.toEuclideanLin.toContinuousLinearMap dh⟫ +
        Φ i.castSucc := by
      have ht1 : (∑ r : Fin (d i.succ), ntkAdjPre ρ d θ x i r *
            (((d i.castSucc : ℝ)⁻¹).sqrt *
              (2 * ∑ j : Fin (d i.castSucc), (w i).weight r j * dh j))) =
          2 * ((d i.castSucc : ℝ)⁻¹).sqrt *
            ⟪ntkAdjPre ρ d θ x i,
              (w i).weight.toEuclideanLin.toContinuousLinearMap dh⟫ := by
        simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
          LinearMap.coe_toContinuousLinearMap', Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
          Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        simp only [mul_assoc]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        ring
      have ht2 : (∑ r : Fin (d i.succ), ntkAdjPre ρ d θ x i r *
            (((d i.castSucc : ℝ)⁻¹).sqrt *
              ∑ j : Fin (d i.castSucc), (θ i).weight r j * ddh j)) =
          Φ i.castSucc := by
        simp only [Φ, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
          ntkBackHidden_castSucc, ntkAdjPre_apply, PiLp.toLp_apply]
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun r _ ↦ ?_
        ring
      have hddz_sum : (∑ r : Fin (d i.succ), ntkAdjPre ρ d θ x i r * ddz r) =
          (∑ r : Fin (d i.succ), ntkAdjPre ρ d θ x i r *
            (((d i.castSucc : ℝ)⁻¹).sqrt *
              (2 * ∑ j : Fin (d i.castSucc), (w i).weight r j * dh j))) +
          (∑ r : Fin (d i.succ), ntkAdjPre ρ d θ x i r *
            (((d i.castSucc : ℝ)⁻¹).sqrt *
              ∑ j : Fin (d i.castSucc), (θ i).weight r j * ddh j)) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [ntkPreActD2_apply]
        ring
      rw [hddz_sum, ht1, ht2]
    have hΦ : Φ i.succ = ∑ r : Fin (d i.succ),
        ntkBackHidden ρ d θ x i.succ r * ntkHiddenD2 ρ d θ w x i.succ r := by
      simp only [Φ, PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
      refine Finset.sum_congr rfl fun r _ ↦ mul_comm _ _
    linarith
  have htel := fin_telescope Φ
  rw [hL_eq, h0, sub_zero] at htel
  rw [← htel]
  exact Finset.sum_congr rfl fun i _ ↦ hstep i

private lemma norm_ntkPreActD1_le {ρ : ℝ → ℝ} {L : ℕ} (hL : 2 ≤ L) {d : Fin (L + 1) → ℕ}
    (hd : ∀ l, 0 < d l) (hd_out : d (Fin.last L) = 1) {κ B₀ B₁ Bₓ Λ₀ R : ℝ} (hκ : 1 ≤ κ)
    (hbal : ∀ l : Fin (L + 1), 0 < l.val → l.val < L → (d l : ℝ) ≤ κ * minHiddenWidth d)
    (hdiff1 : Differentiable ℝ ρ) (hB₀ : |ρ 0| ≤ B₀) (hB₁ : ∀ z, |deriv ρ z| ≤ B₁)
    {θ θ₀ : NTKParamSpace d}
    (hΛ : ∀ l : Fin L,
      ‖(θ₀ l).weight.toEuclideanLin.toContinuousLinearMap‖ ≤
        Λ₀ * Real.sqrt (max (d l.castSucc) (d l.succ)) ∧
      ‖(θ₀ l).bias‖ ≤ Λ₀ * Real.sqrt (max (d l.castSucc) (d l.succ)))
    (hR : 0 ≤ R) (hθ : θ ∈ Metric.closedBall θ₀ R)
    {x : EuclideanSpace ℝ (Fin (d 0))} (hx : ‖x‖ ≤ Bₓ)
    {w : NTKParamSpace d} (hw : ‖w‖ ≤ 1)
    (i : Fin L) (_hi : i.val + 1 < L)
    {C : ℝ} (hC : 0 ≤ C) (hdh : ‖ntkHiddenD1 ρ d θ w x i.castSucc‖ ≤ C) :
    ‖ntkPreActD1 (θ i) (w i) (ntkHidden ρ d θ x i.castSucc)
        (ntkHiddenD1 ρ d θ w x i.castSucc)‖ ≤
      ntkHiddenFactor κ B₀ B₁ Bₓ (Λ₀ + R) L + 1 + (Λ₀ + R) * κ * C := by
  obtain ⟨hκ_nn, hB₀_nn, hB₁_nn, hBₓ_nn, _, hΛ_nn⟩ :=
    hessian_setup_nonneg (by omega) hd hκ hB₀ hB₁ hΛ hR hx
  set Λ := Λ₀ + R
  set Hmax := ntkHiddenFactor κ B₀ B₁ Bₓ Λ L
  set h := ntkHidden ρ d θ x i.castSucc
  set dh := ntkHiddenD1 ρ d θ w x i.castSucc
  have hhi : ‖h‖ ≤ Hmax * Real.sqrt (d i.castSucc) := by
    have h1 := norm_ntkHidden_le_of_ball hd hκ hbal hdiff1 hB₀ hB₁ hΛ hθ hx
      i.castSucc (by simp)
    have h2 : ntkHiddenFactor κ B₀ B₁ Bₓ (Λ₀ + R) i.castSucc.val ≤ Hmax :=
      ntkHiddenFactor_mono hκ_nn hB₀_nn hB₁_nn hBₓ_nn hΛ_nn (by simp : i.castSucc.val ≤ L)
    exact h1.trans (mul_le_mul_of_nonneg_right h2 (Real.sqrt_nonneg _))
  have hW := opNorm_weight_ball_le hd (fun l ↦ (hΛ l).1) hθ i
  have hWw := (opNorm_weight_le (w i)).trans ((PiLp.norm_apply_le w i).trans hw)
  have hbw := (norm_bias_le (w i)).trans ((PiLp.norm_apply_le w i).trans hw)
  have hinv_le : ((d i.castSucc : ℝ)⁻¹).sqrt ≤ 1 := by
    rw [Real.sqrt_inv]
    exact inv_le_one_of_one_le₀ (Real.one_le_sqrt.mpr (by exact_mod_cast hd i.castSucc))
  have hinv_mul : ((d i.castSucc : ℝ)⁻¹).sqrt * Real.sqrt (d i.castSucc) = 1 := by
    rw [Real.sqrt_inv, inv_mul_cancel₀
      (Real.sqrt_pos.mpr (by exact_mod_cast hd i.castSucc)).ne']
  have hdz_eq : ntkPreActD1 (θ i) (w i) h dh = ((d i.castSucc : ℝ)⁻¹).sqrt •
      ((w i).weight.toEuclideanLin.toContinuousLinearMap h + (w i).bias +
        (θ i).weight.toEuclideanLin.toContinuousLinearMap dh) := rfl
  rw [hdz_eq, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  have t1 : ‖(w i).weight.toEuclideanLin.toContinuousLinearMap h‖ ≤
      1 * (Hmax * Real.sqrt (d i.castSucc)) :=
    (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul hWw hhi (norm_nonneg _) zero_le_one)
  have hp1 : ((d i.castSucc : ℝ)⁻¹).sqrt * (1 * (Hmax * Real.sqrt (d i.castSucc)) + 1) ≤
      Hmax + 1 := by
    calc ((d i.castSucc : ℝ)⁻¹).sqrt * (1 * (Hmax * Real.sqrt (d i.castSucc)) + 1)
        = Hmax * (((d i.castSucc : ℝ)⁻¹).sqrt * Real.sqrt (d i.castSucc)) +
            ((d i.castSucc : ℝ)⁻¹).sqrt := by ring
      _ = Hmax * 1 + ((d i.castSucc : ℝ)⁻¹).sqrt := by rw [hinv_mul]
      _ ≤ Hmax * 1 + 1 := by gcongr
      _ = Hmax + 1 := by ring
  by_cases hi0 : i.val = 0
  · have hdh0 : dh = 0 := by
      have hic : i.castSucc = 0 := Fin.ext hi0
      rw [show dh = ntkHiddenD1 ρ d θ w x i.castSucc from rfl, hic, ntkHiddenD1_zero]
    have ht3 : ‖(θ i).weight.toEuclideanLin.toContinuousLinearMap dh‖ = 0 := by
      rw [hdh0, map_zero, norm_zero]
    have htri : ‖(w i).weight.toEuclideanLin.toContinuousLinearMap h + (w i).bias +
          (θ i).weight.toEuclideanLin.toContinuousLinearMap dh‖ ≤
        1 * (Hmax * Real.sqrt (d i.castSucc)) + 1 := by
      have := (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add t1 hbw))
        ht3.le)
      simpa only [add_zero] using this
    calc ((d i.castSucc : ℝ)⁻¹).sqrt * _
        ≤ ((d i.castSucc : ℝ)⁻¹).sqrt * (1 * (Hmax * Real.sqrt (d i.castSucc)) + 1) :=
          mul_le_mul_of_nonneg_left htri (Real.sqrt_nonneg _)
      _ ≤ Hmax + 1 := hp1
      _ ≤ Hmax + 1 + Λ * κ * C := le_add_of_nonneg_right (by positivity)
  · have hi0_pos : 0 < i.val := Nat.pos_of_ne_zero hi0
    have hratio := sqrt_max_div_sqrt_le_kappa hd hd_out hκ hbal i hi0_pos
    have hrat : ((d i.castSucc : ℝ)⁻¹).sqrt *
          Real.sqrt (max (d i.castSucc : ℝ) (d i.succ)) ≤ κ := by
      simpa [Real.sqrt_inv, inv_mul_eq_div] using hratio
    have t3 : ‖(θ i).weight.toEuclideanLin.toContinuousLinearMap dh‖ ≤
        Λ * Real.sqrt (max (d i.castSucc : ℝ) (d i.succ)) * C :=
      (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul hW hdh (norm_nonneg _) (by positivity))
    have htri : ‖(w i).weight.toEuclideanLin.toContinuousLinearMap h + (w i).bias +
          (θ i).weight.toEuclideanLin.toContinuousLinearMap dh‖ ≤
        1 * (Hmax * Real.sqrt (d i.castSucc)) + 1 +
          Λ * Real.sqrt (max (d i.castSucc : ℝ) (d i.succ)) * C :=
      (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add t1 hbw)) t3)
    have hp2 : ((d i.castSucc : ℝ)⁻¹).sqrt *
          (Λ * Real.sqrt (max (d i.castSucc : ℝ) (d i.succ)) * C) ≤ Λ * κ * C := by
      calc ((d i.castSucc : ℝ)⁻¹).sqrt *
            (Λ * Real.sqrt (max (d i.castSucc : ℝ) (d i.succ)) * C)
          = Λ * (((d i.castSucc : ℝ)⁻¹).sqrt *
              Real.sqrt (max (d i.castSucc : ℝ) (d i.succ))) * C := by ring
        _ ≤ Λ * κ * C := by gcongr
    calc ((d i.castSucc : ℝ)⁻¹).sqrt * _
        ≤ ((d i.castSucc : ℝ)⁻¹).sqrt *
            (1 * (Hmax * Real.sqrt (d i.castSucc)) + 1 +
              Λ * Real.sqrt (max (d i.castSucc : ℝ) (d i.succ)) * C) :=
          mul_le_mul_of_nonneg_left htri (Real.sqrt_nonneg _)
      _ = ((d i.castSucc : ℝ)⁻¹).sqrt * (1 * (Hmax * Real.sqrt (d i.castSucc)) + 1) +
            ((d i.castSucc : ℝ)⁻¹).sqrt *
              (Λ * Real.sqrt (max (d i.castSucc : ℝ) (d i.succ)) * C) := by ring
      _ ≤ Hmax + 1 + Λ * κ * C := add_le_add hp1 hp2

lemma abs_ntkEvalD2_le_balanced {ρ : ℝ → ℝ} {L : ℕ} (hL : 2 ≤ L) {d : Fin (L + 1) → ℕ}
    (hd : ∀ l, 0 < d l) (hd_out : d (Fin.last L) = 1) {κ B₀ B₁ B₂ Bₓ Λ₀ γ₀ R : ℝ}
    (hκ : 1 ≤ κ)
    (hbal : ∀ l : Fin (L + 1), 0 < l.val → l.val < L → (d l : ℝ) ≤ κ * minHiddenWidth d)
    (hdiff1 : Differentiable ℝ ρ) (hdiff2 : Differentiable ℝ (deriv ρ))
    (hB₀ : |ρ 0| ≤ B₀) (hB₁ : ∀ z, |deriv ρ z| ≤ B₁) (hB₂ : ∀ z, |deriv (deriv ρ) z| ≤ B₂)
    {θ θ₀ : NTKParamSpace d} {x : EuclideanSpace ℝ (Fin (d 0))}
    (hwc : IsNTKWellConditioned ρ d θ₀ x Λ₀ γ₀)
    (hR : 0 ≤ R) (hθ : θ ∈ Metric.closedBall θ₀ R) (hx : ‖x‖ ≤ Bₓ)
    {w : NTKParamSpace d} (hw : ‖w‖ ≤ 1) :
    |ntkHiddenD2 ρ d θ w x (Fin.last L) ⟨0, by omega⟩| ≤
      ntkHessianBoundBalanced L κ B₀ B₁ B₂ Bₓ Λ₀ γ₀ R / Real.sqrt (minHiddenWidth d) := by
  have hm_pos : (0 : ℝ) < Real.sqrt (minHiddenWidth d) :=
    Real.sqrt_pos.mpr (by exact_mod_cast minHiddenWidth_pos hL hd)
  have hB₂_nn : 0 ≤ B₂ := (abs_nonneg _).trans (hB₂ 0)
  obtain ⟨hκ_nn, hB₀_nn, hB₁_nn, hBₓ_nn, hΛ₀_nn, hΛ_nn⟩ :=
    hessian_setup_nonneg (by omega) hd hκ hB₀ hB₁ hwc.1 hR hx
  have hγ₀_nn : 0 ≤ γ₀ := by
    let l0 : Fin L := ⟨0, by omega⟩
    exact (div_le_div_iff_of_pos_right hm_pos).mp
      (by simpa only [zero_div] using (norm_nonneg _).trans (hwc.2 l0))
  set Λ := Λ₀ + R
  set Hmax := ntkHiddenFactor κ B₀ B₁ Bₓ Λ L
  set Zdiff := ntkPreActDiffBound κ B₁ Λ₀ R Hmax L
  set Gmax := ntkAdjNormBound κ B₁ Λ L
  set Gdiff := ntkAdjDiffBound κ B₁ B₂ Λ₀ γ₀ R Zdiff Gmax L
  set Binf := γ₀ + Λ₀ * κ * Gdiff + R * Gmax
  set D1max := ntkD1Bound κ B₁ Λ Hmax L
  set Z1max := Hmax + 1 + Λ * κ * D1max
  have hH_nn : 0 ≤ Hmax := ntkHiddenFactor_nonneg hκ_nn hB₀_nn hB₁_nn hBₓ_nn hΛ_nn L
  have hZ_nn : 0 ≤ Zdiff := ntkPreActDiffBound_nonneg hκ_nn hB₁_nn hΛ₀_nn hR hH_nn L
  have hG_nn : 0 ≤ Gmax := ntkAdjNormBound_nonneg hκ_nn hB₁_nn hΛ_nn L
  have hGd_nn : 0 ≤ Gdiff :=
    ntkAdjDiffBound_nonneg hκ_nn hB₁_nn hB₂_nn hΛ₀_nn hγ₀_nn hR hZ_nn hG_nn L
  have hBinf_nn : 0 ≤ Binf := by positivity
  have hD1_nn : 0 ≤ D1max := ntkD1Bound_nonneg hκ_nn hB₁_nn hΛ_nn hH_nn L
  have hZ1_nn : 0 ≤ Z1max := by positivity
  have hd1_le : ∀ l : Fin (L + 1), l.val < L →
      ‖ntkHiddenD1 ρ d θ w x l‖ ≤ ntkD1Bound κ B₁ Λ Hmax l.val := by
    intro l hl
    induction l using Fin.induction with
    | zero =>
      rw [ntkHiddenD1_zero, norm_zero, Fin.val_zero, ntkD1Bound_zero]
    | @succ i ih =>
      rw [Fin.val_succ] at hl ⊢
      have ih' := ih (Nat.lt_of_succ_lt hl)
      rw [ntkHiddenD1_succ]
      split_ifs
      let h := ntkHidden ρ d θ x i.castSucc
      let z := ntkPreAct (θ i) h
      let dh := ntkHiddenD1 ρ d θ w x i.castSucc
      let dz := ntkPreActD1 (θ i) (w i) h dh
      have hD1i := ntkD1Bound_nonneg hκ_nn hB₁_nn hΛ_nn hH_nn i.val
      have hdz_le := norm_ntkPreActD1_le hL hd hd_out hκ hbal hdiff1 hB₀ hB₁ hwc.1 hR hθ hx hw
        i hl hD1i ih'
      have hsq : ‖(WithLp.toLp 2 fun r : Fin (d i.succ) ↦ deriv ρ (z r) * dz r :
            EuclideanSpace ℝ (Fin (d i.succ)))‖ ≤ B₁ * ‖dz‖ := by
        have hsq2 : ‖(WithLp.toLp 2 fun r : Fin (d i.succ) ↦ deriv ρ (z r) * dz r :
              EuclideanSpace ℝ (Fin (d i.succ)))‖ ^ 2 ≤ (B₁ * ‖dz‖) ^ 2 := by
          rw [EuclideanSpace.real_norm_sq_eq, mul_pow, EuclideanSpace.real_norm_sq_eq,
            Finset.mul_sum]
          refine Finset.sum_le_sum fun r _ ↦ ?_
          have hr : |deriv ρ (z r) * dz r| ≤ B₁ * |dz r| := by
            rw [abs_mul]
            exact mul_le_mul_of_nonneg_right (hB₁ _) (abs_nonneg _)
          simpa only [Real.norm_eq_abs, sq_abs, mul_pow] using
            pow_le_pow_left₀ (abs_nonneg _) hr 2
        exact (abs_le_of_sq_le_sq' hsq2 (by positivity)).2
      rw [ntkD1Bound_succ]
      calc _ ≤ B₁ * ‖dz‖ := hsq
        _ ≤ B₁ * (Hmax + 1 + Λ * κ * ntkD1Bound κ B₁ Λ Hmax i.val) :=
            mul_le_mul_of_nonneg_left hdz_le hB₁_nn
        _ ≤ B₁ * (Hmax + 1) + (B₁ * Λ * κ + 1) * ntkD1Bound κ B₁ Λ Hmax i.val := by
            nlinarith
  rw [ntkEvalD2_eq_sum (by omega) hd_out]
  have hterm : ∀ i : Fin L,
      |(if i.val + 1 < L then
          ∑ r : Fin (d i.succ),
            deriv (deriv ρ) (ntkPreAct (θ i) (ntkHidden ρ d θ x i.castSucc) r) *
              ntkBackHidden ρ d θ x i.succ r *
              (ntkPreActD1 (θ i) (w i) (ntkHidden ρ d θ x i.castSucc)
                (ntkHiddenD1 ρ d θ w x i.castSucc) r) ^ 2
        else 0) +
        2 * ((d i.castSucc : ℝ)⁻¹).sqrt *
          ⟪ntkAdjPre ρ d θ x i,
            (w i).weight.toEuclideanLin.toContinuousLinearMap
              (ntkHiddenD1 ρ d θ w x i.castSucc)⟫| ≤
      (2 * Gmax * D1max + B₂ * Binf * Z1max ^ 2) / Real.sqrt (minHiddenWidth d) := by
    intro i
    have hfirst : |2 * ((d i.castSucc : ℝ)⁻¹).sqrt *
        ⟪ntkAdjPre ρ d θ x i,
          (w i).weight.toEuclideanLin.toContinuousLinearMap
            (ntkHiddenD1 ρ d θ w x i.castSucc)⟫| ≤
        2 * Gmax * D1max / Real.sqrt (minHiddenWidth d) := by
      by_cases hi0 : i.val = 0
      · have h0 : ntkHiddenD1 ρ d θ w x i.castSucc = 0 := by
          have hic : i.castSucc = 0 := Fin.ext hi0
          rw [hic, ntkHiddenD1_zero]
        rw [h0, map_zero, inner_zero_right, mul_zero, abs_zero]
        positivity
      · have hi0_pos : 0 < i.val := Nat.pos_of_ne_zero hi0
        have hgi : ‖ntkAdjPre ρ d θ x i‖ ≤ Gmax :=
          (norm_ntkAdjPre_le_of_ball hL hd hd_out hκ hbal hB₁ hwc.1 hR hθ x i).trans
            (ntkAdjNormBound_mono hκ_nn hB₁_nn hΛ_nn (by omega : L - 1 - i.val ≤ L))
        have hd1i : ‖ntkHiddenD1 ρ d θ w x i.castSucc‖ ≤ D1max :=
          (hd1_le i.castSucc (by simp)).trans
            (ntkD1Bound_mono hκ_nn hB₁_nn hΛ_nn hH_nn (by simp : i.castSucc.val ≤ L))
        have hWw := (opNorm_weight_le (w i)).trans ((PiLp.norm_apply_le w i).trans hw)
        have hWdh : ‖(w i).weight.toEuclideanLin.toContinuousLinearMap
              (ntkHiddenD1 ρ d θ w x i.castSucc)‖ ≤ D1max :=
          (ContinuousLinearMap.le_opNorm _ _).trans
            ((mul_le_mul hWw hd1i (norm_nonneg _) zero_le_one).trans_eq (one_mul _))
        have hinv_m : ((d i.castSucc : ℝ)⁻¹).sqrt ≤ 1 / Real.sqrt (minHiddenWidth d) := by
          rw [Real.sqrt_inv, one_div]
          exact inv_anti₀ hm_pos (Real.sqrt_le_sqrt
            (by exact_mod_cast minHiddenWidth_le i.castSucc (by simp [hi0_pos]) (by simp)))
        have hcs : |⟪ntkAdjPre ρ d θ x i,
              (w i).weight.toEuclideanLin.toContinuousLinearMap
                (ntkHiddenD1 ρ d θ w x i.castSucc)⟫| ≤ Gmax * D1max :=
          (abs_real_inner_le_norm _ _).trans (mul_le_mul hgi hWdh (norm_nonneg _) hG_nn)
        rw [abs_mul, abs_mul, abs_of_pos two_pos, abs_of_nonneg (Real.sqrt_nonneg _)]
        calc 2 * ((d i.castSucc : ℝ)⁻¹).sqrt * _
            ≤ 2 * (1 / Real.sqrt (minHiddenWidth d)) * (Gmax * D1max) := by gcongr
          _ = 2 * Gmax * D1max / Real.sqrt (minHiddenWidth d) := by ring
    have hsecond : |(if i.val + 1 < L then
          ∑ r : Fin (d i.succ),
            deriv (deriv ρ) (ntkPreAct (θ i) (ntkHidden ρ d θ x i.castSucc) r) *
              ntkBackHidden ρ d θ x i.succ r *
              (ntkPreActD1 (θ i) (w i) (ntkHidden ρ d θ x i.castSucc)
                (ntkHiddenD1 ρ d θ w x i.castSucc) r) ^ 2
        else 0)| ≤ B₂ * Binf * Z1max ^ 2 / Real.sqrt (minHiddenWidth d) := by
      split_ifs with hi
      · let i' : Fin L := ⟨i.val + 1, hi⟩
        have hi'pos : 0 < i'.val := by simp [i']
        have hi'cast : i'.castSucc = i.succ := Fin.ext (by simp [i'])
        have hback_inf := norm_ntkBackVec_le_of_ball hL hd hd_out hκ hbal hdiff1 hdiff2
          hB₀ hB₁ hB₂ hwc hR hθ hx i'
        have hd1i : ‖ntkHiddenD1 ρ d θ w x i.castSucc‖ ≤ D1max :=
          (hd1_le i.castSucc (by simp)).trans
            (ntkD1Bound_mono hκ_nn hB₁_nn hΛ_nn hH_nn (by simp : i.castSucc.val ≤ L))
        let dz := ntkPreActD1 (θ i) (w i) (ntkHidden ρ d θ x i.castSucc)
          (ntkHiddenD1 ρ d θ w x i.castSucc)
        have hdz_norm : ‖dz‖ ≤ Z1max :=
          norm_ntkPreActD1_le hL hd hd_out hκ hbal hdiff1 hB₀ hB₁ hwc.1 hR hθ hx hw
            i hi hD1_nn hd1i
        have hβ_inf : ∀ r : Fin (d i.succ),
            |ntkBackHidden ρ d θ x i.succ r| ≤ Binf / Real.sqrt (minHiddenWidth d) := by
          intro r
          have hr1 : |ntkBackHidden ρ d θ x i.succ r| ≤ ‖(ntkBackVec ρ d θ x i').ofLp‖ := by
            rw [ntkBackVec_of_pos ρ d θ x i' hi'pos, backHidden_cast_apply θ x hi'cast r]
            simpa [Real.norm_eq_abs] using
              norm_le_pi_norm (ntkBackHidden ρ d θ x i'.castSucc).ofLp
                (Fin.cast (congrArg d hi'cast.symm) r)
          exact hr1.trans hback_inf
        have hdz_sq : (∑ r : Fin (d i.succ),
            B₂ * (Binf / Real.sqrt (minHiddenWidth d)) * (dz r) ^ 2) =
            B₂ * (Binf / Real.sqrt (minHiddenWidth d)) * ‖dz‖ ^ 2 := by
          rw [← Finset.mul_sum, EuclideanSpace.real_norm_sq_eq]
        calc |∑ r : Fin (d i.succ),
              deriv (deriv ρ) (ntkPreAct (θ i) (ntkHidden ρ d θ x i.castSucc) r) *
                ntkBackHidden ρ d θ x i.succ r * (dz r) ^ 2|
            ≤ ∑ r : Fin (d i.succ),
                |deriv (deriv ρ) (ntkPreAct (θ i) (ntkHidden ρ d θ x i.castSucc) r) *
                  ntkBackHidden ρ d θ x i.succ r * (dz r) ^ 2| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ r : Fin (d i.succ), B₂ * (Binf / Real.sqrt (minHiddenWidth d)) * (dz r) ^ 2 := by
              refine Finset.sum_le_sum fun r _ ↦ ?_
              rw [abs_mul, abs_mul, abs_sq]
              exact mul_le_mul_of_nonneg_right
                (mul_le_mul (hB₂ _) (hβ_inf r) (abs_nonneg _) hB₂_nn) (sq_nonneg _)
          _ = B₂ * (Binf / Real.sqrt (minHiddenWidth d)) * ‖dz‖ ^ 2 := hdz_sq
          _ ≤ B₂ * (Binf / Real.sqrt (minHiddenWidth d)) * Z1max ^ 2 := by
              gcongr
          _ = B₂ * Binf * Z1max ^ 2 / Real.sqrt (minHiddenWidth d) := by ring
      · rw [abs_zero]
        positivity
    calc |(if i.val + 1 < L then _ else 0) + _|
        ≤ |(if i.val + 1 < L then _ else 0)| +
            |2 * ((d i.castSucc : ℝ)⁻¹).sqrt * _| := abs_add_le _ _
      _ ≤ B₂ * Binf * Z1max ^ 2 / Real.sqrt (minHiddenWidth d) +
            2 * Gmax * D1max / Real.sqrt (minHiddenWidth d) :=
          add_le_add hsecond hfirst
      _ = (2 * Gmax * D1max + B₂ * Binf * Z1max ^ 2) / Real.sqrt (minHiddenWidth d) := by ring
  calc |∑ i : Fin L, _|
      ≤ ∑ i : Fin L, |(if i.val + 1 < L then _ else 0) + _| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin L,
          (2 * Gmax * D1max + B₂ * Binf * Z1max ^ 2) / Real.sqrt (minHiddenWidth d) :=
        Finset.sum_le_sum fun i _ ↦ hterm i
    _ = (L : ℝ) * (2 * Gmax * D1max + B₂ * Binf * Z1max ^ 2) /
          Real.sqrt (minHiddenWidth d) := by
        simp [Finset.sum_const, nsmul_eq_mul, mul_div_assoc']

end InternalBounds

section HessianBounds

/-- Operator-norm bound on the second Fréchet derivative `D²_θ f(θ, x)` on `Metric.closedBall θ₀ R`
for balanced-width NTK networks (`d l ≤ κ * minHiddenWidth d`). -/
theorem norm_secondDeriv_ntkEval_le {ρ : ℝ → ℝ} {L : ℕ} (hL : 2 ≤ L) {d : Fin (L + 1) → ℕ}
    (hd : ∀ l, 0 < d l) (hd_out : d (Fin.last L) = 1) {κ B₀ B₁ B₂ Bₓ Λ₀ γ₀ R : ℝ}
    (hκ : 1 ≤ κ)
    (hbal : ∀ l : Fin (L + 1), 0 < l.val → l.val < L → (d l : ℝ) ≤ κ * minHiddenWidth d)
    (hρ : ContDiff ℝ 2 ρ)
    (hB₀ : |ρ 0| ≤ B₀) (hB₁ : ∀ z, |deriv ρ z| ≤ B₁) (hB₂ : ∀ z, |deriv (deriv ρ) z| ≤ B₂)
    {θ θ₀ : NTKParamSpace d} {x : EuclideanSpace ℝ (Fin (d 0))}
    (hwc : IsNTKWellConditioned ρ d θ₀ x Λ₀ γ₀)
    (hR : 0 ≤ R) (hθ : θ ∈ Metric.closedBall θ₀ R) (hx : ‖x‖ ≤ Bₓ) :
    ‖fderiv ℝ (fun ϑ ↦ fderiv ℝ (fun ξ ↦ ntkEval ρ d ξ x) ϑ) θ‖ ≤
      ntkHessianBoundBalanced L κ B₀ B₁ B₂ Bₓ Λ₀ γ₀ R / Real.sqrt (minHiddenWidth d) := by
  have hm_pos : (0 : ℝ) < Real.sqrt (minHiddenWidth d) :=
    Real.sqrt_pos.mpr (by exact_mod_cast minHiddenWidth_pos hL hd)
  obtain ⟨hκ_nn, hB₀_nn, hB₁_nn, hBₓ_nn, hΛ₀_nn, _⟩ :=
    hessian_setup_nonneg (by omega) hd hκ hB₀ hB₁ hwc.1 hR hx
  have hB₂_nn : 0 ≤ B₂ := (abs_nonneg _).trans (hB₂ 0)
  have hγ₀_nn : 0 ≤ γ₀ := by
    let l0 : Fin L := ⟨0, by omega⟩
    exact (div_le_div_iff_of_pos_right hm_pos).mp
      (by simpa only [zero_div] using (norm_nonneg _).trans (hwc.2 l0))
  have hM_nn : 0 ≤ ntkHessianBoundBalanced L κ B₀ B₁ B₂ Bₓ Λ₀ γ₀ R / Real.sqrt (minHiddenWidth d) :=
    div_nonneg (ntkHessianBoundBalanced_nonneg L hκ_nn hB₀_nn hB₁_nn hB₂_nn hBₓ_nn hΛ₀_nn hγ₀_nn hR)
      hm_pos.le
  set F : NTKParamSpace d → ℝ := fun ϑ ↦ ntkEval ρ d ϑ x
  have hF : ContDiff ℝ 2 F := contDiff_ntkEval_param d hρ x
  have hF1 : ContDiff ℝ 1 (fderiv ℝ F) := hF.fderiv_right (by norm_num)
  set H : NTKParamSpace d →L[ℝ] NTKParamSpace d →L[ℝ] ℝ := fderiv ℝ (fderiv ℝ F) θ
  have hdiag : ∀ w : NTKParamSpace d, ‖w‖ ≤ 1 → |H w w| ≤
      ntkHessianBoundBalanced L κ B₀ B₁ B₂ Bₓ Λ₀ γ₀ R / Real.sqrt (minHiddenWidth d) := by
    intro w hw
    have hline2 : HasDerivAt (fun s : ℝ ↦ fderiv ℝ F (θ + s • w) w) (H w w) 0 := by
      have hline : HasDerivAt (fun s : ℝ ↦ θ + s • w) w 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add θ
      have hz : θ + (0 : ℝ) • w = θ := by rw [zero_smul, add_zero]
      have hdF1 : HasFDerivAt (fderiv ℝ F) H (θ + (0 : ℝ) • w) := by
        rw [hz]
        exact ((hF1.differentiable one_ne_zero) θ).hasFDerivAt
      have hcomp := hdF1.comp_hasDerivAt 0 hline
      exact (ContinuousLinearMap.apply ℝ ℝ w).hasFDerivAt.comp_hasDerivAt 0 hcomp
    have hd1 : ∀ s : ℝ, fderiv ℝ F (θ + s • w) w =
        deriv (fun t : ℝ ↦ F (θ + t • w)) s := by
      intro s
      have hline : HasDerivAt (fun t : ℝ ↦ θ + t • w) w s := by
        simpa using ((hasDerivAt_id s).smul_const w).const_add θ
      have hdFs : HasFDerivAt F (fderiv ℝ F (θ + s • w)) (θ + s • w) :=
        ((hF.differentiable (by decide)) (θ + s • w)).hasFDerivAt
      exact (hdFs.comp_hasDerivAt s hline).deriv.symm
    have hline2' : HasDerivAt (fun s : ℝ ↦ deriv (fun t : ℝ ↦ F (θ + t • w)) s) (H w w) 0 := by
      simpa only [hd1] using hline2
    have heq : H w w = ntkHiddenD2 ρ d θ w x (Fin.last L) ⟨0, by omega⟩ := by
      rw [← hline2'.deriv]
      exact secondDeriv_ntkEval_line_eq hρ (by omega) hd_out θ w x
    rw [heq]
    exact abs_ntkEvalD2_le_balanced hL hd hd_out hκ hbal
      (hρ.differentiable (by decide)) hρ.differentiable_deriv_two
      hB₀ hB₁ hB₂ hwc hR hθ hx hw
  have hsymm : ∀ u v : NTKParamSpace d, H u v = H v u := fun u v ↦
    second_derivative_symmetric (f := F) (f' := fderiv ℝ F) (f'' := H)
      (fun ϑ ↦ ((hF.differentiable (by decide)) ϑ).hasFDerivAt)
      (((hF1.differentiable one_ne_zero) θ).hasFDerivAt) u v
  refine ContinuousLinearMap.opNorm_le_bound _ hM_nn fun u ↦ ?_
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  by_cases hu : u = 0
  · subst hu; simp
  by_cases hv : v = 0
  · subst hv; simp
  have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  let u₀ : NTKParamSpace d := (‖u‖)⁻¹ • u
  let v₀ : NTKParamSpace d := (‖v‖)⁻¹ • v
  have hu₀ : ‖u₀‖ = 1 := by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hu_pos.ne']
  have hv₀ : ‖v₀‖ = 1 := by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hv_pos.ne']
  have hpol : 4 * (H u₀ v₀) = H (u₀ + v₀) (u₀ + v₀) - H (u₀ - v₀) (u₀ - v₀) := by
    have ha : H (u₀ + v₀) (u₀ + v₀) = H u₀ u₀ + H u₀ v₀ + H v₀ u₀ + H v₀ v₀ := by
      simp only [map_add, add_apply]; ring
    have hb : H (u₀ - v₀) (u₀ - v₀) = H u₀ u₀ - H u₀ v₀ - H v₀ u₀ + H v₀ v₀ := by
      simp only [map_sub, sub_apply]; ring
    rw [ha, hb, hsymm v₀ u₀]
    ring
  have hquad : ∀ z : NTKParamSpace d, |H z z| ≤
      (ntkHessianBoundBalanced L κ B₀ B₁ B₂ Bₓ Λ₀ γ₀ R / Real.sqrt (minHiddenWidth d)) *
        ‖z‖ ^ 2 := by
    intro z
    by_cases hz : z = 0
    · subst hz; simp
    have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz
    let z₀ : NTKParamSpace d := (‖z‖)⁻¹ • z
    have hz₀ : ‖z₀‖ ≤ 1 := by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hz_pos.ne']
    have hdz := hdiag z₀ hz₀
    have hscale : H z z = ‖z‖ ^ 2 * H z₀ z₀ := by
      have hz_eq : z = ‖z‖ • z₀ := by
        simp [z₀, smul_smul, mul_inv_cancel₀ hz_pos.ne']
      conv_lhs => rw [hz_eq]
      simp only [map_smul, smul_apply, smul_eq_mul]
      ring
    rw [hscale, abs_mul, abs_sq]
    calc ‖z‖ ^ 2 * |H z₀ z₀|
        ≤ ‖z‖ ^ 2 * (ntkHessianBoundBalanced L κ B₀ B₁ B₂ Bₓ Λ₀ γ₀ R /
            Real.sqrt (minHiddenWidth d)) := by gcongr
      _ = _ := by ring
  have hpar : ‖u₀ + v₀‖ ^ 2 + ‖u₀ - v₀‖ ^ 2 = 2 * ‖u₀‖ ^ 2 + 2 * ‖v₀‖ ^ 2 := by
    linarith [parallelogram_law_with_norm ℝ u₀ v₀]
  have h4 : 4 * |H u₀ v₀| ≤
      4 * (ntkHessianBoundBalanced L κ B₀ B₁ B₂ Bₓ Λ₀ γ₀ R / Real.sqrt (minHiddenWidth d)) := by
    calc 4 * |H u₀ v₀|
        = |4 * H u₀ v₀| := by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
      _ = |H (u₀ + v₀) (u₀ + v₀) - H (u₀ - v₀) (u₀ - v₀)| := by rw [hpol]
      _ ≤ |H (u₀ + v₀) (u₀ + v₀)| + |H (u₀ - v₀) (u₀ - v₀)| := abs_sub _ _
      _ ≤ (ntkHessianBoundBalanced L κ B₀ B₁ B₂ Bₓ Λ₀ γ₀ R / Real.sqrt (minHiddenWidth d)) *
            ‖u₀ + v₀‖ ^ 2 +
          (ntkHessianBoundBalanced L κ B₀ B₁ B₂ Bₓ Λ₀ γ₀ R / Real.sqrt (minHiddenWidth d)) *
            ‖u₀ - v₀‖ ^ 2 := add_le_add (hquad _) (hquad _)
      _ = (ntkHessianBoundBalanced L κ B₀ B₁ B₂ Bₓ Λ₀ γ₀ R / Real.sqrt (minHiddenWidth d)) *
            (‖u₀ + v₀‖ ^ 2 + ‖u₀ - v₀‖ ^ 2) := by ring
      _ = (ntkHessianBoundBalanced L κ B₀ B₁ B₂ Bₓ Λ₀ γ₀ R / Real.sqrt (minHiddenWidth d)) *
            (2 * ‖u₀‖ ^ 2 + 2 * ‖v₀‖ ^ 2) := by rw [hpar]
      _ = 4 * (ntkHessianBoundBalanced L κ B₀ B₁ B₂ Bₓ Λ₀ γ₀ R /
            Real.sqrt (minHiddenWidth d)) := by rw [hu₀, hv₀]; ring
  have huv₀ : |H u₀ v₀| ≤
      ntkHessianBoundBalanced L κ B₀ B₁ B₂ Bₓ Λ₀ γ₀ R / Real.sqrt (minHiddenWidth d) := by
    linarith
  have hscale : H u v = ‖u‖ * ‖v‖ * H u₀ v₀ := by
    have hu_eq : u = ‖u‖ • u₀ := by simp [u₀, smul_smul, mul_inv_cancel₀ hu_pos.ne']
    have hv_eq : v = ‖v‖ • v₀ := by simp [v₀, smul_smul, mul_inv_cancel₀ hv_pos.ne']
    conv_lhs => rw [hu_eq, hv_eq]
    simp only [map_smul, smul_apply, smul_eq_mul]
    ring
  rw [Real.norm_eq_abs, hscale, abs_mul, abs_mul, abs_norm, abs_norm]
  calc ‖u‖ * ‖v‖ * |H u₀ v₀|
      ≤ ‖u‖ * ‖v‖ * (ntkHessianBoundBalanced L κ B₀ B₁ B₂ Bₓ Λ₀ γ₀ R /
          Real.sqrt (minHiddenWidth d)) := by gcongr
    _ = (ntkHessianBoundBalanced L κ B₀ B₁ B₂ Bₓ Λ₀ γ₀ R /
          Real.sqrt (minHiddenWidth d)) * ‖u‖ * ‖v‖ := by ring

end HessianBounds

end NeuralNetwork
