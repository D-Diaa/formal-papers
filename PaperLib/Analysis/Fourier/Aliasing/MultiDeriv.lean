module

public import PaperLib.Analysis.Fourier.Aliasing.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Convolution
public import Mathlib.MeasureTheory.Function.LocallyIntegrable

import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import TauCeti.Analysis.Calculus.ContDiff.Bounds
import TauCeti.Analysis.Calculus.ContDiff.Convolution
import TauCeti.Analysis.Calculus.ContDiff.Scaling
import TauCeti.Analysis.Calculus.IteratedFDeriv.CompContinuousLinearEquiv
import TauCeti.Analysis.Calculus.IteratedFDeriv.DirectionList

/-!
# Distributional Multi-Index Derivatives and Fourier Decay

This module defines coordinate-basis multi-index derivatives `MeasureTheory.basisMultiDeriv` and
distributional multi-index derivatives `MeasureTheory.HasDistributionalMultiDeriv` (paired against
smooth compactly supported real test functions `φ : E → ℝ`), proves uniqueness, consistency with
classical `C^{|k|}` derivatives, commutation with smooth compactly supported mollification, and
the distributional Fourier decay bounds used in multivariate Fourier aliasing.

## Main declarations

* `MeasureTheory.basisMultiEquiv`, `MeasureTheory.basisMultiDeriv`,
  `MeasureTheory.basisMultiDeriv_def`, `MeasureTheory.basisMultiDeriv_zero`,
  `MeasureTheory.basisMultiDeriv_single`, `MeasureTheory.basisMultiDeriv_add_single`:
  orthonormal-basis multi-index derivatives and step laws.
* `MeasureTheory.HasDistributionalMultiDeriv`, `MeasureTheory.hasDistributionalMultiDeriv_def`,
  `MeasureTheory.hasDistributionalMultiDeriv_iff`,
  `MeasureTheory.HasDistributionalMultiDeriv.ae_eq`,
  `MeasureTheory.hasDistributionalMultiDeriv_of_contDiff`,
  `MeasureTheory.HasDistributionalMultiDeriv.basisMultiDeriv_convolution`: distributional
  multi-index derivatives, classical compatibility, and mollification commutation.
* `MeasureTheory.prod_abs_inner_pow_mul_norm_continuousFourierPhys_le_of_distributional`,
  `MeasureTheory.abs_inner_pow_mul_norm_continuousFourierPhys_le_of_distributional`:
  distributional multi-index and coordinate Fourier decay bounds.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Module Set
open scoped ContDiff Convolution InnerProductSpace Topology

namespace MeasureTheory

section MultiDerivDef

variable {ι E A : Type*} [Fintype ι]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup A] [NormedSpace ℝ A]

/-- Canonical indexing equivalence `Fin (∑ i, k i) ≃ Σ i, Fin (k i)` for multi-index
derivatives along a finite orthonormal basis. -/
@[expose] def basisMultiEquiv (k : ι → ℕ) : Fin (∑ i : ι, k i) ≃ Σ i : ι, Fin (k i) :=
  (finCongr (by simp : ∑ i : ι, k i = Fintype.card (Σ i : ι, Fin (k i)))).trans
    (Fintype.equivFin (Σ i : ι, Fin (k i))).symm

/-- Iterated partial derivative along an orthonormal basis `b` for a multi-index `k : ι → ℕ`.
When `φ` is `C^{|k|}`, this evaluates `iteratedFDeriv ℝ (∑ i, k i) φ x` on the basis vectors
`b i` repeated `k i` times. -/
@[expose] def basisMultiDeriv (b : OrthonormalBasis ι ℝ E) (k : ι → ℕ) (φ : E → A) (x : E) : A :=
  iteratedFDeriv ℝ (∑ i : ι, k i) φ x (fun p ↦ b (basisMultiEquiv k p).1)

/-- Definitional unfolding of `basisMultiDeriv`. -/
theorem basisMultiDeriv_def (b : OrthonormalBasis ι ℝ E) (k : ι → ℕ) (φ : E → A) (x : E) :
    basisMultiDeriv b k φ x =
      iteratedFDeriv ℝ (∑ i : ι, k i) φ x (fun p ↦ b (basisMultiEquiv k p).1) :=
  rfl

private lemma iteratedFDeriv_eq_of_eq_zero {m : ℕ} (hm : m = 0) (φ : E → A) (x : E)
    (v : Fin m → E) : iteratedFDeriv ℝ m φ x v = φ x := by
  subst hm
  simp

/-- Zero-order basis derivative is the function itself. -/
@[simp]
theorem basisMultiDeriv_zero (b : OrthonormalBasis ι ℝ E) (φ : E → A) (x : E) :
    basisMultiDeriv b 0 φ x = φ x := by
  rw [basisMultiDeriv_def]
  exact iteratedFDeriv_eq_of_eq_zero (by simp) φ x _

private lemma iteratedFDeriv_eq_of_eq_one {m : ℕ} (hm : m = 1) (φ : E → A) (x : E)
    (v : Fin m → E) :
    iteratedFDeriv ℝ m φ x v = fderiv ℝ φ x (v (Fin.cast hm.symm 0)) := by
  subst hm
  simp [iteratedFDeriv_one_apply]

/-- First-order basis derivative along `Pi.single i 1` is `fderiv ℝ φ x (b i)`. -/
@[simp]
theorem basisMultiDeriv_single [DecidableEq ι] (b : OrthonormalBasis ι ℝ E) (i : ι)
    (φ : E → A) (x : E) :
    basisMultiDeriv b (Pi.single i 1) φ x = fderiv ℝ φ x (b i) := by
  have hsum : ∑ j : ι, Pi.single i (1 : ℕ) j = 1 := by
    simp [Finset.sum_pi_single']
  rw [basisMultiDeriv_def, iteratedFDeriv_eq_of_eq_one hsum]
  congr 2
  set q := basisMultiEquiv (Pi.single i (1 : ℕ)) (Fin.cast hsum.symm 0)
  by_contra hqi
  have h0 : Pi.single (M := fun _ ↦ ℕ) i 1 q.1 = 0 :=
    Pi.single_eq_of_ne (M := fun _ ↦ ℕ) hqi (1 : ℕ)
  exact Fin.elim0 (Fin.cast h0 q.2)

private lemma iteratedFDeriv_eq_of_perm_cast {m₁ m₂ : ℕ} (hm : m₁ = m₂) {φ : E → A}
    (hφ : ContDiff ℝ m₂ φ) (x : E) {v₁ : Fin m₁ → E} {v₂ : Fin m₂ → E} (e : Fin m₁ ≃ Fin m₂)
    (hv : ∀ p, v₁ p = v₂ (e p)) :
    iteratedFDeriv ℝ m₁ φ x v₁ = iteratedFDeriv ℝ m₂ φ x v₂ := by
  subst hm
  have h1 := TauCeti.iteratedFDerivAlong_ofFn_eq_iteratedFDeriv hφ v₁ x
  have h2 := TauCeti.iteratedFDerivAlong_ofFn_eq_iteratedFDeriv hφ v₂ x
  have hv' : v₁ = v₂ ∘ e := funext hv
  have hperm_fin : (List.ofFn (e : Fin m₁ → Fin m₁)).Perm (List.finRange m₁) := by
    rw [List.perm_iff_count]
    intro a
    rw [List.count_ofFn, List.count_finRange]
    exact Finset.card_eq_one.mpr ⟨e.symm a, by
      ext p; simp [eq_comm, e.eq_symm_apply]⟩
  have hperm : (List.ofFn v₁).Perm (List.ofFn v₂) := by
    rw [hv', List.ofFn_comp']
    simpa [List.ofFn_eq_map] using hperm_fin.map v₂
  rw [← h1, ← h2]
  exact congrFun (hperm.iteratedFDerivAlong_eq hφ (by simp)) x

private noncomputable def sigmaAddSingleEquiv [DecidableEq ι] (k : ι → ℕ) (i : ι) :
    (Σ j : ι, Fin (((k + Pi.single i (1 : ℕ)) : ι → ℕ) j)) ≃ Option (Σ j : ι, Fin (k j)) where
  toFun q :=
    if hj : q.1 = i then
      if hr : q.2.val = k i then none
      else some ⟨i, ⟨q.2.val, by
        have hlt : q.2.val < k i + 1 := by simpa [hj] using q.2.isLt
        omega⟩⟩
    else some ⟨q.1, ⟨q.2.val, by simpa [hj] using q.2.isLt⟩⟩
  invFun
    | none => ⟨i, ⟨k i, by simp⟩⟩
    | some q => ⟨q.1, ⟨q.2.val, by
        have hlt := q.2.isLt
        by_cases hj : q.1 = i
        · subst hj; simp
        · simp [hj]⟩⟩
  left_inv q := by
    rcases q with ⟨j, r⟩
    by_cases hj : j = i
    · subst hj
      by_cases hr : r.val = k j
      · dsimp only
        rw [dite_eq_left rfl, dite_eq_left hr]
        dsimp only
        congr 1
        exact Fin.ext hr.symm
      · simp [hr]
    · simp [hj]
  right_inv
    | none => by simp
    | some q => by
        rcases q with ⟨j, r⟩
        by_cases hj : j = i
        · subst hj
          have hne : r.val ≠ k j := r.isLt.ne
          simp [hne]
        · simp [hj]

omit [Fintype ι] in
private lemma sigmaAddSingleEquiv_fst [DecidableEq ι] (k : ι → ℕ) (i : ι)
    (q : Σ j : ι, Fin (((k + Pi.single i (1 : ℕ)) : ι → ℕ) j)) :
    (sigmaAddSingleEquiv k i q).elim i Sigma.fst = q.1 := by
  dsimp [sigmaAddSingleEquiv]
  split_ifs with hj hr
  · exact hj.symm
  · exact hj.symm
  · rfl

private def optionFinEquivFinSucc (n : ℕ) : Option (Fin n) ≃ Fin (n + 1) where
  toFun
    | none => 0
    | some p => p.succ
  invFun p := Fin.cases none some p
  left_inv
    | none => rfl
    | some p => rfl
  right_inv p := by refine Fin.cases rfl (fun _ ↦ rfl) p

/-- Step law for `basisMultiDeriv` (differentiating along `b i` last). -/
theorem basisMultiDeriv_add_single [DecidableEq ι] (b : OrthonormalBasis ι ℝ E) (k : ι → ℕ)
    (i : ι) {φ : E → A} (hφ : ContDiff ℝ ((∑ j : ι, k j) + 1 : ℕ) φ) (x : E) :
    basisMultiDeriv b (k + Pi.single i (1 : ℕ)) φ x =
      fderiv ℝ (basisMultiDeriv b k φ) x (b i) := by
  have hsum : ∑ j : ι, ((k + Pi.single i (1 : ℕ) : ι → ℕ) j) = (∑ j : ι, k j) + 1 := by
    simp [Finset.sum_add_distrib]
  let e : Fin (∑ j : ι, ((k + Pi.single i (1 : ℕ) : ι → ℕ) j)) ≃ Fin ((∑ j : ι, k j) + 1) :=
    ((basisMultiEquiv (k + Pi.single i (1 : ℕ))).trans (sigmaAddSingleEquiv k i)).trans
      ((Equiv.optionCongr (basisMultiEquiv k).symm).trans
        (optionFinEquivFinSucc (∑ j : ι, k j)))
  have hv (p : Fin (∑ j : ι, ((k + Pi.single i (1 : ℕ) : ι → ℕ) j))) :
      b (basisMultiEquiv (k + Pi.single i (1 : ℕ)) p).1 =
        Fin.cons (α := fun _ ↦ E) (b i) (fun q ↦ b (basisMultiEquiv k q).1) (e p) := by
    simp only [e, Equiv.trans_apply, Equiv.optionCongr_apply]
    cases h : sigmaAddSingleEquiv k i (basisMultiEquiv (k + Pi.single i (1 : ℕ)) p) with
    | none =>
      have hfst := sigmaAddSingleEquiv_fst k i (basisMultiEquiv (k + Pi.single i (1 : ℕ)) p)
      rw [← hfst, h]
      simp [optionFinEquivFinSucc]
    | some q =>
      have hfst := sigmaAddSingleEquiv_fst k i (basisMultiEquiv (k + Pi.single i (1 : ℕ)) p)
      rw [← hfst, h]
      simp [optionFinEquivFinSucc]
  rw [basisMultiDeriv_def, iteratedFDeriv_eq_of_perm_cast hsum hφ x e hv]
  have hd : DifferentiableAt ℝ (iteratedFDeriv ℝ (∑ j : ι, k j) φ) x :=
    (hφ.differentiable_iteratedFDeriv (by exact_mod_cast Nat.lt_succ_self _)) x
  rw [iteratedFDeriv_succ_apply_left]
  exact (fderiv_continuousMultilinear_apply_const_apply hd _ _).symm

/-- Step law for `basisMultiDeriv` (differentiating along `b i` first). -/
theorem basisMultiDeriv_add_single_comm [DecidableEq ι] (b : OrthonormalBasis ι ℝ E)
    (k : ι → ℕ) (i : ι) {φ : E → A} (hφ : ContDiff ℝ ((∑ j : ι, k j) + 1 : ℕ) φ) (x : E) :
    basisMultiDeriv b (k + Pi.single i (1 : ℕ)) φ x =
      basisMultiDeriv b k (fun y ↦ fderiv ℝ φ y (b i)) x := by
  have hsum : ∑ j : ι, ((k + Pi.single i (1 : ℕ) : ι → ℕ) j) = (∑ j : ι, k j) + 1 := by
    simp [Finset.sum_add_distrib]
  let e : Fin (∑ j : ι, ((k + Pi.single i (1 : ℕ) : ι → ℕ) j)) ≃ Fin ((∑ j : ι, k j) + 1) :=
    ((basisMultiEquiv (k + Pi.single i (1 : ℕ))).trans (sigmaAddSingleEquiv k i)).trans
      ((Equiv.optionCongr (basisMultiEquiv k).symm).trans
        (optionFinEquivFinSucc (∑ j : ι, k j)))
  let v_snoc : Fin ((∑ j : ι, k j) + 1) → E :=
    Fin.snoc (α := fun _ ↦ E) (fun q ↦ b (basisMultiEquiv k q).1) (b i)
  let e_snoc : Fin ((∑ j : ι, k j) + 1) ≃ Fin ((∑ j : ι, k j) + 1) :=
    { toFun := fun p ↦ Fin.cases (Fin.last _) Fin.castSucc p
      invFun := Fin.lastCases 0 Fin.succ
      left_inv := Fin.cases (by simp) (fun q ↦ by simp)
      right_inv := Fin.lastCases (by simp) (fun q ↦ by simp) }
  have hv (p : Fin (∑ j : ι, ((k + Pi.single i (1 : ℕ) : ι → ℕ) j))) :
      b (basisMultiEquiv (k + Pi.single i (1 : ℕ)) p).1 = v_snoc (e_snoc (e p)) := by
    simp only [e, Equiv.trans_apply, Equiv.optionCongr_apply]
    cases h : sigmaAddSingleEquiv k i (basisMultiEquiv (k + Pi.single i (1 : ℕ)) p) with
    | none =>
      have hfst := sigmaAddSingleEquiv_fst k i (basisMultiEquiv (k + Pi.single i (1 : ℕ)) p)
      rw [← hfst, h]
      simp [optionFinEquivFinSucc, e_snoc, v_snoc]
    | some q =>
      have hfst := sigmaAddSingleEquiv_fst k i (basisMultiEquiv (k + Pi.single i (1 : ℕ)) p)
      rw [← hfst, h]
      simp [optionFinEquivFinSucc, e_snoc, v_snoc]
  rw [basisMultiDeriv_def, iteratedFDeriv_eq_of_perm_cast hsum hφ x (e.trans e_snoc) hv,
    iteratedFDeriv_succ_apply_right]
  have hsnoc_init : Fin.init v_snoc = fun q ↦ b (basisMultiEquiv k q).1 := by
    ext q; simp [v_snoc, Fin.init]
  have hsnoc_last : v_snoc (Fin.last _) = b i := by simp [v_snoc]
  rw [hsnoc_init, hsnoc_last]
  have L_eq : (fun y ↦ fderiv ℝ φ y (b i)) =
      (ContinuousLinearMap.apply ℝ A (b i)) ∘ fderiv ℝ φ := rfl
  have hf_diff : ContDiff ℝ (∑ j : ι, k j : ℕ) (fderiv ℝ φ) :=
    hφ.fderiv_right (by exact_mod_cast le_rfl)
  rw [basisMultiDeriv_def, L_eq,
    (ContinuousLinearMap.apply ℝ A (b i)).iteratedFDeriv_comp_left hf_diff.contDiffAt le_rfl]
  rfl

/-- Norm bound for `basisMultiDeriv` by `‖iteratedFDeriv ℝ (∑ i, k i) φ x‖`. -/
theorem norm_basisMultiDeriv_le (b : OrthonormalBasis ι ℝ E) (k : ι → ℕ) (φ : E → A) (x : E) :
    ‖basisMultiDeriv b k φ x‖ ≤ ‖iteratedFDeriv ℝ (∑ i : ι, k i) φ x‖ := by
  rw [basisMultiDeriv_def]
  refine (ContinuousMultilinearMap.le_opNorm _ _).trans_eq ?_
  have hprod : (∏ p : Fin (∑ i : ι, k i), ‖b (basisMultiEquiv k p).1‖) = 1 :=
    Finset.prod_eq_one fun p _ ↦ b.orthonormal.1 _
  rw [hprod, mul_one]

/-- Continuity of `basisMultiDeriv b k φ` when `φ` is `C^{|k|}`. -/
theorem continuous_basisMultiDeriv (b : OrthonormalBasis ι ℝ E) (k : ι → ℕ) {φ : E → A}
    (hφ : ContDiff ℝ (∑ i : ι, k i : ℕ) φ) : Continuous (basisMultiDeriv b k φ) := by
  unfold basisMultiDeriv
  exact (ContinuousMultilinearMap.apply ℝ (fun _ : Fin (∑ i : ι, k i) ↦ E) A
    (fun p ↦ b (basisMultiEquiv k p).1)).continuous.comp (hφ.continuous_iteratedFDeriv le_rfl)

/-- Compact support is preserved by `basisMultiDeriv`. -/
theorem hasCompactSupport_basisMultiDeriv (b : OrthonormalBasis ι ℝ E) (k : ι → ℕ) {φ : E → A}
    (hφ : HasCompactSupport φ) : HasCompactSupport (basisMultiDeriv b k φ) :=
  (hφ.iteratedFDeriv (∑ i : ι, k i)).comp_left
    (g := fun M : ContinuousMultilinearMap ℝ (fun _ : Fin (∑ i : ι, k i) ↦ E) A ↦
      M (fun p ↦ b (basisMultiEquiv k p).1))
    (zero_apply _)

/-- `basisMultiDeriv` commutes with postcomposition by a continuous real-linear map. -/
theorem basisMultiDeriv_comp_left {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    (L : A →L[ℝ] B) (b : OrthonormalBasis ι ℝ E) (k : ι → ℕ) {φ : E → A}
    (hφ : ContDiff ℝ (∑ i : ι, k i : ℕ) φ) (x : E) :
    basisMultiDeriv b k (L ∘ φ) x = L (basisMultiDeriv b k φ x) := by
  rw [basisMultiDeriv_def, L.iteratedFDeriv_comp_left hφ.contDiffAt le_rfl]
  rfl

/-- `basisMultiDeriv` is additive for `C^{|k|}` functions. -/
theorem basisMultiDeriv_add (b : OrthonormalBasis ι ℝ E) (k : ι → ℕ) {φ ψ : E → A}
    (hφ : ContDiff ℝ (∑ i : ι, k i : ℕ) φ) (hψ : ContDiff ℝ (∑ i : ι, k i : ℕ) ψ) (x : E) :
    basisMultiDeriv b k (φ + ψ) x = basisMultiDeriv b k φ x + basisMultiDeriv b k ψ x := by
  rw [basisMultiDeriv_def, iteratedFDeriv_add_apply hφ.contDiffAt hψ.contDiffAt]
  rfl

/-- `basisMultiDeriv` commutes with real scalar multiplication. -/
theorem basisMultiDeriv_smul (b : OrthonormalBasis ι ℝ E) (k : ι → ℕ) (c : ℝ) {φ : E → A}
    (hφ : ContDiff ℝ (∑ i : ι, k i : ℕ) φ) (x : E) :
    basisMultiDeriv b k (c • φ) x = c • basisMultiDeriv b k φ x := by
  rw [basisMultiDeriv_def, iteratedFDeriv_const_smul_apply hφ.contDiffAt]
  rfl

/-- Reflection-translation rule: `basisMultiDeriv b k (fun z ↦ ρ (x - z)) y = (-1)^|k| • ...`. -/
theorem basisMultiDeriv_comp_const_sub (b : OrthonormalBasis ι ℝ E) (k : ι → ℕ) {ρ : E → ℝ}
    (_hρ : ContDiff ℝ (∑ i : ι, k i : ℕ) ρ) (x y : E) :
    basisMultiDeriv b k (fun z ↦ ρ (x - z)) y =
      (-1 : ℝ) ^ (∑ i : ι, k i) * basisMultiDeriv b k ρ (x - y) := by
  have heq : (fun z ↦ ρ (x - z)) = fun z ↦ (fun w ↦ ρ (x + w)) ((-1 : ℝ) • z) := by
    ext z; simp [sub_eq_add_neg]
  rw [basisMultiDeriv_def, heq,
    TauCeti.iteratedFDeriv_comp_const_smul_apply (fun w ↦ ρ (x + w)) (-1 : ℝ) y (∑ i : ι, k i)]
  simp only [smul_apply, smul_eq_mul]
  congr 1
  rw [iteratedFDeriv_comp_add_left (f := ρ) (n := ∑ i : ι, k i) x ((-1 : ℝ) • y), neg_one_smul,
    sub_eq_add_neg]
  rfl

/-- Action of `basisMultiDeriv` on the Fourier character `y ↦ exp (-i ⟪y, ξ⟫)`. -/
theorem basisMultiDeriv_cexp_neg_inner (b : OrthonormalBasis ι ℝ E) (k : ι → ℕ) (ξ x : E) :
    basisMultiDeriv b k (fun y ↦ Complex.exp (-((⟪y, ξ⟫_ℝ : ℂ) * Complex.I))) x =
      (∏ i : ι, (-(Complex.I * (⟪b i, ξ⟫_ℝ : ℂ))) ^ k i) *
        Complex.exp (-((⟪x, ξ⟫_ℝ : ℂ) * Complex.I)) := by
  classical
  set n := ∑ i : ι, k i
  have hn : ∑ i : ι, k i = n := rfl
  clear_value n
  induction n generalizing k x with
  | zero =>
    have hk0 : k = 0 := funext fun i ↦ Nat.eq_zero_of_le_zero <| by
      simpa [hn] using Finset.single_le_sum (f := k) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
    subst hk0
    simp
  | succ n ih =>
    have hne : ∃ i : ι, 0 < k i := by
      by_contra h
      push Not at h
      have h0 : ∑ i : ι, k i = 0 := Finset.sum_eq_zero fun i _ ↦ Nat.le_zero.mp (h i)
      omega
    obtain ⟨i, hi⟩ := hne
    let k' : ι → ℕ := fun j ↦ if j = i then k i - 1 else k j
    have hk : k = k' + Pi.single i (1 : ℕ) := by
      ext j
      by_cases hj : j = i
      · subst hj; simp [k', Nat.sub_add_cancel hi]
      · simp [k', hj]
    have hsum' : ∑ j : ι, k' j = n := by
      have hadd := congrArg (fun f : ι → ℕ ↦ ∑ j : ι, f j) hk
      simp only [Pi.add_apply, Finset.sum_add_distrib, Finset.sum_pi_single', Finset.mem_univ,
        ↓reduceIte] at hadd
      omega
    let L : E →L[ℝ] ℂ := -(Complex.I • (Complex.ofRealCLM.comp (innerSL ℝ ξ)))
    have hL (y : E) : -((⟪y, ξ⟫_ℝ : ℂ) * Complex.I) = L y := by
      simp [L, real_inner_comm, mul_comm]
    have he_eq : (fun y : E ↦ Complex.exp (-((⟪y, ξ⟫_ℝ : ℂ) * Complex.I))) = Complex.exp ∘ L := by
      ext y; simp [hL]
    have hs : ContDiff ℝ ∞ fun y : E ↦ Complex.exp (-((⟪y, ξ⟫_ℝ : ℂ) * Complex.I)) := by
      rw [he_eq]
      exact contDiff_exp.comp L.contDiff
    have hs' : ContDiff ℝ ((∑ j : ι, k' j) + 1 : ℕ)
        fun y : E ↦ Complex.exp (-((⟪y, ξ⟫_ℝ : ℂ) * Complex.I)) := hs.of_le (by simp)
    rw [hk, basisMultiDeriv_add_single b k' i hs' x]
    have hfn : basisMultiDeriv b k' (fun y : E ↦ Complex.exp (-((⟪y, ξ⟫_ℝ : ℂ) * Complex.I))) =
        fun y : E ↦ (∏ j : ι, (-(Complex.I * (⟪b j, ξ⟫_ℝ : ℂ))) ^ k' j) *
          Complex.exp (-((⟪y, ξ⟫_ℝ : ℂ) * Complex.I)) := funext fun y ↦ ih k' y hsum'
    rw [hfn, fderiv_const_mul]
    · have hexp : HasFDerivAt (fun y : E ↦ Complex.exp (-((⟪y, ξ⟫_ℝ : ℂ) * Complex.I)))
          ((ContinuousLinearMap.toSpanSingleton ℂ
            (Complex.exp (-((⟪x, ξ⟫_ℝ : ℂ) * Complex.I)))).restrictScalars ℝ |>.comp L) x := by
        have h1 := ((Complex.hasDerivAt_exp
          (-((⟪x, ξ⟫_ℝ : ℂ) * Complex.I))).hasFDerivAt).restrictScalars ℝ
        have h2 : HasFDerivAt (fun y : E ↦ -((⟪y, ξ⟫_ℝ : ℂ) * Complex.I)) L x := by
          have : (fun y : E ↦ -((⟪y, ξ⟫_ℝ : ℂ) * Complex.I)) = L := funext hL
          rw [this]; exact L.hasFDerivAt
        simpa [Function.comp_def, hL] using h1.comp x h2
      rw [smul_apply, smul_eq_mul, hexp.fderiv]
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars',
        ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, L, neg_apply, smul_apply,
        Complex.ofRealCLM_apply, innerSL_apply_apply]
      have hprod : (∏ j : ι, (-(Complex.I * (⟪b j, ξ⟫_ℝ : ℂ))) ^ k j) =
          (∏ j : ι, (-(Complex.I * (⟪b j, ξ⟫_ℝ : ℂ))) ^ k' j) *
            (-(Complex.I * (⟪b i, ξ⟫_ℝ : ℂ))) := by
        rw [hk]
        calc (∏ j : ι, (-(Complex.I * (⟪b j, ξ⟫_ℝ : ℂ))) ^ ((k' + Pi.single i (1 : ℕ) : ι → ℕ) j))
            = ∏ j : ι, (-(Complex.I * (⟪b j, ξ⟫_ℝ : ℂ))) ^ k' j *
                (-(Complex.I * (⟪b j, ξ⟫_ℝ : ℂ))) ^ (Pi.single i (1 : ℕ) j) :=
              Finset.prod_congr rfl fun j _ ↦ by
                rw [Pi.add_apply, pow_add]
          _ = (∏ j : ι, (-(Complex.I * (⟪b j, ξ⟫_ℝ : ℂ))) ^ k' j) *
                ∏ j : ι, (-(Complex.I * (⟪b j, ξ⟫_ℝ : ℂ))) ^ (Pi.single i (1 : ℕ) j) :=
              Finset.prod_mul_distrib
          _ = _ := by
              congr 1
              rw [Finset.prod_eq_single i]
              · simp
              · intro j _ hj; simp [hj]
              · intro hi'; exact absurd (Finset.mem_univ i) hi'
      simp_rw [real_inner_comm ξ] at hprod ⊢
      rw [← hk, hprod]
      ring
    · exact (hs.differentiable (by simp)) x

end MultiDerivDef

section WeakMultiDeriv

variable {ι E : Type*} [Fintype ι]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Distributional multi-index derivative along an orthonormal basis `b`: `g` is the `k`-th
distributional derivative of `u` along `b` when both `u` and `g` are locally integrable and
`∫ φ(x) g(x) dx = (-1)^|k| ∫ (basisMultiDeriv b k φ)(x) u(x) dx` for every smooth compactly
supported real test function `φ : E → ℝ`. -/
@[expose] def HasDistributionalMultiDeriv (b : OrthonormalBasis ι ℝ E) (u : E → ℂ) (k : ι → ℕ)
    (g : E → ℂ) : Prop :=
  LocallyIntegrable u volume ∧ LocallyIntegrable g volume ∧
    ∀ φ : E → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      ∫ x : E, (φ x : ℂ) * g x =
        (-1 : ℂ) ^ (∑ i : ι, k i) * ∫ x : E, (basisMultiDeriv (A := ℝ) b k φ x : ℂ) * u x

/-- Definitional unfolding of `HasDistributionalMultiDeriv`. -/
theorem hasDistributionalMultiDeriv_def (b : OrthonormalBasis ι ℝ E) (u : E → ℂ) (k : ι → ℕ)
    (g : E → ℂ) :
    HasDistributionalMultiDeriv b u k g =
      (LocallyIntegrable u volume ∧ LocallyIntegrable g volume ∧
        ∀ φ : E → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
          ∫ x : E, (φ x : ℂ) * g x =
            (-1 : ℂ) ^ (∑ i : ι, k i) *
              ∫ x : E, (basisMultiDeriv (A := ℝ) b k φ x : ℂ) * u x) :=
  rfl

/-- Equivalence characterization of `HasDistributionalMultiDeriv`. -/
@[simp, grind =]
theorem hasDistributionalMultiDeriv_iff (b : OrthonormalBasis ι ℝ E) (u : E → ℂ) (k : ι → ℕ)
    (g : E → ℂ) :
    HasDistributionalMultiDeriv b u k g ↔
      LocallyIntegrable u volume ∧ LocallyIntegrable g volume ∧
        ∀ φ : E → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
          ∫ x : E, (φ x : ℂ) * g x =
            (-1 : ℂ) ^ (∑ i : ι, k i) *
              ∫ x : E, (basisMultiDeriv (A := ℝ) b k φ x : ℂ) * u x :=
  Iff.rfl

/-- The underlying function `u` of a distributional multi-index derivative pair is locally
integrable. -/
theorem HasDistributionalMultiDeriv.locallyIntegrable {b : OrthonormalBasis ι ℝ E}
    {u : E → ℂ} {k : ι → ℕ} {g : E → ℂ} (h : HasDistributionalMultiDeriv b u k g) :
    LocallyIntegrable u volume := h.1

/-- Distributional multi-index derivative `g` is locally integrable. -/
theorem HasDistributionalMultiDeriv.locallyIntegrable_deriv {b : OrthonormalBasis ι ℝ E}
    {u : E → ℂ} {k : ι → ℕ} {g : E → ℂ} (h : HasDistributionalMultiDeriv b u k g) :
    LocallyIntegrable g volume := h.2.1

/-- Distributional integration-by-parts pairing against smooth compactly supported test
functions. -/
theorem HasDistributionalMultiDeriv.integral_eq {b : OrthonormalBasis ι ℝ E}
    {u : E → ℂ} {k : ι → ℕ} {g : E → ℂ} (h : HasDistributionalMultiDeriv b u k g)
    {φ : E → ℝ} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    ∫ x : E, (φ x : ℂ) * g x =
      (-1 : ℂ) ^ (∑ i : ι, k i) * ∫ x : E, (basisMultiDeriv (A := ℝ) b k φ x : ℂ) * u x :=
  h.2.2 φ hφ hc

/-- Distributional multi-index derivatives are unique almost everywhere. -/
theorem HasDistributionalMultiDeriv.ae_eq {b : OrthonormalBasis ι ℝ E} {u : E → ℂ} {k : ι → ℕ}
    {g₁ g₂ : E → ℂ} (h₁ : HasDistributionalMultiDeriv b u k g₁)
    (h₂ : HasDistributionalMultiDeriv b u k g₂) : g₁ =ᵐ[volume] g₂ := by
  have hzero : ∀ᵐ x ∂volume, (g₁ - g₂) x = 0 := by
    refine ae_eq_zero_of_integral_contDiff_smul_eq_zero
      (h₁.locallyIntegrable_deriv.sub h₂.locallyIntegrable_deriv) fun φ hφ hc ↦ ?_
    have hi1 : Integrable (fun x : E ↦ (φ x : ℂ) * g₁ x) volume := by
      simpa [Complex.real_smul] using
        h₁.locallyIntegrable_deriv.integrable_smul_left_of_hasCompactSupport hφ.continuous hc
    have hi2 : Integrable (fun x : E ↦ (φ x : ℂ) * g₂ x) volume := by
      simpa [Complex.real_smul] using
        h₂.locallyIntegrable_deriv.integrable_smul_left_of_hasCompactSupport hφ.continuous hc
    have hsub : (fun x : E ↦ φ x • (g₁ - g₂) x) =
        fun x : E ↦ (φ x : ℂ) * g₁ x - (φ x : ℂ) * g₂ x := by
      ext x; simp [Complex.real_smul, mul_sub]
    rw [hsub, integral_sub hi1 hi2, h₁.integral_eq hφ hc, h₂.integral_eq hφ hc, sub_self]
  filter_upwards [hzero] with x hx
  exact sub_eq_zero.mp hx

/-- Every locally integrable function is its own order-`0` distributional derivative. -/
theorem hasDistributionalMultiDeriv_zero (b : OrthonormalBasis ι ℝ E) {u : E → ℂ}
    (hu : LocallyIntegrable u volume) : HasDistributionalMultiDeriv b u 0 u :=
  ⟨hu, hu, fun φ _ _ ↦ by simp⟩

/-- A `C^{|k|}` function has classical `basisMultiDeriv b k u` as its distributional
`k`-th derivative. -/
theorem hasDistributionalMultiDeriv_of_contDiff (b : OrthonormalBasis ι ℝ E) {k : ι → ℕ}
    {u : E → ℂ} (hu : ContDiff ℝ (∑ i : ι, k i : ℕ) u) :
    HasDistributionalMultiDeriv b u k (basisMultiDeriv b k u) := by
  classical
  refine ⟨hu.continuous.locallyIntegrable,
    (continuous_basisMultiDeriv b k hu).locallyIntegrable, ?_⟩
  set n := ∑ i : ι, k i
  have hn : ∑ i : ι, k i = n := rfl
  clear_value n
  induction n generalizing k with
  | zero =>
    have hk0 : k = 0 := funext fun i ↦ Nat.eq_zero_of_le_zero <| by
      simpa [hn] using Finset.single_le_sum (f := k) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
    subst hk0
    intro φ _ _
    simp
  | succ n ih =>
    intro φ hφ hc
    have hne : ∃ i : ι, 0 < k i := by
      by_contra h
      push Not at h
      have h0 : ∑ i : ι, k i = 0 := Finset.sum_eq_zero fun i _ ↦ Nat.le_zero.mp (h i)
      omega
    obtain ⟨i, hi⟩ := hne
    let k' : ι → ℕ := fun j ↦ if j = i then k i - 1 else k j
    have hk : k = k' + Pi.single i (1 : ℕ) := by
      ext j
      by_cases hj : j = i
      · subst hj; simp [k', Nat.sub_add_cancel hi]
      · simp [k', hj]
    have hsum' : ∑ j : ι, k' j = n := by
      have hadd := congrArg (fun f : ι → ℕ ↦ ∑ j : ι, f j) hk
      simp only [Pi.add_apply, Finset.sum_add_distrib, Finset.sum_pi_single', Finset.mem_univ,
        ↓reduceIte] at hadd
      omega
    have hu_succ : ContDiff ℝ ((∑ j : ι, k' j) + 1 : ℕ) u := by
      rw [hsum']; exact hu
    have hstep : ∀ x, basisMultiDeriv b k u x = fderiv ℝ (basisMultiDeriv b k' u) x (b i) := by
      intro x; rw [hk]; exact basisMultiDeriv_add_single b k' i hu_succ x
    have hv_cd : ContDiff ℝ 1 (basisMultiDeriv b k' u) := by
      have hu_k' : ContDiff ℝ (∑ j : ι, k' j + 1 : ℕ) u := hu_succ
      unfold basisMultiDeriv
      refine (ContinuousMultilinearMap.apply ℝ (fun _ : Fin (∑ j : ι, k' j) ↦ E) ℂ
        (fun p ↦ b (basisMultiEquiv k' p).1)).contDiff.comp ?_
      exact hu_k'.iteratedFDeriv_right (by norm_cast; omega)
    have hi1 : Integrable (fun x : E ↦ fderiv ℝ φ x (b i) • basisMultiDeriv b k' u x) volume :=
      ((hφ.continuous_fderiv (by simp)).clm_apply continuous_const).smul
        (continuous_basisMultiDeriv b k' (hu_succ.of_le (by exact_mod_cast Nat.le_succ _)))
        |>.integrable_of_hasCompactSupport ((hc.fderiv_apply (𝕜 := ℝ) (b i)).smul_right)
    have hi2 : Integrable (fun x : E ↦ φ x • fderiv ℝ (basisMultiDeriv b k' u) x (b i)) volume :=
      (hφ.continuous.smul ((hv_cd.continuous_fderiv one_ne_zero).clm_apply continuous_const))
        |>.integrable_of_hasCompactSupport hc.smul_right
    have hi3 : Integrable (fun x : E ↦ φ x • basisMultiDeriv b k' u x) volume :=
      (hφ.continuous.smul
        (continuous_basisMultiDeriv b k' (hu_succ.of_le (by exact_mod_cast Nat.le_succ _))))
        |>.integrable_of_hasCompactSupport hc.smul_right
    have hibp := integral_smul_fderiv_eq_neg_fderiv_smul_of_integrable hi1 hi2 hi3
      (fun x _ ↦ (hφ.differentiable (by simp)) x)
      (fun x _ ↦ (hv_cd.differentiable one_ne_zero) x)
    have hphi' : ContDiff ℝ ∞ (fun x : E ↦ fderiv ℝ φ x (b i)) :=
      (hφ.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
    have hc' : HasCompactSupport (fun x : E ↦ fderiv ℝ φ x (b i)) :=
      hc.fderiv_apply (𝕜 := ℝ) (b i)
    have hih := ih (k := k') (hu_succ.of_le (by
      rw [hsum']
      exact_mod_cast Nat.le_succ n)) hsum'
      (fun x ↦ fderiv ℝ φ x (b i)) hphi' hc'
    have hcomm : ∀ x, basisMultiDeriv b k' (fun y ↦ fderiv ℝ φ y (b i)) x =
        basisMultiDeriv b k φ x := by
      intro x
      rw [hk]
      exact (basisMultiDeriv_add_single_comm b k' i (hφ.of_le (by simp)) x).symm
    simp_rw [hstep, ← Complex.real_smul]
    rw [hibp]
    simp_rw [Complex.real_smul]
    rw [hih]
    simp_rw [hcomm]
    rw [pow_succ]
    ring

/-- Complex test-function pairing identity for `HasDistributionalMultiDeriv`. -/
theorem HasDistributionalMultiDeriv.complex_integral_eq {b : OrthonormalBasis ι ℝ E}
    {u : E → ℂ} {k : ι → ℕ} {g : E → ℂ} (h : HasDistributionalMultiDeriv b u k g)
    {ψ : E → ℂ} (hψ : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ) :
    ∫ x : E, ψ x * g x =
      (-1 : ℂ) ^ (∑ i : ι, k i) * ∫ x : E, basisMultiDeriv b k ψ x * u x := by
  let ψre : E → ℝ := fun x ↦ (ψ x).re
  let ψim : E → ℝ := fun x ↦ (ψ x).im
  have hre : ContDiff ℝ ∞ ψre := Complex.reCLM.contDiff.comp hψ
  have him : ContDiff ℝ ∞ ψim := Complex.imCLM.contDiff.comp hψ
  have hcre : HasCompactSupport ψre := hc.comp_left rfl
  have hcim : HasCompactSupport ψim := hc.comp_left rfl
  have hid_re (x : E) : (basisMultiDeriv b k ψ x).re = basisMultiDeriv b k ψre x := by
    change (basisMultiDeriv b k ψ x).re = basisMultiDeriv b k (Complex.reCLM ∘ ψ) x
    exact (basisMultiDeriv_comp_left Complex.reCLM b k (hψ.of_le (by simp)) x).symm
  have hid_im (x : E) : (basisMultiDeriv b k ψ x).im = basisMultiDeriv b k ψim x := by
    change (basisMultiDeriv b k ψ x).im = basisMultiDeriv b k (Complex.imCLM ∘ ψ) x
    exact (basisMultiDeriv_comp_left Complex.imCLM b k (hψ.of_le (by simp)) x).symm
  have hd_split (x : E) : basisMultiDeriv b k ψ x =
      (basisMultiDeriv (A := ℝ) b k ψre x : ℂ) +
        Complex.I * (basisMultiDeriv (A := ℝ) b k ψim x : ℂ) := by
    rw [← hid_re x, ← hid_im x, mul_comm Complex.I]
    exact (Complex.re_add_im _).symm
  have hg_re : Integrable (fun x : E ↦ (ψre x : ℂ) * g x) volume := by
    simpa [Complex.real_smul] using
      h.locallyIntegrable_deriv.integrable_smul_left_of_hasCompactSupport hre.continuous hcre
  have hg_im : Integrable (fun x : E ↦ (ψim x : ℂ) * g x) volume := by
    simpa [Complex.real_smul] using
      h.locallyIntegrable_deriv.integrable_smul_left_of_hasCompactSupport him.continuous hcim
  have hu_re : Integrable (fun x : E ↦ (basisMultiDeriv (A := ℝ) b k ψre x : ℂ) * u x)
      volume := by
    simpa [Complex.real_smul] using
      h.locallyIntegrable.integrable_smul_left_of_hasCompactSupport
        (continuous_basisMultiDeriv b k (hre.of_le (by simp)))
        (hasCompactSupport_basisMultiDeriv b k hcre)
  have hu_im : Integrable (fun x : E ↦ (basisMultiDeriv (A := ℝ) b k ψim x : ℂ) * u x)
      volume := by
    simpa [Complex.real_smul] using
      h.locallyIntegrable.integrable_smul_left_of_hasCompactSupport
        (continuous_basisMultiDeriv b k (him.of_le (by simp)))
        (hasCompactSupport_basisMultiDeriv b k hcim)
  calc ∫ x : E, ψ x * g x
      = ∫ x : E, ((ψre x : ℂ) * g x + Complex.I * ((ψim x : ℂ) * g x)) := by
          refine integral_congr_ae (.of_forall fun x ↦ ?_)
          dsimp only
          have hx : ψ x = (ψre x : ℂ) + Complex.I * (ψim x : ℂ) := by
            rw [mul_comm Complex.I]; exact (Complex.re_add_im (ψ x)).symm
          rw [hx, add_mul, mul_assoc]
    _ = (∫ x : E, (ψre x : ℂ) * g x) + Complex.I * ∫ x : E, (ψim x : ℂ) * g x := by
          rw [integral_add hg_re (hg_im.const_mul Complex.I), integral_const_mul]
    _ = (-1 : ℂ) ^ (∑ i : ι, k i) *
          ((∫ x : E, (basisMultiDeriv (A := ℝ) b k ψre x : ℂ) * u x) +
            Complex.I * ∫ x : E, (basisMultiDeriv (A := ℝ) b k ψim x : ℂ) * u x) := by
          rw [h.integral_eq hre hcre, h.integral_eq him hcim]
          ring
    _ = (-1 : ℂ) ^ (∑ i : ι, k i) * ∫ x : E, basisMultiDeriv b k ψ x * u x := by
          congr 1
          rw [← integral_const_mul, ← integral_add hu_re (hu_im.const_mul Complex.I)]
          refine integral_congr_ae (.of_forall fun x ↦ ?_)
          dsimp only
          rw [hd_split x, add_mul, mul_assoc]

/-- Mollification commutes with distributional multi-index differentiation:
`basisMultiDeriv b k (ρ ⋆ u) = ρ ⋆ g`. -/
theorem HasDistributionalMultiDeriv.basisMultiDeriv_convolution {b : OrthonormalBasis ι ℝ E}
    {u : E → ℂ} {k : ι → ℕ} {g : E → ℂ} (h : HasDistributionalMultiDeriv b u k g)
    {ρ : E → ℝ} (hρ : ContDiff ℝ ∞ ρ) (hρc : HasCompactSupport ρ) (x : E) :
    basisMultiDeriv b k (ρ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] u) x =
      (ρ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) x := by
  have hflip : ρ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] u =
      u ⋆[(ContinuousLinearMap.lsmul ℝ ℝ).flip, volume] ρ :=
    (MeasureTheory.convolution_flip (L := ContinuousLinearMap.lsmul ℝ ℝ) (μ := volume)).symm
  rw [hflip, basisMultiDeriv_def]
  have hconv_deriv := hρc.iteratedFDeriv_convolution_right
    (ContinuousLinearMap.lsmul ℝ ℝ).flip h.locallyIntegrable hρ
    (n := ∑ i : ι, k i) (by simp)
  rw [hconv_deriv]
  have hex := (hρc.iteratedFDeriv (∑ i : ι, k i)).convolutionExists_right
    ((ContinuousLinearMap.compContinuousMultilinearMapL ℝ
      (fun _ : Fin (∑ i : ι, k i) ↦ E) ℝ ℂ).comp
      (ContinuousLinearMap.lsmul ℝ ℝ).flip)
    h.locallyIntegrable ((hρ.continuous_iteratedFDeriv (by simp))) x
  rw [MeasureTheory.convolution_def]
  have hcomm := (ContinuousMultilinearMap.apply ℝ (fun _ : Fin (∑ i : ι, k i) ↦ E) ℂ
    (fun p ↦ b (basisMultiEquiv k p).1)).integral_comp_comm hex.integrable
  change (ContinuousMultilinearMap.apply ℝ (fun _ : Fin (∑ i : ι, k i) ↦ E) ℂ
    (fun p ↦ b (basisMultiEquiv k p).1)) _ = _
  rw [← hcomm]
  have hL : ∫ t : E,
      (ContinuousMultilinearMap.apply ℝ (fun _ : Fin (∑ i : ι, k i) ↦ E) ℂ
        (fun p ↦ b (basisMultiEquiv k p).1))
        (((ContinuousLinearMap.compContinuousMultilinearMapL ℝ
          (fun _ : Fin (∑ i : ι, k i) ↦ E) ℝ ℂ).comp
          (ContinuousLinearMap.lsmul ℝ ℝ).flip) (u t)
          (iteratedFDeriv ℝ (∑ i : ι, k i) ρ (x - t))) =
      ∫ t : E, (basisMultiDeriv (A := ℝ) b k ρ (x - t) : ℂ) * u t := by
    refine integral_congr_ae (.of_forall fun t ↦ ?_)
    simp [basisMultiDeriv_def, Complex.real_smul, mul_comm]
  rw [hL]
  let φx : E → ℝ := fun z ↦ ρ (x - z)
  have hφx : ContDiff ℝ ∞ φx := hρ.comp (contDiff_const.sub contDiff_id)
  have hcφx : HasCompactSupport φx := hρc.comp_homeomorph (Homeomorph.subLeft x)
  have hpair := h.integral_eq hφx hcφx
  have hsub (t : E) : basisMultiDeriv b k φx t =
      (-1 : ℝ) ^ (∑ i : ι, k i) * basisMultiDeriv b k ρ (x - t) :=
    basisMultiDeriv_comp_const_sub b k (hρ.of_le (by simp)) x t
  simp_rw [hsub] at hpair
  have hpull : ∫ t : E, (((-1 : ℝ) ^ (∑ i : ι, k i) *
      basisMultiDeriv (A := ℝ) b k ρ (x - t) : ℝ) : ℂ) * u t =
      (-1 : ℂ) ^ (∑ i : ι, k i) * ∫ t : E, (basisMultiDeriv (A := ℝ) b k ρ (x - t) : ℂ) * u t := by
    rw [← integral_const_mul]
    refine integral_congr_ae (.of_forall fun t ↦ ?_)
    push_cast; ring
  rw [hpull, ← mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul] at hpair
  rw [← hpair, ← MeasureTheory.convolution_flip, MeasureTheory.convolution_def]
  refine integral_congr_ae (.of_forall fun t ↦ ?_)
  simp [φx, Complex.real_smul]

/-- Fourier transform decay bound along any multi-index `k` for integrable functions with
integrable distributional `k`-th derivative `g`:
`(∏ i, |⟪b i, ξ⟫_ℝ| ^ k i) * ‖continuousFourierPhys u ξ‖ ≤ ∫ x, ‖g x‖`. -/
theorem prod_abs_inner_pow_mul_norm_continuousFourierPhys_le_of_distributional
    {b : OrthonormalBasis ι ℝ E} {u : E → ℂ} {k : ι → ℕ} {g : E → ℂ}
    (h : HasDistributionalMultiDeriv b u k g) (hu : Integrable u) (hg : Integrable g) (ξ : E) :
    (∏ i : ι, |⟪b i, ξ⟫_ℝ| ^ k i) * ‖continuousFourierPhys u ξ‖ ≤ ∫ x : E, ‖g x‖ := by
  let χ : ContDiffBump (0 : E) := ⟨1, 2, zero_lt_one, one_lt_two⟩
  let e : E → ℂ := fun y ↦ Complex.exp (-((⟪y, ξ⟫_ℝ : ℂ) * Complex.I))
  have he_cd : ContDiff ℝ ∞ e := by
    let L : E →L[ℝ] ℂ := -(Complex.I • (Complex.ofRealCLM.comp (innerSL ℝ ξ)))
    have hL : (fun y : E ↦ -((⟪y, ξ⟫_ℝ : ℂ) * Complex.I)) = L := by
      ext y; simp [L, real_inner_comm, mul_comm]
    have he_eq : e = Complex.exp ∘ L := by ext y; simp [e, ← hL]
    rw [he_eq]
    exact contDiff_exp.comp L.contDiff
  let n := ∑ i : ι, k i
  obtain ⟨B, -, hB⟩ := χ.hasCompactSupport.exists_bound_iteratedFDeriv_of_contDiff
    (χ.contDiff (n := n))
  have hB' : ∀ j ≤ n, ∀ y : E, ‖iteratedFDeriv ℝ j χ y‖ ≤ B := hB
  let ψ : ℝ → E → ℂ := fun R y ↦ (χ (R⁻¹ • y) : ℂ) * e y
  have hψ_cd (R : ℝ) : ContDiff ℝ ∞ (ψ R) :=
    (Complex.ofRealCLM.contDiff.comp (χ.contDiff.comp (contDiff_const_smul R⁻¹))).mul he_cd
  have hψ_cpt (R : ℝ) (hR : 1 ≤ R) : HasCompactSupport (ψ R) :=
    ((χ.hasCompactSupport.comp_smul
      (inv_ne_zero (zero_lt_one.trans_le hR).ne')).comp_left Complex.ofReal_zero).mul_right
  have hpair (R : ℝ) (hR : 1 ≤ R) :
      ∫ x : E, ψ R x * g x = (-1 : ℂ) ^ n * ∫ x : E, basisMultiDeriv b k (ψ R) x * u x :=
    h.complex_integral_eq (hψ_cd R) (hψ_cpt R hR)
  have hLHS : Tendsto (fun R : ℝ ↦ ∫ x : E, ψ R x * g x) atTop
      (𝓝 (continuousFourierPhys g ξ)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun x ↦ ‖g x‖)
      (.of_forall fun R ↦ ((hψ_cd R).continuous.aestronglyMeasurable.mul
        hg.aestronglyMeasurable))
      (eventually_ge_atTop 1 |>.mono fun R _ ↦ .of_forall fun x ↦ ?_) hg.norm ?_
    · rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg χ.nonneg]
      have h1 : χ (R⁻¹ • x) ≤ 1 := χ.le_one
      have h2 : ‖e x‖ = 1 := by simp [e, Complex.norm_exp]
      rw [h2, mul_one]
      exact mul_le_of_le_one_left (norm_nonneg _) h1
    · refine .of_forall fun x ↦ ?_
      have h1 : ∀ᶠ R : ℝ in atTop, χ (R⁻¹ • x) = 1 := by
        filter_upwards [eventually_gt_atTop ‖x‖] with R hR
        apply χ.one_of_mem_closedBall
        rw [mem_closedBall_zero_iff, norm_smul, norm_inv]
        rcases eq_or_ne ‖x‖ 0 with hx0 | hx0
        · simp [χ, hx0]
        · have hR0 : 0 < R := (norm_nonneg x).trans_lt hR
          rw [Real.norm_of_nonneg hR0.le, inv_mul_le_iff₀ hR0, mul_one]
          exact hR.le
      have hlim : Tendsto (fun R : ℝ ↦ (χ (R⁻¹ • x) : ℂ) * e x * g x) atTop
          (𝓝 (e x * g x)) := by
        refine Tendsto.congr' (h1.mono fun R hR ↦ by simp [hR]) tendsto_const_nhds
      simpa [ψ, mul_assoc] using hlim
  have hMe_bound : ∃ C : ℝ, ∀ j ≤ n, ∀ x : E, ‖iteratedFDeriv ℝ j e x‖ ≤ C := by
    refine ⟨(Finset.range (n + 1)).sup' ⟨0, Finset.mem_range.2 (Nat.succ_pos _)⟩
        (fun j ↦ ‖iteratedFDeriv ℝ j e 0‖), fun j hj x ↦ ?_⟩
    have he_trans : (fun y : E ↦ e (y + x)) = fun y : E ↦ e x * e y := by
      ext y
      dsimp only [e]
      rw [← Complex.exp_add]
      congr 1
      simp only [inner_add_left]
      push_cast
      ring
    have hd_trans : iteratedFDeriv ℝ j e x = e x • iteratedFDeriv ℝ j e 0 := by
      have h1 := iteratedFDeriv_comp_add_right (𝕜 := ℝ) (f := e) (n := j) x
      have h10 := h1 0
      simp only [zero_add] at h10
      have h2 : iteratedFDeriv ℝ j (fun y ↦ e x * e y) 0 = e x • iteratedFDeriv ℝ j e 0 := by
        change iteratedFDeriv ℝ j (e x • e) 0 = e x • iteratedFDeriv ℝ j e 0
        exact iteratedFDeriv_const_smul_apply (𝕜 := ℝ) (he_cd.of_le (by simp) |>.contDiffAt)
      rw [← h10, he_trans, h2]
    rw [hd_trans, norm_smul, show ‖e x‖ = 1 by simp [e, Complex.norm_exp], one_mul]
    exact Finset.le_sup' (fun j ↦ ‖iteratedFDeriv ℝ j e 0‖) (Finset.mem_range_succ_iff.2 hj)
  obtain ⟨Ce, hCe⟩ := hMe_bound
  let M : ℝ := ∑ j ∈ Finset.range (n + 1), (n.choose j : ℝ) * B * Ce
  have hRHS : Tendsto (fun R : ℝ ↦ (-1 : ℂ) ^ n * ∫ x : E, basisMultiDeriv b k (ψ R) x * u x)
      atTop (𝓝 ((-1 : ℂ) ^ n * ∫ x : E, basisMultiDeriv b k e x * u x)) := by
    refine tendsto_const_nhds.mul ?_
    refine tendsto_integral_filter_of_dominated_convergence (fun x ↦ M * ‖u x‖)
      (.of_forall fun R ↦ ((continuous_basisMultiDeriv b k ((hψ_cd R).of_le
        (by simp))).aestronglyMeasurable.mul hu.aestronglyMeasurable))
      ?_ (hu.norm.const_mul M) ?_
    · filter_upwards [eventually_ge_atTop 1] with R hR
      refine .of_forall fun x ↦ ?_
      rw [norm_mul]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      refine (norm_basisMultiDeriv_le b k (ψ R) x).trans ?_
      have hsmul : ψ R = fun y ↦ χ (R⁻¹ • y) • e y := by
        ext y; simp [ψ, Complex.real_smul]
      rw [hsmul]
      refine (norm_iteratedFDeriv_smul_le (χ.contDiff.comp (contDiff_const_smul R⁻¹)) he_cd x
        (mod_cast le_top)).trans ?_
      refine Finset.sum_le_sum fun j hj ↦ ?_
      have hj' : j ≤ n := Finset.mem_range_succ_iff.mp hj
      have hχ_bd : ‖iteratedFDeriv ℝ j (fun y ↦ χ (R⁻¹ • y)) x‖ ≤ B := by
        simpa using TauCeti.norm_iteratedFDeriv_comp_inv_smul_sub_const_le_add_norm
          (hB' j hj') hR 0 x
      have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB' 0 (Nat.zero_le _) 0)
      have hCe0 : 0 ≤ Ce := (norm_nonneg _).trans (hCe 0 (Nat.zero_le _) 0)
      have he_bd : ‖iteratedFDeriv ℝ (n - j) e x‖ ≤ Ce := hCe (n - j) (Nat.sub_le n j) x
      exact mul_le_mul (mul_le_mul_of_nonneg_left hχ_bd (by positivity)) he_bd
        (norm_nonneg _) (by positivity)
    · refine .of_forall fun x ↦ ?_
      have hev : ∀ᶠ R : ℝ in atTop, ψ R =ᶠ[𝓝 x] e := by
        filter_upwards [eventually_gt_atTop (‖x‖ + 2)] with R hR
        have hR0 : 0 < R := by linarith [norm_nonneg x]
        filter_upwards [Metric.ball_mem_nhds x one_pos] with y hy
        have hy_norm : ‖y‖ ≤ ‖x‖ + 1 := by
          have := norm_le_norm_add_norm_sub' y x
          rw [← dist_eq_norm] at this
          linarith [Metric.mem_ball.mp hy]
        have hχ1 : χ (R⁻¹ • y) = 1 := by
          apply χ.one_of_mem_closedBall
          rw [mem_closedBall_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg hR0.le,
            inv_mul_le_iff₀ hR0, show χ.rIn = 1 from rfl, mul_one]
          linarith
        simp [ψ, hχ1]
      have hlim : ∀ᶠ R : ℝ in atTop, basisMultiDeriv b k (ψ R) x * u x =
          basisMultiDeriv b k e x * u x := by
        filter_upwards [hev] with R hR
        rw [basisMultiDeriv_def, basisMultiDeriv_def, (hR.iteratedFDeriv ℝ n).eq_of_nhds]
      exact tendsto_const_nhds.congr' (hlim.mono fun _ h ↦ h.symm)
  have heq : continuousFourierPhys g ξ =
      (-1 : ℂ) ^ n * ∫ x : E, basisMultiDeriv b k e x * u x :=
    tendsto_nhds_unique (hLHS.congr' (eventually_ge_atTop 1 |>.mono hpair)) hRHS
  have hchar : (-1 : ℂ) ^ n * ∫ x : E, basisMultiDeriv b k e x * u x =
      (∏ i : ι, (Complex.I * (⟪b i, ξ⟫_ℝ : ℂ)) ^ k i) * continuousFourierPhys u ξ := by
    have hbd (x : E) : basisMultiDeriv b k e x =
        (∏ i : ι, (-(Complex.I * (⟪b i, ξ⟫_ℝ : ℂ))) ^ k i) * e x :=
      basisMultiDeriv_cexp_neg_inner b k ξ x
    simp_rw [hbd, mul_assoc]
    rw [integral_const_mul, ← mul_assoc]
    congr 1
    have hn_prod : (-1 : ℂ) ^ n = ∏ i : ι, (-1 : ℂ) ^ k i := by
      simp [n, ← Finset.prod_pow_eq_pow_sum]
    rw [hn_prod, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    simp [← mul_pow]
  rw [hchar] at heq
  calc (∏ i : ι, |⟪b i, ξ⟫_ℝ| ^ k i) * ‖continuousFourierPhys u ξ‖
      = ‖(∏ i : ι, (Complex.I * (⟪b i, ξ⟫_ℝ : ℂ)) ^ k i) * continuousFourierPhys u ξ‖ := by
        rw [norm_mul, Complex.norm_prod]
        congr 1
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        simp
    _ = ‖continuousFourierPhys g ξ‖ := by rw [← heq]
    _ ≤ ∫ x : E, ‖g x‖ := norm_continuousFourierPhys_le_integral_norm g ξ

/-- Coordinate power Fourier decay bound for integrable distributional derivatives:
`|⟪b i, ξ⟫_ℝ| ^ m * ‖continuousFourierPhys u ξ‖ ≤ ∫ x, ‖g x‖`. -/
theorem abs_inner_pow_mul_norm_continuousFourierPhys_le_of_distributional [DecidableEq ι]
    {b : OrthonormalBasis ι ℝ E} {u : E → ℂ} {i : ι} {m : ℕ} {g : E → ℂ}
    (h : HasDistributionalMultiDeriv b u (Pi.single i m) g) (hu : Integrable u)
    (hg : Integrable g) (ξ : E) :
    |⟪b i, ξ⟫_ℝ| ^ m * ‖continuousFourierPhys u ξ‖ ≤ ∫ x : E, ‖g x‖ := by
  have hdec := prod_abs_inner_pow_mul_norm_continuousFourierPhys_le_of_distributional h hu hg ξ
  have hprod : (∏ j : ι, |⟪b j, ξ⟫_ℝ| ^ Pi.single i m j) = |⟪b i, ξ⟫_ℝ| ^ m := by
    rw [Finset.prod_eq_single i]
    · simp
    · intro j _ hj; simp [hj]
    · intro hi'; exact absurd (Finset.mem_univ i) hi'
  rwa [hprod] at hdec

end WeakMultiDeriv

end MeasureTheory
