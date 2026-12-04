/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumericalAnalysis.Quadrature.TensorBox.Basic

import Mathlib.Analysis.Calculus.AddTorsor.AffineMap
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.Taylor

/-!
# Anisotropic Tensor-Product Box Quadrature Error Bounds

This module defines canonical coordinate partial derivatives `Quadrature.coordDeriv` via
`Quadrature.coordBasisTuple`, establishes symmetry of higher Fréchet derivatives `iteratedFDeriv`
on open domains, proves multinomial multi-index fiber counting and radial Taylor remainder bounds
from the unit-cube center `c = (1/2, ..., 1/2)`, derives explicit and tensor Gauss–Legendre
anisotropic box quadrature error bounds scaling as `∏ i, h_i ^ (α_i + 1)`, and provides concrete
two-dimensional exactness, anisotropic scaling, midpoint quadratic error, and degree-`2 * k + 2`
sharpness results. All results are proved unconditionally under standard Lean axioms.

## Main definitions

* `Quadrature.coordBasisTuple`: canonical coordinate index tuple of length `∑ i, α i` with `α i`
  occurrences of coordinate `i : Fin d`.
* `Quadrature.coordDeriv`: coordinate partial derivative `D^α f(y)` obtained by evaluating
  `iteratedFDeriv ℝ (∑ i, α i) f y` on the standard Euclidean basis vectors indexed by
  `Quadrature.coordBasisTuple α`.

## Main results

* `Quadrature.anisotropic_box_quad_error_of_bound`: explicit anisotropic box quadrature error bound
  for any tensor-product quadrature rule on `[0, 1]` exact of degree `p` in every direction.
* `Quadrature.anisotropic_box_quad_error_gaussLegendre`: dimension-generic anisotropic error bound
  for tensor-product Gauss–Legendre rules with constant `C = (1 / 2 : ℝ) ^ p`.
* `Quadrature.boxGaussLegendreEval_fin_two_exact_witness`,
  `Quadrature.boxGaussLegendreEval_fin_two_anisotropic_scaling_witness`,
  `Quadrature.boxGaussLegendreEval_fin_two_zero_quadratic_error`,
  `Quadrature.exists_not_exact_boxGaussLegendreEval_fin_two`: concrete `d = 2` exactness,
  anisotropic `O(h₂ ^ (2 * k + 3))` scaling, midpoint error `h₂ ^ 3 / 12`, and degree-`2 * k + 2`
  sharpness results on `(0, 1) × (0, h₂)`.

## References

* S. C. Brenner and L. R. Scott, *The Mathematical Theory of Finite Element Methods*, 3rd ed.,
  Springer, New York, 2008, `doi:10.1007/978-0-387-75934-0`, ISBN `978-0-387-75933-3`.
* P. J. Davis and P. Rabinowitz, *Methods of Numerical Integration*, 2nd ed., Academic Press, 1984,
  `doi:10.1016/c2013-0-10566-1`, ISBN `978-0-12-206360-2`.
* T. Gerstner and M. Griebel, *Dimension-Adaptive Tensor-Product Quadrature*, Computing **71**
  (2003), no. 1, 65–87, `doi:10.1007/s00607-003-0015-5`.
-/

public section

open MeasureTheory
open scoped ContDiff

namespace Quadrature

/-! ### Coordinate partial derivatives and anisotropic box quadrature error bounds -/

section AnisotropicError

/-- Canonical coordinate index tuple of length `∑ i, α i` with `α i` occurrences of coordinate
`i : Fin d`. -/
@[expose] def coordBasisTuple {d : ℕ} (α : Fin d → ℕ) : Fin (∑ i : Fin d, α i) → Fin d :=
  fun j ↦ (finSigmaFinEquiv.symm j).1

/-- Definitional unfolding of `coordBasisTuple`. -/
theorem coordBasisTuple_def {d : ℕ} (α : Fin d → ℕ) :
    coordBasisTuple α = fun j ↦ (finSigmaFinEquiv.symm j).1 := rfl

/-- Evaluation of `coordBasisTuple α` at index `j`. -/
@[simp, grind =]
theorem coordBasisTuple_apply {d : ℕ} (α : Fin d → ℕ) (j : Fin (∑ i : Fin d, α i)) :
    coordBasisTuple α j = (finSigmaFinEquiv.symm j).1 := rfl

/-- Coordinate partial derivative `D^α f(y)` obtained by evaluating
`iteratedFDeriv ℝ (∑ i, α i) f y` on `coordBasisTuple α`. -/
@[expose] noncomputable def coordDeriv {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (α : Fin d → ℕ)
    (y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  iteratedFDeriv ℝ (∑ i : Fin d, α i) f y
    (fun j ↦ EuclideanSpace.basisFun (Fin d) ℝ (coordBasisTuple α j))

/-- Definitional unfolding of `coordDeriv`. -/
theorem coordDeriv_def {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (α : Fin d → ℕ) :
    coordDeriv f α = fun y ↦ iteratedFDeriv ℝ (∑ i : Fin d, α i) f y
      (fun j ↦ EuclideanSpace.basisFun (Fin d) ℝ (coordBasisTuple α j)) := rfl

/-- Evaluation of `coordDeriv f α` at a point `y`. -/
@[simp, grind =]
theorem coordDeriv_apply {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (α : Fin d → ℕ)
    (y : EuclideanSpace ℝ (Fin d)) :
    coordDeriv f α y = iteratedFDeriv ℝ (∑ i : Fin d, α i) f y
      (fun j ↦ EuclideanSpace.basisFun (Fin d) ℝ (coordBasisTuple α j)) := rfl

private lemma card_filter_coordBasisTuple {d : ℕ} (α : Fin d → ℕ) (i : Fin d) :
    (Finset.univ.filter (fun j : Fin (∑ k : Fin d, α k) ↦ coordBasisTuple α j = i)).card =
      α i := by
  let S₁ := Finset.univ.filter (fun j : Fin (∑ k : Fin d, α k) ↦ coordBasisTuple α j = i)
  let S₂ := Finset.univ.filter (fun p : (k : Fin d) × Fin (α k) ↦ p.1 = i)
  have h12 : S₁.card = S₂.card :=
    Finset.card_bij (fun j _ ↦ finSigmaFinEquiv.symm j)
      (fun _ hj ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩)
      (fun _ _ _ _ h ↦ finSigmaFinEquiv.symm.injective h)
      (fun p hp ↦ ⟨finSigmaFinEquiv p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        simpa [coordBasisTuple] using (Finset.mem_filter.mp hp).2⟩, by simp⟩)
  let fEmb : Fin (α i) ↪ (k : Fin d) × Fin (α k) :=
    ⟨fun k ↦ ⟨i, k⟩, fun _ _ h ↦ by cases h; rfl⟩
  have h23 : S₂ = Finset.univ.map fEmb := by
    ext ⟨a, b⟩
    simp only [S₂, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, fEmb]
    exact ⟨fun ha ↦ ⟨ha ▸ b, by subst ha; rfl⟩, fun ⟨_, hk⟩ ↦ by cases hk; rfl⟩
  rw [h12, h23, Finset.card_map, Finset.card_univ, Fintype.card_fin]

private def liftPerm {m : ℕ} (τ : Equiv.Perm (Fin (m + 1))) : Equiv.Perm (Fin (m + 2)) where
  toFun := Fin.cases 0 fun j ↦ (τ j).succ
  invFun := Fin.cases 0 fun j ↦ (τ.symm j).succ
  left_inv i := by cases i using Fin.cases with | zero => rfl | succ j => simp
  right_inv i := by cases i using Fin.cases with | zero => rfl | succ j => simp

private lemma iteratedFDeriv_swap01 {d m : ℕ} {U : Set (EuclideanSpace ℝ (Fin d))}
    (hU : IsOpen U) {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiffOn ℝ (m + 2) f U)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ U) (w : Fin (m + 2) → EuclideanSpace ℝ (Fin d)) :
    iteratedFDeriv ℝ (m + 2) f x (w ∘ Equiv.swap 0 1) = iteratedFDeriv ℝ (m + 2) f x w := by
  let u : Fin m → EuclideanSpace ℝ (Fin d) := fun i ↦ w i.succ.succ
  let g : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ iteratedFDeriv ℝ m f y u
  have hg_cd : ContDiffAt ℝ 2 g x :=
    (ContinuousMultilinearMap.apply ℝ (fun _ : Fin m ↦ EuclideanSpace ℝ (Fin d)) ℝ u
      ).contDiff.contDiffAt.comp x
      ((hf.contDiffAt (hU.mem_nhds hx)).iteratedFDeriv_right (by norm_cast; omega))
  have hstep : ∀ a b : EuclideanSpace ℝ (Fin d),
      iteratedFDeriv ℝ (m + 2) f x (Fin.cons a (Fin.cons b u)) = fderiv ℝ (fderiv ℝ g) x a b := by
    intro a b
    have hdiff1 : DifferentiableAt ℝ (iteratedFDeriv ℝ (m + 1) f) x :=
      (hf.contDiffAt (hU.mem_nhds hx)).differentiableAt_iteratedFDeriv
        (m := m + 1) (by exact_mod_cast Nat.lt_succ_self (m + 1))
    rw [hdiff1.iteratedFDeriv_succ_apply_left', Fin.cons_zero, Fin.tail_cons]
    have hev : (fun y ↦ iteratedFDeriv ℝ (m + 1) f y (Fin.cons b u)) =ᶠ[nhds x]
        (fun y ↦ fderiv ℝ g y b) := by
      filter_upwards [hU.mem_nhds hx] with y hy
      have hdiff0 : DifferentiableAt ℝ (iteratedFDeriv ℝ m f) y :=
        (hf.contDiffAt (hU.mem_nhds hy)).differentiableAt_iteratedFDeriv
          (m := m) (by exact_mod_cast (by omega : m < m + 2))
      rw [hdiff0.iteratedFDeriv_succ_apply_left', Fin.cons_zero, Fin.tail_cons]
    rw [hev.fderiv_eq, fderiv_clm_apply
      ((hg_cd.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero)
      (differentiableAt_const b)]
    simp
  have hw : w = Fin.cons (w 0) (Fin.cons (w 1) u) := by
    ext i; refine Fin.cases rfl (fun j ↦ Fin.cases rfl (fun _ ↦ rfl) j) i
  have hw' : w ∘ Equiv.swap 0 1 = Fin.cons (w 1) (Fin.cons (w 0) u) := by
    ext i; cases i using Fin.cases with
    | zero => simp
    | succ j => cases j using Fin.cases with
      | zero => simp
      | succ k =>
        have hne0 : k.succ.succ ≠ (0 : Fin (m + 2)) := Fin.succ_ne_zero _
        have hne1 : k.succ.succ ≠ (1 : Fin (m + 2)) :=
          fun h ↦ Fin.succ_ne_zero k (Fin.succ_injective _ h)
        rw [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne hne0 hne1]; rfl
  rw [hw', hstep (w 1) (w 0), (hg_cd.isSymmSndFDerivAt (by simp)) (w 1) (w 0),
    ← hstep (w 0) (w 1), ← hw]

private lemma iteratedFDeriv_comp_perm_of_contDiffOn {d : ℕ} {U : Set (EuclideanSpace ℝ (Fin d))}
    (hU : IsOpen U) {f : EuclideanSpace ℝ (Fin d) → ℝ} :
    ∀ {m : ℕ}, ContDiffOn ℝ m f U → ∀ {x : EuclideanSpace ℝ (Fin d)}, x ∈ U →
      ∀ (σ : Equiv.Perm (Fin m)) (v : Fin m → EuclideanSpace ℝ (Fin d)),
        iteratedFDeriv ℝ m f x (v ∘ σ) = iteratedFDeriv ℝ m f x v
  | 0, _, _, _, _, _ => by congr 1; ext i; exact Fin.elim0 i
  | 1, _, _, _, σ, _ => by congr 1; ext i; fin_cases i; simp [Subsingleton.elim (σ 0) 0]
  | m + 2, hf, x, hx, σ, v => by
    -- Step 1: Invariance under permutations fixing index `0` via induction on order `m + 1`.
    have htail : ∀ (τ : Equiv.Perm (Fin (m + 1))) (w : Fin (m + 2) → EuclideanSpace ℝ (Fin d)),
        iteratedFDeriv ℝ (m + 2) f x (w ∘ liftPerm τ) = iteratedFDeriv ℝ (m + 2) f x w := by
      intro τ w
      have hcons : w ∘ liftPerm τ = Fin.cons (w 0) ((Fin.tail w) ∘ τ) := by
        ext i; cases i using Fin.cases with
        | zero => rfl
        | succ j => rfl
      have hdiff : DifferentiableAt ℝ (iteratedFDeriv ℝ (m + 1) f) x :=
        (hf.contDiffAt (hU.mem_nhds hx)).differentiableAt_iteratedFDeriv
          (m := m + 1) (by exact_mod_cast Nat.lt_succ_self (m + 1))
      have hev : (fun y ↦ iteratedFDeriv ℝ (m + 1) f y ((Fin.tail w) ∘ τ)) =ᶠ[nhds x]
          (fun y ↦ iteratedFDeriv ℝ (m + 1) f y (Fin.tail w)) := by
        filter_upwards [hU.mem_nhds hx] with y hy
        exact iteratedFDeriv_comp_perm_of_contDiffOn hU
          (hf.of_le (by exact_mod_cast Nat.le_succ (m + 1))) hy τ (Fin.tail w)
      rw [hcons, hdiff.iteratedFDeriv_succ_apply_left', hdiff.iteratedFDeriv_succ_apply_left']
      simp only [Fin.cons_zero, Fin.tail_cons]; rw [hev.fderiv_eq]
    -- Step 2: Invariance under transpositions swapping `0` with `b'.succ` via conjugation.
    have hswap0 : ∀ (b' : Fin (m + 1)) (w : Fin (m + 2) → EuclideanSpace ℝ (Fin d)),
        iteratedFDeriv ℝ (m + 2) f x (w ∘ Equiv.swap 0 b'.succ) =
          iteratedFDeriv ℝ (m + 2) f x w := by
      intro b' w
      by_cases hb0 : b' = 0
      · subst hb0; exact iteratedFDeriv_swap01 hU hf hx w
      · let ρ := liftPerm (Equiv.swap (0 : Fin (m + 1)) b')
        have hρ0 : ρ 0 = 0 := rfl
        have hρ1 : ρ 1 = b'.succ := by
          change (Equiv.swap (0 : Fin (m + 1)) b' 0).succ = b'.succ; simp
        have hρb : ρ b'.succ = 1 := by
          change (Equiv.swap (0 : Fin (m + 1)) b' b').succ = Fin.succ 0; simp
        have hcomp : Equiv.swap 0 b'.succ = ρ * Equiv.swap 0 1 * ρ := by
          refine Equiv.ext fun i ↦ ?_; simp only [Equiv.Perm.coe_mul, Function.comp_apply]
          cases i using Fin.cases with
          | zero => rw [Equiv.swap_apply_left, hρ0, Equiv.swap_apply_left, hρ1]
          | succ j =>
            by_cases hj0 : j = 0
            · have hEq : j.succ = (1 : Fin (m + 2)) := Fin.ext (by simp [hj0])
              have h10 : (1 : Fin (m + 2)) ≠ 0 := Fin.ne_of_val_ne (by simp)
              have h1b : (1 : Fin (m + 2)) ≠ b'.succ := fun h ↦ hb0 (Fin.ext (by
                simpa using (congrArg Fin.val h).symm))
              rw [hEq, Equiv.swap_apply_of_ne_of_ne h10 h1b, hρ1,
                Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _) h1b.symm, hρb]
            · by_cases hjb : j = b'
              · subst hjb; rw [Equiv.swap_apply_right, hρb, Equiv.swap_apply_right, hρ0]
              · have hj1 : j.succ ≠ 1 := fun h ↦ hj0 (Fin.succ_injective _ h)
                have hjb' : j.succ ≠ b'.succ := fun h ↦ hjb (Fin.succ_injective _ h)
                have hρj : ρ j.succ = j.succ := by
                  change (Equiv.swap (0 : Fin (m + 1)) b' j).succ = j.succ
                  rw [Equiv.swap_apply_of_ne_of_ne hj0 hjb]
                rw [Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _) hjb',
                  hρj, Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _) hj1, hρj]
        rw [hcomp]; change iteratedFDeriv ℝ (m + 2) f x (((w ∘ ρ) ∘ Equiv.swap 0 1) ∘ ρ) = _
        rw [htail, iteratedFDeriv_swap01 hU hf hx, htail]
    -- Step 3: Extend to arbitrary transpositions and conclude by swap induction on `σ`.
    have hswap : ∀ (a b : Fin (m + 2)) (w : Fin (m + 2) → EuclideanSpace ℝ (Fin d)),
        iteratedFDeriv ℝ (m + 2) f x (w ∘ Equiv.swap a b) = iteratedFDeriv ℝ (m + 2) f x w := by
      intro a b w; cases a using Fin.cases with
      | zero => cases b using Fin.cases with
        | zero => simp | succ b' => exact hswap0 b' w
      | succ a' => cases b using Fin.cases with
        | zero => rw [Equiv.swap_comm]; exact hswap0 a' w
        | succ b' =>
          have hcomp : Equiv.swap a'.succ b'.succ = liftPerm (Equiv.swap a' b') := by
            refine Equiv.ext fun i ↦ ?_; cases i using Fin.cases with
            | zero =>
              rw [Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _).symm
                (Fin.succ_ne_zero _).symm]; rfl
            | succ j =>
              change (Equiv.swap a'.succ b'.succ) j.succ = (Equiv.swap a' b' j).succ
              exact (Function.Injective.map_swap (Fin.succ_injective (m + 1)) a' b' j).symm
          rw [hcomp, htail]
    induction σ using Equiv.Perm.swap_induction_on generalizing v with
    | one => rfl
    | swap_mul ρ a b _ ih => exact (ih (v ∘ Equiv.swap a b)).trans (hswap a b v)

private lemma iteratedFDeriv_eq_coordDeriv_of_counts {d m : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U) {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ContDiffOn ℝ m f U) {y : EuclideanSpace ℝ (Fin d)} (hy : y ∈ U)
    {idx : Fin m → Fin d} {α : Fin d → ℕ}
    (hcnt : ∀ i, (Finset.univ.filter (fun j : Fin m ↦ idx j = i)).card = α i) :
    iteratedFDeriv ℝ m f y (fun j ↦ EuclideanSpace.basisFun (Fin d) ℝ (idx j)) =
      coordDeriv f α y := by
  have hsum : ∑ i : Fin d, α i = m := by
    calc ∑ i : Fin d, α i
        = ∑ i : Fin d, (Finset.univ.filter (fun j : Fin m ↦ idx j = i)).card :=
          Finset.sum_congr rfl fun i _ ↦ (hcnt i).symm
      _ = m := by
        simpa [Fintype.card_fin] using
          Finset.sum_card_fiberwise_eq_card_filter (s := Finset.univ) (t := Finset.univ)
            (g := idx)
  subst hsum
  have hfib : ∀ i : Fin d, Fintype.card {j : Fin (∑ k, α k) // idx j = i} =
      Fintype.card {j : Fin (∑ k, α k) // coordBasisTuple α j = i} := fun i ↦ by
    rw [Fintype.card_subtype, Fintype.card_subtype, hcnt i, card_filter_coordBasisTuple]
  let eFib : (i : Fin d) → {j : Fin (∑ k, α k) // idx j = i} ≃
      {j : Fin (∑ k, α k) // coordBasisTuple α j = i} := fun i ↦ Fintype.equivOfCardEq (hfib i)
  let σ : Equiv.Perm (Fin (∑ k, α k)) :=
    ((Equiv.sigmaFiberEquiv idx).symm.trans (Equiv.sigmaCongrRight eFib)).trans
      (Equiv.sigmaFiberEquiv (coordBasisTuple α))
  have hfun : (fun j ↦ EuclideanSpace.basisFun (Fin d) ℝ (idx j)) =
      (fun j ↦ EuclideanSpace.basisFun (Fin d) ℝ (coordBasisTuple α j)) ∘ σ := by
    funext j
    have hidx : coordBasisTuple α (σ j) = idx j :=
      (eFib ((Equiv.sigmaFiberEquiv idx).symm j).1 ((Equiv.sigmaFiberEquiv idx).symm j).2).2.trans
        ((Equiv.sigmaFiberEquiv idx).symm j).2.2.symm
    exact congrArg (EuclideanSpace.basisFun (Fin d) ℝ) hidx.symm
  rw [coordDeriv_apply, hfun]
  exact iteratedFDeriv_comp_perm_of_contDiffOn hU hf hy σ _

private lemma prod_comp_eq_prod_pow_counts {R : Type*} [CommMonoid R] {d m : ℕ}
    (idx : Fin m → Fin d) (f : Fin d → R) :
    ∏ j : Fin m, f (idx j) =
      ∏ i : Fin d, f i ^ (Finset.univ.filter (fun j : Fin m ↦ idx j = i)).card := by
  rw [← Finset.prod_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ) (g := idx)
    (fun _ _ ↦ Finset.mem_univ _)]
  exact Finset.prod_congr rfl fun i _ ↦ by
    rw [Finset.prod_congr rfl fun j hj ↦ by rw [(Finset.mem_filter.mp hj).2], Finset.prod_const]

private lemma card_filter_counts_eq_multinomial (d m : ℕ) (α : Fin d → ℕ)
    (hsum : ∑ i : Fin d, α i = m) :
    (Finset.univ.filter (fun idx : Fin m → Fin d ↦
      (fun i ↦ (Finset.univ.filter (fun j ↦ idx j = i)).card) = α)).card =
      Nat.multinomial Finset.univ α := by
  let β : Fin d →₀ ℕ := Finsupp.equivFunOnFinite.symm α
  let P : MvPolynomial (Fin d) ℕ := (∑ i : Fin d, MvPolynomial.X i) ^ m
  have hP1 : P.coeff β = (Finset.univ.filter (fun idx : Fin m → Fin d ↦
      (fun i ↦ (Finset.univ.filter (fun j ↦ idx j = i)).card) = α)).card := by
    rw [show P = ∑ idx : Fin m → Fin d, ∏ j : Fin m, MvPolynomial.X (idx j) from
      Fintype.sum_pow _ m, MvPolynomial.coeff_sum, Finset.card_eq_sum_ones, Finset.sum_filter]
    refine Finset.sum_congr rfl fun idx _ ↦ ?_
    let c : Fin d → ℕ := fun i ↦ (Finset.univ.filter (fun j : Fin m ↦ idx j = i)).card
    have hEq : (β = Finsupp.indicator Finset.univ (fun i _ ↦ c i)) ↔ c = α := by
      simp [β, Finsupp.ext_iff, funext_iff, eq_comm]
    rw [prod_comp_eq_prod_pow_counts idx (fun i ↦ (MvPolynomial.X i : MvPolynomial (Fin d) ℕ)),
      MvPolynomial.coeff_prod_X_pow]; simp [hEq, c]
  have hP2 : P.coeff β = Nat.multinomial Finset.univ α := by
    rw [show P = ∑ γ ∈ Finset.piAntidiag Finset.univ m,
        MvPolynomial.C (Nat.multinomial Finset.univ γ) * ∏ i : Fin d, MvPolynomial.X i ^ γ i from by
      simpa using Finset.sum_pow_eq_sum_piAntidiag Finset.univ
        (fun i ↦ (MvPolynomial.X i : MvPolynomial (Fin d) ℕ)) m,
      MvPolynomial.coeff_sum, Finset.sum_eq_single α]
    · simp_rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_prod_X_pow]
      have hEq : β = Finsupp.indicator Finset.univ (fun i _ ↦ α i) := by ext i; simp [β]
      simp [hEq]
    · intro γ _ hne
      rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_prod_X_pow]
      have hneq : β ≠ Finsupp.indicator Finset.univ (fun i _ ↦ γ i) := fun h ↦ hne (by
        ext i; have hi := DFunLike.congr_fun h i; simpa [β] using hi.symm)
      simp [hneq]
    · intro hnot
      exact absurd (Finset.mem_piAntidiag.mpr ⟨hsum, fun _ _ ↦ Finset.mem_univ _⟩) hnot
  exact hP1.symm.trans hP2

private lemma multilinear_diag_mem_totalDegreePolySubmodule {d m : ℕ}
    (A : ContinuousMultilinearMap ℝ (fun _ : Fin m ↦ EuclideanSpace ℝ (Fin d)) ℝ) :
    (fun x : EuclideanSpace ℝ (Fin d) ↦ A (fun _ ↦ x)) ∈
      FiniteElement.totalDegreePolySubmodule d m := by
  let e := EuclideanSpace.basisFun (Fin d) ℝ
  have hexp : (fun x : EuclideanSpace ℝ (Fin d) ↦ A (fun _ ↦ x)) =
      ∑ idx : Fin m → Fin d, (A (fun j ↦ e (idx j))) •
        FiniteElement.monomialFun (fun i ↦ (Finset.univ.filter (fun j ↦ idx j = i)).card) := by
    ext x
    have hx : (fun _ : Fin m ↦ x) = fun _ : Fin m ↦ ∑ i : Fin d, x i • e i := by
      funext _; exact (e.sum_repr x).symm
    change A.toMultilinearMap (fun _ : Fin m ↦ x) = _
    rw [hx, A.toMultilinearMap.map_sum]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ContinuousMultilinearMap.coe_coe]
    refine Finset.sum_congr rfl fun idx _ ↦ ?_
    rw [A.map_smul_univ, mul_comm, FiniteElement.monomialFun_def,
      prod_comp_eq_prod_pow_counts idx (fun i ↦ x i)]; rfl
  rw [hexp]
  refine Submodule.sum_mem _ fun idx _ ↦ Submodule.smul_mem _ _
    (FiniteElement.monomialFun_mem_totalDegreePolySubmodule ?_)
  simpa [Fintype.card_fin] using (Finset.sum_card_fiberwise_eq_card_filter
    (s := Finset.univ) (t := Finset.univ) (g := idx)).le

private lemma iteratedFDerivWithin_comp_continuousAffineMap_of_isOpen
    {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    {U : Set E₂} (hU : IsOpen U) {g : E₂ → ℝ} {n : ℕ} (hg : ContDiffOn ℝ n g U)
    (A : E₁ →ᴬ[ℝ] E₂) {s : Set E₁} (hs_sub : Set.MapsTo A s U) (hs_uniq : UniqueDiffOn ℝ s)
    {k : ℕ} (hk : k ≤ n) {t : E₁} (ht : t ∈ s) :
    iteratedFDerivWithin ℝ k (g ∘ A) s t =
      (iteratedFDeriv ℝ k g (A t)).compContinuousLinearMap fun _ ↦ A.contLinear := by
  have hft : HasFTaylorSeriesUpToOn k g (ftaylorSeriesWithin ℝ g U) U :=
    (hg.of_le (by exact_mod_cast hk)).ftaylorSeriesWithin hU.uniqueDiffOn
  have hcomp := (hft.comp_continuousAffineMap A).mono hs_sub
  rw [← hcomp.eq_iteratedFDerivWithin_of_uniqueDiffOn le_rfl hs_uniq ht]
  change (iteratedFDerivWithin ℝ k g U (A t)).compContinuousLinearMap _ = _
  rw [iteratedFDerivWithin_of_isOpen k hU (hs_sub ht)]

private lemma radial_segment_mem_openBox_zero_one {d : ℕ} {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ TauCeti.PDE.closedBox 0 1) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    WithLp.toLp 2 (fun _ : Fin d ↦ (1 / 2 : ℝ)) +
        t • (x - WithLp.toLp 2 (fun _ : Fin d ↦ (1 / 2 : ℝ))) ∈
      FiniteElement.openBox (0 : Fin d → ℝ) 1 := by
  rw [FiniteElement.mem_openBox_iff]; intro i
  have hxi := (TauCeti.PDE.mem_closedBox.mp hx) i
  simp only [Pi.zero_apply, Pi.one_apply] at hxi
  change (0 : ℝ) < 1 / 2 + t * (x i - 1 / 2) ∧ 1 / 2 + t * (x i - 1 / 2) < 1
  exact ⟨by nlinarith, by nlinarith⟩

private lemma boxAffineMap_contLinear_basis {d : ℕ} (a h : Fin d → ℝ) (i : Fin d) :
    (FiniteElement.boxAffineMap a (a + h)).contLinear (EuclideanSpace.basisFun (Fin d) ℝ i) =
      h i • EuclideanSpace.basisFun (Fin d) ℝ i := by
  ext k; let F := FiniteElement.boxAffineMap a (a + h)
  have hadd := F.map_vadd (0 : EuclideanSpace ℝ (Fin d)) (EuclideanSpace.basisFun (Fin d) ℝ i)
  rw [vadd_eq_add, add_zero, vadd_eq_add] at hadd
  rw [eq_sub_of_add_eq hadd.symm, PiLp.sub_apply, FiniteElement.boxAffineMap_apply,
    FiniteElement.boxAffineMap_apply]
  simp only [Pi.add_apply, add_sub_cancel_left, PiLp.zero_apply, mul_zero, add_zero,
    PiLp.smul_apply, smul_eq_mul, EuclideanSpace.basisFun_apply]
  by_cases hki : k = i <;> simp [hki]

private lemma radial_taylor_poly_mem_totalDegreePolySubmodule {d p : ℕ}
    (g : EuclideanSpace ℝ (Fin d) → ℝ) (c : EuclideanSpace ℝ (Fin d)) (r : ℝ) :
    (fun x : EuclideanSpace ℝ (Fin d) ↦ ∑ k ∈ Finset.range (p + 1),
      ((k.factorial : ℝ)⁻¹ * r ^ k) * iteratedFDeriv ℝ k g c (fun _ ↦ x - c)) ∈
      FiniteElement.totalDegreePolySubmodule d p := by
  rw [show (fun x : EuclideanSpace ℝ (Fin d) ↦ ∑ k ∈ Finset.range (p + 1),
      ((k.factorial : ℝ)⁻¹ * r ^ k) * iteratedFDeriv ℝ k g c (fun _ ↦ x - c)) =
      ∑ k ∈ Finset.range (p + 1), ((k.factorial : ℝ)⁻¹ * r ^ k) •
        (fun x ↦ iteratedFDeriv ℝ k g c (fun _ ↦ x - c)) by ext x; simp]
  refine Submodule.sum_mem _ fun k hk ↦ (FiniteElement.totalDegreePolySubmodule d p).smul_mem _ ?_
  have hdiag := FiniteElement.totalDegreePolySubmodule_mono
    (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
    (multilinear_diag_mem_totalDegreePolySubmodule (iteratedFDeriv ℝ k g c))
  have haff : (fun x : EuclideanSpace ℝ (Fin d) ↦ iteratedFDeriv ℝ k g c (fun _ ↦ x - c)) =
      fun x ↦ iteratedFDeriv ℝ k g c (fun _ ↦ WithLp.toLp 2 (fun i ↦ (-c i) + 1 * x i)) := by
    ext x; congr 1; funext _; ext i; simp [sub_eq_add_neg, add_comm]
  rw [haff]
  exact FiniteElement.comp_axisAffine_mem_totalDegreePolySubmodule (-fun i ↦ c i) 1 hdiag

private lemma radial_taylor_lagrange_eval {d p : ℕ}
    {g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hg_cd : ContDiffOn ℝ (p + 1) g (FiniteElement.openBox (0 : Fin d → ℝ) 1))
    {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ TauCeti.PDE.closedBox 0 1) :
    let c : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (fun _ ↦ (1 / 2 : ℝ))
    ∃ θ ∈ Set.Ioo 0 r,
      g (c + r • (x - c)) - ∑ k ∈ Finset.range (p + 1),
          ((k.factorial : ℝ)⁻¹ * r ^ k) * iteratedFDeriv ℝ k g c (fun _ ↦ x - c) =
        iteratedFDeriv ℝ (p + 1) g (c + θ • (x - c)) (fun _ ↦ x - c) *
          r ^ (p + 1) / ((p + 1).factorial : ℝ) := by
  intro c
  let Q₀ := (FiniteElement.openBox (0 : Fin d → ℝ) 1 : Set (EuclideanSpace ℝ (Fin d)))
  let L : ℝ →ᴬ[ℝ] EuclideanSpace ℝ (Fin d) :=
    ((ContinuousLinearMap.id ℝ ℝ).smulRight (x - c)).toContinuousAffineMap +ᵥ
      ContinuousAffineMap.const ℝ ℝ c
  have hL_apply : ∀ t : ℝ, L t = c + t • (x - c) := fun t ↦ add_comm _ _
  have hL_lin : L.contLinear 1 = x - c := by
    have hadd := L.map_vadd (0 : ℝ) (1 : ℝ)
    rw [vadd_eq_add, add_zero, hL_apply 1, hL_apply 0, zero_smul, add_zero, one_smul,
      vadd_eq_add, add_comm c (x - c)] at hadd
    exact add_right_cancel hadd.symm
  have hL_maps : Set.MapsTo L (Set.Icc 0 r) Q₀ := fun t ht ↦ by
    rw [hL_apply]; exact radial_segment_mem_openBox_zero_one hx ht.1 (ht.2.trans_lt hr1)
  have hφ_cd : ContDiffOn ℝ (p + 1) (g ∘ L) (Set.Icc 0 r) :=
    hg_cd.comp L.contDiff.contDiffOn hL_maps
  have hderiv_eq : ∀ k ≤ p + 1, ∀ t ∈ Set.Icc 0 r,
      iteratedDerivWithin k (g ∘ L) (Set.Icc 0 r) t =
        iteratedFDeriv ℝ k g (L t) (fun _ ↦ x - c) := fun k hk t ht ↦ by
    rw [iteratedDerivWithin_eq_iteratedFDerivWithin,
      iteratedFDerivWithin_comp_continuousAffineMap_of_isOpen (FiniteElement.openBox 0 1).isOpen
        hg_cd L hL_maps (uniqueDiffOn_Icc hr0) hk ht]
    simp [hL_lin]
  have hP_eq : taylorWithinEval (g ∘ L) p (Set.Icc 0 r) 0 r = ∑ k ∈ Finset.range (p + 1),
      ((k.factorial : ℝ)⁻¹ * r ^ k) * iteratedFDeriv ℝ k g c (fun _ ↦ x - c) := by
    rw [taylor_within_apply]; refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk_le : k ≤ p + 1 := (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)).trans (Nat.le_succ p)
    rw [smul_eq_mul, sub_zero, hderiv_eq k hk_le 0 (Set.left_mem_Icc.mpr hr0.le), hL_apply 0,
      zero_smul, add_zero]
  have hdiff_on : DifferentiableOn ℝ (iteratedDerivWithin p (g ∘ L) (Set.uIcc 0 r))
      (Set.uIoo 0 r) := by
    rw [Set.uIcc_of_le hr0.le, Set.uIoo_of_le hr0.le]
    exact (hφ_cd.differentiableOn_iteratedDerivWithin (by exact_mod_cast Nat.lt_succ_self p)
      (uniqueDiffOn_Icc hr0)).mono Set.Ioo_subset_Icc_self
  obtain ⟨θ, hθ_mem, hθ_eq⟩ := taylor_mean_remainder_lagrange hr0.ne
    (by rw [Set.uIcc_of_le hr0.le]; exact hφ_cd.of_succ) hdiff_on
  rw [Set.uIcc_of_le hr0.le] at hθ_eq; rw [Set.uIoo_of_le hr0.le] at hθ_mem
  refine ⟨θ, hθ_mem, ?_⟩
  rw [← hP_eq, show g (c + r • (x - c)) = (g ∘ L) r from congrArg g (hL_apply r).symm,
    hθ_eq, sub_zero, hderiv_eq (p + 1) le_rfl θ (Set.Ioo_subset_Icc_self hθ_mem), hL_apply θ]

private lemma radial_taylor_remainder_bound {d p : ℕ} {a h : Fin d → ℝ} (hh : ∀ i, 0 < h i)
    {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_cd : ContDiffOn ℝ (p + 1) f (FiniteElement.openBox a (a + h)))
    {M : (Fin d → ℕ) → ℝ}
    (hM : ∀ y ∈ (FiniteElement.openBox a (a + h) : Set (EuclideanSpace ℝ (Fin d))),
      ∀ α ∈ Finset.piAntidiag Finset.univ (p + 1), |coordDeriv f α y| ≤ M α)
    {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ TauCeti.PDE.closedBox 0 1) :
    let c : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (fun _ ↦ (1 / 2 : ℝ))
    let g : EuclideanSpace ℝ (Fin d) → ℝ := fun z ↦ f (FiniteElement.boxAffineMap a (a + h) z)
    |g (c + r • (x - c)) - ∑ k ∈ Finset.range (p + 1),
        ((k.factorial : ℝ)⁻¹ * r ^ k) * iteratedFDeriv ℝ k g c (fun _ ↦ x - c)| ≤
      (1 / 2 : ℝ) ^ (p + 1) * ∑ α ∈ Finset.piAntidiag Finset.univ (p + 1),
        (∏ i : Fin d, ((α i).factorial : ℝ))⁻¹ * (∏ i : Fin d, h i ^ (α i)) * M α := by
  intro c g
  -- Step 1: Apply radial Lagrange remainder on the unit cube `openBox 0 1`.
  have hab : ∀ i, a i < (a + h) i := fun i ↦ by simp [hh i]
  let Q₀ := (FiniteElement.openBox (0 : Fin d → ℝ) 1 : Set (EuclideanSpace ℝ (Fin d)))
  have hg_cd : ContDiffOn ℝ (p + 1) g Q₀ :=
    hf_cd.comp (FiniteElement.boxAffineMap a (a + h)).contDiff.contDiffOn
      (FiniteElement.mapsTo_boxAffineMap hab)
  obtain ⟨θ, hθ_mem, hθ_eq⟩ := radial_taylor_lagrange_eval hg_cd hr0 hr1 hx
  rw [hθ_eq]
  let z := c + θ • (x - c)
  have hz_mem : z ∈ Q₀ := radial_segment_mem_openBox_zero_one hx hθ_mem.1.le (hθ_mem.2.trans hr1)
  -- Step 2: Expand `iteratedFDeriv ℝ (p + 1) g z` in the standard basis and apply the chain rule.
  let e := EuclideanSpace.basisFun (Fin d) ℝ
  have hexp : iteratedFDeriv ℝ (p + 1) g z (fun _ ↦ x - c) =
      ∑ idx : Fin (p + 1) → Fin d, (∏ j : Fin (p + 1), (x (idx j) - c (idx j))) *
        iteratedFDeriv ℝ (p + 1) g z (fun j ↦ e (idx j)) := by
    have hxc : (fun _ : Fin (p + 1) ↦ x - c) = fun _ ↦ ∑ i : Fin d, (x i - c i) • e i := by
      funext _; exact (e.sum_repr (x - c)).symm
    change (iteratedFDeriv ℝ (p + 1) g z).toMultilinearMap (fun _ : Fin (p + 1) ↦ x - c) = _
    rw [hxc, (iteratedFDeriv ℝ (p + 1) g z).toMultilinearMap.map_sum]
    refine Finset.sum_congr rfl fun idx _ ↦ ?_
    change (iteratedFDeriv ℝ (p + 1) g z) (fun j ↦ (x (idx j) - c (idx j)) • e (idx j)) = _
    rw [(iteratedFDeriv ℝ (p + 1) g z).map_smul_univ]; rfl
  have hchain : ∀ idx : Fin (p + 1) → Fin d,
      iteratedFDeriv ℝ (p + 1) g z (fun j ↦ e (idx j)) = (∏ j : Fin (p + 1), h (idx j)) *
        iteratedFDeriv ℝ (p + 1) f (FiniteElement.boxAffineMap a (a + h) z)
          (fun j ↦ e (idx j)) := fun idx ↦ by
    have hmap := iteratedFDerivWithin_comp_continuousAffineMap_of_isOpen
      (FiniteElement.openBox a (a + h)).isOpen hf_cd (FiniteElement.boxAffineMap a (a + h))
      (FiniteElement.mapsTo_boxAffineMap hab) (FiniteElement.openBox 0 1).isOpen.uniqueDiffOn
      (k := p + 1) le_rfl hz_mem
    rw [iteratedFDerivWithin_of_isOpen (p + 1) (FiniteElement.openBox 0 1).isOpen hz_mem] at hmap
    change iteratedFDeriv ℝ (p + 1) (f ∘ FiniteElement.boxAffineMap a (a + h)) z _ = _
    rw [hmap, ContinuousMultilinearMap.compContinuousLinearMap_apply]
    have harg : (fun j ↦ (FiniteElement.boxAffineMap a (a + h)).contLinear (e (idx j))) =
        fun j ↦ h (idx j) • e (idx j) :=
      funext fun j ↦ boxAffineMap_contLinear_basis a h (idx j)
    change (iteratedFDeriv ℝ (p + 1) f (FiniteElement.boxAffineMap a (a + h) z))
      (fun j ↦ (FiniteElement.boxAffineMap a (a + h)).contLinear (e (idx j))) = _
    rw [harg, (iteratedFDeriv ℝ (p + 1) f (FiniteElement.boxAffineMap a (a + h) z)).map_smul_univ]
    rfl
  -- Step 3: Bound each coordinate tuple term by `(1/2)^(p+1) * (∏ h_i^(α_i)) * M α`.
  let counts : (Fin (p + 1) → Fin d) → Fin d → ℕ :=
    fun idx i ↦ (Finset.univ.filter (fun j ↦ idx j = i)).card
  have hcounts_mem : ∀ idx, counts idx ∈ Finset.piAntidiag Finset.univ (p + 1) := fun idx ↦
    Finset.mem_piAntidiag.mpr ⟨by
      have hcard := Finset.sum_card_fiberwise_eq_card_filter (s := Finset.univ) (t := Finset.univ)
        (g := idx)
      simpa [counts, Finset.card_univ, Fintype.card_fin] using hcard,
      fun _ _ ↦ Finset.mem_univ _⟩
  have hterm_bound : ∀ idx : Fin (p + 1) → Fin d,
      |(∏ j : Fin (p + 1), (x (idx j) - c (idx j))) *
          iteratedFDeriv ℝ (p + 1) g z (fun j ↦ e (idx j))| ≤
        (1 / 2 : ℝ) ^ (p + 1) * (∏ i : Fin d, h i ^ (counts idx i)) * M (counts idx) := by
    intro idx
    have hxc_le : ∏ j : Fin (p + 1), |x (idx j) - c (idx j)| ≤ (1 / 2 : ℝ) ^ (p + 1) := by
      have hsub : ∀ j : Fin (p + 1), |x (idx j) - c (idx j)| ≤ (1 / 2 : ℝ) := fun j ↦ by
        have hj := (TauCeti.PDE.mem_closedBox.mp hx) (idx j)
        simp only [Pi.zero_apply, Pi.one_apply] at hj
        exact abs_sub_le_iff.mpr ⟨by dsimp [c]; linarith [hj.2], by dsimp [c]; linarith [hj.1]⟩
      have hprod2 : ∏ j : Fin (p + 1), (2 * |x (idx j) - c (idx j)|) ≤ 1 :=
        (Finset.prod_induction _ (fun y : ℝ ↦ 0 ≤ y ∧ y ≤ 1)
          (fun a b ha hb ↦ ⟨mul_nonneg ha.1 hb.1,
            (mul_le_mul ha.2 hb.2 hb.1 zero_le_one).trans_eq (one_mul 1)⟩)
          ⟨zero_le_one, le_rfl⟩ fun j _ ↦ ⟨by positivity, by linarith [hsub j]⟩).2
      have hpow : (1 / 2 : ℝ) ^ (p + 1) = ∏ _j : Fin (p + 1), (1 / 2 : ℝ) := by simp
      calc ∏ j : Fin (p + 1), |x (idx j) - c (idx j)|
          = (1 / 2 : ℝ) ^ (p + 1) * ∏ j : Fin (p + 1), (2 * |x (idx j) - c (idx j)|) := by
            rw [hpow, ← Finset.prod_mul_distrib]
            exact Finset.prod_congr rfl fun j _ ↦ by ring
        _ ≤ (1 / 2 : ℝ) ^ (p + 1) * 1 := mul_le_mul_of_nonneg_left hprod2 (by positivity)
        _ = (1 / 2 : ℝ) ^ (p + 1) := mul_one _
    have hh_eq : |∏ j : Fin (p + 1), h (idx j)| = ∏ i : Fin d, h i ^ (counts idx i) := by
      rw [abs_of_pos (Finset.prod_pos fun j _ ↦ hh (idx j)), prod_comp_eq_prod_pow_counts idx h]
    have hderiv_le : |iteratedFDeriv ℝ (p + 1) f (FiniteElement.boxAffineMap a (a + h) z)
        (fun j ↦ e (idx j))| ≤ M (counts idx) := by
      rw [iteratedFDeriv_eq_coordDeriv_of_counts (FiniteElement.openBox a (a + h)).isOpen hf_cd
        (FiniteElement.mapsTo_boxAffineMap hab hz_mem) (fun _ ↦ rfl)]
      exact hM _ (FiniteElement.mapsTo_boxAffineMap hab hz_mem) _ (hcounts_mem idx)
    rw [hchain idx, abs_mul, abs_mul, Finset.abs_prod, hh_eq]
    have hnn_h : 0 ≤ ∏ i : Fin d, h i ^ (counts idx i) :=
      Finset.prod_nonneg fun i _ ↦ pow_nonneg (hh i).le _
    calc (∏ j : Fin (p + 1), |x (idx j) - c (idx j)|) * ((∏ i : Fin d, h i ^ (counts idx i)) *
          |iteratedFDeriv ℝ (p + 1) f (FiniteElement.boxAffineMap a (a + h) z)
            (fun j ↦ e (idx j))|)
        ≤ (1 / 2 : ℝ) ^ (p + 1) * ((∏ i : Fin d, h i ^ (counts idx i)) * M (counts idx)) :=
          mul_le_mul hxc_le (mul_le_mul_of_nonneg_left hderiv_le hnn_h)
            (mul_nonneg hnn_h (abs_nonneg _)) (by positivity)
      _ = (1 / 2 : ℝ) ^ (p + 1) * (∏ i : Fin d, h i ^ (counts idx i)) * M (counts idx) := by ring
  -- Step 4: Group coordinate tuples by multi-index multiplicity via multinomial fiber counts.
  have hfac_pos : (0 : ℝ) < ((p + 1).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hr_le : |r ^ (p + 1)| ≤ 1 := by
    rw [abs_of_pos (pow_pos hr0 _)]; exact pow_le_one₀ hr0.le hr1.le
  calc |iteratedFDeriv ℝ (p + 1) g z (fun _ ↦ x - c) * r ^ (p + 1) / ((p + 1).factorial : ℝ)|
      = (|r ^ (p + 1)| / ((p + 1).factorial : ℝ)) *
          |iteratedFDeriv ℝ (p + 1) g z (fun _ ↦ x - c)| := by
        rw [abs_div, abs_mul, abs_of_pos hfac_pos]; ring
    _ ≤ (1 / ((p + 1).factorial : ℝ)) * ∑ idx : Fin (p + 1) → Fin d,
          |(∏ j : Fin (p + 1), (x (idx j) - c (idx j))) *
            iteratedFDeriv ℝ (p + 1) g z (fun j ↦ e (idx j))| :=
        mul_le_mul (div_le_div_of_nonneg_right hr_le hfac_pos.le)
          (by rw [hexp]; exact Finset.abs_sum_le_sum_abs _ _) (abs_nonneg _) (by positivity)
    _ ≤ (1 / ((p + 1).factorial : ℝ)) * ∑ idx : Fin (p + 1) → Fin d,
          (1 / 2 : ℝ) ^ (p + 1) * (∏ i : Fin d, h i ^ (counts idx i)) * M (counts idx) := by
        gcongr with idx; exact hterm_bound idx
    _ = (1 / 2 : ℝ) ^ (p + 1) * ∑ α ∈ Finset.piAntidiag Finset.univ (p + 1),
          (∏ i : Fin d, ((α i).factorial : ℝ))⁻¹ * (∏ i : Fin d, h i ^ (α i)) * M α := by
        rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ)
          (t := Finset.piAntidiag Finset.univ (p + 1)) (g := counts) (fun idx _ ↦ hcounts_mem idx),
          Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun α hα ↦ ?_
        have hsum_α : ∑ i : Fin d, α i = p + 1 := (Finset.mem_piAntidiag.mp hα).1
        have hconst : ∑ idx ∈ Finset.univ.filter (fun idx ↦ counts idx = α),
            (1 / 2 : ℝ) ^ (p + 1) * (∏ i : Fin d, h i ^ (counts idx i)) * M (counts idx) =
            (Nat.multinomial Finset.univ α : ℝ) *
              ((1 / 2 : ℝ) ^ (p + 1) * (∏ i : Fin d, h i ^ (α i)) * M α) := by
          rw [Finset.sum_congr rfl fun idx hidx ↦ by rw [(Finset.mem_filter.mp hidx).2],
            Finset.sum_const, nsmul_eq_mul, card_filter_counts_eq_multinomial d (p + 1) α hsum_α]
        have hspec : (∏ i : Fin d, ((α i).factorial : ℝ)) * (Nat.multinomial Finset.univ α : ℝ) =
            ((p + 1).factorial : ℝ) := by
          exact_mod_cast (by rw [Nat.multinomial_spec Finset.univ α, hsum_α])
        have hprod_pos : (0 : ℝ) < ∏ i : Fin d, ((α i).factorial : ℝ) :=
          Finset.prod_pos fun i _ ↦ Nat.cast_pos.mpr (Nat.factorial_pos _)
        have hcoeff : 1 / ((p + 1).factorial : ℝ) * (Nat.multinomial Finset.univ α : ℝ) =
            (∏ i : Fin d, ((α i).factorial : ℝ))⁻¹ := by
          field_simp [hfac_pos.ne', hprod_pos.ne']; linarith [hspec]
        rw [hconst, ← mul_assoc, hcoeff]; ring

private lemma tendsto_finset_sum_of_tendsto {ι : Type*} (s : Finset ι) {f : ι → ℕ → ℝ} {L : ι → ℝ}
    (hf : ∀ i ∈ s, Filter.Tendsto (f i) Filter.atTop (nhds (L i))) :
    Filter.Tendsto (fun m ↦ ∑ i ∈ s, f i m) Filter.atTop (nhds (∑ i ∈ s, L i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma tendsto_radial_integral {d : ℕ} {g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hg_cont : ContinuousOn g (TauCeti.PDE.closedBox 0 1)) (rseq : ℕ → ℝ)
    (hr_mem : ∀ m : ℕ, rseq m ∈ Set.Ioo (0 : ℝ) 1)
    (hr_lim : Filter.Tendsto rseq Filter.atTop (nhds 1)) :
    let c : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (fun _ ↦ (1 / 2 : ℝ))
    Filter.Tendsto (fun m ↦ ∫ x in (FiniteElement.openBox (0 : Fin d → ℝ) 1 :
        Set (EuclideanSpace ℝ (Fin d))), g (c + rseq m • (x - c)))
      Filter.atTop
      (nhds (∫ x in (FiniteElement.openBox (0 : Fin d → ℝ) 1 :
        Set (EuclideanSpace ℝ (Fin d))), g x)) := by
  intro c
  let Q₀ := (FiniteElement.openBox (0 : Fin d → ℝ) 1 : Set (EuclideanSpace ℝ (Fin d)))
  have hr_maps :
      ∀ m : ℕ, Set.MapsTo (fun x ↦ c + rseq m • (x - c))
        (TauCeti.PDE.closedBox 0 1) (TauCeti.PDE.closedBox 0 1) :=
    fun m _ hx ↦ openBox_subset_closedBox 0 1
      (radial_segment_mem_openBox_zero_one hx (hr_mem m).1.le (hr_mem m).2)
  obtain ⟨Cg, hCg⟩ := (isCompact_closedBox 0 1).bddAbove_image hg_cont.norm
  have hfin : IsFiniteMeasure (volume.restrict Q₀) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact (FiniteElement.volume_openBox_ne_top 0 1).lt_top⟩
  refine tendsto_integral_of_dominated_convergence (fun _ ↦ Cg) (fun m ↦ ?_)
    (integrable_const Cg) (fun m ↦ ?_) ?_
  · have hrad : Continuous (fun x : EuclideanSpace ℝ (Fin d) ↦ c + rseq m • (x - c)) := by
      fun_prop
    exact ((hg_cont.comp hrad.continuousOn (hr_maps m)).mono
      (openBox_subset_closedBox 0 1)).aestronglyMeasurable
      (FiniteElement.openBox 0 1).isOpen.measurableSet
  · filter_upwards [ae_restrict_mem (FiniteElement.openBox 0 1).isOpen.measurableSet] with x hx
    exact hCg ⟨c + rseq m • (x - c), hr_maps m (openBox_subset_closedBox 0 1 hx), rfl⟩
  · filter_upwards [ae_restrict_mem (FiniteElement.openBox 0 1).isOpen.measurableSet] with x hx
    have hxK := openBox_subset_closedBox 0 1 hx
    have harg : Filter.Tendsto (fun m : ℕ ↦ c + rseq m • (x - c)) Filter.atTop (nhds x) := by
      simpa using (tendsto_const_nhds (x := c)).add (hr_lim.smul_const (x - c))
    exact (hg_cont x hxK).tendsto.comp
      (tendsto_nhdsWithin_iff.mpr ⟨harg, Filter.Eventually.of_forall fun m ↦ hr_maps m hxK⟩)

/-- **Explicit anisotropic box quadrature error bound**: for any tensor-product quadrature rule
`rules` in `[0, 1]` exact of degree `p` in every direction, and any integrand `f` continuous on
`TauCeti.PDE.closedBox a (a + h)` and `C^{p + 1}` on `FiniteElement.openBox a (a + h)` with
`|coordDeriv f α|` bounded by `M α`,
`|(∫ y in openBox a (a + h), f y) - boxEval rules a (a + h) f| ≤
  (1 + tensorProdWeightNorm rules) * 2^{-(p+1)} * ∑_{|α|=p+1} (∏ α_i!)⁻¹ (∏ h_i^{α_i+1}) M α`. -/
theorem anisotropic_box_quad_error_of_bound {d p : ℕ} {n : Fin d → ℕ}
    {rules : ∀ i : Fin d, UnitRule (n i)} (hrules_mem : ∀ i, (rules i).IsInUnitInterval)
    (hrules_deg : ∀ i, (rules i).IsExactOfDegree p) {a h : Fin d → ℝ} (hh : ∀ i, 0 < h i)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf_cont : ContinuousOn f (TauCeti.PDE.closedBox a (a + h)))
    (hf_cd : ContDiffOn ℝ (p + 1) f (FiniteElement.openBox a (a + h)))
    {M : (Fin d → ℕ) → ℝ}
    (hM : ∀ y ∈ (FiniteElement.openBox a (a + h) : Set (EuclideanSpace ℝ (Fin d))),
      ∀ α ∈ Finset.piAntidiag Finset.univ (p + 1), |coordDeriv f α y| ≤ M α) :
    |(∫ y in (FiniteElement.openBox a (a + h) : Set (EuclideanSpace ℝ (Fin d))), f y) -
        boxEval rules a (a + h) f| ≤
      (1 + tensorProdWeightNorm rules) * (1 / 2 : ℝ) ^ (p + 1) *
        ∑ α ∈ Finset.piAntidiag Finset.univ (p + 1),
          (∏ i : Fin d, ((α i).factorial : ℝ))⁻¹ * (∏ i : Fin d, h i ^ (α i + 1)) * M α := by
  -- Step 1: Pull back to the unit cube and set up radial contractions toward the center `c`.
  have hab : ∀ i, a i < (a + h) i := fun i ↦ by simp [hh i]
  let Q₀ := (FiniteElement.openBox (0 : Fin d → ℝ) 1 : Set (EuclideanSpace ℝ (Fin d)))
  let K₀ := TauCeti.PDE.closedBox (0 : Fin d → ℝ) 1
  let c : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (fun _ ↦ (1 / 2 : ℝ))
  let g : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ f (FiniteElement.boxAffineMap a (a + h) x)
  have hg_cont : ContinuousOn g K₀ :=
    hf_cont.comp (FiniteElement.boxAffineMap a (a + h)).continuous.continuousOn
      (boxAffineMap_mapsTo_closedBox fun i ↦ (hab i).le)
  let B : ℝ := (1 / 2 : ℝ) ^ (p + 1) * ∑ α ∈ Finset.piAntidiag Finset.univ (p + 1),
    (∏ i : Fin d, ((α i).factorial : ℝ))⁻¹ * (∏ i : Fin d, h i ^ (α i)) * M α
  let rseq : ℕ → ℝ := fun m ↦ 1 - ((m : ℝ) + 2)⁻¹
  have hr_mem : ∀ m : ℕ, rseq m ∈ Set.Ioo (0 : ℝ) 1 := fun m ↦ by
    have hm1 : (1 : ℝ) < (m : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) m]
    exact ⟨by linarith [(inv_lt_one₀ (by linarith)).mpr hm1], by
      have : (0 : ℝ) < ((m : ℝ) + 2)⁻¹ := by positivity
      linarith⟩
  have hr_maps : ∀ m : ℕ, Set.MapsTo (fun x ↦ c + rseq m • (x - c)) K₀ K₀ := fun m _ hx ↦
    openBox_subset_closedBox 0 1
      (radial_segment_mem_openBox_zero_one hx (hr_mem m).1.le (hr_mem m).2)
  -- Step 2: Uniform error bound on each radially contracted integrand via exactness on `P_m`.
  have hstep : ∀ m : ℕ, |(∫ x in Q₀, g (c + rseq m • (x - c))) -
      tensorProdEval rules (fun x ↦ g (c + rseq m • (x - c)))| ≤
      (1 + tensorProdWeightNorm rules) * B := fun m ↦ by
    let g_m : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ g (c + rseq m • (x - c))
    let P_m : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ ∑ k ∈ Finset.range (p + 1),
      ((k.factorial : ℝ)⁻¹ * rseq m ^ k) * iteratedFDeriv ℝ k g c (fun _ ↦ x - c)
    have hPm_mem := radial_taylor_poly_mem_totalDegreePolySubmodule (p := p) g c (rseq m)
    have hrad : Continuous (fun x : EuclideanSpace ℝ (Fin d) ↦ c + rseq m • (x - c)) := by fun_prop
    have hgm_int : IntegrableOn g_m Q₀ volume :=
      ((hg_cont.comp hrad.continuousOn (hr_maps m)).integrableOn_compact
        (isCompact_closedBox 0 1)).mono_set (openBox_subset_closedBox 0 1)
    have hPm_int : IntegrableOn P_m Q₀ volume :=
      ((FiniteElement.contDiff_of_mem_totalDegreePolySubmodule hPm_mem
        ).continuous.continuousOn.integrableOn_compact (isCompact_closedBox 0 1)).mono_set
        (openBox_subset_closedBox 0 1)
    have hsplit : (∫ x in Q₀, g_m x) - tensorProdEval rules g_m =
        (∫ x in Q₀, (g_m x - P_m x)) - tensorProdEval rules (fun x ↦ g_m x - P_m x) := by
      rw [integral_sub hgm_int hPm_int, tensorProdEval_sub,
        tensorProdEval_eq_integral_of_mem_totalDegreePolySubmodule (fun _ ↦ le_rfl) hrules_deg
          hPm_mem]; ring
    have hrem : ∀ x ∈ K₀, |g_m x - P_m x| ≤ B := fun x hx ↦
      radial_taylor_remainder_bound hh hf_cd hM (hr_mem m).1 (hr_mem m).2 hx
    have hvol : volume.real Q₀ = 1 := by
      dsimp [Q₀]
      rw [Measure.real, FiniteElement.volume_openBox_of_le (a := (0 : Fin d → ℝ)) (b := 1)
        (fun _ ↦ zero_le_one)]; simp
    have hint_le : |∫ x in Q₀, (g_m x - P_m x)| ≤ B := by
      have hbd := norm_setIntegral_le_of_norm_le_const_ae (f := fun x ↦ g_m x - P_m x)
        (FiniteElement.volume_openBox_ne_top 0 1).lt_top
        (by filter_upwards [ae_restrict_mem (FiniteElement.openBox 0 1).isOpen.measurableSet]
              with x hx; simpa [Real.norm_eq_abs] using hrem x (openBox_subset_closedBox 0 1 hx))
      change |∫ x in Q₀, (g_m x - P_m x)| ≤ B * volume.real Q₀ at hbd
      simpa [hvol] using hbd
    have hquad_le : |tensorProdEval rules (fun x ↦ g_m x - P_m x)| ≤
        tensorProdWeightNorm rules * B :=
      norm_tensorProdEval_le_of_closedBox hrules_mem (f := fun x ↦ g_m x - P_m x) (C := B)
        fun x hx ↦ by simpa [Real.norm_eq_abs] using hrem x hx
    rw [hsplit]
    exact (abs_sub _ _).trans ((add_le_add hint_le hquad_le).trans_eq (by ring))
  -- Step 3: Pass to the limit `rseq m → 1` via continuity at nodes and dominated convergence.
  have hr_lim : Filter.Tendsto rseq Filter.atTop (nhds 1) := by
    have hinv : Filter.Tendsto (fun m : ℕ ↦ ((m : ℝ) + 2)⁻¹) Filter.atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp
        (Filter.tendsto_atTop_add_const_right _ (2 : ℝ) tendsto_natCast_atTop_atTop)
    simpa [rseq] using (tendsto_const_nhds (x := (1 : ℝ))).sub hinv
  have hquad_lim : Filter.Tendsto
      (fun m : ℕ ↦ tensorProdEval rules (fun x ↦ g (c + rseq m • (x - c))))
      Filter.atTop (nhds (tensorProdEval rules g)) := by
    simp_rw [tensorProdEval_apply, smul_eq_mul]
    refine tendsto_finset_sum_of_tendsto Finset.univ fun idx _ ↦ tendsto_const_nhds.mul ?_
    let x₀ : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (fun i ↦ (rules i).nodes (idx i))
    have hx₀ : x₀ ∈ K₀ := TauCeti.PDE.mem_closedBox.mpr fun i ↦ by
      simpa [x₀] using (UnitRule.isInUnitInterval_iff _).mp (hrules_mem i) (idx i)
    have harg : Filter.Tendsto (fun m : ℕ ↦ c + rseq m • (x₀ - c)) Filter.atTop (nhds x₀) := by
      simpa using (tendsto_const_nhds (x := c)).add (hr_lim.smul_const (x₀ - c))
    exact (hg_cont x₀ hx₀).tendsto.comp
      (tendsto_nhdsWithin_iff.mpr ⟨harg, Filter.Eventually.of_forall fun m ↦ hr_maps m hx₀⟩)
  have hunit_bound : |(∫ x in Q₀, g x) - tensorProdEval rules g| ≤
      (1 + tensorProdWeightNorm rules) * B :=
    le_of_tendsto ((tendsto_radial_integral hg_cont rseq hr_mem hr_lim).sub hquad_lim).abs
      (Filter.Eventually.of_forall hstep)
  -- Step 4: Scale back from `[0, 1]^d` to `openBox a (a + h)` by the Jacobian `∏ i, h i`.
  have hJ_pos : 0 < ∏ i : Fin d, h i := Finset.prod_pos fun i _ ↦ hh i
  have hJ_eq : (∏ i : Fin d, ((a + h) i - a i)) = ∏ i : Fin d, h i :=
    Finset.prod_congr rfl fun i _ ↦ by simp
  rw [integral_openBox_eq_affine_pullback_real hab, boxEval_apply, smul_eq_mul, hJ_eq, ← mul_sub,
    abs_mul, abs_of_pos hJ_pos]
  refine (mul_le_mul_of_nonneg_left hunit_bound hJ_pos.le).trans_eq ?_
  simp only [B, Finset.mul_sum]; refine Finset.sum_congr rfl fun α _ ↦ ?_
  have hpow : (∏ i : Fin d, h i) * (∏ i : Fin d, h i ^ (α i)) = ∏ i : Fin d, h i ^ (α i + 1) := by
    rw [← Finset.prod_mul_distrib]; exact Finset.prod_congr rfl fun i _ ↦ by rw [pow_succ']
  calc (∏ i : Fin d, h i) * ((1 + tensorProdWeightNorm rules) * ((1 / 2 : ℝ) ^ (p + 1) *
        ((∏ i : Fin d, ((α i).factorial : ℝ))⁻¹ * (∏ i : Fin d, h i ^ (α i)) * M α)))
      = (1 + tensorProdWeightNorm rules) * (1 / 2 : ℝ) ^ (p + 1) *
          ((∏ i : Fin d, ((α i).factorial : ℝ))⁻¹ *
            ((∏ i : Fin d, h i) * (∏ i : Fin d, h i ^ (α i))) * M α) := by ring
    _ = (1 + tensorProdWeightNorm rules) * (1 / 2 : ℝ) ^ (p + 1) *
          ((∏ i : Fin d, ((α i).factorial : ℝ))⁻¹ * (∏ i : Fin d, h i ^ (α i + 1)) * M α) := by
        rw [hpow]

/-- **Anisotropic box quadrature error bound for tensor-product Gauss–Legendre rules**: there exists
`C > 0` depending only on `d` and `p` bounding the error for every `p ≤ 2 * k + 1` in terms of
`∏ i, h_i ^ (α_i + 1)` and `sSup_{openBox a (a + h)} |coordDeriv f α|`. -/
theorem anisotropic_box_quad_error_gaussLegendre (d p : ℕ) :
    ∃ C > 0, ∀ (k : ℕ), p ≤ 2 * k + 1 → ∀ (a h : Fin d → ℝ), (∀ i, 0 < h i) →
      ∀ f : EuclideanSpace ℝ (Fin d) → ℝ, ContinuousOn f (TauCeti.PDE.closedBox a (a + h)) →
        ContDiffOn ℝ (p + 1) f (FiniteElement.openBox a (a + h)) →
        (∀ α ∈ Finset.piAntidiag Finset.univ (p + 1),
          BddAbove ((fun y ↦ |coordDeriv f α y|) ''
            (FiniteElement.openBox a (a + h) : Set (EuclideanSpace ℝ (Fin d))))) →
        |(∫ y in (FiniteElement.openBox a (a + h) : Set (EuclideanSpace ℝ (Fin d))), f y) -
            boxGaussLegendreEval d k a (a + h) f| ≤
          C * ∑ α ∈ Finset.piAntidiag Finset.univ (p + 1),
            (∏ i : Fin d, h i ^ (α i + 1)) *
              sSup ((fun y ↦ |coordDeriv f α y|) ''
                (FiniteElement.openBox a (a + h) : Set (EuclideanSpace ℝ (Fin d)))) := by
  refine ⟨(1 / 2 : ℝ) ^ p, by positivity, fun k hk a h hh f hf_cont hf_cd hbdd ↦ ?_⟩
  let M : (Fin d → ℕ) → ℝ := fun α ↦ sSup ((fun y ↦ |coordDeriv f α y|) ''
    (FiniteElement.openBox a (a + h) : Set (EuclideanSpace ℝ (Fin d))))
  have hM : ∀ y ∈ (FiniteElement.openBox a (a + h) : Set (EuclideanSpace ℝ (Fin d))),
      ∀ α ∈ Finset.piAntidiag Finset.univ (p + 1), |coordDeriv f α y| ≤ M α := fun y hy α hα ↦
    le_csSup (hbdd α hα) ⟨y, hy, rfl⟩
  have hbound := anisotropic_box_quad_error_of_bound
    (rules := fun _ : Fin d ↦ gaussLegendreUnitRule k)
    (fun _ ↦ isInUnitInterval_gaussLegendreUnitRule k)
    (fun _ ↦ (isExactOfDegree_gaussLegendreUnitRule k).mono hk) hh hf_cont hf_cd hM
  rw [tensorProdWeightNorm_gaussLegendre] at hbound
  have hM_nn : ∀ α ∈ Finset.piAntidiag Finset.univ (p + 1), 0 ≤ M α := fun α hα ↦ by
    obtain ⟨y₀, hy₀⟩ := FiniteElement.nonempty_openBox (a := a) (b := a + h) fun i ↦ by simp [hh i]
    exact (abs_nonneg _).trans (hM y₀ hy₀ α hα)
  rw [boxGaussLegendreEval_apply]
  refine hbound.trans (by
    rw [show (1 + (1 : ℝ)) * (1 / 2 : ℝ) ^ (p + 1) = (1 / 2 : ℝ) ^ p by rw [pow_succ]; ring]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun α hα ↦ ?_) (by positivity)
    have hfac_le : (∏ i : Fin d, ((α i).factorial : ℝ))⁻¹ ≤ 1 :=
      inv_le_one_of_one_le₀ (Finset.prod_induction _ (fun x ↦ (1 : ℝ) ≤ x)
        (fun _ _ ha hb ↦ one_le_mul_of_one_le_of_one_le ha hb) le_rfl
        fun i _ ↦ by exact_mod_cast Nat.factorial_pos (α i))
    have hterm_nn : 0 ≤ (∏ i : Fin d, h i ^ (α i + 1)) * M α :=
      mul_nonneg (Finset.prod_nonneg fun i _ ↦ pow_nonneg (hh i).le _) (hM_nn α hα)
    rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_right hfac_le hterm_nn).trans_eq (one_mul _))

end AnisotropicError

/-! ### Non-vacuity and sharpness witnesses on `d = 2` -/

section Witnesses

private lemma coordDeriv_comp_proj_one_fin_two {g : ℝ → ℝ} (α : Fin 2 → ℕ)
    (hg : ContDiff ℝ (∑ i : Fin 2, α i) g) (y : EuclideanSpace ℝ (Fin 2)) :
    coordDeriv (fun x : EuclideanSpace ℝ (Fin 2) ↦ g (x 1)) α y =
      if α 0 = 0 then iteratedDeriv (∑ i : Fin 2, α i) g (y 1) else 0 := by
  let L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 1
  have hcomp : (fun x : EuclideanSpace ℝ (Fin 2) ↦ g (x 1)) = g ∘ L := rfl
  rw [coordDeriv_apply, hcomp, L.iteratedFDeriv_comp_right hg y (by simp),
    ContinuousMultilinearMap.compContinuousLinearMap_apply]
  by_cases h0 : α 0 = 0
  · simp only [h0, ↓reduceIte]
    have hbasis : ∀ j : Fin (∑ i : Fin 2, α i),
        L (EuclideanSpace.basisFun (Fin 2) ℝ (coordBasisTuple α j)) = 1 := fun j ↦ by
      have hne : coordBasisTuple α j ≠ 0 := fun hzero ↦ by
        have hpos : 0 < (Finset.univ.filter (fun k : Fin (∑ i, α i) ↦
            coordBasisTuple α k = 0)).card :=
          Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hzero⟩⟩
        rw [card_filter_coordBasisTuple] at hpos; omega
      have h1 : coordBasisTuple α j = 1 :=
        Fin.ext (by have := (coordBasisTuple α j).isLt; have := Fin.val_ne_of_ne hne; omega)
      change (EuclideanSpace.basisFun (Fin 2) ℝ (coordBasisTuple α j)) 1 = 1; rw [h1]; simp
    simp_rw [hbasis, iteratedDeriv_eq_iteratedFDeriv]; rfl
  · simp only [h0, ↓reduceIte]
    have hpos : 0 < (Finset.univ.filter (fun k : Fin (∑ i, α i) ↦ coordBasisTuple α k = 0)).card :=
      by rw [card_filter_coordBasisTuple]; omega
    obtain ⟨k₀, hk₀⟩ := Finset.card_pos.mp hpos
    have hk₀_zero : L (EuclideanSpace.basisFun (Fin 2) ℝ (coordBasisTuple α k₀)) = 0 := by
      change (EuclideanSpace.basisFun (Fin 2) ℝ (coordBasisTuple α k₀)) 1 = 0
      rw [(Finset.mem_filter.mp hk₀).2]; simp
    exact (iteratedFDeriv ℝ (∑ i : Fin 2, α i) g (L y)).map_coord_zero k₀ hk₀_zero

/-- Exactness witness on `(0, 1) × (0, h₂)`: `boxGaussLegendreEval 2 k 0 ![1, h₂]` integrates
`x ↦ x 0 ^ (2 * k + 1) + x 1 ^ (2 * k + 1)` with zero error. -/
theorem boxGaussLegendreEval_fin_two_exact_witness (k : ℕ) {h₂ : ℝ} (hh₂ : 0 < h₂) :
    let q : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ x 0 ^ (2 * k + 1) + x 1 ^ (2 * k + 1)
    boxGaussLegendreEval 2 k 0 ![1, h₂] q =
      ∫ y in (FiniteElement.openBox (0 : Fin 2 → ℝ) ![1, h₂] :
        Set (EuclideanSpace ℝ (Fin 2))), q y := by
  intro q
  have hm : ∀ (j : Fin 2) (m : ℕ), (fun x : EuclideanSpace ℝ (Fin 2) ↦ x j ^ m) ∈
      FiniteElement.totalDegreePolySubmodule 2 m := fun j m ↦ by
    have hfun : (fun x : EuclideanSpace ℝ (Fin 2) ↦ x j ^ m) =
        FiniteElement.monomialFun (Pi.single j m) := by
      ext x; fin_cases j <;> simp [FiniteElement.monomialFun_def, Fin.prod_univ_two]
    rw [hfun]
    exact FiniteElement.monomialFun_mem_totalDegreePolySubmodule (by fin_cases j <;> simp)
  exact boxGaussLegendreEval_eq_integral_of_mem_totalDegreePolySubmodule le_rfl
    (fun i ↦ by fin_cases i <;> [exact zero_le_one; exact hh₂.le])
    (Submodule.add_mem _ (hm 0 (2 * k + 1)) (hm 1 (2 * k + 1)))

/-- Anisotropic scaling witness on `(0, 1) × (0, h₂)`: for `f(x) = x 1 ^ (2 * k + 2)`,
the `(k + 1)^2`-point Gauss–Legendre error scales as `O(h₂ ^ (2 * k + 3))` independently of `h₁`. -/
theorem boxGaussLegendreEval_fin_two_anisotropic_scaling_witness (k : ℕ) {h₂ : ℝ} (hh₂ : 0 < h₂) :
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ x 1 ^ (2 * k + 2)
    |(∫ y in (FiniteElement.openBox (0 : Fin 2 → ℝ) ![1, h₂] : Set (EuclideanSpace ℝ (Fin 2))),
        f y) - boxGaussLegendreEval 2 k 0 ![1, h₂] f| ≤
      (1 / 2 : ℝ) ^ (2 * k + 1) * h₂ ^ (2 * k + 3) := by
  intro f
  let h : Fin 2 → ℝ := ![1, h₂]
  have hh : ∀ i : Fin 2, 0 < h i := fun i ↦ by fin_cases i <;> [exact zero_lt_one; exact hh₂]
  have hf_cd_all : ContDiff ℝ (⊤ : ℕ∞) f :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).contDiff (n := (⊤ : ℕ∞))).pow (2 * k + 2)
  have hf_cd : ContDiffOn ℝ ((2 * k + 1) + 1) f (FiniteElement.openBox (0 : Fin 2 → ℝ) (0 + h)) :=
    (hf_cd_all.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffOn
  let M : (Fin 2 → ℕ) → ℝ := fun α ↦ if α 0 = 0 then ((2 * k + 2).factorial : ℝ) else 0
  have hM : ∀ y ∈ (FiniteElement.openBox (0 : Fin 2 → ℝ) (0 + h) : Set (EuclideanSpace ℝ (Fin 2))),
      ∀ α ∈ Finset.piAntidiag Finset.univ ((2 * k + 1) + 1), |coordDeriv f α y| ≤ M α := by
    intro y _ α hα
    have hsum : ∑ i : Fin 2, α i = 2 * k + 2 := (Finset.mem_piAntidiag.mp hα).1
    have hcd1 : ContDiff ℝ (∑ i : Fin 2, α i) (fun t : ℝ ↦ t ^ (2 * k + 2)) :=
      (contDiff_id.pow (2 * k + 2)).of_le (WithTop.coe_le_coe.mpr le_top)
    rw [coordDeriv_comp_proj_one_fin_two α hcd1 y, hsum]
    by_cases h0 : α 0 = 0
    · simp only [h0, M, ↓reduceIte]
      rw [iteratedDeriv_pow, Nat.descFactorial_self, Nat.sub_self, pow_zero, mul_one,
        abs_of_nonneg (Nat.cast_nonneg _)]
    · simp [h0, M]
  have hbound := anisotropic_box_quad_error_of_bound (p := 2 * k + 1)
    (rules := fun _ : Fin 2 ↦ gaussLegendreUnitRule k)
    (fun _ ↦ isInUnitInterval_gaussLegendreUnitRule k)
    (fun _ ↦ isExactOfDegree_gaussLegendreUnitRule k) hh hf_cd_all.continuous.continuousOn hf_cd hM
  rw [zero_add, tensorProdWeightNorm_gaussLegendre] at hbound
  let α₀ : Fin 2 → ℕ := ![0, 2 * k + 2]
  have hα₀_mem : α₀ ∈ Finset.piAntidiag Finset.univ ((2 * k + 1) + 1) :=
    Finset.mem_piAntidiag.mpr ⟨by simp [α₀, Fin.sum_univ_two], fun _ _ ↦ Finset.mem_univ _⟩
  have hsum_eq : ∑ α ∈ Finset.piAntidiag Finset.univ ((2 * k + 1) + 1),
      (∏ i : Fin 2, ((α i).factorial : ℝ))⁻¹ * (∏ i : Fin 2, h i ^ (α i + 1)) * M α =
      h₂ ^ (2 * k + 3) := by
    rw [Finset.sum_eq_single α₀]
    · simp only [α₀, h, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        Nat.factorial_zero, Nat.cast_one, one_mul, one_pow, M, ite_true]
      have hfac_ne : ((2 * k + 2).factorial : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      field_simp [hfac_ne]
    · intro α hα hne
      have hα0 : α 0 ≠ 0 := fun h0 ↦ hne (by
        have hsum := (Finset.mem_piAntidiag.mp hα).1
        rw [Fin.sum_univ_two, h0, zero_add] at hsum
        ext i; fin_cases i <;> simp [α₀, h0, hsum])
      simp [M, hα0]
    · intro hnot; exact absurd hα₀_mem hnot
  rw [boxGaussLegendreEval_apply]
  exact hbound.trans (by rw [hsum_eq]; exact le_of_eq (by rw [pow_succ]; ring))

/-- Concrete quadratic sharpness witness on `(0, 1) × (0, h₂)` for `k = 0` (2D midpoint rule):
`f(x) = x 1 ^ 2` incurs exact error `h₂ ^ 3 / 12`. -/
theorem boxGaussLegendreEval_fin_two_zero_quadratic_error {h₂ : ℝ} (hh₂ : 0 < h₂) :
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ x 1 ^ 2
    |(∫ y in (FiniteElement.openBox (0 : Fin 2 → ℝ) ![1, h₂] : Set (EuclideanSpace ℝ (Fin 2))),
        f y) - boxGaussLegendreEval 2 0 0 ![1, h₂] f| = h₂ ^ 3 / 12 := by
  intro f
  have hab : ∀ i : Fin 2, (0 : Fin 2 → ℝ) i < ![1, h₂] i := fun i ↦ by
    fin_cases i <;> [exact zero_lt_one; exact hh₂]
  have hfun : (fun x : EuclideanSpace ℝ (Fin 2) ↦ f (FiniteElement.boxAffineMap 0 ![1, h₂] x)) =
      fun x ↦ ∏ i : Fin 2, (![fun _ : ℝ ↦ (1 : ℝ), fun t ↦ (h₂ * t) ^ 2] i) (x i) := by
    ext x; simp [f, Fin.prod_univ_two, FiniteElement.boxAffineMap_apply]
  have hint : (∫ y in (FiniteElement.openBox (0 : Fin 2 → ℝ) ![1, h₂] :
      Set (EuclideanSpace ℝ (Fin 2))), f y) = h₂ ^ 3 / 3 := by
    rw [integral_openBox_eq_affine_pullback_real hab, hfun, integral_openBox_zero_one_prod,
      Fin.prod_univ_two, Fin.prod_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Pi.zero_apply, sub_zero, one_mul,
      intervalIntegral.integral_const, smul_eq_mul, mul_pow]
    rw [intervalIntegral.integral_const_mul, integral_pow]; norm_num; ring
  have hquad : boxGaussLegendreEval 2 0 0 ![1, h₂] f = h₂ ^ 3 / 4 := by
    rw [boxGaussLegendreEval_apply, boxEval_apply, smul_eq_mul, hfun, tensorProdEval_prod,
      Fin.prod_univ_two, Fin.prod_univ_two, UnitRule.eval_apply, UnitRule.eval_apply,
      Fin.sum_univ_one, Fin.sum_univ_one, gaussLegendreUnitRule_nodes,
      gaussLegendreUnitRule_zero_weights_zero, gaussLegendreUnitNodes_zero_zero]
    simp only [Fin.isValue, Matrix.cons_val_zero, Pi.zero_apply, sub_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, one_mul, Nat.succ_eq_add_one, Nat.reduceAdd, one_div,
      Matrix.cons_val', smul_eq_mul, mul_one]
    ring
  rw [hint, hquad, show h₂ ^ 3 / 3 - h₂ ^ 3 / 4 = h₂ ^ 3 / 12 by ring, abs_of_pos (by positivity)]

/-- Sharpness of exactness degree `2 * k + 1` on `(0, 1) × (0, h₂)` for every `k : ℕ`: there exists
`f ∈ FiniteElement.coordPolySubmodule ![0, 2 * k + 2]` with
`boxGaussLegendreEval 2 k 0 ![1, h₂] f = 0 < ∫ y in openBox 0 ![1, h₂], f y`. -/
theorem exists_not_exact_boxGaussLegendreEval_fin_two (k : ℕ) {h₂ : ℝ} (hh₂ : 0 < h₂) :
    ∃ f : EuclideanSpace ℝ (Fin 2) → ℝ,
      f ∈ FiniteElement.coordPolySubmodule ![0, 2 * k + 2] ∧
      boxGaussLegendreEval 2 k 0 ![1, h₂] f = 0 ∧
      0 < ∫ y in (FiniteElement.openBox (0 : Fin 2 → ℝ) ![1, h₂] :
        Set (EuclideanSpace ℝ (Fin 2))), f y := by
  let g₁ : ℝ → ℝ := fun t ↦ (∏ j : Fin (k + 1), (t - h₂ * gaussLegendreUnitNodes k j)) ^ 2
  let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ g₁ (x 1)
  have hab : ∀ i : Fin 2, (0 : Fin 2 → ℝ) i < ![1, h₂] i := fun i ↦ by
    fin_cases i <;> [exact zero_lt_one; exact hh₂]
  have hf_mem : f ∈ FiniteElement.coordPolySubmodule ![0, 2 * k + 2] := by
    let P : Polynomial ℝ := (∏ j : Fin (k + 1),
      (Polynomial.X - Polynomial.C (h₂ * gaussLegendreUnitNodes k j))) ^ 2
    have hP_deg : P.natDegree ≤ 2 * k + 2 := by
      have hprod_deg : (∏ j : Fin (k + 1),
          (Polynomial.X - Polynomial.C (h₂ * gaussLegendreUnitNodes k j))).natDegree = k + 1 := by
        rw [Polynomial.natDegree_prod_of_monic _ _ (fun _ _ ↦ Polynomial.monic_X_sub_C _),
          Finset.sum_congr rfl fun j _ ↦ Polynomial.natDegree_X_sub_C _]; simp
      exact Polynomial.natDegree_pow_le.trans (by rw [hprod_deg]; omega)
    have hf_P : f = ∑ m ∈ Finset.range (P.natDegree + 1),
        fun x : EuclideanSpace ℝ (Fin 2) ↦ P.coeff m * x 1 ^ m := by
      ext x; trans P.eval (x 1)
      · simp [f, g₁, P, Polynomial.eval_pow, Polynomial.eval_prod]
      · conv_lhs => rw [P.as_sum_range_C_mul_X_pow]
        simp [Polynomial.eval_finsetSum]
    rw [hf_P]
    refine Submodule.sum_mem _ fun m hm ↦ ?_
    have hm_le : m ≤ 2 * k + 2 := (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)).trans hP_deg
    have hsm : (fun x : EuclideanSpace ℝ (Fin 2) ↦ P.coeff m * x 1 ^ m) =
        P.coeff m • FiniteElement.monomialFun ![0, m] := by
      ext x; simp [FiniteElement.monomialFun_def, Fin.prod_univ_two]
    rw [hsm]
    refine Submodule.smul_mem _ _ (FiniteElement.monomialFun_mem_coordPolySubmodule fun i ↦ ?_)
    fin_cases i <;> simp [hm_le]
  have hquad : boxGaussLegendreEval 2 k 0 ![1, h₂] f = 0 := by
    rw [boxGaussLegendreEval_apply, boxEval_apply, smul_eq_mul,
      show tensorProdEval (fun _ : Fin 2 ↦ gaussLegendreUnitRule k)
          (fun x ↦ f (FiniteElement.boxAffineMap 0 ![1, h₂] x)) = 0 from by
        rw [tensorProdEval_apply]; refine Finset.sum_eq_zero fun idx _ ↦ ?_
        have hval : f (FiniteElement.boxAffineMap 0 ![1, h₂]
            (WithLp.toLp 2 (fun i ↦ (gaussLegendreUnitRule k).nodes (idx i)))) = 0 := by
          simp only [f, g₁, FiniteElement.boxAffineMap_apply, Pi.zero_apply, sub_zero,
            Matrix.cons_val_one, zero_add, gaussLegendreUnitRule_nodes]
          rw [Finset.prod_eq_zero (Finset.mem_univ (idx 1)) (sub_self _), zero_pow (by decide)]
        rw [hval, smul_zero], mul_zero]
  have hint : 0 < ∫ y in (FiniteElement.openBox (0 : Fin 2 → ℝ) ![1, h₂] :
      Set (EuclideanSpace ℝ (Fin 2))), f y := by
    rw [integral_openBox_eq_affine_pullback_real hab,
      show (fun x : EuclideanSpace ℝ (Fin 2) ↦ f (FiniteElement.boxAffineMap 0 ![1, h₂] x)) =
          fun x ↦ ∏ i : Fin 2, (![fun _ : ℝ ↦ (1 : ℝ), fun t ↦ g₁ (h₂ * t)] i) (x i) from by
        ext x; simp [f, Fin.prod_univ_two, FiniteElement.boxAffineMap_apply],
      integral_openBox_zero_one_prod, Fin.prod_univ_two, Fin.prod_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Pi.zero_apply, sub_zero, one_mul,
      intervalIntegral.integral_const, smul_eq_mul, mul_one]
    have hc_pos : 0 < g₁ (h₂ * 0) := by
      dsimp [g₁]; refine sq_pos_of_ne_zero (Finset.prod_ne_zero_iff.mpr fun j _ ↦ ?_)
      rw [mul_zero, zero_sub, neg_ne_zero]
      exact mul_ne_zero hh₂.ne' (gaussLegendreUnitNodes_mem_Ioo k j).1.ne'
    have hcont_g : Continuous (fun t : ℝ ↦ g₁ (h₂ * t)) := by dsimp [g₁]; fun_prop
    have hint01 : 0 < ∫ t in (0 : ℝ)..1, g₁ (h₂ * t) := by
      have hlt := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
        (a := (0 : ℝ)) (b := 1) zero_lt_one continuousOn_const hcont_g.continuousOn
        (fun t _ ↦ sq_nonneg _) ⟨0, Set.left_mem_Icc.mpr zero_le_one, hc_pos⟩
      simpa using hlt
    exact mul_pos hh₂ hint01
  exact ⟨f, hf_mem, hquad, hint⟩

end Witnesses

end Quadrature
