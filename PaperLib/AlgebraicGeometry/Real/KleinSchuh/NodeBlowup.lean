module

public import PaperLib.AlgebraicGeometry.Real.KleinSchuh.SmoothLocus

import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import TauCeti.Analysis.Complex.ImplicitFunction

/-!
# Local Analytic Blow-Up at Ordinary Double Points

For each ordinary double point $q \in \mathrm{Sing}_{\mathbb{C}}(F)$ of a `NodalPlaneCurve`, this
module proves nondegeneracy of the $2 \times 2$ affine Hessian, performs an invertible real linear
shear and polynomial blow-up $P_2(u, t u) = u^2 G(u, t)$, applies the holomorphic implicit function
theorem to extract the two analytic branches $w = u g_{\pm}(u)$ with distinct slopes, and proves
the local exhaustion lemma showing every nearby curve point lies on one of the two branches.

## Main declarations

* `PaperLib.AlgebraicGeometry.Real.KleinSchuh.NodeBlowupChart`: local sheared blow-up data at an
  ordinary double point $q$ inside a prescribed open neighborhood $V_q$.
* `PaperLib.AlgebraicGeometry.Real.KleinSchuh.singNhds`,
  `PaperLib.AlgebraicGeometry.Real.KleinSchuh.nodeData`:
  pairwise disjoint singular neighborhoods and chosen blow-up data at every node of `C`.
* `PaperLib.AlgebraicGeometry.Real.KleinSchuh.NodalPlaneCurve.BranchIdx`: finite index type of the
  $2 N(F)$ branches over all complex ordinary nodes of `C`.
-/

public section

noncomputable section

open Complex Filter Metric MvPolynomial Set Topology
open scoped ContDiff Manifold LinearAlgebra.Projectivization ComplexConjugate

namespace PaperLib.AlgebraicGeometry.Real.KleinSchuh

/-! ### Ordinary node blow-up and exhaustion lemma -/

/-- Shifted affine bivariate polynomial $Q(x, y) = F_{\mathbb{C}}(\mathrm{permVec}\;\sigma\;(x_0+x)
\;(y_0+y))$. -/
private def shiftAffPoly (P : MvPolynomial (Fin 3) ℂ) (σ : Equiv.Perm (Fin 3)) (x₀ y₀ : ℂ) :
    MvPolynomial (Fin 2) ℂ :=
  eval₂ MvPolynomial.C
    (fun k ↦ if k = σ 0 then MvPolynomial.C x₀ + X 0
      else if k = σ 1 then MvPolynomial.C y₀ + X 1 else 1) P

private theorem eval_shiftAffPoly (P : MvPolynomial (Fin 3) ℂ) (σ : Equiv.Perm (Fin 3))
    (x₀ y₀ x y : ℂ) :
    eval ![x, y] (shiftAffPoly P σ x₀ y₀) = eval (permVec σ (x₀ + x) (y₀ + y)) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [shiftAffPoly]
  | add p q hp hq =>
    simp only [shiftAffPoly, eval₂_add, eval_add] at hp hq ⊢
    rw [hp, hq]
  | mul_X p k hp =>
    simp only [shiftAffPoly, eval₂_mul, eval₂_X, eval_mul, eval_X] at hp ⊢
    rw [hp]
    congr 1
    have hk := σ.apply_symm_apply k
    generalize σ.symm k = m at hk
    subst hk
    have h01 : σ 0 ≠ σ 1 := fun h ↦ by have := σ.injective h; omega
    have h20 : σ 2 ≠ σ 0 := fun h ↦ by have := σ.injective h; omega
    have h21 : σ 2 ≠ σ 1 := fun h ↦ by have := σ.injective h; omega
    fin_cases m <;> simp [h01.symm, h20, h21]

private theorem pderiv_shiftAffPoly (P : MvPolynomial (Fin 3) ℂ) (σ : Equiv.Perm (Fin 3))
    (x₀ y₀ : ℂ) (a : Fin 2) :
    pderiv a (shiftAffPoly P σ x₀ y₀) = shiftAffPoly (pderiv (σ a.castSucc) P) σ x₀ y₀ := by
  induction P using MvPolynomial.induction_on with
  | C c => simp [shiftAffPoly]
  | add p q hp hq =>
    simp only [shiftAffPoly, eval₂_add, map_add] at hp hq ⊢
    rw [hp, hq]
  | mul_X p k hp =>
    simp only [shiftAffPoly, eval₂_mul, eval₂_X, pderiv_mul] at hp ⊢
    rw [hp]
    have hlin : pderiv a
        (if k = σ 0 then MvPolynomial.C x₀ + X 0
          else if k = σ 1 then MvPolynomial.C y₀ + X 1 else (1 : MvPolynomial (Fin 2) ℂ)) =
        eval₂ MvPolynomial.C
          (fun m ↦ if m = σ 0 then MvPolynomial.C x₀ + X 0
            else if m = σ 1 then MvPolynomial.C y₀ + X 1 else 1)
          (pderiv (σ a.castSucc) (X k)) := by
      have hk := σ.apply_symm_apply k
      generalize σ.symm k = m at hk
      subst hk
      have h01 : σ 0 ≠ σ 1 := fun h ↦ by have := σ.injective h; omega
      have h20 : σ 2 ≠ σ 0 := fun h ↦ by have := σ.injective h; omega
      have h21 : σ 2 ≠ σ 1 := fun h ↦ by have := σ.injective h; omega
      fin_cases a <;> fin_cases m <;>
        simp [h01, h01.symm, h20, h21]
    rw [hlin, eval₂_add, eval₂_mul, eval₂_mul, eval₂_X]

/-- Linearly sheared bivariate polynomial $P_2(u, w) = Q(a u + b w, c u + d w)$ with real
coefficients $a, b, c, d \in \mathbb{R}$. -/
private def shearPoly (Q : MvPolynomial (Fin 2) ℂ) (a b c d : ℝ) : MvPolynomial (Fin 2) ℂ :=
  eval₂ MvPolynomial.C
    (fun i : Fin 2 ↦ match i with
      | 0 => MvPolynomial.C (a : ℂ) * X 0 + MvPolynomial.C (b : ℂ) * X 1
      | 1 => MvPolynomial.C (c : ℂ) * X 0 + MvPolynomial.C (d : ℂ) * X 1) Q

private theorem eval_shearPoly (Q : MvPolynomial (Fin 2) ℂ) (a b c d : ℝ) (u w : ℂ) :
    eval ![u, w] (shearPoly Q a b c d) =
      eval ![(a : ℂ) * u + (b : ℂ) * w, (c : ℂ) * u + (d : ℂ) * w] Q := by
  induction Q using MvPolynomial.induction_on with
  | C r => simp [shearPoly]
  | add p q hp hq =>
    simp only [shearPoly, eval₂_add, eval_add] at hp hq ⊢
    rw [hp, hq]
  | mul_X p i hp =>
    simp only [shearPoly, eval₂_mul, eval₂_X, eval_mul, eval_X] at hp ⊢
    rw [hp]
    fin_cases i <;> simp

private theorem pderiv_shearPoly (R : MvPolynomial (Fin 2) ℂ) (a b c d' : ℝ) :
    pderiv 0 (shearPoly R a b c d') =
      MvPolynomial.C (a : ℂ) * shearPoly (pderiv 0 R) a b c d' +
        MvPolynomial.C (c : ℂ) * shearPoly (pderiv 1 R) a b c d' ∧
    pderiv 1 (shearPoly R a b c d') =
      MvPolynomial.C (b : ℂ) * shearPoly (pderiv 0 R) a b c d' +
        MvPolynomial.C (d' : ℂ) * shearPoly (pderiv 1 R) a b c d' := by
  induction R using MvPolynomial.induction_on with
  | C r => simp [shearPoly]
  | add p q hp hq =>
    simp only [shearPoly, eval₂_add, map_add, mul_add] at hp hq ⊢
    exact ⟨by rw [hp.1, hq.1]; ring, by rw [hp.2, hq.2]; ring⟩
  | mul_X p i hp =>
    simp only [shearPoly, eval₂_mul, eval₂_X, pderiv_mul] at hp ⊢
    fin_cases i
    · dsimp only [Fin.zero_eta]
      have h0 : pderiv (0 : Fin 2) (X (0 : Fin 2) : MvPolynomial (Fin 2) ℂ) = 1 := pderiv_X_self 0
      have h1 : pderiv (1 : Fin 2) (X (0 : Fin 2) : MvPolynomial (Fin 2) ℂ) = 0 :=
        pderiv_X_of_ne (by decide)
      have hd0 : pderiv (0 : Fin 2) (MvPolynomial.C (a : ℂ) * X 0 + MvPolynomial.C (b : ℂ) * X 1) =
          MvPolynomial.C (a : ℂ) := by
        simp [map_add, pderiv_X_of_ne (by decide : (1 : Fin 2) ≠ 0)]
      have hd1 : pderiv (1 : Fin 2) (MvPolynomial.C (a : ℂ) * X 0 + MvPolynomial.C (b : ℂ) * X 1) =
          MvPolynomial.C (b : ℂ) := by
        simp [map_add, pderiv_X_of_ne (by decide : (0 : Fin 2) ≠ 1)]
      rw [h0, h1, hd0, hd1, hp.1, hp.2]
      simp only [eval₂_add, eval₂_mul, eval₂_X, mul_one, mul_zero, add_zero]
      exact ⟨by ring, by ring⟩
    · dsimp only [Fin.mk_one]
      have h0 : pderiv (0 : Fin 2) (X (1 : Fin 2) : MvPolynomial (Fin 2) ℂ) = 0 :=
        pderiv_X_of_ne (by decide)
      have h1 : pderiv (1 : Fin 2) (X (1 : Fin 2) : MvPolynomial (Fin 2) ℂ) = 1 := pderiv_X_self 1
      have hd0 : pderiv (0 : Fin 2) (MvPolynomial.C (c : ℂ) * X 0 + MvPolynomial.C (d' : ℂ) * X 1) =
          MvPolynomial.C (c : ℂ) := by
        simp [map_add, pderiv_X_of_ne (by decide : (1 : Fin 2) ≠ 0)]
      have hd1 : pderiv (1 : Fin 2) (MvPolynomial.C (c : ℂ) * X 0 + MvPolynomial.C (d' : ℂ) * X 1) =
          MvPolynomial.C (d' : ℂ) := by
        simp [map_add, pderiv_X_of_ne (by decide : (0 : Fin 2) ≠ 1)]
      rw [h0, h1, hd0, hd1, hp.1, hp.2]
      simp only [eval₂_add, eval₂_mul, eval₂_X, mul_one, mul_zero, add_zero]
      exact ⟨by ring, by ring⟩

/-- At an ordinary node `v₀ = permVec σ x₀ y₀`, the 2×2 affine Hessian is nondegenerate. -/
private theorem affine_hessian_det_ne_zero {C : NodalPlaneCurve} {σ : Equiv.Perm (Fin 3)}
    {x₀ y₀ : ℂ}
    (hnode : IsOrdinaryNode C.FC (permVec σ x₀ y₀)) :
    let v₀ := permVec σ x₀ y₀
    eval v₀ (pderiv (σ 0) (pderiv (σ 0) C.FC)) * eval v₀ (pderiv (σ 1) (pderiv (σ 1) C.FC)) -
      eval v₀ (pderiv (σ 0) (pderiv (σ 1) C.FC)) ^ 2 ≠ 0 := by
  dsimp only
  intro hdet
  set v₀ := permVec σ x₀ y₀
  set A := eval v₀ (pderiv (σ 0) (pderiv (σ 0) C.FC))
  set B := eval v₀ (pderiv (σ 0) (pderiv (σ 1) C.FC))
  set D := eval v₀ (pderiv (σ 1) (pderiv (σ 1) C.FC))
  have hAB_BA : eval v₀ (pderiv (σ 1) (pderiv (σ 0) C.FC)) = B := by rw [pderiv_comm]
  have hex : ∃ u₀ u₁ : ℂ, (u₀ ≠ 0 ∨ u₁ ≠ 0) ∧ A * u₀ + B * u₁ = 0 ∧ B * u₀ + D * u₁ = 0 := by
    by_cases hA : A ≠ 0
    · refine ⟨-B, A, Or.inr hA, by ring, ?_⟩
      linear_combination hdet
    · push Not at hA
      have hB : B = 0 := by
        rw [hA, zero_mul, zero_sub, neg_eq_zero] at hdet
        exact eq_zero_of_pow_eq_zero hdet
      exact ⟨1, 0, Or.inl one_ne_zero, by simp [hA, hB], by simp [hB]⟩
  obtain ⟨u₀, u₁, hu, hrow0, hrow1⟩ := hex
  let w : Fin 3 → ℂ := ![u₀, u₁, 0] ∘ σ.symm
  have hw0 : w (σ 0) = u₀ := by simp [w]
  have hw1 : w (σ 1) = u₁ := by simp [w]
  have hw2 : w (σ 2) = 0 := by simp [w]
  have hsum_perm : ∀ f : Fin 3 → ℂ, (∑ j : Fin 3, f j) = f (σ 0) + f (σ 1) + f (σ 2) := fun f ↦ by
    rw [← Equiv.sum_comp σ, Fin.sum_univ_three]
  have hker0 : ∑ j : Fin 3, eval v₀ (pderiv (σ 0) (pderiv j C.FC)) * w j = 0 := by
    rw [hsum_perm, hw0, hw1, hw2, mul_zero, add_zero]
    exact hrow0
  have hker1 : ∑ j : Fin 3, eval v₀ (pderiv (σ 1) (pderiv j C.FC)) * w j = 0 := by
    rw [hsum_perm, hw0, hw1, hw2, mul_zero, add_zero, hAB_BA]
    exact hrow1
  have hker2 : ∑ j : Fin 3, eval v₀ (pderiv (σ 2) (pderiv j C.FC)) * w j = 0 := by
    have heul : ∀ j : Fin 3, ∑ i : Fin 3, v₀ i * eval v₀ (pderiv i (pderiv j C.FC)) = 0 :=
        fun j ↦ by
      have h' : eval v₀ (firstPolar v₀ (pderiv j C.FC)) = 0 := by
        rw [eval_firstPolar_self C.hFC.pderiv, hnode.1.2 j, smul_zero]
      simpa [eval_firstPolar] using h'
    have htot : ∑ i : Fin 3, v₀ i * ∑ j : Fin 3, eval v₀ (pderiv i (pderiv j C.FC)) * w j = 0 := by
      calc ∑ i : Fin 3, v₀ i * ∑ j : Fin 3, eval v₀ (pderiv i (pderiv j C.FC)) * w j
          = ∑ i : Fin 3, ∑ j : Fin 3, (v₀ i * eval v₀ (pderiv i (pderiv j C.FC))) * w j := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun j _ ↦ by ring
        _ = ∑ j : Fin 3, (∑ i : Fin 3, v₀ i * eval v₀ (pderiv i (pderiv j C.FC))) * w j := by
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun j _ ↦ by rw [Finset.sum_mul]
        _ = 0 := Finset.sum_eq_zero fun j _ ↦ by rw [heul j, zero_mul]
    rw [hsum_perm, hker0, hker1, mul_zero, mul_zero, zero_add, zero_add,
      show v₀ (σ 2) = 1 by simp [v₀], one_mul] at htot
    exact htot
  have hker : ∀ i : Fin 3, ∑ j : Fin 3, eval v₀ (pderiv i (pderiv j C.FC)) * w j = 0 := fun i ↦ by
    have hi := σ.apply_symm_apply i
    generalize σ.symm i = m at hi
    subst hi
    fin_cases m
    · exact hker0
    · exact hker1
    · exact hker2
  obtain ⟨c, hc⟩ := hnode.2 w hker
  have hc0 : c = 0 := by
    have h2 := congr_fun hc (σ 2)
    simpa [hw2, v₀] using h2.symm
  rw [hc0, zero_smul] at hc
  rcases hu with h0 | h1
  · exact h0 (by simpa [hw0] using congr_fun hc (σ 0))
  · exact h1 (by simpa [hw1] using congr_fun hc (σ 1))

/-- Coefficient of a bivariate monomial `(a, b)` in `P` computed via iterated partial derivatives
at `(0, 0)` for total degree `≤ 2`. -/
private theorem coeff_zero_zero_eq_eval (P : MvPolynomial (Fin 2) ℂ) :
    P.coeff 0 = eval ![0, 0] P := by
  rw [eval_eq']
  rw [Finset.sum_eq_single 0]
  · simp
  · intro m _ hm0
    have hex : ∃ i : Fin 2, m i ≠ 0 := by
      by_contra h
      push Not at h
      exact hm0 (Finsupp.ext h)
    obtain ⟨i, hi⟩ := hex
    have hprod : (∏ j : Fin 2, (![(0 : ℂ), 0] j) ^ m j) = 0 := by
      refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
      have hv : (![(0 : ℂ), 0] i) = 0 := by fin_cases i <;> rfl
      rw [hv, zero_pow hi]
    rw [hprod, mul_zero]
  · intro h0
    simp [notMem_support_iff.mp h0]

private theorem coeff_single_eq_eval_pderiv (P : MvPolynomial (Fin 2) ℂ) (i : Fin 2) :
    P.coeff (Finsupp.single i 1) = eval ![0, 0] (pderiv i P) := by
  rw [← coeff_zero_zero_eq_eval, coeff_pderiv]
  simp

private theorem coeff_single_two_eq (P : MvPolynomial (Fin 2) ℂ) (i : Fin 2) :
    2 * P.coeff (Finsupp.single i 2) = eval ![0, 0] (pderiv i (pderiv i P)) := by
  rw [← coeff_zero_zero_eq_eval, coeff_pderiv, coeff_pderiv]
  have h1 : (0 : Fin 2 →₀ ℕ) + Finsupp.single i 1 + Finsupp.single i 1 = Finsupp.single i 2 := by
    ext j; by_cases hj : j = i <;> simp [hj]
  rw [h1]
  simp only [Finsupp.coe_zero, Pi.zero_apply, Finsupp.single_eq_same, zero_add]
  push_cast
  ring

private theorem coeff_one_one_eq (P : MvPolynomial (Fin 2) ℂ) :
    P.coeff (Finsupp.single 0 1 + Finsupp.single 1 1) = eval ![0, 0] (pderiv 0 (pderiv 1 P)) := by
  rw [← coeff_zero_zero_eq_eval, coeff_pderiv, coeff_pderiv]
  have h1 : (0 : Fin 2 →₀ ℕ) + Finsupp.single 0 1 + Finsupp.single 1 1 =
      Finsupp.single 0 1 + Finsupp.single 1 1 := by rw [zero_add]
  rw [h1]
  simp [add_comm]

/-- Blow-up polynomial `G(u, t)` such that `P(u, t * u) = u^2 * G(u, t)` when `P` vanishes to
order `≥ 2` at `(0, 0)`. -/
private def blowupPoly (P : MvPolynomial (Fin 2) ℂ) : MvPolynomial (Fin 2) ℂ :=
  ∑ m ∈ P.support, MvPolynomial.C (P.coeff m) * X 0 ^ (m 0 + m 1 - 2) * X 1 ^ (m 1)

private theorem deg_ge_two_of_mem_support {P : MvPolynomial (Fin 2) ℂ}
    (h0 : eval ![0, 0] P = 0)
    (h10 : eval ![0, 0] (pderiv 0 P) = 0)
    (h11 : eval ![0, 0] (pderiv 1 P) = 0)
    {m : Fin 2 →₀ ℕ} (hm : m ∈ P.support) : 2 ≤ m 0 + m 1 := by
  by_contra hlt
  have hne : P.coeff m ≠ 0 := mem_support_iff.mp hm
  have hcases : m = 0 ∨ m = Finsupp.single 0 1 ∨ m = Finsupp.single 1 1 := by
    have h01 : m 0 + m 1 = 0 ∨ m 0 + m 1 = 1 := by omega
    rcases h01 with hsum0 | hsum1
    · left
      ext i; fin_cases i <;> simp <;> omega
    · by_cases hm0 : m 0 = 1
      · right; left
        ext i; fin_cases i <;> simp <;> omega
      · right; right
        ext i; fin_cases i <;> simp <;> omega
  rcases hcases with rfl | rfl | rfl
  · exact hne (by rw [coeff_zero_zero_eq_eval, h0])
  · exact hne (by rw [coeff_single_eq_eval_pderiv, h10])
  · exact hne (by rw [coeff_single_eq_eval_pderiv, h11])

private theorem eval_blowupPoly_mul (P : MvPolynomial (Fin 2) ℂ)
    (h0 : eval ![0, 0] P = 0)
    (h10 : eval ![0, 0] (pderiv 0 P) = 0)
    (h11 : eval ![0, 0] (pderiv 1 P) = 0)
    (u t : ℂ) :
    eval ![u, t * u] P = u ^ 2 * eval ![u, t] (blowupPoly P) := by
  rw [eval_eq', blowupPoly, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have h2 : 2 ≤ m 0 + m 1 := deg_ge_two_of_mem_support h0 h10 h11 hm
  rw [Fin.prod_univ_two]
  simp only [eval_mul, eval_C, eval_pow, eval_X, Matrix.cons_val_zero, Matrix.cons_val_one, mul_pow]
  have hpow : u ^ 2 * u ^ (m 0 + m 1 - 2) = u ^ m 0 * u ^ m 1 := by
    rw [← pow_add, ← pow_add, Nat.add_sub_of_le h2]
  calc P.coeff m * (u ^ m 0 * (t ^ m 1 * u ^ m 1))
      = P.coeff m * (u ^ m 0 * u ^ m 1) * t ^ m 1 := by ring
    _ = P.coeff m * (u ^ 2 * u ^ (m 0 + m 1 - 2)) * t ^ m 1 := by rw [hpow]
    _ = u ^ 2 * (P.coeff m * u ^ (m 0 + m 1 - 2) * t ^ m 1) := by ring

private theorem eval_blowupPoly_zero (P : MvPolynomial (Fin 2) ℂ)
    (h0 : eval ![0, 0] P = 0)
    (h10 : eval ![0, 0] (pderiv 0 P) = 0)
    (h11 : eval ![0, 0] (pderiv 1 P) = 0)
    (t : ℂ) :
    eval ![0, t] (blowupPoly P) =
      (1 / 2 : ℂ) * (eval ![0, 0] (pderiv 0 (pderiv 0 P)) +
        2 * eval ![0, 0] (pderiv 0 (pderiv 1 P)) * t +
        eval ![0, 0] (pderiv 1 (pderiv 1 P)) * t ^ 2) := by
  let m20 : Fin 2 →₀ ℕ := Finsupp.single 0 2
  let m11 : Fin 2 →₀ ℕ := Finsupp.single 0 1 + Finsupp.single 1 1
  let m02 : Fin 2 →₀ ℕ := Finsupp.single 1 2
  have hsum : eval ![0, t] (blowupPoly P) =
      P.coeff m20 + P.coeff m11 * t + P.coeff m02 * t ^ 2 := by
    rw [blowupPoly, map_sum]
    have hterm : ∀ m ∈ P.support,
        eval ![0, t] (MvPolynomial.C (P.coeff m) * X 0 ^ (m 0 + m 1 - 2) * X 1 ^ m 1) =
        if m = m20 then P.coeff m20
        else if m = m11 then P.coeff m11 * t
        else if m = m02 then P.coeff m02 * t ^ 2
        else 0 := fun m hm ↦ by
      have h2 := deg_ge_two_of_mem_support h0 h10 h11 hm
      by_cases hgt : m 0 + m 1 - 2 = 0
      · have hsum2 : m 0 + m 1 = 2 := by omega
        have hcases : m = m20 ∨ m = m11 ∨ m = m02 := by
          have : m 0 = 2 ∨ m 0 = 1 ∨ m 0 = 0 := by omega
          rcases this with h | h | h
          · left; ext i; fin_cases i <;> simp [m20] <;> omega
          · right; left; ext i; fin_cases i <;> simp [m11] <;> omega
          · right; right; ext i; fin_cases i <;> simp [m02] <;> omega
        have hne1 : m11 ≠ m20 := fun h ↦ by
          have := congrArg (fun f : Fin 2 →₀ ℕ ↦ f 0) h; simp [m11, m20] at this
        have hne2 : m02 ≠ m20 := fun h ↦ by
          have := congrArg (fun f : Fin 2 →₀ ℕ ↦ f 0) h; simp [m02, m20] at this
        have hne3 : m02 ≠ m11 := fun h ↦ by
          have := congrArg (fun f : Fin 2 →₀ ℕ ↦ f 0) h; simp [m02, m11] at this
        rcases hcases with rfl | rfl | rfl
        · simp [m20]
        · simp [m11, hne1]
        · simp [m02, hne2, hne3]
      · have hne1 : m ≠ m20 := fun h ↦ hgt (by subst h; simp [m20])
        have hne2 : m ≠ m11 := fun h ↦ hgt (by subst h; simp [m11])
        have hne3 : m ≠ m02 := fun h ↦ hgt (by subst h; simp [m02])
        simp [hne1, hne2, hne3, zero_pow hgt]
    rw [Finset.sum_congr rfl hterm]
    have hadd : ∀ (S : Finset (Fin 2 →₀ ℕ)) (x : Fin 2 →₀ ℕ) (v : ℂ),
        (∑ m ∈ S, if m = x then v else 0) = if x ∈ S then v else 0 := fun S x v ↦ by
      simp
    have hsplit : ∀ m : Fin 2 →₀ ℕ,
        (if m = m20 then P.coeff m20
          else if m = m11 then P.coeff m11 * t
          else if m = m02 then P.coeff m02 * t ^ 2 else 0) =
        (if m = m20 then P.coeff m20 else 0) +
        (if m = m11 then P.coeff m11 * t else 0) +
        (if m = m02 then P.coeff m02 * t ^ 2 else 0) := fun m ↦ by
      have hne1 : m11 ≠ m20 := fun h ↦ by
        have := congrArg (fun f : Fin 2 →₀ ℕ ↦ f 0) h; simp [m11, m20] at this
      have hne2 : m02 ≠ m20 := fun h ↦ by
        have := congrArg (fun f : Fin 2 →₀ ℕ ↦ f 0) h; simp [m02, m20] at this
      have hne3 : m02 ≠ m11 := fun h ↦ by
        have := congrArg (fun f : Fin 2 →₀ ℕ ↦ f 0) h; simp [m02, m11] at this
      by_cases h1 : m = m20
      · subst h1; simp [hne1.symm, hne2.symm]
      · by_cases h2 : m = m11
        · subst h2; simp [h1, hne3.symm]
        · by_cases h3 : m = m02
          · subst h3; simp [h1, h2]
          · simp [h1, h2, h3]
    simp_rw [hsplit, Finset.sum_add_distrib, hadd]
    have hc : ∀ (x : Fin 2 →₀ ℕ) (c : ℂ),
        (if x ∈ P.support then P.coeff x * c else 0) = P.coeff x * c := fun x c ↦ by
      split_ifs with hx
      · rfl
      · rw [notMem_support_iff.mp hx, zero_mul]
    have hc0 : (if m20 ∈ P.support then P.coeff m20 else 0) = P.coeff m20 := by
      split_ifs with hx
      · rfl
      · exact (notMem_support_iff.mp hx).symm
    rw [hc0, hc, hc]
  rw [hsum]
  have h20 := coeff_single_two_eq P 0
  have h11' := coeff_one_one_eq P
  have h02 := coeff_single_two_eq P 1
  change 2 * P.coeff m20 = _ at h20
  change P.coeff m11 = _ at h11'
  change 2 * P.coeff m02 = _ at h02
  rw [← h20, ← h11', ← h02]
  ring

/-- Holomorphy of `(u, t) ↦ eval ![u, t] P` for any bivariate polynomial `P`. -/
private theorem differentiable_eval_fin2 (P : MvPolynomial (Fin 2) ℂ) :
    Differentiable ℂ (fun p : ℂ × ℂ ↦ eval ![p.1, p.2] P) := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    simp only [eval_C]
    exact differentiable_const a
  | add p q hp hq =>
    simp only [eval_add]
    exact hp.add hq
  | mul_X p i hp =>
    simp only [eval_mul, eval_X]
    refine hp.mul ?_
    fin_cases i
    · simp
    · simp

/-- Exhaustion bound for a bivariate polynomial `P` vanishing to order 2 at `(0, 0)` with
nonzero `w^2` coefficient `C₂ ≠ 0`: near `(0, 0)`, every nonzero root has `u ≠ 0` and
`‖w / u‖ ≤ K`. -/
private theorem blowup_slope_bound {P : MvPolynomial (Fin 2) ℂ}
    (h0 : eval ![0, 0] P = 0)
    (h10 : eval ![0, 0] (pderiv 0 P) = 0)
    (h11 : eval ![0, 0] (pderiv 1 P) = 0)
    (hC₂ : eval ![0, 0] (pderiv 1 (pderiv 1 P)) ≠ 0) :
    ∃ (K : ℝ) (δ₀ : ℝ), 1 ≤ K ∧ 0 < δ₀ ∧
      ∀ u w : ℂ, ‖u‖ < δ₀ → ‖w‖ < δ₀ → (u ≠ 0 ∨ w ≠ 0) →
        eval ![u, w] P = 0 → u ≠ 0 ∧ ‖w / u‖ ≤ K := by
  let m20 : Fin 2 →₀ ℕ := Finsupp.single 0 2
  let m11 : Fin 2 →₀ ℕ := Finsupp.single 0 1 + Finsupp.single 1 1
  let m02 : Fin 2 →₀ ℕ := Finsupp.single 1 2
  set c20 := P.coeff m20
  set c11 := P.coeff m11
  set c02 := P.coeff m02
  have hc02 : c02 ≠ 0 := by
    intro hc
    apply hC₂
    rw [← coeff_single_two_eq P 1]
    change 2 * c02 = 0
    rw [hc, mul_zero]
  have hc02_pos : 0 < ‖c02‖ := norm_pos_iff.mpr hc02
  set M : ℝ := ∑ m ∈ P.support, ‖P.coeff m‖
  have hM_nonneg : 0 ≤ M := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  set K : ℝ := max 1 (4 * (‖c11‖ + ‖c20‖ + 1) / ‖c02‖)
  have hK1 : 1 ≤ K := le_max_left _ _
  have hK_pos : 0 < K := lt_of_lt_of_le zero_lt_one hK1
  have hK_bound : (‖c11‖ + ‖c20‖) / K < ‖c02‖ / 2 := by
    have hK_ge : 4 * (‖c11‖ + ‖c20‖ + 1) / ‖c02‖ ≤ K := le_max_right _ _
    have h1 : 4 * (‖c11‖ + ‖c20‖ + 1) ≤ K * ‖c02‖ := (div_le_iff₀ hc02_pos).mp hK_ge
    rw [div_lt_iff₀ hK_pos]
    nlinarith [norm_nonneg c11, norm_nonneg c20]
  set δ₀ : ℝ := min (1 / 2) (‖c02‖ / (4 * (M + 1)))
  have hδ₀_pos : 0 < δ₀ := lt_min (by norm_num) (div_pos hc02_pos (by positivity))
  have hδ₀_le1 : δ₀ ≤ 1 := (min_le_left _ _).trans (by norm_num)
  refine ⟨K, δ₀, hK1, hδ₀_pos, fun u w hu hw huw hPw ↦ ?_⟩
  -- Suppose for contradiction that `‖w‖ > K * ‖u‖` (which includes `u = 0, w ≠ 0`).
  suffices hle : ‖w‖ ≤ K * ‖u‖ by
    have hu_ne : u ≠ 0 := by
      intro hu0
      rw [hu0, norm_zero, mul_zero] at hle
      have hw0 : w = 0 := norm_le_zero_iff.mp hle
      exact huw.elim (fun h ↦ h hu0) (fun h ↦ h hw0)
    refine ⟨hu_ne, ?_⟩
    rw [norm_div, div_le_iff₀ (norm_pos_iff.mpr hu_ne)]
    exact hle
  by_contra hgt
  push Not at hgt
  have hw_pos : 0 < ‖w‖ := lt_of_le_of_lt (mul_nonneg hK_pos.le (norm_nonneg u)) hgt
  have hw_ne : w ≠ 0 := norm_pos_iff.mp hw_pos
  -- Rewrite `eval ![u, w] P = c02 * w^2 + remainder` and bound `‖remainder‖ < ‖c02‖ * ‖w‖^2`.
  have hdecomp : eval ![u, w] P =
      c02 * w ^ 2 + ∑ m ∈ P.support.erase m02, P.coeff m * u ^ m 0 * w ^ m 1 := by
    rw [eval_eq']
    have hterm : ∀ m ∈ P.support,
        P.coeff m * (∏ i : Fin 2, (![u, w] i) ^ m i) = P.coeff m * u ^ m 0 * w ^ m 1 :=
      fun m _ ↦ by
        rw [Fin.prod_univ_two]
        simp [mul_assoc]
    rw [Finset.sum_congr rfl hterm]
    have hm02_mem : m02 ∈ P.support := mem_support_iff.mpr hc02
    rw [← Finset.add_sum_erase _ _ hm02_mem]
    simp [c02, m02]
  have hrem_lt : ‖∑ m ∈ P.support.erase m02, P.coeff m * u ^ m 0 * w ^ m 1‖ <
      ‖c02‖ * ‖w‖ ^ 2 := by
    have hru : ‖u‖ / ‖w‖ ≤ 1 / K := by
      rw [div_le_div_iff₀ hw_pos hK_pos, one_mul, mul_comm]
      exact hgt.le
    have hru_le1 : ‖u‖ / ‖w‖ ≤ 1 := hru.trans (div_le_one_of_le₀ hK1 hK_pos.le)
    have hu_le_w : ‖u‖ ≤ ‖w‖ := by
      have := (div_le_one hw_pos).mp hru_le1
      exact this
    -- Bound each term `m ∈ P.support.erase m02` by splitting `m 0 + m 1 = 2` vs `≥ 3`.
    have hdeg2_bound : ∀ m ∈ P.support.erase m02,
        ‖P.coeff m * u ^ m 0 * w ^ m 1‖ ≤
          (if m = m20 then ‖c20‖ / K
           else if m = m11 then ‖c11‖ / K
           else ‖P.coeff m‖ * δ₀) * ‖w‖ ^ 2 := by
      intro m hm
      have hm_supp : m ∈ P.support := Finset.mem_of_mem_erase hm
      have hm_ne : m ≠ m02 := Finset.ne_of_mem_erase hm
      have h2 := deg_ge_two_of_mem_support h0 h10 h11 hm_supp
      rw [norm_mul, norm_mul, norm_pow, norm_pow]
      by_cases hsum2 : m 0 + m 1 = 2
      · have hcases : m = m20 ∨ m = m11 := by
          have : m 0 = 2 ∨ m 0 = 1 ∨ m 0 = 0 := by omega
          rcases this with h | h | h
          · left; ext i; fin_cases i <;> simp [m20] <;> omega
          · right; ext i; fin_cases i <;> simp [m11] <;> omega
          · exfalso; apply hm_ne; ext i; fin_cases i <;> simp [m02] <;> omega
        have hne11 : m11 ≠ m20 := fun h ↦ by
          have := congrArg (fun f : Fin 2 →₀ ℕ ↦ f 0) h; simp [m11, m20] at this
        rcases hcases with rfl | rfl
        · simp only [↓reduceIte, m20, Finsupp.single_eq_same,
            Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0), pow_zero, mul_one]
          have hsq : ‖u‖ ^ 2 ≤ (1 / K) * ‖w‖ ^ 2 := by
            have hu1 : ‖u‖ ≤ ‖w‖ / K := by
              rw [le_div_iff₀ hK_pos, mul_comm]; exact hgt.le
            calc ‖u‖ ^ 2 = ‖u‖ * ‖u‖ := sq ‖u‖
              _ ≤ ‖w‖ * (‖w‖ / K) := mul_le_mul hu_le_w hu1 (norm_nonneg u) hw_pos.le
              _ = (1 / K) * ‖w‖ ^ 2 := by ring
          calc ‖P.coeff m20‖ * ‖u‖ ^ 2
              ≤ ‖c20‖ * ((1 / K) * ‖w‖ ^ 2) := mul_le_mul_of_nonneg_left hsq (norm_nonneg _)
            _ = ‖c20‖ / K * ‖w‖ ^ 2 := by ring
        · simp only [hne11, ↓reduceIte, m11, Finsupp.add_apply, Finsupp.single_eq_same,
            Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0),
            Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1), add_zero, zero_add, pow_one]
          have hu1 : ‖u‖ ≤ ‖w‖ / K := by
            rw [le_div_iff₀ hK_pos, mul_comm]; exact hgt.le
          calc ‖P.coeff m11‖ * ‖u‖ * ‖w‖
              ≤ ‖c11‖ * (‖w‖ / K) * ‖w‖ := by
                gcongr
            _ = ‖c11‖ / K * ‖w‖ ^ 2 := by ring
      · have h3 : 3 ≤ m 0 + m 1 := by omega
        have hne20 : m ≠ m20 := fun h ↦ hsum2 (by subst h; simp [m20])
        have hne11 : m ≠ m11 := fun h ↦ hsum2 (by subst h; simp [m11])
        simp only [hne20, hne11, ↓reduceIte]
        have hpow : ‖u‖ ^ m 0 * ‖w‖ ^ m 1 ≤ δ₀ * ‖w‖ ^ 2 := by
          calc ‖u‖ ^ m 0 * ‖w‖ ^ m 1
              ≤ ‖w‖ ^ m 0 * ‖w‖ ^ m 1 :=
                mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg u) hu_le_w _)
                  (pow_nonneg hw_pos.le _)
            _ = ‖w‖ ^ (m 0 + m 1) := (pow_add _ _ _).symm
            _ = ‖w‖ ^ (m 0 + m 1 - 2) * ‖w‖ ^ 2 := by
                rw [← pow_add, Nat.sub_add_cancel h2]
            _ ≤ δ₀ * ‖w‖ ^ 2 := by
                refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
                have hk1 : 1 ≤ m 0 + m 1 - 2 := by omega
                calc ‖w‖ ^ (m 0 + m 1 - 2)
                    ≤ δ₀ ^ (m 0 + m 1 - 2) := pow_le_pow_left₀ hw_pos.le hw.le _
                  _ ≤ δ₀ ^ 1 := pow_le_pow_of_le_one hδ₀_pos.le hδ₀_le1 hk1
                  _ = δ₀ := pow_one δ₀
        calc ‖P.coeff m‖ * ‖u‖ ^ m 0 * ‖w‖ ^ m 1
            = ‖P.coeff m‖ * (‖u‖ ^ m 0 * ‖w‖ ^ m 1) := mul_assoc _ _ _
          _ ≤ ‖P.coeff m‖ * (δ₀ * ‖w‖ ^ 2) := mul_le_mul_of_nonneg_left hpow (norm_nonneg _)
          _ = ‖P.coeff m‖ * δ₀ * ‖w‖ ^ 2 := by ring
    calc ‖∑ m ∈ P.support.erase m02, P.coeff m * u ^ m 0 * w ^ m 1‖
        ≤ ∑ m ∈ P.support.erase m02, ‖P.coeff m * u ^ m 0 * w ^ m 1‖ := norm_sum_le _ _
      _ ≤ ∑ m ∈ P.support.erase m02,
            ((if m = m20 then ‖c20‖ / K
              else if m = m11 then ‖c11‖ / K
              else ‖P.coeff m‖ * δ₀) * ‖w‖ ^ 2) := Finset.sum_le_sum hdeg2_bound
      _ = (∑ m ∈ P.support.erase m02,
            if m = m20 then ‖c20‖ / K
            else if m = m11 then ‖c11‖ / K
            else ‖P.coeff m‖ * δ₀) * ‖w‖ ^ 2 := (Finset.sum_mul _ _ _).symm
      _ ≤ ((‖c11‖ + ‖c20‖) / K + M * δ₀) * ‖w‖ ^ 2 := by
          refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
          have hle_sum : ∀ m ∈ P.support.erase m02,
              (if m = m20 then ‖c20‖ / K
                else if m = m11 then ‖c11‖ / K
                else ‖P.coeff m‖ * δ₀) ≤
              (if m = m20 then ‖c20‖ / K else 0) +
              (if m = m11 then ‖c11‖ / K else 0) +
              ‖P.coeff m‖ * δ₀ := fun m _ ↦ by
            by_cases h1 : m = m20
            · subst h1
              have hne : m20 ≠ m11 := fun h ↦ by
                have := congrArg (fun f : Fin 2 →₀ ℕ ↦ f 0) h; simp [m11, m20] at this
              simp [hne, mul_nonneg (norm_nonneg _) hδ₀_pos.le]
            · by_cases h2 : m = m11
              · subst h2; simp [h1, mul_nonneg (norm_nonneg _) hδ₀_pos.le]
              · simp [h1, h2]
          have hsum_le := Finset.sum_le_sum hle_sum
          simp only [Finset.sum_add_distrib] at hsum_le
          have h20s :
              (∑ m ∈ P.support.erase m02, if m = m20 then ‖c20‖ / K else 0) ≤ ‖c20‖ / K := by
            simp only [Finset.sum_ite_eq']
            split_ifs
            · exact le_rfl
            · exact div_nonneg (norm_nonneg _) hK_pos.le
          have h11s :
              (∑ m ∈ P.support.erase m02, if m = m11 then ‖c11‖ / K else 0) ≤ ‖c11‖ / K := by
            simp only [Finset.sum_ite_eq']
            split_ifs
            · exact le_rfl
            · exact div_nonneg (norm_nonneg _) hK_pos.le
          have hMs : (∑ m ∈ P.support.erase m02, ‖P.coeff m‖ * δ₀) ≤ M * δ₀ := by
            rw [← Finset.sum_mul]
            refine mul_le_mul_of_nonneg_right ?_ hδ₀_pos.le
            exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
              (fun _ _ _ ↦ norm_nonneg _)
          linarith [show (‖c11‖ + ‖c20‖) / K = ‖c11‖ / K + ‖c20‖ / K by ring]
      _ < ‖c02‖ * ‖w‖ ^ 2 := by
          refine mul_lt_mul_of_pos_right ?_ (sq_pos_of_pos hw_pos)
          have hMδ : M * δ₀ ≤ ‖c02‖ / 4 := by
            have hδ2 : δ₀ ≤ ‖c02‖ / (4 * (M + 1)) := min_le_right _ _
            have h1 : M * δ₀ ≤ M * (‖c02‖ / (4 * (M + 1))) :=
              mul_le_mul_of_nonneg_left hδ2 hM_nonneg
            have h2 : M * (‖c02‖ / (4 * (M + 1))) ≤ ‖c02‖ / 4 := by
              rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
              nlinarith
            exact h1.trans h2
          linarith
  have heq_neg : c02 * w ^ 2 = -(∑ m ∈ P.support.erase m02, P.coeff m * u ^ m 0 * w ^ m 1) := by
    linear_combination hPw - hdecomp
  have hnorm_eq : ‖c02‖ * ‖w‖ ^ 2 =
      ‖∑ m ∈ P.support.erase m02, P.coeff m * u ^ m 0 * w ^ m 1‖ := by
    rw [← norm_pow, ← norm_mul, heq_neg, norm_neg]
  linarith

/-- Pairwise disjoint open neighborhoods of all singular points of `C`. -/
private theorem exists_disjoint_sing_nhds (C : NodalPlaneCurve) :
    ∃ U : {q // q ∈ _root_.AlgebraicGeometry.projComplexSingularSet C.F} → Set (ℙ ℂ (Fin 3 → ℂ)),
      (∀ q, IsOpen (U q)) ∧ (∀ q, q.1 ∈ U q) ∧ Pairwise (fun q₁ q₂ ↦ Disjoint (U q₁) (U q₂)) := by
  classical
  have : Finite {q // q ∈ _root_.AlgebraicGeometry.projComplexSingularSet C.F} :=
    C.hfin_sing.to_subtype
  have hsep : ∀ q₁ q₂ : {q // q ∈ _root_.AlgebraicGeometry.projComplexSingularSet C.F},
      q₁ ≠ q₂ → ∃ V₁ V₂ : Set (ℙ ℂ (Fin 3 → ℂ)), IsOpen V₁ ∧ IsOpen V₂ ∧
        q₁.1 ∈ V₁ ∧ q₂.1 ∈ V₂ ∧ Disjoint V₁ V₂ := fun q₁ q₂ hne ↦
    t2_separation (Subtype.coe_ne_coe.mpr hne)
  -- For each unordered pair `{q₁, q₂}` we pick separating opens; take finite intersections.
  let sepV : ∀ q₁ q₂ : {q // q ∈ _root_.AlgebraicGeometry.projComplexSingularSet C.F},
      Set (ℙ ℂ (Fin 3 → ℂ)) × Set (ℙ ℂ (Fin 3 → ℂ)) := fun q₁ q₂ ↦
    if h : q₁ = q₂ then (univ, univ)
    else ((hsep q₁ q₂ h).choose, (hsep q₁ q₂ h).choose_spec.choose)
  let U : {q // q ∈ _root_.AlgebraicGeometry.projComplexSingularSet C.F} →
      Set (ℙ ℂ (Fin 3 → ℂ)) := fun q ↦
    (⋂ q', (sepV q q').1) ∩ (⋂ q', (sepV q' q).2)
  refine ⟨U, fun q ↦ ?_, fun q ↦ ?_, fun q₁ q₂ hne ↦ ?_⟩
  · refine (isOpen_iInter_of_finite fun q' ↦ ?_).inter (isOpen_iInter_of_finite fun q' ↦ ?_)
    · dsimp only [sepV]; split_ifs with h
      · exact isOpen_univ
      · exact (hsep q q' h).choose_spec.choose_spec.1
    · dsimp only [sepV]; split_ifs with h
      · exact isOpen_univ
      · exact (hsep q' q h).choose_spec.choose_spec.2.1
  · refine ⟨mem_iInter.mpr fun q' ↦ ?_, mem_iInter.mpr fun q' ↦ ?_⟩
    · dsimp only [sepV]; split_ifs with h
      · trivial
      · exact (hsep q q' h).choose_spec.choose_spec.2.2.1
    · dsimp only [sepV]; split_ifs with h
      · trivial
      · exact (hsep q' q h).choose_spec.choose_spec.2.2.2.1
  · refine Disjoint.mono (inter_subset_left.trans (iInter_subset _ q₂))
      (inter_subset_right.trans (iInter_subset _ q₁)) ?_
    dsimp only [sepV]
    rw [dite_eq_right hne]
    exact (hsep q₁ q₂ hne).choose_spec.choose_spec.2.2.2.2

/-- Local blow-up chart at an ordinary node `q ∈ projComplexSingularSet C.F`. -/
structure NodeBlowupChart (C : NodalPlaneCurve)
    (q : {p // p ∈ _root_.AlgebraicGeometry.projComplexSingularSet C.F})
    (Vq : Set (ℙ ℂ (Fin 3 → ℂ))) where
  /-- Coordinate permutation placing the affine chart coordinate at index `2`. -/
  σ : Equiv.Perm (Fin 3)
  /-- First affine coordinate of the node `q`. -/
  x₀ : ℂ
  /-- Second affine coordinate of the node `q`. -/
  y₀ : ℂ
  /-- `(0, 0)` entry of the real shear matrix. -/
  a : ℝ
  /-- `(0, 1)` entry of the real shear matrix. -/
  b : ℝ
  /-- `(1, 0)` entry of the real shear matrix. -/
  c : ℝ
  /-- `(1, 1)` entry of the real shear matrix. -/
  d' : ℝ
  hdetM : a * d' - b * c ≠ 0
  hq : q.1 = Projectivization.mk ℂ (permVec σ x₀ y₀) (permVec_ne_zero σ x₀ y₀)
  /-- Distinct tangent slopes of the two local branches at the node. -/
  slope : Bool → ℂ
  hslope_ne : slope false ≠ slope true
  /-- Holomorphic slope functions `g s u` parametrizing the two branches as `(u, u * g s u)`. -/
  g : Bool → ℂ → ℂ
  /-- Radius of the `u`-disc parametrizing each branch. -/
  ρ : ℝ
  /-- Radius of the `w`-disc in the local sheared polydisc. -/
  δ : ℝ
  /-- Separation radius around the two tangent slopes. -/
  ε : ℝ
  hρ : 0 < ρ
  hδ : 0 < δ
  hε : 0 < ε
  hball_disj : Disjoint (ball (slope false) ε) (ball (slope true) ε)
  hg0 : ∀ s : Bool, g s 0 = slope s
  hg_anal : ∀ s : Bool, ∀ u ∈ ball (0 : ℂ) ρ, AnalyticAt ℂ (g s) u
  hg_maps : ∀ s : Bool, ∀ u ∈ ball (0 : ℂ) ρ, g s u ∈ ball (slope s) ε ∧ ‖u * g s u‖ < δ
  hg_zero : ∀ s : Bool, ∀ u ∈ ball (0 : ℂ) ρ,
    eval (permVec σ (x₀ + ((a : ℂ) * u + (b : ℂ) * (u * g s u)))
      (y₀ + ((c : ℂ) * u + (d' : ℂ) * (u * g s u)))) C.FC = 0
  hbox_sub : ∀ u ∈ ball (0 : ℂ) ρ, ∀ w ∈ ball (0 : ℂ) δ,
    Projectivization.mk ℂ
      (permVec σ (x₀ + ((a : ℂ) * u + (b : ℂ) * w)) (y₀ + ((c : ℂ) * u + (d' : ℂ) * w)))
      (permVec_ne_zero σ _ _) ∈ Vq
  hexhaust : ∀ u ∈ ball (0 : ℂ) ρ, ∀ w ∈ ball (0 : ℂ) δ, (u ≠ 0 ∨ w ≠ 0) →
    eval (permVec σ (x₀ + ((a : ℂ) * u + (b : ℂ) * w))
      (y₀ + ((c : ℂ) * u + (d' : ℂ) * w))) C.FC = 0 →
      u ≠ 0 ∧ ∃ s : Bool, w / u ∈ ball (slope s) ε ∧ w = u * g s u
  -- Real-node alignment: if `q` is real, then `x₀, y₀ ∈ ℝ`.
  hreal_coord : q.1 ∈ range (Projectivization.embedReal (σ := Fin 3)) → x₀.im = 0 ∧ y₀.im = 0
  /-- `u²` coefficient of the sheared Hessian quadratic form at `(0, 0)`. -/
  hA₂ : ℂ
  /-- Cross `u w` half-coefficient of the sheared Hessian quadratic form at `(0, 0)`. -/
  hB₂ : ℂ
  /-- `w²` coefficient of the sheared Hessian quadratic form at `(0, 0)`. -/
  hC₂ : ℂ
  hC₂_ne : hC₂ ≠ 0
  hquad : ∀ t : ℂ, hA₂ + 2 * hB₂ * t + hC₂ * t ^ 2 =
    hC₂ * (t - slope false) * (t - slope true)
  hquad_eq : ∀ u w : ℂ,
    hessianQuad C.FC (permVec σ x₀ y₀)
      (![((a : ℂ) * u + (b : ℂ) * w), ((c : ℂ) * u + (d' : ℂ) * w), 0] ∘ σ.symm) =
      hA₂ * u ^ 2 + 2 * hB₂ * u * w + hC₂ * w ^ 2

/-- Second partials of `shearPoly Q a b c d'` at `(0, 0)`. -/
private theorem pderiv2_shearPoly_zero (Q : MvPolynomial (Fin 2) ℂ) (a b c d' : ℝ) :
    let P₂ := shearPoly Q a b c d'
    let A := eval ![0, 0] (pderiv 0 (pderiv 0 Q))
    let B := eval ![0, 0] (pderiv 0 (pderiv 1 Q))
    let D := eval ![0, 0] (pderiv 1 (pderiv 1 Q))
    eval ![0, 0] (pderiv 0 (pderiv 0 P₂)) =
        (a : ℂ) ^ 2 * A + 2 * (a : ℂ) * (c : ℂ) * B + (c : ℂ) ^ 2 * D ∧
      eval ![0, 0] (pderiv 0 (pderiv 1 P₂)) =
        (a : ℂ) * (b : ℂ) * A + ((a : ℂ) * (d' : ℂ) + (b : ℂ) * (c : ℂ)) * B +
          (c : ℂ) * (d' : ℂ) * D ∧
      eval ![0, 0] (pderiv 1 (pderiv 1 P₂)) =
        (b : ℂ) ^ 2 * A + 2 * (b : ℂ) * (d' : ℂ) * B + (d' : ℂ) ^ 2 * D := by
  intro P₂ A B D
  refine ⟨?_, ?_, ?_⟩
  · rw [(pderiv_shearPoly Q a b c d').1, map_add, pderiv_C_mul, pderiv_C_mul,
      (pderiv_shearPoly _ a b c d').1, (pderiv_shearPoly _ a b c d').1]
    simp only [eval_add, eval_mul, eval_C, eval_shearPoly, mul_zero, add_zero]
    rw [pderiv_comm (i := (1 : Fin 2)) (j := (0 : Fin 2))]
    ring
  · rw [(pderiv_shearPoly Q a b c d').2, map_add, pderiv_C_mul, pderiv_C_mul,
      (pderiv_shearPoly _ a b c d').1, (pderiv_shearPoly _ a b c d').1]
    simp only [eval_add, eval_mul, eval_C, eval_shearPoly, mul_zero, add_zero]
    rw [pderiv_comm (i := (1 : Fin 2)) (j := (0 : Fin 2))]
    ring
  · rw [(pderiv_shearPoly Q a b c d').2, map_add, pderiv_C_mul, pderiv_C_mul,
      (pderiv_shearPoly _ a b c d').2, (pderiv_shearPoly _ a b c d').2]
    simp only [eval_add, eval_mul, eval_C, eval_shearPoly, mul_zero, add_zero]
    rw [pderiv_comm (i := (1 : Fin 2)) (j := (0 : Fin 2))]
    ring

/-- Second partials of `shearPoly Q a b c d'` at `(0, 0)` express the Hessian quadratic form. -/
private theorem hessianQuad_permVec_eq {C : NodalPlaneCurve} {σ : Equiv.Perm (Fin 3)}
    {x₀ y₀ : ℂ} (a b c d' : ℝ) (u w : ℂ) :
    let Q := shiftAffPoly C.FC σ x₀ y₀
    let P₂ := shearPoly Q a b c d'
    hessianQuad C.FC (permVec σ x₀ y₀)
      (![(a : ℂ) * u + (b : ℂ) * w, (c : ℂ) * u + (d' : ℂ) * w, 0] ∘ σ.symm) =
      eval ![0, 0] (pderiv 0 (pderiv 0 P₂)) * u ^ 2 +
        2 * eval ![0, 0] (pderiv 0 (pderiv 1 P₂)) * u * w +
        eval ![0, 0] (pderiv 1 (pderiv 1 P₂)) * w ^ 2 := by
  intro Q P₂
  let v₀ := permVec σ x₀ y₀
  let dir : Fin 3 → ℂ := ![(a : ℂ) * u + (b : ℂ) * w, (c : ℂ) * u + (d' : ℂ) * w, 0] ∘ σ.symm
  have hQ00 : eval ![0, 0] (pderiv 0 (pderiv 0 Q)) =
      eval v₀ (pderiv (σ 0) (pderiv (σ 0) C.FC)) := by
    simp [Q, pderiv_shiftAffPoly, eval_shiftAffPoly, v₀]
  have hQ01 : eval ![0, 0] (pderiv 0 (pderiv 1 Q)) =
      eval v₀ (pderiv (σ 0) (pderiv (σ 1) C.FC)) := by
    simp [Q, pderiv_shiftAffPoly, eval_shiftAffPoly, v₀]
  have hQ11 : eval ![0, 0] (pderiv 1 (pderiv 1 Q)) =
      eval v₀ (pderiv (σ 1) (pderiv (σ 1) C.FC)) := by
    simp [Q, pderiv_shiftAffPoly, eval_shiftAffPoly, v₀]
  obtain ⟨hP00, hP01, hP11⟩ := pderiv2_shearPoly_zero Q a b c d'
  have hsum_perm : ∀ f : Fin 3 → ℂ, (∑ j : Fin 3, f j) = f (σ 0) + f (σ 1) + f (σ 2) := fun f ↦ by
    rw [← Equiv.sum_comp σ, Fin.sum_univ_three]
  change hessianQuad C.FC v₀ dir = _
  rw [hessianQuad_def, hessianBilin_eq_sum]
  simp_rw [hsum_perm]
  have hd0 : dir (σ 0) = (a : ℂ) * u + (b : ℂ) * w := by simp [dir]
  have hd1 : dir (σ 1) = (c : ℂ) * u + (d' : ℂ) * w := by simp [dir]
  have hd2 : dir (σ 2) = 0 := by simp [dir]
  rw [hd0, hd1, hd2, hP00, hP01, hP11, hQ00, hQ01, hQ11]
  rw [pderiv_comm (i := σ 1) (j := σ 0)]
  ring

/-- Existence of `NodeBlowupChart` at every ordinary node `q` inside any open neighborhood `Vq`. -/
private theorem exists_nodeBlowupData (C : NodalPlaneCurve)
    (q : {p // p ∈ _root_.AlgebraicGeometry.projComplexSingularSet C.F})
    {Vq : Set (ℙ ℂ (Fin 3 → ℂ))} (hVq_open : IsOpen Vq) (hVq_mem : q.1 ∈ Vq) :
    Nonempty (NodeBlowupChart C q Vq) := by
  -- Choose a representative `v` of `q.1`, choosing a real representative when `q.1` is real.
  have hex_rep : ∃ (v : Fin 3 → ℂ) (hv : v ≠ 0),
      q.1 = Projectivization.mk ℂ v hv ∧
      (q.1 ∈ range (Projectivization.embedReal (σ := Fin 3)) → ∀ i, (v i).im = 0) := by
    by_cases hreal : q.1 ∈ range (Projectivization.embedReal (σ := Fin 3))
    · obtain ⟨pR, hpR⟩ := hreal
      induction pR using Projectivization.ind with | h vR hvR =>
      have hvC : Complex.ofRealHom ∘ vR ≠ 0 := fun h ↦ hvR (funext fun i ↦ by
        have := congr_fun h i; simpa using this)
      refine ⟨Complex.ofRealHom ∘ vR, hvC, ?_, fun _ i ↦ by simp⟩
      rw [← hpR, Projectivization.embedReal_mk]
    · rcases q with ⟨p, hp⟩
      induction p using Projectivization.ind with | h v hv =>
      exact ⟨v, hv, rfl, fun h ↦ absurd h hreal⟩
  obtain ⟨v, hv, hqv, hv_real⟩ := hex_rep
  have hex_k : ∃ k : Fin 3, v k ≠ 0 := by
    by_contra h; push Not at h; exact hv (funext h)
  obtain ⟨k, hk⟩ := hex_k
  let σ : Equiv.Perm (Fin 3) := Equiv.swap 2 k
  have hσ2 : σ 2 = k := by simp [σ]
  have hv2 : v (σ 2) ≠ 0 := hσ2 ▸ hk
  set x₀ := v (σ 0) / v (σ 2)
  set y₀ := v (σ 1) / v (σ 2)
  have hq_mk : q.1 = Projectivization.mk ℂ (permVec σ x₀ y₀) (permVec_ne_zero σ x₀ y₀) :=
    hqv.trans (permVec_mk_eq hv hv2)
  have hreal_xy : q.1 ∈ range (Projectivization.embedReal (σ := Fin 3)) →
      x₀.im = 0 ∧ y₀.im = 0 := fun hr ↦ by
    have h0 := hv_real hr (σ 0)
    have h1 := hv_real hr (σ 1)
    have h2 := hv_real hr (σ 2)
    have hdiv : ∀ z w : ℂ, z.im = 0 → w.im = 0 → (z / w).im = 0 := fun z w hz hw ↦ by
      rw [← Complex.conj_eq_iff_im] at hz hw ⊢
      rw [map_div₀, hz, hw]
    exact ⟨hdiv _ _ h0 h2, hdiv _ _ h1 h2⟩
  have hnode : IsOrdinaryNode C.FC (permVec σ x₀ y₀) := by
    rw [NodalPlaneCurve.FC_eq]
    exact C.hord _ (permVec_ne_zero σ x₀ y₀) (hq_mk ▸ q.2)
  let Q := shiftAffPoly C.FC σ x₀ y₀
  set A := eval ![0, 0] (pderiv 0 (pderiv 0 Q))
  set B := eval ![0, 0] (pderiv 0 (pderiv 1 Q))
  set D := eval ![0, 0] (pderiv 1 (pderiv 1 Q))
  have hdetQ : A * D - B ^ 2 ≠ 0 := by
    have h := affine_hessian_det_ne_zero hnode
    simpa [A, B, D, Q, pderiv_shiftAffPoly, eval_shiftAffPoly] using h
  -- Pick real invertible 2×2 shear `(a, b, c, d')` with `C₂ ≠ 0`.
  have hex_shear : ∃ a b c d' : ℝ, a * d' - b * c ≠ 0 ∧
      eval ![0, 0] (pderiv 1 (pderiv 1 (shearPoly Q a b c d'))) ≠ 0 := by
    have hquad_apply : ∀ (a b c d' : ℝ),
        eval ![0, 0] (pderiv 1 (pderiv 1 (shearPoly Q a b c d'))) =
          (b : ℂ) ^ 2 * A + 2 * (b : ℂ) * (d' : ℂ) * B + (d' : ℂ) ^ 2 * D := fun a b c d' ↦
      (pderiv2_shearPoly_zero Q a b c d').2.2
    by_cases hD : D ≠ 0
    · exact ⟨1, 0, 0, 1, by norm_num, by rw [hquad_apply]; simpa using hD⟩
    · by_cases hA : A ≠ 0
      · exact ⟨0, 1, 1, 0, by norm_num, by rw [hquad_apply]; simpa using hA⟩
      · push Not at hD hA
        have hB : B ≠ 0 := fun hB0 ↦ hdetQ (by simp [hA, hD, hB0])
        exact ⟨1, 1, 0, 1, by norm_num, by
          rw [hquad_apply, hA, hD]
          simpa using mul_ne_zero two_ne_zero hB⟩
  obtain ⟨a, b, c, d', hdetM, hC₂_ne⟩ := hex_shear
  let P₂ := shearPoly Q a b c d'
  have hP₂_0 : eval ![0, 0] P₂ = 0 := by
    simp only [P₂, eval_shearPoly, mul_zero, add_zero, Q, eval_shiftAffPoly]
    exact hnode.1.1
  have hQ_d0 : eval ![0, 0] (pderiv 0 Q) = 0 := by
    simp only [Q, pderiv_shiftAffPoly, eval_shiftAffPoly, add_zero]
    exact hnode.1.2 (σ 0)
  have hQ_d1 : eval ![0, 0] (pderiv 1 Q) = 0 := by
    simp only [Q, pderiv_shiftAffPoly, eval_shiftAffPoly, add_zero]
    exact hnode.1.2 (σ 1)
  have hP₂_d0 : eval ![0, 0] (pderiv 0 P₂) = 0 := by
    rw [show P₂ = shearPoly Q a b c d' from rfl, (pderiv_shearPoly Q a b c d').1]
    simp only [eval_add, eval_mul, eval_C, eval_shearPoly, mul_zero, add_zero, hQ_d0, hQ_d1]
  have hP₂_d1 : eval ![0, 0] (pderiv 1 P₂) = 0 := by
    rw [show P₂ = shearPoly Q a b c d' from rfl, (pderiv_shearPoly Q a b c d').2]
    simp only [eval_add, eval_mul, eval_C, eval_shearPoly, mul_zero, add_zero, hQ_d0, hQ_d1]
  set A₂ := eval ![0, 0] (pderiv 0 (pderiv 0 P₂))
  set B₂ := eval ![0, 0] (pderiv 0 (pderiv 1 P₂))
  set C₂ := eval ![0, 0] (pderiv 1 (pderiv 1 P₂))
  -- Discriminant `B₂^2 - A₂ * C₂ = (det M)^2 * (B^2 - A * D) ≠ 0`.
  have hdisc_ne : B₂ ^ 2 - A₂ * C₂ ≠ 0 := by
    obtain ⟨hA₂, hB₂, hC₂'⟩ := pderiv2_shearPoly_zero Q a b c d'
    have hfac : B₂ ^ 2 - A₂ * C₂ =
        -((a * d' - b * c : ℝ) : ℂ) ^ 2 * (A * D - B ^ 2) := by
      change (eval ![0, 0] (pderiv 0 (pderiv 1 (shearPoly Q a b c d')))) ^ 2 -
        eval ![0, 0] (pderiv 0 (pderiv 0 (shearPoly Q a b c d'))) *
          eval ![0, 0] (pderiv 1 (pderiv 1 (shearPoly Q a b c d'))) = _
      rw [hA₂, hB₂, hC₂']; push_cast; ring
    rw [hfac]
    exact mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr hdetM))) hdetQ
  -- Take a square root `s` of `B₂^2 - A₂ * C₂` to obtain the two distinct slopes `t₀ ≠ t₁`.
  obtain ⟨s, hs⟩ : ∃ s : ℂ, s ^ 2 = B₂ ^ 2 - A₂ * C₂ :=
    ⟨Complex.exp (Complex.log (B₂ ^ 2 - A₂ * C₂) / 2), by
      rw [sq, ← Complex.exp_add, add_halves, Complex.exp_log hdisc_ne]⟩
  have hs_ne : s ≠ 0 := fun h ↦ hdisc_ne (by rw [← hs, h]; norm_num)
  let t₀ : ℂ := (-B₂ + s) / C₂
  let t₁ : ℂ := (-B₂ - s) / C₂
  let slope : Bool → ℂ := fun b ↦ if b then t₁ else t₀
  have ht_ne : t₀ ≠ t₁ := fun h ↦ by
    have hdiff : t₀ - t₁ = 2 * s / C₂ := by simp only [t₀, t₁]; ring
    rw [h, sub_self] at hdiff
    exact div_ne_zero (mul_ne_zero two_ne_zero hs_ne) hC₂_ne hdiff.symm
  have hquad : ∀ t : ℂ, A₂ + 2 * B₂ * t + C₂ * t ^ 2 = C₂ * (t - t₀) * (t - t₁) := fun t ↦ by
    have h1 : C₂ * (t - t₀) * (t - t₁) = C₂ * t ^ 2 + 2 * B₂ * t + (B₂ ^ 2 - s ^ 2) / C₂ := by
      simp only [t₀, t₁]; field_simp [hC₂_ne]; ring
    rw [h1, hs]; field_simp [hC₂_ne]; ring
  -- Apply holomorphic IFT to `Gpoly := blowupPoly P₂` at `(0, t₀)` and `(0, t₁)`.
  let Gpoly := blowupPoly P₂
  let Gfun : ℂ × ℂ → ℂ := fun p ↦ eval ![p.1, p.2] Gpoly
  have hGdiff : Differentiable ℂ Gfun := differentiable_eval_fin2 Gpoly
  have hG_zero : ∀ t : ℂ, Gfun (0, t) = (C₂ / 2) * (t - t₀) * (t - t₁) := fun t ↦ by
    change eval ![0, t] (blowupPoly P₂) = _
    rw [eval_blowupPoly_zero P₂ hP₂_0 hP₂_d0 hP₂_d1 t]
    change (1 / 2 : ℂ) * (A₂ + 2 * B₂ * t + C₂ * t ^ 2) = _
    rw [hquad t]; ring
  have hIFT : ∀ sb : Bool, ∃ g : ℂ → ℂ,
      g 0 = slope sb ∧
      (∀ᶠ u in 𝓝 (0 : ℂ), AnalyticAt ℂ g u ∧ Gfun (u, g u) = 0) ∧
      (∀ᶠ p in 𝓝 ((0 : ℂ), slope sb), Gfun p = 0 → g p.1 = p.2) := fun sb ↦ by
    have hd_val : HasDerivAt (fun t ↦ Gfun (0, t))
        (if sb then (C₂ / 2) * (t₁ - t₀) else (C₂ / 2) * (t₀ - t₁)) (slope sb) := by
      have hfun : (fun t ↦ Gfun (0, t)) = fun t ↦ (C₂ / 2) * ((t - t₀) * (t - t₁)) := by
        ext t; rw [hG_zero]; ring
      rw [hfun]
      have hd1 : HasDerivAt (fun t ↦ t - t₀) 1 (slope sb) := (hasDerivAt_id _).sub_const t₀
      have hd2 : HasDerivAt (fun t ↦ t - t₁) 1 (slope sb) := (hasDerivAt_id _).sub_const t₁
      have hmul := (hd1.mul hd2).const_mul (C₂ / 2)
      cases sb <;> simp only [slope, Bool.false_eq_true, ↓reduceIte, sub_self, mul_zero,
        add_zero, zero_add, one_mul, mul_one] at hmul ⊢
      · exact hmul
      · exact hmul
    have hd_ne : (if sb then (C₂ / 2) * (t₁ - t₀) else (C₂ / 2) * (t₀ - t₁)) ≠ 0 := by
      cases sb
      · exact mul_ne_zero (div_ne_zero hC₂_ne two_ne_zero) (sub_ne_zero.mpr ht_ne)
      · exact mul_ne_zero (div_ne_zero hC₂_ne two_ne_zero) (sub_ne_zero.mpr ht_ne.symm)
    have hinv : (fderiv ℂ Gfun (0, slope sb) ∘L ContinuousLinearMap.inr ℂ ℂ ℂ).IsInvertible := by
      refine isInvertible_of_apply_one_ne_zero ?_
      rw [fderiv_comp_inr_apply_one (hGdiff (0, slope sb)) hd_val]
      exact hd_ne
    obtain ⟨ψ, hψ_anal, hψ_val, hψ_eq, hψ_iff⟩ :=
      TauCeti.exists_jointImplicitFunction_of_eventually_differentiableAt
        (Filter.Eventually.of_forall fun p ↦ hGdiff p) hinv
    have hG0 : Gfun (0, slope sb) = 0 := by
      rw [hG_zero]; cases sb <;> simp [slope]
    rw [hG0] at hψ_anal hψ_val hψ_eq hψ_iff
    refine ⟨fun u ↦ ψ (u, 0), hψ_val, ?_, ?_⟩
    · have hcont : Continuous (fun u : ℂ ↦ (u, (0 : ℂ))) := continuous_id.prodMk continuous_const
      filter_upwards [hcont.continuousAt.eventually hψ_anal,
        hcont.continuousAt.eventually hψ_eq] with u hu1 hu2
      exact ⟨AnalyticAt.comp (g := ψ) (f := fun x : ℂ ↦ (x, (0 : ℂ))) hu1
        ((analyticAt_id (𝕜 := ℂ) (z := u)).prod (analyticAt_const (v := (0 : ℂ)))), hu2⟩
    · have hcont : Continuous (fun p : ℂ × ℂ ↦ (p, (0 : ℂ))) :=
        continuous_id.prodMk continuous_const
      filter_upwards [hcont.continuousAt.eventually hψ_iff] with p hp hGp
      exact hp.mp hGp
  let g : Bool → ℂ → ℂ := fun sb ↦ (hIFT sb).choose
  have hg0 : ∀ sb, g sb 0 = slope sb := fun sb ↦ (hIFT sb).choose_spec.1
  have hg_ev : ∀ sb, ∀ᶠ u in 𝓝 (0 : ℂ), AnalyticAt ℂ (g sb) u ∧ Gfun (u, g sb u) = 0 :=
    fun sb ↦ (hIFT sb).choose_spec.2.1
  have hg_uniq : ∀ sb, ∀ᶠ p in 𝓝 ((0 : ℂ), slope sb), Gfun p = 0 → g sb p.1 = p.2 :=
    fun sb ↦ (hIFT sb).choose_spec.2.2
  -- Extract radii for uniqueness, box containment in `Vq`, slope bound, and compact exhaustion.
  obtain ⟨K, δ₀, hK1, hδ₀_pos, hslope_bd⟩ := blowup_slope_bound hP₂_0 hP₂_d0 hP₂_d1 hC₂_ne
  -- Uniqueness boxes for `g false` and `g true`.
  have huniq_ball : ∀ sb, ∃ r₁ > 0, ∃ ε₁ > 0,
      ∀ u ∈ ball (0 : ℂ) r₁, ∀ t ∈ ball (slope sb) ε₁, Gfun (u, t) = 0 → g sb u = t := fun sb ↦ by
    have h := hg_uniq sb
    rw [nhds_prod_eq, Filter.eventually_prod_iff] at h
    obtain ⟨p1, hp1, p2, hp2, hp12⟩ := h
    obtain ⟨r₁, hr₁, hbr⟩ := Metric.eventually_nhds_iff_ball.mp hp1
    obtain ⟨ε₁, hε₁, hbe⟩ := Metric.eventually_nhds_iff_ball.mp hp2
    exact ⟨r₁, hr₁, ε₁, hε₁, fun u hu t ht hG ↦ hp12 (hbr u hu) (hbe t ht) hG⟩
  obtain ⟨r_f, hr_f, ε_f, hε_f, hu_f⟩ := huniq_ball false
  obtain ⟨r_t, hr_t, ε_t, hε_t, hu_t⟩ := huniq_ball true
  set ε : ℝ := min (min ε_f ε_t) (dist t₀ t₁ / 3)
  have hε : 0 < ε := lt_min (lt_min hε_f hε_t) (div_pos (dist_pos.mpr ht_ne) (by norm_num))
  have hball_disj : Disjoint (ball t₀ ε) (ball t₁ ε) := by
    rw [Set.disjoint_left]
    intro t ht0 ht1
    have htri := dist_triangle_right t₀ t₁ t
    have h0 : dist t₀ t < dist t₀ t₁ / 3 := by
      rw [dist_comm]; exact (mem_ball.mp ht0).trans_le (min_le_right _ _)
    have h1 : dist t₁ t < dist t₀ t₁ / 3 := by
      rw [dist_comm]; exact (mem_ball.mp ht1).trans_le (min_le_right _ _)
    linarith [dist_pos.mpr ht_ne]
  -- Box containment in `Vq`.
  have hVq_ev : ∀ᶠ p : ℂ × ℂ in 𝓝 (0, 0),
      Projectivization.mk ℂ
        (permVec σ (x₀ + ((a : ℂ) * p.1 + (b : ℂ) * p.2))
          (y₀ + ((c : ℂ) * p.1 + (d' : ℂ) * p.2)))
        (permVec_ne_zero σ _ _) ∈ Vq := by
    let mapP : ℂ × ℂ → ℙ ℂ (Fin 3 → ℂ) := fun p ↦
      (permAffineChart σ).symm
        (x₀ + ((a : ℂ) * p.1 + (b : ℂ) * p.2), y₀ + ((c : ℂ) * p.1 + (d' : ℂ) * p.2))
    have hcont : Continuous mapP :=
      ((permAffineChart σ).continuousOn_invFun.comp_continuous
        ((continuous_const.add ((continuous_const.mul continuous_fst).add
          (continuous_const.mul continuous_snd))).prodMk
          (continuous_const.add ((continuous_const.mul continuous_fst).add
            (continuous_const.mul continuous_snd))))
        (fun _ ↦ by rw [permAffineChart_target]; trivial))
    have h0mem : mapP (0, 0) ∈ Vq := by
      simpa [mapP, permAffineChart_symm_apply, hq_mk] using hVq_mem
    filter_upwards [hcont.continuousAt.eventually (hVq_open.mem_nhds h0mem)] with p hp
    simpa [mapP, permAffineChart_symm_apply] using hp
  rw [nhds_prod_eq, Filter.eventually_prod_iff] at hVq_ev
  obtain ⟨pv1, hpv1, pv2, hpv2, hpv12⟩ := hVq_ev
  obtain ⟨r_v, hr_v, hbr_v⟩ := Metric.eventually_nhds_iff_ball.mp hpv1
  obtain ⟨δ_v, hδ_v, hbd_v⟩ := Metric.eventually_nhds_iff_ball.mp hpv2
  set δ : ℝ := min δ₀ δ_v
  have hδ : 0 < δ := lt_min hδ₀_pos hδ_v
  -- Compactness exhaustion on `S := closedBall 0 K \ (ball t₀ ε ∪ ball t₁ ε)`:
  -- `Gfun (0, t) ≠ 0` on `S`, hence `Gfun (u, t) ≠ 0` for all `t ∈ S` and small `‖u‖ < r_exh`.
  have hexh_r : ∃ r_exh > 0, ∀ u ∈ ball (0 : ℂ) r_exh, ∀ t ∈ closedBall (0 : ℂ) K,
      Gfun (u, t) = 0 → t ∈ ball t₀ ε ∨ t ∈ ball t₁ ε := by
    let S : Set ℂ := closedBall (0 : ℂ) K \ (ball t₀ ε ∪ ball t₁ ε)
    have hS_comp : IsCompact S :=
      (isCompact_closedBall (0 : ℂ) K).diff (isOpen_ball.union isOpen_ball)
    have hS_ne : ∀ t ∈ S, Gfun (0, t) ≠ 0 := fun t ht ↦ by
      rw [hG_zero]
      have ht0 : t ≠ t₀ := fun h ↦ ht.2 (Or.inl (h ▸ mem_ball_self hε))
      have ht1 : t ≠ t₁ := fun h ↦ ht.2 (Or.inr (h ▸ mem_ball_self hε))
      exact mul_ne_zero (mul_ne_zero (div_ne_zero hC₂_ne two_ne_zero) (sub_ne_zero.mpr ht0))
        (sub_ne_zero.mpr ht1)
    have hopen_nz : IsOpen {p : ℂ × ℂ | Gfun p ≠ 0} :=
      isOpen_compl_singleton.preimage hGdiff.continuous
    have htube : ({(0 : ℂ)} : Set ℂ) ×ˢ S ⊆ {p : ℂ × ℂ | Gfun p ≠ 0} := by
      rintro ⟨u, t⟩ ⟨hu, ht⟩
      simp only [mem_singleton_iff] at hu
      subst hu
      exact hS_ne t ht
    obtain ⟨U₀, V₀, hU₀, hV₀, h0U, hSV, hsub⟩ :=
      generalized_tube_lemma isCompact_singleton hS_comp hopen_nz htube
    obtain ⟨r_exh, hr_exh, hbr_exh⟩ :=
      Metric.isOpen_iff.mp hU₀ 0 (h0U (mem_singleton 0))
    refine ⟨r_exh, hr_exh, fun u hu t ht hGt ↦ ?_⟩
    by_contra hnot
    push Not at hnot
    have htS : t ∈ S := ⟨ht, fun h ↦ h.elim hnot.1 hnot.2⟩
    exact hsub ⟨hbr_exh hu, hSV htS⟩ hGt
  obtain ⟨r_exh, hr_exh, h_exh⟩ := hexh_r
  -- Shrink `ρ` so `g false` and `g true` are analytic, satisfy `Gfun = 0`, stay in
  -- `ball (slope s) ε`, and satisfy `‖u * g s u‖ < δ`.
  have hg_good : ∀ sb, ∀ᶠ u in 𝓝 (0 : ℂ),
      AnalyticAt ℂ (g sb) u ∧ Gfun (u, g sb u) = 0 ∧
        g sb u ∈ ball (slope sb) ε ∧ ‖u * g sb u‖ < δ := fun sb ↦ by
    have hcont : ContinuousAt (g sb) 0 := ((hg_ev sb).self_of_nhds).1.continuousAt
    have h1 : ∀ᶠ u in 𝓝 (0 : ℂ), g sb u ∈ ball (slope sb) ε :=
      hcont.eventually (by rw [hg0 sb]; exact isOpen_ball.mem_nhds (mem_ball_self hε))
    have h2 : ∀ᶠ u in 𝓝 (0 : ℂ), ‖u * g sb u‖ < δ := by
      have hc : ContinuousAt (fun u ↦ ‖u * g sb u‖) 0 :=
        (continuousAt_id.mul hcont).norm
      have hmem : Set.Iio δ ∈ 𝓝 ‖(0 : ℂ) * g sb 0‖ := by
        rw [zero_mul, norm_zero]
        exact Iio_mem_nhds hδ
      exact hc.eventually hmem
    filter_upwards [hg_ev sb, h1, h2] with u ha hb hc
    exact ⟨ha.1, ha.2, hb, hc⟩
  obtain ⟨r_gf, hr_gf, hbr_gf⟩ := Metric.eventually_nhds_iff_ball.mp (hg_good false)
  obtain ⟨r_gt, hr_gt, hbr_gt⟩ := Metric.eventually_nhds_iff_ball.mp (hg_good true)
  set ρ : ℝ := min (min (min r_gf r_gt) (min r_f r_t)) (min (min r_v δ₀) r_exh)
  have hρ : 0 < ρ :=
    lt_min (lt_min (lt_min hr_gf hr_gt) (lt_min hr_f hr_t)) (lt_min (lt_min hr_v hδ₀_pos) hr_exh)
  have hρ_gf : ρ ≤ r_gf := (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  have hρ_gt : ρ ≤ r_gt := (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
  have hρ_f : ρ ≤ r_f := (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hρ_t : ρ ≤ r_t := (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hρ_v : ρ ≤ r_v := (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  have hρ_δ0 : ρ ≤ δ₀ := (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
  have hρ_exh : ρ ≤ r_exh := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨{
    σ := σ
    x₀ := x₀
    y₀ := y₀
    a := a
    b := b
    c := c
    d' := d'
    hdetM := hdetM
    hq := hq_mk
    slope := slope
    hslope_ne := ht_ne
    g := g
    ρ := ρ
    δ := δ
    ε := ε
    hρ := hρ
    hδ := hδ
    hε := hε
    hball_disj := hball_disj
    hg0 := hg0
    hg_anal := fun sb u hu ↦ by
      cases sb
      · exact (hbr_gf u (ball_subset_ball hρ_gf hu)).1
      · exact (hbr_gt u (ball_subset_ball hρ_gt hu)).1
    hg_maps := fun sb u hu ↦ by
      cases sb
      · have h := hbr_gf u (ball_subset_ball hρ_gf hu)
        exact ⟨h.2.2.1, h.2.2.2⟩
      · have h := hbr_gt u (ball_subset_ball hρ_gt hu)
        exact ⟨h.2.2.1, h.2.2.2⟩
    hg_zero := fun sb u hu ↦ by
      have hG0 : Gfun (u, g sb u) = 0 := by
        cases sb
        · exact (hbr_gf u (ball_subset_ball hρ_gf hu)).2.1
        · exact (hbr_gt u (ball_subset_ball hρ_gt hu)).2.1
      have hP0 : eval ![u, u * g sb u] P₂ = 0 := by
        rw [show u * g sb u = g sb u * u by ring, eval_blowupPoly_mul P₂ hP₂_0 hP₂_d0 hP₂_d1]
        change u ^ 2 * Gfun (u, g sb u) = 0
        rw [hG0, mul_zero]
      simpa [P₂, eval_shearPoly, Q, eval_shiftAffPoly] using hP0
    hbox_sub := fun u hu w hw ↦
      hpv12 (hbr_v u (ball_subset_ball hρ_v hu))
        (hbd_v w (ball_subset_ball (min_le_right _ _) hw))
    hexhaust := fun u hu w hw huw hF0 ↦ by
      have hP0 : eval ![u, w] P₂ = 0 := by
        simpa [P₂, eval_shearPoly, Q, eval_shiftAffPoly] using hF0
      have hu_δ0 : ‖u‖ < δ₀ := by
        simpa [mem_ball, dist_zero_right] using ball_subset_ball hρ_δ0 hu
      have hw_δ0 : ‖w‖ < δ₀ := by
        simpa [mem_ball, dist_zero_right] using ball_subset_ball (min_le_left _ _) hw
      obtain ⟨hu_ne, ht_le⟩ := hslope_bd u w hu_δ0 hw_δ0 huw hP0
      have hGt : Gfun (u, w / u) = 0 := by
        have hmul := eval_blowupPoly_mul P₂ hP₂_0 hP₂_d0 hP₂_d1 u (w / u)
        rw [div_mul_cancel₀ w hu_ne, hP0] at hmul
        exact (mul_eq_zero.mp hmul.symm).resolve_left (pow_ne_zero 2 hu_ne)
      have hmem_ball := h_exh u (ball_subset_ball hρ_exh hu)
        (w / u) (by simpa [mem_closedBall, dist_zero_right] using ht_le) hGt
      refine ⟨hu_ne, ?_⟩
      rcases hmem_ball with ht0 | ht1
      · refine ⟨false, ht0, ?_⟩
        have hgt := hu_f u (ball_subset_ball hρ_f hu)
          (w / u) (ball_subset_ball ((min_le_left _ _).trans (min_le_left _ _)) ht0) hGt
        rw [hgt, mul_div_cancel₀ w hu_ne]
      · refine ⟨true, ht1, ?_⟩
        have hgt := hu_t u (ball_subset_ball hρ_t hu)
          (w / u) (ball_subset_ball ((min_le_left _ _).trans (min_le_right _ _)) ht1) hGt
        rw [hgt, mul_div_cancel₀ w hu_ne]
    hreal_coord := hreal_xy
    hA₂ := A₂
    hB₂ := B₂
    hC₂ := C₂
    hC₂_ne := hC₂_ne
    hquad := hquad
    hquad_eq := fun u w ↦ hessianQuad_permVec_eq a b c d' u w }⟩

/-! ### Construction of the normalization `C.Normalization` via `TauCeti.PunctureFilling` -/

/-- Choice of pairwise disjoint singular neighborhoods for `C`. -/
def singNhds (C : NodalPlaneCurve) :
    {q // q ∈ _root_.AlgebraicGeometry.projComplexSingularSet C.F} → Set (ℙ ℂ (Fin 3 → ℂ)) :=
  (exists_disjoint_sing_nhds C).choose

theorem isOpen_singNhds (C : NodalPlaneCurve)
    (q : {q // q ∈ _root_.AlgebraicGeometry.projComplexSingularSet C.F}) :
    IsOpen (singNhds C q) :=
  (exists_disjoint_sing_nhds C).choose_spec.1 q

theorem mem_singNhds (C : NodalPlaneCurve)
    (q : {q // q ∈ _root_.AlgebraicGeometry.projComplexSingularSet C.F}) :
    q.1 ∈ singNhds C q :=
  (exists_disjoint_sing_nhds C).choose_spec.2.1 q

theorem pairwise_disjoint_singNhds (C : NodalPlaneCurve) :
    Pairwise fun q₁ q₂ ↦ Disjoint (singNhds C q₁) (singNhds C q₂) :=
  (exists_disjoint_sing_nhds C).choose_spec.2.2

/-- Chosen blow-up data at each node `q`. -/
def nodeData (C : NodalPlaneCurve)
    (q : {q // q ∈ _root_.AlgebraicGeometry.projComplexSingularSet C.F}) :
    NodeBlowupChart C q (singNhds C q) :=
  (exists_nodeBlowupData C q (isOpen_singNhds C q) (mem_singNhds C q)).some

/-- Index type for the `2 N(F)` branches at all complex ordinary nodes of `C`. -/
abbrev NodalPlaneCurve.BranchIdx (C : NodalPlaneCurve) : Type :=
  {q // q ∈ _root_.AlgebraicGeometry.projComplexSingularSet C.F} × Bool

instance NodalPlaneCurve.instFiniteBranchIdx (C : NodalPlaneCurve) : Finite C.BranchIdx :=
  have : Finite {q // q ∈ _root_.AlgebraicGeometry.projComplexSingularSet C.F} :=
    C.hfin_sing.to_subtype
  inferInstance

/-- Affine-shear point in `ℙ²(ℂ)` associated to `(u, w)` in the blow-up data `D`. -/
def NodeBlowupChart.projPt {C : NodalPlaneCurve}
    {q : {p // p ∈ _root_.AlgebraicGeometry.projComplexSingularSet C.F}}
    {Vq : Set (ℙ ℂ (Fin 3 → ℂ))} (D : NodeBlowupChart C q Vq) (u w : ℂ) : ℙ ℂ (Fin 3 → ℂ) :=
  Projectivization.mk ℂ
    (permVec D.σ (D.x₀ + ((D.a : ℂ) * u + (D.b : ℂ) * w))
      (D.y₀ + ((D.c : ℂ) * u + (D.d' : ℂ) * w)))
    (permVec_ne_zero D.σ _ _)

@[simp] theorem NodeBlowupChart.projPt_eq {C : NodalPlaneCurve}
    {q : {p // p ∈ _root_.AlgebraicGeometry.projComplexSingularSet C.F}}
    {Vq : Set (ℙ ℂ (Fin 3 → ℂ))} (D : NodeBlowupChart C q Vq) (u w : ℂ) :
    D.projPt u w = Projectivization.mk ℂ
      (permVec D.σ (D.x₀ + ((D.a : ℂ) * u + (D.b : ℂ) * w))
        (D.y₀ + ((D.c : ℂ) * u + (D.d' : ℂ) * w)))
      (permVec_ne_zero D.σ _ _) := by
  unfold NodeBlowupChart.projPt; rfl

/-- Inverse linear shear recovering `(u, w)` from `p ∈ affineOpen (D.σ 2)`. -/
def NodeBlowupChart.invCoord {C : NodalPlaneCurve}
    {q : {p // p ∈ _root_.AlgebraicGeometry.projComplexSingularSet C.F}}
    {Vq : Set (ℙ ℂ (Fin 3 → ℂ))} (D : NodeBlowupChart C q Vq) (p : ℙ ℂ (Fin 3 → ℂ)) : ℂ × ℂ :=
  let xy := permAffineChart D.σ p
  let dx := xy.1 - D.x₀
  let dy := xy.2 - D.y₀
  let det : ℂ := ((D.a * D.d' - D.b * D.c : ℝ) : ℂ)
  (((D.d' : ℂ) * dx - (D.b : ℂ) * dy) / det, (-(D.c : ℂ) * dx + (D.a : ℂ) * dy) / det)

theorem NodeBlowupChart.invCoord_eq {C : NodalPlaneCurve}
    {q : {p // p ∈ _root_.AlgebraicGeometry.projComplexSingularSet C.F}}
    {Vq : Set (ℙ ℂ (Fin 3 → ℂ))} (D : NodeBlowupChart C q Vq) (p : ℙ ℂ (Fin 3 → ℂ)) :
    D.invCoord p =
      let xy := permAffineChart D.σ p
      let dx := xy.1 - D.x₀
      let dy := xy.2 - D.y₀
      let det : ℂ := ((D.a * D.d' - D.b * D.c : ℝ) : ℂ)
      (((D.d' : ℂ) * dx - (D.b : ℂ) * dy) / det,
        (-(D.c : ℂ) * dx + (D.a : ℂ) * dy) / det) := by
  unfold NodeBlowupChart.invCoord; rfl

theorem NodeBlowupChart.invCoord_projPt {C : NodalPlaneCurve}
    {q : {p // p ∈ _root_.AlgebraicGeometry.projComplexSingularSet C.F}}
    {Vq : Set (ℙ ℂ (Fin 3 → ℂ))} (D : NodeBlowupChart C q Vq) (u w : ℂ) :
    D.invCoord (D.projPt u w) = (u, w) := by
  have hdet : ((D.a * D.d' - D.b * D.c : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr D.hdetM
  simp only [NodeBlowupChart.invCoord, NodeBlowupChart.projPt, permAffineChart_apply_mk,
    permVec_apply_zero, permVec_apply_one, permVec_apply_two, div_one]
  ext <;> (field_simp [hdet]; push_cast; ring)

theorem NodeBlowupChart.projPt_invCoord {C : NodalPlaneCurve}
    {q : {p // p ∈ _root_.AlgebraicGeometry.projComplexSingularSet C.F}}
    {Vq : Set (ℙ ℂ (Fin 3 → ℂ))} (D : NodeBlowupChart C q Vq) {p : ℙ ℂ (Fin 3 → ℂ)}
    (hp : p ∈ (permAffineChart D.σ).source) :
    D.projPt (D.invCoord p).1 (D.invCoord p).2 = p := by
  have hdet : ((D.a * D.d' - D.b * D.c : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr D.hdetM
  have h1 : D.x₀ + ((D.a : ℂ) * (D.invCoord p).1 + (D.b : ℂ) * (D.invCoord p).2) =
      (permAffineChart D.σ p).1 := by
    simp only [NodeBlowupChart.invCoord]; field_simp [hdet]; push_cast; ring
  have h2 : D.y₀ + ((D.c : ℂ) * (D.invCoord p).1 + (D.d' : ℂ) * (D.invCoord p).2) =
      (permAffineChart D.σ p).2 := by
    simp only [NodeBlowupChart.invCoord]; field_simp [hdet]; push_cast; ring
  trans (permAffineChart D.σ).symm (permAffineChart D.σ p)
  · rw [NodeBlowupChart.projPt, permAffineChart_symm_apply]
    exact (Projectivization.mk_eq_mk_iff' _ _ _ _ _).mpr ⟨1, by rw [one_smul, h1, h2]⟩
  · exact (permAffineChart D.σ).left_inv hp

theorem NodeBlowupChart.projPt_ne_q {C : NodalPlaneCurve}
    {q : {p // p ∈ _root_.AlgebraicGeometry.projComplexSingularSet C.F}}
    {Vq : Set (ℙ ℂ (Fin 3 → ℂ))} (D : NodeBlowupChart C q Vq) {u w : ℂ} (hu : u ≠ 0) :
    D.projPt u w ≠ q.1 := fun h ↦ by
  have h1 := congrArg (fun p ↦ (D.invCoord p).1) h
  rw [D.invCoord_projPt] at h1
  have hq0 : D.projPt 0 0 = q.1 := by
    simp [NodeBlowupChart.projPt, D.hq]
  rw [← hq0, D.invCoord_projPt] at h1
  exact hu h1

end PaperLib.AlgebraicGeometry.Real.KleinSchuh
