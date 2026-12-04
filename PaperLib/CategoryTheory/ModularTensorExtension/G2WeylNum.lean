module

public import PaperLib.CategoryTheory.ModularTensorExtension.G2GenericPieri

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Laurent-Polynomial Weyl Numerator and Pieri Identities for $G_2$

This module defines the integral Laurent-polynomial alternating Weyl numerator
`g2WeylNumPoly u w : ℤ[T;T⁻¹]` and its generic specialization `g2WeylNum u w : RatFunc ℂ` at
`g2RatParam`, proving:

- **Symmetry, Alternation, and Wall Vanishing**: `g2WeylNumPoly_symm`,
  `g2WeylNumPoly_weylOrbit_left`, `g2WeylNumPoly_eq_zero_of_fst_zero`,
  `g2WeylNumPoly_eq_zero_of_snd_zero`.
- **Strict Dominance and Positive-Definite Nondegeneracy**: `g2WeightForm3_weylOrbit_lt`,
  `two_mul_g2WeightForm3_le`, `g2WeylNumPoly_coeff_top`, `g2WeylNumPoly_coeff_gt`,
  `g2WeylNum_rho_rho_ne_zero`, and `g2WeylNumPoly_quad_eq_zero_imp`.
- **Root-of-Unity Specialization**: `laurentSpec_g2WeylNum_rootOfUnity` identifies the
  specialization at `g2RootOfUnityUnit k` with `g2WeylSum k u w`, and
  `g2Twist_eq_rootOfUnity_zpow` matches `g2Twist k p` with `(g2RootOfUnity k) ^ g2TwistExp p`.
- **Unweighted and Double-Braid-Weighted Pieri Identities**: `sum_pieri_g2WeylNum` and
  `sum_pieri_twist_g2WeylNum`.
- **Weyl Orbit Regularity**: `g2WeylOrbit_dominant` and `g2WeylOrbit_strictDom_inj`.
-/

@[expose] public section

namespace CategoryTheory

namespace G2Quantum

section WeylNum

open scoped LaurentPolynomial

private lemma g2WeylOrbit_eq (w : Fin 12) (p : ℤ × ℤ) :
    g2WeylOrbit w p =
      match w.1 with
      | 0 => (p.1, p.2)
      | 1 => (-p.1 - 3 * p.2, p.1 + 2 * p.2)
      | 2 => (-2 * p.1 - 3 * p.2, p.1 + p.2)
      | 3 => (-p.1, -p.2)
      | 4 => (p.1 + 3 * p.2, -p.1 - 2 * p.2)
      | 5 => (2 * p.1 + 3 * p.2, -p.1 - p.2)
      | 6 => (-p.1, p.1 + p.2)
      | 7 => (p.1 + 3 * p.2, -p.2)
      | 8 => (2 * p.1 + 3 * p.2, -p.1 - 2 * p.2)
      | 9 => (p.1, -p.1 - p.2)
      | 10 => (-p.1 - 3 * p.2, p.2)
      | _ => (-2 * p.1 - 3 * p.2, p.1 + 2 * p.2) := rfl

private lemma g2PieriWeights_eq (μ : ℕ × ℕ) :
    g2PieriWeights μ =
      {(μ.1 + 1, μ.2)} ∪
        (if 1 ≤ μ.1 then {(μ.1 - 1, μ.2 + 1), (μ.1, μ.2), (μ.1 - 1, μ.2)} else ∅) ∪
        (if 2 ≤ μ.1 then {(μ.1 - 2, μ.2 + 1)} else ∅) ∪
        (if 1 ≤ μ.2 then {(μ.1 + 2, μ.2 - 1), (μ.1 + 1, μ.2 - 1)} else ∅) := rfl

private def g2WeylInvFun (w : Fin 12) : Fin 12 :=
  match w.1 with
  | 0 => 0 | 1 => 5 | 2 => 4 | 3 => 3 | 4 => 2 | 5 => 1 | _ => w

lemma g2WeylOrbit_inj_rho {w₁ w₂ : Fin 12}
    (h : g2WeylOrbit w₁ (1, 1) = g2WeylOrbit w₂ (1, 1)) : w₁ = w₂ := by
  fin_cases w₁ <;> fin_cases w₂ <;> simp [g2WeylOrbit_eq] at h ⊢

private lemma g2WeylInvEquiv_eq_fun (w : Fin 12) : g2WeylInvEquiv w = g2WeylInvFun w := by
  apply g2WeylOrbit_inj_rho
  have h : g2WeylOrbit w (g2WeylOrbit (g2WeylInvFun w) (1, 1)) = (1, 1) := by
    fin_cases w <;> simp [g2WeylInvFun, g2WeylOrbit_eq]
  have h' := congrArg (g2WeylOrbit (g2WeylInvEquiv w)) h
  rw [g2WeylOrbit_inv_left] at h'
  exact h'.symm

lemma g2WeylInvEquiv_invol (w : Fin 12) : g2WeylInvEquiv (g2WeylInvEquiv w) = w := by
  rw [g2WeylInvEquiv_eq_fun, g2WeylInvEquiv_eq_fun]
  fin_cases w <;> decide

lemma g2WeylInvEquiv_zero : g2WeylInvEquiv 0 = 0 := by
  rw [g2WeylInvEquiv_eq_fun]; decide

private def mulLeftEquiv (w₀ : Fin 12) : Fin 12 ≃ Fin 12 where
  toFun σ := g2WeylMul w₀ σ
  invFun σ := g2WeylMul (g2WeylInvEquiv w₀) σ
  left_inv σ := by
    apply g2WeylOrbit_inj_rho
    rw [g2WeylOrbit_mul, g2WeylOrbit_mul, g2WeylOrbit_inv_left]
  right_inv σ := by
    apply g2WeylOrbit_inj_rho
    have h := g2WeylOrbit_inv_left (g2WeylInvEquiv w₀) (g2WeylOrbit σ (1, 1))
    rw [g2WeylInvEquiv_invol] at h
    rw [g2WeylOrbit_mul, g2WeylOrbit_mul, h]

private def mulRightEquiv (w₀ : Fin 12) : Fin 12 ≃ Fin 12 where
  toFun σ := g2WeylMul σ w₀
  invFun σ := g2WeylMul σ (g2WeylInvEquiv w₀)
  left_inv σ := by
    apply g2WeylOrbit_inj_rho
    have h := g2WeylOrbit_inv_left (g2WeylInvEquiv w₀) (1, 1)
    rw [g2WeylInvEquiv_invol] at h
    rw [g2WeylOrbit_mul, g2WeylOrbit_mul, h]
  right_inv σ := by
    apply g2WeylOrbit_inj_rho
    rw [g2WeylOrbit_mul, g2WeylOrbit_mul, g2WeylOrbit_inv_left]

lemma g2WeylSign_sq_int (w : Fin 12) : g2WeylSign w * g2WeylSign w = 1 := by
  fin_cases w <;> simp [g2WeylSign_def]

lemma g2WeylSign_inv_int (w : Fin 12) :
    g2WeylSign (g2WeylInvEquiv w) = g2WeylSign w :=
  g2WeylSign_inv w

lemma g2WeightForm3_weylOrbit_adj (w : Fin 12) (u v : ℤ × ℤ) :
    g2WeightForm3 (g2WeylOrbit w u) v =
      g2WeightForm3 u (g2WeylOrbit (g2WeylInvEquiv w) v) := by
  have h := g2WeightForm_weylOrbit_adj_equiv w u v
  rw [g2WeightForm_eq_div_three, g2WeightForm_eq_div_three] at h
  have h3 : (g2WeightForm3 (g2WeylOrbit w u) v : ℝ) =
      (g2WeightForm3 u (g2WeylOrbit (g2WeylInvEquiv w) v) : ℝ) := by linarith
  exact Int.cast_injective h3

lemma g2WeylOrbit_add (w : Fin 12) (u v : ℤ × ℤ) :
    g2WeylOrbit w (u + v) = g2WeylOrbit w u + g2WeylOrbit w v := by
  fin_cases w <;> refine Prod.ext ?_ ?_ <;>
    simp only [g2WeylOrbit_eq, Prod.fst_add, Prod.snd_add] <;> ring

lemma g2WeylOrbit_sub (w : Fin 12) (u v : ℤ × ℤ) :
    g2WeylOrbit w (u - v) = g2WeylOrbit w u - g2WeylOrbit w v := by
  fin_cases w <;> refine Prod.ext ?_ ?_ <;>
    simp only [g2WeylOrbit_eq, Prod.fst_sub, Prod.snd_sub] <;> ring

lemma g2WeylOrbit_inv_self (w : Fin 12) (u : ℤ × ℤ) :
    g2WeylOrbit (g2WeylInvEquiv w) (g2WeylOrbit w u) = u :=
  g2WeylOrbit_inv_left w u

lemma g2WeylOrbit_self_inv (w : Fin 12) (u : ℤ × ℤ) :
    g2WeylOrbit w (g2WeylOrbit (g2WeylInvEquiv w) u) = u := by
  have h := g2WeylOrbit_inv_left (g2WeylInvEquiv w) u
  rw [g2WeylInvEquiv_invol] at h
  exact h

lemma g2WeylOrbit_six (u : ℤ × ℤ) : g2WeylOrbit 6 u = g2SimpleRefl 0 u := by
  refine Prod.ext ?_ ?_ <;> simp [g2WeylOrbit_eq, g2SimpleRefl_zero]; ring

lemma g2WeylOrbit_seven (u : ℤ × ℤ) : g2WeylOrbit 7 u = g2SimpleRefl 1 u := by
  refine Prod.ext ?_ ?_ <;> simp [g2WeylOrbit_eq, g2SimpleRefl_one]

lemma g2WeylOrbit_inv_invariant {α : Type*} (f : ℤ × ℤ → α)
    (h0 : ∀ u, f (g2SimpleRefl 0 u) = f u)
    (h1 : ∀ u, f (g2SimpleRefl 1 u) = f u) (w : Fin 12) (u : ℤ × ℤ) :
    f (g2WeylOrbit w u) = f u := by
  have heq0 : ∀ v, g2SimpleRefl 0 v = (-v.1, v.2 + v.1) := fun v ↦ g2SimpleRefl_zero v
  have heq1 : ∀ v, g2SimpleRefl 1 v = (v.1 + 3 * v.2, -v.2) := fun v ↦ g2SimpleRefl_one v
  fin_cases w
  · rfl
  · change f (g2WeylOrbit 1 u) = f u
    have : g2WeylOrbit 1 u = g2SimpleRefl 0 (g2SimpleRefl 1 u) := by
      refine Prod.ext ?_ ?_ <;> simp [g2WeylOrbit_eq, heq0, heq1] <;> ring
    rw [this, h0, h1]
  · change f (g2WeylOrbit 2 u) = f u
    have : g2WeylOrbit 2 u =
        g2SimpleRefl 0 (g2SimpleRefl 1 (g2SimpleRefl 0 (g2SimpleRefl 1 u))) := by
      refine Prod.ext ?_ ?_ <;> simp [g2WeylOrbit_eq, heq0, heq1] <;> ring
    rw [this, h0, h1, h0, h1]
  · change f (g2WeylOrbit 3 u) = f u
    have : g2WeylOrbit 3 u =
        g2SimpleRefl 1 (g2SimpleRefl 0 (g2SimpleRefl 1
          (g2SimpleRefl 0 (g2SimpleRefl 1 (g2SimpleRefl 0 u))))) := by
      refine Prod.ext ?_ ?_ <;> simp [g2WeylOrbit_eq, heq0, heq1] <;> ring
    rw [this, h1, h0, h1, h0, h1, h0]
  · change f (g2WeylOrbit 4 u) = f u
    have : g2WeylOrbit 4 u =
        g2SimpleRefl 1 (g2SimpleRefl 0 (g2SimpleRefl 1 (g2SimpleRefl 0 u))) := by
      refine Prod.ext ?_ ?_ <;> simp [g2WeylOrbit_eq, heq0, heq1] <;> ring
    rw [this, h1, h0, h1, h0]
  · change f (g2WeylOrbit 5 u) = f u
    have : g2WeylOrbit 5 u = g2SimpleRefl 1 (g2SimpleRefl 0 u) := by
      refine Prod.ext ?_ ?_ <;> simp [g2WeylOrbit_eq, heq0, heq1] <;> ring
    rw [this, h1, h0]
  · change f (g2WeylOrbit 6 u) = f u; rw [g2WeylOrbit_six, h0]
  · change f (g2WeylOrbit 7 u) = f u; rw [g2WeylOrbit_seven, h1]
  · change f (g2WeylOrbit 8 u) = f u
    have : g2WeylOrbit 8 u = g2SimpleRefl 1 (g2SimpleRefl 0 (g2SimpleRefl 1 u)) := by
      refine Prod.ext ?_ ?_ <;> simp [g2WeylOrbit_eq, heq0, heq1] <;> ring
    rw [this, h1, h0, h1]
  · change f (g2WeylOrbit 9 u) = f u
    have : g2WeylOrbit 9 u =
        g2SimpleRefl 1 (g2SimpleRefl 0 (g2SimpleRefl 1
          (g2SimpleRefl 0 (g2SimpleRefl 1 u)))) := by
      refine Prod.ext ?_ ?_ <;> simp [g2WeylOrbit_eq, heq0, heq1] <;> ring
    rw [this, h1, h0, h1, h0, h1]
  · change f (g2WeylOrbit 10 u) = f u
    have : g2WeylOrbit 10 u =
        g2SimpleRefl 0 (g2SimpleRefl 1 (g2SimpleRefl 0
          (g2SimpleRefl 1 (g2SimpleRefl 0 u)))) := by
      refine Prod.ext ?_ ?_ <;> simp [g2WeylOrbit_eq, heq0, heq1] <;> ring
    rw [this, h0, h1, h0, h1, h0]
  · change f (g2WeylOrbit 11 u) = f u
    have : g2WeylOrbit 11 u = g2SimpleRefl 0 (g2SimpleRefl 1 (g2SimpleRefl 0 u)) := by
      refine Prod.ext ?_ ?_ <;> simp [g2WeylOrbit_eq, heq0, heq1] <;> ring
    rw [this, h0, h1, h0]

/-! ### 1. Casimir Exponent and Laurent-Polynomial Weyl Numerator -/

/-- Integer-scaled quadratic Casimir / ribbon twist exponent
$\langle \mu, \mu + 2\rho \rangle_3 = 3 \langle \mu, \mu + 2\rho \rangle$. -/
def g2TwistExp (μ : ℤ × ℤ) : ℤ :=
  g2WeightForm3 μ (μ + (2, 2))

lemma g2TwistExp_def (μ : ℤ × ℤ) : g2TwistExp μ = g2WeightForm3 μ (μ + (2, 2)) := rfl

@[simp] lemma g2TwistExp_zero : g2TwistExp (0, 0) = 0 := by
  simp [g2TwistExp, g2WeightForm3_eq]

lemma g2TwistExp_fund : g2TwistExp (1, 0) = 12 := by
  simp [g2TwistExp, g2WeightForm3_eq]

lemma g2TwistExp_eq_diff (μ : ℤ × ℤ) :
    g2TwistExp μ = g2WeightForm3 (μ + (1, 1)) (μ + (1, 1)) - 14 := by
  simp only [g2TwistExp, g2WeightForm3_eq, Prod.fst_add, Prod.snd_add]; ring

lemma g2TwistExp_weyl_shift (w : Fin 12) (μ : ℤ × ℤ) :
    g2TwistExp (g2WeylOrbit w (μ + (1, 1)) - (1, 1)) = g2TwistExp μ := by
  rw [g2TwistExp_eq_diff, g2TwistExp_eq_diff, sub_add_cancel, g2WeightForm3_weylOrbit_both]

/-- Exact match between `g2Twist k p` and `(g2RootOfUnity k) ^ g2TwistExp p`. -/
theorem g2Twist_eq_rootOfUnity_zpow (k : ℕ) (p : g2Alcove k) :
    g2Twist k p = (g2RootOfUnity k) ^ g2TwistExp ((p.1.1 : ℤ), (p.1.2 : ℤ)) := by
  rw [g2Twist_def, g2RootOfUnity_zpow, g2WeightForm_eq_div_three]
  congr 1
  simp only [g2TwistExp, Prod.mk_add_mk, Complex.ofReal_div, Complex.ofReal_mul,
    Complex.ofReal_intCast, Complex.ofReal_add, Complex.ofReal_ofNat, Complex.ofReal_natCast]
  have hk4 : ((k : ℂ) + 4) ≠ 0 := by
    exact_mod_cast (show (0 : ℝ) < (k : ℝ) + 4 by positivity).ne'
  have hk3 : (3 * ((k : ℂ) + 4)) ≠ 0 := mul_ne_zero (by norm_num) hk4
  field_simp

/-- Alternating Weyl numerator as an integral Laurent polynomial in `ℤ[T; T⁻¹]`. -/
noncomputable def g2WeylNumPoly (u w : ℤ × ℤ) : ℤ[T;T⁻¹] :=
  ∑ σ : Fin 12,
    LaurentPolynomial.C (g2WeylSign σ) *
      LaurentPolynomial.T (2 * g2WeightForm3 (g2WeylOrbit σ u) w)

lemma g2WeylNumPoly_def (u w : ℤ × ℤ) :
    g2WeylNumPoly u w =
      ∑ σ : Fin 12,
        LaurentPolynomial.C (g2WeylSign σ) *
          LaurentPolynomial.T (2 * g2WeightForm3 (g2WeylOrbit σ u) w) := rfl

/-- Alternating Weyl numerator evaluated at the generic parameter `g2RatParam` in `RatFunc ℂ`. -/
noncomputable def g2WeylNum (u w : ℤ × ℤ) : RatFunc ℂ :=
  TauCeti.laurentEval (R := ℤ) g2RatParam (g2WeylNumPoly u w)

lemma g2WeylNum_eq_sum (u w : ℤ × ℤ) :
    g2WeylNum u w =
      ∑ σ : Fin 12, (g2WeylSign σ : RatFunc ℂ) *
        (g2RatParam : RatFunc ℂ) ^ (2 * g2WeightForm3 (g2WeylOrbit σ u) w) := by
  simp only [g2WeylNum, g2WeylNumPoly, map_sum, map_mul, eq_intCast, map_intCast,
    TauCeti.laurentEval_T, Units.val_zpow_eq_zpow_val]

lemma g2WeylNum_mem_laurent (u w : ℤ × ℤ) :
    g2WeylNum u w ∈ laurentSubring g2RatParam :=
  mem_laurentSubring_laurentEval g2RatParam (g2WeylNumPoly u w)

lemma g2WeylNumPoly_symm (u w : ℤ × ℤ) : g2WeylNumPoly u w = g2WeylNumPoly w u := by
  simp only [g2WeylNumPoly]
  refine Fintype.sum_equiv g2WeylInvEquiv _ _ fun σ ↦ ?_
  rw [g2WeylSign_inv_int, g2WeightForm3_weylOrbit_adj, g2WeightForm3_symm]

lemma g2WeylNum_symm (u w : ℤ × ℤ) : g2WeylNum u w = g2WeylNum w u := by
  rw [g2WeylNum, g2WeylNumPoly_symm]; rfl

lemma g2WeylNumPoly_weylOrbit_left (w₀ : Fin 12) (u w : ℤ × ℤ) :
    g2WeylNumPoly (g2WeylOrbit w₀ u) w =
      LaurentPolynomial.C (g2WeylSign w₀) * g2WeylNumPoly u w := by
  simp only [g2WeylNumPoly, Finset.mul_sum]
  refine Fintype.sum_equiv (mulRightEquiv w₀) _ _ fun σ ↦ ?_
  change LaurentPolynomial.C (g2WeylSign σ) *
      LaurentPolynomial.T (2 * g2WeightForm3 (g2WeylOrbit σ (g2WeylOrbit w₀ u)) w) =
    LaurentPolynomial.C (g2WeylSign w₀) *
      (LaurentPolynomial.C (g2WeylSign (g2WeylMul σ w₀)) *
        LaurentPolynomial.T (2 * g2WeightForm3 (g2WeylOrbit (g2WeylMul σ w₀) u) w))
  rw [g2WeylOrbit_mul, g2WeylSign_mul, ← mul_assoc, ← map_mul]
  congr 1; congr 1
  rw [mul_comm (g2WeylSign σ) (g2WeylSign w₀), ← mul_assoc, g2WeylSign_sq_int, one_mul]

lemma g2WeylNumPoly_weylOrbit_right (w₀ : Fin 12) (u w : ℤ × ℤ) :
    g2WeylNumPoly u (g2WeylOrbit w₀ w) =
      LaurentPolynomial.C (g2WeylSign w₀) * g2WeylNumPoly u w := by
  rw [g2WeylNumPoly_symm, g2WeylNumPoly_weylOrbit_left, g2WeylNumPoly_symm]

lemma g2WeylNum_weylOrbit_left (w₀ : Fin 12) (u w : ℤ × ℤ) :
    g2WeylNum (g2WeylOrbit w₀ u) w = (g2WeylSign w₀ : RatFunc ℂ) * g2WeylNum u w := by
  simp only [g2WeylNum, g2WeylNumPoly_weylOrbit_left, map_mul, eq_intCast, map_intCast]

lemma g2WeylNum_weylOrbit_right (w₀ : Fin 12) (u w : ℤ × ℤ) :
    g2WeylNum u (g2WeylOrbit w₀ w) = (g2WeylSign w₀ : RatFunc ℂ) * g2WeylNum u w := by
  rw [g2WeylNum_symm, g2WeylNum_weylOrbit_left, g2WeylNum_symm]

private lemma laurent_two_ne_zero : (2 : ℤ[T;T⁻¹]) ≠ 0 := by
  intro h
  have h1 : TauCeti.laurentEval (R := ℤ) g2RatParam (2 : ℤ[T;T⁻¹]) = 0 := by
    rw [h, map_zero]
  rw [map_ofNat] at h1
  exact two_ne_zero h1

lemma g2WeylNumPoly_eq_zero_of_fst_zero {u w : ℤ × ℤ} (h : u.1 = 0) :
    g2WeylNumPoly u w = 0 := by
  have hfix : g2WeylOrbit 6 u = u := by
    refine Prod.ext ?_ ?_ <;> simp [g2WeylOrbit_eq, h]
  have heq := g2WeylNumPoly_weylOrbit_left 6 u w
  rw [hfix] at heq
  have hs : g2WeylSign 6 = -1 := by rw [g2WeylSign_def]; decide
  rw [hs, map_neg, map_one, neg_mul, one_mul] at heq
  have h2 : (2 : ℤ[T;T⁻¹]) * g2WeylNumPoly u w = 0 := by
    calc (2 : ℤ[T;T⁻¹]) * g2WeylNumPoly u w
        = g2WeylNumPoly u w + g2WeylNumPoly u w := two_mul _
      _ = g2WeylNumPoly u w + -g2WeylNumPoly u w := by conv_rhs => rw [← heq]
      _ = 0 := add_neg_cancel _
  exact (mul_eq_zero.mp h2).resolve_left laurent_two_ne_zero

lemma g2WeylNumPoly_eq_zero_of_snd_zero {u w : ℤ × ℤ} (h : u.2 = 0) :
    g2WeylNumPoly u w = 0 := by
  have hfix : g2WeylOrbit 7 u = u := by
    refine Prod.ext ?_ ?_ <;> simp [g2WeylOrbit_eq, h]
  have heq := g2WeylNumPoly_weylOrbit_left 7 u w
  rw [hfix] at heq
  have hs : g2WeylSign 7 = -1 := by rw [g2WeylSign_def]; decide
  rw [hs, map_neg, map_one, neg_mul, one_mul] at heq
  have h2 : (2 : ℤ[T;T⁻¹]) * g2WeylNumPoly u w = 0 := by
    calc (2 : ℤ[T;T⁻¹]) * g2WeylNumPoly u w
        = g2WeylNumPoly u w + g2WeylNumPoly u w := two_mul _
      _ = g2WeylNumPoly u w + -g2WeylNumPoly u w := by conv_rhs => rw [← heq]
      _ = 0 := add_neg_cancel _
  exact (mul_eq_zero.mp h2).resolve_left laurent_two_ne_zero

lemma g2WeylNum_eq_zero_of_fst_zero {u w : ℤ × ℤ} (h : u.1 = 0) : g2WeylNum u w = 0 := by
  rw [g2WeylNum, g2WeylNumPoly_eq_zero_of_fst_zero h, map_zero]

lemma g2WeylNum_eq_zero_of_snd_zero {u w : ℤ × ℤ} (h : u.2 = 0) : g2WeylNum u w = 0 := by
  rw [g2WeylNum, g2WeylNumPoly_eq_zero_of_snd_zero h, map_zero]

/-- Strict dominance of `g2WeightForm3`: for strictly dominant `u, w` and `σ ≠ 0`,
`g2WeightForm3 (g2WeylOrbit σ u) w < g2WeightForm3 u w`. -/
lemma g2WeightForm3_weylOrbit_lt {u w : ℤ × ℤ}
    (hu1 : 0 < u.1) (hu2 : 0 < u.2) (hw1 : 0 < w.1) (hw2 : 0 < w.2)
    {σ : Fin 12} (hσ : σ ≠ 0) :
    g2WeightForm3 (g2WeylOrbit σ u) w < g2WeightForm3 u w := by
  fin_cases σ
  · exact (hσ rfl).elim
  all_goals simp only [g2WeylOrbit_eq, g2WeightForm3_eq]; nlinarith

/-- Positive-definiteness Cauchy--Schwarz inequality for `g2WeightForm3`. -/
lemma two_mul_g2WeightForm3_le (u w : ℤ × ℤ) :
    2 * g2WeightForm3 u w ≤ g2WeightForm3 u u + g2WeightForm3 w w := by
  have h : 2 * (g2WeightForm3 u u + g2WeightForm3 w w - 2 * g2WeightForm3 u w) =
      (2 * (u.1 - w.1) + 3 * (u.2 - w.2)) ^ 2 + 3 * (u.2 - w.2) ^ 2 := by
    simp only [g2WeightForm3_eq]; ring
  nlinarith [sq_nonneg (2 * (u.1 - w.1) + 3 * (u.2 - w.2)), sq_nonneg (u.2 - w.2)]

lemma two_mul_g2WeightForm3_eq_iff (u w : ℤ × ℤ) :
    2 * g2WeightForm3 u w = g2WeightForm3 u u + g2WeightForm3 w w ↔ u = w := by
  constructor
  · intro heq
    have h : (2 * (u.1 - w.1) + 3 * (u.2 - w.2)) ^ 2 + 3 * (u.2 - w.2) ^ 2 = 0 := by
      have hid : 2 * (g2WeightForm3 u u + g2WeightForm3 w w - 2 * g2WeightForm3 u w) =
          (2 * (u.1 - w.1) + 3 * (u.2 - w.2)) ^ 2 + 3 * (u.2 - w.2) ^ 2 := by
        simp only [g2WeightForm3_eq]; ring
      linarith
    have h2 : u.2 - w.2 = 0 := by nlinarith [sq_nonneg (2 * (u.1 - w.1) + 3 * (u.2 - w.2))]
    have h1 : u.1 - w.1 = 0 := by nlinarith
    exact Prod.ext (sub_eq_zero.mp h1) (sub_eq_zero.mp h2)
  · rintro rfl; ring

private lemma coeff_C_mul_T (a : ℤ) (n d : ℤ) :
    (LaurentPolynomial.C a * LaurentPolynomial.T n : ℤ[T;T⁻¹]).coeff d =
      if n = d then a else 0 := by
  rw [← LaurentPolynomial.single_eq_C_mul_T]
  exact Finsupp.single_apply

private lemma coeff_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℤ[T;T⁻¹]) (d : ℤ) :
    (∑ i ∈ s, f i).coeff d = ∑ i ∈ s, (f i).coeff d := by
  induction s using Finset.cons_induction with
  | empty => rfl
  | cons a s ha ih =>
    rw [Finset.sum_cons, Finset.sum_cons]
    change (f a).coeff d + (∑ i ∈ s, f i).coeff d = (f a).coeff d + ∑ i ∈ s, (f i).coeff d
    rw [ih]

lemma g2WeylNumPoly_coeff_top {u w : ℤ × ℤ}
    (hu1 : 0 < u.1) (hu2 : 0 < u.2) (hw1 : 0 < w.1) (hw2 : 0 < w.2) :
    (g2WeylNumPoly u w).coeff (2 * g2WeightForm3 u w) = 1 := by
  change (∑ σ : Fin 12,
      (LaurentPolynomial.C (g2WeylSign σ) *
        LaurentPolynomial.T (2 * g2WeightForm3 (g2WeylOrbit σ u) w) : ℤ[T;T⁻¹])).coeff
      (2 * g2WeightForm3 u w) = 1
  rw [coeff_finset_sum, Finset.sum_eq_single (0 : Fin 12)]
  · rw [coeff_C_mul_T, g2WeylOrbit_zero]
    simp only [↓reduceIte, g2WeylSign_def]; decide
  · intro σ _ hσ
    rw [coeff_C_mul_T]
    have hlt := g2WeightForm3_weylOrbit_lt hu1 hu2 hw1 hw2 hσ
    have hne : 2 * g2WeightForm3 (g2WeylOrbit σ u) w ≠ 2 * g2WeightForm3 u w := by omega
    simp only [hne, ↓reduceIte]
  · intro hm; exact (hm (Finset.mem_univ _)).elim

lemma g2WeylNumPoly_coeff_gt {u w : ℤ × ℤ}
    (hu1 : 0 < u.1) (hu2 : 0 < u.2) (hw1 : 0 < w.1) (hw2 : 0 < w.2)
    {d : ℤ} (hd : 2 * g2WeightForm3 u w < d) :
    (g2WeylNumPoly u w).coeff d = 0 := by
  change (∑ σ : Fin 12,
      (LaurentPolynomial.C (g2WeylSign σ) *
        LaurentPolynomial.T (2 * g2WeightForm3 (g2WeylOrbit σ u) w) : ℤ[T;T⁻¹])).coeff d = 0
  rw [coeff_finset_sum]
  refine Finset.sum_eq_zero fun σ _ ↦ ?_
  rw [coeff_C_mul_T]
  have hle : g2WeightForm3 (g2WeylOrbit σ u) w ≤ g2WeightForm3 u w := by
    by_cases hσ : σ = 0
    · subst hσ; exact le_rfl
    · exact le_of_lt (g2WeightForm3_weylOrbit_lt hu1 hu2 hw1 hw2 hσ)
  have hne : 2 * g2WeightForm3 (g2WeylOrbit σ u) w ≠ d := by omega
  simp only [hne, ↓reduceIte]

lemma g2WeylNum_rho_rho_ne_zero : g2WeylNum (1, 1) (1, 1) ≠ 0 := by
  intro h0
  have hp : g2WeylNumPoly (1, 1) (1, 1) = 0 :=
    laurentEval_g2RatParam_injective (by rw [← g2WeylNum, h0, map_zero])
  have hc := congrArg (fun q : ℤ[T;T⁻¹] ↦ q.coeff (2 * g2WeightForm3 (1, 1) (1, 1))) hp
  rw [g2WeylNumPoly_coeff_top (by decide) (by decide) (by decide) (by decide)] at hc
  exact one_ne_zero hc

/-- Positive-definite quadratic nondegeneracy of the alternating Weyl numerator matrix
`W(μ + ρ, ν + ρ)` over `ℤ[T; T⁻¹]`. -/
theorem g2WeylNumPoly_quad_eq_zero_imp (B : Finset (ℕ × ℕ)) (a : ℕ × ℕ → ℤ)
    (hsum : ∑ μ ∈ B, ∑ ν ∈ B,
      LaurentPolynomial.C (a μ * a ν) *
        g2WeylNumPoly ((μ.1 : ℤ) + 1, (μ.2 : ℤ) + 1)
          ((ν.1 : ℤ) + 1, (ν.2 : ℤ) + 1) = 0) :
    ∀ μ ∈ B, a μ = 0 := by
  by_contra hne
  push Not at hne
  let S := B.filter fun μ ↦ a μ ≠ 0
  have hSne : S.Nonempty := by
    obtain ⟨μ, hμB, hμa⟩ := hne
    exact ⟨μ, Finset.mem_filter.mpr ⟨hμB, hμa⟩⟩
  let normFn : ℕ × ℕ → ℤ := fun μ ↦
    g2WeightForm3 ((μ.1 : ℤ) + 1, (μ.2 : ℤ) + 1) ((μ.1 : ℤ) + 1, (μ.2 : ℤ) + 1)
  obtain ⟨μ₀, hμ₀S, hmax⟩ := Finset.exists_max_image S normFn hSne
  let M : ℤ := normFn μ₀
  have hS_sum : ∑ μ ∈ S, ∑ ν ∈ S,
      LaurentPolynomial.C (a μ * a ν) *
        g2WeylNumPoly ((μ.1 : ℤ) + 1, (μ.2 : ℤ) + 1)
          ((ν.1 : ℤ) + 1, (ν.2 : ℤ) + 1) = 0 := by
    have h1 : ∀ μ ∈ B,
        (∑ ν ∈ B, LaurentPolynomial.C (a μ * a ν) *
          g2WeylNumPoly ((μ.1 : ℤ) + 1, (μ.2 : ℤ) + 1)
            ((ν.1 : ℤ) + 1, (ν.2 : ℤ) + 1)) =
        ∑ ν ∈ S, LaurentPolynomial.C (a μ * a ν) *
          g2WeylNumPoly ((μ.1 : ℤ) + 1, (μ.2 : ℤ) + 1)
            ((ν.1 : ℤ) + 1, (ν.2 : ℤ) + 1) := by
      intro μ _
      symm
      refine Finset.sum_subset (Finset.filter_subset _ B) fun ν hνB hνS ↦ ?_
      have ha0 : a ν = 0 := by
        by_contra hc; exact hνS (Finset.mem_filter.mpr ⟨hνB, hc⟩)
      simp [ha0]
    rw [Finset.sum_congr rfl h1] at hsum
    rw [← hsum]
    refine Finset.sum_subset (Finset.filter_subset _ B) fun μ hμB hμS ↦ ?_
    have ha0 : a μ = 0 := by
      by_contra hc; exact hμS (Finset.mem_filter.mpr ⟨hμB, hc⟩)
    simp [ha0]
  have hcoeff := congrArg (fun q : ℤ[T;T⁻¹] ↦ q.coeff (2 * M)) hS_sum
  simp only [coeff_finset_sum] at hcoeff
  have hzero : (0 : ℤ[T;T⁻¹]).coeff (2 * M) = 0 := rfl
  rw [hzero] at hcoeff
  have hterm (μ ν : ℕ × ℕ) (hμ : μ ∈ S) (hν : ν ∈ S) :
      (LaurentPolynomial.C (a μ * a ν) *
        g2WeylNumPoly ((μ.1 : ℤ) + 1, (μ.2 : ℤ) + 1)
          ((ν.1 : ℤ) + 1, (ν.2 : ℤ) + 1)).coeff (2 * M) =
      if μ = ν ∧ normFn μ = M then a μ * a μ else 0 := by
    have hCmul : ∀ (c : ℤ) (p : ℤ[T;T⁻¹]) (d : ℤ),
        (LaurentPolynomial.C c * p).coeff d = c * p.coeff d := by
      intro c p d
      rw [← LaurentPolynomial.smul_eq_C_mul, AddMonoidAlgebra.coeff_smul_apply]
      exact smul_eq_mul _ _
    rw [hCmul]
    have hleμ : normFn μ ≤ M := hmax μ hμ
    have hleν : normFn ν ≤ M := hmax ν hν
    let u : ℤ × ℤ := ((μ.1 : ℤ) + 1, (μ.2 : ℤ) + 1)
    let w : ℤ × ℤ := ((ν.1 : ℤ) + 1, (ν.2 : ℤ) + 1)
    have hu1 : 0 < u.1 := by positivity
    have hu2 : 0 < u.2 := by positivity
    have hw1 : 0 < w.1 := by positivity
    have hw2 : 0 < w.2 := by positivity
    by_cases hcond : μ = ν ∧ normFn μ = M
    · obtain ⟨rfl, hM⟩ := hcond
      simp only [hM, and_self, ↓reduceIte]
      have htop : 2 * M = 2 * g2WeightForm3 u u := by rw [← hM]
      rw [htop, g2WeylNumPoly_coeff_top hu1 hu2 hu1 hu2, mul_one]
    · simp only [hcond, ↓reduceIte]
      have hlt : 2 * g2WeightForm3 u w < 2 * M := by
        have hcs := two_mul_g2WeightForm3_le u w
        by_cases heq : u = w
        · have hμν : μ = ν := by
            have h1 := congrArg _root_.Prod.fst heq
            have h2 := congrArg _root_.Prod.snd heq
            dsimp only [u, w] at h1 h2
            exact _root_.Prod.ext (by omega) (by omega)
          have hneM : normFn μ ≠ M := fun h ↦ hcond ⟨hμν, h⟩
          subst hμν
          have : normFn μ < M := lt_of_le_of_ne hleμ hneM
          change 2 * normFn μ < 2 * M
          omega
        · have hne_cs : 2 * g2WeightForm3 u w ≠ normFn μ + normFn ν := fun h ↦
            heq ((two_mul_g2WeightForm3_eq_iff u w).mp h)
          have hstrict : 2 * g2WeightForm3 u w < normFn μ + normFn ν :=
            lt_of_le_of_ne hcs hne_cs
          omega
      rw [g2WeylNumPoly_coeff_gt hu1 hu2 hw1 hw2 hlt, mul_zero]
  have hnonneg : ∀ μ ∈ S, 0 ≤ ∑ ν ∈ S,
      (LaurentPolynomial.C (a μ * a ν) *
        g2WeylNumPoly ((μ.1 : ℤ) + 1, (μ.2 : ℤ) + 1)
          ((ν.1 : ℤ) + 1, (ν.2 : ℤ) + 1)).coeff (2 * M) := by
    intro μ hμ
    refine Finset.sum_nonneg fun ν hν ↦ ?_
    rw [hterm μ ν hμ hν]
    split_ifs
    · exact mul_self_nonneg _
    · exact le_rfl
  have hpos : 0 < ∑ ν ∈ S,
      (LaurentPolynomial.C (a μ₀ * a ν) *
        g2WeylNumPoly ((μ₀.1 : ℤ) + 1, (μ₀.2 : ℤ) + 1)
          ((ν.1 : ℤ) + 1, (ν.2 : ℤ) + 1)).coeff (2 * M) := by
    have hsingle : ∀ ν ∈ S,
        (LaurentPolynomial.C (a μ₀ * a ν) *
          g2WeylNumPoly ((μ₀.1 : ℤ) + 1, (μ₀.2 : ℤ) + 1)
            ((ν.1 : ℤ) + 1, (ν.2 : ℤ) + 1)).coeff (2 * M) =
        if ν = μ₀ then a μ₀ * a μ₀ else 0 := by
      intro ν hν
      rw [hterm μ₀ ν hμ₀S hν]
      by_cases h : ν = μ₀
      · subst h; simp [M]
      · have h' : ¬ (μ₀ = ν ∧ normFn μ₀ = M) := fun hc ↦ h hc.1.symm
        simp [h, h']
    rw [Finset.sum_congr rfl hsingle]
    simp only [Finset.sum_ite_eq', hμ₀S, ↓reduceIte]
    have ha0 : a μ₀ ≠ 0 := (Finset.mem_filter.mp hμ₀S).2
    exact mul_self_pos.mpr ha0
  have hgt : 0 < ∑ μ ∈ S, ∑ ν ∈ S,
      (LaurentPolynomial.C (a μ * a ν) *
        g2WeylNumPoly ((μ.1 : ℤ) + 1, (μ.2 : ℤ) + 1)
          ((ν.1 : ℤ) + 1, (ν.2 : ℤ) + 1)).coeff (2 * M) :=
    Finset.sum_pos' hnonneg ⟨μ₀, hμ₀S, hpos⟩
  omega

/-- Specialization of `g2WeylNum u w` at `v₀ = g2RootOfUnityUnit k` equals `g2WeylSum k u w`. -/
theorem laurentSpec_g2WeylNum_rootOfUnity (k : ℕ) (u w : ℤ × ℤ) :
    laurentSpec (g2RootOfUnityUnit k) ⟨g2WeylNum u w, g2WeylNum_mem_laurent u w⟩ =
      g2WeylSum k u w := by
  change laurentSpec (g2RootOfUnityUnit k)
      ⟨TauCeti.laurentEval (R := ℤ) g2RatParam (g2WeylNumPoly u w),
        mem_laurentSubring_laurentEval g2RatParam (g2WeylNumPoly u w)⟩ = _
  rw [laurentSpec_laurentEval, g2WeylNumPoly, map_sum, g2WeylSum_def]
  refine Fintype.sum_equiv (mulLeftEquiv 3) _ _ fun σ ↦ ?_
  rw [map_mul, eq_intCast, map_intCast, TauCeti.laurentEval_T, Units.val_zpow_eq_zpow_val]
  have hunit : (g2RootOfUnityUnit k : ℂ) = g2RootOfUnity k := rfl
  rw [hunit]
  change (g2WeylSign σ : ℂ) * (g2RootOfUnity k) ^ (2 * g2WeightForm3 (g2WeylOrbit σ u) w) =
    (g2WeylSign (g2WeylMul 3 σ) : ℂ) *
      Complex.exp (-2 * Real.pi * Complex.I *
        (g2WeightForm (g2WeylOrbit (g2WeylMul 3 σ) u) w : ℂ) / ((k : ℂ) + 4))
  have hs3 : g2WeylSign (g2WeylMul 3 σ) = g2WeylSign σ := by
    rw [g2WeylSign_mul, g2WeylSign_three, one_mul]
  have horb3 : g2WeylOrbit (g2WeylMul 3 σ) u =
      (-(g2WeylOrbit σ u).1, -(g2WeylOrbit σ u).2) := by
    rw [g2WeylOrbit_mul, g2WeylOrbit_three]
  rw [hs3, horb3, g2WeightForm_neg_left, g2WeightForm_eq_div_three, g2RootOfUnity_zpow]
  congr 2
  simp only [Complex.ofReal_neg, Complex.ofReal_div, Complex.ofReal_intCast,
    Complex.ofReal_ofNat, Complex.ofReal_mul, Complex.ofReal_natCast, Complex.ofReal_add,
    Int.cast_mul, Int.cast_ofNat]
  have hk4 : ((k : ℂ) + 4) ≠ 0 := by
    exact_mod_cast (show (0 : ℝ) < (k : ℝ) + 4 by positivity).ne'
  field_simp [hk4]

theorem g2WeylSum_rho_rho_ne_zero (k : ℕ) : g2WeylSum k (1, 1) (1, 1) ≠ 0 := by
  intro h0
  have hne := g2SMatrixKP_zero_zero_ne_zero k
  rw [g2SMatrixKP_eq_mul_weylSum] at hne
  change (-(1 : ℂ) / ((Real.sqrt 3 * ((k : ℝ) + 4)) : ℂ)) *
      g2WeylSum k (1, 1) (1, 1) ≠ 0 at hne
  rw [h0, mul_zero] at hne
  exact hne rfl

/-! ### 2. Fundamental Weight Permutation and Unweighted / Weighted Pieri Identities -/

private def g2FundPermFun (w : Fin 12) (a : Fin 7) : Fin 7 :=
  match w.1, a.1 with
  | 0, _ => a
  | 1, 0 => 1 | 1, 1 => 4 | 1, 2 => 0 | 1, 3 => 3 | 1, 4 => 6 | 1, 5 => 2 | 1, _ => 5
  | 2, 0 => 4 | 2, 1 => 6 | 2, 2 => 1 | 2, 3 => 3 | 2, 4 => 5 | 2, 5 => 0 | 2, _ => 2
  | 3, 0 => 6 | 3, 1 => 5 | 3, 2 => 4 | 3, 3 => 3 | 3, 4 => 2 | 3, 5 => 1 | 3, _ => 0
  | 4, 0 => 5 | 4, 1 => 2 | 4, 2 => 6 | 4, 3 => 3 | 4, 4 => 0 | 4, 5 => 4 | 4, _ => 1
  | 5, 0 => 2 | 5, 1 => 0 | 5, 2 => 5 | 5, 3 => 3 | 5, 4 => 1 | 5, 5 => 6 | 5, _ => 4
  | 6, 0 => 1 | 6, 1 => 0 | 6, 2 => 4 | 6, 3 => 3 | 6, 4 => 2 | 6, 5 => 6 | 6, _ => 5
  | 7, 0 => 0 | 7, 1 => 2 | 7, 2 => 1 | 7, 3 => 3 | 7, 4 => 5 | 7, 5 => 4 | 7, _ => 6
  | 8, 0 => 2 | 8, 1 => 5 | 8, 2 => 0 | 8, 3 => 3 | 8, 4 => 6 | 8, 5 => 1 | 8, _ => 4
  | 9, 0 => 5 | 9, 1 => 6 | 9, 2 => 2 | 9, 3 => 3 | 9, 4 => 4 | 9, 5 => 0 | 9, _ => 1
  | 10, 0 => 6 | 10, 1 => 4 | 10, 2 => 5 | 10, 3 => 3 | 10, 4 => 1 | 10, 5 => 2 | 10, _ => 0
  | _, 0 => 4 | _, 1 => 1 | _, 2 => 6 | _, 3 => 3 | _, 4 => 0 | _, 5 => 5 | _, _ => 2

private def g2FundPermEquiv (w : Fin 12) : Fin 7 ≃ Fin 7 where
  toFun := g2FundPermFun w
  invFun := g2FundPermFun (g2WeylInvFun w)
  left_inv a := by fin_cases w <;> fin_cases a <;> decide
  right_inv a := by fin_cases w <;> fin_cases a <;> decide

private lemma g2FundWt_val (a : Fin 7) :
    g2FundWt a =
      match a.1 with
      | 0 => (1, 0) | 1 => (-1, 1) | 2 => (2, -1) | 3 => (0, 0)
      | 4 => (-2, 1) | 5 => (1, -1) | _ => (-1, 0) := by
  fin_cases a <;> simp only [g2FundWt_def]

private lemma g2WeylOrbit_fundWt (w : Fin 12) (a : Fin 7) :
    g2WeylOrbit w (g2FundWt a) = g2FundWt (g2FundPermEquiv w a) := by
  rw [g2WeylOrbit_eq, g2FundWt_val, g2FundWt_val]
  fin_cases w <;> fin_cases a <;> decide

lemma g2Char1_eq_sum_fundWt {F : Type*} [Field F] (v : Fˣ) (μ : ℤ × ℤ) :
    g2Char1 (v : F) μ =
      ∑ a : Fin 7, (v : F) ^ (2 * g2WeightForm3 (μ + (1, 1)) (g2FundWt a)) := by
  rw [g2Char1_def, Fin.sum_univ_seven]
  have hw0 : g2FundWt 0 = (1, 0) := by rw [g2FundWt_val]; decide
  have hw1 : g2FundWt 1 = (-1, 1) := by rw [g2FundWt_val]; decide
  have hw2 : g2FundWt 2 = (2, -1) := by rw [g2FundWt_val]; decide
  have hw3 : g2FundWt 3 = (0, 0) := by rw [g2FundWt_val]; decide
  have hw4 : g2FundWt 4 = (-2, 1) := by rw [g2FundWt_val]; decide
  have hw5 : g2FundWt 5 = (1, -1) := by rw [g2FundWt_val]; decide
  have hw6 : g2FundWt 6 = (-1, 0) := by rw [g2FundWt_val]; decide
  rw [hw0, hw1, hw2, hw3, hw4, hw5, hw6]
  have h0 : 2 * g2WeightForm3 (μ + (1, 1)) (1, 0) = 4 * (μ.1 + 1) + 6 * (μ.2 + 1) := by
    simp only [g2WeightForm3_eq, Prod.fst_add, Prod.snd_add]; ring
  have h1 : 2 * g2WeightForm3 (μ + (1, 1)) (-1, 1) = 2 * (μ.1 + 1) + 6 * (μ.2 + 1) := by
    simp only [g2WeightForm3_eq, Prod.fst_add, Prod.snd_add]; ring
  have h2 : 2 * g2WeightForm3 (μ + (1, 1)) (2, -1) = 2 * (μ.1 + 1) := by
    simp only [g2WeightForm3_eq, Prod.fst_add, Prod.snd_add]; ring
  have h3 : 2 * g2WeightForm3 (μ + (1, 1)) (0, 0) = 0 := by
    simp only [g2WeightForm3_eq, Prod.fst_add, Prod.snd_add]; ring
  have h4 : 2 * g2WeightForm3 (μ + (1, 1)) (-2, 1) = -(2 * (μ.1 + 1)) := by
    simp only [g2WeightForm3_eq, Prod.fst_add, Prod.snd_add]; ring
  have h5 : 2 * g2WeightForm3 (μ + (1, 1)) (1, -1) = -(2 * (μ.1 + 1) + 6 * (μ.2 + 1)) := by
    simp only [g2WeightForm3_eq, Prod.fst_add, Prod.snd_add]; ring
  have h6 : 2 * g2WeightForm3 (μ + (1, 1)) (-1, 0) = -(4 * (μ.1 + 1) + 6 * (μ.2 + 1)) := by
    simp only [g2WeightForm3_eq, Prod.fst_add, Prod.snd_add]; ring
  rw [h0, h1, h2, h3, h4, h5, h6, zpow_zero]
  ring

lemma sum_fin7_g2WeylNum (u w : ℤ × ℤ) :
    ∑ a : Fin 7, g2WeylNum (u + g2FundWt a) w =
      g2Char1 (g2RatParam : RatFunc ℂ) (w - (1, 1)) * g2WeylNum u w := by
  simp only [g2WeylNum_eq_sum]
  rw [Finset.sum_comm, g2Char1_eq_sum_fundWt g2RatParam (w - (1, 1)), Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [Finset.sum_mul]
  refine Fintype.sum_equiv (g2FundPermEquiv σ) _ _ fun a ↦ ?_
  rw [g2WeylOrbit_add, g2WeylOrbit_fundWt, sub_add_cancel]
  have hadd : 2 * g2WeightForm3 (g2WeylOrbit σ u + g2FundWt (g2FundPermEquiv σ a)) w =
      2 * g2WeightForm3 w (g2FundWt (g2FundPermEquiv σ a)) +
        2 * g2WeightForm3 (g2WeylOrbit σ u) w := by
    simp only [g2WeightForm3_eq, Prod.fst_add, Prod.snd_add]; ring
  rw [hadd, zpow_add₀ g2RatParam.ne_zero]
  ring

lemma g2WeylNum_two_one (w : ℤ × ℤ) :
    g2WeylNum (2, 1) w =
      g2Char1 (g2RatParam : RatFunc ℂ) (w - (1, 1)) * g2WeylNum (1, 1) w := by
  have h := sum_fin7_g2WeylNum (1, 1) w
  rw [Fin.sum_univ_seven] at h
  have h1 : g2WeylNum ((1, 1) + g2FundWt 1) w = 0 :=
    g2WeylNum_eq_zero_of_fst_zero (by simp [g2FundWt_def])
  have h2 : g2WeylNum ((1, 1) + g2FundWt 2) w = 0 :=
    g2WeylNum_eq_zero_of_snd_zero (by simp [g2FundWt_def])
  have h5 : g2WeylNum ((1, 1) + g2FundWt 5) w = 0 :=
    g2WeylNum_eq_zero_of_snd_zero (by simp [g2FundWt_def])
  have h6 : g2WeylNum ((1, 1) + g2FundWt 6) w = 0 :=
    g2WeylNum_eq_zero_of_fst_zero (by simp [g2FundWt_def])
  have h34 : g2WeylNum ((1, 1) + g2FundWt 4) w = -g2WeylNum ((1, 1) + g2FundWt 3) w := by
    have heq : (1, 1) + g2FundWt 4 = g2WeylOrbit 6 ((1, 1) + g2FundWt 3) := by
      simp [g2FundWt_def, g2WeylOrbit_eq]
    rw [heq, g2WeylNum_weylOrbit_left]
    have hs : (g2WeylSign 6 : RatFunc ℂ) = -1 := by
      rw [g2WeylSign_def]; norm_num
    rw [hs]; ring
  have h0 : (1, 1) + g2FundWt 0 = (2, 1) := by simp [g2FundWt_def]
  rw [h0, h1, h2, h5, h6, h34] at h
  linear_combination h

/-- Double-braid weighted Pieri identity over `Fin 7` for `g2WeylNum`. -/
lemma sum_fin7_twist_g2WeylNum (μ : ℤ × ℤ) :
    ∑ a : Fin 7,
      (g2RatParam : RatFunc ℂ) ^ (g2TwistExp (μ + g2FundWt a) - g2TwistExp μ - 12) *
        g2WeylNum (μ + g2FundWt a + (1, 1)) (1, 1) =
      g2Char1 (g2RatParam : RatFunc ℂ) μ * g2WeylNum (μ + (1, 1)) (1, 1) := by
  let u : ℤ × ℤ := μ + (1, 1)
  have hstep : ∑ a : Fin 7,
      (g2RatParam : RatFunc ℂ) ^ (g2TwistExp (μ + g2FundWt a) - g2TwistExp μ - 12) *
        g2WeylNum (u + g2FundWt a) (1, 1) =
      ∑ b : Fin 7,
        (g2RatParam : RatFunc ℂ) ^
          (g2WeightForm3 (g2FundWt b) (g2FundWt b) + 2 * g2WeightForm3 (g2FundWt b) (1, 1) - 12) *
          g2WeylNum u ((1, 1) + g2FundWt b) := by
    have hL : ∀ a : Fin 7,
        (g2RatParam : RatFunc ℂ) ^ (g2TwistExp (μ + g2FundWt a) - g2TwistExp μ - 12) *
          g2WeylNum (u + g2FundWt a) (1, 1) =
        ∑ σ : Fin 12, (g2WeylSign σ : RatFunc ℂ) *
          (g2RatParam : RatFunc ℂ) ^
            (2 * g2WeightForm3 (g2WeylOrbit (g2WeylInvEquiv σ) u)
                ((1, 1) + g2FundWt (g2FundPermEquiv (g2WeylInvEquiv σ) a)) +
              (g2WeightForm3 (g2FundWt (g2FundPermEquiv (g2WeylInvEquiv σ) a))
                (g2FundWt (g2FundPermEquiv (g2WeylInvEquiv σ) a)) +
                2 * g2WeightForm3 (g2FundWt (g2FundPermEquiv (g2WeylInvEquiv σ) a)) (1, 1) -
                  12)) := by
      intro a
      rw [g2WeylNum_symm, g2WeylNum_eq_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun σ _ ↦ ?_
      have he1 : g2TwistExp (μ + g2FundWt a) - g2TwistExp μ - 12 =
          2 * g2WeightForm3 u (g2FundWt a) + g2WeightForm3 (g2FundWt a) (g2FundWt a) - 12 := by
        simp only [u, g2TwistExp_eq_diff, g2WeightForm3_eq, Prod.fst_add, Prod.snd_add]; ring
      rw [he1, mul_left_comm, ← zpow_add₀ g2RatParam.ne_zero]
      congr 2
      have hb : g2FundWt (g2FundPermEquiv (g2WeylInvEquiv σ) a) =
          g2WeylOrbit (g2WeylInvEquiv σ) (g2FundWt a) := (g2WeylOrbit_fundWt _ _).symm
      rw [hb]
      have hff : g2WeightForm3 (g2WeylOrbit (g2WeylInvEquiv σ) (g2FundWt a))
          (g2WeylOrbit (g2WeylInvEquiv σ) (g2FundWt a)) =
          g2WeightForm3 (g2FundWt a) (g2FundWt a) := g2WeightForm3_weylOrbit_both _ _ _
      have hfu : g2WeightForm3 (g2WeylOrbit (g2WeylInvEquiv σ) u)
          (g2WeylOrbit (g2WeylInvEquiv σ) (g2FundWt a)) =
          g2WeightForm3 u (g2FundWt a) := g2WeightForm3_weylOrbit_both _ _ _
      have hσ1 : g2WeightForm3 (g2WeylOrbit σ (1, 1)) (u + g2FundWt a) =
          g2WeightForm3 (g2WeylOrbit (g2WeylInvEquiv σ) u) (1, 1) +
            g2WeightForm3 (g2WeylOrbit (g2WeylInvEquiv σ) (g2FundWt a)) (1, 1) := by
        rw [g2WeightForm3_weylOrbit_adj, g2WeightForm3_symm, g2WeylOrbit_add]
        simp only [g2WeightForm3_eq, Prod.fst_add, Prod.snd_add]; ring
      have had : g2WeightForm3 (g2WeylOrbit (g2WeylInvEquiv σ) u)
          ((1, 1) + g2WeylOrbit (g2WeylInvEquiv σ) (g2FundWt a)) =
          g2WeightForm3 (g2WeylOrbit (g2WeylInvEquiv σ) u) (1, 1) +
            g2WeightForm3 (g2WeylOrbit (g2WeylInvEquiv σ) u)
              (g2WeylOrbit (g2WeylInvEquiv σ) (g2FundWt a)) := by
        simp only [g2WeightForm3_eq, Prod.fst_add, Prod.snd_add]; ring
      rw [hff, had, hfu, hσ1]; ring
    simp_rw [hL]
    rw [Finset.sum_comm]
    have hinner (σ : Fin 12) :
        (∑ a : Fin 7, (g2WeylSign σ : RatFunc ℂ) *
          (g2RatParam : RatFunc ℂ) ^
            (2 * g2WeightForm3 (g2WeylOrbit (g2WeylInvEquiv σ) u)
                ((1, 1) + g2FundWt (g2FundPermEquiv (g2WeylInvEquiv σ) a)) +
              (g2WeightForm3 (g2FundWt (g2FundPermEquiv (g2WeylInvEquiv σ) a))
                  (g2FundWt (g2FundPermEquiv (g2WeylInvEquiv σ) a)) +
                2 * g2WeightForm3 (g2FundWt (g2FundPermEquiv (g2WeylInvEquiv σ) a)) (1, 1) -
                  12))) =
        ∑ b : Fin 7, (g2WeylSign (g2WeylInvEquiv σ) : RatFunc ℂ) *
          (g2RatParam : RatFunc ℂ) ^
            (2 * g2WeightForm3 (g2WeylOrbit (g2WeylInvEquiv σ) u)
                ((1, 1) + g2FundWt b) +
              (g2WeightForm3 (g2FundWt b) (g2FundWt b) +
                2 * g2WeightForm3 (g2FundWt b) (1, 1) - 12)) := by
      refine Fintype.sum_equiv (g2FundPermEquiv (g2WeylInvEquiv σ)) _ _ fun a ↦ ?_
      rw [g2WeylSign_inv_int]
    simp_rw [hinner]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [g2WeylNum_eq_sum, Finset.mul_sum]
    refine Fintype.sum_equiv g2WeylInvEquiv _ _ fun σ ↦ ?_
    rw [zpow_add₀ g2RatParam.ne_zero]; ring
  have hshift : ∀ a : Fin 7, μ + g2FundWt a + (1, 1) = u + g2FundWt a := fun a ↦ by
    simp only [u]; abel
  simp_rw [hshift]
  rw [hstep, Fin.sum_univ_seven]
  have h1 : g2WeylNum u ((1, 1) + g2FundWt 1) = 0 := by
    rw [g2WeylNum_symm]; exact g2WeylNum_eq_zero_of_fst_zero (by simp [g2FundWt_def])
  have h2 : g2WeylNum u ((1, 1) + g2FundWt 2) = 0 := by
    rw [g2WeylNum_symm]; exact g2WeylNum_eq_zero_of_snd_zero (by simp [g2FundWt_def])
  have h5 : g2WeylNum u ((1, 1) + g2FundWt 5) = 0 := by
    rw [g2WeylNum_symm]; exact g2WeylNum_eq_zero_of_snd_zero (by simp [g2FundWt_def])
  have h6 : g2WeylNum u ((1, 1) + g2FundWt 6) = 0 := by
    rw [g2WeylNum_symm]; exact g2WeylNum_eq_zero_of_fst_zero (by simp [g2FundWt_def])
  have h34 : g2WeylNum u ((1, 1) + g2FundWt 4) = -g2WeylNum u ((1, 1) + g2FundWt 3) := by
    have heq : (1, 1) + g2FundWt 4 = g2WeylOrbit 6 ((1, 1) + g2FundWt 3) := by
      simp [g2FundWt_def, g2WeylOrbit_eq]
    rw [heq, g2WeylNum_weylOrbit_right]
    have hs : (g2WeylSign 6 : RatFunc ℂ) = -1 := by rw [g2WeylSign_def]; norm_num
    rw [hs]; ring
  have he0 : g2WeightForm3 (g2FundWt 0) (g2FundWt 0) +
      2 * g2WeightForm3 (g2FundWt 0) (1, 1) - 12 = 0 := by
    simp [g2FundWt_def, g2WeightForm3_eq]
  have he3 : g2WeightForm3 (g2FundWt 3) (g2FundWt 3) +
      2 * g2WeightForm3 (g2FundWt 3) (1, 1) - 12 = -12 := by
    simp [g2FundWt_def, g2WeightForm3_eq]
  have he4 : g2WeightForm3 (g2FundWt 4) (g2FundWt 4) +
      2 * g2WeightForm3 (g2FundWt 4) (1, 1) - 12 = -12 := by
    simp [g2FundWt_def, g2WeightForm3_eq]
  have h0w : (1, 1) + g2FundWt 0 = (2, 1) := by simp [g2FundWt_def]
  rw [h1, h2, h5, h6, h34, he0, he3, he4, h0w, zpow_zero]
  have hu_eq : g2WeylNum u (2, 1) =
      g2Char1 (g2RatParam : RatFunc ℂ) μ * g2WeylNum u (1, 1) := by
    rw [g2WeylNum_symm, g2WeylNum_two_one, g2WeylNum_symm (1, 1) u]
    have hsub : u - (1, 1) = μ := add_sub_cancel_right μ (1, 1)
    rw [hsub]
  linear_combination hu_eq

private lemma sum_pieri_eq_sum_fin7 (μ : ℕ × ℕ) (f : ℤ × ℤ → RatFunc ℂ)
    (h_wall1 : ∀ z : ℤ × ℤ, z.1 + 1 = 0 → f z = 0)
    (h_wall2 : ∀ z : ℤ × ℤ, z.2 + 1 = 0 → f z = 0)
    (h_cancel : μ.1 = 0 → f (-2, (μ.2 : ℤ) + 1) = -f (0, (μ.2 : ℤ))) :
    ∑ ν ∈ g2PieriWeights μ, f ((ν.1 : ℤ), (ν.2 : ℤ)) =
      ∑ a : Fin 7, f (((μ.1 : ℤ), (μ.2 : ℤ)) + g2FundWt a) := by
  rcases μ with ⟨a, b⟩
  have h7 : ∑ i : Fin 7, f (((a : ℤ), (b : ℤ)) + g2FundWt i) =
      f ((a : ℤ) + 1, (b : ℤ)) + f ((a : ℤ) - 1, (b : ℤ) + 1) +
        f ((a : ℤ) + 2, (b : ℤ) - 1) + f ((a : ℤ), (b : ℤ)) +
        f ((a : ℤ) - 2, (b : ℤ) + 1) + f ((a : ℤ) + 1, (b : ℤ) - 1) +
        f ((a : ℤ) - 1, (b : ℤ)) := by
    rw [Fin.sum_univ_seven]
    have hw0 : g2FundWt 0 = (1, 0) := by rw [g2FundWt_val]; decide
    have hw1 : g2FundWt 1 = (-1, 1) := by rw [g2FundWt_val]; decide
    have hw2 : g2FundWt 2 = (2, -1) := by rw [g2FundWt_val]; decide
    have hw3 : g2FundWt 3 = (0, 0) := by rw [g2FundWt_val]; decide
    have hw4 : g2FundWt 4 = (-2, 1) := by rw [g2FundWt_val]; decide
    have hw5 : g2FundWt 5 = (1, -1) := by rw [g2FundWt_val]; decide
    have hw6 : g2FundWt 6 = (-1, 0) := by rw [g2FundWt_val]; decide
    rw [hw0, hw1, hw2, hw3, hw4, hw5, hw6]
    simp only [Prod.mk_add_mk, add_zero, sub_eq_add_neg]
  rw [h7, g2PieriWeights_eq]
  by_cases ha0 : a = 0
  · subst ha0
    have h1 : f (-1, (b : ℤ) + 1) = 0 := h_wall1 _ (by norm_num)
    have h6 : f (-1, (b : ℤ)) = 0 := h_wall1 _ (by norm_num)
    have h34 : f (-2, (b : ℤ) + 1) = -f (0, (b : ℤ)) := h_cancel rfl
    simp only [Nat.cast_zero, zero_add, zero_sub]
    rw [h1, h6, h34]
    by_cases hb0 : b = 0
    · subst hb0
      have h2 : f (2, -1) = 0 := h_wall2 _ (by norm_num)
      have h5 : f (1, -1) = 0 := h_wall2 _ (by norm_num)
      simp only [show ¬ (1 ≤ 0) by decide, show ¬ (2 ≤ 0) by decide, ↓reduceIte,
        Finset.union_empty, Finset.sum_singleton, Nat.cast_zero, Nat.cast_one, zero_sub]
      rw [h2, h5]; ring
    · have hb1 : 1 ≤ b := Nat.one_le_iff_ne_zero.mpr hb0
      have hsets : ({(1, b)} ∪ {(2, b - 1), (1, b - 1)} : Finset (ℕ × ℕ)) =
          {(1, b), (2, b - 1), (1, b - 1)} := by ext x; simp; tauto
      simp only [show ¬ (1 ≤ 0) by decide, show ¬ (2 ≤ 0) by decide, hb1, ↓reduceIte,
        Finset.union_empty]
      change ∑ ν ∈ ({(1, b)} ∪ {(2, b - 1), (1, b - 1)} : Finset (ℕ × ℕ)), _ = _
      rw [hsets, Finset.sum_insert (by simp; omega),
        Finset.sum_insert (by simp), Finset.sum_singleton]
      have hsub : ((b - 1 : ℕ) : ℤ) = (b : ℤ) - 1 := by omega
      simp only [Nat.cast_one, Nat.cast_ofNat, hsub]; ring
  · have ha1 : 1 ≤ a := Nat.one_le_iff_ne_zero.mpr ha0
    by_cases ha2 : 2 ≤ a
    · by_cases hb0 : b = 0
      · subst hb0
        have h2 : f ((a : ℤ) + 2, -1) = 0 := h_wall2 _ (by norm_num)
        have h5 : f ((a : ℤ) + 1, -1) = 0 := h_wall2 _ (by norm_num)
        have hsets : ({(a + 1, 0)} ∪ {(a - 1, 1), (a, 0), (a - 1, 0)} ∪ {(a - 2, 1)} :
            Finset (ℕ × ℕ)) = {(a + 1, 0), (a - 1, 1), (a, 0), (a - 1, 0), (a - 2, 1)} := by
          ext x; simp; tauto
        simp only [ha1, ha2, show ¬ (1 ≤ 0) by decide, ↓reduceIte, Finset.union_empty]
        change ∑ ν ∈ ({(a + 1, 0)} ∪ {(a - 1, 1), (a, 0), (a - 1, 0)} ∪ {(a - 2, 1)} :
            Finset (ℕ × ℕ)), _ = _
        rw [hsets,
          Finset.sum_insert (by simp; omega),
          Finset.sum_insert (by simp; omega),
          Finset.sum_insert (by simp; omega),
          Finset.sum_insert (by simp),
          Finset.sum_singleton]
        have hs1 : ((a - 1 : ℕ) : ℤ) = (a : ℤ) - 1 := by omega
        have hs2 : ((a - 2 : ℕ) : ℤ) = (a : ℤ) - 2 := by omega
        simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, zero_add, zero_sub, hs1, hs2]
        rw [h2, h5]; ring
      · have hb1 : 1 ≤ b := Nat.one_le_iff_ne_zero.mpr hb0
        have hsets : ({(a + 1, b)} ∪ {(a - 1, b + 1), (a, b), (a - 1, b)} ∪
            {(a - 2, b + 1)} ∪ {(a + 2, b - 1), (a + 1, b - 1)} : Finset (ℕ × ℕ)) =
            {(a + 1, b), (a - 1, b + 1), (a, b), (a - 1, b),
              (a - 2, b + 1), (a + 2, b - 1), (a + 1, b - 1)} := by
          ext x; simp; tauto
        simp only [ha1, ha2, hb1, ↓reduceIte]
        change ∑ ν ∈ ({(a + 1, b)} ∪ {(a - 1, b + 1), (a, b), (a - 1, b)} ∪
            {(a - 2, b + 1)} ∪ {(a + 2, b - 1), (a + 1, b - 1)} : Finset (ℕ × ℕ)), _ = _
        rw [hsets,
          Finset.sum_insert (by simp; omega),
          Finset.sum_insert (by simp; omega),
          Finset.sum_insert (by simp; omega),
          Finset.sum_insert (by simp; omega),
          Finset.sum_insert (by simp; omega),
          Finset.sum_insert (by simp),
          Finset.sum_singleton]
        have hs1 : ((a - 1 : ℕ) : ℤ) = (a : ℤ) - 1 := by omega
        have hs2 : ((a - 2 : ℕ) : ℤ) = (a : ℤ) - 2 := by omega
        have hsb : ((b - 1 : ℕ) : ℤ) = (b : ℤ) - 1 := by omega
        simp only [Nat.cast_add, Nat.cast_one, Nat.cast_ofNat, hs1, hs2, hsb]
        ring
    · have ha_eq : a = 1 := by omega
      subst ha_eq
      have h4 : f (-1, (b : ℤ) + 1) = 0 := h_wall1 _ (by norm_num)
      have h4' : f ((1 : ℤ) - 2, (b : ℤ) + 1) = 0 := by
        simpa [show (1 : ℤ) - 2 = -1 by norm_num] using h4
      by_cases hb0 : b = 0
      · subst hb0
        have h2 : f (3, -1) = 0 := h_wall2 _ (by norm_num)
        have h5 : f (2, -1) = 0 := h_wall2 _ (by norm_num)
        have hsets : ({(2, 0)} ∪ {(0, 1), (1, 0), (0, 0)} : Finset (ℕ × ℕ)) =
            {(2, 0), (0, 1), (1, 0), (0, 0)} := by ext x; simp; tauto
        simp only [le_refl, ↓reduceIte, show ¬ (2 ≤ 1) by decide,
          show ¬ (1 ≤ 0) by decide, Finset.union_empty]
        change ∑ ν ∈ ({(2, 0)} ∪ {(0, 1), (1, 0), (0, 0)} : Finset (ℕ × ℕ)), _ = _
        rw [hsets, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
          Finset.sum_insert (by decide), Finset.sum_singleton]
        simp only [Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_add, zero_sub, sub_self]
        rw [show (1 : ℤ) + 1 = 2 by norm_num, show (1 : ℤ) + 2 = 3 by norm_num,
          show (1 : ℤ) - 2 = -1 by norm_num, h2, h5,
          show f (-1, 1) = 0 from h_wall1 _ (by norm_num)]
        ring
      · have hb1 : 1 ≤ b := Nat.one_le_iff_ne_zero.mpr hb0
        have hsets : ({(2, b)} ∪ {(0, b + 1), (1, b), (0, b)} ∪
            {(3, b - 1), (2, b - 1)} : Finset (ℕ × ℕ)) =
            {(2, b), (0, b + 1), (1, b), (0, b), (3, b - 1), (2, b - 1)} := by
          ext x; simp; tauto
        simp only [le_refl, hb1, ↓reduceIte, show ¬ (2 ≤ 1) by decide, Finset.union_empty]
        change ∑ ν ∈ ({(2, b)} ∪ {(0, b + 1), (1, b), (0, b)} ∪
            {(3, b - 1), (2, b - 1)} : Finset (ℕ × ℕ)), _ = _
        rw [hsets,
          Finset.sum_insert (by simp; omega),
          Finset.sum_insert (by simp),
          Finset.sum_insert (by simp),
          Finset.sum_insert (by simp),
          Finset.sum_insert (by simp),
          Finset.sum_singleton]
        have hsb : ((b - 1 : ℕ) : ℤ) = (b : ℤ) - 1 := by omega
        simp only [Nat.cast_add, Nat.cast_one, Nat.cast_ofNat, Nat.cast_zero, sub_self, hsb]
        rw [show (1 : ℤ) + 1 = 2 by norm_num, show (1 : ℤ) + 2 = 3 by norm_num, h4']
        ring

lemma sum_pieri_g2WeylNum (μ : ℕ × ℕ) :
    ∑ ν ∈ g2PieriWeights μ, g2WeylNum ((ν.1 : ℤ) + 1, (ν.2 : ℤ) + 1) (1, 1) =
      g2Char1 (g2RatParam : RatFunc ℂ) (0, 0) *
        g2WeylNum ((μ.1 : ℤ) + 1, (μ.2 : ℤ) + 1) (1, 1) := by
  have hf := sum_pieri_eq_sum_fin7 μ (fun z ↦ g2WeylNum (z + (1, 1)) (1, 1))
    (fun z hz ↦ g2WeylNum_eq_zero_of_fst_zero hz)
    (fun z hz ↦ g2WeylNum_eq_zero_of_snd_zero hz)
    (fun _ ↦ by
      have heq : (-2, (μ.2 : ℤ) + 1) + (1, 1) =
          g2WeylOrbit 6 ((0, (μ.2 : ℤ)) + (1, 1)) := by
        refine Prod.ext ?_ ?_ <;> simp [g2WeylOrbit_eq]; ring
      rw [heq, g2WeylNum_weylOrbit_left]
      have hs : (g2WeylSign 6 : RatFunc ℂ) = -1 := by rw [g2WeylSign_def]; norm_num
      rw [hs]; ring)
  have hcongr : ∑ ν ∈ g2PieriWeights μ, g2WeylNum ((ν.1 : ℤ) + 1, (ν.2 : ℤ) + 1) (1, 1) =
      ∑ ν ∈ g2PieriWeights μ, g2WeylNum (((ν.1 : ℤ), (ν.2 : ℤ)) + (1, 1)) (1, 1) :=
    Finset.sum_congr rfl fun _ _ ↦ rfl
  rw [hcongr, hf]
  have hsh : ∀ a : Fin 7, ((μ.1 : ℤ), (μ.2 : ℤ)) + g2FundWt a + (1, 1) =
      ((μ.1 : ℤ) + 1, (μ.2 : ℤ) + 1) + g2FundWt a := fun a ↦ by
    refine Prod.ext ?_ ?_ <;> simp <;> ring
  simp_rw [hsh]
  have hfin := sum_fin7_g2WeylNum ((μ.1 : ℤ) + 1, (μ.2 : ℤ) + 1) (1, 1)
  rwa [show ((1, 1) : ℤ × ℤ) - (1, 1) = (0, 0) from rfl] at hfin

lemma sum_pieri_twist_g2WeylNum (μ : ℕ × ℕ) :
    ∑ ν ∈ g2PieriWeights μ,
      (g2RatParam : RatFunc ℂ) ^
        (g2TwistExp ((ν.1 : ℤ), (ν.2 : ℤ)) - g2TwistExp ((μ.1 : ℤ), (μ.2 : ℤ)) - 12) *
        g2WeylNum ((ν.1 : ℤ) + 1, (ν.2 : ℤ) + 1) (1, 1) =
      g2Char1 (g2RatParam : RatFunc ℂ) ((μ.1 : ℤ), (μ.2 : ℤ)) *
        g2WeylNum ((μ.1 : ℤ) + 1, (μ.2 : ℤ) + 1) (1, 1) := by
  let f : ℤ × ℤ → RatFunc ℂ := fun z ↦
    (g2RatParam : RatFunc ℂ) ^ (g2TwistExp z - g2TwistExp ((μ.1 : ℤ), (μ.2 : ℤ)) - 12) *
      g2WeylNum (z + (1, 1)) (1, 1)
  have hf := sum_pieri_eq_sum_fin7 μ f
    (fun z hz ↦ by dsimp only [f]; rw [g2WeylNum_eq_zero_of_fst_zero hz, mul_zero])
    (fun z hz ↦ by dsimp only [f]; rw [g2WeylNum_eq_zero_of_snd_zero hz, mul_zero])
    (fun _ ↦ by
      dsimp only [f]
      have hth : g2TwistExp (-2, (μ.2 : ℤ) + 1) = g2TwistExp (0, (μ.2 : ℤ)) := by
        simp only [g2TwistExp, g2WeightForm3_eq, Prod.fst_add, Prod.snd_add]; ring
      have heq : (-2, (μ.2 : ℤ) + 1) + (1, 1) =
          g2WeylOrbit 6 ((0, (μ.2 : ℤ)) + (1, 1)) := by
        refine Prod.ext ?_ ?_ <;> simp [g2WeylOrbit_eq]; ring
      rw [hth, heq, g2WeylNum_weylOrbit_left]
      have hs : (g2WeylSign 6 : RatFunc ℂ) = -1 := by rw [g2WeylSign_def]; norm_num
      rw [hs]; ring)
  have hcongr : ∑ ν ∈ g2PieriWeights μ,
      (g2RatParam : RatFunc ℂ) ^
        (g2TwistExp ((ν.1 : ℤ), (ν.2 : ℤ)) - g2TwistExp ((μ.1 : ℤ), (μ.2 : ℤ)) - 12) *
        g2WeylNum ((ν.1 : ℤ) + 1, (ν.2 : ℤ) + 1) (1, 1) =
      ∑ ν ∈ g2PieriWeights μ, f ((ν.1 : ℤ), (ν.2 : ℤ)) :=
    Finset.sum_congr rfl fun _ _ ↦ rfl
  rw [hcongr, hf]
  exact sum_fin7_twist_g2WeylNum ((μ.1 : ℤ), (μ.2 : ℤ))

/-! ### 3. Weyl Chamber Orbit Regularity and Uniqueness -/

lemma g2WeylOrbit_dominant (u : ℤ × ℤ) :
    ∃ w : Fin 12, 0 ≤ (g2WeylOrbit w u).1 ∧ 0 ≤ (g2WeylOrbit w u).2 := by
  obtain ⟨w, _, hmax⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin 12))
    (fun w ↦ g2Height (g2WeylOrbit w u)) Finset.univ_nonempty
  refine ⟨w, ?_, ?_⟩
  · have h6 : g2Height (g2WeylOrbit (g2WeylMul 6 w) u) ≤ g2Height (g2WeylOrbit w u) :=
      hmax (g2WeylMul 6 w) (Finset.mem_univ _)
    rw [g2WeylOrbit_mul, g2WeylOrbit_six, g2SimpleRefl_zero, g2Height_eq, g2Height_eq] at h6
    omega
  · have h7 : g2Height (g2WeylOrbit (g2WeylMul 7 w) u) ≤ g2Height (g2WeylOrbit w u) :=
      hmax (g2WeylMul 7 w) (Finset.mem_univ _)
    rw [g2WeylOrbit_mul, g2WeylOrbit_seven, g2SimpleRefl_one, g2Height_eq, g2Height_eq] at h7
    omega

lemma g2WeylOrbit_strictDom_unique {u₁ u₂ : ℤ × ℤ}
    (h1a : 0 < u₁.1) (h1b : 0 < u₁.2) (h2a : 0 < u₂.1) (h2b : 0 < u₂.2)
    {w : Fin 12} (hw : g2WeylOrbit w u₁ = u₂) :
    w = 0 ∧ u₁ = u₂ := by
  have hw0 : w = 0 := by
    by_contra hne
    have hinv_ne : g2WeylInvEquiv w ≠ 0 := by
      intro h0
      have h1 := g2WeylInvEquiv_invol w
      rw [h0, g2WeylInvEquiv_zero] at h1
      exact hne h1.symm
    have hlt1 : g2WeightForm3 u₂ u₂ < g2WeightForm3 u₁ u₂ :=
      calc g2WeightForm3 u₂ u₂
          = g2WeightForm3 (g2WeylOrbit w u₁) u₂ := by rw [hw]
        _ < g2WeightForm3 u₁ u₂ := g2WeightForm3_weylOrbit_lt h1a h1b h2a h2b hne
    have hlt2 : g2WeightForm3 u₁ u₁ < g2WeightForm3 u₁ u₂ := by
      have hinv : g2WeylOrbit (g2WeylInvEquiv w) u₂ = u₁ := by
        rw [← hw, g2WeylOrbit_inv_self]
      calc g2WeightForm3 u₁ u₁
          = g2WeightForm3 (g2WeylOrbit (g2WeylInvEquiv w) u₂) u₁ := by rw [hinv]
        _ < g2WeightForm3 u₂ u₁ := g2WeightForm3_weylOrbit_lt h2a h2b h1a h1b hinv_ne
        _ = g2WeightForm3 u₁ u₂ := g2WeightForm3_symm u₂ u₁
    have hcs := two_mul_g2WeightForm3_le u₁ u₂
    omega
  subst hw0
  exact ⟨rfl, hw⟩

lemma g2WeylOrbit_strictDom_inj {σ₁ σ₂ : Fin 12} {μ₁ μ₂ : ℕ × ℕ}
    (h : g2WeylOrbit σ₁ ((μ₁.1 : ℤ) + 1, (μ₁.2 : ℤ) + 1) =
      g2WeylOrbit σ₂ ((μ₂.1 : ℤ) + 1, (μ₂.2 : ℤ) + 1)) :
    σ₁ = σ₂ ∧ μ₁ = μ₂ := by
  have h1 : g2WeylOrbit (g2WeylMul (g2WeylInvEquiv σ₂) σ₁)
      ((μ₁.1 : ℤ) + 1, (μ₁.2 : ℤ) + 1) = ((μ₂.1 : ℤ) + 1, (μ₂.2 : ℤ) + 1) := by
    rw [g2WeylOrbit_mul, h, g2WeylOrbit_inv_self]
  obtain ⟨hm0, hu⟩ := g2WeylOrbit_strictDom_unique
    (by positivity) (by positivity) (by positivity) (by positivity) h1
  have hσ : σ₁ = σ₂ := by
    apply g2WeylOrbit_inj_rho
    have h0 := congrArg (fun w ↦ g2WeylOrbit w (1, 1)) hm0
    rw [g2WeylOrbit_mul, g2WeylOrbit_zero] at h0
    have h2 := congrArg (g2WeylOrbit σ₂) h0
    rw [g2WeylOrbit_self_inv] at h2
    exact h2
  have hμ : μ₁ = μ₂ := by
    have ha := congrArg _root_.Prod.fst hu
    have hb := congrArg _root_.Prod.snd hu
    exact _root_.Prod.ext (by omega) (by omega)
  exact ⟨hσ, hμ⟩

end WeylNum

end G2Quantum

end CategoryTheory
