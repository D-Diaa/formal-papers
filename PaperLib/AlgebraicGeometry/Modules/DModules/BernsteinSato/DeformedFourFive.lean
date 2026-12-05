module

public import PaperLib.AlgebraicGeometry.DModules.BernsteinSato.Smooth

import PaperLib.AlgebraicGeometry.Modules.DModules.BernsteinSato.BivariateOperator
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Rat.Cast.CharZero
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Yano's Bernstein–Sato Polynomial for the Deformed `(4, 5)` Curve

This module proves unconditionally under standard Lean axioms Yano's formula (1978, Section 18) for
the Bernstein–Sato polynomial of the semi-quasihomogeneous plane curve singularity
`g(x, y) = x^5 + x^3 y^2 + y^4` over any characteristic-zero field `K`:
`b_g(s) = ∏ β ∈ deformedFourFiveExponents, (s + β)`.

The proof combines:
1. **Upper bound**: a 10-step first-order logarithmic-derivation descent from the Tjurina ideal
   `(g, g_x, g_y)` to the maximal ideal `(x, y)` using `InBS.of_log_step`, followed by an explicit
   order-2 divergence witness via `second_order_divergence_pow` clearing the final factor
   `(s + 9/20)(s + 11/20)`.
2. **Lower bound**: normal-ordered monomial differential operator expansion of any functional
   equation `P(m)(g^{m+1}) = b(m) g^m`, trinomial coefficient extraction at `c₀ ∈ {0, 1}`,
   factorial denominator clearing via `shiftedFactorialPoly`, two-variable polynomial vanishing via
   `mvPolynomial_fin2_eq_zero_of_eval_ge`, and evaluation at 13 rational points killing all
   falling-factorial factors on the right-hand side.

## Main definitions

- `PaperLib.DifferentialOperator.deformedFourFiveExponents`: the 13 negated roots of `b_g(s)`.

## Main results

- `PaperLib.DifferentialOperator.deformedFourFiveExponents_def`: definitional unfolding lemma.
- `PaperLib.DifferentialOperator.bernsteinSatoPolynomial_deformed_four_five`: unconditional proof of
  Yano's deformed `(4, 5)` Bernstein–Sato polynomial formula under standard Lean axioms.

## References

- T. Yano, *On the theory of $b$-functions*, Publ. Res. Inst. Math. Sci. **14** (1978), no. 1,
  111–202, DOI: 10.2977/prims/1195189282, Section 18.
-/

public section

open scoped Polynomial
open DifferentialOperator

namespace PaperLib.DifferentialOperator

universe u

/-- The 13 negated roots of the Bernstein–Sato polynomial of `x^5 + x^3 y^2 + y^4`. -/
@[expose]
def deformedFourFiveExponents : List ℚ :=
  [9 / 20, 11 / 20, 13 / 20, 7 / 10, 17 / 20, 9 / 10, 19 / 20, 1, 21 / 20, 11 / 10, 23 / 20,
    13 / 10, 27 / 20]

/-- Definitional unfolding of `DifferentialOperator.deformedFourFiveExponents`. -/
theorem deformedFourFiveExponents_def :
    deformedFourFiveExponents =
      [9 / 20, 11 / 20, 13 / 20, 7 / 10, 17 / 20, 9 / 10, 19 / 20, 1, 21 / 20, 11 / 10, 23 / 20,
        13 / 10, 27 / 20] := by
  rfl

/-! ### 1. Polynomial definitions, partial derivatives, and logarithmic syzygies -/

section BasicPolys

private noncomputable abbrev defG (K : Type*) [CommRing K] : MvPolynomial (Fin 2) K :=
  MvPolynomial.X 0 ^ 5 + MvPolynomial.X 0 ^ 3 * MvPolynomial.X 1 ^ 2 + MvPolynomial.X 1 ^ 4

private noncomputable abbrev defGx (K : Type*) [CommRing K] : MvPolynomial (Fin 2) K :=
  5 * MvPolynomial.X 0 ^ 4 + 3 * MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 ^ 2

private noncomputable abbrev defGy (K : Type*) [CommRing K] : MvPolynomial (Fin 2) K :=
  2 * MvPolynomial.X 0 ^ 3 * MvPolynomial.X 1 + 4 * MvPolynomial.X 1 ^ 3

private noncomputable abbrev logA1 (K : Type*) [CommRing K] : MvPolynomial (Fin 2) K :=
  -6 * MvPolynomial.X 0 ^ 3 + 20 * MvPolynomial.X 0 ^ 2 - 2 * MvPolynomial.X 1 ^ 2

private noncomputable abbrev logB1 (K : Type*) [CommRing K] : MvPolynomial (Fin 2) K :=
  -6 * MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 + 25 * MvPolynomial.X 0 * MvPolynomial.X 1

private noncomputable abbrev logH1 (K : Type*) [CommRing K] : MvPolynomial (Fin 2) K :=
  100 * MvPolynomial.X 0 - 30 * MvPolynomial.X 0 ^ 2

private noncomputable abbrev logA2 (K : Type*) [CommRing K] : MvPolynomial (Fin 2) K :=
  -2 * MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 + 8 * MvPolynomial.X 0 * MvPolynomial.X 1

private noncomputable abbrev logB2 (K : Type*) [CommRing K] : MvPolynomial (Fin 2) K :=
  -MvPolynomial.X 0 ^ 3 - 3 * MvPolynomial.X 0 * MvPolynomial.X 1 ^ 2 + 10 * MvPolynomial.X 1 ^ 2

private noncomputable abbrev logH2 (K : Type*) [CommRing K] : MvPolynomial (Fin 2) K :=
  40 * MvPolynomial.X 1 - 12 * MvPolynomial.X 0 * MvPolynomial.X 1

variable {K : Type*} [CommRing K]

private lemma pderiv0_X0 :
    MvPolynomial.pderiv 0 (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) K) = 1 :=
  MvPolynomial.pderiv_X_self 0

private lemma pderiv0_X1 :
    MvPolynomial.pderiv 0 (MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) K) = 0 :=
  MvPolynomial.pderiv_X_of_ne (by decide)

private lemma pderiv1_X0 :
    MvPolynomial.pderiv 1 (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) K) = 0 :=
  MvPolynomial.pderiv_X_of_ne (by decide)

private lemma pderiv1_X1 :
    MvPolynomial.pderiv 1 (MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) K) = 1 :=
  MvPolynomial.pderiv_X_self 1

private lemma pderiv_ofNat (i : Fin 2) (n : ℕ) [n.AtLeastTwo] :
    MvPolynomial.pderiv i (no_index (OfNat.ofNat n) : MvPolynomial (Fin 2) K) = 0 := by
  rw [← map_ofNat (MvPolynomial.C (R := K)), MvPolynomial.pderiv_C]

private lemma pderiv_natCast (i : Fin 2) (n : ℕ) :
    MvPolynomial.pderiv i ((n : ℕ) : MvPolynomial (Fin 2) K) = 0 := by
  rw [← map_natCast (MvPolynomial.C (R := K)), MvPolynomial.pderiv_C]

private lemma pderiv_one (i : Fin 2) :
    MvPolynomial.pderiv i (1 : MvPolynomial (Fin 2) K) = 0 :=
  Derivation.map_one_eq_zero _

private lemma pderiv0_defG : MvPolynomial.pderiv 0 (defG K) = defGx K := by
  simp only [defG, defGx, map_add, Derivation.leibniz, Derivation.leibniz_pow,
    pderiv0_X0, pderiv0_X1, smul_eq_mul, nsmul_eq_mul]; ring

private lemma pderiv1_defG : MvPolynomial.pderiv 1 (defG K) = defGy K := by
  simp only [defG, defGy, map_add, Derivation.leibniz, Derivation.leibniz_pow,
    pderiv1_X0, pderiv1_X1, smul_eq_mul, nsmul_eq_mul]; ring

private lemma log1_syzygy : logA1 K * defGx K + logB1 K * defGy K = logH1 K * defG K := by ring

private lemma log2_syzygy : logA2 K * defGx K + logB2 K * defGy K = logH2 K * defG K := by ring

private lemma div_log1 (u : MvPolynomial (Fin 2) K) :
    MvPolynomial.pderiv 0 (logA1 K * u) + MvPolynomial.pderiv 1 (logB1 K * u) =
      (-24 * MvPolynomial.X 0 ^ 2 + 65 * MvPolynomial.X 0) * u +
        logA1 K * MvPolynomial.pderiv 0 u + logB1 K * MvPolynomial.pderiv 1 u := by
  rw [Derivation.leibniz, Derivation.leibniz]
  simp only [logA1, logB1, map_add, map_sub, map_neg, Derivation.leibniz, Derivation.leibniz_pow,
    pderiv0_X0, pderiv0_X1, pderiv1_X0, pderiv1_X1, pderiv_ofNat, smul_eq_mul, nsmul_eq_mul]; ring

private lemma div_log2 (u : MvPolynomial (Fin 2) K) :
    MvPolynomial.pderiv 0 (logA2 K * u) + MvPolynomial.pderiv 1 (logB2 K * u) =
      (-10 * MvPolynomial.X 0 * MvPolynomial.X 1 + 28 * MvPolynomial.X 1) * u +
        logA2 K * MvPolynomial.pderiv 0 u + logB2 K * MvPolynomial.pderiv 1 u := by
  rw [Derivation.leibniz, Derivation.leibniz]
  simp only [logA2, logB2, map_add, map_sub, map_neg, Derivation.leibniz, Derivation.leibniz_pow,
    pderiv0_X0, pderiv0_X1, pderiv1_X0, pderiv1_X1, pderiv_ofNat, smul_eq_mul, nsmul_eq_mul]; ring

private lemma inBS_tjurina_comb {p q r u : MvPolynomial (Fin 2) K}
    (h : u = p * defG K + q * defGx K + r * defGy K) :
    InBS K (defG K) (Polynomial.X + 1) u := by
  rw [h, ← pderiv0_defG, ← pderiv1_defG]
  exact ((((inBS_self (defG K)).of_dvd (one_dvd _)).mul_left p).add
    ((inBS_pderiv (defG K) 0).mul_left q)).add ((inBS_pderiv (defG K) 1).mul_left r)

private lemma coeff_finset_sum {ι : Type*} (s : Finset ι) (f : ι → MvPolynomial (Fin 2) K)
    (d : Fin 2 →₀ ℕ) : (∑ i ∈ s, f i).coeff d = ∑ i ∈ s, (f i).coeff d := by
  have := map_sum (MvPolynomial.lcoeff K d) f s
  simpa only [MvPolynomial.lcoeff_apply] using this

private lemma defG_pow_eq_sum (m : ℕ) :
    defG K ^ m = ∑ c ∈ Finset.range (m + 1), ∑ a ∈ Finset.range (m - c + 1),
      ((m.choose c * (m - c).choose a : ℕ) : K) •
        (MvPolynomial.X 0 ^ (5 * a + 3 * c) * MvPolynomial.X 1 ^ (4 * (m - c - a) + 2 * c)) := by
  have hsplit : defG K = MvPolynomial.X 0 ^ 3 * MvPolynomial.X 1 ^ 2 +
      (MvPolynomial.X 0 ^ 5 + MvPolynomial.X 1 ^ 4) := by simp only [defG]; ring
  rw [hsplit, add_pow]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [add_pow, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  simp only [Algebra.smul_def, MvPolynomial.algebraMap_eq, Nat.cast_mul, map_mul, map_natCast,
    mul_pow, ← pow_mul, pow_add]; ring

private lemma coeff_defG_pow (a b c₀ : ℕ) :
    (defG K ^ (a + b + c₀)).coeff
        (Finsupp.single 0 (5 * a + 3 * c₀) + Finsupp.single 1 (4 * b + 2 * c₀)) =
      (((a + b + c₀).choose c₀ * (a + b).choose a : ℕ) : K) := by
  rw [defG_pow_eq_sum, coeff_finset_sum, Finset.sum_eq_single c₀]
  · rw [coeff_finset_sum, Finset.sum_eq_single a]
    · have h1 : a + b + c₀ - c₀ = a + b := by omega
      have h2 : a + b - a = b := by omega
      rw [h1, h2, X_pow_mul_X_pow_eq_monomial, AddMonoidAlgebra.coeff_smul,
        Finsupp.smul_apply, MvPolynomial.coeff_monomial]; simp
    · intro a' _ hne
      rw [X_pow_mul_X_pow_eq_monomial, AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply,
        MvPolynomial.coeff_monomial]
      have hne_d : Finsupp.single (0 : Fin 2) (5 * a' + 3 * c₀) +
          Finsupp.single 1 (4 * (a + b + c₀ - c₀ - a') + 2 * c₀) ≠
          Finsupp.single 0 (5 * a + 3 * c₀) + Finsupp.single 1 (4 * b + 2 * c₀) := fun h ↦ by
        have h0 := congrArg (fun f : Fin 2 →₀ ℕ ↦ f 0) h
        simp only [Finsupp.add_apply, Finsupp.single_eq_same,
          Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1)] at h0; omega
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne_d), smul_zero]
    · intro ha; exact absurd (Finset.mem_range.mpr (by omega)) ha
  · intro c hc hne
    rw [coeff_finset_sum]
    refine Finset.sum_eq_zero fun a' ha' ↦ ?_
    rw [X_pow_mul_X_pow_eq_monomial, AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply,
      MvPolynomial.coeff_monomial]
    have hcm : c ≤ a + b + c₀ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hc)
    have ham : a' ≤ a + b + c₀ - c := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha')
    have hne_d : Finsupp.single (0 : Fin 2) (5 * a' + 3 * c) +
        Finsupp.single 1 (4 * (a + b + c₀ - c - a') + 2 * c) ≠
        Finsupp.single 0 (5 * a + 3 * c₀) + Finsupp.single 1 (4 * b + 2 * c₀) := fun h ↦ by
      have h0 := congrArg (fun f : Fin 2 →₀ ℕ ↦ f 0) h
      have h1 := congrArg (fun f : Fin 2 →₀ ℕ ↦ f 1) h
      simp only [Finsupp.add_apply, Finsupp.single_eq_same,
        Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1),
        Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0)] at h0 h1; omega
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne_d), smul_zero]
  · intro hc₀; exact absurd (Finset.mem_range.mpr (by omega)) hc₀

private lemma eval_aeval_poly (p : K[X]) (L : MvPolynomial (Fin 2) K) (v : Fin 2 → K) :
    MvPolynomial.eval v (Polynomial.aeval L p) = p.eval (MvPolynomial.eval v L) := by
  induction p using Polynomial.induction_on' with
  | add p₁ p₂ ih₁ ih₂ => simp [map_add, ih₁, ih₂]
  | monomial n c => simp

end BasicPolys

/-! ### 2. Upper bound via 10 logarithmic steps and order-2 divergence -/

section UpperBound

private def chainExps : List ℚ :=
  [27 / 20, 13 / 10, 23 / 20, 11 / 10, 21 / 20, 19 / 20, 9 / 10, 17 / 20, 7 / 10, 13 / 20]

private noncomputable def bLayer (K : Type*) [Field K] : ℕ → K[X]
  | 0 => Polynomial.X + 1
  | n + 1 => (Polynomial.X + Polynomial.C ((chainExps.getD n 0 : ℚ) : K)) * bLayer K n

private lemma bLayer_dvd_bLayer {K : Type*} [Field K] {i j : ℕ} (h : i ≤ j) :
    bLayer K i ∣ bLayer K j := by
  induction j with
  | zero => obtain rfl := Nat.le_zero.mp h; exact dvd_rfl
  | succ j ih =>
    rcases eq_or_lt_of_le h with rfl | hlt
    · exact dvd_rfl
    · exact (ih (Nat.lt_succ_iff.mp hlt)).trans (dvd_mul_left _ _)

private lemma inBS_lift {K : Type*} [Field K] {i j : ℕ} {u : MvPolynomial (Fin 2) K}
    (hu : InBS K (defG K) (bLayer K i) u) (h : i ≤ j) : InBS K (defG K) (bLayer K j) u :=
  hu.of_dvd (bLayer_dvd_bLayer h)

private lemma inBS_tjurina_lift {K : Type*} [Field K] (j : ℕ) {p q r u : MvPolynomial (Fin 2) K}
    (h : u = p * defG K + q * defGx K + r * defGy K) : InBS K (defG K) (bLayer K j) u :=
  inBS_lift (i := 0) (inBS_tjurina_comb h) (Nat.zero_le j)

variable {K : Type u} [Field K] [CharZero K]

private lemma inBS_of_nat_mul {B : K[X]} {u v : MvPolynomial (Fin 2) K} (n : ℕ) (hn : n ≠ 0)
    (hv : InBS K (defG K) B v) (heq : (n : MvPolynomial (Fin 2) K) * u = v) :
    InBS K (defG K) B u := by
  have hinv : ((n : K)⁻¹) • v = u := by
    rw [← heq, Algebra.smul_def, MvPolynomial.algebraMap_eq, ← mul_assoc,
      ← map_natCast MvPolynomial.C, ← map_mul,
      inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hn), map_one, one_mul]
  rw [← hinv]; exact hv.smul _

private lemma of_log_step_layer {a b h u v r₀ r₁ : MvPolynomial (Fin 2) K}
    {n c k : ℕ} {β : ℚ} (hβ : chainExps.getD n 0 = β)
    (hc : c ≠ 0) (hk : (c : K) * (β : K) = (k : K))
    (hlog : a * defGx K + b * defGy K = h * defG K)
    (hau : InBS K (defG K) (bLayer K n) (a * u)) (hbu : InBS K (defG K) (bLayer K n) (b * u))
    (hr₀ : InBS K (defG K) (bLayer K n) r₀) (hr₁ : InBS K (defG K) (bLayer K n) r₁)
    (hdiv : MvPolynomial.pderiv 0 (a * u) + MvPolynomial.pderiv 1 (b * u) =
      (k : MvPolynomial (Fin 2) K) * v + r₀)
    (hhu : h * u = (c : MvPolynomial (Fin 2) K) * v + r₁) :
    InBS K (defG K) (bLayer K (n + 1)) v := by
  rw [bLayer, hβ]
  refine InBS.of_log_step (h := h) (c := (c : K)) (β := (β : K)) (Nat.cast_ne_zero.mpr hc) ?_
    hau hbu hr₀ hr₁ ?_ ?_
  · rw [pderiv0_defG, pderiv1_defG]; exact hlog
  · rw [smul_smul, hk, Algebra.smul_def, MvPolynomial.algebraMap_eq, map_natCast]; exact hdiv
  · rw [Algebra.smul_def, MvPolynomial.algebraMap_eq, map_natCast]; exact hhu

private lemma inBS_chain_1_5 :
    let x : MvPolynomial (Fin 2) K := MvPolynomial.X 0
    let y : MvPolynomial (Fin 2) K := MvPolynomial.X 1
    InBS K (defG K) (bLayer K 1) (x ^ 2 * y ^ 2) ∧ InBS K (defG K) (bLayer K 2) (x ^ 3 * y) ∧
    InBS K (defG K) (bLayer K 3) (x * y ^ 2) ∧ InBS K (defG K) (bLayer K 4) (x ^ 2 * y) ∧
    InBS K (defG K) (bLayer K 5) (x ^ 3) := by
  set x : MvPolynomial (Fin 2) K := MvPolynomial.X 0
  set y : MvPolynomial (Fin 2) K := MvPolynomial.X 1
  have h1 : InBS K (defG K) (bLayer K 1) (x ^ 2 * y ^ 2) := by
    refine of_log_step_layer (u := x * y ^ 2) (c := 100) (k := 135) (β := 27 / 20)
      (by rfl) (by norm_num) (by push_cast; ring) log1_syzygy
      (inBS_tjurina_lift 0 (p := 50 * x - 200) (q := -10 * x ^ 2 + 40 * x)
        (r := -13 * x * y + 50 * y) (by ring))
      (inBS_of_nat_mul 4 (by norm_num) (inBS_tjurina_lift 0 (p := -60 * y)
        (q := 2 * x * y) (r := 25 * x ^ 2 + 15 * y ^ 2) rfl) (by push_cast; ring))
      (inBS_tjurina_lift 0 (p := 410) (q := -82 * x) (r := -103 * y) rfl)
      (inBS_tjurina_lift 0 (p := 300) (q := -60 * x) (r := -75 * y) rfl) ?_ (by push_cast; ring)
    rw [div_log1]
    simp only [x, y, Derivation.leibniz, Derivation.leibniz_pow, pderiv0_X0, pderiv0_X1,
      pderiv1_X0, pderiv1_X1, smul_eq_mul, nsmul_eq_mul]; push_cast; ring
  have h2 : InBS K (defG K) (bLayer K 2) (x ^ 3 * y) := by
    have hr1 : InBS K (defG K) (bLayer K 1) (logH1 K * (x ^ 2 * y) - 100 * (x ^ 3 * y)) :=
      inBS_of_nat_mul 2 (by norm_num) (inBS_tjurina_lift 1 (p := -108 * y)
        (q := 18 * x * y - 12 * y) (r := 9 * x ^ 2 + 27 * y ^ 2) rfl) (by push_cast; ring)
    refine of_log_step_layer (u := x ^ 2 * y) (c := 100) (k := 130) (β := 13 / 10)
      (by rfl) (by norm_num) (by push_cast; ring) log1_syzygy
      (inBS_of_nat_mul 2 (by norm_num) (inBS_tjurina_lift 1 (p := 12 * y)
        (q := -2 * x * y + 8 * y) (r := -7 * x ^ 2 - 3 * y ^ 2) rfl) (by push_cast; ring))
      (inBS_of_nat_mul 2 (by norm_num) (inBS_tjurina_lift 1 (p := 120 * x - 500)
        (q := -24 * x ^ 2 + 100 * x) (r := -30 * x * y + 125 * y) rfl) (by push_cast; ring))
      (inBS_tjurina_lift 1 (p := -72 * y) (q := 12 * x * y - 8 * y)
        (r := 6 * x ^ 2 - x + 18 * y ^ 2) rfl) hr1 ?_ (by push_cast; ring)
    rw [div_log1]
    simp only [x, y, Derivation.leibniz, Derivation.leibniz_pow, pderiv0_X0, pderiv0_X1,
      pderiv1_X0, pderiv1_X1, smul_eq_mul, nsmul_eq_mul]; push_cast; ring
  have h3 : InBS K (defG K) (bLayer K 3) (x * y ^ 2) := by
    have hau : InBS K (defG K) (bLayer K 2) (logA1 K * y ^ 2) := by
      rw [show logA1 K * y ^ 2 = 20 * (x ^ 2 * y ^ 2) +
          (50 * defG K + (-10 * x) * defGx K + (-13 * y) * defGy K) by ring]
      exact ((inBS_lift h1 (by omega)).mul_left 20).add (inBS_tjurina_lift 2 rfl)
    refine of_log_step_layer (u := y ^ 2) (c := 100) (k := 115) (β := 23 / 20)
      (by rfl) (by norm_num) (by push_cast; ring) log1_syzygy hau
      (inBS_of_nat_mul 8 (by norm_num) (inBS_tjurina_lift 2 (p := -36 * y)
        (q := 6 * x * y - 20 * y) (r := 3 * x ^ 2 + 50 * x + 9 * y ^ 2) rfl) (by push_cast; ring))
      ((inBS_lift h1 (by omega)).mul_left (-36)) ((inBS_lift h1 (by omega)).mul_left (-30))
      ?_ (by push_cast; ring)
    rw [div_log1]
    simp only [x, y, Derivation.leibniz_pow, pderiv0_X1, pderiv1_X1, smul_eq_mul, nsmul_eq_mul]
    push_cast; ring
  have h4 : InBS K (defG K) (bLayer K 4) (x ^ 2 * y) := by
    have hau : InBS K (defG K) (bLayer K 3) (logA1 K * (x * y)) :=
      inBS_of_nat_mul 4 (by norm_num)
        (((inBS_lift h2 (by omega)).mul_left 80).add (inBS_tjurina_lift 3 (p := -36 * y)
          (q := 6 * x * y - 4 * y) (r := 3 * x ^ 2 - 2 * x + 9 * y ^ 2) rfl))
        (by push_cast; ring)
    have hbu : InBS K (defG K) (bLayer K 3) (logB1 K * (x * y)) := by
      rw [show logB1 K * (x * y) = 25 * (x ^ 2 * y ^ 2) +
          (60 * defG K + (-12 * x) * defGx K + (-15 * y) * defGy K) by ring]
      exact ((inBS_lift h1 (by omega)).mul_left 25).add (inBS_tjurina_lift 3 rfl)
    have hr0 : InBS K (defG K) (bLayer K 3) (MvPolynomial.pderiv 0 (logA1 K * (x * y)) +
        MvPolynomial.pderiv 1 (logB1 K * (x * y)) - 110 * (x ^ 2 * y)) :=
      inBS_of_nat_mul 2 (by norm_num)
        (((inBS_lift h2 (by omega)).mul_left (-70)).add (inBS_tjurina_lift 3 (p := 0) (q := 0)
          (r := -1) rfl))
        (by rw [div_log1]; simp only [x, y, Derivation.leibniz, pderiv0_X0, pderiv0_X1,
            pderiv1_X0, pderiv1_X1, smul_eq_mul]; push_cast; ring)
    exact of_log_step_layer (u := x * y) (c := 100) (k := 110) (β := 11 / 10)
      (by rfl) (by norm_num) (by push_cast; ring) log1_syzygy hau hbu hr0
      ((inBS_lift h2 (by omega)).mul_left (-30)) (by push_cast; ring) (by push_cast; ring)
  have h5 : InBS K (defG K) (bLayer K 5) (x ^ 3) := by
    have hau : InBS K (defG K) (bLayer K 4) (logA1 K * x ^ 2) := by
      rw [show logA1 K * x ^ 2 = (-14) * (x ^ 2 * y ^ 2) +
          ((-36) * defG K + (6 * x + 4) * defGx K + (9 * y) * defGy K) by ring]
      exact ((inBS_lift h1 (by omega)).mul_left (-14)).add (inBS_tjurina_lift 4 rfl)
    have hbu : InBS K (defG K) (bLayer K 4) (logB1 K * x ^ 2) :=
      inBS_of_nat_mul 10 (by norm_num)
        (((inBS_lift h2 (by omega)).mul_left 250).add (inBS_tjurina_lift 4 (p := -108 * y)
          (q := 18 * x * y - 12 * y) (r := 9 * x ^ 2 + 27 * y ^ 2) rfl))
        (by push_cast; ring)
    have hr0 : InBS K (defG K) (bLayer K 4) (MvPolynomial.pderiv 0 (logA1 K * x ^ 2) +
        MvPolynomial.pderiv 1 (logB1 K * x ^ 2) - 105 * x ^ 3) :=
      inBS_of_nat_mul 5 (by norm_num)
        ((((inBS_lift h1 (by omega)).mul_left 108).add
          ((inBS_lift h3 (by omega)).mul_left (-20))).add
          (inBS_tjurina_lift 4 (p := 0) (q := -36) (r := 0) rfl))
        (by rw [div_log1]; simp only [x, y, Derivation.leibniz_pow, pderiv0_X0, pderiv1_X0,
            smul_eq_mul, nsmul_eq_mul]; push_cast; ring)
    have hr1 : InBS K (defG K) (bLayer K 4) (18 * (x ^ 2 * y ^ 2) +
        (0 * defG K + (-6) * defGx K + 0 * defGy K)) :=
      ((inBS_lift h1 (by omega)).mul_left 18).add (inBS_tjurina_lift 4 rfl)
    exact of_log_step_layer (u := x ^ 2) (c := 100) (k := 105) (β := 21 / 20)
      (by rfl) (by norm_num) (by push_cast; ring) log1_syzygy hau hbu hr0 hr1
      (by push_cast; ring) (by push_cast; ring)
  exact ⟨h1, h2, h3, h4, h5⟩

private lemma inBS_chain_6_10 :
    InBS K (defG K) (bLayer K 10) (MvPolynomial.X 0) ∧
    InBS K (defG K) (bLayer K 10) (MvPolynomial.X 1) := by
  set x : MvPolynomial (Fin 2) K := MvPolynomial.X 0
  set y : MvPolynomial (Fin 2) K := MvPolynomial.X 1
  obtain ⟨h1, h2, h3, h4, h5⟩ := inBS_chain_1_5 (K := K)
  have h6 : InBS K (defG K) (bLayer K 6) (y ^ 2) := by
    have hau : InBS K (defG K) (bLayer K 5) (logA2 K * y) := by
      rw [show logA2 K * y = (-2) * (x ^ 2 * y ^ 2) + 8 * (x * y ^ 2) by ring]
      exact ((inBS_lift h1 (by omega)).mul_left (-2)).add ((inBS_lift h3 (by omega)).mul_left 8)
    have hbu : InBS K (defG K) (bLayer K 5) (logB2 K * y) :=
      inBS_of_nat_mul 40 (by norm_num)
        (((inBS_lift h2 (by omega)).mul_left (-240)).add (inBS_tjurina_lift 5 (p := 108 * y)
          (q := -18 * x * y + 12 * y) (r := -9 * x ^ 2 - 30 * x - 27 * y ^ 2 + 100) rfl))
        (by push_cast; ring)
    refine of_log_step_layer (u := y) (c := 40) (k := 38) (β := 19 / 20)
      (by rfl) (by norm_num) (by push_cast; ring) log2_syzygy hau hbu
      ((h5.mul_left (-1)).add ((inBS_lift h3 (by omega)).mul_left (-13)))
      ((inBS_lift h3 (by omega)).mul_left (-12)) ?_ (by push_cast; ring)
    rw [div_log2]; simp only [y, pderiv0_X1, pderiv1_X1]; push_cast; ring
  have h7 : InBS K (defG K) (bLayer K 7) (x * y) := by
    have hau : InBS K (defG K) (bLayer K 6) (logA1 K * y) :=
      inBS_of_nat_mul 2 (by norm_num)
        ((((inBS_lift h2 (by omega)).mul_left (-10)).add
          ((inBS_lift h4 (by omega)).mul_left 40)).add
          (inBS_tjurina_lift 6 (p := 0) (q := 0) (r := -1) rfl))
        (by push_cast; ring)
    have hbu : InBS K (defG K) (bLayer K 6) (logB1 K * y) := by
      rw [show logB1 K * y = (-6) * (x ^ 2 * y ^ 2) + 25 * (x * y ^ 2) by ring]
      exact ((inBS_lift h1 (by omega)).mul_left (-6)).add ((inBS_lift h3 (by omega)).mul_left 25)
    refine of_log_step_layer (u := y) (c := 100) (k := 90) (β := 9 / 10)
      (by rfl) (by norm_num) (by push_cast; ring) log1_syzygy hau hbu
      ((inBS_lift h4 (by omega)).mul_left (-30)) ((inBS_lift h4 (by omega)).mul_left (-30))
      ?_ (by push_cast; ring)
    rw [div_log1]; simp only [y, pderiv0_X1, pderiv1_X1]; push_cast; ring
  have h8 : InBS K (defG K) (bLayer K 8) (x ^ 2) := by
    have hau : InBS K (defG K) (bLayer K 7) (logA1 K * x) :=
      inBS_of_nat_mul 5 (by norm_num)
        (((((inBS_lift h5 (by omega)).mul_left 100).add
          ((inBS_lift h1 (by omega)).mul_left 18)).add
          ((inBS_lift h3 (by omega)).mul_left (-10))).add
          (inBS_tjurina_lift 7 (p := 0) (q := -6) (r := 0) rfl))
        (by push_cast; ring)
    have hbu : InBS K (defG K) (bLayer K 7) (logB1 K * x) := by
      rw [show logB1 K * x = (-6) * (x ^ 3 * y) + 25 * (x ^ 2 * y) by ring]
      exact ((inBS_lift h2 (by omega)).mul_left (-6)).add ((inBS_lift h4 (by omega)).mul_left 25)
    refine of_log_step_layer (u := x) (c := 100) (k := 85) (β := 17 / 20)
      (by rfl) (by norm_num) (by push_cast; ring) log1_syzygy hau hbu
      (((inBS_lift h5 (by omega)).mul_left (-30)).add ((inBS_lift h6 (by omega)).mul_left (-2)))
      ((inBS_lift h5 (by omega)).mul_left (-30)) ?_ (by push_cast; ring)
    rw [div_log1]; simp only [x, pderiv0_X0, pderiv1_X0]; push_cast; ring
  have h9 : InBS K (defG K) (bLayer K 9) y := by
    have hau : InBS K (defG K) (bLayer K 8) (logA2 K * 1) := by
      rw [show logA2 K * 1 = (-2) * (x ^ 2 * y) + 8 * (x * y) by ring]
      exact ((inBS_lift h4 (by omega)).mul_left (-2)).add ((inBS_lift h7 (by omega)).mul_left 8)
    have hbu : InBS K (defG K) (bLayer K 8) (logB2 K * 1) := by
      rw [show logB2 K * 1 = (-1) * x ^ 3 + (-3) * (x * y ^ 2) + 10 * y ^ 2 by ring]
      exact (((inBS_lift h5 (by omega)).mul_left (-1)).add
        ((inBS_lift h3 (by omega)).mul_left (-3))).add ((inBS_lift h6 (by omega)).mul_left 10)
    refine of_log_step_layer (u := 1) (c := 40) (k := 28) (β := 7 / 10)
      (by rfl) (by norm_num) (by push_cast; ring) log2_syzygy hau hbu
      ((inBS_lift h7 (by omega)).mul_left (-10)) ((inBS_lift h7 (by omega)).mul_left (-12))
      ?_ (by push_cast; ring)
    rw [div_log2]; simp only [pderiv_one]; push_cast; ring
  have h10 : InBS K (defG K) (bLayer K 10) x := by
    have hau : InBS K (defG K) (bLayer K 9) (logA1 K * 1) := by
      rw [show logA1 K * 1 = (-6) * x ^ 3 + 20 * x ^ 2 + (-2) * y ^ 2 by ring]
      exact (((inBS_lift h5 (by omega)).mul_left (-6)).add
        ((inBS_lift h8 (by omega)).mul_left 20)).add ((inBS_lift h6 (by omega)).mul_left (-2))
    have hbu : InBS K (defG K) (bLayer K 9) (logB1 K * 1) := by
      rw [show logB1 K * 1 = (-6) * (x ^ 2 * y) + 25 * (x * y) by ring]
      exact ((inBS_lift h4 (by omega)).mul_left (-6)).add ((inBS_lift h7 (by omega)).mul_left 25)
    refine of_log_step_layer (u := 1) (c := 100) (k := 65) (β := 13 / 20)
      (by rfl) (by norm_num) (by push_cast; ring) log1_syzygy hau hbu
      ((inBS_lift h8 (by omega)).mul_left (-24)) ((inBS_lift h8 (by omega)).mul_left (-30))
      ?_ (by push_cast; ring)
    rw [div_log1]; simp only [pderiv_one]; push_cast; ring
  exact ⟨h10, inBS_lift h9 (by omega)⟩

private lemma prod_deformed_mem_bernsteinSatoIdeal :
    (deformedFourFiveExponents.map fun β : ℚ ↦ Polynomial.X + Polynomial.C (β : K)).prod ∈
      bernsteinSatoIdeal K (MvPolynomial (Fin 2) K) (defG K) := by
  set x : MvPolynomial (Fin 2) K := MvPolynomial.X 0
  set y : MvPolynomial (Fin 2) K := MvPolynomial.X 1
  obtain ⟨hx, hy⟩ := inBS_chain_6_10 (K := K)
  have hmax : ∀ {u} (p q : MvPolynomial (Fin 2) K), u = p * x + q * y →
      InBS K (defG K) (bLayer K 10) u := fun p q hu ↦ by
    rw [hu]; exact (hx.mul_left p).add (hy.mul_left q)
  set A : MvPolynomial (Fin 2) K := 428 * x ^ 3 - 2720 * x ^ 2 - 174 * x * y ^ 2 + 192 * y ^ 2
  set B : MvPolynomial (Fin 2) K := 261 * x ^ 2 * y - 2880 * x * y - 261 * y ^ 3
  set C : MvPolynomial (Fin 2) K := -190 * x ^ 3 - 270 * x * y ^ 2 + 650 * y ^ 2
  set D1 : MvPolynomial (Fin 2) K := -3340 * x ^ 2 + 17600 * x + 1044 * y ^ 2
  set E1 : MvPolynomial (Fin 2) K := -420 * x * y + 2400 * y
  set D0 : MvPolynomial (Fin 2) K := -2325 * x ^ 2 + 11040 * x + 957 * y ^ 2
  set E0 : MvPolynomial (Fin 2) K := 930 * y
  set H2 : MvPolynomial (Fin 2) K := 20000 - 6000 * x
  set H1 : MvPolynomial (Fin 2) K := 20000 - 7100 * x
  set H0 : MvPolynomial (Fin 2) K := 4950 - 2100 * x
  have heq1 : A * MvPolynomial.pderiv 0 (defG K) ^ 2 +
      B * MvPolynomial.pderiv 0 (defG K) * MvPolynomial.pderiv 1 (defG K) +
      C * MvPolynomial.pderiv 1 (defG K) ^ 2 +
      (D1 * MvPolynomial.pderiv 0 (defG K) + E1 * MvPolynomial.pderiv 1 (defG K)) * defG K =
      H2 * defG K ^ 2 := by rw [pderiv0_defG, pderiv1_defG]; ring
  have heq2 : (2 * MvPolynomial.pderiv 0 A + MvPolynomial.pderiv 1 B + D0 + D1) *
        MvPolynomial.pderiv 0 (defG K) +
      (MvPolynomial.pderiv 0 B + 2 * MvPolynomial.pderiv 1 C + E0 + E1) *
        MvPolynomial.pderiv 1 (defG K) +
      A * MvPolynomial.pderiv 0 (MvPolynomial.pderiv 0 (defG K)) +
      B * MvPolynomial.pderiv 0 (MvPolynomial.pderiv 1 (defG K)) +
      C * MvPolynomial.pderiv 1 (MvPolynomial.pderiv 1 (defG K)) =
      (H2 + H1 - MvPolynomial.pderiv 0 D1 - MvPolynomial.pderiv 1 E1) * defG K := by
    rw [pderiv0_defG, pderiv1_defG]
    simp only [A, B, C, D0, D1, E0, E1, H2, H1, defG, defGx, defGy, x, y, map_add, map_sub,
      map_neg, Derivation.leibniz, Derivation.leibniz_pow, pderiv0_X0, pderiv0_X1, pderiv1_X0,
      pderiv1_X1, pderiv_ofNat, smul_eq_mul, nsmul_eq_mul]; ring
  have heq3 : MvPolynomial.pderiv 0 (MvPolynomial.pderiv 0 A) +
      MvPolynomial.pderiv 0 (MvPolynomial.pderiv 1 B) +
      MvPolynomial.pderiv 1 (MvPolynomial.pderiv 1 C) +
      MvPolynomial.pderiv 0 D0 + MvPolynomial.pderiv 1 E0 = H0 := by
    simp only [A, B, C, D0, E0, H0, x, y, map_add, map_sub, map_neg, Derivation.leibniz,
      Derivation.leibniz_pow, pderiv0_X0, pderiv0_X1, pderiv1_X0, pderiv1_X1,
      pderiv_ofNat, pderiv_natCast, pderiv_one, map_zero, smul_eq_mul, nsmul_eq_mul]; ring
  obtain ⟨PA, hPA⟩ := (inBS_def _ _ _).mp
    (hmax (u := A) (428 * x ^ 2 - 2720 * x - 174 * y ^ 2) (192 * y) (by ring))
  obtain ⟨PB, hPB⟩ := (inBS_def _ _ _).mp
    (hmax (u := B) 0 (261 * x ^ 2 - 2880 * x - 261 * y ^ 2) (by ring))
  obtain ⟨PC, hPC⟩ := (inBS_def _ _ _).mp
    (hmax (u := C) (-190 * x ^ 2 - 270 * y ^ 2) (650 * y) (by ring))
  obtain ⟨PD0, hPD0⟩ := (inBS_def _ _ _).mp (hmax (u := D0) (-2325 * x + 11040) (957 * y) (by ring))
  obtain ⟨PD1, hPD1⟩ := (inBS_def _ _ _).mp
    ((hmax (u := D1) (-3340 * x + 17600) (1044 * y) (by ring)).mul_poly Polynomial.X)
  obtain ⟨PE0, hPE0⟩ := (inBS_def _ _ _).mp (hmax (u := E0) 0 930 (by ring))
  obtain ⟨PE1, hPE1⟩ := (inBS_def _ _ _).mp
    ((hmax (u := E1) 0 (-420 * x + 2400) (by ring)).mul_poly Polynomial.X)
  let rx : K[X] := Polynomial.C 6000 * Polynomial.X ^ 2 +
    Polynomial.C 7100 * Polynomial.X + Polynomial.C 2100
  obtain ⟨Px, hPx⟩ := (inBS_def _ _ _).mp (hx.mul_poly rx)
  have h1 : InBS K (defG K)
      ((Polynomial.X + Polynomial.C ((9 / 20 : ℚ) : K)) *
        (Polynomial.X + Polynomial.C ((11 / 20 : ℚ) : K)) * bLayer K 10) 1 := by
    rw [inBS_def]
    refine ⟨(20000 : K)⁻¹ •
      (Polynomial.C (pderivSubalg K 0 * pderivSubalg K 0) * PA +
        Polynomial.C (pderivSubalg K 0 * pderivSubalg K 1) * PB +
        Polynomial.C (pderivSubalg K 1 * pderivSubalg K 1) * PC +
        Polynomial.C (pderivSubalg K 0) * (PD0 + PD1) +
        Polynomial.C (pderivSubalg K 1) * (PE0 + PE1) + Px), fun m ↦ ?_⟩
    rw [evalBaseScalar_smul, evalBaseScalar_add, evalBaseScalar_add, evalBaseScalar_add,
      evalBaseScalar_add, evalBaseScalar_add, evalBaseScalar_C_mul, evalBaseScalar_C_mul,
      evalBaseScalar_C_mul, evalBaseScalar_C_mul, evalBaseScalar_C_mul,
      evalBaseScalar_add, evalBaseScalar_add]
    simp only [Subalgebra.coe_smul, Subalgebra.coe_add, Subalgebra.coe_mul, LinearMap.smul_apply,
      LinearMap.add_apply, mul_apply_eq_comp, pderivSubalg_apply, hPA m, hPB m, hPC m, hPD0 m,
      hPD1 m, hPE0 m, hPE1 m, hPx m, Derivation.map_smul, map_add, Polynomial.eval_mul,
      Polynomial.eval_X]
    have hcomb : ∀ (i : Fin 2) (u₀ u₁ : MvPolynomial (Fin 2) K),
        (bLayer K 10).eval (m : K) • MvPolynomial.pderiv i (u₀ * defG K ^ m) +
          ((m : K) * (bLayer K 10).eval (m : K)) • MvPolynomial.pderiv i (u₁ * defG K ^ m) =
        (bLayer K 10).eval (m : K) •
          MvPolynomial.pderiv i ((u₀ + (m : K) • u₁) * defG K ^ m) := fun i u₀ u₁ ↦ by
      rw [add_mul, map_add, smul_add, smul_mul_assoc, Derivation.map_smul, smul_smul,
        mul_comm (m : K)]
    have hstep :
        (bLayer K 10).eval (m : K) •
          MvPolynomial.pderiv 0 (MvPolynomial.pderiv 0 (A * defG K ^ m)) +
        (bLayer K 10).eval (m : K) •
          MvPolynomial.pderiv 0 (MvPolynomial.pderiv 1 (B * defG K ^ m)) +
        (bLayer K 10).eval (m : K) •
          MvPolynomial.pderiv 1 (MvPolynomial.pderiv 1 (C * defG K ^ m)) +
        ((bLayer K 10).eval (m : K) • MvPolynomial.pderiv 0 (D0 * defG K ^ m) +
          ((m : K) * (bLayer K 10).eval (m : K)) • MvPolynomial.pderiv 0 (D1 * defG K ^ m)) +
        ((bLayer K 10).eval (m : K) • MvPolynomial.pderiv 1 (E0 * defG K ^ m) +
          ((m : K) * (bLayer K 10).eval (m : K)) • MvPolynomial.pderiv 1 (E1 * defG K ^ m)) =
        (bLayer K 10).eval (m : K) • (((m : K) ^ 2 • H2 + (m : K) • H1 + H0) * defG K ^ m) := by
      rw [hcomb 0 D0 D1, hcomb 1 E0 E1, ← smul_add, ← smul_add, ← smul_add, ← smul_add,
        second_order_divergence_pow heq1 heq2 heq3 m]
    rw [hstep]
    simp only [rx, H2, H1, H0, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_ofNat, Algebra.smul_def,
      MvPolynomial.algebraMap_eq, map_mul, map_add, map_pow, map_ofNat, one_mul]
    have h20000 : MvPolynomial.C (20000 : K)⁻¹ * (20000 : MvPolynomial (Fin 2) K) = 1 := by
      rw [← map_ofNat (MvPolynomial.C (R := K)), ← map_mul, inv_mul_cancel₀ (by norm_num), map_one]
    have hrat :
        (MvPolynomial.C (m : K) + MvPolynomial.C ((9 / 20 : ℚ) : K)) *
          (MvPolynomial.C (m : K) + MvPolynomial.C ((11 / 20 : ℚ) : K)) *
            (20000 : MvPolynomial (Fin 2) K) =
        20000 * MvPolynomial.C (m : K) ^ 2 + 20000 * MvPolynomial.C (m : K) + 4950 := by
      simp only [← map_ofNat (MvPolynomial.C (R := K)), ← map_pow, ← map_mul, ← map_add]
      congr 1; push_cast; ring
    linear_combination
      (MvPolynomial.C ((bLayer K 10).eval (m : K)) * defG K ^ m *
        ((MvPolynomial.C (m : K) + MvPolynomial.C ((9 / 20 : ℚ) : K)) *
          (MvPolynomial.C (m : K) + MvPolynomial.C ((11 / 20 : ℚ) : K)))) * h20000 -
      (MvPolynomial.C (20000 : K)⁻¹ * MvPolynomial.C ((bLayer K 10).eval (m : K)) *
        defG K ^ m) * hrat
  rw [inBS_one_iff] at h1
  have hprod : (deformedFourFiveExponents.map fun β : ℚ ↦ Polynomial.X + Polynomial.C (β : K)).prod
      = (Polynomial.X + Polynomial.C ((9 / 20 : ℚ) : K)) *
        (Polynomial.X + Polynomial.C ((11 / 20 : ℚ) : K)) * bLayer K 10 := by
    simp only [deformedFourFiveExponents_def, bLayer, chainExps, List.getD, List.getElem?_cons_zero,
      List.getElem?_cons_succ, Option.getD_some, List.map_cons, List.map_nil, List.prod_cons,
      List.prod_nil, Rat.cast_one, map_one, mul_one]
    ac_rfl
  rwa [hprod]

end UpperBound

/-! ### 3. Lower bound via trinomial coefficient extraction and rational evaluations -/

section LowerBound

private noncomputable def denomPoly (K : Type*) [CommRing K] (M : ℕ) : K[X] :=
  ∏ k ∈ Finset.Icc 1 M, (Polynomial.X + Polynomial.C (k : K))

variable {K : Type u} [Field K] [CharZero K]

private def wShift (γ : ℕ × ℕ × ℕ × ℕ) : ℤ :=
  (4 * ((γ.2.2.1 : ℤ) - γ.1) + 5 * ((γ.2.2.2 : ℤ) - γ.2.1) - 20) / 2

private def uShift (γ : ℕ × ℕ × ℕ × ℕ) : ℤ := (((γ.2.2.1 : ℤ) - γ.1) - 3 * wShift γ) / 5

private def vShift (γ : ℕ × ℕ × ℕ × ℕ) : ℤ := (((γ.2.2.2 : ℤ) - γ.2.1) - 2 * wShift γ) / 4

private def isDeformedMatch (c₀ : ℕ) (γ : ℕ × ℕ × ℕ × ℕ) : Prop :=
  uShift γ + vShift γ + wShift γ = 1 ∧ 5 * uShift γ + 3 * wShift γ = (γ.2.2.1 : ℤ) - γ.1 ∧
    4 * vShift γ + 2 * wShift γ = (γ.2.2.2 : ℤ) - γ.2.1 ∧ 0 ≤ (c₀ : ℤ) + wShift γ

private instance instDecidableIsDeformedMatch (c₀ : ℕ) : DecidablePred (isDeformedMatch c₀) :=
  fun _ ↦ inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _))

private lemma shift_bounds (γ : ℕ × ℕ × ℕ × ℕ) {M : ℕ}
    (hM : 10 * (γ.1 + γ.2.1 + γ.2.2.1 + γ.2.2.2) + 20 ≤ M) :
    -(M : ℤ) ≤ uShift γ ∧ uShift γ ≤ M ∧ -(M : ℤ) ≤ vShift γ ∧ vShift γ ≤ M ∧
    -(M : ℤ) ≤ wShift γ ∧ wShift γ ≤ M := by simp only [uShift, vShift, wShift]; omega

private lemma choose_mul_choose_mul_factorials {m c a : ℕ} (hc : c ≤ m) (ha : a ≤ m - c) :
    m.choose c * (m - c).choose a * a.factorial * (m - c - a).factorial * c.factorial =
      m.factorial := by
  calc m.choose c * (m - c).choose a * a.factorial * (m - c - a).factorial * c.factorial
      = m.choose c * ((m - c).choose a * a.factorial * (m - c - a).factorial) * c.factorial := by
        ring
    _ = m.choose c * (m - c).factorial * c.factorial := by
        rw [Nat.choose_mul_factorial_mul_factorial ha]
    _ = m.choose c * c.factorial * (m - c).factorial := by ring
    _ = m.factorial := Nat.choose_mul_factorial_mul_factorial hc

omit [CharZero K] in
private lemma coeff_monomialDiffOp_defG_pow {γ : ℕ × ℕ × ℕ × ℕ} {M a b c₀ : ℕ}
    (hM : 10 * (γ.1 + γ.2.1 + γ.2.2.1 + γ.2.2.2) + 20 ≤ M) (ha : M ≤ a) (hb : M ≤ b) :
    ((monomialDiffOp K γ.1 γ.2.1 γ.2.2.1 γ.2.2.2 : Module.End K (MvPolynomial (Fin 2) K))
          (defG K ^ (a + b + c₀ + 1))).coeff
        (Finsupp.single 0 (5 * a + 3 * c₀) + Finsupp.single 1 (4 * b + 2 * c₀)) =
      if isDeformedMatch c₀ γ then
        let a' := ((a : ℤ) + uShift γ).toNat
        let b' := ((b : ℤ) + vShift γ).toNat
        let c' := ((c₀ : ℤ) + wShift γ).toNat
        (((a + b + c₀ + 1).choose c' * (a + b + c₀ + 1 - c').choose a' : ℕ) : K) *
          (((5 * a' + 3 * c').descFactorial γ.2.2.1 *
            (4 * b' + 2 * c').descFactorial γ.2.2.2 : ℕ) : K)
      else 0 := by
  rcases γ with ⟨p, q, r, t⟩
  set m := a + b + c₀
  rw [defG_pow_eq_sum, map_sum, coeff_finset_sum]
  have hterm : ∀ c' ∈ Finset.range (m + 2),
      ((monomialDiffOp K p q r t : Module.End K (MvPolynomial (Fin 2) K))
          (∑ a' ∈ Finset.range (m + 1 - c' + 1),
            (((m + 1).choose c' * (m + 1 - c').choose a' : ℕ) : K) •
              (MvPolynomial.X 0 ^ (5 * a' + 3 * c') *
                MvPolynomial.X 1 ^ (4 * (m + 1 - c' - a') + 2 * c')))).coeff
          (Finsupp.single 0 (5 * a + 3 * c₀) + Finsupp.single 1 (4 * b + 2 * c₀)) =
        ∑ a' ∈ Finset.range (m + 1 - c' + 1),
          (((m + 1).choose c' * (m + 1 - c').choose a' : ℕ) : K) *
            if ((5 * a' + 3 * c' : ℕ) : ℤ) - (r : ℤ) + (p : ℤ) = ((5 * a + 3 * c₀ : ℕ) : ℤ) ∧
                ((4 * (m + 1 - c' - a') + 2 * c' : ℕ) : ℤ) - (t : ℤ) + (q : ℤ) =
                  ((4 * b + 2 * c₀ : ℕ) : ℤ) then
              (((5 * a' + 3 * c').descFactorial r *
                (4 * (m + 1 - c' - a') + 2 * c').descFactorial t : ℕ) : K)
            else 0 := fun c' _ ↦ by
    rw [map_sum, coeff_finset_sum]
    refine Finset.sum_congr rfl fun a' _ ↦ ?_
    rw [map_smul, AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_eq_mul,
      coeff_monomialDiffOp_X_pow_mul_X_pow]
  rw [Finset.sum_congr rfl hterm]
  have hsb := shift_bounds (p, q, r, t) hM
  dsimp only at hM
  by_cases hm : isDeformedMatch c₀ (p, q, r, t)
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hm h)]
    rcases hm with ⟨h1, h2, h3, h4⟩
    dsimp only at h2 h3
    set a' := ((a : ℤ) + uShift (p, q, r, t)).toNat
    set b' := ((b : ℤ) + vShift (p, q, r, t)).toNat
    set c' := ((c₀ : ℤ) + wShift (p, q, r, t)).toNat
    have ha'_int : (a' : ℤ) = (a : ℤ) + uShift (p, q, r, t) := by omega
    have hb'_int : (b' : ℤ) = (b : ℤ) + vShift (p, q, r, t) := by omega
    have hc'_int : (c' : ℤ) = (c₀ : ℤ) + wShift (p, q, r, t) := by omega
    have hsum : a' + b' + c' = m + 1 := by omega
    rw [Finset.sum_eq_single c']
    · rw [Finset.sum_eq_single a']
      · have hsub : m + 1 - c' - a' = b' := by omega
        rw [hsub, ite_eq_left_iff.mpr (fun h ↦ absurd (by omega) h)]
      · intro a'' _ hne
        have hnot : ¬(((5 * a'' + 3 * c' : ℕ) : ℤ) - (r : ℤ) + (p : ℤ) =
              ((5 * a + 3 * c₀ : ℕ) : ℤ) ∧
            ((4 * (m + 1 - c' - a'') + 2 * c' : ℕ) : ℤ) - (t : ℤ) + (q : ℤ) =
              ((4 * b + 2 * c₀ : ℕ) : ℤ)) := by omega
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hnot), mul_zero]
      · intro ha'; exact absurd (Finset.mem_range.mpr (by omega)) ha'
    · intro c'' hc'' hne
      refine Finset.sum_eq_zero fun a'' ha'' ↦ ?_
      have hc''_le : c'' ≤ m + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hc'')
      have ha''_le : a'' ≤ m + 1 - c'' := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha'')
      have hnot : ¬(((5 * a'' + 3 * c'' : ℕ) : ℤ) - (r : ℤ) + (p : ℤ) =
            ((5 * a + 3 * c₀ : ℕ) : ℤ) ∧
          ((4 * (m + 1 - c'' - a'') + 2 * c'' : ℕ) : ℤ) - (t : ℤ) + (q : ℤ) =
            ((4 * b + 2 * c₀ : ℕ) : ℤ)) := by omega
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hnot), mul_zero]
    · intro hc'; exact absurd (Finset.mem_range.mpr (by omega)) hc'
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hm)]
    refine Finset.sum_eq_zero fun c'' hc'' ↦ Finset.sum_eq_zero fun a'' ha'' ↦ ?_
    have hc''_le : c'' ≤ m + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hc'')
    have ha''_le : a'' ≤ m + 1 - c'' := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha'')
    have hnot : ¬(((5 * a'' + 3 * c'' : ℕ) : ℤ) - (r : ℤ) + (p : ℤ) =
          ((5 * a + 3 * c₀ : ℕ) : ℤ) ∧
        ((4 * (m + 1 - c'' - a'') + 2 * c'' : ℕ) : ℤ) - (t : ℤ) + (q : ℤ) =
          ((4 * b + 2 * c₀ : ℕ) : ℤ)) := fun ⟨h1, h2⟩ ↦ by
      apply hm
      have hw : wShift (p, q, r, t) = (c'' : ℤ) - c₀ := by simp only [wShift]; omega
      have hu : uShift (p, q, r, t) = (a'' : ℤ) - a := by simp only [uShift, hw]; omega
      have hv : vShift (p, q, r, t) = ((m + 1 - c'' - a'' : ℕ) : ℤ) - b := by
        simp only [vShift, hw]; omega
      exact ⟨by omega, by dsimp only; omega, by dsimp only; omega, by omega⟩
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hnot), mul_zero]

private lemma eval_denomPoly_neg_div_ne_zero (M a b : ℕ) (hb : b ≠ 0) (hndvd : ¬ b ∣ a) :
    (denomPoly K M).eval (-((a : K) / (b : K))) ≠ 0 := by
  rw [denomPoly, Polynomial.eval_prod]
  refine Finset.prod_ne_zero_iff.mpr fun k _ ↦ ?_
  simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
  have hne : (-((a : ℚ) / (b : ℚ)) + (k : ℚ) : ℚ) ≠ 0 := fun h ↦ by
    have hb0 : (b : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hb
    have hmul : (b : ℚ) * (k : ℚ) = (a : ℚ) := by
      have := congrArg (fun z : ℚ ↦ (b : ℚ) * z) h; field_simp [hb0] at this; linarith
    exact hndvd ⟨k, (by exact_mod_cast hmul : b * k = a).symm⟩
  simpa using (Rat.cast_ne_zero (α := K)).mpr hne

private lemma poly_identity_of_mem_ideal {poly : K[X]}
    (hmem : poly ∈ bernsteinSatoIdeal K (MvPolynomial (Fin 2) K) (defG K))
    (c₀ : ℕ) (hc₀ : c₀ ≤ 1) :
    ∃ (M : ℕ) (s : Finset (ℕ × ℕ × ℕ × ℕ)) (c : ℕ × ℕ × ℕ × ℕ → K[X]),
      ∀ x y : K,
        (denomPoly K M).eval x * (denomPoly K M).eval y * poly.eval (x + y + (c₀ : K)) =
          (x + y + (c₀ : K) + 1) *
            ∑ γ ∈ s.filter (isDeformedMatch c₀),
              ((((c₀ : ℤ) + wShift γ).toNat.factorial : K)⁻¹ * (c γ).eval (x + y + (c₀ : K))) *
                (shiftedFactorialPoly K M (uShift γ)).eval x *
                (shiftedFactorialPoly K M (vShift γ)).eval y *
                (descFactorialPoly
                  (5 * (Polynomial.X + Polynomial.C (uShift γ : K)) +
                    Polynomial.C ((3 * ((c₀ : ℤ) + wShift γ) : ℤ) : K)) γ.2.2.1).eval x *
                (descFactorialPoly
                  (4 * (Polynomial.X + Polynomial.C (vShift γ : K)) +
                    Polynomial.C ((2 * ((c₀ : ℤ) + wShift γ) : ℤ) : K)) γ.2.2.2).eval y := by
  rw [mem_bernsteinSatoIdeal_iff] at hmem
  obtain ⟨P, hP⟩ := hmem
  obtain ⟨s, c, hc⟩ := exists_finset_monomialDiffOp_poly P
  let M : ℕ := 10 * s.sup (fun γ ↦ γ.1 + γ.2.1 + γ.2.2.1 + γ.2.2.2) + 20
  have hM : ∀ γ ∈ s, 10 * (γ.1 + γ.2.1 + γ.2.2.1 + γ.2.2.2) + 20 ≤ M := fun γ hγ ↦ by
    have hle : γ.1 + γ.2.1 + γ.2.2.1 + γ.2.2.2 ≤
        s.sup (fun γ ↦ γ.1 + γ.2.1 + γ.2.2.1 + γ.2.2.2) :=
      Finset.le_sup (f := fun γ ↦ γ.1 + γ.2.1 + γ.2.2.1 + γ.2.2.2) hγ
    omega
  refine ⟨M, s, c, ?_⟩
  let X0 : MvPolynomial (Fin 2) K := MvPolynomial.X 0
  let X1 : MvPolynomial (Fin 2) K := MvPolynomial.X 1
  let Lsum : MvPolynomial (Fin 2) K := X0 + X1 + MvPolynomial.C (c₀ : K)
  let F : MvPolynomial (Fin 2) K :=
    Polynomial.aeval X0 (denomPoly K M) * Polynomial.aeval X1 (denomPoly K M) *
      Polynomial.aeval Lsum poly -
    (Lsum + 1) * ∑ γ ∈ s.filter (isDeformedMatch c₀),
      MvPolynomial.C ((((c₀ : ℤ) + wShift γ).toNat.factorial : K)⁻¹) *
        Polynomial.aeval Lsum (c γ) *
        Polynomial.aeval X0 (shiftedFactorialPoly K M (uShift γ)) *
        Polynomial.aeval X1 (shiftedFactorialPoly K M (vShift γ)) *
        Polynomial.aeval X0 (descFactorialPoly
          (5 * (Polynomial.X + Polynomial.C (uShift γ : K)) +
            Polynomial.C ((3 * ((c₀ : ℤ) + wShift γ) : ℤ) : K)) γ.2.2.1) *
        Polynomial.aeval X1 (descFactorialPoly
          (4 * (Polynomial.X + Polynomial.C (vShift γ : K)) +
            Polynomial.C ((2 * ((c₀ : ℤ) + wShift γ) : ℤ) : K)) γ.2.2.2)
  have hF : F = 0 := by
    refine mvPolynomial_fin2_eq_zero_of_eval_ge (N := M) fun a b ha hb ↦ ?_
    set m := a + b + c₀
    have hPm := congrArg (fun f : MvPolynomial (Fin 2) K ↦
      f.coeff (Finsupp.single 0 (5 * a + 3 * c₀) + Finsupp.single 1 (4 * b + 2 * c₀))) (hP m)
    rw [hc (m : K)] at hPm
    have hval_sum : ∀ t : Finset (ℕ × ℕ × ℕ × ℕ),
        ((∑ γ ∈ t, (c γ).eval (m : K) • monomialDiffOp K γ.1 γ.2.1 γ.2.2.1 γ.2.2.2 :
          derivationMulSubalgebra K (MvPolynomial (Fin 2) K)) :
            Module.End K (MvPolynomial (Fin 2) K)) =
        ∑ γ ∈ t, (((c γ).eval (m : K) • monomialDiffOp K γ.1 γ.2.1 γ.2.2.1 γ.2.2.2 :
          derivationMulSubalgebra K (MvPolynomial (Fin 2) K)) :
            Module.End K (MvPolynomial (Fin 2) K)) := by
      intro t; classical
      induction t using Finset.induction_on with
      | empty => simp
      | insert a t ha ih => simp [Finset.sum_insert ha, ih]
    rw [hval_sum s, LinearMap.sum_apply, coeff_finset_sum,
      AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_eq_mul, coeff_defG_pow] at hPm
    have hLHS : ∑ γ ∈ s, ((((c γ).eval (m : K) •
          monomialDiffOp K γ.1 γ.2.1 γ.2.2.1 γ.2.2.2 :
            derivationMulSubalgebra K (MvPolynomial (Fin 2) K)) : Module.End K _)
            (defG K ^ (m + 1))).coeff
          (Finsupp.single 0 (5 * a + 3 * c₀) + Finsupp.single 1 (4 * b + 2 * c₀)) =
        ∑ γ ∈ s.filter (isDeformedMatch c₀), (c γ).eval (m : K) *
          ((((m + 1).choose ((c₀ : ℤ) + wShift γ).toNat *
            (m + 1 - ((c₀ : ℤ) + wShift γ).toNat).choose ((a : ℤ) + uShift γ).toNat : ℕ) : K) *
            (((5 * ((a : ℤ) + uShift γ).toNat + 3 * ((c₀ : ℤ) + wShift γ).toNat).descFactorial
                γ.2.2.1 *
              (4 * ((b : ℤ) + vShift γ).toNat + 2 * ((c₀ : ℤ) + wShift γ).toNat).descFactorial
                γ.2.2.2 : ℕ) : K)) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun γ hγ ↦ ?_
      rw [Subalgebra.coe_smul, LinearMap.smul_apply, AddMonoidAlgebra.coeff_smul,
        Finsupp.smul_apply, smul_eq_mul, coeff_monomialDiffOp_defG_pow (hM γ hγ) ha hb]
      split_ifs <;> simp [m]
    rw [hLHS] at hPm
    have hfac_c0 : c₀.factorial = 1 := by interval_cases c₀ <;> rfl
    have hfac_m : (m.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    have hprod_denom : ∀ n : ℕ, (denomPoly K M).eval (n : K) =
        ∏ k ∈ Finset.Icc 1 M, ((n : K) + (k : K)) := fun n ↦ by
      rw [denomPoly, Polynomial.eval_prod]; exact Finset.prod_congr rfl fun k _ ↦ by simp
    have hscale_eq :
        ((a.factorial : K) * (denomPoly K M).eval (a : K)) *
          ((b.factorial : K) * (denomPoly K M).eval (b : K)) *
          (poly.eval (m : K) * ((m.choose c₀ * (a + b).choose a : ℕ) : K)) =
        (m.factorial : K) * ((denomPoly K M).eval (a : K) * (denomPoly K M).eval (b : K) *
          poly.eval (m : K)) := by
      have hch : m.choose c₀ * (a + b).choose a * a.factorial * b.factorial = m.factorial := by
        have h1 := choose_mul_choose_mul_factorials (m := m) (c := c₀) (a := a)
          (by omega) (by omega)
        have hsub1 : m - c₀ = a + b := by omega
        have hsub2 : a + b - a = b := by omega
        rw [hsub1, hsub2, hfac_c0, mul_one] at h1; exact h1
      have hchK : ((m.choose c₀ * (a + b).choose a : ℕ) : K) * (a.factorial : K) *
          (b.factorial : K) = (m.factorial : K) := by exact_mod_cast hch
      linear_combination
        ((denomPoly K M).eval (a : K) * (denomPoly K M).eval (b : K) * poly.eval (m : K)) * hchK
    have hscale_lhs :
        ((a.factorial : K) * (denomPoly K M).eval (a : K)) *
          ((b.factorial : K) * (denomPoly K M).eval (b : K)) *
          ∑ γ ∈ s.filter (isDeformedMatch c₀), (c γ).eval (m : K) *
            ((((m + 1).choose ((c₀ : ℤ) + wShift γ).toNat *
              (m + 1 - ((c₀ : ℤ) + wShift γ).toNat).choose ((a : ℤ) + uShift γ).toNat : ℕ) : K) *
              (((5 * ((a : ℤ) + uShift γ).toNat + 3 * ((c₀ : ℤ) + wShift γ).toNat).descFactorial
                  γ.2.2.1 *
                (4 * ((b : ℤ) + vShift γ).toNat + 2 * ((c₀ : ℤ) + wShift γ).toNat).descFactorial
                  γ.2.2.2 : ℕ) : K)) =
        (m.factorial : K) * (((m : K) + 1) *
          ∑ γ ∈ s.filter (isDeformedMatch c₀),
            ((((c₀ : ℤ) + wShift γ).toNat.factorial : K)⁻¹ * (c γ).eval (m : K)) *
              (shiftedFactorialPoly K M (uShift γ)).eval (a : K) *
              (shiftedFactorialPoly K M (vShift γ)).eval (b : K) *
              (descFactorialPoly
                (5 * (Polynomial.X + Polynomial.C (uShift γ : K)) +
                  Polynomial.C ((3 * ((c₀ : ℤ) + wShift γ) : ℤ) : K)) γ.2.2.1).eval (a : K) *
              (descFactorialPoly
                (4 * (Polynomial.X + Polynomial.C (vShift γ : K)) +
                  Polynomial.C ((2 * ((c₀ : ℤ) + wShift γ) : ℤ) : K)) γ.2.2.2).eval (b : K)) := by
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun γ hγ ↦ ?_
      rw [Finset.mem_filter] at hγ
      have hsb := shift_bounds γ (hM γ hγ.1)
      rcases hγ.2 with ⟨hm1, hm2, hm3, hm4⟩
      set a' := ((a : ℤ) + uShift γ).toNat
      set b' := ((b : ℤ) + vShift γ).toNat
      set c' := ((c₀ : ℤ) + wShift γ).toNat
      have ha'_int : (a' : ℤ) = (a : ℤ) + uShift γ := by omega
      have hb'_int : (b' : ℤ) = (b : ℤ) + vShift γ := by omega
      have hc'_int : (c' : ℤ) = (c₀ : ℤ) + wShift γ := by omega
      have hsum : a' + b' + c' = m + 1 := by omega
      have hfac_a := factorial_mul_eval_shiftedFactorialPoly (K := K) ha hsb.1 hsb.2.1
      have hfac_b := factorial_mul_eval_shiftedFactorialPoly (K := K) hb hsb.2.2.1 hsb.2.2.2.1
      rw [← hprod_denom a] at hfac_a; rw [← hprod_denom b] at hfac_b
      have hdesc1 :
          (descFactorialPoly (5 * (Polynomial.X + Polynomial.C (uShift γ : K)) +
              Polynomial.C ((3 * ((c₀ : ℤ) + wShift γ) : ℤ) : K)) γ.2.2.1).eval (a : K) =
          ((5 * a' + 3 * c').descFactorial γ.2.2.1 : K) := by
        refine eval_descFactorialPoly_nat _ _ _ _ ?_
        simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_ofNat,
          Polynomial.eval_X, Polynomial.eval_C]
        have h1 : 5 * ((a : ℤ) + uShift γ) + 3 * ((c₀ : ℤ) + wShift γ) =
            ((5 * a' + 3 * c' : ℕ) : ℤ) := by omega
        have h1K := congrArg (Int.cast (R := K)) h1
        push_cast at h1K ⊢; exact h1K
      have hdesc2 :
          (descFactorialPoly (4 * (Polynomial.X + Polynomial.C (vShift γ : K)) +
              Polynomial.C ((2 * ((c₀ : ℤ) + wShift γ) : ℤ) : K)) γ.2.2.2).eval (b : K) =
          ((4 * b' + 2 * c').descFactorial γ.2.2.2 : K) := by
        refine eval_descFactorialPoly_nat _ _ _ _ ?_
        simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_ofNat,
          Polynomial.eval_X, Polynomial.eval_C]
        have h2 : 4 * ((b : ℤ) + vShift γ) + 2 * ((c₀ : ℤ) + wShift γ) =
            ((4 * b' + 2 * c' : ℕ) : ℤ) := by omega
        have h2K := congrArg (Int.cast (R := K)) h2
        push_cast at h2K ⊢; exact h2K
      have hch_m1 : ((m + 1).choose c' * (m + 1 - c').choose a' : K) *
          (a'.factorial : K) * (b'.factorial : K) * (c'.factorial : K) =
          (m.factorial : K) * ((m : K) + 1) := by
        have h1 := choose_mul_choose_mul_factorials (m := m + 1) (c := c') (a := a')
          (by omega) (by omega)
        have hsub : m + 1 - c' - a' = b' := by omega
        rw [hsub, Nat.factorial_succ] at h1
        have h1K : (((m + 1).choose c' * (m + 1 - c').choose a' * a'.factorial * b'.factorial *
            c'.factorial : ℕ) : K) = (((m + 1) * m.factorial : ℕ) : K) := by exact_mod_cast h1
        push_cast at h1K; linear_combination h1K
      have hc'_ne : (c'.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero c')
      have hch_div : ((m + 1).choose c' * (m + 1 - c').choose a' : K) *
          (a'.factorial : K) * (b'.factorial : K) =
          (m.factorial : K) * ((m : K) + 1) * (c'.factorial : K)⁻¹ := by
        rw [← mul_inv_cancel_right₀ hc'_ne (((m + 1).choose c' * (m + 1 - c').choose a' : K) *
          (a'.factorial : K) * (b'.factorial : K)), hch_m1]
      rw [hdesc1, hdesc2, ← hfac_a, ← hfac_b, Nat.cast_mul, Nat.cast_mul]
      linear_combination
        ((c γ).eval (m : K) * (shiftedFactorialPoly K M (uShift γ)).eval (a : K) *
          (shiftedFactorialPoly K M (vShift γ)).eval (b : K) *
          ((5 * a' + 3 * c').descFactorial γ.2.2.1 : K) *
          ((4 * b' + 2 * c').descFactorial γ.2.2.2 : K)) * hch_div
    have hboth := congrArg (fun z : K ↦ ((a.factorial : K) * (denomPoly K M).eval (a : K)) *
      ((b.factorial : K) * (denomPoly K M).eval (b : K)) * z) hPm
    rw [hscale_lhs, hscale_eq] at hboth
    have hcancel := mul_left_cancel₀ hfac_m hboth.symm
    have hmeval : ((a : ℕ) : K) + ((b : ℕ) : K) + (c₀ : K) = (m : K) := by
      simp only [m, Nat.cast_add]
    simp only [F, Lsum, X0, X1, map_sub, map_mul, map_add, map_sum, map_one,
      eval_aeval_poly, MvPolynomial.eval_X, MvPolynomial.eval_C, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, hmeval]
    exact sub_eq_zero.mpr (by simpa only [mul_assoc] using hcancel)
  intro x y
  have hFeval := congrArg (MvPolynomial.eval ![x, y]) hF
  simp only [F, Lsum, X0, X1, map_sub, map_mul, map_add, map_sum, map_one, map_zero,
    eval_aeval_poly, MvPolynomial.eval_X, MvPolynomial.eval_C, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one] at hFeval
  simpa only [mul_assoc] using sub_eq_zero.mp hFeval

private lemma eval_desc_linear_zero (d : ℕ) (hd : d ≠ 0) (num : ℕ) (u c : ℤ) (r : ℕ)
    (hlo : (num : ℤ) ≤ (d : ℤ) * u + c) (hhi : (d : ℤ) * u + c - num < r) :
    (descFactorialPoly
      ((d : K[X]) * (Polynomial.X + Polynomial.C (u : K)) + Polynomial.C (c : K)) r).eval
      (-((num : K) / (d : K))) = 0 := by
  refine eval_descFactorialPoly_eq_zero_of_lt _ r ((d : ℤ) * u + c - num).toNat (by omega) _ ?_
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_natCast,
    Polynomial.eval_X, Polynomial.eval_C]
  have heqZ : ((((d : ℤ) * u + c - num).toNat : ℕ) : ℤ) = (d : ℤ) * u + c - num := by omega
  have heqK : ((((d : ℤ) * u + c - num).toNat : ℕ) : K) =
      (d : K) * (u : K) + (c : K) - (num : K) := by
    have := congrArg (Int.cast (R := K)) heqZ; push_cast at this; exact this
  have hdK : (d : K) ≠ 0 := Nat.cast_ne_zero.mpr hd
  rw [heqK]; field_simp [hdK]; ring

private lemma eval_neg_root_of_mem_ideal {poly : K[X]}
    (hmem : poly ∈ bernsteinSatoIdeal K (MvPolynomial (Fin 2) K) (defG K))
    {β : ℚ} (hβ : β ∈ deformedFourFiveExponents) :
    poly.eval (-(β : K)) = 0 := by
  have hpair : ∀ (i j : ℕ), 1 ≤ i → i ≤ 4 → 1 ≤ j → j ≤ 3 → ¬(i = 4 ∧ j = 3) →
      poly.eval (-(((i : ℚ) / 5 + (j : ℚ) / 4 : ℚ) : K)) = 0 := fun i j hi1 hi4 hj1 hj3 hne ↦ by
    obtain ⟨M, s, c, hid⟩ := poly_identity_of_mem_ideal hmem 0 (by omega)
    have h0 := hid (-((i : K) / ((5 : ℕ) : K))) (-((j : K) / ((4 : ℕ) : K)))
    rw [Finset.sum_eq_zero, mul_zero] at h0
    · have hd_i := eval_denomPoly_neg_div_ne_zero (K := K) M i 5 (by norm_num) (by omega)
      have hd_j := eval_denomPoly_neg_div_ne_zero (K := K) M j 4 (by norm_num) (by omega)
      have harg : -((i : K) / ((5 : ℕ) : K)) + -((j : K) / ((4 : ℕ) : K)) + ((0 : ℕ) : K) =
          -(((i : ℚ) / 5 + (j : ℚ) / 4 : ℚ) : K) := by push_cast; ring
      rw [harg] at h0
      exact (mul_eq_zero.mp h0).resolve_left (mul_ne_zero hd_i hd_j)
    · intro γ hγ
      rcases (Finset.mem_filter.mp hγ).2 with ⟨hm1, hm2, hm3, hm4⟩
      rcases (by omega : (i : ℤ) ≤ 5 * uShift γ + 3 * wShift γ ∨
          (j : ℤ) ≤ 4 * vShift γ + 2 * wShift γ) with hci | hcj
      · have hd1 := eval_desc_linear_zero (K := K) 5 (by norm_num) i (uShift γ)
          (3 * (((0 : ℕ) : ℤ) + wShift γ)) γ.2.2.1 (by omega) (by omega)
        rw [Nat.cast_ofNat (R := K[X])] at hd1
        rw [hd1, mul_zero, zero_mul]
      · have hd2 := eval_desc_linear_zero (K := K) 4 (by norm_num) j (vShift γ)
          (2 * (((0 : ℕ) : ℤ) + wShift γ)) γ.2.2.2 (by omega) (by omega)
        rw [Nat.cast_ofNat (R := K[X])] at hd2
        rw [hd2, mul_zero]
  have hneg1 : poly.eval (-(1 : K)) = 0 := by
    obtain ⟨M, _, _, hid⟩ := poly_identity_of_mem_ideal hmem 0 (by omega)
    have h0 := hid (-(((1 : ℕ) : K) / ((2 : ℕ) : K))) (-(((1 : ℕ) : K) / ((2 : ℕ) : K)))
    have hfac : -(((1 : ℕ) : K) / ((2 : ℕ) : K)) + -(((1 : ℕ) : K) / ((2 : ℕ) : K)) +
        ((0 : ℕ) : K) + 1 = 0 := by push_cast; ring
    have harg : -(((1 : ℕ) : K) / ((2 : ℕ) : K)) + -(((1 : ℕ) : K) / ((2 : ℕ) : K)) +
        ((0 : ℕ) : K) = -(1 : K) := by push_cast; ring
    rw [hfac, zero_mul, harg] at h0
    have hd := eval_denomPoly_neg_div_ne_zero (K := K) M 1 2 (by norm_num) (by decide)
    exact (mul_eq_zero.mp h0).resolve_left (mul_ne_zero hd hd)
  have h11_20 : poly.eval (-((11 / 20 : ℚ) : K)) = 0 := by
    obtain ⟨M, s, c, hid⟩ := poly_identity_of_mem_ideal hmem 1 (by omega)
    have h0 := hid (-(((4 : ℕ) : K) / ((5 : ℕ) : K))) (-(((3 : ℕ) : K) / ((4 : ℕ) : K)))
    rw [Finset.sum_eq_zero, mul_zero] at h0
    · have hd_4 := eval_denomPoly_neg_div_ne_zero (K := K) M 4 5 (by norm_num) (by decide)
      have hd_3 := eval_denomPoly_neg_div_ne_zero (K := K) M 3 4 (by norm_num) (by decide)
      have harg : -(((4 : ℕ) : K) / ((5 : ℕ) : K)) + -(((3 : ℕ) : K) / ((4 : ℕ) : K)) +
          ((1 : ℕ) : K) = -((11 / 20 : ℚ) : K) := by push_cast; ring
      rw [harg] at h0
      exact (mul_eq_zero.mp h0).resolve_left (mul_ne_zero hd_4 hd_3)
    · intro γ hγ
      rcases (Finset.mem_filter.mp hγ).2 with ⟨hm1, hm2, hm3, hm4⟩
      rcases (by omega : 1 ≤ 5 * uShift γ + 3 * wShift γ ∨
          1 ≤ 4 * vShift γ + 2 * wShift γ) with hci | hcj
      · have hd1 := eval_desc_linear_zero (K := K) 5 (by norm_num) 4 (uShift γ)
          (3 * (((1 : ℕ) : ℤ) + wShift γ)) γ.2.2.1 (by omega) (by omega)
        rw [Nat.cast_ofNat (R := K[X])] at hd1
        rw [hd1, mul_zero, zero_mul]
      · have hd2 := eval_desc_linear_zero (K := K) 4 (by norm_num) 3 (vShift γ)
          (2 * (((1 : ℕ) : ℤ) + wShift γ)) γ.2.2.2 (by omega) (by omega)
        rw [Nat.cast_ofNat (R := K[X])] at hd2
        rw [hd2, mul_zero]
  have hpair_eq : ∀ (i j : ℕ) (q : ℚ), 1 ≤ i → i ≤ 4 → 1 ≤ j → j ≤ 3 → ¬(i = 4 ∧ j = 3) →
      (i : ℚ) / 5 + (j : ℚ) / 4 = q → poly.eval (-(q : K)) = 0 := fun i j q h1 h2 h3 h4 h5 hq ↦ by
    rw [← hq]; exact hpair i j h1 h2 h3 h4 h5
  simp only [deformedFourFiveExponents_def, List.mem_cons, List.not_mem_nil, or_false] at hβ
  rcases hβ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hpair_eq 1 1 _ (by omega) (by omega) (by omega) (by omega) (by omega) (by norm_num)
  · exact h11_20
  · exact hpair_eq 2 1 _ (by omega) (by omega) (by omega) (by omega) (by omega) (by norm_num)
  · exact hpair_eq 1 2 _ (by omega) (by omega) (by omega) (by omega) (by omega) (by norm_num)
  · exact hpair_eq 3 1 _ (by omega) (by omega) (by omega) (by omega) (by omega) (by norm_num)
  · exact hpair_eq 2 2 _ (by omega) (by omega) (by omega) (by omega) (by omega) (by norm_num)
  · exact hpair_eq 1 3 _ (by omega) (by omega) (by omega) (by omega) (by omega) (by norm_num)
  · simpa using hneg1
  · exact hpair_eq 4 1 _ (by omega) (by omega) (by omega) (by omega) (by omega) (by norm_num)
  · exact hpair_eq 3 2 _ (by omega) (by omega) (by omega) (by omega) (by omega) (by norm_num)
  · exact hpair_eq 2 3 _ (by omega) (by omega) (by omega) (by omega) (by omega) (by norm_num)
  · exact hpair_eq 4 2 _ (by omega) (by omega) (by omega) (by omega) (by omega) (by norm_num)
  · exact hpair_eq 3 3 _ (by omega) (by omega) (by omega) (by omega) (by omega) (by norm_num)

end LowerBound

/-! ### 4. Main theorem -/

/-- **Yano's Bernstein–Sato polynomial of the semi-quasihomogeneous deformation
`x^5 + x^3 y^2 + y^4`**: over any characteristic-zero field `K`, the Bernstein–Sato polynomial of
`g = x^5 + x^3 y^2 + y^4` in `K[x, y]` equals
`∏ β ∈ deformedFourFiveExponents, (X + C β)`. Proved unconditionally under standard Lean axioms. -/
theorem bernsteinSatoPolynomial_deformed_four_five
    (K : Type u) [Field K] [CharZero K] :
    bernsteinSatoPolynomial K (MvPolynomial (Fin 2) K)
        (MvPolynomial.X 0 ^ 5 + MvPolynomial.X 0 ^ 3 * MvPolynomial.X 1 ^ 2 +
          MvPolynomial.X 1 ^ 4) =
      (deformedFourFiveExponents.map fun β : ℚ ↦ Polynomial.X + Polynomial.C (β : K)).prod := by
  let q : K[X] :=
    (deformedFourFiveExponents.map fun β : ℚ ↦ Polynomial.X + Polynomial.C (β : K)).prod
  have hnodup : deformedFourFiveExponents.Nodup := by
    simp only [deformedFourFiveExponents_def, List.nodup_cons, List.mem_cons, List.not_mem_nil,
      or_false, not_or]; norm_num
  have hq_eq : q = ∏ β ∈ deformedFourFiveExponents.toFinset,
      (Polynomial.X + Polynomial.C (β : K)) := by
    rw [List.prod_toFinset _ hnodup]
  have hmonic : q.Monic := by
    rw [hq_eq]
    exact Polynomial.monic_prod_of_monic _ _ fun β _ ↦ Polynomial.monic_X_add_C _
  have hspan : Ideal.span {q} =
      bernsteinSatoIdeal K (MvPolynomial (Fin 2) K) (defG K) := by
    refine le_antisymm ?_ ?_
    · rw [Ideal.span_singleton_le_iff_mem]
      exact prod_deformed_mem_bernsteinSatoIdeal
    · intro poly hpoly
      rw [Ideal.mem_span_singleton, hq_eq]
      exact prod_X_add_C_dvd_of_eval_neg_eq_zero deformedFourFiveExponents.toFinset fun β hβ ↦
        eval_neg_root_of_mem_ideal hpoly (List.mem_toFinset.mp hβ)
  exact (eq_bernsteinSatoPolynomial_of_monic_of_span hmonic hspan).symm

end PaperLib.DifferentialOperator

end
