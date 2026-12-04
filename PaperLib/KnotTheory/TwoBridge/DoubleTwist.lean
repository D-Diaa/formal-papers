module

public import PaperLib.KnotTheory.Hyperbolic.Riley
public import Mathlib.GroupTheory.PresentedGroup
public import Mathlib.RingTheory.Polynomial.Chebyshev

import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group
import Mathlib.Tactic.LinearCombination

/-!
# Double-Twist Knot Groups and Riley Polynomials

General theory of double-twist knot groups $G(J(k, 2n))$ ($k \in \mathbb{N}$, $n \in \mathbb{Z}$)
and their $\mathrm{SL}_2$ Riley representations:

1. **Cayley–Hamilton power expansion in $\mathrm{SL}_2(R)$**: integer power formulas
   $V^l = S_{l-1}(\mathrm{tr}\,V) V - S_{l-2}(\mathrm{tr}\,V) I$ and
   $V^l = S_l(\mathrm{tr}\,V) I - S_{l-1}(\mathrm{tr}\,V) V^{-1}$ in terms of second-kind
   Chebyshev polynomials `Polynomial.Chebyshev.S`.
2. **Double-twist knot group presentation**: two-generator Wirtinger presentation
   $G(J(k, 2n)) = \langle a, b \mid w^n a = b w^n \rangle$, universal property (`mk`, `genA`,
   `genB`, `rel_eq`, `lift`, `hom_ext`, `map_mk`, `lift_mk`), specialization of the longitude word
   $w$ for even $k = 2m$ and odd $k = 2m + 1$, and reducibility characterization on generators.
3. **Matrix expansion and Riley polynomial**: explicit $2 \times 2$ matrix formulas for $\rho(w)$
   under the Riley assignment $\rho(a) = G(M)$, $\rho(b) = H(M, 2 - y)$, trace polynomial
   $z = \mathrm{tr}\,\rho(w)$, auxiliary factor $t$, the representation criterion
   $\rho(w)^n \rho(a) = \rho(b) \rho(w)^n \iff R_{J(k, 2n)}(M + M^{-1}, y) = 0$, and the
   canonical Riley homomorphism `rileyDoubleTwistRep`.

See `PaperLib.KnotTheory.TwoBridge.DoubleTwistParabolic` for Riley normal-form conjugation,
parabolic representation theory, and non-injectivity for the trefoil group.

## Main declarations

- `KnotTheory.TwoBridge.sl2_zpow_eq_chebyshevS_mul_sub`,
  `KnotTheory.TwoBridge.sl2_zpow_eq_chebyshevS_sub_inv`.
- `KnotTheory.TwoBridge.doubleTwistWord`, `KnotTheory.TwoBridge.doubleTwistWord_even`,
  `KnotTheory.TwoBridge.doubleTwistWord_odd`, `KnotTheory.TwoBridge.doubleTwistWord_odd_eq`,
  `KnotTheory.TwoBridge.doubleTwistRel`, `KnotTheory.TwoBridge.DoubleTwistGroup`,
  `KnotTheory.TwoBridge.DoubleTwistGroup.instGroup`,
  `KnotTheory.TwoBridge.DoubleTwistGroup.mk`, `KnotTheory.TwoBridge.DoubleTwistGroup.genA`,
  `KnotTheory.TwoBridge.DoubleTwistGroup.genB`, `KnotTheory.TwoBridge.DoubleTwistGroup.rel_eq`,
  `KnotTheory.TwoBridge.DoubleTwistGroup.genA_conjugate_genB`,
  `KnotTheory.TwoBridge.DoubleTwistGroup.lift`, `KnotTheory.TwoBridge.DoubleTwistGroup.hom_ext`,
  `KnotTheory.TwoBridge.DoubleTwistGroup.instNontrivial`,
  `KnotTheory.TwoBridge.doubleTwistRel_ker_iff`,
  `KnotTheory.TwoBridge.isReducibleSL2Rep_doubleTwistGroup_iff`.
- `KnotTheory.TwoBridge.rileyRep_doubleTwistWord_even`,
  `KnotTheory.TwoBridge.rileyRep_doubleTwistWord_odd`,
  `KnotTheory.TwoBridge.rileyTraceZ`, `KnotTheory.TwoBridge.rileyFactorT`,
  `KnotTheory.TwoBridge.rileyPoly`, `KnotTheory.TwoBridge.trace_rileyRep_doubleTwistWord`,
  `KnotTheory.TwoBridge.rileyRep_doubleTwistRel_iff`,
  `KnotTheory.TwoBridge.rileyDoubleTwistRep`.
-/

public section

open PaperLib.KnotTheory Polynomial Matrix
open scoped commutatorElement MatrixGroups

namespace KnotTheory.TwoBridge

/-! ### 1. Cayley–Hamilton Power Expansion in $\mathrm{SL}_2(R)$ -/

section SL2Expand

variable {R : Type*} [CommRing R]

private lemma sl2_sq_eq_trace_smul_sub_one (V : SL(2, R)) :
    (V : Matrix (Fin 2) (Fin 2) R) * (V : Matrix (Fin 2) (Fin 2) R) =
      (V : Matrix (Fin 2) (Fin 2) R).trace • (V : Matrix (Fin 2) (Fin 2) R) - 1 := by
  have hdet := V.2
  rw [Matrix.det_fin_two] at hdet
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Matrix.mul_apply, Fin.sum_univ_two, Matrix.sub_apply,
      Matrix.smul_apply, Matrix.one_apply, Matrix.trace_fin_two, smul_eq_mul, ↓reduceIte,
      zero_ne_one, one_ne_zero]
  · linear_combination -hdet
  · ring
  · ring
  · linear_combination -hdet

private lemma sl2_add_inv_eq_trace_smul (V : SL(2, R)) :
    (V : Matrix (Fin 2) (Fin 2) R) + ((V⁻¹ : SL(2, R)) : Matrix (Fin 2) (Fin 2) R) =
      (V : Matrix (Fin 2) (Fin 2) R).trace • (1 : Matrix (Fin 2) (Fin 2) R) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Matrix.add_apply, Matrix.SpecialLinearGroup.coe_inv,
      Matrix.adjugate_fin_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.smul_apply, Matrix.one_apply, Matrix.trace_fin_two, smul_eq_mul, ↓reduceIte,
      zero_ne_one, one_ne_zero] <;> ring

/-- Cayley–Hamilton power expansion in $\mathrm{SL}_2(R)$: for every $V \in \mathrm{SL}_2(R)$ with
$v = \mathrm{tr}\,V$ and every $l \in \mathbb{Z}$, $V^l = S_{l-1}(v) V - S_{l-2}(v) I$. -/
theorem sl2_zpow_eq_chebyshevS_mul_sub (V : SL(2, R)) (l : ℤ) :
    ((V ^ l : SL(2, R)) : Matrix (Fin 2) (Fin 2) R) =
      (Polynomial.Chebyshev.S R (l - 1)).eval (V : Matrix (Fin 2) (Fin 2) R).trace •
          (V : Matrix (Fin 2) (Fin 2) R) -
        (Polynomial.Chebyshev.S R (l - 2)).eval (V : Matrix (Fin 2) (Fin 2) R).trace •
          (1 : Matrix (Fin 2) (Fin 2) R) := by
  let v := (V : Matrix (Fin 2) (Fin 2) R).trace
  have hsq : (V : Matrix (Fin 2) (Fin 2) R) * (V : Matrix (Fin 2) (Fin 2) R) =
      v • (V : Matrix (Fin 2) (Fin 2) R) - 1 := sl2_sq_eq_trace_smul_sub_one V
  have hinv_eq : ((V⁻¹ : SL(2, R)) : Matrix (Fin 2) (Fin 2) R) =
      v • (1 : Matrix (Fin 2) (Fin 2) R) - (V : Matrix (Fin 2) (Fin 2) R) :=
    eq_sub_of_add_eq' (sl2_add_inv_eq_trace_smul V)
  induction l using Polynomial.Chebyshev.induct with
  | zero =>
    have hm2 : Polynomial.Chebyshev.S R (-2) = -1 := by
      simp
    simp [hm2]
  | one =>
    simp
  | add_two n ih1 _ =>
    have hpow : (V ^ ((n : ℤ) + 2) : SL(2, R)) = V ^ ((n : ℤ) + 1) * V := by
      have ha : (n : ℤ) + 2 = ((n : ℤ) + 1) + 1 := by ring
      rw [ha, zpow_add_one]
    have hrec : (Polynomial.Chebyshev.S R ((n : ℤ) + 1)).eval v =
        v * (Polynomial.Chebyshev.S R (n : ℤ)).eval v -
          (Polynomial.Chebyshev.S R ((n : ℤ) - 1)).eval v := by
      have h := congr_arg (fun p : R[X] ↦ p.eval v)
        (Polynomial.Chebyshev.S_add_two R ((n : ℤ) - 1))
      have ha : (n : ℤ) - 1 + 2 = (n : ℤ) + 1 := by ring
      rw [ha, sub_add_cancel] at h
      simpa only [eval_sub, eval_mul, eval_X] using h
    rw [hpow, Matrix.SpecialLinearGroup.coe_mul, ih1]
    have hn1 : (n : ℤ) + 1 - 1 = (n : ℤ) := by ring
    have hn2 : (n : ℤ) + 1 - 2 = (n : ℤ) - 1 := by ring
    have hn3 : (n : ℤ) + 2 - 1 = (n : ℤ) + 1 := by ring
    have hn4 : (n : ℤ) + 2 - 2 = (n : ℤ) := by ring
    rw [hn1, hn2, hn3, hn4, sub_mul, smul_mul_assoc, smul_mul_assoc, hsq, one_mul, hrec]
    module
  | neg_add_one n ih1 _ =>
    have hpow : (V ^ (-(n : ℤ) - 1) : SL(2, R)) = V ^ (-(n : ℤ)) * V⁻¹ := by
      rw [sub_eq_add_neg, zpow_add, zpow_neg_one]
    have hrec : (Polynomial.Chebyshev.S R (-(n : ℤ) - 3)).eval v =
        v * (Polynomial.Chebyshev.S R (-(n : ℤ) - 2)).eval v -
          (Polynomial.Chebyshev.S R (-(n : ℤ) - 1)).eval v := by
      have h := congr_arg (fun p : R[X] ↦ p.eval v)
        (Polynomial.Chebyshev.S_sub_one R (-(n : ℤ) - 2))
      have ha1 : -(n : ℤ) - 2 - 1 = -(n : ℤ) - 3 := by ring
      have ha2 : -(n : ℤ) - 2 + 1 = -(n : ℤ) - 1 := by ring
      rw [ha1, ha2] at h
      simpa only [eval_sub, eval_mul, eval_X] using h
    have hvv :
        (V : Matrix (Fin 2) (Fin 2) R) * ((V⁻¹ : SL(2, R)) : Matrix (Fin 2) (Fin 2) R) = 1 := by
      rw [← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel, Matrix.SpecialLinearGroup.coe_one]
    rw [hpow, Matrix.SpecialLinearGroup.coe_mul, ih1]
    have hn1 : -(n : ℤ) - 1 - 1 = -(n : ℤ) - 2 := by ring
    have hn2 : -(n : ℤ) - 1 - 2 = -(n : ℤ) - 3 := by ring
    rw [hn1, hn2, sub_mul, smul_mul_assoc, smul_mul_assoc, hvv, one_mul, hinv_eq, hrec]
    module

/-- Inverse Cayley–Hamilton power expansion in $\mathrm{SL}_2(R)$: for every
$V \in \mathrm{SL}_2(R)$ with $v = \mathrm{tr}\,V$ and every $l \in \mathbb{Z}$,
$V^l = S_l(v) I - S_{l-1}(v) V^{-1}$. -/
theorem sl2_zpow_eq_chebyshevS_sub_inv (V : SL(2, R)) (l : ℤ) :
    ((V ^ l : SL(2, R)) : Matrix (Fin 2) (Fin 2) R) =
      (Polynomial.Chebyshev.S R l).eval (V : Matrix (Fin 2) (Fin 2) R).trace •
          (1 : Matrix (Fin 2) (Fin 2) R) -
        (Polynomial.Chebyshev.S R (l - 1)).eval (V : Matrix (Fin 2) (Fin 2) R).trace •
          ((V⁻¹ : SL(2, R)) : Matrix (Fin 2) (Fin 2) R) := by
  let v := (V : Matrix (Fin 2) (Fin 2) R).trace
  have hinv_eq : ((V⁻¹ : SL(2, R)) : Matrix (Fin 2) (Fin 2) R) =
      v • (1 : Matrix (Fin 2) (Fin 2) R) - (V : Matrix (Fin 2) (Fin 2) R) :=
    eq_sub_of_add_eq' (sl2_add_inv_eq_trace_smul V)
  have hrec : (Polynomial.Chebyshev.S R l).eval v =
      v * (Polynomial.Chebyshev.S R (l - 1)).eval v -
        (Polynomial.Chebyshev.S R (l - 2)).eval v := by
    have h := congr_arg (fun p : R[X] ↦ p.eval v) (Polynomial.Chebyshev.S_add_two R (l - 2))
    have ha1 : l - 2 + 2 = l := by ring
    have ha2 : l - 2 + 1 = l - 1 := by ring
    rw [ha1, ha2] at h
    simpa only [eval_sub, eval_mul, eval_X] using h
  rw [sl2_zpow_eq_chebyshevS_mul_sub V l]
  dsimp only [v] at hinv_eq hrec ⊢
  rw [hinv_eq, hrec]
  module

end SL2Expand

/-! ### 2. Double-Twist Knot Group Presentation $G(J(k, 2n))$ -/

section DoubleTwistPresentation

/-- Longitude word $w \in F_2$ in the two-bridge presentation
$G(J(k, 2n)) = \langle a, b \mid w^n a = b w^n \rangle$, with $a = x_0$ and $b = x_1$. -/
def doubleTwistWord (k : ℕ) : FreeGroup (Fin 2) :=
  let a : FreeGroup (Fin 2) := FreeGroup.of 0
  let b : FreeGroup (Fin 2) := FreeGroup.of 1
  let m := k / 2
  if k % 2 = 0 then
    (b * a⁻¹) ^ m * (b⁻¹ * a) ^ m
  else
    (b * a⁻¹) ^ m * b * (a * b⁻¹) ^ m * a

/-- Definitional unfolding of `doubleTwistWord`. -/
lemma doubleTwistWord_def (k : ℕ) :
    doubleTwistWord k =
      let a : FreeGroup (Fin 2) := FreeGroup.of 0
      let b : FreeGroup (Fin 2) := FreeGroup.of 1
      let m := k / 2
      if k % 2 = 0 then
        (b * a⁻¹) ^ m * (b⁻¹ * a) ^ m
      else
        (b * a⁻¹) ^ m * b * (a * b⁻¹) ^ m * a := by
  rw [doubleTwistWord]

/-- Even-index specialization $w = (b a^{-1})^m (b^{-1} a)^m$ for $k = 2m$. -/
@[simp, grind =]
lemma doubleTwistWord_even (m : ℕ) :
    doubleTwistWord (2 * m) =
      (FreeGroup.of 1 * (FreeGroup.of 0)⁻¹) ^ m * ((FreeGroup.of 1)⁻¹ * FreeGroup.of 0) ^ m := by
  simp [doubleTwistWord]

/-- Odd-index specialization $w = (b a^{-1})^m b (a b^{-1})^m a$ for $k = 2m + 1$. -/
@[simp, grind =]
lemma doubleTwistWord_odd (m : ℕ) :
    doubleTwistWord (2 * m + 1) =
      (FreeGroup.of 1 * (FreeGroup.of 0)⁻¹) ^ m * FreeGroup.of 1 *
        (FreeGroup.of 0 * (FreeGroup.of 1)⁻¹) ^ m * FreeGroup.of 0 := by
  have hdiv : (2 * m + 1) / 2 = m := by omega
  simp [doubleTwistWord, hdiv]

private lemma group_mul_pow_mul_eq {G : Type*} [Group G] (a b : G) (m : ℕ) :
    b * (a * b⁻¹) ^ m * a = b * a * (b⁻¹ * a) ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    calc
      b * (a * b⁻¹) ^ (m + 1) * a
        = (b * (a * b⁻¹) ^ m * a) * (b⁻¹ * a) := by
          rw [pow_succ]; group
      _ = (b * a * (b⁻¹ * a) ^ m) * (b⁻¹ * a) := by rw [ih]
      _ = b * a * (b⁻¹ * a) ^ (m + 1) := by rw [pow_succ, mul_assoc]

/-- Alternative odd-index form $w = (b a^{-1})^m b a (b^{-1} a)^m$ for $k = 2m + 1$. -/
theorem doubleTwistWord_odd_eq (m : ℕ) :
    doubleTwistWord (2 * m + 1) =
      (FreeGroup.of 1 * (FreeGroup.of 0)⁻¹) ^ m * FreeGroup.of 1 * FreeGroup.of 0 *
        ((FreeGroup.of 1)⁻¹ * FreeGroup.of 0) ^ m := by
  rw [doubleTwistWord_odd]
  have h := group_mul_pow_mul_eq (FreeGroup.of (0 : Fin 2)) (FreeGroup.of (1 : Fin 2)) m
  calc
    (FreeGroup.of (1 : Fin 2) * (FreeGroup.of 0)⁻¹) ^ m * FreeGroup.of 1 *
        (FreeGroup.of 0 * (FreeGroup.of 1)⁻¹) ^ m * FreeGroup.of 0
      = (FreeGroup.of 1 * (FreeGroup.of 0)⁻¹) ^ m *
          (FreeGroup.of 1 * (FreeGroup.of 0 * (FreeGroup.of 1)⁻¹) ^ m * FreeGroup.of 0) := by
        simp only [mul_assoc]
    _ = (FreeGroup.of 1 * (FreeGroup.of 0)⁻¹) ^ m *
          (FreeGroup.of 1 * FreeGroup.of 0 * ((FreeGroup.of 1)⁻¹ * FreeGroup.of 0) ^ m) := by
        rw [h]
    _ = (FreeGroup.of 1 * (FreeGroup.of 0)⁻¹) ^ m * FreeGroup.of 1 * FreeGroup.of 0 *
          ((FreeGroup.of 1)⁻¹ * FreeGroup.of 0) ^ m := by
        simp only [mul_assoc]

/-- Defining relator $w^n a (b w^n)^{-1} \in F_2$ of the double-twist knot group $G(J(k, 2n))$. -/
def doubleTwistRel (k : ℕ) (n : ℤ) : FreeGroup (Fin 2) :=
  doubleTwistWord k ^ n * FreeGroup.of 0 * (FreeGroup.of 1 * doubleTwistWord k ^ n)⁻¹

/-- Definitional unfolding of `doubleTwistRel`. -/
lemma doubleTwistRel_def (k : ℕ) (n : ℤ) :
    doubleTwistRel k n =
      doubleTwistWord k ^ n * FreeGroup.of 0 * (FreeGroup.of 1 * doubleTwistWord k ^ n)⁻¹ := by
  rw [doubleTwistRel]

/-- Two-generator knot group $G(J(k, 2n)) = \langle a, b \mid w^n a = b w^n \rangle$. -/
@[expose] def DoubleTwistGroup (k : ℕ) (n : ℤ) : Type :=
  PresentedGroup ({doubleTwistRel k n} : Set (FreeGroup (Fin 2)))

/-- Definitional unfolding of `DoubleTwistGroup`. -/
lemma doubleTwistGroup_def (k : ℕ) (n : ℤ) :
    DoubleTwistGroup k n = PresentedGroup ({doubleTwistRel k n} : Set (FreeGroup (Fin 2))) := rfl

namespace DoubleTwistGroup

/-- Group structure on `KnotTheory.TwoBridge.DoubleTwistGroup`. -/
instance instGroup (k : ℕ) (n : ℤ) : Group (DoubleTwistGroup k n) :=
  inferInstanceAs (Group (PresentedGroup ({doubleTwistRel k n} : Set (FreeGroup (Fin 2)))))

/-- Canonical quotient homomorphism $F_2 \twoheadrightarrow G(J(k, 2n))$. -/
def mk (k : ℕ) (n : ℤ) : FreeGroup (Fin 2) →* DoubleTwistGroup k n :=
  PresentedGroup.mk ({doubleTwistRel k n} : Set (FreeGroup (Fin 2)))

/-- Definitional unfolding of `DoubleTwistGroup.mk`. -/
lemma mk_def (k : ℕ) (n : ℤ) :
    mk k n = PresentedGroup.mk ({doubleTwistRel k n} : Set (FreeGroup (Fin 2))) := by rw [mk]

/-- Surjectivity of `DoubleTwistGroup.mk`. -/
lemma mk_surjective (k : ℕ) (n : ℤ) : Function.Surjective (mk k n) :=
  PresentedGroup.mk_surjective _

/-- First meridian generator $a = \bar{x}_0 \in G(J(k, 2n))$. -/
def genA (k : ℕ) (n : ℤ) : DoubleTwistGroup k n :=
  PresentedGroup.of (rels := ({doubleTwistRel k n} : Set (FreeGroup (Fin 2)))) (0 : Fin 2)

/-- Definitional unfolding of `DoubleTwistGroup.genA`. -/
lemma genA_def (k : ℕ) (n : ℤ) :
    genA k n =
      PresentedGroup.of (rels := ({doubleTwistRel k n} : Set (FreeGroup (Fin 2)))) 0 := by
  rw [genA]

/-- Second meridian generator $b = \bar{x}_1 \in G(J(k, 2n))$. -/
def genB (k : ℕ) (n : ℤ) : DoubleTwistGroup k n :=
  PresentedGroup.of (rels := ({doubleTwistRel k n} : Set (FreeGroup (Fin 2)))) (1 : Fin 2)

/-- Definitional unfolding of `DoubleTwistGroup.genB`. -/
lemma genB_def (k : ℕ) (n : ℤ) :
    genB k n =
      PresentedGroup.of (rels := ({doubleTwistRel k n} : Set (FreeGroup (Fin 2)))) 1 := by
  rw [genB]

@[simp, grind =] lemma mk_of_zero (k : ℕ) (n : ℤ) :
    mk k n (FreeGroup.of (0 : Fin 2)) = genA k n := by
  rw [mk, genA, PresentedGroup.of]; rfl

@[simp, grind =] lemma mk_of_one (k : ℕ) (n : ℤ) :
    mk k n (FreeGroup.of (1 : Fin 2)) = genB k n := by
  rw [mk, genB, PresentedGroup.of]; rfl

/-- Defining Wirtinger relation $\bar{w}^n a = b \bar{w}^n$ in `DoubleTwistGroup k n`. -/
theorem rel_eq (k : ℕ) (n : ℤ) :
    mk k n (doubleTwistWord k) ^ n * genA k n = genB k n * mk k n (doubleTwistWord k) ^ n := by
  have h : PresentedGroup.mk ({doubleTwistRel k n} : Set (FreeGroup (Fin 2)))
      (doubleTwistRel k n) = 1 :=
    PresentedGroup.one_of_mem rfl
  rw [doubleTwistRel_def, map_mul, map_mul, map_inv, map_mul, map_zpow] at h
  change mk k n (doubleTwistWord k) ^ n * mk k n (FreeGroup.of 0) *
    (mk k n (FreeGroup.of 1) * mk k n (doubleTwistWord k) ^ n)⁻¹ = 1 at h
  rw [mk_of_zero, mk_of_one] at h
  exact mul_inv_eq_one.mp h

/-- In `DoubleTwistGroup k n`, the second generator $b$ is conjugate to $a$:
$b = \bar{w}^n a \bar{w}^{-n}$. -/
theorem genA_conjugate_genB (k : ℕ) (n : ℤ) :
    genB k n = mk k n (doubleTwistWord k) ^ n * genA k n * (mk k n (doubleTwistWord k) ^ n)⁻¹ := by
  rw [rel_eq, mul_inv_cancel_right]

private lemma lift_rels {G : Type*} [Group G] {k : ℕ} {n : ℤ} {gA gB : G}
    (hrel : FreeGroup.lift ![gA, gB] (doubleTwistWord k) ^ n * gA =
      gB * FreeGroup.lift ![gA, gB] (doubleTwistWord k) ^ n)
    (r : FreeGroup (Fin 2)) (hr : r ∈ ({doubleTwistRel k n} : Set (FreeGroup (Fin 2)))) :
    FreeGroup.lift ![gA, gB] r = 1 := by
  rcases Set.mem_singleton_iff.mp hr with rfl
  rw [doubleTwistRel, map_mul, map_mul, map_inv, map_mul, map_zpow]
  simp only [FreeGroup.lift_apply_of, Matrix.cons_val_zero, Matrix.cons_val_one]
  exact mul_inv_eq_one.mpr hrel

/-- Universal homomorphism out of `DoubleTwistGroup k n` determined by images `(gA, gB)`
satisfying $W^n g_A = g_B W^n$. -/
def lift {G : Type*} [Group G] {k : ℕ} {n : ℤ} (gA gB : G)
    (hrel : FreeGroup.lift ![gA, gB] (doubleTwistWord k) ^ n * gA =
      gB * FreeGroup.lift ![gA, gB] (doubleTwistWord k) ^ n) :
    DoubleTwistGroup k n →* G :=
  PresentedGroup.toGroup (rels := ({doubleTwistRel k n} : Set (FreeGroup (Fin 2))))
    (lift_rels hrel)

@[simp, grind =] lemma lift_genA {G : Type*} [Group G] {k : ℕ} {n : ℤ} (gA gB : G)
    (hrel : FreeGroup.lift ![gA, gB] (doubleTwistWord k) ^ n * gA =
      gB * FreeGroup.lift ![gA, gB] (doubleTwistWord k) ^ n) :
    lift gA gB hrel (genA k n) = gA :=
  PresentedGroup.toGroup.of (rels := ({doubleTwistRel k n} : Set (FreeGroup (Fin 2))))
    (lift_rels hrel) (x := (0 : Fin 2))

@[simp, grind =] lemma lift_genB {G : Type*} [Group G] {k : ℕ} {n : ℤ} (gA gB : G)
    (hrel : FreeGroup.lift ![gA, gB] (doubleTwistWord k) ^ n * gA =
      gB * FreeGroup.lift ![gA, gB] (doubleTwistWord k) ^ n) :
    lift gA gB hrel (genB k n) = gB :=
  PresentedGroup.toGroup.of (rels := ({doubleTwistRel k n} : Set (FreeGroup (Fin 2))))
    (lift_rels hrel) (x := (1 : Fin 2))

/-- Extensionality for group homomorphisms out of `DoubleTwistGroup k n`. -/
@[ext] lemma hom_ext {G : Type*} [Group G] {k : ℕ} {n : ℤ} {f g : DoubleTwistGroup k n →* G}
    (hA : f (genA k n) = g (genA k n)) (hB : f (genB k n) = g (genB k n)) : f = g :=
  PresentedGroup.ext (rels := ({doubleTwistRel k n} : Set (FreeGroup (Fin 2)))) fun i ↦ by
    fin_cases i <;> assumption

/-- Any homomorphism out of `DoubleTwistGroup k n` pulls back along `mk k n` to the free-group
lift of its values on `genA` and `genB`. -/
lemma map_mk {G : Type*} [Group G] {k : ℕ} {n : ℤ} (ρ : DoubleTwistGroup k n →* G)
    (w : FreeGroup (Fin 2)) :
    ρ (mk k n w) = FreeGroup.lift ![ρ (genA k n), ρ (genB k n)] w :=
  DFunLike.congr_fun
    (FreeGroup.ext_hom (ρ.comp (mk k n)) _ fun i ↦ by
      fin_cases i <;> simp [FreeGroup.lift_apply_of]) w

@[simp, grind =] lemma lift_mk {G : Type*} [Group G] {k : ℕ} {n : ℤ} (gA gB : G)
    (hrel : FreeGroup.lift ![gA, gB] (doubleTwistWord k) ^ n * gA =
      gB * FreeGroup.lift ![gA, gB] (doubleTwistWord k) ^ n)
    (w : FreeGroup (Fin 2)) :
    lift gA gB hrel (mk k n w) = FreeGroup.lift ![gA, gB] w := by
  rw [map_mk, lift_genA, lift_genB]

/-- Every double-twist group `DoubleTwistGroup k n` is nontrivial (via its abelianization
surjection onto $\mathbb{Z}$ sending $a, b \mapsto 1$). -/
instance instNontrivial (k : ℕ) (n : ℤ) : Nontrivial (DoubleTwistGroup k n) := by
  let φ : DoubleTwistGroup k n →* Multiplicative ℤ :=
    lift (Multiplicative.ofAdd (1 : ℤ)) (Multiplicative.ofAdd 1) (mul_comm _ _)
  exact ⟨⟨genA k n, 1, fun h ↦ by
    simpa [φ] using congr_arg (Multiplicative.toAdd ∘ φ) h⟩⟩

end DoubleTwistGroup

/-- A free-group homomorphism $F_2 \to G$ descends to `DoubleTwistGroup k n` if and only if
$\rho(w)^n \rho(a) = \rho(b) \rho(w)^n$. -/
theorem doubleTwistRel_ker_iff {G : Type*} [Group G] (k : ℕ) (n : ℤ)
    (ρ : FreeGroup (Fin 2) →* G) :
    doubleTwistRel k n ∈ MonoidHom.ker ρ ↔
      ρ (doubleTwistWord k) ^ n * ρ (FreeGroup.of 0) =
        ρ (FreeGroup.of 1) * ρ (doubleTwistWord k) ^ n := by
  rw [MonoidHom.mem_ker, doubleTwistRel, map_mul, map_mul, map_inv, map_mul, map_zpow,
    mul_inv_eq_one]

/-- An $\mathrm{SL}_2(F)$-representation of `DoubleTwistGroup k n` is reducible if and only if
the images of the two meridian generators share an eigenvector. -/
theorem isReducibleSL2Rep_doubleTwistGroup_iff {F : Type*} [Field F] (k : ℕ) (n : ℤ)
    (ρ : DoubleTwistGroup k n →* SL(2, F)) :
    Riley.IsReducibleSL2Rep ρ ↔
      Riley.IsReducibleSL2Family
        ![ρ (DoubleTwistGroup.genA k n), ρ (DoubleTwistGroup.genB k n)] := by
  constructor
  · intro h
    rcases Riley.isReducibleSL2Rep_iff.mp h with ⟨v, hv, heig⟩
    rw [Riley.isReducibleSL2Family_iff]
    exact ⟨v, hv, fun i ↦ by
      fin_cases i <;>
        [simpa using heig (DoubleTwistGroup.genA k n);
         simpa using heig (DoubleTwistGroup.genB k n)]⟩
  · intro hfam
    rcases Riley.isReducibleSL2Rep_iff.mp
        ((Riley.isReducibleSL2Rep_freeGroup_lift_iff
          ![ρ (DoubleTwistGroup.genA k n), ρ (DoubleTwistGroup.genB k n)]).mpr hfam) with
      ⟨v, hv, heig⟩
    rw [Riley.isReducibleSL2Rep_iff]
    exact ⟨v, hv, fun γ ↦ by
      rcases DoubleTwistGroup.mk_surjective k n γ with ⟨w, rfl⟩
      rw [DoubleTwistGroup.map_mk]
      exact heig w⟩

end DoubleTwistPresentation

/-! ### 3. Matrix Expansion of $\rho(w)$ and the Riley Polynomial -/

section RileyPolynomial

open PaperLib.KnotTheory.Riley

variable {R : Type*} [CommRing R]

private lemma coe_rileyG_inv (M : Rˣ) :
    (((rileyG M)⁻¹ : SL(2, R)) : Matrix (Fin 2) (Fin 2) R) =
      Matrix.of ![![(↑M⁻¹ : R), -1], ![0, (M : R)]] := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two_of, coe_rileyG]

private lemma coe_rileyH_inv (M : Rˣ) (s : R) :
    (((rileyH M s)⁻¹ : SL(2, R)) : Matrix (Fin 2) (Fin 2) R) =
      Matrix.of ![![(↑M⁻¹ : R), 0], ![-s, (M : R)]] := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two_of, coe_rileyH]

private lemma riley_ba_inv_mat (M : Rˣ) (y : R) :
    ((rileyH M (2 - y) * (rileyG M)⁻¹ : SL(2, R)) : Matrix (Fin 2) (Fin 2) R) =
      Matrix.of ![![1, -(M : R)], ![(2 - y) * (↑M⁻¹ : R), y - 1]] := by
  rw [Matrix.SpecialLinearGroup.coe_mul, coe_rileyH, coe_rileyG_inv]
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]; ring

private lemma riley_b_inv_a_mat (M : Rˣ) (y : R) :
    (((rileyH M (2 - y))⁻¹ * rileyG M : SL(2, R)) : Matrix (Fin 2) (Fin 2) R) =
      Matrix.of ![![1, (↑M⁻¹ : R)], ![(y - 2) * (M : R), y - 1]] := by
  rw [Matrix.SpecialLinearGroup.coe_mul, coe_rileyH_inv, coe_rileyG]
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]; ring

private lemma trace_riley_ba_inv (M : Rˣ) (y : R) :
    ((rileyH M (2 - y) * (rileyG M)⁻¹ : SL(2, R)) : Matrix (Fin 2) (Fin 2) R).trace = y := by
  rw [riley_ba_inv_mat, Matrix.trace_fin_two]; simp

private lemma trace_riley_b_inv_a (M : Rˣ) (y : R) :
    (((rileyH M (2 - y))⁻¹ * rileyG M : SL(2, R)) : Matrix (Fin 2) (Fin 2) R).trace = y := by
  rw [riley_b_inv_a_mat, Matrix.trace_fin_two]; simp

private lemma riley_ab_inv_mat (M : Rˣ) (y : R) :
    ((rileyG M * (rileyH M (2 - y))⁻¹ : SL(2, R)) : Matrix (Fin 2) (Fin 2) R) =
      Matrix.of ![![y - 1, (M : R)], ![(y - 2) * (↑M⁻¹ : R), 1]] := by
  rw [Matrix.SpecialLinearGroup.coe_mul, coe_rileyG, coe_rileyH_inv]
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring

private lemma riley_a_inv_b_mat (M : Rˣ) (y : R) :
    (((rileyG M)⁻¹ * rileyH M (2 - y) : SL(2, R)) : Matrix (Fin 2) (Fin 2) R) =
      Matrix.of ![![y - 1, -(↑M⁻¹ : R)], ![(2 - y) * (M : R), 1]] := by
  rw [Matrix.SpecialLinearGroup.coe_mul, coe_rileyG_inv, coe_rileyH]
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring

private lemma riley_ab_inv_a_inv_b_mat (M : Rˣ) (y : R) :
    ((rileyG M * (rileyH M (2 - y))⁻¹ * ((rileyG M)⁻¹ * rileyH M (2 - y)) : SL(2, R)) :
        Matrix (Fin 2) (Fin 2) R) =
      Matrix.of ![![(y - 2) * (y - (M : R) ^ 2) + 1,
          -((↑M⁻¹ : R) * y - (M : R) - (↑M⁻¹ : R))],
        ![(y - 2) * ((↑M⁻¹ : R) * y - (M : R) - (↑M⁻¹ : R)),
          (↑M⁻¹ : R) ^ 2 * (2 - y) + 1]] := by
  rw [Matrix.SpecialLinearGroup.coe_mul, riley_ab_inv_mat, riley_a_inv_b_mat]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one] <;> ring

private lemma riley_a_sq_mat (M : Rˣ) :
    ((rileyG M ^ 2 : SL(2, R)) : Matrix (Fin 2) (Fin 2) R) =
      Matrix.of ![![(M : R) ^ 2, (M : R) + (↑M⁻¹ : R)], ![0, (↑M⁻¹ : R) ^ 2]] := by
  rw [sq, Matrix.SpecialLinearGroup.coe_mul, coe_rileyG]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one] <;> ring

private lemma riley_b_sq_mat (M : Rˣ) (y : R) :
    ((rileyH M (2 - y) ^ 2 : SL(2, R)) : Matrix (Fin 2) (Fin 2) R) =
      Matrix.of ![![(M : R) ^ 2, 0], ![((M : R) + (↑M⁻¹ : R)) * (2 - y), (↑M⁻¹ : R) ^ 2]] := by
  rw [sq, Matrix.SpecialLinearGroup.coe_mul, coe_rileyH]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one] <;> ring

private lemma riley_ba_mat (M : Rˣ) (y : R) :
    ((rileyH M (2 - y) * rileyG M : SL(2, R)) : Matrix (Fin 2) (Fin 2) R) =
      Matrix.of ![![(M : R) ^ 2, (M : R)], ![(M : R) * (2 - y), 2 - y + (↑M⁻¹ : R) ^ 2]] := by
  rw [Matrix.SpecialLinearGroup.coe_mul, coe_rileyH, coe_rileyG]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one] <;> ring

private lemma riley_ab_mat (M : Rˣ) (y : R) :
    ((rileyG M * rileyH M (2 - y) : SL(2, R)) : Matrix (Fin 2) (Fin 2) R) =
      Matrix.of ![![(M : R) ^ 2 + 2 - y, (↑M⁻¹ : R)],
        ![(↑M⁻¹ : R) * (2 - y), (↑M⁻¹ : R) ^ 2]] := by
  rw [Matrix.SpecialLinearGroup.coe_mul, coe_rileyG, coe_rileyH]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one] <;> ring

/-- Explicit $2 \times 2$ matrix of $\rho(w)$ for $k = 2m$ under the Riley assignment
$\rho(a) = G(M)$, $\rho(b) = H(M, 2 - y)$. -/
theorem rileyRep_doubleTwistWord_even (m : ℕ) (M : Rˣ) (y : R) :
    (FreeGroup.lift ![rileyG M, rileyH M (2 - y)] (doubleTwistWord (2 * m)) :
        Matrix (Fin 2) (Fin 2) R) =
      (1 : Matrix (Fin 2) (Fin 2) R) -
        ((Polynomial.Chebyshev.S R (m : ℤ)).eval y *
          (Polynomial.Chebyshev.S R ((m : ℤ) - 1)).eval y) •
          Matrix.of ![![y - 2, (M : R) - (↑M⁻¹ : R)],
            ![((M : R) - (↑M⁻¹ : R)) * (2 - y), 2 - y]] +
        ((Polynomial.Chebyshev.S R ((m : ℤ) - 1)).eval y ^ 2) •
          Matrix.of ![![(y - 2) * (y - (M : R) ^ 2),
              -((↑M⁻¹ : R) * y - (M : R) - (↑M⁻¹ : R))],
            ![(y - 2) * ((↑M⁻¹ : R) * y - (M : R) - (↑M⁻¹ : R)),
              (↑M⁻¹ : R) ^ 2 * (2 - y)]] := by
  let ρ := FreeGroup.lift ![rileyG M, rileyH M (2 - y)]
  have hρa : ρ (FreeGroup.of 0) = rileyG M := by simp [ρ]
  have hρb : ρ (FreeGroup.of 1) = rileyH M (2 - y) := by simp [ρ]
  let U₁ : SL(2, R) := rileyH M (2 - y) * (rileyG M)⁻¹
  let U₂ : SL(2, R) := (rileyH M (2 - y))⁻¹ * rileyG M
  have hw : ρ (doubleTwistWord (2 * m)) = U₁ ^ (m : ℤ) * U₂ ^ (m : ℤ) := by
    rw [doubleTwistWord_even]
    simp [ρ, hρa, hρb, U₁, U₂, zpow_natCast]
  have hU₁_inv : U₁⁻¹ = rileyG M * (rileyH M (2 - y))⁻¹ := by
    dsimp only [U₁]; rw [mul_inv_rev, inv_inv]
  have hU₂_inv : U₂⁻¹ = (rileyG M)⁻¹ * rileyH M (2 - y) := by
    dsimp only [U₂]; rw [mul_inv_rev, inv_inv]
  have hU₁_pow := sl2_zpow_eq_chebyshevS_sub_inv U₁ (m : ℤ)
  have hU₂_pow := sl2_zpow_eq_chebyshevS_sub_inv U₂ (m : ℤ)
  rw [trace_riley_ba_inv, hU₁_inv] at hU₁_pow
  rw [trace_riley_b_inv_a, hU₂_inv] at hU₂_pow
  have hprod : ((U₁ ^ (m : ℤ) * U₂ ^ (m : ℤ) : SL(2, R)) : Matrix (Fin 2) (Fin 2) R) =
      ((Polynomial.Chebyshev.S R (m : ℤ)).eval y ^ 2) • (1 : Matrix (Fin 2) (Fin 2) R) -
        ((Polynomial.Chebyshev.S R (m : ℤ)).eval y *
          (Polynomial.Chebyshev.S R ((m : ℤ) - 1)).eval y) •
          (((rileyG M * (rileyH M (2 - y))⁻¹ : SL(2, R)) : Matrix (Fin 2) (Fin 2) R) +
            (((rileyG M)⁻¹ * rileyH M (2 - y) : SL(2, R)) : Matrix (Fin 2) (Fin 2) R)) +
        ((Polynomial.Chebyshev.S R ((m : ℤ) - 1)).eval y ^ 2) •
          ((rileyG M * (rileyH M (2 - y))⁻¹ * ((rileyG M)⁻¹ * rileyH M (2 - y)) : SL(2, R)) :
            Matrix (Fin 2) (Fin 2) R) := by
    rw [Matrix.SpecialLinearGroup.coe_mul, hU₁_pow, hU₂_pow, Matrix.SpecialLinearGroup.coe_mul]
    simp only [sub_mul, mul_sub, smul_sub, smul_mul_assoc, mul_smul_comm, smul_smul,
      one_mul, mul_one]
    rw [mul_comm ((Polynomial.Chebyshev.S R ((m : ℤ) - 1)).eval y)]
    simp only [sq]
    module
  have hcass : (Polynomial.Chebyshev.S R (m : ℤ)).eval y ^ 2 =
      1 + y * (Polynomial.Chebyshev.S R (m : ℤ)).eval y *
          (Polynomial.Chebyshev.S R ((m : ℤ) - 1)).eval y -
        (Polynomial.Chebyshev.S R ((m : ℤ) - 1)).eval y ^ 2 := by
    have h := congr_arg (fun p : R[X] ↦ p.eval y)
      (Polynomial.Chebyshev.S_sq_add_S_sq R ((m : ℤ) - 1))
    rw [sub_add_cancel] at h
    simp only [eval_add, eval_sub, eval_pow, eval_mul, eval_X, eval_one] at h
    linear_combination h
  rw [hw, hprod, riley_ab_inv_mat, riley_a_inv_b_mat, riley_ab_inv_a_inv_b_mat]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
      Matrix.one_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul,
      ↓reduceIte, zero_ne_one, one_ne_zero]
  · linear_combination hcass
  · ring
  · ring
  · linear_combination hcass

/-- Explicit $2 \times 2$ matrix of $\rho(w)$ for $k = 2m + 1$ under the Riley assignment
$\rho(a) = G(M)$, $\rho(b) = H(M, 2 - y)$. -/
theorem rileyRep_doubleTwistWord_odd (m : ℕ) (M : Rˣ) (y : R) :
    (FreeGroup.lift ![rileyG M, rileyH M (2 - y)] (doubleTwistWord (2 * m + 1)) :
        Matrix (Fin 2) (Fin 2) R) =
      (1 : Matrix (Fin 2) (Fin 2) R) -
        ((Polynomial.Chebyshev.S R (m : ℤ)).eval y *
          (Polynomial.Chebyshev.S R ((m : ℤ) - 1)).eval y) •
          Matrix.of ![![2 * (M : R) ^ 2 - y, (M : R) + (↑M⁻¹ : R)],
            ![((M : R) + (↑M⁻¹ : R)) * (2 - y), 2 * (↑M⁻¹ : R) ^ 2 - y]] +
        ((Polynomial.Chebyshev.S R (m : ℤ)).eval y ^ 2) •
          Matrix.of ![![(M : R) ^ 2 - 1, (M : R)],
            ![(M : R) * (2 - y), -y + 1 + (↑M⁻¹ : R) ^ 2]] +
        ((Polynomial.Chebyshev.S R ((m : ℤ) - 1)).eval y ^ 2) •
          Matrix.of ![![-y + 1 + (M : R) ^ 2, (↑M⁻¹ : R)],
            ![(↑M⁻¹ : R) * (2 - y), (↑M⁻¹ : R) ^ 2 - 1]] := by
  let ρ := FreeGroup.lift ![rileyG M, rileyH M (2 - y)]
  have hρa : ρ (FreeGroup.of 0) = rileyG M := by simp [ρ]
  have hρb : ρ (FreeGroup.of 1) = rileyH M (2 - y) := by simp [ρ]
  let U₁ : SL(2, R) := rileyH M (2 - y) * (rileyG M)⁻¹
  let U₂ : SL(2, R) := (rileyH M (2 - y))⁻¹ * rileyG M
  let HG : SL(2, R) := rileyH M (2 - y) * rileyG M
  have hw : ρ (doubleTwistWord (2 * m + 1)) = U₁ ^ (m : ℤ) * HG * U₂ ^ (m : ℤ) := by
    rw [doubleTwistWord_odd_eq]
    simp [ρ, hρa, hρb, U₁, U₂, HG, zpow_natCast, mul_assoc]
  have hU₁_pow := sl2_zpow_eq_chebyshevS_sub_inv U₁ (m : ℤ)
  have hU₂_pow := sl2_zpow_eq_chebyshevS_sub_inv U₂ (m : ℤ)
  rw [trace_riley_ba_inv] at hU₁_pow
  rw [trace_riley_b_inv_a] at hU₂_pow
  have h1 : U₁⁻¹ * HG = rileyG M ^ 2 := by
    dsimp only [U₁, HG]; rw [mul_inv_rev, inv_inv, sq]; group
  have h2 : HG * U₂⁻¹ = rileyH M (2 - y) ^ 2 := by
    dsimp only [U₂, HG]; rw [mul_inv_rev, inv_inv, sq]; group
  have h12 : rileyG M ^ 2 * U₂⁻¹ = rileyG M * rileyH M (2 - y) := by
    dsimp only [U₂]; rw [mul_inv_rev, inv_inv, sq]; group
  have hprod : ((U₁ ^ (m : ℤ) * HG * U₂ ^ (m : ℤ) : SL(2, R)) : Matrix (Fin 2) (Fin 2) R) =
      ((Polynomial.Chebyshev.S R (m : ℤ)).eval y ^ 2) • (HG : Matrix (Fin 2) (Fin 2) R) -
        ((Polynomial.Chebyshev.S R (m : ℤ)).eval y *
          (Polynomial.Chebyshev.S R ((m : ℤ) - 1)).eval y) •
          (((rileyG M ^ 2 : SL(2, R)) : Matrix (Fin 2) (Fin 2) R) +
            ((rileyH M (2 - y) ^ 2 : SL(2, R)) : Matrix (Fin 2) (Fin 2) R)) +
        ((Polynomial.Chebyshev.S R ((m : ℤ) - 1)).eval y ^ 2) •
          ((rileyG M * rileyH M (2 - y) : SL(2, R)) : Matrix (Fin 2) (Fin 2) R) := by
    rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul, hU₁_pow, hU₂_pow]
    simp only [sub_mul, mul_sub, smul_sub, smul_mul_assoc, mul_smul_comm, smul_smul,
      one_mul, mul_one]
    rw [← Matrix.SpecialLinearGroup.coe_mul, ← Matrix.SpecialLinearGroup.coe_mul,
      ← Matrix.SpecialLinearGroup.coe_mul, h1, h2, h12,
      mul_comm ((Polynomial.Chebyshev.S R ((m : ℤ) - 1)).eval y)]
    simp only [sq]
    module
  have hcass : (Polynomial.Chebyshev.S R (m : ℤ)).eval y ^ 2 -
      y * (Polynomial.Chebyshev.S R (m : ℤ)).eval y *
        (Polynomial.Chebyshev.S R ((m : ℤ) - 1)).eval y +
      (Polynomial.Chebyshev.S R ((m : ℤ) - 1)).eval y ^ 2 = 1 := by
    have h := congr_arg (fun p : R[X] ↦ p.eval y)
      (Polynomial.Chebyshev.S_sq_add_S_sq R ((m : ℤ) - 1))
    rw [sub_add_cancel] at h
    simp only [eval_add, eval_sub, eval_pow, eval_mul, eval_X, eval_one] at h
    linear_combination h
  rw [hw, hprod, riley_ba_mat, riley_a_sq_mat, riley_b_sq_mat, riley_ab_mat]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
      Matrix.one_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul,
      ↓reduceIte, zero_ne_one, one_ne_zero]
  · linear_combination hcass
  · ring
  · ring
  · linear_combination hcass

/-- Trace $z = \mathrm{tr}\,\rho(w)$ of the longitude matrix as a polynomial in
$x = M + M^{-1}$ and $y = \mathrm{tr}\,\rho(a b^{-1})$. -/
noncomputable def rileyTraceZ (k : ℕ) (x y : R) : R :=
  let m : ℤ := ↑(k / 2)
  if k % 2 = 0 then
    2 + (y - 2) * (y + 2 - x ^ 2) * (Polynomial.Chebyshev.S R (m - 1)).eval y ^ 2
  else
    2 - (y + 2 - x ^ 2) *
      ((Polynomial.Chebyshev.S R m).eval y - (Polynomial.Chebyshev.S R (m - 1)).eval y) ^ 2

/-- Definitional unfolding of `rileyTraceZ`. -/
lemma rileyTraceZ_def (k : ℕ) (x y : R) :
    rileyTraceZ k x y =
      let m : ℤ := ↑(k / 2)
      if k % 2 = 0 then
        2 + (y - 2) * (y + 2 - x ^ 2) * (Polynomial.Chebyshev.S R (m - 1)).eval y ^ 2
      else
        2 - (y + 2 - x ^ 2) *
          ((Polynomial.Chebyshev.S R m).eval y - (Polynomial.Chebyshev.S R (m -
            1)).eval y) ^ 2 := by
  rw [rileyTraceZ]

@[simp, grind =]
lemma rileyTraceZ_even (m : ℕ) (x y : R) :
    rileyTraceZ (2 * m) x y =
      2 + (y - 2) * (y + 2 - x ^ 2) * (Polynomial.Chebyshev.S R ((m : ℤ) - 1)).eval y ^ 2 := by
  simp [rileyTraceZ]

@[simp, grind =]
lemma rileyTraceZ_odd (m : ℕ) (x y : R) :
    rileyTraceZ (2 * m + 1) x y =
      2 - (y + 2 - x ^ 2) *
        ((Polynomial.Chebyshev.S R (m : ℤ)).eval y -
          (Polynomial.Chebyshev.S R ((m : ℤ) - 1)).eval y) ^ 2 := by
  have hdiv : (2 * m + 1) / 2 = m := by omega
  simp [rileyTraceZ, hdiv]

/-- Auxiliary polynomial factor $t = \rho(w)_{11} + (M^{-1} - M)\rho(w)_{12}$ in the Riley
polynomial. -/
noncomputable def rileyFactorT (k : ℕ) (x y : R) : R :=
  let m : ℤ := ↑(k / 2)
  if k % 2 = 0 then
    1 - (y + 2 - x ^ 2) * (Polynomial.Chebyshev.S R (m - 1)).eval y *
      ((Polynomial.Chebyshev.S R m).eval y - (y - 1) * (Polynomial.Chebyshev.S R (m - 1)).eval y)
  else
    1 + (y + 2 - x ^ 2) * (Polynomial.Chebyshev.S R (m - 1)).eval y *
      ((Polynomial.Chebyshev.S R m).eval y - (Polynomial.Chebyshev.S R (m - 1)).eval y)

/-- Definitional unfolding of `rileyFactorT`. -/
lemma rileyFactorT_def (k : ℕ) (x y : R) :
    rileyFactorT k x y =
      let m : ℤ := ↑(k / 2)
      if k % 2 = 0 then
        1 - (y + 2 - x ^ 2) * (Polynomial.Chebyshev.S R (m - 1)).eval y *
          ((Polynomial.Chebyshev.S R m).eval y -
            (y - 1) * (Polynomial.Chebyshev.S R (m - 1)).eval y)
      else
        1 + (y + 2 - x ^ 2) * (Polynomial.Chebyshev.S R (m - 1)).eval y *
          ((Polynomial.Chebyshev.S R m).eval y - (Polynomial.Chebyshev.S R (m - 1)).eval y) := by
  rw [rileyFactorT]

@[simp, grind =]
lemma rileyFactorT_even (m : ℕ) (x y : R) :
    rileyFactorT (2 * m) x y =
      1 - (y + 2 - x ^ 2) * (Polynomial.Chebyshev.S R ((m : ℤ) - 1)).eval y *
        ((Polynomial.Chebyshev.S R (m : ℤ)).eval y -
          (y - 1) * (Polynomial.Chebyshev.S R ((m : ℤ) - 1)).eval y) := by
  simp [rileyFactorT]

@[simp, grind =]
lemma rileyFactorT_odd (m : ℕ) (x y : R) :
    rileyFactorT (2 * m + 1) x y =
      1 + (y + 2 - x ^ 2) * (Polynomial.Chebyshev.S R ((m : ℤ) - 1)).eval y *
        ((Polynomial.Chebyshev.S R (m : ℤ)).eval y -
          (Polynomial.Chebyshev.S R ((m : ℤ) - 1)).eval y) := by
  have hdiv : (2 * m + 1) / 2 = m := by omega
  simp [rileyFactorT, hdiv]

/-- The Riley polynomial $R_{J(k, 2n)}(x, y) = t S_{n-1}(z) - S_{n-2}(z)$ of the double-twist
knot $J(k, 2n)$. -/
noncomputable def rileyPoly (k : ℕ) (n : ℤ) (x y : R) : R :=
  let z := rileyTraceZ k x y
  rileyFactorT k x y * (Polynomial.Chebyshev.S R (n - 1)).eval z -
    (Polynomial.Chebyshev.S R (n - 2)).eval z

/-- Definitional unfolding of `rileyPoly`. -/
lemma rileyPoly_def (k : ℕ) (n : ℤ) (x y : R) :
    rileyPoly k n x y =
      let z := rileyTraceZ k x y
      rileyFactorT k x y * (Polynomial.Chebyshev.S R (n - 1)).eval z -
        (Polynomial.Chebyshev.S R (n - 2)).eval z := by
  rw [rileyPoly]

/-- Trace identity $\mathrm{tr}\,\rho(w) = z$ for $x = M + M^{-1}$. -/
theorem trace_rileyRep_doubleTwistWord (k : ℕ) (M : Rˣ) (y : R) :
    (FreeGroup.lift ![rileyG M, rileyH M (2 - y)] (doubleTwistWord k) :
        Matrix (Fin 2) (Fin 2) R).trace =
      rileyTraceZ k ((M : R) + (↑M⁻¹ : R)) y := by
  have hm : (M : R) * (↑M⁻¹ : R) = 1 := Units.mul_inv M
  rcases Nat.even_or_odd' k with ⟨m, rfl | rfl⟩
  · rw [rileyRep_doubleTwistWord_even, rileyTraceZ_even, Matrix.trace_fin_two]
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul, ↓reduceIte]
    linear_combination
      (2 * (y - 2) * (Polynomial.Chebyshev.S R ((m : ℤ) - 1)).eval y ^ 2) * hm
  · rw [rileyRep_doubleTwistWord_odd, rileyTraceZ_odd, Matrix.trace_fin_two]
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul, ↓reduceIte]
    linear_combination (-2 * ((Polynomial.Chebyshev.S R (m : ℤ)).eval y -
      (Polynomial.Chebyshev.S R ((m : ℤ) - 1)).eval y) ^ 2) * hm

private lemma rileyRep_doubleTwistWord_entry_rel (k : ℕ) (M : Rˣ) (y : R) :
    let W : Matrix (Fin 2) (Fin 2) R :=
      FreeGroup.lift ![rileyG M, rileyH M (2 - y)] (doubleTwistWord k)
    W 0 0 + ((↑M⁻¹ : R) - (M : R)) * W 0 1 = rileyFactorT k ((M : R) + (↑M⁻¹ : R)) y ∧
      W 1 0 = (2 - y) * W 0 1 := by
  have hm : (M : R) * (↑M⁻¹ : R) = 1 := Units.mul_inv M
  rcases Nat.even_or_odd' k with ⟨m, rfl | rfl⟩
  · dsimp only
    rw [rileyRep_doubleTwistWord_even, rileyFactorT_even]
    refine ⟨?_, ?_⟩
    · simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul, ↓reduceIte,
        zero_ne_one]
      linear_combination (-4 * (Polynomial.Chebyshev.S R (m : ℤ)).eval y *
        (Polynomial.Chebyshev.S R ((m : ℤ) - 1)).eval y +
        (3 * y - 2) * (Polynomial.Chebyshev.S R ((m : ℤ) - 1)).eval y ^ 2) * hm
    · simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul, ↓reduceIte,
        one_ne_zero, zero_ne_one]
      ring
  · dsimp only
    rw [rileyRep_doubleTwistWord_odd, rileyFactorT_odd]
    refine ⟨?_, ?_⟩
    · simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul, ↓reduceIte,
        zero_ne_one]
      linear_combination (2 * (Polynomial.Chebyshev.S R (m : ℤ)).eval y *
        (Polynomial.Chebyshev.S R ((m : ℤ) - 1)).eval y +
        (Polynomial.Chebyshev.S R (m : ℤ)).eval y ^ 2 -
        3 * (Polynomial.Chebyshev.S R ((m : ℤ) - 1)).eval y ^ 2) * hm
    · simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul, ↓reduceIte,
        one_ne_zero, zero_ne_one]
      ring

/-- Riley's representation criterion for double-twist knots: under the Riley assignment
$\rho(a) = G(M)$, $\rho(b) = H(M, 2 - y)$, the knot group relation $\rho(w)^n \rho(a) =
\rho(b) \rho(w)^n$ holds in $\mathrm{SL}_2(R)$ if and only if $R_{J(k, 2n)}(M + M^{-1}, y) = 0$. -/
theorem rileyRep_doubleTwistRel_iff (k : ℕ) (n : ℤ) (M : Rˣ) (y : R) :
    let ρ := FreeGroup.lift ![rileyG M, rileyH M (2 - y)]
    ρ (doubleTwistWord k) ^ n * ρ (FreeGroup.of 0) =
        ρ (FreeGroup.of 1) * ρ (doubleTwistWord k) ^ n ↔
      rileyPoly k n ((M : R) + (↑M⁻¹ : R)) y = 0 := by
  dsimp only
  let ρ := FreeGroup.lift ![rileyG M, rileyH M (2 - y)]
  let V : SL(2, R) := ρ (doubleTwistWord k)
  let W : Matrix (Fin 2) (Fin 2) R := (V : Matrix (Fin 2) (Fin 2) R)
  let Wn : Matrix (Fin 2) (Fin 2) R := ((V ^ n : SL(2, R)) : Matrix (Fin 2) (Fin 2) R)
  have htr : W.trace = rileyTraceZ k ((M : R) + (↑M⁻¹ : R)) y :=
    trace_rileyRep_doubleTwistWord k M y
  obtain ⟨ht, hw10⟩ := rileyRep_doubleTwistWord_entry_rel k M y
  have hWn : Wn =
      (Polynomial.Chebyshev.S R (n - 1)).eval (rileyTraceZ k ((M : R) + (↑M⁻¹ : R)) y) • W -
        (Polynomial.Chebyshev.S R (n - 2)).eval (rileyTraceZ k ((M : R) + (↑M⁻¹ : R)) y) •
          (1 : Matrix (Fin 2) (Fin 2) R) := by
    simpa [Wn, W, htr] using sl2_zpow_eq_chebyshevS_mul_sub V n
  have hWn_rel : Wn 0 0 + ((↑M⁻¹ : R) - (M : R)) * Wn 0 1 =
      rileyPoly k n ((M : R) + (↑M⁻¹ : R)) y := by
    rw [hWn, rileyPoly]
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, ↓reduceIte,
      zero_ne_one]
    linear_combination
      (Polynomial.Chebyshev.S R (n - 1)).eval (rileyTraceZ k ((M : R) + (↑M⁻¹ : R)) y) * ht
  have hWn10 : Wn 1 0 = (2 - y) * Wn 0 1 := by
    rw [hWn]
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, ↓reduceIte,
      one_ne_zero, zero_ne_one]
    linear_combination
      (Polynomial.Chebyshev.S R (n - 1)).eval (rileyTraceZ k ((M : R) + (↑M⁻¹ : R)) y) * hw10
  have hρa : ρ (FreeGroup.of 0) = rileyG M := by simp [ρ]
  have hρb : ρ (FreeGroup.of 1) = rileyH M (2 - y) := by simp [ρ]
  change V ^ n * ρ (FreeGroup.of 0) = ρ (FreeGroup.of 1) * V ^ n ↔ _
  rw [hρa, hρb]
  constructor
  · intro heq
    have h01 := congr_arg (fun A : SL(2, R) ↦ (A : Matrix (Fin 2) (Fin 2) R) 0 1) heq
    simp only [Matrix.SpecialLinearGroup.coe_mul, coe_rileyG, coe_rileyH, Matrix.mul_apply,
      Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at h01
    have h01' : Wn 0 0 * 1 + Wn 0 1 * (↑M⁻¹ : R) = (M : R) * Wn 0 1 + 0 * Wn 1 1 := h01
    linear_combination h01' - hWn_rel
  · intro hpoly
    have h01_eq : Wn 0 0 + Wn 0 1 * (↑M⁻¹ : R) = (M : R) * Wn 0 1 := by
      linear_combination hWn_rel + hpoly
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, Matrix.SpecialLinearGroup.coe_mul, coe_rileyG,
        coe_rileyH, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one]
    · change Wn 0 0 * (M : R) + Wn 0 1 * 0 = (M : R) * Wn 0 0 + 0 * Wn 1 0
      ring
    · change Wn 0 0 * 1 + Wn 0 1 * (↑M⁻¹ : R) = (M : R) * Wn 0 1 + 0 * Wn 1 1
      linear_combination h01_eq
    · change Wn 1 0 * (M : R) + Wn 1 1 * 0 = (2 - y) * Wn 0 0 + (↑M⁻¹ : R) * Wn 1 0
      linear_combination ((M : R) - (↑M⁻¹ : R)) * hWn10 - (2 - y) * h01_eq
    · change Wn 1 0 * 1 + Wn 1 1 * (↑M⁻¹ : R) = (2 - y) * Wn 0 1 + (↑M⁻¹ : R) * Wn 1 1
      linear_combination hWn10

/-- Canonical Riley $\mathrm{SL}_2(R)$-representation of `DoubleTwistGroup k n` associated to
$M \in R^\times$ and $y \in R$ with $R_{J(k, 2n)}(M + M^{-1}, y) = 0$, sending
$a \mapsto G(M)$ and $b \mapsto H(M, 2 - y)$. -/
noncomputable def rileyDoubleTwistRep (k : ℕ) (n : ℤ) (M : Rˣ) (y : R)
    (hpoly : rileyPoly k n ((M : R) + (↑M⁻¹ : R)) y = 0) :
    DoubleTwistGroup k n →* SL(2, R) :=
  DoubleTwistGroup.lift (rileyG M) (rileyH M (2 - y))
    (by simpa using (rileyRep_doubleTwistRel_iff k n M y).mpr hpoly)

/-- Definitional unfolding of `rileyDoubleTwistRep`. -/
lemma rileyDoubleTwistRep_def (k : ℕ) (n : ℤ) (M : Rˣ) (y : R)
    (hpoly : rileyPoly k n ((M : R) + (↑M⁻¹ : R)) y = 0) :
    rileyDoubleTwistRep k n M y hpoly =
      DoubleTwistGroup.lift (rileyG M) (rileyH M (2 - y))
        (by simpa using (rileyRep_doubleTwistRel_iff k n M y).mpr hpoly) := by
  rw [rileyDoubleTwistRep]

@[simp, grind =] lemma rileyDoubleTwistRep_genA (k : ℕ) (n : ℤ) (M : Rˣ) (y : R)
    (hpoly : rileyPoly k n ((M : R) + (↑M⁻¹ : R)) y = 0) :
    rileyDoubleTwistRep k n M y hpoly (DoubleTwistGroup.genA k n) = rileyG M :=
  DoubleTwistGroup.lift_genA _ _ _

@[simp, grind =] lemma rileyDoubleTwistRep_genB (k : ℕ) (n : ℤ) (M : Rˣ) (y : R)
    (hpoly : rileyPoly k n ((M : R) + (↑M⁻¹ : R)) y = 0) :
    rileyDoubleTwistRep k n M y hpoly (DoubleTwistGroup.genB k n) = rileyH M (2 - y) :=
  DoubleTwistGroup.lift_genB _ _ _

end RileyPolynomial

end KnotTheory.TwoBridge
