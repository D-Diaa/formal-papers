module

public import PaperLib.AlgebraicTopology.TopologicalKTheory.QuadricRing
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Algebra.Order.Ring.Rat
public import Mathlib.Data.Rat.Cast.Defs
public import Mathlib.RingTheory.Ideal.Quotient.Operations

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.LinearAlgebra.LinearIndependent.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# Odd-Dimensional Quadric $K$-Theory Ring Model and $m = 3$ Künneth Isomorphism

This module constructs the canonical integral $K$-theory ring `TauCeti.OddQuadricKRing k` of a
$2k$-dimensional smooth complex quadric ($m = 2k + 1$, $k \ge 1$), proves that it satisfies
`TauCeti.IsOddQuadricKBasis`, establishes the canonical rank homomorphism
`TauCeti.oddQuadricRankHom` forcing $\mathrm{rk}(X^+) = \mathrm{rk}(X^-) = 2^{(m-3)/2}$ (contrasting
with the misprint $2^{(m-1)/2}$ in Nash, Appendix A), proves unified non-vacuity
`TauCeti.exists_hasQuadricKRingStructure` for all $m \ge 3$, and constructs the explicit Künneth
ring isomorphism `TauCeti.oddQuadricKRingOneEquivKunneth` between `OddQuadricKRing 1` and
$\mathbb{Z}[u_1, u_2]/(u_1^2, u_2^2) \simeq K^0(\mathbb{CP}^1 \times \mathbb{CP}^1)$.

## Main declarations

- `TauCeti.OddQuadricRatAlg`, `TauCeti.OddQuadricKRing`, `TauCeti.oddQuadricL`,
  `TauCeti.oddQuadricXPlus`, `TauCeti.oddQuadricXMinus`: rational ambient algebra and canonical
  integral subring model for $m = 2k + 1$ ($k \ge 1$).
- `TauCeti.isOddQuadricKBasis_oddQuadricKRing`, `TauCeti.oddQuadricRankHom`,
  `TauCeti.IsOddQuadricKBasis.map_eq_two_pow_of_ringHom`: integral basis verification and rank
  rigidity $\mathrm{rk}(X^\pm) = 2^{(m-3)/2} \ne 2^{(m-1)/2}$.
- `TauCeti.exists_hasQuadricKRingStructure`: unified positive non-vacuity witness of
  `HasQuadricKRingStructure m R h` for all $m \ge 3$.
- `TauCeti.KunnethCP1ProdRing`, `TauCeti.kunnethU1`, `TauCeti.kunnethU2`,
  `TauCeti.oddQuadricKRingOneEquivKunneth`: Künneth ring isomorphism for $m = 3$
  ($Q^2 \simeq \mathbb{CP}^1 \times \mathbb{CP}^1$).
-/

@[expose] public section

namespace TauCeti

/-! ### Canonical integral model for odd `m = 2k + 1` (`k ≥ 1`) -/

section OddQuadricModel

/-- The rational ambient algebra `(ℚ[L]/(L^(2k+1))) × ℚ` for the odd-dimensional quadric
`K`-theory ring (`m = 2k + 1`), where `diff` carries the half-spinor difference `X⁺ - X⁻`. -/
@[ext]
structure OddQuadricRatAlg (k : ℕ) : Type where
  /-- Polynomial part in `ℚ[L]/(L^(2k+1))`. -/
  poly : PolyModXPow (2 * k + 1)
  /-- Difference coordinate `X⁺ - X⁻`. -/
  diff : ℚ

/-- Twisted commutative multiplication on `(ℚ[L]/(L^(2k+1))) × ℚ`. -/
noncomputable def oddRatMul {k : ℕ} (x y : OddQuadricRatAlg k) : OddQuadricRatAlg k where
  poly := x.poly * y.poly +
    (if k = 0 then 0 else (-1 : ℚ) ^ k * x.diff * y.diff) • polyModX (2 * k + 1) ^ (2 * k)
  diff := polyModEval0 (2 * k + 1) (by omega) x.poly * y.diff +
    polyModEval0 (2 * k + 1) (by omega) y.poly * x.diff

/-- Associativity of the twisted multiplication `oddRatMul` on `OddQuadricRatAlg k`. -/
lemma oddRatMul_assoc {k : ℕ} (a b c : OddQuadricRatAlg k) :
    oddRatMul (oddRatMul a b) c = oddRatMul a (oddRatMul b c) := by
  by_cases hk : k = 0
  · subst hk
    ext
    · simp [oddRatMul, mul_assoc]
    · simp only [oddRatMul, ↓reduceIte, zero_smul, add_zero, map_mul]
      ring
  · have hpow0 : polyModEval0 (2 * k + 1) (by omega) (polyModX (2 * k + 1) ^ (2 * k)) = 0 := by
      rw [map_pow, polyModEval0_X, zero_pow (by omega)]
    have hmulL : ∀ p : PolyModXPow (2 * k + 1), polyModX (2 * k + 1) ^ (2 * k) * p =
        polyModEval0 (2 * k + 1) (by omega) p • polyModX (2 * k + 1) ^ (2 * k) := fun p ↦ by
      have h := polyModX_pow_sub_one_mul (2 * k + 1) (by omega) p
      rwa [Nat.add_sub_cancel] at h
    have hmulR : ∀ p : PolyModXPow (2 * k + 1), p * polyModX (2 * k + 1) ^ (2 * k) =
        polyModEval0 (2 * k + 1) (by omega) p • polyModX (2 * k + 1) ^ (2 * k) := fun p ↦ by
      calc p * polyModX (2 * k + 1) ^ (2 * k) = polyModX (2 * k + 1) ^ (2 * k) * p := mul_comm _ _
        _ = polyModEval0 (2 * k + 1) (by omega) p • polyModX (2 * k + 1) ^ (2 * k) := hmulL p
    ext
    · simp only [oddRatMul, hk, ↓reduceIte, add_mul, mul_add, smul_mul_assoc, mul_smul_comm,
        hmulL, hmulR, smul_smul, map_add, map_mul, polyModEval0_smul, hpow0, mul_zero,
        add_zero]
      rw [mul_assoc, add_assoc, add_assoc, ← add_smul, ← add_smul]
      congr 2; ring
    · simp only [oddRatMul, hk, ↓reduceIte, map_add, map_mul, polyModEval0_smul, hpow0,
        mul_zero, add_zero]; ring

/-- Zero element `⟨0, 0⟩` of `OddQuadricRatAlg k`. -/
noncomputable instance instZeroOddQuadricRatAlg (k : ℕ) : Zero (OddQuadricRatAlg k) := ⟨⟨0, 0⟩⟩

/-- Multiplicative identity `⟨1, 0⟩` of `OddQuadricRatAlg k`. -/
noncomputable instance instOneOddQuadricRatAlg (k : ℕ) : One (OddQuadricRatAlg k) := ⟨⟨1, 0⟩⟩

/-- Coordinatewise addition on `OddQuadricRatAlg k`. -/
noncomputable instance instAddOddQuadricRatAlg (k : ℕ) : Add (OddQuadricRatAlg k) :=
  ⟨fun x y ↦ ⟨x.poly + y.poly, x.diff + y.diff⟩⟩

/-- Coordinatewise negation on `OddQuadricRatAlg k`. -/
noncomputable instance instNegOddQuadricRatAlg (k : ℕ) : Neg (OddQuadricRatAlg k) :=
  ⟨fun x ↦ ⟨-x.poly, -x.diff⟩⟩

/-- Coordinatewise subtraction on `OddQuadricRatAlg k`. -/
noncomputable instance instSubOddQuadricRatAlg (k : ℕ) : Sub (OddQuadricRatAlg k) :=
  ⟨fun x y ↦ ⟨x.poly - y.poly, x.diff - y.diff⟩⟩

/-- Twisted multiplication on `OddQuadricRatAlg k` given by `oddRatMul`. -/
noncomputable instance instMulOddQuadricRatAlg (k : ℕ) : Mul (OddQuadricRatAlg k) := ⟨oddRatMul⟩

/-- Coordinatewise `ℕ`-scalar action on `OddQuadricRatAlg k`. -/
noncomputable instance instNatSMulOddQuadricRatAlg (k : ℕ) : SMul ℕ (OddQuadricRatAlg k) :=
  ⟨fun n x ↦ ⟨n • x.poly, n • x.diff⟩⟩

/-- Coordinatewise `ℤ`-scalar action on `OddQuadricRatAlg k`. -/
noncomputable instance instIntSMulOddQuadricRatAlg (k : ℕ) : SMul ℤ (OddQuadricRatAlg k) :=
  ⟨fun z x ↦ ⟨z • x.poly, z • x.diff⟩⟩

/-- Coordinatewise `ℚ`-scalar action on `OddQuadricRatAlg k`. -/
noncomputable instance instRatSMulOddQuadricRatAlg (k : ℕ) : SMul ℚ (OddQuadricRatAlg k) :=
  ⟨fun q x ↦ ⟨q • x.poly, q * x.diff⟩⟩

@[simp] theorem OddQuadricRatAlg.zero_poly (k : ℕ) : (0 : OddQuadricRatAlg k).poly = 0 := rfl

@[simp] theorem OddQuadricRatAlg.zero_diff (k : ℕ) : (0 : OddQuadricRatAlg k).diff = 0 := rfl

@[simp] theorem OddQuadricRatAlg.one_poly (k : ℕ) : (1 : OddQuadricRatAlg k).poly = 1 := rfl

@[simp] theorem OddQuadricRatAlg.one_diff (k : ℕ) : (1 : OddQuadricRatAlg k).diff = 0 := rfl

@[simp] theorem OddQuadricRatAlg.add_poly {k : ℕ} (x y : OddQuadricRatAlg k) :
    (x + y).poly = x.poly + y.poly := rfl

@[simp] theorem OddQuadricRatAlg.add_diff {k : ℕ} (x y : OddQuadricRatAlg k) :
    (x + y).diff = x.diff + y.diff := rfl

@[simp] theorem OddQuadricRatAlg.neg_poly {k : ℕ} (x : OddQuadricRatAlg k) :
    (-x).poly = -x.poly := rfl

@[simp] theorem OddQuadricRatAlg.neg_diff {k : ℕ} (x : OddQuadricRatAlg k) :
    (-x).diff = -x.diff := rfl

@[simp] theorem OddQuadricRatAlg.sub_poly {k : ℕ} (x y : OddQuadricRatAlg k) :
    (x - y).poly = x.poly - y.poly := rfl

@[simp] theorem OddQuadricRatAlg.sub_diff {k : ℕ} (x y : OddQuadricRatAlg k) :
    (x - y).diff = x.diff - y.diff := rfl

@[simp] theorem OddQuadricRatAlg.nsmul_poly {k : ℕ} (n : ℕ) (x : OddQuadricRatAlg k) :
    (n • x).poly = n • x.poly := rfl

@[simp] theorem OddQuadricRatAlg.nsmul_diff {k : ℕ} (n : ℕ) (x : OddQuadricRatAlg k) :
    (n • x).diff = n • x.diff := rfl

@[simp] theorem OddQuadricRatAlg.zsmul_poly {k : ℕ} (z : ℤ) (x : OddQuadricRatAlg k) :
    (z • x).poly = z • x.poly := rfl

@[simp] theorem OddQuadricRatAlg.zsmul_diff {k : ℕ} (z : ℤ) (x : OddQuadricRatAlg k) :
    (z • x).diff = z • x.diff := rfl

@[simp] theorem OddQuadricRatAlg.smul_poly {k : ℕ} (q : ℚ) (x : OddQuadricRatAlg k) :
    (q • x).poly = q • x.poly := rfl

@[simp] theorem OddQuadricRatAlg.smul_diff {k : ℕ} (q : ℚ) (x : OddQuadricRatAlg k) :
    (q • x).diff = q * x.diff := rfl

@[simp] theorem OddQuadricRatAlg.mul_poly {k : ℕ} (x y : OddQuadricRatAlg k) :
    (x * y).poly = x.poly * y.poly +
      (if k = 0 then 0 else (-1 : ℚ) ^ k * x.diff * y.diff) • polyModX (2 * k + 1) ^ (2 * k) :=
  rfl

@[simp] theorem OddQuadricRatAlg.mul_diff {k : ℕ} (x y : OddQuadricRatAlg k) :
    (x * y).diff = polyModEval0 (2 * k + 1) (by omega) x.poly * y.diff +
      polyModEval0 (2 * k + 1) (by omega) y.poly * x.diff := rfl

/-- Commutative ring structure on `OddQuadricRatAlg k`. -/
noncomputable instance instCommRingOddQuadricRatAlg (k : ℕ) : CommRing (OddQuadricRatAlg k) where
  zero := 0
  one := 1
  add := (· + ·)
  neg := (-·)
  sub := (· - ·)
  nsmul := (· • ·)
  zsmul := (· • ·)
  mul := (· * ·)
  nsmul_zero a := by ext <;> simp
  nsmul_succ n a := by ext <;> simp <;> ring
  zsmul_zero' a := by ext <;> simp
  zsmul_succ' n a := by ext <;> simp <;> ring
  zsmul_neg' n a := by ext <;> simp [Int.negSucc_eq] <;> ring
  add_assoc a b c := by ext <;> exact add_assoc _ _ _
  zero_add a := by ext <;> exact zero_add _
  add_zero a := by ext <;> exact add_zero _
  neg_add_cancel a := by ext <;> exact neg_add_cancel _
  add_comm a b := by ext <;> exact add_comm _ _
  sub_eq_add_neg a b := by ext <;> exact sub_eq_add_neg _ _
  mul_comm a b := by
    ext
    · simp only [OddQuadricRatAlg.mul_poly, mul_comm]; congr 2; split_ifs <;> ring
    · simp only [OddQuadricRatAlg.mul_diff, add_comm]
  left_distrib a b c := by
    ext
    · simp only [OddQuadricRatAlg.mul_poly, OddQuadricRatAlg.add_poly, OddQuadricRatAlg.add_diff,
        mul_add]
      split_ifs with hk
      · simp
      · simp only [add_smul]; ring_nf
    · simp only [OddQuadricRatAlg.mul_diff, OddQuadricRatAlg.add_poly, OddQuadricRatAlg.add_diff,
        map_add, add_mul, mul_add]; ring
  right_distrib a b c := by
    ext
    · simp only [OddQuadricRatAlg.mul_poly, OddQuadricRatAlg.add_poly, OddQuadricRatAlg.add_diff,
        add_mul]
      split_ifs with hk
      · simp
      · rw [show (-1 : ℚ) ^ k * (a.diff + b.diff) * c.diff =
            (-1 : ℚ) ^ k * a.diff * c.diff + (-1 : ℚ) ^ k * b.diff * c.diff by ring, add_smul]
        ring_nf
    · simp only [OddQuadricRatAlg.mul_diff, OddQuadricRatAlg.add_poly, OddQuadricRatAlg.add_diff,
        map_add, add_mul, mul_add]; ring
  zero_mul a := by ext <;> simp
  mul_zero a := by ext <;> simp
  one_mul a := by ext <;> simp
  mul_one a := by ext <;> simp
  mul_assoc := oddRatMul_assoc

/-- `ℚ`-algebra structure on `OddQuadricRatAlg k`. -/
noncomputable instance instAlgebraRatOddQuadricRatAlg (k : ℕ) :
    Algebra ℚ (OddQuadricRatAlg k) where
  smul := (· • ·)
  algebraMap :=
    { toFun q := ⟨algebraMap ℚ _ q, 0⟩
      map_one' := by ext <;> simp
      map_mul' x y := by ext <;> simp
      map_zero' := by ext <;> simp
      map_add' x y := by ext <;> simp }
  commutes' q x := mul_comm _ _
  smul_def' q x := by
    ext
    · simp [Algebra.smul_def]
    · simp only [OddQuadricRatAlg.smul_diff, OddQuadricRatAlg.mul_diff]
      change q * x.diff = polyModEval0 (2 * k + 1) (by omega) (algebraMap ℚ _ q) * x.diff +
        polyModEval0 (2 * k + 1) (by omega) x.poly * 0
      have hq : polyModEval0 (2 * k + 1) (by omega) (algebraMap ℚ (PolyModXPow (2 * k + 1)) q) =
          q := by
        change polyModEval0 (2 * k + 1) (by omega) (Ideal.Quotient.mk _ (Polynomial.C q)) = q
        rw [polyModEval0_mk, Polynomial.eval_C]
      rw [hq, mul_zero, add_zero]

/-- The evaluation homomorphism `OddQuadricRatAlg k →+* ℚ` sending `⟨p, a⟩ ↦ eval₀(p)`. -/
noncomputable def oddQuadricRatEval0 (k : ℕ) : OddQuadricRatAlg k →+* ℚ where
  toFun x := polyModEval0 (2 * k + 1) (by omega) x.poly
  map_one' := map_one _
  map_mul' x y := by
    by_cases hk : k = 0
    · subst hk; simp
    · have hpow0 : polyModEval0 (2 * k + 1) (by omega) (polyModX (2 * k + 1) ^ (2 * k)) = 0 := by
        rw [map_pow, polyModEval0_X, zero_pow (by omega)]
      simp [hk, hpow0]
  map_zero' := map_zero _
  map_add' x y := map_add _ x.poly y.poly

@[simp]
theorem oddQuadricRatEval0_apply (k : ℕ) (x : OddQuadricRatAlg k) :
    oddQuadricRatEval0 k x = polyModEval0 (2 * k + 1) (by omega) x.poly :=
  rfl

/-- The nilpotent hyperplane generator `L` inside `OddQuadricRatAlg k`. -/
noncomputable def oddQuadricRatL (k : ℕ) : OddQuadricRatAlg k := ⟨polyModX (2 * k + 1), 0⟩

private theorem oddQuadricRatL_pow_eq (k n : ℕ) :
    oddQuadricRatL k ^ n = ⟨polyModX (2 * k + 1) ^ n, 0⟩ := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ, ih]; ext <;> simp [pow_succ, oddQuadricRatL]

/-- The hyperplane generator `oddQuadricRatL k` satisfies `L^(2k + 1) = 0` in
`OddQuadricRatAlg k`. -/
theorem oddQuadricRatL_pow (k : ℕ) : oddQuadricRatL k ^ (2 * k + 1) = 0 := by
  rw [oddQuadricRatL_pow_eq, polyModX_pow]; rfl

/-- The rational sum class `S_ℚ = X⁺ + X⁻` inside `OddQuadricRatAlg k`. -/
noncomputable def oddQuadricRatS (k : ℕ) : OddQuadricRatAlg k :=
  ∑ j ∈ Finset.range (2 * k + 1),
    ((-1 : ℚ) ^ j * (2 : ℚ) ^ ((k : ℤ) - (j : ℤ))) • oddQuadricRatL k ^ j

/-- The half-spinor difference element `D_ℚ = X⁺ - X⁻` inside `OddQuadricRatAlg k`. -/
noncomputable def oddQuadricRatD (k : ℕ) : OddQuadricRatAlg k := ⟨0, 1⟩

/-- The first half-spinor bundle class `X⁺ = (S_ℚ + D_ℚ) / 2` inside `OddQuadricRatAlg k`. -/
noncomputable def oddQuadricRatXp (k : ℕ) : OddQuadricRatAlg k :=
  (1 / 2 : ℚ) • (oddQuadricRatS k + oddQuadricRatD k)

/-- The second half-spinor bundle class `X⁻ = (S_ℚ - D_ℚ) / 2` inside `OddQuadricRatAlg k`. -/
noncomputable def oddQuadricRatXm (k : ℕ) : OddQuadricRatAlg k :=
  (1 / 2 : ℚ) • (oddQuadricRatS k - oddQuadricRatD k)

/-- The difference coordinate of `oddQuadricRatS k` vanishes. -/
theorem oddQuadricRatS_diff (k : ℕ) : (oddQuadricRatS k).diff = 0 := by
  rw [oddQuadricRatS]
  induction (Finset.range (2 * k + 1)) using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, OddQuadricRatAlg.add_diff, OddQuadricRatAlg.smul_diff, ih,
      oddQuadricRatL_pow_eq]
    simp

/-- Scaling `oddQuadricRatS k` by `2^k` clears denominators into an integral-coefficient sum in
`oddQuadricRatL k`. -/
theorem oddQuadricRatS_eq_sum_zsmul (k : ℕ) :
    (2 : ℚ) ^ k • oddQuadricRatS k =
      ∑ j ∈ Finset.range (2 * k + 1),
        ((-1 : ℚ) ^ j * (2 : ℚ) ^ (2 * k - j)) • oddQuadricRatL k ^ j := by
  rw [oddQuadricRatS, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [Finset.mem_range] at hj; rw [smul_smul]; congr 1
  have h1 : (2 : ℚ) ^ k * (2 : ℚ) ^ ((k : ℤ) - (j : ℤ)) =
      (2 : ℚ) ^ ((k : ℤ) + ((k : ℤ) - (j : ℤ))) := by
    rw [← zpow_natCast, ← zpow_add₀ (by norm_num)]
  have h2 : (k : ℤ) + ((k : ℤ) - (j : ℤ)) = ((2 * k - j : ℕ) : ℤ) := by omega
  rw [mul_left_comm, h1, h2, zpow_natCast]

/-- In `OddQuadricRatAlg k`, `(2 + L) * S_ℚ = 2^(k + 1)`. -/
theorem oddQuadricRat_two_add_L_mul_S (k : ℕ) :
    (2 + oddQuadricRatL k) * oddQuadricRatS k = (2 : OddQuadricRatAlg k) ^ (k + 1) := by
  have h2k : (2 : ℚ) ^ k ≠ 0 := pow_ne_zero k (by norm_num)
  have hA : (2 + oddQuadricRatL k) * ((2 : ℚ) ^ k • oddQuadricRatS k) =
      (2 : OddQuadricRatAlg k) ^ (2 * k + 1) := by
    rw [oddQuadricRatS_eq_sum_zsmul]
    have hsum : ∑ j ∈ Finset.range (2 * k + 1),
        ((-1 : ℚ) ^ j * (2 : ℚ) ^ (2 * k - j)) • oddQuadricRatL k ^ j =
        ∑ j : Fin (2 * k + 1), (-1 : OddQuadricRatAlg k) ^ j.1 *
          (2 : OddQuadricRatAlg k) ^ (2 * k + 1 - 1 - j.1) * oddQuadricRatL k ^ j.1 := by
      rw [← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Algebra.smul_def, map_mul, map_pow, map_pow, map_neg, map_one]
      have h2eq : (algebraMap ℚ (OddQuadricRatAlg k)) 2 = 2 := map_ofNat _ 2
      have hexp : 2 * k + 1 - 1 - j.1 = 2 * k - j.1 := by omega
      rw [h2eq, hexp, mul_assoc]
    rw [hsum]
    have h := two_add_mul_alt_sum (2 * k + 1) (oddQuadricRatL k)
    rwa [neg_pow, oddQuadricRatL_pow, mul_zero, sub_zero] at h
  have h3 : (2 : ℚ) ^ k • ((2 + oddQuadricRatL k) * oddQuadricRatS k) =
      (2 : ℚ) ^ k • (2 : OddQuadricRatAlg k) ^ (k + 1) := by
    rw [← mul_smul_comm, hA, Algebra.smul_def, map_pow]
    have h2eq : (algebraMap ℚ (OddQuadricRatAlg k)) 2 = 2 := map_ofNat _ 2
    rw [h2eq, ← pow_add]; congr 1; omega
  calc (2 + oddQuadricRatL k) * oddQuadricRatS k
      = ((2 : ℚ) ^ k)⁻¹ • ((2 : ℚ) ^ k • ((2 + oddQuadricRatL k) * oddQuadricRatS k)) := by
        rw [smul_smul, inv_mul_cancel₀ h2k, one_smul]
    _ = ((2 : ℚ) ^ k)⁻¹ • ((2 : ℚ) ^ k • (2 : OddQuadricRatAlg k) ^ (k + 1)) := by rw [h3]
    _ = (2 : OddQuadricRatAlg k) ^ (k + 1) := by rw [smul_smul, inv_mul_cancel₀ h2k, one_smul]

/-- Evaluating `oddQuadricRatS k` at `L = 0` yields `2^k`. -/
theorem oddQuadricRatEval0_S (k : ℕ) :
    oddQuadricRatEval0 k (oddQuadricRatS k) = (2 : ℚ) ^ k := by
  have hmul := congrArg (oddQuadricRatEval0 k) (oddQuadricRat_two_add_L_mul_S k)
  have hL : oddQuadricRatEval0 k (oddQuadricRatL k) = 0 := by simp [oddQuadricRatL]
  simp only [map_mul, map_add, map_ofNat, hL, add_zero, map_pow, pow_succ'] at hmul
  exact mul_left_cancel₀ (by norm_num) hmul

/-- In `OddQuadricRatAlg k`, `L * D_ℚ = 0`. -/
theorem oddQuadricRatL_mul_D (k : ℕ) : oddQuadricRatL k * oddQuadricRatD k = 0 := by
  ext <;> simp [oddQuadricRatL, oddQuadricRatD]

/-- For `k ≥ 1`, `D_ℚ^2 = (-1)^k * L^(2k)` in `OddQuadricRatAlg k`. -/
theorem oddQuadricRatD_sq {k : ℕ} (hk : 1 ≤ k) :
    oddQuadricRatD k ^ 2 = ((-1 : ℚ) ^ k) • oddQuadricRatL k ^ (2 * k) := by
  rw [sq, oddQuadricRatL_pow_eq]; ext <;> simp [oddQuadricRatD, show k ≠ 0 by omega]

/-- In `OddQuadricRatAlg k`, `S_ℚ * D_ℚ = 2^k • D_ℚ`. -/
theorem oddQuadricRatS_mul_D (k : ℕ) :
    oddQuadricRatS k * oddQuadricRatD k = (2 : ℚ) ^ k • oddQuadricRatD k := by
  ext
  · simp [oddQuadricRatD, oddQuadricRatS_diff]
  · simp only [OddQuadricRatAlg.mul_diff, oddQuadricRatD, oddQuadricRatS_diff, mul_one,
      map_zero, zero_mul, add_zero, OddQuadricRatAlg.smul_diff]
    exact oddQuadricRatEval0_S k

/-- In `OddQuadricRatAlg k`, `L * X⁺ = 2^k - X⁺ - X⁻`. -/
theorem oddQuadricRatL_mul_Xp (k : ℕ) :
    oddQuadricRatL k * oddQuadricRatXp k =
      (2 : OddQuadricRatAlg k) ^ k - oddQuadricRatXp k - oddQuadricRatXm k := by
  have h1 : (2 + oddQuadricRatL k) * oddQuadricRatXp k =
      (2 : OddQuadricRatAlg k) ^ k + oddQuadricRatD k := by
    rw [oddQuadricRatXp, mul_smul_comm, mul_add, oddQuadricRat_two_add_L_mul_S, add_mul,
      oddQuadricRatL_mul_D, add_zero, pow_succ', smul_add]
    calc (1 / 2 : ℚ) • ((2 : OddQuadricRatAlg k) * (2 : OddQuadricRatAlg k) ^ k) +
          (1 / 2 : ℚ) • ((2 : OddQuadricRatAlg k) * oddQuadricRatD k)
        = (1 / 2 : ℚ) • ((2 : ℚ) • (2 : OddQuadricRatAlg k) ^ k) +
            (1 / 2 : ℚ) • ((2 : ℚ) • oddQuadricRatD k) := by
          simp only [Algebra.smul_def, map_ofNat]
      _ = (2 : OddQuadricRatAlg k) ^ k + oddQuadricRatD k := by
          rw [smul_smul, smul_smul]; norm_num
  have hD : oddQuadricRatXp k - oddQuadricRatXm k = oddQuadricRatD k := by
    rw [oddQuadricRatXp, oddQuadricRatXm]; module
  calc oddQuadricRatL k * oddQuadricRatXp k
      = (2 + oddQuadricRatL k) * oddQuadricRatXp k - 2 * oddQuadricRatXp k := by ring
    _ = (2 : OddQuadricRatAlg k) ^ k + (oddQuadricRatXp k - oddQuadricRatXm k) -
          2 * oddQuadricRatXp k := by rw [h1, hD]
    _ = (2 : OddQuadricRatAlg k) ^ k - oddQuadricRatXp k - oddQuadricRatXm k := by ring

/-- In `OddQuadricRatAlg k`, `L * X⁻ = 2^k - X⁺ - X⁻`. -/
theorem oddQuadricRatL_mul_Xm (k : ℕ) :
    oddQuadricRatL k * oddQuadricRatXm k =
      (2 : OddQuadricRatAlg k) ^ k - oddQuadricRatXp k - oddQuadricRatXm k := by
  have h1 : (2 + oddQuadricRatL k) * oddQuadricRatXm k =
      (2 : OddQuadricRatAlg k) ^ k - oddQuadricRatD k := by
    rw [oddQuadricRatXm, mul_smul_comm, mul_sub, oddQuadricRat_two_add_L_mul_S, add_mul,
      oddQuadricRatL_mul_D, add_zero, pow_succ', smul_sub]
    calc (1 / 2 : ℚ) • ((2 : OddQuadricRatAlg k) * (2 : OddQuadricRatAlg k) ^ k) -
          (1 / 2 : ℚ) • ((2 : OddQuadricRatAlg k) * oddQuadricRatD k)
        = (1 / 2 : ℚ) • ((2 : ℚ) • (2 : OddQuadricRatAlg k) ^ k) -
            (1 / 2 : ℚ) • ((2 : ℚ) • oddQuadricRatD k) := by
          simp only [Algebra.smul_def, map_ofNat]
      _ = (2 : OddQuadricRatAlg k) ^ k - oddQuadricRatD k := by
          rw [smul_smul, smul_smul]; norm_num
  have hD : oddQuadricRatXp k - oddQuadricRatXm k = oddQuadricRatD k := by
    rw [oddQuadricRatXp, oddQuadricRatXm]; module
  calc oddQuadricRatL k * oddQuadricRatXm k
      = (2 + oddQuadricRatL k) * oddQuadricRatXm k - 2 * oddQuadricRatXm k := by ring
    _ = (2 : OddQuadricRatAlg k) ^ k - (oddQuadricRatXp k - oddQuadricRatXm k) -
          2 * oddQuadricRatXm k := by rw [h1, hD]
    _ = (2 : OddQuadricRatAlg k) ^ k - oddQuadricRatXp k - oddQuadricRatXm k := by ring

private lemma oddQuadricRatS_sq_add_sub_mem {k : ℕ} (hk : 1 ≤ k) (sign : ℤ)
    (hsign : sign = 1 ∨ sign = -1) :
    ((1 / 4 : ℚ) • (oddQuadricRatS k ^ 2 + (sign : ℚ) • oddQuadricRatD k ^ 2)) ∈
      Submodule.span ℤ (Set.range (oddQuadricBasisVec (2 * k + 1) (oddQuadricRatL k)
        (oddQuadricRatXp k) (oddQuadricRatXm k))) := by
  set sp := Submodule.span ℤ (Set.range (oddQuadricBasisVec (2 * k + 1) (oddQuadricRatL k)
    (oddQuadricRatXp k) (oddQuadricRatXm k)))
  have hL_lt : ∀ j < 2 * k, oddQuadricRatL k ^ j ∈ sp := fun j hj ↦ by
    rw [← oddQuadricBasisVec_of_lt (m := 2 * k + 1) (L := oddQuadricRatL k)
      (Xp := oddQuadricRatXp k) (Xm := oddQuadricRatXm k) (i := ⟨j, by omega⟩) (by dsimp; omega)]
    exact Submodule.subset_span ⟨⟨j, by omega⟩, rfl⟩
  have hXp_mem : oddQuadricRatXp k ∈ sp := by
    rw [← oddQuadricBasisVec_plus (m := 2 * k + 1) (by omega) (oddQuadricRatL k)
      (oddQuadricRatXp k) (oddQuadricRatXm k)]
    exact Submodule.subset_span ⟨⟨2 * k, by omega⟩, rfl⟩
  have hXm_mem : oddQuadricRatXm k ∈ sp := by
    rw [← oddQuadricBasisVec_minus (2 * k + 1) (oddQuadricRatL k) (oddQuadricRatXp k)
      (oddQuadricRatXm k)]
    exact Submodule.subset_span ⟨⟨2 * k + 1, Nat.lt_succ_self _⟩, rfl⟩
  have hS_mem : oddQuadricRatS k ∈ sp := by
    rw [show oddQuadricRatS k = oddQuadricRatXp k + oddQuadricRatXm k by
      rw [oddQuadricRatXp, oddQuadricRatXm]; module]
    exact Submodule.add_mem sp hXp_mem hXm_mem
  have hL2k : (1 / 2 : ℚ) • oddQuadricRatL k ^ (2 * k) =
      ((2 : ℤ) ^ (k - 1)) • oddQuadricRatS k -
        ∑ j ∈ Finset.range (2 * k), ((-1 : ℤ) ^ j * (2 : ℤ) ^ (2 * k - 1 - j)) •
          oddQuadricRatL k ^ j := by
    have hSX := oddQuadricRatS_eq_sum_zsmul k
    rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one,
      (show Even (2 * k) from ⟨k, by omega⟩).neg_one_pow, one_smul] at hSX
    have hsum2 : ∑ j ∈ Finset.range (2 * k),
        ((-1 : ℚ) ^ j * (2 : ℚ) ^ (2 * k - j)) • oddQuadricRatL k ^ j =
        (2 : ℚ) • ∑ j ∈ Finset.range (2 * k),
          ((-1 : ℤ) ^ j * (2 : ℤ) ^ (2 * k - 1 - j)) • oddQuadricRatL k ^ j := by
      rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [Finset.mem_range] at hj; rw [← Int.cast_smul_eq_zsmul ℚ, smul_smul]; congr 1
      have hexp : 2 * k - j = (2 * k - 1 - j) + 1 := by omega
      push_cast; rw [hexp, pow_succ']; ring
    have hk_eq : (2 : ℚ) ^ k = (2 : ℚ) * ((2 : ℤ) ^ (k - 1) : ℚ) := by
      conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ]
      push_cast; ring
    have hS2 : (2 : ℚ) ^ k • oddQuadricRatS k =
        (2 : ℚ) • (((2 : ℤ) ^ (k - 1)) • oddQuadricRatS k) := by
      rw [hk_eq, ← smul_smul, ← Int.cast_smul_eq_zsmul ℚ]; simp
    rw [hS2, hsum2] at hSX
    have hL2k_div : oddQuadricRatL k ^ (2 * k) =
        (2 : ℚ) • (((2 : ℤ) ^ (k - 1)) • oddQuadricRatS k -
          ∑ j ∈ Finset.range (2 * k), ((-1 : ℤ) ^ j * (2 : ℤ) ^ (2 * k - 1 - j)) •
            oddQuadricRatL k ^ j) := by
      rw [smul_sub]
      calc oddQuadricRatL k ^ (2 * k)
          = (2 : ℚ) • ((2 : ℤ) ^ (k - 1) • oddQuadricRatS k) -
              (2 : ℚ) • ∑ j ∈ Finset.range (2 * k),
                ((-1 : ℤ) ^ j * (2 : ℤ) ^ (2 * k - 1 - j)) • oddQuadricRatL k ^ j := by
              rw [hSX]; abel
        _ = (2 : ℚ) • ((2 : ℤ) ^ (k - 1) • oddQuadricRatS k) -
              (2 : ℚ) • ∑ j ∈ Finset.range (2 * k),
                ((-1 : ℤ) ^ j * (2 : ℤ) ^ (2 * k - 1 - j)) • oddQuadricRatL k ^ j := rfl
    rw [hL2k_div, smul_smul]
    norm_num
  have hhalf_L2k_mem : (1 / 2 : ℚ) • oddQuadricRatL k ^ (2 * k) ∈ sp := by
    rw [hL2k]
    refine Submodule.sub_mem sp (Submodule.smul_mem sp _ hS_mem) ?_
    exact Submodule.sum_mem sp fun j hj ↦ Submodule.smul_mem sp _ (hL_lt j (Finset.mem_range.mp hj))
  have hS_sq := sq_alt_two_zpow_sum (k : ℤ) (oddQuadricRatL_pow k)
  rw [← oddQuadricRatS] at hS_sq
  have hS_sq_split : oddQuadricRatS k ^ 2 =
      (4 : ℚ) • ((∑ j ∈ Finset.range (2 * k - 1),
          ((-1 : ℤ) ^ j * ((j : ℤ) + 1) * (2 : ℤ) ^ (2 * k - 2 - j)) • oddQuadricRatL k ^ j) -
          (k : ℤ) • oddQuadricRatL k ^ (2 * k - 1)) +
        ((2 * k + 1 : ℤ) : ℚ) • oddQuadricRatL k ^ (2 * k) := by
    have h2k_eq : 2 * k = (2 * k - 1) + 1 := by omega
    rw [hS_sq, Finset.sum_range_succ]
    conv_lhs => lhs; rw [h2k_eq, Finset.sum_range_succ]
    have h2k_term : (-1 : ℚ) ^ (2 * k) * (((2 * k : ℕ) : ℚ) + 1) *
        (2 : ℚ) ^ (2 * (k : ℤ) - ((2 * k : ℕ) : ℤ)) = ((2 * k + 1 : ℤ) : ℚ) := by
      rw [(show Even (2 * k) from ⟨k, by omega⟩).neg_one_pow,
        show 2 * (k : ℤ) - ((2 * k : ℕ) : ℤ) = 0 by omega, zpow_zero]; push_cast; ring
    have h2km1_term : ((-1 : ℚ) ^ (2 * k - 1) * (((2 * k - 1 : ℕ) : ℚ) + 1) *
        (2 : ℚ) ^ (2 * (k : ℤ) - ((2 * k - 1 : ℕ) : ℤ))) • oddQuadricRatL k ^ (2 * k - 1) =
        (4 : ℚ) • -((k : ℤ) • oddQuadricRatL k ^ (2 * k - 1)) := by
      rw [(show Odd (2 * k - 1) from ⟨k - 1, by omega⟩).neg_one_pow,
        show 2 * (k : ℤ) - ((2 * k - 1 : ℕ) : ℤ) = 1 by omega, zpow_one,
        show ((2 * k - 1 : ℕ) : ℚ) + 1 = 2 * (k : ℚ) by
          rw [Nat.cast_sub (by omega)]; push_cast; ring,
        ← Int.cast_smul_eq_zsmul ℚ, smul_neg, ← neg_smul, smul_smul]
      congr 1; push_cast; ring
    have hmain_sum : ∑ j ∈ Finset.range (2 * k - 1),
        ((-1 : ℚ) ^ j * (j + 1 : ℚ) * (2 : ℚ) ^ (2 * (k : ℤ) - (j : ℤ))) •
          oddQuadricRatL k ^ j =
        (4 : ℚ) • ∑ j ∈ Finset.range (2 * k - 1),
          ((-1 : ℤ) ^ j * ((j : ℤ) + 1) * (2 : ℤ) ^ (2 * k - 2 - j)) •
            oddQuadricRatL k ^ j := by
      rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [Finset.mem_range] at hj; rw [← Int.cast_smul_eq_zsmul ℚ, smul_smul]; congr 1
      have hz : 2 * (k : ℤ) - (j : ℤ) = ((2 * k - 2 - j : ℕ) : ℤ) + 2 := by omega
      push_cast; rw [hz, zpow_add₀ (by norm_num), zpow_natCast]; ring
    simp_rw [← mul_assoc] at h2k_term h2km1_term ⊢
    rw [hmain_sum, h2km1_term, h2k_term, ← smul_add, ← sub_eq_add_neg]
  have heven_coef : ∃ c : ℤ, (2 * (k : ℤ) + 1) + sign * (-1 : ℤ) ^ k = 2 * c := by
    rcases neg_one_pow_eq_or ℤ k with h1 | h1 <;> rcases hsign with rfl | rfl
    · exact ⟨k + 1, by rw [h1]; omega⟩
    · exact ⟨k, by rw [h1]; omega⟩
    · exact ⟨k, by rw [h1]; omega⟩
    · exact ⟨k + 1, by rw [h1]; omega⟩
  rcases heven_coef with ⟨c, hc⟩
  rw [hS_sq_split, oddQuadricRatD_sq hk, smul_smul, add_assoc, ← add_smul]
  have hcoef_eq : ((2 * k + 1 : ℤ) : ℚ) + (sign : ℚ) * (-1 : ℚ) ^ k = (2 : ℚ) * (c : ℚ) := by
    have hc' := congrArg (Int.cast : ℤ → ℚ) hc; push_cast at hc' ⊢; exact hc'
  rw [hcoef_eq, smul_add, smul_smul, smul_smul]
  have h14 : (1 / 4 : ℚ) * (4 : ℚ) = 1 := by norm_num
  have hsecond : ((1 / 4 : ℚ) * (2 * (c : ℚ))) • oddQuadricRatL k ^ (2 * k) =
      c • ((1 / 2 : ℚ) • oddQuadricRatL k ^ (2 * k)) := by
    rw [← Int.cast_smul_eq_zsmul ℚ, smul_smul]; congr 1; ring
  rw [h14, one_smul, hsecond]
  refine Submodule.add_mem sp ?_ (Submodule.smul_mem sp c hhalf_L2k_mem)
  refine Submodule.sub_mem sp ?_ (Submodule.smul_mem sp _ (hL_lt (2 * k - 1) (by omega)))
  exact Submodule.sum_mem sp fun j hj ↦
    Submodule.smul_mem sp _ (hL_lt j (by rw [Finset.mem_range] at hj; omega))

private theorem oddQuadricRatL_pow_mem_span {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    oddQuadricRatL k ^ n ∈
      Submodule.span ℤ (Set.range (oddQuadricBasisVec (2 * k + 1) (oddQuadricRatL k)
        (oddQuadricRatXp k) (oddQuadricRatXm k))) := by
  set sp := Submodule.span ℤ (Set.range (oddQuadricBasisVec (2 * k + 1) (oddQuadricRatL k)
    (oddQuadricRatXp k) (oddQuadricRatXm k)))
  by_cases hn : n < 2 * k
  · rw [← oddQuadricBasisVec_of_lt (m := 2 * k + 1) (L := oddQuadricRatL k)
      (Xp := oddQuadricRatXp k) (Xm := oddQuadricRatXm k) (i := ⟨n, by omega⟩) (by dsimp; omega)]
    exact Submodule.subset_span ⟨⟨n, by omega⟩, rfl⟩
  · by_cases hn' : n = 2 * k
    · subst hn'
      have hSX := oddQuadricRatS_eq_sum_zsmul k
      rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one,
        (show Even (2 * k) from ⟨k, by omega⟩).neg_one_pow, one_smul] at hSX
      have hS : oddQuadricRatS k = oddQuadricRatXp k + oddQuadricRatXm k := by
        rw [oddQuadricRatXp, oddQuadricRatXm]; module
      have hLlast : oddQuadricRatL k ^ (2 * k) =
          ((2 : ℤ) ^ k) • (oddQuadricRatXp k + oddQuadricRatXm k) -
            ∑ j ∈ Finset.range (2 * k),
              ((-1 : ℤ) ^ j * (2 : ℤ) ^ (2 * k - j)) • oddQuadricRatL k ^ j := by
        have h1 : (2 : ℚ) ^ k • oddQuadricRatS k =
            ((2 : ℤ) ^ k) • (oddQuadricRatXp k + oddQuadricRatXm k) := by
          rw [hS, ← Int.cast_smul_eq_zsmul ℚ]; push_cast; rfl
        have h2 : ∑ j ∈ Finset.range (2 * k),
            ((-1 : ℚ) ^ j * (2 : ℚ) ^ (2 * k - j)) • oddQuadricRatL k ^ j =
            ∑ j ∈ Finset.range (2 * k),
              ((-1 : ℤ) ^ j * (2 : ℤ) ^ (2 * k - j)) • oddQuadricRatL k ^ j := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [← Int.cast_smul_eq_zsmul ℚ]; push_cast; rfl
        rw [h1, h2] at hSX
        exact eq_sub_of_add_eq' hSX.symm
      rw [hLlast]
      refine Submodule.sub_mem sp (Submodule.smul_mem sp _ (Submodule.add_mem sp ?_ ?_)) ?_
      · rw [← oddQuadricBasisVec_plus (m := 2 * k + 1) (by omega) (oddQuadricRatL k)
          (oddQuadricRatXp k) (oddQuadricRatXm k)]
        exact Submodule.subset_span ⟨⟨2 * k, by omega⟩, rfl⟩
      · rw [← oddQuadricBasisVec_minus (2 * k + 1) (oddQuadricRatL k) (oddQuadricRatXp k)
          (oddQuadricRatXm k)]
        exact Submodule.subset_span ⟨⟨2 * k + 1, Nat.lt_succ_self _⟩, rfl⟩
      · refine Submodule.sum_mem sp fun j hj ↦ Submodule.smul_mem sp _ ?_
        rw [Finset.mem_range] at hj
        rw [← oddQuadricBasisVec_of_lt (m := 2 * k + 1) (L := oddQuadricRatL k)
          (Xp := oddQuadricRatXp k) (Xm := oddQuadricRatXm k) (i := ⟨j, by omega⟩)
          (by dsimp; omega)]
        exact Submodule.subset_span ⟨⟨j, by omega⟩, rfl⟩
    · have hge : 2 * k + 1 ≤ n := by omega
      have h0 : oddQuadricRatL k ^ n = 0 := by
        rw [← Nat.add_sub_cancel' hge, pow_add, oddQuadricRatL_pow, zero_mul]
      rw [h0]; exact Submodule.zero_mem sp

/-- The canonical integral `K`-theory ring of a `2k`-dimensional smooth complex quadric
(`m = 2k + 1`, `k ≥ 1`), realized as `Subring.closure {L, X⁺, X⁻}` inside `OddQuadricRatAlg k`. -/
noncomputable def OddQuadricKRing (k : ℕ) : Subring (OddQuadricRatAlg k) :=
  Subring.closure
    ({oddQuadricRatL k, oddQuadricRatXp k, oddQuadricRatXm k} : Set (OddQuadricRatAlg k))

/-- The nilpotent hyperplane generator `L = 𝒪(1) - 1` inside `OddQuadricKRing k`. -/
noncomputable def oddQuadricL (k : ℕ) : OddQuadricKRing k :=
  ⟨oddQuadricRatL k, Subring.subset_closure (by simp)⟩

/-- The first half-spinor bundle class `X⁺` inside `OddQuadricKRing k`. -/
noncomputable def oddQuadricXPlus (k : ℕ) : OddQuadricKRing k :=
  ⟨oddQuadricRatXp k, Subring.subset_closure (by simp)⟩

/-- The second half-spinor bundle class `X⁻` inside `OddQuadricKRing k`. -/
noncomputable def oddQuadricXMinus (k : ℕ) : OddQuadricKRing k :=
  ⟨oddQuadricRatXm k, Subring.subset_closure (by simp)⟩

@[simp]
theorem coe_oddQuadricL (k : ℕ) :
    ((oddQuadricL k : OddQuadricKRing k) : OddQuadricRatAlg k) = oddQuadricRatL k := rfl

@[simp]
theorem coe_oddQuadricXPlus (k : ℕ) :
    ((oddQuadricXPlus k : OddQuadricKRing k) : OddQuadricRatAlg k) = oddQuadricRatXp k := rfl

@[simp]
theorem coe_oddQuadricXMinus (k : ℕ) :
    ((oddQuadricXMinus k : OddQuadricKRing k) : OddQuadricRatAlg k) = oddQuadricRatXm k := rfl

private theorem mem_oddQuadricKRing_iff_mem_span {k : ℕ} (hk : 1 ≤ k) (z : OddQuadricRatAlg k) :
    z ∈ OddQuadricKRing k ↔
      z ∈ Submodule.span ℤ (Set.range (oddQuadricBasisVec (2 * k + 1) (oddQuadricRatL k)
        (oddQuadricRatXp k) (oddQuadricRatXm k))) := by
  set sp := Submodule.span ℤ (Set.range (oddQuadricBasisVec (2 * k + 1) (oddQuadricRatL k)
    (oddQuadricRatXp k) (oddQuadricRatXm k)))
  have h1 : (1 : OddQuadricRatAlg k) ∈ sp := by simpa using oddQuadricRatL_pow_mem_span hk 0
  have hXp_mem : oddQuadricRatXp k ∈ sp := by
    rw [← oddQuadricBasisVec_plus (m := 2 * k + 1) (by omega) (oddQuadricRatL k)
      (oddQuadricRatXp k) (oddQuadricRatXm k)]
    exact Submodule.subset_span ⟨⟨2 * k, by omega⟩, rfl⟩
  have hXm_mem : oddQuadricRatXm k ∈ sp := by
    rw [← oddQuadricBasisVec_minus (2 * k + 1) (oddQuadricRatL k) (oddQuadricRatXp k)
      (oddQuadricRatXm k)]
    exact Submodule.subset_span ⟨⟨2 * k + 1, Nat.lt_succ_self _⟩, rfl⟩
  have h2k_1 : (2 : OddQuadricRatAlg k) ^ k = ((2 : ℤ) ^ k) • (1 : OddQuadricRatAlg k) := by
    rw [zsmul_eq_mul, mul_one]; push_cast; rfl
  have hL_mul_sp : ∀ w ∈ sp, oddQuadricRatL k * w ∈ sp := by
    intro w hw
    induction hw using Submodule.span_induction with
    | mem x hx =>
      rcases hx with ⟨i, rfl⟩; have hilt := i.isLt
      by_cases hi : i.1 + 1 < 2 * k + 1
      · rw [oddQuadricBasisVec_of_lt hi, ← pow_succ']
        exact oddQuadricRatL_pow_mem_span hk (i.1 + 1)
      · by_cases hi' : i.1 + 1 = 2 * k + 1
        · rw [oddQuadricBasisVec_of_eq_sub_one hi', oddQuadricRatL_mul_Xp, h2k_1]
          exact Submodule.sub_mem sp (Submodule.sub_mem sp (Submodule.smul_mem sp _ h1) hXp_mem)
            hXm_mem
        · rw [oddQuadricBasisVec_of_eq_m (by omega), oddQuadricRatL_mul_Xm, h2k_1]
          exact Submodule.sub_mem sp (Submodule.sub_mem sp (Submodule.smul_mem sp _ h1) hXp_mem)
            hXm_mem
    | zero => rw [mul_zero]; exact Submodule.zero_mem sp
    | add x y _ _ hx hy => rw [mul_add]; exact Submodule.add_mem sp hx hy
    | smul a x _ hx => rw [mul_smul_comm]; exact Submodule.smul_mem sp a hx
  have hL_pow_mul_sp : ∀ n : ℕ, ∀ w ∈ sp, oddQuadricRatL k ^ n * w ∈ sp := by
    intro n; induction n with
    | zero => intro w hw; simpa using hw
    | succ n ih => intro w hw; rw [pow_succ', mul_assoc]; exact hL_mul_sp _ (ih w hw)
  have hSD := oddQuadricRatS_mul_D k
  have hD : oddQuadricRatXp k - oddQuadricRatXm k = oddQuadricRatD k := by
    rw [oddQuadricRatXp, oddQuadricRatXm]; module
  have h2k : (2 : ℚ) ^ k = (2 : ℚ) * (2 : ℚ) ^ (k - 1) := by
    conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ']
  have h2mul : ∀ x : OddQuadricRatAlg k, (2 : OddQuadricRatAlg k) * x = (2 : ℚ) • x := fun x ↦ by
    rw [← map_ofNat (algebraMap ℚ (OddQuadricRatAlg k)) 2, ← Algebra.smul_def]
  have hXp_sq : oddQuadricRatXp k ^ 2 ∈ sp := by
    have hpow2 : (1 / 2 : ℚ) ^ 2 = (1 / 4 : ℚ) := by norm_num
    have hid : oddQuadricRatXp k ^ 2 =
        (1 / 4 : ℚ) • (oddQuadricRatS k ^ 2 + ((1 : ℤ) : ℚ) • oddQuadricRatD k ^ 2) +
          ((2 : ℤ) ^ (k - 1)) • (oddQuadricRatXp k - oddQuadricRatXm k) := by
      rw [hD, ← Int.cast_smul_eq_zsmul ℚ, oddQuadricRatXp, smul_pow, add_sq, hpow2, smul_add,
        smul_add, mul_assoc, hSD, h2mul, smul_smul, smul_smul, h2k]
      simp only [Int.cast_one, one_smul, Int.cast_pow, Int.cast_ofNat]
      have hhalf2 : (1 / 4 : ℚ) * 2 * (2 * (2 : ℚ) ^ (k - 1)) = (2 : ℚ) ^ (k - 1) := by ring
      rw [hhalf2]
      module
    rw [hid]
    exact Submodule.add_mem sp (oddQuadricRatS_sq_add_sub_mem hk 1 (Or.inl rfl))
      (Submodule.smul_mem sp _ (Submodule.sub_mem sp hXp_mem hXm_mem))
  have hXm_sq : oddQuadricRatXm k ^ 2 ∈ sp := by
    have hpow2 : (1 / 2 : ℚ) ^ 2 = (1 / 4 : ℚ) := by norm_num
    have hid : oddQuadricRatXm k ^ 2 =
        (1 / 4 : ℚ) • (oddQuadricRatS k ^ 2 + ((1 : ℤ) : ℚ) • oddQuadricRatD k ^ 2) -
          ((2 : ℤ) ^ (k - 1)) • (oddQuadricRatXp k - oddQuadricRatXm k) := by
      rw [hD, ← Int.cast_smul_eq_zsmul ℚ, oddQuadricRatXm, smul_pow, sub_sq, hpow2, smul_add,
        smul_sub, mul_assoc, hSD, h2mul, smul_smul, smul_smul, h2k]
      simp only [Int.cast_one, one_smul, Int.cast_pow, Int.cast_ofNat]
      have hhalf2 : (1 / 4 : ℚ) * 2 * (2 * (2 : ℚ) ^ (k - 1)) = (2 : ℚ) ^ (k - 1) := by ring
      rw [hhalf2]
      module
    rw [hid]
    exact Submodule.sub_mem sp (oddQuadricRatS_sq_add_sub_mem hk 1 (Or.inl rfl))
      (Submodule.smul_mem sp _ (Submodule.sub_mem sp hXp_mem hXm_mem))
  have hXp_Xm : oddQuadricRatXp k * oddQuadricRatXm k ∈ sp := by
    have hid : oddQuadricRatXp k * oddQuadricRatXm k =
        (1 / 4 : ℚ) • (oddQuadricRatS k ^ 2 + ((-1 : ℤ) : ℚ) • oddQuadricRatD k ^ 2) := by
      rw [oddQuadricRatXp, oddQuadricRatXm, mul_smul_comm, smul_mul_assoc, smul_smul,
        ← sq_sub_sq, show (1 / 2 : ℚ) * (1 / 2) = 1 / 4 by norm_num]
      simp only [Int.cast_neg, Int.cast_one, neg_smul, one_smul]
      module
    rw [hid]; exact oddQuadricRatS_sq_add_sub_mem hk (-1) (Or.inr rfl)
  have hX_mul_sp : ∀ (X : OddQuadricRatAlg k), X = oddQuadricRatXp k ∨ X = oddQuadricRatXm k →
      ∀ w ∈ sp, X * w ∈ sp := by
    intro X hX w hw
    induction hw using Submodule.span_induction with
    | mem x hx =>
      rcases hx with ⟨i, rfl⟩; have hilt := i.isLt
      by_cases hi : i.1 + 1 < 2 * k + 1
      · rw [oddQuadricBasisVec_of_lt hi, mul_comm]
        rcases hX with rfl | rfl
        · exact hL_pow_mul_sp i.1 _ hXp_mem
        · exact hL_pow_mul_sp i.1 _ hXm_mem
      · by_cases hi' : i.1 + 1 = 2 * k + 1
        · rw [oddQuadricBasisVec_of_eq_sub_one hi']
          rcases hX with rfl | rfl
          · simpa [sq] using hXp_sq
          · rw [mul_comm]; exact hXp_Xm
        · rw [oddQuadricBasisVec_of_eq_m (by omega)]
          rcases hX with rfl | rfl
          · exact hXp_Xm
          · simpa [sq] using hXm_sq
    | zero => rw [mul_zero]; exact Submodule.zero_mem sp
    | add x y _ _ hx hy => rw [mul_add]; exact Submodule.add_mem sp hx hy
    | smul a x _ hx => rw [mul_smul_comm]; exact Submodule.smul_mem sp a hx
  let spSubring : Subring (OddQuadricRatAlg k) :=
    { carrier := sp, zero_mem' := Submodule.zero_mem sp, one_mem' := h1,
      add_mem' := Submodule.add_mem sp, neg_mem' := Submodule.neg_mem sp,
      mul_mem' := fun {a b} ha hb ↦ by
        induction ha using Submodule.span_induction with
        | mem x hx =>
          rcases hx with ⟨i, rfl⟩; have hilt := i.isLt
          by_cases hi : i.1 + 1 < 2 * k + 1
          · rw [oddQuadricBasisVec_of_lt hi]; exact hL_pow_mul_sp i.1 b hb
          · by_cases hi' : i.1 + 1 = 2 * k + 1
            · rw [oddQuadricBasisVec_of_eq_sub_one hi']
              exact hX_mul_sp _ (Or.inl rfl) b hb
            · rw [oddQuadricBasisVec_of_eq_m (by omega)]; exact hX_mul_sp _ (Or.inr rfl) b hb
        | zero => rw [zero_mul]; exact Submodule.zero_mem sp
        | add x y _ _ hx hy => rw [add_mul]; exact Submodule.add_mem sp hx hy
        | smul c x _ hx => rw [smul_mul_assoc]; exact Submodule.smul_mem sp c hx }
  constructor
  · intro hz
    have hle : OddQuadricKRing k ≤ spSubring := by
      rw [OddQuadricKRing, Subring.closure_le]
      rintro y (rfl | rfl | rfl)
      · have hL1 : oddQuadricRatL k ∈ sp := by
          simpa only [pow_one] using oddQuadricRatL_pow_mem_span hk 1
        exact hL1
      · exact hXp_mem
      · exact hXm_mem
    exact hle hz
  · intro hz
    induction hz using Submodule.span_induction with
    | mem x hx =>
      rcases hx with ⟨i, rfl⟩; have hilt := i.isLt
      by_cases hi : i.1 + 1 < 2 * k + 1
      · rw [oddQuadricBasisVec_of_lt hi]; exact pow_mem (Subring.subset_closure (by simp)) i.1
      · by_cases hi' : i.1 + 1 = 2 * k + 1
        · rw [oddQuadricBasisVec_of_eq_sub_one hi']
          exact Subring.subset_closure (by simp)
        · rw [oddQuadricBasisVec_of_eq_m (by omega)]; exact Subring.subset_closure (by simp)
    | zero => exact zero_mem _
    | add x y _ _ hx hy => exact add_mem hx hy
    | smul c x _ hx => exact zsmul_mem hx c

private lemma diff_oddQuadricBasisVec_smul (k : ℕ) (g' : Fin (2 * k + 2) → ℚ)
    (j : Fin (2 * k + 2)) :
    (g' j • oddQuadricBasisVec (2 * k + 1) (oddQuadricRatL k)
        (oddQuadricRatXp k) (oddQuadricRatXm k) j).diff =
      (if j = ⟨2 * k, by omega⟩ then (1 / 2 : ℚ) * g' ⟨2 * k, by omega⟩ else 0) +
        (if j = ⟨2 * k + 1, Nat.lt_succ_self _⟩ then
          -(1 / 2 : ℚ) * g' ⟨2 * k + 1, Nat.lt_succ_self _⟩ else 0) := by
  let plusIdx : Fin (2 * k + 2) := ⟨2 * k, by omega⟩
  let minusIdx : Fin (2 * k + 2) := ⟨2 * k + 1, Nat.lt_succ_self _⟩
  have hjlt := j.isLt
  by_cases hj : j.1 + 1 < 2 * k + 1
  · have hne1 : j ≠ plusIdx := fun h ↦ by
      have := congrArg Fin.val h; dsimp [plusIdx] at this; omega
    have hne2 : j ≠ minusIdx := fun h ↦ by
      have := congrArg Fin.val h; dsimp [minusIdx] at this; omega
    rw [oddQuadricBasisVec_of_lt hj, oddQuadricRatL_pow_eq]
    simp [plusIdx, minusIdx, hne1, hne2]
  · by_cases hj' : j.1 + 1 = 2 * k + 1
    · have heq : j = plusIdx := Fin.ext (by dsimp [plusIdx]; omega)
      have hne : plusIdx ≠ minusIdx := by
        intro h; have := congrArg Fin.val h; dsimp [plusIdx, minusIdx] at this; omega
      subst heq
      rw [oddQuadricBasisVec_of_eq_sub_one rfl, oddQuadricRatXp]
      simp only [plusIdx, minusIdx, hne, ite_true, ite_false, add_zero, OddQuadricRatAlg.smul_diff,
        OddQuadricRatAlg.add_diff, oddQuadricRatS_diff]
      simp [oddQuadricRatD]; ring
    · have heq : j = minusIdx := Fin.ext (by dsimp [minusIdx]; omega)
      have hne : minusIdx ≠ plusIdx := by
        intro h; have := congrArg Fin.val h; dsimp [plusIdx, minusIdx] at this; omega
      subst heq
      rw [oddQuadricBasisVec_of_eq_m rfl, oddQuadricRatXm]
      simp only [plusIdx, minusIdx, hne, ite_true, ite_false, zero_add, OddQuadricRatAlg.smul_diff,
        OddQuadricRatAlg.sub_diff, oddQuadricRatS_diff]
      simp [oddQuadricRatD]; ring

private theorem linearIndependent_oddQuadricRat (k : ℕ) :
    LinearIndependent ℚ (oddQuadricBasisVec (2 * k + 1) (oddQuadricRatL k)
      (oddQuadricRatXp k) (oddQuadricRatXm k)) := by
  have hpb_li : LinearIndependent ℚ (fun i : Fin (2 * k + 1) ↦ polyModX (2 * k + 1) ^ i.1) :=
    linearIndependent_polyModX_pow (2 * k + 1)
  let plusIdx : Fin (2 * k + 2) := ⟨2 * k, by omega⟩
  let minusIdx : Fin (2 * k + 2) := ⟨2 * k + 1, Nat.lt_succ_self _⟩
  let diffHom : OddQuadricRatAlg k →ₗ[ℚ] ℚ :=
    { toFun := OddQuadricRatAlg.diff, map_add' _ _ := rfl, map_smul' _ _ := rfl }
  let polyHom : OddQuadricRatAlg k →ₗ[ℚ] PolyModXPow (2 * k + 1) :=
    { toFun := OddQuadricRatAlg.poly, map_add' _ _ := rfl, map_smul' _ _ := rfl }
  rw [linearIndependent_iff']
  intro s g hg i hi
  let g' : Fin (2 * k + 2) → ℚ := fun j ↦ if j ∈ s then g j else 0
  have hg' : ∑ j : Fin (2 * k + 2), g' j • oddQuadricBasisVec (2 * k + 1) (oddQuadricRatL k)
      (oddQuadricRatXp k) (oddQuadricRatXm k) j = 0 := by
    calc
      ∑ j : Fin (2 * k + 2), g' j • oddQuadricBasisVec (2 * k + 1) (oddQuadricRatL k)
          (oddQuadricRatXp k) (oddQuadricRatXm k) j
          = ∑ j ∈ s, g' j • oddQuadricBasisVec (2 * k + 1) (oddQuadricRatL k)
              (oddQuadricRatXp k) (oddQuadricRatXm k) j := by
            symm; refine Finset.sum_subset (Finset.subset_univ s) fun j _ hj ↦ ?_; simp [g', hj]
      _ = ∑ j ∈ s, g j • oddQuadricBasisVec (2 * k + 1) (oddQuadricRatL k)
              (oddQuadricRatXp k) (oddQuadricRatXm k) j :=
            Finset.sum_congr rfl fun j hj ↦ by simp [g', hj]
      _ = 0 := hg
  have hdiff_eq : g' plusIdx = g' minusIdx := by
    have h0 := congrArg diffHom hg'
    rw [map_zero, map_sum] at h0
    simp_rw [show ∀ j, diffHom (g' j • oddQuadricBasisVec (2 * k + 1) (oddQuadricRatL k)
      (oddQuadricRatXp k) (oddQuadricRatXm k) j) = _ from diff_oddQuadricBasisVec_smul k g',
      Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at h0
    dsimp [plusIdx, minusIdx]; linarith
  let c' : Fin (2 * k + 1) → ℚ := fun j ↦
    (if j.1 < 2 * k then g' ⟨j.1, by omega⟩ else 0) +
      g' plusIdx * ((-1 : ℚ) ^ j.1 * (2 : ℚ) ^ ((k : ℤ) - (j.1 : ℤ)))
  have hsum_c' : ∑ j : Fin (2 * k + 1), c' j • polyModX (2 * k + 1) ^ j.1 = 0 := by
    have h0 := congrArg polyHom hg'
    rw [map_zero, map_sum] at h0
    have hpoly_S : polyHom (oddQuadricRatS k) =
        ∑ j : Fin (2 * k + 1), ((-1 : ℚ) ^ j.1 * (2 : ℚ) ^ ((k : ℤ) - (j.1 : ℤ))) •
          polyModX (2 * k + 1) ^ j.1 := by
      rw [oddQuadricRatS, map_sum, ← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [map_smul]; dsimp [polyHom]; rw [oddQuadricRatL_pow_eq]
    have hsplit : ∑ j : Fin (2 * k + 2), polyHom (g' j • oddQuadricBasisVec (2 * k + 1)
        (oddQuadricRatL k) (oddQuadricRatXp k) (oddQuadricRatXm k) j) =
        (∑ j : Fin (2 * k + 1), (if j.1 < 2 * k then g' ⟨j.1, by omega⟩ else 0) •
          polyModX (2 * k + 1) ^ j.1) + g' plusIdx • polyHom (oddQuadricRatS k) := by
      rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
      have hmain : ∀ j : Fin (2 * k),
          polyHom (g' j.castSucc.castSucc • oddQuadricBasisVec (2 * k + 1) (oddQuadricRatL k)
            (oddQuadricRatXp k) (oddQuadricRatXm k) j.castSucc.castSucc) =
            (if j.1 < 2 * k then g' ⟨j.1, by omega⟩ else 0) • polyModX (2 * k + 1) ^ j.1 := by
        intro j
        have hj : j.castSucc.castSucc.1 + 1 < 2 * k + 1 := by simp [j.isLt]
        rw [map_smul, oddQuadricBasisVec_of_lt hj, oddQuadricRatL_pow_eq]
        simp [j.isLt]; rfl
      have hlast1 : polyHom (g' (Fin.last (2 * k)).castSucc •
          oddQuadricBasisVec (2 * k + 1) (oddQuadricRatL k) (oddQuadricRatXp k)
            (oddQuadricRatXm k) (Fin.last (2 * k)).castSucc) =
          g' plusIdx • polyHom (oddQuadricRatXp k) := by
        have heq : (Fin.last (2 * k)).castSucc = plusIdx := Fin.ext rfl
        rw [heq, oddQuadricBasisVec_of_eq_sub_one rfl, map_smul]
      have hlast2 : polyHom (g' (Fin.last (2 * k + 1)) •
          oddQuadricBasisVec (2 * k + 1) (oddQuadricRatL k) (oddQuadricRatXp k)
            (oddQuadricRatXm k) (Fin.last (2 * k + 1))) =
          g' plusIdx • polyHom (oddQuadricRatXm k) := by
        have heq : Fin.last (2 * k + 1) = minusIdx := Fin.ext rfl
        rw [heq, oddQuadricBasisVec_of_eq_m rfl, hdiff_eq, map_smul]
      have hzero_top : (if (Fin.last (2 * k) : Fin (2 * k + 1)).1 < 2 * k then
          g' ⟨(Fin.last (2 * k)).1, by omega⟩ else 0) • polyModX (2 * k + 1) ^ (2 * k) = 0 := by
        simp
      have hS_add : polyHom (oddQuadricRatS k) =
          polyHom (oddQuadricRatXp k) + polyHom (oddQuadricRatXm k) := by
        rw [← map_add]; congr 1; rw [oddQuadricRatXp, oddQuadricRatXm]; module
      rw [Fin.sum_univ_castSucc (n := 2 * k) (fun j : Fin (2 * k + 1) ↦
        (if j.1 < 2 * k then g' ⟨j.1, by omega⟩ else 0) • polyModX (2 * k + 1) ^ j.1)]
      simp only [Fin.val_castSucc, Fin.val_last] at hzero_top ⊢
      rw [hzero_top, add_zero, hlast1, hlast2, hS_add, smul_add]
      have hsum_eq : ∑ j : Fin (2 * k), polyHom (g' j.castSucc.castSucc •
          oddQuadricBasisVec (2 * k + 1) (oddQuadricRatL k) (oddQuadricRatXp k)
            (oddQuadricRatXm k) j.castSucc.castSucc) =
          ∑ j : Fin (2 * k), (if j.1 < 2 * k then g' ⟨j.1, by omega⟩ else 0) •
            polyModX (2 * k + 1) ^ j.1 := Finset.sum_congr rfl fun j _ ↦ hmain j
      rw [hsum_eq]; ring
    have hc'_eq : ∑ j : Fin (2 * k + 1), c' j • polyModX (2 * k + 1) ^ j.1 =
        (∑ j : Fin (2 * k + 1), (if j.1 < 2 * k then g' ⟨j.1, by omega⟩ else 0) •
          polyModX (2 * k + 1) ^ j.1) + g' plusIdx • polyHom (oddQuadricRatS k) := by
      simp only [c', add_smul, Finset.sum_add_distrib, hpoly_S, Finset.smul_sum, smul_smul]
    rw [hc'_eq, ← hsplit, h0]
  have hc'_zero : ∀ j : Fin (2 * k + 1), c' j = 0 := fun j ↦
    (linearIndependent_iff'.mp hpb_li) Finset.univ c' hsum_c' j (Finset.mem_univ j)
  have hlast_c := hc'_zero ⟨2 * k, Nat.lt_succ_self _⟩
  have hcoef_ne : (-1 : ℚ) ^ (2 * k) * (2 : ℚ) ^ ((k : ℤ) - ((2 * k : ℕ) : ℤ)) ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (by norm_num)) (zpow_ne_zero _ (by norm_num))
  have hgplus : g' plusIdx = 0 := by
    simp only [c', lt_self_iff_false, ite_false, zero_add] at hlast_c
    exact eq_zero_of_ne_zero_of_mul_right_eq_zero hcoef_ne hlast_c
  have hilt := i.isLt
  by_cases hi_lt : i.1 < 2 * k
  · have hic := hc'_zero ⟨i.1, by omega⟩
    simp only [c', hi_lt, ite_true, hgplus, zero_mul, add_zero] at hic
    simpa [g', hi] using hic
  · by_cases hi_eq : i.1 = 2 * k
    · have heq : i = plusIdx := Fin.ext (by dsimp [plusIdx]; omega)
      rw [heq] at hi ⊢; simpa [g', hi] using hgplus
    · have heq : i = minusIdx := Fin.ext (by dsimp [minusIdx]; omega)
      subst heq
      have hm : g' minusIdx = 0 := by rw [← hdiff_eq]; exact hgplus
      simpa [g', hi] using hm

/-- The canonical integral quadric model `OddQuadricKRing k` satisfies `IsOddQuadricKBasis` for
every `k ≥ 1` (`m = 2k + 1 ≥ 3`). -/
theorem isOddQuadricKBasis_oddQuadricKRing {k : ℕ} (hk : 1 ≤ k) :
    IsOddQuadricKBasis (2 * k + 1) (1 + oddQuadricL k) (oddQuadricXPlus k)
      (oddQuadricXMinus k) := by
  have hsubL : (1 + oddQuadricL k) - 1 = oddQuadricL k := by ring
  have hmap : ((OddQuadricKRing k).subtype.toIntLinearMap ∘
      oddQuadricBasisVec (2 * k + 1) (oddQuadricL k) (oddQuadricXPlus k) (oddQuadricXMinus k)) =
      oddQuadricBasisVec (2 * k + 1) (oddQuadricRatL k) (oddQuadricRatXp k)
        (oddQuadricRatXm k) := by
    funext i; have hilt := i.isLt
    by_cases hi : i.1 + 1 < 2 * k + 1
    · simp [oddQuadricBasisVec_of_lt hi]
    · by_cases hi' : i.1 + 1 = 2 * k + 1
      · dsimp only [Function.comp_apply]
        rw [oddQuadricBasisVec_of_eq_sub_one hi', oddQuadricBasisVec_of_eq_sub_one hi']; rfl
      · dsimp only [Function.comp_apply]
        rw [oddQuadricBasisVec_of_eq_m (by omega), oddQuadricBasisVec_of_eq_m (by omega)]; rfl
  refine ⟨⟨k, rfl⟩, by omega, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hsubL]; ext <;> simp [oddQuadricRatL_pow]
  · rw [hsubL]; apply Subtype.ext; push_cast
    rw [show (2 * k) / 2 = k by omega]; exact oddQuadricRatL_mul_Xp k
  · rw [hsubL]; apply Subtype.ext; push_cast
    rw [show (2 * k) / 2 = k by omega]; exact oddQuadricRatL_mul_Xm k
  · rw [hsubL]
    have hli_rat : LinearIndependent ℤ (oddQuadricBasisVec (2 * k + 1) (oddQuadricRatL k)
        (oddQuadricRatXp k) (oddQuadricRatXm k)) :=
      (linearIndependent_oddQuadricRat k).restrict_scalars (smul_left_injective ℤ one_ne_zero)
    rw [← hmap] at hli_rat
    exact LinearIndependent.of_comp (OddQuadricKRing k).subtype.toIntLinearMap hli_rat
  · rw [hsubL, eq_top_iff]
    rintro ⟨z, hz⟩ _
    rw [mem_oddQuadricKRing_iff_mem_span hk] at hz
    have hmap_span : Submodule.map (OddQuadricKRing k).subtype.toIntLinearMap
        (Submodule.span ℤ (Set.range (oddQuadricBasisVec (2 * k + 1) (oddQuadricL k)
          (oddQuadricXPlus k) (oddQuadricXMinus k)))) =
        Submodule.span ℤ (Set.range (oddQuadricBasisVec (2 * k + 1) (oddQuadricRatL k)
          (oddQuadricRatXp k) (oddQuadricRatXm k))) := by
      rw [Submodule.map_span, ← Set.range_comp, hmap]
    rw [← hmap_span] at hz
    rcases hz with ⟨w, hw, hweq⟩
    have hw_eq : w = ⟨z, hz⟩ := Subtype.ext hweq
    exact hw_eq ▸ hw

/-- Evaluating any element of `OddQuadricKRing k` (`k ≥ 1`) at `L = 0` yields an integer. -/
theorem oddQuadricKRing_eval0_int {k : ℕ} (hk : 1 ≤ k) (z : OddQuadricKRing k) :
    ∃ n : ℤ, oddQuadricRatEval0 k z.1 = n := by
  obtain ⟨y, hy⟩ := z
  change ∃ n : ℤ, oddQuadricRatEval0 k y = n
  rw [mem_oddQuadricKRing_iff_mem_span hk] at hy
  have hS0 := oddQuadricRatEval0_S k
  have hD0 : oddQuadricRatEval0 k (oddQuadricRatD k) = 0 := by simp [oddQuadricRatD]
  have hXp : oddQuadricRatEval0 k (oddQuadricRatXp k) = (2 : ℚ) ^ (k - 1) := by
    rw [oddQuadricRatXp, Algebra.smul_def, map_mul, map_add, hS0, hD0, add_zero]
    have hq : oddQuadricRatEval0 k (algebraMap ℚ (OddQuadricRatAlg k) (1 / 2)) = 1 / 2 := by
      rw [oddQuadricRatEval0_apply]
      change polyModEval0 (2 * k + 1) (by omega)
        (Ideal.Quotient.mk _ (Polynomial.C (1 / 2))) = 1 / 2
      rw [polyModEval0_mk, Polynomial.eval_C]
    rw [hq]; conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ']
    ring
  have hXm : oddQuadricRatEval0 k (oddQuadricRatXm k) = (2 : ℚ) ^ (k - 1) := by
    rw [oddQuadricRatXm, Algebra.smul_def, map_mul, map_sub, hS0, hD0, sub_zero]
    have hq : oddQuadricRatEval0 k (algebraMap ℚ (OddQuadricRatAlg k) (1 / 2)) = 1 / 2 := by
      rw [oddQuadricRatEval0_apply]
      change polyModEval0 (2 * k + 1) (by omega)
        (Ideal.Quotient.mk _ (Polynomial.C (1 / 2))) = 1 / 2
      rw [polyModEval0_mk, Polynomial.eval_C]
    rw [hq]; conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ']
    ring
  induction hy using Submodule.span_induction with
  | mem x hx =>
    rcases hx with ⟨i, rfl⟩; have hilt := i.isLt
    by_cases hi : i.1 + 1 < 2 * k + 1
    · rw [oddQuadricBasisVec_of_lt hi, map_pow,
        show oddQuadricRatEval0 k (oddQuadricRatL k) = 0 by simp [oddQuadricRatL]]
      by_cases hi0 : i.1 = 0
      · exact ⟨1, by simp [hi0]⟩
      · exact ⟨0, by simp [zero_pow hi0]⟩
    · by_cases hi' : i.1 + 1 = 2 * k + 1
      · rw [oddQuadricBasisVec_of_eq_sub_one hi', hXp]
        exact ⟨2 ^ (k - 1), by push_cast; rfl⟩
      · rw [oddQuadricBasisVec_of_eq_m (by omega), hXm]; exact ⟨2 ^ (k - 1), by push_cast; rfl⟩
  | zero => exact ⟨0, by simp⟩
  | add x y _ _ hx hy =>
    rcases hx with ⟨a, ha⟩; rcases hy with ⟨b, hb⟩
    exact ⟨a + b, by change oddQuadricRatEval0 k (x + y) = _; rw [map_add, ha, hb]; push_cast; rfl⟩
  | smul c x _ hx =>
    rcases hx with ⟨a, ha⟩
    exact ⟨c * a, by change oddQuadricRatEval0 k (c • x) = _; rw [map_zsmul, ha]; push_cast; simp⟩

/-- The canonical rank homomorphism `OddQuadricKRing k →+* ℤ` sending `L ↦ 0` and
`X⁺, X⁻ ↦ 2^(k - 1) = 2^((m - 3) / 2)`. -/
noncomputable def oddQuadricRankHom {k : ℕ} (hk : 1 ≤ k) : OddQuadricKRing k →+* ℤ where
  toFun z := (oddQuadricRatEval0 k z.1).num
  map_one' := by rw [Subring.coe_one, map_one, Rat.num_one]
  map_mul' x y := by
    rcases oddQuadricKRing_eval0_int hk x with ⟨a, ha⟩
    rcases oddQuadricKRing_eval0_int hk y with ⟨b, hb⟩
    have hxy : oddQuadricRatEval0 k (x * y).1 = ((a * b : ℤ) : ℚ) := by
      rw [Subring.coe_mul, map_mul, ha, hb, Int.cast_mul]
    rw [ha, hb, hxy, Rat.num_intCast, Rat.num_intCast, Rat.num_intCast]
  map_zero' := by rw [ZeroMemClass.coe_zero, map_zero, Rat.num_zero]
  map_add' x y := by
    rcases oddQuadricKRing_eval0_int hk x with ⟨a, ha⟩
    rcases oddQuadricKRing_eval0_int hk y with ⟨b, hb⟩
    have hxy : oddQuadricRatEval0 k (x + y).1 = ((a + b : ℤ) : ℚ) := by
      rw [Subring.coe_add, map_add, ha, hb, Int.cast_add]
    rw [ha, hb, hxy, Rat.num_intCast, Rat.num_intCast, Rat.num_intCast]

private theorem oddQuadricRankHom_coe_eq {k : ℕ} (hk : 1 ≤ k) (z : OddQuadricKRing k) :
    (oddQuadricRankHom hk z : ℚ) = oddQuadricRatEval0 k z.1 := by
  rcases oddQuadricKRing_eval0_int hk z with ⟨n, hn⟩
  change ((oddQuadricRatEval0 k z.1).num : ℚ) = oddQuadricRatEval0 k z.1
  rw [hn, Rat.num_intCast]

@[simp]
theorem oddQuadricRankHom_L {k : ℕ} (hk : 1 ≤ k) :
    oddQuadricRankHom hk (oddQuadricL k) = 0 := by
  have h1 := oddQuadricRankHom_coe_eq hk (oddQuadricL k)
  rw [coe_oddQuadricL, show oddQuadricRatEval0 k (oddQuadricRatL k) = 0 by
    simp [oddQuadricRatL]] at h1
  exact Int.cast_injective (α := ℚ) (by simpa using h1)

/-- Any rank homomorphism `rk : R →+* ℤ` on an odd quadric `K`-theory ring satisfying `rk h = 1`
and `rk Xp = rk Xm` forces `rk Xp = 2 ^ ((m - 3) / 2)` (and `rk Xp ≠ 2 ^ ((m - 1) / 2)`). -/
theorem IsOddQuadricKBasis.map_eq_two_pow_of_ringHom {R : Type*} [CommRing R] {m : ℕ}
    {h Xp Xm : R} (hb : IsOddQuadricKBasis m h Xp Xm) (rk : R →+* ℤ) (hrkh : rk h = 1)
    (hrkeq : rk Xp = rk Xm) :
    rk Xp = 2 ^ ((m - 3) / 2) ∧ rk Xp ≠ 2 ^ ((m - 1) / 2) := by
  rcases hb with ⟨⟨k, rfl⟩, hm3, _, hrelp, _⟩
  have hmap := congrArg rk hrelp
  simp only [map_mul, map_sub, map_one, map_pow, map_ofNat, hrkh, sub_self, zero_mul,
    ← hrkeq] at hmap
  rw [show (2 * k + 1 - 1) / 2 = k by omega] at hmap ⊢
  rw [show (2 * k + 1 - 3) / 2 = k - 1 by omega]
  have hk1 : 1 ≤ k := by omega
  have hpow : (2 : ℤ) ^ k = 2 * 2 ^ (k - 1) := by
    conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ']
  have hres : rk Xp = 2 ^ (k - 1) := by linarith
  have hpos : (0 : ℤ) < 2 ^ (k - 1) := pow_pos (by norm_num) _
  exact ⟨hres, by linarith⟩

@[simp]
theorem oddQuadricRankHom_XPlus {k : ℕ} (hk : 1 ≤ k) :
    oddQuadricRankHom hk (oddQuadricXPlus k) = 2 ^ (k - 1) := by
  have hb := isOddQuadricKBasis_oddQuadricKRing hk
  have hL : oddQuadricRankHom hk (1 + oddQuadricL k) = 1 := by
    rw [map_add, map_one, oddQuadricRankHom_L, add_zero]
  have heq : oddQuadricRankHom hk (oddQuadricXPlus k) =
      oddQuadricRankHom hk (oddQuadricXMinus k) := by
    apply Int.cast_injective (α := ℚ)
    rw [oddQuadricRankHom_coe_eq, oddQuadricRankHom_coe_eq, coe_oddQuadricXPlus,
      coe_oddQuadricXMinus, oddQuadricRatXp, oddQuadricRatXm]
    have hD0 : oddQuadricRatEval0 k (oddQuadricRatD k) = 0 := by simp [oddQuadricRatD]
    change oddQuadricRatEval0 k ((1 / 2 : ℚ) • (oddQuadricRatS k + oddQuadricRatD k)) =
      oddQuadricRatEval0 k ((1 / 2 : ℚ) • (oddQuadricRatS k - oddQuadricRatD k))
    simp only [Algebra.smul_def, map_mul, map_add, map_sub, hD0, add_zero, sub_zero]
  have hpin := (hb.map_eq_two_pow_of_ringHom (oddQuadricRankHom hk) hL heq).1
  rwa [show (2 * k + 1 - 3) / 2 = k - 1 by omega] at hpin

@[simp]
theorem oddQuadricRankHom_XMinus {k : ℕ} (hk : 1 ≤ k) :
    oddQuadricRankHom hk (oddQuadricXMinus k) = 2 ^ (k - 1) := by
  have heq : oddQuadricRankHom hk (oddQuadricXPlus k) =
      oddQuadricRankHom hk (oddQuadricXMinus k) := by
    apply Int.cast_injective (α := ℚ)
    rw [oddQuadricRankHom_coe_eq, oddQuadricRankHom_coe_eq, coe_oddQuadricXPlus,
      coe_oddQuadricXMinus, oddQuadricRatXp, oddQuadricRatXm]
    have hD0 : oddQuadricRatEval0 k (oddQuadricRatD k) = 0 := by simp [oddQuadricRatD]
    change oddQuadricRatEval0 k ((1 / 2 : ℚ) • (oddQuadricRatS k + oddQuadricRatD k)) =
      oddQuadricRatEval0 k ((1 / 2 : ℚ) • (oddQuadricRatS k - oddQuadricRatD k))
    simp only [Algebra.smul_def, map_mul, map_add, map_sub, hD0, add_zero, sub_zero]
  rw [← heq, oddQuadricRankHom_XPlus hk]

/-- Positive non-vacuity witness: for every `m ≥ 3`, there exists a commutative ring `R` and
distinguished element `h : R` satisfying `HasQuadricKRingStructure m R h`. -/
theorem exists_hasQuadricKRingStructure {m : ℕ} (hm : 3 ≤ m) :
    ∃ (R : Type) (_ : CommRing R) (h : R), HasQuadricKRingStructure m R h := by
  rcases Nat.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have hk : 2 ≤ k := by omega
    refine ⟨EvenQuadricKRing k, inferInstance, 1 + evenQuadricL k, Or.inl ⟨⟨k, rfl⟩,
      evenQuadricX k, ?_⟩⟩
    simpa [two_mul] using isEvenQuadricKBasis_evenQuadricKRing hk
  · have hk : 1 ≤ k := by omega
    exact ⟨OddQuadricKRing k, inferInstance, 1 + oddQuadricL k,
      Or.inr ⟨⟨k, rfl⟩, oddQuadricXPlus k, oddQuadricXMinus k,
        isOddQuadricKBasis_oddQuadricKRing hk⟩⟩

end OddQuadricModel

/-! ### Künneth ring isomorphism for `m = 3` (`Q^2 ≅ ℂℙ^1 × ℂℙ^1`) -/

section KunnethM3

/-- The Künneth ring model `ℤ[u₁, u₂]/(u₁², u₂²)` of `K(ℂℙ^1 × ℂℙ^1)`. -/
abbrev KunnethCP1ProdRing : Type :=
  MvPolynomial (Fin 2) ℤ ⧸
    Ideal.span ({MvPolynomial.X 0 ^ 2, MvPolynomial.X 1 ^ 2} : Set (MvPolynomial (Fin 2) ℤ))

/-- The first hyperplane class `u₁ = 𝒪(1, 0) - 1` inside `KunnethCP1ProdRing`. -/
noncomputable def kunnethU1 : KunnethCP1ProdRing :=
  Ideal.Quotient.mk _ (MvPolynomial.X 0)

/-- The second hyperplane class `u₂ = 𝒪(0, 1) - 1` inside `KunnethCP1ProdRing`. -/
noncomputable def kunnethU2 : KunnethCP1ProdRing :=
  Ideal.Quotient.mk _ (MvPolynomial.X 1)

/-- In `KunnethCP1ProdRing`, `u₁^2 = 0`. -/
theorem kunnethU1_sq : kunnethU1 ^ 2 = 0 := by
  rw [kunnethU1, ← map_pow, Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.subset_span (by simp)

/-- In `KunnethCP1ProdRing`, `u₂^2 = 0`. -/
theorem kunnethU2_sq : kunnethU2 ^ 2 = 0 := by
  rw [kunnethU2, ← map_pow, Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.subset_span (by simp)

/-- Multiplicative relations among `1 - X⁺`, `1 - X⁻`, and `L` inside `OddQuadricKRing 1`. -/
theorem oddQuadricKRing_one_relations :
    ((1 : OddQuadricKRing 1) - oddQuadricXPlus 1) ^ 2 = 0 ∧
      ((1 : OddQuadricKRing 1) - oddQuadricXMinus 1) ^ 2 = 0 ∧
      ((1 : OddQuadricKRing 1) - oddQuadricXPlus 1) *
          ((1 : OddQuadricKRing 1) - oddQuadricXMinus 1) =
        oddQuadricL 1 - ((1 : OddQuadricKRing 1) - oddQuadricXPlus 1) -
          ((1 : OddQuadricKRing 1) - oddQuadricXMinus 1) := by
  have hS_rat : oddQuadricRatS 1 = oddQuadricRatXp 1 + oddQuadricRatXm 1 := by
    rw [oddQuadricRatXp, oddQuadricRatXm]; module
  have hL2_rat : oddQuadricRatL 1 ^ 2 =
      (2 : ℚ) • (oddQuadricRatXp 1 + oddQuadricRatXm 1) - (4 : ℚ) • 1 +
        (2 : ℚ) • oddQuadricRatL 1 := by
    have hSX := oddQuadricRatS_eq_sum_zsmul 1
    rw [show 2 * 1 + 1 = 3 by rfl, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_one] at hSX
    simp only [pow_zero, pow_one, Nat.sub_self, Nat.sub_zero, one_mul] at hSX
    rw [pow_one, hS_rat, smul_add] at hSX
    norm_num at hSX
    calc oddQuadricRatL 1 ^ 2
        = ((2 : ℚ) • oddQuadricRatXp 1 + (2 : ℚ) • oddQuadricRatXm 1) -
            (((4 : ℚ) • 1) + ((-2 : ℚ) • oddQuadricRatL 1)) := by rw [hSX]; module
      _ = (2 : ℚ) • (oddQuadricRatXp 1 + oddQuadricRatXm 1) - (4 : ℚ) • 1 +
            (2 : ℚ) • oddQuadricRatL 1 := by module
  have hSsq_rat : oddQuadricRatS 1 ^ 2 =
      (4 : ℚ) • (1 : OddQuadricRatAlg 1) - (4 : ℚ) • oddQuadricRatL 1 +
        (3 : ℚ) • oddQuadricRatL 1 ^ 2 := by
    have hsq := sq_alt_two_zpow_sum (1 : ℤ) (oddQuadricRatL_pow 1)
    rw [show (∑ j ∈ Finset.range (2 * 1 + 1),
        ((-1 : ℚ) ^ j * (2 : ℚ) ^ ((1 : ℤ) - (j : ℤ))) • oddQuadricRatL 1 ^ j) =
        oddQuadricRatS 1 from rfl] at hsq
    rw [hsq, show 2 * 1 + 1 = 3 by rfl, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_one]
    norm_num; module
  have hSD_rat := oddQuadricRatS_mul_D 1
  have hDsq_rat := oddQuadricRatD_sq (k := 1) (by omega)
  have hpow2 : (1 / 2 : ℚ) ^ 2 = (1 / 4 : ℚ) := by norm_num
  have h2mul : ∀ x : OddQuadricRatAlg 1, (2 : OddQuadricRatAlg 1) * x = (2 : ℚ) • x := fun x ↦ by
    rw [← map_ofNat (algebraMap ℚ (OddQuadricRatAlg 1)) 2, ← Algebra.smul_def]
  refine ⟨?_, ?_, ?_⟩
  · apply Subtype.ext
    change ((1 : OddQuadricRatAlg 1) - oddQuadricRatXp 1) ^ 2 = 0
    have hid : ((1 : OddQuadricRatAlg 1) - oddQuadricRatXp 1) ^ 2 =
        1 - (oddQuadricRatS 1 + oddQuadricRatD 1) +
          (1 / 4 : ℚ) • (oddQuadricRatS 1 ^ 2 + oddQuadricRatD 1 ^ 2 +
            (2 : ℚ) • (oddQuadricRatS 1 * oddQuadricRatD 1)) := by
      rw [oddQuadricRatXp, sub_sq, one_pow, mul_one, h2mul, smul_smul,
        show (2 : ℚ) * (1 / 2) = 1 by norm_num, one_smul, smul_pow, add_sq, hpow2]
      simp_rw [mul_assoc, h2mul]; module
    rw [hid, hSsq_rat, hDsq_rat, hSD_rat, hL2_rat]
    simp only [pow_one, ← hS_rat]; module
  · apply Subtype.ext
    change ((1 : OddQuadricRatAlg 1) - oddQuadricRatXm 1) ^ 2 = 0
    have hid : ((1 : OddQuadricRatAlg 1) - oddQuadricRatXm 1) ^ 2 =
        1 - (oddQuadricRatS 1 - oddQuadricRatD 1) +
          (1 / 4 : ℚ) • (oddQuadricRatS 1 ^ 2 + oddQuadricRatD 1 ^ 2 -
            (2 : ℚ) • (oddQuadricRatS 1 * oddQuadricRatD 1)) := by
      rw [oddQuadricRatXm, sub_sq, one_pow, mul_one, h2mul, smul_smul,
        show (2 : ℚ) * (1 / 2) = 1 by norm_num, one_smul, smul_pow, sub_sq, hpow2]
      simp_rw [mul_assoc, h2mul]; module
    rw [hid, hSsq_rat, hDsq_rat, hSD_rat, hL2_rat]
    simp only [pow_one, ← hS_rat]; module
  · apply Subtype.ext
    change (1 - oddQuadricRatXp 1) * (1 - oddQuadricRatXm 1) =
      oddQuadricRatL 1 - (1 - oddQuadricRatXp 1) - (1 - oddQuadricRatXm 1)
    have hid : (1 - oddQuadricRatXp 1) * (1 - oddQuadricRatXm 1) =
        1 - oddQuadricRatS 1 +
          (1 / 4 : ℚ) • (oddQuadricRatS 1 ^ 2 - oddQuadricRatD 1 ^ 2) := by
      rw [oddQuadricRatXp, oddQuadricRatXm, one_sub_mul, mul_one_sub, mul_smul_comm,
        smul_mul_assoc, smul_smul, ← sq_sub_sq, show (1 / 2 : ℚ) * (1 / 2) = 1 / 4 by norm_num]
      module
    rw [hid, hSsq_rat, hDsq_rat, hL2_rat]
    simp only [pow_one]; rw [hS_rat]; module

/-- Every element of `KunnethCP1ProdRing` lies in the `ℤ`-span of `{1, u₁, u₂, u₁ * u₂}`. -/
theorem mem_span_kunnethCP1ProdRing (y : KunnethCP1ProdRing) :
    y ∈ Submodule.span ℤ ({1, kunnethU1, kunnethU2, kunnethU1 * kunnethU2} :
      Set KunnethCP1ProdRing) := by
  set S := Submodule.span ℤ ({1, kunnethU1, kunnethU2, kunnethU1 * kunnethU2} :
    Set KunnethCP1ProdRing)
  have h1_mem : (1 : KunnethCP1ProdRing) ∈ S := Submodule.subset_span (by simp)
  have hu1_mem : kunnethU1 ∈ S := Submodule.subset_span (by simp)
  have hu2_mem : kunnethU2 ∈ S := Submodule.subset_span (by simp)
  have hu12_mem : kunnethU1 * kunnethU2 ∈ S := Submodule.subset_span (by simp)
  have hu1_mul : ∀ z ∈ S, kunnethU1 * z ∈ S := fun z hz ↦ by
    induction hz using Submodule.span_induction with
    | mem w hw =>
      rcases hw with rfl | rfl | rfl | rfl
      · simpa using hu1_mem
      · rw [← sq, kunnethU1_sq]; exact Submodule.zero_mem S
      · exact hu12_mem
      · rw [← mul_assoc, ← sq, kunnethU1_sq, zero_mul]; exact Submodule.zero_mem S
    | zero => rw [mul_zero]; exact Submodule.zero_mem S
    | add a b _ _ ha hb => rw [mul_add]; exact Submodule.add_mem S ha hb
    | smul c a _ ha => rw [mul_smul_comm]; exact Submodule.smul_mem S c ha
  have hu2_mul : ∀ z ∈ S, kunnethU2 * z ∈ S := fun z hz ↦ by
    induction hz using Submodule.span_induction with
    | mem w hw =>
      rcases hw with rfl | rfl | rfl | rfl
      · simpa using hu2_mem
      · rw [mul_comm]; exact hu12_mem
      · rw [← sq, kunnethU2_sq]; exact Submodule.zero_mem S
      · rw [mul_left_comm, ← sq, kunnethU2_sq, mul_zero]; exact Submodule.zero_mem S
    | zero => rw [mul_zero]; exact Submodule.zero_mem S
    | add a b _ _ ha hb => rw [mul_add]; exact Submodule.add_mem S ha hb
    | smul c a _ ha => rw [mul_smul_comm]; exact Submodule.smul_mem S c ha
  rcases Ideal.Quotient.mk_surjective y with ⟨p, rfl⟩
  induction p using MvPolynomial.induction_on with
  | C c =>
    have hcz : (Ideal.Quotient.mk _ (MvPolynomial.C c) : KunnethCP1ProdRing) = (c : ℤ) • 1 := by
      rw [zsmul_eq_mul, mul_one]; rfl
    rw [hcz]; exact Submodule.smul_mem S c h1_mem
  | add p q hp hq =>
    rw [map_add]; exact Submodule.add_mem S hp hq
  | mul_X p i hp =>
    rw [map_mul]
    fin_cases i
    · exact mul_comm _ kunnethU1 ▸ hu1_mul _ hp
    · exact mul_comm _ kunnethU2 ▸ hu2_mul _ hp

/-- Explicit ring isomorphism `OddQuadricKRing 1 ≃+* KunnethCP1ProdRing` for the `2`-dimensional
smooth complex quadric `Q^2 ≅ ℂℙ^1 × ℂℙ^1`, identifying `1 + L ↦ (1 + u₁)(1 + u₂)`,
`X⁺ ↦ 1 - u₁`, and `X⁻ ↦ 1 - u₂`. -/
noncomputable def oddQuadricKRingOneEquivKunneth :
    OddQuadricKRing 1 ≃+* KunnethCP1ProdRing :=
  let hb := isOddQuadricKBasis_oddQuadricKRing (k := 1) (by omega)
  let B := hb.basis
  let bVec : Fin 4 → KunnethCP1ProdRing :=
    ![1, kunnethU1 + kunnethU2 + kunnethU1 * kunnethU2, 1 - kunnethU1, 1 - kunnethU2]
  let fwdLin : OddQuadricKRing 1 →ₗ[ℤ] KunnethCP1ProdRing := B.constr ℤ bVec
  let bwdPoly : MvPolynomial (Fin 2) ℤ →+* OddQuadricKRing 1 :=
    MvPolynomial.eval₂Hom (Int.castRingHom (OddQuadricKRing 1))
      ![1 - oddQuadricXPlus 1, 1 - oddQuadricXMinus 1]
  let bwd : KunnethCP1ProdRing →+* OddQuadricKRing 1 :=
    Ideal.Quotient.lift _ bwdPoly (by
      obtain ⟨hXp2, hXm2, _⟩ := oddQuadricKRing_one_relations
      intro p hp
      rw [Ideal.mem_span_pair] at hp
      rcases hp with ⟨a, b, rfl⟩
      simp only [map_add, map_mul, map_pow, bwdPoly, MvPolynomial.eval₂Hom_X',
        Matrix.cons_val_zero, Matrix.cons_val_one, hXp2, hXm2, mul_zero, add_zero])
  have h1 : B 0 = 1 := by
    change hb.basis 0 = 1
    rw [hb.coe_basis, oddQuadricBasisVec_of_lt (by decide)]; simp
  have hL : B 1 = oddQuadricL 1 := by
    change hb.basis 1 = oddQuadricL 1
    rw [hb.coe_basis, oddQuadricBasisVec_of_lt (by decide)]; simp
  have hXp : B 2 = oddQuadricXPlus 1 := by
    change hb.basis 2 = oddQuadricXPlus 1
    rw [hb.coe_basis, oddQuadricBasisVec_of_eq_sub_one (by decide)]
  have hXm : B 3 = oddQuadricXMinus 1 := by
    change hb.basis 3 = oddQuadricXMinus 1
    rw [hb.coe_basis, oddQuadricBasisVec_of_eq_m (by decide)]
  have hL_fwd : fwdLin (oddQuadricL 1) = kunnethU1 + kunnethU2 + kunnethU1 * kunnethU2 := by
    rw [← hL]; simp [fwdLin, bVec]
  have hXp_fwd : fwdLin (oddQuadricXPlus 1) = 1 - kunnethU1 := by
    rw [← hXp]; simp [fwdLin, bVec]
  have hXm_fwd : fwdLin (oddQuadricXMinus 1) = 1 - kunnethU2 := by
    rw [← hXm]; simp [fwdLin, bVec]
  have h1_fwd : fwdLin 1 = 1 := by
    rw [← h1]; simp [fwdLin, bVec]
  have hbwd_u1 : bwd kunnethU1 = 1 - oddQuadricXPlus 1 := by simp [bwd, kunnethU1, bwdPoly]
  have hbwd_u2 : bwd kunnethU2 = 1 - oddQuadricXMinus 1 := by simp [bwd, kunnethU2, bwdPoly]
  have hleft : Function.LeftInverse bwd fwdLin := fun x ↦ by
    obtain ⟨_, _, hXpXm⟩ := oddQuadricKRing_one_relations
    have hbwd_L : bwd (kunnethU1 + kunnethU2 + kunnethU1 * kunnethU2) = oddQuadricL 1 := by
      simp only [map_add, map_mul, hbwd_u1, hbwd_u2, hXpXm]; ring
    have hbwd_Xp : bwd (1 - kunnethU1) = oddQuadricXPlus 1 := by
      rw [map_sub, map_one, hbwd_u1]; ring
    have hbwd_Xm : bwd (1 - kunnethU2) = oddQuadricXMinus 1 := by
      rw [map_sub, map_one, hbwd_u2]; ring
    have hcomp : bwd.toAddMonoidHom.toIntLinearMap.comp fwdLin = LinearMap.id := by
      apply B.ext
      intro i
      fin_cases i
      · change bwd (fwdLin (B 0)) = B 0; rw [h1, h1_fwd, map_one]
      · change bwd (fwdLin (B 1)) = B 1; rw [hL, hL_fwd, hbwd_L]
      · change bwd (fwdLin (B 2)) = B 2; rw [hXp, hXp_fwd, hbwd_Xp]
      · change bwd (fwdLin (B 3)) = B 3; rw [hXm, hXm_fwd, hbwd_Xm]
    exact congrArg (fun f : OddQuadricKRing 1 →ₗ[ℤ] OddQuadricKRing 1 ↦ f x) hcomp
  have hright : Function.RightInverse bwd fwdLin := fun y ↦ by
    obtain ⟨_, _, hXpXm⟩ := oddQuadricKRing_one_relations
    have h1_span : fwdLin (bwd 1) = 1 := by rw [map_one, h1_fwd]
    have hu1_span : fwdLin (bwd kunnethU1) = kunnethU1 := by
      rw [hbwd_u1, map_sub, h1_fwd, hXp_fwd]; ring
    have hu2_span : fwdLin (bwd kunnethU2) = kunnethU2 := by
      rw [hbwd_u2, map_sub, h1_fwd, hXm_fwd]; ring
    have hu12_span : fwdLin (bwd (kunnethU1 * kunnethU2)) = kunnethU1 * kunnethU2 := by
      have hprod : bwd (kunnethU1 * kunnethU2) =
          oddQuadricL 1 - (1 - oddQuadricXPlus 1) - (1 - oddQuadricXMinus 1) := by
        rw [map_mul, hbwd_u1, hbwd_u2, hXpXm]
      rw [hprod, map_sub, map_sub, map_sub, map_sub, h1_fwd, hL_fwd, hXp_fwd, hXm_fwd]; ring
    have hy := mem_span_kunnethCP1ProdRing y
    induction hy using Submodule.span_induction with
    | mem z hz =>
      rcases hz with rfl | rfl | rfl | rfl
      · exact h1_span
      · exact hu1_span
      · exact hu2_span
      · exact hu12_span
    | zero => simp only [map_zero]
    | add a b _ _ ha hb => simp only [map_add]; rw [ha, hb]
    | smul c a _ ha =>
      change fwdLin (bwd (c • a)) = c • a
      rw [show bwd (c • a) = c • bwd a from map_zsmul bwd.toAddMonoidHom.toIntLinearMap c a,
        map_zsmul, ha]
  { toFun := fwdLin
    invFun := bwd
    left_inv := hleft
    right_inv := hright
    map_mul' x y := by
      apply hright.injective
      rw [hleft (x * y), map_mul, hleft x, hleft y]
    map_add' := fwdLin.map_add }

/-- The inverse Künneth isomorphism sends `u₁` to `1 - X⁺`. -/
@[simp]
theorem oddQuadricKRingOneEquivKunneth_symm_u1 :
    oddQuadricKRingOneEquivKunneth.symm kunnethU1 = 1 - oddQuadricXPlus 1 := by
  simp [oddQuadricKRingOneEquivKunneth, kunnethU1]

/-- The inverse Künneth isomorphism sends `u₂` to `1 - X⁻`. -/
@[simp]
theorem oddQuadricKRingOneEquivKunneth_symm_u2 :
    oddQuadricKRingOneEquivKunneth.symm kunnethU2 = 1 - oddQuadricXMinus 1 := by
  simp [oddQuadricKRingOneEquivKunneth, kunnethU2]

/-- The Künneth isomorphism sends `X⁺` to `1 - u₁`. -/
@[simp]
theorem oddQuadricKRingOneEquivKunneth_XPlus :
    oddQuadricKRingOneEquivKunneth (oddQuadricXPlus 1) = 1 - kunnethU1 := by
  apply oddQuadricKRingOneEquivKunneth.symm.injective
  rw [RingEquiv.symm_apply_apply, map_sub, map_one, oddQuadricKRingOneEquivKunneth_symm_u1]
  ring

/-- The Künneth isomorphism sends `X⁻` to `1 - u₂`. -/
@[simp]
theorem oddQuadricKRingOneEquivKunneth_XMinus :
    oddQuadricKRingOneEquivKunneth (oddQuadricXMinus 1) = 1 - kunnethU2 := by
  apply oddQuadricKRingOneEquivKunneth.symm.injective
  rw [RingEquiv.symm_apply_apply, map_sub, map_one, oddQuadricKRingOneEquivKunneth_symm_u2]
  ring

/-- The Künneth isomorphism sends `L` to `u₁ + u₂ + u₁ * u₂`. -/
@[simp]
theorem oddQuadricKRingOneEquivKunneth_L :
    oddQuadricKRingOneEquivKunneth (oddQuadricL 1) =
      kunnethU1 + kunnethU2 + kunnethU1 * kunnethU2 := by
  apply oddQuadricKRingOneEquivKunneth.symm.injective
  rw [RingEquiv.symm_apply_apply, map_add, map_add, map_mul,
    oddQuadricKRingOneEquivKunneth_symm_u1, oddQuadricKRingOneEquivKunneth_symm_u2]
  obtain ⟨_, _, hXpXm⟩ := oddQuadricKRing_one_relations
  rw [hXpXm]; ring

/-- The Künneth isomorphism sends `1 + L` to `(1 + u₁)(1 + u₂)`. -/
theorem oddQuadricKRingOneEquivKunneth_one_add_L :
    oddQuadricKRingOneEquivKunneth (1 + oddQuadricL 1) = (1 + kunnethU1) * (1 + kunnethU2) := by
  rw [map_add, map_one, oddQuadricKRingOneEquivKunneth_L]; ring

end KunnethM3

end TauCeti
