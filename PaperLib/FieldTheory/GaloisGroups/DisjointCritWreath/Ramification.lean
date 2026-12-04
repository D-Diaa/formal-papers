module

public import PaperLib.Dynamics.Polynomial.HomogeneousResultant
public import PaperLib.FieldTheory.GaloisGroups.IteratedGalois
public import PaperLib.FieldTheory.RatFunc.Derivative
public import PaperLib.FieldTheory.RatFunc.FractionDegree
public import TauCeti.FieldTheory.FunctionField.Different.Hurwitz
public import TauCeti.FieldTheory.FunctionField.Place.Extension.Unramified
public import TauCeti.FieldTheory.FunctionField.Place.RatFunc.Order

import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.FieldTheory.Normal.Closure
import TauCeti.FieldTheory.FunctionField.Different.Tame
import TauCeti.FieldTheory.FunctionField.Place.Degree
import TauCeti.FieldTheory.FunctionField.Place.Extension.Existence
import TauCeti.FieldTheory.RatFunc.Transcendental

/-!
# Projective Critical Points, Characteristic-Free Separability, and Genus-Zero Ramification

Let $K$ be a field and $(p, q) \in K[X]^2$ a coprime rational map pair of formal degree $d \ge 1$
(`Polynomial.IsRationalMapPair d p q`) with nonvanishing Wronskian $W(p, q) \ne 0$ (equivalently
$(p / q)' \ne 0$). This module develops the projective critical locus and function-field
ramification infrastructure underlying arboreal Galois wreath product theorems for rational maps:

1. **Projective critical points and canonical `RatFunc` interface**:
   `Polynomial.criticalPointsP1 d p q L` defines the projective critical locus on $\mathbb{P}^1(L)$
   ($W(p, q)(a) = 0$ at finite points $a \in L$ and $W(p, q)_{2d - 2} = 0$ at $\infty$), invariant
   under nonzero scalar rescaling and base change, nonempty over algebraically closed fields when
   $d \ge 2$, and always containing $\infty$ for polynomial maps $(p, 1)$ of degree $d \ge 2$.
   Specializing to reduced numerator and denominator yields `RatFunc.formalDegree`,
   `RatFunc.evalOnP1`, and `RatFunc.criticalPointsP1`, bridged to `RatFunc.deriv` via
   `RatFunc.deriv_ne_zero_iff_wronskian_ne_zero`.
2. **Characteristic-free separability of all iterated preimage polynomials**:
   When $d \ge 1$ and $W(p, q) \ne 0$, iterating the Wronskian composition law proves
   $W(p_n, q_n) \ne 0$ for every $n \in \mathbb{N}$ (`Polynomial.wronskian_iterate_ne_zero`),
   yielding separability of `Polynomial.iteratedPreimagePoly d p q n t` and exact $d^n$ preimage
   cardinality in arbitrary characteristic
   (`Polynomial.separable_iteratedPreimagePoly_of_wronskian_ne_zero`,
   `Polynomial.card_rootSet_iteratedPreimagePoly_of_wronskian_ne_zero`).
3. **Genus-zero Hurwitz rigidity and exact branch locus of rational covers**:
   Over an algebraically closed constant field $K$, `P1.ratFuncPlaceEquivAlgClosed K` identifies
   $\mathbb{P}^1(K)$ with `TauCeti.Place K (RatFunc K)`, Hurwitz's genus formula rules out
   nontrivial everywhere-unramified finite separable extensions of `RatFunc K`
   (`RatFunc.finrank_eq_one_of_forall_isUnramified`), and local valuation-order computation
   proves that the branch places of a single-step preimage extension $(\mathrm{RatFunc}\,K)(u_1)$
   and of its Galois closure over `RatFunc K` lie inside the critical values
   $\phi(\mathrm{Crit}_{\mathbb{P}^1}(\phi))$
   (`Polynomial.branchPlaces_of_adjoin_root_iteratedPreimagePoly_one_subset`,
   `Polynomial.branchPlaces_adjoin_rootSet_iteratedPreimagePoly_one_subset`).

## Main declarations

* `Polynomial.criticalPointsP1`, `Polynomial.mem_criticalPointsP1_finite`,
  `Polynomial.mem_criticalPointsP1_infty`, `Polynomial.criticalPointsP1_C_mul`,
  `Polynomial.infty_mem_criticalPointsP1_one_right`, `Polynomial.criticalPointsP1_nonempty`
* `RatFunc.formalDegree`, `RatFunc.isRationalMapPair_formalDegree`, `RatFunc.evalOnP1`,
  `RatFunc.criticalPointsP1`, `RatFunc.deriv_ne_zero_iff_wronskian_ne_zero`,
  `RatFunc.formalDegree_div_of_isRationalMapPair`, `RatFunc.evalOnP1_div_of_isRationalMapPair`,
  `RatFunc.criticalPointsP1_div_of_isRationalMapPair`
* `Polynomial.IsRationalMapPair.right_ne_zero_of_pos`,
  `Polynomial.IsRationalMapPair.transcendental_div`,
  `Polynomial.wronskian_iterate_ne_zero`,
  `Polynomial.separable_iteratedPreimagePoly_of_wronskian_ne_zero`,
  `Polynomial.card_rootSet_iteratedPreimagePoly_of_wronskian_ne_zero`
* `P1.ratFuncPlace`, `P1.ratFuncPlaceEquivAlgClosed`,
  `RatFunc.finrank_eq_one_of_forall_isUnramified`,
  `Polynomial.branchPlaces_of_adjoin_root_iteratedPreimagePoly_one_subset`,
  `Polynomial.branchPlaces_adjoin_rootSet_iteratedPreimagePoly_one_subset`
-/

@[expose] public section

open Polynomial IntermediateField

/-! ### 1. Projective Critical Points and Canonical `RatFunc` Interface -/

namespace Polynomial

section CriticalPointsP1

variable {K : Type*} [CommRing K]

/-- The **projective critical locus** $\mathrm{Crit}_{\mathbb{P}^1}(p, q; L) \subseteq
\mathbb{P}^1(L)$ of a polynomial pair $(p, q) \in K[X]^2$ of formal degree $d$: an affine point
`P1.finite a` is critical iff $W(p, q)(a) = 0$, and `P1.infty` is critical iff the degree-$(2d - 2)$
coefficient of $W(p, q)$ vanishes. -/
def criticalPointsP1 (d : ℕ) (p q : K[X]) (L : Type*) [Field L] [Algebra K L] : Set (P1 L) :=
  {z : P1 L | match z with
    | .finite a => aeval a (wronskian p q) = 0
    | .infty => (wronskian p q).coeff (2 * d - 2) = 0}

/-- Definitional unfolding of `Polynomial.criticalPointsP1`. -/
lemma criticalPointsP1_def (d : ℕ) (p q : K[X]) (L : Type*) [Field L] [Algebra K L] :
    criticalPointsP1 d p q L =
      {z : P1 L | match z with
        | .finite a => aeval a (wronskian p q) = 0
        | .infty => (wronskian p q).coeff (2 * d - 2) = 0} := rfl

variable {L M : Type*} [Field L] [Algebra K L]

/-- An affine point `P1.finite a` belongs to `criticalPointsP1 d p q L` iff $W(p, q)(a) = 0$. -/
@[simp, grind =]
lemma mem_criticalPointsP1_finite {d : ℕ} {p q : K[X]} {a : L} :
    P1.finite a ∈ criticalPointsP1 d p q L ↔ aeval a (wronskian p q) = 0 := Iff.rfl

/-- The point at infinity `P1.infty` belongs to `criticalPointsP1 d p q L` iff
`(wronskian p q).coeff (2 * d - 2) = 0`. -/
@[simp, grind =]
lemma mem_criticalPointsP1_infty {d : ℕ} {p q : K[X]} :
    P1.infty ∈ criticalPointsP1 d p q L ↔ (wronskian p q).coeff (2 * d - 2) = 0 := Iff.rfl

/-- Reflection symmetry at $\infty$: for $d \ge 1$ with $\deg p \le d$ and $\deg q \le d$,
`P1.infty` is a critical point of $(p, q)$ over $L$ iff `P1.finite 0` is a critical point of
$(\mathcal{R}_d(q), \mathcal{R}_d(p))$. -/
lemma mem_criticalPointsP1_infty_iff_reflect {F : Type*} [Field F] [Algebra F L] {d : ℕ}
    (hd : 1 ≤ d) {p q : F[X]} (hp : p.natDegree ≤ d) (hq : q.natDegree ≤ d) :
    P1.infty ∈ criticalPointsP1 d p q L ↔
      P1.finite 0 ∈ criticalPointsP1 d (reflect d q) (reflect d p) L := by
  rw [mem_criticalPointsP1_infty, mem_criticalPointsP1_finite, wronskian_reflect hd hp hq,
    aeval_def, eval₂_at_zero, coeff_reflect, revAt_zero]
  exact (map_eq_zero_iff (algebraMap F L) (algebraMap F L).injective).symm

/-- Nonzero scalar rescaling leaves `Polynomial.criticalPointsP1` unchanged. -/
@[simp]
lemma criticalPointsP1_C_mul {F : Type*} [Field F] [Algebra F L] (d : ℕ) (p q : F[X]) {c : F}
    (hc : c ≠ 0) :
    criticalPointsP1 d (C c * p) (C c * q) L = criticalPointsP1 d p q L := by
  have hw : wronskian (C c * p) (C c * q) = C (c ^ 2) * wronskian p q := by
    rw [wronskian_C_mul_left, wronskian_C_mul_right, ← mul_assoc, ← C_mul, sq]
  have hc2 : c ^ 2 ≠ 0 := pow_ne_zero 2 hc
  have hc2L : algebraMap F L (c ^ 2) ≠ 0 :=
    (map_ne_zero_iff _ (algebraMap F L).injective).mpr hc2
  ext z
  cases z with
  | finite a =>
    rw [mem_criticalPointsP1_finite, mem_criticalPointsP1_finite, hw, map_mul, aeval_C,
      mul_eq_zero, or_iff_right hc2L]
  | infty =>
    rw [mem_criticalPointsP1_infty, mem_criticalPointsP1_infty, hw, coeff_C_mul,
      mul_eq_zero, or_iff_right hc2]

/-- Base-change invariance of `Polynomial.criticalPointsP1` along a field tower $F \subseteq M
\subseteq L$. -/
lemma criticalPointsP1_map {F : Type*} [Field F] [Field M] [Algebra F M] [Algebra F L]
    [Algebra M L] [IsScalarTower F M L] (d : ℕ) (p q : F[X]) :
    criticalPointsP1 d (p.map (algebraMap F M)) (q.map (algebraMap F M)) L =
      criticalPointsP1 d p q L := by
  have hw : wronskian (p.map (algebraMap F M)) (q.map (algebraMap F M)) =
      (wronskian p q).map (algebraMap F M) := by
    simp [wronskian, derivative_map]
  ext z
  cases z with
  | finite a =>
    simp [hw, aeval_map_algebraMap]
  | infty =>
    simp [hw, coeff_map, map_eq_zero_iff _ (algebraMap F M).injective]

/-- For a polynomial map $(p, 1)$ of formal degree $d$, an affine point `P1.finite a` is critical
iff $p'(a) = 0$. -/
lemma mem_criticalPointsP1_one_right_finite {d : ℕ} {p : K[X]} {a : L} :
    P1.finite a ∈ criticalPointsP1 d p 1 L ↔ aeval a p.derivative = 0 := by
  rw [mem_criticalPointsP1_finite, show (1 : K[X]) = C 1 from C_1.symm, wronskian_C_right]
  simp

/-- Every polynomial map $(p, 1)$ of formal degree $d \ge 2$ with $\deg p \le d$ has `P1.infty` as
a projective critical point. -/
theorem infty_mem_criticalPointsP1_one_right {d : ℕ} (hd : 2 ≤ d) {p : K[X]}
    (hp : p.natDegree ≤ d) : P1.infty ∈ criticalPointsP1 d p 1 L := by
  rw [mem_criticalPointsP1_infty, show (1 : K[X]) = C 1 from C_1.symm, wronskian_C_right, C_1,
    one_mul, coeff_neg, neg_eq_zero]
  refine coeff_eq_zero_of_natDegree_lt ?_
  calc p.derivative.natDegree
      ≤ d - 1 := (natDegree_derivative_le p).trans (Nat.sub_le_sub_right hp 1)
    _ < 2 * d - 2 := by omega

/-- Over an algebraically closed field $L$, every polynomial pair $(p, q)$ of formal degree
$d \ge 2$ with $\deg p \le d$ and $\deg q \le d$ has at least one projective critical point on
$\mathbb{P}^1(L)$. -/
theorem criticalPointsP1_nonempty {F : Type*} [Field F] [Algebra F L] [IsAlgClosed L] {d : ℕ}
    (hd : 2 ≤ d) {p q : F[X]} (hp : p.natDegree ≤ d) (hq : q.natDegree ≤ d) :
    (criticalPointsP1 d p q L).Nonempty := by
  by_cases hinf : (wronskian p q).coeff (2 * d - 2) = 0
  · exact ⟨P1.infty, hinf⟩
  · have hdeg : ((wronskian p q).map (algebraMap F L)).natDegree = 2 * d - 2 := by
      rw [natDegree_map (algebraMap F L)]
      exact le_antisymm (natDegree_wronskian_le (by omega) hp hq) (le_natDegree_of_ne_zero hinf)
    have hw_ne : (wronskian p q).map (algebraMap F L) ≠ 0 :=
      ne_zero_of_natDegree_gt (hdeg ▸ (by omega : 0 < 2 * d - 2))
    obtain ⟨a, ha⟩ := IsAlgClosed.exists_root ((wronskian p q).map (algebraMap F L))
      (by rw [degree_eq_natDegree hw_ne, hdeg, ne_eq, Nat.cast_eq_zero]; omega)
    exact ⟨P1.finite a, by rwa [mem_criticalPointsP1_finite, aeval_def, eval₂_eq_eval_map]⟩

/-- Evaluating `wronskian A B` at a root $a$ of $A$ yields $- A'(a) B(a)$. -/
private lemma aeval_wronskian_of_aeval_eq_zero {R S : Type*} [CommRing R] [CommRing S]
    [Algebra R S] {A B : R[X]} {a : S} (hA : aeval a A = 0) :
    aeval a (wronskian A B) = -(aeval a A.derivative * aeval a B) := by
  simp [wronskian, hA]

/-- Top-degree Wronskian coefficient when $A_d = 0$: for $d \ge 1$ with $\deg A \le d$,
$\deg B \le d$, and $A_d = 0$, the $(2d - 2)$-coefficient of $W(A, B)$ equals $A_{d - 1} B_d$. -/
lemma coeff_wronskian_two_mul_sub_two_of_coeff_eq_zero {R : Type*} [CommRing R] {d : ℕ}
    (hd : 1 ≤ d) {A B : R[X]} (hA : A.natDegree ≤ d) (hB : B.natDegree ≤ d)
    (hAd : A.coeff d = 0) :
    (wronskian A B).coeff (2 * d - 2) = A.coeff (d - 1) * B.coeff d := by
  have hA1 : A.natDegree ≤ d - 1 := by
    rw [natDegree_le_iff_coeff_eq_zero]
    intro n hn
    rcases eq_or_lt_of_le (Nat.succ_le_of_lt hn) with heq | hgt
    · rwa [show n = d by omega]
    · exact coeff_eq_zero_of_natDegree_lt (hA.trans_lt (by omega))
  have hB' : B.derivative.natDegree ≤ d - 1 :=
    (natDegree_derivative_le B).trans (Nat.sub_le_sub_right hB 1)
  rcases eq_or_lt_of_le hd with rfl | hd2
  · have hA0 : A.natDegree = 0 := Nat.eq_zero_of_le_zero hA1
    rw [coeff_wronskian, eq_C_of_natDegree_eq_zero hA0]
    simp [coeff_derivative]
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.succ_le_of_lt hd2)
    have hA1' : A.natDegree ≤ k + 1 := hA1
    have hB'' : B.derivative.natDegree ≤ k + 1 := hB'
    have hA' : A.derivative.natDegree ≤ k :=
      (natDegree_derivative_le A).trans (Nat.sub_le_sub_right hA1' 1)
    rw [show 2 * (k + 2) - 2 = (k + 1) + (k + 1) by omega,
      show k + 2 - 1 = k + 1 by omega, coeff_wronskian,
      coeff_mul_add_eq_of_natDegree_le hA1' hB'',
      show (k + 1) + (k + 1) = k + (k + 2) by omega,
      coeff_mul_add_eq_of_natDegree_le hA' hB,
      coeff_derivative, coeff_derivative]
    push_cast
    ring

end CriticalPointsP1

/-- In any rational map pair $(p, q)$ over a field $K$ of positive formal degree $d \ge 1$, the
denominator $q$ is nonzero. -/
theorem IsRationalMapPair.right_ne_zero_of_pos {K : Type*} [Field K] {d : ℕ} (hd : 1 ≤ d)
    {p q : K[X]} (h : IsRationalMapPair d p q) : q ≠ 0 := by
  intro hq0
  have hcop : IsCoprime p 0 := hq0 ▸ h.isCoprime
  have hp : IsUnit p := isCoprime_zero_right.mp hcop
  have hdeg : max p.natDegree q.natDegree = 0 := by
    rw [hq0, natDegree_zero, natDegree_eq_zero_of_isUnit hp, max_self]
  have := h.max_natDegree
  omega

end Polynomial

namespace RatFunc

section RationalMapInterface

variable {K : Type*} [Field K]

/-- The **formal degree** $\deg(f) := \max(\deg f_{\mathrm{num}}, \deg f_{\mathrm{denom}})$ of a
rational function $f \in K(X)$. -/
noncomputable def formalDegree (f : RatFunc K) : ℕ :=
  max f.num.natDegree f.denom.natDegree

/-- Definitional unfolding of `RatFunc.formalDegree`. -/
@[simp, grind =]
theorem formalDegree_def (f : RatFunc K) :
    f.formalDegree = max f.num.natDegree f.denom.natDegree := rfl

/-- For every rational function $f \in K(X)$, its reduced numerator and denominator form a coprime
rational map pair of formal degree `f.formalDegree`. -/
theorem isRationalMapPair_formalDegree (f : RatFunc K) :
    Polynomial.IsRationalMapPair f.formalDegree f.num f.denom :=
  ⟨Or.inr f.denom_ne_zero, rfl, f.isCoprime_num_denom⟩

/-- Projective evaluation $\mathbb{P}^1(L) \to \mathbb{P}^1(L)$ induced by $f \in K(X)$. -/
noncomputable def evalOnP1 (L : Type*) [Field L] [Algebra K L] (f : RatFunc K) : P1 L → P1 L :=
  Polynomial.evalP1 L f.formalDegree f.num f.denom

/-- Definitional unfolding of `RatFunc.evalOnP1`. -/
theorem evalOnP1_def (L : Type*) [Field L] [Algebra K L] (f : RatFunc K) :
    f.evalOnP1 L = Polynomial.evalP1 L f.formalDegree f.num f.denom := rfl

/-- Projective critical locus $\mathrm{Crit}_{\mathbb{P}^1}(f; L) \subseteq \mathbb{P}^1(L)$ of a
rational function $f \in K(X)$. -/
noncomputable def criticalPointsP1 (f : RatFunc K) (L : Type*) [Field L] [Algebra K L] :
    Set (P1 L) :=
  Polynomial.criticalPointsP1 f.formalDegree f.num f.denom L

/-- Definitional unfolding of `RatFunc.criticalPointsP1`. -/
theorem criticalPointsP1_def (f : RatFunc K) (L : Type*) [Field L] [Algebra K L] :
    f.criticalPointsP1 L = Polynomial.criticalPointsP1 f.formalDegree f.num f.denom L := rfl

/-- For any rational function $f \in K(X)$, `RatFunc.deriv f ≠ 0` iff the Wronskian of its reduced
numerator and denominator is nonzero. -/
theorem deriv_ne_zero_iff_wronskian_ne_zero (f : RatFunc K) :
    f.deriv ≠ 0 ↔ Polynomial.wronskian f.num f.denom ≠ 0 := by
  rw [deriv_def, div_ne_zero_iff, and_iff_left
    (algebraMap_ne_zero (pow_ne_zero 2 f.denom_ne_zero)), ne_eq,
    map_eq_zero_iff _ (RatFunc.algebraMap_injective K)]
  have hw : f.num.derivative * f.denom - f.num * f.denom.derivative =
      -Polynomial.wronskian f.num f.denom := by
    simp [Polynomial.wronskian]
  rw [hw, neg_eq_zero]

/-- Representation invariance of `RatFunc.formalDegree`: for any coprime rational map pair $(p, q)$
of formal degree $d$ with $q \ne 0$, the fraction $p / q \in K(X)$ has `formalDegree = d`. -/
theorem formalDegree_div_of_isRationalMapPair {d : ℕ} {p q : K[X]}
    (h : Polynomial.IsRationalMapPair d p q) (hq : q ≠ 0) :
    (algebraMap K[X] (RatFunc K) p / algebraMap K[X] (RatFunc K) q).formalDegree = d := by
  rw [formalDegree_def, natDegree_num_div_of_isCoprime h.isCoprime hq,
    natDegree_denom_div_of_isCoprime h.isCoprime hq, h.max_natDegree]

variable {L : Type*} [Field L] [Algebra K L]

/-- Representation invariance of `RatFunc.evalOnP1`: for any coprime rational map pair $(p, q)$ of
formal degree $d$ with $q \ne 0$, `(p / q).evalOnP1 L` equals `Polynomial.evalP1 L d p q`. -/
theorem evalOnP1_div_of_isRationalMapPair {d : ℕ} {p q : K[X]}
    (h : Polynomial.IsRationalMapPair d p q) (hq : q ≠ 0) :
    (algebraMap K[X] (RatFunc K) p / algebraMap K[X] (RatFunc K) q).evalOnP1 L =
      Polynomial.evalP1 L d p q := by
  have hlc : q.leadingCoeff⁻¹ ≠ 0 := inv_ne_zero (leadingCoeff_ne_zero.mpr hq)
  ext z : 1
  rw [evalOnP1_def, formalDegree_div_of_isRationalMapPair h hq,
    num_div_eq_of_isCoprime h.isCoprime hq, denom_div_eq_of_isCoprime h.isCoprime hq,
    Polynomial.evalP1_C_mul d p q hlc z]

/-- Representation invariance of `RatFunc.criticalPointsP1`: for any coprime rational map pair
$(p, q)$ of formal degree $d$ with $q \ne 0$, `(p / q).criticalPointsP1 L` equals
`Polynomial.criticalPointsP1 d p q L`. -/
theorem criticalPointsP1_div_of_isRationalMapPair {d : ℕ} {p q : K[X]}
    (h : Polynomial.IsRationalMapPair d p q) (hq : q ≠ 0) :
    (algebraMap K[X] (RatFunc K) p / algebraMap K[X] (RatFunc K) q).criticalPointsP1 L =
      Polynomial.criticalPointsP1 d p q L := by
  have hlc : q.leadingCoeff⁻¹ ≠ 0 := inv_ne_zero (leadingCoeff_ne_zero.mpr hq)
  rw [criticalPointsP1_def, formalDegree_div_of_isRationalMapPair h hq,
    num_div_eq_of_isCoprime h.isCoprime hq, denom_div_eq_of_isCoprime h.isCoprime hq,
    Polynomial.criticalPointsP1_C_mul d p q hlc]

end RationalMapInterface

end RatFunc

/-! ### 2. Characteristic-Free Separability from Nonvanishing Wronskian -/

namespace Polynomial

section SeparableOfWronskian

variable {K L E : Type*} [Field K] [Field L] [Algebra K L]

/-- For a rational map pair $(p, q)$ over $K$ of formal degree $d \ge 1$, the fraction
$p / q \in \mathrm{RatFunc}\,K$ is transcendental over $K$. -/
theorem IsRationalMapPair.transcendental_div {d : ℕ} (hd : 1 ≤ d) {p q : K[X]}
    (h : IsRationalMapPair d p q) :
    Transcendental K (algebraMap K[X] (RatFunc K) p / algebraMap K[X] (RatFunc K) q) := by
  have hq : q ≠ 0 := h.right_ne_zero_of_pos hd
  exact RatFunc.transcendental_of_ne_C _
    (RatFunc.div_ne_C_of_isCoprime h.isCoprime hq (by have := h.max_natDegree; omega))

/-- Evaluating `homComp M g A B` in `RatFunc K` equals $B^M \cdot g(A / B)$ whenever
$\deg g \le M$ and $B \ne 0$. -/
private lemma algebraMap_homComp_eq_pow_mul_aeval_div {M : ℕ} {g A B : K[X]}
    (hg : g.natDegree ≤ M) (hB : B ≠ 0) :
    algebraMap K[X] (RatFunc K) (homComp M g A B) =
      algebraMap K[X] (RatFunc K) B ^ M *
        aeval (algebraMap K[X] (RatFunc K) A / algebraMap K[X] (RatFunc K) B) g := by
  have hBF : algebraMap K[X] (RatFunc K) B ≠ 0 := RatFunc.algebraMap_ne_zero hB
  rw [homComp_eq_sum_range_natDegree hg]
  conv_rhs => rw [g.as_sum_range_C_mul_X_pow]
  rw [map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hiM : i ≤ M := (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)).trans hg
  simp only [map_mul, map_pow, aeval_C, aeval_X, div_pow, RatFunc.algebraMap_C]
  have hBpow : algebraMap K[X] (RatFunc K) B ^ M =
      algebraMap K[X] (RatFunc K) B ^ i * algebraMap K[X] (RatFunc K) B ^ (M - i) := by
    rw [← pow_add, Nat.add_sub_of_le hiM]
  rw [hBpow]
  field_simp [pow_ne_zero i hBF]
  rw [← RatFunc.algebraMap_eq_C]
  ring

/-- Iterating a rational map pair of formal degree $d \ge 1$ with $W(p, q) \ne 0$ preserves
nonvanishing of the Wronskian $W(p_n, q_n) \ne 0$ at every level $n \in \mathbb{N}$. -/
theorem wronskian_iterate_ne_zero {d : ℕ} (hd : 1 ≤ d) {p q : K[X]} (h : IsRationalMapPair d p q)
    (hW : wronskian p q ≠ 0) (n : ℕ) :
    wronskian (iterateP d p q n) (iterateQ d p q n) ≠ 0 := by
  induction n with
  | zero =>
    simp [wronskian]
  | succ n ih =>
    rw [iterateP_succ, iterateQ_succ,
      wronskian_homComp_eq_neg hd h.natDegree_left_le h.natDegree_right_le, neg_ne_zero]
    refine mul_ne_zero ?_ ih
    intro hcomp0
    have hn := h.iterate n
    have hd_pow : 1 ≤ d ^ n := one_le_pow₀ hd
    have hqn : iterateQ d p q n ≠ 0 := hn.right_ne_zero_of_pos hd_pow
    have htr := hn.transcendental_div hd_pow
    have h0 := congrArg (algebraMap K[X] (RatFunc K)) hcomp0
    rw [map_zero, algebraMap_homComp_eq_pow_mul_aeval_div
      (natDegree_wronskian_le hd h.natDegree_left_le h.natDegree_right_le) hqn] at h0
    rcases mul_eq_zero.mp h0 with hB0 | haev0
    · exact pow_ne_zero _ (RatFunc.algebraMap_ne_zero hqn) hB0
    · exact htr ⟨wronskian p q, hW, haev0⟩

/-- **Characteristic-free separability of iterated preimage polynomials**: for any rational map
pair $(p, q)$ of formal degree $d \ge 1$ with $W(p, q) \ne 0$ and any transcendental $t \in L$,
`iteratedPreimagePoly d p q n t` is separable over $L$ for every $n \in \mathbb{N}$. -/
theorem separable_iteratedPreimagePoly_of_wronskian_ne_zero {d : ℕ} (hd : 1 ≤ d) {p q : K[X]}
    (h : IsRationalMapPair d p q) (hW : wronskian p q ≠ 0) (n : ℕ) {t : L}
    (ht : Transcendental K t) : (iteratedPreimagePoly d p q n t).Separable := by
  rw [separable_iteratedPreimagePoly_iff hd h n ht]
  by_contra hboth
  push Not at hboth
  refine wronskian_iterate_ne_zero hd h hW n ?_
  simp [wronskian, hboth.1, hboth.2]

/-- **Characteristic-free $d^n$ preimage count**: when $d \ge 1$, $W(p, q) \ne 0$, $t \in L$ is
transcendental over $K$, and `iteratedPreimagePoly d p q n t` splits in $E$, its `rootSet` in $E$
has exact cardinality $d^n$. -/
theorem card_rootSet_iteratedPreimagePoly_of_wronskian_ne_zero [Field E] [Algebra L E] {d : ℕ}
    (hd : 1 ≤ d) {p q : K[X]} (h : IsRationalMapPair d p q) (hW : wronskian p q ≠ 0) (n : ℕ)
    {t : L} (ht : Transcendental K t)
    (hsplit : ((iteratedPreimagePoly d p q n t).map (algebraMap L E)).Splits) :
    Nat.card ((iteratedPreimagePoly d p q n t).rootSet E) = d ^ n :=
  card_rootSet_iteratedPreimagePoly h n ht
    (separable_iteratedPreimagePoly_of_wronskian_ne_zero hd h hW n ht) hsplit

end SeparableOfWronskian

end Polynomial

/-! ### 3. Places of `RatFunc K` via `P1 K` and Genus-Zero Hurwitz Rigidity -/

namespace P1

section RatFuncPlaces

/-- The degree-$1$ place of `RatFunc K` associated to a point $z \in \mathbb{P}^1(K)$: `P1.finite a`
maps to the $(X - a)$-adic place and `P1.infty` maps to `TauCeti.Place.infty K`. -/
noncomputable def ratFuncPlace {K : Type*} [Field K] : P1 K → TauCeti.Place K (RatFunc K)
  | .finite a => TauCeti.Place.adicOfIrreducible (Polynomial.irreducible_X_sub_C a)
  | .infty => TauCeti.Place.infty K

/-- `P1.ratFuncPlace` sends `P1.finite a` to `adicOfIrreducible (irreducible_X_sub_C a)`. -/
@[simp, grind =]
theorem ratFuncPlace_finite {K : Type*} [Field K] (a : K) :
    (P1.finite a).ratFuncPlace =
      TauCeti.Place.adicOfIrreducible (Polynomial.irreducible_X_sub_C a) := rfl

/-- `P1.ratFuncPlace` sends `P1.infty` to `TauCeti.Place.infty K`. -/
@[simp, grind =]
theorem ratFuncPlace_infty (K : Type*) [Field K] :
    (P1.infty : P1 K).ratFuncPlace = TauCeti.Place.infty K := rfl

/-- Injectivity of `P1.ratFuncPlace : P1 K → TauCeti.Place K (RatFunc K)`. -/
theorem ratFuncPlace_injective (K : Type*) [Field K] :
    Function.Injective (P1.ratFuncPlace (K := K)) := by
  rintro (a | _) (b | _) h
  · exact congrArg P1.finite (TauCeti.Place.adicOfIrreducible_X_sub_C_injective h)
  · exact absurd h (TauCeti.Place.adicOfIrreducible_ne_infty _)
  · exact absurd h.symm (TauCeti.Place.adicOfIrreducible_ne_infty _)
  · rfl

/-- Over an algebraically closed field $K$, `P1.ratFuncPlace` is a bijection between
$\mathbb{P}^1(K)$ and `TauCeti.Place K (RatFunc K)`. -/
noncomputable def ratFuncPlaceEquivAlgClosed (K : Type*) [Field K] [IsAlgClosed K] :
    P1 K ≃ TauCeti.Place K (RatFunc K) :=
  Equiv.ofBijective P1.ratFuncPlace ⟨ratFuncPlace_injective K, fun P ↦ by
    have hdeg : P.degree = 1 :=
      P.degree_eq_one_of_isAlgClosed_of_isFunctionField (TauCeti.IsFunctionField.ratFunc K)
    rcases TauCeti.Place.eq_infty_or_exists_eq_adicOfIrreducible_X_sub_C hdeg with rfl | ⟨a, rfl⟩
    · exact ⟨P1.infty, rfl⟩
    · exact ⟨P1.finite a, rfl⟩⟩

/-- Applying `P1.ratFuncPlaceEquivAlgClosed K` evaluates `P1.ratFuncPlace`. -/
@[simp, grind =]
theorem ratFuncPlaceEquivAlgClosed_apply {K : Type*} [Field K] [IsAlgClosed K] (z : P1 K) :
    ratFuncPlaceEquivAlgClosed K z = z.ratFuncPlace := rfl

end RatFuncPlaces

end P1

namespace RatFunc

section

open TauCeti

/-- **Genus-zero Hurwitz unramified rigidity**: over an algebraically closed field $K$, every
finite separable extension $F / \mathrm{RatFunc}\,K$ in which all places of `RatFunc K` are
unramified has degree $[F : \mathrm{RatFunc}\,K] = 1$. -/
theorem finrank_eq_one_of_forall_isUnramified {K F : Type*} [Field K] [IsAlgClosed K]
    [Field F] [Algebra K F] [Algebra (RatFunc K) F] [IsScalarTower K (RatFunc K) F]
    [FiniteDimensional (RatFunc K) F] [Algebra.IsSeparable (RatFunc K) F]
    (hunram : ∀ P : Place K (RatFunc K), P.IsUnramified (k' := K) (F' := F)) :
    Module.finrank (RatFunc K) F = 1 := by
  by_contra hne
  have hgt : 1 < Module.finrank (RatFunc K) F := by
    have hpos : 0 < Module.finrank (RatFunc K) F := Module.finrank_pos
    omega
  have hex : IsIntegrallyClosedIn K F := isIntegrallyClosedIn_of_isAlgClosed
  refine different_ne_zero_of_one_lt_finrank hex hgt ?_
  rw [Divisor.different_eq_zero_iff]
  intro P'
  rw [Place.differentExponent_eq_zero_iff,
    ← Place.ramificationIdx_eq_one_and_isSeparable_iff_isUnramifiedAt]
  exact ((Place.isUnramified_iff _).mp (hunram (P'.restrict K (RatFunc K)))).2 P' rfl

end

end RatFunc

/-! ### 4. Exact Branch Places of Single-Step Rational Preimage Extensions -/

namespace Polynomial

section BranchPlaces

variable {K : Type*} [Field K]

/-- Over an algebraically closed constant field $K$, residue extensions between finite extensions of
function fields over $K$ are automatically separable. -/
lemma isSeparable_residueField_of_isAlgClosed [IsAlgClosed K] {F F' : Type*} [Field F] [Field F']
    [Algebra K F] [Algebra K F'] [Algebra F F'] [IsScalarTower K F F']
    [FiniteDimensional F F'] (hF : TauCeti.IsFunctionField K F) (P' : TauCeti.Place K F') :
    Algebra.IsSeparable (P'.restrict K F).ResidueField P'.ResidueField := by
  have hF' : TauCeti.IsFunctionField K F' := hF.finite_extension
  have hd1 : P'.degree = 1 := P'.degree_eq_one_of_isAlgClosed_of_isFunctionField hF'
  have hd0 : (P'.restrict K F).degree = 1 :=
    (P'.restrict K F).degree_eq_one_of_isAlgClosed_of_isFunctionField hF
  exact (TauCeti.Place.isSeparable_residueField_iff_of_degree_eq_one P' hd1 hd0).mpr inferInstance

/-- Auxiliary valuation-order lemma at a finite place $X - a$: for $A, B \in K[X]$ with
$A \ne 0$ and $B(a) \ne 0$, the $(X - a)$-adic order of $A / B$ in `RatFunc K` equals
`A.rootMultiplicity a`. -/
private lemma ord_adic_div_eq_rootMultiplicity {A B : K[X]} {a : K} (hA0 : A ≠ 0)
    (hBa : B.eval a ≠ 0) :
    (TauCeti.Place.adicOfIrreducible (irreducible_X_sub_C a)).ord
      (algebraMap K[X] (RatFunc K) A / algebraMap K[X] (RatFunc K) B) =
        (A.rootMultiplicity a : ℤ) := by
  classical
  have hB0 : B ≠ 0 := fun h0 ↦ hBa (by simp [h0])
  have hndvd : ¬ (X - C a) ∣ B := fun hdvd ↦ hBa (dvd_iff_isRoot.mp hdvd)
  rw [TauCeti.Place.ord_div _ (RatFunc.algebraMap_ne_zero hA0) (RatFunc.algebraMap_ne_zero hB0),
    TauCeti.Place.ord_adicOfIrreducible_algebraMap,
    TauCeti.Place.ord_adicOfIrreducible_algebraMap,
    multiplicity_eq_zero_of_not_dvd hndvd, Nat.cast_zero, sub_zero,
    rootMultiplicity_eq_multiplicity, ite_eq_right_iff.mpr fun h0 ↦ (hA0 h0).elim]

/-- Auxiliary valuation-order lemma at $\infty$: for nonzero $A, B \in K[X]$, the $\infty$-adic
order of $A / B$ in `RatFunc K` equals `B.natDegree - A.natDegree`. -/
private lemma ord_infty_div_eq_sub_natDegree {A B : K[X]} (hA0 : A ≠ 0) (hB0 : B ≠ 0) :
    (TauCeti.Place.infty K).ord
      (algebraMap K[X] (RatFunc K) A / algebraMap K[X] (RatFunc K) B) =
        (B.natDegree : ℤ) - A.natDegree := by
  rw [TauCeti.Place.ord_div _ (RatFunc.algebraMap_ne_zero hA0) (RatFunc.algebraMap_ne_zero hB0),
    TauCeti.Place.ord_infty, TauCeti.Place.ord_infty, RatFunc.intDegree_polynomial,
    RatFunc.intDegree_polynomial]
  ring

/-- Local ramification characterization on `RatFunc K` at every projective point $\alpha \in
\mathbb{P}^1(K)$ for $t_0 = p / q$. -/
private theorem local_ord_rational_map_at_P1 {d : ℕ} (hd : 1 ≤ d) {p q : K[X]}
    (h : IsRationalMapPair d p q) (α : P1 K) :
    let t0 : RatFunc K := algebraMap K[X] (RatFunc K) p / algebraMap K[X] (RatFunc K) q
    (∀ b : K, evalP1 K d p q α = P1.finite b →
      1 ≤ α.ratFuncPlace.ord (t0 - RatFunc.C b) ∧
        (2 ≤ α.ratFuncPlace.ord (t0 - RatFunc.C b) ↔ α ∈ criticalPointsP1 d p q K)) ∧
    (evalP1 K d p q α = P1.infty →
      1 ≤ α.ratFuncPlace.ord t0⁻¹ ∧
        (2 ≤ α.ratFuncPlace.ord t0⁻¹ ↔ α ∈ criticalPointsP1 d p q K)) := by
  intro t0
  have haeval (g : K[X]) (x : K) : aeval x g = g.eval x := by simp [aeval_def]
  have hw_swap (A B : K[X]) : wronskian A B = -wronskian B A :=
    neg_eq_iff_eq_neg.mp (wronskian_neg_eq A B)
  have hq0 : q ≠ 0 := h.right_ne_zero_of_pos hd
  have hqF : algebraMap K[X] (RatFunc K) q ≠ 0 := RatFunc.algebraMap_ne_zero hq0
  have ht0_sub (b : K) :
      t0 - RatFunc.C b =
        algebraMap K[X] (RatFunc K) (p - C b * q) / algebraMap K[X] (RatFunc K) q := by
    rw [← RatFunc.algebraMap_C, div_sub' hqF, ← map_mul, mul_comm q (C b), ← map_sub]
  have hsub_ne_zero (b : K) : p - C b * q ≠ 0 := fun h0 ↦ by
    have hp_eq : p = C b * q := sub_eq_zero.mp h0
    have hq_unit : IsUnit q := by
      obtain ⟨u, v, huv⟩ := h.isCoprime
      exact isUnit_of_dvd_one ⟨u * C b + v, by rw [← huv, hp_eq]; ring⟩
    have hqdeg : q.natDegree = 0 := natDegree_eq_zero_of_isUnit hq_unit
    have hpdeg : p.natDegree = 0 := by
      rw [hp_eq]
      exact Nat.eq_zero_of_le_zero ((natDegree_C_mul_le b q).trans_eq hqdeg)
    have := h.max_natDegree; omega
  cases α with
  | finite a =>
    have hev : evalP1 K d p q (P1.finite a) = P1.mkHom (p.eval a) (q.eval a) := by
      rw [evalP1_finite h.natDegree_left_le h.natDegree_right_le, haeval, haeval]
    by_cases hqa : q.eval a = 0
    · have hpa : p.eval a ≠ 0 := fun hpa ↦ by
        obtain ⟨u, v, huv⟩ := h.isCoprime
        simpa [hpa, hqa] using congrArg (eval a) huv
      have hev' : evalP1 K d p q (P1.finite a) = P1.infty := by
        rw [hev, hqa, P1.mkHom_zero_right]
      refine ⟨fun b hb ↦ absurd (hev'.symm.trans hb) (P1.infty_ne_finite b), fun _ ↦ ?_⟩
      have ht0_inv : t0⁻¹ = algebraMap K[X] (RatFunc K) q / algebraMap K[X] (RatFunc K) p :=
        inv_div _ _
      rw [P1.ratFuncPlace_finite, ht0_inv, ord_adic_div_eq_rootMultiplicity hq0 hpa]
      have hrm_pos : 1 ≤ q.rootMultiplicity a :=
        Nat.succ_le_of_lt ((rootMultiplicity_pos hq0).mpr hqa)
      refine ⟨by exact_mod_cast hrm_pos, ?_⟩
      rw [mem_criticalPointsP1_finite, hw_swap p q, map_neg, neg_eq_zero,
        aeval_wronskian_of_aeval_eq_zero (by rw [haeval]; exact hqa), neg_eq_zero, haeval, haeval,
        mul_eq_zero, or_iff_left hpa]
      have hlt : 2 ≤ (q.rootMultiplicity a : ℤ) ↔ 1 < q.rootMultiplicity a := ⟨by omega, by omega⟩
      rw [hlt, one_lt_rootMultiplicity_iff_isRoot hq0]
      exact ⟨fun h2 ↦ h2.2, fun hd' ↦ ⟨hqa, hd'⟩⟩
    · have hev' : evalP1 K d p q (P1.finite a) = P1.finite (p.eval a / q.eval a) := by
        rw [hev, P1.mkHom_of_ne_zero _ hqa]
      refine ⟨fun b hb ↦ ?_, fun hinf ↦ absurd (hev'.symm.trans hinf) (P1.finite_ne_infty _)⟩
      have hb_eq : b = p.eval a / q.eval a := (P1.finite_injective (hev'.symm.trans hb)).symm
      subst hb_eq
      set b := p.eval a / q.eval a
      set A := p - C b * q
      have hAa : A.eval a = 0 := by simp [A, b, div_mul_cancel₀ _ hqa]
      have hA0 : A ≠ 0 := hsub_ne_zero b
      rw [P1.ratFuncPlace_finite, ht0_sub b, ord_adic_div_eq_rootMultiplicity hA0 hqa]
      have hrm_pos : 1 ≤ A.rootMultiplicity a :=
        Nat.succ_le_of_lt ((rootMultiplicity_pos hA0).mpr hAa)
      refine ⟨by exact_mod_cast hrm_pos, ?_⟩
      have hwA : wronskian p q = wronskian A q := by
        have hpA : p = A + C b * q := by simp [A]
        conv_lhs => rw [hpA]
        rw [wronskian_add_left, wronskian_C_mul_left, wronskian_self_eq_zero, mul_zero, add_zero]
      rw [mem_criticalPointsP1_finite, hwA,
        aeval_wronskian_of_aeval_eq_zero (by rw [haeval]; exact hAa), neg_eq_zero, haeval, haeval,
        mul_eq_zero, or_iff_left hqa]
      have hlt : 2 ≤ (A.rootMultiplicity a : ℤ) ↔ 1 < A.rootMultiplicity a := ⟨by omega, by omega⟩
      rw [hlt, one_lt_rootMultiplicity_iff_isRoot hA0]
      exact ⟨fun h2 ↦ h2.2, fun hd' ↦ ⟨hAa, hd'⟩⟩
  | infty =>
    have hev : evalP1 K d p q P1.infty = P1.mkHom (p.coeff d) (q.coeff d) := by
      rw [evalP1_infty, Algebra.algebraMap_self, RingHom.id_apply, RingHom.id_apply]
    by_cases hqd : q.coeff d = 0
    · have hpd : p.coeff d ≠ 0 := by
        rcases h.coeff_ne_zero with hp | hq
        · exact hp
        · exact absurd hqd hq
      have hpdeg : p.natDegree = d := h.natDegree_left_eq_of_coeff_ne_zero hpd
      have hp0 : p ≠ 0 := fun hp0 ↦ hpd (by simp [hp0])
      have hev' : evalP1 K d p q P1.infty = P1.infty := by
        rw [hev, hqd, P1.mkHom_zero_right]
      refine ⟨fun b hb ↦ absurd (hev'.symm.trans hb) (P1.infty_ne_finite b), fun _ ↦ ?_⟩
      have ht0_inv : t0⁻¹ = algebraMap K[X] (RatFunc K) q / algebraMap K[X] (RatFunc K) p :=
        inv_div _ _
      rw [P1.ratFuncPlace_infty, ht0_inv, ord_infty_div_eq_sub_natDegree hq0 hp0, hpdeg]
      have hq_lt : q.natDegree ≤ d - 1 := by
        rw [natDegree_le_iff_coeff_eq_zero]
        intro n hn
        rcases eq_or_lt_of_le (Nat.succ_le_of_lt hn) with heq | hgt
        · rwa [show n = d by omega]
        · exact coeff_eq_zero_of_natDegree_lt (h.natDegree_right_le.trans_lt (by omega))
      refine ⟨by omega, ?_⟩
      rw [mem_criticalPointsP1_infty, hw_swap p q, coeff_neg, neg_eq_zero,
        coeff_wronskian_two_mul_sub_two_of_coeff_eq_zero hd h.natDegree_right_le
          h.natDegree_left_le hqd, mul_eq_zero, or_iff_left hpd]
      constructor
      · intro h2
        exact coeff_eq_zero_of_natDegree_lt (by omega)
      · intro hqd1
        rcases eq_or_lt_of_le hd with rfl | hd2
        · exfalso
          exact hq0 (by rw [eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hq_lt), hqd1, C_0])
        · have hq_le2 : q.natDegree ≤ d - 2 := by
            rw [natDegree_le_iff_coeff_eq_zero]
            intro n hn
            rcases eq_or_lt_of_le (Nat.succ_le_of_lt hn) with heq | hgt
            · rwa [show n = d - 1 by omega]
            · exact coeff_eq_zero_of_natDegree_lt (hq_lt.trans_lt (by omega))
          omega
    · have hev' : evalP1 K d p q P1.infty = P1.finite (p.coeff d / q.coeff d) := by
        rw [hev, P1.mkHom_of_ne_zero _ hqd]
      refine ⟨fun b hb ↦ ?_, fun hinf ↦ absurd (hev'.symm.trans hinf) (P1.finite_ne_infty _)⟩
      have hb_eq : b = p.coeff d / q.coeff d := (P1.finite_injective (hev'.symm.trans hb)).symm
      subst hb_eq
      have hqdeg : q.natDegree = d := h.natDegree_right_eq_of_coeff_ne_zero hqd
      set b := p.coeff d / q.coeff d
      set A := p - C b * q
      have hA0 : A ≠ 0 := hsub_ne_zero b
      have hAd : A.coeff d = 0 := by simp [A, b, div_mul_cancel₀ _ hqd]
      have hAdeg_le : A.natDegree ≤ d :=
        (natDegree_sub_le p (C b * q)).trans
          (max_le h.natDegree_left_le ((natDegree_C_mul_le b q).trans h.natDegree_right_le))
      have hA_lt : A.natDegree ≤ d - 1 := by
        rw [natDegree_le_iff_coeff_eq_zero]
        intro n hn
        rcases eq_or_lt_of_le (Nat.succ_le_of_lt hn) with heq | hgt
        · rwa [show n = d by omega]
        · exact coeff_eq_zero_of_natDegree_lt (hAdeg_le.trans_lt (by omega))
      rw [P1.ratFuncPlace_infty, ht0_sub b, ord_infty_div_eq_sub_natDegree hA0 hq0, hqdeg]
      have hwA : wronskian p q = wronskian A q := by
        have hpA : p = A + C b * q := by simp [A]
        conv_lhs => rw [hpA]
        rw [wronskian_add_left, wronskian_C_mul_left, wronskian_self_eq_zero, mul_zero, add_zero]
      refine ⟨by omega, ?_⟩
      rw [mem_criticalPointsP1_infty, hwA,
        coeff_wronskian_two_mul_sub_two_of_coeff_eq_zero hd hAdeg_le h.natDegree_right_le hAd,
        mul_eq_zero, or_iff_left hqd]
      constructor
      · intro h2
        exact coeff_eq_zero_of_natDegree_lt (by omega)
      · intro hAd1
        rcases eq_or_lt_of_le hd with rfl | hd2
        · exfalso
          exact hA0 (by rw [eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hA_lt), hAd1, C_0])
        · have hA_le2 : A.natDegree ≤ d - 2 := by
            rw [natDegree_le_iff_coeff_eq_zero]
            intro n hn
            rcases eq_or_lt_of_le (Nat.succ_le_of_lt hn) with heq | hgt
            · rwa [show n = d - 1 by omega]
            · exact coeff_eq_zero_of_natDegree_lt (hA_lt.trans_lt (by omega))
          omega

/-- **Branch places of a single-step preimage extension**: over an algebraically closed field $K$,
let $(p, q)$ be a rational map pair of formal degree $d \ge 1$ and let $F / \mathrm{RatFunc}\,K$ be
a finite field extension generated over `RatFunc K` by a root $u \in F$ of
`iteratedPreimagePoly d p q 1 (RatFunc.X : RatFunc K)`. Then every branch place of
$F / \mathrm{RatFunc}\,K$ lies in the image of `criticalPointsP1 d p q K` under
`α ↦ (evalP1 K d p q α).ratFuncPlace`. -/
theorem branchPlaces_of_adjoin_root_iteratedPreimagePoly_one_subset [IsAlgClosed K] {F : Type*}
    [Field F] [Algebra K F] [Algebra (RatFunc K) F] [IsScalarTower K (RatFunc K) F]
    [FiniteDimensional (RatFunc K) F] {d : ℕ} (hd : 1 ≤ d) {p q : K[X]}
    (h : IsRationalMapPair d p q) {u : F} (hgen : (RatFunc K)⟮u⟯ = ⊤)
    (hu : aeval u (iteratedPreimagePoly d p q 1 (RatFunc.X : RatFunc K)) = 0) :
    TauCeti.Place.branchPlaces K F ⊆
      (fun α : P1 K ↦ (evalP1 K d p q α).ratFuncPlace) '' criticalPointsP1 d p q K := by
  have ht : Transcendental K (RatFunc.X : RatFunc K) := RatFunc.transcendental_X
  have hu_mem : u ∈ (iteratedPreimagePoly d p q 1 (RatFunc.X : RatFunc K)).rootSet F :=
    (mem_rootSet_of_ne (iteratedPreimagePoly_ne_zero h 1 ht)).mpr hu
  have hu_tr : Transcendental K u :=
    transcendental_of_mem_rootSet_iteratedPreimagePoly h 1 ht hu_mem
  have hq0 : q ≠ 0 := h.right_ne_zero_of_pos hd
  have hqu : aeval u q ≠ 0 := fun h0 ↦ hu_tr ⟨q, hq0, h0⟩
  have heq0 := hu
  rw [iteratedPreimagePoly_one h.natDegree_left_le h.natDegree_right_le, map_sub, map_mul,
    aeval_C, aeval_map_algebraMap, aeval_map_algebraMap, sub_eq_zero] at heq0
  have ht_eq : algebraMap (RatFunc K) F RatFunc.X = aeval u p / aeval u q :=
    (eq_div_iff hqu).mpr heq0.symm
  -- Identify `F = K⟮u⟯ ≃ₐ[K] RatFunc K` sending `algebraMap (RatFunc K) F RatFunc.X` to `p / q`.
  have hKu_top : K⟮u⟯ = ⊤ := by
    rw [eq_top_iff]
    intro z _
    have haev_mem : ∀ f : K[X], aeval u f ∈ K⟮u⟯ := fun f ↦ by
      induction f using Polynomial.induction_on' with
      | add f₁ f₂ h₁ h₂ => rw [map_add]; exact add_mem h₁ h₂
      | monomial n c =>
        rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, aeval_C, aeval_X]
        exact mul_mem (K⟮u⟯.algebraMap_mem c)
          (pow_mem (IntermediateField.mem_adjoin_simple_self K u) n)
    have hRF_mem : ∀ r : RatFunc K, algebraMap (RatFunc K) F r ∈ K⟮u⟯ := fun r ↦ by
      have hX_mem : algebraMap (RatFunc K) F RatFunc.X ∈ K⟮u⟯ := by
        rw [ht_eq]
        exact div_mem (haev_mem p) (haev_mem q)
      rw [← r.num_div_denom, map_div₀]
      have hpoly : ∀ f : K[X], algebraMap (RatFunc K) F (algebraMap K[X] (RatFunc K) f) ∈ K⟮u⟯ :=
        fun f ↦ by
          induction f using Polynomial.induction_on' with
          | add f₁ f₂ h₁ h₂ => rw [map_add, map_add]; exact add_mem h₁ h₂
          | monomial n c =>
            rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, RatFunc.algebraMap_C,
              RatFunc.algebraMap_X, map_mul, map_pow, ← RatFunc.algebraMap_eq_C,
              ← IsScalarTower.algebraMap_apply K (RatFunc K) F]
            exact mul_mem (K⟮u⟯.algebraMap_mem c) (pow_mem hX_mem n)
      exact div_mem (hpoly r.num) (hpoly r.denom)
    let Ku_RF : IntermediateField (RatFunc K) F :=
      { carrier := (K⟮u⟯ : Set F)
        add_mem' := K⟮u⟯.add_mem'
        zero_mem' := K⟮u⟯.zero_mem'
        mul_mem' := K⟮u⟯.mul_mem'
        one_mem' := K⟮u⟯.one_mem'
        inv_mem' := K⟮u⟯.inv_mem'
        algebraMap_mem' := hRF_mem }
    exact (IntermediateField.adjoin_simple_le_iff.mpr
      (IntermediateField.mem_adjoin_simple_self K u) : (RatFunc K)⟮u⟯ ≤ Ku_RF)
      (hgen ▸ IntermediateField.mem_top)
  let eRF : RatFunc K ≃ₐ[K] K⟮u⟯ := RatFunc.algEquivOfTranscendental u hu_tr
  let e : F ≃ₐ[K] RatFunc K :=
    ((eRF.trans (IntermediateField.equivOfEq hKu_top)).trans IntermediateField.topEquiv).symm
  set t0 : RatFunc K := algebraMap K[X] (RatFunc K) p / algebraMap K[X] (RatFunc K) q
  have he_X : e (algebraMap (RatFunc K) F RatFunc.X) = t0 := by
    apply e.symm.injective
    rw [AlgEquiv.symm_apply_apply]
    have hpoly_eval : ∀ f : K[X], e.symm (algebraMap K[X] (RatFunc K) f) = aeval u f := fun f ↦ by
      induction f using Polynomial.induction_on' with
      | add f₁ f₂ h₁ h₂ => simp [map_add, h₁, h₂]
      | monomial n c =>
        rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, RatFunc.algebraMap_C, RatFunc.algebraMap_X,
          map_mul, map_pow, ← RatFunc.algebraMap_eq_C, AlgEquiv.commutes]
        have heX : e.symm RatFunc.X = u := by
          simp [e, eRF, RatFunc.algEquivOfTranscendental_X]
        rw [heX]; simp
    rw [map_div₀, hpoly_eval p, hpoly_eval q, ← ht_eq]
  -- Extract a place `P'` of `F` above `P` with `ramificationIdx ≥ 2`.
  intro P hP
  rw [TauCeti.Place.mem_branchPlaces_iff, TauCeti.Place.isUnramified_iff, not_and_or] at hP
  have hF_ff : TauCeti.IsFunctionField K F := (TauCeti.IsFunctionField.ratFunc K).finite_extension
  have hexists : ∃ P' : TauCeti.Place K F, P'.restrict K (RatFunc K) = P :=
    TauCeti.Place.restrict_surjective_of_finiteDimensional (TauCeti.IsFunctionField.ratFunc K) hF_ff
      P
  rcases hP with hno | hnot_all
  · exact absurd hexists hno
  push Not at hnot_all
  obtain ⟨P', hP'_res, hP'_ram_or_insep⟩ := hnot_all
  have hsep_res := isSeparable_residueField_of_isAlgClosed (TauCeti.IsFunctionField.ratFunc K) P'
  have hram_ge2 : 2 ≤ TauCeti.Place.ramificationIdx (RatFunc K) P' := by
    have hpos := TauCeti.Place.ramificationIdx_pos (RatFunc K) P'
    have hne1 : TauCeti.Place.ramificationIdx (RatFunc K) P' ≠ 1 :=
      fun h1 ↦ hP'_ram_or_insep h1 hsep_res
    omega
  -- Transport `P'` along `e` to a place `Q = α.ratFuncPlace` of `RatFunc K`.
  set Q : TauCeti.Place K (RatFunc K) := P'.map e
  set α : P1 K := (P1.ratFuncPlaceEquivAlgClosed K).symm Q
  have hQ : α.ratFuncPlace = Q :=
    (P1.ratFuncPlaceEquivAlgClosed K).apply_symm_apply Q
  have hloc := local_ord_rational_map_at_P1 hd h α
  cases hβ : evalP1 K d p q α with
  | finite b =>
    have hloc_b := hloc.1 b hβ
    have he_sub : e (algebraMap (RatFunc K) F (RatFunc.X - RatFunc.C b)) = t0 - RatFunc.C b := by
      rw [map_sub, map_sub, he_X, ← RatFunc.algebraMap_eq_C,
        ← IsScalarTower.algebraMap_apply K (RatFunc K) F, AlgEquiv.commutes]
    have hord_eq : α.ratFuncPlace.ord (t0 - RatFunc.C b) =
        TauCeti.Place.ramificationIdx (RatFunc K) P' * P.ord (RatFunc.X - RatFunc.C b) := by
      rw [hQ, ← he_sub, TauCeti.Place.ord_map_apply,
        TauCeti.Place.ord_algebraMap_restrict K (RatFunc K) P', hP'_res]
    have hP_pos : 0 < P.ord (RatFunc.X - RatFunc.C b) := by
      have h1 := hloc_b.1
      rw [hord_eq] at h1
      have hram_pos : (0 : ℤ) < TauCeti.Place.ramificationIdx (RatFunc K) P' := by omega
      exact pos_of_mul_pos_right (by omega) hram_pos.le
    have hP_eq : P = (P1.finite b).ratFuncPlace :=
      TauCeti.Place.ord_X_sub_C_pos_iff.mp hP_pos
    have hord_P : P.ord (RatFunc.X - RatFunc.C b) = 1 := by
      rw [hP_eq]; exact TauCeti.Place.ord_adicOfIrreducible_X_sub_C_self b
    have hα_crit : α ∈ criticalPointsP1 d p q K := by
      refine hloc_b.2.mp ?_
      rw [hord_eq, hord_P, mul_one]
      exact_mod_cast hram_ge2
    exact ⟨α, hα_crit, by dsimp only; rw [hβ, hP_eq]⟩
  | infty =>
    have hloc_inf := hloc.2 hβ
    have he_inv : e (algebraMap (RatFunc K) F (RatFunc.X : RatFunc K)⁻¹) = t0⁻¹ := by
      rw [map_inv₀, map_inv₀, he_X]
    have hord_eq : α.ratFuncPlace.ord t0⁻¹ =
        TauCeti.Place.ramificationIdx (RatFunc K) P' * P.ord (RatFunc.X : RatFunc K)⁻¹ := by
      rw [hQ, ← he_inv, TauCeti.Place.ord_map_apply,
        TauCeti.Place.ord_algebraMap_restrict K (RatFunc K) P', hP'_res]
    have hP_pos : 0 < P.ord (RatFunc.X : RatFunc K)⁻¹ := by
      have h1 := hloc_inf.1
      rw [hord_eq] at h1
      have hram_pos : (0 : ℤ) < TauCeti.Place.ramificationIdx (RatFunc K) P' := by omega
      exact pos_of_mul_pos_right (by omega) hram_pos.le
    have hP_eq : P = (P1.infty : P1 K).ratFuncPlace := by
      rw [P1.ratFuncPlace_infty]
      refine TauCeti.Place.X_notMem_integers_iff_eq_infty.mp ?_
      rw [TauCeti.Place.mem_integers_iff_ord_nonneg, not_le]
      rw [TauCeti.Place.ord_inv] at hP_pos
      omega
    have hord_P : P.ord (RatFunc.X : RatFunc K)⁻¹ = 1 := by
      rw [hP_eq, P1.ratFuncPlace_infty]
      exact TauCeti.Place.ord_infty_inv_X
    have hα_crit : α ∈ criticalPointsP1 d p q K := by
      refine hloc_inf.2.mp ?_
      rw [hord_eq, hord_P, mul_one]
      exact_mod_cast hram_ge2
    exact ⟨α, hα_crit, by dsimp only; rw [hβ, hP_eq]⟩

/-- **Branch places of the level-$1$ Galois splitting field**: over an algebraically closed field
$K$, for $(p, q)$ a rational map pair of formal degree $d \ge 1$ with $W(p, q) \ne 0$ and any
overfield $E / \mathrm{RatFunc}\,K$ in which $F_1(X) = p(X) - t\,q(X)$ splits, the branch places of
the splitting subfield `IntermediateField.adjoin (RatFunc K) (F_1.rootSet E)` over `RatFunc K` lie
inside `(fun α ↦ (evalP1 K d p q α).ratFuncPlace) '' criticalPointsP1 d p q K`. -/
theorem branchPlaces_adjoin_rootSet_iteratedPreimagePoly_one_subset [IsAlgClosed K] {E : Type*}
    [Field E] [Algebra K E] [Algebra (RatFunc K) E] [IsScalarTower K (RatFunc K) E]
    {d : ℕ} (hd : 1 ≤ d) {p q : K[X]} (h : IsRationalMapPair d p q) (hW : wronskian p q ≠ 0)
    (hsplit : ((iteratedPreimagePoly d p q 1 (RatFunc.X : RatFunc K)).map
      (algebraMap (RatFunc K) E)).Splits) :
    let F1 := iteratedPreimagePoly d p q 1 (RatFunc.X : RatFunc K)
    let E1 := IntermediateField.adjoin (RatFunc K) (F1.rootSet E)
    let _ : FiniteDimensional (RatFunc K) E1 :=
      let _ := IntermediateField.adjoin_rootSet_isSplittingField hsplit
      IsSplittingField.finiteDimensional E1 F1
    TauCeti.Place.branchPlaces K E1 ⊆
      (fun α : P1 K ↦ (evalP1 K d p q α).ratFuncPlace) '' criticalPointsP1 d p q K := by
  intro F1 E1 _
  have ht : Transcendental K (RatFunc.X : RatFunc K) := RatFunc.transcendental_X
  have hsf : IsSplittingField (RatFunc K) E1 F1 :=
    IntermediateField.adjoin_rootSet_isSplittingField hsplit
  have _ : FiniteDimensional (RatFunc K) E1 := IsSplittingField.finiteDimensional E1 F1
  have _ : Normal (RatFunc K) E1 := Normal.of_isSplittingField F1
  have hsep : F1.Separable := separable_iteratedPreimagePoly_of_wronskian_ne_zero hd h hW 1 ht
  have _ : Algebra.IsSeparable (RatFunc K) E1 :=
    (IntermediateField.isSeparable_adjoin_iff_isSeparable (RatFunc K) E).mpr fun x hx ↦
      hsep.of_dvd (minpoly.dvd (RatFunc K) x (aeval_eq_zero_of_mem_rootSet hx))
  have _ : IsGalois (RatFunc K) E1 := ⟨⟩
  have hirr : Irreducible F1 := irreducible_iteratedPreimagePoly_ratFunc h (by simpa using hd)
  -- Pick one root `u` of `F1` in `E1`.
  have hcard : Nat.card (F1.rootSet E) = d := by
    simpa using card_rootSet_iteratedPreimagePoly_of_wronskian_ne_zero hd h hW 1 ht hsplit
  have hne : (F1.rootSet E).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    rw [hemp] at hcard; simp at hcard; omega
  obtain ⟨u, hu⟩ := hne
  let u1 : E1 := ⟨u, IntermediateField.subset_adjoin (RatFunc K) _ hu⟩
  let Mu : IntermediateField (RatFunc K) E1 := (RatFunc K)⟮u1⟯
  have hu1_root : aeval u1 F1 = 0 := by
    apply (algebraMap E1 E).injective
    rw [map_zero, ← aeval_algebraMap_apply]
    exact aeval_eq_zero_of_mem_rootSet hu
  -- The normal closure of `Mu` inside `E1` is `⊤`, since `Gal(E1 / RatFunc K)` acts transitively
  -- on `F1.rootSet E1`.
  have hnc_top : IntermediateField.normalClosure (RatFunc K) Mu E1 = ⊤ := by
    rw [eq_top_iff]
    have hE1_gen : IntermediateField.adjoin (RatFunc K) (F1.rootSet E1) = ⊤ := by
      rw [eq_top_iff]
      rintro ⟨z, hz⟩ _
      have hsub : E1 ≤ (IntermediateField.adjoin (RatFunc K) (F1.rootSet E1)).map E1.val := by
        refine IntermediateField.adjoin_le_iff.mpr fun w hw ↦ ?_
        have hw1 : (⟨w, IntermediateField.subset_adjoin (RatFunc K) _ hw⟩ : E1) ∈ F1.rootSet E1 :=
          (mem_rootSet_of_ne (iteratedPreimagePoly_ne_zero h 1 ht)).mpr <| by
            apply (algebraMap E1 E).injective
            rw [map_zero, ← aeval_algebraMap_apply]
            exact aeval_eq_zero_of_mem_rootSet hw
        exact ⟨⟨w, IntermediateField.subset_adjoin (RatFunc K) _ hw⟩,
          IntermediateField.subset_adjoin (RatFunc K) _ hw1, rfl⟩
      obtain ⟨y, hy, hyz⟩ := hsub hz
      have hy_eq : y = ⟨z, hz⟩ := Subtype.ext hyz
      rwa [← hy_eq]
    rw [← hE1_gen, IntermediateField.adjoin_le_iff]
    intro v hv
    have : Fact ((F1.map (algebraMap (RatFunc K) E1)).Splits) := ⟨hsf.splits⟩
    have hu1_mem : u1 ∈ F1.rootSet E1 :=
      (mem_rootSet_of_ne (iteratedPreimagePoly_ne_zero h 1 ht)).mpr hu1_root
    obtain ⟨τ, hτ⟩ :=
      (Polynomial.Gal.galAction_isPretransitive F1 E1 hirr).exists_smul_eq ⟨u1, hu1_mem⟩ ⟨v, hv⟩
    obtain ⟨σ, rfl⟩ := Polynomial.Gal.restrict_surjective F1 E1 τ
    have hσu : σ u1 = v := by
      rw [← Polynomial.Gal.restrict_smul σ ⟨u1, hu1_mem⟩, hτ]
    rw [← hσu, IntermediateField.normalClosure_def'']
    exact le_iSup (fun σ' : E1 ≃ₐ[RatFunc K] E1 ↦ Mu.map σ'.toAlgHom) σ
      ⟨u1, IntermediateField.mem_adjoin_simple_self (RatFunc K) u1, rfl⟩
  -- Apply `isUnramified_normalClosure_iff` and the single-root theorem to `Mu`.
  have hMu_gen : (RatFunc K)⟮(⟨u1, IntermediateField.mem_adjoin_simple_self (RatFunc K) u1⟩ :
      Mu)⟯ = ⊤ := by
    rw [eq_top_iff]
    rintro ⟨z, hz⟩ _
    have hsub : Mu ≤ ((RatFunc K)⟮(⟨u1, IntermediateField.mem_adjoin_simple_self (RatFunc K) u1⟩ :
        Mu)⟯).map Mu.val :=
      IntermediateField.adjoin_simple_le_iff.mpr
        ⟨⟨u1, _⟩, IntermediateField.mem_adjoin_simple_self _ _, rfl⟩
    obtain ⟨y, hy, hyz⟩ := hsub hz
    have hy_eq : y = ⟨z, hz⟩ := Subtype.ext hyz
    rwa [← hy_eq]
  have hu_Mu : aeval (⟨u1, IntermediateField.mem_adjoin_simple_self (RatFunc K) u1⟩ : Mu) F1 = 0 :=
    by
      apply (algebraMap Mu E1).injective
      rw [map_zero, ← aeval_algebraMap_apply]
      exact hu1_root
  intro P hP
  rw [TauCeti.Place.mem_branchPlaces_iff] at hP
  have hP_Mu : P ∈ TauCeti.Place.branchPlaces K Mu := by
    rw [TauCeti.Place.mem_branchPlaces_iff]
    intro hunram
    apply hP
    rw [← TauCeti.Place.isUnramified_iff_of_algEquiv P
      (IntermediateField.topEquiv (F := RatFunc K) (E := E1)), ← hnc_top,
      TauCeti.Place.isUnramified_normalClosure_iff (TauCeti.IsFunctionField.ratFunc K)]
    exact hunram
  exact branchPlaces_of_adjoin_root_iteratedPreimagePoly_one_subset hd h hMu_gen hu_Mu hP_Mu

end BranchPlaces

end Polynomial
