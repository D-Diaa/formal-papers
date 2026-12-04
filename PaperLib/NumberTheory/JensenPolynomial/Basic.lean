module

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Polynomial.Reverse
public import Mathlib.Algebra.Polynomial.Splits
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.FieldTheory.Separable
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Topology.Defs.Filter

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Complex.Polynomial.GaussLucas
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Coeff

/-!
# Univariate Hyperbolic Polynomials and Jensen Polynomials

This module develops the foundational algebraic and analytic theory of univariate real-rooted
(*hyperbolic*) polynomials and Jensen polynomials attached to sequences:

1. **Univariate hyperbolicity (`Polynomial.IsHyperbolic`)**:
   A nonzero real polynomial $P \in \mathbb{R}[X]$ is *hyperbolic* if all of its complex zeros lie
   on the real line (`z.im = 0`), equivalently if $P \ne 0$ and `P.Splits` over $\mathbb{R}$.
   We prove closure under nonzero scalar multiplication, negation, affine variable substitution,
   differentiation (Rolle / Gauss--Lucas), polynomial reversal (`Polynomial.reflect`), and sign
   alternation across $d + 1$ ordered real sample points (`isHyperbolic_of_sign_alternation`),
   together with eventual hyperbolicity under coefficient convergence to a separable hyperbolic
   limit (`eventually_isHyperbolic_of_tendsto_coeff`).
2. **Jensen polynomials (`Polynomial.jensenPoly`, `Polynomial.renormalizedJensenPoly`)**:
   For any semiring-valued sequence $\alpha : \mathbb{N} \to R$, degree $d \in \mathbb{N}$, and
   shift $n \in \mathbb{N}$,
   $$J_\alpha^{d, n}(X) = \sum_{j=0}^d \binom{d}{j} \alpha(n + j) X^j.$$
   We establish its coefficient, evaluation, derivative
   ($\frac{d}{dX} J_\alpha^{d+1, n}(X) = (d+1) \, J_\alpha^{d, n+1}(X)$), and reflected derivative
   ($\frac{d}{dX} \mathrm{reflect}_{d+1}(J_\alpha^{d+1, n})(X) =
   (d+1) \, \mathrm{reflect}_d(J_\alpha^{d, n})(X)$) identities, downward degree descent of
   hyperbolicity at fixed shift $n$, and the centered affine renormalization
   $\widehat{J}_\alpha^{d, n}(X)$.

## Main declarations

- `Polynomial.IsHyperbolic`, `Polynomial.isHyperbolic_def`,
  `Polynomial.isHyperbolic_iff_ne_zero_and_splits`
- `Polynomial.IsHyperbolic.derivative`, `Polynomial.IsHyperbolic.comp_affine`,
  `Polynomial.IsHyperbolic.reflect`
- `Polynomial.isHyperbolic_of_sign_alternation`,
  `Polynomial.eventually_isHyperbolic_of_tendsto_coeff`
- `Polynomial.jensenPoly`, `Polynomial.jensenPoly_def`, `Polynomial.derivative_jensenPoly`,
  `Polynomial.derivative_reflect_jensenPoly`, `Polynomial.IsHyperbolic.jensenPoly_of_le`
- `Polynomial.renormalizedJensenPoly`, `Polynomial.renormalizedJensenPoly_def`
-/

@[expose] public section

open Filter Finset Topology
open scoped Polynomial

namespace Polynomial

/-! ### 1. Univariate Hyperbolic Polynomials over `ℝ` -/

/-- A real polynomial $P \in \mathbb{R}[X]$ is *hyperbolic* (real-rooted) if it is nonzero and
every complex root of $P$ has zero imaginary part. -/
def IsHyperbolic (P : ℝ[X]) : Prop :=
  P ≠ 0 ∧ ∀ z : ℂ, aeval z P = 0 → z.im = 0

/-- Definitional unfolding of `Polynomial.IsHyperbolic`. -/
theorem isHyperbolic_def (P : ℝ[X]) :
    P.IsHyperbolic ↔ P ≠ 0 ∧ ∀ z : ℂ, aeval z P = 0 → z.im = 0 :=
  Iff.rfl

/-- A hyperbolic polynomial is nonzero. -/
theorem IsHyperbolic.ne_zero {P : ℝ[X]} (hP : P.IsHyperbolic) : P ≠ 0 :=
  hP.1

/-- Every complex zero of a hyperbolic polynomial has vanishing imaginary part. -/
theorem IsHyperbolic.im_eq_zero {P : ℝ[X]} (hP : P.IsHyperbolic) {z : ℂ}
    (hz : aeval z P = 0) : z.im = 0 :=
  hP.2 z hz

/-- Zero is not a hyperbolic polynomial. -/
@[simp]
theorem not_isHyperbolic_zero : ¬ (0 : ℝ[X]).IsHyperbolic :=
  fun h ↦ h.1 rfl

/-- Nonzero constant polynomials are hyperbolic. -/
theorem isHyperbolic_C {c : ℝ} (hc : c ≠ 0) : (C c).IsHyperbolic := by
  refine ⟨C_ne_zero.mpr hc, fun z hz ↦ ?_⟩
  rw [aeval_C, Complex.coe_algebraMap, Complex.ofReal_eq_zero] at hz
  exact False.elim (hc hz)

/-- Constant polynomials are hyperbolic iff the constant is nonzero. -/
@[simp]
theorem isHyperbolic_C_iff {c : ℝ} : (C c).IsHyperbolic ↔ c ≠ 0 :=
  ⟨fun h hc ↦ h.1 (by rw [hc, map_zero]), isHyperbolic_C⟩

/-- Every real linear polynomial $a X + b$ with $a \ne 0$ is hyperbolic. -/
theorem isHyperbolic_C_mul_X_add_C {a b : ℝ} (ha : a ≠ 0) :
    (C a * X + C b).IsHyperbolic := by
  have hne : C a * X + C b ≠ 0 := by
    intro h0
    have hc1 := congr_arg (fun q : ℝ[X] ↦ q.coeff 1) h0
    simp [ha] at hc1
  refine ⟨hne, fun z hz ↦ ?_⟩
  simp only [map_add, map_mul, aeval_C, aeval_X, Complex.coe_algebraMap] at hz
  have haC : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha
  have hz_eq : z = ((-b / a : ℝ) : ℂ) := by
    apply mul_left_cancel₀ haC
    push_cast
    rw [mul_div_cancel₀ (-b : ℂ) haC]
    linear_combination hz
  rw [hz_eq, Complex.ofReal_im]

/-- Monic linear polynomials $X - r$ over $\mathbb{R}$ are hyperbolic. -/
theorem isHyperbolic_X_sub_C (r : ℝ) : (X - C r).IsHyperbolic := by
  simpa [sub_eq_add_neg] using isHyperbolic_C_mul_X_add_C (a := 1) (b := -r) one_ne_zero

/-- Monic linear polynomials $X + r$ over $\mathbb{R}$ are hyperbolic. -/
theorem isHyperbolic_X_add_C (r : ℝ) : (X + C r).IsHyperbolic := by
  simpa using isHyperbolic_C_mul_X_add_C (a := 1) (b := r) one_ne_zero

/-- `X ^ d` is hyperbolic for every `d : ℕ`. -/
theorem isHyperbolic_X_pow (d : ℕ) : ((X : ℝ[X]) ^ d).IsHyperbolic := by
  refine ⟨pow_ne_zero d X_ne_zero, fun z hz ↦ ?_⟩
  rw [map_pow, aeval_X, pow_eq_zero_iff'] at hz
  rw [hz.1, Complex.zero_im]

/-- Hyperbolicity is preserved under multiplication of two hyperbolic polynomials. -/
theorem IsHyperbolic.mul {P Q : ℝ[X]} (hP : P.IsHyperbolic) (hQ : Q.IsHyperbolic) :
    (P * Q).IsHyperbolic := by
  refine ⟨mul_ne_zero hP.1 hQ.1, fun z hz ↦ ?_⟩
  rw [map_mul, mul_eq_zero] at hz
  exact hz.elim (hP.2 z) (hQ.2 z)

/-- Hyperbolicity is preserved under nonzero real scalar multiplication. -/
theorem IsHyperbolic.smul {P : ℝ[X]} (hP : P.IsHyperbolic) {c : ℝ} (hc : c ≠ 0) :
    (c • P).IsHyperbolic := by
  rw [smul_eq_C_mul]
  exact (isHyperbolic_C hc).mul hP

/-- Negation preserves hyperbolicity. -/
theorem IsHyperbolic.neg {P : ℝ[X]} (hP : P.IsHyperbolic) : (-P).IsHyperbolic := by
  simpa using hP.smul (c := -1) (by norm_num)

/-- Negation equivalence for `IsHyperbolic`. -/
@[simp]
theorem isHyperbolic_neg_iff {P : ℝ[X]} : (-P).IsHyperbolic ↔ P.IsHyperbolic :=
  ⟨fun h ↦ by simpa using h.neg, IsHyperbolic.neg⟩

/-- Hyperbolicity is preserved under nonzero real affine substitution $X \mapsto a X + b$. -/
theorem IsHyperbolic.comp_affine {P : ℝ[X]} (hP : P.IsHyperbolic) {a b : ℝ} (ha : a ≠ 0) :
    (P.comp (C a * X + C b)).IsHyperbolic := by
  have hdeg : (C a * X + C b).natDegree = 1 := by
    compute_degree!
  have hne : P.comp (C a * X + C b) ≠ 0 := by
    rcases Nat.eq_zero_or_pos P.natDegree with hd0 | hdpos
    · rw [eq_C_of_natDegree_eq_zero hd0, C_comp]
      exact C_ne_zero.mpr fun hc0 ↦
        hP.1 (by rw [eq_C_of_natDegree_eq_zero hd0, hc0, map_zero])
    · intro h0
      have hnd := natDegree_comp (p := P) (q := C a * X + C b)
      rw [h0, natDegree_zero, hdeg, mul_one] at hnd
      omega
  refine ⟨hne, fun z hz ↦ ?_⟩
  rw [aeval_comp] at hz
  simp only [map_add, map_mul, aeval_C, aeval_X, Complex.coe_algebraMap] at hz
  have him := hP.2 ((a : ℂ) * z + (b : ℂ)) hz
  simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    add_zero] at him
  exact (mul_eq_zero.mp him).resolve_left ha

/-- Characterization of `IsHyperbolic` via `Polynomial.Splits` over `ℝ`: a real polynomial is
hyperbolic if and only if it is nonzero and splits into linear factors over `ℝ`. -/
theorem isHyperbolic_iff_ne_zero_and_splits {P : ℝ[X]} :
    P.IsHyperbolic ↔ P ≠ 0 ∧ P.Splits := by
  classical
  constructor
  · rintro ⟨hP0, hreal⟩
    refine ⟨hP0, ?_⟩
    have hsplitC : (P.map (algebraMap ℝ ℂ)).Splits := IsAlgClosed.splits _
    rw [splits_iff_card_roots]
    have hcardC : (P.map (algebraMap ℝ ℂ)).roots.card = P.natDegree := by
      simpa [natDegree_map] using splits_iff_card_roots.mp hsplitC
    have hsub : P.roots.map (algebraMap ℝ ℂ) = (P.map (algebraMap ℝ ℂ)).roots := by
      ext z
      by_cases hzim : z.im = 0
      · have hzR : algebraMap ℝ ℂ z.re = z := by
          rw [Complex.coe_algebraMap]
          exact Complex.ext rfl hzim.symm
        rw [← hzR, Multiset.count_map_eq_count' _ _ (algebraMap ℝ ℂ).injective,
          count_roots, count_roots,
          (eq_rootMultiplicity_map (algebraMap ℝ ℂ).injective z.re).symm]
      · have hnot : z ∉ (P.map (algebraMap ℝ ℂ)).roots := by
          rw [mem_roots (map_ne_zero hP0), IsRoot.def, eval_map, ← aeval_def]
          intro hz0
          exact hzim (hreal z hz0)
        rw [Multiset.count_eq_zero.mpr hnot, Multiset.count_eq_zero]
        intro hmem
        rw [Multiset.mem_map] at hmem
        obtain ⟨r, _, hrz⟩ := hmem
        apply hzim
        rw [← hrz, Complex.coe_algebraMap, Complex.ofReal_im]
    calc
      P.roots.card = (P.roots.map (algebraMap ℝ ℂ)).card := (Multiset.card_map _ _).symm
      _ = (P.map (algebraMap ℝ ℂ)).roots.card := by rw [hsub]
      _ = P.natDegree := hcardC
  · rintro ⟨hP0, hsplit⟩
    refine ⟨hP0, fun z hz ↦ ?_⟩
    have hprod_eq := hsplit.eq_prod_roots
    rw [hprod_eq] at hz
    simp only [map_mul, aeval_C, Complex.coe_algebraMap, map_multiset_prod, Multiset.map_map,
      Function.comp_def, map_sub, aeval_X] at hz
    rcases mul_eq_zero.mp hz with hlead | hmem
    · exfalso
      exact leadingCoeff_ne_zero.mpr hP0 (Complex.ofReal_eq_zero.mp hlead)
    · rw [Multiset.prod_eq_zero_iff, Multiset.mem_map] at hmem
      obtain ⟨r, _, hzr⟩ := hmem
      have hzeq : z = (r : ℂ) := sub_eq_zero.mp hzr
      rw [hzeq, Complex.ofReal_im]

/-- Rolle / Gauss--Lucas theorem for hyperbolic polynomials: if $P \in \mathbb{R}[X]$ is hyperbolic
of degree at least $1$, then its derivative $P'$ is also hyperbolic. -/
theorem IsHyperbolic.derivative {P : ℝ[X]} (hP : P.IsHyperbolic) (hd : 1 ≤ P.natDegree) :
    (Polynomial.derivative P).IsHyperbolic := by
  have hderiv_ne : Polynomial.derivative P ≠ 0 := by
    intro h0
    have hnd := Polynomial.derivative_eq_zero.mp h0
    omega
  refine ⟨hderiv_ne, fun z hz ↦ ?_⟩
  let PC : ℂ[X] := P.map (algebraMap ℝ ℂ)
  have hPC_deg : 0 < PC.degree := by
    rw [degree_map, degree_eq_natDegree hP.1]
    exact Nat.cast_pos.mpr (by omega)
  have hPC_deriv_ne : Polynomial.derivative PC ≠ 0 := by
    dsimp only [PC]
    rw [derivative_map]
    exact map_ne_zero hderiv_ne
  have hz_root : z ∈ (Polynomial.derivative PC).rootSet ℂ := by
    rw [mem_rootSet_of_ne hPC_deriv_ne]
    simpa [PC, derivative_map, aeval_def, eval_map] using hz
  have hz_hull := rootSet_derivative_subset_convexHull_rootSet hPC_deg hz_root
  have hreal_sub : PC.rootSet ℂ ⊆ {w : ℂ | w.im = 0} := by
    intro w hw
    rw [mem_rootSet_of_ne (map_ne_zero hP.1), aeval_def, eval₂_map] at hw
    exact hP.2 w hw
  have hconv : Convex ℝ {w : ℂ | w.im = 0} := by
    intro x hx y hy a b _ _ _
    change x.im = 0 at hx
    change y.im = 0 at hy
    change (a • x + b • y).im = 0
    simp [hx, hy]
  exact convexHull_min hreal_sub hconv hz_hull

/-- Reflection (`X ^ d * P(1 / X)`) preserves hyperbolicity when `P.natDegree = d` and
`P.coeff 0 ≠ 0`. -/
theorem IsHyperbolic.reflect {P : ℝ[X]} (hP : P.IsHyperbolic) {d : ℕ}
    (hd : P.natDegree = d) :
    (Polynomial.reflect d P).IsHyperbolic := by
  refine ⟨reflect_eq_zero_iff.not.mpr hP.1, fun z hz ↦ ?_⟩
  by_cases hz0 : z = 0
  · rw [hz0] at hz
    simp only [aeval_def, eval₂_at_zero, coeff_reflect, revAt_zero, ← hd, coeff_natDegree,
      Complex.coe_algebraMap, Complex.ofReal_eq_zero] at hz
    exact False.elim (leadingCoeff_ne_zero.mpr hP.1 hz)
  · let inst : Invertible z⁻¹ := invertibleOfNonzero (inv_ne_zero hz0)
    have hinv : aeval z⁻¹ P = 0 := by
      have h1 := eval₂_reflect_mul_pow (algebraMap ℝ ℂ) z⁻¹ d P hd.le
      have h1' : aeval z (Polynomial.reflect d P) * (z⁻¹) ^ d = aeval z⁻¹ P := by
        simpa [aeval_def, invOf_eq_inv] using h1
      rw [← h1', hz, zero_mul]
    have him_inv : z⁻¹.im = 0 := hP.2 z⁻¹ hinv
    simpa [Complex.inv_im, neg_eq_zero, div_eq_zero_iff, Complex.normSq_eq_zero, hz0] using him_inv

/-- Converse of `IsHyperbolic.reflect`: if `P.reflect d` is hyperbolic with `P.natDegree ≤ d` and
`P.coeff d ≠ 0`, then `P` is hyperbolic. -/
theorem isHyperbolic_of_reflect {P : ℝ[X]} {d : ℕ} (hd : P.natDegree ≤ d)
    (hcd : P.coeff d ≠ 0) (href : (Polynomial.reflect d P).IsHyperbolic) :
    P.IsHyperbolic := by
  have hP0 : P ≠ 0 := fun h0 ↦ by simp [h0] at hcd
  refine ⟨hP0, fun z hz ↦ ?_⟩
  by_cases hz0 : z = 0
  · subst hz0; exact Complex.zero_im
  · let inst : Invertible z := invertibleOfNonzero hz0
    have hmul := eval₂_reflect_mul_pow (algebraMap ℝ ℂ) z d P hd
    have href_zero : aeval z⁻¹ (Polynomial.reflect d P) = 0 := by
      have hprod0 : aeval z⁻¹ (Polynomial.reflect d P) * z ^ d = 0 := by
        calc
          aeval z⁻¹ (Polynomial.reflect d P) * z ^ d = aeval z P := by
            simpa [aeval_def, invOf_eq_inv] using hmul
          _ = 0 := hz
      exact (mul_eq_zero.mp hprod0).resolve_right (pow_ne_zero d hz0)
    have him := href.2 z⁻¹ href_zero
    simpa [Complex.inv_im, neg_eq_zero, div_eq_zero_iff, Complex.normSq_eq_zero, hz0] using him

/-! ### 2. Sign-Alternation Criterion and Perturbation Persistence -/

/-- **Intermediate-Value Sign-Alternation Criterion**: if $P \in \mathbb{R}[X]$ has degree at most
$d$ and strictly alternates in sign across $d + 1$ strictly increasing sample points
$x_0 < x_1 < \dots < x_d$, then $P$ is hyperbolic of exact degree $d$ and separable (all $d$ real
roots are distinct). -/
theorem isHyperbolic_and_separable_of_sign_alternation {P : ℝ[X]} {d : ℕ}
    (hd : P.natDegree ≤ d) {x : Fin (d + 1) → ℝ} (hx : StrictMono x)
    {s : ℝ} (hs : s ≠ 0)
    (hsign : ∀ k : Fin (d + 1), 0 < s * (-1 : ℝ) ^ (d - k.val) * P.eval (x k)) :
    P.IsHyperbolic ∧ P.natDegree = d ∧ P.Separable := by
  have hP0 : P ≠ 0 := by
    intro h0
    have h := hsign 0
    simp [h0] at h
  rcases Nat.eq_zero_or_pos d with rfl | hd_pos
  · have hnd0 : P.natDegree = 0 := Nat.eq_zero_of_le_zero hd
    rw [eq_C_of_natDegree_eq_zero hnd0] at hP0 ⊢
    have hc : P.coeff 0 ≠ 0 := C_ne_zero.mp hP0
    exact ⟨isHyperbolic_C hc, natDegree_C _, (separable_C _).mpr (isUnit_iff_ne_zero.mpr hc)⟩
  have hex_root : ∀ i : Fin d, ∃ r ∈ Set.Ioo (x i.castSucc) (x i.succ), P.eval r = 0 := by
    intro i
    have h1 := hsign i.castSucc
    have h2 := hsign i.succ
    have hexp : d - i.val = (d - (i.val + 1)) + 1 := by omega
    have hprod_neg : P.eval (x i.castSucc) * P.eval (x i.succ) < 0 := by
      have hm : 0 < (s * (-1 : ℝ) ^ (d - i.val) * P.eval (x i.castSucc)) *
          (s * (-1 : ℝ) ^ (d - (i.val + 1)) * P.eval (x i.succ)) := mul_pos h1 h2
      have hsq : 0 < s ^ 2 := sq_pos_of_ne_zero hs
      have hpow : (-1 : ℝ) ^ (d - i.val) * (-1 : ℝ) ^ (d - (i.val + 1)) = -1 := by
        rw [hexp, pow_succ]
        calc
          (-1 : ℝ) ^ (d - (i.val + 1)) * -1 * (-1 : ℝ) ^ (d - (i.val + 1))
            = ((-1 : ℝ) ^ 2) ^ (d - (i.val + 1)) * (-1) := by
                rw [← pow_mul, mul_comm 2, pow_mul]; ring
          _ = -1 := by norm_num
      have hid : (s * (-1 : ℝ) ^ (d - i.val) * P.eval (x i.castSucc)) *
          (s * (-1 : ℝ) ^ (d - (i.val + 1)) * P.eval (x i.succ)) =
          -(s ^ 2 * (P.eval (x i.castSucc) * P.eval (x i.succ))) := by
        calc
          (s * (-1 : ℝ) ^ (d - i.val) * P.eval (x i.castSucc)) *
              (s * (-1 : ℝ) ^ (d - (i.val + 1)) * P.eval (x i.succ))
            = s ^ 2 * ((-1 : ℝ) ^ (d - i.val) * (-1 : ℝ) ^ (d - (i.val + 1))) *
                (P.eval (x i.castSucc) * P.eval (x i.succ)) := by ring
          _ = -(s ^ 2 * (P.eval (x i.castSucc) * P.eval (x i.succ))) := by
                rw [hpow]; ring
      rw [hid] at hm
      nlinarith
    have hlt : x i.castSucc < x i.succ := hx Fin.castSucc_lt_succ
    rcases lt_trichotomy (P.eval (x i.castSucc)) 0 with hneg | hz0 | hpos
    · have hpos2 : 0 < P.eval (x i.succ) := by nlinarith
      have h0mem : (0 : ℝ) ∈ Set.Ioo (P.eval (x i.castSucc)) (P.eval (x i.succ)) := ⟨hneg, hpos2⟩
      obtain ⟨r, hrI, hr0⟩ := intermediate_value_Ioo hlt.le P.continuousOn h0mem
      exact ⟨r, hrI, hr0⟩
    · rw [hz0, zero_mul] at hprod_neg; exact False.elim (lt_irrefl 0 hprod_neg)
    · have hneg2 : P.eval (x i.succ) < 0 := by nlinarith
      have h0mem : (0 : ℝ) ∈ Set.Ioo (P.eval (x i.succ)) (P.eval (x i.castSucc)) := ⟨hneg2, hpos⟩
      obtain ⟨r, hrI, hr0⟩ := intermediate_value_Ioo' hlt.le P.continuousOn h0mem
      exact ⟨r, hrI, hr0⟩
  choose r hrI hr0 using hex_root
  have hr_strict : StrictMono r := by
    intro i j hij
    have hi_ub : r i < x i.succ := (hrI i).2
    have hj_lb : x j.castSucc < r j := (hrI j).1
    have hij_le : x i.succ ≤ x j.castSucc := by
      rcases eq_or_lt_of_le (Nat.succ_le_of_lt hij) with heq | hlt'
      · have hfeq : i.succ = j.castSucc := Fin.ext heq
        rw [hfeq]
      · exact (hx (Fin.mk_lt_mk.mpr hlt')).le
    linarith
  have hsub : Finset.image r Finset.univ ⊆ P.roots.toFinset := by
    intro y hy
    rw [Finset.mem_image] at hy
    obtain ⟨i, _, rfl⟩ := hy
    rw [Multiset.mem_toFinset, mem_roots hP0, IsRoot.def]
    exact hr0 i
  have hcard_im : (Finset.image r Finset.univ).card = d := by
    rw [Finset.card_image_of_injective _ hr_strict.injective, Finset.card_fin]
  have hcard_le : P.roots.toFinset.card ≤ P.roots.card := Multiset.toFinset_card_le _
  have hroots_le_deg : P.roots.card ≤ P.natDegree := card_roots' P
  have hdeg_eq : P.natDegree = d := by
    have h1 : d ≤ P.roots.toFinset.card := hcard_im ▸ Finset.card_le_card hsub
    omega
  have hroots_eq : P.roots.card = P.natDegree := by
    have h1 : d ≤ P.roots.toFinset.card := hcard_im ▸ Finset.card_le_card hsub
    omega
  have hnodup : P.roots.Nodup := by
    rw [← Multiset.toFinset_card_eq_card_iff_nodup]
    have h1 : d ≤ P.roots.toFinset.card := hcard_im ▸ Finset.card_le_card hsub
    omega
  have hsplits : P.Splits := splits_iff_card_roots.mpr hroots_eq
  have hhyp : P.IsHyperbolic := isHyperbolic_iff_ne_zero_and_splits.mpr ⟨hP0, hsplits⟩
  exact ⟨hhyp, hdeg_eq, (nodup_roots_iff_of_splits hP0 hsplits).mp hnodup⟩

/-- Convenience projection of `isHyperbolic_and_separable_of_sign_alternation`. -/
theorem isHyperbolic_of_sign_alternation {P : ℝ[X]} {d : ℕ}
    (hd : P.natDegree ≤ d) {x : Fin (d + 1) → ℝ} (hx : StrictMono x)
    {s : ℝ} (hs : s ≠ 0)
    (hsign : ∀ k : Fin (d + 1), 0 < s * (-1 : ℝ) ^ (d - k.val) * P.eval (x k)) :
    P.IsHyperbolic :=
  (isHyperbolic_and_separable_of_sign_alternation hd hx hs hsign).1

/-- Any separable hyperbolic polynomial $P \in \mathbb{R}[X]$ of degree $d$ admits $d + 1$ strictly
increasing real sample points along which $P$ strictly alternates in sign. -/
theorem exists_sign_alternation_of_isHyperbolic_separable {P : ℝ[X]} {d : ℕ}
    (hP : P.IsHyperbolic) (hd : P.natDegree = d) (hsep : P.Separable) :
    ∃ x : Fin (d + 1) → ℝ, StrictMono x ∧
      ∀ k : Fin (d + 1),
        0 < P.leadingCoeff * (-1 : ℝ) ^ (d - k.val) * P.eval (x k) := by
  have hsplits : P.Splits := (isHyperbolic_iff_ne_zero_and_splits.mp hP).2
  have hcard : P.roots.card = d := by rw [splits_iff_card_roots.mp hsplits, hd]
  have hnodup : P.roots.Nodup := nodup_roots hsep
  have htcard : P.roots.toFinset.card = d := by
    rw [Multiset.toFinset_card_of_nodup hnodup, hcard]
  rcases Nat.eq_zero_or_pos d with rfl | hd_pos
  · refine ⟨fun _ ↦ 0, fun a b hab ↦ by omega, fun k ↦ ?_⟩
    fin_cases k
    rw [eq_C_of_natDegree_eq_zero hd]
    simp only [leadingCoeff_C, Nat.sub_zero, pow_zero, mul_one, eval_C]
    exact mul_self_pos.mpr fun h0 ↦
      hP.1 (by rw [eq_C_of_natDegree_eq_zero hd, h0, map_zero])
  let r := P.roots.toFinset.orderEmbOfFin htcard
  let x : Fin (d + 1) → ℝ := fun k ↦
    if hk0 : k.val = 0 then r ⟨0, hd_pos⟩ - 1
    else if hkd : k.val = d then r ⟨d - 1, Nat.sub_lt hd_pos zero_lt_one⟩ + 1
    else (r ⟨k.val - 1, by omega⟩ + r ⟨k.val, by omega⟩) / 2
  have hx_lt_root : ∀ (k : Fin (d + 1)) (j : Fin d),
      (k.val ≤ j.val → x k < r j) ∧ (j.val < k.val → r j < x k) := by
    intro k j
    constructor
    · intro hkj
      simp only [x]
      split_ifs with hk0 hkd
      · have hle : r ⟨0, hd_pos⟩ ≤ r j := r.monotone (Fin.mk_le_mk.mpr (Nat.zero_le j.val))
        linarith
      · omega
      · have hlt1 : r ⟨k.val - 1, by omega⟩ < r ⟨k.val, by omega⟩ :=
          r.strictMono (Fin.mk_lt_mk.mpr (by omega))
        have hle2 : r ⟨k.val, by omega⟩ ≤ r j := r.monotone (Fin.mk_le_mk.mpr hkj)
        linarith
    · intro hjk
      simp only [x]
      split_ifs with hk0 hkd
      · omega
      · have hle : r j ≤ r ⟨d - 1, Nat.sub_lt hd_pos zero_lt_one⟩ :=
          r.monotone (Fin.mk_le_mk.mpr (by omega))
        linarith
      · have hle1 : r j ≤ r ⟨k.val - 1, by omega⟩ :=
          r.monotone (Fin.mk_le_mk.mpr (by omega))
        have hlt2 : r ⟨k.val - 1, by omega⟩ < r ⟨k.val, by omega⟩ :=
          r.strictMono (Fin.mk_lt_mk.mpr (by omega))
        linarith
  have hx_mono : StrictMono x := by
    intro a b hab
    have ha := (hx_lt_root a ⟨a.val, by omega⟩).1 le_rfl
    have hb := (hx_lt_root b ⟨a.val, by omega⟩).2 hab
    exact ha.trans hb
  refine ⟨x, hx_mono, fun k ↦ ?_⟩
  have hprod := hsplits.eval_eq_prod_roots (x k)
  have hms : P.roots = P.roots.toFinset.val := (Multiset.dedup_eq_self.mpr hnodup).symm
  have heval : P.eval (x k) = P.leadingCoeff * ∏ j : Fin d, (x k - r j) := by
    rw [hprod, hms]
    congr 1
    exact (Finset.prod_nbij r (fun i _ ↦ P.roots.toFinset.orderEmbOfFin_mem htcard i)
      (fun i _ j _ hij ↦ r.injective hij)
      (fun y hy ↦ by
        obtain ⟨i, hi⟩ := (Finset.range_orderEmbOfFin P.roots.toFinset htcard).symm.subset hy
        exact ⟨i, Finset.mem_univ i, hi⟩)
      (fun i _ ↦ rfl)).symm
  rw [heval]
  have hlead_pos : 0 < P.leadingCoeff ^ 2 := sq_pos_of_ne_zero (leadingCoeff_ne_zero.mpr hP.1)
  have hsplit_prod : (-1 : ℝ) ^ (d - k.val) * ∏ j : Fin d, (x k - r j) =
      ∏ j : Fin d, (if j.val < k.val then x k - r j else r j - x k) := by
    have hneg_card : (Finset.univ.filter fun j : Fin d ↦ ¬ j.val < k.val).card = d - k.val := by
      have hbij : (Finset.univ.filter fun j : Fin d ↦ ¬ j.val < k.val).card =
          (Finset.Ico k.val d).card := by
        refine Finset.card_nbij (fun j ↦ j.val) ?_ (fun i _ j _ hij ↦ Fin.ext hij) ?_
        · intro j hj
          have hnj : k.val ≤ j.val := not_lt.mp (Finset.mem_filter.mp hj).2
          exact Finset.mem_coe.mpr (Finset.mem_Ico.mpr ⟨hnj, j.isLt⟩)
        · intro m hm
          have hm' := Finset.mem_Ico.mp (Finset.mem_coe.mp hm)
          exact ⟨⟨m, hm'.2⟩,
            Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, not_lt.mpr hm'.1⟩),
            rfl⟩
      rw [hbij, Nat.card_Ico]
    rw [← hneg_card, ← Finset.prod_const, ← Finset.prod_filter_mul_prod_filter_not
      Finset.univ (fun j : Fin d ↦ j.val < k.val) (fun j : Fin d ↦ x k - r j),
      ← Finset.prod_filter_mul_prod_filter_not
      Finset.univ (fun j : Fin d ↦ j.val < k.val)
      (fun j : Fin d ↦ if j.val < k.val then x k - r j else r j - x k)]
    have hp1 : (∏ j ∈ Finset.univ.filter (fun j : Fin d ↦ j.val < k.val), (x k - r j)) =
        ∏ j ∈ Finset.univ.filter (fun j : Fin d ↦ j.val < k.val),
          (if j.val < k.val then x k - r j else r j - x k) :=
      Finset.prod_congr rfl fun j hj ↦ by
        simp [(Finset.mem_filter.mp hj).2]
    have hp2 : (-1 : ℝ) ^ (Finset.univ.filter fun j : Fin d ↦ ¬ j.val < k.val).card *
        (∏ j ∈ Finset.univ.filter (fun j : Fin d ↦ ¬ j.val < k.val), (x k - r j)) =
        ∏ j ∈ Finset.univ.filter (fun j : Fin d ↦ ¬ j.val < k.val),
          (if j.val < k.val then x k - r j else r j - x k) := by
      rw [← Finset.prod_const, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j hj ↦ ?_
      have hnj := (Finset.mem_filter.mp hj).2
      simp only [hnj, ↓reduceIte]
      ring
    calc
      (∏ _ ∈ Finset.univ.filter (fun j : Fin d ↦ ¬ j.val < k.val), (-1 : ℝ)) *
          ((∏ j ∈ Finset.univ.filter (fun j : Fin d ↦ j.val < k.val), (x k - r j)) *
            ∏ j ∈ Finset.univ.filter (fun j : Fin d ↦ ¬ j.val < k.val), (x k - r j))
        = (∏ j ∈ Finset.univ.filter (fun j : Fin d ↦ j.val < k.val), (x k - r j)) *
            ((-1 : ℝ) ^ (Finset.univ.filter (fun j : Fin d ↦ ¬ j.val < k.val)).card *
              ∏ j ∈ Finset.univ.filter (fun j : Fin d ↦ ¬ j.val < k.val), (x k - r j)) := by
            rw [Finset.prod_const]; ring
      _ = _ := by rw [hp1, hp2]
  have hpos_prod : 0 < ∏ j : Fin d, (if j.val < k.val then x k - r j else r j - x k) := by
    refine Finset.prod_pos fun j _ ↦ ?_
    split_ifs with hjk
    · linarith [(hx_lt_root k j).2 hjk]
    · linarith [(hx_lt_root k j).1 (not_lt.mp hjk)]
  calc
    0 < P.leadingCoeff ^ 2 *
          ∏ j : Fin d, (if j.val < k.val then x k - r j else r j - x k) :=
        mul_pos hlead_pos hpos_prod
    _ = P.leadingCoeff * (-1 : ℝ) ^ (d - k.val) *
          (P.leadingCoeff * ∏ j : Fin d, (x k - r j)) := by
        rw [← hsplit_prod]; ring

private lemma tendsto_sum_range_real {ι : Type*} {l : Filter ι} (m : ℕ)
    {f : ℕ → ι → ℝ} {g : ℕ → ℝ}
    (hf : ∀ i < m, Tendsto (f i) l (𝓝 (g i))) :
    Tendsto (fun n ↦ ∑ i ∈ Finset.range m, f i n) l (𝓝 (∑ i ∈ Finset.range m, g i)) := by
  induction m with
  | zero => simp [tendsto_const_nhds]
  | succ m ih =>
    simp only [Finset.sum_range_succ]
    exact (ih fun i hi ↦ hf i (Nat.lt_succ_of_lt hi)).add (hf m (Nat.lt_succ_self m))

/-- **Perturbation Persistence of Hyperbolicity**: if a family of real polynomials $F_n$ of degree
at most $d$ converges coefficientwise to a separable hyperbolic polynomial $P$ of degree $d$, then
$F_n$ is hyperbolic (and separable of degree $d$) eventually along the filter. -/
theorem eventually_isHyperbolic_of_tendsto_coeff {ι : Type*} {l : Filter ι}
    {F : ι → ℝ[X]} {P : ℝ[X]} {d : ℕ}
    (hP : P.IsHyperbolic) (hd : P.natDegree = d) (hsep : P.Separable)
    (hFdeg : ∀ᶠ n in l, (F n).natDegree ≤ d)
    (hcoeff : ∀ i ≤ d, Tendsto (fun n ↦ (F n).coeff i) l (𝓝 (P.coeff i))) :
    ∀ᶠ n in l, (F n).IsHyperbolic ∧ (F n).natDegree = d ∧ (F n).Separable := by
  obtain ⟨x, hx_mono, hx_sign⟩ := exists_sign_alternation_of_isHyperbolic_separable hP hd hsep
  have heval_tendsto : ∀ k : Fin (d + 1),
      Tendsto (fun n ↦ P.leadingCoeff * (-1 : ℝ) ^ (d - k.val) * (F n).eval (x k)) l
        (𝓝 (P.leadingCoeff * (-1 : ℝ) ^ (d - k.val) * P.eval (x k))) := by
    intro k
    refine Tendsto.const_mul _ ?_
    have hsumP : P.eval (x k) = ∑ i ∈ Finset.range (d + 1), P.coeff i * (x k) ^ i :=
      eval_eq_sum_range' (Nat.lt_succ_of_le hd.le) (x k)
    rw [hsumP]
    have hsumF : (fun n ↦ (F n).eval (x k)) =ᶠ[l]
        fun n ↦ ∑ i ∈ Finset.range (d + 1), (F n).coeff i * (x k) ^ i := by
      filter_upwards [hFdeg] with n hn
      exact eval_eq_sum_range' (Nat.lt_succ_of_le hn) (x k)
    refine Tendsto.congr' hsumF.symm ?_
    exact tendsto_sum_range_real (d + 1) fun i hi ↦
      (hcoeff i (Nat.lt_succ_iff.mp hi)).mul_const _
  have hall : ∀ᶠ n in l, ∀ k : Fin (d + 1),
      0 < P.leadingCoeff * (-1 : ℝ) ^ (d - k.val) * (F n).eval (x k) :=
    eventually_all.mpr fun k ↦ (heval_tendsto k).eventually (lt_mem_nhds (hx_sign k))
  filter_upwards [hFdeg, hall] with n hn hnsign
  exact isHyperbolic_and_separable_of_sign_alternation hn hx_mono
    (leadingCoeff_ne_zero.mpr hP.1) hnsign

/-! ### 3. Jensen Polynomials and Renormalized Jensen Polynomials -/

/-- **Jensen polynomial** of degree `d` and shift `n` attached to a sequence `α : ℕ → R`:
$$J_\alpha^{d, n}(X) := \sum_{j=0}^d \binom{d}{j} \alpha(n + j) X^j.$$ -/
noncomputable def jensenPoly {R : Type*} [Semiring R] (α : ℕ → R) (d n : ℕ) : R[X] :=
  ∑ j ∈ Finset.range (d + 1), monomial j ((d.choose j : R) * α (n + j))

/-- Definitional unfolding of `Polynomial.jensenPoly`. -/
theorem jensenPoly_def {R : Type*} [Semiring R] (α : ℕ → R) (d n : ℕ) :
    jensenPoly α d n =
      ∑ j ∈ Finset.range (d + 1), monomial j ((d.choose j : R) * α (n + j)) :=
  rfl

/-- Coefficient formula for `jensenPoly`. -/
@[simp]
theorem coeff_jensenPoly {R : Type*} [Semiring R] (α : ℕ → R) (d n j : ℕ) :
    (jensenPoly α d n).coeff j = if j ≤ d then (d.choose j : R) * α (n + j) else 0 := by
  rw [jensenPoly_def, finsetSum_coeff]
  simp only [coeff_monomial_apply]
  split_ifs with hjd
  · rw [Finset.sum_eq_single j]
    · simp
    · intro b _ hbj; exact ite_eq_right_iff.mpr fun h ↦ False.elim (hbj h)
    · intro hj; exact False.elim (hj (Finset.mem_range.mpr (Nat.lt_succ_of_le hjd)))
  · refine Finset.sum_eq_zero fun b hb ↦ ite_eq_right_iff.mpr fun hbj ↦ ?_
    have := Finset.mem_range.mp hb
    omega

/-- Evaluation of `jensenPoly` at `x : R`. -/
theorem eval_jensenPoly {R : Type*} [CommSemiring R] (α : ℕ → R) (d n : ℕ) (x : R) :
    (jensenPoly α d n).eval x =
      ∑ j ∈ Finset.range (d + 1), (d.choose j : R) * α (n + j) * x ^ j := by
  rw [jensenPoly_def, eval_finsetSum]
  exact Finset.sum_congr rfl fun j _ ↦ by simp [eval_monomial]

/-- Algebra evaluation of `jensenPoly`. -/
theorem aeval_jensenPoly {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A]
    (α : ℕ → R) (d n : ℕ) (x : A) :
    aeval x (jensenPoly α d n) =
      ∑ j ∈ Finset.range (d + 1),
        algebraMap R A ((d.choose j : R) * α (n + j)) * x ^ j := by
  rw [jensenPoly_def, map_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by simp [aeval_monomial]

@[simp]
theorem jensenPoly_zero_left {R : Type*} [Semiring R] (α : ℕ → R) (n : ℕ) :
    jensenPoly α 0 n = C (α n) := by
  ext j
  rcases j with _ | j <;> simp [coeff_C]

theorem jensenPoly_one_left {R : Type*} [Semiring R] (α : ℕ → R) (n : ℕ) :
    jensenPoly α 1 n = C (α n) + C (α (n + 1)) * X := by
  ext j
  rcases j with _ | _ | j <;> simp [coeff_C, coeff_X]

theorem natDegree_jensenPoly_le {R : Type*} [Semiring R] (α : ℕ → R) (d n : ℕ) :
    (jensenPoly α d n).natDegree ≤ d := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro m hm
  simp [not_le.mpr hm]

theorem natDegree_jensenPoly_eq {R : Type*} [Semiring R] {α : ℕ → R} {d n : ℕ}
    (h : α (n + d) ≠ 0) :
    (jensenPoly α d n).natDegree = d := by
  refine le_antisymm (natDegree_jensenPoly_le α d n) (le_natDegree_of_ne_zero ?_)
  simpa using h

theorem leadingCoeff_jensenPoly_of_ne_zero {R : Type*} [Semiring R] {α : ℕ → R} {d n : ℕ}
    (h : α (n + d) ≠ 0) :
    (jensenPoly α d n).leadingCoeff = α (n + d) := by
  rw [leadingCoeff, natDegree_jensenPoly_eq h]
  simp

theorem jensenPoly_smul {R : Type*} [CommSemiring R] (c : R) (α : ℕ → R) (d n : ℕ) :
    jensenPoly (fun m ↦ c * α m) d n = c • jensenPoly α d n := by
  ext j
  simp only [coeff_jensenPoly, AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul]
  split_ifs <;> ring

theorem jensenPoly_neg {R : Type*} [CommRing R] (α : ℕ → R) (d n : ℕ) :
    jensenPoly (fun m ↦ -α m) d n = -jensenPoly α d n := by
  ext j
  simp only [coeff_jensenPoly, coeff_neg]
  split_ifs <;> ring

/-- **Derivative Shift Identity**:
$\frac{d}{dX} J_\alpha^{d + 1, n}(X) = (d + 1)\, J_\alpha^{d, n + 1}(X)$. -/
theorem derivative_jensenPoly {R : Type*} [CommSemiring R] (α : ℕ → R) (d n : ℕ) :
    Polynomial.derivative (jensenPoly α (d + 1) n) =
      C ((d + 1 : ℕ) : R) * jensenPoly α d (n + 1) := by
  ext j
  simp only [coeff_derivative, coeff_jensenPoly, coeff_C_mul]
  split_ifs with h1 h2 h2
  · have hbinom : (j + 1) * (d + 1).choose (j + 1) = (d + 1) * d.choose j := by
      rw [mul_comm (j + 1), ← Nat.add_one_mul_choose_eq]
    have hcast := congrArg (Nat.cast (R := R)) hbinom
    push_cast at hcast
    rw [show n + (j + 1) = n + 1 + j by omega]
    calc
      (((d + 1).choose (j + 1) : ℕ) : R) * α (n + 1 + j) * ((j : R) + 1)
        = (((j : R) + 1) * (((d + 1).choose (j + 1) : ℕ) : R)) * α (n + 1 + j) := by ring
      _ = (((d : R) + 1) * ((d.choose j : ℕ) : R)) * α (n + 1 + j) := by rw [hcast]
      _ = ((d + 1 : ℕ) : R) * (((d.choose j : ℕ) : R) * α (n + 1 + j)) := by push_cast; ring
  · omega
  · omega
  · ring

/-- **Reflected Derivative Identity**:
$\frac{d}{dX} \mathrm{reflect}_{d+1}(J_\alpha^{d + 1, n})(X) =
(d + 1)\,\mathrm{reflect}_d(J_\alpha^{d, n})(X)$ (at the *same* shift $n$). -/
theorem derivative_reflect_jensenPoly {R : Type*} [CommSemiring R] (α : ℕ → R) (d n : ℕ) :
    Polynomial.derivative (Polynomial.reflect (d + 1) (jensenPoly α (d + 1) n)) =
      C ((d + 1 : ℕ) : R) * Polynomial.reflect d (jensenPoly α d n) := by
  ext k
  simp only [coeff_derivative, coeff_reflect, coeff_jensenPoly, coeff_C_mul]
  by_cases hk : k ≤ d
  · have hk1 : k + 1 ≤ d + 1 := by omega
    rw [revAt_le hk1, revAt_le hk]
    have hsub1 : d + 1 - (k + 1) = d - k := by omega
    rw [hsub1]
    have hle1 : d - k ≤ d + 1 := by omega
    have hle2 : d - k ≤ d := by omega
    simp only [hle1, hle2, ↓reduceIte]
    have hbinom : (k + 1) * (d + 1).choose (d - k) = (d + 1) * d.choose (d - k) := by
      have hc1 : (d + 1).choose (d - k) = (d + 1).choose (k + 1) := by
        rw [← Nat.choose_symm (by omega : d - k ≤ d + 1)]
        congr 1; omega
      have hc2 : d.choose (d - k) = d.choose k := by
        rw [← Nat.choose_symm hk]
      rw [hc1, hc2, mul_comm (k + 1), ← Nat.add_one_mul_choose_eq]
    have hcast := congrArg (Nat.cast (R := R)) hbinom
    push_cast at hcast
    calc
      (((d + 1).choose (d - k) : ℕ) : R) * α (n + (d - k)) * ((k : R) + 1)
        = (((k : R) + 1) * (((d + 1).choose (d - k) : ℕ) : R)) * α (n + (d - k)) := by ring
      _ = (((d : R) + 1) * ((d.choose (d - k) : ℕ) : R)) * α (n + (d - k)) := by rw [hcast]
      _ = ((d + 1 : ℕ) : R) * (((d.choose (d - k) : ℕ) : R) * α (n + (d - k))) := by
            push_cast; ring
  · have hk_gt : d < k := not_le.mp hk
    have hk1_gt : d + 1 < k + 1 := by omega
    rw [revAt_eq_self_of_lt hk1_gt, revAt_eq_self_of_lt hk_gt]
    simp [not_le.mpr hk1_gt, not_le.mpr hk_gt]

/-- For any non-vanishing real sequence $\alpha$, degree-1 Jensen polynomials are hyperbolic for
every shift $n$. -/
theorem isHyperbolic_jensenPoly_one {α : ℕ → ℝ} {n : ℕ} (h : α (n + 1) ≠ 0) :
    (jensenPoly α 1 n).IsHyperbolic := by
  rw [jensenPoly_one_left, add_comm]
  exact isHyperbolic_C_mul_X_add_C h

/-- **Downward Degree Descent at Fixed Shift**: if $\alpha(m) \ne 0$ for all $m$ and
$J_\alpha^{D, n}(X)$ is hyperbolic, then $J_\alpha^{d, n}(X)$ is hyperbolic for every $d \le D$ at
the *same* shift $n$. -/
theorem IsHyperbolic.jensenPoly_of_le {α : ℕ → ℝ} {n : ℕ}
    (hα : ∀ m, α m ≠ 0) {d D : ℕ} (hdD : d ≤ D)
    (hD : (jensenPoly α D n).IsHyperbolic) :
    (jensenPoly α d n).IsHyperbolic := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hdD
  induction k with
  | zero => simpa using hD
  | succ k ih =>
    have hstep : (jensenPoly α (d + k) n).IsHyperbolic := by
      have hd_eq : (jensenPoly α (d + (k + 1)) n).natDegree = d + (k + 1) :=
        natDegree_jensenPoly_eq (hα _)
      have hc0 : (jensenPoly α (d + (k + 1)) n).coeff 0 ≠ 0 := by
        simpa using hα n
      have href := hD.reflect hd_eq
      have href_deg :
          1 ≤ (Polynomial.reflect (d + (k + 1)) (jensenPoly α (d + (k + 1)) n)).natDegree := by
        have hlead : (Polynomial.reflect (d + (k + 1)) (jensenPoly α (d + (k + 1)) n)).coeff
            (d + (k + 1)) ≠ 0 := by
          rw [coeff_reflect, revAt_le le_rfl, Nat.sub_self]
          exact hc0
        have := le_natDegree_of_ne_zero hlead
        omega
      have hderiv := href.derivative href_deg
      rw [show d + (k + 1) = (d + k) + 1 by omega, derivative_reflect_jensenPoly] at hderiv
      have href_dk : (Polynomial.reflect (d + k) (jensenPoly α (d + k) n)).IsHyperbolic := by
        have hscale := hderiv.smul (c := (((d + k + 1 : ℕ) : ℝ))⁻¹)
          (inv_ne_zero (Nat.cast_ne_zero.mpr (by omega)))
        rwa [smul_eq_C_mul, ← mul_assoc, ← C_mul,
          inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (by omega)), C_1, one_mul] at hscale
      exact isHyperbolic_of_reflect (natDegree_jensenPoly_le α (d + k) n)
        (by simpa using hα (n + (d + k))) href_dk
    exact ih (Nat.le_add_right d k) hstep

/-- **Renormalized Jensen Polynomial**:
$$\widehat{J}_\alpha^{d, n}(X) := \frac{\delta(n)^{-d}}{\alpha(n)}\,
  J_\alpha^{d, n}\!\left(\frac{\delta(n)\,X - 1}{E(n)}\right).$$ -/
noncomputable def renormalizedJensenPoly (α E δ : ℕ → ℝ) (d n : ℕ) : ℝ[X] :=
  C ((δ n) ^ (- (d : ℤ)) / α n) *
    (jensenPoly α d n).comp (C (δ n / E n) * X - C (1 / E n))

/-- Definitional unfolding of `Polynomial.renormalizedJensenPoly`. -/
theorem renormalizedJensenPoly_def (α E δ : ℕ → ℝ) (d n : ℕ) :
    renormalizedJensenPoly α E δ d n =
      C ((δ n) ^ (- (d : ℤ)) / α n) *
        (jensenPoly α d n).comp (C (δ n / E n) * X - C (1 / E n)) :=
  rfl

/-- Pointwise real evaluation of `renormalizedJensenPoly`. -/
theorem eval_renormalizedJensenPoly (α E δ : ℕ → ℝ) (d n : ℕ) (x : ℝ) :
    (renormalizedJensenPoly α E δ d n).eval x =
      ((δ n) ^ (- (d : ℤ)) / α n) *
        (jensenPoly α d n).eval ((δ n * x - 1) / E n) := by
  rw [renormalizedJensenPoly_def, eval_mul, eval_C, eval_comp]
  simp only [eval_sub, eval_mul, eval_C, eval_X]
  congr 2
  ring

/-- Degree bound for `renormalizedJensenPoly`. -/
theorem natDegree_renormalizedJensenPoly_le (α E δ : ℕ → ℝ) (d n : ℕ) :
    (renormalizedJensenPoly α E δ d n).natDegree ≤ d := by
  rw [renormalizedJensenPoly_def]
  refine natDegree_mul_le.trans ?_
  calc
    (C ((δ n) ^ (- (d : ℤ)) / α n)).natDegree +
        ((jensenPoly α d n).comp (C (δ n / E n) * X - C (1 / E n))).natDegree
      ≤ 0 + (jensenPoly α d n).natDegree * (C (δ n / E n) * X - C (1 / E n)).natDegree := by
        gcongr
        · exact (natDegree_C _).le
        · exact natDegree_comp_le
    _ ≤ 0 + d * 1 := by
        gcongr
        · exact natDegree_jensenPoly_le α d n
        · rw [sub_eq_add_neg]
          refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
          · exact natDegree_mul_le.trans (by simp)
          · simp
    _ = d := by omega

/-- Hyperbolicity equivalence between `renormalizedJensenPoly` and `jensenPoly` whenever
`α n ≠ 0`, `E n ≠ 0`, and `δ n ≠ 0`. -/
theorem isHyperbolic_renormalizedJensenPoly_iff {α E δ : ℕ → ℝ} {d n : ℕ}
    (hα : α n ≠ 0) (hE : E n ≠ 0) (hδ : δ n ≠ 0) :
    (renormalizedJensenPoly α E δ d n).IsHyperbolic ↔ (jensenPoly α d n).IsHyperbolic := by
  have hc_ne : (δ n) ^ (- (d : ℤ)) / α n ≠ 0 :=
    div_ne_zero (zpow_ne_zero _ hδ) hα
  have ha_ne : δ n / E n ≠ 0 := div_ne_zero hδ hE
  constructor
  · intro hren
    have hcomp : ((jensenPoly α d n).comp (C (δ n / E n) * X + C (-(1 / E n)))).IsHyperbolic := by
      have h1 := hren.smul (inv_ne_zero hc_ne)
      rwa [renormalizedJensenPoly_def, smul_eq_C_mul, ← mul_assoc, ← C_mul,
        inv_mul_cancel₀ hc_ne, C_1, one_mul, sub_eq_add_neg, ← C_neg] at h1
    have hinv := hcomp.comp_affine (a := E n / δ n) (b := 1 / δ n) (div_ne_zero hE hδ)
    have hid : ((jensenPoly α d n).comp (C (δ n / E n) * X + C (-(1 / E n)))).comp
        (C (E n / δ n) * X + C (1 / δ n)) = jensenPoly α d n := by
      rw [comp_assoc]
      have hlin : (C (δ n / E n) * X + C (-(1 / E n))).comp
          (C (E n / δ n) * X + C (1 / δ n)) = X := by
        ext k
        simp only [mul_comp, add_comp, C_comp, X_comp]
        rcases k with _ | _ | k
        · simp only [coeff_add, coeff_C_mul, coeff_X_zero, mul_zero, coeff_C_zero]
          field_simp [hE, hδ]
          ring
        · simp only [coeff_add, coeff_C_mul, coeff_C_succ, add_zero]
          have hX1 : (X : ℝ[X]).coeff 1 = 1 := coeff_X_one
          rw [hX1]
          field_simp [hE, hδ]
        · simp [coeff_X]
      rw [hlin, comp_X]
    rwa [hid] at hinv
  · intro hj
    have hcomp := hj.comp_affine (a := δ n / E n) (b := -(1 / E n)) ha_ne
    have hsm := hcomp.smul hc_ne
    rwa [smul_eq_C_mul, C_neg, ← sub_eq_add_neg, ← renormalizedJensenPoly_def] at hsm

end Polynomial
