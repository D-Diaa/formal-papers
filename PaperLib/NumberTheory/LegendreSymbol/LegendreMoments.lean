module

public import PaperLib.Meta.Megatheorem
public import PaperLib.NumberTheory.LegendreSymbol.CubicCharacterSum
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.Enumerative.Catalan.Basic
public import TauCeti.AlgebraicGeometry.EllipticCurve.FreyCurve.Basic
public import TauCeti.AlgebraicGeometry.EllipticCurve.PointCount

import Mathlib.NumberTheory.LSeries.PrimesInAP
import TauCeti.AlgebraicGeometry.EllipticCurve.HasseBound
import TauCeti.NumberTheory.LegendreSymbol.QuadraticChar.Basic

/-!
# Power Moments of Legendre Elliptic Frobenius Traces

This module develops the Legendre elliptic Frobenius trace $a_p(t)$ over prime fields
$\mathbb{F}_p = \mathbb{Z}/p\mathbb{Z}$, its identification with TauCeti's Weierstrass Frobenius
trace on the Legendre curve $y^2 = x(x - 1)(x - t)$, the Hasse bound $|a_p(t)| \le 2\sqrt{p}$,
exact base-case moment formulas under standard Lean axioms (for $m = 1$, odd $m$ at
$p \equiv 3 \pmod{4}$, and $m = 2$), sharpness and nontriviality witnesses under standard Lean
axioms, and the canonical Birch / Katz / Ono–Saad–Saikia higher-moment `megatheorem` together with
its `@[megatheorem_corollary]` limit theorems.

## Main definitions

- `FiniteField.legendreTrace`: the Legendre elliptic Frobenius trace
  $a_p(t) := -\sum_{x \in \mathbb{Z}/p\mathbb{Z}} \chi_{\mathbb{F}_p}(x(x - 1)(x - t))$.

## Main results

- `FiniteField.legendreTrace_def`: definitional expansion of `FiniteField.legendreTrace`.
- `FiniteField.legendreTrace_eq_frobeniusTrace`: exact equality
  $a_p(t) = (\mathrm{freyCurve}\;1\;(-t)).\mathrm{frobeniusTrace}$ for every prime $p$ and all
  $t \in \mathbb{Z}/p\mathbb{Z}$ (including $p = 2$ and singular parameters $t \in \{0, 1\}$).
- `FiniteField.abs_legendreTrace_le_two_mul_sqrt`: unconditional Hasse bound
  $|a_p(t)| \le 2\sqrt{p}$ via `WeierstrassCurve.frobeniusTrace_sq_le_four_mul_card`.
- `FiniteField.legendreTrace_zero`, `FiniteField.legendreTrace_one`,
  `FiniteField.legendreTrace_one_sub`, `FiniteField.legendreTrace_eq_neg_legendreCubicCharSum`,
  `FiniteField.legendreTrace_eq_neg_quadraticChar_mul_legendreCubicCharSum`: degenerate evaluations,
  $t \mapsto 1 - t$ symmetry, and exact links to `FiniteField.legendreCubicCharSum`.
- `FiniteField.sum_legendreTrace_univ`, `FiniteField.sum_legendreTrace_erase_zero_one`,
  `FiniteField.sum_legendreTrace_pow_odd_of_mod_four_eq_three`,
  `FiniteField.sum_legendreTrace_sq_univ`, `FiniteField.sum_legendreTrace_sq`: unconditional
  moment identities under standard Lean axioms ($m = 1$, odd $m$ when $p \equiv 3 \pmod{4}$, and
  $m = 2$).
- `FiniteField.sum_legendreTrace_sq_zmod_two_ne`, `FiniteField.sum_legendreTrace_sq_ne_sq`,
  `FiniteField.not_sum_legendreTrace_sq_isLittleO`,
  `FiniteField.sum_legendreTrace_zmod_five_witness`,
  `FiniteField.sum_legendreTrace_pow_three_zmod_seven`: sharpness and concrete nontriviality
  witnesses under standard Lean axioms ($p = 2$ failure, non-vanishing subleading terms, necessity
  of subtracting the Catalan leading term, and explicit evaluations on `ZMod 5` and `ZMod 7`).
- `FiniteField.filter_primes_gt_three_neBot`,
  `FiniteField.filter_primes_mod_three_eq_one_neBot`,
  `FiniteField.filter_primes_mod_three_eq_two_neBot`: `Filter.NeBot` witnesses under standard Lean
  axioms ensuring non-vacuity of the asymptotic prime filters.
- `FiniteField.legendreTrace_moment_isLittleO`: canonical `megatheorem` for the higher power
  moments of $a_p(t)$ over $t \notin \{0, 1\}$.
- `FiniteField.legendreTrace_moment_isLittleO_odd`,
  `FiniteField.legendreTrace_moment_isLittleO_even`,
  `FiniteField.tendsto_sum_legendreTrace_pow_div_atTop`,
  `FiniteField.tendsto_sum_legendreTrace_pow_div_atTop_mod_three_eq_one`,
  `FiniteField.tendsto_sum_legendreTrace_pow_div_atTop_mod_three_eq_two`,
  `FiniteField.tendsto_sum_legendreTrace_univ_pow_div_atTop`,
  `FiniteField.tendsto_sum_legendreTrace_univ_pow_div_atTop_mod_three_eq_one`,
  `FiniteField.tendsto_sum_legendreTrace_univ_pow_div_atTop_mod_three_eq_two`:
  `@[megatheorem_corollary]` asymptotic ratio limits over $t \notin \{0, 1\}$ and all
  $t \in \mathbb{Z}/p\mathbb{Z}$, including residue-class restrictions $p \equiv 1, 2 \pmod{3}$.

## References

- B. J. Birch, *How the Number of Points of an Elliptic Curve Over a Fixed Prime Field Varies*,
  *J. London Math. Soc.* **43** (1968), 57–60, DOI `10.1112/jlms/s1-43.1.57`.
- N. M. Katz, *Exponential Sums and Differential Equations*, Annals of Mathematics Studies
  **124**, Princeton University Press, 1990, DOI `10.1515/9781400882434`.
- K. Ono, H. Saad, and N. Saikia, *Distribution of values of Gaussian hypergeometric functions*,
  *Pure Appl. Math. Q.* **19** (2023), no. 1, DOI `10.4310/pamq.2023.v19.n1.a14`.
- K. Ireland and M. Rosen, *A Classical Introduction to Modern Number Theory*, 2nd ed., Graduate
  Texts in Mathematics **84**, Springer, 1990, DOI `10.1007/978-1-4757-2103-4`.
- R. Lidl and H. Niederreiter, *Finite Fields*, 2nd ed., Encyclopedia of Mathematics and Its
  Applications **20**, Cambridge University Press, 1996, DOI `10.1017/cbo9780511525926`.
-/

public section

namespace FiniteField

/-! ### 1. Legendre Frobenius Trace and Hasse Bound -/

section LegendreTraceAPI

/-- For a prime $p$ and parameter $t \in \mathbb{Z}/p\mathbb{Z}$, the Legendre elliptic Frobenius
trace is $a_p(t) := -\sum_{x \in \mathbb{Z}/p\mathbb{Z}} \chi_{\mathbb{F}_p}(x(x - 1)(x - t))$. -/
def legendreTrace (p : ℕ) [Fact p.Prime] (t : ZMod p) : ℤ :=
  -∑ x : ZMod p, quadraticChar (ZMod p) (x * (x - 1) * (x - t))

/-- Definitional expansion of `FiniteField.legendreTrace`. -/
theorem legendreTrace_def {p : ℕ} [Fact p.Prime] (t : ZMod p) :
    legendreTrace p t = -∑ x : ZMod p, quadraticChar (ZMod p) (x * (x - 1) * (x - t)) := by
  rw [legendreTrace]

private lemma freyCurve_one_neg_equation_iff {R : Type*} [CommRing R] (t x y : R) :
    (TauCeti.freyCurve 1 (-t)).toAffine.Equation x y ↔ y ^ 2 = x * (x - 1) * (x - t) := by
  rw [WeierstrassCurve.Affine.equation_iff, TauCeti.freyCurve_a₁, TauCeti.freyCurve_a₂,
    TauCeti.freyCurve_a₃, TauCeti.freyCurve_a₄, TauCeti.freyCurve_a₆]
  constructor <;> intro h <;> linear_combination h

private lemma ringChar_zmod_ne_two {p : ℕ} (hp2 : p ≠ 2) : ringChar (ZMod p) ≠ 2 := by
  rwa [ZMod.ringChar_zmod_n]

/-- Identification of `FiniteField.legendreTrace` with TauCeti's Weierstrass Frobenius trace on the
Legendre curve $y^2 = x(x - 1)(x - t)$, valid for every prime $p$ (including $p = 2$) and every
parameter $t \in \mathbb{Z}/p\mathbb{Z}$ (including the singular values $0$ and $1$). -/
theorem legendreTrace_eq_frobeniusTrace {p : ℕ} [Fact p.Prime] (t : ZMod p) :
    legendreTrace p t = (TauCeti.freyCurve 1 (-t)).frobeniusTrace := by
  rw [WeierstrassCurve.frobeniusTrace_def, WeierstrassCurve.pointCount_def,
    Nat.card_eq_fintype_card, ZMod.card]
  push_cast
  have hsub : (p : ℤ) + 1 - ((Nat.card {q : ZMod p × ZMod p //
      (TauCeti.freyCurve 1 (-t)).toAffine.Equation q.1 q.2} : ℤ) + 1) =
      (p : ℤ) - Nat.card {q : ZMod p × ZMod p //
        (TauCeti.freyCurve 1 (-t)).toAffine.Equation q.1 q.2} := by ring
  rw [hsub]
  by_cases hp2 : p = 2
  · subst hp2
    have hzero : ∀ x : ZMod 2, x * (x - 1) * (x - t) = 0 := fun x ↦ by
      fin_cases x <;> fin_cases t <;> rfl
    have heqv : {q : ZMod 2 × ZMod 2 // (TauCeti.freyCurve 1 (-t)).toAffine.Equation q.1 q.2} ≃
        ZMod 2 :=
      { toFun := fun q ↦ q.1.1
        invFun := fun x ↦ ⟨(x, 0), (freyCurve_one_neg_equation_iff t x 0).mpr (by
          rw [hzero x, zero_pow two_ne_zero])⟩
        left_inv := fun ⟨⟨x, y⟩, hq⟩ ↦ by
          have hy : y ^ 2 = 0 := by
            rw [(freyCurve_one_neg_equation_iff t x y).mp hq, hzero x]
          have hy0 : y = 0 := sq_eq_zero_iff.mp hy
          subst hy0; rfl
        right_inv := fun _ ↦ rfl }
    rw [Nat.card_congr heqv, Nat.card_eq_fintype_card, ZMod.card, legendreTrace_def]
    simp only [hzero, quadraticChar_zero, Finset.sum_const_zero, neg_zero, sub_self]
  · have hchar : ringChar (ZMod p) ≠ 2 := ringChar_zmod_ne_two hp2
    let eqv : {q : ZMod p × ZMod p // (TauCeti.freyCurve 1 (-t)).toAffine.Equation q.1 q.2} ≃
        Σ x : ZMod p, {y : ZMod p // y ^ 2 = x * (x - 1) * (x - t)} :=
      { toFun := fun q ↦ ⟨q.1.1, ⟨q.1.2, (freyCurve_one_neg_equation_iff t q.1.1 q.1.2).mp q.2⟩⟩
        invFun := fun s ↦ ⟨(s.1, s.2.1),
          (freyCurve_one_neg_equation_iff t s.1 s.2.1).mpr s.2.2⟩
        left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
        right_inv := fun ⟨_, ⟨_, _⟩⟩ ↦ rfl }
    have hcard :
        (Nat.card {q : ZMod p × ZMod p // (TauCeti.freyCurve 1 (-t)).toAffine.Equation q.1 q.2} :
          ℤ) =
          (p : ℤ) + ∑ x : ZMod p, quadraticChar (ZMod p) (x * (x - 1) * (x - t)) := by
      rw [Nat.card_congr eqv, Nat.card_eq_fintype_card, Fintype.card_sigma]
      push_cast
      have hfib : ∀ x : ZMod p,
          (Fintype.card {y : ZMod p // y ^ 2 = x * (x - 1) * (x - t)} : ℤ) =
            quadraticChar (ZMod p) (x * (x - 1) * (x - t)) + 1 := fun x ↦ by
        let eqvFib :
            {y : ZMod p // y ^ 2 = x * (x - 1) * (x - t)} ≃
              ↑{y : ZMod p | y ^ 2 = x * (x - 1) * (x - t)} :=
          { toFun := fun y ↦ ⟨y.1, y.2⟩
            invFun := fun y ↦ ⟨y.1, y.2⟩
            left_inv := fun _ ↦ rfl
            right_inv := fun _ ↦ rfl }
        rw [Fintype.card_congr eqvFib, ← Set.toFinset_card]
        exact quadraticChar_card_sqrts hchar (x * (x - 1) * (x - t))
      simp_rw [hfib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, ZMod.card,
        nsmul_eq_mul, mul_one]
      ring
    rw [hcard, legendreTrace_def]
    ring

/-- **Hasse bound for `FiniteField.legendreTrace`**: for every prime $p$ and every
$t \in \mathbb{Z}/p\mathbb{Z}$, $|a_p(t)| \le 2\sqrt{p}$. -/
theorem abs_legendreTrace_le_two_mul_sqrt {p : ℕ} [Fact p.Prime] (t : ZMod p) :
    |(legendreTrace p t : ℝ)| ≤ 2 * Real.sqrt p := by
  have hsq : ((TauCeti.freyCurve (1 : ZMod p) (-t)).frobeniusTrace : ℝ) ^ 2 ≤
      4 * (Nat.card (ZMod p) : ℝ) := by
    exact_mod_cast (TauCeti.freyCurve (1 : ZMod p) (-t)).frobeniusTrace_sq_le_four_mul_card
  rw [Nat.card_eq_fintype_card, ZMod.card] at hsq
  rw [legendreTrace_eq_frobeniusTrace t]
  have hbound : ((TauCeti.freyCurve (1 : ZMod p) (-t)).frobeniusTrace : ℝ) ^ 2 ≤
      (2 * Real.sqrt p) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg p)]
    linarith
  exact abs_le.mpr (abs_le_of_sq_le_sq' hbound (by positivity))

/-- For every prime $p$ and every $t \in \mathbb{Z}/p\mathbb{Z}$, `legendreTrace p t` equals
`-legendreCubicCharSum t`. -/
theorem legendreTrace_eq_neg_legendreCubicCharSum {p : ℕ} [Fact p.Prime] (t : ZMod p) :
    legendreTrace p t = -legendreCubicCharSum t := by
  rw [legendreTrace_def, legendreCubicCharSum_def, ← Equiv.sum_comp (Equiv.inv (ZMod p))]
  congr 1
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  by_cases hs : s = 0
  · subst hs; simp
  · have hpoly : s⁻¹ * (s⁻¹ - 1) * (s⁻¹ - t) = (s⁻¹ ^ 2) ^ 2 * (s * (s - 1) * (t * s - 1)) := by
      field_simp
      ring
    rw [Equiv.inv_apply, hpoly, map_mul, quadraticChar_sq_one' (pow_ne_zero 2 (inv_ne_zero hs)),
      one_mul]

/-- For every prime $p$ and nonzero $t \in (\mathbb{Z}/p\mathbb{Z})^\times$,
`legendreTrace p t = -quadraticChar (ZMod p) t * legendreCubicCharSum t⁻¹`. -/
theorem legendreTrace_eq_neg_quadraticChar_mul_legendreCubicCharSum {p : ℕ} [Fact p.Prime]
    {t : ZMod p} (ht : t ≠ 0) :
    legendreTrace p t = -quadraticChar (ZMod p) t * legendreCubicCharSum t⁻¹ := by
  rw [legendreTrace_eq_neg_legendreCubicCharSum, legendreCubicCharSum_inv ht, neg_mul]
  have hsq : quadraticChar (ZMod p) t * (quadraticChar (ZMod p) t * legendreCubicCharSum t) =
      quadraticChar (ZMod p) t ^ 2 * legendreCubicCharSum t := by ring
  rw [hsq, quadraticChar_sq_one ht, one_mul]

/-- Degenerate trace evaluation at $t = 0$ for odd primes $p$:
$a_p(0) = \chi_{\mathbb{F}_p}(-1)$. -/
theorem legendreTrace_zero {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    legendreTrace p 0 = quadraticChar (ZMod p) (-1) := by
  rw [legendreTrace_eq_neg_legendreCubicCharSum,
    legendreCubicCharSum_zero (ringChar_zmod_ne_two hp2), neg_neg]

/-- Degenerate trace evaluation at $t = 1$ for odd primes $p$: $a_p(1) = 1$. -/
theorem legendreTrace_one {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    legendreTrace p 1 = 1 := by
  rw [legendreTrace_eq_neg_legendreCubicCharSum,
    legendreCubicCharSum_one (ringChar_zmod_ne_two hp2), neg_neg]

/-- Involution symmetry $a_p(1 - t) = \chi_{\mathbb{F}_p}(-1) a_p(t)$ for every prime $p$ and
every $t \in \mathbb{Z}/p\mathbb{Z}$. -/
theorem legendreTrace_one_sub {p : ℕ} [Fact p.Prime] (t : ZMod p) :
    legendreTrace p (1 - t) = quadraticChar (ZMod p) (-1) * legendreTrace p t := by
  rw [legendreTrace_def, legendreTrace_def, mul_neg, neg_inj, Finset.mul_sum,
    ← Equiv.sum_comp (Equiv.subLeft (1 : ZMod p))]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  have hpoly : (1 - y) * (1 - y - 1) * (1 - y - (1 - t)) = (-1) * (y * (y - 1) * (y - t)) := by
    ring
  rw [Equiv.subLeft_apply, hpoly, map_mul]

end LegendreTraceAPI

/-! ### 2. First, Odd Supersingular, and Second Moment Formulas (under standard Lean axioms)-/

section BaseMoments

/-- For every odd prime $p$, the sum of `legendreTrace p t` over all $t \in \mathbb{Z}/p\mathbb{Z}$
vanishes. -/
theorem sum_legendreTrace_univ {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    ∑ t : ZMod p, legendreTrace p t = 0 := by
  have hchar : ringChar (ZMod p) ≠ 2 := ringChar_zmod_ne_two hp2
  simp_rw [legendreTrace_def, Finset.sum_neg_distrib]
  rw [neg_eq_zero, Finset.sum_comm]
  refine Finset.sum_eq_zero fun x _ ↦ ?_
  by_cases hx : x * (x - 1) = 0
  · simp [hx]
  · let σ : ZMod p ≃ ZMod p := (Equiv.subLeft x).trans (Equiv.mulLeft₀ (x * (x - 1)) hx)
    have hcomp :
        ∑ t : ZMod p, quadraticChar (ZMod p) (x * (x - 1) * (x - t)) =
          ∑ u : ZMod p, quadraticChar (ZMod p) u :=
      Equiv.sum_comp σ (quadraticChar (ZMod p))
    rw [hcomp, quadraticChar_sum_zero hchar]

/-- **First power moment ($m = 1$, standard Lean axioms)**: for every odd prime $p$,
$\sum_{t \notin \{0, 1\}} a_p(t) = -(1 + \chi_{\mathbb{F}_p}(-1))$. -/
theorem sum_legendreTrace_erase_zero_one {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    ∑ t ∈ (Finset.univ.erase (0 : ZMod p)).erase 1, legendreTrace p t =
      -(1 + quadraticChar (ZMod p) (-1)) := by
  have h01 : (1 : ZMod p) ∈ Finset.univ.erase (0 : ZMod p) :=
    Finset.mem_erase.mpr ⟨one_ne_zero, Finset.mem_univ 1⟩
  have hsplit := sum_legendreTrace_univ hp2
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod p)),
    ← Finset.add_sum_erase _ _ h01, legendreTrace_zero hp2, legendreTrace_one hp2] at hsplit
  linarith

/-- **Odd-power vanishing at $p \equiv 3 \pmod{4}$ (standard Lean axioms only)**: for every prime
$p \equiv 3 \pmod{4}$ and every odd $m$, $\sum_{t \notin \{0, 1\}} a_p(t)^m = 0$. -/
theorem sum_legendreTrace_pow_odd_of_mod_four_eq_three {p : ℕ} [Fact p.Prime]
    (hp4 : p % 4 = 3) {m : ℕ} (hm : Odd m) :
    ∑ t ∈ (Finset.univ.erase (0 : ZMod p)).erase 1, legendreTrace p t ^ m = 0 := by
  have hcard4 : Fintype.card (ZMod p) % 4 = 3 := by rwa [ZMod.card]
  have hneg1 : quadraticChar (ZMod p) (-1) = -1 :=
    quadraticChar_neg_one_of_card_mod_four_eq_three hcard4
  set S : Finset (ZMod p) := (Finset.univ.erase (0 : ZMod p)).erase 1
  have hbij :
      ∑ t ∈ S, legendreTrace p t ^ m = ∑ t ∈ S, legendreTrace p (1 - t) ^ m := by
    symm
    refine Finset.sum_bij (fun t _ ↦ 1 - t) ?_ ?_ ?_ (fun _ _ ↦ rfl)
    · intro t ht
      simp only [S, Finset.mem_erase, Finset.mem_univ, and_true] at ht ⊢
      exact ⟨fun h ↦ ht.2 (sub_eq_self.mp h), fun h ↦ ht.1 (sub_eq_zero.mp h).symm⟩
    · intro a _ b _ h
      linear_combination -h
    · intro t ht
      refine ⟨1 - t, ?_, by ring⟩
      simp only [S, Finset.mem_erase, Finset.mem_univ, and_true] at ht ⊢
      exact ⟨fun h ↦ ht.2 (sub_eq_self.mp h), fun h ↦ ht.1 (sub_eq_zero.mp h).symm⟩
  have hneg : ∑ t ∈ S, legendreTrace p (1 - t) ^ m = -∑ t ∈ S, legendreTrace p t ^ m := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [legendreTrace_one_sub, hneg1, neg_one_mul, hm.neg_pow]
  omega

private lemma sum_quadraticChar_quadratic {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hF : ringChar F ≠ 2) {p₀ : F} (hp₀ : p₀ ≠ 0) (s : F) :
    ∑ d : F, quadraticChar F (p₀ * d ^ 2 - s * d + 1) =
      quadraticChar F p₀ *
        (if s ^ 2 - 4 * p₀ = 0 then (Fintype.card F : ℤ) - 1 else -1) := by
  have h2 : (2 : F) ≠ 0 := Ring.two_ne_zero hF
  have h4 : (4 : F) ≠ 0 := by rw [show (4 : F) = 2 * 2 by ring]; exact mul_ne_zero h2 h2
  have h4p₀ : 4 * p₀ ≠ 0 := mul_ne_zero h4 hp₀
  have hχ4 : quadraticChar F (4 * p₀) = quadraticChar F p₀ := by
    rw [show (4 * p₀ : F) = 2 ^ 2 * p₀ by ring, map_mul, quadraticChar_sq_one' h2, one_mul]
  let Δ : F := s ^ 2 - 4 * p₀
  have hfac : ∀ d : F,
      quadraticChar F (p₀ * d ^ 2 - s * d + 1) =
        quadraticChar F p₀ * quadraticChar F ((2 * p₀ * d - s) ^ 2 - Δ) := fun d ↦ by
    have hpoly : 4 * p₀ * (p₀ * d ^ 2 - s * d + 1) = (2 * p₀ * d - s) ^ 2 - Δ := by
      dsimp [Δ]; ring
    calc
      quadraticChar F (p₀ * d ^ 2 - s * d + 1)
        = quadraticChar F (4 * p₀) ^ 2 * quadraticChar F (p₀ * d ^ 2 - s * d + 1) := by
            rw [quadraticChar_sq_one h4p₀, one_mul]
      _ = quadraticChar F (4 * p₀) *
            (quadraticChar F (4 * p₀) * quadraticChar F (p₀ * d ^ 2 - s * d + 1)) := by ring
      _ = quadraticChar F (4 * p₀) *
            quadraticChar F (4 * p₀ * (p₀ * d ^ 2 - s * d + 1)) := by rw [← map_mul]
      _ = quadraticChar F p₀ * quadraticChar F ((2 * p₀ * d - s) ^ 2 - Δ) := by
            rw [hχ4, hpoly]
  simp_rw [hfac, ← Finset.mul_sum]
  congr 1
  let σ : F ≃ F := (Equiv.mulLeft₀ (2 * p₀) (mul_ne_zero h2 hp₀)).trans (Equiv.subRight s)
  have hreindex :
      ∑ d : F, quadraticChar F ((2 * p₀ * d - s) ^ 2 - Δ) =
        ∑ w : F, quadraticChar F (1 * w ^ 2 - Δ) := by
    refine (Finset.sum_congr rfl fun d _ ↦ ?_).trans
      (Equiv.sum_comp σ (fun w : F ↦ quadraticChar F (1 * w ^ 2 - Δ)))
    simp only [σ, Equiv.trans_apply, Equiv.mulLeft₀_apply, Equiv.subRight_apply, one_mul]
  rw [hreindex, TauCeti.sum_comp_mul_sq hF one_ne_zero (fun u : F ↦ quadraticChar F (u - Δ))]
  simp_rw [one_mul, zsmul_eq_mul, Int.cast_id, add_mul, one_mul, Finset.sum_add_distrib, ← map_mul]
  have hsum0 : ∑ u : F, quadraticChar F (u - Δ) = 0 :=
    (Equiv.sum_comp (Equiv.subRight Δ) (quadraticChar F)).trans (quadraticChar_sum_zero hF)
  have hlin : ∑ u : F, quadraticChar F (u * (1 * u + -Δ)) =
      if Δ = 0 then (Fintype.card F : ℤ) - 1 else -1 := by
    simp only [sum_quadraticChar_mul_linear hF 1 (-Δ), map_one, neg_eq_zero, mul_one]
    split_ifs <;> ring
  rw [hsum0, zero_add]
  simpa only [one_mul, ← sub_eq_add_neg] using hlin

/-- For every odd prime $p$, the second power moment of `legendreTrace p t` over all
$t \in \mathbb{Z}/p\mathbb{Z}$ equals $p^2 - 2p - 1$. -/
theorem sum_legendreTrace_sq_univ {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    ∑ t : ZMod p, legendreTrace p t ^ 2 = (p : ℤ) ^ 2 - 2 * p - 1 := by
  have hchar : ringChar (ZMod p) ≠ 2 := ringChar_zmod_ne_two hp2
  have h2 : (2 : ZMod p) ≠ 0 := Ring.two_ne_zero hchar
  have h4 : (4 : ZMod p) ≠ 0 := by
    rw [show (4 : ZMod p) = 2 * 2 by ring]; exact mul_ne_zero h2 h2
  have hsq : ∑ t : ZMod p, legendreTrace p t ^ 2 = ∑ d : ZMod p, legendreCubicCharSum d ^ 2 := by
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [legendreTrace_eq_neg_legendreCubicCharSum, neg_sq]
  rw [hsq]
  simp_rw [legendreCubicCharSum_sq_eq_sum_disc hchar]
  rw [Finset.sum_comm]
  have hswap :
      (∑ p₀ : ZMod p, ∑ d : ZMod p, ∑ s : ZMod p,
        (1 + quadraticChar (ZMod p) (s ^ 2 - 4 * p₀)) *
          quadraticChar (ZMod p) (p₀ * (p₀ - s + 1) * (d ^ 2 * p₀ - d * s + 1))) =
        ∑ p₀ : ZMod p, ∑ s : ZMod p,
          (1 + quadraticChar (ZMod p) (s ^ 2 - 4 * p₀)) *
            quadraticChar (ZMod p) (p₀ * (p₀ - s + 1)) *
            ∑ d : ZMod p, quadraticChar (ZMod p) (p₀ * d ^ 2 - s * d + 1) := by
    refine Finset.sum_congr rfl fun p₀ _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    rw [mul_assoc (1 + quadraticChar (ZMod p) (s ^ 2 - 4 * p₀)), ← map_mul]
    congr 2
    ring
  rw [hswap]
  have hterm : ∀ p₀ s : ZMod p,
      (1 + quadraticChar (ZMod p) (s ^ 2 - 4 * p₀)) *
        quadraticChar (ZMod p) (p₀ * (p₀ - s + 1)) *
        ∑ d : ZMod p, quadraticChar (ZMod p) (p₀ * d ^ 2 - s * d + 1) =
        if p₀ = 0 then 0
        else (-(1 + quadraticChar (ZMod p) (s ^ 2 - 4 * p₀)) +
          if s ^ 2 - 4 * p₀ = 0 then (p : ℤ) else 0) *
            quadraticChar (ZMod p) (p₀ - s + 1) := fun p₀ s ↦ by
    by_cases hp₀ : p₀ = 0
    · subst hp₀; simp
    · rw [ite_eq_right hp₀, sum_quadraticChar_quadratic hchar hp₀ s, map_mul, ZMod.card]
      have hmid :
          (1 + quadraticChar (ZMod p) (s ^ 2 - 4 * p₀)) *
            (quadraticChar (ZMod p) p₀ * quadraticChar (ZMod p) (p₀ - s + 1)) *
            (quadraticChar (ZMod p) p₀ *
              (if s ^ 2 - 4 * p₀ = 0 then (p : ℤ) - 1 else -1)) =
          (1 + quadraticChar (ZMod p) (s ^ 2 - 4 * p₀)) *
            (if s ^ 2 - 4 * p₀ = 0 then (p : ℤ) - 1 else -1) *
            quadraticChar (ZMod p) p₀ ^ 2 *
            quadraticChar (ZMod p) (p₀ - s + 1) := by ring
      rw [hmid, quadraticChar_sq_one hp₀, mul_one]
      congr 1
      by_cases hΔ : s ^ 2 - 4 * p₀ = 0
      · simp [hΔ]
        ring
      · simp [hΔ]
  simp_rw [hterm]
  have hsplit :
      (∑ p₀ : ZMod p, ∑ s : ZMod p,
        if p₀ = 0 then (0 : ℤ)
        else (-(1 + quadraticChar (ZMod p) (s ^ 2 - 4 * p₀)) +
          if s ^ 2 - 4 * p₀ = 0 then (p : ℤ) else 0) *
            quadraticChar (ZMod p) (p₀ - s + 1)) =
        -(∑ p₀ : ZMod p, ∑ s : ZMod p,
            (1 + quadraticChar (ZMod p) (s ^ 2 - 4 * p₀)) * quadraticChar (ZMod p) (p₀ - s + 1)) +
          (∑ s : ZMod p, (1 + quadraticChar (ZMod p) (s ^ 2)) * quadraticChar (ZMod p) (1 - s)) +
          ∑ p₀ : ZMod p, ∑ s : ZMod p,
            if p₀ = 0 then (0 : ℤ)
            else (if s ^ 2 - 4 * p₀ = 0 then (p : ℤ) else 0) *
              quadraticChar (ZMod p) (p₀ - s + 1) := by
    have hsplit_inner : ∀ p₀ : ZMod p,
        (∑ s : ZMod p,
          if p₀ = 0 then (0 : ℤ)
          else (-(1 + quadraticChar (ZMod p) (s ^ 2 - 4 * p₀)) +
            if s ^ 2 - 4 * p₀ = 0 then (p : ℤ) else 0) *
              quadraticChar (ZMod p) (p₀ - s + 1)) =
          (-(∑ s : ZMod p, (1 + quadraticChar (ZMod p) (s ^ 2 - 4 * p₀)) *
              quadraticChar (ZMod p) (p₀ - s + 1)) +
            if p₀ = 0 then ∑ s : ZMod p, (1 + quadraticChar (ZMod p) (s ^ 2)) *
              quadraticChar (ZMod p) (1 - s)
            else 0) +
            ∑ s : ZMod p,
              if p₀ = 0 then (0 : ℤ)
              else (if s ^ 2 - 4 * p₀ = 0 then (p : ℤ) else 0) *
                quadraticChar (ZMod p) (p₀ - s + 1) := fun p₀ ↦ by
      by_cases hp₀ : p₀ = 0
      · subst hp₀
        simp only [ite_true, Finset.sum_const_zero, sub_zero, mul_zero, zero_sub, add_zero]
        ring_nf
      · simp only [hp₀, ite_false, add_zero]
        rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun s _ ↦ by ring
    simp_rw [hsplit_inner, Finset.sum_add_distrib, Finset.sum_neg_distrib, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true]
  rw [hsplit]
  have hpiece1 :
      (∑ p₀ : ZMod p, ∑ s : ZMod p,
        (1 + quadraticChar (ZMod p) (s ^ 2 - 4 * p₀)) *
          quadraticChar (ZMod p) (p₀ - s + 1)) = 0 := by
    rw [← sum_prod_add_mul_eq_sum_one_add_quadraticChar_disc hchar
      (fun s p₀ ↦ quadraticChar (ZMod p) (p₀ - s + 1))]
    have hfact : ∀ x y : ZMod p,
        quadraticChar (ZMod p) (x * y - (x + y) + 1) =
          quadraticChar (ZMod p) (x - 1) * quadraticChar (ZMod p) (y - 1) := fun x y ↦ by
      rw [← map_mul]; congr 1; ring
    simp_rw [hfact, ← Finset.mul_sum, ← Finset.sum_mul]
    have hsub1 : ∑ x : ZMod p, quadraticChar (ZMod p) (x - 1) = 0 :=
      (Equiv.sum_comp (Equiv.subRight (1 : ZMod p)) (quadraticChar (ZMod p))).trans
        (quadraticChar_sum_zero hchar)
    rw [hsub1, zero_mul]
  have hzero_p0 :
      (∑ s : ZMod p, (1 + quadraticChar (ZMod p) (s ^ 2)) * quadraticChar (ZMod p) (1 - s)) =
        -1 := by
    have hpt : ∀ s : ZMod p,
        (1 + quadraticChar (ZMod p) (s ^ 2)) * quadraticChar (ZMod p) (1 - s) =
          2 * quadraticChar (ZMod p) (1 - s) - if s = 0 then 1 else 0 := fun s ↦ by
      by_cases hs : s = 0
      · subst hs; simp
      · rw [quadraticChar_sq_one' hs, ite_eq_right_iff.mpr (fun h ↦ (hs h).elim), sub_zero]
        ring
    simp_rw [hpt, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true]
    have h1s : ∑ s : ZMod p, quadraticChar (ZMod p) (1 - s) = 0 :=
      (Equiv.sum_comp (Equiv.subLeft (1 : ZMod p)) (quadraticChar (ZMod p))).trans
        (quadraticChar_sum_zero hchar)
    rw [h1s, mul_zero, zero_sub]
  have hpiece2 :
      (∑ p₀ : ZMod p, ∑ s : ZMod p,
        if p₀ = 0 then (0 : ℤ)
        else (if s ^ 2 - 4 * p₀ = 0 then (p : ℤ) else 0) *
          quadraticChar (ZMod p) (p₀ - s + 1)) =
        (p : ℤ) * ((p : ℤ) - 2) := by
    rw [Finset.sum_comm]
    have hinner2 : ∀ s : ZMod p,
        (∑ p₀ : ZMod p,
          if p₀ = 0 then (0 : ℤ)
          else (if s ^ 2 - 4 * p₀ = 0 then (p : ℤ) else 0) *
            quadraticChar (ZMod p) (p₀ - s + 1)) =
          (p : ℤ) * (1 - (if s = 0 then 1 else 0) - if s = 2 then 1 else 0) := fun s ↦ by
      have heq_p0 : ∀ p₀ : ZMod p, s ^ 2 - 4 * p₀ = 0 ↔ p₀ = s ^ 2 * 4⁻¹ := fun p₀ ↦ by
        constructor <;> intro h
        · calc p₀ = 4⁻¹ * (4 * p₀) := by rw [← mul_assoc, inv_mul_cancel₀ h4, one_mul]
            _ = 4⁻¹ * s ^ 2 := by rw [sub_eq_zero.mp h]
            _ = s ^ 2 * 4⁻¹ := mul_comm _ _
        · rw [h]; field_simp [h4]; ring
      have hcollapse :
          (∑ p₀ : ZMod p,
            if p₀ = 0 then (0 : ℤ)
            else (if s ^ 2 - 4 * p₀ = 0 then (p : ℤ) else 0) *
              quadraticChar (ZMod p) (p₀ - s + 1)) =
            if s ^ 2 * 4⁻¹ = 0 then 0
            else (p : ℤ) * quadraticChar (ZMod p) (s ^ 2 * 4⁻¹ - s + 1) := by
        have hrew : ∀ p₀ : ZMod p,
            (if p₀ = 0 then (0 : ℤ)
            else (if s ^ 2 - 4 * p₀ = 0 then (p : ℤ) else 0) *
              quadraticChar (ZMod p) (p₀ - s + 1)) =
            if p₀ = s ^ 2 * 4⁻¹ then
              if p₀ = 0 then 0 else (p : ℤ) * quadraticChar (ZMod p) (p₀ - s + 1)
            else 0 := fun p₀ ↦ by
          by_cases hp₀ : p₀ = 0
          · subst hp₀; simp
          · simp only [hp₀, ite_false, heq_p0]
            split_ifs <;> simp
        simp_rw [hrew, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      rw [hcollapse]
      have hs0 : s ^ 2 * 4⁻¹ = 0 ↔ s = 0 := by
        rw [mul_eq_zero, or_iff_left (inv_ne_zero h4), sq_eq_zero_iff]
      simp only [hs0]
      by_cases h0 : s = 0
      · subst h0; simp [h2.symm]
      · have hsq_id : s ^ 2 * 4⁻¹ - s + 1 = ((s - 2) * 2⁻¹) ^ 2 := by
          have h4_eq : (4 : ZMod p) = 2 * 2 := by ring
          field_simp [h2, h4]
          ring
        rw [ite_eq_right h0, ite_eq_right h0, hsq_id]
        by_cases hs2 : s = 2
        · subst hs2; simp
        · have hne : (s - 2) * 2⁻¹ ≠ 0 := mul_ne_zero (sub_ne_zero.mpr hs2) (inv_ne_zero h2)
          rw [ite_eq_right hs2, quadraticChar_sq_one' hne, mul_one]
          ring
    simp_rw [hinner2, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, ZMod.card, nsmul_eq_mul, mul_one, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true]
    ring
  rw [hpiece1, neg_zero, zero_add, hzero_p0, hpiece2]
  ring

/-- **Second power moment ($m = 2$, standard Lean axioms)**: for every odd prime $p$,
$\sum_{t \notin \{0, 1\}} a_p(t)^2 = p^2 - 2p - 3$. -/
theorem sum_legendreTrace_sq {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    ∑ t ∈ (Finset.univ.erase (0 : ZMod p)).erase 1, legendreTrace p t ^ 2 =
      (p : ℤ) ^ 2 - 2 * p - 3 := by
  have h01 : (1 : ZMod p) ∈ Finset.univ.erase (0 : ZMod p) :=
    Finset.mem_erase.mpr ⟨one_ne_zero, Finset.mem_univ 1⟩
  have huniv := sum_legendreTrace_sq_univ hp2
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod p)),
    ← Finset.add_sum_erase _ _ h01, legendreTrace_zero hp2, legendreTrace_one hp2,
    quadraticChar_sq_one (neg_ne_zero.mpr one_ne_zero), one_pow] at huniv
  linarith

end BaseMoments

/-! ### 3. Sharpness (under standard Lean axioms) and Concrete Nontrivial Witnesses -/

section SharpnessAndWitnesses

/-- **Sharpness at $p = 2$ (standard Lean axioms only)**: for $p = 2$, the sum over $t \notin \{0,
  1\}$ is empty
and equals $0$, failing the odd-prime formula $p^2 - 2p - 3 = -3$. -/
theorem sum_legendreTrace_sq_zmod_two_ne :
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    (∑ t ∈ (Finset.univ.erase (0 : ZMod 2)).erase 1, legendreTrace 2 t ^ 2) = 0 ∧
      (∑ t ∈ (Finset.univ.erase (0 : ZMod 2)).erase 1, legendreTrace 2 t ^ 2) ≠
        ((2 : ℕ) : ℤ) ^ 2 - 2 * (2 : ℕ) - 3 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  dsimp only
  have hempty : (Finset.univ.erase (0 : ZMod 2)).erase 1 = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro t ht
    simp only [Finset.mem_erase, Finset.mem_univ, and_true] at ht
    rcases Nat.lt_succ_iff_lt_or_eq.mp (ZMod.val_lt t) with h0 | h1
    · exact ht.2 (ZMod.val_injective 2 (by simpa using Nat.lt_one_iff.mp h0))
    · exact ht.1 (ZMod.val_injective 2 (by rw [h1]; rfl))
  rw [hempty, Finset.sum_empty]
  norm_num

/-- **Sharpness of lower-order terms (standard Lean axioms only)**: for every odd prime $p$, the
  exact second
moment over $t \notin \{0, 1\}$ strictly differs from the asymptotic leading term $p^2$. -/
theorem sum_legendreTrace_sq_ne_sq {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    ∑ t ∈ (Finset.univ.erase (0 : ZMod p)).erase 1, legendreTrace p t ^ 2 ≠ (p : ℤ) ^ 2 := by
  rw [sum_legendreTrace_sq hp2]
  have hp_pos : 0 < p := (Fact.out : p.Prime).pos
  omega

/-- Witness (under standard Lean axioms) that the filter `Filter.atTop ⊓ Filter.principal {p : ℕ |
  p.Prime ∧ 3 < p}`
is nontrivial (`NeBot`). -/
theorem filter_primes_gt_three_neBot :
    Filter.NeBot (Filter.atTop ⊓ Filter.principal {p : ℕ | p.Prime ∧ 3 < p}) := by
  rw [Filter.inf_principal_neBot_iff]
  intro S hS
  rw [Filter.mem_atTop_sets] at hS
  obtain ⟨N, hN⟩ := hS
  obtain ⟨p, hNp, hp⟩ := Nat.exists_infinite_primes (max N 4)
  exact ⟨p, hN p (le_trans (le_max_left _ _) hNp), ⟨hp, lt_of_lt_of_le (by omega)
    (le_trans (le_max_right _ _) hNp)⟩⟩

/-- Witness (under standard Lean axioms) that the residue-class prime filter
`Filter.atTop ⊓ Filter.principal {p : ℕ | p.Prime ∧ p % 3 = 1}` is nontrivial (`NeBot`). -/
theorem filter_primes_mod_three_eq_one_neBot :
    Filter.NeBot (Filter.atTop ⊓ Filter.principal {p : ℕ | p.Prime ∧ p % 3 = 1}) := by
  rw [Filter.inf_principal_neBot_iff]
  intro S hS
  rw [Filter.mem_atTop_sets] at hS
  obtain ⟨N, hN⟩ := hS
  obtain ⟨p, hNp, hp, hmod⟩ :=
    Nat.forall_exists_prime_gt_and_modEq N (by decide : (3 : ℕ) ≠ 0) (by decide : Nat.Coprime 1 3)
  exact ⟨p, hN p hNp.le, ⟨hp, by simpa [Nat.ModEq] using hmod⟩⟩

/-- Witness (under standard Lean axioms) that the residue-class prime filter
`Filter.atTop ⊓ Filter.principal {p : ℕ | p.Prime ∧ p % 3 = 2 ∧ p ≠ 2}` is nontrivial (`NeBot`). -/
theorem filter_primes_mod_three_eq_two_neBot :
    Filter.NeBot (Filter.atTop ⊓ Filter.principal {p : ℕ | p.Prime ∧ p % 3 = 2 ∧ p ≠ 2}) := by
  rw [Filter.inf_principal_neBot_iff]
  intro S hS
  rw [Filter.mem_atTop_sets] at hS
  obtain ⟨N, hN⟩ := hS
  obtain ⟨p, hNp, hp, hmod⟩ :=
    Nat.forall_exists_prime_gt_and_modEq (max N 3)
      (by decide : (3 : ℕ) ≠ 0) (by decide : Nat.Coprime 2 3)
  have hNp' : max N 3 ≤ p := hNp.le
  exact ⟨p, hN p (le_trans (le_max_left _ _) hNp'),
    ⟨hp, by simpa [Nat.ModEq] using hmod, by omega⟩⟩

/-- **Sharpness of the Catalan main term at $m = 2$ (standard Lean axioms only)**: without
  subtracting the leading
term $C_1 p^2 = p^2$, the second moment $\sum_{t \notin \{0, 1\}} a_p(t)^2$ is **not**
$o(p^2)$ as $p \to \infty$ over primes $p > 3$. -/
theorem not_sum_legendreTrace_sq_isLittleO :
    ¬ (fun p : ℕ ↦
        if hp : p.Prime then
          have : Fact p.Prime := ⟨hp⟩
          ∑ t ∈ (Finset.univ.erase (0 : ZMod p)).erase 1, (legendreTrace p t : ℝ) ^ 2
        else 0)
      =o[Filter.atTop ⊓ Filter.principal {p : ℕ | p.Prime ∧ 3 < p}]
      (fun p : ℕ ↦ (p : ℝ) ^ 2) := by
  have : Filter.NeBot (Filter.atTop ⊓ Filter.principal {p : ℕ | p.Prime ∧ 3 < p}) :=
    filter_primes_gt_three_neBot
  intro ho
  have hev : ∀ᶠ p : ℕ in Filter.atTop ⊓ Filter.principal {p : ℕ | p.Prime ∧ 3 < p},
      ‖if hp : p.Prime then
          have : Fact p.Prime := ⟨hp⟩
          ∑ t ∈ (Finset.univ.erase (0 : ZMod p)).erase 1, (legendreTrace p t : ℝ) ^ 2
        else 0‖ ≤ (1 / 2 : ℝ) * ‖(p : ℝ) ^ 2‖ :=
    ho.bound (by norm_num)
  have hev_ge : ∀ᶠ p : ℕ in Filter.atTop ⊓ Filter.principal {p : ℕ | p.Prime ∧ 3 < p},
      10 ≤ p ∧ p.Prime ∧ 3 < p :=
    Filter.eventually_inf_principal.mpr <|
      Filter.eventually_atTop.mpr ⟨10, fun p hp10 hp ↦ ⟨hp10, hp⟩⟩
  obtain ⟨p, hle, hp10, hp, hp3⟩ := (hev.and hev_ge).exists
  have : Fact p.Prime := ⟨hp⟩
  have hp2 : p ≠ 2 := by omega
  have hsum :
      (∑ t ∈ (Finset.univ.erase (0 : ZMod p)).erase 1, (legendreTrace p t : ℝ) ^ 2) =
        (p : ℝ) ^ 2 - 2 * p - 3 := by
    exact_mod_cast sum_legendreTrace_sq hp2
  rw [dite_eq_left hp] at hle
  dsimp only at hle
  rw [hsum] at hle
  have hpR : (10 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp10
  have hpos1 : 0 ≤ (p : ℝ) ^ 2 - 2 * p - 3 := by nlinarith
  have hpos2 : 0 ≤ (p : ℝ) ^ 2 := by positivity
  rw [Real.norm_of_nonneg hpos1, Real.norm_of_nonneg hpos2] at hle
  nlinarith

/-- Concrete witness (under standard Lean axioms) on `ZMod 5`: the first moment over $t \notin \{0,
  1\}$ equals
$-2 = -(1 + \chi_{\mathbb{F}_5}(-1))$, and the second moment equals $12 = 5^2 - 2 \cdot 5 - 3$. -/
theorem sum_legendreTrace_zmod_five_witness :
    have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
    (∑ t ∈ (Finset.univ.erase (0 : ZMod 5)).erase 1, legendreTrace 5 t) = -2 ∧
      (∑ t ∈ (Finset.univ.erase (0 : ZMod 5)).erase 1, legendreTrace 5 t ^ 2) = 12 := by
  have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  have hp2 : (5 : ℕ) ≠ 2 := by decide
  refine ⟨?_, ?_⟩
  · rw [sum_legendreTrace_erase_zero_one hp2,
      (quadraticChar_one_iff_isSquare (neg_ne_zero.mpr one_ne_zero)).mpr
        ⟨2, by linear_combination -ZMod.natCast_self 5⟩]
    norm_num
  · rw [sum_legendreTrace_sq hp2]
    norm_num

/-- Concrete witness (under standard Lean axioms) on `ZMod 7` ($7 \equiv 3 \pmod{4}$): the third
  moment over
$t \notin \{0, 1\}$ vanishes. -/
theorem sum_legendreTrace_pow_three_zmod_seven :
    have : Fact (Nat.Prime 7) := ⟨Nat.prime_seven⟩
    ∑ t ∈ (Finset.univ.erase (0 : ZMod 7)).erase 1, legendreTrace 7 t ^ 3 = 0 := by
  have : Fact (Nat.Prime 7) := ⟨Nat.prime_seven⟩
  exact sum_legendreTrace_pow_odd_of_mod_four_eq_three (p := 7) (by decide) (by decide)

end SharpnessAndWitnesses

/-! ### 4. Birch, Katz, and Ono–Saad–Saikia Higher Power Moments (Canonical Megatheorem) -/

section HigherMoments

/-- **Birch / Katz / Ono–Saad–Saikia power-moment theorem for Legendre elliptic Frobenius traces**:
for every integer $m \ge 1$, as $p \to \infty$ over primes $p > 3$,
\[
  \sum_{t \in \mathbb{F}_p \setminus \{0, 1\}} a_p(t)^m =
  \begin{cases}
    o_m\bigl(p^{m/2 + 1}\bigr) & \text{if } m \text{ is odd}, \\
    C_{m/2}\,p^{m/2 + 1} + o_m\bigl(p^{m/2 + 1}\bigr) & \text{if } m \text{ is even},
  \end{cases}
\]
where $C_n = \frac{(2n)!}{n!(n+1)!}$ is the $n$-th Catalan number (`catalan`).

References:
- B. J. Birch, *How the Number of Points of an Elliptic Curve Over a Fixed Prime Field Varies*,
  *J. London Math. Soc.* **43** (1968), 57–60, DOI `10.1112/jlms/s1-43.1.57`;
- N. M. Katz, *Exponential Sums and Differential Equations*, Annals of Mathematics Studies
  **124**, Princeton University Press, 1990, DOI `10.1515/9781400882434`;
- K. Ono, H. Saad, and N. Saikia, *Distribution of values of Gaussian hypergeometric functions*,
  *Pure Appl. Math. Q.* **19** (2023), no. 1, DOI `10.4310/pamq.2023.v19.n1.a14`. -/
megatheorem legendreTrace_moment_isLittleO {m : ℕ} (hm : 1 ≤ m) :
    (Odd m →
      (fun p : ℕ ↦
        if hp : p.Prime then
          have : Fact p.Prime := ⟨hp⟩
          ∑ t ∈ (Finset.univ.erase (0 : ZMod p)).erase 1, (legendreTrace p t : ℝ) ^ m
        else 0)
        =o[Filter.atTop ⊓ Filter.principal {p : ℕ | p.Prime ∧ 3 < p}]
        (fun p : ℕ ↦ (p : ℝ) ^ ((m : ℝ) / 2 + 1))) ∧
    (Even m →
      (fun p : ℕ ↦
        (if hp : p.Prime then
          have : Fact p.Prime := ⟨hp⟩
          ∑ t ∈ (Finset.univ.erase (0 : ZMod p)).erase 1, (legendreTrace p t : ℝ) ^ m
        else 0) - (catalan (m / 2) : ℝ) * (p : ℝ) ^ (m / 2 + 1))
        =o[Filter.atTop ⊓ Filter.principal {p : ℕ | p.Prime ∧ 3 < p}]
        (fun p : ℕ ↦ (p : ℝ) ^ (m / 2 + 1)))

/-- Odd-moment branch of `FiniteField.legendreTrace_moment_isLittleO`. -/
@[megatheorem_corollary]
theorem legendreTrace_moment_isLittleO_odd {m : ℕ} (hm : 1 ≤ m) (hodd : Odd m) :
    (fun p : ℕ ↦
      if hp : p.Prime then
        have : Fact p.Prime := ⟨hp⟩
        ∑ t ∈ (Finset.univ.erase (0 : ZMod p)).erase 1, (legendreTrace p t : ℝ) ^ m
      else 0)
      =o[Filter.atTop ⊓ Filter.principal {p : ℕ | p.Prime ∧ 3 < p}]
      (fun p : ℕ ↦ (p : ℝ) ^ ((m : ℝ) / 2 + 1)) :=
  (legendreTrace_moment_isLittleO hm).1 hodd

/-- Even-moment branch of `FiniteField.legendreTrace_moment_isLittleO`. -/
@[megatheorem_corollary]
theorem legendreTrace_moment_isLittleO_even {m : ℕ} (hm : 1 ≤ m) (heven : Even m) :
    (fun p : ℕ ↦
      (if hp : p.Prime then
        have : Fact p.Prime := ⟨hp⟩
        ∑ t ∈ (Finset.univ.erase (0 : ZMod p)).erase 1, (legendreTrace p t : ℝ) ^ m
      else 0) - (catalan (m / 2) : ℝ) * (p : ℝ) ^ (m / 2 + 1))
      =o[Filter.atTop ⊓ Filter.principal {p : ℕ | p.Prime ∧ 3 < p}]
      (fun p : ℕ ↦ (p : ℝ) ^ (m / 2 + 1)) :=
  (legendreTrace_moment_isLittleO hm).2 heven

private lemma rpow_half_add_one_eq_pow_of_even {m : ℕ} (heven : Even m) (p : ℕ) :
    (p : ℝ) ^ ((m : ℝ) / 2 + 1) = (p : ℝ) ^ (m / 2 + 1) := by
  obtain ⟨k, rfl⟩ := heven
  have hexp : ((k + k : ℕ) : ℝ) / 2 + 1 = (((k + k) / 2 + 1 : ℕ) : ℝ) := by
    have hk : (k + k) / 2 = k := by omega
    rw [hk]
    push_cast
    ring
  rw [hexp, Real.rpow_natCast]

/-- Asymptotic limit of the normalized $m$-th power moment of `legendreTrace p t` over
$t \in \mathbb{F}_p \setminus \{0, 1\}$ along primes $p > 3$. -/
@[megatheorem_corollary]
theorem tendsto_sum_legendreTrace_pow_div_atTop {m : ℕ} (hm : 1 ≤ m) :
    Filter.Tendsto
      (fun p : ℕ ↦
        (if hp : p.Prime then
          have : Fact p.Prime := ⟨hp⟩
          ∑ t ∈ (Finset.univ.erase (0 : ZMod p)).erase 1, (legendreTrace p t : ℝ) ^ m
        else 0) / (p : ℝ) ^ ((m : ℝ) / 2 + 1))
      (Filter.atTop ⊓ Filter.principal {p : ℕ | p.Prime ∧ 3 < p})
      (nhds (if Even m then (catalan (m / 2) : ℝ) else 0)) := by
  rcases Nat.even_or_odd m with heven | hodd
  · rw [ite_eq_left heven]
    have hdiv :
        Filter.Tendsto
          (fun p : ℕ ↦
            ((if hp : p.Prime then
                have : Fact p.Prime := ⟨hp⟩
                ∑ t ∈ (Finset.univ.erase (0 : ZMod p)).erase 1, (legendreTrace p t : ℝ) ^ m
              else 0) - (catalan (m / 2) : ℝ) * (p : ℝ) ^ (m / 2 + 1)) /
              (p : ℝ) ^ (m / 2 + 1))
          (Filter.atTop ⊓ Filter.principal {p : ℕ | p.Prime ∧ 3 < p})
          (nhds 0) :=
      (legendreTrace_moment_isLittleO_even hm heven).tendsto_div_nhds_zero
    have hadd := hdiv.add_const (catalan (m / 2) : ℝ)
    rw [zero_add] at hadd
    refine hadd.congr' ?_
    refine Filter.eventually_inf_principal.mpr ?_
    refine Filter.eventually_atTop.mpr ⟨4, fun p hp4 hp ↦ ?_⟩
    dsimp only
    have hp_pos : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hpow_ne : (p : ℝ) ^ (m / 2 + 1) ≠ 0 := pow_ne_zero _ hp_pos
    rw [rpow_half_add_one_eq_pow_of_even heven p, sub_div,
      mul_div_cancel_right₀ _ hpow_ne, sub_add_cancel]
  · rw [ite_eq_right (Nat.not_even_iff_odd.mpr hodd)]
    exact (legendreTrace_moment_isLittleO_odd hm hodd).tendsto_div_nhds_zero

/-- Specialization of `FiniteField.tendsto_sum_legendreTrace_pow_div_atTop` to primes
$p \equiv 1 \pmod{3}$. -/
@[megatheorem_corollary]
theorem tendsto_sum_legendreTrace_pow_div_atTop_mod_three_eq_one {m : ℕ} (hm : 1 ≤ m) :
    Filter.Tendsto
      (fun p : ℕ ↦
        (if hp : p.Prime then
          have : Fact p.Prime := ⟨hp⟩
          ∑ t ∈ (Finset.univ.erase (0 : ZMod p)).erase 1, (legendreTrace p t : ℝ) ^ m
        else 0) / (p : ℝ) ^ ((m : ℝ) / 2 + 1))
      (Filter.atTop ⊓ Filter.principal {p : ℕ | p.Prime ∧ p % 3 = 1})
      (nhds (if Even m then (catalan (m / 2) : ℝ) else 0)) := by
  refine (tendsto_sum_legendreTrace_pow_div_atTop hm).mono_left
    (inf_le_inf_left _ (Filter.principal_mono.mpr fun p hp ↦ ?_))
  refine ⟨hp.1, ?_⟩
  have h2 := hp.1.two_le
  have hp1 := hp.2
  omega

/-- Specialization of `FiniteField.tendsto_sum_legendreTrace_pow_div_atTop` to odd primes
$p \equiv 2 \pmod{3}$. -/
@[megatheorem_corollary]
theorem tendsto_sum_legendreTrace_pow_div_atTop_mod_three_eq_two {m : ℕ} (hm : 1 ≤ m) :
    Filter.Tendsto
      (fun p : ℕ ↦
        (if hp : p.Prime then
          have : Fact p.Prime := ⟨hp⟩
          ∑ t ∈ (Finset.univ.erase (0 : ZMod p)).erase 1, (legendreTrace p t : ℝ) ^ m
        else 0) / (p : ℝ) ^ ((m : ℝ) / 2 + 1))
      (Filter.atTop ⊓ Filter.principal {p : ℕ | p.Prime ∧ p % 3 = 2 ∧ p ≠ 2})
      (nhds (if Even m then (catalan (m / 2) : ℝ) else 0)) := by
  refine (tendsto_sum_legendreTrace_pow_div_atTop hm).mono_left
    (inf_le_inf_left _ (Filter.principal_mono.mpr fun p hp ↦ ?_))
  refine ⟨hp.1, ?_⟩
  have h2 := hp.1.two_le
  have hmod := hp.2.1
  have hne2 := hp.2.2
  omega

private lemma tendsto_zero_one_trace_div_atTop (m : ℕ) :
    Filter.Tendsto
      (fun p : ℕ ↦
        (if hp : p.Prime then
          have : Fact p.Prime := ⟨hp⟩
          (legendreTrace p 0 : ℝ) ^ m + (legendreTrace p 1 : ℝ) ^ m
        else 0) / (p : ℝ) ^ ((m : ℝ) / 2 + 1))
      (Filter.atTop ⊓ Filter.principal {p : ℕ | p.Prime ∧ 3 < p})
      (nhds 0) := by
  have hexp_pos : (0 : ℝ) < (m : ℝ) / 2 + 1 := by positivity
  have hrpow :
      Filter.Tendsto (fun p : ℕ ↦ (p : ℝ) ^ ((m : ℝ) / 2 + 1)) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop hexp_pos).comp tendsto_natCast_atTop_atTop
  have h2div : Filter.Tendsto (fun p : ℕ ↦ (2 : ℝ) / (p : ℝ) ^ ((m : ℝ) / 2 + 1))
      (Filter.atTop ⊓ Filter.principal {p : ℕ | p.Prime ∧ 3 < p}) (nhds 0) :=
    (tendsto_const_nhds.div_atTop hrpow).mono_left inf_le_left
  have h2div_neg : Filter.Tendsto (fun p : ℕ ↦ -2 / (p : ℝ) ^ ((m : ℝ) / 2 + 1))
      (Filter.atTop ⊓ Filter.principal {p : ℕ | p.Prime ∧ 3 < p}) (nhds 0) := by
    simpa only [neg_zero, neg_div] using h2div.neg
  have hbound : ∀ᶠ p : ℕ in Filter.atTop ⊓ Filter.principal {p : ℕ | p.Prime ∧ 3 < p},
      -2 / (p : ℝ) ^ ((m : ℝ) / 2 + 1) ≤
        (if hp : p.Prime then
          have : Fact p.Prime := ⟨hp⟩
          (legendreTrace p 0 : ℝ) ^ m + (legendreTrace p 1 : ℝ) ^ m
        else 0) / (p : ℝ) ^ ((m : ℝ) / 2 + 1) ∧
      (if hp : p.Prime then
          have : Fact p.Prime := ⟨hp⟩
          (legendreTrace p 0 : ℝ) ^ m + (legendreTrace p 1 : ℝ) ^ m
        else 0) / (p : ℝ) ^ ((m : ℝ) / 2 + 1) ≤
        2 / (p : ℝ) ^ ((m : ℝ) / 2 + 1) := by
    refine Filter.eventually_inf_principal.mpr ?_
    refine Filter.eventually_atTop.mpr ⟨4, fun p hp4 hp ↦ ?_⟩
    have : Fact p.Prime := ⟨hp.1⟩
    have hp2 : p ≠ 2 := by omega
    rw [dite_eq_left hp.1]
    dsimp only
    rw [legendreTrace_zero hp2, legendreTrace_one hp2, Int.cast_one, one_pow]
    have hq_abs : |(quadraticChar (ZMod p) (-1) : ℝ)| = 1 := by
      have hsq : quadraticChar (ZMod p) (-1) ^ 2 = 1 :=
        quadraticChar_sq_one (neg_ne_zero.mpr one_ne_zero)
      rcases sq_eq_one_iff.mp hsq with h | h <;> simp [h]
    have h1 : |(quadraticChar (ZMod p) (-1) : ℝ) ^ m| = 1 := by
      rw [abs_pow, hq_abs, one_pow]
    obtain ⟨hlow, hhi⟩ := abs_le.mp h1.le
    have hden : 0 ≤ (p : ℝ) ^ ((m : ℝ) / 2 + 1) := by positivity
    exact ⟨div_le_div_of_nonneg_right (by linarith) hden,
      div_le_div_of_nonneg_right (by linarith) hden⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h2div_neg h2div
    (hbound.mono fun _ h ↦ h.1) (hbound.mono fun _ h ↦ h.2)

/-- Asymptotic limit of the normalized $m$-th power moment of `legendreTrace p t` summed over all
$t \in \mathbb{Z}/p\mathbb{Z}$ along primes $p > 3$. -/
@[megatheorem_corollary]
theorem tendsto_sum_legendreTrace_univ_pow_div_atTop {m : ℕ} (hm : 1 ≤ m) :
    Filter.Tendsto
      (fun p : ℕ ↦
        (if hp : p.Prime then
          have : Fact p.Prime := ⟨hp⟩
          ∑ t : ZMod p, (legendreTrace p t : ℝ) ^ m
        else 0) / (p : ℝ) ^ ((m : ℝ) / 2 + 1))
      (Filter.atTop ⊓ Filter.principal {p : ℕ | p.Prime ∧ 3 < p})
      (nhds (if Even m then (catalan (m / 2) : ℝ) else 0)) := by
  have hsum :=
    (tendsto_zero_one_trace_div_atTop m).add (tendsto_sum_legendreTrace_pow_div_atTop hm)
  rw [zero_add] at hsum
  refine hsum.congr' ?_
  refine Filter.eventually_inf_principal.mpr ?_
  refine Filter.eventually_atTop.mpr ⟨4, fun p _ hp ↦ ?_⟩
  have : Fact p.Prime := ⟨hp.1⟩
  have h01 : (1 : ZMod p) ∈ Finset.univ.erase (0 : ZMod p) :=
    Finset.mem_erase.mpr ⟨one_ne_zero, Finset.mem_univ 1⟩
  simp only [dite_eq_left hp.1, ← add_div]
  congr 1
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod p)),
    ← Finset.add_sum_erase _ _ h01, add_assoc]

/-- Specialization of `FiniteField.tendsto_sum_legendreTrace_univ_pow_div_atTop` to primes
$p \equiv 1 \pmod{3}$. -/
@[megatheorem_corollary]
theorem tendsto_sum_legendreTrace_univ_pow_div_atTop_mod_three_eq_one {m : ℕ} (hm : 1 ≤ m) :
    Filter.Tendsto
      (fun p : ℕ ↦
        (if hp : p.Prime then
          have : Fact p.Prime := ⟨hp⟩
          ∑ t : ZMod p, (legendreTrace p t : ℝ) ^ m
        else 0) / (p : ℝ) ^ ((m : ℝ) / 2 + 1))
      (Filter.atTop ⊓ Filter.principal {p : ℕ | p.Prime ∧ p % 3 = 1})
      (nhds (if Even m then (catalan (m / 2) : ℝ) else 0)) := by
  refine (tendsto_sum_legendreTrace_univ_pow_div_atTop hm).mono_left
    (inf_le_inf_left _ (Filter.principal_mono.mpr fun p hp ↦ ?_))
  refine ⟨hp.1, ?_⟩
  have h2 := hp.1.two_le
  have hp1 := hp.2
  omega

/-- Specialization of `FiniteField.tendsto_sum_legendreTrace_univ_pow_div_atTop` to odd primes
$p \equiv 2 \pmod{3}$. -/
@[megatheorem_corollary]
theorem tendsto_sum_legendreTrace_univ_pow_div_atTop_mod_three_eq_two {m : ℕ} (hm : 1 ≤ m) :
    Filter.Tendsto
      (fun p : ℕ ↦
        (if hp : p.Prime then
          have : Fact p.Prime := ⟨hp⟩
          ∑ t : ZMod p, (legendreTrace p t : ℝ) ^ m
        else 0) / (p : ℝ) ^ ((m : ℝ) / 2 + 1))
      (Filter.atTop ⊓ Filter.principal {p : ℕ | p.Prime ∧ p % 3 = 2 ∧ p ≠ 2})
      (nhds (if Even m then (catalan (m / 2) : ℝ) else 0)) := by
  refine (tendsto_sum_legendreTrace_univ_pow_div_atTop hm).mono_left
    (inf_le_inf_left _ (Filter.principal_mono.mpr fun p hp ↦ ?_))
  refine ⟨hp.1, ?_⟩
  have h2 := hp.1.two_le
  have hmod := hp.2.1
  have hne2 := hp.2.2
  omega

end HigherMoments

end FiniteField
