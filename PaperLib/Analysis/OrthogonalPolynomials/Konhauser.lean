module

public import PaperLib.Analysis.OrthogonalPolynomials.GenLaguerre

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Topology.Algebra.Polynomial
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.MeasureTheory.Integral.RpowLaplace

/-!
# Konhauser Biorthogonal Polynomials and General Biorthogonality

Develops the general univariate biorthogonality framework over pairs of basic polynomials
(Konhauser 1965) together with the first and second sets of Konhauser biorthogonal polynomials
`PaperLib.Polynomial.konhauserZ` and `PaperLib.Polynomial.konhauserY` (Konhauser 1967), their
differential and difference-operator identities, Newton forward-difference algebraic identities,
half-line Gamma moments, and `L²` biorthogonality on `(0, ∞)` against `exp (-w) * w ^ χ`.

## Main definitions

* `PaperLib.Polynomial.IsBiorthogonalOn`: general univariate biorthogonality predicate on a set
  `S ⊆ ℝ` with respect to a weight `w` and measure `μ`.
* `PaperLib.Polynomial.konhauserZ`, `PaperLib.Polynomial.konhauserZBasic`: first Konhauser
  biorthogonal polynomial `Z_s^{(χ)}(w; υ)` and its underlying basic polynomial in `w ^ υ`.
* `PaperLib.Polynomial.konhauserY`: second Konhauser biorthogonal polynomial `Y_s^{(χ)}(w; υ)`.

## Main results

* `PaperLib.Polynomial.isBiorthogonalOn_iff`,
  `PaperLib.Polynomial.isBiorthogonalOn_iff_basic_pow`,
  `PaperLib.Polynomial.isBiorthogonalOn_Ioo_iff_basic_pow`,
  `PaperLib.Polynomial.isBiorthogonalOn_Ioi_iff_basic_pow`: characterizations of general
  univariate biorthogonality on measurable sets and open intervals.
* `PaperLib.Polynomial.sum_alternating_choose_mul_ring_choose`,
  `PaperLib.Polynomial.sum_alternating_choose_eval_eq_zero_of_natDegree_lt`,
  `PaperLib.Polynomial.sum_ascPochhammer_mul_alternating_eval`: Newton forward-difference and
  Pochhammer-interpolation identities over any characteristic-zero field.
* `PaperLib.Polynomial.konhauserZBasic_comp_X_pow`,
  `PaperLib.Polynomial.coeff_konhauserZBasic`, `PaperLib.Polynomial.coeff_konhauserY`,
  `PaperLib.Polynomial.eval_konhauserZ`, `PaperLib.Polynomial.eval_konhauserY`,
  `PaperLib.Polynomial.konhauserY_zero_right`, `PaperLib.Polynomial.konhauserZ_zero_right`,
  `PaperLib.Polynomial.degree_konhauserZBasic`, `PaperLib.Polynomial.natDegree_konhauserZBasic`,
  `PaperLib.Polynomial.leadingCoeff_konhauserZBasic`,
  `PaperLib.Polynomial.degree_konhauserZ`, `PaperLib.Polynomial.natDegree_konhauserZ`,
  `PaperLib.Polynomial.leadingCoeff_konhauserZ`,
  `PaperLib.Polynomial.degree_konhauserY`, `PaperLib.Polynomial.natDegree_konhauserY`,
  `PaperLib.Polynomial.leadingCoeff_konhauserY`,
  `PaperLib.Polynomial.konhauserZ_one_eq_genLaguerre`,
  `PaperLib.Polynomial.konhauserY_one_eq_genLaguerre`:
  expansions, coefficients, degrees, leading coefficients, normalizations, and `υ = 1` generalized
  Laguerre bridges.
* `PaperLib.Polynomial.derivative_konhauserZ_succ`,
  `PaperLib.Polynomial.derivative_konhauserZ_of_one_le`,
  `PaperLib.Polynomial.deriv_konhauserZ_succ`, `PaperLib.Polynomial.deriv_konhauserZ_of_one_le`,
  `PaperLib.Polynomial.iteratedDeriv_rpow_mul_deriv_konhauserZ_eq_sub`,
  `PaperLib.Polynomial.iteratedDeriv_rpow_mul_deriv_konhauserZ_succ`,
  `PaperLib.Polynomial.iteratedDeriv_rpow_mul_deriv_konhauserZ_of_one_le`,
  `PaperLib.Polynomial.konhauserY_id_sub_deriv_pow_succ`,
  `PaperLib.Polynomial.konhauserY_deriv_sub_id_pow_succ`,
  `PaperLib.Polynomial.konhauserY_id_sub_deriv_pow_sum_succ`,
  `PaperLib.Polynomial.eval_id_sub_derivative_pow_eq_sum_iteratedDeriv`: differential and
  difference-operator identities for `konhauserZ` and `konhauserY`.
* `PaperLib.Polynomial.integrableOn_pow_mul_konhauserY`,
  `PaperLib.Polynomial.integral_pow_mul_konhauserY`,
  `PaperLib.Polynomial.integral_pow_mul_sum_konhauserY`,
  `PaperLib.Polynomial.integral_pow_mul_sum_konhauserY_eq_zero`,
  `PaperLib.Polynomial.integrableOn_konhauserZ_mul_konhauserY`,
  `PaperLib.Polynomial.integral_konhauserZ_mul_konhauserY`,
  `PaperLib.Polynomial.isBiorthogonalOn_konhauser`:
  half-line Gamma moments, partial-sum integrals, and biorthogonality.

## References

* J. D. E. Konhauser, *Some properties of biorthogonal polynomials*, J. Math. Anal. Appl. 11
  (1965), 242–260, `doi:10.1016/0022-247x(65)90085-5`.
* J. D. E. Konhauser, *Biorthogonal polynomials suggested by the Laguerre polynomials*,
  Pacific J. Math. 21 (1967), no. 2, 303–314, `doi:10.2140/pjm.1967.21.303`.
* L. Carlitz, *A note on certain biorthogonal polynomials*, Pacific J. Math. 24 (1968), no. 3,
  425–430, `doi:10.2140/pjm.1968.24.425`.
* G. Szegő, *Orthogonal Polynomials*, AMS Colloq. Publ. 23, 1939, `doi:10.1090/coll/023`.
* M. E. H. Ismail, *Classical and Quantum Orthogonal Polynomials in One Variable*, Cambridge Univ.
  Press, 2005, `doi:10.1017/cbo9781107325982`.
-/

public section

noncomputable section

open Finset MeasureTheory Polynomial
open scoped Nat Topology

namespace PaperLib.Polynomial

section BiorthogonalGeneral

/-- A pair of polynomial sequences `U, G : ℕ → ℝ[X]` is **biorthogonal** on a set `S ⊆ ℝ` with
respect to the weight `w : ℝ → ℝ` and measure `μ` if every weighted product `w * U s * G n` is
`μ`-integrable on `S`, all off-diagonal integrals (`s ≠ n`) vanish, and all diagonal integrals
(`s = n`) are nonzero. -/
@[expose]
def IsBiorthogonalOn (μ : Measure ℝ) (S : Set ℝ) (w : ℝ → ℝ) (U G : ℕ → ℝ[X]) : Prop :=
  ∀ s n : ℕ,
    IntegrableOn (fun x ↦ w x * (U s).eval x * (G n).eval x) S μ ∧
      (s ≠ n → ∫ x in S, w x * (U s).eval x * (G n).eval x ∂μ = 0) ∧
      (s = n → ∫ x in S, w x * (U s).eval x * (G n).eval x ∂μ ≠ 0)

/-- Characterization of `PaperLib.Polynomial.IsBiorthogonalOn` as a logical equivalence. -/
theorem isBiorthogonalOn_iff (μ : Measure ℝ) (S : Set ℝ) (w : ℝ → ℝ) (U G : ℕ → ℝ[X]) :
    IsBiorthogonalOn μ S w U G ↔
      ∀ s n : ℕ, IntegrableOn (fun x ↦ w x * (U s).eval x * (G n).eval x) S μ ∧
        (s ≠ n → ∫ x in S, w x * (U s).eval x * (G n).eval x ∂μ = 0) ∧
        (s = n → ∫ x in S, w x * (U s).eval x * (G n).eval x ∂μ ≠ 0) := Iff.rfl

private lemma coeff_ne_zero_of_degree_eq {K : Type*} [Semiring K]
    {P : K[X]} {d : ℕ} (hP : P.degree = d) : P.coeff d ≠ 0 := by
  have hne : P ≠ 0 := fun h0 ↦ by simp [h0] at hP
  rw [← natDegree_eq_of_degree_eq_some hP]
  exact leadingCoeff_ne_zero.mpr hne

private lemma exists_eq_sum_of_degree_eq {K : Type*} [Field K]
    {p : ℕ → K[X]} (hp : ∀ k, (p k).degree = k) :
    ∀ (d : ℕ) (P : K[X]), P.degree ≤ d →
      ∃ c : ℕ → K, P = ∑ k ∈ range (d + 1), C (c k) * p k ∧
        P.coeff d = c d * (p d).coeff d := by
  intro d
  induction d with
  | zero =>
    intro P hP
    have hp0_ne : (p 0).coeff 0 ≠ 0 := coeff_ne_zero_of_degree_eq (hp 0)
    refine ⟨fun _ ↦ P.coeff 0 / (p 0).coeff 0, ?_, (div_mul_cancel₀ _ hp0_ne).symm⟩
    rw [range_one, sum_singleton]
    conv_rhs => enter [2]; rw [eq_C_of_degree_le_zero (hp 0).le]
    rw [← C_mul, div_mul_cancel₀ _ hp0_ne, ← eq_C_of_degree_le_zero hP]
  | succ d ih =>
    intro P hP
    have hpd_ne : (p (d + 1)).coeff (d + 1) ≠ 0 := coeff_ne_zero_of_degree_eq (hp (d + 1))
    set a := P.coeff (d + 1) / (p (d + 1)).coeff (d + 1)
    set R := P - C a * p (d + 1)
    have hR_le_succ : R.degree ≤ ((d + 1 : ℕ) : WithBot ℕ) :=
      (degree_sub_le _ _).trans <| max_le hP <|
        (degree_mul_le _ _).trans ((add_le_add degree_C_le (hp (d + 1)).le).trans (by simp))
    have hR_coeff : R.coeff (d + 1) = 0 := by
      simp only [R, coeff_sub, coeff_C_mul, a, div_mul_cancel₀ _ hpd_ne, sub_self]
    have hR_le : R.degree ≤ (d : WithBot ℕ) := by
      rcases eq_or_ne R 0 with hR0 | hRne
      · simp [hR0]
      · have hR_nat_le : R.natDegree ≤ d + 1 := natDegree_le_of_degree_le hR_le_succ
        have hR_nat_ne : R.natDegree ≠ d + 1 := fun heq ↦
          leadingCoeff_ne_zero.mpr hRne (by rw [leadingCoeff, heq, hR_coeff])
        rw [degree_eq_natDegree hRne]
        exact WithBot.coe_le_coe.mpr (Nat.lt_succ_iff.mp (lt_of_le_of_ne hR_nat_le hR_nat_ne))
    obtain ⟨c', hR_sum, _⟩ := ih R hR_le
    refine ⟨fun k ↦ if k = d + 1 then a else c' k, ?_, by simp [a, div_mul_cancel₀ _ hpd_ne]⟩
    rw [sum_range_succ]
    dsimp only
    rw [ite_eq_left rfl,
      show ∑ k ∈ range (d + 1), C (if k = d + 1 then a else c' k) * p k =
          ∑ k ∈ range (d + 1), C (c' k) * p k from
        sum_congr rfl fun k hk ↦ by rw [ite_eq_right (mem_range.mp hk).ne],
      ← hR_sum]
    simp [R]

private lemma integrableOn_comp_mul_comp {μ : Measure ℝ} {S : Set ℝ} {w : ℝ → ℝ}
    {u g : ℝ[X]}
    (hmom : ∀ i j : ℕ, IntegrableOn (fun x ↦ w x * (u.eval x) ^ i * (g.eval x) ^ j) S μ)
    (A B : ℝ[X]) :
    IntegrableOn (fun x ↦ w x * (A.comp u).eval x * (B.comp g).eval x) S μ := by
  have hsum : IntegrableOn
      (fun x ↦ ∑ i ∈ range (A.natDegree + 1), ∑ j ∈ range (B.natDegree + 1),
        (A.coeff i * B.coeff j) * (w x * (u.eval x) ^ i * (g.eval x) ^ j)) S μ :=
    integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ (hmom i j).const_mul _
  refine Integrable.congr hsum (Filter.Eventually.of_forall fun x ↦ ?_)
  change ∑ i ∈ range (A.natDegree + 1), ∑ j ∈ range (B.natDegree + 1),
      (A.coeff i * B.coeff j) * (w x * (u.eval x) ^ i * (g.eval x) ^ j) =
    w x * (A.comp u).eval x * (B.comp g).eval x
  rw [eval_comp, eval_comp, eval_eq_sum_range (p := A), eval_eq_sum_range (p := B)]
  simp_rw [mul_sum, sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ by ring

private lemma integral_sum_left_mul {μ : Measure ℝ} {S : Set ℝ} {w : ℝ → ℝ}
    (n : ℕ) (c : ℕ → ℝ) (f : ℕ → ℝ → ℝ) (h : ℝ → ℝ)
    (hint : ∀ k ∈ range n, IntegrableOn (fun x ↦ w x * f k x * h x) S μ) :
    ∫ x in S, w x * (∑ k ∈ range n, c k * f k x) * h x ∂μ =
      ∑ k ∈ range n, c k * ∫ x in S, w x * f k x * h x ∂μ := by
  rw [show (fun x ↦ w x * (∑ k ∈ range n, c k * f k x) * h x) =
      fun x ↦ ∑ k ∈ range n, c k * (w x * f k x * h x) from by
        ext x; rw [mul_sum, sum_mul]; exact sum_congr rfl fun k _ ↦ by ring,
    integral_finsetSum _ fun k hk ↦ (hint k hk).const_mul (c k)]
  exact sum_congr rfl fun k _ ↦ integral_const_mul _ _

private lemma integral_sum_right_mul {μ : Measure ℝ} {S : Set ℝ} {w : ℝ → ℝ}
    (n : ℕ) (c : ℕ → ℝ) (f : ℝ → ℝ) (g : ℕ → ℝ → ℝ)
    (hint : ∀ k ∈ range n, IntegrableOn (fun x ↦ w x * f x * g k x) S μ) :
    ∫ x in S, w x * f x * (∑ k ∈ range n, c k * g k x) ∂μ =
      ∑ k ∈ range n, c k * ∫ x in S, w x * f x * g k x ∂μ := by
  rw [show (fun x ↦ w x * f x * (∑ k ∈ range n, c k * g k x)) =
      fun x ↦ ∑ k ∈ range n, c k * (w x * f x * g k x) from by
        ext x; rw [mul_sum]; exact sum_congr rfl fun k _ ↦ by ring,
    integral_finsetSum _ fun k hk ↦ (hint k hk).const_mul (c k)]
  exact sum_congr rfl fun k _ ↦ integral_const_mul _ _

private lemma pow_eval_eq_sum_comp {p : ℕ → ℝ[X]} (hp : ∀ k, (p k).degree = k)
    (u : ℝ[X]) (k : ℕ) :
    ∃ c : ℕ → ℝ, (∀ x, (u.eval x) ^ k = ∑ s ∈ range (k + 1), c s * ((p s).comp u).eval x) ∧
      c k ≠ 0 := by
  obtain ⟨c, hc_eq, hc_top⟩ := exists_eq_sum_of_degree_eq hp k (X ^ k) (degree_X_pow_le k)
  refine ⟨c, fun x ↦ by simpa [eval_finsetSum, ← eval_comp] using congrArg (eval (u.eval x)) hc_eq,
    fun hz ↦ ?_⟩
  rw [coeff_X_pow_self, hz, zero_mul] at hc_top
  exact one_ne_zero hc_top

/-- **Konhauser's characterization of univariate biorthogonality (1965)**:
for polynomial sequences `p s` and `q n` of exact degrees `s` and `n` in basic polynomials
`u` and `g`, biorthogonality of `((p s).comp u)` and `((q n).comp g)` on `S` with respect to
`w` and `μ` holds if and only if `(q n).comp g` is orthogonal to `u ^ k` for `k < n` and has
nonzero `u ^ n`-moment, and symmetrically `(p s).comp u` is orthogonal to `g ^ k` for `k < s`
and has nonzero `g ^ s`-moment. -/
theorem isBiorthogonalOn_iff_basic_pow {μ : Measure ℝ} {S : Set ℝ} {w : ℝ → ℝ}
    {u g : ℝ[X]} {p q : ℕ → ℝ[X]}
    (hp : ∀ s, (p s).degree = s) (hq : ∀ n, (q n).degree = n)
    (hmom : ∀ i j : ℕ, IntegrableOn (fun x ↦ w x * (u.eval x) ^ i * (g.eval x) ^ j) S μ) :
    IsBiorthogonalOn μ S w (fun s ↦ (p s).comp u) (fun n ↦ (q n).comp g) ↔
      (∀ n k : ℕ,
        (k < n → ∫ x in S, w x * (u.eval x) ^ k * ((q n).comp g).eval x ∂μ = 0) ∧
        (∫ x in S, w x * (u.eval x) ^ n * ((q n).comp g).eval x ∂μ ≠ 0)) ∧
      (∀ s k : ℕ,
        (k < s → ∫ x in S, w x * (g.eval x) ^ k * ((p s).comp u).eval x ∂μ = 0) ∧
        (∫ x in S, w x * (g.eval x) ^ s * ((p s).comp u).eval x ∂μ ≠ 0)) := by
  rw [isBiorthogonalOn_iff]
  constructor
  · intro hbio
    refine ⟨fun n k ↦ ⟨fun hkn ↦ ?_, ?_⟩, fun s k ↦ ⟨fun hks ↦ ?_, ?_⟩⟩
    · obtain ⟨c, hc, _⟩ := pow_eval_eq_sum_comp hp u k
      simp_rw [hc]; rw [integral_sum_left_mul _ _ _ _ fun s _ ↦ (hbio s n).1]
      refine sum_eq_zero fun s hs ↦ ?_
      rw [(hbio s n).2.1 ((mem_range.mp hs).trans_le (by omega)).ne, mul_zero]
    · obtain ⟨c, hc, hne⟩ := pow_eval_eq_sum_comp hp u n
      simp_rw [hc]
      rw [integral_sum_left_mul _ _ _ _ fun s _ ↦ (hbio s n).1, sum_range_succ, sum_eq_zero,
        zero_add]
      · exact mul_ne_zero hne ((hbio n n).2.2 rfl)
      · exact fun s hs ↦ by rw [(hbio s n).2.1 (mem_range.mp hs).ne, mul_zero]
    · obtain ⟨d, hd, _⟩ := pow_eval_eq_sum_comp hq g k
      simp_rw [hd]
      rw [show (fun x ↦ w x * (∑ n ∈ range (k + 1), d n * ((q n).comp g).eval x) *
            ((p s).comp u).eval x) =
          fun x ↦ w x * ((p s).comp u).eval x *
            (∑ n ∈ range (k + 1), d n * ((q n).comp g).eval x) by ext x; ring,
        integral_sum_right_mul _ _ _ _ fun n _ ↦ (hbio s n).1]
      exact sum_eq_zero fun n hn ↦ by
        rw [(hbio s n).2.1
          ((mem_range.mp hn).trans_le (Nat.le_of_lt_succ (Nat.succ_lt_succ hks))).ne', mul_zero]
    · obtain ⟨d, hd, hne⟩ := pow_eval_eq_sum_comp hq g s
      simp_rw [hd]
      rw [show (fun x ↦ w x * (∑ n ∈ range (s + 1), d n * ((q n).comp g).eval x) *
            ((p s).comp u).eval x) =
          fun x ↦ w x * ((p s).comp u).eval x *
            (∑ n ∈ range (s + 1), d n * ((q n).comp g).eval x) by ext x; ring,
        integral_sum_right_mul _ _ _ _ fun n _ ↦ (hbio s n).1, sum_range_succ, sum_eq_zero,
        zero_add]
      · exact mul_ne_zero hne ((hbio s s).2.2 rfl)
      · exact fun n hn ↦ by rw [(hbio s n).2.1 (mem_range.mp hn).ne', mul_zero]
  · rintro ⟨hu, hg⟩ s n
    have hps : ∀ x, ((p s).comp u).eval x =
        ∑ k ∈ range (s + 1), (p s).coeff k * (u.eval x) ^ k := fun x ↦ by
      rw [eval_comp, eval_eq_sum_range (p := p s), natDegree_eq_of_degree_eq_some (hp s)]
    refine ⟨integrableOn_comp_mul_comp hmom (p s) (q n), fun hsn ↦ ?_, ?_⟩
    · rcases lt_or_gt_of_ne hsn with hlt | hgt
      · simp_rw [hps]
        rw [integral_sum_left_mul _ _ _ _ fun k _ ↦ by
          simpa [eval_comp] using integrableOn_comp_mul_comp hmom (X ^ k) (q n)]
        exact sum_eq_zero fun k hk ↦ by
          rw [(hu n k).1 ((Nat.lt_succ_iff.mp (mem_range.mp hk)).trans_lt hlt), mul_zero]
      · have hqn : ∀ x, ((q n).comp g).eval x =
            ∑ k ∈ range (n + 1), (q n).coeff k * (g.eval x) ^ k := fun x ↦ by
          rw [eval_comp, eval_eq_sum_range (p := q n), natDegree_eq_of_degree_eq_some (hq n)]
        simp_rw [hqn]
        rw [integral_sum_right_mul _ _ _ _ fun k _ ↦ by
          simpa [eval_comp, mul_assoc] using integrableOn_comp_mul_comp hmom (p s) (X ^ k)]
        refine sum_eq_zero fun k hk ↦ ?_
        rw [show (fun x ↦ w x * ((p s).comp u).eval x * (g.eval x) ^ k) =
            fun x ↦ w x * (g.eval x) ^ k * ((p s).comp u).eval x by ext x; ring,
          (hg s k).1 ((Nat.lt_succ_iff.mp (mem_range.mp hk)).trans_lt hgt), mul_zero]
    · rintro rfl
      simp_rw [hps]
      rw [integral_sum_left_mul _ _ _ _ fun k _ ↦ by
        simpa [eval_comp] using integrableOn_comp_mul_comp hmom (X ^ k) (q s),
        sum_range_succ, sum_eq_zero, zero_add]
      · exact mul_ne_zero (coeff_ne_zero_of_degree_eq (hp s)) (hu s s).2
      · exact fun k hk ↦ by rw [(hu s k).1 (mem_range.mp hk), mul_zero]

/-- Open bounded interval `(d₁, d₂)` specialization of
`PaperLib.Polynomial.isBiorthogonalOn_iff_basic_pow` with respect to Lebesgue measure. -/
theorem isBiorthogonalOn_Ioo_iff_basic_pow {d₁ d₂ : ℝ} {w : ℝ → ℝ}
    {u g : ℝ[X]} {p q : ℕ → ℝ[X]}
    (hp : ∀ s, (p s).degree = s) (hq : ∀ n, (q n).degree = n)
    (hmom : ∀ i j : ℕ, IntegrableOn (fun x ↦ w x * (u.eval x) ^ i * (g.eval x) ^ j)
      (Set.Ioo d₁ d₂)) :
    IsBiorthogonalOn volume (Set.Ioo d₁ d₂) w (fun s ↦ (p s).comp u) (fun n ↦ (q n).comp g) ↔
      (∀ n k : ℕ,
        (k < n → ∫ x in Set.Ioo d₁ d₂, w x * (u.eval x) ^ k * ((q n).comp g).eval x = 0) ∧
        (∫ x in Set.Ioo d₁ d₂, w x * (u.eval x) ^ n * ((q n).comp g).eval x ≠ 0)) ∧
      (∀ s k : ℕ,
        (k < s → ∫ x in Set.Ioo d₁ d₂, w x * (g.eval x) ^ k * ((p s).comp u).eval x = 0) ∧
        (∫ x in Set.Ioo d₁ d₂, w x * (g.eval x) ^ s * ((p s).comp u).eval x ≠ 0)) :=
  isBiorthogonalOn_iff_basic_pow hp hq hmom

/-- Open half-line `(d₁, ∞)` specialization of `PaperLib.Polynomial.isBiorthogonalOn_iff_basic_pow`
with respect to Lebesgue measure. -/
theorem isBiorthogonalOn_Ioi_iff_basic_pow {d₁ : ℝ} {w : ℝ → ℝ}
    {u g : ℝ[X]} {p q : ℕ → ℝ[X]}
    (hp : ∀ s, (p s).degree = s) (hq : ∀ n, (q n).degree = n)
    (hmom : ∀ i j : ℕ, IntegrableOn (fun x ↦ w x * (u.eval x) ^ i * (g.eval x) ^ j)
      (Set.Ioi d₁)) :
    IsBiorthogonalOn volume (Set.Ioi d₁) w (fun s ↦ (p s).comp u) (fun n ↦ (q n).comp g) ↔
      (∀ n k : ℕ,
        (k < n → ∫ x in Set.Ioi d₁, w x * (u.eval x) ^ k * ((q n).comp g).eval x = 0) ∧
        (∫ x in Set.Ioi d₁, w x * (u.eval x) ^ n * ((q n).comp g).eval x ≠ 0)) ∧
      (∀ s k : ℕ,
        (k < s → ∫ x in Set.Ioi d₁, w x * (g.eval x) ^ k * ((p s).comp u).eval x = 0) ∧
        (∫ x in Set.Ioi d₁, w x * (g.eval x) ^ s * ((p s).comp u).eval x ≠ 0)) :=
  isBiorthogonalOn_iff_basic_pow hp hq hmom

end BiorthogonalGeneral

section NewtonInterpolation

private noncomputable def choosePoly (K : Type*) [Field K] (k : ℕ) : K[X] :=
  C (1 / (k ! : K)) * descPochhammer K k

private lemma degree_choosePoly (K : Type*) [Field K] [CharZero K] (k : ℕ) :
    (choosePoly K k).degree = k := by
  have hk_ne : 1 / (k ! : K) ≠ 0 :=
    div_ne_zero one_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k))
  rw [choosePoly, degree_C_mul hk_ne, degree_eq_natDegree (monic_descPochhammer K k).ne_zero,
    descPochhammer_natDegree]

private lemma eval_natCast_choosePoly (K : Type*) [Field K] [CharZero K] (k l : ℕ) :
    (choosePoly K k).eval (l : K) = Ring.choose (l : K) k := by
  rw [choosePoly, eval_mul, eval_C, one_div, inv_mul_eq_div,
    ← Nat.cast_choose_eq_descPochhammer_div, Ring.choose_natCast]

private lemma eval_neg_choosePoly (K : Type*) [Field K] (k : ℕ) (z : K) :
    (choosePoly K k).eval (-z) = (-1 : K) ^ k * (ascPochhammer K k).eval z / (k ! : K) := by
  rw [choosePoly, eval_mul, eval_C, one_div, inv_mul_eq_div]
  have h := ascPochhammer_eval_neg_eq_descPochhammer K (-z) k
  rw [neg_neg] at h
  rw [show (descPochhammer K k).eval (-z) = (-1 : K) ^ k * (ascPochhammer K k).eval z by
    rw [h, ← mul_assoc, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul]]

private lemma alternating_sum_choose_nat {K : Type*} [CommRing K] (n : ℕ) :
    ∑ j ∈ range (n + 1), (-1 : K) ^ j * (n.choose j : K) = if n = 0 then 1 else 0 := by
  cases n with
  | zero => simp
  | succ m =>
    have h := add_pow (-1 : K) (1 : K) (m + 1)
    rw [neg_add_cancel, zero_pow (Nat.succ_ne_zero m)] at h
    rw [ite_eq_right (Nat.succ_ne_zero m), h]
    exact sum_congr rfl fun j _ ↦ by rw [one_pow, mul_one, mul_comm, Nat.cast_comm]

/-- Alternating binomial orthogonality against `Ring.choose (l : K) k` over any
characteristic-zero field `K`:
`∑ l ∈ range (m + 1), (-1) ^ l * m.choose l * Ring.choose (l : K) k` equals `(-1) ^ k` if
`m = k` and `0` otherwise. -/
theorem sum_alternating_choose_mul_ring_choose {K : Type*} [Field K] [CharZero K] (m k : ℕ) :
    ∑ l ∈ range (m + 1), (-1 : K) ^ l * (m.choose l : K) * Ring.choose (l : K) k =
      if m = k then (-1 : K) ^ k else 0 := by
  simp_rw [Ring.choose_natCast]
  by_cases hmk : m < k
  · rw [ite_eq_right hmk.ne]
    exact sum_eq_zero fun l hl ↦ by
      rw [Nat.choose_eq_zero_of_lt ((Nat.lt_succ_iff.mp (mem_range.mp hl)).trans_lt hmk),
        Nat.cast_zero, mul_zero]
  · have hkm : k ≤ m := Nat.le_of_not_lt hmk
    have hsplit : ∑ l ∈ range (m + 1), (-1 : K) ^ l * (m.choose l : K) * (l.choose k : K) =
        (-1 : K) ^ k * (m.choose k : K) *
          ∑ j ∈ range (m - k + 1), (-1 : K) ^ j * ((m - k).choose j : K) := by
      have harg : m + 1 = k + (m - k + 1) := by omega
      rw [harg, sum_range_add,
        show ∑ l ∈ range k, (-1 : K) ^ l * (m.choose l : K) * (l.choose k : K) = 0 from
          sum_eq_zero fun l hl ↦ by
            rw [Nat.choose_eq_zero_of_lt (mem_range.mp hl), Nat.cast_zero, mul_zero],
        zero_add, mul_sum]
      refine sum_congr rfl fun j _ ↦ ?_
      have hmul : (m.choose (k + j) : K) * ((k + j).choose k : K) =
          (m.choose k : K) * ((m - k).choose j : K) := by
        exact_mod_cast by
          simpa [Nat.add_sub_cancel_left] using Nat.choose_mul (n := m) (Nat.le_add_right k j)
      rw [pow_add, mul_assoc ((-1 : K) ^ k * (-1 : K) ^ j), hmul]; ring
    rw [hsplit, alternating_sum_choose_nat]
    by_cases heq : m = k
    · subst heq; simp
    · rw [ite_eq_right (by omega : m - k ≠ 0), mul_zero, ite_eq_right heq]

/-- The `m`-th alternating forward difference of any polynomial `Q : K[X]` of degree strictly
less than `m` vanishes. -/
theorem sum_alternating_choose_eval_eq_zero_of_natDegree_lt {K : Type*} [Field K] [CharZero K]
    {Q : K[X]} {m : ℕ} (hQ : Q.natDegree < m) :
    ∑ l ∈ range (m + 1), (-1 : K) ^ l * (m.choose l : K) * Q.eval (l : K) = 0 := by
  rcases eq_or_ne Q 0 with rfl | hQne
  · simp
  have hQdeg : Q.degree ≤ ((m - 1 : ℕ) : WithBot ℕ) := by
    rw [degree_eq_natDegree hQne]; exact WithBot.coe_le_coe.mpr (Nat.le_pred_of_lt hQ)
  obtain ⟨c, hc_eq, _⟩ := exists_eq_sum_of_degree_eq (degree_choosePoly K) (m - 1) Q hQdeg
  rw [Nat.sub_add_cancel (Nat.one_le_of_lt hQ)] at hc_eq
  have hQ_eval : ∀ l : ℕ, Q.eval (l : K) = ∑ k ∈ range m, c k * Ring.choose (l : K) k :=
    fun l ↦ by simpa [eval_finsetSum, eval_natCast_choosePoly] using congrArg (eval (l : K)) hc_eq
  calc ∑ l ∈ range (m + 1), (-1 : K) ^ l * (m.choose l : K) * Q.eval (l : K)
      = ∑ k ∈ range m, c k * ∑ l ∈ range (m + 1),
          (-1 : K) ^ l * (m.choose l : K) * Ring.choose (l : K) k := by
        simp_rw [hQ_eval, mul_sum]; rw [sum_comm]
        exact sum_congr rfl fun k _ ↦ by
          rw [show ∑ l ∈ range (m + 1), (-1 : K) ^ l * (m.choose l : K) *
              (c k * Ring.choose (l : K) k) =
            ∑ l ∈ range (m + 1), c k * ((-1 : K) ^ l * (m.choose l : K) * Ring.choose (l : K) k)
              from sum_congr rfl fun l _ ↦ by ring, ← mul_sum]
    _ = 0 := sum_eq_zero fun k hk ↦ by
        rw [sum_alternating_choose_mul_ring_choose, ite_eq_right (mem_range.mp hk).ne', mul_zero]

/-- **Newton–Pochhammer interpolation formula** over any characteristic-zero field `K`:
for `Q : K[X]` with `Q.natDegree ≤ n` and `z : K`,
`∑ m ∈ range (n + 1), (ascPochhammer K m).eval z / m! * ∑ l ∈ range (m + 1), (-1)^l C(m,l) Q(l)`
equals `Q.eval (-z)`. -/
theorem sum_ascPochhammer_mul_alternating_eval {K : Type*} [Field K] [CharZero K]
    {Q : K[X]} {n : ℕ} (hQ : Q.natDegree ≤ n) (z : K) :
    ∑ m ∈ range (n + 1), (ascPochhammer K m).eval z / (m ! : K) *
        (∑ l ∈ range (m + 1), (-1 : K) ^ l * (m.choose l : K) * Q.eval (l : K)) =
      Q.eval (-z) := by
  obtain ⟨c, hc_eq, _⟩ :=
    exists_eq_sum_of_degree_eq (degree_choosePoly K) n Q (degree_le_of_natDegree_le hQ)
  have hQ_eval : ∀ l : ℕ, Q.eval (l : K) = ∑ k ∈ range (n + 1), c k * Ring.choose (l : K) k :=
    fun l ↦ by simpa [eval_finsetSum, eval_natCast_choosePoly] using congrArg (eval (l : K)) hc_eq
  have hQ_neg : Q.eval (-z) =
      ∑ k ∈ range (n + 1), c k * ((-1 : K) ^ k * (ascPochhammer K k).eval z / (k ! : K)) := by
    simpa [eval_finsetSum, eval_neg_choosePoly] using congrArg (eval (-z)) hc_eq
  calc ∑ m ∈ range (n + 1), (ascPochhammer K m).eval z / (m ! : K) *
          (∑ l ∈ range (m + 1), (-1 : K) ^ l * (m.choose l : K) * Q.eval (l : K))
      = ∑ m ∈ range (n + 1), ∑ k ∈ range (n + 1),
          c k * ((ascPochhammer K m).eval z / (m ! : K)) *
            (∑ l ∈ range (m + 1), (-1 : K) ^ l * (m.choose l : K) * Ring.choose (l : K) k) := by
        refine sum_congr rfl fun m _ ↦ ?_
        have hswap : ∑ l ∈ range (m + 1), (-1 : K) ^ l * (m.choose l : K) * Q.eval (l : K) =
            ∑ k ∈ range (n + 1), c k * ∑ l ∈ range (m + 1),
              (-1 : K) ^ l * (m.choose l : K) * Ring.choose (l : K) k := by
          simp_rw [hQ_eval, mul_sum]; rw [sum_comm]
          exact sum_congr rfl fun k _ ↦ by
            rw [show ∑ l ∈ range (m + 1), (-1 : K) ^ l * (m.choose l : K) *
                (c k * Ring.choose (l : K) k) =
              ∑ l ∈ range (m + 1), c k * ((-1 : K) ^ l * (m.choose l : K) * Ring.choose (l : K) k)
                from sum_congr rfl fun l _ ↦ by ring, ← mul_sum]
        rw [hswap, mul_sum]
        refine sum_congr rfl fun k _ ↦ ?_
        rw [show (ascPochhammer K m).eval z / (m ! : K) * (c k * ∑ l ∈ range (m + 1),
              (-1 : K) ^ l * (m.choose l : K) * Ring.choose (l : K) k) =
            c k * ((ascPochhammer K m).eval z / (m ! : K)) * ∑ l ∈ range (m + 1),
              (-1 : K) ^ l * (m.choose l : K) * Ring.choose (l : K) k by ring]
    _ = ∑ k ∈ range (n + 1), ∑ m ∈ range (n + 1),
          c k * ((ascPochhammer K m).eval z / (m ! : K)) * (if m = k then (-1 : K) ^ k else 0) := by
        rw [sum_comm]
        exact sum_congr rfl fun k _ ↦ sum_congr rfl fun m _ ↦ by
          rw [sum_alternating_choose_mul_ring_choose]
    _ = Q.eval (-z) := by
        rw [hQ_neg]
        refine sum_congr rfl fun k hk ↦ ?_
        rw [sum_eq_single k (fun m _ hmk ↦ by simp [hmk]) (fun hnot ↦ absurd hk hnot)]
        simp only [↓reduceIte]; ring

private lemma sum_alternating_choose_succ {K : Type*} [CommRing K] (m : ℕ) (f : ℕ → K) :
    ∑ l ∈ range (m + 2), (-1 : K) ^ l * ((m + 1).choose l : K) * f l =
      ∑ l ∈ range (m + 1), (-1 : K) ^ l * (m.choose l : K) * (f l - f (l + 1)) := by
  rw [sum_range_succ']
  have hpas : ∑ j ∈ range (m + 1),
        (-1 : K) ^ (j + 1) * ((m + 1).choose (j + 1) : K) * f (j + 1) =
      (∑ j ∈ range m, (-1 : K) ^ (j + 1) * (m.choose (j + 1) : K) * f (j + 1)) -
        ∑ j ∈ range (m + 1), (-1 : K) ^ j * (m.choose j : K) * f (j + 1) := by
    have hsplit : ∑ j ∈ range (m + 1),
          (-1 : K) ^ (j + 1) * ((m + 1).choose (j + 1) : K) * f (j + 1) =
        (∑ j ∈ range (m + 1), (-1 : K) ^ (j + 1) * (m.choose (j + 1) : K) * f (j + 1)) -
          ∑ j ∈ range (m + 1), (-1 : K) ^ j * (m.choose j : K) * f (j + 1) := by
      rw [sub_eq_add_neg, ← sum_neg_distrib, ← sum_add_distrib]
      exact sum_congr rfl fun j _ ↦ by rw [Nat.choose_succ_succ', Nat.cast_add, pow_succ]; ring
    rw [hsplit]; congr 1
    rw [sum_range_succ, Nat.choose_succ_self m, Nat.cast_zero, mul_zero, zero_mul, add_zero]
  rw [hpas, Nat.choose_zero_right, Nat.cast_one, pow_zero, one_mul, one_mul]
  have hfirst : f 0 + ∑ j ∈ range m, (-1 : K) ^ (j + 1) * (m.choose (j + 1) : K) * f (j + 1) =
      ∑ l ∈ range (m + 1), (-1 : K) ^ l * (m.choose l : K) * f l := by
    rw [sum_range_succ', add_comm]; simp
  rw [add_comm _ (f 0), ← add_sub_assoc, hfirst, sub_eq_add_neg, ← sum_neg_distrib,
    ← sum_add_distrib]
  exact sum_congr rfl fun l _ ↦ by ring

private lemma sum_alternating_choose_mul_ring_choose_add {K : Type*} [Field K] [CharZero K] :
    ∀ (m : ℕ) (a : K) (s : ℕ),
      ∑ l ∈ range (m + 1), (-1 : K) ^ l * (m.choose l : K) * Ring.choose (a + (l : K)) s =
        if m ≤ s then (-1 : K) ^ m * Ring.choose a (s - m) else 0
  | 0, a, s => by simp
  | m + 1, a, s => by
    rw [sum_alternating_choose_succ]
    cases s with
    | zero => simp
    | succ s' =>
      have hdiff : ∀ l : ℕ, Ring.choose (a + (l : K)) (s' + 1) -
          Ring.choose (a + ((l + 1 : ℕ) : K)) (s' + 1) = -Ring.choose (a + (l : K)) s' := by
        intro l
        have hpas := Ring.choose_succ_succ (a + (l : K)) s'
        rw [show a + ((l + 1 : ℕ) : K) = (a + (l : K)) + 1 by push_cast; ring, hpas]; ring
      simp_rw [hdiff, mul_neg, sum_neg_distrib, sum_alternating_choose_mul_ring_choose_add m a s']
      by_cases hm : m ≤ s'
      · have hm1 : m + 1 ≤ s' + 1 := Nat.succ_le_succ hm
        rw [ite_eq_left hm, ite_eq_left hm1, Nat.succ_sub_succ, pow_succ]; ring
      · rw [ite_eq_right hm, ite_eq_right (by omega : ¬ m + 1 ≤ s' + 1), neg_zero]

end NewtonInterpolation

section KonhauserDefs

/-- The **first Konhauser biorthogonal polynomial** $Z_s^{(\chi)}(w; \upsilon) \in \mathbb{R}[X]$
defined by
`Z_s^{(χ)}(w; υ) = (Γ(υ s + χ + 1) / s!) * ∑ l ≤ s, (-1)^l C(s, l) / Γ(υ l + χ + 1) * w^(υ l)`. -/
@[expose] def konhauserZ (χ : ℝ) (υ s : ℕ) : ℝ[X] :=
  C (Real.Gamma ((υ * s : ℕ) + χ + 1) / (s ! : ℝ)) *
    ∑ l ∈ range (s + 1),
      C ((-1 : ℝ) ^ l * (s.choose l : ℝ) / Real.Gamma ((υ * l : ℕ) + χ + 1)) * X ^ (υ * l)

/-- The **basic polynomial** underlying `PaperLib.Polynomial.konhauserZ`, satisfying
`(konhauserZBasic χ υ s).comp (X ^ υ) = konhauserZ χ υ s`. -/
@[expose] def konhauserZBasic (χ : ℝ) (υ s : ℕ) : ℝ[X] :=
  C (Real.Gamma ((υ * s : ℕ) + χ + 1) / (s ! : ℝ)) *
    ∑ l ∈ range (s + 1),
      C ((-1 : ℝ) ^ l * (s.choose l : ℝ) / Real.Gamma ((υ * l : ℕ) + χ + 1)) * X ^ l

/-- The **second Konhauser biorthogonal polynomial** $Y_s^{(\chi)}(w; \upsilon) \in \mathbb{R}[X]$
defined by
`Y_s^{(χ)}(w; υ) = (1 / s!) * ∑ m ≤ s, (1 / m!) * ∑ l ≤ m, (-1)^l C(m, l) ((χ + l + 1)/υ)_s w^m`. -/
@[expose] def konhauserY (χ : ℝ) (υ s : ℕ) : ℝ[X] :=
  C (1 / (s ! : ℝ)) *
    ∑ m ∈ range (s + 1),
      C (1 / (m ! : ℝ) * ∑ l ∈ range (m + 1),
        (-1 : ℝ) ^ l * (m.choose l : ℝ) *
          (ascPochhammer ℝ s).eval ((χ + (l : ℝ) + 1) / (υ : ℝ))) * X ^ m

/-- Composition of `konhauserZBasic χ υ s` with `X ^ υ` recovers `konhauserZ χ υ s`. -/
@[simp]
theorem konhauserZBasic_comp_X_pow (χ : ℝ) (υ s : ℕ) :
    (konhauserZBasic χ υ s).comp (X ^ υ) = konhauserZ χ υ s := by
  rw [konhauserZBasic, konhauserZ, mul_comp, C_comp, _root_.Polynomial.sum_comp]
  congr 1; exact sum_congr rfl fun l _ ↦ by rw [mul_comp, C_comp, pow_comp, X_comp, ← pow_mul]

/-- Closed-form `l`-th coefficient of `konhauserZBasic χ υ s`. -/
@[simp, grind =]
theorem coeff_konhauserZBasic (χ : ℝ) (υ s l : ℕ) :
    (konhauserZBasic χ υ s).coeff l =
      if l ≤ s then
        Real.Gamma ((υ * s : ℕ) + χ + 1) / (s ! : ℝ) *
          ((-1 : ℝ) ^ l * (s.choose l : ℝ) / Real.Gamma ((υ * l : ℕ) + χ + 1))
      else 0 := by
  rw [konhauserZBasic, coeff_C_mul, finsetSum_coeff]
  simp_rw [coeff_C_mul_X_pow]
  by_cases hl : l ≤ s
  · rw [ite_eq_left hl, sum_eq_single l (fun j _ hjl ↦ by simp [hjl.symm])
      (fun hnot ↦ absurd (mem_range.mpr (Nat.lt_succ_of_le hl)) hnot)]; simp
  · rw [ite_eq_right hl, sum_eq_zero fun j hj ↦ ite_eq_right (by have := mem_range.mp hj; omega),
      mul_zero]

/-- Closed-form `m`-th coefficient of `konhauserY χ υ s`. -/
@[simp, grind =]
theorem coeff_konhauserY (χ : ℝ) (υ s m : ℕ) :
    (konhauserY χ υ s).coeff m =
      if m ≤ s then
        1 / (s ! : ℝ) * (1 / (m ! : ℝ) * ∑ l ∈ range (m + 1),
          (-1 : ℝ) ^ l * (m.choose l : ℝ) *
            (ascPochhammer ℝ s).eval ((χ + (l : ℝ) + 1) / (υ : ℝ)))
      else 0 := by
  rw [konhauserY, coeff_C_mul, finsetSum_coeff]
  simp_rw [coeff_C_mul_X_pow]
  by_cases hm : m ≤ s
  · rw [ite_eq_left hm, sum_eq_single m (fun j _ hjm ↦ by simp [hjm.symm])
      (fun hnot ↦ absurd (mem_range.mpr (Nat.lt_succ_of_le hm)) hnot)]; simp
  · rw [ite_eq_right hm, sum_eq_zero fun j hj ↦ ite_eq_right (by have := mem_range.mp hj; omega),
      mul_zero]

/-- Pointwise evaluation formula for `PaperLib.Polynomial.konhauserZ`. -/
theorem eval_konhauserZ (χ : ℝ) (υ s : ℕ) (w : ℝ) :
    (konhauserZ χ υ s).eval w =
      Real.Gamma ((υ * s : ℕ) + χ + 1) / (s ! : ℝ) *
        ∑ l ∈ range (s + 1),
          (-1 : ℝ) ^ l * (s.choose l : ℝ) * w ^ (υ * l) / Real.Gamma ((υ * l : ℕ) + χ + 1) := by
  rw [konhauserZ, eval_mul, eval_C, eval_finsetSum]; congr 1
  exact sum_congr rfl fun l _ ↦ by simp only [eval_mul, eval_C, eval_pow, eval_X]; ring

/-- Pointwise evaluation formula for `PaperLib.Polynomial.konhauserY`. -/
theorem eval_konhauserY (χ : ℝ) (υ s : ℕ) (w : ℝ) :
    (konhauserY χ υ s).eval w =
      1 / (s ! : ℝ) *
        ∑ m ∈ range (s + 1), (w ^ m / (m ! : ℝ)) *
          ∑ l ∈ range (m + 1), (-1 : ℝ) ^ l * (m.choose l : ℝ) *
            (ascPochhammer ℝ s).eval ((χ + (l : ℝ) + 1) / (υ : ℝ)) := by
  rw [konhauserY, eval_mul, eval_C, eval_finsetSum]; congr 1
  exact sum_congr rfl fun m _ ↦ by simp only [eval_mul, eval_C, eval_pow, eval_X]; ring

/-- The degree-zero second Konhauser polynomial is `1`. -/
@[simp, grind =]
theorem konhauserY_zero_right (χ : ℝ) (υ : ℕ) : konhauserY χ υ 0 = 1 := by
  rw [konhauserY, range_one, sum_singleton, range_one, sum_singleton]; simp

/-- For `-1 < χ`, the degree-zero first Konhauser polynomial is `1`. -/
theorem konhauserZ_zero_right {χ : ℝ} (hχ : -1 < χ) (υ : ℕ) : konhauserZ χ υ 0 = 1 := by
  have hΓ : Real.Gamma (χ + 1) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  rw [konhauserZ, range_one, sum_singleton]
  simp only [Nat.mul_zero, Nat.cast_zero, zero_add, Nat.factorial_zero, Nat.cast_one, div_one,
    pow_zero, Nat.choose_zero_right, mul_one, ← C_mul]
  rw [mul_div_cancel₀ _ hΓ, C_1]

/-- For `-1 < χ`, `konhauserZBasic χ υ s` has exact degree `s` in `WithBot ℕ`. -/
theorem degree_konhauserZBasic {χ : ℝ} (hχ : -1 < χ) (υ s : ℕ) :
    (konhauserZBasic χ υ s).degree = s := by
  refine le_antisymm ?_ (le_degree_of_ne_zero ?_)
  · rw [degree_le_iff_coeff_zero]
    intro l hl
    norm_cast at hl
    rw [coeff_konhauserZBasic, ite_eq_right (not_le.mpr hl)]
  · rw [coeff_konhauserZBasic, ite_eq_left le_rfl, Nat.choose_self, Nat.cast_one, mul_one]
    have hΓ : Real.Gamma ((υ * s : ℕ) + χ + 1) ≠ 0 :=
      (Real.Gamma_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) (υ * s)])).ne'
    have hfac : (s ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero s)
    rw [div_mul_div_comm, mul_comm (Real.Gamma _), ← div_mul_div_comm, div_self hΓ, mul_one]
    exact div_ne_zero (pow_ne_zero _ (by norm_num)) hfac

/-- For `-1 < χ`, `konhauserZBasic χ υ s` has natural degree `s`. -/
theorem natDegree_konhauserZBasic {χ : ℝ} (hχ : -1 < χ) (υ s : ℕ) :
    (konhauserZBasic χ υ s).natDegree = s :=
  natDegree_eq_of_degree_eq_some (degree_konhauserZBasic hχ υ s)

/-- For `-1 < χ`, `konhauserZBasic χ υ s` has leading coefficient `(-1) ^ s / s!`. -/
theorem leadingCoeff_konhauserZBasic {χ : ℝ} (hχ : -1 < χ) (υ s : ℕ) :
    (konhauserZBasic χ υ s).leadingCoeff = (-1 : ℝ) ^ s / (s ! : ℝ) := by
  rw [leadingCoeff, natDegree_konhauserZBasic hχ υ s, coeff_konhauserZBasic, ite_eq_left le_rfl,
    Nat.choose_self, Nat.cast_one, mul_one]
  have hΓ : Real.Gamma ((υ * s : ℕ) + χ + 1) ≠ 0 :=
    (Real.Gamma_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) (υ * s)])).ne'
  rw [div_mul_div_comm, mul_comm (Real.Gamma _), ← div_mul_div_comm, div_self hΓ, mul_one]

/-- For `-1 < χ` and `1 ≤ υ`, `konhauserZ χ υ s` has exact degree `υ * s` in `WithBot ℕ`. -/
theorem degree_konhauserZ {χ : ℝ} (hχ : -1 < χ) {υ : ℕ} (hυ : 1 ≤ υ) (s : ℕ) :
    (konhauserZ χ υ s).degree = (υ * s : ℕ) := by
  have hdegX : (0 : WithBot ℕ) < (X ^ υ : ℝ[X]).degree := by rw [degree_X_pow]; exact_mod_cast hυ
  rw [← konhauserZBasic_comp_X_pow, degree_comp hdegX, degree_konhauserZBasic hχ υ s,
    degree_X_pow, ← Nat.cast_mul, mul_comm s υ]

/-- For `-1 < χ` and `1 ≤ υ`, `konhauserZ χ υ s` has natural degree `υ * s`. -/
theorem natDegree_konhauserZ {χ : ℝ} (hχ : -1 < χ) {υ : ℕ} (hυ : 1 ≤ υ) (s : ℕ) :
    (konhauserZ χ υ s).natDegree = υ * s :=
  natDegree_eq_of_degree_eq_some (degree_konhauserZ hχ hυ s)

/-- For `-1 < χ` and `1 ≤ υ`, `konhauserZ χ υ s` has leading coefficient `(-1) ^ s / s!`. -/
theorem leadingCoeff_konhauserZ {χ : ℝ} (hχ : -1 < χ) {υ : ℕ} (hυ : 1 ≤ υ) (s : ℕ) :
    (konhauserZ χ υ s).leadingCoeff = (-1 : ℝ) ^ s / (s ! : ℝ) := by
  rw [← konhauserZBasic_comp_X_pow, leadingCoeff_comp (by rw [natDegree_X_pow]; omega),
    (monic_X_pow υ).leadingCoeff, one_pow, mul_one, leadingCoeff_konhauserZBasic hχ υ s]

private lemma coeff_konhauserY_self {υ : ℕ} (hυ : 1 ≤ υ) (χ : ℝ) (s : ℕ) :
    (konhauserY χ υ s).coeff s = (-1 : ℝ) ^ s / ((s ! : ℝ) * (υ : ℝ) ^ s) := by
  cases s with
  | zero => simp
  | succ k =>
    rw [coeff_konhauserY, ite_eq_left le_rfl]
    let L : ℝ[X] := C (1 / (υ : ℝ)) * X + C ((χ + 1) / (υ : ℝ))
    let Q : ℝ[X] := (ascPochhammer ℝ (k + 1)).comp L
    have hυ_ne : (υ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hL_ne : 1 / (υ : ℝ) ≠ 0 := div_ne_zero one_ne_zero hυ_ne
    have hL_deg : L.natDegree = 1 := by
      rw [natDegree_add_C, natDegree_C_mul_X _ hL_ne]
    have hL_lc : L.leadingCoeff = 1 / (υ : ℝ) := by
      have hCdeg : (C ((χ + 1) / (υ : ℝ))).degree < (C (1 / (υ : ℝ)) * X).degree := by
        rw [degree_C_mul_X hL_ne]; exact degree_C_le.trans_lt (by simp)
      rw [show L = C ((χ + 1) / (υ : ℝ)) + C (1 / (υ : ℝ)) * X from add_comm _ _,
        leadingCoeff_add_of_degree_lt hCdeg, leadingCoeff_C_mul_X]
    have hQ_nat : Q.natDegree = k + 1 := by simp [Q, natDegree_comp, hL_deg]
    have hQ_lc : Q.leadingCoeff = (1 / (υ : ℝ)) ^ (k + 1) := by
      simp [Q, leadingCoeff_comp (by rw [hL_deg]; omega),
        (monic_ascPochhammer ℝ (k + 1)).leadingCoeff, hL_lc]
    let R : ℝ[X] := Q - C (Q.leadingCoeff * ((k + 1)! : ℝ)) * choosePoly ℝ (k + 1)
    have hch_nat : (choosePoly ℝ (k + 1)).natDegree = k + 1 :=
      natDegree_eq_of_degree_eq_some (degree_choosePoly ℝ (k + 1))
    have hfac : ((k + 1)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (k + 1))
    have hch_lc : (choosePoly ℝ (k + 1)).coeff (k + 1) = 1 / ((k + 1)! : ℝ) := by
      have hm : (descPochhammer ℝ (k + 1)).coeff (k + 1) = 1 := by
        simpa only [descPochhammer_natDegree] using (monic_descPochhammer ℝ (k + 1)).coeff_natDegree
      rw [choosePoly, coeff_C_mul, hm, mul_one]
    have hR_le : R.natDegree ≤ k + 1 :=
      natDegree_sub_le_iff_left ((natDegree_C_mul_le _ _).trans hch_nat.le) |>.mpr hQ_nat.le
    have hR_coeff : R.coeff (k + 1) = 0 := by
      simp only [R, coeff_sub, coeff_C_mul, hch_lc]
      rw [← hQ_nat, coeff_natDegree]; field_simp [hfac]; ring
    have hR_lt : R.natDegree < k + 1 := lt_of_le_of_ne hR_le fun heq ↦ by
      rcases eq_or_ne R 0 with hR0 | hRne
      · simp [hR0] at heq
      · exact leadingCoeff_ne_zero.mpr hRne (by rw [leadingCoeff, heq, hR_coeff])
    have hQ_eval : ∀ l : ℕ,
        (ascPochhammer ℝ (k + 1)).eval ((χ + (l : ℝ) + 1) / (υ : ℝ)) = Q.eval (l : ℝ) :=
      fun l ↦ by simp only [Q, eval_comp, L, eval_add, eval_mul, eval_C, eval_X]; congr 1; ring
    have hsum_Q : ∑ l ∈ range (k + 2), (-1 : ℝ) ^ l * ((k + 1).choose l : ℝ) * Q.eval (l : ℝ) =
        (-1 : ℝ) ^ (k + 1) * (Q.leadingCoeff * ((k + 1)! : ℝ)) := by
      have hsplit : ∑ l ∈ range (k + 2), (-1 : ℝ) ^ l * ((k + 1).choose l : ℝ) * Q.eval (l : ℝ) =
          (∑ l ∈ range (k + 2), (-1 : ℝ) ^ l * ((k + 1).choose l : ℝ) * R.eval (l : ℝ)) +
            (Q.leadingCoeff * ((k + 1)! : ℝ)) * ∑ l ∈ range (k + 2),
              (-1 : ℝ) ^ l * ((k + 1).choose l : ℝ) * Ring.choose (l : ℝ) (k + 1) := by
        rw [mul_sum, ← sum_add_distrib]
        refine sum_congr rfl fun l _ ↦ ?_
        have hQR : Q.eval (l : ℝ) = R.eval (l : ℝ) + Q.leadingCoeff * ((k + 1)! : ℝ) *
            (choosePoly ℝ (k + 1)).eval (l : ℝ) := by
          simp only [R, eval_sub, eval_mul, eval_C]; ring
        rw [hQR, eval_natCast_choosePoly]; ring
      rw [hsplit, sum_alternating_choose_eval_eq_zero_of_natDegree_lt hR_lt, zero_add,
        sum_alternating_choose_mul_ring_choose, ite_eq_left rfl]; ring
    simp_rw [hQ_eval]
    rw [hsum_Q, hQ_lc]
    field_simp [hfac, hυ_ne]
    rw [← mul_pow, one_div_mul_cancel hυ_ne, one_pow]

/-- For `1 ≤ υ`, `konhauserY χ υ s` has exact degree `s` in `WithBot ℕ`. -/
theorem degree_konhauserY {υ : ℕ} (hυ : 1 ≤ υ) (χ : ℝ) (s : ℕ) :
    (konhauserY χ υ s).degree = s := by
  refine le_antisymm ?_ (le_degree_of_ne_zero ?_)
  · rw [degree_le_iff_coeff_zero]
    intro m hm; norm_cast at hm
    rw [coeff_konhauserY, ite_eq_right (not_le.mpr hm)]
  · rw [coeff_konhauserY_self hυ]
    have hfac : (s ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero s)
    have hυ_ne : (υ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    exact div_ne_zero (pow_ne_zero _ (by norm_num)) (mul_ne_zero hfac (pow_ne_zero _ hυ_ne))

/-- For `1 ≤ υ`, `konhauserY χ υ s` has natural degree `s`. -/
theorem natDegree_konhauserY {υ : ℕ} (hυ : 1 ≤ υ) (χ : ℝ) (s : ℕ) :
    (konhauserY χ υ s).natDegree = s :=
  natDegree_eq_of_degree_eq_some (degree_konhauserY hυ χ s)

/-- For `1 ≤ υ`, `konhauserY χ υ s` has leading coefficient `(-1) ^ s / (s! * υ ^ s)`. -/
theorem leadingCoeff_konhauserY {υ : ℕ} (hυ : 1 ≤ υ) (χ : ℝ) (s : ℕ) :
    (konhauserY χ υ s).leadingCoeff = (-1 : ℝ) ^ s / ((s ! : ℝ) * (υ : ℝ) ^ s) := by
  rw [leadingCoeff, natDegree_konhauserY hυ χ s, coeff_konhauserY_self hυ]

private lemma factorial_mul_choose_eq_ascPochhammer_real (r : ℝ) (n : ℕ) :
    (n ! : ℝ) * Ring.choose (r + n - 1) n = (ascPochhammer ℝ n).eval r := by
  have h1 : (n ! : ℝ) * Ring.multichoose r n = (ascPochhammer ℕ n).smeval r := by
    simpa [nsmul_eq_mul] using Ring.factorial_nsmul_multichoose_eq_ascPochhammer r n
  rwa [Ring.multichoose_eq, ascPochhammer_smeval_eq_eval] at h1

private lemma gamma_add_nat_eq_ascPochhammer_mul {x : ℝ} (hx : 0 < x) (m : ℕ) :
    Real.Gamma (x + m) = (ascPochhammer ℝ m).eval x * Real.Gamma x := by
  have hne : ∀ k : ℕ, x ≠ -(k : ℝ) := fun k hk ↦ by linarith [Nat.cast_nonneg (α := ℝ) k]
  have hdiv := Real.Gamma_add_nat_div_Gamma_eq x hne (n := m)
  have hΓ : Real.Gamma x ≠ 0 := (Real.Gamma_pos_of_pos hx).ne'
  rwa [div_eq_iff hΓ] at hdiv

/-- For `-1 < χ`, the `υ = 1` first Konhauser polynomial coincides with the generalized Laguerre
polynomial `genLaguerre ℝ χ s`. -/
theorem konhauserZ_one_eq_genLaguerre {χ : ℝ} (hχ : -1 < χ) (s : ℕ) :
    konhauserZ χ 1 s = genLaguerre ℝ χ s := by
  rw [← konhauserZBasic_comp_X_pow, pow_one, comp_X]
  ext l
  rw [coeff_konhauserZBasic, coeff_genLaguerre]
  by_cases hl : l ≤ s
  · rw [ite_eq_left hl, ite_eq_left hl, one_mul, one_mul]
    have hl_pos : 0 < (l : ℝ) + χ + 1 := by linarith [Nat.cast_nonneg (α := ℝ) l]
    have hΓl_ne : Real.Gamma ((l : ℝ) + χ + 1) ≠ 0 := (Real.Gamma_pos_of_pos hl_pos).ne'
    have hΓ_step : Real.Gamma ((s : ℝ) + χ + 1) =
        (ascPochhammer ℝ (s - l)).eval ((l : ℝ) + χ + 1) * Real.Gamma ((l : ℝ) + χ + 1) := by
      rw [show (s : ℝ) + χ + 1 = ((l : ℝ) + χ + 1) + ((s - l : ℕ) : ℝ) by
          rw [Nat.cast_sub hl]; ring,
        gamma_add_nat_eq_ascPochhammer_mul hl_pos]
    have hpoch : (ascPochhammer ℝ (s - l)).eval ((l : ℝ) + χ + 1) =
        ((s - l)! : ℝ) * Ring.choose (χ + s) (s - l) := by
      rw [← factorial_mul_choose_eq_ascPochhammer_real ((l : ℝ) + χ + 1) (s - l), Nat.cast_sub hl]
      congr 2; ring
    have hbin : (s.choose l : ℝ) * (l ! : ℝ) * ((s - l)! : ℝ) = (s ! : ℝ) := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial hl
    have hsfac : (s ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero s)
    have hlfac : (l ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero l)
    rw [hΓ_step, hpoch]; field_simp [hsfac, hlfac, hΓl_ne]
    linear_combination Ring.choose (χ + (s : ℝ)) (s - l) * hbin
  · rw [ite_eq_right hl, ite_eq_right hl]

/-- The `υ = 1` second Konhauser polynomial coincides with the generalized Laguerre polynomial
`genLaguerre ℝ χ s`. -/
theorem konhauserY_one_eq_genLaguerre (χ : ℝ) (s : ℕ) :
    konhauserY χ 1 s = genLaguerre ℝ χ s := by
  ext m; rw [coeff_konhauserY, coeff_genLaguerre]
  by_cases hm : m ≤ s
  · rw [ite_eq_left hm, ite_eq_left hm]
    have hpoch : ∀ l : ℕ, (ascPochhammer ℝ s).eval ((χ + (l : ℝ) + 1) / ((1 : ℕ) : ℝ)) =
        (s ! : ℝ) * Ring.choose ((χ + (s : ℝ)) + (l : ℝ)) s := fun l ↦ by
      rw [Nat.cast_one, div_one, ← factorial_mul_choose_eq_ascPochhammer_real (χ + (l : ℝ) + 1) s]
      congr 2; ring
    simp_rw [hpoch, ← mul_assoc, mul_comm _ (s ! : ℝ), mul_assoc (s ! : ℝ), ← mul_sum]
    have hsum := sum_alternating_choose_mul_ring_choose_add m (χ + (s : ℝ)) s
    rw [ite_eq_left hm] at hsum; rw [hsum]
    field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero s)]
  · rw [ite_eq_right hm, ite_eq_right hm]

end KonhauserDefs

section DifferentialIdentities

/-- Derivative shift identity for `konhauserZ`:
for `1 ≤ υ`, `(konhauserZ χ υ (s + 1)).derivative = -C υ * X ^ (υ - 1) * konhauserZ (χ + υ) υ s`. -/
theorem derivative_konhauserZ_succ {υ : ℕ} (hυ : 1 ≤ υ) (χ : ℝ) (s : ℕ) :
    (konhauserZ χ υ (s + 1)).derivative =
      -C (υ : ℝ) * X ^ (υ - 1) * konhauserZ (χ + (υ : ℝ)) υ s := by
  rw [konhauserZ, derivative_C_mul, derivative_sum, sum_range_succ']
  simp only [Nat.mul_zero, pow_zero, mul_one, derivative_C, add_zero]
  rw [konhauserZ]
  have hterm : ∀ j ∈ range (s + 1),
      (C ((-1 : ℝ) ^ (j + 1) * ((s + 1).choose (j + 1) : ℝ) /
          Real.Gamma ((υ * (j + 1) : ℕ) + χ + 1)) * X ^ (υ * (j + 1))).derivative =
        C (-((υ : ℝ) * (s + 1 : ℝ))) * X ^ (υ - 1) *
          (C ((-1 : ℝ) ^ j * (s.choose j : ℝ) /
            Real.Gamma ((υ * j : ℕ) + (χ + (υ : ℝ)) + 1)) * X ^ (υ * j)) := by
    intro j _
    rw [derivative_C_mul, derivative_X_pow]
    have hexp : υ * (j + 1) - 1 = (υ - 1) + υ * j := by
      rw [Nat.mul_add, Nat.mul_one]; omega
    have hγ : ((υ * (j + 1) : ℕ) : ℝ) + χ + 1 = ((υ * j : ℕ) : ℝ) + (χ + (υ : ℝ)) + 1 := by
      push_cast; ring
    have hch : (((s + 1).choose (j + 1) : ℝ) * ((j + 1 : ℕ) : ℝ)) =
        (s + 1 : ℝ) * (s.choose j : ℝ) := by
      exact_mod_cast (Nat.add_one_mul_choose_eq s j).symm
    have hc : (-1 : ℝ) ^ j * (-1) * ((s + 1).choose (j + 1) : ℝ) /
          Real.Gamma ((υ * j : ℕ) + (χ + (υ : ℝ)) + 1) * ((υ * (j + 1) : ℕ) : ℝ) =
        -((υ : ℝ) * (s + 1 : ℝ)) *
          ((-1 : ℝ) ^ j * (s.choose j : ℝ) / Real.Gamma ((υ * j : ℕ) + (χ + (υ : ℝ)) + 1)) := by
      have hcast : ((υ * (j + 1) : ℕ) : ℝ) = (υ : ℝ) * ((j + 1 : ℕ) : ℝ) := by push_cast; ring
      rw [hcast]
      calc (-1 : ℝ) ^ j * (-1) * ((s + 1).choose (j + 1) : ℝ) /
            Real.Gamma ((υ * j : ℕ) + (χ + (υ : ℝ)) + 1) * ((υ : ℝ) * ((j + 1 : ℕ) : ℝ))
          = (-1 : ℝ) ^ j * (-1) * (υ : ℝ) *
              (((s + 1).choose (j + 1) : ℝ) * ((j + 1 : ℕ) : ℝ)) /
              Real.Gamma ((υ * j : ℕ) + (χ + (υ : ℝ)) + 1) := by ring
        _ = (-1 : ℝ) ^ j * (-1) * (υ : ℝ) * ((s + 1 : ℝ) * (s.choose j : ℝ)) /
              Real.Gamma ((υ * j : ℕ) + (χ + (υ : ℝ)) + 1) := by rw [hch]
        _ = _ := by ring
    rw [hexp, pow_add, hγ, pow_one, ← mul_assoc (C _), ← C_mul, hc, C_mul]; ring
  rw [sum_congr rfl hterm, ← mul_sum, ← mul_assoc, ← mul_assoc, ← C_mul]
  have hγs : ((υ * (s + 1) : ℕ) : ℝ) + χ + 1 = ((υ * s : ℕ) : ℝ) + (χ + (υ : ℝ)) + 1 := by
    push_cast; ring
  have hs1 : (s + 1 : ℝ) ≠ 0 := by positivity
  rw [show Real.Gamma ((υ * (s + 1) : ℕ) + χ + 1) / ((s + 1)! : ℝ) * (-((υ : ℝ) * (s + 1 : ℝ))) =
      -(υ : ℝ) * (Real.Gamma ((υ * s : ℕ) + (χ + (υ : ℝ)) + 1) / (s ! : ℝ)) by
    rw [hγs, Nat.factorial_succ, Nat.cast_mul]; push_cast; field_simp [hs1], C_mul, C_neg]
  ring

/-- Derivative shift identity for `konhauserZ` when `1 ≤ υ` and `1 ≤ s`. -/
theorem derivative_konhauserZ_of_one_le {υ s : ℕ} (hυ : 1 ≤ υ) (hs : 1 ≤ s) (χ : ℝ) :
    (konhauserZ χ υ s).derivative =
      -C (υ : ℝ) * X ^ (υ - 1) * konhauserZ (χ + (υ : ℝ)) υ (s - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hs
  simpa using derivative_konhauserZ_succ hυ χ m

/-- Pointwise derivative shift identity (`Zrec3`) for `konhauserZ`. -/
theorem deriv_konhauserZ_succ {υ : ℕ} (hυ : 1 ≤ υ) (χ : ℝ) (s : ℕ) (w : ℝ) :
    deriv (fun x ↦ (konhauserZ χ υ (s + 1)).eval x) w =
      -(υ : ℝ) * w ^ (υ - 1) * (konhauserZ (χ + (υ : ℝ)) υ s).eval w := by
  rw [_root_.Polynomial.deriv, derivative_konhauserZ_succ hυ χ s]; simp

/-- Pointwise derivative shift identity for `konhauserZ` when `1 ≤ υ` and `1 ≤ s`. -/
theorem deriv_konhauserZ_of_one_le {υ s : ℕ} (hυ : 1 ≤ υ) (hs : 1 ≤ s) (χ : ℝ) (w : ℝ) :
    deriv (fun x ↦ (konhauserZ χ υ s).eval x) w =
      -(υ : ℝ) * w ^ (υ - 1) * (konhauserZ (χ + (υ : ℝ)) υ (s - 1)).eval w := by
  rw [_root_.Polynomial.deriv, derivative_konhauserZ_of_one_le hυ hs χ]; simp

private lemma iteratedDeriv_rpow_const (k : ℕ) (p x : ℝ) :
    iteratedDeriv k (fun u : ℝ ↦ u ^ p) x = (descPochhammer ℝ k).eval p * x ^ (p - k) := by
  induction k generalizing p with
  | zero => simp
  | succ k ih =>
    rw [iteratedDeriv_succ', Real.deriv_rpow_const', iteratedDeriv_const_mul_field, ih,
      descPochhammer_eval_eq_prod_range, descPochhammer_eval_eq_prod_range, prod_range_succ']
    simp only [Nat.cast_zero, sub_zero, Nat.cast_succ]
    have hprod : ∏ i ∈ range k, (p - 1 - (i : ℝ)) = ∏ i ∈ range k, (p - ((i : ℝ) + 1)) :=
      prod_congr rfl fun i _ ↦ by ring
    rw [hprod, show p - 1 - (k : ℝ) = p - ((k : ℝ) + 1) by ring]; ring

private lemma iteratedDeriv_rpow_mul_deriv_konhauserZ_succ_sum {χ : ℝ} (hχ : -1 < χ)
    {υ : ℕ} (hυ : 1 ≤ υ) (m : ℕ) {w : ℝ} (hw : 0 < w) :
    iteratedDeriv υ
        (fun u : ℝ ↦ u ^ (χ + 1) * deriv (fun x ↦ (konhauserZ χ υ (m + 1)).eval x) u) w =
      -(υ : ℝ) * (Real.Gamma ((υ * (m + 1) : ℕ) + χ + 1) / (m ! : ℝ)) * w ^ χ *
        ∑ j ∈ range (m + 1),
          (-1 : ℝ) ^ j * (m.choose j : ℝ) * w ^ (υ * j) / Real.Gamma ((υ * j : ℕ) + χ + 1) := by
  let c : ℕ → ℝ := fun j ↦
    -(υ : ℝ) * (Real.Gamma ((υ * (m + 1) : ℕ) + χ + 1) / (m ! : ℝ)) *
      ((-1 : ℝ) ^ j * (m.choose j : ℝ) / Real.Gamma ((υ * j : ℕ) + (χ + (υ : ℝ)) + 1))
  let g : ℕ → ℝ → ℝ := fun j u ↦ c j * u ^ (χ + (υ * (j + 1) : ℕ))
  have hev : (fun u : ℝ ↦ u ^ (χ + 1) * deriv (fun x ↦ (konhauserZ χ υ (m + 1)).eval x) u) =ᶠ[𝓝 w]
      fun u ↦ ∑ j ∈ range (m + 1), g j u := by
    filter_upwards [Ioi_mem_nhds hw] with u (hu : 0 < u)
    rw [deriv_konhauserZ_succ hυ χ m u, eval_konhauserZ]
    have hγm : ((υ * (m + 1) : ℕ) : ℝ) + χ + 1 = ((υ * m : ℕ) : ℝ) + (χ + (υ : ℝ)) + 1 := by
      push_cast; ring
    have hpow_pre : u ^ (χ + 1) * u ^ (υ - 1) = u ^ (χ + (υ : ℝ)) := by
      rw [← Real.rpow_natCast u (υ - 1), ← Real.rpow_add hu]; congr 1; rw [Nat.cast_sub hυ]; simp
    rw [show u ^ (χ + 1) * (-(υ : ℝ) * u ^ (υ - 1) * (Real.Gamma ((υ * m : ℕ) + (χ + υ) + 1) /
            (m ! : ℝ) * ∑ j ∈ range (m + 1), (-1 : ℝ) ^ j * (m.choose j : ℝ) * u ^ (υ * j) /
              Real.Gamma ((υ * j : ℕ) + (χ + υ) + 1))) =
          (-(υ : ℝ) * u ^ (χ + (υ : ℝ))) * (Real.Gamma ((υ * m : ℕ) + (χ + υ) + 1) / (m ! : ℝ) *
            ∑ j ∈ range (m + 1), (-1 : ℝ) ^ j * (m.choose j : ℝ) * u ^ (υ * j) /
              Real.Gamma ((υ * j : ℕ) + (χ + υ) + 1)) by rw [← hpow_pre]; ring,
      mul_sum, mul_sum]
    refine sum_congr rfl fun j _ ↦ ?_
    have hu_exp : u ^ (χ + (υ : ℝ)) * u ^ (υ * j) = u ^ (χ + (υ * (j + 1) : ℕ)) := by
      rw [← Real.rpow_natCast u (υ * j), ← Real.rpow_add hu]; congr 1; push_cast; ring
    dsimp only [g, c]; rw [← hγm, ← hu_exp]; ring
  rw [hev.iteratedDeriv_eq υ,
    iteratedDeriv_fun_sum fun j _ ↦ contDiffAt_const.mul (Real.contDiffAt_rpow_const_of_ne hw.ne')]
  have hterm : ∀ j ∈ range (m + 1),
      iteratedDeriv υ (g j) w =
        -(υ : ℝ) * (Real.Gamma ((υ * (m + 1) : ℕ) + χ + 1) / (m ! : ℝ)) * w ^ χ *
          ((-1 : ℝ) ^ j * (m.choose j : ℝ) * w ^ (υ * j) / Real.Gamma ((υ * j : ℕ) + χ + 1)) := by
    intro j _; dsimp only [g, c]
    rw [iteratedDeriv_const_mul_field, iteratedDeriv_rpow_const]
    have hj_pos : 0 < (υ * j : ℕ) + χ + 1 := by linarith [Nat.cast_nonneg (α := ℝ) (υ * j)]
    have hpoch : (descPochhammer ℝ υ).eval (χ + (υ * (j + 1) : ℕ)) =
        (ascPochhammer ℝ υ).eval ((υ * j : ℕ) + χ + 1) := by
      rw [descPochhammer_eval_eq_ascPochhammer]; congr 1; push_cast; ring
    have hΓ_step : Real.Gamma ((υ * j : ℕ) + (χ + (υ : ℝ)) + 1) =
        (descPochhammer ℝ υ).eval (χ + (υ * (j + 1) : ℕ)) * Real.Gamma ((υ * j : ℕ) + χ + 1) := by
      rw [show (υ * j : ℕ) + (χ + (υ : ℝ)) + 1 = ((υ * j : ℕ) + χ + 1) + (υ : ℝ) by ring,
        hpoch, gamma_add_nat_eq_ascPochhammer_mul hj_pos υ]
    have hpoch_ne : (descPochhammer ℝ υ).eval (χ + (υ * (j + 1) : ℕ)) ≠ 0 := by
      rw [hpoch]; exact (ascPochhammer_pos υ ((υ * j : ℕ) + χ + 1) hj_pos).ne'
    have hΓ_ne : Real.Gamma ((υ * j : ℕ) + χ + 1) ≠ 0 := (Real.Gamma_pos_of_pos hj_pos).ne'
    have hw_exp : w ^ (χ + (υ * (j + 1) : ℕ) - (υ : ℝ)) = w ^ χ * w ^ (υ * j) := by
      rw [← Real.rpow_natCast w (υ * j), ← Real.rpow_add hw]; congr 1; push_cast; ring
    rw [hw_exp, hΓ_step]; field_simp [hpoch_ne, hΓ_ne]
  rw [sum_congr rfl hterm, ← mul_sum]

/-- **Konhauser's second differential identity** (`Zrec2`): for `-1 < χ`, `1 ≤ υ`, and `0 < w`,
`iteratedDeriv υ (fun u ↦ u ^ (χ + 1) * deriv (fun x ↦ (konhauserZ χ υ s).eval x) u) w` equals
`w ^ (χ + 1) * deriv (fun x ↦ (konhauserZ χ υ s).eval x) w -`
`s * υ * w ^ χ * (konhauserZ χ υ s).eval w`. -/
theorem iteratedDeriv_rpow_mul_deriv_konhauserZ_eq_sub {χ : ℝ} (hχ : -1 < χ)
    {υ : ℕ} (hυ : 1 ≤ υ) (s : ℕ) {w : ℝ} (hw : 0 < w) :
    iteratedDeriv υ
        (fun u : ℝ ↦ u ^ (χ + 1) * deriv (fun x ↦ (konhauserZ χ υ s).eval x) u) w =
      w ^ (χ + 1) * deriv (fun x ↦ (konhauserZ χ υ s).eval x) w -
        (s : ℝ) * (υ : ℝ) * w ^ χ * (konhauserZ χ υ s).eval w := by
  cases s with
  | zero => rw [konhauserZ_zero_right hχ]; simp
  | succ m =>
    rw [iteratedDeriv_rpow_mul_deriv_konhauserZ_succ_sum hχ hυ m hw]
    have hm1 : (m + 1 : ℝ) ≠ 0 := by positivity
    have hbinom : ∀ j ∈ range (m + 1),
        ((m + 1 : ℝ) * (m.choose j : ℝ)) = ((m + 1 : ℝ) - j) * ((m + 1).choose j : ℝ) := by
      intro j hj
      have hreal : (m.choose j : ℝ) * ((m + 1 : ℕ) : ℝ) =
          ((m + 1).choose j : ℝ) * ((m + 1 - j : ℕ) : ℝ) := by
        exact_mod_cast Nat.choose_mul_succ_eq m j
      rw [Nat.cast_sub (Nat.le_succ_of_le (Nat.lt_succ_iff.mp (mem_range.mp hj))),
        Nat.cast_succ] at hreal
      linarith
    have hsplit : -(υ : ℝ) * (Real.Gamma ((υ * (m + 1) : ℕ) + χ + 1) / (m ! : ℝ)) * w ^ χ *
        ∑ j ∈ range (m + 1),
          (-1 : ℝ) ^ j * (m.choose j : ℝ) * w ^ (υ * j) / Real.Gamma ((υ * j : ℕ) + χ + 1) =
        (Real.Gamma ((υ * (m + 1) : ℕ) + χ + 1) / ((m + 1)! : ℝ)) *
          ∑ j ∈ range (m + 2), ((-1 : ℝ) ^ j * ((m + 1).choose j : ℝ) * w ^ (υ * j) /
            Real.Gamma ((υ * j : ℕ) + χ + 1)) *
            ((υ * j : ℝ) * w ^ χ - ((m + 1 : ℝ) * (υ : ℝ) * w ^ χ)) := by
      conv_rhs =>
        enter [2]
        rw [sum_range_succ, Nat.cast_succ,
          show (υ : ℝ) * ((m : ℝ) + 1) * w ^ χ - ((m : ℝ) + 1) * (υ : ℝ) * w ^ χ = 0 by ring,
          mul_zero, add_zero]
      rw [mul_sum, mul_sum]; refine sum_congr rfl fun j hj ↦ ?_
      rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
      have htmp : -(υ : ℝ) * (Real.Gamma ((υ * (m + 1) : ℕ) + χ + 1) / (m ! : ℝ)) * w ^ χ *
            ((-1 : ℝ) ^ j * (m.choose j : ℝ) * w ^ (υ * j) / Real.Gamma ((υ * j : ℕ) + χ + 1)) =
          (Real.Gamma ((υ * (m + 1) : ℕ) + χ + 1) / (((m : ℝ) + 1) * (m ! : ℝ))) *
            ((-1 : ℝ) ^ j * (((m : ℝ) + 1) * (m.choose j : ℝ)) * w ^ (υ * j) /
              Real.Gamma ((υ * j : ℕ) + χ + 1)) * (-(υ : ℝ) * w ^ χ) := by field_simp [hm1]
      push_cast at htmp ⊢; rw [htmp, hbinom j hj]; ring
    have hderiv_Z : w ^ (χ + 1) * deriv (fun x ↦ (konhauserZ χ υ (m + 1)).eval x) w =
        (Real.Gamma ((υ * (m + 1) : ℕ) + χ + 1) / ((m + 1)! : ℝ)) *
          ∑ j ∈ range (m + 2), ((-1 : ℝ) ^ j * ((m + 1).choose j : ℝ) * w ^ (υ * j) /
            Real.Gamma ((υ * j : ℕ) + χ + 1)) * ((υ * j : ℝ) * w ^ χ) := by
      rw [_root_.Polynomial.deriv, konhauserZ, derivative_C_mul, derivative_sum, eval_mul,
        eval_C, eval_finsetSum, mul_sum, mul_sum]
      simp_rw [derivative_C_mul, derivative_X_pow, eval_mul, eval_C, eval_pow, eval_X]
      nth_rw 1 [sum_range_succ']; nth_rw 2 [sum_range_succ']
      simp only [pow_zero, CharP.cast_eq_zero, mul_zero, zero_mul, add_zero]
      have hterm : ∀ j ∈ range (m + 1),
          w ^ (χ + 1) * (Real.Gamma ((υ * (m + 1) : ℕ) + χ + 1) / ((m + 1)! : ℝ) *
            ((-1 : ℝ) ^ (j + 1) * ((m + 1).choose (j + 1) : ℝ) /
              Real.Gamma ((υ * (j + 1) : ℕ) + χ + 1) *
              (((υ * (j + 1) : ℕ) : ℝ) * w ^ (υ * (j + 1) - 1)))) =
          Real.Gamma ((υ * (m + 1) : ℕ) + χ + 1) / ((m + 1)! : ℝ) *
            ((-1 : ℝ) ^ (j + 1) * ((m + 1).choose (j + 1) : ℝ) * w ^ (υ * (j + 1)) /
              Real.Gamma ((υ * (j + 1) : ℕ) + χ + 1) * (↑υ * ↑(j + 1) * w ^ χ)) := by
        intro j _
        have hpow : w ^ (χ + 1) * w ^ (υ * (j + 1) - 1) = w ^ (υ * (j + 1)) * w ^ χ := by
          have hpos : 1 ≤ υ * (j + 1) := Nat.mul_pos hυ (Nat.succ_pos j)
          conv_rhs => rw [show υ * (j + 1) = 1 + (υ * (j + 1) - 1) by omega, pow_add, pow_one]
          rw [show w ^ (χ + 1) = w * w ^ χ by rw [Real.rpow_add hw, Real.rpow_one, mul_comm]]; ring
        rw [show w ^ (χ + 1) * (Real.Gamma ((υ * (m + 1) : ℕ) + χ + 1) / ((m + 1)! : ℝ) *
              ((-1 : ℝ) ^ (j + 1) * ((m + 1).choose (j + 1) : ℝ) /
                Real.Gamma ((υ * (j + 1) : ℕ) + χ + 1) *
                (((υ * (j + 1) : ℕ) : ℝ) * w ^ (υ * (j + 1) - 1)))) =
              Real.Gamma ((υ * (m + 1) : ℕ) + χ + 1) / ((m + 1)! : ℝ) *
                ((-1 : ℝ) ^ (j + 1) * ((m + 1).choose (j + 1) : ℝ) /
                  Real.Gamma ((υ * (j + 1) : ℕ) + χ + 1) *
                  (((υ * (j + 1) : ℕ) : ℝ) * (w ^ (χ + 1) * w ^ (υ * (j + 1) - 1)))) by ring,
          hpow]; push_cast; ring
      rw [sum_congr rfl hterm, ← mul_sum]
    rw [hsplit, hderiv_Z, eval_konhauserZ, mul_sum]; simp only [mul_sub, sum_sub_distrib]
    congr 1
    · rw [mul_sum]
    · rw [mul_sum, mul_sum]; exact sum_congr rfl fun j _ ↦ by push_cast; ring

/-- **Konhauser's first differential identity** (`Zrec1`): for `-1 < χ`, `1 ≤ υ`, and `0 < w`,
`iteratedDeriv υ (fun u ↦ u ^ (χ + 1) * deriv (fun x ↦ (konhauserZ χ υ (s + 1)).eval x) u) w`
equals `-υ * w ^ χ * (ascPochhammer ℝ υ).eval (υ * s + χ + 1) * (konhauserZ χ υ s).eval w`. -/
theorem iteratedDeriv_rpow_mul_deriv_konhauserZ_succ {χ : ℝ} (hχ : -1 < χ)
    {υ : ℕ} (hυ : 1 ≤ υ) (s : ℕ) {w : ℝ} (hw : 0 < w) :
    iteratedDeriv υ
        (fun u : ℝ ↦ u ^ (χ + 1) * deriv (fun x ↦ (konhauserZ χ υ (s + 1)).eval x) u) w =
      -(υ : ℝ) * w ^ χ * (ascPochhammer ℝ υ).eval ((υ * s : ℕ) + χ + 1) *
        (konhauserZ χ υ s).eval w := by
  rw [iteratedDeriv_rpow_mul_deriv_konhauserZ_succ_sum hχ hυ s hw, eval_konhauserZ]
  have hs_pos : 0 < (υ * s : ℕ) + χ + 1 := by linarith [Nat.cast_nonneg (α := ℝ) (υ * s)]
  rw [show ((υ * (s + 1) : ℕ) : ℝ) + χ + 1 = ((υ * s : ℕ) + χ + 1) + (υ : ℝ) by
      push_cast; ring,
    gamma_add_nat_eq_ascPochhammer_mul hs_pos υ]
  ring

/-- `1 ≤ s` form of `PaperLib.Polynomial.iteratedDeriv_rpow_mul_deriv_konhauserZ_succ`. -/
theorem iteratedDeriv_rpow_mul_deriv_konhauserZ_of_one_le {χ : ℝ} (hχ : -1 < χ)
    {υ s : ℕ} (hυ : 1 ≤ υ) (hs : 1 ≤ s) {w : ℝ} (hw : 0 < w) :
    iteratedDeriv υ
        (fun u : ℝ ↦ u ^ (χ + 1) * deriv (fun x ↦ (konhauserZ χ υ s).eval x) u) w =
      -(υ : ℝ) * w ^ χ * (ascPochhammer ℝ υ).eval ((υ * (s - 1) : ℕ) + χ + 1) *
        (konhauserZ χ υ (s - 1)).eval w := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hs
  simpa using iteratedDeriv_rpow_mul_deriv_konhauserZ_succ hχ hυ m hw

private noncomputable def newtonDiffPoly (N : ℕ) (Q : ℝ[X]) : ℝ[X] :=
  ∑ m ∈ range (N + 1), C (1 / (m ! : ℝ) * ∑ l ∈ range (m + 1),
    (-1 : ℝ) ^ l * (m.choose l : ℝ) * Q.eval (l : ℝ)) * X ^ m

private lemma newtonDiffPoly_sub (N : ℕ) (Q₁ Q₂ : ℝ[X]) :
    newtonDiffPoly N (Q₁ - Q₂) = newtonDiffPoly N Q₁ - newtonDiffPoly N Q₂ := by
  simp only [newtonDiffPoly, eval_sub, mul_sub]; rw [← sum_sub_distrib]
  refine sum_congr rfl fun m _ ↦ ?_; rw [← sub_mul, ← map_sub, sum_sub_distrib, mul_sub]

private lemma konhauserY_eq_newtonDiffPoly {υ : ℕ} (hυ : 1 ≤ υ) (χ : ℝ) {k N : ℕ}
    (hkN : k ≤ N) :
    konhauserY χ υ k =
      newtonDiffPoly N (C (1 / (k ! : ℝ)) *
        (ascPochhammer ℝ k).comp (C ((χ + 1) / (υ : ℝ)) + C (1 / (υ : ℝ)) * X)) := by
  let Q : ℝ[X] :=
    C (1 / (k ! : ℝ)) * (ascPochhammer ℝ k).comp (C ((χ + 1) / (υ : ℝ)) + C (1 / (υ : ℝ)) * X)
  have hQ_eval : ∀ l : ℕ, Q.eval (l : ℝ) =
      1 / (k ! : ℝ) * (ascPochhammer ℝ k).eval ((χ + (l : ℝ) + 1) / (υ : ℝ)) := fun l ↦ by
    have hυ_ne : (υ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    simp only [Q, eval_mul, eval_C, eval_comp, eval_add, eval_X]
    congr 2; field_simp [hυ_ne]; ring
  have hQ_deg : Q.natDegree ≤ k := by
    refine (natDegree_C_mul_le _ _).trans (natDegree_comp_le.trans ?_)
    rw [ascPochhammer_natDegree]
    have hlin : (C ((χ + 1) / (υ : ℝ)) + C (1 / (υ : ℝ)) * X).natDegree ≤ 1 :=
      (natDegree_add_le _ _).trans (max_le (by simp) ((natDegree_C_mul_le _ _).trans (by simp)))
    exact (Nat.mul_le_mul_left k hlin).trans (by simp)
  have harg : N + 1 = (k + 1) + (N - k) := by omega
  rw [newtonDiffPoly, harg, sum_range_add,
    show ∑ m ∈ range (N - k),
        C (1 / (((k + 1 + m)! : ℝ)) * ∑ l ∈ range (k + 1 + m + 1),
          (-1 : ℝ) ^ l * ((k + 1 + m).choose l : ℝ) * Q.eval (l : ℝ)) * X ^ (k + 1 + m) = 0 from
      sum_eq_zero fun m _ ↦ by
        rw [sum_alternating_choose_eval_eq_zero_of_natDegree_lt (hQ_deg.trans_lt (by omega)),
          mul_zero, map_zero, zero_mul],
    add_zero, konhauserY, mul_sum]
  refine sum_congr rfl fun m _ ↦ ?_
  rw [← mul_assoc, ← C_mul]
  congr 2
  calc 1 / (k ! : ℝ) * (1 / (m ! : ℝ) * ∑ l ∈ range (m + 1), (-1 : ℝ) ^ l * (m.choose l : ℝ) *
          (ascPochhammer ℝ k).eval ((χ + (l : ℝ) + 1) / (υ : ℝ)))
      = 1 / (m ! : ℝ) * ∑ l ∈ range (m + 1), (-1 : ℝ) ^ l * (m.choose l : ℝ) *
          (1 / (k ! : ℝ) * (ascPochhammer ℝ k).eval ((χ + (l : ℝ) + 1) / (υ : ℝ))) := by
        rw [mul_left_comm, mul_sum]; congr 1; exact sum_congr rfl fun l _ ↦ by ring
    _ = _ := by
        congr 1; exact sum_congr rfl fun l _ ↦ by rw [← hQ_eval l]

private lemma id_sub_derivative_newtonDiffPoly (N : ℕ) {Q : ℝ[X]} (hQ : Q.natDegree ≤ N) :
    (LinearMap.id - derivative : ℝ[X] →ₗ[ℝ] ℝ[X]) (newtonDiffPoly N Q) =
      newtonDiffPoly N (Q.comp (X + 1)) := by
  let a : ℕ → ℝ := fun m ↦
    ∑ l ∈ range (m + 1), (-1 : ℝ) ^ l * (m.choose l : ℝ) * Q.eval (l : ℝ)
  have ha_top : a (N + 1) = 0 :=
    sum_alternating_choose_eval_eq_zero_of_natDegree_lt (Nat.lt_succ_of_le hQ)
  have ha_diff : ∀ m : ℕ, a m - a (m + 1) =
      ∑ l ∈ range (m + 1), (-1 : ℝ) ^ l * (m.choose l : ℝ) * (Q.comp (X + 1)).eval (l : ℝ) := by
    intro m; dsimp only [a]; rw [sum_alternating_choose_succ, ← sum_sub_distrib]
    refine sum_congr rfl fun l _ ↦ ?_
    simp only [eval_comp, eval_add, eval_X, eval_one, Nat.cast_add, Nat.cast_one]; ring
  have hderiv : derivative (newtonDiffPoly N Q) =
      ∑ m ∈ range N, C (1 / (m ! : ℝ) * a (m + 1)) * X ^ m := by
    rw [newtonDiffPoly, derivative_sum, sum_range_succ']
    simp only [pow_zero, mul_one, derivative_C, add_zero]
    refine sum_congr rfl fun m _ ↦ ?_
    rw [derivative_C_mul, derivative_X_pow_succ, ← mul_assoc, ← C_mul]
    congr 1
    have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
    have hfac : (m ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    dsimp only [a]; rw [Nat.factorial_succ, Nat.cast_mul]; push_cast
    congr 1; field_simp [hm1, hfac]
  have hdiff : newtonDiffPoly N Q - derivative (newtonDiffPoly N Q) =
      ∑ m ∈ range (N + 1), C (1 / (m ! : ℝ) * (a m - a (m + 1))) * X ^ m := by
    rw [hderiv, show newtonDiffPoly N Q = ∑ m ∈ range (N + 1), C (1 / (m ! : ℝ) * a m) * X ^ m
        from rfl,
      sum_range_succ, sum_range_succ, ha_top, sub_zero, add_sub_right_comm, ← sum_sub_distrib]
    congr 1
    refine sum_congr rfl fun m _ ↦ ?_
    rw [← sub_mul, ← map_sub]; congr 2; ring
  rw [LinearMap.sub_apply, LinearMap.id_apply, hdiff, newtonDiffPoly]
  exact sum_congr rfl fun m _ ↦ by rw [ha_diff m]

private lemma id_sub_derivative_pow_newtonDiffPoly (N υ : ℕ) {Q : ℝ[X]} (hQ : Q.natDegree ≤ N) :
    ((LinearMap.id - derivative : ℝ[X] →ₗ[ℝ] ℝ[X]) ^ υ) (newtonDiffPoly N Q) =
      newtonDiffPoly N (Q.comp (X + C (υ : ℝ))) := by
  induction υ generalizing Q with
  | zero => simp
  | succ υ ih =>
    rw [pow_succ, mul_apply_eq_comp, id_sub_derivative_newtonDiffPoly N hQ]
    have hQ1 : (Q.comp (X + 1)).natDegree ≤ N := natDegree_comp_le.trans (by simpa using hQ)
    rw [ih hQ1, comp_assoc, add_comp, X_comp, one_comp, Nat.cast_succ]
    congr 2; simp [add_assoc, add_comm, add_left_comm]

/-- Difference-operator recurrence for `konhauserY` (`1 ≤ υ`):
`((LinearMap.id - Polynomial.derivative) ^ υ - LinearMap.id) (konhauserY χ υ (k + 1))` equals
`((LinearMap.id - Polynomial.derivative) ^ υ) (konhauserY χ υ k)`. -/
theorem konhauserY_id_sub_deriv_pow_succ (χ : ℝ) {υ : ℕ} (hυ : 1 ≤ υ) (k : ℕ) :
    (((LinearMap.id - derivative : ℝ[X] →ₗ[ℝ] ℝ[X]) ^ υ - LinearMap.id :
          ℝ[X] →ₗ[ℝ] ℝ[X]) (konhauserY χ υ (k + 1))) =
      ((LinearMap.id - derivative : ℝ[X] →ₗ[ℝ] ℝ[X]) ^ υ) (konhauserY χ υ k) := by
  let L : ℝ[X] := C ((χ + 1) / (υ : ℝ)) + C (1 / (υ : ℝ)) * X
  let Q₁ : ℝ[X] := C (1 / ((k + 1)! : ℝ)) * (ascPochhammer ℝ (k + 1)).comp L
  let Q₀ : ℝ[X] := C (1 / (k ! : ℝ)) * (ascPochhammer ℝ k).comp L
  have hL : L.natDegree ≤ 1 :=
    (natDegree_add_le _ _).trans (max_le (by simp) ((natDegree_C_mul_le _ _).trans (by simp)))
  have hQ₁_deg : Q₁.natDegree ≤ k + 1 :=
    (natDegree_C_mul_le _ _).trans <| natDegree_comp_le.trans <| by
      rw [ascPochhammer_natDegree]; exact (Nat.mul_le_mul_left (k + 1) hL).trans (by simp)
  have hQ₀_deg : Q₀.natDegree ≤ k + 1 :=
    (natDegree_C_mul_le _ _).trans <| natDegree_comp_le.trans <| by
      rw [ascPochhammer_natDegree]; exact (Nat.mul_le_mul_left k hL).trans (by omega)
  have hL_shift : L.comp (X + C (υ : ℝ)) = L + 1 := by
    have hυ_ne : (υ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    simp only [L, add_comp, C_comp, mul_comp, X_comp, mul_add, ← C_mul,
      one_div_mul_cancel hυ_ne, map_one]; ring
  have hQ_shift : Q₁.comp (X + C (υ : ℝ)) - Q₁ = Q₀.comp (X + C (υ : ℝ)) := by
    have hpoch := congrArg (fun P : ℝ[X] ↦ P.comp L) (ascPochhammer_succ_comp_X_add_one ℝ k)
    simp only [add_comp, comp_assoc, X_comp, one_comp, nsmul_eq_mul, mul_comp, natCast_comp]
      at hpoch
    have hstep : (ascPochhammer ℝ (k + 1)).comp (L + 1) - (ascPochhammer ℝ (k + 1)).comp L =
        C ((k : ℝ) + 1) * (ascPochhammer ℝ k).comp (L + 1) := by
      rw [hpoch, add_sub_cancel_left]; simp
    rw [show Q₁.comp (X + C (υ : ℝ)) - Q₁ = C (1 / ((k + 1)! : ℝ)) *
          ((ascPochhammer ℝ (k + 1)).comp (L + 1) - (ascPochhammer ℝ (k + 1)).comp L) by
        simp only [Q₁, mul_comp, C_comp, comp_assoc, hL_shift, mul_sub],
      hstep, ← mul_assoc, ← C_mul]
    have hfac : (k ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
    rw [show 1 / ((k + 1)! : ℝ) * ((k : ℝ) + 1) = 1 / (k ! : ℝ) by
      rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]; field_simp [hfac, hk1]]
    simp only [Q₀, mul_comp, C_comp, comp_assoc, hL_shift]
  rw [LinearMap.sub_apply, LinearMap.id_apply, konhauserY_eq_newtonDiffPoly hυ χ le_rfl,
    konhauserY_eq_newtonDiffPoly hυ χ (Nat.le_succ k),
    id_sub_derivative_pow_newtonDiffPoly (k + 1) υ hQ₁_deg,
    id_sub_derivative_pow_newtonDiffPoly (k + 1) υ hQ₀_deg,
    ← newtonDiffPoly_sub, hQ_shift]

/-- Alternative sign convention of `PaperLib.Polynomial.konhauserY_id_sub_deriv_pow_succ`:
`((Polynomial.derivative - LinearMap.id) ^ υ - (-1) ^ υ • LinearMap.id) (konhauserY χ υ (k + 1))`
equals `((Polynomial.derivative - LinearMap.id) ^ υ) (konhauserY χ υ k)`. -/
theorem konhauserY_deriv_sub_id_pow_succ (χ : ℝ) {υ : ℕ} (hυ : 1 ≤ υ) (k : ℕ) :
    (((derivative - LinearMap.id : ℝ[X] →ₗ[ℝ] ℝ[X]) ^ υ -
          (-1 : ℝ) ^ υ • LinearMap.id : ℝ[X] →ₗ[ℝ] ℝ[X]) (konhauserY χ υ (k + 1))) =
      ((derivative - LinearMap.id : ℝ[X] →ₗ[ℝ] ℝ[X]) ^ υ) (konhauserY χ υ k) := by
  have hneg : (derivative - LinearMap.id : ℝ[X] →ₗ[ℝ] ℝ[X]) =
      (-1 : ℝ) • (LinearMap.id - derivative : ℝ[X] →ₗ[ℝ] ℝ[X]) := by
    ext p; simp [sub_eq_add_neg, add_comm]
  have hpow : ∀ n : ℕ, (derivative - LinearMap.id : ℝ[X] →ₗ[ℝ] ℝ[X]) ^ n =
      (-1 : ℝ) ^ n • (LinearMap.id - derivative : ℝ[X] →ₗ[ℝ] ℝ[X]) ^ n := by
    intro n; induction n with
    | zero => simp
    | succ m ih => rw [pow_succ, ih, hneg, smul_mul_smul_comm, ← pow_succ, ← pow_succ]
  have h := congrArg ((-1 : ℝ) ^ υ • ·) (konhauserY_id_sub_deriv_pow_succ χ hυ k)
  rw [hpow υ]
  simp only [LinearMap.sub_apply, LinearMap.id_apply, LinearMap.smul_apply] at h ⊢
  rw [← smul_sub, h]

/-- Telescoping difference-operator identity for partial sums of `konhauserY`:
`((LinearMap.id - Polynomial.derivative) ^ υ - LinearMap.id) (∑ k ≤ s, konhauserY χ υ k)`
equals `((LinearMap.id - Polynomial.derivative) ^ υ) (∑ k ∈ range s, konhauserY χ υ k)`. -/
theorem konhauserY_id_sub_deriv_pow_sum_succ (χ : ℝ) {υ : ℕ} (hυ : 1 ≤ υ) (s : ℕ) :
    (((LinearMap.id - derivative : ℝ[X] →ₗ[ℝ] ℝ[X]) ^ υ - LinearMap.id :
          ℝ[X] →ₗ[ℝ] ℝ[X]) (∑ k ∈ range (s + 1), konhauserY χ υ k)) =
      ((LinearMap.id - derivative : ℝ[X] →ₗ[ℝ] ℝ[X]) ^ υ)
        (∑ k ∈ range s, konhauserY χ υ k) := by
  have hconst : ∀ n : ℕ, ((LinearMap.id - derivative : ℝ[X] →ₗ[ℝ] ℝ[X]) ^ n) 1 = 1 :=
    fun n ↦ by induction n with
    | zero => simp
    | succ m ih =>
      rw [pow_succ, mul_apply_eq_comp, LinearMap.sub_apply, LinearMap.id_apply,
        derivative_one, sub_zero, ih]
  rw [map_sum, sum_range_succ', map_sum]
  have h0 : (((LinearMap.id - derivative : ℝ[X] →ₗ[ℝ] ℝ[X]) ^ υ - LinearMap.id :
        ℝ[X] →ₗ[ℝ] ℝ[X]) (konhauserY χ υ 0)) = 0 := by
    rw [konhauserY_zero_right, LinearMap.sub_apply, LinearMap.id_apply, hconst υ, sub_self]
  rw [h0, add_zero]
  exact sum_congr rfl fun k _ ↦ konhauserY_id_sub_deriv_pow_succ χ hυ k

/-- Pointwise expansion of `((LinearMap.id - Polynomial.derivative) ^ υ) P` as an alternating
binomial combination of iterated analytic derivatives of `P`. -/
theorem eval_id_sub_derivative_pow_eq_sum_iteratedDeriv (P : ℝ[X]) (υ : ℕ) (w : ℝ) :
    (((LinearMap.id - derivative : ℝ[X] →ₗ[ℝ] ℝ[X]) ^ υ) P).eval w =
      ∑ j ∈ range (υ + 1), (-1 : ℝ) ^ j * (υ.choose j : ℝ) *
        iteratedDeriv j (fun x ↦ P.eval x) w := by
  induction υ generalizing P with
  | zero => simp
  | succ υ ih =>
    have hstep : (((LinearMap.id - derivative : ℝ[X] →ₗ[ℝ] ℝ[X]) ^ (υ + 1)) P).eval w =
        (((LinearMap.id - derivative : ℝ[X] →ₗ[ℝ] ℝ[X]) ^ υ) P).eval w -
          (((LinearMap.id - derivative : ℝ[X] →ₗ[ℝ] ℝ[X]) ^ υ)
            P.derivative).eval w := by
      rw [pow_succ, mul_apply_eq_comp, LinearMap.sub_apply, LinearMap.id_apply, map_sub, eval_sub]
    have hderiv_iter : ∀ j : ℕ,
        iteratedDeriv j (fun x ↦ P.derivative.eval x) w =
          iteratedDeriv (j + 1) (fun x ↦ P.eval x) w := fun j ↦ by
      rw [iteratedDeriv_succ']; congr 1; ext x; exact (_root_.Polynomial.deriv P).symm
    rw [hstep, ih P, ih P.derivative]
    simp_rw [hderiv_iter]
    rw [sum_range_succ' _ υ, sum_range_succ _ υ]
    have hmid : (∑ j ∈ range υ, (-1 : ℝ) ^ (j + 1) * (υ.choose (j + 1) : ℝ) *
          iteratedDeriv (j + 1) (fun x ↦ P.eval x) w) -
        ∑ j ∈ range υ, (-1 : ℝ) ^ j * (υ.choose j : ℝ) *
          iteratedDeriv (j + 1) (fun x ↦ P.eval x) w =
        ∑ j ∈ range υ, (-1 : ℝ) ^ (j + 1) * ((υ + 1).choose (j + 1) : ℝ) *
          iteratedDeriv (j + 1) (fun x ↦ P.eval x) w := by
      rw [sub_eq_add_neg, ← sum_neg_distrib, ← sum_add_distrib]
      exact sum_congr rfl fun j _ ↦ by rw [Nat.choose_succ_succ', Nat.cast_add, pow_succ]; ring
    conv_rhs => rw [sum_range_succ']; enter [1]; rw [sum_range_succ]
    simp only [Nat.choose_zero_right, Nat.choose_self, Nat.cast_one, pow_zero, one_mul,
      iteratedDeriv_zero]
    rw [show (-1 : ℝ) ^ (υ + 1) = -((-1 : ℝ) ^ υ) by rw [pow_succ]; ring]
    linarith [hmid]

end DifferentialIdentities

section Orthogonality

private lemma integrableOn_exp_neg_mul_rpow_mul_pow {χ : ℝ} (hχ : -1 < χ) (k : ℕ) :
    IntegrableOn (fun w : ℝ ↦ Real.exp (-w) * w ^ χ * w ^ k) (Set.Ioi 0) := by
  refine (TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi (a := χ + (k : ℝ) + 1) (r := 1)
    (by linarith [Nat.cast_nonneg (α := ℝ) k]) one_pos).congr_fun
    (fun w (hw : 0 < w) ↦ ?_) measurableSet_Ioi
  dsimp only; rw [one_mul, add_sub_cancel_right, Real.rpow_add hw, Real.rpow_natCast]; ring

private lemma integral_exp_neg_mul_rpow_mul_pow {χ : ℝ} (hχ : -1 < χ) (k : ℕ) :
    ∫ w in Set.Ioi (0 : ℝ), Real.exp (-w) * w ^ χ * w ^ k = Real.Gamma ((k : ℕ) + χ + 1) := by
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi
    (a := (k : ℕ) + χ + 1) (r := 1) (by linarith [Nat.cast_nonneg (α := ℝ) k]) one_pos
  rw [div_one, Real.one_rpow, one_mul] at h; rw [← h]
  refine setIntegral_congr_fun measurableSet_Ioi fun w (hw : 0 < w) ↦ ?_
  rw [one_mul, add_sub_cancel_right, add_comm (k : ℝ) χ, Real.rpow_add hw, Real.rpow_natCast]; ring

/-- For `-1 < χ`, `w ↦ exp (-w) * w ^ χ * w ^ k * (konhauserY χ υ n).eval w` is integrable on
`(0, ∞)`. -/
theorem integrableOn_pow_mul_konhauserY {χ : ℝ} (hχ : -1 < χ) (υ n k : ℕ) :
    IntegrableOn
      (fun w : ℝ ↦ Real.exp (-w) * w ^ χ * w ^ k * (konhauserY χ υ n).eval w) (Set.Ioi 0) := by
  have hsum : IntegrableOn (fun w : ℝ ↦ ∑ m ∈ range ((konhauserY χ υ n).natDegree + 1),
      (konhauserY χ υ n).coeff m * (Real.exp (-w) * w ^ χ * w ^ (k + m))) (Set.Ioi 0) :=
    integrable_finsetSum _ fun m _ ↦ (integrableOn_exp_neg_mul_rpow_mul_pow hχ (k + m)).const_mul _
  refine hsum.congr_fun (fun w _ ↦ ?_) measurableSet_Ioi
  rw [eval_eq_sum_range, mul_sum]; exact sum_congr rfl fun m _ ↦ by rw [pow_add]; ring

/-- Closed-form `υ * r`-th moment of `konhauserY χ υ n` against `exp (-w) * w ^ χ` on `(0, ∞)`:
`∫₀^∞ exp (-w) * w ^ χ * w ^ (υ * r) * Y_n^{(χ)}(w; υ) dw = (-1) ^ n * C(r, n) * Γ(υ * r + χ + 1)`.
-/
theorem integral_pow_mul_konhauserY {χ : ℝ} (hχ : -1 < χ) {υ : ℕ} (hυ : 1 ≤ υ) (r n : ℕ) :
    ∫ w in Set.Ioi (0 : ℝ),
        Real.exp (-w) * w ^ χ * w ^ (υ * r) * (konhauserY χ υ n).eval w =
      (-1 : ℝ) ^ n * (r.choose n : ℝ) * Real.Gamma ((υ * r : ℕ) + χ + 1) := by
  let a : ℕ → ℝ := fun m ↦ 1 / (m ! : ℝ) * ∑ l ∈ range (m + 1),
    (-1 : ℝ) ^ l * (m.choose l : ℝ) * (ascPochhammer ℝ n).eval ((χ + (l : ℝ) + 1) / (υ : ℝ))
  have hint : ∀ m ∈ range (n + 1), IntegrableOn
      (fun w : ℝ ↦ (1 / (n ! : ℝ) * a m) * (Real.exp (-w) * w ^ χ * w ^ (υ * r + m)))
      (Set.Ioi 0) :=
    fun m _ ↦ (integrableOn_exp_neg_mul_rpow_mul_pow hχ (υ * r + m)).const_mul _
  have hr_pos : 0 < (υ * r : ℕ) + χ + 1 := by linarith [Nat.cast_nonneg (α := ℝ) (υ * r)]
  have hexp : ∫ w in Set.Ioi (0 : ℝ),
        Real.exp (-w) * w ^ χ * w ^ (υ * r) * (konhauserY χ υ n).eval w =
      Real.Gamma ((υ * r : ℕ) + χ + 1) / (n ! : ℝ) *
        ∑ m ∈ range (n + 1), (ascPochhammer ℝ m).eval ((υ * r : ℕ) + χ + 1) / (m ! : ℝ) *
          ∑ l ∈ range (m + 1), (-1 : ℝ) ^ l * (m.choose l : ℝ) *
            (ascPochhammer ℝ n).eval ((χ + (l : ℝ) + 1) / (υ : ℝ)) := by
    rw [show (fun w : ℝ ↦ Real.exp (-w) * w ^ χ * w ^ (υ * r) * (konhauserY χ υ n).eval w) =
          fun w ↦ ∑ m ∈ range (n + 1),
            (1 / (n ! : ℝ) * a m) * (Real.exp (-w) * w ^ χ * w ^ (υ * r + m)) from by
          ext w; rw [eval_konhauserY, ← mul_assoc _ (1 / (n ! : ℝ)), mul_sum]
          exact sum_congr rfl fun m _ ↦ by dsimp only [a]; rw [pow_add]; ring,
      integral_finsetSum _ hint, mul_sum]
    refine sum_congr rfl fun m _ ↦ ?_
    rw [integral_const_mul, integral_exp_neg_mul_rpow_mul_pow hχ (υ * r + m),
      show ((υ * r + m : ℕ) : ℝ) + χ + 1 = ((υ * r : ℕ) + χ + 1) + (m : ℝ) by push_cast; ring,
      gamma_add_nat_eq_ascPochhammer_mul hr_pos m]
    dsimp only [a]; ring
  let Q : ℝ[X] := (ascPochhammer ℝ n).comp (C ((χ + 1) / (υ : ℝ)) + C (1 / (υ : ℝ)) * X)
  have hQ_deg : Q.natDegree ≤ n := by
    refine natDegree_comp_le.trans ?_; rw [ascPochhammer_natDegree]
    have hlin : (C ((χ + 1) / (υ : ℝ)) + C (1 / (υ : ℝ)) * X).natDegree ≤ 1 :=
      (natDegree_add_le _ _).trans (max_le (by simp) ((natDegree_C_mul_le _ _).trans (by simp)))
    exact (Nat.mul_le_mul_left n hlin).trans (by simp)
  have hυ_ne : (υ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hQ_eval : ∀ l : ℕ,
      (ascPochhammer ℝ n).eval ((χ + (l : ℝ) + 1) / (υ : ℝ)) = Q.eval (l : ℝ) := fun l ↦ by
    simp only [Q, eval_comp, eval_add, eval_mul, eval_C, eval_X]; congr 1; field_simp [hυ_ne]; ring
  have hQ_neg : Q.eval (-((υ * r : ℕ) + χ + 1)) = (ascPochhammer ℝ n).eval (-(r : ℝ)) := by
    simp only [Q, eval_comp, eval_add, eval_mul, eval_C, eval_X]
    congr 1; push_cast; field_simp [hυ_ne]; ring
  rw [hexp]; simp_rw [hQ_eval]
  rw [sum_ascPochhammer_mul_alternating_eval hQ_deg ((υ * r : ℕ) + χ + 1), hQ_neg,
    ascPochhammer_eval_neg_eq_descPochhammer,
    show Real.Gamma ((υ * r : ℕ) + χ + 1) / (n ! : ℝ) *
        ((-1 : ℝ) ^ n * (descPochhammer ℝ n).eval (r : ℝ)) =
      (-1 : ℝ) ^ n * ((descPochhammer ℝ n).eval (r : ℝ) / (n ! : ℝ)) *
        Real.Gamma ((υ * r : ℕ) + χ + 1) by ring,
    ← Nat.cast_choose_eq_descPochhammer_div]

private lemma sum_alternating_choose_succ_nat {K : Type*} [CommRing K] (m n : ℕ) :
    ∑ j ∈ range (n + 1), (-1 : K) ^ j * ((m + 1).choose j : K) =
      (-1 : K) ^ n * (m.choose n : K) := by
  induction n with
  | zero => simp
  | succ k ih => rw [sum_range_succ, ih, Nat.choose_succ_succ', Nat.cast_add, pow_succ]; ring

/-- Closed-form `υ * r`-th moment of the partial sum `∑ j ≤ n, Y_j^{(χ)}(w; υ)` on `(0, ∞)`. -/
theorem integral_pow_mul_sum_konhauserY {χ : ℝ} (hχ : -1 < χ) {υ : ℕ} (hυ : 1 ≤ υ) (r n : ℕ) :
    ∫ w in Set.Ioi (0 : ℝ),
        Real.exp (-w) * w ^ χ * w ^ (υ * r) * (∑ j ∈ range (n + 1), (konhauserY χ υ j).eval w) =
      if r = 0 then Real.Gamma (χ + 1)
      else (-1 : ℝ) ^ n * ((r - 1).choose n : ℝ) * Real.Gamma ((υ * r : ℕ) + χ + 1) := by
  have hint : ∀ j ∈ range (n + 1), IntegrableOn
      (fun w : ℝ ↦ Real.exp (-w) * w ^ χ * w ^ (υ * r) * (konhauserY χ υ j).eval w)
      (Set.Ioi 0) := fun j _ ↦ integrableOn_pow_mul_konhauserY hχ υ j (υ * r)
  rw [show (fun w : ℝ ↦ Real.exp (-w) * w ^ χ * w ^ (υ * r) *
        ∑ j ∈ range (n + 1), (konhauserY χ υ j).eval w) =
      fun w ↦ ∑ j ∈ range (n + 1), Real.exp (-w) * w ^ χ * w ^ (υ * r) *
        (konhauserY χ υ j).eval w from by ext w; exact mul_sum _ _ _,
    integral_finsetSum _ hint,
    show ∑ j ∈ range (n + 1), ∫ w in Set.Ioi (0 : ℝ),
        Real.exp (-w) * w ^ χ * w ^ (υ * r) * (konhauserY χ υ j).eval w =
      (∑ j ∈ range (n + 1), (-1 : ℝ) ^ j * (r.choose j : ℝ)) *
        Real.Gamma ((υ * r : ℕ) + χ + 1) from by
      rw [sum_mul]; exact sum_congr rfl fun j _ ↦ integral_pow_mul_konhauserY hχ hυ r j]
  cases r with
  | zero =>
    rw [ite_eq_left rfl, sum_range_succ']
    have h0 : ∑ j ∈ range n, (-1 : ℝ) ^ (j + 1) * ((0 : ℕ).choose (j + 1) : ℝ) = 0 :=
      sum_eq_zero fun j _ ↦ by simp [Nat.choose_eq_zero_of_lt]
    rw [h0]; simp
  | succ m =>
    rw [ite_eq_right (Nat.succ_ne_zero m), sum_alternating_choose_succ_nat, Nat.succ_sub_one]

/-- Vanishing of the `υ * r`-th moment of the partial sum `∑ j ≤ n, Y_j^{(χ)}(w; υ)` for
`1 ≤ r ≤ n`. -/
theorem integral_pow_mul_sum_konhauserY_eq_zero {χ : ℝ} (hχ : -1 < χ) {υ : ℕ} (hυ : 1 ≤ υ)
    {r n : ℕ} (hr : 1 ≤ r) (hrn : r ≤ n) :
    ∫ w in Set.Ioi (0 : ℝ),
        Real.exp (-w) * w ^ χ * w ^ (υ * r) * (∑ j ∈ range (n + 1), (konhauserY χ υ j).eval w) =
      0 := by
  rw [integral_pow_mul_sum_konhauserY hχ hυ r n, ite_eq_right (by omega : r ≠ 0),
    Nat.choose_eq_zero_of_lt (by omega : r - 1 < n), Nat.cast_zero, mul_zero, zero_mul]

/-- For `-1 < χ`, the product `exp (-w) * w ^ χ * Z_s^{(χ)}(w; υ) * Y_n^{(χ)}(w; υ)` is
integrable on `(0, ∞)`. -/
theorem integrableOn_konhauserZ_mul_konhauserY {χ : ℝ} (hχ : -1 < χ) (υ s n : ℕ) :
    IntegrableOn (fun w : ℝ ↦
        Real.exp (-w) * w ^ χ * (konhauserZ χ υ s).eval w * (konhauserY χ υ n).eval w)
      (Set.Ioi 0) := by
  have hsum : IntegrableOn (fun w : ℝ ↦ ∑ l ∈ range (s + 1),
      (Real.Gamma ((υ * s : ℕ) + χ + 1) / (s ! : ℝ) *
        ((-1 : ℝ) ^ l * (s.choose l : ℝ) / Real.Gamma ((υ * l : ℕ) + χ + 1))) *
        (Real.exp (-w) * w ^ χ * w ^ (υ * l) * (konhauserY χ υ n).eval w)) (Set.Ioi 0) :=
    integrable_finsetSum _ fun l _ ↦ (integrableOn_pow_mul_konhauserY hχ υ n (υ * l)).const_mul _
  refine hsum.congr_fun (fun w _ ↦ ?_) measurableSet_Ioi
  dsimp only; rw [eval_konhauserZ, ← mul_assoc (Real.exp (-w) * w ^ χ), mul_sum, sum_mul]
  exact sum_congr rfl fun l _ ↦ by ring

/-- **Konhauser biorthogonality and normalization on `(0, ∞)`**:
for `-1 < χ` and `1 ≤ υ`,
`∫₀^∞ exp (-w) * w ^ χ * Z_s^{(χ)}(w; υ) * Y_n^{(χ)}(w; υ) dw = (Γ(υ s + χ + 1) / s!) δ_{n, s}`. -/
theorem integral_konhauserZ_mul_konhauserY {χ : ℝ} (hχ : -1 < χ) {υ : ℕ} (hυ : 1 ≤ υ)
    (s n : ℕ) :
    ∫ w in Set.Ioi (0 : ℝ),
        Real.exp (-w) * w ^ χ * (konhauserZ χ υ s).eval w * (konhauserY χ υ n).eval w =
      if n = s then Real.Gamma ((υ * s : ℕ) + χ + 1) / (s ! : ℝ) else 0 := by
  let c : ℕ → ℝ := fun l ↦ Real.Gamma ((υ * s : ℕ) + χ + 1) / (s ! : ℝ) *
    ((-1 : ℝ) ^ l * (s.choose l : ℝ) / Real.Gamma ((υ * l : ℕ) + χ + 1))
  have hint : ∀ l ∈ range (s + 1), IntegrableOn
      (fun w : ℝ ↦ c l * (Real.exp (-w) * w ^ χ * w ^ (υ * l) * (konhauserY χ υ n).eval w))
      (Set.Ioi 0) :=
    fun l _ ↦ (integrableOn_pow_mul_konhauserY hχ υ n (υ * l)).const_mul _
  have hcalc : ∫ w in Set.Ioi (0 : ℝ),
        Real.exp (-w) * w ^ χ * (konhauserZ χ υ s).eval w * (konhauserY χ υ n).eval w =
      Real.Gamma ((υ * s : ℕ) + χ + 1) / (s ! : ℝ) * (-1 : ℝ) ^ n *
        ∑ l ∈ range (s + 1), (-1 : ℝ) ^ l * (s.choose l : ℝ) * Ring.choose (l : ℝ) n := by
    rw [show (fun w : ℝ ↦
          Real.exp (-w) * w ^ χ * (konhauserZ χ υ s).eval w * (konhauserY χ υ n).eval w) =
        fun w ↦ ∑ l ∈ range (s + 1),
          c l * (Real.exp (-w) * w ^ χ * w ^ (υ * l) * (konhauserY χ υ n).eval w) from by
          ext w; rw [eval_konhauserZ, ← mul_assoc (Real.exp (-w) * w ^ χ), mul_sum, sum_mul]
          exact sum_congr rfl fun l _ ↦ by dsimp only [c]; ring,
      integral_finsetSum _ hint, mul_sum]
    refine sum_congr rfl fun l _ ↦ ?_
    have hΓ_ne : Real.Gamma ((υ * l : ℕ) + χ + 1) ≠ 0 :=
      (Real.Gamma_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) (υ * l)])).ne'
    rw [integral_const_mul, integral_pow_mul_konhauserY hχ hυ l n, Ring.choose_natCast]
    dsimp only [c]; field_simp [hΓ_ne]
  rw [hcalc, sum_alternating_choose_mul_ring_choose]
  by_cases hns : n = s
  · subst hns; rw [ite_eq_left rfl, ite_eq_left rfl, mul_assoc, ← pow_add, ← two_mul, pow_mul,
      neg_one_sq, one_pow, mul_one]
  · rw [ite_eq_right hns, ite_eq_right (Ne.symm hns), mul_zero]

/-- For `-1 < χ` and `1 ≤ υ`, the Konhauser polynomials `konhauserZ χ υ` and `konhauserY χ υ`
are biorthogonal on `(0, ∞)` against the weight `w ↦ exp (-w) * w ^ χ`. -/
theorem isBiorthogonalOn_konhauser {χ : ℝ} (hχ : -1 < χ) {υ : ℕ} (hυ : 1 ≤ υ) :
    IsBiorthogonalOn volume (Set.Ioi 0) (fun w ↦ Real.exp (-w) * w ^ χ)
      (konhauserZ χ υ) (konhauserY χ υ) := by
  rw [isBiorthogonalOn_iff]
  refine fun s n ↦ ⟨integrableOn_konhauserZ_mul_konhauserY hχ υ s n, fun hsn ↦ ?_, fun hsn ↦ ?_⟩
  · rw [integral_konhauserZ_mul_konhauserY hχ hυ s n, ite_eq_right hsn.symm]
  · subst hsn; rw [integral_konhauserZ_mul_konhauserY hχ hυ s s, ite_eq_left rfl]
    exact (div_pos (Real.Gamma_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) (υ * s)]))
      (Nat.cast_pos.mpr (Nat.factorial_pos s))).ne'

/-- Non-vacuity witness at `χ = 0`, `υ = 2`, `s = 1` (non-Laguerre case):
`Z_1^{(0)}(X; 2) = 2 - X^2`, `Y_1^{(0)}(X; 2) = 1/2 - (1/2) X`, their weighted integral on
`(0, ∞)` equals `2`, and `IsBiorthogonalOn` holds on `(0, ∞)`. -/
private theorem konhauser_witness_two_one :
    konhauserZ 0 2 1 = C 2 - X ^ 2 ∧
      konhauserY 0 2 1 = C (1 / 2) - C (1 / 2) * X ∧
      ∫ w in Set.Ioi (0 : ℝ),
        Real.exp (-w) * w ^ (0 : ℝ) * (konhauserZ 0 2 1).eval w * (konhauserY 0 2 1).eval w =
          2 ∧
      IsBiorthogonalOn volume (Set.Ioi 0) (fun w ↦ Real.exp (-w) * w ^ (0 : ℝ))
        (konhauserZ 0 2) (konhauserY 0 2) := by
  have hΓ3 : Real.Gamma (2 + 1 : ℝ) = 2 := by
    rw [show (2 + 1 : ℝ) = ((2 : ℕ) : ℝ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]; norm_num
  refine ⟨?_, ?_, ?_, isBiorthogonalOn_konhauser (by norm_num) (by omega)⟩
  · rw [konhauserZ, sum_range_succ, sum_range_one]
    simp only [Nat.mul_zero, Nat.cast_zero, Nat.cast_ofNat, zero_add, add_zero, Nat.factorial_one,
      Nat.cast_one, div_one, pow_zero, pow_one, Nat.choose_zero_right, Nat.choose_self,
      Real.Gamma_one, div_self one_ne_zero, mul_one, hΓ3]
    rw [mul_add, ← mul_assoc, ← C_mul, ← C_mul]; norm_num; ring
  · rw [konhauserY]
    simp only [sum_range_succ, sum_range_zero, zero_add, Nat.factorial_zero, Nat.factorial_one,
      Nat.cast_one, div_one, one_mul, pow_zero, pow_one, Nat.choose_zero_right, Nat.choose_self,
      ascPochhammer_one, eval_X, Nat.cast_zero, Nat.cast_ofNat]
    norm_num; ring
  · rw [integral_konhauserZ_mul_konhauserY (by norm_num) (by omega)]
    simpa [↓reduceIte, Nat.mul_one, add_zero, Nat.factorial_one, Nat.cast_one, div_one] using hΓ3

end Orthogonality
end PaperLib.Polynomial
