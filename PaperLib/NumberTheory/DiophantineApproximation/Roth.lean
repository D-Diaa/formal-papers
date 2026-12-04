module

public import TauCeti.NumberTheory.DiophantineApproximation.BadlyApproximable

import PaperLib.NumberTheory.DiophantineApproximation.BadlyApproximable
import TauCeti.NumberTheory.DiophantineApproximation.Roth.Theorem

/-!
# Roth's Theorem in Denominator Form, Quadratic Base Cases, and Sharpness

This module develops classical denominator-form formulations of Roth's theorem on rational
approximations to real algebraic numbers on top of Layer 2's height-form proof
(`TauCeti.NumberTheory.DiophantineApproximation.Roth.Theorem`), together with elementary
degree-2 Liouville base cases and sharpness counterexamples showing that neither the exponent
margin $\varepsilon > 0$ nor the algebraicity hypothesis can be dropped:

- **Denominator-form Roth's theorem**: for every real algebraic number $\alpha$ and every
  $\varepsilon > 0$, only finitely many rationals $r \in \mathbb{Q}$ satisfy
  $|\alpha - r| \le \mathrm{den}(r)^{-(2 + \varepsilon)}$
  (`IsAlgebraic.finite_rat_abs_sub_le_den_rpow_neg`), equivalently only finitely many reduced
  integer-natural pairs $(p, q)$ satisfy $|\alpha - p / q| \le q^{-(2 + \varepsilon)}$
  (`IsAlgebraic.finite_int_nat_abs_sub_div_le_rpow_neg`), and there exists a constant $c > 0$
  with $c \cdot \mathrm{den}(r)^{-(2 + \varepsilon)} \le |\alpha - r|$ for all
  $r \in \mathbb{Q}$ with $r \neq \alpha$
  (`IsAlgebraic.exists_pos_mul_den_rpow_neg_le_abs_sub`), yielding
  $c \cdot q^{-(2 + \varepsilon)} \le |\alpha - p / q|$ for all $p \in \mathbb{Z}$ and $q > 0$
  whenever $\alpha$ is algebraic and irrational
  (`IsAlgebraic.exists_pos_mul_rpow_neg_le_abs_sub_div`).
- **Elementary quadratic irrational base cases ($\mu = 2$)**: without invoking Roth's theorem,
  every badly approximable number satisfies denominator-form finiteness for all $\varepsilon > 0$
  (`TauCeti.BadlyApproximable.finite_rat_abs_sub_le_den_rpow_neg`), every real quadratic
  irrational satisfies an explicit $c / q^2$ lower bound and has irrationality exponent $2$
  (`IsAlgebraic.exists_pos_mul_den_sq_inv_le_abs_sub_of_natDegree_eq_two`,
  `IsAlgebraic.irrationalityExponent_eq_two_of_natDegree_eq_two`), with concrete explicit
  witnesses at $\sqrt{2}$ (`Real.one_div_le_abs_sub_div_sqrt_two`,
  `Real.abs_sub_rat_ge_of_sqrt_two`, `Real.irrationalityExponent_sqrt_two`,
  `Real.finite_rat_abs_sub_sqrt_two_le`) and the golden ratio $\varphi = (1 + \sqrt{5}) / 2$
  (`Real.abs_sub_rat_ge_of_goldenRatio`, `Real.irrationalityExponent_goldenRatio`,
  `Real.finite_rat_abs_sub_goldenRatio_le`).
- **Sharpness and hypothesis-necessity counterexamples**: by Dirichlet's approximation theorem,
  every irrational $\alpha$ (in particular the algebraic irrational $\sqrt{2}$) has infinitely
  many rationals $r$ with $|\alpha - r| < \mathrm{den}(r)^{-2}$
  (`Irrational.infinite_rat_abs_sub_lt_inv_den_sq`,
  `Irrational.infinite_rat_abs_sub_le_den_rpow_neg_two`,
  `Real.infinite_rat_abs_sub_sqrt_two_le_den_rpow_neg_two`,
  `Real.exists_isAlgebraic_irrational_infinite_rat_abs_sub_le_den_rpow_neg_two`), refuting
  $\varepsilon = 0$; conversely, every Liouville number (in particular `liouvilleNumber 2`)
  violates both the finiteness and lower-bound conclusions of Roth's theorem at every real
  exponent $\kappa$ (`Liouville.infinite_rat_abs_sub_le_den_rpow_neg`,
  `Liouville.not_exists_pos_mul_den_rpow_neg_le_abs_sub`,
  `Real.infinite_rat_abs_sub_liouvilleNumber_two_le_den_rpow_neg`,
  `Real.exists_not_isAlgebraic_infinite_rat_abs_sub_le_den_rpow_neg`), showing that algebraicity
  cannot be dropped.

## Main declarations

- `IsAlgebraic.finite_rat_abs_sub_le_den_rpow_neg`,
  `IsAlgebraic.exists_pos_mul_den_rpow_neg_le_abs_sub`,
  `IsAlgebraic.finite_int_nat_abs_sub_div_le_rpow_neg`,
  `IsAlgebraic.exists_pos_mul_rpow_neg_le_abs_sub_div`: denominator-form and reduced-pair
  formulations of Roth's theorem.
- `TauCeti.BadlyApproximable.finite_rat_abs_sub_le_den_rpow_neg`,
  `IsAlgebraic.exists_pos_mul_den_sq_inv_le_abs_sub_of_natDegree_eq_two`,
  `IsAlgebraic.irrationalityExponent_eq_two_of_natDegree_eq_two`: elementary degree-2 Liouville
  base cases.
- `Real.one_div_le_abs_sub_div_sqrt_two`, `Real.abs_sub_rat_ge_of_sqrt_two`,
  `Real.irrationalityExponent_sqrt_two`, `Real.finite_rat_abs_sub_sqrt_two_le`,
  `Real.abs_sub_rat_ge_of_goldenRatio`, `Real.irrationalityExponent_goldenRatio`,
  `Real.finite_rat_abs_sub_goldenRatio_le`: concrete quadratic irrational witnesses at $\sqrt{2}$
  and the golden ratio.
- `Irrational.infinite_rat_abs_sub_lt_inv_den_sq`,
  `Irrational.infinite_rat_abs_sub_le_den_rpow_neg_two`,
  `Real.infinite_rat_abs_sub_sqrt_two_le_den_rpow_neg_two`,
  `Real.exists_isAlgebraic_irrational_infinite_rat_abs_sub_le_den_rpow_neg_two`: Dirichlet
  exponent-$2$ sharpness ($\varepsilon = 0$ fails).
- `Liouville.infinite_rat_abs_sub_le_den_rpow_neg`,
  `Liouville.not_exists_pos_mul_den_rpow_neg_le_abs_sub`,
  `Real.infinite_rat_abs_sub_liouvilleNumber_two_le_den_rpow_neg`,
  `Real.exists_not_isAlgebraic_infinite_rat_abs_sub_le_den_rpow_neg`: Liouville transcendental
  counterexamples showing algebraicity cannot be dropped.
-/

public section

open Real
open scoped ENNReal

namespace TauCeti

/-! ### Denominator-form Roth's theorem -/

/-- **Roth's theorem in denominator form**: if `α : ℝ` is algebraic over `ℚ` and `ε > 0`, then
only finitely many rational numbers `r : ℚ` satisfy `|α - r| ≤ r.den ^ (-(2 + ε))`. -/
theorem _root_.IsAlgebraic.finite_rat_abs_sub_le_den_rpow_neg {α : ℝ}
    (hα : IsAlgebraic ℚ α) {ε : ℝ} (hε : 0 < ε) :
    {r : ℚ | |α - (r : ℝ)| ≤ (r.den : ℝ) ^ (-(2 + ε))}.Finite := by
  by_contra hinf
  have hfin : {r : ℚ | r.den ≤ 1 ∧ (r : ℝ) ∈ Metric.closedBall α 1}.Finite :=
    (Metric.isBounded_closedBall (x := α) (r := 1)).finite_setOf_rat_den_le 1
  have hlt : {r : ℚ | |α - (r : ℝ)| < (r.den : ℝ) ^ (-(2 + ε / 2))}.Infinite := by
    refine (Set.Infinite.sdiff hinf hfin).mono ?_
    rintro r ⟨hr, hrnot⟩
    rw [Set.mem_ofPred_eq] at hr ⊢
    have hden1 : (1 : ℝ) ≤ r.den := by exact_mod_cast r.pos
    have hball : (r : ℝ) ∈ Metric.closedBall α 1 := by
      rw [Metric.mem_closedBall, Real.dist_eq, abs_sub_comm]
      exact hr.trans (rpow_le_one_of_one_le_of_nonpos hden1 (by linarith))
    have hden_gt : (1 : ℝ) < r.den := by
      have : ¬r.den ≤ 1 := fun hle ↦ hrnot ⟨hle, hball⟩
      exact_mod_cast Nat.lt_of_not_ge this
    exact hr.trans_lt (rpow_lt_rpow_of_exponent_lt hden_gt (by linarith))
  exact hα.not_liouvilleWith (p := 2 + ε / 2) (by linarith) hlt.liouvilleWith_of_abs_sub_lt_rpow_neg

/-- **Roth's theorem as a denominator lower bound**: if `α : ℝ` is algebraic over `ℚ` and `ε > 0`,
then there exists `c > 0` such that `c * r.den ^ (-(2 + ε)) ≤ |α - r|` for every `r : ℚ` with
`(r : ℝ) ≠ α`. -/
theorem _root_.IsAlgebraic.exists_pos_mul_den_rpow_neg_le_abs_sub {α : ℝ}
    (hα : IsAlgebraic ℚ α) {ε : ℝ} (hε : 0 < ε) :
    ∃ c > (0 : ℝ), ∀ r : ℚ, (r : ℝ) ≠ α → c * (r.den : ℝ) ^ (-(2 + ε)) ≤ |α - (r : ℝ)| := by
  set S : Set ℚ := {r : ℚ | |α - (r : ℝ)| ≤ (r.den : ℝ) ^ (-(2 + ε)) ∧ (r : ℝ) ≠ α}
  have hS : S.Finite :=
    (hα.finite_rat_abs_sub_le_den_rpow_neg hε).subset fun _ hr ↦ hr.1
  obtain ⟨c₀, hc₀, hmin⟩ :
      ∃ c₀ > (0 : ℝ), ∀ r ∈ S, c₀ ≤ |α - (r : ℝ)| * (r.den : ℝ) ^ (2 + ε) := by
    rcases S.eq_empty_or_nonempty with hS0 | hSne
    · exact ⟨1, one_pos, by simp [hS0]⟩
    obtain ⟨r₀, hr₀, hrmin⟩ := Set.exists_min_image S
      (fun r : ℚ ↦ |α - (r : ℝ)| * (r.den : ℝ) ^ (2 + ε)) hS hSne
    have hden₀ : (0 : ℝ) < r₀.den := by exact_mod_cast r₀.pos
    exact ⟨_, mul_pos (abs_pos.mpr (sub_ne_zero.mpr hr₀.2.symm))
      (rpow_pos_of_pos hden₀ (2 + ε)), hrmin⟩
  refine ⟨min c₀ 1, lt_min hc₀ one_pos, fun r hrα ↦ ?_⟩
  have hden : (0 : ℝ) < r.den := by exact_mod_cast r.pos
  have hpow : (0 : ℝ) < (r.den : ℝ) ^ (2 + ε) := rpow_pos_of_pos hden (2 + ε)
  rw [rpow_neg hden.le, ← div_eq_mul_inv, div_le_iff₀ hpow]
  by_cases hrS : r ∈ S
  · exact (min_le_left _ _).trans (hmin r hrS)
  · have hlt : (r.den : ℝ) ^ (-(2 + ε)) < |α - (r : ℝ)| :=
      lt_of_not_ge fun hle ↦ hrS ⟨hle, hrα⟩
    rw [rpow_neg hden.le, inv_lt_iff_one_lt_mul₀' hpow] at hlt
    exact (min_le_right _ _).trans (by linarith)

/-- **Roth's theorem for reduced integer-natural pairs**: if `α : ℝ` is algebraic over `ℚ` and
`ε > 0`, then only finitely many pairs `(p, q) ∈ ℤ × ℕ` with `0 < q` and `Nat.Coprime p.natAbs q`
satisfy `|α - p / q| ≤ q ^ (-(2 + ε))`. -/
theorem _root_.IsAlgebraic.finite_int_nat_abs_sub_div_le_rpow_neg {α : ℝ}
    (hα : IsAlgebraic ℚ α) {ε : ℝ} (hε : 0 < ε) :
    {pq : ℤ × ℕ | 0 < pq.2 ∧ pq.1.natAbs.Coprime pq.2 ∧
      |α - (pq.1 : ℝ) / (pq.2 : ℝ)| ≤ (pq.2 : ℝ) ^ (-(2 + ε))}.Finite := by
  refine ((hα.finite_rat_abs_sub_le_den_rpow_neg hε).image fun r : ℚ ↦ (r.num, r.den)).subset ?_
  rintro ⟨p, q⟩ ⟨hq, hcop, hle⟩
  refine ⟨Rat.mk' p q hq.ne' hcop, ?_, rfl⟩
  rw [Set.mem_ofPred_eq, Rat.cast_mk']
  exact hle

/-- **Roth's theorem as a lower bound for all fractions**: if `α : ℝ` is algebraic over `ℚ`,
irrational, and `ε > 0`, then there exists `c > 0` such that
`c * q ^ (-(2 + ε)) ≤ |α - p / q|` for every `p : ℤ` and `q : ℕ` with `0 < q`. -/
theorem _root_.IsAlgebraic.exists_pos_mul_rpow_neg_le_abs_sub_div {α : ℝ}
    (hα : IsAlgebraic ℚ α) (hα_irr : Irrational α) {ε : ℝ} (hε : 0 < ε) :
    ∃ c > (0 : ℝ), ∀ (p : ℤ) (q : ℕ), 0 < q →
      c * (q : ℝ) ^ (-(2 + ε)) ≤ |α - (p : ℝ) / (q : ℝ)| := by
  obtain ⟨c, hc, hbound⟩ := hα.exists_pos_mul_den_rpow_neg_le_abs_sub hε
  refine ⟨c, hc, fun p q hq ↦ ?_⟩
  set r : ℚ := (p : ℚ) / q
  have hden : r.den ≤ q := by
    have hdvd := Rat.den_dvd p q
    rw [Rat.divInt_eq_div] at hdvd
    exact Nat.le_of_dvd hq (Int.natCast_dvd_natCast.mp hdvd)
  have hr_cast : (r : ℝ) = (p : ℝ) / (q : ℝ) := by simp [r]
  have hpow : (q : ℝ) ^ (-(2 + ε)) ≤ (r.den : ℝ) ^ (-(2 + ε)) :=
    rpow_le_rpow_of_nonpos (by exact_mod_cast r.pos) (by exact_mod_cast hden) (by linarith)
  calc c * (q : ℝ) ^ (-(2 + ε))
      ≤ c * (r.den : ℝ) ^ (-(2 + ε)) := mul_le_mul_of_nonneg_left hpow hc.le
    _ ≤ |α - (r : ℝ)| := hbound r (hα_irr.ne_rat r).symm
    _ = |α - (p : ℝ) / (q : ℝ)| := by rw [hr_cast]

/-! ### Elementary quadratic irrational Liouville base cases (`μ = 2`) -/

/-- **Effective denominator-form finiteness for badly approximable numbers**: if `α : ℝ` is badly
approximable and `ε > 0`, then only finitely many rationals `r : ℚ` satisfy
`|α - r| ≤ r.den ^ (-(2 + ε))`. This elementary proof does not invoke Roth's theorem. -/
theorem BadlyApproximable.finite_rat_abs_sub_le_den_rpow_neg {α : ℝ}
    (hα : BadlyApproximable α) {ε : ℝ} (hε : 0 < ε) :
    {r : ℚ | |α - (r : ℝ)| ≤ (r.den : ℝ) ^ (-(2 + ε))}.Finite := by
  obtain ⟨c, hc, hbound⟩ := badlyApproximable_iff_forall_ratCast.mp hα
  set N : ℕ := ⌈c⁻¹ ^ ε⁻¹⌉₊
  refine ((Metric.isBounded_closedBall (x := α) (r := 1)).finite_setOf_rat_den_le N).subset ?_
  intro r hr
  rw [Set.mem_ofPred_eq] at hr
  have hden_pos : (0 : ℝ) < r.den := by exact_mod_cast r.pos
  have hden1 : (1 : ℝ) ≤ r.den := by exact_mod_cast r.pos
  have hball : (r : ℝ) ∈ Metric.closedBall α 1 := by
    rw [Metric.mem_closedBall, Real.dist_eq, abs_sub_comm]
    exact hr.trans (rpow_le_one_of_one_le_of_nonpos hden1 (by linarith))
  refine ⟨?_, hball⟩
  have hle : c / (r.den : ℝ) ^ 2 ≤ (r.den : ℝ) ^ (-(2 + ε)) := (hbound r).trans hr
  have hmul : c ≤ (r.den : ℝ) ^ (-ε) := by
    have h1 := (div_le_iff₀ (sq_pos_of_pos hden_pos)).mp hle
    calc c ≤ (r.den : ℝ) ^ (-(2 + ε)) * (r.den : ℝ) ^ 2 := h1
      _ = (r.den : ℝ) ^ (-(2 + ε)) * (r.den : ℝ) ^ (2 : ℝ) := by rw [rpow_two]
      _ = (r.den : ℝ) ^ (-(2 + ε) + 2) := (rpow_add hden_pos _ _).symm
      _ = (r.den : ℝ) ^ (-ε) := by ring_nf
  have hpow : (r.den : ℝ) ^ ε ≤ c⁻¹ := by
    rw [rpow_neg hden_pos.le] at hmul
    exact (le_inv_comm₀ (rpow_pos_of_pos hden_pos ε) hc).mpr hmul
  have hden_le : (r.den : ℝ) ≤ c⁻¹ ^ ε⁻¹ := by
    calc (r.den : ℝ) = ((r.den : ℝ) ^ ε) ^ ε⁻¹ := by
          rw [← rpow_mul hden_pos.le, mul_inv_cancel₀ hε.ne', rpow_one]
      _ ≤ c⁻¹ ^ ε⁻¹ := rpow_le_rpow (rpow_nonneg hden_pos.le ε) hpow (inv_nonneg.mpr hε.le)
  exact_mod_cast hden_le.trans (Nat.le_ceil _)

/-- **Elementary degree-2 Liouville lower bound**: if `α : ℝ` is algebraic over `ℚ` with minimal
polynomial of degree `2`, then there exists `c > 0` such that `c / r.den ^ 2 ≤ |α - r|` for every
rational `r : ℚ`. -/
theorem _root_.IsAlgebraic.exists_pos_mul_den_sq_inv_le_abs_sub_of_natDegree_eq_two {α : ℝ}
    (hα : IsAlgebraic ℚ α) (hdeg : (minpoly ℚ α).natDegree = 2) :
    ∃ c > (0 : ℝ), ∀ r : ℚ, c / (r.den : ℝ) ^ 2 ≤ |α - (r : ℝ)| := by
  have hirr : Irrational α := by
    rintro ⟨r, rfl⟩
    have h1 : (minpoly ℚ (r : ℝ)).natDegree = 1 :=
      minpoly.natDegree_eq_one_iff.mpr ⟨r, eq_ratCast (algebraMap ℚ ℝ) r⟩
    omega
  have hbad : BadlyApproximable α :=
    hirr.badlyApproximable_of_aeval_eq_zero (primitiveMinpoly_ne_zero α)
      (by rw [natDegree_primitiveMinpoly, hdeg]) (aeval_primitiveMinpoly hα)
  exact badlyApproximable_iff_forall_ratCast.mp hbad

/-- **Elementary degree-2 irrationality exponent**: every real algebraic number whose minimal
polynomial over `ℚ` has degree `2` has irrationality exponent `2`, proved via Liouville's degree-2
inequality and Dirichlet's theorem without invoking Roth's theorem. -/
theorem _root_.IsAlgebraic.irrationalityExponent_eq_two_of_natDegree_eq_two {α : ℝ}
    (hα : IsAlgebraic ℚ α) (hdeg : (minpoly ℚ α).natDegree = 2) :
    irrationalityExponent α = 2 :=
  (badlyApproximable_iff_forall_ratCast.mpr
    (hα.exists_pos_mul_den_sq_inv_le_abs_sub_of_natDegree_eq_two hdeg)).irrationalityExponent_eq

end TauCeti

namespace Real

/-! ### Explicit quadratic irrational witnesses: `√2` and `Real.goldenRatio` -/

/-- **Explicit elementary Diophantine lower bound for `√2` over all fractions**: for every
`p : ℤ` and `q : ℕ` with `0 < q`, `1 / ((2 * √2 + 1) * q ^ 2) ≤ |√2 - p / q|`. -/
theorem one_div_le_abs_sub_div_sqrt_two (p : ℤ) {q : ℕ} (hq : 0 < q) :
    1 / ((2 * √2 + 1) * (q : ℝ) ^ 2) ≤ |√2 - (p : ℝ) / (q : ℝ)| := by
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hsqrt2 : (0 : ℝ) < √2 := sqrt_pos.mpr two_pos
  have hconst_pos : (0 : ℝ) < 2 * √2 + 1 := by positivity
  by_cases hfar : 1 ≤ |√2 - (p : ℝ) / (q : ℝ)|
  · refine le_trans ?_ hfar
    rw [div_le_one (by positivity)]
    have hqsq : (1 : ℝ) ≤ (q : ℝ) ^ 2 := by nlinarith
    nlinarith
  · push Not at hfar
    have hne : p ^ 2 - 2 * (q : ℤ) ^ 2 ≠ 0 := by
      intro h0
      have h0R : (p : ℝ) ^ 2 = 2 * (q : ℝ) ^ 2 := by
        have hcast : (p : ℝ) ^ 2 - 2 * (q : ℝ) ^ 2 = 0 := by exact_mod_cast h0
        linarith
      have hdiv_sq : ((p : ℝ) / q) ^ 2 = 2 := by
        rw [div_pow, h0R, mul_div_cancel_right₀ _ (pow_ne_zero 2 hqR.ne')]
      have habs_eq : |(p : ℝ) / q| = √2 := by
        rw [← sqrt_sq_eq_abs, hdiv_sq]
      exact irrational_sqrt_two.ne_rat (|(p : ℚ) / q|) (by simpa [Rat.cast_abs] using habs_eq.symm)
    have h1 : (1 : ℝ) ≤ |(p : ℝ) ^ 2 - 2 * (q : ℝ) ^ 2| := by
      exact_mod_cast Int.one_le_abs hne
    have hfac : (p : ℝ) ^ 2 - 2 * (q : ℝ) ^ 2 =
        (q : ℝ) ^ 2 * ((p : ℝ) / q - √2) * ((p : ℝ) / q + √2) := by
      have hsq2 : (√2 : ℝ) ^ 2 = 2 := sq_sqrt (by norm_num)
      field_simp
      nlinarith [hsq2]
    have hsum_le : |(p : ℝ) / q + √2| ≤ 2 * √2 + 1 := by
      have h1' := abs_sub_abs_le_abs_sub ((p : ℝ) / q) √2
      rw [abs_sub_comm, abs_of_pos hsqrt2] at h1'
      have h2' : |(p : ℝ) / q| ≤ √2 + 1 := by linarith
      calc |(p : ℝ) / q + √2| ≤ |(p : ℝ) / q| + |√2| := abs_add_le _ _
        _ = |(p : ℝ) / q| + √2 := by rw [abs_of_pos hsqrt2]
        _ ≤ 2 * √2 + 1 := by linarith
    have hkey : 1 ≤ (2 * √2 + 1) * (q : ℝ) ^ 2 * |√2 - (p : ℝ) / q| := by
      calc (1 : ℝ) ≤ |(p : ℝ) ^ 2 - 2 * (q : ℝ) ^ 2| := h1
        _ = |(q : ℝ) ^ 2 * ((p : ℝ) / q - √2) * ((p : ℝ) / q + √2)| := by rw [hfac]
        _ = (q : ℝ) ^ 2 * |√2 - (p : ℝ) / q| * |(p : ℝ) / q + √2| := by
            rw [abs_mul, abs_mul, abs_of_pos (sq_pos_of_pos hqR), abs_sub_comm]
        _ ≤ (q : ℝ) ^ 2 * |√2 - (p : ℝ) / q| * (2 * √2 + 1) := by gcongr
        _ = (2 * √2 + 1) * (q : ℝ) ^ 2 * |√2 - (p : ℝ) / q| := by ring
    exact (div_le_iff₀' (by positivity)).mpr hkey

/-- **Explicit elementary Diophantine lower bound for `√2`**: every rational number `r : ℚ`
satisfies `1 / ((2 * √2 + 1) * r.den ^ 2) ≤ |√2 - r|`. -/
theorem abs_sub_rat_ge_of_sqrt_two (r : ℚ) :
    1 / ((2 * √2 + 1) * (r.den : ℝ) ^ 2) ≤ |√2 - (r : ℝ)| := by
  simpa only [Rat.cast_def] using one_div_le_abs_sub_div_sqrt_two r.num r.pos

/-- The irrationality exponent of `√2` is `2` (proved elementarily from bad approximability). -/
theorem irrationalityExponent_sqrt_two : TauCeti.irrationalityExponent √2 = 2 :=
  TauCeti.badlyApproximable_sqrt_two.irrationalityExponent_eq

/-- For every `ε > 0`, only finitely many rational numbers `r : ℚ` satisfy
`|√2 - r| ≤ r.den ^ (-(2 + ε))` (proved elementarily without Roth's theorem). -/
theorem finite_rat_abs_sub_sqrt_two_le {ε : ℝ} (hε : 0 < ε) :
    {r : ℚ | |√2 - (r : ℝ)| ≤ (r.den : ℝ) ^ (-(2 + ε))}.Finite :=
  TauCeti.badlyApproximable_sqrt_two.finite_rat_abs_sub_le_den_rpow_neg hε

/-- **Explicit elementary Diophantine lower bound for the golden ratio**: every rational number
`r : ℚ` satisfies `1 / ((√5 + 1 / 2) * r.den ^ 2) ≤ |Real.goldenRatio - r|`. -/
theorem abs_sub_rat_ge_of_goldenRatio (r : ℚ) :
    1 / ((√5 + 1 / 2) * (r.den : ℝ) ^ 2) ≤ |goldenRatio - (r : ℝ)| := by
  have hden_pos : (0 : ℝ) < r.den := by exact_mod_cast r.pos
  have hden1 : (1 : ℝ) ≤ r.den := by exact_mod_cast r.pos
  have hsqrt5 : (0 : ℝ) < √5 := sqrt_pos.mpr (by norm_num)
  have hlo := one_div_sqrt_five_add_one_div_two_mul_le_mul_distInt_goldenRatio r.pos
  have hconst : 1 / (√5 + 1 / 2) ≤ 1 / (√5 + 1 / (2 * (r.den : ℝ))) := by
    refine one_div_le_one_div_of_le (by positivity) ?_
    have hfrac : 1 / (2 * (r.den : ℝ)) ≤ 1 / 2 := by
      refine one_div_le_one_div_of_le two_pos ?_
      linarith
    linarith
  have hdist : (r.den : ℝ) * distInt (r.den * goldenRatio) ≤
      (r.den : ℝ) ^ 2 * |goldenRatio - (r : ℝ)| := by
    have hnum : (r.den : ℝ) * (r : ℝ) = (r.num : ℝ) := by
      rw [Rat.cast_def]; field_simp
    calc (r.den : ℝ) * distInt (r.den * goldenRatio)
        ≤ (r.den : ℝ) * |(r.den : ℝ) * goldenRatio - r.num| :=
          mul_le_mul_of_nonneg_left (distInt_le_abs_sub_int _ r.num) hden_pos.le
      _ = (r.den : ℝ) ^ 2 * |goldenRatio - (r : ℝ)| := by
          rw [← hnum, ← mul_sub, abs_mul, abs_of_pos hden_pos, ← mul_assoc, sq]
  have hstep : 1 / (√5 + 1 / 2) ≤ (r.den : ℝ) ^ 2 * |goldenRatio - (r : ℝ)| :=
    (hconst.trans hlo).trans hdist
  rw [div_mul_eq_div_div, div_le_iff₀ (sq_pos_of_pos hden_pos), mul_comm]
  exact hstep

private lemma badlyApproximable_goldenRatio : TauCeti.BadlyApproximable goldenRatio := by
  refine TauCeti.badlyApproximable_iff_forall_ratCast.mpr
    ⟨1 / (√5 + 1 / 2), by positivity, fun r ↦ ?_⟩
  simpa only [div_div] using abs_sub_rat_ge_of_goldenRatio r

/-- The irrationality exponent of the golden ratio is `2` (proved elementarily). -/
theorem irrationalityExponent_goldenRatio : TauCeti.irrationalityExponent goldenRatio = 2 :=
  badlyApproximable_goldenRatio.irrationalityExponent_eq

/-- For every `ε > 0`, only finitely many rational numbers `r : ℚ` satisfy
`|Real.goldenRatio - r| ≤ r.den ^ (-(2 + ε))` (proved elementarily without Roth's theorem). -/
theorem finite_rat_abs_sub_goldenRatio_le {ε : ℝ} (hε : 0 < ε) :
    {r : ℚ | |goldenRatio - (r : ℝ)| ≤ (r.den : ℝ) ^ (-(2 + ε))}.Finite :=
  badlyApproximable_goldenRatio.finite_rat_abs_sub_le_den_rpow_neg hε

/-! ### Sharpness and hypothesis-necessity counterexamples -/

/-- **Dirichlet exponent-`2` sharpness (strict form)**: for every irrational `α : ℝ`, infinitely
many rational numbers `r : ℚ` satisfy `|α - r| < r.den ^ (-2 : ℝ)`. -/
theorem _root_.Irrational.infinite_rat_abs_sub_lt_inv_den_sq {α : ℝ} (hα : Irrational α) :
    {r : ℚ | |α - (r : ℝ)| < (r.den : ℝ) ^ (-(2 : ℝ))}.Infinite := by
  convert infinite_rat_abs_sub_lt_one_div_den_sq_of_irrational hα using 4 with r
  rw [rpow_neg (Nat.cast_nonneg _), rpow_two, one_div]

/-- **Dirichlet exponent-`2` sharpness (non-strict form)**: for every irrational `α : ℝ`,
infinitely many rational numbers `r : ℚ` satisfy `|α - r| ≤ r.den ^ (-2 : ℝ)`, showing that
`ε > 0` in Roth's theorem cannot be relaxed to `ε = 0`. -/
theorem _root_.Irrational.infinite_rat_abs_sub_le_den_rpow_neg_two {α : ℝ} (hα : Irrational α) :
    {r : ℚ | |α - (r : ℝ)| ≤ (r.den : ℝ) ^ (-(2 : ℝ))}.Infinite := by
  refine hα.infinite_rat_abs_sub_lt_inv_den_sq.mono ?_
  intro r hr
  rw [Set.mem_ofPred_eq] at hr ⊢
  exact le_of_lt hr

/-- Concrete exponent-`2` sharpness counterexample at the algebraic irrational `√2`: infinitely
many rationals `r : ℚ` satisfy `|√2 - r| ≤ r.den ^ (-2 : ℝ)`. -/
theorem infinite_rat_abs_sub_sqrt_two_le_den_rpow_neg_two :
    {r : ℚ | |√2 - (r : ℝ)| ≤ (r.den : ℝ) ^ (-(2 : ℝ))}.Infinite :=
  irrational_sqrt_two.infinite_rat_abs_sub_le_den_rpow_neg_two

private lemma isAlgebraic_sqrt_two : IsAlgebraic ℚ √2 :=
  ⟨Polynomial.X ^ 2 - Polynomial.C 2, Polynomial.X_pow_sub_C_ne_zero two_pos 2, by simp⟩

/-- Witness that `ε > 0` in Roth's theorem cannot be relaxed to `ε = 0`: there exists an
algebraic irrational `α : ℝ` (namely `√2`) with infinitely many rationals `r : ℚ` satisfying
`|α - r| ≤ r.den ^ (-2 : ℝ)`. -/
theorem exists_isAlgebraic_irrational_infinite_rat_abs_sub_le_den_rpow_neg_two :
    ∃ α : ℝ, IsAlgebraic ℚ α ∧ Irrational α ∧
      {r : ℚ | |α - (r : ℝ)| ≤ (r.den : ℝ) ^ (-(2 : ℝ))}.Infinite :=
  ⟨√2, isAlgebraic_sqrt_two, irrational_sqrt_two,
    infinite_rat_abs_sub_sqrt_two_le_den_rpow_neg_two⟩

/-- **Algebraicity sharpness (Liouville finiteness counterexample)**: every Liouville number `x`
admits infinitely many rational approximations `r : ℚ` with `|x - r| ≤ r.den ^ (-κ)` for every
real exponent `κ : ℝ`. -/
theorem _root_.Liouville.infinite_rat_abs_sub_le_den_rpow_neg {x : ℝ} (hx : Liouville x)
    (κ : ℝ) : {r : ℚ | |x - (r : ℝ)| ≤ (r.den : ℝ) ^ (-κ)}.Infinite := by
  obtain ⟨n, hn⟩ := exists_nat_gt κ
  refine ((hx.liouvilleWith n).infinite_setOf_abs_sub_lt_rpow_neg hn).mono ?_
  intro r hr
  rw [Set.mem_ofPred_eq] at hr ⊢
  exact le_of_lt hr

/-- **Algebraicity sharpness (Liouville lower-bound counterexample)**: no Liouville number `x`
admits a constant `c > 0` with `c * r.den ^ (-κ) ≤ |x - r|` for all `r : ℚ`, at any real exponent
`κ : ℝ`. -/
theorem _root_.Liouville.not_exists_pos_mul_den_rpow_neg_le_abs_sub {x : ℝ} (hx : Liouville x)
    (κ : ℝ) : ¬∃ c > (0 : ℝ), ∀ r : ℚ, c * (r.den : ℝ) ^ (-κ) ≤ |x - (r : ℝ)| := by
  rintro ⟨c, hc, hbound⟩
  obtain ⟨n, hn⟩ := exists_nat_gt (κ + 1)
  have hinf : {r : ℚ | |x - (r : ℝ)| < (r.den : ℝ) ^ (-(κ + 1))}.Infinite :=
    (hx.liouvilleWith n).infinite_setOf_abs_sub_lt_rpow_neg hn
  set N : ℕ := ⌈c⁻¹⌉₊ + 1
  obtain ⟨r, hr, hrN⟩ := TauCeti.exists_le_den_of_infinite hinf N
  have hden_pos : (0 : ℝ) < r.den := by exact_mod_cast r.pos
  have hden_gt : c⁻¹ < (r.den : ℝ) := by
    have h1 : c⁻¹ < (N : ℝ) := by
      simp only [N, Nat.cast_add, Nat.cast_one]
      linarith [Nat.le_ceil c⁻¹]
    exact h1.trans_le (by exact_mod_cast hrN)
  have hinv_lt : (r.den : ℝ)⁻¹ < c := (inv_lt_comm₀ hden_pos hc).mpr hden_gt
  have hpow_pos : (0 : ℝ) < (r.den : ℝ) ^ (-κ) := rpow_pos_of_pos hden_pos (-κ)
  have hsplit : (r.den : ℝ) ^ (-(κ + 1)) = (r.den : ℝ)⁻¹ * (r.den : ℝ) ^ (-κ) := by
    rw [show -(κ + 1) = (-1 : ℝ) + (-κ) by ring, rpow_add hden_pos, rpow_neg_one]
  have hlt : c * (r.den : ℝ) ^ (-κ) < (r.den : ℝ)⁻¹ * (r.den : ℝ) ^ (-κ) := by
    calc c * (r.den : ℝ) ^ (-κ) ≤ |x - (r : ℝ)| := hbound r
      _ < (r.den : ℝ) ^ (-(κ + 1)) := hr
      _ = (r.den : ℝ)⁻¹ * (r.den : ℝ) ^ (-κ) := hsplit
  exact hinv_lt.not_ge (lt_of_mul_lt_mul_right hlt hpow_pos.le).le

/-- Concrete algebraicity sharpness counterexample at Liouville's constant `liouvilleNumber 2`:
for every real exponent `κ : ℝ`, infinitely many rationals `r : ℚ` satisfy
`|liouvilleNumber 2 - r| ≤ r.den ^ (-κ)`. -/
theorem infinite_rat_abs_sub_liouvilleNumber_two_le_den_rpow_neg (κ : ℝ) :
    {r : ℚ | |liouvilleNumber 2 - (r : ℝ)| ≤ (r.den : ℝ) ^ (-κ)}.Infinite :=
  (liouville_liouvilleNumber le_rfl).infinite_rat_abs_sub_le_den_rpow_neg κ

private lemma not_isAlgebraic_liouvilleNumber_two : ¬IsAlgebraic ℚ (liouvilleNumber 2) :=
  fun h ↦ transcendental_liouvilleNumber le_rfl ((IsFractionRing.isAlgebraic_iff ℤ ℚ ℝ).mpr h)

/-- Witness that algebraicity cannot be dropped from Roth's theorem: `liouvilleNumber 2` is not
algebraic over `ℚ` and admits infinitely many rational approximations `|x - r| ≤ r.den ^ (-κ)`
at every real exponent `κ : ℝ`. -/
theorem exists_not_isAlgebraic_infinite_rat_abs_sub_le_den_rpow_neg :
    ∃ x : ℝ, ¬IsAlgebraic ℚ x ∧
      ∀ κ : ℝ, {r : ℚ | |x - (r : ℝ)| ≤ (r.den : ℝ) ^ (-κ)}.Infinite :=
  ⟨liouvilleNumber 2, not_isAlgebraic_liouvilleNumber_two,
    infinite_rat_abs_sub_liouvilleNumber_two_le_den_rpow_neg⟩

end Real
