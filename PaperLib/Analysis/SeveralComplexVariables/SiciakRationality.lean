module

public import PaperLib.Analysis.SeveralComplexVariables.DenominatorClearing
public import PaperLib.Analysis.SeveralComplexVariables.MonomialSeries.CauchyTaylor
public import PaperLib.RingTheory.MvPowerSeries.Rational
public import PaperLib.RingTheory.PowerSeries.HankelRationality
public import Mathlib.Data.Set.Countable
public import TauCeti.RingTheory.MvPowerSeries.NonZeroDivisors

import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Finsupp.Interval
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Siciak's Rationality Criterion for Multivariate Power Series and Holomorphic Functions

This module proves **Siciak's weighted slice rationality criterion** (1962) for convergent complex
multivariate power series and holomorphic functions on polydiscs, together with concrete
non-vacuity and sharpness witnesses, building on the uncountable zero-locus kernel lemma and
denominator-clearing theorem in
`PaperLib.Analysis.SeveralComplexVariables.DenominatorClearing`.

## Main declarations

* `MvPowerSeries.slicePoly`, `MvPowerSeries.sliceSeries`: weighted homogeneous slice polynomials
  and univariate slice power series along `t ↦ (t, w₁ t^{m₁}, …, wₙ t^{mₙ})`.
* `MvPowerSeries.isRational_of_uncountable_slice_isRational`: Siciak's rationality theorem for
  convergent multivariate formal power series.
* `Complex.holomorphicTaylorSeries`,
  `Complex.isRational_holomorphicTaylorSeries_of_uncountable_slice_rational`,
  `Complex.isRational_of_uncountable_slice_rational`: holomorphic polydisc wrappers and global
  polynomial relation `Q(z) f(z) = P(z)` with `constantCoeff Q ≠ 0`.
* `MvPowerSeries.geomSum2_*`, `MvPowerSeries.siciakSharpnessWitness_*`,
  `MvPowerSeries.not_isRational_siciakSharpnessWitness`: rational non-vacuity and countable-slice
  sharpness witnesses.
-/

public section

open Filter Metric Set Topology
open scoped Polynomial

namespace MvPowerSeries

/-! ### Weighted Slice Polynomials and Slice Power Series -/

section SlicePoly

/-- The `v`-th weighted slice polynomial of `f : MvPowerSeries (Fin (n + 1)) ℂ` with respect to
weights `m : Fin n → ℕ`, collecting all monomials `α` with `α 0 + ∑ j, m j * α j.succ = v`. -/
noncomputable def slicePoly {n : ℕ} (f : MvPowerSeries (Fin (n + 1)) ℂ)
    (m : Fin n → ℕ) (v : ℕ) : MvPolynomial (Fin n) ℂ :=
  ∑ α ∈ Finset.Iic (Finsupp.equivFunOnFinite.symm (Fin.cons v (fun _ ↦ v))),
    if α 0 + ∑ j : Fin n, m j * α j.succ = v then
      MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm (fun j ↦ α j.succ)) (coeff α f)
    else 0

/-- Definitional unfolding of `MvPowerSeries.slicePoly`. -/
theorem slicePoly_def {n : ℕ} (f : MvPowerSeries (Fin (n + 1)) ℂ) (m : Fin n → ℕ) (v : ℕ) :
    slicePoly f m v =
      ∑ α ∈ Finset.Iic (Finsupp.equivFunOnFinite.symm (Fin.cons v (fun _ ↦ v))),
        if α 0 + ∑ j : Fin n, m j * α j.succ = v then
          MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm (fun j ↦ α j.succ)) (coeff α f)
        else 0 := by rw [slicePoly]

private lemma mem_Iic_of_weighted_sum_eq {n : ℕ} {m : Fin n → ℕ} (hm : ∀ j, 1 ≤ m j)
    {v : ℕ} {α : Fin (n + 1) →₀ ℕ} (hwt : α 0 + ∑ j : Fin n, m j * α j.succ = v) :
    α ∈ Finset.Iic (Finsupp.equivFunOnFinite.symm (Fin.cons v (fun _ ↦ v))) := by
  rw [Finset.mem_Iic]; intro k; rw [Finsupp.coe_equivFunOnFinite_symm]
  refine Fin.cases (by simp; omega) (fun j ↦ ?_) k
  have := Nat.le_mul_of_pos_left (α j.succ) (hm j)
  have := Finset.single_le_sum (f := fun i : Fin n ↦ m i * α i.succ)
    (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j); simp only [Fin.cons_succ]; omega

/-- Coefficient extraction for `MvPowerSeries.slicePoly` whenever `∀ j, 1 ≤ m j`. -/
@[simp]
theorem coeff_slicePoly {n : ℕ} {f : MvPowerSeries (Fin (n + 1)) ℂ}
    {m : Fin n → ℕ} (hm : ∀ j, 1 ≤ m j) (v : ℕ) (β : Fin n →₀ ℕ) :
    (slicePoly f m v).coeff β =
      if ∑ j : Fin n, m j * β j ≤ v then coeff (β.cons (v - ∑ j : Fin n, m j * β j)) f
      else 0 := by
  rw [slicePoly_def, MvPolynomial.coeff_sum]
  have hmatch {α : Fin (n + 1) →₀ ℕ} (hwt : α 0 + ∑ j : Fin n, m j * α j.succ = v)
      (htail : Finsupp.equivFunOnFinite.symm (fun j : Fin n ↦ α j.succ) = β) :
      ∑ j : Fin n, m j * β j ≤ v ∧ α = β.cons (v - ∑ j : Fin n, m j * β j) := by
    have hsucc (j : Fin n) : α j.succ = β j := by simpa using congrArg (· j) htail
    simp_rw [← hsucc] at hwt ⊢
    exact ⟨by omega, by ext k; exact Fin.cases (by simp; omega) (fun j ↦ by simp [hsucc j]) k⟩
  split_ifs with hle
  · let α₀ : Fin (n + 1) →₀ ℕ := β.cons (v - ∑ j : Fin n, m j * β j)
    have hwt₀ : α₀ 0 + ∑ j : Fin n, m j * α₀ j.succ = v := by simp [α₀]; omega
    rw [Finset.sum_eq_single α₀]
    · rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h hwt₀),
        show Finsupp.equivFunOnFinite.symm (fun j : Fin n ↦ α₀ j.succ) = β by ext j; simp [α₀],
        MvPolynomial.coeff_monomial, ite_eq_left_iff.mpr fun h ↦ False.elim (h rfl)]
    · intro α _ hne; split_ifs with hwt
      · exact (MvPolynomial.coeff_monomial _ _ _).trans
          (ite_eq_right_iff.mpr fun htail ↦ False.elim (hne (hmatch hwt htail).2))
      · simp
    · exact fun hnot ↦ False.elim (hnot (mem_Iic_of_weighted_sum_eq hm hwt₀))
  · refine Finset.sum_eq_zero fun α _ ↦ ?_; split_ifs with hwt
    · exact (MvPolynomial.coeff_monomial _ _ _).trans
        (ite_eq_right_iff.mpr fun htail ↦ False.elim (hle (hmatch hwt htail).1))
    · simp

/-- Evaluation formula for `MvPowerSeries.slicePoly`. -/
@[simp]
theorem eval_slicePoly {n : ℕ} (f : MvPowerSeries (Fin (n + 1)) ℂ)
    (m : Fin n → ℕ) (v : ℕ) (w : Fin n → ℂ) :
    (slicePoly f m v).eval w =
      ∑ α ∈ Finset.Iic (Finsupp.equivFunOnFinite.symm (Fin.cons v (fun _ ↦ v))),
        if α 0 + ∑ j : Fin n, m j * α j.succ = v then
          coeff α f * ∏ j : Fin n, w j ^ α j.succ else 0 := by
  rw [slicePoly_def, map_sum]; refine Finset.sum_congr rfl fun α _ ↦ ?_
  split_ifs <;> simp [MvPolynomial.eval_monomial, Finsupp.prod_fintype]

/-- If every coefficient of `f` is an integer, then every `slicePoly f m v` is the base change of
a polynomial in `MvPolynomial (Fin n) ℤ`. -/
theorem slicePoly_int_coeff {n : ℕ} {f : MvPowerSeries (Fin (n + 1)) ℂ}
    (hf : ∀ α, ∃ z : ℤ, coeff α f = (z : ℂ)) (m : Fin n → ℕ) (v : ℕ) :
    ∃ P : MvPolynomial (Fin n) ℤ, slicePoly f m v = P.map (Int.castRingHom ℂ) := by
  classical
  choose c hc using hf
  refine ⟨∑ α ∈ Finset.Iic (Finsupp.equivFunOnFinite.symm (Fin.cons v (fun _ ↦ v))),
    if α 0 + ∑ j : Fin n, m j * α j.succ = v then
      MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm (fun j ↦ α j.succ)) (c α) else 0, ?_⟩
  rw [slicePoly_def, map_sum]; refine Finset.sum_congr rfl fun α _ ↦ ?_; split_ifs <;> simp [hc α]

/-- The univariate slice power series along `t ↦ (t, w₁ t^{m₁}, …, wₙ t^{mₙ})`. -/
noncomputable def sliceSeries {n : ℕ} (f : MvPowerSeries (Fin (n + 1)) ℂ)
    (m : Fin n → ℕ) (w : Fin n → ℂ) : PowerSeries ℂ :=
  PowerSeries.mk fun v ↦ (slicePoly f m v).eval w

/-- Definitional unfolding of `MvPowerSeries.sliceSeries`. -/
theorem sliceSeries_def {n : ℕ} (f : MvPowerSeries (Fin (n + 1)) ℂ) (m : Fin n → ℕ)
    (w : Fin n → ℂ) :
    sliceSeries f m w = PowerSeries.mk fun v ↦ (slicePoly f m v).eval w := by rw [sliceSeries]

/-- Coefficient extraction for `MvPowerSeries.sliceSeries`. -/
@[simp]
theorem coeff_sliceSeries {n : ℕ} (f : MvPowerSeries (Fin (n + 1)) ℂ) (m : Fin n → ℕ)
    (w : Fin n → ℂ) (v : ℕ) : (sliceSeries f m w).coeff v = (slicePoly f m v).eval w := by
  rw [sliceSeries_def, PowerSeries.coeff_mk]

private lemma prod_cons_weighted_pow {n : ℕ} (m : Fin n → ℕ) (t : ℂ) (w : Fin n → ℂ)
    (α : Fin (n + 1) →₀ ℕ) :
    (∏ k : Fin (n + 1), (Fin.cons t (fun j ↦ w j * t ^ m j) k) ^ α k) =
      (∏ j : Fin n, w j ^ α j.succ) * t ^ (α 0 + ∑ j : Fin n, m j * α j.succ) := by
  rw [Fin.prod_univ_succ, Fin.cons_zero]; simp_rw [Fin.cons_succ, mul_pow,
    Finset.prod_mul_distrib, ← pow_mul, Finset.prod_pow_eq_pow_sum, pow_add]; ring

private lemma hasSum_fiber_sliceSeries {n : ℕ} {f : MvPowerSeries (Fin (n + 1)) ℂ}
    {R : Fin (n + 1) → ℝ} (hconv : ∀ z ∈ Set.univ.pi (fun k ↦ Metric.ball (0 : ℂ) (R k)),
      Summable fun α : Fin (n + 1) →₀ ℕ ↦ ‖(∏ k, z k ^ α k) * coeff α f‖)
    {m : Fin n → ℕ} (hm : ∀ j, 1 ≤ m j) (w : Fin n → ℂ) {t : ℂ}
    (ht : Fin.cons t (fun j ↦ w j * t ^ m j) ∈ Set.univ.pi (fun k ↦ Metric.ball (0 : ℂ) (R k))) :
    (Summable fun α : Fin (n + 1) →₀ ℕ ↦
        ‖coeff α f * (∏ k, (Fin.cons t (fun j ↦ w j * t ^ m j) k) ^ α k)‖) ∧
      HasSum (fun v : ℕ ↦ (sliceSeries f m w).coeff v * t ^ v) (∑' α : Fin (n + 1) →₀ ℕ,
        coeff α f * (∏ k, (Fin.cons t (fun j ↦ w j * t ^ m j) k) ^ α k)) ∧
      (∀ v : ℕ, (∑' α : ((fun α : Fin (n + 1) →₀ ℕ ↦
            α 0 + ∑ j : Fin n, m j * α j.succ) ⁻¹' {v}),
          coeff α.1 f * (∏ k, (Fin.cons t (fun j ↦ w j * t ^ m j) k) ^ α.1 k)) =
        (sliceSeries f m w).coeff v * t ^ v) := by
  classical
  let g : (Fin (n + 1) →₀ ℕ) → ℕ := fun α ↦ α 0 + ∑ j : Fin n, m j * α j.succ
  let u : (Fin (n + 1) →₀ ℕ) → ℂ :=
    fun α ↦ coeff α f * (∏ k, (Fin.cons t (fun j ↦ w j * t ^ m j) k) ^ α k)
  have hu_norm : Summable fun α ↦ ‖u α‖ := (hconv _ ht).congr fun α ↦ by simp [u, mul_comm]
  have hterm (v : ℕ) : (∑' α : (g ⁻¹' {v}), u α) = (sliceSeries f m w).coeff v * t ^ v := by
    let S := Finset.Iic (Finsupp.equivFunOnFinite.symm (Fin.cons v (fun _ : Fin n ↦ v)))
    rw [tsum_subtype (g ⁻¹' {v}) u, tsum_eq_sum (s := S) fun α hα ↦ by
      simp [Set.indicator, show g α ≠ v from fun h ↦ hα (mem_Iic_of_weighted_sum_eq hm h)],
      coeff_sliceSeries, eval_slicePoly, Finset.sum_mul]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [Set.indicator_apply]; simp only [Set.mem_preimage, Set.mem_singleton_iff]
    split_ifs with hwt
    · simp only [u, prod_cons_weighted_pow, ← hwt, g]; ring
    · simp
  exact ⟨hu_norm, (hu_norm.of_norm.hasSum.tsum_fiberwise g).congr_fun fun v ↦ (hterm v).symm,
    hterm⟩

/-- On the open polydisc of convergence of `f`, `sliceSeries f m w` evaluates at `t` to the
convergent series `∑' α, coeff α f * (Fin.cons t (fun j ↦ w j * t ^ m j))^α`. -/
theorem evalSeries_sliceSeries_eq_of_mem_polydisc {n : ℕ} {f : MvPowerSeries (Fin (n + 1)) ℂ}
    {R : Fin (n + 1) → ℝ} (hconv : ∀ z ∈ Set.univ.pi (fun k ↦ Metric.ball (0 : ℂ) (R k)),
      Summable fun α : Fin (n + 1) →₀ ℕ ↦ ‖(∏ k, z k ^ α k) * coeff α f‖)
    {m : Fin n → ℕ} (hm : ∀ j, 1 ≤ m j) (w : Fin n → ℂ) {t : ℂ}
    (ht : Fin.cons t (fun j ↦ w j * t ^ m j) ∈ Set.univ.pi (fun k ↦ Metric.ball (0 : ℂ) (R k))) :
    (sliceSeries f m w).evalSeries t = ∑' α : Fin (n + 1) →₀ ℕ,
        coeff α f * (∏ k, (Fin.cons t (fun j ↦ w j * t ^ m j) k) ^ α k) :=
  (PowerSeries.evalSeries_def _ _).symm ▸ (hasSum_fiber_sliceSeries hconv hm w ht).2.1.tsum_eq

private lemma summable_norm_sliceSeries_of_mem_polydisc {n : ℕ}
    {f : MvPowerSeries (Fin (n + 1)) ℂ} {R : Fin (n + 1) → ℝ}
    (hconv : ∀ z ∈ Set.univ.pi (fun k ↦ Metric.ball (0 : ℂ) (R k)),
      Summable fun α : Fin (n + 1) →₀ ℕ ↦ ‖(∏ k, z k ^ α k) * coeff α f‖)
    {m : Fin n → ℕ} (hm : ∀ j, 1 ≤ m j) (w : Fin n → ℂ) {t : ℂ}
    (ht : Fin.cons t (fun j ↦ w j * t ^ m j) ∈ Set.univ.pi (fun k ↦ Metric.ball (0 : ℂ) (R k))) :
    Summable fun v : ℕ ↦ ‖(sliceSeries f m w).coeff v * t ^ v‖ := by
  obtain ⟨hu_norm, _, hterm⟩ := hasSum_fiber_sliceSeries hconv hm w ht
  obtain ⟨hfib_norm, hsum_outer⟩ := (summable_sigma_of_nonneg fun _ ↦ norm_nonneg _).mp
    ((Equiv.sigmaFiberEquiv (fun α : Fin (n + 1) →₀ ℕ ↦
      α 0 + ∑ j : Fin n, m j * α j.succ)).summable_iff.mpr hu_norm)
  exact Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    (fun v ↦ (hterm v).symm ▸ norm_tsum_le_tsum_norm (hfib_norm v)) hsum_outer

private lemma mem_polydisc_cons_weighted {n : ℕ} {R : Fin (n + 1) → ℝ}
    {m : Fin n → ℕ} (hm : ∀ j, 1 ≤ m j) {w : Fin n → ℂ} (hw : ∀ j, ‖w j‖ ≤ 1)
    {t : ℂ} (ht : ‖t‖ < min (Finset.univ.inf' Finset.univ_nonempty R) 1) :
    Fin.cons t (fun j ↦ w j * t ^ m j) ∈ Set.univ.pi (fun k ↦ Metric.ball (0 : ℂ) (R k)) := by
  have htr := ht.trans_le (min_le_left _ _); have ht1 := ht.trans_le (min_le_right _ _)
  rw [Set.mem_univ_pi, Fin.forall_fin_succ]
  refine ⟨by simpa using htr.trans_le (Finset.inf'_le R (Finset.mem_univ 0)), fun j ↦ ?_⟩
  rw [Fin.cons_succ, mem_ball_zero_iff, norm_mul, norm_pow]
  exact ((mul_le_mul (hw j) (by simpa using pow_le_pow_of_le_one (norm_nonneg t) ht1.le (hm j))
    (pow_nonneg (norm_nonneg t) _) zero_le_one).trans_eq (one_mul _)).trans_lt
    (htr.trans_le (Finset.inf'_le R (Finset.mem_univ j.succ)))

/-- Whenever `f` converges on `∏ k, ball 0 (R k)` (`R k > 0`), `∀ j, 1 ≤ m j`, and `‖w j‖ ≤ 1`,
for sufficiently small `‖t‖ < δ`, `evalSeries (sliceSeries f m w) t` equals the evaluated series
of `f` along `t ↦ (t, w₁ t^{m₁}, …, wₙ t^{mₙ})`. -/
theorem evalSeries_sliceSeries_eq {n : ℕ} {f : MvPowerSeries (Fin (n + 1)) ℂ}
    {R : Fin (n + 1) → ℝ} (hR : ∀ k, 0 < R k)
    (hconv : ∀ z ∈ Set.univ.pi (fun k ↦ Metric.ball (0 : ℂ) (R k)),
      Summable fun α : Fin (n + 1) →₀ ℕ ↦ ‖(∏ k, z k ^ α k) * coeff α f‖)
    {m : Fin n → ℕ} (hm : ∀ j, 1 ≤ m j) {w : Fin n → ℂ} (hw : ∀ j, ‖w j‖ ≤ 1) :
    ∃ δ > 0, ∀ t : ℂ, ‖t‖ < δ →
      (sliceSeries f m w).evalSeries t =
        ∑' α : Fin (n + 1) →₀ ℕ,
          coeff α f * (∏ k, (Fin.cons t (fun j ↦ w j * t ^ m j) k) ^ α k) :=
  ⟨min (Finset.univ.inf' Finset.univ_nonempty R) 1,
    lt_min ((Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun k _ ↦ hR k) zero_lt_one,
    fun _ ht ↦ evalSeries_sliceSeries_eq_of_mem_polydisc hconv hm w
      (mem_polydisc_cons_weighted hm hw ht)⟩

end SlicePoly

/-! ### Siciak's Weighted Slice Rationality Theorem for Power Series -/

section SiciakMain

private lemma coeff_subst_weighted_cons {n : ℕ} (g : MvPowerSeries (Fin (n + 1)) ℂ)
    (m : Fin n → ℕ) (v : ℕ) (β : Fin n →₀ ℕ) :
    coeff (Finsupp.cons v β) (g.subst (Fin.cons (X 0) (fun j ↦ X j.succ * X 0 ^ m j))) =
      if ∑ j : Fin n, m j * β j ≤ v then
        coeff (Finsupp.cons (v - ∑ j : Fin n, m j * β j) β) g else 0 := by
  classical
  let ψ : Fin (n + 1) → MvPowerSeries (Fin (n + 1)) ℂ :=
    Fin.cons (X 0) (fun j ↦ X j.succ * X 0 ^ m j)
  have hψ : HasSubst ψ := hasSubst_of_constantCoeff_zero
    (Fin.cases (by simp [ψ]) (fun j ↦ by simp [ψ]))
  have hprod (α : Fin (n + 1) →₀ ℕ) : (α.prod fun k e ↦ ψ k ^ e) =
      monomial (Finsupp.cons (α 0 + ∑ j : Fin n, m j * α j.succ)
        (Finsupp.equivFunOnFinite.symm fun j ↦ α j.succ)) (1 : ℂ) := by
    have hmono (δ : Fin (n + 1) →₀ ℕ) : monomial δ (1 : ℂ) = ∏ k : Fin (n + 1), X k ^ δ k := by
      simpa [Finsupp.prod_fintype] using MvPowerSeries.monomial_eq δ (fun _ ↦ (1 : ℂ))
    rw [Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fin.prod_univ_succ, hmono,
      Fin.prod_univ_succ]
    simp only [ψ, Fin.cons_zero, Fin.cons_succ, Finsupp.cons_zero, Finsupp.cons_succ,
      Finsupp.coe_equivFunOnFinite_symm, mul_pow, Finset.prod_mul_distrib, ← pow_mul,
      Finset.prod_pow_eq_pow_sum, pow_add]; ring
  have hmatch (α : Fin (n + 1) →₀ ℕ) (heq : Finsupp.cons v β =
      Finsupp.cons (α 0 + ∑ j : Fin n, m j * α j.succ)
        (Finsupp.equivFunOnFinite.symm fun j ↦ α j.succ)) :
      (∀ j : Fin n, α j.succ = β j) ∧ v = α 0 + ∑ j : Fin n, m j * β j := by
    have hsucc (j : Fin n) : α j.succ = β j := by simpa using (congrArg (· j.succ) heq).symm
    exact ⟨hsucc, by simp_rw [← hsucc]; simpa using congrArg (· 0) heq⟩
  rw [coeff_subst hψ g (Finsupp.cons v β)]
  simp_rw [hprod, coeff_monomial, smul_eq_mul, mul_ite, mul_one, mul_zero]
  split_ifs with hle
  · let α₀ : Fin (n + 1) →₀ ℕ := Finsupp.cons (v - ∑ j : Fin n, m j * β j) β
    rw [finsum_eq_single _ α₀]
    · exact ite_eq_left_iff.mpr fun h ↦ False.elim (h (by
        ext k; exact Fin.cases (by simp [α₀]; omega) (fun j ↦ by simp [α₀]) k))
    · intro α hne; exact ite_eq_right_iff.mpr fun heq ↦ False.elim (hne (by
        obtain ⟨hsucc, _⟩ := hmatch α heq
        ext k; exact Fin.cases (by simp [α₀]; omega) (fun j ↦ by simp [α₀, hsucc j]) k))
  · refine finsum_eq_zero_of_forall_eq_zero fun α ↦ ite_eq_right_iff.mpr fun heq ↦ ?_
    obtain ⟨_, hv⟩ := hmatch α heq; omega

/-- **Siciak's weighted slice rationality theorem** for multivariate power series: if
`f : MvPowerSeries (Fin (n + 1)) ℂ` converges absolutely on an open polydisc around `0` and its
weighted slice series `sliceSeries f m (fun j ↦ exp (I * θ j))` is univariate rational for all
`θ` in a product `Set.univ.pi E` of uncountable subsets of `ℝ`, then `f.IsRational`. -/
theorem isRational_of_uncountable_slice_isRational {n : ℕ} {f : MvPowerSeries (Fin (n + 1)) ℂ}
    {R : Fin (n + 1) → ℝ} (hR : ∀ j, 0 < R j)
    (hconv : ∀ z ∈ Set.univ.pi (fun j ↦ Metric.ball (0 : ℂ) (R j)),
      Summable fun α : Fin (n + 1) →₀ ℕ ↦ ‖(∏ j, z j ^ α j) * coeff α f‖)
    {m : Fin n → ℕ} (hm : ∀ j, 1 ≤ m j) {E : Fin n → Set ℝ} (hE : ∀ j, ¬ (E j).Countable)
    (hrat : ∀ θ ∈ Set.univ.pi E,
      PowerSeries.IsRational (sliceSeries f m (fun j ↦ Complex.exp (Complex.I * θ j)))) :
    f.IsRational := by
  classical
  let H (k : ℕ) : MvPolynomial (Fin n) ℂ := (Dwork.hankelMatrix (fun v ↦ slicePoly f m v) k).det
  let U : Fin n → Set ℂ := fun j ↦ (fun θ : ℝ ↦ Complex.exp (Complex.I * (θ : ℂ))) '' E j
  have hH_ev : ∀ w ∈ Set.univ.pi U, ∃ d : ℕ, ∀ k ≥ d, (H k).eval w = 0 := by
    intro w hw; choose θ hθE hθw using fun j ↦ Set.mem_univ_pi.mp hw j
    obtain ⟨d, hd⟩ := PowerSeries.isRational_iff_exists_hankelDet_eq_zero.mp
      ((funext hθw : (fun j ↦ Complex.exp (Complex.I * (θ j : ℂ))) = w) ▸
        hrat θ (Set.mem_univ_pi.mpr hθE))
    refine ⟨d, fun k hk ↦ ?_⟩; rw [← hd k hk]
    change (MvPolynomial.eval₂Hom (RingHom.id ℂ) w) (H k) = _
    rw [RingHom.map_det]; congr 1; ext i j
    simp [RingHom.mapMatrix_apply, Dwork.hankelMatrix_apply, MvPolynomial.coe_eval₂Hom]
  obtain ⟨D, hD⟩ := MvPolynomial.eventually_eq_zero_of_uncountable_pi_eventually_eval_eq_zero
    (fun j ↦ Complex.uncountable_image_exp_I_mul (hE j)) hH_ev
  let F_w : PowerSeries (MvPolynomial (Fin n) ℂ) := PowerSeries.mk fun v ↦ slicePoly f m v
  obtain ⟨P_uni, Q_uni, hQ_c0, hmul_uni⟩ :=
    (PowerSeries.isRational_of_exists_hankelDet_eq_zero (f := F_w) ⟨D, fun k hk ↦ by
      simpa [F_w, PowerSeries.coeff_mk] using hD k hk⟩).exists_coeff_zero_ne_zero
  let e := (MvPolynomial.finSuccEquiv ℂ n).symm; let P_w := e P_uni; let Q_w := e Q_uni
  have hQ_w_ne : Q_w ≠ 0 := fun h0 ↦ hQ_c0 (by simp [e.map_eq_zero_iff.mp h0])
  let ψ : Fin (n + 1) → MvPowerSeries (Fin (n + 1)) ℂ :=
    Fin.cons (X 0) (fun j ↦ X j.succ * X 0 ^ m j)
  have hψ : HasSubst ψ := hasSubst_of_constantCoeff_zero
    (Fin.cases (by simp [ψ]) (fun j ↦ by simp [ψ]))
  have hmul_w : (Q_w : MvPowerSeries (Fin (n + 1)) ℂ) * f.subst ψ =
      (P_w : MvPowerSeries (Fin (n + 1)) ℂ) := by
    ext γ; let v := γ 0; let β : Fin n →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun j ↦ γ j.succ)
    rw [show γ = Finsupp.cons v β by ext k; exact Fin.cases (by simp [v]) (fun j ↦ by simp [β]) k,
      MvPowerSeries.coeff_mul, MvPolynomial.coeff_coe]
    have hRHS : P_w.coeff (Finsupp.cons v β) = (P_uni.coeff v).coeff β := by
      simpa [P_w, e] using (MvPolynomial.finSuccEquiv_coeff_coeff β P_w v).symm
    have hmul_c := congrArg (fun S : PowerSeries (MvPolynomial (Fin n) ℂ) ↦ (S.coeff v).coeff β)
      hmul_uni
    rw [PowerSeries.coeff_mul, MvPolynomial.coeff_sum] at hmul_c
    simp only [Polynomial.coeff_coe, F_w, PowerSeries.coeff_mk] at hmul_c
    simp_rw [MvPolynomial.coeff_mul _ _ β] at hmul_c; rw [← Finset.sum_product'] at hmul_c
    rw [hRHS, ← hmul_c]; symm
    refine Finset.sum_bij (fun x _ ↦ (Finsupp.cons x.1.1 x.2.1, Finsupp.cons x.1.2 x.2.2))
      (fun x hx ↦ ?_) (fun x₁ _ x₂ _ h ↦ ?_) (fun p hp ↦ ?_) (fun x _ ↦ ?_)
    · simp only [Finset.mem_product, Finset.HasAntidiagonal.mem_antidiagonal] at hx ⊢
      ext k; exact Fin.cases (by simp [hx.1]) (fun j ↦ by simp [← hx.2]) k
    · obtain ⟨h1, h2⟩ := Prod.mk.inj h
      exact Prod.ext (Prod.ext (by simpa using congrArg (· 0) h1)
          (by simpa using congrArg (· 0) h2))
        (Prod.ext (by ext j; simpa using congrArg (· j.succ) h1)
          (by ext j; simpa using congrArg (· j.succ) h2))
    · rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
      refine ⟨((p.1 0, p.2 0), (Finsupp.equivFunOnFinite.symm (fun j ↦ p.1 j.succ),
          Finsupp.equivFunOnFinite.symm (fun j ↦ p.2 j.succ))), ?_,
        Prod.ext (by ext k; refine Fin.cases (by simp) (fun _ ↦ by simp) k)
          (by ext k; refine Fin.cases (by simp) (fun _ ↦ by simp) k)⟩
      simp only [Finset.mem_product, Finset.HasAntidiagonal.mem_antidiagonal]
      exact ⟨by simpa using congrArg (· 0) hp, by ext j; simpa using congrArg (· j.succ) hp⟩
    · rw [show (Q_uni.coeff x.1.1).coeff x.2.1 = Q_w.coeff (Finsupp.cons x.1.1 x.2.1) by
          simpa [Q_w, e] using MvPolynomial.finSuccEquiv_coeff_coeff x.2.1 Q_w x.1.1,
        (coeff_slicePoly hm x.1.2 x.2.2).trans (coeff_subst_weighted_cons f m x.1.2 x.2.2).symm,
        MvPolynomial.coeff_coe]
  let M := Finset.univ.sup m; let L := max P_w.totalDegree Q_w.totalDegree * M
  let ψ_poly : Fin (n + 1) → MvPolynomial (Fin (n + 1)) ℂ :=
    Fin.cons (MvPolynomial.X 0) (fun j ↦ MvPolynomial.X j.succ * MvPolynomial.X 0 ^ m j)
  let unweight (G : MvPolynomial (Fin (n + 1)) ℂ) : MvPolynomial (Fin (n + 1)) ℂ :=
    ∑ γ ∈ G.support, MvPolynomial.monomial (Finsupp.cons (L + γ 0 - ∑ j : Fin n, m j * γ j.succ)
      (Finsupp.equivFunOnFinite.symm fun j ↦ γ j.succ)) (G.coeff γ)
  have hunw (G : MvPolynomial (Fin (n + 1)) ℂ) (hG : G.totalDegree * M ≤ L) :
      MvPolynomial.aeval ψ_poly (unweight G) = MvPolynomial.X 0 ^ L * G := by
    rw [map_sum]; conv_rhs => rw [G.as_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun γ hγ ↦ ?_
    have hsum_le : ∑ j : Fin n, m j * γ j.succ ≤ L :=
      ((Finset.sum_le_sum fun j _ ↦ Nat.mul_le_mul_right _
          (Finset.le_sup (Finset.mem_univ j))).trans ((Finset.mul_sum _ _ _).symm.trans_le
          (Nat.mul_le_mul_left M ((by rw [Fin.sum_univ_succ]; omega :
            (∑ j : Fin n, γ j.succ) ≤ ∑ k : Fin (n + 1), γ k).trans
            (by simpa [Finsupp.sum_fintype] using MvPolynomial.le_totalDegree hγ))))).trans
        (by simpa [Nat.mul_comm] using hG)
    simp only [ψ_poly, MvPolynomial.monomial_eq, map_mul, map_pow, map_prod, MvPolynomial.aeval_C,
      MvPolynomial.aeval_X, MvPolynomial.algebraMap_eq,
      Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fin.prod_univ_succ, Fin.cons_zero,
      Fin.cons_succ, Finsupp.cons_zero, Finsupp.cons_succ, Finsupp.coe_equivFunOnFinite_symm,
      mul_pow, Finset.prod_mul_distrib, ← pow_mul, Finset.prod_pow_eq_pow_sum]
    rw [mul_left_comm (MvPolynomial.X 0 ^ (L + γ 0 - ∑ j, m j * γ j.succ)), ← pow_add,
      Nat.sub_add_cancel (by omega), pow_add]; ring
  let P := unweight P_w; let Q := unweight Q_w
  have hQ_aeval := hunw Q_w (Nat.mul_le_mul_right M (le_max_right _ _))
  have hP_aeval := hunw P_w (Nat.mul_le_mul_right M (le_max_left _ _))
  have hQ_ne : Q ≠ 0 := fun h0 ↦ mul_ne_zero (pow_ne_zero L (MvPolynomial.X_ne_zero 0)) hQ_w_ne
    (by simpa [h0, P, Q] using hQ_aeval.symm)
  have hψ_coe : ψ = fun k ↦ (ψ_poly k : MvPowerSeries (Fin (n + 1)) ℂ) := funext <|
    Fin.cases (by simp [ψ, ψ_poly]) (fun j ↦ by
      simp [ψ, ψ_poly, MvPolynomial.coe_mul, MvPolynomial.coe_pow])
  have hsub_aeval (G : MvPolynomial (Fin (n + 1)) ℂ) :
      (G : MvPowerSeries (Fin (n + 1)) ℂ).subst ψ =
        ((MvPolynomial.aeval ψ_poly G : MvPolynomial (Fin (n + 1)) ℂ) :
          MvPowerSeries (Fin (n + 1)) ℂ) := by
    rw [hψ_coe, subst_coe]
    induction G using MvPolynomial.induction_on with
    | C _ => simp [MvPowerSeries.algebraMap_apply]
    | add _ _ hp hq => simp [hp, hq]
    | mul_X _ _ hp => simp [map_mul, MvPolynomial.aeval_X, hp]
  let XL : MvPowerSeries (Fin (n + 1)) ℂ :=
    ((MvPolynomial.X 0 ^ L : MvPolynomial (Fin (n + 1)) ℂ) : MvPowerSeries (Fin (n + 1)) ℂ)
  have hsub_zero : ((Q : MvPowerSeries (Fin (n + 1)) ℂ) * f -
      (P : MvPowerSeries (Fin (n + 1)) ℂ)).subst ψ = 0 := by
    rw [← substAlgHom_apply hψ, map_sub, map_mul, substAlgHom_apply, substAlgHom_apply,
      substAlgHom_apply, hsub_aeval, hsub_aeval, hQ_aeval, hP_aeval,
      MvPolynomial.coe_mul, MvPolynomial.coe_mul,
      show XL * (Q_w : _) * f.subst ψ - XL * (P_w : _) =
        XL * ((Q_w : _) * f.subst ψ - (P_w : _)) by ring, hmul_w, sub_self, mul_zero]
  have hmul : (Q : MvPowerSeries (Fin (n + 1)) ℂ) * f = (P : MvPowerSeries (Fin (n + 1)) ℂ) := by
    apply sub_eq_zero.mp; ext α
    let β : Fin n →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun j ↦ α j.succ)
    let v := α 0 + ∑ j : Fin n, m j * α j.succ
    have hsum_eq : (∑ j : Fin n, m j * β j) = ∑ j : Fin n, m j * α j.succ := by simp [β]
    have hsub_c := coeff_subst_weighted_cons
      ((Q : MvPowerSeries (Fin (n + 1)) ℂ) * f - (P : MvPowerSeries (Fin (n + 1)) ℂ)) m v β
    rw [hsub_zero, map_zero, ite_eq_left_iff.mpr fun h ↦ False.elim (h (by omega)),
      show Finsupp.cons (v - ∑ j, m j * β j) β = α by
        ext k; exact Fin.cases (by simp [v, hsum_eq]) (fun j ↦ by simp [β]) k] at hsub_c
    exact hsub_c.symm
  exact exists_constantCoeff_ne_zero_of_mul_eq_analytic hR hconv hQ_ne hmul

end SiciakMain

end MvPowerSeries

/-! ### Holomorphic Polydisc Rationality Criterion -/

section HolomorphicWrapper

namespace Complex

/-- The multivariate Taylor formal power series of `f : (Fin n → ℂ) → ℂ` at the origin. -/
noncomputable def holomorphicTaylorSeries {n : ℕ} (f : (Fin n → ℂ) → ℂ) :
    MvPowerSeries (Fin n) ℂ :=
  fun α ↦ holomorphicTaylorCoeff f 0 (fun j ↦ α j)

/-- Definitional unfolding of `Complex.holomorphicTaylorSeries`. -/
theorem holomorphicTaylorSeries_def {n : ℕ} (f : (Fin n → ℂ) → ℂ) :
    holomorphicTaylorSeries f = fun α ↦ holomorphicTaylorCoeff f 0 (fun j ↦ α j) := by
  funext α; rw [holomorphicTaylorSeries]

/-- Coefficient extraction for `Complex.holomorphicTaylorSeries`. -/
@[simp]
theorem coeff_holomorphicTaylorSeries {n : ℕ} (f : (Fin n → ℂ) → ℂ) (α : Fin n →₀ ℕ) :
    MvPowerSeries.coeff α (holomorphicTaylorSeries f) =
      holomorphicTaylorCoeff f 0 (fun j ↦ α j) := by
  rw [MvPowerSeries.coeff_apply, holomorphicTaylorSeries]

private lemma isCompleteReinhardt_pi_ball {n : ℕ} (R : Fin n → ℝ) :
    IsCompleteReinhardt (Set.univ.pi fun j ↦ Metric.ball (0 : ℂ) (R j)) := by
  rw [isCompleteReinhardt_iff]; intro z w hz hw j hj
  rw [mem_ball_zero_iff]; exact (hw j).trans_lt (mem_ball_zero_iff.mp (hz j hj))

private lemma hasSum_holomorphicTaylorSeries {n : ℕ} {f : (Fin n → ℂ) → ℂ} {R : Fin n → ℝ}
    (hf : DifferentiableOn ℂ f (Set.univ.pi fun j ↦ Metric.ball (0 : ℂ) (R j)))
    {z : Fin n → ℂ} (hz : z ∈ Set.univ.pi fun j ↦ Metric.ball (0 : ℂ) (R j)) :
    HasSum (fun α : Fin n →₀ ℕ ↦
        MvPowerSeries.coeff α (holomorphicTaylorSeries f) * ∏ j, z j ^ α j) (f z) :=
  (Finsupp.equivFunOnFinite.symm.hasSum_iff).mp
    ((hasSum_holomorphicTaylorCoeff_zero_of_isCompleteReinhardt
      (isOpen_set_pi Set.finite_univ fun _ _ ↦ Metric.isOpen_ball) (isCompleteReinhardt_pi_ball R)
      hf hz).congr_fun fun _ ↦ by simp [smul_eq_mul, mul_comm])

private lemma powerSeries_isRational_of_evalSeries_poly_mul {g : PowerSeries ℂ} {δ : ℝ}
    (hδ : 0 < δ) (hsum : ∀ t : ℂ, ‖t‖ < δ → Summable fun v : ℕ ↦ ‖g.coeff v * t ^ v‖)
    {p q : ℂ[X]} (hq : q ≠ 0)
    (heq : ∀ t : ℂ, 0 < ‖t‖ → ‖t‖ < δ → q.eval t * g.evalSeries t = p.eval t) :
    g.IsRational := by
  have hg_disc : g.OnOpenDisc δ := PowerSeries.onOpenDisc_iff.mpr fun r hr hrδ ↦ by
    let r' : ℝ := (r + δ) / 2; have hr' : 0 < r' := by dsimp [r']; linarith
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp (hsum (r' : ℂ) (by
      simpa [Complex.norm_real, Real.norm_of_nonneg hr'.le] using
        (show r' < δ by dsimp [r']; linarith))).tendsto_atTop_zero) 1 zero_lt_one
    refine PowerSeries.isRestricted_of_lt_radius (by
      rw [Real.eNorm_of_nonneg hr.le]
      refine ((ENNReal.ofReal_lt_coe_iff (b := (⟨r', hr'.le⟩ : NNReal)) hr.le).mpr
        (by change r < (r + δ) / 2; linarith)).trans_le (PowerSeries.le_radius_of_bound
          (1 + ∑ v ∈ Finset.range N, ‖g.coeff v‖ * r' ^ v) fun v ↦ ?_)
      by_cases hv : v < N
      · exact le_add_of_nonneg_of_le zero_le_one (Finset.single_le_sum
          (f := fun v ↦ ‖g.coeff v‖ * r' ^ v) (fun _ _ ↦ by positivity) (Finset.mem_range.mpr hv))
      · have h1 := (hN v (not_lt.mp hv)).le
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _), norm_mul, norm_pow,
          Complex.norm_real, Real.norm_of_nonneg hr'.le] at h1
        exact h1.trans (le_add_of_le_of_nonneg le_rfl (Finset.sum_nonneg fun _ _ ↦ by
          positivity)))
  let h : PowerSeries ℂ := (q : PowerSeries ℂ) * g - (p : PowerSeries ℂ)
  have hh_disc : h.OnOpenDisc δ :=
    ((PowerSeries.onOpenDisc_coe q).mul hg_disc).sub (PowerSeries.onOpenDisc_coe p)
  have hpow : HasFPowerSeriesAt h.evalSeries
      (FormalMultilinearSeries.ofScalars ℂ fun v ↦ h.coeff v) 0 := by
    rw [hasFPowerSeriesAt_iff]
    refine Filter.eventually_of_mem (Metric.ball_mem_nhds 0 hδ) fun t ht ↦ ?_
    simpa [FormalMultilinearSeries.coeff_ofScalars, zero_add, smul_eq_mul, mul_comm,
      PowerSeries.evalSeries_def h t] using
      (hh_disc.summable_norm_coeff_mul_pow' (mem_ball_zero_iff.mp ht)).of_norm.hasSum
  have hev_ne0 : h.evalSeries =ᶠ[𝓝[≠] (0 : ℂ)] 0 := by
    filter_upwards [inter_mem_nhdsWithin ({0}ᶜ) (Metric.ball_mem_nhds 0 hδ)] with t ht
    have htn : ‖t‖ < δ := mem_ball_zero_iff.mp ht.2
    have hq_s : Summable fun v : ℕ ↦ ‖(q : PowerSeries ℂ).coeff v • t ^ v‖ := by
      simpa [smul_eq_mul] using
        (PowerSeries.onOpenDisc_coe q (R₀ := δ)).summable_norm_coeff_mul_pow' htn
    have hg_s : Summable fun v : ℕ ↦ ‖g.coeff v • t ^ v‖ := by
      simpa [smul_eq_mul] using hsum t htn
    have hqg_s : Summable fun v : ℕ ↦ ‖((q : PowerSeries ℂ) * g).coeff v • t ^ v‖ := by
      simpa [smul_eq_mul] using
        ((PowerSeries.onOpenDisc_coe q (R₀ := δ)).mul hg_disc).summable_norm_coeff_mul_pow' htn
    have hp_s : Summable fun v : ℕ ↦ ‖(- (p : PowerSeries ℂ)).coeff v • t ^ v‖ := by
      simpa [smul_eq_mul] using
        (PowerSeries.onOpenDisc_coe p (R₀ := δ)).neg.summable_norm_coeff_mul_pow' htn
    change h.evalSeries t = 0
    rw [PowerSeries.evalSeries_eq_evalAt]; dsimp [h]
    rw [sub_eq_add_neg, PowerSeries.evalAt_add_of_summable_norm hqg_s hp_s,
      PowerSeries.evalAt_neg, PowerSeries.evalAt_mul_of_summable_norm hq_s hg_s,
      PowerSeries.evalAt_coe, PowerSeries.evalAt_coe, ← PowerSeries.evalSeries_eq_evalAt]
    simpa [sub_eq_add_neg] using sub_eq_zero.mpr (heq t (norm_pos_iff.mpr ht.1) htn)
  have hev_0 : h.evalSeries 0 = 0 := tendsto_nhds_unique
    hpow.continuousAt.continuousWithinAt (tendsto_const_nhds.congr' hev_ne0.symm)
  have hev_nhds : h.evalSeries =ᶠ[𝓝 (0 : ℂ)] 0 := by
    filter_upwards [eventually_nhdsWithin_iff.mp hev_ne0] with t ht
    by_cases ht0 : t = 0
    · exact ht0 ▸ hev_0
    · exact ht ht0
  refine PowerSeries.isRational_def.mpr ⟨p, q, hq, sub_eq_zero.mp ?_⟩; ext v
  have hc := congrArg (fun S : FormalMultilinearSeries ℂ ℂ ℂ ↦ S.coeff v)
    (hpow.eq_zero_of_eventually hev_nhds)
  rw [FormalMultilinearSeries.coeff_ofScalars,
    show (0 : FormalMultilinearSeries ℂ ℂ ℂ).coeff v = 0 by
      change ((0 : ContinuousMultilinearMap ℂ (fun _ : Fin v ↦ ℂ) ℂ) 1) = 0; simp] at hc
  exact hc.trans (map_zero (PowerSeries.coeff v)).symm

/-- Siciak's rationality theorem for the multivariate Taylor series of a holomorphic function on
an open polydisc centered at `0`. -/
theorem isRational_holomorphicTaylorSeries_of_uncountable_slice_rational {n : ℕ}
    {f : (Fin (n + 1) → ℂ) → ℂ} {R : Fin (n + 1) → ℝ} (hR : ∀ j, 0 < R j)
    (hf : DifferentiableOn ℂ f (Set.univ.pi fun j ↦ Metric.ball (0 : ℂ) (R j)))
    {m : Fin n → ℕ} (hm : ∀ j, 1 ≤ m j) {E : Fin n → Set ℝ} (hE : ∀ j, ¬ (E j).Countable)
    (hrat : ∀ θ ∈ Set.univ.pi E, ∃ r > 0, ∃ p q : ℂ[X], q ≠ 0 ∧
      ∀ t ∈ Metric.ball (0 : ℂ) r, t ≠ 0 →
        f (Fin.cons t (fun j ↦ Complex.exp (Complex.I * θ j) * t ^ m j)) =
          p.eval t / q.eval t) :
    (holomorphicTaylorSeries f).IsRational := by
  let U : Set (Fin (n + 1) → ℂ) := Set.univ.pi (fun j ↦ Metric.ball (0 : ℂ) (R j))
  have hU_open : IsOpen U := isOpen_set_pi Set.finite_univ fun _ _ ↦ Metric.isOpen_ball
  have hU_comp := isCompleteReinhardt_pi_ball R
  have hconv : ∀ z ∈ U, Summable fun α : Fin (n + 1) →₀ ℕ ↦
      ‖(∏ j, z j ^ α j) * MvPowerSeries.coeff α (holomorphicTaylorSeries f)‖ := fun z hz ↦
    (Finsupp.equivFunOnFinite.summable_iff.mpr ((summable_norm_of_mem_monomialConvDomain
      (logReinhardtHull_subset_monomialConvDomain hU_open hU_comp hf
        (subset_logReinhardtHull hU_open hU_comp.isReinhardt hz))).congr fun _ ↦ by
      rw [smul_eq_mul])).congr fun _ ↦ by
        simp only [Function.comp_def, coeff_holomorphicTaylorSeries]; rfl
  refine MvPowerSeries.isRational_of_uncountable_slice_isRational hR hconv hm hE fun θ hθ ↦ ?_
  obtain ⟨r, hr, p, q, hq, hslice⟩ := hrat θ hθ
  let w : Fin n → ℂ := fun j ↦ Complex.exp (Complex.I * (θ j : ℂ))
  have hw_norm : ∀ j, ‖w j‖ ≤ 1 := fun j ↦ by simp [w, Complex.norm_exp_I_mul_ofReal]
  let r_min : ℝ := Finset.univ.inf' Finset.univ_nonempty R
  have hr_min : 0 < r_min := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun k _ ↦ hR k
  let S_roots : Finset ℂ := q.roots.toFinset.erase 0
  have hr₁ : ∃ r₁ > 0, r₁ ≤ min r (min r_min 1) ∧
      ∀ t ∈ Metric.ball (0 : ℂ) r₁, t ≠ 0 → q.eval t ≠ 0 := by
    by_cases hne : S_roots.Nonempty
    · let r_root : ℝ := S_roots.inf' hne fun z ↦ ‖z‖
      have hr_root : 0 < r_root :=
        (Finset.lt_inf'_iff hne).mpr fun _ hz ↦ norm_pos_iff.mpr (Finset.ne_of_mem_erase hz)
      refine ⟨min (min r (min r_min 1)) r_root, lt_min (lt_min hr (lt_min hr_min zero_lt_one))
        hr_root, min_le_left _ _, fun t ht ht0 hev ↦ ?_⟩
      have hle := Finset.inf'_le (fun z ↦ ‖z‖) (Finset.mem_erase.mpr
        ⟨ht0, Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hq).mpr hev)⟩)
      linarith [(mem_ball_zero_iff.mp ht).trans_le (min_le_right _ _)]
    · exact ⟨min r (min r_min 1), lt_min hr (lt_min hr_min zero_lt_one), le_rfl,
        fun t _ ht0 hev ↦ hne ⟨t, Finset.mem_erase.mpr
          ⟨ht0, Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hq).mpr hev)⟩⟩⟩
  obtain ⟨r₁, hr₁_pos, hr₁_le, hq_ne0⟩ := hr₁
  have hmem_U {t : ℂ} (ht : ‖t‖ < r₁) : Fin.cons t (fun j ↦ w j * t ^ m j) ∈ U :=
    MvPowerSeries.mem_polydisc_cons_weighted hm hw_norm
      (ht.trans_le (hr₁_le.trans (min_le_right _ _)))
  refine powerSeries_isRational_of_evalSeries_poly_mul (p := p) hr₁_pos
    (fun _ ht ↦ MvPowerSeries.summable_norm_sliceSeries_of_mem_polydisc hconv hm w (hmem_U ht))
    hq fun t ht0 htδ ↦ ?_
  have htU := hmem_U htδ
  rw [MvPowerSeries.evalSeries_sliceSeries_eq_of_mem_polydisc hconv hm w htU,
    (hasSum_holomorphicTaylorSeries hf htU).tsum_eq, hslice t (mem_ball_zero_iff.mpr
      (htδ.trans_le (hr₁_le.trans (min_le_left _ _)))) (norm_pos_iff.mp ht0),
    mul_div_cancel₀ _ (hq_ne0 t (mem_ball_zero_iff.mpr htδ) (norm_pos_iff.mp ht0))]

/-- **Siciak's rationality theorem for holomorphic functions on a polydisc**: if `f` is
differentiable on a nonempty open polydisc centered at `0` and restricts to a univariate rational
function along `t ↦ (t, exp (I θ₁) t^{m₁}, …, exp (I θₙ) t^{mₙ})` for uncountably many `θ` in
each coordinate, then `Q(z) f(z) = P(z)` globally on the polydisc for polynomials `P, Q` with
`MvPolynomial.constantCoeff Q ≠ 0`. -/
theorem isRational_of_uncountable_slice_rational {n : ℕ}
    {f : (Fin (n + 1) → ℂ) → ℂ} {R : Fin (n + 1) → ℝ} (hR : ∀ j, 0 < R j)
    (hf : DifferentiableOn ℂ f (Set.univ.pi fun j ↦ Metric.ball (0 : ℂ) (R j)))
    {m : Fin n → ℕ} (hm : ∀ j, 1 ≤ m j) {E : Fin n → Set ℝ} (hE : ∀ j, ¬ (E j).Countable)
    (hrat : ∀ θ ∈ Set.univ.pi E, ∃ r > 0, ∃ p q : ℂ[X], q ≠ 0 ∧
      ∀ t ∈ Metric.ball (0 : ℂ) r, t ≠ 0 →
        f (Fin.cons t (fun j ↦ Complex.exp (Complex.I * θ j) * t ^ m j)) =
          p.eval t / q.eval t) :
    ∃ P Q : MvPolynomial (Fin (n + 1)) ℂ, MvPolynomial.constantCoeff Q ≠ 0 ∧
      ∀ z ∈ Set.univ.pi (fun j ↦ Metric.ball (0 : ℂ) (R j)),
        MvPolynomial.eval z Q * f z = MvPolynomial.eval z P := by
  obtain ⟨P, Q, hQ, hmul⟩ := (isRational_holomorphicTaylorSeries_of_uncountable_slice_rational
    hR hf hm hE hrat).exists_constantCoeff_ne_zero
  refine ⟨P, Q, hQ, fun z hz ↦ ?_⟩
  have hhas := hasSum_holomorphicTaylorSeries hf hz
  have hev := MvPowerSeries.eval_mul_tsum_eq_eval_of_mul_eq hmul hhas.summable
  rwa [hhas.tsum_eq] at hev

end Complex

end HolomorphicWrapper

/-! ### Non-vacuity and Sharpness Witnesses -/

namespace MvPowerSeries

section Witnesses

/-- Geometric rational power series `(1 - X 0 - X 1)⁻¹` in two variables. -/
noncomputable def geomSum2 : MvPowerSeries (Fin 2) ℂ :=
  (1 - X 0 - X 1 : MvPowerSeries (Fin 2) ℂ)⁻¹

/-- Definitional unfolding of `MvPowerSeries.geomSum2`. -/
theorem geomSum2_def :
    geomSum2 = (1 - X 0 - X 1 : MvPowerSeries (Fin 2) ℂ)⁻¹ := by rw [geomSum2]

/-- `geomSum2` is rational in `MvPowerSeries (Fin 2) ℂ`. -/
theorem geomSum2_isRational : geomSum2.IsRational :=
  ((isRational_one.sub (isRational_X 0)).sub (isRational_X 1)).inv

private noncomputable def geomSum2Fun : MvPowerSeries (Fin 2) ℂ :=
  fun β ↦ ((Nat.choose (β 0 + β 1) (β 0) : ℕ) : ℂ)

private lemma single_le_iff_fin2 (k : Fin 2) (β : Fin 2 →₀ ℕ) :
    Finsupp.single k 1 ≤ β ↔ 1 ≤ β k := by
  simp only [Finsupp.le_def, Finsupp.single_apply]; fin_cases k <;> simp

private lemma X_eq_monomial_single (k : Fin 2) :
    (X k : MvPowerSeries (Fin 2) ℂ) = monomial (Finsupp.single k 1) 1 := by
  rw [← MvPolynomial.coe_X, ← MvPolynomial.coe_monomial, ← pow_one (MvPolynomial.X k),
    MvPolynomial.X_pow_eq_monomial]

/-- Coefficient formula `coeff α geomSum2 = Nat.choose (α 0 + α 1) (α 0)`. -/
theorem geomSum2_coeff (α : Fin 2 →₀ ℕ) :
    coeff α geomSum2 = ((Nat.choose (α 0 + α 1) (α 0) : ℕ) : ℂ) := by
  have hc_fun (β) : coeff β geomSum2Fun = ((Nat.choose (β 0 + β 1) (β 0) : ℕ) : ℂ) := rfl
  have hmul_s : (1 - X 0 - X 1 : MvPowerSeries (Fin 2) ℂ) * geomSum2Fun = 1 := by
    ext β; rw [sub_mul, sub_mul, one_mul, map_sub, map_sub, X_eq_monomial_single 0,
      X_eq_monomial_single 1, coeff_monomial_mul, coeff_monomial_mul, coeff_one]
    rcases h0 : β 0 with _ | a <;> rcases h1 : β 1 with _ | b
    · simp [show β = 0 by ext j; fin_cases j <;> simp [h0, h1], hc_fun]
    · simp [show β ≠ 0 from fun h ↦ by simp [h] at h1, mt (single_le_iff_fin2 0 β).mp (by omega),
        (single_le_iff_fin2 1 β).mpr (by omega), hc_fun, h0, h1]
    · simp [show β ≠ 0 from fun h ↦ by simp [h] at h0, (single_le_iff_fin2 0 β).mpr (by omega),
        mt (single_le_iff_fin2 1 β).mp (by omega), hc_fun, h0, h1]
    · simp only [show β ≠ 0 from fun h ↦ by simp [h] at h0, ↓reduceIte,
        (single_le_iff_fin2 0 β).mpr (by omega), (single_le_iff_fin2 1 β).mpr (by omega),
        one_mul, hc_fun, Finsupp.tsub_apply, Finsupp.single_apply, Fin.reduceEq, tsub_zero,
        h0, h1, Nat.add_sub_cancel]
      rw [show a + 1 + (b + 1) = a + b + 1 + 1 by omega, show a + (b + 1) = a + b + 1 by omega,
        show a + 1 + b = a + b + 1 by omega, Nat.choose_succ_succ (a + b + 1) a]; push_cast; ring
  have hcc : constantCoeff (1 - X 0 - X 1 : MvPowerSeries (Fin 2) ℂ) ≠ 0 := by
    rw [map_sub, map_sub, constantCoeff_one, constantCoeff_X, constantCoeff_X]; norm_num
  have heq : geomSum2 = geomSum2Fun := by
    rw [geomSum2_def, ← mul_one (1 - X 0 - X 1 : MvPowerSeries (Fin 2) ℂ)⁻¹]
    conv_lhs => rhs; rw [← hmul_s]
    rw [← mul_assoc, mul_comm (1 - X 0 - X 1 : MvPowerSeries (Fin 2) ℂ)⁻¹ _,
      MvPowerSeries.mul_inv_cancel _ hcc, one_mul]
  exact heq ▸ hc_fun α

/-- `geomSum2` converges absolutely on `ball 0 (1/2) × ball 0 (1/2)`. -/
theorem geomSum2_summable {z : Fin 2 → ℂ}
    (hz : z ∈ Set.univ.pi fun _ : Fin 2 ↦ Metric.ball (0 : ℂ) (1 / 2)) :
    Summable fun α : Fin 2 →₀ ℕ ↦ ‖(∏ j, z j ^ α j) * coeff α geomSum2‖ := by
  let e : (Fin 2 →₀ ℕ) ≃ ℕ × ℕ := ⟨fun α ↦ (α 0, α 1), fun p ↦ Finsupp.equivFunOnFinite.symm
    ![p.1, p.2], fun α ↦ by ext j; fin_cases j <;> simp, fun p ↦ by simp⟩
  have hs (k : Fin 2) : Summable fun m : ℕ ↦ (2 * ‖z k‖) ^ m := summable_geometric_of_lt_one
    (by positivity) (by have := mem_ball_zero_iff.mp (hz k trivial); linarith)
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun α ↦ ?_) (e.summable_iff.mpr
    ((hs 0).mul_of_nonneg (hs 1) (fun _ ↦ by positivity) fun _ ↦ by positivity))
  rw [geomSum2_coeff, norm_mul, norm_prod, Fin.prod_univ_two, norm_pow, norm_pow,
    Complex.norm_natCast]
  have hch : (Nat.choose (α 0 + α 1) (α 0) : ℝ) ≤ 2 ^ (α 0 + α 1) := by
    exact_mod_cast (Finset.single_le_sum (f := Nat.choose (α 0 + α 1))
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_range.mpr (by omega))).trans_eq
      (Nat.sum_range_choose _)
  exact (mul_le_mul_of_nonneg_left hch (by positivity)).trans_eq
    (by simp [e, pow_add, mul_pow]; ring)

/-- Every weighted slice series of `geomSum2` along `(t, w 0 * t)` is univariate rational. -/
theorem geomSum2_sliceSeries_isRational (w : Fin 1 → ℂ) :
    PowerSeries.IsRational (sliceSeries geomSum2 (fun _ ↦ 1) w) := by
  suffices h : sliceSeries geomSum2 (fun _ ↦ 1) w = PowerSeries.mk fun v ↦ (w 0 + 1) ^ v from
    h ▸ PowerSeries.isRational_mk_pow (w 0 + 1)
  ext v; rw [coeff_sliceSeries, eval_slicePoly, PowerSeries.coeff_mk, ← Finset.sum_filter]
  have hbij : (∑ α ∈ (Finset.Iic (Finsupp.equivFunOnFinite.symm (Fin.cons v
        (fun _ : Fin 1 ↦ v)))).filter (fun α ↦ α 0 + ∑ j : Fin 1, 1 * α j.succ = v),
        coeff α geomSum2 * ∏ j : Fin 1, w j ^ α j.succ) =
      ∑ k ∈ Finset.range (v + 1), (Nat.choose v k : ℂ) * w 0 ^ k := by
    symm; refine Finset.sum_bij (fun k _ ↦ Finsupp.equivFunOnFinite.symm ![v - k, k])
      (fun k hk ↦ ?_) (fun _ _ _ _ h ↦ by simpa using congrArg (· 1) h)
      (fun α hα ↦ ?_) (fun k hk ↦ ?_)
    · rw [Finset.mem_range] at hk; rw [Finset.mem_filter, Finset.mem_Iic]
      exact ⟨fun j ↦ by fin_cases j <;> simp; omega, by simp; omega⟩
    · rw [Finset.mem_filter] at hα; have h0 : α 0 = v - α 1 := by simp at hα; omega
      exact ⟨α 1, Finset.mem_range.mpr (by simp at hα; omega), by
        ext j; fin_cases j <;> simp [h0]⟩
    · rw [Finset.mem_range] at hk; rw [geomSum2_coeff]
      simp [Nat.sub_add_cancel (Nat.le_of_lt_succ hk), Nat.choose_symm (Nat.le_of_lt_succ hk)]
  rw [hbij, add_pow]; exact Finset.sum_congr rfl fun k _ ↦ by simp [mul_comm, one_pow]

/-- Sharpness witness `(X 1 - X 0) * exp (X 0)`: entire on `ℂ^2`, rational (`= 0`) along
the countably many lines `z₁ = exp (I θ) z₀` with `θ ∈ 2 π ℤ`, yet not multivariate rational. -/
noncomputable def siciakSharpnessWitness : MvPowerSeries (Fin 2) ℂ :=
  let exp0 : MvPowerSeries (Fin 2) ℂ := fun α ↦ if α 1 = 0 then ((α 0).factorial : ℂ)⁻¹ else 0
  (X 1 - X 0) * exp0

/-- Definitional unfolding of `MvPowerSeries.siciakSharpnessWitness`. -/
theorem siciakSharpnessWitness_def :
    siciakSharpnessWitness =
      let exp0 : MvPowerSeries (Fin 2) ℂ :=
        fun α ↦ if α 1 = 0 then ((α 0).factorial : ℂ)⁻¹ else 0
      (X 1 - X 0) * exp0 := by rw [siciakSharpnessWitness]

private noncomputable def mkExp0 : MvPowerSeries (Fin 2) ℂ :=
  fun α ↦ if α 1 = 0 then ((α 0).factorial : ℂ)⁻¹ else 0

@[simp]
private lemma coeff_mkExp0 (α : Fin 2 →₀ ℕ) :
    coeff α mkExp0 = if α 1 = 0 then ((α 0).factorial : ℂ)⁻¹ else 0 := rfl

private lemma siciakSharpnessWitness_eq_mul_mkExp0 :
    siciakSharpnessWitness = (X 1 - X 0) * mkExp0 := rfl

private lemma mkExp0_summable (z : Fin 2 → ℂ) :
    Summable fun α : Fin 2 →₀ ℕ ↦ ‖(∏ j, z j ^ α j) * coeff α mkExp0‖ := by
  let F : (Fin 2 →₀ ℕ) → ℝ := fun α ↦ if α 1 = 0 then ‖z 0‖ ^ α 0 / ((α 0).factorial : ℝ) else 0
  have hcomp : Summable F := ((Finsupp.single_injective (0 : Fin 2)).summable_iff fun α hα ↦ by
    by_cases h1 : α 1 = 0
    · exact False.elim (hα ⟨α 0, by ext j; fin_cases j <;> simp [h1]⟩)
    · simp [F, h1]).mp ((Real.summable_pow_div_factorial ‖z 0‖).congr fun k ↦ by simp [F])
  exact hcomp.congr fun α ↦ by
    by_cases h1 : α 1 = 0 <;> simp [F, h1, Fin.prod_univ_two, norm_pow, div_eq_mul_inv]

/-- `siciakSharpnessWitness` converges absolutely on all of `ℂ^2`. -/
theorem siciakSharpnessWitness_summable (z : Fin 2 → ℂ) :
    Summable fun α : Fin 2 →₀ ℕ ↦ ‖(∏ j, z j ^ α j) * coeff α siciakSharpnessWitness‖ := by
  have hsum_shift (k : Fin 2) :
      Summable fun α : Fin 2 →₀ ℕ ↦ ‖(∏ j, z j ^ α j) * coeff α (X k * mkExp0)‖ := by
    let s := Finsupp.single k 1
    refine ((add_right_injective s).summable_iff fun α hα ↦ by
      rw [X_eq_monomial_single k, coeff_monomial_mul,
        ite_eq_right_iff.mpr fun hle ↦ False.elim (hα ⟨α - s, add_tsub_cancel_of_le hle⟩),
        mul_zero, norm_zero]).mp (((mkExp0_summable z).mul_left ‖z k‖).congr fun β ↦ ?_)
    dsimp only [Function.comp_def]
    rw [X_eq_monomial_single k, coeff_monomial_mul,
      ite_eq_left_iff.mpr fun h ↦ False.elim (h le_self_add), add_tsub_cancel_left,
      show (∏ j : Fin 2, z j ^ (s + β) j) = z k * ∏ j : Fin 2, z j ^ β j by
        fin_cases k <;> simp [s, Fin.prod_univ_two, pow_add] <;> ring]
    simp only [one_mul, mul_assoc, norm_mul]
  rw [siciakSharpnessWitness_eq_mul_mkExp0, sub_mul]
  exact Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    (fun α ↦ by simp only [map_sub, mul_sub]; exact norm_sub_le _ _)
    ((hsum_shift 1).add (hsum_shift 0))

/-- Along any `θ 0 ∈ Set.range (fun k : ℤ ↦ 2 * Real.pi * k)`, the slice series of
`siciakSharpnessWitness` vanishes identically and is therefore univariate rational. -/
theorem siciakSharpnessWitness_sliceSeries_eq_zero_of_mem {θ : Fin 1 → ℝ}
    (hθ : θ 0 ∈ Set.range (fun k : ℤ ↦ 2 * Real.pi * k)) :
    sliceSeries siciakSharpnessWitness (fun _ ↦ 1)
        (fun j ↦ Complex.exp (Complex.I * θ j)) = 0 ∧
      PowerSeries.IsRational (sliceSeries siciakSharpnessWitness (fun _ ↦ 1)
        (fun j ↦ Complex.exp (Complex.I * θ j))) := by
  obtain ⟨k, hk⟩ := hθ
  have hexp : (fun j : Fin 1 ↦ Complex.exp (Complex.I * (θ j : ℂ))) = fun _ ↦ 1 := by
    ext j; rw [Subsingleton.elim j 0, ← hk, show Complex.I * ((2 * Real.pi * k : ℝ) : ℂ) =
      ↑k * (2 * ↑Real.pi * Complex.I) by push_cast; ring, Complex.exp_int_mul_two_pi_mul_I]
  have hzero : sliceSeries siciakSharpnessWitness (fun _ ↦ 1) (fun _ ↦ 1) = 0 := by
    ext v; rw [coeff_sliceSeries, eval_slicePoly, map_zero]
    have hc_w (α : Fin 2 →₀ ℕ) : coeff α siciakSharpnessWitness =
        (if α 1 = 1 then ((α 0).factorial : ℂ)⁻¹ else 0) -
          (if α 1 = 0 ∧ 1 ≤ α 0 then (((α 0 - 1).factorial : ℕ) : ℂ)⁻¹ else 0) := by
      rw [siciakSharpnessWitness_eq_mul_mkExp0, sub_mul, map_sub, X_eq_monomial_single 1,
        X_eq_monomial_single 0, coeff_monomial_mul, coeff_monomial_mul]
      simp only [single_le_iff_fin2, one_mul, coeff_mkExp0, Finsupp.tsub_apply,
        Finsupp.single_apply, Fin.reduceEq]; split_ifs <;> simp_all <;> omega
    cases v with
    | zero =>
      refine Finset.sum_eq_zero fun α _ ↦ ?_; split_ifs with hwt
      · simp [hc_w, show α 0 = 0 by simp at hwt; omega, show α 1 = 0 by simp at hwt; omega]
      · rfl
    | succ u =>
      let S := Finset.Iic (Finsupp.equivFunOnFinite.symm
        (Fin.cons (u + 1) (fun _ : Fin 1 ↦ u + 1)))
      let α₁ := Finsupp.equivFunOnFinite.symm ![u, 1]
      let α₀ := Finsupp.equivFunOnFinite.symm ![u + 1, 0]
      have hne : α₁ ≠ α₀ := fun h ↦ by simpa [α₁, α₀] using congrArg (· 1) h
      rw [← Finset.add_sum_erase S _ (a := α₁) (Finset.mem_Iic.mpr fun j ↦ by
          fin_cases j <;> simp [α₁]), ← Finset.add_sum_erase (S.erase α₁) _ (a := α₀)
          (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_Iic.mpr fun j ↦ by
            fin_cases j <;> simp [α₀]⟩)]
      rw [show (∑ α ∈ (S.erase α₁).erase α₀,
          if α 0 + ∑ j : Fin 1, 1 * α j.succ = u + 1 then
            coeff α siciakSharpnessWitness * ∏ j : Fin 1, (1 : ℂ) ^ α j.succ else 0) = 0 from by
        refine Finset.sum_eq_zero fun α hα ↦ ?_
        rw [Finset.mem_erase, Finset.mem_erase] at hα; split_ifs with hwt
        · simp only [Fin.sum_univ_one, Fin.succ_zero_eq_one, one_mul] at hwt
          rw [hc_w, ite_eq_right_iff.mpr fun h1 ↦ False.elim (hα.2.1 (by
              ext j; fin_cases j <;> simp [α₁, h1]; omega)),
            ite_eq_right_iff.mpr fun ⟨h1, _⟩ ↦ False.elim (hα.1 (by
              ext j; fin_cases j <;> simp [α₀, h1]; omega)), sub_zero, zero_mul]
        · rfl, add_zero]; simp [hc_w, α₁, α₀]
  rw [hexp, hzero]; exact ⟨rfl, PowerSeries.isRational_zero⟩

private lemma eval_aeval_slice_zero (P : MvPolynomial (Fin 2) ℂ) (t y : ℂ) :
    (MvPolynomial.aeval ![Polynomial.X, Polynomial.C y] P).eval t = P.eval ![t, y] := by
  induction P using MvPolynomial.induction_on with
  | C _ => simp | add _ _ ha hb => simp [ha, hb] | mul_X _ i ha => fin_cases i <;> simp [ha]

private lemma norm_sum_range_eval_le (p : ℂ[X]) (m : ℕ) {x : ℝ} (hx : 1 ≤ x) :
    ‖∑ i ∈ Finset.range m, p.coeff i * (x : ℂ) ^ i‖ ≤
      (∑ i ∈ Finset.range m, ‖p.coeff i‖) * x ^ (m - 1) := by
  rw [Finset.sum_mul]; refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi ↦ ?_)
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (zero_le_one.trans hx)]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ hx (Nat.le_sub_one_of_lt (Finset.mem_range.mp hi))) (norm_nonneg _)

private lemma not_countable_univ_complex : ¬ (Set.univ : Set ℂ).Countable := fun h ↦
  Set.not_countable_univ (α := ℝ)
    (Set.MapsTo.countable_of_injOn (fun _ _ ↦ trivial) Complex.ofReal_injective.injOn h)

/-- `siciakSharpnessWitness` is not multivariate rational, demonstrating that uncountability
of the set of slices in `isRational_of_uncountable_slice_isRational` cannot be weakened to
countably infinite sets. -/
theorem not_isRational_siciakSharpnessWitness : ¬ siciakSharpnessWitness.IsRational := by
  intro hrat; obtain ⟨P, Q, hQ, hmul⟩ := hrat.exists_ne_zero
  let Q' : MvPolynomial (Fin 2) ℂ := Q * (MvPolynomial.X 1 - MvPolynomial.X 0)
  have hQ'_ne : Q' ≠ 0 := mul_ne_zero hQ fun h ↦ by
    have := congrArg (MvPolynomial.eval ![0, 1]) h; simp at this
  have hmul' : (Q' : MvPowerSeries (Fin 2) ℂ) * mkExp0 = (P : MvPowerSeries (Fin 2) ℂ) := by
    rw [show Q' = Q * (MvPolynomial.X 1 - MvPolynomial.X 0) from rfl,
      ← MvPolynomial.coeToMvPowerSeries.ringHom_apply, map_mul, map_sub]
    simp only [MvPolynomial.coeToMvPowerSeries.ringHom_apply, MvPolynomial.coe_X]
    rw [mul_assoc, ← siciakSharpnessWitness_eq_mul_mkExp0, hmul]
  obtain ⟨z₀, hz₀⟩ : ∃ z : Fin 2 → ℂ, Q'.eval z ≠ 0 := by
    by_contra hvan; push Not at hvan
    exact hQ'_ne (MvPolynomial.eq_zero_of_uncountable_pi_eval_eq_zero
      (fun _ ↦ not_countable_univ_complex) fun z _ ↦ hvan z)
  let q₁ : ℂ[X] := MvPolynomial.aeval ![Polynomial.X, Polynomial.C (z₀ 1)] Q'
  let p₁ : ℂ[X] := MvPolynomial.aeval ![Polynomial.X, Polynomial.C (z₀ 1)] P
  have hq₁_ne : q₁ ≠ 0 := fun h0 ↦ hz₀ (by
    simpa [q₁, h0, show ![z₀ 0, z₀ 1] = z₀ by ext j; fin_cases j <;> rfl]
      using (eval_aeval_slice_zero Q' (z₀ 0) (z₀ 1)).symm)
  have hexp_eq (x : ℝ) : q₁.eval (x : ℂ) * Complex.exp (x : ℂ) = p₁.eval (x : ℂ) := by
    have hrel := eval_mul_tsum_eq_eval_of_mul_eq hmul'
      ((mkExp0_summable ![((x : ℝ) : ℂ), z₀ 1]).of_norm.congr fun _ ↦ mul_comm _ _)
    have hts := (Finsupp.single_injective (0 : Fin 2)).tsum_eq
      (f := fun α : Fin 2 →₀ ℕ ↦ coeff α mkExp0 * ∏ j, ![((x : ℝ) : ℂ), z₀ 1] j ^ α j)
      fun α hα ↦ by
        by_cases h1 : α 1 = 0
        · exact ⟨α 0, by ext j; fin_cases j <;> simp [h1]⟩
        · exact False.elim (hα (by simp [h1]))
    rw [show (∑' α : Fin 2 →₀ ℕ, coeff α mkExp0 * ∏ j, ![((x : ℝ) : ℂ), z₀ 1] j ^ α j) =
        Complex.exp (x : ℂ) from by
          rw [← hts, Complex.exp_eq_exp_ℂ, NormedSpace.exp_eq_tsum ℂ]
          exact tsum_congr fun k ↦ by simp [Fin.prod_univ_two, smul_eq_mul],
      ← eval_aeval_slice_zero Q' (x : ℂ) (z₀ 1),
      ← eval_aeval_slice_zero P (x : ℂ) (z₀ 1)] at hrel
    exact hrel
  let Cp := ∑ i ∈ Finset.range (p₁.natDegree + 1), ‖p₁.coeff i‖
  let dq := q₁.natDegree; let Cq := ∑ i ∈ Finset.range dq, ‖q₁.coeff i‖
  have hl : 0 < ‖q₁.leadingCoeff‖ := norm_pos_iff.mpr (Polynomial.leadingCoeff_ne_zero.mpr hq₁_ne)
  have hbound : ∀ᶠ x : ℝ in atTop, Real.exp x / x ^ p₁.natDegree ≤
      2 * Cp / ‖q₁.leadingCoeff‖ := by
    filter_upwards [eventually_ge_atTop (max 1 (2 * Cq / ‖q₁.leadingCoeff‖))] with x hx
    have hx1 : 1 ≤ x := (le_max_left _ _).trans hx
    have hx_pos : 0 < x := zero_lt_one.trans_le hx1
    have hhalf : Cq * x ^ (dq - 1) ≤ (‖q₁.leadingCoeff‖ / 2) * x ^ dq := by
      cases hdq : dq with
      | zero => simp only [Cq, hdq, Finset.range_zero, Finset.sum_empty, zero_mul]; positivity
      | succ d =>
        have hCq : Cq ≤ (‖q₁.leadingCoeff‖ / 2) * x := by
          have h := mul_le_mul_of_nonneg_left ((le_max_right _ _).trans hx) (half_pos hl).le
          linarith [show (‖q₁.leadingCoeff‖ / 2) * (2 * Cq / ‖q₁.leadingCoeff‖) = Cq by
            field_simp]
        simpa [hdq, pow_succ', mul_assoc] using mul_le_mul_of_nonneg_right hCq (by positivity)
    have hrev := norm_sub_le_norm_add (q₁.leadingCoeff * (x : ℂ) ^ dq)
      (∑ i ∈ Finset.range dq, q₁.coeff i * (x : ℂ) ^ i)
    rw [show q₁.leadingCoeff * (x : ℂ) ^ dq + ∑ i ∈ Finset.range dq,
          q₁.coeff i * (x : ℂ) ^ i = q₁.eval (x : ℂ) by
        rw [Polynomial.eval_eq_sum_range, Finset.sum_range_succ, add_comm]; rfl,
      norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hx_pos.le] at hrev
    have hq_low : ‖q₁.leadingCoeff‖ / 2 ≤ ‖q₁.eval (x : ℂ)‖ := by
      linarith [le_mul_of_one_le_right (by positivity : 0 ≤ ‖q₁.leadingCoeff‖ / 2)
        (one_le_pow₀ hx1 (n := dq)), hhalf, norm_sum_range_eval_le q₁ dq hx1, hrev]
    have hnorm := congrArg norm (hexp_eq x)
    rw [norm_mul, ← Complex.ofReal_exp, Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_pos x).le] at hnorm
    have hCp : ‖p₁.eval (x : ℂ)‖ ≤ Cp * x ^ p₁.natDegree := by
      rw [Polynomial.eval_eq_sum_range]; exact norm_sum_range_eval_le p₁ _ hx1
    have h1 : (‖q₁.leadingCoeff‖ / 2) * Real.exp x ≤ Cp * x ^ p₁.natDegree :=
      (mul_le_mul_of_nonneg_right hq_low (Real.exp_pos x).le).trans (hnorm.symm ▸ hCp)
    rw [div_le_iff₀ (pow_pos hx_pos _), div_mul_eq_mul_div, le_div_iff₀ hl]; linarith
  obtain ⟨x, hx1, hx2⟩ := ((Real.tendsto_exp_div_pow_atTop p₁.natDegree).eventually_gt_atTop
    (2 * Cp / ‖q₁.leadingCoeff‖)).and hbound |>.exists
  linarith

end Witnesses

end MvPowerSeries
