module

public import PaperLib.RingTheory.MvPowerSeries.Rational
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Data.Set.Countable

import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Localization.Integral
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.MvPowerSeries.Substitution
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.Polynomial.RationalRoot
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Topology.MetricSpace.Pseudo.Pi
import TauCeti.RingTheory.MvPowerSeries.NonZeroDivisors

/-!
# Uncountable Zero-Locus Kernel and Denominator Clearing on Polydiscs

This module proves the multivariate uncountable zero-locus kernel lemma and the denominator-clearing
theorem for convergent complex multivariate power series satisfying polynomial relations `Q * f = P`
with `Q ≠ 0`.

## Main declarations

* `Complex.uncountable_image_exp_I_mul`: images of uncountable real sets under `θ ↦ exp (I * θ)`
  are uncountable in `ℂ`.
* `MvPolynomial.eventually_eq_zero_of_uncountable_pi_eventually_eval_eq_zero`,
  `MvPolynomial.eq_zero_of_uncountable_pi_eval_eq_zero`: uncountable zero-locus polynomial kernel
  lemmas over an integral domain.
* `MvPowerSeries.eval_mul_tsum_eq_eval_of_mul_eq`: pointwise polynomial evaluation identity for
  convergent power series satisfying `Q * f = P`.
* `MvPowerSeries.exists_constantCoeff_ne_zero_of_mul_eq_analytic`: denominator-clearing theorem
  showing that any convergent complex power series satisfying `Q * f = P` with `Q ≠ 0` is
  `MvPowerSeries.IsRational`.
-/

public section

open Filter Metric Set Topology
open scoped Polynomial

section UncountableKernel

namespace Complex

/-- Each fiber of `θ ↦ exp (I * θ)` on `ℝ` is countable, so images of uncountable subsets of `ℝ`
remain uncountable in `ℂ`. -/
theorem uncountable_image_exp_I_mul {S : Set ℝ} (hS : ¬ S.Countable) :
    ¬ ((fun θ : ℝ ↦ Complex.exp (Complex.I * (θ : ℂ))) '' S).Countable := by
  let g : ℝ → ℂ := fun θ ↦ Complex.exp (Complex.I * (θ : ℂ))
  have hfib (z : ℂ) : (g ⁻¹' {z}).Countable := by
    by_cases hne : (g ⁻¹' {z}).Nonempty
    · obtain ⟨θ₀, hθ₀⟩ := hne
      refine (Set.countable_range (fun k : ℤ ↦ θ₀ + 2 * Real.pi * k)).mono fun θ hθ ↦ ?_
      obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp (hθ.symm ▸ hθ₀.symm)
      have him := congrArg Complex.im hk
      have hmul_im : (↑k * (2 * ↑Real.pi * Complex.I)).im = ↑k * (2 * Real.pi) := by
        rw [show (↑k : ℂ) = ((k : ℝ) : ℂ) from by push_cast; rfl, Complex.im_ofReal_mul]
        norm_cast; simp
      simp only [Complex.mul_im, Complex.I_re, Complex.ofReal_im, mul_zero, Complex.I_im,
        Complex.ofReal_re, one_mul, zero_add, Complex.add_im, hmul_im] at him
      exact ⟨k, by linarith⟩
    · rw [Set.not_nonempty_iff_eq_empty.mp hne]; exact Set.countable_empty
  exact fun himg ↦ hS ((himg.biUnion fun z _ ↦ hfib z).mono fun θ hθ ↦
    Set.mem_biUnion (Set.mem_image_of_mem g hθ) rfl)

end Complex

namespace MvPolynomial

private lemma eq_zero_of_infinite_eval_eq_zero {K : Type*} [CommRing K] [IsDomain K]
    {p : K[X]} {S : Set K} (hS : S.Infinite) (hp : ∀ x ∈ S, p.eval x = 0) : p = 0 := by
  classical
  exact by_contra fun hp0 ↦ hS ((p.roots.toFinset.finite_toSet).subset fun x hx ↦
    Finset.mem_coe.mpr (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hp0).mpr (hp x hx))))

/-- **Uncountable zero-locus / polynomial kernel lemma**: if `U : Fin n → Set K` has uncountable
coordinates over an integral domain `K` and a sequence `H : ℕ → MvPolynomial (Fin n) K` vanishes
eventually pointwise on `Set.univ.pi U`, then `H k = 0` for all sufficiently large `k`. -/
theorem eventually_eq_zero_of_uncountable_pi_eventually_eval_eq_zero {K : Type*} [CommRing K]
    [IsDomain K] {n : ℕ} {U : Fin n → Set K} (hU : ∀ j, ¬ (U j).Countable)
    {H : ℕ → MvPolynomial (Fin n) K}
    (hH : ∀ w ∈ Set.univ.pi U, ∃ d : ℕ, ∀ k ≥ d, (H k).eval w = 0) :
    ∃ D : ℕ, ∀ k ≥ D, H k = 0 := by
  induction n with
  | zero =>
    obtain ⟨d, hd⟩ := hH Fin.elim0 fun j _ ↦ Fin.elim0 j; refine ⟨d, fun k hk ↦ ?_⟩
    have h0 := hd k hk; rw [MvPolynomial.eq_C_of_isEmpty (H k)] at h0 ⊢; simpa using h0
  | succ n ih =>
    by_contra hno; push Not at hno; choose idx hidx_ge hidx_ne using hno
    let G (r : ℕ) := (MvPolynomial.finSuccEquiv K n (H (idx r))).leadingCoeff
    have hG_ne (r : ℕ) : G r ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr
      fun h0 ↦ hidx_ne r ((MvPolynomial.finSuccEquiv K n).map_eq_zero_iff.mp h0)
    have hG_ev : ∀ y ∈ Set.univ.pi (Fin.tail U), ∃ d : ℕ, ∀ r ≥ d, (G r).eval y = 0 := by
      intro y hy
      let S (d : ℕ) : Set K := {x ∈ U 0 | ∀ k ≥ d, (H k).eval (Fin.cons x y) = 0}
      obtain ⟨d, hd_unc⟩ : ∃ d : ℕ, ¬ (S d).Countable := by
        by_contra hcnt; push Not at hcnt
        refine hU 0 ((Set.countable_iUnion hcnt).mono fun x hx ↦ ?_)
        obtain ⟨d, hd⟩ := hH (Fin.cons x y)
          (Set.mem_univ_pi.mpr (Fin.cases hx fun j ↦ Set.mem_univ_pi.mp hy j))
        exact Set.mem_iUnion.mpr ⟨d, hx, hd⟩
      refine ⟨d, fun r hr ↦ ?_⟩
      let p : K[X] := (MvPolynomial.finSuccEquiv K n (H (idx r))).map (MvPolynomial.eval y)
      have hp0 : p = 0 := eq_zero_of_infinite_eval_eq_zero (fun hf ↦ hd_unc hf.countable)
        fun x hx ↦ (MvPolynomial.eval_eq_eval_mv_eval' y x (H (idx r))).symm.trans
          (hx.2 (idx r) (hr.trans (hidx_ge r)))
      simpa only [p, Polynomial.coeff_map, Polynomial.coeff_zero, Polynomial.coeff_natDegree] using
        congrArg (fun q : K[X] ↦ q.coeff (MvPolynomial.finSuccEquiv K n (H (idx r))).natDegree)
          hp0
    obtain ⟨R₀, hR₀⟩ := ih (fun j ↦ hU j.succ) hG_ev; exact hG_ne R₀ (hR₀ R₀ le_rfl)

/-- Single-polynomial specialization of the uncountable zero-locus lemma: a polynomial
vanishing on a product of uncountable sets is identically zero. -/
theorem eq_zero_of_uncountable_pi_eval_eq_zero {K : Type*} [CommRing K] [IsDomain K]
    {n : ℕ} {U : Fin n → Set K} (hU : ∀ j, ¬ (U j).Countable) {H : MvPolynomial (Fin n) K}
    (hH : ∀ w ∈ Set.univ.pi U, H.eval w = 0) : H = 0 :=
  let ⟨D, hD⟩ := eventually_eq_zero_of_uncountable_pi_eventually_eval_eq_zero hU
    (H := fun _ ↦ H) (fun w hw ↦ ⟨0, fun _ _ ↦ hH w hw⟩)
  hD D le_rfl

end MvPolynomial

end UncountableKernel

namespace MvPowerSeries

/-! ### Evaluation Compatibility and Denominator Clearing -/

section DenominatorClearing

/-- If `(Q : MvPowerSeries (Fin d) ℂ) * f = P` and `f` converges at `z : Fin d → ℂ`, then
`Q.eval z * ∑' α, coeff α f * ∏ j, z j ^ α j = P.eval z`. -/
theorem eval_mul_tsum_eq_eval_of_mul_eq {d : ℕ} {f : MvPowerSeries (Fin d) ℂ}
    {P Q : MvPolynomial (Fin d) ℂ}
    (hmul : (Q : MvPowerSeries (Fin d) ℂ) * f = (P : MvPowerSeries (Fin d) ℂ))
    {z : Fin d → ℂ} (hsum : Summable fun α : Fin d →₀ ℕ ↦ coeff α f * (∏ j, z j ^ α j)) :
    MvPolynomial.eval z Q * (∑' α : Fin d →₀ ℕ, coeff α f * (∏ j, z j ^ α j)) =
      MvPolynomial.eval z P := by
  classical
  have hmono (β : Fin d →₀ ℕ) (c : ℂ) : HasSum (fun γ : Fin d →₀ ℕ ↦
      coeff γ ((MvPolynomial.monomial β c : MvPowerSeries (Fin d) ℂ) * f) * ∏ j, z j ^ γ j)
      ((c * ∏ j, z j ^ β j) * ∑' α : Fin d →₀ ℕ, coeff α f * ∏ j, z j ^ α j) := by
    rw [← (add_right_injective β).hasSum_iff fun γ hγ ↦ by
      rw [MvPolynomial.coe_monomial, coeff_monomial_mul, ite_eq_right_iff.mpr fun hle ↦
        False.elim (hγ ⟨γ - β, add_tsub_cancel_of_le hle⟩), zero_mul]]
    refine (hsum.hasSum.mul_left (c * ∏ j, z j ^ β j)).congr_fun fun α ↦ ?_
    dsimp only [Function.comp_def]; rw [MvPolynomial.coe_monomial, coeff_monomial_mul,
      ite_eq_left_iff.mpr fun h ↦ False.elim (h le_self_add), add_tsub_cancel_left]
    simp only [Finsupp.add_apply, pow_add, Finset.prod_mul_distrib]; ring
  have hLHS : HasSum (fun γ : Fin d →₀ ℕ ↦
      coeff γ ((Q : MvPowerSeries (Fin d) ℂ) * f) * ∏ j, z j ^ γ j)
      (MvPolynomial.eval z Q * ∑' α : Fin d →₀ ℕ, coeff α f * ∏ j, z j ^ α j) := by
    rw [MvPolynomial.eval_eq', Finset.sum_mul]
    refine (hasSum_sum fun β _ ↦ hmono β (Q.coeff β)).congr_fun fun γ ↦ ?_
    rw [show (Q : MvPowerSeries (Fin d) ℂ) * f = ∑ β ∈ Q.support,
        (MvPolynomial.monomial β (Q.coeff β) : MvPowerSeries (Fin d) ℂ) * f by
      conv_lhs => rw [Q.as_sum, ← MvPolynomial.coeToMvPowerSeries.ringHom_apply, map_sum,
        Finset.sum_mul]
      simp only [MvPolynomial.coeToMvPowerSeries.ringHom_apply], map_sum, Finset.sum_mul]
  exact (hmul ▸ hLHS).unique (by
    simpa [MvPolynomial.eval_eq', Finsupp.prod_fintype] using hasSum_sum_of_ne_finset_zero
      (s := P.support) (f := fun γ ↦ coeff γ (P : MvPowerSeries (Fin d) ℂ) * ∏ j, z j ^ γ j)
      fun γ hγ ↦ by simp [MvPolynomial.notMem_support_iff.mp hγ])

private lemma not_countable_univ_complex : ¬ (Set.univ : Set ℂ).Countable := fun h ↦
  Set.not_countable_univ (α := ℝ)
    (Set.MapsTo.countable_of_injOn (fun _ _ ↦ trivial) Complex.ofReal_injective.injOn h)

private lemma not_countable_ball_complex {r : ℝ} (hr : 0 < r) :
    ¬ (Metric.ball (0 : ℂ) r).Countable := by
  let c : ℝ := r / (2 * Real.pi); have hc : 0 < c := by positivity
  refine fun hcnt ↦ Set.not_countable_univ (α := ℝ) (Set.MapsTo.countable_of_injOn
    (f := fun x : ℝ ↦ ((c * Real.arctan x : ℝ) : ℂ)) (fun x _ ↦ ?_)
    (fun _ _ _ _ h ↦ Real.arctan_injective (mul_left_cancel₀ hc.ne' (Complex.ofReal_injective h)))
    hcnt)
  rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos hc]
  have hpi := abs_lt.mpr ⟨Real.neg_pi_div_two_lt_arctan x, Real.arctan_lt_pi_div_two x⟩
  have h5 : c * (Real.pi / 2) = r / 4 := by dsimp [c]; field_simp; norm_num
  linarith [mul_lt_mul_of_pos_left hpi hc]

private lemma not_countable_ne_zero_complex : ¬ ({x : ℂ | x ≠ 0} : Set ℂ).Countable := fun hcnt ↦
  not_countable_univ_complex ((by ext x; simp [em] : ({x : ℂ | x ≠ 0} ∪ {0} : Set ℂ) = Set.univ) ▸
    hcnt.union (Set.countable_singleton 0))

private lemma exists_homogeneous_top_eval_cons_one_ne_zero {n : ℕ}
    {Q : MvPolynomial (Fin (n + 1)) ℂ} (hQ : Q ≠ 0) :
    ∃ c : Fin n → ℂ, (Q.homogeneousComponent Q.totalDegree).eval (Fin.cons 1 c) ≠ 0 := by
  let d := Q.totalDegree; let Qd := Q.homogeneousComponent d
  have hQd_ne : Qd ≠ 0 := by
    obtain ⟨α, hα_mem, hα_max⟩ := Finset.exists_mem_eq_sup Q.support
      (MvPolynomial.support_nonempty.mpr hQ) (fun s : Fin (n + 1) →₀ ℕ ↦ s.sum fun _ e ↦ e)
    have hdeg : α.degree = d := by
      simpa [d, MvPolynomial.totalDegree, Finsupp.degree_eq_weight_one, Finsupp.weight_apply]
        using hα_max.symm
    intro h0; exact MvPolynomial.mem_support_iff.mp hα_mem (by
      simpa [Qd, MvPolynomial.coeff_homogeneousComponent, hdeg] using
        congrArg (fun p : MvPolynomial (Fin (n + 1)) ℂ ↦ p.coeff α) h0)
  by_contra hvan; push Not at hvan
  let U : Fin (n + 1) → Set ℂ := Fin.cons {x : ℂ | x ≠ 0} (fun _ ↦ Set.univ)
  refine hQd_ne (MvPolynomial.eq_zero_of_uncountable_pi_eval_eq_zero
    (Fin.cases (motive := fun k ↦ ¬ (U k).Countable)
      not_countable_ne_zero_complex fun _ ↦ not_countable_univ_complex) fun z hz ↦ ?_)
  have hz0 : z 0 ≠ 0 := (Set.mem_univ_pi.mp hz) 0
  let u : Fin (n + 1) → ℂ := Fin.cons 1 (fun j ↦ (z 0)⁻¹ * z j.succ)
  have hzu : ∀ k : Fin (n + 1), z k = z 0 * u k :=
    Fin.cases (by simp [u]) (fun j ↦ by simp [u, mul_inv_cancel_left₀ hz0])
  have hev : Qd.eval z = z 0 ^ d * Qd.eval u := by
    rw [MvPolynomial.eval_eq', MvPolynomial.eval_eq', Finset.mul_sum]
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    have hsdeg : ∑ k : Fin (n + 1), s k = d := by_contra fun hne ↦ MvPolynomial.mem_support_iff.mp
      hs ((MvPolynomial.homogeneousComponent_isHomogeneous d Q).coeff_eq_zero (by
        rw [Finsupp.degree_eq_weight_one, Finsupp.weight_apply,
          Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]; simpa using hne))
    rw [Finset.prod_congr rfl fun k _ ↦ by rw [hzu k]]
    simp_rw [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hsdeg]; ring
  rw [hev, hvan (fun j ↦ (z 0)⁻¹ * z j.succ), mul_zero]

private lemma coeff_mul_of_natDegree_le {R : Type*} [CommRing R] {p q : R[X]} {m n : ℕ}
    (hp : p.natDegree ≤ m) (hq : q.natDegree ≤ n) :
    (p * q).coeff (m + n) = p.coeff m * q.coeff n := by
  rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j ↦ p.coeff i * q.coeff j) (m + n), Finset.sum_eq_single m]
  · simp
  · intro i _ hne
    rcases lt_or_gt_of_ne hne with _ | _
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (hq.trans_lt (by omega)), mul_zero]
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (hp.trans_lt (by omega)), zero_mul]
  · exact fun hnot ↦ False.elim (hnot (Finset.mem_range.mpr (by omega)))

private lemma natDegree_prod_le_and_coeff_sum {R ι : Type*} [CommRing R] (s : Finset ι)
    (f : ι → R[X]) (deg : ι → ℕ) (hf : ∀ i ∈ s, (f i).natDegree ≤ deg i) :
    (∏ i ∈ s, f i).natDegree ≤ ∑ i ∈ s, deg i ∧
      (∏ i ∈ s, f i).coeff (∑ i ∈ s, deg i) = ∏ i ∈ s, (f i).coeff (deg i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s has ih =>
    have hfa := hf a (Finset.mem_insert_self a s)
    obtain ⟨hd, hc⟩ := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    rw [Finset.prod_insert has, Finset.sum_insert has]
    exact ⟨Polynomial.natDegree_mul_le.trans (add_le_add hfa hd),
      by rw [coeff_mul_of_natDegree_le hfa hd, hc, Finset.prod_insert has]⟩

private noncomputable def shearPoly {n : ℕ} (c : Fin n → ℂ) :
    Fin (n + 1) → MvPolynomial (Fin (n + 1)) ℂ :=
  Fin.cons (MvPolynomial.X 0)
    (fun j ↦ MvPolynomial.X j.succ + MvPolynomial.C (c j) * MvPolynomial.X 0)

private noncomputable def shearPS {n : ℕ} (c : Fin n → ℂ) :
    Fin (n + 1) → MvPowerSeries (Fin (n + 1)) ℂ :=
  Fin.cons (X 0) (fun j ↦ X j.succ + C (c j) * X 0)

private lemma hasSubst_shearPS {n : ℕ} (c : Fin n → ℂ) : HasSubst (shearPS c) :=
  hasSubst_of_constantCoeff_zero (Fin.cases (by simp [shearPS]) (fun j ↦ by simp [shearPS]))

private lemma subst_coe_aeval_poly {d : ℕ} (a_poly : Fin d → MvPolynomial (Fin d) ℂ)
    (p : MvPolynomial (Fin d) ℂ) :
    (p : MvPowerSeries (Fin d) ℂ).subst (fun k ↦ (a_poly k : MvPowerSeries (Fin d) ℂ)) =
      ((MvPolynomial.aeval a_poly p : MvPolynomial (Fin d) ℂ) : MvPowerSeries (Fin d) ℂ) := by
  rw [subst_coe]; induction p using MvPolynomial.induction_on with
  | C _ => simp [MvPowerSeries.algebraMap_apply]
  | add _ _ hp hq => simp [hp, hq]
  | mul_X _ _ hp => simp [map_mul, MvPolynomial.aeval_X, hp]

private lemma shearPS_eq_coe {n : ℕ} (c : Fin n → ℂ) :
    shearPS c = fun k ↦ (shearPoly c k : MvPowerSeries (Fin (n + 1)) ℂ) :=
  funext <| Fin.cases (by simp [shearPS, shearPoly]) (fun j ↦ by simp [shearPS, shearPoly])

private lemma subst_shearPS_coe {n : ℕ} (c : Fin n → ℂ) (p : MvPolynomial (Fin (n + 1)) ℂ) :
    (p : MvPowerSeries (Fin (n + 1)) ℂ).subst (shearPS c) =
      ((MvPolynomial.aeval (shearPoly c) p : MvPolynomial (Fin (n + 1)) ℂ) :
        MvPowerSeries (Fin (n + 1)) ℂ) :=
  shearPS_eq_coe c ▸ subst_coe_aeval_poly (shearPoly c) p

private lemma shearPS_comp_neg {n : ℕ} (c : Fin n → ℂ) :
    (fun s : Fin (n + 1) ↦ MvPowerSeries.subst (shearPS (-c)) (shearPS c s)) = X := by
  have hsub := hasSubst_shearPS (-c)
  ext1 i; refine Fin.cases (by rw [show shearPS c 0 = X 0 from rfl, subst_X hsub]; simp [shearPS])
    (fun j ↦ ?_) i
  rw [show shearPS c j.succ = X j.succ + C (c j) * X 0 from rfl, ← substAlgHom_apply hsub,
    map_add, map_mul, substAlgHom_apply, substAlgHom_apply, substAlgHom_apply, subst_X hsub,
    subst_X hsub, subst_C]
  simp [shearPS]

private lemma shear_monic {n : ℕ} {Q : MvPolynomial (Fin (n + 1)) ℂ}
    {c : Fin n → ℂ} (hc : (Q.homogeneousComponent Q.totalDegree).eval (Fin.cons 1 c) ≠ 0) :
    let a₀ : ℂ := (Q.homogeneousComponent Q.totalDegree).eval (Fin.cons 1 c)
    (MvPolynomial.finSuccEquiv ℂ n
      (MvPolynomial.C a₀⁻¹ * MvPolynomial.aeval (shearPoly c) Q)).Monic := by
  intro a₀
  let Φ : MvPolynomial (Fin (n + 1)) ℂ →ₐ[ℂ] (MvPolynomial (Fin n) ℂ)[X] :=
    (MvPolynomial.finSuccEquiv ℂ n).toAlgHom.comp (MvPolynomial.aeval (shearPoly c))
  have hΦ0 : Φ (MvPolynomial.X 0) = Polynomial.X := by
    simp [Φ, shearPoly, MvPolynomial.finSuccEquiv_X_zero]
  have hΦs (j : Fin n) : Φ (MvPolynomial.X j.succ) =
      Polynomial.C (MvPolynomial.X j) + Polynomial.C (MvPolynomial.C (c j)) * Polynomial.X := by
    simp [Φ, shearPoly, MvPolynomial.finSuccEquiv_apply]
  have hpow (j : Fin n) (k : ℕ) : ((Φ (MvPolynomial.X j.succ)) ^ k).natDegree ≤ k ∧
      ((Φ (MvPolynomial.X j.succ)) ^ k).coeff k = MvPolynomial.C (c j ^ k) := by
    have hdeg : (Φ (MvPolynomial.X j.succ)).natDegree ≤ 1 := by
      rw [hΦs j]; exact (Polynomial.natDegree_add_le _ _).trans (max_le (by simp)
        ((Polynomial.natDegree_C_mul_le _ _).trans Polynomial.natDegree_X_le))
    have hc1 : (Φ (MvPolynomial.X j.succ)).coeff 1 = MvPolynomial.C (c j) := by
      simp [hΦs j, Polynomial.coeff_C_of_ne_zero (by omega : (1 : ℕ) ≠ 0)]
    induction k with
    | zero => simp
    | succ _ ih => rw [pow_succ]; exact ⟨Polynomial.natDegree_mul_le.trans (add_le_add ih.1 hdeg),
        by rw [coeff_mul_of_natDegree_le ih.1 hdeg, ih.2, hc1, ← map_mul, pow_succ]⟩
  have hmono (s : Fin (n + 1) →₀ ℕ) (r : ℂ) :
      (Φ (MvPolynomial.monomial s r)).natDegree ≤ s.degree ∧
        (Φ (MvPolynomial.monomial s r)).coeff s.degree =
          MvPolynomial.C (r * ∏ j : Fin n, c j ^ s j.succ) := by
    have hprod_eq : Φ (MvPolynomial.monomial s r) = Polynomial.C (MvPolynomial.C r) *
        Polynomial.X ^ s 0 * ∏ j : Fin n, (Φ (MvPolynomial.X j.succ)) ^ s j.succ := by
      rw [MvPolynomial.monomial_eq, map_mul, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
        map_prod, Fin.prod_univ_succ]; simp_rw [map_pow, hΦ0,
        show Φ (MvPolynomial.C r) = Polynomial.C (MvPolynomial.C r) by simp [Φ]]; ring
    obtain ⟨hPd, hPc⟩ := natDegree_prod_le_and_coeff_sum Finset.univ
      (fun j : Fin n ↦ (Φ (MvPolynomial.X j.succ)) ^ s j.succ) (fun j ↦ s j.succ)
      fun j _ ↦ (hpow j _).1
    have h0d : (Polynomial.C (MvPolynomial.C (σ := Fin n) r) * Polynomial.X ^ s 0).natDegree ≤
        s 0 := (Polynomial.natDegree_C_mul_le _ _).trans (Polynomial.natDegree_X_pow_le _)
    have hsdeg : s.degree = s 0 + ∑ j : Fin n, s j.succ := by
      simp [Finsupp.degree_eq_weight_one, Finsupp.weight_apply, Finsupp.sum_fintype,
        Fin.sum_univ_succ]
    rw [hprod_eq, hsdeg]; refine ⟨Polynomial.natDegree_mul_le.trans (add_le_add h0d hPd), ?_⟩
    rw [coeff_mul_of_natDegree_le h0d hPd, Polynomial.coeff_C_mul_X_pow,
      ite_eq_left_iff.mpr fun h ↦ False.elim (h rfl), hPc]
    simp_rw [(hpow _ _).2]; rw [← map_prod, ← map_mul]
  let d := Q.totalDegree
  have hQ_deg : (Φ Q).natDegree ≤ d := by
    conv_lhs => rw [Q.as_sum, map_sum]
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun s hs ↦ (hmono s _).1.trans ?_
    simpa [d, Finsupp.degree_eq_weight_one, Finsupp.weight_apply] using
      MvPolynomial.le_totalDegree hs
  have hQ_coeff : (Φ Q).coeff d = MvPolynomial.C a₀ := by
    conv_lhs => rw [Q.as_sum, map_sum, Polynomial.finsetSum_coeff]
    have ha₀ : a₀ = ∑ s ∈ Q.support with s.degree = d, Q.coeff s * ∏ j, c j ^ s j.succ := by
      dsimp [a₀]; rw [MvPolynomial.homogeneousComponent_apply, map_sum]
      exact Finset.sum_congr rfl fun s _ ↦ by
        simp [MvPolynomial.eval_monomial, Finsupp.prod_fintype, Fin.prod_univ_succ]
    rw [ha₀, map_sum, Finset.sum_filter]; refine Finset.sum_congr rfl fun s hs ↦ ?_
    split_ifs with hdeg
    · rw [← hdeg, (hmono s (Q.coeff s)).2]
    · exact Polynomial.coeff_eq_zero_of_natDegree_lt ((hmono s _).1.trans_lt (lt_of_le_of_ne
        (by simpa [d, Finsupp.degree_eq_weight_one, Finsupp.weight_apply] using
          MvPolynomial.le_totalDegree hs) hdeg))
  have hQs_eq : MvPolynomial.finSuccEquiv ℂ n
      (MvPolynomial.C a₀⁻¹ * MvPolynomial.aeval (shearPoly c) Q) =
      Polynomial.C (MvPolynomial.C a₀⁻¹) * Φ Q := by
    rw [map_mul]; simp [Φ, MvPolynomial.finSuccEquiv_apply]
  have hQs_c : (MvPolynomial.finSuccEquiv ℂ n
      (MvPolynomial.C a₀⁻¹ * MvPolynomial.aeval (shearPoly c) Q)).coeff d = 1 := by
    rw [hQs_eq, Polynomial.coeff_C_mul, hQ_coeff, ← map_mul, inv_mul_cancel₀ hc, map_one]
  rw [Polynomial.Monic, Polynomial.leadingCoeff, le_antisymm (hQs_eq ▸
    (Polynomial.natDegree_C_mul_le _ _).trans hQ_deg)
    (Polynomial.le_natDegree_of_ne_zero (by rw [hQs_c]; exact one_ne_zero)), hQs_c]

private lemma exists_monic_dvd_coprime_bezout {R : Type*} [CommRing R] [IsDomain R]
    [IsIntegrallyClosed R] {P Q : R[X]} (hQ : Q.Monic) :
    ∃ G P₁ Q₁ U V : R[X], ∃ R₀ : R, G.Monic ∧ Q₁.Monic ∧ R₀ ≠ 0 ∧
      P = G * P₁ ∧ Q = G * Q₁ ∧ U * P₁ + V * Q₁ = Polynomial.C R₀ := by
  classical
  let K := FractionRing R; let ι := algebraMap R K
  have hι : Function.Injective ι := IsFractionRing.injective R K
  let P_K := P.map ι; let Q_K := Q.map ι; have hQ_K : Q_K.Monic := hQ.map ι
  let g := EuclideanDomain.gcd P_K Q_K
  have hlc0 : g.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr
    fun h ↦ hQ_K.ne_zero (zero_dvd_iff.mp (h ▸ EuclideanDomain.gcd_dvd_right P_K Q_K))
  let g₀ := Polynomial.C g.leadingCoeff⁻¹ * g
  have hg₀_monic : g₀.Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
      inv_mul_cancel₀ hlc0]
  have hg₀_dvd : g₀ ∣ g := ⟨Polynomial.C g.leadingCoeff, by
    dsimp [g₀]; rw [mul_right_comm, ← Polynomial.C_mul, inv_mul_cancel₀ hlc0,
      Polynomial.C_1, one_mul]⟩
  obtain ⟨p_K, hp_K⟩ := hg₀_dvd.trans (EuclideanDomain.gcd_dvd_left P_K Q_K)
  obtain ⟨q_K, hq_K⟩ := hg₀_dvd.trans (EuclideanDomain.gcd_dvd_right P_K Q_K)
  have hq_K_monic : q_K.Monic := Polynomial.Monic.of_mul_monic_left hg₀_monic (hq_K ▸ hQ_K)
  have monic_of_map {A : R[X]} {B : K[X]} (hB : B.Monic) (hAB : A.map ι = B) : A.Monic := by
    rw [Polynomial.Monic, ← hι.eq_iff, ← Polynomial.leadingCoeff_map_of_injective hι, hAB,
      hB.leadingCoeff, map_one]
  obtain ⟨G, hG⟩ := IsIntegrallyClosed.eq_map_mul_C_of_dvd K hQ ⟨q_K, hq_K⟩
  rw [hg₀_monic.leadingCoeff, Polynomial.C_1, mul_one] at hG
  have hG_monic : G.Monic := monic_of_map hg₀_monic hG
  obtain ⟨Q₁, hQ₁⟩ := IsIntegrallyClosed.eq_map_mul_C_of_dvd K hQ ⟨g₀, hq_K.trans (mul_comm _ _)⟩
  rw [hq_K_monic.leadingCoeff, Polynomial.C_1, mul_one] at hQ₁
  have hQ₁_monic : Q₁.Monic := monic_of_map hq_K_monic hQ₁
  have hQ_eq : Q = G * Q₁ :=
    Polynomial.map_injective ι hι (by rw [Polynomial.map_mul, hG, hQ₁, ← hq_K])
  have hP_mod : P %ₘ G = 0 := Polynomial.map_injective ι hι (by
    rw [Polynomial.map_modByMonic ι hG_monic, hG, Polynomial.map_zero,
      (Polynomial.modByMonic_eq_zero_iff_dvd hg₀_monic).mpr ⟨p_K, hp_K⟩])
  let P₁ := P /ₘ G
  have hP_eq : P = G * P₁ := by
    have hdiv := Polynomial.modByMonic_add_div P G; rw [hP_mod, zero_add] at hdiv; exact hdiv.symm
  have hp_K_eq : P₁.map ι = p_K := mul_left_cancel₀ hg₀_monic.ne_zero
    (by rw [← hG, ← Polynomial.map_mul, ← hP_eq, hG, ← hp_K])
  let u_K := EuclideanDomain.gcdA P_K Q_K * Polynomial.C g.leadingCoeff⁻¹
  let v_K := EuclideanDomain.gcdB P_K Q_K * Polynomial.C g.leadingCoeff⁻¹
  have hbez1 : u_K * p_K + v_K * q_K = 1 := mul_left_cancel₀ hg₀_monic.ne_zero (by
    calc g₀ * (u_K * p_K + v_K * q_K) = (g₀ * p_K) * u_K + (g₀ * q_K) * v_K := by ring
      _ = P_K * u_K + Q_K * v_K := by rw [← hp_K, ← hq_K]
      _ = g₀ * 1 := by
        dsimp [g, g₀, u_K, v_K]; rw [mul_one, EuclideanDomain.gcd_eq_gcd_ab P_K Q_K]; ring)
  obtain ⟨b₁, hb₁, hU⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors R) u_K
  obtain ⟨b₂, hb₂, hV⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors R) v_K
  refine ⟨G, P₁, Q₁,
    Polynomial.C (b₂ : R) * IsLocalization.integerNormalization (nonZeroDivisors R) u_K,
    Polynomial.C (b₁ : R) * IsLocalization.integerNormalization (nonZeroDivisors R) v_K,
    (b₁ : R) * (b₂ : R), hG_monic, hQ₁_monic,
    mul_ne_zero (nonZeroDivisors.ne_zero hb₁) (nonZeroDivisors.ne_zero hb₂), hP_eq, hQ_eq, ?_⟩
  apply Polynomial.map_injective ι hι
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C]
  rw [hU, hV, hp_K_eq, hQ₁]; simp only [Algebra.smul_def, Polynomial.algebraMap_apply]
  have hscaled : Polynomial.C (ι (b₁ : R) * ι (b₂ : R)) * (u_K * p_K + v_K * q_K) =
      Polynomial.C (ι (b₁ : R) * ι (b₂ : R)) := by rw [hbez1, mul_one]
  change Polynomial.C (ι b₂) * (Polynomial.C (ι b₁) * u_K) * p_K +
    Polynomial.C (ι b₁) * (Polynomial.C (ι b₂) * v_K) * q_K = Polynomial.C (ι (b₁ * b₂))
  rw [map_mul, ← hscaled, Polynomial.C_mul]; ring

private def CoeffNormLe {σ : Type*} (p : MvPolynomial σ ℂ) (q : MvPolynomial σ ℝ) : Prop :=
  ∀ β : σ →₀ ℕ, ‖p.coeff β‖ ≤ q.coeff β

private lemma coeffNormLe_add {σ : Type*} {p₁ p₂ : MvPolynomial σ ℂ} {q₁ q₂ : MvPolynomial σ ℝ}
    (h₁ : CoeffNormLe p₁ q₁) (h₂ : CoeffNormLe p₂ q₂) : CoeffNormLe (p₁ + p₂) (q₁ + q₂) :=
  fun β ↦ (norm_add_le _ _).trans (add_le_add (h₁ β) (h₂ β))

private lemma coeffNormLe_mul {σ : Type*} {p₁ p₂ : MvPolynomial σ ℂ} {q₁ q₂ : MvPolynomial σ ℝ}
    (h₁ : CoeffNormLe p₁ q₁) (h₂ : CoeffNormLe p₂ q₂) : CoeffNormLe (p₁ * p₂) (q₁ * q₂) :=
  fun β ↦ by
    classical
    rw [MvPolynomial.coeff_mul, MvPolynomial.coeff_mul]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun uv _ ↦ by
      rw [norm_mul]
      exact mul_le_mul (h₁ uv.1) (h₂ uv.2) (norm_nonneg _) ((norm_nonneg _).trans (h₁ uv.1)))

private lemma coeffNormLe_pow {σ : Type*} {p : MvPolynomial σ ℂ} {q : MvPolynomial σ ℝ}
    (h : CoeffNormLe p q) (h1 : CoeffNormLe (1 : MvPolynomial σ ℂ) 1) (k : ℕ) :
    CoeffNormLe (p ^ k) (q ^ k) := by
  induction k with
  | zero => simpa using h1
  | succ _ ih => rw [pow_succ, pow_succ]; exact coeffNormLe_mul ih h

private lemma coeffNormLe_eval_sum_le {σ : Type*} [Fintype σ] {p : MvPolynomial σ ℂ}
    {q : MvPolynomial σ ℝ} (h : CoeffNormLe p q) (z : σ → ℂ) :
    (∑' β : σ →₀ ℕ, ‖p.coeff β * ∏ k, z k ^ β k‖) ≤ q.eval (fun k ↦ ‖z k‖) := by
  have hsub : p.support ⊆ q.support := fun β hβ ↦ MvPolynomial.mem_support_iff.mpr
    fun hq0 ↦ MvPolynomial.mem_support_iff.mp hβ (norm_le_zero_iff.mp (hq0 ▸ h β))
  rw [tsum_eq_sum (s := q.support) fun β hβ ↦ by
    simp [MvPolynomial.notMem_support_iff.mp (fun hp ↦ hβ (hsub hp))], MvPolynomial.eval_eq']
  exact Finset.sum_le_sum fun β _ ↦ by
    rw [norm_mul, norm_prod]; simp_rw [norm_pow]
    exact mul_le_mul_of_nonneg_right (h β) (Finset.prod_nonneg fun _ _ ↦ by positivity)

private lemma summable_subst_shear {n : ℕ} {f : MvPowerSeries (Fin (n + 1)) ℂ}
    {R : Fin (n + 1) → ℝ} (hR : ∀ j, 0 < R j)
    (hconv : ∀ z ∈ Set.univ.pi (fun j ↦ Metric.ball (0 : ℂ) (R j)),
      Summable fun α : Fin (n + 1) →₀ ℕ ↦ ‖(∏ j, z j ^ α j) * coeff α f‖)
    (c : Fin n → ℂ) :
    ∃ r₀ > 0, ∀ z : Fin (n + 1) → ℂ, (∀ k, ‖z k‖ < r₀) →
      Summable fun β : Fin (n + 1) →₀ ℕ ↦ ‖(∏ k, z k ^ β k) * coeff β (f.subst (shearPS c))‖ := by
  classical
  let r_min := Finset.univ.inf' Finset.univ_nonempty R
  have hr_min : 0 < r_min := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun k _ ↦ hR k
  let C_sum : ℝ := 1 + ∑ j : Fin n, ‖c j‖
  have hC_sum : 1 ≤ C_sum := le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
  let r₀ : ℝ := (r_min / 2) / C_sum
  have hr₀ : 0 < r₀ := div_pos (half_pos hr_min) (lt_of_lt_of_le zero_lt_one hC_sum)
  let b_abs : Fin (n + 1) → MvPolynomial (Fin (n + 1)) ℝ := Fin.cons (MvPolynomial.X 0)
    (fun j ↦ MvPolynomial.X j.succ + MvPolynomial.C ‖c j‖ * MvPolynomial.X 0)
  have h1_le : CoeffNormLe (1 : MvPolynomial (Fin (n + 1)) ℂ) 1 := fun β ↦ by
    simp [MvPolynomial.coeff_one]; split_ifs <;> norm_num
  have hX (k : Fin (n + 1)) :
      CoeffNormLe (MvPolynomial.X k : MvPolynomial (Fin (n + 1)) ℂ) (MvPolynomial.X k) :=
    fun β ↦ by simp [MvPolynomial.coeff_X]; split_ifs <;> norm_num
  have ha_le : ∀ k : Fin (n + 1), CoeffNormLe (shearPoly c k) (b_abs k) := Fin.cases (hX 0)
    (fun j ↦ coeffNormLe_add (hX j.succ) (coeffNormLe_mul
      (fun β ↦ by simp [MvPolynomial.coeff_C]; split_ifs <;> norm_num) (hX 0)))
  let z_bound : Fin (n + 1) → ℂ := Fin.cons (r₀ : ℂ) (fun j ↦ (((1 + ‖c j‖) * r₀ : ℝ) : ℂ))
  have hz_bound : z_bound ∈ Set.univ.pi (fun j ↦ Metric.ball (0 : ℂ) (R j)) := by
    rw [Set.mem_univ_pi, Fin.forall_fin_succ]; refine ⟨?_, fun j ↦ ?_⟩
    · simp only [z_bound, Fin.cons_zero, mem_ball_zero_iff, Complex.norm_real,
        Real.norm_of_nonneg hr₀.le]
      exact (div_le_self (half_pos hr_min).le hC_sum).trans_lt
        ((half_lt_self hr_min).trans_le (Finset.inf'_le R (Finset.mem_univ 0)))
    · dsimp [z_bound]; rw [Fin.cons_succ, mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (mul_nonneg (by positivity) hr₀.le)]
      have h1c : 1 + ‖c j‖ ≤ C_sum := by
        dsimp [C_sum]; gcongr
        exact Finset.single_le_sum (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ j)
      exact ((mul_le_mul_of_nonneg_right h1c hr₀.le).trans_eq
        (mul_div_cancel₀ _ (by linarith))).trans_lt
        ((half_lt_self hr_min).trans_le (Finset.inf'_le R (Finset.mem_univ j.succ)))
  refine ⟨r₀, hr₀, fun z hz ↦ ?_⟩
  let p_α (α : Fin (n + 1) →₀ ℕ) := α.prod fun k e ↦ shearPoly c k ^ e
  let q_α (α : Fin (n + 1) →₀ ℕ) := α.prod fun k e ↦ b_abs k ^ e
  have hpq_le (α : Fin (n + 1) →₀ ℕ) : CoeffNormLe (p_α α) (q_α α) := by
    dsimp [p_α, q_α, Finsupp.prod]; induction α.support using Finset.induction_on with
    | empty => simpa using h1_le
    | @insert k s hks ih =>
      rw [Finset.prod_insert hks, Finset.prod_insert hks]
      exact coeffNormLe_mul (coeffNormLe_pow (ha_le k) h1_le (α k)) ih
  let F : (Fin (n + 1) →₀ ℕ) × (Fin (n + 1) →₀ ℕ) → ℂ :=
    fun p ↦ coeff p.1 f * ((p_α p.1).coeff p.2 * ∏ k, z k ^ p.2 k)
  have hrow_sum (α : Fin (n + 1) →₀ ℕ) : Summable (fun β ↦ ‖F (α, β)‖) ∧
      (∑' β : Fin (n + 1) →₀ ℕ, ‖F (α, β)‖) ≤ ‖(∏ k, z_bound k ^ α k) * coeff α f‖ := by
    refine ⟨summable_of_hasFiniteSupport ((p_α α).support.finite_toSet.subset fun β hβ ↦ by
      rw [Finset.mem_coe, MvPolynomial.mem_support_iff]; exact fun h0 ↦ hβ (by simp [F, h0])), ?_⟩
    have hb_nn (k : Fin (n + 1)) : 0 ≤ (b_abs k).eval (fun i ↦ ‖z i‖) := by
      refine Fin.cases ?_ (fun j ↦ ?_) k
      · simp only [b_abs, Fin.cons_zero, MvPolynomial.eval_X, norm_nonneg]
      · simp only [b_abs, Fin.cons_succ, map_add, map_mul, MvPolynomial.eval_X, MvPolynomial.eval_C]
        positivity
    have hq_ev : (q_α α).eval (fun k ↦ ‖z k‖) ≤ ∏ k : Fin (n + 1), ‖z_bound k‖ ^ α k := by
      rw [show q_α α = ∏ k : Fin (n + 1), b_abs k ^ α k from
        Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), map_prod]
      refine Finset.prod_le_prod₀ (fun k _ ↦ by rw [map_pow]; exact pow_nonneg (hb_nn k) _)
        fun k _ ↦ ?_
      rw [map_pow]; refine pow_le_pow_left₀ (hb_nn k) ?_ (α k)
      refine Fin.cases (by dsimp [b_abs, z_bound]; simp [abs_of_pos hr₀, (hz 0).le])
        (fun j ↦ ?_) k
      simp only [b_abs, Fin.cons_succ, map_add, map_mul, MvPolynomial.eval_X, MvPolynomial.eval_C,
        z_bound, Complex.norm_real, Real.norm_of_nonneg (by positivity : 0 ≤ (1 + ‖c j‖) * r₀)]
      linarith [(hz j.succ).le, mul_le_mul_of_nonneg_left (hz 0).le (norm_nonneg (c j))]
    rw [show (∑' β, ‖F (α, β)‖) = ‖coeff α f‖ * ∑' β, ‖(p_α α).coeff β * ∏ k, z k ^ β k‖ by
        simp_rw [F, norm_mul, tsum_mul_left],
      show ‖(∏ k, z_bound k ^ α k) * coeff α f‖ = ‖coeff α f‖ * ∏ k, ‖z_bound k‖ ^ α k by
        rw [norm_mul, norm_prod, mul_comm]; simp [norm_pow]]
    exact mul_le_mul_of_nonneg_left ((coeffNormLe_eval_sum_le (hpq_le α) z).trans hq_ev)
      (norm_nonneg _)
  obtain ⟨hcol_norm, hsum_col⟩ := (summable_prod_of_nonneg (fun _ ↦ norm_nonneg _)).mp
    ((Equiv.prodComm _ _).summable_iff.mpr ((summable_prod_of_nonneg (fun _ ↦ norm_nonneg _)).mpr
      ⟨fun α ↦ (hrow_sum α).1, Summable.of_nonneg_of_le
        (fun _ ↦ tsum_nonneg fun _ ↦ norm_nonneg _) (fun α ↦ (hrow_sum α).2)
        (hconv z_bound hz_bound)⟩))
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun β ↦ ?_) hsum_col
  rw [show (∏ k, z k ^ β k) * coeff β (f.subst (shearPS c)) = ∑' α, F (α, β) by
    rw [coeff_subst (hasSubst_shearPS c) f β, ← tsum_eq_finsum
      (L := SummationFilter.unconditional _) (coeff_subst_finite (hasSubst_shearPS c) f β),
      ← tsum_mul_left]
    refine tsum_congr fun α ↦ ?_
    have hprod_coe : (α.prod fun k e ↦ shearPS c k ^ e) =
        ((p_α α : MvPolynomial (Fin (n + 1)) ℂ) : MvPowerSeries (Fin (n + 1)) ℂ) := by
      dsimp [p_α]; rw [← MvPolynomial.coeToMvPowerSeries.ringHom_apply, map_finsuppProd]
      exact Finsupp.prod_congr fun k _ ↦ by
        rw [map_pow, MvPolynomial.coeToMvPowerSeries.ringHom_apply,
          ← congrFun (shearPS_eq_coe c) k]
    rw [hprod_coe, MvPolynomial.coeff_coe]; dsimp [F]; ring]
  exact norm_tsum_le_tsum_norm (hcol_norm β)

/-- **Denominator-clearing lemma for holomorphic rational quotients**: if a multivariate power
series `f : MvPowerSeries (Fin n) ℂ` converges absolutely on a nonempty open polydisc centered
at `0` and satisfies `Q * f = P` for polynomials `P, Q : MvPolynomial (Fin n) ℂ` with `Q ≠ 0`,
then `f.IsRational` (i.e., there exists a polynomial relation with `constantCoeff ≠ 0`). -/
theorem exists_constantCoeff_ne_zero_of_mul_eq_analytic {n : ℕ}
    {f : MvPowerSeries (Fin n) ℂ} {R : Fin n → ℝ} (hR : ∀ j, 0 < R j)
    (hconv : ∀ z ∈ Set.univ.pi (fun j ↦ Metric.ball (0 : ℂ) (R j)),
      Summable fun α : Fin n →₀ ℕ ↦ ‖(∏ j, z j ^ α j) * coeff α f‖)
    {P Q : MvPolynomial (Fin n) ℂ} (hQ : Q ≠ 0)
    (hmul : (Q : MvPowerSeries (Fin n) ℂ) * f = (P : MvPowerSeries (Fin n) ℂ)) :
    f.IsRational := by
  cases n with
  | zero =>
    refine isRational_iff_exists_constantCoeff_ne_zero.mpr ⟨P, Q, fun h0 ↦ hQ ?_, hmul⟩
    rw [MvPolynomial.eq_C_of_isEmpty Q]
    simp [show Q.coeff 0 = 0 by simpa [MvPolynomial.constantCoeff_eq] using h0]
  | succ n =>
    obtain ⟨c, hc⟩ := exists_homogeneous_top_eval_cons_one_ne_zero hQ
    let a₀ : ℂ := (Q.homogeneousComponent Q.totalDegree).eval (Fin.cons 1 c)
    let Q_s := MvPolynomial.C a₀⁻¹ * MvPolynomial.aeval (shearPoly c) Q
    let P_s := MvPolynomial.C a₀⁻¹ * MvPolynomial.aeval (shearPoly c) P
    let f_s := f.subst (shearPS c)
    have hmul_s : (Q_s : MvPowerSeries (Fin (n + 1)) ℂ) * f_s =
        (P_s : MvPowerSeries (Fin (n + 1)) ℂ) := by
      have h1 := congrArg (substAlgHom (hasSubst_shearPS c)) hmul
      simp only [map_mul, substAlgHom_apply, subst_shearPS_coe] at h1
      simpa only [Q_s, P_s, MvPolynomial.coe_mul, MvPolynomial.coe_C, mul_assoc] using
        congrArg (C a₀⁻¹ * ·) h1
    obtain ⟨G, P₁, Q₁, U, V, R₀, hG_monic, hQ₁_monic, hR₀, hP_eq, hQ_eq, hbez⟩ :=
      exists_monic_dvd_coprime_bezout (shear_monic hc) (P := MvPolynomial.finSuccEquiv ℂ n P_s)
    let e := (MvPolynomial.finSuccEquiv ℂ n).symm
    let G_mv := e G; let P₁_mv := e P₁; let Q₁_mv := e Q₁; let U_mv := e U; let V_mv := e V
    have hmul₁ : (Q₁_mv : MvPowerSeries (Fin (n + 1)) ℂ) * f_s =
        (P₁_mv : MvPowerSeries (Fin (n + 1)) ℂ) := by
      have hG_ne : (G_mv : MvPowerSeries (Fin (n + 1)) ℂ) ≠ 0 := fun h0 ↦
        hG_monic.ne_zero (e.map_eq_zero_iff.mp (MvPolynomial.coe_eq_zero_iff.mp h0))
      have hQs : Q_s = G_mv * Q₁_mv := by
        rw [← (MvPolynomial.finSuccEquiv ℂ n).symm_apply_apply Q_s, hQ_eq, map_mul]
      have hPs : P_s = G_mv * P₁_mv := by
        rw [← (MvPolynomial.finSuccEquiv ℂ n).symm_apply_apply P_s, hP_eq, map_mul]
      exact sub_eq_zero.mp ((mul_eq_zero.mp (by rw [mul_sub, ← mul_assoc, ← MvPolynomial.coe_mul,
        ← hQs, ← MvPolynomial.coe_mul, ← hPs, hmul_s, sub_self])).resolve_left hG_ne)
    obtain ⟨r₀, hr₀, hsum_fs⟩ := summable_subst_shear hR hconv c
    have hQ₁_const : MvPolynomial.constantCoeff Q₁_mv ≠ 0 := by
      intro hconst0
      have hD_pos : 1 ≤ Q₁.natDegree := by
        by_contra hlt; have h1 : Q₁_mv = 1 := by
          simp [Q₁_mv, e, Polynomial.eq_one_of_monic_natDegree_zero hQ₁_monic (by omega)]
        simp [h1] at hconst0
      have hq₀_at_zero : (Q₁.coeff 0).eval (0 : Fin n → ℂ) = 0 := by
        have hcc := MvPolynomial.finSuccEquiv_coeff_coeff (0 : Fin n →₀ ℕ) Q₁_mv 0
        rw [(MvPolynomial.finSuccEquiv ℂ n).apply_symm_apply Q₁] at hcc
        rw [MvPolynomial.eval_zero, MvPolynomial.constantCoeff_eq, hcc]
        simpa [MvPolynomial.constantCoeff_eq] using hconst0
      obtain ⟨δ₁, hδ₁, hball_sub⟩ := Metric.mem_nhds_iff.mp
        ((isOpen_lt (MvPolynomial.continuous_eval (Q₁.coeff 0)).norm continuous_const).mem_nhds
          (by change ‖(Q₁.coeff 0).eval 0‖ < r₀ ^ Q₁.natDegree
              rw [hq₀_at_zero, norm_zero]; exact pow_pos hr₀ Q₁.natDegree))
      obtain ⟨z', hz', hR₀z'⟩ : ∃ z' ∈ Set.univ.pi
          (fun _ : Fin n ↦ Metric.ball (0 : ℂ) (min δ₁ r₀)), R₀.eval z' ≠ 0 := by
        by_contra hvan; push Not at hvan
        exact hR₀ (MvPolynomial.eq_zero_of_uncountable_pi_eval_eq_zero
          (fun _ ↦ not_countable_ball_complex (lt_min hδ₁ hr₀)) hvan)
      let q_z' : ℂ[X] := Q₁.map (MvPolynomial.eval z')
      have hqz'_monic : q_z'.Monic := hQ₁_monic.map _
      have hprod_lt : ‖q_z'.roots.prod‖ < r₀ ^ Q₁.natDegree := by
        have hqz'_c0 := (IsAlgClosed.splits q_z').coeff_zero_eq_prod_roots_of_monic hqz'_monic
        rw [show ‖q_z'.roots.prod‖ = ‖q_z'.coeff 0‖ by rw [hqz'_c0, norm_mul, norm_pow,
            norm_neg, norm_one, one_pow, one_mul], Polynomial.coeff_map]
        exact hball_sub (Metric.mem_ball.mpr ((dist_pi_lt_iff hδ₁).mpr fun j ↦ by
          simpa [dist_zero_right] using
            (mem_ball_zero_iff.mp (Set.mem_univ_pi.mp hz' j)).trans_le (min_le_left _ _)))
      have hprod_ge : ∀ m : Multiset ℂ, (∀ α ∈ m, r₀ ≤ ‖α‖) → r₀ ^ m.card ≤ ‖m.prod‖ := by
        intro m; induction m using Multiset.induction_on with
        | empty => simp
        | @cons a m ih =>
          intro hm; rw [Multiset.card_cons, pow_succ', Multiset.prod_cons, norm_mul]
          exact mul_le_mul (hm a (Multiset.mem_cons_self a m))
            (ih fun x hx ↦ hm x (Multiset.mem_cons_of_mem hx)) (by positivity) (by positivity)
      obtain ⟨α₀, hα₀_mem, hα₀_lt⟩ : ∃ α₀ ∈ q_z'.roots, ‖α₀‖ < r₀ := by
        by_contra hno; push Not at hno; have := hprod_ge q_z'.roots hno
        rw [IsAlgClosed.card_roots_eq_natDegree.trans (hQ₁_monic.natDegree_map _)] at this
        linarith
      let z₀ : Fin (n + 1) → ℂ := Fin.cons α₀ z'
      have hsum_z₀ : Summable fun β : Fin (n + 1) →₀ ℕ ↦ coeff β f_s * ∏ k, z₀ k ^ β k :=
        (hsum_fs z₀ (Fin.cases hα₀_lt fun j ↦ (mem_ball_zero_iff.mp
          (Set.mem_univ_pi.mp hz' j)).trans_le (min_le_right _ _))).of_norm.congr
          fun _ ↦ mul_comm _ _
      have heval_Q₁ : MvPolynomial.eval z₀ Q₁_mv = 0 := by
        rw [MvPolynomial.eval_eq_eval_mv_eval']
        simpa [Q₁_mv, e, q_z'] using (Polynomial.mem_roots hqz'_monic.ne_zero).mp hα₀_mem
      have heval_P₁ : MvPolynomial.eval z₀ P₁_mv = 0 := by
        have hrel := eval_mul_tsum_eq_eval_of_mul_eq hmul₁ hsum_z₀
        rwa [heval_Q₁, zero_mul, eq_comm] at hrel
      have heval_bez := congrArg (MvPolynomial.eval z₀) (by
        simpa [U_mv, P₁_mv, V_mv, Q₁_mv, e] using congrArg e hbez :
          U_mv * P₁_mv + V_mv * Q₁_mv = e (Polynomial.C R₀))
      simp only [map_add, map_mul] at heval_bez
      rw [MvPolynomial.eval_eq_eval_mv_eval' z' α₀ (e (Polynomial.C R₀)),
        (MvPolynomial.finSuccEquiv ℂ n).apply_symm_apply] at heval_bez
      simp [heval_P₁, heval_Q₁] at heval_bez; exact hR₀z' heval_bez.symm
    let P₂ := MvPolynomial.aeval (shearPoly (-c)) P₁_mv
    let Q₂ := MvPolynomial.aeval (shearPoly (-c)) Q₁_mv
    have hf_unshear : f_s.subst (shearPS (-c)) = f := by
      dsimp [f_s]; rw [subst_comp_subst_apply (hasSubst_shearPS c) (hasSubst_shearPS (-c)) f,
        shearPS_comp_neg c, subst_self]; rfl
    have hmul₂ : (Q₂ : MvPowerSeries (Fin (n + 1)) ℂ) * f =
        (P₂ : MvPowerSeries (Fin (n + 1)) ℂ) := by
      simpa only [map_mul, substAlgHom_apply, subst_shearPS_coe, hf_unshear]
        using congrArg (substAlgHom (hasSubst_shearPS (-c))) hmul₁
    have hconst_coe (p : MvPolynomial (Fin (n + 1)) ℂ) :
        MvPowerSeries.constantCoeff (p : MvPowerSeries (Fin (n + 1)) ℂ) =
          MvPolynomial.constantCoeff p := by
      rw [← MvPowerSeries.coeff_zero_eq_constantCoeff, MvPolynomial.coeff_coe,
        MvPolynomial.constantCoeff_eq]
    have hQ₂_const : MvPolynomial.constantCoeff Q₂ ≠ 0 := fun h0 ↦ by
      have h_ab := constantCoeff_subst_eq_zero (hasSubst_shearPS c)
        (Fin.cases (by simp [shearPS]) (fun j ↦ by simp [shearPS]))
        ((congrArg constantCoeff (subst_shearPS_coe (-c) Q₁_mv)).trans ((hconst_coe Q₂).trans h0))
      rw [subst_comp_subst_apply (hasSubst_shearPS (-c)) (hasSubst_shearPS c),
        show (fun s ↦ MvPowerSeries.subst (shearPS c) (shearPS (-c) s)) = X by
          simpa only [neg_neg] using shearPS_comp_neg (-c), subst_self] at h_ab
      exact hQ₁_const ((hconst_coe Q₁_mv).symm.trans h_ab)
    exact isRational_iff_exists_constantCoeff_ne_zero.mpr ⟨P₂, Q₂, hQ₂_const, hmul₂⟩

end DenominatorClearing

end MvPowerSeries
