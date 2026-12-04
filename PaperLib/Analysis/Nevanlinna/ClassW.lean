module

public import PaperLib.Analysis.Nevanlinna.Counting
public import PaperLib.Analysis.Nevanlinna.RationalFunction

import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.Periodic
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Complex.ValueDistribution.Cartan
import Mathlib.Analysis.Complex.ValueDistribution.FirstMainTheorem
import Mathlib.Analysis.Meromorphic.NormalForm

/-!
# Eremenko's Class W and Meromorphic Functions with Finitely Many Pole Laurent Types

This module defines Eremenko's Class `W` (`ValueDistribution.InClassW`) of meromorphic functions
on `ℂ`—consisting of rational functions (`IsRationalFunction`), rational functions of an
exponential `R(e^{az})` (`IsExponentialRational`), and doubly periodic (elliptic) meromorphic
functions (`IsElliptic`)—and proves Eremenko's 1982 characterization theorem under standard Lean
axioms:

Every meromorphic function `f : ℂ → ℂ` whose pole proximity satisfies `m(r, f) = S(r, f)`
(`IsSmallError f (proximity f ⊤)`) and whose poles have only finitely many distinct principal-part
germs (`HasFinitePoleLaurentTypes f`) belongs to Class `W`.

## Main declarations

* `ValueDistribution.IsElliptic`, `ValueDistribution.IsExponentialRational`,
  `ValueDistribution.InClassW`: Class `W` predicates and definitional/closure API
  (`isElliptic_def`, `isExponentialRational_def`, `inClassW_def`, `InClassW.congr_codiscrete`,
  `IsRationalFunction.inClassW`, `IsExponentialRational.inClassW`, `IsElliptic.inClassW`,
  `meromorphic_of_inClassW`, `isRationalFunction_const`, `isExponentialRational_exp`).
* `ValueDistribution.poleLaurentGerm`, `ValueDistribution.HasFinitePoleLaurentTypes`,
  `ValueDistribution.hasFinitePoleLaurentTypes_def`,
  `ValueDistribution.HasFinitePoleLaurentTypes.of_finite_poles`.
* `ValueDistribution.isRationalFunction_of_characteristic_isBigO_log`: every meromorphic function
  with `characteristic f ⊤ =O[atTop] Real.log` is rational.
* `ValueDistribution.inClassW_of_proximity_isSmallError_of_hasFinitePoleLaurentTypes`:
  Eremenko's (1982) Class-`W` theorem under standard Lean axioms.

## Literature

* A. È. Eremenko, *Meromorphic solutions of algebraic differential equations*, Uspekhi Mat. Nauk
  37 (1982), no. 4 (226), 53–82 (Russian Math. Surveys 37 (1982), no. 4, 61–95).
-/

public section

open Asymptotics Filter Function MeasureTheory MeromorphicOn Metric Polynomial Real Set
  Topology

namespace ValueDistribution

/-! ### Section 1: Private Analytic, Codiscrete, and Polynomiality Utilities -/

private lemma eventuallyEq_codiscrete_comp_add {f g : ℂ → ℂ} (h : f =ᶠ[codiscrete ℂ] g)
    (c : ℂ) : (fun z ↦ f (z + c)) =ᶠ[codiscrete ℂ] (fun z ↦ g (z + c)) := by
  rw [EventuallyEq, Filter.Eventually, mem_codiscrete_iff_forall_mem_nhdsNE] at h ⊢
  intro z
  have hmap : Tendsto (· + c) (𝓝[≠] z) (𝓝[≠] (z + c)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      ((continuous_id.add continuous_const).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      (Filter.Eventually.mono self_mem_nhdsWithin fun w hw hwc ↦ hw (add_right_cancel hwc))
  exact hmap (h (z + c))

private lemma meromorphic_of_eventuallyEq_codiscrete {f g : ℂ → ℂ} (hf : Meromorphic f)
    (h : g =ᶠ[codiscrete ℂ] f) : Meromorphic g := fun z ↦
  (hf z).congr (mem_codiscrete_iff_forall_mem_nhdsNE.mp h.symm z)

private lemma meromorphic_comp_add {f : ℂ → ℂ} (hf : Meromorphic f) (c : ℂ) :
    Meromorphic (fun z ↦ f (z + c)) := fun z ↦ by
  obtain ⟨n, hn⟩ := hf (z + c)
  exact ⟨n, (hn.comp_of_eq (analyticAt_id.add analyticAt_const) rfl).congr
    (Filter.Eventually.of_forall fun w ↦ by simp [add_sub_add_right_eq_sub])⟩

private lemma poleMultiplicity_eq_of_codiscrete {f g : ℂ → ℂ} (hf : Meromorphic f)
    (hg : Meromorphic g) (h : f =ᶠ[codiscrete ℂ] g) (z : ℂ) :
    poleMultiplicity f z = poleMultiplicity g z := by
  rw [poleMultiplicity_def, poleMultiplicity_def, divisor_apply hf.meromorphicOn (mem_univ z),
    divisor_apply hg.meromorphicOn (mem_univ z),
    meromorphicOrderAt_congr (mem_codiscrete_iff_forall_mem_nhdsNE.mp h z)]

private lemma poleMultiplicity_pos_iff {f : ℂ → ℂ} (hf : Meromorphic f) (z : ℂ) :
    0 < poleMultiplicity f z ↔ meromorphicOrderAt f z < 0 := by
  rw [poleMultiplicity_def, divisor_apply hf.meromorphicOn (mem_univ z)]
  cases meromorphicOrderAt f z <;> simp

private lemma neg_poleMultiplicity_le_meromorphicOrderAt {f : ℂ → ℂ} (hf : Meromorphic f)
    (z : ℂ) : (-(poleMultiplicity f z : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt f z := by
  rw [poleMultiplicity_def, divisor_apply hf.meromorphicOn (mem_univ z)]
  cases hord : meromorphicOrderAt f z with
  | top => exact le_top
  | coe n =>
    simp only [WithTop.untop₀_coe]
    cases le_or_gt 0 n with
    | inl hn =>
      rw [Int.toNat_of_nonpos (by omega)]; exact_mod_cast (by omega : -(0 : ℤ) ≤ n)
    | inr hn =>
      rw [Int.toNat_of_nonneg (by omega)]; exact_mod_cast (by omega : -(-n) ≤ n)

private lemma natCast_le_meromorphicOrderAt_pow_of_eq_zero {g : ℂ → ℂ} {z : ℂ}
    (hg : AnalyticAt ℂ g z) (hg0 : g z = 0) :
    ∀ M : ℕ, (M : WithTop ℤ) ≤ meromorphicOrderAt (fun w ↦ g w ^ M) z
  | 0 => by simpa using analyticAt_const.meromorphicOrderAt_nonneg
  | M + 1 => by
    have ih := natCast_le_meromorphicOrderAt_pow_of_eq_zero hg hg0 M
    have h1 : (1 : WithTop ℤ) ≤ meromorphicOrderAt g z := by
      rw [hg.meromorphicOrderAt_eq]
      have hne0 : analyticOrderAt g z ≠ 0 := mt hg.analyticOrderAt_eq_zero.mp (not_not.mpr hg0)
      cases ho : analyticOrderAt g z with
      | top => simp
      | coe m =>
        have hm : 1 ≤ m := Nat.pos_of_ne_zero (by simpa [ho] using hne0)
        simp only [ENat.map_natCast]; exact_mod_cast hm
    have hpow : (fun w ↦ g w ^ (M + 1)) = fun w ↦ g w ^ M * g w := funext fun w ↦ pow_succ _ M
    have hmul := fun_meromorphicOrderAt_mul (f := fun w ↦ g w ^ M) (g := g)
      ((hg.pow M).meromorphicAt) hg.meromorphicAt
    rw [hpow, hmul]; push_cast; exact add_le_add ih h1

private lemma exists_differentiable_eventuallyEq_codiscrete_of_order_nonneg {g : ℂ → ℂ}
    (hg : Meromorphic g) (hord : ∀ z : ℂ, 0 ≤ meromorphicOrderAt g z) :
    ∃ H : ℂ → ℂ, Differentiable ℂ H ∧ g =ᶠ[codiscrete ℂ] H := by
  let H : ℂ → ℂ := toMeromorphicNFOn g univ
  have hnf : MeromorphicNFOn H univ := meromorphicNFOn_toMeromorphicNFOn g univ
  have han : AnalyticOnNhd ℂ H univ := fun z _ ↦
    (hnf trivial).meromorphicOrderAt_nonneg_iff_analyticAt.mp
      (by rw [meromorphicOrderAt_toMeromorphicNFOn hg.meromorphicOn (mem_univ z)]; exact hord z)
  exact ⟨H, fun z ↦ (han z trivial).differentiableAt,
    toMeromorphicNFOn_eqOn_codiscrete hg.meromorphicOn⟩

private lemma poly_eval_ne_zero_codiscrete {p : ℂ[X]} (hp : p ≠ 0) :
    ∀ᶠ z : ℂ in codiscrete ℂ, p.eval z ≠ 0 := by
  have hmer : Meromorphic fun z : ℂ ↦ p.eval z :=
    fun z ↦ (p.differentiable.analyticAt z).meromorphicAt
  refine hmer.meromorphicOn.codiscreteWithin_setOfPred_ne_zero fun z _ htop ↦ ?_
  have h0 : (fun w : ℂ ↦ p.eval w) =ᶠ[codiscrete ℂ] 0 :=
    hmer.exists_meromorphicOrderAt_eq_top_iff_eventually_zero.mp ⟨z, htop⟩
  obtain ⟨w₀, hw₀⟩ : ∃ w : ℂ, p.eval w ≠ 0 := by
    by_contra! hall; exact hp (Polynomial.funext fun w ↦ by simpa using hall w)
  exact hw₀ (tendsto_nhds_unique (p.differentiable.continuous.continuousAt.tendsto.mono_left
    nhdsWithin_le_nhds) (tendsto_const_nhds.congr'
    (EventuallyEq.symm (mem_codiscrete_iff_forall_mem_nhdsNE.mp h0 w₀))))

private lemma poly_eval_exp_ne_zero_codiscrete {p : ℂ[X]} (hp : p ≠ 0) {a : ℂ}
    (ha : a ≠ 0) : ∀ᶠ z : ℂ in codiscrete ℂ, p.eval (Complex.exp (a * z)) ≠ 0 := by
  have hdiff : Differentiable ℂ (fun z : ℂ ↦ p.eval (Complex.exp (a * z))) :=
    p.differentiable.comp (Complex.differentiable_exp.comp (differentiable_id.const_mul a))
  have hmer : Meromorphic (fun z : ℂ ↦ p.eval (Complex.exp (a * z))) :=
    fun z ↦ (hdiff.analyticAt z).meromorphicAt
  refine hmer.meromorphicOn.codiscreteWithin_setOfPred_ne_zero fun z _ htop ↦ ?_
  have h0 : (fun w : ℂ ↦ p.eval (Complex.exp (a * w))) =ᶠ[codiscrete ℂ] 0 :=
    hmer.exists_meromorphicOrderAt_eq_top_iff_eventually_zero.mp ⟨z, htop⟩
  set R : ℝ := 1 + ∑ r ∈ p.roots.toFinset, ‖r‖
  have hR_pos : (0 : ℝ) ≤ R := by positivity
  set w₀ : ℂ := (R : ℂ)
  have hw₀_norm : ‖w₀‖ = R := by simp [w₀, Real.norm_of_nonneg hR_pos]
  have hw₀_ne : w₀ ≠ 0 := norm_pos_iff.mp (by rw [hw₀_norm]; linarith [show (0 : ℝ) ≤
    ∑ r ∈ p.roots.toFinset, ‖r‖ from Finset.sum_nonneg fun r _ ↦ norm_nonneg r])
  have hp_w₀ : p.eval w₀ ≠ 0 := fun hroot ↦ by
    have hle := Finset.single_le_sum (fun r _ ↦ norm_nonneg r)
      (Multiset.mem_toFinset.mpr ((mem_roots hp).mpr hroot))
    rw [hw₀_norm] at hle; linarith
  have hexp_z₀ : Complex.exp (a * (Complex.log w₀ / a)) = w₀ := by
    rw [mul_div_cancel₀ _ ha, Complex.exp_log hw₀_ne]
  exact hp_w₀ (hexp_z₀ ▸ tendsto_nhds_unique
    ((hdiff _).continuousAt.tendsto.mono_left nhdsWithin_le_nhds) (tendsto_const_nhds.congr'
      (EventuallyEq.symm (mem_codiscrete_iff_forall_mem_nhdsNE.mp h0 (Complex.log w₀ / a)))))

private lemma exists_antideriv_polynomial (q : ℂ[X]) :
    ∃ Q : ℂ[X], deriv Q.eval = q.eval := by
  let Q : ℂ[X] :=
    ∑ i ∈ Finset.range (q.natDegree + 1), C (q.coeff i / ((i : ℂ) + 1)) * X ^ (i + 1)
  have hQ_der : Q.derivative = q := by
    conv_rhs => rw [q.as_sum_range_C_mul_X_pow]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hi1 : ((i : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero i
    rw [derivative_C_mul_X_pow, Nat.add_sub_cancel]; push_cast; rw [div_mul_cancel₀ _ hi1]
  exact ⟨Q, funext fun z ↦ Q.deriv.trans (by rw [hQ_der])⟩

private lemma exists_eq_polynomial_eval_of_iteratedDeriv_eq_zero :
    ∀ (k : ℕ) {f : ℂ → ℂ}, Differentiable ℂ f →
      (∀ z : ℂ, iteratedDeriv k f z = 0) → ∃ p : ℂ[X], f = p.eval
  | 0, f, _, h0 => ⟨0, funext fun z ↦ by simpa [iteratedDeriv_zero] using h0 z⟩
  | k + 1, f, hf, hk => by
    have hdf : Differentiable ℂ (deriv f) := fun z ↦ (hf.analyticAt z).deriv.differentiableAt
    obtain ⟨q, hq⟩ := exists_eq_polynomial_eval_of_iteratedDeriv_eq_zero k hdf
      fun z ↦ by simpa [iteratedDeriv_succ'] using hk z
    obtain ⟨Q, hQ⟩ := exists_antideriv_polynomial q
    have hconst : ∀ z : ℂ, f z - Q.eval z = f 0 - Q.eval 0 := fun z ↦
      is_const_of_deriv_eq_zero (hf.fun_sub Q.differentiable) (fun w ↦ by
        rw [deriv_fun_sub (hf w) (Q.differentiable w), hq, hQ, sub_self]) z 0
    refine ⟨Q + C (f 0 - Q.eval 0), funext fun z ↦ ?_⟩
    simp only [eval_add, eval_C]; linear_combination hconst z

private lemma exists_eq_polynomial_eval_of_frequently_sphere_norm_le {H : ℂ → ℂ}
    (hH : Differentiable ℂ H) (n : ℕ) (hbound : ∀ c : ℂ, ∀ R₀ : ℝ,
      ∃ R ≥ R₀, ∀ z ∈ sphere c (R / 3), ‖H z‖ ≤ R ^ n) :
    ∃ p : ℂ[X], H = p.eval := by
  refine exists_eq_polynomial_eval_of_iteratedDeriv_eq_zero (n + 1) hH fun c ↦ ?_
  rw [← norm_le_zero_iff]; refine le_of_forall_pos_le_add fun ε hε ↦ ?_; rw [zero_add]
  let K : ℝ := ((n + 1).factorial : ℝ) * (3 : ℝ) ^ (n + 1)
  obtain ⟨R, hR_ge, hsphere⟩ := hbound c (max 1 (K / ε))
  have hR_pos : 0 < R := zero_lt_one.trans_le ((le_max_left _ _).trans hR_ge)
  have hcauchy := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le (n + 1)
    (by linarith : 0 < R / 3) hH.diffContOnCl hsphere
  have hsimp : ((n + 1).factorial : ℝ) * R ^ n / (R / 3) ^ (n + 1) = K / R := by
    dsimp only [K]; rw [div_pow, pow_succ R n]; field_simp [hR_pos.ne']
  rw [hsimp] at hcauchy
  exact hcauchy.trans ((div_le_iff₀ hR_pos).mpr
    (((div_le_iff₀ hε).mp ((le_max_right _ _).trans hR_ge)).trans_eq (mul_comm R ε)))

private lemma exists_eq_polynomial_eval_of_frequently_characteristic_le_mul_log {H : ℂ → ℂ}
    (hH : Differentiable ℂ H) {M : ℝ}
    (hfreq : ∀ R₀ : ℝ, ∃ R ≥ R₀, characteristic H ⊤ R ≤ M * Real.log R) :
    ∃ p : ℂ[X], H = p.eval := by
  obtain ⟨n, hn⟩ := exists_nat_ge (3 * M)
  refine exists_eq_polynomial_eval_of_frequently_sphere_norm_le hH n fun c R₀ ↦ ?_
  obtain ⟨R, hR_ge, hTR⟩ := hfreq (max R₀ (max 2 (6 * ‖c‖)))
  have hR2 : 2 ≤ R := ((le_max_left _ _).trans (le_max_right _ _)).trans hR_ge
  have hRc : 6 * ‖c‖ ≤ R := ((le_max_right _ _).trans (le_max_right _ _)).trans hR_ge
  have hR1 : 1 ≤ R := by linarith
  refine ⟨R, (le_max_left _ _).trans hR_ge, fun z hz ↦ ?_⟩
  have hzc : ‖z - c‖ = R / 3 := mem_sphere_iff_norm.mp hz
  have htri : ‖z‖ ≤ ‖z - c‖ + ‖c‖ := by
    simpa [sub_add_cancel] using norm_add_le (z - c) c
  have hz_lt : ‖z‖ < R := by linarith
  have hpl_le : posLog ‖H z‖ ≤ Real.log (R ^ n) := by
    have hratio : (R + ‖z‖) / (R - ‖z‖) ≤ 3 := by
      have : ‖z‖ ≤ R / 2 := by linarith
      rw [div_le_iff₀ (sub_pos.mpr hz_lt)]; linarith
    calc posLog ‖H z‖ ≤ (R + ‖z‖) / (R - ‖z‖) * characteristic H ⊤ R :=
          posLog_norm_le_characteristic_of_differentiable hH z hz_lt
      _ ≤ 3 * characteristic H ⊤ R :=
          mul_le_mul_of_nonneg_right hratio (characteristic_nonneg hR1)
      _ ≤ 3 * (M * Real.log R) := mul_le_mul_of_nonneg_left hTR (by norm_num)
      _ ≤ (n : ℝ) * Real.log R := by nlinarith [Real.log_nonneg hR1]
      _ = Real.log (R ^ n) := (Real.log_pow R n).symm
  rcases le_or_gt ‖H z‖ 1 with hle1 | hgt1
  · exact hle1.trans (one_le_pow₀ hR1)
  · rw [posLog_eq_log (by rw [abs_of_nonneg (norm_nonneg _)]; exact hgt1.le)] at hpl_le
    exact (Real.log_le_log_iff (zero_lt_one.trans hgt1) (pow_pos (by linarith) n)).mp hpl_le

private lemma exists_eq_polynomial_eval_of_norm_le_pow {H : ℂ → ℂ} (hH : Differentiable ℂ H)
    {C : ℝ} {d : ℕ} (hbd : ∀ z : ℂ, ‖H z‖ ≤ C * (1 + ‖z‖ ^ d)) :
    ∃ p : ℂ[X], H = p.eval := by
  refine exists_eq_polynomial_eval_of_frequently_sphere_norm_le hH (d + 1) fun c R₀ ↦ ?_
  set R := max (max R₀ 2) (max (6 * ‖c‖) (2 * max C 0 + 1))
  have hR2 : 2 ≤ R := (le_max_right _ _).trans (le_max_left _ _)
  have hRc : 6 * ‖c‖ ≤ R := (le_max_left _ _).trans (le_max_right _ _)
  have hRC : 2 * max C 0 + 1 ≤ R := (le_max_right _ _).trans (le_max_right _ _)
  have hR1 : 1 ≤ R := by linarith
  refine ⟨R, (le_max_left _ _).trans (le_max_left _ _), fun z hz ↦ ?_⟩
  have hzc : ‖z - c‖ = R / 3 := mem_sphere_iff_norm.mp hz
  have hz_le_R : ‖z‖ ≤ R := by
    have htri : ‖z‖ ≤ ‖z - c‖ + ‖c‖ := by
      simpa [sub_add_cancel] using norm_add_le (z - c) c
    linarith
  calc ‖H z‖ ≤ C * (1 + ‖z‖ ^ d) := hbd z
    _ ≤ max C 0 * (1 + ‖z‖ ^ d) :=
        mul_le_mul_of_nonneg_right (le_max_left C 0) (by positivity)
    _ ≤ max C 0 * (R ^ d + R ^ d) := mul_le_mul_of_nonneg_left
        (add_le_add (one_le_pow₀ hR1) (pow_le_pow_left₀ (norm_nonneg z) hz_le_R d))
        (le_max_right C 0)
    _ ≤ R * R ^ d := by nlinarith [show (0 : ℝ) ≤ R ^ d by positivity]
    _ = R ^ (d + 1) := (pow_succ' R d).symm

/-! ### Section 2: Class W Predicates and Basic API -/

section ClassWPredicates

/-- A meromorphic function `f : ℂ → ℂ` is *elliptic* if it admits two `ℝ`-linearly
independent periods `ω₁, ω₂ : ℂ` modulo `codiscrete ℂ`. -/
def IsElliptic (f : ℂ → ℂ) : Prop :=
  Meromorphic f ∧ ∃ ω₁ ω₂ : ℂ, LinearIndependent ℝ ![ω₁, ω₂] ∧
    (fun z ↦ f (z + ω₁)) =ᶠ[codiscrete ℂ] f ∧
    (fun z ↦ f (z + ω₂)) =ᶠ[codiscrete ℂ] f

/-- Definitional characterization of `ValueDistribution.IsElliptic`. -/
@[simp] theorem isElliptic_def (f : ℂ → ℂ) :
    IsElliptic f ↔ Meromorphic f ∧ ∃ ω₁ ω₂ : ℂ,
      LinearIndependent ℝ ![ω₁, ω₂] ∧ (fun z ↦ f (z + ω₁)) =ᶠ[codiscrete ℂ] f ∧
      (fun z ↦ f (z + ω₂)) =ᶠ[codiscrete ℂ] f := Iff.rfl

/-- A function `f : ℂ → ℂ` is *exponential-rational* if it agrees codiscretely with
`z ↦ evalRatFunc R (Complex.exp (a * z))` for some `a ≠ 0` and `R : RatFunc ℂ`. -/
def IsExponentialRational (f : ℂ → ℂ) : Prop :=
  ∃ (a : ℂ) (R : RatFunc ℂ), a ≠ 0 ∧
    f =ᶠ[codiscrete ℂ] (fun z ↦ evalRatFunc R (Complex.exp (a * z)))

/-- Definitional characterization of `ValueDistribution.IsExponentialRational`. -/
@[simp] theorem isExponentialRational_def (f : ℂ → ℂ) :
    IsExponentialRational f ↔ ∃ (a : ℂ) (R : RatFunc ℂ), a ≠ 0 ∧
      f =ᶠ[codiscrete ℂ] (fun z ↦ evalRatFunc R (Complex.exp (a * z))) := Iff.rfl

/-- Eremenko's Class `W`: the union of rational functions, exponential-rational functions
`R(e^{az})`, and elliptic meromorphic functions. -/
def InClassW (f : ℂ → ℂ) : Prop :=
  IsRationalFunction f ∨ IsExponentialRational f ∨ IsElliptic f

/-- Definitional characterization of `ValueDistribution.InClassW`. -/
@[simp] theorem inClassW_def (f : ℂ → ℂ) :
    InClassW f ↔ IsRationalFunction f ∨ IsExponentialRational f ∨ IsElliptic f := Iff.rfl

/-- Every rational function belongs to Class `W`. -/
theorem IsRationalFunction.inClassW {f : ℂ → ℂ} (hf : IsRationalFunction f) : InClassW f :=
  Or.inl hf

/-- Every exponential-rational function belongs to Class `W`. -/
theorem IsExponentialRational.inClassW {f : ℂ → ℂ} (hf : IsExponentialRational f) :
    InClassW f :=
  Or.inr (Or.inl hf)

/-- Every elliptic meromorphic function belongs to Class `W`. -/
theorem IsElliptic.inClassW {f : ℂ → ℂ} (hf : IsElliptic f) : InClassW f :=
  Or.inr (Or.inr hf)

/-- Congruence of `IsRationalFunction` under codiscrete equality. -/
theorem IsRationalFunction.congr_codiscrete {f g : ℂ → ℂ} (hf : IsRationalFunction f)
    (hfg : f =ᶠ[codiscrete ℂ] g) : IsRationalFunction g := by
  rw [isRationalFunction_def] at hf ⊢
  obtain ⟨r, hr⟩ := hf
  exact ⟨r, hfg.symm.trans hr⟩

/-- Congruence of `IsExponentialRational` under codiscrete equality. -/
theorem IsExponentialRational.congr_codiscrete {f g : ℂ → ℂ} (hf : IsExponentialRational f)
    (hfg : f =ᶠ[codiscrete ℂ] g) : IsExponentialRational g := by
  obtain ⟨a, R, ha, hr⟩ := hf
  exact ⟨a, R, ha, hfg.symm.trans hr⟩

/-- Congruence of `IsElliptic` under codiscrete equality. -/
theorem IsElliptic.congr_codiscrete {f g : ℂ → ℂ} (hf : IsElliptic f)
    (hfg : f =ᶠ[codiscrete ℂ] g) : IsElliptic g := by
  obtain ⟨hfm, ω₁, ω₂, hli, h1, h2⟩ := hf
  exact ⟨meromorphic_of_eventuallyEq_codiscrete hfm hfg.symm, ω₁, ω₂, hli,
    (eventuallyEq_codiscrete_comp_add hfg.symm ω₁).trans (h1.trans hfg),
    (eventuallyEq_codiscrete_comp_add hfg.symm ω₂).trans (h2.trans hfg)⟩

/-- Congruence of `InClassW` under codiscrete equality. -/
theorem InClassW.congr_codiscrete {f g : ℂ → ℂ} (hf : InClassW f)
    (hfg : f =ᶠ[codiscrete ℂ] g) : InClassW g := by
  rcases hf with h | h | h
  · exact (h.congr_codiscrete hfg).inClassW
  · exact (h.congr_codiscrete hfg).inClassW
  · exact (h.congr_codiscrete hfg).inClassW

/-- Every function in Class `W` is meromorphic on `ℂ`. -/
theorem meromorphic_of_inClassW {f : ℂ → ℂ} (hf : InClassW f) : Meromorphic f := by
  rcases hf with hr | ⟨a, R, _, hr⟩ | ⟨hm, _⟩
  · rw [isRationalFunction_def] at hr
    obtain ⟨r, hr⟩ := hr
    exact meromorphic_of_eventuallyEq_codiscrete (meromorphic_evalRatFunc r) hr
  · have heq : (fun z : ℂ ↦ evalRatFunc R (Complex.exp (a * z))) =
        fun z ↦ R.num.eval (Complex.exp (a * z)) / R.denom.eval (Complex.exp (a * z)) :=
      funext fun z ↦ evalRatFunc_def R _
    have he : Differentiable ℂ (fun z : ℂ ↦ Complex.exp (a * z)) :=
      Complex.differentiable_exp.comp (differentiable_id.const_mul a)
    have hm : Meromorphic (fun z : ℂ ↦ evalRatFunc R (Complex.exp (a * z))) := by
      rw [heq]
      exact Meromorphic.fun_div
        (fun z ↦ ((R.num.differentiable.comp he).analyticAt z).meromorphicAt)
        (fun z ↦ ((R.denom.differentiable.comp he).analyticAt z).meromorphicAt)
    exact meromorphic_of_eventuallyEq_codiscrete hm hr
  · exact hm

/-- Non-vacuity witness: every constant function is rational and hence in Class `W`. -/
theorem isRationalFunction_const (c : ℂ) : IsRationalFunction (fun _ : ℂ ↦ c) := by
  rw [isRationalFunction_def]
  exact ⟨RatFunc.C c, EventuallyEq.of_eq (funext fun z ↦ (evalRatFunc_C c z).symm)⟩

/-- Non-vacuity witness: `Complex.exp` is exponential-rational and hence in Class `W`. -/
theorem isExponentialRational_exp : IsExponentialRational Complex.exp :=
  ⟨1, RatFunc.X, one_ne_zero, EventuallyEq.of_eq (funext fun z ↦ by simp)⟩

end ClassWPredicates

/-! ### Section 3: Pole Laurent Germs, Finiteness, and Period Dichotomy -/

section PoleLaurentAndPeriods

/-- The punctured-neighborhood germ of `f` centered at `z`, shifted to the origin. -/
@[expose] noncomputable def poleLaurentGerm (f : ℂ → ℂ) (z : ℂ) :
    Filter.Germ (𝓝[≠] (0 : ℂ)) ℂ :=
  (fun h : ℂ ↦ f (z + h))

/-- Definitional formula for `ValueDistribution.poleLaurentGerm`. -/
@[simp] theorem poleLaurentGerm_def (f : ℂ → ℂ) (z : ℂ) :
    poleLaurentGerm f z =
      ((fun h : ℂ ↦ f (z + h)) : Filter.Germ (𝓝[≠] (0 : ℂ)) ℂ) := rfl

/-- `f` has finitely many pole Laurent types if the image of its pole set under
`poleLaurentGerm f` is finite. -/
def HasFinitePoleLaurentTypes (f : ℂ → ℂ) : Prop :=
  Set.Finite (poleLaurentGerm f '' {z : ℂ | meromorphicOrderAt f z < 0})

/-- Definitional characterization of `ValueDistribution.HasFinitePoleLaurentTypes`. -/
@[simp] theorem hasFinitePoleLaurentTypes_def (f : ℂ → ℂ) :
    HasFinitePoleLaurentTypes f ↔
      Set.Finite (poleLaurentGerm f '' {z : ℂ | meromorphicOrderAt f z < 0}) := Iff.rfl

/-- Any function with only finitely many poles has finitely many pole Laurent types. -/
theorem HasFinitePoleLaurentTypes.of_finite_poles {f : ℂ → ℂ}
    (hfin : {z : ℂ | meromorphicOrderAt f z < 0}.Finite) :
    HasFinitePoleLaurentTypes f :=
  hfin.image _

private def periodSet (f : ℂ → ℂ) : Set ℂ :=
  {ω : ℂ | (fun z ↦ f (z + ω)) =ᶠ[codiscrete ℂ] f}

private lemma zero_mem_periodSet (f : ℂ → ℂ) : (0 : ℂ) ∈ periodSet f := by
  change (fun z ↦ f (z + 0)) =ᶠ[codiscrete ℂ] f
  exact EventuallyEq.of_eq (funext fun z ↦ congr_arg f (add_zero z))

private lemma add_mem_periodSet {f : ℂ → ℂ} {ω₁ ω₂ : ℂ} (h₁ : ω₁ ∈ periodSet f)
    (h₂ : ω₂ ∈ periodSet f) : ω₁ + ω₂ ∈ periodSet f := by
  change (fun z ↦ f (z + (ω₁ + ω₂))) =ᶠ[codiscrete ℂ] f
  exact (EventuallyEq.of_eq (funext fun z ↦ congr_arg f (by ring))).trans
    ((eventuallyEq_codiscrete_comp_add h₁ ω₂).trans h₂)

private lemma neg_mem_periodSet {f : ℂ → ℂ} {ω : ℂ} (h : ω ∈ periodSet f) :
    -ω ∈ periodSet f :=
  (EventuallyEq.symm (eventuallyEq_codiscrete_comp_add h (-ω))).trans
    (EventuallyEq.of_eq (funext fun z ↦ by simp [add_assoc]))

private lemma sub_mem_periodSet {f : ℂ → ℂ} {ω₁ ω₂ : ℂ} (h₁ : ω₁ ∈ periodSet f)
    (h₂ : ω₂ ∈ periodSet f) : ω₁ - ω₂ ∈ periodSet f := by
  rw [sub_eq_add_neg]; exact add_mem_periodSet h₁ (neg_mem_periodSet h₂)

private lemma nsmul_mem_periodSet {f : ℂ → ℂ} {ω : ℂ} (h : ω ∈ periodSet f) :
    ∀ n : ℕ, n • ω ∈ periodSet f
  | 0 => by simpa using zero_mem_periodSet f
  | n + 1 => by
      rw [succ_nsmul]; exact add_mem_periodSet (nsmul_mem_periodSet h n) h

private lemma zsmul_mem_periodSet {f : ℂ → ℂ} {ω : ℂ} (h : ω ∈ periodSet f) (k : ℤ) :
    k • ω ∈ periodSet f := by
  cases k with
  | ofNat n => simpa using nsmul_mem_periodSet h n
  | negSucc n =>
      have hneg : Int.negSucc n • ω = -((n + 1) • ω) := by
        rw [← Int.cast_smul_eq_zsmul ℂ, smul_eq_mul, nsmul_eq_mul]
        simp only [Int.negSucc_eq]
        push_cast
        ring
      rw [hneg]
      exact neg_mem_periodSet (nsmul_mem_periodSet h (n + 1))

private lemma mem_periodSet_of_poleLaurentGerm_eq {f : ℂ → ℂ} (hf : Meromorphic f)
    {z₁ z₂ : ℂ} (heq : poleLaurentGerm f z₁ = poleLaurentGerm f z₂) :
    z₂ - z₁ ∈ periodSet f := by
  have hev0 :
      (fun h : ℂ ↦ f (z₁ + h)) =ᶠ[𝓝[≠] (0 : ℂ)] (fun h : ℂ ↦ f (z₂ + h)) :=
    Filter.Germ.coe_eq.mp heq
  have hmap : Tendsto (fun w : ℂ ↦ w - z₁) (𝓝[≠] z₁) (𝓝[≠] (0 : ℂ)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (Tendsto.mono_left ((continuous_id.sub continuous_const).continuousAt.tendsto.trans_eq
        (by simp)) nhdsWithin_le_nhds)
      (Filter.Eventually.mono self_mem_nhdsWithin fun w hw hsub ↦ hw (sub_eq_zero.mp hsub))
  have hev_z1 : (fun w : ℂ ↦ f (w + (z₂ - z₁)) - f w) =ᶠ[𝓝[≠] z₁] 0 := by
    filter_upwards [hmap hev0] with w hw
    change f (z₁ + (w - z₁)) = f (z₂ + (w - z₁)) at hw
    rw [add_sub_cancel, show z₂ + (w - z₁) = w + (z₂ - z₁) by ring] at hw
    exact sub_eq_zero.mpr hw.symm
  have hcod0 : (fun w : ℂ ↦ f (w + (z₂ - z₁)) - f w) =ᶠ[codiscrete ℂ] 0 :=
    ((meromorphic_comp_add hf (z₂ - z₁)).fun_sub
      hf).exists_meromorphicOrderAt_eq_top_iff_eventually_zero.mp
      ⟨z₁, meromorphicOrderAt_eq_top_iff.mpr hev_z1⟩
  exact hcod0.mono fun w hw ↦ sub_eq_zero.mp hw

private lemma exists_analyticAt_deriv_ne_zero {f : ℂ → ℂ} (hf : Meromorphic f)
    (hne : ¬ ∃ w : ℂ, f =ᶠ[codiscrete ℂ] fun _ ↦ w) :
    ∃ z₀ : ℂ, AnalyticAt ℂ f z₀ ∧ deriv f z₀ ≠ 0 := by
  by_contra! hall
  obtain ⟨z₀, hz₀⟩ := Filter.Eventually.exists
    (mem_codiscrete_iff_forall_mem_nhdsNE.mp hf.meromorphicOn.analyticAt_mem_codiscreteWithin 0)
  obtain ⟨r, hr, han⟩ := Metric.nhds_basis_ball.mem_iff.mp hz₀.eventually_analyticAt
  have hconst : ∀ w ∈ ball z₀ r, f w = f z₀ := fun w hw ↦
    Convex.is_const_of_fderivWithin_eq_zero (convex_ball z₀ r)
      (fun x hx ↦ (han hx).differentiableAt.differentiableWithinAt)
      (fun x hx ↦ by
        rw [fderivWithin_eq_fderiv (isOpen_ball.uniqueDiffWithinAt hx) (han hx).differentiableAt]
        ext; simp [hall x (han hx)])
      hw (mem_ball_self hr)
  have hnhds : (fun w ↦ f w - f z₀) =ᶠ[𝓝[≠] z₀] 0 :=
    eventually_nhdsWithin_of_eventually_nhds
      (Filter.Eventually.mono (ball_mem_nhds z₀ hr) fun w hw ↦ sub_eq_zero.mpr (hconst w hw))
  have hcod : (fun w ↦ f w - f z₀) =ᶠ[codiscrete ℂ] 0 :=
    (hf.fun_sub
      (Meromorphic.const (f z₀))).exists_meromorphicOrderAt_eq_top_iff_eventually_zero.mp
      ⟨z₀, meromorphicOrderAt_eq_top_iff.mpr hnhds⟩
  exact hne ⟨f z₀, hcod.mono fun w hw ↦ sub_eq_zero.mp hw⟩

private lemma periodSet_uniformly_discrete {f : ℂ → ℂ} (hf : Meromorphic f)
    (hne : ¬ ∃ w : ℂ, f =ᶠ[codiscrete ℂ] fun _ ↦ w) :
    ∃ ε > 0, ∀ ω ∈ periodSet f, ω ≠ 0 → ε ≤ ‖ω‖ := by
  obtain ⟨z₀, hz₀_an, hz₀_deriv⟩ := exists_analyticAt_deriv_ne_zero hf hne
  obtain ⟨r₀, hr₀, han⟩ := Metric.nhds_basis_ball.mem_iff.mp hz₀_an.eventually_analyticAt
  have hg_an : AnalyticAt ℂ (fun w ↦ f w - f z₀) z₀ := hz₀_an.sub analyticAt_const
  have hg_not_zero : ¬ ∀ᶠ w in 𝓝 z₀, f w - f z₀ = 0 := fun h0 ↦ by
    have hderiv : deriv (fun w ↦ f w - f z₀) z₀ = 0 := by
      simpa using (Filter.EventuallyEq.deriv_eq (f := fun _ : ℂ ↦ (0 : ℂ)) h0)
    rw [deriv_sub_const] at hderiv; exact hz₀_deriv hderiv
  have hne_nhds : ∀ᶠ w in 𝓝[≠] z₀, f w ≠ f z₀ := by
    rcases hg_an.eventually_eq_zero_or_eventually_ne_zero with h0 | hne0
    · exact absurd h0 hg_not_zero
    · exact hne0.mono fun w hw ↦ sub_ne_zero.mp hw
  obtain ⟨δ, hδ, hδ_ne⟩ := Metric.nhdsWithin_basis_ball.mem_iff.mp hne_nhds
  refine ⟨min (r₀ / 2) δ, lt_min (half_pos hr₀) hδ, fun ω hω hω0 ↦ ?_⟩
  by_contra! hlt
  have hshift_an : AnalyticAt ℂ (fun w ↦ f (w + ω)) z₀ := by
    have hzω : z₀ + ω ∈ ball z₀ r₀ := by
      rw [mem_ball_iff_norm, add_sub_cancel_left]
      exact (hlt.trans_le (min_le_left _ _)).trans_le (by linarith)
    exact (han hzω).comp_of_eq (analyticAt_id.add analyticAt_const) rfl
  have heq_z0 : f (z₀ + ω) = f z₀ := tendsto_nhds_unique
    ((hshift_an.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr'
      (mem_codiscrete_iff_forall_mem_nhdsNE.mp hω z₀))
    (hz₀_an.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
  exact hδ_ne ⟨by rw [mem_ball_iff_norm, add_sub_cancel_left]
                  exact hlt.trans_le (min_le_right _ _),
    fun h ↦ hω0 (add_eq_left.mp h)⟩ heq_z0

private lemma finite_closedBall_inter_periodSet {f : ℂ → ℂ} (hf : Meromorphic f)
    (hne : ¬ ∃ w : ℂ, f =ᶠ[codiscrete ℂ] fun _ ↦ w) (R : ℝ) :
    (closedBall (0 : ℂ) R ∩ periodSet f).Finite := by
  obtain ⟨ε, hε, hsep⟩ := periodSet_uniformly_discrete hf hne
  have hsep_pair : ∀ x ∈ periodSet f, ∀ y ∈ periodSet f, x ≠ y → ε ≤ dist x y := by
    intro x hx y hy hxy
    rw [dist_eq_norm]
    exact hsep (x - y) (sub_mem_periodSet hx hy) (sub_ne_zero.mpr hxy)
  have hclosed : IsClosed (periodSet f) := by
    rw [← isOpen_compl_iff, Metric.isOpen_iff]
    intro x hx
    by_cases hball : (ball x (ε / 2) ∩ periodSet f).Nonempty
    · obtain ⟨y, hy_ball, hy_mem⟩ := hball
      refine ⟨min (ε / 2) (dist x y), lt_min (half_pos hε)
        (dist_pos.mpr fun h ↦ hx (h ▸ hy_mem)), fun z hz hz_mem ↦ ?_⟩
      have hzy : z ≠ y := fun h ↦ lt_irrefl (dist x y)
        ((h ▸ mem_ball'.mp hz).trans_le (min_le_right _ _))
      have hdyz : dist y z < ε := by
        calc dist y z ≤ dist y x + dist x z := dist_triangle y x z
          _ = dist x y + dist x z := by rw [dist_comm]
          _ < ε / 2 + ε / 2 := add_lt_add (mem_ball'.mp hy_ball)
              ((mem_ball'.mp hz).trans_le (min_le_left _ _))
          _ = ε := add_halves ε
      exact absurd (hsep_pair y hy_mem z hz_mem hzy.symm) hdyz.not_ge
    · rw [Set.not_nonempty_iff_eq_empty] at hball
      refine ⟨ε / 2, half_pos hε, fun z hz hz_mem ↦
        Set.notMem_empty z (hball ▸ ⟨hz, hz_mem⟩)⟩
  have hdisc : IsDiscrete (periodSet f) := by
    rw [isDiscrete_iff_nhdsWithin]
    intro x hx
    refine le_antisymm ?_ (pure_le_nhdsWithin hx)
    rw [le_pure_iff]
    refine mem_nhdsWithin.mpr
      ⟨ball x ε, isOpen_ball, mem_ball_self hε, fun y ⟨hy_ball, hy_mem⟩ ↦ ?_⟩
    by_contra hyx
    have hd : ε ≤ dist x y := hsep_pair x hx y hy_mem (Ne.symm hyx)
    rw [dist_comm] at hd; exact hd.not_gt (mem_ball.mp hy_ball)
  exact ((isCompact_closedBall 0 R).inter_right hclosed).finite (hdisc.mono Set.inter_subset_right)

private lemma periodSet_rank_one_or_two {f : ℂ → ℂ} (hf : Meromorphic f)
    (hne : ¬ ∃ w : ℂ, f =ᶠ[codiscrete ℂ] fun _ ↦ w)
    {ω₁ : ℂ} (hω₁_mem : ω₁ ∈ periodSet f) (hω₁_ne : ω₁ ≠ 0) :
    (∃ ω₀ ∈ periodSet f, ω₀ ≠ 0 ∧
      ∀ ω ∈ periodSet f, ∃ k : ℤ, ω = k • ω₀) ∨
      (∃ ω₀ ω₂ : ℂ, ω₀ ∈ periodSet f ∧ ω₂ ∈ periodSet f ∧
        LinearIndependent ℝ ![ω₀, ω₂]) := by
  classical
  have hfin := finite_closedBall_inter_periodSet hf hne ‖ω₁‖
  let S : Finset ℂ := hfin.toFinset.erase 0
  have hS_ne : S.Nonempty := ⟨ω₁, Finset.mem_erase.mpr
    ⟨hω₁_ne, hfin.mem_toFinset.mpr ⟨mem_closedBall_zero_iff.mpr le_rfl, hω₁_mem⟩⟩⟩
  obtain ⟨ω₀, hω₀_S, hω₀_min⟩ := S.exists_min_image norm hS_ne
  have hω₀_ne : ω₀ ≠ 0 := (Finset.mem_erase.mp hω₀_S).1
  have hω₀_mem : ω₀ ∈ periodSet f :=
    (hfin.mem_toFinset.mp (Finset.mem_erase.mp hω₀_S).2).2
  have hmin_all :
      ∀ ω ∈ periodSet f, ω ≠ 0 → ‖ω₀‖ ≤ ‖ω‖ := fun ω hω hω_ne ↦ by
    by_cases hle : ‖ω‖ ≤ ‖ω₁‖
    · exact hω₀_min ω (Finset.mem_erase.mpr
        ⟨hω_ne, hfin.mem_toFinset.mpr ⟨mem_closedBall_zero_iff.mpr hle, hω⟩⟩)
    · exact (hω₀_min ω₁ (Finset.mem_erase.mpr ⟨hω₁_ne,
        hfin.mem_toFinset.mpr ⟨mem_closedBall_zero_iff.mpr le_rfl, hω₁_mem⟩⟩)).trans
        (not_le.mp hle).le
  by_cases hrank2 : ∃ ω₂ ∈ periodSet f, ∀ t : ℝ, ω₂ ≠ t • ω₀
  · obtain ⟨ω₂, hω₂_mem, hω₂_nlin⟩ := hrank2
    refine Or.inr ⟨ω₀, ω₂, hω₀_mem, hω₂_mem, ?_⟩
    refine Fintype.linearIndependent_iff.mpr fun c hc i ↦ ?_
    have hc_eq : c 0 • ω₀ + c 1 • ω₂ = 0 := by simpa [Fin.sum_univ_two] using hc
    have hc1 : c 1 = 0 := by
      by_contra h1
      have hmul : c 1 • ω₂ = (-c 0) • ω₀ := by
        rw [neg_smul]; exact eq_neg_of_add_eq_zero_right hc_eq
      exact hω₂_nlin (-c 0 / c 1) (by
        calc ω₂ = (c 1)⁻¹ • (c 1 • ω₂) := by
              rw [smul_smul, inv_mul_cancel₀ h1, one_smul]
          _ = (-c 0 / c 1) • ω₀ := by rw [hmul, smul_smul]; congr 1; ring)
    have hc0 : c 0 = 0 := by
      rw [hc1, zero_smul, add_zero, smul_eq_zero] at hc_eq; exact hc_eq.resolve_right hω₀_ne
    fin_cases i <;> assumption
  · push Not at hrank2
    refine Or.inl ⟨ω₀, hω₀_mem, hω₀_ne, fun ω hω ↦ ?_⟩
    obtain ⟨t, rfl⟩ := hrank2 ω hω
    refine ⟨⌊t⌋, ?_⟩
    have hdiff_mem : t • ω₀ - ⌊t⌋ • ω₀ ∈ periodSet f :=
      sub_mem_periodSet hω (zsmul_mem_periodSet hω₀_mem ⌊t⌋)
    have hnorm_lt : ‖t • ω₀ - ⌊t⌋ • ω₀‖ < ‖ω₀‖ := by
      rw [show t • ω₀ - ⌊t⌋ • ω₀ = (t - (⌊t⌋ : ℝ)) • ω₀ by
          rw [← Int.cast_smul_eq_zsmul ℝ ⌊t⌋ ω₀, sub_smul],
        norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr (Int.floor_le t))]
      exact mul_lt_of_lt_one_left (norm_pos_iff.mpr hω₀_ne)
        (sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one t))
    exact sub_eq_zero.mp (by_contra fun hne0 ↦ hnorm_lt.not_ge (hmin_all _ hdiff_mem hne0))

end PoleLaurentAndPeriods

/-! ### Section 4: Rational Characterization from Logarithmic Characteristic Growth -/

section RationalCharacterization

private lemma isBigO_of_monotone_outside_zeroUpperDensity {T φ : ℝ → ℝ}
    (hT_mono : MonotoneOn T (Ioi 0)) (hT_nn : ∀ᶠ r in atTop, 0 ≤ T r)
    (hφ_mono : MonotoneOn φ (Ioi 0)) (hφ_pos : ∀ᶠ r in atTop, 0 < φ r)
    (hφ_dbl : (fun r ↦ φ (2 * r)) =O[atTop] φ)
    {E : Set ℝ} (hE : HasZeroUpperDensity E)
    (hbd : ∃ C ≥ (0 : ℝ), ∀ᶠ r in atTop, r ∉ E → T r ≤ C * φ r) :
    T =O[atTop] φ := by
  obtain ⟨C, hC0, hC⟩ := hbd
  obtain ⟨K, _, hK⟩ := hφ_dbl.exists_pos
  obtain ⟨R₁, hR₁⟩ := (Metric.tendsto_atTop.mp hE) (1 / 4) (by norm_num)
  obtain ⟨R₂, hR₂⟩ := eventually_atTop.mp (hT_nn.and (hφ_pos.and (hC.and hK.bound)))
  refine IsBigO.of_bound (C * K) (eventually_atTop.mpr ⟨max (max R₁ R₂) 1, fun r hr ↦ ?_⟩)
  have hr_R1 : R₁ ≤ r := (le_max_left _ _).trans ((le_max_left _ _).trans hr)
  have hr_R2 : R₂ ≤ r := (le_max_right _ _).trans ((le_max_left _ _).trans hr)
  have hr_pos : 0 < r := zero_lt_one.trans_le ((le_max_right _ _).trans hr)
  have h2r_pos : 0 < 2 * r := by linarith
  have hdens : (volume (E ∩ Icc 0 (2 * r))).toReal / (2 * r) < 1 / 4 := by
    have hd := hR₁ (2 * r) (by linarith)
    rwa [Real.dist_eq, sub_zero,
      abs_of_nonneg (div_nonneg ENNReal.toReal_nonneg h2r_pos.le)] at hd
  have hex : ∃ r' ∈ Icc r (2 * r), r' ∉ E := by
    by_contra! hall
    have hmeas : ENNReal.ofReal r ≤ volume (E ∩ Icc 0 (2 * r)) := by
      have h1 : volume (Icc r (2 * r)) ≤ volume (E ∩ Icc 0 (2 * r)) :=
        measure_mono fun x hx ↦ ⟨hall x hx, ⟨hr_pos.le.trans hx.1, hx.2⟩⟩
      rwa [Real.volume_Icc, show 2 * r - r = r by ring] at h1
    have hfin : volume (E ∩ Icc 0 (2 * r)) ≠ ⊤ :=
      ((measure_mono inter_subset_right).trans_lt
        (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top)).ne
    have hto := ENNReal.toReal_mono hfin hmeas
    rw [ENNReal.toReal_ofReal hr_pos.le] at hto
    linarith [(div_lt_iff₀ h2r_pos).mp hdens]
  obtain ⟨r', ⟨hrr', hr'2⟩, hr'E⟩ := hex
  obtain ⟨hTr_nn, hφr_pos, _, hKr⟩ := hR₂ r hr_R2
  obtain ⟨_, _, hCr', _⟩ := hR₂ r' (hr_R2.trans hrr')
  have hφ2_pos : 0 < φ (2 * r) :=
    hφr_pos.trans_le (hφ_mono (mem_Ioi.mpr hr_pos) (mem_Ioi.mpr h2r_pos) (by linarith))
  rw [Real.norm_of_nonneg hφ2_pos.le, Real.norm_of_nonneg hφr_pos.le] at hKr
  rw [Real.norm_of_nonneg hTr_nn, Real.norm_of_nonneg hφr_pos.le]
  calc T r ≤ T r' := hT_mono (mem_Ioi.mpr hr_pos) (mem_Ioi.mpr (hr_pos.trans_le hrr')) hrr'
    _ ≤ C * φ r' := hCr' hr'E
    _ ≤ C * φ (2 * r) := mul_le_mul_of_nonneg_left
        (hφ_mono (mem_Ioi.mpr (hr_pos.trans_le hrr')) (mem_Ioi.mpr h2r_pos) hr'2) hC0
    _ ≤ C * (K * φ r) := mul_le_mul_of_nonneg_left hKr hC0
    _ = C * K * φ r := (mul_assoc C K (φ r)).symm

private lemma finite_poles_of_frequently_characteristic_le_mul_log {f : ℂ → ℂ} {M : ℝ}
    (hM : 0 ≤ M)
    (hfreq : ∀ R₀ : ℝ, ∃ R ≥ R₀, characteristic f ⊤ R ≤ M * Real.log R) :
    {z : ℂ | 0 < poleMultiplicity f z}.Finite := by
  have hbd : ∀ r : ℝ, unintegratedCounting f r ≤ 2 * M := by
    have hbd_large : ∀ r ≥ (2 : ℝ), unintegratedCounting f r ≤ 2 * M := fun r hr ↦ by
      have hr1 : 1 < r := by linarith
      have hr_pos : 0 < r := zero_lt_one.trans hr1
      obtain ⟨R, hR_sq, hTR⟩ := hfreq (r ^ 2)
      have hR_ge : r ≤ R := (le_self_pow₀ hr1.le (by norm_num)).trans hR_sq
      have hlog_sq : 2 * Real.log r ≤ Real.log R := by
        simpa [Real.log_pow] using Real.log_le_log (pow_pos hr_pos 2) hR_sq
      have hlog_div : Real.log R / 2 ≤ Real.log (R / r) := by
        rw [Real.log_div (hr_pos.trans_le hR_ge).ne' hr_pos.ne']; linarith
      have hN_le : logCounting f ⊤ R ≤ M * Real.log R := by
        have hprox : 0 ≤ proximity f ⊤ R := proximity_nonneg R
        have hchar : characteristic f ⊤ R = proximity f ⊤ R + logCounting f ⊤ R := rfl
        linarith
      have hstieltjes := unintegratedCounting_mul_log_div_le_logCounting_sub f hr_pos hR_ge
      have hN_nn : 0 ≤ logCounting f ⊤ r := logCounting_nonneg hr1.le
      have hmul : unintegratedCounting f r * (Real.log R / 2) ≤ (2 * M) * (Real.log R / 2) := by
        calc unintegratedCounting f r * (Real.log R / 2)
            ≤ unintegratedCounting f r * Real.log (R / r) :=
              mul_le_mul_of_nonneg_left hlog_div (unintegratedCounting_nonneg f r)
          _ ≤ logCounting f ⊤ R - logCounting f ⊤ r := hstieltjes
          _ ≤ M * Real.log R := by linarith
          _ = (2 * M) * (Real.log R / 2) := by ring
      exact le_of_mul_le_mul_right hmul (half_pos (Real.log_pos (hr1.trans_le hR_ge)))
    intro r
    exact (unintegratedCounting_mono f (le_max_left r 2)).trans (hbd_large _ (le_max_right r 2))
  by_contra hinf
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * M)
  obtain ⟨s, hs_sub, hs_card⟩ := Set.Infinite.exists_subset_card_eq hinf N
  have hs_ne : s.Nonempty := Finset.card_pos.mp (by
    rw [hs_card]; exact_mod_cast (by linarith : (0 : ℝ) < N))
  set R := s.sup' hs_ne norm
  have hfin_ball : {z : ℂ | z ∈ closedBall (0 : ℂ) R ∧ 0 < poleMultiplicity f z}.Finite :=
    (Function.locallyFinsuppWithin.finiteSupport ((divisor f univ).toClosedBall R)
      (isCompact_closedBall 0 |R|)).subset fun z hz ↦ by
      have hzr : z ∈ closedBall (0 : ℂ) |R| := closedBall_subset_closedBall (le_abs_self R) hz.1
      rw [Function.mem_support, Function.locallyFinsuppWithin.toClosedBall_eval_within _ hzr]
      intro h0; exact (Nat.pos_iff_ne_zero.mp hz.2) (by simp [poleMultiplicity_def, h0])
  have hun_eq : unintegratedCounting f R =
      ∑ z ∈ hfin_ball.toFinset, (poleMultiplicity f z : ℝ) := by
    rw [unintegratedCounting_def, finsum_mem_eq_sum_of_subset _ (t := hfin_ball.toFinset)
      (fun z hz ↦ hfin_ball.mem_toFinset.mpr
        ⟨hz.1, Nat.pos_of_ne_zero (Nat.cast_ne_zero.mp (Function.mem_support.mp hz.2))⟩)
      (fun z hz ↦ (hfin_ball.mem_toFinset.mp hz).1)]
  have hun : (N : ℝ) ≤ unintegratedCounting f R := by
    rw [hun_eq]
    calc (N : ℝ) = ∑ _z ∈ s, (1 : ℝ) := by simp [hs_card]
      _ ≤ ∑ z ∈ s, (poleMultiplicity f z : ℝ) :=
          Finset.sum_le_sum fun z hz ↦ by exact_mod_cast (hs_sub hz : 0 < poleMultiplicity f z)
      _ ≤ ∑ z ∈ hfin_ball.toFinset, (poleMultiplicity f z : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg (fun z hz ↦ hfin_ball.mem_toFinset.mpr
            ⟨mem_closedBall_zero_iff.mpr (Finset.le_sup' norm hz), hs_sub hz⟩)
            fun _ _ _ ↦ Nat.cast_nonneg _
  linarith [hbd R]

private lemma isRationalFunction_of_frequently_characteristic_le_mul_log {f : ℂ → ℂ}
    (hf : Meromorphic f) {M : ℝ} (hM : 0 ≤ M)
    (hfreq : ∀ R₀ : ℝ, ∃ R ≥ R₀, characteristic f ⊤ R ≤ M * Real.log R) :
    IsRationalFunction f := by
  classical
  have hfin := finite_poles_of_frequently_characteristic_le_mul_log hM hfreq
  let S : Finset ℂ := hfin.toFinset
  let P : ℂ[X] := ∏ p ∈ S, (X - C p) ^ poleMultiplicity f p
  have hP0 : P ≠ 0 := Finset.prod_ne_zero_iff.mpr fun p _ ↦
    pow_ne_zero _ (Polynomial.X_sub_C_ne_zero p)
  have hP_eval : ∀ w : ℂ, P.eval w = ∏ p ∈ S, (w - p) ^ poleMultiplicity f p := fun w ↦ by
    simp [P, eval_prod, eval_pow]
  let g : ℂ → ℂ := fun w ↦ P.eval w * f w
  have hP_diff : Differentiable ℂ (fun w : ℂ ↦ P.eval w) := P.differentiable
  have hg_mer : Meromorphic g :=
    Meromorphic.fun_mul (fun z ↦ (hP_diff.analyticAt z).meromorphicAt) hf
  have hg_nonneg : ∀ z : ℂ, 0 ≤ meromorphicOrderAt g z := fun z ↦ by
    rw [fun_meromorphicOrderAt_mul ((hP_diff.analyticAt z).meromorphicAt) (hf z)]
    by_cases hz : z ∈ S
    · have hfac_ord : (poleMultiplicity f z : WithTop ℤ) ≤
          meromorphicOrderAt (fun w : ℂ ↦ P.eval w) z := by
        let q_rem : ℂ → ℂ := fun w ↦ ∏ p ∈ S.erase z, (w - p) ^ poleMultiplicity f p
        have hP_split : (fun w : ℂ ↦ P.eval w) =
            fun w ↦ (w - z) ^ poleMultiplicity f z * q_rem w :=
          funext fun w ↦ by rw [hP_eval, ← Finset.mul_prod_erase S _ hz]
        have hq_an : AnalyticAt ℂ q_rem z :=
          Finset.analyticAt_fun_prod _ fun p _ ↦ (analyticAt_id.sub analyticAt_const).pow _
        have hmul := fun_meromorphicOrderAt_mul
          (f := fun w : ℂ ↦ (w - z) ^ poleMultiplicity f z) (g := q_rem)
          (((analyticAt_id.sub analyticAt_const).pow _).meromorphicAt) hq_an.meromorphicAt
        rw [hP_split, hmul]
        have h1 := natCast_le_meromorphicOrderAt_pow_of_eq_zero (analyticAt_id.sub analyticAt_const)
          (sub_self z) (poleMultiplicity f z)
        simpa using add_le_add h1 hq_an.meromorphicOrderAt_nonneg
      calc (0 : WithTop ℤ)
          = (poleMultiplicity f z : WithTop ℤ) + -(poleMultiplicity f z : ℤ) := by
            norm_cast; ring
        _ ≤ meromorphicOrderAt (fun w ↦ P.eval w) z + meromorphicOrderAt f z :=
            add_le_add hfac_ord (neg_poleMultiplicity_le_meromorphicOrderAt hf z)
    · have hpm0 : poleMultiplicity f z = 0 := by
        by_contra hne0; exact hz (hfin.mem_toFinset.mpr (Nat.pos_of_ne_zero hne0))
      exact add_nonneg (hP_diff.analyticAt z).meromorphicOrderAt_nonneg
        (by simpa [hpm0] using neg_poleMultiplicity_le_meromorphicOrderAt hf z)
  obtain ⟨H, hH_diff, hgH⟩ :=
    exists_differentiable_eventuallyEq_codiscrete_of_order_nonneg hg_mer hg_nonneg
  have hPO : characteristic (fun w : ℂ ↦ P.eval w) ⊤ =O[atTop] Real.log := by
    have heq : (fun w : ℂ ↦ P.eval w) = evalRatFunc (algebraMap ℂ[X] (RatFunc ℂ) P) :=
      funext fun w ↦ (evalRatFunc_algebraMap P w).symm
    rw [heq]; exact isBigO_characteristic_evalRatFunc_log _
  obtain ⟨C_P, _, hCP⟩ := hPO.exists_pos
  obtain ⟨R_P, hRP⟩ := eventually_atTop.mp hCP.bound
  have hH_freq : ∀ R₀ : ℝ, ∃ R ≥ R₀,
      characteristic H ⊤ R ≤ (C_P + M) * Real.log R := fun R₀ ↦ by
    obtain ⟨R, hR_ge, hTR⟩ := hfreq (max R₀ (max R_P 2))
    have hR2 : 2 ≤ R := ((le_max_right _ _).trans (le_max_right _ _)).trans hR_ge
    have hR1 : 1 ≤ R := by linarith
    have hPR : characteristic (fun w : ℂ ↦ P.eval w) ⊤ R ≤ C_P * Real.log R := by
      have hb := hRP R (((le_max_left _ _).trans (le_max_right _ _)).trans hR_ge)
      rwa [Real.norm_of_nonneg (characteristic_nonneg hR1),
        Real.norm_of_nonneg (Real.log_nonneg hR1)] at hb
    refine ⟨R, (le_max_left _ _).trans hR_ge, ?_⟩
    rw [characteristic_congr_codiscrete hgH.symm (by linarith)]
    calc characteristic g ⊤ R
        ≤ characteristic (fun w : ℂ ↦ P.eval w) ⊤ R + characteristic f ⊤ R :=
          characteristic_mul_top_le_add (fun z ↦ (hP_diff.analyticAt z).meromorphicAt) hf hR1
      _ ≤ (C_P + M) * Real.log R := by linarith
  obtain ⟨Q, hQ⟩ :=
    exists_eq_polynomial_eval_of_frequently_characteristic_le_mul_log hH_diff hH_freq
  let r : RatFunc ℂ := algebraMap ℂ[X] (RatFunc ℂ) Q / algebraMap ℂ[X] (RatFunc ℂ) P
  rw [isRationalFunction_def]
  refine ⟨r, ?_⟩
  filter_upwards [hgH, poly_eval_ne_zero_codiscrete hP0,
    evalRatFunc_eq_div_eventuallyEq hP0 rfl] with z hgz hPz hrz
  have hmul : P.eval z * f z = Q.eval z := by simpa [g, hQ] using hgz
  rw [hrz, ← hmul, mul_div_cancel_left₀ _ hPz]

/-- **Rationality criterion**: every meromorphic function `f : ℂ → ℂ` satisfying
`characteristic f ⊤ =O[atTop] Real.log` is a rational function (`IsRationalFunction f`). -/
theorem isRationalFunction_of_characteristic_isBigO_log {f : ℂ → ℂ} (hf : Meromorphic f)
    (hO : characteristic f ⊤ =O[atTop] Real.log) : IsRationalFunction f := by
  obtain ⟨M, hM_pos, hM⟩ := hO.exists_pos
  obtain ⟨R₁, hR₁⟩ := eventually_atTop.mp hM.bound
  refine isRationalFunction_of_frequently_characteristic_le_mul_log hf hM_pos.le fun R₀ ↦ ?_
  set R := max R₀ (max R₁ 1)
  have hR1 : 1 ≤ R := (le_max_right R₁ 1).trans (le_max_right R₀ _)
  have hb := hR₁ R ((le_max_left R₁ 1).trans (le_max_right R₀ _))
  rw [Real.norm_of_nonneg (characteristic_nonneg hR1), Real.norm_of_nonneg (Real.log_nonneg hR1)]
    at hb
  exact ⟨R, le_max_left _ _, hb⟩

private lemma isRationalFunction_of_not_isTranscendental {f : ℂ → ℂ} (hf : Meromorphic f)
    (hnt : ¬ IsTranscendental f) : IsRationalFunction f := by
  rw [isTranscendental_def] at hnt
  by_cases hpos : ∀ᶠ r in atTop, 0 < characteristic f ⊤ r
  · have hnot_lim :
        ¬ Tendsto (fun r : ℝ ↦ Real.log r / characteristic f ⊤ r) atTop (𝓝 0) :=
      fun hlim ↦ hnt ⟨hf, hpos, hlim⟩
    rw [Metric.tendsto_atTop] at hnot_lim; push Not at hnot_lim
    obtain ⟨ε, hε, hfreq⟩ := hnot_lim
    obtain ⟨R₁, hR₁⟩ := eventually_atTop.mp hpos
    refine isRationalFunction_of_frequently_characteristic_le_mul_log hf (inv_nonneg.mpr hε.le)
      fun R₀ ↦ ?_
    obtain ⟨R, hR_ge, hdist⟩ := hfreq (max R₀ (max R₁ 2))
    have hR2 : 2 ≤ R := ((le_max_right _ _).trans (le_max_right _ _)).trans hR_ge
    have hT_pos : 0 < characteristic f ⊤ R :=
      hR₁ R (((le_max_left _ _).trans (le_max_right _ _)).trans hR_ge)
    rw [Real.dist_eq, sub_zero,
      abs_of_nonneg (div_nonneg (Real.log_nonneg (by linarith)) hT_pos.le),
      le_div_iff₀ hT_pos] at hdist
    exact ⟨R, (le_max_left _ _).trans hR_ge, (le_inv_mul_iff₀ hε).mpr (by linarith)⟩
  · rw [eventually_atTop] at hpos; push Not at hpos
    refine isRationalFunction_of_frequently_characteristic_le_mul_log hf zero_le_one fun R₀ ↦ ?_
    obtain ⟨R, hR_ge, hle0⟩ := hpos (max R₀ 2)
    have hR2 : 2 ≤ R := (le_max_right _ _).trans hR_ge
    exact ⟨R, (le_max_left _ _).trans hR_ge,
      hle0.trans (by simpa using Real.log_nonneg (by linarith : 1 ≤ R))⟩

end RationalCharacterization

/-! ### Section 5: Eremenko's Class-W Theorem -/

section EremenkoClassW

private lemma not_finite_poles_of_transcendental_proximity_isSmallError {f : ℂ → ℂ}
    (hf_tr : IsTranscendental f) (hprox : IsSmallError f (proximity f ⊤)) :
    ¬ {z : ℂ | meromorphicOrderAt f z < 0}.Finite := by
  intro hfin
  obtain ⟨C, _, hC⟩ := unintegratedCounting_bdd_of_finite
    (hfin.subset fun z hz ↦ (poleMultiplicity_pos_iff hf_tr.meromorphic z).mp hz)
  obtain ⟨E, hE, hS⟩ := (isSmallError_def f (proximity f ⊤)).mp hprox
  have hbd : ∃ K ≥ (0 : ℝ),
      ∀ᶠ r in atTop, r ∉ E → characteristic f ⊤ r ≤ K * Real.log r := by
    refine ⟨2 * (max (logCounting f ⊤ 1) 0 + C), by positivity, ?_⟩
    filter_upwards [eventually_ge_atTop (Real.exp 1), hS (1 / 2) (by norm_num)] with r hr hSr hrE
    have hr1 : 1 ≤ r := (Real.one_le_exp zero_le_one).trans hr
    have hlog1 : 1 ≤ Real.log r := by
      simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hr
    have hst := logCounting_sub_le_unintegratedCounting_mul_log_div f zero_lt_one hr1
    rw [div_one] at hst
    have hN : logCounting f ⊤ r ≤ logCounting f ⊤ 1 + C * Real.log r := by
      linarith [mul_le_mul_of_nonneg_right (hC r) (Real.log_nonneg hr1)]
    have hm := hSr hrE
    rw [abs_of_nonneg (proximity_nonneg r)] at hm
    have hchar : characteristic f ⊤ r = proximity f ⊤ r + logCounting f ⊤ r := rfl
    nlinarith [le_max_left (logCounting f ⊤ 1) 0, le_max_right (logCounting f ⊤ 1) 0]
  have hlog_dbl : (fun r : ℝ ↦ Real.log (2 * r)) =O[atTop] Real.log := by
    refine IsBigO.of_bound 2 (eventually_atTop.mpr ⟨2, fun r hr ↦ ?_⟩)
    have hlog2 : Real.log 2 ≤ Real.log r := Real.log_le_log zero_lt_two hr
    rw [Real.norm_of_nonneg (Real.log_nonneg (by linarith)),
      Real.norm_of_nonneg (Real.log_nonneg (by linarith)), Real.log_mul two_ne_zero (by linarith)]
    linarith
  have hO : characteristic f ⊤ =O[atTop] Real.log :=
    isBigO_of_monotone_outside_zeroUpperDensity (characteristic_monotoneOn hf_tr.meromorphic)
      ((eventually_ge_atTop (1 : ℝ)).mono fun _ hr ↦ characteristic_nonneg hr)
      (fun _ hx _ _ hxy ↦ Real.log_le_log hx hxy)
      ((eventually_gt_atTop (1 : ℝ)).mono fun _ hr ↦ Real.log_pos hr) hlog_dbl hE hbd
  exact hf_tr.not_isSmallError_characteristic (IsSmallError.of_isBigO_log hf_tr hO)

private lemma characteristic_isBigO_id_rank_one {f : ℂ → ℂ} (hf_tr : IsTranscendental f)
    (hprox : IsSmallError f (proximity f ⊤)) {ω₀ : ℂ} (hω₀_ne : ω₀ ≠ 0)
    (I : Finset ℂ)
    (hP_cov : ∀ z : ℂ, meromorphicOrderAt f z < 0 →
      ∃ p ∈ I, ∃ k : ℤ, z = p + k • ω₀)
    {M₀ : ℕ} (hM_le : ∀ z : ℂ, poleMultiplicity f z ≤ M₀) :
    ∃ B ≥ (0 : ℝ), ∀ r : ℝ, 1 ≤ r → characteristic f ⊤ r ≤ B * r := by
  classical
  let C₁ : ℝ := ∑ _p ∈ I, (M₀ : ℝ) * (2 / ‖ω₀‖)
  let C₂ : ℝ := ∑ p ∈ I, (M₀ : ℝ) * (2 * ‖p‖ / ‖ω₀‖ + 1)
  have hun_le : ∀ r : ℝ, 0 ≤ r →
      unintegratedCounting f r ≤ C₁ * r + C₂ := fun r hr ↦ by
    let S_r : Finset ℂ := I.biUnion fun p ↦
      (Finset.Icc (-⌊(r + ‖p‖) / ‖ω₀‖⌋) ⌊(r + ‖p‖) / ‖ω₀‖⌋).image
        fun k ↦ p + k • ω₀
    have hsub : {z : ℂ | z ∈ closedBall (0 : ℂ) r ∧ 0 < poleMultiplicity f z} ⊆ S_r := by
      intro z ⟨hz_ball, hz_pm⟩
      obtain ⟨p, hpI, k, rfl⟩ :=
        hP_cov z ((poleMultiplicity_pos_iff hf_tr.meromorphic z).mp hz_pm)
      refine Finset.mem_coe.mpr
        (Finset.mem_biUnion.mpr ⟨p, hpI, Finset.mem_image.mpr ⟨k, ?_, rfl⟩⟩)
      have hknorm : |(k : ℝ)| * ‖ω₀‖ ≤ r + ‖p‖ := by
        have h1 : ‖k • ω₀‖ = |(k : ℝ)| * ‖ω₀‖ := by
          rw [← Int.cast_smul_eq_zsmul ℝ k ω₀, norm_smul, Real.norm_eq_abs]
        have h2 : ‖k • ω₀‖ ≤ ‖p + k • ω₀‖ + ‖p‖ := by
          simpa [add_sub_cancel_left] using norm_sub_le (p + k • ω₀) p
        linarith [mem_closedBall_zero_iff.mp hz_ball]
      have hk_le := abs_le.mp ((le_div_iff₀ (norm_pos_iff.mpr hω₀_ne)).mpr hknorm)
      exact Finset.mem_Icc.mpr ⟨neg_le.mp (Int.le_floor.mpr (by push_cast; linarith [hk_le.1])),
        Int.le_floor.mpr (by linarith [hk_le.2])⟩
    have hun_eq : unintegratedCounting f r = ∑ z ∈ S_r,
        (closedBall (0 : ℂ) r).indicator (fun w ↦ (poleMultiplicity f w : ℝ)) z := by
      rw [unintegratedCounting_def, finsum_mem_eq_sum_of_subset _
        (t := S_r.filter (· ∈ closedBall (0 : ℂ) r))
        (fun z hz ↦ Finset.mem_coe.mpr (Finset.mem_filter.mpr
          ⟨hsub ⟨hz.1, Nat.pos_of_ne_zero (Nat.cast_ne_zero.mp
            (Function.mem_support.mp hz.2))⟩, hz.1⟩))
        (fun z hz ↦ (Finset.mem_filter.mp hz).2), Finset.sum_filter]
      exact Finset.sum_congr rfl fun z _ ↦ by
        by_cases hmem : z ∈ closedBall (0 : ℂ) r <;> simp [hmem]
    rw [hun_eq]
    calc ∑ z ∈ S_r,
          (closedBall (0 : ℂ) r).indicator (fun w ↦ (poleMultiplicity f w : ℝ)) z
        ≤ (S_r.card : ℝ) * (M₀ : ℝ) := by
          rw [← nsmul_eq_mul, ← Finset.sum_const]
          exact Finset.sum_le_sum fun z _ ↦ (Set.indicator_le_self'
            (fun _ _ ↦ Nat.cast_nonneg _) z).trans (Nat.cast_le.mpr (hM_le z))
      _ ≤ (∑ p ∈ I, ((Finset.Icc (-⌊(r + ‖p‖) / ‖ω₀‖⌋)
            ⌊(r + ‖p‖) / ‖ω₀‖⌋).card : ℝ)) * (M₀ : ℝ) := by
          gcongr; exact_mod_cast Finset.card_biUnion_le.trans
            (Finset.sum_le_sum fun p _ ↦ Finset.card_image_le)
      _ ≤ ∑ p ∈ I,
            (M₀ : ℝ) * ((2 / ‖ω₀‖) * r + (2 * ‖p‖ / ‖ω₀‖ + 1)) := by
          rw [Finset.sum_mul]; refine Finset.sum_le_sum fun p _ ↦ ?_; rw [mul_comm _ (M₀ : ℝ)]
          refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
          have hfl_nn : 0 ≤ ⌊(r + ‖p‖) / ‖ω₀‖⌋ :=
            Int.floor_nonneg.mpr (div_nonneg (by positivity) (norm_nonneg _))
          have hcast : ((Finset.Icc (-⌊(r + ‖p‖) / ‖ω₀‖⌋)
                ⌊(r + ‖p‖) / ‖ω₀‖⌋).card : ℝ) =
              2 * (⌊(r + ‖p‖) / ‖ω₀‖⌋ : ℝ) + 1 := by
            rw [Int.card_Icc, show
              ⌊(r + ‖p‖) / ‖ω₀‖⌋ + 1 - -⌊(r + ‖p‖) / ‖ω₀‖⌋ =
                2 * ⌊(r + ‖p‖) / ‖ω₀‖⌋ + 1 by ring]
            exact_mod_cast Int.toNat_of_nonneg
              (by omega : 0 ≤ 2 * ⌊(r + ‖p‖) / ‖ω₀‖⌋ + 1)
          rw [hcast]
          linarith [Int.floor_le ((r + ‖p‖) / ‖ω₀‖),
            show 2 * ((r + ‖p‖) / ‖ω₀‖) + 1 =
              (2 / ‖ω₀‖) * r + (2 * ‖p‖ / ‖ω₀‖ + 1) by ring]
      _ = C₁ * r + C₂ := by
          simp only [C₁, C₂, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, ← mul_assoc]
  let C₃ : ℝ := C₁ + C₂ + max (logCounting f ⊤ 1) 0
  have hC₁_nn : 0 ≤ C₁ := Finset.sum_nonneg fun _ _ ↦ by positivity
  have hC₂_nn : 0 ≤ C₂ := Finset.sum_nonneg fun _ _ ↦ by positivity
  have hN_le : ∀ r : ℝ, 1 ≤ r → logCounting f ⊤ r ≤ C₃ * r := fun r hr ↦ by
    have hst := integral_unintegratedCounting_div_eq_logCounting_sub f zero_lt_one hr
    have hint_le : ∫ t in (1 : ℝ)..r, unintegratedCounting f t / t ≤
        ∫ _t in (1 : ℝ)..r, (C₁ + C₂) := by
      have hint1 : IntervalIntegrable (fun t ↦ unintegratedCounting f t / t) volume 1 r := by
        simpa [div_eq_mul_inv] using ((unintegratedCounting_mono f).monotoneOn
          (uIcc 1 r)).intervalIntegrable.mul_continuousOn
          (ContinuousOn.inv₀ continuousOn_id fun t ht ↦ by
            rw [uIcc_of_le hr] at ht; exact (zero_lt_one.trans_le ht.1).ne')
      refine intervalIntegral.integral_mono_on hr hint1 intervalIntegrable_const fun t ht ↦ ?_
      have ht_pos : 0 < t := zero_lt_one.trans_le ht.1
      rw [div_le_iff₀ ht_pos]
      calc unintegratedCounting f t ≤ C₁ * t + C₂ := hun_le t ht_pos.le
        _ ≤ (C₁ + C₂) * t := by nlinarith [ht.1]
    rw [intervalIntegral.integral_const, smul_eq_mul, hst] at hint_le
    have h1 : (r - 1) * (C₁ + C₂) ≤ r * (C₁ + C₂) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have h2 : logCounting f ⊤ 1 ≤ max (logCounting f ⊤ 1) 0 := le_max_left _ _
    have h3 : max (logCounting f ⊤ 1) 0 ≤ r * max (logCounting f ⊤ 1) 0 :=
      le_mul_of_one_le_left (le_max_right _ _) hr
    nlinarith
  obtain ⟨E, hE, hS⟩ := (isSmallError_def f (proximity f ⊤)).mp hprox
  have hbd : ∃ K ≥ (0 : ℝ),
      ∀ᶠ r in atTop, r ∉ E → characteristic f ⊤ r ≤ K * r := by
    refine ⟨2 * C₃, by positivity, ?_⟩
    filter_upwards [eventually_ge_atTop (1 : ℝ), hS (1 / 2) (by norm_num)] with r hr hSr hrE
    have hm := hSr hrE; rw [abs_of_nonneg (proximity_nonneg r)] at hm
    have hchar : characteristic f ⊤ r = proximity f ⊤ r + logCounting f ⊤ r := rfl
    linarith [hN_le r hr]
  have hid_dbl : (fun r : ℝ ↦ (2 * r : ℝ)) =O[atTop] id :=
    IsBigO.of_bound 2 (Eventually.of_forall fun r ↦ by simp [norm_mul])
  have hO : characteristic f ⊤ =O[atTop] id :=
    isBigO_of_monotone_outside_zeroUpperDensity (characteristic_monotoneOn hf_tr.meromorphic)
      ((eventually_ge_atTop (1 : ℝ)).mono fun _ hr ↦ characteristic_nonneg hr)
      (fun _ _ _ _ hxy ↦ hxy) (eventually_gt_atTop (0 : ℝ)) hid_dbl hE hbd
  obtain ⟨B₀, hB₀_pos, hB₀⟩ := hO.exists_pos
  obtain ⟨R₀, hR₀⟩ := eventually_atTop.mp hB₀.bound
  set R₁ := max R₀ 1; set B := max B₀ (characteristic f ⊤ R₁)
  have hB_nn : 0 ≤ B := hB₀_pos.le.trans (le_max_left _ _)
  refine ⟨B, hB_nn, fun r hr ↦ ?_⟩
  by_cases hrR₁ : R₁ ≤ r
  · have hb := hR₀ r ((le_max_left R₀ 1).trans hrR₁); simp only [id_eq] at hb
    rw [Real.norm_of_nonneg (characteristic_nonneg hr),
      Real.norm_of_nonneg (zero_le_one.trans hr)] at hb
    exact hb.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (zero_le_one.trans hr))
  · exact ((characteristic_monotoneOn hf_tr.meromorphic) (mem_Ioi.mpr (zero_lt_one.trans_le hr))
      (mem_Ioi.mpr (zero_lt_one.trans_le (le_max_right R₀ 1))) (le_of_not_ge hrR₁)).trans
      ((le_max_right B₀ _).trans (le_mul_of_one_le_right hB_nn hr))

private lemma poly_eval_norm_le (Q : ℂ[X]) :
    ∃ C_Q ≥ (1 : ℝ), ∀ w : ℂ, ‖Q.eval w‖ ≤ C_Q * max 1 ‖w‖ ^ Q.natDegree := by
  set C_Q : ℝ := max 1 (∑ i ∈ Q.support, ‖Q.coeff i‖)
  refine ⟨C_Q, le_max_left _ _, fun w ↦ ?_⟩
  rw [Polynomial.eval_eq_sum, Polynomial.sum_def]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ i ∈ Q.support, ‖Q.coeff i * w ^ i‖
      = ∑ i ∈ Q.support, ‖Q.coeff i‖ * ‖w‖ ^ i :=
        Finset.sum_congr rfl fun i _ ↦ by rw [norm_mul, norm_pow]
    _ ≤ ∑ i ∈ Q.support, ‖Q.coeff i‖ * max 1 ‖w‖ ^ Q.natDegree :=
        Finset.sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_left
          ((pow_le_pow_left₀ (norm_nonneg w) (le_max_right 1 ‖w‖) i).trans
            (pow_le_pow_right₀ (le_max_left 1 ‖w‖)
              (Polynomial.le_natDegree_of_mem_supp i hi))) (norm_nonneg _)
    _ = (∑ i ∈ Q.support, ‖Q.coeff i‖) * max 1 ‖w‖ ^ Q.natDegree :=
        (Finset.sum_mul _ _ _).symm
    _ ≤ C_Q * max 1 ‖w‖ ^ Q.natDegree :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

private lemma isExponentialRational_of_periodic_entire_exp_bound {f H : ℂ → ℂ} {Q : ℂ[X]}
    (hQ0 : Q ≠ 0) {a ω₀ : ℂ} (ha_ne : a ≠ 0) (hω₀_ne : ω₀ ≠ 0)
    (haω : a * ω₀ = 2 * Real.pi * Complex.I)
    (hH_diff : Differentiable ℂ H) (hH_per : Function.Periodic H ω₀)
    (hhH : (fun z ↦ Q.eval (Complex.exp (a * z)) * f z) =ᶠ[codiscrete ℂ] H)
    {C_H : ℝ} (hCH_nn : 0 ≤ C_H)
    (hH_exp : ∀ w : ℂ, ‖H w‖ ≤ Real.exp (6 * C_H) * Real.exp (6 * C_H * ‖w‖)) :
    IsExponentialRational f := by
  let H1 : ℂ → ℂ := fun w ↦ H (ω₀ * w)
  have hH1_diff : Differentiable ℂ H1 := hH_diff.comp (differentiable_id.const_mul ω₀)
  have hH1_per : Function.Periodic H1 (1 : ℝ) := fun w ↦ by
    dsimp only [H1]; rw [Complex.ofReal_one, mul_add, mul_one]; exact hH_per (ω₀ * w)
  let G : ℂ → ℂ := Function.Periodic.cuspFunction (1 : ℝ) H1
  have hG_eq : ∀ z : ℂ, G (Complex.exp (a * z)) = H z := fun z ↦ by
    have hq : Complex.exp (a * z) = Function.Periodic.qParam (1 : ℝ) (z / ω₀) := by
      simp only [Function.Periodic.qParam, Complex.ofReal_one, div_one]
      rw [← haω, mul_assoc, mul_div_cancel₀ _ hω₀_ne]
    dsimp only [G]; rw [hq, Function.Periodic.eq_cuspFunction one_ne_zero hH1_per]
    dsimp only [H1]; rw [mul_div_cancel₀ _ hω₀_ne]
  have hG_diff : ∀ q : ℂ, q ≠ 0 → DifferentiableAt ℂ G q := fun q hq ↦ by
    rw [← Function.Periodic.qParam_right_inv one_ne_zero hq]
    exact Function.Periodic.differentiableAt_cuspFunction one_ne_zero hH1_per (hH1_diff _)
  obtain ⟨K, hK⟩ := exists_nat_ge (6 * C_H * ‖ω₀‖ / (2 * Real.pi))
  let C_G : ℝ := Real.exp (6 * C_H) * Real.exp ((K : ℝ) * Real.pi)
  have hCG_pos : 0 < C_G := by positivity
  have hG_bd : ∀ q : ℂ, q ≠ 0 →
      ‖q ^ K * G q‖ ≤ C_G * (1 + ‖q‖ ^ (2 * K)) := fun q hq ↦ by
    have hGq_eq : G q = H (ω₀ * Function.Periodic.invQParam (1 : ℝ) q) :=
      Function.Periodic.cuspFunction_eq_of_ne_zero (1 : ℝ) H1 hq
    have hinv_norm : ‖Function.Periodic.invQParam (1 : ℝ) q‖ ≤
        (|Real.log ‖q‖| + Real.pi) / (2 * Real.pi) := by
      rw [Function.Periodic.invQParam, Complex.ofReal_one, one_div, norm_mul, norm_inv,
        show ‖(2 * (Real.pi : ℂ) * Complex.I)‖ = 2 * Real.pi by simp]
      have hlog_norm : ‖Complex.log q‖ ≤ |Real.log ‖q‖| + Real.pi := by
        calc ‖Complex.log q‖
            = ‖((Complex.log q).re : ℂ) + ((Complex.log q).im : ℂ) * Complex.I‖ := by
              rw [Complex.re_add_im]
          _ ≤ ‖((Complex.log q).re : ℂ)‖ + ‖((Complex.log q).im : ℂ) * Complex.I‖ :=
              norm_add_le _ _
          _ = |(Complex.log q).re| + |(Complex.log q).im| := by
              simp [Complex.norm_real, Real.norm_eq_abs]
          _ ≤ |Real.log ‖q‖| + Real.pi := by
              rw [Complex.log_re, Complex.log_im]; exact add_le_add le_rfl (Complex.abs_arg_le_pi q)
      rw [inv_mul_eq_div]; exact div_le_div_of_nonneg_right hlog_norm (by positivity)
    have hGq_le : ‖G q‖ ≤ C_G * Real.exp ((K : ℝ) * |Real.log ‖q‖|) := by
      have hexp_arg : 6 * C_H * ‖ω₀ * Function.Periodic.invQParam (1 : ℝ) q‖ ≤
          (K : ℝ) * |Real.log ‖q‖| + (K : ℝ) * Real.pi := by
        calc 6 * C_H * ‖ω₀ * Function.Periodic.invQParam (1 : ℝ) q‖
            = (6 * C_H * ‖ω₀‖) * ‖Function.Periodic.invQParam (1 : ℝ) q‖ := by
              rw [norm_mul]; ring
          _ ≤ (6 * C_H * ‖ω₀‖ / (2 * Real.pi)) * (|Real.log ‖q‖| + Real.pi) := by
              have hmul :=
                mul_le_mul_of_nonneg_left hinv_norm (by positivity : 0 ≤ 6 * C_H * ‖ω₀‖)
              linarith [show
                (6 * C_H * ‖ω₀‖) * ((|Real.log ‖q‖| + Real.pi) / (2 * Real.pi)) =
                  (6 * C_H * ‖ω₀‖ / (2 * Real.pi)) * (|Real.log ‖q‖| + Real.pi) by ring]
          _ ≤ (K : ℝ) * |Real.log ‖q‖| + (K : ℝ) * Real.pi := by
              nlinarith [mul_le_mul_of_nonneg_right hK
                (by positivity : 0 ≤ |Real.log ‖q‖| + Real.pi)]
      rw [hGq_eq]
      calc ‖H (ω₀ * Function.Periodic.invQParam (1 : ℝ) q)‖
          ≤ Real.exp (6 * C_H) *
              Real.exp (6 * C_H * ‖ω₀ * Function.Periodic.invQParam (1 : ℝ) q‖) := hH_exp _
        _ ≤ Real.exp (6 * C_H) *
              Real.exp ((K : ℝ) * |Real.log ‖q‖| + (K : ℝ) * Real.pi) :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_arg) (Real.exp_pos _).le
        _ = C_G * Real.exp ((K : ℝ) * |Real.log ‖q‖|) := by
            rw [Real.exp_add]; dsimp only [C_G]; ring
    rw [norm_mul, norm_pow]; have hq_pos : 0 < ‖q‖ := norm_pos_iff.mpr hq
    rcases le_or_gt 1 ‖q‖ with hq1 | hq1
    · rw [abs_of_nonneg (Real.log_nonneg hq1), Real.exp_nat_mul, Real.exp_log hq_pos] at hGq_le
      calc ‖q‖ ^ K * ‖G q‖ ≤ ‖q‖ ^ K * (C_G * ‖q‖ ^ K) :=
            mul_le_mul_of_nonneg_left hGq_le (by positivity)
        _ = C_G * ‖q‖ ^ (2 * K) := by rw [two_mul, pow_add]; ring
        _ ≤ C_G * (1 + ‖q‖ ^ (2 * K)) :=
            mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) hCG_pos.le
    · rw [abs_of_nonpos (Real.log_nonpos hq_pos.le hq1.le), mul_neg, Real.exp_neg,
        Real.exp_nat_mul, Real.exp_log hq_pos] at hGq_le
      calc ‖q‖ ^ K * ‖G q‖ ≤ ‖q‖ ^ K * (C_G * (‖q‖ ^ K)⁻¹) :=
            mul_le_mul_of_nonneg_left hGq_le (by positivity)
        _ = C_G := by field_simp [pow_ne_zero K hq_pos.ne']
        _ ≤ C_G * (1 + ‖q‖ ^ (2 * K)) := by nlinarith [pow_nonneg (norm_nonneg q) (2 * K)]
  let P_fun : ℂ → ℂ := Function.update (fun q ↦ q ^ K * G q) 0
    (limUnder (𝓝[≠] (0 : ℂ)) (fun q ↦ q ^ K * G q))
  have hP_diff_ball : DifferentiableOn ℂ P_fun (ball (0 : ℂ) 1) := by
    refine Complex.differentiableOn_update_limUnder_of_bddAbove (ball_mem_nhds 0 one_pos)
      (fun q hq ↦ ((differentiableAt_id.pow K).mul (hG_diff q hq.2)).differentiableWithinAt)
      ⟨2 * C_G, ?_⟩
    rintro _ ⟨q, ⟨hq_ball, hq_ne⟩, rfl⟩
    calc ‖q ^ K * G q‖ ≤ C_G * (1 + ‖q‖ ^ (2 * K)) := hG_bd q hq_ne
      _ ≤ C_G * (1 + 1 ^ (2 * K)) := mul_le_mul_of_nonneg_left (add_le_add le_rfl
          (pow_le_pow_left₀ (norm_nonneg q) (mem_ball_zero_iff.mp hq_ball).le _)) hCG_pos.le
      _ = 2 * C_G := by norm_num; ring
  have hP_diff : Differentiable ℂ P_fun := fun q ↦ by
    by_cases hq : q = 0
    · subst hq; exact hP_diff_ball.differentiableAt (ball_mem_nhds 0 one_pos)
    · exact ((differentiableAt_id.pow K).mul (hG_diff q hq)).congr_of_eventuallyEq
        ((isOpen_ne.eventually_mem hq).mono fun w hw ↦ Function.update_of_ne hw _ _)
  have hP_bd : ∀ q : ℂ, ‖P_fun q‖ ≤ C_G * (1 + ‖q‖ ^ (2 * K)) := fun q ↦ by
    by_cases hq : q = 0
    · subst hq
      have hc : Continuous (fun w : ℂ ↦ C_G * (1 + ‖w‖ ^ (2 * K))) := by fun_prop
      have hnb : NeBot (𝓝[≠] (0 : ℂ)) := inferInstance
      exact le_of_tendsto_of_tendsto ((hP_diff 0).continuousAt.norm.tendsto.mono_left
          nhdsWithin_le_nhds) (hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
        (eventually_nhdsWithin_of_forall fun w hw ↦ by
          have hw' : w ≠ 0 := Set.mem_compl_singleton_iff.mp hw
          simpa only [P_fun, Function.update_of_ne hw'] using hG_bd w hw')
    · simpa only [P_fun, Function.update_of_ne hq] using hG_bd q hq
  obtain ⟨p, hp⟩ := exists_eq_polynomial_eval_of_norm_le_pow hP_diff hP_bd
  let D : ℂ[X] := X ^ K * Q
  have hD0 : D ≠ 0 := mul_ne_zero (pow_ne_zero K X_ne_zero) hQ0
  let R : RatFunc ℂ := algebraMap ℂ[X] (RatFunc ℂ) p / algebraMap ℂ[X] (RatFunc ℂ) D
  refine ⟨a, R, ha_ne, ?_⟩
  have hnum_denom : R.num * D = p * R.denom := RatFunc.algebraMap_injective ℂ <| by
    simp [map_mul, (div_eq_div_iff (RatFunc.algebraMap_ne_zero (RatFunc.denom_ne_zero R))
      (RatFunc.algebraMap_ne_zero hD0)).mp (by rw [RatFunc.num_div_denom])]
  filter_upwards [hhH, poly_eval_exp_ne_zero_codiscrete hD0 ha_ne,
    poly_eval_exp_ne_zero_codiscrete (RatFunc.denom_ne_zero R) ha_ne] with z hz hDz hRz
  have hP_exp : Complex.exp (a * z) ^ K * H z = p.eval (Complex.exp (a * z)) := by
    calc Complex.exp (a * z) ^ K * H z
        = Complex.exp (a * z) ^ K * G (Complex.exp (a * z)) := by rw [hG_eq z]
      _ = P_fun (Complex.exp (a * z)) := by
          dsimp only [P_fun]; rw [Function.update_of_ne (Complex.exp_ne_zero _)]
      _ = p.eval (Complex.exp (a * z)) := by rw [hp]
  have hH_eq : D.eval (Complex.exp (a * z)) * f z = p.eval (Complex.exp (a * z)) := by
    have hDeval : D.eval (Complex.exp (a * z)) =
        Complex.exp (a * z) ^ K * Q.eval (Complex.exp (a * z)) := by simp [D]
    rw [hDeval, mul_assoc, hz, hP_exp]
  have hR_eval : evalRatFunc R (Complex.exp (a * z)) =
      p.eval (Complex.exp (a * z)) / D.eval (Complex.exp (a * z)) := by
    rw [evalRatFunc_def, div_eq_div_iff hRz hDz]
    simpa [eval_mul] using congr_arg (Polynomial.eval (Complex.exp (a * z))) hnum_denom
  rw [hR_eval, ← hH_eq, mul_div_cancel_left₀ _ hDz]

private lemma isExponentialRational_of_rank_one {f : ℂ → ℂ} (hf_tr : IsTranscendental f)
    (hprox : IsSmallError f (proximity f ⊤)) (hfin : HasFinitePoleLaurentTypes f)
    {ω₀ : ℂ} (hω₀_ne : ω₀ ≠ 0) (hω₀_mem : ω₀ ∈ periodSet f)
    (hrank1 : ∀ ω ∈ periodSet f, ∃ k : ℤ, ω = k • ω₀) :
    IsExponentialRational f := by
  classical
  let F : Finset (Filter.Germ (𝓝[≠] (0 : ℂ)) ℂ) := hfin.toFinset
  choose rep _ hrep_eq using fun g : F ↦ hfin.mem_toFinset.mp g.2
  let I : Finset ℂ := F.attach.image rep
  have hP_cov : ∀ z : ℂ, meromorphicOrderAt f z < 0 →
      ∃ p ∈ I, ∃ k : ℤ, z = p + k • ω₀ := by
    intro z hz
    have hmem : poleLaurentGerm f z ∈ F := hfin.mem_toFinset.mpr ⟨z, hz, rfl⟩
    let p : ℂ := rep ⟨poleLaurentGerm f z, hmem⟩
    have hgerm : poleLaurentGerm f z = poleLaurentGerm f p :=
      (hrep_eq ⟨poleLaurentGerm f z, hmem⟩).symm
    obtain ⟨k, hk⟩ := hrank1 (z - p)
      (mem_periodSet_of_poleLaurentGerm_eq hf_tr.meromorphic hgerm.symm)
    exact ⟨p,
      Finset.mem_image.mpr ⟨⟨poleLaurentGerm f z, hmem⟩, Finset.mem_attach _ _, rfl⟩,
      k, by linear_combination hk⟩
  let M₀ : ℕ := I.sup (poleMultiplicity f)
  have hM_le : ∀ z : ℂ, poleMultiplicity f z ≤ M₀ := fun z ↦ by
    by_cases hz : meromorphicOrderAt f z < 0
    · obtain ⟨p, hpI, k, rfl⟩ := hP_cov z hz
      rw [show poleMultiplicity f (p + k • ω₀) = poleMultiplicity f p by
        rw [← poleMultiplicity_shift f (k • ω₀) p]
        exact poleMultiplicity_eq_of_codiscrete (meromorphic_comp_add hf_tr.meromorphic _)
          hf_tr.meromorphic (zsmul_mem_periodSet hω₀_mem k) p]
      exact Finset.le_sup hpI
    · have hpm0 : poleMultiplicity f z = 0 := by
        by_contra hne0
        exact hz ((poleMultiplicity_pos_iff hf_tr.meromorphic z).mp (Nat.pos_of_ne_zero hne0))
      rw [hpm0]; exact Nat.zero_le _
  obtain ⟨B, hB_nn, hB⟩ :=
    characteristic_isBigO_id_rank_one hf_tr hprox hω₀_ne I hP_cov hM_le
  let a : ℂ := 2 * Real.pi * Complex.I / ω₀
  have ha_ne : a ≠ 0 := div_ne_zero Complex.two_pi_I_ne_zero hω₀_ne
  have haω : a * ω₀ = 2 * Real.pi * Complex.I := div_mul_cancel₀ _ hω₀_ne
  have hexp_shift : ∀ (z : ℂ) (k : ℤ),
      Complex.exp (a * (z + k • ω₀)) = Complex.exp (a * z) := by
    intro z k
    have hmul : a * (z + k • ω₀) = a * z + (k : ℂ) * (2 * Real.pi * Complex.I) := by
      rw [← Int.cast_smul_eq_zsmul ℂ k ω₀, smul_eq_mul]; linear_combination (k : ℂ) * haω
    rw [hmul, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  let Q : ℂ[X] := ∏ p ∈ I, (X - C (Complex.exp (a * p))) ^ M₀
  have hQ0 : Q ≠ 0 := Finset.prod_ne_zero_iff.mpr fun p _ ↦
    pow_ne_zero _ (Polynomial.X_sub_C_ne_zero _)
  have hQ_eval : ∀ w : ℂ, Q.eval w = ∏ p ∈ I, (w - Complex.exp (a * p)) ^ M₀ :=
    fun w ↦ by simp [Q, eval_prod, eval_pow]
  have hexp_diff : Differentiable ℂ (fun z : ℂ ↦ Complex.exp (a * z)) :=
    Complex.differentiable_exp.comp (differentiable_id.const_mul a)
  have hQ_diff : Differentiable ℂ (fun z : ℂ ↦ Q.eval (Complex.exp (a * z))) :=
    Q.differentiable.comp hexp_diff
  let h : ℂ → ℂ := fun z ↦ Q.eval (Complex.exp (a * z)) * f z
  have hh_mer : Meromorphic h :=
    Meromorphic.fun_mul (fun z ↦ (hQ_diff.analyticAt z).meromorphicAt) hf_tr.meromorphic
  have hh_nonneg : ∀ z : ℂ, 0 ≤ meromorphicOrderAt h z := fun z ↦ by
    rw [fun_meromorphicOrderAt_mul ((hQ_diff.analyticAt z).meromorphicAt) (hf_tr.meromorphic z)]
    by_cases hz : meromorphicOrderAt f z < 0
    · obtain ⟨p, hpI, k, rfl⟩ := hP_cov z hz
      have hfac_ord : (M₀ : WithTop ℤ) ≤
          meromorphicOrderAt (fun w ↦ Q.eval (Complex.exp (a * w))) (p + k • ω₀) := by
        let q_rem : ℂ → ℂ :=
          fun w ↦ ∏ q ∈ I.erase p, (Complex.exp (a * w) - Complex.exp (a * q)) ^ M₀
        have hQ_split : (fun w ↦ Q.eval (Complex.exp (a * w))) = fun w ↦
            (Complex.exp (a * w) - Complex.exp (a * p)) ^ M₀ * q_rem w :=
          funext fun w ↦ by rw [hQ_eval, ← Finset.mul_prod_erase I _ hpI]
        have han1 : AnalyticAt ℂ (fun w ↦ Complex.exp (a * w) - Complex.exp (a * p))
            (p + k • ω₀) := (hexp_diff.analyticAt _).sub analyticAt_const
        have han2 : AnalyticAt ℂ q_rem (p + k • ω₀) :=
          Finset.analyticAt_fun_prod _ fun q _ ↦
            ((hexp_diff.analyticAt _).sub analyticAt_const).pow _
        have hmul := fun_meromorphicOrderAt_mul
          (f := fun w ↦ (Complex.exp (a * w) - Complex.exp (a * p)) ^ M₀) (g := q_rem)
          ((han1.pow M₀).meromorphicAt) han2.meromorphicAt
        rw [hQ_split, hmul]
        have h1 := natCast_le_meromorphicOrderAt_pow_of_eq_zero han1
          (by rw [hexp_shift p k, sub_self]) M₀
        simpa using add_le_add h1 han2.meromorphicOrderAt_nonneg
      have hf_ord : (-(M₀ : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt f (p + k • ω₀) :=
        (by exact_mod_cast Int.neg_le_neg (Int.ofNat_le.mpr (hM_le (p + k • ω₀))) :
          (-(M₀ : ℤ) : WithTop ℤ) ≤ -(poleMultiplicity f (p + k • ω₀) : ℤ)).trans
          (neg_poleMultiplicity_le_meromorphicOrderAt hf_tr.meromorphic _)
      calc (0 : WithTop ℤ) = (M₀ : WithTop ℤ) + -(M₀ : ℤ) := by norm_cast; ring
        _ ≤ meromorphicOrderAt (fun w ↦ Q.eval (Complex.exp (a * w))) (p + k • ω₀) +
            meromorphicOrderAt f (p + k • ω₀) := add_le_add hfac_ord hf_ord
    · exact add_nonneg (hQ_diff.analyticAt z).meromorphicOrderAt_nonneg (not_lt.mp hz)
  obtain ⟨H, hH_diff, hhH⟩ :=
    exists_differentiable_eventuallyEq_codiscrete_of_order_nonneg hh_mer hh_nonneg
  have hH_per : Function.Periodic H ω₀ := fun z ↦ by
    have hcod_h : (fun w ↦ h (w + ω₀)) =ᶠ[codiscrete ℂ] h := by
      filter_upwards [hω₀_mem] with w hw
      have he : Complex.exp (a * (w + ω₀)) = Complex.exp (a * w) := by simpa using hexp_shift w 1
      dsimp only [h]; rw [he, hw]
    have hnhds : (fun w ↦ H (w + ω₀)) =ᶠ[𝓝[≠] z] H :=
      mem_codiscrete_iff_forall_mem_nhdsNE.mp
        ((eventuallyEq_codiscrete_comp_add hhH.symm ω₀).trans (hcod_h.trans hhH)) z
    exact tendsto_nhds_unique
      (((hH_diff (z + ω₀)).comp z
        (differentiableAt_id.add_const ω₀)).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      ((hH_diff z).continuousAt.tendsto.mono_left nhdsWithin_le_nhds |>.congr'
        (EventuallyEq.symm hnhds))
  obtain ⟨C_Q, _, hQ_bd⟩ := poly_eval_norm_le Q
  let C_H : ℝ := posLog C_Q + (Q.natDegree : ℝ) * ‖a‖ + B
  have hCH_nn : 0 ≤ C_H := add_nonneg (add_nonneg posLog_nonneg (by positivity)) hB_nn
  have hH_char : ∀ r : ℝ, 1 ≤ r → characteristic H ⊤ r ≤ C_H * r := fun r hr ↦ by
    have hr_pos : 0 < r := zero_lt_one.trans_le hr
    have hQ_char : characteristic (fun z ↦ Q.eval (Complex.exp (a * z))) ⊤ r ≤
        (posLog C_Q + (Q.natDegree : ℝ) * ‖a‖) * r := by
      rw [characteristic_top_eq_proximity_of_differentiable hQ_diff r, proximity_top]
      have hQ_mer : Meromorphic (fun z ↦ Q.eval (Complex.exp (a * z))) :=
        fun z ↦ (hQ_diff.analyticAt z).meromorphicAt
      have hmono := circleAverage_mono hQ_mer.meromorphicOn.circleIntegrable_posLog_norm
        (circleIntegrable_const (posLog C_Q + (Q.natDegree : ℝ) * ‖a‖ * r) 0 r)
        fun z hz ↦ by
        rw [mem_sphere_zero_iff_norm, abs_of_pos hr_pos] at hz
        have hexp_le : max 1 ‖Complex.exp (a * z)‖ ≤ Real.exp (‖a‖ * r) := by
          refine max_le (Real.one_le_exp (by positivity)) ?_
          rw [Complex.norm_exp, Real.exp_le_exp]
          calc (a * z).re ≤ ‖a * z‖ := Complex.re_le_norm _
            _ = ‖a‖ * r := by rw [norm_mul, hz]
        have hnorm_le : ‖Q.eval (Complex.exp (a * z))‖ ≤
            C_Q * Real.exp ((Q.natDegree : ℝ) * ‖a‖ * r) := by
          calc ‖Q.eval (Complex.exp (a * z))‖
              ≤ C_Q * max 1 ‖Complex.exp (a * z)‖ ^ Q.natDegree := hQ_bd _
            _ ≤ C_Q * Real.exp (‖a‖ * r) ^ Q.natDegree := mul_le_mul_of_nonneg_left
                (pow_le_pow_left₀ (by positivity) hexp_le _) (by positivity)
            _ = C_Q * Real.exp ((Q.natDegree : ℝ) * ‖a‖ * r) := by
                rw [← Real.exp_nat_mul]; ring_nf
        have hpl_exp : posLog (Real.exp ((Q.natDegree : ℝ) * ‖a‖ * r)) =
            (Q.natDegree : ℝ) * ‖a‖ * r := by
          rw [posLog_eq_log (by
            rw [abs_of_nonneg (Real.exp_pos _).le]; exact Real.one_le_exp (by positivity)),
            Real.log_exp]
        exact (posLog_le_posLog (neg_one_lt_zero.le.trans (norm_nonneg _)) hnorm_le).trans
          (posLog_mul.trans (by rw [hpl_exp]))
      rw [circleAverage_const] at hmono
      linarith [le_mul_of_one_le_right (posLog_nonneg (x := C_Q)) hr]
    rw [characteristic_congr_codiscrete hhH.symm hr_pos.ne']
    calc characteristic h ⊤ r
        ≤ characteristic (fun z ↦ Q.eval (Complex.exp (a * z))) ⊤ r +
            characteristic f ⊤ r :=
          characteristic_mul_top_le_add (fun z ↦ (hQ_diff.analyticAt z).meromorphicAt)
            hf_tr.meromorphic hr
      _ ≤ (posLog C_Q + (Q.natDegree : ℝ) * ‖a‖) * r + B * r := add_le_add hQ_char (hB r hr)
      _ = C_H * r := by ring
  have hH_exp : ∀ w : ℂ,
      ‖H w‖ ≤ Real.exp (6 * C_H) * Real.exp (6 * C_H * ‖w‖) := fun w ↦ by
    let R : ℝ := 2 * max ‖w‖ 1
    have hR1 : 1 ≤ R := by linarith [le_max_right ‖w‖ 1]
    have hwR : ‖w‖ < R := by linarith [le_max_left ‖w‖ 1, le_max_right ‖w‖ 1]
    have hratio : (R + ‖w‖) / (R - ‖w‖) ≤ 3 := by
      rw [div_le_iff₀ (sub_pos.mpr hwR)]; linarith [le_max_left ‖w‖ 1]
    have hpl_le : posLog ‖H w‖ ≤ 6 * C_H + 6 * C_H * ‖w‖ := by
      calc posLog ‖H w‖ ≤ (R + ‖w‖) / (R - ‖w‖) * characteristic H ⊤ R :=
            posLog_norm_le_characteristic_of_differentiable hH_diff w hwR
        _ ≤ 3 * characteristic H ⊤ R :=
            mul_le_mul_of_nonneg_right hratio (characteristic_nonneg hR1)
        _ ≤ 3 * (C_H * R) := mul_le_mul_of_nonneg_left (hH_char R hR1) (by norm_num)
        _ ≤ 6 * C_H + 6 * C_H * ‖w‖ := by
            dsimp only [R]; nlinarith [le_max_left ‖w‖ 1, le_max_right ‖w‖ 1, max_le
              (by linarith : ‖w‖ ≤ ‖w‖ + 1)
              (by linarith [norm_nonneg w] : (1 : ℝ) ≤ ‖w‖ + 1)]
    rcases le_or_gt ‖H w‖ 1 with hle1 | hgt1
    · calc ‖H w‖ ≤ 1 := hle1
        _ = Real.exp 0 := Real.exp_zero.symm
        _ ≤ Real.exp (6 * C_H + 6 * C_H * ‖w‖) := Real.exp_le_exp.mpr (by positivity)
        _ = Real.exp (6 * C_H) * Real.exp (6 * C_H * ‖w‖) := Real.exp_add _ _
    · rw [posLog_eq_log (by rw [abs_of_nonneg (norm_nonneg _)]; exact hgt1.le)] at hpl_le
      calc ‖H w‖ = Real.exp (Real.log ‖H w‖) := (Real.exp_log (zero_lt_one.trans hgt1)).symm
        _ ≤ Real.exp (6 * C_H + 6 * C_H * ‖w‖) := Real.exp_le_exp.mpr hpl_le
        _ = Real.exp (6 * C_H) * Real.exp (6 * C_H * ‖w‖) := Real.exp_add _ _
  exact isExponentialRational_of_periodic_entire_exp_bound hQ0 ha_ne hω₀_ne haω hH_diff hH_per
    hhH hCH_nn hH_exp

/-- **Eremenko's (1982) Class-`W` theorem**: every meromorphic function `f : ℂ → ℂ` whose pole
proximity satisfies `m(r, f) = S(r, f)` (`IsSmallError f (proximity f ⊤)`) and whose poles have
only finitely many distinct principal-part germs (`HasFinitePoleLaurentTypes f`) belongs to
Class `W` (`IsRationalFunction f ∨ IsExponentialRational f ∨ IsElliptic f`). -/
theorem inClassW_of_proximity_isSmallError_of_hasFinitePoleLaurentTypes {f : ℂ → ℂ}
    (hf : Meromorphic f) (hprox : IsSmallError f (proximity f ⊤))
    (hfin : HasFinitePoleLaurentTypes f) : InClassW f := by
  by_cases htr : IsTranscendental f
  · have hinf : {z : ℂ | meromorphicOrderAt f z < 0}.Infinite :=
      not_finite_poles_of_transcendental_proximity_isSmallError htr hprox
    have hnot_inj : ¬ Set.InjOn (poleLaurentGerm f) {z : ℂ | meromorphicOrderAt f z < 0} :=
      fun hinj ↦ hinf (Set.Finite.of_finite_image hfin hinj)
    rw [Set.InjOn] at hnot_inj; push Not at hnot_inj
    obtain ⟨z₁, _, z₂, _, hgerm, hne⟩ := hnot_inj
    have hω₁_ne : z₂ - z₁ ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
    have hω₁_mem : z₂ - z₁ ∈ periodSet f := mem_periodSet_of_poleLaurentGerm_eq hf hgerm
    rcases periodSet_rank_one_or_two hf htr.not_eventuallyEq_codiscrete_const
        hω₁_mem hω₁_ne with
      ⟨ω₀, hω₀_mem, hω₀_ne, hrank1⟩ | ⟨ω₀, ω₂, hω₀_mem, hω₂_mem, hli⟩
    · exact (isExponentialRational_of_rank_one htr hprox hfin hω₀_ne hω₀_mem hrank1).inClassW
    · exact IsElliptic.inClassW ⟨hf, ω₀, ω₂, hli, hω₀_mem, hω₂_mem⟩
  · exact (isRationalFunction_of_not_isTranscendental hf htr).inClassW

end EremenkoClassW

end ValueDistribution
