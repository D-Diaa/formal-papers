module

public import PaperLib.Optimization.SONC.CircuitMarkov
public import PaperLib.Optimization.SONC.PNPoly
public import PaperLib.Optimization.SONC.RatSOBS
public import Mathlib.Data.List.TFAE

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Rational-Exponent Sums of Binomial Squares (SOBS) and Circuit Characterization

This module completes the rational-exponent sum of binomial squares (SOBS) characterization
for nonnegative circuit polynomials and sums of nonnegative circuits (`Optimization.SONC.soncCone`),
building on `RatSOBS`, `PNPoly`, and `CircuitMarkov`:

- `Optimization.SONC.circuitPoly_sobs_equiv` and
  `Optimization.SONC.circuitPoly_sobs_equiv_of_pos_d`: equivalence of nonnegativity, rational
  SOBS with trellis remainder, and `2 × 2` PSD quadratic forms for single circuit polynomials.
- `Optimization.SONC.mem_soncCone_iff_sobs` and
  `Optimization.SONC.IsPNPoly.mem_soncCone_iff_sobs`: global per-circuit SOBS characterization
  of `soncCone σ` (for odd-denominator and arbitrary rational mediated sets respectively).
- `Optimization.SONC.mem_soncCone_imp_isRationalSOBS`: every `f ∈ soncCone σ` lifts to
  `IsRationalSOBS`.
- `Optimization.SONC.motzkin_three_square_sobs` and
  `Optimization.SONC.motzkin_five_square_sobs`: concrete Motzkin polynomial benchmarks.

## Main declarations

- `Optimization.SONC.circuitPoly_sobs_equiv`,
  `Optimization.SONC.circuitPoly_sobs_equiv_of_pos_d`.
- `Optimization.SONC.mem_soncCone_iff_sobs`,
  `Optimization.SONC.IsPNPoly.mem_soncCone_iff_sobs`,
  `Optimization.SONC.mem_soncCone_imp_isRationalSOBS`.
- `Optimization.SONC.motzkin_three_square_sobs`, `Optimization.SONC.motzkin_isRationalSOBS`,
  `Optimization.SONC.motzkin_five_square_sobs`.
-/

@[expose] public section

open Finset
open scoped BigOperators

namespace Optimization.SONC

open MvPolynomial

/-! ### Circuit SOBS equivalence and SONC-to-SOBS theorem -/

section CircuitSOBS

variable {σ : Type*}

private lemma eval_nonneg_of_pos_of_pos_d {T : Finset (σ →₀ ℕ)} {β : σ →₀ ℕ}
    {c : (σ →₀ ℕ) → ℝ} {d : ℝ} (hT : IsProperCircuitSupport T β) (hd : 0 ≤ d)
    (hpos_eval : ∀ x : σ → ℝ, (∀ i, 0 < x i) → 0 ≤ eval x (circuitPoly c T d β)) :
    ∀ x : σ → ℝ, 0 ≤ eval x (circuitPoly c T d β) := by
  classical
  have hnn_eval : ∀ x : σ → ℝ, (∀ i, 0 ≤ x i) → 0 ≤ eval x (circuitPoly c T d β) := by
    intro x hx
    let x_eps : ℝ → σ → ℝ := fun t i ↦ if x i = 0 then t else x i
    have hcont_mon : ∀ s : Finset σ, ∀ (γ : σ →₀ ℕ),
        Continuous (fun t : ℝ ↦ ∏ i ∈ s, x_eps t i ^ γ i) := by
      intro s γ
      induction s using Finset.induction_on with
      | empty => simp only [Finset.prod_empty]; exact continuous_const
      | @insert i s hi ih =>
        simp_rw [Finset.prod_insert hi]
        refine Continuous.mul ?_ ih
        dsimp only [x_eps]
        by_cases hxi : x i = 0
        · simp [hxi]; continuity
        · simp only [hxi, ite_false]; exact continuous_const
    have hcont_sum : ∀ s : Finset (σ →₀ ℕ),
        Continuous (fun t : ℝ ↦ ∑ α ∈ s, c α * eval (x_eps t) (monomial α 1)) := by
      intro s
      simp_rw [eval_monomial, one_mul, Finsupp.prod]
      induction s using Finset.induction_on with
      | empty => simp only [Finset.sum_empty]; exact continuous_const
      | @insert α s hα ih =>
        simp_rw [Finset.sum_insert hα]
        exact (continuous_const.mul (hcont_mon α.support α)).add ih
    have hcont : Continuous (fun t : ℝ ↦ eval (x_eps t) (circuitPoly c T d β)) := by
      simp_rw [circuitPoly_def, eval_sub, eval_sum, eval_mul, eval_C]
      refine Continuous.sub (hcont_sum T) ?_
      simp_rw [eval_monomial, one_mul, Finsupp.prod]
      exact continuous_const.mul (hcont_mon β.support β)
    have hx0 : x_eps 0 = x := funext fun i ↦ by dsimp only [x_eps]; split_ifs with h <;> simp [h]
    rw [← hx0]
    exact ge_of_tendsto (hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      (eventually_nhdsWithin_of_forall fun t (ht : t ∈ Set.Ioi (0 : ℝ)) ↦
        hpos_eval (x_eps t) fun i ↦ by
          dsimp only [x_eps]; split_ifs with h
          · exact ht
          · exact lt_of_le_of_ne (hx i) (Ne.symm h))
  intro x
  have hle := hnn_eval (fun i ↦ |x i|) (fun i ↦ abs_nonneg (x i))
  rw [circuitPoly_def, eval_sub, eval_sum, eval_mul, eval_C] at hle ⊢
  have heven_eq : ∑ α ∈ T, eval (fun i ↦ |x i|) (C (c α) * monomial α 1) =
      ∑ α ∈ T, eval x (C (c α) * monomial α 1) :=
    Finset.sum_congr rfl fun α hα ↦ by
      simp only [eval_mul, eval_C]
      rw [eval_monomial_one_abs_of_even (hT.1.1.1 α hα) x]
  have hβ_abs : eval (fun i ↦ |x i|) (monomial β 1) = |eval x (monomial β 1)| := by
    simp only [eval_monomial, one_mul, Finsupp.prod, Finset.abs_prod, abs_pow]
  rw [heven_eq, hβ_abs] at hle
  have hβ_le : d * eval x (monomial β 1) ≤ d * |eval x (monomial β 1)| :=
    mul_le_mul_of_nonneg_left (le_abs_self _) hd
  linarith

private lemma circuitPoly_eval_nonneg_of_ratQuad [DecidableEq σ]
    {T : Finset (σ →₀ ℕ)} {β : σ →₀ ℕ} {c : (σ →₀ ℕ) → ℝ} {d : ℝ}
    (hT : IsProperCircuitSupport T β) (hd : 0 ≤ d)
    {M : Finset (σ →₀ ℚ)} {v w : (σ →₀ ℚ) → (σ →₀ ℚ)}
    (Q : (σ →₀ ℚ) → Matrix.SymmFrobenius (Fin 2))
    (hQ : ∀ u ∈ M \ T.image natVecToRat, Q u ∈ ProperCone.psdCone (Fin 2))
    (hf : mvToRatPoly (circuitPoly c T d β) =
      ∑ u ∈ M \ T.image natVecToRat,
        ratQuadraticForm (Q u) ((1 / 2 : ℚ) • v u) ((1 / 2 : ℚ) • w u)) :
    ∀ x : σ → ℝ, 0 ≤ eval x (circuitPoly c T d β) :=
  eval_nonneg_of_pos_of_pos_d hT hd fun x hx ↦ by
    rw [← evalRatSum_mvToRatPoly, hf, evalRatSum_sum]
    refine Finset.sum_nonneg fun u hu ↦ ?_
    obtain ⟨a₁, b₁, a₂, b₂, hQeq⟩ :=
      ratQuadraticForm_eq_add_ratBinomSq_of_mem_psdCone (hQ u hu) ((1 / 2 : ℚ) • v u)
        ((1 / 2 : ℚ) • w u)
    rw [hQeq, evalRatSum_add, evalRatSum_ratBinomSq hx, evalRatSum_ratBinomSq hx]
    positivity

private lemma oddMedSet_avoid_and_scale [DecidableEq σ] {T : Finset (σ →₀ ℕ)} {β : σ →₀ ℕ}
    {M : Finset (σ →₀ ℚ)} {v w : (σ →₀ ℚ) → (σ →₀ ℚ)} {r : ℕ} (hr : Odd r)
    (hmed : ∀ u ∈ M \ T.image natVecToRat,
      v u ∈ M ∧ w u ∈ M ∧ v u ≠ w u ∧ (2 : ℚ) • u = v u + w u)
    (heven : ∀ u ∈ M, u ≠ natVecToRat β → ∀ i, ∃ k : ℕ, (r : ℚ) * u i = 2 * k) :
    (¬EvenExponent β → ∀ u ∈ M \ T.image natVecToRat,
      v u ≠ natVecToRat β ∧ w u ≠ natVecToRat β) ∧
    (∀ u ∈ M \ T.image natVecToRat,
      (∃ γ' : σ →₀ ℕ, (r : ℚ) • ((1 / 2 : ℚ) • v u) = natVecToRat γ') ∧
      (∃ δ' : σ →₀ ℕ, (r : ℚ) • ((1 / 2 : ℚ) • w u) = natVecToRat δ')) := by
  have havoid : ¬EvenExponent β → ∀ u ∈ M \ T.image natVecToRat,
      v u ≠ natVecToRat β ∧ w u ≠ natVecToRat β := by
    intro hβodd u hu
    simp only [evenExponent_iff, not_forall] at hβodd
    obtain ⟨i₀, hi₀⟩ := hβodd
    have hpar_2u : ∃ k : ℕ, (r : ℚ) * ((2 : ℚ) • u) i₀ = 2 * k := by
      by_cases huβ : u = natVecToRat β
      · subst huβ; refine ⟨r * β i₀, ?_⟩; simp [natVecToRat_apply]; ring
      · obtain ⟨k, hk⟩ := heven u (Finset.mem_sdiff.mp hu).1 huβ i₀
        refine ⟨2 * k, ?_⟩
        calc (r : ℚ) * ((2 : ℚ) • u) i₀ = 2 * ((r : ℚ) * u i₀) := by simp; ring
          _ = 2 * (2 * k) := by rw [hk]
          _ = 2 * ((2 * k : ℕ) : ℚ) := by push_cast; ring
    have hodd_rβ : Odd (r * β i₀) := hr.mul (Nat.not_even_iff_odd.mp hi₀)
    have hne_side : ∀ (p q : σ →₀ ℚ), p ∈ M → q ∈ M → p ≠ q →
        (2 : ℚ) • u = p + q → p ≠ natVecToRat β := by
      intro p q _ hqM hpq heq hpβ
      have hq_ne : q ≠ natVecToRat β := fun h ↦ hpq (hpβ.trans h.symm)
      obtain ⟨k₂, hk₂⟩ := heven q hqM hq_ne i₀
      obtain ⟨ku, hku⟩ := hpar_2u
      have hsum_q : (r : ℚ) * ((2 : ℚ) • u) i₀ = (r : ℚ) * p i₀ + (r : ℚ) * q i₀ := by
        rw [heq]; simp; ring
      rw [hku, hpβ, natVecToRat_apply, hk₂] at hsum_q
      have heq_nat : 2 * ku = r * β i₀ + 2 * k₂ := by exact_mod_cast hsum_q
      obtain ⟨m, hm⟩ := hodd_rβ
      omega
    have hm := hmed u hu
    exact ⟨hne_side (v u) (w u) hm.1 hm.2.1 hm.2.2.1 hm.2.2.2,
      hne_side (w u) (v u) hm.2.1 hm.1 hm.2.2.1.symm (add_comm (v u) (w u) ▸ hm.2.2.2)⟩
  refine ⟨havoid, fun u hu ↦ ?_⟩
  have hside : ∀ p : σ →₀ ℚ, p ∈ M → (¬EvenExponent β → p ≠ natVecToRat β) →
      ∃ γ' : σ →₀ ℕ, (r : ℚ) • ((1 / 2 : ℚ) • p) = natVecToRat γ' := fun p hpM hpne ↦ by
    have hev_p : ∀ i, ∃ k : ℕ, (r : ℚ) * p i = 2 * k := fun i ↦ by
      by_cases hpβ : p = natVecToRat β
      · have hβev : EvenExponent β := by_contra fun hnot ↦ hpne hnot hpβ
        obtain ⟨k, hk⟩ := even_iff_two_dvd.mp (hβev i)
        refine ⟨r * k, ?_⟩
        rw [hpβ, natVecToRat_apply, hk]; push_cast; ring
      · exact heven p hpM hpβ i
    choose k hk using hev_p
    have hk0 : ∀ i, i ∉ p.support → k i = 0 := fun i hi ↦ by
      have h0 := hk i
      rw [Finsupp.notMem_support_iff.mp hi, mul_zero] at h0
      exact_mod_cast (by linarith : (k i : ℚ) = 0)
    refine ⟨Finsupp.onFinset p.support k (fun i hi ↦ by
      by_contra hnot; exact hi (hk0 i hnot)), ?_⟩
    ext i
    simp only [Finsupp.smul_apply, smul_eq_mul, natVecToRat_apply, Finsupp.onFinset_apply]
    have hki := hk i
    calc (r : ℚ) * ((1 / 2 : ℚ) * p i) = ((r : ℚ) * p i) / 2 := by ring
      _ = (2 * (k i : ℚ)) / 2 := by rw [hki]
      _ = (k i : ℚ) := by ring
  have hm := hmed u hu
  exact ⟨hside (v u) hm.1 (fun h ↦ (havoid h u hu).1),
    hside (w u) hm.2.1 (fun h ↦ (havoid h u hu).2)⟩

/-- Equivalence of nonnegativity, rational SOBS with trellis remainder, and `2 × 2` PSD quadratic
forms for single circuit polynomials over odd-denominator rational mediated sets. -/
theorem circuitPoly_sobs_equiv [DecidableEq σ]
    {T : Finset (σ →₀ ℕ)} {β : σ →₀ ℕ} {c : (σ →₀ ℕ) → ℝ} {d : ℝ}
    (hT : IsProperCircuitSupport T β) (hc : ∀ α ∈ T, 0 < c α)
    (hcond : ¬EvenExponent β ∨ 0 ≤ d)
    {M : Finset (σ →₀ ℚ)} {v w : (σ →₀ ℚ) → (σ →₀ ℚ)} {r : ℕ}
    (hr : 0 < r ∧ Odd r)
    (hsub : T.image natVecToRat ⊆ M) (hβM : natVecToRat β ∈ M)
    (hmed : ∀ u ∈ M \ T.image natVecToRat,
      v u ∈ M ∧ w u ∈ M ∧ v u ≠ w u ∧ (2 : ℚ) • u = v u + w u)
    (heven : ∀ u ∈ M, u ≠ natVecToRat β → ∀ i, ∃ k : ℕ, (r : ℚ) * u i = 2 * k) :
    List.TFAE [
      ∀ x : σ → ℝ, 0 ≤ eval x (circuitPoly c T d β),
      ∃ (a b : (σ →₀ ℚ) → ℝ) (e : (σ →₀ ℕ) → ℝ),
        (∀ α ∈ T, 0 ≤ e α) ∧
        mvToRatPoly (circuitPoly c T d β) =
          (∑ u ∈ M \ T.image natVecToRat,
            ratBinomSq (a u) (b u) ((1 / 2 : ℚ) • v u) ((1 / 2 : ℚ) • w u)) +
          ∑ α ∈ T, AddMonoidAlgebra.single (natVecToRat α) (e α),
      ∃ Q : (σ →₀ ℚ) → Matrix.SymmFrobenius (Fin 2),
        (∀ u ∈ M \ T.image natVecToRat, Q u ∈ ProperCone.psdCone (Fin 2)) ∧
        mvToRatPoly (circuitPoly c T d β) =
          ∑ u ∈ M \ T.image natVecToRat,
            ratQuadraticForm (Q u) ((1 / 2 : ℚ) • v u) ((1 / 2 : ℚ) • w u)
    ] := by
  let S := M \ T.image natVecToRat
  obtain ⟨havoid_odd, hnat_vw⟩ := oddMedSet_avoid_and_scale hr.2 hmed heven
  have havoid : d < 0 → ∀ u ∈ S, v u ≠ natVecToRat β ∧ w u ≠ natVecToRat β :=
    fun hd ↦ havoid_odd (hcond.resolve_right (not_le.mpr hd))
  have h12 : (∀ x : σ → ℝ, 0 ≤ eval x (circuitPoly c T d β)) →
      ∃ (a b : (σ →₀ ℚ) → ℝ) (e : (σ →₀ ℕ) → ℝ),
        (∀ α ∈ T, 0 ≤ e α) ∧
        mvToRatPoly (circuitPoly c T d β) =
          (∑ u ∈ S, ratBinomSq (a u) (b u) ((1 / 2 : ℚ) • v u) ((1 / 2 : ℚ) • w u)) +
          ∑ α ∈ T, AddMonoidAlgebra.single (natVecToRat α) (e α) :=
    fun h ↦ (circuitPoly_sobs_equiv_forward hT hc h hcond hsub hβM hmed havoid).1
  have h23 : (∃ (a b : (σ →₀ ℚ) → ℝ) (e : (σ →₀ ℕ) → ℝ),
        (∀ α ∈ T, 0 ≤ e α) ∧
        mvToRatPoly (circuitPoly c T d β) =
          (∑ u ∈ S, ratBinomSq (a u) (b u) ((1 / 2 : ℚ) • v u) ((1 / 2 : ℚ) • w u)) +
          ∑ α ∈ T, AddMonoidAlgebra.single (natVecToRat α) (e α)) →
      ∃ Q : (σ →₀ ℚ) → Matrix.SymmFrobenius (Fin 2),
        (∀ u ∈ S, Q u ∈ ProperCone.psdCone (Fin 2)) ∧
        mvToRatPoly (circuitPoly c T d β) =
          ∑ u ∈ S, ratQuadraticForm (Q u) ((1 / 2 : ℚ) • v u) ((1 / 2 : ℚ) • w u) := by
    rintro ⟨a, b, e, he, hf_eq⟩
    have hterms : ∀ u ∈ S, ∃ g : MvPolynomial σ ℝ, g ∈ soncCone σ ∧
        scaleRatPoly (r : ℚ)
          (ratBinomSq (a u) (b u) ((1 / 2 : ℚ) • v u) ((1 / 2 : ℚ) • w u)) =
          mvToRatPoly g := fun u hu ↦ by
      obtain ⟨⟨γ', hγ'⟩, ⟨δ', hδ'⟩⟩ := hnat_vw u hu
      refine ⟨(C (a u) * monomial γ' 1 - C (b u) * monomial δ' 1) ^ 2,
        binomSq_mem_soncCone (a u) (b u) γ' δ', ?_⟩
      rw [ratBinomSq_def, map_pow, map_sub, scaleRatPoly_single, scaleRatPoly_single,
        hγ', hδ', map_pow, map_sub, map_mul, map_mul, mvToRatPoly_C, mvToRatPoly_C,
        mvToRatPoly_monomial, mvToRatPoly_monomial]
      simp [AddMonoidAlgebra.single_mul_single]
    let g : (σ →₀ ℚ) → MvPolynomial σ ℝ := fun u ↦ if h : u ∈ S then (hterms u h).choose else 0
    have hg_mem : ∀ u ∈ S, g u ∈ soncCone σ := fun u hu ↦ by
      dsimp only [g]; rw [dite_eq_left_of_eq_true (eq_true hu)]; exact (hterms u hu).choose_spec.1
    have hg_eq : ∀ u ∈ S, scaleRatPoly (r : ℚ)
        (ratBinomSq (a u) (b u) ((1 / 2 : ℚ) • v u) ((1 / 2 : ℚ) • w u)) = mvToRatPoly (g u) :=
      fun u hu ↦ by
        dsimp only [g]; rw [dite_eq_left_of_eq_true (eq_true hu)]; exact (hterms u hu).choose_spec.2
    have hrem : ∀ α ∈ T, scaleRatPoly (r : ℚ) (AddMonoidAlgebra.single (natVecToRat α) (e α)) =
        mvToRatPoly (C (e α) * monomial (r • α) 1) := fun α _ ↦ by
      rw [scaleRatPoly_single, map_mul, mvToRatPoly_C, mvToRatPoly_monomial, ← natVecToRat_nsmul]
      simp [AddMonoidAlgebra.single_mul_single]
    let F : MvPolynomial σ ℝ := (∑ u ∈ S, g u) + ∑ α ∈ T, C (e α) * monomial (r • α) 1
    have hF_mem : F ∈ soncCone σ := by
      refine (soncCone σ).add_mem ?_ ?_
      · exact Finset.sum_induction g (· ∈ soncCone σ)
          (fun _ _ ha hb ↦ (soncCone σ).add_mem ha hb) zero_mem_soncCone hg_mem
      · exact Finset.sum_induction (fun α ↦ C (e α) * monomial (r • α) 1) (· ∈ soncCone σ)
          (fun _ _ ha hb ↦ (soncCone σ).add_mem ha hb) zero_mem_soncCone fun α hα ↦
          subset_soncCone (isNonnegCircuit_monomial (he α hα)
            (evenExponent_nsmul (hT.1.1.1 α hα)))
    have hmv : mvToRatPoly (scaleMvPoly r (circuitPoly c T d β)) = mvToRatPoly F := by
      have hlhs : mvToRatPoly (scaleMvPoly r (circuitPoly c T d β)) =
          (∑ u ∈ S, mvToRatPoly (g u)) +
            ∑ α ∈ T, mvToRatPoly (C (e α) * monomial (r • α) 1) := by
        rw [mvToRatPoly_scaleMvPoly, hf_eq, map_add, map_sum, map_sum]
        congr 1
        · exact Finset.sum_congr rfl hg_eq
        · exact Finset.sum_congr rfl hrem
      have hrhs : mvToRatPoly F =
          (∑ u ∈ S, mvToRatPoly (g u)) +
            ∑ α ∈ T, mvToRatPoly (C (e α) * monomial (r • α) 1) := by
        dsimp only [F]; rw [map_add, map_sum, map_sum]
      exact hlhs.trans hrhs.symm
    have hscaled_mem : scaleMvPoly r (circuitPoly c T d β) ∈ soncCone σ := by
      rwa [mvToRatPoly_injective hmv]
    have hnonneg : ∀ x : σ → ℝ, 0 ≤ eval x (circuitPoly c T d β) :=
      soncCone_eval_nonneg ((scaleMvPoly_mem_soncCone_iff_of_odd hr.2 _).mpr hscaled_mem)
    exact (circuitPoly_sobs_equiv_forward hT hc hnonneg hcond hsub hβM hmed havoid).2
  have h31 : (∃ Q : (σ →₀ ℚ) → Matrix.SymmFrobenius (Fin 2),
        (∀ u ∈ S, Q u ∈ ProperCone.psdCone (Fin 2)) ∧
        mvToRatPoly (circuitPoly c T d β) =
          ∑ u ∈ S, ratQuadraticForm (Q u) ((1 / 2 : ℚ) • v u) ((1 / 2 : ℚ) • w u)) →
      ∀ x : σ → ℝ, 0 ≤ eval x (circuitPoly c T d β) := by
    rintro ⟨Q, hQ, hf_eq⟩
    have hterms : ∀ u ∈ S, ∃ g : MvPolynomial σ ℝ, g ∈ soncCone σ ∧
        scaleRatPoly (r : ℚ)
          (ratQuadraticForm (Q u) ((1 / 2 : ℚ) • v u) ((1 / 2 : ℚ) • w u)) =
          mvToRatPoly g := fun u hu ↦ by
      obtain ⟨⟨γ', hγ'⟩, ⟨δ', hδ'⟩⟩ := hnat_vw u hu
      exact scaleRatPoly_ratQuadraticForm r (Q u) (hQ u hu)
        ((1 / 2 : ℚ) • v u) ((1 / 2 : ℚ) • w u) γ' δ' hγ' hδ'
    let g : (σ →₀ ℚ) → MvPolynomial σ ℝ := fun u ↦ if h : u ∈ S then (hterms u h).choose else 0
    have hg_mem : ∀ u ∈ S, g u ∈ soncCone σ := fun u hu ↦ by
      dsimp only [g]; rw [dite_eq_left_of_eq_true (eq_true hu)]; exact (hterms u hu).choose_spec.1
    have hg_eq : ∀ u ∈ S, scaleRatPoly (r : ℚ)
        (ratQuadraticForm (Q u) ((1 / 2 : ℚ) • v u) ((1 / 2 : ℚ) • w u)) = mvToRatPoly (g u) :=
      fun u hu ↦ by
        dsimp only [g]; rw [dite_eq_left_of_eq_true (eq_true hu)]; exact (hterms u hu).choose_spec.2
    have hF_mem : (∑ u ∈ S, g u) ∈ soncCone σ :=
      Finset.sum_induction g (· ∈ soncCone σ) (fun _ _ ha hb ↦ (soncCone σ).add_mem ha hb)
        zero_mem_soncCone hg_mem
    have hmv : mvToRatPoly (scaleMvPoly r (circuitPoly c T d β)) =
        mvToRatPoly (∑ u ∈ S, g u) := by
      rw [mvToRatPoly_scaleMvPoly, hf_eq, map_sum, map_sum]
      exact Finset.sum_congr rfl hg_eq
    have hscaled_mem : scaleMvPoly r (circuitPoly c T d β) ∈ soncCone σ := by
      rwa [mvToRatPoly_injective hmv]
    exact soncCone_eval_nonneg ((scaleMvPoly_mem_soncCone_iff_of_odd hr.2 _).mpr hscaled_mem)
  tfae_have 1 → 2 := h12
  tfae_have 2 → 3 := h23
  tfae_have 3 → 1 := h31
  tfae_finish

/-- Variant of `circuitPoly_sobs_equiv` for `0 ≤ d` over arbitrary rational mediated sets
(including even-denominator mediated sets, without an odd-denominator assumption). -/
theorem circuitPoly_sobs_equiv_of_pos_d [DecidableEq σ]
    {T : Finset (σ →₀ ℕ)} {β : σ →₀ ℕ} {c : (σ →₀ ℕ) → ℝ} {d : ℝ}
    (hT : IsProperCircuitSupport T β) (hc : ∀ α ∈ T, 0 < c α) (hd : 0 ≤ d)
    {M : Finset (σ →₀ ℚ)} {v w : (σ →₀ ℚ) → (σ →₀ ℚ)}
    (hsub : T.image natVecToRat ⊆ M) (hβM : natVecToRat β ∈ M)
    (hmed : ∀ u ∈ M \ T.image natVecToRat,
      v u ∈ M ∧ w u ∈ M ∧ v u ≠ w u ∧ (2 : ℚ) • u = v u + w u) :
    List.TFAE [
      ∀ x : σ → ℝ, 0 ≤ eval x (circuitPoly c T d β),
      ∃ (a b : (σ →₀ ℚ) → ℝ) (e : (σ →₀ ℕ) → ℝ),
        (∀ α ∈ T, 0 ≤ e α) ∧
        mvToRatPoly (circuitPoly c T d β) =
          (∑ u ∈ M \ T.image natVecToRat,
            ratBinomSq (a u) (b u) ((1 / 2 : ℚ) • v u) ((1 / 2 : ℚ) • w u)) +
          ∑ α ∈ T, AddMonoidAlgebra.single (natVecToRat α) (e α),
      ∃ Q : (σ →₀ ℚ) → Matrix.SymmFrobenius (Fin 2),
        (∀ u ∈ M \ T.image natVecToRat, Q u ∈ ProperCone.psdCone (Fin 2)) ∧
        mvToRatPoly (circuitPoly c T d β) =
          ∑ u ∈ M \ T.image natVecToRat,
            ratQuadraticForm (Q u) ((1 / 2 : ℚ) • v u) ((1 / 2 : ℚ) • w u)
    ] := by
  let S := M \ T.image natVecToRat
  have h12 : (∀ x : σ → ℝ, 0 ≤ eval x (circuitPoly c T d β)) →
      ∃ (a b : (σ →₀ ℚ) → ℝ) (e : (σ →₀ ℕ) → ℝ),
        (∀ α ∈ T, 0 ≤ e α) ∧
        mvToRatPoly (circuitPoly c T d β) =
          (∑ u ∈ S, ratBinomSq (a u) (b u) ((1 / 2 : ℚ) • v u) ((1 / 2 : ℚ) • w u)) +
          ∑ α ∈ T, AddMonoidAlgebra.single (natVecToRat α) (e α) :=
    fun h ↦ (circuitPoly_sobs_equiv_forward hT hc h (Or.inr hd) hsub hβM hmed
      fun hlt ↦ absurd hlt (not_lt.mpr hd)).1
  have h23 : (∃ (a b : (σ →₀ ℚ) → ℝ) (e : (σ →₀ ℕ) → ℝ),
        (∀ α ∈ T, 0 ≤ e α) ∧
        mvToRatPoly (circuitPoly c T d β) =
          (∑ u ∈ S, ratBinomSq (a u) (b u) ((1 / 2 : ℚ) • v u) ((1 / 2 : ℚ) • w u)) +
          ∑ α ∈ T, AddMonoidAlgebra.single (natVecToRat α) (e α)) →
      ∃ Q : (σ →₀ ℚ) → Matrix.SymmFrobenius (Fin 2),
        (∀ u ∈ S, Q u ∈ ProperCone.psdCone (Fin 2)) ∧
        mvToRatPoly (circuitPoly c T d β) =
          ∑ u ∈ S, ratQuadraticForm (Q u) ((1 / 2 : ℚ) • v u) ((1 / 2 : ℚ) • w u) := by
    rintro ⟨a, b, e, he, hf_eq⟩
    have hnonneg : ∀ x : σ → ℝ, 0 ≤ eval x (circuitPoly c T d β) :=
      eval_nonneg_of_pos_of_pos_d hT hd fun x hx ↦ by
        rw [← evalRatSum_mvToRatPoly, hf_eq, evalRatSum_add, evalRatSum_sum, evalRatSum_sum]
        refine add_nonneg (Finset.sum_nonneg fun u _ ↦ ?_) (Finset.sum_nonneg fun α hα ↦ ?_)
        · rw [evalRatSum_ratBinomSq hx]; positivity
        · rw [evalRatSum_single, rpowProd_natVecToRat]
          exact mul_nonneg (he α hα) (eval_monomial_one_nonneg_of_even (hT.1.1.1 α hα) x)
    exact (circuitPoly_sobs_equiv_forward hT hc hnonneg (Or.inr hd) hsub hβM hmed
      fun hlt ↦ absurd hlt (not_lt.mpr hd)).2
  have h31 : (∃ Q : (σ →₀ ℚ) → Matrix.SymmFrobenius (Fin 2),
        (∀ u ∈ S, Q u ∈ ProperCone.psdCone (Fin 2)) ∧
        mvToRatPoly (circuitPoly c T d β) =
          ∑ u ∈ S, ratQuadraticForm (Q u) ((1 / 2 : ℚ) • v u) ((1 / 2 : ℚ) • w u)) →
      ∀ x : σ → ℝ, 0 ≤ eval x (circuitPoly c T d β) := by
    rintro ⟨Q, hQ, hf_eq⟩
    exact circuitPoly_eval_nonneg_of_ratQuad hT hd Q hQ hf_eq
  tfae_have 1 → 2 := h12
  tfae_have 2 → 3 := h23
  tfae_have 3 → 1 := h31
  tfae_finish

/-- Characterization of the general SONC cone `soncCone σ` via per-circuit sums of `2 × 2`
positive semidefinite quadratic forms over odd-denominator rational mediated sets plus a
nonnegative monomial remainder on `posEvenSupport f`. -/
theorem mem_soncCone_iff_sobs [DecidableEq σ] (f : MvPolynomial σ ℝ) :
    f ∈ soncCone σ ↔
      ∃ (M : (σ →₀ ℕ) → Finset (σ →₀ ℕ) → Finset (σ →₀ ℚ))
        (v w : (σ →₀ ℕ) → Finset (σ →₀ ℕ) → (σ →₀ ℚ) → (σ →₀ ℚ))
        (r : (σ →₀ ℕ) → Finset (σ →₀ ℕ) → ℕ)
        (Q : (σ →₀ ℕ) → Finset (σ →₀ ℕ) → (σ →₀ ℚ) → Matrix.SymmFrobenius (Fin 2))
        (e : (σ →₀ ℕ) → ℝ),
        (∀ β ∈ negSupport f, ∀ T ∈ circuitFamilies f β,
          0 < r β T ∧ Odd (r β T) ∧
          T.image natVecToRat ⊆ M β T ∧ natVecToRat β ∈ M β T ∧
          (∀ u ∈ M β T \ T.image natVecToRat,
            v β T u ∈ M β T ∧ w β T u ∈ M β T ∧ v β T u ≠ w β T u ∧
            (2 : ℚ) • u = v β T u + w β T u) ∧
          (∀ u ∈ M β T, u ≠ natVecToRat β → ∀ c, ∃ k : ℕ, (r β T : ℚ) * u c = 2 * k) ∧
          (∀ u ∈ M β T \ T.image natVecToRat, Q β T u ∈ ProperCone.psdCone (Fin 2))) ∧
        (∀ α ∈ posEvenSupport f, 0 ≤ e α) ∧
        (∀ α ∈ remainingPosEvenSupport f, e α = f.coeff α) ∧
        mvToRatPoly f =
          (∑ β ∈ negSupport f, ∑ T ∈ circuitFamilies f β,
            ∑ u ∈ M β T \ T.image natVecToRat,
              ratQuadraticForm (Q β T u) ((1 / 2 : ℚ) • v β T u) ((1 / 2 : ℚ) • w β T u)) +
            ∑ α ∈ posEvenSupport f, AddMonoidAlgebra.single (natVecToRat α) (e α) := by
  constructor
  · intro hf
    obtain ⟨g, e, hg, he, hrem, hsum⟩ := (mem_soncCone_iff_decomposition f).mp hf
    have hcircuit_data : ∀ β ∈ negSupport f, ∀ T ∈ circuitFamilies f β,
        ∃ (M₀ : Finset (σ →₀ ℚ)) (v₀ w₀ : (σ →₀ ℚ) → (σ →₀ ℚ)) (r₀ : ℕ)
          (Q₀ : (σ →₀ ℚ) → Matrix.SymmFrobenius (Fin 2)),
          0 < r₀ ∧ Odd r₀ ∧
          T.image natVecToRat ⊆ M₀ ∧ natVecToRat β ∈ M₀ ∧
          (∀ u ∈ M₀ \ T.image natVecToRat,
            v₀ u ∈ M₀ ∧ w₀ u ∈ M₀ ∧ v₀ u ≠ w₀ u ∧ (2 : ℚ) • u = v₀ u + w₀ u) ∧
          (∀ u ∈ M₀, u ≠ natVecToRat β → ∀ c, ∃ k : ℕ, (r₀ : ℚ) * u c = 2 * k) ∧
          (∀ u ∈ M₀ \ T.image natVecToRat, Q₀ u ∈ ProperCone.psdCone (Fin 2)) ∧
          mvToRatPoly (g β T) =
            ∑ u ∈ M₀ \ T.image natVecToRat,
              ratQuadraticForm (Q₀ u) ((1 / 2 : ℚ) • v₀ u) ((1 / 2 : ℚ) • w₀ u) := by
      intro β hβ T hT
      have hprop := isProperCircuitSupport_of_mem_circuitFamilies hβ hT
      obtain ⟨M₀, v₀, w₀, r₀, hr_pos, hr_odd, hsub, hβM, hmed, heven⟩ :=
        hprop.exists_oddMedSet_evenExp
      rcases hg β hβ T hT with h0 | ⟨c, d, hc, hd, hpoly⟩
      · refine ⟨M₀, v₀, w₀, r₀, fun _ ↦ 0, hr_pos, hr_odd, hsub, hβM, hmed, heven,
          fun _ _ ↦ (ProperCone.psdCone (Fin 2)).zero_mem, ?_⟩
        rw [h0, map_zero]
        exact (Finset.sum_eq_zero fun u _ ↦ by simp).symm
      · have hcond : ¬EvenExponent β ∨ 0 ≤ d := by
          by_cases hβev : EvenExponent β
          · exact Or.inr (by rw [ite_eq_left_iff.mpr fun h ↦ absurd hβev h] at hd; exact hd.1.le)
          · exact Or.inl hβev
        have hnonneg : ∀ x : σ → ℝ, 0 ≤ eval x (circuitPoly c T d β) :=
          (circuitPoly_nonneg_iff hprop.1 hc d).mpr (by split_ifs at hd ⊢ <;> exact hd.2)
        have hQ_ex := ((circuitPoly_sobs_equiv hprop hc hcond ⟨hr_pos, hr_odd⟩
          hsub hβM hmed heven).out 1 3).mp hnonneg
        obtain ⟨Q₀, hQ₀, hpoly_eq⟩ := hQ_ex
        exact ⟨M₀, v₀, w₀, r₀, Q₀, hr_pos, hr_odd, hsub, hβM, hmed, heven, hQ₀, hpoly ▸ hpoly_eq⟩
    let M : (σ →₀ ℕ) → Finset (σ →₀ ℕ) → Finset (σ →₀ ℚ) := fun β T ↦
      if h : β ∈ negSupport f ∧ T ∈ circuitFamilies f β then
        (hcircuit_data β h.1 T h.2).choose else ∅
    let v : (σ →₀ ℕ) → Finset (σ →₀ ℕ) → (σ →₀ ℚ) → (σ →₀ ℚ) := fun β T ↦
      if h : β ∈ negSupport f ∧ T ∈ circuitFamilies f β then
        (hcircuit_data β h.1 T h.2).choose_spec.choose else fun _ ↦ 0
    let w : (σ →₀ ℕ) → Finset (σ →₀ ℕ) → (σ →₀ ℚ) → (σ →₀ ℚ) := fun β T ↦
      if h : β ∈ negSupport f ∧ T ∈ circuitFamilies f β then
        (hcircuit_data β h.1 T h.2).choose_spec.choose_spec.choose else fun _ ↦ 0
    let r : (σ →₀ ℕ) → Finset (σ →₀ ℕ) → ℕ := fun β T ↦
      if h : β ∈ negSupport f ∧ T ∈ circuitFamilies f β then
        (hcircuit_data β h.1 T h.2).choose_spec.choose_spec.choose_spec.choose else 1
    let Q : (σ →₀ ℕ) → Finset (σ →₀ ℕ) → (σ →₀ ℚ) → Matrix.SymmFrobenius (Fin 2) := fun β T ↦
      if h : β ∈ negSupport f ∧ T ∈ circuitFamilies f β then
        (hcircuit_data β h.1 T h.2).choose_spec.choose_spec.choose_spec.choose_spec.choose
      else fun _ ↦ 0
    have hM_eq : ∀ β (hβ : β ∈ negSupport f) T (hT : T ∈ circuitFamilies f β),
        M β T = (hcircuit_data β hβ T hT).choose := fun β hβ T hT ↦ by
      dsimp only [M]; rw [dite_eq_left_of_eq_true (eq_true ⟨hβ, hT⟩)]
    have hv_eq : ∀ β (hβ : β ∈ negSupport f) T (hT : T ∈ circuitFamilies f β),
        v β T = (hcircuit_data β hβ T hT).choose_spec.choose := fun β hβ T hT ↦ by
      dsimp only [v]; rw [dite_eq_left_of_eq_true (eq_true ⟨hβ, hT⟩)]
    have hw_eq : ∀ β (hβ : β ∈ negSupport f) T (hT : T ∈ circuitFamilies f β),
        w β T = (hcircuit_data β hβ T hT).choose_spec.choose_spec.choose := fun β hβ T hT ↦ by
      dsimp only [w]; rw [dite_eq_left_of_eq_true (eq_true ⟨hβ, hT⟩)]
    have hr_eq : ∀ β (hβ : β ∈ negSupport f) T (hT : T ∈ circuitFamilies f β),
        r β T = (hcircuit_data β hβ T hT).choose_spec.choose_spec.choose_spec.choose :=
      fun β hβ T hT ↦ by dsimp only [r]; rw [dite_eq_left_of_eq_true (eq_true ⟨hβ, hT⟩)]
    have hQ_eq : ∀ β (hβ : β ∈ negSupport f) T (hT : T ∈ circuitFamilies f β),
        Q β T = (hcircuit_data β hβ T hT).choose_spec.choose_spec.choose_spec.choose_spec.choose :=
      fun β hβ T hT ↦ by dsimp only [Q]; rw [dite_eq_left_of_eq_true (eq_true ⟨hβ, hT⟩)]
    refine ⟨M, v, w, r, Q, e, ?_, he, hrem, ?_⟩
    · intro β hβ T hT
      have hspec :=
        (hcircuit_data β hβ T hT).choose_spec.choose_spec.choose_spec.choose_spec.choose_spec
      rw [hM_eq β hβ T hT, hv_eq β hβ T hT, hw_eq β hβ T hT, hr_eq β hβ T hT, hQ_eq β hβ T hT]
      exact ⟨hspec.1, hspec.2.1, hspec.2.2.1, hspec.2.2.2.1, hspec.2.2.2.2.1,
        hspec.2.2.2.2.2.1, hspec.2.2.2.2.2.2.1⟩
    · nth_rw 1 [hsum]
      rw [map_add, map_sum, map_sum]
      congr 1
      · refine Finset.sum_congr rfl fun β hβ ↦ by
          rw [map_sum]
          refine Finset.sum_congr rfl fun T hT ↦ ?_
          have hspec :=
            (hcircuit_data β hβ T hT).choose_spec.choose_spec.choose_spec.choose_spec.choose_spec
          rw [hM_eq β hβ T hT, hv_eq β hβ T hT, hw_eq β hβ T hT, hQ_eq β hβ T hT]
          exact hspec.2.2.2.2.2.2.2
      · exact Finset.sum_congr rfl fun α _ ↦ by
          rw [map_mul, mvToRatPoly_C, mvToRatPoly_monomial]; simp
  · rintro ⟨M, v, w, r, Q, e, hdata, he, _, hsum⟩
    let R : ℕ := ∏ β ∈ negSupport f, ∏ T ∈ circuitFamilies f β, r β T
    have hR_odd : Odd R :=
      Finset.prod_induction _ Odd (fun _ _ ha hb ↦ ha.mul hb) odd_one fun β hβ ↦
        Finset.prod_induction _ Odd (fun _ _ ha hb ↦ ha.mul hb) odd_one fun T hT ↦
          (hdata β hβ T hT).2.1
    have hR_pos : 0 < R := hR_odd.pos
    have hdvd : ∀ β ∈ negSupport f, ∀ T ∈ circuitFamilies f β, r β T ∣ R := fun β hβ T hT ↦
      Finset.dvd_prod_of_mem _ hT |>.trans (Finset.dvd_prod_of_mem _ hβ)
    have hcirc_mem : ∀ β ∈ negSupport f, ∀ T ∈ circuitFamilies f β,
        ∃ g₀ : MvPolynomial σ ℝ, g₀ ∈ soncCone σ ∧
          scaleRatPoly (R : ℚ) (∑ u ∈ M β T \ T.image natVecToRat,
            ratQuadraticForm (Q β T u) ((1 / 2 : ℚ) • v β T u) ((1 / 2 : ℚ) • w β T u)) =
            mvToRatPoly g₀ := by
      intro β hβ T hT
      have hprop := isProperCircuitSupport_of_mem_circuitFamilies hβ hT
      obtain ⟨hr_pos, hr_odd, _, _, hmed, heven, hQ⟩ := hdata β hβ T hT
      obtain ⟨k_mul, hk_mul⟩ := hdvd β hβ T hT
      have hk_odd : Odd k_mul := by
        have := hR_odd; rw [hk_mul] at this; exact (Nat.odd_mul.mp this).2
      have hk_pos : 0 < k_mul := hk_odd.pos
      have hnat_vw := (oddMedSet_avoid_and_scale hr_odd hmed heven).2
      have hterms : ∀ u ∈ M β T \ T.image natVecToRat, ∃ g₁ : MvPolynomial σ ℝ,
          g₁ ∈ soncCone σ ∧
          scaleRatPoly (R : ℚ)
            (ratQuadraticForm (Q β T u) ((1 / 2 : ℚ) • v β T u) ((1 / 2 : ℚ) • w β T u)) =
            mvToRatPoly g₁ := fun u hu ↦ by
        obtain ⟨⟨γ', hγ'⟩, ⟨δ', hδ'⟩⟩ := hnat_vw u hu
        refine scaleRatPoly_ratQuadraticForm R (Q β T u) (hQ u hu)
          ((1 / 2 : ℚ) • v β T u) ((1 / 2 : ℚ) • w β T u) (k_mul • γ') (k_mul • δ') ?_ ?_
        · rw [hk_mul, Nat.cast_mul, mul_comm (r β T : ℚ), mul_smul, hγ', ← natVecToRat_nsmul]
        · rw [hk_mul, Nat.cast_mul, mul_comm (r β T : ℚ), mul_smul, hδ', ← natVecToRat_nsmul]
      let g₁ : (σ →₀ ℚ) → MvPolynomial σ ℝ := fun u ↦
        if h : u ∈ M β T \ T.image natVecToRat then (hterms u h).choose else 0
      have hg₁_mem : ∀ u ∈ M β T \ T.image natVecToRat, g₁ u ∈ soncCone σ := fun u hu ↦ by
        dsimp only [g₁]; rw [dite_eq_left_of_eq_true (eq_true hu)]
        exact (hterms u hu).choose_spec.1
      have hg₁_eq : ∀ u ∈ M β T \ T.image natVecToRat, scaleRatPoly (R : ℚ)
          (ratQuadraticForm (Q β T u) ((1 / 2 : ℚ) • v β T u) ((1 / 2 : ℚ) • w β T u)) =
          mvToRatPoly (g₁ u) := fun u hu ↦ by
        dsimp only [g₁]; rw [dite_eq_left_of_eq_true (eq_true hu)]
        exact (hterms u hu).choose_spec.2
      refine ⟨∑ u ∈ M β T \ T.image natVecToRat, g₁ u,
        Finset.sum_induction g₁ (· ∈ soncCone σ) (fun _ _ ha hb ↦ (soncCone σ).add_mem ha hb)
          zero_mem_soncCone hg₁_mem, ?_⟩
      rw [map_sum, map_sum]; exact Finset.sum_congr rfl hg₁_eq
    let g₀ : (σ →₀ ℕ) → Finset (σ →₀ ℕ) → MvPolynomial σ ℝ := fun β T ↦
      if h : β ∈ negSupport f ∧ T ∈ circuitFamilies f β then
        (hcirc_mem β h.1 T h.2).choose else 0
    have hg₀_mem : ∀ β ∈ negSupport f, ∀ T ∈ circuitFamilies f β, g₀ β T ∈ soncCone σ :=
      fun β hβ T hT ↦ by
        dsimp only [g₀]; rw [dite_eq_left_of_eq_true (eq_true ⟨hβ, hT⟩)]
        exact (hcirc_mem β hβ T hT).choose_spec.1
    have hg₀_eq : ∀ β ∈ negSupport f, ∀ T ∈ circuitFamilies f β,
        scaleRatPoly (R : ℚ) (∑ u ∈ M β T \ T.image natVecToRat,
          ratQuadraticForm (Q β T u) ((1 / 2 : ℚ) • v β T u) ((1 / 2 : ℚ) • w β T u)) =
          mvToRatPoly (g₀ β T) := fun β hβ T hT ↦ by
      dsimp only [g₀]; rw [dite_eq_left_of_eq_true (eq_true ⟨hβ, hT⟩)]
      exact (hcirc_mem β hβ T hT).choose_spec.2
    let F : MvPolynomial σ ℝ :=
      (∑ β ∈ negSupport f, ∑ T ∈ circuitFamilies f β, g₀ β T) +
        ∑ α ∈ posEvenSupport f, C (e α) * monomial (R • α) 1
    have hF_mem : F ∈ soncCone σ := by
      refine (soncCone σ).add_mem ?_ ?_
      · exact Finset.sum_induction _ (· ∈ soncCone σ)
          (fun _ _ ha hb ↦ (soncCone σ).add_mem ha hb) zero_mem_soncCone fun β hβ ↦
          Finset.sum_induction _ (· ∈ soncCone σ)
            (fun _ _ ha hb ↦ (soncCone σ).add_mem ha hb) zero_mem_soncCone fun T hT ↦
            hg₀_mem β hβ T hT
      · exact Finset.sum_induction _ (· ∈ soncCone σ)
          (fun _ _ ha hb ↦ (soncCone σ).add_mem ha hb) zero_mem_soncCone fun α hα ↦
          subset_soncCone (isNonnegCircuit_monomial (he α hα)
            (evenExponent_nsmul (mem_posEvenSupport_iff.mp hα).2.1))
    have hmv : mvToRatPoly (scaleMvPoly R f) = mvToRatPoly F := by
      have hlhs : mvToRatPoly (scaleMvPoly R f) =
          (∑ β ∈ negSupport f, ∑ T ∈ circuitFamilies f β, mvToRatPoly (g₀ β T)) +
            ∑ α ∈ posEvenSupport f, mvToRatPoly (C (e α) * monomial (R • α) 1) := by
        rw [mvToRatPoly_scaleMvPoly, hsum, map_add, map_sum, map_sum]
        congr 1
        · refine Finset.sum_congr rfl fun β hβ ↦ ?_
          rw [map_sum]
          exact Finset.sum_congr rfl fun T hT ↦ hg₀_eq β hβ T hT
        · exact Finset.sum_congr rfl fun α _ ↦ by
            rw [scaleRatPoly_single, map_mul, mvToRatPoly_C, mvToRatPoly_monomial,
              ← natVecToRat_nsmul]
            simp [AddMonoidAlgebra.single_mul_single]
      have hrhs : mvToRatPoly F =
          (∑ β ∈ negSupport f, ∑ T ∈ circuitFamilies f β, mvToRatPoly (g₀ β T)) +
            ∑ α ∈ posEvenSupport f, mvToRatPoly (C (e α) * monomial (R • α) 1) := by
        dsimp only [F]; rw [map_add, map_sum, map_sum]
        congr 1; exact Finset.sum_congr rfl fun _ _ ↦ map_sum _ _ _
      exact hlhs.trans hrhs.symm
    have hscaled : scaleMvPoly R f ∈ soncCone σ := by rwa [mvToRatPoly_injective hmv]
    exact (scaleMvPoly_mem_soncCone_iff_of_odd hR_odd f).mpr hscaled

/-- For a PN-polynomial `f`, membership in `soncCone σ` is equivalent to admitting a per-circuit
`2 × 2` PSD quadratic form decomposition over arbitrary nonnegative rational mediated sets
(including even-denominator mediated sets) plus a nonnegative remainder on `posEvenSupport f`. -/
theorem IsPNPoly.mem_soncCone_iff_sobs [DecidableEq σ] {f : MvPolynomial σ ℝ} (hf : IsPNPoly f) :
    f ∈ soncCone σ ↔
      ∃ (M : (σ →₀ ℕ) → Finset (σ →₀ ℕ) → Finset (σ →₀ ℚ))
        (v w : (σ →₀ ℕ) → Finset (σ →₀ ℕ) → (σ →₀ ℚ) → (σ →₀ ℚ))
        (Q : (σ →₀ ℕ) → Finset (σ →₀ ℕ) → (σ →₀ ℚ) → Matrix.SymmFrobenius (Fin 2))
        (e : (σ →₀ ℕ) → ℝ),
        (∀ β ∈ negSupport f, ∀ T ∈ circuitFamilies f β,
          T.image natVecToRat ⊆ M β T ∧ natVecToRat β ∈ M β T ∧
          (∀ u ∈ M β T, ∀ c, 0 ≤ u c) ∧
          (∀ u ∈ M β T \ T.image natVecToRat,
            v β T u ∈ M β T ∧ w β T u ∈ M β T ∧ v β T u ≠ w β T u ∧
            (2 : ℚ) • u = v β T u + w β T u) ∧
          (∀ u ∈ M β T \ T.image natVecToRat, Q β T u ∈ ProperCone.psdCone (Fin 2))) ∧
        (∀ α ∈ posEvenSupport f, 0 ≤ e α) ∧
        (∀ α ∈ remainingPosEvenSupport f, e α = f.coeff α) ∧
        mvToRatPoly f =
          (∑ β ∈ negSupport f, ∑ T ∈ circuitFamilies f β,
            ∑ u ∈ M β T \ T.image natVecToRat,
              ratQuadraticForm (Q β T u) ((1 / 2 : ℚ) • v β T u) ((1 / 2 : ℚ) • w β T u)) +
            ∑ α ∈ posEvenSupport f, AddMonoidAlgebra.single (natVecToRat α) (e α) := by
  constructor
  · intro hf_mem
    obtain ⟨M, v, w, r, Q, e, hdata, he, hrem, hsum⟩ :=
      (Optimization.SONC.mem_soncCone_iff_sobs f).mp hf_mem
    refine ⟨M, v, w, Q, e, fun β hβ T hT ↦ ?_, he, hrem, hsum⟩
    obtain ⟨hr_pos, _, hsub, hβM, hmed, heven, hQ⟩ := hdata β hβ T hT
    refine ⟨hsub, hβM, fun u hu c ↦ ?_, hmed, hQ⟩
    by_cases huβ : u = natVecToRat β
    · subst huβ; exact natVecToRat_nonneg β c
    · obtain ⟨k, hk⟩ := heven u hu huβ c
      have hr_pos_q : (0 : ℚ) < r β T := Nat.cast_pos.mpr hr_pos
      have hmul : 0 ≤ (r β T : ℚ) * u c := by rw [hk]; positivity
      exact nonneg_of_mul_nonneg_right hmul hr_pos_q
  · rintro ⟨M, v, w, Q, e, hdata, he, _, hsum⟩
    let D : ℕ := ∏ β ∈ negSupport f, ∏ T ∈ circuitFamilies f β,
      ∏ u ∈ M β T, ∏ c ∈ u.support, (u c).den
    have hD_pos : 0 < D :=
      Finset.prod_pos fun _ _ ↦ Finset.prod_pos fun _ _ ↦ Finset.prod_pos fun _ _ ↦
        Finset.prod_pos fun _ _ ↦ Rat.den_pos _
    let R : ℕ := 2 * D
    have hR_pos : 0 < R := by omega
    have hden_dvd : ∀ β ∈ negSupport f, ∀ T ∈ circuitFamilies f β, ∀ u ∈ M β T, ∀ c,
        (u c).den ∣ D := fun β hβ T hT u hu c ↦ by
      by_cases hc : c ∈ u.support
      · have h1 : (u c).den ∣ ∏ d ∈ u.support, (u d).den := Finset.dvd_prod_of_mem _ hc
        have h2 : (∏ d ∈ u.support, (u d).den) ∣ ∏ v ∈ M β T, ∏ d ∈ v.support, (v d).den :=
          Finset.dvd_prod_of_mem _ hu
        have h3 : (∏ v ∈ M β T, ∏ d ∈ v.support, (v d).den) ∣
            ∏ S ∈ circuitFamilies f β, ∏ v ∈ M β S, ∏ d ∈ v.support, (v d).den :=
          Finset.dvd_prod_of_mem _ hT
        have h4 : (∏ S ∈ circuitFamilies f β, ∏ v ∈ M β S, ∏ d ∈ v.support, (v d).den) ∣ D :=
          Finset.dvd_prod_of_mem _ hβ
        exact h1.trans (h2.trans (h3.trans h4))
      · rw [Finsupp.notMem_support_iff.mp hc, Rat.den_zero]; exact one_dvd _
    have hcirc_mem : ∀ β ∈ negSupport f, ∀ T ∈ circuitFamilies f β,
        ∃ g₀ : MvPolynomial σ ℝ, g₀ ∈ soncCone σ ∧
          scaleRatPoly (R : ℚ) (∑ u ∈ M β T \ T.image natVecToRat,
            ratQuadraticForm (Q β T u) ((1 / 2 : ℚ) • v β T u) ((1 / 2 : ℚ) • w β T u)) =
            mvToRatPoly g₀ := by
      intro β hβ T hT
      obtain ⟨_, _, hnn, hmed, hQ⟩ := hdata β hβ T hT
      have hside : ∀ p : σ →₀ ℚ, p ∈ M β T →
          ∃ γ' : σ →₀ ℕ, (R : ℚ) • ((1 / 2 : ℚ) • p) = natVecToRat γ' := fun p hpM ↦ by
        have hk_ex : ∀ c, ∃ k : ℕ, (D : ℚ) * p c = k := fun c ↦ by
          obtain ⟨m, hm⟩ := hden_dvd β hβ T hT p hpM c
          have hnum_z : ((p c).num.natAbs : ℤ) = (p c).num :=
            Int.natAbs_of_nonneg (Rat.num_nonneg.mpr (hnn p hpM c))
          have hnum_eq : ((p c).num.natAbs : ℚ) = (p c).num := by
            rw [← Int.cast_natCast ((p c).num.natAbs), hnum_z]
          refine ⟨(p c).num.natAbs * m, ?_⟩
          have hden0 : ((p c).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (p c).den_ne_zero
          calc (D : ℚ) * p c = (((p c).den : ℚ) * (m : ℚ)) * ((p c).num / (p c).den) := by
                rw [hm, Nat.cast_mul, Rat.num_div_den]
            _ = (p c).num * (m : ℚ) := by field_simp [hden0]
            _ = (((p c).num.natAbs * m : ℕ) : ℚ) := by rw [Nat.cast_mul, hnum_eq]
        choose k hk using hk_ex
        have hk0 : ∀ c, c ∉ p.support → k c = 0 := fun c hc ↦ by
          have h0 := hk c
          rw [Finsupp.notMem_support_iff.mp hc, mul_zero] at h0
          exact_mod_cast h0.symm
        refine ⟨Finsupp.onFinset p.support k (fun c hc ↦ by
          by_contra hnot; exact hc (hk0 c hnot)), ?_⟩
        ext c
        simp only [Finsupp.smul_apply, smul_eq_mul, natVecToRat_apply, Finsupp.onFinset_apply,
          R, Nat.cast_mul, Nat.cast_ofNat]
        calc (2 * (D : ℚ)) * ((1 / 2 : ℚ) * p c) = (D : ℚ) * p c := by ring
          _ = (k c : ℚ) := hk c
      have hterms : ∀ u ∈ M β T \ T.image natVecToRat, ∃ g₁ : MvPolynomial σ ℝ,
          g₁ ∈ soncCone σ ∧
          scaleRatPoly (R : ℚ)
            (ratQuadraticForm (Q β T u) ((1 / 2 : ℚ) • v β T u) ((1 / 2 : ℚ) • w β T u)) =
            mvToRatPoly g₁ := fun u hu ↦ by
        obtain ⟨γ', hγ'⟩ := hside (v β T u) (hmed u hu).1
        obtain ⟨δ', hδ'⟩ := hside (w β T u) (hmed u hu).2.1
        exact scaleRatPoly_ratQuadraticForm R (Q β T u) (hQ u hu)
          ((1 / 2 : ℚ) • v β T u) ((1 / 2 : ℚ) • w β T u) γ' δ' hγ' hδ'
      let g₁ : (σ →₀ ℚ) → MvPolynomial σ ℝ := fun u ↦
        if h : u ∈ M β T \ T.image natVecToRat then (hterms u h).choose else 0
      have hg₁_mem : ∀ u ∈ M β T \ T.image natVecToRat, g₁ u ∈ soncCone σ := fun u hu ↦ by
        dsimp only [g₁]; rw [dite_eq_left_of_eq_true (eq_true hu)]
        exact (hterms u hu).choose_spec.1
      have hg₁_eq : ∀ u ∈ M β T \ T.image natVecToRat, scaleRatPoly (R : ℚ)
          (ratQuadraticForm (Q β T u) ((1 / 2 : ℚ) • v β T u) ((1 / 2 : ℚ) • w β T u)) =
          mvToRatPoly (g₁ u) := fun u hu ↦ by
        dsimp only [g₁]; rw [dite_eq_left_of_eq_true (eq_true hu)]
        exact (hterms u hu).choose_spec.2
      refine ⟨∑ u ∈ M β T \ T.image natVecToRat, g₁ u,
        Finset.sum_induction g₁ (· ∈ soncCone σ) (fun _ _ ha hb ↦ (soncCone σ).add_mem ha hb)
          zero_mem_soncCone hg₁_mem, ?_⟩
      rw [map_sum, map_sum]; exact Finset.sum_congr rfl hg₁_eq
    let g₀ : (σ →₀ ℕ) → Finset (σ →₀ ℕ) → MvPolynomial σ ℝ := fun β T ↦
      if h : β ∈ negSupport f ∧ T ∈ circuitFamilies f β then
        (hcirc_mem β h.1 T h.2).choose else 0
    have hg₀_mem : ∀ β ∈ negSupport f, ∀ T ∈ circuitFamilies f β, g₀ β T ∈ soncCone σ :=
      fun β hβ T hT ↦ by
        dsimp only [g₀]; rw [dite_eq_left_of_eq_true (eq_true ⟨hβ, hT⟩)]
        exact (hcirc_mem β hβ T hT).choose_spec.1
    have hg₀_eq : ∀ β ∈ negSupport f, ∀ T ∈ circuitFamilies f β,
        scaleRatPoly (R : ℚ) (∑ u ∈ M β T \ T.image natVecToRat,
          ratQuadraticForm (Q β T u) ((1 / 2 : ℚ) • v β T u) ((1 / 2 : ℚ) • w β T u)) =
          mvToRatPoly (g₀ β T) := fun β hβ T hT ↦ by
      dsimp only [g₀]; rw [dite_eq_left_of_eq_true (eq_true ⟨hβ, hT⟩)]
      exact (hcirc_mem β hβ T hT).choose_spec.2
    let F : MvPolynomial σ ℝ :=
      (∑ β ∈ negSupport f, ∑ T ∈ circuitFamilies f β, g₀ β T) +
        ∑ α ∈ posEvenSupport f, C (e α) * monomial (R • α) 1
    have hF_mem : F ∈ soncCone σ := by
      refine (soncCone σ).add_mem ?_ ?_
      · exact Finset.sum_induction _ (· ∈ soncCone σ)
          (fun _ _ ha hb ↦ (soncCone σ).add_mem ha hb) zero_mem_soncCone fun β hβ ↦
          Finset.sum_induction _ (· ∈ soncCone σ)
            (fun _ _ ha hb ↦ (soncCone σ).add_mem ha hb) zero_mem_soncCone fun T hT ↦
            hg₀_mem β hβ T hT
      · exact Finset.sum_induction _ (· ∈ soncCone σ)
          (fun _ _ ha hb ↦ (soncCone σ).add_mem ha hb) zero_mem_soncCone fun α hα ↦
          subset_soncCone (isNonnegCircuit_monomial (he α hα)
            (evenExponent_nsmul (mem_posEvenSupport_iff.mp hα).2.1))
    have hmv : mvToRatPoly (scaleMvPoly R f) = mvToRatPoly F := by
      have hlhs : mvToRatPoly (scaleMvPoly R f) =
          (∑ β ∈ negSupport f, ∑ T ∈ circuitFamilies f β, mvToRatPoly (g₀ β T)) +
            ∑ α ∈ posEvenSupport f, mvToRatPoly (C (e α) * monomial (R • α) 1) := by
        rw [mvToRatPoly_scaleMvPoly, hsum, map_add, map_sum, map_sum]
        congr 1
        · refine Finset.sum_congr rfl fun β hβ ↦ ?_
          rw [map_sum]
          exact Finset.sum_congr rfl fun T hT ↦ hg₀_eq β hβ T hT
        · exact Finset.sum_congr rfl fun α _ ↦ by
            rw [scaleRatPoly_single, map_mul, mvToRatPoly_C, mvToRatPoly_monomial,
              ← natVecToRat_nsmul]
            simp [AddMonoidAlgebra.single_mul_single]
      have hrhs : mvToRatPoly F =
          (∑ β ∈ negSupport f, ∑ T ∈ circuitFamilies f β, mvToRatPoly (g₀ β T)) +
            ∑ α ∈ posEvenSupport f, mvToRatPoly (C (e α) * monomial (R • α) 1) := by
        dsimp only [F]; rw [map_add, map_sum, map_sum]
        congr 1; exact Finset.sum_congr rfl fun _ _ ↦ map_sum _ _ _
      exact hlhs.trans hrhs.symm
    have hscaled : scaleMvPoly R f ∈ soncCone σ := by rwa [mvToRatPoly_injective hmv]
    exact (hf.scaleMvPoly_mem_soncCone_iff_of_pos hR_pos).mpr hscaled

/-- Every polynomial in `soncCone σ` belongs to `IsRationalSOBS` when lifted to
`AddMonoidAlgebra ℝ (σ →₀ ℚ)`. -/
theorem mem_soncCone_imp_isRationalSOBS {f : MvPolynomial σ ℝ}
    (hf : f ∈ soncCone σ) : IsRationalSOBS (mvToRatPoly f) := by
  classical
  obtain ⟨M, v, w, r, Q, e, hdata, he, _, hsum⟩ := (mem_soncCone_iff_sobs f).mp hf
  rw [hsum]
  refine IsRationalSOBS.add ?_ ?_
  · refine isRationalSOBS_sum (negSupport f) _ fun β hβ ↦
      isRationalSOBS_sum (circuitFamilies f β) _ fun T hT ↦
        isRationalSOBS_sum (M β T \ T.image natVecToRat) _ fun u hu ↦ ?_
    obtain ⟨hr_pos, _, _, _, hmed, heven, hQ⟩ := hdata β hβ T hT
    have hnn : ∀ p : σ →₀ ℚ, p ∈ M β T → ∀ c, 0 ≤ p c := fun p hp c ↦ by
      by_cases hpβ : p = natVecToRat β
      · subst hpβ; exact natVecToRat_nonneg β c
      · obtain ⟨k, hk⟩ := heven p hp hpβ c
        have hr_pos_q : (0 : ℚ) < r β T := Nat.cast_pos.mpr hr_pos
        exact nonneg_of_mul_nonneg_right (by rw [hk]; positivity) hr_pos_q
    exact ratQuadraticForm_isRationalSOBS (hQ u hu)
      (fun c ↦ mul_nonneg (by norm_num) (hnn _ (hmed u hu).1 c))
      (fun c ↦ mul_nonneg (by norm_num) (hnn _ (hmed u hu).2.1 c))
  · exact isRationalSOBS_sum (posEvenSupport f) _ fun α hα ↦
      single_nonneg_isRationalSOBS (natVecToRat_nonneg α) (he α hα)

end CircuitSOBS

/-! ### Motzkin polynomial SOBS benchmarks -/

section MotzkinBenchmarks

private lemma motzkinAlpha1_eq :
    motzkinAlpha1 = Finsupp.single 0 4 + Finsupp.single 1 2 := rfl

private lemma motzkinAlpha2_eq :
    motzkinAlpha2 = Finsupp.single 0 2 + Finsupp.single 1 4 := rfl

private lemma motzkinBeta_eq :
    motzkinBeta = Finsupp.single 0 2 + Finsupp.single 1 2 := rfl

private lemma motzkin_circuit_rat_eq :
    mvToRatPoly (circuitPoly (fun _ ↦ (1 : ℝ)) {motzkinAlpha1, motzkinAlpha2, 0} 3 motzkinBeta) =
      AddMonoidAlgebra.single (natVecToRat motzkinAlpha1) 1 +
        AddMonoidAlgebra.single (natVecToRat motzkinAlpha2) 1 +
        AddMonoidAlgebra.single 0 1 -
        AddMonoidAlgebra.single (natVecToRat motzkinBeta) 3 := by
  have hne12 : motzkinAlpha1 ≠ motzkinAlpha2 := fun h ↦ by
    have := DFunLike.congr_fun h 0
    rw [motzkinAlpha1_eq, motzkinAlpha2_eq] at this; simp at this
  have hne10 : motzkinAlpha1 ≠ 0 := fun h ↦ by
    have := DFunLike.congr_fun h 0
    rw [motzkinAlpha1_eq] at this; simp at this
  have hne20 : motzkinAlpha2 ≠ 0 := fun h ↦ by
    have := DFunLike.congr_fun h 0
    rw [motzkinAlpha2_eq] at this; simp at this
  have hnotin : motzkinAlpha1 ∉ ({motzkinAlpha2, 0} : Finset (Fin 2 →₀ ℕ)) := by
    simp [hne12, hne10]
  rw [circuitPoly_def, Finset.sum_insert hnotin, Finset.sum_pair hne20]
  simp only [map_sub, map_add, map_mul, mvToRatPoly_C, mvToRatPoly_monomial, C_1, one_mul,
    natVecToRat_zero]
  simp [AddMonoidAlgebra.single_mul_single]; abel

/-- Explicit three-square rational SOBS decomposition of the Motzkin polynomial:
`M(x, y) = (1 - x y^2)^2 + 2 (x^{1/2} y - x^{3/2} y)^2 + (x y - x^2 y)^2`. -/
theorem motzkin_three_square_sobs :
    let γ₁ : Fin 2 →₀ ℚ := 0
    let δ₁ : Fin 2 →₀ ℚ := Finsupp.single 0 1 + Finsupp.single 1 2
    let γ₂ : Fin 2 →₀ ℚ := Finsupp.single 0 (1 / 2) + Finsupp.single 1 1
    let δ₂ : Fin 2 →₀ ℚ := Finsupp.single 0 (3 / 2) + Finsupp.single 1 1
    let γ₃ : Fin 2 →₀ ℚ := Finsupp.single 0 1 + Finsupp.single 1 1
    let δ₃ : Fin 2 →₀ ℚ := Finsupp.single 0 2 + Finsupp.single 1 1
    mvToRatPoly (circuitPoly (fun _ ↦ (1 : ℝ)) {motzkinAlpha1, motzkinAlpha2, 0} 3 motzkinBeta) =
      ratBinomSq 1 1 γ₁ δ₁ + ratBinomSq (√2) (√2) γ₂ δ₂ + ratBinomSq 1 1 γ₃ δ₃ := by
  intro γ₁ δ₁ γ₂ δ₂ γ₃ δ₃
  have hα₁ : 2 • δ₃ = natVecToRat motzkinAlpha1 := by
    rw [motzkinAlpha1_eq]
    ext i; fin_cases i <;> simp [δ₃, natVecToRat_apply]; norm_num
  have hα₂ : 2 • δ₁ = natVecToRat motzkinAlpha2 := by
    rw [motzkinAlpha2_eq]
    ext i; fin_cases i <;> simp [δ₁, natVecToRat_apply]; norm_num
  have hβ : γ₂ + δ₂ = natVecToRat motzkinBeta := by
    rw [motzkinBeta_eq]
    ext i; fin_cases i <;> simp [γ₂, δ₂, natVecToRat_apply] <;> norm_num
  have h2γ₃ : 2 • γ₃ = natVecToRat motzkinBeta := by
    rw [motzkinBeta_eq]
    ext i; fin_cases i <;> simp [γ₃, natVecToRat_apply]
  have hmid1 : γ₁ + δ₁ = 2 • γ₂ := by
    ext i; fin_cases i <;> simp [γ₁, δ₁, γ₂]
  have hmid2 : 2 • δ₂ = γ₃ + δ₃ := by
    ext i; fin_cases i <;> simp [δ₂, γ₃, δ₃] <;> norm_num
  have h0 : 2 • γ₁ = 0 := by simp [γ₁]
  have hsq2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hmul2 : 2 * √2 * √2 = 4 := by
    calc 2 * √2 * √2 = 2 * (√2 * √2) := by ring
      _ = 2 * 2 := by rw [Real.mul_self_sqrt (by norm_num)]
      _ = 4 := by norm_num
  rw [motzkin_circuit_rat_eq, ratBinomSq_eq, ratBinomSq_eq, ratBinomSq_eq,
    h0, hα₂, hmid1, hα₁, hβ, h2γ₃, hmid2, hsq2, hmul2]
  simp only [one_pow, mul_one, sub_eq_add_neg]
  rw [← AddMonoidAlgebra.single_neg, ← AddMonoidAlgebra.single_neg,
    ← AddMonoidAlgebra.single_neg, ← AddMonoidAlgebra.single_neg]
  set p₁ := AddMonoidAlgebra.single (natVecToRat motzkinAlpha1) (1 : ℝ)
  set p₂ := AddMonoidAlgebra.single (natVecToRat motzkinAlpha2) (1 : ℝ)
  set p₀ := AddMonoidAlgebra.single (0 : Fin 2 →₀ ℚ) (1 : ℝ)
  set pβ4 := AddMonoidAlgebra.single (natVecToRat motzkinBeta) (-4 : ℝ)
  set pβ1 := AddMonoidAlgebra.single (natVecToRat motzkinBeta) (1 : ℝ)
  set pβ3 := AddMonoidAlgebra.single (natVecToRat motzkinBeta) (-3 : ℝ)
  set q₁ := AddMonoidAlgebra.single (2 • γ₂) (-2 : ℝ)
  set q₂ := AddMonoidAlgebra.single (γ₃ + δ₃) (-2 : ℝ)
  have hpβ : pβ4 + pβ1 = pβ3 := by
    simp only [pβ4, pβ1, pβ3, ← AddMonoidAlgebra.single_add]; norm_num
  have hq₁ : q₁ + AddMonoidAlgebra.single (2 • γ₂) (2 : ℝ) = 0 := by
    simp only [q₁, ← AddMonoidAlgebra.single_add]; norm_num
  have hq₂ : q₂ + AddMonoidAlgebra.single (γ₃ + δ₃) (2 : ℝ) = 0 := by
    simp only [q₂, ← AddMonoidAlgebra.single_add]; norm_num
  calc p₁ + p₂ + p₀ + pβ3 =
        p₀ + p₂ + p₁ + (pβ4 + pβ1) + (q₁ + AddMonoidAlgebra.single (2 • γ₂) 2) +
          (q₂ + AddMonoidAlgebra.single (γ₃ + δ₃) 2) := by rw [hpβ, hq₁, hq₂]; abel
    _ = _ := by abel

/-- The Motzkin polynomial belongs to `IsRationalSOBS` via its three-square decomposition. -/
theorem motzkin_isRationalSOBS :
    IsRationalSOBS
      (mvToRatPoly
        (circuitPoly (fun _ ↦ (1 : ℝ)) {motzkinAlpha1, motzkinAlpha2, 0} 3 motzkinBeta)) := by
  rw [motzkin_three_square_sobs]
  refine IsRationalSOBS.add (IsRationalSOBS.add ?_ ?_) ?_ <;>
    exact ratBinomSq_isRationalSOBS _ _ (fun i ↦ by fin_cases i <;> norm_num)
      (fun i ↦ by fin_cases i <;> norm_num)

/-- Explicit five-square odd-denominator (`r = 3`) rational SOBS decomposition of the Motzkin
polynomial, with all doubled exponents divisible by `1 / 3` (equivalently `(3 : ℚ) • u ∈ ℕ^2`). -/
theorem motzkin_five_square_sobs :
    let γ₁ : Fin 2 →₀ ℚ := Finsupp.single 0 (4 / 3) + Finsupp.single 1 (2 / 3)
    let δ₁ : Fin 2 →₀ ℚ := Finsupp.single 0 (2 / 3) + Finsupp.single 1 (4 / 3)
    let γ₂ : Fin 2 →₀ ℚ := Finsupp.single 0 2 + Finsupp.single 1 1
    let δ₂ : Fin 2 →₀ ℚ := Finsupp.single 0 (2 / 3) + Finsupp.single 1 (1 / 3)
    let γ₃ : Fin 2 →₀ ℚ := Finsupp.single 0 1 + Finsupp.single 1 2
    let δ₃ : Fin 2 →₀ ℚ := Finsupp.single 0 (1 / 3) + Finsupp.single 1 (2 / 3)
    let γ₄ : Fin 2 →₀ ℚ := Finsupp.single 0 (4 / 3) + Finsupp.single 1 (2 / 3)
    let δ₄ : Fin 2 →₀ ℚ := 0
    let γ₅ : Fin 2 →₀ ℚ := Finsupp.single 0 (2 / 3) + Finsupp.single 1 (4 / 3)
    let δ₅ : Fin 2 →₀ ℚ := 0
    (∀ u ∈ ({γ₁, δ₁, γ₂, δ₂, γ₃, δ₃, γ₄, δ₄, γ₅, δ₅} : Finset (Fin 2 →₀ ℚ)),
      ∀ i, 0 ≤ u i ∧ ∃ k : ℕ, (3 : ℚ) * u i = k) ∧
    mvToRatPoly (circuitPoly (fun _ ↦ (1 : ℝ)) {motzkinAlpha1, motzkinAlpha2, 0} 3 motzkinBeta) =
      ratBinomSq √(3 / 2) √(3 / 2) γ₁ δ₁ + ratBinomSq 1 1 γ₂ δ₂ +
        ratBinomSq 1 1 γ₃ δ₃ + ratBinomSq √(1 / 2) √(1 / 2) γ₄ δ₄ +
        ratBinomSq √(1 / 2) √(1 / 2) γ₅ δ₅ := by
  intro γ₁ δ₁ γ₂ δ₂ γ₃ δ₃ γ₄ δ₄ γ₅ δ₅
  constructor
  · have hpt : ∀ (a b : ℚ) (ka kb : ℕ), 0 ≤ a → 0 ≤ b →
        3 * a = ka → 3 * b = kb → ∀ i : Fin 2,
          0 ≤ (Finsupp.single (0 : Fin 2) a + Finsupp.single (1 : Fin 2) b) i ∧
            ∃ k : ℕ,
              (3 : ℚ) * (Finsupp.single (0 : Fin 2) a + Finsupp.single (1 : Fin 2) b) i = k := by
      intro a b ka kb ha hb hka hkb i
      fin_cases i
      · exact ⟨by simp [ha], ka, by simp [hka]⟩
      · exact ⟨by simp [hb], kb, by simp [hkb]⟩
    intro u hu i
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hpt (4 / 3) (2 / 3) 4 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) i
    · exact hpt (2 / 3) (4 / 3) 2 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) i
    · exact hpt 2 1 6 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) i
    · exact hpt (2 / 3) (1 / 3) 2 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) i
    · exact hpt 1 2 3 6 (by norm_num) (by norm_num) (by norm_num) (by norm_num) i
    · exact hpt (1 / 3) (2 / 3) 1 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) i
    · exact hpt (4 / 3) (2 / 3) 4 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) i
    · exact ⟨le_rfl, 0, by simp [δ₄]⟩
    · exact hpt (2 / 3) (4 / 3) 2 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) i
    · exact ⟨le_rfl, 0, by simp [δ₅]⟩
  · have hα₁ : 2 • γ₂ = natVecToRat motzkinAlpha1 := by
      rw [motzkinAlpha1_eq]
      ext i; fin_cases i <;> simp [γ₂, natVecToRat_apply]; norm_num
    have hα₂ : 2 • γ₃ = natVecToRat motzkinAlpha2 := by
      rw [motzkinAlpha2_eq]
      ext i; fin_cases i <;> simp [γ₃, natVecToRat_apply]; norm_num
    have hβ : γ₁ + δ₁ = natVecToRat motzkinBeta := by
      rw [motzkinBeta_eq]
      ext i; fin_cases i <;> simp [γ₁, δ₁, natVecToRat_apply] <;> norm_num
    have h2γ₁ : 2 • γ₁ = γ₂ + δ₂ := by ext i; fin_cases i <;> simp [γ₁, γ₂, δ₂] <;> norm_num
    have h2δ₁ : 2 • δ₁ = γ₃ + δ₃ := by ext i; fin_cases i <;> simp [δ₁, γ₃, δ₃] <;> norm_num
    have h2γ₄ : 2 • γ₄ = 2 • γ₁ := by ext i; fin_cases i <;> simp [γ₄, γ₁]
    have h2γ₅ : 2 • γ₅ = 2 • δ₁ := by ext i; fin_cases i <;> simp [γ₅, δ₁]
    have h2δ₂ : 2 • δ₂ = γ₄ + δ₄ := by ext i; fin_cases i <;> simp [δ₂, γ₄, δ₄] <;> norm_num
    have h2δ₃ : 2 • δ₃ = γ₅ + δ₅ := by ext i; fin_cases i <;> simp [δ₃, γ₅, δ₅] <;> norm_num
    have h0₄ : 2 • δ₄ = 0 := by simp [δ₄]
    have hsq32 : √(3 / 2) ^ 2 = 3 / 2 := Real.sq_sqrt (by norm_num)
    have hmul32 : 2 * √(3 / 2) * √(3 / 2) = 3 := by
      calc 2 * √(3 / 2) * √(3 / 2) = 2 * (√(3 / 2) * √(3 / 2)) := by ring
        _ = 2 * (3 / 2) := by rw [Real.mul_self_sqrt (by norm_num)]
        _ = 3 := by norm_num
    have hsq12 : √(1 / 2) ^ 2 = 1 / 2 := Real.sq_sqrt (by norm_num)
    have hmul12 : 2 * √(1 / 2) * √(1 / 2) = 1 := by
      calc 2 * √(1 / 2) * √(1 / 2) = 2 * (√(1 / 2) * √(1 / 2)) := by ring
        _ = 2 * (1 / 2) := by rw [Real.mul_self_sqrt (by norm_num)]
        _ = 1 := by norm_num
    rw [motzkin_circuit_rat_eq, ratBinomSq_eq, ratBinomSq_eq, ratBinomSq_eq, ratBinomSq_eq,
      ratBinomSq_eq, hα₁, hα₂, hβ, h2γ₄, h2γ₅, h2γ₁, h2δ₁, h2δ₂, h2δ₃, h0₄,
      hsq32, hmul32, hsq12, hmul12]
    simp only [one_pow, mul_one]
    set p₁ := AddMonoidAlgebra.single (natVecToRat motzkinAlpha1) (1 : ℝ)
    set p₂ := AddMonoidAlgebra.single (natVecToRat motzkinAlpha2) (1 : ℝ)
    set pβ := AddMonoidAlgebra.single (natVecToRat motzkinBeta) (3 : ℝ)
    set u₁ := γ₂ + δ₂
    set u₂ := γ₃ + δ₃
    set v₁ := γ₄ + δ₄
    set v₂ := γ₅ + δ₅
    have hu₁ : AddMonoidAlgebra.single u₁ (3 / 2 : ℝ) + (-AddMonoidAlgebra.single u₁ (2 : ℝ)) +
        AddMonoidAlgebra.single u₁ (1 / 2 : ℝ) = 0 := by
      rw [← AddMonoidAlgebra.single_neg, ← AddMonoidAlgebra.single_add,
        ← AddMonoidAlgebra.single_add]
      norm_num
    have hu₂ : AddMonoidAlgebra.single u₂ (3 / 2 : ℝ) + (-AddMonoidAlgebra.single u₂ (2 : ℝ)) +
        AddMonoidAlgebra.single u₂ (1 / 2 : ℝ) = 0 := by
      rw [← AddMonoidAlgebra.single_neg, ← AddMonoidAlgebra.single_add,
        ← AddMonoidAlgebra.single_add]
      norm_num
    have hv₁ : AddMonoidAlgebra.single v₁ (1 : ℝ) + (-AddMonoidAlgebra.single v₁ (1 : ℝ)) = 0 :=
      add_neg_cancel _
    have hv₂ : AddMonoidAlgebra.single v₂ (1 : ℝ) + (-AddMonoidAlgebra.single v₂ (1 : ℝ)) = 0 :=
      add_neg_cancel _
    have hp0 : AddMonoidAlgebra.single (0 : Fin 2 →₀ ℚ) (1 / 2 : ℝ) +
        AddMonoidAlgebra.single (0 : Fin 2 →₀ ℚ) (1 / 2 : ℝ) =
        AddMonoidAlgebra.single (0 : Fin 2 →₀ ℚ) (1 : ℝ) := by
      rw [← AddMonoidAlgebra.single_add]; norm_num
    calc p₁ + p₂ + AddMonoidAlgebra.single (0 : Fin 2 →₀ ℚ) 1 - pβ
      _ = p₁ + p₂ + (AddMonoidAlgebra.single 0 (1 / 2) + AddMonoidAlgebra.single 0 (1 / 2)) +
            (-pβ) +
            (AddMonoidAlgebra.single u₁ (3 / 2) + -AddMonoidAlgebra.single u₁ 2 +
              AddMonoidAlgebra.single u₁ (1 / 2)) +
            (AddMonoidAlgebra.single u₂ (3 / 2) + -AddMonoidAlgebra.single u₂ 2 +
              AddMonoidAlgebra.single u₂ (1 / 2)) +
            (AddMonoidAlgebra.single v₁ 1 + -AddMonoidAlgebra.single v₁ 1) +
            (AddMonoidAlgebra.single v₂ 1 + -AddMonoidAlgebra.single v₂ 1) := by
          rw [hp0, hu₁, hu₂, hv₁, hv₂]; ring
      _ = _ := by ring

end MotzkinBenchmarks

end Optimization.SONC

