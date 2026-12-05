/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Computability.Automata.GeneratingSeries
public import PaperLib.Computability.Automata.WordCountAsymptotics.MatrixAsymptotics
public import Mathlib.RingTheory.Algebraic.Basic

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exponential-Polynomial Decomposition of Regular Word Counts

This module proves the Salomaa–Soittola theorem (Salomaa and Soittola, *Automata-Theoretic Aspects
of Formal Power Series*, Springer-Verlag, 1978, Chapter II) for the length-`n` word counts
`Language.wordCount L n` of regular languages `L` over finite alphabets, together with concrete
periodic, polynomial-factor, and non-`ℕ`-rational witnesses, all proved under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main results

* `PaperLib.Computability.Automata.WordCountAsymptotics.salomaa_soittola`:
  Salomaa–Soittola exponential-polynomial decomposition for the word counts of any regular language
  over a finite alphabet.
* `PaperLib.Computability.Automata.WordCountAsymptotics.wordCount_examples_and_nonNRational`:
  concrete periodic (`L_even`), nonconstant polynomial-factor (`L_one`), and non-`ℕ`-rational
  `ℚ`-rational (`u(n) = 1 + Re(((3 + 4i)/5)^n)`) counterexample results.

## References

* Arto Salomaa and Matti Soittola, *Automata-Theoretic Aspects of Formal Power Series*,
  Springer-Verlag, New York, 1978, Chapter II, ISBN `978-0-387-90282-1`.
* Jean Berstel and Christophe Reutenauer, *Noncommutative Rational Series with Applications*,
  Cambridge University Press, 2010, DOI `10.1017/cbo9780511760860`.
-/

public section

open Filter Matrix Polynomial
open scoped Matrix Topology

namespace PaperLib.Computability.Automata.WordCountAsymptotics

section DFAWordCount

private def stateLang {α Q : Type*} (M : DFA α Q) (p q : Q) : Language α :=
  {w : List α | M.evalFrom p w = q}

private theorem transitionMatrix_pow_apply_rat {α Q : Type*} [Fintype α] [Fintype Q] [DecidableEq Q]
    (M : DFA α Q) :
    ∀ (n : ℕ) (p q : Q),
      ((Matrix.of fun r s : Q ↦
        ((Finset.univ.filter fun a : α ↦ M.step r a = s).card : ℚ)) ^ n) p q =
        (Language.wordCount (stateLang M p q) n : ℚ)
  | 0, p, q => by
    rw [pow_zero, Matrix.one_apply, Language.wordCount_zero]
    have hev : ([] ∈ stateLang M p q) ↔ p = q := by
      change M.evalFrom p [] = q ↔ p = q
      rw [DFA.evalFrom_nil]
    by_cases h : p = q
    · subst h; simp [hev.mpr rfl]
    · have hnot : [] ∉ stateLang M p q := by rw [hev]; exact h
      simp [h, hnot]
  | n + 1, p, q => by
    rw [pow_succ', Matrix.mul_apply]
    let M' : DFA α Q := { step := M.step, start := M.start, accept := {q} }
    have hM' : ∀ r : Q, stateLang M r q = M'.acceptsFrom r := fun _ ↦ rfl
    have hrec : Language.wordCount (stateLang M p q) (n + 1) =
        ∑ a : α, Language.wordCount (stateLang M (M.step p a) q) n := by
      simpa [hM'] using Language.wordCount_DFA_acceptsFrom M' p n
    rw [hrec, Nat.cast_sum]
    have hfiber : (∑ a : α, (Language.wordCount (stateLang M (M.step p a) q) n : ℚ)) =
        ∑ s : Q, ((Finset.univ.filter fun a : α ↦ M.step p a = s).card : ℚ) *
          (Language.wordCount (stateLang M s q) n : ℚ) := by
      rw [← Finset.sum_fiberwise_of_maps_to (t := (Finset.univ : Finset Q))
        (g := fun a : α ↦ M.step p a) (fun _ _ ↦ Finset.mem_univ _)]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      have heq : ∀ a ∈ Finset.univ.filter (fun a : α ↦ M.step p a = s),
          (Language.wordCount (stateLang M (M.step p a) q) n : ℚ) =
            (Language.wordCount (stateLang M s q) n : ℚ) := fun a ha ↦ by
        rw [(Finset.mem_filter.mp ha).2]
      rw [Finset.sum_congr rfl heq, Finset.sum_const, nsmul_eq_mul]
    rw [hfiber]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [Matrix.of_apply, transitionMatrix_pow_apply_rat M n s q]

private theorem wordCount_accepts_eq_bilin {α Q : Type*} [Fintype α] [Fintype Q] [DecidableEq Q]
    (M : DFA α Q) (n : ℕ) :
    let A : Matrix Q Q ℚ := Matrix.of fun r s : Q ↦
      ((Finset.univ.filter fun a : α ↦ M.step r a = s).card : ℚ)
    let x : Q → ℚ := fun p ↦ if p = M.start then 1 else 0
    let y : Q → ℚ := fun q ↦ @ite ℚ (q ∈ M.accept) (Classical.propDecidable _) 1 0
    (Language.wordCount M.accepts n : ℚ) = x ⬝ᵥ (A ^ n *ᵥ y) := by
  classical
  intro A x y
  have hbilin : x ⬝ᵥ (A ^ n *ᵥ y) =
      ∑ q ∈ Finset.univ.filter (· ∈ M.accept), (A ^ n) M.start q := by
    simp only [dotProduct, Matrix.mulVec]
    have hsum_start :
        (∑ p : Q, x p * ∑ q : Q, (A ^ n) p q * y q) = ∑ q : Q, (A ^ n) M.start q * y q := by
      rw [Finset.sum_eq_single M.start]
      · simp [x]
      · intro p _ hp; simp [x, hp]
      · intro hnot; exact absurd (Finset.mem_univ M.start) hnot
    rw [hsum_start, ← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset Q) (· ∈ M.accept)]
    have hzero : ∑ q ∈ Finset.univ.filter (· ∉ M.accept), (A ^ n) M.start q * y q = 0 :=
      Finset.sum_eq_zero fun q hq ↦ by simp [y, (Finset.mem_filter.mp hq).2]
    rw [hzero, add_zero]
    refine Finset.sum_congr rfl fun q hq ↦ ?_
    simp [y, (Finset.mem_filter.mp hq).2]
  rw [hbilin]
  have hpow : ∑ q ∈ Finset.univ.filter (· ∈ M.accept), (A ^ n) M.start q =
      ∑ q ∈ Finset.univ.filter (· ∈ M.accept),
        (Language.wordCount (stateLang M M.start q) n : ℚ) :=
    Finset.sum_congr rfl fun q _ ↦ transitionMatrix_pow_apply_rat M n M.start q
  rw [hpow, ← Nat.cast_sum]
  congr 1
  have : Fintype {w : List α // w ∈ M.accepts ∧ w.length = n} :=
    (Language.finite_words_of_length M.accepts n).fintype
  have : ∀ q : {q : Q // q ∈ M.accept},
      Fintype {w : List α // w ∈ stateLang M M.start q.1 ∧ w.length = n} := fun q ↦
    (Language.finite_words_of_length (stateLang M M.start q.1) n).fintype
  let e : {w : List α // w ∈ M.accepts ∧ w.length = n} ≃
      Σ q : {q : Q // q ∈ M.accept},
        {w : List α // w ∈ stateLang M M.start q.1 ∧ w.length = n} :=
    { toFun := fun w ↦ ⟨⟨M.evalFrom M.start w.1, w.2.1⟩, ⟨w.1, rfl, w.2.2⟩⟩
      invFun := fun ⟨q, w⟩ ↦
        ⟨w.1, show w.1 ∈ M.accepts by
          change M.evalFrom M.start w.1 ∈ M.accept
          have hw : M.evalFrom M.start w.1 = q.1 := w.2.1
          rw [hw]; exact q.2, w.2.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨⟨_, _⟩, ⟨_, hw1, _⟩⟩ ↦ by cases hw1; rfl }
  rw [Language.wordCount_def, Nat.card_eq_fintype_card]
  refine (Fintype.card_congr e).trans ?_
  rw [Fintype.card_sigma]
  have hsub : ∑ q : {q : Q // q ∈ M.accept},
      Fintype.card {w : List α // w ∈ stateLang M M.start q.1 ∧ w.length = n} =
      ∑ q ∈ Finset.univ.filter (· ∈ M.accept), Language.wordCount (stateLang M M.start q) n := by
    have heach : ∀ q : {q : Q // q ∈ M.accept},
        Fintype.card {w : List α // w ∈ stateLang M M.start q.1 ∧ w.length = n} =
          Language.wordCount (stateLang M M.start q.1) n := fun q ↦ by
      rw [Language.wordCount_def, Nat.card_eq_fintype_card]
      exact Fintype.card_congr (Equiv.refl _)
    simp_rw [heach]
    exact (Finset.sum_subtype (Finset.univ.filter (· ∈ M.accept))
      (fun q ↦ Finset.mem_filter.trans (and_iff_right (Finset.mem_univ q)))
      (fun q ↦ Language.wordCount (stateLang M M.start q) n)).symm
  exact hsub

end DFAWordCount

section RegularSalomaaSoittola

/-- **Salomaa–Soittola Theorem for Regular Languages**: for every regular language `L` over a
finite alphabet `α`, there exist `n₀ ≥ 0` and period `r ≥ 1` such that for every residue `j < r`,
either `Language.wordCount L n = 0` for all `n ≥ n₀` with `n % r = j`, or there exist a positive
real algebraic number `α_j > 0`, a nonzero real polynomial `p_j ∈ ℝ[X]` with algebraic
coefficients, a finite index type `I_j`, complex algebraic numbers `α_{i,j} ∈ ℂ` with
`‖α_{i,j}‖ < α_j`, and complex polynomials `p_{i,j} ∈ ℂ[X]` with algebraic coefficients such that
`Language.wordCount L n = p_j(n) α_j^n + ∑_i p_{i,j}(n) α_{i,j}^n` for all `n ≥ n₀` with
`n % r = j`. -/
theorem salomaa_soittola {α : Type*} [Finite α] (L : Language α) (hL : L.IsRegular) :
    ∃ (n₀ r : ℕ), 1 ≤ r ∧
      ∀ j < r,
        (∀ n : ℕ, n₀ ≤ n → n % r = j → Language.wordCount L n = 0) ∨
        ∃ (αj : ℝ) (pj : Polynomial ℝ) (I : Type) (_ : Fintype I)
          (αij : I → ℂ) (pij : I → Polynomial ℂ),
          0 < αj ∧ IsAlgebraic ℚ αj ∧ pj ≠ 0 ∧ (∀ k : ℕ, IsAlgebraic ℚ (pj.coeff k)) ∧
          (∀ i : I, IsAlgebraic ℚ (αij i) ∧ ‖αij i‖ < αj ∧
            ∀ k : ℕ, IsAlgebraic ℚ ((pij i).coeff k)) ∧
          ∀ n : ℕ, n₀ ≤ n → n % r = j →
            ((Language.wordCount L n : ℕ) : ℂ) =
              ((pj.eval (n : ℝ) * αj ^ n : ℝ) : ℂ) +
                ∑ i : I, (pij i).eval (n : ℂ) * (αij i) ^ n := by
  classical
  have : Fintype α := Fintype.ofFinite α
  obtain ⟨Q, hQ_fin, M, rfl⟩ := hL
  let A : Matrix Q Q ℚ := Matrix.of fun r s : Q ↦
    ((Finset.univ.filter fun a : α ↦ M.step r a = s).card : ℚ)
  let x : Q → ℚ := fun p ↦ if p = M.start then 1 else 0
  let y : Q → ℚ := fun q ↦ @ite ℚ (q ∈ M.accept) (Classical.propDecidable _) 1 0
  have hA : ∀ p q, 0 ≤ A p q := fun p q ↦ Nat.cast_nonneg _
  have hx : ∀ p, 0 ≤ x p := fun p ↦ by dsimp only [x]; split_ifs <;> norm_num
  have hy : ∀ q, 0 ≤ y q := fun q ↦ by dsimp only [y]; split_ifs <;> norm_num
  obtain ⟨n₀, r, hr_pos, hmat⟩ := salomaa_soittola_matrix A hA x y hx hy
  refine ⟨n₀, r, hr_pos, fun j hj ↦ ?_⟩
  rcases hmat j hj with hzero | ⟨αj, pj, I, hIfin, αij, pij, hαj_pos, hαj_alg, hpj_ne, hpj_alg,
    hsub, hexp⟩
  · left
    intro n hn hmod
    have h0 := hzero n hn hmod
    rw [← wordCount_accepts_eq_bilin M n] at h0
    exact Nat.cast_eq_zero.mp h0
  · right
    refine ⟨αj, pj, I, hIfin, αij, pij, hαj_pos, hαj_alg, hpj_ne, hpj_alg, hsub, fun n hn hmod ↦ ?_⟩
    have hbilin : ((Language.wordCount M.accepts n : ℕ) : ℂ) =
        ((x ⬝ᵥ (A ^ n *ᵥ y) : ℚ) : ℂ) := by
      rw [← wordCount_accepts_eq_bilin M n]; simp
    rw [hbilin]
    exact hexp n hn hmod

end RegularSalomaaSoittola

section Witnesses

private theorem tendsto_finset_sum_seq_w {α E : Type*} [AddCommMonoid E] [TopologicalSpace E]
    [ContinuousAdd E] (s : Finset α) {f : α → ℕ → E} {L : α → E}
    (hf : ∀ a ∈ s, Tendsto (f a) atTop (𝓝 (L a))) :
    Tendsto (fun n ↦ ∑ a ∈ s, f a n) atTop (𝓝 (∑ a ∈ s, L a)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

private theorem tendsto_natCast_pow_mul_geom_zero_w {k : ℕ} {r : ℂ} (hr : ‖r‖ < 1) :
    Tendsto (fun m : ℕ ↦ (m : ℂ) ^ k * r ^ m) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hnorm : (fun m : ℕ ↦ ‖(m : ℂ) ^ k * r ^ m‖) = fun m : ℕ ↦ (m : ℝ) ^ k * ‖r‖ ^ m := by
    ext m; simp
  rw [hnorm]
  exact tendsto_pow_const_mul_const_pow_of_abs_lt_one k
    (by simpa [abs_of_nonneg (norm_nonneg r)] using hr)

private theorem tendsto_poly_eval_mul_geom_zero_w (P : Polynomial ℂ) {r : ℂ} (hr : ‖r‖ < 1) :
    Tendsto (fun m : ℕ ↦ P.eval (m : ℂ) * r ^ m) atTop (𝓝 0) := by
  have heq : (fun m : ℕ ↦ P.eval (m : ℂ) * r ^ m) =
      fun m : ℕ ↦ ∑ k ∈ P.support, P.coeff k * ((m : ℂ) ^ k * r ^ m) := by
    ext m
    rw [Polynomial.eval_eq_sum, Polynomial.sum_def, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  rw [heq]
  have hsum : Tendsto (fun m : ℕ ↦ ∑ k ∈ P.support, P.coeff k * ((m : ℂ) ^ k * r ^ m))
      atTop (𝓝 (∑ _k ∈ P.support, (0 : ℂ))) :=
    tendsto_finset_sum_seq_w P.support fun k _ ↦ by
      simpa using (tendsto_natCast_pow_mul_geom_zero_w (k := k) hr).const_mul (P.coeff k)
  simpa using hsum

private theorem poly_natDegree_eq_zero_of_eventually_abs_le_w (T : Polynomial ℝ) {C : ℝ}
    (_hC : 0 ≤ C) (hT : ∀ᶠ m : ℕ in atTop, |T.eval (m : ℝ)| ≤ C) : T.natDegree = 0 := by
  by_contra hdeg
  have hne : T ≠ 0 := fun h0 ↦ hdeg (by simp [h0])
  let d := T.natDegree
  have hdiv_lead : Tendsto (fun m : ℕ ↦ T.eval (m : ℝ) / (m : ℝ) ^ d) atTop (𝓝 T.leadingCoeff) := by
    have heq : ∀ᶠ m : ℕ in atTop,
        ∑ k ∈ Finset.range (d + 1), T.coeff k * ((m : ℝ) ^ k / (m : ℝ) ^ d) =
          T.eval (m : ℝ) / (m : ℝ) ^ d := by
      filter_upwards [eventually_ge_atTop 1] with m _
      rw [Polynomial.eval_eq_sum_range, Finset.sum_div]
      refine Finset.sum_congr rfl fun k _ ↦ by ring
    refine Tendsto.congr' heq ?_
    have hsum : Tendsto (fun m : ℕ ↦ ∑ k ∈ Finset.range (d + 1),
          T.coeff k * ((m : ℝ) ^ k / (m : ℝ) ^ d))
        atTop (𝓝 (∑ k ∈ Finset.range (d + 1), if k = d then T.coeff k else 0)) := by
      refine tendsto_finset_sum_seq_w (Finset.range (d + 1)) fun k hk ↦ ?_
      rw [Finset.mem_range] at hk
      by_cases hkd : k = d
      · subst hkd; simp only [↓reduceIte]
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [eventually_ge_atTop 1] with m hm
        rw [div_self (pow_ne_zero d (Nat.cast_ne_zero.mpr (by omega))), mul_one]
      · simp only [hkd, ↓reduceIte]
        have hlt : k < d := lt_of_le_of_ne (Nat.lt_succ_iff.mp hk) hkd
        have hev : ∀ᶠ m : ℕ in atTop,
            T.coeff k * ((m : ℝ) ^ (d - k))⁻¹ = T.coeff k * ((m : ℝ) ^ k / (m : ℝ) ^ d) := by
          filter_upwards [eventually_ge_atTop 1] with m hm
          have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          have hsub : d = k + (d - k) := (Nat.add_sub_cancel' hlt.le).symm
          symm
          conv_lhs => rw [hsub, pow_add, div_mul_eq_div_div, div_self (pow_ne_zero k hm0), one_div]
        have hpow_inf : Tendsto (fun m : ℕ ↦ (m : ℝ) ^ (d - k)) atTop atTop :=
          (tendsto_pow_atTop (by omega : d - k ≠ 0)).comp tendsto_natCast_atTop_atTop
        refine Tendsto.congr' hev ?_
        simpa using (tendsto_inv_atTop_zero.comp hpow_inf).const_mul (T.coeff k)
    have hsum_val : (∑ k ∈ Finset.range (d + 1), if k = d then T.coeff k else 0) =
        T.leadingCoeff := by
      simp only [Finset.sum_ite_eq', Finset.mem_range, Nat.lt_succ_self, ↓reduceIte]; rfl
    rwa [hsum_val] at hsum
  have hdiv_zero : Tendsto (fun m : ℕ ↦ T.eval (m : ℝ) / (m : ℝ) ^ d) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hpow_inf : Tendsto (fun m : ℕ ↦ (m : ℝ) ^ d) atTop atTop :=
      (tendsto_pow_atTop hdeg).comp tendsto_natCast_atTop_atTop
    have hC0 : Tendsto (fun m : ℕ ↦ C * ((m : ℝ) ^ d)⁻¹) atTop (𝓝 0) := by
      simpa using (tendsto_inv_atTop_zero.comp hpow_inf).const_mul C
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hC0
    filter_upwards [hT, eventually_ge_atTop 1] with m hm hm1
    have hm0 : (0 : ℝ) < m := Nat.cast_pos.mpr hm1
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (pow_pos hm0 d), div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right hm (by positivity)
  exact Polynomial.leadingCoeff_ne_zero.mpr hne (tendsto_nhds_unique hdiv_lead hdiv_zero)

private theorem poly_eq_zero_of_tendsto_nat_zero_w (T : Polynomial ℝ)
    (hT : Tendsto (fun m : ℕ ↦ T.eval (m : ℝ)) atTop (𝓝 0)) : T = 0 := by
  have hbdd : ∀ᶠ m : ℕ in atTop, |T.eval (m : ℝ)| ≤ 1 := by
    filter_upwards [hT.abs.eventually (Iio_mem_nhds (by norm_num : |(0 : ℝ)| < 1))] with m hm
    exact hm.le
  have hconst := Polynomial.eq_C_of_natDegree_eq_zero
    (poly_natDegree_eq_zero_of_eventually_abs_le_w T zero_le_one hbdd)
  have hlim_c : Tendsto (fun m : ℕ ↦ T.eval (m : ℝ)) atTop (𝓝 (T.coeff 0)) := by
    have : (fun m : ℕ ↦ T.eval (m : ℝ)) = fun _ ↦ T.coeff 0 := by
      ext m; conv_lhs => rw [hconst, Polynomial.eval_C]
    rw [this]; exact tendsto_const_nhds
  rw [hconst, tendsto_nhds_unique hlim_c hT, Polynomial.C_0]

private def gaussianPowPair : ℕ → ℤ × ℤ
  | 0 => (1, 0)
  | r + 1 =>
    let p := gaussianPowPair r
    (3 * p.1 - 4 * p.2, 4 * p.1 + 3 * p.2)

private theorem gaussianPowPair_mod5 :
    ∀ r : ℕ, 1 ≤ r →
      ((gaussianPowPair r).1 : ℤ) ≡ 3 [ZMOD 5] ∧ ((gaussianPowPair r).2 : ℤ) ≡ 4 [ZMOD 5]
  | 0, hr => by omega
  | 1, _ => by constructor <;> decide
  | r + 2, _ => by
    obtain ⟨ih1, ih2⟩ := gaussianPowPair_mod5 (r + 1) (by omega)
    dsimp only [gaussianPowPair]
    exact ⟨((ih1.mul_left 3).sub (ih2.mul_left 4)).trans (by decide),
      ((ih1.mul_left 4).add (ih2.mul_left 3)).trans (by decide)⟩

private theorem gaussianPowPair_complex (r : ℕ) :
    ((3 + 4 * Complex.I : ℂ) ^ r) =
      ((gaussianPowPair r).1 : ℂ) + ((gaussianPowPair r).2 : ℂ) * Complex.I := by
  induction r with
  | zero => simp [gaussianPowPair]
  | succ r ih =>
    rw [pow_succ, ih]
    dsimp only [gaussianPowPair]
    push_cast
    ring_nf
    rw [Complex.I_sq]
    ring

private def ratCosSin : ℕ → ℚ × ℚ
  | 0 => (1, 0)
  | n + 1 =>
    let p := ratCosSin n
    ((3 / 5 : ℚ) * p.1 - (4 / 5 : ℚ) * p.2, (4 / 5 : ℚ) * p.1 + (3 / 5 : ℚ) * p.2)

private theorem ratCosSin_sq_add_sq (n : ℕ) :
    (ratCosSin n).1 ^ 2 + (ratCosSin n).2 ^ 2 = 1 := by
  induction n with
  | zero => simp [ratCosSin]
  | succ n ih =>
    dsimp only [ratCosSin]
    linarith [show (((3 / 5 : ℚ) * (ratCosSin n).1 - (4 / 5 : ℚ) * (ratCosSin n).2) ^ 2 +
      ((4 / 5 : ℚ) * (ratCosSin n).1 + (3 / 5 : ℚ) * (ratCosSin n).2) ^ 2) =
      (ratCosSin n).1 ^ 2 + (ratCosSin n).2 ^ 2 by ring]

private theorem ratCosSin_zeta_pow (n : ℕ) :
    let ζ : ℂ := ((3 : ℂ) + 4 * Complex.I) / 5
    ζ ^ n = ((ratCosSin n).1 : ℂ) + ((ratCosSin n).2 : ℂ) * Complex.I ∧
    (starRingEnd ℂ ζ) ^ n = ((ratCosSin n).1 : ℂ) - ((ratCosSin n).2 : ℂ) * Complex.I := by
  intro ζ
  induction n with
  | zero => simp [ratCosSin]
  | succ n ih =>
    have hζ_conj : starRingEnd ℂ ζ = ((3 : ℂ) - 4 * Complex.I) / 5 := by
      dsimp only [ζ]
      simp only [map_div₀, map_add, map_mul, Complex.conj_I, map_ofNat]
      ring
    refine ⟨?_, ?_⟩
    · rw [pow_succ, ih.1]
      dsimp only [ζ, ratCosSin]
      push_cast
      ring_nf
      rw [Complex.I_sq]
      ring
    · rw [pow_succ, ih.2, hζ_conj]
      dsimp only [ratCosSin]
      push_cast
      ring_nf
      rw [Complex.I_sq]
      ring

private theorem ratCosSin_recurrence (n : ℕ) :
    (ratCosSin (n + 2)).1 = (6 / 5 : ℚ) * (ratCosSin (n + 1)).1 - (ratCosSin n).1 := by
  dsimp only [ratCosSin]
  ring

/-- **Periodic, Polynomial-Factor, and Non-`ℕ`-Rational Examples**:
1. Over `Bool`, the even-length language `L_even = {w | w.length % 2 = 0}` is regular with
   `wordCount L_even n = 2^n` for even `n` and `0` for odd `n`.
2. Over `Bool`, the language `L_one = {w | w.count true = 1}` of binary words containing `true`
   exactly once is regular with `wordCount L_one n = n`.
3. With `ζ = (3 + 4i)/5`, `u(n) = 1 + (ζ^n + ζ̄^n)/2` lies in `ℚ ∩ [0, 2]` and satisfies the
   rational linear recurrence `u(n + 3) = (11/5) u(n + 2) - (11/5) u(n + 1) + u(n)`, yet for
   every `n₀` and `r ≥ 1`, the residue-`0` subsequence `u(r * m)` satisfies neither the zero nor
   exponential-polynomial case of `salomaa_soittola_matrix`. -/
theorem wordCount_examples_and_nonNRational :
    let L_even : Language Bool := {w : List Bool | w.length % 2 = 0};
    let L_one : Language Bool := {w : List Bool | w.count true = 1};
    let ζ : ℂ := ((3 : ℂ) + 4 * Complex.I) / 5;
    (L_even.IsRegular ∧
      ∀ n : ℕ, Language.wordCount L_even n = if n % 2 = 0 then 2 ^ n else 0) ∧
    (L_one.IsRegular ∧ ∀ n : ℕ, Language.wordCount L_one n = n) ∧
    (∃ u : ℕ → ℚ,
      (∀ n : ℕ, (u n : ℂ) = 1 + (ζ ^ n + (starRingEnd ℂ ζ) ^ n) / 2) ∧
      (∀ n : ℕ, 0 ≤ u n ∧ u n ≤ 2) ∧
      (∀ n : ℕ, u (n + 3) = (11 / 5 : ℚ) * u (n + 2) - (11 / 5 : ℚ) * u (n + 1) + u n) ∧
      ¬ ∃ (n₀ r : ℕ), 1 ≤ r ∧
        ((∀ n : ℕ, n₀ ≤ n → n % r = 0 → u n = 0) ∨
        ∃ (α₀ : ℝ) (p₀ : Polynomial ℝ) (I : Type) (_ : Fintype I)
          (αi : I → ℂ) (pi : I → Polynomial ℂ),
          0 < α₀ ∧ p₀ ≠ 0 ∧ (∀ i : I, ‖αi i‖ < α₀) ∧
          ∀ n : ℕ, n₀ ≤ n → n % r = 0 →
            ((u n : ℚ) : ℂ) =
              ((p₀.eval (n : ℝ) * α₀ ^ n : ℝ) : ℂ) +
                ∑ i : I, (pi i).eval (n : ℂ) * (αi i) ^ n)) := by
  intro L_even L_one ζ
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · let M : DFA Bool (Fin 2) :=
      { step := fun q _ ↦ q + 1
        start := 0
        accept := {0} }
    refine ⟨Fin 2, inferInstance, M, ?_⟩
    ext w
    have heval : ∀ (w : List Bool) (q : Fin 2),
        M.evalFrom q w = q + if w.length % 2 = 0 then (0 : Fin 2) else 1 := by
      intro w
      induction w with
      | nil => intro q; simp [M]
      | cons a w ih =>
        intro q
        simp only [DFA.evalFrom_cons, List.length_cons, ih, M]
        by_cases hw : w.length % 2 = 0
        · have hw1 : (w.length + 1) % 2 ≠ 0 := by omega
          simp only [hw, hw1, ↓reduceIte]
          fin_cases q <;> decide
        · have hw1 : (w.length + 1) % 2 = 0 := by omega
          simp only [hw, hw1, ↓reduceIte]
          fin_cases q <;> decide
    change M.evalFrom 0 w ∈ ({0} : Set (Fin 2)) ↔ w.length % 2 = 0
    rw [heval, zero_add, Set.mem_singleton_iff]
    by_cases hw : w.length % 2 = 0 <;> simp [hw]
  · intro n
    by_cases hn : n % 2 = 0
    · have hset : {w : List Bool | w ∈ L_even ∧ w.length = n} =
          {w : List Bool | w ∈ (⊤ : Language Bool) ∧ w.length = n} := by
        ext w
        exact ⟨fun ⟨_, h⟩ ↦ ⟨trivial, h⟩,
          fun ⟨_, h⟩ ↦ ⟨by change w.length % 2 = 0; rw [h]; exact hn, h⟩⟩
      simp only [hn, ↓reduceIte]
      rw [← Language.wordCount_top_bool n, Language.wordCount_def, Language.wordCount_def, hset]
    · simp only [hn, ↓reduceIte, Language.wordCount_def]
      have hemp : {w : List Bool | w ∈ L_even ∧ w.length = n} = ∅ := by
        ext w
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
        intro h1 h2; subst h2; exact hn h1
      rw [hemp]
      simp
  · let M : DFA Bool (Fin 3) :=
      { step := fun q a ↦ if !a then q else if q = 0 then 1 else 2
        start := 0
        accept := {1} }
    refine ⟨Fin 3, inferInstance, M, ?_⟩
    have heval_zero : ∀ w : List Bool, M.evalFrom 0 w = 0 ↔ w.count true = 0 := by
      intro w
      suffices h : ∀ q : Fin 3,
          (q = 0 → (M.evalFrom q w = 0 ↔ w.count true = 0)) ∧
          (q ≠ 0 → M.evalFrom q w ≠ 0) from (h 0).1 rfl
      induction w with
      | nil =>
        intro q
        refine ⟨fun hq ↦ by simp [hq], fun hq ↦ by simpa using hq⟩
      | cons a w ih =>
        intro q
        cases a
        · have hstep : M.step q false = q := by simp [M]
          refine ⟨fun hq ↦ ?_, fun hq ↦ ?_⟩
          · rw [DFA.evalFrom_cons, hstep]
            simpa using (ih q).1 hq
          · rw [DFA.evalFrom_cons, hstep]
            exact (ih q).2 hq
        · refine ⟨fun hq ↦ ?_, fun hq ↦ ?_⟩
          · have hstep : M.step q true = 1 := by simp [M, hq]
            rw [DFA.evalFrom_cons, hstep]
            have hne0 : (1 : Fin 3) ≠ 0 := by decide
            have hnot := (ih 1).2 hne0
            simp [hnot]
          · have hstep : M.step q true = if q = 0 then 1 else 2 := by simp [M]
            rw [DFA.evalFrom_cons, hstep]
            split_ifs
            · exact (ih 1).2 (by decide)
            · exact (ih 2).2 (by decide)
    have heval : ∀ (w : List Bool) (q : Fin 3),
        (q = 0 → (M.evalFrom q w = 1 ↔ w.count true = 1)) ∧
        (q = 1 → (M.evalFrom q w = 1 ↔ w.count true = 0)) ∧
        (q = 2 → M.evalFrom q w = 2) := by
      intro w
      induction w with
      | nil =>
        intro q
        refine ⟨fun hq ↦ by simp [hq], fun hq ↦ by simp [hq], fun hq ↦ by simp [hq]⟩
      | cons a w ih =>
        intro q
        cases a
        · have hstep : M.step q false = q := by simp [M]
          refine ⟨fun hq ↦ ?_, fun hq ↦ ?_, fun hq ↦ ?_⟩
          · rw [DFA.evalFrom_cons, hstep]; simpa using (ih q).1 hq
          · rw [DFA.evalFrom_cons, hstep]; simpa using (ih q).2.1 hq
          · rw [DFA.evalFrom_cons, hstep]; exact (ih q).2.2 hq
        · refine ⟨fun hq ↦ ?_, fun hq ↦ ?_, fun hq ↦ ?_⟩
          · have hstep : M.step q true = 1 := by simp [M, hq]
            rw [DFA.evalFrom_cons, hstep, List.count_cons_self]
            simpa using (ih 1).2.1 rfl
          · have hstep : M.step q true = 2 := by simp [M, hq]
            rw [DFA.evalFrom_cons, hstep, List.count_cons_self]
            constructor
            · intro h; rw [(ih 2).2.2 rfl] at h; exact absurd h (by decide)
            · intro h; omega
          · have hstep : M.step q true = 2 := by simp [M, hq]
            rw [DFA.evalFrom_cons, hstep]
            exact (ih 2).2.2 rfl
    ext w
    change M.evalFrom 0 w ∈ ({1} : Set (Fin 3)) ↔ w.count true = 1
    rw [Set.mem_singleton_iff]
    exact (heval w 0).1 rfl
  · intro n
    have : Fintype {w : List Bool // w ∈ L_one ∧ w.length = n} :=
      (Language.finite_words_of_length L_one n).fintype
    let toL : Fin n → {w : List Bool // w ∈ L_one ∧ w.length = n} := fun i ↦
      ⟨List.ofFn (fun k : Fin n ↦ decide (k = i)), by
        constructor
        · change (List.ofFn fun k : Fin n ↦ decide (k = i)).count true = 1
          rw [List.count_ofFn, Finset.card_eq_one]
          exact ⟨i, by ext k; simp⟩
        · simp⟩
    let ofL : {w : List Bool // w ∈ L_one ∧ w.length = n} → Fin n := fun w ↦
      ⟨w.1.idxOf true,
        (List.idxOf_lt_length_of_mem (List.count_pos_iff.mp (by rw [w.2.1]; decide))).trans_eq
          w.2.2⟩
    let e : Fin n ≃ {w : List Bool // w ∈ L_one ∧ w.length = n} :=
      { toFun := toL
        invFun := ofL
        left_inv := fun i ↦ by
          ext
          dsimp only [ofL, toL]
          have hget : (List.ofFn fun k : Fin n ↦ decide (k = i))[i.1]'(by simp) = true := by
            simp
          have hmem : true ∈ List.ofFn fun k : Fin n ↦ decide (k = i) :=
            List.mem_of_getElem hget
          have hlt := List.idxOf_lt_length_of_mem hmem
          have hget_idx := List.getElem_idxOf hlt
          simp only [List.getElem_ofFn, decide_eq_true_eq] at hget_idx
          exact congrArg Fin.val hget_idx
        right_inv := fun w ↦ by
          ext1
          apply List.ext_getElem
          · simp [toL, w.2.2]
          · intro k hk1 hk2
            have hk_lt : k < n := by simpa [toL] using hk1
            simp only [toL, List.getElem_ofFn, ofL, Fin.ext_iff]
            have hcnt : w.1.count true = 1 := w.2.1
            have hmem : true ∈ w.1 := List.count_pos_iff.mp (by rw [hcnt]; decide)
            have hidx_lt : w.1.idxOf true < w.1.length := List.idxOf_lt_length_of_mem hmem
            have hget_idx : w.1[w.1.idxOf true]'hidx_lt = true := List.getElem_idxOf hidx_lt
            by_cases hki : k = w.1.idxOf true
            · subst hki; simp [hget_idx]
            · simp only [decide_eq_false hki]
              symm
              by_contra htrue
              have hwk : w.1[k]'hk2 = true := by
                cases h : w.1[k]'hk2 <;> simp_all
              have hle : 2 ≤ w.1.count true := by
                have h2 : ({⟨k, hk2⟩, ⟨w.1.idxOf true, hidx_lt⟩} : Finset (Fin w.1.length)).card ≤
                    (Finset.univ.filter fun j : Fin w.1.length ↦ w.1[j.1] = true).card := by
                  refine Finset.card_le_card fun j hj ↦ ?_
                  simp only [Finset.mem_insert, Finset.mem_singleton] at hj
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                  rcases hj with rfl | rfl <;> assumption
                have hcard2 : ({⟨k, hk2⟩, ⟨w.1.idxOf true, hidx_lt⟩} :
                    Finset (Fin w.1.length)).card = 2 :=
                  Finset.card_pair (fun h ↦ hki (congrArg Fin.val h))
                have hcnt_eq : w.1.count true =
                    (Finset.univ.filter fun j : Fin w.1.length ↦ w.1[j.1] = true).card := by
                  conv_lhs => rw [← @List.ofFn_getElem _ w.1, List.count_ofFn]
                omega
              omega }
    rw [Language.wordCount_def, Nat.card_eq_fintype_card]
    exact (Fintype.card_congr e).symm.trans (Fintype.card_fin n)
  · refine ⟨fun n ↦ 1 + (ratCosSin n).1, ?_, ?_, ?_, ?_⟩
    · intro n
      have ⟨h1, h2⟩ := ratCosSin_zeta_pow n
      rw [h1, h2]
      push_cast
      ring
    · intro n
      have hsq := ratCosSin_sq_add_sq n
      have hle1 : (ratCosSin n).1 ^ 2 ≤ 1 := by linarith [sq_nonneg (ratCosSin n).2]
      have habs : |(ratCosSin n).1| ≤ 1 := by
        rw [← sq_le_one_iff_abs_le_one]; exact hle1
      obtain ⟨hlow, hup⟩ := abs_le.mp habs
      exact ⟨by linarith, by linarith⟩
    · intro n
      have hr1 := ratCosSin_recurrence n
      have hr2 := ratCosSin_recurrence (n + 1)
      linarith
    · rintro ⟨n₀, r, hr_pos, hcases⟩
      let m₀ : ℕ := n₀ + 1
      have hrm_ge : ∀ m : ℕ, m₀ ≤ m → n₀ ≤ r * m ∧ (r * m) % r = 0 := fun m hm ↦
        ⟨le_trans (by omega : n₀ ≤ m) (Nat.le_mul_of_pos_left m hr_pos), Nat.mul_mod_right r m⟩
      let z : ℂ := ζ ^ r
      have hz_eq : z = ((((gaussianPowPair r).1 : ℝ) / (5 : ℝ) ^ r : ℝ) : ℂ) +
          ((((gaussianPowPair r).2 : ℝ) / (5 : ℝ) ^ r : ℝ) : ℂ) * Complex.I := by
        dsimp only [z, ζ]
        rw [div_pow, gaussianPowPair_complex r]
        push_cast
        ring
      have hz_im : z.im ≠ 0 := by
        have him : z.im = ((gaussianPowPair r).2 : ℝ) / (5 : ℝ) ^ r := by
          rw [hz_eq, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
            Complex.ofReal_im, Complex.I_im, Complex.I_re]
          ring
        rw [him]
        have hb4 := (gaussianPowPair_mod5 r hr_pos).2
        have hb0 : (gaussianPowPair r).2 ≠ 0 := by
          intro h0; rw [h0] at hb4; exact absurd hb4 (by decide)
        exact div_ne_zero (Int.cast_ne_zero.mpr hb0) (pow_ne_zero r (by norm_num))
      have hζ_norm : ‖ζ‖ = 1 := by
        dsimp only [ζ]
        rw [norm_div, show ‖(5 : ℂ)‖ = 5 by norm_num]
        have hnsq34 : Complex.normSq ((3 : ℂ) + 4 * Complex.I) = 25 := by
          rw [Complex.normSq_apply]
          simp [Complex.add_re, Complex.mul_re, Complex.add_im]
          norm_num
        have h34 : ‖(3 : ℂ) + 4 * Complex.I‖ = 5 := by
          rw [Complex.norm_def, hnsq34, show (25 : ℝ) = 5 ^ 2 by norm_num,
            Real.sqrt_sq (by norm_num)]
        rw [h34, div_self (by norm_num)]
      have hz_norm : ‖z‖ = 1 := by dsimp only [z]; rw [norm_pow, hζ_norm, one_pow]
      have hz_re_lt : z.re < 1 := by
        have hnsq : Complex.normSq z = 1 := by rw [Complex.normSq_eq_norm_sq, hz_norm]; norm_num
        rw [Complex.normSq_apply] at hnsq
        have him_pos : 0 < z.im * z.im := mul_self_pos.mpr hz_im
        nlinarith
      have hzm_norm : ∀ m : ℕ, ‖z ^ m‖ = 1 := fun m ↦ by rw [norm_pow, hz_norm, one_pow]
      have hu_eq : ∀ m : ℕ, ((1 + (ratCosSin (r * m)).1 : ℚ) : ℝ) = 1 + (z ^ m).re := by
        intro m
        have hzm : z ^ m = ζ ^ (r * m) := by dsimp only [z]; rw [← pow_mul]
        have hrat := (ratCosSin_zeta_pow (r * m)).1
        have hre : (z ^ m).re = ((ratCosSin (r * m)).1 : ℝ) := by
          rw [hzm, hrat]; simp
        push_cast; linarith
      rcases hcases with hzero | ⟨α₀, p₀, I, _, αi, pi, hα₀_pos, hp₀_ne, hnorm_lt, hexp⟩
      · have h0 := hzero (r * m₀) (hrm_ge m₀ le_rfl).1 (hrm_ge m₀ le_rfl).2
        have h1 := hzero (r * (m₀ + 1)) (hrm_ge (m₀ + 1) (by omega)).1
          (hrm_ge (m₀ + 1) (by omega)).2
        dsimp only at h0 h1
        have hu0 : 1 + (z ^ m₀).re = 0 := by
          have := hu_eq m₀; rw [h0, Rat.cast_zero] at this; linarith
        have hu1 : 1 + (z ^ (m₀ + 1)).re = 0 := by
          have := hu_eq (m₀ + 1); rw [h1, Rat.cast_zero] at this; linarith
        have hnsq0 : (z ^ m₀).re * (z ^ m₀).re + (z ^ m₀).im * (z ^ m₀).im = 1 := by
          have := congrArg (· ^ 2) (hzm_norm m₀)
          rw [Complex.norm_eq_sqrt_sq_add_sq] at this
          nlinarith [Real.sq_sqrt (by positivity : 0 ≤ (z ^ m₀).re ^ 2 + (z ^ m₀).im ^ 2)]
        have hre0 : (z ^ m₀).re = -1 := by linarith
        have him0 : (z ^ m₀).im = (-1 : ℂ).im := by simp; nlinarith
        have hzm₀ : z ^ m₀ = -1 := Complex.ext hre0 him0
        have hzm1 : (z ^ (m₀ + 1)).re = -z.re := by
          rw [pow_succ, hzm₀]; simp
        linarith [hz_re_lt]
      · have htail_tend : ∀ m₀' : ℕ,
            Tendsto (fun m : ℕ ↦ ∑ i : I,
              (pi i).eval ((r * m : ℕ) : ℂ) * (αi i / (α₀ : ℂ)) ^ (r * m)) atTop (𝓝 0) := by
          intro _
          have hsum : Tendsto (fun m : ℕ ↦ ∑ i : I,
                ((pi i).comp (Polynomial.C (r : ℂ) * Polynomial.X)).eval (m : ℂ) *
                  ((αi i / (α₀ : ℂ)) ^ r) ^ m)
              atTop (𝓝 (∑ _i : I, (0 : ℂ))) :=
            tendsto_finset_sum_seq_w Finset.univ fun i _ ↦ by
              refine tendsto_poly_eval_mul_geom_zero_w _ ?_
              rw [norm_pow, norm_div, Complex.norm_real, Real.norm_of_nonneg hα₀_pos.le]
              exact pow_lt_one₀ (div_nonneg (norm_nonneg _) hα₀_pos.le)
                ((div_lt_one hα₀_pos).mpr (hnorm_lt i)) (by omega)
          have heq : (fun m : ℕ ↦ ∑ i : I,
                ((pi i).comp (Polynomial.C (r : ℂ) * Polynomial.X)).eval (m : ℂ) *
                  ((αi i / (α₀ : ℂ)) ^ r) ^ m) =
              (fun m : ℕ ↦ ∑ i : I,
                (pi i).eval ((r * m : ℕ) : ℂ) * (αi i / (α₀ : ℂ)) ^ (r * m)) := by
            ext m
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Polynomial.eval_comp, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
              ← pow_mul]
            push_cast; rfl
          rw [heq] at hsum
          simpa using hsum
        let P₀ : Polynomial ℝ := p₀.comp (Polynomial.C (r : ℝ) * Polynomial.X)
        have hP₀_ne : P₀ ≠ 0 := by
          intro h0
          have hr_deg : (Polynomial.C (r : ℝ) * Polynomial.X).natDegree = 1 :=
            Polynomial.natDegree_C_mul_X _ (Nat.cast_ne_zero.mpr (by omega))
          exact hp₀_ne (Polynomial.comp_eq_zero_iff.mp h0 |>.resolve_right fun h ↦ by
            have hd := congrArg Polynomial.natDegree h.2
            rw [hr_deg, Polynomial.natDegree_C] at hd; exact one_ne_zero hd)
        have hP₀_eval : ∀ m : ℕ, P₀.eval (m : ℝ) = p₀.eval ((r * m : ℕ) : ℝ) := fun m ↦ by
          simp [P₀]
        rcases lt_trichotomy α₀ 1 with hα_lt | rfl | hα_gt
        · have hdom_zero : Tendsto (fun m : ℕ ↦ P₀.eval (m : ℝ) * α₀ ^ (r * m)) atTop (𝓝 0) := by
            have hnorm_α : ‖(α₀ : ℂ) ^ r‖ < 1 := by
              rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg hα₀_pos.le]
              exact pow_lt_one₀ hα₀_pos.le hα_lt (by omega)
            have hC := tendsto_poly_eval_mul_geom_zero_w (P₀.map (algebraMap ℝ ℂ)) hnorm_α
            have hre := Complex.continuous_re.continuousAt.tendsto.comp hC
            have heq : (fun m : ℕ ↦
                  ((P₀.map (algebraMap ℝ ℂ)).eval (m : ℂ) * ((α₀ : ℂ) ^ r) ^ m).re) =
                (fun m : ℕ ↦ P₀.eval (m : ℝ) * α₀ ^ (r * m)) := by
              ext m
              have hev : (P₀.map (algebraMap ℝ ℂ)).eval (m : ℂ) =
                  ((P₀.eval (m : ℝ) : ℝ) : ℂ) := by
                rw [Polynomial.eval_map]; change _ = (algebraMap ℝ ℂ) (P₀.eval₂ (RingHom.id ℝ) _)
                rw [Polynomial.hom_eval₂, RingHom.comp_id, Complex.coe_algebraMap]; simp
              rw [hev, ← pow_mul, ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]
            rw [Complex.zero_re] at hre
            exact hre.congr' (Eventually.of_forall fun m ↦ congrFun heq m)
          have hsub_zero : Tendsto (fun m : ℕ ↦ ∑ i : I,
                (pi i).eval ((r * m : ℕ) : ℂ) * (αi i) ^ (r * m)) atTop (𝓝 0) := by
            have hsum : Tendsto (fun m : ℕ ↦ ∑ i : I,
                  ((pi i).comp (Polynomial.C (r : ℂ) * Polynomial.X)).eval (m : ℂ) *
                    ((αi i) ^ r) ^ m)
                atTop (𝓝 (∑ _i : I, (0 : ℂ))) :=
              tendsto_finset_sum_seq_w Finset.univ fun i _ ↦ by
                refine tendsto_poly_eval_mul_geom_zero_w _ ?_
                rw [norm_pow]
                exact pow_lt_one₀ (norm_nonneg _) ((hnorm_lt i).trans hα_lt) (by omega)
            have heq : (fun m : ℕ ↦ ∑ i : I,
                  ((pi i).comp (Polynomial.C (r : ℂ) * Polynomial.X)).eval (m : ℂ) *
                    ((αi i) ^ r) ^ m) =
                (fun m : ℕ ↦ ∑ i : I,
                  (pi i).eval ((r * m : ℕ) : ℂ) * (αi i) ^ (r * m)) := by
              ext m; refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [Polynomial.eval_comp, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
                ← pow_mul]; push_cast; rfl
            rw [heq] at hsum
            simpa using hsum
          have hu_zero : Tendsto (fun m : ℕ ↦ 1 + (z ^ m).re) atTop (𝓝 0) := by
            have hev : ∀ᶠ m : ℕ in atTop,
                P₀.eval (m : ℝ) * α₀ ^ (r * m) +
                  (∑ i : I, (pi i).eval ((r * m : ℕ) : ℂ) * (αi i) ^ (r * m)).re =
                1 + (z ^ m).re := by
              filter_upwards [eventually_ge_atTop m₀] with m hm
              have hre := congrArg Complex.re (hexp (r * m) (hrm_ge m hm).1 (hrm_ge m hm).2)
              rw [Complex.add_re, Complex.ofReal_re] at hre
              have hleft : ((((1 + (ratCosSin (r * m)).1 : ℚ) : ℂ)).re) = 1 + (z ^ m).re := by
                have := hu_eq m; simpa using this
              rw [hleft] at hre
              rw [hP₀_eval m, ← hre]
            have hre_sub : Tendsto (fun m : ℕ ↦
                  (∑ i : I, (pi i).eval ((r * m : ℕ) : ℂ) * (αi i) ^ (r * m)).re)
                atTop (𝓝 0) := by
              convert Complex.continuous_re.continuousAt.tendsto.comp hsub_zero; simp
            have hadd : Tendsto (fun m : ℕ ↦ P₀.eval (m : ℝ) * α₀ ^ (r * m) +
                  (∑ i : I, (pi i).eval ((r * m : ℕ) : ℂ) * (αi i) ^ (r * m)).re)
                atTop (𝓝 0) := by
              simpa using hdom_zero.add hre_sub
            exact hadd.congr' hev
          have hzm_neg1 : Tendsto (fun m : ℕ ↦ z ^ m) atTop (𝓝 (-1)) := by
            rw [tendsto_iff_norm_sub_tendsto_zero]
            have hnsq : (fun m : ℕ ↦ ‖z ^ m - (-1)‖) =
                fun m : ℕ ↦ Real.sqrt (2 * (1 + (z ^ m).re)) := by
              ext m
              rw [Complex.norm_def, Complex.normSq_apply]
              have h1 : (z ^ m - (-1)).re * (z ^ m - (-1)).re +
                  (z ^ m - (-1)).im * (z ^ m - (-1)).im =
                  (z ^ m).re ^ 2 + (z ^ m).im ^ 2 + 2 * (z ^ m).re + 1 := by
                simp; ring
              have h2 : (z ^ m).re ^ 2 + (z ^ m).im ^ 2 = 1 := by
                have := congrArg (· ^ 2) (hzm_norm m)
                rw [Complex.norm_eq_sqrt_sq_add_sq] at this
                nlinarith [Real.sq_sqrt (by positivity : 0 ≤ (z ^ m).re ^ 2 + (z ^ m).im ^ 2)]
              rw [h1, h2]
              congr 1; ring
            rw [hnsq]
            have h20 : Tendsto (fun m : ℕ ↦ 2 * (1 + (z ^ m).re)) atTop (𝓝 0) := by
              simpa using hu_zero.const_mul 2
            simpa using h20.sqrt
          have hzm_succ : Tendsto (fun m : ℕ ↦ z ^ (m + 1)) atTop (𝓝 (-1)) :=
            hzm_neg1.comp (tendsto_add_atTop_nat 1)
          have hzm_prod : Tendsto (fun m : ℕ ↦ z * z ^ m) atTop (𝓝 (z * (-1))) :=
            tendsto_const_nhds.mul hzm_neg1
          have hzeq : (fun m : ℕ ↦ z * z ^ m) = (fun m : ℕ ↦ z ^ (m + 1)) := by
            ext m; rw [pow_succ']
          rw [hzeq] at hzm_prod
          have hz_eq1 : z * (-1) = -1 := tendsto_nhds_unique hzm_prod hzm_succ
          have hz1 : z = 1 := by linear_combination -hz_eq1
          rw [hz1, Complex.one_im] at hz_im
          exact hz_im rfl
        · have hev_eq : ∀ᶠ m : ℕ in atTop,
              P₀.eval (m : ℝ) +
                (∑ i : I, (pi i).eval ((r * m : ℕ) : ℂ) * (αi i / (1 : ℂ)) ^ (r * m)).re =
              1 + (z ^ m).re := by
            filter_upwards [eventually_ge_atTop m₀] with m hm
            have hre := congrArg Complex.re (hexp (r * m) (hrm_ge m hm).1 (hrm_ge m hm).2)
            rw [Complex.add_re, Complex.ofReal_re] at hre
            have hleft : ((((1 + (ratCosSin (r * m)).1 : ℚ) : ℂ)).re) = 1 + (z ^ m).re := by
              have := hu_eq m; simpa using this
            rw [hleft] at hre
            simp only [one_pow, mul_one, div_one] at hre ⊢
            rw [hP₀_eval m, ← hre]
          have htail_re : Tendsto (fun m : ℕ ↦
                (∑ i : I, (pi i).eval ((r * m : ℕ) : ℂ) * (αi i / (1 : ℂ)) ^ (r * m)).re)
              atTop (𝓝 0) := by
            convert Complex.continuous_re.continuousAt.tendsto.comp (htail_tend m₀); simp
          have hbdd : ∀ᶠ m : ℕ in atTop, |P₀.eval (m : ℝ)| ≤ 3 := by
            have htail_1 : ∀ᶠ m : ℕ in atTop,
                |(∑ i : I, (pi i).eval ((r * m : ℕ) : ℂ) *
                  (αi i / (1 : ℂ)) ^ (r * m)).re| ≤ 1 := by
              filter_upwards [htail_re.abs.eventually (Iio_mem_nhds (by norm_num : |(0 : ℝ)| < 1))]
                with m hm; exact hm.le
            filter_upwards [hev_eq, htail_1] with m hm1 hm2
            have hz_re_bd : |1 + (z ^ m).re| ≤ 2 := by
              have hre_bd : |(z ^ m).re| ≤ 1 := by
                have := Complex.abs_re_le_norm (z ^ m); rwa [hzm_norm m] at this
              obtain ⟨h1, h2⟩ := abs_le.mp hre_bd
              exact abs_le.mpr ⟨by linarith, by linarith⟩
            have htri := abs_le.mp hz_re_bd
            have htri2 := abs_le.mp hm2
            exact abs_le.mpr ⟨by linarith, by linarith⟩
          have hdeg0 := poly_natDegree_eq_zero_of_eventually_abs_le_w P₀ (by norm_num) hbdd
          have hP₀_c := Polynomial.eq_C_of_natDegree_eq_zero hdeg0
          let c : ℝ := P₀.coeff 0
          have hu_tend_c : Tendsto (fun m : ℕ ↦ 1 + (z ^ m).re) atTop (𝓝 c) := by
            have hP_c : Tendsto (fun m : ℕ ↦ P₀.eval (m : ℝ)) atTop (𝓝 c) := by
              have : (fun m : ℕ ↦ P₀.eval (m : ℝ)) = fun _ ↦ c := by
                ext m; conv_lhs => rw [hP₀_c, Polynomial.eval_C]
              rw [this]; exact tendsto_const_nhds
            have hadd : Tendsto (fun m : ℕ ↦ P₀.eval (m : ℝ) +
                  (∑ i : I, (pi i).eval ((r * m : ℕ) : ℂ) * (αi i / (1 : ℂ)) ^ (r * m)).re)
                atTop (𝓝 c) := by
              simpa using hP_c.add htail_re
            exact hadd.congr' hev_eq
          have hre_tend : Tendsto (fun m : ℕ ↦ (z ^ m).re) atTop (𝓝 (c - 1)) := by
            have := hu_tend_c.sub tendsto_const_nhds (b := (1 : ℝ))
            simpa using this
          have hre_rec : ∀ m : ℕ, (z ^ (m + 2)).re + (z ^ m).re = 2 * z.re * (z ^ (m + 1)).re := by
            intro m
            have hz_alg : z ^ (m + 2) + z ^ m = (2 * (z.re : ℂ)) * z ^ (m + 1) := by
              have hz2 : z ^ 2 + 1 = (2 * (z.re : ℂ)) * z := by
                have hconj : z * (starRingEnd ℂ z) = 1 := by
                  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hz_norm]; norm_num
                have hadd : z + starRingEnd ℂ z = 2 * (z.re : ℂ) := by
                  rw [Complex.add_conj]; push_cast; ring
                calc z ^ 2 + 1 = z ^ 2 + z * starRingEnd ℂ z := by rw [hconj]
                  _ = z * (z + starRingEnd ℂ z) := by ring
                  _ = z * (2 * (z.re : ℂ)) := by rw [hadd]
                  _ = (2 * (z.re : ℂ)) * z := by ring
              calc z ^ (m + 2) + z ^ m = z ^ m * (z ^ 2 + 1) := by ring
                _ = z ^ m * ((2 * (z.re : ℂ)) * z) := by rw [hz2]
                _ = (2 * (z.re : ℂ)) * z ^ (m + 1) := by ring
            have h := congrArg Complex.re hz_alg
            simpa [Complex.add_re, Complex.mul_re] using h
          have hlhs_t : Tendsto (fun m : ℕ ↦ (z ^ (m + 2)).re + (z ^ m).re) atTop
              (𝓝 ((c - 1) + (c - 1))) :=
            (hre_tend.comp (tendsto_add_atTop_nat 2)).add hre_tend
          have hrhs_t : Tendsto (fun m : ℕ ↦ 2 * z.re * (z ^ (m + 1)).re) atTop
              (𝓝 (2 * z.re * (c - 1))) :=
            tendsto_const_nhds.mul (hre_tend.comp (tendsto_add_atTop_nat 1))
          have hseq_eq : (fun m : ℕ ↦ (z ^ (m + 2)).re + (z ^ m).re) =
              fun m : ℕ ↦ 2 * z.re * (z ^ (m + 1)).re := funext hre_rec
          rw [hseq_eq] at hlhs_t
          have hteq : (c - 1) + (c - 1) = 2 * z.re * (c - 1) := tendsto_nhds_unique hlhs_t hrhs_t
          have ht0 : c - 1 = 0 := by
            have hfac : 2 * (1 - z.re) * (c - 1) = 0 := by linarith
            have hne0 : 2 * (1 - z.re) ≠ 0 := by linarith [hz_re_lt]
            exact (mul_eq_zero.mp hfac).resolve_left hne0
          rw [ht0] at hre_tend
          have him_sq : Tendsto (fun m : ℕ ↦ (z ^ m).im ^ 2) atTop (𝓝 1) := by
            have heq : (fun m : ℕ ↦ 1 - (z ^ m).re ^ 2) = fun m : ℕ ↦ (z ^ m).im ^ 2 := by
              ext m
              have h1 := congrArg (· ^ 2) (hzm_norm m)
              rw [Complex.norm_eq_sqrt_sq_add_sq] at h1
              nlinarith [Real.sq_sqrt (by positivity : 0 ≤ (z ^ m).re ^ 2 + (z ^ m).im ^ 2)]
            rw [← heq]
            simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub (hre_tend.pow 2)
          have him_mul : Tendsto (fun m : ℕ ↦ z.im * (z ^ m).im) atTop (𝓝 0) := by
            have heq : (fun m : ℕ ↦ z.re * (z ^ m).re - (z ^ (m + 1)).re) =
                fun m : ℕ ↦ z.im * (z ^ m).im := by
              ext m
              rw [pow_succ', Complex.mul_re]
              ring
            rw [← heq]
            have h0 := ((tendsto_const_nhds (x := z.re)).mul hre_tend).sub
              (hre_tend.comp (tendsto_add_atTop_nat 1))
            simpa using h0
          have hsq0 : Tendsto (fun m : ℕ ↦ (z.im * (z ^ m).im) ^ 2) atTop (𝓝 0) := by
            simpa using him_mul.pow 2
          have hsq1 : Tendsto (fun m : ℕ ↦ z.im ^ 2 * (z ^ m).im ^ 2) atTop (𝓝 (z.im ^ 2)) := by
            simpa using tendsto_const_nhds.mul him_sq
          have heq_sq : (fun m : ℕ ↦ (z.im * (z ^ m).im) ^ 2) =
              fun m : ℕ ↦ z.im ^ 2 * (z ^ m).im ^ 2 := by ext m; ring
          rw [heq_sq] at hsq0
          have hz_im_sq : z.im ^ 2 = 0 := tendsto_nhds_unique hsq1 hsq0
          exact hz_im (sq_eq_zero_iff.mp hz_im_sq)
        · have hu_div_zero : Tendsto (fun m : ℕ ↦ (1 + (z ^ m).re) / α₀ ^ (r * m)) atTop (𝓝 0) := by
            have hpow_inf : Tendsto (fun m : ℕ ↦ (α₀ ^ r) ^ m) atTop atTop :=
              tendsto_pow_atTop_atTop_of_one_lt (one_lt_pow₀ hα_gt (by omega))
            have hinv : Tendsto (fun m : ℕ ↦ 2 * ((α₀ ^ r) ^ m)⁻¹) atTop (𝓝 0) := by
              simpa using (tendsto_inv_atTop_zero.comp hpow_inf).const_mul 2
            refine squeeze_zero' (Eventually.of_forall fun m ↦ ?_) (Eventually.of_forall fun m ↦ ?_)
              hinv
            · have hre_ge : -1 ≤ (z ^ m).re :=
                (abs_le.mp (by have := Complex.abs_re_le_norm (z ^ m); rwa [hzm_norm m] at this)).1
              exact div_nonneg (by linarith) (pow_pos hα₀_pos _).le
            · have hre_le : (z ^ m).re ≤ 1 :=
                (abs_le.mp (by have := Complex.abs_re_le_norm (z ^ m); rwa [hzm_norm m] at this)).2
              rw [div_eq_mul_inv, pow_mul]
              exact mul_le_mul_of_nonneg_right (by linarith)
                (inv_nonneg.mpr (pow_pos (pow_pos hα₀_pos r) m).le)
          have hev_div : ∀ᶠ m : ℕ in atTop,
              (1 + (z ^ m).re) / α₀ ^ (r * m) -
                (∑ i : I, (pi i).eval ((r * m : ℕ) : ℂ) * (αi i / (α₀ : ℂ)) ^ (r * m)).re =
              P₀.eval (m : ℝ) := by
            filter_upwards [eventually_ge_atTop m₀] with m hm
            have h1 := congrArg (· / (α₀ : ℂ) ^ (r * m))
              (hexp (r * m) (hrm_ge m hm).1 (hrm_ge m hm).2)
            have hpow_ne : (α₀ : ℂ) ^ (r * m) ≠ 0 :=
              pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hα₀_pos.ne')
            rw [add_div, Complex.ofReal_mul, Complex.ofReal_pow,
              mul_div_cancel_right₀ _ hpow_ne, Finset.sum_div] at h1
            have h2 : ∑ i : I, (pi i).eval ((r * m : ℕ) : ℂ) * (αi i) ^ (r * m) /
                  (α₀ : ℂ) ^ (r * m) =
                ∑ i : I, (pi i).eval ((r * m : ℕ) : ℂ) * (αi i / (α₀ : ℂ)) ^ (r * m) :=
              Finset.sum_congr rfl fun i _ ↦ by rw [div_pow]; ring
            rw [h2] at h1
            have hre := congrArg Complex.re h1
            have hleft : ((((1 + (ratCosSin (r * m)).1 : ℚ) : ℂ) /
                  (α₀ : ℂ) ^ (r * m))).re = (1 + (z ^ m).re) / α₀ ^ (r * m) := by
              have heq := hu_eq m
              have hcast : (((1 + (ratCosSin (r * m)).1 : ℚ) : ℂ)) =
                  ((1 + (z ^ m).re : ℝ) : ℂ) := by
                rw [← heq]; simp
              rw [hcast, ← Complex.ofReal_pow, ← Complex.ofReal_div, Complex.ofReal_re]
            rw [hleft, Complex.add_re, Complex.ofReal_re] at hre
            rw [hP₀_eval m]; linarith
          have htail_re : Tendsto (fun m : ℕ ↦
                (∑ i : I, (pi i).eval ((r * m : ℕ) : ℂ) * (αi i / (α₀ : ℂ)) ^ (r * m)).re)
              atTop (𝓝 0) := by
            convert Complex.continuous_re.continuousAt.tendsto.comp (htail_tend m₀); simp
          have hsub_tend : Tendsto (fun m : ℕ ↦ (1 + (z ^ m).re) / α₀ ^ (r * m) -
                (∑ i : I, (pi i).eval ((r * m : ℕ) : ℂ) * (αi i / (α₀ : ℂ)) ^ (r * m)).re)
              atTop (𝓝 0) := by
            simpa using hu_div_zero.sub htail_re
          have hP₀_tend : Tendsto (fun m : ℕ ↦ P₀.eval (m : ℝ)) atTop (𝓝 0) :=
            hsub_tend.congr' hev_div
          exact hP₀_ne (poly_eq_zero_of_tendsto_nat_zero_w P₀ hP₀_tend)

end Witnesses

end PaperLib.Computability.Automata.WordCountAsymptotics
