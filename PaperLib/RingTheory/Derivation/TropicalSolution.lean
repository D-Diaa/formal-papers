/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import PaperLib.RingTheory.Derivation.Tropical

import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Valuation-Homomorphism Criteria, Unconditional Base Cases, and Necessity Witnesses

This module develops valuation-homomorphism criteria, unconditional exact solution-support
identities, and hypothesis-sharpness counterexamples in univariate tropical differential algebra
(F. Aroca, C. Garay-López, and Z. Toghani, *Pacific J. Math.* 283(2), 2016, 257–270), proved
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Valuation-homomorphism tropicalization criterion**:
   - Injective coefficient-ring homomorphisms preserve `MvPolynomial.tropPoly`
     (`MvPolynomial.tropPoly_map_of_injective`).
   - Any semiring homomorphism `ψ : MvPolynomial ℕ R →+* PowerSeries R` over
     `[CommSemiring R] [NoZeroDivisors R]` mapping constants to constants and satisfying
     `(ψ (X i)).order = PowerSeries.tropDerivVal i A` for all `i : ℕ` maps every
     `F ∈ RingHom.ker ψ` to a polynomial having `A` as a tropical differential solution
     (`MvPolynomial.order_eval₂Hom_monomial_of_order_X`,
     `MvPolynomial.isTropDiffSol_of_eval₂Hom_eq_zero`).
2. **Unconditional exact solution-support identities**:
   - Zero differential ideal `G = ⊥` (`Set.univ`) and unit differential ideal `G = ⊤` (`∅`) over
     any nontrivial commutative semiring (`PowerSeries.suppSet_image_diffIdealSolSet_bot_eq`,
     `PowerSeries.suppSet_image_diffIdealSolSet_top_eq`).
   - Autonomous linear differential equation $y' - y = 0$
     (`G = Ideal.differentialSpan (MvPolynomial.natShiftDerivation K) {X 1 - X 0}`) over any field
     $K$ of characteristic zero, where both sides equal `{∅, Set.univ}`
     (`PowerSeries.suppSet_image_diffIdealSolSet_exp_eq`,
     `PowerSeries.iInter_tropDiffSolSet_exp_eq`,
     `PowerSeries.suppSet_image_diffIdealSolSet_exp_eq_iInter`).
3. **Necessity witnesses for differentiality, characteristic zero, and algebraic closure**:
   - Dropping `G.IsDifferential`: for $I = (X_0 - 1) \subseteq \mathbb{C}\{y\}$, `{0, 2}` solves
     every tropicalized element of $I$ whereas `diffIdealSolSet I = {1}` has unique support `{0}`.
   - Dropping `[CharZero K]`: over any field $K$ of prime characteristic $p$, $\Phi = X^p$ solves
     `G = differentialSpan D {X 1}` with support `{p}`, whereas
     `{p} ∉ (tropPoly (X 1)).tropDiffSolSet`.
   - Dropping `[IsAlgClosed K]`: over $\mathbb{R}$ (uncountable, characteristic zero),
     `G = differentialSpan D {X 0 ^ 2 + 1}` admits `{0}` in its tropical solution locus while
     `diffIdealSolSet G = ∅`.

## Main results

* `MvPolynomial.tropPoly_map_of_injective`,
  `MvPolynomial.order_eval₂Hom_monomial_of_order_X`,
  `MvPolynomial.isTropDiffSol_of_eval₂Hom_eq_zero`.
* `PowerSeries.suppSet_image_diffIdealSolSet_bot_eq_univ`,
  `PowerSeries.iInter_tropDiffSolSet_bot_eq_univ`,
  `PowerSeries.suppSet_image_diffIdealSolSet_bot_eq`,
  `PowerSeries.suppSet_image_diffIdealSolSet_top_eq_empty`,
  `PowerSeries.iInter_tropDiffSolSet_top_eq_empty`,
  `PowerSeries.suppSet_image_diffIdealSolSet_top_eq`,
  `PowerSeries.suppSet_image_diffIdealSolSet_exp_eq`,
  `PowerSeries.iInter_tropDiffSolSet_exp_eq`,
  `PowerSeries.suppSet_image_diffIdealSolSet_exp_eq_iInter`.
* `PowerSeries.not_isDifferential_span_X_zero_sub_one_complex`,
  `PowerSeries.pair_zero_two_mem_iInter_tropDiffSolSet_span_X_zero_sub_one`,
  `PowerSeries.pair_zero_two_notMem_suppSet_image_diffIdealSolSet_span_X_zero_sub_one`,
  `PowerSeries.suppSet_image_diffIdealSolSet_ne_of_not_isDifferential_complex`,
  `PowerSeries.X_pow_char_mem_diffIdealSolSet_X_one`,
  `PowerSeries.singleton_char_notMem_tropDiffSolSet_X_one`,
  `PowerSeries.suppSet_image_diffIdealSolSet_ne_of_charP`,
  `PowerSeries.singleton_zero_mem_iInter_tropDiffSolSet_sq_add_one_real`,
  `PowerSeries.diffIdealSolSet_sq_add_one_real_eq_empty`,
  `PowerSeries.suppSet_image_diffIdealSolSet_ne_of_not_isAlgClosed_real`.

## References

* F. Aroca, C. Garay-López, and Z. Toghani, *The fundamental theorem of tropical differential
  algebraic geometry*, Pacific J. Math. 283 (2016), no. 2, 257–270,
  doi:10.2140/pjm.2016.283.257.
* D. Grigoriev, *Tropical differential equations*, Adv. in Appl. Math. 82 (2017), 120–128,
  doi:10.1016/j.aam.2016.08.002.
* J. F. Ritt, *Differential Algebra*, AMS Colloquium Publications, vol. 33, American Mathematical
  Society, 1950, doi:10.1090/coll/033.
* E. R. Kolchin, *Differential Algebra and Algebraic Groups*, Pure and Applied Mathematics,
  vol. 54, Academic Press, New York, 1973.
-/

public section

/-! ### 1. Valuation-homomorphism and coefficient-extension criteria -/

namespace MvPolynomial

/-- Mapping coefficients along an injective semiring homomorphism preserves `tropPoly`. -/
theorem tropPoly_map_of_injective {σ R S : Type*} [CommSemiring R] [CommSemiring S]
    {f : R →+* S} (hf : Function.Injective f) (F : MvPolynomial σ R) :
    tropPoly (F.map f) = tropPoly F := by
  ext d
  rw [coeff_tropPoly, coeff_map, coeff_tropPoly]
  by_cases hd : F.coeff d = 0
  · simp [hd]
  · have hfd : f (F.coeff d) ≠ 0 := fun h0 ↦ hd (hf (h0.trans f.map_zero.symm))
    rw [BoolSemifield.trivialVal_of_ne_zero hd, BoolSemifield.trivialVal_of_ne_zero hfd]

/-- General monomial order identity along any semiring homomorphism
`ψ : MvPolynomial ℕ R →+* PowerSeries R` preserving constants and realizing `tropDerivVal · A` on
variables. -/
theorem order_eval₂Hom_monomial_of_order_X {R : Type*} [CommSemiring R] [NoZeroDivisors R]
    {A : Set ℕ} {ψ : MvPolynomial ℕ R →+* PowerSeries R}
    (hC : ∀ r : R, ψ (C r) = PowerSeries.C r)
    (hX : ∀ i : ℕ, (ψ (X i)).order = PowerSeries.tropDerivVal i A)
    (d : ℕ →₀ ℕ) {a : R} (ha : a ≠ 0) :
    (ψ (monomial d a)).order = tropDiffMonomialEval d A := by
  have : Nontrivial R := ⟨⟨a, 0, ha⟩⟩
  have hmon : monomial d a = C a * ∏ i ∈ d.support, X i ^ d i := by
    rw [monomial_eq, Finsupp.prod]
  have hCa_ord : (PowerSeries.C a).order = 0 := by
    rw [← Nat.cast_zero, PowerSeries.order_eq_nat]
    exact ⟨by simpa using ha, fun _ hi ↦ absurd hi (Nat.not_lt_zero _)⟩
  rw [hmon, map_mul, hC, PowerSeries.order_mul, hCa_ord, zero_add, map_prod,
    PowerSeries.order_prod]
  simp only [map_pow, PowerSeries.order_pow, hX]
  rfl

/-- **General valuation-homomorphism tropicalization criterion**: if
`ψ : MvPolynomial ℕ R →+* PowerSeries R` over `[CommSemiring R] [NoZeroDivisors R]` maps constants
to constants and satisfies `(ψ (X i)).order = PowerSeries.tropDerivVal i A` for all `i : ℕ`, then
`ψ F = 0` implies `(tropPoly F).IsTropDiffSol A`. -/
theorem isTropDiffSol_of_eval₂Hom_eq_zero {R : Type*} [CommSemiring R] [NoZeroDivisors R]
    {A : Set ℕ} {ψ : MvPolynomial ℕ R →+* PowerSeries R}
    (hC : ∀ r : R, ψ (C r) = PowerSeries.C r)
    (hX : ∀ i : ℕ, (ψ (X i)).order = PowerSeries.tropDerivVal i A)
    {F : MvPolynomial ℕ R} (hF : ψ F = 0) :
    (tropPoly F).IsTropDiffSol A := by
  classical
  have hsum : ∑ d ∈ F.support, ψ (monomial d (F.coeff d)) = 0 := by
    rw [← map_sum, ← F.as_sum]
    exact hF
  have hord : ∀ d ∈ F.support,
      (ψ (monomial d (F.coeff d))).order = tropDiffMonomialEval d A := fun d hd ↦
    order_eval₂Hom_monomial_of_order_X hC hX d (mem_support_iff.mp hd)
  have hinf : (F.support.inf fun d ↦ (ψ (monomial d (F.coeff d))).order) =
      (tropPoly F).tropDiffEval A := by
    rw [tropDiffEval_tropPoly]
    exact Finset.inf_congr rfl hord
  rcases PowerSeries.order_inf_eq_top_or_exists_ne_of_sum_eq_zero hsum with htop |
      ⟨d₁, hd₁, d₂, hd₂, hne, hm₁, hm₂⟩
  · exact Or.inl (hinf ▸ htop)
  · rw [isTropDiffSol_iff, support_tropPoly]
    exact Or.inr ⟨d₁, hd₁, d₂, hd₂, hne, by rw [← hord d₁ hd₁, hm₁, hinf],
      by rw [← hord d₂ hd₂, hm₂, hinf]⟩

end MvPolynomial

namespace PowerSeries

/-! ### 2. Unconditional base cases (zero ideal, unit ideal, and $y' - y = 0$) -/

section BaseCasesBotTop

/-- Over any nontrivial commutative semiring `R`, the supports of formal power series solving the
zero differential ideal `⊥` exhaust `Set.univ`. -/
theorem suppSet_image_diffIdealSolSet_bot_eq_univ {R : Type*} [CommSemiring R] [Nontrivial R] :
    PowerSeries.suppSet ''
        PowerSeries.diffIdealSolSet ((⊥ : Ideal (MvPolynomial ℕ R)) : Set (MvPolynomial ℕ R)) =
      Set.univ := by
  refine Set.eq_univ_of_forall fun A ↦ ?_
  classical
  refine ⟨PowerSeries.mk fun n ↦ if n ∈ A then 1 else 0, fun F hF ↦ ?_, ?_⟩
  · rw [SetLike.mem_coe, Ideal.mem_bot] at hF
    rw [hF, map_zero]
  · ext n
    simp only [mem_suppSet_iff, coeff_mk, ne_eq]
    split_ifs with hn <;> simp [hn]

/-- Over any commutative semiring `R`, the tropical differential solution set of `⊥` is `Set.univ`.
-/
theorem iInter_tropDiffSolSet_bot_eq_univ (R : Type*) [CommSemiring R] :
    (⋂ F ∈ ((⊥ : Ideal (MvPolynomial ℕ R)) : Set (MvPolynomial ℕ R)),
      (MvPolynomial.tropPoly F).tropDiffSolSet) = Set.univ := by
  ext
  simp

/-- **Unconditional base case (`G = ⊥`)**: over any nontrivial commutative semiring `R`, both sides
of the tropical fundamental identity at `⊥` equal `Set.univ`. -/
theorem suppSet_image_diffIdealSolSet_bot_eq {R : Type*} [CommSemiring R] [Nontrivial R] :
    PowerSeries.suppSet ''
        PowerSeries.diffIdealSolSet ((⊥ : Ideal (MvPolynomial ℕ R)) : Set (MvPolynomial ℕ R)) =
      ⋂ F ∈ ((⊥ : Ideal (MvPolynomial ℕ R)) : Set (MvPolynomial ℕ R)),
        (MvPolynomial.tropPoly F).tropDiffSolSet := by
  rw [suppSet_image_diffIdealSolSet_bot_eq_univ, iInter_tropDiffSolSet_bot_eq_univ]

/-- Over any nontrivial commutative semiring `R`, the unit differential ideal `⊤` has no formal
power series solutions. -/
theorem suppSet_image_diffIdealSolSet_top_eq_empty {R : Type*} [CommSemiring R] [Nontrivial R] :
    PowerSeries.suppSet ''
        PowerSeries.diffIdealSolSet ((⊤ : Ideal (MvPolynomial ℕ R)) : Set (MvPolynomial ℕ R)) =
      ∅ := by
  rw [Set.image_eq_empty]
  ext Φ
  simp only [mem_diffIdealSolSet_iff, SetLike.mem_coe, Submodule.mem_top, forall_true_left,
    Set.mem_empty_iff_false, iff_false, not_forall]
  exact ⟨1, by simp⟩

/-- Over any nontrivial commutative semiring `R`, the tropical differential solution set of `⊤` is
empty. -/
theorem iInter_tropDiffSolSet_top_eq_empty {R : Type*} [CommSemiring R] [Nontrivial R] :
    (⋂ F ∈ ((⊤ : Ideal (MvPolynomial ℕ R)) : Set (MvPolynomial ℕ R)),
      (MvPolynomial.tropPoly F).tropDiffSolSet) = ∅ := by
  ext A
  simp only [Set.mem_iInter, SetLike.mem_coe, Submodule.mem_top, forall_true_left,
    Set.mem_empty_iff_false, iff_false, not_forall]
  exact ⟨1, by simp⟩

/-- **Unconditional base case (`G = ⊤`)**: over any nontrivial commutative semiring `R`, both sides
of the tropical fundamental identity at `⊤` equal `∅`. -/
theorem suppSet_image_diffIdealSolSet_top_eq {R : Type*} [CommSemiring R] [Nontrivial R] :
    PowerSeries.suppSet ''
        PowerSeries.diffIdealSolSet ((⊤ : Ideal (MvPolynomial ℕ R)) : Set (MvPolynomial ℕ R)) =
      ⋂ F ∈ ((⊤ : Ideal (MvPolynomial ℕ R)) : Set (MvPolynomial ℕ R)),
        (MvPolynomial.tropPoly F).tropDiffSolSet := by
  rw [suppSet_image_diffIdealSolSet_top_eq_empty, iInter_tropDiffSolSet_top_eq_empty]

end BaseCasesBotTop

section BaseCaseAutonomousExp

private lemma coeff_mul_factorial_eq_coeff_zero_of_derivative_eq {K : Type*} [Field K]
    {Φ : PowerSeries K} (hΦ : PowerSeries.derivative Φ = Φ) (n : ℕ) :
    PowerSeries.coeff n Φ * (n.factorial : K) = PowerSeries.coeff 0 Φ := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hc := congrArg (PowerSeries.coeff n) hΦ
    rw [PowerSeries.coeff_derivative] at hc
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, ← mul_assoc, hc, ih]

private lemma iterate_natShiftDerivation_X_one_sub_X_zero (K : Type*) [CommRing K] (k : ℕ) :
    (⇑(MvPolynomial.natShiftDerivation K))^[k]
        (MvPolynomial.X 1 - MvPolynomial.X 0 : MvPolynomial ℕ K) =
      MvPolynomial.X (k + 1) - MvPolynomial.X k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, map_sub, MvPolynomial.natShiftDerivation_X,
      MvPolynomial.natShiftDerivation_X]

private lemma support_X_succ_sub_X {K : Type*} [CommRing K] [Nontrivial K] (k : ℕ) :
    (MvPolynomial.X (k + 1) - MvPolynomial.X k : MvPolynomial ℕ K).support =
      {Finsupp.single (k + 1) 1, Finsupp.single k 1} := by
  classical
  ext d
  rw [MvPolynomial.mem_support_iff, Finset.mem_insert, Finset.mem_singleton]
  change (MvPolynomial.X (k + 1) : MvPolynomial ℕ K).coeff d -
      (MvPolynomial.X k : MvPolynomial ℕ K).coeff d ≠ 0 ↔ _
  rw [MvPolynomial.X, MvPolynomial.X, MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial]
  have hne : Finsupp.single (k + 1) 1 ≠ Finsupp.single k 1 := fun h ↦
    Nat.succ_ne_self k (Finsupp.single_left_injective one_ne_zero h)
  by_cases hd1 : d = Finsupp.single (k + 1) 1
  · subst hd1
    simp [hne.symm]
  · by_cases hd0 : d = Finsupp.single k 1
    · subst hd0
      simp [hne]
    · simp [hd1, hd0, Ne.symm hd1, Ne.symm hd0]

/-- **Unconditional base case ($y' - y = 0$, power-series side)**: over any field `K` of
characteristic zero, the formal power series solution supports of
`Ideal.differentialSpan (natShiftDerivation K) {X 1 - X 0}` are `{∅, Set.univ}`. -/
theorem suppSet_image_diffIdealSolSet_exp_eq {K : Type*} [Field K] [CharZero K] :
    PowerSeries.suppSet '' PowerSeries.diffIdealSolSet
        (Ideal.differentialSpan (MvPolynomial.natShiftDerivation K)
          {MvPolynomial.X 1 - MvPolynomial.X 0} : Set (MvPolynomial ℕ K)) =
      {∅, Set.univ} := by
  rw [diffIdealSolSet_differentialSpan, diffIdealSolSet_singleton]
  refine Set.Subset.antisymm ?_ ?_
  · rintro _ ⟨Φ, hΦ, rfl⟩
    rw [mem_diffSolSet_iff, map_sub, diffEval_X, diffEval_X_zero, Function.iterate_one,
      sub_eq_zero] at hΦ
    rw [Set.mem_insert_iff, Set.mem_singleton_iff]
    by_cases hc0 : PowerSeries.coeff 0 Φ = 0
    · left
      ext n
      simp only [mem_suppSet_iff, Set.mem_empty_iff_false, iff_false, not_not]
      exact mul_right_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))
        ((coeff_mul_factorial_eq_coeff_zero_of_derivative_eq hΦ n).trans
          (hc0.trans (zero_mul _).symm))
    · right
      ext n
      simp only [mem_suppSet_iff, Set.mem_univ, iff_true]
      intro hcn
      have h := coeff_mul_factorial_eq_coeff_zero_of_derivative_eq hΦ n
      rw [hcn, zero_mul] at h
      exact hc0 h.symm
  · rintro A hA
    rcases Set.mem_insert_iff.mp hA with rfl | hA'
    · exact ⟨0, by simp [mem_diffSolSet_iff], suppSet_zero⟩
    · rw [Set.mem_singleton_iff.mp hA']
      let E : PowerSeries K := PowerSeries.mk fun n ↦ (n.factorial : K)⁻¹
      have hderivE : PowerSeries.derivative E = E := by
        ext n
        rw [PowerSeries.coeff_derivative, PowerSeries.coeff_mk, PowerSeries.coeff_mk,
          Nat.factorial_succ, Nat.cast_mul, mul_inv, Nat.cast_add, Nat.cast_one,
          mul_right_comm, inv_mul_cancel₀ (Nat.cast_add_one_ne_zero n), one_mul]
      refine ⟨E, ?_, ?_⟩
      · rw [mem_diffSolSet_iff, map_sub, diffEval_X, diffEval_X_zero, Function.iterate_one,
          hderivE, sub_self]
      · ext n
        simp only [mem_suppSet_iff, Set.mem_univ, iff_true, E, PowerSeries.coeff_mk]
        exact inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))

/-- **Unconditional base case ($y' - y = 0$, tropical side)**: over any field `K` of characteristic
zero, the tropical differential solution set of
`Ideal.differentialSpan (natShiftDerivation K) {X 1 - X 0}` equals `{∅, Set.univ}`. -/
theorem iInter_tropDiffSolSet_exp_eq {K : Type*} [Field K] [CharZero K] :
    (⋂ F ∈ (Ideal.differentialSpan (MvPolynomial.natShiftDerivation K)
        {MvPolynomial.X 1 - MvPolynomial.X 0} : Set (MvPolynomial ℕ K)),
      (MvPolynomial.tropPoly F).tropDiffSolSet) = {∅, Set.univ} := by
  refine Set.Subset.antisymm ?_ ?_
  · intro A hA
    rw [Set.mem_iInter₂] at hA
    have hstep : ∀ k : ℕ, tropDerivVal (k + 1) A = tropDerivVal k A := fun k ↦ by
      have hmem : (MvPolynomial.X (k + 1) - MvPolynomial.X k : MvPolynomial ℕ K) ∈
          Ideal.differentialSpan (MvPolynomial.natShiftDerivation K)
            {MvPolynomial.X 1 - MvPolynomial.X 0} := by
        rw [← iterate_natShiftDerivation_X_one_sub_X_zero K k]
        exact Ideal.iterate_mem_differentialSpan _ (Set.mem_singleton _) k
      have hsol := hA _ hmem
      rw [MvPolynomial.mem_tropDiffSolSet_iff, MvPolynomial.isTropDiffSol_iff,
        MvPolynomial.tropDiffEval_tropPoly, MvPolynomial.support_tropPoly,
        support_X_succ_sub_X k] at hsol
      rcases hsol with htop | ⟨d₁, hd₁, d₂, hd₂, hne, hm₁, hm₂⟩
      · simp only [Finset.inf_insert, Finset.inf_singleton,
          MvPolynomial.tropDiffMonomialEval_single, one_smul, inf_eq_top_iff] at htop
        exact htop.1.trans htop.2.symm
      · have heq := hm₁.trans hm₂.symm
        rcases Finset.mem_insert.mp hd₁ with rfl | hd₁' <;>
          rcases Finset.mem_insert.mp hd₂ with rfl | hd₂'
        · exact absurd rfl hne
        · rw [Finset.mem_singleton.mp hd₂'] at heq
          simpa using heq
        · rw [Finset.mem_singleton.mp hd₁'] at heq
          simpa using heq.symm
        · exact absurd ((Finset.mem_singleton.mp hd₁').trans
            (Finset.mem_singleton.mp hd₂').symm) hne
    have hconst : ∀ n : ℕ, tropDerivVal n A = tropDerivVal 0 A := fun n ↦ by
      induction n with
      | zero => rfl
      | succ n ih => exact (hstep n).trans ih
    rw [Set.mem_insert_iff, Set.mem_singleton_iff]
    by_cases hempty : A = ∅
    · exact Or.inl hempty
    · right
      obtain ⟨k₀, hk₀⟩ := Set.nonempty_iff_ne_empty.mpr hempty
      have h0 : tropDerivVal 0 A = 0 :=
        (hconst k₀).symm.trans (tropDerivVal_eq_zero_iff.mpr hk₀)
      ext n
      simp only [Set.mem_univ, ← tropDerivVal_eq_zero_iff, hconst n, h0]
  · rw [← suppSet_image_diffIdealSolSet_exp_eq (K := K)]
    exact MvPolynomial.suppSet_image_diffIdealSolSet_subset _

/-- **Unconditional base case ($y' - y = 0$)**: over any field `K` of characteristic zero, the
tropical fundamental equality holds unconditionally for
`Ideal.differentialSpan (natShiftDerivation K) {X 1 - X 0}`. -/
theorem suppSet_image_diffIdealSolSet_exp_eq_iInter {K : Type*} [Field K] [CharZero K] :
    PowerSeries.suppSet '' PowerSeries.diffIdealSolSet
        (Ideal.differentialSpan (MvPolynomial.natShiftDerivation K)
          {MvPolynomial.X 1 - MvPolynomial.X 0} : Set (MvPolynomial ℕ K)) =
      ⋂ F ∈ (Ideal.differentialSpan (MvPolynomial.natShiftDerivation K)
          {MvPolynomial.X 1 - MvPolynomial.X 0} : Set (MvPolynomial ℕ K)),
        (MvPolynomial.tropPoly F).tropDiffSolSet :=
  suppSet_image_diffIdealSolSet_exp_eq.trans iInter_tropDiffSolSet_exp_eq.symm

end BaseCaseAutonomousExp

/-! ### 3. Hypothesis-sharpness counterexamples -/

section SharpnessNonDifferential

private noncomputable def nonDiffWitnessHom : MvPolynomial ℕ ℂ →ₐ[ℂ] PowerSeries ℂ :=
  MvPolynomial.aeval fun i : ℕ ↦
    match i with
    | 0 => 1
    | 1 => PowerSeries.X
    | 2 => 1
    | _ + 3 => 0

private lemma nonDiffWitnessHom_X_order (i : ℕ) :
    (nonDiffWitnessHom (MvPolynomial.X i)).order = tropDerivVal i ({0, 2} : Set ℕ) := by
  have h02 : 0 < 2 := by decide
  match i with
  | 0 =>
    rw [nonDiffWitnessHom, MvPolynomial.aeval_X, PowerSeries.order_one,
      tropDerivVal_pair_of_le h02 le_rfl]
    rfl
  | 1 =>
    rw [nonDiffWitnessHom, MvPolynomial.aeval_X, PowerSeries.order_X,
      tropDerivVal_pair_of_gt_of_le (by decide : 0 < 1) (by decide : 1 ≤ 2)]
    rfl
  | 2 =>
    rw [nonDiffWitnessHom, MvPolynomial.aeval_X, PowerSeries.order_one,
      tropDerivVal_pair_of_gt_of_le (by decide : 0 < 2) le_rfl]
    rfl
  | n + 3 =>
    rw [nonDiffWitnessHom, MvPolynomial.aeval_X, PowerSeries.order_zero,
      tropDerivVal_pair_of_gt h02 (by omega : 2 < n + 3)]

private lemma span_X_zero_sub_one_le_ker_nonDiffWitnessHom :
    Ideal.span ({MvPolynomial.X 0 - MvPolynomial.C (1 : ℂ)} : Set (MvPolynomial ℕ ℂ)) ≤
      RingHom.ker nonDiffWitnessHom.toRingHom := by
  rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, RingHom.mem_ker,
    AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_sub, nonDiffWitnessHom, MvPolynomial.aeval_X,
    MvPolynomial.aeval_C, map_one, sub_self]

/-- The algebraic ideal `Ideal.span {X 0 - C 1}` in `MvPolynomial ℕ ℂ` is **not** a differential
ideal with respect to `MvPolynomial.natShiftDerivation ℂ`. -/
theorem not_isDifferential_span_X_zero_sub_one_complex :
    ¬ (Ideal.span ({MvPolynomial.X 0 - MvPolynomial.C (1 : ℂ)} :
        Set (MvPolynomial ℕ ℂ))).IsDifferential (MvPolynomial.natShiftDerivation ℂ) := by
  intro hdiff
  have hmem : MvPolynomial.natShiftDerivation ℂ (MvPolynomial.X 0 - MvPolynomial.C (1 : ℂ)) ∈
      Ideal.span ({MvPolynomial.X 0 - MvPolynomial.C (1 : ℂ)} : Set (MvPolynomial ℕ ℂ)) :=
    hdiff (Ideal.subset_span rfl)
  rw [map_sub, MvPolynomial.natShiftDerivation_X, MvPolynomial.derivation_C, sub_zero] at hmem
  have hker := span_X_zero_sub_one_le_ker_nonDiffWitnessHom hmem
  rw [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, nonDiffWitnessHom,
    MvPolynomial.aeval_X] at hker
  have h1 := congrArg (PowerSeries.coeff 1) hker
  simp at h1

/-- **Sharpness of `G.IsDifferential` (tropical side)**: for the non-differential ideal
`I = Ideal.span {X 0 - C (1 : ℂ)}`, `{0, 2}` belongs to `⋂ F ∈ I, (tropPoly F).tropDiffSolSet`. -/
theorem pair_zero_two_mem_iInter_tropDiffSolSet_span_X_zero_sub_one :
    ({0, 2} : Set ℕ) ∈
      ⋂ F ∈ (Ideal.span ({MvPolynomial.X 0 - MvPolynomial.C (1 : ℂ)} :
          Set (MvPolynomial ℕ ℂ)) : Set (MvPolynomial ℕ ℂ)),
        (MvPolynomial.tropPoly F).tropDiffSolSet := by
  rw [Set.mem_iInter₂]
  intro F hF
  exact MvPolynomial.isTropDiffSol_of_eval₂Hom_eq_zero (ψ := nonDiffWitnessHom.toRingHom)
    (fun r ↦ MvPolynomial.aeval_C _ r) nonDiffWitnessHom_X_order
    (span_X_zero_sub_one_le_ker_nonDiffWitnessHom hF)

/-- **Sharpness of `G.IsDifferential` (power-series side)**: `{0, 2}` does **not** belong to
`suppSet '' diffIdealSolSet (Ideal.span {X 0 - C (1 : ℂ)})`, since `X 0 - 1 = 0` forces `Φ = 1`
with support `{0}`. -/
theorem pair_zero_two_notMem_suppSet_image_diffIdealSolSet_span_X_zero_sub_one :
    ({0, 2} : Set ℕ) ∉
      PowerSeries.suppSet '' PowerSeries.diffIdealSolSet
        (Ideal.span ({MvPolynomial.X 0 - MvPolynomial.C (1 : ℂ)} :
          Set (MvPolynomial ℕ ℂ)) : Set (MvPolynomial ℕ ℂ)) := by
  rintro ⟨Φ, hΦ, hsupp⟩
  rw [diffIdealSolSet_span, diffIdealSolSet_singleton, mem_diffSolSet_iff, map_sub,
    diffEval_X_zero, diffEval_C, map_one, sub_eq_zero] at hΦ
  rw [hΦ, suppSet_one] at hsupp
  have h2 : (2 : ℕ) ∈ ({0, 2} : Set ℕ) := by simp
  rw [← hsupp, Set.mem_singleton_iff] at h2
  omega

/-- **Hypothesis-sharpness counterexample 1 (`¬ G.IsDifferential`)**: over `ℂ` (which satisfies
`[Field ℂ]`, `[CharZero ℂ]`, `[IsAlgClosed ℂ]`, and `[Uncountable ℂ]`), the non-differential ideal
`Ideal.span {X 0 - C 1}` violates the tropical fundamental equality. -/
theorem suppSet_image_diffIdealSolSet_ne_of_not_isDifferential_complex :
    Uncountable ℂ ∧ IsAlgClosed ℂ ∧
      ¬ (Ideal.span ({MvPolynomial.X 0 - MvPolynomial.C (1 : ℂ)} :
          Set (MvPolynomial ℕ ℂ))).IsDifferential (MvPolynomial.natShiftDerivation ℂ) ∧
      PowerSeries.suppSet '' PowerSeries.diffIdealSolSet
          (Ideal.span ({MvPolynomial.X 0 - MvPolynomial.C (1 : ℂ)} :
            Set (MvPolynomial ℕ ℂ)) : Set (MvPolynomial ℕ ℂ)) ≠
        ⋂ F ∈ (Ideal.span ({MvPolynomial.X 0 - MvPolynomial.C (1 : ℂ)} :
            Set (MvPolynomial ℕ ℂ)) : Set (MvPolynomial ℕ ℂ)),
          (MvPolynomial.tropPoly F).tropDiffSolSet :=
  ⟨Function.Injective.uncountable Complex.ofReal_injective, inferInstance,
    not_isDifferential_span_X_zero_sub_one_complex, fun hEq ↦
      pair_zero_two_notMem_suppSet_image_diffIdealSolSet_span_X_zero_sub_one
        (hEq.symm ▸ pair_zero_two_mem_iInter_tropDiffSolSet_span_X_zero_sub_one)⟩

end SharpnessNonDifferential

section SharpnessCharP

/-- **Sharpness of `[CharZero K]` (power-series side)**: over any field `K` of prime characteristic
`p`, `PowerSeries.X ^ p` solves `Ideal.differentialSpan (natShiftDerivation K) {X 1}` and has
support `{p}`. -/
theorem X_pow_char_mem_diffIdealSolSet_X_one {K : Type*} {p : ℕ} [Field K] [CharP K p] :
    (PowerSeries.X ^ p : PowerSeries K) ∈
        PowerSeries.diffIdealSolSet
          (Ideal.differentialSpan (MvPolynomial.natShiftDerivation K)
            {MvPolynomial.X 1} : Set (MvPolynomial ℕ K)) ∧
      (PowerSeries.X ^ p : PowerSeries K).suppSet = {p} := by
  refine ⟨?_, PowerSeries.suppSet_X_pow p⟩
  rw [diffIdealSolSet_differentialSpan, diffIdealSolSet_singleton, mem_diffSolSet_iff,
    diffEval_X, Function.iterate_one, PowerSeries.derivative_pow]
  have hp0 : (p : PowerSeries K) = 0 := by
    rw [← map_natCast (algebraMap K (PowerSeries K)) p, CharP.cast_eq_zero, map_zero]
  rw [hp0, zero_mul, zero_mul]

/-- **Sharpness of `[CharZero K]` (tropical side)**: for any prime `p`, `{p}` is **not** a tropical
differential solution of `tropPoly (X 1 : MvPolynomial ℕ K)`. -/
theorem singleton_char_notMem_tropDiffSolSet_X_one {K : Type*} {p : ℕ} [Field K] [Fact p.Prime] :
    ({p} : Set ℕ) ∉
      (MvPolynomial.tropPoly (MvPolynomial.X 1 : MvPolynomial ℕ K)).tropDiffSolSet := by
  have hp : p.Prime := Fact.out
  rw [MvPolynomial.tropPoly_X, MvPolynomial.mem_tropDiffSolSet_iff,
    MvPolynomial.isTropDiffSol_iff, MvPolynomial.tropDiffEval_def, MvPolynomial.support_X]
  simp only [Finset.inf_singleton, MvPolynomial.tropDiffMonomialEval_single, one_smul,
    tropDerivVal_singleton_of_le hp.one_lt.le, Finset.mem_singleton]
  rintro (htop | ⟨d₁, rfl, d₂, rfl, hne, -, -⟩)
  · exact (@ENat.natCast_ne_top (p - 1)) htop
  · exact hne rfl

/-- **Hypothesis-sharpness counterexample 2 (`CharP K p`, dropping `[CharZero K]`)**: over any
field `K` of prime characteristic `p`, `G = Ideal.differentialSpan (natShiftDerivation K) {X 1}` is
a differential ideal for which `{p}` lies in `suppSet '' diffIdealSolSet G` yet outside
`⋂ F ∈ G, (tropPoly F).tropDiffSolSet`, violating both Kapranov's inclusion and the tropical
fundamental equality. -/
theorem suppSet_image_diffIdealSolSet_ne_of_charP {K : Type*} {p : ℕ} [Field K] [CharP K p]
    [Fact p.Prime] :
    (Ideal.differentialSpan (MvPolynomial.natShiftDerivation K) {MvPolynomial.X 1}).IsDifferential
        (MvPolynomial.natShiftDerivation K) ∧
      ({p} : Set ℕ) ∈ PowerSeries.suppSet '' PowerSeries.diffIdealSolSet
          (Ideal.differentialSpan (MvPolynomial.natShiftDerivation K)
            {MvPolynomial.X 1} : Set (MvPolynomial ℕ K)) ∧
      ({p} : Set ℕ) ∉
        ⋂ F ∈ (Ideal.differentialSpan (MvPolynomial.natShiftDerivation K)
            {MvPolynomial.X 1} : Set (MvPolynomial ℕ K)),
          (MvPolynomial.tropPoly F).tropDiffSolSet ∧
      PowerSeries.suppSet '' PowerSeries.diffIdealSolSet
          (Ideal.differentialSpan (MvPolynomial.natShiftDerivation K)
            {MvPolynomial.X 1} : Set (MvPolynomial ℕ K)) ≠
        ⋂ F ∈ (Ideal.differentialSpan (MvPolynomial.natShiftDerivation K)
            {MvPolynomial.X 1} : Set (MvPolynomial ℕ K)),
          (MvPolynomial.tropPoly F).tropDiffSolSet := by
  obtain ⟨hmem, hsupp⟩ := X_pow_char_mem_diffIdealSolSet_X_one (K := K) (p := p)
  have hnot : ({p} : Set ℕ) ∉
      ⋂ F ∈ (Ideal.differentialSpan (MvPolynomial.natShiftDerivation K)
          {MvPolynomial.X 1} : Set (MvPolynomial ℕ K)),
        (MvPolynomial.tropPoly F).tropDiffSolSet := fun h ↦
    singleton_char_notMem_tropDiffSolSet_X_one
      (Set.mem_iInter₂.mp h _ (Ideal.mem_differentialSpan_of_mem _ (Set.mem_singleton _)))
  exact ⟨Ideal.isDifferential_differentialSpan _ _, ⟨_, hmem, hsupp⟩, hnot,
    fun hEq ↦ hnot (hEq ▸ ⟨_, hmem, hsupp⟩)⟩

end SharpnessCharP

section SharpnessNotAlgClosed

private lemma map_ofRealHom_natShiftDerivation (F : MvPolynomial ℕ ℝ) :
    (MvPolynomial.natShiftDerivation ℝ F).map Complex.ofRealHom =
      MvPolynomial.natShiftDerivation ℂ (F.map Complex.ofRealHom) := by
  induction F using MvPolynomial.induction_on with
  | C r => rw [MvPolynomial.derivation_C, map_zero, MvPolynomial.map_C, MvPolynomial.derivation_C]
  | add P Q ihP ihQ => rw [map_add, map_add, map_add, map_add, ihP, ihQ]
  | mul_X P i ihP =>
    rw [(MvPolynomial.natShiftDerivation ℝ).leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul,
      map_mul, MvPolynomial.natShiftDerivation_X, MvPolynomial.map_X, MvPolynomial.map_X, map_mul,
      (MvPolynomial.natShiftDerivation ℂ).leibniz, smul_eq_mul, smul_eq_mul, MvPolynomial.map_X,
      MvPolynomial.natShiftDerivation_X, ihP]

private lemma iterate_map_ofRealHom_natShiftDerivation (n : ℕ) (F : MvPolynomial ℕ ℝ) :
    ((⇑(MvPolynomial.natShiftDerivation ℝ))^[n] F).map Complex.ofRealHom =
      (⇑(MvPolynomial.natShiftDerivation ℂ))^[n] (F.map Complex.ofRealHom) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      map_ofRealHom_natShiftDerivation, ih]

/-- **Sharpness of `[IsAlgClosed K]` (tropical side)**: over `ℝ`, `{0}` lies in the tropical
solution set of `Ideal.differentialSpan (natShiftDerivation ℝ) {X 0 ^ 2 + 1}`. -/
theorem singleton_zero_mem_iInter_tropDiffSolSet_sq_add_one_real :
    ({0} : Set ℕ) ∈
      ⋂ F ∈ (Ideal.differentialSpan (MvPolynomial.natShiftDerivation ℝ)
          {MvPolynomial.X 0 ^ 2 + 1} : Set (MvPolynomial ℕ ℝ)),
        (MvPolynomial.tropPoly F).tropDiffSolSet := by
  have hI_sol : PowerSeries.C Complex.I ∈
      PowerSeries.diffIdealSolSet
        (Ideal.differentialSpan (MvPolynomial.natShiftDerivation ℂ)
          {MvPolynomial.X 0 ^ 2 + 1} : Set (MvPolynomial ℕ ℂ)) := by
    rw [diffIdealSolSet_differentialSpan, diffIdealSolSet_singleton, mem_diffSolSet_iff,
      map_add, map_pow, map_one, diffEval_X_zero, ← map_pow, Complex.I_sq, map_neg, map_one,
      neg_add_cancel]
  have hI_supp : (PowerSeries.C Complex.I).suppSet = {0} :=
    PowerSeries.suppSet_C_of_ne_zero Complex.I_ne_zero
  have hsub : ∀ F ∈ Ideal.differentialSpan (MvPolynomial.natShiftDerivation ℝ)
      {MvPolynomial.X 0 ^ 2 + 1},
      F.map Complex.ofRealHom ∈ Ideal.differentialSpan (MvPolynomial.natShiftDerivation ℂ)
        {MvPolynomial.X 0 ^ 2 + 1} := by
    intro F hF
    rw [Ideal.differentialSpan_def] at hF
    induction hF using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨n, G, hG, rfl⟩ := hx
      rw [Set.mem_singleton_iff.mp hG, iterate_map_ofRealHom_natShiftDerivation]
      have hmap : (MvPolynomial.X 0 ^ 2 + 1 : MvPolynomial ℕ ℝ).map Complex.ofRealHom =
          MvPolynomial.X 0 ^ 2 + 1 := by simp
      rw [hmap]
      exact Ideal.iterate_mem_differentialSpan _ (Set.mem_singleton _) n
    | zero => simp
    | add x y _ _ hx hy =>
      rw [map_add]
      exact Ideal.add_mem _ hx hy
    | smul c x _ hx =>
      rw [smul_eq_mul, map_mul]
      exact Ideal.mul_mem_left _ _ hx
  rw [Set.mem_iInter₂]
  intro F hF
  rw [← MvPolynomial.tropPoly_map_of_injective Complex.ofRealHom.injective F,
    MvPolynomial.mem_tropDiffSolSet_iff, ← hI_supp]
  exact MvPolynomial.isTropDiffSol_suppSet_of_diffEval_eq_zero (hI_sol _ (hsub F hF))

/-- **Sharpness of `[IsAlgClosed K]` (power-series side)**: over `ℝ`, the differential ideal
`Ideal.differentialSpan (natShiftDerivation ℝ) {X 0 ^ 2 + 1}` has no formal power series solutions.
-/
theorem diffIdealSolSet_sq_add_one_real_eq_empty :
    PowerSeries.diffIdealSolSet
        (Ideal.differentialSpan (MvPolynomial.natShiftDerivation ℝ)
          {MvPolynomial.X 0 ^ 2 + 1} : Set (MvPolynomial ℕ ℝ)) = ∅ := by
  rw [diffIdealSolSet_differentialSpan, diffIdealSolSet_singleton]
  ext Φ
  simp only [mem_diffSolSet_iff, map_add, map_pow, map_one, diffEval_X_zero,
    Set.mem_empty_iff_false, iff_false]
  intro h0
  have hc := congrArg PowerSeries.constantCoeff h0
  rw [map_add, map_pow, map_one, map_zero] at hc
  have hpos : 0 < (PowerSeries.constantCoeff Φ) ^ 2 + 1 := by positivity
  linarith

/-- **Hypothesis-sharpness counterexample 3 (dropping `[IsAlgClosed K]` over `ℝ`)**: `ℝ` is an
uncountable field of characteristic zero and
`G = Ideal.differentialSpan (natShiftDerivation ℝ) {X 0 ^ 2 + 1}` is a differential ideal, yet the
tropical fundamental equality fails over `ℝ`. -/
theorem suppSet_image_diffIdealSolSet_ne_of_not_isAlgClosed_real :
    Uncountable ℝ ∧
      (Ideal.differentialSpan (MvPolynomial.natShiftDerivation ℝ)
        {MvPolynomial.X 0 ^ 2 + 1}).IsDifferential (MvPolynomial.natShiftDerivation ℝ) ∧
      PowerSeries.suppSet '' PowerSeries.diffIdealSolSet
          (Ideal.differentialSpan (MvPolynomial.natShiftDerivation ℝ)
            {MvPolynomial.X 0 ^ 2 + 1} : Set (MvPolynomial ℕ ℝ)) ≠
        ⋂ F ∈ (Ideal.differentialSpan (MvPolynomial.natShiftDerivation ℝ)
            {MvPolynomial.X 0 ^ 2 + 1} : Set (MvPolynomial ℕ ℝ)),
          (MvPolynomial.tropPoly F).tropDiffSolSet := by
  refine ⟨inferInstance, Ideal.isDifferential_differentialSpan _ _, fun hEq ↦ ?_⟩
  rw [diffIdealSolSet_sq_add_one_real_eq_empty, Set.image_empty] at hEq
  exact Set.notMem_empty ({0} : Set ℕ)
    (hEq ▸ singleton_zero_mem_iInter_tropDiffSolSet_sq_add_one_real)

end SharpnessNotAlgClosed

end PowerSeries

end
