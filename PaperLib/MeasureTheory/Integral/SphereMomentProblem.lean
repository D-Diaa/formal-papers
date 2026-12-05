/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.MeasureTheory.Integral.ComplexSphereSlice

import PaperLib.Algebra.Order.Positivstellensatz
import PaperLib.Analysis.MvPolynomial.ComplexSphericalHarmonic.SphericalBasis
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import TauCeti.MeasureTheory.Integral.RieszMarkovKakutani.Compact

/-!
# Moment Uniqueness and Putinar's Moment Theorem on the Complex Unit Sphere

Establishes uniqueness and existence of finite positive Borel measures on the complex unit sphere
`Metric.sphere (0 : EuclideanSpace ℂ (Fin d)) 1` prescribed by mixed monomial moments
$\int \zeta^\alpha \overline{\zeta}^\beta\,d\mu(\zeta)$:

1. Stone--Weierstrass moment uniqueness
   (`MeasureTheory.ext_of_forall_integral_complexSphere_monomial_eq`): any two finite Borel
   measures on `∂𝔹^d` agreeing on all mixed monomials $\zeta^\alpha \overline{\zeta}^\beta$ are
   equal.
2. Putinar's complex sphere moment theorem
   (`MeasureTheory.exists_measure_complexSphere_moments_iff`,
   `MeasureTheory.existsUnique_measure_complexSphere_moments_iff`): a kernel
   $K \colon \mathbb{N}^d \times \mathbb{N}^d \to \mathbb{C}$ is the mixed moment kernel of a
   (necessarily unique) finite positive Borel measure on `∂𝔹^d` iff it is Hermitian, positive
   semidefinite on finite subsets of `Fin d → ℕ`, and satisfies the spherical shift identity
   $K(\alpha, \beta) = \sum_{j=1}^d K(\alpha + e_j, \beta + e_j)$.
-/

public section

open Filter Function MeasureTheory Metric Set Topology
open scoped ENNReal NNReal

namespace MeasureTheory

open MvPolynomial (C X eval aeval monomial eval₂Hom evalComplexConj
  eval_mul eval_C eval_X normSqPoly normSqPoly_def complexSphereEval complexSphereEval_apply
  isBihomogeneous_monomial isBihomogeneous_normSqPoly holoDeg antiHoloDeg conjPoly)

private noncomputable abbrev CSphere (d : ℕ) := Metric.sphere (0 : EuclideanSpace ℂ (Fin d)) 1

private noncomputable abbrev CSpace (d : ℕ) := EuclideanSpace ℂ (Fin d)

private noncomputable abbrev cToR (d : ℕ) := MvPolynomial.complexToRealEuclidean d

private lemma sphere_int {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    (μ : Measure (CSphere d)) [IsFiniteMeasure μ] {f : CSphere d → E} (hf : Continuous f) :
    Integrable f μ := hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

private lemma integral_finset_sum_sphere {d : ℕ} {ι E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (s : Finset ι) (μ : Measure (CSphere d)) [IsFiniteMeasure μ]
    (f : ι → CSphere d → E) (hf : ∀ i ∈ s, Continuous (f i)) :
    ∫ ζ, (∑ i ∈ s, f i ζ) ∂μ = ∑ i ∈ s, ∫ ζ, f i ζ ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t hat ih =>
    simp_rw [Finset.sum_insert hat]
    have hft : ∀ i ∈ t, Continuous (f i) := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    rw [integral_add (sphere_int μ (hf a (Finset.mem_insert_self a t)))
      (sphere_int μ (by fun_prop)), ih hft]

private noncomputable def realSphereEval (d : ℕ) :
    MvPolynomial (Fin d ⊕ Fin d) ℝ →ₐ[ℝ] C(CSphere d, ℝ) :=
  aeval fun s ↦ ⟨fun ζ ↦ cToR d ζ.1 s,
    ((EuclideanSpace.proj s).continuous.comp (cToR d).continuous).comp
      continuous_subtype_val⟩

private lemma realSphereEval_apply {d : ℕ} (f : MvPolynomial (Fin d ⊕ Fin d) ℝ) (ζ : CSphere d) :
    realSphereEval d f ζ = eval (fun s ↦ cToR d ζ.1 s) f := by
  induction f using MvPolynomial.induction_on with
  | C _ => simp [realSphereEval, Algebra.algebraMap_eq_smul_one]
  | add _ _ hp hq => simp [hp, hq]
  | mul_X _ s hp =>
    rw [map_mul, ContinuousMap.mul_apply, hp, eval_mul, eval_X, realSphereEval,
      MvPolynomial.aeval_X]; rfl

private lemma denseRange_realSphereEval_subtype (d : ℕ) :
    DenseRange (realSphereEval d).range.toSubmodule.subtypeL := by
  have hsep : (realSphereEval d).range.SeparatesPoints := fun ζ₁ ζ₂ hne ↦ by
    have hc := (cToR d).injective.ne (Subtype.coe_ne_coe.mpr hne)
    obtain ⟨s, hs⟩ := not_forall.mp fun hall ↦ hc (by ext s; exact hall s)
    exact ⟨⇑(realSphereEval d (X s)), ⟨realSphereEval d (X s), ⟨X s, rfl⟩, rfl⟩,
      by simpa [realSphereEval_apply] using hs⟩
  have htop := ContinuousMap.subalgebra_topologicalClosure_eq_top_of_separatesPoints _ hsep
  intro g
  have hg : g ∈ closure ((realSphereEval d).range : Set C(CSphere d, ℝ)) := by
    rw [← Subalgebra.topologicalClosure_coe, htop]; trivial
  rwa [show range (realSphereEval d).range.toSubmodule.subtypeL =
      ((realSphereEval d).range : Set C(CSphere d, ℝ)) from by
    ext x; exact ⟨fun ⟨y, hy⟩ ↦ hy ▸ y.2, fun hx ↦ ⟨⟨x, hx⟩, rfl⟩⟩]

private noncomputable def realToConjPoly (d : ℕ) :
    MvPolynomial (Fin d ⊕ Fin d) ℝ →+* MvPolynomial (Fin d ⊕ Fin d) ℂ :=
  eval₂Hom (C.comp Complex.ofRealHom) (Sum.elim
    (fun r ↦ C (2⁻¹ : ℂ) * (X (Sum.inl r) + X (Sum.inr r)))
    (fun r ↦ C (-(Complex.I / 2)) * (X (Sum.inl r) - X (Sum.inr r))))

private lemma evalComplexConj_realToConjPoly {d : ℕ} (ζ : CSpace d)
    (f : MvPolynomial (Fin d ⊕ Fin d) ℝ) : evalComplexConj ζ (realToConjPoly d f) =
      (eval (fun s ↦ cToR d ζ s) f : ℂ) := by
  induction f using MvPolynomial.induction_on with
  | C _ => simp [realToConjPoly]
  | add _ _ hp hq => simp [hp, hq]
  | mul_X _ s hp =>
    rw [map_mul, map_mul, hp, eval_mul, Complex.ofReal_mul]; congr 1
    cases s <;> (apply Complex.ext <;> simp [realToConjPoly]; ring)

private lemma evalComplexConj_monomial {d : ℕ} (ζ : CSpace d) (m : (Fin d ⊕ Fin d) →₀ ℕ) (c : ℂ) :
    evalComplexConj ζ (monomial m c) = c *
      ((∏ j : Fin d, (ζ j) ^ (m (Sum.inl j))) * (∏ j : Fin d, star (ζ j) ^ (m (Sum.inr j)))) := by
  rw [MvPolynomial.monomial_eq, map_mul, show evalComplexConj ζ (C c) = c by simp,
    Finsupp.prod_of_support_subset m (Finset.subset_univ _) _ (fun _ _ ↦ pow_zero _),
    map_prod, Fintype.prod_sum_type]; simp [map_pow]

/-- Finite Borel measures on `∂𝔹^d` are uniquely determined by their mixed monomial moments. -/
theorem ext_of_forall_integral_complexSphere_monomial_eq {d : ℕ}
    {μ ν : Measure (Metric.sphere (0 : EuclideanSpace ℂ (Fin d)) 1)}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] (hmom : ∀ α β : Fin d → ℕ,
      ∫ ζ, (∏ j : Fin d, (ζ.1 j) ^ (α j)) * (∏ j : Fin d, star (ζ.1 j) ^ (β j)) ∂μ =
        ∫ ζ, (∏ j : Fin d, (ζ.1 j) ^ (α j)) * (∏ j : Fin d, star (ζ.1 j) ^ (β j)) ∂ν) :
    μ = ν := by
  have hpolyℂ (P : MvPolynomial (Fin d ⊕ Fin d) ℂ) :
      ∫ ζ, complexSphereEval d P ζ ∂μ = ∫ ζ, complexSphereEval d P ζ ∂ν := by
    induction P using MvPolynomial.induction_on' with
    | monomial m c =>
      simp_rw [complexSphereEval_apply, evalComplexConj_monomial, integral_const_mul, hmom]
    | add P Q hP hQ =>
      simp_rw [map_add, ContinuousMap.add_apply]
      rw [integral_add (sphere_int μ (complexSphereEval d P).continuous)
        (sphere_int μ (complexSphereEval d Q).continuous),
        integral_add (sphere_int ν (complexSphereEval d P).continuous)
        (sphere_int ν (complexSphereEval d Q).continuous), hP, hQ]
  have hpolyℝ : ∀ g : (realSphereEval d).range.toSubmodule,
      ∫ ζ, g.1 ζ ∂μ = ∫ ζ, g.1 ζ ∂ν := by
    rintro ⟨_, f, rfl⟩; change ∫ ζ, realSphereEval d f ζ ∂μ = ∫ ζ, realSphereEval d f ζ ∂ν
    have hc := hpolyℂ (realToConjPoly d f)
    have hev (ζ : CSphere d) :
        complexSphereEval d (realToConjPoly d f) ζ = (realSphereEval d f ζ : ℂ) := by
      rw [complexSphereEval_apply, evalComplexConj_realToConjPoly, realSphereEval_apply]
    simp_rw [hev] at hc
    have hl := integral_ofReal (𝕜 := ℂ) (μ := μ) (f := fun ζ : CSphere d ↦ realSphereEval d f ζ)
    have hr := integral_ofReal (𝕜 := ℂ) (μ := ν) (f := fun ζ : CSphere d ↦ realSphereEval d f ζ)
    exact Complex.ofReal_injective (hl.symm.trans (hc.trans hr))
  have hci (τ : Measure (CSphere d)) [IsFiniteMeasure τ] :
      Continuous (fun g : C(CSphere d, ℝ) ↦ ∫ ζ, g ζ ∂τ) :=
    let L : C(CSphere d, ℝ) →ₗ[ℝ] ℝ :=
      { toFun := fun g ↦ ∫ ζ, g ζ ∂τ, map_smul' := fun r g ↦ by simp [integral_const_mul]
        map_add' := fun g₁ g₂ ↦ integral_add (sphere_int τ g₁.continuous)
          (sphere_int τ g₂.continuous) }
    (L.mkContinuous (τ.real univ) fun g ↦ (norm_integral_le_of_norm_le_const
      (Eventually.of_forall fun ζ ↦ ContinuousMap.norm_coe_le_norm g ζ)).trans_eq
      (mul_comm _ _)).continuous
  exact ext_of_forall_integral_eq_of_IsFiniteMeasure fun h ↦ congrFun
    ((denseRange_realSphereEval_subtype d).equalizer (hci μ) (hci ν) (funext hpolyℝ))
    h.toContinuousMap

private lemma exists_descFactorial_mul (a b : ℕ) : ∃ c : ℕ → ℝ, c 0 = 1 ∧ ∀ k : ℕ,
    (k.descFactorial a : ℝ) * (k.descFactorial b : ℝ) =
      ∑ t ∈ Finset.range (min a b + 1), c t * (k.descFactorial (a + b - t) : ℝ) := by
  have hs (k m : ℕ) :
      (k.descFactorial (m + 1) : ℝ) = ((k : ℝ) - m) * (k.descFactorial m : ℝ) := by
    rw [Nat.descFactorial_succ, Nat.cast_mul, mul_comm]; rcases lt_or_ge k m with h | h
    · rw [Nat.descFactorial_of_lt h, Nat.cast_zero, zero_mul, mul_zero]
    · rw [Nat.cast_sub h, mul_comm]
  have haux (x y : ℕ) : ∃ c : ℕ → ℝ, c 0 = 1 ∧ (∀ t, x < t → c t = 0) ∧ ∀ k : ℕ,
      (k.descFactorial x : ℝ) * (k.descFactorial y : ℝ) =
        ∑ t ∈ Finset.range (x + 1), c t * (k.descFactorial (x + y - t) : ℝ) := by
    induction y with
    | zero => exact ⟨fun t ↦ if t = 0 then 1 else 0, rfl,
        fun t ht ↦ ite_eq_right_iff.mpr (by omega), fun k ↦ by simp⟩
    | succ y ih =>
      obtain ⟨c, hc0, hcz, hih⟩ := ih
      refine ⟨fun t ↦ if t = 0 then 1 else c t + c (t - 1) * ((x - (t - 1) : ℕ) : ℝ), rfl,
        fun t ht ↦ ?_, fun k ↦ ?_⟩
      · dsimp only; rw [ite_eq_right_iff.mpr (by omega), hcz t ht]
        rcases eq_or_lt_of_le (show x ≤ t - 1 by omega) with h | h
        · rw [← h, Nat.sub_self, Nat.cast_zero, mul_zero, zero_add]
        · rw [hcz _ h, zero_mul, add_zero]
      · rw [hs, ← mul_assoc, mul_comm (k.descFactorial x : ℝ), mul_assoc, hih, Finset.mul_sum]
        have hstep : ∀ t ∈ Finset.range (x + 1), ((k : ℝ) - y) *
            (c t * (k.descFactorial (x + y - t) : ℝ)) =
            c t * (k.descFactorial (x + (y + 1) - t) : ℝ) +
              c t * ((x - t : ℕ) : ℝ) * (k.descFactorial (x + y - t) : ℝ) := fun t ht ↦ by
          have htx : t ≤ x := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
          rw [show x + (y + 1) - t = (x + y - t) + 1 by omega, hs,
            show (k : ℝ) - y = ((k : ℝ) - ((x + y - t : ℕ) : ℝ)) + ((x - t : ℕ) : ℝ) by
              rw [Nat.cast_sub (by omega), Nat.cast_sub htx]; push_cast; ring]; ring
        rw [Finset.sum_congr rfl hstep, Finset.sum_add_distrib,
          Finset.sum_range_succ' (fun t ↦ c t * (k.descFactorial (x + (y + 1) - t) : ℝ)),
          Finset.sum_range_succ (fun t ↦ c t * ((x - t : ℕ) : ℝ) *
            (k.descFactorial (x + y - t) : ℝ)),
          show c x * ((x - x : ℕ) : ℝ) * (k.descFactorial (x + y - x) : ℝ) = 0 by simp, add_zero,
          hc0, Nat.sub_zero, add_right_comm _ (1 * _), ← Finset.sum_add_distrib,
          Finset.sum_range_succ' (fun t ↦
            (if t = 0 then (1 : ℝ) else c t + c (t - 1) * ((x - (t - 1) : ℕ) : ℝ)) *
              (k.descFactorial (x + (y + 1) - t) : ℝ))]
        congr 1; refine Finset.sum_congr rfl fun t ht ↦ ?_
        have htx : t < x := Finset.mem_range.mp ht
        rw [ite_eq_right_iff.mpr (by simp), Nat.succ_sub_one,
          show x + (y + 1) - (t + 1) = x + y - t by omega]; ring
  rcases le_or_gt a b with hab | hba
  · obtain ⟨c, hc0, _, h⟩ := haux a b; exact ⟨c, hc0, fun k ↦ by simpa [min_eq_left hab] using h k⟩
  · obtain ⟨c, hc0, _, h⟩ := haux b a
    exact ⟨c, hc0, fun k ↦ by rw [mul_comm, min_eq_right hba.le, h k]; simp_rw [Nat.add_comm b a]⟩

private def natSimplex (d N : ℕ) : Finset (Fin d → ℕ) :=
  (Fintype.piFinset fun _ : Fin d ↦ Finset.range (N + 1)).filter (fun γ ↦ ∑ j : Fin d, γ j = N)

private lemma mem_natSimplex_iff {d N : ℕ} {γ : Fin d → ℕ} :
    γ ∈ natSimplex d N ↔ ∑ j : Fin d, γ j = N := by
  simp only [natSimplex, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range,
    and_iff_right_iff_imp]
  intro h j; have := Finset.single_le_sum (f := γ) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)
  omega

private lemma simplex_sphere_sum {d : ℕ} (F : (Fin d → ℕ) → ℂ)
    (hF : ∀ α : Fin d → ℕ, F α = ∑ j : Fin d, F (α + Pi.single j 1)) (N : ℕ) :
    ∑ γ ∈ natSimplex d N, ((N.factorial : ℂ) / ∏ j : Fin d, ((γ j).factorial : ℂ)) * F γ =
      F 0 := by
  induction N with
  | zero =>
    have h0 : natSimplex d 0 = {0} := by
      ext γ; simp [mem_natSimplex_iff, Finset.sum_eq_zero_iff, funext_iff]
    simp [h0]
  | succ N ih =>
    let dec (i : Fin d) (γ : Fin d → ℕ) (j : Fin d) : ℕ := γ j - (Pi.single i 1 : Fin d → ℕ) j
    have hpas : ∀ γ ∈ natSimplex d (N + 1), (((N + 1).factorial : ℂ) /
        ∏ j : Fin d, ((γ j).factorial : ℂ)) * F γ = ∑ i : Fin d, if 1 ≤ γ i then
        ((N.factorial : ℂ) / ∏ j : Fin d, ((dec i γ j).factorial : ℂ)) * F γ else 0 :=
      fun γ hγ ↦ by
        rw [show ((N + 1).factorial : ℂ) = (∑ i : Fin d, (γ i : ℂ)) * (N.factorial : ℂ) by
          rw [Nat.factorial_succ, ← Nat.cast_sum, mem_natSimplex_iff.mp hγ]; push_cast; ring,
          div_eq_mul_inv, Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ ↦ ?_; by_cases hi : 1 ≤ γ i
        · rw [ite_eq_left_iff.mpr fun h ↦ absurd hi h]
          obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : γ i ≠ 0)
          have hprod : (∏ j : Fin d, ((γ j).factorial : ℂ)) =
              (γ i : ℂ) * ∏ j : Fin d, ((dec i γ j).factorial : ℂ) := by
            rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
              ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), ← mul_assoc]
            congr 1
            · dsimp [dec]; rw [Pi.single_eq_same, hk, Nat.succ_sub_one, Nat.factorial_succ]
              push_cast; ring
            · exact Finset.prod_congr rfl fun j hj ↦ by
                dsimp [dec]; rw [Pi.single_eq_of_ne (Finset.mem_erase.mp hj).1, Nat.sub_zero]
          have hgi0 : (γ i : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          have hp0 : (∏ j : Fin d, ((dec i γ j).factorial : ℂ)) ≠ 0 :=
            Finset.prod_ne_zero_iff.mpr fun _ _ ↦ Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
          rw [hprod, div_eq_mul_inv, mul_inv]; field_simp [hgi0, hp0]
        · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hi, show γ i = 0 by omega]; simp
    have hinner (i : Fin d) : (∑ γ ∈ natSimplex d (N + 1), if 1 ≤ γ i then
          ((N.factorial : ℂ) / ∏ j : Fin d, ((dec i γ j).factorial : ℂ)) * F γ else 0) =
        ∑ γ' ∈ natSimplex d N, ((N.factorial : ℂ) / ∏ j : Fin d, ((γ' j).factorial : ℂ)) *
          F (γ' + Pi.single i 1) := by
      rw [← Finset.sum_filter]
      refine Finset.sum_bij (fun γ _ ↦ dec i γ) (fun γ hγ ↦ ?_) (fun γ₁ h₁ γ₂ h₂ h ↦ ?_)
        (fun γ' hγ' ↦ ?_) (fun γ hγ ↦ ?_)
      · obtain ⟨hγs, hi⟩ := Finset.mem_filter.mp hγ; rw [mem_natSimplex_iff] at hγs ⊢
        have hadd : ∑ j : Fin d, (dec i γ j + (Pi.single i 1 : Fin d → ℕ) j) = N + 1 :=
          hγs ▸ Finset.sum_congr rfl fun j _ ↦ by
            dsimp [dec]; by_cases hj : j = i <;> simp [hj]; omega
        rw [Finset.sum_add_distrib, Finset.sum_pi_single'] at hadd; simp at hadd; omega
      · obtain ⟨_, hi₁⟩ := Finset.mem_filter.mp h₁; obtain ⟨_, hi₂⟩ := Finset.mem_filter.mp h₂
        ext j; have hj := congrFun h j; dsimp [dec] at hj
        by_cases hji : j = i
        · subst hji; simp at hj; omega
        · simp [hji] at hj; omega
      · refine ⟨γ' + Pi.single i 1, Finset.mem_filter.mpr ⟨?_, by simp⟩,
          by ext j; dsimp [dec]; by_cases hj : j = i <;> simp [hj]⟩
        rw [mem_natSimplex_iff] at hγ' ⊢
        simp [Pi.add_apply, Finset.sum_add_distrib, hγ', Finset.sum_pi_single']
      · obtain ⟨_, hi⟩ := Finset.mem_filter.mp hγ; congr 2; ext j; dsimp [dec]
        by_cases hj : j = i <;> simp [hj]; omega
    rw [Finset.sum_congr rfl hpas, Finset.sum_comm]; simp_rw [hinner]; rw [← Finset.sum_comm]
    exact (Finset.sum_congr rfl fun γ' _ ↦ by rw [← Finset.mul_sum, ← hF γ']).trans ih

private lemma simplex_descFactorial_sum {d : ℕ} {K : (Fin d → ℕ) → (Fin d → ℕ) → ℂ}
    (hsphere : ∀ α β : Fin d → ℕ, K α β = ∑ j : Fin d, K (α + Pi.single j 1) (β + Pi.single j 1))
    (p₁ q₁ p₂ q₂ r : Fin d → ℕ) (hq₁ : q₁ ≤ r) (hq₂ : q₂ ≤ r)
    {R L : ℕ} (hR : ∑ j : Fin d, r j = R) (hRL : R ≤ L) :
    ∑ δ ∈ natSimplex d L, ((L.factorial : ℂ) / ∏ j : Fin d, ((δ j).factorial : ℂ)) *
        (∏ j : Fin d, ((δ j).descFactorial (r j) : ℂ)) * K (p₁ + (δ - q₁)) (p₂ + (δ - q₂)) =
      ((L.factorial : ℂ) / ((L - R).factorial : ℂ)) * K (p₁ + (r - q₁)) (p₂ + (r - q₂)) := by
  have hfilt : ∀ δ ∈ natSimplex d L, ¬ r ≤ δ → ((L.factorial : ℂ) /
      ∏ j : Fin d, ((δ j).factorial : ℂ)) * (∏ j : Fin d, ((δ j).descFactorial (r j) : ℂ)) *
      K (p₁ + (δ - q₁)) (p₂ + (δ - q₂)) = 0 := fun δ _ hrδ ↦ by
    obtain ⟨j, hj⟩ := not_forall.mp hrδ
    rw [Finset.prod_eq_zero (f := fun i : Fin d ↦ ((δ i).descFactorial (r i) : ℂ))
      (Finset.mem_univ j) (Nat.cast_eq_zero.mpr (Nat.descFactorial_of_lt (Nat.lt_of_not_le hj))),
      mul_zero, zero_mul]
  rw [← Finset.sum_filter_of_ne fun δ hδ hne ↦ by by_contra hr; exact hne (hfilt δ hδ hr)]
  trans ∑ γ ∈ natSimplex d (L - R), ((L.factorial : ℂ) / ((L - R).factorial : ℂ)) *
      ((((L - R).factorial : ℂ) / ∏ j : Fin d, ((γ j).factorial : ℂ)) *
        K (p₁ + (r - q₁) + γ) (p₂ + (r - q₂) + γ))
  · refine Finset.sum_bij (fun δ _ ↦ δ - r) (fun δ hδ ↦ ?_) (fun δ₁ h₁ δ₂ h₂ h ↦ ?_)
      (fun γ hγ ↦ ?_) (fun δ hδ ↦ ?_)
    · obtain ⟨hδs, hrδ⟩ := Finset.mem_filter.mp hδ; rw [mem_natSimplex_iff] at hδs ⊢
      have hadd : ∑ j : Fin d, ((δ - r) j + r j) = L :=
        hδs ▸ Finset.sum_congr rfl fun j _ ↦ Nat.sub_add_cancel (hrδ j)
      rw [Finset.sum_add_distrib, hR] at hadd; omega
    · obtain ⟨_, hr₁⟩ := Finset.mem_filter.mp h₁; obtain ⟨_, hr₂⟩ := Finset.mem_filter.mp h₂
      ext j; exact (Nat.sub_add_cancel (hr₁ j)).symm.trans
        ((congrArg (· + r j) (by simpa using congrFun h j)).trans (Nat.sub_add_cancel (hr₂ j)))
    · refine ⟨r + γ, Finset.mem_filter.mpr ⟨?_, fun j ↦ Nat.le_add_right _ _⟩, by ext j; simp⟩
      rw [mem_natSimplex_iff] at hγ ⊢
      simp only [Pi.add_apply]; rw [Finset.sum_add_distrib, hR, hγ, Nat.add_sub_of_le hRL]
    · obtain ⟨_, hrδ⟩ := Finset.mem_filter.mp hδ
      have h1 : p₁ + (δ - q₁) = p₁ + (r - q₁) + (δ - r) := by
        ext j; simp only [Pi.add_apply, Pi.sub_apply]
        rw [add_assoc, add_comm (r j - q₁ j), Nat.sub_add_sub_cancel (hrδ j) (hq₁ j)]
      have h2 : p₂ + (δ - q₂) = p₂ + (r - q₂) + (δ - r) := by
        ext j; simp only [Pi.add_apply, Pi.sub_apply]
        rw [add_assoc, add_comm (r j - q₂ j), Nat.sub_add_sub_cancel (hrδ j) (hq₂ j)]
      have hprod : (∏ j : Fin d, ((δ j).factorial : ℂ)) =
          (∏ j : Fin d, (((δ - r) j).factorial : ℂ)) *
            ∏ j : Fin d, ((δ j).descFactorial (r j) : ℂ) := by
        rw [← Finset.prod_mul_distrib]; exact Finset.prod_congr rfl fun j _ ↦ by
          exact_mod_cast (Nat.factorial_mul_descFactorial (hrδ j)).symm
      have hf1 : ((L - R).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hf2 : (∏ j : Fin d, (((δ - r) j).factorial : ℂ)) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun _ _ ↦ Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hf3 : (∏ j : Fin d, ((δ j).descFactorial (r j) : ℂ)) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun j _ ↦
          Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp (Nat.descFactorial_pos.mpr (hrδ j)))
      rw [h1, h2, hprod]; field_simp [hf1, hf2, hf3]
  · rw [← Finset.mul_sum, simplex_sphere_sum (fun γ ↦ K (p₁ + (r - q₁) + γ) (p₂ + (r - q₂) + γ))
      (fun γ ↦ (hsphere _ _).trans (Finset.sum_congr rfl fun _ _ ↦ by
        congr 1 <;> (ext i; simp [add_assoc]))) (L - R), add_zero, add_zero]

private noncomputable def kernelPolyLinear {d : ℕ} (K : (Fin d → ℕ) → (Fin d → ℕ) → ℂ) :
    MvPolynomial (Fin d ⊕ Fin d) ℂ →ₗ[ℂ] ℂ where
  toFun P := ∑ m ∈ P.support, P.coeff m * K (fun j ↦ m (Sum.inl j)) (fun j ↦ m (Sum.inr j))
  map_add' P Q := by
    classical
    let S := P.support ∪ Q.support
    have hsub (R : MvPolynomial (Fin d ⊕ Fin d) ℂ) (hR : R.support ⊆ S) :
        (∑ m ∈ R.support, R.coeff m * K (fun j ↦ m (Sum.inl j)) (fun j ↦ m (Sum.inr j))) =
          ∑ m ∈ S, R.coeff m * K (fun j ↦ m (Sum.inl j)) (fun j ↦ m (Sum.inr j)) :=
      Finset.sum_subset hR fun m _ hm ↦ by rw [MvPolynomial.notMem_support_iff.mp hm, zero_mul]
    rw [hsub (P + Q) MvPolynomial.support_add, hsub P Finset.subset_union_left,
      hsub Q Finset.subset_union_right, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by
      rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, add_mul]
  map_smul' r P := by
    classical
    rw [RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
    exact (Finset.sum_subset MvPolynomial.support_smul fun m _ hm ↦ by
      rw [MvPolynomial.notMem_support_iff.mp hm, zero_mul]).trans
      (Finset.sum_congr rfl fun _ _ ↦ by rw [MvPolynomial.coeff_smul, smul_eq_mul, mul_assoc])

private lemma kernelPolyLinear_monomial {d : ℕ} (K : (Fin d → ℕ) → (Fin d → ℕ) → ℂ)
    (m : (Fin d ⊕ Fin d) →₀ ℕ) (c : ℂ) : kernelPolyLinear K (monomial m c) =
      c * K (fun j ↦ m (Sum.inl j)) (fun j ↦ m (Sum.inr j)) := by
  classical
  change ∑ μ ∈ (monomial m c).support, _ = _
  rw [Finset.sum_subset MvPolynomial.support_monomial_subset fun μ _ hμ ↦ by
    rw [MvPolynomial.notMem_support_iff.mp hμ, zero_mul]]; simp [MvPolynomial.coeff_monomial]

private lemma conjPoly_eq {d : ℕ} (P : MvPolynomial (Fin d ⊕ Fin d) ℂ) :
    conjPoly d P = MvPolynomial.rename Sum.swap (MvPolynomial.map (starRingEnd ℂ) P) := rfl

private lemma conjPoly_monomial {d : ℕ} (m : (Fin d ⊕ Fin d) →₀ ℕ) (c : ℂ) :
    conjPoly d (monomial m c) = monomial (m.mapDomain Sum.swap) (star c) := by
  rw [conjPoly_eq, MvPolynomial.map_monomial, MvPolynomial.rename_monomial, Complex.star_def]

private lemma mapDomain_swap_apply {d : ℕ} (m : (Fin d ⊕ Fin d) →₀ ℕ) (s : Fin d ⊕ Fin d) :
    (m.mapDomain Sum.swap) s = m s.swap := by
  rw [Finsupp.mapDomain_apply, Finsupp.sum]; by_cases hs : s.swap ∈ m.support
  · refine (Finset.sum_eq_single s.swap (fun a _ ha ↦ Finsupp.single_eq_of_ne
      fun heq ↦ ha (by rw [heq, Sum.swap_swap])) fun h ↦ absurd hs h).trans (by simp)
  · rw [Finsupp.notMem_support_iff.mp hs]; exact Finset.sum_eq_zero fun _ _ ↦
      Finsupp.single_eq_of_ne fun heq ↦ hs (by rwa [heq, Sum.swap_swap])

private lemma kernelPolyLinear_conjPoly {d : ℕ} {K : (Fin d → ℕ) → (Fin d → ℕ) → ℂ}
    (hH : ∀ α β, K β α = star (K α β)) (P : MvPolynomial (Fin d ⊕ Fin d) ℂ) :
    kernelPolyLinear K (conjPoly d P) = star (kernelPolyLinear K P) := by
  induction P using MvPolynomial.induction_on' with
  | monomial m c =>
    rw [conjPoly_monomial, kernelPolyLinear_monomial, kernelPolyLinear_monomial]
    simp_rw [mapDomain_swap_apply, Sum.swap_inl, Sum.swap_inr]; rw [hH, star_mul']
  | add _ _ hP hQ => rw [map_add, map_add, map_add, star_add, hP, hQ]

private lemma kernelPolyLinear_mul_normSqPoly_sub_one {d : ℕ}
    {K : (Fin d → ℕ) → (Fin d → ℕ) → ℂ}
    (hsphere : ∀ α β, K α β = ∑ j : Fin d, K (α + Pi.single j 1) (β + Pi.single j 1))
    (Q : MvPolynomial (Fin d ⊕ Fin d) ℂ) : kernelPolyLinear K (Q * (normSqPoly d - 1)) = 0 := by
  induction Q using MvPolynomial.induction_on' with
  | monomial m c =>
    rw [mul_sub, mul_one, map_sub, sub_eq_zero, normSqPoly_def, Finset.mul_sum,
      map_sum, kernelPolyLinear_monomial]
    have hterm (j : Fin d) : monomial m c * (X (Sum.inl j) * X (Sum.inr j)) =
        monomial (m + (Finsupp.single (Sum.inl j) 1 + Finsupp.single (Sum.inr j) 1)) c := by
      simp only [X, MvPolynomial.monomial_mul_monomial, mul_one]
    simp_rw [hterm, kernelPolyLinear_monomial]
    rw [← Finset.mul_sum, hsphere (fun j ↦ m (Sum.inl j)) (fun j ↦ m (Sum.inr j))]
    congr 1; refine Finset.sum_congr rfl fun j _ ↦ congrArg₂ K
      (by ext i; by_cases hi : i = j <;> simp [hi]) (by ext i; by_cases hi : i = j <;> simp [hi])
  | add _ _ hP hR => rw [add_mul, map_add, hP, hR, add_zero]

private lemma kernelPolyLinear_mul_normSqPoly_pow {d : ℕ} {K : (Fin d → ℕ) → (Fin d → ℕ) → ℂ}
    (hsphere : ∀ α β, K α β = ∑ j : Fin d, K (α + Pi.single j 1) (β + Pi.single j 1))
    (Q : MvPolynomial (Fin d ⊕ Fin d) ℂ) (k : ℕ) :
    kernelPolyLinear K (Q * normSqPoly d ^ k) = kernelPolyLinear K Q := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h0 := kernelPolyLinear_mul_normSqPoly_sub_one hsphere (Q * normSqPoly d ^ k)
    rw [mul_sub, mul_one, mul_assoc Q, ← pow_succ, map_sub, sub_eq_zero] at h0; exact h0.trans ih

private lemma kernelPolyLinear_mul_conjPoly_nonneg {d : ℕ} {K : (Fin d → ℕ) → (Fin d → ℕ) → ℂ}
    (hpos : ∀ (s : Finset (Fin d → ℕ)) (c : (Fin d → ℕ) → ℂ),
      0 ≤ (∑ α ∈ s, ∑ β ∈ s, c α * star (c β) * K α β).re)
    (hsphere : ∀ α β, K α β = ∑ j : Fin d, K (α + Pi.single j 1) (β + Pi.single j 1))
    (U : MvPolynomial (Fin d ⊕ Fin d) ℂ) : 0 ≤ (kernelPolyLinear K (U * conjPoly d U)).re := by
  classical
  let inlD (m : (Fin d ⊕ Fin d) →₀ ℕ) (j : Fin d) := m (Sum.inl j)
  let inrD (m : (Fin d ⊕ Fin d) →₀ ℕ) (j : Fin d) := m (Sum.inr j)
  let M := U.support.sup fun m ↦ ∑ j : Fin d, inrD m j
  let U' := ∑ m ∈ U.support, monomial m (U.coeff m) * normSqPoly d ^ (M - ∑ j : Fin d, inrD m j)
  have hNS : conjPoly d (normSqPoly d) = normSqPoly d := by
    rw [normSqPoly_def, map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [conjPoly_eq, map_mul, map_mul, MvPolynomial.map_X, MvPolynomial.map_X,
      MvPolynomial.rename_X, MvPolynomial.rename_X, Sum.swap_inl, Sum.swap_inr, mul_comm]
  have hU_eq : kernelPolyLinear K (U * conjPoly d U) = kernelPolyLinear K (U' * conjPoly d U') := by
    conv_lhs => rw [U.as_sum]
    dsimp only [U']
    rw [map_sum (conjPoly d), map_sum (conjPoly d), Finset.sum_mul, Finset.sum_mul, map_sum,
      map_sum]
    refine Finset.sum_congr rfl fun m₁ _ ↦ ?_; rw [Finset.mul_sum, Finset.mul_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun m₂ _ ↦ ?_
    rw [map_mul (conjPoly d), map_pow (conjPoly d), hNS, show
      (monomial m₁ (U.coeff m₁) * normSqPoly d ^ (M - ∑ j, inrD m₁ j)) *
        (conjPoly d (monomial m₂ (U.coeff m₂)) * normSqPoly d ^ (M - ∑ j, inrD m₂ j)) =
      (monomial m₁ (U.coeff m₁) * conjPoly d (monomial m₂ (U.coeff m₂))) *
        normSqPoly d ^ ((M - ∑ j, inrD m₁ j) + (M - ∑ j, inrD m₂ j)) by rw [pow_add]; ring,
      kernelPolyLinear_mul_normSqPoly_pow hsphere]
  rw [hU_eq]
  have hanti : ∀ m ∈ U'.support, ∑ j : Fin d, inrD m j = M := fun m hm ↦ by
    obtain ⟨m₀, hm₀, hm_in⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum hm)
    have hle : ∑ j, inrD m₀ j ≤ M :=
      Finset.le_sup (f := fun μ : (Fin d ⊕ Fin d) →₀ ℕ ↦ ∑ j : Fin d, inrD μ j) hm₀
    have hpow (k : ℕ) : MvPolynomial.IsBihomogeneous (holoDeg m₀ + k) (antiHoloDeg m₀ + k)
        (monomial m₀ (U.coeff m₀) * normSqPoly d ^ k) :=
      Nat.rec (by simpa using isBihomogeneous_monomial m₀ (U.coeff m₀))
        (fun _ ih ↦ by rw [pow_succ, ← mul_assoc]; exact ih.mul (isBihomogeneous_normSqPoly d)) k
    have heq := ((hpow (M - ∑ j : Fin d, inrD m₀ j)) m hm_in).2
    have hdeg_m : ∑ j : Fin d, inrD m j = antiHoloDeg m := rfl
    have hdeg_m0 : ∑ j : Fin d, inrD m₀ j = antiHoloDeg m₀ := rfl
    omega
  let S := U'.support
  have hexpand : kernelPolyLinear K (U' * conjPoly d U') = ∑ m₁ ∈ S, ∑ m₂ ∈ S,
      U'.coeff m₁ * star (U'.coeff m₂) * K (inlD m₁ + inrD m₂) (inrD m₁ + inlD m₂) := by
    conv_lhs => rw [U'.as_sum]; rw [map_sum (conjPoly d), Finset.sum_mul, map_sum]
    refine Finset.sum_congr rfl fun m₁ _ ↦ ?_; rw [Finset.mul_sum, map_sum]
    refine Finset.sum_congr rfl fun m₂ _ ↦ ?_
    rw [conjPoly_monomial, MvPolynomial.monomial_mul_monomial, kernelPolyLinear_monomial]
    congr 2 <;> (ext j; simp [inlD, inrD, mapDomain_swap_apply])
  rw [hexpand]
  let wDesc (m : (Fin d ⊕ Fin d) →₀ ℕ) (δ : Fin d → ℕ) :=
    U'.coeff m * ∏ j : Fin d, ((δ j).descFactorial (inrD m j) : ℂ)
  let tBox (m₁ m₂ : (Fin d ⊕ Fin d) →₀ ℕ) :=
    Fintype.piFinset fun j : Fin d ↦ Finset.range (min (inrD m₁ j) (inrD m₂ j) + 1)
  choose cPair hc0 hcmul using exists_descFactorial_mul
  let rookCoeff (m₁ m₂) (t : Fin d → ℕ) := ∏ j : Fin d, cPair (inrD m₁ j) (inrD m₂ j) (t j)
  let remVal (m₁ m₂) (t : Fin d → ℕ) :=
    U'.coeff m₁ * star (U'.coeff m₂) * K (inlD m₁ + (inrD m₂ - t)) (inlD m₂ + (inrD m₁ - t))
  let Z (N : ℕ) : ℂ := ∑ δ ∈ natSimplex d (N + 2 * M), (((N + 2 * M).factorial : ℂ) /
    ∏ j : Fin d, ((δ j).factorial : ℂ)) * ∑ m₁ ∈ S, ∑ m₂ ∈ S, wDesc m₁ δ * star (wDesc m₂ δ) *
      K (inlD m₁ + (δ - inrD m₁)) (inlD m₂ + (δ - inrD m₂))
  have hZ_nn (N : ℕ) : 0 ≤ (Z N).re := by
    dsimp only [Z]; rw [Complex.re_sum]; refine Finset.sum_nonneg fun δ _ ↦ ?_
    rw [show (((N + 2 * M).factorial : ℂ) / ∏ j : Fin d, ((δ j).factorial : ℂ)) =
      ((((N + 2 * M).factorial : ℝ) / ∏ j : Fin d, ((δ j).factorial : ℝ) : ℝ) : ℂ) by
        push_cast; rfl, Complex.re_ofReal_mul]
    refine mul_nonneg (by positivity) ?_
    let fIdx (m : (Fin d ⊕ Fin d) →₀ ℕ) : Fin d → ℕ := inlD m + (δ - inrD m)
    let idxSet := S.image fIdx; let cVec (α) : ℂ := ∑ m ∈ S with fIdx m = α, wDesc m δ
    have hmap : MapsTo fIdx S idxSet := fun _ hm ↦ Finset.mem_image_of_mem fIdx hm
    have hrew : (∑ m₁ ∈ S, ∑ m₂ ∈ S, wDesc m₁ δ * star (wDesc m₂ δ) * K (fIdx m₁) (fIdx m₂)) =
        ∑ α ∈ idxSet, ∑ β ∈ idxSet, cVec α * star (cVec β) * K α β := by
      rw [← Finset.sum_fiberwise_of_maps_to hmap]; refine Finset.sum_congr rfl fun α _ ↦ ?_
      rw [Finset.sum_comm, ← Finset.sum_fiberwise_of_maps_to hmap]
      refine Finset.sum_congr rfl fun β _ ↦ ?_; dsimp only [cVec]
      rw [star_sum, Finset.sum_mul, Finset.sum_mul]; simp_rw [Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun m₂ hm₂ ↦ Finset.sum_congr rfl
        fun m₁ hm₁ ↦ by rw [(Finset.mem_filter.mp hm₁).2, (Finset.mem_filter.mp hm₂).2]
    rw [hrew]; exact hpos idxSet cVec
  have hpair_id : ∀ m₁ ∈ S, ∀ m₂ ∈ S, ∀ N : ℕ, (∑ δ ∈ natSimplex d (N + 2 * M),
        (((N + 2 * M).factorial : ℂ) / ∏ j : Fin d, ((δ j).factorial : ℂ)) * (wDesc m₁ δ *
          star (wDesc m₂ δ) * K (inlD m₁ + (δ - inrD m₁)) (inlD m₂ + (δ - inrD m₂)))) =
      (((N + 2 * M).factorial : ℂ) / (N.factorial : ℂ)) * (U'.coeff m₁ * star (U'.coeff m₂) *
        K (inlD m₁ + inrD m₂) (inrD m₁ + inlD m₂)) + ∑ t ∈ (tBox m₁ m₂).erase 0,
        (rookCoeff m₁ m₂ t : ℂ) * (((N + 2 * M).factorial : ℂ) /
          ((N + ∑ j : Fin d, t j).factorial : ℂ)) * remVal m₁ m₂ t := fun m₁ hm₁ m₂ hm₂ N ↦ by
    have hM₁ := hanti m₁ hm₁; have hM₂ := hanti m₂ hm₂
    have hprod_rook (δ : Fin d → ℕ) : (∏ j : Fin d, ((δ j).descFactorial (inrD m₁ j) : ℂ)) *
          star (∏ j : Fin d, ((δ j).descFactorial (inrD m₂ j) : ℂ)) =
        ∑ t ∈ tBox m₁ m₂, (rookCoeff m₁ m₂ t : ℂ) *
          ∏ j : Fin d, ((δ j).descFactorial (inrD m₁ j + inrD m₂ j - t j) : ℂ) := by
      rw [show star (∏ j : Fin d, ((δ j).descFactorial (inrD m₂ j) : ℂ)) =
          ∏ j : Fin d, ((δ j).descFactorial (inrD m₂ j) : ℂ) by
        rw [star_prod]; exact Finset.prod_congr rfl fun _ _ ↦ by simp, ← Finset.prod_mul_distrib]
      have h1d (j : Fin d) : ((δ j).descFactorial (inrD m₁ j) : ℂ) *
            ((δ j).descFactorial (inrD m₂ j) : ℂ) =
          ∑ k ∈ Finset.range (min (inrD m₁ j) (inrD m₂ j) + 1), (cPair (inrD m₁ j) (inrD m₂ j) k
            : ℂ) * ((δ j).descFactorial (inrD m₁ j + inrD m₂ j - k) : ℂ) := by
        simpa [mul_assoc] using congrArg Complex.ofReal (hcmul (inrD m₁ j) (inrD m₂ j) (δ j))
      simp_rw [h1d]; rw [Finset.prod_univ_sum]; change ∑ t ∈ tBox m₁ m₂, _ = _
      exact Finset.sum_congr rfl fun t _ ↦ by rw [Finset.prod_mul_distrib]; simp [rookCoeff]
    trans ∑ t ∈ tBox m₁ m₂, (rookCoeff m₁ m₂ t : ℂ) *
        (((N + 2 * M).factorial : ℂ) / ((N + ∑ j : Fin d, t j).factorial : ℂ)) * remVal m₁ m₂ t
    · have hδ_eq (δ : Fin d → ℕ) : (((N + 2 * M).factorial : ℂ) /
          ∏ j : Fin d, ((δ j).factorial : ℂ)) * (wDesc m₁ δ * star (wDesc m₂ δ) *
          K (inlD m₁ + (δ - inrD m₁)) (inlD m₂ + (δ - inrD m₂))) = ∑ t ∈ tBox m₁ m₂,
          (rookCoeff m₁ m₂ t : ℂ) * (U'.coeff m₁ * star (U'.coeff m₂)) *
            ((((N + 2 * M).factorial : ℂ) / ∏ j : Fin d, ((δ j).factorial : ℂ)) *
              (∏ j : Fin d, ((δ j).descFactorial (inrD m₁ j + inrD m₂ j - t j) : ℂ)) *
              K (inlD m₁ + (δ - inrD m₁)) (inlD m₂ + (δ - inrD m₂))) := by
        dsimp only [wDesc]
        have hmul : (U'.coeff m₁ * ∏ j, ((δ j).descFactorial (inrD m₁ j) : ℂ)) *
            star (U'.coeff m₂ * ∏ j, ((δ j).descFactorial (inrD m₂ j) : ℂ)) =
            (U'.coeff m₁ * star (U'.coeff m₂)) * ∑ t ∈ tBox m₁ m₂, (rookCoeff m₁ m₂ t : ℂ) *
              ∏ j, ((δ j).descFactorial (inrD m₁ j + inrD m₂ j - t j) : ℂ) := by
          rw [star_mul', ← hprod_rook δ]; ring
        rw [hmul, Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [Finset.sum_congr rfl fun δ _ ↦ hδ_eq δ, Finset.sum_comm]
      refine Finset.sum_congr rfl fun t ht ↦ ?_
      have htb (j : Fin d) : t j ≤ inrD m₁ j ∧ t j ≤ inrD m₂ j :=
        le_min_iff.mp (Nat.lt_succ_iff.mp (Finset.mem_range.mp (Fintype.mem_piFinset.mp ht j)))
      let r : Fin d → ℕ := fun j ↦ inrD m₁ j + inrD m₂ j - t j
      have hq₁r : inrD m₁ ≤ r := fun j ↦ by have := (htb j).2; dsimp [r]; omega
      have hq₂r : inrD m₂ ≤ r := fun j ↦ by have := (htb j).1; dsimp [r]; omega
      have htsum_le : ∑ j : Fin d, t j ≤ M := hM₁ ▸ Finset.sum_le_sum fun j _ ↦ (htb j).1
      have hr_sum : ∑ j : Fin d, r j = 2 * M - ∑ j : Fin d, t j := by
        have hadd : (∑ j : Fin d, r j) + ∑ j : Fin d, t j = 2 * M := by
          rw [← Finset.sum_add_distrib, show (∑ j : Fin d, (r j + t j)) =
            ∑ j : Fin d, (inrD m₁ j + inrD m₂ j) from Finset.sum_congr rfl fun j _ ↦
              Nat.sub_add_cancel ((htb j).2.trans (Nat.le_add_left _ _)),
            Finset.sum_add_distrib, hM₁, hM₂]; ring
        omega
      dsimp only [remVal]
      rw [← Finset.mul_sum, simplex_descFactorial_sum hsphere (inlD m₁) (inrD m₁) (inlD m₂)
        (inrD m₂) r hq₁r hq₂r hr_sum (by omega),
        show (N + 2 * M) - (2 * M - ∑ j, t j) = N + ∑ j, t j by omega,
        show r - inrD m₁ = inrD m₂ - t from
          funext fun j ↦ by have := (htb j).2; simp only [Pi.sub_apply, r]; omega,
        show r - inrD m₂ = inrD m₁ - t from
          funext fun j ↦ by have := (htb j).1; simp only [Pi.sub_apply, r]; omega]; ring
    · rw [← Finset.add_sum_erase _ _
        (by simp [tBox, Fintype.mem_piFinset] : (0 : Fin d → ℕ) ∈ tBox m₁ m₂)]
      congr 1; dsimp only [remVal]
      rw [show rookCoeff m₁ m₂ 0 = 1 by simp [rookCoeff, hc0],
        show (∑ j : Fin d, (0 : Fin d → ℕ) j) = 0 by simp, add_zero,
        show inrD m₂ - 0 = inrD m₂ from funext fun _ ↦ Nat.sub_zero _,
        show inrD m₁ - 0 = inrD m₁ from funext fun _ ↦ Nat.sub_zero _,
        add_comm (inlD m₂) (inrD m₁), Complex.ofReal_one, one_mul]
  set goalC : ℂ := ∑ m₁ ∈ S, ∑ m₂ ∈ S, U'.coeff m₁ * star (U'.coeff m₂) *
    K (inlD m₁ + inrD m₂) (inrD m₁ + inlD m₂)
  let RN (N : ℕ) : ℝ := ((N + 2 * M).factorial : ℝ) / (N.factorial : ℝ)
  have hRN (N : ℕ) : (RN N : ℂ) = ((N + 2 * M).factorial : ℂ) / (N.factorial : ℂ) := by
    dsimp [RN]; push_cast; rfl
  have hf_ne (n : ℕ) : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hquo_eq (N : ℕ) : (RN N : ℂ)⁻¹ * Z N = goalC + ∑ m₁ ∈ S, ∑ m₂ ∈ S,
      ∑ t ∈ (tBox m₁ m₂).erase 0, ((rookCoeff m₁ m₂ t * ((N.factorial : ℝ) /
        ((N + ∑ j : Fin d, t j).factorial : ℝ)) : ℝ) : ℂ) * remVal m₁ m₂ t := by
    have hZ : Z N = (RN N : ℂ) * goalC + ∑ m₁ ∈ S, ∑ m₂ ∈ S, ∑ t ∈ (tBox m₁ m₂).erase 0,
        (rookCoeff m₁ m₂ t : ℂ) * (((N + 2 * M).factorial : ℂ) /
          ((N + ∑ j : Fin d, t j).factorial : ℂ)) * remVal m₁ m₂ t := by
      dsimp only [Z, goalC]; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm, hRN]
      rw [Finset.sum_congr rfl fun m₁ hm₁ ↦ by
        rw [Finset.sum_comm, Finset.sum_congr rfl fun m₂ hm₂ ↦ hpair_id m₁ hm₁ m₂ hm₂ N,
          Finset.sum_add_distrib], Finset.sum_add_distrib]
    have hRN0 : (RN N : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by dsimp [RN]; positivity)
    rw [hZ, mul_add, ← mul_assoc, inv_mul_cancel₀ hRN0, one_mul]
    congr 1; simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
      Finset.sum_congr rfl fun _ _ ↦ ?_
    rw [hRN]; push_cast; field_simp [hf_ne (N + 2 * M), hf_ne N, hf_ne _]
  have htend_zero (k : ℕ) (hk : 1 ≤ k) :
      Tendsto (fun N : ℕ ↦ (N.factorial : ℝ) / ((N + k).factorial : ℝ)) atTop (𝓝 0) :=
    squeeze_zero (g := fun N : ℕ ↦ 1 / ((N : ℝ) + 1)) (fun _ ↦ by positivity) (fun N ↦ by
      have hfac : (((N : ℝ) + 1) * (N.factorial : ℝ)) ≤ ((N + k).factorial : ℝ) := by
        exact_mod_cast (Nat.factorial_succ N ▸ Nat.factorial_le (by omega : N + 1 ≤ N + k))
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith)
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have htend_sum : ∀ {α : Type} (A : Finset α) (g : α → ℕ → ℂ),
      (∀ x ∈ A, Tendsto (g x) atTop (𝓝 0)) → Tendsto (fun N ↦ ∑ x ∈ A, g x N) atTop (𝓝 0) := by
    intro α A g hg
    induction A using Finset.induction_on with
    | empty => simp
    | insert x s hx ih =>
      simp_rw [Finset.sum_insert hx]
      simpa using (hg x (Finset.mem_insert_self x s)).add
        (ih fun y hy ↦ hg y (Finset.mem_insert_of_mem hy))
  have htend_C : Tendsto (fun N : ℕ ↦ (RN N : ℂ)⁻¹ * Z N) atTop (𝓝 goalC) := by
    rw [← add_zero goalC]; simp_rw [hquo_eq]
    refine tendsto_const_nhds.add (htend_sum S _ fun m₁ _ ↦
      htend_sum S _ fun m₂ _ ↦ htend_sum _ _ fun t ht ↦ ?_)
    obtain ⟨j₀, hj₀⟩ := ne_iff.mp (Finset.mem_erase.mp ht).1
    have hpos_t : 1 ≤ ∑ j : Fin d, t j := (Nat.one_le_iff_ne_zero.mpr hj₀).trans
      (Finset.single_le_sum (f := t) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j₀))
    have ht1 : Tendsto (fun N : ℕ ↦ rookCoeff m₁ m₂ t *
        ((N.factorial : ℝ) / ((N + ∑ j : Fin d, t j).factorial : ℝ))) atTop (𝓝 0) := by
      simpa using (htend_zero _ hpos_t).const_mul (rookCoeff m₁ m₂ t)
    simpa [Complex.ofReal_mul] using
      ((Complex.continuous_ofReal.tendsto 0).comp ht1).mul_const (remVal m₁ m₂ t)
  exact ge_of_tendsto ((Complex.continuous_re.tendsto goalC).comp htend_C)
    (Eventually.of_forall fun N ↦ by
      change 0 ≤ ((RN N : ℂ)⁻¹ * Z N).re; rw [← Complex.ofReal_inv, Complex.re_ofReal_mul]
      exact mul_nonneg (inv_nonneg.mpr (by dsimp [RN]; positivity)) (hZ_nn N))

private lemma exists_measure_of_positive_realSpherePoly {d : ℕ}
    (Lℝ : MvPolynomial (Fin d ⊕ Fin d) ℝ →ₗ[ℝ] ℝ)
    (hpos_sphere : ∀ f : MvPolynomial (Fin d ⊕ Fin d) ℝ,
      (∀ ζ : CSphere d, 0 ≤ realSphereEval d f ζ) → 0 ≤ Lℝ f) :
    ∃ μ : Measure (CSphere d), IsFiniteMeasure μ ∧
      ∀ f : MvPolynomial (Fin d ⊕ Fin d) ℝ, ∫ ζ, realSphereEval d f ζ ∂μ = Lℝ f := by
  classical
  have hwd (f₁ f₂ : MvPolynomial (Fin d ⊕ Fin d) ℝ)
      (h : realSphereEval d f₁ = realSphereEval d f₂) : Lℝ f₁ = Lℝ f₂ := by
    have h1 := hpos_sphere (f₁ - f₂) fun ζ ↦ by rw [map_sub]; simp [h]
    have h2 := hpos_sphere (f₂ - f₁) fun ζ ↦ by rw [map_sub]; simp [h]
    rw [map_sub] at h1 h2; linarith
  let subA := (realSphereEval d).range.toSubmodule
  have hmem : ∀ g : subA, ∃ f : MvPolynomial (Fin d ⊕ Fin d) ℝ, realSphereEval d f = g.1 := (·.2)
  let l₀ : subA →ₗ[ℝ] ℝ :=
    { toFun := fun g ↦ Lℝ (hmem g).choose
      map_add' := fun g₁ g₂ ↦ by
        rw [← map_add]; exact hwd _ _ (by
          rw [map_add, (hmem g₁).choose_spec, (hmem g₂).choose_spec, (hmem (g₁ + g₂)).choose_spec]
          rfl)
      map_smul' := fun r g ↦ by
        rw [RingHom.id_apply, ← LinearMap.map_smul]; exact hwd _ _ (by
          rw [map_smul, (hmem g).choose_spec, (hmem (r • g)).choose_spec]; rfl) }
  have hl₀ (f : MvPolynomial (Fin d ⊕ Fin d) ℝ) : l₀ ⟨realSphereEval d f, ⟨f, rfl⟩⟩ = Lℝ f :=
    hwd _ _ (hmem ⟨realSphereEval d f, ⟨f, rfl⟩⟩).choose_spec
  have hC (c : ℝ) : Lℝ (C c) = Lℝ 1 * c := by
    rw [show C c = c • (1 : MvPolynomial (Fin d ⊕ Fin d) ℝ) by
      rw [Algebra.smul_def, mul_one, MvPolynomial.algebraMap_eq], map_smul, smul_eq_mul, mul_comm]
  let l₀CLM : subA →L[ℝ] ℝ := l₀.mkContinuous (Lℝ 1) fun g ↦ by
    obtain ⟨f, hf⟩ := hmem g; change ‖l₀ g‖ ≤ Lℝ 1 * ‖g.1‖
    rw [← hf, show g = ⟨realSphereEval d f, ⟨f, rfl⟩⟩ from Subtype.ext hf.symm, hl₀ f,
      Real.norm_eq_abs, abs_le]
    have hbd (ζ) := abs_le.mp ((Real.norm_eq_abs _).symm.trans_le
      (ContinuousMap.norm_coe_le_norm (realSphereEval d f) ζ))
    have h1 := hpos_sphere (C ‖realSphereEval d f‖ - f) fun ζ ↦ by
      rw [map_sub, ContinuousMap.sub_apply, realSphereEval_apply, eval_C]; linarith [(hbd ζ).2]
    have h2 := hpos_sphere (C ‖realSphereEval d f‖ + f) fun ζ ↦ by
      rw [map_add, ContinuousMap.add_apply, realSphereEval_apply, eval_C]; linarith [(hbd ζ).1]
    rw [map_sub, hC] at h1; rw [map_add, hC] at h2; exact ⟨by linarith, by linarith⟩
  have hdense := denseRange_realSphereEval_subtype d
  let Λ : C(CSphere d, ℝ) →L[ℝ] ℝ := l₀CLM.extend subA.subtypeL
  have hΛ_poly (f : MvPolynomial (Fin d ⊕ Fin d) ℝ) : Λ (realSphereEval d f) = Lℝ f :=
    (l₀CLM.extend_eq hdense (Isometry.isUniformInducing fun _ _ ↦ rfl)
      ⟨realSphereEval d f, ⟨f, rfl⟩⟩).trans (hl₀ f)
  have hΛ_pos (h : C(CSphere d, ℝ)) (hh : 0 ≤ h) : 0 ≤ Λ h := by
    refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
    let ε : ℝ := δ / (2 * (‖Λ‖ + 1)); have hε : 0 < ε := by positivity
    obtain ⟨g, hg⟩ := denseRange_iff.mp hdense (h + ContinuousMap.const _ ε) ε hε
    obtain ⟨f, hf⟩ := hmem g
    have hfn : ‖realSphereEval d f - (h + ContinuousMap.const _ ε)‖ < ε := by
      rwa [dist_eq_norm, show subA.subtypeL g = realSphereEval d f from hf.symm, norm_sub_rev] at hg
    have hf_pos : 0 ≤ Λ (realSphereEval d f) := by
      rw [hΛ_poly]; refine hpos_sphere f fun ζ ↦ ?_
      have hd := abs_lt.mp ((Real.norm_eq_abs _).symm.trans_lt
        ((ContinuousMap.norm_coe_le_norm _ ζ).trans_lt hfn))
      rw [ContinuousMap.sub_apply, ContinuousMap.add_apply, ContinuousMap.const_apply] at hd
      linarith [show 0 ≤ h ζ from hh ζ, hd.1]
    have hdiff : ‖realSphereEval d f - h‖ ≤ 2 * ε :=
      (norm_sub_le_norm_sub_add_norm_sub _ (h + ContinuousMap.const _ ε) _).trans
        ((add_le_add hfn.le ((ContinuousMap.norm_le _ hε.le).mpr fun _ ↦ by
          simp [Real.norm_eq_abs, abs_of_pos hε])).trans_eq (by ring))
    have hbd : Λ (realSphereEval d f) - Λ h ≤ δ := by
      rw [← Λ.map_sub]
      calc Λ (realSphereEval d f - h) ≤ ‖Λ (realSphereEval d f - h)‖ := le_abs_self _
        _ ≤ ‖Λ‖ * ‖realSphereEval d f - h‖ := Λ.le_opNorm _
        _ ≤ ‖Λ‖ * (2 * ε) := mul_le_mul_of_nonneg_left hdiff (norm_nonneg _)
        _ = δ * (‖Λ‖ / (‖Λ‖ + 1)) := by dsimp [ε]; field_simp
        _ ≤ δ := mul_le_of_le_one_right hδ.le
            ((div_le_one (by positivity : (0 : ℝ) < ‖Λ‖ + 1)).mpr (by linarith))
    linarith
  obtain ⟨μ, hμ_reg, hμ_int⟩ := LinearMap.exists_regular_integral_eq Λ.toLinearMap hΛ_pos
  exact ⟨μ, ⟨hμ_reg.lt_top_of_isCompact isCompact_univ⟩,
    fun f ↦ (hμ_int (realSphereEval d f)).trans (hΛ_poly f)⟩

private lemma conjPoly_realToConjPoly {d : ℕ} (f : MvPolynomial (Fin d ⊕ Fin d) ℝ) :
    conjPoly d (realToConjPoly d f) = realToConjPoly d f := by
  induction f using MvPolynomial.induction_on with
  | C c =>
    rw [realToConjPoly, MvPolynomial.eval₂Hom_C, RingHom.comp_apply, conjPoly_eq,
      MvPolynomial.map_C, MvPolynomial.rename_C, Complex.ofRealHom_eq_coe, Complex.conj_ofReal]
  | add _ _ hp hq => simp [hp, hq]
  | mul_X _ s hp =>
    rw [map_mul, map_mul, hp]; congr 1; cases s with
    | inl r =>
      rw [realToConjPoly, MvPolynomial.eval₂Hom_X', Sum.elim_inl, conjPoly_eq]
      simp only [map_mul, map_add, MvPolynomial.map_C, MvPolynomial.map_X,
        MvPolynomial.rename_C, MvPolynomial.rename_X, Sum.swap_inl, Sum.swap_inr, map_inv₀,
        map_ofNat]; ring
    | inr r =>
      rw [realToConjPoly, MvPolynomial.eval₂Hom_X', Sum.elim_inr, conjPoly_eq]
      simp only [map_mul, map_sub, MvPolynomial.map_C, MvPolynomial.map_X,
        MvPolynomial.rename_C, MvPolynomial.rename_X, Sum.swap_inl, Sum.swap_inr, map_neg,
        map_div₀, Complex.conj_I, map_ofNat]
      rw [show (-Complex.I / 2 : ℂ) = -(Complex.I / 2) by ring, MvPolynomial.C_neg, neg_neg]; ring

private lemma realToConjPoly_sum_X_sq (d : ℕ) :
    realToConjPoly d (∑ s : Fin d ⊕ Fin d, X s ^ 2) = normSqPoly d := by
  rw [Fintype.sum_sum_type, ← Finset.sum_add_distrib, map_sum, normSqPoly_def]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  simp only [map_add, map_pow, realToConjPoly, MvPolynomial.eval₂Hom_X', Sum.elim_inl,
    Sum.elim_inr, mul_pow]
  rw [← MvPolynomial.C_pow, ← MvPolynomial.C_pow, show (2⁻¹ : ℂ) ^ 2 = (4⁻¹ : ℂ) by norm_num,
    show (-(Complex.I / 2)) ^ 2 = -(4⁻¹ : ℂ) by ring_nf; rw [Complex.I_sq]; norm_num,
    MvPolynomial.C_neg]
  calc C (4⁻¹ : ℂ) * (X (Sum.inl r) + X (Sum.inr r)) ^ 2 +
        -(C (4⁻¹ : ℂ)) * (X (Sum.inl r) - X (Sum.inr r)) ^ 2
      = C (4⁻¹ : ℂ) * C 4 * (X (Sum.inl r) * X (Sum.inr r)) := by rw [map_ofNat]; ring
    _ = X (Sum.inl r) * X (Sum.inr r) := by rw [← MvPolynomial.C_mul]; norm_num

/-- **Putinar's Moment Theorem on the Complex Unit Sphere**: a multi-index kernel `K` is the mixed
moment kernel of a finite positive Borel measure on `∂𝔹^d` iff `K` is Hermitian, positive
semidefinite on finite subsets of `Fin d → ℕ`, and satisfies
`K α β = ∑ j, K (α + e_j) (β + e_j)`. -/
theorem exists_measure_complexSphere_moments_iff {d : ℕ} (K : (Fin d → ℕ) → (Fin d → ℕ) → ℂ) :
    (∃ μ : Measure (Metric.sphere (0 : EuclideanSpace ℂ (Fin d)) 1), IsFiniteMeasure μ ∧
      ∀ α β : Fin d → ℕ, K α β = ∫ ζ, (∏ j : Fin d, (ζ.1 j) ^ (α j)) *
        (∏ j : Fin d, star (ζ.1 j) ^ (β j)) ∂μ) ↔
      (∀ α β : Fin d → ℕ, K β α = star (K α β)) ∧
        (∀ (s : Finset (Fin d → ℕ)) (c : (Fin d → ℕ) → ℂ),
          0 ≤ (∑ α ∈ s, ∑ β ∈ s, c α * star (c β) * K α β).re) ∧
        (∀ α β : Fin d → ℕ, K α β = ∑ j : Fin d, K (α + Pi.single j 1) (β + Pi.single j 1)) := by
  constructor
  · rintro ⟨μ, hfin, hK⟩; refine ⟨fun α β ↦ ?_, fun s c ↦ ?_, fun α β ↦ ?_⟩
    · rw [hK, hK, Complex.star_def, ← integral_conj]
      refine integral_congr_ae (Eventually.of_forall fun ζ ↦ ?_); dsimp only
      rw [← Complex.star_def, star_mul', star_prod, star_prod]; simp_rw [← star_pow, star_star]
      ring
    · simp_rw [hK]
      let f (α : Fin d → ℕ) (ζ : CSphere d) : ℂ := c α * ∏ j : Fin d, (ζ.1 j) ^ (α j)
      have hterm (α β : Fin d → ℕ) : c α * star (c β) *
          (∫ ζ, (∏ j : Fin d, (ζ.1 j) ^ (α j)) * (∏ j : Fin d, star (ζ.1 j) ^ (β j)) ∂μ) =
          ∫ ζ, f α ζ * star (f β ζ) ∂μ := by
        rw [← integral_const_mul]; refine integral_congr_ae (Eventually.of_forall fun ζ ↦ ?_)
        dsimp only [f]; rw [star_mul', star_prod]; simp_rw [← star_pow]; ring
      have hcm (γ : Fin d → ℕ) : Continuous (f γ) := by fun_prop
      have hcc (α β : Fin d → ℕ) : Continuous (fun ζ ↦ f α ζ * star (f β ζ)) :=
        (hcm α).mul (hcm β).star
      have hsum_in (α : Fin d → ℕ) :
          (∑ β ∈ s, ∫ ζ, f α ζ * star (f β ζ) ∂μ) = ∫ ζ, ∑ β ∈ s, f α ζ * star (f β ζ) ∂μ :=
        (integral_finset_sum_sphere s μ _ fun β _ ↦ hcc α β).symm
      have hsum_out : (∑ α ∈ s, ∫ ζ, ∑ β ∈ s, f α ζ * star (f β ζ) ∂μ) =
          ∫ ζ, ∑ α ∈ s, ∑ β ∈ s, f α ζ * star (f β ζ) ∂μ :=
        (integral_finset_sum_sphere s μ _ fun α _ ↦ by
          have h1 : ∀ β ∈ s, Continuous (fun ζ ↦ f α ζ * star (f β ζ)) := fun β _ ↦ hcc α β
          fun_prop).symm
      simp_rw [hterm, hsum_in]; rw [hsum_out]
      let sqFun : CSphere d → ℝ := fun ζ ↦ ‖∑ α ∈ s, f α ζ‖ ^ 2
      have hsq (ζ : CSphere d) : (∑ α ∈ s, ∑ β ∈ s, f α ζ * star (f β ζ)) = (sqFun ζ : ℂ) := by
        set z := ∑ α ∈ s, f α ζ
        rw [show (sqFun ζ : ℂ) = z * star z by
          change ((‖z‖ ^ 2 : ℝ) : ℂ) = z * star z
          rw [mul_comm, Complex.star_def, Complex.conj_mul']; push_cast; ring]
        dsimp only [z]; rw [star_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun _ _ ↦ (Finset.mul_sum _ _ _).symm
      have hq : (∫ ζ, (∑ α ∈ s, ∑ β ∈ s, f α ζ * star (f β ζ)) ∂μ) =
          ((∫ ζ, sqFun ζ ∂μ : ℝ) : ℂ) :=
        (integral_congr_ae (Eventually.of_forall hsq)).trans
          (integral_ofReal (𝕜 := ℂ) (μ := μ) (f := sqFun))
      rw [hq, Complex.ofReal_re]; exact integral_nonneg fun _ ↦ sq_nonneg _
    · simp_rw [hK]
      have hcj (j : Fin d) : Continuous (fun ζ : CSphere d ↦
          (∏ i : Fin d, (ζ.1 i) ^ ((α + Pi.single j 1 : Fin d → ℕ) i)) *
            (∏ i : Fin d, star (ζ.1 i) ^ ((β + Pi.single j 1 : Fin d → ℕ) i))) := by fun_prop
      rw [← integral_finset_sum_sphere Finset.univ μ _ fun j _ ↦ hcj j]
      refine integral_congr_ae (Eventually.of_forall fun ζ ↦ ?_); dsimp only
      have hnorm : (∑ j : Fin d, ((‖ζ.1 j‖ ^ 2 : ℝ) : ℂ)) = 1 := by
        have h1 : ‖ζ.1‖ ^ 2 = 1 := by rw [mem_sphere_zero_iff_norm.mp ζ.2, one_pow]
        rw [EuclideanSpace.norm_sq_eq] at h1; exact_mod_cast h1
      have hsh (w : Fin d → ℂ) (γ : Fin d → ℕ) (j : Fin d) :
          (∏ i : Fin d, w i ^ (γ + Pi.single j 1 : Fin d → ℕ) i) =
            (∏ i : Fin d, w i ^ γ i) * w j := by
        simp_rw [Pi.add_apply, pow_add]; rw [Finset.prod_mul_distrib]; congr 1
        rw [Finset.prod_eq_single j (fun i _ hi ↦ by simp [Pi.single_eq_of_ne hi]) (by simp),
          Pi.single_eq_same, pow_one]
      have hterm (j : Fin d) : (∏ i : Fin d, (ζ.1 i) ^ ((α + Pi.single j 1 : Fin d → ℕ) i)) *
              (∏ i : Fin d, star (ζ.1 i) ^ ((β + Pi.single j 1 : Fin d → ℕ) i)) =
            ((∏ i : Fin d, (ζ.1 i) ^ (α i)) * (∏ i : Fin d, star (ζ.1 i) ^ (β i))) *
              ((‖ζ.1 j‖ ^ 2 : ℝ) : ℂ) := by
        rw [hsh (fun i ↦ ζ.1 i) α j, hsh (fun i ↦ star (ζ.1 i)) β j]
        have hzz : ζ.1 j * star (ζ.1 j) = ((‖ζ.1 j‖ ^ 2 : ℝ) : ℂ) := by
          rw [mul_comm, Complex.star_def, Complex.conj_mul']; push_cast; ring
        linear_combination ((∏ i, ζ.1 i ^ α i) * (∏ i, star (ζ.1 i) ^ β i)) * hzz
      simp_rw [hterm, ← Finset.mul_sum, hnorm, mul_one]
  · rintro ⟨hH, hpos, hsphere⟩
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · refine ⟨0, inferInstance, fun α β ↦ ?_⟩; rw [hsphere α β]; simp
    · let Lℝ : MvPolynomial (Fin d ⊕ Fin d) ℝ →ₗ[ℝ] ℝ :=
        { toFun := fun f ↦ (kernelPolyLinear K (realToConjPoly d f)).re
          map_add' := fun f g ↦ by rw [map_add, map_add, Complex.add_re]
          map_smul' := fun r f ↦ by
            rw [RingHom.id_apply, Algebra.smul_def, MvPolynomial.algebraMap_eq, map_mul,
              show realToConjPoly d (C r) = (r : ℂ) • 1 by
                simp [realToConjPoly, Algebra.smul_def, MvPolynomial.algebraMap_eq],
              smul_mul_assoc, one_mul, LinearMap.map_smul, smul_eq_mul, Complex.re_ofReal_mul,
              smul_eq_mul] }
      let Ssq : MvPolynomial (Fin d ⊕ Fin d) ℝ := ∑ s : Fin d ⊕ Fin d, X s ^ 2
      let genSet : Set (MvPolynomial (Fin d ⊕ Fin d) ℝ) := {1 - Ssq, Ssq - 1}
      let Mqm := AddSubmonoid.quadraticModuleClosure genSet
      have hArch : Mqm.IsArchimedeanQuadraticModule := by
        rw [AddSubmonoid.isArchimedeanQuadraticModule_iff_sum_X_sq]
        exact ⟨AddSubmonoid.isQuadraticModule_quadraticModuleClosure genSet, 1, by
          simpa [Ssq] using AddSubmonoid.subset_quadraticModuleClosure genSet (mem_insert _ _)⟩
      have hM_nn : ∀ f ∈ Mqm, 0 ≤ Lℝ f := by
        intro f hf; dsimp only [Mqm] at hf; rw [AddSubmonoid.quadraticModuleClosure_def] at hf
        induction hf using AddSubmonoid.closure_induction with
        | mem y hy =>
          rcases hy with ⟨a, rfl⟩ | ⟨a, g, hg, rfl⟩
          · change 0 ≤ (kernelPolyLinear K (realToConjPoly d (a ^ 2))).re
            rw [pow_two, map_mul]; nth_rw 2 [← conjPoly_realToConjPoly (d := d) a]
            exact kernelPolyLinear_mul_conjPoly_nonneg hpos hsphere (realToConjPoly d a)
          · change 0 ≤ (kernelPolyLinear K (realToConjPoly d (a ^ 2 * g))).re
            rcases hg with rfl | hg
            · rw [show realToConjPoly d (a ^ 2 * (1 - Ssq)) =
                  -(realToConjPoly d (a ^ 2) * (normSqPoly d - 1)) by
                    rw [map_mul, map_sub, map_one, realToConjPoly_sum_X_sq]; ring,
                map_neg, kernelPolyLinear_mul_normSqPoly_sub_one hsphere, neg_zero, Complex.zero_re]
            · rw [mem_singleton_iff.mp hg, show realToConjPoly d (a ^ 2 * (Ssq - 1)) =
                  realToConjPoly d (a ^ 2) * (normSqPoly d - 1) by
                    rw [map_mul, map_sub, map_one, realToConjPoly_sum_X_sq],
                kernelPolyLinear_mul_normSqPoly_sub_one hsphere, Complex.zero_re]
        | zero => simp
        | add _ _ _ _ ha hb => rw [map_add]; exact add_nonneg ha hb
      have hpos_sphere (f : MvPolynomial (Fin d ⊕ Fin d) ℝ)
          (hf : ∀ ζ : CSphere d, 0 ≤ realSphereEval d f ζ) : 0 ≤ Lℝ f := by
        have hk_nn (k : ℕ) : 0 ≤ Lℝ f + (1 / ((k : ℝ) + 1)) * Lℝ 1 := by
          set ε : ℝ := 1 / ((k : ℝ) + 1)
          have hmem : f + C ε ∈ Mqm := by
            refine MvPolynomial.mem_of_forall_eval_pos_of_isArchimedeanQuadraticModule hArch
              fun x hx ↦ ?_
            rw [MvPolynomial.basicClosedSet_quadraticModuleClosure] at hx
            have hx1 := MvPolynomial.mem_basicClosedSet_iff.mp hx _ (mem_insert _ _)
            have hx2 := MvPolynomial.mem_basicClosedSet_iff.mp hx _ (mem_insert_of_mem _ rfl)
            have hx_norm : ∑ s : Fin d ⊕ Fin d, x s ^ 2 = 1 := by
              simp only [Ssq, map_sub, map_one, map_sum, map_pow, eval_X] at hx1 hx2; linarith
            let z := (cToR d).symm (WithLp.toLp 2 x)
            have hz_mem : z ∈ sphere (0 : CSpace d) 1 := by
              rw [mem_sphere_zero_iff_norm, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow,
                (cToR d).symm.norm_map, EuclideanSpace.norm_sq_eq]
              simpa [Real.norm_eq_abs, sq_abs] using hx_norm
            have hx_eq : x = fun s ↦ cToR d z s := funext fun s ↦ (congrArg
              (fun u : EuclideanSpace ℝ (Fin d ⊕ Fin d) ↦ u s)
              ((cToR d).apply_symm_apply (WithLp.toLp 2 x))).symm
            rw [map_add, eval_C, show eval x f = realSphereEval d f ⟨z, hz_mem⟩ from
              (congrArg (fun v ↦ eval v f) hx_eq).trans (realSphereEval_apply f ⟨z, hz_mem⟩).symm]
            linarith [hf ⟨z, hz_mem⟩, show (0 : ℝ) < ε by positivity]
          have hnn := hM_nn _ hmem
          rwa [map_add, show C ε = ε • (1 : MvPolynomial (Fin d ⊕ Fin d) ℝ) by
            rw [Algebra.smul_def, mul_one, MvPolynomial.algebraMap_eq],
            map_smul, smul_eq_mul] at hnn
        exact ge_of_tendsto (by
            simpa using tendsto_const_nhds.add
              ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).mul_const (Lℝ 1)))
          (Eventually.of_forall hk_nn)
      obtain ⟨μ, hμ_fin, hμ_real⟩ := exists_measure_of_positive_realSpherePoly Lℝ hpos_sphere
      have hL_real (f : MvPolynomial (Fin d ⊕ Fin d) ℝ) :
          kernelPolyLinear K (realToConjPoly d f) =
            ∫ ζ, complexSphereEval d (realToConjPoly d f) ζ ∂μ := by
        have hself : star (kernelPolyLinear K (realToConjPoly d f)) =
            kernelPolyLinear K (realToConjPoly d f) := by
          rw [← kernelPolyLinear_conjPoly hH, conjPoly_realToConjPoly]
        have hre_eq : kernelPolyLinear K (realToConjPoly d f) = (Lℝ f : ℂ) := by
          apply Complex.ext <;>
            [rfl; (have := congrArg Complex.im hself; simp at this ⊢; linarith)]
        rw [hre_eq, ← hμ_real f]; refine (integral_ofReal (f := realSphereEval d f)).symm.trans
          (integral_congr_ae (Eventually.of_forall fun ζ ↦ ?_))
        dsimp only; rw [complexSphereEval_apply, evalComplexConj_realToConjPoly,
          realSphereEval_apply]; rfl
      have hdecomp : ∀ P : MvPolynomial (Fin d ⊕ Fin d) ℂ,
          ∃ f₁ f₂ : MvPolynomial (Fin d ⊕ Fin d) ℝ,
            P = realToConjPoly d f₁ + C Complex.I * realToConjPoly d f₂ := by
        have hc : (C Complex.I : MvPolynomial (Fin d ⊕ Fin d) ℂ) * C (-(Complex.I / 2)) =
            C (2⁻¹ : ℂ) := by
          rw [← MvPolynomial.C_mul]; congr 1; ring_nf; rw [Complex.I_sq]; norm_num
        have hc2 : (C (2⁻¹ : ℂ) : MvPolynomial (Fin d ⊕ Fin d) ℂ) + C (2⁻¹ : ℂ) = 1 := by
          rw [← MvPolynomial.C_add]; norm_num
        have hI : C Complex.I * C Complex.I = (-1 : MvPolynomial (Fin d ⊕ Fin d) ℂ) := by
          rw [← MvPolynomial.C_mul, Complex.I_mul_I, map_neg, map_one]
        have hX (s : Fin d ⊕ Fin d) : ∃ x₁ x₂ : MvPolynomial (Fin d ⊕ Fin d) ℝ,
            (X s : MvPolynomial (Fin d ⊕ Fin d) ℂ) =
              realToConjPoly d x₁ + C Complex.I * realToConjPoly d x₂ := by
          cases s with
          | inl r =>
            refine ⟨X (Sum.inl r), X (Sum.inr r), ?_⟩
            simp only [realToConjPoly, MvPolynomial.eval₂Hom_X', Sum.elim_inl, Sum.elim_inr,
              ← mul_assoc, hc]; linear_combination X (Sum.inl r) * hc2.symm
          | inr r =>
            refine ⟨X (Sum.inl r), -X (Sum.inr r), ?_⟩; rw [map_neg, mul_neg]
            simp only [realToConjPoly, MvPolynomial.eval₂Hom_X', Sum.elim_inl, Sum.elim_inr,
              ← mul_assoc, hc]; linear_combination X (Sum.inr r) * hc2.symm
        intro P; induction P using MvPolynomial.induction_on with
        | C c =>
          refine ⟨C c.re, C c.im, ?_⟩
          simp only [realToConjPoly, MvPolynomial.eval₂Hom_C, RingHom.comp_apply,
            Complex.ofRealHom_eq_coe, ← MvPolynomial.C_mul, ← MvPolynomial.C_add]
          congr 1; rw [mul_comm Complex.I, Complex.re_add_im]
        | add _ _ hA hB =>
          obtain ⟨a₁, a₂, rfl⟩ := hA; obtain ⟨b₁, b₂, rfl⟩ := hB
          exact ⟨a₁ + b₁, a₂ + b₂, by simp only [map_add]; ring⟩
        | mul_X _ s hA =>
          obtain ⟨a₁, a₂, rfl⟩ := hA; obtain ⟨x₁, x₂, hx⟩ := hX s
          refine ⟨a₁ * x₁ - a₂ * x₂, a₁ * x₂ + a₂ * x₁, ?_⟩
          rw [hx]; simp only [map_add, map_sub, map_mul]
          linear_combination realToConjPoly d a₂ * realToConjPoly d x₂ * hI
      have hL_all (P : MvPolynomial (Fin d ⊕ Fin d) ℂ) :
          kernelPolyLinear K P = ∫ ζ, complexSphereEval d P ζ ∂μ := by
        obtain ⟨f₁, f₂, rfl⟩ := hdecomp P
        rw [show ∀ Q : MvPolynomial (Fin d ⊕ Fin d) ℂ, C Complex.I * Q = Complex.I • Q
          from fun _ ↦ by rw [Algebra.smul_def, MvPolynomial.algebraMap_eq],
          map_add, LinearMap.map_smul, hL_real f₁, hL_real f₂, map_add, map_smul]
        let g₁ := complexSphereEval d (realToConjPoly d f₁)
        let g₂ := complexSphereEval d (realToConjPoly d f₂)
        exact (congrArg (∫ ζ, g₁ ζ ∂μ + ·) (integral_smul Complex.I (⇑g₂)).symm).trans
          (integral_add (sphere_int μ g₁.continuous)
            ((sphere_int μ g₂.continuous).smul Complex.I)).symm
      refine ⟨μ, hμ_fin, fun α β ↦ ?_⟩
      let m : (Fin d ⊕ Fin d) →₀ ℕ := Finsupp.equivFunOnFinite.symm (Sum.elim α β)
      have hm := hL_all (monomial m 1); rw [kernelPolyLinear_monomial, one_mul] at hm
      have hm_inl (j : Fin d) : m (Sum.inl j) = α j := by simp [m]
      have hm_inr (j : Fin d) : m (Sum.inr j) = β j := by simp [m]
      simp_rw [hm_inl, hm_inr] at hm
      refine hm.trans (integral_congr_ae (Eventually.of_forall fun ζ ↦ ?_))
      rw [complexSphereEval_apply, evalComplexConj_monomial, one_mul]; simp_rw [hm_inl, hm_inr]

/-- **Putinar's Moment Theorem with Uniqueness**: a Hermitian positive-semidefinite kernel `K` is
represented by a unique finite positive Borel measure on `∂𝔹^d` iff `K` satisfies the spherical
shift identity. -/
theorem existsUnique_measure_complexSphere_moments_iff {d : ℕ}
    {K : (Fin d → ℕ) → (Fin d → ℕ) → ℂ} (hH : ∀ α β : Fin d → ℕ, K β α = star (K α β))
    (hpos : ∀ (s : Finset (Fin d → ℕ)) (c : (Fin d → ℕ) → ℂ),
      0 ≤ (∑ α ∈ s, ∑ β ∈ s, c α * star (c β) * K α β).re) :
    (∃! μ : Measure (Metric.sphere (0 : EuclideanSpace ℂ (Fin d)) 1), IsFiniteMeasure μ ∧
      ∀ α β : Fin d → ℕ, K α β = ∫ ζ, (∏ j : Fin d, (ζ.1 j) ^ (α j)) *
        (∏ j : Fin d, star (ζ.1 j) ^ (β j)) ∂μ) ↔
      (∀ α β : Fin d → ℕ, K α β = ∑ j : Fin d, K (α + Pi.single j 1) (β + Pi.single j 1)) := by
  constructor
  · rintro ⟨μ, hμ, _⟩; exact ((exists_measure_complexSphere_moments_iff K).mp ⟨μ, hμ⟩).2.2
  · intro hsphere
    obtain ⟨μ, hμ_fin, hμ_mom⟩ :=
      (exists_measure_complexSphere_moments_iff K).mpr ⟨hH, hpos, hsphere⟩
    exact ⟨μ, ⟨hμ_fin, hμ_mom⟩, fun ν ⟨hν_fin, hν_mom⟩ ↦
      ext_of_forall_integral_complexSphere_monomial_eq fun α β ↦
        (hν_mom α β).symm.trans (hμ_mom α β)⟩

end MeasureTheory
