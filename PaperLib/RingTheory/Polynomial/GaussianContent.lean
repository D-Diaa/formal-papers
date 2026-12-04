/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.TrivSqZeroExt.Basic
public import PaperLib.RingTheory.Polynomial.Gaussian

import PaperLib.RingTheory.MultiplicativeIdeal.PruferRing
import PaperLib.RingTheory.Polynomial.GaussianFiberCone
import TauCeti.RingTheory.TrivSqZeroExt

/-!
# Invertibility and Local Principality of Gaussian Polynomial Content Ideals

Let $R$ be a commutative ring and let $f \in R[X]$ be a Gaussian polynomial
(`Polynomial.IsGaussian f`), meaning $c(f g) = c(f)\,c(g)$ for every $g \in R[X]$. While
Dedekind–Mertens cancellation shows unconditionally that fractional invertibility of $c(f)$ in the
total ring of fractions implies $f$ is Gaussian (`Polynomial.isGaussian_of_isUnit_coeIdeal`), the
converse fails without a regularity hypothesis on $c(f)$ (even over local Artinian rings with
square-zero maximal ideal).

This module proves the Loper–Roitman theorem over integral domains and Lucas's generalization to
commutative rings with zero divisors via an elementary analysis of the fiber cone
$\bigoplus_{N \ge 0} c(f)^N / \mathfrak{m}\,c(f)^N$ over a local ring $(R, \mathfrak{m})$.
All results are proved under standard Lean axioms.

## Main results

- `Polynomial.isGaussian_of_isPrincipal_contentIdeal`,
  `Polynomial.isGaussian_of_forall_isMaximal_isPrincipal`:
  principal and locally principal content ideals imply Gaussianity.
- `Polynomial.IsGaussian.isPrincipal_contentIdeal_of_mem_nonZeroDivisors`,
  `Polynomial.isGaussian_iff_isPrincipal_contentIdeal_of_mem_nonZeroDivisors`:
  local Lucas theorem over local commutative rings.
- `Polynomial.IsGaussian.isPrincipal_map_atPrime_of_mem_nonZeroDivisors`,
  `Polynomial.IsGaussian.isUnit_coeIdeal_of_mem_nonZeroDivisors`,
  `Polynomial.isGaussian_iff_isUnit_coeIdeal_of_mem_nonZeroDivisors`:
  global Lucas theorem over commutative rings with total ring of fractions.
- `Polynomial.IsGaussian.isPrincipal_contentIdeal_of_isDomain`,
  `Polynomial.isGaussian_iff_isPrincipal_contentIdeal_of_isDomain`,
  `Polynomial.IsGaussian.isUnit_coeIdeal`, `Polynomial.isGaussian_iff_isUnit_coeIdeal`,
  `Polynomial.isGaussian_iff_forall_isMaximal_isPrincipal_of_isDomain_atPrime`:
  Loper–Roitman theorem for integral domains and locally-domain commutative rings.
- `Polynomial.isGaussian_two_add_two_mul_X_int`,
  `Polynomial.not_isGaussian_two_add_X_mul_X_int`,
  `Polynomial.isGaussian_and_not_isPrincipal_trivSqZeroExt_rat`:
  positive, non-Gaussian domain, and zero-divisor sharpness witnesses.

## References

- R. Gilmer, *Multiplicative Ideal Theory*, Queen's University, 1968.
- S. Glaz and W. V. Vasconcelos, *J. Algebra* **202** (1998), 1–9.
- W. Heinzer and C. Huneke, *Gaussian polynomials and content ideals*, Proc. Amer. Math. Soc.
  **125** (1997), 739–745, doi:10.1090/s0002-9939-97-03921-x.
- K. A. Loper and M. Roitman, *The content of a Gaussian polynomial is invertible*, Proc. Amer.
  Math. Soc. **133** (2005), 1267–1271, doi:10.1090/s0002-9939-04-07826-8.
- T. G. Lucas, *Proc. Amer. Math. Soc.* **133** (2005), 1881–1886, Theorem 6.
- T. G. Lucas, *The Gaussian property for rings and polynomials*, Houston J. Math. **34** (2008).
- H. Tsang, Ph.D. thesis, University of Chicago, 1965.
-/

public section

open scoped Polynomial nonZeroDivisors Pointwise

namespace Polynomial

/-! ### Principal and locally principal content ideals imply Gaussianity -/

section PrincipalConverse

private lemma coeff_sum_monomial_fin {m : ℕ} {R : Type*} [Semiring R] (g : Fin m → R) (d : ℕ) :
    (∑ i : Fin m, monomial i.1 (g i)).coeff d = if hd : d < m then g ⟨d, hd⟩ else 0 := by
  simp only [finsetSum_coeff, coeff_monomial]
  split_ifs with hd
  · rw [Finset.sum_eq_single ⟨d, hd⟩]
    · simp
    · intro b _ hb; simp [show b.1 ≠ d from fun h ↦ hb (Fin.ext h)]
    · intro h; exact absurd (Finset.mem_univ _) h
  · exact Finset.sum_eq_zero fun b _ ↦ by simp [show b.1 ≠ d by omega]

private lemma le_of_le_maximalIdeal_smul {R : Type*} [CommRing R] [IsLocalRing R]
    {I J : Ideal R} (hI : I.FG)
    (hle : I ≤ J ⊔ (IsLocalRing.maximalIdeal R • I : Ideal R)) : I ≤ J :=
  Submodule.le_of_le_smul_of_le_jacobson hI
    (Ideal.jacobson_bot (R := R) ▸ IsLocalRing.maximalIdeal_le_jacobson (⊥ : Ideal R)) hle

/-- Over a local commutative ring `R`, every polynomial `f : R[X]` whose content ideal
`f.contentIdeal` is principal is Gaussian (`f = C z * f₁` with `f = 0` or `f₁.contentIdeal = ⊤`). -/
theorem isGaussian_of_isPrincipal_contentIdeal {R : Type*} [CommRing R] [IsLocalRing R]
    {f : R[X]} (hf : f.contentIdeal.IsPrincipal) : f.IsGaussian := by
  classical
  obtain ⟨z, hz⟩ := hf
  by_cases hz0 : z = 0
  · rw [f.contentIdeal_eq_bot_iff.mp (by simpa [hz0] using hz)]; exact isGaussian_zero
  · let n := f.natDegree + 1
    choose b hb using fun i : ℕ ↦ Ideal.mem_span_singleton.mp
      (show f.coeff i ∈ Submodule.span R ({z} : Set R) from hz ▸ f.coeff_mem_contentIdeal i)
    have hex_unit : ∃ i : Fin n, IsUnit (b i.1) := by
      by_contra! hnon
      have hsub : f.contentIdeal ≤ (IsLocalRing.maximalIdeal R • Ideal.span ({z} : Set R)) := by
        refine contentIdeal_le_iff.mpr fun i ↦ ?_
        by_cases hi : i < n
        · rw [hb i, mul_comm]
          exact Submodule.smul_mem_smul
            ((IsLocalRing.mem_maximalIdeal _).mpr (hnon ⟨i, hi⟩)) (Ideal.subset_span rfl)
        · simp [coeff_eq_zero_of_natDegree_lt (by omega : f.natDegree < i)]
      have hbot := le_of_le_maximalIdeal_smul (Submodule.fg_span_singleton z)
        (J := ⊥) (by simpa [Ideal.span, ← hz] using hsub)
      exact hz0 (Ideal.span_singleton_eq_bot.mp (le_bot_iff.mp hbot))
    obtain ⟨i₀, u, hu⟩ := hex_unit
    let f₁ : R[X] := ∑ i : Fin n, monomial i.1 (b i.1)
    have hf_eq : f = C z * f₁ := by
      ext i; rw [coeff_C_mul, coeff_sum_monomial_fin]
      split_ifs with hi
      · simp [hb i]
      · simp [coeff_eq_zero_of_natDegree_lt (by omega : f.natDegree < i)]
    have hf₁_top : f₁.contentIdeal = ⊤ :=
      Ideal.eq_top_of_isUnit_mem _ (f₁.coeff_mem_contentIdeal i₀.1)
        (by simpa only [f₁, coeff_sum_monomial_fin, i₀.2, ↓reduceDIte, ← hu] using u.isUnit)
    rw [hf_eq]
    exact (isGaussian_of_contentIdeal_eq_top hf₁_top).C_mul z

/-- Over any commutative ring `R`, if `f.contentIdeal` becomes principal in `Localization.AtPrime M`
for every maximal ideal `M` of `R`, then `f` is Gaussian. -/
theorem isGaussian_of_forall_isMaximal_isPrincipal {R : Type*} [CommRing R] {f : R[X]}
    (hf : ∀ (M : Ideal R) [M.IsMaximal],
      (f.contentIdeal.map (algebraMap R (Localization.AtPrime M))).IsPrincipal) :
    f.IsGaussian :=
  isGaussian_iff_forall_isMaximal.mpr fun M hM ↦
    have : M.IsPrime := hM.isPrime
    isGaussian_of_isPrincipal_contentIdeal
      (f.contentIdeal_map_eq_map_contentIdeal (algebraMap R (Localization.AtPrime M)) ▸ hf M)

end PrincipalConverse

/-! ### Fiber-cone construction and Gaussian linear-span identity over a local ring -/

section FiberCone

private lemma not_isPrincipal_pow_of_not_isPrincipal {R : Type*} [CommRing R] [IsLocalRing R]
    {I : Ideal R} (hnot : ¬ I.IsPrincipal) {d : R} (hd_mem : d ∈ I) (hd_reg : d ∈ R⁰)
    {N : ℕ} (hN : 1 ≤ N) : ¬ (I ^ N).IsPrincipal := by
  rintro ⟨z, hz⟩
  obtain ⟨r, hr⟩ := Ideal.mem_span_singleton.mp
    (show d ^ N ∈ Submodule.span R ({z} : Set R) from hz ▸ Ideal.pow_mem_pow hd_mem N)
  have hdN_reg : d ^ N ∈ R⁰ := Submonoid.pow_mem R⁰ hd_reg N
  have hz_cancel : ∀ {x : R}, z * x = 0 → x = 0 := fun {x} hzx ↦
    (mem_nonZeroDivisors_iff.mp hdN_reg).2 x (by calc
      x * d ^ N = r * (z * x) := by rw [hr]; ring
      _ = 0 := by rw [hzx, mul_zero])
  have hmul_eq : I * I ^ (N - 1) = Ideal.span ({z} : Set R) := by
    rw [← pow_succ', Nat.sub_add_cancel hN]; exact hz
  have hex : ∃ x₀ ∈ I, ∃ y₀ ∈ I ^ (N - 1),
      x₀ * y₀ ∉ (IsLocalRing.maximalIdeal R • Ideal.span ({z} : Set R) : Ideal R) := by
    by_contra! hall
    have hle : Ideal.span ({z} : Set R) ≤
        (IsLocalRing.maximalIdeal R • Ideal.span ({z} : Set R) : Ideal R) := by
      conv_lhs => rw [← hmul_eq]
      exact Submodule.mul_le.mpr hall
    have hbot := le_of_le_maximalIdeal_smul (Submodule.fg_span_singleton z)
      (J := ⊥) (by simpa using hle)
    exact one_ne_zero (hz_cancel (by simp [Ideal.span_singleton_eq_bot.mp (le_bot_iff.mp hbot)]))
  obtain ⟨x₀, hx₀, y₀, hy₀, hnot_max⟩ := hex
  obtain ⟨u₀, hu₀⟩ := Ideal.mem_span_singleton.mp (hmul_eq ▸ Submodule.mul_mem_mul hx₀ hy₀)
  have hu₀_unit : IsUnit u₀ := by
    by_contra hnu
    exact hnot_max (hu₀ ▸ mul_comm z u₀ ▸ Submodule.smul_mem_smul
      ((IsLocalRing.mem_maximalIdeal u₀).mpr hnu) (Ideal.subset_span rfl))
  obtain ⟨u, rfl⟩ := hu₀_unit
  refine hnot ⟨x₀, le_antisymm (fun x hx ↦ ?_)
    (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hx₀))⟩
  obtain ⟨v, hv⟩ := Ideal.mem_span_singleton.mp (hmul_eq ▸ Submodule.mul_mem_mul hx hy₀)
  have hux : (u : R) * x = x₀ * v := sub_eq_zero.mp <| hz_cancel <| by
    calc
      z * ((u : R) * x - x₀ * v) = x * (z * u) - x₀ * (z * v) := by ring
      _ = x * (x₀ * y₀) - x₀ * (x * y₀) := by rw [← hu₀, ← hv]
      _ = 0 := by ring
  exact Ideal.mem_span_singleton.mpr ⟨v * ↑u⁻¹, by
    calc x = ↑u⁻¹ * ((u : R) * x) := by simp
      _ = x₀ * (v * ↑u⁻¹) := by rw [hux]; ring⟩

private lemma contentIdeal_eq_span_coeff_fin {R : Type*} [CommSemiring R] (f : R[X]) :
    f.contentIdeal = Ideal.span (Set.range fun i : Fin (f.natDegree + 1) ↦ f.coeff i.1) := by
  refine le_antisymm (contentIdeal_le_iff.mpr fun n ↦ ?_)
    (Ideal.span_le.mpr fun _ ⟨i, h⟩ ↦ h ▸ f.coeff_mem_contentIdeal i.1)
  by_cases hn : n < f.natDegree + 1
  · exact Ideal.subset_span ⟨⟨n, hn⟩, rfl⟩
  · simp [coeff_eq_zero_of_natDegree_lt (by omega : f.natDegree < n)]

private lemma eval_mem_contentIdeal_pow_of_isHomogeneous {R : Type*} [CommRing R] (f : R[X])
    {N : ℕ} {Q : MvPolynomial (Fin (f.natDegree + 1)) R} (hQ : Q.IsHomogeneous N) :
    MvPolynomial.eval (fun i : Fin (f.natDegree + 1) ↦ f.coeff i.1) Q ∈ f.contentIdeal ^ N := by
  rw [contentIdeal_eq_span_coeff_fin, Ideal.mem_span_pow_iff_exists_isHomogeneous]
  exact ⟨Q, hQ, rfl⟩

private lemma eval_mem_maximalIdeal_mul_pow_of_map_eq_zero {R k : Type*} [CommRing R]
    [IsLocalRing R] [Field k] (res : R →+* k) (hker : RingHom.ker res = IsLocalRing.maximalIdeal R)
    (f : R[X]) {N : ℕ} {Q : MvPolynomial (Fin (f.natDegree + 1)) R}
    (hQ : Q.IsHomogeneous N) (hmap : MvPolynomial.map res Q = 0) :
    MvPolynomial.eval (fun i : Fin (f.natDegree + 1) ↦ f.coeff i.1) Q ∈
      IsLocalRing.maximalIdeal R * f.contentIdeal ^ N := by
  rw [MvPolynomial.as_sum Q, map_sum]
  refine sum_mem fun d hd ↦ ?_
  have hdeg : Finsupp.degree d = N := by
    rw [Finsupp.degree_eq_weight_one]; exact hQ (MvPolynomial.mem_support_iff.mp hd)
  have hmax : Q.coeff d ∈ IsLocalRing.maximalIdeal R := by
    rw [← hker, RingHom.mem_ker]
    simpa [MvPolynomial.coeff_map] using congr_arg (fun P ↦ P.coeff d) hmap
  have heval_eq : MvPolynomial.eval (fun i : Fin (f.natDegree + 1) ↦ f.coeff i.1)
      (MvPolynomial.monomial d (Q.coeff d)) =
      Q.coeff d * MvPolynomial.eval (fun i : Fin (f.natDegree + 1) ↦ f.coeff i.1)
        (MvPolynomial.monomial d (1 : R)) := by simp [MvPolynomial.eval_monomial]
  rw [heval_eq]
  exact Submodule.mul_mem_mul hmax
    (eval_mem_contentIdeal_pow_of_isHomogeneous f (MvPolynomial.isHomogeneous_monomial 1 hdeg))

private lemma eval_mem_maximalIdeal_mul_pow_of_map_eq {R k : Type*} [CommRing R]
    [IsLocalRing R] [Field k] (res : R →+* k) (hker : RingHom.ker res = IsLocalRing.maximalIdeal R)
    (f : R[X]) {N : ℕ} {Q Q' : MvPolynomial (Fin (f.natDegree + 1)) R}
    (hQ : Q.IsHomogeneous N) (hQ' : Q'.IsHomogeneous N)
    (hmap : MvPolynomial.map res Q = MvPolynomial.map res Q')
    (hmem : MvPolynomial.eval (fun i : Fin (f.natDegree + 1) ↦ f.coeff i.1) Q' ∈
      IsLocalRing.maximalIdeal R * f.contentIdeal ^ N) :
    MvPolynomial.eval (fun i : Fin (f.natDegree + 1) ↦ f.coeff i.1) Q ∈
      IsLocalRing.maximalIdeal R * f.contentIdeal ^ N := by
  have hdiff := eval_mem_maximalIdeal_mul_pow_of_map_eq_zero res hker f
    ((MvPolynomial.homogeneousSubmodule _ R N).sub_mem hQ hQ')
    (by rw [map_sub, hmap, sub_self])
  simpa using add_mem hdiff hmem

private lemma exists_isHomogeneous_map_eq {R k : Type*} [CommRing R] [Field k]
    {res : R →+* k} (hsurj : Function.Surjective res)
    {m N : ℕ} (P : MvPolynomial (Fin m) k) (hP : P.IsHomogeneous N) :
    ∃ Q : MvPolynomial (Fin m) R, Q.IsHomogeneous N ∧ MvPolynomial.map res Q = P := by
  classical
  let lift : k → R := fun c ↦ if c = 0 then 0 else Function.surjInv hsurj c
  have hlift : ∀ c, res (lift c) = c := fun c ↦ by
    dsimp only [lift]; split_ifs with hc <;> [simp [hc]; exact Function.surjInv_eq hsurj c]
  refine ⟨∑ d ∈ P.support, MvPolynomial.monomial d (lift (P.coeff d)), ?_, ?_⟩
  · rw [← MvPolynomial.mem_homogeneousSubmodule]
    refine sum_mem fun d hd ↦ (MvPolynomial.mem_homogeneousSubmodule N _).mpr ?_
    have hdeg : Finsupp.degree d = N := by
      rw [Finsupp.degree_eq_weight_one]; exact hP (MvPolynomial.mem_support_iff.mp hd)
    exact MvPolynomial.isHomogeneous_monomial _ hdeg
  · conv_rhs => rw [MvPolynomial.as_sum P]
    simp only [map_sum, MvPolynomial.map_monomial, hlift]

attribute [local instance] MvPolynomial.gradedAlgebra in
private noncomputable def fiberConeIdeal {R k : Type*} [CommRing R] [IsLocalRing R] [Field k]
    (res : R →+* k) (hsurj : Function.Surjective res)
    (hker : RingHom.ker res = IsLocalRing.maximalIdeal R) (f : R[X]) :
    Ideal (MvPolynomial (Fin (f.natDegree + 1)) k) where
  carrier := { P | ∀ (N : ℕ) (Q : MvPolynomial (Fin (f.natDegree + 1)) R),
    Q.IsHomogeneous N → MvPolynomial.map res Q = MvPolynomial.homogeneousComponent N P →
    MvPolynomial.eval (fun i : Fin (f.natDegree + 1) ↦ f.coeff i.1) Q ∈
      IsLocalRing.maximalIdeal R * f.contentIdeal ^ N }
  zero_mem' N Q hQ hmap :=
    eval_mem_maximalIdeal_mul_pow_of_map_eq_zero res hker f hQ (by simpa using hmap)
  add_mem' {P₁ P₂} hP₁ hP₂ N Q hQ hmap := by
    obtain ⟨Q₁, hQ₁_hom, hQ₁_map⟩ := exists_isHomogeneous_map_eq hsurj
      (MvPolynomial.homogeneousComponent N P₁) (MvPolynomial.homogeneousComponent_isHomogeneous N _)
    obtain ⟨Q₂, hQ₂_hom, hQ₂_map⟩ := exists_isHomogeneous_map_eq hsurj
      (MvPolynomial.homogeneousComponent N P₂) (MvPolynomial.homogeneousComponent_isHomogeneous N _)
    refine eval_mem_maximalIdeal_mul_pow_of_map_eq res hker f hQ
      ((MvPolynomial.homogeneousSubmodule _ R N).add_mem hQ₁_hom hQ₂_hom)
      (by rw [map_add, hmap, hQ₁_map, hQ₂_map, map_add]) ?_
    rw [map_add]
    exact add_mem (hP₁ N Q₁ hQ₁_hom hQ₁_map) (hP₂ N Q₂ hQ₂_hom hQ₂_map)
  smul_mem' M P hP := by
    let 𝒜 := MvPolynomial.homogeneousSubmodule (Fin (f.natDegree + 1)) k
    induction M using MvPolynomial.induction_on' with
    | monomial d c =>
      intro N Q hQ hmap
      have hcomp : MvPolynomial.homogeneousComponent N (MvPolynomial.monomial d c * P) =
          if Finsupp.degree d ≤ N then MvPolynomial.monomial d c *
            MvPolynomial.homogeneousComponent (N - Finsupp.degree d) P else 0 := by
        rw [← MvPolynomial.decomposition.decompose'_apply,
          ← MvPolynomial.decomposition.decompose'_apply]
        exact DirectSum.coe_decompose_mul_of_left_mem 𝒜 N
          ((MvPolynomial.mem_homogeneousSubmodule _ _).mpr
            (MvPolynomial.isHomogeneous_monomial c rfl)) (b := P)
      rw [smul_eq_mul, hcomp] at hmap
      by_cases hle : Finsupp.degree d ≤ N
      · simp only [hle, ↓reduceIte] at hmap
        obtain ⟨r, hr⟩ := hsurj c
        obtain ⟨Q₀, hQ₀_hom, hQ₀_map⟩ := exists_isHomogeneous_map_eq hsurj
          (MvPolynomial.homogeneousComponent (N - Finsupp.degree d) P)
          (MvPolynomial.homogeneousComponent_isHomogeneous _ P)
        have hmon_hom : (MvPolynomial.monomial d r).IsHomogeneous (Finsupp.degree d) :=
          MvPolynomial.isHomogeneous_monomial r rfl
        let Q₁ := MvPolynomial.monomial d r * Q₀
        have hQ₁_hom : Q₁.IsHomogeneous N := by
          simpa [Q₁, Nat.add_sub_of_le hle] using hmon_hom.mul hQ₀_hom
        refine eval_mem_maximalIdeal_mul_pow_of_map_eq res hker f hQ hQ₁_hom
          (by simp [Q₁, hmap, MvPolynomial.map_monomial, hr, hQ₀_map]) ?_
        dsimp only [Q₁]; rw [map_mul]
        have hprod := Submodule.mul_mem_mul
          (eval_mem_contentIdeal_pow_of_isHomogeneous f hmon_hom)
          (hP (N - Finsupp.degree d) Q₀ hQ₀_hom hQ₀_map)
        rwa [← mul_assoc, mul_comm (f.contentIdeal ^ Finsupp.degree d), mul_assoc, ← pow_add,
          Nat.add_sub_of_le hle] at hprod
      · simp only [hle, ↓reduceIte] at hmap
        exact eval_mem_maximalIdeal_mul_pow_of_map_eq_zero res hker f hQ hmap
    | add M₁ M₂ hM₁ hM₂ =>
      intro N Q hQ hmap
      obtain ⟨Q₁, hQ₁_hom, hQ₁_map⟩ := exists_isHomogeneous_map_eq hsurj
        (MvPolynomial.homogeneousComponent N (M₁ * P))
        (MvPolynomial.homogeneousComponent_isHomogeneous N _)
      obtain ⟨Q₂, hQ₂_hom, hQ₂_map⟩ := exists_isHomogeneous_map_eq hsurj
        (MvPolynomial.homogeneousComponent N (M₂ * P))
        (MvPolynomial.homogeneousComponent_isHomogeneous N _)
      rw [smul_eq_mul, add_mul, map_add] at hmap
      refine eval_mem_maximalIdeal_mul_pow_of_map_eq res hker f hQ
        ((MvPolynomial.homogeneousSubmodule _ R N).add_mem hQ₁_hom hQ₂_hom)
        (by rw [map_add, hmap, hQ₁_map, hQ₂_map]) ?_
      rw [map_add]
      exact add_mem (hM₁ N Q₁ hQ₁_hom hQ₁_map) (hM₂ N Q₂ hQ₂_hom hQ₂_map)

private lemma mem_fiberConeIdeal_def {R k : Type*} [CommRing R] [IsLocalRing R] [Field k]
    (res : R →+* k) (hsurj : Function.Surjective res)
    (hker : RingHom.ker res = IsLocalRing.maximalIdeal R) (f : R[X])
    {P : MvPolynomial (Fin (f.natDegree + 1)) k} :
    P ∈ fiberConeIdeal res hsurj hker f ↔
      ∀ (N : ℕ) (Q : MvPolynomial (Fin (f.natDegree + 1)) R),
        Q.IsHomogeneous N → MvPolynomial.map res Q = MvPolynomial.homogeneousComponent N P →
        MvPolynomial.eval (fun i : Fin (f.natDegree + 1) ↦ f.coeff i.1) Q ∈
          IsLocalRing.maximalIdeal R * f.contentIdeal ^ N := Iff.rfl

attribute [local instance] MvPolynomial.gradedAlgebra in
private lemma isHomogeneous_fiberConeIdeal {R k : Type*} [CommRing R] [IsLocalRing R] [Field k]
    (res : R →+* k) (hsurj : Function.Surjective res)
    (hker : RingHom.ker res = IsLocalRing.maximalIdeal R) (f : R[X]) :
    (fiberConeIdeal res hsurj hker f).IsHomogeneous
      (MvPolynomial.homogeneousSubmodule (Fin (f.natDegree + 1)) k) := by
  intro n P hP; rw [mem_fiberConeIdeal_def] at hP ⊢; intro N Q hQ hmap
  change MvPolynomial.map res Q =
    MvPolynomial.homogeneousComponent N (MvPolynomial.decomposition.decompose' P n) at hmap
  rw [MvPolynomial.decomposition.decompose'_apply,
    MvPolynomial.homogeneousComponent_of_mem ((MvPolynomial.mem_homogeneousSubmodule n _).mpr
      (MvPolynomial.homogeneousComponent_isHomogeneous n P))] at hmap
  by_cases hNn : N = n
  · subst hNn; exact hP N Q hQ (by simpa using hmap)
  · exact eval_mem_maximalIdeal_mul_pow_of_map_eq_zero res hker f hQ (by simpa [hNn] using hmap)

private lemma mem_fiberConeIdeal_iff_of_isHomogeneous {R k : Type*} [CommRing R] [IsLocalRing R]
    [Field k] (res : R →+* k) (hsurj : Function.Surjective res)
    (hker : RingHom.ker res = IsLocalRing.maximalIdeal R) (f : R[X])
    {N : ℕ} {P : MvPolynomial (Fin (f.natDegree + 1)) k} (hP : P.IsHomogeneous N) :
    P ∈ fiberConeIdeal res hsurj hker f ↔
      ∀ Q : MvPolynomial (Fin (f.natDegree + 1)) R, Q.IsHomogeneous N →
        MvPolynomial.map res Q = P →
        MvPolynomial.eval (fun i : Fin (f.natDegree + 1) ↦ f.coeff i.1) Q ∈
          IsLocalRing.maximalIdeal R * f.contentIdeal ^ N := by
  have hP' := (MvPolynomial.mem_homogeneousSubmodule N P).mpr hP
  rw [mem_fiberConeIdeal_def]
  refine ⟨fun h Q hQ hmap ↦ h N Q hQ ?_, fun h M Q hQ hmap ↦ ?_⟩
  · rw [MvPolynomial.homogeneousComponent_eq_self hP]; exact hmap
  · rw [MvPolynomial.homogeneousComponent_of_mem hP'] at hmap
    by_cases hMN : M = N
    · subst hMN; exact h Q hQ (by simpa using hmap)
    · exact eval_mem_maximalIdeal_mul_pow_of_map_eq_zero res hker f hQ (by simpa [hMN] using hmap)

private lemma finiteDimensional_homogeneousSubmodule_map {m N : ℕ} {k Q : Type*} [Field k]
    [CommRing Q] [Algebra k Q] (φ : MvPolynomial (Fin m) k →ₐ[k] Q) :
    FiniteDimensional k
      (Submodule.map φ.toLinearMap (MvPolynomial.homogeneousSubmodule (Fin m) k N)) :=
  Module.Finite.iff_fg.mpr ((MvPolynomial.homogeneousSubmodule_fg (Fin m) k N).map φ.toLinearMap)

private lemma span_homogeneousSubmodule_one_map {m : ℕ} {k Q : Type*} [CommRing k] [CommRing Q]
    [Algebra k Q] (φ : MvPolynomial (Fin m) k →ₐ[k] Q) :
    Submodule.map φ.toLinearMap (MvPolynomial.homogeneousSubmodule (Fin m) k 1) =
      Submodule.span k (Set.range fun i : Fin m ↦ φ (MvPolynomial.X i)) := by
  rw [MvPolynomial.homogeneousSubmodule_one_eq_span_X, Submodule.map_span, ← Set.range_comp]
  congr 2

private lemma exists_le_span_singleton_of_finrank_le_one {k V : Type*} [Field k] [AddCommGroup V]
    [Module k V] {S : Submodule k V} [FiniteDimensional k S] (hfin : Module.finrank k S ≤ 1) :
    ∃ u ∈ S, S ≤ Submodule.span k {u} := by
  by_cases h0 : S = ⊥
  · subst h0; exact ⟨0, Submodule.zero_mem ⊥, bot_le⟩
  · obtain ⟨u, huS, hu0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h0
    let U : Submodule k S := Submodule.span k {⟨u, huS⟩}
    have hU_fin : Module.finrank k U = 1 := finrank_span_singleton (Subtype.coe_ne_coe.mp hu0)
    have hle := Submodule.finrank_le U
    have hU_top : U = ⊤ := Submodule.eq_top_of_finrank_eq (by omega)
    refine ⟨u, huS, fun x hx ↦ ?_⟩
    obtain ⟨c, hc⟩ :=
      Submodule.mem_span_singleton.mp (hU_top.symm ▸ Submodule.mem_top : ⟨x, hx⟩ ∈ U)
    exact Submodule.mem_span_singleton.mpr ⟨c, congr_arg Subtype.val hc⟩

private lemma two_le_finrank_fiberCone_pow {R k : Type*} [CommRing R] [IsLocalRing R] [Field k]
    (res : R →+* k) (hsurj : Function.Surjective res)
    (hker : RingHom.ker res = IsLocalRing.maximalIdeal R)
    {f : R[X]} (hnot : ¬ f.contentIdeal.IsPrincipal) {d : R} (hd_mem : d ∈ f.contentIdeal)
    (hd_reg : d ∈ R⁰) {N : ℕ} (hN : 1 ≤ N) :
    2 ≤ Module.finrank k
      (Submodule.map (Ideal.Quotient.mkₐ k (fiberConeIdeal res hsurj hker f)).toLinearMap
        (MvPolynomial.homogeneousSubmodule (Fin (f.natDegree + 1)) k N)) := by
  let m := f.natDegree + 1
  let mk := Ideal.Quotient.mkₐ k (fiberConeIdeal res hsurj hker f)
  let G_N := Submodule.map mk.toLinearMap (MvPolynomial.homogeneousSubmodule (Fin m) k N)
  have : FiniteDimensional k G_N := finiteDimensional_homogeneousSubmodule_map mk
  by_contra! hlt
  obtain ⟨u₀, hu₀_mem, hu₀_span⟩ :=
    exists_le_span_singleton_of_finrank_le_one (Nat.lt_succ_iff.mp hlt)
  obtain ⟨U_k, hUk_mem, rfl⟩ := Submodule.mem_map.mp hu₀_mem
  obtain ⟨U_R, hUR_hom, hUR_map⟩ :=
    exists_isHomogeneous_map_eq hsurj U_k ((MvPolynomial.mem_homogeneousSubmodule N _).mp hUk_mem)
  let a : Fin m → R := fun i ↦ f.coeff i.1
  let z : R := MvPolynomial.eval a U_R
  have hpow_le : f.contentIdeal ^ N ≤
      Ideal.span ({z} : Set R) ⊔ (IsLocalRing.maximalIdeal R • f.contentIdeal ^ N : Ideal R) := by
    intro x hx
    obtain ⟨Q, hQ_hom, rfl⟩ := (Ideal.mem_span_pow_iff_exists_isHomogeneous a x).mp
      (contentIdeal_eq_span_coeff_fin f ▸ hx)
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp <| hu₀_span <|
      Submodule.mem_map.mpr ⟨MvPolynomial.map res Q,
        (MvPolynomial.mem_homogeneousSubmodule N _).mpr (hQ_hom.map res), rfl⟩
    change c • mk U_k = mk (MvPolynomial.map res Q) at hc
    obtain ⟨r, hr⟩ := hsurj c
    have hdiff_hom : (Q - MvPolynomial.C r * U_R).IsHomogeneous N :=
      (MvPolynomial.homogeneousSubmodule (Fin m) R N).sub_mem hQ_hom (hUR_hom.C_mul r)
    have hdiff_k : MvPolynomial.map res (Q - MvPolynomial.C r * U_R) ∈
        fiberConeIdeal res hsurj hker f := Ideal.Quotient.eq_zero_iff_mem.mp <| by
      change mk (MvPolynomial.map res (Q - MvPolynomial.C r * U_R)) = 0
      rw [map_sub, map_mul, MvPolynomial.map_C, hr, hUR_map, map_sub, map_mul,
        ← MvPolynomial.algebraMap_eq, AlgHom.commutes, ← Algebra.smul_def, hc, sub_self]
    have heval_diff :=
      (mem_fiberConeIdeal_iff_of_isHomogeneous res hsurj hker f (hdiff_hom.map res)).mp hdiff_k
        (Q - MvPolynomial.C r * U_R) hdiff_hom rfl
    rw [show MvPolynomial.eval a Q = r * z + MvPolynomial.eval a (Q - MvPolynomial.C r * U_R) by
      simp [z, map_sub, map_mul]]
    exact add_mem (Submodule.mem_sup_left (Ideal.mem_span_singleton.mpr ⟨r, mul_comm r z⟩))
      (Submodule.mem_sup_right (by simpa [smul_eq_mul] using heval_diff))
  have hle_span := le_of_le_maximalIdeal_smul (Submodule.FG.pow f.contentIdeal_FG N) hpow_le
  exact not_isPrincipal_pow_of_not_isPrincipal hnot hd_mem hd_reg hN ⟨z, le_antisymm hle_span
    (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr
      (eval_mem_contentIdeal_pow_of_isHomogeneous f hUR_hom)))⟩

private lemma fiberCone_gaussian_span_eq {R k : Type*} [CommRing R] [IsLocalRing R] [Field k]
    (res : R →+* k) (hsurj : Function.Surjective res)
    (hker_res : RingHom.ker res = IsLocalRing.maximalIdeal R) {f : R[X]} (hf : f.IsGaussian)
    {Q : Type*} [CommRing Q] [Algebra k Q]
    (φ : MvPolynomial (Fin (f.natDegree + 1)) k →ₐ[k] Q)
    (hker : ∀ P ∈ fiberConeIdeal res hsurj hker_res f, φ P = 0)
    (N : ℕ) (H_Q : Q[X])
    (hH_Q : ∀ j : ℕ, H_Q.coeff j ∈
      (Submodule.map φ.toLinearMap
        (MvPolynomial.homogeneousSubmodule (Fin (f.natDegree + 1)) k 1)) ^ N) :
    coeffSpan k (fiberConeHomPoly φ * H_Q) =
      Submodule.map φ.toLinearMap
        (MvPolynomial.homogeneousSubmodule (Fin (f.natDegree + 1)) k 1) *
        coeffSpan k H_Q := by
  classical
  let m := f.natDegree + 1
  have hVN_eq : (Submodule.map φ.toLinearMap (MvPolynomial.homogeneousSubmodule (Fin m) k 1)) ^ N =
      Submodule.map φ.toLinearMap (MvPolynomial.homogeneousSubmodule (Fin m) k N) := by
    rw [← Submodule.map_pow, MvPolynomial.homogeneousSubmodule_one_pow]
  let F_Q : Q[X] := fiberConeHomPoly φ
  have hFQ_coeff : ∀ u : ℕ, F_Q.coeff u = if hu : u < m then φ (MvPolynomial.X ⟨u, hu⟩) else 0 :=
    coeff_fiberConeHomPoly φ
  rw [span_homogeneousSubmodule_one_map]
  -- Step 1: Inclusion `c_k(F_Q * H_Q) ≤ V_φ * c_k(H_Q)` follows termwise from `coeff_mul`.
  refine le_antisymm ?_ ?_
  · rw [coeffSpan_le_iff]
    intro d
    rw [coeff_mul]
    refine sum_mem fun uv _ ↦ Submodule.mul_mem_mul ?_ (mem_coeffSpan_of_coeff k H_Q uv.2)
    rw [hFQ_coeff]; split_ifs with hu
    · exact Submodule.subset_span ⟨⟨uv.1, hu⟩, rfl⟩
    · exact Submodule.zero_mem _
  -- Step 2: Reverse inclusion via lifting coefficients of `H_Q` to `g : R[X]` and `f.IsGaussian`.
  · rw [coeffSpan_eq_span_range k H_Q, Submodule.span_mul_span, Submodule.span_le]
    rintro _ ⟨_, ⟨i, rfl⟩, _, ⟨j₀, rfl⟩, rfl⟩
    rw [SetLike.mem_coe]
    by_cases hj₀ : j₀ ≤ H_Q.natDegree
    · choose P_k hPk_hom hPk_φ using fun j : ℕ ↦ show ∃ P_j : MvPolynomial (Fin m) k,
          P_j.IsHomogeneous N ∧ φ P_j = H_Q.coeff j from
        let ⟨P_j, hPj, hφ⟩ := Submodule.mem_map.mp (hVN_eq ▸ hH_Q j)
        ⟨P_j, (MvPolynomial.mem_homogeneousSubmodule N P_j).mp hPj, hφ⟩
      choose Q_R hQR_hom hQR_map using
        fun j ↦ exists_isHomogeneous_map_eq hsurj (P_k j) (hPk_hom j)
      let a : Fin m → R := fun l ↦ f.coeff l.1
      let b : ℕ → R := fun j ↦ MvPolynomial.eval a (Q_R j)
      let g : R[X] := ∑ j : Fin (H_Q.natDegree + 1), monomial j.1 (b j.1)
      have hg_coeff : ∀ j : ℕ, g.coeff j = if j ≤ H_Q.natDegree then b j else 0 := fun j ↦ by
        rw [coeff_sum_monomial_fin fun l : Fin (H_Q.natDegree + 1) ↦ b l.1]
        by_cases hj : j ≤ H_Q.natDegree <;> simp [hj]
      have hprod_mem : a i * b j₀ ∈ (f * g).contentIdeal := by
        rw [hf.contentIdeal_mul]
        refine Submodule.mul_mem_mul (f.coeff_mem_contentIdeal i.1) ?_
        have : g.coeff j₀ = b j₀ := by simp [hg_coeff, hj₀]
        exact this ▸ g.coeff_mem_contentIdeal j₀
      let D := m + H_Q.natDegree + 1
      have hfg_span : (f * g).contentIdeal ≤
          Submodule.span R (Set.range fun d : Fin D ↦ (f * g).coeff d.1) := by
        refine contentIdeal_le_iff.mpr fun d ↦ ?_
        by_cases hd : d < D
        · exact Submodule.subset_span ⟨⟨d, hd⟩, rfl⟩
        · suffices (f * g).coeff d = 0 by simp [this]
          rw [coeff_mul]; refine Finset.sum_eq_zero fun uv huv ↦ ?_
          rw [Finset.HasAntidiagonal.mem_antidiagonal] at huv
          by_cases hu : uv.1 < m
          · simp [hg_coeff, show ¬ uv.2 ≤ H_Q.natDegree by omega]
          · simp [coeff_eq_zero_of_natDegree_lt (by omega : f.natDegree < uv.1)]
      obtain ⟨c_lin, hc_sum⟩ :=
        (Submodule.mem_span_range_iff_exists_fun R).mp (hfg_span hprod_mem)
      -- Step 3: Encode `a i * b j₀ = ∑ c_lin d * (f * g).coeff d` as a homogeneous relation in `J`.
      let Q_poly : ℕ → MvPolynomial (Fin m) R := fun d ↦
        ∑ uv ∈ Finset.HasAntidiagonal.antidiagonal d,
          (if hu : uv.1 < m then MvPolynomial.X ⟨uv.1, hu⟩ else 0) *
            (if uv.2 ≤ H_Q.natDegree then Q_R uv.2 else 0)
      have hQ_poly_hom : ∀ d : ℕ, (Q_poly d).IsHomogeneous (N + 1) := fun d ↦ by
        rw [← MvPolynomial.mem_homogeneousSubmodule]; refine sum_mem fun uv _ ↦ ?_
        split_ifs with hu hv
        · refine (MvPolynomial.mem_homogeneousSubmodule _ _).mpr ?_
          simpa [Nat.add_comm] using (MvPolynomial.isHomogeneous_X R ⟨uv.1, hu⟩).mul (hQR_hom uv.2)
        all_goals simp
      have hQ_poly_eval : ∀ d : ℕ, MvPolynomial.eval a (Q_poly d) = (f * g).coeff d := fun d ↦ by
        rw [coeff_mul]; simp only [Q_poly, map_sum, map_mul]
        refine Finset.sum_congr rfl fun uv _ ↦ ?_; rw [hg_coeff]
        by_cases hu : uv.1 < m <;> by_cases hv : uv.2 ≤ H_Q.natDegree
        · simp [hu, hv, a, b]
        · simp [hu, hv]
        · simp [hu, coeff_eq_zero_of_natDegree_lt (by omega : f.natDegree < uv.1)]
        · simp [hu, hv, coeff_eq_zero_of_natDegree_lt (by omega : f.natDegree < uv.1)]
      have hQ_poly_φ : ∀ d : ℕ,
          φ (MvPolynomial.map res (Q_poly d)) = (F_Q * H_Q).coeff d := fun d ↦ by
        rw [coeff_mul]; simp only [Q_poly, map_sum, map_mul]
        refine Finset.sum_congr rfl fun uv _ ↦ ?_; rw [hFQ_coeff]
        split_ifs with hu hv
        · simp [hQR_map, hPk_φ]
        · simp [coeff_eq_zero_of_natDegree_lt (by omega : H_Q.natDegree < uv.2)]
        all_goals simp
      let Δ_R : MvPolynomial (Fin m) R :=
        MvPolynomial.X i * Q_R j₀ - ∑ d : Fin D, MvPolynomial.C (c_lin d) * Q_poly d.1
      have hΔ_hom : Δ_R.IsHomogeneous (N + 1) :=
        (MvPolynomial.homogeneousSubmodule (Fin m) R (N + 1)).sub_mem
          (by simpa [Nat.add_comm] using (MvPolynomial.isHomogeneous_X R i).mul (hQR_hom j₀))
          (sum_mem fun d _ ↦ (MvPolynomial.mem_homogeneousSubmodule _ _).mpr
            ((hQ_poly_hom d.1).C_mul (c_lin d)))
      have hΔ_eval : MvPolynomial.eval a Δ_R = 0 := by
        simp only [Δ_R, map_sub, map_mul, MvPolynomial.eval_X, MvPolynomial.eval_C, map_sum,
          hQ_poly_eval]
        rw [show ∑ d : Fin D, c_lin d * (f * g).coeff d.1 = a i * b j₀ by
          simpa [smul_eq_mul] using hc_sum, sub_self]
      have hΔ_mem : MvPolynomial.map res Δ_R ∈ fiberConeIdeal res hsurj hker_res f :=
        (mem_fiberConeIdeal_iff_of_isHomogeneous res hsurj hker_res f (hΔ_hom.map res)).mpr
          fun Q hQ hmap ↦ eval_mem_maximalIdeal_mul_pow_of_map_eq res hker_res f hQ hΔ_hom hmap
            (by change MvPolynomial.eval a Δ_R ∈ _; rw [hΔ_eval]; exact zero_mem _)
      have hφ_expand : φ (MvPolynomial.map res Δ_R) =
          φ (MvPolynomial.X i) * H_Q.coeff j₀ -
            ∑ d : Fin D, res (c_lin d) • (F_Q * H_Q).coeff d.1 := by
        simp only [Δ_R, map_sub, map_mul, MvPolynomial.map_X, MvPolynomial.map_C,
          hQR_map, hPk_φ, map_sum, hQ_poly_φ]
        congr 1; refine Finset.sum_congr rfl fun d _ ↦ ?_
        rw [Algebra.smul_def, ← MvPolynomial.algebraMap_eq, AlgHom.commutes]
      have heq_prod := sub_eq_zero.mp (hφ_expand ▸ hker _ hΔ_mem)
      dsimp only; rw [heq_prod]
      exact sum_mem fun d _ ↦ Submodule.smul_mem _ _ (mem_coeffSpan_of_coeff k (F_Q * H_Q) d.1)
    · dsimp only; simp [coeff_eq_zero_of_natDegree_lt (by omega : H_Q.natDegree < j₀)]

end FiberCone

/-! ### Local and global Lucas theorems and Loper–Roitman corollaries -/

section LucasAndLoperRoitman

/-- **Local Lucas theorem**: over a local commutative ring `R`, if `f : R[X]` is Gaussian and
`f.contentIdeal` contains a regular element `d ∈ R⁰`, then `f.contentIdeal` is principal. -/
theorem IsGaussian.isPrincipal_contentIdeal_of_mem_nonZeroDivisors {R : Type*} [CommRing R]
    [IsLocalRing R] {f : R[X]} (hf : f.IsGaussian) {d : R} (hd_mem : d ∈ f.contentIdeal)
    (hd_reg : d ∈ nonZeroDivisors R) : f.contentIdeal.IsPrincipal := by
  by_contra hnot
  obtain ⟨N, hN, hfin⟩ := exists_finrank_homogeneousSubmodule_quotient_le_one
    (isHomogeneous_fiberConeIdeal (IsLocalRing.residue R)
      (IsLocalRing.residue_surjective (R := R)) (IsLocalRing.ker_residue (R := R)) f)
    (fun φ hker N H_Q hH_Q ↦ fiberCone_gaussian_span_eq (IsLocalRing.residue R)
      (IsLocalRing.residue_surjective (R := R)) (IsLocalRing.ker_residue (R := R))
      hf φ hker N H_Q hH_Q)
  have htwo := two_le_finrank_fiberCone_pow (IsLocalRing.residue R)
    (IsLocalRing.residue_surjective (R := R)) (IsLocalRing.ker_residue (R := R))
    hnot hd_mem hd_reg hN
  omega

/-- Over a local commutative ring `R`, a polynomial `f : R[X]` whose content ideal contains a
regular element `d ∈ R⁰` is Gaussian if and only if `f.contentIdeal` is principal. -/
theorem isGaussian_iff_isPrincipal_contentIdeal_of_mem_nonZeroDivisors {R : Type*} [CommRing R]
    [IsLocalRing R] {f : R[X]} {d : R} (hd_mem : d ∈ f.contentIdeal)
    (hd_reg : d ∈ nonZeroDivisors R) : f.IsGaussian ↔ f.contentIdeal.IsPrincipal :=
  ⟨fun hf ↦ hf.isPrincipal_contentIdeal_of_mem_nonZeroDivisors hd_mem hd_reg,
    isGaussian_of_isPrincipal_contentIdeal⟩

/-- **Global Lucas theorem (local principality)**: over any commutative ring `R`, if `f : R[X]` is
Gaussian and `f.contentIdeal` contains a regular element `d ∈ R⁰`, then `f.contentIdeal` becomes
principal in `Localization.AtPrime M` for every prime ideal `M` of `R`. -/
theorem IsGaussian.isPrincipal_map_atPrime_of_mem_nonZeroDivisors {R : Type*} [CommRing R]
    {f : R[X]} (hf : f.IsGaussian) {d : R} (hd_mem : d ∈ f.contentIdeal)
    (hd_reg : d ∈ nonZeroDivisors R) (M : Ideal R) [M.IsPrime] :
    (f.contentIdeal.map (algebraMap R (Localization.AtPrime M))).IsPrincipal := by
  let ι := algebraMap R (Localization.AtPrime M)
  have hd_loc_reg : ι d ∈ (Localization.AtPrime M)⁰ := by
    rw [mem_nonZeroDivisors_iff_right]; intro z hz
    obtain ⟨⟨u, v⟩, rfl⟩ := IsLocalization.mk'_surjective M.primeCompl z
    have hmk : IsLocalization.mk' (Localization.AtPrime M) (u * d) v = 0 := by
      simpa only [ι, ← IsLocalization.mk'_one (M := M.primeCompl) (Localization.AtPrime M) d,
        ← IsLocalization.mk'_mul, mul_one] using hz
    obtain ⟨t, ht⟩ := (IsLocalization.mk'_eq_zero_iff (u * d) v).mp hmk
    exact (IsLocalization.mk'_eq_zero_iff u v).mpr
      ⟨t, mem_nonZeroDivisors_iff_right.mp hd_reg (t.1 * u) (by linear_combination ht)⟩
  rw [← f.contentIdeal_map_eq_map_contentIdeal ι]
  exact (hf.map_algebraMap_of_isLocalization M.primeCompl
    (Localization.AtPrime M)).isPrincipal_contentIdeal_of_mem_nonZeroDivisors
    (f.contentIdeal_map_eq_map_contentIdeal ι ▸ Ideal.mem_map_of_mem ι hd_mem) hd_loc_reg

/-- **Global Lucas theorem (fractional invertibility, Lucas 2005, Theorem 6)**: over any
commutative ring `R` with total ring of fractions `Q`, if `f : R[X]` is Gaussian and
`f.contentIdeal` contains a regular element `d ∈ R⁰`, then `f.contentIdeal` is invertible as a
fractional ideal in `FractionalIdeal R⁰ Q`. -/
theorem IsGaussian.isUnit_coeIdeal_of_mem_nonZeroDivisors {R Q : Type*} [CommRing R] [CommRing Q]
    [Algebra R Q] [IsFractionRing R Q] {f : R[X]} (hf : f.IsGaussian) {d : R}
    (hd_mem : d ∈ f.contentIdeal) (hd_reg : d ∈ nonZeroDivisors R) :
    IsUnit (f.contentIdeal : FractionalIdeal R⁰ Q) :=
  Ideal.isUnit_coeIdeal_of_fg_of_isRegular_of_isLocallyPrincipal f.contentIdeal_FG
    (Ideal.isRegular_iff.mpr ⟨d, hd_mem, hd_reg⟩)
    (Ideal.isLocallyPrincipal_iff.mpr fun M hM ↦
      have : M.IsPrime := hM.isPrime
      hf.isPrincipal_map_atPrime_of_mem_nonZeroDivisors hd_mem hd_reg M)

/-- Over any commutative ring `R` with total ring of fractions `Q`, a polynomial `f : R[X]` whose
content ideal contains a regular element `d ∈ R⁰` is Gaussian if and only if `f.contentIdeal` is
invertible in `FractionalIdeal R⁰ Q`. -/
theorem isGaussian_iff_isUnit_coeIdeal_of_mem_nonZeroDivisors {R Q : Type*} [CommRing R]
    [CommRing Q] [Algebra R Q] [IsFractionRing R Q] {f : R[X]} {d : R}
    (hd_mem : d ∈ f.contentIdeal) (hd_reg : d ∈ nonZeroDivisors R) :
    f.IsGaussian ↔ IsUnit (f.contentIdeal : FractionalIdeal R⁰ Q) :=
  ⟨fun hf ↦ hf.isUnit_coeIdeal_of_mem_nonZeroDivisors hd_mem hd_reg, isGaussian_of_isUnit_coeIdeal⟩

/-- **Local Loper–Roitman theorem**: over a local integral domain `D`, every Gaussian polynomial
`f : D[X]` has principal content ideal. -/
theorem IsGaussian.isPrincipal_contentIdeal_of_isDomain {D : Type*} [CommRing D] [IsDomain D]
    [IsLocalRing D] {f : D[X]} (hf : f.IsGaussian) : f.contentIdeal.IsPrincipal := by
  by_cases hf0 : f = 0
  · subst hf0; rw [contentIdeal_zero]; exact bot_isPrincipal
  · exact hf.isPrincipal_contentIdeal_of_mem_nonZeroDivisors
      (f.coeff_mem_contentIdeal f.natDegree)
      (mem_nonZeroDivisors_of_ne_zero (leadingCoeff_ne_zero.mpr hf0))

/-- Over a local integral domain `D`, `f : D[X]` is Gaussian if and only if `f.contentIdeal` is
principal. -/
theorem isGaussian_iff_isPrincipal_contentIdeal_of_isDomain {D : Type*} [CommRing D] [IsDomain D]
    [IsLocalRing D] {f : D[X]} : f.IsGaussian ↔ f.contentIdeal.IsPrincipal :=
  ⟨fun hf ↦ hf.isPrincipal_contentIdeal_of_isDomain, isGaussian_of_isPrincipal_contentIdeal⟩

/-- **Loper–Roitman theorem (2004, Theorem 4)**: over an integral domain `D` with fraction field
`K`, every nonzero Gaussian polynomial `f : D[X]` has invertible content ideal in `K`. -/
theorem IsGaussian.isUnit_coeIdeal {D K : Type*} [CommRing D] [IsDomain D] [Field K] [Algebra D K]
    [IsFractionRing D K] {f : D[X]} (hf : f.IsGaussian) (hf0 : f ≠ 0) :
    IsUnit (f.contentIdeal : FractionalIdeal D⁰ K) :=
  hf.isUnit_coeIdeal_of_mem_nonZeroDivisors (f.coeff_mem_contentIdeal f.natDegree)
    (mem_nonZeroDivisors_of_ne_zero (leadingCoeff_ne_zero.mpr hf0))

/-- Over an integral domain `D` with fraction field `K`, a nonzero polynomial `f : D[X]` is
Gaussian if and only if `f.contentIdeal` is invertible in `FractionalIdeal D⁰ K`. -/
theorem isGaussian_iff_isUnit_coeIdeal {D K : Type*} [CommRing D] [IsDomain D] [Field K]
    [Algebra D K] [IsFractionRing D K] {f : D[X]} (hf0 : f ≠ 0) :
    f.IsGaussian ↔ IsUnit (f.contentIdeal : FractionalIdeal D⁰ K) :=
  ⟨fun hf ↦ hf.isUnit_coeIdeal hf0, isGaussian_of_isUnit_coeIdeal⟩

/-- Over a locally-domain commutative ring `R` (`IsDomain (Localization.AtPrime M)` for all maximal
ideals `M`), `f : R[X]` is Gaussian if and only if `f.contentIdeal` is locally principal. -/
theorem isGaussian_iff_forall_isMaximal_isPrincipal_of_isDomain_atPrime {R : Type*} [CommRing R]
    (hdom : ∀ (M : Ideal R) [M.IsMaximal], IsDomain (Localization.AtPrime M)) {f : R[X]} :
    f.IsGaussian ↔ ∀ (M : Ideal R) [M.IsMaximal],
      (f.contentIdeal.map (algebraMap R (Localization.AtPrime M))).IsPrincipal := by
  refine ⟨fun hf M hM ↦ ?_, isGaussian_of_forall_isMaximal_isPrincipal⟩
  have : M.IsPrime := hM.isPrime
  have : IsDomain (Localization.AtPrime M) := hdom M
  rw [← f.contentIdeal_map_eq_map_contentIdeal]
  exact (hf.map_algebraMap_of_isLocalization M.primeCompl
    (Localization.AtPrime M)).isPrincipal_contentIdeal_of_isDomain

end LucasAndLoperRoitman

/-! ### Domain and zero-divisor sharpness witnesses -/

section Witnesses

/-- Positive witness over `ℤ`: `2 + 2 X ∈ ℤ[X]` is Gaussian with invertible principal content
ideal `(2)`. -/
theorem isGaussian_two_add_two_mul_X_int :
    (C (2 : ℤ) + C 2 * X : ℤ[X]).IsGaussian ∧
      (C (2 : ℤ) + C 2 * X : ℤ[X]).contentIdeal = Ideal.span {(2 : ℤ)} ∧
      IsUnit (((C (2 : ℤ) + C 2 * X : ℤ[X]).contentIdeal : Ideal ℤ) : FractionalIdeal ℤ⁰ ℚ) := by
  have hg : (C (2 : ℤ) + C 2 * X : ℤ[X]).IsGaussian := isGaussian_of_isGaussian _
  have hc : (C (2 : ℤ) + C 2 * X : ℤ[X]).contentIdeal = Ideal.span {(2 : ℤ)} := by
    rw [contentIdeal_C_add_C_mul_X]; simp
  refine ⟨hg, hc, hg.isUnit_coeIdeal fun h0 ↦ ?_⟩
  have := congr_arg (fun p ↦ p.coeff 0) h0
  norm_num at this

/-- Non-Gaussian domain witness over `ℤ[X]`: `2 + X Y ∈ (ℤ[X])[Y]` is neither Gaussian nor has
invertible content ideal `(2, X)` in `FractionRing (ℤ[X])`. -/
theorem not_isGaussian_two_add_X_mul_X_int :
    ¬ (C (C (2 : ℤ)) + C (X : ℤ[X]) * X : (ℤ[X])[X]).IsGaussian ∧
      ¬ IsUnit (((C (C (2 : ℤ)) + C (X : ℤ[X]) * X : (ℤ[X])[X]).contentIdeal : Ideal ℤ[X]) :
        FractionalIdeal (ℤ[X])⁰ (FractionRing (ℤ[X]))) := by
  have hnot : ¬ (C (C (2 : ℤ)) + C (X : ℤ[X]) * X : (ℤ[X])[X]).IsGaussian := fun hg ↦ by
    let P : (ℤ[X])[X] := C (C (2 : ℤ)) + C (X : ℤ[X]) * X
    let Q : (ℤ[X])[X] := C (C (2 : ℤ)) - C (X : ℤ[X]) * X
    have hmul := hg.contentIdeal_mul Q
    dsimp only [P, Q] at hmul
    rw [contentIdeal_C_add_C_mul_X_mul_C_sub_C_mul_X, contentIdeal_C_add_C_mul_X,
      contentIdeal_C_sub_C_mul_X] at hmul
    have hmem : (C (2 : ℤ) * X : ℤ[X]) ∈ Ideal.span {(C (2 : ℤ)) ^ 2, (X : ℤ[X]) ^ 2} := by
      rw [hmul]
      exact Submodule.mul_mem_mul (Ideal.subset_span (by simp)) (Ideal.subset_span (by simp))
    obtain ⟨u, v, huv⟩ := Ideal.mem_span_pair.mp hmem
    have h1 := congr_arg (fun p : ℤ[X] ↦ p.coeff 1) huv
    simp only [← C_pow, mul_comm u, mul_comm v, coeff_add, coeff_C_mul, sq (X : ℤ[X]), mul_assoc,
      coeff_X_mul_zero, coeff_X_mul, coeff_X_one] at h1
    omega
  exact ⟨hnot, mt isGaussian_of_isUnit_coeIdeal hnot⟩

/-- Sharpness of the regular-element hypothesis in Lucas's theorem: over the local trivial
extension `S := TrivSqZeroExt ℚ (ℚ × ℚ)`, `f = (0, (1, 0)) + (0, (0, 1)) X ∈ S[X]` is nonzero and
Gaussian, yet `f.contentIdeal` is not principal. -/
theorem isGaussian_and_not_isPrincipal_trivSqZeroExt_rat :
    let e₁ : TrivSqZeroExt ℚ (ℚ × ℚ) := TrivSqZeroExt.inr (1, 0)
    let e₂ : TrivSqZeroExt ℚ (ℚ × ℚ) := TrivSqZeroExt.inr (0, 1)
    let f : (TrivSqZeroExt ℚ (ℚ × ℚ))[X] := C e₁ + C e₂ * X
    f ≠ 0 ∧ f.IsGaussian ∧ ¬ f.contentIdeal.IsPrincipal := by
  intro e₁ e₂ f
  have hf_ne : f ≠ 0 := fun h0 ↦ by
    have := congr_arg (fun x ↦ (x.coeff 0).snd.1) h0
    simp [f, e₁, e₂] at this
  have hcf : f.contentIdeal = Ideal.span {e₁, e₂} := contentIdeal_C_add_C_mul_X e₁ e₂
  have he_fst : ∀ x ∈ f.contentIdeal, x.fst = 0 := fun x hx ↦ by
    rw [hcf] at hx
    exact Submodule.span_induction (by rintro _ (rfl | rfl) <;> rfl) rfl
      (fun a b _ _ ha hb ↦ by simp [ha, hb]) (fun r a _ ha ↦ by simp [ha]) hx
  have hf_gauss : f.IsGaussian := isGaussian_iff.mpr fun g ↦ by
    by_cases hunit : ∃ j : ℕ, (g.coeff j).fst ≠ 0
    · obtain ⟨j₀, hj₀⟩ := hunit
      have hu : IsUnit (g.coeff j₀) :=
        TrivSqZeroExt.isUnit_iff_isUnit_fst.mpr (IsUnit.mk0 _ hj₀)
      have hg_top : g.contentIdeal = ⊤ :=
        Ideal.eq_top_of_isUnit_mem _ (g.coeff_mem_contentIdeal j₀) hu
      exact IsGaussian.contentIdeal_mul_right f (isGaussian_of_contentIdeal_eq_top hg_top)
    · push Not at hunit
      let kerFst : Ideal (TrivSqZeroExt ℚ (ℚ × ℚ)) :=
        { carrier := { x | x.fst = 0 }
          zero_mem' := rfl
          add_mem' := fun {a b} (ha : a.fst = 0) (hb : b.fst = 0) ↦ by simp [ha, hb]
          smul_mem' := fun r {a} (ha : a.fst = 0) ↦ by simp [smul_eq_mul, ha] }
      have hg_le : g.contentIdeal ≤ kerFst := contentIdeal_le_iff.mpr fun j ↦ hunit j
      have hg_fst : ∀ y ∈ g.contentIdeal, y.fst = 0 := fun y hy ↦ hg_le hy
      have hbot : f.contentIdeal * g.contentIdeal = ⊥ := eq_bot_iff.mpr <|
        Submodule.mul_le.mpr fun x hx y hy ↦ (Submodule.mem_bot _).mpr <|
          TrivSqZeroExt.ext (by simp [he_fst x hx]) (by simp [he_fst x hx, hg_fst y hy])
      exact le_antisymm (hbot ▸ f.contentIdeal_mul_le_mul_contentIdeal g) (hbot.symm ▸ bot_le)
  have hnot_prin : ¬ f.contentIdeal.IsPrincipal := by
    rintro ⟨z, hz⟩
    have hz_fst : z.fst = 0 :=
      he_fst z (hz.symm ▸ Ideal.subset_span rfl)
    have he₁ : e₁ ∈ Ideal.span {z} := by
      rw [Ideal.span, ← hz, hcf]; exact Ideal.subset_span (by simp)
    have he₂ : e₂ ∈ Ideal.span {z} := by
      rw [Ideal.span, ← hz, hcf]; exact Ideal.subset_span (by simp)
    obtain ⟨r₁, hr₁⟩ := Ideal.mem_span_singleton.mp he₁
    obtain ⟨r₂, hr₂⟩ := Ideal.mem_span_singleton.mp he₂
    rw [mul_comm z r₁] at hr₁
    rw [mul_comm z r₂] at hr₂
    have h11 := congr_arg (fun x ↦ x.snd.1) hr₁
    have h12 := congr_arg (fun x ↦ x.snd.2) hr₁
    have h22 := congr_arg (fun x ↦ x.snd.2) hr₂
    simp only [e₁, e₂, TrivSqZeroExt.snd_inr, TrivSqZeroExt.snd_mul, hz_fst, MulOpposite.op_zero,
      zero_smul, add_zero, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at h11 h12 h22
    have hr₁_ne : r₁.fst ≠ 0 := fun h0 ↦ by simp [h0] at h11
    have hz2 : z.snd.2 = 0 := (mul_eq_zero.mp h12.symm).resolve_left hr₁_ne
    simp [hz2] at h22
  exact ⟨hf_ne, hf_gauss, hnot_prin⟩

end Witnesses

end Polynomial
