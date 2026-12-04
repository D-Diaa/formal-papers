module

public import PaperLib.Analysis.OperatorTheory.ComplexSymmetric.Basic
public import Mathlib.LinearAlgebra.Dimension.LinearMap

import Mathlib.LinearAlgebra.Dimension.FreeAndStrongRankCondition

/-!
# Transitivity of Conjugations on Spheres and Complex Symmetry of Rank-One Operators

Building on `PaperLib.Analysis.OperatorTheory.ComplexSymmetric.Basic`, this module establishes the
transitivity of antiunitary conjugations on spheres in a complete complex Hilbert space and
deduces that every bounded linear operator of rank at most one is complex symmetric:

1. **Sphere transitivity of conjugations**: for any `u, v : H` in a complete complex Hilbert
   space, there exists a conjugation `C : H ≃ₗᵢ⋆[ℂ] H`
   (`PaperLib.InnerProductSpace.IsConjugation C`) mapping `u` to `v` if and only if `‖u‖ = ‖v‖`.
2. **Complex symmetry of rank-at-most-one operators**: every outer-product operator
   `(innerSL ℂ u).smulRight v` (`InnerProductSpace.rankOne ℂ v u`), every operator whose range is
   contained in a one-dimensional complex span, and every bounded linear operator satisfying
   `LinearMap.rank T.toLinearMap ≤ 1` is complex symmetric on `H`.

All results are proved under standard Lean axioms.

## Main results

- `PaperLib.InnerProductSpace.exists_isConjugation_apply_eq_of_norm_eq`,
  `PaperLib.InnerProductSpace.exists_isConjugation_apply_eq_iff`: transitivity of conjugations on
  equal-norm vectors in a complete complex Hilbert space.
- `PaperLib.ContinuousLinearMap.isComplexSymmetric_smulRight_innerSL`,
  `PaperLib.ContinuousLinearMap.isComplexSymmetric_rankOne`: complex symmetry of
  `(innerSL ℂ u).smulRight v` and `InnerProductSpace.rankOne ℂ v u`.
- `PaperLib.ContinuousLinearMap.isComplexSymmetric_of_forall_exists_eq_smul`,
  `PaperLib.ContinuousLinearMap.isComplexSymmetric_of_rank_le_one`: complex symmetry of bounded
  linear operators with at-most-one-dimensional range.

## References

- S. R. Garcia and M. Putinar, *Complex symmetric operators and applications*,
  Trans. Amer. Math. Soc. 358 (2006), no. 3, 1285–1315, DOI: `10.1090/s0002-9947-05-03742-6`.
- S. R. Garcia and M. Putinar, *Complex symmetric operators and applications II*,
  Trans. Amer. Math. Soc. 359 (2007), no. 8, 3913–3931, DOI: `10.1090/s0002-9947-07-04213-4`.
- S. R. Garcia and W. R. Wogen, *Some new classes of complex symmetric operators*,
  Trans. Amer. Math. Soc. 362 (2010), 6065–6077.
- C. Laurie and W. E. Longstaff, *A Note on Rank-One Operators in Reflexive Algebras*,
  Proc. Amer. Math. Soc. 89 (1983), no. 2, 293–297, DOI: `10.1090/s0002-9939-1983-0712641-2`.
- S. R. Garcia, J. Mashreghi, and W. T. Ross, *Introduction to Model Spaces and their Operators*,
  Cambridge University Press (2016), DOI: `10.1017/cbo9781316258231`.
- J. B. Conway, *A Course in Functional Analysis*,
  Springer (1985), DOI: `10.1007/978-1-4757-3828-5`.
-/

public section

open scoped ComplexConjugate InnerProductSpace lp

namespace PaperLib

namespace InnerProductSpace

open _root_.InnerProductSpace

section SphereTransitivity

universe u

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private lemma exists_norm_one_sq_eq {ζ : ℂ} (hζ : ‖ζ‖ = 1) :
    ∃ ω : ℂ, ‖ω‖ = 1 ∧ ω ^ 2 = ζ := by
  by_cases h1 : 1 + ζ = 0
  · refine ⟨Complex.I, Complex.norm_I, ?_⟩
    rw [Complex.I_sq]
    linear_combination -h1
  · have hn_pos : 0 < ‖1 + ζ‖ := norm_pos_iff.mpr h1
    have hn_ne : (‖1 + ζ‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hn_pos.ne'
    refine ⟨(1 + ζ) / (‖1 + ζ‖ : ℂ), ?_, ?_⟩
    · rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hn_pos.le, div_self hn_pos.ne']
    · rw [div_pow, div_eq_iff (pow_ne_zero 2 hn_ne)]
      have hnorm_sq : ∀ w : ℂ, (‖w‖ : ℂ) ^ 2 = w * starRingEnd ℂ w := fun w ↦ by
        rw [← Complex.ofReal_pow, ← Complex.normSq_eq_norm_sq, Complex.mul_conj]
      have hζ_mul : ζ * starRingEnd ℂ ζ = 1 := by
        rw [← hnorm_sq, hζ, Complex.ofReal_one, one_pow]
      rw [hnorm_sq (1 + ζ), map_add, map_one]
      linear_combination -(1 + ζ) * hζ_mul

private lemma exists_norm_one_sq_mul_eq_norm (z : ℂ) :
    ∃ ω : ℂ, ‖ω‖ = 1 ∧ ω ^ 2 * z = (‖z‖ : ℂ) := by
  by_cases hz : z = 0
  · subst hz
    exact ⟨1, norm_one, by simp⟩
  · have hnz : 0 < ‖z‖ := norm_pos_iff.mpr hz
    have hnz_c : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hnz.ne'
    set ζ : ℂ := starRingEnd ℂ z / (‖z‖ : ℂ)
    have hζ : ‖ζ‖ = 1 := by
      rw [norm_div, Complex.norm_conj, Complex.norm_real, Real.norm_of_nonneg hnz.le,
        div_self hnz.ne']
    obtain ⟨ω, hω_norm, hω_sq⟩ := exists_norm_one_sq_eq hζ
    refine ⟨ω, hω_norm, ?_⟩
    rw [hω_sq, div_mul_eq_mul_div, div_eq_iff hnz_c, mul_comm, Complex.mul_conj,
      Complex.normSq_eq_norm_sq, Complex.ofReal_pow, sq]

private theorem exists_isConjugation_fixing_orthonormal {s : Set H}
    (hs : Orthonormal ℂ ((↑) : s → H)) :
    ∃ C : H ≃ₗᵢ⋆[ℂ] H, IsConjugation C ∧ ∀ x ∈ s, C x = x := by
  classical
  obtain ⟨w, b, hsw, hb⟩ := hs.exists_hilbertBasis_extension
  refine ⟨conjConjugation b.repr.symm (l2CoordConj w),
    (isConjugation_l2CoordConj w).conjConjugation, fun x hx ↦ ?_⟩
  let i : w := ⟨x, hsw hx⟩
  have hbi : b i = x := congrFun hb i
  rw [← hbi, conjConjugation_apply, LinearIsometryEquiv.symm_symm, b.repr_self,
    l2CoordConj_single, map_one, ← b.repr_self, b.repr.symm_apply_apply]

private theorem exists_isConjugation_apply_eq_of_norm_one {u₀ v₀ : H}
    (hu₀ : ‖u₀‖ = 1) (hv₀ : ‖v₀‖ = 1) :
    ∃ C : H ≃ₗᵢ⋆[ℂ] H, IsConjugation C ∧ C u₀ = v₀ := by
  obtain ⟨ω, hω_norm, hω_z⟩ := exists_norm_one_sq_mul_eq_norm ⟪u₀, v₀⟫_ℂ
  have hω_mul : ω * starRingEnd ℂ ω = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hω_norm, one_pow, Complex.ofReal_one]
  set u₁ : H := starRingEnd ℂ ω • u₀
  set v₁ : H := ω • v₀
  have hu₁_norm : ‖u₁‖ = 1 := by
    rw [norm_smul, Complex.norm_conj, hω_norm, one_mul, hu₀]
  have hv₁_norm : ‖v₁‖ = 1 := by
    rw [norm_smul, hω_norm, one_mul, hv₀]
  have huv₁ : ⟪u₁, v₁⟫_ℂ = (‖⟪u₀, v₀⟫_ℂ‖ : ℂ) := by
    rw [inner_smul_left, inner_smul_right, Complex.conj_conj, ← mul_assoc, ← sq, hω_z]
  have hvu₁ : ⟪v₁, u₁⟫_ℂ = (‖⟪u₀, v₀⟫_ℂ‖ : ℂ) := by
    rw [← inner_conj_symm, huv₁, Complex.conj_ofReal]
  set p : H := u₁ + v₁
  set q : H := u₁ - v₁
  have hpq : ⟪p, q⟫_ℂ = 0 := by
    rw [inner_add_left, inner_sub_right, inner_sub_right, inner_self_eq_norm_sq_to_K,
      inner_self_eq_norm_sq_to_K, hu₁_norm, hv₁_norm, huv₁, hvu₁]
    push_cast
    ring
  have hp_ne : p ≠ 0 := by
    intro hp0
    have hpp : ⟪p, p⟫_ℂ = ((2 + 2 * ‖⟪u₀, v₀⟫_ℂ‖ : ℝ) : ℂ) := by
      rw [inner_add_left, inner_add_right, inner_add_right, inner_self_eq_norm_sq_to_K,
        inner_self_eq_norm_sq_to_K, hu₁_norm, hv₁_norm, huv₁, hvu₁]
      push_cast
      ring
    rw [hp0, inner_zero_left, eq_comm, Complex.ofReal_eq_zero] at hpp
    linarith [norm_nonneg ⟪u₀, v₀⟫_ℂ]
  have hnp_pos : 0 < ‖p‖ := norm_pos_iff.mpr hp_ne
  set e₁ : H := ((‖p‖ : ℂ))⁻¹ • p
  have he₁_norm : ‖e₁‖ = 1 := by
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hnp_pos.le,
      inv_mul_cancel₀ hnp_pos.ne']
  have hp_eq : p = (‖p‖ : ℂ) • e₁ := by
    rw [smul_smul, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hnp_pos.ne'), one_smul]
  have hex_pq : ∃ C : H ≃ₗᵢ⋆[ℂ] H, IsConjugation C ∧ C p = p ∧ C q = -q := by
    by_cases hq : q = 0
    · have hs : Orthonormal ℂ ((↑) : ({e₁} : Set H) → H) := by
        refine ⟨fun ⟨x, hx⟩ ↦ ?_, fun ⟨x, hx⟩ ⟨y, hy⟩ hne ↦ ?_⟩
        · change ‖x‖ = 1
          rw [Set.mem_singleton_iff.mp hx]
          exact he₁_norm
        · exact absurd (Subtype.ext
            ((Set.mem_singleton_iff.mp hx).trans (Set.mem_singleton_iff.mp hy).symm)) hne
      obtain ⟨C, hC, hfix⟩ := exists_isConjugation_fixing_orthonormal hs
      refine ⟨C, hC, ?_, by rw [hq, map_zero, neg_zero]⟩
      rw [hp_eq, map_smulₛₗ, Complex.conj_ofReal, hfix e₁ (Set.mem_singleton e₁)]
    · have hnq_pos : 0 < ‖q‖ := norm_pos_iff.mpr hq
      have hnq_ne : (‖q‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hnq_pos.ne'
      set e₂ : H := (Complex.I * ((‖q‖ : ℂ))⁻¹) • q
      have he₂_norm : ‖e₂‖ = 1 := by
        rw [norm_smul, norm_mul, Complex.norm_I, one_mul, norm_inv, Complex.norm_real,
          Real.norm_of_nonneg hnq_pos.le, inv_mul_cancel₀ hnq_pos.ne']
      have hq_eq : q = (-Complex.I * (‖q‖ : ℂ)) • e₂ := by
        rw [smul_smul]
        have hmul : (-Complex.I * (‖q‖ : ℂ)) * (Complex.I * ((‖q‖ : ℂ))⁻¹) = 1 := by
          calc (-Complex.I * (‖q‖ : ℂ)) * (Complex.I * ((‖q‖ : ℂ))⁻¹)
              = -(Complex.I ^ 2) * ((‖q‖ : ℂ) * ((‖q‖ : ℂ))⁻¹) := by ring
            _ = 1 := by rw [Complex.I_sq, neg_neg, mul_inv_cancel₀ hnq_ne, one_mul]
        rw [hmul, one_smul]
      have he₁₂ : ⟪e₁, e₂⟫_ℂ = 0 := by
        simp only [e₁, e₂, inner_smul_left, inner_smul_right, hpq, mul_zero]
      have hs : Orthonormal ℂ ((↑) : ({e₁, e₂} : Set H) → H) := by
        refine ⟨fun ⟨x, hx⟩ ↦ ?_, fun ⟨x, hx⟩ ⟨y, hy⟩ hne ↦ ?_⟩
        · change ‖x‖ = 1
          rcases hx with rfl | hx
          · exact he₁_norm
          · rw [Set.mem_singleton_iff.mp hx]
            exact he₂_norm
        · change ⟪x, y⟫_ℂ = 0
          have hxy : x ≠ y := fun h ↦ hne (Subtype.ext h)
          rcases hx with rfl | hx <;> rcases hy with rfl | hy
          · exact absurd rfl hxy
          · rw [Set.mem_singleton_iff.mp hy]
            exact he₁₂
          · rw [Set.mem_singleton_iff.mp hx, ← inner_conj_symm, he₁₂, map_zero]
          · exact absurd ((Set.mem_singleton_iff.mp hx).trans
              (Set.mem_singleton_iff.mp hy).symm) hxy
      obtain ⟨C, hC, hfix⟩ := exists_isConjugation_fixing_orthonormal hs
      refine ⟨C, hC, ?_, ?_⟩
      · rw [hp_eq, map_smulₛₗ, Complex.conj_ofReal, hfix e₁ (Set.mem_insert e₁ _)]
      · rw [hq_eq, map_smulₛₗ, map_mul, map_neg, Complex.conj_I, neg_neg, Complex.conj_ofReal,
          hfix e₂ (Set.mem_insert_of_mem e₁ (Set.mem_singleton e₂))]
        module
  obtain ⟨C, hC, hCp, hCq⟩ := hex_pq
  refine ⟨C, hC, ?_⟩
  have hu₁_pq : u₁ = (2⁻¹ : ℂ) • (p + q) := by
    simp only [p, q]
    module
  have hv₁_pq : v₁ = (2⁻¹ : ℂ) • (p - q) := by
    simp only [p, q]
    module
  have hCu₁ : C u₁ = v₁ := by
    have hconj2 : starRingEnd ℂ (2⁻¹ : ℂ) = (2⁻¹ : ℂ) := by
      rw [map_inv₀, map_ofNat]
    rw [hu₁_pq, map_smulₛₗ, hconj2, map_add, hCp, hCq, ← sub_eq_add_neg, ← hv₁_pq]
  have hu₀_eq : u₀ = ω • u₁ := by
    rw [smul_smul, hω_mul, one_smul]
  rw [hu₀_eq, map_smulₛₗ, hCu₁, smul_smul, mul_comm, hω_mul, one_smul]

/-- On a complete complex Hilbert space, any two vectors of equal norm are intertwined by a
conjugation (`PaperLib.InnerProductSpace.IsConjugation`). -/
theorem exists_isConjugation_apply_eq_of_norm_eq {u v : H} (h : ‖u‖ = ‖v‖) :
    ∃ C : H ≃ₗᵢ⋆[ℂ] H, IsConjugation C ∧ C u = v := by
  by_cases hu : u = 0
  · subst hu
    have hv : v = 0 := norm_eq_zero.mp (h.symm.trans norm_zero)
    subst hv
    obtain ⟨C, hC, _⟩ := exists_isConjugation_fixing_orthonormal (orthonormal_empty ℂ H)
    exact ⟨C, hC, map_zero C⟩
  · have hnu : 0 < ‖u‖ := norm_pos_iff.mpr hu
    have hnu_ne : (‖u‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hnu.ne'
    set u₀ : H := ((‖u‖ : ℂ))⁻¹ • u
    set v₀ : H := ((‖u‖ : ℂ))⁻¹ • v
    have hu₀ : ‖u₀‖ = 1 := by
      rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hnu.le,
        inv_mul_cancel₀ hnu.ne']
    have hv₀ : ‖v₀‖ = 1 := by
      rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hnu.le, ← h,
        inv_mul_cancel₀ hnu.ne']
    obtain ⟨C, hC, hCu₀⟩ := exists_isConjugation_apply_eq_of_norm_one hu₀ hv₀
    refine ⟨C, hC, ?_⟩
    have hu_eq : u = (‖u‖ : ℂ) • u₀ := by rw [smul_smul, mul_inv_cancel₀ hnu_ne, one_smul]
    have hv_eq : v = (‖u‖ : ℂ) • v₀ := by rw [smul_smul, mul_inv_cancel₀ hnu_ne, one_smul]
    rw [hu_eq, map_smulₛₗ, Complex.conj_ofReal, hCu₀, ← hv_eq]

/-- Two vectors in a complete complex Hilbert space are mapped to one another by a conjugation if
and only if they have the same norm. -/
theorem exists_isConjugation_apply_eq_iff (u v : H) :
    (∃ C : H ≃ₗᵢ⋆[ℂ] H, IsConjugation C ∧ C u = v) ↔ ‖u‖ = ‖v‖ :=
  ⟨fun ⟨C, _, hCuv⟩ ↦ hCuv ▸ (C.norm_map u).symm, exists_isConjugation_apply_eq_of_norm_eq⟩

end SphereTransitivity

end InnerProductSpace

namespace ContinuousLinearMap

open _root_.ContinuousLinearMap _root_.InnerProductSpace
open PaperLib.InnerProductSpace

section RankOne

universe u

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Every outer-product operator `(innerSL ℂ u).smulRight v` ($x \mapsto \langle u, x \rangle v$)
on a complete complex Hilbert space is complex symmetric. -/
theorem isComplexSymmetric_smulRight_innerSL (u v : H) :
    IsComplexSymmetric ((innerSL ℂ u).smulRight v) := by
  by_cases hu : u = 0
  · subst hu
    simpa using isComplexSymmetric_zero (H := H)
  by_cases hv : v = 0
  · subst hv
    simpa using isComplexSymmetric_zero (H := H)
  have hnu : 0 < ‖u‖ := norm_pos_iff.mpr hu
  have hnv : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hnu_ne : (‖u‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hnu.ne'
  have hnv_ne : (‖v‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hnv.ne'
  set u₀ : H := ((‖u‖ : ℂ))⁻¹ • u
  set v₀ : H := ((‖v‖ : ℂ))⁻¹ • v
  have hu₀ : ‖u₀‖ = 1 := by
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hnu.le,
      inv_mul_cancel₀ hnu.ne']
  have hv₀ : ‖v₀‖ = 1 := by
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hnv.le,
      inv_mul_cancel₀ hnv.ne']
  obtain ⟨C, hC, hCu₀⟩ := exists_isConjugation_apply_eq_of_norm_eq (hu₀.trans hv₀.symm)
  have hCS₀ : IsCSymmetric C ((innerSL ℂ u₀).smulRight v₀) := by
    rw [isCSymmetric_iff]
    intro x
    rw [← _root_.InnerProductSpace.rankOne_def, _root_.InnerProductSpace.adjoint_rankOne,
      _root_.InnerProductSpace.rankOne_apply, _root_.InnerProductSpace.rankOne_apply,
      map_smulₛₗ, hCu₀, ← inner_conj_symm, ← hCu₀, inner_conjLinearIsometryEquiv]
  have hscale : (innerSL ℂ u).smulRight v =
      ((‖u‖ * ‖v‖ : ℝ) : ℂ) • ((innerSL ℂ u₀).smulRight v₀) := by
    ext x
    simp only [u₀, v₀, smul_apply, smulRight_apply, innerSL_apply_apply]
    rw [inner_smul_left, map_inv₀, Complex.conj_ofReal, smul_smul, smul_smul, Complex.ofReal_mul]
    congr 1
    calc ⟪u, x⟫_ℂ
        = ((‖u‖ : ℂ) * (‖u‖ : ℂ)⁻¹) * ((‖v‖ : ℂ) * (‖v‖ : ℂ)⁻¹) * ⟪u, x⟫_ℂ := by
            rw [mul_inv_cancel₀ hnu_ne, mul_inv_cancel₀ hnv_ne, one_mul, one_mul]
      _ = (‖u‖ : ℂ) * (‖v‖ : ℂ) * ((‖u‖ : ℂ)⁻¹ * ⟪u, x⟫_ℂ) * (‖v‖ : ℂ)⁻¹ := by ring
  rw [hscale]
  exact (isComplexSymmetric_iff.mpr ⟨C, hC, hCS₀⟩).smul _

/-- Every rank-at-most-one operator `InnerProductSpace.rankOne ℂ v u` on a complete complex
Hilbert space is complex symmetric. -/
theorem isComplexSymmetric_rankOne (v u : H) :
    IsComplexSymmetric (_root_.InnerProductSpace.rankOne ℂ v u) := by
  rw [_root_.InnerProductSpace.rankOne_def]
  exact isComplexSymmetric_smulRight_innerSL u v

/-- Every bounded linear operator on a complete complex Hilbert space whose range is contained in
the complex span of a single vector is complex symmetric. -/
theorem isComplexSymmetric_of_forall_exists_eq_smul {T : H →L[ℂ] H} {v : H}
    (hT : ∀ x : H, ∃ c : ℂ, T x = c • v) :
    IsComplexSymmetric T := by
  by_cases hv : v = 0
  · have hT0 : T = 0 := by
      ext x
      obtain ⟨c, hc⟩ := hT x
      simp [hc, hv]
    rw [hT0]
    exact isComplexSymmetric_zero
  · have hnv : 0 < ‖v‖ := norm_pos_iff.mpr hv
    have hnv_sq_ne : (‖v‖ : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr hnv.ne')
    set u : H := ((‖v‖ : ℂ) ^ 2)⁻¹ • T.adjoint v
    have hTeq : T = (innerSL ℂ u).smulRight v := by
      ext x
      obtain ⟨c, hc⟩ := hT x
      simp only [smulRight_apply, innerSL_apply_apply, u]
      rw [inner_smul_left, map_inv₀, map_pow, Complex.conj_ofReal, adjoint_inner_left, hc,
        inner_smul_right, inner_self_eq_norm_sq_to_K]
      change c • v = (((‖v‖ : ℂ) ^ 2)⁻¹ * (c * (‖v‖ : ℂ) ^ 2)) • v
      rw [mul_comm c, ← mul_assoc, inv_mul_cancel₀ hnv_sq_ne, one_mul]
    rw [hTeq]
    exact isComplexSymmetric_smulRight_innerSL u v

/-- Every bounded linear operator of rank at most one (`LinearMap.rank T.toLinearMap ≤ 1`) on a
complete complex Hilbert space is complex symmetric. -/
theorem isComplexSymmetric_of_rank_le_one {T : H →L[ℂ] H}
    (h : LinearMap.rank T.toLinearMap ≤ 1) :
    IsComplexSymmetric T := by
  obtain ⟨⟨v, _⟩, hv⟩ := rank_le_one_iff.mp h
  refine isComplexSymmetric_of_forall_exists_eq_smul (v := v) fun x ↦ ?_
  obtain ⟨c, hc⟩ := hv ⟨T x, LinearMap.mem_range_self T.toLinearMap x⟩
  exact ⟨c, (congrArg Subtype.val hc).symm⟩

end RankOne

end ContinuousLinearMap

end PaperLib
