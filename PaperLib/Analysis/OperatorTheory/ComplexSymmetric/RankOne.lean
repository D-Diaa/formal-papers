module

public import PaperLib.Analysis.OperatorTheory.ComplexSymmetric.Basic

/-!
# Rank-One Operators and Complex Symmetry on Hilbert Spaces

This module develops rank-one bounded linear operators `PaperLib.ContinuousLinearMap.rankOneOp u v`
(`x ↦ ⟪v, x⟫_ℂ • u`) on complex inner product and Hilbert spaces:

1. **Algebraic and metric API**: `PaperLib.ContinuousLinearMap.rankOneOp`,
   `PaperLib.ContinuousLinearMap.rankOneOp_apply`,
   `PaperLib.ContinuousLinearMap.adjoint_rankOneOp`, and
   `PaperLib.ContinuousLinearMap.norm_rankOneOp` (`‖rankOneOp u v‖ = ‖u‖ * ‖v‖`).
2. **Self-adjointness, $C$-symmetry, and universal complex symmetry**:
   `PaperLib.ContinuousLinearMap.isSelfAdjoint_rankOneOp_smul_self`,
   `PaperLib.ContinuousLinearMap.isCSymmetric_rankOneOp_of_eq_smul`,
   `PaperLib.ContinuousLinearMap.isComplexSymmetric_rankOneOp` (every rank-one operator on a
   complete complex Hilbert space is complex symmetric), and
   `PaperLib.ContinuousLinearMap.isStarNormal_rankOneOp_iff` (`u = c • v`).

## Main definitions

- `PaperLib.ContinuousLinearMap.rankOneOp`

## Main results

- `PaperLib.ContinuousLinearMap.rankOneOp_apply`,
  `PaperLib.ContinuousLinearMap.rankOneOp_zero_left`,
  `PaperLib.ContinuousLinearMap.rankOneOp_zero_right`,
  `PaperLib.ContinuousLinearMap.rankOneOp_smul_left`,
  `PaperLib.ContinuousLinearMap.rankOneOp_smul_right`,
  `PaperLib.ContinuousLinearMap.norm_rankOneOp`,
  `PaperLib.ContinuousLinearMap.adjoint_rankOneOp`.
- `PaperLib.ContinuousLinearMap.isSelfAdjoint_rankOneOp_smul_self`,
  `PaperLib.ContinuousLinearMap.isCSymmetric_rankOneOp_of_eq_smul`,
  `PaperLib.ContinuousLinearMap.isComplexSymmetric_rankOneOp`,
  `PaperLib.ContinuousLinearMap.isStarNormal_rankOneOp_iff`.

## References

- C. Laurie and W. E. Longstaff, *A Note on Rank-One Operators in Reflexive Algebras*,
  Proc. Amer. Math. Soc. 89 (1983), no. 2, 293–297, DOI: `10.1090/s0002-9939-1983-0712641-2`.
- A. Seddik, *Rank one operators and norm of elementary operators*,
  Linear Algebra Appl. 424 (2007), no. 1, 177–183, DOI: `10.1016/j.laa.2006.10.003`.
- S. R. Garcia and M. Putinar, *Complex symmetric operators and applications*,
  Trans. Amer. Math. Soc. 358 (2006), no. 3, 1285–1315, DOI: `10.1090/s0002-9947-05-03742-6`.
- S. R. Garcia, J. Mashreghi, and W. T. Ross, *Introduction to Model Spaces and their Operators*,
  Cambridge University Press (2016), DOI: `10.1017/cbo9781316258231`.
- J. B. Conway, *A Course in Functional Analysis*,
  Springer (1985), DOI: `10.1007/978-1-4757-3828-5`.
-/

public section

namespace PaperLib.ContinuousLinearMap

open _root_.ContinuousLinearMap _root_.InnerProductSpace
open PaperLib.InnerProductSpace
open scoped ENNReal InnerProductSpace lp

/-! ### Rank-One Operators -/

section RankOneBasic

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The rank-one bounded linear operator `x ↦ ⟪v, x⟫_ℂ • u` on `H`, with operator norm
`‖u‖ * ‖v‖`. -/
@[expose] noncomputable def rankOneOp (u v : H) : H →L[ℂ] H :=
  _root_.InnerProductSpace.rankOne ℂ u v

/-- Pointwise evaluation of `PaperLib.ContinuousLinearMap.rankOneOp`. -/
@[simp, grind =]
theorem rankOneOp_apply (u v x : H) : rankOneOp u v x = ⟪v, x⟫_ℂ • u := by rfl

/-- `rankOneOp 0 v` vanishes. -/
@[simp]
theorem rankOneOp_zero_left (v : H) : rankOneOp (0 : H) v = 0 := by
  ext x
  simp

/-- `rankOneOp u 0` vanishes. -/
@[simp]
theorem rankOneOp_zero_right (u : H) : rankOneOp u (0 : H) = 0 := by
  ext x
  simp

/-- Left scalar linearity of `rankOneOp`. -/
theorem rankOneOp_smul_left (c : ℂ) (u v : H) :
    rankOneOp (c • u) v = c • rankOneOp u v := by
  ext x
  simp [smul_smul, mul_comm]

/-- Right conjugate-scalar linearity of `rankOneOp`. -/
theorem rankOneOp_smul_right (c : ℂ) (u v : H) :
    rankOneOp u (c • v) = star c • rankOneOp u v := by
  ext x
  simp [inner_smul_left, smul_smul]

/-- Exact operator norm `‖rankOneOp u v‖ = ‖u‖ * ‖v‖`. -/
theorem norm_rankOneOp (u v : H) :
    ‖rankOneOp u v‖ = ‖u‖ * ‖v‖ :=
  _root_.InnerProductSpace.norm_rankOne u v

end RankOneBasic

section RankOneHilbert

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The adjoint of `rankOneOp u v` is `rankOneOp v u`. -/
@[simp]
theorem adjoint_rankOneOp (u v : H) :
    (rankOneOp u v).adjoint = rankOneOp v u :=
  _root_.InnerProductSpace.adjoint_rankOne u v

/-- For any vector `v` and real scalar `c` (`star c = c`), `rankOneOp (c • v) v` is
self-adjoint. -/
theorem isSelfAdjoint_rankOneOp_smul_self (v : H) {c : ℂ} (hc : star c = c) :
    IsSelfAdjoint (rankOneOp (c • v) v) := by
  rw [IsSelfAdjoint, _root_.ContinuousLinearMap.star_eq_adjoint, adjoint_rankOneOp,
    rankOneOp_smul_right, hc, rankOneOp_smul_left]

/-- If `u = c • C v` for a conjugation `C` and scalar `c : ℂ`, then `rankOneOp u v` is
$C$-symmetric. -/
theorem isCSymmetric_rankOneOp_of_eq_smul {C : H ≃ₗᵢ⋆[ℂ] H}
    (hC : IsConjugation C) {u v : H} {c : ℂ} (huv : u = c • C v) :
    IsCSymmetric C (rankOneOp u v) := by
  rw [hC.isCSymmetric_iff_inner]
  intro x y
  subst huv
  simp only [rankOneOp_apply, inner_smul_right, inner_conjLinearIsometryEquiv C _ v]
  ring

private lemma exists_isConjugation_apply_eq {e₁ f₁ : H} (he₁ : ‖e₁‖ = 1) (hf₁ : ‖f₁‖ = 1) :
    ∃ C : H ≃ₗᵢ⋆[ℂ] H, IsConjugation C ∧ C f₁ = e₁ := by
  classical
  let a : ℂ := ⟪e₁, f₁⟫_ℂ
  let z : H := f₁ - a • e₁
  have he₁_self : ⟪e₁, e₁⟫_ℂ = 1 := by simp [he₁]
  have h_orth : ⟪e₁, z⟫_ℂ = 0 := by
    simp [z, a, inner_sub_right, inner_smul_right, he₁]
  have hpyth : ∀ x y : H, ⟪x, y⟫_ℂ = 0 → ‖x + y‖ ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2 := by
    intro x y hxy
    rw [norm_add_sq (𝕜 := ℂ), hxy, map_zero, mul_zero, add_zero]
  have hnorm_sq : ‖a‖ ^ 2 + ‖z‖ ^ 2 = 1 := by
    have h1 : (1 : ℝ) = ‖a • e₁ + z‖ ^ 2 := by
      have hf_eq : a • e₁ + z = f₁ := by simp [z]
      rw [hf_eq, hf₁, one_pow]
    have horth' : ⟪a • e₁, z⟫_ℂ = 0 := by rw [inner_smul_left, h_orth, mul_zero]
    rw [hpyth (a • e₁) z horth', norm_smul, he₁, mul_one] at h1
    exact h1.symm
  by_cases hz : z = 0
  · have hf₁_eq : f₁ = a • e₁ := by simpa [z, sub_eq_zero] using hz
    have ha_norm_sq : ‖a‖ ^ 2 = 1 := by simpa [hz] using hnorm_sq
    have ha_norm : ‖a‖ = 1 := by nlinarith [norm_nonneg a]
    have ha_mul : a * star a = 1 := by
      rw [← starRingEnd_apply, Complex.mul_conj, Complex.normSq_eq_norm_sq, ha_norm_sq,
        Complex.ofReal_one]
    have hs : Orthonormal ℂ ((↑) : ({e₁} : Set H) → H) := by
      refine ⟨fun ⟨x, hx⟩ ↦ ?_, fun ⟨x, hx⟩ ⟨y, hy⟩ hne ↦ ?_⟩
      · change ‖x‖ = 1
        rw [Set.mem_singleton_iff.mp hx, he₁]
      · exact absurd (Subtype.ext ((Set.mem_singleton_iff.mp hx).trans
          (Set.mem_singleton_iff.mp hy).symm)) hne
    obtain ⟨w, b, hsw, hb⟩ := hs.exists_hilbertBasis_extension
    let C₀ : H ≃ₗᵢ⋆[ℂ] H := conjConjugation b.repr.symm (l2CoordConj w)
    have hC₀ : IsConjugation C₀ := (isConjugation_l2CoordConj w).conjConjugation
    have hC₀_e₁ : C₀ e₁ = e₁ := by
      let i₁ : w := ⟨e₁, hsw (Set.mem_singleton e₁)⟩
      have hbi : b i₁ = e₁ := by rw [hb]
      rw [← hbi]
      simp [C₀, b.repr_self]
    refine ⟨{
      toFun := fun x ↦ a • C₀ x
      invFun := fun x ↦ a • C₀ x
      map_add' := fun x y ↦ by rw [map_add, smul_add]
      map_smul' := fun c x ↦ by
        rw [map_smulₛₗ, smul_smul, smul_smul, mul_comm a]
      left_inv := fun x ↦ by
        dsimp only
        rw [map_smulₛₗ, starRingEnd_apply, hC₀.apply_apply x, smul_smul, ha_mul, one_smul]
      right_inv := fun x ↦ by
        dsimp only
        rw [map_smulₛₗ, starRingEnd_apply, hC₀.apply_apply x, smul_smul, ha_mul, one_smul]
      norm_map' := fun x ↦ by
        change ‖a • C₀ x‖ = ‖x‖
        rw [norm_smul, ha_norm, one_mul, C₀.norm_map] }, ?_, ?_⟩
    · intro x
      change a • C₀ (a • C₀ x) = x
      rw [map_smulₛₗ, starRingEnd_apply, hC₀.apply_apply x, smul_smul, ha_mul, one_smul]
    · change a • C₀ f₁ = e₁
      rw [hf₁_eq, map_smulₛₗ, starRingEnd_apply, hC₀_e₁, smul_smul, ha_mul, one_smul]
  · let r : ℝ := ‖z‖
    have hr_pos : 0 < r := norm_pos_iff.mpr hz
    have hr_ne : r ≠ 0 := hr_pos.ne'
    have hrC_ne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr_ne
    let e₂ : H := ((r : ℂ)⁻¹) • z
    have he₂ : ‖e₂‖ = 1 := by
      rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hr_pos.le,
        inv_mul_cancel₀ hr_ne]
    have he₁₂ : ⟪e₁, e₂⟫_ℂ = 0 := by rw [inner_smul_right, h_orth, mul_zero]
    have he₂₁ : ⟪e₂, e₁⟫_ℂ = 0 := by rw [← inner_conj_symm, he₁₂, map_zero]
    have he₂_self : ⟪e₂, e₂⟫_ℂ = 1 := by simp [he₂]
    have hf₁_eq : f₁ = a • e₁ + (r : ℂ) • e₂ := by
      have hrz : (r : ℂ) • e₂ = z := by
        rw [smul_smul, mul_inv_cancel₀ hrC_ne, one_smul]
      rw [hrz]
      simp [z]
    have ha_r_sq : star a * a + (r : ℂ) ^ 2 = 1 := by
      rw [← starRingEnd_apply, Complex.conj_mul']
      exact_mod_cast hnorm_sq
    have hs : Orthonormal ℂ ((↑) : ({e₁, e₂} : Set H) → H) := by
      refine ⟨fun ⟨x, hx⟩ ↦ ?_, fun ⟨x, hx⟩ ⟨y, hy⟩ hne ↦ ?_⟩
      · rcases hx with rfl | rfl
        · exact he₁
        · exact he₂
      · rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
        · exact absurd rfl hne
        · exact he₁₂
        · exact he₂₁
        · exact absurd rfl hne
    obtain ⟨w, b, hsw, hb⟩ := hs.exists_hilbertBasis_extension
    let C₀ : H ≃ₗᵢ⋆[ℂ] H := conjConjugation b.repr.symm (l2CoordConj w)
    have hC₀ : IsConjugation C₀ := (isConjugation_l2CoordConj w).conjConjugation
    have hC₀_e₁ : C₀ e₁ = e₁ := by
      let i₁ : w := ⟨e₁, hsw (Set.mem_insert e₁ _)⟩
      have hbi : b i₁ = e₁ := by rw [hb]
      rw [← hbi]
      simp [C₀, b.repr_self]
    have hC₀_e₂ : C₀ e₂ = e₂ := by
      let i₂ : w := ⟨e₂, hsw (Set.mem_insert_of_mem e₁ (Set.mem_singleton e₂))⟩
      have hbi : b i₂ = e₂ := by rw [hb]
      rw [← hbi]
      simp [C₀, b.repr_self]
    let mkRot : ℂ → H →L[ℂ] H := fun α ↦
      _root_.ContinuousLinearMap.id ℂ H +
        ((α - 1) • (innerSL ℂ e₁ : H →L[ℂ] ℂ) + (r : ℂ) • (innerSL ℂ e₂ : H →L[ℂ] ℂ)).smulRight
          e₁ +
        ((r : ℂ) • (innerSL ℂ e₁ : H →L[ℂ] ℂ) -
          (star α + 1) • (innerSL ℂ e₂ : H →L[ℂ] ℂ)).smulRight e₂
    have hmkRot_apply : ∀ (α : ℂ) (x : H),
        mkRot α x = x + ((α - 1) * ⟪e₁, x⟫_ℂ + (r : ℂ) * ⟪e₂, x⟫_ℂ) • e₁ +
          ((r : ℂ) * ⟪e₁, x⟫_ℂ - (star α + 1) * ⟪e₂, x⟫_ℂ) • e₂ := by
      intro α x
      simp [mkRot]
    let U : H →L[ℂ] H := mkRot a
    let V : H →L[ℂ] H := mkRot (star a)
    have hUV : ∀ x : H, U (V x) = x := by
      intro x
      have h1 : ⟪e₁, V x⟫_ℂ = star a * ⟪e₁, x⟫_ℂ + (r : ℂ) * ⟪e₂, x⟫_ℂ := by
        rw [hmkRot_apply]
        simp only [inner_add_right, inner_smul_right, he₁_self, he₁₂, mul_one, mul_zero, add_zero]
        ring
      have h2 : ⟪e₂, V x⟫_ℂ = (r : ℂ) * ⟪e₁, x⟫_ℂ - a * ⟪e₂, x⟫_ℂ := by
        rw [hmkRot_apply]
        simp only [inner_add_right, inner_smul_right, he₂₁, he₂_self, mul_one, mul_zero,
          star_star]
        ring
      rw [hmkRot_apply a (V x), h1, h2]
      have hsum : V x + ((a - 1) * (star a * ⟪e₁, x⟫_ℂ + (r : ℂ) * ⟪e₂, x⟫_ℂ) +
            (r : ℂ) * ((r : ℂ) * ⟪e₁, x⟫_ℂ - a * ⟪e₂, x⟫_ℂ)) • e₁ +
          ((r : ℂ) * (star a * ⟪e₁, x⟫_ℂ + (r : ℂ) * ⟪e₂, x⟫_ℂ) -
            (star a + 1) * ((r : ℂ) * ⟪e₁, x⟫_ℂ - a * ⟪e₂, x⟫_ℂ)) • e₂ =
          x + ((star a - 1) * ⟪e₁, x⟫_ℂ + (r : ℂ) * ⟪e₂, x⟫_ℂ +
            ((a - 1) * (star a * ⟪e₁, x⟫_ℂ + (r : ℂ) * ⟪e₂, x⟫_ℂ) +
              (r : ℂ) * ((r : ℂ) * ⟪e₁, x⟫_ℂ - a * ⟪e₂, x⟫_ℂ))) • e₁ +
            ((r : ℂ) * ⟪e₁, x⟫_ℂ - (star (star a) + 1) * ⟪e₂, x⟫_ℂ +
            ((r : ℂ) * (star a * ⟪e₁, x⟫_ℂ + (r : ℂ) * ⟪e₂, x⟫_ℂ) -
              (star a + 1) * ((r : ℂ) * ⟪e₁, x⟫_ℂ - a * ⟪e₂, x⟫_ℂ))) • e₂ := by
        rw [hmkRot_apply (star a) x]
        module
      have hc1 : (star a - 1) * ⟪e₁, x⟫_ℂ + (r : ℂ) * ⟪e₂, x⟫_ℂ +
          ((a - 1) * (star a * ⟪e₁, x⟫_ℂ + (r : ℂ) * ⟪e₂, x⟫_ℂ) +
            (r : ℂ) * ((r : ℂ) * ⟪e₁, x⟫_ℂ - a * ⟪e₂, x⟫_ℂ)) = 0 := by
        linear_combination ⟪e₁, x⟫_ℂ * ha_r_sq
      have hc2 : (r : ℂ) * ⟪e₁, x⟫_ℂ - (star (star a) + 1) * ⟪e₂, x⟫_ℂ +
          ((r : ℂ) * (star a * ⟪e₁, x⟫_ℂ + (r : ℂ) * ⟪e₂, x⟫_ℂ) -
            (star a + 1) * ((r : ℂ) * ⟪e₁, x⟫_ℂ - a * ⟪e₂, x⟫_ℂ)) = 0 := by
        rw [star_star]
        linear_combination ⟪e₂, x⟫_ℂ * ha_r_sq
      rw [hsum, hc1, hc2, zero_smul, zero_smul, add_zero, add_zero]
    have hC₀U : ∀ x : H, C₀ (U (C₀ x)) = V x := by
      intro x
      have h1 : star ⟪e₁, C₀ x⟫_ℂ = ⟪e₁, x⟫_ℂ := by
        have hinner : ⟪e₁, C₀ x⟫_ℂ = ⟪x, e₁⟫_ℂ := by
          conv_lhs => rw [← hC₀_e₁, inner_conjLinearIsometryEquiv]
        rw [hinner, ← inner_conj_symm, starRingEnd_apply, star_star]
      have h2 : star ⟪e₂, C₀ x⟫_ℂ = ⟪e₂, x⟫_ℂ := by
        have hinner : ⟪e₂, C₀ x⟫_ℂ = ⟪x, e₂⟫_ℂ := by
          conv_lhs => rw [← hC₀_e₂, inner_conjLinearIsometryEquiv]
        rw [hinner, ← inner_conj_symm, starRingEnd_apply, star_star]
      have hr_star : star (r : ℂ) = (r : ℂ) := by
        rw [← starRingEnd_apply, Complex.conj_ofReal]
      rw [hmkRot_apply a (C₀ x), map_add, map_add, hC₀.apply_apply x,
        map_smulₛₗ, map_smulₛₗ, hC₀_e₁, hC₀_e₂, starRingEnd_apply, starRingEnd_apply]
      simp only [star_add, star_sub, star_mul, star_one, hr_star, h1, h2]
      rw [hmkRot_apply (star a) x]
      have hA : ⟪e₁, x⟫_ℂ * (star a - 1) + ⟪e₂, x⟫_ℂ * (r : ℂ) =
          (star a - 1) * ⟪e₁, x⟫_ℂ + (r : ℂ) * ⟪e₂, x⟫_ℂ := by ring
      have hB : ⟪e₁, x⟫_ℂ * (r : ℂ) - ⟪e₂, x⟫_ℂ * (star (star a) + 1) =
          (r : ℂ) * ⟪e₁, x⟫_ℂ - (star (star a) + 1) * ⟪e₂, x⟫_ℂ := by ring
      rw [hA, hB]
    have hU_norm : ∀ x : H, ‖U x‖ = ‖x‖ := by
      intro x
      refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
      have hr_star : star (r : ℂ) = (r : ℂ) := by
        rw [← starRingEnd_apply, Complex.conj_ofReal]
      have hinner : ⟪U x, U x⟫_ℂ = ⟪x, x⟫_ℂ := by
        have hx1 : ⟪x, e₁⟫_ℂ = star ⟪e₁, x⟫_ℂ := by rw [← inner_conj_symm, starRingEnd_apply]
        have hx2 : ⟪x, e₂⟫_ℂ = star ⟪e₂, x⟫_ℂ := by rw [← inner_conj_symm, starRingEnd_apply]
        rw [hmkRot_apply a x]
        simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
          he₁_self, he₂_self, he₁₂, he₂₁, hx1, hx2, starRingEnd_apply,
          star_add, star_sub, star_mul, star_one, star_star, hr_star]
        linear_combination (star ⟪e₁, x⟫_ℂ * ⟪e₁, x⟫_ℂ + star ⟪e₂, x⟫_ℂ * ⟪e₂, x⟫_ℂ) * ha_r_sq
      rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at hinner
      exact_mod_cast hinner
    refine ⟨{
      toFun := fun x ↦ U (C₀ x)
      invFun := fun x ↦ U (C₀ x)
      map_add' := fun x y ↦ by rw [map_add, map_add]
      map_smul' := fun c x ↦ by rw [map_smulₛₗ, map_smul]
      left_inv := fun x ↦ by dsimp only; rw [hC₀U, hUV]
      right_inv := fun x ↦ by dsimp only; rw [hC₀U, hUV]
      norm_map' := fun x ↦ (hU_norm (C₀ x)).trans (C₀.norm_map x) }, ?_, ?_⟩
    · intro x
      change U (C₀ (U (C₀ x))) = x
      rw [hC₀U, hUV]
    · change U (C₀ f₁) = e₁
      have hC₀f₁ : C₀ f₁ = star a • e₁ + (r : ℂ) • e₂ := by
        rw [hf₁_eq, map_add, map_smulₛₗ, map_smulₛₗ, hC₀_e₁, hC₀_e₂, starRingEnd_apply,
          Complex.star_def, Complex.conj_ofReal]
      have hUe₁ : U e₁ = a • e₁ + (r : ℂ) • e₂ := by
        rw [hmkRot_apply a e₁, he₁_self, he₂₁]
        simp only [mul_one, mul_zero, add_zero, sub_zero]
        module
      have hUe₂ : U e₂ = (r : ℂ) • e₁ - star a • e₂ := by
        rw [hmkRot_apply a e₂, he₁₂, he₂_self]
        simp only [mul_zero, zero_add, mul_one]
        module
      rw [hC₀f₁, map_add, map_smul, map_smul, hUe₁, hUe₂]
      have hcomb : star a • (a • e₁ + (r : ℂ) • e₂) + (r : ℂ) • ((r : ℂ) • e₁ - star a • e₂) =
          (star a * a + (r : ℂ) ^ 2) • e₁ := by
        module
      rw [hcomb, ha_r_sq, one_smul]

/-- Every rank-one operator `rankOneOp u v` on a complete complex Hilbert space is complex
symmetric. -/
theorem isComplexSymmetric_rankOneOp (u v : H) :
    IsComplexSymmetric (rankOneOp u v) := by
  by_cases hu : u = 0
  · subst hu
    simpa using (isComplexSymmetric_zero (H := H))
  by_cases hv : v = 0
  · subst hv
    simpa using (isComplexSymmetric_zero (H := H))
  have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  let e₁ : H := ((‖u‖ : ℂ)⁻¹) • u
  let f₁ : H := ((‖v‖ : ℂ)⁻¹) • v
  have he₁ : ‖e₁‖ = 1 := by
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hu_pos.le,
      inv_mul_cancel₀ hu_pos.ne']
  have hf₁ : ‖f₁‖ = 1 := by
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hv_pos.le,
      inv_mul_cancel₀ hv_pos.ne']
  obtain ⟨C, hC, hCf₁⟩ := exists_isConjugation_apply_eq he₁ hf₁
  have hv_eq : v = (‖v‖ : ℂ) • f₁ := by
    rw [smul_smul, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hv_pos.ne'), one_smul]
  have hu_eq : u = ((‖u‖ * ‖v‖⁻¹ : ℝ) : ℂ) • C v := by
    have hCv : C v = (‖v‖ : ℂ) • e₁ := by
      conv_lhs => rw [hv_eq]
      rw [map_smulₛₗ, hCf₁, starRingEnd_apply, Complex.star_def, Complex.conj_ofReal]
    rw [hCv, smul_smul]
    push_cast
    rw [mul_assoc, inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hv_pos.ne'), mul_one,
      smul_smul, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hu_pos.ne'), one_smul]
  exact ⟨C, hC, isCSymmetric_rankOneOp_of_eq_smul hC hu_eq⟩

/-- For nonzero vectors `u, v : H`, the rank-one operator `rankOneOp u v` is normal if and only
if `u = c • v` for some scalar `c : ℂ`. -/
theorem isStarNormal_rankOneOp_iff (u v : H) (hu : u ≠ 0) (hv : v ≠ 0) :
    IsStarNormal (rankOneOp u v) ↔ ∃ c : ℂ, u = c • v := by
  constructor
  · intro hN
    have hcomm : (rankOneOp v u) (rankOneOp u v v) = (rankOneOp u v) (rankOneOp v u v) := by
      have h := hN.star_comm_self.eq
      rw [_root_.ContinuousLinearMap.star_eq_adjoint, adjoint_rankOneOp] at h
      exact DFunLike.congr_fun h v
    simp only [rankOneOp_apply, inner_smul_right] at hcomm
    have hvv : ⟪v, v⟫_ℂ ≠ 0 := inner_self_ne_zero.mpr hv
    have huu : ⟪u, u⟫_ℂ ≠ 0 := inner_self_ne_zero.mpr hu
    have huv : ⟪u, v⟫_ℂ ≠ 0 := by
      intro h0
      rw [h0, zero_mul, zero_smul] at hcomm
      rcases smul_eq_zero.mp hcomm with hmul | hv0
      · rcases mul_eq_zero.mp hmul with h1 | h2
        · exact hvv h1
        · exact huu h2
      · exact hv hv0
    refine ⟨(⟪u, v⟫_ℂ * ⟪v, v⟫_ℂ)⁻¹ * (⟪v, v⟫_ℂ * ⟪u, u⟫_ℂ), ?_⟩
    rw [← smul_smul, hcomm, smul_smul,
      inv_mul_cancel₀ (mul_ne_zero huv hvv), one_smul]
  · rintro ⟨c, rfl⟩
    have hsa : IsSelfAdjoint (rankOneOp v v) := by
      simpa using isSelfAdjoint_rankOneOp_smul_self v (c := 1) (star_one ℂ)
    have : IsStarNormal (rankOneOp v v) := hsa.isStarNormal
    rw [rankOneOp_smul_left]
    exact IsStarNormal.smul c (rankOneOp v v)

end RankOneHilbert

end PaperLib.ContinuousLinearMap
