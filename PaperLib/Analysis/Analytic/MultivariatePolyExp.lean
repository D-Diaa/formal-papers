module

public import PaperLib.Analysis.Analytic.MultivariateLeibniz
public import TauCeti.Algebra.MvPolynomial.HasseDeriv.Basic

import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Analysis.Calculus.Deriv.Abs

/-!
# Multivariate Leibniz Calculus, Polynomials, and Exponentials

This module develops multivariate coordinate differentiation (`partialDerivVec`) for products,
multivariate complex polynomials, and complex exponential plane waves over `ℝ`, `ℂ`, and general
`[NontriviallyNormedField 𝕜]` / `[IsRCLikeNormedField 𝕜]` coordinate spaces under standard Lean
axioms:

- Smoothness preservation (`ContDiffAt.partialDerivVec_of_le`, `ContDiffAt.partialDerivVec_add`,
  `ContDiffAt.partialDerivVec_top`, `ContDiff.partialDerivVec_of_le`,
  `ContDiff.partialDerivVec_top`), multi-index additivity (`MultiIndex.partialDerivVec_add_index`),
  and constant left/right multiplication (`MultiIndex.partialDerivVec_const_mul`,
  `MultiIndex.partialDerivVec_mul_const`).
- The multidimensional Leibniz rule (`MultiIndex.partialDerivVec_mul_alg`,
  `MultiIndex.partialDerivVec_fun_mul`) over any commutative normed algebra
  `[NormedCommRing 𝔸] [NormedAlgebra 𝕜 𝔸]`:
  `partialDerivVec 𝕜 α (f * g) x = ∑ β ∈ MultiIndex.iicFinset α, (α.choose β : 𝔸) * ...`.
- Coordinate evaluation `MvPolynomial.polyEvalFun` of `MvPolynomial (Fin d) ℂ` on `Fin d → 𝕜`,
  its `@[simp]` algebra, $C^\omega$-smoothness (`MvPolynomial.contDiff_polyEvalFun`), injectivity
  (`MvPolynomial.polyEvalFun_injective`), and exact differentiation in terms of
  `MvPolynomial.hasseDeriv` (`MvPolynomial.partialDerivVec_polyEvalFun`,
  `MvPolynomial.partialDerivVec_polyEvalFun_monomial`).
- The complex exponential plane wave `Complex.expDot x₀ 𝕜 x = exp (I * ∑ j, x₀ j * x j)`, its
  nonvanishing and smoothness (`Complex.expDot_ne_zero`, `Complex.expDot_zero`,
  `Complex.contDiff_expDot`), exact differentiation (`Complex.partialDerivVec_expDot`), and
  combined polynomial-exponential differentiation
  (`Complex.partialDerivVec_expDot_mul_polyEvalFun`).
- Concrete non-vacuity and regularity-sharpness witnesses on `Fin 2 → ℝ` and `Fin 2 → ℂ`.

## Main declarations

- `ContDiffAt.partialDerivVec_of_le`, `ContDiffAt.partialDerivVec_add`,
  `ContDiffAt.partialDerivVec_top`, `ContDiff.partialDerivVec_of_le`,
  `ContDiff.partialDerivVec_top`
- `MultiIndex.partialDerivVec_sub`, `MultiIndex.partialDerivVec_add_index`,
  `MultiIndex.partialDerivVec_const_mul`, `MultiIndex.partialDerivVec_mul_const`,
  `MultiIndex.partialDerivVec_mul_alg`, `MultiIndex.partialDerivVec_fun_mul`
- `MvPolynomial.polyEvalFun`, `MvPolynomial.polyEvalFun_def`, `MvPolynomial.contDiff_polyEvalFun`,
  `MvPolynomial.polyEvalFun_injective`, `MvPolynomial.fderiv_polyEvalFun_single`,
  `MvPolynomial.partialDerivVec_polyEvalFun`, `MvPolynomial.partialDerivVec_polyEvalFun_monomial`,
  `MvPolynomial.partialDerivVec_polyEvalFun_monomial_equiv`
- `Complex.expDot`, `Complex.expDot_def`, `Complex.expDot_ne_zero`, `Complex.expDot_zero`,
  `Complex.expDot_zero_left`, `Complex.expDot_add`, `Complex.contDiff_expDot`,
  `Complex.fderiv_expDot_single`, `Complex.partialDerivVec_expDot`,
  `Complex.partialDerivVec_expDot_mul_polyEvalFun`
- `MultiIndex.leibniz_mul_coords_real`, `MultiIndex.leibniz_mul_coords_complex`,
  `MultiIndex.exists_not_leibniz_of_not_contDiffAt_real`,
  `Complex.partialDerivVec_expDot_witness_real`, `Complex.partialDerivVec_expDot_witness_complex`,
  `Complex.partialDerivVec_expDot_mul_poly_witness_complex`
-/

@[expose] public section

open Filter Finset Function Topology

/-! ### Section 1: Smoothness Preservation, Index Additivity, and Leibniz Rule -/

section SmoothnessPreservation

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] {d : ℕ}

/-- Taking a multi-index coordinate partial derivative `partialDerivVec 𝕜 α` preserves
`ContDiffAt` regularity, lowering smoothness order by `α.degree`. -/
theorem ContDiffAt.partialDerivVec_of_le {f : (Fin d → 𝕜) → E} {x : Fin d → 𝕜}
    {α : MultiIndex d} {m n : WithTop ℕ∞} (hf : ContDiffAt 𝕜 n f x)
    (hmn : m + α.degree ≤ n) :
    ContDiffAt 𝕜 m (partialDerivVec 𝕜 α f) x := by
  have heq : partialDerivVec 𝕜 α f =
      (ContinuousMultilinearMap.apply 𝕜 (fun _ : Fin α.degree ↦ Fin d → 𝕜) E
        fun k ↦ Pi.single (α.coordFun k) 1) ∘ iteratedFDeriv 𝕜 α.degree f := by
    funext y
    exact partialDerivVec_def 𝕜 α f y
  rw [heq]
  exact (hf.iteratedFDeriv_right hmn).continuousLinearMap_comp _

/-- Taking a multi-index coordinate partial derivative `partialDerivVec 𝕜 α` maps
`C^{|α| + m}` germs at `x` to `C^m` germs at `x`. -/
theorem ContDiffAt.partialDerivVec_add {f : (Fin d → 𝕜) → E} {x : Fin d → 𝕜}
    {α : MultiIndex d} {m : ℕ}
    (hf : ContDiffAt 𝕜 ((α.degree + m : ℕ) : WithTop ℕ∞) f x) :
    ContDiffAt 𝕜 m (partialDerivVec 𝕜 α f) x :=
  hf.partialDerivVec_of_le (by norm_cast; omega)

/-- Taking a multi-index coordinate partial derivative `partialDerivVec 𝕜 α` preserves
analytic (`C^ω`, i.e. `⊤`) regularity at `x`. -/
theorem ContDiffAt.partialDerivVec_top {f : (Fin d → 𝕜) → E} {x : Fin d → 𝕜}
    (hf : ContDiffAt 𝕜 ⊤ f x) (α : MultiIndex d) :
    ContDiffAt 𝕜 ⊤ (partialDerivVec 𝕜 α f) x :=
  hf.partialDerivVec_of_le (m := ⊤) le_top

/-- Global smoothness preservation for `partialDerivVec` under `m + α.degree ≤ n`. -/
theorem ContDiff.partialDerivVec_of_le {f : (Fin d → 𝕜) → E}
    {α : MultiIndex d} {m n : WithTop ℕ∞} (hf : ContDiff 𝕜 n f)
    (hmn : m + α.degree ≤ n) :
    ContDiff 𝕜 m (partialDerivVec 𝕜 α f) :=
  contDiff_iff_contDiffAt.mpr fun _ ↦ hf.contDiffAt.partialDerivVec_of_le hmn

/-- Global preservation of `ContDiff 𝕜 ⊤` under `partialDerivVec`. -/
theorem ContDiff.partialDerivVec_top {f : (Fin d → 𝕜) → E}
    (hf : ContDiff 𝕜 ⊤ f) (α : MultiIndex d) :
    ContDiff 𝕜 ⊤ (partialDerivVec 𝕜 α f) :=
  hf.partialDerivVec_of_le (m := ⊤) le_top

end SmoothnessPreservation

namespace MultiIndex

section AddIndex

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] {d : ℕ}

/-- Subtraction commutes with `partialDerivVec` at points of `ContDiffAt 𝕜 α.degree`. -/
theorem partialDerivVec_sub {f g : (Fin d → 𝕜) → E} {x : Fin d → 𝕜} {α : MultiIndex d}
    (hf : ContDiffAt 𝕜 α.degree f x) (hg : ContDiffAt 𝕜 α.degree g x) :
    partialDerivVec 𝕜 α (f - g) x =
      partialDerivVec 𝕜 α f x - partialDerivVec 𝕜 α g x := by
  have hg' : ContDiffAt 𝕜 α.degree (-g) x := hg.neg
  rw [sub_eq_add_neg, partialDerivVec_add hf hg', partialDerivVec_neg, ← sub_eq_add_neg]

private lemma exists_coord_ne_zero_of_degree_succ {d n : ℕ} {α : MultiIndex d}
    (hdeg : α.degree = n + 1) :
    ∃ i : Fin d, α i ≠ 0 := by
  by_contra! hzero
  have hα : α = 0 := funext hzero
  rw [hα, MultiIndex.degree_zero] at hdeg
  omega

private lemma single_add_sub_single_eq {d : ℕ} {α : MultiIndex d} {i : Fin d}
    (hi : α i ≠ 0) :
    Pi.single i 1 + (α - Pi.single i 1) = α := by
  ext j
  rcases eq_or_ne j i with rfl | hji
  · simp only [Pi.add_apply, Pi.sub_apply, Pi.single_eq_same]
    omega
  · simp [hji]

private lemma degree_sub_single_of_ne_zero {d n : ℕ} {α : MultiIndex d} {i : Fin d}
    (hdeg : α.degree = n + 1) (hi : α i ≠ 0) :
    (α - Pi.single i 1).degree = n := by
  have hsum := congrArg MultiIndex.degree (single_add_sub_single_eq hi)
  rw [MultiIndex.degree_add, MultiIndex.degree_single, hdeg] at hsum
  omega

private lemma partialDerivVec_add_index_aux [IsRCLikeNormedField 𝕜] {f : (Fin d → 𝕜) → E}
    (β : MultiIndex d) :
    ∀ (n : ℕ) {α : MultiIndex d} {x : Fin d → 𝕜}, α.degree = n →
      ContDiffAt 𝕜 (α.degree + β.degree : ℕ) f x →
      partialDerivVec 𝕜 (α + β) f x =
        partialDerivVec 𝕜 α (partialDerivVec 𝕜 β f) x
  | 0, α, x, hdeg, _ => by
    have hα : α = 0 := MultiIndex.eq_zero_of_degree_eq_zero hdeg
    subst hα
    rw [zero_add, partialDerivVec_zero]
  | n + 1, α, x, hdeg, hf => by
    obtain ⟨i, hi⟩ := exists_coord_ne_zero_of_degree_succ hdeg
    let α' : MultiIndex d := α - Pi.single i 1
    have hα_eq : Pi.single i 1 + α' = α := single_add_sub_single_eq hi
    have hα'_deg : α'.degree = n := degree_sub_single_of_ne_zero hdeg hi
    have hadd_eq : Pi.single i 1 + (α' + β) = α + β := by
      rw [← add_assoc, hα_eq]
    have hdeg1 : (α' + β).degree + 1 = α.degree + β.degree := by
      rw [MultiIndex.degree_add, hα'_deg, hdeg]
      ring
    have hf1 : ContDiffAt 𝕜 ((α' + β).degree + 1 : ℕ) f x := by
      rw [hdeg1]
      exact hf
    have h_lhs : partialDerivVec 𝕜 (α + β) f x =
        fderiv 𝕜 (partialDerivVec 𝕜 (α' + β) f) x (Pi.single i 1) := by
      rw [← hadd_eq]
      exact partialDerivVec_single_add i (α' + β) hf1
    have hne : ((α.degree + β.degree : ℕ) : WithTop ℕ∞) ≠ ↑(⊤ : ℕ∞) := by
      rw [← WithTop.coe_natCast]
      exact mt WithTop.coe_eq_coe.mp (ENat.natCast_ne_top _)
    have hev : partialDerivVec 𝕜 (α' + β) f =ᶠ[𝓝 x]
        partialDerivVec 𝕜 α' (partialDerivVec 𝕜 β f) := by
      filter_upwards [hf.eventually hne] with y hy
      have hy' : ContDiffAt 𝕜 (α'.degree + β.degree : ℕ) f y :=
        hy.of_le (by norm_cast; omega)
      exact partialDerivVec_add_index_aux β n hα'_deg hy'
    have h_fderiv : fderiv 𝕜 (partialDerivVec 𝕜 (α' + β) f) x (Pi.single i 1) =
        fderiv 𝕜 (partialDerivVec 𝕜 α' (partialDerivVec 𝕜 β f)) x (Pi.single i 1) := by
      rw [Filter.EventuallyEq.fderiv_eq hev]
    have hg : ContDiffAt 𝕜 (α'.degree + 1 : ℕ) (partialDerivVec 𝕜 β f) x := by
      refine hf.partialDerivVec_of_le ?_
      norm_cast
      omega
    have h_rhs : fderiv 𝕜 (partialDerivVec 𝕜 α' (partialDerivVec 𝕜 β f)) x (Pi.single i 1) =
        partialDerivVec 𝕜 α (partialDerivVec 𝕜 β f) x := by
      rw [← partialDerivVec_single_add i α' hg, hα_eq]
    rw [h_lhs, h_fderiv, h_rhs]

/-- Multi-index additivity of coordinate partial derivatives: over `ℝ` or `ℂ`,
`∂^(α + β) f = ∂^α (∂^β f)` whenever `f` is `C^{|α| + |β|}` at `x`. -/
theorem partialDerivVec_add_index [IsRCLikeNormedField 𝕜] {f : (Fin d → 𝕜) → E}
    {x : Fin d → 𝕜} (α β : MultiIndex d)
    (hf : ContDiffAt 𝕜 (α.degree + β.degree : ℕ) f x) :
    partialDerivVec 𝕜 (α + β) f x =
      partialDerivVec 𝕜 α (partialDerivVec 𝕜 β f) x :=
  partialDerivVec_add_index_aux β α.degree rfl hf

end AddIndex

section ConstMul

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {𝔸 : Type*} [NormedRing 𝔸]
  [NormedAlgebra 𝕜 𝔸] {d : ℕ}

/-- Constant left multiplication commutes with `partialDerivVec` at points of
`ContDiffAt 𝕜 α.degree`. -/
theorem partialDerivVec_const_mul {f : (Fin d → 𝕜) → 𝔸} {x : Fin d → 𝕜}
    {α : MultiIndex d} (c : 𝔸) (hf : ContDiffAt 𝕜 α.degree f x) :
    partialDerivVec 𝕜 α (fun y ↦ c * f y) x = c * partialDerivVec 𝕜 α f x := by
  let L : 𝔸 →L[𝕜] 𝔸 := ContinuousLinearMap.mul 𝕜 𝔸 c
  have hcomp : (fun y ↦ c * f y) = L ∘ f := rfl
  rw [partialDerivVec_def, partialDerivVec_def, hcomp, L.iteratedFDeriv_comp_left hf le_rfl]
  rfl

/-- Constant right multiplication commutes with `partialDerivVec` at points of
`ContDiffAt 𝕜 α.degree`. -/
theorem partialDerivVec_mul_const {f : (Fin d → 𝕜) → 𝔸} {x : Fin d → 𝕜}
    {α : MultiIndex d} (hf : ContDiffAt 𝕜 α.degree f x) (c : 𝔸) :
    partialDerivVec 𝕜 α (fun y ↦ f y * c) x = partialDerivVec 𝕜 α f x * c := by
  let L : 𝔸 →L[𝕜] 𝔸 := (ContinuousLinearMap.mul 𝕜 𝔸).flip c
  have hcomp : (fun y ↦ f y * c) = L ∘ f := rfl
  rw [partialDerivVec_def, partialDerivVec_def, hcomp, L.iteratedFDeriv_comp_left hf le_rfl]
  rfl

end ConstMul

section Leibniz

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [IsRCLikeNormedField 𝕜]
  {𝔸 : Type*} [NormedCommRing 𝔸] [NormedAlgebra 𝕜 𝔸] {d : ℕ}

private lemma multiIndex_choose_single_add {d : ℕ} (i : Fin d) (α' γ : MultiIndex d) :
    MultiIndex.choose (Pi.single i 1 + α') γ =
      α'.choose γ + if γ i = 0 then 0 else α'.choose (γ - Pi.single i 1) := by
  rw [MultiIndex.choose_eq_mul_prod_erase (Pi.single i 1 + α') γ i,
    MultiIndex.choose_eq_mul_prod_erase α' γ i]
  have hprod :
      ∏ j ∈ Finset.univ.erase i, Nat.choose ((Pi.single i 1 + α' : MultiIndex d) j) (γ j) =
        ∏ j ∈ Finset.univ.erase i, Nat.choose (α' j) (γ j) :=
    Finset.prod_congr rfl fun j hj ↦ by
      rw [Pi.add_apply, Pi.single_eq_of_ne (Finset.ne_of_mem_erase hj), zero_add]
  rw [hprod]
  by_cases hγi : γ i = 0
  · simp [hγi]
  · rw [ite_eq_right (fun h ↦ absurd h hγi),
      MultiIndex.choose_eq_mul_prod_erase α' (γ - Pi.single i 1) i]
    have hprod2 : ∏ j ∈ Finset.univ.erase i,
        Nat.choose (α' j) ((γ - Pi.single i 1 : MultiIndex d) j) =
        ∏ j ∈ Finset.univ.erase i, Nat.choose (α' j) (γ j) :=
      Finset.prod_congr rfl fun j hj ↦ by
        rw [Pi.sub_apply, Pi.single_eq_of_ne (Finset.ne_of_mem_erase hj), Nat.sub_zero]
    rw [hprod2, ← add_mul]
    congr 1
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_one_of_ne_zero hγi
    simp only [Pi.add_apply, Pi.sub_apply, Pi.single_eq_same, hk, Nat.add_sub_cancel]
    rw [add_comm 1 (α' i), Nat.choose_succ_succ', add_comm]

private lemma sum_leibniz_step {d : ℕ} {𝔸 : Type*} [CommRing 𝔸] (i : Fin d)
    (α' : MultiIndex d) (F G : MultiIndex d → 𝔸) :
    (∑ β ∈ MultiIndex.iicFinset α',
      (α'.choose β : 𝔸) * (F β * G (Pi.single i 1 + α' - β) +
        F (Pi.single i 1 + β) * G (α' - β))) =
      ∑ γ ∈ MultiIndex.iicFinset (Pi.single i 1 + α'),
        (MultiIndex.choose (Pi.single i 1 + α') γ : 𝔸) * (F γ * G (Pi.single i 1 + α' - γ)) := by
  classical
  let α : MultiIndex d := Pi.single i 1 + α'
  have hsub : MultiIndex.iicFinset α' ⊆ MultiIndex.iicFinset α := by
    intro β hβ
    rw [MultiIndex.mem_iicFinset_iff] at hβ ⊢
    exact hβ.trans le_add_self
  have hsum1 :
      ∑ β ∈ MultiIndex.iicFinset α', (α'.choose β : 𝔸) * (F β * G (α - β)) =
        ∑ γ ∈ MultiIndex.iicFinset α, (α'.choose γ : 𝔸) * (F γ * G (α - γ)) := by
    refine Finset.sum_subset hsub fun γ _ hnot ↦ ?_
    rw [MultiIndex.mem_iicFinset_iff] at hnot
    rw [MultiIndex.choose_eq_zero_of_not_le hnot, Nat.cast_zero, zero_mul]
  have hsum2 :
      ∑ β ∈ MultiIndex.iicFinset α', (α'.choose β : 𝔸) * (F (Pi.single i 1 + β) * G (α' - β)) =
        ∑ γ ∈ MultiIndex.iicFinset α,
          ((if γ i = 0 then 0 else α'.choose (γ - Pi.single i 1) : ℕ) : 𝔸) *
            (F γ * G (α - γ)) := by
    let T := (MultiIndex.iicFinset α).filter fun γ : MultiIndex d ↦ γ i ≠ 0
    have hT_sub : T ⊆ MultiIndex.iicFinset α := Finset.filter_subset _ _
    have hbij :
        ∑ β ∈ MultiIndex.iicFinset α',
          (α'.choose β : 𝔸) * (F (Pi.single i 1 + β) * G (α' - β)) =
          ∑ γ ∈ T, (α'.choose (γ - Pi.single i 1) : 𝔸) * (F γ * G (α - γ)) := by
      refine Finset.sum_bij (fun β _ ↦ Pi.single i 1 + β) ?_ ?_ ?_ ?_
      · intro β hβ
        rw [MultiIndex.mem_iicFinset_iff] at hβ
        simp only [T, Finset.mem_filter, MultiIndex.mem_iicFinset_iff]
        refine ⟨add_le_add le_rfl hβ, ?_⟩
        simp
      · intro β₁ _ β₂ _ h
        exact add_left_cancel h
      · intro γ hγ
        simp only [T, Finset.mem_filter, MultiIndex.mem_iicFinset_iff] at hγ
        refine ⟨γ - Pi.single i 1, MultiIndex.mem_iicFinset_iff.mpr fun j ↦ ?_,
          single_add_sub_single_eq hγ.2⟩
        have hj := hγ.1 j
        rcases eq_or_ne j i with rfl | hji
        · simp only [Pi.sub_apply, Pi.single_eq_same, α, Pi.add_apply] at hj ⊢
          omega
        · simpa [α, hji] using hj
      · intro β _
        have hsub_eq : Pi.single i 1 + β - Pi.single i 1 = β := by
          ext j
          simp [Pi.sub_apply, Pi.add_apply]
        have hdiff_eq : α - (Pi.single i 1 + β) = α' - β := by
          ext j
          simp only [α, Pi.sub_apply, Pi.add_apply]
          omega
        rw [hsub_eq, hdiff_eq]
    rw [hbij]
    calc
      ∑ γ ∈ T, (α'.choose (γ - Pi.single i 1) : 𝔸) * (F γ * G (α - γ))
          = ∑ γ ∈ T, ((if γ i = 0 then 0 else α'.choose (γ - Pi.single i 1) : ℕ) : 𝔸) *
              (F γ * G (α - γ)) := by
            refine Finset.sum_congr rfl fun γ hγ ↦ ?_
            have hne : γ i ≠ 0 := (Finset.mem_filter.mp hγ).2
            simp [hne]
      _ = ∑ γ ∈ MultiIndex.iicFinset α,
            ((if γ i = 0 then 0 else α'.choose (γ - Pi.single i 1) : ℕ) : 𝔸) *
              (F γ * G (α - γ)) := by
            refine Finset.sum_subset hT_sub fun γ hγ hnotT ↦ ?_
            have hzero : γ i = 0 := by
              by_contra hne
              exact hnotT (Finset.mem_filter.mpr ⟨hγ, hne⟩)
            simp [hzero]
  change (∑ β ∈ MultiIndex.iicFinset α',
      (α'.choose β : 𝔸) * (F β * G (α - β) + F (Pi.single i 1 + β) * G (α' - β))) = _
  simp_rw [mul_add, Finset.sum_add_distrib]
  rw [hsum1, hsum2, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun γ _ ↦ ?_
  rw [← add_mul, ← Nat.cast_add, ← multiIndex_choose_single_add]

private lemma partialDerivVec_mul_aux {f g : (Fin d → 𝕜) → 𝔸} :
    ∀ (n : ℕ) {α : MultiIndex d} {x : Fin d → 𝕜}, α.degree = n →
      ContDiffAt 𝕜 α.degree f x → ContDiffAt 𝕜 α.degree g x →
      partialDerivVec 𝕜 α (f * g) x =
        ∑ β ∈ MultiIndex.iicFinset α,
          (α.choose β : 𝔸) * (partialDerivVec 𝕜 β f x * partialDerivVec 𝕜 (α - β) g x)
  | 0, α, x, hdeg, _, _ => by
    have hα : α = 0 := MultiIndex.eq_zero_of_degree_eq_zero hdeg
    subst hα
    simp only [MultiIndex.iicFinset_zero, Finset.sum_singleton, MultiIndex.choose_self,
      Nat.cast_one, one_mul, partialDerivVec_zero]
    rw [show (0 : MultiIndex d) - 0 = 0 from rfl, partialDerivVec_zero, Pi.mul_apply]
  | n + 1, α, x, hdeg, hf, hg => by
    obtain ⟨i, hi⟩ := exists_coord_ne_zero_of_degree_succ hdeg
    let α' : MultiIndex d := α - Pi.single i 1
    have hα_eq : Pi.single i 1 + α' = α := single_add_sub_single_eq hi
    have hα'_deg : α'.degree = n := degree_sub_single_of_ne_zero hdeg hi
    have hfg_cd : ContDiffAt 𝕜 (α'.degree + 1 : ℕ) (f * g) x := by
      rw [← hα'_deg] at hdeg
      rw [← hdeg]
      exact hf.mul hg
    have h_lhs : partialDerivVec 𝕜 α (f * g) x =
        fderiv 𝕜 (partialDerivVec 𝕜 α' (f * g)) x (Pi.single i 1) := by
      rw [← hα_eq]
      exact partialDerivVec_single_add i α' hfg_cd
    have hne : (α.degree : WithTop ℕ∞) ≠ ↑(⊤ : ℕ∞) := by
      rw [← WithTop.coe_natCast]
      exact mt WithTop.coe_eq_coe.mp (ENat.natCast_ne_top _)
    have hev : partialDerivVec 𝕜 α' (f * g) =ᶠ[𝓝 x]
        fun y ↦ ∑ β ∈ MultiIndex.iicFinset α',
          (α'.choose β : 𝔸) * (partialDerivVec 𝕜 β f y * partialDerivVec 𝕜 (α' - β) g y) := by
      filter_upwards [hf.eventually hne, hg.eventually hne] with y hyf hyg
      have hyf' : ContDiffAt 𝕜 α'.degree f y := hyf.of_le (by norm_cast; omega)
      have hyg' : ContDiffAt 𝕜 α'.degree g y := hyg.of_le (by norm_cast; omega)
      exact partialDerivVec_mul_aux n hα'_deg hyf' hyg'
    have h_fderiv_sum :
        fderiv 𝕜 (partialDerivVec 𝕜 α' (f * g)) x (Pi.single i 1) =
          ∑ β ∈ MultiIndex.iicFinset α', (α'.choose β : 𝔸) *
            (partialDerivVec 𝕜 β f x *
                fderiv 𝕜 (partialDerivVec 𝕜 (α' - β) g) x (Pi.single i 1) +
              partialDerivVec 𝕜 (α' - β) g x *
                fderiv 𝕜 (partialDerivVec 𝕜 β f) x (Pi.single i 1)) := by
      rw [Filter.EventuallyEq.fderiv_eq hev]
      have hdiff_term (β : MultiIndex d) (hβ : β ∈ MultiIndex.iicFinset α') :
          DifferentiableAt 𝕜 (fun y ↦ (α'.choose β : 𝔸) *
            (partialDerivVec 𝕜 β f y * partialDerivVec 𝕜 (α' - β) g y)) x := by
        have hβle : β ≤ α' := MultiIndex.mem_iicFinset_iff.mp hβ
        have hβ_deg : β.degree + 1 ≤ α.degree := by
          have hsub_deg : β.degree ≤ α'.degree :=
            Finset.sum_le_sum fun j _ ↦ hβle j
          omega
        have hsub_deg : (α' - β).degree + 1 ≤ α.degree := by
          rw [MultiIndex.degree_sub hβle]
          omega
        have hbf : ContDiffAt 𝕜 1 (partialDerivVec 𝕜 β f) x :=
          hf.partialDerivVec_of_le (by norm_cast; omega)
        have hbg : ContDiffAt 𝕜 1 (partialDerivVec 𝕜 (α' - β) g) x :=
          hg.partialDerivVec_of_le (by norm_cast; omega)
        exact ((hbf.differentiableAt one_ne_zero).mul
          (hbg.differentiableAt one_ne_zero)).const_mul _
      rw [fderiv_fun_sum hdiff_term]
      simp only [FunLike.coe_sum, Finset.sum_apply]
      refine Finset.sum_congr rfl fun β hβ ↦ ?_
      have hβle : β ≤ α' := MultiIndex.mem_iicFinset_iff.mp hβ
      have hβ_deg : β.degree + 1 ≤ α.degree := by
        have : β.degree ≤ α'.degree := Finset.sum_le_sum fun j _ ↦ hβle j
        omega
      have hsub_deg : (α' - β).degree + 1 ≤ α.degree := by
        rw [MultiIndex.degree_sub hβle]
        omega
      have hbf : DifferentiableAt 𝕜 (partialDerivVec 𝕜 β f) x :=
        (hf.partialDerivVec_of_le (by norm_cast; omega) : ContDiffAt 𝕜 1 _ x).differentiableAt
          one_ne_zero
      have hbg : DifferentiableAt 𝕜 (partialDerivVec 𝕜 (α' - β) g) x :=
        (hg.partialDerivVec_of_le (by norm_cast; omega) : ContDiffAt 𝕜 1 _ x).differentiableAt
          one_ne_zero
      have hcm := fderiv_const_mul (hbf.fun_mul hbg) (α'.choose β : 𝔸)
      rw [hcm]
      simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, fderiv_fun_mul hbf hbg,
        add_apply]
    rw [h_lhs, h_fderiv_sum]
    have h_step :
        ∑ β ∈ MultiIndex.iicFinset α', (α'.choose β : 𝔸) *
          (partialDerivVec 𝕜 β f x *
              fderiv 𝕜 (partialDerivVec 𝕜 (α' - β) g) x (Pi.single i 1) +
            partialDerivVec 𝕜 (α' - β) g x *
              fderiv 𝕜 (partialDerivVec 𝕜 β f) x (Pi.single i 1)) =
          ∑ β ∈ MultiIndex.iicFinset α', (α'.choose β : 𝔸) *
            (partialDerivVec 𝕜 β f x * partialDerivVec 𝕜 (Pi.single i 1 + α' - β) g x +
              partialDerivVec 𝕜 (Pi.single i 1 + β) f x *
                partialDerivVec 𝕜 (α' - β) g x) := by
      refine Finset.sum_congr rfl fun β hβ ↦ ?_
      have hβle : β ≤ α' := MultiIndex.mem_iicFinset_iff.mp hβ
      have hβ_deg : (β.degree + 1 : ℕ) ≤ α.degree := by
        have : β.degree ≤ α'.degree := Finset.sum_le_sum fun j _ ↦ hβle j
        omega
      have hsub_deg : ((α' - β).degree + 1 : ℕ) ≤ α.degree := by
        rw [MultiIndex.degree_sub hβle]
        omega
      have h1 : fderiv 𝕜 (partialDerivVec 𝕜 β f) x (Pi.single i 1) =
          partialDerivVec 𝕜 (Pi.single i 1 + β) f x :=
        (partialDerivVec_single_add i β (hf.of_le (by norm_cast))).symm
      have h2 : fderiv 𝕜 (partialDerivVec 𝕜 (α' - β) g) x (Pi.single i 1) =
          partialDerivVec 𝕜 (Pi.single i 1 + (α' - β)) g x :=
        (partialDerivVec_single_add i (α' - β) (hg.of_le (by norm_cast))).symm
      have h3 : Pi.single i 1 + (α' - β) = Pi.single i 1 + α' - β := by
        ext j
        have hj : β j ≤ α' j := hβle j
        rcases eq_or_ne j i with rfl | hji
        · simp only [Pi.add_apply, Pi.sub_apply, Pi.single_eq_same]
          exact (Nat.add_sub_assoc hj 1).symm
        · simp [hji]
      rw [h1, h2, h3, mul_comm (partialDerivVec 𝕜 (α' - β) g x)]
    rw [h_step, sum_leibniz_step i α' (fun β ↦ partialDerivVec 𝕜 β f x)
      (fun γ ↦ partialDerivVec 𝕜 γ g x), hα_eq]

/-- **Multidimensional Leibniz Rule.** Over `ℝ` or `ℂ`, for functions `f g : (Fin d → 𝕜) → 𝔸`
into a commutative normed `𝕜`-algebra that are `C^{|α|}` at `x`,
`∂^α (f * g)(x) = ∑_{β ≤ α} \binom{α}{β} (∂^β f(x)) (∂^{α - β} g(x))`. -/
theorem partialDerivVec_mul_alg {f g : (Fin d → 𝕜) → 𝔸} {x : Fin d → 𝕜} (α : MultiIndex d)
    (hf : ContDiffAt 𝕜 α.degree f x) (hg : ContDiffAt 𝕜 α.degree g x) :
    partialDerivVec 𝕜 α (f * g) x =
      ∑ β ∈ MultiIndex.iicFinset α,
        (α.choose β : 𝔸) * (partialDerivVec 𝕜 β f x * partialDerivVec 𝕜 (α - β) g x) :=
  partialDerivVec_mul_aux α.degree rfl hf hg

/-- Pointwise-function variant of `MultiIndex.partialDerivVec_mul_alg` for `fun y ↦ f y * g y`. -/
theorem partialDerivVec_fun_mul {f g : (Fin d → 𝕜) → 𝔸} {x : Fin d → 𝕜} (α : MultiIndex d)
    (hf : ContDiffAt 𝕜 α.degree f x) (hg : ContDiffAt 𝕜 α.degree g x) :
    partialDerivVec 𝕜 α (fun y ↦ f y * g y) x =
      ∑ β ∈ MultiIndex.iicFinset α,
        (α.choose β : 𝔸) * (partialDerivVec 𝕜 β f x * partialDerivVec 𝕜 (α - β) g x) :=
  partialDerivVec_mul_alg α hf hg

end Leibniz

end MultiIndex

/-! ### Section 2: Multivariate Complex Polynomials and Hasse Derivatives -/

namespace MvPolynomial

section PolyEvalBasic

variable (𝕜 : Type*) [CommSemiring 𝕜] [Algebra 𝕜 ℂ] {d : ℕ}

/-- Evaluation of a multivariate complex polynomial `P : MvPolynomial (Fin d) ℂ` on a coordinate
vector `x : Fin d → 𝕜` via `algebraMap 𝕜 ℂ`. -/
def polyEvalFun (P : MvPolynomial (Fin d) ℂ) (x : Fin d → 𝕜) : ℂ :=
  MvPolynomial.eval (fun j ↦ algebraMap 𝕜 ℂ (x j)) P

/-- Defining formula for `MvPolynomial.polyEvalFun`. -/
theorem polyEvalFun_def (P : MvPolynomial (Fin d) ℂ) (x : Fin d → 𝕜) :
    polyEvalFun 𝕜 P x = MvPolynomial.eval (fun j ↦ algebraMap 𝕜 ℂ (x j)) P :=
  rfl

@[simp]
theorem polyEvalFun_zero (x : Fin d → 𝕜) :
    polyEvalFun 𝕜 (0 : MvPolynomial (Fin d) ℂ) x = 0 := by
  simp [polyEvalFun_def]

@[simp]
theorem polyEvalFun_one (x : Fin d → 𝕜) :
    polyEvalFun 𝕜 (1 : MvPolynomial (Fin d) ℂ) x = 1 := by
  simp [polyEvalFun_def]

@[simp]
theorem polyEvalFun_C (a : ℂ) (x : Fin d → 𝕜) :
    polyEvalFun 𝕜 (C a) x = a := by
  simp [polyEvalFun_def]

@[simp]
theorem polyEvalFun_X (j : Fin d) (x : Fin d → 𝕜) :
    polyEvalFun 𝕜 (X j) x = algebraMap 𝕜 ℂ (x j) := by
  simp [polyEvalFun_def]

@[simp]
theorem polyEvalFun_add (P Q : MvPolynomial (Fin d) ℂ) (x : Fin d → 𝕜) :
    polyEvalFun 𝕜 (P + Q) x = polyEvalFun 𝕜 P x + polyEvalFun 𝕜 Q x := by
  simp [polyEvalFun_def]

@[simp]
theorem polyEvalFun_sub (P Q : MvPolynomial (Fin d) ℂ) (x : Fin d → 𝕜) :
    polyEvalFun 𝕜 (P - Q) x = polyEvalFun 𝕜 P x - polyEvalFun 𝕜 Q x := by
  simp [polyEvalFun_def]

@[simp]
theorem polyEvalFun_neg (P : MvPolynomial (Fin d) ℂ) (x : Fin d → 𝕜) :
    polyEvalFun 𝕜 (-P) x = -polyEvalFun 𝕜 P x := by
  simp [polyEvalFun_def]

@[simp]
theorem polyEvalFun_smul (c : ℂ) (P : MvPolynomial (Fin d) ℂ) (x : Fin d → 𝕜) :
    polyEvalFun 𝕜 (c • P) x = c * polyEvalFun 𝕜 P x := by
  simp [polyEvalFun_def]

@[simp]
theorem polyEvalFun_mul (P Q : MvPolynomial (Fin d) ℂ) (x : Fin d → 𝕜) :
    polyEvalFun 𝕜 (P * Q) x = polyEvalFun 𝕜 P x * polyEvalFun 𝕜 Q x := by
  simp [polyEvalFun_def]

@[simp]
theorem polyEvalFun_pow (P : MvPolynomial (Fin d) ℂ) (n : ℕ) (x : Fin d → 𝕜) :
    polyEvalFun 𝕜 (P ^ n) x = polyEvalFun 𝕜 P x ^ n := by
  simp [polyEvalFun_def]

@[simp]
theorem polyEvalFun_monomial (s : Fin d →₀ ℕ) (a : ℂ) (x : Fin d → 𝕜) :
    polyEvalFun 𝕜 (monomial s a) x = a * s.prod fun j k ↦ algebraMap 𝕜 ℂ (x j) ^ k := by
  simp [polyEvalFun_def, eval_monomial]

@[simp]
theorem polyEvalFun_sum {ι : Type*} (s : Finset ι) (P : ι → MvPolynomial (Fin d) ℂ)
    (x : Fin d → 𝕜) :
    polyEvalFun 𝕜 (∑ i ∈ s, P i) x = ∑ i ∈ s, polyEvalFun 𝕜 (P i) x := by
  simp [polyEvalFun_def]

/-- Evaluating a monomial indexed by `MultiIndex.equivFinsupp α` recovers `MultiIndex.monomial`. -/
theorem polyEvalFun_monomial_equivFinsupp (α : MultiIndex d) (a : ℂ) (x : Fin d → 𝕜) :
    polyEvalFun 𝕜 (monomial (MultiIndex.equivFinsupp α) a) x =
      a * MultiIndex.monomial (fun j ↦ algebraMap 𝕜 ℂ (x j)) α := by
  rw [polyEvalFun_monomial, MultiIndex.equivFinsupp_def, ← MultiIndex.monomial_equivFunOnFinite,
    Finsupp.equivFunOnFinite.apply_symm_apply]

/-- A multivariate complex polynomial is uniquely determined by its evaluation function on
`Fin d → 𝕜` whenever `[Algebra 𝕜 ℂ]`, since `Nat.cast : ℕ → 𝕜` maps onto `ℕ ⊆ ℂ`. -/
theorem polyEvalFun_injective :
    Function.Injective (polyEvalFun 𝕜 (d := d)) := by
  intro P Q hPQ
  refine MvPolynomial.funext_set (fun _ ↦ Set.range (Nat.cast : ℕ → ℂ))
    (fun _ ↦ Set.infinite_range_of_injective Nat.cast_injective) fun z hz ↦ ?_
  choose n hn using fun j : Fin d ↦ hz j (Set.mem_univ j)
  have h := congr_fun hPQ (fun j ↦ (n j : 𝕜))
  have hmap : (fun j ↦ algebraMap 𝕜 ℂ ((n j : 𝕜))) = z := by
    ext j
    rw [map_natCast, hn j]
  simpa only [polyEvalFun_def, hmap] using h

end PolyEvalBasic

section PolyEvalSmooth

variable (𝕜 : Type*) [NontriviallyNormedField 𝕜] [NormedAlgebra 𝕜 ℂ] {d : ℕ}

/-- Every polynomial evaluation map `MvPolynomial.polyEvalFun 𝕜 P` is `ContDiff 𝕜 ⊤`
(smooth / analytic) on `Fin d → 𝕜`. -/
theorem contDiff_polyEvalFun (P : MvPolynomial (Fin d) ℂ) :
    ContDiff 𝕜 ⊤ (polyEvalFun 𝕜 P) := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    have hfun : polyEvalFun 𝕜 (C a) = fun _ : Fin d → 𝕜 ↦ a := by
      ext x
      simp
    rw [hfun]
    exact contDiff_const
  | add P Q hP hQ =>
    have hfun : polyEvalFun 𝕜 (P + Q) =
        fun x : Fin d → 𝕜 ↦ polyEvalFun 𝕜 P x + polyEvalFun 𝕜 Q x := by
      ext x
      simp
    rw [hfun]
    exact hP.add hQ
  | mul_X P j hP =>
    let L : (Fin d → 𝕜) →L[𝕜] ℂ :=
      (algebraMapCLM 𝕜 ℂ).comp (ContinuousLinearMap.proj j)
    have hfun : polyEvalFun 𝕜 (P * X j) = fun x : Fin d → 𝕜 ↦ polyEvalFun 𝕜 P x * L x := by
      ext x
      simp [L, algebraMapCLM_apply]
    rw [hfun]
    exact hP.mul L.contDiff

end PolyEvalSmooth

section PolyEvalDeriv

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [NormedAlgebra 𝕜 ℂ] {d : ℕ}

/-- First-order coordinate derivative of `MvPolynomial.polyEvalFun 𝕜 P` agrees with algebraic
partial differentiation `MvPolynomial.pderiv i P`. -/
theorem fderiv_polyEvalFun_single (P : MvPolynomial (Fin d) ℂ) (x : Fin d → 𝕜) (i : Fin d) :
    fderiv 𝕜 (polyEvalFun 𝕜 P) x (Pi.single i 1) =
      polyEvalFun 𝕜 (pderiv i P) x := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    have hc : polyEvalFun 𝕜 (C a) = fun _ : Fin d → 𝕜 ↦ a := by
      ext y
      simp
    simp [hc]
  | add P Q hP hQ =>
    have hadd : polyEvalFun 𝕜 (P + Q) =
        fun y : Fin d → 𝕜 ↦ polyEvalFun 𝕜 P y + polyEvalFun 𝕜 Q y := by
      ext y
      simp
    have hdP := (contDiff_polyEvalFun 𝕜 P).differentiable (by simp) x
    have hdQ := (contDiff_polyEvalFun 𝕜 Q).differentiable (by simp) x
    rw [hadd, fderiv_fun_add hdP hdQ]
    simp [hP, hQ]
  | mul_X P j hP =>
    let L : (Fin d → 𝕜) →L[𝕜] ℂ :=
      (algebraMapCLM 𝕜 ℂ).comp (ContinuousLinearMap.proj j)
    have hmul : polyEvalFun 𝕜 (P * X j) =
        fun y : Fin d → 𝕜 ↦ polyEvalFun 𝕜 P y * L y := by
      ext y
      simp [L, algebraMapCLM_apply]
    have hdP := (contDiff_polyEvalFun 𝕜 P).differentiable (by simp) x
    rw [hmul, fderiv_fun_mul hdP L.differentiableAt]
    simp only [add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, L.fderiv, hP,
      pderiv_mul, polyEvalFun_add, polyEvalFun_mul]
    simp only [L, ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
      algebraMapCLM_apply]
    by_cases hij : j = i
    · subst hij
      simp [add_comm, mul_comm]
    · simp [pderiv_X_of_ne hij, hij, mul_comm]

private lemma pderiv_hasseDeriv_eq {d : ℕ} (i : Fin d) (α' : MultiIndex d)
    (P : MvPolynomial (Fin d) ℂ) :
    pderiv i (hasseDeriv (MultiIndex.equivFinsupp α') P) =
      (α' i + 1) • hasseDeriv (MultiIndex.equivFinsupp (Pi.single i 1 + α')) P := by
  have hp : pderiv i (hasseDeriv (MultiIndex.equivFinsupp α') P) =
      hasseDeriv (Finsupp.single i 1)
        (hasseDeriv (MultiIndex.equivFinsupp α') P) := by
    have h := factorial_smul_hasseDeriv_single i 1
      (hasseDeriv (MultiIndex.equivFinsupp α') P)
    simpa only [Nat.factorial_one, one_smul, Function.iterate_one] using h.symm
  rw [hp, ← LinearMap.comp_apply, hasseDeriv_comp]
  have hprod : (Finsupp.single i 1).prod (fun j k ↦ (k + MultiIndex.equivFinsupp α' j).choose k) =
      α' i + 1 := by
    rw [Finsupp.prod_single_index (by simp)]
    simp [Nat.choose_one_right, add_comm]
  have hidx : Finsupp.single i 1 + MultiIndex.equivFinsupp α' =
      MultiIndex.equivFinsupp (Pi.single i 1 + α') := by
    ext j
    rcases eq_or_ne j i with rfl | hji
    · simp
    · simp [hji]
  simp only [LinearMap.smul_apply, hprod, hidx]

private lemma exists_coord_ne_zero_of_degree_succ {d n : ℕ} {α : MultiIndex d}
    (hdeg : α.degree = n + 1) :
    ∃ i : Fin d, α i ≠ 0 := by
  by_contra! hzero
  have hα : α = 0 := by
    ext i
    exact hzero i
  rw [hα, MultiIndex.degree_zero] at hdeg
  omega

private lemma single_add_sub_single_eq {d : ℕ} {α : MultiIndex d} {i : Fin d}
    (hi : α i ≠ 0) :
    Pi.single i 1 + (α - Pi.single i 1) = α := by
  ext j
  rcases eq_or_ne j i with rfl | hji
  · simp only [Pi.add_apply, Pi.sub_apply, Pi.single_eq_same]
    omega
  · simp [hji]

private lemma degree_sub_single_of_ne_zero {d n : ℕ} {α : MultiIndex d} {i : Fin d}
    (hdeg : α.degree = n + 1) (hi : α i ≠ 0) :
    (α - Pi.single i 1).degree = n := by
  have hsum := congrArg MultiIndex.degree (single_add_sub_single_eq hi)
  rw [MultiIndex.degree_add, MultiIndex.degree_single, hdeg] at hsum
  omega

private lemma partialDerivVec_polyEvalFun_aux [IsRCLikeNormedField 𝕜] :
    ∀ (n : ℕ) {α : MultiIndex d} (P : MvPolynomial (Fin d) ℂ) (x : Fin d → 𝕜),
      α.degree = n →
      partialDerivVec 𝕜 α (polyEvalFun 𝕜 P) x =
        (α.factorial : ℂ) *
          polyEvalFun 𝕜 (hasseDeriv (MultiIndex.equivFinsupp α) P) x
  | 0, α, P, x, hdeg => by
    have hα : α = 0 := MultiIndex.eq_zero_of_degree_eq_zero hdeg
    subst hα
    have heq : MultiIndex.equivFinsupp (0 : MultiIndex d) = 0 := by
      ext j; simp
    rw [partialDerivVec_zero, MultiIndex.factorial_zero, Nat.cast_one, one_mul, heq,
      hasseDeriv_zero, LinearMap.id_apply]
  | n + 1, α, P, x, hdeg => by
    obtain ⟨i, hi⟩ := exists_coord_ne_zero_of_degree_succ hdeg
    let α' : MultiIndex d := α - Pi.single i 1
    have hα_eq : Pi.single i 1 + α' = α := single_add_sub_single_eq hi
    have hα'_deg : α'.degree = n := degree_sub_single_of_ne_zero hdeg hi
    have hf_cd : ContDiffAt 𝕜 (α'.degree + 1 : ℕ) (polyEvalFun 𝕜 P) x :=
      (contDiff_polyEvalFun 𝕜 P).contDiffAt.of_le le_top
    have h_lhs : partialDerivVec 𝕜 α (polyEvalFun 𝕜 P) x =
        fderiv 𝕜 (partialDerivVec 𝕜 α' (polyEvalFun 𝕜 P)) x (Pi.single i 1) := by
      rw [← hα_eq]
      exact partialDerivVec_single_add i α' hf_cd
    have hfun : partialDerivVec 𝕜 α' (polyEvalFun 𝕜 P) =
        fun y ↦ (α'.factorial : ℂ) *
          polyEvalFun 𝕜 (hasseDeriv (MultiIndex.equivFinsupp α') P) y := by
      ext y
      exact partialDerivVec_polyEvalFun_aux n P y hα'_deg
    have hd_q : DifferentiableAt 𝕜
        (polyEvalFun 𝕜 (hasseDeriv (MultiIndex.equivFinsupp α') P)) x :=
      (contDiff_polyEvalFun 𝕜 _).differentiable (by simp) x
    rw [h_lhs, hfun, fderiv_const_mul hd_q]
    simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, fderiv_polyEvalFun_single,
      pderiv_hasseDeriv_eq, nsmul_eq_mul, ← C_eq_natCast, polyEvalFun_mul, polyEvalFun_C, hα_eq]
    rw [← hα_eq, MultiIndex.factorial_single_one_add, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    ring

/-- **Polynomial differentiation via Hasse derivatives.** Over `ℝ` or `ℂ`, the `α`-th coordinate
partial derivative of `MvPolynomial.polyEvalFun 𝕜 P` equals `α!` times the evaluation of the
Hasse derivative `MvPolynomial.hasseDeriv (MultiIndex.equivFinsupp α) P`. -/
theorem partialDerivVec_polyEvalFun [IsRCLikeNormedField 𝕜] (α : MultiIndex d)
    (P : MvPolynomial (Fin d) ℂ) (x : Fin d → 𝕜) :
    partialDerivVec 𝕜 α (polyEvalFun 𝕜 P) x =
      (α.factorial : ℂ) *
        polyEvalFun 𝕜 (hasseDeriv (MultiIndex.equivFinsupp α) P) x :=
  partialDerivVec_polyEvalFun_aux α.degree P x rfl

/-- Explicit formula for `partialDerivVec 𝕜 α` applied to a single `MvPolynomial.monomial s a`. -/
theorem partialDerivVec_polyEvalFun_monomial [IsRCLikeNormedField 𝕜] (α : MultiIndex d)
    (s : Fin d →₀ ℕ) (a : ℂ) (x : Fin d → 𝕜) :
    partialDerivVec 𝕜 α (polyEvalFun 𝕜 (monomial s a)) x =
      a * (α.factorial : ℂ) * ((∏ j : Fin d, (s j).choose (α j) : ℕ) : ℂ) *
        (s - MultiIndex.equivFinsupp α).prod fun j k ↦ algebraMap 𝕜 ℂ (x j) ^ k := by
  rw [partialDerivVec_polyEvalFun, hasseDeriv_monomial, polyEvalFun_monomial]
  have hprod : (MultiIndex.equivFinsupp α).prod (fun j k ↦ (s j).choose k) =
      ∏ j : Fin d, (s j).choose (α j) := by
    rw [Finsupp.prod_fintype (MultiIndex.equivFinsupp α) (fun j k ↦ (s j).choose k)
      (fun j ↦ Nat.choose_zero_right (s j))]
    rfl
  rw [hprod]
  ring

/-- `MultiIndex.choose` / `MultiIndex.monomial` form of
`MvPolynomial.partialDerivVec_polyEvalFun_monomial`. -/
theorem partialDerivVec_polyEvalFun_monomial_equiv [IsRCLikeNormedField 𝕜] (α β : MultiIndex d)
    (a : ℂ) (x : Fin d → 𝕜) :
    partialDerivVec 𝕜 α
        (polyEvalFun 𝕜 (monomial (MultiIndex.equivFinsupp β) a)) x =
      a * (α.factorial : ℂ) * (β.choose α : ℂ) *
        MultiIndex.monomial (fun j ↦ algebraMap 𝕜 ℂ (x j)) (β - α) := by
  rw [partialDerivVec_polyEvalFun_monomial]
  have hsub : MultiIndex.equivFinsupp β - MultiIndex.equivFinsupp α =
      MultiIndex.equivFinsupp (β - α) := by
    ext j; simp
  rw [hsub, MultiIndex.equivFinsupp_def, ← MultiIndex.monomial_equivFunOnFinite,
    Finsupp.equivFunOnFinite.apply_symm_apply, MultiIndex.choose_def]
  rfl

end PolyEvalDeriv

end MvPolynomial

/-! ### Section 3: Complex Exponential Dot-Product Functions -/

namespace Complex

section ExpDotBasic

variable {d : ℕ} (x₀ : Fin d → ℂ) (𝕜 : Type*) [CommSemiring 𝕜] [Algebra 𝕜 ℂ]

/-- Complex exponential plane wave $x \mapsto \exp(i \sum_j (x_0)_j x_j)$ on `Fin d → 𝕜`. -/
noncomputable def expDot (x : Fin d → 𝕜) : ℂ :=
  Complex.exp (Complex.I * ∑ j : Fin d, x₀ j * algebraMap 𝕜 ℂ (x j))

/-- Defining formula for `Complex.expDot`. -/
theorem expDot_def (x : Fin d → 𝕜) :
    expDot x₀ 𝕜 x = Complex.exp (Complex.I * ∑ j : Fin d, x₀ j * algebraMap 𝕜 ℂ (x j)) :=
  rfl

@[simp]
theorem expDot_ne_zero (x : Fin d → 𝕜) : expDot x₀ 𝕜 x ≠ 0 := by
  rw [expDot_def]
  exact Complex.exp_ne_zero _

@[simp]
theorem expDot_zero : expDot x₀ 𝕜 0 = 1 := by
  simp [expDot_def]

@[simp]
theorem expDot_zero_left (x : Fin d → 𝕜) : expDot (0 : Fin d → ℂ) 𝕜 x = 1 := by
  simp [expDot_def]

/-- Multiplicativity of `Complex.expDot` with respect to vector addition. -/
theorem expDot_add (x y : Fin d → 𝕜) :
    expDot x₀ 𝕜 (x + y) = expDot x₀ 𝕜 x * expDot x₀ 𝕜 y := by
  simp only [expDot_def, Pi.add_apply, map_add, mul_add, Finset.sum_add_distrib, Complex.exp_add]

end ExpDotBasic

section ExpDotSmooth

variable {d : ℕ} (x₀ : Fin d → ℂ) (𝕜 : Type*) [NontriviallyNormedField 𝕜] [NormedAlgebra 𝕜 ℂ]

private noncomputable def expDotLinear : (Fin d → 𝕜) →L[𝕜] ℂ :=
  Complex.I • ∑ j : Fin d, x₀ j • ((algebraMapCLM 𝕜 ℂ).comp (ContinuousLinearMap.proj j))

private lemma expDotLinear_apply (x : Fin d → 𝕜) :
    expDotLinear x₀ 𝕜 x = Complex.I * ∑ j : Fin d, x₀ j * algebraMap 𝕜 ℂ (x j) := by
  simp [expDotLinear, algebraMapCLM_apply, smul_eq_mul]

/-- Every complex exponential plane wave `Complex.expDot x₀ 𝕜` is `ContDiff 𝕜 ⊤`. -/
theorem contDiff_expDot : ContDiff 𝕜 ⊤ (expDot x₀ 𝕜) := by
  have hfun : expDot x₀ 𝕜 = fun x ↦ Complex.exp (expDotLinear x₀ 𝕜 x) := by
    funext x
    rw [expDot_def, expDotLinear_apply]
  rw [hfun]
  exact (expDotLinear x₀ 𝕜).contDiff.cexp

end ExpDotSmooth

section ExpDotDeriv

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [NormedAlgebra 𝕜 ℂ] {d : ℕ}

/-- First-order coordinate derivative of `Complex.expDot x₀ 𝕜` in direction `Pi.single i 1`. -/
theorem fderiv_expDot_single (x₀ : Fin d → ℂ) (x : Fin d → 𝕜) (i : Fin d) :
    fderiv 𝕜 (expDot x₀ 𝕜) x (Pi.single i 1) =
      Complex.I * x₀ i * expDot x₀ 𝕜 x := by
  let L : (Fin d → 𝕜) →L[𝕜] ℂ :=
    Complex.I • ∑ j : Fin d, x₀ j • ((algebraMapCLM 𝕜 ℂ).comp (ContinuousLinearMap.proj j))
  have hL (v : Fin d → 𝕜) : L v = Complex.I * ∑ j : Fin d, x₀ j * algebraMap 𝕜 ℂ (v j) := by
    simp [L, algebraMapCLM_apply, smul_eq_mul]
  have hfun : expDot x₀ 𝕜 = fun y ↦ Complex.exp (L y) := by
    funext y
    rw [expDot_def, hL]
  have hf : HasFDerivAt (expDot x₀ 𝕜) (Complex.exp (L x) • L) x := by
    rw [hfun]
    exact L.hasFDerivAt.cexp
  rw [hf.fderiv]
  have hLi : L (Pi.single i 1) = Complex.I * x₀ i := by
    rw [hL]
    have hsum : (∑ j : Fin d, x₀ j * algebraMap 𝕜 ℂ ((Pi.single i 1 : Fin d → 𝕜) j)) = x₀ i := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hji; simp [hji]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    rw [hsum]
  simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, hLi]
  rw [expDot_def, hL]
  ring

private lemma exists_coord_ne_zero_of_degree_succ {d n : ℕ} {α : MultiIndex d}
    (hdeg : α.degree = n + 1) :
    ∃ i : Fin d, α i ≠ 0 := by
  by_contra! hzero
  have hα : α = 0 := funext hzero
  rw [hα, MultiIndex.degree_zero] at hdeg
  omega

private lemma single_add_sub_single_eq {d : ℕ} {α : MultiIndex d} {i : Fin d}
    (hi : α i ≠ 0) :
    Pi.single i 1 + (α - Pi.single i 1) = α := by
  ext j
  rcases eq_or_ne j i with rfl | hji
  · simp only [Pi.add_apply, Pi.sub_apply, Pi.single_eq_same]
    omega
  · simp [hji]

private lemma degree_sub_single_of_ne_zero {d n : ℕ} {α : MultiIndex d} {i : Fin d}
    (hdeg : α.degree = n + 1) (hi : α i ≠ 0) :
    (α - Pi.single i 1).degree = n := by
  have hsum := congrArg MultiIndex.degree (single_add_sub_single_eq hi)
  rw [MultiIndex.degree_add, MultiIndex.degree_single, hdeg] at hsum
  omega

private lemma partialDerivVec_expDot_aux [IsRCLikeNormedField 𝕜] (x₀ : Fin d → ℂ) :
    ∀ (n : ℕ) {α : MultiIndex d} (x : Fin d → 𝕜), α.degree = n →
      partialDerivVec 𝕜 α (expDot x₀ 𝕜) x =
        Complex.I ^ α.degree * MultiIndex.monomial x₀ α * expDot x₀ 𝕜 x
  | 0, α, x, hdeg => by
    have hα : α = 0 := MultiIndex.eq_zero_of_degree_eq_zero hdeg
    subst hα
    simp [partialDerivVec_zero]
  | n + 1, α, x, hdeg => by
    obtain ⟨i, hi⟩ := exists_coord_ne_zero_of_degree_succ hdeg
    let α' : MultiIndex d := α - Pi.single i 1
    have hα_eq : Pi.single i 1 + α' = α := single_add_sub_single_eq hi
    have hα'_deg : α'.degree = n := degree_sub_single_of_ne_zero hdeg hi
    have hf_cd : ContDiffAt 𝕜 (α'.degree + 1 : ℕ) (expDot x₀ 𝕜) x :=
      (contDiff_expDot x₀ 𝕜).contDiffAt.of_le le_top
    have h_lhs : partialDerivVec 𝕜 α (expDot x₀ 𝕜) x =
        fderiv 𝕜 (partialDerivVec 𝕜 α' (expDot x₀ 𝕜)) x (Pi.single i 1) := by
      rw [← hα_eq]
      exact partialDerivVec_single_add i α' hf_cd
    have hfun : partialDerivVec 𝕜 α' (expDot x₀ 𝕜) =
        fun y ↦ (Complex.I ^ α'.degree * MultiIndex.monomial x₀ α') * expDot x₀ 𝕜 y :=
      funext fun y ↦ partialDerivVec_expDot_aux x₀ n y hα'_deg
    have hd : DifferentiableAt 𝕜 (expDot x₀ 𝕜) x :=
      (contDiff_expDot x₀ 𝕜).differentiable (by simp) x
    rw [h_lhs, hfun, fderiv_const_mul hd]
    simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, fderiv_expDot_single]
    have hdeg_succ : α.degree = α'.degree + 1 := by omega
    have hmon : MultiIndex.monomial x₀ α = x₀ i * MultiIndex.monomial x₀ α' := by
      rw [← hα_eq, MultiIndex.monomial_add_right, MultiIndex.monomial_single, pow_one]
    rw [hdeg_succ, pow_succ, hmon]
    ring

/-- **Plane-wave exponential differentiation.** Over `ℝ` or `ℂ`, the `α`-th coordinate partial
derivative of `Complex.expDot x₀ 𝕜` multiplies it by `I ^ |α| * x₀ ^ α`. -/
theorem partialDerivVec_expDot [IsRCLikeNormedField 𝕜] (α : MultiIndex d)
    (x₀ : Fin d → ℂ) (x : Fin d → 𝕜) :
    partialDerivVec 𝕜 α (expDot x₀ 𝕜) x =
      Complex.I ^ α.degree * MultiIndex.monomial x₀ α * expDot x₀ 𝕜 x :=
  partialDerivVec_expDot_aux x₀ α.degree x rfl

/-- **Polynomial-exponential Leibniz differentiation.** Over `ℝ` or `ℂ`, applying `∂^α` to
`Complex.expDot x₀ 𝕜 * MvPolynomial.polyEvalFun 𝕜 P` expands via the Leibniz rule into Hasse
derivatives of `P` times `Complex.expDot x₀ 𝕜`. -/
theorem partialDerivVec_expDot_mul_polyEvalFun [IsRCLikeNormedField 𝕜] (α : MultiIndex d)
    (x₀ : Fin d → ℂ) (P : MvPolynomial (Fin d) ℂ) (x : Fin d → 𝕜) :
    partialDerivVec 𝕜 α (fun y ↦ expDot x₀ 𝕜 y * MvPolynomial.polyEvalFun 𝕜 P y) x =
      expDot x₀ 𝕜 x * ∑ β ∈ MultiIndex.iicFinset α,
        (α.choose β : ℂ) * (Complex.I ^ β.degree * MultiIndex.monomial x₀ β) *
          ((α - β).factorial : ℂ) *
            MvPolynomial.polyEvalFun 𝕜
              (MvPolynomial.hasseDeriv (MultiIndex.equivFinsupp (α - β)) P) x := by
  have he : ContDiffAt 𝕜 α.degree (expDot x₀ 𝕜) x :=
    (contDiff_expDot x₀ 𝕜).contDiffAt.of_le le_top
  have hp : ContDiffAt 𝕜 α.degree (MvPolynomial.polyEvalFun 𝕜 P) x :=
    (MvPolynomial.contDiff_polyEvalFun 𝕜 P).contDiffAt.of_le le_top
  rw [MultiIndex.partialDerivVec_fun_mul α he hp, Finset.mul_sum]
  refine Finset.sum_congr rfl fun β _ ↦ ?_
  rw [partialDerivVec_expDot, MvPolynomial.partialDerivVec_polyEvalFun]
  ring

end ExpDotDeriv

/-! ### Section 4: Non-Vacuity and Regularity-Sharpness Witnesses -/

private lemma iicFinset_one_one :
    MultiIndex.iicFinset (![1, 1] : MultiIndex 2) = {![0, 0], ![1, 0], ![0, 1], ![1, 1]} := by
  ext β
  simp only [MultiIndex.mem_iicFinset_iff, Finset.mem_insert, Finset.mem_singleton,
    MultiIndex.le_iff, Fin.forall_fin_two]
  constructor
  · rintro ⟨h0, h1⟩
    have h0b : β 0 ≤ 1 := by simpa using h0
    have h1b : β 1 ≤ 1 := by simpa using h1
    have h0' : β 0 = 0 ∨ β 0 = 1 := by omega
    have h1' : β 1 = 0 ∨ β 1 = 1 := by omega
    rcases h0' with h0' | h0' <;> rcases h1' with h1' | h1'
    · left; ext i; fin_cases i <;> assumption
    · right; right; left; ext i; fin_cases i <;> assumption
    · right; left; ext i; fin_cases i <;> assumption
    · right; right; right; ext i; fin_cases i <;> assumption
  · rintro (rfl | rfl | rfl | rfl) <;> simp

private lemma sum_iicFinset_one_one {M : Type*} [AddCommMonoid M] (f : MultiIndex 2 → M) :
    ∑ β ∈ MultiIndex.iicFinset (![1, 1] : MultiIndex 2), f β =
      f ![0, 0] + f ![1, 0] + f ![0, 1] + f ![1, 1] := by
  rw [iicFinset_one_one]
  have h00 : (![0, 0] : MultiIndex 2) ∉ ({![1, 0], ![0, 1], ![1, 1]} : Finset _) := by
    intro h; simp [funext_iff, Fin.forall_fin_two] at h
  have h10 : (![1, 0] : MultiIndex 2) ∉ ({![0, 1], ![1, 1]} : Finset _) := by
    intro h; simp [funext_iff, Fin.forall_fin_two] at h
  have h01 : (![0, 1] : MultiIndex 2) ∉ ({![1, 1]} : Finset _) := by
    intro h; simp [funext_iff, Fin.forall_fin_two] at h
  rw [Finset.sum_insert h00, Finset.sum_insert h10, Finset.sum_insert h01, Finset.sum_singleton]
  abel

private lemma expDot_witness_aux {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    [IsRCLikeNormedField 𝕜] [NormedAlgebra 𝕜 ℂ] :
    partialDerivVec 𝕜 (![1, 2] : MultiIndex 2) (expDot ![2, 3] 𝕜) 0 =
      -18 * Complex.I := by
  rw [partialDerivVec_expDot, expDot_zero, mul_one]
  have hdeg : MultiIndex.degree (![1, 2] : MultiIndex 2) = 3 := by
    rw [MultiIndex.degree_def, Fin.sum_univ_two]; rfl
  have hmon : MultiIndex.monomial (![2, 3] : Fin 2 → ℂ) ![1, 2] = 18 := by
    rw [MultiIndex.monomial_def, Fin.prod_univ_two]; norm_num
  have hI3 : Complex.I ^ 3 = -Complex.I := by
    rw [show (3 : ℕ) = 2 + 1 from rfl, pow_succ, Complex.I_sq]; ring
  rw [hdeg, hmon, hI3]
  ring

/-- Non-vacuity witness on `Fin 2 → ℝ`: explicit mixed derivative of `Complex.expDot ![2, 3] ℝ`
at `0` evaluates to `-18 * I`. -/
theorem partialDerivVec_expDot_witness_real :
    partialDerivVec ℝ (![1, 2] : MultiIndex 2) (expDot ![2, 3] ℝ) 0 =
      -18 * Complex.I :=
  expDot_witness_aux

/-- Non-vacuity witness on `Fin 2 → ℂ`: explicit mixed derivative of `Complex.expDot ![2, 3] ℂ`
at `0` evaluates to `-18 * I`. -/
theorem partialDerivVec_expDot_witness_complex :
    partialDerivVec ℂ (![1, 2] : MultiIndex 2) (expDot ![2, 3] ℂ) 0 =
      -18 * Complex.I :=
  expDot_witness_aux

/-- Non-vacuity witness on `Fin 2 → ℂ` for polynomial-exponential differentiation:
`∂^(1,1) (expDot ![2, 3] ℂ * (X 0 + X 1)) (0) = 5 * I`. -/
theorem partialDerivVec_expDot_mul_poly_witness_complex :
    partialDerivVec ℂ (![1, 1] : MultiIndex 2)
      (fun y : Fin 2 → ℂ ↦ expDot ![2, 3] ℂ y *
        MvPolynomial.polyEvalFun ℂ (MvPolynomial.X 0 + MvPolynomial.X 1) y) 0 =
      5 * Complex.I := by
  rw [partialDerivVec_expDot_mul_polyEvalFun, expDot_zero, one_mul, sum_iicFinset_one_one]
  have hs00 : (![1, 1] - ![0, 0] : MultiIndex 2) = ![1, 1] := by ext i; fin_cases i <;> rfl
  have hs10 : (![1, 1] - ![1, 0] : MultiIndex 2) = ![0, 1] := by ext i; fin_cases i <;> rfl
  have hs01 : (![1, 1] - ![0, 1] : MultiIndex 2) = ![1, 0] := by ext i; fin_cases i <;> rfl
  have hs11 : (![1, 1] - ![1, 1] : MultiIndex 2) = ![0, 0] := by ext i; fin_cases i <;> rfl
  have heq11 : MultiIndex.equivFinsupp (![1, 1] : MultiIndex 2) ≠ 0 ∧
      MultiIndex.equivFinsupp (![1, 1] : MultiIndex 2) ≠ Finsupp.single 0 1 ∧
      MultiIndex.equivFinsupp (![1, 1] : MultiIndex 2) ≠ Finsupp.single 1 1 := by
    refine ⟨?_, ?_, ?_⟩ <;> intro h
    · have h0 := DFunLike.congr_fun h 0; simp at h0
    · have h1 := DFunLike.congr_fun h 1; simp at h1
    · have h0 := DFunLike.congr_fun h 0; simp at h0
  have heq10 : MultiIndex.equivFinsupp (![1, 0] : MultiIndex 2) = Finsupp.single 0 1 := by
    ext i; fin_cases i <;> simp
  have heq01 : MultiIndex.equivFinsupp (![0, 1] : MultiIndex 2) = Finsupp.single 1 1 := by
    ext i; fin_cases i <;> simp
  have heq00 : MultiIndex.equivFinsupp (![0, 0] : MultiIndex 2) = 0 := by
    ext i; fin_cases i <;> simp
  have hd10 : MultiIndex.degree (![1, 0] : MultiIndex 2) = 1 := by
    rw [MultiIndex.degree_def, Fin.sum_univ_two]; rfl
  have hd01 : MultiIndex.degree (![0, 1] : MultiIndex 2) = 1 := by
    rw [MultiIndex.degree_def, Fin.sum_univ_two]; rfl
  have hm10 : MultiIndex.monomial (![2, 3] : Fin 2 → ℂ) ![1, 0] = 2 := by
    rw [MultiIndex.monomial_def, Fin.prod_univ_two]; norm_num
  have hm01 : MultiIndex.monomial (![2, 3] : Fin 2 → ℂ) ![0, 1] = 3 := by
    rw [MultiIndex.monomial_def, Fin.prod_univ_two]; norm_num
  have hc10 : MultiIndex.choose (![1, 1] : MultiIndex 2) ![1, 0] = 1 := by
    rw [MultiIndex.choose_def, Fin.prod_univ_two]; rfl
  have hc01 : MultiIndex.choose (![1, 1] : MultiIndex 2) ![0, 1] = 1 := by
    rw [MultiIndex.choose_def, Fin.prod_univ_two]; rfl
  have hf10 : MultiIndex.factorial (![1, 0] : MultiIndex 2) = 1 := by
    rw [MultiIndex.factorial_def, Fin.prod_univ_two]; rfl
  have hf01 : MultiIndex.factorial (![0, 1] : MultiIndex 2) = 1 := by
    rw [MultiIndex.factorial_def, Fin.prod_univ_two]; rfl
  have h10_ne0 : (Finsupp.single (0 : Fin 2) 1 : Fin 2 →₀ ℕ) ≠ 0 :=
    Finsupp.single_ne_zero.mpr one_ne_zero
  have h01_ne0 : (Finsupp.single (1 : Fin 2) 1 : Fin 2 →₀ ℕ) ≠ 0 :=
    Finsupp.single_ne_zero.mpr one_ne_zero
  have h01_ne10 : (Finsupp.single (0 : Fin 2) 1 : Fin 2 →₀ ℕ) ≠ Finsupp.single 1 1 := by
    intro h; have h0 := DFunLike.congr_fun h 0; simp at h0
  rw [hs00, hs10, hs01, hs11, map_add, map_add, map_add, map_add,
    MvPolynomial.hasseDeriv_X, MvPolynomial.hasseDeriv_X,
    MvPolynomial.hasseDeriv_X, MvPolynomial.hasseDeriv_X,
    MvPolynomial.hasseDeriv_X, MvPolynomial.hasseDeriv_X,
    MvPolynomial.hasseDeriv_X, MvPolynomial.hasseDeriv_X]
  simp only [heq11.1, heq11.2.1, heq11.2.2, heq10, heq01, heq00, h10_ne0, h01_ne0, h01_ne10,
    h01_ne10.symm, ↓reduceIte, add_zero, zero_add, MvPolynomial.polyEvalFun_zero,
    MvPolynomial.polyEvalFun_one, MvPolynomial.polyEvalFun_add, MvPolynomial.polyEvalFun_X,
    Pi.zero_apply, map_zero, mul_zero]
  rw [hc10, hc01, hd10, hd01, hm10, hm01, hf10, hf01]
  norm_num
  ring

end Complex

namespace MultiIndex

private lemma iicFinset_one_one :
    MultiIndex.iicFinset (![1, 1] : MultiIndex 2) = {![0, 0], ![1, 0], ![0, 1], ![1, 1]} := by
  ext β
  simp only [MultiIndex.mem_iicFinset_iff, Finset.mem_insert, Finset.mem_singleton,
    MultiIndex.le_iff, Fin.forall_fin_two]
  constructor
  · rintro ⟨h0, h1⟩
    have h0b : β 0 ≤ 1 := by simpa using h0
    have h1b : β 1 ≤ 1 := by simpa using h1
    have h0' : β 0 = 0 ∨ β 0 = 1 := by omega
    have h1' : β 1 = 0 ∨ β 1 = 1 := by omega
    rcases h0' with h0' | h0' <;> rcases h1' with h1' | h1'
    · left; ext i; fin_cases i <;> assumption
    · right; right; left; ext i; fin_cases i <;> assumption
    · right; left; ext i; fin_cases i <;> assumption
    · right; right; right; ext i; fin_cases i <;> assumption
  · rintro (rfl | rfl | rfl | rfl) <;> simp

private lemma sum_iicFinset_one_one {M : Type*} [AddCommMonoid M] (f : MultiIndex 2 → M) :
    ∑ β ∈ MultiIndex.iicFinset (![1, 1] : MultiIndex 2), f β =
      f ![0, 0] + f ![1, 0] + f ![0, 1] + f ![1, 1] := by
  rw [iicFinset_one_one]
  have h00 : (![0, 0] : MultiIndex 2) ∉ ({![1, 0], ![0, 1], ![1, 1]} : Finset _) := by
    intro h; simp [funext_iff, Fin.forall_fin_two] at h
  have h10 : (![1, 0] : MultiIndex 2) ∉ ({![0, 1], ![1, 1]} : Finset _) := by
    intro h; simp [funext_iff, Fin.forall_fin_two] at h
  have h01 : (![0, 1] : MultiIndex 2) ∉ ({![1, 1]} : Finset _) := by
    intro h; simp [funext_iff, Fin.forall_fin_two] at h
  rw [Finset.sum_insert h00, Finset.sum_insert h10, Finset.sum_insert h01, Finset.sum_singleton]
  abel

private lemma partialDerivVec_proj_witness {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    [IsRCLikeNormedField 𝕜] (j : Fin 2) (x : Fin 2 → 𝕜) :
    partialDerivVec 𝕜 (![0, 0] : MultiIndex 2) (fun y : Fin 2 → 𝕜 ↦ y j) x = x j ∧
      partialDerivVec 𝕜 (Pi.single j 1 : MultiIndex 2) (fun y : Fin 2 → 𝕜 ↦ y j) x = 1 ∧
      (∀ k : Fin 2, k ≠ j →
        partialDerivVec 𝕜 (Pi.single k 1 : MultiIndex 2) (fun y : Fin 2 → 𝕜 ↦ y j) x = 0) ∧
      partialDerivVec 𝕜 (![1, 1] : MultiIndex 2) (fun y : Fin 2 → 𝕜 ↦ y j) x = 0 := by
  let L : (Fin 2 → 𝕜) →L[𝕜] 𝕜 := ContinuousLinearMap.proj j
  have hL : (fun y : Fin 2 → 𝕜 ↦ y j) = L := rfl
  refine ⟨by rw [show (![0, 0] : MultiIndex 2) = 0 from by ext i; fin_cases i <;> rfl,
      partialDerivVec_zero], ?_, ?_, ?_⟩
  · have h1 : (Pi.single j 1 : MultiIndex 2) = Pi.single j 1 + 0 := (add_zero _).symm
    rw [h1, hL, partialDerivVec_single_add j 0 L.contDiff.contDiffAt]
    have h0 : partialDerivVec 𝕜 (0 : MultiIndex 2) L = L :=
      funext fun y ↦ partialDerivVec_zero _ y
    rw [h0, L.fderiv]; simp [L]
  · intro k hkj
    have h1 : (Pi.single k 1 : MultiIndex 2) = Pi.single k 1 + 0 := (add_zero _).symm
    rw [h1, hL, partialDerivVec_single_add k 0 L.contDiff.contDiffAt]
    have h0 : partialDerivVec 𝕜 (0 : MultiIndex 2) L = L :=
      funext fun y ↦ partialDerivVec_zero _ y
    rw [h0, L.fderiv]; simp [L, hkj.symm]
  · have hsum : (![1, 1] : MultiIndex 2) = Pi.single 1 1 + Pi.single 0 1 := by
      ext i; fin_cases i <;> simp
    rw [hsum, hL, partialDerivVec_single_add 1 (Pi.single 0 1) L.contDiff.contDiffAt]
    have hconst : partialDerivVec 𝕜 (Pi.single 0 1 : MultiIndex 2) L =
        fun _ ↦ if j = 0 then (1 : 𝕜) else 0 := by
      funext y
      have h1 : (Pi.single 0 1 : MultiIndex 2) = Pi.single 0 1 + 0 := (add_zero _).symm
      rw [h1, partialDerivVec_single_add 0 0 L.contDiff.contDiffAt]
      have h0 : partialDerivVec 𝕜 (0 : MultiIndex 2) L = L :=
        funext fun z ↦ partialDerivVec_zero _ z
      rw [h0, L.fderiv]
      by_cases hj : j = 0 <;> simp [L, hj]
    simp [hconst]

private lemma leibniz_mul_coords_general {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    [IsRCLikeNormedField 𝕜] (x : Fin 2 → 𝕜) :
    partialDerivVec 𝕜 (![1, 1] : MultiIndex 2) (fun y : Fin 2 → 𝕜 ↦ y 0 * y 1) x = 1 := by
  let L0 : (Fin 2 → 𝕜) →L[𝕜] 𝕜 := ContinuousLinearMap.proj 0
  let L1 : (Fin 2 → 𝕜) →L[𝕜] 𝕜 := ContinuousLinearMap.proj 1
  rw [partialDerivVec_fun_mul (f := fun y : Fin 2 → 𝕜 ↦ y 0) (g := fun y : Fin 2 → 𝕜 ↦ y 1)
    ![1, 1] L0.contDiff.contDiffAt L1.contDiff.contDiffAt, sum_iicFinset_one_one]
  have hw0 := partialDerivVec_proj_witness (𝕜 := 𝕜) 0 x
  have hw1 := partialDerivVec_proj_witness (𝕜 := 𝕜) 1 x
  have hs0 : (Pi.single 0 1 : MultiIndex 2) = ![1, 0] := by ext i; fin_cases i <;> rfl
  have hs1 : (Pi.single 1 1 : MultiIndex 2) = ![0, 1] := by ext i; fin_cases i <;> rfl
  have hs00 : (![1, 1] - ![0, 0] : MultiIndex 2) = ![1, 1] := by ext i; fin_cases i <;> rfl
  have hs10 : (![1, 1] - ![1, 0] : MultiIndex 2) = ![0, 1] := by ext i; fin_cases i <;> rfl
  have hs01 : (![1, 1] - ![0, 1] : MultiIndex 2) = ![1, 0] := by ext i; fin_cases i <;> rfl
  have hs11 : (![1, 1] - ![1, 1] : MultiIndex 2) = ![0, 0] := by ext i; fin_cases i <;> rfl
  have hc10 : MultiIndex.choose (![1, 1] : MultiIndex 2) ![1, 0] = 1 := by
    rw [MultiIndex.choose_def, Fin.prod_univ_two]; rfl
  rw [hs00, hs10, hs01, hs11, hw0.1, hw0.2.2.2, hw1.2.2.2,
    ← hs0, hw0.2.1, hw1.2.2.1 0 (by decide),
    ← hs1, hw0.2.2.1 1 (by decide), hw1.2.1, hs0, hc10]
  simp

/-- Non-vacuity witness on `Fin 2 → ℝ`: the Leibniz rule computes
`∂^(1,1) (x₀ * x₁) = 1` at every point `x : Fin 2 → ℝ`. -/
theorem leibniz_mul_coords_real (x : Fin 2 → ℝ) :
    partialDerivVec ℝ (![1, 1] : MultiIndex 2) (fun y : Fin 2 → ℝ ↦ y 0 * y 1) x = 1 :=
  leibniz_mul_coords_general x

/-- Non-vacuity witness on `Fin 2 → ℂ`: the Leibniz rule computes
`∂^(1,1) (z₀ * z₁) = 1` at every point `z : Fin 2 → ℂ`. -/
theorem leibniz_mul_coords_complex (z : Fin 2 → ℂ) :
    partialDerivVec ℂ (![1, 1] : MultiIndex 2) (fun w : Fin 2 → ℂ ↦ w 0 * w 1) z = 1 :=
  leibniz_mul_coords_general z

/-- Regularity-sharpness counterexample on `Fin 2 → ℝ`: for the continuous function
`f x = |x 0|` (which is `ContDiffAt ℝ 0 f 0` but not `ContDiffAt ℝ 2 f 0`), `f * f` is smooth
with `∂^(2,0)(f * f)(0) = 2`, whereas the Leibniz RHS at `0` vanishes. -/
theorem exists_not_leibniz_of_not_contDiffAt_real :
    ∃ (f : (Fin 2 → ℝ) → ℝ) (α : MultiIndex 2),
      ContDiffAt ℝ 0 f 0 ∧ ¬ ContDiffAt ℝ (α.degree : WithTop ℕ∞) f 0 ∧
      partialDerivVec ℝ α (f * f) 0 ≠
        ∑ β ∈ MultiIndex.iicFinset α,
          (α.choose β : ℝ) * (partialDerivVec ℝ β f 0 * partialDerivVec ℝ (α - β) f 0) := by
  let f : (Fin 2 → ℝ) → ℝ := fun x ↦ |x 0|
  let α : MultiIndex 2 := ![2, 0]
  have hnot_diff : ¬ DifferentiableAt ℝ f 0 := by
    intro hdiff
    have hline : (abs : ℝ → ℝ) = f ∘ (fun t : ℝ ↦ t • Pi.single 0 1) := by
      funext t; simp [f]
    have h0eq : (0 : ℝ) • (Pi.single 0 1 : Fin 2 → ℝ) = 0 := zero_smul ℝ _
    have hdiff0 : DifferentiableAt ℝ f ((0 : ℝ) • Pi.single 0 1) := by rwa [h0eq]
    exact not_differentiableAt_abs_zero (hline ▸ hdiff0.comp 0 (differentiableAt_id.smul_const _))
  refine ⟨f, α, ?_, ?_, ?_⟩
  · exact contDiffAt_zero.mpr
      ⟨Set.univ, Filter.univ_mem, ((continuous_abs.comp (continuous_apply 0))).continuousOn⟩
  · intro hcd
    exact hnot_diff ((hcd.of_le (by norm_cast)).differentiableAt one_ne_zero)
  · have hff : f * f = fun x : Fin 2 → ℝ ↦ x 0 ^ 2 := by
      funext x; simp [f, Pi.mul_apply, ← sq, sq_abs]
    have hsq_deriv : partialDerivVec ℝ α (fun x : Fin 2 → ℝ ↦ x 0 ^ 2) 0 = 2 := by
      let L : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj 0
      have hα_split : α = Pi.single 0 1 + Pi.single 0 1 := by ext i; fin_cases i <;> rfl
      have hcd_sq : ContDiff ℝ ⊤ (fun x : Fin 2 → ℝ ↦ x 0 ^ 2) := L.contDiff.pow 2
      rw [hα_split, partialDerivVec_single_add 0 (Pi.single 0 1) (hcd_sq.contDiffAt.of_le le_top)]
      have h1 : partialDerivVec ℝ (Pi.single 0 1 : MultiIndex 2)
          (fun x : Fin 2 → ℝ ↦ x 0 ^ 2) = ⇑(2 • L) := by
        funext x
        have heq1 : (Pi.single 0 1 : MultiIndex 2) = Pi.single 0 1 + 0 := (add_zero _).symm
        rw [heq1, partialDerivVec_single_add 0 0 (hcd_sq.contDiffAt.of_le le_top)]
        have h0 : partialDerivVec ℝ (0 : MultiIndex 2) (fun y : Fin 2 → ℝ ↦ y 0 ^ 2) =
            fun y ↦ L y * L y := by funext y; simp [L, sq]
        rw [h0, fderiv_fun_mul L.differentiableAt L.differentiableAt]
        simp [L]; ring
      rw [h1, (2 • L).fderiv]; simp [L]
    have hfd0 : fderiv ℝ f 0 = 0 := fderiv_zero_of_not_differentiableAt hnot_diff
    have hp1 : partialDerivVec ℝ (![1, 0] : MultiIndex 2) f 0 = 0 := by
      have h1_split : (![1, 0] : MultiIndex 2) = Pi.single 0 1 := by ext i; fin_cases i <;> rfl
      rw [h1_split, partialDerivVec_def]
      have hcast : ∀ (m : ℕ) (hm : m = 1) (v : Fin m → Fin 2 → ℝ),
          iteratedFDeriv ℝ m f 0 v = fderiv ℝ f 0 (v ⟨0, by omega⟩) := by
        rintro _ rfl v; exact iteratedFDeriv_one_apply v
      rw [hcast _ (MultiIndex.degree_single 0 1) _, hfd0]; simp
    have hp0 : partialDerivVec ℝ (![0, 0] : MultiIndex 2) f 0 = 0 := by
      rw [show (![0, 0] : MultiIndex 2) = 0 from by ext i; fin_cases i <;> rfl,
        partialDerivVec_zero]; simp [f]
    have hiic : MultiIndex.iicFinset α = {![0, 0], ![1, 0], ![2, 0]} := by
      ext β
      simp only [α, MultiIndex.mem_iicFinset_iff, Finset.mem_insert, Finset.mem_singleton,
        MultiIndex.le_iff, Fin.forall_fin_two]
      constructor
      · rintro ⟨h0, h1⟩
        have h0b : β 0 ≤ 2 := by simpa using h0
        have h1b : β 1 ≤ 0 := by simpa using h1
        have h1' : β 1 = 0 := by omega
        have h0' : β 0 = 0 ∨ β 0 = 1 ∨ β 0 = 2 := by omega
        rcases h0' with h0' | h0' | h0'
        · left; ext i; fin_cases i <;> assumption
        · right; left; ext i; fin_cases i <;> assumption
        · right; right; ext i; fin_cases i <;> assumption
      · rintro (rfl | rfl | rfl) <;> simp
    have h00_mem : (![0, 0] : MultiIndex 2) ∉ ({![1, 0], ![2, 0]} : Finset _) := by
      intro h; simp [funext_iff, Fin.forall_fin_two] at h
    have h10_mem : (![1, 0] : MultiIndex 2) ∉ ({![2, 0]} : Finset _) := by
      intro h; simp [funext_iff, Fin.forall_fin_two] at h
    have hs00 : (α - ![0, 0] : MultiIndex 2) = α := by ext i; fin_cases i <;> rfl
    have hs10 : (α - ![1, 0] : MultiIndex 2) = ![1, 0] := by ext i; fin_cases i <;> rfl
    have hs20 : (α - α : MultiIndex 2) = ![0, 0] := by ext i; fin_cases i <;> rfl
    rw [hff, hsq_deriv, hiic, Finset.sum_insert h00_mem, Finset.sum_insert h10_mem,
      Finset.sum_singleton]
    have hα_eq : (![2, 0] : MultiIndex 2) = α := rfl
    rw [hα_eq, hs00, hs10, hs20, hp0, hp1]
    norm_num

end MultiIndex
