module

public import PaperLib.AlgebraicGeometry.NewtonOkounkov.VolumeAsymptotics.Series
public import PaperLib.AlgebraicGeometry.NonarchimedeanMongeAmpere.PolyValuations
public import Mathlib.NumberTheory.NumberField.CanonicalEmbedding.Basic
public import Mathlib.Analysis.Normed.Module.Seminorm.Basic

import PaperLib.AlgebraicGeometry.ArithmeticOkounkovFujita.OkounkovLatticeAsymptotics
import Mathlib.Analysis.BoxIntegral.UnitPartition
import Mathlib.Analysis.Convex.Measure
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.RingTheory.Localization.FractionRing
import TauCeti.Analysis.Convex.Measure
import TauCeti.Analysis.Convex.Topology

/-!
# Norm-Filtered Graded Algebras, Flag Valuations, and Okounkov Body Slices

This module develops the filtered-linear-series foundation of the Boucksom–Chen construction in
Arakelov geometry over a number field `K` and a commutative `K`-algebra `A`:

## Main declarations

* `AdmissibleFlagValuation`: rank-`d` `K`-algebra valuation with `Lex (Fin d → ℤ)` value group
  and one-dimensional leaves, with `comapAlgHom`, `ofPolynomialFlag`, and `ofRatFuncFlag`.
* `NormFilteredGradedAlgebra`: finite-dimensional graded `K`-linear series with multiplicative
  integral `𝓞 K`-sections `M_m` and submultiplicative archimedean seminorms.
* `NormFilteredGradedAlgebra.slice`, `NormFilteredGradedAlgebra.semigroupSlice`,
  `NormFilteredGradedAlgebra.okounkovSlice`: real log-norm `t`-slices `W_m^{(t)}`, valuation
  semigroup slices `Γ_t(L̄)`, and closed convex Okounkov body slices `Δ_t(L̄)`.
* `NormFilteredGradedAlgebra.smul_okounkovSlice_add_smul_okounkovSlice_subset`: submultiplicative
  slice convexity `(1 - θ) • Δ_{t₁} + θ • Δ_{t₂} ⊆ Δ_{(1 - θ) * t₁ + θ * t₂}`.
* `NormFilteredGradedAlgebra.tendsto_finrank_slice_div_pow_div_factorial`,
  `NormFilteredGradedAlgebra.tendsto_finrank_series_div_pow_div_factorial`: KLM volume asymptotics.

## Source correspondence (`FlagValuationFiltration.tex`)

* `\label{def:aof-flag-valuation}`: `AdmissibleFlagValuation`, `comapAlgHom`, `ofPolynomialFlag`,
  `ofRatFuncFlag`.
* `\label{def:aof-norm-filtered-algebra}`: `NormFilteredGradedAlgebra`, `sectionNorm`,
  `IsLinearlyBounded`, `HasBoundedBody`.
* `\label{def:aof-filtration-slices}`: `thresholdIntegral`, `filtration`, `filtrationSubmodule`,
  `slice`, `isGradedLinearSeries_slice`, `semigroupSlice`, `okounkovBody`, `okounkovSlice`.
* `\label{thm:aof-slice-convexity-and-asymptotics}`: `semigroupSlice_anti`, `okounkovSlice_anti`,
  `convex_okounkovSlice`, `isClosed_okounkovSlice`,
  `smul_okounkovSlice_add_smul_okounkovSlice_subset`, `closure_iUnion_okounkovSlice_eq`,
  `interior_iUnion_okounkovSlice_eq`, `group_closure_semigroupSlice_eq_top`,
  `tendsto_finrank_slice_div_pow_div_factorial`, `tendsto_finrank_series_div_pow_div_factorial`.
-/

@[expose] public section

open Set Filter MeasureTheory NumberField
open scoped Pointwise Topology TensorProduct

namespace AlgebraicGeometry.ArithmeticOkounkovFujita

/-! ### 1. Admissible Rank-`d` Flag Valuations -/

section FlagValuation

/-- Order-preserving additive equivalence `Lex (Fin d →₀ ℤ) ≃+o Lex (Fin d → ℤ)`. -/
noncomputable def lexFinsuppOrderAddEquiv (d : ℕ) : Lex (Fin d →₀ ℤ) ≃+o Lex (Fin d → ℤ) where
  toAddEquiv :=
    { toFun := fun x ↦ toLex (fun i ↦ ofLex x i)
      invFun := fun y ↦ toLex (Finsupp.equivFunOnFinite.symm (ofLex y))
      left_inv := fun x ↦ by
        apply ofLex.injective
        ext i
        simp
      right_inv := fun y ↦ by
        apply ofLex.injective
        ext i
        simp
      map_add' := fun x y ↦ by
        apply ofLex.injective
        ext i
        rfl }
  map_le_map_iff' {x y} := Iff.rfl

/-- Definitional unfolding of `lexFinsuppOrderAddEquiv`. -/
theorem lexFinsuppOrderAddEquiv_def (d : ℕ) (x : Lex (Fin d →₀ ℤ)) :
    lexFinsuppOrderAddEquiv d x = toLex (fun i ↦ ofLex x i) := rfl

/-- Coordinate evaluation of `ofLex (lexFinsuppOrderAddEquiv d x)`. -/
theorem ofLex_lexFinsuppOrderAddEquiv_apply (d : ℕ) (x : Lex (Fin d →₀ ℤ)) (i : Fin d) :
    ofLex (lexFinsuppOrderAddEquiv d x) i = ofLex x i := rfl

/-- Coordinate evaluation of `lexFinsuppOrderAddEquiv`. -/
@[simp, grind =]
theorem lexFinsuppOrderAddEquiv_apply (d : ℕ) (x : Lex (Fin d →₀ ℤ)) (i : Fin d) :
    lexFinsuppOrderAddEquiv d x i = ofLex x i := rfl

/-- Canonical additive homomorphism `Lex (Fin d → ℤ) →+ (Fin d → ℝ)`. -/
def coordMap (d : ℕ) : Lex (Fin d → ℤ) →+ (Fin d → ℝ) :=
  (intPiCastAddHom d).comp (lexPiToPiIntAddEquiv d).toAddMonoidHom

/-- Definitional unfolding of `coordMap`. -/
theorem coordMap_def (d : ℕ) :
    coordMap d = (intPiCastAddHom d).comp (lexPiToPiIntAddEquiv d).toAddMonoidHom := rfl

/-- Coordinate evaluation of `coordMap`. -/
@[simp, grind =]
theorem coordMap_apply (d : ℕ) (x : Lex (Fin d → ℤ)) (i : Fin d) :
    coordMap d x i = (ofLex x i : ℝ) := rfl

/-- An admissible rank-`d` flag valuation on a commutative `K`-algebra `A` is a `K`-algebra
valuation into `Lex (Fin d → ℤ)` whose valuation leaves have dimension at most one over `K`. -/
structure AdmissibleFlagValuation (K A : Type*) [Field K] [CommRing A] [Algebra K A] (d : ℕ)
    extends AlgebraValuation K A (Lex (Fin d → ℤ)) where
  /-- Every leaf of the valuation has dimension at most `1` over `K`. -/
  hasOneDimLeaves' : toAlgebraValuation.HasOneDimLeaves

attribute [ext] AdmissibleFlagValuation

namespace AdmissibleFlagValuation

section Generic

variable {K A : Type*} [Field K] [CommRing A] [Algebra K A] {d : ℕ}

instance instFunLike : FunLike (AdmissibleFlagValuation K A d) A (WithTop (Lex (Fin d → ℤ))) where
  coe v := v.toFun
  coe_injective v₁ v₂ h := by
    ext x
    exact congrFun h x

@[simp, grind =]
theorem coe_toAlgebraValuation (v : AdmissibleFlagValuation K A d) :
    ⇑v.toAlgebraValuation = ⇑v := rfl

theorem hasOneDimLeaves (v : AdmissibleFlagValuation K A d) :
    v.toAlgebraValuation.HasOneDimLeaves :=
  v.hasOneDimLeaves'

/-- Integer lattice projection `A → WithTop (Fin d → ℤ)` sending nonzero sections to `ℤ^d`. -/
noncomputable def coordValuation (v : AdmissibleFlagValuation K A d) (x : A) :
    WithTop (Fin d → ℤ) :=
  (v x).map ofLex

theorem coordValuation_def (v : AdmissibleFlagValuation K A d) (x : A) :
    v.coordValuation x = (v x).map ofLex := rfl

@[simp, grind =]
theorem coordValuation_zero (v : AdmissibleFlagValuation K A d) :
    v.coordValuation 0 = ⊤ := by
  rw [coordValuation_def, ← coe_toAlgebraValuation, v.toAlgebraValuation.map_zero, WithTop.map_top]

@[simp, grind =]
theorem coordValuation_eq_top_iff (v : AdmissibleFlagValuation K A d) {x : A} :
    v.coordValuation x = ⊤ ↔ x = 0 := by
  rw [coordValuation_def, WithTop.map_eq_top_iff, ← coe_toAlgebraValuation]
  exact v.toAlgebraValuation.map_eq_top_iff

@[simp, grind =]
theorem coordValuation_one (v : AdmissibleFlagValuation K A d) :
    v.coordValuation 1 = 0 := by
  rw [coordValuation_def, ← coe_toAlgebraValuation, v.toAlgebraValuation.map_one,
    ← WithTop.coe_zero, WithTop.map_coe]
  rfl

theorem coordValuation_mul (v : AdmissibleFlagValuation K A d) (x y : A) :
    v.coordValuation (x * y) = v.coordValuation x + v.coordValuation y := by
  simp only [coordValuation_def, ← coe_toAlgebraValuation, v.toAlgebraValuation.map_mul]
  cases h₁ : v.toAlgebraValuation x <;> cases h₂ : v.toAlgebraValuation y <;> rfl

theorem coordValuation_smul_of_ne_zero (v : AdmissibleFlagValuation K A d) {c : K} (hc : c ≠ 0)
    (x : A) : v.coordValuation (c • x) = v.coordValuation x := by
  simp only [coordValuation_def, ← coe_toAlgebraValuation,
    v.toAlgebraValuation.map_smul_of_ne_zero hc]

/-- Pullback of an admissible rank-`d` flag valuation along an injective `K`-algebra map. -/
noncomputable def comapAlgHom {B : Type*} [CommRing B] [Algebra K B]
    (v : AdmissibleFlagValuation K A d) (φ : B →ₐ[K] A) (hφ : Function.Injective φ) :
    AdmissibleFlagValuation K B d where
  toAlgebraValuation := v.toAlgebraValuation.comapAlgHom φ hφ
  hasOneDimLeaves' := v.hasOneDimLeaves.comap φ.toLinearMap hφ

theorem comapAlgHom_def {B : Type*} [CommRing B] [Algebra K B]
    (v : AdmissibleFlagValuation K A d) (φ : B →ₐ[K] A) (hφ : Function.Injective φ) :
    v.comapAlgHom φ hφ = ⟨v.toAlgebraValuation.comapAlgHom φ hφ,
      v.hasOneDimLeaves.comap φ.toLinearMap hφ⟩ := rfl

@[simp, grind =]
theorem comapAlgHom_apply {B : Type*} [CommRing B] [Algebra K B]
    (v : AdmissibleFlagValuation K A d) (φ : B →ₐ[K] A) (hφ : Function.Injective φ) (b : B) :
    v.comapAlgHom φ hφ b = v (φ b) := rfl

/-- Transport an `AlgebraValuation` with one-dimensional leaves along an order-preserving additive
equivalence `e : Γ ≃+o Lex (Fin d → ℤ)`. -/
noncomputable def ofOrderAddEquiv {Γ : Type*} [AddCommGroup Γ] [LinearOrder Γ]
    [IsOrderedAddMonoid Γ] (v : AlgebraValuation K A Γ) (hv : v.HasOneDimLeaves)
    (e : Γ ≃+o Lex (Fin d → ℤ)) : AdmissibleFlagValuation K A d where
  toFun x := (v x).map e
  map_zero' := by simp [v.map_zero]
  eq_zero_of_map_eq_top' {x} hx := by
    rw [WithTop.map_eq_top_iff] at hx
    exact v.eq_zero_of_map_eq_top' hx
  min_le_map_add' x y := by
    have h := v.min_le_map_add x y
    have hmono : ∀ {u w : WithTop Γ}, u ≤ w → u.map e ≤ w.map e := by
      intro u w huw
      rcases eq_or_ne w ⊤ with rfl | hw
      · simp
      · obtain ⟨b, rfl⟩ := WithTop.ne_top_iff_exists.mp hw
        obtain ⟨a, rfl⟩ := WithTop.ne_top_iff_exists.mp (ne_top_of_le_ne_top WithTop.coe_ne_top huw)
        simpa using (map_le_map_iff e).mpr (WithTop.coe_le_coe.mp huw)
    rcases eq_or_ne (v x) ⊤ with hx | hx
    · rw [hx, min_top_left] at h
      simp only [hx, WithTop.map_top, min_top_left]
      exact hmono h
    · obtain ⟨a, ha⟩ := WithTop.ne_top_iff_exists.mp hx
      rcases eq_or_ne (v y) ⊤ with hy | hy
      · rw [hy, min_top_right] at h
        simp only [hy, WithTop.map_top, min_top_right]
        exact hmono h
      · obtain ⟨b, hb⟩ := WithTop.ne_top_iff_exists.mp hy
        rcases eq_or_ne (v (x + y)) ⊤ with hxy | hxy
        · simp [hxy]
        · obtain ⟨c, hc⟩ := WithTop.ne_top_iff_exists.mp hxy
          rw [← ha, ← hb, ← hc] at h ⊢
          rw [← WithTop.coe_min, WithTop.coe_le_coe] at h
          rw [WithTop.map_coe, WithTop.map_coe, WithTop.map_coe, ← WithTop.coe_min,
            WithTop.coe_le_coe]
          rcases le_total a b with hab | hba
          · rw [min_eq_left hab] at h
            rw [min_eq_left ((map_le_map_iff e).mpr hab)]
            exact (map_le_map_iff e).mpr h
          · rw [min_eq_right hba] at h
            rw [min_eq_right ((map_le_map_iff e).mpr hba)]
            exact (map_le_map_iff e).mpr h
  map_smul_ne_zero' {c} hc x := by
    simp only [v.map_smul_of_ne_zero hc]
  map_one' := by
    simp [v.map_one]
  map_mul' x y := by
    simp only [v.map_mul]
    cases v x <;> cases v y <;> simp [← WithTop.coe_add, map_add]
  hasOneDimLeaves' := by
    rw [LinearValuation.hasOneDimLeaves_iff]
    intro γ u w hu
    obtain ⟨γ₀, rfl⟩ := e.surjective γ
    obtain ⟨x, rfl⟩ := LinearValuation.leafMk_surjective _ _ u
    obtain ⟨y, rfl⟩ := LinearValuation.leafMk_surjective _ _ w
    have hx_le : (γ₀ : WithTop Γ) ≤ v x.1 := by
      have hx' := x.2
      change (e γ₀ : WithTop (Lex (Fin d → ℤ))) ≤ (v x.1).map e at hx'
      cases hvx : v x.1 with
      | top => simp
      | coe a =>
        rw [hvx, WithTop.map_coe, WithTop.coe_le_coe, map_le_map_iff e] at hx'
        exact WithTop.coe_le_coe.mpr hx'
    have hy_le : (γ₀ : WithTop Γ) ≤ v y.1 := by
      have hy' := y.2
      change (e γ₀ : WithTop (Lex (Fin d → ℤ))) ≤ (v y.1).map e at hy'
      cases hvy : v y.1 with
      | top => simp
      | coe b =>
        rw [hvy, WithTop.map_coe, WithTop.coe_le_coe, map_le_map_iff e] at hy'
        exact WithTop.coe_le_coe.mpr hy'
    have hx_ne_top : (e γ₀ : WithTop (Lex (Fin d → ℤ))) = (v x.1).map e :=
      ((LinearValuation.leafMk_ne_zero_iff _).mp hu).symm
    have hx_eq : v x.1 = (γ₀ : WithTop Γ) := by
      cases hvx : v x.1 with
      | top => simp [hvx] at hx_ne_top
      | coe a =>
        rw [hvx, WithTop.map_coe, WithTop.coe_eq_coe] at hx_ne_top
        rw [WithTop.coe_eq_coe]
        exact (e.injective hx_ne_top).symm
    obtain ⟨c, hc⟩ := hv.exists_lt_map_sub_smul hy_le hx_eq
    change (γ₀ : WithTop Γ) < v (y.1 - c • x.1) at hc
    refine ⟨c, sub_eq_zero.mp ?_⟩
    rw [← LinearMap.map_smul, ← LinearMap.map_sub, LinearValuation.leafMk_eq_zero_iff]
    change (e γ₀ : WithTop (Lex (Fin d → ℤ))) < (v (y.1 - c • x.1)).map e
    cases hsub : v (y.1 - c • x.1) with
    | top => simp
    | coe z =>
      rw [hsub, WithTop.coe_lt_coe] at hc
      rw [WithTop.map_coe, WithTop.coe_lt_coe]
      exact e.strictMono hc

@[simp, grind =]
theorem ofOrderAddEquiv_apply {Γ : Type*} [AddCommGroup Γ] [LinearOrder Γ]
    [IsOrderedAddMonoid Γ] (v : AlgebraValuation K A Γ) (hv : v.HasOneDimLeaves)
    (e : Γ ≃+o Lex (Fin d → ℤ)) (x : A) :
    ofOrderAddEquiv v hv e x = (v x).map e := rfl

end Generic

/-- Canonical admissible rank-`d` flag valuation on the multivariate polynomial ring
`MvPolynomial (Fin d) K` induced by the lexicographic monomial order. -/
noncomputable def ofPolynomialFlag (K : Type*) [Field K] (d : ℕ) :
    AdmissibleFlagValuation K (MvPolynomial (Fin d) K) d :=
  ofOrderAddEquiv (MvPolynomial.lexFlagValuation K d)
    (MvPolynomial.hasOneDimLeaves_lexFlagValuation K d) (lexFinsuppOrderAddEquiv d)

/-- The rational-function flag valuation `lexFlagValFrac K d` has one-dimensional leaves. -/
theorem hasOneDimLeaves_lexFlagValFrac (K : Type*) [Field K] (d : ℕ) :
    (AlgebraicGeometry.CutkoskyProof.lexFlagValFrac K d).HasOneDimLeaves := by
  rw [AlgebraValuation.hasOneDimLeaves_iff_surjective_algebraMap_residueField]
  intro q
  obtain ⟨x, rfl⟩ := IsLocalRing.residue_surjective q
  obtain ⟨c, hc⟩ := AlgebraicGeometry.CutkoskyProof.lexFlagValFrac_exists_sub_gt_zero K d x.2
  refine ⟨c, symm (sub_eq_zero.mp ?_)⟩
  have hmem :
      x - algebraMap K (AlgebraicGeometry.CutkoskyProof.lexFlagValFrac K d).valuationSubring c ∈
        IsLocalRing.maximalIdeal
          (AlgebraicGeometry.CutkoskyProof.lexFlagValFrac K d).valuationSubring := by
    rw [(AlgebraicGeometry.CutkoskyProof.lexFlagValFrac K d).mem_maximalIdeal_valuationSubring_iff]
    exact hc
  change IsLocalRing.residue
      (AlgebraicGeometry.CutkoskyProof.lexFlagValFrac K d).valuationSubring x -
    IsLocalRing.residue
      (AlgebraicGeometry.CutkoskyProof.lexFlagValFrac K d).valuationSubring
      (algebraMap K _ c) = 0
  rw [← map_sub]
  exact (IsLocalRing.residue_eq_zero_iff _).mpr hmem

/-- Canonical admissible rank-`d` flag valuation on the rational function field
`FractionRing (MvPolynomial (Fin d) K)`. -/
noncomputable def ofRatFuncFlag (K : Type*) [Field K] (d : ℕ) :
    AdmissibleFlagValuation K (FractionRing (MvPolynomial (Fin d) K)) d :=
  ofOrderAddEquiv (AlgebraicGeometry.CutkoskyProof.lexFlagValFrac K d)
    (hasOneDimLeaves_lexFlagValFrac K d) (lexFinsuppOrderAddEquiv d)

end AdmissibleFlagValuation

end FlagValuation

/-! ### 2. Norm-Filtered Graded Algebras -/

section NormFiltered

/-- A norm-filtered graded algebra over a number field `K` inside a commutative `K`-algebra `A`
consists of a finite-dimensional graded `K`-linear series `series`, a multiplicative integral
`𝓞 K`-lattice structure `integralSections`, submultiplicative archimedean norms `placeNorm` across
the infinite places of `K`, and a compatible global norm `realExtensionNorm` on `ℝ ⊗[ℤ] series m`.
-/
structure NormFilteredGradedAlgebra (K A : Type*) [Field K] [NumberField K] [CommRing A]
    [Algebra K A] where
  /-- Graded `K`-vector spaces `W_m = H^0(X_K, L_K^{\otimes m})`. -/
  series : ℕ → Submodule K A
  /-- Multiplicative graded linear series structure on `series`. -/
  isGraded : IsGradedLinearSeries series
  /-- Finite-dimensionality of each graded piece `series m` over `K`. -/
  finiteDimensional : ∀ m : ℕ, FiniteDimensional K (series m)
  /-- Integral `𝓞 K`-submodules `M_m \subseteq W_m` of integral global sections. -/
  integralSections : ∀ m : ℕ, Submodule (𝓞 K) (series m)
  /-- The identity section `1` is integral in degree `0`. -/
  one_mem_integral : (⟨1, isGraded.one_mem_zero⟩ : series 0) ∈ integralSections 0
  /-- Multiplication of integral sections is integral. -/
  mul_mem_integral : ∀ {m n : ℕ} {x : series m} {y : series n},
    x ∈ integralSections m → y ∈ integralSections n →
      (⟨x.1 * y.1, isGraded.mul_mem x.2 y.2⟩ : series (m + n)) ∈ integralSections (m + n)
  /-- Each `integralSections m` is finitely generated over `𝓞 K`. -/
  finite_integral : ∀ m : ℕ, Module.Finite (𝓞 K) (integralSections m)
  /-- Integral sections span `series m` over `K`. -/
  span_integral_eq_top : ∀ m : ℕ, Submodule.span K (integralSections m : Set (series m)) = ⊤
  /-- Archimedean sup-norms at each infinite place `w` on `series m`. -/
  placeNorm : ∀ m : ℕ, InfinitePlace K → series m → ℝ
  /-- Nonnegativity of `placeNorm`. -/
  placeNorm_nonneg : ∀ (m : ℕ) (w : InfinitePlace K) (x : series m), 0 ≤ placeNorm m w x
  /-- Triangle inequality for `placeNorm`. -/
  placeNorm_add_le : ∀ (m : ℕ) (w : InfinitePlace K) (x y : series m),
    placeNorm m w (x + y) ≤ placeNorm m w x + placeNorm m w y
  /-- Place-homogeneity `‖c • x‖_w = w(c) * ‖x‖_w` for `c : K`. -/
  placeNorm_smul : ∀ (m : ℕ) (w : InfinitePlace K) (c : K) (x : series m),
    placeNorm m w (c • x) = w c * placeNorm m w x
  /-- Unit section normalization `‖1‖_{0, w} ≤ 1`. -/
  placeNorm_one_le : ∀ w : InfinitePlace K,
    placeNorm 0 w ⟨1, isGraded.one_mem_zero⟩ ≤ 1
  /-- Submultiplicativity of archimedean sup-norms under section multiplication. -/
  placeNorm_mul_le : ∀ (m n : ℕ) (w : InfinitePlace K) (x : series m) (y : series n),
    placeNorm (m + n) w ⟨x.1 * y.1, isGraded.mul_mem x.2 y.2⟩ ≤
      placeNorm m w x * placeNorm n w y
  /-- Global archimedean norm on the real scalar extension `ℝ ⊗[ℤ] (series m)`. -/
  realExtensionNorm : ∀ m : ℕ, Seminorm ℝ (ℝ ⊗[ℤ] (series m))
  /-- Agreement of `realExtensionNorm m` on `1 ⊗ₜ x` with `⨆ w, placeNorm m w x`. -/
  realExtensionNorm_tmul_one : ∀ (m : ℕ) (x : series m),
    realExtensionNorm m ((1 : ℝ) ⊗ₜ[ℤ] x) = ⨆ w : InfinitePlace K, placeNorm m w x
  /-- Definiteness of `realExtensionNorm m` on `ℝ ⊗[ℤ] (series m)`. -/
  realExtensionNorm_eq_zero_iff : ∀ (m : ℕ) (u : ℝ ⊗[ℤ] (series m)),
    realExtensionNorm m u = 0 ↔ u = 0

namespace NormFilteredGradedAlgebra

variable {K A : Type*} [Field K] [NumberField K] [CommRing A] [Algebra K A]

attribute [instance] isGraded finiteDimensional finite_integral

/-- Global archimedean sup-norm `‖x‖_∞ = sup_{w | ∞} ‖x‖_w` of a section `x : L.series m`. -/
noncomputable def sectionNorm (L : NormFilteredGradedAlgebra K A) (m : ℕ) (x : L.series m) : ℝ :=
  L.realExtensionNorm m ((1 : ℝ) ⊗ₜ[ℤ] x)

theorem sectionNorm_def (L : NormFilteredGradedAlgebra K A) (m : ℕ) (x : L.series m) :
    L.sectionNorm m x = L.realExtensionNorm m ((1 : ℝ) ⊗ₜ[ℤ] x) := rfl

theorem sectionNorm_eq_iSup (L : NormFilteredGradedAlgebra K A) (m : ℕ) (x : L.series m) :
    L.sectionNorm m x = ⨆ w : InfinitePlace K, L.placeNorm m w x :=
  L.realExtensionNorm_tmul_one m x

@[simp, grind =]
theorem sectionNorm_zero (L : NormFilteredGradedAlgebra K A) (m : ℕ) :
    L.sectionNorm m 0 = 0 := by
  simp [sectionNorm]

theorem sectionNorm_nonneg (L : NormFilteredGradedAlgebra K A) (m : ℕ) (x : L.series m) :
    0 ≤ L.sectionNorm m x :=
  apply_nonneg (L.realExtensionNorm m) _

theorem sectionNorm_add_le (L : NormFilteredGradedAlgebra K A) (m : ℕ) (x y : L.series m) :
    L.sectionNorm m (x + y) ≤ L.sectionNorm m x + L.sectionNorm m y := by
  simpa only [sectionNorm, TensorProduct.tmul_add] using
    map_add_le_add (L.realExtensionNorm m) _ _

theorem sectionNorm_neg (L : NormFilteredGradedAlgebra K A) (m : ℕ) (x : L.series m) :
    L.sectionNorm m (-x) = L.sectionNorm m x := by
  simp only [sectionNorm, TensorProduct.tmul_neg, map_neg_eq_map]

theorem sectionNorm_intCast_smul (L : NormFilteredGradedAlgebra K A) (m : ℕ) (a : ℤ)
    (x : L.series m) : L.sectionNorm m (a • x) = |(a : ℝ)| * L.sectionNorm m x := by
  rw [sectionNorm, TensorProduct.tmul_smul, ← Int.cast_smul_eq_zsmul ℝ a,
    map_smul_eq_mul (L.realExtensionNorm m), Real.norm_eq_abs, ← sectionNorm_def]

theorem sectionNorm_le_iff (L : NormFilteredGradedAlgebra K A) (m : ℕ) {x : L.series m}
    {r : ℝ} :
    L.sectionNorm m x ≤ r ↔ ∀ w : InfinitePlace K, L.placeNorm m w x ≤ r := by
  rw [sectionNorm_eq_iSup, ciSup_le_iff (Finite.bddAbove_range _)]

theorem sectionNorm_one_le (L : NormFilteredGradedAlgebra K A) :
    L.sectionNorm 0 ⟨1, L.isGraded.one_mem_zero⟩ ≤ 1 := by
  rw [L.sectionNorm_le_iff 0]
  exact L.placeNorm_one_le

theorem sectionNorm_mul_le (L : NormFilteredGradedAlgebra K A) {m n : ℕ} (x : L.series m)
    (y : L.series n) :
    L.sectionNorm (m + n) ⟨x.1 * y.1, L.isGraded.mul_mem x.2 y.2⟩ ≤
      L.sectionNorm m x * L.sectionNorm n y := by
  rw [L.sectionNorm_le_iff (m + n)]
  intro w
  refine (L.placeNorm_mul_le m n w x y).trans ?_
  have hw₁ : L.placeNorm m w x ≤ L.sectionNorm m x := by
    rw [sectionNorm_eq_iSup]
    exact le_ciSup (Finite.bddAbove_range (fun u : InfinitePlace K ↦ L.placeNorm m u x)) w
  have hw₂ : L.placeNorm n w y ≤ L.sectionNorm n y := by
    rw [sectionNorm_eq_iSup]
    exact le_ciSup (Finite.bddAbove_range (fun u : InfinitePlace K ↦ L.placeNorm n u y)) w
  exact mul_le_mul hw₁ hw₂ (L.placeNorm_nonneg n w y) (L.sectionNorm_nonneg m x)

theorem sectionNorm_eq_zero_iff (L : NormFilteredGradedAlgebra K A) (m : ℕ) (x : L.series m) :
    L.sectionNorm m x = 0 ↔ x = 0 := by
  rw [sectionNorm_def, L.realExtensionNorm_eq_zero_iff]
  refine ⟨fun hx ↦ ?_, fun hx ↦ by simp [hx]⟩
  by_contra hne
  let b := Module.Free.chooseBasis K (L.series m)
  obtain ⟨i, hi⟩ : ∃ i, b.repr x i ≠ 0 := by
    by_contra h0
    push Not at h0
    exact hne (b.repr.injective (Finsupp.ext fun a ↦ by simpa using h0 a))
  let bK := Module.Free.chooseBasis ℚ K
  obtain ⟨j, hj⟩ : ∃ j, bK.repr (b.repr x i) j ≠ 0 := by
    by_contra h0
    push Not at h0
    exact hi (bK.repr.injective (Finsupp.ext fun a ↦ by simpa using h0 a))
  let φQ : L.series m →+ ℚ :=
    { toFun := fun v ↦ bK.repr (b.repr v i) j
      map_zero' := by simp
      map_add' := fun u v ↦ by simp }
  let bil : ℝ →ₗ[ℤ] (L.series m →ₗ[ℤ] ℝ) :=
    { toFun := fun r ↦
        { toFun := fun v ↦ r * (φQ v : ℝ)
          map_add' := fun u v ↦ by simp [mul_add]
          map_smul' := fun n v ↦ by simp [zsmul_eq_mul]; ring }
      map_add' := fun r₁ r₂ ↦ by ext v; simp [add_mul]
      map_smul' := fun n r ↦ by ext v; simp [zsmul_eq_mul]; ring }
  have hf_zero : TensorProduct.lift bil ((1 : ℝ) ⊗ₜ[ℤ] x) = 0 := by rw [hx, map_zero]
  have hf_val : TensorProduct.lift bil ((1 : ℝ) ⊗ₜ[ℤ] x) = (φQ x : ℝ) := by
    rw [TensorProduct.lift.tmul]
    simp [bil]
  rw [hf_val, Rat.cast_eq_zero] at hf_zero
  exact hj hf_zero

theorem sectionNorm_pos_of_ne_zero (L : NormFilteredGradedAlgebra K A) (m : ℕ)
    {x : L.series m} (hx : x ≠ 0) : 0 < L.sectionNorm m x :=
  lt_of_le_of_ne (L.sectionNorm_nonneg m x)
    (Ne.symm ((L.sectionNorm_eq_zero_iff m x).not.mpr hx))

/-- Linear boundedness of a norm-filtered graded algebra: nonzero integral sections in degree
`m ≥ 1` have archimedean sup-norm bounded below by `exp (-m * C)`. -/
def IsLinearlyBounded (L : NormFilteredGradedAlgebra K A) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ m : ℕ, 1 ≤ m →
    ∀ x ∈ L.integralSections m, x ≠ 0 → Real.exp (-m * C) ≤ L.sectionNorm m x

theorem isLinearlyBounded_def (L : NormFilteredGradedAlgebra K A) :
    L.IsLinearlyBounded = (∃ C : ℝ, 0 ≤ C ∧ ∀ m : ℕ, 1 ≤ m →
      ∀ x ∈ L.integralSections m, x ≠ 0 → Real.exp (-m * C) ≤ L.sectionNorm m x) := rfl

/-- Boundedness of the rescaled valuation semigroup in `Fin d → ℝ`. -/
def HasBoundedBody (L : NormFilteredGradedAlgebra K A) {d : ℕ}
    (v : AdmissibleFlagValuation K A d) : Prop :=
  Bornology.IsBounded
    ((v.toAlgebraValuation.seriesSemigroup L.series).rescaledPoints (coordMap d))

theorem hasBoundedBody_def (L : NormFilteredGradedAlgebra K A) {d : ℕ}
    (v : AdmissibleFlagValuation K A d) :
    L.HasBoundedBody v = Bornology.IsBounded
      ((v.toAlgebraValuation.seriesSemigroup L.series).rescaledPoints (coordMap d)) := rfl

end NormFilteredGradedAlgebra

end NormFiltered

/-! ### 3. Real Norm Filtration, `t`-Slices, and Convex Okounkov Body Slices -/

section FiltrationSlices

variable {K A : Type*} [Field K] [NumberField K] [CommRing A] [Algebra K A]

namespace NormFilteredGradedAlgebra

/-- Integral sections in degree `m` with archimedean sup-norm at most `exp (-lam)`. -/
def thresholdIntegral (L : NormFilteredGradedAlgebra K A) (m : ℕ) (lam : ℝ) :
    Set (L.series m) :=
  {x ∈ L.integralSections m | L.sectionNorm m x ≤ Real.exp (-lam)}

theorem thresholdIntegral_def (L : NormFilteredGradedAlgebra K A) (m : ℕ) (lam : ℝ) :
    L.thresholdIntegral m lam =
      {x ∈ L.integralSections m | L.sectionNorm m x ≤ Real.exp (-lam)} := rfl

@[simp, grind =]
theorem mem_thresholdIntegral_iff (L : NormFilteredGradedAlgebra K A) {m : ℕ} {lam : ℝ}
    {x : L.series m} :
    x ∈ L.thresholdIntegral m lam ↔
      x ∈ L.integralSections m ∧ L.sectionNorm m x ≤ Real.exp (-lam) :=
  Iff.rfl

theorem thresholdIntegral_anti (L : NormFilteredGradedAlgebra K A) (m : ℕ) :
    Antitone (L.thresholdIntegral m) := by
  intro lam₁ lam₂ hle x hx
  refine ⟨hx.1, hx.2.trans (Real.exp_le_exp.mpr (neg_le_neg hle))⟩

/-- Real log-norm filtration `ℱ^lam W_m = span_K {x ∈ M_m | ‖x‖_∞ ≤ exp (-lam)}` on `L.series m`.
-/
noncomputable def filtration (L : NormFilteredGradedAlgebra K A) (m : ℕ) (lam : ℝ) :
    Submodule K (L.series m) :=
  Submodule.span K (L.thresholdIntegral m lam)

theorem filtration_def (L : NormFilteredGradedAlgebra K A) (m : ℕ) (lam : ℝ) :
    L.filtration m lam = Submodule.span K (L.thresholdIntegral m lam) := rfl

theorem filtration_anti (L : NormFilteredGradedAlgebra K A) (m : ℕ) :
    Antitone (L.filtration m) :=
  fun _ _ hle ↦ Submodule.span_mono (L.thresholdIntegral_anti m hle)

/-- Ambient `K`-submodule `ℱ^lam W_m ⊆ A` in the graded algebra `A`. -/
noncomputable def filtrationSubmodule (L : NormFilteredGradedAlgebra K A) (m : ℕ) (lam : ℝ) :
    Submodule K A :=
  (L.filtration m lam).map (L.series m).subtype

theorem filtrationSubmodule_def (L : NormFilteredGradedAlgebra K A) (m : ℕ) (lam : ℝ) :
    L.filtrationSubmodule m lam = (L.filtration m lam).map (L.series m).subtype := rfl

theorem filtrationSubmodule_le_series (L : NormFilteredGradedAlgebra K A) (m : ℕ) (lam : ℝ) :
    L.filtrationSubmodule m lam ≤ L.series m := by
  rintro x ⟨y, _, rfl⟩
  exact y.2

theorem filtrationSubmodule_anti (L : NormFilteredGradedAlgebra K A) (m : ℕ) :
    Antitone (L.filtrationSubmodule m) :=
  fun _ _ hle ↦ Submodule.map_mono (L.filtration_anti m hle)

theorem one_mem_filtrationSubmodule_zero (L : NormFilteredGradedAlgebra K A) :
    (1 : A) ∈ L.filtrationSubmodule 0 0 := by
  refine ⟨⟨1, L.isGraded.one_mem_zero⟩, Submodule.subset_span ?_, rfl⟩
  rw [mem_thresholdIntegral_iff, neg_zero, Real.exp_zero]
  exact ⟨L.one_mem_integral, L.sectionNorm_one_le⟩

theorem filtrationSubmodule_mul_le (L : NormFilteredGradedAlgebra K A) (m n : ℕ)
    (lam₁ lam₂ : ℝ) :
    L.filtrationSubmodule m lam₁ * L.filtrationSubmodule n lam₂ ≤
      L.filtrationSubmodule (m + n) (lam₁ + lam₂) := by
  rw [Submodule.mul_le]
  rintro a ⟨x, hx, rfl⟩ b ⟨y, hy, rfl⟩
  induction hx using Submodule.span_induction with
  | mem u hu =>
    induction hy using Submodule.span_induction with
    | mem v hv =>
      refine ⟨⟨u.1 * v.1, L.isGraded.mul_mem u.2 v.2⟩, Submodule.subset_span ?_, rfl⟩
      rw [mem_thresholdIntegral_iff] at hu hv ⊢
      refine ⟨L.mul_mem_integral hu.1 hv.1, (L.sectionNorm_mul_le u v).trans ?_⟩
      rw [neg_add, Real.exp_add]
      exact mul_le_mul hu.2 hv.2 (L.sectionNorm_nonneg n v) (Real.exp_pos _).le
    | zero => simp
    | add u₁ u₂ _ _ ih₁ ih₂ =>
      change (u : A) * ((u₁ : A) + (u₂ : A)) ∈ L.filtrationSubmodule (m + n) (lam₁ + lam₂)
      rw [mul_add]
      exact Submodule.add_mem _ ih₁ ih₂
    | smul c w _ ih =>
      change (u : A) * (c • (w : A)) ∈ L.filtrationSubmodule (m + n) (lam₁ + lam₂)
      rw [Algebra.mul_smul_comm]
      exact Submodule.smul_mem _ c ih
  | zero => simp
  | add x₁ x₂ _ _ ih₁ ih₂ =>
    change ((x₁ : A) + (x₂ : A)) * (y : A) ∈ L.filtrationSubmodule (m + n) (lam₁ + lam₂)
    rw [add_mul]
    exact Submodule.add_mem _ ih₁ ih₂
  | smul c u _ ih =>
    change (c • (u : A)) * (y : A) ∈ L.filtrationSubmodule (m + n) (lam₁ + lam₂)
    rw [Algebra.smul_mul_assoc]
    exact Submodule.smul_mem _ c ih

/-- Rescaled `t`-slice `W_m^{(t)} = ℱ^{m * t} W_m` of a norm-filtered graded algebra. -/
noncomputable def slice (L : NormFilteredGradedAlgebra K A) (t : ℝ) (m : ℕ) : Submodule K A :=
  L.filtrationSubmodule m ((m : ℝ) * t)

theorem slice_def (L : NormFilteredGradedAlgebra K A) (t : ℝ) (m : ℕ) :
    L.slice t m = L.filtrationSubmodule m ((m : ℝ) * t) := rfl

theorem slice_le_series (L : NormFilteredGradedAlgebra K A) (t : ℝ) (m : ℕ) :
    L.slice t m ≤ L.series m :=
  L.filtrationSubmodule_le_series m ((m : ℝ) * t)

theorem slice_anti (L : NormFilteredGradedAlgebra K A) : Antitone L.slice := by
  intro t₁ t₂ hle m
  exact L.filtrationSubmodule_anti m (mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg m))

theorem slice_mul_slice_le (L : NormFilteredGradedAlgebra K A) {m n : ℕ} (hmn : 1 ≤ m + n)
    (t₁ t₂ : ℝ) :
    L.slice t₁ m * L.slice t₂ n ≤
      L.slice (((m : ℝ) * t₁ + (n : ℝ) * t₂) / ((m + n : ℕ) : ℝ)) (m + n) := by
  have hpos : (0 : ℝ) < ((m + n : ℕ) : ℝ) := Nat.cast_pos.mpr hmn
  have heq : ((m + n : ℕ) : ℝ) * (((m : ℝ) * t₁ + (n : ℝ) * t₂) / ((m + n : ℕ) : ℝ)) =
      (m : ℝ) * t₁ + (n : ℝ) * t₂ :=
    mul_div_cancel₀ _ hpos.ne'
  change L.filtrationSubmodule m ((m : ℝ) * t₁) * L.filtrationSubmodule n ((n : ℝ) * t₂) ≤
    L.filtrationSubmodule (m + n) (((m + n : ℕ) : ℝ) *
      (((m : ℝ) * t₁ + (n : ℝ) * t₂) / ((m + n : ℕ) : ℝ)))
  rw [heq]
  exact L.filtrationSubmodule_mul_le m n ((m : ℝ) * t₁) ((n : ℝ) * t₂)

/-- Each `t`-slice `L.slice t` forms a graded `K`-linear series. -/
instance isGradedLinearSeries_slice (L : NormFilteredGradedAlgebra K A) (t : ℝ) :
    IsGradedLinearSeries (L.slice t) where
  one_mem_zero := by
    rw [slice_def, Nat.cast_zero, zero_mul]
    exact L.one_mem_filtrationSubmodule_zero
  mul_mem {m n f g} hf hg := by
    rw [slice_def, Nat.cast_add, add_mul]
    exact L.filtrationSubmodule_mul_le m n _ _ (Submodule.mul_mem_mul hf hg)

/-- Every `t`-slice `L.slice t m` is finite-dimensional over `K`. -/
instance finiteDimensional_slice (L : NormFilteredGradedAlgebra K A) (t : ℝ) (m : ℕ) :
    FiniteDimensional K (L.slice t m) :=
  Submodule.finiteDimensional_of_le (L.slice_le_series t m)

/-- Valuation semigroup slice `Γ_t(L̄) = v.seriesSemigroup (L.slice t)` in `Lex (Fin d → ℤ) × ℕ`. -/
noncomputable def semigroupSlice (L : NormFilteredGradedAlgebra K A) {d : ℕ}
    (v : AdmissibleFlagValuation K A d) (t : ℝ) : AddSubmonoid (Lex (Fin d → ℤ) × ℕ) :=
  v.toAlgebraValuation.seriesSemigroup (L.slice t)

theorem semigroupSlice_def (L : NormFilteredGradedAlgebra K A) {d : ℕ}
    (v : AdmissibleFlagValuation K A d) (t : ℝ) :
    L.semigroupSlice v t = v.toAlgebraValuation.seriesSemigroup (L.slice t) := rfl

@[simp, grind =]
theorem mem_semigroupSlice_iff (L : NormFilteredGradedAlgebra K A) {d : ℕ}
    (v : AdmissibleFlagValuation K A d) {t : ℝ} {p : Lex (Fin d → ℤ) × ℕ} :
    p ∈ L.semigroupSlice v t ↔ ∃ f ∈ L.slice t p.2, v f = (p.1 : WithTop (Lex (Fin d → ℤ))) :=
  Iff.rfl

/-- Antitonicity of semigroup slices `t ↦ L.semigroupSlice v t`. -/
theorem semigroupSlice_anti (L : NormFilteredGradedAlgebra K A) {d : ℕ}
    (v : AdmissibleFlagValuation K A d) : Antitone (L.semigroupSlice v) :=
  fun _ _ hle ↦ v.toAlgebraValuation.seriesSemigroup_mono (L.slice_anti hle)

theorem semigroupSlice_le_seriesSemigroup (L : NormFilteredGradedAlgebra K A) {d : ℕ}
    (v : AdmissibleFlagValuation K A d) (t : ℝ) :
    L.semigroupSlice v t ≤ v.toAlgebraValuation.seriesSemigroup L.series :=
  v.toAlgebraValuation.seriesSemigroup_mono (L.slice_le_series t)

/-- Ambient Okounkov body `Δ(L) ⊆ Fin d → ℝ` of the underlying graded linear series `L.series`. -/
noncomputable def okounkovBody (L : NormFilteredGradedAlgebra K A) {d : ℕ}
    (v : AdmissibleFlagValuation K A d) : Set (Fin d → ℝ) :=
  v.toAlgebraValuation.seriesNewtonOkounkovBody L.series (coordMap d)

theorem okounkovBody_def (L : NormFilteredGradedAlgebra K A) {d : ℕ}
    (v : AdmissibleFlagValuation K A d) :
    L.okounkovBody v = v.toAlgebraValuation.seriesNewtonOkounkovBody L.series (coordMap d) := rfl

/-- Okounkov body slice `Δ_t(L̄) ⊆ Fin d → ℝ` at threshold `t : ℝ`. -/
noncomputable def okounkovSlice (L : NormFilteredGradedAlgebra K A) {d : ℕ}
    (v : AdmissibleFlagValuation K A d) (t : ℝ) : Set (Fin d → ℝ) :=
  v.toAlgebraValuation.seriesNewtonOkounkovBody (L.slice t) (coordMap d)

theorem okounkovSlice_def (L : NormFilteredGradedAlgebra K A) {d : ℕ}
    (v : AdmissibleFlagValuation K A d) (t : ℝ) :
    L.okounkovSlice v t =
      v.toAlgebraValuation.seriesNewtonOkounkovBody (L.slice t) (coordMap d) := rfl

theorem okounkovSlice_anti (L : NormFilteredGradedAlgebra K A) {d : ℕ}
    (v : AdmissibleFlagValuation K A d) : Antitone (L.okounkovSlice v) :=
  fun _ _ hle ↦ AddSubmonoid.newtonOkounkovBody_mono (L.semigroupSlice_anti v hle) (coordMap d)

theorem okounkovSlice_subset_okounkovBody (L : NormFilteredGradedAlgebra K A) {d : ℕ}
    (v : AdmissibleFlagValuation K A d) (t : ℝ) :
    L.okounkovSlice v t ⊆ L.okounkovBody v :=
  AddSubmonoid.newtonOkounkovBody_mono (L.semigroupSlice_le_seriesSemigroup v t) (coordMap d)

theorem convex_okounkovBody (L : NormFilteredGradedAlgebra K A) {d : ℕ}
    (v : AdmissibleFlagValuation K A d) : Convex ℝ (L.okounkovBody v) :=
  AddSubmonoid.convex_newtonOkounkovBody _ _

theorem isClosed_okounkovBody (L : NormFilteredGradedAlgebra K A) {d : ℕ}
    (v : AdmissibleFlagValuation K A d) : IsClosed (L.okounkovBody v) :=
  AddSubmonoid.isClosed_newtonOkounkovBody _ _

theorem isBounded_okounkovBody (L : NormFilteredGradedAlgebra K A) {d : ℕ}
    {v : AdmissibleFlagValuation K A d} (hbdd : L.HasBoundedBody v) :
    Bornology.IsBounded (L.okounkovBody v) :=
  AddSubmonoid.isBounded_newtonOkounkovBody hbdd

theorem isCompact_okounkovBody (L : NormFilteredGradedAlgebra K A) {d : ℕ}
    {v : AdmissibleFlagValuation K A d} (hbdd : L.HasBoundedBody v) :
    IsCompact (L.okounkovBody v) :=
  AddSubmonoid.isCompact_newtonOkounkovBody hbdd

theorem convex_okounkovSlice (L : NormFilteredGradedAlgebra K A) {d : ℕ}
    (v : AdmissibleFlagValuation K A d) (t : ℝ) : Convex ℝ (L.okounkovSlice v t) :=
  AddSubmonoid.convex_newtonOkounkovBody _ _

theorem isClosed_okounkovSlice (L : NormFilteredGradedAlgebra K A) {d : ℕ}
    (v : AdmissibleFlagValuation K A d) (t : ℝ) : IsClosed (L.okounkovSlice v t) :=
  AddSubmonoid.isClosed_newtonOkounkovBody _ _

theorem isBounded_okounkovSlice (L : NormFilteredGradedAlgebra K A) {d : ℕ}
    {v : AdmissibleFlagValuation K A d} (hbdd : L.HasBoundedBody v) (t : ℝ) :
    Bornology.IsBounded (L.okounkovSlice v t) :=
  (L.isBounded_okounkovBody hbdd).subset (L.okounkovSlice_subset_okounkovBody v t)

theorem isCompact_okounkovSlice (L : NormFilteredGradedAlgebra K A) {d : ℕ}
    {v : AdmissibleFlagValuation K A d} (hbdd : L.HasBoundedBody v) (t : ℝ) :
    IsCompact (L.okounkovSlice v t) :=
  (L.isCompact_okounkovBody hbdd).of_isClosed_subset (L.isClosed_okounkovSlice v t)
    (L.okounkovSlice_subset_okounkovBody v t)

private lemma rescaled_combo_mem_okounkovSlice_of_rat (L : NormFilteredGradedAlgebra K A) {d : ℕ}
    (v : AdmissibleFlagValuation K A d) {t₁ t₂ : ℝ} {x y : Fin d → ℝ}
    (hx : x ∈ (L.semigroupSlice v t₁).rescaledPoints (coordMap d))
    (hy : y ∈ (L.semigroupSlice v t₂).rescaledPoints (coordMap d))
    {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) :
    ((p : ℝ) / ((p + q : ℕ) : ℝ)) • x + ((q : ℝ) / ((p + q : ℕ) : ℝ)) • y ∈
      L.okounkovSlice v (((p : ℝ) / ((p + q : ℕ) : ℝ)) * t₁ +
        ((q : ℝ) / ((p + q : ℕ) : ℝ)) * t₂) := by
  rw [AddSubmonoid.mem_rescaledPoints_iff] at hx hy
  obtain ⟨m₁, hm₁, γ₁, hγ₁, rfl⟩ := hx
  obtain ⟨m₂, hm₂, γ₂, hγ₂, rfl⟩ := hy
  rw [AddSubmonoid.mem_gradedLevel_iff, mem_semigroupSlice_iff] at hγ₁ hγ₂
  obtain ⟨f₁, hf₁, hvf₁⟩ := hγ₁
  obtain ⟨f₂, hf₂, hvf₂⟩ := hγ₂
  let k₁ : ℕ := p * m₂
  let k₂ : ℕ := q * m₁
  let M : ℕ := k₁ * m₁ + k₂ * m₂
  have hM_eq : M = (p + q) * (m₁ * m₂) := by dsimp [M, k₁, k₂]; ring
  have hM_pos : 1 ≤ M := by rw [hM_eq]; exact Nat.mul_pos (by omega) (Nat.mul_pos hm₁ hm₂)
  have hf₁_pow : f₁ ^ k₁ ∈ L.slice t₁ (k₁ * m₁) :=
    (L.isGradedLinearSeries_slice t₁).pow_mem hf₁ k₁
  have hf₂_pow : f₂ ^ k₂ ∈ L.slice t₂ (k₂ * m₂) :=
    (L.isGradedLinearSeries_slice t₂).pow_mem hf₂ k₂
  have hmul_mem : f₁ ^ k₁ * f₂ ^ k₂ ∈
      L.slice ((((k₁ * m₁ : ℕ) : ℝ) * t₁ + ((k₂ * m₂ : ℕ) : ℝ) * t₂) / (M : ℝ)) M :=
    L.slice_mul_slice_le hM_pos t₁ t₂ (Submodule.mul_mem_mul hf₁_pow hf₂_pow)
  have hτ_eq : (((k₁ * m₁ : ℕ) : ℝ) * t₁ + ((k₂ * m₂ : ℕ) : ℝ) * t₂) / (M : ℝ) =
      ((p : ℝ) / ((p + q : ℕ) : ℝ)) * t₁ + ((q : ℝ) / ((p + q : ℕ) : ℝ)) * t₂ := by
    have hm12 : (m₁ : ℝ) * (m₂ : ℝ) ≠ 0 := by positivity
    have hpq : ((p + q : ℕ) : ℝ) ≠ 0 := by positivity
    have hM_cast : (M : ℝ) = ((p + q : ℕ) : ℝ) * ((m₁ : ℝ) * (m₂ : ℝ)) := by
      exact_mod_cast hM_eq
    have hk1_cast : ((k₁ * m₁ : ℕ) : ℝ) = (p : ℝ) * ((m₁ : ℝ) * (m₂ : ℝ)) := by
      simp only [k₁, Nat.cast_mul]; ring
    have hk2_cast : ((k₂ * m₂ : ℕ) : ℝ) = (q : ℝ) * ((m₁ : ℝ) * (m₂ : ℝ)) := by
      simp only [k₂, Nat.cast_mul]; ring
    rw [hM_cast, hk1_cast, hk2_cast]
    field_simp
  rw [hτ_eq] at hmul_mem
  have hv_prod : v (f₁ ^ k₁ * f₂ ^ k₂) =
      ((k₁ • γ₁ + k₂ • γ₂ : Lex (Fin d → ℤ)) : WithTop (Lex (Fin d → ℤ))) := by
    rw [← v.coe_toAlgebraValuation, v.toAlgebraValuation.map_mul, v.toAlgebraValuation.map_pow,
      v.toAlgebraValuation.map_pow, v.coe_toAlgebraValuation, hvf₁, hvf₂]
    simp only [WithTop.coe_add, WithTop.coe_nsmul]
  have hres : ((M : ℝ)⁻¹) • coordMap d (k₁ • γ₁ + k₂ • γ₂) ∈
      L.okounkovSlice v (((p : ℝ) / ((p + q : ℕ) : ℝ)) * t₁ +
        ((q : ℝ) / ((p + q : ℕ) : ℝ)) * t₂) := by
    refine AddSubmonoid.rescaledPoints_subset_newtonOkounkovBody _ _ ?_
    rw [AddSubmonoid.mem_rescaledPoints_iff]
    exact ⟨M, hM_pos, k₁ • γ₁ + k₂ • γ₂,
      (AddSubmonoid.mem_gradedLevel_iff ..).mpr
        ((L.mem_semigroupSlice_iff v).mpr ⟨f₁ ^ k₁ * f₂ ^ k₂, hmul_mem, hv_prod⟩), rfl⟩
  have hvec : ((M : ℝ)⁻¹) • coordMap d (k₁ • γ₁ + k₂ • γ₂) =
      ((p : ℝ) / ((p + q : ℕ) : ℝ)) • (((m₁ : ℝ)⁻¹) • coordMap d γ₁) +
        ((q : ℝ) / ((p + q : ℕ) : ℝ)) • (((m₂ : ℝ)⁻¹) • coordMap d γ₂) := by
    rw [map_add, map_nsmul, map_nsmul, smul_add,
      ← Nat.cast_smul_eq_nsmul ℝ k₁, ← Nat.cast_smul_eq_nsmul ℝ k₂,
      smul_smul, smul_smul, smul_smul, smul_smul]
    have hm₁0 : (m₁ : ℝ) ≠ 0 := by positivity
    have hm₂0 : (m₂ : ℝ) ≠ 0 := by positivity
    have hpq0 : ((p + q : ℕ) : ℝ) ≠ 0 := by positivity
    have hM0 : (M : ℝ) ≠ 0 := by positivity
    have hM_cast : (M : ℝ) = ((p + q : ℕ) : ℝ) * ((m₁ : ℝ) * (m₂ : ℝ)) := by
      exact_mod_cast hM_eq
    congr 1
    · congr 1
      rw [hM_cast]
      simp only [k₁, Nat.cast_mul]
      field_simp
    · congr 1
      rw [hM_cast]
      simp only [k₂, Nat.cast_mul]
      field_simp
  rwa [← hvec]

private lemma rat_combo_mem_okounkovSlice (L : NormFilteredGradedAlgebra K A) {d : ℕ}
    (v : AdmissibleFlagValuation K A d) {t₁ t₂ : ℝ} {x y : Fin d → ℝ}
    (hx : x ∈ L.okounkovSlice v t₁) (hy : y ∈ L.okounkovSlice v t₂)
    {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) :
    ((p : ℝ) / ((p + q : ℕ) : ℝ)) • x + ((q : ℝ) / ((p + q : ℕ) : ℝ)) • y ∈
      L.okounkovSlice v (((p : ℝ) / ((p + q : ℕ) : ℝ)) * t₁ +
        ((q : ℝ) / ((p + q : ℕ) : ℝ)) * t₂) := by
  let a : ℝ := (p : ℝ) / ((p + q : ℕ) : ℝ)
  let b : ℝ := (q : ℝ) / ((p + q : ℕ) : ℝ)
  let τ : ℝ := a * t₁ + b * t₂
  rw [okounkovSlice_def, AlgebraValuation.seriesNewtonOkounkovBody_def,
    AddSubmonoid.newtonOkounkovBody_eq_closure_rescaledPoints] at hx hy ⊢
  let F : (Fin d → ℝ) × (Fin d → ℝ) → (Fin d → ℝ) := fun z ↦ a • z.1 + b • z.2
  have hF_cont : Continuous F := by
    change Continuous (fun z : (Fin d → ℝ) × (Fin d → ℝ) ↦ a • z.1 + b • z.2)
    fun_prop
  have hmem_prod : (x, y) ∈
      closure ((L.semigroupSlice v t₁).rescaledPoints (coordMap d)) ×ˢ
        closure ((L.semigroupSlice v t₂).rescaledPoints (coordMap d)) := ⟨hx, hy⟩
  rw [← closure_prod_eq] at hmem_prod
  refine (IsClosed.closure_subset_iff isClosed_closure).mpr ?_
    (image_closure_subset_closure_image hF_cont (Set.mem_image_of_mem F hmem_prod))
  rintro _ ⟨⟨u, w⟩, ⟨hu, hw⟩, rfl⟩
  have hres := rescaled_combo_mem_okounkovSlice_of_rat L v hu hw hp hq
  rw [okounkovSlice_def, AlgebraValuation.seriesNewtonOkounkovBody_def,
    AddSubmonoid.newtonOkounkovBody_eq_closure_rescaledPoints] at hres
  exact hres

private lemma exists_rat_seq_combo_ge {t₁ t₂ θ : ℝ} (hθ₀ : 0 < θ) (hθ₁ : θ < 1) :
    ∃ r : ℕ → ℚ, (∀ n, 0 < r n ∧ r n < 1) ∧
      Tendsto (fun n ↦ (r n : ℝ)) atTop (𝓝 θ) ∧
      ∀ n, (1 - θ) * t₁ + θ * t₂ ≤ (1 - (r n : ℝ)) * t₁ + (r n : ℝ) * t₂ := by
  rcases le_total t₂ t₁ with h21 | h12
  · have h_ex : ∀ n : ℕ, ∃ q : ℚ,
        max (0 : ℝ) (θ - 1 / ((n : ℝ) + 1)) < (q : ℝ) ∧ (q : ℝ) < θ := by
      intro n
      obtain ⟨z, ⟨q, rfl⟩, hz⟩ := Rat.denseRange_cast.exists_between
        (max_lt hθ₀ (sub_lt_self θ (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1))))
      exact ⟨q, hz⟩
    choose r hr_low hr_high using h_ex
    refine ⟨r, fun n ↦ ⟨Rat.cast_pos.mp ((le_max_left (0 : ℝ) _).trans_lt (hr_low n)),
      by exact_mod_cast (hr_high n).trans hθ₁⟩, ?_, fun n ↦ ?_⟩
    · have hlow_lim :
          Tendsto (fun n : ℕ ↦ max (0 : ℝ) (θ - 1 / ((n : ℝ) + 1))) atTop (𝓝 θ) := by
        have hsub : Tendsto (fun n : ℕ ↦ θ - 1 / ((n : ℝ) + 1)) atTop (𝓝 θ) := by
          simpa only [sub_zero] using (tendsto_const_nhds (x := θ)).sub
            ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop
              (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
        simpa only [max_eq_right hθ₀.le] using (tendsto_const_nhds (x := (0 : ℝ))).max hsub
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le hlow_lim tendsto_const_nhds
        (fun n ↦ (hr_low n).le) (fun n ↦ (hr_high n).le)
    · have hrn : (r n : ℝ) ≤ θ := (hr_high n).le
      nlinarith
  · have h_ex : ∀ n : ℕ, ∃ q : ℚ,
        θ < (q : ℝ) ∧ (q : ℝ) < min (1 : ℝ) (θ + 1 / ((n : ℝ) + 1)) := by
      intro n
      obtain ⟨z, ⟨q, rfl⟩, hz⟩ := Rat.denseRange_cast.exists_between
        (lt_min hθ₁ (lt_add_of_pos_right θ (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1))))
      exact ⟨q, hz⟩
    choose r hr_low hr_high using h_ex
    refine ⟨r, fun n ↦ ⟨Rat.cast_pos.mp (hθ₀.trans (hr_low n)),
      by exact_mod_cast (hr_high n).trans_le (min_le_left (1 : ℝ) _)⟩, ?_, fun n ↦ ?_⟩
    · have hhigh_lim :
          Tendsto (fun n : ℕ ↦ min (1 : ℝ) (θ + 1 / ((n : ℝ) + 1))) atTop (𝓝 θ) := by
        have hadd : Tendsto (fun n : ℕ ↦ θ + 1 / ((n : ℝ) + 1)) atTop (𝓝 θ) := by
          simpa only [add_zero] using (tendsto_const_nhds (x := θ)).add
            ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop
              (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
        simpa only [min_eq_right hθ₁.le] using (tendsto_const_nhds (x := (1 : ℝ))).min hadd
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hhigh_lim
        (fun n ↦ (hr_low n).le) (fun n ↦ (hr_high n).le)
    · have hrn : θ ≤ (r n : ℝ) := (hr_low n).le
      nlinarith

/-- **Submultiplicative convexity across Okounkov body slices**: for all `t₁, t₂ : ℝ` and
`0 ≤ θ ≤ 1`, `(1 - θ) • Δ_{t₁} + θ • Δ_{t₂} ⊆ Δ_{(1 - θ) * t₁ + θ * t₂}`. -/
theorem smul_okounkovSlice_add_smul_okounkovSlice_subset (L : NormFilteredGradedAlgebra K A)
    {d : ℕ} (v : AdmissibleFlagValuation K A d) {t₁ t₂ θ : ℝ} (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1) :
    (1 - θ) • L.okounkovSlice v t₁ + θ • L.okounkovSlice v t₂ ⊆
      L.okounkovSlice v ((1 - θ) * t₁ + θ * t₂) := by
  rintro _ ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, rfl⟩
  rcases eq_or_lt_of_le hθ₀ with rfl | hθ_pos
  · simp [hx]
  rcases eq_or_lt_of_le hθ₁ with rfl | hθ_lt
  · simp [hy]
  let τ : ℝ := (1 - θ) * t₁ + θ * t₂
  obtain ⟨r, hr01, hr_lim, hr_ge⟩ := exists_rat_seq_combo_ge (t₁ := t₁) (t₂ := t₂) hθ_pos hθ_lt
  have hmem_seq : ∀ n : ℕ, (1 - (r n : ℝ)) • x + (r n : ℝ) • y ∈ L.okounkovSlice v τ := by
    intro n
    have hnum_pos : 0 < (r n).num := Rat.num_pos.mpr (hr01 n).1
    have hnum_lt_den : (r n).num < ((r n).den : ℤ) := by
      have hden_pos : (0 : ℚ) < ((r n).den : ℚ) := Nat.cast_pos.mpr (r n).pos
      have hdiv : ((r n).num : ℚ) / ((r n).den : ℚ) < 1 := by
        rw [Rat.num_div_den]
        exact (hr01 n).2
      exact_mod_cast (div_lt_one hden_pos).mp hdiv
    let p : ℕ := (r n).num.toNat
    let q : ℕ := (r n).den - p
    have hp1 : 1 ≤ p := by omega
    have hq1 : 1 ≤ q := by omega
    have hpq_eq : p + q = (r n).den := by omega
    have hp_cast : (p : ℝ) = ((r n).num : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg hnum_pos.le
    have hpq_cast : ((p + q : ℕ) : ℝ) = ((r n).den : ℝ) := by
      exact_mod_cast hpq_eq
    have hr_div : (r n : ℝ) = (p : ℝ) / ((p + q : ℕ) : ℝ) := by
      rw [hp_cast, hpq_cast, Rat.cast_def]
    have h1r_div : 1 - (r n : ℝ) = (q : ℝ) / ((p + q : ℕ) : ℝ) := by
      rw [hr_div]
      have hpq0 : ((p + q : ℕ) : ℝ) ≠ 0 := by positivity
      field_simp
      rw [Nat.cast_add]
      ring
    have hpq_comm : ((p + q : ℕ) : ℝ) = ((q + p : ℕ) : ℝ) := by rw [Nat.add_comm p q]
    have hcomb : (1 - (r n : ℝ)) • x + (r n : ℝ) • y =
        ((q : ℝ) / ((q + p : ℕ) : ℝ)) • x + ((p : ℝ) / ((q + p : ℕ) : ℝ)) • y := by
      rw [h1r_div, hr_div, hpq_comm]
    rw [hcomb]
    refine L.okounkovSlice_anti v ?_ (rat_combo_mem_okounkovSlice L v hx hy hq1 hp1)
    have hle := hr_ge n
    rw [h1r_div, hr_div, hpq_comm] at hle
    linarith
  have htend : Tendsto (fun n : ℕ ↦ (1 - (r n : ℝ)) • x + (r n : ℝ) • y) atTop
      (𝓝 ((1 - θ) • x + θ • y)) :=
    ((tendsto_const_nhds.sub hr_lim).smul_const x).add (hr_lim.smul_const y)
  exact (L.isClosed_okounkovSlice v τ).mem_of_tendsto htend (Eventually.of_forall hmem_seq)

private theorem exists_mem_filtration_aux (L : NormFilteredGradedAlgebra K A) (m : ℕ)
    (x : L.series m) : ∃ lam : ℝ, (x : A) ∈ L.filtrationSubmodule m lam := by
  have hx : x ∈ Submodule.span K (L.integralSections m : Set (L.series m)) := by
    rw [L.span_integral_eq_top m]
    trivial
  induction hx using Submodule.span_induction with
  | mem u hu =>
    refine ⟨-Real.log (L.sectionNorm m u + 1), ⟨u, Submodule.subset_span ?_, rfl⟩⟩
    rw [mem_thresholdIntegral_iff, neg_neg, Real.exp_log (by linarith [L.sectionNorm_nonneg m u])]
    exact ⟨hu, le_add_of_nonneg_right zero_le_one⟩
  | zero => exact ⟨0, ⟨0, Submodule.zero_mem _, rfl⟩⟩
  | add x₁ x₂ _ _ ih₁ ih₂ =>
    obtain ⟨lam₁, h₁⟩ := ih₁
    obtain ⟨lam₂, h₂⟩ := ih₂
    exact ⟨min lam₁ lam₂, Submodule.add_mem _
      (L.filtrationSubmodule_anti m (min_le_left _ _) h₁)
      (L.filtrationSubmodule_anti m (min_le_right _ _) h₂)⟩
  | smul c u _ ih =>
    obtain ⟨lam, h⟩ := ih
    exact ⟨lam, Submodule.smul_mem _ c h⟩

/-- Every section `f ∈ L.series m` belongs to `L.filtrationSubmodule m lam` for some `lam : ℝ`. -/
theorem exists_mem_filtration_of_mem_series (L : NormFilteredGradedAlgebra K A) {m : ℕ} {f : A}
    (hf : f ∈ L.series m) : ∃ lam : ℝ, f ∈ L.filtrationSubmodule m lam :=
  exists_mem_filtration_aux L m ⟨f, hf⟩

/-- Positive-degree exhaustion of the ambient valuation semigroup by `L.semigroupSlice v t`. -/
theorem mem_iUnion_semigroupSlice_iff_of_pos (L : NormFilteredGradedAlgebra K A) {d : ℕ}
    (v : AdmissibleFlagValuation K A d) {γ : Lex (Fin d → ℤ)} {m : ℕ} (hm : 1 ≤ m) :
    (γ, m) ∈ (⋃ t : ℝ, (L.semigroupSlice v t : Set (Lex (Fin d → ℤ) × ℕ))) ↔
      (γ, m) ∈ v.toAlgebraValuation.seriesSemigroup L.series := by
  rw [mem_iUnion]
  constructor
  · rintro ⟨t, ht⟩
    exact L.semigroupSlice_le_seriesSemigroup v t ht
  · intro hγm
    rw [AlgebraValuation.mem_seriesSemigroup_iff] at hγm
    obtain ⟨f, hf, hvf⟩ := hγm
    obtain ⟨lam, hlam⟩ := L.exists_mem_filtration_of_mem_series hf
    refine ⟨lam / (m : ℝ), (L.mem_semigroupSlice_iff v).mpr ⟨f, ?_, hvf⟩⟩
    have hm0 : (m : ℝ) * (lam / (m : ℝ)) = lam :=
      mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (by omega))
    rw [slice_def, hm0]
    exact hlam

/-- Exhaustion of the ambient valuation semigroup by the slices `L.semigroupSlice v t` when
`L.series 0 ≤ 1`. -/
theorem iUnion_semigroupSlice_eq (L : NormFilteredGradedAlgebra K A) {d : ℕ}
    (v : AdmissibleFlagValuation K A d) (hW0 : L.series 0 ≤ 1) :
    (⋃ t : ℝ, (L.semigroupSlice v t : Set (Lex (Fin d → ℤ) × ℕ))) =
      (v.toAlgebraValuation.seriesSemigroup L.series : Set (Lex (Fin d → ℤ) × ℕ)) := by
  ext ⟨γ, m⟩
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rw [mem_iUnion]
    constructor
    · rintro ⟨t, ht⟩
      exact L.semigroupSlice_le_seriesSemigroup v t ht
    · intro hγ0
      rw [SetLike.mem_coe, AlgebraValuation.mem_seriesSemigroup_iff] at hγ0
      obtain ⟨f, hf, hvf⟩ := hγ0
      obtain ⟨c, rfl⟩ := Submodule.mem_one.mp (hW0 hf)
      have hf_mem : algebraMap K A c ∈ L.filtrationSubmodule 0 0 := by
        simpa only [Algebra.smul_def, mul_one] using
          Submodule.smul_mem _ c L.one_mem_filtrationSubmodule_zero
      refine ⟨0, (L.mem_semigroupSlice_iff v).mpr ⟨algebraMap K A c, ?_, hvf⟩⟩
      rw [slice_def, Nat.cast_zero, zero_mul]
      exact hf_mem
  · exact L.mem_iUnion_semigroupSlice_iff_of_pos v hm

/-- The union `⋃ t : ℝ, L.okounkovSlice v t` is convex. -/
theorem convex_iUnion_okounkovSlice (L : NormFilteredGradedAlgebra K A) {d : ℕ}
    (v : AdmissibleFlagValuation K A d) : Convex ℝ (⋃ t : ℝ, L.okounkovSlice v t) := by
  refine Directed.convex_iUnion (fun t₁ t₂ ↦ ⟨min t₁ t₂,
    L.okounkovSlice_anti v (min_le_left _ _), L.okounkovSlice_anti v (min_le_right _ _)⟩)
    (fun t ↦ L.convex_okounkovSlice v t)

/-- Closure of the union of Okounkov body slices equals the ambient Okounkov body `Δ(L)`. -/
theorem closure_iUnion_okounkovSlice_eq (L : NormFilteredGradedAlgebra K A) {d : ℕ}
    (v : AdmissibleFlagValuation K A d) :
    closure (⋃ t : ℝ, L.okounkovSlice v t) = L.okounkovBody v := by
  refine subset_antisymm ((L.isClosed_okounkovBody v).closure_subset_iff.mpr
    (iUnion_subset fun t ↦ L.okounkovSlice_subset_okounkovBody v t)) ?_
  rw [okounkovBody_def, AlgebraValuation.seriesNewtonOkounkovBody_def,
    AddSubmonoid.newtonOkounkovBody_eq_closure_rescaledPoints]
  refine closure_mono fun x hx ↦ ?_
  rw [AddSubmonoid.mem_rescaledPoints_iff] at hx
  obtain ⟨m, hm, γ, hγ, rfl⟩ := hx
  have hmem := (L.mem_iUnion_semigroupSlice_iff_of_pos v hm).mpr hγ
  rw [mem_iUnion] at hmem
  obtain ⟨t, ht⟩ := hmem
  exact mem_iUnion.mpr ⟨t, AddSubmonoid.rescaledPoints_subset_newtonOkounkovBody _ _
    ((AddSubmonoid.mem_rescaledPoints_iff ..).mpr ⟨m, hm, γ, ht, rfl⟩)⟩

/-- Interior of the union of Okounkov body slices equals the interior of `Δ(L)`. -/
theorem interior_iUnion_okounkovSlice_eq (L : NormFilteredGradedAlgebra K A) {d : ℕ}
    (v : AdmissibleFlagValuation K A d) :
    interior (⋃ t : ℝ, L.okounkovSlice v t) = interior (L.okounkovBody v) := by
  rw [← L.closure_iUnion_okounkovSlice_eq v]
  exact (L.convex_iUnion_okounkovSlice v).interior_closure.symm

/-- **Boucksom–Chen group generation lemma**: if the ambient valuation semigroup generates
`Lex (Fin d → ℤ) × ℤ` as an additive group and `Δ_{t₁}` is nonempty for some `t₁ > t`, then
`Γ_t(L̄)` also generates `Lex (Fin d → ℤ) × ℤ`. -/
theorem group_closure_semigroupSlice_eq_top (L : NormFilteredGradedAlgebra K A) {d : ℕ}
    (v : AdmissibleFlagValuation K A d)
    (hgen : AddSubgroup.closure (Prod.map id (Nat.cast : ℕ → ℤ) ''
      (v.toAlgebraValuation.seriesSemigroup L.series : Set (Lex (Fin d → ℤ) × ℕ))) = ⊤)
    {t : ℝ} (hne : ∃ t₁ : ℝ, t < t₁ ∧ (L.okounkovSlice v t₁).Nonempty) :
    AddSubgroup.closure (Prod.map id (Nat.cast : ℕ → ℤ) ''
      (L.semigroupSlice v t : Set (Lex (Fin d → ℤ) × ℕ))) = ⊤ := by
  obtain ⟨t₁, ht₁, x₁, hx₁⟩ := hne
  rw [okounkovSlice_def, AlgebraValuation.seriesNewtonOkounkovBody_def,
    AddSubmonoid.newtonOkounkovBody_eq_closure_rescaledPoints] at hx₁
  obtain ⟨y₁, hy₁, _⟩ := Metric.mem_closure_iff.mp hx₁ 1 one_pos
  rw [AddSubmonoid.mem_rescaledPoints_iff] at hy₁
  obtain ⟨m₁, hm₁, γ₁, hγ₁, rfl⟩ := hy₁
  rw [AddSubmonoid.mem_gradedLevel_iff, AlgebraValuation.mem_seriesSemigroup_iff] at hγ₁
  obtain ⟨s₁, hs₁, hvs₁⟩ := hγ₁
  let H := AddSubgroup.closure (Prod.map id (Nat.cast : ℕ → ℤ) ''
    (L.semigroupSlice v t : Set (Lex (Fin d → ℤ) × ℕ)))
  have hle_H : AddSubgroup.closure (Prod.map id (Nat.cast : ℕ → ℤ) ''
      (v.toAlgebraValuation.seriesSemigroup L.series : Set (Lex (Fin d → ℤ) × ℕ))) ≤ H := by
    rw [AddSubgroup.closure_le]
    rintro _ ⟨⟨γ, m⟩, hγm, rfl⟩
    rw [SetLike.mem_coe, AlgebraValuation.mem_seriesSemigroup_iff] at hγm
    obtain ⟨s, hs, hvs⟩ := hγm
    obtain ⟨lam, hlam⟩ := L.exists_mem_filtration_of_mem_series hs
    have hdiff : 0 < (m₁ : ℝ) * (t₁ - t) := mul_pos (Nat.cast_pos.mpr hm₁) (sub_pos.mpr ht₁)
    obtain ⟨k, hk⟩ := exists_nat_gt (((m : ℝ) * t - lam) / ((m₁ : ℝ) * (t₁ - t)))
    have hle_lam : ((m + k * m₁ : ℕ) : ℝ) * t ≤ lam + (k : ℝ) * ((m₁ : ℝ) * t₁) := by
      have hk' : (m : ℝ) * t - lam < (k : ℝ) * ((m₁ : ℝ) * (t₁ - t)) :=
        (div_lt_iff₀ hdiff).mp hk
      push_cast
      linarith
    have hs₁_pow : s₁ ^ k ∈ L.filtrationSubmodule (k * m₁) ((k : ℝ) * ((m₁ : ℝ) * t₁)) := by
      have hpow := (L.isGradedLinearSeries_slice t₁).pow_mem hs₁ k
      rw [slice_def, Nat.cast_mul, mul_assoc] at hpow
      exact hpow
    have hprod : s * s₁ ^ k ∈ L.slice t (m + k * m₁) := by
      rw [slice_def]
      exact L.filtrationSubmodule_anti (m + k * m₁) hle_lam
        (L.filtrationSubmodule_mul_le m (k * m₁) lam ((k : ℝ) * ((m₁ : ℝ) * t₁))
          (Submodule.mul_mem_mul hlam hs₁_pow))
    have hv_prod : v (s * s₁ ^ k) =
        ((γ + k • γ₁ : Lex (Fin d → ℤ)) : WithTop (Lex (Fin d → ℤ))) := by
      change v.toAlgebraValuation (s * s₁ ^ k) = _
      rw [v.toAlgebraValuation.map_mul, v.toAlgebraValuation.map_pow, hvs, hvs₁]
      simp only [WithTop.coe_add, WithTop.coe_nsmul]
    have hmem_prod : (Prod.map id (Nat.cast : ℕ → ℤ) (γ + k • γ₁, m + k * m₁)) ∈ H :=
      AddSubgroup.subset_closure ⟨(γ + k • γ₁, m + k * m₁),
        (L.mem_semigroupSlice_iff v).mpr ⟨s * s₁ ^ k, hprod, hv_prod⟩, rfl⟩
    have hmem_one : (Prod.map id (Nat.cast : ℕ → ℤ) (γ₁, m₁)) ∈ H :=
      AddSubgroup.subset_closure ⟨(γ₁, m₁),
        (L.mem_semigroupSlice_iff v).mpr ⟨s₁, L.slice_anti ht₁.le m₁ hs₁, hvs₁⟩, rfl⟩
    have hsub : Prod.map id (Nat.cast : ℕ → ℤ) (γ, m) =
        Prod.map id (Nat.cast : ℕ → ℤ) (γ + k • γ₁, m + k * m₁) -
          k • Prod.map id (Nat.cast : ℕ → ℤ) (γ₁, m₁) := by
      ext <;> simp [Prod.map, nsmul_eq_mul]; ring
    rw [hsub]
    exact H.sub_mem hmem_prod (H.nsmul_mem hmem_one k)
  exact top_unique (hgen ▸ hle_H)

private noncomputable abbrev stdLatticePi (d : ℕ) : Submodule ℤ (Fin d → ℝ) :=
  Submodule.span ℤ (Set.range (Pi.basisFun ℝ (Fin d)))

private noncomputable abbrev latticeInterPi {d : ℕ} (K : Set (Fin d → ℝ)) (m : ℕ) :
    Set (Fin d → ℝ) :=
  K ∩ (m : ℝ)⁻¹ • (stdLatticePi d : Set (Fin d → ℝ))

private lemma intPiCastAddHom_injective (d : ℕ) : Function.Injective (intPiCastAddHom d) :=
  fun _ _ h ↦ funext fun i ↦ Int.cast_injective (congrFun h i)

private lemma range_intPiCastAddHom_eq_zspan (d : ℕ) :
    Set.range (intPiCastAddHom d) = (stdLatticePi d : Set (Fin d → ℝ)) := by
  ext v
  rw [SetLike.mem_coe, Module.Basis.mem_span_iff_repr_mem]
  simp only [Pi.basisFun_repr, Set.mem_range, algebraMap_int_eq, Int.coe_castRingHom]
  refine ⟨fun ⟨x, hx⟩ i ↦ ⟨x i, hx ▸ intPiCastAddHom_apply d x i⟩, fun h ↦ ?_⟩
  choose x hx using h
  exact ⟨x, funext fun i ↦ (intPiCastAddHom_apply d x i).trans (hx i)⟩

private lemma exists_sub_of_closure_eq_top {M G : Type*} [AddCommMonoid M] [AddCommGroup G]
    {S : AddSubmonoid M} {φ : M →+ G} (hgen : AddSubgroup.closure (φ '' (S : Set M)) = ⊤)
    (z : G) :
    ∃ a ∈ S, ∃ b ∈ S, φ a - φ b = z := by
  let H : AddSubgroup G :=
    { carrier := {w | ∃ a ∈ S, ∃ b ∈ S, φ a - φ b = w}
      zero_mem' := ⟨0, S.zero_mem, 0, S.zero_mem, by simp⟩
      add_mem' := fun ⟨a₁, ha₁, b₁, hb₁, h₁⟩ ⟨a₂, ha₂, b₂, hb₂, h₂⟩ ↦
        ⟨a₁ + a₂, S.add_mem ha₁ ha₂, b₁ + b₂, S.add_mem hb₁ hb₂,
          by rw [map_add, map_add, add_sub_add_comm, h₁, h₂]⟩
      neg_mem' := fun ⟨a, ha, b, hb, h⟩ ↦ ⟨b, hb, a, ha, by rw [← h, neg_sub]⟩ }
  have hle : AddSubgroup.closure (φ '' (S : Set M)) ≤ H := (AddSubgroup.closure_le H).mpr
    fun _ ⟨a, ha, h⟩ ↦ ⟨a, ha, 0, S.zero_mem, by rw [map_zero, sub_zero, h]⟩
  exact (SetLike.ext_iff.mp (top_unique (hgen ▸ hle)) z).mpr trivial

private lemma tendsto_lattice_inter_card_div_pow {d : ℕ} {K : Set (Fin d → ℝ)}
    (hbdd : Bornology.IsBounded K) (hcl : IsClosed K) (hconv : Convex ℝ K) :
    Tendsto (fun m : ℕ ↦ (Nat.card ↑(latticeInterPi K m) : ℝ) / (m : ℝ) ^ d)
      atTop (nhds (volume.real K)) := by
  simpa using tendsto_card_div_pow_atTop_volume K hbdd hcl.measurableSet (hconv.addHaar_frontier _)

private lemma finite_and_ncard_le_natCard_inter {d : ℕ} {S : AddSubmonoid ((Fin d → ℤ) × ℕ)}
    (hbdd : Bornology.IsBounded (S.rescaledPoints (intPiCastAddHom d))) {m : ℕ} (hm : 1 ≤ m) :
    (S.gradedLevel m).Finite ∧
      (S.gradedLevel m).ncard ≤ Nat.card ↑(latticeInterPi (S.newtonOkounkovBody
        (intPiCastAddHom d)) m) := by
  have hminv : (m : ℝ)⁻¹ ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.mpr (by omega))
  have hfin_inter : (latticeInterPi (S.newtonOkounkovBody (intPiCastAddHom d)) m).Finite := by
    rw [latticeInterPi, ← Submodule.coe_pointwise_smul, ZSpan.smul _ hminv]
    exact ZSpan.setFinite_inter _ (S.isBounded_newtonOkounkovBody hbdd)
  let φ : (Fin d → ℤ) → (Fin d → ℝ) := fun x ↦ (m : ℝ)⁻¹ • intPiCastAddHom d x
  have hφ_inj : Function.Injective φ := fun _ _ hxy ↦
    intPiCastAddHom_injective d (smul_right_injective (Fin d → ℝ) hminv hxy)
  have hmaps : MapsTo φ (S.gradedLevel m)
      (latticeInterPi (S.newtonOkounkovBody (intPiCastAddHom d)) m) := fun x hx ↦
    ⟨S.rescaledPoints_subset_newtonOkounkovBody _
      (S.scaledLevel_subset_rescaledPoints _ hm
        (AddSubmonoid.mem_scaledLevel_iff.mpr ⟨x, hx, rfl⟩)),
      range_intPiCastAddHom_eq_zspan d ▸ smul_mem_smul_set ⟨x, rfl⟩⟩
  refine ⟨(hfin_inter.preimage hφ_inj.injOn).subset hmaps, ?_⟩
  rw [← Set.ncard_image_of_injective _ hφ_inj, ← Nat.card_coe_set_eq]
  exact Set.ncard_le_ncard hmaps.image_subset hfin_inter

private lemma exists_conductor_of_finset_level {d : ℕ} {S : AddSubmonoid ((Fin d → ℤ) × ℕ)}
    (hgen : AddSubgroup.closure
      (Prod.map id (Nat.cast : ℕ → ℤ) '' (S : Set ((Fin d → ℤ) × ℕ))) = ⊤)
    {q : ℕ} (hq : 1 ≤ q) (B : Finset (Fin d → ℤ)) (hBS : ∀ a ∈ B, a ∈ S.gradedLevel q) :
    ∃ (m₀ : ℕ) (shift : ℕ → Fin d → ℤ), ∀ r < q, ∀ s ≥ 1, ∀ x : Fin d → ℤ,
      ((s * q : ℕ) : ℝ)⁻¹ • intPiCastAddHom d x ∈
        convexHull ℝ ((q : ℝ)⁻¹ • (intPiCastAddHom d '' (B : Set (Fin d → ℤ)))) →
      x + shift r ∈ S.gradedLevel (s * q + m₀ + r) := by
  classical
  let φ : (Fin d → ℤ) × ℕ →+ (Fin d → ℤ) × ℤ :=
    { toFun := fun p ↦ (p.1, p.2), map_zero' := rfl, map_add' := fun _ _ ↦ by ext <;> simp }
  have hφ_inj : Function.Injective φ := fun ⟨_, _⟩ ⟨_, _⟩ h ↦
    Prod.ext (Prod.ext_iff.mp h).1 (Nat.cast_injective (Prod.ext_iff.mp h).2)
  have hgen' : AddSubgroup.closure (φ '' (S : Set ((Fin d → ℤ) × ℕ))) = ⊤ :=
    (funext fun ⟨_, _⟩ ↦ rfl : (φ : _ → _) = Prod.map id (Nat.cast : ℕ → ℤ)).symm ▸ hgen
  let R : Fin d → ℤ := fun i ↦ ∑ a ∈ B, |a i|
  let M : ℤ := (B.card : ℤ) * (q : ℤ)
  let hfin_Ω := (Set.Finite.pi' fun i ↦ Set.finite_Icc (-R i) (R i)).prod (Set.finite_Icc 0 M)
  let Ωf : Finset ((Fin d → ℤ) × ℤ) := hfin_Ω.toFinset
  choose g hgS h hhS hgh using fun z : (Fin d → ℤ) × ℤ ↦ exists_sub_of_closure_eq_top hgen' z
  choose cp hcpS cm hcmS hcpm using fun r : ℕ ↦ exists_sub_of_closure_eq_top hgen' (0, (r : ℤ))
  let h_star := ∑ z ∈ Ωf, h z
  let base_all := h_star + ∑ r' ∈ Finset.range q, cm r'
  let dr_pair := fun r ↦ h_star + cp r + ∑ r' ∈ (Finset.range q).erase r, cm r'
  refine ⟨base_all.2, fun r ↦ (dr_pair r).1, fun r hr s hs x hxP ↦ ?_⟩
  have hxP' : (s : ℝ)⁻¹ • intPiCastAddHom d x ∈
      convexHull ℝ ((B.image (intPiCastAddHom d) : Finset (Fin d → ℝ)) : Set (Fin d → ℝ)) := by
    rw [convexHull_smul] at hxP; obtain ⟨u, hu, heq⟩ := hxP
    have hsq : ((s * q : ℕ) : ℝ)⁻¹ • intPiCastAddHom d x = (q : ℝ)⁻¹ • (s : ℝ)⁻¹ •
      intPiCastAddHom d x := by rw [Nat.cast_mul, mul_inv, mul_comm, smul_smul]
    simpa [Finset.coe_image, ← smul_right_injective _ (inv_ne_zero (by positivity : (q : ℝ) ≠ 0))
      (heq.trans hsq)] using hu
  obtain ⟨w_img, hw_nn, hw_sum, hw_comb⟩ := Finset.mem_convexHull'.mp hxP'
  rw [Finset.sum_image (fun _ _ _ _ h' ↦ intPiCastAddHom_injective d h')] at hw_sum hw_comb
  let α : (Fin d → ℤ) → ℝ := fun a ↦ (s : ℝ) * w_img (intPiCastAddHom d a)
  have hα_nn : ∀ a ∈ B, 0 ≤ α a := fun a ha ↦
    mul_nonneg (Nat.cast_nonneg s) (hw_nn _ (Finset.mem_image_of_mem _ ha))
  have hα_sum : ∑ a ∈ B, α a = (s : ℝ) := by simp only [α, ← Finset.mul_sum, hw_sum, mul_one]
  have hα_vec : ∑ a ∈ B, α a • intPiCastAddHom d a = intPiCastAddHom d x := by
    simpa only [Finset.smul_sum, smul_inv_smul₀ (by positivity : (s : ℝ) ≠ 0), α, mul_smul] using
      congrArg ((s : ℝ) • ·) hw_comb
  let y_vec : Fin d → ℤ := ∑ a ∈ B, (⌊α a⌋₊ : ℤ) • a
  let y_deg : ℕ := (∑ a ∈ B, ⌊α a⌋₊) * q
  have hy_memS : (y_vec, y_deg) ∈ S := by
    have hsumS : ∑ a ∈ B, ⌊α a⌋₊ • (a, q) ∈ S := S.sum_mem fun a ha ↦ S.nsmul_mem (hBS a ha) _
    rwa [show ∑ a ∈ B, ⌊α a⌋₊ • (a, q) = (y_vec, y_deg) by
      ext i <;> simp [y_vec, y_deg, Prod.fst_sum, Prod.snd_sum, smul_eq_mul, Finset.sum_mul]]
      at hsumS
  let y_rem : (Fin d → ℤ) × ℤ := (x - y_vec, (s : ℤ) * (q : ℤ) - (y_deg : ℤ))
  have hy_rem_Ω : y_rem ∈ Ωf := by
    rw [hfin_Ω.mem_toFinset]
    have hreal_snd : (y_rem.2 : ℝ) = (∑ a ∈ B, (α a - (⌊α a⌋₊ : ℝ))) * (q : ℝ) := by
      rw [Finset.sum_sub_distrib, hα_sum]; simp [y_rem, y_deg, sub_mul]
    refine ⟨fun i ↦ abs_le.mp ?_, ?_, ?_⟩
    · have hi := congrFun hα_vec i
      simp only [Finset.sum_apply, Pi.smul_apply, intPiCastAddHom_apply, smul_eq_mul] at hi
      have hy_i : ((y_vec i : ℤ) : ℝ) = ∑ a ∈ B, (⌊α a⌋₊ : ℝ) * a i := by simp [y_vec, zsmul_eq_mul]
      have hreal_fst : ((x i - y_vec i : ℤ) : ℝ) = ∑ a ∈ B, (α a - (⌊α a⌋₊ : ℝ)) * (a i : ℝ) := by
        rw [Int.cast_sub, ← hi, hy_i, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun a _ ↦ (sub_mul _ _ _).symm
      have habs : |((x i - y_vec i : ℤ) : ℝ)| ≤ R i := by
        rw [hreal_fst]; refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        simp only [R, Int.cast_sum, Int.cast_abs, abs_mul]
        refine Finset.sum_le_sum fun a ha ↦ ?_
        rw [abs_of_nonneg (sub_nonneg.mpr (Nat.floor_le (hα_nn a ha)))]
        exact mul_le_of_le_one_left (abs_nonneg _) (by linarith [Nat.lt_floor_add_one (α a)])
      exact_mod_cast habs
    · exact_mod_cast hreal_snd ▸ mul_nonneg (Finset.sum_nonneg fun a ha ↦ sub_nonneg.mpr
        (Nat.floor_le (hα_nn a ha))) (Nat.cast_nonneg q)
    · have hsum_le : ∑ a ∈ B, (α a - (⌊α a⌋₊ : ℝ)) ≤ (B.card : ℝ) := by
        simpa only [Finset.sum_const, nsmul_eq_mul, mul_one] using Finset.sum_le_sum
          (g := fun _ ↦ (1 : ℝ)) fun a _ ↦ by linarith [Nat.lt_floor_add_one (α a)]
      have hle_M : (y_rem.2 : ℝ) ≤ M := by
        rw [hreal_snd]; simpa only [M, Int.cast_mul, Int.cast_natCast] using
          mul_le_mul_of_nonneg_right hsum_le (Nat.cast_nonneg q)
      exact_mod_cast hle_M
  let elem := (y_vec, y_deg) + (g y_rem + ∑ z ∈ Ωf.erase y_rem, h z) +
    (cp r + ∑ r' ∈ (Finset.range q).erase r, cm r')
  have helemS : elem ∈ S := S.add_mem (S.add_mem hy_memS (S.add_mem (hgS y_rem)
    (S.sum_mem fun z _ ↦ hhS z))) (S.add_mem (hcpS r) (S.sum_mem fun r' _ ↦ hcmS r'))
  suffices hφ_eq : φ elem = φ (x + (dr_pair r).1, s * q + base_all.2 + r) from
    AddSubmonoid.mem_gradedLevel_iff.mpr (hφ_inj hφ_eq ▸ helemS)
  have hsum_h : φ (h y_rem) + ∑ z ∈ Ωf.erase y_rem, φ (h z) = φ h_star := by
    rw [Finset.add_sum_erase Ωf (fun z ↦ φ (h z)) hy_rem_Ω, ← map_sum]
  have hsum_cm := Finset.add_sum_erase _ (fun r' ↦ φ (cm r')) (Finset.mem_range.mpr hr)
  have hdr_eq : φ (dr_pair r) = φ base_all + (0, (r : ℤ)) := by
    have h1 : φ (dr_pair r) = φ h_star + (φ (cm r) + ∑ r' ∈ (Finset.range q).erase r, φ (cm r')) +
        (φ (cp r) - φ (cm r)) := by simp only [dr_pair, map_add, map_sum]; abel
    rw [h1, hsum_cm, hcpm r]; simp [base_all, map_add, map_sum]
  have hrem_eq : φ (g y_rem) + ∑ z ∈ Ωf.erase y_rem, φ (h z) = y_rem + φ h_star := by
    calc φ (g y_rem) + ∑ z ∈ Ωf.erase y_rem, φ (h z)
        = (φ (g y_rem) - φ (h y_rem)) + (φ (h y_rem) + ∑ z ∈ Ωf.erase y_rem, φ (h z)) := by abel
      _ = y_rem + φ h_star := by rw [hgh y_rem, hsum_h]
  have helem_φ : φ elem = φ (y_vec, y_deg) + (y_rem + φ (dr_pair r)) := by
    simp only [elem, dr_pair, map_add, map_sum, hrem_eq]; abel
  rw [helem_φ, hdr_eq]; ext i
  · have hdr1 := congrFun (congrArg Prod.fst hdr_eq) i
    simp only [φ, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Prod.fst_add, Pi.add_apply, Pi.zero_apply,
      add_zero] at hdr1
    change y_vec i + ((x i - y_vec i) + (base_all.1 i + 0)) = x i + (dr_pair r).1 i; linarith
  · change (y_deg : ℤ) + (((s : ℤ) * (q : ℤ) - (y_deg : ℤ)) + ((base_all.2 : ℤ) + (r : ℤ))) =
      ((s * q + base_all.2 + r : ℕ) : ℤ); push_cast; ring

private lemma tendsto_mul_div_div_self (m₀ q : ℕ) (hq : 1 ≤ q) :
    Tendsto (fun m : ℕ ↦ ((q * ((m - m₀) / q) : ℕ) : ℝ) / (m : ℝ)) atTop (nhds 1) := by
  have hlow : Tendsto (fun m : ℕ ↦ (1 : ℝ) - ((m₀ + q : ℕ) : ℝ) / (m : ℝ)) atTop (nhds 1) := by
    simpa only [sub_zero] using tendsto_const_nhds.sub
      ((tendsto_const_nhds (x := ((m₀ + q : ℕ) : ℝ))).div_atTop tendsto_natCast_atTop_atTop)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop (m₀ + q + 1)] with m hm
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
    have hnat : m ≤ q * ((m - m₀) / q) + (m₀ + q) := by
      have := Nat.mod_lt (m - m₀) (by omega : 0 < q)
      have := Nat.div_add_mod (m - m₀) q; omega
    have hcast : (m : ℝ) ≤ ((q * ((m - m₀) / q) : ℕ) : ℝ) + ((m₀ + q : ℕ) : ℝ) := mod_cast hnat
    rw [one_sub_div hm_pos.ne']; exact div_le_div_of_nonneg_right (by linarith) hm_pos.le
  · filter_upwards [eventually_ge_atTop 1] with m hm
    exact (div_le_one (Nat.cast_pos.mpr hm)).mpr
      (by exact_mod_cast (Nat.mul_div_le (m - m₀) q).trans (Nat.sub_le m m₀))

private lemma tendsto_ncard_gradedLevel_div_pow_volume_real {d : ℕ}
    {S : AddSubmonoid ((Fin d → ℤ) × ℕ)}
    (hbdd : Bornology.IsBounded (S.rescaledPoints (intPiCastAddHom d)))
    (hgen : AddSubgroup.closure
      (Prod.map id (Nat.cast : ℕ → ℤ) '' (S : Set ((Fin d → ℤ) × ℕ))) = ⊤) :
    Tendsto (fun m : ℕ ↦ ((S.gradedLevel m).ncard : ℝ) / (m : ℝ) ^ d)
      atTop (nhds (volume.real (S.newtonOkounkovBody (intPiCastAddHom d)))) := by
  classical
  refine tendsto_order.mpr ⟨fun b hb ↦ ?_, fun b hb ↦ ?_⟩
  · rcases lt_or_ge b 0 with hb_neg | hb0
    · exact Eventually.of_forall fun m ↦ hb_neg.trans_le (by positivity)
    obtain ⟨q, hq1, hb_P⟩ := exists_level_volume_gt_semigroup hbdd hb0 hb
    let hfin_q := (finite_and_ncard_le_natCard_inter hbdd hq1).1
    let B := hfin_q.toFinset
    have hB_coe : (B : Set (Fin d → ℤ)) = S.gradedLevel q := hfin_q.coe_toFinset
    obtain ⟨m₀, shift, hshift⟩ :=
      exists_conductor_of_finset_level hgen hq1 B (fun _ ha ↦ hfin_q.mem_toFinset.mp ha)
    let P : Set (Fin d → ℝ) := convexHull ℝ (S.scaledLevel (intPiCastAddHom d) q)
    have hP_compact : IsCompact P := ((by rw [AddSubmonoid.scaledLevel_def, ← hB_coe]; exact
      (B.finite_toSet.image _).smul_set : (S.scaledLevel _ q).Finite)).isCompact_convexHull ℝ
    have hP_card := tendsto_lattice_inter_card_div_pow hP_compact.isBounded hP_compact.isClosed
      (convex_convexHull ℝ _)
    let qm : ℕ → ℕ := fun m ↦ q * ((m - m₀) / q)
    have hsq_atTop : Tendsto qm atTop atTop := tendsto_atTop.mpr fun N ↦ eventually_atTop.mpr
      ⟨N + m₀ + q, fun m hm ↦ by
        dsimp only [qm]; have := Nat.mod_lt (m - m₀) (by omega : 0 < q)
        have := Nat.div_add_mod (m - m₀) q; omega⟩
    have hlow_tendsto : Tendsto (fun m : ℕ ↦ ((Nat.card ↑(latticeInterPi P (qm m)) : ℝ) /
        (qm m : ℝ) ^ d) * ((qm m : ℝ) / (m : ℝ)) ^ d) atTop (nhds (volume.real P)) := by
      simpa only [Function.comp_def, one_pow, mul_one] using
        (hP_card.comp hsq_atTop).mul ((tendsto_mul_div_div_self m₀ q hq1).pow d)
    filter_upwards [(tendsto_order.mp hlow_tendsto).1 b hb_P, eventually_ge_atTop (m₀ + q)] with
      m hm_gt hm_ge
    refine hm_gt.trans_le ?_
    let s : ℕ := (m - m₀) / q; let r : ℕ := (m - m₀) % q; let L_s := latticeInterPi P (q * s)
    have hs1 : 1 ≤ s := (Nat.le_div_iff_mul_le (by omega : 0 < q)).mpr (by omega)
    have hr_lt : r < q := Nat.mod_lt (m - m₀) (by omega)
    have hqs_eq : q * s = s * q := Nat.mul_comm q s
    have hm_eq : s * q + m₀ + r = m := by
      rw [← hqs_eq]; dsimp only [s, r]; have := Nat.div_add_mod (m - m₀) q; omega
    have hqs_pos : (0 : ℝ) < ((q * s : ℕ) : ℝ) := Nat.cast_pos.mpr (by positivity)
    have hcard_le : Nat.card ↑L_s ≤ (S.gradedLevel m).ncard := by
      have hmem_z (v : ↑L_s) : ∃ x, ((q * s : ℕ) : ℝ)⁻¹ • intPiCastAddHom d x = v.1 := by
        obtain ⟨u, huL, huv⟩ := v.2.2; rw [← range_intPiCastAddHom_eq_zspan d] at huL
        obtain ⟨x, rfl⟩ := huL; exact ⟨x, huv⟩
      choose xz hxz using hmem_z
      let ψ : ↑L_s → Fin d → ℤ := fun v ↦ xz v + shift r
      have hψ_inj : Function.Injective ψ := fun v₁ v₂ hv ↦ Subtype.ext <| by
        rw [← hxz v₁, ← hxz v₂, add_right_cancel hv]
      have himg_sub : Set.range ψ ⊆ S.gradedLevel m := by
        rintro _ ⟨v, rfl⟩
        have hvP : ((s * q : ℕ) : ℝ)⁻¹ • intPiCastAddHom d (xz v) ∈
            convexHull ℝ ((q : ℝ)⁻¹ • (intPiCastAddHom d '' (B : Set (Fin d → ℤ)))) := by
          rw [← hqs_eq, hB_coe, ← AddSubmonoid.scaledLevel_def, hxz v]; exact v.2.1
        simpa only [ψ, hm_eq] using hshift r hr_lt s hs1 (xz v) hvP
      rw [← Set.ncard_univ, ← Set.ncard_image_of_injective Set.univ hψ_inj, Set.image_univ]
      exact Set.ncard_le_ncard himg_sub (finite_and_ncard_le_natCard_inter hbdd (by omega)).1
    change ((Nat.card ↑L_s : ℝ) / ((q * s : ℕ) : ℝ) ^ d) * (((q * s : ℕ) : ℝ) / (m : ℝ)) ^ d ≤
      ((S.gradedLevel m).ncard : ℝ) / (m : ℝ) ^ d
    rw [div_pow, div_mul_div_cancel₀ (pow_ne_zero d hqs_pos.ne')]; gcongr
  · have hbody_lim := tendsto_lattice_inter_card_div_pow (S.isBounded_newtonOkounkovBody hbdd)
      (S.isClosed_newtonOkounkovBody _) (S.convex_newtonOkounkovBody _)
    filter_upwards [(tendsto_order.mp hbody_lim).2 b hb, eventually_ge_atTop 1] with m hm_lt hm1
    have hle : ((S.gradedLevel m).ncard : ℝ) / (m : ℝ) ^ d ≤
        (Nat.card ↑(latticeInterPi (S.newtonOkounkovBody (intPiCastAddHom d)) m) : ℝ) /
          (m : ℝ) ^ d := by gcongr; exact (finite_and_ncard_le_natCard_inter hbdd hm1).2
    exact lt_of_le_of_lt hle hm_lt

private lemma tendsto_series_finrank_div_pow_div_factorial {k R : Type*} [Field k] [CommRing R]
    [Algebra k R] {d : ℕ} (v : AlgebraValuation k R (Lex (Fin d → ℤ))) (W : ℕ → Submodule k R)
    [IsGradedLinearSeries W] (hv : v.HasOneDimLeaves)
    (hfin : ∀ m : ℕ, 1 ≤ m → FiniteDimensional k (W m))
    (hbdd : Bornology.IsBounded ((v.seriesSemigroup W).rescaledPoints
      ((intPiCastAddHom d).comp (lexPiToPiIntAddEquiv d).toAddMonoidHom)))
    (hgen : AddSubgroup.closure (Prod.map id (Nat.cast : ℕ → ℤ) ''
      (v.seriesSemigroup W : Set (Lex (Fin d → ℤ) × ℕ))) = ⊤) :
    Tendsto (fun m : ℕ ↦ (Module.finrank k (W m) : ℝ) / ((m : ℝ) ^ d / (Nat.factorial d : ℝ)))
      atTop (nhds ((Nat.factorial d : ℝ) * volume.real (v.seriesNewtonOkounkovBody W
        ((intPiCastAddHom d).comp (lexPiToPiIntAddEquiv d).toAddMonoidHom)))) := by
  let e := lexPiToPiIntAddEquiv d
  let S' := (v.seriesSemigroup W).map (e.toAddMonoidHom.prodMap (AddMonoidHom.id ℕ))
  have hbdd' : Bornology.IsBounded (S'.rescaledPoints (intPiCastAddHom d)) :=
    (AddSubmonoid.rescaledPoints_map_prodMap (v.seriesSemigroup W) e.toAddMonoidHom
      (intPiCastAddHom d)).symm ▸ hbdd
  have hgen' : AddSubgroup.closure
      (Prod.map id (Nat.cast : ℕ → ℤ) '' (S' : Set ((Fin d → ℤ) × ℕ))) = ⊤ := by
    let E_eq : Lex (Fin d → ℤ) × ℤ ≃+ (Fin d → ℤ) × ℤ := e.prodCongr (AddEquiv.refl ℤ)
    refine top_unique fun y _ ↦ ?_
    have himg := AddSubgroup.mem_map_of_mem E_eq.toAddMonoidHom (hgen ▸ trivial : E_eq.symm y ∈
      AddSubgroup.closure (Prod.map id (Nat.cast : ℕ → ℤ) ''
        (v.seriesSemigroup W : Set (Lex (Fin d → ℤ) × ℕ))))
    rw [AddMonoidHom.map_closure] at himg
    have hset : E_eq.toAddMonoidHom '' (Prod.map id (Nat.cast : ℕ → ℤ) ''
        (v.seriesSemigroup W : Set (Lex (Fin d → ℤ) × ℕ))) =
        Prod.map id (Nat.cast : ℕ → ℤ) '' (S' : Set ((Fin d → ℤ) × ℕ)) := by
      ext ⟨u, z⟩; simp only [S', AddSubmonoid.coe_map, ← image_comp]
      exact exists_congr fun ⟨_, _⟩ ↦ Iff.rfl
    rwa [hset, show E_eq.toAddMonoidHom (E_eq.symm y) = y from E_eq.apply_symm_apply y] at himg
  have hlim := tendsto_ncard_gradedLevel_div_pow_volume_real hbdd' hgen'
  rw [(AddSubmonoid.newtonOkounkovBody_map_prodMap (v.seriesSemigroup W)
      e.toAddMonoidHom (intPiCastAddHom d)).trans (v.seriesNewtonOkounkovBody_def W _).symm] at hlim
  refine (hlim.const_mul (Nat.factorial d : ℝ)).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with m hm
  have hfd := hfin m hm
  have hcard_eq : (S'.gradedLevel m).ncard = Module.finrank k (W m) := by
    rw [AddSubmonoid.gradedLevel_map_prodMap, AddEquiv.coe_toAddMonoidHom,
      Set.ncard_image_of_injective _ e.injective]
    exact v.ncard_gradedLevel_seriesSemigroup_eq_finrank W hv m
  rw [hcard_eq, div_div_eq_mul_div, mul_comm (Module.finrank k (W m) : ℝ), mul_div_assoc]

/-- **Khovanskii–Lazarsfeld–Mustaţă slice volume theorem**: for every `t : ℝ` below the maximal
threshold, `finrank K (L.slice t m) / (m ^ d / d!)` converges to `d! * volume.real (Δ_t(L̄))`. -/
theorem tendsto_finrank_slice_div_pow_div_factorial (L : NormFilteredGradedAlgebra K A) {d : ℕ}
    (v : AdmissibleFlagValuation K A d) (hbdd : L.HasBoundedBody v)
    (hgen : AddSubgroup.closure (Prod.map id (Nat.cast : ℕ → ℤ) ''
      (v.toAlgebraValuation.seriesSemigroup L.series : Set (Lex (Fin d → ℤ) × ℕ))) = ⊤)
    {t : ℝ} (hne : ∃ t₁ : ℝ, t < t₁ ∧ (L.okounkovSlice v t₁).Nonempty) :
    Tendsto (fun m : ℕ ↦ (Module.finrank K (L.slice t m) : ℝ) /
        ((m : ℝ) ^ d / (Nat.factorial d : ℝ)))
      atTop (𝓝 ((Nat.factorial d : ℝ) * volume.real (L.okounkovSlice v t))) := by
  have hbdd_slice : Bornology.IsBounded
      ((v.toAlgebraValuation.seriesSemigroup (L.slice t)).rescaledPoints (coordMap d)) :=
    hbdd.subset (AddSubmonoid.rescaledPoints_mono (L.semigroupSlice_le_seriesSemigroup v t) _)
  exact tendsto_series_finrank_div_pow_div_factorial v.toAlgebraValuation (L.slice t)
    v.hasOneDimLeaves (fun m _ ↦ L.finiteDimensional_slice t m) hbdd_slice
    (L.group_closure_semigroupSlice_eq_top v hgen hne)

/-- **Khovanskii–Lazarsfeld–Mustaţă ambient volume theorem** for `L.series`. -/
theorem tendsto_finrank_series_div_pow_div_factorial (L : NormFilteredGradedAlgebra K A) {d : ℕ}
    (v : AdmissibleFlagValuation K A d) (hbdd : L.HasBoundedBody v)
    (hgen : AddSubgroup.closure (Prod.map id (Nat.cast : ℕ → ℤ) ''
      (v.toAlgebraValuation.seriesSemigroup L.series : Set (Lex (Fin d → ℤ) × ℕ))) = ⊤) :
    Tendsto (fun m : ℕ ↦ (Module.finrank K (L.series m) : ℝ) /
        ((m : ℝ) ^ d / (Nat.factorial d : ℝ)))
      atTop (𝓝 ((Nat.factorial d : ℝ) * volume.real (L.okounkovBody v))) := by
  rw [L.okounkovBody_def v, coordMap_def d]
  exact tendsto_series_finrank_div_pow_div_factorial v.toAlgebraValuation L.series
    v.hasOneDimLeaves (fun m _ ↦ L.finiteDimensional m) hbdd hgen

/-- Under linear boundedness with constant `C`, all slices above `C` vanish for `m ≥ 1`. -/
theorem slice_eq_bot_of_lt (L : NormFilteredGradedAlgebra K A) {C : ℝ}
    (hC : ∀ m : ℕ, 1 ≤ m → ∀ x ∈ L.integralSections m, x ≠ 0 →
      Real.exp (-m * C) ≤ L.sectionNorm m x)
    {t : ℝ} (ht : C < t) {m : ℕ} (hm : 1 ≤ m) :
    L.slice t m = ⊥ := by
  rw [eq_bot_iff]
  rintro y ⟨x, hx, rfl⟩
  suffices hx0 : x = 0 by simp [hx0]
  have hspan_bot : L.filtration m ((m : ℝ) * t) = ⊥ := by
    rw [filtration_def, Submodule.span_eq_bot]
    intro u hu
    rw [mem_thresholdIntegral_iff] at hu
    by_contra hu0
    have h1 := hC m hm u hu.1 hu0
    have h2 := hu.2
    have hlt : -((m : ℝ) * t) < -(m : ℝ) * C := by
      have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
      nlinarith
    have hexp : Real.exp (-((m : ℝ) * t)) < Real.exp (-(m : ℝ) * C) :=
      Real.exp_lt_exp.mpr hlt
    linarith
  rw [hspan_bot] at hx
  exact (Submodule.mem_bot K).mp hx

/-- Under linear boundedness with constant `C`, `L.okounkovSlice v t = ∅` for all `t > C`. -/
theorem okounkovSlice_eq_empty_of_lt (L : NormFilteredGradedAlgebra K A) {d : ℕ}
    (v : AdmissibleFlagValuation K A d) {C : ℝ}
    (hC : ∀ m : ℕ, 1 ≤ m → ∀ x ∈ L.integralSections m, x ≠ 0 →
      Real.exp (-m * C) ≤ L.sectionNorm m x)
    {t : ℝ} (ht : C < t) :
    L.okounkovSlice v t = ∅ := by
  rw [okounkovSlice_def, AlgebraValuation.seriesNewtonOkounkovBody_def,
    AddSubmonoid.newtonOkounkovBody_eq_closure_rescaledPoints]
  suffices h : (v.toAlgebraValuation.seriesSemigroup (L.slice t)).rescaledPoints (coordMap d) = ∅ by
    rw [h, closure_empty]
  rw [AddSubmonoid.rescaledPoints_def, iUnion_eq_empty]
  intro m
  rw [iUnion_eq_empty]
  intro hm
  rw [Set.eq_empty_iff_forall_notMem]
  rintro x ⟨y, ⟨γ, hγ, rfl⟩, rfl⟩
  rw [AddSubmonoid.mem_gradedLevel_iff, AlgebraValuation.mem_seriesSemigroup_iff] at hγ
  obtain ⟨f, hf, hvf⟩ := hγ
  rw [L.slice_eq_bot_of_lt hC ht hm, Submodule.mem_bot] at hf
  rw [hf, v.toAlgebraValuation.map_zero] at hvf
  exact WithTop.top_ne_coe hvf

end NormFilteredGradedAlgebra

end FiltrationSlices

end AlgebraicGeometry.ArithmeticOkounkovFujita
