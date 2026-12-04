module

public import PaperLib.NumberTheory.FaltingsMordell.CurveFiniteness
public import Mathlib.NumberTheory.FLT.Basic
public import TauCeti.AlgebraicGeometry.Curves.PlaneCurve.Basic

import TauCeti.AlgebraicGeometry.Curves.PlaneCurve.Genus
import TauCeti.RingTheory.MvPolynomial.CommonZero

/-!
# Smooth Projective Plane Curves, the Fermat Curve, and Filaseta's Multiples Theorem

This module connects `HasFaltingsMordell K` and Faltings's theorem
(`hasFaltingsMordell_of_numberField`, `hasFaltingsMordell_rat`) to smooth projective plane curves
`C_G = Proj (K[X₀, X₁, X₂] ⧸ (G))` (`TauCeti.AlgebraicGeometry.projectivePlaneCurve hG`),
specializes to the Fermat curve `X₀ⁿ + X₁ⁿ - X₂ⁿ = 0`, and deduces unconditional
`@[megatheorem_corollary]` forms of Mordell's finiteness corollary and Filaseta's 1984 asymptotic
multiples theorem alongside (under standard Lean axioms) base-case and sharpness witnesses:

1. **Universal nonsingularity and smooth plane curves**: defines `IsUniversallyNonsingular G`,
   proves base-change pullback and geometric integrality of `projectivePlaneCurve hG`, the genus
   formula `g(C_G) = (d - 1)(d - 2) / 2`, injective affine-chart point maps `affineChartPoint`, and
   finiteness of `C_G(K)` and each chart zero locus for `d ≥ 4` (both conditionally under
   `HasFaltingsMordell K` and unconditionally over arbitrary number fields).
2. **The Fermat curve, finite-field base case, and complex infinitude**: defines `fermatPoly R n`
   and `fermatCurve R n`, proves the domain nonsingularity criterion `(n : A) ≠ 0` (`n ≥ 2`),
   deduces smoothness, geometric integrality, `g(C_{F_n}) = (n - 1)(n - 2) / 2` when `(n : K) ≠ 0`,
   finiteness of `fermatCurve K n` over number fields (`n ≥ 4`), the (under standard Lean axioms)
   finite-field base
   case `fermatCurve (ZMod 5) 4` (genus `3` and finite `ZMod 5`-points), and complex infinitude of
   `fermatCurve ℂ 4` refuting `HasFaltingsMordell ℂ`.
3. **Mordell's corollary, Filaseta's multiples theorem, and `n = 2` sharpness**: proves conditional
   (`HasFaltingsMordell ℚ`) and unconditional (`@[megatheorem_corollary]`) finiteness of coprime
   integer solutions to `aⁿ + bⁿ = cⁿ` (`n ≥ 4`), `FermatLastTheoremFor (k * n)` for large `k`,
   `FermatLastTheoremFor (p ^ r)` for large `r`, and the (under standard Lean axioms) `n = 2`
   sharpness witness that
   primitive Pythagorean triples `(a, b, c) ∈ ℤ³` are infinite.

## Main declarations

- `IsUniversallyNonsingular`, `isUniversallyNonsingular_def`, `isUniversallyNonsingular_iff`,
  `IsUniversallyNonsingular.map`, `IsUniversallyNonsingular.irreducible`,
  `isUniversallyNonsingular_iff_algebraicClosure`, `isUniversallyNonsingular_X`,
  `not_isUniversallyNonsingular_X_pow`, `exists_isUniversallyNonsingular_rat`,
  `exists_not_isUniversallyNonsingular_rat`
- `projectivePlaneCurve`: `baseChangeMap`, `isPullback_baseChangeMap`,
  `instSmoothOfRelativeDimensionOne`, `smoothOfRelativeDimension_one`, `geometricallyIntegral`,
  `instGeometricallyIntegral`, `genus_of_neZero`, `genus_of_isUniversallyNonsingular`,
  `affineChartAlgHom`, `affineChartPoint`, `eq_of_affineChartPoint_eq`,
  `affineChartPoint_injective`, `finite_rationalPoint`, `finite_dehomogenize_zeros`,
  `finite_rationalPoint_of_numberField`, `finite_dehomogenize_zeros_of_numberField`
- `fermatPoly`, `isHomogeneous_fermatPoly`, `exists_aeval_pderiv_fermatPoly_ne_zero`,
  `forall_exists_aeval_pderiv_fermatPoly_ne_zero_iff`, `isUniversallyNonsingular_fermatPoly`,
  `irreducible_fermatPoly`, `fermatCurve`, `isProper_fermatCurve_over`,
  `smoothOfRelativeDimension_one_fermatCurve`, `geometricallyIntegral_fermatCurve`,
  `genus_fermatCurve`, `finite_rationalPoint_fermatCurve_of_numberField`,
  `finite_rationalPoint_fermatCurve_four_zmod_five`,
  `infinite_rationalPoint_fermatCurve_of_isAlgClosed`, `genus_fermatCurve_four_complex`,
  `infinite_rationalPoint_fermatCurve_four_complex`, `not_hasFaltingsMordell_complex`
- `HasFaltingsMordell` ((under standard Lean axioms) bridge) & `AlgebraicGeometry`
  (`@[megatheorem_corollary]`):
  `finite_coprime_int_fermat_solutions`, `finite_isCoprime_int_fermat_solutions`,
  `finite_coprime_nat_fermat_solutions`, `finite_coprime_pos_nat_fermat_solutions`,
  `exists_fermatLastTheoremFor_mul`, `exists_forall_pos_pow_mul_add_ne`,
  `exists_fermatLastTheoremFor_prime_pow`, `exists_forall_pos_prime_pow_add_ne`,
  plus `infinite_coprime_int_fermat_solutions_two` (sharpness under standard Lean axioms witness)
-/

public noncomputable section

open CategoryTheory Limits AlgebraicGeometry MvPolynomial HomogeneousLocalization
open scoped TensorProduct

attribute [local instance] MvPolynomial.gradedAlgebra

universe u

/-! ### 1. Universal nonsingularity of ternary polynomials -/

namespace TauCeti

/-- A ternary polynomial `G ∈ R[X₀, X₁, X₂]` over a commutative semiring `R` is **universally
nonsingular** if over every algebraically closed field extension `Ω / R` in the same universe,
every nonzero zero `b ∈ Ω³` of `G` has some nonvanishing partial derivative `(∂G/∂Xⱼ)(b) ≠ 0`. -/
@[mk_iff]
class IsUniversallyNonsingular {R : Type u} [CommSemiring R]
    (G : MvPolynomial (Fin 3) R) : Prop where
  /-- Over every algebraically closed `Ω / R`, every nonzero zero of `G` has a nonzero `pderiv`. -/
  exists_aeval_pderiv_ne_zero : ∀ (Ω : Type u) [Field Ω] [Algebra R Ω] [IsAlgClosed Ω]
    (b : Fin 3 → Ω), b ≠ 0 → aeval b G = 0 → ∃ j : Fin 3, aeval b (pderiv j G) ≠ 0

attribute [grind =] isUniversallyNonsingular_iff

/-- Unfolding equality for `IsUniversallyNonsingular G`. -/
theorem isUniversallyNonsingular_def {R : Type u} [CommSemiring R] (G : MvPolynomial (Fin 3) R) :
    IsUniversallyNonsingular G = ∀ (Ω : Type u) [Field Ω] [Algebra R Ω] [IsAlgClosed Ω]
      (b : Fin 3 → Ω), b ≠ 0 → aeval b G = 0 → ∃ j : Fin 3, aeval b (pderiv j G) ≠ 0 :=
  propext (isUniversallyNonsingular_iff G)

/-- Universal nonsingularity is preserved under semiring homomorphisms `R →+* S` in `Type u`. -/
theorem IsUniversallyNonsingular.map {R S : Type u} [CommSemiring R] [CommSemiring S]
    {G : MvPolynomial (Fin 3) R} (h : IsUniversallyNonsingular G) (φ : R →+* S) :
    IsUniversallyNonsingular (G.map φ) where
  exists_aeval_pderiv_ne_zero Ω _ _ _ b hb hbG := by
    let _ : Algebra R Ω := ((algebraMap S Ω).comp φ).toAlgebra
    obtain ⟨j, hj⟩ := h.exists_aeval_pderiv_ne_zero Ω b hb (by rwa [aeval_def, eval₂_map] at hbG)
    exact ⟨j, by rwa [pderiv_map, aeval_def, eval₂_map]⟩

/-- Over a field `K`, a homogeneous ternary polynomial `G` is universally nonsingular over `K` if
and only if it has no nonzero singular point over `AlgebraicClosure K`. -/
theorem isUniversallyNonsingular_iff_algebraicClosure {K : Type u} [Field K]
    {G : MvPolynomial (Fin 3) K} {d : ℕ} (hG : G.IsHomogeneous d) :
    IsUniversallyNonsingular G ↔ ∀ b : Fin 3 → AlgebraicClosure K,
      b ≠ 0 → aeval b G = 0 → ∃ j : Fin 3, aeval b (pderiv j G) ≠ 0 := by
  refine ⟨fun h ↦ h.exists_aeval_pderiv_ne_zero (AlgebraicClosure K), fun hAC ↦ ⟨?_⟩⟩
  intro Ω _ _ _ b hb hbG
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hb
  have hspan : Ideal.span (insert (dehomogenize i G)
      (Set.range fun j ↦ pderiv j (dehomogenize i G))) = ⊤ :=
    span_insert_range_pderiv_dehomogenize_eq_top (K := AlgebraicClosure K) hG i fun a ha ↦
      hAC (i.insertNth 1 a) (fun h0 ↦ (one_ne_zero : (1 : AlgebraicClosure K) ≠ 0)
        (by simpa only [Fin.insertNth_apply_same, Pi.zero_apply] using congrFun h0 i)) ha
  let a : Fin 2 → Ω := fun j ↦ b (i.succAbove j) / b i
  let GΩ : MvPolynomial (Fin 3) Ω := G.map (algebraMap K Ω)
  have hGΩ : GΩ.IsHomogeneous d := hG.map (algebraMap K Ω)
  have hbGΩ : eval b GΩ = 0 := by rwa [eval_map, ← aeval_def]
  have haG : aeval a (dehomogenize i G) = 0 := by
    rw [aeval_def, ← eval_map, map_dehomogenize, eval_dehomogenize_div i hGΩ b hi, hbGΩ, mul_zero]
  by_contra! hall
  have hallΩ : ∀ l : Fin 3, eval b (pderiv l GΩ) = 0 := fun l ↦ by
    rw [pderiv_map, eval_map, ← aeval_def]; exact hall l
  have hdeh := (forall_eval_pderiv_eq_zero_iff_dehomogenize_div i hGΩ b hi hbGΩ).mp hallΩ
  have hker : Ideal.span (insert (dehomogenize i G)
      (Set.range fun j ↦ pderiv j (dehomogenize i G))) ≤ RingHom.ker (aeval a).toRingHom := by
    rw [Ideal.span_le]
    rintro p (rfl | ⟨j, rfl⟩)
    · exact haG
    · change aeval a (pderiv j (dehomogenize i G)) = 0
      rw [aeval_def, ← eval_map, ← pderiv_map, map_dehomogenize]; exact hdeh j
  rw [hspan] at hker
  have h10 : aeval a (1 : MvPolynomial (Fin 2) K) = 0 := hker Submodule.mem_top
  exact one_ne_zero (by simpa only [map_one] using h10)

/-- Every universally nonsingular homogeneous ternary form of positive degree over a field is
irreducible. -/
theorem IsUniversallyNonsingular.irreducible {K : Type u} [Field K]
    {G : MvPolynomial (Fin 3) K} {d : ℕ} (h : IsUniversallyNonsingular G)
    (hG : G.IsHomogeneous d) (hd : 1 ≤ d) : Irreducible G :=
  irreducible_of_isHomogeneous (by decide) hG (by omega)
    (h.exists_aeval_pderiv_ne_zero (AlgebraicClosure K))

/-- Every coordinate hyperplane `Xᵢ` is universally nonsingular over any commutative semiring. -/
theorem isUniversallyNonsingular_X {R : Type u} [CommSemiring R] (i : Fin 3) :
    IsUniversallyNonsingular (X i : MvPolynomial (Fin 3) R) where
  exists_aeval_pderiv_ne_zero _ _ _ _ _ _ _ := ⟨i, by simp⟩

/-- For `d ≥ 2`, the thickened coordinate line `Xᵢᵈ` over a field `K` is not universally
nonsingular. -/
theorem not_isUniversallyNonsingular_X_pow {K : Type u} [Field K] (i : Fin 3) {d : ℕ}
    (hd : 2 ≤ d) : ¬ IsUniversallyNonsingular ((X i : MvPolynomial (Fin 3) K) ^ d) := by
  intro h
  let b : Fin 3 → AlgebraicClosure K := i.insertNth 0 ![(1 : AlgebraicClosure K), 0]
  have hb : b ≠ 0 := fun h0 ↦ (one_ne_zero : (1 : AlgebraicClosure K) ≠ 0)
    (by simpa [b] using congrFun h0 (i.succAbove (0 : Fin 2)))
  have hbG : aeval b ((X i : MvPolynomial (Fin 3) K) ^ d) = 0 := by
    simp [b, zero_pow (by omega : d ≠ 0)]
  obtain ⟨j, hj⟩ := h.exists_aeval_pderiv_ne_zero (AlgebraicClosure K) b hb hbG
  refine hj ?_
  rw [(pderiv j).leibniz_pow (X i) d]
  simp [b, smul_eq_mul, zero_pow (by omega : d - 1 ≠ 0)]

end TauCeti

/-! ### 2. Geometric integrality, genus, and affine-chart points of plane curves -/

namespace TauCeti.AlgebraicGeometry.projectivePlaneCurve

section BaseChangeAndChartPoints

variable {R : Type u} [CommRing R] {G : MvPolynomial (Fin 3) R} {d : ℕ}

private def quotientMapAlgHom (S : Type u) [CommRing S] [Algebra R S] (hG : G.IsHomogeneous d) :
    (MvPolynomial (Fin 3) R ⧸ (ideal hG).toIdeal) →ₐ[R]
      (MvPolynomial (Fin 3) S ⧸ (ideal (hG.map (algebraMap R S))).toIdeal) :=
  Ideal.quotientMapₐ _ (MvPolynomial.mapAlgHom (Algebra.ofId R S)) (by
    rw [toIdeal_ideal, toIdeal_ideal, Ideal.span_singleton_le_iff_mem, Ideal.mem_comap]
    exact Ideal.subset_span rfl)

private def quotientGradedMap (S : Type u) [CommRing S] [Algebra R S] (hG : G.IsHomogeneous d) :
    (ideal hG).quotientGrading →+*ᵍ (ideal (hG.map (algebraMap R S))).quotientGrading where
  __ := (quotientMapAlgHom S hG).toRingHom
  map_mem hx := by
    obtain ⟨p, hp, rfl⟩ := (TauCeti.GradedAlgebra.mem_quotientPiece_iff _ _).mp hx
    exact TauCeti.GradedAlgebra.mk_mem_quotientPiece _ _
      (((mem_homogeneousSubmodule _ p).mp hp).map (algebraMap R S))

private def quotientBaseChangeEquiv (S : Type u) [CommRing S] [Algebra R S]
    (hG : G.IsHomogeneous d) :
    S ⊗[R] (MvPolynomial (Fin 3) R ⧸ (ideal hG).toIdeal) ≃ₐ[S]
      MvPolynomial (Fin 3) S ⧸ (ideal (hG.map (algebraMap R S))).toIdeal :=
  (Algebra.TensorProduct.tensorQuotientEquiv (R := R) S (MvPolynomial (Fin 3) R) S
    (ideal hG).toIdeal).trans <|
    Ideal.quotientEquivAlg _ _ (MvPolynomial.algebraTensorAlgEquiv R S) <| by
      rw [toIdeal_ideal, toIdeal_ideal, Ideal.map_span, Ideal.map_span, Set.image_singleton,
        Set.image_singleton]
      simp [Algebra.TensorProduct.includeRight_apply]

/-- Projection `projectivePlaneCurve (hG.map (algebraMap R S)) ⟶ projectivePlaneCurve hG`. -/
def baseChangeMap (S : Type u) [CommRing S] [Algebra R S] (hG : G.IsHomogeneous d) :
    projectivePlaneCurve (hG.map (algebraMap R S)) ⟶ projectivePlaneCurve hG :=
  Proj.map (quotientGradedMap S hG) (HomogeneousIdeal.irrelevant_le_map_of_isBaseChange _
    (quotientGradedMap S hG) (quotientMapAlgHom S hG).commutes
    (IsBaseChange.of_equiv (quotientBaseChangeEquiv S hG).toLinearEquiv fun a ↦ by
      obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective a
      simp [quotientBaseChangeEquiv]; rfl))

/-- Base-changing `projectivePlaneCurve hG` along `Spec S ⟶ Spec R` canonically yields
`projectivePlaneCurve (hG.map (algebraMap R S))` in a pullback square. -/
theorem isPullback_baseChangeMap (S : Type u) [CommRing S] [Algebra R S] (hG : G.IsHomogeneous d) :
    IsPullback (baseChangeMap S hG)
      (projectivePlaneCurve (hG.map (algebraMap R S)) ↘ Spec (.of S))
      (projectivePlaneCurve hG ↘ Spec (.of R))
      (Spec.map (CommRingCat.ofHom (algebraMap R S))) :=
  Proj.isPullback_map_of_isBaseChange (ideal hG).quotientGrading (quotientGradedMap S hG)
    (quotientMapAlgHom S hG).commutes
    (IsBaseChange.of_equiv (quotientBaseChangeEquiv S hG).toLinearEquiv fun a ↦ by
      obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective a
      simp [quotientBaseChangeEquiv]; rfl)

/-- The `R`-algebra evaluation homomorphism on the `i`-th affine chart coordinate ring induced by
`a : Fin 2 → L` satisfying `aeval a (dehomogenize i G) = 0`. -/
def affineChartAlgHom {L : Type u} [Field L] [Algebra R L] (hG : G.IsHomogeneous d) (i : Fin 3)
    (a : Fin 2 → L) (ha : aeval a (TauCeti.dehomogenize i G) = 0) :
    Away (ideal hG).quotientGrading (Ideal.Quotient.mk (ideal hG).toIdeal (X i)) →ₐ[R] L :=
  (Ideal.Quotient.liftₐ (Ideal.span {TauCeti.dehomogenize i G}) (MvPolynomial.aeval a)
    fun _ hp ↦ by obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.mp hp; simp [ha]).comp
    (((ideal hG).awayEquivDehomogenize i).trans
      (Ideal.quotientEquivAlgOfEq R (map_dehomogenize_ideal hG i))).toAlgHom

/-- Unfolding formula for `affineChartAlgHom`. -/
theorem affineChartAlgHom_def {L : Type u} [Field L] [Algebra R L] (hG : G.IsHomogeneous d)
    (i : Fin 3) (a : Fin 2 → L) (ha : aeval a (TauCeti.dehomogenize i G) = 0) :
    affineChartAlgHom hG i a ha =
      (Ideal.Quotient.liftₐ _ (MvPolynomial.aeval a) fun _ hp ↦ by
        obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.mp hp; simp [ha]).comp
        (((ideal hG).awayEquivDehomogenize i).trans
          (Ideal.quotientEquivAlgOfEq R (map_dehomogenize_ideal hG i))).toAlgHom := (rfl)

/-- Evaluating `affineChartAlgHom hG i a ha` on a degree-`m` homogeneous fraction `p / Xᵢᵐ` yields
`aeval a (dehomogenize i p)`. -/
@[simp, grind =]
theorem affineChartAlgHom_mk {L : Type u} [Field L] [Algebra R L] (hG : G.IsHomogeneous d)
    (i : Fin 3) (a : Fin 2 → L) (ha : aeval a (TauCeti.dehomogenize i G) = 0) {m : ℕ}
    {p : MvPolynomial (Fin 3) R}
    (hp : Ideal.Quotient.mk (ideal hG).toIdeal p ∈ (ideal hG).quotientGrading (m • 1)) :
    affineChartAlgHom hG i a ha (Away.mk _ ((ideal hG).mk_X_mem_quotientGrading i) m _ hp) =
      aeval a (TauCeti.dehomogenize i p) := by
  have hlift (q : MvPolynomial (Fin 2) R) :
      Ideal.Quotient.liftₐ (Ideal.span {TauCeti.dehomogenize i G}) (MvPolynomial.aeval a)
        (fun _ hp' ↦ by obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.mp hp'; simp [ha])
        (Ideal.Quotient.mk _ q) = aeval a q := rfl
  rw [affineChartAlgHom_def, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, AlgEquiv.trans_apply,
    HomogeneousIdeal.awayEquivDehomogenize_mk, Ideal.quotientEquivAlgOfEq_mk, hlift]

/-- Distinct affine solutions `a₁, a₂ : Fin 2 → L` of `dehomogenize i G = 0` induce distinct
`R`-algebra homomorphisms on the `i`-th chart ring. -/
theorem eq_of_affineChartAlgHom_eq {L : Type u} [Field L] [Algebra R L] (hG : G.IsHomogeneous d)
    (i : Fin 3) {a₁ a₂ : Fin 2 → L} {ha₁ : aeval a₁ (TauCeti.dehomogenize i G) = 0}
    {ha₂ : aeval a₂ (TauCeti.dehomogenize i G) = 0}
    (h : affineChartAlgHom hG i a₁ ha₁ = affineChartAlgHom hG i a₂ ha₂) : a₁ = a₂ := by
  funext j
  let z := Away.mk (ideal hG).quotientGrading ((ideal hG).mk_X_mem_quotientGrading i) 1
    (Ideal.Quotient.mk _ (X (i.succAbove j)))
    (by simpa using (ideal hG).mk_X_mem_quotientGrading (i.succAbove j))
  simpa [z, TauCeti.dehomogenize_X, Fin.insertNth_apply_succAbove] using DFunLike.congr_fun h z

/-- The `L`-rational point `ιᵢ(a) ∈ C_G(L)` on `projectivePlaneCurve hG` determined by an affine
solution `a : Fin 2 → L` of `dehomogenize i G = 0` via the open chart `D₊(Xᵢ) ↪ C_G`. -/
def affineChartPoint {L : Type u} [Field L] [Algebra R L] (hG : G.IsHomogeneous d) (i : Fin 3)
    (a : Fin 2 → L) (ha : aeval a (TauCeti.dehomogenize i G) = 0) :
    (projectivePlaneCurve hG ↘ Spec (.of R)).RationalPoint L :=
  Scheme.Hom.RationalPoint.map
    (by rw [HomogeneousIdeal.over_proj_quotientGrading, Proj.awayι_toSpecCoeff] :
      Proj.awayι _ _ ((ideal hG).mk_X_mem_quotientGrading i) one_pos ≫
        (projectivePlaneCurve hG ↘ Spec (.of R)) = _)
    (Scheme.Hom.rationalPointSpecEquivAlgHom.symm (affineChartAlgHom hG i a ha))

/-- Unfolding formula for `affineChartPoint`. -/
theorem affineChartPoint_def {L : Type u} [Field L] [Algebra R L] (hG : G.IsHomogeneous d)
    (i : Fin 3) (a : Fin 2 → L) (ha : aeval a (TauCeti.dehomogenize i G) = 0) :
    affineChartPoint hG i a ha = Scheme.Hom.RationalPoint.map
      (by rw [HomogeneousIdeal.over_proj_quotientGrading, Proj.awayι_toSpecCoeff] :
        Proj.awayι _ _ ((ideal hG).mk_X_mem_quotientGrading i) one_pos ≫
          (projectivePlaneCurve hG ↘ Spec (.of R)) = _)
      (Scheme.Hom.rationalPointSpecEquivAlgHom.symm (affineChartAlgHom hG i a ha)) := (rfl)

/-- The underlying scheme morphism of `affineChartPoint hG i a ha` factors through `Proj.awayι`. -/
@[simp, grind =]
theorem affineChartPoint_hom {L : Type u} [Field L] [Algebra R L] (hG : G.IsHomogeneous d)
    (i : Fin 3) (a : Fin 2 → L) (ha : aeval a (TauCeti.dehomogenize i G) = 0) :
    (affineChartPoint hG i a ha).hom =
      Spec.map (CommRingCat.ofHom (affineChartAlgHom hG i a ha : _ →+* L)) ≫
        Proj.awayι _ _ ((ideal hG).mk_X_mem_quotientGrading i) one_pos := by
  simp [affineChartPoint_def]

/-- Every point in the image of `(affineChartPoint hG i a ha).hom` lies in `D₊(Xᵢ)`. -/
theorem affineChartPoint_mem_basicOpen {L : Type u} [Field L] [Algebra R L]
    (hG : G.IsHomogeneous d) (i : Fin 3) (a : Fin 2 → L)
    (ha : aeval a (TauCeti.dehomogenize i G) = 0) (x : Spec (.of L)) :
    (affineChartPoint hG i a ha).hom x ∈
      Proj.basicOpen (ideal hG).quotientGrading (Ideal.Quotient.mk (ideal hG).toIdeal (X i)) := by
  rw [← Proj.opensRange_awayι _ _ ((ideal hG).mk_X_mem_quotientGrading i) one_pos]
  change _ ∈ Set.range _; rw [affineChartPoint_hom, Scheme.Hom.comp_apply]; exact ⟨_, rfl⟩

/-- Injectivity of `affineChartPoint` on affine coordinate pairs: `ιᵢ(a₁) = ιᵢ(a₂) → a₁ = a₂`. -/
theorem eq_of_affineChartPoint_eq {L : Type u} [Field L] [Algebra R L] (hG : G.IsHomogeneous d)
    (i : Fin 3) {a₁ a₂ : Fin 2 → L} {ha₁ : aeval a₁ (TauCeti.dehomogenize i G) = 0}
    {ha₂ : aeval a₂ (TauCeti.dehomogenize i G) = 0}
    (h : affineChartPoint hG i a₁ ha₁ = affineChartPoint hG i a₂ ha₂) : a₁ = a₂ :=
  eq_of_affineChartAlgHom_eq hG i <| Scheme.Hom.rationalPointSpecEquivAlgHom.symm.injective <|
    Scheme.Hom.RationalPoint.map_injective_of_isPreimmersion
      (by rw [HomogeneousIdeal.over_proj_quotientGrading, Proj.awayι_toSpecCoeff] :
        Proj.awayι _ _ ((ideal hG).mk_X_mem_quotientGrading i) one_pos ≫ _ = _) h

/-- Two affine chart points on the `i`-th standard chart are equal if and only if their affine
coordinate tuples agree. -/
@[simp, grind =]
theorem affineChartPoint_eq_iff {L : Type u} [Field L] [Algebra R L] (hG : G.IsHomogeneous d)
    (i : Fin 3) {a₁ a₂ : Fin 2 → L} {ha₁ : aeval a₁ (TauCeti.dehomogenize i G) = 0}
    {ha₂ : aeval a₂ (TauCeti.dehomogenize i G) = 0} :
    affineChartPoint hG i a₁ ha₁ = affineChartPoint hG i a₂ ha₂ ↔ a₁ = a₂ :=
  ⟨eq_of_affineChartPoint_eq hG i, by rintro rfl; rfl⟩

/-- Bundled injectivity of `affineChartPoint hG i` from `{a : Fin 2 → L // dehomogenize i G(a) = 0}`
into `C_G(L)`. -/
theorem affineChartPoint_injective {L : Type u} [Field L] [Algebra R L] (hG : G.IsHomogeneous d)
    (i : Fin 3) : Function.Injective
      (fun a : {a : Fin 2 → L // aeval a (TauCeti.dehomogenize i G) = 0} ↦
        affineChartPoint hG i a.1 a.2) :=
  fun _ _ h ↦ Subtype.ext (eq_of_affineChartPoint_eq hG i h)

end BaseChangeAndChartPoints

section Field

variable {K : Type u} [Field K] {G : MvPolynomial (Fin 3) K} {d : ℕ}

/-- A universally nonsingular homogeneous ternary polynomial over a field `K` defines a smooth
projective plane curve of relative dimension `1` over `Spec K`. -/
instance instSmoothOfRelativeDimensionOne (hG : G.IsHomogeneous d) [IsUniversallyNonsingular G] :
    SmoothOfRelativeDimension 1 (projectivePlaneCurve hG ↘ Spec (.of K)) :=
  smoothOfRelativeDimension hG
    (IsUniversallyNonsingular.exists_aeval_pderiv_ne_zero (AlgebraicClosure K))

/-- Explicit-hypothesis smoothness of relative dimension `1` for `projectivePlaneCurve hG`. -/
theorem smoothOfRelativeDimension_one (hG : G.IsHomogeneous d)
    (hns : IsUniversallyNonsingular G) :
    SmoothOfRelativeDimension 1 (projectivePlaneCurve hG ↘ Spec (.of K)) := inferInstance

/-- **Geometric integrality of smooth projective plane curves**: for `d ≥ 1` and universally
nonsingular homogeneous `G ∈ K[X₀, X₁, X₂]` of degree `d`, `projectivePlaneCurve hG` is
geometrically integral over `Spec K`. -/
theorem geometricallyIntegral (hG : G.IsHomogeneous d) (hd : 1 ≤ d)
    (hns : IsUniversallyNonsingular G) :
    GeometricallyIntegral (projectivePlaneCurve hG ↘ Spec (.of K)) where
  geometrically_isIntegral L _ y Z fst snd hpb := by
    obtain ⟨φ, rfl⟩ := Spec.map_surjective y
    let _ : Algebra K L := φ.hom.toAlgebra
    have hnsL : IsUniversallyNonsingular (G.map (algebraMap K L)) := hns.map (algebraMap K L)
    have : Fact (Irreducible (G.map (algebraMap K L))) := ⟨hnsL.irreducible (hG.map _) hd⟩
    have hmap : Spec.map (CommRingCat.ofHom (algebraMap K L)) = Spec.map φ := rfl
    let iso : projectivePlaneCurve (hG.map (algebraMap K L)) ≅ Z :=
      (hmap ▸ isPullback_baseChangeMap L hG).isoPullback ≪≫ hpb.isoPullback.symm
    exact IsIntegral.of_isIso iso.hom

/-- Typeclass instance for geometric integrality of `projectivePlaneCurve hG` when `[NeZero d]`. -/
instance instGeometricallyIntegral (hG : G.IsHomogeneous d) [NeZero d]
    [IsUniversallyNonsingular G] : GeometricallyIntegral (projectivePlaneCurve hG ↘ Spec (.of K)) :=
  geometricallyIntegral hG (Nat.one_le_iff_ne_zero.mpr (NeZero.ne d)) ‹_›

/-- Cohomological genus `(d - 1) * (d - 2) / 2` for `projectivePlaneCurve hG` when `[NeZero d]`. -/
theorem genus_of_neZero (hG : G.IsHomogeneous d) [NeZero d] [hns : IsUniversallyNonsingular G] :
    (projectivePlaneCurve hG).genus K = (d - 1) * (d - 2) / 2 := by
  have : Fact (Irreducible G) := ⟨hns.irreducible hG (Nat.one_le_iff_ne_zero.mpr (NeZero.ne d))⟩
  exact genus_eq hG (hns.exists_aeval_pderiv_ne_zero (AlgebraicClosure K))

/-- **Cohomological genus of a smooth projective plane curve**: for `d ≥ 1`,
`(projectivePlaneCurve hG).genus K = (d - 1) * (d - 2) / 2`. -/
theorem genus_of_isUniversallyNonsingular (hG : G.IsHomogeneous d) (hd : 1 ≤ d)
    (hns : IsUniversallyNonsingular G) :
    have : NeZero d := ⟨by omega⟩
    (projectivePlaneCurve hG).genus K = (d - 1) * (d - 2) / 2 :=
  let _ : NeZero d := ⟨by omega⟩; genus_of_neZero hG

/-- If `d ≥ 4`, `G ∈ K[X₀, X₁, X₂]` is homogeneous of degree `d` and universally nonsingular, and
`K` satisfies `HasFaltingsMordell K`, then `projectivePlaneCurve hG` has finitely many
`K`-rational points. -/
theorem finite_rationalPoint [HasFaltingsMordell K] (hG : G.IsHomogeneous d) (hd : 4 ≤ d)
    (hns : IsUniversallyNonsingular G) :
    Finite ((projectivePlaneCurve hG ↘ Spec (.of K)).RationalPoint K) := by
  have : NeZero d := ⟨by omega⟩
  have hmul : 6 ≤ (d - 1) * (d - 2) := Nat.mul_le_mul (by omega : 3 ≤ d - 1) (by omega : 2 ≤ d - 2)
  have hg : 2 ≤ (projectivePlaneCurve hG).genus K := by
    rw [genus_of_neZero hG]; exact le_trans (by decide : 2 ≤ 6 / 2) (Nat.div_le_div_right hmul)
  exact HasFaltingsMordell.finite_rationalPoint_of_two_le_genus (projectivePlaneCurve hG) hg

/-- If `d ≥ 4`, `G ∈ K[X₀, X₁, X₂]` is homogeneous of degree `d` and universally nonsingular, and
`K` satisfies `HasFaltingsMordell K`, then `{a : Fin 2 → K | aeval a (dehomogenize i G) = 0}` is
finite for every `i : Fin 3`. -/
theorem finite_dehomogenize_zeros [HasFaltingsMordell K] (hG : G.IsHomogeneous d) (hd : 4 ≤ d)
    (hns : IsUniversallyNonsingular G) (i : Fin 3) :
    {a : Fin 2 → K | aeval a (TauCeti.dehomogenize i G) = 0}.Finite := by
  have : Finite ((projectivePlaneCurve hG ↘ Spec (.of K)).RationalPoint K) :=
    finite_rationalPoint hG hd hns
  exact Set.finite_coe_iff.mp (Finite.of_injective _ (affineChartPoint_injective (L := K) hG i))

end Field

/-- Over an algebraic number field `K`, any universally nonsingular projective plane curve of
degree `d ≥ 4` has finitely many `K`-rational points. -/
@[megatheorem_corollary]
theorem finite_rationalPoint_of_numberField {K : Type u} [Field K] [NumberField K]
    {G : MvPolynomial (Fin 3) K} {d : ℕ} (hG : G.IsHomogeneous d) (hd : 4 ≤ d)
    (hns : IsUniversallyNonsingular G) :
    Finite ((projectivePlaneCurve hG ↘ Spec (.of K)).RationalPoint K) :=
  let _ : HasFaltingsMordell K := hasFaltingsMordell_of_numberField K
  finite_rationalPoint hG hd hns

/-- Over an algebraic number field `K`, every affine chart zero locus of a universally nonsingular
projective plane curve of degree `d ≥ 4` is finite. -/
@[megatheorem_corollary]
theorem finite_dehomogenize_zeros_of_numberField {K : Type u} [Field K] [NumberField K]
    {G : MvPolynomial (Fin 3) K} {d : ℕ} (hG : G.IsHomogeneous d) (hd : 4 ≤ d)
    (hns : IsUniversallyNonsingular G) (i : Fin 3) :
    {a : Fin 2 → K | aeval a (TauCeti.dehomogenize i G) = 0}.Finite :=
  let _ : HasFaltingsMordell K := hasFaltingsMordell_of_numberField K
  finite_dehomogenize_zeros hG hd hns i

end TauCeti.AlgebraicGeometry.projectivePlaneCurve

/-! ### 3. The Fermat polynomial, the Fermat curve, and complex infinitude -/

namespace TauCeti

section FermatPoly

variable (R : Type*) [CommRing R]

/-- The **Fermat homogeneous polynomial** `F_n(X₀, X₁, X₂) := X₀ⁿ + X₁ⁿ - X₂ⁿ ∈ R[X₀, X₁, X₂]`. -/
def fermatPoly (n : ℕ) : MvPolynomial (Fin 3) R := X 0 ^ n + X 1 ^ n - X 2 ^ n

/-- Unfolding formula for `fermatPoly R n`. -/
theorem fermatPoly_def (n : ℕ) : fermatPoly R n = X 0 ^ n + X 1 ^ n - X 2 ^ n := (rfl)

/-- `fermatPoly R n` is homogeneous of degree `n`. -/
theorem isHomogeneous_fermatPoly (n : ℕ) : (fermatPoly R n).IsHomogeneous n := by
  rw [fermatPoly_def, sub_eq_add_neg]
  exact ((isHomogeneous_X_pow (R := R) (0 : Fin 3) n).add
    (isHomogeneous_X_pow (R := R) (1 : Fin 3) n)).add
    ((isHomogeneous_X_pow (R := R) (2 : Fin 3) n).neg)

variable {R}

/-- Algebra evaluation of `fermatPoly R n` at `b : Fin 3 → A`. -/
@[simp, grind =]
theorem aeval_fermatPoly {A : Type*} [CommRing A] [Algebra R A] (n : ℕ) (b : Fin 3 → A) :
    aeval b (fermatPoly R n) = b 0 ^ n + b 1 ^ n - b 2 ^ n := by simp [fermatPoly_def]

/-- Evaluation of `fermatPoly R n` at `b : Fin 3 → R`. -/
@[simp, grind =]
theorem eval_fermatPoly (n : ℕ) (b : Fin 3 → R) :
    eval b (fermatPoly R n) = b 0 ^ n + b 1 ^ n - b 2 ^ n := aeval_fermatPoly n b

/-- Mapping coefficients of `fermatPoly R n` along `φ : R →+* S` yields `fermatPoly S n`. -/
@[simp, grind =]
theorem map_fermatPoly {S : Type*} [CommRing S] (φ : R →+* S) (n : ℕ) :
    (fermatPoly R n).map φ = fermatPoly S n := by simp [fermatPoly_def]

variable (R) in
/-- Dehomogenization of `fermatPoly R n` on the chart `X₀ = 1`. -/
@[simp, grind =]
theorem dehomogenize_zero_fermatPoly (n : ℕ) :
    dehomogenize 0 (fermatPoly R n) = 1 + X 0 ^ n - X 1 ^ n := by
  simp only [fermatPoly_def, map_sub, map_add, map_pow, dehomogenize_X]
  exact congrArg (· + X 0 ^ n - X 1 ^ n) (one_pow n)

variable (R) in
/-- Dehomogenization of `fermatPoly R n` on the chart `X₁ = 1`. -/
@[simp, grind =]
theorem dehomogenize_one_fermatPoly (n : ℕ) :
    dehomogenize 1 (fermatPoly R n) = X 0 ^ n + 1 - X 1 ^ n := by
  simp only [fermatPoly_def, map_sub, map_add, map_pow, dehomogenize_X]
  exact congrArg (fun t ↦ X 0 ^ n + t - X 1 ^ n) (one_pow n)

variable (R) in
/-- Dehomogenization of `fermatPoly R n` on the chart `X₂ = 1`. -/
@[simp, grind =]
theorem dehomogenize_two_fermatPoly (n : ℕ) :
    dehomogenize 2 (fermatPoly R n) = X 0 ^ n + X 1 ^ n - 1 := by
  simp only [fermatPoly_def, map_sub, map_add, map_pow, dehomogenize_X]
  exact congrArg (X 0 ^ n + X 1 ^ n - ·) (one_pow n)

/-- Partial derivative of `fermatPoly R n` with respect to `X₀` evaluated at `b`. -/
@[simp, grind =]
theorem aeval_pderiv_zero_fermatPoly {A : Type*} [CommRing A] [Algebra R A] (n : ℕ)
    (b : Fin 3 → A) : aeval b (pderiv 0 (fermatPoly R n)) = n * b 0 ^ (n - 1) := by
  rw [fermatPoly_def, map_sub, map_add, (pderiv 0).leibniz_pow, (pderiv 0).leibniz_pow,
    (pderiv 0).leibniz_pow]; simp

/-- Partial derivative of `fermatPoly R n` with respect to `X₁` evaluated at `b`. -/
@[simp, grind =]
theorem aeval_pderiv_one_fermatPoly {A : Type*} [CommRing A] [Algebra R A] (n : ℕ)
    (b : Fin 3 → A) : aeval b (pderiv 1 (fermatPoly R n)) = n * b 1 ^ (n - 1) := by
  rw [fermatPoly_def, map_sub, map_add, (pderiv 1).leibniz_pow, (pderiv 1).leibniz_pow,
    (pderiv 1).leibniz_pow]; simp

/-- Partial derivative of `fermatPoly R n` with respect to `X₂` evaluated at `b`. -/
@[simp, grind =]
theorem aeval_pderiv_two_fermatPoly {A : Type*} [CommRing A] [Algebra R A] (n : ℕ)
    (b : Fin 3 → A) : aeval b (pderiv 2 (fermatPoly R n)) = -(n * b 2 ^ (n - 1)) := by
  rw [fermatPoly_def, map_sub, map_add, (pderiv 2).leibniz_pow, (pderiv 2).leibniz_pow,
    (pderiv 2).leibniz_pow]; simp

section Domain

variable {A : Type*} [CommRing A] [IsDomain A] [Algebra R A]

/-- Over an integral domain `A` with `(n : A) ≠ 0`, every nonzero point `b : Fin 3 → A` has a
nonvanishing partial derivative of `fermatPoly R n`. -/
theorem exists_aeval_pderiv_fermatPoly_ne_zero {n : ℕ} (hnA : (n : A) ≠ 0) {b : Fin 3 → A}
    (hb : b ≠ 0) : ∃ j : Fin 3, aeval b (pderiv j (fermatPoly R n)) ≠ 0 := by
  obtain ⟨j, hbj⟩ := Function.ne_iff.mp hb
  have hprod : (n : A) * b j ^ (n - 1) ≠ 0 := mul_ne_zero hnA (pow_ne_zero (n - 1) hbj)
  refine ⟨j, ?_⟩
  fin_cases j
  · simpa using hprod
  · simpa using hprod
  · simpa using neg_ne_zero.mpr hprod

/-- **Domain nonsingularity criterion for the Fermat polynomial**: over an integral domain `A` and
integer `n ≥ 2`, every nonzero zero `b ∈ A³` of `fermatPoly R n` has a nonzero partial derivative
if and only if `(n : A) ≠ 0`. -/
theorem forall_exists_aeval_pderiv_fermatPoly_ne_zero_iff {n : ℕ} (hn : 2 ≤ n) :
    (∀ b : Fin 3 → A, b ≠ 0 → aeval b (fermatPoly R n) = 0 →
      ∃ j : Fin 3, aeval b (pderiv j (fermatPoly R n)) ≠ 0) ↔ (n : A) ≠ 0 := by
  refine ⟨fun hsm hn0 ↦ ?_, fun hnA b hb _ ↦ exists_aeval_pderiv_fermatPoly_ne_zero hnA hb⟩
  let b : Fin 3 → A := ![(1 : A), 0, 1]
  have hb : b ≠ 0 := fun h0 ↦ (one_ne_zero : (1 : A) ≠ 0)
    (by simpa [b] using congrFun h0 (0 : Fin 3))
  have hbF : aeval b (fermatPoly R n) = 0 := by simp [b, zero_pow (by omega : n ≠ 0)]
  obtain ⟨j, hj⟩ := hsm b hb hbF
  refine hj ?_
  fin_cases j <;> simp [hn0]

end Domain

section Field

/-- Over any field `K` with `(n : K) ≠ 0`, `fermatPoly K n` is universally nonsingular over `K`. -/
theorem isUniversallyNonsingular_fermatPoly {K : Type u} [Field K] {n : ℕ}
    (hnK : (n : K) ≠ 0) : IsUniversallyNonsingular (fermatPoly K n) where
  exists_aeval_pderiv_ne_zero Ω _ _ _ b hb _ := by
    have hnΩ : (n : Ω) ≠ 0 := by
      rw [← map_natCast (algebraMap K Ω) n]; exact (map_ne_zero (algebraMap K Ω)).mpr hnK
    exact exists_aeval_pderiv_fermatPoly_ne_zero hnΩ hb

/-- Typeclass instance for universal nonsingularity of `fermatPoly K n` when `[NeZero (n : K)]`. -/
instance instIsUniversallyNonsingularFermatPoly (K : Type u) [Field K] (n : ℕ)
    [NeZero (n : K)] : IsUniversallyNonsingular (fermatPoly K n) :=
  isUniversallyNonsingular_fermatPoly (NeZero.ne (n : K))

/-- Over any field `K` with `(n : K) ≠ 0`, `fermatPoly K n` is irreducible in `K[X₀, X₁, X₂]`. -/
theorem irreducible_fermatPoly {K : Type*} [Field K] {n : ℕ} (hnK : (n : K) ≠ 0) :
    Irreducible (fermatPoly K n) :=
  (isUniversallyNonsingular_fermatPoly hnK).irreducible (isHomogeneous_fermatPoly K n)
    (Nat.one_le_iff_ne_zero.mpr (by rintro rfl; exact hnK Nat.cast_zero))

/-- Non-vacuity witness: `fermatPoly ℚ 4` is a universally nonsingular ternary quartic over `ℚ`. -/
theorem exists_isUniversallyNonsingular_rat :
    ∃ G : MvPolynomial (Fin 3) ℚ, G.IsHomogeneous 4 ∧ IsUniversallyNonsingular G :=
  ⟨fermatPoly ℚ 4, isHomogeneous_fermatPoly ℚ 4, inferInstance⟩

/-- Separation witness: `X₀⁴ ∈ ℚ[X₀, X₁, X₂]` is homogeneous of degree `4` and not universally
nonsingular. -/
theorem exists_not_isUniversallyNonsingular_rat :
    ∃ G : MvPolynomial (Fin 3) ℚ, G.IsHomogeneous 4 ∧ ¬ IsUniversallyNonsingular G :=
  ⟨(X 0 : MvPolynomial (Fin 3) ℚ) ^ 4, isHomogeneous_X_pow (0 : Fin 3) 4,
    not_isUniversallyNonsingular_X_pow 0 (by decide)⟩

end Field

end FermatPoly

end TauCeti

namespace TauCeti.AlgebraicGeometry

/-- The **Fermat projective plane curve** `C_{F_n} = Proj (R[X₀, X₁, X₂] ⧸ (X₀ⁿ + X₁ⁿ - X₂ⁿ))`. -/
abbrev fermatCurve (R : Type u) [CommRing R] (n : ℕ) : Scheme.{u} :=
  projectivePlaneCurve (isHomogeneous_fermatPoly R n)

/-- Unfolding formula for `fermatCurve R n`. -/
theorem fermatCurve_def (R : Type u) [CommRing R] (n : ℕ) :
    fermatCurve R n = projectivePlaneCurve (isHomogeneous_fermatPoly R n) := (rfl)

/-- For any commutative ring `R` and `n : ℕ`, `fermatCurve R n` is proper over `Spec R`. -/
theorem isProper_fermatCurve_over (R : Type u) [CommRing R] (n : ℕ) :
    IsProper (fermatCurve R n ↘ Spec (.of R)) := inferInstance

/-- Over any field `K` with `(n : K) ≠ 0`, `fermatCurve K n` is smooth of relative dimension `1`. -/
theorem smoothOfRelativeDimension_one_fermatCurve {K : Type u} [Field K] {n : ℕ}
    (hnK : (n : K) ≠ 0) : SmoothOfRelativeDimension 1 (fermatCurve K n ↘ Spec (.of K)) :=
  have := isUniversallyNonsingular_fermatPoly hnK; inferInstance

/-- Over any field `K` with `(n : K) ≠ 0`, `fermatCurve K n` is geometrically integral over `K`. -/
theorem geometricallyIntegral_fermatCurve {K : Type u} [Field K] {n : ℕ} (hnK : (n : K) ≠ 0) :
    GeometricallyIntegral (fermatCurve K n ↘ Spec (.of K)) :=
  projectivePlaneCurve.geometricallyIntegral (isHomogeneous_fermatPoly K n)
    (Nat.one_le_iff_ne_zero.mpr (by rintro rfl; exact hnK Nat.cast_zero))
    (isUniversallyNonsingular_fermatPoly hnK)

/-- Cohomological genus `(n - 1) * (n - 2) / 2` for `fermatCurve K n` under `NeZero` instances. -/
theorem genus_fermatCurve_of_neZero (K : Type u) [Field K] (n : ℕ) [NeZero n] [NeZero (n : K)] :
    (fermatCurve K n).genus K = (n - 1) * (n - 2) / 2 :=
  projectivePlaneCurve.genus_of_neZero (isHomogeneous_fermatPoly K n)

/-- **Cohomological genus of the Fermat curve**: over `K` with `(n : K) ≠ 0`,
`(fermatCurve K n).genus K = (n - 1) * (n - 2) / 2`. -/
theorem genus_fermatCurve {K : Type u} [Field K] {n : ℕ} (hnK : (n : K) ≠ 0) :
    have : NeZero n := ⟨by rintro rfl; exact hnK Nat.cast_zero⟩
    have : NeZero (n : K) := ⟨hnK⟩
    (fermatCurve K n).genus K = (n - 1) * (n - 2) / 2 :=
  let _ : NeZero n := ⟨by rintro rfl; exact hnK Nat.cast_zero⟩
  let _ : NeZero (n : K) := ⟨hnK⟩
  genus_fermatCurve_of_neZero K n

/-- Over any algebraically closed field `K` and integer `n ≥ 1`, `fermatCurve K n` has infinitely
many `K`-rational points. -/
theorem infinite_rationalPoint_fermatCurve_of_isAlgClosed (K : Type u) [Field K] [IsAlgClosed K]
    {n : ℕ} (hn : 1 ≤ n) :
    Infinite ((fermatCurve K n ↘ Spec (.of K)).RationalPoint K) := by
  have hex (x : K) : ∃ y : K, aeval ![x, y] (dehomogenize 2 (fermatPoly K n)) = 0 := by
    have hdeg : (Polynomial.X ^ n - Polynomial.C (1 - x ^ n)).degree ≠ 0 := by
      rw [Polynomial.degree_X_pow_sub_C (by omega) (1 - x ^ n)]
      exact_mod_cast (by omega : n ≠ 0)
    obtain ⟨y, hy⟩ := IsAlgClosed.exists_root _ hdeg
    refine ⟨y, ?_⟩
    have hy' : y ^ n - (1 - x ^ n) = 0 := by simpa [Polynomial.IsRoot] using hy
    rw [dehomogenize_two_fermatPoly]
    simp only [map_sub, map_add, map_pow, aeval_X, map_one, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    linear_combination hy'
  choose y hy using hex
  let f : K → (fermatCurve K n ↘ Spec (.of K)).RationalPoint K :=
    fun x ↦ projectivePlaneCurve.affineChartPoint (isHomogeneous_fermatPoly K n) 2 ![x, y x] (hy x)
  have hf : Function.Injective f := fun x₁ x₂ hx ↦ by
    have hxy := projectivePlaneCurve.eq_of_affineChartPoint_eq (isHomogeneous_fermatPoly K n) 2 hx
    simpa using congrFun hxy 0
  exact Infinite.of_injective f hf

/-- Over `ℂ`, the Fermat quartic `fermatCurve ℂ 4` has cohomological genus `3`. -/
theorem genus_fermatCurve_four_complex : (fermatCurve ℂ 4).genus ℂ = 3 :=
  genus_fermatCurve_of_neZero ℂ 4

/-- Over `ℂ`, the Fermat quartic `fermatCurve ℂ 4` has infinitely many `ℂ`-rational points. -/
theorem infinite_rationalPoint_fermatCurve_four_complex :
    Infinite ((fermatCurve ℂ 4 ↘ Spec (.of ℂ)).RationalPoint ℂ) :=
  infinite_rationalPoint_fermatCurve_of_isAlgClosed ℂ (by decide)

/-- Over any algebraic number field `K`, the Fermat curve `fermatCurve K n` of degree `n ≥ 4` has
finitely many `K`-rational points. -/
@[megatheorem_corollary]
theorem finite_rationalPoint_fermatCurve_of_numberField (K : Type u) [Field K] [NumberField K]
    {n : ℕ} (hn : 4 ≤ n) : Finite ((fermatCurve K n ↘ Spec (.of K)).RationalPoint K) :=
  projectivePlaneCurve.finite_rationalPoint_of_numberField (isHomogeneous_fermatPoly K n) hn
    (isUniversallyNonsingular_fermatPoly (by exact_mod_cast (by omega : n ≠ 0)))

/-- Under standard Lean axioms, finite-field base case: over `ZMod 5`, the Fermat quartic
`fermatCurve (ZMod 5) 4` has
cohomological genus `3` and finitely many `ZMod 5`-rational points. -/
theorem finite_rationalPoint_fermatCurve_four_zmod_five :
    have : NeZero (4 : ZMod 5) := ⟨by decide⟩
    have : Fact (Nat.Prime 5) := ⟨by decide⟩
    (fermatCurve (ZMod 5) 4).genus (ZMod 5) = 3 ∧
      Finite ((fermatCurve (ZMod 5) 4 ↘ Spec (.of (ZMod 5))).RationalPoint (ZMod 5)) := by
  have : NeZero (4 : ZMod 5) := ⟨by decide⟩
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  exact ⟨genus_fermatCurve_of_neZero (ZMod 5) 4,
    projectivePlaneCurve.finite_rationalPoint (isHomogeneous_fermatPoly (ZMod 5) 4) (by decide)
      inferInstance⟩

end TauCeti.AlgebraicGeometry

namespace AlgebraicGeometry

/-- The field `ℂ` of complex numbers does **not** satisfy `HasFaltingsMordell ℂ`, witnessed by the
genus-`3` Fermat quartic `fermatCurve ℂ 4`. -/
theorem not_hasFaltingsMordell_complex : ¬ HasFaltingsMordell ℂ := by
  intro hFM
  have : Finite ((TauCeti.AlgebraicGeometry.fermatCurve ℂ 4 ↘ Spec (.of ℂ)).RationalPoint ℂ) :=
    hFM.finite_rationalPoint_of_two_le_genus (TauCeti.AlgebraicGeometry.fermatCurve ℂ 4)
      (TauCeti.AlgebraicGeometry.genus_fermatCurve_four_complex.symm ▸ by decide)
  have := TauCeti.AlgebraicGeometry.infinite_rationalPoint_fermatCurve_four_complex
  exact not_finite ((TauCeti.AlgebraicGeometry.fermatCurve ℂ 4 ↘ Spec (.of ℂ)).RationalPoint ℂ)

/-! ### 4. Mordell's Fermat finiteness corollary and Filaseta's multiples theorem -/

section MordellAndFilaseta

private theorem isCoprime_left_of_pow_add_pow_eq {a b c : ℤ} {n : ℕ} (hn : 1 ≤ n)
    (hab : IsCoprime a b) (heq : a ^ n + b ^ n = c ^ n) : IsCoprime a c :=
  (IsCoprime.pow_iff (m := n) (n := n) hn hn).mp <| by
    simpa only [one_mul, add_comm (b ^ n), heq] using
      (hab.pow (m := n) (n := n)).add_mul_right_right 1

/-- **Mordell's Fermat finiteness corollary** (`ℤ`, `Int.gcd` form): under `HasFaltingsMordell ℚ`,
for every integer `n ≥ 4` the set of coprime integer triples `(a, b, c) ∈ ℤ³` satisfying
`gcd(a, b) = 1` and `aⁿ + bⁿ = cⁿ` is finite. -/
theorem HasFaltingsMordell.finite_coprime_int_fermat_solutions (hFM : HasFaltingsMordell ℚ)
    {n : ℕ} (hn : 4 ≤ n) :
    {t : ℤ × ℤ × ℤ | Int.gcd t.1 t.2.1 = 1 ∧ t.1 ^ n + t.2.1 ^ n = t.2.2 ^ n}.Finite := by
  let S := {t : ℤ × ℤ × ℤ | Int.gcd t.1 t.2.1 = 1 ∧ t.1 ^ n + t.2.1 ^ n = t.2.2 ^ n}
  let S₀ := {t : ℤ × ℤ × ℤ | t ∈ S ∧ t.2.2 = 0}
  let S₁ := {t : ℤ × ℤ × ℤ | t ∈ S ∧ t.2.2 ≠ 0}
  have hS_union : S = S₀ ∪ S₁ := by
    ext t; simp only [S₀, S₁, Set.mem_union, Set.mem_ofPred_eq]; tauto
  have hS₀ : S₀.Finite := by
    let s01 : Set ℤ := ↑({-1, 0, 1} : Finset ℤ)
    have hs01 : s01.Finite := Finset.finite_toSet _
    refine (hs01.prod (hs01.prod (Set.finite_singleton (0 : ℤ)))).subset
      fun ⟨a, b, c⟩ ⟨⟨hgcd, heq⟩, hc0⟩ ↦ ?_
    subst hc0
    rw [zero_pow (by omega : n ≠ 0), add_eq_zero_iff_eq_neg] at heq
    have habs : a.natAbs ^ n = b.natAbs ^ n := by
      rw [← Int.natAbs_pow, ← Int.natAbs_pow, heq, Int.natAbs_neg]
    have hab_abs : a.natAbs = b.natAbs := Nat.pow_left_injective (by omega : n ≠ 0) habs
    have ha1 : a.natAbs = 1 := by
      rw [Int.gcd, ← hab_abs, Nat.gcd_self] at hgcd; exact hgcd
    have hb1 : b.natAbs = 1 := hab_abs ▸ ha1
    have hmem {z : ℤ} (hz : z.natAbs = 1) : z ∈ s01 := by
      rcases Int.natAbs_eq z with h | h <;> exact h.symm ▸ hz.symm ▸ Finset.mem_coe.mpr (by decide)
    exact ⟨hmem ha1, hmem hb1, rfl⟩
  have hQfin : {q : Fin 2 → ℚ |
      aeval q (TauCeti.dehomogenize 2 (TauCeti.fermatPoly ℚ n)) = 0}.Finite :=
    TauCeti.AlgebraicGeometry.projectivePlaneCurve.finite_dehomogenize_zeros
      (TauCeti.isHomogeneous_fermatPoly ℚ n) hn
      (TauCeti.isUniversallyNonsingular_fermatPoly (by exact_mod_cast (by omega : n ≠ 0))) 2
  have : Finite {q : Fin 2 → ℚ |
      aeval q (TauCeti.dehomogenize 2 (TauCeti.fermatPoly ℚ n)) = 0} := hQfin.to_subtype
  let mapToChart : S₁ →
      {q : Fin 2 → ℚ | aeval q (TauCeti.dehomogenize 2 (TauCeti.fermatPoly ℚ n)) = 0} × Bool :=
    fun ⟨⟨a, b, c⟩, ⟨_, heq⟩, hc⟩ ↦
      (⟨![(a : ℚ) / (c : ℚ), (b : ℚ) / (c : ℚ)], by
        have hcQ : (c : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hc
        have heqQ : (a : ℚ) ^ n + (b : ℚ) ^ n = (c : ℚ) ^ n := by exact_mod_cast heq
        rw [TauCeti.dehomogenize_two_fermatPoly]
        simp only [Set.mem_ofPred_eq, map_sub, map_add, map_pow, aeval_X, map_one,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, div_pow]
        rw [← add_div, heqQ, div_self (pow_ne_zero n hcQ), sub_self]⟩, decide (0 < c))
  have hinj : Function.Injective mapToChart := by
    rintro ⟨⟨a, b, c⟩, ⟨hgcd, heq⟩, hc⟩ ⟨⟨a', b', c'⟩, ⟨hgcd', heq'⟩, hc'⟩ hmap
    have hq : ![(a : ℚ) / (c : ℚ), (b : ℚ) / (c : ℚ)] =
        ![(a' : ℚ) / (c' : ℚ), (b' : ℚ) / (c' : ℚ)] := congrArg (Subtype.val ∘ Prod.fst) hmap
    have hsgn : decide (0 < c) = decide (0 < c') := congrArg Prod.snd hmap
    have hac : a * c' = a' * c := Int.cast_injective (α := ℚ) <| by
      simpa using (div_eq_div_iff (Int.cast_ne_zero.mpr hc) (Int.cast_ne_zero.mpr hc')).mp
        (congrFun hq 0)
    have hbc : b * c' = b' * c := Int.cast_injective (α := ℚ) <| by
      simpa using (div_eq_div_iff (Int.cast_ne_zero.mpr hc) (Int.cast_ne_zero.mpr hc')).mp
        (congrFun hq 1)
    have hcop_ac : IsCoprime c a :=
      (isCoprime_left_of_pow_add_pow_eq (by omega)
        (Int.isCoprime_iff_gcd_eq_one.mpr hgcd) heq).symm
    have hcop_a'c' : IsCoprime c' a' :=
      (isCoprime_left_of_pow_add_pow_eq (by omega)
        (Int.isCoprime_iff_gcd_eq_one.mpr hgcd') heq').symm
    have hcc' : c ∣ c' := hcop_ac.dvd_of_dvd_mul_right ⟨a', by linear_combination hac⟩
    have hc'c : c' ∣ c := hcop_a'c'.dvd_of_dvd_mul_right ⟨a, by linear_combination -hac⟩
    have habs_eq : c.natAbs = c'.natAbs :=
      Nat.dvd_antisymm (Int.natAbs_dvd_natAbs.mpr hcc') (Int.natAbs_dvd_natAbs.mpr hc'c)
    have hpos_iff : 0 < c ↔ 0 < c' := by simpa [decide_eq_decide] using hsgn
    have hceq : c = c' := by
      rcases Int.natAbs_eq c with h1 | h1 <;> rcases Int.natAbs_eq c' with h2 | h2 <;> omega
    subst hceq; cases mul_right_cancel₀ hc hac; cases mul_right_cancel₀ hc hbc; rfl
  have hS₁ : S₁.Finite := Set.finite_coe_iff.mp (Finite.of_injective mapToChart hinj)
  change S.Finite; rw [hS_union]; exact hS₀.union hS₁

/-- **Mordell's Fermat finiteness corollary** (`ℤ`, `IsCoprime` form): under
`HasFaltingsMordell ℚ`, for every `n ≥ 4` the set of triples `(a, b, c) ∈ ℤ³` with
`IsCoprime a b` and `aⁿ + bⁿ = cⁿ` is finite. -/
theorem HasFaltingsMordell.finite_isCoprime_int_fermat_solutions (hFM : HasFaltingsMordell ℚ)
    {n : ℕ} (hn : 4 ≤ n) :
    {t : ℤ × ℤ × ℤ | IsCoprime t.1 t.2.1 ∧ t.1 ^ n + t.2.1 ^ n = t.2.2 ^ n}.Finite := by
  simpa only [Int.isCoprime_iff_gcd_eq_one] using hFM.finite_coprime_int_fermat_solutions hn

/-- Under `HasFaltingsMordell ℚ`, for every `n ≥ 4` the set of coprime natural-number triples
`(a, b, c) ∈ ℕ³` satisfying `Nat.Coprime a b` and `aⁿ + bⁿ = cⁿ` is finite. -/
theorem HasFaltingsMordell.finite_coprime_nat_fermat_solutions (hFM : HasFaltingsMordell ℚ)
    {n : ℕ} (hn : 4 ≤ n) :
    {t : ℕ × ℕ × ℕ | Nat.Coprime t.1 t.2.1 ∧ t.1 ^ n + t.2.1 ^ n = t.2.2 ^ n}.Finite := by
  let castTriple : ℕ × ℕ × ℕ → ℤ × ℤ × ℤ := fun ⟨a, b, c⟩ ↦ ((a : ℤ), (b : ℤ), (c : ℤ))
  have hinj : Function.Injective castTriple := fun ⟨a₁, b₁, c₁⟩ ⟨a₂, b₂, c₂⟩ h ↦ by
    simp only [castTriple, Prod.mk.injEq, Int.natCast_inj] at h
    rcases h with ⟨rfl, rfl, rfl⟩; rfl
  refine (hFM.finite_coprime_int_fermat_solutions hn).preimage hinj.injOn |>.subset
    fun ⟨a, b, c⟩ ⟨hcop, heq⟩ ↦ ?_
  change Int.gcd (a : ℤ) (b : ℤ) = 1 ∧ (a : ℤ) ^ n + (b : ℤ) ^ n = (c : ℤ) ^ n
  exact ⟨by simpa [Int.gcd] using hcop, by exact_mod_cast heq⟩

/-- **Mordell's Fermat finiteness corollary** (positive integers): under `HasFaltingsMordell ℚ`,
for every `n ≥ 4` the set of coprime positive integer solutions `a, b, c ≥ 1` to `aⁿ + bⁿ = cⁿ`
is finite. -/
theorem HasFaltingsMordell.finite_coprime_pos_nat_fermat_solutions (hFM : HasFaltingsMordell ℚ)
    {n : ℕ} (hn : 4 ≤ n) :
    {t : ℕ × ℕ × ℕ | 1 ≤ t.1 ∧ 1 ≤ t.2.1 ∧ 1 ≤ t.2.2 ∧
      Nat.Coprime t.1 t.2.1 ∧ t.1 ^ n + t.2.1 ^ n = t.2.2 ^ n}.Finite :=
  (hFM.finite_coprime_nat_fermat_solutions hn).subset fun _ ⟨_, _, _, hcop, heq⟩ ↦ ⟨hcop, heq⟩

/-- **Filaseta's theorem (1984)** (`FermatLastTheoremFor` form): under `HasFaltingsMordell ℚ`, for
every integer `n ≥ 4`, there exists `K₀ : ℕ` such that `FermatLastTheoremFor (k * n)` holds for all
`k ≥ K₀`. -/
theorem HasFaltingsMordell.exists_fermatLastTheoremFor_mul (hFM : HasFaltingsMordell ℚ) {n : ℕ}
    (hn : 4 ≤ n) : ∃ K₀ : ℕ, ∀ k ≥ K₀, FermatLastTheoremFor (k * n) := by
  let Spos := {t : ℕ × ℕ × ℕ | 1 ≤ t.1 ∧ 1 ≤ t.2.1 ∧ 1 ≤ t.2.2 ∧
    Nat.Coprime t.1 t.2.1 ∧ t.1 ^ n + t.2.1 ^ n = t.2.2 ^ n}
  have hfin : Spos.Finite := hFM.finite_coprime_pos_nat_fermat_solutions hn
  let B : ℕ := (hfin.toFinset.image (fun t ↦ t.2.2)).sup id
  refine ⟨B + 1, fun k hk a b c ha hb hc habc ↦ ?_⟩
  let g := Nat.gcd a b
  have hg : 0 < g := Nat.gcd_pos_of_pos_left b (Nat.pos_of_ne_zero ha)
  let a₁ := a / g
  let b₁ := b / g
  have ha_eq : a₁ * g = a := Nat.div_mul_cancel (Nat.gcd_dvd_left a b)
  have hb_eq : b₁ * g = b := Nat.div_mul_cancel (Nat.gcd_dvd_right a b)
  have hcop₁ : Nat.Coprime a₁ b₁ := Nat.coprime_div_gcd_div_gcd hg
  have ha₁ : 1 ≤ a₁ := Nat.one_le_iff_ne_zero.mpr fun h0 ↦ ha (by simpa [a₁, h0] using ha_eq.symm)
  have hb₁ : 1 ≤ b₁ := Nat.one_le_iff_ne_zero.mpr fun h0 ↦ hb (by simpa [b₁, h0] using hb_eq.symm)
  have hgc : g ∣ c := (Nat.pow_dvd_pow_iff (n := k * n) (Nat.mul_pos (by omega) (by omega)).ne').mp
    ⟨a₁ ^ (k * n) + b₁ ^ (k * n), by
      calc
        c ^ (k * n) = (a₁ * g) ^ (k * n) + (b₁ * g) ^ (k * n) := by rw [ha_eq, hb_eq, habc]
        _ = g ^ (k * n) * (a₁ ^ (k * n) + b₁ ^ (k * n)) := by ring⟩
  let c₁ := c / g
  have hc_eq : c₁ * g = c := Nat.div_mul_cancel hgc
  have hc₁ : 1 ≤ c₁ := Nat.one_le_iff_ne_zero.mpr fun h0 ↦ hc (by simpa [c₁, h0] using hc_eq.symm)
  have heq₁ : a₁ ^ (k * n) + b₁ ^ (k * n) = c₁ ^ (k * n) := by
    refine Nat.mul_right_cancel (pow_pos hg (k * n)) ?_
    calc
      (a₁ ^ (k * n) + b₁ ^ (k * n)) * g ^ (k * n) = (a₁ * g) ^ (k * n) + (b₁ * g) ^ (k * n) := by
        ring
      _ = (c₁ * g) ^ (k * n) := by rw [ha_eq, hb_eq, hc_eq, habc]
      _ = c₁ ^ (k * n) * g ^ (k * n) := mul_pow c₁ g (k * n)
  have hmem : (a₁ ^ k, b₁ ^ k, c₁ ^ k) ∈ Spos :=
    ⟨one_le_pow₀ ha₁, one_le_pow₀ hb₁, one_le_pow₀ hc₁, hcop₁.pow k k,
      by simpa only [← pow_mul] using heq₁⟩
  have hw_le : c₁ ^ k ≤ B := Finset.le_sup (f := id)
    (Finset.mem_image.mpr ⟨(a₁ ^ k, b₁ ^ k, c₁ ^ k), hfin.mem_toFinset.mpr hmem, rfl⟩)
  have hc₁_ge_two : 2 ≤ c₁ := by
    by_contra! hc1
    have hc1_eq : c₁ = 1 := by omega
    have hsum : 2 ≤ a₁ ^ (k * n) + b₁ ^ (k * n) :=
      Nat.add_le_add (one_le_pow₀ ha₁) (one_le_pow₀ hb₁)
    rw [heq₁, hc1_eq, one_pow] at hsum; omega
  have hk_lt : k < c₁ ^ k :=
    lt_of_lt_of_le k.lt_two_pow_self (Nat.pow_le_pow_left hc₁_ge_two k)
  omega

/-- **Filaseta's theorem (1984)** (positive-integer form): under `HasFaltingsMordell ℚ`, for `n ≥ 4`
there exists `K₀` with `a ^ (k * n) + b ^ (k * n) ≠ c ^ (k * n)` (`k ≥ K₀`, `a, b, c ≥ 1`). -/
theorem HasFaltingsMordell.exists_forall_pos_pow_mul_add_ne (hFM : HasFaltingsMordell ℚ) {n : ℕ}
    (hn : 4 ≤ n) : ∃ K₀ : ℕ, ∀ k ≥ K₀, ∀ a b c : ℕ, 1 ≤ a → 1 ≤ b → 1 ≤ c →
      a ^ (k * n) + b ^ (k * n) ≠ c ^ (k * n) :=
  let ⟨K₀, hK₀⟩ := hFM.exists_fermatLastTheoremFor_mul hn
  ⟨K₀, fun k hk a b c ha hb hc ↦ hK₀ k hk a b c (by omega) (by omega) (by omega)⟩

/-- **High prime-power Fermat exponents** (`FermatLastTheoremFor` form): under
`HasFaltingsMordell ℚ`, for every prime `p`, there exists `r₀ : ℕ` such that
`FermatLastTheoremFor (p ^ r)` holds for all `r ≥ r₀`. -/
theorem HasFaltingsMordell.exists_fermatLastTheoremFor_prime_pow (hFM : HasFaltingsMordell ℚ)
    {p : ℕ} (hp : p.Prime) : ∃ r₀ : ℕ, ∀ r ≥ r₀, FermatLastTheoremFor (p ^ r) := by
  obtain ⟨K₀, hK₀⟩ := hFM.exists_fermatLastTheoremFor_mul (Nat.pow_le_pow_left hp.two_le 2)
  refine ⟨K₀ + 2, fun r hr ↦ ?_⟩
  have hr_eq : p ^ r = p ^ (r - 2) * p ^ 2 := by
    rw [← pow_add, Nat.sub_add_cancel (by omega : 2 ≤ r)]
  rw [hr_eq]
  exact hK₀ (p ^ (r - 2)) (le_trans (by omega : K₀ ≤ r - 2)
    (le_trans (r - 2).lt_two_pow_self.le (Nat.pow_le_pow_left hp.two_le (r - 2))))

/-- **High prime-power Fermat exponents** (positive-integer form): under `HasFaltingsMordell ℚ`,
for prime `p`, `a ^ (p ^ r) + b ^ (p ^ r) ≠ c ^ (p ^ r)` holds for large `r` (`a, b, c ≥ 1`). -/
theorem HasFaltingsMordell.exists_forall_pos_prime_pow_add_ne (hFM : HasFaltingsMordell ℚ) {p : ℕ}
    (hp : p.Prime) : ∃ r₀ : ℕ, ∀ r ≥ r₀, ∀ a b c : ℕ, 1 ≤ a → 1 ≤ b → 1 ≤ c →
      a ^ (p ^ r) + b ^ (p ^ r) ≠ c ^ (p ^ r) :=
  let ⟨r₀, hr₀⟩ := hFM.exists_fermatLastTheoremFor_prime_pow hp
  ⟨r₀, fun r hr a b c ha hb hc ↦ hr₀ r hr a b c (by omega) (by omega) (by omega)⟩

/-- **Mordell's Fermat finiteness corollary** (`ℤ`, `Int.gcd` form): for `n ≥ 4`, coprime integer
solutions to `aⁿ + bⁿ = cⁿ` are finite. -/
@[megatheorem_corollary]
theorem finite_coprime_int_fermat_solutions {n : ℕ} (hn : 4 ≤ n) :
    {t : ℤ × ℤ × ℤ | Int.gcd t.1 t.2.1 = 1 ∧ t.1 ^ n + t.2.1 ^ n = t.2.2 ^ n}.Finite :=
  hasFaltingsMordell_rat.finite_coprime_int_fermat_solutions hn

/-- **Mordell's Fermat finiteness corollary** (`ℤ`, `IsCoprime` form): for `n ≥ 4`, `IsCoprime`
integer solutions to `aⁿ + bⁿ = cⁿ` form a finite set. -/
@[megatheorem_corollary]
theorem finite_isCoprime_int_fermat_solutions {n : ℕ} (hn : 4 ≤ n) :
    {t : ℤ × ℤ × ℤ | IsCoprime t.1 t.2.1 ∧ t.1 ^ n + t.2.1 ^ n = t.2.2 ^ n}.Finite :=
  hasFaltingsMordell_rat.finite_isCoprime_int_fermat_solutions hn

/-- **Mordell's Fermat finiteness corollary** (`ℕ` form): for `n ≥ 4`, coprime natural-number
solutions to `aⁿ + bⁿ = cⁿ` form a finite set. -/
@[megatheorem_corollary]
theorem finite_coprime_nat_fermat_solutions {n : ℕ} (hn : 4 ≤ n) :
    {t : ℕ × ℕ × ℕ | Nat.Coprime t.1 t.2.1 ∧ t.1 ^ n + t.2.1 ^ n = t.2.2 ^ n}.Finite :=
  hasFaltingsMordell_rat.finite_coprime_nat_fermat_solutions hn

/-- **Mordell's Fermat finiteness corollary** (positive integers): for `n ≥ 4`, coprime positive
integer solutions to `aⁿ + bⁿ = cⁿ` are finite. -/
@[megatheorem_corollary]
theorem finite_coprime_pos_nat_fermat_solutions {n : ℕ} (hn : 4 ≤ n) :
    {t : ℕ × ℕ × ℕ | 1 ≤ t.1 ∧ 1 ≤ t.2.1 ∧ 1 ≤ t.2.2 ∧
      Nat.Coprime t.1 t.2.1 ∧ t.1 ^ n + t.2.1 ^ n = t.2.2 ^ n}.Finite :=
  hasFaltingsMordell_rat.finite_coprime_pos_nat_fermat_solutions hn

/-- **Filaseta's theorem (1984)** (`FermatLastTheoremFor` form): for `n ≥ 4`,
`FermatLastTheoremFor (k * n)` holds for all sufficiently large `k`. -/
@[megatheorem_corollary]
theorem exists_fermatLastTheoremFor_mul {n : ℕ} (hn : 4 ≤ n) :
    ∃ K₀ : ℕ, ∀ k ≥ K₀, FermatLastTheoremFor (k * n) :=
  hasFaltingsMordell_rat.exists_fermatLastTheoremFor_mul hn

/-- **Filaseta's theorem (1984)** (positive-integer form): for `n ≥ 4`,
`a ^ (k * n) + b ^ (k * n) ≠ c ^ (k * n)` for all sufficiently large `k` and `a, b, c ≥ 1`. -/
@[megatheorem_corollary]
theorem exists_forall_pos_pow_mul_add_ne {n : ℕ} (hn : 4 ≤ n) :
    ∃ K₀ : ℕ, ∀ k ≥ K₀, ∀ a b c : ℕ, 1 ≤ a → 1 ≤ b → 1 ≤ c →
      a ^ (k * n) + b ^ (k * n) ≠ c ^ (k * n) :=
  hasFaltingsMordell_rat.exists_forall_pos_pow_mul_add_ne hn

/-- **High prime-power Fermat exponents** (`FermatLastTheoremFor` form): for every prime `p`,
`FermatLastTheoremFor (p ^ r)` holds for all sufficiently large `r`. -/
@[megatheorem_corollary]
theorem exists_fermatLastTheoremFor_prime_pow {p : ℕ} (hp : p.Prime) :
    ∃ r₀ : ℕ, ∀ r ≥ r₀, FermatLastTheoremFor (p ^ r) :=
  hasFaltingsMordell_rat.exists_fermatLastTheoremFor_prime_pow hp

/-- **High prime-power Fermat exponents** (positive-integer form): for every prime `p`,
`a ^ (p ^ r) + b ^ (p ^ r) ≠ c ^ (p ^ r)` for all sufficiently large `r` and `a, b, c ≥ 1`. -/
@[megatheorem_corollary]
theorem exists_forall_pos_prime_pow_add_ne {p : ℕ} (hp : p.Prime) :
    ∃ r₀ : ℕ, ∀ r ≥ r₀, ∀ a b c : ℕ, 1 ≤ a → 1 ≤ b → 1 ≤ c →
      a ^ (p ^ r) + b ^ (p ^ r) ≠ c ^ (p ^ r) :=
  hasFaltingsMordell_rat.exists_forall_pos_prime_pow_add_ne hp

/-- Sharpness witness for `4 ≤ n` at `n = 2` (under standard Lean axioms): there are infinitely
many coprime
integer triples `(a, b, c) ∈ ℤ³` satisfying `a² + b² = c²`. -/
theorem infinite_coprime_int_fermat_solutions_two :
    {t : ℤ × ℤ × ℤ | Int.gcd t.1 t.2.1 = 1 ∧ t.1 ^ 2 + t.2.1 ^ 2 = t.2.2 ^ 2}.Infinite := by
  let f : ℕ → ℤ × ℤ × ℤ := fun k ↦
    (2 * (k : ℤ) + 1, 2 * (k : ℤ) ^ 2 + 2 * (k : ℤ), 2 * (k : ℤ) ^ 2 + 2 * (k : ℤ) + 1)
  refine Set.infinite_of_injective_forall_mem (f := f) (fun k₁ k₂ h ↦ ?_) fun k ↦ ?_
  · have h1 : 2 * (k₁ : ℤ) + 1 = 2 * (k₂ : ℤ) + 1 := congrArg Prod.fst h
    omega
  · exact ⟨Int.isCoprime_iff_gcd_eq_one.mp ⟨2 * (k : ℤ) + 1, -2, by ring⟩, by ring⟩

end MordellAndFilaseta

end AlgebraicGeometry
