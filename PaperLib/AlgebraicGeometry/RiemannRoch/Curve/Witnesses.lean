module

public import Mathlib.AlgebraicGeometry.AffineSpace
public import TauCeti.AlgebraicGeometry.VectorBundle.Degree
public import TauCeti.AlgebraicGeometry.VectorBundle.Determinant.Basic

import PaperLib.AlgebraicGeometry.RiemannRoch.Curve.Cohomology
import TauCeti.AlgebraicGeometry.LineBundle.ProjectiveLine
import TauCeti.AlgebraicGeometry.Scheme.Regular.Scheme

/-!
# Curve Riemann–Roch Base-Case Witnesses and Hypothesis-Sharpness Counterexamples

Base-case (under standard Lean axioms) witnesses and hypothesis-sharpness counterexamples
accompanying the Curve
Riemann–Roch and Vector-Bundle Serre Duality theorem:

1. **Under standard Lean axioms, determinant-degree base cases**:
   Verifies `deg_K(E) = deg_Euler(det E)` unconditionally under standard Lean axioms for trivial
   bundles of any
   rank (`vectorBundleDegree_eq_eulerDegree_determinant_free`) and for all rank-`1` bundles
   (`vectorBundleDegree_eq_eulerDegree_determinant_one`), together with the determinant Atiyah–Weil
   formula for trivial bundles on `ℙ¹_K`.
2. **Non-properness sharpness (`affineLine K`)**:
   Constructs `𝔸¹_K = 𝔸(ULift (Fin 1); Spec K)`, proving it is integral, smooth of relative
   dimension `1`, and of Krull dimension `1`, yet non-proper over `Spec K` with
   infinite-dimensional global sections `H⁰(𝔸¹_K, 𝒪)` (causing Mathlib's totalized `finrank` to
   evaluate to `0`).
3. **Smoothness sharpness (`cuspidalCurveRing K`)**:
   Constructs the cuspidal cubic coordinate ring `K[t², t³] ⊆ K[t]`, proving it is an integral
   domain that is not integrally closed, hence `Spec K[t², t³] ⟶ Spec K` is not smooth.

## Main declarations

- `FiniteLocallyFreeSheaf.FixedRank.vectorBundleDegree_eq_eulerDegree_determinant_free`,
  `FiniteLocallyFreeSheaf.FixedRank.vectorBundleDegree_eq_eulerDegree_determinant_one`,
  `TauCeti.AlgebraicGeometry.projectiveLine.eulerCharBelow_free_eq_determinant_add`.
- `TauCeti.AlgebraicGeometry.affineLine`, `TauCeti.AlgebraicGeometry.affineLine_def`,
  `TauCeti.AlgebraicGeometry.affineLine.topologicalKrullDim_eq_one`,
  `TauCeti.AlgebraicGeometry.affineLine.instNontrivial`,
  `TauCeti.AlgebraicGeometry.affineLine.not_isProper`,
  `TauCeti.AlgebraicGeometry.affineLine.not_isCurveOver`,
  `TauCeti.AlgebraicGeometry.affineLine.not_finiteDimensional_cohomology_zero_trivial`,
  `TauCeti.AlgebraicGeometry.affineLine.finrank_cohomology_zero_trivial_eq_zero`.
- `TauCeti.AlgebraicGeometry.cuspidalCurveRing`, `TauCeti.AlgebraicGeometry.cuspidalCurveRing_def`,
  `TauCeti.AlgebraicGeometry.cuspidalCurveRing.coeff_one_eq_zero`,
  `TauCeti.AlgebraicGeometry.cuspidalCurveRing.isDomain`,
  `TauCeti.AlgebraicGeometry.cuspidalCurveRing.not_isIntegrallyClosed`,
  `TauCeti.AlgebraicGeometry.cuspidalCurveRing.not_smooth`.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Scheme.Modules
open Module (finrank)

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Scheme.Modules (Cohomology)

universe u

noncomputable section

/-! ### Section 1: Base-Case (under standard Lean axioms) Witnesses -/

namespace FiniteLocallyFreeSheaf.FixedRank

/-- **Under standard Lean axioms, determinant degree base case (trivial bundles)**: on any scheme
`X` over a field `K`
and any rank `r : ℕ`, `deg_K(𝒪_X^r) = deg_Euler(det(𝒪_X^r))` (both vanish unconditionally). -/
theorem vectorBundleDegree_eq_eulerDegree_determinant_free (K : Type u) [Field K] (X : Scheme.{u})
    [X.Over (Spec (.of K))] (r : ℕ) :
    (FixedRank.free X r).vectorBundleDegree K =
      ((FiniteLocallyFreeSheaf.determinant X r).obj (FixedRank.free X r)).eulerDegree K := by
  rw [vectorBundleDegree_free,
    InvertibleSheaf.eulerDegree_congr K
      ((SheafOfModules.isInvertible X).ι.mapIso (FiniteLocallyFreeSheaf.determinantFreeIso X r)),
    InvertibleSheaf.eulerDegree_trivial]

/-- **Under standard Lean axioms, determinant degree base case (rank `1`)**: on any scheme `X`
over a field `K`, every
rank-`1` vector bundle `E` satisfies `deg_K(E) = deg_Euler(det E)` unconditionally. -/
theorem vectorBundleDegree_eq_eulerDegree_determinant_one (K : Type u) [Field K] {X : Scheme.{u}}
    [X.Over (Spec (.of K))] (E : FixedRank X 1) :
    E.vectorBundleDegree K = ((FiniteLocallyFreeSheaf.determinant X 1).obj E).eulerDegree K := by
  let e : ((FiniteLocallyFreeSheaf.determinant X 1).obj E).obj ≅
      ((FixedRank.toInvertible X).obj E).obj :=
    (Scheme.Modules.isFiniteLocallyFree X).ι.mapIso
      ((FiniteLocallyFreeSheaf.determinantOneIso X).app E) ≪≫
    eqToIso (FixedRank.toInvertible_obj_obj X E).symm
  rw [vectorBundleDegree_eq_eulerDegree_toInvertible, InvertibleSheaf.eulerDegree_congr K e.symm]

end FiniteLocallyFreeSheaf.FixedRank

/-- **standard Lean axioms Atiyah–Weil determinant check on `ℙ¹_K`**: for every rank `r : ℕ`,
the trivial
vector bundle `𝒪_{ℙ¹_K}^r` satisfies
`χ_{≤ 2}(ℙ¹_K, 𝒪^r) = deg_Euler(det(𝒪^r)) + r (1 - g(ℙ¹_K))`. -/
theorem projectiveLine.eulerCharBelow_free_eq_determinant_add (K : Type u) [Field K] (r : ℕ) :
    eulerCharBelow K (projectiveLine K)
        (FiniteLocallyFreeSheaf.FixedRank.free (projectiveLine K) r).obj.obj 2 =
      ((FiniteLocallyFreeSheaf.determinant (projectiveLine K) r).obj
        (FiniteLocallyFreeSheaf.FixedRank.free (projectiveLine K) r)).eulerDegree K +
        (r : ℤ) * (1 - ((projectiveLine K).genus K : ℤ)) := by
  open FiniteLocallyFreeSheaf.FixedRank in
  rw [eulerCharBelow_eq_vectorBundleDegree_add_of_isIntegrallyClosedIn,
    vectorBundleDegree_eq_eulerDegree_determinant_free]

/-! ### Section 2: Hypothesis (under standard Lean axioms)-Sharpness Counterexamples -/

/-- The affine line `𝔸¹_K = 𝔸(ULift (Fin 1); Spec K)` over a field `K`. -/
def affineLine (K : Type u) [Field K] : Scheme.{u} :=
  𝔸(ULift.{u} (Fin 1); Spec (.of K))

/-- Definitional unfolding of `affineLine`. -/
lemma affineLine_def (K : Type u) [Field K] :
    affineLine K = 𝔸(ULift.{u} (Fin 1); Spec (.of K)) :=
  rfl

namespace affineLine

variable (K : Type u) [Field K]

/-- The affine line `𝔸¹_K` lies canonically over `Spec K`. -/
instance instOver : (affineLine K).Over (Spec (.of K)) :=
  inferInstanceAs (𝔸(ULift.{u} (Fin 1); Spec (.of K)).Over (Spec (.of K)))

/-- The affine line `𝔸¹_K` is an integral scheme. -/
instance instIsIntegral : IsIntegral (affineLine K) :=
  inferInstanceAs (IsIntegral 𝔸(ULift.{u} (Fin 1); Spec (.of K)))

/-- The affine line `𝔸¹_K` is smooth of relative dimension `1` over `Spec K`. -/
instance instSmoothOfRelativeDimension :
    SmoothOfRelativeDimension 1 (affineLine K ↘ Spec (.of K)) :=
  inferInstanceAs (SmoothOfRelativeDimension 1 (𝔸(ULift.{u} (Fin 1); Spec (.of K)) ↘ Spec (.of K)))

/-- The affine line `𝔸¹_K` has topological Krull dimension `1`. -/
theorem topologicalKrullDim_eq_one : topologicalKrullDim (affineLine K) = 1 :=
  topologicalKrullDim_eq_of_smoothOfRelativeDimension (affineLine K ↘ Spec (.of K))

/-- The affine line `𝔸¹_K` has at least two distinct scheme points (since its Krull dimension is
`1`). -/
instance instNontrivial : Nontrivial (affineLine K) := by
  refine not_subsingleton_iff_nontrivial.mp fun hsub ↦ ?_
  have : Subsingleton (TopologicalSpace.IrreducibleCloseds (affineLine K)) :=
    ⟨fun s t ↦ by
      ext x
      obtain ⟨y, hy⟩ := s.isIrreducible.nonempty
      obtain ⟨z, hz⟩ := t.isIrreducible.nonempty
      exact ⟨fun _ ↦ Subsingleton.elim x z ▸ hz, fun _ ↦ Subsingleton.elim x y ▸ hy⟩⟩
  have hle : topologicalKrullDim (affineLine K) ≤ 0 := Order.krullDim_nonpos_of_subsingleton
  rw [topologicalKrullDim_eq_one K] at hle
  exact absurd hle (by decide)

/-- **Non-properness sharpness**: the affine line `𝔸¹_K` is integral, smooth of relative dimension
`1`, and of Krull dimension `1`, yet its structure morphism `𝔸¹_K ⟶ Spec K` is not proper. -/
theorem not_isProper : ¬ IsProper (affineLine K ↘ Spec (.of K)) := by
  intro hP
  have hAff : IsAffineHom (affineLine K ↘ Spec (.of K)) :=
    inferInstanceAs (IsAffineHom (𝔸(ULift.{u} (Fin 1); Spec (.of K)) ↘ Spec (.of K)))
  have hFin : IsFinite (affineLine K ↘ Spec (.of K)) :=
    IsFinite.iff_isProper_and_isAffineHom.mpr ⟨hP, hAff⟩
  have hInt : IsIntegralHom (affineLine K ↘ Spec (.of K)) := inferInstance
  exact AffineSpace.not_isIntegralHom (n := ULift.{u} (Fin 1)) (S := Spec (.of K)) hInt

/-- The affine line `𝔸¹_K` is not a proper curve (`Scheme.IsCurveOver K`). -/
theorem not_isCurveOver : ¬ (affineLine K).IsCurveOver K := fun h ↦
  not_isProper K h.toIsProper

/-- **Failure of finiteness of `H⁰` without properness**: the global-section space
`H⁰(𝔸¹_K, 𝒪)` is not finite-dimensional over `K`. -/
theorem not_finiteDimensional_cohomology_zero_trivial :
    ¬ FiniteDimensional K (Cohomology (InvertibleSheaf.trivial (affineLine K)).obj 0) := by
  intro hfd
  let A := MvPolynomial (ULift.{u} (Fin 1)) K
  let e : affineLine K ≅ Spec (.of A) := AffineSpace.SpecIso (ULift.{u} (Fin 1)) (.of K)
  let _ : Algebra K Γ(affineLine K, ⊤) :=
    (((affineLine K).baseRingToStructurePresheaf K).app (Opposite.op ⊤)).hom.toAlgebra
  let ringIso : Γ(affineLine K, ⊤) ≃+* A :=
    (Scheme.Γ.mapIso e.symm.op ≪≫ Scheme.ΓSpecIso (.of A)).commRingCatIsoToRingEquiv
  have hcomm : ∀ r : K, ringIso (algebraMap K Γ(affineLine K, ⊤) r) = algebraMap K A r := by
    intro r
    have hbase : ((affineLine K).baseRingToStructurePresheaf K).app (Opposite.op ⊤) r =
        (affineLine K ↘ Spec (.of K)).appTop ((Scheme.ΓSpecIso (.of K)).inv r) := by
      rw [Scheme.baseRingToStructurePresheaf_app_top]
      exact baseRingToGlobalSections_apply K (affineLine K) r
    have hover : e.inv ≫ affineLine K ↘ Spec (.of K) =
        Spec.map (CommRingCat.ofHom MvPolynomial.C) :=
      AffineSpace.SpecIso_inv_over (.of K)
    have hmap : (Scheme.ΓSpecIso (.of K)).inv ≫ (affineLine K ↘ Spec (.of K)).appTop ≫
        e.inv.appTop ≫ (Scheme.ΓSpecIso (.of A)).hom = CommRingCat.ofHom MvPolynomial.C := by
      rw [← Scheme.Hom.comp_appTop_assoc, hover, ← Category.assoc,
        ← Scheme.ΓSpecIso_inv_naturality, Category.assoc, Iso.inv_hom_id, Category.comp_id]
    change (Scheme.ΓSpecIso (.of A)).hom (e.inv.appTop
      (((affineLine K).baseRingToStructurePresheaf K).app (Opposite.op ⊤) r)) =
      MvPolynomial.C r
    rw [hbase]
    exact ConcreteCategory.congr_hom hmap r
  let linEquiv : Cohomology (InvertibleSheaf.trivial (affineLine K)).obj 0 ≃ₗ[K] A :=
    ((trivialCohomologyBaseLinearEquiv K (affineLine K) 0).trans
      ((cohomologyZeroBaseLinearEquiv K (affineLine K) _).trans
        (structureSheafSectionsBaseLinearEquiv K (affineLine K)))).trans
      (AlgEquiv.ofRingEquiv (f := ringIso) hcomm).toLinearEquiv
  have hfdA : FiniteDimensional K A := Module.Finite.equiv linEquiv
  have hfin : Finite (ULift.{u} (Fin 1) →₀ ℕ) :=
    (FiniteDimensional.fintypeBasisIndex (MvPolynomial.basisMonomials (ULift.{u} (Fin 1)) K)).finite
  have hinj : Function.Injective (fun n : ℕ ↦ Finsupp.single (ULift.up (0 : Fin 1)) n) :=
    Finsupp.single_injective _
  have _ : Finite ℕ := Finite.of_injective _ hinj
  exact not_finite ℕ

/-- Because `H⁰(𝔸¹_K, 𝒪)` is infinite-dimensional, Mathlib's totalized `finrank` evaluates to `0`
(violating the proper-curve normalization `h⁰(𝒪) = 1`). -/
theorem finrank_cohomology_zero_trivial_eq_zero :
    finrank K (Cohomology (InvertibleSheaf.trivial (affineLine K)).obj 0) = 0 :=
  Module.finrank_of_not_finite (not_finiteDimensional_cohomology_zero_trivial K)

end affineLine

/-- Coordinate ring `K[t², t³] ⊆ K[t]` of the affine cuspidal cubic curve over a field `K`. -/
def cuspidalCurveRing (K : Type u) [Field K] : Subalgebra K (Polynomial K) :=
  Algebra.adjoin K {(Polynomial.X : Polynomial K) ^ 2, Polynomial.X ^ 3}

/-- Definitional unfolding of `cuspidalCurveRing`. -/
lemma cuspidalCurveRing_def (K : Type u) [Field K] :
    cuspidalCurveRing K = Algebra.adjoin K {(Polynomial.X : Polynomial K) ^ 2, Polynomial.X ^ 3} :=
  rfl

namespace cuspidalCurveRing

variable (K : Type u) [Field K]

/-- Every polynomial in `K[t², t³]` has vanishing linear coefficient. -/
lemma coeff_one_eq_zero (f : cuspidalCurveRing K) : (f : Polynomial K).coeff 1 = 0 := by
  refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ f.property
  · rintro p (rfl | rfl)
    · simp [Polynomial.coeff_X_pow]
    · simp [Polynomial.coeff_X_pow]
  · intro r
    simp
  · intro p q _ _ hp hq
    simp [hp, hq]
  · intro p q _ _ hp hq
    rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_succ]
    simp [hp, hq]

/-- The cuspidal coordinate ring `K[t², t³]` is an integral domain. -/
theorem isDomain : IsDomain (cuspidalCurveRing K) :=
  inferInstance

/-- **Non-normality of the cuspidal cubic**: `K[t², t³]` is not integrally closed in its fraction
field, since `t = t³ / t²` satisfies `t² - t² = 0` over `K[t², t³]` yet `t ∉ K[t², t³]`. -/
theorem not_isIntegrallyClosed : ¬ IsIntegrallyClosed (cuspidalCurveRing K) := by
  intro hIC
  let R := cuspidalCurveRing K
  let x2 : R := ⟨(Polynomial.X : Polynomial K) ^ 2,
    Algebra.subset_adjoin (Set.mem_insert _ _)⟩
  let x3 : R := ⟨(Polynomial.X : Polynomial K) ^ 3,
    Algebra.subset_adjoin (Set.mem_insert_of_mem _ rfl)⟩
  have hx2_ne : x2 ≠ 0 := by
    intro h0
    have hpoly : ((Polynomial.X : Polynomial K) ^ 2) = 0 := congrArg Subtype.val h0
    exact pow_ne_zero 2 Polynomial.X_ne_zero hpoly
  have hx2_frac_ne : algebraMap R (FractionRing R) x2 ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective R (FractionRing R))).mpr hx2_ne
  let q : FractionRing R := algebraMap R (FractionRing R) x3 / algebraMap R (FractionRing R) x2
  have hrel : x3 ^ 2 = x2 ^ 3 := by
    ext1
    change ((Polynomial.X : Polynomial K) ^ 3) ^ 2 = ((Polynomial.X : Polynomial K) ^ 2) ^ 3
    ring
  have hq_sq : q ^ 2 = algebraMap R (FractionRing R) x2 := by
    dsimp [q]
    rw [div_pow, ← map_pow, ← map_pow, hrel, pow_succ, map_mul, map_pow,
      mul_div_cancel_left₀ _ (pow_ne_zero 2 hx2_frac_ne)]
  have hint : IsIntegral R q := by
    refine ⟨Polynomial.X ^ 2 - Polynomial.C x2,
      Polynomial.monic_X_pow_sub_C x2 (by norm_num), ?_⟩
    simp [hq_sq]
  obtain ⟨y, hy⟩ := (isIntegrallyClosedIn_iff.mp hIC).2 hint
  have hmul_frac : algebraMap R (FractionRing R) (y * x2) = algebraMap R (FractionRing R) x3 := by
    rw [map_mul, hy]
    dsimp [q]
    exact div_mul_cancel₀ _ hx2_frac_ne
  have hmul : y * x2 = x3 := IsFractionRing.injective R (FractionRing R) hmul_frac
  have hpoly : (y : Polynomial K) * Polynomial.X ^ 2 = Polynomial.X * Polynomial.X ^ 2 := by
    have hval := congrArg Subtype.val hmul
    simpa [x2, x3, pow_succ', mul_comm] using hval
  have hy_eq : (y : Polynomial K) = Polynomial.X :=
    mul_right_cancel₀ (pow_ne_zero 2 Polynomial.X_ne_zero) hpoly
  have h1 : (1 : K) = 0 := by
    have hc := coeff_one_eq_zero K y
    rw [hy_eq, Polynomial.coeff_X_one] at hc
    exact hc
  exact one_ne_zero h1

/-- **Smoothness sharpness**: `Spec K[t², t³] ⟶ Spec K` is not smooth, since smoothness over the
regular base `Spec K` forces regularity and hence normality of the coordinate ring. -/
theorem not_smooth : ¬ Smooth (Spec (.of (cuspidalCurveRing K)) ↘ Spec (.of K)) := by
  intro hS
  have hReg : IsRegular (Spec (.of (cuspidalCurveRing K))) :=
    IsRegular.of_smooth (Spec (.of (cuspidalCurveRing K)) ↘ Spec (.of K))
  have hRegRing : IsRegularRing (cuspidalCurveRing K) :=
    (isRegular_Spec_iff (.of (cuspidalCurveRing K))).mp hReg
  exact not_isIntegrallyClosed K (TauCeti.IsRegularRing.isIntegrallyClosed (cuspidalCurveRing K))

end cuspidalCurveRing

end

end TauCeti.AlgebraicGeometry
