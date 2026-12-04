module

public import PaperLib.RingTheory.PolynomialLaw.Determinant
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import TauCeti.RingTheory.Deformation.ArtinLocalAlg

import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

/-!
# Two-Dimensional Cayley–Hamilton Trace Forms and Pseudorepresentations

This module develops characteristic-free two-dimensional Cayley–Hamilton trace forms on associative
unital algebras and two-dimensional pseudorepresentations `(T, D)` of monoids and groups over
commutative rings, together with their Artinian pseudodeformation functors, matrix and reducible
character realizations, `R`-linear extensions to monoid algebras, polynomial-law determinant
bridges, trace-determinant and group-inversion identities, and the characteristic-`2` counterexample
over `(ZMod 2)[ε]` separating pseudorepresentations with identical zero trace.

## Main declarations

* `GaloisDeformation.IsCayleyHamiltonTraceForm`,
  `GaloisDeformation.isCayleyHamiltonTraceForm_traceLinearMap_fin_two`,
  `GaloisDeformation.not_isCayleyHamiltonTraceForm_zero`: two-dimensional Cayley–Hamilton trace
  forms `T : E →ₗ[R] R`, the `2 × 2` matrix trace instance, and witnesses over `ℤ`.
* `GaloisDeformation.Pseudorep`, `GaloisDeformation.Pseudorep.charpoly`,
  `GaloisDeformation.Pseudorep.map`, `GaloisDeformation.Pseudorep.comap`: two-dimensional
  pseudorepresentations `(T, D)`, characteristic polynomials `X ^ 2 - C (T g) * X + C (D g)`,
  scalar change along `R →+* S`, and monoid pullback along `H →* G`.
* `GaloisDeformation.Pseudodeformation`, `GaloisDeformation.Pseudodeformation.map`,
  `GaloisDeformation.pseudodeformationFunctor`: deformations of `P₀ : Pseudorep G k` over
  `TauCeti.Deformation.ArtinLocalAlg Λ k` and the functor `ArtinLocalAlg Λ k ⥤ Type*`.
* `GaloisDeformation.Pseudorep.ofMatrixHom`, `GaloisDeformation.Pseudorep.ofGL2`,
  `GaloisDeformation.Pseudorep.ofCharacters`, `GaloisDeformation.Pseudorep.charpoly_ofMatrixHom`,
  `GaloisDeformation.Pseudorep.ofMatrixHom_conj_gl2`, `GaloisDeformation.Pseudorep.ofGL2_conj`:
  matrix, `\mathrm{GL}_2(R)`, and character realizations, characteristic polynomial agreement, and
  `\mathrm{GL}_2(R)`-conjugation invariance.
* `GaloisDeformation.Pseudorep.traceLinearMap`,
  `GaloisDeformation.Pseudorep.isCayleyHamiltonTraceForm_traceLinearMap`,
  `GaloisDeformation.monoidHomOfMultiplicativeLaw`: linear extension of `P.trace` to
  `MonoidAlgebra R G` and multiplicative polynomial-law determinant bridges.
* `GaloisDeformation.Pseudorep.two_mul_det`, `GaloisDeformation.Pseudorep.ext_of_two_mul_injective`,
  `GaloisDeformation.Pseudorep.detUnits`, `GaloisDeformation.Pseudorep.det_mul_trace_inv`,
  `GaloisDeformation.Pseudorep.trace_inv`: `2 D(g) = T(g)^2 - T(g^2)`, uniqueness without
  `2`-torsion, unit determinants, and group-inversion trace formulas.
* `GaloisDeformation.modTwoDualPseudorepTriv`, `GaloisDeformation.modTwoDualPseudorepEps`,
  `GaloisDeformation.modTwoDualPseudorepTriv_trace_eq_modTwoDualPseudorepEps_trace`,
  `GaloisDeformation.modTwoDualPseudorepTriv_ne_modTwoDualPseudorepEps`: distinct characteristic-`2`
  pseudorepresentations of `Multiplicative (ZMod 2)` over `(ZMod 2)[ε]` with trace `0`.
-/

@[expose] public section

open CategoryTheory Matrix Polynomial TauCeti.Deformation
open scoped DualNumber

namespace GaloisDeformation

/-! ### 1. Two-dimensional Cayley–Hamilton trace forms -/

section CayleyHamiltonTraceForm

/-- A two-dimensional Cayley–Hamilton trace form on a unital associative `R`-algebra `E` over a
commutative ring `R` is an `R`-linear map `T : E →ₗ[R] R` sending `1` to `2`, symmetric on binary
products, and satisfying the two-dimensional trilinear Cayley–Hamilton trace identity. -/
structure IsCayleyHamiltonTraceForm (R : Type*) [CommRing R] {E : Type*} [Ring E] [Algebra R E]
    (T : E →ₗ[R] R) : Prop where
  /-- Normalization on the multiplicative identity: `T 1 = 2`. -/
  map_one : T 1 = 2
  /-- Central symmetry on binary products: `T (x * y) = T (y * x)`. -/
  map_mul_comm (x y : E) : T (x * y) = T (y * x)
  /-- Two-dimensional trilinear Cayley–Hamilton trace identity on triples `x, y, z ∈ E`. -/
  map_trilinear (x y z : E) :
    T (x * y * z) + T (x * z * y) =
      T x * T (y * z) + T y * T (x * z) + T z * T (x * y) - T x * T y * T z

section BasicAPI

variable {R : Type*} [CommRing R] {E : Type*} [Ring E] [Algebra R E]

/-- Unfolding characterization of `GaloisDeformation.IsCayleyHamiltonTraceForm`. -/
@[simp, grind =]
theorem isCayleyHamiltonTraceForm_iff {T : E →ₗ[R] R} :
    IsCayleyHamiltonTraceForm R T ↔
      T 1 = 2 ∧ (∀ x y : E, T (x * y) = T (y * x)) ∧
        ∀ x y z : E, T (x * y * z) + T (x * z * y) =
          T x * T (y * z) + T y * T (x * z) + T z * T (x * y) - T x * T y * T z :=
  ⟨fun ⟨h1, hcomm, htri⟩ ↦ ⟨h1, hcomm, htri⟩, fun ⟨h1, hcomm, htri⟩ ↦ ⟨h1, hcomm, htri⟩⟩

/-- Evaluating a two-dimensional Cayley–Hamilton trace form on `algebraMap R E r` gives `2 * r`. -/
theorem IsCayleyHamiltonTraceForm.map_algebraMap {T : E →ₗ[R] R}
    (hT : IsCayleyHamiltonTraceForm R T) (r : R) : T (algebraMap R E r) = 2 * r := by
  rw [Algebra.algebraMap_eq_smul_one, map_smul, hT.map_one, smul_eq_mul, mul_comm]

/-- Pulling back a two-dimensional Cayley–Hamilton trace form along a unital `R`-algebra
homomorphism `φ : E' →ₐ[R] E` produces a two-dimensional Cayley–Hamilton trace form on `E'`. -/
theorem IsCayleyHamiltonTraceForm.comp_algHom {E' : Type*} [Ring E'] [Algebra R E']
    {T : E →ₗ[R] R} (hT : IsCayleyHamiltonTraceForm R T) (φ : E' →ₐ[R] E) :
    IsCayleyHamiltonTraceForm R (T.comp φ.toLinearMap) where
  map_one := by simp [hT.map_one]
  map_mul_comm x y := by
    simp only [LinearMap.coe_comp, AlgHom.coe_toLinearMap, Function.comp_apply, map_mul]
    exact hT.map_mul_comm (φ x) (φ y)
  map_trilinear x y z := by
    simp only [LinearMap.coe_comp, AlgHom.coe_toLinearMap, Function.comp_apply, map_mul]
    exact hT.map_trilinear (φ x) (φ y) (φ z)

/-- Invariance of `IsCayleyHamiltonTraceForm` under `R`-algebra equivalences. -/
@[grind =]
theorem isCayleyHamiltonTraceForm_comp_algEquiv_iff {E' : Type*} [Ring E'] [Algebra R E']
    (e : E' ≃ₐ[R] E) (T : E →ₗ[R] R) :
    IsCayleyHamiltonTraceForm R (T.comp e.toLinearMap) ↔ IsCayleyHamiltonTraceForm R T := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.comp_algHom e.toAlgHom⟩
  have heq : (T.comp e.toLinearMap).comp e.symm.toLinearMap = T := by ext x; simp
  exact heq ▸ h.comp_algHom e.symm.toAlgHom

/-- Over any commutative ring `R` with `(2 : R) ≠ 0`, the zero `R`-linear functional on `E` is not a
two-dimensional Cayley–Hamilton trace form. -/
theorem not_isCayleyHamiltonTraceForm_zero (h2 : (2 : R) ≠ 0) :
    ¬ IsCayleyHamiltonTraceForm R (0 : E →ₗ[R] R) :=
  fun h ↦ h2 h.map_one.symm

end BasicAPI

/-- The matrix trace `Matrix.traceLinearMap (Fin 2) R R` is a two-dimensional Cayley–Hamilton trace
form on `Matrix (Fin 2) (Fin 2) R` over every commutative ring `R`. -/
theorem isCayleyHamiltonTraceForm_traceLinearMap_fin_two (R : Type*) [CommRing R] :
    IsCayleyHamiltonTraceForm R (Matrix.traceLinearMap (Fin 2) R R) where
  map_one := by simp [Nat.cast_ofNat]
  map_mul_comm x y := Matrix.trace_mul_comm x y
  map_trilinear x y z := by
    simp only [Matrix.traceLinearMap_apply, Matrix.trace_fin_two, Matrix.mul_apply,
      Fin.sum_univ_two]
    ring

/-- Non-vacuity witness on the nontrivial algebra `Matrix (Fin 2) (Fin 2) ℤ`: there exists a
`ℤ`-linear map satisfying `IsCayleyHamiltonTraceForm`. -/
theorem exists_isCayleyHamiltonTraceForm_int :
    ∃ T : Matrix (Fin 2) (Fin 2) ℤ →ₗ[ℤ] ℤ, IsCayleyHamiltonTraceForm ℤ T :=
  ⟨Matrix.traceLinearMap (Fin 2) ℤ ℤ, isCayleyHamiltonTraceForm_traceLinearMap_fin_two ℤ⟩

/-- Non-tautology witness on the nontrivial algebra `Matrix (Fin 2) (Fin 2) ℤ`: there exists a
`ℤ`-linear map failing `IsCayleyHamiltonTraceForm`. -/
theorem exists_not_isCayleyHamiltonTraceForm_int :
    ∃ T : Matrix (Fin 2) (Fin 2) ℤ →ₗ[ℤ] ℤ, ¬ IsCayleyHamiltonTraceForm ℤ T :=
  ⟨0, not_isCayleyHamiltonTraceForm_zero (by norm_num)⟩

end CayleyHamiltonTraceForm

/-! ### 2. Two-dimensional pseudorepresentations, characteristic polynomials, and functoriality -/

/-- A two-dimensional pseudorepresentation `P = (T, D)` of a monoid `G` over a commutative ring `R`
consists of a trace function `trace : G → R` and a multiplicative determinant homomorphism
`det : G →* R` satisfying `trace 1 = 2`, central symmetry, the quadratic Cayley–Hamilton trace
identity, and the two-dimensional trilinear trace identity. -/
@[ext]
structure Pseudorep (G R : Type*) [Monoid G] [CommRing R] where
  /-- The trace map `T : G → R` of the pseudorepresentation. -/
  trace : G → R
  /-- The multiplicative determinant homomorphism `D : G →* R` of the pseudorepresentation. -/
  det : G →* R
  /-- Normalization of the trace at the identity element: `T(1) = 2`. -/
  trace_one : trace 1 = 2
  /-- Central symmetry of the trace on binary products: `T(gh) = T(hg)`. -/
  trace_mul_comm (g h : G) : trace (g * h) = trace (h * g)
  /-- Quadratic Cayley–Hamilton trace identity: `T(g^2 h) - T(g) T(gh) + D(g) T(h) = 0`. -/
  cayley_hamilton_trace (g h : G) :
    trace (g ^ 2 * h) - trace g * trace (g * h) + det g * trace h = 0
  /-- Two-dimensional trilinear trace identity on triples `g, h, l ∈ G`. -/
  trace_trilinear (g h l : G) :
    trace (g * h * l) + trace (g * l * h) =
      trace g * trace (h * l) + trace h * trace (g * l) + trace l * trace (g * h) -
        trace g * trace h * trace l

attribute [simp, grind =] Pseudorep.trace_one

namespace Pseudorep

section Monoid

variable {G H K R S T : Type*} [Monoid G] [Monoid H] [Monoid K]
  [CommRing R] [CommRing S] [CommRing T]

/-- Rewritten form of `Pseudorep.cayley_hamilton_trace` expressing `P.trace (g ^ 2 * h)`. -/
theorem cayley_hamilton_trace_eq (P : Pseudorep G R) (g h : G) :
    P.trace (g ^ 2 * h) = P.trace g * P.trace (g * h) - P.det g * P.trace h := by
  linear_combination P.cayley_hamilton_trace g h

/-- The characteristic polynomial `X^2 - T(g) X + D(g) ∈ R[X]` attached to `g ∈ G` by `P`. -/
noncomputable def charpoly (P : Pseudorep G R) (g : G) : Polynomial R :=
  X ^ 2 - C (P.trace g) * X + C (P.det g)

/-- Definitional unfolding of `Pseudorep.charpoly`. -/
theorem charpoly_def (P : Pseudorep G R) (g : G) :
    P.charpoly g = X ^ 2 - C (P.trace g) * X + C (P.det g) := rfl

/-- The constant coefficient of `P.charpoly g` is `P.det g`. -/
@[simp, grind =]
theorem coeff_charpoly_zero (P : Pseudorep G R) (g : G) :
    (P.charpoly g).coeff 0 = P.det g := by simp [charpoly_def]

/-- The linear coefficient of `P.charpoly g` is `-P.trace g`. -/
@[simp, grind =]
theorem coeff_charpoly_one (P : Pseudorep G R) (g : G) :
    (P.charpoly g).coeff 1 = -P.trace g := by simp [charpoly_def, sq]

/-- The quadratic coefficient of `P.charpoly g` is `1`. -/
@[simp, grind =]
theorem coeff_charpoly_two (P : Pseudorep G R) (g : G) :
    (P.charpoly g).coeff 2 = 1 := by simp [charpoly_def, sq]

/-- The characteristic polynomial of any element under a two-dimensional pseudorepresentation is
monic. -/
theorem monic_charpoly (P : Pseudorep G R) (g : G) : (P.charpoly g).Monic := by
  have heq : P.charpoly g = X ^ 2 + (C (P.det g) - C (P.trace g) * X) := by
    rw [charpoly_def]; ring
  rw [heq]
  refine monic_X_pow_add (lt_of_le_of_lt (degree_sub_le _ _) ?_)
  exact max_lt (degree_C_le.trans_lt (by norm_num))
    ((degree_C_mul_X_le (P.trace g)).trans_lt (by norm_num))

/-- Evaluating `P.charpoly g` at `x : R` yields `x ^ 2 - P.trace g * x + P.det g`. -/
@[simp, grind =]
theorem eval_charpoly (P : Pseudorep G R) (g : G) (x : R) :
    (P.charpoly g).eval x = x ^ 2 - P.trace g * x + P.det g := by simp [charpoly_def]

/-- Scalar change (pushforward) of a two-dimensional pseudorepresentation along a commutative ring
homomorphism `φ : R →+* S`. -/
def map (φ : R →+* S) (P : Pseudorep G R) : Pseudorep G S where
  trace g := φ (P.trace g)
  det := φ.toMonoidHom.comp P.det
  trace_one := by rw [P.trace_one, map_ofNat]
  trace_mul_comm g h := by rw [P.trace_mul_comm]
  cayley_hamilton_trace g h := by
    simpa only [map_add, map_sub, map_mul, MonoidHom.coe_comp, RingHom.toMonoidHom_eq_coe,
      MonoidHom.coe_ofClass, Function.comp_apply, map_zero] using
      congrArg φ (P.cayley_hamilton_trace g h)
  trace_trilinear g h l := by
    simpa only [map_add, map_sub, map_mul] using congrArg φ (P.trace_trilinear g h l)

/-- The trace of `P.map φ` at `g` is `φ (P.trace g)`. -/
@[simp, grind =]
theorem map_trace (φ : R →+* S) (P : Pseudorep G R) (g : G) :
    (P.map φ).trace g = φ (P.trace g) := rfl

/-- The determinant homomorphism of `P.map φ` is `φ.toMonoidHom.comp P.det`. -/
@[simp, grind =]
theorem map_det (φ : R →+* S) (P : Pseudorep G R) :
    (P.map φ).det = φ.toMonoidHom.comp P.det := rfl

/-- Evaluating `(P.map φ).det` at `g` gives `φ (P.det g)`. -/
@[grind =]
theorem map_det_apply (φ : R →+* S) (P : Pseudorep G R) (g : G) :
    (P.map φ).det g = φ (P.det g) := rfl

/-- Scalar change along the identity ring homomorphism fixes every pseudorepresentation. -/
@[simp, grind =]
theorem map_id (P : Pseudorep G R) : P.map (RingHom.id R) = P := by ext g <;> rfl

/-- Scalar change respects composition of commutative ring homomorphisms. -/
@[simp, grind =]
theorem map_comp (ψ : S →+* T) (φ : R →+* S) (P : Pseudorep G R) :
    (P.map φ).map ψ = P.map (ψ.comp φ) := by ext g <;> rfl

/-- Scalar change along an injective ring homomorphism is injective on pseudorepresentations. -/
theorem map_injective {φ : R →+* S} (hφ : Function.Injective φ) :
    Function.Injective (Pseudorep.map (G := G) φ) := fun _ _ hPQ ↦
  Pseudorep.ext (funext fun g ↦ hφ (congrArg (fun M ↦ M.trace g) hPQ))
    (MonoidHom.ext fun g ↦ hφ (congrArg (fun M ↦ M.det g) hPQ))

/-- Scalar change along `φ : R →+* S` maps characteristic polynomials by `Polynomial.map φ`. -/
@[simp, grind =]
theorem charpoly_map (φ : R →+* S) (P : Pseudorep G R) (g : G) :
    (P.map φ).charpoly g = (P.charpoly g).map φ := by simp [charpoly_def]

/-- Pullback of a two-dimensional pseudorepresentation along a monoid homomorphism `ι : H →* G`. -/
def comap (ι : H →* G) (P : Pseudorep G R) : Pseudorep H R where
  trace h := P.trace (ι h)
  det := P.det.comp ι
  trace_one := by rw [map_one, P.trace_one]
  trace_mul_comm h₁ h₂ := by rw [map_mul, map_mul, P.trace_mul_comm]
  cayley_hamilton_trace h₁ h₂ := by
    simpa only [map_pow, map_mul, MonoidHom.coe_comp, Function.comp_apply] using
      P.cayley_hamilton_trace (ι h₁) (ι h₂)
  trace_trilinear h₁ h₂ h₃ := by
    simpa only [map_mul] using P.trace_trilinear (ι h₁) (ι h₂) (ι h₃)

/-- The trace of `P.comap ι` at `h` is `P.trace (ι h)`. -/
@[simp, grind =]
theorem comap_trace (ι : H →* G) (P : Pseudorep G R) (h : H) :
    (P.comap ι).trace h = P.trace (ι h) := rfl

/-- The determinant homomorphism of `P.comap ι` is `P.det.comp ι`. -/
@[simp, grind =]
theorem comap_det (ι : H →* G) (P : Pseudorep G R) : (P.comap ι).det = P.det.comp ι := rfl

/-- Evaluating `(P.comap ι).det` at `h` gives `P.det (ι h)`. -/
@[grind =]
theorem comap_det_apply (ι : H →* G) (P : Pseudorep G R) (h : H) :
    (P.comap ι).det h = P.det (ι h) := rfl

/-- Pullback along the identity monoid homomorphism fixes every pseudorepresentation. -/
@[simp, grind =]
theorem comap_id (P : Pseudorep G R) : P.comap (MonoidHom.id G) = P := by ext g <;> rfl

/-- Pullback respects composition of monoid homomorphisms. -/
@[simp, grind =]
theorem comap_comp (ι : H →* G) (κ : K →* H) (P : Pseudorep G R) :
    (P.comap ι).comap κ = P.comap (ι.comp κ) := by ext x <;> rfl

/-- Scalar change along `φ : R →+* S` commutes with monoid pullback along `ι : H →* G`. -/
theorem map_comap (φ : R →+* S) (ι : H →* G) (P : Pseudorep G R) :
    (P.comap ι).map φ = (P.map φ).comap ι := by ext h <;> rfl

/-- The characteristic polynomial of `P.comap ι` at `h` equals `P.charpoly (ι h)`. -/
@[simp, grind =]
theorem charpoly_comap (ι : H →* G) (P : Pseudorep G R) (h : H) :
    (P.comap ι).charpoly h = P.charpoly (ι h) := rfl

end Monoid

end Pseudorep

/-! ### 3. Pseudodeformations and the Artinian pseudodeformation functor -/

section Pseudodeformation

variable {Λ : Type*} [CommRing Λ] {k : Type*} [Field k] [Algebra Λ k] {G : Type*} [Monoid G]

/-- A pseudodeformation of a residual pseudorepresentation `P₀ : Pseudorep G k` to an Artinian local
augmented `Λ`-algebra `A : ArtinLocalAlg Λ k` is a pseudorepresentation `P : Pseudorep G A` reducing
to `P₀` along `A.augmentation : A →ₐ[Λ] k`. -/
@[ext]
structure Pseudodeformation (P₀ : Pseudorep G k) (A : ArtinLocalAlg Λ k) where
  /-- The underlying pseudorepresentation over the Artinian coefficient ring `A`. -/
  toPseudorep : Pseudorep G A.obj.left
  /-- Compatibility with the augmentation `A → k` onto the residue field. -/
  map_augmentation : toPseudorep.map (A.augmentation : A.obj.left →+* k) = P₀

attribute [simp, grind =] Pseudodeformation.map_augmentation

namespace Pseudodeformation

/-- Augmenting the trace of a pseudodeformation `D : Pseudodeformation P₀ A` recovers `P₀.trace`. -/
@[simp, grind =]
theorem augmentation_trace {P₀ : Pseudorep G k} {A : ArtinLocalAlg Λ k}
    (D : Pseudodeformation P₀ A) (g : G) :
    A.augmentation (D.toPseudorep.trace g) = P₀.trace g :=
  congrArg (fun P ↦ P.trace g) D.map_augmentation

/-- Augmenting the determinant of a pseudodeformation `D : Pseudodeformation P₀ A` recovers
`P₀.det`. -/
@[simp, grind =]
theorem augmentation_det {P₀ : Pseudorep G k} {A : ArtinLocalAlg Λ k}
    (D : Pseudodeformation P₀ A) (g : G) :
    A.augmentation (D.toPseudorep.det g) = P₀.det g :=
  congrArg (fun P ↦ P.det g) D.map_augmentation

/-- The canonical residual pseudodeformation of `P₀` over `ArtinLocalAlg.residue Λ k`. -/
def residue (P₀ : Pseudorep G k) : Pseudodeformation P₀ (ArtinLocalAlg.residue Λ k) where
  toPseudorep := P₀
  map_augmentation := by
    rw [ArtinLocalAlg.augmentation_residue]
    exact P₀.map_id

/-- The underlying pseudorepresentation of `Pseudodeformation.residue P₀` is `P₀`. -/
@[simp, grind =]
theorem residue_toPseudorep (P₀ : Pseudorep G k) : (residue (Λ := Λ) P₀).toPseudorep = P₀ := rfl

/-- Over the terminal residue object `ArtinLocalAlg.residue Λ k`, `Pseudodeformation P₀` has a
unique element `Pseudodeformation.residue P₀`. -/
instance instUniqueResidue (P₀ : Pseudorep G k) :
    Unique (Pseudodeformation P₀ (ArtinLocalAlg.residue Λ k)) where
  default := residue P₀
  uniq D := Pseudodeformation.ext <| by
    have h := D.map_augmentation
    rw [ArtinLocalAlg.augmentation_residue] at h
    exact D.toPseudorep.map_id.symm.trans h

/-- Covariant pushforward of a pseudodeformation along a morphism `f : A ⟶ B` in
`ArtinLocalAlg Λ k`. -/
def map {P₀ : Pseudorep G k} {A B : ArtinLocalAlg Λ k} (f : A ⟶ B)
    (D : Pseudodeformation P₀ A) : Pseudodeformation P₀ B where
  toPseudorep := D.toPseudorep.map f.hom.left.hom.toRingHom
  map_augmentation := by
    have hcomp :
        (B.augmentation : B.obj.left →+* k).comp f.hom.left.hom.toRingHom =
          (A.augmentation : A.obj.left →+* k) :=
      congrArg AlgHom.toRingHom (ArtinLocalAlg.augmentation_comp f)
    rw [Pseudorep.map_comp, hcomp, D.map_augmentation]

/-- The underlying pseudorepresentation of `D.map f` is the scalar change of `D.toPseudorep`
along `f`. -/
@[simp, grind =]
theorem map_toPseudorep {P₀ : Pseudorep G k} {A B : ArtinLocalAlg Λ k} (f : A ⟶ B)
    (D : Pseudodeformation P₀ A) :
    (D.map f).toPseudorep = D.toPseudorep.map f.hom.left.hom.toRingHom := rfl

/-- Pushing a pseudodeformation forward along the identity morphism fixes it. -/
@[simp, grind =]
theorem map_id {P₀ : Pseudorep G k} {A : ArtinLocalAlg Λ k} (D : Pseudodeformation P₀ A) :
    D.map (𝟙 A) = D := by ext g <;> rfl

/-- Pushing a pseudodeformation forward respects composition of morphisms in
`ArtinLocalAlg Λ k`. -/
@[simp, grind =]
theorem map_comp {P₀ : Pseudorep G k} {A B C : ArtinLocalAlg Λ k}
    (f : A ⟶ B) (g : B ⟶ C) (D : Pseudodeformation P₀ A) :
    (D.map f).map g = D.map (f ≫ g) := by ext x <;> rfl

end Pseudodeformation

/-- The covariant pseudodeformation functor `Def^ps_{P₀} : ArtinLocalAlg Λ k ⥤ Type*` sending an
Artinian local augmented `Λ`-algebra `A` to `Pseudodeformation P₀ A`. -/
def pseudodeformationFunctor (P₀ : Pseudorep G k) : ArtinLocalAlg Λ k ⥤ Type _ where
  obj A := Pseudodeformation P₀ A
  map f := TypeCat.ofHom (Pseudodeformation.map f)
  map_id _ := by ext D g <;> rfl
  map_comp _ _ := by ext D g <;> rfl

/-- On objects, `pseudodeformationFunctor P₀` evaluates at `A` to `Pseudodeformation P₀ A`. -/
@[simp, grind =]
theorem pseudodeformationFunctor_obj (P₀ : Pseudorep G k) (A : ArtinLocalAlg Λ k) :
    (pseudodeformationFunctor (Λ := Λ) P₀).obj A = Pseudodeformation P₀ A := rfl

/-- On morphisms, `pseudodeformationFunctor P₀` sends `f` to
`TypeCat.ofHom (Pseudodeformation.map f)`. -/
@[simp, grind =]
theorem pseudodeformationFunctor_map (P₀ : Pseudorep G k) {A B : ArtinLocalAlg Λ k} (f : A ⟶ B) :
    (pseudodeformationFunctor (Λ := Λ) P₀).map f = TypeCat.ofHom (Pseudodeformation.map f) := rfl

/-- Evaluating `(pseudodeformationFunctor P₀).map f` on `D` equals `D.map f`. -/
@[grind =]
theorem pseudodeformationFunctor_map_apply (P₀ : Pseudorep G k) {A B : ArtinLocalAlg Λ k}
    (f : A ⟶ B) (D : Pseudodeformation P₀ A) :
    (pseudodeformationFunctor (Λ := Λ) P₀).map f D = D.map f := rfl

end Pseudodeformation

/-! ### 4. Matrix and reducible character realizations -/

namespace Pseudorep

section Realizations

variable {G H R S : Type*} [Monoid G] [Monoid H] [CommRing R] [CommRing S]

private theorem matrix_fin_two_cayley_hamilton_trace (A B : Matrix (Fin 2) (Fin 2) R) :
    (A ^ 2 * B).trace - A.trace * (A * B).trace + A.det * B.trace = 0 := by
  simp only [sq, Matrix.trace_fin_two, Matrix.det_fin_two, Matrix.mul_apply, Fin.sum_univ_two]
  ring

/-- The two-dimensional pseudorepresentation `(tr ∘ ρ, det ∘ ρ)` attached to any multiplicative
monoid homomorphism `ρ : G →* Matrix (Fin 2) (Fin 2) R`. -/
def ofMatrixHom (ρ : G →* Matrix (Fin 2) (Fin 2) R) : Pseudorep G R where
  trace g := (ρ g).trace
  det := Matrix.detMonoidHom.comp ρ
  trace_one := by simp [map_one, Nat.cast_ofNat]
  trace_mul_comm g h := by rw [map_mul, map_mul, Matrix.trace_mul_comm]
  cayley_hamilton_trace g h := by
    simpa only [map_pow, map_mul, MonoidHom.coe_comp, coe_detMonoidHom, Function.comp_apply]
      using matrix_fin_two_cayley_hamilton_trace (ρ g) (ρ h)
  trace_trilinear g h l := by
    simpa only [map_mul, Matrix.traceLinearMap_apply] using
      (isCayleyHamiltonTraceForm_traceLinearMap_fin_two R).map_trilinear (ρ g) (ρ h) (ρ l)

/-- The trace of `Pseudorep.ofMatrixHom ρ` at `g` is `(ρ g).trace`. -/
@[simp, grind =]
theorem ofMatrixHom_trace (ρ : G →* Matrix (Fin 2) (Fin 2) R) (g : G) :
    (ofMatrixHom ρ).trace g = (ρ g).trace := rfl

/-- The determinant homomorphism of `Pseudorep.ofMatrixHom ρ` is `Matrix.detMonoidHom.comp ρ`. -/
@[simp, grind =]
theorem ofMatrixHom_det (ρ : G →* Matrix (Fin 2) (Fin 2) R) :
    (ofMatrixHom ρ).det = Matrix.detMonoidHom.comp ρ := rfl

/-- Evaluating `(ofMatrixHom ρ).det` at `g` gives `(ρ g).det`. -/
@[grind =]
theorem ofMatrixHom_det_apply (ρ : G →* Matrix (Fin 2) (Fin 2) R) (g : G) :
    (ofMatrixHom ρ).det g = (ρ g).det := rfl

/-- The characteristic polynomial of `Pseudorep.ofMatrixHom ρ` at `g ∈ G` agrees with the `2 × 2`
matrix characteristic polynomial `(ρ g).charpoly` over every commutative ring `R`. -/
@[simp, grind =]
theorem charpoly_ofMatrixHom (ρ : G →* Matrix (Fin 2) (Fin 2) R) (g : G) :
    (ofMatrixHom ρ).charpoly g = (ρ g).charpoly := by
  rcases subsingleton_or_nontrivial R with hR | hR
  · exact Subsingleton.elim _ _
  · exact (Matrix.charpoly_fin_two (ρ g)).symm

/-- Scalar change along `φ : R →+* S` commutes with `Pseudorep.ofMatrixHom`. -/
@[simp, grind =]
theorem map_ofMatrixHom (φ : R →+* S) (ρ : G →* Matrix (Fin 2) (Fin 2) R) :
    (ofMatrixHom ρ).map φ = ofMatrixHom (φ.mapMatrix.toMonoidHom.comp ρ) := by
  ext g
  · simp [AddMonoidHom.map_trace]
  · simp [RingHom.map_det]

/-- Monoid pullback along `ι : H →* G` commutes with `Pseudorep.ofMatrixHom`. -/
@[simp, grind =]
theorem comap_ofMatrixHom (ι : H →* G) (ρ : G →* Matrix (Fin 2) (Fin 2) R) :
    (ofMatrixHom ρ).comap ι = ofMatrixHom (ρ.comp ι) := by ext h <;> rfl

/-- `\mathrm{GL}_2(R)`-conjugation invariance of `Pseudorep.ofMatrixHom`: if `ρ₁` and `ρ₂` are
pointwise conjugate by `u ∈ \mathrm{GL}_2(R)`, their associated pseudorepresentations coincide. -/
theorem ofMatrixHom_conj_gl2 {ρ₁ ρ₂ : G →* Matrix (Fin 2) (Fin 2) R}
    (u : Matrix.GeneralLinearGroup (Fin 2) R)
    (h : ∀ g, ρ₁ g = (u : Matrix (Fin 2) (Fin 2) R) * ρ₂ g * (↑(u⁻¹) : Matrix (Fin 2) (Fin 2) R)) :
    ofMatrixHom ρ₁ = ofMatrixHom ρ₂ := by
  ext g
  · rw [ofMatrixHom_trace, ofMatrixHom_trace, h g,
      Matrix.trace_mul_comm ((u : Matrix (Fin 2) (Fin 2) R) * ρ₂ g)
        (↑(u⁻¹) : Matrix (Fin 2) (Fin 2) R),
      ← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul]
  · change (ρ₁ g).det = (ρ₂ g).det
    rw [h g, Matrix.det_mul, Matrix.det_mul, mul_right_comm, ← Matrix.det_mul, Units.mul_inv,
      Matrix.det_one, one_mul]

/-- The two-dimensional pseudorepresentation attached to a representation
`ρ : G →* Matrix.GeneralLinearGroup (Fin 2) R`. -/
def ofGL2 (ρ : G →* Matrix.GeneralLinearGroup (Fin 2) R) : Pseudorep G R :=
  ofMatrixHom ((Units.coeHom (Matrix (Fin 2) (Fin 2) R)).comp ρ)

/-- Definitional unfolding of `Pseudorep.ofGL2` in terms of `Pseudorep.ofMatrixHom`. -/
theorem ofGL2_def (ρ : G →* Matrix.GeneralLinearGroup (Fin 2) R) :
    ofGL2 ρ = ofMatrixHom ((Units.coeHom (Matrix (Fin 2) (Fin 2) R)).comp ρ) := rfl

/-- The trace of `Pseudorep.ofGL2 ρ` at `g` is the matrix trace of `ρ g`. -/
@[simp, grind =]
theorem ofGL2_trace (ρ : G →* Matrix.GeneralLinearGroup (Fin 2) R) (g : G) :
    (ofGL2 ρ).trace g = (ρ g : Matrix (Fin 2) (Fin 2) R).trace := rfl

/-- The determinant homomorphism of `Pseudorep.ofGL2 ρ` composes `Matrix.detMonoidHom` with `ρ`. -/
@[simp, grind =]
theorem ofGL2_det (ρ : G →* Matrix.GeneralLinearGroup (Fin 2) R) :
    (ofGL2 ρ).det = Matrix.detMonoidHom.comp ((Units.coeHom (Matrix (Fin 2) (Fin 2) R)).comp ρ) :=
  rfl

/-- Evaluating `(ofGL2 ρ).det` at `g` gives the matrix determinant of `ρ g`. -/
@[grind =]
theorem ofGL2_det_apply (ρ : G →* Matrix.GeneralLinearGroup (Fin 2) R) (g : G) :
    (ofGL2 ρ).det g = (ρ g : Matrix (Fin 2) (Fin 2) R).det := rfl

/-- The characteristic polynomial of `Pseudorep.ofGL2 ρ` at `g` agrees with `(ρ g).charpoly`. -/
@[simp, grind =]
theorem charpoly_ofGL2 (ρ : G →* Matrix.GeneralLinearGroup (Fin 2) R) (g : G) :
    (ofGL2 ρ).charpoly g = (ρ g : Matrix (Fin 2) (Fin 2) R).charpoly :=
  charpoly_ofMatrixHom _ g

/-- Scalar change along `φ : R →+* S` commutes with `Pseudorep.ofGL2`. -/
@[simp, grind =]
theorem map_ofGL2 (φ : R →+* S) (ρ : G →* Matrix.GeneralLinearGroup (Fin 2) R) :
    (ofGL2 ρ).map φ = ofGL2 ((Matrix.GeneralLinearGroup.map φ).comp ρ) := by
  rw [ofGL2_def, ofGL2_def, map_ofMatrixHom]
  rfl

/-- Monoid pullback along `ι : H →* G` commutes with `Pseudorep.ofGL2`. -/
@[simp, grind =]
theorem comap_ofGL2 (ι : H →* G) (ρ : G →* Matrix.GeneralLinearGroup (Fin 2) R) :
    (ofGL2 ρ).comap ι = ofGL2 (ρ.comp ι) := rfl

/-- `\mathrm{GL}_2(R)`-conjugation invariance of `Pseudorep.ofGL2` along `MulAut.conj u`. -/
@[simp, grind =]
theorem ofGL2_conj (ρ : G →* Matrix.GeneralLinearGroup (Fin 2) R)
    (u : Matrix.GeneralLinearGroup (Fin 2) R) :
    ofGL2 ((MulAut.conj u :
      Matrix.GeneralLinearGroup (Fin 2) R →* Matrix.GeneralLinearGroup (Fin 2) R).comp ρ) =
        ofGL2 ρ :=
  ofMatrixHom_conj_gl2 u fun _ ↦ rfl

/-- Pointwise `\mathrm{GL}_2(R)`-conjugation invariance of `Pseudorep.ofGL2`. -/
theorem ofGL2_eq_of_conj {ρ₁ ρ₂ : G →* Matrix.GeneralLinearGroup (Fin 2) R}
    (u : Matrix.GeneralLinearGroup (Fin 2) R) (h : ∀ g, ρ₁ g = u * ρ₂ g * u⁻¹) :
    ofGL2 ρ₁ = ofGL2 ρ₂ :=
  ofMatrixHom_conj_gl2 u fun g ↦ congrArg Units.val (h g)

/-- The reducible two-dimensional pseudorepresentation `(χ₁ + χ₂, χ₁ * χ₂)` attached to a pair of
multiplicative homomorphisms `χ₁ χ₂ : G →* R`. -/
def ofCharacters (χ₁ χ₂ : G →* R) : Pseudorep G R where
  trace g := χ₁ g + χ₂ g
  det := χ₁ * χ₂
  trace_one := by rw [map_one, map_one, one_add_one_eq_two]
  trace_mul_comm g h := by simp only [map_mul]; ring
  cayley_hamilton_trace g h := by simp only [sq, map_mul, MonoidHom.mul_apply]; ring
  trace_trilinear g h l := by simp only [map_mul]; ring

/-- The trace of `Pseudorep.ofCharacters χ₁ χ₂` at `g` is `χ₁ g + χ₂ g`. -/
@[simp, grind =]
theorem ofCharacters_trace (χ₁ χ₂ : G →* R) (g : G) :
    (ofCharacters χ₁ χ₂).trace g = χ₁ g + χ₂ g := rfl

/-- The determinant homomorphism of `Pseudorep.ofCharacters χ₁ χ₂` is `χ₁ * χ₂`. -/
@[simp, grind =]
theorem ofCharacters_det (χ₁ χ₂ : G →* R) : (ofCharacters χ₁ χ₂).det = χ₁ * χ₂ := rfl

/-- Evaluating `(ofCharacters χ₁ χ₂).det` at `g` gives `χ₁ g * χ₂ g`. -/
@[grind =]
theorem ofCharacters_det_apply (χ₁ χ₂ : G →* R) (g : G) :
    (ofCharacters χ₁ χ₂).det g = χ₁ g * χ₂ g := rfl

/-- The characteristic polynomial of `Pseudorep.ofCharacters χ₁ χ₂` factors into linear factors
`(X - C (χ₁ g)) * (X - C (χ₂ g))`. -/
theorem charpoly_ofCharacters (χ₁ χ₂ : G →* R) (g : G) :
    (ofCharacters χ₁ χ₂).charpoly g = (X - C (χ₁ g)) * (X - C (χ₂ g)) := by
  rw [charpoly_def, ofCharacters_trace, ofCharacters_det_apply, map_add, map_mul]
  ring

/-- Scalar change along `φ : R →+* S` commutes with `Pseudorep.ofCharacters`. -/
@[simp, grind =]
theorem map_ofCharacters (φ : R →+* S) (χ₁ χ₂ : G →* R) :
    (ofCharacters χ₁ χ₂).map φ =
      ofCharacters (φ.toMonoidHom.comp χ₁) (φ.toMonoidHom.comp χ₂) := by
  ext g
  · exact map_add φ (χ₁ g) (χ₂ g)
  · exact map_mul φ (χ₁ g) (χ₂ g)

/-- Monoid pullback along `ι : H →* G` commutes with `Pseudorep.ofCharacters`. -/
@[simp, grind =]
theorem comap_ofCharacters (ι : H →* G) (χ₁ χ₂ : G →* R) :
    (ofCharacters χ₁ χ₂).comap ι = ofCharacters (χ₁.comp ι) (χ₂.comp ι) := by ext h <;> rfl

end Realizations

/-! ### 5. Linear extension to `MonoidAlgebra R G` and multiplicative polynomial laws -/

section LinearExtension

variable {G R : Type*} [Monoid G] [CommRing R]

/-- The `R`-linear extension `MonoidAlgebra R G →ₗ[R] R` of `P.trace : G → R`, sending each basis
monomial `MonoidAlgebra.single g r` to `r * P.trace g`. -/
noncomputable def traceLinearMap (P : Pseudorep G R) : MonoidAlgebra R G →ₗ[R] R :=
  (Finsupp.linearCombination R P.trace).comp (MonoidAlgebra.coeffLinearEquiv R).toLinearMap

/-- Definitional unfolding of `Pseudorep.traceLinearMap`. -/
theorem traceLinearMap_def (P : Pseudorep G R) :
    P.traceLinearMap =
      (Finsupp.linearCombination R P.trace).comp (MonoidAlgebra.coeffLinearEquiv R).toLinearMap :=
  rfl

/-- Evaluating `P.traceLinearMap` on a monomial `MonoidAlgebra.single g r` yields
`r * P.trace g`. -/
@[simp, grind =]
theorem traceLinearMap_single (P : Pseudorep G R) (g : G) (r : R) :
    P.traceLinearMap (MonoidAlgebra.single g r) = r * P.trace g := by simp [traceLinearMap_def]

/-- Evaluating `P.traceLinearMap` on `MonoidAlgebra.single g 1` recovers `P.trace g`. -/
@[grind =]
theorem traceLinearMap_single_one (P : Pseudorep G R) (g : G) :
    P.traceLinearMap (MonoidAlgebra.single g 1) = P.trace g := by
  rw [traceLinearMap_single, one_mul]

/-- `P.traceLinearMap` restricts along `MonoidAlgebra.of R G` to `P.trace`. -/
@[grind =]
theorem traceLinearMap_of (P : Pseudorep G R) (g : G) :
    P.traceLinearMap (MonoidAlgebra.of R G g) = P.trace g := by
  rw [MonoidAlgebra.of_apply, traceLinearMap_single_one]

/-- Evaluating `P.traceLinearMap` on the identity `1` of `MonoidAlgebra R G` gives `2`. -/
@[simp, grind =]
theorem traceLinearMap_one (P : Pseudorep G R) : P.traceLinearMap 1 = 2 := by
  rw [MonoidAlgebra.one_def, traceLinearMap_single_one, P.trace_one]

private noncomputable def trilinearDefect (L : MonoidAlgebra R G →ₗ[R] R)
    (u v w : MonoidAlgebra R G) : R :=
  L (u * v * w) + L (u * w * v) -
    (L u * L (v * w) + L v * L (u * w) + L w * L (u * v) - L u * L v * L w)

private theorem trilinearDefect_eq_zero_of_single (P : Pseudorep G R)
    (u v w : MonoidAlgebra R G) : trilinearDefect P.traceLinearMap u v w = 0 := by
  induction u using MonoidAlgebra.induction_linear with
  | zero => simp [trilinearDefect]
  | add u₁ u₂ hu₁ hu₂ =>
    have h : trilinearDefect P.traceLinearMap (u₁ + u₂) v w =
        trilinearDefect P.traceLinearMap u₁ v w + trilinearDefect P.traceLinearMap u₂ v w := by
      simp only [trilinearDefect, add_mul, map_add]; ring
    rw [h, hu₁, hu₂, add_zero]
  | single g a =>
    induction v using MonoidAlgebra.induction_linear with
    | zero => simp [trilinearDefect]
    | add v₁ v₂ hv₁ hv₂ =>
      have h : trilinearDefect P.traceLinearMap (MonoidAlgebra.single g a) (v₁ + v₂) w =
          trilinearDefect P.traceLinearMap (MonoidAlgebra.single g a) v₁ w +
            trilinearDefect P.traceLinearMap (MonoidAlgebra.single g a) v₂ w := by
        simp only [trilinearDefect, mul_add, add_mul, map_add]; ring
      rw [h, hv₁, hv₂, add_zero]
    | single h b =>
      induction w using MonoidAlgebra.induction_linear with
      | zero => simp [trilinearDefect]
      | add w₁ w₂ hw₁ hw₂ =>
        have h : trilinearDefect P.traceLinearMap
            (MonoidAlgebra.single g a) (MonoidAlgebra.single h b) (w₁ + w₂) =
            trilinearDefect P.traceLinearMap
              (MonoidAlgebra.single g a) (MonoidAlgebra.single h b) w₁ +
            trilinearDefect P.traceLinearMap
              (MonoidAlgebra.single g a) (MonoidAlgebra.single h b) w₂ := by
          simp only [trilinearDefect, mul_add, add_mul, map_add]; ring
        rw [h, hw₁, hw₂, add_zero]
      | single l c =>
        simp only [trilinearDefect, MonoidAlgebra.single_mul_single, traceLinearMap_single]
        linear_combination a * b * c * P.trace_trilinear g h l

/-- Extending `P.trace` by `R`-linearity to `MonoidAlgebra R G` yields a two-dimensional
Cayley–Hamilton trace form. -/
theorem isCayleyHamiltonTraceForm_traceLinearMap (P : Pseudorep G R) :
    IsCayleyHamiltonTraceForm R P.traceLinearMap where
  map_one := P.traceLinearMap_one
  map_mul_comm x y := by
    induction x using MonoidAlgebra.induction_linear with
    | zero => simp
    | add x₁ x₂ hx₁ hx₂ => rw [add_mul, mul_add, map_add, map_add, hx₁, hx₂]
    | single g a =>
      induction y using MonoidAlgebra.induction_linear with
      | zero => simp
      | add y₁ y₂ hy₁ hy₂ => rw [mul_add, add_mul, map_add, map_add, hy₁, hy₂]
      | single h b =>
        rw [MonoidAlgebra.single_mul_single, MonoidAlgebra.single_mul_single,
          traceLinearMap_single, traceLinearMap_single, mul_comm a b, P.trace_mul_comm g h]
  map_trilinear x y z := sub_eq_zero.mp (trilinearDefect_eq_zero_of_single P x y z)

/-- For any matrix representation `ρ : G →* Matrix (Fin 2) (Fin 2) R`, the linear trace form
`(ofMatrixHom ρ).traceLinearMap` factors through `MonoidAlgebra.lift`. -/
theorem traceLinearMap_ofMatrixHom (ρ : G →* Matrix (Fin 2) (Fin 2) R) :
    (ofMatrixHom ρ).traceLinearMap =
      (Matrix.traceLinearMap (Fin 2) R R).comp
        (MonoidAlgebra.lift R (Matrix (Fin 2) (Fin 2) R) G ρ).toLinearMap := by
  ext g
  simp

end LinearExtension

end Pseudorep

section PolynomialLawDeterminant

/-- Restricting the ground monoid homomorphism `hf.groundMonoidHom : MonoidAlgebra R G →* R` of any
multiplicative polynomial law `f : MonoidAlgebra R G →ₚₗ[R] R` along `MonoidAlgebra.of R G` defines
a multiplicative homomorphism `G →* R`. -/
noncomputable def monoidHomOfMultiplicativeLaw {R : Type*} [CommSemiring R] {G : Type*} [Monoid G]
    {f : MonoidAlgebra R G →ₚₗ[R] R} (hf : f.IsMultiplicative) : G →* R :=
  hf.groundMonoidHom.comp (MonoidAlgebra.of R G)

/-- Definitional unfolding of `monoidHomOfMultiplicativeLaw hf` as the composition of
`hf.groundMonoidHom` with `MonoidAlgebra.of R G`. -/
theorem monoidHomOfMultiplicativeLaw_def {R : Type*} [CommSemiring R] {G : Type*} [Monoid G]
    {f : MonoidAlgebra R G →ₚₗ[R] R} (hf : f.IsMultiplicative) :
    monoidHomOfMultiplicativeLaw hf = hf.groundMonoidHom.comp (MonoidAlgebra.of R G) := rfl

/-- Evaluating `monoidHomOfMultiplicativeLaw hf` at `g : G` equals
`f.ground (MonoidAlgebra.single g 1)`. -/
@[simp, grind =]
theorem monoidHomOfMultiplicativeLaw_apply {R : Type*} [CommSemiring R] {G : Type*} [Monoid G]
    {f : MonoidAlgebra R G →ₚₗ[R] R} (hf : f.IsMultiplicative) (g : G) :
    monoidHomOfMultiplicativeLaw hf g = f.ground (MonoidAlgebra.single g 1) := by
  simp [monoidHomOfMultiplicativeLaw_def]

/-- Pulling back `Matrix.detPolynomialLaw (Fin 2) R` along `MonoidAlgebra.lift` of a representation
`ρ : G →* Matrix (Fin 2) (Fin 2) R` produces a multiplicative polynomial law on `MonoidAlgebra R G`
whose induced homomorphism `G →* R` is `(Pseudorep.ofMatrixHom ρ).det`. -/
theorem monoidHomOfMultiplicativeLaw_detPolynomialLaw_comp_lift {G R : Type*} [Monoid G]
    [CommRing R] (ρ : G →* Matrix (Fin 2) (Fin 2) R) :
    let φ := MonoidAlgebra.lift R (Matrix (Fin 2) (Fin 2) R) G ρ
    let hf : ((Matrix.detPolynomialLaw (Fin 2) R).comp
        φ.toLinearMap.toPolynomialLaw).IsMultiplicative :=
      (Matrix.isMultiplicative_detPolynomialLaw (Fin 2) R).comp φ.isMultiplicative_toPolynomialLaw
    monoidHomOfMultiplicativeLaw hf = (Pseudorep.ofMatrixHom ρ).det := by
  ext g
  simp [PolynomialLaw.ground_comp_apply]

end PolynomialLawDeterminant

/-! ### 6. Trace-determinant relation and group inversion -/

namespace Pseudorep

section TwoMulDet

variable {G R : Type*} [Monoid G] [CommRing R]

/-- Twice the determinant is determined by the trace:
`2 * P.det g = P.trace g ^ 2 - P.trace (g ^ 2)`. -/
theorem two_mul_det (P : Pseudorep G R) (g : G) :
    2 * P.det g = P.trace g ^ 2 - P.trace (g ^ 2) := by
  have h := P.cayley_hamilton_trace g 1
  rw [mul_one, mul_one, P.trace_one] at h
  linear_combination h

/-- If multiplication by `2` is injective on `R` (so `R` has no `2`-torsion), a two-dimensional
pseudorepresentation `P : Pseudorep G R` is uniquely determined by its trace `P.trace` alone. -/
theorem ext_of_two_mul_injective {P Q : Pseudorep G R}
    (h2 : ∀ x y : R, 2 * x = 2 * y → x = y) (htr : P.trace = Q.trace) : P = Q := by
  ext g
  · exact congrFun htr g
  · apply h2
    rw [P.two_mul_det, Q.two_mul_det, htr]

end TwoMulDet

section Group

variable {G H R S : Type*} [Group G] [Group H] [CommRing R] [CommRing S]

/-- On a group `G`, the determinant of any `P : Pseudorep G R` takes values in the unit group `Rˣ`,
giving a group homomorphism `Pseudorep.detUnits : G →* Rˣ`. -/
def detUnits (P : Pseudorep G R) : G →* Rˣ :=
  P.det.toHomUnits

/-- Coercing `P.detUnits g : Rˣ` to `R` recovers `P.det g`. -/
@[simp, grind =]
theorem coe_detUnits (P : Pseudorep G R) (g : G) : (P.detUnits g : R) = P.det g := rfl

/-- Coercing `(P.detUnits g)⁻¹ : Rˣ` to `R` recovers `P.det g⁻¹`. -/
@[simp, grind =]
theorem coe_detUnits_inv (P : Pseudorep G R) (g : G) : (↑(P.detUnits g)⁻¹ : R) = P.det g⁻¹ := rfl

/-- Every group element has unit determinant under a two-dimensional pseudorepresentation. -/
theorem isUnit_det (P : Pseudorep G R) (g : G) : IsUnit (P.det g) := (P.detUnits g).isUnit

/-- Scalar change along `φ : R →+* S` commutes with `Pseudorep.detUnits`. -/
@[simp, grind =]
theorem map_detUnits (φ : R →+* S) (P : Pseudorep G R) :
    (P.map φ).detUnits = (Units.map φ.toMonoidHom).comp P.detUnits := by ext g; rfl

/-- Pulling back along a group homomorphism `ι : H →* G` composes with `Pseudorep.detUnits`. -/
@[simp, grind =]
theorem comap_detUnits (ι : H →* G) (P : Pseudorep G R) :
    (P.comap ι).detUnits = P.detUnits.comp ι := by ext h; rfl

/-- Group-inversion Cayley–Hamilton identity: `P.det g * P.trace g⁻¹ = P.trace g` on a group
`G`. -/
theorem det_mul_trace_inv (P : Pseudorep G R) (g : G) :
    P.det g * P.trace g⁻¹ = P.trace g := by
  have h := P.cayley_hamilton_trace g g⁻¹
  rw [sq, mul_assoc, mul_inv_cancel, mul_one, P.trace_one] at h
  linear_combination h

/-- Explicit trace-inversion formula `P.trace g⁻¹ = ↑(P.detUnits g)⁻¹ * P.trace g` on a group
`G`. -/
theorem trace_inv (P : Pseudorep G R) (g : G) :
    P.trace g⁻¹ = ↑(P.detUnits g)⁻¹ * P.trace g := by
  rw [← P.det_mul_trace_inv g, ← P.coe_detUnits g, Units.inv_mul_cancel_left]

end Group

/-! ### 7. Characteristic-`2` counterexample over `(ZMod 2)[ε]` -/

section ZeroTrace

variable {G R : Type*} [Monoid G] [CommRing R]

/-- In characteristic `2` (`(2 : R) = 0`), pairing the identically zero trace `0 : G → R` with any
multiplicative homomorphism `D : G →* R` defines a two-dimensional pseudorepresentation. -/
def ofZeroTrace (h2 : (2 : R) = 0) (D : G →* R) : Pseudorep G R where
  trace _ := 0
  det := D
  trace_one := h2.symm
  trace_mul_comm _ _ := rfl
  cayley_hamilton_trace _ _ := by simp
  trace_trilinear _ _ _ := by simp

/-- The trace of `Pseudorep.ofZeroTrace h2 D` vanishes identically. -/
@[simp, grind =]
theorem ofZeroTrace_trace (h2 : (2 : R) = 0) (D : G →* R) (g : G) :
    (ofZeroTrace h2 D).trace g = 0 := rfl

/-- The determinant of `Pseudorep.ofZeroTrace h2 D` is `D`. -/
@[simp, grind =]
theorem ofZeroTrace_det (h2 : (2 : R) = 0) (D : G →* R) : (ofZeroTrace h2 D).det = D := rfl

end ZeroTrace

end Pseudorep

section CharTwoCounterexample

/-- The multiplicative homomorphism `Multiplicative (ZMod 2) →* (ZMod 2)[ε]` sending `1` to `1` and
the generator `Multiplicative.ofAdd 1` to `1 + ε`. -/
def modTwoDualEpsDetHom : Multiplicative (ZMod 2) →* (ZMod 2)[ε] where
  toFun g := ⟨1, g.toAdd⟩
  map_one' := rfl
  map_mul' g h := by
    ext
    · exact (one_mul (1 : ZMod 2)).symm
    · change (g * h).toAdd = 1 * h.toAdd + g.toAdd * 1
      rw [toAdd_mul, one_mul, mul_one, add_comm]

/-- Evaluating `modTwoDualEpsDetHom` on `Multiplicative.ofAdd a` yields
`1 + TrivSqZeroExt.inr a`. -/
@[simp, grind =]
theorem modTwoDualEpsDetHom_ofAdd (a : ZMod 2) :
    modTwoDualEpsDetHom (Multiplicative.ofAdd a) = 1 + TrivSqZeroExt.inr a := by
  ext
  · exact (add_zero (1 : ZMod 2)).symm
  · exact (zero_add a).symm

/-- The zero-trace, trivial-determinant `(0, 1)` pseudorepresentation of `Multiplicative (ZMod 2)`
over `(ZMod 2)[ε]`. -/
def modTwoDualPseudorepTriv : Pseudorep (Multiplicative (ZMod 2)) (ZMod 2)[ε] :=
  Pseudorep.ofZeroTrace (TrivSqZeroExt.ext (CharP.cast_eq_zero (ZMod 2) 2) rfl) 1

/-- The trace of `modTwoDualPseudorepTriv` vanishes on every element. -/
@[simp, grind =]
theorem modTwoDualPseudorepTriv_trace (g : Multiplicative (ZMod 2)) :
    modTwoDualPseudorepTriv.trace g = 0 := rfl

/-- The determinant of `modTwoDualPseudorepTriv` is the trivial homomorphism `1`. -/
@[simp, grind =]
theorem modTwoDualPseudorepTriv_det : modTwoDualPseudorepTriv.det = 1 := rfl

/-- The zero-trace pseudorepresentation `(0, D₂)` of `Multiplicative (ZMod 2)` over `(ZMod 2)[ε]`
whose determinant sends the nontrivial element `Multiplicative.ofAdd 1` to `1 + ε`. -/
def modTwoDualPseudorepEps : Pseudorep (Multiplicative (ZMod 2)) (ZMod 2)[ε] :=
  Pseudorep.ofZeroTrace (TrivSqZeroExt.ext (CharP.cast_eq_zero (ZMod 2) 2) rfl) modTwoDualEpsDetHom

/-- The trace of `modTwoDualPseudorepEps` vanishes on every element. -/
@[simp, grind =]
theorem modTwoDualPseudorepEps_trace (g : Multiplicative (ZMod 2)) :
    modTwoDualPseudorepEps.trace g = 0 := rfl

/-- The determinant of `modTwoDualPseudorepEps` is `modTwoDualEpsDetHom`. -/
@[simp, grind =]
theorem modTwoDualPseudorepEps_det : modTwoDualPseudorepEps.det = modTwoDualEpsDetHom := rfl

/-- `modTwoDualPseudorepEps.det` sends the generator `Multiplicative.ofAdd 1` to `1 + ε`. -/
@[grind =]
theorem modTwoDualPseudorepEps_det_ofAdd_one :
    modTwoDualPseudorepEps.det (Multiplicative.ofAdd 1) = 1 + DualNumber.eps :=
  modTwoDualEpsDetHom_ofAdd 1

/-- Both `modTwoDualPseudorepTriv` and `modTwoDualPseudorepEps` have identically zero trace. -/
theorem modTwoDualPseudorepTriv_trace_eq_modTwoDualPseudorepEps_trace :
    modTwoDualPseudorepTriv.trace = modTwoDualPseudorepEps.trace := rfl

/-- `modTwoDualPseudorepTriv` and `modTwoDualPseudorepEps` are distinct pseudorepresentations over
`(ZMod 2)[ε]`, witnessing that `Pseudorep.ext_of_two_mul_injective` fails in characteristic `2`. -/
theorem modTwoDualPseudorepTriv_ne_modTwoDualPseudorepEps :
    modTwoDualPseudorepTriv ≠ modTwoDualPseudorepEps := by
  intro h
  have hdet :
      (modTwoDualPseudorepTriv.det (Multiplicative.ofAdd 1)).snd =
        (modTwoDualPseudorepEps.det (Multiplicative.ofAdd 1)).snd :=
    congrArg (fun P ↦ (P.det (Multiplicative.ofAdd 1)).snd) h
  rw [modTwoDualPseudorepTriv_det, MonoidHom.one_apply, TrivSqZeroExt.snd_one,
    modTwoDualPseudorepEps_det_ofAdd_one, TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_one,
    DualNumber.snd_eps, zero_add] at hdet
  exact zero_ne_one hdet

/-- Existential formulation of the characteristic-`2` counterexample to trace determination over
`(ZMod 2)[ε]`. -/
theorem exists_ne_pseudorep_of_trace_eq_modTwoDual :
    ∃ P₁ P₂ : Pseudorep (Multiplicative (ZMod 2)) (ZMod 2)[ε], P₁.trace = P₂.trace ∧ P₁ ≠ P₂ :=
  ⟨modTwoDualPseudorepTriv, modTwoDualPseudorepEps,
   modTwoDualPseudorepTriv_trace_eq_modTwoDualPseudorepEps_trace,
   modTwoDualPseudorepTriv_ne_modTwoDualPseudorepEps⟩

end CharTwoCounterexample

end GaloisDeformation
