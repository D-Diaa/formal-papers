module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.FreeModule.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Minpoly
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.RingTheory.Norm.Basic
public import Mathlib.RingTheory.Trace.Basic

import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Weierstrass Torsion Quotient Rings and Finite Locally Free Group Scheme Coordinate Algebras

This module develops the commutative-algebraic core underlying the representability, finite
flatness, constant fiber rank, universal point evaluation, and norm/trace identities of truncated
$\pi^m$-torsion formal group schemes $\mathcal{G}[\pi^m] = \mathrm{Spec}(R[X]/(D_{\pi^m}(X)))$
following N. M. Katz and B. Mazur, *Arithmetic Moduli of Elliptic Curves* (Princeton Univ. Press,
1985), Chapter 1, §1.2 and §1.8, and M. Harris and R. Taylor, *The Geometry and Cohomology of Some
Simple Shimura Varieties* (Princeton Univ. Press, 2001), Chapter II, §II.1:

1. **Finite locally free torsion coordinate rings (`torsionPowerBasis`, `torsionBasis`)**:
   For any commutative ring `R` and any monic polynomial `D : Polynomial R` (`hD : D.Monic`), the
   quotient algebra `AdjoinRoot D = R[X] ⧸ Ideal.span {D}` carries a canonical `R`-power basis
   `{1, x, …, x^{d-1}}` of dimension `d = D.natDegree`, making `AdjoinRoot D` unconditionally
   `Module.Free`, `Module.Finite`, `Module.Projective`, and `Module.Flat` over arbitrary commutative
   base rings `R`, with exact rank `Module.finrank R (AdjoinRoot D) = D.natDegree` (specializing to
   `q ^ (m * n)` for height-`n` truncated $\pi^m$-torsion) over any `[Nontrivial R]`.
2. **Universal torsion point evaluation and base change (`torsionPointEquiv`, `torsionDivProj`)**:
   Establishes the natural Yoneda bijection `(AdjoinRoot D →ₐ[R] S) ≃ { x : S // aeval x D = 0 }`,
   the canonical universal torsion section `universalTorsionPoint D`, functoriality under
   `S →ₐ[R] T` and polynomial divisibility `D₁ ∣ D₂`, base-change tensor equivalence
   `S ⊗[R] AdjoinRoot D ≃ₐ[S] AdjoinRoot (D.map (algebraMap R S))`, and constancy of fiber rank
   across all nontrivial base changes `φ : R →+* S` and prime quotients `R ⧸ P`.
3. **Companion matrix, trace, and norm (`torsionCompanionMatrix`, `norm_root_of_monic`)**:
   Proves `minpoly R (AdjoinRoot.root D) = D` over arbitrary commutative rings `R`, computes the
   companion matrix, characteristic polynomial, determinant/algebra norm
   `Algebra.norm R (AdjoinRoot.root D) = (-1) ^ D.natDegree * D.coeff 0`, and trace
   `Algebra.trace R (AdjoinRoot D) (AdjoinRoot.root D) = -D.coeff (D.natDegree - 1)`, and
   specializes to pure Eisenstein polynomials `X ^ d + C π`, full Lubin–Tate torsion polynomials
   `X ^ (q ^ n) + C π * X`, and primitive Lubin–Tate division polynomials `X ^ (q ^ n - 1) + C π`.
4. **Distinguished Weierstrass polynomials, arithmetic witnesses, and monicity sharpness**:
   Defines `IsDistinguishedWeierstrass I d D`, proves reduction modulo `I` equals `X ^ d` with
   nilpotent special-fiber generator, supplies three unconditional general producers and concrete
   height-`2` witnesses at `p = 3` over `ℤ` (ranks `9` and `8`), and proves on `R = ZMod 6` with
   `D(X) = 2X - 2` that dropping monicity causes fiber dimensions at `ZMod 2` vs `ZMod 3` to jump
   from infinite to rank `1`, destroying module finiteness over `ZMod 6`.

## Main declarations

* `ShimuraVarieties.WeierstrassTorsion.torsionPowerBasis`,
  `ShimuraVarieties.WeierstrassTorsion.torsionBasis`,
  `ShimuraVarieties.WeierstrassTorsion.torsionCoordEquiv`,
  `ShimuraVarieties.WeierstrassTorsion.moduleFree_of_monic`,
  `ShimuraVarieties.WeierstrassTorsion.moduleFinite_of_monic`,
  `ShimuraVarieties.WeierstrassTorsion.moduleFlat_of_monic`,
  `ShimuraVarieties.WeierstrassTorsion.finrank_adjoinRoot_of_monic`,
  `ShimuraVarieties.WeierstrassTorsion.finrank_adjoinRoot_eq_pow`,
  `ShimuraVarieties.WeierstrassTorsion.finrank_adjoinRoot_eq_iterated_pow`.
* `ShimuraVarieties.WeierstrassTorsion.aeval_root_self`,
  `ShimuraVarieties.WeierstrassTorsion.torsionPointEquiv`,
  `ShimuraVarieties.WeierstrassTorsion.universalTorsionPoint`,
  `ShimuraVarieties.WeierstrassTorsion.torsionPointMap`,
  `ShimuraVarieties.WeierstrassTorsion.torsionPointEquiv_naturality`,
  `ShimuraVarieties.WeierstrassTorsion.torsionDivProj`,
  `ShimuraVarieties.WeierstrassTorsion.torsionBaseChangeEquiv`,
  `ShimuraVarieties.WeierstrassTorsion.finrank_map_of_monic`,
  `ShimuraVarieties.WeierstrassTorsion.finrank_map_eq_finrank`,
  `ShimuraVarieties.WeierstrassTorsion.finrank_primeQuotient_of_monic`.
* `ShimuraVarieties.WeierstrassTorsion.minpoly_root_of_monic`,
  `ShimuraVarieties.WeierstrassTorsion.rootMulLeft`,
  `ShimuraVarieties.WeierstrassTorsion.torsionCompanionMatrix`,
  `ShimuraVarieties.WeierstrassTorsion.charpoly_torsionCompanionMatrix`,
  `ShimuraVarieties.WeierstrassTorsion.norm_root_of_monic`,
  `ShimuraVarieties.WeierstrassTorsion.trace_root_of_monic`,
  `ShimuraVarieties.WeierstrassTorsion.trace_root_eq_neg_nextCoeff`,
  `ShimuraVarieties.WeierstrassTorsion.pureEisensteinPoly`,
  `ShimuraVarieties.WeierstrassTorsion.lubinTateTorsionPoly`,
  `ShimuraVarieties.WeierstrassTorsion.primitiveLubinTatePoly`,
  `ShimuraVarieties.WeierstrassTorsion.norm_root_primitiveLubinTatePoly`.
* `ShimuraVarieties.WeierstrassTorsion.IsDistinguishedWeierstrass`,
  `ShimuraVarieties.WeierstrassTorsion.IsDistinguishedWeierstrass.map_mk_eq_X_pow`,
  `ShimuraVarieties.WeierstrassTorsion.isDistinguishedWeierstrass_pureEisensteinPoly`,
  `ShimuraVarieties.WeierstrassTorsion.isDistinguishedWeierstrass_lubinTateTorsionPoly`,
  `ShimuraVarieties.WeierstrassTorsion.isDistinguishedWeierstrass_primitiveLubinTatePoly`,
  `ShimuraVarieties.WeierstrassTorsion.intLubinTateFull3_2`,
  `ShimuraVarieties.WeierstrassTorsion.intLubinTatePrim3_2`,
  `ShimuraVarieties.WeierstrassTorsion.nonMonicZMod6Poly`,
  `ShimuraVarieties.WeierstrassTorsion.sharpness_nonMonic_zmod6_fiber_jump`.

## Source correspondence

* N. M. Katz and B. Mazur, *Arithmetic Moduli of Elliptic Curves*, Annals of Mathematics Studies,
  Vol. 108, Princeton University Press, 1985, Chapter 1, §1.2 and §1.8.
* M. Harris and R. Taylor, *The Geometry and Cohomology of Some Simple Shimura Varieties*, Annals
  of Mathematics Studies, Vol. 151, Princeton University Press, 2001, Chapter II, §II.1.
-/

@[expose] public section

noncomputable section

open Polynomial TensorProduct

namespace ShimuraVarieties.WeierstrassTorsion

/-! ### 1. Canonical Power Basis, Freeness, Flatness, and Rank of `AdjoinRoot D` -/

section PowerBasisAndFlatness

variable {R : Type*} [CommRing R]

/-- The canonical `R`-power basis `{1, x, …, x^{d-1}}` of the torsion quotient coordinate ring
`AdjoinRoot D = R[X] ⧸ Ideal.span {D}` for a monic polynomial `D : Polynomial R`. -/
def torsionPowerBasis {D : Polynomial R} (hD : D.Monic) : PowerBasis R (AdjoinRoot D) :=
  AdjoinRoot.powerBasis' hD

theorem torsionPowerBasis_def {D : Polynomial R} (hD : D.Monic) :
    torsionPowerBasis hD = AdjoinRoot.powerBasis' hD := rfl

@[simp] theorem torsionPowerBasis_gen {D : Polynomial R} (hD : D.Monic) :
    (torsionPowerBasis hD).gen = AdjoinRoot.root D := rfl

@[simp] theorem torsionPowerBasis_dim {D : Polynomial R} (hD : D.Monic) :
    (torsionPowerBasis hD).dim = D.natDegree := rfl

/-- The underlying `Fin D.natDegree`-indexed `R`-module basis `{1, x, …, x^{d-1}}` of
`AdjoinRoot D` for a monic torsion polynomial `D : Polynomial R`. -/
def torsionBasis {D : Polynomial R} (hD : D.Monic) :
    Module.Basis (Fin D.natDegree) R (AdjoinRoot D) := (torsionPowerBasis hD).basis

theorem torsionBasis_def {D : Polynomial R} (hD : D.Monic) :
    torsionBasis hD = (torsionPowerBasis hD).basis := rfl

@[simp] theorem torsionBasis_apply {D : Polynomial R} (hD : D.Monic) (i : Fin D.natDegree) :
    torsionBasis hD i = AdjoinRoot.root D ^ (i : ℕ) := (torsionPowerBasis hD).basis_eq_pow i

@[simp] theorem torsionBasis_repr_apply {D : Polynomial R} (hD : D.Monic) (x : AdjoinRoot D)
    (i : Fin D.natDegree) :
    (torsionBasis hD).repr x i = (AdjoinRoot.modByMonicHom hD x).coeff (i : ℕ) := rfl

/-- Coordinate `R`-linear isomorphism `AdjoinRoot D ≃ₗ[R] (Fin D.natDegree → R)` induced by the
canonical monomial basis `{1, x, …, x^{d-1}}`. -/
def torsionCoordEquiv {D : Polynomial R} (hD : D.Monic) :
    AdjoinRoot D ≃ₗ[R] (Fin D.natDegree → R) := (torsionBasis hD).equivFun

theorem torsionCoordEquiv_def {D : Polynomial R} (hD : D.Monic) :
    torsionCoordEquiv hD = (torsionBasis hD).equivFun := rfl

@[simp] theorem torsionCoordEquiv_apply {D : Polynomial R} (hD : D.Monic) (x : AdjoinRoot D)
    (i : Fin D.natDegree) :
    torsionCoordEquiv hD x i = (AdjoinRoot.modByMonicHom hD x).coeff (i : ℕ) := rfl

@[simp] theorem torsionCoordEquiv_symm_apply {D : Polynomial R} (hD : D.Monic)
    (c : Fin D.natDegree → R) :
    (torsionCoordEquiv hD).symm c =
      ∑ i : Fin D.natDegree, c i • AdjoinRoot.root D ^ (i : ℕ) := by
  rw [torsionCoordEquiv_def, Module.Basis.equivFun_symm_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [torsionBasis_apply]

/-- Every element of `AdjoinRoot D` expands uniquely in the monomial basis `{1, x, …, x^{d-1}}`
with coefficients extracted via Euclidean division modulo `D`. -/
theorem sum_torsionBasis_repr {D : Polynomial R} (hD : D.Monic) (x : AdjoinRoot D) :
    ∑ i : Fin D.natDegree,
      ((AdjoinRoot.modByMonicHom hD x).coeff (i : ℕ)) • AdjoinRoot.root D ^ (i : ℕ) = x := by
  have h := (torsionBasis hD).sum_repr x
  simpa only [torsionBasis_repr_apply, torsionBasis_apply] using h

/-- For any commutative ring `R` and monic `D : Polynomial R`, `AdjoinRoot D` is `R`-free. -/
theorem moduleFree_of_monic {D : Polynomial R} (hD : D.Monic) :
    Module.Free R (AdjoinRoot D) :=
  Module.Free.of_basis (torsionBasis hD)

/-- For any commutative ring `R` and monic `D : Polynomial R`, `AdjoinRoot D` is module-finite. -/
theorem moduleFinite_of_monic {D : Polynomial R} (hD : D.Monic) :
    Module.Finite R (AdjoinRoot D) :=
  Module.Finite.of_basis (torsionBasis hD)

/-- For any commutative ring `R` and monic `D : Polynomial R`, `AdjoinRoot D` is `R`-projective. -/
theorem moduleProjective_of_monic {D : Polynomial R} (hD : D.Monic) :
    Module.Projective R (AdjoinRoot D) :=
  Module.Projective.of_basis (torsionBasis hD)

/-- Unconditional finite flatness: for any commutative ring `R` and monic `D : Polynomial R`,
`AdjoinRoot D` is flat over `R`. -/
theorem moduleFlat_of_monic {D : Polynomial R} (hD : D.Monic) :
    Module.Flat R (AdjoinRoot D) := by
  have hfree : Module.Free R (AdjoinRoot D) := moduleFree_of_monic hD
  exact Module.Flat.of_free

/-- Right-tensoring any injective `R`-linear map with `AdjoinRoot D` preserves injectivity. -/
theorem rTensor_adjoinRoot_injective {D : Polynomial R} (hD : D.Monic)
    {M N : Type*} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    {f : M →ₗ[R] N} (hf : Function.Injective f) :
    Function.Injective (f.rTensor (AdjoinRoot D)) := by
  have hflat : Module.Flat R (AdjoinRoot D) := moduleFlat_of_monic hD
  exact Module.Flat.rTensor_preserves_injective_linearMap f hf

/-- Left-tensoring any injective `R`-linear map with `AdjoinRoot D` preserves injectivity. -/
theorem lTensor_adjoinRoot_injective {D : Polynomial R} (hD : D.Monic)
    {M N : Type*} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    {f : M →ₗ[R] N} (hf : Function.Injective f) :
    Function.Injective (f.lTensor (AdjoinRoot D)) := by
  have hflat : Module.Flat R (AdjoinRoot D) := moduleFlat_of_monic hD
  exact Module.Flat.lTensor_preserves_injective_linearMap f hf

/-- When `D` is monic of positive `natDegree`, `algebraMap R (AdjoinRoot D)` is injective. -/
theorem algebraMap_injective_of_monic_of_natDegree_pos {D : Polynomial R} (hD : D.Monic)
    (hd : 0 < D.natDegree) :
    Function.Injective (algebraMap R (AdjoinRoot D)) := by
  nontriviality R
  rw [AdjoinRoot.algebraMap_eq]
  exact AdjoinRoot.of.injective_of_monic_of_degree_pos hD
    (Polynomial.natDegree_pos_iff_degree_pos.mp hd)

/-- When `D` is monic of positive `natDegree`, `AdjoinRoot D` is a faithful `R`-module. -/
theorem faithfulSMul_of_monic_of_natDegree_pos {D : Polynomial R} (hD : D.Monic)
    (hd : 0 < D.natDegree) :
    FaithfulSMul R (AdjoinRoot D) :=
  (faithfulSMul_iff_algebraMap_injective R (AdjoinRoot D)).mpr
    (algebraMap_injective_of_monic_of_natDegree_pos hD hd)

/-- `AdjoinRoot D` is nontrivial whenever `D` is monic of positive `natDegree`. -/
theorem nontrivial_adjoinRoot_of_monic_of_natDegree_pos {D : Polynomial R}
    (hD : D.Monic) (hd : 0 < D.natDegree) : Nontrivial (AdjoinRoot D) :=
  (AdjoinRoot.nontrivial_iff_of_monic hD).mpr (Polynomial.natDegree_pos_iff_degree_pos.mp hd)

/-- Over any nontrivial commutative ring `R`, `Module.finrank R (AdjoinRoot D) = D.natDegree` for
any monic polynomial `D`. -/
theorem finrank_adjoinRoot_of_monic [Nontrivial R] {D : Polynomial R} (hD : D.Monic) :
    Module.finrank R (AdjoinRoot D) = D.natDegree := by
  simpa only [torsionPowerBasis_dim] using (torsionPowerBasis hD).finrank

/-- Truncated $\pi^m$-torsion rank formula: if `D` is monic of degree `q ^ (m * n)` over a
nontrivial commutative ring `R`, then `Module.finrank R (AdjoinRoot D) = q ^ (m * n)`. -/
theorem finrank_adjoinRoot_eq_pow [Nontrivial R] {D : Polynomial R} (hD : D.Monic)
    {q m n : ℕ} (hdeg : D.natDegree = q ^ (m * n)) :
    Module.finrank R (AdjoinRoot D) = q ^ (m * n) := by
  rw [finrank_adjoinRoot_of_monic hD, hdeg]

/-- Iterated height-`n` torsion rank form `(q ^ n) ^ m` when `D.natDegree = q ^ (m * n)`. -/
theorem finrank_adjoinRoot_eq_iterated_pow [Nontrivial R] {D : Polynomial R} (hD : D.Monic)
    {q m n : ℕ} (hdeg : D.natDegree = q ^ (m * n)) :
    Module.finrank R (AdjoinRoot D) = (q ^ n) ^ m := by
  rw [finrank_adjoinRoot_eq_pow hD hdeg, mul_comm, pow_mul]

end PowerBasisAndFlatness

/-! ### 2. Universal Torsion Point Evaluation, Divisibility Projections, and Base Change -/

section UniversalFunctorAndBaseChange

variable {R : Type*} [CommRing R]

/-- The canonical generator `AdjoinRoot.root D` satisfies `Polynomial.aeval (root D) D = 0`. -/
theorem aeval_root_self (D : Polynomial R) :
    Polynomial.aeval (AdjoinRoot.root D) D = 0 := by
  rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]

/-- Universal Yoneda bijection identifying `R`-algebra homomorphisms `AdjoinRoot D →ₐ[R] S` with
`D`-torsion points `{ x : S // Polynomial.aeval x D = 0 }` in any commutative `R`-algebra `S`. -/
def torsionPointEquiv (D : Polynomial R) (S : Type*) [CommRing S] [Algebra R S] :
    (AdjoinRoot D →ₐ[R] S) ≃ { x : S // Polynomial.aeval x D = 0 } where
  toFun φ :=
    ⟨φ (AdjoinRoot.root D), by
      rw [Polynomial.aeval_algHom_apply, aeval_root_self, map_zero]⟩
  invFun x :=
    AdjoinRoot.liftAlgHom D (Algebra.ofId R S) x.1
      (by
        rw [Algebra.toRingHom_ofId, ← Polynomial.aeval_def]
        exact x.2)
  left_inv φ := by
    ext
    simp only [AdjoinRoot.liftAlgHom_root]
  right_inv x := by
    apply Subtype.ext
    simp only [AdjoinRoot.liftAlgHom_root]

theorem torsionPointEquiv_def (D : Polynomial R) (S : Type*) [CommRing S] [Algebra R S]
    (φ : AdjoinRoot D →ₐ[R] S) :
    (torsionPointEquiv D S φ : S) = φ (AdjoinRoot.root D) := rfl

@[simp] theorem torsionPointEquiv_apply_coe (D : Polynomial R) {S : Type*} [CommRing S]
    [Algebra R S] (φ : AdjoinRoot D →ₐ[R] S) :
    ((torsionPointEquiv D S φ : { x : S // Polynomial.aeval x D = 0 }) : S) =
      φ (AdjoinRoot.root D) := rfl

@[simp] theorem torsionPointEquiv_symm_apply_root (D : Polynomial R) {S : Type*} [CommRing S]
    [Algebra R S] (x : { x : S // Polynomial.aeval x D = 0 }) :
    (torsionPointEquiv D S).symm x (AdjoinRoot.root D) = x.1 := by
  simp [torsionPointEquiv]

@[simp] theorem torsionPointEquiv_symm_apply_mk (D : Polynomial R) {S : Type*} [CommRing S]
    [Algebra R S] (x : { x : S // Polynomial.aeval x D = 0 }) (p : Polynomial R) :
    (torsionPointEquiv D S).symm x (AdjoinRoot.mk D p) = Polynomial.aeval x.1 p := by
  change AdjoinRoot.liftAlgHom D (Algebra.ofId R S) x.1 _ (AdjoinRoot.mk D p) =
    Polynomial.aeval x.1 p
  rw [AdjoinRoot.liftAlgHom_mk]
  rfl

theorem torsionPointEquiv_symm_apply_aeval (D : Polynomial R) {S : Type*} [CommRing S]
    [Algebra R S] (x : { x : S // Polynomial.aeval x D = 0 }) (p : Polynomial R) :
    (torsionPointEquiv D S).symm x (Polynomial.aeval (AdjoinRoot.root D) p) =
      Polynomial.aeval x.1 p := by
  rw [AdjoinRoot.aeval_eq, torsionPointEquiv_symm_apply_mk]

/-- The universal `D`-torsion point in `AdjoinRoot D` via `AlgHom.id R (AdjoinRoot D)`. -/
def universalTorsionPoint (D : Polynomial R) :
    { x : AdjoinRoot D // Polynomial.aeval x D = 0 } :=
  torsionPointEquiv D (AdjoinRoot D) (AlgHom.id R (AdjoinRoot D))

theorem universalTorsionPoint_def (D : Polynomial R) :
    universalTorsionPoint D =
      torsionPointEquiv D (AdjoinRoot D) (AlgHom.id R (AdjoinRoot D)) := rfl

@[simp] theorem universalTorsionPoint_coe (D : Polynomial R) :
    (universalTorsionPoint D : AdjoinRoot D) = AdjoinRoot.root D := rfl

@[simp] theorem torsionPointEquiv_symm_universalTorsionPoint (D : Polynomial R) :
    (torsionPointEquiv D (AdjoinRoot D)).symm (universalTorsionPoint D) =
      AlgHom.id R (AdjoinRoot D) :=
  (torsionPointEquiv D (AdjoinRoot D)).symm_apply_apply (AlgHom.id R (AdjoinRoot D))

/-- Covariant pushforward of `D`-torsion points along an `R`-algebra morphism `f : S →ₐ[R] T`. -/
def torsionPointMap (D : Polynomial R) {S T : Type*} [CommRing S] [CommRing T]
    [Algebra R S] [Algebra R T] (f : S →ₐ[R] T)
    (x : { x : S // Polynomial.aeval x D = 0 }) :
    { y : T // Polynomial.aeval y D = 0 } :=
  ⟨f x.1, by rw [Polynomial.aeval_algHom_apply, x.2, map_zero]⟩

theorem torsionPointMap_def (D : Polynomial R) {S T : Type*} [CommRing S] [CommRing T]
    [Algebra R S] [Algebra R T] (f : S →ₐ[R] T)
    (x : { x : S // Polynomial.aeval x D = 0 }) : (torsionPointMap D f x : T) = f x.1 := rfl

@[simp] theorem torsionPointMap_coe (D : Polynomial R) {S T : Type*} [CommRing S] [CommRing T]
    [Algebra R S] [Algebra R T] (f : S →ₐ[R] T)
    (x : { x : S // Polynomial.aeval x D = 0 }) :
    ((torsionPointMap D f x : { y : T // Polynomial.aeval y D = 0 }) : T) = f x.1 := rfl

@[simp] theorem torsionPointMap_id (D : Polynomial R) {S : Type*} [CommRing S] [Algebra R S]
    (x : { x : S // Polynomial.aeval x D = 0 }) :
    torsionPointMap D (AlgHom.id R S) x = x := Subtype.ext rfl

theorem torsionPointMap_comp (D : Polynomial R) {S T U : Type*} [CommRing S] [CommRing T]
    [CommRing U] [Algebra R S] [Algebra R T] [Algebra R U]
    (g : T →ₐ[R] U) (f : S →ₐ[R] T) (x : { x : S // Polynomial.aeval x D = 0 }) :
    torsionPointMap D (g.comp f) x = torsionPointMap D g (torsionPointMap D f x) := Subtype.ext rfl

/-- Naturality of `torsionPointEquiv` with respect to `R`-algebra morphisms `f : S →ₐ[R] T`. -/
theorem torsionPointEquiv_naturality (D : Polynomial R) {S T : Type*} [CommRing S] [CommRing T]
    [Algebra R S] [Algebra R T] (f : S →ₐ[R] T) (φ : AdjoinRoot D →ₐ[R] S) :
    torsionPointEquiv D T (f.comp φ) = torsionPointMap D f (torsionPointEquiv D S φ) :=
  Subtype.ext rfl

/-- Naturality of `(torsionPointEquiv D S).symm` with respect to `f : S →ₐ[R] T`. -/
theorem torsionPointEquiv_symm_naturality (D : Polynomial R) {S T : Type*} [CommRing S]
    [CommRing T] [Algebra R S] [Algebra R T] (f : S →ₐ[R] T)
    (x : { x : S // Polynomial.aeval x D = 0 }) :
    f.comp ((torsionPointEquiv D S).symm x) =
      (torsionPointEquiv D T).symm (torsionPointMap D f x) := by
  apply (torsionPointEquiv D T).injective
  rw [Equiv.apply_symm_apply, torsionPointEquiv_naturality, Equiv.apply_symm_apply]

/-- Every `S`-valued `D`-torsion point arises by pushing forward `universalTorsionPoint D`. -/
theorem torsionPointMap_universalTorsionPoint (D : Polynomial R) {S : Type*} [CommRing S]
    [Algebra R S] (φ : AdjoinRoot D →ₐ[R] S) :
    torsionPointMap D φ (universalTorsionPoint D) = torsionPointEquiv D S φ := by
  rw [universalTorsionPoint_def, ← torsionPointEquiv_naturality, AlgHom.comp_id]

/-- Closed-subscheme coordinate projection `AdjoinRoot D₂ →ₐ[R] AdjoinRoot D₁` for `D₁ ∣ D₂`. -/
def torsionDivProj {D₁ D₂ : Polynomial R} (h : D₁ ∣ D₂) :
    AdjoinRoot D₂ →ₐ[R] AdjoinRoot D₁ := AdjoinRoot.algHomOfDvd R D₂ D₁ h

theorem torsionDivProj_def {D₁ D₂ : Polynomial R} (h : D₁ ∣ D₂) :
    torsionDivProj h = AdjoinRoot.algHomOfDvd R D₂ D₁ h := rfl

@[simp] theorem torsionDivProj_root {D₁ D₂ : Polynomial R} (h : D₁ ∣ D₂) :
    torsionDivProj h (AdjoinRoot.root D₂) = AdjoinRoot.root D₁ :=
  AdjoinRoot.algHomOfDvd_root D₂ D₁ h

@[simp] theorem torsionDivProj_mk {D₁ D₂ : Polynomial R} (h : D₁ ∣ D₂) (p : Polynomial R) :
    torsionDivProj h (AdjoinRoot.mk D₂ p) = AdjoinRoot.mk D₁ p := by
  rw [← AdjoinRoot.aeval_eq, ← Polynomial.aeval_algHom_apply, torsionDivProj_root,
    AdjoinRoot.aeval_eq]

/-- Surjectivity of `torsionDivProj h : AdjoinRoot D₂ →ₐ[R] AdjoinRoot D₁`. -/
theorem torsionDivProj_surjective {D₁ D₂ : Polynomial R} (h : D₁ ∣ D₂) :
    Function.Surjective (torsionDivProj h) := by
  intro y
  refine AdjoinRoot.induction_on D₁ y fun p ↦ ⟨AdjoinRoot.mk D₂ p, torsionDivProj_mk h p⟩

/-- Inclusion of `S`-valued `D₁`-torsion points into `D₂`-torsion points when `D₁ ∣ D₂`. -/
def torsionPointInclusion {D₁ D₂ : Polynomial R} (h : D₁ ∣ D₂) {S : Type*} [CommRing S]
    [Algebra R S] (x : { x : S // Polynomial.aeval x D₁ = 0 }) :
    { x : S // Polynomial.aeval x D₂ = 0 } :=
  ⟨x.1, by
    rcases h with ⟨Q, rfl⟩
    rw [map_mul, x.2, zero_mul]⟩

theorem torsionPointInclusion_def {D₁ D₂ : Polynomial R} (h : D₁ ∣ D₂) {S : Type*}
    [CommRing S] [Algebra R S] (x : { x : S // Polynomial.aeval x D₁ = 0 }) :
    (torsionPointInclusion h x : S) = x.1 := rfl

@[simp] theorem torsionPointInclusion_coe {D₁ D₂ : Polynomial R} (h : D₁ ∣ D₂) {S : Type*}
    [CommRing S] [Algebra R S] (x : { x : S // Polynomial.aeval x D₁ = 0 }) :
    ((torsionPointInclusion h x : { x : S // Polynomial.aeval x D₂ = 0 }) : S) = x.1 := rfl

theorem torsionPointInclusion_injective {D₁ D₂ : Polynomial R} (h : D₁ ∣ D₂) {S : Type*}
    [CommRing S] [Algebra R S] :
    Function.Injective (torsionPointInclusion h (S := S)) := fun _ _ hxy ↦
  Subtype.ext (congr_arg (Subtype.val : { z : S // Polynomial.aeval z D₂ = 0 } → S) hxy)

/-- Precomposing with `torsionDivProj h` corresponds to `torsionPointInclusion h`. -/
theorem torsionPointEquiv_comp_torsionDivProj {D₁ D₂ : Polynomial R} (h : D₁ ∣ D₂)
    {S : Type*} [CommRing S] [Algebra R S] (φ : AdjoinRoot D₁ →ₐ[R] S) :
    torsionPointEquiv D₂ S (φ.comp (torsionDivProj h)) =
      torsionPointInclusion h (torsionPointEquiv D₁ S φ) := by
  apply Subtype.ext
  simp only [torsionPointEquiv_apply_coe, AlgHom.comp_apply, torsionDivProj_root,
    torsionPointInclusion_coe]

/-- Monicity of `D` is preserved under base change along any `φ : R →+* S`. -/
theorem monic_map_of_monic {S : Type*} [CommRing S] (φ : R →+* S) {D : Polynomial R}
    (hD : D.Monic) : (D.map φ).Monic := hD.map φ

/-- Over `[Nontrivial S]`, base-changing a monic polynomial `D` along `φ` preserves `natDegree`. -/
theorem natDegree_map_of_monic {S : Type*} [CommRing S] [Nontrivial S] (φ : R →+* S)
    {D : Polynomial R} (hD : D.Monic) : (D.map φ).natDegree = D.natDegree := hD.natDegree_map φ

/-- Base change along `φ : R →+* S` preserves freeness of `AdjoinRoot (D.map φ)` over `S`. -/
theorem moduleFree_map_of_monic {S : Type*} [CommRing S] (φ : R →+* S) {D : Polynomial R}
    (hD : D.Monic) : Module.Free S (AdjoinRoot (D.map φ)) := moduleFree_of_monic (hD.map φ)

/-- Base change along `φ : R →+* S` preserves module finiteness of `AdjoinRoot (D.map φ)`. -/
theorem moduleFinite_map_of_monic {S : Type*} [CommRing S] (φ : R →+* S) {D : Polynomial R}
    (hD : D.Monic) : Module.Finite S (AdjoinRoot (D.map φ)) := moduleFinite_of_monic (hD.map φ)

/-- Base change along `φ : R →+* S` preserves flatness of `AdjoinRoot (D.map φ)` over `S`. -/
theorem moduleFlat_map_of_monic {S : Type*} [CommRing S] (φ : R →+* S) {D : Polynomial R}
    (hD : D.Monic) : Module.Flat S (AdjoinRoot (D.map φ)) := moduleFlat_of_monic (hD.map φ)

/-- Over `[Nontrivial S]`, `AdjoinRoot (D.map φ)` has `S`-rank equal to `D.natDegree`. -/
theorem finrank_map_of_monic {S : Type*} [CommRing S] [Nontrivial S] (φ : R →+* S)
    {D : Polynomial R} (hD : D.Monic) :
    Module.finrank S (AdjoinRoot (D.map φ)) = D.natDegree := by
  rw [finrank_adjoinRoot_of_monic (hD.map φ), natDegree_map_of_monic φ hD]

/-- Constant-rank base-change theorem across nontrivial commutative rings `φ : R →+* S`. -/
theorem finrank_map_eq_finrank {S : Type*} [CommRing S] [Nontrivial R] [Nontrivial S]
    (φ : R →+* S) {D : Polynomial R} (hD : D.Monic) :
    Module.finrank S (AdjoinRoot (D.map φ)) = Module.finrank R (AdjoinRoot D) := by
  rw [finrank_map_of_monic φ hD, finrank_adjoinRoot_of_monic hD]

/-- Constant fiber rank across `Spec R`: for every prime ideal `P : Ideal R`, the fiber quotient
`AdjoinRoot (D.map (Ideal.Quotient.mk P))` over `R ⧸ P` has rank `D.natDegree`. -/
theorem finrank_primeQuotient_of_monic (P : Ideal R) [P.IsPrime] {D : Polynomial R}
    (hD : D.Monic) :
    Module.finrank (R ⧸ P) (AdjoinRoot (D.map (Ideal.Quotient.mk P))) = D.natDegree :=
  finrank_map_of_monic (Ideal.Quotient.mk P) hD

/-- Base-change `S`-algebra isomorphism
`S ⊗[R] AdjoinRoot D ≃ₐ[S] AdjoinRoot (D.map (algebraMap R S))`. -/
def torsionBaseChangeEquiv (D : Polynomial R) (S : Type*) [CommRing S] [Algebra R S] :
    S ⊗[R] AdjoinRoot D ≃ₐ[S] AdjoinRoot (D.map (algebraMap R S)) :=
  (AdjoinRoot.tensorAlgEquiv D
      (D.map (Algebra.TensorProduct.includeRight (R := R) (A := S) (B := R)).toRingHom)
      rfl).trans
    (AdjoinRoot.mapAlgEquiv (Algebra.TensorProduct.rid R S S)
      (D.map (Algebra.TensorProduct.includeRight (R := R) (A := S) (B := R)).toRingHom)
      (D.map (algebraMap R S))
      (by
        have hmap :
            (D.map (Algebra.TensorProduct.includeRight (R := R) (A := S) (B := R)).toRingHom).map
              (Algebra.TensorProduct.rid R S S).toAlgHom.toRingHom =
              D.map (algebraMap R S) := by
          rw [Polynomial.map_map]
          congr 1
          ext r
          simp [Algebra.algebraMap_eq_smul_one]
        exact Associated.of_eq hmap))

theorem torsionBaseChangeEquiv_def (D : Polynomial R) (S : Type*) [CommRing S] [Algebra R S] :
    (torsionBaseChangeEquiv D S) (1 ⊗ₜ[R] AdjoinRoot.root D) =
      AdjoinRoot.root (D.map (algebraMap R S)) := by
  rw [torsionBaseChangeEquiv, AlgEquiv.trans_apply, AdjoinRoot.tensorAlgEquiv_root]
  exact (congr_fun (AdjoinRoot.coe_mapAlgEquiv (Algebra.TensorProduct.rid R S S) _ _ _) _).trans
    (AdjoinRoot.map_root _ _ _ _)

@[simp] theorem torsionBaseChangeEquiv_tmul_root (D : Polynomial R) {S : Type*} [CommRing S]
    [Algebra R S] :
    torsionBaseChangeEquiv D S (1 ⊗ₜ[R] AdjoinRoot.root D) =
      AdjoinRoot.root (D.map (algebraMap R S)) :=
  torsionBaseChangeEquiv_def D S

@[simp] theorem torsionBaseChangeEquiv_tmul_of (D : Polynomial R) {S : Type*} [CommRing S]
    [Algebra R S] (r : R) :
    torsionBaseChangeEquiv D S (1 ⊗ₜ[R] AdjoinRoot.of D r) =
      AdjoinRoot.of (D.map (algebraMap R S)) (algebraMap R S r) := by
  rw [torsionBaseChangeEquiv, AlgEquiv.trans_apply, AdjoinRoot.tensorAlgEquiv_of]
  refine (congr_fun (AdjoinRoot.coe_mapAlgEquiv (Algebra.TensorProduct.rid R S S) _ _ _) _).trans
    ?_
  rw [AdjoinRoot.map_of]
  simp [Algebra.algebraMap_eq_smul_one]

end UniversalFunctorAndBaseChange

/-! ### 3. Companion Matrix, Minimal Polynomial, Trace, and Norm Identities -/

section CompanionMatrixTraceNorm

variable {R : Type*} [CommRing R]

/-- Over any commutative ring `R`, `minpoly R (AdjoinRoot.root D) = D` for monic `D`. -/
theorem minpoly_root_of_monic {D : Polynomial R} (hD : D.Monic) :
    minpoly R (AdjoinRoot.root D) = D := by
  refine (minpoly.unique' R (AdjoinRoot.root D) hD (aeval_root_self D) ?_).symm
  intro q hq
  rw [or_iff_not_imp_left]
  intro hq0
  rw [AdjoinRoot.aeval_eq]
  exact AdjoinRoot.mk_ne_zero_of_degree_lt hD hq0 hq

theorem minpolyGen_torsionPowerBasis {D : Polynomial R} (hD : D.Monic) :
    (torsionPowerBasis hD).minpolyGen = D := by
  rw [PowerBasis.minpolyGen_eq, torsionPowerBasis_gen, minpoly_root_of_monic hD]

/-- The `R`-linear endomorphism of `AdjoinRoot D` given by left multiplication by `root D`. -/
def rootMulLeft (D : Polynomial R) : AdjoinRoot D →ₗ[R] AdjoinRoot D :=
  LinearMap.mulLeft R (AdjoinRoot.root D)

theorem rootMulLeft_def (D : Polynomial R) :
    rootMulLeft D = LinearMap.mulLeft R (AdjoinRoot.root D) := rfl

@[simp] theorem rootMulLeft_apply (D : Polynomial R) (x : AdjoinRoot D) :
    rootMulLeft D x = AdjoinRoot.root D * x := rfl

/-- Cayley–Hamilton / torsion annihilation identity `Polynomial.aeval (rootMulLeft D) D = 0`. -/
theorem aeval_rootMulLeft_self (D : Polynomial R) :
    Polynomial.aeval (rootMulLeft D) D = 0 := by
  have h := Polynomial.aeval_algHom_apply (Algebra.lmul R (AdjoinRoot D)) (AdjoinRoot.root D) D
  rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_self, map_zero] at h
  have heq : (Algebra.lmul R (AdjoinRoot D)) (AdjoinRoot.root D) = rootMulLeft D := by
    ext x
    rfl
  rw [heq] at h
  exact h

/-- The `d × d` companion matrix of `AdjoinRoot.root D` in `torsionBasis hD`. -/
def torsionCompanionMatrix {D : Polynomial R} (hD : D.Monic) :
    Matrix (Fin D.natDegree) (Fin D.natDegree) R :=
  Algebra.leftMulMatrix (torsionBasis hD) (AdjoinRoot.root D)

theorem torsionCompanionMatrix_def {D : Polynomial R} (hD : D.Monic) :
    torsionCompanionMatrix hD = Algebra.leftMulMatrix (torsionBasis hD) (AdjoinRoot.root D) := rfl

/-- `torsionCompanionMatrix hD` equals the matrix of `rootMulLeft D` in `torsionBasis hD`. -/
theorem torsionCompanionMatrix_eq_toMatrix_rootMulLeft {D : Polynomial R} (hD : D.Monic) :
    torsionCompanionMatrix hD =
      LinearMap.toMatrix (torsionBasis hD) (torsionBasis hD) (rootMulLeft D) := by
  rw [torsionCompanionMatrix_def, Algebra.leftMulMatrix_apply]
  congr 1

/-- Explicit entry formula for `torsionCompanionMatrix hD`: subdiagonal `1`s and last column
`-D.coeff i`. -/
@[simp] theorem torsionCompanionMatrix_apply {D : Polynomial R} (hD : D.Monic)
    (i j : Fin D.natDegree) :
    torsionCompanionMatrix hD i j =
      if (j : ℕ) + 1 = D.natDegree then -D.coeff (i : ℕ)
      else if (i : ℕ) = (j : ℕ) + 1 then 1 else 0 := by
  have hm : torsionCompanionMatrix hD =
      Matrix.of fun (r c : Fin D.natDegree) ↦
        if (c : ℕ) + 1 = (torsionPowerBasis hD).dim then
          -(torsionPowerBasis hD).minpolyGen.coeff (r : ℕ)
        else if (r : ℕ) = (c : ℕ) + 1 then 1 else 0 :=
    (torsionPowerBasis hD).leftMulMatrix
  have hval := congr_arg (fun M : Matrix (Fin D.natDegree) (Fin D.natDegree) R ↦ M i j) hm
  simpa only [Matrix.of_apply, minpolyGen_torsionPowerBasis hD, torsionPowerBasis_dim] using hval

/-- Characteristic polynomial identity `(torsionCompanionMatrix hD).charpoly = D`. -/
theorem charpoly_torsionCompanionMatrix {D : Polynomial R} (hD : D.Monic) :
    (torsionCompanionMatrix hD).charpoly = D := by
  change (Algebra.leftMulMatrix (torsionPowerBasis hD).basis
    (torsionPowerBasis hD).gen).charpoly = D
  rw [charpoly_leftMulMatrix (torsionPowerBasis hD), torsionPowerBasis_gen,
    minpoly_root_of_monic hD]

/-- Companion matrix determinant `det (torsionCompanionMatrix hD) = (-1)^d * D.coeff 0`. -/
theorem det_torsionCompanionMatrix {D : Polynomial R} (hD : D.Monic) :
    (torsionCompanionMatrix hD).det = (-1) ^ D.natDegree * D.coeff 0 := by
  rw [Matrix.det_eq_sign_charpoly_coeff, Fintype.card_fin, charpoly_torsionCompanionMatrix hD]

/-- Norm-constant-term identity `Algebra.norm R (AdjoinRoot.root D) = (-1)^d * D.coeff 0`. -/
theorem norm_root_of_monic {D : Polynomial R} (hD : D.Monic) :
    Algebra.norm R (AdjoinRoot.root D) = (-1) ^ D.natDegree * D.coeff 0 := by
  have h := Algebra.PowerBasis.norm_gen_eq_coeff_zero_minpoly (torsionPowerBasis hD)
  simpa only [torsionPowerBasis_gen, torsionPowerBasis_dim, minpoly_root_of_monic hD] using h

/-- Linear endomorphism determinant `LinearMap.det (rootMulLeft D) = (-1)^d * D.coeff 0`. -/
theorem det_rootMulLeft_of_monic {D : Polynomial R} (hD : D.Monic) :
    LinearMap.det (rootMulLeft D) = (-1) ^ D.natDegree * D.coeff 0 := by
  rw [← LinearMap.det_toMatrix (torsionBasis hD), ← torsionCompanionMatrix_eq_toMatrix_rootMulLeft,
    det_torsionCompanionMatrix hD]

/-- Companion matrix trace `trace (torsionCompanionMatrix hD) = -D.coeff (D.natDegree - 1)`. -/
theorem trace_torsionCompanionMatrix {D : Polynomial R} (hD : D.Monic)
    (hd : 0 < D.natDegree) :
    Matrix.trace (torsionCompanionMatrix hD) = -D.coeff (D.natDegree - 1) := by
  have hne : Nonempty (Fin D.natDegree) := ⟨⟨0, hd⟩⟩
  rw [Matrix.trace_eq_neg_charpoly_coeff, Fintype.card_fin, charpoly_torsionCompanionMatrix hD]

/-- Algebra trace formula `trace R (AdjoinRoot D) (root D) = -D.coeff (D.natDegree - 1)`. -/
theorem trace_root_of_monic {D : Polynomial R} (hD : D.Monic) (hd : 0 < D.natDegree) :
    Algebra.trace R (AdjoinRoot D) (AdjoinRoot.root D) = -D.coeff (D.natDegree - 1) := by
  rw [Algebra.trace_eq_matrix_trace (torsionBasis hD), ← torsionCompanionMatrix_def,
    trace_torsionCompanionMatrix hD hd]

/-- Reformulation of `trace_root_of_monic` via `Polynomial.nextCoeff`. -/
theorem trace_root_eq_neg_nextCoeff {D : Polynomial R} (hD : D.Monic)
    (hd : 0 < D.natDegree) :
    Algebra.trace R (AdjoinRoot D) (AdjoinRoot.root D) = -D.nextCoeff := by
  rw [trace_root_of_monic hD hd, Polynomial.nextCoeff_of_natDegree_pos hd]

/-! #### Pure Eisenstein, Lubin–Tate Torsion, and Primitive Lubin–Tate Division Polynomials -/

/-- Pure Eisenstein polynomial `X ^ d + C π` over a commutative ring `R`. -/
def pureEisensteinPoly (π : R) (d : ℕ) : Polynomial R := X ^ d + C π

theorem pureEisensteinPoly_def (π : R) (d : ℕ) : pureEisensteinPoly π d = X ^ d + C π := rfl

@[simp] theorem coeff_pureEisensteinPoly (π : R) (d k : ℕ) :
    (pureEisensteinPoly π d).coeff k =
      (if k = d then 1 else 0) + (if k = 0 then π else 0) := by
  rw [pureEisensteinPoly_def, coeff_add, coeff_X_pow, coeff_C]

theorem coeff_zero_pureEisensteinPoly (π : R) {d : ℕ} (hd : 0 < d) :
    (pureEisensteinPoly π d).coeff 0 = π := by
  have hne : (0 : ℕ) ≠ d := Nat.ne_of_lt hd
  simp only [coeff_pureEisensteinPoly, hne, ↓reduceIte, zero_add]

/-- For `0 < d`, `pureEisensteinPoly π d = X ^ d + C π` is monic over any commutative ring `R`. -/
theorem monic_pureEisensteinPoly (π : R) {d : ℕ} (hd : 0 < d) :
    (pureEisensteinPoly π d).Monic := by
  nontriviality R
  rw [pureEisensteinPoly_def]
  refine (monic_X_pow d).add_of_left ?_
  calc
    (C π).degree ≤ 0 := degree_C_le
    _ < (d : WithBot ℕ) := WithBot.coe_lt_coe.mpr hd
    _ = (X ^ d : Polynomial R).degree := (degree_X_pow d).symm

/-- Over `[Nontrivial R]`, `(pureEisensteinPoly π d).natDegree = d` whenever `0 < d`. -/
theorem natDegree_pureEisensteinPoly [Nontrivial R] (π : R) {d : ℕ} (hd : 0 < d) :
    (pureEisensteinPoly π d).natDegree = d := by
  rw [pureEisensteinPoly_def, Polynomial.natDegree_add_eq_left_of_natDegree_lt]
  · exact Polynomial.natDegree_X_pow d
  · rw [Polynomial.natDegree_C, Polynomial.natDegree_X_pow]
    exact hd

/-- Over `R` and `0 < d`, `norm R (root (pureEisensteinPoly π d)) = (-1)^d * π`. -/
theorem norm_root_pureEisensteinPoly (π : R) {d : ℕ} (hd : 0 < d) :
    Algebra.norm R (AdjoinRoot.root (pureEisensteinPoly π d)) = (-1) ^ d * π := by
  nontriviality R
  have hm := monic_pureEisensteinPoly π hd
  rw [norm_root_of_monic hm, natDegree_pureEisensteinPoly π hd, coeff_zero_pureEisensteinPoly π hd]

/-- When `2 ≤ d`, the algebra trace of `AdjoinRoot.root (pureEisensteinPoly π d)` vanishes. -/
theorem trace_root_pureEisensteinPoly_of_two_le (π : R) {d : ℕ} (hd : 2 ≤ d) :
    Algebra.trace R (AdjoinRoot (pureEisensteinPoly π d))
      (AdjoinRoot.root (pureEisensteinPoly π d)) = 0 := by
  nontriviality R
  have hd0 : 0 < d := by omega
  have hm := monic_pureEisensteinPoly π hd0
  have hdeg : (pureEisensteinPoly π d).natDegree = d := natDegree_pureEisensteinPoly π hd0
  rw [trace_root_of_monic hm (by omega), hdeg, coeff_pureEisensteinPoly]
  have hne1 : d - 1 ≠ d := by omega
  have hne0 : d - 1 ≠ 0 := by omega
  simp only [hne1, hne0, ↓reduceIte, add_zero, neg_zero]

/-- Full height-`n` Lubin–Tate $\pi$-torsion polynomial `X ^ (q ^ n) + C π * X`. -/
def lubinTateTorsionPoly (π : R) (q n : ℕ) : Polynomial R := X ^ (q ^ n) + C π * X

theorem lubinTateTorsionPoly_def (π : R) (q n : ℕ) :
    lubinTateTorsionPoly π q n = X ^ (q ^ n) + C π * X := rfl

@[simp] theorem coeff_lubinTateTorsionPoly (π : R) (q n k : ℕ) :
    (lubinTateTorsionPoly π q n).coeff k =
      (if k = q ^ n then 1 else 0) + (if k = 1 then π else 0) := by
  rw [lubinTateTorsionPoly_def, coeff_add, coeff_X_pow, coeff_C_mul, coeff_X]
  congr 1
  by_cases hk : k = 1
  · subst hk
    simp
  · have hk' : 1 ≠ k := fun h ↦ hk h.symm
    simp [hk, hk']

/-- `0 : S` is a torsion point of `lubinTateTorsionPoly π q n` whenever `0 < q`. -/
@[simp] theorem aeval_zero_lubinTateTorsionPoly {S : Type*} [CommRing S] [Algebra R S]
    (π : R) {q : ℕ} (hq : 0 < q) (n : ℕ) :
    Polynomial.aeval (0 : S) (lubinTateTorsionPoly π q n) = 0 := by
  have hpow : q ^ n ≠ 0 := Nat.pos_iff_ne_zero.mp (Nat.pow_pos hq)
  rw [lubinTateTorsionPoly_def, map_add, map_pow, aeval_X, zero_pow hpow, map_mul, aeval_X,
    mul_zero, add_zero]

private lemma two_le_pow_of_two_le {q n : ℕ} (hq : 2 ≤ q) (hn : 0 < n) : 2 ≤ q ^ n := by
  calc
    2 = 2 ^ 1 := (pow_one 2).symm
    _ ≤ q ^ 1 := Nat.pow_le_pow_left hq 1
    _ ≤ q ^ n := Nat.pow_le_pow_right (by omega) hn

theorem coeff_zero_lubinTateTorsionPoly (π : R) {q n : ℕ} (hq : 2 ≤ q) (hn : 0 < n) :
    (lubinTateTorsionPoly π q n).coeff 0 = 0 := by
  have h2 : 2 ≤ q ^ n := two_le_pow_of_two_le hq hn
  have hne : (0 : ℕ) ≠ q ^ n := by omega
  have h01 : (0 : ℕ) ≠ 1 := Nat.zero_ne_one
  simp only [coeff_lubinTateTorsionPoly, hne, h01, ↓reduceIte, add_zero]

/-- For `2 ≤ q` and `0 < n`, `lubinTateTorsionPoly π q n` is monic over any commutative ring `R`. -/
theorem monic_lubinTateTorsionPoly (π : R) {q n : ℕ} (hq : 2 ≤ q) (hn : 0 < n) :
    (lubinTateTorsionPoly π q n).Monic := by
  nontriviality R
  have h2 : 1 < q ^ n := lt_of_lt_of_le Nat.one_lt_two (two_le_pow_of_two_le hq hn)
  rw [lubinTateTorsionPoly_def]
  refine (monic_X_pow (q ^ n)).add_of_left ?_
  calc
    (C π * X).degree ≤ 1 := by compute_degree
    _ = ((1 : ℕ) : WithBot ℕ) := rfl
    _ < ((q ^ n : ℕ) : WithBot ℕ) := WithBot.coe_lt_coe.mpr h2
    _ = (X ^ (q ^ n) : Polynomial R).degree := (degree_X_pow (q ^ n)).symm

/-- Over `[Nontrivial R]`, `(lubinTateTorsionPoly π q n).natDegree = q ^ n` (`2 ≤ q, 0 < n`). -/
theorem natDegree_lubinTateTorsionPoly [Nontrivial R] (π : R) {q n : ℕ}
    (hq : 2 ≤ q) (hn : 0 < n) :
    (lubinTateTorsionPoly π q n).natDegree = q ^ n := by
  have h2 : 1 < q ^ n := lt_of_lt_of_le Nat.one_lt_two (two_le_pow_of_two_le hq hn)
  rw [lubinTateTorsionPoly_def, Polynomial.natDegree_add_eq_left_of_natDegree_lt]
  · exact Polynomial.natDegree_X_pow (q ^ n)
  · rw [Polynomial.natDegree_X_pow]
    have hle : (C π * X).natDegree ≤ (C π).natDegree + (X : Polynomial R).natDegree :=
      Polynomial.natDegree_mul_le
    rw [Polynomial.natDegree_C, Polynomial.natDegree_X, zero_add] at hle
    exact lt_of_le_of_lt hle h2

/-- Over `[Nontrivial R]`, `AdjoinRoot (lubinTateTorsionPoly π q n)` has `R`-rank `q ^ n`. -/
theorem finrank_lubinTateTorsionPoly [Nontrivial R] (π : R) {q n : ℕ}
    (hq : 2 ≤ q) (hn : 0 < n) :
    Module.finrank R (AdjoinRoot (lubinTateTorsionPoly π q n)) = q ^ n := by
  rw [finrank_adjoinRoot_of_monic (monic_lubinTateTorsionPoly π hq hn),
    natDegree_lubinTateTorsionPoly π hq hn]

/-- Since `0` is a torsion root, the norm of the full Lubin–Tate generator vanishes. -/
theorem norm_root_lubinTateTorsionPoly (π : R) {q n : ℕ} (hq : 2 ≤ q) (hn : 0 < n) :
    Algebra.norm R (AdjoinRoot.root (lubinTateTorsionPoly π q n)) = 0 := by
  rw [norm_root_of_monic (monic_lubinTateTorsionPoly π hq hn),
    coeff_zero_lubinTateTorsionPoly π hq hn, mul_zero]

/-- Primitive Lubin–Tate $\pi$-division polynomial `X ^ (q ^ n - 1) + C π`. -/
def primitiveLubinTatePoly (π : R) (q n : ℕ) : Polynomial R := X ^ (q ^ n - 1) + C π

theorem primitiveLubinTatePoly_def (π : R) (q n : ℕ) :
    primitiveLubinTatePoly π q n = X ^ (q ^ n - 1) + C π := rfl

@[simp] theorem coeff_primitiveLubinTatePoly (π : R) (q n k : ℕ) :
    (primitiveLubinTatePoly π q n).coeff k =
      (if k = q ^ n - 1 then 1 else 0) + (if k = 0 then π else 0) := by
  rw [primitiveLubinTatePoly_def, coeff_add, coeff_X_pow, coeff_C]

/-- Exact factorization `X ^ (q ^ n) + C π * X = X * (X ^ (q ^ n - 1) + C π)` whenever `0 < q`. -/
theorem lubinTateTorsionPoly_eq_X_mul_primitive (π : R) {q : ℕ} (hq : 0 < q) (n : ℕ) :
    lubinTateTorsionPoly π q n = X * primitiveLubinTatePoly π q n := by
  have hpos : 1 ≤ q ^ n := Nat.pow_pos hq
  rw [lubinTateTorsionPoly_def, primitiveLubinTatePoly_def, mul_add, ← pow_succ',
    Nat.sub_add_cancel hpos, mul_comm X (C π)]

/-- `primitiveLubinTatePoly π q n` divides `lubinTateTorsionPoly π q n` whenever `0 < q`. -/
theorem primitiveLubinTatePoly_dvd_lubinTateTorsionPoly (π : R) {q : ℕ} (hq : 0 < q) (n : ℕ) :
    primitiveLubinTatePoly π q n ∣ lubinTateTorsionPoly π q n :=
  ⟨X, by rw [lubinTateTorsionPoly_eq_X_mul_primitive π hq n, mul_comm]⟩

/-- Surjective closed-subscheme projection from full $\pi$-torsion onto primitive $\pi$-division. -/
def primitiveTorsionQuotientHom (π : R) {q : ℕ} (hq : 0 < q) (n : ℕ) :
    AdjoinRoot (lubinTateTorsionPoly π q n) →ₐ[R]
      AdjoinRoot (primitiveLubinTatePoly π q n) :=
  torsionDivProj (primitiveLubinTatePoly_dvd_lubinTateTorsionPoly π hq n)

theorem primitiveTorsionQuotientHom_def (π : R) {q : ℕ} (hq : 0 < q) (n : ℕ) :
    primitiveTorsionQuotientHom π hq n =
      torsionDivProj (primitiveLubinTatePoly_dvd_lubinTateTorsionPoly π hq n) := rfl

@[simp] theorem primitiveTorsionQuotientHom_root (π : R) {q : ℕ} (hq : 0 < q) (n : ℕ) :
    primitiveTorsionQuotientHom π hq n (AdjoinRoot.root (lubinTateTorsionPoly π q n)) =
      AdjoinRoot.root (primitiveLubinTatePoly π q n) := torsionDivProj_root _

theorem primitiveLubinTatePoly_eq_pureEisensteinPoly (π : R) (q n : ℕ) :
    primitiveLubinTatePoly π q n = pureEisensteinPoly π (q ^ n - 1) := rfl

/-- For `2 ≤ q` and `0 < n`, `primitiveLubinTatePoly π q n` is monic over `R`. -/
theorem monic_primitiveLubinTatePoly (π : R) {q n : ℕ} (hq : 2 ≤ q) (hn : 0 < n) :
    (primitiveLubinTatePoly π q n).Monic := by
  have h2 : 2 ≤ q ^ n := two_le_pow_of_two_le hq hn
  exact monic_pureEisensteinPoly π (by omega)

/-- Over `[Nontrivial R]`, `(primitiveLubinTatePoly π q n).natDegree = q ^ n - 1`. -/
theorem natDegree_primitiveLubinTatePoly [Nontrivial R] (π : R) {q n : ℕ}
    (hq : 2 ≤ q) (hn : 0 < n) :
    (primitiveLubinTatePoly π q n).natDegree = q ^ n - 1 := by
  have h2 : 2 ≤ q ^ n := two_le_pow_of_two_le hq hn
  exact natDegree_pureEisensteinPoly π (by omega)

/-- Over `[Nontrivial R]`, `AdjoinRoot (primitiveLubinTatePoly π q n)` has rank `q ^ n - 1`. -/
theorem finrank_primitiveLubinTatePoly [Nontrivial R] (π : R) {q n : ℕ}
    (hq : 2 ≤ q) (hn : 0 < n) :
    Module.finrank R (AdjoinRoot (primitiveLubinTatePoly π q n)) = q ^ n - 1 := by
  rw [finrank_adjoinRoot_of_monic (monic_primitiveLubinTatePoly π hq hn),
    natDegree_primitiveLubinTatePoly π hq hn]

theorem coeff_zero_primitiveLubinTatePoly (π : R) {q n : ℕ} (hq : 2 ≤ q) (hn : 0 < n) :
    (primitiveLubinTatePoly π q n).coeff 0 = π := by
  have h2 : 2 ≤ q ^ n := two_le_pow_of_two_le hq hn
  exact coeff_zero_pureEisensteinPoly π (by omega)

/-- Norm of the primitive $\pi$-division generator: `(-1) ^ (q ^ n - 1) * π`. -/
theorem norm_root_primitiveLubinTatePoly (π : R) {q n : ℕ} (hq : 2 ≤ q) (hn : 0 < n) :
    Algebra.norm R (AdjoinRoot.root (primitiveLubinTatePoly π q n)) =
      (-1) ^ (q ^ n - 1) * π := by
  have h2 : 2 ≤ q ^ n := two_le_pow_of_two_le hq hn
  exact norm_root_pureEisensteinPoly π (by omega)

/-- When `Odd q` (`2 ≤ q`, `0 < n`), `q ^ n - 1` is even and the primitive root norm equals `π`. -/
theorem norm_root_primitiveLubinTatePoly_of_odd (π : R) {q n : ℕ} (hodd : Odd q)
    (hq : 2 ≤ q) (hn : 0 < n) :
    Algebra.norm R (AdjoinRoot.root (primitiveLubinTatePoly π q n)) = π := by
  rw [norm_root_primitiveLubinTatePoly π hq hn]
  rcases Odd.pow hodd (n := n) with ⟨m, hm⟩
  have hsub : q ^ n - 1 = 2 * m := by omega
  rw [hsub, pow_mul, neg_one_sq, one_pow, one_mul]

end CompanionMatrixTraceNorm

/-! ### 4. Distinguished Weierstrass Polynomials, Producers, Witnesses, and Monicity Sharpness -/

section DistinguishedWeierstrassAndSharpness

/-- `D : Polynomial R` is a *distinguished Weierstrass polynomial* of degree `d` relative to
`I : Ideal R` if `D` is monic of `natDegree = d` and `∀ k < d, D.coeff k ∈ I`. -/
def IsDistinguishedWeierstrass {R : Type*} [CommRing R]
    (I : Ideal R) (d : ℕ) (D : Polynomial R) : Prop :=
  D.Monic ∧ D.natDegree = d ∧ ∀ k < d, D.coeff k ∈ I

theorem isDistinguishedWeierstrass_def {R : Type*} [CommRing R]
    (I : Ideal R) (d : ℕ) (D : Polynomial R) :
    IsDistinguishedWeierstrass I d D =
      (D.Monic ∧ D.natDegree = d ∧ ∀ k < d, D.coeff k ∈ I) := rfl

@[simp] theorem isDistinguishedWeierstrass_iff {R : Type*} [CommRing R]
    (I : Ideal R) (d : ℕ) (D : Polynomial R) :
    IsDistinguishedWeierstrass I d D ↔
      D.Monic ∧ D.natDegree = d ∧ ∀ k < d, D.coeff k ∈ I := Iff.rfl

namespace IsDistinguishedWeierstrass

variable {R : Type*} [CommRing R] {I : Ideal R} {d : ℕ} {D : Polynomial R}

theorem monic (h : IsDistinguishedWeierstrass I d D) : D.Monic := h.1

theorem natDegree_eq (h : IsDistinguishedWeierstrass I d D) : D.natDegree = d := h.2.1

theorem coeff_mem (h : IsDistinguishedWeierstrass I d D) {k : ℕ} (hk : k < d) :
    D.coeff k ∈ I := h.2.2 k hk

/-- Every distinguished Weierstrass polynomial modulo `I` reduces in `(R ⧸ I)[X]` to `X ^ d`. -/
theorem map_mk_eq_X_pow (h : IsDistinguishedWeierstrass I d D) :
    D.map (Ideal.Quotient.mk I) = X ^ d := by
  ext k
  rw [Polynomial.coeff_map, Polynomial.coeff_X_pow]
  rcases lt_trichotomy k d with hlt | rfl | hgt
  · have hzero : Ideal.Quotient.mk I (D.coeff k) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (h.coeff_mem hlt)
    simp only [Nat.ne_of_lt hlt, ↓reduceIte, hzero]
  · have hlead : D.coeff k = 1 := by
      rw [← h.natDegree_eq]
      exact h.monic.leadingCoeff
    simp only [↓reduceIte, hlead, map_one]
  · have hlt_deg : D.natDegree < k := by
      rw [h.natDegree_eq]
      exact hgt
    have hzero : D.coeff k = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt hlt_deg
    simp only [Nat.ne_of_gt hgt, ↓reduceIte, hzero, map_zero]

/-- In the special fiber `AdjoinRoot (D.map (Ideal.Quotient.mk I))`, `(root _) ^ d = 0`. -/
theorem specialFiber_root_pow_eq_zero (h : IsDistinguishedWeierstrass I d D) :
    AdjoinRoot.root (D.map (Ideal.Quotient.mk I)) ^ d = 0 := by
  have hx : Polynomial.aeval (AdjoinRoot.root (D.map (Ideal.Quotient.mk I)))
      (X ^ d : Polynomial (R ⧸ I)) = 0 := by
    rw [← h.map_mk_eq_X_pow]
    exact aeval_root_self _
  simpa only [map_pow, aeval_X] using hx

/-- The canonical generator of the special fiber `AdjoinRoot (D.map (Ideal.Quotient.mk I))` is
nilpotent. -/
theorem isNilpotent_specialFiber_root (h : IsDistinguishedWeierstrass I d D) :
    IsNilpotent (AdjoinRoot.root (D.map (Ideal.Quotient.mk I))) :=
  ⟨d, h.specialFiber_root_pow_eq_zero⟩

/-- Distinguished Weierstrass polynomials are closed under multiplication (`d₁ + d₂`). -/
theorem mul {d₁ d₂ : ℕ} {D₁ D₂ : Polynomial R}
    (h₁ : IsDistinguishedWeierstrass I d₁ D₁) (h₂ : IsDistinguishedWeierstrass I d₂ D₂) :
    IsDistinguishedWeierstrass I (d₁ + d₂) (D₁ * D₂) := by
  refine ⟨h₁.monic.mul h₂.monic, ?_, ?_⟩
  · rw [h₁.monic.natDegree_mul h₂.monic, h₁.natDegree_eq, h₂.natDegree_eq]
  · intro k hk
    rw [← Ideal.Quotient.eq_zero_iff_mem, ← Polynomial.coeff_map, Polynomial.map_mul,
      h₁.map_mk_eq_X_pow, h₂.map_mk_eq_X_pow, ← pow_add, Polynomial.coeff_X_pow]
    simp only [Nat.ne_of_lt hk, ↓reduceIte]

/-- Base change of a distinguished Weierstrass polynomial along `φ : R →+* S` when `I.map φ ≤ J`. -/
theorem baseChange {S : Type*} [CommRing S] [Nontrivial S] (φ : R →+* S) {J : Ideal S}
    (hIJ : I.map φ ≤ J) (h : IsDistinguishedWeierstrass I d D) :
    IsDistinguishedWeierstrass J d (D.map φ) := by
  refine ⟨h.monic.map φ, ?_, ?_⟩
  · rw [h.monic.natDegree_map φ, h.natDegree_eq]
  · intro k hk
    rw [Polynomial.coeff_map]
    exact hIJ (Ideal.mem_map_of_mem φ (h.coeff_mem hk))

end IsDistinguishedWeierstrass

/-- Producer 1: `pureEisensteinPoly π d = X ^ d + C π` is distinguished Weierstrass for `π ∈ I`. -/
theorem isDistinguishedWeierstrass_pureEisensteinPoly {R : Type*} [CommRing R] [Nontrivial R]
    {I : Ideal R} {π : R} (hπ : π ∈ I) {d : ℕ} (hd : 0 < d) :
    IsDistinguishedWeierstrass I d (pureEisensteinPoly π d) := by
  refine ⟨monic_pureEisensteinPoly π hd, natDegree_pureEisensteinPoly π hd, ?_⟩
  intro k hk
  rw [coeff_pureEisensteinPoly]
  simp only [Nat.ne_of_lt hk, ↓reduceIte, zero_add]
  split_ifs with hk0
  · exact hπ
  · exact I.zero_mem

/-- Producer 2: `lubinTateTorsionPoly π q n` is distinguished Weierstrass for `π ∈ I`. -/
theorem isDistinguishedWeierstrass_lubinTateTorsionPoly {R : Type*} [CommRing R] [Nontrivial R]
    {I : Ideal R} {π : R} (hπ : π ∈ I) {q n : ℕ} (hq : 2 ≤ q) (hn : 0 < n) :
    IsDistinguishedWeierstrass I (q ^ n) (lubinTateTorsionPoly π q n) := by
  refine ⟨monic_lubinTateTorsionPoly π hq hn, natDegree_lubinTateTorsionPoly π hq hn, ?_⟩
  intro k hk
  rw [coeff_lubinTateTorsionPoly]
  simp only [Nat.ne_of_lt hk, ↓reduceIte, zero_add]
  split_ifs with hk1
  · exact hπ
  · exact I.zero_mem

/-- Producer 3: `primitiveLubinTatePoly π q n` is distinguished Weierstrass for `π ∈ I`. -/
theorem isDistinguishedWeierstrass_primitiveLubinTatePoly {R : Type*} [CommRing R] [Nontrivial R]
    {I : Ideal R} {π : R} (hπ : π ∈ I) {q n : ℕ} (hq : 2 ≤ q) (hn : 0 < n) :
    IsDistinguishedWeierstrass I (q ^ n - 1) (primitiveLubinTatePoly π q n) := by
  have h2 : 2 ≤ q ^ n := two_le_pow_of_two_le hq hn
  exact isDistinguishedWeierstrass_pureEisensteinPoly hπ (by omega)

/-! #### Concrete Arithmetic Witnesses over `ℤ` at `p = 3`, Height `n = 2` -/

/-- Full Lubin–Tate $3$-torsion polynomial `X ^ 9 + C 3 * X` over `ℤ` (`p = 3, n = 2`). -/
def intLubinTateFull3_2 : Polynomial ℤ := lubinTateTorsionPoly 3 3 2

theorem intLubinTateFull3_2_def : intLubinTateFull3_2 = lubinTateTorsionPoly 3 3 2 := rfl

@[simp] theorem intLubinTateFull3_2_eq : intLubinTateFull3_2 = X ^ 9 + C 3 * X := by
  rw [intLubinTateFull3_2_def, lubinTateTorsionPoly_def]
  norm_num

/-- Primitive Lubin–Tate $3$-division polynomial `X ^ 8 + C 3` over `ℤ` (`p = 3, n = 2`). -/
def intLubinTatePrim3_2 : Polynomial ℤ := primitiveLubinTatePoly 3 3 2

theorem intLubinTatePrim3_2_def : intLubinTatePrim3_2 = primitiveLubinTatePoly 3 3 2 := rfl

@[simp] theorem intLubinTatePrim3_2_eq : intLubinTatePrim3_2 = X ^ 8 + C 3 := by
  rw [intLubinTatePrim3_2_def, primitiveLubinTatePoly_def]
  norm_num

/-- Arithmetic witness properties of `ℤ[X] / (X ^ 9 + 3 X)` (rank `9`, flat over `ℤ`, norm `0`). -/
theorem intLubinTateFull3_2_properties :
    IsDistinguishedWeierstrass (Ideal.span {(3 : ℤ)}) 9 intLubinTateFull3_2 ∧
      Module.Flat ℤ (AdjoinRoot intLubinTateFull3_2) ∧
      Module.finrank ℤ (AdjoinRoot intLubinTateFull3_2) = 9 ∧
      Algebra.norm ℤ (AdjoinRoot.root intLubinTateFull3_2) = 0 := by
  have hmem : (3 : ℤ) ∈ Ideal.span {(3 : ℤ)} := Ideal.subset_span rfl
  have hdw : IsDistinguishedWeierstrass (Ideal.span {(3 : ℤ)}) (3 ^ 2) intLubinTateFull3_2 :=
    isDistinguishedWeierstrass_lubinTateTorsionPoly hmem (by norm_num) (by norm_num)
  have h9 : 3 ^ 2 = 9 := by norm_num
  refine ⟨h9 ▸ hdw, moduleFlat_of_monic hdw.monic, ?_, ?_⟩
  · rw [intLubinTateFull3_2_def, finrank_lubinTateTorsionPoly 3 (by norm_num) (by norm_num), h9]
  · rw [intLubinTateFull3_2_def]
    exact norm_root_lubinTateTorsionPoly 3 (by norm_num) (by norm_num)

/-- Arithmetic witness properties of `ℤ[X] / (X ^ 8 + 3)` (rank `3^2 - 1 = 8`, norm `3`). -/
theorem intLubinTatePrim3_2_properties :
    IsDistinguishedWeierstrass (Ideal.span {(3 : ℤ)}) 8 intLubinTatePrim3_2 ∧
      Module.Flat ℤ (AdjoinRoot intLubinTatePrim3_2) ∧
      Module.finrank ℤ (AdjoinRoot intLubinTatePrim3_2) = 8 ∧
      Algebra.norm ℤ (AdjoinRoot.root intLubinTatePrim3_2) = 3 ∧
      Module.finrank (ZMod 3)
        (AdjoinRoot (intLubinTatePrim3_2.map (Int.castRingHom (ZMod 3)))) = 8 := by
  have hmem : (3 : ℤ) ∈ Ideal.span {(3 : ℤ)} := Ideal.subset_span rfl
  have hdw : IsDistinguishedWeierstrass (Ideal.span {(3 : ℤ)}) (3 ^ 2 - 1) intLubinTatePrim3_2 :=
    isDistinguishedWeierstrass_primitiveLubinTatePoly hmem (by norm_num) (by norm_num)
  have h8 : 3 ^ 2 - 1 = 8 := by norm_num
  refine ⟨h8 ▸ hdw, moduleFlat_of_monic hdw.monic, ?_, ?_, ?_⟩
  · rw [intLubinTatePrim3_2_def, finrank_primitiveLubinTatePoly 3 (by norm_num) (by norm_num), h8]
  · rw [intLubinTatePrim3_2_def]
    exact norm_root_primitiveLubinTatePoly_of_odd 3 ⟨1, by ring⟩ (by norm_num) (by norm_num)
  · rw [finrank_map_of_monic (Int.castRingHom (ZMod 3)) hdw.monic, hdw.natDegree_eq, h8]

/-! #### Sharpness of Monicity / Unit Leading Coefficient over `R = ZMod 6` -/

/-- Non-monic polynomial `D(X) = 2 X - 2` over `ZMod 6`. -/
def nonMonicZMod6Poly : Polynomial (ZMod 6) := C 2 * X - C 2

theorem nonMonicZMod6Poly_def : nonMonicZMod6Poly = C 2 * X - C 2 := rfl

@[simp] theorem coeff_zero_nonMonicZMod6Poly : nonMonicZMod6Poly.coeff 0 = -2 := by
  simp [nonMonicZMod6Poly_def]

@[simp] theorem coeff_one_nonMonicZMod6Poly : nonMonicZMod6Poly.coeff 1 = 2 := by
  simp [nonMonicZMod6Poly_def]

/-- `nonMonicZMod6Poly` is not monic over `ZMod 6`. -/
theorem not_monic_nonMonicZMod6Poly : ¬ nonMonicZMod6Poly.Monic := by
  intro hm
  have hdeg : nonMonicZMod6Poly.natDegree ≤ 1 := by
    rw [nonMonicZMod6Poly_def]
    compute_degree!
  have hlc := hm.leadingCoeff
  rw [Polynomial.leadingCoeff] at hlc
  interval_cases nonMonicZMod6Poly.natDegree
  · rw [coeff_zero_nonMonicZMod6Poly] at hlc
    revert hlc
    decide
  · rw [coeff_one_nonMonicZMod6Poly] at hlc
    revert hlc
    decide

/-- Under `ZMod 6 →+* ZMod 2`, `nonMonicZMod6Poly` collapses to `0 : (ZMod 2)[X]`. -/
theorem map_zmod2_nonMonicZMod6Poly :
    nonMonicZMod6Poly.map (ZMod.castHom (by norm_num : 2 ∣ 6) (ZMod 2)) = 0 := by
  have h2 : (ZMod.cast (2 : ZMod 6) : ZMod 2) = 0 := by decide
  simp only [nonMonicZMod6Poly_def, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_C,
    Polynomial.map_X, ZMod.castHom_apply, h2, C_0, zero_mul, sub_self]

/-- At `ZMod 2`, `AdjoinRoot (nonMonicZMod6Poly.map ...)` is not module-finite over `ZMod 2`. -/
theorem not_moduleFinite_zmod2_fiber_nonMonicZMod6Poly :
    ¬ Module.Finite (ZMod 2)
      (AdjoinRoot (nonMonicZMod6Poly.map (ZMod.castHom (by norm_num : 2 ∣ 6) (ZMod 2)))) := by
  intro hfin
  let e1 :
      AdjoinRoot (nonMonicZMod6Poly.map (ZMod.castHom (by norm_num : 2 ∣ 6) (ZMod 2)))
        ≃ₐ[ZMod 2] AdjoinRoot (0 : Polynomial (ZMod 2)) :=
    AdjoinRoot.algEquivOfEq (ZMod 2) _ 0 map_zmod2_nonMonicZMod6Poly
  let e2 : AdjoinRoot (0 : Polynomial (ZMod 2)) ≃ₗ[ZMod 2] Polynomial (ZMod 2) :=
    (Submodule.quotEquivOfEqBot
      (Ideal.span {(0 : Polynomial (ZMod 2))}) (by simp)).restrictScalars (ZMod 2)
  exact Polynomial.not_finite (Module.Finite.equiv (e1.toLinearEquiv.trans e2))

/-- At `ZMod 2`, `AdjoinRoot (nonMonicZMod6Poly.map ...)` is infinite. -/
theorem infinite_zmod2_fiber_nonMonicZMod6Poly :
    Infinite
      (AdjoinRoot (nonMonicZMod6Poly.map (ZMod.castHom (by norm_num : 2 ∣ 6) (ZMod 2)))) := by
  let e1 :
      AdjoinRoot (nonMonicZMod6Poly.map (ZMod.castHom (by norm_num : 2 ∣ 6) (ZMod 2)))
        ≃ₐ[ZMod 2] AdjoinRoot (0 : Polynomial (ZMod 2)) :=
    AdjoinRoot.algEquivOfEq (ZMod 2) _ 0 map_zmod2_nonMonicZMod6Poly
  let e2 : AdjoinRoot (0 : Polynomial (ZMod 2)) ≃ₗ[ZMod 2] Polynomial (ZMod 2) :=
    (Submodule.quotEquivOfEqBot
      (Ideal.span {(0 : Polynomial (ZMod 2))}) (by simp)).restrictScalars (ZMod 2)
  have hinf : Infinite (Polynomial (ZMod 2)) := Polynomial.infinite
  exact Infinite.of_injective (e1.toLinearEquiv.trans e2).symm
    (e1.toLinearEquiv.trans e2).symm.injective

/-- Under `ZMod 6 →+* ZMod 3`, `nonMonicZMod6Poly` is associated in `(ZMod 3)[X]` to `X - C 1`. -/
theorem associated_zmod3_fiber_nonMonicZMod6Poly :
    Associated (nonMonicZMod6Poly.map (ZMod.castHom (by norm_num : 3 ∣ 6) (ZMod 3)))
      (X - C 1 : Polynomial (ZMod 3)) := by
  have h2 : (ZMod.cast (2 : ZMod 6) : ZMod 3) = 2 := by decide
  have hmap :
      nonMonicZMod6Poly.map (ZMod.castHom (by norm_num : 3 ∣ 6) (ZMod 3)) =
        (X - C 1 : Polynomial (ZMod 3)) * C (2 : ZMod 3) := by
    simp only [nonMonicZMod6Poly_def, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_C,
      Polynomial.map_X, ZMod.castHom_apply, h2, map_one]
    ring
  have h22 : (2 : ZMod 3) * 2 = 1 := by decide
  let u : (Polynomial (ZMod 3))ˣ :=
    { val := C (2 : ZMod 3)
      inv := C (2 : ZMod 3)
      val_inv := by rw [← Polynomial.C_mul, h22, Polynomial.C_1]
      inv_val := by rw [← Polynomial.C_mul, h22, Polynomial.C_1] }
  refine ⟨u, ?_⟩
  change (nonMonicZMod6Poly.map (ZMod.castHom (by norm_num : 3 ∣ 6) (ZMod 3))) * C 2 = X - C 1
  rw [hmap, mul_assoc, ← Polynomial.C_mul, h22, Polynomial.C_1, mul_one]

/-- At `ZMod 3`, `AdjoinRoot (nonMonicZMod6Poly.map ...)` is module-finite over `ZMod 3`. -/
theorem moduleFinite_zmod3_fiber_nonMonicZMod6Poly :
    Module.Finite (ZMod 3)
      (AdjoinRoot (nonMonicZMod6Poly.map (ZMod.castHom (by norm_num : 3 ∣ 6) (ZMod 3)))) := by
  let e := AdjoinRoot.algEquivOfAssociated (ZMod 3) _ (X - C 1 : Polynomial (ZMod 3))
    associated_zmod3_fiber_nonMonicZMod6Poly
  have hm : (X - C 1 : Polynomial (ZMod 3)).Monic := Polynomial.monic_X_sub_C 1
  have hfin : Module.Finite (ZMod 3) (AdjoinRoot (X - C 1 : Polynomial (ZMod 3))) :=
    moduleFinite_of_monic hm
  exact Module.Finite.equiv e.symm.toLinearEquiv

/-- At `ZMod 3`, `AdjoinRoot (nonMonicZMod6Poly.map ...)` has exact `ZMod 3`-rank `1`. -/
theorem finrank_zmod3_fiber_nonMonicZMod6Poly :
    Module.finrank (ZMod 3)
      (AdjoinRoot (nonMonicZMod6Poly.map (ZMod.castHom (by norm_num : 3 ∣ 6) (ZMod 3)))) = 1 := by
  let e := AdjoinRoot.algEquivOfAssociated (ZMod 3) _ (X - C 1 : Polynomial (ZMod 3))
    associated_zmod3_fiber_nonMonicZMod6Poly
  rw [LinearEquiv.finrank_eq e.toLinearEquiv]
  have hm : (X - C 1 : Polynomial (ZMod 3)).Monic := Polynomial.monic_X_sub_C 1
  rw [finrank_adjoinRoot_of_monic hm]
  exact Polynomial.natDegree_X_sub_C 1

/-- `AdjoinRoot nonMonicZMod6Poly` is infinite because it surjects onto the `ZMod 2` fiber. -/
theorem infinite_adjoinRoot_nonMonicZMod6Poly :
    Infinite (AdjoinRoot nonMonicZMod6Poly) := by
  let φ : ZMod 6 →+* ZMod 2 := ZMod.castHom (by norm_num : 2 ∣ 6) (ZMod 2)
  let ψ : AdjoinRoot nonMonicZMod6Poly →+* AdjoinRoot (nonMonicZMod6Poly.map φ) :=
    AdjoinRoot.map φ nonMonicZMod6Poly (nonMonicZMod6Poly.map φ) dvd_rfl
  have hφ : Function.Surjective φ := ZMod.ringHom_surjective φ
  have hψ : Function.Surjective ψ := by
    intro y
    refine AdjoinRoot.induction_on (nonMonicZMod6Poly.map φ) y ?_
    intro q
    obtain ⟨p, rfl⟩ := Polynomial.map_surjective φ hφ q
    refine ⟨AdjoinRoot.mk nonMonicZMod6Poly p, ?_⟩
    simp [ψ, AdjoinRoot.map, ← Polynomial.eval₂_map, ← AdjoinRoot.algebraMap_eq,
      ← Polynomial.aeval_def]
  have hinf : Infinite (AdjoinRoot (nonMonicZMod6Poly.map φ)) :=
    infinite_zmod2_fiber_nonMonicZMod6Poly
  exact Infinite.of_surjective ψ hψ

/-- Dropping monicity destroys module finiteness over `ZMod 6`. -/
theorem not_moduleFinite_nonMonicZMod6Poly :
    ¬ Module.Finite (ZMod 6) (AdjoinRoot nonMonicZMod6Poly) := by
  intro hfin
  have hcard : Finite (AdjoinRoot nonMonicZMod6Poly) := Module.finite_of_finite (ZMod 6)
  have hinf : Infinite (AdjoinRoot nonMonicZMod6Poly) := infinite_adjoinRoot_nonMonicZMod6Poly
  exact not_finite (AdjoinRoot nonMonicZMod6Poly)

/-- Sharpness of the monic / unit Weierstrass leading-coefficient hypothesis: for
`nonMonicZMod6Poly = 2 X - 2` over `ZMod 6`, fiber dimensions jump across `Spec (ZMod 6)` —
the `ZMod 2`-fiber is infinite and not module-finite while the `ZMod 3`-fiber is finite free of
rank `1`, and `AdjoinRoot nonMonicZMod6Poly` fails to be finitely generated over `ZMod 6`. -/
theorem sharpness_nonMonic_zmod6_fiber_jump :
    ¬ nonMonicZMod6Poly.Monic ∧
      Infinite
        (AdjoinRoot (nonMonicZMod6Poly.map (ZMod.castHom (by norm_num : 2 ∣ 6) (ZMod 2)))) ∧
      ¬ Module.Finite (ZMod 2)
        (AdjoinRoot (nonMonicZMod6Poly.map (ZMod.castHom (by norm_num : 2 ∣ 6) (ZMod 2)))) ∧
      Module.Finite (ZMod 3)
        (AdjoinRoot (nonMonicZMod6Poly.map (ZMod.castHom (by norm_num : 3 ∣ 6) (ZMod 3)))) ∧
      Module.finrank (ZMod 3)
        (AdjoinRoot (nonMonicZMod6Poly.map (ZMod.castHom (by norm_num : 3 ∣ 6) (ZMod 3)))) = 1 ∧
      ¬ Module.Finite (ZMod 6) (AdjoinRoot nonMonicZMod6Poly) :=
  ⟨not_monic_nonMonicZMod6Poly,
    infinite_zmod2_fiber_nonMonicZMod6Poly,
    not_moduleFinite_zmod2_fiber_nonMonicZMod6Poly,
    moduleFinite_zmod3_fiber_nonMonicZMod6Poly,
    finrank_zmod3_fiber_nonMonicZMod6Poly,
    not_moduleFinite_nonMonicZMod6Poly⟩

end DistinguishedWeierstrassAndSharpness

end ShimuraVarieties.WeierstrassTorsion
