module

public import Mathlib.Algebra.Category.ModuleCat.Biproducts
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
public import Mathlib.Algebra.Homology.BifunctorShift
public import Mathlib.Algebra.Homology.Monoidal
public import Mathlib.CategoryTheory.Monoidal.Discrete
public import TauCeti.AlgebraicGeometry.LineBundle.ProjectiveLine
public import TauCeti.AlgebraicGeometry.Modules.Differentials.Rank
import TauCeti.AlgebraicGeometry.Modules.Differentials.Canonical

/-!
# Bigraded Motivic Spheres and Voevodsky Connectivity

This module formalizes bigraded motivic sphere families
$S^{p,q} = S_s^{p-q} \wedge \mathbb{G}_m^{\wedge q}$ in monoidal categories, two-sided smash
invertibility and tensor self-equivalences $\mathcal{C} \simeq \mathcal{C}$, Voevodsky's
connectivity property $\mathrm{Hom}(S^{0,0}, S^{p,q}) = 0$ for $p > q$, Picard line-bundle spheres
in `Discrete (LineBundleClass X)` on schemes specialized to Serre's twisting sheaf
$\mathcal{O}_{\mathbb{P}^1_K}(1)$ and the relative differentials bundle
$\Omega^1_{\mathbb{P}^1_K/K} \cong \mathcal{O}_{\mathbb{P}^1_K}(-2)$ over
$\mathbb{P}^1_K = \mathrm{Proj}\,K[X_0, X_1]$, and global-section cochain-complex realizations over
$\mathrm{Mod}_{\Gamma(X, \top)}$ on nonempty schemes (including the affine line
$\mathbb{A}^1_K = \mathrm{Spec}(K[X])$).

## Main definitions

* `PaperLib.AlgebraicGeometry.BigradedSphere`,
  `PaperLib.AlgebraicGeometry.BigradedSphere.simplicialCircle`,
  `PaperLib.AlgebraicGeometry.BigradedSphere.gmSphere`,
  `PaperLib.AlgebraicGeometry.BigradedSphere.tateSphere`,
  `PaperLib.AlgebraicGeometry.BigradedSphere.tensorSphereEquivalence`: bigraded motivic spheres
  and smash-product self-equivalences.
* `PaperLib.AlgebraicGeometry.BigradedSphere.HasVoevodskyConnectivity`: Voevodsky's connectivity
  property.
* `PaperLib.AlgebraicGeometry.picardBigradedSphere`,
  `PaperLib.AlgebraicGeometry.projLineTwistingSheaf`,
  `PaperLib.AlgebraicGeometry.projLineTwistingClass`,
  `PaperLib.AlgebraicGeometry.projLineTateBigradedSphere`: Picard line-bundle spheres and Serre's
  twisting sheaf on $\mathbb{P}^1_K$.
* `PaperLib.AlgebraicGeometry.schemeGlobalSphere`,
  `PaperLib.AlgebraicGeometry.schemeGlobalBigradedSphere`,
  `PaperLib.AlgebraicGeometry.trivialBigradedSphere`: global-section cochain-complex realizations.

## Main results

* `PaperLib.AlgebraicGeometry.projLineTwistingSheaf_mk_eq_zpow`,
  `PaperLib.AlgebraicGeometry.projLineTwistingClass_ne_one`,
  `PaperLib.AlgebraicGeometry.lineBundleClass_relativeDifferentials_projectiveLine`,
  `PaperLib.AlgebraicGeometry.not_nonempty_projLineTateBigradedSphere_zero_iso_tate`: twisting
  and canonical classes on $\mathbb{P}^1_K$ and non-triviality of the Tate sphere.
* `PaperLib.AlgebraicGeometry.hasVoevodskyConnectivity_schemeGlobalBigradedSphere`,
  `PaperLib.AlgebraicGeometry.exists_hasVoevodskyConnectivity_affineLine`,
  `PaperLib.AlgebraicGeometry.exists_not_hasVoevodskyConnectivity_affineLine`: connectivity and
  non-tautology realizations on nonempty schemes and $\mathbb{A}^1_K$.

## References

* F. Morel and V. Voevodsky, *$\mathbb{A}^1$-homotopy theory of schemes*, Publ. Math. IHÉS 90
  (1999), 45–143, DOI `10.1007/bf02698831`.
* D.-C. Cisinski and F. Déglise, *Triangulated Categories of Mixed Motives*, Springer, 2019,
  DOI `10.1007/978-3-030-33242-6`.
* R. Hartshorne, *Algebraic Geometry*, Springer, 1977, DOI `10.1007/978-1-4757-3849-0`.
* M. Kashiwara and P. Schapira, *Categories and Sheaves*, Springer, 2005,
  DOI `10.1007/3-540-27950-4`.
-/

public section

open AlgebraicGeometry

section BigradedSpheres

namespace PaperLib.AlgebraicGeometry

open CategoryTheory MonoidalCategory

/-- Bigraded motivic sphere family in a monoidal category $\mathcal{C}$: a family of objects
$S^{p,q}$ indexed by $(p, q) \in \mathbb{Z}^2$ equipped with canonical isomorphisms
$S^{0,0} \cong \mathbb{I}$ and
$S^{p_1+p_2, q_1+q_2} \cong S^{p_1,q_1} \wedge S^{p_2,q_2}$. -/
@[ext]
structure BigradedSphere (C : Type*) [Category* C] [MonoidalCategory C] where
  /-- The bigraded motivic sphere $S^{p,q}$ for $p, q \in \mathbb{Z}$. -/
  sphere : ℤ → ℤ → C
  /-- The canonical identification $S^{0,0} \cong \mathbb{I}$ of the $(0,0)$-sphere with the
  monoidal unit. -/
  unitIso : sphere 0 0 ≅ 𝟙_ C
  /-- The canonical smash-product additivity isomorphism
  $S^{p_1+p_2, q_1+q_2} \cong S^{p_1, q_1} \wedge S^{p_2, q_2}$. -/
  addIso (p₁ q₁ p₂ q₂ : ℤ) :
    sphere (p₁ + p₂) (q₁ + q₂) ≅ sphere p₁ q₁ ⊗ sphere p₂ q₂

namespace BigradedSphere

variable {C : Type*} [Category* C] [MonoidalCategory C] (sph : BigradedSphere C)

/-- The simplicial circle $S^1_s := S^{1,0}$ in a monoidal category equipped with a bigraded
motivic sphere family. -/
def simplicialCircle : C :=
  sph.sphere 1 0

/-- Definitional unfolding of `PaperLib.AlgebraicGeometry.BigradedSphere.simplicialCircle` as
$S^{1,0}$. -/
@[grind =]
lemma simplicialCircle_def : sph.simplicialCircle = sph.sphere 1 0 :=
  by rfl

/-- The multiplicative group sphere $\mathbb{G}_m := S^{1,1}$ in a monoidal category equipped with
a bigraded motivic sphere family. -/
def gmSphere : C :=
  sph.sphere 1 1

/-- Definitional unfolding of `PaperLib.AlgebraicGeometry.BigradedSphere.gmSphere` as $S^{1,1}$. -/
@[grind =]
lemma gmSphere_def : sph.gmSphere = sph.sphere 1 1 :=
  by rfl

/-- The Tate sphere $T := S^{2,1}$ in a monoidal category equipped with a bigraded motivic sphere
family. -/
def tateSphere : C :=
  sph.sphere 2 1

/-- Definitional unfolding of `PaperLib.AlgebraicGeometry.BigradedSphere.tateSphere` as $S^{2,1}$.
-/
@[grind =]
lemma tateSphere_def : sph.tateSphere = sph.sphere 2 1 :=
  by rfl

/-- The canonical decomposition $S^{2,1} \cong S^{1,0} \wedge S^{1,1}$ of the Tate sphere into the
simplicial circle and the multiplicative group sphere. -/
def tateDecompIso : sph.sphere 2 1 ≅ sph.sphere 1 0 ⊗ sph.sphere 1 1 :=
  sph.addIso 1 0 1 1

/-- Definitional unfolding of `PaperLib.AlgebraicGeometry.BigradedSphere.tateDecompIso` as
`sph.addIso 1 0 1 1`. -/
@[grind =]
lemma tateDecompIso_def : sph.tateDecompIso = sph.addIso 1 0 1 1 :=
  by rfl

/-- Bidegree identity $S^{2n, n} = S^{2(n-1)+2, (n-1)+1}$ for inductive Tate-sphere steps. -/
lemma sphere_two_mul_eq (n : ℤ) :
    sph.sphere (2 * n) n = sph.sphere (2 * (n - 1) + 2) (n - 1 + 1) :=
  congrArg₂ sph.sphere (by omega) (by omega)

/-- The inductive Tate-sphere decomposition
$S^{2n,n} \cong S^{2(n-1), n-1} \wedge S^{2,1}$ for $n \in \mathbb{Z}$. -/
@[expose, simps!]
def tateStepIso (n : ℤ) :
    sph.sphere (2 * n) n ≅ sph.sphere (2 * (n - 1)) (n - 1) ⊗ sph.sphere 2 1 :=
  eqToIso (sphere_two_mul_eq sph n) ≪≫ sph.addIso (2 * (n - 1)) (n - 1) 2 1

/-- Definitional unfolding of `PaperLib.AlgebraicGeometry.BigradedSphere.tateStepIso`. -/
lemma tateStepIso_def (n : ℤ) :
    sph.tateStepIso n =
      eqToIso (sphere_two_mul_eq sph n) ≪≫ sph.addIso (2 * (n - 1)) (n - 1) 2 1 :=
  by rfl

/-- Bidegree identity $S^{p, q} = S^{(p-2q)+2q, 0+q}$ splitting simplicial and Tate weights. -/
lemma sphere_sub_two_mul_eq (p q : ℤ) :
    sph.sphere p q = sph.sphere (p - 2 * q + 2 * q) (0 + q) :=
  congrArg₂ sph.sphere (by omega) (by omega)

/-- The canonical decomposition $S^{p,q} \cong S^{p-2q, 0} \wedge S^{2q, q}$ of a general bigraded
motivic sphere into a simplicial sphere and a Tate sphere power. -/
@[expose, simps!]
def decompIso (p q : ℤ) :
    sph.sphere p q ≅ sph.sphere (p - 2 * q) 0 ⊗ sph.sphere (2 * q) q :=
  eqToIso (sphere_sub_two_mul_eq sph p q) ≪≫ sph.addIso (p - 2 * q) 0 (2 * q) q

/-- Definitional unfolding of `PaperLib.AlgebraicGeometry.BigradedSphere.decompIso`. -/
lemma decompIso_def (p q : ℤ) :
    sph.decompIso p q =
      eqToIso (sphere_sub_two_mul_eq sph p q) ≪≫ sph.addIso (p - 2 * q) 0 (2 * q) q :=
  by rfl

/-- Bidegree cancellation $S^{p + (-p), q + (-q)} = S^{0, 0}$. -/
lemma sphere_add_neg_eq (p q : ℤ) :
    sph.sphere (p + -p) (q + -q) = sph.sphere 0 0 :=
  congrArg₂ sph.sphere (add_neg_cancel p) (add_neg_cancel q)

/-- The canonical isomorphism $S^{p,q} \wedge S^{-p,-q} \cong S^{0,0}$. -/
@[expose, simps!]
def sphereTensorNegIsoZero (p q : ℤ) :
    sph.sphere p q ⊗ sph.sphere (-p) (-q) ≅ sph.sphere 0 0 :=
  (sph.addIso p q (-p) (-q)).symm ≪≫ eqToIso (sphere_add_neg_eq sph p q)

/-- Definitional unfolding of `PaperLib.AlgebraicGeometry.BigradedSphere.sphereTensorNegIsoZero`. -/
lemma sphereTensorNegIsoZero_def (p q : ℤ) :
    sph.sphereTensorNegIsoZero p q =
      (sph.addIso p q (-p) (-q)).symm ≪≫ eqToIso (sphere_add_neg_eq sph p q) :=
  by rfl

/-- Bidegree cancellation $S^{-p + p, -q + q} = S^{0, 0}$. -/
lemma sphere_neg_add_eq (p q : ℤ) :
    sph.sphere (-p + p) (-q + q) = sph.sphere 0 0 :=
  congrArg₂ sph.sphere (neg_add_cancel p) (neg_add_cancel q)

/-- The canonical isomorphism $S^{-p,-q} \wedge S^{p,q} \cong S^{0,0}$. -/
@[expose, simps!]
def negTensorSphereIsoZero (p q : ℤ) :
    sph.sphere (-p) (-q) ⊗ sph.sphere p q ≅ sph.sphere 0 0 :=
  (sph.addIso (-p) (-q) p q).symm ≪≫ eqToIso (sphere_neg_add_eq sph p q)

/-- Definitional unfolding of `PaperLib.AlgebraicGeometry.BigradedSphere.negTensorSphereIsoZero`. -/
lemma negTensorSphereIsoZero_def (p q : ℤ) :
    sph.negTensorSphereIsoZero p q =
      (sph.addIso (-p) (-q) p q).symm ≪≫ eqToIso (sphere_neg_add_eq sph p q) :=
  by rfl

/-- Every bigraded motivic sphere $S^{p,q}$ is right-invertible under the smash product with
inverse $S^{-p,-q}$: $S^{p,q} \wedge S^{-p,-q} \cong \mathbb{I}$. -/
@[expose, simps!]
def sphereTensorNegIso (p q : ℤ) :
    sph.sphere p q ⊗ sph.sphere (-p) (-q) ≅ 𝟙_ C :=
  sph.sphereTensorNegIsoZero p q ≪≫ sph.unitIso

/-- Definitional unfolding of `PaperLib.AlgebraicGeometry.BigradedSphere.sphereTensorNegIso`. -/
lemma sphereTensorNegIso_def (p q : ℤ) :
    sph.sphereTensorNegIso p q = sph.sphereTensorNegIsoZero p q ≪≫ sph.unitIso :=
  by rfl

/-- Every bigraded motivic sphere $S^{p,q}$ is left-invertible under the smash product with
inverse $S^{-p,-q}$: $S^{-p,-q} \wedge S^{p,q} \cong \mathbb{I}$. -/
@[expose, simps!]
def negTensorSphereIso (p q : ℤ) :
    sph.sphere (-p) (-q) ⊗ sph.sphere p q ≅ 𝟙_ C :=
  sph.negTensorSphereIsoZero p q ≪≫ sph.unitIso

/-- Definitional unfolding of `PaperLib.AlgebraicGeometry.BigradedSphere.negTensorSphereIso`. -/
lemma negTensorSphereIso_def (p q : ℤ) :
    sph.negTensorSphereIso p q = sph.negTensorSphereIsoZero p q ≪≫ sph.unitIso :=
  by rfl

/-- Smashing $S^{p,q}$ on the right with $S^{0,0}$ is canonically isomorphic to $S^{p,q}$. -/
@[expose, simps!]
def sphereTensorZeroRightIso (p q : ℤ) :
    sph.sphere p q ⊗ sph.sphere 0 0 ≅ sph.sphere p q :=
  whiskerLeftIso (sph.sphere p q) sph.unitIso ≪≫ ρ_ (sph.sphere p q)

/-- Definitional unfolding of `PaperLib.AlgebraicGeometry.BigradedSphere.sphereTensorZeroRightIso`.
-/
lemma sphereTensorZeroRightIso_def (p q : ℤ) :
    sph.sphereTensorZeroRightIso p q =
      whiskerLeftIso (sph.sphere p q) sph.unitIso ≪≫ ρ_ (sph.sphere p q) :=
  by rfl

/-- Smashing $S^{p,q}$ on the left with $S^{0,0}$ is canonically isomorphic to $S^{p,q}$. -/
@[expose, simps!]
def sphereTensorZeroLeftIso (p q : ℤ) :
    sph.sphere 0 0 ⊗ sph.sphere p q ≅ sph.sphere p q :=
  whiskerRightIso sph.unitIso (sph.sphere p q) ≪≫ λ_ (sph.sphere p q)

/-- Definitional unfolding of `PaperLib.AlgebraicGeometry.BigradedSphere.sphereTensorZeroLeftIso`.
-/
lemma sphereTensorZeroLeftIso_def (p q : ℤ) :
    sph.sphereTensorZeroLeftIso p q =
      whiskerRightIso sph.unitIso (sph.sphere p q) ≪≫ λ_ (sph.sphere p q) :=
  by rfl

/-- Cancellation isomorphism $S^{p,q} \wedge (S^{-p,-q} \wedge X) \cong X$ for any object $X$. -/
@[expose, simps!]
def cancelLeftIso (p q : ℤ) (X : C) :
    sph.sphere p q ⊗ (sph.sphere (-p) (-q) ⊗ X) ≅ X :=
  (α_ (sph.sphere p q) (sph.sphere (-p) (-q)) X).symm ≪≫
    whiskerRightIso (sph.sphereTensorNegIso p q) X ≪≫
    λ_ X

/-- Definitional unfolding of `PaperLib.AlgebraicGeometry.BigradedSphere.cancelLeftIso`. -/
lemma cancelLeftIso_def (p q : ℤ) (X : C) :
    sph.cancelLeftIso p q X =
      (α_ (sph.sphere p q) (sph.sphere (-p) (-q)) X).symm ≪≫
        whiskerRightIso (sph.sphereTensorNegIso p q) X ≪≫
        λ_ X :=
  by rfl

/-- Cancellation isomorphism $S^{-p,-q} \wedge (S^{p,q} \wedge X) \cong X$ for any object $X$. -/
@[expose, simps!]
def cancelRightIso (p q : ℤ) (X : C) :
    sph.sphere (-p) (-q) ⊗ (sph.sphere p q ⊗ X) ≅ X :=
  (α_ (sph.sphere (-p) (-q)) (sph.sphere p q) X).symm ≪≫
    whiskerRightIso (sph.negTensorSphereIso p q) X ≪≫
    λ_ X

/-- Definitional unfolding of `PaperLib.AlgebraicGeometry.BigradedSphere.cancelRightIso`. -/
lemma cancelRightIso_def (p q : ℤ) (X : C) :
    sph.cancelRightIso p q X =
      (α_ (sph.sphere (-p) (-q)) (sph.sphere p q) X).symm ≪≫
        whiskerRightIso (sph.negTensorSphereIso p q) X ≪≫
        λ_ X :=
  by rfl

/-- Naturality of the inverse right-cancellation isomorphism `cancelRightIso.symm` in $X$. -/
@[reassoc]
lemma cancelRightIso_symm_naturality (p q : ℤ) {X Y : C} (f : X ⟶ Y) :
    (𝟭 C).map f ≫ (sph.cancelRightIso p q Y).symm.hom =
      (sph.cancelRightIso p q X).symm.hom ≫
        (tensorLeft (sph.sphere p q) ⋙ tensorLeft (sph.sphere (-p) (-q))).map f := by
  dsimp [cancelRightIso, whiskerRightIso]
  rw [Category.assoc, Category.assoc, ← associator_naturality_right, Category.assoc,
    ← whisker_exchange_assoc, leftUnitor_inv_naturality_assoc]

/-- Natural isomorphism
$\mathbf{1}_{\mathcal{C}} \cong (S^{-p,-q} \wedge -) \circ (S^{p,q} \wedge -)$ witnessing that
smashing with $S^{-p,-q}$ is a left quasi-inverse to smashing with $S^{p,q}$. -/
@[expose, simps!]
def tensorSphereUnitNatIso (p q : ℤ) :
    𝟭 C ≅ tensorLeft (sph.sphere p q) ⋙ tensorLeft (sph.sphere (-p) (-q)) :=
  NatIso.ofComponents (fun X ↦ (sph.cancelRightIso p q X).symm)
    (sph.cancelRightIso_symm_naturality p q)

/-- Definitional unfolding of `PaperLib.AlgebraicGeometry.BigradedSphere.tensorSphereUnitNatIso`. -/
lemma tensorSphereUnitNatIso_def (p q : ℤ) :
    sph.tensorSphereUnitNatIso p q =
      NatIso.ofComponents (fun X ↦ (sph.cancelRightIso p q X).symm)
        (sph.cancelRightIso_symm_naturality p q) :=
  by rfl

/-- Naturality of the forward left-cancellation isomorphism `cancelLeftIso.hom` in $X$. -/
@[reassoc]
lemma cancelLeftIso_hom_naturality (p q : ℤ) {X Y : C} (f : X ⟶ Y) :
    (tensorLeft (sph.sphere (-p) (-q)) ⋙ tensorLeft (sph.sphere p q)).map f ≫
        (sph.cancelLeftIso p q Y).hom =
      (sph.cancelLeftIso p q X).hom ≫ (𝟭 C).map f := by
  dsimp [cancelLeftIso, whiskerRightIso]
  rw [associator_inv_naturality_right_assoc, whisker_exchange_assoc,
    leftUnitor_naturality, Category.assoc, Category.assoc]

/-- Natural isomorphism
$(S^{p,q} \wedge -) \circ (S^{-p,-q} \wedge -) \cong \mathbf{1}_{\mathcal{C}}$ witnessing that
smashing with $S^{-p,-q}$ is a right quasi-inverse to smashing with $S^{p,q}$. -/
@[expose, simps!]
def tensorSphereCounitNatIso (p q : ℤ) :
    tensorLeft (sph.sphere (-p) (-q)) ⋙ tensorLeft (sph.sphere p q) ≅ 𝟭 C :=
  NatIso.ofComponents (fun X ↦ sph.cancelLeftIso p q X)
    (sph.cancelLeftIso_hom_naturality p q)

/-- Definitional unfolding of `PaperLib.AlgebraicGeometry.BigradedSphere.tensorSphereCounitNatIso`.
-/
lemma tensorSphereCounitNatIso_def (p q : ℤ) :
    sph.tensorSphereCounitNatIso p q =
      NatIso.ofComponents (fun X ↦ sph.cancelLeftIso p q X)
        (sph.cancelLeftIso_hom_naturality p q) :=
  by rfl

/-- For every $(p, q) \in \mathbb{Z}^2$, smashing on the left with $S^{p,q}$ is an equivalence of
categories $\mathcal{C} \simeq \mathcal{C}$ with quasi-inverse given by smashing with
$S^{-p,-q}$. -/
@[expose]
def tensorSphereEquivalence (p q : ℤ) : C ≌ C :=
  CategoryTheory.Equivalence.mk
    (tensorLeft (sph.sphere p q)) (tensorLeft (sph.sphere (-p) (-q)))
    (sph.tensorSphereUnitNatIso p q) (sph.tensorSphereCounitNatIso p q)

/-- Definitional unfolding of `PaperLib.AlgebraicGeometry.BigradedSphere.tensorSphereEquivalence`.
-/
lemma tensorSphereEquivalence_def (p q : ℤ) :
    sph.tensorSphereEquivalence p q =
      CategoryTheory.Equivalence.mk
        (tensorLeft (sph.sphere p q)) (tensorLeft (sph.sphere (-p) (-q)))
        (sph.tensorSphereUnitNatIso p q) (sph.tensorSphereCounitNatIso p q) :=
  by rfl

/-- The forward functor of `PaperLib.AlgebraicGeometry.BigradedSphere.tensorSphereEquivalence` is
left
tensoring with $S^{p,q}$. -/
@[simp, grind =]
lemma tensorSphereEquivalence_functor (p q : ℤ) :
    (sph.tensorSphereEquivalence p q).functor = tensorLeft (sph.sphere p q) :=
  by rfl

/-- The quasi-inverse functor of `PaperLib.AlgebraicGeometry.BigradedSphere.tensorSphereEquivalence`
is left
tensoring with $S^{-p,-q}$. -/
@[simp, grind =]
lemma tensorSphereEquivalence_inverse (p q : ℤ) :
    (sph.tensorSphereEquivalence p q).inverse = tensorLeft (sph.sphere (-p) (-q)) :=
  by rfl

/-- The canonical bijection $\mathrm{Hom}(E, F) \simeq
\mathrm{Hom}(S^{p,q} \wedge E, S^{p,q} \wedge F)$ induced by the equivalence
`PaperLib.AlgebraicGeometry.BigradedSphere.tensorSphereEquivalence`. -/
@[expose, simps!]
def homSphereShiftEquiv (p q : ℤ) (E F : C) :
    (E ⟶ F) ≃ (sph.sphere p q ⊗ E ⟶ sph.sphere p q ⊗ F) :=
  (sph.tensorSphereEquivalence p q).fullyFaithfulFunctor.homEquiv

/-- Definitional unfolding of `PaperLib.AlgebraicGeometry.BigradedSphere.homSphereShiftEquiv`. -/
lemma homSphereShiftEquiv_def (p q : ℤ) (E F : C) :
    sph.homSphereShiftEquiv p q E F =
      (sph.tensorSphereEquivalence p q).fullyFaithfulFunctor.homEquiv :=
  by rfl

end BigradedSphere

/-- Constant unit `PaperLib.AlgebraicGeometry.BigradedSphere` on any monoidal category
$\mathcal{C}$,
sending every bidegree $(p, q) \in \mathbb{Z}^2$ to the monoidal unit $\mathbb{I}$ (modeling an
ungraded realization). -/
@[expose, simps]
def trivialBigradedSphere (C : Type*) [Category* C] [MonoidalCategory C] :
    BigradedSphere C where
  sphere _ _ := 𝟙_ C
  unitIso := Iso.refl (𝟙_ C)
  addIso _ _ _ _ := (λ_ (𝟙_ C)).symm

end PaperLib.AlgebraicGeometry

end BigradedSpheres

section VoevodskyConnectivity

namespace PaperLib.AlgebraicGeometry

open CategoryTheory MonoidalCategory

namespace BigradedSphere

variable {C : Type*} [Category* C] [MonoidalCategory C] [Preadditive C] (sph : BigradedSphere C)

/-- Voevodsky's connectivity property for a bigraded motivic sphere family in a preadditive
monoidal category $\mathcal{C}$: for all $p, q \in \mathbb{Z}$ with $p > q$, every morphism
$f : S^{0,0} \to S^{p,q}$ in $\mathcal{C}$ is zero. -/
def HasVoevodskyConnectivity : Prop :=
  ∀ ⦃p q : ℤ⦄, q < p → ∀ (f : sph.sphere 0 0 ⟶ sph.sphere p q), f = 0

/-- Unfolding characterization of
`PaperLib.AlgebraicGeometry.BigradedSphere.HasVoevodskyConnectivity`. -/
@[grind =]
lemma hasVoevodskyConnectivity_iff :
    sph.HasVoevodskyConnectivity ↔
      ∀ ⦃p q : ℤ⦄, q < p → ∀ (f : sph.sphere 0 0 ⟶ sph.sphere p q), f = 0 :=
  Iff.rfl

variable {sph}

/-- Transfer of `PaperLib.AlgebraicGeometry.BigradedSphere.HasVoevodskyConnectivity` across
bidegree-wise
object isomorphisms $S^{p,q}_1 \cong S^{p,q}_2$. -/
lemma HasVoevodskyConnectivity.of_iso {sph₂ : BigradedSphere C}
    (hconn : sph.HasVoevodskyConnectivity) (e : ∀ p q : ℤ, sph.sphere p q ≅ sph₂.sphere p q) :
    sph₂.HasVoevodskyConnectivity := by
  intro p q hpq f
  have h0 : (e 0 0).hom ≫ f ≫ (e p q).inv = 0 := hconn hpq _
  calc
    f = (e 0 0).inv ≫ ((e 0 0).hom ≫ f ≫ (e p q).inv) ≫ (e p q).hom := by
      simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, Iso.inv_hom_id_assoc]
    _ = 0 := by rw [h0, Limits.zero_comp, Limits.comp_zero]

/-- Equivalence of `PaperLib.AlgebraicGeometry.BigradedSphere.HasVoevodskyConnectivity` under
bidegree-wise
object isomorphisms $S^{p,q}_1 \cong S^{p,q}_2$. -/
lemma hasVoevodskyConnectivity_iff_of_iso {sph₁ sph₂ : BigradedSphere C}
    (e : ∀ p q : ℤ, sph₁.sphere p q ≅ sph₂.sphere p q) :
    sph₁.HasVoevodskyConnectivity ↔ sph₂.HasVoevodskyConnectivity :=
  ⟨fun h ↦ h.of_iso e, fun h ↦ h.of_iso fun p q ↦ (e p q).symm⟩

/-- Under Voevodsky's connectivity property, any morphism $S^{0,0} \to S^{p,q}$ with $p > q$ is
zero. -/
lemma HasVoevodskyConnectivity.hom_eq_zero_of_lt (hconn : sph.HasVoevodskyConnectivity)
    {p q : ℤ} (hpq : q < p) (f : sph.sphere 0 0 ⟶ sph.sphere p q) :
    f = 0 :=
  hconn hpq f

/-- Under Voevodsky's connectivity property, for any $d > 0$, every morphism
$f : S^{0,0} \to S^{2d,d}$ is zero since $2d > d$. -/
lemma HasVoevodskyConnectivity.hom_two_mul_eq_zero_of_pos (hconn : sph.HasVoevodskyConnectivity)
    {d : ℤ} (hd : 0 < d) (f : sph.sphere 0 0 ⟶ sph.sphere (2 * d) d) :
    f = 0 :=
  hconn (by omega) f

/-- For any $d > 0$, Voevodsky's connectivity property implies that
$\mathrm{Hom}(S^{0,0}, S^{2d,d})$ is a subsingleton. -/
lemma HasVoevodskyConnectivity.subsingleton_hom_two_mul_of_pos
    (hconn : sph.HasVoevodskyConnectivity) {d : ℤ} (hd : 0 < d) :
    Subsingleton (sph.sphere 0 0 ⟶ sph.sphere (2 * d) d) :=
  ⟨fun f g ↦ by
    rw [hconn.hom_two_mul_eq_zero_of_pos hd f, hconn.hom_two_mul_eq_zero_of_pos hd g]⟩

end BigradedSphere

end PaperLib.AlgebraicGeometry

end VoevodskyConnectivity

section PicardLineBundleSpheres

namespace PaperLib.AlgebraicGeometry

open CategoryTheory MonoidalCategory Order
open TauCeti TauCeti.AlgebraicGeometry

/- Explicit universe `u` matches Mathlib's `Scheme.{u}` and `LineBundleClass`. -/
universe u

/-- Bigraded motivic sphere family in the discrete monoidal category
`Discrete (LineBundleClass X)` of line-bundle isomorphism classes on a scheme `X` generated by a
Picard class $c \in \mathrm{Pic}(X)$, sending $(p, q) \mapsto c^{\otimes q}$. -/
@[expose, simps]
noncomputable def picardBigradedSphere (X : Scheme.{u}) (c : LineBundleClass X) :
    BigradedSphere (Discrete (LineBundleClass X)) where
  sphere _ q := Discrete.mk (c ^ q)
  unitIso := Discrete.eqToIso (zpow_zero c)
  addIso _ q₁ _ q₂ := Discrete.eqToIso (zpow_add c q₁ q₂)

/-- Serre's twisting sheaf $\mathcal{O}_{\mathbb{P}^1_K}(n)$ on the projective line
$\mathbb{P}^1_K = \mathrm{Proj}\,K[X_0, X_1]$ over a field $K$, bundled as an invertible sheaf. -/
noncomputable def projLineTwistingSheaf (K : Type u) [Field K] (n : ℤ) :
    InvertibleSheaf (projectiveLine K) :=
  ⟨Proj.twistingSheaf (TauCeti.SymmetricAlgebra.homogeneousSubmodule K (Fin 2 → K)) n,
    inferInstance⟩

/-- Definitional unfolding of `PaperLib.AlgebraicGeometry.projLineTwistingSheaf` as the bundled
`Proj.twistingSheaf` invertible sheaf on $\mathbb{P}^1_K$. -/
lemma projLineTwistingSheaf_def (K : Type u) [Field K] (n : ℤ) :
    projLineTwistingSheaf K n =
      ⟨Proj.twistingSheaf (TauCeti.SymmetricAlgebra.homogeneousSubmodule K (Fin 2 → K)) n,
        inferInstance⟩ :=
  by rfl

/-- The underlying module sheaf of `PaperLib.AlgebraicGeometry.projLineTwistingSheaf` is
`Proj.twistingSheaf`. -/
@[simp, grind =]
lemma projLineTwistingSheaf_obj (K : Type u) [Field K] (n : ℤ) :
    (projLineTwistingSheaf K n).obj =
      Proj.twistingSheaf (TauCeti.SymmetricAlgebra.homogeneousSubmodule K (Fin 2 → K)) n :=
  by rfl

/-- The Picard class $[\mathcal{O}_{\mathbb{P}^1_K}(1)] \in \mathrm{Pic}(\mathbb{P}^1_K)$ of
Serre's degree-one twisting sheaf on the projective line over a field $K$. -/
noncomputable def projLineTwistingClass (K : Type u) [Field K] :
    LineBundleClass (projectiveLine K) :=
  LineBundleClass.mk (projLineTwistingSheaf K 1)

/-- Definitional unfolding of `PaperLib.AlgebraicGeometry.projLineTwistingClass` as the Picard class
of
`projLineTwistingSheaf K 1`. -/
lemma projLineTwistingClass_def (K : Type u) [Field K] :
    projLineTwistingClass K = LineBundleClass.mk (projLineTwistingSheaf K 1) :=
  by rfl

/-- On $\mathbb{P}^1_K$, the Picard class of $\mathcal{O}_{\mathbb{P}^1_K}(n)$ equals the $n$-th
power of $[\mathcal{O}_{\mathbb{P}^1_K}(1)]$ in `LineBundleClass (projectiveLine K)`. -/
theorem projLineTwistingSheaf_mk_eq_zpow (K : Type u) [Field K] (n : ℤ) :
    LineBundleClass.mk (projLineTwistingSheaf K n) = projLineTwistingClass K ^ n :=
  Proj.lineBundleClass_twistingSheaf_eq_zpow
    (fun i : ULift.{u} (Fin 2) ↦ projectiveLine.coord K i.down)
    (fun i ↦ projectiveLine.coord_mem K i.down)
    (by simpa only [iSup_ulift] using projectiveLine.iSup_basicOpen_coord_eq_top K) n

/-- On $\mathbb{P}^1_K$, the twisting class $[\mathcal{O}_{\mathbb{P}^1_K}(1)]$ is non-trivial in
the Picard group `LineBundleClass (projectiveLine K)` because its Euler degree is $1 \neq 0$. -/
theorem projLineTwistingClass_ne_one (K : Type u) [Field K] :
    projLineTwistingClass K ≠ 1 := by
  intro h
  have hdeg := congrArg (LineBundleClass.eulerDegree K) h
  rw [projLineTwistingClass, LineBundleClass.eulerDegree_mk, LineBundleClass.eulerDegree_one]
    at hdeg
  have h1 : (projLineTwistingSheaf K 1).eulerDegree K = 1 :=
    projectiveLine.eulerDegree_twistingSheaf K 1
  omega

/-- On $\mathbb{P}^1_K$, the Picard class of the invertible sheaf of relative differentials
$\Omega^1_{\mathbb{P}^1_K/K}$ is $[\mathcal{O}_{\mathbb{P}^1_K}(-2)] =
[\mathcal{O}_{\mathbb{P}^1_K}(1)]^{-2}$. -/
theorem lineBundleClass_relativeDifferentials_projectiveLine (K : Type u) [Field K] :
    LineBundleClass.mk (InvertibleSheaf.relativeDifferentials K (projectiveLine K)) =
      projLineTwistingClass K ^ (-2 : ℤ) := by
  have : IsNoetherian (projectiveLine K) :=
    Scheme.IsCurveOver.isNoetherian K (projectiveLine K)
  have : SheafOfModules.isInvertible (projectiveLine K)
      ((projectiveLine K).relativeDifferentials K) :=
    isInvertible_relativeDifferentials K
  have hF : IsFunctionField K (projectiveLine K).functionField :=
    Scheme.IsCurveOver.isFunctionField
  have hk : IsIntegrallyClosedIn K (projectiveLine K).functionField :=
    (projectiveLine.functionFieldEquiv K).isIntegrallyClosedIn.mpr inferInstance
  have hdim : ∀ y : projectiveLine K, coheight y ≤ 1 :=
    Scheme.IsCurveOver.coheight_le_one (k := K)
  have hex : ValuativeCriterion.Existence (projectiveLine K ↘ Spec (.of K)) :=
    Scheme.IsCurveOver.valuativeCriterion_existence K (projectiveLine K)
  have hrel : InvertibleSheaf.relativeDifferentials K (projectiveLine K) =
      ⟨(projectiveLine K).relativeDifferentials K, inferInstance⟩ :=
    ObjectProperty.FullSubcategory.ext
      (InvertibleSheaf.relativeDifferentials_obj K (projectiveLine K))
  have hdeg : (InvertibleSheaf.relativeDifferentials K (projectiveLine K)).eulerDegree K = -2 := by
    have h := eulerDegree_relativeDifferentials (X := projectiveLine K) hF hk hdim hex
    rw [projectiveLine.genus_eq_zero K] at h
    rw [hrel]
    omega
  have hiso : Nonempty ((InvertibleSheaf.relativeDifferentials K (projectiveLine K)).obj ≅
      (projLineTwistingSheaf K (-2)).obj) :=
    (projectiveLine.nonempty_iso_twistingSheaf_iff K
      (InvertibleSheaf.relativeDifferentials K (projectiveLine K)) (-2)).mpr hdeg
  rw [← projLineTwistingSheaf_mk_eq_zpow K (-2), LineBundleClass.mk_eq_mk_iff]
  exact hiso

/-- Bigraded motivic sphere family on `Discrete (LineBundleClass (projectiveLine K))` over
$\mathbb{P}^1_K = \mathrm{Proj}\,K[X_0, X_1]$ generated by Serre's twisting class
$[\mathcal{O}_{\mathbb{P}^1_K}(1)]$ in weight $q$. -/
@[expose, simps!]
noncomputable def projLineTateBigradedSphere (K : Type u) [Field K] :
    BigradedSphere (Discrete (LineBundleClass (projectiveLine K))) :=
  picardBigradedSphere (projectiveLine K) (projLineTwistingClass K)

/-- Definitional unfolding of `PaperLib.AlgebraicGeometry.projLineTateBigradedSphere` as
`picardBigradedSphere (projectiveLine K) (projLineTwistingClass K)`. -/
lemma projLineTateBigradedSphere_def (K : Type u) [Field K] :
    projLineTateBigradedSphere K =
      picardBigradedSphere (projectiveLine K) (projLineTwistingClass K) :=
  by rfl

/-- On $\mathbb{P}^1_K$, the $(0,0)$-sphere $[\mathcal{O}_{\mathbb{P}^1_K}]$ is not isomorphic in
`Discrete (LineBundleClass (projectiveLine K))` to the Tate sphere
$S^{2,1} = [\mathcal{O}_{\mathbb{P}^1_K}(1)]$. -/
theorem not_nonempty_projLineTateBigradedSphere_zero_iso_tate (K : Type u) [Field K] :
    ¬ Nonempty ((projLineTateBigradedSphere K).sphere 0 0 ≅
        (projLineTateBigradedSphere K).tateSphere) := by
  rintro ⟨e⟩
  have heq : projLineTwistingClass K ^ (1 : ℤ) = projLineTwistingClass K ^ (0 : ℤ) :=
    Discrete.eq_of_hom e.inv
  rw [zpow_one, zpow_zero] at heq
  exact projLineTwistingClass_ne_one K heq

end PaperLib.AlgebraicGeometry

end PicardLineBundleSpheres

section SchemeGlobalCochainSpheres

namespace PaperLib.AlgebraicGeometry

open CategoryTheory MonoidalCategory Limits

/- Explicit universe `u` matches `Scheme.{u}` and `ModuleCat.{u} Γ(X, ⊤)`. -/
universe u

/-- Shifted unit cochain complex $\Gamma(X, \top)[0]\langle q - p \rangle$ in
$\mathbf{Ch}^\bullet(\mathrm{Mod}_{\Gamma(X, \top)})$ over the global sections ring of a scheme
$X$, concentrated in cohomological degree $p - q$. -/
@[expose]
noncomputable def schemeGlobalSphere (X : Scheme.{u}) (p q : ℤ) :
    CochainComplex (ModuleCat.{u} Γ(X, ⊤)) ℤ :=
  (𝟙_ (CochainComplex (ModuleCat.{u} Γ(X, ⊤)) ℤ))⟦q - p⟧

/-- Definitional unfolding of `PaperLib.AlgebraicGeometry.schemeGlobalSphere` as the $(q -
p)$-shifted
monoidal unit cochain complex. -/
lemma schemeGlobalSphere_def (X : Scheme.{u}) (p q : ℤ) :
    schemeGlobalSphere X p q = (𝟙_ (CochainComplex (ModuleCat.{u} Γ(X, ⊤)) ℤ))⟦q - p⟧ :=
  by rfl

/-- The $(0,0)$ global-section cochain sphere is the $0$-shifted monoidal unit complex. -/
lemma schemeGlobalSphere_zero_zero_eq (X : Scheme.{u}) :
    schemeGlobalSphere X 0 0 = (𝟙_ (CochainComplex (ModuleCat.{u} Γ(X, ⊤)) ℤ))⟦(0 : ℤ)⟧ :=
  congrArg (fun k : ℤ ↦ (𝟙_ (CochainComplex (ModuleCat.{u} Γ(X, ⊤)) ℤ))⟦k⟧) (sub_self 0)

/-- Additivity of cohomological shifts on `schemeGlobalSphere` for bidegree sums. -/
lemma schemeGlobalSphere_add_shift_eq (X : Scheme.{u}) (p₁ q₁ p₂ q₂ : ℤ) :
    schemeGlobalSphere X (p₁ + p₂) (q₁ + q₂) =
      (𝟙_ (CochainComplex (ModuleCat.{u} Γ(X, ⊤)) ℤ))⟦(q₂ - p₂) + (q₁ - p₁)⟧ :=
  congrArg (fun k : ℤ ↦ (𝟙_ (CochainComplex (ModuleCat.{u} Γ(X, ⊤)) ℤ))⟦k⟧) (by omega)

/-- Concrete `PaperLib.AlgebraicGeometry.BigradedSphere` on
$\mathbf{Ch}^\bullet(\mathrm{Mod}_{\Gamma(X, \top)})$ for any scheme $X$, given by
$S^{p,q}_{X,\mathrm{ch}} := \Gamma(X, \top)[0]\langle q - p \rangle$ concentrated in cohomological
degree $p - q$. -/
@[expose, simps]
noncomputable def schemeGlobalBigradedSphere (X : Scheme.{u}) :
    BigradedSphere (CochainComplex (ModuleCat.{u} Γ(X, ⊤)) ℤ) where
  sphere := schemeGlobalSphere X
  unitIso :=
    eqToIso (schemeGlobalSphere_zero_zero_eq X) ≪≫
      (shiftFunctorZero (CochainComplex (ModuleCat.{u} Γ(X, ⊤)) ℤ) ℤ).app
        (𝟙_ (CochainComplex (ModuleCat.{u} Γ(X, ⊤)) ℤ))
  addIso p₁ q₁ p₂ q₂ :=
    eqToIso (schemeGlobalSphere_add_shift_eq X p₁ q₁ p₂ q₂) ≪≫
      (shiftFunctorAdd (CochainComplex (ModuleCat.{u} Γ(X, ⊤)) ℤ) (q₂ - p₂) (q₁ - p₁)).app
        (𝟙_ (CochainComplex (ModuleCat.{u} Γ(X, ⊤)) ℤ)) ≪≫
      (shiftFunctor (CochainComplex (ModuleCat.{u} Γ(X, ⊤)) ℤ) (q₁ - p₁)).mapIso
        (λ_ (schemeGlobalSphere X p₂ q₂)).symm ≪≫
      (CochainComplex.mapBifunctorShift₁Iso
        (𝟙_ (CochainComplex (ModuleCat.{u} Γ(X, ⊤)) ℤ)) (schemeGlobalSphere X p₂ q₂)
        (curriedTensor (ModuleCat.{u} Γ(X, ⊤))) (q₁ - p₁)).symm

private lemma isZero_schemeGlobalSphere_X (X : Scheme.{u}) (p q i : ℤ) (hi : i ≠ p - q) :
    IsZero ((schemeGlobalSphere X p q).X i) := by
  refine IsZero.of_iso ?_
    ((𝟙_ (CochainComplex (ModuleCat.{u} Γ(X, ⊤)) ℤ)).shiftFunctorObjXIso
      (q - p) i (i + (q - p)) rfl)
  exact HomologicalComplex.isZero_single_obj_X _ 0
    (𝟙_ (ModuleCat.{u} Γ(X, ⊤))) (i + (q - p)) (by omega)

/-- The cochain-complex sphere family `PaperLib.AlgebraicGeometry.schemeGlobalBigradedSphere` on
$\mathbf{Ch}^\bullet(\mathrm{Mod}_{\Gamma(X, \top)})$ satisfies Voevodsky's connectivity property
for every scheme $X$. -/
theorem hasVoevodskyConnectivity_schemeGlobalBigradedSphere (X : Scheme.{u}) :
    (schemeGlobalBigradedSphere X).HasVoevodskyConnectivity := by
  intro p q hpq f
  refine HomologicalComplex.hom_ext _ _ fun i ↦ ?_
  by_cases hi : i = 0
  · subst hi
    exact (isZero_schemeGlobalSphere_X X p q 0 (by omega)).eq_of_tgt _ _
  · exact (isZero_schemeGlobalSphere_X X 0 0 i (by omega)).eq_of_src _ _

end PaperLib.AlgebraicGeometry

end SchemeGlobalCochainSpheres

section NonemptySchemeCochainWitnesses

namespace PaperLib.AlgebraicGeometry

open CategoryTheory MonoidalCategory Limits

/- Explicit universe `u` matches `Scheme.{u}` and `ModuleCat.{u} Γ(X, ⊤)`. -/
universe u

/-- On any nonempty scheme $X$, the identity endomorphism of the monoidal unit in
$\mathrm{Mod}_{\Gamma(X, \top)}$ is non-zero. -/
lemma id_tensorUnit_moduleCat_global_ne_zero (X : Scheme.{u}) [Nonempty X] :
    (𝟙 (𝟙_ (ModuleCat.{u} Γ(X, ⊤))) :
      𝟙_ (ModuleCat.{u} Γ(X, ⊤)) ⟶ 𝟙_ (ModuleCat.{u} Γ(X, ⊤))) ≠ 0 := by
  obtain ⟨x⟩ := ‹Nonempty X›
  have : Nonempty (⊤ : X.Opens) := ⟨⟨x, trivial⟩⟩
  have : Nontrivial Γ(X, ⊤) := X.component_nontrivial ⊤
  intro h
  have h1 := congrArg
    (fun f : ModuleCat.of Γ(X, ⊤) Γ(X, ⊤) ⟶ ModuleCat.of Γ(X, ⊤) Γ(X, ⊤) ↦
      ModuleCat.Hom.hom f 1) h
  simp only [ModuleCat.hom_zero, LinearMap.zero_apply] at h1
  exact one_ne_zero h1

/-- On any nonempty scheme $X$, the $(0,0)$-sphere in
`PaperLib.AlgebraicGeometry.schemeGlobalBigradedSphere` has non-zero identity endomorphism in
$\mathbf{Ch}^\bullet(\mathrm{Mod}_{\Gamma(X, \top)})$. -/
theorem schemeGlobalBigradedSphere_id_zero_ne_zero (X : Scheme.{u}) [Nonempty X] :
    (𝟙 ((schemeGlobalBigradedSphere X).sphere 0 0) :
      (schemeGlobalBigradedSphere X).sphere 0 0 ⟶
        (schemeGlobalBigradedSphere X).sphere 0 0) ≠ 0 := by
  intro h
  have h0 : HomologicalComplex.Hom.f (𝟙 (schemeGlobalSphere X 0 0)) 0 = 0 := by
    rw [← schemeGlobalBigradedSphere_sphere, h]
    rfl
  let e : (schemeGlobalSphere X 0 0).X 0 ≅ 𝟙_ (ModuleCat.{u} Γ(X, ⊤)) :=
    ((𝟙_ (CochainComplex (ModuleCat.{u} Γ(X, ⊤)) ℤ)).shiftFunctorObjXIso
        (0 - 0) 0 0 (by omega)) ≪≫
      HomologicalComplex.singleObjXSelf (.up ℤ) 0 (𝟙_ (ModuleCat.{u} Γ(X, ⊤)))
  have hid : (𝟙 (𝟙_ (ModuleCat.{u} Γ(X, ⊤)))) = 0 := by
    rw [← e.inv_hom_id, ← Category.id_comp e.hom, ← HomologicalComplex.id_f, h0, zero_comp,
      comp_zero]
  exact id_tensorUnit_moduleCat_global_ne_zero X hid

/-- On any nonempty scheme $X$, the $(0,0)$-sphere $S^{0,0}_{X,\mathrm{ch}}$ is not isomorphic to
the simplicial circle $S^{1,0}_{X,\mathrm{ch}}$. -/
theorem not_nonempty_schemeGlobalBigradedSphere_iso_simplicialCircle (X : Scheme.{u})
    [Nonempty X] :
    ¬ Nonempty ((schemeGlobalBigradedSphere X).sphere 0 0 ≅
        (schemeGlobalBigradedSphere X).simplicialCircle) := by
  rintro ⟨e⟩
  have hzero : e.hom = 0 :=
    hasVoevodskyConnectivity_schemeGlobalBigradedSphere X (by omega : (0 : ℤ) < 1) e.hom
  have hid : 𝟙 ((schemeGlobalBigradedSphere X).sphere 0 0) = 0 := by
    rw [← e.hom_inv_id, hzero, zero_comp]
  exact schemeGlobalBigradedSphere_id_zero_ne_zero X hid

/-- For any nonempty scheme $X$, the category $\mathbf{Ch}^\bullet(\mathrm{Mod}_{\Gamma(X, \top)})$
of $\mathbb{Z}$-graded cochain complexes of $\Gamma(X, \top)$-modules is nontrivial. -/
theorem nontrivial_schemeGlobalCochainComplex (X : Scheme.{u}) [Nonempty X] :
    Nontrivial (CochainComplex (ModuleCat.{u} Γ(X, ⊤)) ℤ) :=
  ⟨⟨(schemeGlobalBigradedSphere X).sphere 0 0, (schemeGlobalBigradedSphere X).simplicialCircle,
    fun h ↦ not_nonempty_schemeGlobalBigradedSphere_iso_simplicialCircle X ⟨eqToIso h⟩⟩⟩

/-- On any nonempty scheme $X$, the unshifted constant sphere family
`PaperLib.AlgebraicGeometry.trivialBigradedSphere` on $\mathbf{Ch}^\bullet(\mathrm{Mod}_{\Gamma(X,
\top)})$
violates Voevodsky's connectivity property because $\mathrm{id}_{\Gamma(X, \top)[0]} \neq 0$ at
bidegree $(1, 0)$. -/
theorem not_hasVoevodskyConnectivity_trivialBigradedSphere_schemeGlobal (X : Scheme.{u})
    [Nonempty X] :
    ¬ (trivialBigradedSphere
        (CochainComplex (ModuleCat.{u} Γ(X, ⊤)) ℤ)).HasVoevodskyConnectivity := by
  intro h
  have hid : (𝟙 (𝟙_ (CochainComplex (ModuleCat.{u} Γ(X, ⊤)) ℤ))) = 0 :=
    h (by omega : (0 : ℤ) < 1) (𝟙 _)
  let u := (schemeGlobalBigradedSphere X).unitIso
  have h0 : 𝟙 ((schemeGlobalBigradedSphere X).sphere 0 0) = 0 := by
    rw [← u.hom_inv_id, ← Category.id_comp u.inv, hid, zero_comp, comp_zero]
  exact schemeGlobalBigradedSphere_id_zero_ne_zero X h0

/-- Positive domain-authentic non-vacuity witness on the affine line
$\mathbb{A}^1_K = \mathrm{Spec}(K[X])$ over a field $K$: its global-section cochain category is
nontrivial and `PaperLib.AlgebraicGeometry.schemeGlobalBigradedSphere` satisfies
`PaperLib.AlgebraicGeometry.BigradedSphere.HasVoevodskyConnectivity`. -/
theorem exists_hasVoevodskyConnectivity_affineLine (K : Type u) [Field K] :
    ∃ (C : Type (u + 1)) (_ : Nontrivial C) (_ : Category.{u} C) (_ : MonoidalCategory C)
      (_ : Preadditive C) (sph : BigradedSphere C), sph.HasVoevodskyConnectivity := by
  have : Nonempty (Spec (.of (Polynomial K))) :=
    inferInstanceAs (Nonempty (PrimeSpectrum (Polynomial K)))
  exact ⟨CochainComplex (ModuleCat.{u} Γ(Spec (.of (Polynomial K)), ⊤)) ℤ,
    nontrivial_schemeGlobalCochainComplex (Spec (.of (Polynomial K))), inferInstance,
    inferInstance, inferInstance, schemeGlobalBigradedSphere (Spec (.of (Polynomial K))),
    hasVoevodskyConnectivity_schemeGlobalBigradedSphere (Spec (.of (Polynomial K)))⟩

/-- Negative non-tautology witness on the affine line $\mathbb{A}^1_K = \mathrm{Spec}(K[X])$ over
a field $K$: its global-section cochain category is nontrivial and
`PaperLib.AlgebraicGeometry.trivialBigradedSphere` violates
`PaperLib.AlgebraicGeometry.BigradedSphere.HasVoevodskyConnectivity`. -/
theorem exists_not_hasVoevodskyConnectivity_affineLine (K : Type u) [Field K] :
    ∃ (C : Type (u + 1)) (_ : Nontrivial C) (_ : Category.{u} C) (_ : MonoidalCategory C)
      (_ : Preadditive C) (sph : BigradedSphere C), ¬ sph.HasVoevodskyConnectivity := by
  have : Nonempty (Spec (.of (Polynomial K))) :=
    inferInstanceAs (Nonempty (PrimeSpectrum (Polynomial K)))
  exact ⟨CochainComplex (ModuleCat.{u} Γ(Spec (.of (Polynomial K)), ⊤)) ℤ,
    nontrivial_schemeGlobalCochainComplex (Spec (.of (Polynomial K))), inferInstance,
    inferInstance, inferInstance,
    trivialBigradedSphere (CochainComplex (ModuleCat.{u} Γ(Spec (.of (Polynomial K)), ⊤)) ℤ),
    not_hasVoevodskyConnectivity_trivialBigradedSphere_schemeGlobal (Spec (.of (Polynomial K)))⟩

end PaperLib.AlgebraicGeometry

end NonemptySchemeCochainWitnesses
