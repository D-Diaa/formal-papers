/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicTopology.Homotopy.FreeLoopConjugacy
public import PaperLib.RingTheory.NoncommutativeGeometry.FoxCoaction

import Mathlib.RingTheory.HopfAlgebra.Convolution
import TauCeti.Algebra.MonoidAlgebra.Antipode

/-!
# Conjugacy-Class Goldman–Turaev Modules and Free Fox Calculus

Over a commutative ring `R` and group `G`, this module develops the cyclic group-ring isomorphism
onto conjugacy classes, the transport of Van den Bergh double Poisson brackets and Massuyeau–Turaev
Fox brackets and necklace cobrackets onto the free conjugacy-class module `ConjClasses G →₀ R`,
and free-group Fox calculus with a non-abelian surface-group witness on `FreeGroup (Fin 2)`. All
results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) inside `namespace PaperLib.MonoidAlgebra`.

## Main definitions

* `PaperLib.MonoidAlgebra.monoidAlgebraToConjClasses`,
  `PaperLib.MonoidAlgebra.cyclicQuotientMonoidAlgebraEquiv`: canonical projection
  `MonoidAlgebra R G →ₗ[R] (ConjClasses G →₀ R)` and cyclic quotient linear equivalence
  `TauCeti.cyclicQuotient R (MonoidAlgebra R G) ≃ₗ[R] (ConjClasses G →₀ R)`.
* `PaperLib.MonoidAlgebra.cyclicQuotientFundamentalGroupEquiv`: topological loop-module equivalence
  `TauCeti.cyclicQuotient R (MonoidAlgebra R (FundamentalGroup X x₀)) ≃ₗ[R]
  (ContinuousMap.FreeHomotopySet Circle X →₀ R)` on path-connected spaces.
* `PaperLib.MonoidAlgebra.conjClassesBracket`, `PaperLib.MonoidAlgebra.foxConjClassesBracket`,
  `PaperLib.MonoidAlgebra.foxConjClassesNecklaceCobracket`: transported Goldman–Turaev brackets
  and necklace cobracket on `ConjClasses G →₀ R`.
* `PaperLib.MonoidAlgebra.freeRightFoxDeriv`, `PaperLib.MonoidAlgebra.antipodeLeftFoxDeriv`,
  `PaperLib.MonoidAlgebra.wedgeFoxPairing`, `PaperLib.MonoidAlgebra.freeSurfaceFoxPairing`:
  free-group right Fox derivatives, antipode-conjugate left Fox derivatives, wedge Fox pairings on
  involutive Hopf algebras, and the canonical intersection pairing on
  `MonoidAlgebra ℤ (FreeGroup (Fin 2))`.

## Main results

* `PaperLib.MonoidAlgebra.monoidAlgebraToConjClasses_mul_comm`,
  `PaperLib.MonoidAlgebra.commutatorSubmodule_le_ker_monoidAlgebraToConjClasses`,
  `PaperLib.MonoidAlgebra.monoidAlgebraToConjClasses_surjective`,
  `PaperLib.MonoidAlgebra.monoidAlgebra_antipode_involutive`: traciality, surjectivity, and
  group-ring antipode involutivity.
* `PaperLib.MonoidAlgebra.conjClassesBracket_swap_neg`,
  `PaperLib.MonoidAlgebra.conjClassesBracket_jacobi`,
  `PaperLib.MonoidAlgebra.foxConjClassesBracket_swap_neg`,
  `PaperLib.MonoidAlgebra.foxConjClassesNecklaceCobracket_comm_eq_neg`: skew-symmetry and Jacobi
  identities on `ConjClasses G →₀ R`.
* `PaperLib.MonoidAlgebra.isRightFoxDeriv_freeRightFoxDeriv`,
  `PaperLib.MonoidAlgebra.isLeftFoxDeriv_antipodeLeftFoxDeriv`,
  `PaperLib.MonoidAlgebra.isSkewFoxPairing_wedgeFoxPairing`,
  `PaperLib.MonoidAlgebra.isSkewFoxPairing_freeSurfaceFoxPairing`,
  `PaperLib.MonoidAlgebra.foxConjClassesBracket_freeSurfaceFoxPairing_ne_zero`: Fox-calculus laws
  and nontrivial evaluation `[[x₀], [x₁]] = -[x₀ x₁] ≠ 0` on `FreeGroup (Fin 2)`.

## References

* S. Montgomery, *Hopf Algebras and Their Actions on Rings* (1993), CBMS Regional Conference Series
  in Mathematics 82, Ch. 1 & Ch. 4, doi:10.1090/cbms/082, ISBN 978-0-8218-0738-5.
* [C. Kassel, *Quantum groups*][Kassel1995] (1995), Graduate Texts in Mathematics 155, Ch. III (Hopf
  algebras and Lie bialgebra structures), doi:10.1007/978-1-4612-0783-2, ISBN 0-387-94370-6,
  MR1321145.
* [A. Hatcher, *Algebraic topology*][hatcher02] (2002), Cambridge: Cambridge University Press, Ch.
  1, §1.1, ISBN 0-521-79540-0, Zbl 1044.55001.
* [S. Lang, *Algebra*][serge_lang_algebra] (2002), Graduate Texts in Mathematics, Ch. I–II (Free
  groups, conjugacy classes, and group algebras), doi:10.1007/978-1-4613-0041-0, ISBN
  978-0-387-95385-4.

## Tags

Goldman bracket, Turaev cobracket, cyclic quotient, conjugacy classes, Fox calculus,
double Poisson bracket, group Hopf algebra
-/

open scoped TensorProduct

public section

noncomputable section

namespace PaperLib

namespace MonoidAlgebra

section CyclicGoldmanModule

variable (R G : Type*) [CommRing R] [Group G]

/-- Class linear map $\mathrm{cls}_R : R[G] \to (\mathrm{Conj}(G) \to_0 R)$ sending
$\sum c_g g \mapsto \sum c_g [g]$. -/
def monoidAlgebraToConjClasses : MonoidAlgebra R G →ₗ[R] (ConjClasses G →₀ R) :=
  (Finsupp.lmapDomain R R ConjClasses.mk).comp (MonoidAlgebra.coeffLinearEquiv R).toLinearMap

/-- Definitional unfolding of `PaperLib.MonoidAlgebra.monoidAlgebraToConjClasses`. -/
theorem monoidAlgebraToConjClasses_def :
    monoidAlgebraToConjClasses R G =
      (Finsupp.lmapDomain R R ConjClasses.mk).comp
        (MonoidAlgebra.coeffLinearEquiv R).toLinearMap := by rfl

/-- Evaluation of `PaperLib.MonoidAlgebra.monoidAlgebraToConjClasses` on a single monomial `g`
with coefficient `r`. -/
@[simp, grind =]
theorem monoidAlgebraToConjClasses_single (g : G) (r : R) :
    monoidAlgebraToConjClasses R G (MonoidAlgebra.single g r) =
      Finsupp.single (ConjClasses.mk g) r := by
  have hcoeff :
      MonoidAlgebra.coeffLinearEquiv R (MonoidAlgebra.single g r) = Finsupp.single g r := rfl
  rw [monoidAlgebraToConjClasses_def, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, hcoeff,
    Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]

/-- `PaperLib.MonoidAlgebra.monoidAlgebraToConjClasses` sends `1` to the unit conjugacy class
basis vector `Finsupp.single 1 1`. -/
@[simp, grind =]
theorem monoidAlgebraToConjClasses_one :
    monoidAlgebraToConjClasses R G (1 : MonoidAlgebra R G) =
      Finsupp.single (1 : ConjClasses G) (1 : R) := by
  rw [MonoidAlgebra.one_def, monoidAlgebraToConjClasses_single]
  rfl

/-- `PaperLib.MonoidAlgebra.monoidAlgebraToConjClasses` is tracial: it takes equal values on
`a * b` and `b * a`. -/
theorem monoidAlgebraToConjClasses_mul_comm (a b : MonoidAlgebra R G) :
    monoidAlgebraToConjClasses R G (a * b) = monoidAlgebraToConjClasses R G (b * a) := by
  have hbil :
      (LinearMap.mul R (MonoidAlgebra R G)).compr₂ (monoidAlgebraToConjClasses R G) =
        (LinearMap.mul R (MonoidAlgebra R G)).flip.compr₂ (monoidAlgebraToConjClasses R G) := by
    refine MonoidAlgebra.lhom_ext' fun g₁ ↦ LinearMap.ext fun r₁ ↦
      MonoidAlgebra.lhom_ext' fun g₂ ↦ LinearMap.ext fun r₂ ↦ ?_
    have hconj : ConjClasses.mk (g₁ * g₂) = ConjClasses.mk (g₂ * g₁) :=
      ConjClasses.mk_eq_mk_iff_isConj.mpr (isConj_iff.mpr ⟨g₂, by group⟩)
    change monoidAlgebraToConjClasses R G
        (MonoidAlgebra.single g₁ r₁ * MonoidAlgebra.single g₂ r₂) =
      monoidAlgebraToConjClasses R G
        (MonoidAlgebra.single g₂ r₂ * MonoidAlgebra.single g₁ r₁)
    rw [MonoidAlgebra.single_mul_single, MonoidAlgebra.single_mul_single,
      monoidAlgebraToConjClasses_single, monoidAlgebraToConjClasses_single, mul_comm r₁ r₂,
      hconj]
  exact DFunLike.congr_fun (DFunLike.congr_fun hbil a) b

/-- `PaperLib.MonoidAlgebra.monoidAlgebraToConjClasses` vanishes on every commutator in
`MonoidAlgebra R G`. -/
theorem commutatorSubmodule_le_ker_monoidAlgebraToConjClasses :
    TauCeti.commutatorSubmodule R (MonoidAlgebra R G) ≤
      LinearMap.ker (monoidAlgebraToConjClasses R G) :=
  (TauCeti.commutatorSubmodule_le_ker_iff _).mpr (monoidAlgebraToConjClasses_mul_comm R G)

private def conjClassToCyclicQuotient :
    ConjClasses G → TauCeti.cyclicQuotient R (MonoidAlgebra R G) :=
  Quotient.lift (fun g : G ↦ Submodule.Quotient.mk (MonoidAlgebra.single g (1 : R)))
    fun g₁ g₂ h ↦ by
      obtain ⟨c, rfl⟩ := isConj_iff.mp h
      have hmk := (TauCeti.commutatorSubmodule_le_ker_iff
        (Submodule.mkQ (TauCeti.commutatorSubmodule R (MonoidAlgebra R G)))).mp
        (Submodule.ker_mkQ _).ge
        (MonoidAlgebra.single c⁻¹ (1 : R)) (MonoidAlgebra.single (c * g₁) (1 : R))
      simpa [MonoidAlgebra.single_mul_single, mul_assoc] using hmk

/-- **Cyclic Group-Ring Goldman Module Isomorphism**: for every commutative ring $R$ and group $G$,
$R[G] / [R[G], R[G]] \simeq_R (\mathrm{Conj}(G) \to_0 R)$. -/
def cyclicQuotientMonoidAlgebraEquiv :
    TauCeti.cyclicQuotient R (MonoidAlgebra R G) ≃ₗ[R] (ConjClasses G →₀ R) :=
  let fwd : TauCeti.cyclicQuotient R (MonoidAlgebra R G) →ₗ[R] (ConjClasses G →₀ R) :=
    Submodule.liftQ _ (monoidAlgebraToConjClasses R G)
      (commutatorSubmodule_le_ker_monoidAlgebraToConjClasses R G)
  let bwd : (ConjClasses G →₀ R) →ₗ[R] TauCeti.cyclicQuotient R (MonoidAlgebra R G) :=
    Finsupp.lsum R fun c : ConjClasses G ↦ LinearMap.toSpanSingleton R _
      (conjClassToCyclicQuotient R G c)
  have hcomp1 : bwd.comp fwd = LinearMap.id :=
    LinearMap.ext fun x ↦ by
      obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ x
      change (bwd.comp (fwd.comp (Submodule.mkQ _))) a = (Submodule.mkQ _) a
      refine DFunLike.congr_fun (MonoidAlgebra.lhom_ext' fun g ↦ LinearMap.ext fun r ↦ ?_) a
      simp only [LinearMap.comp_apply, MonoidAlgebra.lsingle_apply, Submodule.mkQ_apply,
        fwd, Submodule.liftQ_apply, monoidAlgebraToConjClasses_single, bwd, Finsupp.lsum_single,
        LinearMap.toSpanSingleton_apply]
      change r • Submodule.Quotient.mk (MonoidAlgebra.single g (1 : R)) =
        Submodule.Quotient.mk (MonoidAlgebra.single g r)
      rw [← Submodule.Quotient.mk_smul, MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
  have hcomp2 : fwd.comp bwd = LinearMap.id :=
    Finsupp.lhom_ext' fun c ↦ LinearMap.ext fun r ↦ by
      obtain ⟨g, rfl⟩ := ConjClasses.mk_surjective c
      simp only [LinearMap.comp_apply, LinearMap.id_apply, Finsupp.lsingle_apply, bwd,
        Finsupp.lsum_single, LinearMap.toSpanSingleton_apply]
      change fwd (r • Submodule.Quotient.mk (MonoidAlgebra.single g 1)) =
        Finsupp.single (ConjClasses.mk g) r
      rw [← Submodule.Quotient.mk_smul, MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
      exact monoidAlgebraToConjClasses_single R G g r
  { fwd with
    invFun := bwd
    left_inv := fun x ↦ DFunLike.congr_fun hcomp1 x
    right_inv := fun y ↦ DFunLike.congr_fun hcomp2 y }

/-- Forward quotient descent formula for `PaperLib.MonoidAlgebra.cyclicQuotientMonoidAlgebraEquiv`.
-/
theorem cyclicQuotientMonoidAlgebraEquiv_mk (a : MonoidAlgebra R G) :
    cyclicQuotientMonoidAlgebraEquiv R G (Submodule.Quotient.mk a) =
      monoidAlgebraToConjClasses R G a := by rfl

/-- Evaluation of `PaperLib.MonoidAlgebra.cyclicQuotientMonoidAlgebraEquiv` on a quotient
generator. -/
@[simp, grind =]
theorem cyclicQuotientMonoidAlgebraEquiv_mk_single (g : G) (r : R) :
    cyclicQuotientMonoidAlgebraEquiv R G (Submodule.Quotient.mk (MonoidAlgebra.single g r)) =
      Finsupp.single (ConjClasses.mk g) r :=
  monoidAlgebraToConjClasses_single R G g r

/-- Evaluation of `PaperLib.MonoidAlgebra.cyclicQuotientMonoidAlgebraEquiv` on the unit coset. -/
@[simp, grind =]
theorem cyclicQuotientMonoidAlgebraEquiv_mk_one :
    cyclicQuotientMonoidAlgebraEquiv R G (Submodule.Quotient.mk (1 : MonoidAlgebra R G)) =
      Finsupp.single (1 : ConjClasses G) (1 : R) :=
  monoidAlgebraToConjClasses_one R G

/-- Inverse evaluation of `PaperLib.MonoidAlgebra.cyclicQuotientMonoidAlgebraEquiv` on a basis
element. -/
@[simp, grind =]
theorem cyclicQuotientMonoidAlgebraEquiv_symm_single (g : G) (r : R) :
    (cyclicQuotientMonoidAlgebraEquiv R G).symm (Finsupp.single (ConjClasses.mk g) r) =
      Submodule.Quotient.mk (MonoidAlgebra.single g r) := by
  apply (cyclicQuotientMonoidAlgebraEquiv R G).injective
  rw [LinearEquiv.apply_symm_apply, cyclicQuotientMonoidAlgebraEquiv_mk_single]

/-- `PaperLib.MonoidAlgebra.monoidAlgebraToConjClasses` is surjective. -/
theorem monoidAlgebraToConjClasses_surjective :
    Function.Surjective (monoidAlgebraToConjClasses R G) := fun y ↦ by
  obtain ⟨a, ha⟩ := Submodule.Quotient.mk_surjective _
    ((cyclicQuotientMonoidAlgebraEquiv R G).symm y)
  refine ⟨a, ?_⟩
  rw [← cyclicQuotientMonoidAlgebraEquiv_mk, ha, LinearEquiv.apply_symm_apply]

/-- **Topological Goldman Loop-Module Isomorphism**: on a path-connected topological space $X$ with
basepoint $x_0 \in X$, $R[\pi_1(X, x_0)] / [R[\pi_1(X, x_0)], R[\pi_1(X, x_0)]] \simeq_R
([S^1, X] \to_0 R)$. -/
def cyclicQuotientFundamentalGroupEquiv (X : Type*) [TopologicalSpace X] [PathConnectedSpace X]
    (x₀ : X) :
    TauCeti.cyclicQuotient R (MonoidAlgebra R (FundamentalGroup X x₀)) ≃ₗ[R]
      (ContinuousMap.FreeHomotopySet Circle X →₀ R) :=
  (cyclicQuotientMonoidAlgebraEquiv R (FundamentalGroup X x₀)).trans
    (Finsupp.domLCongr (TopologicalSpace.freeHomotopyLoopEquiv X x₀))

/-- Definitional unfolding of `PaperLib.MonoidAlgebra.cyclicQuotientFundamentalGroupEquiv`. -/
theorem cyclicQuotientFundamentalGroupEquiv_def (X : Type*) [TopologicalSpace X]
    [PathConnectedSpace X] (x₀ : X) :
    cyclicQuotientFundamentalGroupEquiv R X x₀ =
      (cyclicQuotientMonoidAlgebraEquiv R (FundamentalGroup X x₀)).trans
        (Finsupp.domLCongr (TopologicalSpace.freeHomotopyLoopEquiv X x₀)) := by rfl

/-- Pointwise evaluation of `PaperLib.MonoidAlgebra.cyclicQuotientFundamentalGroupEquiv`. -/
@[grind =]
theorem cyclicQuotientFundamentalGroupEquiv_apply (X : Type*) [TopologicalSpace X]
    [PathConnectedSpace X] (x₀ : X)
    (q : TauCeti.cyclicQuotient R (MonoidAlgebra R (FundamentalGroup X x₀))) :
    cyclicQuotientFundamentalGroupEquiv R X x₀ q =
      Finsupp.domLCongr (R := R) (TopologicalSpace.freeHomotopyLoopEquiv X x₀)
        (cyclicQuotientMonoidAlgebraEquiv R (FundamentalGroup X x₀) q) := by rfl

/-- Evaluation of `PaperLib.MonoidAlgebra.cyclicQuotientFundamentalGroupEquiv` on a based-loop
quotient generator. -/
@[simp, grind =]
theorem cyclicQuotientFundamentalGroupEquiv_mk_single (X : Type*) [TopologicalSpace X]
    [PathConnectedSpace X] (x₀ : X) (g : FundamentalGroup X x₀) (r : R) :
    cyclicQuotientFundamentalGroupEquiv R X x₀
        (Submodule.Quotient.mk (MonoidAlgebra.single g r)) =
      Finsupp.single (TopologicalSpace.freeHomotopyLoopMap X x₀ (ConjClasses.mk g)) r := by
  rw [cyclicQuotientFundamentalGroupEquiv_apply, cyclicQuotientMonoidAlgebraEquiv_mk_single,
    Finsupp.domLCongr_single, TopologicalSpace.freeHomotopyLoopEquiv_apply]

/-- Inverse evaluation of `PaperLib.MonoidAlgebra.cyclicQuotientFundamentalGroupEquiv` on a free
homotopy loop basis element. -/
@[simp, grind =]
theorem cyclicQuotientFundamentalGroupEquiv_symm_single (X : Type*) [TopologicalSpace X]
    [PathConnectedSpace X] (x₀ : X) (g : FundamentalGroup X x₀) (r : R) :
    (cyclicQuotientFundamentalGroupEquiv R X x₀).symm
        (Finsupp.single (TopologicalSpace.freeHomotopyLoopMap X x₀ (ConjClasses.mk g)) r) =
      Submodule.Quotient.mk (MonoidAlgebra.single g r) := by
  apply (cyclicQuotientFundamentalGroupEquiv R X x₀).injective
  rw [LinearEquiv.apply_symm_apply, cyclicQuotientFundamentalGroupEquiv_mk_single]

/-- Every group Hopf algebra `MonoidAlgebra R G` has involutive antipode ($S(S(x)) = x$). -/
theorem monoidAlgebra_antipode_involutive :
    Function.Involutive (HopfAlgebra.antipode R (A := MonoidAlgebra R G)) :=
  fun x ↦ _root_.MonoidAlgebra.antipode_antipode x

variable {R G}

/-- Transport of a Van den Bergh double bracket `B` on `MonoidAlgebra R G` across
`cyclicQuotientMonoidAlgebraEquiv` onto the free conjugacy-class module `ConjClasses G →₀ R`. -/
def conjClassesBracket
    {B : MonoidAlgebra R G →ₗ[R] MonoidAlgebra R G →ₗ[R]
      (MonoidAlgebra R G ⊗[R] MonoidAlgebra R G)}
    (hB : TauCeti.IsDoubleBracket B) :
    (ConjClasses G →₀ R) →ₗ[R] (ConjClasses G →₀ R) →ₗ[R] (ConjClasses G →₀ R) where
  toFun x := (cyclicQuotientMonoidAlgebraEquiv R G).toLinearMap.comp
    ((hB.cyclicBracket ((cyclicQuotientMonoidAlgebraEquiv R G).symm x)).comp
      (cyclicQuotientMonoidAlgebraEquiv R G).symm.toLinearMap)
  map_add' x y := by ext z; simp
  map_smul' r x := by ext z; simp

/-- Pointwise evaluation of `PaperLib.MonoidAlgebra.conjClassesBracket`. -/
@[grind =]
theorem conjClassesBracket_apply
    {B : MonoidAlgebra R G →ₗ[R] MonoidAlgebra R G →ₗ[R]
      (MonoidAlgebra R G ⊗[R] MonoidAlgebra R G)}
    (hB : TauCeti.IsDoubleBracket B) (x y : ConjClasses G →₀ R) :
    conjClassesBracket hB x y =
      cyclicQuotientMonoidAlgebraEquiv R G
        (hB.cyclicBracket ((cyclicQuotientMonoidAlgebraEquiv R G).symm x)
          ((cyclicQuotientMonoidAlgebraEquiv R G).symm y)) := by rfl

/-- Evaluation of `PaperLib.MonoidAlgebra.conjClassesBracket` on two conjugacy-class basis
elements. -/
@[grind =]
theorem conjClassesBracket_apply_single
    {B : MonoidAlgebra R G →ₗ[R] MonoidAlgebra R G →ₗ[R]
      (MonoidAlgebra R G ⊗[R] MonoidAlgebra R G)}
    (hB : TauCeti.IsDoubleBracket B) (g₁ g₂ : G) :
    conjClassesBracket hB (Finsupp.single (ConjClasses.mk g₁) 1)
        (Finsupp.single (ConjClasses.mk g₂) 1) =
      monoidAlgebraToConjClasses R G
        (TauCeti.singleBracket B (MonoidAlgebra.single g₁ 1) (MonoidAlgebra.single g₂ 1)) := by
  rw [conjClassesBracket_apply, cyclicQuotientMonoidAlgebraEquiv_symm_single,
    cyclicQuotientMonoidAlgebraEquiv_symm_single, hB.cyclicBracket_mk]
  rfl

/-- Skew-symmetry of `PaperLib.MonoidAlgebra.conjClassesBracket`. -/
theorem conjClassesBracket_swap_neg
    {B : MonoidAlgebra R G →ₗ[R] MonoidAlgebra R G →ₗ[R]
      (MonoidAlgebra R G ⊗[R] MonoidAlgebra R G)}
    (hB : TauCeti.IsDoubleBracket B) (x y : ConjClasses G →₀ R) :
    conjClassesBracket hB x y = -conjClassesBracket hB y x := by
  rw [conjClassesBracket_apply, conjClassesBracket_apply, hB.cyclicBracket_skew, map_neg]

private lemma symm_single_one_eq_smul_mk (r : R) :
    (cyclicQuotientMonoidAlgebraEquiv R G).symm (Finsupp.single (1 : ConjClasses G) r) =
      r • Submodule.Quotient.mk (1 : MonoidAlgebra R G) := by
  rw [MonoidAlgebra.one_def, ← Submodule.Quotient.mk_smul, MonoidAlgebra.smul_single,
    smul_eq_mul, mul_one]
  exact cyclicQuotientMonoidAlgebraEquiv_symm_single R G 1 r

/-- `PaperLib.MonoidAlgebra.conjClassesBracket` vanishes when the first slot is a scalar multiple
of the trivial conjugacy class. -/
@[simp, grind =]
theorem conjClassesBracket_one_left
    {B : MonoidAlgebra R G →ₗ[R] MonoidAlgebra R G →ₗ[R]
      (MonoidAlgebra R G ⊗[R] MonoidAlgebra R G)}
    (hB : TauCeti.IsDoubleBracket B) (r : R) (y : ConjClasses G →₀ R) :
    conjClassesBracket hB (Finsupp.single (1 : ConjClasses G) r) y = 0 := by
  obtain ⟨b, hb⟩ := Submodule.Quotient.mk_surjective _
    ((cyclicQuotientMonoidAlgebraEquiv R G).symm y)
  rw [conjClassesBracket_apply, symm_single_one_eq_smul_mk, ← hb, map_smul, LinearMap.smul_apply,
    hB.cyclicBracket_mk, hB.singleBracket_map_one_left, Submodule.Quotient.mk_zero, smul_zero,
    map_zero]

/-- `PaperLib.MonoidAlgebra.conjClassesBracket` vanishes when the second slot is a scalar multiple
of the trivial conjugacy class. -/
@[simp, grind =]
theorem conjClassesBracket_one_right
    {B : MonoidAlgebra R G →ₗ[R] MonoidAlgebra R G →ₗ[R]
      (MonoidAlgebra R G ⊗[R] MonoidAlgebra R G)}
    (hB : TauCeti.IsDoubleBracket B) (x : ConjClasses G →₀ R) (r : R) :
    conjClassesBracket hB x (Finsupp.single (1 : ConjClasses G) r) = 0 := by
  rw [conjClassesBracket_swap_neg, conjClassesBracket_one_left, neg_zero]

/-- **Jacobi Identity on `ConjClasses G →₀ R`** for any double Poisson bracket on $R[G]$. -/
theorem conjClassesBracket_jacobi
    {B : MonoidAlgebra R G →ₗ[R] MonoidAlgebra R G →ₗ[R]
      (MonoidAlgebra R G ⊗[R] MonoidAlgebra R G)}
    (hB : TauCeti.IsDoublePoissonBracket B) (x y z : ConjClasses G →₀ R) :
    conjClassesBracket hB.toIsDoubleBracket x (conjClassesBracket hB.toIsDoubleBracket y z) +
      conjClassesBracket hB.toIsDoubleBracket y (conjClassesBracket hB.toIsDoubleBracket z x) +
      conjClassesBracket hB.toIsDoubleBracket z (conjClassesBracket hB.toIsDoubleBracket x y) =
      0 := by
  simp only [conjClassesBracket_apply, LinearEquiv.symm_apply_apply, ← map_add]
  rw [hB.cyclicBracket_jacobi, map_zero]

/-- **Massuyeau–Turaev Fox Goldman Bracket** on `ConjClasses G →₀ R` induced by a skew-symmetric
Fox pairing $\rho$ on `MonoidAlgebra R G`. -/
def foxConjClassesBracket
    {ρ : MonoidAlgebra R G →ₗ[R] MonoidAlgebra R G →ₗ[R] MonoidAlgebra R G}
    (hρ : TauCeti.IsSkewFoxPairing R ρ) :
    (ConjClasses G →₀ R) →ₗ[R] (ConjClasses G →₀ R) →ₗ[R] (ConjClasses G →₀ R) :=
  conjClassesBracket
    (TauCeti.isDoubleBracket_foxDoubleBracket R (monoidAlgebra_antipode_involutive R G) hρ)

/-- Definitional unfolding of `PaperLib.MonoidAlgebra.foxConjClassesBracket`. -/
theorem foxConjClassesBracket_def
    {ρ : MonoidAlgebra R G →ₗ[R] MonoidAlgebra R G →ₗ[R] MonoidAlgebra R G}
    (hρ : TauCeti.IsSkewFoxPairing R ρ) :
    foxConjClassesBracket hρ =
      conjClassesBracket
        (TauCeti.isDoubleBracket_foxDoubleBracket R
          (monoidAlgebra_antipode_involutive R G) hρ) := by rfl

/-- Evaluation of `PaperLib.MonoidAlgebra.foxConjClassesBracket` on two conjugacy-class basis
elements. -/
@[grind =]
theorem foxConjClassesBracket_apply_single
    {ρ : MonoidAlgebra R G →ₗ[R] MonoidAlgebra R G →ₗ[R] MonoidAlgebra R G}
    (hρ : TauCeti.IsSkewFoxPairing R ρ) (g₁ g₂ : G) :
    foxConjClassesBracket hρ (Finsupp.single (ConjClasses.mk g₁) 1)
        (Finsupp.single (ConjClasses.mk g₂) 1) =
      monoidAlgebraToConjClasses R G
        (TauCeti.foxBracket R ρ (MonoidAlgebra.single g₁ 1) (MonoidAlgebra.single g₂ 1)) := by
  rw [foxConjClassesBracket_def, conjClassesBracket_apply_single, ← TauCeti.foxBracket_def]

/-- Skew-symmetry of `PaperLib.MonoidAlgebra.foxConjClassesBracket`. -/
theorem foxConjClassesBracket_swap_neg
    {ρ : MonoidAlgebra R G →ₗ[R] MonoidAlgebra R G →ₗ[R] MonoidAlgebra R G}
    (hρ : TauCeti.IsSkewFoxPairing R ρ) (x y : ConjClasses G →₀ R) :
    foxConjClassesBracket hρ x y = -foxConjClassesBracket hρ y x :=
  conjClassesBracket_swap_neg _ x y

/-- **Massuyeau–Turaev Necklace Cobracket** on `ConjClasses G →₀ R` induced by a skew-symmetric Fox
pairing $\rho$ and quasi-derivation $\bar\mu$ on `MonoidAlgebra R G`. -/
def foxConjClassesNecklaceCobracket
    {ρ : MonoidAlgebra R G →ₗ[R] MonoidAlgebra R G →ₗ[R] MonoidAlgebra R G}
    {μBar : MonoidAlgebra R G →ₗ[R] MonoidAlgebra R G}
    (hρ : TauCeti.IsSkewFoxPairing R ρ) (hμ : TauCeti.IsQuasiDerivation R ρ μBar) :
    (ConjClasses G →₀ R) →ₗ[R] ((ConjClasses G →₀ R) ⊗[R] (ConjClasses G →₀ R)) :=
  let e := cyclicQuotientMonoidAlgebraEquiv R G
  (TensorProduct.map e.toLinearMap e.toLinearMap).comp
    ((TauCeti.quasiDerivNecklaceCobracket R (monoidAlgebra_antipode_involutive R G) hρ hμ).comp
      e.symm.toLinearMap)

/-- Definitional unfolding of `PaperLib.MonoidAlgebra.foxConjClassesNecklaceCobracket`. -/
theorem foxConjClassesNecklaceCobracket_def
    {ρ : MonoidAlgebra R G →ₗ[R] MonoidAlgebra R G →ₗ[R] MonoidAlgebra R G}
    {μBar : MonoidAlgebra R G →ₗ[R] MonoidAlgebra R G}
    (hρ : TauCeti.IsSkewFoxPairing R ρ) (hμ : TauCeti.IsQuasiDerivation R ρ μBar) :
    foxConjClassesNecklaceCobracket hρ hμ =
      (TensorProduct.map (cyclicQuotientMonoidAlgebraEquiv R G).toLinearMap
        (cyclicQuotientMonoidAlgebraEquiv R G).toLinearMap).comp
        ((TauCeti.quasiDerivNecklaceCobracket R
          (monoidAlgebra_antipode_involutive R G) hρ hμ).comp
          (cyclicQuotientMonoidAlgebraEquiv R G).symm.toLinearMap) := by rfl

/-- Pointwise evaluation of `PaperLib.MonoidAlgebra.foxConjClassesNecklaceCobracket`. -/
@[grind =]
theorem foxConjClassesNecklaceCobracket_apply
    {ρ : MonoidAlgebra R G →ₗ[R] MonoidAlgebra R G →ₗ[R] MonoidAlgebra R G}
    {μBar : MonoidAlgebra R G →ₗ[R] MonoidAlgebra R G}
    (hρ : TauCeti.IsSkewFoxPairing R ρ) (hμ : TauCeti.IsQuasiDerivation R ρ μBar)
    (x : ConjClasses G →₀ R) :
    foxConjClassesNecklaceCobracket hρ hμ x =
      TensorProduct.map (cyclicQuotientMonoidAlgebraEquiv R G).toLinearMap
        (cyclicQuotientMonoidAlgebraEquiv R G).toLinearMap
        (TauCeti.quasiDerivNecklaceCobracket R (monoidAlgebra_antipode_involutive R G) hρ hμ
          ((cyclicQuotientMonoidAlgebraEquiv R G).symm x)) := by rfl

/-- Skew-symmetry $\tau(\delta(x)) = -\delta(x)$ of `foxConjClassesNecklaceCobracket` on
`ConjClasses G →₀ R`. -/
theorem foxConjClassesNecklaceCobracket_comm_eq_neg
    {ρ : MonoidAlgebra R G →ₗ[R] MonoidAlgebra R G →ₗ[R] MonoidAlgebra R G}
    {μBar : MonoidAlgebra R G →ₗ[R] MonoidAlgebra R G}
    (hρ : TauCeti.IsSkewFoxPairing R ρ) (hμ : TauCeti.IsQuasiDerivation R ρ μBar)
    (x : ConjClasses G →₀ R) :
    TensorProduct.comm R (ConjClasses G →₀ R) (ConjClasses G →₀ R)
        (foxConjClassesNecklaceCobracket hρ hμ x) =
      -foxConjClassesNecklaceCobracket hρ hμ x := by
  let e := cyclicQuotientMonoidAlgebraEquiv R G
  set u := TauCeti.quasiDerivNecklaceCobracket R
    (monoidAlgebra_antipode_involutive R G) hρ hμ (e.symm x)
  have hlin : (TensorProduct.comm R (ConjClasses G →₀ R) (ConjClasses G →₀ R)).toLinearMap.comp
      (TensorProduct.map e.toLinearMap e.toLinearMap) =
      (TensorProduct.map e.toLinearMap e.toLinearMap).comp
        (TensorProduct.comm R (TauCeti.cyclicQuotient R (MonoidAlgebra R G))
          (TauCeti.cyclicQuotient R (MonoidAlgebra R G))).toLinearMap :=
    TensorProduct.ext' fun _ _ ↦ rfl
  change (TensorProduct.comm R (ConjClasses G →₀ R) (ConjClasses G →₀ R)).toLinearMap
      (TensorProduct.map e.toLinearMap e.toLinearMap u) =
    -TensorProduct.map e.toLinearMap e.toLinearMap u
  rw [← LinearMap.comp_apply, hlin, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    TauCeti.quasiDerivNecklaceCobracket_skew R
      (monoidAlgebra_antipode_involutive R G) hρ hμ, map_neg]

end CyclicGoldmanModule

/-! ### Free-Group Fox Calculus and Non-Abelian Surface Witness -/

section FreeFoxCalculus

private structure FoxSemidirect (R G : Type*) [CommRing R] [Group G] where
  grp : G
  alg : MonoidAlgebra R G

private instance instGroupFoxSemidirect (R G : Type*) [CommRing R] [Group G] :
    Group (FoxSemidirect R G) where
  one := ⟨1, 0⟩
  mul x y := ⟨x.grp * y.grp, x.alg * MonoidAlgebra.single y.grp 1 + y.alg⟩
  inv x := ⟨x.grp⁻¹, -(x.alg * MonoidAlgebra.single x.grp⁻¹ 1)⟩
  mul_assoc x y z := by
    cases x; cases y; cases z
    refine congrArg₂ FoxSemidirect.mk (mul_assoc _ _ _) ?_
    change (_ * _ + _) * _ + _ = _ * _ + (_ * _ + _)
    rw [add_mul, mul_assoc, MonoidAlgebra.single_mul_single, one_mul, add_assoc]
    rfl
  one_mul x := by
    cases x with | mk g a =>
    refine congrArg₂ FoxSemidirect.mk (one_mul g) ?_
    change 0 * MonoidAlgebra.single g 1 + a = a
    rw [zero_mul, zero_add]
  mul_one x := by
    cases x with | mk g a =>
    refine congrArg₂ FoxSemidirect.mk (mul_one g) ?_
    change a * MonoidAlgebra.single 1 1 + 0 = a
    rw [← MonoidAlgebra.one_def, mul_one, add_zero]
  inv_mul_cancel x := by
    cases x with | mk g a =>
    refine congrArg₂ FoxSemidirect.mk (inv_mul_cancel g) ?_
    change -(a * MonoidAlgebra.single g⁻¹ 1) * MonoidAlgebra.single g 1 + a = 0
    rw [neg_mul, mul_assoc, MonoidAlgebra.single_mul_single, inv_mul_cancel, one_mul,
      ← MonoidAlgebra.one_def, mul_one, neg_add_cancel]

/-- Free-calculus right Fox derivative $\frac{\partial^R}{\partial x_i}$ on
`MonoidAlgebra R (FreeGroup α)` satisfying $d_i(g h) = d_i(g) h + \varepsilon(g) d_i(h)$ and
$d_i(x_j) = \delta_{ij} \cdot 1$. -/
def freeRightFoxDeriv (R : Type*) {α : Type*} [CommRing R] [DecidableEq α] (i : α) :
    MonoidAlgebra R (FreeGroup α) →ₗ[R] MonoidAlgebra R (FreeGroup α) :=
  let φ : FreeGroup α →* FoxSemidirect R (FreeGroup α) :=
    FreeGroup.lift fun j : α ↦ ⟨FreeGroup.of j, if j = i then 1 else 0⟩
  (Finsupp.lsum R fun g : FreeGroup α ↦ LinearMap.toSpanSingleton R _ (φ g).alg).comp
    (MonoidAlgebra.coeffLinearEquiv R).toLinearMap

private lemma freeRightFoxDeriv_grp_eq (R : Type*) {α : Type*} [CommRing R] [DecidableEq α]
    (i : α) (g : FreeGroup α) :
    (FreeGroup.lift (fun j : α ↦ (⟨FreeGroup.of j, if j = i then 1 else 0⟩ :
      FoxSemidirect R (FreeGroup α))) g).grp = g := by
  let φ : FreeGroup α →* FoxSemidirect R (FreeGroup α) :=
    FreeGroup.lift fun j : α ↦ ⟨FreeGroup.of j, if j = i then 1 else 0⟩
  change (φ g).grp = g
  induction g using FreeGroup.induction_on with
  | one => rfl
  | of j => simp [φ]
  | inv_of j ih => rw [map_inv]; exact congrArg Inv.inv ih
  | mul x y hx hy => rw [map_mul]; exact congrArg₂ (· * ·) hx hy

/-- `PaperLib.MonoidAlgebra.freeRightFoxDeriv` vanishes on `1`. -/
@[simp, grind =]
theorem freeRightFoxDeriv_one (R : Type*) {α : Type*} [CommRing R] [DecidableEq α] (i : α) :
    freeRightFoxDeriv R i (1 : MonoidAlgebra R (FreeGroup α)) = 0 := by
  have h1 : MonoidAlgebra.coeffLinearEquiv R (1 : MonoidAlgebra R (FreeGroup α)) =
      Finsupp.single 1 (1 : R) := by
    rw [MonoidAlgebra.one_def]
    rfl
  simp only [freeRightFoxDeriv, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, h1,
    Finsupp.lsum_single, LinearMap.toSpanSingleton_apply, map_one, one_smul]
  rfl

/-- Evaluation of `PaperLib.MonoidAlgebra.freeRightFoxDeriv` on a free-group generator. -/
@[simp, grind =]
theorem freeRightFoxDeriv_single_of (R : Type*) {α : Type*} [CommRing R] [DecidableEq α]
    (i j : α) :
    freeRightFoxDeriv R i (MonoidAlgebra.single (FreeGroup.of j) 1) =
      if j = i then 1 else 0 := by
  have h1 : MonoidAlgebra.coeffLinearEquiv R
      (MonoidAlgebra.single (FreeGroup.of j) (1 : R)) = Finsupp.single (FreeGroup.of j) 1 := rfl
  simp [freeRightFoxDeriv, h1]

/-- `PaperLib.MonoidAlgebra.freeRightFoxDeriv R i` is a right Fox derivative on
`MonoidAlgebra R (FreeGroup α)`. -/
theorem isRightFoxDeriv_freeRightFoxDeriv (R : Type*) {α : Type*} [CommRing R] [DecidableEq α]
    (i : α) :
    TauCeti.IsRightFoxDeriv R (freeRightFoxDeriv R i) := by
  rw [TauCeti.isRightFoxDeriv_iff]
  let A := MonoidAlgebra R (FreeGroup α)
  let φ : FreeGroup α →* FoxSemidirect R (FreeGroup α) :=
    FreeGroup.lift fun j : α ↦ ⟨FreeGroup.of j, if j = i then 1 else 0⟩
  let d : A →ₗ[R] A := freeRightFoxDeriv R i
  have hsingle : ∀ g : FreeGroup α, ∀ r : R, d (MonoidAlgebra.single g r) = r • (φ g).alg := by
    intro g r
    have h1 : MonoidAlgebra.coeffLinearEquiv R (MonoidAlgebra.single g r) =
      Finsupp.single g r := rfl
    simp [d, freeRightFoxDeriv, φ, h1]
  let lhs : A →ₗ[R] A →ₗ[R] A := (LinearMap.mul R A).compr₂ d
  let rhs : A →ₗ[R] A →ₗ[R] A :=
    (LinearMap.mul R A).compl₁₂ d LinearMap.id + (Coalgebra.counit (R := R)).smulRight d
  have hbil : lhs = rhs := by
    refine MonoidAlgebra.lhom_ext' fun g₁ ↦ LinearMap.ext fun r₁ ↦
      MonoidAlgebra.lhom_ext' fun g₂ ↦ LinearMap.ext fun r₂ ↦ ?_
    change d (MonoidAlgebra.single g₁ r₁ * MonoidAlgebra.single g₂ r₂) =
      d (MonoidAlgebra.single g₁ r₁) * MonoidAlgebra.single g₂ r₂ +
        Coalgebra.counit (R := R) (MonoidAlgebra.single g₁ r₁) • d (MonoidAlgebra.single g₂ r₂)
    rw [MonoidAlgebra.single_mul_single, hsingle, hsingle, hsingle, MonoidAlgebra.counit_single,
      show Coalgebra.counit (R := R) r₁ = r₁ from rfl, map_mul]
    have hg₂ : (φ g₂).grp = g₂ := freeRightFoxDeriv_grp_eq R i g₂
    have hs₂ : MonoidAlgebra.single g₂ r₂ = r₂ • MonoidAlgebra.single g₂ (1 : R) := by
      rw [MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
    change (r₁ * r₂) • ((φ g₁).alg * MonoidAlgebra.single (φ g₂).grp 1 + (φ g₂).alg) = _
    rw [hg₂, hs₂, smul_add, mul_smul_comm, smul_mul_assoc, smul_smul, smul_smul, mul_comm r₂ r₁]
  intro a b
  exact DFunLike.congr_fun (DFunLike.congr_fun hbil a) b

/-- Inversion formula for `PaperLib.MonoidAlgebra.freeRightFoxDeriv` on group monomials
`MonoidAlgebra.single g⁻¹ 1`. -/
theorem freeRightFoxDeriv_single_inv (R : Type*) {α : Type*} [CommRing R] [DecidableEq α]
    (i : α) (g : FreeGroup α) :
    freeRightFoxDeriv R i (MonoidAlgebra.single g⁻¹ (1 : R)) =
      -(freeRightFoxDeriv R i (MonoidAlgebra.single g (1 : R)) *
        MonoidAlgebra.single g⁻¹ (1 : R)) := by
  have hd := isRightFoxDeriv_freeRightFoxDeriv R i
  have hmul : MonoidAlgebra.single g⁻¹ (1 : R) * MonoidAlgebra.single g (1 : R) = 1 := by
    simp [MonoidAlgebra.single_mul_single, MonoidAlgebra.one_def]
  have hmul' : MonoidAlgebra.single g (1 : R) * MonoidAlgebra.single g⁻¹ (1 : R) = 1 := by
    simp [MonoidAlgebra.single_mul_single, MonoidAlgebra.one_def]
  have h1 := hd.map_mul (MonoidAlgebra.single g⁻¹ (1 : R)) (MonoidAlgebra.single g (1 : R))
  rw [hmul, hd.map_one, MonoidAlgebra.counit_single,
    show Coalgebra.counit (R := R) (1 : R) = 1 from rfl, one_smul] at h1
  have hright := congrArg (· * MonoidAlgebra.single g⁻¹ (1 : R)) h1
  simp only [zero_mul, add_mul, mul_assoc, hmul', mul_one] at hright
  exact eq_neg_of_add_eq_zero_left hright.symm

/-- Evaluation of `PaperLib.MonoidAlgebra.freeRightFoxDeriv` on an inverted free-group
generator. -/
@[simp, grind =]
theorem freeRightFoxDeriv_single_inv_of (R : Type*) {α : Type*} [CommRing R] [DecidableEq α]
    (i j : α) :
    freeRightFoxDeriv R i (MonoidAlgebra.single (FreeGroup.of j)⁻¹ (1 : R)) =
      if j = i then -MonoidAlgebra.single (FreeGroup.of j)⁻¹ (1 : R) else 0 := by
  rw [freeRightFoxDeriv_single_inv, freeRightFoxDeriv_single_of]
  split_ifs <;> simp

/-- Antipode-conjugate left Fox derivative $a \mapsto S(d(S(a)))$ associated to any right Fox
derivative $d$ on an involutive Hopf algebra. -/
def antipodeLeftFoxDeriv (R : Type*) {A : Type*} [CommRing R] [Ring A] [HopfAlgebra R A]
    (d : A →ₗ[R] A) : A →ₗ[R] A :=
  (HopfAlgebra.antipode R).comp (d.comp (HopfAlgebra.antipode R))

/-- Pointwise evaluation of `PaperLib.MonoidAlgebra.antipodeLeftFoxDeriv`. -/
@[grind =]
theorem antipodeLeftFoxDeriv_apply (R : Type*) {A : Type*} [CommRing R] [Ring A] [HopfAlgebra R A]
    (d : A →ₗ[R] A) (a : A) :
    antipodeLeftFoxDeriv R d a = HopfAlgebra.antipode R (d (HopfAlgebra.antipode R a)) := by rfl

/-- `PaperLib.MonoidAlgebra.antipodeLeftFoxDeriv` vanishes on `0`. -/
@[simp, grind =]
theorem antipodeLeftFoxDeriv_zero (R : Type*) {A : Type*} [CommRing R] [Ring A] [HopfAlgebra R A] :
    antipodeLeftFoxDeriv R (0 : A →ₗ[R] A) = 0 := by
  ext a
  simp [antipodeLeftFoxDeriv_apply]

/-- Evaluation of `PaperLib.MonoidAlgebra.antipodeLeftFoxDeriv R d` on `HopfAlgebra.antipode R a`
when the antipode is involutive. -/
theorem antipodeLeftFoxDeriv_antipode (R : Type*) {A : Type*} [CommRing R] [Ring A]
    [HopfAlgebra R A] (hS : Function.Involutive (HopfAlgebra.antipode R (A := A)))
    (d : A →ₗ[R] A) (a : A) :
    antipodeLeftFoxDeriv R d (HopfAlgebra.antipode R a) = HopfAlgebra.antipode R (d a) := by
  rw [antipodeLeftFoxDeriv_apply, hS a]

/-- `PaperLib.MonoidAlgebra.antipodeLeftFoxDeriv R` is an involution on linear endomorphisms when
the Hopf antipode is involutive. -/
@[simp, grind =]
theorem antipodeLeftFoxDeriv_antipodeLeftFoxDeriv (R : Type*) {A : Type*} [CommRing R] [Ring A]
    [HopfAlgebra R A] (hS : Function.Involutive (HopfAlgebra.antipode R (A := A)))
    (d : A →ₗ[R] A) :
    antipodeLeftFoxDeriv R (antipodeLeftFoxDeriv R d) = d := by
  ext a
  rw [antipodeLeftFoxDeriv_apply, antipodeLeftFoxDeriv_apply, hS a, hS (d a)]

/-- On an involutive Hopf algebra, `antipodeLeftFoxDeriv R d` is a left Fox derivative whenever
`d` is a right Fox derivative. -/
theorem isLeftFoxDeriv_antipodeLeftFoxDeriv (R : Type*) {A : Type*} [CommRing R] [Ring A]
    [HopfAlgebra R A] (hS : Function.Involutive (HopfAlgebra.antipode R (A := A)))
    {d : A →ₗ[R] A} (hd : TauCeti.IsRightFoxDeriv R d) :
    TauCeti.IsLeftFoxDeriv R (antipodeLeftFoxDeriv R d) := by
  rw [TauCeti.isLeftFoxDeriv_iff]
  intro a b
  simp only [antipodeLeftFoxDeriv_apply, HopfAlgebra.antipode_mul_antidistrib, hd.map_mul,
    map_add, map_smul, HopfAlgebra.counit_antipode, hS a]

/-- Tensor-wedge skew-symmetric Fox pairing $\rho(a, b) = d_1^L(a) d_2^R(b) - d_2^L(a) d_1^R(b)$
built from any two right Fox derivatives $d_1, d_2$ on an involutive Hopf algebra. -/
def wedgeFoxPairing (R : Type*) {A : Type*} [CommRing R] [Ring A] [HopfAlgebra R A]
    (d₁ d₂ : A →ₗ[R] A) : A →ₗ[R] A →ₗ[R] A :=
  (LinearMap.mul R A).compl₁₂ (antipodeLeftFoxDeriv R d₁) d₂ +
    -(LinearMap.mul R A).compl₁₂ (antipodeLeftFoxDeriv R d₂) d₁

/-- Pointwise evaluation of `PaperLib.MonoidAlgebra.wedgeFoxPairing`. -/
@[grind =]
theorem wedgeFoxPairing_apply (R : Type*) {A : Type*} [CommRing R] [Ring A] [HopfAlgebra R A]
    (d₁ d₂ : A →ₗ[R] A) (a b : A) :
    wedgeFoxPairing R d₁ d₂ a b =
      antipodeLeftFoxDeriv R d₁ a * d₂ b - antipodeLeftFoxDeriv R d₂ a * d₁ b := by
  change antipodeLeftFoxDeriv R d₁ a * d₂ b + -(antipodeLeftFoxDeriv R d₂ a * d₁ b) = _
  rw [sub_eq_add_neg]

/-- `PaperLib.MonoidAlgebra.wedgeFoxPairing` vanishes when its first derivation argument is `0`.
-/
@[simp, grind =]
theorem wedgeFoxPairing_zero_left (R : Type*) {A : Type*} [CommRing R] [Ring A] [HopfAlgebra R A]
    (d₂ : A →ₗ[R] A) :
    wedgeFoxPairing R (0 : A →ₗ[R] A) d₂ = 0 := by
  ext a b
  simp [wedgeFoxPairing_apply]

/-- `PaperLib.MonoidAlgebra.wedgeFoxPairing` vanishes when its second derivation argument is `0`.
-/
@[simp, grind =]
theorem wedgeFoxPairing_zero_right (R : Type*) {A : Type*} [CommRing R] [Ring A] [HopfAlgebra R A]
    (d₁ : A →ₗ[R] A) :
    wedgeFoxPairing R d₁ (0 : A →ₗ[R] A) = 0 := by
  ext a b
  simp [wedgeFoxPairing_apply]

/-- `PaperLib.MonoidAlgebra.wedgeFoxPairing` is alternating in its derivation arguments. -/
@[simp, grind =]
theorem wedgeFoxPairing_self (R : Type*) {A : Type*} [CommRing R] [Ring A] [HopfAlgebra R A]
    (d : A →ₗ[R] A) :
    wedgeFoxPairing R d d = 0 := by
  ext a b
  simp [wedgeFoxPairing_apply]

/-- Antisymmetry of `PaperLib.MonoidAlgebra.wedgeFoxPairing` under swapping its two derivation
arguments. -/
theorem wedgeFoxPairing_swap (R : Type*) {A : Type*} [CommRing R] [Ring A] [HopfAlgebra R A]
    (d₁ d₂ : A →ₗ[R] A) :
    wedgeFoxPairing R d₂ d₁ = -wedgeFoxPairing R d₁ d₂ := by
  ext a b
  simp [wedgeFoxPairing_apply, neg_sub]

/-- `wedgeFoxPairing R d₁ d₂` is a skew-symmetric Fox pairing on any involutive Hopf algebra. -/
theorem isSkewFoxPairing_wedgeFoxPairing (R : Type*) {A : Type*} [CommRing R] [Ring A]
    [HopfAlgebra R A] (hS : Function.Involutive (HopfAlgebra.antipode R (A := A)))
    {d₁ d₂ : A →ₗ[R] A} (hd₁ : TauCeti.IsRightFoxDeriv R d₁)
    (hd₂ : TauCeti.IsRightFoxDeriv R d₂) :
    TauCeti.IsSkewFoxPairing R (wedgeFoxPairing R d₁ d₂) := by
  have hprod : ∀ {u v : A →ₗ[R] A}, TauCeti.IsLeftFoxDeriv R u → TauCeti.IsRightFoxDeriv R v →
      TauCeti.IsFoxPairing R ((LinearMap.mul R A).compl₁₂ u v) := fun hu hv ↦ by
    rw [TauCeti.isFoxPairing_iff]
    refine ⟨fun a b c ↦ ?_, fun a b c ↦ ?_⟩
    · simp only [LinearMap.compl₁₂_apply, LinearMap.mul_apply', hu.map_mul, add_mul, mul_assoc,
        smul_mul_assoc]
    · simp only [LinearMap.compl₁₂_apply, LinearMap.mul_apply', hv.map_mul, mul_add, mul_assoc,
        mul_smul_comm]
  rw [TauCeti.isSkewFoxPairing_iff]
  refine ⟨(hprod (isLeftFoxDeriv_antipodeLeftFoxDeriv R hS hd₁) hd₂).add
    (hprod (isLeftFoxDeriv_antipodeLeftFoxDeriv R hS hd₂) hd₁).neg, ?_⟩
  ext a b
  simp only [TauCeti.foxPairingTranspose_apply, wedgeFoxPairing_apply, antipodeLeftFoxDeriv_apply,
    hS b, map_sub, HopfAlgebra.antipode_mul_antidistrib, hS (d₁ b), hS (d₂ b),
    LinearMap.neg_apply, neg_sub]

/-- Canonical skew-symmetric intersection Fox pairing on `MonoidAlgebra ℤ (FreeGroup (Fin 2))`
(group algebra of the punctured torus $\Sigma_{1,1}$ and pair of pants $\Sigma_{0,3}$). -/
def freeSurfaceFoxPairing :
    MonoidAlgebra ℤ (FreeGroup (Fin 2)) →ₗ[ℤ]
      MonoidAlgebra ℤ (FreeGroup (Fin 2)) →ₗ[ℤ]
      MonoidAlgebra ℤ (FreeGroup (Fin 2)) :=
  wedgeFoxPairing ℤ (freeRightFoxDeriv ℤ (0 : Fin 2)) (freeRightFoxDeriv ℤ (1 : Fin 2))

/-- Definitional unfolding of `PaperLib.MonoidAlgebra.freeSurfaceFoxPairing`. -/
theorem freeSurfaceFoxPairing_def :
    freeSurfaceFoxPairing =
      wedgeFoxPairing ℤ (freeRightFoxDeriv ℤ (0 : Fin 2))
        (freeRightFoxDeriv ℤ (1 : Fin 2)) := by rfl

/-- `freeSurfaceFoxPairing` is a skew-symmetric Fox pairing on
`MonoidAlgebra ℤ (FreeGroup (Fin 2))`. -/
theorem isSkewFoxPairing_freeSurfaceFoxPairing :
    TauCeti.IsSkewFoxPairing ℤ freeSurfaceFoxPairing :=
  isSkewFoxPairing_wedgeFoxPairing ℤ (monoidAlgebra_antipode_involutive ℤ (FreeGroup (Fin 2)))
    (isRightFoxDeriv_freeRightFoxDeriv ℤ 0) (isRightFoxDeriv_freeRightFoxDeriv ℤ 1)

/-- **Nontrivial Non-Abelian Goldman Bracket Witness**: on
$F_2 = \mathrm{FreeGroup}(\mathrm{Fin}\,2)$ with generators $x = \mathrm{of}\,0$ and
$y = \mathrm{of}\,1$, the Goldman bracket induced by `freeSurfaceFoxPairing` evaluates on
$([x], [y])$ to $-[xy] \ne 0$ in `ConjClasses (FreeGroup (Fin 2)) →₀ ℤ`. -/
theorem foxConjClassesBracket_freeSurfaceFoxPairing_ne_zero :
    let x := FreeGroup.of (0 : Fin 2)
    let y := FreeGroup.of (1 : Fin 2)
    foxConjClassesBracket isSkewFoxPairing_freeSurfaceFoxPairing
        (Finsupp.single (ConjClasses.mk x) 1) (Finsupp.single (ConjClasses.mk y) 1) =
      -Finsupp.single (ConjClasses.mk (x * y)) 1 ∧
      foxConjClassesBracket isSkewFoxPairing_freeSurfaceFoxPairing ≠ 0 := by
  intro x y
  let sx : MonoidAlgebra ℤ (FreeGroup (Fin 2)) := MonoidAlgebra.single x 1
  let sy : MonoidAlgebra ℤ (FreeGroup (Fin 2)) := MonoidAlgebra.single y 1
  let sx_inv : MonoidAlgebra ℤ (FreeGroup (Fin 2)) := MonoidAlgebra.single x⁻¹ 1
  -- Step 1: evaluate the surface Fox pairing ρ_Σ(x, y) = -x.
  have hd0_inv : freeRightFoxDeriv ℤ (0 : Fin 2) sx_inv = -sx_inv := by
    simp [sx_inv, x]
  have hd1_inv : freeRightFoxDeriv ℤ (1 : Fin 2) sx_inv = 0 := by
    simp [sx_inv, x]
  have hd0_sy : freeRightFoxDeriv ℤ (0 : Fin 2) sy = 0 := by simp [sy, y]
  have hd1_sy : freeRightFoxDeriv ℤ (1 : Fin 2) sy = 1 := by simp [sy, y]
  have hSx : HopfAlgebra.antipode ℤ sx = sx_inv := by
    simp [sx, sx_inv, MonoidAlgebra.antipode_single]
  have hSx_inv : HopfAlgebra.antipode ℤ sx_inv = sx := by
    simp [sx, sx_inv, MonoidAlgebra.antipode_single]
  have hρ_xy : freeSurfaceFoxPairing sx sy = -sx := by
    rw [freeSurfaceFoxPairing_def, wedgeFoxPairing_apply, antipodeLeftFoxDeriv_apply,
      antipodeLeftFoxDeriv_apply, hSx, hd0_inv, hd1_inv, map_neg, hSx_inv, map_zero,
      hd1_sy, hd0_sy]
    simp
  -- Step 2: compute the induced Goldman bracket [[x], [y]] = -[xy].
  have hval :
      foxConjClassesBracket isSkewFoxPairing_freeSurfaceFoxPairing
        (Finsupp.single (ConjClasses.mk x) 1) (Finsupp.single (ConjClasses.mk y) 1) =
      -Finsupp.single (ConjClasses.mk (x * y)) 1 := by
    rw [foxConjClassesBracket_apply_single]
    let rx : Coalgebra.Repr ℤ sx Unit :=
      { index := {()}, left := fun _ ↦ sx, right := fun _ ↦ sx, eq := by simp [sx] }
    let ry : Coalgebra.Repr ℤ sy Unit :=
      { index := {()}, left := fun _ ↦ sy, right := fun _ ↦ sy, eq := by simp [sy] }
    have hmul : sx_inv * sx = 1 := by
      simp [sx_inv, sx, MonoidAlgebra.single_mul_single, MonoidAlgebra.one_def]
    have hcx : Coalgebra.comul (R := ℤ) sx = sx ⊗ₜ[ℤ] sx := by simp [sx]
    have hdb : TauCeti.foxDoubleBracket ℤ freeSurfaceFoxPairing sx sy = -(sy ⊗ₜ[ℤ] sx) := by
      rw [TauCeti.foxDoubleBracket_eq_sum ℤ freeSurfaceFoxPairing rx ry]
      simp only [rx, ry, Finset.sum_singleton, hρ_xy, map_neg, hcx, LinearMap.rTensor_tmul, hSx,
        TauCeti.innerRightMul_tmul, hmul, TauCeti.outerLeftMul_tmul, mul_one]
    have hfb : TauCeti.foxBracket ℤ freeSurfaceFoxPairing sx sy = -(sy * sx) := by
      rw [TauCeti.foxBracket_apply, hdb, map_neg, LinearMap.mul'_apply]
    have hconj : ConjClasses.mk (y * x) = ConjClasses.mk (x * y) :=
      ConjClasses.mk_eq_mk_iff_isConj.mpr (isConj_iff.mpr ⟨x, by group⟩)
    rw [show MonoidAlgebra.single x (1 : ℤ) = sx from rfl,
      show MonoidAlgebra.single y (1 : ℤ) = sy from rfl, hfb, map_neg]
    simp [sx, sy, MonoidAlgebra.single_mul_single, hconj]
  -- Step 3: conclude non-vanishing by evaluating at [x * y].
  refine ⟨hval, fun h0 ↦ ?_⟩
  have hev := DFunLike.congr_fun
    (DFunLike.congr_fun h0 (Finsupp.single (ConjClasses.mk x) 1))
    (Finsupp.single (ConjClasses.mk y) 1)
  rw [hval, LinearMap.zero_apply, LinearMap.zero_apply] at hev
  have hc := DFunLike.congr_fun hev (ConjClasses.mk (x * y))
  simp at hc

end FreeFoxCalculus

end MonoidAlgebra

end PaperLib

end
