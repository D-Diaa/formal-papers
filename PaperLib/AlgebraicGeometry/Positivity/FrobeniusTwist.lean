module

public import PaperLib.AlgebraicGeometry.Modules.Nakayama.Fiber
public import PaperLib.AlgebraicGeometry.Positivity.WeakPositivity
public import Mathlib.AlgebraicGeometry.Morphisms.FlatRank
public import TauCeti.AlgebraicGeometry.Frobenius.Iterate
public import TauCeti.AlgebraicGeometry.Frobenius.Relative
public import TauCeti.AlgebraicGeometry.VectorBundle.ExteriorPower.Basic
public import TauCeti.CategoryTheory.Monoidal.TensorPow.Basic

import PaperLib.AlgebraicGeometry.VectorBundle.EtaleVectorBundleDescent.FrobeniusPeriodicBundle
import PaperLib.AlgebraicGeometry.IntersectionNumber.ProjectionFormula
import PaperLib.AlgebraicGeometry.Modules.Nakayama.Vanishing
import TauCeti.Algebra.Category.ModuleCat.Sheaf.SymmetricPower.Mul
import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Stalk
import TauCeti.AlgebraicGeometry.Curves.Cohomology
import TauCeti.AlgebraicGeometry.Curves.Degree.Basic
import TauCeti.AlgebraicGeometry.Modules.Localization
import TauCeti.AlgebraicGeometry.Modules.Pullback.Monoidal.Basic
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Stalk
import TauCeti.AlgebraicGeometry.VectorBundle.Dual.Pullback
import TauCeti.AlgebraicGeometry.VectorBundle.ExteriorPower.Pullback
import TauCeti.AlgebraicGeometry.VectorBundle.Functoriality
import TauCeti.AlgebraicGeometry.VectorBundle.SymmetricPower.Pullback

/-!
# Iterated Frobenius Twists, Minimum Quotient Degree on Curves, and Serre Twist Generation

In positive characteristic $p$, pulling back a finite locally free sheaf $\mathcal{E}$ along the
$r$-fold absolute Frobenius endomorphism $F_X^r : X \to X$ yields its **iterated Frobenius twist**
$\mathcal{E}^{(p^r)} := (F_X^r)^* \mathcal{E}$ (`FiniteLocallyFreeSheaf.frobeniusTwist`).
For an invertible sheaf $\mathcal{L}$, $\mathcal{L}^{(p^r)} \cong \mathcal{L}^{\otimes p^r}$, while
on a smooth proper $k$-curve $C$ the minimum degree $\delta_k(\mathcal{E})$ of invertible quotients
(`FiniteLocallyFreeSheaf.curveMinQuotientDegree`) shifts additively under line-bundle twists and
scales submultiplicatively under finite flat curve morphisms. We also record domain-agnostic
global-generation permanence (biproducts, finite free stalk-surjective covers on quasi-compact
opens, symmetric power epimorphisms, and Serre's asymptotic global generation under ample twists)
used in `PaperLib.AlgebraicGeometry.Positivity.FrobeniusAmple`.

## Main declarations

- `TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.frobeniusTwist`,
  `TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.frobeniusTwistMap`,
  `TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.frobeniusTwistFunctor`: iterated Frobenius
  twist $\mathcal{E}^{(p^r)}$ and compatibility isomorphisms (`frobeniusTwistZeroIso`,
  `frobeniusTwistSuccIso`, `frobeniusTwistAddIso`, `frobeniusTwistBiprodIso`,
  `frobeniusTwistTensorIso`, `frobeniusTwistUnitIso`, `frobeniusTwistSymmetricPowerIso`,
  `frobeniusTwistExteriorPowerIso`, `frobeniusTwistDualIso`, `frobeniusTwistPullbackIso`,
  `frobeniusTwistRelativeFrobeniusIso`, `frobeniusTwistInvertibleIso`).
- `TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.InvertibleQuotientDegrees`,
  `TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.HasCurveQuotientDegreeAtLeast`,
  `TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.curveMinQuotientDegree`: minimum quotient
  degree $\delta_k(\mathcal{E})$ on smooth proper curves, line-bundle twist shift, finite flat
  pullback inequality, and nef nonnegativity.
- `AlgebraicGeometry.Scheme.Modules.IsGloballyGeneratedOn.biprod`,
  `AlgebraicGeometry.Scheme.Modules.exists_fin_free_stalkMap_surjective_on`,
  `InvertibleSheaf.IsAmple.exists_forall_ge_isGloballyGeneratedOn_tensor_npow`,
  `TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.exists_epi_tensorPow_to_symmetricPower`:
  global generation of biproducts, finite free stalk-surjective covers over quasi-compact opens,
  asymptotic global generation under ample twists, and epimorphisms $\mathcal{E}^{\otimes k}
  \twoheadrightarrow \mathrm{Sym}^k(\mathcal{E})$.
-/

public section

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory BraidedCategory Opposite
  TopologicalSpace
open scoped TensorProduct

universe u

noncomputable section

namespace TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf

/-! ### Part 1: Iterated Frobenius Twist of Finite Locally Free Sheaves -/

section FrobeniusTwist

variable {X Y : Scheme.{u}} (p : ℕ) [hp : Fact p.Prime] (hX : (p : Γ(X, ⊤)) = 0)

/-- The `r`-th **iterated Frobenius twist** `E^{(p^r)} := (F_X^r)^* E` of a finite locally free
sheaf `E` on a scheme `X` in characteristic `p`. -/
@[expose]
def frobeniusTwist (r : ℕ) (E : FiniteLocallyFreeSheaf X) : FiniteLocallyFreeSheaf X :=
  (pullback (X.iterateFrobenius p hX r)).obj E

/-- Definitional equality unfolding `FiniteLocallyFreeSheaf.frobeniusTwist`. -/
theorem frobeniusTwist_def (r : ℕ) (E : FiniteLocallyFreeSheaf X) :
    frobeniusTwist p hX r E = (pullback (X.iterateFrobenius p hX r)).obj E := by rfl

/-- Underlying `𝒪_X`-module of the `r`-th iterated Frobenius twist `E^{(p^r)}`. -/
@[simp, grind =]
theorem frobeniusTwist_obj (r : ℕ) (E : FiniteLocallyFreeSheaf X) :
    (frobeniusTwist p hX r E).obj =
      (Scheme.Modules.pullback (X.iterateFrobenius p hX r)).obj E.obj :=
  pullback_obj_obj (X.iterateFrobenius p hX r) E

/-- Functorial action of the `r`-th iterated Frobenius twist on a morphism `E ⟶ F`. -/
@[expose]
def frobeniusTwistMap (r : ℕ) {E F : FiniteLocallyFreeSheaf X} (φ : E ⟶ F) :
    frobeniusTwist p hX r E ⟶ frobeniusTwist p hX r F :=
  (pullback (X.iterateFrobenius p hX r)).map φ

/-- Definitional equality unfolding `FiniteLocallyFreeSheaf.frobeniusTwistMap`. -/
theorem frobeniusTwistMap_def (r : ℕ) {E F : FiniteLocallyFreeSheaf X} (φ : E ⟶ F) :
    frobeniusTwistMap p hX r φ = (pullback (X.iterateFrobenius p hX r)).map φ := by rfl

/-- The `r`-th iterated Frobenius twist endofunctor on `FiniteLocallyFreeSheaf X`. -/
@[expose]
def frobeniusTwistFunctor (r : ℕ) : FiniteLocallyFreeSheaf X ⥤ FiniteLocallyFreeSheaf X :=
  pullback (X.iterateFrobenius p hX r)

/-- Definitional equality unfolding `FiniteLocallyFreeSheaf.frobeniusTwistFunctor`. -/
theorem frobeniusTwistFunctor_def (r : ℕ) :
    frobeniusTwistFunctor p hX r = pullback (X.iterateFrobenius p hX r) := by rfl

/-- Canonical isomorphism `E^{(p^0)} ≅ E` for the zeroth Frobenius twist. -/
def frobeniusTwistZeroIso (E : FiniteLocallyFreeSheaf X) :
    frobeniusTwist p hX 0 E ≅ E :=
  ObjectProperty.isoMk _ (eqToIso (by rw [frobeniusTwist_def, X.iterateFrobenius_zero])) ≪≫
    (pullbackId X).app E

/-- Canonical isomorphism `E^{(p^{r+s})} ≅ (E^{(p^s)})^{(p^r)}` for additive Frobenius twists. -/
def frobeniusTwistAddIso (r s : ℕ) (E : FiniteLocallyFreeSheaf X) :
    frobeniusTwist p hX (r + s) E ≅ frobeniusTwist p hX r (frobeniusTwist p hX s E) :=
  ObjectProperty.isoMk _ (eqToIso (by rw [frobeniusTwist_def, X.iterateFrobenius_add])) ≪≫
    ((pullbackComp (X.iterateFrobenius p hX r) (X.iterateFrobenius p hX s)).symm.app E)

/-- Canonical isomorphism `E^{(p^{r+1})} ≅ F_X^*(E^{(p^r)})` for successor Frobenius twists. -/
def frobeniusTwistSuccIso (r : ℕ) (E : FiniteLocallyFreeSheaf X) :
    frobeniusTwist p hX (r + 1) E ≅
      (pullback (X.frobenius p hX)).obj (frobeniusTwist p hX r E) :=
  eqToIso (by rw [Nat.add_comm]) ≪≫ frobeniusTwistAddIso p hX 1 r E ≪≫
    ObjectProperty.isoMk _ (eqToIso (by rw [frobeniusTwist_def, X.iterateFrobenius_one]))

/-- Iterated Frobenius twist commutes with binary direct sums:
`(E ⊞ F)^{(p^r)} ≅ E^{(p^r)} ⊞ F^{(p^r)}`. -/
def frobeniusTwistBiprodIso (r : ℕ) (E F : FiniteLocallyFreeSheaf X) :
    frobeniusTwist p hX r (E ⊞ F) ≅ frobeniusTwist p hX r E ⊞ frobeniusTwist p hX r F := by
  let f := X.iterateFrobenius p hX r
  have := preservesBinaryBiproducts_of_preservesBinaryProducts
    (ObjectProperty.ι (Scheme.Modules.isFiniteLocallyFree X))
  have := preservesBinaryBiproducts_of_preservesBiproducts (Scheme.Modules.pullback f)
  exact ObjectProperty.isoMk _
    (eqToIso (frobeniusTwist_obj p hX r (E ⊞ F)) ≪≫
      (Scheme.Modules.pullback f).mapIso
        ((ObjectProperty.ι (Scheme.Modules.isFiniteLocallyFree X)).mapBiprod E F) ≪≫
      (Scheme.Modules.pullback f).mapBiprod E.obj F.obj ≪≫
      biprod.mapIso (eqToIso (frobeniusTwist_obj p hX r E).symm)
        (eqToIso (frobeniusTwist_obj p hX r F).symm) ≪≫
      ((ObjectProperty.ι (Scheme.Modules.isFiniteLocallyFree X)).mapBiprod
        (frobeniusTwist p hX r E) (frobeniusTwist p hX r F)).symm)

/-- Iterated Frobenius twist commutes with tensor products:
`(E ⊗ F)^{(p^r)} ≅ E^{(p^r)} ⊗ F^{(p^r)}`. -/
def frobeniusTwistTensorIso (r : ℕ) (E F : FiniteLocallyFreeSheaf X) :
    frobeniusTwist p hX r (E ⊗ F) ≅ frobeniusTwist p hX r E ⊗ frobeniusTwist p hX r F :=
  ObjectProperty.isoMk _
    (eqToIso (frobeniusTwist_obj p hX r (E ⊗ F)) ≪≫
      asIso (Functor.OplaxMonoidal.δ (Scheme.Modules.pullback (X.iterateFrobenius p hX r))
        E.obj F.obj) ≪≫
      tensorIso (eqToIso (frobeniusTwist_obj p hX r E).symm)
        (eqToIso (frobeniusTwist_obj p hX r F).symm))

/-- Iterated Frobenius twist preserves the structure sheaf: `𝒪_X^{(p^r)} ≅ 𝒪_X`. -/
def frobeniusTwistUnitIso (r : ℕ) :
    frobeniusTwist p hX r (𝟙_ (FiniteLocallyFreeSheaf X)) ≅ 𝟙_ (FiniteLocallyFreeSheaf X) :=
  ObjectProperty.isoMk _
    (eqToIso (frobeniusTwist_obj p hX r _) ≪≫
      Scheme.Modules.pullbackObjUnitIso (X.iterateFrobenius p hX r))

/-- Iterated Frobenius twist commutes with symmetric powers:
`(Sym^n E)^{(p^r)} ≅ Sym^n(E^{(p^r)})`. -/
def frobeniusTwistSymmetricPowerIso (r n : ℕ) (E : FiniteLocallyFreeSheaf X) :
    frobeniusTwist p hX r ((symmetricPower X n).obj E) ≅
      (symmetricPower X n).obj (frobeniusTwist p hX r E) :=
  (pullbackSymmetricPowerIso (X.iterateFrobenius p hX r) n).app E

/-- Iterated Frobenius twist commutes with exterior powers: `(⋀^n E)^{(p^r)} ≅ ⋀^n(E^{(p^r)})`. -/
def frobeniusTwistExteriorPowerIso (r n : ℕ) (E : FiniteLocallyFreeSheaf X) :
    frobeniusTwist p hX r ((exteriorPower X n).obj E) ≅
      (exteriorPower X n).obj (frobeniusTwist p hX r E) :=
  (pullbackExteriorPowerIso (X.iterateFrobenius p hX r) n).app E

/-- Iterated Frobenius twist commutes with duals: `(E^∨)^{(p^r)} ≅ (E^{(p^r)})^∨`. -/
def frobeniusTwistDualIso (r : ℕ) (E : FiniteLocallyFreeSheaf X) :
    frobeniusTwist p hX r (dual E) ≅ dual (frobeniusTwist p hX r E) :=
  pullbackDualIso (X.iterateFrobenius p hX r) E

/-- Scheme-morphism pullback commutes with iterated Frobenius twists:
`(f^* E)^{(p^r)} ≅ f^* (E^{(p^r)})`. -/
def frobeniusTwistPullbackIso (f : Y ⟶ X) (hY : (p : Γ(Y, ⊤)) = 0) (r : ℕ)
    (E : FiniteLocallyFreeSheaf X) :
    frobeniusTwist p hY r ((pullback f).obj E) ≅ (pullback f).obj (frobeniusTwist p hX r E) :=
  (pullbackComp (Y.iterateFrobenius p hY r) f).app E ≪≫
    ObjectProperty.isoMk _ (eqToIso (by rw [Scheme.iterateFrobenius_naturality hY hX f r])) ≪≫
    ((pullbackComp f (X.iterateFrobenius p hX r)).symm.app E)

/-- Pulling back along `fst` from the relative Frobenius twist `X^{(p)}` and then along the
relative Frobenius `F_{X/S}` recovers the first absolute Frobenius twist `E^{(p)}`. -/
def frobeniusTwistRelativeFrobeniusIso {S : Scheme.{u}} (π : X ⟶ S) (hS : (p : Γ(S, ⊤)) = 0)
    (E : FiniteLocallyFreeSheaf X) :
    (pullback (π.relativeFrobenius p hS)).obj
        ((pullback (Limits.pullback.fst π (S.frobenius p hS))).obj E) ≅
      frobeniusTwist p (Scheme.natCast_eq_zero_of_hom π hS) 1 E :=
  (pullbackComp (π.relativeFrobenius p hS) (Limits.pullback.fst π (S.frobenius p hS))).app E ≪≫
    ObjectProperty.isoMk _ (eqToIso (by
      rw [Scheme.Hom.relativeFrobenius_fst, frobeniusTwist_def, Scheme.iterateFrobenius_one]))

/-- In `Pic(X)`, pulling back `[L]` along `X.iterateFrobenius p hX r` equals `[L] ^ (p ^ r)`. -/
theorem pullback_iterateFrobenius_mk (r : ℕ) (L : InvertibleSheaf X) :
    LineBundleClass.pullback (X.iterateFrobenius p hX r) (LineBundleClass.mk L) =
      LineBundleClass.mk L ^ (p ^ r) :=
  PaperLib.AlgebraicGeometry.LineBundleClass.pullback_iterateFrobenius hX r (LineBundleClass.mk L)

/-- The iterated Frobenius twist of an invertible sheaf `L` is isomorphic to `L^{⊗ p^r}`. -/
theorem nonempty_frobeniusTwist_invertibleIso (r : ℕ) (L : InvertibleSheaf X) :
    Nonempty (frobeniusTwist p hX r ((InvertibleSheaf.toFiniteLocallyFree X).obj L) ≅
      (InvertibleSheaf.toFiniteLocallyFree X).obj (L.npow (p ^ r))) := by
  have hmk : LineBundleClass.mk ((InvertibleSheaf.pullback (X.iterateFrobenius p hX r)).obj L) =
      LineBundleClass.mk (L.npow (p ^ r)) := by
    rw [← LineBundleClass.pullback_mk, pullback_iterateFrobenius_mk p hX r L,
      InvertibleSheaf.mk_npow]
  obtain ⟨e⟩ := LineBundleClass.mk_eq_mk_iff.mp hmk
  exact ⟨ObjectProperty.isoMk _
    (eqToIso (frobeniusTwist_obj p hX r _) ≪≫
      eqToIso (InvertibleSheaf.pullback_obj_obj (X.iterateFrobenius p hX r) L).symm ≪≫ e)⟩

/-- Canonical isomorphism `L^{(p^r)} ≅ L^{⊗ p^r}` for an invertible sheaf `L`. -/
def frobeniusTwistInvertibleIso (r : ℕ) (L : InvertibleSheaf X) :
    frobeniusTwist p hX r ((InvertibleSheaf.toFiniteLocallyFree X).obj L) ≅
      (InvertibleSheaf.toFiniteLocallyFree X).obj (L.npow (p ^ r)) :=
  (nonempty_frobeniusTwist_invertibleIso p hX r L).some

end FrobeniusTwist

/-! ### Part 2: Minimum Quotient Degree on Smooth Proper Curves -/

section CurveMinQuotientDegree

variable (k : Type u) [Field k]

/-- The set of Euler-characteristic degrees of invertible quotients `E.obj ↠ L.obj` on a curve
`C` over `k`. -/
def InvertibleQuotientDegrees {C : Scheme.{u}} [C.Over (Spec (.of k))]
    (E : FiniteLocallyFreeSheaf C) : Set ℤ :=
  { d : ℤ | ∃ (L : InvertibleSheaf C) (φ : E.obj ⟶ L.obj), Epi φ ∧ L.eulerDegree k = d }

/-- Definitional equality unfolding `InvertibleQuotientDegrees`. -/
theorem invertibleQuotientDegrees_def {C : Scheme.{u}} [C.Over (Spec (.of k))]
    (E : FiniteLocallyFreeSheaf C) :
    InvertibleQuotientDegrees k E =
      { d : ℤ | ∃ (L : InvertibleSheaf C) (φ : E.obj ⟶ L.obj), Epi φ ∧ L.eulerDegree k = d } := by
  rfl

/-- Membership characterization for `InvertibleQuotientDegrees`. -/
@[simp]
theorem mem_invertibleQuotientDegrees_iff {C : Scheme.{u}} [C.Over (Spec (.of k))]
    {E : FiniteLocallyFreeSheaf C} {d : ℤ} :
    d ∈ InvertibleQuotientDegrees k E ↔
      ∃ (L : InvertibleSheaf C) (φ : E.obj ⟶ L.obj), Epi φ ∧ L.eulerDegree k = d :=
  Iff.rfl

/-- A finite locally free sheaf `E` on a `k`-curve `C` has **curve quotient degree at least `m`**
if every invertible quotient of `E` has Euler-characteristic degree at least `m`. -/
def HasCurveQuotientDegreeAtLeast {C : Scheme.{u}} [C.Over (Spec (.of k))]
    (E : FiniteLocallyFreeSheaf C) (m : ℤ) : Prop :=
  ∀ (L : InvertibleSheaf C) (φ : E.obj ⟶ L.obj), Epi φ → m ≤ L.eulerDegree k

/-- Definitional equality unfolding `HasCurveQuotientDegreeAtLeast`. -/
theorem hasCurveQuotientDegreeAtLeast_def {C : Scheme.{u}} [C.Over (Spec (.of k))]
    (E : FiniteLocallyFreeSheaf C) (m : ℤ) :
    HasCurveQuotientDegreeAtLeast k E m =
      (∀ (L : InvertibleSheaf C) (φ : E.obj ⟶ L.obj), Epi φ → m ≤ L.eulerDegree k) := by rfl

/-- Characterization of `HasCurveQuotientDegreeAtLeast`. -/
theorem hasCurveQuotientDegreeAtLeast_iff {C : Scheme.{u}} [C.Over (Spec (.of k))]
    (E : FiniteLocallyFreeSheaf C) (m : ℤ) :
    HasCurveQuotientDegreeAtLeast k E m ↔
      ∀ (L : InvertibleSheaf C) (φ : E.obj ⟶ L.obj), Epi φ → m ≤ L.eulerDegree k :=
  Iff.rfl

/-- `HasCurveQuotientDegreeAtLeast k E m` means `m` is a lower bound for
`InvertibleQuotientDegrees k E`. -/
theorem hasCurveQuotientDegreeAtLeast_iff_forall_mem {C : Scheme.{u}} [C.Over (Spec (.of k))]
    (E : FiniteLocallyFreeSheaf C) (m : ℤ) :
    HasCurveQuotientDegreeAtLeast k E m ↔ ∀ d ∈ InvertibleQuotientDegrees k E, m ≤ d :=
  ⟨fun h _ ⟨L, φ, hφ, hd⟩ ↦ hd ▸ h L φ hφ,
    fun h L φ hφ ↦ h (L.eulerDegree k) ⟨L, φ, hφ, rfl⟩⟩

/-- **Minimum quotient degree `δ(E)`** on a `k`-curve `C`. Note that `sInf` on `ℤ` returns `0` if
`InvertibleQuotientDegrees k E` is empty or not bounded below; all theorems on
`curveMinQuotientDegree` carry explicit `Nonempty` and `BddBelow` guards. -/
noncomputable def curveMinQuotientDegree {C : Scheme.{u}} [C.Over (Spec (.of k))]
    (E : FiniteLocallyFreeSheaf C) : ℤ :=
  sInf (InvertibleQuotientDegrees k E)

/-- Definitional equality unfolding `curveMinQuotientDegree`. -/
theorem curveMinQuotientDegree_def {C : Scheme.{u}} [C.Over (Spec (.of k))]
    (E : FiniteLocallyFreeSheaf C) :
    curveMinQuotientDegree k E = sInf (InvertibleQuotientDegrees k E) := by rfl

/-- `InvertibleQuotientDegrees` is invariant under isomorphism. -/
theorem invertibleQuotientDegrees_eq_of_iso {C : Scheme.{u}} [C.Over (Spec (.of k))]
    {E F : FiniteLocallyFreeSheaf C} (e : E ≅ F) :
    InvertibleQuotientDegrees k E = InvertibleQuotientDegrees k F := by
  ext d
  refine ⟨fun ⟨L, φ, hφ, hd⟩ ↦ ⟨L, ((Scheme.Modules.isFiniteLocallyFree C).ι.mapIso e).inv ≫ φ,
      epi_comp _ _, hd⟩,
    fun ⟨L, φ, hφ, hd⟩ ↦ ⟨L, ((Scheme.Modules.isFiniteLocallyFree C).ι.mapIso e).hom ≫ φ,
      epi_comp _ _, hd⟩⟩

/-- Every invertible quotient degree is at least `curveMinQuotientDegree k E`, provided the quotient
degree set is bounded below. -/
theorem curveMinQuotientDegree_le_of_epi {C : Scheme.{u}} [C.Over (Spec (.of k))]
    {E : FiniteLocallyFreeSheaf C} (hbdd : BddBelow (InvertibleQuotientDegrees k E))
    (L : InvertibleSheaf C) (φ : E.obj ⟶ L.obj) [Epi φ] :
    curveMinQuotientDegree k E ≤ L.eulerDegree k :=
  csInf_le hbdd ⟨L, φ, inferInstance, rfl⟩

/-- Under nonemptiness and boundedness below of `InvertibleQuotientDegrees k E`,
`m ≤ curveMinQuotientDegree k E` if and only if `HasCurveQuotientDegreeAtLeast k E m`. -/
theorem le_curveMinQuotientDegree_iff {C : Scheme.{u}} [C.Over (Spec (.of k))]
    {E : FiniteLocallyFreeSheaf C} (hne : (InvertibleQuotientDegrees k E).Nonempty)
    (hbdd : BddBelow (InvertibleQuotientDegrees k E)) (m : ℤ) :
    m ≤ curveMinQuotientDegree k E ↔ HasCurveQuotientDegreeAtLeast k E m := by
  rw [curveMinQuotientDegree_def, le_csInf_iff hbdd hne,
    hasCurveQuotientDegreeAtLeast_iff_forall_mem]

/-- When `InvertibleQuotientDegrees k E` is nonempty and bounded below, `curveMinQuotientDegree k E`
belongs to `InvertibleQuotientDegrees k E`. -/
theorem curveMinQuotientDegree_mem {C : Scheme.{u}} [C.Over (Spec (.of k))]
    {E : FiniteLocallyFreeSheaf C} (hne : (InvertibleQuotientDegrees k E).Nonempty)
    (hbdd : BddBelow (InvertibleQuotientDegrees k E)) :
    curveMinQuotientDegree k E ∈ InvertibleQuotientDegrees k E :=
  Int.csInf_mem hne hbdd

private lemma epi_whiskerRight_of_epi {Z : Scheme.{u}} {A B : Z.Modules} (C : Z.Modules)
    (φ : A ⟶ B) [Epi φ] : Epi (φ ▷ C) :=
  Functor.map_epi (tensorRight C) φ

private lemma eulerDegree_tensorProduct_of_smooth {C : Scheme.{u}} [C.Over (Spec (.of k))]
    [C.IsCurveOver k] [SmoothOfRelativeDimension 1 (C ↘ Spec (.of k))]
    (L M : InvertibleSheaf C) :
    (InvertibleSheaf.tensorProduct L M).eulerDegree k = L.eulerDegree k + M.eulerDegree k := by
  rw [← LineBundleClass.eulerDegree_mk, LineBundleClass.mk_tensorProduct,
    LineBundleClass.eulerDegree_mul_of_smooth k, LineBundleClass.eulerDegree_mk,
    LineBundleClass.eulerDegree_mk]

private lemma eulerDegree_dual_of_smooth {C : Scheme.{u}} [C.Over (Spec (.of k))]
    [C.IsCurveOver k] [SmoothOfRelativeDimension 1 (C ↘ Spec (.of k))]
    (L : InvertibleSheaf C) :
    (InvertibleSheaf.dual L).eulerDegree k = - L.eulerDegree k := by
  have h := eulerDegree_tensorProduct_of_smooth k L (InvertibleSheaf.dual L)
  have htriv : LineBundleClass.mk (InvertibleSheaf.tensorProduct L (InvertibleSheaf.dual L)) =
      LineBundleClass.mk (InvertibleSheaf.trivial C) := by
    rw [LineBundleClass.mk_tensorProduct, ← LineBundleClass.inv_mk, mul_inv_cancel,
      LineBundleClass.mk_trivial]
  rw [← LineBundleClass.eulerDegree_mk, htriv, LineBundleClass.eulerDegree_mk,
    InvertibleSheaf.eulerDegree_trivial k] at h
  linarith

/-- Twisting by an invertible sheaf `L₀` shifts the set of invertible quotient degrees on a smooth
proper curve by `deg_k(L₀)`. -/
theorem mem_invertibleQuotientDegrees_tensor_iff {C : Scheme.{u}} [C.Over (Spec (.of k))]
    [C.IsCurveOver k] [SmoothOfRelativeDimension 1 (C ↘ Spec (.of k))]
    (E : FiniteLocallyFreeSheaf C) (L₀ : InvertibleSheaf C) (d : ℤ) :
    d ∈ InvertibleQuotientDegrees k (E ⊗ (InvertibleSheaf.toFiniteLocallyFree C).obj L₀) ↔
      d - L₀.eulerDegree k ∈ InvertibleQuotientDegrees k E := by
  constructor
  · rintro ⟨M, φ, hφ, rfl⟩
    let D := InvertibleSheaf.dual L₀
    have hmk : LineBundleClass.mk (InvertibleSheaf.tensorProduct L₀ D) =
        LineBundleClass.mk (InvertibleSheaf.trivial C) := by
      rw [LineBundleClass.mk_tensorProduct, ← LineBundleClass.inv_mk, mul_inv_cancel,
        LineBundleClass.mk_trivial]
    obtain ⟨eTriv⟩ := LineBundleClass.mk_eq_mk_iff.mp hmk
    let eE : E.obj ≅ (E.obj ⊗ L₀.obj) ⊗ D.obj :=
      (ρ_ E.obj).symm ≪≫
        whiskerLeftIso E.obj ((InvertibleSheaf.trivialObjIsoUnit C).symm ≪≫ eTriv.symm ≪≫
          InvertibleSheaf.tensorProductObjIso L₀ D) ≪≫
        (α_ E.obj L₀.obj D.obj).symm
    let M' := InvertibleSheaf.tensorProduct M D
    let ψ : E.obj ⟶ M'.obj := eE.hom ≫ (φ ▷ D.obj) ≫ (InvertibleSheaf.tensorProductObjIso M D).inv
    have hψ : Epi ψ := by
      have := epi_whiskerRight_of_epi D.obj φ
      have := epi_comp (φ ▷ D.obj) (InvertibleSheaf.tensorProductObjIso M D).inv
      exact epi_comp eE.hom _
    refine ⟨M', ψ, hψ, ?_⟩
    rw [eulerDegree_tensorProduct_of_smooth k M D, eulerDegree_dual_of_smooth k L₀]; ring
  · rintro ⟨M, φ, hφ, hd⟩
    let M' := InvertibleSheaf.tensorProduct M L₀
    let ψ : (E ⊗ (InvertibleSheaf.toFiniteLocallyFree C).obj L₀).obj ⟶ M'.obj :=
      (φ ▷ L₀.obj) ≫ (InvertibleSheaf.tensorProductObjIso M L₀).inv
    have hψ : Epi ψ := by
      have := epi_whiskerRight_of_epi L₀.obj φ
      exact epi_comp _ _
    refine ⟨M', ψ, hψ, ?_⟩
    rw [eulerDegree_tensorProduct_of_smooth k M L₀, hd]; ring

/-- Twisting by `L₀` shifts the universal curve quotient degree lower bound by `deg_k(L₀)`. -/
theorem hasCurveQuotientDegreeAtLeast_tensor_iff {C : Scheme.{u}} [C.Over (Spec (.of k))]
    [C.IsCurveOver k] [SmoothOfRelativeDimension 1 (C ↘ Spec (.of k))]
    (E : FiniteLocallyFreeSheaf C) (L₀ : InvertibleSheaf C) (m : ℤ) :
    HasCurveQuotientDegreeAtLeast k (E ⊗ (InvertibleSheaf.toFiniteLocallyFree C).obj L₀)
        (m + L₀.eulerDegree k) ↔
      HasCurveQuotientDegreeAtLeast k E m := by
  simp only [hasCurveQuotientDegreeAtLeast_iff_forall_mem,
    mem_invertibleQuotientDegrees_tensor_iff]
  constructor
  · intro h d hd
    linarith [h (d + L₀.eulerDegree k) (by simpa [add_sub_cancel_right] using hd)]
  · intro h d hd
    linarith [h (d - L₀.eulerDegree k) hd]

/-- **Twist formula for minimum quotient degree** (`δ(E ⊗ L₀) = δ(E) + deg_k(L₀)`), under explicit
`Nonempty` and `BddBelow` guards. -/
theorem curveMinQuotientDegree_tensor_eq {C : Scheme.{u}} [C.Over (Spec (.of k))]
    [C.IsCurveOver k] [SmoothOfRelativeDimension 1 (C ↘ Spec (.of k))]
    (E : FiniteLocallyFreeSheaf C) (L₀ : InvertibleSheaf C)
    (hne : (InvertibleQuotientDegrees k E).Nonempty)
    (hbdd : BddBelow (InvertibleQuotientDegrees k E)) :
    curveMinQuotientDegree k (E ⊗ (InvertibleSheaf.toFiniteLocallyFree C).obj L₀) =
      curveMinQuotientDegree k E + L₀.eulerDegree k := by
  have hne' : (InvertibleQuotientDegrees k
      (E ⊗ (InvertibleSheaf.toFiniteLocallyFree C).obj L₀)).Nonempty := by
    obtain ⟨d, hd⟩ := hne
    exact ⟨d + L₀.eulerDegree k, (mem_invertibleQuotientDegrees_tensor_iff k E L₀ _).mpr
      (by simpa [add_sub_cancel_right] using hd)⟩
  have hbdd' : BddBelow (InvertibleQuotientDegrees k
      (E ⊗ (InvertibleSheaf.toFiniteLocallyFree C).obj L₀)) := by
    obtain ⟨b, hb⟩ := hbdd
    refine ⟨b + L₀.eulerDegree k, fun d hd ↦ ?_⟩
    linarith [hb ((mem_invertibleQuotientDegrees_tensor_iff k E L₀ d).mp hd)]
  apply le_antisymm
  · refine csInf_le hbdd' ((mem_invertibleQuotientDegrees_tensor_iff k E L₀ _).mpr ?_)
    simpa [add_sub_cancel_right] using curveMinQuotientDegree_mem k hne hbdd
  · rw [le_curveMinQuotientDegree_iff k hne' hbdd', hasCurveQuotientDegreeAtLeast_tensor_iff,
      ← le_curveMinQuotientDegree_iff k hne hbdd]

/-- Pulling back along a finite flat `Spec k`-morphism `f : C' ⟶ C` of constant rank `d` scales
invertible quotient degrees by `d`. -/
theorem mem_invertibleQuotientDegrees_pullback_of_mem {C C' : Scheme.{u}}
    [Scheme.Over C (Spec (.of k))] [Scheme.Over C' (Spec (.of k))]
    [@Scheme.IsCurveOver C k _ _] [@Scheme.IsCurveOver C' k _ _]
    [SmoothOfRelativeDimension 1 (C ↘ Spec (.of k))]
    [SmoothOfRelativeDimension 1 (C' ↘ Spec (.of k))]
    (f : C' ⟶ C) [f.IsOver (Spec (.of k))] [IsFinite f] [Flat f] [LocallyOfFinitePresentation f]
    {d : ℕ} (hf : ∀ y : C, f.finrank y = d) {E : FiniteLocallyFreeSheaf C} {m : ℤ}
    (hm : m ∈ InvertibleQuotientDegrees k E) :
    (d : ℤ) * m ∈ InvertibleQuotientDegrees k ((pullback f).obj E) := by
  obtain ⟨L, φ, hφ, rfl⟩ := hm
  let ψ : ((pullback f).obj E).obj ⟶ ((InvertibleSheaf.pullback f).obj L).obj :=
    eqToHom (pullback_obj_obj f E) ≫ (Scheme.Modules.pullback f).map φ ≫
      eqToHom (InvertibleSheaf.pullback_obj_obj f L).symm
  have hψ : Epi ψ := by
    have := epi_comp ((Scheme.Modules.pullback f).map φ)
      (eqToHom (InvertibleSheaf.pullback_obj_obj f L).symm)
    exact epi_comp (eqToHom (pullback_obj_obj f E)) _
  have : Smooth (C ↘ Spec (.of k)) := SmoothOfRelativeDimension.smooth 1 _
  have : Smooth (C' ↘ Spec (.of k)) := SmoothOfRelativeDimension.smooth 1 _
  let OC : FiniteLocallyFreeSheaf C :=
    (InvertibleSheaf.toFiniteLocallyFree C).obj (InvertibleSheaf.trivial C)
  let OC' : FiniteLocallyFreeSheaf C' :=
    (InvertibleSheaf.toFiniteLocallyFree C').obj (InvertibleSheaf.trivial C')
  have : FiniteDimensional k (Scheme.Modules.Cohomology (InvertibleSheaf.trivial C).obj 0) :=
    Scheme.Modules.finiteDimensional_cohomology_of_smooth k OC.obj 0
  have : FiniteDimensional k (Scheme.Modules.Cohomology (InvertibleSheaf.trivial C).obj 1) :=
    Scheme.Modules.finiteDimensional_cohomology_of_smooth k OC.obj 1
  have : FiniteDimensional k (Scheme.Modules.Cohomology (InvertibleSheaf.trivial C').obj 0) :=
    Scheme.Modules.finiteDimensional_cohomology_of_smooth k OC'.obj 0
  have : FiniteDimensional k (Scheme.Modules.Cohomology (InvertibleSheaf.trivial C').obj 1) :=
    Scheme.Modules.finiteDimensional_cohomology_of_smooth k OC'.obj 1
  exact ⟨(InvertibleSheaf.pullback f).obj L, ψ, hψ,
    InvertibleSheaf.eulerDegree_pullback_of_finrank_eq_projection_formula k f hf L⟩

/-- If `0 < d` and every invertible quotient of `f^* E` has degree at least `d * m`, then every
invertible quotient of `E` has degree at least `m`. -/
theorem hasCurveQuotientDegreeAtLeast_of_pullback {C C' : Scheme.{u}}
    [Scheme.Over C (Spec (.of k))] [Scheme.Over C' (Spec (.of k))]
    [@Scheme.IsCurveOver C k _ _] [@Scheme.IsCurveOver C' k _ _]
    [SmoothOfRelativeDimension 1 (C ↘ Spec (.of k))]
    [SmoothOfRelativeDimension 1 (C' ↘ Spec (.of k))]
    (f : C' ⟶ C) [f.IsOver (Spec (.of k))] [IsFinite f] [Flat f] [LocallyOfFinitePresentation f]
    {d : ℕ} (hd : 0 < d) (hf : ∀ y : C, f.finrank y = d)
    {E : FiniteLocallyFreeSheaf C} {m : ℤ}
    (hpb : HasCurveQuotientDegreeAtLeast k ((pullback f).obj E) ((d : ℤ) * m)) :
    HasCurveQuotientDegreeAtLeast k E m := by
  rw [hasCurveQuotientDegreeAtLeast_iff_forall_mem] at hpb ⊢
  intro q hq
  exact le_of_mul_le_mul_left
    (hpb ((d : ℤ) * q) (mem_invertibleQuotientDegrees_pullback_of_mem k f hf hq))
    (by exact_mod_cast hd)

/-- **Finite curve pullback inequality for minimum quotient degree** (`δ(f^* E) ≤ d * δ(E)`),
under explicit `Nonempty` and `BddBelow` guards. -/
theorem curveMinQuotientDegree_pullback_le_mul {C C' : Scheme.{u}}
    [Scheme.Over C (Spec (.of k))] [Scheme.Over C' (Spec (.of k))]
    [@Scheme.IsCurveOver C k _ _] [@Scheme.IsCurveOver C' k _ _]
    [SmoothOfRelativeDimension 1 (C ↘ Spec (.of k))]
    [SmoothOfRelativeDimension 1 (C' ↘ Spec (.of k))]
    (f : C' ⟶ C) [f.IsOver (Spec (.of k))] [IsFinite f] [Flat f] [LocallyOfFinitePresentation f]
    {d : ℕ} (hf : ∀ y : C, f.finrank y = d) (E : FiniteLocallyFreeSheaf C)
    (hne : (InvertibleQuotientDegrees k E).Nonempty)
    (hbdd : BddBelow (InvertibleQuotientDegrees k E))
    (hbdd' : BddBelow (InvertibleQuotientDegrees k ((pullback f).obj E))) :
    curveMinQuotientDegree k ((pullback f).obj E) ≤ (d : ℤ) * curveMinQuotientDegree k E :=
  csInf_le hbdd'
    (mem_invertibleQuotientDegrees_pullback_of_mem k f hf (curveMinQuotientDegree_mem k hne hbdd))

/-- For a nef bundle on `C`, `curveMinQuotientDegree k E ≥ 0` whenever
`InvertibleQuotientDegrees k E` is nonempty. -/
theorem curveMinQuotientDegree_nonneg_of_isNef {C : Scheme.{u}} [C.Over (Spec (.of k))]
    [C.IsCurveOver k] [SmoothOfRelativeDimension 1 (C ↘ Spec (.of k))]
    {E : FiniteLocallyFreeSheaf C} (hE : E.IsNef k)
    (hne : (InvertibleQuotientDegrees k E).Nonempty) :
    0 ≤ curveMinQuotientDegree k E := by
  have hE' := (isNef_iff k E).mp hE
  have h0 (L : InvertibleSheaf C) (φ : E.obj ⟶ L.obj) [Epi φ] : 0 ≤ L.eulerDegree k := by
    have := epi_comp ((Scheme.Modules.pullbackId C).hom.app E.obj) φ
    exact @hE' C _ _ _ (𝟙 C) (Category.id_comp _) L
      (eqToHom (pullback_obj_obj (𝟙 C) E) ≫ (Scheme.Modules.pullbackId C).hom.app E.obj ≫ φ)
      (epi_comp (eqToHom (pullback_obj_obj (𝟙 C) E)) _)
  have hbdd : BddBelow (InvertibleQuotientDegrees k E) := by
    refine ⟨0, ?_⟩
    rintro d ⟨L, φ, hφ, rfl⟩
    exact h0 L φ
  exact (le_curveMinQuotientDegree_iff k hne hbdd 0).mpr fun L φ hφ ↦ h0 L φ

end CurveMinQuotientDegree

end TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf

/-! ### Part 3: Global Generation of Biproducts, Finite Free Covers, and Ample Twists -/

namespace AlgebraicGeometry.Scheme.Modules

section GlobalGenerationHelpers

variable {X : Scheme.{u}}

private lemma span_germ_eq_top_of_span_sections {F : X.Modules} [F.IsQuasicoherent]
    {V : X.Opens} (hV : IsAffineOpen V) (x : V) (T : Set Γ(F, V))
    (hT : Submodule.span Γ(X, V) T = ⊤) :
    Submodule.span (X.presheaf.stalk x) ((fun s : Γ(F, V) ↦ F.presheaf.germ V x x.2 s) '' T) =
      ⊤ := by
  have hloc := F.isLocalizedModule_germₗ x hV
  have hring := hV.isLocalization_stalk x
  refine Submodule.eq_top_iff'.mpr fun y ↦ ?_
  obtain ⟨⟨m₁, s₀⟩, hm₁⟩ := IsLocalizedModule.surj
    (hV.primeIdealOf x).asIdeal.primeCompl (F.germₗ x) y
  have hm₁_mem : m₁ ∈ Submodule.span Γ(X, V) T := hT.symm ▸ Submodule.mem_top
  have hgerm_mem : F.germₗ x m₁ ∈
      Submodule.span (X.presheaf.stalk x) ((fun s : Γ(F, V) ↦ F.presheaf.germ V x x.2 s) '' T) :=
    Submodule.span_induction
      (fun s hs ↦ Submodule.subset_span ⟨s, hs, (F.germₗ_apply x s).symm⟩)
      (by rw [map_zero]; exact Submodule.zero_mem _)
      (fun _ _ _ _ hu hv ↦ by rw [map_add]; exact Submodule.add_mem _ hu hv)
      (fun _ _ _ hu ↦ by
        rw [LinearMap.map_smul, Scheme.Modules.section_smul_stalk_def]
        exact Submodule.smul_mem _ _ hu) hm₁_mem
  obtain ⟨u, hu_eq⟩ := IsLocalization.map_units (X.presheaf.stalk x) s₀
  rw [show y = (u⁻¹ : (X.presheaf.stalk x)ˣ) • F.germₗ x m₁ by
    rw [← hm₁, Submonoid.smul_def, ← algebraMap_smul (X.presheaf.stalk x) (s₀ : Γ(X, V)) y,
      ← hu_eq, Units.smul_def, smul_smul, Units.inv_mul, one_smul]]
  exact Submodule.smul_mem _ _ hgerm_mem

/-- Binary biproducts of `𝒪_X`-modules globally generated over `U` are globally generated over
`U`. -/
theorem IsGloballyGeneratedOn.biprod {M₁ M₂ : X.Modules} {U : X.Opens}
    (h₁ : M₁.IsGloballyGeneratedOn U) (h₂ : M₂.IsGloballyGeneratedOn U) :
    (M₁ ⊞ M₂).IsGloballyGeneratedOn U := by
  rw [isGloballyGeneratedOn_iff] at h₁ h₂ ⊢
  intro x hx
  refine Submodule.eq_top_iff'.mpr fun y ↦ ?_
  let S : Submodule (X.presheaf.stalk x) ((M₁ ⊞ M₂).presheaf.stalk x) :=
    Submodule.span (X.presheaf.stalk x)
      (Set.range fun s : Γ(M₁ ⊞ M₂, ⊤) ↦ (M₁ ⊞ M₂).presheaf.germ ⊤ x (Opens.mem_top x) s)
  let inl₁ : M₁ ⟶ M₁ ⊞ M₂ := Limits.biprod.inl
  let inl₂ : M₂ ⟶ M₁ ⊞ M₂ := Limits.biprod.inr
  let fst₁ : M₁ ⊞ M₂ ⟶ M₁ := Limits.biprod.fst
  let snd₂ : M₁ ⊞ M₂ ⟶ M₂ := Limits.biprod.snd
  have hmem (A : X.Modules) (ι : A ⟶ M₁ ⊞ M₂)
      (hA : ∀ z ∈ U, Submodule.span (X.presheaf.stalk z)
        (Set.range fun s : Γ(A, ⊤) ↦ A.presheaf.germ ⊤ z (Opens.mem_top z) s) = ⊤)
      (z : A.presheaf.stalk x) : stalkMap ι x z ∈ S := by
    have hz := (hA x hx).symm ▸ (Submodule.mem_top : z ∈ ⊤)
    refine Submodule.span_induction (fun _ ⟨s, hs⟩ ↦ ?_)
      (by rw [map_zero]; exact S.zero_mem)
      (fun _ _ _ _ hu hv ↦ by rw [map_add]; exact S.add_mem hu hv)
      (fun r _ _ hu ↦ by rw [LinearMap.map_smul]; exact S.smul_mem r hu) hz
    subst hs; rw [stalkMap_germ]; exact Submodule.subset_span ⟨ι.app ⊤ s, rfl⟩
  have hdecomp : y = stalkMap inl₁ x (stalkMap fst₁ x y) +
      stalkMap inl₂ x (stalkMap snd₂ x y) := by
    rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, ← stalkMap_comp, ← stalkMap_comp,
      ← LinearMap.add_apply, ← stalkMap_add, Limits.biprod.total, stalkMap_id, LinearMap.id_apply]
  rw [hdecomp]
  exact S.add_mem (hmem M₁ inl₁ h₁ _) (hmem M₂ inl₂ h₂ _)

/-- A quasi-coherent finite-type `𝒪_X`-module `N` globally generated over a quasi-compact open
`U ⊆ X` receives a morphism from a finite free `𝒪_X`-module whose stalk maps are surjective at
every point of `U`. -/
theorem exists_fin_free_stalkMap_surjective_on (N : X.Modules) [N.IsQuasicoherent]
    [N.IsFiniteType] {U : X.Opens} (hU : IsCompact (U : Set X))
    (hN : N.IsGloballyGeneratedOn U) :
    ∃ (n : ℕ) (ψ : (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.free X
        (ULift.{u} (Fin n))).obj ⟶ N),
      ∀ x ∈ U, Function.Surjective (stalkMap ψ x) := by
  classical
  have hN' := (isGloballyGeneratedOn_iff).mp hN
  have hpt : ∀ x : U, ∃ (W : X.Opens) (_ : x.1 ∈ W) (S : Finset Γ(N, ⊤)),
      Epi ((restrictFunctor W.ι).map
        ((N.freeHomEquiv.symm fun k : ULift.{u} (Fin S.card) ↦
          N.sectionsEquivTop.symm (S.equivFin.symm k.down).1 :
          (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.free X
            (ULift.{u} (Fin S.card))).obj ⟶ N))) := by
    rintro ⟨x, hxU⟩
    obtain ⟨_, ⟨V, hV, rfl⟩, hxV, -⟩ :=
      X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
    have _ : Module.Finite Γ(X, V) Γ(N, V) := N.finite_sections_of_isAffineOpen V hV
    obtain ⟨n, g₀, hg₀⟩ := Module.Finite.exists_fin (R := Γ(X, V)) (M := Γ(N, V))
    have hspan_x : Submodule.span (X.presheaf.stalk x)
        (Set.range fun j : Fin n ↦ N.presheaf.germ V x hxV (g₀ j)) = ⊤ := by
      have h := span_germ_eq_top_of_span_sections hV ⟨x, hxV⟩ (Set.range g₀) hg₀
      rwa [← Set.range_comp] at h
    have hex_fin (j : Fin n) : ∃ (Sj : Finset Γ(N, ⊤)),
        N.presheaf.germ V x hxV (g₀ j) ∈ Submodule.span (X.presheaf.stalk x)
          ((fun s : Γ(N, ⊤) ↦ N.presheaf.germ ⊤ x (Opens.mem_top x) s) '' (Sj : Set Γ(N, ⊤))) := by
      have hmem : N.presheaf.germ V x hxV (g₀ j) ∈ Submodule.span (X.presheaf.stalk x)
          (Set.range fun s : Γ(N, ⊤) ↦ N.presheaf.germ ⊤ x (Opens.mem_top x) s) :=
        (hN' x hxU).symm ▸ Submodule.mem_top
      obtain ⟨k, c, g, hg⟩ := Submodule.mem_span_set'.mp hmem
      choose sg hsg using fun i : Fin k ↦ (g i).2
      refine ⟨Finset.univ.image sg, ?_⟩
      rw [← hg]
      exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ (c i)
        (Submodule.subset_span ⟨sg i, Finset.mem_image_of_mem _ (Finset.mem_univ i), hsg i⟩)
    choose Sj hSj using hex_fin
    let S : Finset Γ(N, ⊤) := Finset.univ.biUnion Sj
    let eS := S.equivFin
    let sSec : ULift.{u} (Fin S.card) → N.sections :=
      fun k ↦ N.sectionsEquivTop.symm (eS.symm k.down).1
    let φ : (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.free X
        (ULift.{u} (Fin S.card))).obj ⟶ N := N.freeHomEquiv.symm sSec
    have hsurj_x : Function.Surjective (stalkMap φ x) := by
      rw [← LinearMap.range_eq_top]
      refine top_unique ?_
      rw [← hspan_x, Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      have hmem_S : N.presheaf.germ V x hxV (g₀ j) ∈ Submodule.span (X.presheaf.stalk x)
          ((fun s : Γ(N, ⊤) ↦ N.presheaf.germ ⊤ x (Opens.mem_top x) s) '' (S : Set Γ(N, ⊤))) :=
        Submodule.span_mono (Set.image_mono (Finset.coe_subset.mpr
          (Finset.subset_biUnion_of_mem Sj (Finset.mem_univ j)))) (hSj j)
      have hle : Submodule.span (X.presheaf.stalk x)
          ((fun s : Γ(N, ⊤) ↦ N.presheaf.germ ⊤ x (Opens.mem_top x) s) '' (S : Set Γ(N, ⊤))) ≤
          LinearMap.range (stalkMap φ x) := by
        rw [Submodule.span_le]
        rintro _ ⟨s, hs, rfl⟩
        let k : ULift.{u} (Fin S.card) := ⟨eS ⟨s, hs⟩⟩
        refine ⟨freeStalkBasis (ULift.{u} (Fin S.card)) x k, ?_⟩
        rw [stalkMap_freeHomEquiv_symm_freeStalkBasis N sSec φ rfl x k]
        simp [sSec, k, eS]
      exact hle hmem_S
    obtain ⟨W, hxW, hW_epi⟩ := (surjective_stalkMap_iff_exists_epi_restrict φ x).mp hsurj_x
    exact ⟨W, hxW, S, hW_epi⟩
  choose W hxW S hW_epi using hpt
  obtain ⟨F, hF⟩ := hU.elim_finite_subcover (fun x : U ↦ (W x : Set X)) (fun x ↦ (W x).isOpen)
    fun x hx ↦ Set.mem_iUnion.mpr ⟨⟨x, hx⟩, hxW ⟨x, hx⟩⟩
  let Stot : Finset Γ(N, ⊤) := F.biUnion S
  let eTot := Stot.equivFin
  let sTot : ULift.{u} (Fin Stot.card) → N.sections :=
    fun k ↦ N.sectionsEquivTop.symm (eTot.symm k.down).1
  let total : (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.free X
      (ULift.{u} (Fin Stot.card))).obj ⟶ N := N.freeHomEquiv.symm sTot
  refine ⟨Stot.card, total, fun x hxU ↦ ?_⟩
  obtain ⟨i, hiF, hxi⟩ := Set.mem_iUnion₂.mp (hF hxU)
  let φi : (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.free X
      (ULift.{u} (Fin (S i).card))).obj ⟶ N :=
    N.freeHomEquiv.symm fun k : ULift.{u} (Fin (S i).card) ↦
      N.sectionsEquivTop.symm ((S i).equivFin.symm k.down).1
  have hsurj_i : Function.Surjective (stalkMap φi x) := by
    intro y
    let ux : (W i).toScheme := ⟨x, hxi⟩
    let y' : N.presheaf.stalk ((W i).ι ux) := y
    obtain ⟨w, hw⟩ := (epi_iff_forall_surjective_stalkMap _).mp (hW_epi i) ux
      ((restrictStalkAddEquiv (W i).ι ux N).symm y')
    refine ⟨restrictStalkAddEquiv (W i).ι ux _ w, ?_⟩
    have hcomm := restrictStalkAddEquiv_stalkMap (W i).ι φi ux w
    have happ : restrictStalkAddEquiv (W i).ι ux N
        (stalkMap ((restrictFunctor (W i).ι).map φi) ux w) = y' :=
      (congrArg (restrictStalkAddEquiv (W i).ι ux N) hw).trans (AddEquiv.apply_symm_apply _ _)
    exact hcomm.symm.trans happ
  rw [← LinearMap.range_eq_top]
  refine top_unique ?_
  have hri : LinearMap.range (stalkMap φi x) = ⊤ := LinearMap.range_eq_top.mpr hsurj_i
  rw [← hri]
  rintro _ ⟨z, rfl⟩
  rw [← (freeStalkBasis (ULift.{u} (Fin (S i).card)) x).sum_repr z, map_sum]
  refine Submodule.sum_mem _ fun k _ ↦ ?_
  rw [LinearMap.map_smul]
  refine Submodule.smul_mem _ _ ?_
  let sVal := ((S i).equivFin.symm k.down).1
  have hsVal : sVal ∈ Stot :=
    Finset.mem_biUnion.mpr ⟨i, hiF, ((S i).equivFin.symm k.down).2⟩
  let kTot : ULift.{u} (Fin Stot.card) := ⟨eTot ⟨sVal, hsVal⟩⟩
  refine ⟨freeStalkBasis (ULift.{u} (Fin Stot.card)) x kTot, ?_⟩
  rw [stalkMap_freeHomEquiv_symm_freeStalkBasis N sTot total rfl x kTot,
    stalkMap_freeHomEquiv_symm_freeStalkBasis N _ φi rfl x k]
  simp [sTot, kTot, eTot, sVal]

end GlobalGenerationHelpers

end AlgebraicGeometry.Scheme.Modules

namespace TauCeti.AlgebraicGeometry.InvertibleSheaf

section SerreTheoremA

variable {X : Scheme.{u}}

private noncomputable def modTensor (F G : X.Modules) : X.Modules :=
  TauCeti.SheafOfModules.tensorProduct X.sheaf F G

private noncomputable def modTensorStalkEquiv (F G : X.Modules) (x : X) :
    (modTensor F G).presheaf.stalk x ≃ₗ[X.presheaf.stalk x]
      F.presheaf.stalk x ⊗[X.presheaf.stalk x] G.presheaf.stalk x :=
  TauCeti.SheafOfModules.tensorStalkEquiv X.sheaf F G x

private def tmulMap (A B : X.Modules) (U : X.Opens) :
    Γ(A, U) →ₗ[Γ(X, U)] Γ(B, U) →ₗ[Γ(X, U)] Γ(A ⊗ B, U) :=
  TensorProduct.curry (Functor.LaxMonoidal.μ (Scheme.Modules.sectionsFunctor U) A B).hom

private def tmulMod (A B : X.Modules) (U : X.Opens) (s : Γ(A, U)) (t : Γ(B, U)) :
    Γ(A ⊗ B, U) :=
  tmulMap A B U s t

private lemma tmulMod_smul_left (A B : X.Modules) (U : X.Opens) (r : Γ(X, U))
    (s : Γ(A, U)) (t : Γ(B, U)) :
    tmulMod A B U (r • s) t = r • tmulMod A B U s t := by
  dsimp only [tmulMod]; rw [map_smul, LinearMap.smul_apply]

private lemma tmulMod_smul_right (A B : X.Modules) (U : X.Opens) (r : Γ(X, U))
    (s : Γ(A, U)) (t : Γ(B, U)) :
    tmulMod A B U s (r • t) = r • tmulMod A B U s t :=
  map_smul (tmulMap A B U s) r t

private lemma tmulMod_sub_right (A B : X.Modules) (U : X.Opens) (s : Γ(A, U))
    (t₁ t₂ : Γ(B, U)) :
    tmulMod A B U s (t₁ - t₂) = tmulMod A B U s t₁ - tmulMod A B U s t₂ :=
  map_sub (tmulMap A B U s) t₁ t₂

private lemma tmulMod_zero_right (A B : X.Modules) (U : X.Opens) (s : Γ(A, U)) :
    tmulMod A B U s 0 = 0 :=
  map_zero (tmulMap A B U s)

private lemma map_tmulMod (A B : X.Modules) {U V : X.Opens} (j : V ⟶ U)
    (s : Γ(A, U)) (t : Γ(B, U)) :
    (A ⊗ B).presheaf.map j.op (tmulMod A B U s t) =
      tmulMod A B V (A.presheaf.map j.op s) (B.presheaf.map j.op t) := by
  let F : X.Modules ⥤ PresheafOfModulesOfCommRing.{u} X.presheaf := _root_.SheafOfModules.forget _
  let : F.LaxMonoidal := TauCeti.SheafOfModules.forgetLaxMonoidal X.sheaf
  exact (PresheafOfModules.naturality_apply (Functor.LaxMonoidal.μ F A B) j.op
    (s ⊗ₜ[Γ(X, U)] t)).symm

private def tensorPowLeftMod (L : InvertibleSheaf X) (M : X.Modules) : ℕ → X.Modules
  | 0 => M
  | k + 1 => L.obj ⊗ tensorPowLeftMod L M k

private lemma isQuasicoherent_tensorPowLeftMod (L : InvertibleSheaf X) (M : X.Modules)
    [M.IsQuasicoherent] : ∀ k : ℕ, (tensorPowLeftMod L M k).IsQuasicoherent
  | 0 => ‹M.IsQuasicoherent›
  | k + 1 => by
    have : L.obj.IsQuasicoherent :=
      have : TauCeti.SheafOfModules.IsInvertible (R := X.ringCatSheaf) L.obj := L.property
      inferInstance
    have : (tensorPowLeftMod L M k).IsQuasicoherent := isQuasicoherent_tensorPowLeftMod L M k
    change (L.obj ⊗ tensorPowLeftMod L M k).IsQuasicoherent; infer_instance

private def tensorPowLeftModSection (L : InvertibleSheaf X) (M : X.Modules) :
    (k : ℕ) → (U : X.Opens) → Γ(L.obj, U) → Γ(M, U) → Γ(tensorPowLeftMod L M k, U)
  | 0, _, _, t => t
  | k + 1, U, s, t =>
    tmulMod L.obj (tensorPowLeftMod L M k) U s (tensorPowLeftModSection L M k U s t)

private lemma map_tensorPowLeftModSection (L : InvertibleSheaf X) (M : X.Modules) (k : ℕ)
    {U V : X.Opens} (j : V ⟶ U) (s : Γ(L.obj, U)) (t : Γ(M, U)) :
    (tensorPowLeftMod L M k).presheaf.map j.op (tensorPowLeftModSection L M k U s t) =
      tensorPowLeftModSection L M k V (L.obj.presheaf.map j.op s) (M.presheaf.map j.op t) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change (L.obj ⊗ tensorPowLeftMod L M k).presheaf.map j.op
      (tmulMod L.obj (tensorPowLeftMod L M k) U s (tensorPowLeftModSection L M k U s t)) = _
    rw [map_tmulMod, ih]; rfl

private lemma tensorPowLeftModSection_smul_left (L : InvertibleSheaf X) (M : X.Modules) (k : ℕ)
    (U : X.Opens) (r : Γ(X, U)) (s : Γ(L.obj, U)) (t : Γ(M, U)) :
    tensorPowLeftModSection L M k U (r • s) t = r ^ k • tensorPowLeftModSection L M k U s t := by
  induction k with
  | zero => change (t : Γ(M, U)) = r ^ 0 • t; rw [pow_zero, one_smul]
  | succ k ih =>
    change tmulMod L.obj (tensorPowLeftMod L M k) U (r • s)
        (tensorPowLeftModSection L M k U (r • s) t) =
      r ^ (k + 1) • tmulMod L.obj (tensorPowLeftMod L M k) U s
        (tensorPowLeftModSection L M k U s t)
    rw [ih, tmulMod_smul_left, tmulMod_smul_right, smul_smul, ← pow_succ']

private lemma tensorPowLeftModSection_smul_right (L : InvertibleSheaf X) (M : X.Modules) (k : ℕ)
    (U : X.Opens) (r : Γ(X, U)) (s : Γ(L.obj, U)) (t : Γ(M, U)) :
    tensorPowLeftModSection L M k U s (r • t) = r • tensorPowLeftModSection L M k U s t := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change tmulMod L.obj (tensorPowLeftMod L M k) U s
        (tensorPowLeftModSection L M k U s (r • t)) =
      r • tmulMod L.obj (tensorPowLeftMod L M k) U s (tensorPowLeftModSection L M k U s t)
    rw [ih, tmulMod_smul_right]

private def mulPowModSection (L : InvertibleSheaf X) {M : X.Modules} {m : ℕ} :
    (d : ℕ) → (U : X.Opens) → Γ(L.obj, U) → Γ(tensorPowLeftMod L M m, U) →
      Γ(tensorPowLeftMod L M (m + d), U)
  | 0, _, _, w => w
  | d + 1, U, s, w =>
    tmulMod L.obj (tensorPowLeftMod L M (m + d)) U s (mulPowModSection L d U s w)

private lemma map_mulPowModSection (L : InvertibleSheaf X) {M : X.Modules} {m : ℕ}
    (d : ℕ) {U V : X.Opens} (j : V ⟶ U) (s : Γ(L.obj, U)) (w : Γ(tensorPowLeftMod L M m, U)) :
    (tensorPowLeftMod L M (m + d)).presheaf.map j.op (mulPowModSection L d U s w) =
      mulPowModSection L d V (L.obj.presheaf.map j.op s)
        ((tensorPowLeftMod L M m).presheaf.map j.op w) := by
  induction d with
  | zero => rfl
  | succ d ih =>
    change (L.obj ⊗ tensorPowLeftMod L M (m + d)).presheaf.map j.op
      (tmulMod L.obj (tensorPowLeftMod L M (m + d)) U s (mulPowModSection L d U s w)) = _
    rw [map_tmulMod, ih]; rfl

private lemma mulPowModSection_sub (L : InvertibleSheaf X) {M : X.Modules} {m : ℕ}
    (d : ℕ) (U : X.Opens) (s : Γ(L.obj, U)) (w₁ w₂ : Γ(tensorPowLeftMod L M m, U)) :
    mulPowModSection L d U s (w₁ - w₂) =
      mulPowModSection L d U s w₁ - mulPowModSection L d U s w₂ := by
  induction d with
  | zero => rfl
  | succ d ih =>
    change tmulMod L.obj (tensorPowLeftMod L M (m + d)) U s (mulPowModSection L d U s (w₁ - w₂)) = _
    rw [ih, tmulMod_sub_right]; rfl

private lemma mulPowModSection_zero (L : InvertibleSheaf X) (M : X.Modules) (m d : ℕ)
    (U : X.Opens) (s : Γ(L.obj, U)) :
    mulPowModSection L (M := M) (m := m) d U s 0 = 0 := by
  induction d with
  | zero => rfl
  | succ d ih =>
    change tmulMod L.obj (tensorPowLeftMod L M (m + d)) U s (mulPowModSection L d U s 0) = 0
    rw [ih, tmulMod_zero_right]

private lemma mulPowModSection_smul_right (L : InvertibleSheaf X) {M : X.Modules} {m : ℕ}
    (d : ℕ) (U : X.Opens) (r : Γ(X, U)) (s : Γ(L.obj, U)) (w : Γ(tensorPowLeftMod L M m, U)) :
    mulPowModSection L d U s (r • w) = r • mulPowModSection L d U s w := by
  induction d with
  | zero => rfl
  | succ d ih =>
    change tmulMod L.obj (tensorPowLeftMod L M (m + d)) U s (mulPowModSection L d U s (r • w)) = _
    rw [ih, tmulMod_smul_right]; rfl

private lemma mulPowModSection_smul (L : InvertibleSheaf X) {M : X.Modules} {m : ℕ}
    (d : ℕ) (U : X.Opens) (r : Γ(X, U)) (e : Γ(L.obj, U)) (w : Γ(tensorPowLeftMod L M m, U)) :
    mulPowModSection L d U (r • e) w = mulPowModSection L d U e (r ^ d • w) := by
  induction d with
  | zero => change (w : Γ(tensorPowLeftMod L M m, U)) = r ^ 0 • w; rw [pow_zero, one_smul]
  | succ d ih =>
    change tmulMod L.obj (tensorPowLeftMod L M (m + d)) U (r • e)
        (mulPowModSection L d U (r • e) w) =
      tmulMod L.obj (tensorPowLeftMod L M (m + d)) U e
        (mulPowModSection L d U e (r ^ (d + 1) • w))
    rw [tmulMod_smul_left, ih, ← tmulMod_smul_right, ← mulPowModSection_smul_right,
      smul_smul, ← pow_succ']

private lemma mulPowModSection_tensorPowLeftModSection (L : InvertibleSheaf X) (M : X.Modules)
    (m d : ℕ) (U : X.Opens) (s : Γ(L.obj, U)) (t : Γ(M, U)) :
    mulPowModSection L d U s (tensorPowLeftModSection L M m U s t) =
      tensorPowLeftModSection L M (m + d) U s t := by
  induction d with
  | zero => rfl
  | succ d ih =>
    change tmulMod L.obj (tensorPowLeftMod L M (m + d)) U s
        (mulPowModSection L d U s (tensorPowLeftModSection L M m U s t)) =
      tmulMod L.obj (tensorPowLeftMod L M (m + d)) U s
        (tensorPowLeftModSection L M (m + d) U s t)
    rw [ih]

private theorem exists_tensorPowLeftModSection_eq [CompactSpace X] [QuasiSeparatedSpace X]
    (L : InvertibleSheaf X) (M : X.Modules) [M.IsQuasicoherent]
    (s : Γ(L.obj, ⊤)) (t : Γ(M, L.obj.nonvanishingLocus s)) :
    ∃ (k : ℕ) (u : Γ(tensorPowLeftMod L M k, ⊤)),
      (tensorPowLeftMod L M k).presheaf.map (L.obj.nonvanishingLocus s).leTop.op u =
        tensorPowLeftModSection L M k (L.obj.nonvanishingLocus s)
          (L.obj.presheaf.map (L.obj.nonvanishingLocus s).leTop.op s) t := by
  classical
  let Us : X.Opens := L.obj.nonvanishingLocus s
  have hchart (x : X) : ∃ W : X.affineOpens, x ∈ W.1 ∧
      ∃ (T : X.Opens) (_ : SheafOfModules.free (R := X.ringCatSheaf.over T) PUnit ≅ L.obj.over T),
        W.1 ≤ T := by
    obtain ⟨T, tr, hxT⟩ := Scheme.Modules.exists_mem_trivialization L.obj x
    obtain ⟨_, ⟨W, hW, rfl⟩, hxW, hWT⟩ :=
      X.isBasis_affineOpens.exists_subset_of_mem_open hxT T.isOpen
    exact ⟨⟨W, hW⟩, hxW, T, tr, hWT⟩
  choose W hxW T tr hWT using hchart
  obtain ⟨F, hF⟩ := isCompact_univ.elim_finite_subcover (fun x : X ↦ ((W x).1 : Set X))
    (fun x ↦ (W x).1.isOpen) (fun x _ ↦ Set.mem_iUnion.mpr ⟨x, hxW x⟩)
  have hFcov : (⊤ : X.Opens) ≤ ⨆ i : F, (W i.1).1 := fun x _ ↦ by
    obtain ⟨z, hzF, hxz⟩ := Set.mem_iUnion₂.mp (hF (Set.mem_univ x))
    exact Opens.mem_iSup.mpr ⟨⟨z, hzF⟩, hxz⟩
  let e (i : F) : Γ(L.obj, (W i.1).1) := L.obj.presheaf.map (homOfLE (hWT i.1)).op
    (Scheme.Modules.trivializationGenerator L.obj (tr i.1))
  let f (i : F) : Γ(X, (W i.1).1) := Scheme.Modules.trivializationCoordinate L.obj (tr i.1)
    (homOfLE (hWT i.1)) (L.obj.presheaf.map (W i.1).1.leTop.op s)
  have hsf (i : F) : L.obj.presheaf.map (W i.1).1.leTop.op s = f i • e i :=
    Scheme.Modules.eq_trivializationCoordinate_smul_map_trivializationGenerator L.obj (tr i.1)
      (homOfLE (hWT i.1)) (L.obj.presheaf.map (W i.1).1.leTop.op s)
  have hbasic (i : F) : X.basicOpen (f i) = (W i.1).1 ⊓ Us := by
    rw [← Scheme.Modules.nonvanishingLocus_eq_basicOpen (tr i.1) (homOfLE (hWT i.1)),
      Scheme.Modules.nonvanishingLocus_map]
  have hext (i : F) := M.exists_pow_smul_eq_map (W i.1).2 (f i) (hbasic i) inf_le_left
    (M.presheaf.map (homOfLE (inf_le_right : (W i.1).1 ⊓ Us ≤ Us)).op t)
  choose m₀ v₀ hv₀ using hext
  let m : ℕ := Finset.univ.sup m₀
  have hm_ge (i : F) : m₀ i ≤ m := Finset.le_sup (f := m₀) (Finset.mem_univ i)
  let v (i : F) : Γ(M, (W i.1).1) := f i ^ (m - m₀ i) • v₀ i
  let w (i : F) : Γ(tensorPowLeftMod L M m, (W i.1).1) :=
    tensorPowLeftModSection L M m (W i.1).1 (e i) (v i)
  let target₀ : Γ(tensorPowLeftMod L M m, Us) :=
    tensorPowLeftModSection L M m Us (L.obj.presheaf.map Us.leTop.op s) t
  have hw_res (i : F) : (tensorPowLeftMod L M m).presheaf.map
      (homOfLE (inf_le_left : (W i.1).1 ⊓ Us ≤ (W i.1).1)).op (w i) =
      (tensorPowLeftMod L M m).presheaf.map
        (homOfLE (inf_le_right : (W i.1).1 ⊓ Us ≤ Us)).op target₀ := by
    have hv_res : M.presheaf.map (homOfLE (inf_le_left : (W i.1).1 ⊓ Us ≤ (W i.1).1)).op (v i) =
        X.presheaf.map (homOfLE (inf_le_left : (W i.1).1 ⊓ Us ≤ (W i.1).1)).op (f i) ^ m •
          M.presheaf.map (homOfLE (inf_le_right : (W i.1).1 ⊓ Us ≤ Us)).op t := by
      rw [Scheme.Modules.map_smul, map_pow, ← hv₀ i, smul_smul, ← pow_add,
        Nat.sub_add_cancel (hm_ge i)]
    have hs_res : L.obj.presheaf.map (homOfLE (inf_le_right : (W i.1).1 ⊓ Us ≤ Us)).op
        (L.obj.presheaf.map Us.leTop.op s) =
        X.presheaf.map (homOfLE (inf_le_left : (W i.1).1 ⊓ Us ≤ (W i.1).1)).op (f i) •
          L.obj.presheaf.map (homOfLE (inf_le_left : (W i.1).1 ⊓ Us ≤ (W i.1).1)).op (e i) := by
      have htop : L.obj.presheaf.map (homOfLE (inf_le_right : (W i.1).1 ⊓ Us ≤ Us)).op
          (L.obj.presheaf.map Us.leTop.op s) =
          L.obj.presheaf.map (homOfLE (inf_le_left : (W i.1).1 ⊓ Us ≤ (W i.1).1)).op
            (L.obj.presheaf.map (W i.1).1.leTop.op s) := by
        rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply, ← Functor.map_comp,
          ← Functor.map_comp]; rfl
      rw [htop, hsf i, Scheme.Modules.map_smul]
    dsimp only [w, target₀]
    rw [map_tensorPowLeftModSection, map_tensorPowLeftModSection, hv_res,
      hs_res, tensorPowLeftModSection_smul_right, tensorPowLeftModSection_smul_left]
  have : (tensorPowLeftMod L M m).IsQuasicoherent := isQuasicoherent_tensorPowLeftMod L M m
  have hoverlap (p : F × F) : ∃ d₀ : ℕ,
      X.presheaf.map (homOfLE (inf_le_left : (W p.1.1).1 ⊓ (W p.2.1).1 ≤ (W p.1.1).1)).op
          (f p.1) ^ d₀ •
        ((tensorPowLeftMod L M m).presheaf.map (homOfLE inf_le_left).op (w p.1) -
          (tensorPowLeftMod L M m).presheaf.map (homOfLE inf_le_right).op (w p.2)) = 0 := by
    let O : X.Opens := (W p.1.1).1 ⊓ (W p.2.1).1
    have hOc : IsCompact (O : Set X) :=
      QuasiSeparatedSpace.inter_isCompact ((W p.1.1).1 : Set X) ((W p.2.1).1 : Set X)
        (W p.1.1).1.isOpen (W p.1.1).2.isCompact (W p.2.1).1.isOpen (W p.2.1).2.isCompact
    let fp := X.presheaf.map (homOfLE (inf_le_left : O ≤ (W p.1.1).1)).op (f p.1)
    refine (tensorPowLeftMod L M m).exists_pow_smul_eq_zero_of_isCompact hOc fp _ ?_
    have hbo : X.basicOpen fp ≤ O ⊓ Us := by
      rw [X.basicOpen_res, hbasic p.1]; exact inf_le_inf_left O inf_le_right
    have h1 : X.basicOpen fp ≤ (W p.1.1).1 ⊓ Us := hbo.trans (inf_le_inf_right Us inf_le_left)
    have h2 : X.basicOpen fp ≤ (W p.2.1).1 ⊓ Us := hbo.trans (inf_le_inf_right Us inf_le_right)
    rw [Scheme.Modules.basicOpenRestrict_apply, map_sub, sub_eq_zero,
      ← Functor.map_comp_apply, ← Functor.map_comp_apply, ← op_comp, ← op_comp,
      Subsingleton.elim (homOfLE (X.basicOpen_le fp) ≫ homOfLE inf_le_left)
        (homOfLE h1 ≫ homOfLE inf_le_left),
      Subsingleton.elim (homOfLE (X.basicOpen_le fp) ≫ homOfLE inf_le_right)
        (homOfLE h2 ≫ homOfLE inf_le_left),
      op_comp, op_comp, Functor.map_comp_apply, Functor.map_comp_apply,
      hw_res p.1, hw_res p.2, ← Functor.map_comp_apply, ← Functor.map_comp_apply]; rfl
  choose d₀ hd₀ using hoverlap
  let d : ℕ := Finset.univ.sup d₀
  let k : ℕ := m + d
  let z (i : F) : Γ(tensorPowLeftMod L M k, (W i.1).1) :=
    mulPowModSection L d (W i.1).1 (L.obj.presheaf.map (W i.1).1.leTop.op s) (w i)
  have hcompat : TopCat.Presheaf.IsCompatible (tensorPowLeftMod L M k).presheaf
      (fun i : F ↦ (W i.1).1) z := by
    intro i j
    let O : X.Opens := (W i.1).1 ⊓ (W j.1).1
    have hkill : X.presheaf.map (homOfLE (inf_le_left : O ≤ (W i.1).1)).op (f i) ^ d •
        ((tensorPowLeftMod L M m).presheaf.map (homOfLE inf_le_left).op (w i) -
          (tensorPowLeftMod L M m).presheaf.map (homOfLE inf_le_right).op (w j)) = 0 := by
      have hle : d₀ (i, j) ≤ d := Finset.le_sup (f := d₀) (Finset.mem_univ (i, j))
      rw [← Nat.sub_add_cancel hle, pow_add, mul_smul, hd₀ (i, j), smul_zero]
    have hsO : L.obj.presheaf.map O.leTop.op s =
        X.presheaf.map (homOfLE (inf_le_left : O ≤ (W i.1).1)).op (f i) •
          L.obj.presheaf.map (homOfLE (inf_le_left : O ≤ (W i.1).1)).op (e i) := by
      have htop : L.obj.presheaf.map O.leTop.op s = L.obj.presheaf.map
          (homOfLE (inf_le_left : O ≤ (W i.1).1)).op (L.obj.presheaf.map (W i.1).1.leTop.op s) := by
        rw [← Functor.map_comp_apply]; rfl
      rw [htop, hsf i, Scheme.Modules.map_smul]
    change (tensorPowLeftMod L M k).presheaf.map (homOfLE (inf_le_left : O ≤ (W i.1).1)).op (z i) =
      (tensorPowLeftMod L M k).presheaf.map (homOfLE (inf_le_right : O ≤ (W j.1).1)).op (z j)
    rw [← sub_eq_zero]; dsimp only [z]; rw [map_mulPowModSection, map_mulPowModSection,
      ← Functor.map_comp_apply L.obj.presheaf, ← Functor.map_comp_apply L.obj.presheaf,
      Subsingleton.elim ((W i.1).1.leTop.op ≫ (homOfLE (inf_le_left : O ≤ (W i.1).1)).op)
        O.leTop.op,
      Subsingleton.elim ((W j.1).1.leTop.op ≫ (homOfLE (inf_le_right : O ≤ (W j.1).1)).op)
        O.leTop.op,
      ← mulPowModSection_sub, hsO, mulPowModSection_smul, hkill, mulPowModSection_zero L M m d O _]
  let S_sheaf : TopCat.Sheaf AddCommGrpCat X :=
    ⟨(tensorPowLeftMod L M k).presheaf, (tensorPowLeftMod L M k).isSheaf⟩
  obtain ⟨u, hu, -⟩ := S_sheaf.existsUnique_gluing' (fun i : F ↦ (W i.1).1) ⊤
    (fun i ↦ (W i.1).1.leTop) hFcov z hcompat
  refine ⟨k, u, TopCat.Sheaf.eq_of_locally_eq' S_sheaf
    (fun i : F ↦ (W i.1).1 ⊓ Us) Us (fun i ↦ homOfLE inf_le_right)
    (by rw [← iSup_inf_eq]; exact le_inf (le_top.trans hFcov) le_rfl) _ _ fun i ↦ ?_⟩
  have hu_i : (tensorPowLeftMod L M k).presheaf.map
      (homOfLE (inf_le_right : (W i.1).1 ⊓ Us ≤ Us)).op
        ((tensorPowLeftMod L M k).presheaf.map Us.leTop.op u) =
      (tensorPowLeftMod L M k).presheaf.map
        (homOfLE (inf_le_left : (W i.1).1 ⊓ Us ≤ (W i.1).1)).op (z i) := by
    rw [← hu i, ← Functor.map_comp_apply, ← Functor.map_comp_apply]; rfl
  rw [hu_i]; dsimp only [z]
  have hs_eq : L.obj.presheaf.map (homOfLE (inf_le_left : (W i.1).1 ⊓ Us ≤ (W i.1).1)).op
      (L.obj.presheaf.map (W i.1).1.leTop.op s) = L.obj.presheaf.map
        (homOfLE (inf_le_right : (W i.1).1 ⊓ Us ≤ Us)).op (L.obj.presheaf.map Us.leTop.op s) := by
    rw [← Functor.map_comp_apply, ← Functor.map_comp_apply]; rfl
  rw [map_mulPowModSection, hw_res i, hs_eq, ← map_mulPowModSection,
    mulPowModSection_tensorPowLeftModSection]

private lemma span_germ_tmulMod_eq_top {A B : X.Modules} {V : X.Opens} {x : X} (hxV : x ∈ V)
    (s : Γ(A, V)) (hs : Submodule.span (X.presheaf.stalk x) {A.presheaf.germ V x hxV s} = ⊤)
    (T : Set Γ(B, V))
    (hT : Submodule.span (X.presheaf.stalk x)
      ((fun b : Γ(B, V) ↦ B.presheaf.germ V x hxV b) '' T) = ⊤) :
    Submodule.span (X.presheaf.stalk x)
      ((fun b : Γ(B, V) ↦ (A ⊗ B).presheaf.germ V x hxV (tmulMod A B V s b)) '' T) = ⊤ := by
  let A' : _root_.SheafOfModules (TauCeti.SheafOfModules.ringCatSheaf X.sheaf) := A
  let B' : _root_.SheafOfModules (TauCeti.SheafOfModules.ringCatSheaf X.sheaf) := B
  let P : X.Modules := modTensor A B
  let eU := _root_.SheafOfModules.tensorUnderlyingIso A' B'
  let eP := TauCeti.SheafOfModules.tensorProductIso X.sheaf A' B'
  let hiso : A ⊗ B ≅ P := eU ≪≫ eP.symm
  let e := modTensorStalkEquiv A B x
  let f := Scheme.Modules.stalkLinearEquivOfIso hiso.symm x
  let S : Submodule (X.presheaf.stalk x) ((A ⊗ B).presheaf.stalk x) :=
    Submodule.span (X.presheaf.stalk x)
      ((fun b : Γ(B, V) ↦ (A ⊗ B).presheaf.germ V x hxV (tmulMod A B V s b)) '' T)
  have htmul_eq (b : Γ(B, V)) :
      f (e.symm (A.presheaf.germ V x hxV s ⊗ₜ[X.presheaf.stalk x] B.presheaf.germ V x hxV b)) =
        (A ⊗ B).presheaf.germ V x hxV (tmulMod A B V s b) := by
    let R₀ := TauCeti.SheafOfModules.ringCatSheaf X.sheaf
    let P₀ : PresheafOfModules R₀.obj := A'.val ⊗ B'.val
    let x0 : P₀.obj (op V) :=
      (s : A'.val.obj (op V)) ⊗ₜ[X.sheaf.obj.obj (op V)] (b : B'.val.obj (op V))
    have hunit : (TauCeti.SheafOfModules.sheafificationForgetAdjunction X.sheaf).unit.app P₀ =
        (PresheafOfModules.sheafificationAdjunction (𝟙 R₀.obj)).unit.app P₀ := by
      let adj₁ := TauCeti.SheafOfModules.sheafificationForgetAdjunction X.sheaf
      let adj₂ := PresheafOfModules.sheafificationAdjunction (𝟙 R₀.obj)
      let L := PresheafOfModules.sheafification (𝟙 R₀.obj)
      let u₂ : P₀ ⟶ (_root_.SheafOfModules.forget R₀).obj (L.obj P₀) := adj₂.unit.app P₀
      have hc : adj₁.counit.app (L.obj P₀) = adj₂.counit.app (L.obj P₀) :=
        (TauCeti.SheafOfModules.sheafificationForgetAdjunction_counit_app X.sheaf (L.obj P₀)).trans
          (TauCeti.SheafOfModules.sheafificationIso_hom _ (L.obj P₀))
      have h1 : adj₁.homEquiv P₀ (L.obj P₀) (L.map u₂ ≫ adj₁.counit.app (L.obj P₀)) =
          adj₁.unit.app P₀ := by
        rw [hc]
        have htri : L.map u₂ ≫ adj₂.counit.app (L.obj P₀) = 𝟙 (L.obj P₀) :=
          adj₂.left_triangle_components P₀
        rw [htri]
        refine (adj₁.homEquiv_unit P₀ (L.obj P₀) (𝟙 (L.obj P₀))).trans ?_
        rw [CategoryTheory.Functor.map_id]; exact Category.comp_id _
      have h2 : adj₁.homEquiv P₀ (L.obj P₀) (L.map u₂ ≫ adj₁.counit.app (L.obj P₀)) = u₂ := by
        have hnat : adj₁.unit.app P₀ ≫ (_root_.SheafOfModules.forget R₀).map (L.map u₂) =
            u₂ ≫ adj₁.unit.app ((_root_.SheafOfModules.forget R₀).obj (L.obj P₀)) :=
          (adj₁.unit.naturality u₂).symm
        rw [adj₁.homEquiv_unit, CategoryTheory.Functor.map_comp, ← Category.assoc, hnat,
          Category.assoc, adj₁.right_triangle_components (L.obj P₀)]
        exact Category.comp_id _
      exact h1.symm.trans h2
    have hcomp_μ := (TauCeti.SheafOfModules.forget_μ_comp_map (R := X.sheaf) hiso.hom).trans
      ((TauCeti.SheafOfModules.sheafificationForgetAdjunction X.sheaf).homEquiv_unit _ _ _)
    have heq_iso : eU.inv ≫ hiso.hom = eP.inv := by
      change eU.inv ≫ (eU ≪≫ eP.symm).hom = eP.inv; simp
    rw [heq_iso] at hcomp_μ
    change Functor.LaxMonoidal.μ (_root_.SheafOfModules.forget R₀) A' B' ≫
        (_root_.SheafOfModules.forget R₀).map hiso.hom =
      ((TauCeti.SheafOfModules.sheafificationForgetAdjunction X.sheaf).unit.app P₀) ≫
        (_root_.SheafOfModules.forget R₀).map eP.inv at hcomp_μ
    rw [hunit] at hcomp_μ
    have happ_eq := congrArg (fun φ : P₀ ⟶ (_root_.SheafOfModules.forget R₀).obj P ↦
        φ.app (op V) x0) hcomp_μ
    have hinv_hom : (Scheme.Modules.Hom.app hiso.inv V)
        ((Scheme.Modules.Hom.app hiso.hom V) (tmulMod A B V s b)) = tmulMod A B V s b :=
      ((Scheme.Modules.sectionsFunctor V).mapIso hiso).hom_inv_id_apply (tmulMod A B V s b)
    refine (congrArg (Scheme.Modules.stalkMap hiso.inv x)
      (TauCeti.SheafOfModules.tensorStalkEquiv_symm_tmul_germ X.sheaf A' B' x V hxV s b)).trans
      ?_
    refine (Scheme.Modules.stalkMap_germ hiso.inv V x hxV _).trans ?_
    refine congrArg ((A ⊗ B).presheaf.germ V x hxV) ?_
    exact (congrArg (Scheme.Modules.Hom.app hiso.inv V) happ_eq.symm).trans hinv_hom
  have hpure (a : A.presheaf.stalk x) (b : B.presheaf.stalk x) : f (e.symm (a ⊗ₜ b)) ∈ S := by
    have ha : a ∈ Submodule.span (X.presheaf.stalk x) {A.presheaf.germ V x hxV s} :=
      hs.symm ▸ Submodule.mem_top
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp ha
    rw [← TensorProduct.smul_tmul', LinearEquiv.map_smul, LinearEquiv.map_smul]
    refine S.smul_mem r ?_
    have hb := hT.symm ▸ (Submodule.mem_top : b ∈ ⊤)
    refine Submodule.span_induction
      (fun _ ⟨t, ht, h⟩ ↦ h ▸ htmul_eq t ▸ Submodule.subset_span ⟨t, ht, rfl⟩)
      (by rw [TensorProduct.tmul_zero, map_zero, map_zero]; exact S.zero_mem)
      (fun _ _ _ _ hu hv ↦ by
        rw [TensorProduct.tmul_add, map_add, map_add]; exact S.add_mem hu hv)
      (fun c _ _ hu ↦ by
        rw [TensorProduct.tmul_smul, LinearEquiv.map_smul, LinearEquiv.map_smul]
        exact S.smul_mem c hu) hb
  have hall (z : A.presheaf.stalk x ⊗[X.presheaf.stalk x] B.presheaf.stalk x) :
      f (e.symm z) ∈ S :=
    TensorProduct.inductionOn z hpure
      (fun _ _ hu hv ↦ by rw [map_add, map_add]; exact S.add_mem hu hv)
  refine Submodule.eq_top_iff'.mpr fun y ↦ ?_
  simpa only [LinearEquiv.symm_apply_apply, LinearEquiv.apply_symm_apply] using hall (e (f.symm y))

private lemma span_germ_tensorPowLeftModSection_eq_top (L : InvertibleSheaf X) (M : X.Modules)
    {V : X.Opens} {x : X} (hxV : x ∈ V) (s : Γ(L.obj, V))
    (hs : Submodule.span (X.presheaf.stalk x) {L.obj.presheaf.germ V x hxV s} = ⊤)
    (T : Set Γ(M, V))
    (hT : Submodule.span (X.presheaf.stalk x)
      ((fun t : Γ(M, V) ↦ M.presheaf.germ V x hxV t) '' T) = ⊤) :
    ∀ k : ℕ, Submodule.span (X.presheaf.stalk x)
      ((fun t : Γ(M, V) ↦
        (tensorPowLeftMod L M k).presheaf.germ V x hxV (tensorPowLeftModSection L M k V s t)) ''
          T) = ⊤
  | 0 => hT
  | k + 1 => by
    have ih := span_germ_tensorPowLeftModSection_eq_top L M hxV s hs T hT k
    have hstep := span_germ_tmulMod_eq_top hxV s hs
      (tensorPowLeftModSection L M k V s '' T) (by rwa [Set.image_image])
    rwa [Set.image_image] at hstep

private noncomputable def tensorPowLeftModIsoTensorNpow (L : InvertibleSheaf X) (M : X.Modules)
    (d : ℕ) : ∀ k : ℕ, tensorPowLeftMod (L.npow d) M k ≅ M ⊗ (L.npow (d * k)).obj
  | 0 => (ρ_ M).symm ≪≫
      whiskerLeftIso M ((InvertibleSheaf.trivialObjIsoUnit X).symm ≪≫
        eqToIso (congrArg (·.obj) (L.npow_zero).symm))
  | k + 1 =>
    have hmk : LineBundleClass.mk (tensorProduct (L.npow d) (L.npow (d * k))) =
        LineBundleClass.mk (L.npow (d * (k + 1))) := by
      rw [LineBundleClass.mk_tensorProduct, mk_npow, mk_npow, mk_npow, ← pow_add,
        mul_add, mul_one, add_comm]
    let eL := (LineBundleClass.mk_eq_mk_iff.mp hmk).some
    whiskerLeftIso _ (tensorPowLeftModIsoTensorNpow L M d k) ≪≫ (α_ _ M _).symm ≪≫
      whiskerRightIso (β_ _ M) _ ≪≫ α_ M _ _ ≪≫
      whiskerLeftIso M ((tensorProductObjIso _ _).symm ≪≫ eL)

/-- **Serre's asymptotic global generation theorem**: for an ample invertible sheaf `A` on `X` and
any quasi-coherent finite-type `𝒪_X`-module `M`, there exists `m₀ > 0` such that `M ⊗ A^{⊗ m}` is
globally generated over `X` for all `m ≥ m₀`. -/
theorem IsAmple.exists_forall_ge_isGloballyGeneratedOn_tensor_npow {A : InvertibleSheaf X}
    (hA : A.IsAmple) (M : X.Modules) [M.IsQuasicoherent] [M.IsFiniteType] :
    ∃ m₀ : ℕ, 0 < m₀ ∧ ∀ m : ℕ, m₀ ≤ m → (M ⊗ (A.npow m).obj).IsGloballyGeneratedOn ⊤ := by
  classical
  have hA' := isAmple_iff.mp hA
  have : CompactSpace X := hA'.compactSpace
  have : QuasiSeparatedSpace X := hA'.quasiSeparatedSpace
  obtain ⟨d, hd, hgen⟩ := hA'.exists_forall_ge_isGloballyGenerated (trivial X)
  let L := A.npow d
  choose sx hsx hVx_aff using (hgen d le_rfl L (by
    rw [mk_npow, LineBundleClass.mk_trivial, mul_one])).2
  obtain ⟨F, hF⟩ := isCompact_univ.elim_finite_subcover
    (fun x : X ↦ (L.obj.nonvanishingLocus (sx x) : Set X))
    (fun x ↦ (L.obj.nonvanishingLocus (sx x)).isOpen) (fun x _ ↦ Set.mem_iUnion.mpr ⟨x, hsx x⟩)
  let U (i : F) : X.Opens := L.obj.nonvanishingLocus (sx i.1)
  have hfin (i : F) : Module.Finite Γ(X, U i) Γ(M, U i) :=
    M.finite_sections_of_isAffineOpen (U i) (hVx_aff i.1)
  have hfg (i : F) : ∃ G : Finset Γ(M, U i),
      Submodule.span Γ(X, U i) (G : Set Γ(M, U i)) = ⊤ := (hfin i).fg_top
  choose G hG using hfg
  let I : Type u := Σ i : F, G i
  have : Fintype I := inferInstance
  choose kp u₀ hu₀ using fun p : I ↦ exists_tensorPowLeftModSection_eq L M (sx p.1.1) p.2.1
  let k₀ : ℕ := Finset.univ.sup kp
  have hkp_le (p : I) : kp p ≤ k₀ := Finset.le_sup (f := kp) (Finset.mem_univ p)
  let extSec (p : I) : Γ(tensorPowLeftMod L M k₀, ⊤) :=
    (Scheme.Modules.sectionsLinearEquiv
      (eqToIso (congrArg (tensorPowLeftMod L M) (Nat.add_sub_of_le (hkp_le p)))) ⊤)
      (mulPowModSection L (k₀ - kp p) ⊤ (sx p.1.1) (u₀ p))
  have hextSec_res (p : I) :
      (tensorPowLeftMod L M k₀).presheaf.map (U p.1).leTop.op (extSec p) =
        tensorPowLeftModSection L M k₀ (U p.1)
          (L.obj.presheaf.map (U p.1).leTop.op (sx p.1.1)) p.2.1 := by
    have hq_eq : kp p + (k₀ - kp p) = k₀ := Nat.add_sub_of_le (hkp_le p)
    have hstep : (tensorPowLeftMod L M (kp p + (k₀ - kp p))).presheaf.map (U p.1).leTop.op
        (mulPowModSection L (k₀ - kp p) ⊤ (sx p.1.1) (u₀ p)) =
        tensorPowLeftModSection L M (kp p + (k₀ - kp p)) (U p.1)
          (L.obj.presheaf.map (U p.1).leTop.op (sx p.1.1)) p.2.1 := by
      rw [map_mulPowModSection, hu₀ p, mulPowModSection_tensorPowLeftModSection]
    have hcast : ∀ (q₁ q₂ : ℕ) (hq : q₁ = q₂) (z : Γ(tensorPowLeftMod L M q₁, ⊤)),
        (tensorPowLeftMod L M q₂).presheaf.map (U p.1).leTop.op
          ((Scheme.Modules.sectionsLinearEquiv
            (eqToIso (congrArg (tensorPowLeftMod L M) hq)) ⊤) z) =
        (Scheme.Modules.sectionsLinearEquiv
          (eqToIso (congrArg (tensorPowLeftMod L M) hq)) (U p.1))
          ((tensorPowLeftMod L M q₁).presheaf.map (U p.1).leTop.op z) := by
      rintro q₁ _ rfl z; simp
    have hcast_sec : ∀ (q₁ q₂ : ℕ) (hq : q₁ = q₂),
        (Scheme.Modules.sectionsLinearEquiv
          (eqToIso (congrArg (tensorPowLeftMod L M) hq)) (U p.1))
          (tensorPowLeftModSection L M q₁ (U p.1)
            (L.obj.presheaf.map (U p.1).leTop.op (sx p.1.1)) p.2.1) =
        tensorPowLeftModSection L M q₂ (U p.1)
          (L.obj.presheaf.map (U p.1).leTop.op (sx p.1.1)) p.2.1 := by
      rintro q₁ _ rfl; simp
    dsimp only [extSec]
    rw [hcast _ _ hq_eq, hstep, hcast_sec _ _ hq_eq]
  have hgg_k0 : (tensorPowLeftMod L M k₀).IsGloballyGeneratedOn ⊤ := by
    rw [Scheme.Modules.isGloballyGeneratedOn_iff]
    intro x _
    obtain ⟨i, hiF, hxi⟩ := Set.mem_iUnion₂.mp (hF (Set.mem_univ x))
    let i' : F := ⟨i, hiF⟩
    have hxi' : x ∈ U i' := hxi
    have hs_span : Submodule.span (X.presheaf.stalk x)
        {L.obj.presheaf.germ (U i') x hxi' (L.obj.presheaf.map (U i').leTop.op (sx i))} = ⊤ := by
      rw [L.obj.presheaf.germ_res_apply (U i').leTop x hxi' (sx i)]
      exact (Scheme.Modules.mem_nonvanishingLocus_iff_of_mem (Opens.mem_top x)).mp hxi
    have hG_span : Submodule.span (X.presheaf.stalk x)
        ((fun t : Γ(M, U i') ↦ M.presheaf.germ (U i') x hxi' t) '' (G i' : Set Γ(M, U i'))) =
        ⊤ :=
      _root_.AlgebraicGeometry.Scheme.Modules.span_germ_eq_top_of_span_sections
        (hVx_aff i) ⟨x, hxi'⟩ (G i' : Set Γ(M, U i')) (hG i')
    have hk_span := span_germ_tensorPowLeftModSection_eq_top L M hxi'
      (L.obj.presheaf.map (U i').leTop.op (sx i)) hs_span (G i' : Set Γ(M, U i')) hG_span k₀
    refine top_unique (hk_span ▸ Submodule.span_mono ?_)
    rintro _ ⟨t, ht, rfl⟩
    let p : I := ⟨i', ⟨t, ht⟩⟩
    refine ⟨extSec p, ?_⟩
    exact ((tensorPowLeftMod L M k₀).presheaf.germ_res_apply (U i').leTop x hxi'
      (extSec p)).symm.trans (congrArg ((tensorPowLeftMod L M k₀).presheaf.germ (U i') x hxi')
      (hextSec_res p))
  have hgg_dk0 : (M ⊗ (A.npow (d * k₀)).obj).IsGloballyGeneratedOn ⊤ :=
    (Scheme.Modules.isGloballyGeneratedOn_iff_of_iso
      (tensorPowLeftModIsoTensorNpow A M d k₀) ⊤).mp hgg_k0
  refine ⟨d * k₀ + d, Nat.add_pos_right _ hd, fun m hm ↦ ?_⟩
  have hr : d ≤ m - d * k₀ := by omega
  have hAr : (A.npow (m - d * k₀)).obj.IsGloballyGeneratedOn ⊤ :=
    (isGloballyGeneratedOn_top_iff _).mpr
      (hgen (m - d * k₀) hr _ (by rw [mk_npow, LineBundleClass.mk_trivial, mul_one])).1
  have hmk : LineBundleClass.mk (tensorProduct (A.npow (d * k₀))
      (A.npow (m - d * k₀))) = LineBundleClass.mk (A.npow m) := by
    rw [LineBundleClass.mk_tensorProduct, mk_npow, mk_npow, mk_npow, ← pow_add,
      Nat.add_sub_of_le (by omega)]
  obtain ⟨eA⟩ := LineBundleClass.mk_eq_mk_iff.mp hmk
  have hiso : (M ⊗ (A.npow (d * k₀)).obj) ⊗ (A.npow (m - d * k₀)).obj ≅ M ⊗ (A.npow m).obj :=
    α_ _ _ _ ≪≫ whiskerLeftIso M ((tensorProductObjIso _ _).symm ≪≫ eA)
  exact (Scheme.Modules.isGloballyGeneratedOn_iff_of_iso hiso ⊤).mp (hgg_dk0.tensor hAr)

end SerreTheoremA

end TauCeti.AlgebraicGeometry.InvertibleSheaf

namespace TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf

/-- Every positive tensor power `E^{⊗ k}` (`k ≥ 1`) of a finite locally free sheaf `E` admits an
epimorphism onto the symmetric power `Sym^k E`. -/
theorem exists_epi_tensorPow_to_symmetricPower {X : Scheme.{u}} (E : FiniteLocallyFreeSheaf X) :
    ∀ k : ℕ, 0 < k →
      ∃ φ : (TauCeti.tensorPow E k).obj ⟶ ((symmetricPower X k).obj E).obj, Epi φ
  | 0, hk => absurd hk (lt_irrefl 0)
  | 1, _ =>
    let e1 : E.obj ≅ (SheafOfModules.symmetricPower X.sheaf 1).obj E.obj :=
      ((SheafOfModules.symmetricPowerOneIso X.sheaf).app E.obj).symm
    ⟨(ρ_ E.obj).hom ≫ e1.hom ≫ eqToHom (symmetricPower_obj_obj 1 E).symm,
      epi_comp' (ρ_ E.obj).isIso_hom.epi_of_iso (epi_comp' e1.isIso_hom.epi_of_iso
        (eqToIso (symmetricPower_obj_obj 1 E).symm).isIso_hom.epi_of_iso)⟩
  | k + 2, _ => by
    obtain ⟨φ, hφ⟩ := exists_epi_tensorPow_to_symmetricPower E (k + 1) (Nat.succ_pos _)
    let S₁ := ((symmetricPower X (k + 1)).obj E).obj
    let e1 : E.obj ≅ (SheafOfModules.symmetricPower X.sheaf 1).obj E.obj :=
      ((SheafOfModules.symmetricPowerOneIso X.sheaf).app E.obj).symm
    let mul : (SheafOfModules.symmetricPower X.sheaf (k + 1)).obj E.obj ⊗
        (SheafOfModules.symmetricPower X.sheaf 1).obj E.obj ⟶
        (SheafOfModules.symmetricPower X.sheaf (k + 2)).obj E.obj :=
      SheafOfModules.symmetricPowerMul (R := X.sheaf) E.obj (k + 1) 1
    let ψ : (TauCeti.tensorPow E (k + 2)).obj ⟶ ((symmetricPower X (k + 2)).obj E).obj :=
      (E.obj ◁ φ) ≫ (β_ E.obj S₁).hom ≫ (S₁ ◁ e1.hom) ≫
        eqToHom (congrArg (· ⊗ _) (symmetricPower_obj_obj (k + 1) E)) ≫
        mul ≫ eqToHom (symmetricPower_obj_obj (k + 2) E).symm
    have hEpi1 : Epi (E.obj ◁ φ) := Functor.map_epi (tensorLeft E.obj) φ
    have : Epi e1.hom := e1.isIso_hom.epi_of_iso
    have hEpi2 : Epi (S₁ ◁ e1.hom) := Functor.map_epi (tensorLeft S₁) e1.hom
    have hEpiMul : Epi mul := SheafOfModules.epi_symmetricPowerMul (R := X.sheaf) E.obj (k + 1) 1
    exact ⟨ψ, epi_comp' hEpi1 (epi_comp' (β_ E.obj S₁).isIso_hom.epi_of_iso
      (epi_comp' hEpi2 (epi_comp'
        (eqToIso (congrArg (· ⊗ _) (symmetricPower_obj_obj (k + 1) E))).isIso_hom.epi_of_iso
        (epi_comp' hEpiMul
          (eqToIso (symmetricPower_obj_obj (k + 2) E).symm).isIso_hom.epi_of_iso))))⟩

end TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf

end
