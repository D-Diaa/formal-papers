module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Mathlib.CategoryTheory.Monoidal.Tor
public import Mathlib.Data.PNat.Basic
public import Mathlib.RingTheory.Artinian.Module
public import Mathlib.RingTheory.Noetherian.Basic
public import TauCeti.Algebra.Category.ModuleCat.Tower.Basic

import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
import Mathlib.Algebra.Homology.HomologySequence
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Algebra.Homology.SingleHomology
import Mathlib.LinearAlgebra.TensorProduct.Pi
import Mathlib.RingTheory.Flat.CategoryTheory
import TauCeti.Algebra.Category.ModuleCat.Monoidal.Tor
import TauCeti.Algebra.Homology.ModuleCat.FiniteFreeResolution
import TauCeti.CategoryTheory.ObjectProperty.Homology

/-!
# Generalized Local Homology: Towers, `Tor` Finiteness, and Annihilators

For a commutative ring `R`, an ideal `a : Ideal R`, a degree `i : ℕ`, and `R`-modules `M` and `N`,
the `i`-th generalized local homology module `PaperLib.LocalHomology.generalizedLocalHomology i a M
N` is the inverse limit `lim_n Tor_i^R(M / a^n M, N)` of the `ModuleTower`
`PaperLib.LocalHomology.localHomologyTower i a M N` indexed by `ℕᵒᵖ`. Specializing `M = R` yields
the local homology module `PaperLib.LocalHomology.localHomology i a N`.

## Main declarations

- `PaperLib.LocalHomology.localHomologyTower`: the inverse system `n ↦ Tor_i^R(M / a^n M, N)` in
  `TauCeti.ModuleTower R`.
- `PaperLib.LocalHomology.generalizedLocalHomology`: the inverse limit
  `lim_n Tor_i^R(M / a^n M, N)`.
- `PaperLib.LocalHomology.localHomology`: the local homology module
  `generalizedLocalHomology i a (ModuleCat.of R R) N`.
- `PaperLib.LocalHomology.localHomologyPNatSubmodule`,
  `PaperLib.LocalHomology.localHomologyPNatEquiv`: `R`-linear equivalence between
  `generalizedLocalHomology i a M N` and the `ℕ+`-indexed inverse limit.
- `PaperLib.ModuleCat.exists_projectiveResolution_finite_free`: existence of degreewise finite
  free projective resolutions for finite modules over a Noetherian ring.
- `PaperLib.ModuleCat.finite_tor`: finiteness of `Tor_i^R(M, N)` for finite modules over a
  Noetherian ring.
- `PaperLib.ModuleCat.isArtinian_tor`: Artinianity of `Tor_i^R(M, N)` when `R` is Noetherian, `M`
  is finite, and `N` is Artinian.
- `PaperLib.ModuleCat.sup_annihilator_le_annihilator_tor`:
  `ann(M) ⊔ ann(N) ≤ ann(Tor_i^R(M, N))`.
- `PaperLib.Ideal.pow_le_annihilator_localHomologyTower`:
  `a^n ≤ ann((localHomologyTower i a M N).obj (op n))`.
- `PaperLib.LocalHomology.generalizedLocalHomology.annihilator_le`:
  `ann(M) ⊔ ann(N) ≤ ann(generalizedLocalHomology i a M N)`.
-/

public section

noncomputable section

open CategoryTheory Limits Opposite MonoidalCategory
open scoped Pointwise TensorProduct

namespace PaperLib

universe u

namespace LocalHomology

section Tower

variable {R : Type u} [CommRing R]

private lemma factor_self_eq_id {M : Type u} [AddCommGroup M] [Module R M] (P : Submodule R M) :
    Submodule.factor (le_refl P) = LinearMap.id := by
  ext x
  rfl

private lemma factor_comp_eq {M : Type u} [AddCommGroup M] [Module R M] {P Q S : Submodule R M}
    (h₁ : P ≤ Q) (h₂ : Q ≤ S) :
    Submodule.factor (h₁.trans h₂) = Submodule.factor h₂ ∘ₗ Submodule.factor h₁ := by
  ext x
  rfl

/-- The inverse system `n ↦ Tor_i^R(M / a^n M, N)` of `R`-modules indexed by `ℕᵒᵖ`, with transition
maps induced by the canonical quotient projections `M / a^m M → M / a^n M` for `n ≤ m`. -/
@[expose]
def localHomologyTower (i : ℕ) (a : Ideal R) (M N : _root_.ModuleCat.{u} R) :
    TauCeti.ModuleTower.{u} R where
  obj n := ((Tor (_root_.ModuleCat.{u} R) i).obj
    (_root_.ModuleCat.of R (M ⧸ (a ^ n.unop • (⊤ : Submodule R M))))).obj N
  map f := ((Tor (_root_.ModuleCat.{u} R) i).map (_root_.ModuleCat.ofHom
    (Submodule.factor (Submodule.smul_mono_left (_root_.Ideal.pow_le_pow_right
      (leOfHom f.unop)))))).app N
  map_id n := by
    rw [factor_self_eq_id, _root_.ModuleCat.ofHom_id, CategoryTheory.Functor.map_id,
      NatTrans.id_app]
  map_comp f g := by
    rw [factor_comp_eq
      (Submodule.smul_mono_left (_root_.Ideal.pow_le_pow_right (leOfHom f.unop)))
      (Submodule.smul_mono_left (_root_.Ideal.pow_le_pow_right (leOfHom g.unop))),
      _root_.ModuleCat.ofHom_comp, Functor.map_comp, NatTrans.comp_app]

/-- Equational unfolding of `localHomologyTower`. -/
theorem localHomologyTower_def (i : ℕ) (a : Ideal R) (M N : _root_.ModuleCat.{u} R) :
    localHomologyTower i a M N =
      { obj := fun n ↦ ((Tor (_root_.ModuleCat.{u} R) i).obj
          (_root_.ModuleCat.of R (M ⧸ (a ^ n.unop • (⊤ : Submodule R M))))).obj N
        map := fun f ↦ ((Tor (_root_.ModuleCat.{u} R) i).map (_root_.ModuleCat.ofHom
          (Submodule.factor
            (Submodule.smul_mono_left (_root_.Ideal.pow_le_pow_right
              (leOfHom f.unop)))))).app N
        map_id := fun n ↦ by
          rw [factor_self_eq_id, _root_.ModuleCat.ofHom_id, CategoryTheory.Functor.map_id,
            NatTrans.id_app]
        map_comp := fun f g ↦ by
          rw [factor_comp_eq
            (Submodule.smul_mono_left (_root_.Ideal.pow_le_pow_right (leOfHom f.unop)))
            (Submodule.smul_mono_left (_root_.Ideal.pow_le_pow_right (leOfHom g.unop))),
            _root_.ModuleCat.ofHom_comp, Functor.map_comp, NatTrans.comp_app] } := rfl

/-- Object evaluation of `localHomologyTower i a M N` at `op n`. -/
theorem localHomologyTower_obj (i : ℕ) (a : Ideal R) (M N : _root_.ModuleCat.{u} R) (n : ℕ) :
    (localHomologyTower i a M N).obj (op n) = ((Tor (_root_.ModuleCat.{u} R) i).obj
      (_root_.ModuleCat.of R (M ⧸ (a ^ n • (⊤ : Submodule R M))))).obj N := rfl

/-- Morphism evaluation of `localHomologyTower i a M N` at `(homOfLE hnm).op`. -/
@[simp]
theorem localHomologyTower_map (i : ℕ) (a : Ideal R) (M N : _root_.ModuleCat.{u} R) {n m : ℕ}
    (hnm : n ≤ m) :
    (localHomologyTower i a M N).map (homOfLE hnm).op = ((Tor (_root_.ModuleCat.{u} R) i).map
      (_root_.ModuleCat.ofHom (Submodule.factor
        (Submodule.smul_mono_left (_root_.Ideal.pow_le_pow_right hnm))))).app N := rfl

/-- The `i`-th generalized local homology module `H^a_i(M, N) = lim_n Tor_i^R(M / a^n M, N)`. -/
@[expose]
def generalizedLocalHomology (i : ℕ) (a : Ideal R) (M N : _root_.ModuleCat.{u} R) :
    _root_.ModuleCat.{u} R :=
  _root_.ModuleCat.of R (localHomologyTower i a M N).lim

/-- Equational unfolding of `generalizedLocalHomology`. -/
theorem generalizedLocalHomology_def (i : ℕ) (a : Ideal R) (M N : _root_.ModuleCat.{u} R) :
    generalizedLocalHomology i a M N =
      _root_.ModuleCat.of R (localHomologyTower i a M N).lim := rfl

/-- The `i`-th local homology module `H^a_i(N) = H^a_i(R, N) = lim_n Tor_i^R(R / a^n, N)`. -/
abbrev localHomology (i : ℕ) (a : Ideal R) (N : _root_.ModuleCat.{u} R) :
    _root_.ModuleCat.{u} R :=
  generalizedLocalHomology i a (_root_.ModuleCat.of R R) N

/-- Equational unfolding of `localHomology`. -/
theorem localHomology_def (i : ℕ) (a : Ideal R) (N : _root_.ModuleCat.{u} R) :
    localHomology i a N = generalizedLocalHomology i a (_root_.ModuleCat.of R R) N := rfl

namespace generalizedLocalHomology

/-- Canonical `R`-linear equivalence between `generalizedLocalHomology i a M N` and
`(localHomologyTower i a M N).lim`. -/
@[expose]
def toLimEquiv (i : ℕ) (a : Ideal R) (M N : _root_.ModuleCat.{u} R) :
    generalizedLocalHomology i a M N ≃ₗ[R] (localHomologyTower i a M N).lim where
  toFun x := x
  invFun x := x
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp]
theorem toLimEquiv_apply (i : ℕ) (a : Ideal R) (M N : _root_.ModuleCat.{u} R)
    (x : generalizedLocalHomology i a M N) :
    (toLimEquiv i a M N x).1 = (x : (localHomologyTower i a M N).lim).1 := rfl

@[simp]
theorem toLimEquiv_symm_apply (i : ℕ) (a : Ideal R) (M N : _root_.ModuleCat.{u} R)
    (x : (localHomologyTower i a M N).lim) :
    ((toLimEquiv i a M N).symm x : (localHomologyTower i a M N).lim).1 = x.1 := rfl

/-- The `n`-th canonical projection
`generalizedLocalHomology i a M N →ₗ[R] Tor_i^R(M / a^n M, N)`. -/
def π (i : ℕ) (a : Ideal R) (M N : _root_.ModuleCat.{u} R) (n : ℕ) :
    generalizedLocalHomology i a M N →ₗ[R] (localHomologyTower i a M N).obj (op n) :=
  (localHomologyTower i a M N).limπ n ∘ₗ (toLimEquiv i a M N).toLinearMap

@[simp]
theorem π_apply (i : ℕ) (a : Ideal R) (M N : _root_.ModuleCat.{u} R) (n : ℕ)
    (x : generalizedLocalHomology i a M N) :
    π i a M N n x = (toLimEquiv i a M N x : (localHomologyTower i a M N).Product) n :=
  (localHomologyTower i a M N).limπ_apply n (toLimEquiv i a M N x)

/-- Extensionality for `generalizedLocalHomology`: two elements agree iff all projections agree. -/
@[ext]
theorem ext {i : ℕ} {a : Ideal R} {M N : _root_.ModuleCat.{u} R}
    {x y : generalizedLocalHomology i a M N}
    (h : ∀ n, π i a M N n x = π i a M N n y) : x = y :=
  (toLimEquiv i a M N).injective ((localHomologyTower i a M N).lim_ext h)

end generalizedLocalHomology

end Tower

section PNatEquiv

variable {R : Type u} [CommRing R]

private lemma isZero_tor_of_subsingleton_left (i : ℕ) (X N : _root_.ModuleCat.{u} R)
    [Subsingleton X] : IsZero (((Tor (_root_.ModuleCat.{u} R) i).obj X).obj N) := by
  let P := projectiveResolution N
  change IsZero ((((tensoringLeft (_root_.ModuleCat.{u} R)).obj X).leftDerived i).obj N)
  refine IsZero.of_iso ?_ (P.isoLeftDerivedObj ((tensoringLeft (_root_.ModuleCat.{u} R)).obj X) i)
  rw [HomologicalComplex.homologyFunctor_obj, ← HomologicalComplex.exactAt_iff_isZero_homology,
    HomologicalComplex.exactAt_iff]
  refine ShortComplex.exact_of_isZero_X₂ _ ((_root_.ModuleCat.isZero_iff_subsingleton).2 ?_)
  change Subsingleton (X ⊗[R] P.complex.X i)
  refine ⟨fun a b ↦ ?_⟩
  have hzero (z : X ⊗[R] P.complex.X i) : z = 0 := by
    induction z using TensorProduct.inductionOn with
    | tmul x y => rw [Subsingleton.elim x 0, TensorProduct.zero_tmul]
    | add u v hu hv => rw [hu, hv, add_zero]
  rw [hzero a, hzero b]

private lemma subsingleton_localHomologyTower_zero (i : ℕ) (a : Ideal R)
    (M N : _root_.ModuleCat.{u} R) :
    Subsingleton ((localHomologyTower i a M N).obj (op 0)) := by
  have hsub : Subsingleton (_root_.ModuleCat.of R (M ⧸ (a ^ 0 • (⊤ : Submodule R M)))) := by
    change Subsingleton (M ⧸ (a ^ 0 • (⊤ : Submodule R M)))
    rw [pow_zero, _root_.Ideal.one_eq_top, Submodule.top_smul]
    infer_instance
  exact (_root_.ModuleCat.isZero_iff_subsingleton).1 (isZero_tor_of_subsingleton_left i _ N)

/-- The `ℕ+`-indexed inverse limit submodule of `Tor_i^R(M / a^n M, N)` (`n ≥ 1`). -/
def localHomologyPNatSubmodule (i : ℕ) (a : Ideal R) (M N : _root_.ModuleCat.{u} R) :
    Submodule R (∀ n : ℕ+, ((Tor (_root_.ModuleCat.{u} R) i).obj
      (_root_.ModuleCat.of R (M ⧸ (a ^ (n : ℕ) • (⊤ : Submodule R M))))).obj N) where
  carrier := {x | ∀ (m n : ℕ+) (h : m ≤ n),
    ((Tor (_root_.ModuleCat.{u} R) i).map (_root_.ModuleCat.ofHom (Submodule.factor
      (Submodule.smul_mono_left (_root_.Ideal.pow_le_pow_right ((PNat.coe_le_coe m n).2 h)))))).app
      N (x n) = x m}
  zero_mem' m n h := map_zero _
  add_mem' {a₁ a₂} ha₁ ha₂ m n h := by
    change (((Tor (_root_.ModuleCat.{u} R) i).map _).app N) (a₁ n + a₂ n) = a₁ m + a₂ m
    rw [map_add]
    exact congrArg₂ (· + ·) (ha₁ m n h) (ha₂ m n h)
  smul_mem' r x hx m n h := by
    change (((Tor (_root_.ModuleCat.{u} R) i).map _).app N) (r • x n) = r • x m
    rw [map_smul]
    exact congrArg (r • ·) (hx m n h)

/-- Membership characterization for `localHomologyPNatSubmodule`. -/
theorem mem_localHomologyPNatSubmodule_iff (i : ℕ) (a : Ideal R)
    (M N : _root_.ModuleCat.{u} R)
    (x : ∀ n : ℕ+, ((Tor (_root_.ModuleCat.{u} R) i).obj
      (_root_.ModuleCat.of R (M ⧸ (a ^ (n : ℕ) • (⊤ : Submodule R M))))).obj N) :
    x ∈ localHomologyPNatSubmodule i a M N ↔
      ∀ (m n : ℕ+) (h : m ≤ n),
        ((Tor (_root_.ModuleCat.{u} R) i).map (_root_.ModuleCat.ofHom (Submodule.factor
          (Submodule.smul_mono_left (_root_.Ideal.pow_le_pow_right
            ((PNat.coe_le_coe m n).2 h)))))).app N (x n) = x m :=
  Iff.rfl

private def limToPNatEquiv (i : ℕ) (a : Ideal R) (M N : _root_.ModuleCat.{u} R) :
    (localHomologyTower i a M N).lim ≃ₗ[R] localHomologyPNatSubmodule i a M N where
  toFun x :=
    ⟨fun n ↦ (x : (localHomologyTower i a M N).Product) (n : ℕ), fun m n h ↦ by
      have ht := (localHomologyTower i a M N).transitionOfLE_coe_lim x ((PNat.coe_le_coe m n).2 h)
      rw [(localHomologyTower i a M N).transitionOfLE_def] at ht
      exact ht⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun y :=
    ⟨fun n ↦ match n with
      | 0 => 0
      | k + 1 => y.1 ⟨k + 1, Nat.succ_pos k⟩,
    (localHomologyTower i a M N).mem_lim.2 fun n ↦ by
      have _ := subsingleton_localHomologyTower_zero i a M N
      cases n with
      | zero => exact Subsingleton.elim _ _
      | succ k =>
        rw [(localHomologyTower i a M N).transition_def]
        exact y.2 ⟨k + 1, Nat.succ_pos k⟩ ⟨k + 2, Nat.succ_pos (k + 1)⟩ (Nat.le_succ _)⟩
  left_inv x := by
    have _ := subsingleton_localHomologyTower_zero i a M N
    ext n
    cases n with
    | zero => exact Subsingleton.elim _ _
    | succ k =>
      rw [(localHomologyTower i a M N).limπ_apply, (localHomologyTower i a M N).limπ_apply]
      rfl
  right_inv y := by
    ext n
    rcases n with ⟨_ | k, hk⟩
    · exact absurd rfl (Nat.ne_of_gt hk)
    · rfl

/-- Explicit `R`-linear equivalence between `generalizedLocalHomology i a M N` and the
`ℕ+`-indexed inverse limit, using that the `n = 0` term `Tor_i^R(M / M, N)` vanishes. -/
def localHomologyPNatEquiv (i : ℕ) (a : Ideal R) (M N : _root_.ModuleCat.{u} R) :
    generalizedLocalHomology i a M N ≃ₗ[R] localHomologyPNatSubmodule i a M N :=
  (generalizedLocalHomology.toLimEquiv i a M N).trans (limToPNatEquiv i a M N)

@[simp]
theorem localHomologyPNatEquiv_apply (i : ℕ) (a : Ideal R) (M N : _root_.ModuleCat.{u} R)
    (x : generalizedLocalHomology i a M N) (n : ℕ+) :
    (localHomologyPNatEquiv i a M N x).1 n =
      generalizedLocalHomology.π i a M N (n : ℕ) x := by
  rw [generalizedLocalHomology.π_apply]
  rfl

/-- Evaluating the `k + 1`-st projection of `(localHomologyPNatEquiv i a M N).symm y`. -/
theorem localHomologyPNatEquiv_symm_apply_succ (i : ℕ) (a : Ideal R) (M N : _root_.ModuleCat.{u} R)
    (y : localHomologyPNatSubmodule i a M N) (k : ℕ) :
    generalizedLocalHomology.π i a M N (k + 1) ((localHomologyPNatEquiv i a M N).symm y) =
      y.1 ⟨k + 1, Nat.succ_pos k⟩ := by
  rw [generalizedLocalHomology.π_apply]
  rfl

end PNatEquiv

end LocalHomology

section TorFiniteness

namespace ModuleCat

variable {R : Type u} [CommRing R]

/-- Over a Noetherian ring, every finite module admits a projective resolution whose terms are
finitely generated free `R`-modules. -/
theorem exists_projectiveResolution_finite_free [IsNoetherianRing R] (N : _root_.ModuleCat.{u} R)
    [Module.Finite R N] :
    ∃ P : ProjectiveResolution N, ∀ k, Module.Free R (P.complex.X k) ∧
      Module.Finite R (P.complex.X k) := by
  let K := (ChainComplex.single₀ (_root_.ModuleCat.{u} R)).obj N
  have hK : ∀ k, Module.Finite R (K.homology k) := by
    intro k
    cases k with
    | zero =>
      exact Module.Finite.equiv
        (HomologicalComplex.singleObjHomologySelfIso (ComplexShape.down ℕ) 0 N).toLinearEquiv.symm
    | succ k =>
      have hzero : IsZero (K.homology (k + 1)) :=
        (HomologicalComplex.exactAt_iff_isZero_homology K (k + 1)).1
          (ChainComplex.exactAt_succ_single_obj N k)
      have _ := (_root_.ModuleCat.isZero_iff_subsingleton).1 hzero
      infer_instance
  obtain ⟨L, φ, hφ, hL⟩ := ChainComplex.exists_quasiIso_finite_free K hK
  refine ⟨{ complex := L
            projective := fun k ↦ have := (hL k).1; inferInstance
            π := φ
            quasiIso := hφ }, hL⟩

private def finiteObjectProperty : ObjectProperty (_root_.ModuleCat.{u} R) :=
  fun X ↦ Module.Finite R X

private instance finiteObjectProperty_isClosedUnderSubobjects [IsNoetherianRing R] :
    (finiteObjectProperty (R := R)).IsClosedUnderSubobjects where
  prop_of_mono {X Y} f _ hY := by
    have _ : Module.Finite R Y := hY
    have _ : IsNoetherian R X :=
      isNoetherian_of_injective f.hom ((_root_.ModuleCat.mono_iff_injective f).1 inferInstance)
    exact Module.IsNoetherian.finite R X

private instance finiteObjectProperty_isClosedUnderQuotients :
    (finiteObjectProperty (R := R)).IsClosedUnderQuotients where
  prop_of_epi {X Y} f _ hX := by
    have _ : Module.Finite R X := hX
    exact Module.Finite.of_surjective f.hom
      ((_root_.ModuleCat.epi_iff_surjective f).1 inferInstance)

/-- Over a Noetherian ring, `Tor_i^R(M, N)` is finitely generated whenever `M` and `N` are. -/
theorem finite_tor [IsNoetherianRing R] (i : ℕ) (M N : _root_.ModuleCat.{u} R)
    [Module.Finite R M] [Module.Finite R N] :
    Module.Finite R (((Tor (_root_.ModuleCat.{u} R) i).obj M).obj N) := by
  obtain ⟨P, hP⟩ := exists_projectiveResolution_finite_free N
  let F := (tensoringLeft (_root_.ModuleCat.{u} R)).obj M
  have _ : Module.Finite R (P.complex.X i) := (hP i).2
  have hterm :
      finiteObjectProperty (R := R) (((F.mapHomologicalComplex _).obj P.complex).X i) := by
    change Module.Finite R (M ⊗[R] P.complex.X i)
    infer_instance
  change Module.Finite R ((F.leftDerived i).obj N)
  exact (finiteObjectProperty (R := R)).prop_of_iso (P.isoLeftDerivedObj F i).symm
    ((finiteObjectProperty (R := R)).prop_homology
      ((F.mapHomologicalComplex _).obj P.complex) i hterm)

private lemma isArtinian_tensor_left_of_finite (M N : _root_.ModuleCat.{u} R)
    [Module.Finite R M] [IsArtinian R N] :
    IsArtinian R (M ⊗[R] N) := by
  obtain ⟨m, p, hp⟩ := Module.Finite.exists_fin' R M
  have hsurj : Function.Surjective (p.rTensor N) := LinearMap.rTensor_surjective N hp
  have _ : IsArtinian R (Fin m → N) := isArtinian_pi
  have e1 : ((Fin m → R) ⊗[R] N) ≃ₗ[R] (Fin m → R ⊗[R] N) :=
    TensorProduct.piLeft R N (fun _ : Fin m ↦ R)
  have e2 : (Fin m → R ⊗[R] N) ≃ₗ[R] (Fin m → N) :=
    LinearEquiv.piCongrRight fun _ ↦ TensorProduct.lid R N
  have _ : IsArtinian R ((Fin m → R) ⊗[R] N) :=
    isArtinian_of_linearEquiv (e1.trans e2).symm
  exact isArtinian_of_surjective _ (p.rTensor N) hsurj

private lemma shortExact_tensorResolutionShortComplex {N : _root_.ModuleCat.{u} R}
    (P : ProjectiveResolution N) {S : ShortComplex (_root_.ModuleCat.{u} R)} (hS : S.ShortExact) :
    (ShortComplex.mk
      ((NatTrans.mapHomologicalComplex ((tensoringLeft (_root_.ModuleCat.{u} R)).map S.f) _).app
        P.complex)
      ((NatTrans.mapHomologicalComplex ((tensoringLeft (_root_.ModuleCat.{u} R)).map S.g) _).app
        P.complex)
      (by refine HomologicalComplex.hom_ext _ _ fun n ↦ ?_
          simp [← MonoidalCategory.comp_whiskerRight])).ShortExact := by
  refine HomologicalComplex.shortExact_of_degreewise_shortExact _ fun n ↦ ?_
  have _ : Module.Flat R (P.complex.X n) := Module.Flat.of_projective
  refine .mk' (Module.Flat.rTensor_shortComplex_exact _ S hS.exact) ?_ ?_
  · rw [_root_.ModuleCat.mono_iff_injective]
    exact Module.Flat.rTensor_preserves_injective_linearMap _
      ((_root_.ModuleCat.mono_iff_injective _).1 hS.mono_f)
  · rw [_root_.ModuleCat.epi_iff_surjective]
    exact LinearMap.rTensor_surjective _ ((_root_.ModuleCat.epi_iff_surjective _).1 hS.epi_g)

/-- Over a Noetherian ring, `Tor_i^R(M, N)` is Artinian whenever `M` is finitely generated and
`N` is Artinian. -/
theorem isArtinian_tor [IsNoetherianRing R] (i : ℕ) (M N : _root_.ModuleCat.{u} R)
    [Module.Finite R M] [IsArtinian R N] :
    IsArtinian R (((Tor (_root_.ModuleCat.{u} R) i).obj M).obj N) := by
  induction i generalizing M with
  | zero =>
    have h0 : (((tensoringLeft (_root_.ModuleCat.{u} R)).obj M).leftDerived 0).obj N ≅ M ⊗ N :=
      (Functor.leftDerivedZeroIsoSelf ((tensoringLeft (_root_.ModuleCat.{u} R)).obj M)).app N
    have _ := isArtinian_tensor_left_of_finite M N
    change IsArtinian R ((((tensoringLeft (_root_.ModuleCat.{u} R)).obj M).leftDerived 0).obj N)
    exact isArtinian_of_linearEquiv h0.symm.toLinearEquiv
  | succ i ih =>
    obtain ⟨m, p, hp⟩ := Module.Finite.exists_fin' R M
    let K := LinearMap.ker p
    have _ : IsNoetherian R (Fin m → R) := inferInstance
    have _ : IsNoetherian R K := inferInstance
    have _ : Module.Finite R K := Module.IsNoetherian.finite R K
    let S : ShortComplex (_root_.ModuleCat.{u} R) :=
      ShortComplex.mk (_root_.ModuleCat.ofHom K.subtype) (_root_.ModuleCat.ofHom p) (by
        ext x
        exact LinearMap.mem_ker.1 x.2)
    have hS : S.ShortExact :=
      ShortComplex.ShortExact.mk'
        ((ShortComplex.moduleCat_exact_iff _).2 fun x hx ↦ ⟨⟨x, hx⟩, rfl⟩)
        ((_root_.ModuleCat.mono_iff_injective _).2 Subtype.val_injective)
        ((_root_.ModuleCat.epi_iff_surjective _).2 hp)
    let P := projectiveResolution N
    let T := ShortComplex.mk
      ((NatTrans.mapHomologicalComplex ((tensoringLeft (_root_.ModuleCat.{u} R)).map S.f) _).app
        P.complex)
      ((NatTrans.mapHomologicalComplex ((tensoringLeft (_root_.ModuleCat.{u} R)).map S.g) _).app
        P.complex)
      (by refine HomologicalComplex.hom_ext _ _ fun n ↦ ?_
          simp [← MonoidalCategory.comp_whiskerRight])
    have hT := shortExact_tensorResolutionShortComplex P hS
    have hiso2 : (((tensoringLeft (_root_.ModuleCat.{u} R)).obj
        (_root_.ModuleCat.of R (Fin m → R))).leftDerived (i + 1)).obj N ≅ T.X₂.homology (i + 1) :=
      P.isoLeftDerivedObj ((tensoringLeft (_root_.ModuleCat.{u} R)).obj
        (_root_.ModuleCat.of R (Fin m → R))) (i + 1)
    have hX2 : IsZero (T.X₂.homology (i + 1)) := by
      have hflat : IsZero (((Tor (_root_.ModuleCat.{u} R) (i + 1)).obj
          (_root_.ModuleCat.of R (Fin m → R))).obj N) :=
        _root_.ModuleCat.isZero_Tor_succ_of_flat (_root_.ModuleCat.of R (Fin m → R)) N i
      exact IsZero.of_iso hflat hiso2.symm
    have hmono : Mono (hT.δ (i + 1) i rfl) :=
      (hT.homology_exact₃ (i + 1) i rfl).mono_g (hX2.eq_of_src _ _)
    have hinj : Function.Injective (hT.δ (i + 1) i rfl).hom :=
      (_root_.ModuleCat.mono_iff_injective _).1 hmono
    have hiso1 : (((tensoringLeft (_root_.ModuleCat.{u} R)).obj
        (_root_.ModuleCat.of R K)).leftDerived i).obj N ≅ T.X₁.homology i :=
      P.isoLeftDerivedObj ((tensoringLeft (_root_.ModuleCat.{u} R)).obj (_root_.ModuleCat.of R K)) i
    have hX1 : IsArtinian R (T.X₁.homology i) := by
      have _ : IsArtinian R ((((tensoringLeft (_root_.ModuleCat.{u} R)).obj
          (_root_.ModuleCat.of R K)).leftDerived i).obj N) := ih (_root_.ModuleCat.of R K)
      exact isArtinian_of_linearEquiv hiso1.toLinearEquiv
    have hX3 : IsArtinian R (T.X₃.homology (i + 1)) := isArtinian_of_injective _ hinj
    have hiso3 : (((tensoringLeft (_root_.ModuleCat.{u} R)).obj M).leftDerived (i + 1)).obj N ≅
        T.X₃.homology (i + 1) :=
      P.isoLeftDerivedObj ((tensoringLeft (_root_.ModuleCat.{u} R)).obj M) (i + 1)
    exact isArtinian_of_linearEquiv hiso3.symm.toLinearEquiv

end ModuleCat

end TorFiniteness

section Annihilators

variable {R : Type u} [CommRing R]

private lemma homologyMap_smul_id {C : Type*} [Category* C] [Abelian C] [Linear R C]
    {ι : Type*} {c : ComplexShape ι} (K : HomologicalComplex C c) (i : ι)
    [K.HasHomology i] (r : R) :
    HomologicalComplex.homologyMap (r • 𝟙 K) i = r • 𝟙 (K.homology i) := by
  have hcyc : HomologicalComplex.cyclesMap (r • 𝟙 K) i = r • 𝟙 (K.cycles i) := by
    rw [← cancel_mono (K.iCycles i), HomologicalComplex.cyclesMap_i,
      HomologicalComplex.smul_f_apply, HomologicalComplex.id_f, Linear.comp_smul, Category.comp_id,
      Linear.smul_comp, Category.id_comp]
  rw [← cancel_epi (K.homologyπ i), HomologicalComplex.homologyπ_naturality, Linear.comp_smul,
    Category.comp_id, hcyc, Linear.smul_comp, Category.id_comp]

private lemma isoLeftDerivedObj_smul {N : _root_.ModuleCat.{u} R} (P : ProjectiveResolution N)
    (F : _root_.ModuleCat.{u} R ⥤ _root_.ModuleCat.{u} R) [F.Additive] [F.Linear R] (i : ℕ)
    (r : R) :
    (P.isoLeftDerivedObj F i).hom ≫
        (HomologicalComplex.homologyFunctor (_root_.ModuleCat.{u} R)
          (ComplexShape.down ℕ) i).map ((F.mapHomologicalComplex _).map (r • 𝟙 P.complex)) ≫
        (P.isoLeftDerivedObj F i).inv =
      r • 𝟙 ((F.leftDerived i).obj N) := by
  have hmap : (F.mapHomologicalComplex (ComplexShape.down ℕ)).map (r • 𝟙 P.complex) =
      r • 𝟙 ((F.mapHomologicalComplex (ComplexShape.down ℕ)).obj P.complex) := by
    refine HomologicalComplex.hom_ext _ _ fun n ↦ ?_
    simp
  have h1 : (HomologicalComplex.homologyFunctor (_root_.ModuleCat.{u} R)
      (ComplexShape.down ℕ) i).map
      ((F.mapHomologicalComplex _).map (r • 𝟙 P.complex)) =
      r • 𝟙 ((HomologicalComplex.homologyFunctor (_root_.ModuleCat.{u} R)
        (ComplexShape.down ℕ) i).obj ((F.mapHomologicalComplex _).obj P.complex)) := by
    rw [hmap, HomologicalComplex.homologyFunctor_map]
    exact homologyMap_smul_id _ i r
  rw [h1]
  ext x
  simp only [_root_.ModuleCat.hom_comp, LinearMap.comp_apply, _root_.ModuleCat.hom_smul,
    LinearMap.smul_apply, _root_.ModuleCat.hom_id, LinearMap.id_apply, map_smul]
  exact congrArg (r • ·) (ConcreteCategory.congr_hom (P.isoLeftDerivedObj F i).hom_inv_id x)

private lemma mapHomologicalComplex_whiskerRight_smul (M : _root_.ModuleCat.{u} R)
    (K : ChainComplex (_root_.ModuleCat.{u} R) ℕ) (r : R) :
    (NatTrans.mapHomologicalComplex
      ((tensoringLeft (_root_.ModuleCat.{u} R)).map (r • 𝟙 M)) _).app K =
      (((tensoringLeft (_root_.ModuleCat.{u} R)).obj M).mapHomologicalComplex _).map
        (r • 𝟙 K) := by
  refine HomologicalComplex.hom_ext _ _ fun n ↦ ?_
  simp

namespace ModuleCat

/-- Scalar multiplication by `r • 𝟙 M` in the first variable of `Tor_i^R(M, N)` induces
`r • 𝟙 Tor_i^R(M, N)`. -/
theorem tor_map_smul_left (i : ℕ) (M N : _root_.ModuleCat.{u} R) (r : R) :
    ((Tor (_root_.ModuleCat.{u} R) i).map (r • 𝟙 M)).app N =
      r • 𝟙 (((Tor (_root_.ModuleCat.{u} R) i).obj M).obj N) := by
  let P := projectiveResolution N
  change (NatTrans.leftDerived ((tensoringLeft (_root_.ModuleCat.{u} R)).map (r • 𝟙 M)) i).app N =
    r • 𝟙 ((((tensoringLeft (_root_.ModuleCat.{u} R)).obj M).leftDerived i).obj N)
  rw [ProjectiveResolution.leftDerived_app_eq
    ((tensoringLeft (_root_.ModuleCat.{u} R)).map (r • 𝟙 M)) P i,
    mapHomologicalComplex_whiskerRight_smul M P.complex r]
  exact isoLeftDerivedObj_smul P ((tensoringLeft (_root_.ModuleCat.{u} R)).obj M) i r

/-- Scalar multiplication by `r • 𝟙 N` in the second variable of `Tor_i^R(M, N)` induces
`r • 𝟙 Tor_i^R(M, N)`. -/
theorem tor_map_smul_right (i : ℕ) (M N : _root_.ModuleCat.{u} R) (r : R) :
    ((Tor (_root_.ModuleCat.{u} R) i).obj M).map (r • 𝟙 N) =
      r • 𝟙 (((Tor (_root_.ModuleCat.{u} R) i).obj M).obj N) := by
  let P := projectiveResolution N
  let F := (tensoringLeft (_root_.ModuleCat.{u} R)).obj M
  have hsingle : (ChainComplex.single₀ (_root_.ModuleCat.{u} R)).map (r • 𝟙 N) =
      r • 𝟙 ((ChainComplex.single₀ (_root_.ModuleCat.{u} R)).obj N) := by
    refine HomologicalComplex.hom_ext _ _ fun n ↦ ?_
    cases n with
    | zero =>
      simp
      rfl
    | succ k =>
      have hzero : IsZero (((ChainComplex.single₀ (_root_.ModuleCat.{u} R)).obj N).X (k + 1)) :=
        HomologicalComplex.isZero_single_obj_X (ComplexShape.down ℕ) 0 N (k + 1) (by simp)
      exact hzero.eq_of_src _ _
  have hw : (r • 𝟙 P.complex) ≫ P.π =
      P.π ≫ (ChainComplex.single₀ (_root_.ModuleCat.{u} R)).map (r • 𝟙 N) := by
    rw [hsingle, Linear.smul_comp, Category.id_comp, Linear.comp_smul, Category.comp_id]
  change (F.leftDerived i).map (r • 𝟙 N) = r • 𝟙 ((F.leftDerived i).obj N)
  rw [Functor.leftDerived_map_eq F i (r • 𝟙 N) (r • 𝟙 P.complex) hw]
  exact isoLeftDerivedObj_smul P F i r

/-- The annihilators of `M` and `N` both annihilate `Tor_i^R(M, N)`. -/
theorem sup_annihilator_le_annihilator_tor (i : ℕ) (M N : _root_.ModuleCat.{u} R) :
    Module.annihilator R M ⊔ Module.annihilator R N ≤
      Module.annihilator R (((Tor (_root_.ModuleCat.{u} R) i).obj M).obj N) := by
  refine sup_le ?_ ?_
  · intro r hr
    rw [Module.mem_annihilator] at hr ⊢
    intro z
    have hM : r • 𝟙 M = 0 := by
      ext m
      exact hr m
    have hmap : ((Tor (_root_.ModuleCat.{u} R) i).map (0 : M ⟶ M)).app N = 0 := by
      let P := projectiveResolution N
      change (NatTrans.leftDerived
        ((tensoringLeft (_root_.ModuleCat.{u} R)).map (0 : M ⟶ M)) i).app N = 0
      rw [ProjectiveResolution.leftDerived_app_eq
        ((tensoringLeft (_root_.ModuleCat.{u} R)).map (0 : M ⟶ M)) P i]
      have h0 : (NatTrans.mapHomologicalComplex
          ((tensoringLeft (_root_.ModuleCat.{u} R)).map (0 : M ⟶ M)) _).app P.complex = 0 := by
        refine HomologicalComplex.hom_ext _ _ fun n ↦ ?_
        simp
      rw [h0, Functor.map_zero, zero_comp, comp_zero]
    have h1 := tor_map_smul_left i M N r
    rw [hM, hmap] at h1
    have hz := LinearMap.congr_fun (congrArg _root_.ModuleCat.Hom.hom h1.symm) z
    simpa using hz
  · intro r hr
    rw [Module.mem_annihilator] at hr ⊢
    intro z
    have hN : r • 𝟙 N = 0 := by
      ext n
      exact hr n
    have h0 : ((Tor (_root_.ModuleCat.{u} R) i).obj M).map (0 : N ⟶ N) = 0 := by
      have h := tor_map_smul_right i M N 0
      rw [zero_smul, zero_smul] at h
      exact h
    have h1 := tor_map_smul_right i M N r
    rw [hN, h0] at h1
    have hz := LinearMap.congr_fun (congrArg _root_.ModuleCat.Hom.hom h1.symm) z
    simpa using hz

end ModuleCat

namespace Ideal

/-- The ideal power `a^n` annihilates the `n`-th term
`(LocalHomology.localHomologyTower i a M N).obj (op n)`. -/
theorem pow_le_annihilator_localHomologyTower (i : ℕ) (a : _root_.Ideal R)
    (M N : _root_.ModuleCat.{u} R) (n : ℕ) :
    a ^ n ≤ Module.annihilator R ((LocalHomology.localHomologyTower i a M N).obj (op n)) := by
  refine le_trans ?_ (le_trans le_sup_left
    (ModuleCat.sup_annihilator_le_annihilator_tor i
      (_root_.ModuleCat.of R (M ⧸ (a ^ n • (⊤ : Submodule R M)))) N))
  intro r hr
  rw [Module.mem_annihilator]
  intro x
  obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
  exact Submodule.smul_mem_smul hr Submodule.mem_top

end Ideal

namespace LocalHomology.generalizedLocalHomology

/-- Both `ann(M)` and `ann(N)` annihilate `generalizedLocalHomology i a M N`. -/
theorem annihilator_le (i : ℕ) (a : _root_.Ideal R)
    (M N : _root_.ModuleCat.{u} R) :
    Module.annihilator R M ⊔ Module.annihilator R N ≤
      Module.annihilator R (generalizedLocalHomology i a M N) := by
  intro r hr
  rw [Module.mem_annihilator]
  intro x
  ext n
  rw [π_apply, ← π_apply, map_smul, map_zero]
  have hn : r ∈ Module.annihilator R ((localHomologyTower i a M N).obj (op n)) := by
    refine ModuleCat.sup_annihilator_le_annihilator_tor i
      (_root_.ModuleCat.of R (M ⧸ (a ^ n • (⊤ : Submodule R M)))) N ?_
    rcases Submodule.mem_sup.1 hr with ⟨r₁, hr₁, r₂, hr₂, rfl⟩
    refine Submodule.add_mem _ (Submodule.mem_sup_left ?_) (Submodule.mem_sup_right hr₂)
    rw [Module.mem_annihilator] at hr₁ ⊢
    intro y
    obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero, hr₁ m]
    exact Submodule.zero_mem _
  exact Module.mem_annihilator.1 hn _

end LocalHomology.generalizedLocalHomology

end Annihilators

end PaperLib
