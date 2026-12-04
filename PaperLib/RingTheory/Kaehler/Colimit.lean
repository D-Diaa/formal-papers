module

public import Mathlib.Algebra.Colimit.DirectLimit
public import Mathlib.RingTheory.Unramified.Basic
public import TauCeti.RingTheory.Kaehler.MapSemilinear

import Mathlib.RingTheory.Kaehler.Polynomial
import TauCeti.Algebra.Colimit.DirectLimit

/-!
# Commutation of Kähler Differentials with Directed Colimits of Algebras

Let `R` be a commutative ring, let `(ι, ≤)` be a nonempty directed preordered type, and let
`((A i), (f i j))` be a directed system of commutative `R`-algebras with directed colimit
`DirectLimit A f` and canonical `R`-algebra homomorphisms
`DirectLimit.Algebra.of A f i : A i →ₐ[R] DirectLimit A f`. This module develops the commutation of
Kähler differentials with directed colimits of commutative algebras, stage-descent criteria for
equality and vanishing of differentials, permanence of formal unramifiedness, and contrasting
infinite-variable and Frobenius-perfection witnesses:

1. **Directed System of Differential Modules and Colimit Module Structure**:
   For `i ≤ j` in `ι`, `KaehlerDifferential.DirectLimit.transitionMap R A f i j hij` bundles the
   `f i j hij`-semilinear differential map `KaehlerDifferential.mapSemilinear (f i j hij)` as an
   `R`-linear homomorphism `Ω[A i⁄R] →ₗ[R] Ω[A j⁄R]` (`transitionMap_def`, `transitionMap_apply`,
   `transitionMap_D`, `transitionMap_self`, `transitionMap_comp`), assembling the differential
   modules `(Ω[A i⁄R])` into a directed system (`instDirectedSystemKaehler`). On the directed
   colimit `DirectLimit (fun i ↦ Ω[A i⁄R]) (transitionMap R A f)`, stagewise scalar multiplication
   descends via `DirectLimit.map₂` to a canonical `DirectLimit A f`-module structure compatible
   with `R` (`instSMulDirectLimit`, `instModuleDirectLimit`, `instIsScalarTowerDirectLimit`,
   `algebraOf_smul_moduleOf`), and the stage universal derivations `D R (A i)` glue to the colimit
   `R`-derivation `colimitDerivation` (`colimitDerivation_def`, `colimitDerivation_of`).
2. **Colimit Isomorphism, Stage Descent, and Formal Unramifiedness**:
   `KaehlerDifferential.DirectLimit.directLimitEquiv` establishes the canonical
   `DirectLimit A f`-linear isomorphism
   `Ω[(DirectLimit A f)⁄R] ≃ₗ[DirectLimit A f] DirectLimit (fun i ↦ Ω[A i⁄R]) (transitionMap R A f)`
   whose forward map is `(colimitDerivation R A f).liftKaehlerDifferential` and whose inverse lifts
   the stage maps `mapSemilinear (DirectLimit.Algebra.of A f i)` (`directLimitEquiv_def`,
   `directLimitEquiv_D_of`, `directLimitEquiv_mapSemilinear_of`, `directLimitEquiv_symm_of`,
   `bijective_liftKaehlerDifferential_colimitDerivation`). Every differential in
   `Ω[(DirectLimit A f)⁄R]` lifts to a finite stage (`exists_mapSemilinear_of`), equality and
   vanishing of differentials descend to eventual stage equality (`mapSemilinear_of_eq_iff`,
   `mapSemilinear_of_eq_zero_iff`, `D_of_eq_zero_iff`), and colimit vanishing / formal
   unramifiedness are characterized stagewise (`subsingleton_directLimit_iff`,
   `formallyUnramified_directLimit_iff`, `Algebra.FormallyUnramified.directLimit`).
3. **Infinite-Variable Polynomial Non-Vanishing vs. Frobenius Perfection Collapse**:
   - In the directed system `A_n = MvPolynomial (Fin n) ℤ` along variable inclusions
     `polyTransition m n hmn = MvPolynomial.rename (Fin.castLE hmn)` (`polyTransition_def`,
     `polyTransition_X`, `instDirectedSystemPolyTransition`), the differential of the stage-`1`
     coordinate `X 0` remains nonzero in the colimit (`D_of_X_zero_ne_zero_polyTransition`), so
     `Ω[(DirectLimit _ polyTransition)⁄ℤ]` is nontrivial (`nontrivial_kaehler_polyTransition`) and
     `DirectLimit _ polyTransition` is not formally unramified over `ℤ`
     (`not_formallyUnramified_polyTransition`).
   - In the Frobenius perfection system `B_n = (ZMod 2)[X]` with transition maps
     `frobeniusTransition m n hmn = Polynomial.expand (ZMod 2) (2 ^ (n - m))`
     (`frobeniusTransition_def`, `frobeniusTransition_X`, `frobeniusTransition_apply_eq_pow`,
     `frobeniusTransition_succ_apply`, `instDirectedSystemFrobeniusTransition`), every finite stage
     has nontrivial Kähler differentials (`nontrivial_kaehler_zmod2_polynomial`), yet every single
     step `n ≤ n + 1` annihilates `Ω[(ZMod 2)[X]⁄ZMod 2]` (`mapSemilinear_frobeniusTransition_succ`,
     `transitionMap_frobeniusTransition_succ`), producing a nontrivial colimit `(ZMod 2)`-algebra
     (`nontrivial_directLimit_frobeniusTransition`) whose Kähler differentials vanish identically
     (`subsingleton_kaehler_frobeniusTransition`, `formallyUnramified_frobeniusTransition`).

## Main declarations

- `KaehlerDifferential.DirectLimit.transitionMap`,
  `KaehlerDifferential.DirectLimit.instDirectedSystemKaehler`: `R`-linear transition maps
  `Ω[A i⁄R] →ₗ[R] Ω[A j⁄R]` and their `DirectedSystem` instance.
- `KaehlerDifferential.DirectLimit.instSMulDirectLimit`,
  `KaehlerDifferential.DirectLimit.instModuleDirectLimit`,
  `KaehlerDifferential.DirectLimit.instIsScalarTowerDirectLimit`,
  `KaehlerDifferential.DirectLimit.algebraOf_smul_moduleOf`: canonical `DirectLimit A f`-module
  structure and `R`-scalar tower on `DirectLimit (fun i ↦ Ω[A i⁄R]) (transitionMap R A f)`.
- `KaehlerDifferential.DirectLimit.colimitDerivation`,
  `KaehlerDifferential.DirectLimit.fromColimitLinearMap`,
  `KaehlerDifferential.DirectLimit.directLimitEquiv`: the colimit `R`-derivation, the inverse
  `DirectLimit A f`-linear colimit lift, and the canonical `DirectLimit A f`-linear isomorphism
  `Ω[(DirectLimit A f)⁄R] ≃ₗ[DirectLimit A f] DirectLimit (fun i ↦ Ω[A i⁄R]) (transitionMap R A f)`.
- `KaehlerDifferential.DirectLimit.exists_mapSemilinear_of`,
  `KaehlerDifferential.DirectLimit.mapSemilinear_of_eq_iff`,
  `KaehlerDifferential.DirectLimit.mapSemilinear_of_eq_zero_iff`,
  `KaehlerDifferential.DirectLimit.D_of_eq_zero_iff`: stage surjectivity and eventual stage-equality
  descent criteria for differentials over a directed colimit.
- `KaehlerDifferential.DirectLimit.subsingleton_directLimit_iff`,
  `KaehlerDifferential.DirectLimit.formallyUnramified_directLimit_iff`,
  `Algebra.FormallyUnramified.directLimit`: stagewise vanishing criterion and permanence of
  `Algebra.FormallyUnramified` under directed colimits.
- `KaehlerDifferential.DirectLimit.polyTransition`,
  `KaehlerDifferential.DirectLimit.D_of_X_zero_ne_zero_polyTransition`,
  `KaehlerDifferential.DirectLimit.nontrivial_kaehler_polyTransition`,
  `KaehlerDifferential.DirectLimit.not_formallyUnramified_polyTransition`: infinite-variable
  polynomial colimit over `ℤ` with non-vanishing differentials.
- `KaehlerDifferential.DirectLimit.frobeniusTransition`,
  `KaehlerDifferential.DirectLimit.nontrivial_kaehler_zmod2_polynomial`,
  `KaehlerDifferential.DirectLimit.mapSemilinear_frobeniusTransition_succ`,
  `KaehlerDifferential.DirectLimit.nontrivial_directLimit_frobeniusTransition`,
  `KaehlerDifferential.DirectLimit.subsingleton_kaehler_frobeniusTransition`,
  `KaehlerDifferential.DirectLimit.formallyUnramified_frobeniusTransition`: Frobenius perfection
  colimit of `(ZMod 2)[X]` collapsing nontrivial stage differentials at every step.
-/

@[expose] public section

namespace KaehlerDifferential.DirectLimit

/-! ### Directed System of Differential Modules -/

section Transition

variable (R : Type*) [CommRing R] {ι : Type*} [Preorder ι]
  (A : ι → Type*) [∀ i, CommRing (A i)] [∀ i, Algebra R (A i)]
  (f : ∀ i j, i ≤ j → A i →ₐ[R] A j)

/-- For a family of commutative `R`-algebras `A` indexed by a preorder `ι` with `R`-algebra
transition homomorphisms `f i j hij : A i →ₐ[R] A j` (`i ≤ j`), `transitionMap R A f i j hij` is
the `R`-linear differential transition map `Ω[A i⁄R] →ₗ[R] Ω[A j⁄R]` underlying the
`f i j hij`-semilinear map `KaehlerDifferential.mapSemilinear (f i j hij)`. -/
noncomputable def transitionMap (i j : ι) (hij : i ≤ j) : Ω[A i⁄R] →ₗ[R] Ω[A j⁄R] where
  toFun := mapSemilinear (f i j hij)
  map_add' := map_add _
  map_smul' r ω := by
    rw [RingHom.id_apply, ← IsScalarTower.algebraMap_smul (A i) r ω, mapSemilinear_smul,
      AlgHom.commutes, IsScalarTower.algebraMap_smul (A j) r]

/-- Definitional characterization of `transitionMap` as the `R`-linear map wrapping
`mapSemilinear (f i j hij)`. -/
theorem transitionMap_def (i j : ι) (hij : i ≤ j) :
    transitionMap R A f i j hij =
      { toFun := mapSemilinear (f i j hij)
        map_add' := map_add _
        map_smul' := fun r ω ↦ by
          rw [RingHom.id_apply, ← IsScalarTower.algebraMap_smul (A i) r ω, mapSemilinear_smul,
            AlgHom.commutes, IsScalarTower.algebraMap_smul (A j) r] } :=
  rfl

/-- Evaluating `transitionMap R A f i j hij` agrees with `KaehlerDifferential.mapSemilinear`. -/
@[simp, grind =]
theorem transitionMap_apply (i j : ι) (hij : i ≤ j) (ω : Ω[A i⁄R]) :
    transitionMap R A f i j hij ω = mapSemilinear (f i j hij) ω :=
  rfl

/-- Evaluating `transitionMap R A f i j hij` on `D R (A i) a` produces `D R (A j) (f i j hij a)`. -/
@[grind =]
theorem transitionMap_D (i j : ι) (hij : i ≤ j) (a : A i) :
    transitionMap R A f i j hij (D R (A i) a) = D R (A j) (f i j hij a) :=
  mapSemilinear_D (f i j hij) a

section Directed

variable [DirectedSystem A (fun i j h ↦ f i j h)]

/-- In a directed system of commutative `R`-algebras, the reflexive differential transition map
`transitionMap R A f i i le_rfl` is the identity `R`-linear map on `Ω[A i⁄R]`. -/
theorem transitionMap_self (i : ι) :
    transitionMap R A f i i le_rfl = LinearMap.id := by
  apply LinearMap.ext
  intro ω
  have hf : f i i le_rfl = AlgHom.id R (A i) := AlgHom.ext fun x ↦ DirectedSystem.map_self' f x
  rw [transitionMap_apply, hf, mapSemilinear_id_apply, LinearMap.id_apply]

/-- In a directed system of commutative `R`-algebras, differential transition maps compose
covariantly along `i ≤ j ≤ k`. -/
theorem transitionMap_comp {i j k : ι} (hij : i ≤ j) (hjk : j ≤ k) :
    (transitionMap R A f j k hjk).comp (transitionMap R A f i j hij) =
      transitionMap R A f i k (hij.trans hjk) := by
  apply LinearMap.ext
  intro ω
  have hf : (f j k hjk).comp (f i j hij) = f i k (hij.trans hjk) :=
    AlgHom.ext fun x ↦ DirectedSystem.map_map' f hij hjk x
  rw [LinearMap.comp_apply, transitionMap_apply, transitionMap_apply, transitionMap_apply,
    ← mapSemilinear_comp_apply, hf]

/-- A directed system of commutative `R`-algebras induces a directed system of Kähler differential
`R`-modules `(Ω[A i⁄R])` via `transitionMap R A f`. -/
instance instDirectedSystemKaehler :
    DirectedSystem (fun i ↦ Ω[A i⁄R]) (fun i j h ↦ transitionMap R A f i j h) where
  map_self i ω := DFunLike.congr_fun (transitionMap_self R A f i) ω
  map_map := fun {_ _ _} hij hjk ω ↦ DFunLike.congr_fun (transitionMap_comp R A f hij hjk) ω

end Directed

end Transition

/-! ### Colimit Module Structure, Universal Derivation, and Canonical Isomorphism -/

section Colimit

variable {R : Type*} [CommRing R] {ι : Type*} [Preorder ι] [IsDirectedOrder ι]
  {A : ι → Type*} [∀ i, CommRing (A i)] [∀ i, Algebra R (A i)]
  {f : ∀ i j, i ≤ j → A i →ₐ[R] A j} [DirectedSystem A (fun i j h ↦ f i j h)]

variable (R A f) in
/-- Stagewise scalar multiplication `(a, ω) ↦ a • ω` descends along a directed system of
commutative `R`-algebras to a scalar action of `DirectLimit A f` on the directed colimit
`DirectLimit (fun i ↦ Ω[A i⁄R]) (transitionMap R A f)`. -/
noncomputable instance instSMulDirectLimit :
    SMul (_root_.DirectLimit A f)
      (_root_.DirectLimit (fun i ↦ Ω[A i⁄R]) (transitionMap R A f)) where
  smul := _root_.DirectLimit.map₂ f (transitionMap R A f) (transitionMap R A f)
    (fun _ a ω ↦ a • ω) fun i j hij a ω ↦ by
      rw [transitionMap_apply, transitionMap_apply, mapSemilinear_smul]

private theorem smul_mk (i : ι) (a : A i) (ω : Ω[A i⁄R]) :
    (⟦⟨i, a⟩⟧ : _root_.DirectLimit A f) •
      (⟦⟨i, ω⟩⟧ : _root_.DirectLimit (fun i ↦ Ω[A i⁄R]) (transitionMap R A f)) =
      ⟦⟨i, a • ω⟩⟧ :=
  _root_.DirectLimit.map₂_def f (transitionMap R A f) (transitionMap R A f) _ _ i a ω

section Nonempty

variable [Nonempty ι]

/-- Scalar multiplication on `DirectLimit (fun i ↦ Ω[A i⁄R]) (transitionMap R A f)` acts on
representatives at a common stage `i` by `(ι_i a) • (κ_i ω) = κ_i (a • ω)`. -/
@[grind =]
theorem algebraOf_smul_moduleOf (i : ι) (a : A i) (ω : Ω[A i⁄R]) :
    _root_.DirectLimit.Algebra.of A f i a •
      _root_.DirectLimit.Module.of R ι (fun i ↦ Ω[A i⁄R]) (transitionMap R A f) i ω =
      _root_.DirectLimit.Module.of R ι (fun i ↦ Ω[A i⁄R]) (transitionMap R A f) i (a • ω) :=
  smul_mk i a ω

variable (R A f)

/-- The stagewise scalar action makes `DirectLimit (fun i ↦ Ω[A i⁄R]) (transitionMap R A f)` a
module over the colimit `R`-algebra `DirectLimit A f`. -/
noncomputable instance instModuleDirectLimit :
    Module (_root_.DirectLimit A f)
      (_root_.DirectLimit (fun i ↦ Ω[A i⁄R]) (transitionMap R A f)) where
  one_smul := _root_.DirectLimit.induction _ fun i ω ↦ by
    rw [_root_.DirectLimit.one_def i, smul_mk, one_smul]
  mul_smul x y m := by
    obtain ⟨i, a, b, rfl, rfl⟩ := _root_.DirectLimit.exists_eq_mk₂ f x y
    obtain ⟨j, ω, rfl⟩ := _root_.DirectLimit.exists_eq_mk (transitionMap R A f) m
    obtain ⟨k, hik, hjk⟩ := exists_ge_ge i j
    rw [_root_.DirectLimit.eq_of_le (f := f) ⟨i, a⟩ k hik,
      _root_.DirectLimit.eq_of_le (f := f) ⟨i, b⟩ k hik,
      _root_.DirectLimit.eq_of_le (f := transitionMap R A f) ⟨j, ω⟩ k hjk,
      _root_.DirectLimit.mul_def, smul_mk, smul_mk, smul_mk, mul_smul]
  smul_zero := _root_.DirectLimit.induction _ fun i a ↦ by
    rw [_root_.DirectLimit.zero_def i, smul_mk, smul_zero]
  smul_add x m₁ m₂ := by
    obtain ⟨i, a, rfl⟩ := _root_.DirectLimit.exists_eq_mk f x
    obtain ⟨j, ω₁, ω₂, rfl, rfl⟩ :=
      _root_.DirectLimit.exists_eq_mk₂ (transitionMap R A f) m₁ m₂
    obtain ⟨k, hik, hjk⟩ := exists_ge_ge i j
    rw [_root_.DirectLimit.eq_of_le (f := f) ⟨i, a⟩ k hik,
      _root_.DirectLimit.eq_of_le (f := transitionMap R A f) ⟨j, ω₁⟩ k hjk,
      _root_.DirectLimit.eq_of_le (f := transitionMap R A f) ⟨j, ω₂⟩ k hjk,
      _root_.DirectLimit.add_def, smul_mk, smul_mk, smul_mk, smul_add, _root_.DirectLimit.add_def]
  add_smul x y m := by
    obtain ⟨i, a, b, rfl, rfl⟩ := _root_.DirectLimit.exists_eq_mk₂ f x y
    obtain ⟨j, ω, rfl⟩ := _root_.DirectLimit.exists_eq_mk (transitionMap R A f) m
    obtain ⟨k, hik, hjk⟩ := exists_ge_ge i j
    rw [_root_.DirectLimit.eq_of_le (f := f) ⟨i, a⟩ k hik,
      _root_.DirectLimit.eq_of_le (f := f) ⟨i, b⟩ k hik,
      _root_.DirectLimit.eq_of_le (f := transitionMap R A f) ⟨j, ω⟩ k hjk,
      _root_.DirectLimit.add_def, smul_mk, smul_mk, smul_mk, add_smul, _root_.DirectLimit.add_def]
  zero_smul := _root_.DirectLimit.induction _ fun i ω ↦ by
    rw [_root_.DirectLimit.zero_def i, smul_mk, zero_smul, _root_.DirectLimit.zero_def i]

/-- The `DirectLimit A f`-module structure on
`DirectLimit (fun i ↦ Ω[A i⁄R]) (transitionMap R A f)` forms a scalar tower over `R`. -/
instance instIsScalarTowerDirectLimit :
    IsScalarTower R (_root_.DirectLimit A f)
      (_root_.DirectLimit (fun i ↦ Ω[A i⁄R]) (transitionMap R A f)) where
  smul_assoc r x m := by
    obtain ⟨i, a, rfl⟩ := _root_.DirectLimit.exists_eq_mk f x
    obtain ⟨j, ω, rfl⟩ := _root_.DirectLimit.exists_eq_mk (transitionMap R A f) m
    obtain ⟨k, hik, hjk⟩ := exists_ge_ge i j
    rw [_root_.DirectLimit.eq_of_le (f := f) ⟨i, a⟩ k hik,
      _root_.DirectLimit.eq_of_le (f := transitionMap R A f) ⟨j, ω⟩ k hjk,
      _root_.DirectLimit.smul_def, smul_mk, smul_mk, _root_.DirectLimit.smul_def, smul_assoc]

/-- Underlying `R`-linear map of the colimit derivation, induced via `DirectLimit.Module.lift` by
the stage universal derivations `D R (A i)`. -/
noncomputable def colimitDerivationLinearMap :
    _root_.DirectLimit A f →ₗ[R]
      _root_.DirectLimit (fun i ↦ Ω[A i⁄R]) (transitionMap R A f) :=
  _root_.DirectLimit.Module.lift R ι A f
    (fun i ↦ (_root_.DirectLimit.Module.of R ι (fun j ↦ Ω[A j⁄R]) (transitionMap R A f) i).comp
      (D R (A i)).toLinearMap)
    fun i j hij a ↦ by
      simp only [LinearMap.comp_apply, Derivation.coeFn_coe]
      rw [← transitionMap_D R A f i j hij a, _root_.DirectLimit.Module.of_f]

/-- The colimit `R`-derivation `d_∞ : DirectLimit A f → DirectLimit (fun i ↦ Ω[A i⁄R]) _`, sending
each stage representative `DirectLimit.Algebra.of A f i a` to the class of `D R (A i) a`. -/
noncomputable def colimitDerivation :
    Derivation R (_root_.DirectLimit A f)
      (_root_.DirectLimit (fun i ↦ Ω[A i⁄R]) (transitionMap R A f)) where
  toLinearMap := colimitDerivationLinearMap R A f
  map_one_eq_zero' := by
    let i₀ := Classical.arbitrary ι
    rw [_root_.DirectLimit.one_def i₀]
    change colimitDerivationLinearMap R A f (_root_.DirectLimit.Module.of R ι A f i₀ 1) = 0
    rw [colimitDerivationLinearMap, _root_.DirectLimit.Module.lift_of, LinearMap.comp_apply,
      Derivation.coeFn_coe, Derivation.map_one_eq_zero, map_zero]
  leibniz' x y := by
    obtain ⟨k, a, b, rfl, rfl⟩ := _root_.DirectLimit.exists_eq_mk₂ f x y
    rw [_root_.DirectLimit.mul_def]
    change colimitDerivationLinearMap R A f (_root_.DirectLimit.Module.of R ι A f k (a * b)) =
      _root_.DirectLimit.Algebra.of A f k a •
        colimitDerivationLinearMap R A f (_root_.DirectLimit.Module.of R ι A f k b) +
      _root_.DirectLimit.Algebra.of A f k b •
        colimitDerivationLinearMap R A f (_root_.DirectLimit.Module.of R ι A f k a)
    rw [colimitDerivationLinearMap, _root_.DirectLimit.Module.lift_of,
      _root_.DirectLimit.Module.lift_of, _root_.DirectLimit.Module.lift_of]
    simp only [LinearMap.comp_apply, Derivation.coeFn_coe, Derivation.leibniz, map_add,
      algebraOf_smul_moduleOf]

/-- Definitional characterization of `colimitDerivation` via `colimitDerivationLinearMap`. -/
theorem colimitDerivation_def :
    (colimitDerivation R A f).toLinearMap = colimitDerivationLinearMap R A f :=
  rfl

/-- Evaluating `colimitDerivation R A f` on a stage element `DirectLimit.Algebra.of A f i a` yields
the stage differential `DirectLimit.Module.of ... i (D R (A i) a)`. -/
@[simp, grind =]
theorem colimitDerivation_of (i : ι) (a : A i) :
    colimitDerivation R A f (_root_.DirectLimit.Algebra.of A f i a) =
      _root_.DirectLimit.Module.of R ι (fun j ↦ Ω[A j⁄R]) (transitionMap R A f) i (D R (A i) a) :=
  rfl

/-- The `DirectLimit A f`-linear homomorphism from
`DirectLimit (fun i ↦ Ω[A i⁄R]) (transitionMap R A f)` to `Ω[(DirectLimit A f)⁄R]` induced by the
compatible semilinear differential maps along `DirectLimit.Algebra.of A f i`. -/
noncomputable def fromColimitLinearMap :
    _root_.DirectLimit (fun i ↦ Ω[A i⁄R]) (transitionMap R A f) →ₗ[_root_.DirectLimit A f]
      Ω[(_root_.DirectLimit A f)⁄R] where
  toFun := _root_.DirectLimit.Module.lift R ι (fun i ↦ Ω[A i⁄R]) (transitionMap R A f)
    (fun i ↦
      { toFun := mapSemilinear (_root_.DirectLimit.Algebra.of A f i)
        map_add' := map_add _
        map_smul' := fun r ω ↦ by
          rw [RingHom.id_apply, ← IsScalarTower.algebraMap_smul (A i) r ω, mapSemilinear_smul,
            AlgHom.commutes, IsScalarTower.algebraMap_smul (_root_.DirectLimit A f) r] })
    fun i j hij ω ↦ by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [transitionMap_apply, ← mapSemilinear_comp_apply, TauCeti.DirectLimit.Algebra.of_comp_f]
  map_add' := map_add _
  map_smul' x m := by
    obtain ⟨i, a, rfl⟩ := _root_.DirectLimit.exists_eq_mk f x
    obtain ⟨j, ω, rfl⟩ := _root_.DirectLimit.exists_eq_mk (transitionMap R A f) m
    obtain ⟨k, hik, hjk⟩ := exists_ge_ge i j
    rw [_root_.DirectLimit.eq_of_le (f := f) ⟨i, a⟩ k hik,
      _root_.DirectLimit.eq_of_le (f := transitionMap R A f) ⟨j, ω⟩ k hjk,
      RingHom.id_apply, smul_mk]
    change _root_.DirectLimit.Module.lift R ι (fun i ↦ Ω[A i⁄R]) (transitionMap R A f) _ _
        (_root_.DirectLimit.Module.of R ι (fun i ↦ Ω[A i⁄R]) (transitionMap R A f) k (_ • _)) =
      _root_.DirectLimit.Algebra.of A f k _ •
        _root_.DirectLimit.Module.lift R ι (fun i ↦ Ω[A i⁄R]) (transitionMap R A f) _ _
          (_root_.DirectLimit.Module.of R ι (fun i ↦ Ω[A i⁄R]) (transitionMap R A f) k _)
    rw [_root_.DirectLimit.Module.lift_of, _root_.DirectLimit.Module.lift_of]
    exact mapSemilinear_smul (_root_.DirectLimit.Algebra.of A f k) _ _

/-- Definitional characterization of `fromColimitLinearMap` on underlying `R`-linear maps. -/
theorem fromColimitLinearMap_def :
    (fromColimitLinearMap R A f).restrictScalars R =
      _root_.DirectLimit.Module.lift R ι (fun i ↦ Ω[A i⁄R]) (transitionMap R A f)
        (fun i ↦
          { toFun := mapSemilinear (_root_.DirectLimit.Algebra.of A f i)
            map_add' := map_add _
            map_smul' := fun r ω ↦ by
              rw [RingHom.id_apply, ← IsScalarTower.algebraMap_smul (A i) r ω, mapSemilinear_smul,
                AlgHom.commutes, IsScalarTower.algebraMap_smul (_root_.DirectLimit A f) r] })
        fun i j hij ω ↦ by
          dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
          rw [transitionMap_apply, ← mapSemilinear_comp_apply,
            TauCeti.DirectLimit.Algebra.of_comp_f] :=
  rfl

/-- Evaluating `fromColimitLinearMap R A f` on a stage class `DirectLimit.Module.of ... i ω`
yields `mapSemilinear (DirectLimit.Algebra.of A f i) ω`. -/
@[simp, grind =]
theorem fromColimitLinearMap_of (i : ι) (ω : Ω[A i⁄R]) :
    fromColimitLinearMap R A f
      (_root_.DirectLimit.Module.of R ι (fun j ↦ Ω[A j⁄R]) (transitionMap R A f) i ω) =
      mapSemilinear (_root_.DirectLimit.Algebra.of A f i) ω :=
  rfl

private theorem lift_colimitDerivation_mapSemilinear_of (i : ι) (ω : Ω[A i⁄R]) :
    (colimitDerivation R A f).liftKaehlerDifferential
      (mapSemilinear (_root_.DirectLimit.Algebra.of A f i) ω) =
      _root_.DirectLimit.Module.of R ι (fun j ↦ Ω[A j⁄R]) (transitionMap R A f) i ω := by
  induction (span_range_derivation R (A i) ▸ Submodule.mem_top :
      ω ∈ Submodule.span (A i) (Set.range (D R (A i)))) using Submodule.span_induction with
  | mem ω hω =>
    obtain ⟨a, rfl⟩ := hω
    rw [mapSemilinear_D, Derivation.liftKaehlerDifferential_comp_D, colimitDerivation_of]
  | zero => rw [map_zero, map_zero, map_zero]
  | add ω₁ ω₂ _ _ ih₁ ih₂ => rw [map_add, map_add, map_add, ih₁, ih₂]
  | smul a ω _ ih =>
    rw [mapSemilinear_smul, LinearMap.map_smul, ih, algebraOf_smul_moduleOf]

/-- Kähler differentials commute with directed colimits of commutative `R`-algebras:
`Ω[(DirectLimit A f)⁄R]` is canonically isomorphic as a `DirectLimit A f`-module to the directed
colimit `DirectLimit (fun i ↦ Ω[A i⁄R]) (transitionMap R A f)`. -/
noncomputable def directLimitEquiv :
    Ω[(_root_.DirectLimit A f)⁄R] ≃ₗ[_root_.DirectLimit A f]
      _root_.DirectLimit (fun i ↦ Ω[A i⁄R]) (transitionMap R A f) :=
  LinearEquiv.ofLinearMap (colimitDerivation R A f).liftKaehlerDifferential
    (fromColimitLinearMap R A f)
    (LinearMap.ext fun m ↦ by
      induction m using _root_.DirectLimit.induction with | _ i ω =>
      change (colimitDerivation R A f).liftKaehlerDifferential
          (fromColimitLinearMap R A f
            (_root_.DirectLimit.Module.of R ι (fun j ↦ Ω[A j⁄R]) (transitionMap R A f) i ω)) =
        _root_.DirectLimit.Module.of R ι (fun j ↦ Ω[A j⁄R]) (transitionMap R A f) i ω
      rw [fromColimitLinearMap_of, lift_colimitDerivation_mapSemilinear_of])
    (Derivation.liftKaehlerDifferential_unique _ _ <| by
      ext z
      induction z using _root_.DirectLimit.induction with | _ i a =>
      change fromColimitLinearMap R A f
          ((colimitDerivation R A f).liftKaehlerDifferential
            (D R (_root_.DirectLimit A f) (_root_.DirectLimit.Algebra.of A f i a))) =
        D R (_root_.DirectLimit A f) (_root_.DirectLimit.Algebra.of A f i a)
      rw [Derivation.liftKaehlerDifferential_comp_D, colimitDerivation_of,
        fromColimitLinearMap_of, mapSemilinear_D])

/-- Definitional characterization of the forward map of `directLimitEquiv` as
`(colimitDerivation R A f).liftKaehlerDifferential`. -/
theorem directLimitEquiv_def :
    (directLimitEquiv R A f).toLinearMap = (colimitDerivation R A f).liftKaehlerDifferential :=
  rfl

/-- `directLimitEquiv` maps `D R (DirectLimit A f) (ι_i a)` to the stage differential
`κ_i (D R (A i) a)`. -/
@[grind =]
theorem directLimitEquiv_D_of (i : ι) (a : A i) :
    directLimitEquiv R A f
      (D R (_root_.DirectLimit A f) (_root_.DirectLimit.Algebra.of A f i a)) =
      _root_.DirectLimit.Module.of R ι (fun j ↦ Ω[A j⁄R]) (transitionMap R A f) i (D R (A i) a) :=
  (colimitDerivation R A f).liftKaehlerDifferential_comp_D _

/-- `directLimitEquiv R A f` sends the image of a stage differential `ω : Ω[A i⁄R]` under
`mapSemilinear (DirectLimit.Algebra.of A f i)` to its colimit class `DirectLimit.Module.of ... i ω`.
-/
@[simp, grind =]
theorem directLimitEquiv_mapSemilinear_of (i : ι) (ω : Ω[A i⁄R]) :
    directLimitEquiv R A f (mapSemilinear (_root_.DirectLimit.Algebra.of A f i) ω) =
      _root_.DirectLimit.Module.of R ι (fun j ↦ Ω[A j⁄R]) (transitionMap R A f) i ω :=
  lift_colimitDerivation_mapSemilinear_of R A f i ω

/-- The inverse of `directLimitEquiv R A f` maps a stage class `DirectLimit.Module.of ... i ω` to
`mapSemilinear (DirectLimit.Algebra.of A f i) ω`. -/
@[simp, grind =]
theorem directLimitEquiv_symm_of (i : ι) (ω : Ω[A i⁄R]) :
    (directLimitEquiv R A f).symm
      (_root_.DirectLimit.Module.of R ι (fun j ↦ Ω[A j⁄R]) (transitionMap R A f) i ω) =
      mapSemilinear (_root_.DirectLimit.Algebra.of A f i) ω :=
  rfl

/-- The colimit derivation `colimitDerivation R A f` is a universal `R`-derivation: its induced
`DirectLimit A f`-linear homomorphism out of `Ω[(DirectLimit A f)⁄R]` is bijective. -/
theorem bijective_liftKaehlerDifferential_colimitDerivation :
    Function.Bijective (colimitDerivation R A f).liftKaehlerDifferential :=
  (directLimitEquiv R A f).bijective

/-! ### Stage Surjectivity, Eventual Equality Descent, and Formal Unramifiedness -/

variable {R A f}

/-- Every differential `η ∈ Ω[(DirectLimit A f)⁄R]` lifts to `Ω[A i⁄R]` at some finite stage `i`
along the canonical algebra map `DirectLimit.Algebra.of A f i`. -/
theorem exists_mapSemilinear_of (η : Ω[(_root_.DirectLimit A f)⁄R]) :
    ∃ (i : ι) (ω : Ω[A i⁄R]), mapSemilinear (_root_.DirectLimit.Algebra.of A f i) ω = η := by
  obtain ⟨i, ω, hω⟩ := _root_.DirectLimit.exists_eq_mk (transitionMap R A f)
    (directLimitEquiv R A f η)
  refine ⟨i, ω, ?_⟩
  rw [← directLimitEquiv_symm_of R A f i ω]
  change (directLimitEquiv R A f).symm ⟦⟨i, ω⟩⟧ = η
  rw [← hω, LinearEquiv.symm_apply_apply]

/-- Two stage differentials `ω₁, ω₂ ∈ Ω[A i⁄R]` become equal in `Ω[(DirectLimit A f)⁄R]` if and
only if they become equal at some later stage `j ≥ i` under `mapSemilinear (f i j hij)`. -/
theorem mapSemilinear_of_eq_iff {i : ι} (ω₁ ω₂ : Ω[A i⁄R]) :
    mapSemilinear (_root_.DirectLimit.Algebra.of A f i) ω₁ =
      mapSemilinear (_root_.DirectLimit.Algebra.of A f i) ω₂ ↔
      ∃ (j : ι) (hij : i ≤ j), mapSemilinear (f i j hij) ω₁ = mapSemilinear (f i j hij) ω₂ := by
  rw [← (directLimitEquiv R A f).injective.eq_iff, directLimitEquiv_mapSemilinear_of,
    directLimitEquiv_mapSemilinear_of]
  change (⟦⟨i, ω₁⟩⟧ : _root_.DirectLimit (fun k ↦ Ω[A k⁄R]) (transitionMap R A f)) = ⟦⟨i, ω₂⟩⟧ ↔ _
  rw [Quotient.eq]
  constructor
  · rintro ⟨k, hik₁, hik₂, heq⟩
    have hk : hik₁ = hik₂ := Subsingleton.elim _ _
    subst hk
    exact ⟨k, hik₁, heq⟩
  · rintro ⟨j, hij, heq⟩
    exact ⟨j, hij, hij, heq⟩

/-- A stage differential `ω ∈ Ω[A i⁄R]` vanishes in `Ω[(DirectLimit A f)⁄R]` if and only if it
vanishes in `Ω[A j⁄R]` at some later stage `j ≥ i`. -/
theorem mapSemilinear_of_eq_zero_iff {i : ι} (ω : Ω[A i⁄R]) :
    mapSemilinear (_root_.DirectLimit.Algebra.of A f i) ω = 0 ↔
      ∃ (j : ι) (hij : i ≤ j), mapSemilinear (f i j hij) ω = 0 := by
  simpa only [map_zero] using mapSemilinear_of_eq_iff (R := R) (A := A) (f := f) ω 0

/-- For `a ∈ A i`, the differential `D R (DirectLimit A f) (DirectLimit.Algebra.of A f i a)`
vanishes if and only if `D R (A j) (f i j hij a) = 0` at some later stage `j ≥ i`. -/
theorem D_of_eq_zero_iff {i : ι} (a : A i) :
    D R (_root_.DirectLimit A f) (_root_.DirectLimit.Algebra.of A f i a) = 0 ↔
      ∃ (j : ι) (hij : i ≤ j), D R (A j) (f i j hij a) = 0 := by
  rw [← mapSemilinear_D, mapSemilinear_of_eq_zero_iff]
  simp only [mapSemilinear_D]

variable (R A f)

/-- The module of Kähler differentials `Ω[(DirectLimit A f)⁄R]` is a subsingleton if and only if
every stage generator `a ∈ A i` has vanishing differential at some later stage `j ≥ i`. -/
theorem subsingleton_directLimit_iff :
    Subsingleton Ω[(_root_.DirectLimit A f)⁄R] ↔
      ∀ (i : ι) (a : A i), ∃ (j : ι) (hij : i ≤ j), D R (A j) (f i j hij a) = 0 := by
  constructor
  · intro hsub i a
    exact (D_of_eq_zero_iff a).mp (Subsingleton.elim _ _)
  · intro hzero
    rw [subsingleton_iff_forall_eq 0]
    intro η
    have hmem : η ∈ Submodule.span (_root_.DirectLimit A f)
        (Set.range (D R (_root_.DirectLimit A f))) := by
      rw [span_range_derivation]
      exact Submodule.mem_top
    induction hmem using Submodule.span_induction with
    | mem η hη =>
      obtain ⟨z, rfl⟩ := hη
      induction z using _root_.DirectLimit.induction with | _ i a =>
      exact (D_of_eq_zero_iff a).mpr (hzero i a)
    | zero => rfl
    | add _ _ _ _ ih₁ ih₂ => rw [ih₁, ih₂, add_zero]
    | smul c _ _ ih => rw [ih, smul_zero]

/-- A directed colimit `DirectLimit A f` of commutative `R`-algebras is formally unramified over
`R` if and only if for every `i : ι` and `a : A i`, there exists `j ≥ i` with
`D R (A j) (f i j hij a) = 0`. -/
theorem formallyUnramified_directLimit_iff :
    Algebra.FormallyUnramified R (_root_.DirectLimit A f) ↔
      ∀ (i : ι) (a : A i), ∃ (j : ι) (hij : i ≤ j), D R (A j) (f i j hij a) = 0 := by
  rw [Algebra.formallyUnramified_iff, subsingleton_directLimit_iff]

end Nonempty

end Colimit

end KaehlerDifferential.DirectLimit

namespace Algebra.FormallyUnramified

/-- Formal unramifiedness is preserved under directed colimits of commutative `R`-algebras over a
nonempty directed preorder. -/
instance directLimit
    {R : Type*} [CommRing R] {ι : Type*} [Preorder ι] [IsDirectedOrder ι] [Nonempty ι]
    {A : ι → Type*} [∀ i, CommRing (A i)] [∀ i, Algebra R (A i)]
    {f : ∀ i j, i ≤ j → A i →ₐ[R] A j} [DirectedSystem A (fun i j h ↦ f i j h)]
    [∀ i, Algebra.FormallyUnramified R (A i)] :
    Algebra.FormallyUnramified R (_root_.DirectLimit A f) := by
  rw [KaehlerDifferential.DirectLimit.formallyUnramified_directLimit_iff]
  intro i a
  exact ⟨i, le_rfl, Subsingleton.elim _ _⟩

end Algebra.FormallyUnramified

namespace KaehlerDifferential.DirectLimit

/-! ### Infinite-Variable Polynomial Non-Vanishing vs. Frobenius Perfection Collapse -/

section WitnessPoly

open MvPolynomial

/-- The `ℤ`-algebra variable-inclusion transition map
`MvPolynomial (Fin m) ℤ →ₐ[ℤ] MvPolynomial (Fin n) ℤ` (`m ≤ n`) sending `X r` to
`X (Fin.castLE hmn r)`. -/
noncomputable def polyTransition (m n : ℕ) (hmn : m ≤ n) :
    MvPolynomial (Fin m) ℤ →ₐ[ℤ] MvPolynomial (Fin n) ℤ :=
  MvPolynomial.rename (Fin.castLE hmn)

/-- Definitional characterization of `polyTransition` as `MvPolynomial.rename (Fin.castLE hmn)`. -/
theorem polyTransition_def (m n : ℕ) (hmn : m ≤ n) :
    polyTransition m n hmn = MvPolynomial.rename (Fin.castLE hmn) :=
  rfl

/-- `polyTransition m n hmn` sends the coordinate indeterminate `MvPolynomial.X i` to
`MvPolynomial.X (Fin.castLE hmn i)`. -/
@[simp, grind =]
theorem polyTransition_X {m n : ℕ} (hmn : m ≤ n) (i : Fin m) :
    polyTransition m n hmn (MvPolynomial.X i) = MvPolynomial.X (Fin.castLE hmn i) := by
  simp [polyTransition]

/-- The finite-variable polynomial rings `MvPolynomial (Fin n) ℤ` with variable inclusions
`polyTransition` form a directed system over `ℕ`. -/
instance instDirectedSystemPolyTransition :
    DirectedSystem (fun n ↦ MvPolynomial (Fin n) ℤ) (fun m n h ↦ polyTransition m n h) where
  map_self n P := by
    simp [polyTransition]
  map_map {_ _ _} hij hjk P := by
    have hcast : Fin.castLE hjk ∘ Fin.castLE hij = Fin.castLE (hij.trans hjk) := by
      ext r
      rfl
    simp [polyTransition, hcast]

private theorem D_X_zero_ne_zero_of_le_polyTransition {n : ℕ} (hn : 1 ≤ n) :
    D ℤ (MvPolynomial (Fin n) ℤ) (polyTransition 1 n hn (MvPolynomial.X 0)) ≠ 0 := by
  rw [polyTransition_X]
  intro h0
  have h1 := congrArg
    (fun ω ↦ (mvPolynomialBasis ℤ (Fin n)).repr ω (Fin.castLE hn 0)) h0
  simp only [mvPolynomialBasis_repr_D_X, Finsupp.single_eq_same, map_zero, Finsupp.coe_zero,
    Pi.zero_apply, one_ne_zero] at h1

/-- In the infinite-variable polynomial colimit `DirectLimit (fun n ↦ MvPolynomial (Fin n) ℤ)
polyTransition`, the differential of the stage-`1` variable `X 0` is nonzero. -/
theorem D_of_X_zero_ne_zero_polyTransition :
    D ℤ (_root_.DirectLimit (fun n ↦ MvPolynomial (Fin n) ℤ) polyTransition)
      (_root_.DirectLimit.Algebra.of (fun n ↦ MvPolynomial (Fin n) ℤ) polyTransition 1
        (MvPolynomial.X 0)) ≠ 0 := by
  rw [ne_eq, D_of_eq_zero_iff]
  rintro ⟨n, hn, hzero⟩
  exact D_X_zero_ne_zero_of_le_polyTransition hn hzero

/-- The module of Kähler differentials over `ℤ` of the infinite-variable polynomial colimit
`DirectLimit (fun n ↦ MvPolynomial (Fin n) ℤ) polyTransition` is nontrivial. -/
theorem nontrivial_kaehler_polyTransition :
    Nontrivial
      Ω[(_root_.DirectLimit (fun n ↦ MvPolynomial (Fin n) ℤ) polyTransition)⁄ℤ] :=
  ⟨⟨_, 0, D_of_X_zero_ne_zero_polyTransition⟩⟩

/-- The infinite-variable polynomial colimit
`DirectLimit (fun n ↦ MvPolynomial (Fin n) ℤ) polyTransition` is not formally unramified over
`ℤ`. -/
theorem not_formallyUnramified_polyTransition :
    ¬ Algebra.FormallyUnramified ℤ
      (_root_.DirectLimit (fun n ↦ MvPolynomial (Fin n) ℤ) polyTransition) := by
  rw [Algebra.formallyUnramified_iff]
  have := nontrivial_kaehler_polyTransition
  exact not_subsingleton _

end WitnessPoly

section WitnessFrobenius

open Polynomial

/-- The `(n - m)`-fold Frobenius transition endomorphism `(ZMod 2)[X] →ₐ[ZMod 2] (ZMod 2)[X]`
(`m ≤ n`), defined by `Polynomial.expand (ZMod 2) (2 ^ (n - m))` sending `X ↦ X ^ (2 ^ (n - m))`. -/
noncomputable def frobeniusTransition (m n : ℕ) :
    m ≤ n → ((ZMod 2)[X] →ₐ[ZMod 2] (ZMod 2)[X]) :=
  fun _ ↦ Polynomial.expand (ZMod 2) (2 ^ (n - m))

/-- Definitional characterization of `frobeniusTransition` as
`Polynomial.expand (ZMod 2) (2 ^ (n - m))`. -/
theorem frobeniusTransition_def (m n : ℕ) (hmn : m ≤ n) :
    frobeniusTransition m n hmn = Polynomial.expand (ZMod 2) (2 ^ (n - m)) :=
  rfl

/-- `frobeniusTransition m n hmn` sends `Polynomial.X` to `Polynomial.X ^ (2 ^ (n - m))`. -/
@[simp, grind =]
theorem frobeniusTransition_X (m n : ℕ) (hmn : m ≤ n) :
    frobeniusTransition m n hmn Polynomial.X = Polynomial.X ^ (2 ^ (n - m)) := by
  simp [frobeniusTransition]

/-- The constant family `(ZMod 2)[X]` indexed by `ℕ` with iterated Frobenius transition maps
`frobeniusTransition` forms a directed system of `(ZMod 2)`-algebras. -/
instance instDirectedSystemFrobeniusTransition :
    DirectedSystem (fun _ : ℕ ↦ (ZMod 2)[X]) (fun m n h ↦ frobeniusTransition m n h) where
  map_self n P := by
    simp [frobeniusTransition]
  map_map {k j i} hij hjk P := by
    have hexp : 2 ^ (k - j) * 2 ^ (j - i) = 2 ^ (k - i) := by
      rw [← pow_add, show k - j + (j - i) = k - i by omega]
    rw [frobeniusTransition_def, frobeniusTransition_def, frobeniusTransition_def,
      Polynomial.expand_expand, hexp]

/-- Over `ZMod 2`, the `(n - m)`-step Frobenius transition map raises every polynomial `P` to its
`2 ^ (n - m)`-th power. -/
theorem frobeniusTransition_apply_eq_pow (m n : ℕ) (hmn : m ≤ n) (P : (ZMod 2)[X]) :
    frobeniusTransition m n hmn P = P ^ (2 ^ (n - m)) := by
  have hfrob : iterateFrobenius (ZMod 2) 2 (n - m) = RingHom.id (ZMod 2) := by
    ext c
    rw [iterateFrobenius_def, RingHom.id_apply]
    fin_cases c
    · exact zero_pow (pow_ne_zero _ two_ne_zero)
    · exact one_pow _
  have hmap := Polynomial.map_iterateFrobenius_expand (R := ZMod 2) 2 P (n - m)
  rw [hfrob, Polynomial.map_id] at hmap
  exact hmap

/-- Each single-step Frobenius transition `frobeniusTransition n (n + 1) (Nat.le_succ n)` squares
every polynomial in `(ZMod 2)[X]`. -/
theorem frobeniusTransition_succ_apply (n : ℕ) (P : (ZMod 2)[X]) :
    frobeniusTransition n (n + 1) (Nat.le_succ n) P = P ^ 2 := by
  rw [frobeniusTransition_apply_eq_pow, show n + 1 - n = 1 by omega, pow_one]

private theorem D_X_ne_zero_zmod2_polynomial :
    D (ZMod 2) (ZMod 2)[X] Polynomial.X ≠ 0 := by
  intro h0
  have h1 := congrArg (KaehlerDifferential.polynomialEquiv (ZMod 2)) h0
  simp only [KaehlerDifferential.polynomialEquiv_D, derivative_X, map_zero, one_ne_zero] at h1

/-- Every finite stage `(ZMod 2)[X]` of the Frobenius perfection tower has nontrivial Kähler
differentials over `ZMod 2`. -/
theorem nontrivial_kaehler_zmod2_polynomial :
    Nontrivial Ω[(ZMod 2)[X]⁄ZMod 2] :=
  ⟨⟨D (ZMod 2) (ZMod 2)[X] Polynomial.X, 0, D_X_ne_zero_zmod2_polynomial⟩⟩

/-- Along a single Frobenius step `n ≤ n + 1` in `(ZMod 2)[X]`, the semilinear differential map
annihilates every differential `ω ∈ Ω[(ZMod 2)[X]⁄ZMod 2]`. -/
@[simp, grind =]
theorem mapSemilinear_frobeniusTransition_succ (n : ℕ) (ω : Ω[(ZMod 2)[X]⁄ZMod 2]) :
    mapSemilinear (frobeniusTransition n (n + 1) (Nat.le_succ n)) ω = 0 := by
  induction (span_range_derivation (ZMod 2) (ZMod 2)[X] ▸ Submodule.mem_top :
      ω ∈ Submodule.span (ZMod 2)[X] (Set.range (D (ZMod 2) (ZMod 2)[X])))
      using Submodule.span_induction with
  | mem ω hω =>
    obtain ⟨P, rfl⟩ := hω
    rw [mapSemilinear_D, frobeniusTransition_succ_apply, sq, Derivation.leibniz]
    have htwo : ((1 : ZMod 2) + 1) = 0 := by decide
    calc
      P • D (ZMod 2) (ZMod 2)[X] P + P • D (ZMod 2) (ZMod 2)[X] P
          = (1 + 1 : ZMod 2) • (P • D (ZMod 2) (ZMod 2)[X] P) := by
            rw [add_smul, one_smul]
      _ = 0 := by rw [htwo, zero_smul]
  | zero => rw [map_zero]
  | add ω₁ ω₂ _ _ ih₁ ih₂ => rw [map_add, ih₁, ih₂, add_zero]
  | smul a ω _ ih => rw [mapSemilinear_smul, ih, smul_zero]

/-- The bundled `(ZMod 2)`-linear differential transition map from stage `n` to stage `n + 1` in
the Frobenius perfection tower of `(ZMod 2)[X]` is the zero linear map. -/
theorem transitionMap_frobeniusTransition_succ (n : ℕ) :
    transitionMap (ZMod 2) (fun _ : ℕ ↦ (ZMod 2)[X]) frobeniusTransition n (n + 1)
      (Nat.le_succ n) = 0 := by
  apply LinearMap.ext
  intro ω
  rw [transitionMap_apply, mapSemilinear_frobeniusTransition_succ, LinearMap.zero_apply]

/-- The Frobenius perfection colimit `DirectLimit (fun _ : ℕ ↦ (ZMod 2)[X]) frobeniusTransition`
is a nontrivial commutative `(ZMod 2)`-algebra. -/
theorem nontrivial_directLimit_frobeniusTransition :
    Nontrivial (_root_.DirectLimit (fun _ : ℕ ↦ (ZMod 2)[X]) frobeniusTransition) :=
  inferInstance

/-- Despite every stage `Ω[(ZMod 2)[X]⁄ZMod 2]` being nontrivial, the Kähler differentials of the
Frobenius perfection colimit vanish identically. -/
theorem subsingleton_kaehler_frobeniusTransition :
    Subsingleton Ω[(_root_.DirectLimit (fun _ : ℕ ↦ (ZMod 2)[X]) frobeniusTransition)⁄ZMod 2] := by
  rw [subsingleton_directLimit_iff]
  intro n P
  refine ⟨n + 1, Nat.le_succ n, ?_⟩
  rw [← mapSemilinear_D, mapSemilinear_frobeniusTransition_succ]

/-- The Frobenius perfection colimit `DirectLimit (fun _ : ℕ ↦ (ZMod 2)[X]) frobeniusTransition`
is formally unramified over `ZMod 2`. -/
theorem formallyUnramified_frobeniusTransition :
    Algebra.FormallyUnramified (ZMod 2)
      (_root_.DirectLimit (fun _ : ℕ ↦ (ZMod 2)[X]) frobeniusTransition) :=
  ⟨subsingleton_kaehler_frobeniusTransition⟩

end WitnessFrobenius

end KaehlerDifferential.DirectLimit
