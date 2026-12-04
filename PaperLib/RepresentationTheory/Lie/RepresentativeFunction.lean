/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.Coalgebra.Duality
public import PaperLib.RepresentationTheory.Lie.HarishChandra
public import TauCeti.Algebra.Lie.Prod
public import TauCeti.Algebra.Lie.UniversalEnveloping.HopfAlgebra

import TauCeti.Algebra.Lie.OfAssociative
import TauCeti.Algebra.Lie.UniversalEnveloping.Augmentation.Basic
import TauCeti.Algebra.Lie.UniversalEnveloping.Dual
import TauCeti.Algebra.Lie.UniversalEnveloping.TensorProduct

/-!
# Enveloping Matrix Coefficients, Representative Functions, and Sweedler Duality

We link the Hopf algebra structure of `UniversalEnvelopingAlgebra R L` with Sweedler's finite dual
`Algebra.sweedlerFiniteDual K (UniversalEnvelopingAlgebra K L)` via enveloping matrix coefficients
of Lie modules, and deduce point separation of `UniversalEnvelopingAlgebra K L` by representative
functions for finite-dimensional Lie algebras from Harish-Chandra's theorem. All results in this
module are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main definitions

- `LieModule.envelopingMatrixCoeff`: the `R`-bilinear enveloping matrix coefficient map
  `(φ, v) ↦ (u ↦ φ (ρ_V(u)(v)))` from `Module.Dual R V × V` to
  `Module.Dual R (UniversalEnvelopingAlgebra R L)`.
- `UniversalEnvelopingAlgebra.IsRepresentativeFunction`: predicate identifying functionals on
  `UniversalEnvelopingAlgebra K L` arising as matrix coefficients of finite-dimensional
  representations.
- `UniversalEnvelopingAlgebra.representativeSubmodule`: the `K`-submodule of representative
  functions inside `Module.Dual K (UniversalEnvelopingAlgebra K L)`.

## Main results

- `LieModule.envelopingMatrixCoeff_congr`, `LieModule.envelopingMatrixCoeff_of_isTrivial`,
  `LieModule.envelopingMatrixCoeff_prod`, `LieModule.convMul_envelopingMatrixCoeff`,
  `LieModule.envelopingMatrixCoeff_comp_antipode`, `LieModule.dualLeftHit_envelopingMatrixCoeff`,
  `LieModule.dualRightHit_envelopingMatrixCoeff`: functoriality, Hopf-algebra operations, and
  left/right hit formulas on enveloping matrix coefficients.
- `UniversalEnvelopingAlgebra.envelopingMatrixCoeff_isRepresentativeFunction`,
  `UniversalEnvelopingAlgebra.isRepresentativeFunction_iff_exists_lieModule`,
  `UniversalEnvelopingAlgebra.isRepresentativeFunction_iff_mem_sweedlerFiniteDual`,
  `UniversalEnvelopingAlgebra.representativeSubmodule_eq_sweedlerFiniteDual`: exact equality
  between representative functions and Sweedler's finite dual `U(L)°`, together with Hopf
  subalgebra closure.
- `Algebra.iInf_ker_sweedlerFiniteDual`, `Algebra.forall_sweedlerFiniteDual_apply_eq_zero_iff`,
  `Algebra.eq_of_forall_sweedlerFiniteDual_apply_eq`,
  `UniversalEnvelopingAlgebra.iInf_ker_sweedlerFiniteDual`,
  `UniversalEnvelopingAlgebra.eq_of_forall_sweedlerFiniteDual_apply_eq`,
  `UniversalEnvelopingAlgebra.eq_of_forall_isRepresentativeFunction_apply_eq`: orthogonal
  characterization of the cofinite residual radical and point separation by representative functions
  when `L` is finite-dimensional.
- `LieAlgebra.AffineLine.exists_isRepresentativeFunction_ne_zero`,
  `LieAlgebra.AffineLine.exists_not_isRepresentativeFunction`: positive and negative nontriviality
  witnesses on `TauCeti.LieAlgebra.AffineLine ℚ`.

## References

- M. E. Sweedler, *Hopf Algebras*, Mathematics Lecture Note Series, W. A. Benjamin, Inc.,
  New York, 1969, Ch. VI.
- S. Montgomery, *Hopf Algebras and Their Actions on Rings*, CBMS Regional Conference Series in
  Mathematics 82, American Mathematical Society, Providence, RI, 1993, Ch. 9,
  ISBN 978-0-8218-0738-5, doi:10.1090/cbms/082.
- N. Bourbaki, *Lie Groups and Lie Algebras. Chapters 1–3*, Elements of Mathematics,
  Springer-Verlag, Berlin, 1998, Ch. I, §2, ISBN 3-540-64242-0, MR1728312.
- Harish-Chandra, *On representations of Lie algebras*, Ann. of Math. (2) **50** (1949),
  900–915.
- J. Dixmier, *Enveloping Algebras*, Graduate Studies in Mathematics 11, American Mathematical
  Society, Providence, RI, 1996, Ch. 2.

## Tags

universal enveloping algebra, matrix coefficient, representative function, Sweedler finite dual,
Harish-Chandra theorem
-/

public section

open scoped TensorProduct Coalgebra

/-! ### 1. Enveloping matrix coefficients and Hopf operations -/

namespace LieModule

section Basic

universe u v w
variable (R : Type u) (L : Type v) (V : Type w) [CommRing R] [LieRing L] [LieAlgebra R L]
  [AddCommGroup V] [Module R V] [LieRingModule L V] [LieModule R L V]

/-- The **enveloping matrix coefficient** pairing `(φ, v) ↦ (u ↦ φ (ρ_V(u)(v)))` for a Lie module
`V` over `(R, L)`, bundled as an `R`-bilinear map into `Module.Dual R (U(L))`. -/
noncomputable def envelopingMatrixCoeff :
    Module.Dual R V →ₗ[R] V →ₗ[R] Module.Dual R (UniversalEnvelopingAlgebra R L) where
  toFun φ :=
    { toFun := fun v ↦
        φ ∘ₗ (TauCeti.UniversalEnvelopingAlgebra.representation R L V).toLinearMap.flip v
      map_add' := fun _ _ ↦ LinearMap.ext fun _ ↦ by simp
      map_smul' := fun _ _ ↦ LinearMap.ext fun _ ↦ by simp }
  map_add' _ _ := LinearMap.ext fun _ ↦ LinearMap.ext fun _ ↦ rfl
  map_smul' _ _ := LinearMap.ext fun _ ↦ LinearMap.ext fun _ ↦ rfl

/-- Definitional unfolding of `LieModule.envelopingMatrixCoeff`. -/
theorem envelopingMatrixCoeff_def (φ : Module.Dual R V) (v : V) :
    envelopingMatrixCoeff R L V φ v =
      φ ∘ₗ (TauCeti.UniversalEnvelopingAlgebra.representation R L V).toLinearMap.flip v := (rfl)

variable {R L V}

/-- Pointwise evaluation of `LieModule.envelopingMatrixCoeff`. -/
@[simp, grind =] theorem envelopingMatrixCoeff_apply (φ : Module.Dual R V) (v : V)
    (u : UniversalEnvelopingAlgebra R L) :
    envelopingMatrixCoeff R L V φ v u =
      φ (TauCeti.UniversalEnvelopingAlgebra.representation R L V u v) := (rfl)

/-- Evaluating an enveloping matrix coefficient `c_{φ, v}^V` at `1` recovers `φ v`. -/
theorem envelopingMatrixCoeff_apply_one (φ : Module.Dual R V) (v : V) :
    envelopingMatrixCoeff R L V φ v 1 = φ v := by simp

/-- Evaluating an enveloping matrix coefficient `c_{φ, v}^V` on `ι R x` gives `φ ⁅x, v⁆`. -/
theorem envelopingMatrixCoeff_apply_ι (φ : Module.Dual R V) (v : V) (x : L) :
    envelopingMatrixCoeff R L V φ v (UniversalEnvelopingAlgebra.ι R x) = φ ⁅x, v⁆ := by
  rw [envelopingMatrixCoeff_apply, TauCeti.UniversalEnvelopingAlgebra.representation_ι_apply]

/-- Left hit action `a ⇀ c_{φ, v}^V` shifts the vector argument by `ρ_V(a)(v)`. -/
theorem dualLeftHit_envelopingMatrixCoeff (a : UniversalEnvelopingAlgebra R L)
    (φ : Module.Dual R V) (v : V) :
    Algebra.dualLeftHit R (UniversalEnvelopingAlgebra R L) a (envelopingMatrixCoeff R L V φ v) =
      envelopingMatrixCoeff R L V φ
        (TauCeti.UniversalEnvelopingAlgebra.representation R L V a v) :=
  LinearMap.ext fun _ ↦ by simp [map_mul]

/-- Right hit action on `c_{φ, v}^V` shifts `φ` by `ρ_{V*}(S(a))(φ)`. -/
theorem dualRightHit_envelopingMatrixCoeff (a : UniversalEnvelopingAlgebra R L)
    (φ : Module.Dual R V) (v : V) :
    Algebra.dualRightHit R (UniversalEnvelopingAlgebra R L) (MulOpposite.op a)
        (envelopingMatrixCoeff R L V φ v) =
      envelopingMatrixCoeff R L V
        (TauCeti.UniversalEnvelopingAlgebra.representation R L (Module.Dual R V)
          (HopfAlgebra.antipode R a) φ) v :=
  LinearMap.ext fun u ↦ by
    rw [Algebra.dualRightHit_apply_apply, envelopingMatrixCoeff_apply, envelopingMatrixCoeff_apply,
      UniversalEnvelopingAlgebra.representation_dual_apply,
      TauCeti.UniversalEnvelopingAlgebra.hopfAlgebraStructAntipode_eq_antipode,
      UniversalEnvelopingAlgebra.antipode_antipode, map_mul, mul_apply_eq_comp]

/-- Precomposing `c_{φ, v}^V` with `S` equals `c_{ev_v, φ}` on `Module.Dual R V`. -/
theorem envelopingMatrixCoeff_comp_antipode (φ : Module.Dual R V) (v : V) :
    (envelopingMatrixCoeff R L V φ v).comp (HopfAlgebra.antipode R) =
      envelopingMatrixCoeff R L (Module.Dual R V) (Module.Dual.eval R V v) φ :=
  LinearMap.ext fun _ ↦ by simp [UniversalEnvelopingAlgebra.representation_dual_apply]

end Basic

section TransportAndOperations

universe u v w w'
variable (R : Type u) (L : Type v) [CommRing R] [LieRing L] [LieAlgebra R L]

/-- Transporting `(φ, v)` along `e : V ≃ₗ⁅R,L⁆ W` preserves `envelopingMatrixCoeff`. -/
theorem envelopingMatrixCoeff_congr {V : Type w} {W : Type w'}
    [AddCommGroup V] [Module R V] [LieRingModule L V] [LieModule R L V]
    [AddCommGroup W] [Module R W] [LieRingModule L W] [LieModule R L W]
    (e : V ≃ₗ⁅R,L⁆ W) (φ : Module.Dual R V) (v : V) :
    envelopingMatrixCoeff R L W (φ ∘ₗ e.symm.toLinearMap) (e v) =
      envelopingMatrixCoeff R L V φ v :=
  LinearMap.ext fun u ↦ by
    have h := TauCeti.UniversalEnvelopingAlgebra.map_representation R L V W e.toLieModuleHom u v
    change e (TauCeti.UniversalEnvelopingAlgebra.representation R L V u v) =
      TauCeti.UniversalEnvelopingAlgebra.representation R L W u (e v) at h
    simp [← h]

/-- On a trivial Lie module `V`, `c_{φ, v}^V` equals `φ v • Coalgebra.counit`. -/
theorem envelopingMatrixCoeff_of_isTrivial (V : Type w)
    [AddCommGroup V] [Module R V] [LieRingModule L V] [LieModule R L V] [LieModule.IsTrivial L V]
    (φ : Module.Dual R V) (v : V) :
    envelopingMatrixCoeff R L V φ v = φ v • Coalgebra.counit := by
  have hrep (u : UniversalEnvelopingAlgebra R L) :=
    TauCeti.UniversalEnvelopingAlgebra.apply_eq_algebraMap_counit_of_ι_eq_zero
      (TauCeti.UniversalEnvelopingAlgebra.representation R L V) (fun x ↦
        LinearMap.ext fun w ↦ by
          rw [TauCeti.UniversalEnvelopingAlgebra.representation_ι_apply, trivial_lie_zero L V x w]
          rfl) u
  ext u
  rw [envelopingMatrixCoeff_apply, hrep u, Module.algebraMap_end_apply, map_smul,
    LinearMap.smul_apply, smul_eq_mul, smul_eq_mul, mul_comm]

/-- For the base ring `R` equipped with a trivial `L`-module structure, `c_{id, r}^R = r • ε`. -/
theorem envelopingMatrixCoeff_id_of_isTrivial
    [LieRingModule L R] [LieModule R L R] [LieModule.IsTrivial L R] (r : R) :
    envelopingMatrixCoeff R L R LinearMap.id r = r • Coalgebra.counit :=
  envelopingMatrixCoeff_of_isTrivial R L R LinearMap.id r

/-- At `r = 1` on a trivial `L`-module `R`, `c_{id, 1}^R` realizes the convolution unit. -/
theorem envelopingMatrixCoeff_id_one_of_isTrivial
    [LieRingModule L R] [LieModule R L R] [LieModule.IsTrivial L R] :
    envelopingMatrixCoeff R L R LinearMap.id 1 =
      (1 : WithConv (Module.Dual R (UniversalEnvelopingAlgebra R L))).ofConv := by
  rw [envelopingMatrixCoeff_id_of_isTrivial, one_smul]; ext u; simp [LinearMap.convOne_apply]

/-- Binary product sum formula on `V × W`. -/
theorem envelopingMatrixCoeff_prod (V : Type w) (W : Type w')
    [AddCommGroup V] [Module R V] [LieRingModule L V] [LieModule R L V]
    [AddCommGroup W] [Module R W] [LieRingModule L W] [LieModule R L W]
    (φ : Module.Dual R V) (ψ : Module.Dual R W) (v : V) (w : W) :
    envelopingMatrixCoeff R L (V × W)
        (φ.comp (LinearMap.fst R V W) + ψ.comp (LinearMap.snd R V W)) (v, w) =
      envelopingMatrixCoeff R L V φ v + envelopingMatrixCoeff R L W ψ w := by
  ext u
  have hfst := TauCeti.UniversalEnvelopingAlgebra.map_representation R L (V × W) V
    (TauCeti.LieModuleHom.fst R L V W) u (v, w)
  have hsnd := TauCeti.UniversalEnvelopingAlgebra.map_representation R L (V × W) W
    (TauCeti.LieModuleHom.snd R L V W) u (v, w)
  simp only [TauCeti.LieModuleHom.fst_apply, TauCeti.LieModuleHom.snd_apply] at hfst hsnd
  simp [envelopingMatrixCoeff_apply, hfst, hsnd]

/-- Convolution product formula on `V ⊗[R] W`:
`c_{φ, v}^V * c_{ψ, w}^W = c_{φ ⊗ ψ, v ⊗ w}^{V ⊗ W}`. -/
theorem convMul_envelopingMatrixCoeff (V : Type w) (W : Type w')
    [AddCommGroup V] [Module R V] [LieRingModule L V] [LieModule R L V]
    [AddCommGroup W] [Module R W] [LieRingModule L W] [LieModule R L W]
    (φ : Module.Dual R V) (ψ : Module.Dual R W) (v : V) (w : W) :
    (WithConv.toConv (envelopingMatrixCoeff R L V φ v) *
        WithConv.toConv (envelopingMatrixCoeff R L W ψ w)).ofConv =
      envelopingMatrixCoeff R L (V ⊗[R] W)
        (TensorProduct.dualDistrib R V W (φ ⊗ₜ[R] ψ)) (v ⊗ₜ[R] w) := by
  let _ := TauCeti.UniversalEnvelopingAlgebra.asModule R L V
  let _ := TauCeti.UniversalEnvelopingAlgebra.isScalarTower_asModule R L V
  let _ := TauCeti.UniversalEnvelopingAlgebra.asModule R L W
  let _ := TauCeti.UniversalEnvelopingAlgebra.isScalarTower_asModule R L W
  ext u
  rw [envelopingMatrixCoeff_apply,
    ← TauCeti.UniversalEnvelopingAlgebra.tensorAction_eq_representation R L V W,
    TauCeti.BialgebraModule.tensorAction_apply]
  change LinearMap.mul' R R
      (TensorProduct.map (envelopingMatrixCoeff R L V φ v) (envelopingMatrixCoeff R L W ψ w)
        (Coalgebra.comul (R := R) u)) =
    TensorProduct.dualDistrib R V W (φ ⊗ₜ[R] ψ)
      (TauCeti.BialgebraModule.tensorPairAction R V W (Coalgebra.comul (R := R) u) (v ⊗ₜ[R] w))
  generalize Coalgebra.comul (R := R) u = t
  induction t using TensorProduct.inductionOn with
  | tmul a b =>
    simp [TauCeti.BialgebraModule.tensorPairAction_tmul,
      TauCeti.UniversalEnvelopingAlgebra.asModule_smul_def]
  | add x y hx hy => simp [map_add, hx, hy]

/-- Pointwise evaluation of `LieModule.convMul_envelopingMatrixCoeff`. -/
theorem convMul_envelopingMatrixCoeff_apply (V : Type w) (W : Type w')
    [AddCommGroup V] [Module R V] [LieRingModule L V] [LieModule R L V]
    [AddCommGroup W] [Module R W] [LieRingModule L W] [LieModule R L W]
    (φ : Module.Dual R V) (ψ : Module.Dual R W) (v : V) (w : W)
    (u : UniversalEnvelopingAlgebra R L) :
    (WithConv.toConv (envelopingMatrixCoeff R L V φ v) *
        WithConv.toConv (envelopingMatrixCoeff R L W ψ w)) u =
      envelopingMatrixCoeff R L (V ⊗[R] W)
        (TensorProduct.dualDistrib R V W (φ ⊗ₜ[R] ψ)) (v ⊗ₜ[R] w) u :=
  DFunLike.congr_fun (convMul_envelopingMatrixCoeff R L V W φ ψ v w) u

end TransportAndOperations

end LieModule

/-! ### 2. Representative functions and Sweedler's finite dual -/

namespace UniversalEnvelopingAlgebra

section RepresentativeFunctions

attribute [local instance 100] LieRing.ofAssociativeRing
universe u v w
variable (K : Type u) (L : Type v) [Field K] [LieRing L] [LieAlgebra K L]

/-- A linear functional `f : Module.Dual K (UniversalEnvelopingAlgebra K L)` is a **representative
function** if it arises as a matrix coefficient of a representation of `L` on `Fin n → K`. -/
def IsRepresentativeFunction (f : Module.Dual K (UniversalEnvelopingAlgebra K L)) : Prop :=
  ∃ (n : ℕ) (σ : L →ₗ⁅K⁆ Module.End K (Fin n → K)) (φ : Module.Dual K (Fin n → K))
    (v : Fin n → K), ∀ u, f u = φ (UniversalEnvelopingAlgebra.lift K σ u v)

/-- Definitional unfolding of `UniversalEnvelopingAlgebra.IsRepresentativeFunction`. -/
theorem isRepresentativeFunction_def (f : Module.Dual K (UniversalEnvelopingAlgebra K L)) :
    IsRepresentativeFunction K L f =
      ∃ (n : ℕ) (σ : L →ₗ⁅K⁆ Module.End K (Fin n → K)) (φ : Module.Dual K (Fin n → K))
        (v : Fin n → K), ∀ u, f u = φ (UniversalEnvelopingAlgebra.lift K σ u v) := (rfl)

variable {K L}

/-- Equivalence characterization of `UniversalEnvelopingAlgebra.IsRepresentativeFunction`. -/
@[simp, grind =] theorem isRepresentativeFunction_iff
    {f : Module.Dual K (UniversalEnvelopingAlgebra K L)} :
    IsRepresentativeFunction K L f ↔
      ∃ (n : ℕ) (σ : L →ₗ⁅K⁆ Module.End K (Fin n → K)) (φ : Module.Dual K (Fin n → K))
        (v : Fin n → K), ∀ u, f u = φ (UniversalEnvelopingAlgebra.lift K σ u v) := Iff.rfl

/-- Bridge between `IsRepresentativeFunction` and `LieModule.envelopingMatrixCoeff` on
`Fin n → K`. -/
theorem isRepresentativeFunction_iff_exists_fin_lieModule
    {f : Module.Dual K (UniversalEnvelopingAlgebra K L)} :
    IsRepresentativeFunction K L f ↔
      ∃ (n : ℕ) (_ : LieRingModule L (Fin n → K)) (_ : LieModule K L (Fin n → K))
        (φ : Module.Dual K (Fin n → K)) (v : Fin n → K),
        f = LieModule.envelopingMatrixCoeff K L (Fin n → K) φ v := by
  constructor
  · rintro ⟨n, σ, φ, v, hf⟩
    let _ : LieRingModule L (Fin n → K) := LieRingModule.compLieHom (Fin n → K) σ
    let _ : LieModule K L (Fin n → K) := LieModule.compLieHom (Fin n → K) σ
    have htoEnd : LieModule.toEnd K L (Fin n → K) = σ :=
      LieHom.ext fun _ ↦ LinearMap.ext fun _ ↦ rfl
    refine ⟨n, inferInstance, inferInstance, φ, v, LinearMap.ext fun u ↦ ?_⟩
    rw [hf u, LieModule.envelopingMatrixCoeff_apply,
      TauCeti.UniversalEnvelopingAlgebra.representation_def, htoEnd]
  · rintro ⟨n, _, _, φ, v, rfl⟩
    exact ⟨n, LieModule.toEnd K L (Fin n → K), φ, v, fun u ↦ by
      rw [LieModule.envelopingMatrixCoeff_apply,
        TauCeti.UniversalEnvelopingAlgebra.representation_def]⟩

/-- Every enveloping matrix coefficient of a finite-dimensional Lie module `V` (in any universe `w`)
is a representative function on `UniversalEnvelopingAlgebra K L`. -/
theorem envelopingMatrixCoeff_isRepresentativeFunction (V : Type w)
    [AddCommGroup V] [Module K V] [FiniteDimensional K V] [LieRingModule L V] [LieModule K L V]
    (φ : Module.Dual K V) (v : V) :
    IsRepresentativeFunction K L (LieModule.envelopingMatrixCoeff K L V φ v) := by
  let n := Module.finrank K V
  let e : V ≃ₗ[K] (Fin n → K) := (Module.finBasis K V).equivFun
  let σ : L →ₗ⁅K⁆ Module.End K (Fin n → K) := e.lieConj.toLieHom.comp (LieModule.toEnd K L V)
  let _ : LieRingModule L (Fin n → K) := LieRingModule.compLieHom (Fin n → K) σ
  let _ : LieModule K L (Fin n → K) := LieModule.compLieHom (Fin n → K) σ
  let eL : V ≃ₗ⁅K,L⁆ (Fin n → K) :=
    { e with
      map_lie' := fun {x w} ↦ by change e ⁅x, w⁆ = σ x (e w); simp [σ, LinearEquiv.conj_apply] }
  rw [← LieModule.envelopingMatrixCoeff_congr K L eL φ v]
  exact isRepresentativeFunction_iff_exists_fin_lieModule.mpr
    ⟨n, inferInstance, inferInstance, φ ∘ₗ eL.symm.toLinearMap, eL v, rfl⟩

/-- Small-universe `LieModule` characterization of `IsRepresentativeFunction`. -/
theorem isRepresentativeFunction_iff_exists_lieModule
    {f : Module.Dual K (UniversalEnvelopingAlgebra K L)} :
    IsRepresentativeFunction K L f ↔
      ∃ (V : Type u) (_ : AddCommGroup V) (_ : Module K V) (_ : FiniteDimensional K V)
        (_ : LieRingModule L V) (_ : LieModule K L V) (φ : Module.Dual K V) (v : V),
        f = LieModule.envelopingMatrixCoeff K L V φ v :=
  ⟨fun hf ↦ let ⟨n, _, _, φ, v, h⟩ := isRepresentativeFunction_iff_exists_fin_lieModule.mp hf
    ⟨Fin n → K, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, φ, v, h⟩,
   fun ⟨V, _, _, _, _, _, φ, v, h⟩ ↦ h ▸ envelopingMatrixCoeff_isRepresentativeFunction V φ v⟩

/-- **Exact Sweedler finite-dual equality (`U(L)°`).** `f` is representative iff `f ∈ U(L)°`. -/
theorem isRepresentativeFunction_iff_mem_sweedlerFiniteDual
    {f : Module.Dual K (UniversalEnvelopingAlgebra K L)} :
    IsRepresentativeFunction K L f ↔
      f ∈ Algebra.sweedlerFiniteDual K (UniversalEnvelopingAlgebra K L) := by
  constructor
  · intro hf
    obtain ⟨n, _, _, φ, v, rfl⟩ := isRepresentativeFunction_iff_exists_fin_lieModule.mp hf
    exact (Algebra.mem_sweedlerFiniteDual K _).mpr
      ⟨LieModule.envelopingAnnihilator K L (Fin n → K), inferInstance, fun _ hu ↦ by
        rw [LinearMap.mem_ker, LieModule.envelopingMatrixCoeff_apply,
          LieModule.mem_envelopingAnnihilator.mp hu, LinearMap.zero_apply, map_zero], inferInstance⟩
  · intro hf
    obtain ⟨I, hI₂, hIf, hIfd⟩ := (Algebra.mem_sweedlerFiniteDual K _).mp hf
    have := hI₂; have : FiniteDimensional K (UniversalEnvelopingAlgebra K L ⧸ I) := hIfd
    let B := UniversalEnvelopingAlgebra K L ⧸ I
    let q : UniversalEnvelopingAlgebra K L →ₐ[K] B := Ideal.Quotient.mkₐ K I
    let σ : L →ₗ⁅K⁆ Module.End K B :=
      LieHom.leftRegularRep ((q : UniversalEnvelopingAlgebra K L →ₗ⁅K⁆ B).comp (ι K))
    have hlift : lift K σ = (Algebra.lmul K B).comp q := by ext x b; simp [σ]
    let _ : LieRingModule L B := LieRingModule.compLieHom B σ
    let _ : LieModule K L B := LieModule.compLieHom B σ
    have htoEnd : LieModule.toEnd K L B = σ := LieHom.ext fun _ ↦ LinearMap.ext fun _ ↦ rfl
    let ψ : Module.Dual K B :=
      ((I.restrictScalars K).liftQ f hIf).comp
        (Submodule.Quotient.restrictScalarsEquiv K I).symm.toLinearMap
    have hf_eq : f = LieModule.envelopingMatrixCoeff K L B ψ (1 : B) :=
      LinearMap.ext fun u ↦ by
        rw [LieModule.envelopingMatrixCoeff_apply,
          TauCeti.UniversalEnvelopingAlgebra.representation_def, htoEnd, hlift, AlgHom.comp_apply]
        have hmul : (Algebra.lmul K B) (q u) (1 : B) = q u := by simp
        rw [hmul]; rfl
    exact hf_eq ▸ envelopingMatrixCoeff_isRepresentativeFunction B ψ (1 : B)

namespace IsRepresentativeFunction

variable (K L) in
/-- The zero functional is a representative function. -/
theorem zero : IsRepresentativeFunction K L 0 :=
  isRepresentativeFunction_iff_mem_sweedlerFiniteDual.mpr (Submodule.zero_mem _)

variable (K L) in
/-- The bialgebra counit `Coalgebra.counit` is a representative function. -/
theorem counit : IsRepresentativeFunction K L Coalgebra.counit := by
  let _ : LieRingModule L K := LieRingModule.compLieHom K (0 : L →ₗ⁅K⁆ Module.End K K)
  let _ : LieModule K L K := LieModule.compLieHom K (0 : L →ₗ⁅K⁆ Module.End K K)
  have _ : LieModule.IsTrivial L K := ⟨fun _ _ ↦ rfl⟩
  have h := envelopingMatrixCoeff_isRepresentativeFunction (L := L) K LinearMap.id (1 : K)
  rwa [LieModule.envelopingMatrixCoeff_id_of_isTrivial K L (1 : K), one_smul] at h

variable (K L) in
/-- The convolution unit `(1 : WithConv (Module.Dual K (U(L)))).ofConv` is representative. -/
theorem convOne :
    IsRepresentativeFunction K L
      (1 : WithConv (Module.Dual K (UniversalEnvelopingAlgebra K L))).ofConv := by
  rw [show (1 : WithConv (Module.Dual K (UniversalEnvelopingAlgebra K L))).ofConv = Coalgebra.counit
    from LinearMap.ext fun _ ↦ by simp [LinearMap.convOne_apply]]
  exact counit K L

/-- Representative functions are closed under addition (realized on `V × W`). -/
theorem add {f g : Module.Dual K (UniversalEnvelopingAlgebra K L)}
    (hf : IsRepresentativeFunction K L f) (hg : IsRepresentativeFunction K L g) :
    IsRepresentativeFunction K L (f + g) := by
  obtain ⟨m, _, _, φ, v, rfl⟩ := isRepresentativeFunction_iff_exists_fin_lieModule.mp hf
  obtain ⟨n, _, _, ψ, w, rfl⟩ := isRepresentativeFunction_iff_exists_fin_lieModule.mp hg
  rw [← LieModule.envelopingMatrixCoeff_prod K L (Fin m → K) (Fin n → K) φ ψ v w]
  exact envelopingMatrixCoeff_isRepresentativeFunction ((Fin m → K) × (Fin n → K)) _ (v, w)

/-- Representative functions are closed under scalar multiplication. -/
theorem smul (c : K) {f : Module.Dual K (UniversalEnvelopingAlgebra K L)}
    (hf : IsRepresentativeFunction K L f) : IsRepresentativeFunction K L (c • f) :=
  isRepresentativeFunction_iff_mem_sweedlerFiniteDual.mpr
    (Submodule.smul_mem _ c (isRepresentativeFunction_iff_mem_sweedlerFiniteDual.mp hf))

/-- Representative functions are closed under negation. -/
theorem neg {f : Module.Dual K (UniversalEnvelopingAlgebra K L)}
    (hf : IsRepresentativeFunction K L f) : IsRepresentativeFunction K L (-f) :=
  isRepresentativeFunction_iff_mem_sweedlerFiniteDual.mpr
    (Submodule.neg_mem _ (isRepresentativeFunction_iff_mem_sweedlerFiniteDual.mp hf))

/-- Representative functions are closed under subtraction. -/
theorem sub {f g : Module.Dual K (UniversalEnvelopingAlgebra K L)}
    (hf : IsRepresentativeFunction K L f) (hg : IsRepresentativeFunction K L g) :
    IsRepresentativeFunction K L (f - g) :=
  isRepresentativeFunction_iff_mem_sweedlerFiniteDual.mpr
    (Submodule.sub_mem _ (isRepresentativeFunction_iff_mem_sweedlerFiniteDual.mp hf)
      (isRepresentativeFunction_iff_mem_sweedlerFiniteDual.mp hg))

/-- Representative functions are closed under convolution multiplication
(realized on `V ⊗[K] W`). -/
theorem convMul {f g : Module.Dual K (UniversalEnvelopingAlgebra K L)}
    (hf : IsRepresentativeFunction K L f) (hg : IsRepresentativeFunction K L g) :
    IsRepresentativeFunction K L (WithConv.toConv f * WithConv.toConv g).ofConv := by
  obtain ⟨m, _, _, φ, v, rfl⟩ := isRepresentativeFunction_iff_exists_fin_lieModule.mp hf
  obtain ⟨n, _, _, ψ, w, rfl⟩ := isRepresentativeFunction_iff_exists_fin_lieModule.mp hg
  rw [LieModule.convMul_envelopingMatrixCoeff K L (Fin m → K) (Fin n → K) φ ψ v w]
  exact envelopingMatrixCoeff_isRepresentativeFunction ((Fin m → K) ⊗[K] (Fin n → K)) _ _

/-- Representative functions are closed under precomposition with `HopfAlgebra.antipode K`. -/
theorem comp_antipode {f : Module.Dual K (UniversalEnvelopingAlgebra K L)}
    (hf : IsRepresentativeFunction K L f) :
    IsRepresentativeFunction K L (f.comp (HopfAlgebra.antipode K)) := by
  obtain ⟨n, _, _, φ, v, rfl⟩ := isRepresentativeFunction_iff_exists_fin_lieModule.mp hf
  rw [LieModule.envelopingMatrixCoeff_comp_antipode]
  exact envelopingMatrixCoeff_isRepresentativeFunction (Module.Dual K (Fin n → K)) _ _

/-- Representative functions are closed under `Algebra.dualLeftHit`. -/
theorem dualLeftHit (a : UniversalEnvelopingAlgebra K L)
    {f : Module.Dual K (UniversalEnvelopingAlgebra K L)} (hf : IsRepresentativeFunction K L f) :
    IsRepresentativeFunction K L (Algebra.dualLeftHit K (UniversalEnvelopingAlgebra K L) a f) :=
  isRepresentativeFunction_iff_mem_sweedlerFiniteDual.mpr
    (Algebra.dualLeftHit_mem_sweedlerFiniteDual a
      (isRepresentativeFunction_iff_mem_sweedlerFiniteDual.mp hf))

/-- Representative functions are closed under `Algebra.dualRightHit`. -/
theorem dualRightHit (u : (UniversalEnvelopingAlgebra K L)ᵐᵒᵖ)
    {f : Module.Dual K (UniversalEnvelopingAlgebra K L)} (hf : IsRepresentativeFunction K L f) :
    IsRepresentativeFunction K L (Algebra.dualRightHit K (UniversalEnvelopingAlgebra K L) u f) :=
  isRepresentativeFunction_iff_mem_sweedlerFiniteDual.mpr
    (Algebra.dualRightHit_mem_sweedlerFiniteDual u
      (isRepresentativeFunction_iff_mem_sweedlerFiniteDual.mp hf))

end IsRepresentativeFunction

variable (K L) in
/-- The `K`-submodule of representative functions inside
`Module.Dual K (UniversalEnvelopingAlgebra K L)`. -/
def representativeSubmodule : Submodule K (Module.Dual K (UniversalEnvelopingAlgebra K L)) where
  carrier := {f | IsRepresentativeFunction K L f}
  zero_mem' := IsRepresentativeFunction.zero K L
  add_mem' hf hg := hf.add hg
  smul_mem' c _ hf := hf.smul c

/-- Definitional carrier of `UniversalEnvelopingAlgebra.representativeSubmodule`. -/
theorem representativeSubmodule_def :
    (representativeSubmodule K L : Set (Module.Dual K (UniversalEnvelopingAlgebra K L))) =
      {f | IsRepresentativeFunction K L f} := (rfl)

/-- Membership criterion for `UniversalEnvelopingAlgebra.representativeSubmodule`. -/
@[simp, grind =] theorem mem_representativeSubmodule
    {f : Module.Dual K (UniversalEnvelopingAlgebra K L)} :
    f ∈ representativeSubmodule K L ↔ IsRepresentativeFunction K L f := Iff.rfl

variable (K L) in
/-- Submodule identity `representativeSubmodule K L = sweedlerFiniteDual K (U(L))`. -/
theorem representativeSubmodule_eq_sweedlerFiniteDual :
    representativeSubmodule K L =
      Algebra.sweedlerFiniteDual K (UniversalEnvelopingAlgebra K L) :=
  Submodule.ext fun _ ↦ isRepresentativeFunction_iff_mem_sweedlerFiniteDual

variable (K L) in
/-- `Coalgebra.counit` belongs to
`Algebra.sweedlerFiniteDual K (UniversalEnvelopingAlgebra K L)`. -/
theorem counit_mem_sweedlerFiniteDual :
    Coalgebra.counit ∈ Algebra.sweedlerFiniteDual K (UniversalEnvelopingAlgebra K L) :=
  isRepresentativeFunction_iff_mem_sweedlerFiniteDual.mp (IsRepresentativeFunction.counit K L)

variable (K L) in
/-- The convolution unit belongs to `Algebra.sweedlerFiniteDual K (U(L))`. -/
theorem convOne_mem_sweedlerFiniteDual :
    (1 : WithConv (Module.Dual K (UniversalEnvelopingAlgebra K L))).ofConv ∈
      Algebra.sweedlerFiniteDual K (UniversalEnvelopingAlgebra K L) :=
  isRepresentativeFunction_iff_mem_sweedlerFiniteDual.mp (IsRepresentativeFunction.convOne K L)

/-- `Algebra.sweedlerFiniteDual K (UniversalEnvelopingAlgebra K L)` is closed under convolution. -/
theorem convMul_mem_sweedlerFiniteDual
    {f g : Module.Dual K (UniversalEnvelopingAlgebra K L)}
    (hf : f ∈ Algebra.sweedlerFiniteDual K (UniversalEnvelopingAlgebra K L))
    (hg : g ∈ Algebra.sweedlerFiniteDual K (UniversalEnvelopingAlgebra K L)) :
    (WithConv.toConv f * WithConv.toConv g).ofConv ∈
      Algebra.sweedlerFiniteDual K (UniversalEnvelopingAlgebra K L) :=
  isRepresentativeFunction_iff_mem_sweedlerFiniteDual.mp
    ((isRepresentativeFunction_iff_mem_sweedlerFiniteDual.mpr hf).convMul
      (isRepresentativeFunction_iff_mem_sweedlerFiniteDual.mpr hg))

/-- `Algebra.sweedlerFiniteDual K (UniversalEnvelopingAlgebra K L)` is closed under precomposition
with `HopfAlgebra.antipode K`. -/
theorem comp_antipode_mem_sweedlerFiniteDual
    {f : Module.Dual K (UniversalEnvelopingAlgebra K L)}
    (hf : f ∈ Algebra.sweedlerFiniteDual K (UniversalEnvelopingAlgebra K L)) :
    f.comp (HopfAlgebra.antipode K) ∈
      Algebra.sweedlerFiniteDual K (UniversalEnvelopingAlgebra K L) :=
  isRepresentativeFunction_iff_mem_sweedlerFiniteDual.mp
    (isRepresentativeFunction_iff_mem_sweedlerFiniteDual.mpr hf).comp_antipode

end RepresentativeFunctions

end UniversalEnvelopingAlgebra

/-! ### 3. Cofinite residual duality and Harish-Chandra point separation -/

namespace Algebra

section CofiniteResidualDuality

universe u v
variable (K : Type u) (A : Type v) [Field K] [Ring A] [Algebra K A]

variable {K A} in
/-- `a : A` is annihilated by every `f ∈ sweedlerFiniteDual K A` iff `a ∈ cofiniteResidualIdeal`. -/
theorem forall_sweedlerFiniteDual_apply_eq_zero_iff {a : A} :
    (∀ f ∈ sweedlerFiniteDual K A, f a = 0) ↔ a ∈ cofiniteResidualIdeal K A := by
  constructor
  · intro ha
    rw [mem_cofiniteResidualIdeal]; intro I hI₂ hIfd
    have := hI₂; have : FiniteDimensional K (A ⧸ I) := hIfd
    by_contra haI
    have hmk : Ideal.Quotient.mk I a ≠ 0 := (Ideal.Quotient.eq_zero_iff_mem).not.mpr haI
    let b := Module.finBasis K (A ⧸ I)
    have hex : ∃ i, b.coord i (Ideal.Quotient.mk I a) ≠ 0 := by
      by_contra h0; push Not at h0
      exact hmk (b.repr.injective (by ext i; simpa using h0 i))
    obtain ⟨i, hi⟩ := hex
    let f : Module.Dual K A := (b.coord i).comp (Ideal.Quotient.mkₐ K I).toLinearMap
    have hf : f ∈ sweedlerFiniteDual K A :=
      (mem_sweedlerFiniteDual K A).mpr ⟨I, hI₂, fun x hx ↦ LinearMap.mem_ker.mpr <| by
        change b.coord i (Ideal.Quotient.mk I x) = 0
        rw [Ideal.Quotient.eq_zero_iff_mem.mpr hx, map_zero], hIfd⟩
    exact hi (ha f hf)
  · intro ha f hf
    obtain ⟨I, hI₂, hIf, hIfd⟩ := (mem_sweedlerFiniteDual K A).mp hf
    exact LinearMap.mem_ker.mp (hIf (mem_cofiniteResidualIdeal.mp ha I hI₂ hIfd))

/-- The intersection of kernels of `sweedlerFiniteDual K A` equals `cofiniteResidualIdeal K A`. -/
theorem iInf_ker_sweedlerFiniteDual :
    (⨅ f ∈ sweedlerFiniteDual K A, LinearMap.ker f) =
      (cofiniteResidualIdeal K A).restrictScalars K := by
  ext a
  simp only [Submodule.mem_iInf, LinearMap.mem_ker, Submodule.restrictScalars_mem]
  exact forall_sweedlerFiniteDual_apply_eq_zero_iff

variable {K A} in
/-- In a residually finite-dimensional `K`-algebra `A`, `sweedlerFiniteDual K A` separates
points. -/
theorem eq_of_forall_sweedlerFiniteDual_apply_eq [IsResiduallyFiniteDim K A] {a₁ a₂ : A}
    (h : ∀ f ∈ sweedlerFiniteDual K A, f a₁ = f a₂) : a₁ = a₂ := by
  have h0 : ∀ f ∈ sweedlerFiniteDual K A, f (a₁ - a₂) = 0 := fun f hf ↦ by
    rw [map_sub, sub_eq_zero, h f hf]
  have hmem := forall_sweedlerFiniteDual_apply_eq_zero_iff.mp h0
  rw [IsResiduallyFiniteDim.cofiniteResidualIdeal_eq_bot, Submodule.mem_bot] at hmem
  exact sub_eq_zero.mp hmem

end CofiniteResidualDuality

end Algebra

namespace UniversalEnvelopingAlgebra

section Separation

universe u v
variable (K : Type u) (L : Type v) [Field K] [LieRing L] [LieAlgebra K L]

/-- The intersection of kernels of `U(L)°` equals the cofinite residual radical of `U(L)`. -/
theorem iInf_ker_sweedlerFiniteDual :
    (⨅ f ∈ Algebra.sweedlerFiniteDual K (UniversalEnvelopingAlgebra K L), LinearMap.ker f) =
      (Algebra.cofiniteResidualIdeal K (UniversalEnvelopingAlgebra K L)).restrictScalars K :=
  Algebra.iInf_ker_sweedlerFiniteDual K (UniversalEnvelopingAlgebra K L)

variable {K L}

/-- `u : U(L)` is annihilated by all of `U(L)°` iff `u ∈ cofiniteResidualIdeal K (U(L))`. -/
theorem forall_sweedlerFiniteDual_apply_eq_zero_iff {u : UniversalEnvelopingAlgebra K L} :
    (∀ f ∈ Algebra.sweedlerFiniteDual K (UniversalEnvelopingAlgebra K L), f u = 0) ↔
      u ∈ Algebra.cofiniteResidualIdeal K (UniversalEnvelopingAlgebra K L) :=
  Algebra.forall_sweedlerFiniteDual_apply_eq_zero_iff

/-- `u : U(L)` is annihilated by every representative function iff `u ∈ cofiniteResidualIdeal`. -/
theorem forall_isRepresentativeFunction_apply_eq_zero_iff {u : UniversalEnvelopingAlgebra K L} :
    (∀ f, IsRepresentativeFunction K L f → f u = 0) ↔
      u ∈ Algebra.cofiniteResidualIdeal K (UniversalEnvelopingAlgebra K L) := by
  simp_rw [isRepresentativeFunction_iff_mem_sweedlerFiniteDual]
  exact Algebra.forall_sweedlerFiniteDual_apply_eq_zero_iff

/-- **Harish-Chandra point separation by `U(L)°`.** -/
theorem eq_of_forall_sweedlerFiniteDual_apply_eq [FiniteDimensional K L]
    {u₁ u₂ : UniversalEnvelopingAlgebra K L}
    (h : ∀ f ∈ Algebra.sweedlerFiniteDual K (UniversalEnvelopingAlgebra K L), f u₁ = f u₂) :
    u₁ = u₂ := Algebra.eq_of_forall_sweedlerFiniteDual_apply_eq h

/-- **Harish-Chandra point separation by representative functions.** -/
theorem eq_of_forall_isRepresentativeFunction_apply_eq [FiniteDimensional K L]
    {u₁ u₂ : UniversalEnvelopingAlgebra K L}
    (h : ∀ f, IsRepresentativeFunction K L f → f u₁ = f u₂) : u₁ = u₂ :=
  eq_of_forall_sweedlerFiniteDual_apply_eq fun f hf ↦
    h f (isRepresentativeFunction_iff_mem_sweedlerFiniteDual.mpr hf)

end Separation

end UniversalEnvelopingAlgebra

/-! ### 4. Nontriviality witnesses on the affine Lie algebra -/

namespace LieAlgebra.AffineLine

/-- Positive `[Nontrivial]` witness for `IsRepresentativeFunction` on
`TauCeti.LieAlgebra.AffineLine ℚ`. -/
theorem exists_isRepresentativeFunction_ne_zero :
    ∃ f : Module.Dual ℚ (UniversalEnvelopingAlgebra ℚ (TauCeti.LieAlgebra.AffineLine ℚ)),
      UniversalEnvelopingAlgebra.IsRepresentativeFunction ℚ (TauCeti.LieAlgebra.AffineLine ℚ) f ∧
        f ≠ 0 := by
  refine ⟨LieModule.envelopingMatrixCoeff ℚ (TauCeti.LieAlgebra.AffineLine ℚ)
      (TauCeti.LieAlgebra.AffineLine ℚ) (LinearMap.snd ℚ ℚ ℚ)
      (TauCeti.LieAlgebra.AffineLine.dilation ℚ),
    UniversalEnvelopingAlgebra.envelopingMatrixCoeff_isRepresentativeFunction
      (TauCeti.LieAlgebra.AffineLine ℚ) (LinearMap.snd ℚ ℚ ℚ)
      (TauCeti.LieAlgebra.AffineLine.dilation ℚ), fun h ↦ ?_⟩
  have h1 := DFunLike.congr_fun h
    (UniversalEnvelopingAlgebra.ι ℚ (TauCeti.LieAlgebra.AffineLine.translation ℚ))
  rw [LieModule.envelopingMatrixCoeff_apply_ι, LinearMap.zero_apply, LinearMap.snd_apply,
    TauCeti.LieAlgebra.AffineLine.snd_lie] at h1
  norm_num [TauCeti.LieAlgebra.AffineLine.fst_translation,
    TauCeti.LieAlgebra.AffineLine.snd_translation, TauCeti.LieAlgebra.AffineLine.fst_dilation,
    TauCeti.LieAlgebra.AffineLine.snd_dilation] at h1

section NegativeWitness

attribute [local instance 100] LieRing.ofAssociativeRing

private noncomputable def dilationPolyLieHom :
    TauCeti.LieAlgebra.AffineLine ℚ →ₗ⁅ℚ⁆ Polynomial ℚ where
  toFun u := u.1 • Polynomial.X
  map_add' u v := add_smul u.1 v.1 Polynomial.X
  map_smul' c u := mul_smul c u.1 Polynomial.X
  map_lie' {u v} := by simp [LieRing.of_associative_ring_bracket, mul_comm]

@[simp] private lemma dilationPolyLieHom_apply (u : TauCeti.LieAlgebra.AffineLine ℚ) :
    dilationPolyLieHom u = u.1 • Polynomial.X := rfl

/-- Negative `[Nontrivial]` witness for `IsRepresentativeFunction` on
`TauCeti.LieAlgebra.AffineLine ℚ`. -/
theorem exists_not_isRepresentativeFunction :
    ∃ f : Module.Dual ℚ (UniversalEnvelopingAlgebra ℚ (TauCeti.LieAlgebra.AffineLine ℚ)),
      ¬ UniversalEnvelopingAlgebra.IsRepresentativeFunction ℚ
          (TauCeti.LieAlgebra.AffineLine ℚ) f := by
  let Φ := UniversalEnvelopingAlgebra.lift ℚ dilationPolyLieHom
  let F : Module.Dual ℚ (UniversalEnvelopingAlgebra ℚ (TauCeti.LieAlgebra.AffineLine ℚ)) :=
    Algebra.lacunaryPolyFunctional ∘ₗ Φ.toLinearMap
  refine ⟨F, fun h ↦ ?_⟩
  have : FiniteDimensional ℚ (Algebra.leftHitCyclicSubmodule ℚ _ F) :=
    (Algebra.mem_sweedlerFiniteDual_iff_finiteDimensional_leftHitCyclicSubmodule ℚ _ F).mp
      (UniversalEnvelopingAlgebra.isRepresentativeFunction_iff_mem_sweedlerFiniteDual.mp h)
  have hsurj : Function.Surjective Φ := fun P ↦
    ⟨Polynomial.aeval (UniversalEnvelopingAlgebra.ι ℚ
        (TauCeti.LieAlgebra.AffineLine.dilation ℚ)) P, by
      have hext : Φ.comp (Polynomial.aeval (UniversalEnvelopingAlgebra.ι ℚ
            (TauCeti.LieAlgebra.AffineLine.dilation ℚ))) =
          AlgHom.id ℚ (Polynomial ℚ) := Polynomial.algHom_ext (by simp [Φ])
      exact DFunLike.congr_fun hext P⟩
  have hinj : Function.Injective Φ.toLinearMap.dualMap :=
    LinearMap.dualMap_injective_of_surjective hsurj
  have hmap : (Algebra.leftHitCyclicSubmodule ℚ (Polynomial ℚ) Algebra.lacunaryPolyFunctional).map
      Φ.toLinearMap.dualMap ≤ Algebra.leftHitCyclicSubmodule ℚ _ F := by
    rintro _ ⟨h', hh', rfl⟩
    obtain ⟨P, rfl⟩ := (Algebra.mem_leftHitCyclicSubmodule ℚ (Polynomial ℚ)).mp hh'
    obtain ⟨u, rfl⟩ := hsurj P
    exact (Algebra.mem_leftHitCyclicSubmodule ℚ _).mpr ⟨u, LinearMap.ext fun _ ↦ by
      simp [F, map_mul]⟩
  have : FiniteDimensional ℚ ((Algebra.leftHitCyclicSubmodule ℚ (Polynomial ℚ)
      Algebra.lacunaryPolyFunctional).map Φ.toLinearMap.dualMap) :=
    Submodule.finiteDimensional_of_le hmap
  exact Algebra.lacunaryPolyFunctional_notMem_sweedlerFiniteDual
    ((Algebra.mem_sweedlerFiniteDual_iff_finiteDimensional_leftHitCyclicSubmodule ℚ _ _).mpr
      (Module.Finite.equiv (Submodule.equivMapOfInjective Φ.toLinearMap.dualMap hinj _).symm))

end NegativeWitness

end LieAlgebra.AffineLine

end
