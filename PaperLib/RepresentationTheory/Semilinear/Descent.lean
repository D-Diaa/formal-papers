module

public import PaperLib.RepresentationTheory.Semilinear.Schur
public import Mathlib.RingTheory.IsGaloisGroup.Defs

import Mathlib.RingTheory.Flat.Basic
import TauCeti.FieldTheory.Galois.Complex
import TauCeti.RepresentationTheory.GaloisDescent.Injective
import TauCeti.RepresentationTheory.GaloisDescent.Range
import TauCeti.RepresentationTheory.GaloisDescent.Span

/-!
# Hilbert–Speiser Galois Descent Equivalence

Let `G` be a finite Galois group for a field extension `L / k` (`[IsGaloisGroup G k L] [Finite G]`).
Unlike ordinary modular representations over a field of characteristic dividing `|G|`, every
`L`-semilinear representation `ρ : Representation k G V` on a `(k, L)`-scalar-tower vector space
`V`—with no finite-dimensionality assumption on `V` and no characteristic restriction on `k`—is
canonically isomorphic to the scalar extension `L ⊗[k] V^G` of its `k`-subspace of `G`-invariants.

Building on `PaperLib.RepresentationTheory.Semilinear.Schur` and the characteristic-free Galois
descent foundations in `TauCeti.RepresentationTheory.GaloisDescent`, this module establishes the
full Hilbert–Speiser descent equivalence:

1. **Essential surjectivity (counit) and unit equivalences**:
   - `Representation.galoisDescentEquiv`: the canonical `L`-linear multiplication map
     `L ⊗[k] ρ.invariants →ₗ[L] V` (`a ⊗ₜ v ↦ a • v`) is a bundled `SemilinearEquiv` onto `ρ`.
   - `Representation.scalarExtensionInvariantsEquiv`: for any `k`-vector space `W`, `w ↦ 1 ⊗ₜ w`
     defines a `k`-linear isomorphism `W ≃ₗ[k] (scalarExtension k G L W).invariants`.
2. **Basis transport and dimension preservation**:
   - `Representation.basisOfInvariants`: transports any `k`-basis of `ρ.invariants` to an `L`-basis
     of `V` of the exact same index type.
   - `Module.rank L V = Module.rank k ρ.invariants` as cardinals across arbitrary scalar universes,
     `FiniteDimensional L V ↔ FiniteDimensional k ρ.invariants`, and
     `Module.finrank L V = Module.finrank k ρ.invariants` unconditionally.
3. **Full faithfulness on intertwiners**:
   - `Representation.galoisIntertwiningEquiv`: restriction to `G`-invariant vectors yields a
     `k`-linear isomorphism
     `semilinearIntertwiningSubmodule k L ρ₁ ρ₂ ≃ₗ[k] (ρ₁.invariants →ₗ[k] ρ₂.invariants)`.
   - `Representation.semilinearEquivOfInvariantsEquiv`: promotes any `k`-linear isomorphism on
     invariants to an `L`-semilinear equivalence.
4. **Subspace lattice equivalence and characteristic-free splitting**:
   - `Representation.galoisSubmoduleOrderIso`: mutually inverse order isomorphisms `U ↦ U ∩ V^G`
     and `W ↦ L · W` between `G`-stable `L`-subspaces of `V` and `k`-subspaces of `ρ.invariants`.
   - `Representation.exists_isSemilinearSubmodule_isCompl_of_isGaloisGroup`: characteristic-free
     semilinear Maschke complementation under Galois descent.

## Main declarations

* `Representation.galoisDescentMap`, `Representation.galoisDescentEquiv`: canonical counit
  `L`-semilinear isomorphism `L ⊗[k] ρ.invariants ≃ V`.
* `Representation.scalarExtensionInvariantsMap`, `Representation.scalarExtensionInvariantsEquiv`:
  unit `k`-linear isomorphism `W ≃ₗ[k] (scalarExtension k G L W).invariants`.
* `Representation.basisOfInvariants`, `Representation.rank_eq_rank_invariants`,
  `Representation.lift_rank_eq_lift_rank_invariants`,
  `Representation.finiteDimensional_iff_invariants`,
  `Representation.finrank_eq_finrank_invariants`: basis transport and dimension preservation under
  Galois descent.
* `Representation.galoisIntertwiningRestrict`, `Representation.galoisIntertwiningLift`,
  `Representation.galoisIntertwiningEquiv`, `Representation.semilinearEquivOfInvariantsEquiv`:
  full faithfulness `Hom_{L, G}(V₁, V₂) ≃ₗ[k] Hom_k(V₁^G, V₂^G)`.
* `Representation.galoisSubmoduleToInvariants`, `Representation.galoisSubmoduleOfInvariants`,
  `Representation.galoisSubmoduleOrderIso`,
  `Representation.exists_isSemilinearSubmodule_isCompl_of_isGaloisGroup`: lattice equivalence on
  `G`-stable `L`-subspaces and characteristic-free direct-sum complementation.
-/

public section

open scoped TensorProduct

namespace Representation

/-! ### 1. Hilbert–Speiser descent: counit and unit equivalences -/

section GaloisDescentMap

variable {k G V : Type*} (L : Type*) [CommRing k] [CommRing L] [Algebra k L] [Group G]
  [AddCommGroup V] [Module k V] [Module L V] [IsScalarTower k L V]

/-- The canonical `L`-linear Galois descent (counit) map `L ⊗[k] ρ.invariants →ₗ[L] V` induced by
scalar multiplication `a ⊗ₜ v ↦ a • (v : V)`. -/
noncomputable def galoisDescentMap (ρ : Representation k G V) : L ⊗[k] ρ.invariants →ₗ[L] V :=
  ρ.invariants.subtype.liftBaseChange L

/-- Definitional expansion of `Representation.galoisDescentMap`. -/
theorem galoisDescentMap_def (ρ : Representation k G V) :
    ρ.galoisDescentMap L = ρ.invariants.subtype.liftBaseChange L :=
  (rfl)

/-- Action of `Representation.galoisDescentMap` on pure tensors `a ⊗ₜ[k] v`. -/
@[simp, grind =]
theorem galoisDescentMap_tmul (ρ : Representation k G V) (a : L) (v : ρ.invariants) :
    ρ.galoisDescentMap L (a ⊗ₜ[k] v) = a • (v : V) :=
  LinearMap.liftBaseChange_tmul L ρ.invariants.subtype a v

/-- For any `L`-semilinear representation `ρ`, `ρ.galoisDescentMap L` intertwines
`scalarExtension k G L ρ.invariants` and `ρ`. -/
theorem isSemilinearIntertwining_galoisDescentMap [MulSemiringAction G L] [SMulCommClass G k L]
    (ρ : Representation k G V) [IsSemilinear L ρ] :
    IsSemilinearIntertwining (scalarExtension k G L ρ.invariants) ρ (ρ.galoisDescentMap L) := by
  rw [isSemilinearIntertwining_iff]
  intro g x
  induction x using _root_.TensorProduct.inductionOn with
  | tmul a v =>
    rw [scalarExtension_tmul, galoisDescentMap_tmul, galoisDescentMap_tmul,
      IsSemilinear.apply_smul, (ρ.mem_invariants v.1).mp v.2 g]
  | add x y hx hy => simp [hx, hy]

end GaloisDescentMap

section GaloisDescentSurjective

variable {k G V : Type*} (L : Type*) [CommRing k] [Group G] [Field L]
  [MulSemiringAction G L] [FaithfulSMul G L] [Finite G]
  [AddCommGroup V] [Module k V] [Module L V]

/-- When a finite group `G` acts faithfully on a field `L`, the `G`-invariant vectors of any
`L`-semilinear representation `ρ` span `V` over `L`. -/
theorem span_invariants_eq_top (ρ : Representation k G V) [IsSemilinear L ρ] :
    Submodule.span L (ρ.invariants : Set V) = ⊤ :=
  TauCeti.GaloisDescent.span_invariants_eq_top IsSemilinear.apply_smul

/-- When a finite group `G` acts faithfully on a field `L`, the counit map `ρ.galoisDescentMap L`
of any `L`-semilinear representation `ρ` is surjective. -/
theorem galoisDescentMap_surjective [Algebra k L] [IsScalarTower k L V]
    (ρ : Representation k G V) [IsSemilinear L ρ] :
    Function.Surjective (ρ.galoisDescentMap L) := by
  rw [← LinearMap.range_eq_top, galoisDescentMap_def, LinearMap.range_liftBaseChange,
    Submodule.range_subtype]
  exact ρ.span_invariants_eq_top L

end GaloisDescentSurjective

section GaloisDescentEquiv

variable {k G V : Type*} (L : Type*) [Field k] [Group G] [Field L] [Algebra k L]
  [MulSemiringAction G L] [IsGaloisGroup G k L] [Finite G]
  [AddCommGroup V] [Module k V] [Module L V] [IsScalarTower k L V]

/-- When `G` is a finite Galois group for `L / k`, the counit map `ρ.galoisDescentMap L` is
injective. -/
theorem galoisDescentMap_injective (ρ : Representation k G V) [IsSemilinear L ρ] :
    Function.Injective (ρ.galoisDescentMap L) := by
  rw [galoisDescentMap_def]
  refine TauCeti.GaloisDescent.liftBaseChange_injective_of_invariant (ρ := ρ)
    ρ.invariants.injective_subtype fun g a v ↦ ?_
  rw [Submodule.subtype_apply, IsSemilinear.apply_smul, (ρ.mem_invariants v.1).mp v.2 g]

/-- Hilbert–Speiser bijectivity: when `G` is a finite Galois group for `L / k`, the canonical
multiplication map `L ⊗[k] ρ.invariants →ₗ[L] V` is bijective for every `L`-semilinear
representation `ρ` (in arbitrary dimension and arbitrary characteristic). -/
theorem galoisDescentMap_bijective (ρ : Representation k G V) [IsSemilinear L ρ] :
    Function.Bijective (ρ.galoisDescentMap L) := by
  have : FaithfulSMul G L := IsGaloisGroup.faithful k
  exact ⟨ρ.galoisDescentMap_injective L, ρ.galoisDescentMap_surjective L⟩

/-- Bundled Hilbert–Speiser counit equivalence `L ⊗[k] ρ.invariants ≃ V` as an `L`-linear
`G`-equivariant isomorphism `SemilinearEquiv L (scalarExtension k G L ρ.invariants) ρ`. -/
noncomputable def galoisDescentEquiv (ρ : Representation k G V) [IsSemilinear L ρ] :
    SemilinearEquiv L (scalarExtension k G L ρ.invariants) ρ :=
  SemilinearEquiv.ofBijective (ρ.galoisDescentMap L) (ρ.galoisDescentMap_bijective L)
    (ρ.isSemilinearIntertwining_galoisDescentMap L)

/-- Definitional expansion of `Representation.galoisDescentEquiv`. -/
theorem galoisDescentEquiv_def (ρ : Representation k G V) [IsSemilinear L ρ] :
    ρ.galoisDescentEquiv L =
      SemilinearEquiv.ofBijective (ρ.galoisDescentMap L) (ρ.galoisDescentMap_bijective L)
        (ρ.isSemilinearIntertwining_galoisDescentMap L) :=
  (rfl)

/-- Pointwise action of `Representation.galoisDescentEquiv` via `Representation.galoisDescentMap`.
-/
theorem galoisDescentEquiv_apply (ρ : Representation k G V) [IsSemilinear L ρ]
    (x : L ⊗[k] ρ.invariants) :
    ρ.galoisDescentEquiv L x = ρ.galoisDescentMap L x := by
  rw [galoisDescentEquiv_def, SemilinearEquiv.ofBijective_apply]

/-- Action of `Representation.galoisDescentEquiv` on pure tensors `a ⊗ₜ[k] v`. -/
@[simp, grind =]
theorem galoisDescentEquiv_tmul (ρ : Representation k G V) [IsSemilinear L ρ]
    (a : L) (v : ρ.invariants) :
    ρ.galoisDescentEquiv L (a ⊗ₜ[k] v) = a • (v : V) := by
  rw [galoisDescentEquiv_apply, galoisDescentMap_tmul]

/-- Inverse of `Representation.galoisDescentEquiv` evaluated on a `G`-invariant vector. -/
@[simp, grind =]
theorem galoisDescentEquiv_symm_coe (ρ : Representation k G V) [IsSemilinear L ρ]
    (v : ρ.invariants) :
    (ρ.galoisDescentEquiv L).symm (v : V) = 1 ⊗ₜ[k] v := by
  apply EquivLike.injective (ρ.galoisDescentEquiv L)
  rw [SemilinearEquiv.apply_symm_apply, galoisDescentEquiv_tmul, one_smul]

/-- Inverse of `Representation.galoisDescentEquiv` evaluated on an `L`-multiple of a
`G`-invariant vector. -/
theorem galoisDescentEquiv_symm_smul_coe (ρ : Representation k G V) [IsSemilinear L ρ]
    (a : L) (v : ρ.invariants) :
    (ρ.galoisDescentEquiv L).symm (a • (v : V)) = a ⊗ₜ[k] v := by
  rw [map_smul, galoisDescentEquiv_symm_coe, _root_.TensorProduct.smul_tmul', smul_eq_mul, mul_one]

end GaloisDescentEquiv

section ScalarExtensionUnitMap

variable (k G L W : Type*) [CommRing k] [Ring L] [Algebra k L]
  [Group G] [MulSemiringAction G L] [SMulCommClass G k L]
  [AddCommGroup W] [Module k W]

/-- The canonical `k`-linear unit map `W →ₗ[k] (scalarExtension k G L W).invariants` sending
`w` to `1 ⊗ₜ[k] w`. -/
noncomputable def scalarExtensionInvariantsMap :
    W →ₗ[k] (scalarExtension k G L W).invariants :=
  (_root_.TensorProduct.mk k L W 1).codRestrict (scalarExtension k G L W).invariants fun w ↦
    ((scalarExtension k G L W).mem_invariants _).mpr fun g ↦ by
      rw [_root_.TensorProduct.mk_apply, scalarExtension_tmul, smul_one]

/-- Definitional expansion of `Representation.scalarExtensionInvariantsMap`. -/
theorem scalarExtensionInvariantsMap_def :
    scalarExtensionInvariantsMap k G L W =
      (_root_.TensorProduct.mk k L W 1).codRestrict (scalarExtension k G L W).invariants fun w ↦
        ((scalarExtension k G L W).mem_invariants _).mpr fun g ↦ by
          rw [_root_.TensorProduct.mk_apply, scalarExtension_tmul, smul_one] :=
  (rfl)

variable {k G L W} in
/-- Coercion of `Representation.scalarExtensionInvariantsMap k G L W w` to `L ⊗[k] W`. -/
@[simp, grind =]
theorem coe_scalarExtensionInvariantsMap_apply (w : W) :
    (scalarExtensionInvariantsMap k G L W w : L ⊗[k] W) = 1 ⊗ₜ[k] w :=
  (rfl)

end ScalarExtensionUnitMap

section ScalarExtensionUnitEquiv

variable (k G L W : Type*) [Field k] [Group G] [Field L] [Algebra k L]
  [MulSemiringAction G L] [IsGaloisGroup G k L] [Finite G]
  [AddCommGroup W] [Module k W]

private lemma mk_one_tmul_injective_aux (k₀ L₀ W₀ : Type*) [Field k₀] [Field L₀] [Algebra k₀ L₀]
    [AddCommGroup W₀] [Module k₀ W₀] : Function.Injective (_root_.TensorProduct.mk k₀ L₀ W₀ 1) := by
  intro w₁ w₂ hw
  have hflat : Function.Injective (LinearMap.rTensor W₀ (Algebra.linearMap k₀ L₀)) :=
    Module.Flat.rTensor_preserves_injective_linearMap (Algebra.linearMap k₀ L₀)
      (RingHom.injective (algebraMap k₀ L₀))
  apply (_root_.TensorProduct.lid k₀ W₀).symm.injective
  apply hflat
  simpa using hw

/-- Bijectivity of `scalarExtensionInvariantsMap k G L W` for any `k`-vector space `W`. -/
theorem scalarExtensionInvariantsMap_bijective :
    Function.Bijective (scalarExtensionInvariantsMap k G L W) := by
  let f : W →ₗ[k] L ⊗[k] W := _root_.TensorProduct.mk k L W 1
  have hf_inj : Function.Injective f := mk_one_tmul_injective_aux k L W
  have hf_lift_surj : Function.Surjective (f.liftBaseChange L) := fun z ↦
    ⟨z, by
      induction z using _root_.TensorProduct.inductionOn with
      | tmul a w => simp [f, _root_.TensorProduct.smul_tmul']
      | add x y hx hy => simp [hx, hy]⟩
  have hrange : LinearMap.range f = (scalarExtension k G L W).invariants :=
    TauCeti.GaloisDescent.range_eq_invariants_of_liftBaseChange_surjective
      (ρ := scalarExtension k G L W) IsSemilinear.apply_smul
      (fun g w ↦ by simp [f]) hf_lift_surj
  refine ⟨fun w₁ w₂ h ↦ hf_inj (congrArg Subtype.val h), fun y ↦ ?_⟩
  have hy : (y : L ⊗[k] W) ∈ LinearMap.range f := hrange.symm ▸ y.2
  rcases hy with ⟨w, hw⟩
  exact ⟨w, Subtype.ext hw⟩

/-- Hilbert–Speiser unit isomorphism `W ≃ₗ[k] (scalarExtension k G L W).invariants` sending
`w ↦ 1 ⊗ₜ[k] w`. -/
noncomputable def scalarExtensionInvariantsEquiv :
    W ≃ₗ[k] (scalarExtension k G L W).invariants :=
  LinearEquiv.ofBijective (scalarExtensionInvariantsMap k G L W)
    (scalarExtensionInvariantsMap_bijective k G L W)

/-- Definitional expansion of `Representation.scalarExtensionInvariantsEquiv`. -/
theorem scalarExtensionInvariantsEquiv_def :
    scalarExtensionInvariantsEquiv k G L W =
      LinearEquiv.ofBijective (scalarExtensionInvariantsMap k G L W)
        (scalarExtensionInvariantsMap_bijective k G L W) :=
  (rfl)

variable {k G L W} in
/-- Coercion of `Representation.scalarExtensionInvariantsEquiv k G L W w` to `L ⊗[k] W`. -/
@[simp, grind =]
theorem coe_scalarExtensionInvariantsEquiv_apply (w : W) :
    (scalarExtensionInvariantsEquiv k G L W w : L ⊗[k] W) = 1 ⊗ₜ[k] w := by
  rw [scalarExtensionInvariantsEquiv_def, LinearEquiv.ofBijective_apply,
    coe_scalarExtensionInvariantsMap_apply]

variable {k G L W} in
/-- Inverse of `Representation.scalarExtensionInvariantsEquiv` evaluated on `1 ⊗ₜ[k] w`. -/
@[simp, grind =]
theorem scalarExtensionInvariantsEquiv_symm_mk (w : W) (hw) :
    (scalarExtensionInvariantsEquiv k G L W).symm ⟨1 ⊗ₜ[k] w, hw⟩ = w := by
  apply (scalarExtensionInvariantsEquiv k G L W).injective
  ext
  simp

variable {k G L W} in
/-- Triangle compatibility between `scalarExtensionInvariantsEquiv` and `galoisDescentEquiv`:
applying counit after `id_L ⊗ η_W` recovers `a ⊗ₜ[k] w`. -/
theorem galoisDescentEquiv_scalarExtensionInvariantsEquiv (a : L) (w : W) :
    (scalarExtension k G L W).galoisDescentEquiv L
      (a ⊗ₜ[k] scalarExtensionInvariantsEquiv k G L W w) = a ⊗ₜ[k] w := by
  rw [galoisDescentEquiv_tmul, coe_scalarExtensionInvariantsEquiv_apply,
    _root_.TensorProduct.smul_tmul', smul_eq_mul, mul_one]

end ScalarExtensionUnitEquiv

/-! ### 2. Dimension preservation, full faithfulness, and subspace lattice isomorphism -/

section Dimension

universe u v w

variable {k : Type u} {G : Type*} (L : Type v) {V : Type w}
  [Field k] [Group G] [Field L] [Algebra k L]
  [MulSemiringAction G L] [IsGaloisGroup G k L] [Finite G]
  [AddCommGroup V] [Module k V] [Module L V] [IsScalarTower k L V]

/-- A `k`-basis `b` of `ρ.invariants` maps under scalar extension and `ρ.galoisDescentEquiv L` to
an `L`-basis of `V` sending `i ↦ (b i : V)`. -/
noncomputable def basisOfInvariants {ι : Type*} (ρ : Representation k G V) [IsSemilinear L ρ]
    (b : Module.Basis ι k ρ.invariants) : Module.Basis ι L V :=
  (b.baseChange L).map (ρ.galoisDescentEquiv L).toLinearEquiv

/-- Definitional expansion of `Representation.basisOfInvariants`. -/
theorem basisOfInvariants_def {ι : Type*} (ρ : Representation k G V) [IsSemilinear L ρ]
    (b : Module.Basis ι k ρ.invariants) :
    ρ.basisOfInvariants L b = (b.baseChange L).map (ρ.galoisDescentEquiv L).toLinearEquiv :=
  (rfl)

/-- Action of `Representation.basisOfInvariants` on basis indices. -/
@[simp, grind =]
theorem basisOfInvariants_apply {ι : Type*} (ρ : Representation k G V) [IsSemilinear L ρ]
    (b : Module.Basis ι k ρ.invariants) (i : ι) :
    ρ.basisOfInvariants L b i = (b i : V) := by
  rw [basisOfInvariants_def, Module.Basis.map_apply, Module.Basis.baseChange_apply,
    SemilinearEquiv.coe_toLinearEquiv, galoisDescentEquiv_tmul, one_smul]

/-- Cardinal dimension preservation under Hilbert–Speiser descent:
`Module.rank L V = Module.rank k ρ.invariants` across arbitrary scalar universes `u, v` for `k, L`.
-/
theorem rank_eq_rank_invariants (ρ : Representation k G V) [IsSemilinear L ρ] :
    Module.rank L V = Module.rank k ρ.invariants := by
  let b₀ := Module.Basis.ofVectorSpace k ρ.invariants
  let bL := ρ.basisOfInvariants L b₀
  rw [← bL.mk_eq_rank'', ← b₀.mk_eq_rank'']

/-- Universe-lifted cardinal dimension preservation under Hilbert–Speiser descent. -/
theorem lift_rank_eq_lift_rank_invariants.{m} (ρ : Representation k G V) [IsSemilinear L ρ] :
    Cardinal.lift.{m} (Module.rank L V) = Cardinal.lift.{m} (Module.rank k ρ.invariants) :=
  congrArg Cardinal.lift.{m} (ρ.rank_eq_rank_invariants L)

/-- `V` is finite-dimensional over `L` if and only if `ρ.invariants` is finite-dimensional over
`k`. -/
theorem finiteDimensional_iff_invariants (ρ : Representation k G V) [IsSemilinear L ρ] :
    FiniteDimensional L V ↔ FiniteDimensional k ρ.invariants := by
  let b₀ := Module.Basis.ofVectorSpace k ρ.invariants
  let bL := ρ.basisOfInvariants L b₀
  exact ⟨fun _ ↦ have := Module.Finite.finite_basis bL; b₀.finiteDimensional_of_finite,
    fun _ ↦ have := Module.Finite.finite_basis b₀; bL.finiteDimensional_of_finite⟩

/-- Unconditional `Module.finrank` equality under Hilbert–Speiser descent: over fields `k` and `L`,
`Module.finrank L V = Module.finrank k ρ.invariants` holds whether `V` is finite- or
infinite-dimensional (both sides vanish simultaneously in infinite dimension by
`finiteDimensional_iff_invariants`). -/
theorem finrank_eq_finrank_invariants (ρ : Representation k G V) [IsSemilinear L ρ] :
    Module.finrank L V = Module.finrank k ρ.invariants := by
  let b₀ := Module.Basis.ofVectorSpace k ρ.invariants
  let bL := ρ.basisOfInvariants L b₀
  by_cases hfd : FiniteDimensional k ρ.invariants
  · have : FiniteDimensional L V := (ρ.finiteDimensional_iff_invariants L).mpr hfd
    let _ := FiniteDimensional.fintypeBasisIndex b₀
    rw [Module.finrank_eq_card_basis bL, Module.finrank_eq_card_basis b₀]
  · have hfdL : ¬ FiniteDimensional L V := mt (ρ.finiteDimensional_iff_invariants L).mp hfd
    rw [Module.finrank_of_infinite_dimensional hfdL, Module.finrank_of_infinite_dimensional hfd]

/-- Any two `L`-semilinear actions `ρ₁, ρ₂` of `G` on the same `(k, L)`-vector space `V` have
`k`-linearly isomorphic invariant subspaces `ρ₁.invariants ≃ₗ[k] ρ₂.invariants` (with no universe
or dimension restrictions). -/
theorem nonempty_invariants_linearEquiv (ρ₁ ρ₂ : Representation k G V)
    [IsSemilinear L ρ₁] [IsSemilinear L ρ₂] :
    Nonempty (ρ₁.invariants ≃ₗ[k] ρ₂.invariants) := by
  let b₁ := Module.Basis.ofVectorSpace k ρ₁.invariants
  let b₂ := Module.Basis.ofVectorSpace k ρ₂.invariants
  let bL₁ := ρ₁.basisOfInvariants L b₁
  let bL₂ := ρ₂.basisOfInvariants L b₂
  exact ⟨b₁.equiv b₂ (bL₁.indexEquiv bL₂)⟩

end Dimension

section FullFaithfulnessRestrict

variable (L : Type*) {k G V₁ V₂ : Type*} [CommRing k] [Semiring L] [Group G]
  [AddCommGroup V₁] [Module k V₁] [Module L V₁] [SMul k L] [IsScalarTower k L V₁]
  [AddCommGroup V₂] [Module k V₂] [Module L V₂] [SMulCommClass L k V₂] [IsScalarTower k L V₂]

/-- Restriction of an `L`-linear `G`-intertwiner `F ∈ semilinearIntertwiningSubmodule k L ρ₁ ρ₂`
to a `k`-linear map `ρ₁.invariants →ₗ[k] ρ₂.invariants`. -/
noncomputable def galoisIntertwiningRestrict (ρ₁ : Representation k G V₁)
    (ρ₂ : Representation k G V₂) :
    semilinearIntertwiningSubmodule k L ρ₁ ρ₂ →ₗ[k] (ρ₁.invariants →ₗ[k] ρ₂.invariants) where
  toFun F :=
    ((F.1.restrictScalars k).comp ρ₁.invariants.subtype).codRestrict ρ₂.invariants fun v ↦
      (ρ₂.mem_invariants _).mpr fun g ↦ by
        have hF := (isSemilinearIntertwining_iff _ _ _).mp
          (mem_semilinearIntertwiningSubmodule_iff.mp F.2) g v.1
        rw [LinearMap.comp_apply, Submodule.subtype_apply, LinearMap.restrictScalars_apply,
          ← hF, (ρ₁.mem_invariants v.1).mp v.2 g]
  map_add' _ _ := by ext v; rfl
  map_smul' _ _ := by ext v; rfl

/-- Coercion of `Representation.galoisIntertwiningRestrict L ρ₁ ρ₂ F v` to `V₂`. -/
@[simp, grind =]
theorem coe_galoisIntertwiningRestrict_apply (ρ₁ : Representation k G V₁)
    (ρ₂ : Representation k G V₂) (F : semilinearIntertwiningSubmodule k L ρ₁ ρ₂)
    (v : ρ₁.invariants) :
    (galoisIntertwiningRestrict L ρ₁ ρ₂ F v : V₂) = F.1 v.1 :=
  (rfl)

end FullFaithfulnessRestrict

section ScalarExtensionBaseChangeHelper

private lemma isSemilinearIntertwining_scalarExtension_baseChange
    (L : Type*) {k G W₁ W₂ : Type*} [CommSemiring k] [Semiring L] [Algebra k L]
    [Monoid G] [MulSemiringAction G L] [SMulCommClass G k L]
    [AddCommMonoid W₁] [Module k W₁] [AddCommMonoid W₂] [Module k W₂]
    (f : W₁ →ₗ[k] W₂) :
    IsSemilinearIntertwining (scalarExtension k G L W₁) (scalarExtension k G L W₂)
      (f.baseChange L) := by
  rw [scalarExtension_def, scalarExtension_def]
  exact isSemilinearIntertwining_baseChange L
    (trivial k G W₁) (trivial k G W₂) (fun _ _ ↦ rfl)

end ScalarExtensionBaseChangeHelper

section FullFaithfulness

variable (L : Type*) {k G V₁ V₂ : Type*} [Field k] [Group G] [Field L] [Algebra k L]
  [MulSemiringAction G L] [IsGaloisGroup G k L] [Finite G]
  [AddCommGroup V₁] [Module k V₁] [Module L V₁] [IsScalarTower k L V₁]
  [AddCommGroup V₂] [Module k V₂] [Module L V₂] [IsScalarTower k L V₂]

/-- Extension of a `k`-linear map `f : ρ₁.invariants →ₗ[k] ρ₂.invariants` across
`galoisDescentEquiv` to an `L`-linear `G`-intertwiner between `ρ₁` and `ρ₂`. -/
noncomputable def galoisIntertwiningLift (ρ₁ : Representation k G V₁)
    (ρ₂ : Representation k G V₂) [IsSemilinear L ρ₁] [IsSemilinear L ρ₂] :
    (ρ₁.invariants →ₗ[k] ρ₂.invariants) →ₗ[k] semilinearIntertwiningSubmodule k L ρ₁ ρ₂ where
  toFun f :=
    ⟨(ρ₂.galoisDescentEquiv L).toLinearEquiv.toLinearMap ∘ₗ
        f.baseChange L ∘ₗ
        (ρ₁.galoisDescentEquiv L).symm.toLinearEquiv.toLinearMap,
      mem_semilinearIntertwiningSubmodule_iff.mpr <|
        (ρ₂.galoisDescentEquiv L).isSemilinearIntertwining.comp <|
          (isSemilinearIntertwining_scalarExtension_baseChange L f).comp
            (ρ₁.galoisDescentEquiv L).symm.isSemilinearIntertwining⟩
  map_add' f₁ f₂ := Subtype.ext <| LinearMap.ext fun v ↦ by
    simp
  map_smul' r f := Subtype.ext <| LinearMap.ext fun v ↦ by
    change (ρ₂.galoisDescentEquiv L)
        ((r • f).baseChange L ((ρ₁.galoisDescentEquiv L).symm v)) =
      r • (ρ₂.galoisDescentEquiv L)
        (f.baseChange L ((ρ₁.galoisDescentEquiv L).symm v))
    have hsmul : ∀ x : L ⊗[k] ρ₁.invariants,
        (r • f).baseChange L x = r • f.baseChange L x := by
      intro x
      induction x using _root_.TensorProduct.inductionOn with
      | tmul a w =>
        rw [LinearMap.baseChange_tmul, LinearMap.smul_apply, _root_.TensorProduct.tmul_smul,
          LinearMap.baseChange_tmul]
      | add x y hx hy => rw [map_add, map_add, smul_add, hx, hy]
    rw [hsmul, ← smul_one_smul L r, map_smul, smul_one_smul]

/-- Pointwise formula for `Representation.galoisIntertwiningLift`. -/
theorem galoisIntertwiningLift_apply (ρ₁ : Representation k G V₁)
    (ρ₂ : Representation k G V₂) [IsSemilinear L ρ₁] [IsSemilinear L ρ₂]
    (f : ρ₁.invariants →ₗ[k] ρ₂.invariants) (v : V₁) :
    (galoisIntertwiningLift L ρ₁ ρ₂ f).1 v =
      ρ₂.galoisDescentEquiv L
        (f.baseChange L ((ρ₁.galoisDescentEquiv L).symm v)) :=
  (rfl)

/-- Action of `Representation.galoisIntertwiningLift` on a `G`-invariant vector. -/
@[simp, grind =]
theorem galoisIntertwiningLift_apply_coe (ρ₁ : Representation k G V₁)
    (ρ₂ : Representation k G V₂) [IsSemilinear L ρ₁] [IsSemilinear L ρ₂]
    (f : ρ₁.invariants →ₗ[k] ρ₂.invariants) (v : ρ₁.invariants) :
    (galoisIntertwiningLift L ρ₁ ρ₂ f).1 (v : V₁) = (f v : V₂) := by
  rw [galoisIntertwiningLift_apply, galoisDescentEquiv_symm_coe, LinearMap.baseChange_tmul,
    galoisDescentEquiv_tmul, one_smul]

/-- Full faithfulness of Hilbert–Speiser descent on intertwiners: restriction to `G`-invariant
vectors defines a `k`-linear equivalence
`semilinearIntertwiningSubmodule k L ρ₁ ρ₂ ≃ₗ[k] (ρ₁.invariants →ₗ[k] ρ₂.invariants)`. -/
noncomputable def galoisIntertwiningEquiv (ρ₁ : Representation k G V₁)
    (ρ₂ : Representation k G V₂) [IsSemilinear L ρ₁] [IsSemilinear L ρ₂] :
    semilinearIntertwiningSubmodule k L ρ₁ ρ₂ ≃ₗ[k] (ρ₁.invariants →ₗ[k] ρ₂.invariants) :=
  LinearEquiv.ofLinearMap (galoisIntertwiningRestrict L ρ₁ ρ₂) (galoisIntertwiningLift L ρ₁ ρ₂)
    (LinearMap.ext fun f ↦ LinearMap.ext fun v ↦ Subtype.ext <| by simp)
    (LinearMap.ext fun F ↦ Subtype.ext <| LinearMap.ext fun v ↦ by
      obtain ⟨x, rfl⟩ := (ρ₁.galoisDescentEquiv L).surjective v
      change (galoisIntertwiningLift L ρ₁ ρ₂ (galoisIntertwiningRestrict L ρ₁ ρ₂ F)).1
        (ρ₁.galoisDescentEquiv L x) = F.1 (ρ₁.galoisDescentEquiv L x)
      induction x using _root_.TensorProduct.inductionOn with
      | tmul a w =>
        rw [galoisDescentEquiv_tmul, map_smul, map_smul, galoisIntertwiningLift_apply_coe,
          coe_galoisIntertwiningRestrict_apply]
      | add x y hx hy =>
        rw [map_add, map_add, map_add, hx, hy])

/-- Underlying `k`-linear map of `Representation.galoisIntertwiningEquiv`. -/
theorem galoisIntertwiningEquiv_def (ρ₁ : Representation k G V₁)
    (ρ₂ : Representation k G V₂) [IsSemilinear L ρ₁] [IsSemilinear L ρ₂] :
    (galoisIntertwiningEquiv L ρ₁ ρ₂).toLinearMap = galoisIntertwiningRestrict L ρ₁ ρ₂ :=
  (rfl)

/-- Coercion of `Representation.galoisIntertwiningEquiv L ρ₁ ρ₂ F v` to `V₂`. -/
@[simp, grind =]
theorem coe_galoisIntertwiningEquiv_apply (ρ₁ : Representation k G V₁)
    (ρ₂ : Representation k G V₂) [IsSemilinear L ρ₁] [IsSemilinear L ρ₂]
    (F : semilinearIntertwiningSubmodule k L ρ₁ ρ₂) (v : ρ₁.invariants) :
    (galoisIntertwiningEquiv L ρ₁ ρ₂ F v : V₂) = F.1 v.1 :=
  (rfl)

/-- Inverse of `Representation.galoisIntertwiningEquiv` evaluated on a `G`-invariant vector. -/
@[simp, grind =]
theorem galoisIntertwiningEquiv_symm_apply_coe (ρ₁ : Representation k G V₁)
    (ρ₂ : Representation k G V₂) [IsSemilinear L ρ₁] [IsSemilinear L ρ₂]
    (f : ρ₁.invariants →ₗ[k] ρ₂.invariants) (v : ρ₁.invariants) :
    ((galoisIntertwiningEquiv L ρ₁ ρ₂).symm f).1 (v : V₁) = (f v : V₂) :=
  galoisIntertwiningLift_apply_coe L ρ₁ ρ₂ f v

/-- Promoting a `k`-linear equivalence `f : ρ₁.invariants ≃ₗ[k] ρ₂.invariants` across
`galoisDescentEquiv` produces a bundled `SemilinearEquiv L ρ₁ ρ₂` extending `f`. -/
noncomputable def semilinearEquivOfInvariantsEquiv {ρ₁ : Representation k G V₁}
    {ρ₂ : Representation k G V₂} [IsSemilinear L ρ₁] [IsSemilinear L ρ₂]
    (f : ρ₁.invariants ≃ₗ[k] ρ₂.invariants) : SemilinearEquiv L ρ₁ ρ₂ :=
  (ρ₁.galoisDescentEquiv L).symm.trans <|
    ({ toLinearEquiv := LinearEquiv.ofLinearMap
         (f.toLinearMap.baseChange L)
         (f.symm.toLinearMap.baseChange L)
         (by rw [← LinearMap.baseChange_comp, LinearEquiv.comp_symm, LinearMap.baseChange_id])
         (by rw [← LinearMap.baseChange_comp, LinearEquiv.symm_comp, LinearMap.baseChange_id])
       isIntertwining' := (isSemilinearIntertwining_iff _ _ _).mp
         (isSemilinearIntertwining_scalarExtension_baseChange L f.toLinearMap) } :
      SemilinearEquiv L
        (scalarExtension k G L ρ₁.invariants)
        (scalarExtension k G L ρ₂.invariants)).trans
      (ρ₂.galoisDescentEquiv L)

/-- Action of `Representation.semilinearEquivOfInvariantsEquiv` on a `G`-invariant vector. -/
@[simp, grind =]
theorem semilinearEquivOfInvariantsEquiv_coe {ρ₁ : Representation k G V₁}
    {ρ₂ : Representation k G V₂} [IsSemilinear L ρ₁] [IsSemilinear L ρ₂]
    (f : ρ₁.invariants ≃ₗ[k] ρ₂.invariants) (v : ρ₁.invariants) :
    semilinearEquivOfInvariantsEquiv L f (v : V₁) = (f v : V₂) := by
  rw [semilinearEquivOfInvariantsEquiv, SemilinearEquiv.trans_apply,
    SemilinearEquiv.trans_apply, galoisDescentEquiv_symm_coe]
  change ρ₂.galoisDescentEquiv L (f.toLinearMap.baseChange L (1 ⊗ₜ[k] v)) = (f v : V₂)
  rw [LinearMap.baseChange_tmul, LinearEquiv.coe_toLinearMap, galoisDescentEquiv_tmul,
    one_smul]

/-- Restriction of `Representation.semilinearEquivOfInvariantsEquiv L f` to invariants recovers
`f`. -/
@[simp, grind =]
theorem invariantsEquiv_semilinearEquivOfInvariantsEquiv {ρ₁ : Representation k G V₁}
    {ρ₂ : Representation k G V₂} [IsSemilinear L ρ₁] [IsSemilinear L ρ₂]
    (f : ρ₁.invariants ≃ₗ[k] ρ₂.invariants) :
    (semilinearEquivOfInvariantsEquiv L f).invariantsEquiv = f := by
  ext v
  simp

end FullFaithfulness

section SubmoduleToInvariants

variable {k G L V : Type*} [CommRing k] [Semiring L] [Group G]
  [AddCommGroup V] [Module k V] [Module L V] [SMul k L] [IsScalarTower k L V]

/-- Intersection `U ↦ U ∩ V^G` sending a `G`-stable `L`-subspace `U` of `V` to the `k`-subspace
`(U.restrictScalars k).comap ρ.invariants.subtype` of `ρ.invariants`. -/
noncomputable def galoisSubmoduleToInvariants (ρ : Representation k G V)
    (U : {U : Submodule L V // ρ.IsSemilinearSubmodule U}) : Submodule k ρ.invariants :=
  (U.1.restrictScalars k).comap ρ.invariants.subtype

/-- Definitional expansion of `Representation.galoisSubmoduleToInvariants`. -/
theorem galoisSubmoduleToInvariants_def (ρ : Representation k G V)
    (U : {U : Submodule L V // ρ.IsSemilinearSubmodule U}) :
    ρ.galoisSubmoduleToInvariants U = (U.1.restrictScalars k).comap ρ.invariants.subtype :=
  (rfl)

/-- Membership characterization for `Representation.galoisSubmoduleToInvariants`. -/
@[simp, grind =]
theorem mem_galoisSubmoduleToInvariants_iff (ρ : Representation k G V)
    (U : {U : Submodule L V // ρ.IsSemilinearSubmodule U}) (v : ρ.invariants) :
    v ∈ ρ.galoisSubmoduleToInvariants U ↔ (v : V) ∈ U.1 :=
  Iff.rfl

end SubmoduleToInvariants

section SubmoduleOfInvariants

variable {k G V : Type*} (L : Type*) [CommRing k] [Semiring L] [Group G] [MulSemiringAction G L]
  [AddCommGroup V] [Module k V] [Module L V]

/-- Extension `W ↦ L · W` sending a `k`-subspace `W : Submodule k ρ.invariants` to the `G`-stable
`L`-subspace `Submodule.span L (ρ.invariants.subtype '' W)` of `V`. -/
noncomputable def galoisSubmoduleOfInvariants (ρ : Representation k G V) [IsSemilinear L ρ]
    (W : Submodule k ρ.invariants) : {U : Submodule L V // ρ.IsSemilinearSubmodule U} :=
  ⟨Submodule.span L (ρ.invariants.subtype '' (W : Set ρ.invariants)),
    isSemilinearSubmodule_span ρ fun g _ hv ↦ by
      rcases hv with ⟨w, hw, rfl⟩
      rw [Submodule.subtype_apply, (ρ.mem_invariants w.1).mp w.2 g]
      exact Submodule.subset_span ⟨w, hw, rfl⟩⟩

/-- Definitional expansion of `Representation.galoisSubmoduleOfInvariants`. -/
theorem galoisSubmoduleOfInvariants_def (ρ : Representation k G V) [IsSemilinear L ρ]
    (W : Submodule k ρ.invariants) :
    (ρ.galoisSubmoduleOfInvariants L W).1 =
      Submodule.span L (ρ.invariants.subtype '' (W : Set ρ.invariants)) :=
  (rfl)

/-- Coercion of `Representation.galoisSubmoduleOfInvariants` to `Submodule L V`. -/
@[simp]
theorem coe_galoisSubmoduleOfInvariants (ρ : Representation k G V) [IsSemilinear L ρ]
    (W : Submodule k ρ.invariants) :
    ((ρ.galoisSubmoduleOfInvariants L W).1 : Submodule L V) =
      Submodule.span L (ρ.invariants.subtype '' (W : Set ρ.invariants)) :=
  (rfl)

end SubmoduleOfInvariants

section SubmoduleLattice

variable {k G V : Type*} (L : Type*) [Field k] [Group G] [Field L] [Algebra k L]
  [MulSemiringAction G L] [IsGaloisGroup G k L] [Finite G]
  [AddCommGroup V] [Module k V] [Module L V] [IsScalarTower k L V]

/-- Every `G`-stable `L`-subspace `U` of `V` is generated over `L` by `U ∩ V^G`. -/
theorem span_inter_invariants_eq_self (ρ : Representation k G V) [IsSemilinear L ρ]
    {U : Submodule L V} (hU : ρ.IsSemilinearSubmodule U) :
    Submodule.span L ((U : Set V) ∩ (ρ.invariants : Set V)) = U := by
  have : FaithfulSMul G L := IsGaloisGroup.faithful k
  refine le_antisymm (Submodule.span_le.mpr Set.inter_subset_left) fun v hv ↦ ?_
  have htop : Submodule.span L ((ρ.semilinearSubrep hU).invariants : Set U) = ⊤ :=
    (ρ.semilinearSubrep hU).span_invariants_eq_top L
  have hvU : (⟨v, hv⟩ : U) ∈ Submodule.span L ((ρ.semilinearSubrep hU).invariants : Set U) := by
    rw [htop]
    exact Submodule.mem_top
  have hmap := Submodule.mem_map_of_mem (f := U.subtype) hvU
  rw [Submodule.map_span] at hmap
  refine Submodule.span_mono ?_ hmap
  rintro _ ⟨u, hu, rfl⟩
  refine ⟨u.2, (ρ.mem_invariants _).mpr fun g ↦ ?_⟩
  have hgu := congrArg Subtype.val (((ρ.semilinearSubrep hU).mem_invariants u).mp hu g)
  simpa only [Submodule.subtype_apply, coe_semilinearSubrep_apply] using hgu

/-- Recovering a `k`-subspace `W ≤ ρ.invariants` from its `L`-span `(L · W) ∩ V^G = W`. -/
theorem galoisSubmoduleToInvariants_ofInvariants (ρ : Representation k G V) [IsSemilinear L ρ]
    (W : Submodule k ρ.invariants) :
    ρ.galoisSubmoduleToInvariants (ρ.galoisSubmoduleOfInvariants L W) = W := by
  let f : W →ₗ[k] V := ρ.invariants.subtype.comp W.subtype
  ext v
  constructor
  · intro hv
    rw [mem_galoisSubmoduleToInvariants_iff, coe_galoisSubmoduleOfInvariants] at hv
    have hrange : LinearMap.range (f.liftBaseChange L) =
        Submodule.span L (ρ.invariants.subtype '' (W : Set ρ.invariants)) := by
      rw [LinearMap.range_liftBaseChange]
      congr 1
      ext x
      simp [f]
    rw [← hrange] at hv
    rcases hv with ⟨z, hz⟩
    have hlift : ∀ u : L ⊗[k] W,
        ρ.galoisDescentMap L (LinearMap.lTensor L W.subtype u) = f.liftBaseChange L u := by
      intro u
      induction u using _root_.TensorProduct.inductionOn with
      | tmul a w => simp [f]
      | add x y hx hy => rw [map_add, map_add, hx, hy, map_add]
    have heq : ρ.galoisDescentMap L (LinearMap.lTensor L W.subtype z) =
        ρ.galoisDescentMap L (1 ⊗ₜ[k] v) := by
      rw [galoisDescentMap_tmul, one_smul, hlift z, hz]
    have hz' : LinearMap.lTensor L W.subtype z = 1 ⊗ₜ[k] v :=
      ρ.galoisDescentMap_injective L heq
    have hmkQ_sub : W.mkQ.comp W.subtype = 0 := by
      ext w
      simp
    have hq : LinearMap.lTensor L W.mkQ (1 ⊗ₜ[k] v) = 0 := by
      rw [← hz', ← LinearMap.comp_apply, ← LinearMap.lTensor_comp, hmkQ_sub,
        LinearMap.lTensor_zero, LinearMap.zero_apply]
    rw [LinearMap.lTensor_tmul] at hq
    have hv0 : W.mkQ v = 0 := mk_one_tmul_injective_aux k L (ρ.invariants ⧸ W) (by simpa using hq)
    exact (Submodule.Quotient.mk_eq_zero W).mp hv0
  · intro hv
    rw [mem_galoisSubmoduleToInvariants_iff, coe_galoisSubmoduleOfInvariants]
    exact Submodule.subset_span ⟨v, hv, rfl⟩

/-- Round-trip identity `L · (U ∩ V^G) = U` on bundled `G`-stable `L`-subspaces. -/
theorem galoisSubmoduleOfInvariants_toInvariants (ρ : Representation k G V) [IsSemilinear L ρ]
    (U : {U : Submodule L V // ρ.IsSemilinearSubmodule U}) :
    ρ.galoisSubmoduleOfInvariants L (ρ.galoisSubmoduleToInvariants U) = U := by
  ext v
  have himg : ρ.invariants.subtype '' (ρ.galoisSubmoduleToInvariants U : Set ρ.invariants) =
      (U.1 : Set V) ∩ (ρ.invariants : Set V) := by
    ext x
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact ⟨hw, w.2⟩
    · rintro ⟨hxU, hxinv⟩
      exact ⟨⟨x, hxinv⟩, hxU, rfl⟩
  rw [coe_galoisSubmoduleOfInvariants, himg, ρ.span_inter_invariants_eq_self L U.2]

/-- Hilbert–Speiser subspace lattice equivalence: `U ↦ U ∩ V^G` and `W ↦ L · W` are mutually
inverse order isomorphisms between `G`-stable `L`-subspaces of `V` and `k`-subspaces of
`ρ.invariants`. -/
noncomputable def galoisSubmoduleOrderIso (ρ : Representation k G V) [IsSemilinear L ρ] :
    {U : Submodule L V // ρ.IsSemilinearSubmodule U} ≃o Submodule k ρ.invariants where
  toFun := ρ.galoisSubmoduleToInvariants
  invFun := ρ.galoisSubmoduleOfInvariants L
  left_inv := ρ.galoisSubmoduleOfInvariants_toInvariants L
  right_inv := ρ.galoisSubmoduleToInvariants_ofInvariants L
  map_rel_iff' {U₁ U₂} := by
    constructor
    · intro h
      have hle : (ρ.galoisSubmoduleOfInvariants L (ρ.galoisSubmoduleToInvariants U₁)).1 ≤
          (ρ.galoisSubmoduleOfInvariants L (ρ.galoisSubmoduleToInvariants U₂)).1 :=
        Submodule.span_mono (Set.image_mono h)
      rwa [ρ.galoisSubmoduleOfInvariants_toInvariants L U₁,
        ρ.galoisSubmoduleOfInvariants_toInvariants L U₂] at hle
    · exact fun h _ hv ↦ h hv

/-- Forward action of `Representation.galoisSubmoduleOrderIso`. -/
@[simp]
theorem galoisSubmoduleOrderIso_apply (ρ : Representation k G V) [IsSemilinear L ρ]
    (U : {U : Submodule L V // ρ.IsSemilinearSubmodule U}) :
    ρ.galoisSubmoduleOrderIso L U = ρ.galoisSubmoduleToInvariants U :=
  (rfl)

/-- Inverse action of `Representation.galoisSubmoduleOrderIso`. -/
@[simp]
theorem galoisSubmoduleOrderIso_symm_apply (ρ : Representation k G V) [IsSemilinear L ρ]
    (W : Submodule k ρ.invariants) :
    (ρ.galoisSubmoduleOrderIso L).symm W = ρ.galoisSubmoduleOfInvariants L W :=
  (rfl)

variable {L} in
/-- Characteristic-free semilinear Maschke splitting under Galois descent: when `G` is a finite
Galois group for `L / k` (even when `char(k)` divides `|G|`), every `G`-stable `L`-subspace
`U : Submodule L V` admits a `G`-stable `L`-subspace complement `U'` satisfying `IsCompl U U'`. -/
theorem exists_isSemilinearSubmodule_isCompl_of_isGaloisGroup (ρ : Representation k G V)
    [IsSemilinear L ρ] {U : Submodule L V} (hU : ρ.IsSemilinearSubmodule U) :
    ∃ U' : Submodule L V, ρ.IsSemilinearSubmodule U' ∧ IsCompl U U' := by
  let W := ρ.galoisSubmoduleToInvariants ⟨U, hU⟩
  obtain ⟨W', hW'⟩ := Submodule.exists_isCompl W
  let U' := ρ.galoisSubmoduleOfInvariants L W'
  refine ⟨U'.1, U'.2, ?_, ?_⟩
  · rw [disjoint_iff]
    have hinf : ρ.galoisSubmoduleOrderIso L ⟨U ⊓ U'.1, hU.inf U'.2⟩ =
        ρ.galoisSubmoduleOrderIso L ⟨⊥, ρ.isSemilinearSubmodule_bot⟩ := by
      ext v
      simp only [galoisSubmoduleOrderIso_apply, mem_galoisSubmoduleToInvariants_iff,
        Submodule.mem_inf, Submodule.mem_bot]
      have hvW' : (v : V) ∈ U'.1 ↔ v ∈ W' := by
        rw [← ρ.mem_galoisSubmoduleToInvariants_iff U',
          ρ.galoisSubmoduleToInvariants_ofInvariants L W']
      rw [hvW', show ((v : V) ∈ U) ↔ v ∈ W from Iff.rfl, ← Submodule.mem_inf, hW'.disjoint.eq_bot,
        Submodule.mem_bot, Submodule.coe_eq_zero]
    exact congrArg Subtype.val ((ρ.galoisSubmoduleOrderIso L).injective hinf)
  · rw [codisjoint_iff]
    have hsup : ρ.galoisSubmoduleOrderIso L ⟨⊤, ρ.isSemilinearSubmodule_top⟩ ≤
        ρ.galoisSubmoduleOrderIso L ⟨U ⊔ U'.1, hU.sup U'.2⟩ := by
      intro v _
      have hv_top : v ∈ W ⊔ W' := by
        rw [hW'.codisjoint.eq_top]
        exact Submodule.mem_top
      rcases Submodule.mem_sup.mp hv_top with ⟨w, hw, w', hw', rfl⟩
      rw [galoisSubmoduleOrderIso_apply, mem_galoisSubmoduleToInvariants_iff, Submodule.coe_add]
      refine Submodule.add_mem_sup hw ?_
      rw [← ρ.mem_galoisSubmoduleToInvariants_iff U',
        ρ.galoisSubmoduleToInvariants_ofInvariants L W']
      exact hw'
    exact top_unique (((ρ.galoisSubmoduleOrderIso L).map_rel_iff').mp hsup)

end SubmoduleLattice

/-! ### 3. Non-abelian Hilbert 90 / Speiser's `1`-cocycle theorem -/

section DescentWitness

/-- Active `[Nontrivial]` witness for Hilbert–Speiser descent over `ℂ / ℝ`: descending the
`2`-dimensional `ℂ`-semilinear representation `(ofMulSemiringAction ℝ (ℂ ≃ₐ[ℝ] ℂ) ℂ).prod
(ofMulSemiringAction ℝ (ℂ ≃ₐ[ℝ] ℂ) ℂ)` on `ℂ × ℂ` produces a `2`-dimensional `ℝ`-invariant
subspace together with the counit `ℂ`-semilinear isomorphism `ℂ ⊗[ℝ] V^G ≃ ℂ × ℂ`. -/
theorem exists_nontrivial_complex_galoisDescent :
    let ρ := (ofMulSemiringAction ℝ (ℂ ≃ₐ[ℝ] ℂ) ℂ).prod
      (ofMulSemiringAction ℝ (ℂ ≃ₐ[ℝ] ℂ) ℂ)
    Nontrivial (ℂ × ℂ) ∧
      Module.finrank ℝ ρ.invariants = 2 ∧
      Nonempty (SemilinearEquiv ℂ (scalarExtension ℝ (ℂ ≃ₐ[ℝ] ℂ) ℂ ρ.invariants) ρ) := by
  let ρ := (ofMulSemiringAction ℝ (ℂ ≃ₐ[ℝ] ℂ) ℂ).prod
    (ofMulSemiringAction ℝ (ℂ ≃ₐ[ℝ] ℂ) ℂ)
  refine ⟨inferInstance, ?_, ⟨ρ.galoisDescentEquiv ℂ⟩⟩
  rw [← ρ.finrank_eq_finrank_invariants ℂ, Module.finrank_prod, Module.finrank_self]

end DescentWitness

end Representation
