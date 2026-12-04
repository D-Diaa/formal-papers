/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.GroupTheory.SpecificGroups.Dihedral
public import TauCeti.RepresentationTheory.FDRep.Endomorphism
public import TauCeti.RepresentationTheory.Pi.Basic
public import TauCeti.RepresentationTheory.Simple.Basic

/-!
# Schur Centralizers of Direct-Sum Factor Actions

This module develops Schur centralizers and block-scalar decompositions for finite product /
direct-sum representations `Representation.pi ρ` on `(i : ι) → V i` over algebraically closed
fields (and general commutative rings where applicable), building on Mathlib's `FDRep`,
`CategoryTheory.finrank_hom_simple_simple`, and `TauCeti.RepresentationTheory.Pi`:

1. **Schur's lemma on unbundled representations**: for finite-dimensional representations over an
   algebraically closed field `k`, morphisms between non-isomorphic simple `FDRep k G` objects
   vanish, and every `G`-equivariant endomorphism of a simple `FDRep.of ρ` is a unique scalar
   multiple of the identity, giving `ρ.IntertwiningMap ρ ≃ₐ[k] k`.
2. **Factor-preserving centralizer decomposition**: the `k`-subalgebra
   `Representation.factorPreservingEndSubalgebra ρ` of equivariant endomorphisms preserving each
   coordinate summand `V i` identifies canonically with `∀ i, (ρ i).IntertwiningMap (ρ i)`, and
   for any subset `I : Set ι` of simple factors splits as `((i : I) → k) × ((j : ↥Iᶜ) → ...)`.
3. **Pairwise non-isomorphic simple factors**: when all `FDRep.of (ρ i)` are simple and pairwise
   non-isomorphic, every equivariant endomorphism preserves each summand and acts factorwise by
   scalars, yielding `(Representation.pi ρ).IntertwiningMap (Representation.pi ρ) ≃ₐ[k] (ι → k)`.
4. **Invariance of product filtrations**: invertible block-scalar operators preserve every factor
   filtration `F i : ℤ → Submodule k (V i)` and hence map the product filtration
   `Submodule.pi Set.univ (fun i ↦ F i p)` bijectively onto itself for every `p : ℤ`.
5. **Complex `[Nontrivial]` witnesses**: an explicit 2-dimensional irreducible representation of
   `DihedralGroup 4` on `Fin 2 → ℂ`, contrast against the trivial 2-dimensional representation,
   mixed-dimension non-isomorphic factors, and an isomorphic-summand swap counterexample showing
   that pairwise non-isomorphism is sharp for off-diagonal cross terms.

## Main declarations

- `Representation.intertwiningMap_eq_zero_of_isEmpty_fdrepIso`,
  `Representation.linearMap_eq_zero_of_isEmpty_fdrepIso`,
  `Representation.intertwiningMap_eq_algebraMap_unique_of_simple`,
  `Representation.existsUnique_smul_id_of_simple`,
  `Representation.simpleIntertwiningAlgEquiv`: Schur vanishing and scalar endomorphism algebra
  isomorphism for simple `FDRep.of ρ`.
- `Representation.PreservesFactor`, `Representation.factorPreservingEndSubalgebra`,
  `Representation.factorPreservingEndSubalgebraAlgEquivPi`,
  `Representation.factorPreservingEndSubalgebraAlgEquivProd`: factor-preserving centralizer
  subalgebra and its product decomposition.
- `Representation.blockScalarIntertwining`,
  `Representation.preservesFactor_of_pairwise_not_iso`,
  `Representation.factorPreservingEndSubalgebra_eq_top_of_pairwise_not_iso`,
  `Representation.existsUnique_blockScalar_of_pairwise_not_iso`,
  `Representation.piIntertwiningAlgEquivPi`: full centralizer collapse to `ι → k` for pairwise
  non-isomorphic simple factors.
- `Representation.blockScalarEquiv`, `Representation.blockScalarEquiv_mem_pi_iff`,
  `Representation.map_blockScalarEquiv_pi_eq`, `Representation.blockScalarFiltrationEquiv`,
  `Representation.equiv_preserves_pi_filtration_of_pairwise_not_iso`: invariance of product
  filtrations under block-scalar operators and equivariant automorphisms.
- `Representation.dihedralFourRep`, `Representation.isIrreducible_dihedralFourRep`,
  `Representation.exists_simple_fdrep_complex`,
  `Representation.exists_nonScalar_intertwiningMap_trivial_fin_two_complex`,
  `Representation.exists_pairwise_not_iso_simple_factors_complex`,
  `Representation.exists_offDiagonal_intertwiningMap_isomorphic_simple_factors`: `[Nontrivial]`
  positive and negative witnesses over `ℂ`.
-/

@[expose] public section

open CategoryTheory

namespace Representation

/-! ### Schur's lemma on `Representation k G V` via `FDRep` -/

section SchurLemma

universe u v

section Base

variable {k : Type u} {G : Type v} [Field k] [Monoid G]
  {V W : Type u} [AddCommGroup V] [Module k V] [FiniteDimensional k V]
  [AddCommGroup W] [Module k W] [FiniteDimensional k W]

private noncomputable def intertwiningHomEquivFDRep
    (ρ : Representation k G V) (σ : Representation k G W) :
    ρ.IntertwiningMap σ ≃ₗ[k] (FDRep.of ρ ⟶ FDRep.of σ) :=
  (Rep.homLinearEquiv (Rep.of ρ) (Rep.of σ)).symm.trans
    (FDRep.forget₂HomLinearEquiv (FDRep.of ρ) (FDRep.of σ))

/-- Any simple `FDRep.of ρ` has a nontrivial underlying vector space. -/
theorem nontrivial_of_fdrepSimple (ρ : Representation k G V)
    [Simple (FDRep.of ρ)] : Nontrivial V := by
  by_contra h
  rw [not_nontrivial_iff_subsingleton] at h
  exact id_ne_zero (FDRep.of ρ) (by ext x; exact Subsingleton.elim _ _)

end Base

variable {k : Type u} {G : Type v} [Field k] [IsAlgClosed k] [Monoid G]
  {V W : Type u} [AddCommGroup V] [Module k V] [FiniteDimensional k V]
  [AddCommGroup W] [Module k W] [FiniteDimensional k W]

/-- **Schur vanishing between non-isomorphic simple representations**: if `FDRep.of ρ` and
`FDRep.of σ` are simple and non-isomorphic over an algebraically closed field `k`, then every
`G`-intertwining map `ρ.IntertwiningMap σ` is zero. -/
theorem intertwiningMap_eq_zero_of_isEmpty_fdrepIso
    {ρ : Representation k G V} {σ : Representation k G W}
    [Simple (FDRep.of ρ)] [Simple (FDRep.of σ)]
    (hiso : IsEmpty (FDRep.of ρ ≅ FDRep.of σ))
    (f : ρ.IntertwiningMap σ) : f = 0 := by
  have hfin : Module.finrank k (FDRep.of ρ ⟶ FDRep.of σ) = 0 := by
    rw [FDRep.finrank_hom_simple_simple]
    split_ifs with h
    · exact (not_nonempty_iff.mpr hiso h).elim
    · rfl
  have hsub : Subsingleton (FDRep.of ρ ⟶ FDRep.of σ) :=
    (Module.finrank_zero_iff (R := k)).mp hfin
  exact (intertwiningHomEquivFDRep ρ σ).injective (Subsingleton.elim _ _)

/-- Unbundled Schur vanishing: any `k`-linear map `f : V →ₗ[k] W` intertwining `ρ` and `σ`
between non-isomorphic simple finite-dimensional representations is zero. -/
theorem linearMap_eq_zero_of_isEmpty_fdrepIso
    {ρ : Representation k G V} {σ : Representation k G W}
    [Simple (FDRep.of ρ)] [Simple (FDRep.of σ)]
    (hiso : IsEmpty (FDRep.of ρ ≅ FDRep.of σ))
    {f : V →ₗ[k] W} (hf : ∀ g : G, f ∘ₗ ρ g = σ g ∘ₗ f) : f = 0 :=
  congrArg IntertwiningMap.toLinearMap
    (intertwiningMap_eq_zero_of_isEmpty_fdrepIso hiso ⟨f, hf⟩)

/-- **Schur's lemma for bundled endomorphisms**: if `FDRep.of ρ` is simple over an algebraically
closed field `k`, then every `f : ρ.IntertwiningMap ρ` equals `algebraMap k _ c` for a unique
`c : k`. -/
theorem intertwiningMap_eq_algebraMap_unique_of_simple
    {ρ : Representation k G V} [Simple (FDRep.of ρ)]
    (f : ρ.IntertwiningMap ρ) :
    ∃! c : k, f = algebraMap k (ρ.IntertwiningMap ρ) c := by
  have hfinHom : Module.finrank k (FDRep.of ρ ⟶ FDRep.of ρ) = 1 := by
    rw [FDRep.finrank_hom_simple_simple]
    split_ifs with h
    · rfl
    · exact (h ⟨Iso.refl _⟩).elim
  have hfin : Module.finrank k (ρ.IntertwiningMap ρ) = 1 :=
    (FDRep.endIntertwiningAlgEquiv (FDRep.of ρ)).toLinearEquiv.finrank_eq.symm.trans <|
      (End.linearEquiv (R := k) (X := FDRep.of ρ)).finrank_eq.trans hfinHom
  have hne : (1 : ρ.IntertwiningMap ρ) ≠ 0 := by
    intro h0
    have : Nontrivial V := nontrivial_of_fdrepSimple ρ
    obtain ⟨v, hv⟩ := exists_ne (0 : V)
    exact hv (by simpa using DFunLike.congr_fun h0 v)
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_ne_zero' (1 : ρ.IntertwiningMap ρ) hne).mp hfin f
  refine ⟨c, ?_, ?_⟩
  · simpa [Algebra.algebraMap_eq_smul_one] using hc.symm
  · intro d hd
    have hsmul : c • (1 : ρ.IntertwiningMap ρ) = d • (1 : ρ.IntertwiningMap ρ) := by
      rw [hc, hd, Algebra.algebraMap_eq_smul_one]
    exact (smul_left_injective k hne hsmul).symm

/-- **Schur's lemma for unbundled endomorphisms**: if `FDRep.of ρ` is simple over an
algebraically closed field `k`, then every `G`-equivariant `k`-linear map `f : V →ₗ[k] V` is a
scalar multiple `c • LinearMap.id` for a unique `c : k`. -/
theorem existsUnique_smul_id_of_simple
    {ρ : Representation k G V} [Simple (FDRep.of ρ)]
    {f : V →ₗ[k] V} (hf : ∀ g : G, f ∘ₗ ρ g = ρ g ∘ₗ f) :
    ∃! c : k, f = c • LinearMap.id := by
  obtain ⟨c, hc, huniq⟩ := intertwiningMap_eq_algebraMap_unique_of_simple ⟨f, hf⟩
  refine ⟨c, ?_, ?_⟩
  · have hlin := congrArg IntertwiningMap.toLinearMap hc
    have hone : (1 : ρ.IntertwiningMap ρ) = IntertwiningMap.id ρ := rfl
    simpa [Algebra.algebraMap_eq_smul_one, hone] using hlin
  · intro d hd
    refine huniq d (IntertwiningMap.ext ?_)
    change f = d • LinearMap.id
    exact hd

/-- Canonical `k`-algebra isomorphism `ρ.IntertwiningMap ρ ≃ₐ[k] k` for a simple
finite-dimensional representation `FDRep.of ρ` over an algebraically closed field `k`. -/
noncomputable def simpleIntertwiningAlgEquiv
    (ρ : Representation k G V) [Simple (FDRep.of ρ)] :
    ρ.IntertwiningMap ρ ≃ₐ[k] k :=
  (AlgEquiv.ofBijective (Algebra.ofId k (ρ.IntertwiningMap ρ))
    ⟨fun c d hcd ↦ by
      have hne : (1 : ρ.IntertwiningMap ρ) ≠ 0 := by
        intro h0
        have : Nontrivial V := nontrivial_of_fdrepSimple ρ
        obtain ⟨v, hv⟩ := exists_ne (0 : V)
        exact hv (by simpa using DFunLike.congr_fun h0 v)
      simpa [Algebra.algebraMap_eq_smul_one] using
        smul_left_injective k hne (by simpa [Algebra.ofId_apply] using hcd),
      fun f ↦ by
        obtain ⟨c, hc, -⟩ := intertwiningMap_eq_algebraMap_unique_of_simple f
        exact ⟨c, hc.symm⟩⟩).symm

/-- Inverse evaluation of `Representation.simpleIntertwiningAlgEquiv` sends a scalar `c : k` to
`algebraMap k (ρ.IntertwiningMap ρ) c`. -/
@[simp, grind =]
theorem simpleIntertwiningAlgEquiv_symm_apply
    (ρ : Representation k G V) [Simple (FDRep.of ρ)] (c : k) :
    (simpleIntertwiningAlgEquiv ρ).symm c = algebraMap k (ρ.IntertwiningMap ρ) c :=
  rfl

/-- Applying `Representation.simpleIntertwiningAlgEquiv ρ f` recovers the unique scalar by which
`f` acts on `V`. -/
@[simp, grind =]
theorem simpleIntertwiningAlgEquiv_smul_apply
    (ρ : Representation k G V) [Simple (FDRep.of ρ)]
    (f : ρ.IntertwiningMap ρ) (v : V) :
    simpleIntertwiningAlgEquiv ρ f • v = f v := by
  have h := (simpleIntertwiningAlgEquiv ρ).symm_apply_apply f
  have hv := DFunLike.congr_fun h v
  simp only [simpleIntertwiningAlgEquiv_symm_apply, Algebra.algebraMap_eq_smul_one,
    IntertwiningMap.smul_apply, IntertwiningMap.coe_one, id_eq] at hv
  exact hv

end SchurLemma

/-! ### Factor-preserving centralizer subalgebra and decomposition -/

section FactorPreserving

section General

variable {k G ι : Type*} [CommSemiring k] [Monoid G] [DecidableEq ι]
  {V : ι → Type*} [∀ i, AddCommMonoid (V i)] [∀ i, Module k (V i)]

/-- A `k`-linear endomorphism `f` of `∀ i, V i` *preserves the `i`-th summand* if it sends every
vector supported on coordinate `i` into vectors supported on coordinate `i`. -/
def PreservesFactor (f : (∀ i, V i) →ₗ[k] (∀ i, V i)) (i : ι) : Prop :=
  ∀ (v : V i) (j : ι), j ≠ i → f (Pi.single i v) j = 0

/-- Definitional unfolding of `Representation.PreservesFactor`. -/
theorem preservesFactor_def (f : (∀ i, V i) →ₗ[k] (∀ i, V i)) (i : ι) :
    PreservesFactor f i = (∀ (v : V i) (j : ι), j ≠ i → f (Pi.single i v) j = 0) :=
  rfl

/-- Characterization of `Representation.PreservesFactor`. -/
@[simp, grind =]
theorem preservesFactor_iff {f : (∀ i, V i) →ₗ[k] (∀ i, V i)} {i : ι} :
    PreservesFactor f i ↔ ∀ (v : V i) (j : ι), j ≠ i → f (Pi.single i v) j = 0 :=
  Iff.rfl

/-- Preserving the `i`-th summand is equivalent to mapping the range of `LinearMap.single k V i`
into itself. -/
theorem preservesFactor_iff_map_range_le (f : (∀ i, V i) →ₗ[k] (∀ i, V i)) (i : ι) :
    PreservesFactor f i ↔
      Submodule.map f (LinearMap.range (LinearMap.single k V i)) ≤
        LinearMap.range (LinearMap.single k V i) := by
  constructor
  · intro h y hy
    rcases hy with ⟨_, ⟨v, rfl⟩, rfl⟩
    refine ⟨f (Pi.single i v) i, funext fun j ↦ ?_⟩
    by_cases hji : j = i
    · subst hji; simp
    · change Pi.single i (f (Pi.single i v) i) j = f (Pi.single i v) j
      rw [Pi.single_eq_of_ne hji, h v j hji]
  · intro h v j hji
    have hmem : f (Pi.single i v) ∈ LinearMap.range (LinearMap.single k V i) :=
      h (Submodule.mem_map_of_mem ⟨v, rfl⟩)
    rcases hmem with ⟨w, hw⟩
    have hj := congrFun hw j
    simpa [Pi.single_eq_of_ne hji] using hj.symm

private lemma preservesFactor_pi_single_eq (f : (∀ i, V i) →ₗ[k] (∀ i, V i))
    {i : ι} (hf : PreservesFactor f i) (v : V i) :
    f (Pi.single i v) = Pi.single i (f (Pi.single i v) i) := by
  ext j
  by_cases hji : j = i
  · subst hji; simp
  · rw [hf v j hji, Pi.single_eq_of_ne hji]

/-- The `k`-subalgebra of `G`-equivariant endomorphisms of `Representation.pi ρ` that preserve
each coordinate summand `V i`. -/
def factorPreservingEndSubalgebra (ρ : ∀ i, Representation k G (V i)) :
    Subalgebra k ((Representation.pi ρ).IntertwiningMap (Representation.pi ρ)) where
  carrier := {f | ∀ i, PreservesFactor f.toLinearMap i}
  mul_mem' {f₁ f₂} h₁ h₂ i v j hji := by
    change f₁ (f₂.toLinearMap (Pi.single i v)) j = 0
    rw [preservesFactor_pi_single_eq f₂.toLinearMap (h₂ i) v]
    exact h₁ i (f₂ (Pi.single i v) i) j hji
  one_mem' i v j hji := by
    change Pi.single i v j = 0
    exact Pi.single_eq_of_ne hji v
  add_mem' {f₁ f₂} h₁ h₂ i v j hji := by
    change f₁.toLinearMap (Pi.single i v) j + f₂.toLinearMap (Pi.single i v) j = 0
    rw [h₁ i v j hji, h₂ i v j hji, add_zero]
  zero_mem' _ _ _ _ := rfl
  algebraMap_mem' c i v j hji := by
    change (c • (1 : (Representation.pi ρ).IntertwiningMap (Representation.pi ρ)))
      (Pi.single i v) j = 0
    simp [Pi.single_eq_of_ne hji]

/-- Definitional carrier of `Representation.factorPreservingEndSubalgebra`. -/
theorem factorPreservingEndSubalgebra_def (ρ : ∀ i, Representation k G (V i)) :
    (factorPreservingEndSubalgebra ρ :
        Set ((Representation.pi ρ).IntertwiningMap (Representation.pi ρ))) =
      {f | ∀ i, PreservesFactor f.toLinearMap i} :=
  rfl

/-- Membership characterization for `Representation.factorPreservingEndSubalgebra`. -/
@[simp, grind =]
theorem mem_factorPreservingEndSubalgebra_iff {ρ : ∀ i, Representation k G (V i)}
    {f : (Representation.pi ρ).IntertwiningMap (Representation.pi ρ)} :
    f ∈ factorPreservingEndSubalgebra ρ ↔ ∀ i, PreservesFactor f.toLinearMap i :=
  Iff.rfl

section FiniteIndex

variable [Finite ι]

/-- Canonical `k`-algebra isomorphism identifying `Representation.factorPreservingEndSubalgebra ρ`
with the dependent product of factor endomorphism algebras `∀ i, (ρ i).IntertwiningMap (ρ i)`. -/
noncomputable def factorPreservingEndSubalgebraAlgEquivPi (ρ : ∀ i, Representation k G (V i)) :
    factorPreservingEndSubalgebra ρ ≃ₐ[k] ∀ i, (ρ i).IntertwiningMap (ρ i) where
  toFun f i :=
    ⟨LinearMap.proj i ∘ₗ f.1.toLinearMap ∘ₗ LinearMap.single k V i, fun g ↦ by
      ext v
      have hs : (Pi.single i (ρ i g v) : ∀ j, V j) = Representation.pi ρ g (Pi.single i v) := by
        ext j
        by_cases hji : j = i
        · subst hji; simp
        · simp [hji]
      have hcomm := congrFun (IntertwiningMap.isIntertwining _ _ f.1 g (Pi.single i v)) i
      simpa [hs] using hcomm⟩
  invFun F :=
    ⟨⟨LinearMap.piMap fun i ↦ (F i).toLinearMap, fun g ↦ LinearMap.ext fun x ↦ funext fun i ↦ by
      simpa using IntertwiningMap.isIntertwining _ _ (F i) g (x i)⟩,
      fun i v j hji ↦ by
        change (F j) (Pi.single i v j) = 0
        rw [Pi.single_eq_of_ne hji v, map_zero]⟩
  left_inv f := by
    let := Fintype.ofFinite ι
    refine Subtype.ext <| IntertwiningMap.ext <| LinearMap.ext fun x ↦ funext fun i ↦ ?_
    let g : (∀ j, V j) →ₗ[k] V i := LinearMap.proj i ∘ₗ f.1.toLinearMap
    change g (Pi.single i (x i)) = g x
    have hx : x = ∑ j : ι, Pi.single j (x j) := (Finset.univ_sum_single x).symm
    calc
      g (Pi.single i (x i)) = ∑ j : ι, g (Pi.single j (x j)) :=
        (Finset.sum_eq_single i (fun j _ hji ↦ f.2 j (x j) i hji.symm)
          (fun hi ↦ (hi (Finset.mem_univ i)).elim)).symm
      _ = g (∑ j : ι, Pi.single j (x j)) := (map_sum g _ _).symm
      _ = g x := congrArg g hx.symm
  right_inv F := funext fun i ↦ IntertwiningMap.ext <| LinearMap.ext fun v ↦ by
    change (F i) (Pi.single i v i) = F i v
    simp
  map_mul' f₁ f₂ := funext fun i ↦ IntertwiningMap.ext <| LinearMap.ext fun v ↦ by
    change f₁.1 (f₂.1.toLinearMap (Pi.single i v)) i =
      f₁.1 (Pi.single i (f₂.1 (Pi.single i v) i)) i
    rw [preservesFactor_pi_single_eq f₂.1.toLinearMap (f₂.2 i) v]
    rfl
  map_add' _ _ := funext fun _ ↦ IntertwiningMap.ext <| LinearMap.ext fun _ ↦ rfl
  commutes' c := funext fun i ↦ IntertwiningMap.ext <| LinearMap.ext fun v ↦ by
    change (algebraMap k ((Representation.pi ρ).IntertwiningMap (Representation.pi ρ)) c)
      (Pi.single i v) i =
        (algebraMap k ((ρ i).IntertwiningMap (ρ i)) c) v
    simp [Algebra.algebraMap_eq_smul_one]

/-- Coordinatewise evaluation of `Representation.factorPreservingEndSubalgebraAlgEquivPi`. -/
@[simp, grind =]
theorem factorPreservingEndSubalgebraAlgEquivPi_apply_apply
    (ρ : ∀ i, Representation k G (V i)) (f : factorPreservingEndSubalgebra ρ)
    (i : ι) (v : V i) :
    factorPreservingEndSubalgebraAlgEquivPi ρ f i v = f.1 (Pi.single i v) i :=
  rfl

/-- Inverse evaluation of `Representation.factorPreservingEndSubalgebraAlgEquivPi`. -/
@[simp, grind =]
theorem factorPreservingEndSubalgebraAlgEquivPi_symm_apply_apply
    (ρ : ∀ i, Representation k G (V i)) (F : ∀ i, (ρ i).IntertwiningMap (ρ i))
    (x : ∀ i, V i) (i : ι) :
    ((factorPreservingEndSubalgebraAlgEquivPi ρ).symm F).1 x i = F i (x i) :=
  rfl

end FiniteIndex

end General

section SubsetSplit

universe u v

variable {k : Type u} {G : Type v} {ι : Type*} [Field k] [IsAlgClosed k] [Monoid G]
  [Finite ι] [DecidableEq ι]
  {V : ι → Type u} [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)]
  [∀ i, FiniteDimensional k (V i)]

/-- **Factor-preserving centralizer decomposition**: given a subset `I : Set ι` of indices whose
factors `FDRep.of (ρ i)` are simple over an algebraically closed field `k`, the factor-preserving
centralizer subalgebra is canonically `k`-algebra isomorphic to
`((i : I) → k) × ((j : ↥Iᶜ) → (ρ j).IntertwiningMap (ρ j))`. -/
noncomputable def factorPreservingEndSubalgebraAlgEquivProd
    (ρ : ∀ i, Representation k G (V i)) (I : Set ι)
    (hI : ∀ i ∈ I, Simple (FDRep.of (ρ i))) :
    factorPreservingEndSubalgebra ρ ≃ₐ[k]
      ((i : I) → k) × ((j : ↥Iᶜ) → (ρ j).IntertwiningMap (ρ j)) where
  toFun f :=
    (fun i ↦
      have := hI i.1 i.2
      simpleIntertwiningAlgEquiv (ρ i.1) (factorPreservingEndSubalgebraAlgEquivPi ρ f i.1),
     fun j ↦ factorPreservingEndSubalgebraAlgEquivPi ρ f j.1)
  invFun p :=
    (factorPreservingEndSubalgebraAlgEquivPi ρ).symm fun i ↦ by
      classical
      exact if hi : i ∈ I then
        have := hI i hi
        (simpleIntertwiningAlgEquiv (ρ i)).symm (p.1 ⟨i, hi⟩)
      else p.2 ⟨i, hi⟩
  left_inv f := by
    classical
    apply (factorPreservingEndSubalgebraAlgEquivPi ρ).injective
    rw [AlgEquiv.apply_symm_apply]
    funext i
    split_ifs with hi
    · have := hI i hi
      exact (simpleIntertwiningAlgEquiv (ρ i)).symm_apply_apply _
    · rfl
  right_inv p := by
    classical
    refine Prod.ext (funext fun i ↦ ?_) (funext fun j ↦ ?_)
    · have := hI i.1 i.2
      dsimp only
      rw [AlgEquiv.apply_symm_apply]
      split_ifs with hi
      · exact (simpleIntertwiningAlgEquiv (ρ i.1)).apply_symm_apply (p.1 i)
      · exact (hi i.2).elim
    · dsimp only
      rw [AlgEquiv.apply_symm_apply]
      split_ifs with hj
      · exact (j.2 hj).elim
      · rfl
  map_mul' f₁ f₂ := Prod.ext
    (funext fun i ↦ by
      have := hI i.1 i.2
      change simpleIntertwiningAlgEquiv (ρ i.1)
          (factorPreservingEndSubalgebraAlgEquivPi ρ (f₁ * f₂) i.1) = _
      rw [map_mul]
      exact map_mul (simpleIntertwiningAlgEquiv (ρ i.1)) _ _)
    (funext fun j ↦ by
      change factorPreservingEndSubalgebraAlgEquivPi ρ (f₁ * f₂) j.1 = _
      rw [map_mul]
      rfl)
  map_add' f₁ f₂ := Prod.ext
    (funext fun i ↦ by
      have := hI i.1 i.2
      change simpleIntertwiningAlgEquiv (ρ i.1)
          (factorPreservingEndSubalgebraAlgEquivPi ρ (f₁ + f₂) i.1) = _
      rw [map_add]
      exact map_add (simpleIntertwiningAlgEquiv (ρ i.1)) _ _)
    (funext fun j ↦ by
      change factorPreservingEndSubalgebraAlgEquivPi ρ (f₁ + f₂) j.1 = _
      rw [map_add]
      rfl)
  commutes' c := Prod.ext
    (funext fun i ↦ by
      have := hI i.1 i.2
      change simpleIntertwiningAlgEquiv (ρ i.1)
          (factorPreservingEndSubalgebraAlgEquivPi ρ
            (algebraMap k (factorPreservingEndSubalgebra ρ) c) i.1) = c
      rw [AlgEquiv.commutes]
      exact (simpleIntertwiningAlgEquiv (ρ i.1)).commutes c)
    (funext fun j ↦ by
      change factorPreservingEndSubalgebraAlgEquivPi ρ
          (algebraMap k (factorPreservingEndSubalgebra ρ) c) j.1 = _
      rw [AlgEquiv.commutes]
      rfl)

/-- First-component (simple factor scalar) evaluation of
`Representation.factorPreservingEndSubalgebraAlgEquivProd`. -/
@[simp, grind =]
theorem factorPreservingEndSubalgebraAlgEquivProd_apply_fst_smul
    (ρ : ∀ i, Representation k G (V i)) (I : Set ι)
    (hI : ∀ i ∈ I, Simple (FDRep.of (ρ i)))
    (f : factorPreservingEndSubalgebra ρ) (i : I) (v : V i.1) :
    (factorPreservingEndSubalgebraAlgEquivProd ρ I hI f).1 i • v =
      f.1 (Pi.single i.1 v) i.1 := by
  have := hI i.1 i.2
  exact (simpleIntertwiningAlgEquiv_smul_apply (ρ i.1)
    (factorPreservingEndSubalgebraAlgEquivPi ρ f i.1) v).trans
    (factorPreservingEndSubalgebraAlgEquivPi_apply_apply ρ f i.1 v)

/-- Second-component (remaining factor endomorphism) evaluation of
`Representation.factorPreservingEndSubalgebraAlgEquivProd`. -/
@[simp, grind =]
theorem factorPreservingEndSubalgebraAlgEquivProd_apply_snd_apply
    (ρ : ∀ i, Representation k G (V i)) (I : Set ι)
    (hI : ∀ i ∈ I, Simple (FDRep.of (ρ i)))
    (f : factorPreservingEndSubalgebra ρ) (j : ↥Iᶜ) (v : V j.1) :
    (factorPreservingEndSubalgebraAlgEquivProd ρ I hI f).2 j v =
      f.1 (Pi.single j.1 v) j.1 :=
  rfl

/-- Inverse evaluation of `Representation.factorPreservingEndSubalgebraAlgEquivProd` at an index
`i ∈ I`. -/
@[simp, grind =]
theorem factorPreservingEndSubalgebraAlgEquivProd_symm_apply_of_mem
    (ρ : ∀ i, Representation k G (V i)) (I : Set ι)
    (hI : ∀ i ∈ I, Simple (FDRep.of (ρ i)))
    (p : ((i : I) → k) × ((j : ↥Iᶜ) → (ρ j).IntertwiningMap (ρ j)))
    (x : ∀ i, V i) {i : ι} (hi : i ∈ I) :
    ((factorPreservingEndSubalgebraAlgEquivProd ρ I hI).symm p).1 x i =
      p.1 ⟨i, hi⟩ • x i := by
  classical
  have := hI i hi
  change ((factorPreservingEndSubalgebraAlgEquivPi ρ).symm _).1 x i = _
  rw [factorPreservingEndSubalgebraAlgEquivPi_symm_apply_apply]
  split_ifs
  simp [Algebra.algebraMap_eq_smul_one]

/-- Inverse evaluation of `Representation.factorPreservingEndSubalgebraAlgEquivProd` at an index
`i ∉ I`. -/
@[simp, grind =]
theorem factorPreservingEndSubalgebraAlgEquivProd_symm_apply_of_not_mem
    (ρ : ∀ i, Representation k G (V i)) (I : Set ι)
    (hI : ∀ i ∈ I, Simple (FDRep.of (ρ i)))
    (p : ((i : I) → k) × ((j : ↥Iᶜ) → (ρ j).IntertwiningMap (ρ j)))
    (x : ∀ i, V i) {i : ι} (hi : i ∉ I) :
    ((factorPreservingEndSubalgebraAlgEquivProd ρ I hI).symm p).1 x i =
      p.2 ⟨i, hi⟩ (x i) := by
  classical
  change ((factorPreservingEndSubalgebraAlgEquivPi ρ).symm _).1 x i = _
  rw [factorPreservingEndSubalgebraAlgEquivPi_symm_apply_apply]
  split_ifs
  rfl

end SubsetSplit

end FactorPreserving

/-! ### Pairwise non-isomorphic simple factors theorem -/

section PairwiseNonIso

section BlockScalarMap

variable {k G ι : Type*} [CommSemiring k] [Monoid G]
  {V : ι → Type*} [∀ i, AddCommMonoid (V i)] [∀ i, Module k (V i)]

/-- The `G`-equivariant block-scalar endomorphism of `Representation.pi ρ` acting on each
coordinate `V i` by scalar multiplication by `c i : k`. -/
def blockScalarIntertwining (ρ : ∀ i, Representation k G (V i)) (c : ι → k) :
    (Representation.pi ρ).IntertwiningMap (Representation.pi ρ) where
  toLinearMap := LinearMap.piMap fun i ↦ c i • LinearMap.id
  isIntertwining' g := LinearMap.ext fun x ↦ funext fun i ↦ by
    simp

/-- Definitional expansion of `Representation.blockScalarIntertwining`. -/
theorem blockScalarIntertwining_toLinearMap (ρ : ∀ i, Representation k G (V i)) (c : ι → k) :
    (blockScalarIntertwining ρ c).toLinearMap = LinearMap.piMap fun i ↦ c i • LinearMap.id :=
  rfl

/-- Coordinatewise evaluation of `Representation.blockScalarIntertwining`. -/
@[simp, grind =]
theorem blockScalarIntertwining_apply (ρ : ∀ i, Representation k G (V i)) (c : ι → k)
    (x : ∀ i, V i) (i : ι) :
    blockScalarIntertwining ρ c x i = c i • x i :=
  rfl

end BlockScalarMap

section SimpleCollapse

universe u v

section WithDecidableEq

variable {k : Type u} {G : Type v} {ι : Type*} [Field k] [IsAlgClosed k] [Monoid G]
  [DecidableEq ι]
  {V : ι → Type u} [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)]
  [∀ i, FiniteDimensional k (V i)]

private lemma pi_offDiag_intertwining_zero
    {ρ : ∀ i, Representation k G (V i)} [∀ i, Simple (FDRep.of (ρ i))]
    (hpair : Pairwise fun i j ↦ IsEmpty (FDRep.of (ρ i) ≅ FDRep.of (ρ j)))
    (f : (Representation.pi ρ).IntertwiningMap (Representation.pi ρ))
    {i j : ι} (hji : j ≠ i) :
    LinearMap.proj j ∘ₗ f.toLinearMap ∘ₗ LinearMap.single k V i = 0 := by
  have hcomm : ∀ g : G,
      (LinearMap.proj j ∘ₗ f.toLinearMap ∘ₗ LinearMap.single k V i) ∘ₗ ρ i g =
        ρ j g ∘ₗ (LinearMap.proj j ∘ₗ f.toLinearMap ∘ₗ LinearMap.single k V i) := by
    intro g
    ext v
    have hs : (Pi.single i (ρ i g v) : ∀ l, V l) = Representation.pi ρ g (Pi.single i v) := by
      ext l
      by_cases hli : l = i
      · subst hli; simp
      · simp [hli]
    simpa [hs] using congrFun (IntertwiningMap.isIntertwining _ _ f g (Pi.single i v)) j
  exact linearMap_eq_zero_of_isEmpty_fdrepIso (hpair hji.symm) hcomm

/-- When all factors `FDRep.of (ρ i)` are simple and pairwise non-isomorphic over an
algebraically closed field `k`, every `G`-equivariant endomorphism of `Representation.pi ρ`
preserves every summand `V i`. -/
theorem preservesFactor_of_pairwise_not_iso
    {ρ : ∀ i, Representation k G (V i)} [∀ i, Simple (FDRep.of (ρ i))]
    (hpair : Pairwise fun i j ↦ IsEmpty (FDRep.of (ρ i) ≅ FDRep.of (ρ j)))
    (f : (Representation.pi ρ).IntertwiningMap (Representation.pi ρ)) (i : ι) :
    PreservesFactor f.toLinearMap i := fun v j hji ↦ by
  simpa using LinearMap.congr_fun (pi_offDiag_intertwining_zero hpair f hji) v

/-- Under pairwise non-isomorphic simple factors, the factor-preserving centralizer subalgebra
equals the full equivariant endomorphism algebra `⊤`. -/
theorem factorPreservingEndSubalgebra_eq_top_of_pairwise_not_iso
    (ρ : ∀ i, Representation k G (V i)) [∀ i, Simple (FDRep.of (ρ i))]
    (hpair : Pairwise fun i j ↦ IsEmpty (FDRep.of (ρ i) ≅ FDRep.of (ρ j))) :
    factorPreservingEndSubalgebra ρ = ⊤ :=
  eq_top_iff.mpr fun f _ i ↦ preservesFactor_of_pairwise_not_iso hpair f i

variable [Finite ι]

/-- Canonical `k`-algebra isomorphism `(Representation.pi ρ).IntertwiningMap (Representation.pi ρ)
≃ₐ[k] (ι → k)` for pairwise non-isomorphic simple finite-dimensional representations over an
algebraically closed field `k`. -/
noncomputable def piIntertwiningAlgEquivPi
    (ρ : ∀ i, Representation k G (V i)) [∀ i, Simple (FDRep.of (ρ i))]
    (hpair : Pairwise fun i j ↦ IsEmpty (FDRep.of (ρ i) ≅ FDRep.of (ρ j))) :
    (Representation.pi ρ).IntertwiningMap (Representation.pi ρ) ≃ₐ[k] (ι → k) where
  toFun f i :=
    simpleIntertwiningAlgEquiv (ρ i)
      (factorPreservingEndSubalgebraAlgEquivPi ρ
        ⟨f, fun j ↦ preservesFactor_of_pairwise_not_iso hpair f j⟩ i)
  invFun c := blockScalarIntertwining ρ c
  left_inv f := by
    let := Fintype.ofFinite ι
    apply IntertwiningMap.ext
    apply LinearMap.ext
    intro x
    funext i
    have hf : f ∈ factorPreservingEndSubalgebra ρ := fun j ↦
      preservesFactor_of_pairwise_not_iso hpair f j
    have hdiag : f.toLinearMap (Pi.single i (x i)) i = f.toLinearMap x i := by
      let g : (∀ j, V j) →ₗ[k] V i := LinearMap.proj i ∘ₗ f.toLinearMap
      change g (Pi.single i (x i)) = g x
      have hx : x = ∑ j : ι, Pi.single j (x j) := (Finset.univ_sum_single x).symm
      calc
        g (Pi.single i (x i)) = ∑ j : ι, g (Pi.single j (x j)) :=
          (Finset.sum_eq_single i (fun j _ hji ↦ hf j (x j) i hji.symm)
            (fun hi ↦ (hi (Finset.mem_univ i)).elim)).symm
        _ = g (∑ j : ι, Pi.single j (x j)) := (map_sum g _ _).symm
        _ = g x := congrArg g hx.symm
    change simpleIntertwiningAlgEquiv (ρ i)
        (factorPreservingEndSubalgebraAlgEquivPi ρ ⟨f, hf⟩ i) • x i = f.toLinearMap x i
    rw [simpleIntertwiningAlgEquiv_smul_apply, factorPreservingEndSubalgebraAlgEquivPi_apply_apply]
    exact hdiag
  right_inv c := funext fun i ↦ by
    apply (simpleIntertwiningAlgEquiv (ρ i)).symm.injective
    rw [AlgEquiv.symm_apply_apply]
    apply IntertwiningMap.ext
    apply LinearMap.ext
    intro v
    have hlhs : (factorPreservingEndSubalgebraAlgEquivPi ρ
        ⟨blockScalarIntertwining ρ c, fun j ↦
          preservesFactor_of_pairwise_not_iso hpair (blockScalarIntertwining ρ c) j⟩ i) v =
        c i • v := by
      rw [factorPreservingEndSubalgebraAlgEquivPi_apply_apply]
      simp
    have hrhs : ((simpleIntertwiningAlgEquiv (ρ i)).symm (c i)) v = c i • v := by
      simp [Algebra.algebraMap_eq_smul_one]
    exact hlhs.trans hrhs.symm
  map_mul' f₁ f₂ := funext fun i ↦ by
    have h1 : f₁ ∈ factorPreservingEndSubalgebra ρ := fun j ↦
      preservesFactor_of_pairwise_not_iso hpair f₁ j
    have h2 : f₂ ∈ factorPreservingEndSubalgebra ρ := fun j ↦
      preservesFactor_of_pairwise_not_iso hpair f₂ j
    have h12 : f₁ * f₂ ∈ factorPreservingEndSubalgebra ρ :=
      (factorPreservingEndSubalgebra ρ).mul_mem h1 h2
    have hmul : (⟨f₁ * f₂, h12⟩ : factorPreservingEndSubalgebra ρ) = ⟨f₁, h1⟩ * ⟨f₂, h2⟩ := rfl
    change simpleIntertwiningAlgEquiv (ρ i)
        (factorPreservingEndSubalgebraAlgEquivPi ρ ⟨f₁ * f₂, h12⟩ i) = _
    rw [hmul, map_mul]
    exact map_mul (simpleIntertwiningAlgEquiv (ρ i)) _ _
  map_add' f₁ f₂ := funext fun i ↦ by
    have h1 : f₁ ∈ factorPreservingEndSubalgebra ρ := fun j ↦
      preservesFactor_of_pairwise_not_iso hpair f₁ j
    have h2 : f₂ ∈ factorPreservingEndSubalgebra ρ := fun j ↦
      preservesFactor_of_pairwise_not_iso hpair f₂ j
    have h12 : f₁ + f₂ ∈ factorPreservingEndSubalgebra ρ :=
      (factorPreservingEndSubalgebra ρ).add_mem h1 h2
    have hadd : (⟨f₁ + f₂, h12⟩ : factorPreservingEndSubalgebra ρ) = ⟨f₁, h1⟩ + ⟨f₂, h2⟩ := rfl
    change simpleIntertwiningAlgEquiv (ρ i)
        (factorPreservingEndSubalgebraAlgEquivPi ρ ⟨f₁ + f₂, h12⟩ i) = _
    rw [hadd, map_add]
    exact map_add (simpleIntertwiningAlgEquiv (ρ i)) _ _
  commutes' c := funext fun i ↦ by
    have hc : algebraMap k ((Representation.pi ρ).IntertwiningMap (Representation.pi ρ)) c ∈
        factorPreservingEndSubalgebra ρ :=
      (factorPreservingEndSubalgebra ρ).algebraMap_mem c
    have halg : (⟨algebraMap k ((Representation.pi ρ).IntertwiningMap (Representation.pi ρ)) c,
        hc⟩ : factorPreservingEndSubalgebra ρ) =
          algebraMap k (factorPreservingEndSubalgebra ρ) c := rfl
    change simpleIntertwiningAlgEquiv (ρ i)
        (factorPreservingEndSubalgebraAlgEquivPi ρ ⟨_, hc⟩ i) = c
    rw [halg, AlgEquiv.commutes]
    exact (simpleIntertwiningAlgEquiv (ρ i)).commutes c

/-- Inverse evaluation of `Representation.piIntertwiningAlgEquivPi` sends `c : ι → k` to
`Representation.blockScalarIntertwining ρ c`. -/
@[simp, grind =]
theorem piIntertwiningAlgEquivPi_symm_apply
    (ρ : ∀ i, Representation k G (V i)) [∀ i, Simple (FDRep.of (ρ i))]
    (hpair : Pairwise fun i j ↦ IsEmpty (FDRep.of (ρ i) ≅ FDRep.of (ρ j)))
    (c : ι → k) :
    (piIntertwiningAlgEquivPi ρ hpair).symm c = blockScalarIntertwining ρ c :=
  rfl

/-- Scalar evaluation of `Representation.piIntertwiningAlgEquivPi ρ hpair f` recovers the action
of `f` on every coordinate. -/
theorem piIntertwiningAlgEquivPi_smul_apply
    (ρ : ∀ i, Representation k G (V i)) [∀ i, Simple (FDRep.of (ρ i))]
    (hpair : Pairwise fun i j ↦ IsEmpty (FDRep.of (ρ i) ≅ FDRep.of (ρ j)))
    (f : (Representation.pi ρ).IntertwiningMap (Representation.pi ρ))
    (x : ∀ i, V i) (i : ι) :
    piIntertwiningAlgEquivPi ρ hpair f i • x i = f x i := by
  have h := (piIntertwiningAlgEquivPi ρ hpair).symm_apply_apply f
  rw [piIntertwiningAlgEquivPi_symm_apply] at h
  exact congrFun (DFunLike.congr_fun h x) i

end WithDecidableEq

variable {k : Type u} {G : Type v} {ι : Type*} [Field k] [IsAlgClosed k] [Monoid G]
  {V : ι → Type u} [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)]
  [∀ i, FiniteDimensional k (V i)] [Finite ι]

/-- **Pairwise non-isomorphic simple factors theorem**: every `G`-equivariant endomorphism
`f : (∀ i, V i) →ₗ[k] (∀ i, V i)` acts as a unique scalar tuple `c : ι → k` across the factors. -/
theorem existsUnique_blockScalar_of_pairwise_not_iso
    (ρ : ∀ i, Representation k G (V i)) [∀ i, Simple (FDRep.of (ρ i))]
    (hpair : Pairwise fun i j ↦ IsEmpty (FDRep.of (ρ i) ≅ FDRep.of (ρ j)))
    {f : (∀ i, V i) →ₗ[k] (∀ i, V i)}
    (hf : ∀ g : G, f ∘ₗ Representation.pi ρ g = Representation.pi ρ g ∘ₗ f) :
    ∃! c : ι → k, ∀ x i, f x i = c i • x i := by
  classical
  refine ⟨piIntertwiningAlgEquivPi ρ hpair ⟨f, hf⟩,
    fun x i ↦ (piIntertwiningAlgEquivPi_smul_apply ρ hpair ⟨f, hf⟩ x i).symm, fun d hd ↦ ?_⟩
  ext i
  have : Nontrivial (V i) := nontrivial_of_fdrepSimple (ρ i)
  obtain ⟨v, hv⟩ := exists_ne (0 : V i)
  have heq : d i • v = piIntertwiningAlgEquivPi ρ hpair ⟨f, hf⟩ i • v := by
    have h1 := hd (Pi.single i v) i
    have h2 := piIntertwiningAlgEquivPi_smul_apply ρ hpair ⟨f, hf⟩ (Pi.single i v) i
    simp only [Pi.single_eq_same] at h1 h2
    exact h1.symm.trans h2.symm
  exact smul_left_injective k hv heq

end SimpleCollapse

end PairwiseNonIso

/-! ### Invariance of product filtrations under block-scalar operators -/

section ProductFiltration

section GeneralRing

variable {k G ι : Type*} [CommSemiring k] [Monoid G]
  {V : ι → Type*} [∀ i, AddCommMonoid (V i)] [∀ i, Module k (V i)]

/-- Invertible block-scalar equivariant automorphism of `Representation.pi ρ` attached to a
tuple of units `u : ι → kˣ`. -/
def blockScalarEquiv (ρ : ∀ i, Representation k G (V i)) (u : ι → kˣ) :
    (Representation.pi ρ).Equiv (Representation.pi ρ) where
  toFun x i := (u i : k) • x i
  invFun x i := ((u i)⁻¹ : kˣ) • x i
  left_inv x := funext fun i ↦ by simp [Units.smul_def, ← mul_smul]
  right_inv x := funext fun i ↦ by simp [Units.smul_def, ← mul_smul]
  map_add' x y := funext fun i ↦ smul_add (u i : k) (x i) (y i)
  map_smul' c x := funext fun i ↦ smul_comm (u i : k) c (x i)
  isIntertwining' g := LinearMap.ext fun x ↦ funext fun i ↦ by simp

/-- Pointwise coordinate evaluation of `Representation.blockScalarEquiv`. -/
@[simp, grind =]
theorem blockScalarEquiv_apply (ρ : ∀ i, Representation k G (V i)) (u : ι → kˣ)
    (x : ∀ i, V i) (i : ι) :
    blockScalarEquiv ρ u x i = (u i : k) • x i :=
  rfl

/-- Inverse coordinate evaluation of `Representation.blockScalarEquiv`. -/
@[simp, grind =]
theorem blockScalarEquiv_symm_apply (ρ : ∀ i, Representation k G (V i)) (u : ι → kˣ)
    (x : ∀ i, V i) (i : ι) :
    (blockScalarEquiv ρ u).symm x i = ((u i)⁻¹ : kˣ) • x i :=
  rfl

/-- An element `x` lies in the product filtration `Submodule.pi Set.univ (fun i ↦ F i p)` if and
only if its image under `Representation.blockScalarEquiv ρ u` does. -/
theorem blockScalarEquiv_mem_pi_iff (ρ : ∀ i, Representation k G (V i)) (u : ι → kˣ)
    (F : ∀ i, ℤ → Submodule k (V i)) (p : ℤ) (x : ∀ i, V i) :
    blockScalarEquiv ρ u x ∈ Submodule.pi Set.univ (fun i ↦ F i p) ↔
      x ∈ Submodule.pi Set.univ (fun i ↦ F i p) := by
  simp only [Submodule.mem_pi, Set.mem_univ, forall_true_left, blockScalarEquiv_apply]
  refine ⟨fun h i ↦ ?_, fun h i ↦ (F i p).smul_mem (u i : k) (h i)⟩
  let ui_inv : k := ((u i)⁻¹ : kˣ)
  have hmem := (F i p).smul_mem ui_inv (h i)
  simpa [ui_inv, ← mul_smul] using hmem

/-- **Invariance of product filtrations**: for every family of `ℤ`-indexed filtrations
`F i : ℤ → Submodule k (V i)`, every `p : ℤ`, and every unit scaling tuple `u : ι → kˣ`,
`Representation.blockScalarEquiv ρ u` maps `Submodule.pi Set.univ (fun i ↦ F i p)` onto itself. -/
theorem map_blockScalarEquiv_pi_eq (ρ : ∀ i, Representation k G (V i)) (u : ι → kˣ)
    (F : ∀ i, ℤ → Submodule k (V i)) (p : ℤ) :
    Submodule.map (blockScalarEquiv ρ u).toLinearMap (Submodule.pi Set.univ (fun i ↦ F i p)) =
      Submodule.pi Set.univ (fun i ↦ F i p) := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact (blockScalarEquiv_mem_pi_iff ρ u F p x).mpr hx
  · intro hy
    refine ⟨(blockScalarEquiv ρ u).symm y, ?_, (blockScalarEquiv ρ u).apply_symm_apply y⟩
    have hy' : blockScalarEquiv ρ (fun i ↦ (u i)⁻¹) y ∈ Submodule.pi Set.univ (fun i ↦ F i p) :=
      (blockScalarEquiv_mem_pi_iff ρ (fun i ↦ (u i)⁻¹) F p y).mpr hy
    simpa [blockScalarEquiv_symm_apply] using hy'

/-- The `k`-linear automorphism of `Submodule.pi Set.univ (fun i ↦ F i p)` induced by restricting
`Representation.blockScalarEquiv ρ u`. -/
noncomputable def blockScalarFiltrationEquiv (ρ : ∀ i, Representation k G (V i)) (u : ι → kˣ)
    (F : ∀ i, ℤ → Submodule k (V i)) (p : ℤ) :
    ↥(Submodule.pi Set.univ (fun i ↦ F i p)) ≃ₗ[k]
      ↥(Submodule.pi Set.univ (fun i ↦ F i p)) where
  toFun x := ⟨blockScalarEquiv ρ u x.1, (blockScalarEquiv_mem_pi_iff ρ u F p x.1).mpr x.2⟩
  invFun x :=
    ⟨(blockScalarEquiv ρ u).symm x.1, by
      have hx' :=
        (blockScalarEquiv_mem_pi_iff ρ (fun i ↦ (u i)⁻¹) F p x.1).mpr x.2
      simpa [blockScalarEquiv_symm_apply] using hx'⟩
  left_inv x := Subtype.ext ((blockScalarEquiv ρ u).symm_apply_apply x.1)
  right_inv x := Subtype.ext ((blockScalarEquiv ρ u).apply_symm_apply x.1)
  map_add' x y := Subtype.ext (map_add (blockScalarEquiv ρ u) x.1 y.1)
  map_smul' c x := Subtype.ext (map_smul (blockScalarEquiv ρ u) c x.1)

/-- Pointwise evaluation of `Representation.blockScalarFiltrationEquiv`. -/
@[simp, grind =]
theorem blockScalarFiltrationEquiv_apply (ρ : ∀ i, Representation k G (V i)) (u : ι → kˣ)
    (F : ∀ i, ℤ → Submodule k (V i)) (p : ℤ)
    (x : ↥(Submodule.pi Set.univ (fun i ↦ F i p))) (i : ι) :
    (blockScalarFiltrationEquiv ρ u F p x).1 i = (u i : k) • x.1 i :=
  rfl

/-- Inverse pointwise evaluation of `Representation.blockScalarFiltrationEquiv`. -/
@[simp, grind =]
theorem blockScalarFiltrationEquiv_symm_apply (ρ : ∀ i, Representation k G (V i)) (u : ι → kˣ)
    (F : ∀ i, ℤ → Submodule k (V i)) (p : ℤ)
    (x : ↥(Submodule.pi Set.univ (fun i ↦ F i p))) (i : ι) :
    ((blockScalarFiltrationEquiv ρ u F p).symm x).1 i = ((u i)⁻¹ : kˣ) • x.1 i :=
  rfl

end GeneralRing

section SimpleAutPreservation

universe u v

variable {k : Type u} {G : Type v} {ι : Type*} [Field k] [IsAlgClosed k] [Monoid G]
  [Finite ι]
  {V : ι → Type u} [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)]
  [∀ i, FiniteDimensional k (V i)]

/-- **Equivariant automorphisms preserve every product filtration**: if all factors `FDRep.of (ρ i)`
are simple and pairwise non-isomorphic over an algebraically closed field `k`, then every
equivariant automorphism `e : (Representation.pi ρ).Equiv (Representation.pi ρ)` equals
`Representation.blockScalarEquiv ρ u` for a unique `u : ι → kˣ`, and therefore maps
`Submodule.pi Set.univ (fun i ↦ F i p)` onto itself for every filtration family `F` and `p : ℤ`. -/
theorem equiv_preserves_pi_filtration_of_pairwise_not_iso
    (ρ : ∀ i, Representation k G (V i)) [∀ i, Simple (FDRep.of (ρ i))]
    (hpair : Pairwise fun i j ↦ IsEmpty (FDRep.of (ρ i) ≅ FDRep.of (ρ j)))
    (e : (Representation.pi ρ).Equiv (Representation.pi ρ))
    (F : ∀ i, ℤ → Submodule k (V i)) :
    (∃! u : ι → kˣ, e = blockScalarEquiv ρ u) ∧
      ∀ p : ℤ, Submodule.map e.toLinearMap (Submodule.pi Set.univ (fun i ↦ F i p)) =
        Submodule.pi Set.univ (fun i ↦ F i p) := by
  classical
  let c : ι → k := piIntertwiningAlgEquivPi ρ hpair e.toIntertwiningMap
  let d : ι → k := piIntertwiningAlgEquivPi ρ hpair e.symm.toIntertwiningMap
  have hc (x : ∀ i, V i) (i : ι) : c i • x i = e x i :=
    piIntertwiningAlgEquivPi_smul_apply ρ hpair e.toIntertwiningMap x i
  have hd (x : ∀ i, V i) (i : ι) : d i • x i = e.symm x i :=
    piIntertwiningAlgEquivPi_smul_apply ρ hpair e.symm.toIntertwiningMap x i
  have hmul (i : ι) : c i * d i = 1 := by
    have : Nontrivial (V i) := nontrivial_of_fdrepSimple (ρ i)
    obtain ⟨v, hv⟩ := exists_ne (0 : V i)
    have hsymm : e.symm (Pi.single i v) = Pi.single i (d i • v) := by
      ext j
      by_cases hj : j = i
      · subst hj; simpa using (hd (Pi.single j v) j).symm
      · rw [← hd (Pi.single i v) j, Pi.single_eq_of_ne hj, smul_zero, Pi.single_eq_of_ne hj]
    have hev : (c i * d i) • v = v := by
      calc
        (c i * d i) • v = c i • (d i • v) := mul_smul (c i) (d i) v
        _ = c i • (Pi.single i (d i • v) i) := by simp
        _ = e (Pi.single i (d i • v)) i := hc (Pi.single i (d i • v)) i
        _ = e (e.symm (Pi.single i v)) i := by rw [hsymm]
        _ = v := by simp
    exact smul_left_injective k hv (by simpa using hev)
  have hmul' (i : ι) : d i * c i = 1 := mul_comm (c i) (d i) ▸ hmul i
  let u : ι → kˣ := fun i ↦ ⟨c i, d i, hmul i, hmul' i⟩
  have heu : e = blockScalarEquiv ρ u := by
    ext x i
    exact (hc x i).symm
  refine ⟨⟨u, heu, fun u' hu' ↦ funext fun i ↦ Units.ext ?_⟩, fun p ↦ ?_⟩
  · have : Nontrivial (V i) := nontrivial_of_fdrepSimple (ρ i)
    obtain ⟨v, hv⟩ := exists_ne (0 : V i)
    have hEq : (u' i : k) • v = (u i : k) • v := by
      have h1 := congrFun (DFunLike.congr_fun heu (Pi.single i v)) i
      have h2 := congrFun (DFunLike.congr_fun hu' (Pi.single i v)) i
      simpa using h2.symm.trans h1
    exact smul_left_injective k hv hEq
  · rw [heu]
    exact map_blockScalarEquiv_pi_eq ρ u F p

end SimpleAutPreservation

end ProductFiltration

/-! ### Explicit `[Nontrivial]` positive and negative witnesses over `ℂ` -/

section ComplexWitnesses

private lemma complex_I_pow_four : (Complex.I : ℂ) ^ 4 = 1 := by
  simp [pow_succ]

private lemma complex_I_zmod_add (a b : ZMod 4) :
    (Complex.I : ℂ) ^ (a + b).val = Complex.I ^ a.val * Complex.I ^ b.val := by
  rw [ZMod.val_add, ← pow_eq_pow_mod _ complex_I_pow_four, pow_add]

private lemma complex_I_zmod_neg (a : ZMod 4) :
    (Complex.I : ℂ) ^ (-a).val = (Complex.I ^ a.val)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← complex_I_zmod_add, neg_add_cancel, ZMod.val_zero, pow_zero]

private lemma complex_I_zmod_sub (a b : ZMod 4) :
    (Complex.I : ℂ) ^ (a - b).val = Complex.I ^ a.val * (Complex.I ^ b.val)⁻¹ := by
  rw [sub_eq_add_neg, complex_I_zmod_add, complex_I_zmod_neg]

/-- Two-dimensional irreducible `ℂ`-representation of `DihedralGroup 4` on `Fin 2 → ℂ`,
where rotations `r k` act diagonally by `(i^k, i^{-k})` and reflections `sr k` swap coordinates
with weights `(i^{-k}, i^k)`. -/
noncomputable def dihedralFourRep : Representation ℂ (DihedralGroup 4) (Fin 2 → ℂ) where
  toFun
    | .r k =>
      { toFun := fun x ↦ ![Complex.I ^ k.val * x 0, (Complex.I ^ k.val)⁻¹ * x 1]
        map_add' := fun x y ↦ by ext i; fin_cases i <;> simp [mul_add]
        map_smul' := fun c x ↦ by ext i; fin_cases i <;> simp <;> ring }
    | .sr k =>
      { toFun := fun x ↦ ![(Complex.I ^ k.val)⁻¹ * x 1, Complex.I ^ k.val * x 0]
        map_add' := fun x y ↦ by ext i; fin_cases i <;> simp [mul_add]
        map_smul' := fun c x ↦ by ext i; fin_cases i <;> simp <;> ring }
  map_one' := by
    rw [DihedralGroup.one_def]
    ext x i
    fin_cases i <;> simp
  map_mul' g₁ g₂ := by
    cases g₁ with
    | r a =>
      cases g₂ with
      | r b =>
        ext x i
        fin_cases i <;> simp [complex_I_zmod_add] <;> ring
      | sr b =>
        ext x i
        fin_cases i <;> simp [complex_I_zmod_sub] <;> ring
    | sr a =>
      cases g₂ with
      | r b =>
        ext x i
        fin_cases i <;> simp [complex_I_zmod_add] <;> ring
      | sr b =>
        ext x i
        fin_cases i <;> simp [complex_I_zmod_sub] <;> ring

/-- Action of rotations `DihedralGroup.r k` under `Representation.dihedralFourRep`. -/
@[simp, grind =]
theorem dihedralFourRep_r_apply (k : ZMod 4) (x : Fin 2 → ℂ) :
    dihedralFourRep (DihedralGroup.r k) x =
      ![Complex.I ^ k.val * x 0, (Complex.I ^ k.val)⁻¹ * x 1] :=
  rfl

/-- Action of reflections `DihedralGroup.sr k` under `Representation.dihedralFourRep`. -/
@[simp, grind =]
theorem dihedralFourRep_sr_apply (k : ZMod 4) (x : Fin 2 → ℂ) :
    dihedralFourRep (DihedralGroup.sr k) x =
      ![(Complex.I ^ k.val)⁻¹ * x 1, Complex.I ^ k.val * x 0] :=
  rfl

/-- Action of `DihedralGroup.r 1` under `Representation.dihedralFourRep`. -/
theorem dihedralFourRep_r_one (x : Fin 2 → ℂ) :
    dihedralFourRep (DihedralGroup.r 1) x = ![Complex.I * x 0, -Complex.I * x 1] := by
  ext i
  fin_cases i <;>
    simp [show (1 : ZMod 4).val = 1 from rfl, Complex.inv_I]

/-- Action of `DihedralGroup.sr 0` under `Representation.dihedralFourRep`. -/
theorem dihedralFourRep_sr_zero (x : Fin 2 → ℂ) :
    dihedralFourRep (DihedralGroup.sr 0) x = ![x 1, x 0] := by
  ext i
  fin_cases i <;> simp

/-- `Representation.dihedralFourRep` is an irreducible `ℂ`-representation of `DihedralGroup 4` on
`Fin 2 → ℂ`. -/
theorem isIrreducible_dihedralFourRep : dihedralFourRep.IsIrreducible := by
  refine ⟨fun U ↦ or_iff_not_imp_left.mpr fun hU ↦ ?_⟩
  obtain ⟨v, hvU, hv0⟩ := U.toSubmodule.ne_bot_iff.mp
    (fun h ↦ hU (Subrepresentation.toSubmodule_injective h))
  let a : ℂ := v 0
  let b : ℂ := v 1
  have hrU : ![Complex.I * a, -Complex.I * b] ∈ U.toSubmodule := by
    change ![Complex.I * v 0, -Complex.I * v 1] ∈ U.toSubmodule
    rw [← dihedralFourRep_r_one]
    exact U.apply_mem_toSubmodule (DihedralGroup.r 1) hvU
  have he1_mem : ![2 * a, (0 : ℂ)] ∈ U.toSubmodule := by
    have hcomb : v + (-Complex.I) • ![Complex.I * a, -Complex.I * b] = ![2 * a, 0] := by
      ext i
      fin_cases i
      · simp [a]; ring_nf; simp [Complex.I_sq]; ring
      · simp [b]; ring_nf; simp [Complex.I_sq]
    exact hcomb ▸ U.toSubmodule.add_mem hvU (U.toSubmodule.smul_mem (-Complex.I) hrU)
  have he2_mem : ![(0 : ℂ), 2 * b] ∈ U.toSubmodule := by
    have hcomb : v + Complex.I • ![Complex.I * a, -Complex.I * b] = ![0, 2 * b] := by
      ext i
      fin_cases i
      · simp [a]; ring_nf; simp [Complex.I_sq]
      · simp [b]; ring_nf; simp [Complex.I_sq]; ring
    exact hcomb ▸ U.toSubmodule.add_mem hvU (U.toSubmodule.smul_mem Complex.I hrU)
  have hab : a ≠ 0 ∨ b ≠ 0 := by
    by_contra h
    push Not at h
    exact hv0 (funext fun i ↦ by fin_cases i <;> simp [a, b, h.1, h.2])
  have hbasis : ![(1 : ℂ), 0] ∈ U.toSubmodule ∧ ![(0 : ℂ), 1] ∈ U.toSubmodule := by
    rcases hab with ha | hb
    · have h1 : ![(1 : ℂ), 0] ∈ U.toSubmodule := by
        have hsc : (2 * a)⁻¹ • ![2 * a, (0 : ℂ)] = ![1, 0] := by
          ext i
          fin_cases i
          · simp; field_simp
          · simp
        exact hsc ▸ U.toSubmodule.smul_mem (2 * a)⁻¹ he1_mem
      have h2 : ![(0 : ℂ), 1] ∈ U.toSubmodule := by
        simpa using U.apply_mem_toSubmodule (DihedralGroup.sr 0) h1
      exact ⟨h1, h2⟩
    · have h2 : ![(0 : ℂ), 1] ∈ U.toSubmodule := by
        have hsc : (2 * b)⁻¹ • ![(0 : ℂ), 2 * b] = ![0, 1] := by
          ext i
          fin_cases i
          · simp
          · simp; field_simp
        exact hsc ▸ U.toSubmodule.smul_mem (2 * b)⁻¹ he2_mem
      have h1 : ![(1 : ℂ), 0] ∈ U.toSubmodule := by
        simpa using U.apply_mem_toSubmodule (DihedralGroup.sr 0) h2
      exact ⟨h1, h2⟩
  refine Subrepresentation.toSubmodule_injective (Submodule.eq_top_iff'.mpr fun x ↦ ?_)
  have hx : x = x 0 • ![(1 : ℂ), 0] + x 1 • ![(0 : ℂ), 1] := by
    ext i; fin_cases i <;> simp
  exact hx ▸ U.toSubmodule.add_mem (U.toSubmodule.smul_mem (x 0) hbasis.1)
    (U.toSubmodule.smul_mem (x 1) hbasis.2)

/-- Positive `[Nontrivial]` witness on `Fin 2 → ℂ`: `FDRep.of dihedralFourRep` is a
2-dimensional simple object of `FDRep ℂ (DihedralGroup 4)`, so every `DihedralGroup 4`-equivariant
endomorphism of `Fin 2 → ℂ` is scalar. -/
theorem exists_simple_fdrep_complex :
    ∃ (G : Type) (_ : Group G) (_ : Nontrivial G)
      (ρ : Representation ℂ G (Fin 2 → ℂ)),
      Simple (FDRep.of ρ) ∧
      ∀ f : (Fin 2 → ℂ) →ₗ[ℂ] (Fin 2 → ℂ),
        (∀ g : G, f ∘ₗ ρ g = ρ g ∘ₗ f) → ∃! c : ℂ, f = c • LinearMap.id := by
  have hsimple : Simple (FDRep.of dihedralFourRep) :=
    @FDRep.simple_of_isIrreducible ℂ (DihedralGroup 4) _ _ (FDRep.of dihedralFourRep)
      isIrreducible_dihedralFourRep
  exact ⟨DihedralGroup 4, inferInstance, inferInstance, dihedralFourRep, hsimple,
    fun f hf ↦ existsUnique_smul_id_of_simple hf⟩

/-- Negative `[Nontrivial]` witness on `Fin 2 → ℂ`: the trivial representation of
`DihedralGroup 4` on `Fin 2 → ℂ` is not simple in `FDRep ℂ (DihedralGroup 4)` and admits a
non-scalar equivariant endomorphism. -/
theorem exists_nonScalar_intertwiningMap_trivial_fin_two_complex :
    let ρ := Representation.trivial ℂ (DihedralGroup 4) (Fin 2 → ℂ)
    ¬ Simple (FDRep.of ρ) ∧
    ∃ f : ρ.IntertwiningMap ρ, ∀ c : ℂ, f.toLinearMap ≠ c • LinearMap.id := by
  let ρ := Representation.trivial ℂ (DihedralGroup 4) (Fin 2 → ℂ)
  let swap : (Fin 2 → ℂ) →ₗ[ℂ] (Fin 2 → ℂ) :=
    { toFun := fun x ↦ ![x 1, x 0]
      map_add' := fun x y ↦ by ext i; fin_cases i <;> simp
      map_smul' := fun c x ↦ by ext i; fin_cases i <;> simp }
  let f : ρ.IntertwiningMap ρ := ⟨swap, fun _ ↦ rfl⟩
  have hnonscalar : ∀ c : ℂ, f.toLinearMap ≠ c • LinearMap.id := by
    intro c hc
    have h0 := congrFun (LinearMap.congr_fun hc ![0, 1]) 0
    simp [f, swap] at h0
  refine ⟨fun hsimple ↦ ?_, f, hnonscalar⟩
  obtain ⟨c, hc, -⟩ := existsUnique_smul_id_of_simple f.isIntertwining'
  exact hnonscalar c hc

/-- Positive `[Nontrivial]` multi-factor witness over `ℂ`: combining the 2-dimensional simple
representation `dihedralFourRep` and the 1-dimensional trivial representation on `ℂ` gives
pairwise non-isomorphic simple factors on `Fin 2` whose centralizer is `Fin 2 → ℂ`. -/
theorem exists_pairwise_not_iso_simple_factors_complex :
    ∃ (G : Type) (_ : Group G) (_ : Nontrivial G)
      (V : Fin 2 → Type) (_ : ∀ i, AddCommGroup (V i)) (_ : ∀ i, Module ℂ (V i))
      (_ : ∀ i, FiniteDimensional ℂ (V i)) (ρ : ∀ i, Representation ℂ G (V i)),
      (∀ i, Simple (FDRep.of (ρ i))) ∧
      Pairwise (fun i j ↦ IsEmpty (FDRep.of (ρ i) ≅ FDRep.of (ρ j))) ∧
      Nonempty ((Representation.pi ρ).IntertwiningMap (Representation.pi ρ) ≃ₐ[ℂ] (Fin 2 → ℂ)) := by
  let V : Fin 2 → Type := fun
    | ⟨0, _⟩ => Fin 2 → ℂ
    | ⟨1, _⟩ => ℂ
  let instGrp : ∀ i, AddCommGroup (V i)
    | ⟨0, _⟩ => inferInstanceAs (AddCommGroup (Fin 2 → ℂ))
    | ⟨1, _⟩ => inferInstanceAs (AddCommGroup ℂ)
  let instMod : ∀ i, Module ℂ (V i)
    | ⟨0, _⟩ => inferInstanceAs (Module ℂ (Fin 2 → ℂ))
    | ⟨1, _⟩ => inferInstanceAs (Module ℂ ℂ)
  let instFin : ∀ i, FiniteDimensional ℂ (V i)
    | ⟨0, _⟩ => inferInstanceAs (FiniteDimensional ℂ (Fin 2 → ℂ))
    | ⟨1, _⟩ => inferInstanceAs (FiniteDimensional ℂ ℂ)
  let ρ : ∀ i, @Representation ℂ (DihedralGroup 4) (V i) _ _
      (instGrp i).toAddCommMonoid (instMod i)
    | ⟨0, _⟩ => dihedralFourRep
    | ⟨1, _⟩ => Representation.trivial ℂ (DihedralGroup 4) ℂ
  have hs0 : Simple (FDRep.of dihedralFourRep) :=
    @FDRep.simple_of_isIrreducible ℂ (DihedralGroup 4) _ _ (FDRep.of dihedralFourRep)
      isIrreducible_dihedralFourRep
  have hirr1 : (Representation.trivial ℂ (DihedralGroup 4) ℂ).IsIrreducible :=
    ⟨fun U ↦ (eq_bot_or_eq_top U.toSubmodule).imp
      (fun h ↦ Subrepresentation.toSubmodule_injective (by simpa using h))
      (fun h ↦ Subrepresentation.toSubmodule_injective (by simpa using h))⟩
  have hs1 : Simple (FDRep.of (Representation.trivial ℂ (DihedralGroup 4) ℂ)) :=
    @FDRep.simple_of_isIrreducible ℂ (DihedralGroup 4) _ _
      (FDRep.of (Representation.trivial ℂ (DihedralGroup 4) ℂ)) hirr1
  have hsimple : ∀ i, Simple (@FDRep.of ℂ (DihedralGroup 4) _ _ (V i)
      (instGrp i) (instMod i) (instFin i) (ρ i))
    | ⟨0, _⟩ => hs0
    | ⟨1, _⟩ => hs1
  have hpair : Pairwise fun i j ↦ IsEmpty
      (@FDRep.of ℂ (DihedralGroup 4) _ _ (V i) (instGrp i) (instMod i) (instFin i) (ρ i) ≅
        @FDRep.of ℂ (DihedralGroup 4) _ _ (V j) (instGrp j) (instMod j) (instFin j) (ρ j)) := by
    rintro ⟨i, hi⟩ ⟨j, hj⟩ hij
    refine ⟨fun e ↦ ?_⟩
    have hdim := (@FDRep.isoToLinearEquiv ℂ (DihedralGroup 4) _ _
      (@FDRep.of ℂ (DihedralGroup 4) _ _ (V ⟨i, hi⟩) (instGrp _) (instMod _) (instFin _)
        (ρ ⟨i, hi⟩))
      (@FDRep.of ℂ (DihedralGroup 4) _ _ (V ⟨j, hj⟩) (instGrp _) (instMod _) (instFin _)
        (ρ ⟨j, hj⟩)) e).finrank_eq
    interval_cases i <;> interval_cases j
    · exact hij rfl
    · simp [V, instGrp, instMod] at hdim
    · simp [V, instGrp, instMod] at hdim
    · exact hij rfl
  exact ⟨DihedralGroup 4, inferInstance, inferInstance, V, instGrp, instMod, instFin, ρ,
    hsimple, hpair, ⟨piIntertwiningAlgEquivPi (V := V) ρ hpair⟩⟩

/-- Negative sharpness witness: on `Fin 2` with two isomorphic copies of the 2-dimensional simple
representation `dihedralFourRep`, the factor-swap intertwining map does not preserve factors,
showing that pairwise non-isomorphism is sharp for ruling out off-diagonal cross terms. -/
theorem exists_offDiagonal_intertwiningMap_isomorphic_simple_factors :
    let ρ : Fin 2 → Representation ℂ (DihedralGroup 4) (Fin 2 → ℂ) := fun _ ↦ dihedralFourRep
    (∀ i, Simple (FDRep.of (ρ i))) ∧
    ∃ f : (Representation.pi ρ).IntertwiningMap (Representation.pi ρ),
      f ∉ factorPreservingEndSubalgebra ρ := by
  let ρ : Fin 2 → Representation ℂ (DihedralGroup 4) (Fin 2 → ℂ) := fun _ ↦ dihedralFourRep
  have hsimple : Simple (FDRep.of dihedralFourRep) :=
    @FDRep.simple_of_isIrreducible ℂ (DihedralGroup 4) _ _ (FDRep.of dihedralFourRep)
      isIrreducible_dihedralFourRep
  let swap : (Fin 2 → Fin 2 → ℂ) →ₗ[ℂ] (Fin 2 → Fin 2 → ℂ) :=
    { toFun := fun x ↦ ![x 1, x 0]
      map_add' := fun x y ↦ by ext i; fin_cases i <;> simp
      map_smul' := fun c x ↦ by ext i; fin_cases i <;> simp }
  let f : (Representation.pi ρ).IntertwiningMap (Representation.pi ρ) :=
    ⟨swap, fun g ↦ LinearMap.ext fun x ↦ funext fun i ↦ by
      fin_cases i <;> simp [swap, ρ]⟩
  refine ⟨fun _ ↦ hsimple, f, fun hf ↦ ?_⟩
  have h0 := hf 0 ![1, 0] 1 (by decide)
  have h00 := congrFun h0 0
  simp [f, swap] at h00

end ComplexWitnesses

end Representation
