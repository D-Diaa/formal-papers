module

public import PaperLib.RepresentationTheory.Tensor.External
public import TauCeti.LinearAlgebra.Charpoly.Projective
public import TauCeti.RepresentationTheory.Character.Twist
public import TauCeti.RepresentationTheory.Continuous.Character
public import TauCeti.RepresentationTheory.Continuous.IntegralModel.Basic
public import TauCeti.RepresentationTheory.Semisimple

import TauCeti.RepresentationTheory.Continuous.Intertwining

/-!
# Topological Brauer–Nesbitt Rigidity, Lattice Reductions, and Compatible Systems

This module formalizes three foundational principles in the arithmetic theory of Galois
representations:

1. **Topological Brauer–Nesbitt rigidity**: over a complete nontrivially normed field `E`, the
   character of a finite-dimensional operator-continuous representation of a topological monoid `G`
   is determined on any dense subset `D ⊆ G`, and in characteristic zero characterizes semisimple
   algebraic and continuous equivariant isomorphism.
2. **Residual lattice reductions and Ribet separation**: restriction to `Γ`-stable `O`-lattices and
   modulo-`I` base change, integrality and lattice-independence of characteristic and reversed
   characteristic polynomials, traces, and determinants, and Ribet's unipotent `ℚ × ℚ` witness.
3. **Serre weakly compatible systems**: conjugacy-class Euler polynomials and traces on
   `ConjClasses G`, rational Frobenius uniqueness, uniform dimension, closure under direct sums and
   `M`-rational character twists, and positive/negative `Multiplicative (ZMod 2)` witnesses.

## Main declarations

* `ContRepresentation.character_eq_iff_forall_mem_dense`,
  `ContRepresentation.character_eq_iff_eqOn_dense`,
  `ContRepresentation.nonempty_equiv_iff_character_eqOn_dense`,
  `ContRepresentation.nonempty_contEquiv_iff_character_eqOn_dense`,
  `ContRepresentation.exists_continuousLinearEquiv_intertwining_iff_character_eqOn_dense`:
  topological Brauer–Nesbitt character and isomorphism rigidity on dense subsets.
* `Representation.latticeRestriction`, `Representation.residualRep`,
  `TauCeti.GaloisLattice.IntegralModel.residualRep`,
  `Representation.map_charpoly_latticeRestriction`, `Representation.charpoly_residualRep_eq`,
  `Representation.projectiveCharpolyRev_residualRep_eq`, `Representation.ribetShearRep`,
  `Representation.isEmpty_equiv_residualRep_ribetLattice`: integral lattice reductions,
  characteristic-polynomial independence, and Ribet separation.
* `Representation.conjEulerPoly`, `Representation.conjTrace`,
  `Representation.IsWeaklyCompatibleSystem`,
  `Representation.IsWeaklyCompatibleSystem.existsUnique_frobPoly_of_notMem`,
  `Representation.IsWeaklyCompatibleSystem.finrank_eq_of_notMem`,
  `Representation.IsWeaklyCompatibleSystem.prod`,
  `Representation.IsWeaklyCompatibleSystem.charTwist`: conjugacy-class Euler polynomials and
  Serre weakly compatible systems.
-/

public section

open Polynomial TensorProduct

/-! ### 1. Topological Brauer–Nesbitt rigidity on dense Frobenius subsets -/

namespace ContRepresentation

section DenseCharacter

variable {E G V₁ V₂ : Type*} [NontriviallyNormedField E] [CompleteSpace E]
  [Monoid G] [TopologicalSpace G]
  [NormedAddCommGroup V₁] [NormedSpace E V₁] [FiniteDimensional E V₁]
  [NormedAddCommGroup V₂] [NormedSpace E V₂] [FiniteDimensional E V₂]

/-- Two finite-dimensional operator-continuous representations `π₁, π₂` of `G` over a complete
nontrivially normed field `E` have equal characters iff they agree on a dense subset `D ⊆ G`. -/
theorem character_eq_iff_forall_mem_dense (π₁ : ContRepresentation E G V₁) (hπ₁ : Continuous π₁)
    (π₂ : ContRepresentation E G V₂) (hπ₂ : Continuous π₂) {D : Set G} (hD : Dense D) :
    (∀ g : G, π₁.character hπ₁ g = π₂.character hπ₂ g) ↔
      ∀ σ ∈ D, π₁.character hπ₁ σ = π₂.character hπ₂ σ :=
  ⟨fun h σ _ ↦ h σ, fun h g ↦ _root_.congrFun
    (Continuous.ext_on hD (π₁.character hπ₁).continuous (π₂.character hπ₂).continuous h) g⟩

/-- Bundled `C(G, E)` form of `ContRepresentation.character_eq_iff_forall_mem_dense`. -/
theorem character_eq_iff_eqOn_dense (π₁ : ContRepresentation E G V₁) (hπ₁ : Continuous π₁)
    (π₂ : ContRepresentation E G V₂) (hπ₂ : Continuous π₂) {D : Set G} (hD : Dense D) :
    π₁.character hπ₁ = π₂.character hπ₂ ↔ Set.EqOn (π₁.character hπ₁) (π₂.character hπ₂) D :=
  DFunLike.ext_iff.trans (character_eq_iff_forall_mem_dense π₁ hπ₁ π₂ hπ₂ hD)

/-- **Topological Brauer–Nesbitt semisimple rigidity (algebraic equivalence form).** Over a complete
characteristic-zero nontrivially normed field `E`, semisimple operator-continuous representations
of `G` are `G`-equivariantly `E`-linearly isomorphic iff their traces agree on dense `D ⊆ G`. -/
theorem nonempty_equiv_iff_character_eqOn_dense [CharZero E]
    (π₁ : ContRepresentation E G V₁) (hπ₁ : Continuous π₁)
    (π₂ : ContRepresentation E G V₂) (hπ₂ : Continuous π₂)
    [π₁.toRepresentation.IsSemisimpleRepresentation]
    [π₂.toRepresentation.IsSemisimpleRepresentation] {D : Set G} (hD : Dense D) :
    Nonempty (π₁.toRepresentation.Equiv π₂.toRepresentation) ↔
      ∀ σ ∈ D, π₁.character hπ₁ σ = π₂.character hπ₂ σ := by
  rw [← character_eq_iff_forall_mem_dense π₁ hπ₁ π₂ hπ₂ hD]
  refine ⟨fun ⟨e⟩ g ↦ ?_, fun h ↦ ?_⟩
  · have hcoe := _root_.congrFun (Representation.char_iso e) g
    rwa [← ContRepresentation.coe_character π₁ hπ₁, ← ContRepresentation.coe_character π₂ hπ₂]
      at hcoe
  · refine Representation.nonempty_equiv_of_character_eq_of_isSemisimpleRepresentation _ _
      (_root_.funext fun g ↦ ?_)
    simpa [← ContRepresentation.coe_character π₁ hπ₁, ← ContRepresentation.coe_character π₂ hπ₂]
      using h g

/-- **Topological Brauer–Nesbitt semisimple rigidity (bundled continuous equivalence form).** -/
theorem nonempty_contEquiv_iff_character_eqOn_dense [CharZero E]
    (π₁ : ContRepresentation E G V₁) (hπ₁ : Continuous π₁)
    (π₂ : ContRepresentation E G V₂) (hπ₂ : Continuous π₂)
    [π₁.toRepresentation.IsSemisimpleRepresentation]
    [π₂.toRepresentation.IsSemisimpleRepresentation] {D : Set G} (hD : Dense D) :
    Nonempty (π₁.Equiv π₂) ↔ ∀ σ ∈ D, π₁.character hπ₁ σ = π₂.character hπ₂ σ :=
  ContRepresentation.nonempty_equiv_iff.trans
    (nonempty_equiv_iff_character_eqOn_dense π₁ hπ₁ π₂ hπ₂ hD)

/-- **Topological Brauer–Nesbitt semisimple rigidity (explicit `V₁ ≃L[E] V₂` form).** -/
theorem exists_continuousLinearEquiv_intertwining_iff_character_eqOn_dense [CharZero E]
    (π₁ : ContRepresentation E G V₁) (hπ₁ : Continuous π₁)
    (π₂ : ContRepresentation E G V₂) (hπ₂ : Continuous π₂)
    [π₁.toRepresentation.IsSemisimpleRepresentation]
    [π₂.toRepresentation.IsSemisimpleRepresentation] {D : Set G} (hD : Dense D) :
    (∃ e : V₁ ≃L[E] V₂, ∀ (g : G) (x : V₁), e (π₁ g x) = π₂ g (e x)) ↔
      ∀ σ ∈ D, π₁.character hπ₁ σ = π₂.character hπ₂ σ := by
  rw [← nonempty_contEquiv_iff_character_eqOn_dense π₁ hπ₁ π₂ hπ₂ hD]
  exact ⟨fun ⟨e, he⟩ ↦ ⟨ContRepresentation.Equiv.mk e fun g ↦ ContinuousLinearMap.ext (he g)⟩,
    fun ⟨φ⟩ ↦ ⟨φ.toContinuousLinearEquiv, fun g x ↦ congr($(φ.isIntertwining g) x)⟩⟩

end DenseCharacter
end ContRepresentation
/-! ### 2. Residual reduction of integral lattices and characteristic-polynomial independence -/

namespace Representation

section LatticeReductionDefs

variable {O E Γ V : Type*} [CommRing O] [CommRing E] [Algebra O E]
  [Monoid Γ] [AddCommGroup V] [Module E V] [Module O V] [IsScalarTower O E V]

/-- Restriction of `ρ : Representation E Γ V` to a `Γ`-stable `O`-submodule `Λ ≤ V`. -/
def latticeRestriction (ρ : Representation E Γ V) (Λ : Submodule O V)
    (hΛ : ∀ γ, ∀ x ∈ Λ, ρ γ x ∈ Λ) : Representation O Γ Λ where
  toFun γ :=
    { toFun x := ⟨ρ γ x, hΛ γ x x.2⟩
      map_add' x y := Subtype.ext (map_add (ρ γ) (x : V) y)
      map_smul' a x := Subtype.ext ((ρ γ).map_smul_of_tower a (x : V)) }
  map_one' := by ext; simp
  map_mul' γ₁ γ₂ := by ext; simp

/-- Defining equation for `Representation.latticeRestriction`. -/
theorem latticeRestriction_def (ρ : Representation E Γ V) (Λ : Submodule O V)
    (hΛ : ∀ γ, ∀ x ∈ Λ, ρ γ x ∈ Λ) (γ : Γ) (x : Λ) :
    latticeRestriction ρ Λ hΛ γ x = ⟨ρ γ x, hΛ γ x x.2⟩ := (rfl)

/-- The underlying ambient vector of `latticeRestriction ρ Λ hΛ γ x` is `ρ γ x`. -/
@[simp, grind =] theorem coe_latticeRestriction_apply (ρ : Representation E Γ V) (Λ : Submodule O V)
    (hΛ : ∀ γ, ∀ x ∈ Λ, ρ γ x ∈ Λ) (γ : Γ) (x : Λ) :
    (latticeRestriction ρ Λ hΛ γ x : V) = ρ γ x := (rfl)

/-- The modulo-`I` residual representation `(O ⧸ I) ⊗[O] Λ` via base change along `O →+* O ⧸ I`. -/
noncomputable def residualRep (ρ : Representation E Γ V) (Λ : Submodule O V)
    (hΛ : ∀ γ, ∀ x ∈ Λ, ρ γ x ∈ Λ) (I : Ideal O) :
    Representation (O ⧸ I) Γ ((O ⧸ I) ⊗[O] Λ) :=
  (ρ.latticeRestriction Λ hΛ).baseChange (O ⧸ I)

/-- Defining equation for `Representation.residualRep`. -/
theorem residualRep_def (ρ : Representation E Γ V) (Λ : Submodule O V)
    (hΛ : ∀ γ, ∀ x ∈ Λ, ρ γ x ∈ Λ) (I : Ideal O) :
    ρ.residualRep Λ hΛ I = (ρ.latticeRestriction Λ hΛ).baseChange (O ⧸ I) := (rfl)

/-- Operator of `ρ.residualRep Λ hΛ I` at `γ` as a base change. -/
@[grind =] theorem residualRep_apply (ρ : Representation E Γ V) (Λ : Submodule O V)
    (hΛ : ∀ γ, ∀ x ∈ Λ, ρ γ x ∈ Λ) (I : Ideal O) (γ : Γ) :
    ρ.residualRep Λ hΛ I γ = (ρ.latticeRestriction Λ hΛ γ).baseChange (O ⧸ I) := by
  rw [residualRep_def, Representation.baseChange_apply]

/-- Action of `ρ.residualRep Λ hΛ I γ` on a pure tensor `r ⊗ₜ[O] x`. -/
@[simp, grind =] theorem residualRep_tmul (ρ : Representation E Γ V) (Λ : Submodule O V)
    (hΛ : ∀ γ, ∀ x ∈ Λ, ρ γ x ∈ Λ) (I : Ideal O) (γ : Γ) (r : O ⧸ I) (x : Λ) :
    ρ.residualRep Λ hΛ I γ (r ⊗ₜ[O] x) = r ⊗ₜ[O] ρ.latticeRestriction Λ hΛ γ x := by
  rw [residualRep_apply, LinearMap.baseChange_tmul]

end LatticeReductionDefs
end Representation

namespace TauCeti.GaloisLattice.IntegralModel

section ResidualModel

variable {Γ O E V : Type*} [Monoid Γ] [TopologicalSpace Γ] [CommRing O] [CommRing E]
  [Algebra O E] [AddCommGroup V] [Module E V] [Module O V] [IsScalarTower O E V]
  [TopologicalSpace V] {ρ : ContinuousRep Γ E V}

/-- The modulo-`I` residual representation attached to `M : IntegralModel O ρ`. -/
noncomputable def residualRep (M : IntegralModel O ρ) (I : Ideal O) :
    Representation (O ⧸ I) Γ ((O ⧸ I) ⊗[O] M.lattice) :=
  ρ.toRepresentation.residualRep M.lattice M.stable I

/-- Defining equation for `TauCeti.GaloisLattice.IntegralModel.residualRep`. -/
theorem residualRep_def (M : IntegralModel O ρ) (I : Ideal O) :
    M.residualRep I = ρ.toRepresentation.residualRep M.lattice M.stable I := (rfl)

/-- `M.residualRep I` agrees with the base change of `M.toContinuousRep.toRepresentation`. -/
theorem residualRep_eq_baseChange (M : IntegralModel O ρ) (I : Ideal O) :
    M.residualRep I = M.toContinuousRep.toRepresentation.baseChange (O ⧸ I) := by
  rw [residualRep_def, Representation.residualRep_def]; congr 1; ext γ x; simp

/-- The operator of `M.residualRep I` at `γ` is the base change of `latticeRestriction` at `γ`. -/
@[grind =] theorem residualRep_apply (M : IntegralModel O ρ) (I : Ideal O) (γ : Γ) :
    M.residualRep I γ =
      (ρ.toRepresentation.latticeRestriction M.lattice M.stable γ).baseChange (O ⧸ I) := by
  rw [residualRep_def, Representation.residualRep_apply]

/-- Action of `M.residualRep I γ` on a pure tensor `r ⊗ₜ[O] x`. -/
@[simp, grind =] theorem residualRep_tmul (M : IntegralModel O ρ) (I : Ideal O) (γ : Γ)
    (r : O ⧸ I) (x : M.lattice) :
    M.residualRep I γ (r ⊗ₜ[O] x) =
      r ⊗ₜ[O] ρ.toRepresentation.latticeRestriction M.lattice M.stable γ x := by
  rw [residualRep_def, Representation.residualRep_tmul]

end ResidualModel
end TauCeti.GaloisLattice.IntegralModel

namespace Representation

section LatticeDimension

variable {O E V : Type*} [CommRing O] [Field E] [Algebra O E]
  [AddCommGroup V] [Module E V] [Module O V] [IsScalarTower O E V]

/-- An ambient `E`-vector space containing a full `O`-lattice `Λ` is finite-dimensional over `E`. -/
theorem finiteDimensional_of_isLattice (Λ : Submodule O V) [Λ.IsFullLattice E] :
    FiniteDimensional E V :=
  Module.Finite.of_isFullLattice (R := O) (A := E) Λ

/-- For a full `O`-lattice `Λ ≤ V` with fraction field `E`, `Module.finrank E V = finrank O Λ`. -/
theorem finrank_eq_finrank_of_isLattice [IsFractionRing O E] (Λ : Submodule O V)
    [Λ.IsFullLattice E] : Module.finrank E V = Module.finrank O Λ :=
  (Submodule.finrank_eq_finrank E Λ (Submodule.IsFullLattice.span_eq_top (A := E) (M := Λ))).symm

end LatticeDimension
section LatticeIntegrality

variable {O E Γ V : Type*} [CommRing O] [Field E] [Algebra O E] [IsFractionRing O E]
  [Monoid Γ] [AddCommGroup V] [Module E V] [Module O V] [IsScalarTower O E V]

/-- `Submodule.rationalizationEquiv` conjugates `(ρ.latticeRestriction Λ hΛ γ).baseChange E` to
`ρ γ`. -/
theorem rationalizationEquiv_conj_latticeRestriction (ρ : Representation E Γ V)
    (Λ : Submodule O V) (hΛ : ∀ γ, ∀ x ∈ Λ, ρ γ x ∈ Λ) [Λ.IsFullLattice E] [Module.Free O Λ]
    (γ : Γ) :
    (Submodule.rationalizationEquiv Λ).conj ((ρ.latticeRestriction Λ hΛ γ).baseChange E) = ρ γ := by
  let _ := ‹IsFractionRing O E›
  ext v; obtain ⟨t, rfl⟩ := (Submodule.rationalizationEquiv (K := E) Λ).surjective v
  induction t using TensorProduct.inductionOn with
  | tmul a m => simp [LinearEquiv.conj_apply]
  | add u w hu hw => rw [map_add, map_add, map_add, hu, hw]

/-- **Integrality of characteristic polynomials** along `algebraMap O E`. -/
theorem map_charpoly_latticeRestriction (ρ : Representation E Γ V) (Λ : Submodule O V)
    (hΛ : ∀ γ, ∀ x ∈ Λ, ρ γ x ∈ Λ) [Λ.IsFullLattice E] [Module.Free O Λ] (γ : Γ) :
    let _ : FiniteDimensional E V := finiteDimensional_of_isLattice Λ
    let _ : Module.Finite O Λ := Submodule.IsLattice.finite E Λ
    ((ρ.latticeRestriction Λ hΛ γ).charpoly).map (algebraMap O E) = (ρ γ).charpoly := by
  let _ : FiniteDimensional E V := finiteDimensional_of_isLattice Λ
  let _ : Module.Finite O Λ := Submodule.IsLattice.finite E Λ
  change ((ρ.latticeRestriction Λ hΛ γ).charpoly).map (algebraMap O E) = (ρ γ).charpoly
  rw [← rationalizationEquiv_conj_latticeRestriction ρ Λ hΛ γ, LinearEquiv.charpoly_conj,
    LinearMap.charpoly_baseChange]

/-- **Integrality of reversed characteristic polynomials** along `algebraMap O E`. -/
theorem map_projectiveCharpolyRev_latticeRestriction (ρ : Representation E Γ V)
    (Λ : Submodule O V) (hΛ : ∀ γ, ∀ x ∈ Λ, ρ γ x ∈ Λ) [Λ.IsFullLattice E] [Module.Free O Λ]
    (γ : Γ) :
    let _ : FiniteDimensional E V := finiteDimensional_of_isLattice Λ
    let _ : Module.Finite O Λ := Submodule.IsLattice.finite E Λ
    ((ρ.latticeRestriction Λ hΛ γ).projectiveCharpolyRev).map (algebraMap O E) =
      (ρ γ).projectiveCharpolyRev := by
  let _ := ‹IsFractionRing O E›
  let _ : FiniteDimensional E V := finiteDimensional_of_isLattice Λ
  let _ : Module.Finite O Λ := Submodule.IsLattice.finite E Λ
  have heq : ∀ x, (ρ γ) (Submodule.rationalizationEquiv Λ x) =
      Submodule.rationalizationEquiv Λ (((ρ.latticeRestriction Λ hΛ γ).baseChange E) x) := by
    intro x; induction x using TensorProduct.inductionOn with
    | tmul a m => simp
    | add u w hu hw => rw [map_add, map_add, map_add, map_add, hu, hw]
  have htr := LinearMap.projectiveCharpolyRev_eq_map_of_comp_eq (θ := RingHom.id E)
    (θ' := RingHom.id E) (Submodule.rationalizationEquiv Λ)
    (f := (ρ.latticeRestriction Λ hΛ γ).baseChange E) (g := ρ γ) heq
  rw [Polynomial.map_id, LinearMap.projectiveCharpolyRev_baseChange] at htr; exact htr.symm

/-- **Integrality of operator traces** along `algebraMap O E`. -/
theorem map_trace_latticeRestriction (ρ : Representation E Γ V) (Λ : Submodule O V)
    (hΛ : ∀ γ, ∀ x ∈ Λ, ρ γ x ∈ Λ) [Λ.IsFullLattice E] [Module.Free O Λ] (γ : Γ) :
    algebraMap O E (LinearMap.trace O Λ (ρ.latticeRestriction Λ hΛ γ)) =
      LinearMap.trace E V (ρ γ) := by
  let _ : Module.Finite O Λ := Submodule.IsLattice.finite E Λ
  rw [← rationalizationEquiv_conj_latticeRestriction ρ Λ hΛ γ, LinearMap.trace_conj',
    LinearMap.trace_baseChange]

/-- **Integrality of operator determinants** along `algebraMap O E`. -/
theorem map_det_latticeRestriction (ρ : Representation E Γ V) (Λ : Submodule O V)
    (hΛ : ∀ γ, ∀ x ∈ Λ, ρ γ x ∈ Λ) [Λ.IsFullLattice E] [Module.Free O Λ] (γ : Γ) :
    algebraMap O E (LinearMap.det (ρ.latticeRestriction Λ hΛ γ)) = LinearMap.det (ρ γ) := by
  let _ := ‹IsFractionRing O E›
  exact (LinearMap.det_eq_algebraMap_det_of_isFullLattice (ρ γ) (ρ.latticeRestriction Λ hΛ γ)
    fun _ ↦ rfl).symm

/-- **Integral lattice-independence of characteristic polynomials.** -/
theorem charpoly_latticeRestriction_eq (ρ : Representation E Γ V)
    (Λ₁ : Submodule O V) (hΛ₁ : ∀ γ, ∀ x ∈ Λ₁, ρ γ x ∈ Λ₁) [Submodule.IsFullLattice E Λ₁]
    [Module.Free O Λ₁] (Λ₂ : Submodule O V) (hΛ₂ : ∀ γ, ∀ x ∈ Λ₂, ρ γ x ∈ Λ₂)
    [Submodule.IsFullLattice E Λ₂] [Module.Free O Λ₂] (γ : Γ) :
    let _ : Module.Finite O Λ₁ := Submodule.IsLattice.finite E Λ₁
    let _ : Module.Finite O Λ₂ := Submodule.IsLattice.finite E Λ₂
    (ρ.latticeRestriction Λ₁ hΛ₁ γ).charpoly = (ρ.latticeRestriction Λ₂ hΛ₂ γ).charpoly :=
  let _ : Module.Finite O Λ₁ := Submodule.IsLattice.finite E Λ₁
  let _ : Module.Finite O Λ₂ := Submodule.IsLattice.finite E Λ₂
  Polynomial.map_injective (algebraMap O E) (IsFractionRing.injective O E) <|
    (map_charpoly_latticeRestriction ρ Λ₁ hΛ₁ γ).trans
      (map_charpoly_latticeRestriction ρ Λ₂ hΛ₂ γ).symm

/-- **Integral lattice-independence of reversed characteristic polynomials.** -/
theorem projectiveCharpolyRev_latticeRestriction_eq (ρ : Representation E Γ V)
    (Λ₁ : Submodule O V) (hΛ₁ : ∀ γ, ∀ x ∈ Λ₁, ρ γ x ∈ Λ₁) [Submodule.IsFullLattice E Λ₁]
    [Module.Free O Λ₁] (Λ₂ : Submodule O V) (hΛ₂ : ∀ γ, ∀ x ∈ Λ₂, ρ γ x ∈ Λ₂)
    [Submodule.IsFullLattice E Λ₂] [Module.Free O Λ₂] (γ : Γ) :
    let _ : Module.Finite O Λ₁ := Submodule.IsLattice.finite E Λ₁
    let _ : Module.Finite O Λ₂ := Submodule.IsLattice.finite E Λ₂
    (ρ.latticeRestriction Λ₁ hΛ₁ γ).projectiveCharpolyRev =
      (ρ.latticeRestriction Λ₂ hΛ₂ γ).projectiveCharpolyRev := by
  let _ : Module.Finite O Λ₁ := Submodule.IsLattice.finite E Λ₁
  let _ : Module.Finite O Λ₂ := Submodule.IsLattice.finite E Λ₂
  change (ρ.latticeRestriction Λ₁ hΛ₁ γ).projectiveCharpolyRev =
    (ρ.latticeRestriction Λ₂ hΛ₂ γ).projectiveCharpolyRev
  rw [LinearMap.projectiveCharpolyRev_eq_reverse_charpoly,
    LinearMap.projectiveCharpolyRev_eq_reverse_charpoly,
    charpoly_latticeRestriction_eq ρ Λ₁ hΛ₁ Λ₂ hΛ₂ γ]

/-- **Integral lattice-independence of traces.** -/
theorem trace_latticeRestriction_eq (ρ : Representation E Γ V)
    (Λ₁ : Submodule O V) (hΛ₁ : ∀ γ, ∀ x ∈ Λ₁, ρ γ x ∈ Λ₁) [Submodule.IsFullLattice E Λ₁]
    [Module.Free O Λ₁] (Λ₂ : Submodule O V) (hΛ₂ : ∀ γ, ∀ x ∈ Λ₂, ρ γ x ∈ Λ₂)
    [Submodule.IsFullLattice E Λ₂] [Module.Free O Λ₂] (γ : Γ) :
    LinearMap.trace O Λ₁ (ρ.latticeRestriction Λ₁ hΛ₁ γ) =
      LinearMap.trace O Λ₂ (ρ.latticeRestriction Λ₂ hΛ₂ γ) :=
  IsFractionRing.injective O E <|
    (map_trace_latticeRestriction ρ Λ₁ hΛ₁ γ).trans
      (map_trace_latticeRestriction ρ Λ₂ hΛ₂ γ).symm

/-- **Integral lattice-independence of determinants.** -/
theorem det_latticeRestriction_eq (ρ : Representation E Γ V)
    (Λ₁ : Submodule O V) (hΛ₁ : ∀ γ, ∀ x ∈ Λ₁, ρ γ x ∈ Λ₁) [Submodule.IsFullLattice E Λ₁]
    [Module.Free O Λ₁] (Λ₂ : Submodule O V) (hΛ₂ : ∀ γ, ∀ x ∈ Λ₂, ρ γ x ∈ Λ₂)
    [Submodule.IsFullLattice E Λ₂] [Module.Free O Λ₂] (γ : Γ) :
    LinearMap.det (ρ.latticeRestriction Λ₁ hΛ₁ γ) =
      LinearMap.det (ρ.latticeRestriction Λ₂ hΛ₂ γ) :=
  IsFractionRing.injective O E <|
    (map_det_latticeRestriction ρ Λ₁ hΛ₁ γ).trans
      (map_det_latticeRestriction ρ Λ₂ hΛ₂ γ).symm

/-- **Residual lattice-independence of characteristic polynomials.** -/
theorem charpoly_residualRep_eq (ρ : Representation E Γ V)
    (Λ₁ : Submodule O V) (hΛ₁ : ∀ γ, ∀ x ∈ Λ₁, ρ γ x ∈ Λ₁) [Submodule.IsFullLattice E Λ₁]
    [Module.Free O Λ₁] (Λ₂ : Submodule O V) (hΛ₂ : ∀ γ, ∀ x ∈ Λ₂, ρ γ x ∈ Λ₂)
    [Submodule.IsFullLattice E Λ₂] [Module.Free O Λ₂] (I : Ideal O) (γ : Γ) :
    let _ : Module.Finite O Λ₁ := Submodule.IsLattice.finite E Λ₁
    let _ : Module.Finite O Λ₂ := Submodule.IsLattice.finite E Λ₂
    (ρ.residualRep Λ₁ hΛ₁ I γ).charpoly = (ρ.residualRep Λ₂ hΛ₂ I γ).charpoly := by
  let _ : Module.Finite O Λ₁ := Submodule.IsLattice.finite E Λ₁
  let _ : Module.Finite O Λ₂ := Submodule.IsLattice.finite E Λ₂
  change (ρ.residualRep Λ₁ hΛ₁ I γ).charpoly = (ρ.residualRep Λ₂ hΛ₂ I γ).charpoly
  rw [residualRep_apply, residualRep_apply, LinearMap.charpoly_baseChange,
    LinearMap.charpoly_baseChange, charpoly_latticeRestriction_eq ρ Λ₁ hΛ₁ Λ₂ hΛ₂ γ]

/-- **Residual lattice-independence of reversed characteristic polynomials.** -/
theorem projectiveCharpolyRev_residualRep_eq (ρ : Representation E Γ V)
    (Λ₁ : Submodule O V) (hΛ₁ : ∀ γ, ∀ x ∈ Λ₁, ρ γ x ∈ Λ₁) [Submodule.IsFullLattice E Λ₁]
    [Module.Free O Λ₁] (Λ₂ : Submodule O V) (hΛ₂ : ∀ γ, ∀ x ∈ Λ₂, ρ γ x ∈ Λ₂)
    [Submodule.IsFullLattice E Λ₂] [Module.Free O Λ₂] (I : Ideal O) (γ : Γ) :
    let _ : Module.Finite O Λ₁ := Submodule.IsLattice.finite E Λ₁
    let _ : Module.Finite O Λ₂ := Submodule.IsLattice.finite E Λ₂
    (ρ.residualRep Λ₁ hΛ₁ I γ).projectiveCharpolyRev =
      (ρ.residualRep Λ₂ hΛ₂ I γ).projectiveCharpolyRev := by
  let _ : Module.Finite O Λ₁ := Submodule.IsLattice.finite E Λ₁
  let _ : Module.Finite O Λ₂ := Submodule.IsLattice.finite E Λ₂
  change (ρ.residualRep Λ₁ hΛ₁ I γ).projectiveCharpolyRev =
    (ρ.residualRep Λ₂ hΛ₂ I γ).projectiveCharpolyRev
  rw [residualRep_apply, residualRep_apply, LinearMap.projectiveCharpolyRev_baseChange,
    LinearMap.projectiveCharpolyRev_baseChange,
    projectiveCharpolyRev_latticeRestriction_eq ρ Λ₁ hΛ₁ Λ₂ hΛ₂ γ]

/-- **Residual lattice-independence of traces.** -/
theorem trace_residualRep_eq (ρ : Representation E Γ V)
    (Λ₁ : Submodule O V) (hΛ₁ : ∀ γ, ∀ x ∈ Λ₁, ρ γ x ∈ Λ₁) [Submodule.IsFullLattice E Λ₁]
    [Module.Free O Λ₁] (Λ₂ : Submodule O V) (hΛ₂ : ∀ γ, ∀ x ∈ Λ₂, ρ γ x ∈ Λ₂)
    [Submodule.IsFullLattice E Λ₂] [Module.Free O Λ₂] (I : Ideal O) (γ : Γ) :
    LinearMap.trace (O ⧸ I) ((O ⧸ I) ⊗[O] Λ₁) (ρ.residualRep Λ₁ hΛ₁ I γ) =
      LinearMap.trace (O ⧸ I) ((O ⧸ I) ⊗[O] Λ₂) (ρ.residualRep Λ₂ hΛ₂ I γ) := by
  let _ : Module.Finite O Λ₁ := Submodule.IsLattice.finite E Λ₁
  let _ : Module.Finite O Λ₂ := Submodule.IsLattice.finite E Λ₂
  rw [residualRep_apply, residualRep_apply, LinearMap.trace_baseChange, LinearMap.trace_baseChange,
    trace_latticeRestriction_eq ρ Λ₁ hΛ₁ Λ₂ hΛ₂ γ]

/-- **Residual lattice-independence of determinants.** -/
theorem det_residualRep_eq (ρ : Representation E Γ V)
    (Λ₁ : Submodule O V) (hΛ₁ : ∀ γ, ∀ x ∈ Λ₁, ρ γ x ∈ Λ₁) [Submodule.IsFullLattice E Λ₁]
    [Module.Free O Λ₁] (Λ₂ : Submodule O V) (hΛ₂ : ∀ γ, ∀ x ∈ Λ₂, ρ γ x ∈ Λ₂)
    [Submodule.IsFullLattice E Λ₂] [Module.Free O Λ₂] (I : Ideal O) (γ : Γ) :
    LinearMap.det (ρ.residualRep Λ₁ hΛ₁ I γ) = LinearMap.det (ρ.residualRep Λ₂ hΛ₂ I γ) := by
  let _ : Module.Finite O Λ₁ := Submodule.IsLattice.finite E Λ₁
  let _ : Module.Finite O Λ₂ := Submodule.IsLattice.finite E Λ₂
  rw [residualRep_apply, residualRep_apply, LinearMap.det_baseChange, LinearMap.det_baseChange,
    det_latticeRestriction_eq ρ Λ₁ hΛ₁ Λ₂ hΛ₂ γ]

/-- Semisimple base changes over a characteristic-zero `O`-algebra field `k` are isomorphic. -/
theorem nonempty_equiv_baseChange_latticeRestriction (ρ : Representation E Γ V)
    (Λ₁ : Submodule O V) (hΛ₁ : ∀ γ, ∀ x ∈ Λ₁, ρ γ x ∈ Λ₁) [Submodule.IsFullLattice E Λ₁]
    [Module.Free O Λ₁] (Λ₂ : Submodule O V) (hΛ₂ : ∀ γ, ∀ x ∈ Λ₂, ρ γ x ∈ Λ₂)
    [Submodule.IsFullLattice E Λ₂] [Module.Free O Λ₂] (k : Type*) [Field k] [CharZero k]
      [Algebra O k]
    [((ρ.latticeRestriction Λ₁ hΛ₁).baseChange k).IsSemisimpleRepresentation]
    [((ρ.latticeRestriction Λ₂ hΛ₂).baseChange k).IsSemisimpleRepresentation] :
    Nonempty (((ρ.latticeRestriction Λ₁ hΛ₁).baseChange k).Equiv
      ((ρ.latticeRestriction Λ₂ hΛ₂).baseChange k)) := by
  let _ : Module.Finite O Λ₁ := Submodule.IsLattice.finite E Λ₁
  let _ : Module.Finite O Λ₂ := Submodule.IsLattice.finite E Λ₂
  refine nonempty_equiv_of_character_eq_of_isSemisimpleRepresentation _ _ (_root_.funext fun γ ↦ ?_)
  change LinearMap.trace k (k ⊗[O] Λ₁) (((ρ.latticeRestriction Λ₁ hΛ₁).baseChange k) γ) =
    LinearMap.trace k (k ⊗[O] Λ₂) (((ρ.latticeRestriction Λ₂ hΛ₂).baseChange k) γ)
  rw [Representation.baseChange_apply, Representation.baseChange_apply,
    LinearMap.trace_baseChange, LinearMap.trace_baseChange,
    trace_latticeRestriction_eq ρ Λ₁ hΛ₁ Λ₂ hΛ₂ γ]

end LatticeIntegrality
/-! ### 3. Ribet-style non-split lattice separation witness -/

section RibetSeparation

/-- The unipotent `ℚ`-linear shear representation of `Multiplicative ℤ` on `ℚ × ℚ` sending
`Multiplicative.ofAdd n` to `(x, y) ↦ (x + n * p * y, y)`. -/
def ribetShearRep (p : ℕ) : Representation ℚ (Multiplicative ℤ) (ℚ × ℚ) where
  toFun g :=
    { toFun v := (v.1 + ((Multiplicative.toAdd g : ℤ) : ℚ) * (p : ℚ) * v.2, v.2)
      map_add' u v := Prod.ext (by simp; ring) rfl
      map_smul' c v := Prod.ext (by simp; ring) rfl }
  map_one' := LinearMap.ext fun v ↦ Prod.ext (by simp) rfl
  map_mul' g h := LinearMap.ext fun v ↦ Prod.ext (by simp; ring) rfl

/-- Pointwise evaluation formula for `ribetShearRep p`. -/
theorem ribetShearRep_def (p : ℕ) (g : Multiplicative ℤ) (v : ℚ × ℚ) :
    ribetShearRep p g v = (v.1 + ((Multiplicative.toAdd g : ℤ) : ℚ) * (p : ℚ) * v.2, v.2) := (rfl)

/-- Evaluation of `ribetShearRep p` at `Multiplicative.ofAdd n` on `v : ℚ × ℚ`. -/
@[simp, grind =] theorem ribetShearRep_ofAdd_apply (p : ℕ) (n : ℤ) (v : ℚ × ℚ) :
    ribetShearRep p (Multiplicative.ofAdd n) v = (v.1 + (n : ℚ) * (p : ℚ) * v.2, v.2) := (rfl)

/-- The standard full `ℤ`-lattice `ℤ e₁ ⊕ ℤ e₂` inside `ℚ × ℚ`. -/
def ribetLatticeOne : Submodule ℤ (ℚ × ℚ) :=
  Submodule.span ℤ ({((1 : ℚ), (0 : ℚ)), ((0 : ℚ), (1 : ℚ))} : Set (ℚ × ℚ))

/-- Defining span equation for `ribetLatticeOne`. -/
theorem ribetLatticeOne_def : ribetLatticeOne =
    Submodule.span ℤ ({((1 : ℚ), (0 : ℚ)), ((0 : ℚ), (1 : ℚ))} : Set (ℚ × ℚ)) := (rfl)

/-- The rescaled full `ℤ`-lattice `ℤ (p e₁) ⊕ ℤ e₂` inside `ℚ × ℚ`. -/
def ribetLatticeTwo (p : ℕ) : Submodule ℤ (ℚ × ℚ) :=
  Submodule.span ℤ ({((p : ℚ), (0 : ℚ)), ((0 : ℚ), (1 : ℚ))} : Set (ℚ × ℚ))

/-- Defining span equation for `ribetLatticeTwo p`. -/
theorem ribetLatticeTwo_def (p : ℕ) : ribetLatticeTwo p =
    Submodule.span ℤ ({((p : ℚ), (0 : ℚ)), ((0 : ℚ), (1 : ℚ))} : Set (ℚ × ℚ)) := (rfl)

private theorem one_zero_mem_ribetLatticeOne : ((1 : ℚ), (0 : ℚ)) ∈ ribetLatticeOne :=
  Submodule.subset_span (Or.inl rfl)

/-- `ribetLatticeOne` is a full `ℤ`-lattice in `ℚ × ℚ`. -/
scoped instance instIsLatticeRibetLatticeOne : ribetLatticeOne.IsFullLattice ℚ where
  __ := Submodule.IsLattice.of_fg ℚ (Submodule.fg_span (by simp))
  span_eq_top := by
    rw [ribetLatticeOne_def, Submodule.span_span_of_tower, eq_top_iff]; rintro ⟨x, y⟩ -
    rw [show (x, y) = x • ((1 : ℚ), (0 : ℚ)) + y • ((0 : ℚ), (1 : ℚ)) by ext <;> simp]
    exact add_mem (Submodule.smul_mem _ _ (Submodule.subset_span (Or.inl rfl)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (Or.inr rfl)))

scoped instance : Module.Finite ℤ ribetLatticeOne :=
  Submodule.IsLattice.finite ℚ ribetLatticeOne

scoped instance : Module.Free ℤ ribetLatticeOne :=
  Submodule.IsLattice.free ℚ ribetLatticeOne

/-- For any prime `p`, `ribetLatticeTwo p` is a full `ℤ`-lattice in `ℚ × ℚ`. -/
scoped instance instIsLatticeRibetLatticeTwo (p : ℕ) [Fact p.Prime] :
    (ribetLatticeTwo p).IsFullLattice ℚ where
  __ := Submodule.IsLattice.of_fg ℚ (Submodule.fg_span (by simp))
  span_eq_top := by
    rw [ribetLatticeTwo_def, Submodule.span_span_of_tower, eq_top_iff]; rintro ⟨x, y⟩ -
    have hp : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
    rw [show (x, y) = (x / p) • ((p : ℚ), (0 : ℚ)) + y • ((0 : ℚ), (1 : ℚ)) by
      ext <;> simp [div_mul_cancel₀ _ hp]]
    exact add_mem (Submodule.smul_mem _ _ (Submodule.subset_span (Or.inl rfl)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (Or.inr rfl)))

scoped instance (p : ℕ) [Fact p.Prime] : Module.Finite ℤ (ribetLatticeTwo p) :=
  Submodule.IsLattice.finite ℚ (ribetLatticeTwo p)

scoped instance (p : ℕ) [Fact p.Prime] : Module.Free ℤ (ribetLatticeTwo p) :=
  Submodule.IsLattice.free ℚ (ribetLatticeTwo p)

/-- `ribetLatticeOne` is stable under `ribetShearRep p`. -/
theorem ribetLatticeOne_stable (p : ℕ) (γ : Multiplicative ℤ) :
    ∀ x ∈ ribetLatticeOne, ribetShearRep p γ x ∈ ribetLatticeOne := by
  intro x hx; rw [ribetLatticeOne_def] at hx
  refine Submodule.span_induction ?_ (by simp)
    (fun u v _ _ hu hv ↦ by rw [map_add]; exact add_mem hu hv)
    (fun c u _ hu ↦ by rw [LinearMap.map_smul_of_tower]; exact Submodule.smul_mem _ _ hu) hx
  rintro _ (rfl | rfl)
  · rw [show ribetShearRep p γ ((1 : ℚ), (0 : ℚ)) = ((1 : ℚ), (0 : ℚ)) by
      ext <;> simp [ribetShearRep_def]]
    exact one_zero_mem_ribetLatticeOne
  · rw [show ribetShearRep p γ ((0 : ℚ), (1 : ℚ)) =
      (Multiplicative.toAdd γ * (p : ℤ)) • ((1 : ℚ), (0 : ℚ)) + ((0 : ℚ), (1 : ℚ)) by
      ext <;> simp [ribetShearRep_def]]
    exact add_mem (Submodule.smul_mem _ _ one_zero_mem_ribetLatticeOne)
      (Submodule.subset_span (Or.inr rfl))

/-- `ribetLatticeTwo p` is stable under `ribetShearRep p`. -/
theorem ribetLatticeTwo_stable (p : ℕ) (γ : Multiplicative ℤ) :
    ∀ x ∈ ribetLatticeTwo p, ribetShearRep p γ x ∈ ribetLatticeTwo p := by
  intro x hx; rw [ribetLatticeTwo_def] at hx
  refine Submodule.span_induction ?_ (by simp)
    (fun u v _ _ hu hv ↦ by rw [map_add]; exact add_mem hu hv)
    (fun c u _ hu ↦ by rw [LinearMap.map_smul_of_tower]; exact Submodule.smul_mem _ _ hu) hx
  rintro _ (rfl | rfl)
  · rw [show ribetShearRep p γ ((p : ℚ), (0 : ℚ)) = ((p : ℚ), (0 : ℚ)) by
      ext <;> simp [ribetShearRep_def]]
    exact Submodule.subset_span (Or.inl rfl)
  · rw [show ribetShearRep p γ ((0 : ℚ), (1 : ℚ)) =
      (Multiplicative.toAdd γ) • ((p : ℚ), (0 : ℚ)) + ((0 : ℚ), (1 : ℚ)) by
      ext <;> simp [ribetShearRep_def]]
    exact add_mem (Submodule.smul_mem _ _ (Submodule.subset_span (Or.inl rfl)))
      (Submodule.subset_span (Or.inr rfl))

/-- At `Multiplicative.ofAdd 1`, `ribetShearRep p` has characteristic polynomial `(X - 1) ^ 2`. -/
theorem charpoly_ribetShearRep_ofAdd_one (p : ℕ) :
    (ribetShearRep p (Multiplicative.ofAdd 1)).charpoly = (X - 1) ^ 2 := by
  let M := LinearMap.toMatrix (Module.Basis.finTwoProd ℚ) (Module.Basis.finTwoProd ℚ)
    (ribetShearRep p (Multiplicative.ofAdd 1))
  rw [← LinearMap.charpoly_toMatrix (ribetShearRep p (Multiplicative.ofAdd 1))
    (Module.Basis.finTwoProd ℚ)]
  change M.charpoly = (X - 1) ^ 2
  have htr : M.trace = 2 := by
    rw [Matrix.trace_fin_two]; simp [M, LinearMap.toMatrix_apply]; norm_num
  have hdet : M.det = 1 := by rw [Matrix.det_fin_two]; simp [M, LinearMap.toMatrix_apply]
  rw [Matrix.charpoly_fin_two, htr, hdet, map_ofNat, map_one]; ring

/-- On `ribetLatticeOne`, the mod-`pℤ` reduction at `ofAdd 1` has charpoly `(X - 1) ^ 2`. -/
theorem charpoly_residualRep_ribetLatticeOne_ofAdd_one (p : ℕ) :
    ((ribetShearRep p).residualRep ribetLatticeOne (ribetLatticeOne_stable p)
      (Ideal.span {(p : ℤ)}) (Multiplicative.ofAdd 1)).charpoly = (X - 1) ^ 2 := by
  have hint : ((ribetShearRep p).latticeRestriction ribetLatticeOne
      (ribetLatticeOne_stable p) (Multiplicative.ofAdd 1)).charpoly = (X - 1) ^ 2 := by
    apply Polynomial.map_injective (algebraMap ℤ ℚ) (IsFractionRing.injective ℤ ℚ)
    rw [map_charpoly_latticeRestriction (ribetShearRep p) ribetLatticeOne
      (ribetLatticeOne_stable p) (Multiplicative.ofAdd 1), charpoly_ribetShearRep_ofAdd_one]; simp
  rw [residualRep_apply, LinearMap.charpoly_baseChange, hint]; simp

/-- On `ribetLatticeTwo p`, the mod-`pℤ` reduction at `ofAdd 1` also has charpoly `(X - 1) ^ 2`. -/
theorem charpoly_residualRep_ribetLatticeTwo_ofAdd_one (p : ℕ) [Fact p.Prime] :
    ((ribetShearRep p).residualRep (ribetLatticeTwo p) (ribetLatticeTwo_stable p)
      (Ideal.span {(p : ℤ)}) (Multiplicative.ofAdd 1)).charpoly = (X - 1) ^ 2 := by
  rw [← charpoly_residualRep_eq (ribetShearRep p) ribetLatticeOne (ribetLatticeOne_stable p)
    (ribetLatticeTwo p) (ribetLatticeTwo_stable p) (Ideal.span {(p : ℤ)}) (Multiplicative.ofAdd 1)]
  exact charpoly_residualRep_ribetLatticeOne_ofAdd_one p

/-- On `ribetLatticeOne`, the modulo-`pℤ` reduction at `Multiplicative.ofAdd 1` equals `1`. -/
theorem residualRep_ribetLatticeOne_ofAdd_one (p : ℕ) :
    (ribetShearRep p).residualRep ribetLatticeOne (ribetLatticeOne_stable p)
      (Ideal.span {(p : ℤ)}) (Multiplicative.ofAdd 1) = 1 := by
  have hy_int : ∀ v ∈ ribetLatticeOne, ∃ b : ℤ, v.2 = (b : ℚ) := by
    intro v hv; rw [ribetLatticeOne_def] at hv
    refine Submodule.span_induction ?_ ⟨0, by simp⟩
      (fun u w _ _ ⟨b1, hb1⟩ ⟨b2, hb2⟩ ↦ ⟨b1 + b2, by simp [hb1, hb2]⟩)
      (fun c u _ ⟨b, hb⟩ ↦ ⟨c * b, by simp [hb]⟩) hv
    rintro _ (rfl | rfl)
    · exact ⟨0, by simp⟩
    · exact ⟨1, by simp⟩
  apply LinearMap.ext; intro t
  induction t using TensorProduct.inductionOn with
  | tmul r m =>
    obtain ⟨b, hb⟩ := hy_int m.1 m.2
    have hstep : (ribetShearRep p).latticeRestriction ribetLatticeOne (ribetLatticeOne_stable p)
        (Multiplicative.ofAdd 1) m =
        m + (p : ℤ) • (b • ⟨(1, 0), one_zero_mem_ribetLatticeOne⟩) := by
      ext <;> simp [latticeRestriction_def, hb, mul_comm]
    have hrp : r ⊗ₜ[ℤ]
        ((p : ℤ) • (b • (⟨(1, 0), one_zero_mem_ribetLatticeOne⟩ : ribetLatticeOne))) = 0 := by
      rw [← smul_tmul]
      have hp0 : (p : ℤ) • r = 0 := by
        rw [show (p : ℤ) • r = Ideal.Quotient.mk (Ideal.span {(p : ℤ)}) (p : ℤ) * r by
          rw [zsmul_eq_mul]; rfl]
        rw [Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl), zero_mul]
      rw [hp0, zero_tmul]
    rw [residualRep_tmul, one_apply_eq_self, hstep, tmul_add, hrp, add_zero]
  | add u w hu hw => rw [map_add, map_add, hu, hw]

/-- On `ribetLatticeTwo p`, the modulo-`pℤ` reduction at `Multiplicative.ofAdd 1` is `≠ 1`. -/
theorem residualRep_ribetLatticeTwo_ofAdd_one_ne_one (p : ℕ) [Fact p.Prime] :
    (ribetShearRep p).residualRep (ribetLatticeTwo p) (ribetLatticeTwo_stable p)
      (Ideal.span {(p : ℤ)}) (Multiplicative.ofAdd 1) ≠ 1 := by
  intro h
  have hp_q : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have hmem : ∀ x ∈ ribetLatticeTwo p, ((x.1 / (p : ℚ)).num : ℚ) = x.1 / (p : ℚ) := by
    intro x hx; rw [ribetLatticeTwo_def] at hx
    refine Submodule.span_induction (fun _ hgen ↦ by rcases hgen with rfl | rfl <;> simp) (by simp)
      (fun u v _ _ hu hv ↦ ?_) (fun c u _ hu ↦ ?_) hx
    · have huv : (u.1 + v.1) / (p : ℚ) = ((u.1 / (p : ℚ)).num + (v.1 / (p : ℚ)).num : ℤ) := by
        rw [add_div, Int.cast_add, hu, hv]
      change (((u.1 + v.1) / (p : ℚ)).num : ℚ) = (u.1 + v.1) / (p : ℚ); rw [huv, Rat.num_intCast]
    · have hcu : (c • u.1) / (p : ℚ) = (c * (u.1 / (p : ℚ)).num : ℤ) := by
        rw [zsmul_eq_mul, mul_div_assoc, Int.cast_mul, hu]
      change (((c • u.1) / (p : ℚ)).num : ℚ) = (c • u.1) / (p : ℚ); rw [hcu, Rat.num_intCast]
  let projZ : ribetLatticeTwo p →ₗ[ℤ] ℤ :=
    { toFun x := (x.1.1 / (p : ℚ)).num
      map_add' x y := Int.cast_injective (α := ℚ) <| by
        rw [Int.cast_add, hmem _ (x + y).2, hmem _ x.2, hmem _ y.2]; exact add_div x.1.1 y.1.1 p
      map_smul' c x := Int.cast_injective (α := ℚ) <| by
        rw [RingHom.id_apply, zsmul_eq_mul, Int.cast_mul, hmem _ (c • x).2, hmem _ x.2]
        change (c • x.1.1) / (p : ℚ) = (c : ℚ) * (x.1.1 / (p : ℚ))
        rw [zsmul_eq_mul, mul_div_assoc] }
  let qMap : ribetLatticeTwo p →ₗ[ℤ] (ℤ ⧸ Ideal.span {(p : ℤ)}) :=
    (Ideal.Quotient.mk (Ideal.span {(p : ℤ)})).toAddMonoidHom.toIntLinearMap.comp projZ
  let evalF : ((ℤ ⧸ Ideal.span {(p : ℤ)}) ⊗[ℤ] ribetLatticeTwo p) →ₗ[ℤ]
      (ℤ ⧸ Ideal.span {(p : ℤ)}) :=
    (LinearMap.mul' ℤ (ℤ ⧸ Ideal.span {(p : ℤ)})).comp (TensorProduct.map LinearMap.id qMap)
  let f2 : ribetLatticeTwo p := ⟨(0, 1), Submodule.subset_span (Or.inr rfl)⟩
  have heval := congrArg evalF (LinearMap.congr_fun h ((1 : ℤ ⧸ Ideal.span {(p : ℤ)}) ⊗ₜ[ℤ] f2))
  rw [residualRep_tmul, one_apply_eq_self] at heval
  have heval_tmul : ∀ m : ribetLatticeTwo p,
      evalF ((1 : ℤ ⧸ Ideal.span {(p : ℤ)}) ⊗ₜ[ℤ] m) =
        Ideal.Quotient.mk (Ideal.span {(p : ℤ)}) (projZ m) := fun m ↦ by
    change LinearMap.mul' ℤ (ℤ ⧸ Ideal.span {(p : ℤ)})
      ((TensorProduct.map LinearMap.id qMap) (1 ⊗ₜ[ℤ] m)) = _
    rw [TensorProduct.map_tmul, LinearMap.id_apply, LinearMap.mul'_apply, one_mul]; rfl
  rw [heval_tmul, heval_tmul] at heval
  have hproj_act : projZ ((ribetShearRep p).latticeRestriction (ribetLatticeTwo p)
      (ribetLatticeTwo_stable p) (Multiplicative.ofAdd 1) f2) = 1 := by
    change ((((ribetShearRep p (Multiplicative.ofAdd 1) f2.1).1) / (p : ℚ)).num : ℤ) = 1
    rw [ribetShearRep_ofAdd_apply]
    change (((0 + 1 * (p : ℚ) * 1) / (p : ℚ)).num : ℤ) = 1
    rw [zero_add, one_mul, mul_one, div_self hp_q, Rat.num_one]
  rw [hproj_act, show projZ f2 = 0 by simp [projZ, f2], map_one, map_zero] at heval
  have hp_not_mem : (1 : ℤ) ∉ Ideal.span {(p : ℤ)} := by
    rw [Ideal.mem_span_singleton]; rintro ⟨c, hc⟩
    have h1 : ((1 : ℤ).natAbs) = ((p : ℤ) * c).natAbs := congrArg Int.natAbs hc
    rw [Int.natAbs_one, Int.natAbs_mul, Int.natAbs_natCast] at h1
    exact (Fact.out : p.Prime).not_dvd_one ⟨c.natAbs, h1⟩
  exact hp_not_mem (Ideal.Quotient.eq_zero_iff_mem.mp heval)

/-- **Ribet-style lattice separation.** Despite sharing characteristic polynomial `(X - 1) ^ 2`,
the modulo-`pℤ` reductions of `ribetLatticeOne` and `ribetLatticeTwo p` are non-isomorphic. -/
theorem isEmpty_equiv_residualRep_ribetLattice (p : ℕ) [Fact p.Prime] :
    IsEmpty (((ribetShearRep p).residualRep ribetLatticeOne (ribetLatticeOne_stable p)
      (Ideal.span {(p : ℤ)})).Equiv
      ((ribetShearRep p).residualRep (ribetLatticeTwo p) (ribetLatticeTwo_stable p)
        (Ideal.span {(p : ℤ)}))) := by
  refine ⟨fun e ↦ residualRep_ribetLatticeTwo_ofAdd_one_ne_one p (LinearMap.ext fun t ↦ ?_)⟩
  obtain ⟨u, rfl⟩ := e.toLinearEquiv.surjective t
  have hint := e.toIntertwiningMap.isIntertwining _ _ (Multiplicative.ofAdd 1) u
  change e (((ribetShearRep p).residualRep ribetLatticeOne (ribetLatticeOne_stable p)
      (Ideal.span {(p : ℤ)}) (Multiplicative.ofAdd 1)) u) =
    ((ribetShearRep p).residualRep (ribetLatticeTwo p) (ribetLatticeTwo_stable p)
      (Ideal.span {(p : ℤ)}) (Multiplicative.ofAdd 1)) (e u) at hint
  rw [residualRep_ribetLatticeOne_ofAdd_one, one_apply_eq_self] at hint
  exact hint.symm

end RibetSeparation
/-! ### 4. Conjugacy-class Euler polynomials and Serre weakly compatible systems -/

section ConjugacyInvariants

variable {G E V : Type*} [Group G] [CommRing E] [AddCommGroup V] [Module E V]

/-- The `E`-linear automorphism `V ≃ₗ[E] V` induced by `ρ g` for a group representation `ρ`. -/
def toLinearEquiv (ρ : Representation E G V) (g : G) : V ≃ₗ[E] V :=
  LinearEquiv.ofLinearMap (ρ g) (ρ g⁻¹)
    (LinearMap.ext fun x ↦ by simp) (LinearMap.ext fun x ↦ by simp)

/-- Defining equation for `Representation.toLinearEquiv`. -/
theorem toLinearEquiv_def (ρ : Representation E G V) (g : G) : ρ.toLinearEquiv g =
    LinearEquiv.ofLinearMap (ρ g) (ρ g⁻¹) (LinearMap.ext fun x ↦ by simp)
      (LinearMap.ext fun x ↦ by simp) := (rfl)

/-- Forward evaluation of `ρ.toLinearEquiv g` applies `ρ g`. -/
@[simp, grind =] theorem toLinearEquiv_apply (ρ : Representation E G V) (g : G) (v : V) :
    ρ.toLinearEquiv g v = ρ g v := (rfl)

/-- Inverse evaluation of `(ρ.toLinearEquiv g).symm` applies `ρ g⁻¹`. -/
@[simp, grind =] theorem toLinearEquiv_symm_apply (ρ : Representation E G V) (g : G) (v : V) :
    (ρ.toLinearEquiv g).symm v = ρ g⁻¹ v := (rfl)

private theorem toLinearEquiv_conj_apply (ρ : Representation E G V) (g h : G) :
    (ρ.toLinearEquiv h).conj (ρ g) = ρ (h * g * h⁻¹) := by
  ext v; simp [LinearEquiv.conj_apply]

/-- Conjugate elements of `G` have identical operator traces under `ρ`. -/
theorem trace_conj_group (ρ : Representation E G V) (g h : G) :
    LinearMap.trace E V (ρ (h * g * h⁻¹)) = LinearMap.trace E V (ρ g) := by
  rw [← toLinearEquiv_conj_apply, LinearMap.trace_conj']

/-- Conjugate elements of `G` have identical operator determinants under `ρ`. -/
theorem det_conj_group (ρ : Representation E G V) (g h : G) :
    LinearMap.det (ρ (h * g * h⁻¹)) = LinearMap.det (ρ g) := by
  rw [← toLinearEquiv_conj_apply, LinearEquiv.conj_apply, LinearMap.comp_assoc, LinearMap.det_conj]

/-- The well-defined conjugacy-class trace map `ConjClasses G → E` sending `[g]` to `tr(ρ g)`. -/
noncomputable def conjTrace (ρ : Representation E G V) : ConjClasses G → E :=
  Quotient.lift (fun g ↦ LinearMap.trace E V (ρ g)) fun g₁ g₂ hg ↦ by
    obtain ⟨h, rfl⟩ := isConj_iff.mp hg; exact (trace_conj_group ρ g₁ h).symm

/-- Defining quotient-lift equation for `Representation.conjTrace`. -/
theorem conjTrace_def (ρ : Representation E G V) :
    ρ.conjTrace = Quotient.lift (fun g ↦ LinearMap.trace E V (ρ g)) (fun g₁ g₂ hg ↦ by
      obtain ⟨h, rfl⟩ := isConj_iff.mp hg; exact (trace_conj_group ρ g₁ h).symm) := (rfl)

/-- Evaluating `ρ.conjTrace` on the conjugacy class `ConjClasses.mk g` gives `trace(ρ g)`. -/
@[simp, grind =] theorem conjTrace_mk (ρ : Representation E G V) (g : G) :
    ρ.conjTrace (ConjClasses.mk g) = LinearMap.trace E V (ρ g) := (rfl)

section FiniteFree

variable [Module.Free E V] [Module.Finite E V]

/-- Conjugate elements of `G` have identical characteristic polynomials on finite free `V`. -/
theorem charpoly_conj_group (ρ : Representation E G V) (g h : G) :
    (ρ (h * g * h⁻¹)).charpoly = (ρ g).charpoly := by
  rw [← toLinearEquiv_conj_apply, LinearEquiv.charpoly_conj]

/-- Conjugate elements of `G` have identical reversed characteristic polynomials on `V`. -/
theorem projectiveCharpolyRev_conj_group (ρ : Representation E G V) (g h : G) :
    (ρ (h * g * h⁻¹)).projectiveCharpolyRev = (ρ g).projectiveCharpolyRev := by
  rw [LinearMap.projectiveCharpolyRev_eq_reverse_charpoly,
    LinearMap.projectiveCharpolyRev_eq_reverse_charpoly, charpoly_conj_group]

/-- The conjugacy-class reversed characteristic (Euler) polynomial `ConjClasses G → E[X]` sending
`[g]` to `(ρ g).projectiveCharpolyRev = det(id - X ρ(g))`. -/
noncomputable def conjEulerPoly (ρ : Representation E G V) : ConjClasses G → E[X] :=
  Quotient.lift (fun g ↦ (ρ g).projectiveCharpolyRev) fun g₁ g₂ hg ↦ by
    obtain ⟨h, rfl⟩ := isConj_iff.mp hg; exact (projectiveCharpolyRev_conj_group ρ g₁ h).symm

/-- Defining quotient-lift equation for `Representation.conjEulerPoly`. -/
theorem conjEulerPoly_def (ρ : Representation E G V) :
    ρ.conjEulerPoly = Quotient.lift (fun g ↦ (ρ g).projectiveCharpolyRev) (fun g₁ g₂ hg ↦ by
      obtain ⟨h, rfl⟩ := isConj_iff.mp hg
      exact (projectiveCharpolyRev_conj_group ρ g₁ h).symm) := (rfl)

/-- Evaluating `ρ.conjEulerPoly` on `ConjClasses.mk g` gives `(ρ g).projectiveCharpolyRev`. -/
@[simp, grind =] theorem conjEulerPoly_mk (ρ : Representation E G V) (g : G) :
    ρ.conjEulerPoly (ConjClasses.mk g) = (ρ g).projectiveCharpolyRev := (rfl)

/-- Evaluating `ρ.conjEulerPoly c` at `0` yields `1`. -/
@[simp] theorem eval_zero_conjEulerPoly (ρ : Representation E G V) (c : ConjClasses G) :
    (ρ.conjEulerPoly c).eval 0 = 1 := by
  obtain ⟨g, rfl⟩ := ConjClasses.mk_surjective c
  rw [conjEulerPoly_mk, ← Polynomial.coeff_zero_eq_eval_zero,
    LinearMap.coeff_projectiveCharpolyRev_zero]

/-- The degree-`1` coefficient of `ρ.conjEulerPoly c` is `-ρ.conjTrace c`. -/
@[simp] theorem coeff_one_conjEulerPoly (ρ : Representation E G V) (c : ConjClasses G) :
    (ρ.conjEulerPoly c).coeff 1 = -ρ.conjTrace c := by
  obtain ⟨g, rfl⟩ := ConjClasses.mk_surjective c
  classical
  rw [conjEulerPoly_mk, conjTrace_mk,
    LinearMap.projectiveCharpolyRev_eq_charpolyRev (Module.Free.chooseBasis E V),
    Matrix.coeff_charpolyRev_eq_neg_trace,
    LinearMap.trace_eq_matrix_trace E (Module.Free.chooseBasis E V)]

/-- Because every `g : G` acts as an invertible `E`-linear automorphism, the degree of
`ρ.conjEulerPoly c` over a nontrivial commutative ring `E` equals `Module.finrank E V`. -/
theorem natDegree_conjEulerPoly [Nontrivial E] (ρ : Representation E G V) (c : ConjClasses G) :
    (ρ.conjEulerPoly c).natDegree = Module.finrank E V := by
  obtain ⟨g, rfl⟩ := ConjClasses.mk_surjective c
  rw [conjEulerPoly_mk]
  exact LinearMap.natDegree_projectiveCharpolyRev_eq_finrank_of_isUnit ⟨ρ.asGroupHom g, rfl⟩

/-- Multiplicativity of `conjEulerPoly` under direct sums `ρ.prod σ`. -/
@[simp] theorem conjEulerPoly_prod {W : Type*} [AddCommGroup W] [Module E W] [Module.Free E W]
    [Module.Finite E W] (ρ : Representation E G V) (σ : Representation E G W)
    (c : ConjClasses G) :
    (ρ.prod σ).conjEulerPoly c = ρ.conjEulerPoly c * σ.conjEulerPoly c := by
  obtain ⟨g, rfl⟩ := ConjClasses.mk_surjective c
  classical
  let bV := Module.Free.chooseBasis E V
  let bW := Module.Free.chooseBasis E W
  rw [conjEulerPoly_mk, conjEulerPoly_mk, conjEulerPoly_mk,
    LinearMap.projectiveCharpolyRev_eq_charpolyRev (bV.prod bW),
    LinearMap.projectiveCharpolyRev_eq_charpolyRev bV,
    LinearMap.projectiveCharpolyRev_eq_charpolyRev bW,
    show (ρ.prod σ) g = (ρ g).prodMap (σ g) from rfl,
    LinearMap.toMatrix_prodMap, Matrix.charpolyRev_fromBlocks_zero₂₁]

/-- Effect of twisting by `χ : G →* Eˣ` on `conjEulerPoly` at `[g]`: substituting `X ↦ χ(g) X`. -/
theorem conjEulerPoly_charTwist_mk (χ : G →* Eˣ) (ρ : Representation E G V) (g : G) :
    (charTwist χ ρ).conjEulerPoly (ConjClasses.mk g) =
      (ρ.conjEulerPoly (ConjClasses.mk g)).comp (C (χ g : E) * X) := by
  classical
  let b := Module.Free.chooseBasis E V
  rw [conjEulerPoly_mk, conjEulerPoly_mk, LinearMap.projectiveCharpolyRev_eq_charpolyRev b,
    LinearMap.projectiveCharpolyRev_eq_charpolyRev b, charTwist_apply, map_smul,
    Matrix.charpolyRev, Matrix.charpolyRev]
  let φ : E[X] →+* E[X] := Polynomial.compRingHom (C (χ g : E) * X)
  change _ = φ _; rw [RingHom.map_det]; congr 1
  refine Matrix.ext fun i j ↦ ?_
  rw [RingHom.mapMatrix_apply, Matrix.map_apply]
  by_cases hij : i = j <;> simp [φ, hij] <;> ring

end FiniteFree
/-- The reversed characteristic polynomial of `ofLinearCharacter χ` at `g` is `1 - χ(g) X`. -/
@[simp] theorem projectiveCharpolyRev_ofLinearCharacter (χ : G →* Eˣ) (g : G) :
    (ofLinearCharacter χ g).projectiveCharpolyRev = 1 - C (χ g : E) * X := by
  rw [LinearMap.projectiveCharpolyRev_eq_charpolyRev (Module.Basis.singleton Unit E)]
  have hmat : LinearMap.toMatrix (Module.Basis.singleton Unit E) (Module.Basis.singleton Unit E)
      (ofLinearCharacter χ g) = Matrix.diagonal (fun _ : Unit ↦ (χ g : E)) := by
    ext ⟨⟩ ⟨⟩; simp [LinearMap.toMatrix_apply]
  rw [hmat, Matrix.charpolyRev_diagonal]; simp

/-- The conjugacy-class Euler polynomial of `ofLinearCharacter χ` at `[g]` is `1 - χ(g) X`. -/
theorem conjEulerPoly_ofLinearCharacter_mk (χ : G →* Eˣ) (g : G) :
    (ofLinearCharacter χ).conjEulerPoly (ConjClasses.mk g) = 1 - C (χ g : E) * X := by
  rw [conjEulerPoly_mk, projectiveCharpolyRev_ofLinearCharacter]

end ConjugacyInvariants
section CompatibleSystems

variable (M : Type*) [Field M] {G : Type*} [Group G] {ι : Type*}
  {E : ι → Type*} [∀ i, Field (E i)] [∀ i, Algebra M (E i)]
  {𝒱 : Type*} (frob : 𝒱 → ConjClasses G) (S : ι → Set 𝒱)
  {V : ι → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module (E i) (V i)]
  [∀ i, FiniteDimensional (E i) (V i)]

/-- **Serre weakly compatible system over `M`.** An indexed family
`ρ i : Representation (E i) G (V i)` of finite-dimensional representations over extension fields
`E i` of `M` is weakly compatible relative to `(frob, S)` if at every place `v : 𝒱` there exists a
rational polynomial `Q ∈ M[X]` whose image in `(E i)[X]` equals `(ρ i).conjEulerPoly (frob v)` for
every `i` with `v ∉ S i`. -/
def IsWeaklyCompatibleSystem (ρ : ∀ i, Representation (E i) G (V i)) : Prop :=
  ∀ v : 𝒱, ∃ Q : M[X], ∀ i : ι, v ∉ S i →
    Q.map (algebraMap M (E i)) = (ρ i).conjEulerPoly (frob v)

/-- Unfolded characterization of `Representation.IsWeaklyCompatibleSystem`. -/
theorem isWeaklyCompatibleSystem_def (ρ : ∀ i, Representation (E i) G (V i)) :
    IsWeaklyCompatibleSystem M frob S ρ ↔
      ∀ v : 𝒱, ∃ Q : M[X], ∀ i : ι, v ∉ S i →
        Q.map (algebraMap M (E i)) = (ρ i).conjEulerPoly (frob v) := Iff.rfl

/-- `ρ` is a weakly compatible system over `M` relative to `(frob, S)` iff every place `v : 𝒱`
admits a rational polynomial `Q ∈ M[X]` matching `(ρ i).conjEulerPoly (frob v)` for `v ∉ S i`. -/
@[simp, grind =] theorem isWeaklyCompatibleSystem_iff {ρ : ∀ i, Representation (E i) G (V i)} :
    IsWeaklyCompatibleSystem M frob S ρ ↔
      ∀ v : 𝒱, ∃ Q : M[X], ∀ i : ι, v ∉ S i →
        Q.map (algebraMap M (E i)) = (ρ i).conjEulerPoly (frob v) := Iff.rfl

variable {M frob S}

/-- Any rational Frobenius polynomial witnessing compatibility at `v ∉ S i₀` satisfies
`Q.eval 0 = 1`. -/
theorem eval_zero_frobPoly_eq_one {ρ : ∀ i, Representation (E i) G (V i)} {v : 𝒱}
    {i₀ : ι} (hi₀ : v ∉ S i₀) {Q : M[X]}
    (hQ : ∀ i : ι, v ∉ S i → Q.map (algebraMap M (E i)) = (ρ i).conjEulerPoly (frob v)) :
    Q.eval 0 = 1 := by
  apply RingHom.injective (algebraMap M (E i₀))
  rw [map_one, ← Polynomial.coeff_zero_eq_eval_zero, ← Polynomial.coeff_map,
    Polynomial.coeff_zero_eq_eval_zero, hQ i₀ hi₀, eval_zero_conjEulerPoly]

namespace IsWeaklyCompatibleSystem

/-- **Uniqueness of rational Frobenius polynomials.** At every place `v : 𝒱` admitting `i₀` with
`v ∉ S i₀`, there exists a unique `Q ∈ M[X]` matching `(ρ i).conjEulerPoly (frob v)` across all
unramified `i`. -/
theorem existsUnique_frobPoly_of_notMem {ρ : ∀ i, Representation (E i) G (V i)}
    (hρ : IsWeaklyCompatibleSystem M frob S ρ) {v : 𝒱} {i₀ : ι} (hi₀ : v ∉ S i₀) :
    ∃! Q : M[X], ∀ i : ι, v ∉ S i →
      Q.map (algebraMap M (E i)) = (ρ i).conjEulerPoly (frob v) := by
  obtain ⟨Q, hQ⟩ := hρ v
  refine ⟨Q, hQ, fun Q' hQ' ↦ Polynomial.map_injective (algebraMap M (E i₀))
    (RingHom.injective _) ?_⟩
  rw [hQ' i₀ hi₀, hQ i₀ hi₀]

/-- **Uniqueness of rational Frobenius traces.** At every place `v : 𝒱` admitting `i₀` with
`v ∉ S i₀`, there exists a unique `a ∈ M` mapping to `(ρ i).conjTrace (frob v)` for all `i` with
`v ∉ S i`. -/
theorem existsUnique_frobTrace_of_notMem {ρ : ∀ i, Representation (E i) G (V i)}
    (hρ : IsWeaklyCompatibleSystem M frob S ρ) {v : 𝒱} {i₀ : ι} (hi₀ : v ∉ S i₀) :
    ∃! a : M, ∀ i : ι, v ∉ S i → algebraMap M (E i) a = (ρ i).conjTrace (frob v) := by
  obtain ⟨Q, hQ⟩ := hρ v
  refine ⟨-Q.coeff 1, fun i hi ↦ ?_, fun a' ha' ↦ RingHom.injective (algebraMap M (E i₀)) ?_⟩
  · have hc := congrArg (fun P : (E i)[X] ↦ P.coeff 1) (hQ i hi)
    rw [Polynomial.coeff_map, coeff_one_conjEulerPoly] at hc; rw [map_neg, hc, neg_neg]
  · have hc := congrArg (fun P : (E i₀)[X] ↦ P.coeff 1) (hQ i₀ hi₀)
    rw [Polynomial.coeff_map, coeff_one_conjEulerPoly] at hc; rw [ha' i₀ hi₀, map_neg, hc, neg_neg]

/-- **Uniform dimension across compatible members.** Any two members `i₁, i₂` sharing a common
unramified place `v` (`v ∉ S i₁` and `v ∉ S i₂`) have equal dimension. -/
theorem finrank_eq_of_notMem {ρ : ∀ i, Representation (E i) G (V i)}
    (hρ : IsWeaklyCompatibleSystem M frob S ρ) {v : 𝒱} {i₁ i₂ : ι}
    (hi₁ : v ∉ S i₁) (hi₂ : v ∉ S i₂) :
    Module.finrank (E i₁) (V i₁) = Module.finrank (E i₂) (V i₂) := by
  obtain ⟨Q, hQ⟩ := hρ v
  have h1 := congrArg Polynomial.natDegree (hQ i₁ hi₁)
  have h2 := congrArg Polynomial.natDegree (hQ i₂ hi₂)
  rw [natDegree_conjEulerPoly,
    Polynomial.natDegree_map_eq_of_injective (RingHom.injective _)] at h1 h2
  exact h1.symm.trans h2

/-- **Closure under direct sums.** -/
theorem prod {S' : ι → Set 𝒱} {W : ι → Type*} [∀ i, AddCommGroup (W i)]
    [∀ i, Module (E i) (W i)] [∀ i, FiniteDimensional (E i) (W i)]
    {ρ : ∀ i, Representation (E i) G (V i)} {ρ' : ∀ i, Representation (E i) G (W i)}
    (hρ : IsWeaklyCompatibleSystem M frob S ρ) (hρ' : IsWeaklyCompatibleSystem M frob S' ρ') :
    IsWeaklyCompatibleSystem M frob (fun i ↦ S i ∪ S' i) (fun i ↦ (ρ i).prod (ρ' i)) := by
  intro v; obtain ⟨Q, hQ⟩ := hρ v; obtain ⟨Q', hQ'⟩ := hρ' v
  refine ⟨Q * Q', fun i hv ↦ ?_⟩
  rw [Set.mem_union, not_or] at hv
  rw [Polynomial.map_mul, hQ i hv.1, hQ' i hv.2, conjEulerPoly_prod]

/-- **Closure under compatible `M`-rational character twists.** -/
theorem charTwist (χ : G →* Mˣ) {ρ : ∀ i, Representation (E i) G (V i)}
    (hρ : IsWeaklyCompatibleSystem M frob S ρ) :
    IsWeaklyCompatibleSystem M frob S
      (fun i ↦ Representation.charTwist
        ((Units.map (algebraMap M (E i)).toMonoidHom).comp χ) (ρ i)) := by
  intro v; obtain ⟨Q, hQ⟩ := hρ v; obtain ⟨g, hg⟩ := ConjClasses.mk_surjective (frob v)
  refine ⟨Q.comp (C (χ g : M) * X), fun i hi ↦ ?_⟩
  rw [← hg, conjEulerPoly_charTwist_mk, Polynomial.map_comp, hQ i hi, hg]; congr 1; simp

end IsWeaklyCompatibleSystem
end CompatibleSystems
/-! ### 5. Non-vacuity and separation witnesses for weakly compatible systems -/

section Witnesses

/-- Positive non-vacuity witness: the two-member constant sign-representation family indexed by
`Bool` over `ℚ` is a nontrivial weakly compatible system with empty exceptional sets. -/
theorem isWeaklyCompatibleSystem_zmodTwoSign :
    IsWeaklyCompatibleSystem ℚ (E := fun _ : Bool ↦ ℚ) (V := fun _ : Bool ↦ ℚ)
      (id : ConjClasses (Multiplicative (ZMod 2)) → ConjClasses (Multiplicative (ZMod 2)))
      (fun _ : Bool ↦ ∅) (fun _ : Bool ↦ ofLinearCharacter zmodTwoSignCharacterRat) :=
  fun c ↦ ⟨(ofLinearCharacter zmodTwoSignCharacterRat).conjEulerPoly c,
    fun _ _ ↦ Polynomial.map_id⟩

/-- Negative separation witness: pairing the trivial rank-one `ℚ`-representation at `false` with
`ofLinearCharacter zmodTwoSignCharacterRat` at `true` fails weak compatibility over `ℚ`. -/
theorem not_isWeaklyCompatibleSystem_zmodTwoMixed :
    ¬ IsWeaklyCompatibleSystem ℚ (E := fun _ : Bool ↦ ℚ) (V := fun _ : Bool ↦ ℚ)
      (id : ConjClasses (Multiplicative (ZMod 2)) → ConjClasses (Multiplicative (ZMod 2)))
      (fun _ : Bool ↦ ∅)
      (fun b : Bool ↦ if b then ofLinearCharacter zmodTwoSignCharacterRat
        else Representation.trivial ℚ (Multiplicative (ZMod 2)) ℚ) := by
  intro h; obtain ⟨Q, hQ⟩ := h (ConjClasses.mk (Multiplicative.ofAdd (1 : ZMod 2)))
  have hfalse := hQ false (Set.notMem_empty _)
  have htrue := hQ true (Set.notMem_empty _)
  simp only [Bool.false_eq_true, ↓reduceIte, id_eq] at hfalse htrue
  have hmap : Polynomial.map (algebraMap ℚ ℚ) Q = Q := Polynomial.map_id
  rw [hmap] at hfalse htrue
  have heq := htrue.symm.trans hfalse
  rw [← ofLinearCharacter_one, conjEulerPoly_ofLinearCharacter_mk,
    conjEulerPoly_ofLinearCharacter_mk] at heq
  have hc := congrArg (fun P : ℚ[X] ↦ P.coeff 1) heq
  simp only [coeff_sub, coeff_one, coeff_C_mul, coeff_X_one, mul_one,
    MonoidHom.one_apply, Units.val_one, zmodTwoSignCharacterRat_ofAdd_one, Units.val_neg] at hc
  norm_num at hc

end Witnesses
end Representation
