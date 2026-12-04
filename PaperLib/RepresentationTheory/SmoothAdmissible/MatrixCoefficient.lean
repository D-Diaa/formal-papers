module

public import PaperLib.RepresentationTheory.Reductive.SmoothAdmissible.Averaging
public import PaperLib.RepresentationTheory.Reductive.SmoothAdmissible.Basic
public import PaperLib.RepresentationTheory.Reductive.SmoothAdmissible.Contragredient
public import Mathlib.RepresentationTheory.Irreducible
public import Mathlib.Topology.LocallyConstant.Basic

import TauCeti.RepresentationTheory.Subrepresentation
import TauCeti.Topology.Algebra.Nonarchimedean.Pi
import Mathlib.Topology.Algebra.Nonarchimedean.Basic

/-!
# Smooth Contragredient Functoriality, Annihilator Duality, and Matrix Coefficients

This module develops contravariant functoriality and exactness of the smooth contragredient
functor, universal separation by smooth functionals and injectivity of canonical bidual
evaluation, the order-reversing smooth annihilator lattice isomorphism on admissible
representations, and smooth matrix coefficients together with their bi-invariance, local
constancy, translation laws, contragredient inversion, and faithful realizations of irreducible
representations.

Given a topological group `G` and an intertwining map `f : IntertwiningMap ρ σ`, precomposition
with `f` restricts to smooth linear functionals to define `f.smoothDualMap` from `σ.smoothDual` to
`ρ.smoothDual`. On locally compact nonarchimedean groups over a field of characteristic zero, the
smooth contragredient functor is contravariantly exact on smooth representations, smooth linear
functionals separate nonzero vectors of every smooth representation so that `ρ.smoothEval` is
universally injective, and smooth annihilators induce an order-reversing isomorphism between the
subrepresentation lattices of an admissible representation and its smooth contragredient. Pairing
orbit translates `ρ g v` against smooth functionals `φ` yields locally constant double-coset
bi-invariant matrix coefficients embedding irreducible representations into the right-translation
representation `rightRegularFun k G` on `G → k`.

## Main declarations

* `Representation.IntertwiningMap.smoothDualMap`, `Representation.Equiv.smoothDualEquiv`:
  contravariant action of the smooth contragredient on intertwining maps and representation
  equivalences.
* `Subrepresentation.smoothAnnihilator`, `Subrepresentation.smoothPreannihilator`: smooth
  annihilator and preannihilator subrepresentations in `ρ.smoothDual` and `ρ`.
* `Representation.IntertwiningMap.smoothDualMap_injective_of_surjective`,
  `Representation.IntertwiningMap.smoothDualMap_surjective_of_injective`,
  `Representation.IntertwiningMap.smoothDualMap_exact_of_exact`: contravariant exactness of the
  smooth contragredient functor.
* `Representation.IsSmooth.exists_smoothDual_apply_ne_zero`,
  `Representation.IsSmooth.injective_smoothEval`,
  `Representation.isAdmissible_iff_surjective_smoothEval`: separation of nonzero smooth vectors
  by smooth functionals, universal injectivity of bidual evaluation, and characterization of
  admissibility via surjectivity of `smoothEval`.
* `Representation.IsSmooth.smoothPreannihilator_smoothAnnihilator`,
  `Representation.IsAdmissible.smoothAnnihilator_smoothPreannihilator`,
  `Representation.smoothAnnihilatorOrderIso`,
  `Representation.IsAdmissible.isIrreducible_smoothDual_iff`: order-reversing smooth annihilator
  lattice isomorphism for admissible representations and irreducibility invariance under smooth
  contragredients.
* `Representation.smoothMatrixCoeff`, `Representation.smoothMatrixCoeffBilin`,
  `Representation.smoothMatrixCoeff_mul_mul_of_mem_invariants`,
  `Representation.IsSmooth.isLocallyConstant_smoothMatrixCoeff`,
  `Representation.IsSmooth.continuous_smoothMatrixCoeff`: smooth matrix coefficients, their
  bundled bilinearity, double-coset bi-invariance, local constancy, and continuity.
* `Representation.smoothMatrixCoeff_ρ_left`,
  `Representation.smoothMatrixCoeff_smoothDual_right`,
  `Representation.smoothMatrixCoeff_inv`,
  `Representation.smoothMatrixCoeff_intertwiningMap`: left/right translation identities,
  contragredient inversion, and functoriality of smooth matrix coefficients.
* `Representation.rightRegularFun`, `Representation.smoothMatrixCoeffIntertwiningMap`,
  `Representation.IsIrreducible.injective_smoothMatrixCoeff_of_ne_zero`,
  `Representation.IsIrreducible.exists_injective_smoothMatrixCoeff`: right-translation
  representation on `G → k` and faithful matrix-coefficient embeddings of irreducible
  representations.
* `Representation.exists_nontrivial_injective_smoothMatrixCoeff_cantor`,
  `Representation.exists_nontrivial_not_surjective_smoothEval`: domain-authentic `[Nontrivial]`
  witnesses for faithful locally constant matrix-coefficient embeddings on the compact
  nonarchimedean Cantor group and universal injectivity without surjectivity of `smoothEval`.
-/

public section

open scoped Topology

namespace Representation

/-! ### Contragredient functoriality on intertwining maps and equivalences -/

section ContragredientFunctor

variable {k G V W U : Type*} [CommSemiring k] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [AddCommMonoid V] [Module k V] [AddCommMonoid W] [Module k W]
  [AddCommMonoid U] [Module k U]

/-- The smooth contragredient map `σ.smoothDual → ρ.smoothDual` associated to a `G`-equivariant
`k`-linear map `f : IntertwiningMap ρ σ`, sending each smooth linear functional `ψ` on `W` to
`ψ ∘ f`. -/
@[expose] def IntertwiningMap.smoothDualMap {ρ : Representation k G V} {σ : Representation k G W}
    (f : IntertwiningMap ρ σ) : IntertwiningMap σ.smoothDual ρ.smoothDual :=
  (f.toLinearMap.dualMap.intertwiningMap_of_isIntertwiningMap σ.dual ρ.dual
    (IsIntertwiningMap.dualMap ⟨f.isIntertwining⟩).isIntertwining).mapSmooth

/-- Explicit unfolding of `Representation.IntertwiningMap.smoothDualMap` as the smooth restriction
of the algebraic transpose `f.toLinearMap.dualMap`. -/
theorem IntertwiningMap.smoothDualMap_def {ρ : Representation k G V} {σ : Representation k G W}
    (f : IntertwiningMap ρ σ) :
    f.smoothDualMap =
      (f.toLinearMap.dualMap.intertwiningMap_of_isIntertwiningMap σ.dual ρ.dual
        (IsIntertwiningMap.dualMap ⟨f.isIntertwining⟩).isIntertwining).mapSmooth :=
  rfl

/-- Underlying linear functional of `f.smoothDualMap ψ` as precomposition with `f`. -/
@[simp, grind =]
theorem IntertwiningMap.coe_smoothDualMap_apply {ρ : Representation k G V}
    {σ : Representation k G W} (f : IntertwiningMap ρ σ) (ψ : σ.dual.smoothSubmodule) :
    (f.smoothDualMap ψ : Module.Dual k V) = (ψ : Module.Dual k W).comp f.toLinearMap :=
  rfl

/-- Pointwise evaluation of `f.smoothDualMap ψ` at `v : V`. -/
@[simp, grind =]
theorem IntertwiningMap.smoothDualMap_apply_apply {ρ : Representation k G V}
    {σ : Representation k G W} (f : IntertwiningMap ρ σ) (ψ : σ.dual.smoothSubmodule) (v : V) :
    (f.smoothDualMap ψ : Module.Dual k V) v = (ψ : Module.Dual k W) (f v) :=
  rfl

/-- The smooth contragredient of the identity intertwining map is the identity. -/
@[simp]
theorem IntertwiningMap.smoothDualMap_id {ρ : Representation k G V} :
    (IntertwiningMap.id ρ).smoothDualMap = IntertwiningMap.id ρ.smoothDual := by
  ext ψ v
  rfl

/-- Contravariant functoriality of `smoothDualMap` on compositions of intertwining maps. -/
@[simp]
theorem IntertwiningMap.smoothDualMap_comp {ρ : Representation k G V} {σ : Representation k G W}
    {τ : Representation k G U} (g : IntertwiningMap σ τ) (f : IntertwiningMap ρ σ) :
    (g.comp f).smoothDualMap = f.smoothDualMap.comp g.smoothDualMap := by
  ext ψ v
  rfl

/-- Over any commutative semiring `k` and topological group `G`, the smooth contragredient map
`g.smoothDualMap` of a surjective `G`-equivariant linear map `g` is injective. -/
theorem IntertwiningMap.smoothDualMap_injective_of_surjective
    {ρ₂ : Representation k G V} {ρ₃ : Representation k G W}
    (g : IntertwiningMap ρ₂ ρ₃) (hg : Function.Surjective g) :
    Function.Injective g.smoothDualMap := by
  intro ψ₁ ψ₂ h
  apply Subtype.ext
  ext w
  obtain ⟨v, rfl⟩ := hg w
  exact congrArg (fun ξ : ρ₂.dual.smoothSubmodule ↦ (ξ : Module.Dual k V) v) h

/-- The contravariant representation equivalence `σ.smoothDual.Equiv ρ.smoothDual` induced by an
equivalence `e : ρ.Equiv σ`. -/
@[expose] def Equiv.smoothDualEquiv {ρ : Representation k G V} {σ : Representation k G W}
    (e : ρ.Equiv σ) : σ.smoothDual.Equiv ρ.smoothDual where
  toIntertwiningMap := e.toIntertwiningMap.smoothDualMap
  invFun := e.symm.toIntertwiningMap.smoothDualMap
  left_inv ψ := by
    apply Subtype.ext
    ext w
    exact congrArg (ψ : Module.Dual k W) (e.apply_symm_apply w)
  right_inv φ := by
    apply Subtype.ext
    ext v
    exact congrArg (φ : Module.Dual k V) (e.symm_apply_apply v)

/-- Explicit unfolding of `Representation.Equiv.smoothDualEquiv` on underlying intertwining
maps. -/
theorem Equiv.smoothDualEquiv_def {ρ : Representation k G V} {σ : Representation k G W}
    (e : ρ.Equiv σ) :
    e.smoothDualEquiv.toIntertwiningMap = e.toIntertwiningMap.smoothDualMap :=
  rfl

/-- Underlying linear functional of `e.smoothDualEquiv ψ` as precomposition with `e`. -/
@[simp, grind =]
theorem Equiv.coe_smoothDualEquiv_apply {ρ : Representation k G V} {σ : Representation k G W}
    (e : ρ.Equiv σ) (ψ : σ.dual.smoothSubmodule) :
    (e.smoothDualEquiv ψ : Module.Dual k V) = (ψ : Module.Dual k W).comp e.toLinearMap :=
  rfl

/-- Pointwise evaluation of `e.smoothDualEquiv ψ` at `v : V`. -/
@[simp, grind =]
theorem Equiv.smoothDualEquiv_apply_apply {ρ : Representation k G V} {σ : Representation k G W}
    (e : ρ.Equiv σ) (ψ : σ.dual.smoothSubmodule) (v : V) :
    (e.smoothDualEquiv ψ : Module.Dual k V) v = (ψ : Module.Dual k W) (e v) :=
  rfl

/-- The inverse of `e.smoothDualEquiv` equals `e.symm.smoothDualEquiv`. -/
@[simp]
theorem Equiv.smoothDualEquiv_symm {ρ : Representation k G V} {σ : Representation k G W}
    (e : ρ.Equiv σ) :
    e.smoothDualEquiv.symm = e.symm.smoothDualEquiv := by
  ext φ w
  rfl

/-- The smooth contragredient of the reflexive representation equivalence is reflexive. -/
@[simp]
theorem Equiv.smoothDualEquiv_refl {ρ : Representation k G V} :
    (Equiv.refl ρ).smoothDualEquiv = Equiv.refl ρ.smoothDual := by
  ext ψ v
  rfl

/-- Contravariant compatibility of `Equiv.smoothDualEquiv` with transitivity of equivalences. -/
@[simp]
theorem Equiv.smoothDualEquiv_trans {ρ : Representation k G V} {σ : Representation k G W}
    {τ : Representation k G U} (e₁ : ρ.Equiv σ) (e₂ : σ.Equiv τ) :
    (e₁.trans e₂).smoothDualEquiv = e₂.smoothDualEquiv.trans e₁.smoothDualEquiv := by
  ext ψ v
  rfl

end ContragredientFunctor

end Representation

/-! ### Smooth annihilators and preannihilators of subrepresentations -/

namespace Subrepresentation

section SmoothAnnihilator

variable {k G V : Type*} [CommSemiring k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [AddCommMonoid V] [Module k V] {ρ : Representation k G V}

/-- The smooth annihilator `U^{⊥, sm} ≤ ρ.smoothDual` of a `G`-subrepresentation `U ≤ ρ`,
consisting of all smooth linear functionals vanishing identically on `U`. -/
@[expose] def smoothAnnihilator (U : Subrepresentation ρ) :
    Subrepresentation ρ.smoothDual where
  toSubmodule :=
    { carrier := {φ : ρ.dual.smoothSubmodule | ∀ u ∈ U, (φ : Module.Dual k V) u = 0}
      zero_mem' := fun _ _ ↦ rfl
      add_mem' {φ₁ φ₂} h₁ h₂ u hu := by
        change (φ₁ : Module.Dual k V) u + (φ₂ : Module.Dual k V) u = 0
        rw [h₁ u hu, h₂ u hu, add_zero]
      smul_mem' c {φ} h u hu := by
        change c • (φ : Module.Dual k V) u = 0
        rw [h u hu, smul_zero] }
  apply_mem_toSubmodule g {φ} hφ u hu := by
    change (ρ.smoothDual g φ : Module.Dual k V) u = 0
    rw [Representation.smoothDual_apply_apply]
    exact hφ (ρ g⁻¹ u) (U.apply_mem_toSubmodule g⁻¹ hu)

/-- Carrier characterization of `Subrepresentation.smoothAnnihilator`. -/
theorem smoothAnnihilator_def (U : Subrepresentation ρ) :
    (U.smoothAnnihilator : Set ρ.dual.smoothSubmodule) =
      {φ : ρ.dual.smoothSubmodule | ∀ u ∈ U, (φ : Module.Dual k V) u = 0} :=
  rfl

/-- Membership characterization for `U.smoothAnnihilator`. -/
@[simp, grind =]
theorem mem_smoothAnnihilator_iff {U : Subrepresentation ρ} {φ : ρ.dual.smoothSubmodule} :
    φ ∈ U.smoothAnnihilator ↔ ∀ u ∈ U, (φ : Module.Dual k V) u = 0 :=
  Iff.rfl

/-- The smooth preannihilator `{v : V | ∀ ψ ∈ W, ψ v = 0}` in `ρ` of a `G`-subrepresentation
`W ≤ ρ.smoothDual`. -/
@[expose] def smoothPreannihilator (W : Subrepresentation ρ.smoothDual) :
    Subrepresentation ρ where
  toSubmodule :=
    { carrier := {v : V | ∀ ψ ∈ W, (ψ : Module.Dual k V) v = 0}
      zero_mem' := fun ψ _ ↦ map_zero (ψ : Module.Dual k V)
      add_mem' {v₁ v₂} h₁ h₂ ψ hψ := by
        rw [map_add, h₁ ψ hψ, h₂ ψ hψ, add_zero]
      smul_mem' c {v} h ψ hψ := by
        rw [map_smul, h ψ hψ, smul_zero] }
  apply_mem_toSubmodule g {v} hv ψ hψ := by
    have hψ' : ρ.smoothDual g⁻¹ ψ ∈ W := W.apply_mem_toSubmodule g⁻¹ hψ
    have h0 := hv (ρ.smoothDual g⁻¹ ψ) hψ'
    rwa [Representation.smoothDual_apply_apply, inv_inv] at h0

/-- Carrier characterization of `Subrepresentation.smoothPreannihilator`. -/
theorem smoothPreannihilator_def (W : Subrepresentation ρ.smoothDual) :
    (W.smoothPreannihilator : Set V) =
      {v : V | ∀ ψ ∈ W, (ψ : Module.Dual k V) v = 0} :=
  rfl

/-- Membership characterization for `W.smoothPreannihilator`. -/
@[simp, grind =]
theorem mem_smoothPreannihilator_iff {W : Subrepresentation ρ.smoothDual} {v : V} :
    v ∈ W.smoothPreannihilator ↔ ∀ ψ ∈ W, (ψ : Module.Dual k V) v = 0 :=
  Iff.rfl

/-- Taking smooth annihilators reverses inclusion of subrepresentations. -/
theorem smoothAnnihilator_antitone :
    Antitone (smoothAnnihilator (ρ := ρ)) :=
  fun _ _ hUW _ hφ u hu ↦ mem_smoothAnnihilator_iff.mp hφ u (hUW hu)

/-- Taking smooth preannihilators reverses inclusion of subrepresentations. -/
theorem smoothPreannihilator_antitone :
    Antitone (smoothPreannihilator (ρ := ρ)) :=
  fun _ _ hW _ hv ψ hψ ↦ mem_smoothPreannihilator_iff.mp hv ψ (hW hψ)

/-- Every subrepresentation is contained in the smooth preannihilator of its smooth
annihilator. -/
theorem le_smoothPreannihilator_smoothAnnihilator (U : Subrepresentation ρ) :
    U ≤ U.smoothAnnihilator.smoothPreannihilator :=
  fun u hu ↦ mem_smoothPreannihilator_iff.mpr fun _ hφ ↦ mem_smoothAnnihilator_iff.mp hφ u hu

/-- Every subrepresentation of the smooth contragredient is contained in the smooth annihilator of
its smooth preannihilator. -/
theorem le_smoothAnnihilator_smoothPreannihilator (W : Subrepresentation ρ.smoothDual) :
    W ≤ W.smoothPreannihilator.smoothAnnihilator :=
  fun ψ hψ ↦
    mem_smoothAnnihilator_iff.mpr fun _ hv ↦ mem_smoothPreannihilator_iff.mp hv ψ hψ


end SmoothAnnihilator

end Subrepresentation

namespace Representation

/-! ### Contragredient exactness, separation by smooth functionals, and admissible duality -/

section ContragredientInvariantsNaturality

variable {k G V₁ V₂ : Type*} [Field k] [CharZero k] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [AddCommGroup V₁] [Module k V₁] [AddCommGroup V₂] [Module k V₂]

/-- Naturality of `smoothDualInvariantsEquiv` with respect to `IntertwiningMap.smoothDualMap`:
under restriction to `K`-invariants for a compact open subgroup `K`, `f.smoothDualMap` corresponds
to the algebraic dual `(f|_{V₁^K})^*`. -/
theorem IntertwiningMap.smoothDualInvariantsEquiv_comp_smoothDualMap
    {ρ₁ : Representation k G V₁} {ρ₂ : Representation k G V₂}
    (hρ₁ : ρ₁.IsSmooth) (hρ₂ : ρ₂.IsSmooth) (f : IntertwiningMap ρ₁ ρ₂)
    (K : OpenSubgroup G) (hK : IsCompact (K : Set G)) :
    (smoothDualInvariantsEquiv hρ₁ K hK).toLinearMap.comp
        (IntertwiningMap.invariantsMap (W := ρ₁.dual.smoothSubmodule)
          (f.smoothDualMap.res K.toSubgroup.subtype)) =
      (f.res K.toSubgroup.subtype).invariantsMap.dualMap.comp
        (smoothDualInvariantsEquiv hρ₂ K hK).toLinearMap := by
  ext ψ v
  simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
    smoothDualInvariantsEquiv_apply, IntertwiningMap.coe_invariantsMap_apply,
    IntertwiningMap.coe_res, IntertwiningMap.smoothDualMap_apply_apply, LinearMap.dualMap_apply]

end ContragredientInvariantsNaturality

section ContragredientExactness

variable {k G V V₁ V₂ V₃ : Type*} [Field k] [CharZero k] [Group G] [TopologicalSpace G]
  [NonarchimedeanGroup G] [LocallyCompactSpace G] [AddCommGroup V] [Module k V]
  [AddCommGroup V₁] [Module k V₁] [AddCommGroup V₂] [Module k V₂]
  [AddCommGroup V₃] [Module k V₃]

/-- On a locally compact nonarchimedean group over a field of characteristic zero, the smooth
contragredient map `f.smoothDualMap` of an injective `G`-equivariant linear map `f` between smooth
representations is surjective. -/
theorem IntertwiningMap.smoothDualMap_surjective_of_injective
    {ρ₁ : Representation k G V₁} {ρ₂ : Representation k G V₂}
    (hρ₁ : ρ₁.IsSmooth) (hρ₂ : ρ₂.IsSmooth)
    (f : IntertwiningMap ρ₁ ρ₂) (hf : Function.Injective f) :
    Function.Surjective f.smoothDualMap := by
  intro φ₁
  obtain ⟨K, hK, hφ₁K⟩ :=
    (mem_smoothSubmodule_iff_exists_compact_openSubgroup ρ₁.dual
      (φ₁ : Module.Dual k V₁)).mp φ₁.2
  have hφ₁inv : φ₁ ∈ invariants (V := ρ₁.dual.smoothSubmodule)
      (ρ₁.smoothDual.comp K.toSubgroup.subtype) :=
    fun x ↦ Subtype.ext (hφ₁K x)
  have hfK_inj : Function.Injective (f.res K.toSubgroup.subtype).invariantsMap := by
    intro u₁ u₂ hu
    have hval := congrArg Subtype.val hu
    simp only [IntertwiningMap.coe_invariantsMap_apply, IntertwiningMap.coe_res] at hval
    exact Subtype.ext (hf hval)
  obtain ⟨ℓ₂, hℓ₂⟩ := LinearMap.dualMap_surjective_of_injective hfK_inj
    (smoothDualInvariantsEquiv hρ₁ K hK ⟨φ₁, hφ₁inv⟩)
  refine ⟨((smoothDualInvariantsEquiv hρ₂ K hK).symm ℓ₂).1, ?_⟩
  have hnat := LinearMap.congr_fun
    (f.smoothDualInvariantsEquiv_comp_smoothDualMap hρ₁ hρ₂ K hK)
    ((smoothDualInvariantsEquiv hρ₂ K hK).symm ℓ₂)
  simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
    LinearEquiv.apply_symm_apply] at hnat
  rw [hℓ₂] at hnat
  have hval := congrArg Subtype.val ((smoothDualInvariantsEquiv hρ₁ K hK).injective hnat)
  simpa only [IntertwiningMap.coe_invariantsMap_apply, IntertwiningMap.coe_res] using hval

/-- On a locally compact nonarchimedean group over a field of characteristic zero, the smooth
contragredient functor reverses exact pairs of `G`-equivariant linear maps between smooth
representations. -/
theorem IntertwiningMap.smoothDualMap_exact_of_exact
    {ρ₁ : Representation k G V₁} {ρ₂ : Representation k G V₂}
    {ρ₃ : Representation k G V₃}
    (hρ₁ : ρ₁.IsSmooth) (hρ₂ : ρ₂.IsSmooth) (hρ₃ : ρ₃.IsSmooth)
    (f : IntertwiningMap ρ₁ ρ₂) (g : IntertwiningMap ρ₂ ρ₃) (hfg : Function.Exact f g) :
    Function.Exact g.smoothDualMap f.smoothDualMap := by
  intro φ₂
  refine ⟨fun h ↦ ?_, ?_⟩
  · obtain ⟨K, hK, hφ₂K⟩ :=
      (mem_smoothSubmodule_iff_exists_compact_openSubgroup ρ₂.dual
        (φ₂ : Module.Dual k V₂)).mp φ₂.2
    have hφ₂inv : φ₂ ∈ invariants (V := ρ₂.dual.smoothSubmodule)
        (ρ₂.smoothDual.comp K.toSubgroup.subtype) :=
      fun x ↦ Subtype.ext (hφ₂K x)
    have hexK : Function.Exact (f.res K.toSubgroup.subtype).invariantsMap
        (g.res K.toSubgroup.subtype).invariantsMap :=
      invariants_exact_of_exact f g hρ₁ hfg K hK
    have hℓ₂ker : smoothDualInvariantsEquiv hρ₂ K hK ⟨φ₂, hφ₂inv⟩ ∈
        (LinearMap.ker (g.res K.toSubgroup.subtype).invariantsMap).dualAnnihilator := by
      rw [Submodule.mem_dualAnnihilator]
      intro v hv
      obtain ⟨u, hu⟩ := (hexK v).mp hv
      rw [← hu, smoothDualInvariantsEquiv_apply, IntertwiningMap.coe_invariantsMap_apply,
        IntertwiningMap.coe_res, ← IntertwiningMap.smoothDualMap_apply_apply, h,
        ZeroMemClass.coe_zero, LinearMap.zero_apply]
    rw [← LinearMap.range_dualMap_eq_dualAnnihilator_ker] at hℓ₂ker
    obtain ⟨ℓ₃, hℓ₃⟩ := hℓ₂ker
    refine ⟨((smoothDualInvariantsEquiv hρ₃ K hK).symm ℓ₃).1, ?_⟩
    have hnat := LinearMap.congr_fun
      (g.smoothDualInvariantsEquiv_comp_smoothDualMap hρ₂ hρ₃ K hK)
      ((smoothDualInvariantsEquiv hρ₃ K hK).symm ℓ₃)
    simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
      LinearEquiv.apply_symm_apply] at hnat
    rw [hℓ₃] at hnat
    have hval := congrArg Subtype.val ((smoothDualInvariantsEquiv hρ₂ K hK).injective hnat)
    simpa only [IntertwiningMap.coe_invariantsMap_apply, IntertwiningMap.coe_res] using hval
  · rintro ⟨φ₃, rfl⟩
    apply Subtype.ext
    ext v₁
    change (φ₃ : Module.Dual k V₃) (g (f v₁)) = 0
    rw [(hfg (f v₁)).mpr ⟨v₁, rfl⟩, map_zero]

/-- On a locally compact nonarchimedean group over a field of characteristic zero, smooth linear
functionals separate nonzero vectors of every smooth representation `ρ`: for every `v ≠ 0`, there
exists `φ : ρ.dual.smoothSubmodule` with `φ v ≠ 0`. -/
theorem IsSmooth.exists_smoothDual_apply_ne_zero {ρ : Representation k G V} (hρ : ρ.IsSmooth)
    {v : V} (hv : v ≠ 0) :
    ∃ φ : ρ.dual.smoothSubmodule, (φ : Module.Dual k V) v ≠ 0 := by
  have hvsm : v ∈ ρ.smoothSubmodule := mem_smoothSubmodule_iff.mpr (isSmooth_iff.mp hρ v)
  obtain ⟨K, hK, hvK⟩ :=
    (mem_smoothSubmodule_iff_exists_compact_openSubgroup ρ v).mp hvsm
  have hvK_ne : (⟨v, hvK⟩ : invariants (ρ.comp K.toSubgroup.subtype)) ≠ 0 :=
    fun h ↦ hv (congrArg Subtype.val h)
  obtain ⟨ℓ, hℓ⟩ := Module.Projective.exists_dual_eq_one k hvK_ne
  refine ⟨((smoothDualInvariantsEquiv hρ K hK).symm ℓ).1, ?_⟩
  rw [smoothDualInvariantsEquiv_symm_apply]
  have havg : (⟨smoothAverage ρ hρ K hK v, smoothAverage_mem_invariants ρ hρ K hK v⟩ :
      invariants (ρ.comp K.toSubgroup.subtype)) = ⟨v, hvK⟩ :=
    Subtype.ext (smoothAverage_eq_self_of_mem ρ hρ K hK hvK)
  rw [havg, hℓ]
  exact one_ne_zero

/-- On a locally compact nonarchimedean group over a field of characteristic zero, the canonical
bidual evaluation `ρ.smoothEval hρ` is injective for every smooth representation `ρ` (without
assuming admissibility). -/
theorem IsSmooth.injective_smoothEval {ρ : Representation k G V} (hρ : ρ.IsSmooth) :
    Function.Injective (ρ.smoothEval hρ) := by
  rw [← IntertwiningMap.coe_toLinearMap, injective_iff_map_eq_zero]
  intro v hv
  by_contra hne
  obtain ⟨φ, hφ⟩ := hρ.exists_smoothDual_apply_ne_zero hne
  apply hφ
  have happ := congrArg (fun ξ : ρ.smoothDual.dual.smoothSubmodule ↦
    (ξ : Module.Dual k ρ.dual.smoothSubmodule) φ) hv
  simpa only [IntertwiningMap.toLinearMap_apply, smoothEval_apply_apply,
    ZeroMemClass.coe_zero, LinearMap.zero_apply] using happ

/-- On a locally compact nonarchimedean group over a field of characteristic zero, a smooth
representation `ρ` is admissible if and only if its canonical bidual evaluation `ρ.smoothEval hρ`
is surjective. -/
theorem isAdmissible_iff_surjective_smoothEval {ρ : Representation k G V} (hρ : ρ.IsSmooth) :
    ρ.IsAdmissible ↔ Function.Surjective (ρ.smoothEval hρ) := by
  rw [← bijective_smoothEval_iff_isAdmissible hρ, Function.Bijective,
    and_iff_right hρ.injective_smoothEval]

/-- On a locally compact nonarchimedean group over a field of characteristic zero, every
`G`-subrepresentation `U` of a smooth representation `ρ` equals the smooth preannihilator of its
smooth annihilator. -/
theorem IsSmooth.smoothPreannihilator_smoothAnnihilator {ρ : Representation k G V}
    (hρ : ρ.IsSmooth) (U : Subrepresentation ρ) :
    U.smoothAnnihilator.smoothPreannihilator = U := by
  refine le_antisymm ?_ U.le_smoothPreannihilator_smoothAnnihilator
  intro v hv
  by_contra hvU
  let π : IntertwiningMap ρ U.quotient :=
    { toLinearMap := U.toSubmodule.mkQ
      isIntertwining' g := by
        ext x
        rfl }
  have hπsurj : Function.Surjective π := Submodule.mkQ_surjective U.toSubmodule
  have hqsm : U.quotient.IsSmooth := hρ.of_surjective π hπsurj
  have hπv : π v ≠ 0 := by
    change U.toSubmodule.mkQ v ≠ 0
    rwa [Submodule.mkQ_apply, ne_eq, Submodule.Quotient.mk_eq_zero,
      Subrepresentation.mem_toSubmodule]
  obtain ⟨φbar, hφbar⟩ := hqsm.exists_smoothDual_apply_ne_zero hπv
  have hmem : π.smoothDualMap φbar ∈ U.smoothAnnihilator := by
    rw [Subrepresentation.mem_smoothAnnihilator_iff]
    intro u hu
    rw [IntertwiningMap.smoothDualMap_apply_apply]
    have hπu : π u = 0 :=
      (Submodule.Quotient.mk_eq_zero U.toSubmodule).mpr (Subrepresentation.mem_toSubmodule.mpr hu)
    rw [hπu, map_zero]
  have hzero := Subrepresentation.mem_smoothPreannihilator_iff.mp hv (π.smoothDualMap φbar) hmem
  rw [IntertwiningMap.smoothDualMap_apply_apply] at hzero
  exact hφbar hzero

/-- On a locally compact nonarchimedean group over a field of characteristic zero, every
`G`-subrepresentation `W ≤ ρ.smoothDual` of the smooth contragredient of an admissible
representation `ρ` equals the smooth annihilator of its smooth preannihilator. -/
theorem IsAdmissible.smoothAnnihilator_smoothPreannihilator {ρ : Representation k G V}
    (hadm : ρ.IsAdmissible) (W : Subrepresentation ρ.smoothDual) :
    W.smoothPreannihilator.smoothAnnihilator = W := by
  refine le_antisymm ?_ W.le_smoothAnnihilator_smoothPreannihilator
  have hpre : W.smoothAnnihilator.smoothPreannihilator = W :=
    IsSmooth.smoothPreannihilator_smoothAnnihilator (V := ρ.dual.smoothSubmodule)
      ρ.isSmooth_smoothDual W
  intro φ hφ
  rw [← hpre, Subrepresentation.mem_smoothPreannihilator_iff]
  intro Ψ hΨ
  obtain ⟨v, rfl⟩ := ((bijective_smoothEval_iff_isAdmissible hadm.isSmooth).mpr hadm).2 Ψ
  have hv : v ∈ W.smoothPreannihilator := by
    rw [Subrepresentation.mem_smoothPreannihilator_iff]
    intro ψ hψ
    have h := Subrepresentation.mem_smoothAnnihilator_iff.mp hΨ ψ hψ
    rwa [smoothEval_apply_apply] at h
  rw [smoothEval_apply_apply]
  exact Subrepresentation.mem_smoothAnnihilator_iff.mp hφ v hv

/-- For an admissible representation `ρ` of a locally compact nonarchimedean group over a field of
characteristic zero, smooth annihilator and smooth preannihilator define an order-reversing lattice
isomorphism `(Subrepresentation ρ)ᵒᵈ ≃o Subrepresentation ρ.smoothDual`. -/
@[expose] def smoothAnnihilatorOrderIso {ρ : Representation k G V} (hadm : ρ.IsAdmissible) :
    (Subrepresentation ρ)ᵒᵈ ≃o Subrepresentation ρ.smoothDual where
  toFun U := (OrderDual.ofDual U).smoothAnnihilator
  invFun W := OrderDual.toDual W.smoothPreannihilator
  left_inv U := congrArg OrderDual.toDual
    (hadm.isSmooth.smoothPreannihilator_smoothAnnihilator (OrderDual.ofDual U))
  right_inv W := hadm.smoothAnnihilator_smoothPreannihilator W
  map_rel_iff' {U₁ U₂} := by
    refine ⟨fun h ↦ ?_, fun h ↦ Subrepresentation.smoothAnnihilator_antitone h⟩
    change OrderDual.ofDual U₂ ≤ OrderDual.ofDual U₁
    rw [← hadm.isSmooth.smoothPreannihilator_smoothAnnihilator (OrderDual.ofDual U₂),
      ← hadm.isSmooth.smoothPreannihilator_smoothAnnihilator (OrderDual.ofDual U₁)]
    exact Subrepresentation.smoothPreannihilator_antitone h

/-- Explicit unfolding of the underlying equivalence of
`Representation.smoothAnnihilatorOrderIso`. -/
theorem smoothAnnihilatorOrderIso_def {ρ : Representation k G V} (hadm : ρ.IsAdmissible) :
    (smoothAnnihilatorOrderIso hadm).toEquiv =
      { toFun := fun U ↦ (OrderDual.ofDual U).smoothAnnihilator
        invFun := fun W ↦ OrderDual.toDual W.smoothPreannihilator
        left_inv := fun U ↦ congrArg OrderDual.toDual
          (hadm.isSmooth.smoothPreannihilator_smoothAnnihilator (OrderDual.ofDual U))
        right_inv := fun W ↦ hadm.smoothAnnihilator_smoothPreannihilator W } :=
  rfl

/-- Forward action of `smoothAnnihilatorOrderIso hadm` taking `U` to its smooth annihilator. -/
@[simp, grind =]
theorem smoothAnnihilatorOrderIso_apply {ρ : Representation k G V} (hadm : ρ.IsAdmissible)
    (U : (Subrepresentation ρ)ᵒᵈ) :
    smoothAnnihilatorOrderIso hadm U = (OrderDual.ofDual U).smoothAnnihilator :=
  rfl

/-- Inverse action of `smoothAnnihilatorOrderIso hadm` taking `W` to its smooth preannihilator. -/
@[simp, grind =]
theorem smoothAnnihilatorOrderIso_symm_apply {ρ : Representation k G V} (hadm : ρ.IsAdmissible)
    (W : Subrepresentation ρ.smoothDual) :
    (smoothAnnihilatorOrderIso hadm).symm W = OrderDual.toDual W.smoothPreannihilator :=
  rfl

/-- For an admissible representation `ρ` of a locally compact nonarchimedean group over a field of
characteristic zero, the smooth contragredient `ρ.smoothDual` is irreducible if and only if `ρ` is
irreducible. -/
theorem IsAdmissible.isIrreducible_smoothDual_iff {ρ : Representation k G V}
    (hadm : ρ.IsAdmissible) :
    IsIrreducible (V := ρ.dual.smoothSubmodule) ρ.smoothDual ↔ ρ.IsIrreducible :=
  (smoothAnnihilatorOrderIso hadm).isSimpleOrder_iff.symm.trans
    isSimpleOrder_iff_isSimpleOrder_orderDual.symm

end ContragredientExactness

/-! ### Smooth matrix coefficients, bi-invariance, translation laws, and irreducible embeddings -/

section MatrixCoeffBasic

variable {k G V : Type*} [CommSemiring k] [Group G] [TopologicalSpace G]
  [AddCommMonoid V] [Module k V]

/-- The smooth matrix coefficient `c_{v, φ} : G → k` attached to a vector `v : V` and a smooth
linear functional `φ : ρ.dual.smoothSubmodule`, sending `g` to `φ (ρ g v)`. -/
@[expose] def smoothMatrixCoeff (ρ : Representation k G V) (v : V)
    (φ : ρ.dual.smoothSubmodule) : G → k :=
  fun g ↦ (φ : Module.Dual k V) (ρ g v)

/-- Explicit function-level unfolding of `Representation.smoothMatrixCoeff`. -/
theorem smoothMatrixCoeff_def (ρ : Representation k G V) (v : V)
    (φ : ρ.dual.smoothSubmodule) :
    smoothMatrixCoeff ρ v φ = fun g ↦ (φ : Module.Dual k V) (ρ g v) :=
  rfl

/-- Pointwise evaluation of `smoothMatrixCoeff ρ v φ` at `g : G`. -/
@[simp, grind =]
theorem smoothMatrixCoeff_apply (ρ : Representation k G V) (v : V)
    (φ : ρ.dual.smoothSubmodule) (g : G) :
    smoothMatrixCoeff ρ v φ g = (φ : Module.Dual k V) (ρ g v) :=
  rfl

/-- Evaluating `smoothMatrixCoeff ρ v φ` at `1 : G` recovers `φ v`. -/
@[grind =]
theorem smoothMatrixCoeff_one (ρ : Representation k G V) (v : V)
    (φ : ρ.dual.smoothSubmodule) :
    smoothMatrixCoeff ρ v φ 1 = (φ : Module.Dual k V) v := by
  simp only [smoothMatrixCoeff_apply, map_one, one_apply_eq_self]

/-- The matrix coefficient attached to the zero vector is identically zero. -/
@[simp]
theorem smoothMatrixCoeff_zero_left (ρ : Representation k G V) (φ : ρ.dual.smoothSubmodule) :
    smoothMatrixCoeff ρ 0 φ = 0 := by
  ext g
  simp only [smoothMatrixCoeff_apply, map_zero, Pi.zero_apply]

/-- The matrix coefficient attached to the zero functional is identically zero. -/
@[simp]
theorem smoothMatrixCoeff_zero_right (ρ : Representation k G V) (v : V) :
    smoothMatrixCoeff ρ v 0 = 0 := by
  ext g
  simp only [smoothMatrixCoeff_apply, ZeroMemClass.coe_zero, LinearMap.zero_apply, Pi.zero_apply]

/-- Additivity of `smoothMatrixCoeff` in the vector argument. -/
theorem smoothMatrixCoeff_add_left (ρ : Representation k G V) (v₁ v₂ : V)
    (φ : ρ.dual.smoothSubmodule) :
    smoothMatrixCoeff ρ (v₁ + v₂) φ =
      smoothMatrixCoeff ρ v₁ φ + smoothMatrixCoeff ρ v₂ φ := by
  ext g
  simp only [smoothMatrixCoeff_apply, map_add, Pi.add_apply]

/-- Additivity of `smoothMatrixCoeff` in the smooth functional argument. -/
theorem smoothMatrixCoeff_add_right (ρ : Representation k G V) (v : V)
    (φ₁ φ₂ : ρ.dual.smoothSubmodule) :
    smoothMatrixCoeff ρ v (φ₁ + φ₂) =
      smoothMatrixCoeff ρ v φ₁ + smoothMatrixCoeff ρ v φ₂ := by
  ext g
  simp only [smoothMatrixCoeff_apply, Submodule.coe_add, LinearMap.add_apply, Pi.add_apply]

/-- Scalar homogeneity of `smoothMatrixCoeff` in the vector argument. -/
theorem smoothMatrixCoeff_smul_left (ρ : Representation k G V) (c : k) (v : V)
    (φ : ρ.dual.smoothSubmodule) :
    smoothMatrixCoeff ρ (c • v) φ = c • smoothMatrixCoeff ρ v φ := by
  ext g
  simp only [smoothMatrixCoeff_apply, map_smul, Pi.smul_apply]

/-- Scalar homogeneity of `smoothMatrixCoeff` in the smooth functional argument. -/
theorem smoothMatrixCoeff_smul_right (ρ : Representation k G V) (v : V) (c : k)
    (φ : ρ.dual.smoothSubmodule) :
    smoothMatrixCoeff ρ v (c • φ) = c • smoothMatrixCoeff ρ v φ := by
  ext g
  simp only [smoothMatrixCoeff_apply, SetLike.val_smul, LinearMap.smul_apply, Pi.smul_apply]

/-- The bundled `k`-bilinear map `V →ₗ[k] ρ.dual.smoothSubmodule →ₗ[k] (G → k)` assigning to
`(v, φ)` its smooth matrix coefficient `smoothMatrixCoeff ρ v φ`. -/
@[expose] def smoothMatrixCoeffBilin (ρ : Representation k G V) :
    V →ₗ[k] ρ.dual.smoothSubmodule →ₗ[k] (G → k) where
  toFun v :=
    { toFun φ := smoothMatrixCoeff ρ v φ
      map_add' φ₁ φ₂ := smoothMatrixCoeff_add_right ρ v φ₁ φ₂
      map_smul' c φ := smoothMatrixCoeff_smul_right ρ v c φ }
  map_add' v₁ v₂ := LinearMap.ext fun φ ↦ smoothMatrixCoeff_add_left ρ v₁ v₂ φ
  map_smul' c v := LinearMap.ext fun φ ↦ smoothMatrixCoeff_smul_left ρ c v φ

/-- Explicit unfolding of `Representation.smoothMatrixCoeffBilin` on `v : V`. -/
theorem smoothMatrixCoeffBilin_def (ρ : Representation k G V) (v : V) :
    ⇑(smoothMatrixCoeffBilin ρ v) = smoothMatrixCoeff ρ v :=
  rfl

/-- Evaluation of `smoothMatrixCoeffBilin ρ` at `(v, φ)`. -/
@[simp, grind =]
theorem smoothMatrixCoeffBilin_apply_apply (ρ : Representation k G V) (v : V)
    (φ : ρ.dual.smoothSubmodule) :
    smoothMatrixCoeffBilin ρ v φ = smoothMatrixCoeff ρ v φ :=
  rfl

/-- Right-translation equivariance of `smoothMatrixCoeff` in the vector argument: acting on `v` by
`ρ x` shifts the group argument on the right by `x`. -/
@[simp, grind =]
theorem smoothMatrixCoeff_ρ_left (ρ : Representation k G V) (x : G) (v : V)
    (φ : ρ.dual.smoothSubmodule) (g : G) :
    smoothMatrixCoeff ρ (ρ x v) φ g = smoothMatrixCoeff ρ v φ (g * x) := by
  simp only [smoothMatrixCoeff_apply, map_mul, mul_apply_eq_comp]

end MatrixCoeffBasic

section MatrixCoeffTopologicalGroup

variable {k G V W : Type*} [CommSemiring k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [AddCommMonoid V] [Module k V] [AddCommMonoid W] [Module k W]

/-- Left-translation equivariance of `smoothMatrixCoeff` in the smooth functional argument: acting
on `φ` by `ρ.smoothDual y` shifts the group argument on the left by `y⁻¹`. -/
@[simp, grind =]
theorem smoothMatrixCoeff_smoothDual_right (ρ : Representation k G V) (v : V) (y : G)
    (φ : ρ.dual.smoothSubmodule) (g : G) :
    smoothMatrixCoeff ρ v (ρ.smoothDual y φ) g = smoothMatrixCoeff ρ v φ (y⁻¹ * g) := by
  simp only [smoothMatrixCoeff_apply, smoothDual_apply_apply, map_mul, mul_apply_eq_comp]

/-- Contragredient inversion identity for smooth matrix coefficients: evaluating `c_{v, φ}` at
`g⁻¹` equals evaluating the contragredient matrix coefficient `c_{φ, ev_V(v)}` at `g`. -/
theorem smoothMatrixCoeff_inv {ρ : Representation k G V} (hρ : ρ.IsSmooth) (v : V)
    (φ : ρ.dual.smoothSubmodule) (g : G) :
    smoothMatrixCoeff ρ v φ g⁻¹ = smoothMatrixCoeff ρ.smoothDual φ (ρ.smoothEval hρ v) g :=
  rfl

/-- Functoriality (adjunction identity) of smooth matrix coefficients along an intertwining map
`f : IntertwiningMap ρ σ`: `c_{f(v), ψ} = c_{v, f̃(ψ)}`. -/
theorem smoothMatrixCoeff_intertwiningMap {ρ : Representation k G V} {σ : Representation k G W}
    (f : IntertwiningMap ρ σ) (v : V) (ψ : σ.dual.smoothSubmodule) :
    smoothMatrixCoeff σ (f v) ψ = smoothMatrixCoeff ρ v (f.smoothDualMap ψ) := by
  ext g
  simp only [smoothMatrixCoeff_apply, IntertwiningMap.smoothDualMap_apply_apply,
    IntertwiningMap.isIntertwining]

/-- Every smooth matrix coefficient of a smooth representation of a topological group `G` is
locally constant on `G`. -/
theorem IsSmooth.isLocallyConstant_smoothMatrixCoeff {ρ : Representation k G V}
    (hρ : ρ.IsSmooth) (v : V) (φ : ρ.dual.smoothSubmodule) :
    IsLocallyConstant (smoothMatrixCoeff ρ v φ) := by
  rw [IsLocallyConstant.iff_exists_open]
  intro g
  obtain ⟨U, hU⟩ := isSmooth_iff.mp hρ v
  refine ⟨(g * ·) '' (U : Set G), isOpenMap_mul_left g U.toSubgroup U.isOpen,
    ⟨1, U.one_mem, mul_one g⟩, ?_⟩
  rintro _ ⟨u, hu, rfl⟩
  simp only [smoothMatrixCoeff_apply, map_mul, mul_apply_eq_comp, hU u hu]

/-- Every smooth matrix coefficient of a smooth representation is continuous into any topological
space structure on the scalar semiring `k` (in particular, when `k` carries the discrete
topology). -/
theorem IsSmooth.continuous_smoothMatrixCoeff [TopologicalSpace k]
    {ρ : Representation k G V} (hρ : ρ.IsSmooth) (v : V) (φ : ρ.dual.smoothSubmodule) :
    Continuous (smoothMatrixCoeff ρ v φ) :=
  (hρ.isLocallyConstant_smoothMatrixCoeff v φ).continuous

end MatrixCoeffTopologicalGroup

section MatrixCoeffBiInvariance

variable {k G V : Type*} [CommRing k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [AddCommGroup V] [Module k V]

/-- Double-coset bi-invariance of smooth matrix coefficients: if `v` is fixed by an open subgroup
`U₁ ≤ G` and `φ` is fixed by an open subgroup `U₂ ≤ G`, then `smoothMatrixCoeff ρ v φ` is
constant on every double coset `U₂ g U₁`. -/
theorem smoothMatrixCoeff_mul_mul_of_mem_invariants {ρ : Representation k G V}
    {U₁ U₂ : OpenSubgroup G} {v : V} {φ : ρ.dual.smoothSubmodule}
    (hv : v ∈ invariants (ρ.comp U₁.toSubgroup.subtype))
    (hφ : φ ∈ invariants (V := ρ.dual.smoothSubmodule)
      (ρ.smoothDual.comp U₂.toSubgroup.subtype))
    {u₁ u₂ : G} (hu₁ : u₁ ∈ U₁) (hu₂ : u₂ ∈ U₂) (g : G) :
    smoothMatrixCoeff ρ v φ (u₂ * g * u₁) = smoothMatrixCoeff ρ v φ g := by
  have h₁ : ρ u₁ v = v := hv ⟨u₁, hu₁⟩
  have h₂ : ρ.smoothDual u₂⁻¹ φ = φ := hφ ⟨u₂⁻¹, U₂.inv_mem hu₂⟩
  calc
    smoothMatrixCoeff ρ v φ (u₂ * g * u₁)
        = (φ : Module.Dual k V) (ρ u₂ (ρ g (ρ u₁ v))) := by
          simp only [smoothMatrixCoeff_apply, map_mul, mul_apply_eq_comp]
    _ = (ρ.smoothDual u₂⁻¹ φ : Module.Dual k V) (ρ g v) := by
          rw [h₁, smoothDual_apply_apply, inv_inv]
    _ = smoothMatrixCoeff ρ v φ g := by rw [h₂, smoothMatrixCoeff_apply]

end MatrixCoeffBiInvariance

section RightRegularFun

/-- The right-translation `k`-linear representation of a monoid `G` on the function module
`G → k`, sending `x : G` and `f : G → k` to `g ↦ f (g * x)`. -/
@[expose] def rightRegularFun (k G : Type*) [Semiring k] [Monoid G] :
    Representation k G (G → k) where
  toFun x := LinearMap.funLeft k k (· * x)
  map_one' := by
    ext f g
    simp only [LinearMap.funLeft_apply, mul_one, one_apply_eq_self]
  map_mul' x y := by
    ext f g
    simp only [LinearMap.funLeft_apply, mul_assoc, mul_apply_eq_comp]

/-- Explicit unfolding of `Representation.rightRegularFun` at `x : G`. -/
theorem rightRegularFun_def (k G : Type*) [Semiring k] [Monoid G] (x : G) :
    rightRegularFun k G x = LinearMap.funLeft k k (· * x) :=
  rfl

/-- Pointwise evaluation of `rightRegularFun k G x f` at `g : G`. -/
@[simp, grind =]
theorem rightRegularFun_apply (k G : Type*) [Semiring k] [Monoid G] (x : G) (f : G → k) (g : G) :
    rightRegularFun k G x f g = f (g * x) :=
  rfl

end RightRegularFun

section RightRegularIntertwining

variable {k G V : Type*} [CommSemiring k] [Group G] [TopologicalSpace G]
  [AddCommMonoid V] [Module k V]

/-- The `G`-equivariant `k`-linear map `V → (G → k)` into the right-translation representation
`rightRegularFun k G` determined by a smooth linear functional `φ : ρ.dual.smoothSubmodule`,
sending `v` to `smoothMatrixCoeff ρ v φ`. -/
@[expose] def smoothMatrixCoeffIntertwiningMap (ρ : Representation k G V)
    (φ : ρ.dual.smoothSubmodule) :
    IntertwiningMap ρ (rightRegularFun k G) where
  toLinearMap := (smoothMatrixCoeffBilin ρ).flip φ
  isIntertwining' x := by
    ext v g
    exact smoothMatrixCoeff_ρ_left ρ x v φ g

/-- Explicit unfolding of the underlying linear map of
`Representation.smoothMatrixCoeffIntertwiningMap`. -/
theorem smoothMatrixCoeffIntertwiningMap_def (ρ : Representation k G V)
    (φ : ρ.dual.smoothSubmodule) :
    (smoothMatrixCoeffIntertwiningMap ρ φ).toLinearMap = (smoothMatrixCoeffBilin ρ).flip φ :=
  rfl

/-- Evaluation of `smoothMatrixCoeffIntertwiningMap ρ φ` at `v : V`. -/
@[simp, grind =]
theorem smoothMatrixCoeffIntertwiningMap_apply (ρ : Representation k G V)
    (φ : ρ.dual.smoothSubmodule) (v : V) :
    smoothMatrixCoeffIntertwiningMap ρ φ v = smoothMatrixCoeff ρ v φ :=
  rfl

end RightRegularIntertwining

section IrreducibleMatrixCoeff

variable {k G V : Type*} [Field k] [Group G] [TopologicalSpace G]
  [AddCommGroup V] [Module k V]

/-- Over a field `k`, for any irreducible representation `ρ` of a topological group `G` and any
nonzero smooth functional `φ ≠ 0`, the `G`-equivariant matrix-coefficient map
`smoothMatrixCoeffIntertwiningMap ρ φ : V → (G → k)` is injective. -/
theorem IsIrreducible.injective_smoothMatrixCoeff_of_ne_zero {ρ : Representation k G V}
    [ρ.IsIrreducible] {φ : ρ.dual.smoothSubmodule} (hφ : φ ≠ 0) :
    Function.Injective (smoothMatrixCoeffIntertwiningMap ρ φ) := by
  refine (IsIrreducible.injective_or_eq_zero (smoothMatrixCoeffIntertwiningMap ρ φ)).resolve_right
    fun h0 ↦ hφ ?_
  apply Subtype.ext
  ext v
  have hv := congrFun (congrArg (fun T : IntertwiningMap ρ (rightRegularFun k G) ↦ T v) h0) 1
  simpa only [smoothMatrixCoeffIntertwiningMap_apply, smoothMatrixCoeff_one,
    IntertwiningMap.coe_zero, Pi.zero_apply, ZeroMemClass.coe_zero, LinearMap.zero_apply] using hv

/-- On a locally compact nonarchimedean group over a field of characteristic zero, every smooth
irreducible representation `ρ` admits a nonzero smooth linear functional `φ` whose
matrix-coefficient intertwining map `smoothMatrixCoeffIntertwiningMap ρ φ : V → (G → k)` is
injective. -/
theorem IsIrreducible.exists_injective_smoothMatrixCoeff [CharZero k] [NonarchimedeanGroup G]
    [LocallyCompactSpace G] {ρ : Representation k G V} (hρ : ρ.IsSmooth) [ρ.IsIrreducible] :
    ∃ φ : ρ.dual.smoothSubmodule, φ ≠ 0 ∧
      Function.Injective (smoothMatrixCoeffIntertwiningMap ρ φ) := by
  have : Nontrivial ρ.asModule :=
    IsSimpleModule.nontrivial (MonoidAlgebra k G) ρ.asModule
  have : Nontrivial V := ρ.asModuleEquiv.symm.toEquiv.nontrivial
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : V)
  obtain ⟨φ, hφv₀⟩ := hρ.exists_smoothDual_apply_ne_zero hv₀
  have hφne : φ ≠ 0 := fun h0 ↦
    hφv₀ (by rw [h0, ZeroMemClass.coe_zero, LinearMap.zero_apply])
  exact ⟨φ, hφne, IsIrreducible.injective_smoothMatrixCoeff_of_ne_zero hφne⟩

end IrreducibleMatrixCoeff

/-! ### Domain-authentic non-vacuity witnesses -/

section NonVacuityWitnesses

/-- Sign character on the compact nonarchimedean Cantor group `ℕ → Multiplicative (ZMod 2)`
recording the parity of coordinate `0`. -/
private def cantorSignChar : (ℕ → Multiplicative (ZMod 2)) →* ℚˣ where
  toFun g := if g 0 = 1 then 1 else -1
  map_one' := rfl
  map_mul' g₁ g₂ := by
    change (if g₁ 0 * g₂ 0 = 1 then (1 : ℚˣ) else -1) =
      (if g₁ 0 = 1 then 1 else -1) * (if g₂ 0 = 1 then 1 else -1)
    have hcases : ∀ x : Multiplicative (ZMod 2), x = 1 ∨ x = Multiplicative.ofAdd 1 := by decide
    have h10 : Multiplicative.ofAdd (1 : ZMod 2) ≠ 1 := by decide
    have hmul : Multiplicative.ofAdd (1 : ZMod 2) * Multiplicative.ofAdd (1 : ZMod 2) = 1 := by
      decide
    rcases hcases (g₁ 0) with h₁ | h₁ <;> rcases hcases (g₂ 0) with h₂ | h₂
    · simp only [h₁, h₂, mul_one, ↓reduceIte]
    · simp only [h₁, h₂, one_mul, ↓reduceIte, h10]
    · simp only [h₁, h₂, mul_one, ↓reduceIte, h10]
    · simp only [h₁, h₂, hmul, h10, ↓reduceIte]
      ext
      norm_num

/-- Non-trivial smooth irreducible `ℚ`-representation of the compact nonarchimedean Cantor group
`ℕ → Multiplicative (ZMod 2)` acting on `ℚ` via `cantorSignChar`. -/
private def cantorSignRep : Representation ℚ (ℕ → Multiplicative (ZMod 2)) ℚ where
  toFun g := (cantorSignChar g : ℚ) • LinearMap.id
  map_one' := by
    simp only [map_one, Units.val_one, one_smul]
    rfl
  map_mul' g₁ g₂ := by
    ext
    simp only [map_mul, Units.val_mul, LinearMap.smul_apply, LinearMap.id_apply, mul_apply_eq_comp,
      smul_eq_mul, mul_assoc]

/-- Domain-authentic `[Nontrivial]` witness on the compact nonarchimedean Cantor group
`ℕ → Multiplicative (ZMod 2)`: there exists a non-trivial admissible irreducible representation
over `ℚ` whose smooth contragredient is irreducible and which embeds equivariantly and injectively
into locally constant functions on `G` via non-constant smooth matrix coefficients. -/
theorem exists_nontrivial_injective_smoothMatrixCoeff_cantor :
    ∃ (G : Type) (_ : Group G) (_ : TopologicalSpace G) (_ : NonarchimedeanGroup G)
      (_ : CompactSpace G) (V : Type) (_ : AddCommGroup V) (_ : Module ℚ V) (_ : Nontrivial V)
      (ρ : Representation ℚ G V) (φ : ρ.dual.smoothSubmodule) (v : V),
      ρ.IsAdmissible ∧ v ≠ 0 ∧ ¬ ρ.IsTrivial ∧ ρ.IsIrreducible ∧
      IsIrreducible (V := ρ.dual.smoothSubmodule) ρ.smoothDual ∧
      Function.Injective (smoothMatrixCoeffIntertwiningMap ρ φ) ∧
      IsLocallyConstant (smoothMatrixCoeff ρ v φ) := by
  have hsm : cantorSignRep.IsSmooth := isSmooth_iff.mpr fun v ↦ by
    refine ⟨OpenSubgroup.comap (Pi.evalMonoidHom (fun _ : ℕ ↦ Multiplicative (ZMod 2)) 0)
      (continuous_apply 0) ⟨⊥, isOpen_discrete _⟩, fun g hg ↦ ?_⟩
    have hg0 : g 0 = 1 := Subgroup.mem_bot.mp hg
    change (((if g 0 = 1 then (1 : ℚˣ) else -1) : ℚˣ) : ℚ) • v = v
    simp only [hg0, ↓reduceIte, Units.val_one, one_smul]
  have hadm : cantorSignRep.IsAdmissible := isAdmissible_of_finite hsm
  have hirr : cantorSignRep.IsIrreducible := by
    refine ⟨fun σ ↦ (eq_bot_or_eq_top σ.toSubmodule).imp (fun hσ ↦ ?_) fun hσ ↦ ?_⟩
    · exact Subrepresentation.toSubmodule_injective
        (hσ.trans Subrepresentation.toSubmodule_bot.symm)
    · exact Subrepresentation.toSubmodule_injective
        (hσ.trans Subrepresentation.toSubmodule_top.symm)
  let _ : cantorSignRep.IsIrreducible := hirr
  let _ : NonarchimedeanGroup (Multiplicative (ZMod 2)) :=
    { is_nonarchimedean := fun _ hU ↦ ⟨⟨⊥, isOpen_discrete _⟩,
        fun g hg ↦ Subgroup.mem_bot.mp hg ▸ mem_of_mem_nhds hU⟩ }
  obtain ⟨φ, _, hφinj⟩ := IsIrreducible.exists_injective_smoothMatrixCoeff hsm
  have hntriv : ¬ cantorSignRep.IsTrivial := by
    intro htriv
    let g : ℕ → Multiplicative (ZMod 2) := fun _ ↦ Multiplicative.ofAdd (1 : ZMod 2)
    have hact := cantorSignRep.isTrivial_apply g (1 : ℚ)
    have hg0 : g 0 ≠ 1 := by decide
    change (((if g 0 = 1 then (1 : ℚˣ) else -1) : ℚˣ) : ℚ) • (1 : ℚ) = 1 at hact
    simp only [hg0, ↓reduceIte, Units.val_neg, Units.val_one, smul_eq_mul, mul_one] at hact
    norm_num at hact
  exact ⟨ℕ → Multiplicative (ZMod 2), inferInstance, inferInstance, inferInstance,
    inferInstance, ℚ, inferInstance, inferInstance, inferInstance, cantorSignRep, φ, 1, hadm,
    one_ne_zero, hntriv, hirr, hadm.isIrreducible_smoothDual_iff.mpr hirr,
    hφinj, hsm.isLocallyConstant_smoothMatrixCoeff (1 : ℚ) φ⟩

/-- Domain-authentic `[Nontrivial]` witness separating universal injectivity of `smoothEval` from
admissibility: on discrete `Multiplicative ℤ`, the trivial `ℚ`-representation on `ℕ →₀ ℚ`
has injective but non-surjective bidual evaluation `smoothEval`. -/
theorem exists_nontrivial_not_surjective_smoothEval :
    ∃ (V : Type) (_ : AddCommGroup V) (_ : Module ℚ V) (_ : Nontrivial V)
      (ρ : Representation ℚ (Multiplicative ℤ) V) (hρ : ρ.IsSmooth),
      Function.Injective (ρ.smoothEval hρ) ∧ ¬ Function.Surjective (ρ.smoothEval hρ) := by
  let _ : NonarchimedeanGroup (Multiplicative ℤ) :=
    { is_nonarchimedean := fun _ hU ↦ ⟨⟨⊥, isOpen_discrete _⟩,
        fun g hg ↦ by
          have hg1 : g = 1 := Subgroup.mem_bot.mp hg
          rw [hg1]
          exact mem_of_mem_nhds hU⟩ }
  obtain ⟨hsm, hnadm⟩ := not_isAdmissible_int_finsupp
  exact ⟨ℕ →₀ ℚ, inferInstance, inferInstance, inferInstance,
    trivial ℚ (Multiplicative ℤ) (ℕ →₀ ℚ), hsm, hsm.injective_smoothEval,
    fun hsurj ↦ hnadm ((isAdmissible_iff_surjective_smoothEval hsm).mpr hsurj)⟩

end NonVacuityWitnesses

end Representation
