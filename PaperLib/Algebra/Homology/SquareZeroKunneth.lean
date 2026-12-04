module

public import Mathlib.Algebra.Colimit.Module
public import Mathlib.Data.ZMod.Defs
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import TauCeti.Algebra.Homology.SquareZero

import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Mathlib.LinearAlgebra.Projection
import Mathlib.LinearAlgebra.TensorProduct.Quotient
import Mathlib.SetTheory.Cardinal.Arithmetic

/-!
# Block-Triangular Collapses, Quotient Acyclicity, `ZMod 2` Künneth, and Colimits

Structural homology isomorphisms extending `TauCeti.Algebra.Homology.SquareZero` on
`LinearMap.homology`: block-triangular collapses and mapping-cone splittings on `M₀ × M₁`,
invariant-subcomplex collapse for acyclic quotients, the algebraic `ZMod 2` Künneth isomorphism,
directed colimit commutation with homology, unconditional division-ring doubling cancellation, and
concrete `[Nontrivial]` witnesses over `ZMod 2`.

## Main declarations

- `LinearMap.blockTriangularDiff`, `LinearMap.blockTriangularDiff_comp_self_iff`,
  `LinearMap.acyclic_of_contractingHomotopy`, `LinearMap.subsingleton_homology_iff_ker_le_range`,
  `LinearMap.blockTriangularDiffHomologyEquivLeft`, `LinearMap.mappingConeZeroHomologyEquiv`,
  `LinearMap.subsingleton_homology_mappingCone_of_equiv`.
- `LinearMap.subDiff`, `LinearMap.quotDiff`, `LinearMap.homologyEquivOfAcyclicQuotient`.
- `LinearMap.leibnizTensorDiff`, `LinearMap.homologyKunnethEquiv`.
- `LinearMap.directLimitDiff`, `LinearMap.instDirectedSystemHomology`,
  `LinearMap.directLimitHomologyEquiv`.
- `Module.nonempty_linearEquiv_of_prod_self_equiv`, `Module.finrank_eq_of_prod_self_equiv`.
- `LinearMap.blockTriangularDiff_zmodTwo_witness`,
  `LinearMap.blockTriangularDiff_nonacyclic_sharpness_witness`,
  `LinearMap.homologyKunnethEquiv_zmodTwo_witness`.
-/

public section

open scoped TensorProduct

namespace LinearMap

/-! ### Block-triangular square-zero endomorphisms and mapping cones -/

section BlockTriangularSemiring

variable {S M₀ M₁ : Type*} [Semiring S]
  [AddCommMonoid M₀] [Module S M₀] [AddCommMonoid M₁] [Module S M₁]
  (d₀₀ : M₀ →ₗ[S] M₀) (d₁₀ : M₁ →ₗ[S] M₀) (d₁₁ : M₁ →ₗ[S] M₁)

/-- The upper block-triangular endomorphism `(x, y) ↦ (d₀₀ x + d₁₀ y, d₁₁ y)` on `M₀ × M₁`. -/
def blockTriangularDiff : (M₀ × M₁) →ₗ[S] (M₀ × M₁) :=
  (d₀₀.coprod d₁₀).prod (d₁₁ ∘ₗ snd S M₀ M₁)

theorem blockTriangularDiff_def :
    blockTriangularDiff d₀₀ d₁₀ d₁₁ = (d₀₀.coprod d₁₀).prod (d₁₁ ∘ₗ snd S M₀ M₁) := by rfl

@[simp, grind =]
theorem blockTriangularDiff_apply (x : M₀ × M₁) :
    blockTriangularDiff d₀₀ d₁₀ d₁₁ x = (d₀₀ x.1 + d₁₀ x.2, d₁₁ x.2) := by rfl

/-- The left inclusion `inl S M₀ M₁` intertwines `d₀₀` with `blockTriangularDiff d₀₀ d₁₀ d₁₁`. -/
theorem inl_comp_eq_blockTriangularDiff_comp_inl :
    inl S M₀ M₁ ∘ₗ d₀₀ = blockTriangularDiff d₀₀ d₁₀ d₁₁ ∘ₗ inl S M₀ M₁ := by ext x <;> simp

/-- The second projection `snd S M₀ M₁` intertwines `blockTriangularDiff d₀₀ d₁₀ d₁₁` with
`d₁₁`. -/
theorem snd_comp_blockTriangularDiff :
    snd S M₀ M₁ ∘ₗ blockTriangularDiff d₀₀ d₁₀ d₁₁ = d₁₁ ∘ₗ snd S M₀ M₁ := by ext x <;> simp

/-- A block-triangular endomorphism on `M₀ × M₁` squares to zero iff both diagonal blocks square
to zero and `d₀₀ ∘ₗ d₁₀ + d₁₀ ∘ₗ d₁₁ = 0`. -/
theorem blockTriangularDiff_comp_self_iff :
    blockTriangularDiff d₀₀ d₁₀ d₁₁ ∘ₗ blockTriangularDiff d₀₀ d₁₀ d₁₁ = 0 ↔
      d₀₀ ∘ₗ d₀₀ = 0 ∧ d₁₁ ∘ₗ d₁₁ = 0 ∧ d₀₀ ∘ₗ d₁₀ + d₁₀ ∘ₗ d₁₁ = 0 := by
  constructor
  · intro h
    refine ⟨LinearMap.ext fun x ↦ ?_, LinearMap.ext fun y ↦ ?_, LinearMap.ext fun y ↦ ?_⟩
    · simpa using congrArg Prod.fst (LinearMap.congr_fun h (x, 0))
    · simpa using congrArg Prod.snd (LinearMap.congr_fun h (0, y))
    · simpa using congrArg Prod.fst (LinearMap.congr_fun h (0, y))
  · rintro ⟨h₀₀, h₁₁, h₁₀⟩
    refine LinearMap.ext fun ⟨x, y⟩ ↦ Prod.ext ?_ ?_
    · have hx : d₀₀ (d₀₀ x) = 0 := LinearMap.congr_fun h₀₀ x
      have hy : d₀₀ (d₁₀ y) + d₁₀ (d₁₁ y) = 0 := by simpa using LinearMap.congr_fun h₁₀ y
      simp [map_add, hx, hy]
    · simpa using LinearMap.congr_fun h₁₁ y

end BlockTriangularSemiring

/-- An endomorphism admitting a contracting homotopy `d ∘ₗ K + K ∘ₗ d = id` satisfies
`ker d ≤ range d`. -/
theorem acyclic_of_contractingHomotopy {S M : Type*} [Semiring S] [AddCommMonoid M] [Module S M]
    {d K : M →ₗ[S] M} (hK : d ∘ₗ K + K ∘ₗ d = LinearMap.id) : ker d ≤ range d :=
  fun x hx ↦ ⟨K x, by simpa [mem_ker.mp hx] using LinearMap.congr_fun hK x⟩

section AcyclicHomology

variable {S M : Type*} [Ring S] [AddCommGroup M] [Module S M]

/-- The homology of a square-zero endomorphism `d` is subsingleton iff `ker d ≤ range d`. -/
theorem subsingleton_homology_iff_ker_le_range {d : M →ₗ[S] M} (hd : d ∘ₗ d = 0) :
    Subsingleton (d.homology hd) ↔ ker d ≤ range d := by
  refine ⟨fun _ x hx ↦ (d.homologyπ_eq_zero_iff hd ⟨x, hx⟩).mp (Subsingleton.elim _ _),
    fun h ↦ ⟨fun a b ↦ ?_⟩⟩
  obtain ⟨x, rfl⟩ := d.homologyπ_surjective hd a; obtain ⟨y, rfl⟩ := d.homologyπ_surjective hd b
  rw [homologyπ_apply, homologyπ_apply, Submodule.Quotient.eq]; exact h (x - y).2

/-- If `ker d ≤ range d` for a square-zero endomorphism `d`, then `d.homology hd` is subsingleton.
-/
theorem subsingleton_homology_of_ker_le_range {d : M →ₗ[S] M} (hd : d ∘ₗ d = 0)
    (h : ker d ≤ range d) : Subsingleton (d.homology hd) :=
  (subsingleton_homology_iff_ker_le_range hd).mpr h

/-- A square-zero endomorphism admitting a contracting homotopy `d ∘ₗ K + K ∘ₗ d = id` has
subsingleton homology. -/
theorem subsingleton_homology_of_contractingHomotopy {d K : M →ₗ[S] M} (hd : d ∘ₗ d = 0)
    (hK : d ∘ₗ K + K ∘ₗ d = LinearMap.id) : Subsingleton (d.homology hd) :=
  subsingleton_homology_of_ker_le_range hd (acyclic_of_contractingHomotopy hK)

/-- Negating a square-zero endomorphism preserves its homology canonically. -/
noncomputable def negHomologyEquiv (d : M →ₗ[S] M) (hd : d ∘ₗ d = 0) :
    (-d).homology (by rw [neg_comp, comp_neg, neg_neg, hd]) ≃ₗ[S] d.homology hd :=
  Submodule.Quotient.equiv (-d).boundariesInKer d.boundariesInKer
    (LinearEquiv.ofEq (ker (-d)) (ker d) (by ext x; simp)) <| by
    ext ⟨x, hx⟩
    simp only [Submodule.mem_map, mem_boundariesInKer, mem_range]
    refine ⟨fun ⟨⟨y, _⟩, ⟨w, hw⟩, hxy⟩ ↦ ⟨-w, ?_⟩,
      fun ⟨w, hw⟩ ↦ ⟨⟨x, by simpa using hx⟩, ⟨-w, by simp [hw]⟩, Subtype.ext rfl⟩⟩
    rw [map_neg, ← LinearMap.neg_apply, hw]; exact congrArg Subtype.val hxy

@[simp, grind =]
theorem negHomologyEquiv_mk (d : M →ₗ[S] M) (hd : d ∘ₗ d = 0) (z : ker (-d)) :
    negHomologyEquiv d hd (Submodule.Quotient.mk z) =
      Submodule.Quotient.mk ⟨z.1, by simpa using z.2⟩ := by rfl

@[simp, grind =]
theorem negHomologyEquiv_symm_mk (d : M →ₗ[S] M) (hd : d ∘ₗ d = 0) (z : ker d) :
    (negHomologyEquiv d hd).symm (Submodule.Quotient.mk z) =
      Submodule.Quotient.mk ⟨z.1, by simp⟩ := by
  apply (negHomologyEquiv d hd).injective; simp

end AcyclicHomology

section BlockTriangularCollapse

variable {S M₀ M₁ : Type*} [Ring S]
  [AddCommGroup M₀] [Module S M₀] [AddCommGroup M₁] [Module S M₁]
  (d₀₀ : M₀ →ₗ[S] M₀) (d₁₀ : M₁ →ₗ[S] M₀) (d₁₁ : M₁ →ₗ[S] M₁)
  (hd : blockTriangularDiff d₀₀ d₁₀ d₁₁ ∘ₗ blockTriangularDiff d₀₀ d₁₀ d₁₁ = 0)
  (hacyc : ker d₁₁ ≤ range d₁₁)

/-- If a square-zero block-triangular endomorphism `blockTriangularDiff d₀₀ d₁₀ d₁₁` has acyclic
right diagonal block `ker d₁₁ ≤ range d₁₁`, then `inl S M₀ M₁` induces an `S`-linear isomorphism
`d₀₀.homology _ ≃ₗ[S] (blockTriangularDiff d₀₀ d₁₀ d₁₁).homology hd`. -/
noncomputable def blockTriangularDiffHomologyEquivLeft :
    d₀₀.homology ((blockTriangularDiff_comp_self_iff d₀₀ d₁₀ d₁₁).mp hd).1 ≃ₗ[S]
      (blockTriangularDiff d₀₀ d₁₀ d₁₁).homology hd := by
  have hcomp := (blockTriangularDiff_comp_self_iff d₀₀ d₁₀ d₁₁).mp hd
  have hanti : ∀ c : M₁, d₀₀ (d₁₀ c) + d₁₀ (d₁₁ c) = 0 := fun c ↦ by
    simpa using LinearMap.congr_fun hcomp.2.2 c
  refine LinearEquiv.ofBijective
    (homologyMap (inl S M₀ M₁) hcomp.1 hd (inl_comp_eq_blockTriangularDiff_comp_inl d₀₀ d₁₀ d₁₁))
    ⟨?_, ?_⟩
  · rw [homologyMap_injective_iff]
    rintro m _ ⟨⟨a, b⟩, hab⟩
    have h1 : d₀₀ a + d₁₀ b = m := congrArg Prod.fst hab
    have h2 : d₁₁ b = 0 := congrArg Prod.snd hab
    obtain ⟨c, hc⟩ := hacyc (mem_ker.mpr h2)
    have hneg : d₁₀ b = -d₀₀ (d₁₀ c) := by rw [← hc]; exact eq_neg_of_add_eq_zero_right (hanti c)
    exact ⟨a - d₁₀ c, by rw [map_sub, ← h1, hneg, sub_eq_add_neg]⟩
  · rw [homologyMap_surjective_iff]
    rintro ⟨x, y⟩ hxy
    have h1 : d₀₀ x + d₁₀ y = 0 := congrArg Prod.fst (mem_ker.mp hxy)
    have h2 : d₁₁ y = 0 := congrArg Prod.snd (mem_ker.mp hxy)
    obtain ⟨c, hc⟩ := hacyc (mem_ker.mpr h2)
    refine ⟨x - d₁₀ c, ?_, (0, c), Prod.ext (by simp) (by simp [hc])⟩
    rw [mem_ker, map_sub, sub_eq_add_neg, (eq_neg_of_add_eq_zero_right (hanti c)).symm, hc, h1]

@[simp, grind =]
theorem blockTriangularDiffHomologyEquivLeft_toLinearMap :
    (blockTriangularDiffHomologyEquivLeft d₀₀ d₁₀ d₁₁ hd hacyc).toLinearMap =
      homologyMap (inl S M₀ M₁) ((blockTriangularDiff_comp_self_iff d₀₀ d₁₀ d₁₁).mp hd).1 hd
        (inl_comp_eq_blockTriangularDiff_comp_inl d₀₀ d₁₀ d₁₁) := by rfl

@[simp, grind =]
theorem blockTriangularDiffHomologyEquivLeft_mk (z : ker d₀₀) :
    blockTriangularDiffHomologyEquivLeft d₀₀ d₁₀ d₁₁ hd hacyc (Submodule.Quotient.mk z) =
      Submodule.Quotient.mk ⟨(z.1, 0), map_mem_ker_of_comp_eq (inl S M₀ M₁)
        (inl_comp_eq_blockTriangularDiff_comp_inl d₀₀ d₁₀ d₁₁) z.2⟩ := by
  rw [← LinearEquiv.coe_toLinearMap, blockTriangularDiffHomologyEquivLeft_toLinearMap,
    homologyMap_mk]; rfl

theorem blockTriangularDiffHomologyEquivLeft_homologyπ (z : ker d₀₀) :
    blockTriangularDiffHomologyEquivLeft d₀₀ d₁₀ d₁₁ hd hacyc
        (d₀₀.homologyπ ((blockTriangularDiff_comp_self_iff d₀₀ d₁₀ d₁₁).mp hd).1 z) =
      (blockTriangularDiff d₀₀ d₁₀ d₁₁).homologyπ hd ⟨(z.1, 0), map_mem_ker_of_comp_eq
        (inl S M₀ M₁) (inl_comp_eq_blockTriangularDiff_comp_inl d₀₀ d₁₀ d₁₁) z.2⟩ := by
  simp only [homologyπ_apply, blockTriangularDiffHomologyEquivLeft_mk]

end BlockTriangularCollapse

section MappingConeRing

variable {S M N : Type*} [Ring S] [AddCommGroup M] [Module S M] [AddCommGroup N] [Module S N]

section ZeroCone

variable (d : M →ₗ[S] M) (e : N →ₗ[S] N) (hd : d ∘ₗ d = 0) (he : e ∘ₗ e = 0)

/-- An element `(x₁, x₂)` lies in the kernel of `mappingCone d e 0` iff `x₁ ∈ ker d` and
`x₂ ∈ ker e`. -/
theorem mem_ker_mappingCone_zero_iff (x : M × N) :
    x ∈ ker (mappingCone d e (0 : M →ₗ[S] N)) ↔ x.1 ∈ ker d ∧ x.2 ∈ ker e := by
  simp [mem_ker, Prod.mk_eq_zero]

/-- The homology of the mapping cone of `0 : M →ₗ[S] N` splits canonically as
`d.homology hd × e.homology he`. -/
noncomputable def mappingConeZeroHomologyEquiv :
    (mappingCone d e (0 : M →ₗ[S] N)).homology (mappingCone_comp_self 0 hd he (by simp)) ≃ₗ[S]
      d.homology hd × e.homology he := by
  have hmc : mappingCone d e (0 : M →ₗ[S] N) = (-d).prodMap e := by ext x <;> simp
  have hnd : (-d) ∘ₗ (-d) = 0 := by rw [neg_comp, comp_neg, neg_neg, hd]
  have hprod : ((-d).prodMap e) ∘ₗ ((-d).prodMap e) = 0 := by
    rw [prodMap_comp, hnd, he]; ext <;> simp
  exact (LinearEquiv.homologyEquiv (LinearEquiv.refl S (M × N))
      (mappingCone_comp_self 0 hd he (by simp)) hprod
      (by rw [LinearEquiv.refl_toLinearMap, id_comp, comp_id, hmc])).trans <|
    ((-d).homologyProdEquiv e hnd he).trans
      ((negHomologyEquiv d hd).prodCongr (LinearEquiv.refl S (e.homology he)))

@[simp, grind =]
theorem mappingConeZeroHomologyEquiv_mk (z : ker (mappingCone d e (0 : M →ₗ[S] N))) :
    mappingConeZeroHomologyEquiv d e hd he (Submodule.Quotient.mk z) =
      (Submodule.Quotient.mk ⟨z.1.1, ((mem_ker_mappingCone_zero_iff d e z.1).mp z.2).1⟩,
        Submodule.Quotient.mk ⟨z.1.2, ((mem_ker_mappingCone_zero_iff d e z.1).mp z.2).2⟩) := by
  dsimp only [mappingConeZeroHomologyEquiv, LinearEquiv.trans_apply]
  rw [LinearEquiv.homologyEquiv_mk, homologyProdEquiv_mk, LinearEquiv.prodCongr_apply]; rfl

@[simp, grind =]
theorem mappingConeZeroHomologyEquiv_symm_mk (x : ker d) (y : ker e) :
    (mappingConeZeroHomologyEquiv d e hd he).symm
        (Submodule.Quotient.mk x, Submodule.Quotient.mk y) =
      Submodule.Quotient.mk ⟨(x.1, y.1), by simp [mem_ker.mp x.2, mem_ker.mp y.2]⟩ := by
  apply (mappingConeZeroHomologyEquiv d e hd he).injective; simp

end ZeroCone

/-- The mapping cone of a chain map `f` has subsingleton homology iff `f` induces a bijection on
homology. -/
theorem subsingleton_homology_mappingCone_iff_bijective {d : M →ₗ[S] M} {e : N →ₗ[S] N}
    (f : M →ₗ[S] N) (hd : d ∘ₗ d = 0) (he : e ∘ₗ e = 0) (hf : f ∘ₗ d = e ∘ₗ f) :
    Subsingleton ((mappingCone d e f).homology (mappingCone_comp_self f hd he hf)) ↔
      Function.Bijective (homologyMap f hd he hf) :=
  (subsingleton_homology_iff_ker_le_range _).trans (ker_le_range_mappingCone_iff f hd he hf)

/-- The mapping cone of an intertwining linear equivalence `f : M ≃ₗ[S] N` has subsingleton
homology. -/
theorem subsingleton_homology_mappingCone_of_equiv {d : M →ₗ[S] M} {e : N →ₗ[S] N}
    (f : M ≃ₗ[S] N) (hd : d ∘ₗ d = 0) (he : e ∘ₗ e = 0)
    (hf : f.toLinearMap ∘ₗ d = e ∘ₗ f.toLinearMap) :
    Subsingleton ((mappingCone d e f.toLinearMap).homology
      (mappingCone_comp_self f.toLinearMap hd he hf)) := by
  rw [subsingleton_homology_mappingCone_iff_bijective f.toLinearMap hd he hf]
  have heq : (homologyMap f.toLinearMap hd he hf : d.homology hd → e.homology he) =
      f.homologyEquiv hd he hf := by
    funext c; obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ c
    rw [homologyMap_mk, LinearEquiv.homologyEquiv_mk]; rfl
  rw [heq]; exact (f.homologyEquiv hd he hf).bijective

end MappingConeRing

/-! ### Invariant subcomplexes and acyclic quotient collapse -/

section InvariantSubmodule

variable {S M : Type*} [Ring S] [AddCommGroup M] [Module S M]
  (d : M →ₗ[S] M) (N : Submodule S M) (hN : ∀ x ∈ N, d x ∈ N)

/-- The restriction of `d : M →ₗ[S] M` to a `d`-invariant submodule `N`. -/
def subDiff : N →ₗ[S] N := d.restrict hN

theorem subDiff_def : subDiff d N hN = d.restrict hN := by rfl

@[simp, grind =]
theorem subDiff_apply (x : N) : subDiff d N hN x = ⟨d x.1, hN x.1 x.2⟩ := by rfl

/-- The endomorphism induced by `d : M →ₗ[S] M` on `M ⧸ N` for a `d`-invariant submodule `N`. -/
def quotDiff : (M ⧸ N) →ₗ[S] (M ⧸ N) := N.mapQ N d hN

theorem quotDiff_def : quotDiff d N hN = N.mapQ N d hN := by rfl

@[simp, grind =]
theorem quotDiff_mk (x : M) :
    quotDiff d N hN (Submodule.Quotient.mk x) = Submodule.Quotient.mk (d x) := by rfl

/-- The restriction `subDiff` of a square-zero endomorphism squares to zero. -/
theorem subDiff_comp_self {d : M →ₗ[S] M} {N : Submodule S M} (hN : ∀ x ∈ N, d x ∈ N)
    (hd : d ∘ₗ d = 0) : subDiff d N hN ∘ₗ subDiff d N hN = 0 :=
  LinearMap.ext fun x ↦ Subtype.ext (by simpa using LinearMap.congr_fun hd x.1)

/-- The quotient differential `quotDiff` of a square-zero endomorphism squares to zero. -/
theorem quotDiff_comp_self {d : M →ₗ[S] M} {N : Submodule S M} (hN : ∀ x ∈ N, d x ∈ N)
    (hd : d ∘ₗ d = 0) : quotDiff d N hN ∘ₗ quotDiff d N hN = 0 :=
  Submodule.linearMap_qext N (LinearMap.ext fun x ↦ by
    simpa using congrArg Submodule.Quotient.mk (LinearMap.congr_fun hd x))

section AcyclicQuotient

variable {d} (hd : d ∘ₗ d = 0) (hacyc : ker (quotDiff d N hN) ≤ range (quotDiff d N hN))

/-- If `N ≤ M` is a `d`-invariant submodule whose quotient differential `quotDiff d N hN` is
acyclic (`ker ≤ range`), then `N.subtype` induces an `S`-linear isomorphism
`(subDiff d N hN).homology _ ≃ₗ[S] d.homology hd`. -/
noncomputable def homologyEquivOfAcyclicQuotient :
    (subDiff d N hN).homology (subDiff_comp_self hN hd) ≃ₗ[S] d.homology hd := by
  have hsub : N.subtype ∘ₗ subDiff d N hN = d ∘ₗ N.subtype := by ext x; rfl
  refine LinearEquiv.ofBijective (homologyMap N.subtype (subDiff_comp_self hN hd) hd hsub) ⟨?_, ?_⟩
  · rw [homologyMap_injective_iff]
    rintro x _ ⟨y, hy⟩
    obtain ⟨q, hq⟩ := hacyc (x := Submodule.Quotient.mk y) (by
      rw [mem_ker, quotDiff_mk, hy, Submodule.Quotient.mk_eq_zero]; exact x.2)
    obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective N q
    rw [quotDiff_mk, Submodule.Quotient.eq] at hq
    refine ⟨⟨y - d z, by simpa using N.neg_mem hq⟩, Subtype.ext ?_⟩
    simp [subDiff_apply, hy, show d (d z) = 0 from LinearMap.congr_fun hd z]
  · rw [homologyMap_surjective_iff]
    intro m hm
    obtain ⟨q, hq⟩ := hacyc (x := Submodule.Quotient.mk m) (by
      rw [mem_ker, quotDiff_mk, mem_ker.mp hm, Submodule.Quotient.mk_zero])
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective N q
    rw [quotDiff_mk, Submodule.Quotient.eq] at hq
    refine ⟨⟨m - d y, by simpa using N.neg_mem hq⟩, ?_, y, by simp⟩
    rw [mem_ker]; exact Subtype.ext (by
      simp [mem_ker.mp hm, show d (d y) = 0 from LinearMap.congr_fun hd y])

@[simp, grind =]
theorem homologyEquivOfAcyclicQuotient_toLinearMap :
    (homologyEquivOfAcyclicQuotient N hN hd hacyc).toLinearMap =
      homologyMap N.subtype (subDiff_comp_self hN hd) hd
        (show N.subtype ∘ₗ subDiff d N hN = d ∘ₗ N.subtype by ext x; rfl) := by rfl

@[simp, grind =]
theorem homologyEquivOfAcyclicQuotient_mk (z : ker (subDiff d N hN)) :
    homologyEquivOfAcyclicQuotient N hN hd hacyc (Submodule.Quotient.mk z) =
      Submodule.Quotient.mk ⟨z.1.1, map_mem_ker_of_comp_eq N.subtype
        (show N.subtype ∘ₗ subDiff d N hN = d ∘ₗ N.subtype by ext x; rfl) z.2⟩ := by
  rw [← LinearEquiv.coe_toLinearMap, homologyEquivOfAcyclicQuotient_toLinearMap, homologyMap_mk]
  rfl

theorem homologyEquivOfAcyclicQuotient_homologyπ (z : ker (subDiff d N hN)) :
    homologyEquivOfAcyclicQuotient N hN hd hacyc
        ((subDiff d N hN).homologyπ (subDiff_comp_self hN hd) z) =
      d.homologyπ hd ⟨z.1.1, map_mem_ker_of_comp_eq N.subtype
        (show N.subtype ∘ₗ subDiff d N hN = d ∘ₗ N.subtype by ext x; rfl) z.2⟩ := by
  simp only [homologyπ_apply, homologyEquivOfAcyclicQuotient_mk]

end AcyclicQuotient

end InvariantSubmodule

/-! ### Algebraic `ZMod 2` Künneth isomorphism on `LinearMap.homology` -/

section ZModTwoKunneth

private theorem zmodTwo_add_self {M : Type*} [AddCommGroup M] [Module (ZMod 2) M] (x : M) :
    x + x = 0 := by
  rw [← one_smul (ZMod 2) x, ← add_smul, (by decide : (1 : ZMod 2) + 1 = 0), zero_smul]

private theorem zmodTwo_sub_eq_add {M : Type*} [AddCommGroup M] [Module (ZMod 2) M] (x y : M) :
    x - y = x + y := by
  rw [sub_eq_add_neg, (eq_neg_of_add_eq_zero_left (zmodTwo_add_self y)).symm]

private theorem exists_sdr_zmodTwo {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    {d : V →ₗ[ZMod 2] V} (hd : d ∘ₗ d = 0) :
    ∃ (r : V →ₗ[ZMod 2] d.homology hd) (jH : d.homology hd →ₗ[ZMod 2] ker d) (s : V →ₗ[ZMod 2] V),
      (∀ z : ker d, r z.1 = Submodule.Quotient.mk z) ∧ r ∘ₗ d = 0 ∧
      (∀ q : d.homology hd, Submodule.Quotient.mk (jH q) = q) ∧
      d ∘ₗ s + s ∘ₗ d = LinearMap.id - (ker d).subtype ∘ₗ jH ∘ₗ r := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let K := ker d; let B := range d; let B' := d.boundariesInKer
  have hBK : B ≤ K := by rintro _ ⟨v, rfl⟩; exact LinearMap.congr_fun hd v
  obtain ⟨C, hKC⟩ := K.exists_isCompl; obtain ⟨Hsub, hBH⟩ := B'.exists_isCompl
  let pK := K.projectionOnto C hKC; let pC := C.projectionOnto K hKC.symm
  let r := d.homologyπ hd ∘ₗ pK
  let jH := Hsub.subtype ∘ₗ (B'.quotientEquivOfIsCompl Hsub hBH).toLinearMap
  let dC : C →ₗ[ZMod 2] B := (d ∘ₗ C.subtype).codRestrict B fun c ↦ ⟨c.1, rfl⟩
  have hdC_bij : Function.Bijective dC := by
    refine ⟨fun c₁ c₂ h ↦ ?_, fun ⟨y, v, hv⟩ ↦ ⟨pC v, Subtype.ext ?_⟩⟩
    · have h0 : (c₁ - c₂ : C).1 ∈ K ⊓ C :=
        ⟨show d (c₁.1 - c₂.1) = 0 by rw [map_sub, sub_eq_zero]; exact congrArg Subtype.val h,
          (c₁ - c₂).2⟩
      rw [hKC.inf_eq_bot, Submodule.mem_bot] at h0; exact sub_eq_zero.mp (Subtype.ext h0)
    · change d (pC v : V) = y
      rw [← K.projection_add_projection_eq_self hKC v, map_add,
        show d (K.projection C hKC v) = 0 from K.projection_apply_mem hKC v, zero_add] at hv
      exact hv
  let eC : C ≃ₗ[ZMod 2] B := LinearEquiv.ofBijective dC hdC_bij
  let pB' := B'.projectionOnto Hsub hBH
  let toB : B' →ₗ[ZMod 2] B := (K.subtype ∘ₗ B'.subtype).codRestrict B fun x ↦ x.2
  let s : V →ₗ[ZMod 2] V := C.subtype ∘ₗ eC.symm.toLinearMap ∘ₗ toB ∘ₗ pB' ∘ₗ pK
  refine ⟨r, jH, s, fun z ↦ by
      rw [← homologyπ_apply]; exact congrArg (d.homologyπ hd) (K.projectionOnto_apply_left hKC z),
    LinearMap.ext fun v ↦ ?_, fun q ↦ B'.mk_quotientEquivOfIsCompl_apply hBH q,
    LinearMap.ext fun v ↦ ?_⟩
  · change d.homologyπ hd (pK (d v)) = 0
    rw [K.projectionOnto_apply_left hKC ⟨d v, hBK ⟨v, rfl⟩⟩, d.homologyπ_eq_zero_iff hd]
    exact ⟨v, rfl⟩
  · simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.id_apply]
    have hv : (pK v : V) + (pC v : V) = v := K.projection_add_projection_eq_self hKC v
    have hd_sv : d (s v) = ((pB' (pK v) : K) : V) :=
      congrArg Subtype.val (eC.apply_symm_apply (toB (pB' (pK v))))
    have hdv_eq : d v = d (pC v : V) := by
      nth_rw 1 [← hv, map_add]; rw [show d (pK v : V) = 0 from (pK v).2, zero_add]
    have hdvK : d v ∈ K := hBK ⟨v, rfl⟩; have hdvB' : (⟨d v, hdvK⟩ : K) ∈ B' := ⟨v, rfl⟩
    have hs_dv : s (d v) = (pC v : V) := by
      dsimp only [s, LinearMap.comp_apply]
      rw [K.projectionOnto_apply_left hKC ⟨d v, hdvK⟩,
        B'.projectionOnto_apply_left hBH ⟨⟨d v, hdvK⟩, hdvB'⟩,
        show toB ⟨⟨d v, hdvK⟩, hdvB'⟩ = eC (pC v) from Subtype.ext hdv_eq,
        LinearEquiv.coe_coe, eC.symm_apply_apply]; rfl
    have hjr : (K.subtype (jH (r v)) : V) = ((Hsub.projectionOnto B' hBH.symm (pK v) : K) : V) := by
      simp only [r, jH, LinearMap.comp_apply, homologyπ_apply]; rfl
    have hk_val : ((pB' (pK v) : K) : V) +
        ((Hsub.projectionOnto B' hBH.symm (pK v) : K) : V) = (pK v : V) :=
      congrArg Subtype.val (B'.projection_add_projection_eq_self hBH (pK v))
    rw [hd_sv, hs_dv, hjr, eq_sub_iff_add_eq, add_right_comm, hk_val, hv]

variable {V₁ V₂ : Type*} [AddCommGroup V₁] [Module (ZMod 2) V₁]
  [AddCommGroup V₂] [Module (ZMod 2) V₂]

/-- The ungraded Leibniz tensor-product differential `d₁ ⊗ id + id ⊗ d₂` on `V₁ ⊗[ZMod 2] V₂`. -/
noncomputable def leibnizTensorDiff (d₁ : V₁ →ₗ[ZMod 2] V₁) (d₂ : V₂ →ₗ[ZMod 2] V₂) :
    (V₁ ⊗[ZMod 2] V₂) →ₗ[ZMod 2] (V₁ ⊗[ZMod 2] V₂) :=
  TensorProduct.map d₁ LinearMap.id + TensorProduct.map LinearMap.id d₂

theorem leibnizTensorDiff_def (d₁ : V₁ →ₗ[ZMod 2] V₁) (d₂ : V₂ →ₗ[ZMod 2] V₂) :
    leibnizTensorDiff d₁ d₂ =
      TensorProduct.map d₁ LinearMap.id + TensorProduct.map LinearMap.id d₂ := by rfl

@[simp, grind =]
theorem leibnizTensorDiff_tmul (d₁ : V₁ →ₗ[ZMod 2] V₁) (d₂ : V₂ →ₗ[ZMod 2] V₂) (v₁ : V₁)
    (v₂ : V₂) :
    leibnizTensorDiff d₁ d₂ (v₁ ⊗ₜ[ZMod 2] v₂) =
      d₁ v₁ ⊗ₜ[ZMod 2] v₂ + v₁ ⊗ₜ[ZMod 2] d₂ v₂ := by rfl

/-- The pure tensor of two cycles is a cycle of `leibnizTensorDiff`. -/
theorem leibnizTensorDiff_tmul_mem_ker {d₁ : V₁ →ₗ[ZMod 2] V₁} {d₂ : V₂ →ₗ[ZMod 2] V₂}
    {v₁ : V₁} {v₂ : V₂} (h₁ : v₁ ∈ ker d₁) (h₂ : v₂ ∈ ker d₂) :
    v₁ ⊗ₜ[ZMod 2] v₂ ∈ ker (leibnizTensorDiff d₁ d₂) := by
  rw [mem_ker, leibnizTensorDiff_tmul, mem_ker.mp h₁, mem_ker.mp h₂,
    TensorProduct.zero_tmul, TensorProduct.tmul_zero, add_zero]

/-- Over `ZMod 2`, the Leibniz tensor differential of two square-zero endomorphisms squares to zero.
-/
theorem leibnizTensorDiff_comp_self {d₁ : V₁ →ₗ[ZMod 2] V₁} {d₂ : V₂ →ₗ[ZMod 2] V₂}
    (hd₁ : d₁ ∘ₗ d₁ = 0) (hd₂ : d₂ ∘ₗ d₂ = 0) :
    leibnizTensorDiff d₁ d₂ ∘ₗ leibnizTensorDiff d₁ d₂ = 0 :=
  TensorProduct.ext' fun v₁ v₂ ↦ by
    simp only [LinearMap.comp_apply, leibnizTensorDiff_tmul, map_add, LinearMap.zero_apply]
    rw [show d₁ (d₁ v₁) = 0 from LinearMap.congr_fun hd₁ v₁,
      show d₂ (d₂ v₂) = 0 from LinearMap.congr_fun hd₂ v₂,
      TensorProduct.zero_tmul, TensorProduct.tmul_zero, zero_add, add_zero, zmodTwo_add_self]

section KunnethEquiv

variable {d₁ : V₁ →ₗ[ZMod 2] V₁} {d₂ : V₂ →ₗ[ZMod 2] V₂} (hd₁ : d₁ ∘ₗ d₁ = 0) (hd₂ : d₂ ∘ₗ d₂ = 0)

private noncomputable def homologyKunnethMap :
    d₁.homology hd₁ ⊗[ZMod 2] d₂.homology hd₂ →ₗ[ZMod 2]
      (leibnizTensorDiff d₁ d₂).homology (leibnizTensorDiff_comp_self hd₁ hd₂) :=
  let cycleCross : ker d₁ ⊗[ZMod 2] ker d₂ →ₗ[ZMod 2]
      (leibnizTensorDiff d₁ d₂).homology (leibnizTensorDiff_comp_self hd₁ hd₂) :=
    (leibnizTensorDiff d₁ d₂).homologyπ (leibnizTensorDiff_comp_self hd₁ hd₂) ∘ₗ
      (TensorProduct.map (ker d₁).subtype (ker d₂).subtype).codRestrict
        (ker (leibnizTensorDiff d₁ d₂)) fun t ↦
          t.inductionOn (fun z₁ z₂ ↦ leibnizTensorDiff_tmul_mem_ker z₁.2 z₂.2)
            (fun _ _ hx hy ↦ by rw [map_add]; exact Submodule.add_mem _ hx hy)
  (Submodule.liftQ _ cycleCross (sup_le_iff.mpr ⟨by
    rintro _ ⟨t, rfl⟩
    refine t.inductionOn (fun b₁ z₂ ↦ ?_) (fun _ _ hx hy ↦ by rw [map_add]; exact add_mem hx hy)
    obtain ⟨v₁, hv₁⟩ := b₁.2
    rw [mem_ker, LinearMap.comp_apply, homologyπ_apply, Submodule.Quotient.mk_eq_zero]
    exact ⟨v₁ ⊗ₜ[ZMod 2] z₂.1, by
      rw [leibnizTensorDiff_tmul, mem_ker.mp z₂.2, TensorProduct.tmul_zero, add_zero, hv₁]; rfl⟩,
    by
    rintro _ ⟨t, rfl⟩
    refine t.inductionOn (fun z₁ b₂ ↦ ?_) (fun _ _ hx hy ↦ by rw [map_add]; exact add_mem hx hy)
    obtain ⟨v₂, hv₂⟩ := b₂.2
    rw [mem_ker, LinearMap.comp_apply, homologyπ_apply, Submodule.Quotient.mk_eq_zero]
    exact ⟨z₁.1 ⊗ₜ[ZMod 2] v₂, by
      rw [leibnizTensorDiff_tmul, mem_ker.mp z₁.2, TensorProduct.zero_tmul, zero_add, hv₂]
      rfl⟩⟩)) ∘ₗ
    (TensorProduct.quotientTensorQuotientEquiv d₁.boundariesInKer d₂.boundariesInKer).toLinearMap

private theorem homologyKunnethMap_tmul_mk (z₁ : ker d₁) (z₂ : ker d₂) :
    homologyKunnethMap hd₁ hd₂ (Submodule.Quotient.mk z₁ ⊗ₜ[ZMod 2] Submodule.Quotient.mk z₂) =
      Submodule.Quotient.mk ⟨z₁.1 ⊗ₜ[ZMod 2] z₂.1, leibnizTensorDiff_tmul_mem_ker z₁.2 z₂.2⟩ := by
  dsimp only [homologyKunnethMap, LinearMap.comp_apply, LinearEquiv.coe_coe]
  rw [TensorProduct.quotientTensorQuotientEquiv_apply_tmul_mk_tmul_mk, Submodule.liftQ_apply,
    LinearMap.comp_apply, homologyπ_apply]; rfl

private theorem bijective_homologyKunnethMap : Function.Bijective (homologyKunnethMap hd₁ hd₂) := by
  obtain ⟨r₁, jH₁, s₁, hr₁_ker, hr₁_d, hjH₁_mk, hsdr₁⟩ := exists_sdr_zmodTwo hd₁
  obtain ⟨r₂, jH₂, s₂, hr₂_ker, hr₂_d, hjH₂_mk, hsdr₂⟩ := exists_sdr_zmodTwo hd₂
  let j₁ := (ker d₁).subtype ∘ₗ jH₁; let j₂ := (ker d₂).subtype ∘ₗ jH₂
  let D := leibnizTensorDiff d₁ d₂; let hD := leibnizTensorDiff_comp_self hd₁ hd₂
  let Rmap := TensorProduct.map r₁ r₂
  have hR_bdry : Rmap ∘ₗ D = 0 := TensorProduct.ext' fun v₁ v₂ ↦ by
    simp only [Rmap, D, leibnizTensorDiff_tmul, LinearMap.comp_apply, TensorProduct.map_tmul,
      map_add, LinearMap.zero_apply]
    rw [show r₁ (d₁ v₁) = 0 from LinearMap.congr_fun hr₁_d v₁,
      show r₂ (d₂ v₂) = 0 from LinearMap.congr_fun hr₂_d v₂,
      TensorProduct.zero_tmul, TensorProduct.tmul_zero, add_zero]
  let invMap : D.homology hD →ₗ[ZMod 2] d₁.homology hd₁ ⊗[ZMod 2] d₂.homology hd₂ :=
    Submodule.liftQ _ (Rmap ∘ₗ (ker D).subtype) fun z ⟨b, hb⟩ ↦ by
      rw [mem_ker, LinearMap.comp_apply, Submodule.coe_subtype,
        show (z : V₁ ⊗[ZMod 2] V₂) = D b from hb.symm]; exact LinearMap.congr_fun hR_bdry b
  have hleft : invMap ∘ₗ homologyKunnethMap hd₁ hd₂ = LinearMap.id :=
    TensorProduct.ext' fun q₁ q₂ ↦ by
      obtain ⟨z₁, rfl⟩ := Submodule.Quotient.mk_surjective _ q₁
      obtain ⟨z₂, rfl⟩ := Submodule.Quotient.mk_surjective _ q₂
      rw [LinearMap.comp_apply, homologyKunnethMap_tmul_mk, LinearMap.id_apply]
      exact congrArg₂ (· ⊗ₜ[ZMod 2] ·) (hr₁_ker z₁) (hr₂_ker z₂)
  have hright : homologyKunnethMap hd₁ hd₂ ∘ₗ invMap = LinearMap.id := by
    let S := TensorProduct.map s₁ LinearMap.id + TensorProduct.map (j₁ ∘ₗ r₁) s₂
    have hDS : D ∘ₗ S + S ∘ₗ D = LinearMap.id - TensorProduct.map (j₁ ∘ₗ r₁) (j₂ ∘ₗ r₂) :=
      TensorProduct.ext' fun v₁ v₂ ↦ by
        simp only [D, leibnizTensorDiff_tmul, S, LinearMap.add_apply, LinearMap.sub_apply,
          LinearMap.comp_apply, LinearMap.id_apply, TensorProduct.map_tmul, map_add]
        rw [show d₁ (j₁ (r₁ v₁)) = 0 from (jH₁ (r₁ v₁)).2,
          show r₁ (d₁ v₁) = 0 from LinearMap.congr_fun hr₁_d v₁, map_zero, TensorProduct.zero_tmul]
        have hsub₁ : d₁ (s₁ v₁) + s₁ (d₁ v₁) = v₁ + j₁ (r₁ v₁) := by
          simpa [j₁, zmodTwo_sub_eq_add] using LinearMap.congr_fun hsdr₁ v₁
        have hsub₂ : d₂ (s₂ v₂) + s₂ (d₂ v₂) = v₂ + j₂ (r₂ v₂) := by
          simpa [j₂, zmodTwo_sub_eq_add] using LinearMap.congr_fun hsdr₂ v₂
        have hlhs :
            (d₁ (s₁ v₁) ⊗ₜ[ZMod 2] v₂ + s₁ v₁ ⊗ₜ[ZMod 2] d₂ v₂ +
                (0 + j₁ (r₁ v₁) ⊗ₜ[ZMod 2] d₂ (s₂ v₂))) +
              (s₁ (d₁ v₁) ⊗ₜ[ZMod 2] v₂ + 0 +
                (s₁ v₁ ⊗ₜ[ZMod 2] d₂ v₂ + j₁ (r₁ v₁) ⊗ₜ[ZMod 2] s₂ (d₂ v₂))) =
            (d₁ (s₁ v₁) + s₁ (d₁ v₁)) ⊗ₜ[ZMod 2] v₂ +
              (s₁ v₁ ⊗ₜ[ZMod 2] d₂ v₂ + s₁ v₁ ⊗ₜ[ZMod 2] d₂ v₂) +
              j₁ (r₁ v₁) ⊗ₜ[ZMod 2] (d₂ (s₂ v₂) + s₂ (d₂ v₂)) := by
          rw [TensorProduct.add_tmul, TensorProduct.tmul_add]; abel
        rw [hlhs, zmodTwo_add_self, add_zero, hsub₁, hsub₂, TensorProduct.add_tmul,
          TensorProduct.tmul_add, zmodTwo_sub_eq_add, add_assoc, ← add_assoc (j₁ (r₁ v₁) ⊗ₜ _),
          zmodTwo_add_self, zero_add]
    let Jcycle := (TensorProduct.map (j₁ ∘ₗ r₁) (j₂ ∘ₗ r₂)).codRestrict (ker D) fun t ↦
      t.inductionOn (fun v₁ v₂ ↦ leibnizTensorDiff_tmul_mem_ker (jH₁ (r₁ v₁)).2 (jH₂ (r₂ v₂)).2)
        (fun _ _ hx hy ↦ by rw [map_add]; exact Submodule.add_mem _ hx hy)
    have hcross_R : homologyKunnethMap hd₁ hd₂ ∘ₗ Rmap = D.homologyπ hD ∘ₗ Jcycle :=
      TensorProduct.ext' fun v₁ v₂ ↦ by
        simp only [Rmap, LinearMap.comp_apply, TensorProduct.map_tmul]
        nth_rw 1 [← hjH₁_mk (r₁ v₁), ← hjH₂_mk (r₂ v₂)]
        rw [homologyKunnethMap_tmul_mk, homologyπ_apply]; rfl
    refine LinearMap.ext fun q ↦ ?_
    obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    change (homologyKunnethMap hd₁ hd₂ ∘ₗ Rmap) z.1 = Submodule.Quotient.mk z
    rw [hcross_R, LinearMap.comp_apply, homologyπ_apply, Submodule.Quotient.eq]
    have hDS_z := LinearMap.congr_fun hDS z.1
    simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.comp_apply,
      LinearMap.id_apply, show D z.1 = 0 from z.2, map_zero, add_zero] at hDS_z
    exact ⟨-S z.1, by rw [map_neg, hDS_z, neg_sub]; rfl⟩
  exact Function.bijective_iff_has_inverse.mpr
    ⟨invMap, LinearMap.congr_fun hleft, LinearMap.congr_fun hright⟩

/-- **Algebraic `ZMod 2` Künneth isomorphism** for square-zero endomorphisms: the cross-product map
induces `d₁.homology hd₁ ⊗[ZMod 2] d₂.homology hd₂ ≃ₗ[ZMod 2] (leibnizTensorDiff d₁ d₂).homology _`.
-/
noncomputable def homologyKunnethEquiv :
    d₁.homology hd₁ ⊗[ZMod 2] d₂.homology hd₂ ≃ₗ[ZMod 2]
      (leibnizTensorDiff d₁ d₂).homology (leibnizTensorDiff_comp_self hd₁ hd₂) :=
  LinearEquiv.ofBijective (homologyKunnethMap hd₁ hd₂) (bijective_homologyKunnethMap hd₁ hd₂)

@[simp, grind =]
theorem homologyKunnethEquiv_tmul_mk (z₁ : ker d₁) (z₂ : ker d₂) :
    homologyKunnethEquiv hd₁ hd₂ (Submodule.Quotient.mk z₁ ⊗ₜ[ZMod 2] Submodule.Quotient.mk z₂) =
      Submodule.Quotient.mk ⟨z₁.1 ⊗ₜ[ZMod 2] z₂.1, leibnizTensorDiff_tmul_mem_ker z₁.2 z₂.2⟩ :=
  homologyKunnethMap_tmul_mk hd₁ hd₂ z₁ z₂

theorem homologyKunnethEquiv_tmul_homologyπ (z₁ : ker d₁) (z₂ : ker d₂) :
    homologyKunnethEquiv hd₁ hd₂ (d₁.homologyπ hd₁ z₁ ⊗ₜ[ZMod 2] d₂.homologyπ hd₂ z₂) =
      (leibnizTensorDiff d₁ d₂).homologyπ (leibnizTensorDiff_comp_self hd₁ hd₂)
        ⟨z₁.1 ⊗ₜ[ZMod 2] z₂.1, leibnizTensorDiff_tmul_mem_ker z₁.2 z₂.2⟩ := by
  simp only [homologyπ_apply]; exact homologyKunnethMap_tmul_mk hd₁ hd₂ z₁ z₂

end KunnethEquiv
end ZModTwoKunneth

/-! ### Directed colimit commutation with `LinearMap.homology` -/

section DirectLimitDiff

variable {R ι : Type*} [Semiring R] [Preorder ι] [DecidableEq ι]
  {M : ι → Type*} [∀ i, AddCommMonoid (M i)] [∀ i, Module R (M i)]
  (f : ∀ i j, i ≤ j → M i →ₗ[R] M j) (d : ∀ i, M i →ₗ[R] M i)
  (hf : ∀ i j (h : i ≤ j), f i j h ∘ₗ d i = d j ∘ₗ f i j h)

/-- The differential induced on `Module.DirectLimit M f` by compatible stagewise endomorphisms. -/
noncomputable def directLimitDiff : Module.DirectLimit M f →ₗ[R] Module.DirectLimit M f :=
  Module.DirectLimit.map d fun i j h ↦ (hf i j h).symm

theorem directLimitDiff_def :
    directLimitDiff f d hf = Module.DirectLimit.map d fun i j h ↦ (hf i j h).symm := by rfl

@[simp, grind =]
theorem directLimitDiff_of (i : ι) (x : M i) :
    directLimitDiff f d hf (Module.DirectLimit.of R ι M f i x) =
      Module.DirectLimit.of R ι M f i (d i x) :=
  Module.DirectLimit.map_apply_of d (fun i j h ↦ (hf i j h).symm) x

/-- Each stage inclusion `Module.DirectLimit.of R ι M f i` intertwines `d i` with
`directLimitDiff f d hf`. -/
theorem of_comp_eq_directLimitDiff_comp_of (i : ι) :
    Module.DirectLimit.of R ι M f i ∘ₗ d i =
      directLimitDiff f d hf ∘ₗ Module.DirectLimit.of R ι M f i := by ext x; simp

/-- If every stagewise differential `d i` squares to zero, then `directLimitDiff f d hf` squares to
zero. -/
theorem directLimitDiff_comp_self (hd : ∀ i, d i ∘ₗ d i = 0) :
    directLimitDiff f d hf ∘ₗ directLimitDiff f d hf = 0 :=
  Module.DirectLimit.hom_ext fun i ↦ LinearMap.ext fun x ↦ by
    simp only [LinearMap.comp_apply, directLimitDiff_of, LinearMap.zero_apply]
    rw [show d i (d i x) = 0 from LinearMap.congr_fun (hd i) x, map_zero]

end DirectLimitDiff

section DirectLimitEquiv

variable {R ι : Type*} [Ring R] [Preorder ι]
  {M : ι → Type*} [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)]

/-- Taking `LinearMap.homology` stagewise along a directed system of square-zero differential
modules produces a directed system of `R`-modules. -/
instance instDirectedSystemHomology (f : ∀ i j, i ≤ j → M i →ₗ[R] M j) [DirectedSystem M (f · · ·)]
    (d : ∀ i, M i →ₗ[R] M i) (hd : ∀ i, d i ∘ₗ d i = 0)
    (hf : ∀ i j (h : i ≤ j), f i j h ∘ₗ d i = d j ∘ₗ f i j h) :
    DirectedSystem (fun i ↦ (d i).homology (hd i))
      (fun i j h ↦ homologyMap (f i j h) (hd i) (hd j) (hf i j h)) where
  map_self i q := by
    obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ q; rw [homologyMap_mk]
    exact congrArg Submodule.Quotient.mk (Subtype.ext (DirectedSystem.map_self' f z.1))
  map_map i j k hij hjk q := by
    obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    rw [homologyMap_mk, homologyMap_mk, homologyMap_mk]
    exact congrArg Submodule.Quotient.mk (Subtype.ext (DirectedSystem.map_map' f hij hjk z.1))

variable [IsDirectedOrder ι] [DecidableEq ι]
  (f : ∀ i j, i ≤ j → M i →ₗ[R] M j) (d : ∀ i, M i →ₗ[R] M i)
  (hd : ∀ i, d i ∘ₗ d i = 0) (hf : ∀ i j (h : i ≤ j), f i j h ∘ₗ d i = d j ∘ₗ f i j h)

private noncomputable def directLimitHomologyMap :
    Module.DirectLimit (fun i ↦ (d i).homology (hd i))
        (fun i j h ↦ homologyMap (f i j h) (hd i) (hd j) (hf i j h)) →ₗ[R]
      (directLimitDiff f d hf).homology (directLimitDiff_comp_self f d hf hd) :=
  Module.DirectLimit.lift R ι _ _
    (fun i ↦ homologyMap (Module.DirectLimit.of R ι M f i) (hd i)
      (directLimitDiff_comp_self f d hf hd) (of_comp_eq_directLimitDiff_comp_of f d hf i))
    fun i j hij q ↦ by
      obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ q; simp only [homologyMap_mk]
      exact congrArg Submodule.Quotient.mk (Subtype.ext (Module.DirectLimit.of_f (hij := hij)))

/-- **Directed colimits commute with square-zero homology**: for a directed system `(M, f)` of
square-zero differential `R`-modules over a ring `R`, the canonical map from
`Module.DirectLimit (fun i ↦ (d i).homology (hd i)) _` to `(directLimitDiff f d hf).homology _` is
an `R`-linear equivalence. -/
noncomputable def directLimitHomologyEquiv [DirectedSystem M (f · · ·)] :
    Module.DirectLimit (fun i ↦ (d i).homology (hd i))
        (fun i j h ↦ homologyMap (f i j h) (hd i) (hd j) (hf i j h)) ≃ₗ[R]
      (directLimitDiff f d hf).homology (directLimitDiff_comp_self f d hf hd) := by
  refine LinearEquiv.ofBijective (directLimitHomologyMap f d hd hf) ?_
  cases isEmpty_or_nonempty ι
  · exact ⟨Function.injective_of_subsingleton _, fun _ ↦ ⟨0, Subsingleton.elim _ _⟩⟩
  · constructor
    · rw [injective_iff_map_eq_zero]; intro c hc
      obtain ⟨i, q, rfl⟩ := Module.DirectLimit.exists_of c
      obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ q
      simp only [directLimitHomologyMap, Module.DirectLimit.lift_of, homologyMap_mk,
        Submodule.Quotient.mk_eq_zero, mem_boundariesInKer, mem_range] at hc
      obtain ⟨w, hw⟩ := hc; obtain ⟨k, y, rfl⟩ := Module.DirectLimit.exists_of w
      rw [directLimitDiff_of] at hw; obtain ⟨m, him, hkm⟩ := exists_ge_ge i k
      have hm : Module.DirectLimit.of R ι M f m (f k m hkm (d k y)) =
          Module.DirectLimit.of R ι M f m (f i m him z.1) := by
        rw [Module.DirectLimit.of_f, hw, Module.DirectLimit.of_f]
      obtain ⟨j, hmj, hj⟩ := Module.DirectLimit.exists_eq_of_of_eq hm
      rw [DirectedSystem.map_map' f hkm hmj, DirectedSystem.map_map' f him hmj] at hj
      have hzero : homologyMap (f i j (him.trans hmj)) (hd i) (hd j) (hf i j (him.trans hmj))
          (Submodule.Quotient.mk z) = 0 := by
        rw [homologyMap_mk, Submodule.Quotient.mk_eq_zero]
        exact ⟨f k j (hkm.trans hmj) y,
          (LinearMap.congr_fun (hf k j (hkm.trans hmj)) y).symm.trans hj⟩
      rw [← Module.DirectLimit.of_f (f := fun i j h ↦
        homologyMap (f i j h) (hd i) (hd j) (hf i j h)) (hij := him.trans hmj), hzero, map_zero]
    · intro q
      obtain ⟨⟨u, hu⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ q
      obtain ⟨i, x, rfl⟩ := Module.DirectLimit.exists_of u
      rw [mem_ker, directLimitDiff_of] at hu
      obtain ⟨j, hij, hj⟩ := Module.DirectLimit.of.zero_exact hu
      have hfx : f i j hij x ∈ ker (d j) := by
        rw [mem_ker]; exact (LinearMap.congr_fun (hf i j hij) x).symm.trans hj
      refine ⟨Module.DirectLimit.of R ι _ _ j (Submodule.Quotient.mk ⟨f i j hij x, hfx⟩), ?_⟩
      simp only [directLimitHomologyMap, Module.DirectLimit.lift_of, homologyMap_mk]
      exact congrArg Submodule.Quotient.mk (Subtype.ext (Module.DirectLimit.of_f (hij := hij)))

@[simp, grind =]
theorem directLimitHomologyEquiv_of [DirectedSystem M (f · · ·)] (i : ι)
    (q : (d i).homology (hd i)) :
    directLimitHomologyEquiv f d hd hf
        (Module.DirectLimit.of R ι (fun i ↦ (d i).homology (hd i))
          (fun i j h ↦ homologyMap (f i j h) (hd i) (hd j) (hf i j h)) i q) =
      homologyMap (Module.DirectLimit.of R ι M f i) (hd i)
        (directLimitDiff_comp_self f d hf hd) (of_comp_eq_directLimitDiff_comp_of f d hf i) q := by
  simp only [directLimitHomologyEquiv, LinearEquiv.ofBijective_apply, directLimitHomologyMap,
    Module.DirectLimit.lift_of]

theorem directLimitHomologyEquiv_of_mk [DirectedSystem M (f · · ·)] (i : ι) (z : ker (d i)) :
    directLimitHomologyEquiv f d hd hf
        (Module.DirectLimit.of R ι (fun i ↦ (d i).homology (hd i))
          (fun i j h ↦ homologyMap (f i j h) (hd i) (hd j) (hf i j h)) i
          (Submodule.Quotient.mk z)) =
      Submodule.Quotient.mk ⟨Module.DirectLimit.of R ι M f i z.1,
        map_mem_ker_of_comp_eq (Module.DirectLimit.of R ι M f i)
          (of_comp_eq_directLimitDiff_comp_of f d hf i) z.2⟩ := by simp

theorem directLimitHomologyEquiv_of_homologyπ [DirectedSystem M (f · · ·)] (i : ι)
    (z : ker (d i)) :
    directLimitHomologyEquiv f d hd hf
        (Module.DirectLimit.of R ι (fun i ↦ (d i).homology (hd i))
          (fun i j h ↦ homologyMap (f i j h) (hd i) (hd j) (hf i j h)) i
          ((d i).homologyπ (hd i) z)) =
      (directLimitDiff f d hf).homologyπ (directLimitDiff_comp_self f d hf hd)
        ⟨Module.DirectLimit.of R ι M f i z.1,
          map_mem_ker_of_comp_eq (Module.DirectLimit.of R ι M f i)
            (of_comp_eq_directLimitDiff_comp_of f d hf i) z.2⟩ := by simp

end DirectLimitEquiv
end LinearMap

/-! ### Unconditional vector-space doubling cancellation -/

namespace Module

universe uK u v

private theorem cardinal_eq_of_add_self_eq {a b : Cardinal.{u}} (h : a + a = b + b) : a = b := by
  have hfin : ∀ {x y : Cardinal.{u}}, x < Cardinal.aleph0 → Cardinal.aleph0 ≤ y → x + x ≠ y + y :=
    fun hx hy heq ↦ by
      obtain ⟨m, rfl⟩ := Cardinal.lt_aleph0.mp hx
      have hlt : (m : Cardinal.{u}) + (m : Cardinal.{u}) < Cardinal.aleph0 := by
        exact_mod_cast Cardinal.natCast_lt_aleph0 (n := m + m)
      rw [heq, Cardinal.add_eq_self hy] at hlt; exact not_lt_of_ge hy hlt
  rcases lt_or_ge a Cardinal.aleph0 with ha | ha <;>
    rcases lt_or_ge b Cardinal.aleph0 with hb | hb
  · obtain ⟨m, rfl⟩ := Cardinal.lt_aleph0.mp ha; obtain ⟨n, rfl⟩ := Cardinal.lt_aleph0.mp hb
    have hnat : m + m = n + n := by exact_mod_cast h
    exact congrArg Nat.cast (by omega : m = n)
  · exact (hfin ha hb h).elim
  · exact (hfin hb ha h.symm).elim
  · rwa [Cardinal.add_eq_self ha, Cardinal.add_eq_self hb] at h

/-- **Unconditional vector-space doubling cancellation**: over any division ring `K`, if
`(V × V) ≃ₗ[K] (W × W)` then `V` and `W` are `K`-linearly isomorphic (in arbitrary finite or
infinite dimension). -/
theorem nonempty_linearEquiv_of_prod_self_equiv {K : Type uK} [DivisionRing K]
    {V : Type u} {W : Type v} [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    (e : (V × V) ≃ₗ[K] (W × W)) : Nonempty (V ≃ₗ[K] W) := by
  rw [Module.nonempty_linearEquiv_iff_lift_rank_eq]
  have hrank := e.lift_rank_eq
  rw [rank_prod', rank_prod', Cardinal.lift_add, Cardinal.lift_add] at hrank
  exact cardinal_eq_of_add_self_eq hrank

/-- Over any division ring `K`, finite-dimensional spaces with `(V × V) ≃ₗ[K] (W × W)` have equal
`Module.finrank`. -/
theorem finrank_eq_of_prod_self_equiv {K : Type uK} [DivisionRing K]
    {V : Type u} {W : Type v} [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    [Module.Finite K V] [Module.Finite K W]
    (e : (V × V) ≃ₗ[K] (W × W)) : Module.finrank K V = Module.finrank K W := by
  have h := e.finrank_eq; rw [Module.finrank_prod, Module.finrank_prod] at h; omega

end Module

/-! ### Concrete `[Nontrivial]` witnesses -/

namespace LinearMap

private theorem nontrivial_homology_of_eval {S M : Type*} [Ring S] [AddCommGroup M] [Module S M]
    {d : M →ₗ[S] M} (hd : d ∘ₗ d = 0) (φ : M →ₗ[S] S) (hφd : φ ∘ₗ d = 0)
    {z : M} (hz : z ∈ ker d) (hφz : φ z ≠ 0) : Nontrivial (d.homology hd) :=
  ⟨Submodule.Quotient.mk ⟨z, hz⟩, 0, fun h ↦ by
    obtain ⟨v, hv⟩ := (Submodule.Quotient.mk_eq_zero _).mp h
    have hv' : d v = z := hv; exact hφz (by rw [← hv']; exact LinearMap.congr_fun hφd v)⟩

/-- Active `[Nontrivial]` witness for `blockTriangularDiffHomologyEquivLeft` over `ZMod 2`:
nonzero `d₁₀(a, b) = b` and acyclic `d₁₁(a, b) = (b, 0)` collapse to nontrivial `d₀₀.homology`. -/
theorem blockTriangularDiff_zmodTwo_witness :
    let d₀₀ : ZMod 2 →ₗ[ZMod 2] ZMod 2 := 0
    let d₁₀ : (ZMod 2 × ZMod 2) →ₗ[ZMod 2] ZMod 2 := snd (ZMod 2) (ZMod 2) (ZMod 2)
    let d₁₁ : (ZMod 2 × ZMod 2) →ₗ[ZMod 2] (ZMod 2 × ZMod 2) :=
      inl (ZMod 2) (ZMod 2) (ZMod 2) ∘ₗ snd (ZMod 2) (ZMod 2) (ZMod 2)
    let D := blockTriangularDiff d₀₀ d₁₀ d₁₁
    d₁₀ ≠ 0 ∧ ker d₁₁ ≤ range d₁₁ ∧ ∃ (hd : D ∘ₗ D = 0), Nontrivial (D.homology hd) ∧
      Nonempty (d₀₀.homology (zero_comp d₀₀) ≃ₗ[ZMod 2] D.homology hd) := by
  intro d₀₀ d₁₀ d₁₁ D
  have hd₁₀ : d₁₀ ≠ 0 := fun h ↦ one_ne_zero (LinearMap.congr_fun h (0, 1))
  let K : (ZMod 2 × ZMod 2) →ₗ[ZMod 2] (ZMod 2 × ZMod 2) :=
    inr (ZMod 2) (ZMod 2) (ZMod 2) ∘ₗ fst (ZMod 2) (ZMod 2) (ZMod 2)
  have hacyc : ker d₁₁ ≤ range d₁₁ :=
    acyclic_of_contractingHomotopy (K := K) (LinearMap.ext fun ⟨a, b⟩ ↦ by simp [d₁₁, K])
  have hD : D ∘ₗ D = 0 := (blockTriangularDiff_comp_self_iff d₀₀ d₁₀ d₁₁).mpr
    ⟨by simp [d₀₀], LinearMap.ext fun ⟨a, b⟩ ↦ by simp [d₁₁],
      LinearMap.ext fun ⟨a, b⟩ ↦ by simp [d₀₀, d₁₀, d₁₁]⟩
  let e := blockTriangularDiffHomologyEquivLeft d₀₀ d₁₀ d₁₁ hD hacyc
  have : Nontrivial (d₀₀.homology (zero_comp d₀₀)) :=
    nontrivial_homology_of_eval _ LinearMap.id (by simp [d₀₀]) (z := 1) (by simp [d₀₀]) one_ne_zero
  exact ⟨hd₁₀, hacyc, hD, e.symm.toEquiv.nontrivial, ⟨e⟩⟩

/-- Sharpness counterexample for `blockTriangularDiffHomologyEquivLeft` over `ZMod 2`:
non-acyclic `d₁₁ = 0` with `d₁₀ = id` gives subsingleton total homology, refuting any equiv. -/
theorem blockTriangularDiff_nonacyclic_sharpness_witness :
    let d₀₀ : ZMod 2 →ₗ[ZMod 2] ZMod 2 := 0
    let d₁₀ : ZMod 2 →ₗ[ZMod 2] ZMod 2 := LinearMap.id
    let d₁₁ : ZMod 2 →ₗ[ZMod 2] ZMod 2 := 0
    let D := blockTriangularDiff d₀₀ d₁₀ d₁₁
    ¬ (ker d₁₁ ≤ range d₁₁) ∧ ∃ (hd : D ∘ₗ D = 0), Nontrivial (d₀₀.homology (zero_comp d₀₀)) ∧
      Subsingleton (D.homology hd) ∧
      IsEmpty (d₀₀.homology (zero_comp d₀₀) ≃ₗ[ZMod 2] D.homology hd) := by
  intro d₀₀ d₁₀ d₁₁ D
  have hnot : ¬ (ker d₁₁ ≤ range d₁₁) := fun h ↦ by
    obtain ⟨x, hx⟩ := h (x := (1 : ZMod 2)) (by simp [d₁₁]); simp [d₁₁] at hx
  have hD : D ∘ₗ D = 0 := (blockTriangularDiff_comp_self_iff d₀₀ d₁₀ d₁₁).mpr
    ⟨by simp [d₀₀], by simp [d₁₁], by simp [d₀₀, d₁₁]⟩
  let K : (ZMod 2 × ZMod 2) →ₗ[ZMod 2] (ZMod 2 × ZMod 2) :=
    inr (ZMod 2) (ZMod 2) (ZMod 2) ∘ₗ fst (ZMod 2) (ZMod 2) (ZMod 2)
  have hsub : Subsingleton (D.homology hD) := subsingleton_homology_of_contractingHomotopy hD
    (K := K) (LinearMap.ext fun ⟨a, b⟩ ↦ by simp [D, d₀₀, d₁₀, d₁₁, K])
  have hnt₀ : Nontrivial (d₀₀.homology (zero_comp d₀₀)) :=
    nontrivial_homology_of_eval _ LinearMap.id (by simp [d₀₀]) (z := 1) (by simp [d₀₀]) one_ne_zero
  exact ⟨hnot, hD, hnt₀, hsub, ⟨fun e ↦ @false_of_nontrivial_of_subsingleton _
    e.symm.toEquiv.nontrivial hsub⟩⟩

/-- Active `[Nontrivial]` witness for `homologyKunnethEquiv` with nonzero differentials on both
factors: on `V = ZMod 2 × (ZMod 2 × ZMod 2)` with `d (a, (b, c)) = (0, (c, 0))`, both `d` and
`leibnizTensorDiff d d` are nonzero and have nontrivial homology. -/
theorem homologyKunnethEquiv_zmodTwo_witness :
    let V := ZMod 2 × (ZMod 2 × ZMod 2)
    let d : V →ₗ[ZMod 2] V := (0 : ZMod 2 →ₗ[ZMod 2] ZMod 2).prodMap
      (inl (ZMod 2) (ZMod 2) (ZMod 2) ∘ₗ snd (ZMod 2) (ZMod 2) (ZMod 2))
    d ≠ 0 ∧ leibnizTensorDiff d d ≠ 0 ∧ ∃ (hd : d ∘ₗ d = 0), Nontrivial (d.homology hd) ∧
      Nontrivial (d.homology hd ⊗[ZMod 2] d.homology hd) ∧
      Nontrivial ((leibnizTensorDiff d d).homology (leibnizTensorDiff_comp_self hd hd)) := by
  intro V d
  have hd : d ∘ₗ d = 0 := LinearMap.ext fun ⟨_, _, _⟩ ↦ rfl
  have hd_ne : d ≠ 0 := fun h ↦
    one_ne_zero (congrArg (fun p : V ↦ p.2.1) (LinearMap.congr_fun h (0, (0, 1))))
  let z0 : V := (1, (0, 0)); have hz0 : z0 ∈ ker d := rfl
  let π : V →ₗ[ZMod 2] ZMod 2 := fst (ZMod 2) (ZMod 2) (ZMod 2 × ZMod 2)
  have hπd : π ∘ₗ d = 0 := LinearMap.ext fun ⟨_, _, _⟩ ↦ rfl
  have hnt_d : Nontrivial (d.homology hd) := nontrivial_homology_of_eval hd π hπd hz0 one_ne_zero
  let eval : (V ⊗[ZMod 2] V) →ₗ[ZMod 2] ZMod 2 :=
    TensorProduct.lift ((LinearMap.mul (ZMod 2) (ZMod 2)).compl₁₂ π π)
  have heval_D : eval ∘ₗ leibnizTensorDiff d d = 0 := TensorProduct.ext' fun v₁ v₂ ↦ by
    simp only [LinearMap.comp_apply, leibnizTensorDiff_tmul, map_add, LinearMap.zero_apply,
      eval, TensorProduct.lift.tmul, compl₁₂_apply, mul_apply']
    rw [show π (d v₁) = 0 from LinearMap.congr_fun hπd v₁,
      show π (d v₂) = 0 from LinearMap.congr_fun hπd v₂, zero_mul, mul_zero, add_zero]
  have hnt_D :
      Nontrivial ((leibnizTensorDiff d d).homology (leibnizTensorDiff_comp_self hd hd)) :=
    nontrivial_homology_of_eval _ eval heval_D (leibnizTensorDiff_tmul_mem_ker hz0 hz0)
      (by simp only [eval, TensorProduct.lift.tmul, compl₁₂_apply, mul_apply']; exact one_ne_zero)
  have hD_ne : leibnizTensorDiff d d ≠ 0 := fun h0 ↦ by
    let p1 : V →ₗ[ZMod 2] ZMod 2 :=
      fst (ZMod 2) (ZMod 2) (ZMod 2) ∘ₗ snd (ZMod 2) (ZMod 2) (ZMod 2 × ZMod 2)
    let eval1 : (V ⊗[ZMod 2] V) →ₗ[ZMod 2] ZMod 2 :=
      TensorProduct.lift ((LinearMap.mul (ZMod 2) (ZMod 2)).compl₁₂ p1 π)
    have hval := congrArg eval1 (LinearMap.congr_fun h0 (((0, (0, 1)) : V) ⊗ₜ[ZMod 2] z0))
    simp only [leibnizTensorDiff_tmul, map_add, LinearMap.zero_apply, map_zero, eval1,
      TensorProduct.lift.tmul, compl₁₂_apply, mul_apply'] at hval
    exact one_ne_zero hval
  exact ⟨hd_ne, hD_ne, hd, hnt_d, (homologyKunnethEquiv hd hd).toEquiv.nontrivial, hnt_D⟩

end LinearMap
