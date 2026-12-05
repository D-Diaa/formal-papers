module

public import PaperLib.Geometry.Lie.SymmetricPair
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Symmetric
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.GroupTheory.Coset.Defs
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import TauCeti.Algebra.Lie.BaseChange.Hom
public import TauCeti.LinearAlgebra.Complex.Conjugation

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.GroupTheory.Coset.Basic
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.Topology.Order.Compact

/-!
# Symmetric Triads, Hermann Actions, Dihedral Projections, and Jacobi Eigenspaces

Extends `PaperLib.Geometry.Lie.SymmetricPair` with the general Lie-algebraic, group-theoretic,
analytic, and complexified theory of **symmetric triads** `(σ₁, σ₂)`:
1. Symmetric triads (`instGroup`, `commonAntiFixedSubmodule`, `triadOrder`,
   `IsMaximalAbelianIn`, `IsStronglyEquiv`, `IsMatsukiEquiv`, factorization rank invariance).
2. Hermann action isomorphism & orbit equivalence (`hermannQuotientEquiv`, `hermannSubgroupEquiv`).
3. Dihedral common-fixed (`+`) and common-anti-fixed (`-`) projections and real symmetry.
4. Real Jacobi eigenspaces, normal-circle periodicity, global `l`-periodicity of `J'' = -R(t)(J)`,
   Einstein-trace period formulas, and rank-1 `A₁`/`BC₁` coroot lattice periods.
5. Complexified root spaces and triad eigenspaces on `ℂ ⊗[ℝ] L` and root-system coincidence.
6. Concrete nontrivial witnesses on `LieAlgebra.Orthogonal.so (Fin 3) ℝ` and
   `EuclideanSpace ℝ (Fin 3)`.

## Main declarations

* `LieEquiv.instGroup`, `LieEquiv.commonAntiFixedSubmodule`, `LieEquiv.triadOrder`,
  `LieEquiv.IsMaximalAbelianIn`, `LieEquiv.IsStronglyEquiv`, `LieEquiv.IsMatsukiEquiv`,
  `LieEquiv.IsStronglyEquiv.finrank_eq_of_isMaximalAbelianIn`,
  `LieEquiv.IsStronglyEquiv.triadOrder_eq`,
  `LieEquiv.IsMaximalAbelianIn.conj_right_of_fixes_centralizer`,
  `LieEquiv.IsMaximalAbelianIn.exists_finrank_eq_of_factorization`
* `QuotientGroup.hermannQuotientEquiv`, `QuotientGroup.hermannSubgroupEquiv`,
  `QuotientGroup.hermannQuotientEquiv_image_orbit`
* `LinearMap.dihedralCommonFixedProj`, `LinearMap.dihedralCommonAntiFixedProj`,
  `LinearMap.dihedralCommonFixedProj_isSymmetric`
* `LieEquiv.jacobiEigenspace`, `LieEquiv.fixedJacobiEigenspace`, `LieEquiv.jacobiEigenspaceEquiv`,
  `LieEquiv.finrank_fixedJacobiEigenspace_eq`, `LieEquiv.jacobiEigenspace_rotation_pair`,
  `LieEquiv.cos_smul_add_sin_smul_mem_antiFixedSubmodule_iff`,
  `periodic_of_hasDerivAt_secondOrder_linear`, `einstein_trace_period_length`,
  `isLeast_rankOne_A1_period`, `isLeast_rankOne_BC1_period`
* `LieAlgebra.complexRootSpace`, `LieEquiv.complexTriadRootSpace`,
  `LieEquiv.mem_jacobiEigenspace_iff_one_tmul_mem_sup`,
  `LieEquiv.jacobiEigenspace_ne_bot_iff_complexRootSpace_ne_bot`
* `LieAlgebra.Orthogonal.exists_nontrivial_symmetricTriad_so3`,
  `LinearMap.exists_dihedralCommonFixedProj_ne_antiFixedProj_euclidean`
-/

@[expose] public section

open scoped TensorProduct

/-! ### 1. Symmetric triads, equivalence relations, rank, and order -/

namespace LieEquiv
section TriadBasics
variable {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]

/-- Group structure on `L ≃ₗ⁅R⁆ L` under composition `(f * g) x = f (g x)` and `f⁻¹ = f.symm`. -/
instance instGroup : Group (L ≃ₗ⁅R⁆ L) where
  mul f g := g.trans f
  one := 1
  inv f := f.symm
  mul_assoc _ _ _ := rfl
  mul_one _ := ext fun _ ↦ rfl
  one_mul _ := ext fun _ ↦ rfl
  inv_mul_cancel f := ext f.left_inv

@[simp, grind =] theorem mul_apply (f g : L ≃ₗ⁅R⁆ L) (x : L) : (f * g) x = f (g x) := rfl

@[simp, grind =] theorem inv_apply (f : L ≃ₗ⁅R⁆ L) (x : L) : f⁻¹ x = f.symm x := rfl

private lemma conj_eq_iff {φ σ σ' : L ≃ₗ⁅R⁆ L} :
    (∀ x, σ' x = φ (σ (φ.symm x))) ↔ σ' = φ * σ * φ⁻¹ :=
  ⟨fun h ↦ ext h, fun h x ↦ DFunLike.congr_fun h x⟩

/-- The common `-1`-eigenspace `σ₁.antiFixedSubmodule ⊓ σ₂.antiFixedSubmodule`. -/
def commonAntiFixedSubmodule (σ₁ σ₂ : L ≃ₗ⁅R⁆ L) : Submodule R L :=
  σ₁.antiFixedSubmodule ⊓ σ₂.antiFixedSubmodule

theorem commonAntiFixedSubmodule_def (σ₁ σ₂ : L ≃ₗ⁅R⁆ L) :
    commonAntiFixedSubmodule σ₁ σ₂ = σ₁.antiFixedSubmodule ⊓ σ₂.antiFixedSubmodule := rfl

@[simp, grind =] theorem mem_commonAntiFixedSubmodule_iff {σ₁ σ₂ : L ≃ₗ⁅R⁆ L} {x : L} :
    x ∈ commonAntiFixedSubmodule σ₁ σ₂ ↔ σ₁ x = -x ∧ σ₂ x = -x := Iff.rfl

/-- `commonAntiFixedSubmodule` is symmetric in its two automorphisms. -/
theorem commonAntiFixedSubmodule_comm (σ₁ σ₂ : L ≃ₗ⁅R⁆ L) :
    commonAntiFixedSubmodule σ₁ σ₂ = commonAntiFixedSubmodule σ₂ σ₁ := inf_comm _ _

/-- Order of the product automorphism `σ₁ ∘ σ₂ = σ₂.trans σ₁`. -/
noncomputable def triadOrder (σ₁ σ₂ : L ≃ₗ⁅R⁆ L) : ℕ := orderOf (σ₂.trans σ₁)

theorem triadOrder_def (σ₁ σ₂ : L ≃ₗ⁅R⁆ L) : triadOrder σ₁ σ₂ = orderOf (σ₂.trans σ₁) := rfl

/-- For involutive `σ₁, σ₂`, `σ₂.trans σ₁` and `σ₁.trans σ₂` are inverses, so
`triadOrder σ₁ σ₂ = triadOrder σ₂ σ₁`. -/
theorem triadOrder_comm {σ₁ σ₂ : L ≃ₗ⁅R⁆ L} (h₁ : σ₁.IsInvolutive) (h₂ : σ₂.IsInvolutive) :
    triadOrder σ₁ σ₂ = triadOrder σ₂ σ₁ := by
  have hinv : (σ₂.trans σ₁)⁻¹ = σ₁.trans σ₂ := by
    change (σ₂.trans σ₁).symm = σ₁.trans σ₂; rw [symm_trans, h₁.symm_eq, h₂.symm_eq]
  rw [triadOrder_def, triadOrder_def, ← hinv, orderOf_inv]

/-- A submodule `b` is *maximal abelian in `S`* if `b ≤ S`, `⁅x, y⁆ = 0` on `b`, and every
abelian submodule `c` with `b ≤ c ≤ S` equals `b`. -/
def IsMaximalAbelianIn (b S : Submodule R L) : Prop :=
  b ≤ S ∧ (∀ x ∈ b, ∀ y ∈ b, ⁅x, y⁆ = 0) ∧
    ∀ c : Submodule R L, b ≤ c → c ≤ S → (∀ x ∈ c, ∀ y ∈ c, ⁅x, y⁆ = 0) → c = b

@[simp, grind =] theorem isMaximalAbelianIn_iff {b S : Submodule R L} :
    IsMaximalAbelianIn b S ↔
      b ≤ S ∧ (∀ x ∈ b, ∀ y ∈ b, ⁅x, y⁆ = 0) ∧
        ∀ c : Submodule R L, b ≤ c → c ≤ S → (∀ x ∈ c, ∀ y ∈ c, ⁅x, y⁆ = 0) → c = b := Iff.rfl

theorem IsMaximalAbelianIn.le {b S : Submodule R L} (h : IsMaximalAbelianIn b S) : b ≤ S := h.1

theorem IsMaximalAbelianIn.lie_eq_zero {b S : Submodule R L} (h : IsMaximalAbelianIn b S)
    {x y : L} (hx : x ∈ b) (hy : y ∈ b) : ⁅x, y⁆ = 0 := h.2.1 x hx y hy

theorem IsMaximalAbelianIn.eq_of_le {b S c : Submodule R L} (h : IsMaximalAbelianIn b S)
    (hbc : b ≤ c) (hcS : c ≤ S) (hcab : ∀ x ∈ c, ∀ y ∈ c, ⁅x, y⁆ = 0) : c = b :=
  h.2.2 c hbc hcS hcab

/-- Maximal abelian submodules transport along Lie algebra equivalences. -/
theorem IsMaximalAbelianIn.map {M : Type*} [LieRing M] [LieAlgebra R M] {b S : Submodule R L}
    (h : IsMaximalAbelianIn b S) (e : L ≃ₗ⁅R⁆ M) :
    IsMaximalAbelianIn (b.map e.toLinearMap) (S.map e.toLinearMap) := by
  refine ⟨Submodule.map_mono h.le, ?_, fun c hbc hcS hcab ↦ ?_⟩
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    change ⁅e x, e y⁆ = 0; rw [← e.map_lie, h.lie_eq_zero hx hy, map_zero]
  · have heq := h.eq_of_le (c := c.comap e.toLinearMap) (fun x hx ↦ hbc ⟨x, hx, rfl⟩)
      (fun x hx ↦ by rcases hcS hx with ⟨y, hy, hyx⟩; exact e.toLinearEquiv.injective hyx ▸ hy)
      (fun x hx y hy ↦ e.toLinearEquiv.injective (by
        change e ⁅x, y⁆ = e 0; rw [e.map_lie, map_zero]; exact hcab (e x) hx (e y) hy))
    rw [← heq]; ext y
    exact ⟨fun hy ↦ ⟨e.symm y, by simpa using hy, e.apply_symm_apply y⟩,
      fun ⟨x, hx, hxy⟩ ↦ hxy ▸ hx⟩

/-- Two pairs `(σ₁, σ₂)` and `(σ₁', σ₂')` are *strongly equivalent* if a single `φ : L ≃ₗ⁅R⁆ L`
simultaneously conjugates `σ₁` to `σ₁'` and `σ₂` to `σ₂'`. -/
def IsStronglyEquiv (σ₁ σ₂ σ₁' σ₂' : L ≃ₗ⁅R⁆ L) : Prop :=
  ∃ φ : L ≃ₗ⁅R⁆ L, (∀ x, σ₁' x = φ (σ₁ (φ.symm x))) ∧ (∀ x, σ₂' x = φ (σ₂ (φ.symm x)))

@[simp, grind =] theorem isStronglyEquiv_iff {σ₁ σ₂ σ₁' σ₂' : L ≃ₗ⁅R⁆ L} :
    IsStronglyEquiv σ₁ σ₂ σ₁' σ₂' ↔
      ∃ φ : L ≃ₗ⁅R⁆ L, (∀ x, σ₁' x = φ (σ₁ (φ.symm x))) ∧ (∀ x, σ₂' x = φ (σ₂ (φ.symm x))) :=
  Iff.rfl

/-- Strong equivalence is reflexive. -/
theorem IsStronglyEquiv.refl (σ₁ σ₂ : L ≃ₗ⁅R⁆ L) : IsStronglyEquiv σ₁ σ₂ σ₁ σ₂ :=
  ⟨LieEquiv.refl, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Strong equivalence is symmetric. -/
theorem IsStronglyEquiv.symm {σ₁ σ₂ σ₁' σ₂' : L ≃ₗ⁅R⁆ L} (h : IsStronglyEquiv σ₁ σ₂ σ₁' σ₂') :
    IsStronglyEquiv σ₁' σ₂' σ₁ σ₂ := by
  rcases h with ⟨φ, h₁, h₂⟩; rw [conj_eq_iff] at h₁ h₂
  exact ⟨φ⁻¹, conj_eq_iff.mpr (by rw [h₁]; group), conj_eq_iff.mpr (by rw [h₂]; group)⟩

/-- Strong equivalence is transitive. -/
theorem IsStronglyEquiv.trans {σ₁ σ₂ σ₁' σ₂' σ₁'' σ₂'' : L ≃ₗ⁅R⁆ L}
    (h : IsStronglyEquiv σ₁ σ₂ σ₁' σ₂') (h' : IsStronglyEquiv σ₁' σ₂' σ₁'' σ₂'') :
    IsStronglyEquiv σ₁ σ₂ σ₁'' σ₂'' := by
  rcases h with ⟨φ, h₁, h₂⟩; rcases h' with ⟨ψ, h₁', h₂'⟩
  rw [conj_eq_iff] at h₁ h₂ h₁' h₂'
  exact ⟨ψ * φ, conj_eq_iff.mpr (by rw [h₁', h₁]; group), conj_eq_iff.mpr (by rw [h₂', h₂]; group)⟩

/-- Conjugating `σ` by `φ` maps `σ.antiFixedSubmodule` onto the conjugate's anti-fixed submodule. -/
theorem map_antiFixedSubmodule_of_conj {φ σ σ' : L ≃ₗ⁅R⁆ L}
    (h : ∀ x, σ' x = φ (σ (φ.symm x))) :
    σ.antiFixedSubmodule.map φ.toLinearMap = σ'.antiFixedSubmodule := by
  ext y; rw [Submodule.mem_map, mem_antiFixedSubmodule_iff]
  refine ⟨fun ⟨x, hx, hxy⟩ ↦ hxy ▸ by
      change σ' (φ x) = -(φ x)
      rw [h (φ x), symm_apply_apply, mem_antiFixedSubmodule_iff.mp hx, map_neg],
    fun hy ↦ ⟨φ.symm y, φ.toLinearEquiv.injective (by
      change φ (σ (φ.symm y)) = φ (-φ.symm y); rw [← h y, hy, map_neg, apply_symm_apply]),
      φ.apply_symm_apply y⟩⟩

/-- Strong equivalence maps both anti-fixed submodules via a single Lie automorphism. -/
theorem IsStronglyEquiv.map_antiFixedSubmodule {σ₁ σ₂ σ₁' σ₂' : L ≃ₗ⁅R⁆ L}
    (h : IsStronglyEquiv σ₁ σ₂ σ₁' σ₂') :
    ∃ φ : L ≃ₗ⁅R⁆ L,
      σ₁.antiFixedSubmodule.map φ.toLinearMap = σ₁'.antiFixedSubmodule ∧
      σ₂.antiFixedSubmodule.map φ.toLinearMap = σ₂'.antiFixedSubmodule := by
  rcases h with ⟨φ, h₁, h₂⟩
  exact ⟨φ, map_antiFixedSubmodule_of_conj h₁, map_antiFixedSubmodule_of_conj h₂⟩

/-- Strong equivalence maps `commonAntiFixedSubmodule σ₁ σ₂` onto
`commonAntiFixedSubmodule σ₁' σ₂'`. -/
theorem IsStronglyEquiv.map_commonAntiFixedSubmodule {σ₁ σ₂ σ₁' σ₂' : L ≃ₗ⁅R⁆ L}
    (h : IsStronglyEquiv σ₁ σ₂ σ₁' σ₂') :
    ∃ φ : L ≃ₗ⁅R⁆ L,
      (commonAntiFixedSubmodule σ₁ σ₂).map φ.toLinearMap = commonAntiFixedSubmodule σ₁' σ₂' := by
  rcases h.map_antiFixedSubmodule with ⟨φ, h₁, h₂⟩
  exact ⟨φ, by rw [commonAntiFixedSubmodule_def, commonAntiFixedSubmodule_def,
    Submodule.map_inf _ φ.injective, h₁, h₂]⟩

/-- Strong equivalence transports maximal abelian subspaces of common anti-fixed submodules. -/
theorem IsStronglyEquiv.isMaximalAbelianIn_map {σ₁ σ₂ σ₁' σ₂' : L ≃ₗ⁅R⁆ L} {b : Submodule R L}
    (h : IsStronglyEquiv σ₁ σ₂ σ₁' σ₂')
    (hb : IsMaximalAbelianIn b (commonAntiFixedSubmodule σ₁ σ₂)) :
    ∃ φ : L ≃ₗ⁅R⁆ L,
      IsMaximalAbelianIn (b.map φ.toLinearMap) (commonAntiFixedSubmodule σ₁' σ₂') := by
  rcases h.map_commonAntiFixedSubmodule with ⟨φ, hmap⟩; exact ⟨φ, hmap ▸ hb.map φ⟩

/-- Strongly equivalent symmetric triads admit maximal abelian subspaces of equal `finrank`. -/
theorem IsStronglyEquiv.finrank_eq_of_isMaximalAbelianIn {σ₁ σ₂ σ₁' σ₂' : L ≃ₗ⁅R⁆ L}
    {b : Submodule R L} (h : IsStronglyEquiv σ₁ σ₂ σ₁' σ₂')
    (hb : IsMaximalAbelianIn b (commonAntiFixedSubmodule σ₁ σ₂)) :
    ∃ b' : Submodule R L,
      IsMaximalAbelianIn b' (commonAntiFixedSubmodule σ₁' σ₂') ∧
        Module.finrank R b' = Module.finrank R b := by
  rcases h.isMaximalAbelianIn_map hb with ⟨φ, hmax⟩
  exact ⟨b.map φ.toLinearMap, hmax, LinearEquiv.finrank_map_eq φ.toLinearEquiv b⟩

/-- Strongly equivalent symmetric triads have the same `triadOrder`. -/
theorem IsStronglyEquiv.triadOrder_eq {σ₁ σ₂ σ₁' σ₂' : L ≃ₗ⁅R⁆ L}
    (h : IsStronglyEquiv σ₁ σ₂ σ₁' σ₂') : triadOrder σ₁' σ₂' = triadOrder σ₁ σ₂ := by
  rcases h with ⟨φ, h₁, h₂⟩
  have hconj : σ₂'.trans σ₁' = MulAut.conj φ (σ₂.trans σ₁) :=
    ext fun x ↦ by simp [MulAut.conj_apply, h₁, h₂]
  rw [triadOrder_def, triadOrder_def, hconj, MulEquiv.orderOf_eq]

/-- Two pairs `(σ₁, σ₂)` and `(σ₁', σ₂')` are *Matsuki equivalent relative to `H`* if some
`φ : L ≃ₗ⁅R⁆ L` conjugates `σ₁` to `σ₁'` and some `τ ∈ H` conjugates `φ σ₂ φ⁻¹` to `σ₂'`. -/
def IsMatsukiEquiv (H : Subgroup (L ≃ₗ⁅R⁆ L)) (σ₁ σ₂ σ₁' σ₂' : L ≃ₗ⁅R⁆ L) : Prop :=
  ∃ φ : L ≃ₗ⁅R⁆ L, ∃ τ ∈ H,
    (∀ x, σ₁' x = φ (σ₁ (φ.symm x))) ∧ (∀ x, σ₂' x = τ (φ (σ₂ (φ.symm (τ.symm x)))))

@[simp, grind =] theorem isMatsukiEquiv_iff {H : Subgroup (L ≃ₗ⁅R⁆ L)}
    {σ₁ σ₂ σ₁' σ₂' : L ≃ₗ⁅R⁆ L} :
    IsMatsukiEquiv H σ₁ σ₂ σ₁' σ₂' ↔
      ∃ φ : L ≃ₗ⁅R⁆ L, ∃ τ ∈ H,
        (∀ x, σ₁' x = φ (σ₁ (φ.symm x))) ∧ (∀ x, σ₂' x = τ (φ (σ₂ (φ.symm (τ.symm x))))) :=
  Iff.rfl

private lemma matsuki_conj_eq_iff {τ φ σ σ' : L ≃ₗ⁅R⁆ L} :
    (∀ x, σ' x = τ (φ (σ (φ.symm (τ.symm x))))) ↔ σ' = (τ * φ) * σ * (τ * φ)⁻¹ :=
  ⟨fun h ↦ ext fun x ↦ by simpa [mul_inv_rev] using h x,
   fun h x ↦ by simpa [mul_inv_rev] using DFunLike.congr_fun h x⟩

/-- Strong equivalence implies Matsuki equivalence relative to every subgroup `H`. -/
theorem IsStronglyEquiv.isMatsukiEquiv {H : Subgroup (L ≃ₗ⁅R⁆ L)} {σ₁ σ₂ σ₁' σ₂' : L ≃ₗ⁅R⁆ L}
    (h : IsStronglyEquiv σ₁ σ₂ σ₁' σ₂') : IsMatsukiEquiv H σ₁ σ₂ σ₁' σ₂' := by
  rcases h with ⟨φ, h₁, h₂⟩; exact ⟨φ, 1, H.one_mem, h₁, fun x ↦ h₂ x⟩

/-- Matsuki equivalence is reflexive. -/
theorem IsMatsukiEquiv.refl (H : Subgroup (L ≃ₗ⁅R⁆ L)) (σ₁ σ₂ : L ≃ₗ⁅R⁆ L) :
    IsMatsukiEquiv H σ₁ σ₂ σ₁ σ₂ := (IsStronglyEquiv.refl σ₁ σ₂).isMatsukiEquiv

/-- Matsuki equivalence relative to a normal subgroup `H` is symmetric. -/
theorem IsMatsukiEquiv.symm {H : Subgroup (L ≃ₗ⁅R⁆ L)} [hH : H.Normal]
    {σ₁ σ₂ σ₁' σ₂' : L ≃ₗ⁅R⁆ L} (h : IsMatsukiEquiv H σ₁ σ₂ σ₁' σ₂') :
    IsMatsukiEquiv H σ₁' σ₂' σ₁ σ₂ := by
  rcases h with ⟨φ, τ, hτ, h₁, h₂⟩; rw [conj_eq_iff] at h₁; rw [matsuki_conj_eq_iff] at h₂
  exact ⟨φ⁻¹, φ⁻¹ * τ⁻¹ * φ, by simpa [inv_inv] using hH.conj_mem τ⁻¹ (H.inv_mem hτ) φ⁻¹,
    conj_eq_iff.mpr (by rw [h₁]; group), matsuki_conj_eq_iff.mpr (by rw [h₂]; group)⟩

/-- Matsuki equivalence relative to a normal subgroup `H` is transitive. -/
theorem IsMatsukiEquiv.trans {H : Subgroup (L ≃ₗ⁅R⁆ L)} [hH : H.Normal]
    {σ₁ σ₂ σ₁' σ₂' σ₁'' σ₂'' : L ≃ₗ⁅R⁆ L}
    (h : IsMatsukiEquiv H σ₁ σ₂ σ₁' σ₂') (h' : IsMatsukiEquiv H σ₁' σ₂' σ₁'' σ₂'') :
    IsMatsukiEquiv H σ₁ σ₂ σ₁'' σ₂'' := by
  rcases h with ⟨φ₁, τ₁, hτ₁, h₁, h₂⟩; rcases h' with ⟨φ₂, τ₂, hτ₂, h₁', h₂'⟩
  rw [conj_eq_iff] at h₁ h₁'; rw [matsuki_conj_eq_iff] at h₂ h₂'
  exact ⟨φ₂ * φ₁, τ₂ * (φ₂ * τ₁ * φ₂⁻¹), H.mul_mem hτ₂ (hH.conj_mem τ₁ hτ₁ φ₂),
    conj_eq_iff.mpr (by rw [h₁', h₁]; group), matsuki_conj_eq_iff.mpr (by rw [h₂', h₂]; group)⟩

/-- **Cartan/Hermann centralizer invariance**: if `b` is maximal abelian in
`commonAntiFixedSubmodule σ₁ σ₂` and `β` fixes the centralizer of `b`, then `b` remains maximal
abelian in `commonAntiFixedSubmodule σ₁ (β.symm.trans (σ₂.trans β))`. -/
theorem IsMaximalAbelianIn.conj_right_of_fixes_centralizer {σ₁ σ₂ β : L ≃ₗ⁅R⁆ L}
    {b : Submodule R L} (hb : IsMaximalAbelianIn b (commonAntiFixedSubmodule σ₁ σ₂))
    (hβ : ∀ x : L, (∀ y ∈ b, ⁅y, x⁆ = 0) → β x = x) :
    IsMaximalAbelianIn b (commonAntiFixedSubmodule σ₁ (β.symm.trans (σ₂.trans β))) := by
  have hβ_symm : ∀ x : L, (∀ y ∈ b, ⁅y, x⁆ = 0) → β.symm x = x := fun x hx ↦
    β.symm_apply_eq.mpr (hβ x hx).symm
  refine ⟨fun x hx ↦ ?_, hb.2.1, fun c hbc hcS hcab ↦ hb.eq_of_le hbc (fun x hx ↦ ?_) hcab⟩
  · have hmem := hb.le hx; rw [mem_commonAntiFixedSubmodule_iff] at hmem ⊢
    have hc : ∀ y ∈ b, ⁅y, x⁆ = 0 := fun y hy ↦ hb.lie_eq_zero hy hx
    exact ⟨hmem.1, by rw [trans_apply, trans_apply, hβ_symm x hc, hmem.2, map_neg, hβ x hc]⟩
  · have hcent : ∀ y ∈ b, ⁅y, x⁆ = 0 := fun y hy ↦ hcab y (hbc hy) x hx
    have hmem := hcS hx; rw [mem_commonAntiFixedSubmodule_iff] at hmem ⊢
    refine ⟨hmem.1, β.toLinearEquiv.injective ?_⟩
    have h2 := hmem.2; rw [trans_apply, trans_apply, hβ_symm x hcent] at h2
    change β (σ₂ x) = β (-x); rw [h2, map_neg, hβ x hcent]

/-- **Cartan/Hermann factorization rank invariance**: if `τ = α₁ * β * α₂` with `Commute α₁ σ₁`,
`Commute α₂ σ₂`, and `β` fixing the centralizer of `b`, then any triad strongly equivalent to
`(σ₁, τ * σ₂ * τ⁻¹)` admits a maximal abelian subspace of the same `finrank` as `b`. -/
theorem IsMaximalAbelianIn.exists_finrank_eq_of_factorization
    {σ₁ σ₂ σ₁' σ₂' τ α₁ β α₂ : L ≃ₗ⁅R⁆ L} {b : Submodule R L}
    (hb : IsMaximalAbelianIn b (commonAntiFixedSubmodule σ₁ σ₂))
    (hτ : τ = α₁ * β * α₂) (hα₁ : Commute α₁ σ₁) (hα₂ : Commute α₂ σ₂)
    (hβ : ∀ x : L, (∀ y ∈ b, ⁅y, x⁆ = 0) → β x = x)
    (heq : IsStronglyEquiv σ₁ (τ * σ₂ * τ⁻¹) σ₁' σ₂') :
    ∃ b' : Submodule R L,
      IsMaximalAbelianIn b' (commonAntiFixedSubmodule σ₁' σ₂') ∧
        Module.finrank R b' = Module.finrank R b := by
  have hstrong : IsStronglyEquiv σ₁ (β * σ₂ * β⁻¹) σ₁ (τ * σ₂ * τ⁻¹) := by
    refine ⟨α₁, conj_eq_iff.mpr (by rw [hα₁.eq, mul_inv_cancel_right]), conj_eq_iff.mpr ?_⟩
    have hα₂' : α₂ * σ₂ * α₂⁻¹ = σ₂ := by rw [hα₂.eq, mul_inv_cancel_right]
    rw [hτ]
    calc (α₁ * β * α₂) * σ₂ * (α₁ * β * α₂)⁻¹
        = α₁ * β * (α₂ * σ₂ * α₂⁻¹) * β⁻¹ * α₁⁻¹ := by group
      _ = α₁ * (β * σ₂ * β⁻¹) * α₁⁻¹ := by rw [hα₂']; group
  exact (hstrong.trans heq).finrank_eq_of_isMaximalAbelianIn
    (hb.conj_right_of_fixes_centralizer hβ)

/-- **Matsuki-side Cartan/Hermann factorization rank invariance**: rank invariance when
`σ₁' = φ σ₁ φ⁻¹`, `σ₂' = τ φ σ₂ φ⁻¹ τ⁻¹`, and `τ = α₁ * β * α₂` commutes on the left/right with
`σ₁'` and `φ σ₂ φ⁻¹` while `β` fixes the centralizer of `b.map φ.toLinearMap`. -/
theorem IsMaximalAbelianIn.exists_finrank_eq_of_matsuki_factorization
    {σ₁ σ₂ σ₁' σ₂' φ τ α₁ β α₂ : L ≃ₗ⁅R⁆ L} {b : Submodule R L}
    (hb : IsMaximalAbelianIn b (commonAntiFixedSubmodule σ₁ σ₂))
    (h₁ : ∀ x, σ₁' x = φ (σ₁ (φ.symm x)))
    (h₂ : ∀ x, σ₂' x = τ (φ (σ₂ (φ.symm (τ.symm x)))))
    (hτ : τ = α₁ * β * α₂) (hα₁ : Commute α₁ σ₁') (hα₂ : Commute α₂ (φ * σ₂ * φ⁻¹))
    (hβ : ∀ x : L, (∀ y ∈ b.map φ.toLinearMap, ⁅y, x⁆ = 0) → β x = x) :
    ∃ b' : Submodule R L,
      IsMaximalAbelianIn b' (commonAntiFixedSubmodule σ₁' σ₂') ∧
        Module.finrank R b' = Module.finrank R b := by
  have hmap : (commonAntiFixedSubmodule σ₁ σ₂).map φ.toLinearMap =
      commonAntiFixedSubmodule σ₁' (φ * σ₂ * φ⁻¹) := by
    rw [commonAntiFixedSubmodule_def, commonAntiFixedSubmodule_def, Submodule.map_inf _ φ.injective,
      map_antiFixedSubmodule_of_conj h₁,
      map_antiFixedSubmodule_of_conj (φ := φ) (σ := σ₂) (σ' := φ * σ₂ * φ⁻¹) (fun _ ↦ rfl)]
  have hstrong : IsStronglyEquiv σ₁' (τ * (φ * σ₂ * φ⁻¹) * τ⁻¹) σ₁' σ₂' := by
    rw [show τ * (φ * σ₂ * φ⁻¹) * τ⁻¹ = σ₂' from ext fun x ↦ (h₂ x).symm]
    exact IsStronglyEquiv.refl _ _
  rcases (hmap ▸ hb.map φ).exists_finrank_eq_of_factorization hτ hα₁ hα₂ hβ hstrong with
    ⟨b', hb', hdim⟩
  exact ⟨b', hb', hdim.trans (LinearEquiv.finrank_map_eq φ.toLinearEquiv b)⟩

end TriadBasics
end LieEquiv

/-! ### 2. Group-level Hermann action isomorphism and orbit equivalence -/

namespace QuotientGroup
section HermannAction
variable {G : Type*} [Group G]

/-- Explicit coset bijection `G ⧸ K₁ ≃ G ⧸ K₁'` sending `g K₁ ↦ (a * φ g) K₁'` whenever
`K₁' = K₁.map φ.toMonoidHom`. -/
def hermannQuotientEquiv {K₁ K₁' : Subgroup G} (φ : G ≃* G) (a : G)
    (hK₁ : K₁' = K₁.map φ.toMonoidHom) : G ⧸ K₁ ≃ G ⧸ K₁' where
  toFun x := Quotient.liftOn' x (fun g : G ↦ ((a * φ g : G) : G ⧸ K₁')) fun g₁ g₂ h ↦ by
    apply QuotientGroup.eq.mpr; rw [hK₁]
    exact ⟨g₁⁻¹ * g₂, QuotientGroup.leftRel_apply.mp h, by simp [mul_assoc]⟩
  invFun x' := Quotient.liftOn' x' (fun g' : G ↦ ((φ.symm (a⁻¹ * g') : G) : G ⧸ K₁))
    fun g₁' g₂' h ↦ by
      have hmem : g₁'⁻¹ * g₂' ∈ K₁' := QuotientGroup.leftRel_apply.mp h
      rw [hK₁] at hmem; rcases hmem with ⟨k, hk, hkeq⟩
      apply QuotientGroup.eq.mpr
      have hk' : φ k = g₁'⁻¹ * g₂' := hkeq
      rwa [show (φ.symm (a⁻¹ * g₁'))⁻¹ * φ.symm (a⁻¹ * g₂') = k from
        φ.injective (by simp [mul_assoc, hk'])]
  left_inv x := Quotient.inductionOn' x fun g ↦ by
    change ((φ.symm (a⁻¹ * (a * φ g)) : G) : G ⧸ K₁) = (g : G ⧸ K₁); simp
  right_inv x' := Quotient.inductionOn' x' fun g' ↦ by
    change ((a * φ (φ.symm (a⁻¹ * g')) : G) : G ⧸ K₁') = (g' : G ⧸ K₁'); simp

@[simp, grind =] theorem hermannQuotientEquiv_mk {K₁ K₁' : Subgroup G} (φ : G ≃* G) (a : G)
    (hK₁ : K₁' = K₁.map φ.toMonoidHom) (g : G) :
    hermannQuotientEquiv φ a hK₁ (g : G ⧸ K₁) = ((a * φ g : G) : G ⧸ K₁') := rfl

@[simp, grind =] theorem hermannQuotientEquiv_symm_mk {K₁ K₁' : Subgroup G} (φ : G ≃* G) (a : G)
    (hK₁ : K₁' = K₁.map φ.toMonoidHom) (g' : G) :
    (hermannQuotientEquiv φ a hK₁).symm (g' : G ⧸ K₁') =
      ((φ.symm (a⁻¹ * g') : G) : G ⧸ K₁) := rfl

/-- Explicit group isomorphism `K₂ ≃* K₂'` sending `k ↦ a * φ k * a⁻¹` whenever
`K₂' = (K₂.map φ.toMonoidHom).map (MulAut.conj a).toMonoidHom`. -/
def hermannSubgroupEquiv {K₂ K₂' : Subgroup G} (φ : G ≃* G) (a : G)
    (hK₂ : K₂' = (K₂.map φ.toMonoidHom).map (MulAut.conj a).toMonoidHom) : K₂ ≃* K₂' where
  toFun k := ⟨a * φ k * a⁻¹, by rw [hK₂]; exact ⟨φ k, ⟨k, k.2, rfl⟩, rfl⟩⟩
  invFun k' := ⟨φ.symm (a⁻¹ * k' * a), by
    rcases k' with ⟨g, hg⟩; rw [hK₂] at hg; rcases hg with ⟨_, ⟨k, hk, rfl⟩, hy⟩
    have hy' : a * φ k * a⁻¹ = g := hy
    rwa [show φ.symm (a⁻¹ * g * a) = k from φ.injective (by rw [← hy']; simp [mul_assoc])]⟩
  left_inv k := Subtype.ext <| by simp [mul_assoc]
  right_inv k' := Subtype.ext <| by simp [mul_assoc]
  map_mul' k₁ k₂ := Subtype.ext <| by simp [mul_assoc]

@[simp, grind =] theorem coe_hermannSubgroupEquiv_apply {K₂ K₂' : Subgroup G} (φ : G ≃* G) (a : G)
    (hK₂ : K₂' = (K₂.map φ.toMonoidHom).map (MulAut.conj a).toMonoidHom) (k : K₂) :
    (hermannSubgroupEquiv φ a hK₂ k : G) = a * φ k * a⁻¹ := rfl

@[simp, grind =] theorem coe_hermannSubgroupEquiv_symm_apply {K₂ K₂' : Subgroup G} (φ : G ≃* G)
    (a : G) (hK₂ : K₂' = (K₂.map φ.toMonoidHom).map (MulAut.conj a).toMonoidHom) (k' : K₂') :
    ((hermannSubgroupEquiv φ a hK₂).symm k' : G) = φ.symm (a⁻¹ * k' * a) := rfl

/-- Equivariance of the Hermann action isomorphism:
`hermannQuotientEquiv (k • x) = hermannSubgroupEquiv k • hermannQuotientEquiv x`. -/
theorem hermannQuotientEquiv_smul {K₁ K₂ K₁' K₂' : Subgroup G} (φ : G ≃* G) (a : G)
    (hK₁ : K₁' = K₁.map φ.toMonoidHom)
    (hK₂ : K₂' = (K₂.map φ.toMonoidHom).map (MulAut.conj a).toMonoidHom)
    (k : K₂) (x : G ⧸ K₁) :
    hermannQuotientEquiv φ a hK₁ (k • x) =
      hermannSubgroupEquiv φ a hK₂ k • hermannQuotientEquiv φ a hK₁ x := by
  refine QuotientGroup.induction_on x fun g ↦ ?_
  change ((a * φ ((k : G) * g) : G) : G ⧸ K₁') = (((a * φ k * a⁻¹) * (a * φ g) : G) : G ⧸ K₁')
  congr 1; simp [mul_assoc]

/-- Orbit equivalence for isomorphic Hermann actions. -/
theorem hermannQuotientEquiv_image_orbit {K₁ K₂ K₁' K₂' : Subgroup G} (φ : G ≃* G) (a : G)
    (hK₁ : K₁' = K₁.map φ.toMonoidHom)
    (hK₂ : K₂' = (K₂.map φ.toMonoidHom).map (MulAut.conj a).toMonoidHom) (x : G ⧸ K₁) :
    hermannQuotientEquiv φ a hK₁ '' MulAction.orbit K₂ x =
      MulAction.orbit K₂' (hermannQuotientEquiv φ a hK₁ x) := by
  ext y; constructor
  · rintro ⟨_, ⟨k, rfl⟩, rfl⟩
    exact ⟨hermannSubgroupEquiv φ a hK₂ k, (hermannQuotientEquiv_smul φ a hK₁ hK₂ k x).symm⟩
  · rintro ⟨k', rfl⟩
    refine ⟨(hermannSubgroupEquiv φ a hK₂).symm k' • x,
      ⟨(hermannSubgroupEquiv φ a hK₂).symm k', rfl⟩, ?_⟩
    rw [hermannQuotientEquiv_smul φ a hK₁ hK₂, MulEquiv.apply_symm_apply]

end HermannAction
end QuotientGroup

/-! ### 3. Dihedral common-fixed and common-anti-fixed projections -/

namespace LinearMap
section DihedralProjections
variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]

/-- The dihedral average `(2k)⁻¹ • ∑ j < k, ((s₁ ∘ₗ s₂)^j + ((s₁ ∘ₗ s₂)^j) ∘ₗ s₁)` projecting onto
the common `+1`-eigenspace `{v | s₁ v = v ∧ s₂ v = v}`. -/
noncomputable def dihedralCommonFixedProj (s₁ s₂ : V →ₗ[R] V) (k : ℕ)
    (h2k : IsUnit ((2 * k : ℕ) : R)) : V →ₗ[R] V :=
  (↑h2k.unit⁻¹ : R) • ∑ j ∈ Finset.range k, ((s₁ ∘ₗ s₂) ^ j + ((s₁ ∘ₗ s₂) ^ j) ∘ₗ s₁)

theorem dihedralCommonFixedProj_def (s₁ s₂ : V →ₗ[R] V) (k : ℕ)
    (h2k : IsUnit ((2 * k : ℕ) : R)) :
    dihedralCommonFixedProj s₁ s₂ k h2k =
      (↑h2k.unit⁻¹ : R) • ∑ j ∈ Finset.range k, ((s₁ ∘ₗ s₂) ^ j + ((s₁ ∘ₗ s₂) ^ j) ∘ₗ s₁) := rfl

@[simp, grind =] theorem dihedralCommonFixedProj_apply (s₁ s₂ : V →ₗ[R] V) (k : ℕ)
    (h2k : IsUnit ((2 * k : ℕ) : R)) (v : V) :
    dihedralCommonFixedProj s₁ s₂ k h2k v =
      (↑h2k.unit⁻¹ : R) • ∑ j ∈ Finset.range k, (((s₁ ∘ₗ s₂) ^ j) v + ((s₁ ∘ₗ s₂) ^ j) (s₁ v)) := by
  simp [dihedralCommonFixedProj, LinearMap.sum_apply]

/-- The alternating dihedral average `(2k)⁻¹ • ∑ j < k, ((s₁ ∘ₗ s₂)^j - ((s₁ ∘ₗ s₂)^j) ∘ₗ s₁)`
projecting onto `{v | s₁ v = -v ∧ s₂ v = -v}` and vanishing on fixed vectors. -/
noncomputable def dihedralCommonAntiFixedProj (s₁ s₂ : V →ₗ[R] V) (k : ℕ)
    (h2k : IsUnit ((2 * k : ℕ) : R)) : V →ₗ[R] V :=
  (↑h2k.unit⁻¹ : R) • ∑ j ∈ Finset.range k, ((s₁ ∘ₗ s₂) ^ j - ((s₁ ∘ₗ s₂) ^ j) ∘ₗ s₁)

theorem dihedralCommonAntiFixedProj_def (s₁ s₂ : V →ₗ[R] V) (k : ℕ)
    (h2k : IsUnit ((2 * k : ℕ) : R)) :
    dihedralCommonAntiFixedProj s₁ s₂ k h2k =
      (↑h2k.unit⁻¹ : R) • ∑ j ∈ Finset.range k, ((s₁ ∘ₗ s₂) ^ j - ((s₁ ∘ₗ s₂) ^ j) ∘ₗ s₁) := rfl

@[simp, grind =] theorem dihedralCommonAntiFixedProj_apply (s₁ s₂ : V →ₗ[R] V) (k : ℕ)
    (h2k : IsUnit ((2 * k : ℕ) : R)) (v : V) :
    dihedralCommonAntiFixedProj s₁ s₂ k h2k v =
      (↑h2k.unit⁻¹ : R) • ∑ j ∈ Finset.range k, (((s₁ ∘ₗ s₂) ^ j) v - ((s₁ ∘ₗ s₂) ^ j) (s₁ v)) := by
  simp [dihedralCommonAntiFixedProj, LinearMap.sum_apply]

private lemma inv_mul_two_k_smul {k : ℕ} (h2k : IsUnit ((2 * k : ℕ) : R)) (v : V) :
    (↑h2k.unit⁻¹ : R) • ((2 * k : ℕ) • v) = v := by
  rw [← Nat.cast_smul_eq_nsmul R, smul_smul]
  have h1 : (↑h2k.unit⁻¹ : R) * ((2 * k : ℕ) : R) = 1 := by
    change (↑h2k.unit⁻¹ : R) * (↑h2k.unit : R) = 1
    rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
  rw [h1, one_smul]

private lemma mul_pow_dihedral_conj {s₁ s₂ : Module.End R V} (hs₁ : s₁ * s₁ = 1) (j : ℕ) :
    s₁ * (s₁ * s₂) ^ j * s₁ = (s₂ * s₁) ^ j := by
  induction j with
  | zero => simpa using hs₁
  | succ j ih =>
    rw [pow_succ', pow_succ', ← ih]
    calc s₁ * (s₁ * s₂ * (s₁ * s₂) ^ j) * s₁
        = (s₁ * s₁) * (s₂ * ((s₁ * s₂) ^ j * s₁)) := by simp only [mul_assoc]
      _ = s₂ * ((s₁ * s₁) * ((s₁ * s₂) ^ j * s₁)) := by rw [hs₁, one_mul, one_mul]
      _ = s₂ * s₁ * (s₁ * (s₁ * s₂) ^ j * s₁) := by simp only [mul_assoc]

private lemma dihedral_rev_pow_mul_pow {s₁ s₂ : Module.End R V} (hs₁ : s₁ * s₁ = 1)
    (hs₂ : s₂ * s₂ = 1) (j : ℕ) : (s₂ * s₁) ^ j * (s₁ * s₂) ^ j = 1 := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hstep : (s₂ * s₁) * (s₁ * s₂) = 1 := by
      rw [mul_assoc, ← mul_assoc s₁ s₁, hs₁, one_mul, hs₂]
    rw [pow_succ, pow_succ', mul_assoc, ← mul_assoc (s₂ * s₁), hstep, one_mul, ih]

private lemma dihedral_sum_rev_eq_sum {s₁ s₂ : Module.End R V} (hs₁ : s₁ * s₁ = 1)
    (hs₂ : s₂ * s₂ = 1) {k : ℕ} (hrk : (s₁ * s₂) ^ k = 1) :
    ∑ j ∈ Finset.range k, (s₂ * s₁) ^ j = ∑ j ∈ Finset.range k, (s₁ * s₂) ^ j := by
  refine Finset.sum_bij (fun j _ ↦ if j = 0 then 0 else k - j)
    (fun j hj ↦ by rw [Finset.mem_range] at hj ⊢; split_ifs <;> omega)
    (fun j₁ hj₁ j₂ hj₂ heq ↦ by rw [Finset.mem_range] at hj₁ hj₂; split_ifs at heq <;> omega)
    (fun b hb ↦ by
      rw [Finset.mem_range] at hb
      exact ⟨if b = 0 then 0 else k - b, by rw [Finset.mem_range]; split_ifs <;> omega,
        by split_ifs <;> omega⟩)
    (fun j hj ↦ by
      rw [Finset.mem_range] at hj; split_ifs with h0
      · subst h0; simp
      · have hpow : (s₁ * s₂) ^ j * (s₁ * s₂) ^ (k - j) = 1 := by
          rw [← pow_add, Nat.add_sub_of_le (le_of_lt hj)]; exact hrk
        rw [← mul_one ((s₂ * s₁) ^ j), ← hpow, ← mul_assoc,
          dihedral_rev_pow_mul_pow hs₁ hs₂ j, one_mul])

private lemma dihedral_mul_rot_sum {r : Module.End R V} {k : ℕ} (hrk : r ^ k = 1) :
    r * ∑ j ∈ Finset.range k, r ^ j = ∑ j ∈ Finset.range k, r ^ j := by
  cases k with
  | zero => simp
  | succ m =>
    rw [Finset.mul_sum, Finset.sum_congr rfl (fun j _ ↦ (pow_succ' r j).symm),
      Finset.sum_range_succ, Finset.sum_range_succ', hrk, pow_zero, add_comm]

/-- Left composition with `s₁` leaves `dihedralCommonFixedProj` invariant. -/
theorem comp_dihedralCommonFixedProj_left {s₁ s₂ : V →ₗ[R] V}
    (hs₁ : s₁ ∘ₗ s₁ = LinearMap.id) (hs₂ : s₂ ∘ₗ s₂ = LinearMap.id)
    {k : ℕ} (hrk : (s₁ ∘ₗ s₂) ^ k = LinearMap.id) (h2k : IsUnit ((2 * k : ℕ) : R)) :
    s₁ ∘ₗ dihedralCommonFixedProj s₁ s₂ k h2k = dihedralCommonFixedProj s₁ s₂ k h2k := by
  rw [dihedralCommonFixedProj_def, LinearMap.comp_smul]; congr 1
  have h1 : (s₁ : Module.End R V) * s₁ = 1 := hs₁
  have h2 : (s₂ : Module.End R V) * s₂ = 1 := hs₂
  have hr : ((s₁ : Module.End R V) * s₂) ^ k = 1 := hrk
  change s₁ * ∑ j ∈ Finset.range k, ((s₁ * s₂) ^ j + (s₁ * s₂) ^ j * s₁) =
    ∑ j ∈ Finset.range k, ((s₁ * s₂) ^ j + (s₁ * s₂) ^ j * s₁)
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, mul_add, ← mul_assoc, Finset.mul_sum]
  have hconj : ∑ j ∈ Finset.range k, s₁ * (s₁ * s₂) ^ j =
      (∑ j ∈ Finset.range k, (s₂ * s₁) ^ j) * s₁ := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ by
      rw [← mul_pow_dihedral_conj h1 j, mul_assoc, h1, mul_one]
  rw [hconj, dihedral_sum_rev_eq_sum h1 h2 hr, mul_assoc, h1, mul_one, add_comm]

/-- Left composition with `s₂` leaves `dihedralCommonFixedProj` invariant. -/
theorem comp_dihedralCommonFixedProj_right {s₁ s₂ : V →ₗ[R] V}
    (hs₁ : s₁ ∘ₗ s₁ = LinearMap.id) (hs₂ : s₂ ∘ₗ s₂ = LinearMap.id)
    {k : ℕ} (hrk : (s₁ ∘ₗ s₂) ^ k = LinearMap.id) (h2k : IsUnit ((2 * k : ℕ) : R)) :
    s₂ ∘ₗ dihedralCommonFixedProj s₁ s₂ k h2k = dihedralCommonFixedProj s₁ s₂ k h2k := by
  have hr : ((s₁ : Module.End R V) * s₂) ^ k = 1 := hrk
  have hrot : (s₁ ∘ₗ s₂) ∘ₗ dihedralCommonFixedProj s₁ s₂ k h2k =
      dihedralCommonFixedProj s₁ s₂ k h2k := by
    rw [dihedralCommonFixedProj_def, LinearMap.comp_smul]; congr 1
    change (s₁ * s₂) * ∑ j ∈ Finset.range k, ((s₁ * s₂) ^ j + (s₁ * s₂) ^ j * s₁) =
      ∑ j ∈ Finset.range k, ((s₁ * s₂) ^ j + (s₁ * s₂) ^ j * s₁)
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, mul_add, ← mul_assoc, dihedral_mul_rot_sum hr]
  have h1 : (s₁ : Module.End R V) * s₁ = 1 := hs₁
  calc s₂ ∘ₗ dihedralCommonFixedProj s₁ s₂ k h2k
      = s₁ ∘ₗ ((s₁ ∘ₗ s₂) ∘ₗ dihedralCommonFixedProj s₁ s₂ k h2k) := by
          change s₂ * _ = s₁ * ((s₁ * s₂) * _); rw [← mul_assoc, ← mul_assoc s₁ s₁, h1, one_mul]
    _ = dihedralCommonFixedProj s₁ s₂ k h2k := by
          rw [hrot, comp_dihedralCommonFixedProj_left hs₁ hs₂ hrk h2k]

theorem apply_dihedralCommonFixedProj_left {s₁ s₂ : V →ₗ[R] V}
    (hs₁ : s₁ ∘ₗ s₁ = LinearMap.id) (hs₂ : s₂ ∘ₗ s₂ = LinearMap.id)
    {k : ℕ} (hrk : (s₁ ∘ₗ s₂) ^ k = LinearMap.id) (h2k : IsUnit ((2 * k : ℕ) : R)) (v : V) :
    s₁ (dihedralCommonFixedProj s₁ s₂ k h2k v) = dihedralCommonFixedProj s₁ s₂ k h2k v :=
  LinearMap.congr_fun (comp_dihedralCommonFixedProj_left hs₁ hs₂ hrk h2k) v

theorem apply_dihedralCommonFixedProj_right {s₁ s₂ : V →ₗ[R] V}
    (hs₁ : s₁ ∘ₗ s₁ = LinearMap.id) (hs₂ : s₂ ∘ₗ s₂ = LinearMap.id)
    {k : ℕ} (hrk : (s₁ ∘ₗ s₂) ^ k = LinearMap.id) (h2k : IsUnit ((2 * k : ℕ) : R)) (v : V) :
    s₂ (dihedralCommonFixedProj s₁ s₂ k h2k v) = dihedralCommonFixedProj s₁ s₂ k h2k v :=
  LinearMap.congr_fun (comp_dihedralCommonFixedProj_right hs₁ hs₂ hrk h2k) v

/-- `dihedralCommonFixedProj` fixes `v` if and only if `s₁ v = v ∧ s₂ v = v`. -/
theorem dihedralCommonFixedProj_apply_eq_self_iff {s₁ s₂ : V →ₗ[R] V}
    (hs₁ : s₁ ∘ₗ s₁ = LinearMap.id) (hs₂ : s₂ ∘ₗ s₂ = LinearMap.id)
    {k : ℕ} (hrk : (s₁ ∘ₗ s₂) ^ k = LinearMap.id) (h2k : IsUnit ((2 * k : ℕ) : R)) (v : V) :
    dihedralCommonFixedProj s₁ s₂ k h2k v = v ↔ s₁ v = v ∧ s₂ v = v := by
  refine ⟨fun hv ↦ ⟨by rw [← hv, apply_dihedralCommonFixedProj_left hs₁ hs₂ hrk h2k v],
    by rw [← hv, apply_dihedralCommonFixedProj_right hs₁ hs₂ hrk h2k v]⟩, fun ⟨hv₁, hv₂⟩ ↦ ?_⟩
  have hpow : ∀ j : ℕ, ((s₁ ∘ₗ s₂) ^ j) v = v := fun j ↦ by
    induction j with
    | zero => simp
    | succ j ih => rw [pow_succ', mul_apply_eq_comp, ih, LinearMap.comp_apply, hv₂, hv₁]
  rw [dihedralCommonFixedProj_apply, show ∑ j ∈ Finset.range k,
      (((s₁ ∘ₗ s₂) ^ j) v + ((s₁ ∘ₗ s₂) ^ j) (s₁ v)) = (2 * k : ℕ) • v from by
    rw [Finset.sum_congr rfl (fun j _ ↦ by rw [hv₁, hpow j]), Finset.sum_const, Finset.card_range,
      ← two_nsmul, ← mul_nsmul, mul_comm]]
  exact inv_mul_two_k_smul h2k v

/-- `dihedralCommonFixedProj` is idempotent under composition. -/
theorem dihedralCommonFixedProj_comp_self {s₁ s₂ : V →ₗ[R] V}
    (hs₁ : s₁ ∘ₗ s₁ = LinearMap.id) (hs₂ : s₂ ∘ₗ s₂ = LinearMap.id)
    {k : ℕ} (hrk : (s₁ ∘ₗ s₂) ^ k = LinearMap.id) (h2k : IsUnit ((2 * k : ℕ) : R)) :
    (dihedralCommonFixedProj s₁ s₂ k h2k).comp (dihedralCommonFixedProj s₁ s₂ k h2k) =
      dihedralCommonFixedProj s₁ s₂ k h2k :=
  LinearMap.ext fun v ↦ (dihedralCommonFixedProj_apply_eq_self_iff hs₁ hs₂ hrk h2k _).mpr
    ⟨apply_dihedralCommonFixedProj_left hs₁ hs₂ hrk h2k v,
      apply_dihedralCommonFixedProj_right hs₁ hs₂ hrk h2k v⟩

/-- `dihedralCommonAntiFixedProj` vanishes on every vector fixed by `s₁` (in particular every
common fixed vector). -/
theorem dihedralCommonAntiFixedProj_apply_eq_zero_of_fixed {s₁ s₂ : V →ₗ[R] V} {k : ℕ}
    (h2k : IsUnit ((2 * k : ℕ) : R)) {v : V} (hv₁ : s₁ v = v) :
    dihedralCommonAntiFixedProj s₁ s₂ k h2k v = 0 := by
  rw [dihedralCommonAntiFixedProj_apply,
    Finset.sum_eq_zero (fun j _ ↦ by rw [hv₁, sub_self]), smul_zero]

/-- `dihedralCommonAntiFixedProj` fixes every common anti-fixed vector
`{v | s₁ v = -v ∧ s₂ v = -v}`. -/
theorem dihedralCommonAntiFixedProj_apply_of_antiFixed {s₁ s₂ : V →ₗ[R] V} {k : ℕ}
    (h2k : IsUnit ((2 * k : ℕ) : R)) {v : V} (hv₁ : s₁ v = -v) (hv₂ : s₂ v = -v) :
    dihedralCommonAntiFixedProj s₁ s₂ k h2k v = v := by
  have hpow : ∀ j : ℕ, ((s₁ ∘ₗ s₂) ^ j) v = v := fun j ↦ by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ', mul_apply_eq_comp, ih, LinearMap.comp_apply, hv₂, map_neg, hv₁, neg_neg]
  rw [dihedralCommonAntiFixedProj_apply, show ∑ j ∈ Finset.range k,
      (((s₁ ∘ₗ s₂) ^ j) v - ((s₁ ∘ₗ s₂) ^ j) (s₁ v)) = (2 * k : ℕ) • v from by
    rw [Finset.sum_congr rfl (fun j _ ↦ by rw [hv₁, map_neg, hpow j, sub_neg_eq_add]),
      Finset.sum_const, Finset.card_range, ← two_nsmul, ← mul_nsmul, mul_comm]]
  exact inv_mul_two_k_smul h2k v

end DihedralProjections

section DihedralSymmetric
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma inner_pow_comp_eq {s₁ s₂ : E →ₗ[ℝ] E} (h₁ : s₁.IsSymmetric) (h₂ : s₂.IsSymmetric)
    (j : ℕ) (u v : E) :
    inner ℝ (((s₁ ∘ₗ s₂) ^ j) u) v = inner ℝ u (((s₂ ∘ₗ s₁) ^ j) v) := by
  induction j generalizing u v with
  | zero => simp
  | succ j ih =>
    rw [pow_succ', pow_succ, mul_apply_eq_comp, mul_apply_eq_comp, LinearMap.comp_apply,
      LinearMap.comp_apply, h₁, h₂, ih]

private lemma inner_dihedral_sums_eq {s₁ s₂ : E →ₗ[ℝ] E}
    (hs₁ : s₁ ∘ₗ s₁ = LinearMap.id) (hs₂ : s₂ ∘ₗ s₂ = LinearMap.id)
    {k : ℕ} (hrk : (s₁ ∘ₗ s₂) ^ k = LinearMap.id)
    (h₁ : s₁.IsSymmetric) (h₂ : s₂.IsSymmetric) (u v : E) :
    (∑ j ∈ Finset.range k, inner ℝ (((s₁ ∘ₗ s₂) ^ j) u) v =
      ∑ j ∈ Finset.range k, inner ℝ u (((s₁ ∘ₗ s₂) ^ j) v)) ∧
    (∑ j ∈ Finset.range k, inner ℝ (((s₁ ∘ₗ s₂) ^ j) (s₁ u)) v =
      ∑ j ∈ Finset.range k, inner ℝ u (((s₁ ∘ₗ s₂) ^ j) (s₁ v))) := by
  constructor
  · rw [Finset.sum_congr rfl (fun j _ ↦ inner_pow_comp_eq h₁ h₂ j u v)]
    change ∑ j ∈ Finset.range k, inner ℝ u (((s₂ * s₁) ^ j) v) =
      ∑ j ∈ Finset.range k, inner ℝ u (((s₁ * s₂) ^ j) v)
    rw [← inner_sum, ← LinearMap.sum_apply, dihedral_sum_rev_eq_sum hs₁ hs₂ hrk,
      LinearMap.sum_apply, inner_sum]
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [inner_pow_comp_eq h₁ h₂ j (s₁ u) v, h₁]; congr 1
    have hshift : ∀ m : ℕ, (s₁ : Module.End ℝ E) * (s₂ * s₁) ^ m = (s₁ * s₂) ^ m * s₁ := fun m ↦ by
      induction m with
      | zero => simp
      | succ m ihm =>
        rw [pow_succ', pow_succ', mul_assoc (s₁ * s₂), ← ihm]; simp only [mul_assoc]
    exact LinearMap.congr_fun (hshift j) v

/-- Over a real inner product space, `dihedralCommonFixedProj` of symmetric involutions is
symmetric (hence orthogonal). -/
theorem dihedralCommonFixedProj_isSymmetric {s₁ s₂ : E →ₗ[ℝ] E}
    (hs₁ : s₁ ∘ₗ s₁ = LinearMap.id) (hs₂ : s₂ ∘ₗ s₂ = LinearMap.id)
    {k : ℕ} (hrk : (s₁ ∘ₗ s₂) ^ k = LinearMap.id) (h2k : IsUnit ((2 * k : ℕ) : ℝ))
    (h₁ : s₁.IsSymmetric) (h₂ : s₂.IsSymmetric) :
    (dihedralCommonFixedProj s₁ s₂ k h2k).IsSymmetric := fun u v ↦ by
  rw [dihedralCommonFixedProj_apply, dihedralCommonFixedProj_apply, inner_smul_left,
    inner_smul_right, starRingEnd_apply, star_trivial]
  congr 1; rw [sum_inner, inner_sum]
  simp_rw [inner_add_left, inner_add_right, Finset.sum_add_distrib]
  have ⟨hsA, hsB⟩ := inner_dihedral_sums_eq hs₁ hs₂ hrk h₁ h₂ u v; rw [hsA, hsB]

/-- Over a real inner product space, `dihedralCommonAntiFixedProj` of symmetric involutions is
also symmetric. -/
theorem dihedralCommonAntiFixedProj_isSymmetric {s₁ s₂ : E →ₗ[ℝ] E}
    (hs₁ : s₁ ∘ₗ s₁ = LinearMap.id) (hs₂ : s₂ ∘ₗ s₂ = LinearMap.id)
    {k : ℕ} (hrk : (s₁ ∘ₗ s₂) ^ k = LinearMap.id) (h2k : IsUnit ((2 * k : ℕ) : ℝ))
    (h₁ : s₁.IsSymmetric) (h₂ : s₂.IsSymmetric) :
    (dihedralCommonAntiFixedProj s₁ s₂ k h2k).IsSymmetric := fun u v ↦ by
  rw [dihedralCommonAntiFixedProj_apply, dihedralCommonAntiFixedProj_apply, inner_smul_left,
    inner_smul_right, starRingEnd_apply, star_trivial]
  congr 1; rw [sum_inner, inner_sum]
  simp_rw [inner_sub_left, inner_sub_right, Finset.sum_sub_distrib]
  have ⟨hsA, hsB⟩ := inner_dihedral_sums_eq hs₁ hs₂ hrk h₁ h₂ u v; rw [hsA, hsB]

end DihedralSymmetric
end LinearMap

/-! ### 4. Real Jacobi eigenspaces, periodic 2nd-order ODEs, and rank-1 coroot periods -/

namespace LieEquiv
section JacobiEigenspaces
variable {L : Type*} [LieRing L] [LieAlgebra ℝ L]

/-- Real Jacobi eigenspace `{x ∈ σ.antiFixedSubmodule | ⁅ξ, ⁅ξ, x⁆⁆ = -(c^2) • x}`. -/
def jacobiEigenspace (σ : L ≃ₗ⁅ℝ⁆ L) (ξ : L) (c : ℝ) : Submodule ℝ L where
  carrier := { x : L | x ∈ σ.antiFixedSubmodule ∧ ⁅ξ, ⁅ξ, x⁆⁆ = -(c ^ 2) • x }
  zero_mem' := ⟨Submodule.zero_mem _, by simp⟩
  add_mem' {x y} hx hy := ⟨Submodule.add_mem _ hx.1 hy.1, by
    simp only [Set.mem_ofPred_eq] at hx hy ⊢; rw [lie_add, lie_add, hx.2, hy.2, smul_add]⟩
  smul_mem' r {x} hx := ⟨Submodule.smul_mem _ r hx.1, by
    simp only [Set.mem_ofPred_eq] at hx ⊢; rw [lie_smul, lie_smul, hx.2, smul_comm]⟩

theorem jacobiEigenspace_def (σ : L ≃ₗ⁅ℝ⁆ L) (ξ : L) (c : ℝ) :
    (jacobiEigenspace σ ξ c : Set L) =
      { x : L | x ∈ σ.antiFixedSubmodule ∧ ⁅ξ, ⁅ξ, x⁆⁆ = -(c ^ 2) • x } := rfl

@[simp, grind =] theorem mem_jacobiEigenspace_iff {σ : L ≃ₗ⁅ℝ⁆ L} {ξ : L} {c : ℝ} {x : L} :
    x ∈ jacobiEigenspace σ ξ c ↔ x ∈ σ.antiFixedSubmodule ∧ ⁅ξ, ⁅ξ, x⁆⁆ = -(c ^ 2) • x := Iff.rfl

@[simp] theorem jacobiEigenspace_neg (σ : L ≃ₗ⁅ℝ⁆ L) (ξ : L) (c : ℝ) :
    jacobiEigenspace σ ξ (-c) = jacobiEigenspace σ ξ c := by ext x; simp

/-- Companion Jacobi eigenspace `{x ∈ σ.toLieHom.fixedSubalgebra | ⁅ξ, ⁅ξ, x⁆⁆ = -(c^2) • x}`. -/
def fixedJacobiEigenspace (σ : L ≃ₗ⁅ℝ⁆ L) (ξ : L) (c : ℝ) : Submodule ℝ L where
  carrier := { x : L | x ∈ σ.toLieHom.fixedSubalgebra ∧ ⁅ξ, ⁅ξ, x⁆⁆ = -(c ^ 2) • x }
  zero_mem' := ⟨Submodule.zero_mem _, by simp⟩
  add_mem' {x y} hx hy := ⟨Submodule.add_mem _ hx.1 hy.1, by
    simp only [Set.mem_ofPred_eq] at hx hy ⊢; rw [lie_add, lie_add, hx.2, hy.2, smul_add]⟩
  smul_mem' r {x} hx := ⟨Submodule.smul_mem _ r hx.1, by
    simp only [Set.mem_ofPred_eq] at hx ⊢; rw [lie_smul, lie_smul, hx.2, smul_comm]⟩

theorem fixedJacobiEigenspace_def (σ : L ≃ₗ⁅ℝ⁆ L) (ξ : L) (c : ℝ) :
    (fixedJacobiEigenspace σ ξ c : Set L) =
      { x : L | x ∈ σ.toLieHom.fixedSubalgebra ∧ ⁅ξ, ⁅ξ, x⁆⁆ = -(c ^ 2) • x } := rfl

@[simp, grind =] theorem mem_fixedJacobiEigenspace_iff {σ : L ≃ₗ⁅ℝ⁆ L} {ξ : L} {c : ℝ} {x : L} :
    x ∈ fixedJacobiEigenspace σ ξ c ↔
      x ∈ σ.toLieHom.fixedSubalgebra ∧ ⁅ξ, ⁅ξ, x⁆⁆ = -(c ^ 2) • x := Iff.rfl

@[simp] theorem fixedJacobiEigenspace_neg (σ : L ≃ₗ⁅ℝ⁆ L) (ξ : L) (c : ℝ) :
    fixedJacobiEigenspace σ ξ (-c) = fixedJacobiEigenspace σ ξ c := by ext x; simp

/-- Linear isomorphism `x ↦ c⁻¹ • ⁅ξ, x⁆` from `jacobiEigenspace σ ξ c` onto
`fixedJacobiEigenspace σ ξ c` for `ξ ∈ σ.antiFixedSubmodule` and `c ≠ 0`. -/
noncomputable def jacobiEigenspaceEquiv {σ : L ≃ₗ⁅ℝ⁆ L} {ξ : L} (hξ : ξ ∈ σ.antiFixedSubmodule)
    {c : ℝ} (hc : c ≠ 0) :
    jacobiEigenspace σ ξ c ≃ₗ[ℝ] fixedJacobiEigenspace σ ξ c where
  toFun x := ⟨c⁻¹ • ⁅ξ, (x : L)⁆,
    Submodule.smul_mem _ _ (lie_mem_fixedSubalgebra_of_mem_antiFixedSubmodule hξ x.2.1), by
      rw [lie_smul, lie_smul, x.2.2, lie_smul, smul_comm]⟩
  invFun y := ⟨-(c⁻¹) • ⁅ξ, (y : L)⁆,
    Submodule.smul_mem _ _ (by
      rw [← lie_skew]
      exact Submodule.neg_mem _ (lie_mem_antiFixedSubmodule_of_mem_fixedSubalgebra y.2.1 hξ)), by
      rw [lie_smul, lie_smul, y.2.2, lie_smul, smul_comm]⟩
  map_add' x₁ x₂ := Subtype.ext <| by simp only [Submodule.coe_add, lie_add, smul_add]
  map_smul' r x := Subtype.ext <| by
    simp only [SetLike.val_smul, lie_smul, RingHom.id_apply]; exact smul_comm c⁻¹ r _
  left_inv x := Subtype.ext <| by
    change -(c⁻¹) • ⁅ξ, c⁻¹ • ⁅ξ, (x : L)⁆⁆ = (x : L)
    rw [lie_smul, x.2.2, smul_smul, smul_smul, show -(c⁻¹) * c⁻¹ * -(c ^ 2) = 1 by field_simp [hc],
      one_smul]
  right_inv y := Subtype.ext <| by
    change c⁻¹ • ⁅ξ, -(c⁻¹) • ⁅ξ, (y : L)⁆⁆ = (y : L)
    rw [lie_smul, y.2.2, smul_smul, smul_smul, show c⁻¹ * -(c⁻¹) * -(c ^ 2) = 1 by field_simp [hc],
      one_smul]

@[simp, grind =] theorem coe_jacobiEigenspaceEquiv_apply {σ : L ≃ₗ⁅ℝ⁆ L} {ξ : L}
    (hξ : ξ ∈ σ.antiFixedSubmodule) {c : ℝ} (hc : c ≠ 0) (x : jacobiEigenspace σ ξ c) :
    (jacobiEigenspaceEquiv hξ hc x : L) = c⁻¹ • ⁅ξ, (x : L)⁆ := rfl

@[simp, grind =] theorem coe_jacobiEigenspaceEquiv_symm_apply {σ : L ≃ₗ⁅ℝ⁆ L} {ξ : L}
    (hξ : ξ ∈ σ.antiFixedSubmodule) {c : ℝ} (hc : c ≠ 0) (y : fixedJacobiEigenspace σ ξ c) :
    ((jacobiEigenspaceEquiv hξ hc).symm y : L) = -(c⁻¹) • ⁅ξ, (y : L)⁆ := rfl

/-- Dimension equality `finrank (fixedJacobiEigenspace σ ξ c) = finrank (jacobiEigenspace σ ξ c)`
for `ξ ∈ σ.antiFixedSubmodule` and `c ≠ 0`. -/
theorem finrank_fixedJacobiEigenspace_eq {σ : L ≃ₗ⁅ℝ⁆ L} {ξ : L} (hξ : ξ ∈ σ.antiFixedSubmodule)
    {c : ℝ} (hc : c ≠ 0) :
    Module.finrank ℝ (fixedJacobiEigenspace σ ξ c) = Module.finrank ℝ (jacobiEigenspace σ ξ c) :=
  (jacobiEigenspaceEquiv hξ hc).symm.finrank_eq

/-- Rotation bracket identities for `x ∈ jacobiEigenspace σ ξ c` (`c ≠ 0`): setting
`T = c⁻¹ • ⁅ξ, x⁆`, we have `⁅ξ, x⁆ = c • T` and `⁅ξ, T⁆ = (-c) • x`. -/
theorem jacobiEigenspace_rotation_pair {σ : L ≃ₗ⁅ℝ⁆ L} {ξ x : L} {c : ℝ}
    (hx : x ∈ jacobiEigenspace σ ξ c) (hc : c ≠ 0) :
    ⁅ξ, x⁆ = c • (c⁻¹ • ⁅ξ, x⁆) ∧ ⁅ξ, c⁻¹ • ⁅ξ, x⁆⁆ = (-c) • x :=
  ⟨by rw [smul_smul, mul_inv_cancel₀ hc, one_smul],
   by rw [lie_smul, hx.2, smul_smul, show c⁻¹ * -(c ^ 2) = -c by field_simp [hc]]⟩

/-- **Normal-circle rotation characterization**: for nonzero `x ∈ jacobiEigenspace σ ξ c` with
`ξ ∈ σ.antiFixedSubmodule` and `c ≠ 0`, `cos (c * t) • x + sin (c * t) • (c⁻¹ • ⁅ξ, x⁆)` lies in
`σ.antiFixedSubmodule` iff `c * t ∈ π ℤ`. -/
theorem cos_smul_add_sin_smul_mem_antiFixedSubmodule_iff {σ : L ≃ₗ⁅ℝ⁆ L} {ξ x : L}
    (hξ : ξ ∈ σ.antiFixedSubmodule) {c : ℝ} (hc : c ≠ 0)
    (hx : x ∈ jacobiEigenspace σ ξ c) (hx0 : x ≠ 0) (t : ℝ) :
    Real.cos (c * t) • x + Real.sin (c * t) • (c⁻¹ • ⁅ξ, x⁆) ∈ σ.antiFixedSubmodule ↔
      ∃ n : ℤ, c * t = n * Real.pi := by
  set T : L := c⁻¹ • ⁅ξ, x⁆ with hTdef
  have hTfix : σ T = T := LieHom.mem_fixedSubalgebra.mp
    (Submodule.smul_mem _ _ (lie_mem_fixedSubalgebra_of_mem_antiFixedSubmodule hξ hx.1))
  have hTne : T ≠ 0 := fun hT0 ↦ hx0 <| (smul_eq_zero.mp (by
    rw [← (jacobiEigenspace_rotation_pair hx hc).2, ← hTdef, hT0, lie_zero])).resolve_left
    (neg_ne_zero.mpr hc)
  rw [mem_antiFixedSubmodule_iff, map_add, map_smul, map_smul,
    mem_antiFixedSubmodule_iff.mp hx.1, hTfix, smul_neg, neg_add]
  refine ⟨fun h ↦ ?_, fun ⟨n, hn⟩ ↦ by simp [Real.sin_eq_zero_iff.mpr ⟨n, hn.symm⟩]⟩
  have hsub : Real.sin (c * t) • T = -(Real.sin (c * t) • T) := add_left_cancel h
  have h2 : (2 * Real.sin (c * t)) • T = 0 := by
    rw [mul_smul, two_smul]; nth_rw 2 [hsub]; exact add_neg_cancel _
  rcases Real.sin_eq_zero_iff.mp (by linarith [(smul_eq_zero.mp h2).resolve_right hTne]) with
    ⟨n, hn⟩
  exact ⟨n, hn.symm⟩

/-- Unique positive integer multiple of `π` when `c > 0`, `t > 0`, and the rotated vector re-enters
`σ.antiFixedSubmodule`. -/
theorem existsUnique_pos_nat_mul_pi_of_cos_sin_mem {σ : L ≃ₗ⁅ℝ⁆ L} {ξ x : L}
    (hξ : ξ ∈ σ.antiFixedSubmodule) {c t : ℝ} (hc : 0 < c) (ht : 0 < t)
    (hx : x ∈ jacobiEigenspace σ ξ c) (hx0 : x ≠ 0)
    (hmem : Real.cos (c * t) • x + Real.sin (c * t) • (c⁻¹ • ⁅ξ, x⁆) ∈ σ.antiFixedSubmodule) :
    ∃! l : ℕ, 0 < l ∧ c * t = (l : ℝ) * Real.pi := by
  rcases (cos_smul_add_sin_smul_mem_antiFixedSubmodule_iff hξ hc.ne' hx hx0 t).mp hmem with ⟨n, hn⟩
  have hn_pos : (0 : ℤ) < n := Int.cast_pos.mp
    (pos_of_mul_pos_left (hn ▸ mul_pos hc ht) Real.pi_pos.le)
  have hcast : ((n.toNat : ℕ) : ℝ) = (n : ℝ) := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg hn_pos.le]
  exact ⟨n.toNat, ⟨by omega, by rw [hcast, hn]⟩, fun m ⟨_, hm⟩ ↦
    Nat.cast_injective (mul_right_cancel₀ Real.pi_ne_zero (by rw [hcast, ← hn, hm]))⟩

end JacobiEigenspaces
end LieEquiv

section PeriodicODEAndPeriods

/-- **Global periodicity of second-order linear ODEs (Jacobi field periodicity)**:
if `R : ℝ → (E →L[ℝ] E)` is uniformly bounded and `l`-periodic, and `(J, J')` solves
`J' = v`, `v' = -R(t)(J(t))` on `ℝ` with `J l = J 0` and `J' l = J' 0`, then `J` and `J'` are
globally `l`-periodic on `ℝ`. -/
theorem periodic_of_hasDerivAt_secondOrder_linear {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {R : ℝ → (E →L[ℝ] E)} {J J' : ℝ → E} {l : ℝ}
    (hR_bdd : ∃ C : ℝ, ∀ t : ℝ, ‖R t‖ ≤ C) (hR_per : ∀ t : ℝ, R (t + l) = R t)
    (hJ : ∀ t : ℝ, HasDerivAt J (J' t) t) (hJ' : ∀ t : ℝ, HasDerivAt J' (-(R t (J t))) t)
    (hJ0 : J l = J 0) (hJ'0 : J' l = J' 0) :
    (∀ t : ℝ, J (t + l) = J t) ∧ (∀ t : ℝ, J' (t + l) = J' t) := by
  rcases hR_bdd with ⟨C, hC⟩
  let K : NNReal := max 1 (Real.toNNReal C)
  let F : ℝ → E × E → E × E := fun t p ↦ (p.2, -(R t p.1))
  have hLip : ∀ t : ℝ, LipschitzOnWith K (F t) Set.univ := fun t ↦ by
    rw [lipschitzOnWith_univ]; refine LipschitzWith.of_dist_le_mul fun p q ↦ ?_
    rw [Prod.dist_eq, dist_eq_norm, dist_eq_norm, Prod.dist_eq]; refine max_le ?_ ?_
    · have hK1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast le_max_left (1 : NNReal) _
      nlinarith [le_max_right (dist p.1 q.1) (dist p.2 q.2), dist_nonneg (x := p.2) (y := q.2),
        dist_eq_norm p.2 q.2]
    · have hRtK : ‖R t‖ ≤ (K : ℝ) :=
        (hC t).trans ((Real.le_coe_toNNReal C).trans
          (by exact_mod_cast le_max_right (1 : NNReal) _))
      calc ‖-(R t p.1) - -(R t q.1)‖ = ‖R t (q.1 - p.1)‖ := by rw [neg_sub_neg, ← map_sub]
        _ ≤ ‖R t‖ * dist p.1 q.1 := by
          simpa [norm_sub_rev, dist_eq_norm] using ContinuousLinearMap.le_opNorm (R t) (q.1 - p.1)
        _ ≤ (K : ℝ) * max (dist p.1 q.1) (dist p.2 q.2) :=
          mul_le_mul hRtK (le_max_left _ _) dist_nonneg (NNReal.coe_nonneg K)
  let f : ℝ → E × E := fun t ↦ (J t, J' t)
  let g : ℝ → E × E := fun t ↦ (J (t + l), J' (t + l))
  have hg : ∀ t : ℝ, HasDerivAt g (F t (g t)) t ∧ g t ∈ (Set.univ : Set (E × E)) := fun t ↦ by
    have hg1 : HasDerivAt (fun s ↦ J (s + l)) (J' (t + l)) t := (hJ (t + l)).comp_add_const t l
    have hg2 : HasDerivAt (fun s ↦ J' (s + l)) (-(R t (J (t + l)))) t := by
      simpa [hR_per t] using (hJ' (t + l)).comp_add_const t l
    exact ⟨hg1.prodMk hg2, trivial⟩
  have hfg : f = g := ODE_solution_unique_univ (t₀ := 0) hLip
    (fun t ↦ ⟨(hJ t).prodMk (hJ' t), trivial⟩) hg
    (Prod.ext (by simp [f, g, hJ0]) (by simp [f, g, hJ'0]))
  exact ⟨fun t ↦ (congrArg Prod.fst (congrFun hfg t)).symm,
    fun t ↦ (congrArg Prod.snd (congrFun hfg t)).symm⟩

/-- Corollary of `periodic_of_hasDerivAt_secondOrder_linear` for continuous `l`-periodic `R`
(`l ≠ 0`). -/
theorem periodic_of_hasDerivAt_secondOrder_linear_continuous {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {R : ℝ → (E →L[ℝ] E)} {J J' : ℝ → E} {l : ℝ}
    (hl : l ≠ 0) (hR_cont : Continuous R) (hR_per : ∀ t : ℝ, R (t + l) = R t)
    (hJ : ∀ t : ℝ, HasDerivAt J (J' t) t) (hJ' : ∀ t : ℝ, HasDerivAt J' (-(R t (J t))) t)
    (hJ0 : J l = J 0) (hJ'0 : J' l = J' 0) :
    (∀ t : ℝ, J (t + l) = J t) ∧ (∀ t : ℝ, J' (t + l) = J' t) := by
  have hper_nat : ∀ (n : ℕ) (t : ℝ), R (t + n * l) = R t := fun n ↦ by
    induction n with
    | zero => intro t; simp
    | succ k ih => intro t; rw [Nat.cast_succ, add_mul, one_mul, ← add_assoc, hR_per, ih]
  have hper_z : ∀ (n : ℤ) (t : ℝ), R (t + n * l) = R t := fun n t ↦ by
    rcases Int.eq_nat_or_neg n with ⟨m, rfl | rfl⟩
    · simpa using hper_nat m t
    · have h := hper_nat m (t + (-m : ℤ) * l)
      rw [show t + (-m : ℤ) * l + m * l = t by push_cast; ring] at h; exact h.symm
  obtain ⟨t₀, _, ht₀⟩ := isCompact_Icc.exists_isMaxOn ⟨0, le_refl 0, abs_nonneg l⟩
    hR_cont.norm.continuousOn
  refine periodic_of_hasDerivAt_secondOrder_linear ⟨‖R t₀‖, fun t ↦ ?_⟩ hR_per hJ hJ' hJ0 hJ'0
  have hl_pos : 0 < |l| := abs_pos.mpr hl
  let q : ℤ := ⌊t / |l|⌋; let s : ℝ := t - q * |l|
  have hRs : R t = R s := by
    rcases le_or_gt 0 l with hl0 | hl0
    · rw [show t = s + q * l by simp [s, abs_of_nonneg hl0], hper_z q s]
    · rw [show t = s + (-q : ℤ) * l by simp [s, abs_of_neg hl0], hper_z (-q) s]
  rw [hRs]
  exact ht₀ ⟨by linarith [(le_div_iff₀ hl_pos).mp (Int.floor_le (t / |l|))],
    by linarith [(div_lt_iff₀ hl_pos).mp (Int.lt_floor_add_one (t / |l|))]⟩

/-- **Einstein-trace eigenvalue formula**: `μξ = √(κ / (m1 + 4 * m2))`. -/
theorem einstein_trace_eigenvalue {κ μξ : ℝ} {m1 m2 : ℕ} (hκ : 0 < κ) (hμ : 0 < μξ)
    (hκ_eq : κ = (m1 + 4 * m2 : ℝ) * μξ ^ 2) :
    μξ = Real.sqrt (κ / (m1 + 4 * m2 : ℝ)) := by
  have hm_pos : (0 : ℝ) < (m1 + 4 * m2 : ℝ) := by nlinarith [sq_pos_of_pos hμ]
  rw [hκ_eq, mul_div_cancel_left₀ _ hm_pos.ne', Real.sqrt_sq hμ.le]

/-- **Einstein-trace normal-circle length formula**: `l = π * lμ * √((m1 + 4 * m2) / κ)`. -/
theorem einstein_trace_period_length {κ μξ l : ℝ} {lμ m1 m2 : ℕ} (hκ : 0 < κ) (hμ : 0 < μξ)
    (hκ_eq : κ = (m1 + 4 * m2 : ℝ) * μξ ^ 2) (hperiod : μξ * l = Real.pi * (lμ : ℝ)) :
    l = Real.pi * (lμ : ℝ) * Real.sqrt ((m1 + 4 * m2 : ℝ) / κ) := by
  have hl_eq : l = Real.pi * (lμ : ℝ) / μξ := by rw [← hperiod, mul_div_cancel_left₀ _ hμ.ne']
  rw [hl_eq, einstein_trace_eigenvalue hκ hμ hκ_eq, div_eq_mul_inv, ← Real.sqrt_inv, inv_div]

/-- **Rank-1 `A₁` coroot lattice period**: least positive `t` with `μξ * t ∈ 2π ℤ` is `2π / μξ`. -/
theorem isLeast_rankOne_A1_period {μξ : ℝ} (hμ : 0 < μξ) :
    IsLeast { t : ℝ | 0 < t ∧ ∃ q : ℤ, μξ * t = 2 * Real.pi * (q : ℝ) } (2 * Real.pi / μξ) ∧
      μξ * (2 * Real.pi / μξ) = 2 * Real.pi := by
  have hmul : μξ * (2 * Real.pi / μξ) = 2 * Real.pi := mul_div_cancel₀ _ hμ.ne'
  refine ⟨⟨⟨by positivity, ⟨1, by simp [hmul]⟩⟩, fun t ⟨ht, q, hq⟩ ↦ ?_⟩, hmul⟩
  have hq_pos : (0 : ℤ) < q := Int.cast_pos.mp
    (pos_of_mul_pos_right (hq ▸ mul_pos hμ ht) (by positivity))
  have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (show (1 : ℤ) ≤ q by omega)
  rw [div_le_iff₀ hμ, mul_comm]; nlinarith [Real.pi_pos]

/-- **Rank-1 `BC₁` coroot lattice identity**: `{t | ∃ q₁ q₂, μξ t = π(2q₁ + q₂)}` equals
`{t | μξ t ∈ π ℤ}`. -/
theorem rankOne_BC1_lattice_eq (μξ : ℝ) :
    { t : ℝ | ∃ q₁ q₂ : ℤ, μξ * t = Real.pi * (2 * (q₁ : ℝ) + (q₂ : ℝ)) } =
      { t : ℝ | ∃ q : ℤ, μξ * t = Real.pi * (q : ℝ) } := by
  ext t
  exact ⟨fun ⟨q₁, q₂, h⟩ ↦ ⟨2 * q₁ + q₂, by push_cast; exact h⟩, fun ⟨q, h⟩ ↦ ⟨0, q, by simp [h]⟩⟩

/-- **Rank-1 `BC₁` coroot lattice period**: least positive `t` is `π / μξ` (`l_μ = 1`,
`l_{2μ} = 2`). -/
theorem isLeast_rankOne_BC1_period {μξ : ℝ} (hμ : 0 < μξ) :
    IsLeast { t : ℝ | 0 < t ∧ ∃ q₁ q₂ : ℤ, μξ * t = Real.pi * (2 * (q₁ : ℝ) + (q₂ : ℝ)) }
        (Real.pi / μξ) ∧
      μξ * (Real.pi / μξ) = Real.pi ∧ 2 * μξ * (Real.pi / μξ) = 2 * Real.pi := by
  have hmul : μξ * (Real.pi / μξ) = Real.pi := mul_div_cancel₀ _ hμ.ne'
  refine ⟨⟨⟨by positivity, ⟨0, 1, by simp [hmul]⟩⟩, fun t ⟨ht, q₁, q₂, hq⟩ ↦ ?_⟩,
    hmul, by rw [mul_assoc, hmul]⟩
  have hq' : μξ * t = Real.pi * ((2 * q₁ + q₂ : ℤ) : ℝ) := by push_cast; exact hq
  have hq_pos : (0 : ℤ) < 2 * q₁ + q₂ := Int.cast_pos.mp
    (pos_of_mul_pos_right (hq' ▸ mul_pos hμ ht) Real.pi_pos.le)
  have hq1 : (1 : ℝ) ≤ (2 * (q₁ : ℝ) + (q₂ : ℝ)) := by
    exact_mod_cast (show (1 : ℤ) ≤ 2 * q₁ + q₂ by omega)
  rw [div_le_iff₀ hμ, mul_comm]; nlinarith [Real.pi_pos]

end PeriodicODEAndPeriods

/-! ### 5. Complexified Lie algebra root spaces and triad eigenspaces -/

namespace LieAlgebra
section ComplexRootSpaces
variable {L : Type*} [LieRing L] [LieAlgebra ℝ L]

/-- Complex conjugation `TauCeti.tmulConj L` preserves the Lie bracket on `ℂ ⊗[ℝ] L`. -/
private theorem tmulConj_lie (u v : ℂ ⊗[ℝ] L) :
    TauCeti.tmulConj L ⁅u, v⁆ = ⁅TauCeti.tmulConj L u, TauCeti.tmulConj L v⁆ := by
  induction u with
  | tmul a x =>
    induction v with
    | tmul b y =>
      rw [LieAlgebra.ExtendScalars.bracket_tmul, TauCeti.tmulConj_tmul, TauCeti.tmulConj_tmul,
        TauCeti.tmulConj_tmul, LieAlgebra.ExtendScalars.bracket_tmul, map_mul]
    | add v₁ v₂ h₁ h₂ => rw [lie_add, map_add, map_add, lie_add, h₁, h₂]
  | add u₁ u₂ h₁ h₂ => rw [add_lie, map_add, map_add, add_lie, h₁, h₂]

/-- The complex root space `{X ∈ ℂ ⊗[ℝ] L | ⁅1 ⊗ₜ ξ, X⁆ = (i · r) • X}`. -/
def complexRootSpace (ξ : L) (r : ℝ) : Submodule ℂ (ℂ ⊗[ℝ] L) where
  carrier := { X : ℂ ⊗[ℝ] L | ⁅(1 : ℂ) ⊗ₜ[ℝ] ξ, X⁆ = (Complex.I * (r : ℂ)) • X }
  zero_mem' := by simp
  add_mem' {X Y} hX hY := by
    simp only [Set.mem_ofPred_eq] at hX hY ⊢; rw [lie_add, hX, hY, smul_add]
  smul_mem' c {X} hX := by
    simp only [Set.mem_ofPred_eq] at hX ⊢; rw [lie_smul, hX, smul_comm]

theorem complexRootSpace_def (ξ : L) (r : ℝ) :
    (complexRootSpace ξ r : Set (ℂ ⊗[ℝ] L)) =
      { X : ℂ ⊗[ℝ] L | ⁅(1 : ℂ) ⊗ₜ[ℝ] ξ, X⁆ = (Complex.I * (r : ℂ)) • X } := rfl

@[simp, grind =] theorem mem_complexRootSpace_iff {ξ : L} {r : ℝ} {X : ℂ ⊗[ℝ] L} :
    X ∈ complexRootSpace ξ r ↔ ⁅(1 : ℂ) ⊗ₜ[ℝ] ξ, X⁆ = (Complex.I * (r : ℂ)) • X := Iff.rfl

/-- Conjugation maps `complexRootSpace ξ r` bijectively onto `complexRootSpace ξ (-r)`. -/
theorem tmulConj_mem_complexRootSpace_iff {ξ : L} {r : ℝ} {X : ℂ ⊗[ℝ] L} :
    TauCeti.tmulConj L X ∈ complexRootSpace ξ (-r) ↔ X ∈ complexRootSpace ξ r := by
  have hdir : ∀ (s : ℝ) (Y : ℂ ⊗[ℝ] L),
      Y ∈ complexRootSpace ξ s → TauCeti.tmulConj L Y ∈ complexRootSpace ξ (-s) := fun s Y hY ↦ by
    rw [mem_complexRootSpace_iff] at hY ⊢
    have h1 : TauCeti.tmulConj L ((1 : ℂ) ⊗ₜ[ℝ] ξ) = (1 : ℂ) ⊗ₜ[ℝ] ξ := by simp
    calc ⁅(1 : ℂ) ⊗ₜ[ℝ] ξ, TauCeti.tmulConj L Y⁆
        = ⁅TauCeti.tmulConj L ((1 : ℂ) ⊗ₜ[ℝ] ξ), TauCeti.tmulConj L Y⁆ := by rw [h1]
      _ = TauCeti.tmulConj L ⁅(1 : ℂ) ⊗ₜ[ℝ] ξ, Y⁆ := (tmulConj_lie _ _).symm
      _ = (starRingEnd ℂ (Complex.I * (s : ℂ))) • TauCeti.tmulConj L Y := by rw [hY, map_smulₛₗ]
      _ = (Complex.I * ((-s : ℝ) : ℂ)) • TauCeti.tmulConj L Y := by congr 1; simp [mul_comm]
  exact ⟨fun h ↦ by simpa [TauCeti.tmulConj_tmulConj] using hdir (-r) (TauCeti.tmulConj L X) h,
    hdir r X⟩

/-- Set-image form of conjugation symmetry on `complexRootSpace`. -/
theorem tmulConj_image_complexRootSpace (ξ : L) (r : ℝ) :
    TauCeti.tmulConj L '' (complexRootSpace ξ r : Set (ℂ ⊗[ℝ] L)) =
      (complexRootSpace ξ (-r) : Set (ℂ ⊗[ℝ] L)) := by
  ext Y
  exact ⟨fun ⟨X, hX, hYX⟩ ↦ hYX ▸ tmulConj_mem_complexRootSpace_iff.mpr hX,
    fun hY ↦ ⟨TauCeti.tmulConj L Y,
      tmulConj_mem_complexRootSpace_iff.mp (by simpa [TauCeti.tmulConj_tmulConj] using hY),
      TauCeti.tmulConj_tmulConj L Y⟩⟩

end ComplexRootSpaces
end LieAlgebra

namespace LieEquiv
section ComplexTriadRootSpaces
variable {L : Type*} [LieRing L] [LieAlgebra ℝ L]

/-- Complex conjugation commutes with `σ.baseChange ℂ`. -/
theorem tmulConj_baseChange (σ : L ≃ₗ⁅ℝ⁆ L) (X : ℂ ⊗[ℝ] L) :
    TauCeti.tmulConj L (σ.baseChange ℂ X) = σ.baseChange ℂ (TauCeti.tmulConj L X) := by
  induction X with
  | tmul c x => simp
  | add u v hu hv => rw [map_add, map_add, map_add, map_add, hu, hv]

/-- For `ξ ∈ σ.antiFixedSubmodule`, `σ.baseChange ℂ` sends `complexRootSpace ξ r` onto
`complexRootSpace ξ (-r)`. -/
theorem baseChange_mem_complexRootSpace_iff {σ : L ≃ₗ⁅ℝ⁆ L} {ξ : L}
    (hξ : ξ ∈ σ.antiFixedSubmodule) {r : ℝ} {X : ℂ ⊗[ℝ] L} :
    σ.baseChange ℂ X ∈ LieAlgebra.complexRootSpace ξ (-r) ↔
      X ∈ LieAlgebra.complexRootSpace ξ r := by
  have hdir : ∀ (τ : L ≃ₗ⁅ℝ⁆ L) (s : ℝ) (Y : ℂ ⊗[ℝ] L),
      ξ ∈ τ.antiFixedSubmodule → Y ∈ LieAlgebra.complexRootSpace ξ s →
        τ.baseChange ℂ Y ∈ LieAlgebra.complexRootSpace ξ (-s) := fun τ s Y hτξ hY ↦ by
    rw [LieAlgebra.mem_complexRootSpace_iff] at hY ⊢
    have hξ' : τ.baseChange ℂ ((1 : ℂ) ⊗ₜ[ℝ] ξ) = -((1 : ℂ) ⊗ₜ[ℝ] ξ) := by
      rw [baseChange_tmul, mem_antiFixedSubmodule_iff.mp hτξ, TensorProduct.tmul_neg]
    calc ⁅(1 : ℂ) ⊗ₜ[ℝ] ξ, τ.baseChange ℂ Y⁆
        = -(τ.baseChange ℂ ⁅(1 : ℂ) ⊗ₜ[ℝ] ξ, Y⁆) := by
          rw [(τ.baseChange ℂ).map_lie, hξ', neg_lie, neg_neg]
      _ = (Complex.I * ((-s : ℝ) : ℂ)) • τ.baseChange ℂ Y := by
          rw [hY, map_smul, ← neg_smul]; congr 1; simp
  have hξsymm : ξ ∈ σ.symm.antiFixedSubmodule := σ.toLinearEquiv.injective (by
    change σ (σ.symm ξ) = σ (-ξ)
    rw [apply_symm_apply, map_neg, mem_antiFixedSubmodule_iff.mp hξ, neg_neg])
  exact ⟨fun h ↦ by simpa [← baseChange_symm] using hdir σ.symm (-r) (σ.baseChange ℂ X) hξsymm h,
    hdir σ r X hξ⟩

/-- Submodule-image form of `baseChange_mem_complexRootSpace_iff`. -/
theorem map_baseChange_complexRootSpace {σ : L ≃ₗ⁅ℝ⁆ L} {ξ : L}
    (hξ : ξ ∈ σ.antiFixedSubmodule) (r : ℝ) :
    (LieAlgebra.complexRootSpace ξ r).map (σ.baseChange ℂ).toLinearMap =
      LieAlgebra.complexRootSpace ξ (-r) := by
  ext Y; rw [Submodule.mem_map]
  exact ⟨fun ⟨X, hX, hYX⟩ ↦ hYX ▸ (baseChange_mem_complexRootSpace_iff hξ).mpr hX,
    fun hY ↦ ⟨(σ.baseChange ℂ).symm Y,
      (baseChange_mem_complexRootSpace_iff hξ).mp (by
        rw [(σ.baseChange ℂ).apply_symm_apply]; exact hY),
      (σ.baseChange ℂ).apply_symm_apply Y⟩⟩

/-- Complex triad root space `{X ∈ complexRootSpace ξ r | (σ₁ℂ ∘ σ₂ℂ) X = ε • X}`. -/
def complexTriadRootSpace (σ₁ σ₂ : L ≃ₗ⁅ℝ⁆ L) (ξ : L) (r : ℝ) (ε : ℂ) :
    Submodule ℂ (ℂ ⊗[ℝ] L) where
  carrier := { X : ℂ ⊗[ℝ] L |
    X ∈ LieAlgebra.complexRootSpace ξ r ∧ (σ₁.baseChange ℂ) ((σ₂.baseChange ℂ) X) = ε • X }
  zero_mem' := ⟨Submodule.zero_mem _, by simp⟩
  add_mem' {X Y} hX hY := ⟨Submodule.add_mem _ hX.1 hY.1, by
    simp only [Set.mem_ofPred_eq] at hX hY ⊢; rw [map_add, map_add, hX.2, hY.2, smul_add]⟩
  smul_mem' c {X} hX := ⟨Submodule.smul_mem _ c hX.1, by
    simp only [Set.mem_ofPred_eq] at hX ⊢; rw [map_smul, map_smul, hX.2, smul_comm]⟩

theorem complexTriadRootSpace_def (σ₁ σ₂ : L ≃ₗ⁅ℝ⁆ L) (ξ : L) (r : ℝ) (ε : ℂ) :
    (complexTriadRootSpace σ₁ σ₂ ξ r ε : Set (ℂ ⊗[ℝ] L)) =
      { X : ℂ ⊗[ℝ] L |
        X ∈ LieAlgebra.complexRootSpace ξ r ∧ (σ₁.baseChange ℂ) ((σ₂.baseChange ℂ) X) = ε • X } :=
  rfl

@[simp, grind =] theorem mem_complexTriadRootSpace_iff {σ₁ σ₂ : L ≃ₗ⁅ℝ⁆ L} {ξ : L} {r : ℝ}
    {ε : ℂ} {X : ℂ ⊗[ℝ] L} :
    X ∈ complexTriadRootSpace σ₁ σ₂ ξ r ε ↔
      X ∈ LieAlgebra.complexRootSpace ξ r ∧ (σ₁.baseChange ℂ) ((σ₂.baseChange ℂ) X) = ε • X :=
  Iff.rfl

private lemma baseChange_isInvolutive {σ : L ≃ₗ⁅ℝ⁆ L} (hσ : σ.IsInvolutive) (X : ℂ ⊗[ℝ] L) :
    σ.baseChange ℂ (σ.baseChange ℂ X) = X := by
  have h := DFunLike.congr_fun (baseChange_trans ℂ σ σ) X
  rw [hσ.trans_self, baseChange_refl] at h; exact h.symm

private lemma map_complexTriadRootSpace_of_invol {σ₁ σ₂ τ : L ≃ₗ⁅ℝ⁆ L} {ξ : L} {r : ℝ} {ε : ℂ}
    (hτ : τ.IsInvolutive) (hε : ε ≠ 0)
    (hdir : ∀ (s : ℝ) (μ : ℂ) (X : ℂ ⊗[ℝ] L), μ ≠ 0 → X ∈ complexTriadRootSpace σ₁ σ₂ ξ s μ →
      τ.baseChange ℂ X ∈ complexTriadRootSpace σ₁ σ₂ ξ (-s) μ⁻¹) :
    (complexTriadRootSpace σ₁ σ₂ ξ r ε).map (τ.baseChange ℂ).toLinearMap =
      complexTriadRootSpace σ₁ σ₂ ξ (-r) ε⁻¹ := by
  ext Y; rw [Submodule.mem_map]
  exact ⟨fun ⟨X, hX, hYX⟩ ↦ hYX ▸ hdir r ε X hε hX,
    fun hY ↦ ⟨τ.baseChange ℂ Y, by simpa [inv_inv] using hdir (-r) ε⁻¹ Y (inv_ne_zero hε) hY,
      baseChange_isInvolutive hτ Y⟩⟩

/-- For involutive `σ₁, σ₂` with `ξ ∈ σ₁.antiFixedSubmodule` and `ε ≠ 0`, `σ₁.baseChange ℂ` maps
`complexTriadRootSpace σ₁ σ₂ ξ r ε` onto `complexTriadRootSpace σ₁ σ₂ ξ (-r) ε⁻¹`. -/
theorem baseChange_left_map_complexTriadRootSpace {σ₁ σ₂ : L ≃ₗ⁅ℝ⁆ L}
    (h₁ : σ₁.IsInvolutive) (h₂ : σ₂.IsInvolutive) {ξ : L} (hξ₁ : ξ ∈ σ₁.antiFixedSubmodule)
    (r : ℝ) {ε : ℂ} (hε : ε ≠ 0) :
    (complexTriadRootSpace σ₁ σ₂ ξ r ε).map (σ₁.baseChange ℂ).toLinearMap =
      complexTriadRootSpace σ₁ σ₂ ξ (-r) ε⁻¹ :=
  map_complexTriadRootSpace_of_invol h₁ hε fun _ μ X hμ hX ↦ by
    refine ⟨(baseChange_mem_complexRootSpace_iff hξ₁).mpr hX.1, ?_⟩
    have happly := congrArg (fun Y ↦ σ₂.baseChange ℂ (σ₁.baseChange ℂ Y)) hX.2
    simp only [baseChange_isInvolutive h₁, baseChange_isInvolutive h₂, map_smul] at happly
    rw [(eq_inv_smul_iff₀ hμ).mpr happly.symm, map_smul]

/-- For involutive `σ₁, σ₂` with `ξ ∈ σ₂.antiFixedSubmodule` and `ε ≠ 0`, `σ₂.baseChange ℂ` maps
`complexTriadRootSpace σ₁ σ₂ ξ r ε` onto `complexTriadRootSpace σ₁ σ₂ ξ (-r) ε⁻¹`. -/
theorem baseChange_right_map_complexTriadRootSpace {σ₁ σ₂ : L ≃ₗ⁅ℝ⁆ L}
    (h₁ : σ₁.IsInvolutive) (h₂ : σ₂.IsInvolutive) {ξ : L} (hξ₂ : ξ ∈ σ₂.antiFixedSubmodule)
    (r : ℝ) {ε : ℂ} (hε : ε ≠ 0) :
    (complexTriadRootSpace σ₁ σ₂ ξ r ε).map (σ₂.baseChange ℂ).toLinearMap =
      complexTriadRootSpace σ₁ σ₂ ξ (-r) ε⁻¹ :=
  map_complexTriadRootSpace_of_invol h₂ hε fun _ μ X hμ hX ↦ by
    refine ⟨(baseChange_mem_complexRootSpace_iff hξ₂).mpr hX.1, ?_⟩
    rw [baseChange_isInvolutive h₂]
    have happly := congrArg (σ₁.baseChange ℂ) hX.2
    rw [baseChange_isInvolutive h₁, map_smul] at happly
    exact (eq_inv_smul_iff₀ hμ).mpr happly.symm

/-- Conjugation maps `complexTriadRootSpace σ₁ σ₂ ξ r ε` onto
`complexTriadRootSpace σ₁ σ₂ ξ (-r) (starRingEnd ℂ ε)`. -/
theorem tmulConj_mem_complexTriadRootSpace_star_iff {σ₁ σ₂ : L ≃ₗ⁅ℝ⁆ L} {ξ : L} {r : ℝ} {ε : ℂ}
    {X : ℂ ⊗[ℝ] L} :
    TauCeti.tmulConj L X ∈ complexTriadRootSpace σ₁ σ₂ ξ (-r) (starRingEnd ℂ ε) ↔
      X ∈ complexTriadRootSpace σ₁ σ₂ ξ r ε := by
  refine ⟨fun ⟨hroot, heig⟩ ↦ ⟨LieAlgebra.tmulConj_mem_complexRootSpace_iff.mp hroot, ?_⟩,
    fun ⟨hroot, heig⟩ ↦ ⟨LieAlgebra.tmulConj_mem_complexRootSpace_iff.mpr hroot, ?_⟩⟩
  · have h := congrArg (TauCeti.tmulConj L) heig
    simpa [← tmulConj_baseChange, TauCeti.tmulConj_tmulConj] using h
  · rw [← tmulConj_baseChange, ← tmulConj_baseChange, heig, map_smulₛₗ]

/-- When `ε` is a `k`-th root of unity (`k ≠ 0`, `ε ^ k = 1`), conjugation maps
`complexTriadRootSpace σ₁ σ₂ ξ r ε` onto `complexTriadRootSpace σ₁ σ₂ ξ (-r) ε⁻¹`. -/
theorem tmulConj_mem_complexTriadRootSpace_inv_iff {σ₁ σ₂ : L ≃ₗ⁅ℝ⁆ L} {ξ : L} {r : ℝ} {ε : ℂ}
    {k : ℕ} (hk : k ≠ 0) (hεk : ε ^ k = 1) {X : ℂ ⊗[ℝ] L} :
    TauCeti.tmulConj L X ∈ complexTriadRootSpace σ₁ σ₂ ξ (-r) ε⁻¹ ↔
      X ∈ complexTriadRootSpace σ₁ σ₂ ξ r ε := by
  have hnorm : ‖ε‖ = 1 := (pow_eq_one_iff_of_nonneg (norm_nonneg ε) hk).mp
    (by rw [← norm_pow, hεk, norm_one])
  have hstar : starRingEnd ℂ ε = ε⁻¹ := eq_inv_of_mul_eq_one_right (by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hnorm, one_pow, Complex.ofReal_one])
  rw [← hstar]; exact tmulConj_mem_complexTriadRootSpace_star_iff

/-- Set-image form of `tmulConj_mem_complexTriadRootSpace_inv_iff`. -/
theorem tmulConj_image_complexTriadRootSpace_inv {σ₁ σ₂ : L ≃ₗ⁅ℝ⁆ L} {ξ : L} {r : ℝ} {ε : ℂ}
    {k : ℕ} (hk : k ≠ 0) (hεk : ε ^ k = 1) :
    TauCeti.tmulConj L '' (complexTriadRootSpace σ₁ σ₂ ξ r ε : Set (ℂ ⊗[ℝ] L)) =
      (complexTriadRootSpace σ₁ σ₂ ξ (-r) ε⁻¹ : Set (ℂ ⊗[ℝ] L)) := by
  ext Y
  exact ⟨fun ⟨X, hX, hYX⟩ ↦ hYX ▸ (tmulConj_mem_complexTriadRootSpace_inv_iff hk hεk).mpr hX,
    fun hY ↦ ⟨TauCeti.tmulConj L Y,
      (tmulConj_mem_complexTriadRootSpace_inv_iff hk hεk).mp
        (by simpa [TauCeti.tmulConj_tmulConj] using hY),
      TauCeti.tmulConj_tmulConj L Y⟩⟩

private lemma lie_lie_eq_of_one_tmul_mem_sup {ξ x : L} {r : ℝ}
    (hx : (1 : ℂ) ⊗ₜ[ℝ] x ∈ LieAlgebra.complexRootSpace ξ r ⊔ LieAlgebra.complexRootSpace ξ (-r)) :
    ⁅ξ, ⁅ξ, x⁆⁆ = -(r ^ 2) • x := by
  rcases Submodule.mem_sup.mp hx with ⟨X, hX, Y, hY, hXY⟩
  rw [LieAlgebra.mem_complexRootSpace_iff] at hX hY
  have hsq : ∀ (s : ℝ) (Z : ℂ ⊗[ℝ] L),
      ⁅(1 : ℂ) ⊗ₜ[ℝ] ξ, Z⁆ = (Complex.I * (s : ℂ)) • Z →
        ⁅(1 : ℂ) ⊗ₜ[ℝ] ξ, ⁅(1 : ℂ) ⊗ₜ[ℝ] ξ, Z⁆⁆ = ((-(s ^ 2) : ℝ) : ℂ) • Z := fun s Z hZ ↦ by
    rw [hZ, lie_smul, hZ, smul_smul]; congr 1; push_cast
    rw [show (Complex.I * (s : ℂ)) * (Complex.I * (s : ℂ)) =
      (Complex.I * Complex.I) * (s : ℂ) ^ 2 by ring, Complex.I_mul_I]; ring
  have htot : (1 : ℂ) ⊗ₜ[ℝ] ⁅ξ, ⁅ξ, x⁆⁆ = ((-(r ^ 2) : ℝ) : ℂ) ⊗ₜ[ℝ] x := by
    calc (1 : ℂ) ⊗ₜ[ℝ] ⁅ξ, ⁅ξ, x⁆⁆
        = ⁅(1 : ℂ) ⊗ₜ[ℝ] ξ, ⁅(1 : ℂ) ⊗ₜ[ℝ] ξ, X + Y⁆⁆ := by simp [hXY]
      _ = ((-(r ^ 2) : ℝ) : ℂ) • ((1 : ℂ) ⊗ₜ[ℝ] x) := by
          rw [lie_add, lie_add, hsq r X hX, hsq (-r) Y hY, neg_sq, ← smul_add, hXY]
      _ = ((-(r ^ 2) : ℝ) : ℂ) ⊗ₜ[ℝ] x := by rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  have hre := congrArg (TauCeti.realPart L) htot
  rw [TauCeti.realPart_one_tmul, TauCeti.realPart_tmul, Complex.ofReal_re] at hre; exact hre

/-- **Real-intersection correspondence**: for `r ≠ 0`, `x ∈ jacobiEigenspace σ ξ r` iff
`x ∈ σ.antiFixedSubmodule` and `1 ⊗ₜ x ∈ complexRootSpace ξ r ⊔ complexRootSpace ξ (-r)`. -/
theorem mem_jacobiEigenspace_iff_one_tmul_mem_sup {σ : L ≃ₗ⁅ℝ⁆ L} {ξ x : L} {r : ℝ}
    (hr : r ≠ 0) :
    x ∈ jacobiEigenspace σ ξ r ↔
      x ∈ σ.antiFixedSubmodule ∧
        (1 : ℂ) ⊗ₜ[ℝ] x ∈
          LieAlgebra.complexRootSpace ξ r ⊔ LieAlgebra.complexRootSpace ξ (-r) := by
  refine ⟨fun ⟨hxanti, hxjac⟩ ↦ ⟨hxanti, ?_⟩,
    fun ⟨hxanti, hsup⟩ ↦ ⟨hxanti, lie_lie_eq_of_one_tmul_mem_sup hsup⟩⟩
  let a : ℂ := (1 / 2 : ℂ); let b : ℂ := -(Complex.I / (2 * (r : ℂ)))
  let Xp : ℂ ⊗[ℝ] L := a ⊗ₜ[ℝ] x + b ⊗ₜ[ℝ] ⁅ξ, x⁆
  let Xm : ℂ ⊗[ℝ] L := a ⊗ₜ[ℝ] x + (-b) ⊗ₜ[ℝ] ⁅ξ, x⁆
  have hrc : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr
  have hXp : Xp ∈ LieAlgebra.complexRootSpace ξ r := by
    rw [LieAlgebra.mem_complexRootSpace_iff]
    change ⁅(1 : ℂ) ⊗ₜ[ℝ] ξ, a ⊗ₜ[ℝ] x + b ⊗ₜ[ℝ] ⁅ξ, x⁆⁆ =
      (Complex.I * (r : ℂ)) • (a ⊗ₜ[ℝ] x + b ⊗ₜ[ℝ] ⁅ξ, x⁆)
    rw [lie_add, LieAlgebra.ExtendScalars.bracket_tmul, LieAlgebra.ExtendScalars.bracket_tmul,
      one_mul, one_mul, hxjac, TensorProduct.tmul_smul, TensorProduct.smul_tmul', smul_add,
      TensorProduct.smul_tmul', TensorProduct.smul_tmul', add_comm (a ⊗ₜ[ℝ] ⁅ξ, x⁆)]
    congr 1
    · congr 1; change (-(r ^ 2 : ℝ)) • b = Complex.I * (r : ℂ) * a
      rw [Complex.real_smul]; push_cast; simp only [a, b]; field_simp [hrc]
    · congr 1; change a = Complex.I * (r : ℂ) * b
      simp only [a, b]; field_simp [hrc]; rw [Complex.I_sq]; norm_num
  have hXm : Xm ∈ LieAlgebra.complexRootSpace ξ (-r) :=
    (show TauCeti.tmulConj L Xp = Xm by
      simp only [Xp, Xm, a, b, map_add, TauCeti.tmulConj_tmul, map_neg, map_div₀, map_one,
        map_ofNat, map_mul, Complex.conj_I, Complex.conj_ofReal, neg_div, neg_neg]) ▸
      LieAlgebra.tmulConj_mem_complexRootSpace_iff.mpr hXp
  exact Submodule.mem_sup.mpr ⟨Xp, hXp, Xm, hXm, by
    calc Xp + Xm = ((a + a) ⊗ₜ[ℝ] x) + ((b + -b) ⊗ₜ[ℝ] ⁅ξ, x⁆) := by
            simp only [Xp, Xm, TensorProduct.add_tmul]; abel
      _ = (1 : ℂ) ⊗ₜ[ℝ] x := by simp [a]; norm_num⟩

/-- **Root-system coincidence (`Δ = Δ'`)**: for involutive `σ`, `ξ ∈ σ.antiFixedSubmodule`, and
`r ≠ 0`, `jacobiEigenspace σ ξ r ≠ ⊥ ↔ complexRootSpace ξ r ≠ ⊥`. -/
theorem jacobiEigenspace_ne_bot_iff_complexRootSpace_ne_bot {σ : L ≃ₗ⁅ℝ⁆ L}
    (hσ : σ.IsInvolutive) {ξ : L} (hξ : ξ ∈ σ.antiFixedSubmodule) {r : ℝ} (hr : r ≠ 0) :
    jacobiEigenspace σ ξ r ≠ ⊥ ↔ LieAlgebra.complexRootSpace ξ r ≠ ⊥ := by
  have h2 : IsUnit (2 : ℝ) := IsUnit.mk0 (2 : ℝ) two_ne_zero
  constructor
  · intro hne hbot; apply hne; rw [Submodule.eq_bot_iff]; intro x hx
    have hsup := ((mem_jacobiEigenspace_iff_one_tmul_mem_sup hr).mp hx).2
    have hbot_neg : LieAlgebra.complexRootSpace ξ (-r) = ⊥ := by
      rw [Submodule.eq_bot_iff]; intro Y hY
      have hY' : TauCeti.tmulConj L Y = 0 := by
        rw [← Submodule.mem_bot (R := ℂ), ← hbot]
        exact LieAlgebra.tmulConj_mem_complexRootSpace_iff.mp
          (by simpa [TauCeti.tmulConj_tmulConj] using hY)
      simpa [TauCeti.tmulConj_tmulConj] using congrArg (TauCeti.tmulConj L) hY'
    rw [hbot, hbot_neg, bot_sup_eq, Submodule.mem_bot] at hsup
    simpa using congrArg (TauCeti.realPart L) hsup
  · intro hne; rw [Submodule.ne_bot_iff] at hne ⊢; rcases hne with ⟨X, hX, hX0⟩
    have hconj := LieAlgebra.tmulConj_mem_complexRootSpace_iff.mpr hX
    have hre_or_im : TauCeti.realPart L X ≠ 0 ∨ TauCeti.imaginaryPart L X ≠ 0 := by
      by_contra hboth; push Not at hboth; apply hX0
      rw [← TauCeti.one_tmul_realPart_add_I_tmul_imaginaryPart L X, hboth.1, hboth.2]; simp
    have hreal_exists : ∃ u : L, u ≠ 0 ∧ ⁅ξ, ⁅ξ, u⁆⁆ = -(r ^ 2) • u := by
      rcases hre_or_im with hre | him
      · refine ⟨TauCeti.realPart L X, hre, lie_lie_eq_of_one_tmul_mem_sup ?_⟩
        rw [show (1 : ℂ) ⊗ₜ[ℝ] TauCeti.realPart L X =
            (1 / 2 : ℂ) • X + (1 / 2 : ℂ) • TauCeti.tmulConj L X from
          TauCeti.complexification_ext (by simp [← add_smul]; norm_num) (by simp)]
        exact Submodule.add_mem_sup (Submodule.smul_mem _ _ hX) (Submodule.smul_mem _ _ hconj)
      · refine ⟨TauCeti.imaginaryPart L X, him, lie_lie_eq_of_one_tmul_mem_sup ?_⟩
        rw [show (1 : ℂ) ⊗ₜ[ℝ] TauCeti.imaginaryPart L X =
            (-(Complex.I / 2)) • X + (Complex.I / 2) • TauCeti.tmulConj L X from
          TauCeti.complexification_ext (by simp [← add_smul]; norm_num) (by simp)]
        exact Submodule.add_mem_sup (Submodule.smul_mem _ _ hX) (Submodule.smul_mem _ _ hconj)
    rcases hreal_exists with ⟨u, hu0, hujac⟩
    have hσ_jac : ⁅ξ, ⁅ξ, σ u⁆⁆ = -(r ^ 2) • σ u := by
      have h1 := congrArg σ hujac
      rwa [σ.map_lie, σ.map_lie, mem_antiFixedSubmodule_iff.mp hξ, neg_lie, neg_lie, lie_neg,
        neg_neg, map_smul] at h1
    have hfix_jac : σ.fixedProj h2 u ∈ fixedJacobiEigenspace σ ξ r :=
      ⟨hσ.fixedProj_mem h2 u, by
        rw [fixedProj_apply, lie_smul, lie_smul, lie_add, lie_add, hujac, hσ_jac, ← smul_add,
          smul_comm]⟩
    have hanti_jac : σ.antiFixedProj h2 u ∈ jacobiEigenspace σ ξ r :=
      ⟨hσ.antiFixedProj_mem h2 u, by
        rw [antiFixedProj_apply, lie_smul, lie_smul, lie_sub, lie_sub, hujac, hσ_jac, ← smul_sub,
          smul_comm]⟩
    by_cases hp : σ.antiFixedProj h2 u = 0
    · have hk : σ.fixedProj h2 u ≠ 0 := fun hk0 ↦ hu0 <| by
        have hsum := σ.fixedProj_apply_add_antiFixedProj_apply h2 u
        rw [hk0, hp, add_zero] at hsum; exact hsum.symm
      let v := (jacobiEigenspaceEquiv hξ hr).symm ⟨σ.fixedProj h2 u, hfix_jac⟩
      refine ⟨(v : L), v.2, fun hv0 ↦ hk ?_⟩
      have hv_eq : jacobiEigenspaceEquiv hξ hr v = 0 := by
        rw [show v = 0 from Subtype.ext hv0, map_zero]
      exact congrArg Subtype.val ((LinearEquiv.apply_symm_apply _ _).symm.trans hv_eq)
    · exact ⟨σ.antiFixedProj h2 u, hanti_jac, hp⟩

end ComplexTriadRootSpaces
end LieEquiv

/-! ### 6. Concrete nontrivial witnesses -/

namespace LieAlgebra
namespace Orthogonal
section SymmetricTriadWitnesses

open Matrix
attribute [local instance 100] LieRing.ofAssociativeRing

private lemma diag_mul_self {d : Fin 3 → ℝ} (hd : ∀ i, d i * d i = 1) :
    Matrix.diagonal d * Matrix.diagonal d = (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
  rw [Matrix.diagonal_mul_diagonal]; ext i j; simp [Matrix.diagonal, Matrix.one_apply, hd]

private lemma diag_conj_so3_mem {d : Fin 3 → ℝ} (A : so (Fin 3) ℝ) :
    Matrix.diagonal d * (A : Matrix (Fin 3) (Fin 3) ℝ) * Matrix.diagonal d ∈ so (Fin 3) ℝ := by
  rw [mem_so, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.diagonal_transpose,
    (mem_so (Fin 3) ℝ _).mp A.2, Matrix.neg_mul, Matrix.mul_neg, mul_assoc]

private lemma diag_conj_invol {d : Fin 3 → ℝ} (hd : ∀ i, d i * d i = 1) (A : so (Fin 3) ℝ) :
    Matrix.diagonal d * (Matrix.diagonal d * (A : Matrix (Fin 3) (Fin 3) ℝ) *
      Matrix.diagonal d) * Matrix.diagonal d = (A : Matrix (Fin 3) (Fin 3) ℝ) := by
  rw [← mul_assoc (Matrix.diagonal d), ← mul_assoc (Matrix.diagonal d), diag_mul_self hd, one_mul,
    mul_assoc, diag_mul_self hd, mul_one]

private def diagConjSo3 (d : Fin 3 → ℝ) (hd : ∀ i, d i * d i = 1) :
    so (Fin 3) ℝ ≃ₗ⁅ℝ⁆ so (Fin 3) ℝ where
  toFun A := ⟨Matrix.diagonal d * (A : Matrix (Fin 3) (Fin 3) ℝ) * Matrix.diagonal d,
    diag_conj_so3_mem A⟩
  invFun A := ⟨Matrix.diagonal d * (A : Matrix (Fin 3) (Fin 3) ℝ) * Matrix.diagonal d,
    diag_conj_so3_mem A⟩
  map_add' _ _ := Subtype.ext <| by simp [Matrix.mul_add, Matrix.add_mul]
  map_smul' _ _ := Subtype.ext <| by simp
  left_inv A := Subtype.ext (diag_conj_invol hd A)
  right_inv A := Subtype.ext (diag_conj_invol hd A)
  map_lie' {A B} := Subtype.ext <| by
    have hmul : ∀ X Y : Matrix (Fin 3) (Fin 3) ℝ,
        (Matrix.diagonal d * X * Matrix.diagonal d) * (Matrix.diagonal d * Y * Matrix.diagonal d) =
          Matrix.diagonal d * (X * Y) * Matrix.diagonal d := fun X Y ↦ by
      simp only [mul_assoc, ← mul_assoc (Matrix.diagonal d) (Matrix.diagonal d), diag_mul_self hd,
        one_mul]
    change Matrix.diagonal d * ((A : Matrix (Fin 3) (Fin 3) ℝ) * (B : Matrix (Fin 3) (Fin 3) ℝ) -
        (B : Matrix (Fin 3) (Fin 3) ℝ) * (A : Matrix (Fin 3) (Fin 3) ℝ)) * Matrix.diagonal d = _
    rw [Matrix.mul_sub, Matrix.sub_mul, ← hmul, ← hmul]; rfl

private def so3Basis (i j : Fin 3) : so (Fin 3) ℝ :=
  ⟨Matrix.single i j (1 : ℝ) - Matrix.single j i (1 : ℝ), by
    rw [mem_so, Matrix.transpose_sub, Matrix.transpose_single, Matrix.transpose_single]; abel⟩

/-- **Concrete nontrivial symmetric triad witness on `so (Fin 3) ℝ`**: conjugation by
`diag(1, -1, 1)` and `diag(1, 1, -1)` yields distinct involutions `σ₁, σ₂` with `triadOrder = 2`,
not strongly equivalent to `(refl, refl)`, with a nontrivial maximal abelian subspace in
`commonAntiFixedSubmodule σ₁ σ₂` and nontrivial real and complex Jacobi eigenspaces for `c = 1`. -/
theorem exists_nontrivial_symmetricTriad_so3 :
    ∃ (σ₁ σ₂ : so (Fin 3) ℝ ≃ₗ⁅ℝ⁆ so (Fin 3) ℝ) (ξ : so (Fin 3) ℝ) (b : Submodule ℝ (so (Fin 3) ℝ)),
      σ₁.IsInvolutive ∧ σ₂.IsInvolutive ∧ σ₁ ≠ σ₂ ∧
      LieEquiv.triadOrder σ₁ σ₂ = 2 ∧
      ¬ LieEquiv.IsStronglyEquiv σ₁ σ₂ LieEquiv.refl LieEquiv.refl ∧
      b ≠ ⊥ ∧ LieEquiv.IsMaximalAbelianIn b (LieEquiv.commonAntiFixedSubmodule σ₁ σ₂) ∧
      ξ ∈ σ₁.antiFixedSubmodule ∧
      LieEquiv.jacobiEigenspace σ₁ ξ 1 ≠ ⊥ ∧
      LieAlgebra.complexRootSpace ξ 1 ≠ ⊥ := by
  let d₁ : Fin 3 → ℝ := ![1, -1, 1]; let d₂ : Fin 3 → ℝ := ![1, 1, -1]
  have hd₁ : ∀ i, d₁ i * d₁ i = 1 := fun i ↦ by fin_cases i <;> norm_num [d₁]
  have hd₂ : ∀ i, d₂ i * d₂ i = 1 := fun i ↦ by fin_cases i <;> norm_num [d₂]
  let σ₁ := diagConjSo3 d₁ hd₁; let σ₂ := diagConjSo3 d₂ hd₂
  let E₁ := so3Basis 0 1; let E₃ := so3Basis 1 2
  have happly : ∀ (d : Fin 3 → ℝ) (hd : ∀ i, d i * d i = 1) (A : so (Fin 3) ℝ) (i j : Fin 3),
      ((diagConjSo3 d hd A : so (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ) i j =
        d i * (A : Matrix (Fin 3) (Fin 3) ℝ) i j * d j := fun d hd A i j ↦ by
    change (Matrix.diagonal d * (A : Matrix (Fin 3) (Fin 3) ℝ) * Matrix.diagonal d) i j = _
    simp [Matrix.mul_diagonal, Matrix.diagonal_mul, mul_assoc]
  have hE₁_σ₁ : σ₁ E₁ = -E₁ := Subtype.ext <| by
    ext i j; rw [happly]; fin_cases i <;> fin_cases j <;> simp [d₁, E₁, so3Basis, Matrix.single]
  have hE₁_σ₂ : σ₂ E₁ = E₁ := Subtype.ext <| by
    ext i j; rw [happly]; fin_cases i <;> fin_cases j <;> simp [d₂, E₁, so3Basis, Matrix.single]
  have hE₃_σ₁ : σ₁ E₃ = -E₃ := Subtype.ext <| by
    ext i j; rw [happly]; fin_cases i <;> fin_cases j <;> simp [d₁, E₃, so3Basis, Matrix.single]
  have hE₃_σ₂ : σ₂ E₃ = -E₃ := Subtype.ext <| by
    ext i j; rw [happly]; fin_cases i <;> fin_cases j <;> simp [d₂, E₃, so3Basis, Matrix.single]
  have hE₃_ne : E₃ ≠ 0 := fun h ↦ by
    simpa [E₃, so3Basis, Matrix.single] using congrArg (fun A : so (Fin 3) ℝ ↦ A.1 1 2) h
  have hE₁_ne_neg : -E₁ ≠ E₁ := fun h ↦ by
    have := congrArg (fun A : so (Fin 3) ℝ ↦ A.1 0 1) h
    simp [E₁, so3Basis, Matrix.single] at this; norm_num at this
  have hne : σ₁ ≠ σ₂ := fun h ↦ hE₁_ne_neg (by simpa [hE₁_σ₁, hE₁_σ₂] using DFunLike.congr_fun h E₁)
  have hsq : (σ₂.trans σ₁) ^ 2 = 1 := by
    rw [sq]; apply LieEquiv.ext; intro A; apply Subtype.ext; ext i j
    change (σ₁ (σ₂ (σ₁ (σ₂ A)))).1 i j = A.1 i j
    rw [happly, happly, happly, happly]; fin_cases i <;> fin_cases j <;> simp [d₁, d₂]
  have hprod_ne : σ₂.trans σ₁ ≠ 1 := fun h ↦ hE₁_ne_neg <| by
    have h1 := DFunLike.congr_fun h E₁; change σ₁ (σ₂ E₁) = E₁ at h1; rwa [hE₁_σ₂, hE₁_σ₁] at h1
  have hord : LieEquiv.triadOrder σ₁ σ₂ = 2 := orderOf_eq_prime hsq hprod_ne
  have hnot_equiv : ¬ LieEquiv.IsStronglyEquiv σ₁ σ₂ LieEquiv.refl LieEquiv.refl := fun heq ↦ by
    have ho := heq.triadOrder_eq; rw [hord, LieEquiv.triadOrder_def] at ho
    have : orderOf (1 : so (Fin 3) ℝ ≃ₗ⁅ℝ⁆ so (Fin 3) ℝ) = 1 := orderOf_one
    change orderOf (1 : so (Fin 3) ℝ ≃ₗ⁅ℝ⁆ so (Fin 3) ℝ) = 2 at ho; omega
  have hcomm_eq : LieEquiv.commonAntiFixedSubmodule σ₁ σ₂ = Submodule.span ℝ {E₃} := by
    ext A; rw [LieEquiv.mem_commonAntiFixedSubmodule_iff, Submodule.mem_span_singleton]
    refine ⟨fun ⟨hA1, hA2⟩ ↦ ⟨A.1 1 2, Subtype.ext ?_⟩,
      fun ⟨r, hr⟩ ↦ by rw [← hr, map_smul, map_smul, hE₃_σ₁, hE₃_σ₂, smul_neg]; exact ⟨rfl, rfl⟩⟩
    ext i j
    have hji : A.1 j i = -A.1 i j := congrFun (congrFun ((mem_so (Fin 3) ℝ _).mp A.2) i) j
    have h1 := congrArg (fun M : so (Fin 3) ℝ ↦ M.1 i j) hA1
    have h2 := congrArg (fun M : so (Fin 3) ℝ ↦ M.1 i j) hA2
    rw [happly] at h1 h2
    fin_cases i <;> fin_cases j <;>
      simp [d₁, d₂, E₃, so3Basis, Matrix.single] at h1 h2 hji ⊢ <;> linarith
  have hmax : LieEquiv.IsMaximalAbelianIn (Submodule.span ℝ {E₃})
      (LieEquiv.commonAntiFixedSubmodule σ₁ σ₂) := by
    rw [hcomm_eq]
    refine ⟨le_refl _, fun x hx y hy ↦ ?_, fun c hbc hcS _ ↦ le_antisymm hcS hbc⟩
    rcases Submodule.mem_span_singleton.mp hx with ⟨a, rfl⟩
    rcases Submodule.mem_span_singleton.mp hy with ⟨b, rfl⟩
    rw [smul_lie, lie_smul, lie_self, smul_zero, smul_zero]
  have hjac_ne : LieEquiv.jacobiEigenspace σ₁ E₁ 1 ≠ ⊥ := by
    refine (Submodule.ne_bot_iff _).mpr ⟨E₃, ⟨hE₃_σ₁, Subtype.ext ?_⟩, hE₃_ne⟩
    ext i j
    change (E₁.1 * (E₁.1 * E₃.1 - E₃.1 * E₁.1) - (E₁.1 * E₃.1 - E₃.1 * E₁.1) * E₁.1) i j =
      -((1 : ℝ) ^ 2) * E₃.1 i j
    fin_cases i <;> fin_cases j <;> simp [E₁, E₃, so3Basis, Matrix.mul_apply, Matrix.single]
  exact ⟨σ₁, σ₂, E₁, Submodule.span ℝ {E₃}, fun A ↦ σ₁.left_inv A, fun A ↦ σ₂.left_inv A,
    hne, hord, hnot_equiv, (Submodule.ne_bot_iff _).mpr ⟨E₃, Submodule.subset_span rfl, hE₃_ne⟩,
    hmax, hE₁_σ₁, hjac_ne,
    (LieEquiv.jacobiEigenspace_ne_bot_iff_complexRootSpace_ne_bot
      (fun A ↦ σ₁.left_inv A) hE₁_σ₁ one_ne_zero).mp hjac_ne⟩

end SymmetricTriadWitnesses
end Orthogonal
end LieAlgebra

namespace LinearMap
section DihedralWitnesses

private noncomputable def reflAxis (a b c : ℝ) :
    EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) where
  toFun v := (EuclideanSpace.equiv (Fin 3) ℝ).symm ![a * v 0, b * v 1, c * v 2]
  map_add' _ _ := by ext i; fin_cases i <;> simp [mul_add]
  map_smul' _ _ := by ext i; fin_cases i <;> simp [mul_left_comm]

/-- **Dihedral projection separation witness on `EuclideanSpace ℝ (Fin 3)`**: the symmetric
involutions `(x, y, z) ↦ (x, -y, -z)` and `(x, y, z) ↦ (x, y, -z)` satisfy `(s₁ ∘ₗ s₂)^2 = id`
and strictly separate `dihedralCommonFixedProj` from `dihedralCommonAntiFixedProj`. -/
theorem exists_dihedralCommonFixedProj_ne_antiFixedProj_euclidean :
    ∃ (s₁ s₂ : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3))
      (h2k : IsUnit ((2 * 2 : ℕ) : ℝ)) (v₁ v₂ : EuclideanSpace ℝ (Fin 3)),
      s₁ ∘ₗ s₁ = LinearMap.id ∧ s₂ ∘ₗ s₂ = LinearMap.id ∧ (s₁ ∘ₗ s₂) ^ 2 = LinearMap.id ∧
      s₁.IsSymmetric ∧ s₂.IsSymmetric ∧
      (dihedralCommonFixedProj s₁ s₂ 2 h2k).IsSymmetric ∧
      dihedralCommonFixedProj s₁ s₂ 2 h2k v₁ = v₁ ∧ v₁ ≠ 0 ∧
      dihedralCommonAntiFixedProj s₁ s₂ 2 h2k v₁ = 0 ∧
      dihedralCommonAntiFixedProj s₁ s₂ 2 h2k v₂ = v₂ ∧ v₂ ≠ 0 ∧
      dihedralCommonFixedProj s₁ s₂ 2 h2k ≠ dihedralCommonAntiFixedProj s₁ s₂ 2 h2k := by
  let s₁ := reflAxis 1 (-1) (-1); let s₂ := reflAxis 1 1 (-1)
  have h2k : IsUnit ((2 * 2 : ℕ) : ℝ) := IsUnit.mk0 _ (by norm_num)
  have hs₁ : s₁ ∘ₗ s₁ = LinearMap.id := by ext v i; fin_cases i <;> simp [s₁, reflAxis]
  have hs₂ : s₂ ∘ₗ s₂ = LinearMap.id := by ext v i; fin_cases i <;> simp [s₂, reflAxis]
  have hr2 : (s₁ ∘ₗ s₂) ^ 2 = LinearMap.id := by
    ext v i; change s₁ (s₂ (s₁ (s₂ v))) i = v i; fin_cases i <;> simp [s₁, s₂, reflAxis]
  have hsym₁ : s₁.IsSymmetric := fun _ _ ↦ by
    simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three, s₁, reflAxis]
  have hsym₂ : s₂.IsSymmetric := fun _ _ ↦ by
    simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three, s₂, reflAxis]
  let v₁ : EuclideanSpace ℝ (Fin 3) := (EuclideanSpace.equiv (Fin 3) ℝ).symm ![1, 0, 0]
  let v₂ : EuclideanSpace ℝ (Fin 3) := (EuclideanSpace.equiv (Fin 3) ℝ).symm ![0, 0, 1]
  have hv₁_s₁ : s₁ v₁ = v₁ := by ext i; fin_cases i <;> simp [s₁, reflAxis, v₁]
  have hv₁_s₂ : s₂ v₁ = v₁ := by ext i; fin_cases i <;> simp [s₂, reflAxis, v₁]
  have hv₂_s₁ : s₁ v₂ = -v₂ := by ext i; fin_cases i <;> simp [s₁, reflAxis, v₂]
  have hv₂_s₂ : s₂ v₂ = -v₂ := by ext i; fin_cases i <;> simp [s₂, reflAxis, v₂]
  have hv₁_ne : v₁ ≠ 0 := fun h ↦ by simpa [v₁] using congrArg (fun x ↦ x 0) h
  have hv₂_ne : v₂ ≠ 0 := fun h ↦ by simpa [v₂] using congrArg (fun x ↦ x 2) h
  have hP₁ := (dihedralCommonFixedProj_apply_eq_self_iff hs₁ hs₂ hr2 h2k v₁).mpr ⟨hv₁_s₁, hv₁_s₂⟩
  have hQ₁ := dihedralCommonAntiFixedProj_apply_eq_zero_of_fixed (s₂ := s₂) h2k hv₁_s₁
  exact ⟨s₁, s₂, h2k, v₁, v₂, hs₁, hs₂, hr2, hsym₁, hsym₂,
    dihedralCommonFixedProj_isSymmetric hs₁ hs₂ hr2 h2k hsym₁ hsym₂, hP₁, hv₁_ne, hQ₁,
    dihedralCommonAntiFixedProj_apply_of_antiFixed h2k hv₂_s₁ hv₂_s₂, hv₂_ne,
    fun h ↦ hv₁_ne (by have h1 := LinearMap.congr_fun h v₁; rwa [hP₁, hQ₁] at h1)⟩

end DihedralWitnesses
end LinearMap
