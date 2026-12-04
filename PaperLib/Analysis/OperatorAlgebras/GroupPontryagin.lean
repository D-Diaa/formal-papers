module

public import PaperLib.Analysis.CStarModelTheory.ReducedGroupAlgebra
public import PaperLib.Topology.Algebra.Group.CompactDiscreteDuality
public import Mathlib.Analysis.CStarAlgebra.GelfandDuality
public import Mathlib.GroupTheory.Abelianization.Defs
public import Mathlib.GroupTheory.FreeGroup.Basic
public import TauCeti.Analysis.CStarAlgebra.Quotient
public import TauCeti.Topology.Algebra.PontryaginDual

/-!
# Commutator Abelianizations of Unital C*-Algebras and Discrete Abelian Group C*-Pontryagin Duality

This module develops the universal commutative C*-algebra quotient
`CStarAlgebra.CStarAbelianization` of a unital C*-algebra modulo its closed two-sided commutator
ideal, proves faithfulness of the maximal C*-seminorm on the complex group `*`-algebra
`CStarAlgebra.GroupAlgebra Γ`, establishes functorial surjectivity and commutator-abelianization
compatibility for full group C*-algebras, and proves the Gelfand–Fourier–Pontryagin
`*`-isomorphism `GroupCStarAlgebra Γ ≃⋆ₐ[ℂ] C(PontryaginDual Γ, ℂ)` for arbitrary discrete abelian
groups `Γ`.

## Main declarations

- `CStarAlgebra.closedCommutatorIdeal`, `CStarAlgebra.CStarAbelianization`,
  `CStarAlgebra.CStarAbelianization.mk`, `CStarAlgebra.CStarAbelianization.lift`,
  `CStarAlgebra.CStarAbelianization.liftEquiv`, `CStarAlgebra.CStarAbelianization.equivOfComm`,
  `CStarAlgebra.CStarAbelianization.gelfandEquiv`: closed commutator ideal, universal commutative
  C*-quotient, and Gelfand transform on the classical character spectrum.
- `CStarAlgebra.fullGroupCStarSeminorm_eq_zero_iff`, `CStarAlgebra.fullGroupCStarKernel_eq_bot`,
  `CStarAlgebra.GroupCStarAlgebra.ofGroupAlgebra_injective`,
  `CStarAlgebra.GroupCStarAlgebra.ofGroup_injective`: faithfulness of the maximal group C*-seminorm
  and injectivity of `ℂ[Γ] ↪ C*(Γ)` and `Γ ↪ unitary C*(Γ)`.
- `CStarAlgebra.GroupCStarAlgebra.surjective_map_of_surjective`,
  `CStarAlgebra.GroupCStarAlgebra.instCommCStarAlgebra`,
  `CStarAlgebra.GroupCStarAlgebra.abelianizationEquiv`: surjective functoriality, commutativity for
  abelian groups, and canonical `*`-isomorphism `C*(Γ)_ab ≃⋆ₐ[ℂ] C*(Γ_ab)`.
- `CStarAlgebra.GroupCStarAlgebra.fourierPontryaginEquiv`: Gelfand–Fourier–Pontryagin
  `*`-isomorphism `C*(Γ) ≃⋆ₐ[ℂ] C(PontryaginDual Γ, ℂ)` for discrete abelian groups `Γ`, together
  with concrete witnesses for `ℤ^N` (`Circle^N`), `(ℤ/2ℤ)^N`, and noncommutativity of `C*(F₂)`.
-/

@[expose] public section

open Filter Function Set Topology
open scoped CStarAlgebra

namespace CStarAlgebra

/-! ### 1. Closed commutator ideal and universal C*-abelianization -/

section Group.Abelianization

/-- The closed two-sided commutator ideal of a unital C*-algebra `A`, defined as the intersection
of all closed two-sided ideals containing all additive commutators `a * b - b * a`. -/
def closedCommutatorIdeal (A : Type*) [CStarAlgebra A] : TwoSidedIdeal A :=
  sInf {I : TwoSidedIdeal A | IsClosed (I : Set A) ∧ ∀ a b : A, a * b - b * a ∈ I}

theorem closedCommutatorIdeal_def (A : Type*) [CStarAlgebra A] :
    closedCommutatorIdeal A =
      sInf {I : TwoSidedIdeal A | IsClosed (I : Set A) ∧ ∀ a b : A, a * b - b * a ∈ I} :=
  rfl

instance isClosed_closedCommutatorIdeal (A : Type*) [CStarAlgebra A] :
    IsClosed (closedCommutatorIdeal A : Set A) := by
  have hcoe : (closedCommutatorIdeal A : Set A) =
      ⋂ I ∈ {I : TwoSidedIdeal A | IsClosed (I : Set A) ∧ ∀ a b : A, a * b - b * a ∈ I},
        (I : Set A) := by
    ext x
    simp [closedCommutatorIdeal, TwoSidedIdeal.mem_sInf]
  rw [hcoe]
  exact isClosed_biInter fun _ hI ↦ hI.1

/-- Every commutator `a * b - b * a` belongs to `closedCommutatorIdeal A`. -/
theorem sub_mul_comm_mem_closedCommutatorIdeal {A : Type*} [CStarAlgebra A] (a b : A) :
    a * b - b * a ∈ closedCommutatorIdeal A := by
  rw [closedCommutatorIdeal_def, TwoSidedIdeal.mem_sInf]
  exact fun _ hI ↦ hI.2 a b

/-- `closedCommutatorIdeal A` is contained in a closed two-sided ideal `I` iff `I` contains all
commutators `a * b - b * a`. -/
theorem closedCommutatorIdeal_le_iff {A : Type*} [CStarAlgebra A]
    {I : TwoSidedIdeal A} [hI : IsClosed (I : Set A)] :
    closedCommutatorIdeal A ≤ I ↔ ∀ a b : A, a * b - b * a ∈ I :=
  ⟨fun h a b ↦ h (sub_mul_comm_mem_closedCommutatorIdeal a b), fun h ↦ sInf_le ⟨hI, h⟩⟩

/-- The universal commutative C*-algebra quotient `A ⧸ closedCommutatorIdeal A` of a unital
C*-algebra `A`. -/
def CStarAbelianization (A : Type*) [CStarAlgebra A] : Type _ :=
  A ⧸ closedCommutatorIdeal A

namespace CStarAbelianization

variable {A : Type*} [CStarAlgebra A]

noncomputable instance instCStarAlgebra : CStarAlgebra (CStarAbelianization A) :=
  inferInstanceAs (CStarAlgebra (A ⧸ closedCommutatorIdeal A))

/-- `CStarAbelianization A` is a commutative unital C*-algebra. -/
noncomputable instance instCommCStarAlgebra : CommCStarAlgebra (CStarAbelianization A) where
  __ := instCStarAlgebra
  mul_comm x y := by
    obtain ⟨a, rfl⟩ := TwoSidedIdeal.Quotient.mk_surjective (closedCommutatorIdeal A) x
    obtain ⟨b, rfl⟩ := TwoSidedIdeal.Quotient.mk_surjective (closedCommutatorIdeal A) y
    change TwoSidedIdeal.Quotient.mk (closedCommutatorIdeal A) a *
        TwoSidedIdeal.Quotient.mk (closedCommutatorIdeal A) b =
      TwoSidedIdeal.Quotient.mk (closedCommutatorIdeal A) b *
        TwoSidedIdeal.Quotient.mk (closedCommutatorIdeal A) a
    rw [← map_mul, ← map_mul, ← sub_eq_zero, ← map_sub, TwoSidedIdeal.Quotient.eq_zero_iff_mem]
    exact sub_mul_comm_mem_closedCommutatorIdeal a b

variable (A) in
/-- Canonical surjective unital `*`-homomorphism `A →⋆ₐ[ℂ] CStarAbelianization A`. -/
def mk : A →⋆ₐ[ℂ] CStarAbelianization A :=
  TwoSidedIdeal.Quotient.mkUnitalStarAlgHom (closedCommutatorIdeal A)

theorem mk_def :
    mk A = TwoSidedIdeal.Quotient.mkUnitalStarAlgHom (closedCommutatorIdeal A) :=
  rfl

theorem mk_surjective : Surjective (mk A) :=
  TwoSidedIdeal.Quotient.mkUnitalStarAlgHom_surjective (closedCommutatorIdeal A)

@[ext]
theorem hom_ext {B : Type*} [CStarAlgebra B] {φ ψ : CStarAbelianization A →⋆ₐ[ℂ] B}
    (h : ∀ a : A, φ (mk A a) = ψ (mk A a)) : φ = ψ := by
  ext x
  obtain ⟨a, rfl⟩ := mk_surjective x
  exact h a

/-- Any unital `*`-homomorphism from `A` into a commutative unital C*-algebra `C` descends to
`CStarAbelianization A`. -/
noncomputable def lift {C : Type*} [CommCStarAlgebra C] (f : A →⋆ₐ[ℂ] C) :
    CStarAbelianization A →⋆ₐ[ℂ] C :=
  have hker_closed : IsClosed (TwoSidedIdeal.ker f : Set A) := by
    have hset : (TwoSidedIdeal.ker f : Set A) = f ⁻¹' {0} := by
      ext a
      simp [TwoSidedIdeal.mem_ker]
    rw [hset]
    exact isClosed_singleton.preimage
      (NonUnitalStarAlgHom.instContinuousLinearMapClassComplex.map_continuous
        f.toNonUnitalStarAlgHom)
  have hle : closedCommutatorIdeal A ≤ TwoSidedIdeal.ker f := by
    have := hker_closed
    refine closedCommutatorIdeal_le_iff.mpr fun a b ↦ ?_
    rw [TwoSidedIdeal.mem_ker, map_sub, map_mul, map_mul, mul_comm, sub_self]
  TwoSidedIdeal.Quotient.liftUnitalStarAlgHom (closedCommutatorIdeal A) f
    fun a ha ↦ (TwoSidedIdeal.mem_ker f).mp (hle ha)

@[simp]
theorem lift_comp_mk {C : Type*} [CommCStarAlgebra C] (f : A →⋆ₐ[ℂ] C) :
    (lift f).comp (mk A) = f :=
  TwoSidedIdeal.Quotient.liftUnitalStarAlgHom_comp_mkUnitalStarAlgHom
    (closedCommutatorIdeal A) f _

@[simp, grind =]
theorem lift_mk {C : Type*} [CommCStarAlgebra C] (f : A →⋆ₐ[ℂ] C) (a : A) :
    lift f (mk A a) = f a :=
  DFunLike.congr_fun (lift_comp_mk f) a

/-- Universal property of `CStarAbelianization A`: unital `*`-homomorphisms into any commutative
C*-algebra `C` correspond bijectively to unital `*`-homomorphisms out of `A`. -/
noncomputable def liftEquiv {C : Type*} [CommCStarAlgebra C] :
    (CStarAbelianization A →⋆ₐ[ℂ] C) ≃ (A →⋆ₐ[ℂ] C) where
  toFun g := g.comp (mk A)
  invFun := lift
  left_inv g := by ext a; simp
  right_inv := lift_comp_mk

@[simp, grind =]
theorem liftEquiv_apply {C : Type*} [CommCStarAlgebra C]
    (g : CStarAbelianization A →⋆ₐ[ℂ] C) (a : A) :
    liftEquiv g a = g (mk A a) :=
  rfl

@[simp, grind =]
theorem liftEquiv_symm_mk {C : Type*} [CommCStarAlgebra C] (f : A →⋆ₐ[ℂ] C) (a : A) :
    (liftEquiv.symm f) (mk A a) = f a :=
  lift_mk f a

/-- When `C` is already a commutative unital C*-algebra, `CStarAbelianization C` is canonically
`*`-isomorphic to `C`. -/
noncomputable def equivOfComm (C : Type*) [CommCStarAlgebra C] :
    CStarAbelianization C ≃⋆ₐ[ℂ] C :=
  StarAlgEquiv.ofStarAlgHom (lift (StarAlgHom.id ℂ C)) (mk C)
    (by ext c; simp) (by ext c; simp)

@[simp, grind =]
theorem equivOfComm_mk (C : Type*) [CommCStarAlgebra C] (c : C) :
    equivOfComm C (mk C c) = c :=
  lift_mk (StarAlgHom.id ℂ C) c

@[simp, grind =]
theorem equivOfComm_symm_apply (C : Type*) [CommCStarAlgebra C] (c : C) :
    (equivOfComm C).symm c = mk C c :=
  rfl

variable (A) in
/-- Gelfand realization of `CStarAbelianization A` as continuous complex-valued functions on its
compact Hausdorff character space `WeakDual.characterSpace ℂ (CStarAbelianization A)`. -/
noncomputable def gelfandEquiv :
    CStarAbelianization A ≃⋆ₐ[ℂ] C(WeakDual.characterSpace ℂ (CStarAbelianization A), ℂ) :=
  gelfandStarTransform (CStarAbelianization A)

end CStarAbelianization

end Group.Abelianization

/-! ### 2. Faithfulness of `fullGroupCStarSeminorm` and group C*-abelianization -/

section GroupFaithfulnessAndAbelianization

/-- The maximal C*-seminorm `fullGroupCStarSeminorm` on `GroupAlgebra Γ` is a genuine norm:
`fullGroupCStarSeminorm f = 0 ↔ f = 0`. -/
theorem fullGroupCStarSeminorm_eq_zero_iff {Γ : Type*} [Group Γ] (f : GroupAlgebra Γ) :
    fullGroupCStarSeminorm f = 0 ↔ f = 0 := by
  refine ⟨fun hf ↦ ?_, fun hf ↦ hf ▸ fullGroupCStarSeminorm_zero⟩
  classical
  let φ : GroupAlgebra Γ →⋆ₐ[ℂ] (L2Group Γ →L[ℂ] L2Group Γ) :=
    GroupAlgebra.lift (leftRegularUnitary Γ)
  have hle : ‖φ f‖ ≤ fullGroupCStarSeminorm f :=
    (IsCStarSeminorm.comp_norm φ).le_fullGroupCStarSeminorm f
  have hnorm0 : ‖φ f‖ = 0 := le_antisymm (hle.trans_eq hf) (norm_nonneg _)
  have hφ0 : φ f = 0 := norm_eq_zero.mp hnorm0
  ext g
  rw [GroupAlgebra.coeff_zero]
  let δ₁ : L2Group Γ := lp.single 2 (1 : Γ) (1 : ℂ)
  have heval0 : (φ f δ₁) g = 0 := by rw [hφ0]; simp
  have heval : (φ f δ₁) g = f.coeff g := by
    conv_lhs => rw [GroupAlgebra.eq_sum_support_smul_single_one f]
    rw [map_sum, sum_apply, lp.coeFn_sum, Finset.sum_apply]
    have hterm (h : Γ) :
        ((φ (f.coeff h • GroupAlgebra.single h 1)) δ₁) g =
          if h = g then f.coeff h else 0 := by
      simp only [φ, δ₁, map_smul, GroupAlgebra.lift_single, one_smul, smul_apply,
        lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, leftRegularUnitary_apply_apply,
        lp.single_apply, Pi.single_apply]
      by_cases hhg : h = g
      · subst hhg; simp
      · have hne : h⁻¹ * g ≠ 1 := fun h1 ↦ hhg (eq_of_inv_mul_eq_one h1)
        simp [hhg, hne]
    simp_rw [hterm, Finset.sum_ite_eq']
    by_cases hmem : g ∈ f.support
    · simp only [hmem, ↓reduceIte]
    · simp only [hmem, ↓reduceIte]
      exact (Finsupp.notMem_support_iff.mp hmem).symm
  exact heval.symm.trans heval0

/-- The kernel ideal `fullGroupCStarKernel Γ` in `GroupAlgebra Γ` is trivial (`⊥`). -/
@[simp]
theorem fullGroupCStarKernel_eq_bot (Γ : Type*) [Group Γ] :
    fullGroupCStarKernel Γ = ⊥ := by
  ext f
  rw [mem_fullGroupCStarKernel, fullGroupCStarSeminorm_eq_zero_iff, TwoSidedIdeal.mem_bot]

namespace GroupCStarAlgebra

/-- The canonical `*`-algebra homomorphism `ofGroupAlgebra Γ : GroupAlgebra Γ →⋆ₐ[ℂ]
GroupCStarAlgebra Γ` is injective for every group `Γ`. -/
theorem ofGroupAlgebra_injective (Γ : Type*) [Group Γ] :
    Injective (ofGroupAlgebra Γ) := by
  intro f₁ f₂ h
  have hsub : ofGroupAlgebra Γ (f₁ - f₂) = 0 := by rw [map_sub, h, sub_self]
  have hmem : f₁ - f₂ ∈ fullGroupCStarKernel Γ := (TwoSidedIdeal.mem_ker _).mpr hsub
  rw [fullGroupCStarKernel_eq_bot, TwoSidedIdeal.mem_bot] at hmem
  exact sub_eq_zero.mp hmem

/-- The canonical unitary embedding `ofGroup Γ : Γ →* unitary (GroupCStarAlgebra Γ)` is injective
for every group `Γ`. -/
theorem ofGroup_injective (Γ : Type*) [Group Γ] :
    Injective (ofGroup Γ) :=
  fun _ _ h ↦ injective_canonicalQuotient_ofGroup Γ (congrArg (canonicalQuotient Γ)
    (congrArg Subtype.val h))

/-- A surjective group homomorphism `q : Γ →* Δ` induces a surjective unital `*`-homomorphism
`GroupCStarAlgebra.map q : GroupCStarAlgebra Γ →⋆ₐ[ℂ] GroupCStarAlgebra Δ`. -/
theorem surjective_map_of_surjective {Γ Δ : Type*} [Group Γ] [Group Δ]
    {q : Γ →* Δ} (hq : Surjective q) :
    Surjective (map q) := by
  refine surjective_of_denseRange_starAlgHom (map q) ?_
  refine (denseRange_ofGroupAlgebra (Γ := Δ)).mono ?_
  rintro _ ⟨f, rfl⟩
  induction f using GroupAlgebra.induction_linear with
  | zero => exact ⟨0, map_zero _⟩
  | add x y hx hy =>
    rcases hx with ⟨a, ha⟩
    rcases hy with ⟨b, hb⟩
    exact ⟨a + b, by rw [map_add, map_add, ha, hb]⟩
  | single_case d c =>
    obtain ⟨g, rfl⟩ := hq d
    refine ⟨c • (ofGroup Γ g : GroupCStarAlgebra Γ), ?_⟩
    rw [map_smul, map_ofGroup, coe_ofGroup, ← map_smul, GroupAlgebra.smul_single, mul_one]

/-- When `Γ` is an abelian group, `GroupCStarAlgebra Γ` is a commutative unital C*-algebra. -/
noncomputable instance instCommCStarAlgebra {Γ : Type*} [CommGroup Γ] :
    CommCStarAlgebra (GroupCStarAlgebra Γ) where
  __ := instCStarAlgebra
  mul_comm x y := by
    refine denseRange_ofGroupAlgebra.induction_on x
      (isClosed_eq (continuous_id.mul continuous_const) (continuous_const.mul continuous_id))
      fun a ↦ denseRange_ofGroupAlgebra.induction_on y
        (isClosed_eq (continuous_const.mul continuous_id) (continuous_id.mul continuous_const))
        fun b ↦ ?_
    rw [← map_mul, ← map_mul]
    congr 1
    induction a using GroupAlgebra.induction_linear with
    | zero => simp
    | add a₁ a₂ ha₁ ha₂ => simp [add_mul, mul_add, ha₁, ha₂]
    | single_case g c =>
      induction b using GroupAlgebra.induction_linear with
      | zero => simp
      | add b₁ b₂ hb₁ hb₂ => simp [add_mul, mul_add, hb₁, hb₂]
      | single_case h d =>
        rw [GroupAlgebra.single_mul_single, GroupAlgebra.single_mul_single, mul_comm g h,
          mul_comm c d]

/-- For every group `Γ`, the C*-abelianization `CStarAbelianization (GroupCStarAlgebra Γ)` is
canonically `*`-isomorphic to `GroupCStarAlgebra (_root_.Group.Abelianization Γ)`. -/
noncomputable def abelianizationEquiv (Γ : Type*) [Group Γ] :
    CStarAbelianization (GroupCStarAlgebra Γ) ≃⋆ₐ[ℂ]
      GroupCStarAlgebra (_root_.Group.Abelianization Γ) :=
  let fwd : CStarAbelianization (GroupCStarAlgebra Γ) →⋆ₐ[ℂ]
      GroupCStarAlgebra (_root_.Group.Abelianization Γ) :=
    CStarAbelianization.lift (map _root_.Group.Abelianization.of)
  let ρ : Γ →* unitary (CStarAbelianization (GroupCStarAlgebra Γ)) :=
    (Unitary.map (StarMonoidHom.ofClass
      (CStarAbelianization.mk (GroupCStarAlgebra Γ)))).toMonoidHom.comp (ofGroup Γ)
  let bwd : GroupCStarAlgebra (_root_.Group.Abelianization Γ) →⋆ₐ[ℂ]
      CStarAbelianization (GroupCStarAlgebra Γ) :=
    lift (_root_.Group.Abelianization.lift ρ)
  StarAlgEquiv.ofStarAlgHom fwd bwd
    (by
      refine CStarAbelianization.hom_ext fun x ↦ ?_
      have hcomp : bwd.comp (fwd.comp (CStarAbelianization.mk (GroupCStarAlgebra Γ))) =
          CStarAbelianization.mk (GroupCStarAlgebra Γ) := by
        ext g
        simp [fwd, bwd, ρ]
      exact DFunLike.congr_fun hcomp x)
    (by
      ext x
      obtain ⟨g, rfl⟩ := _root_.QuotientGroup.mk_surjective x
      change fwd (bwd (ofGroup (_root_.Group.Abelianization Γ)
          (_root_.Group.Abelianization.of g))) =
        ofGroup (_root_.Group.Abelianization Γ) (_root_.Group.Abelianization.of g)
      simp [fwd, bwd, ρ])

@[simp, grind =]
theorem abelianizationEquiv_mk_ofGroup (Γ : Type*) [Group Γ] (g : Γ) :
    abelianizationEquiv Γ
        (CStarAbelianization.mk (GroupCStarAlgebra Γ) (ofGroup Γ g)) =
      ofGroup (_root_.Group.Abelianization Γ) (_root_.Group.Abelianization.of g) := by
  simp [abelianizationEquiv]

@[simp, grind =]
theorem abelianizationEquiv_symm_ofGroup_of (Γ : Type*) [Group Γ] (g : Γ) :
    (abelianizationEquiv Γ).symm
        (ofGroup (_root_.Group.Abelianization Γ) (_root_.Group.Abelianization.of g)) =
      CStarAbelianization.mk (GroupCStarAlgebra Γ) (ofGroup Γ g) := by
  simp [abelianizationEquiv]

/-- Non-commutativity witness: `GroupCStarAlgebra (FreeGroup (Fin 2))` is non-commutative. -/
theorem not_mul_comm_freeGroup_fin_two :
    ∃ x y : GroupCStarAlgebra (FreeGroup (Fin 2)), x * y ≠ y * x := by
  let g₀ : FreeGroup (Fin 2) := FreeGroup.of 0
  let g₁ : FreeGroup (Fin 2) := FreeGroup.of 1
  refine ⟨ofGroup _ g₀, ofGroup _ g₁, fun hcomm ↦ ?_⟩
  have hgrp : g₀ * g₁ = g₁ * g₀ := by
    apply ofGroup_injective (FreeGroup (Fin 2))
    ext
    simpa only [map_mul, Submonoid.coe_mul] using hcomm
  let σ₀ : Equiv.Perm (Fin 3) := Equiv.swap 0 1
  let σ₁ : Equiv.Perm (Fin 3) := Equiv.swap 1 2
  let φ : FreeGroup (Fin 2) →* Equiv.Perm (Fin 3) :=
    FreeGroup.lift fun i : Fin 2 ↦ if i = 0 then σ₀ else σ₁
  have hperm := congrArg (fun p : Equiv.Perm (Fin 3) ↦ p 0) (congrArg φ hgrp)
  have hφ0 : φ g₀ = σ₀ := by simp [φ, g₀]
  have hφ1 : φ g₁ = σ₁ := by simp [φ, g₁]
  rw [map_mul, map_mul, hφ0, hφ1] at hperm
  revert hperm
  decide

end GroupCStarAlgebra

end GroupFaithfulnessAndAbelianization

/-! ### 3. Gelfand–Fourier–Pontryagin isomorphism for discrete abelian groups -/

namespace GroupCStarAlgebra

section FourierPontryagin

variable (Γ : Type*) [CommGroup Γ] [TopologicalSpace Γ] [DiscreteTopology Γ]

private lemma circle_star_mul_self (z : Circle) :
    star (z : ℂ) * (z : ℂ) = 1 := by
  rw [Complex.star_def, ← Circle.coe_inv_eq_conj, ← Circle.coe_mul, inv_mul_cancel,
    Circle.coe_one]

private lemma circle_mul_star_self (z : Circle) :
    (z : ℂ) * star (z : ℂ) = 1 := by
  rw [mul_comm, circle_star_mul_self]

omit [DiscreteTopology Γ] in
/-- Unitary representation `Γ →* unitary C(PontryaginDual Γ, ℂ)` given by point evaluation
`g ↦ (χ ↦ χ g)`. -/
noncomputable def evalUnitaryHom : Γ →* unitary C(PontryaginDual Γ, ℂ) where
  toFun g :=
    ⟨⟨fun χ ↦ ((χ g : Circle) : ℂ),
        continuous_subtype_val.comp (continuous_eval_const (F := Γ →ₜ* Circle) g)⟩, by
      rw [Unitary.mem_iff]
      exact ⟨ContinuousMap.ext fun χ ↦ circle_star_mul_self (χ g),
        ContinuousMap.ext fun χ ↦ circle_mul_star_self (χ g)⟩⟩
  map_one' := by ext χ; simp
  map_mul' g h := by ext χ; simp

/-- Canonical Gelfand–Fourier `*`-homomorphism `GroupCStarAlgebra Γ →⋆ₐ[ℂ] C(PontryaginDual Γ, ℂ)`
sending `ofGroup Γ g` to the evaluation character `χ ↦ χ g`. -/
noncomputable def fourierPontryaginHom :
    GroupCStarAlgebra Γ →⋆ₐ[ℂ] C(PontryaginDual Γ, ℂ) :=
  lift (evalUnitaryHom Γ)

@[simp, grind =]
theorem fourierPontryaginHom_ofGroup (g : Γ) (χ : PontryaginDual Γ) :
    fourierPontryaginHom Γ (ofGroup Γ g) χ = ((χ g : Circle) : ℂ) := by
  change (lift (evalUnitaryHom Γ) (ofGroup Γ g) : C(PontryaginDual Γ, ℂ)) χ = _
  rw [lift_ofGroup]
  rfl

private noncomputable def pontryaginToCharacterSpace (χ : PontryaginDual Γ) :
    WeakDual.characterSpace ℂ (GroupCStarAlgebra Γ) :=
  let φ : GroupCStarAlgebra Γ →⋆ₐ[ℂ] ℂ :=
    (ContinuousMap.evalStarAlgHom ℂ ℂ χ).comp (fourierPontryaginHom Γ)
  have hcont : Continuous φ :=
    NonUnitalStarAlgHom.instContinuousLinearMapClassComplex.map_continuous
      φ.toNonUnitalStarAlgHom
  let ψ : WeakDual ℂ (GroupCStarAlgebra Γ) := { toLinearMap := φ.toLinearMap, cont := hcont }
  ⟨ψ, by
    rw [WeakDual.CharacterSpace.eq_set_map_one_map_mul]
    exact ⟨map_one φ, fun a b ↦ map_mul φ a b⟩⟩

private lemma pontryaginToCharacterSpace_apply (χ : PontryaginDual Γ) (a : GroupCStarAlgebra Γ) :
    pontryaginToCharacterSpace Γ χ a = fourierPontryaginHom Γ a χ :=
  rfl

private lemma continuous_pontryaginToCharacterSpace :
    Continuous (pontryaginToCharacterSpace Γ) :=
  Continuous.subtype_mk
    (WeakDual.continuous_of_continuous_eval fun a ↦ (fourierPontryaginHom Γ a).continuous) _

private lemma bijective_pontryaginToCharacterSpace :
    Bijective (pontryaginToCharacterSpace Γ) := by
  refine ⟨fun χ₁ χ₂ h ↦ ?_, fun ω ↦ ?_⟩
  · ext g
    have hg : pontryaginToCharacterSpace Γ χ₁ (ofGroup Γ g) =
        pontryaginToCharacterSpace Γ χ₂ (ofGroup Γ g) :=
      congrArg (fun ψ : WeakDual.characterSpace ℂ (GroupCStarAlgebra Γ) ↦
        ψ (ofGroup Γ g : GroupCStarAlgebra Γ)) h
    simpa only [pontryaginToCharacterSpace_apply, fourierPontryaginHom_ofGroup] using hg
  · let ωHom : GroupCStarAlgebra Γ →⋆ₐ[ℂ] ℂ :=
      { WeakDual.CharacterSpace.toAlgHom ω with
        map_star' := fun a ↦ map_star ω a }
    have hnorm (g : Γ) : ‖ωHom (ofGroup Γ g : GroupCStarAlgebra Γ)‖ = 1 := by
      have hsq : star (ωHom (ofGroup Γ g : GroupCStarAlgebra Γ)) *
          ωHom (ofGroup Γ g : GroupCStarAlgebra Γ) = 1 := by
        rw [← map_star, ← map_mul, (Unitary.mem_iff.mp (ofGroup Γ g).2).1, map_one]
      have hn : ‖ωHom (ofGroup Γ g : GroupCStarAlgebra Γ)‖ ^ 2 = 1 := by
        calc ‖ωHom (ofGroup Γ g : GroupCStarAlgebra Γ)‖ ^ 2
            = ‖star (ωHom (ofGroup Γ g : GroupCStarAlgebra Γ)) *
                ωHom (ofGroup Γ g : GroupCStarAlgebra Γ)‖ := by
                rw [CStarRing.norm_star_mul_self, sq]
          _ = 1 := by rw [hsq, norm_one]
      nlinarith [norm_nonneg (ωHom (ofGroup Γ g : GroupCStarAlgebra Γ))]
    let χ : PontryaginDual Γ :=
      { toFun := fun g ↦ ⟨ωHom (ofGroup Γ g : GroupCStarAlgebra Γ),
          mem_sphere_zero_iff_norm.mpr (hnorm g)⟩
        map_one' := by ext; exact map_one ωHom
        map_mul' := fun g h ↦ by
          ext
          simp only [map_mul, Submonoid.coe_mul]
          rfl
        continuous_toFun := continuous_of_discreteTopology }
    refine ⟨χ, Subtype.ext (ContinuousLinearMap.ext fun a ↦ ?_)⟩
    have hEqHom : (ContinuousMap.evalStarAlgHom ℂ ℂ χ).comp (fourierPontryaginHom Γ) = ωHom := by
      ext g
      exact fourierPontryaginHom_ofGroup Γ g χ
    exact DFunLike.congr_fun hEqHom a

/-- **Gelfand–Fourier–Pontryagin isomorphism**: for every discrete abelian group `Γ`, the full
group C*-algebra `GroupCStarAlgebra Γ` is canonically `*`-isomorphic to `C(PontryaginDual Γ, ℂ)`. -/
noncomputable def fourierPontryaginEquiv :
    GroupCStarAlgebra Γ ≃⋆ₐ[ℂ] C(PontryaginDual Γ, ℂ) :=
  StarAlgEquiv.ofBijective (fourierPontryaginHom Γ) (by
    let eEquiv : PontryaginDual Γ ≃ WeakDual.characterSpace ℂ (GroupCStarAlgebra Γ) :=
      Equiv.ofBijective _ (bijective_pontryaginToCharacterSpace Γ)
    have hc : Continuous eEquiv := continuous_pontryaginToCharacterSpace Γ
    let eHomeo : PontryaginDual Γ ≃ₜ WeakDual.characterSpace ℂ (GroupCStarAlgebra Γ) :=
      hc.homeoOfEquivCompactToT2 (f := eEquiv)
    let pull : C(WeakDual.characterSpace ℂ (GroupCStarAlgebra Γ), ℂ) ≃⋆ₐ[ℂ]
        C(PontryaginDual Γ, ℂ) :=
      Homeomorph.compStarAlgEquiv' ℂ ℂ eHomeo
    have hcomp : pull.toStarAlgHom.comp (gelfandStarTransform (GroupCStarAlgebra Γ)).toStarAlgHom =
        fourierPontryaginHom Γ :=
      StarAlgHom.ext fun a ↦ ContinuousMap.ext fun χ ↦ (pontryaginToCharacterSpace_apply Γ χ a).symm
    rw [← hcomp]
    exact pull.bijective.comp (gelfandStarTransform (GroupCStarAlgebra Γ)).bijective)

@[simp, grind =]
theorem fourierPontryaginEquiv_apply (a : GroupCStarAlgebra Γ) :
    fourierPontryaginEquiv Γ a = fourierPontryaginHom Γ a :=
  rfl

@[grind =]
theorem fourierPontryaginEquiv_ofGroup (g : Γ) (χ : PontryaginDual Γ) :
    fourierPontryaginEquiv Γ (ofGroup Γ g) χ = ((χ g : Circle) : ℂ) :=
  fourierPontryaginHom_ofGroup Γ g χ

end FourierPontryagin

section ConcreteInstantiations

/-- Coordinatewise topological monoid isomorphism `(∀ i, A i) ≃ₜ* (∀ i, B i)`. -/
def piCongrRightContinuousMulEquiv {ι : Type*} {A B : ι → Type*}
    [∀ i, Monoid (A i)] [∀ i, TopologicalSpace (A i)]
    [∀ i, Monoid (B i)] [∀ i, TopologicalSpace (B i)]
    (e : ∀ i, A i ≃ₜ* B i) : (∀ i, A i) ≃ₜ* (∀ i, B i) where
  toFun f i := e i (f i)
  invFun g i := (e i).symm (g i)
  left_inv f := funext fun i ↦ (e i).symm_apply_apply (f i)
  right_inv g := funext fun i ↦ (e i).apply_symm_apply (g i)
  map_mul' f g := funext fun i ↦ map_mul (e i) (f i) (g i)
  continuous_toFun := continuous_pi fun i ↦ (e i).continuous.comp (continuous_apply i)
  continuous_invFun := continuous_pi fun i ↦ (e i).symm.continuous.comp (continuous_apply i)

/-- Concrete instantiation for `ℤ^N`: `GroupCStarAlgebra (Fin N → Multiplicative ℤ)` is canonically
`*`-isomorphic to `C(Fin N → Circle, ℂ)` on the `N`-torus `Circle^N`. -/
noncomputable def freeAbelianFinTorusEquiv (N : ℕ) :
    GroupCStarAlgebra (Fin N → Multiplicative ℤ) ≃⋆ₐ[ℂ] C(Fin N → Circle, ℂ) :=
  let eDual : (Fin N → Circle) ≃ₜ* PontryaginDual (Fin N → Multiplicative ℤ) :=
    (piCongrRightContinuousMulEquiv fun _ : Fin N ↦ TauCeti.circleEquivPontryaginDualInt).trans
      (PontryaginDual.piMulEquiv (fun _ : Fin N ↦ Multiplicative ℤ)).symm
  (fourierPontryaginEquiv (Fin N → Multiplicative ℤ)).trans
    (Homeomorph.compStarAlgEquiv' ℂ ℂ eDual.toHomeomorph)

/-- Pontryagin self-duality of the discrete cyclic group `Multiplicative (ZMod 2)` of order `2`. -/
noncomputable def zmodTwoEquivPontryaginDual :
    Multiplicative (ZMod 2) ≃ₜ* PontryaginDual (Multiplicative (ZMod 2)) := by
  classical
  let negOne : Circle := ⟨-1, mem_sphere_zero_iff_norm.mpr (by norm_num)⟩
  have hnegOne_sq : negOne * negOne = 1 :=
    Subtype.ext (by change (-1 : ℂ) * (-1 : ℂ) = 1; norm_num)
  have hne : negOne ≠ 1 := fun h ↦ by
    have hc : (-1 : ℂ) = 1 := congrArg Subtype.val h
    norm_num at hc
  have hz2 (a : ZMod 2) : a = 0 ∨ a = 1 :=
    match a with
    | 0 => Or.inl rfl
    | 1 => Or.inr rfl
  let charFun : ZMod 2 → ZMod 2 → Circle := fun a b ↦ cond ((a * b).val == 0) 1 negOne
  have hc0 (b : ZMod 2) : charFun 0 b = 1 := by rcases hz2 b with rfl | rfl <;> rfl
  have hc10 : charFun 1 0 = 1 := rfl
  have hc11 : charFun 1 1 = negOne := rfl
  have hchar_comm (a b : ZMod 2) : charFun a b = charFun b a := by simp only [charFun, mul_comm]
  have hchar_add (a b₁ b₂ : ZMod 2) : charFun a (b₁ + b₂) = charFun a b₁ * charFun a b₂ := by
    rcases hz2 a with rfl | rfl
    · rw [hc0, hc0, hc0, mul_one]
    · rcases hz2 b₁ with rfl | rfl <;> rcases hz2 b₂ with rfl | rfl
      · change charFun 1 0 = charFun 1 0 * charFun 1 0; rw [hc10, mul_one]
      · change charFun 1 1 = charFun 1 0 * charFun 1 1; rw [hc10, one_mul]
      · change charFun 1 1 = charFun 1 1 * charFun 1 0; rw [hc10, mul_one]
      · change charFun 1 0 = charFun 1 1 * charFun 1 1; rw [hc10, hc11, hnegOne_sq]
  let charOf : Multiplicative (ZMod 2) → PontryaginDual (Multiplicative (ZMod 2)) := fun x ↦
    { toFun := fun y ↦ charFun x.toAdd y.toAdd
      map_one' := by
        obtain ⟨a, rfl⟩ := Multiplicative.ofAdd.surjective x
        change charFun a 0 = 1
        rw [hchar_comm, hc0]
      map_mul' := fun y₁ y₂ ↦ by
        obtain ⟨a, rfl⟩ := Multiplicative.ofAdd.surjective x
        obtain ⟨b₁, rfl⟩ := Multiplicative.ofAdd.surjective y₁
        obtain ⟨b₂, rfl⟩ := Multiplicative.ofAdd.surjective y₂
        exact hchar_add a b₁ b₂
      continuous_toFun := continuous_of_discreteTopology }
  let invOf : PontryaginDual (Multiplicative (ZMod 2)) → Multiplicative (ZMod 2) := fun χ ↦
    if χ (Multiplicative.ofAdd 1) = 1 then Multiplicative.ofAdd 0 else Multiplicative.ofAdd 1
  have hleft : LeftInverse invOf charOf := fun x ↦ by
    obtain ⟨a, rfl⟩ := Multiplicative.ofAdd.surjective x
    rcases hz2 a with rfl | rfl
    · change (if charFun 0 1 = 1 then Multiplicative.ofAdd 0 else Multiplicative.ofAdd 1) =
        Multiplicative.ofAdd 0
      simp only [hc0, ↓reduceIte]
    · change (if charFun 1 1 = 1 then Multiplicative.ofAdd 0 else Multiplicative.ofAdd 1) =
        Multiplicative.ofAdd 1
      simp only [hc11, hne, ↓reduceIte]
  have hright : RightInverse invOf charOf := fun χ ↦ by
    refine PontryaginDual.ext fun y ↦ ?_
    obtain ⟨b, rfl⟩ := Multiplicative.ofAdd.surjective y
    set w : Circle := χ (Multiplicative.ofAdd 1)
    have hw_sq : w * w = 1 := by
      change χ (Multiplicative.ofAdd 1) * χ (Multiplicative.ofAdd 1) = 1
      rw [← map_mul]
      have h11 : Multiplicative.ofAdd (1 : ZMod 2) * Multiplicative.ofAdd (1 : ZMod 2) = 1 := by
        rw [← ofAdd_add]
        decide
      rw [h11, map_one]
    have hw_cases : w = 1 ∨ w = negOne := by
      have hc : (w : ℂ) * (w : ℂ) = 1 := by simpa using congrArg Subtype.val hw_sq
      have hsub : ((w : ℂ) - 1) * ((w : ℂ) + 1) = 0 := by linear_combination hc
      rcases mul_eq_zero.mp hsub with h1 | h2
      · left; exact Subtype.ext (sub_eq_zero.mp h1)
      · right; exact Subtype.ext (eq_neg_of_add_eq_zero_left h2)
    rcases hw_cases with hw | hw
    · rcases hz2 b with rfl | rfl
      · exact (map_one (charOf (invOf χ))).trans (map_one χ).symm
      · have hinv : invOf χ = Multiplicative.ofAdd 0 := by simp [invOf, w, hw]
        rw [hinv]
        change charFun 0 1 = w
        rw [hc0, hw]
    · have hw_ne : w ≠ 1 := hw ▸ hne
      rcases hz2 b with rfl | rfl
      · exact (map_one (charOf (invOf χ))).trans (map_one χ).symm
      · have hinv : invOf χ = Multiplicative.ofAdd 1 := by simp [invOf, w, hw_ne]
        rw [hinv]
        change charFun 1 1 = w
        rw [hc11, hw]
  let eMul : Multiplicative (ZMod 2) ≃* PontryaginDual (Multiplicative (ZMod 2)) :=
    { toFun := charOf
      invFun := invOf
      left_inv := hleft
      right_inv := hright
      map_mul' := fun x₁ x₂ ↦ PontryaginDual.ext fun y ↦ by
        obtain ⟨a₁, rfl⟩ := Multiplicative.ofAdd.surjective x₁
        obtain ⟨a₂, rfl⟩ := Multiplicative.ofAdd.surjective x₂
        obtain ⟨b, rfl⟩ := Multiplicative.ofAdd.surjective y
        change charFun (a₁ + a₂) b = charFun a₁ b * charFun a₂ b
        rw [hchar_comm (a₁ + a₂) b, hchar_comm a₁ b, hchar_comm a₂ b]
        exact hchar_add b a₁ a₂ }
  have hc : Continuous eMul := continuous_of_discreteTopology
  let eHomeo := hc.homeoOfEquivCompactToT2 (f := eMul.toEquiv)
  exact
    { eMul with
      continuous_toFun := hc
      continuous_invFun := eHomeo.symm.continuous }

/-- Concrete instantiation for `(ℤ/2ℤ)^N`:
`GroupCStarAlgebra (Fin N → Multiplicative (ZMod 2))` is canonically `*`-isomorphic to
`C(Fin N → Multiplicative (ZMod 2), ℂ)` on the discrete cube `{±1}^N`. -/
noncomputable def freeZModTwoCubeEquiv (N : ℕ) :
    GroupCStarAlgebra (Fin N → Multiplicative (ZMod 2)) ≃⋆ₐ[ℂ]
      C(Fin N → Multiplicative (ZMod 2), ℂ) :=
  let eDual : (Fin N → Multiplicative (ZMod 2)) ≃ₜ*
      PontryaginDual (Fin N → Multiplicative (ZMod 2)) :=
    (piCongrRightContinuousMulEquiv fun _ : Fin N ↦ zmodTwoEquivPontryaginDual).trans
      (PontryaginDual.piMulEquiv (fun _ : Fin N ↦ Multiplicative (ZMod 2))).symm
  (fourierPontryaginEquiv (Fin N → Multiplicative (ZMod 2))).trans
    (Homeomorph.compStarAlgEquiv' ℂ ℂ eDual.toHomeomorph)

end ConcreteInstantiations

end GroupCStarAlgebra

end CStarAlgebra
