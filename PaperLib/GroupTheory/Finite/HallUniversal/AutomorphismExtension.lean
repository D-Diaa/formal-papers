/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.GroupTheory.Finite.HallUniversal.Basic
public import Mathlib.GroupTheory.FreeGroup.Basic

import Mathlib.Data.ZMod.Basic
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Paolini–Shelah Automorphism Extension for Hall's Universal Locally Finite Group

This module develops Gianluca Paolini and Saharon Shelah's automorphism extension theorem (2018,
Theorem 4): every countable locally finite group `G` embeds as a subgroup
`G' ≤ PaperLib.Group.HallGroup` ($\mathbb{H}$) such that every automorphism of `G'` extends
functorially to an automorphism of `PaperLib.Group.HallGroup` via an injective group homomorphism
`MulAut G' →* MulAut PaperLib.Group.HallGroup`. All results are proved unconditionally under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

- `PaperLib.Group.RightCoset`, `PaperLib.Group.RightCosetSection`,
  `PaperLib.Group.cosetPermSubgroup`, `PaperLib.Group.instIsLocallyFiniteCosetPermSubgroup`,
  `PaperLib.Group.cosetPermLeftReg`, `PaperLib.Group.cosetPermConjAut`,
  `PaperLib.Group.sectionPermHom`: bounded-coset permutations and right-coset section
  representations.
- `PaperLib.Group.EquivariantLFExt`, `PaperLib.Group.EquivariantLFExt.inlHom`,
  `PaperLib.Group.EquivariantLFExt.inrHom`, `PaperLib.Group.EquivariantLFExt.univHom`,
  `PaperLib.Group.EquivariantLFExt.mapAut`: canonical countable locally finite
  $\mathrm{Aut}(K)$-equivariant one-step extension $E(K)$.

## Main results

- `PaperLib.Group.sectionPermHom_injective`, `PaperLib.Group.sectionPermHom_toPerm`,
  `PaperLib.Group.cosetPermConjAut_sectionPermHom_pullback`: section representation injectivity,
  compatibility, and automorphism transport for bounded-coset permutations.
- `PaperLib.Group.EquivariantLFExt.inlHom_injective`,
  `PaperLib.Group.EquivariantLFExt.instCountable`,
  `PaperLib.Group.EquivariantLFExt.instIsLocallyFinite`,
  `PaperLib.Group.EquivariantLFExt.isUniversalForFiniteGroups`,
  `PaperLib.Group.EquivariantLFExt.exists_conj_inlHom_of_mulEquiv`,
  `PaperLib.Group.EquivariantLFExt.mapAut_inlHom`,
  `PaperLib.Group.EquivariantLFExt.mapAut_injective`: countability, local finiteness, finite
  universality, subgroup-isomorphism conjugation, and functorial automorphism extension for $E(K)$.
- `PaperLib.Group.HallGroup.exists_injective_monoidHom_aut_extension`,
  `PaperLib.Group.HallGroup.exists_subgroup_mulEquiv_aut_extension`,
  `PaperLib.Group.HallGroup.not_isMulCommutative_mulAut`: Paolini–Shelah automorphism extension
  theorem and non-commutativity of `MulAut PaperLib.Group.HallGroup`.

## References

- G. Paolini and S. Shelah, *The automorphism group of Hall's universal group*, Proc. Amer. Math.
  Soc. **146** (2018), no. 4, 1439–1445, `doi:10.1090/proc/13836`.
- P. Hall, *Some Constructions for Locally Finite Groups*, J. London Math. Soc. **s1-34** (1959),
  no. 3, 305–319, `doi:10.1112/jlms/s1-34.3.305`.
- O. H. Kegel and B. A. F. Wehrfritz, *Locally Finite Groups*, North-Holland Mathematical Library
  **3**, North-Holland, Amsterdam, 1973, ISBN 978-0-7204-2104-0.
- D. J. S. Robinson, *A Course in the Theory of Groups*, 2nd ed., Graduate Texts in Mathematics
  **80**, Springer-Verlag, New York, 1996, `doi:10.1007/978-1-4419-8594-1`,
  ISBN 978-0-387-94461-6.
-/

public section
universe u

namespace PaperLib
namespace Group

open scoped IsLocallyFinite

/-! ### 1. Bounded-Coset Permutations and Right-Coset-Section Actions -/

section CosetPerm
private noncomputable def mulEquivRange {A B : Type*} [Group A] [Group B]
    (f : A →* B) (hf : Function.Injective f) : A ≃* f.range :=
  MulEquiv.ofBijective f.rangeRestrict
    ⟨fun _ _ h ↦ hf (congr_arg Subtype.val h), f.rangeRestrict_surjective⟩

private noncomputable def comapMulEquivOfSubsetRange {A B : Type*} [Group A] [Group B]
    (f : A →* B) (hf : Function.Injective f) (H : Subgroup B)
    (hH : ∀ y : H, ∃ a : A, f a = y.1) : H.comap f ≃* H :=
  MulEquiv.ofBijective
    ({ toFun := fun a ↦ ⟨f a.1, a.2⟩, map_one' := Subtype.ext (map_one f)
       map_mul' := fun a b ↦ Subtype.ext (map_mul f a.1 b.1) } : H.comap f →* H)
    ⟨fun _ _ h ↦ Subtype.ext (hf (congr_arg Subtype.val h)),
     fun y ↦ let ⟨a, ha⟩ := hH y; ⟨⟨a, by change f a ∈ H; rw [ha]; exact y.2⟩, Subtype.ext ha⟩⟩

/-- Computable isomorphism `A ≃* A.map α.toMonoidHom` induced by `α : MulAut K`. -/
def autSubgroupEquiv {K : Type*} [Group K] (α : MulAut K) (A : Subgroup K) :
    A ≃* A.map α.toMonoidHom where
  toFun a := ⟨α a.1, ⟨a.1, a.2, rfl⟩⟩
  invFun b := ⟨α.symm b.1, by rcases b.2 with ⟨a, ha, hab⟩; rw [← hab]; simpa using ha⟩
  left_inv a := Subtype.ext (α.symm_apply_apply a.1)
  right_inv b := Subtype.ext (α.apply_symm_apply b.1)
  map_mul' a₁ a₂ := Subtype.ext (map_mul α a₁.1 a₂.1)

theorem coe_autSubgroupEquiv_apply {K : Type*} [Group K] (α : MulAut K) (A : Subgroup K)
    (a : A) : (autSubgroupEquiv α A a : K) = α a.1 := by rfl

/-- Right-coset equivalence relation `x * y⁻¹ ∈ M` on `K` for a subgroup `M ≤ K`. -/
def rightCosetRel {K : Type*} [Group K] (M : Subgroup K) : Setoid K where
  r x y := x * y⁻¹ ∈ M
  iseqv := ⟨fun x ↦ by simp, fun h ↦ by simpa using inv_mem h,
    fun h₁ h₂ ↦ by simpa [mul_assoc] using mul_mem h₁ h₂⟩

theorem rightCosetRel_iff {K : Type*} [Group K] (M : Subgroup K) {x y : K} :
    (rightCosetRel M).r x y ↔ x * y⁻¹ ∈ M := by rfl

/-- The quotient `M \ K` of right cosets `{M x | x ∈ K}` of a subgroup `M ≤ K`. -/
@[expose] def RightCoset {K : Type*} [Group K] (M : Subgroup K) : Type _ :=
  Quotient (rightCosetRel M)

/-- A right-coset section of `M ≤ K` selecting `toFun q ∈ q` in each `q : RightCoset M`. -/
structure RightCosetSection {K : Type*} [Group K] (M : Subgroup K) where
  /-- Representative chosen in each right coset `q`. -/
  toFun : RightCoset M → K
  /-- Every chosen representative projects back to its coset `q`. -/
  mk_toFun : ∀ q : RightCoset M, (⟦toFun q⟧ : RightCoset M) = q

/-- Every subgroup `M ≤ K` admits a right-coset section via `Quotient.out`. -/
noncomputable instance instInhabitedRightCosetSection {K : Type*} [Group K] (M : Subgroup K) :
    Inhabited (RightCosetSection M) := ⟨⟨Quotient.out, Quotient.out_eq⟩⟩

/-- Coset-factorization bijection `M × RightCoset M ≃ K` sending `(m, q)` to `m.1 * s.toFun q`. -/
def cosetSectionEquiv {K : Type*} [Group K] (M : Subgroup K) (s : RightCosetSection M) :
    M × RightCoset M ≃ K where
  toFun p := p.1.1 * s.toFun p.2
  invFun x := (⟨x * (s.toFun (⟦x⟧ : RightCoset M))⁻¹,
    Quotient.exact (s.mk_toFun (⟦x⟧ : RightCoset M)).symm⟩, (⟦x⟧ : RightCoset M))
  left_inv := fun ⟨m, q⟩ ↦ by
    have hq : (⟦m.1 * s.toFun q⟧ : RightCoset M) = q := by
      conv_rhs => rw [← s.mk_toFun q]
      exact Quotient.sound
        (show (m.1 * s.toFun q) * (s.toFun q)⁻¹ ∈ M by rw [mul_inv_cancel_right]; exact m.2)
    ext; · dsimp only; rw [hq, mul_inv_cancel_right]
    · exact hq
  right_inv x := inv_mul_cancel_right x _

@[simp] theorem cosetSectionEquiv_apply {K : Type*} [Group K] (M : Subgroup K)
    (s : RightCosetSection M) (m : M) (q : RightCoset M) :
    cosetSectionEquiv M s (m, q) = m.1 * s.toFun q := by rfl

private def cosetBlockSubgroup {K : Type*} [Group K] (M : Subgroup K) :
    Subgroup (Equiv.Perm K) where
  carrier := {σ : Equiv.Perm K | ∀ x : K, σ x * x⁻¹ ∈ M}
  one_mem' x := by simp
  mul_mem' {σ₁ σ₂} h₁ h₂ x := by simpa [mul_assoc] using mul_mem (h₁ (σ₂ x)) (h₂ x)
  inv_mem' {σ} h x := by simpa using inv_mem (h (σ⁻¹ x))

private noncomputable def cosetBlockRestrict {K : Type*} [Group K] (M : Subgroup K) :
    cosetBlockSubgroup M →* (RightCoset M → Equiv.Perm M) :=
  let s₀ : RightCosetSection M := default; let β := cosetSectionEquiv M s₀
  have hq : ∀ (σ : Equiv.Perm K), (∀ x, σ x * x⁻¹ ∈ M) →
      ∀ (m : M) (q : RightCoset M), (β.symm (σ (β (m, q)))).2 = q := fun σ hσ m q ↦ by
    change (⟦σ (m.1 * s₀.toFun q)⟧ : RightCoset M) = q
    have h₁ : (⟦σ (m.1 * s₀.toFun q)⟧ : RightCoset M) = ⟦m.1 * s₀.toFun q⟧ :=
      Quotient.sound (hσ (m.1 * s₀.toFun q))
    have h₂ : (⟦m.1 * s₀.toFun q⟧ : RightCoset M) = ⟦s₀.toFun q⟧ := Quotient.sound
      (show (m.1 * s₀.toFun q) * (s₀.toFun q)⁻¹ ∈ M by rw [mul_inv_cancel_right]; exact m.2)
    exact (h₁.trans h₂).trans (s₀.mk_toFun q)
  have hβ_eq : ∀ (σ : Equiv.Perm K), (∀ x, σ x * x⁻¹ ∈ M) → ∀ (m : M) (q : RightCoset M),
      β ((β.symm (σ (β (m, q)))).1, q) = σ (β (m, q)) := fun σ hσ m q ↦ by
    have hp : ((β.symm (σ (β (m, q)))).1, q) = β.symm (σ (β (m, q))) :=
      Prod.ext rfl (hq σ hσ m q).symm
    rw [hp]; exact β.apply_symm_apply _
  { toFun := fun σ q ↦
      { toFun := fun m ↦ (β.symm (σ.1 (β (m, q)))).1
        invFun := fun m ↦ (β.symm (σ.1⁻¹ (β (m, q)))).1
        left_inv := fun m ↦ by
          dsimp only
          have h' : σ.1⁻¹ (β ((β.symm (σ.1 (β (m, q)))).1, q)) = β (m, q) := by
            rw [hβ_eq σ.1 σ.2 m q]; exact σ.1.symm_apply_apply _
          rw [h']; exact congr_arg Prod.fst (β.symm_apply_apply (m, q))
        right_inv := fun m ↦ by
          dsimp only
          have h' : σ.1 (β ((β.symm (σ.1⁻¹ (β (m, q)))).1, q)) = β (m, q) := by
            rw [hβ_eq σ.1⁻¹ ((cosetBlockSubgroup M).inv_mem σ.2) m q]
            exact σ.1.apply_symm_apply _
          rw [h']; exact congr_arg Prod.fst (β.symm_apply_apply (m, q)) }
    map_one' := by
      ext q m; exact congr_arg Subtype.val (congr_arg Prod.fst (β.symm_apply_apply (m, q)))
    map_mul' := fun σ₁ σ₂ ↦ by
      ext q m; exact congr_arg Subtype.val (by simp [Equiv.Perm.coe_mul, hβ_eq σ₂.1 σ₂.2 m q]) }

private theorem cosetBlockRestrict_injective {K : Type*} [Group K] (M : Subgroup K) :
    Function.Injective (cosetBlockRestrict M) := by
  let s₀ : RightCosetSection M := default; let β := cosetSectionEquiv M s₀
  intro σ₁ σ₂ h; ext x; obtain ⟨⟨m, q⟩, rfl⟩ := β.surjective x
  have h₁ : (⟦σ₁.1 (β (m, q))⟧ : RightCoset M) = q := by
    have a : (⟦σ₁.1 (m.1 * s₀.toFun q)⟧ : RightCoset M) = ⟦m.1 * s₀.toFun q⟧ :=
      Quotient.sound (σ₁.2 _)
    have b : (⟦m.1 * s₀.toFun q⟧ : RightCoset M) = ⟦s₀.toFun q⟧ := Quotient.sound
      (show (m.1 * s₀.toFun q) * (s₀.toFun q)⁻¹ ∈ M by rw [mul_inv_cancel_right]; exact m.2)
    exact (a.trans b).trans (s₀.mk_toFun q)
  have h₂ : (⟦σ₂.1 (β (m, q))⟧ : RightCoset M) = q := by
    have a : (⟦σ₂.1 (m.1 * s₀.toFun q)⟧ : RightCoset M) = ⟦m.1 * s₀.toFun q⟧ :=
      Quotient.sound (σ₂.2 _)
    have b : (⟦m.1 * s₀.toFun q⟧ : RightCoset M) = ⟦s₀.toFun q⟧ := Quotient.sound
      (show (m.1 * s₀.toFun q) * (s₀.toFun q)⁻¹ ∈ M by rw [mul_inv_cancel_right]; exact m.2)
    exact (a.trans b).trans (s₀.mk_toFun q)
  have hfst : (β.symm (σ₁.1 (β (m, q)))).1 = (β.symm (σ₂.1 (β (m, q)))).1 :=
    Equiv.congr_fun (congr_fun h q) m
  exact β.symm.injective (Prod.ext hfst (h₁.trans h₂.symm))

/-- The bounded-coset permutation group $\mathrm{Sym}_{\mathrm{cos}}(K) \le \mathrm{Sym}(K)$ of a
locally finite group `K`, consisting of permutations preserving right cosets of some finite subgroup
`M ≤ K`. -/
def cosetPermSubgroup (K : Type*) [Group K] [TauCeti.Group.IsLocallyFinite K] :
    Subgroup (Equiv.Perm K) where
  carrier := {σ : Equiv.Perm K | ∃ M : Subgroup K, Finite M ∧ ∀ x : K, σ x * x⁻¹ ∈ M}
  one_mem' := ⟨⊥, inferInstance, fun x ↦ by simp⟩
  mul_mem' := by
    rintro σ₁ σ₂ ⟨M₁, hM₁, h₁⟩ ⟨M₂, hM₂, h₂⟩
    let M : Subgroup K := Subgroup.closure ((M₁ : Set K) ∪ (M₂ : Set K))
    have : Finite M := TauCeti.Group.IsLocallyFinite.finite_closure _
      ((Set.toFinite (M₁ : Set K)).union (Set.toFinite (M₂ : Set K)))
    refine ⟨M, inferInstance, fun x ↦ ?_⟩
    have p₁ : σ₁ (σ₂ x) * (σ₂ x)⁻¹ ∈ M := Subgroup.subset_closure (Or.inl (h₁ (σ₂ x)))
    have p₂ : σ₂ x * x⁻¹ ∈ M := Subgroup.subset_closure (Or.inr (h₂ x))
    simpa [mul_assoc] using mul_mem p₁ p₂
  inv_mem' := by rintro σ ⟨M, hM, h⟩; exact ⟨M, hM, fun x ↦ by simpa using inv_mem (h (σ⁻¹ x))⟩

theorem mem_cosetPermSubgroup_iff {K : Type*} [Group K]
    [TauCeti.Group.IsLocallyFinite K] {σ : Equiv.Perm K} :
    σ ∈ cosetPermSubgroup K ↔ ∃ M : Subgroup K, Finite M ∧ ∀ x : K, σ x * x⁻¹ ∈ M := by rfl

/-- Local finiteness of `cosetPermSubgroup K` for any locally finite group `K`. -/
instance instIsLocallyFiniteCosetPermSubgroup {K : Type*} [Group K]
    [TauCeti.Group.IsLocallyFinite K] : TauCeti.Group.IsLocallyFinite (cosetPermSubgroup K) :=
  ⟨fun s hs ↦ by
    have := hs.to_subtype
    choose Msub hMfin hMcos using fun x : s ↦ mem_cosetPermSubgroup_iff.mp x.1.2
    let M : Subgroup K := Subgroup.closure (⋃ x : s, (Msub x : Set K))
    have hUfin : (⋃ x : s, (Msub x : Set K)).Finite :=
      Set.finite_iUnion fun x ↦ by have := hMfin x; exact Set.toFinite _
    have : Finite M := TauCeti.Group.IsLocallyFinite.finite_closure _ hUfin
    have : TauCeti.Group.IsLocallyFinite (cosetBlockSubgroup M) :=
      IsLocallyFinite.of_injective (cosetBlockRestrict M)
        (cosetBlockRestrict_injective M)
    have hle : Subgroup.closure s ≤
        (cosetBlockSubgroup M).comap (cosetPermSubgroup K).subtype :=
      (Subgroup.closure_le _).mpr fun y hy z ↦
        Subgroup.subset_closure (Set.mem_iUnion.mpr ⟨⟨y, hy⟩, hMcos ⟨y, hy⟩ z⟩)
    let toBlock : Subgroup.closure s →* cosetBlockSubgroup M :=
      { toFun := fun g ↦ ⟨g.1.1, hle g.2⟩, map_one' := rfl, map_mul' := fun _ _ ↦ rfl }
    have : TauCeti.Group.IsLocallyFinite (Subgroup.closure s) :=
      IsLocallyFinite.of_injective toBlock fun a b h ↦
        Subtype.ext (Subtype.ext (congr_arg (fun z : cosetBlockSubgroup M ↦ z.1) h))
    let gens : Set (Subgroup.closure s) :=
      Set.range fun x : s ↦ (⟨x.1, Subgroup.subset_closure x.2⟩ : Subgroup.closure s)
    have hfin := TauCeti.Group.IsLocallyFinite.finite_closure gens (Set.finite_range _)
    have htop : Subgroup.closure gens = ⊤ := eq_top_iff.mpr fun ⟨x, hx⟩ _ ↦
      Subgroup.closure_induction (fun y hy ↦ Subgroup.subset_closure ⟨⟨y, hy⟩, rfl⟩)
        (one_mem _) (fun _ _ _ _ ha hb ↦ mul_mem ha hb) (fun _ _ ha ↦ inv_mem ha) hx
    rw [htop] at hfin; exact Finite.of_equiv _ Subgroup.topEquiv.toEquiv⟩

/-- Left regular Cayley embedding `K →* cosetPermSubgroup K`. -/
def cosetPermLeftReg (K : Type*) [Group K] [TauCeti.Group.IsLocallyFinite K] :
    K →* cosetPermSubgroup K where
  toFun k := ⟨MulAction.toPerm k, ⟨Subgroup.closure ({k} : Set K),
    TauCeti.Group.IsLocallyFinite.finite_closure _ (Set.finite_singleton k), fun x ↦ by
      simp only [MulAction.toPerm_apply, smul_eq_mul, mul_inv_cancel_right]
      exact Subgroup.subset_closure rfl⟩⟩
  map_one' := Subtype.ext (by ext x; simp)
  map_mul' _ _ := Subtype.ext (by ext x; simp [mul_assoc])

@[simp] theorem coe_cosetPermLeftReg_apply {K : Type*} [Group K]
    [TauCeti.Group.IsLocallyFinite K] (k : K) :
    ((cosetPermLeftReg K k : cosetPermSubgroup K) : Equiv.Perm K) = MulAction.toPerm k := by rfl

/-- The left regular embedding `cosetPermLeftReg K` is injective. -/
theorem cosetPermLeftReg_injective (K : Type*) [Group K] [TauCeti.Group.IsLocallyFinite K] :
    Function.Injective (cosetPermLeftReg K) := fun _ _ h ↦ by
  have h1 := Equiv.congr_fun (congr_arg Subtype.val h) 1
  simpa [cosetPermLeftReg, MulAction.toPerm_apply, smul_eq_mul] using h1

private def conjCosetPermFun {K : Type*} [Group K] [TauCeti.Group.IsLocallyFinite K]
    (α : MulAut K) (σ : cosetPermSubgroup K) : cosetPermSubgroup K :=
  ⟨α.toEquiv.symm.trans (σ.1.trans α.toEquiv), by
    rcases σ.2 with ⟨M, hM, hσ⟩
    exact ⟨M.map α.toMonoidHom, Finite.of_equiv M (autSubgroupEquiv α M).toEquiv,
      fun x ↦ ⟨σ.1 (α.symm x) * (α.symm x)⁻¹, hσ (α.symm x), by simp [map_mul, map_inv]⟩⟩⟩

/-- Conjugation action `MulAut K →* MulAut (cosetPermSubgroup K)`. -/
def cosetPermConjAut (K : Type*) [Group K] [TauCeti.Group.IsLocallyFinite K] :
    MulAut K →* MulAut (cosetPermSubgroup K) where
  toFun α :=
    { toFun := conjCosetPermFun α, invFun := conjCosetPermFun α⁻¹
      left_inv := fun σ ↦ by ext x; simp [conjCosetPermFun]
      right_inv := fun σ ↦ by ext x; simp [conjCosetPermFun]
      map_mul' := fun _ _ ↦ by ext x; simp [conjCosetPermFun, Equiv.Perm.coe_mul] }
  map_one' := by ext σ x; rfl
  map_mul' _ _ := by ext σ x; rfl

@[simp] theorem coe_cosetPermConjAut_apply {K : Type*} [Group K] [TauCeti.Group.IsLocallyFinite K]
    (α : MulAut K) (σ : cosetPermSubgroup K) (x : K) :
    ((cosetPermConjAut K α σ : cosetPermSubgroup K) : Equiv.Perm K) x = α (σ.1 (α.symm x)) := by
  rfl

/-- Conjugating `cosetPermLeftReg K k` by `α : MulAut K` yields `cosetPermLeftReg K (α k)`. -/
@[simp] theorem cosetPermConjAut_leftReg {K : Type*} [Group K] [TauCeti.Group.IsLocallyFinite K]
    (α : MulAut K) (k : K) :
    cosetPermConjAut K α (cosetPermLeftReg K k) = cosetPermLeftReg K (α k) := by
  ext x; simp [cosetPermLeftReg, MulAction.toPerm_apply, smul_eq_mul]

/-- Section-induced homomorphism `Equiv.Perm L →* cosetPermSubgroup K`. -/
def sectionPermHom {K : Type*} [Group K] [TauCeti.Group.IsLocallyFinite K]
    (L : Subgroup K) [Finite L] (s : RightCosetSection L) :
    Equiv.Perm L →* cosetPermSubgroup K where
  toFun σ :=
    let β := cosetSectionEquiv L s
    ⟨β.symm.trans ((Equiv.prodCongr σ (Equiv.refl _)).trans β),
      ⟨L, inferInstance, fun x ↦ by
        obtain ⟨⟨l, q⟩, rfl⟩ := β.surjective x
        have h : ((σ l).1 * s.toFun q) * (l.1 * s.toFun q)⁻¹ = (σ l).1 * l.1⁻¹ := by group
        change (β (Equiv.prodCongr σ (Equiv.refl _) (β.symm (β (l, q))))) * (β (l, q))⁻¹ ∈ L
        rw [β.symm_apply_apply]
        change ((σ l).1 * s.toFun q) * (l.1 * s.toFun q)⁻¹ ∈ L
        rw [h]; exact mul_mem (σ l).2 (inv_mem l.2)⟩⟩
  map_one' := by ext x; simp
  map_mul' σ₁ σ₂ := by
    let β := cosetSectionEquiv L s
    ext x; obtain ⟨⟨l, q⟩, rfl⟩ := β.surjective x
    change β (Equiv.prodCongr (σ₁ * σ₂) (Equiv.refl _) (β.symm (β (l, q)))) =
      β (Equiv.prodCongr σ₁ (Equiv.refl _)
        (β.symm (β (Equiv.prodCongr σ₂ (Equiv.refl _) (β.symm (β (l, q)))))))
    rw [β.symm_apply_apply, β.symm_apply_apply]; rfl

@[simp] theorem coe_sectionPermHom_apply {K : Type*} [Group K] [TauCeti.Group.IsLocallyFinite K]
    (L : Subgroup K) [Finite L] (s : RightCosetSection L) (σ : Equiv.Perm L) (l : L)
    (q : RightCoset L) :
    ((sectionPermHom L s σ : cosetPermSubgroup K) : Equiv.Perm K) (l.1 * s.toFun q) =
      (σ l).1 * s.toFun q := by
  let β := cosetSectionEquiv L s
  change β (Equiv.prodCongr σ (Equiv.refl _) (β.symm (β (l, q)))) = (σ l).1 * s.toFun q
  rw [β.symm_apply_apply]; rfl

/-- The section representation `sectionPermHom L s : Equiv.Perm L →* cosetPermSubgroup K` is
injective. -/
theorem sectionPermHom_injective {K : Type*} [Group K] [TauCeti.Group.IsLocallyFinite K]
    (L : Subgroup K) [Finite L] (s : RightCosetSection L) :
    Function.Injective (sectionPermHom L s) := by
  intro σ₁ σ₂ hσ; ext l; let q : RightCoset L := ⟦1⟧
  have h1 : ((sectionPermHom L s σ₁ : cosetPermSubgroup K) : Equiv.Perm K) (l.1 * s.toFun q) =
      ((sectionPermHom L s σ₂ : cosetPermSubgroup K) : Equiv.Perm K) (l.1 * s.toFun q) := by
    rw [hσ]
  rw [coe_sectionPermHom_apply, coe_sectionPermHom_apply] at h1
  exact mul_right_cancel h1

/-- Every permutation in the image of `sectionPermHom L s` preserves right cosets of `L`. -/
theorem sectionPermHom_mem_block {K : Type*} [Group K] [TauCeti.Group.IsLocallyFinite K]
    (L : Subgroup K) [Finite L] (s : RightCosetSection L) (σ : Equiv.Perm L) (x : K) :
    ((sectionPermHom L s σ : cosetPermSubgroup K) : Equiv.Perm K) x * x⁻¹ ∈ L := by
  let β := cosetSectionEquiv L s
  obtain ⟨⟨l, q⟩, rfl⟩ := β.surjective x
  change (β (Equiv.prodCongr σ (Equiv.refl _) (β.symm (β (l, q))))) * (β (l, q))⁻¹ ∈ L
  rw [β.symm_apply_apply]
  change ((σ l).1 * s.toFun q) * (l.1 * s.toFun q)⁻¹ ∈ L
  have h : ((σ l).1 * s.toFun q) * (l.1 * s.toFun q)⁻¹ = (σ l).1 * l.1⁻¹ := by group
  rw [h]; exact mul_mem (σ l).2 (inv_mem l.2)

/-- On left regular permutations `MulAction.toPerm l`, `sectionPermHom L s` equals
`cosetPermLeftReg K l.1`. -/
@[simp] theorem sectionPermHom_toPerm {K : Type*} [Group K] [TauCeti.Group.IsLocallyFinite K]
    (L : Subgroup K) [Finite L] (s : RightCosetSection L) (l : L) :
    sectionPermHom L s (MulAction.toPerm l) = cosetPermLeftReg K l.1 := by
  let β := cosetSectionEquiv L s
  ext x; obtain ⟨⟨l₁, q⟩, rfl⟩ := β.surjective x
  change β (Equiv.prodCongr (MulAction.toPerm l) (Equiv.refl _) (β.symm (β (l₁, q)))) =
    l.1 * (l₁.1 * s.toFun q)
  rw [β.symm_apply_apply]; exact mul_assoc l.1 l₁.1 (s.toFun q)

private def mapRightCoset {K : Type*} [Group K] (α : MulAut K) (L : Subgroup K) :
    RightCoset L → RightCoset (L.map α.toMonoidHom) :=
  Quotient.lift (fun x ↦ (⟦α x⟧ : RightCoset (L.map α.toMonoidHom))) fun x y hxy ↦
    Quotient.sound ⟨x * y⁻¹, hxy, by simp [map_mul, map_inv]⟩

/-- Pullback of a right-coset section `s` of `L.map α` along `α : MulAut K` to `L`. -/
def pullbackRightCosetSection {K : Type*} [Group K] (α : MulAut K) (L : Subgroup K)
    (s : RightCosetSection (L.map α.toMonoidHom)) : RightCosetSection L where
  toFun q := α.symm (s.toFun (mapRightCoset α L q))
  mk_toFun q := by
    obtain ⟨x, rfl⟩ := Quotient.exists_rep q
    apply Quotient.sound
    rcases Quotient.exact (s.mk_toFun (⟦α x⟧ : RightCoset (L.map α.toMonoidHom))) with
      ⟨l, hl, hl_eq⟩
    have happ : l = α.symm (s.toFun (⟦α x⟧ : RightCoset (L.map α.toMonoidHom))) * x⁻¹ := by
      simpa [map_mul, map_inv] using congr_arg α.symm hl_eq
    change α.symm (s.toFun (⟦α x⟧ : RightCoset (L.map α.toMonoidHom))) * x⁻¹ ∈ L
    rwa [← happ]

@[simp] theorem pullbackRightCosetSection_toFun {K : Type*} [Group K] (α : MulAut K)
    (L : Subgroup K) (s : RightCosetSection (L.map α.toMonoidHom)) (x : K) :
    (pullbackRightCosetSection α L s).toFun (⟦x⟧ : RightCoset L) =
      α.symm (s.toFun (⟦α x⟧ : RightCoset (L.map α.toMonoidHom))) := by rfl

/-- Automorphism transport identity for `sectionPermHom` along `pullbackRightCosetSection`. -/
theorem cosetPermConjAut_sectionPermHom_pullback {K : Type*} [Group K]
    [TauCeti.Group.IsLocallyFinite K] (α : MulAut K) (L : Subgroup K) [Finite L]
    [Finite (L.map α.toMonoidHom)] (s : RightCosetSection (L.map α.toMonoidHom))
    (σ : Equiv.Perm L) :
    cosetPermConjAut K α (sectionPermHom L (pullbackRightCosetSection α L s) σ) =
      sectionPermHom (L.map α.toMonoidHom) s
        ((autSubgroupEquiv α L).toEquiv.symm.trans (σ.trans (autSubgroupEquiv α L).toEquiv)) := by
  let eL := autSubgroupEquiv α L; let s' := pullbackRightCosetSection α L s
  ext y
  obtain ⟨⟨l, q⟩, hy⟩ := (cosetSectionEquiv L s').surjective (α.symm y)
  have hy' : y = α (cosetSectionEquiv L s' (l, q)) :=
    (α.apply_symm_apply y).symm ▸ congr_arg α hy.symm
  subst hy'
  have hmap : cosetSectionEquiv (L.map α.toMonoidHom) s (eL l, mapRightCoset α L q) =
      α (cosetSectionEquiv L s' (l, q)) := by
    change α l.1 * s.toFun (mapRightCoset α L q) =
      α (l.1 * α.symm (s.toFun (mapRightCoset α L q)))
    simp [map_mul]
  simp only [coe_cosetPermConjAut_apply, MulEquiv.symm_apply_apply]
  rw [← hmap]
  let β₁ := cosetSectionEquiv L s'; let β₂ := cosetSectionEquiv (L.map α.toMonoidHom) s
  change α (β₁ (Equiv.prodCongr σ (Equiv.refl _) (β₁.symm (β₁ (l, q))))) =
    β₂ (Equiv.prodCongr (eL.toEquiv.symm.trans (σ.trans eL.toEquiv)) (Equiv.refl _)
      (β₂.symm (β₂ (eL l, mapRightCoset α L q))))
  rw [β₁.symm_apply_apply, β₂.symm_apply_apply]
  change α ((σ l).1 * α.symm (s.toFun (mapRightCoset α L q))) =
    α (σ ⟨α.symm (α l.1), _⟩).1 * s.toFun (mapRightCoset α L q)
  have hl_eq : (⟨α.symm (α l.1), by simp [l.2]⟩ : L) = l := Subtype.ext (α.symm_apply_apply l.1)
  rw [hl_eq, map_mul, α.apply_symm_apply]
end CosetPerm

/-! ### 2. Canonical Countable Locally Finite $\mathrm{Aut}(K)$-Equivariant Extension $E(K)$ -/

section EquivariantLFExt
/-- Finite subgroups of `K` bundled as a subtype. -/
abbrev FinSubgroup (K : Type u) [Group K] : Type u := { L : Subgroup K // Finite L }

/-- Formal generator alphabet for `EquivariantLFExt K`. -/
inductive ExtGen (K : Type u) [Group K] : Type u
  | inl (k : K)
  | inr (L : FinSubgroup K) (σ : Equiv.Perm L.1)
  | univ (n : ℕ) (τ : Equiv.Perm (Fin n))

private theorem extGen_inr_eq {K : Type u} [Group K] {L₁ L₂ : FinSubgroup K} (hL : L₁.1 = L₂.1)
    {σ₁ : Equiv.Perm L₁.1} {σ₂ : Equiv.Perm L₂.1}
    (hσ : ∀ x : L₁.1, (σ₁ x).1 = (σ₂ ⟨x.1, Eq.mp (congr_arg (x.1 ∈ ·) hL) x.2⟩).1) :
    ExtGen.inr L₁ σ₁ = ExtGen.inr L₂ σ₂ := by
  rcases L₁ with ⟨A₁, f₁⟩; rcases L₂ with ⟨A₂, f₂⟩
  dsimp only at hL; subst hL
  have hf : f₁ = f₂ := Subsingleton.elim _ _; subst hf; congr 1; ext x; exact hσ x

/-- Full choice of right-coset sections across all finite subgroups of `K`. -/
abbrev SectionFamily (K : Type u) [Group K] : Type u :=
  ∀ L : FinSubgroup K, RightCosetSection L.1

/-- `SectionFamily K` is inhabited via `Quotient.out` on each finite subgroup. -/
noncomputable instance instInhabitedSectionFamily (K : Type u) [Group K] :
    Inhabited (SectionFamily K) := ⟨fun _ ↦ default⟩

/-- Finitely supported direct product of finite symmetric groups `Perm (Fin n)`. -/
abbrev AuxPermGroup : Type := finMulSupportSubgroup (fun n : ℕ ↦ Equiv.Perm (Fin n))

/-- Single-coordinate inclusion `Equiv.Perm (Fin n) →* AuxPermGroup`. -/
def auxSingleHom (n : ℕ) : Equiv.Perm (Fin n) →* AuxPermGroup where
  toFun τ := ⟨Pi.mulSingle n τ, mem_finMulSupportSubgroup_iff.mpr <|
    (Set.finite_singleton n).subset fun m hm ↦ by
      by_contra hmn
      exact hm (Pi.mulSingle_eq_of_ne (M := fun k : ℕ ↦ Equiv.Perm (Fin k)) hmn τ)⟩
  map_one' := Subtype.ext (Pi.mulSingle_one n)
  map_mul' σ τ := Subtype.ext <| funext fun m ↦ by
    by_cases h : m = n; · subst h; simp
    · simp [Pi.mulSingle_eq_of_ne (M := fun k : ℕ ↦ Equiv.Perm (Fin k)) h]

@[simp] theorem coe_auxSingleHom_apply (n : ℕ) (τ : Equiv.Perm (Fin n)) :
    (auxSingleHom n τ : ∀ m : ℕ, Equiv.Perm (Fin m)) = Pi.mulSingle n τ := by rfl

private theorem auxSingleHom_injective (n : ℕ) : Function.Injective (auxSingleHom n) :=
  fun _ _ h ↦ by simpa [auxSingleHom] using congr_fun (congr_arg Subtype.val h) n

/-- Generator evaluation for a fixed section family `s : SectionFamily K`. -/
def evalExtGen {K : Type u} [Group K] [TauCeti.Group.IsLocallyFinite K]
    (s : SectionFamily K) : ExtGen K → cosetPermSubgroup K × AuxPermGroup
  | .inl k => (cosetPermLeftReg K k, 1)
  | .inr L σ => (by have := L.2; exact sectionPermHom L.1 (s L) σ, 1)
  | .univ n τ => (1, auxSingleHom n τ)

@[simp] theorem evalExtGen_inl {K : Type u} [Group K] [TauCeti.Group.IsLocallyFinite K]
    (s : SectionFamily K) (k : K) : evalExtGen s (.inl k) = (cosetPermLeftReg K k, 1) := by rfl

@[simp] theorem evalExtGen_univ {K : Type u} [Group K] [TauCeti.Group.IsLocallyFinite K]
    (s : SectionFamily K) (n : ℕ) (τ : Equiv.Perm (Fin n)) :
    evalExtGen s (.univ n τ) = (1, auxSingleHom n τ) := by rfl

/-- Free-group representation associated to a section family `s : SectionFamily K`. -/
def evalExtHom {K : Type u} [Group K] [TauCeti.Group.IsLocallyFinite K]
    (s : SectionFamily K) : FreeGroup (ExtGen K) →* cosetPermSubgroup K × AuxPermGroup :=
  FreeGroup.lift (evalExtGen s)

@[simp] theorem evalExtHom_of {K : Type u} [Group K] [TauCeti.Group.IsLocallyFinite K]
    (s : SectionFamily K) (g : ExtGen K) :
    evalExtHom s (FreeGroup.of g) = evalExtGen s g := by simp [evalExtHom]

/-- Normal intersection of representation kernels across all `SectionFamily K`. -/
def extKer (K : Type u) [Group K] [TauCeti.Group.IsLocallyFinite K] :
    Subgroup (FreeGroup (ExtGen K)) := ⨅ s : SectionFamily K, (evalExtHom s).ker

theorem mem_extKer_iff {K : Type u} [Group K] [TauCeti.Group.IsLocallyFinite K]
    {w : FreeGroup (ExtGen K)} :
    w ∈ extKer K ↔ ∀ s : SectionFamily K, evalExtHom s w = 1 := by
  simp [extKer]

/-- `extKer K` is a normal subgroup of `FreeGroup (ExtGen K)`. -/
instance instNormalExtKer (K : Type u) [Group K] [TauCeti.Group.IsLocallyFinite K] :
    (extKer K).Normal where
  conj_mem w hw g := Subgroup.mem_iInf.mpr fun s ↦ by
    have hs : evalExtHom s w = 1 := Subgroup.mem_iInf.mp hw s
    simp [MonoidHom.mem_ker, map_mul, map_inv, hs]

/-- **Paolini–Shelah canonical one-step extension** $E(K)$ of a locally finite group `K`. -/
@[expose] def EquivariantLFExt (K : Type u) [Group K] [TauCeti.Group.IsLocallyFinite K] : Type u :=
  FreeGroup (ExtGen K) ⧸ extKer K

namespace EquivariantLFExt
/-- Group structure on `EquivariantLFExt K`. -/
instance instGroup (K : Type u) [Group K] [TauCeti.Group.IsLocallyFinite K] :
    Group (EquivariantLFExt K) := inferInstanceAs (Group (FreeGroup (ExtGen K) ⧸ extKer K))

private def mkHom (K : Type u) [Group K] [TauCeti.Group.IsLocallyFinite K] :
    FreeGroup (ExtGen K) →* EquivariantLFExt K := QuotientGroup.mk' (extKer K)

private theorem mkHom_eq_iff {K : Type u} [Group K] [TauCeti.Group.IsLocallyFinite K]
    {w₁ w₂ : FreeGroup (ExtGen K)} :
    mkHom K w₁ = mkHom K w₂ ↔ ∀ s : SectionFamily K, evalExtHom s w₁ = evalExtHom s w₂ := by
  change (QuotientGroup.mk' (extKer K) w₁ : FreeGroup (ExtGen K) ⧸ extKer K) =
    QuotientGroup.mk' (extKer K) w₂ ↔ _
  rw [QuotientGroup.mk'_apply, QuotientGroup.mk'_apply, QuotientGroup.eq, extKer, Subgroup.mem_iInf]
  refine ⟨fun h s ↦ ?_, fun h s ↦ ?_⟩
  · have hs : evalExtHom s (w₁⁻¹ * w₂) = 1 := h s
    rwa [map_mul, map_inv, inv_mul_eq_one] at hs
  · change evalExtHom s (w₁⁻¹ * w₂) = 1; rw [map_mul, map_inv, h s, inv_mul_cancel]

/-- Canonical group homomorphism `K →* EquivariantLFExt K`. -/
def inlHom (K : Type u) [Group K] [TauCeti.Group.IsLocallyFinite K] :
    K →* EquivariantLFExt K where
  toFun k := mkHom K (FreeGroup.of (ExtGen.inl k))
  map_one' := by rw [← map_one (mkHom K), mkHom_eq_iff]; intro s; simp [evalExtHom, evalExtGen]
  map_mul' _ _ := by rw [← map_mul (mkHom K), mkHom_eq_iff]; intro s; simp [evalExtHom, evalExtGen]

theorem inlHom_apply (K : Type u) [Group K] [TauCeti.Group.IsLocallyFinite K] (k : K) :
    inlHom K k = (QuotientGroup.mk' (extKer K) (FreeGroup.of (ExtGen.inl k))) := by rfl

/-- The canonical embedding `inlHom K : K →* EquivariantLFExt K` is injective. -/
theorem inlHom_injective (K : Type u) [Group K] [TauCeti.Group.IsLocallyFinite K] :
    Function.Injective (inlHom K) := fun _ _ hk ↦ by
  have hs := (mkHom_eq_iff.mp hk) default
  simp only [evalExtHom, FreeGroup.lift_apply_of, evalExtGen, Prod.mk.injEq, and_true] at hs
  exact cosetPermLeftReg_injective K hs

/-- Canonical homomorphism `Equiv.Perm L →* EquivariantLFExt K` for a finite subgroup `L ≤ K`. -/
def inrHom {K : Type u} [Group K] [TauCeti.Group.IsLocallyFinite K] (L : Subgroup K)
    [Finite L] : Equiv.Perm L →* EquivariantLFExt K where
  toFun σ := mkHom K (FreeGroup.of (ExtGen.inr ⟨L, inferInstance⟩ σ))
  map_one' := by rw [← map_one (mkHom K), mkHom_eq_iff]; intro s; simp [evalExtHom, evalExtGen]
  map_mul' _ _ := by rw [← map_mul (mkHom K), mkHom_eq_iff]; intro s; simp [evalExtHom, evalExtGen]

theorem inrHom_apply {K : Type u} [Group K] [TauCeti.Group.IsLocallyFinite K] (L : Subgroup K)
    [Finite L] (σ : Equiv.Perm L) :
    inrHom L σ = QuotientGroup.mk' (extKer K) (FreeGroup.of (ExtGen.inr ⟨L, inferInstance⟩ σ)) := by
  rfl

/-- Compatibility of `inrHom L` with `inlHom K` on left regular permutations. -/
@[simp] theorem inrHom_toPerm {K : Type u} [Group K] [TauCeti.Group.IsLocallyFinite K]
    (L : Subgroup K) [Finite L] (l : L) : inrHom L (MulAction.toPerm l) = inlHom K l.1 :=
  mkHom_eq_iff.mpr fun s ↦ by simp [evalExtHom, evalExtGen]

/-- Canonical homomorphism `Equiv.Perm (Fin n) →* EquivariantLFExt K`. -/
def univHom (K : Type u) [Group K] [TauCeti.Group.IsLocallyFinite K] (n : ℕ) :
    Equiv.Perm (Fin n) →* EquivariantLFExt K where
  toFun τ := mkHom K (FreeGroup.of (ExtGen.univ n τ))
  map_one' := by rw [← map_one (mkHom K), mkHom_eq_iff]; intro s; simp [evalExtHom, evalExtGen]
  map_mul' _ _ := by rw [← map_mul (mkHom K), mkHom_eq_iff]; intro s; simp [evalExtHom, evalExtGen]

theorem univHom_apply (K : Type u) [Group K] [TauCeti.Group.IsLocallyFinite K] (n : ℕ)
    (τ : Equiv.Perm (Fin n)) :
    univHom K n τ = QuotientGroup.mk' (extKer K) (FreeGroup.of (ExtGen.univ n τ)) := by rfl

/-- Injectivity of `univHom K n : Equiv.Perm (Fin n) →* EquivariantLFExt K`. -/
theorem univHom_injective (K : Type u) [Group K] [TauCeti.Group.IsLocallyFinite K] (n : ℕ) :
    Function.Injective (univHom K n) := fun _ _ hτ ↦ by
  have hs := (mkHom_eq_iff.mp hτ) default
  simp only [evalExtHom, FreeGroup.lift_apply_of, evalExtGen, Prod.mk.injEq, true_and] at hs
  exact auxSingleHom_injective n hs

/-- `EquivariantLFExt K` is universal for finite groups. -/
theorem isUniversalForFiniteGroups (K : Type u) [Group K] [TauCeti.Group.IsLocallyFinite K] :
    IsUniversalForFiniteGroups (EquivariantLFExt K) := by
  rw [isUniversalForFiniteGroups_iff]; intro F _ _
  have hreg : Function.Injective (MulAction.toPermHom F F) := fun _ _ hxy ↦ by
    simpa [MulAction.toPermHom_apply, MulAction.toPerm_apply, smul_eq_mul] using
      Equiv.congr_fun hxy 1
  let tr : Equiv.Perm F ≃* Equiv.Perm (Fin (Nat.card F)) :=
    { toEquiv := Equiv.permCongr (Finite.equivFin F)
      map_mul' := fun _ _ ↦ by ext i; simp [Equiv.permCongr_apply] }
  exact ⟨(MulEmbedding.ofInjective (MulAction.toPermHom F F) hreg).trans
    ((MulEmbedding.ofMulEquiv tr).trans
      (MulEmbedding.ofInjective (univHom K _) (univHom_injective K _)))⟩

/-- Any two isomorphic finite subgroups of `K` become conjugate in `EquivariantLFExt K` along
`inlHom K`. -/
theorem exists_conj_inlHom_of_mulEquiv {K : Type u} [Group K] [TauCeti.Group.IsLocallyFinite K]
    (H₁ H₂ : Subgroup K) [Finite H₁] [Finite H₂] (e : H₁ ≃* H₂) :
    ∃ g : EquivariantLFExt K, ∀ x : H₁, g * inlHom K x.1 * g⁻¹ = inlHom K (e x).1 := by
  let L : Subgroup K := Subgroup.closure ((H₁ : Set K) ∪ (H₂ : Set K))
  have : Finite L := TauCeti.Group.IsLocallyFinite.finite_closure _
    ((Set.toFinite (H₁ : Set K)).union (Set.toFinite (H₂ : Set K)))
  have hle₁ : H₁ ≤ L := fun _ hx ↦ Subgroup.subset_closure (Or.inl hx)
  have hle₂ : H₂ ≤ L := fun _ hx ↦ Subgroup.subset_closure (Or.inr hx)
  let eA := mulEquivRange (Subgroup.inclusion hle₁) (Subgroup.inclusion_injective hle₁)
  let eB := mulEquivRange (Subgroup.inclusion hle₂) (Subgroup.inclusion_injective hle₂)
  obtain ⟨τ, hτ⟩ := exists_conj_toPerm_of_mulEquiv (eA.symm.trans (e.trans eB))
  refine ⟨inrHom L τ, fun x ↦ ?_⟩
  have happ := congr_arg (inrHom L) (hτ (eA x))
  simp only [map_mul, map_inv, MulEquiv.trans_apply, MulEquiv.symm_apply_apply] at happ
  have hl : inrHom L (MulAction.toPerm ((eA x : (Subgroup.inclusion hle₁).range) : L)) =
      inlHom K x.1 := inrHom_toPerm L (Subgroup.inclusion hle₁ x)
  have hr : inrHom L (MulAction.toPerm ((eB (e x) : (Subgroup.inclusion hle₂).range) : L)) =
      inlHom K (e x).1 := inrHom_toPerm L (Subgroup.inclusion hle₂ (e x))
  rwa [hl, hr] at happ

/-- Countability of `EquivariantLFExt K` when `K` is countable. -/
instance instCountable {K : Type u} [Group K] [Countable K] [TauCeti.Group.IsLocallyFinite K] :
    Countable (EquivariantLFExt K) := by
  classical
  have hfin_sub : ∀ L : FinSubgroup K, (L.1 : Set K).Finite := fun L ↦ by
    have := L.2; exact Set.toFinite (L.1 : Set K)
  have : Countable (FinSubgroup K) := by
    refine Function.Injective.countable (f := fun L : FinSubgroup K ↦ (hfin_sub L).toFinset)
      fun L₁ L₂ h ↦ Subtype.ext (SetLike.ext fun x ↦ ?_)
    simpa [Set.Finite.mem_toFinset] using Finset.ext_iff.mp h x
  have : ∀ L : FinSubgroup K, Countable (Equiv.Perm L.1) := fun L ↦ by have := L.2; infer_instance
  have : Countable (ExtGen K) := by
    refine Function.Injective.countable
      (f := fun g : ExtGen K ↦
        (match g with
         | .inl k => Sum.inl k
         | .inr L σ => Sum.inr (Sum.inl ⟨L, σ⟩)
         | .univ n τ => Sum.inr (Sum.inr ⟨n, τ⟩) :
           K ⊕ (Σ L : FinSubgroup K, Equiv.Perm L.1) ⊕ (Σ n : ℕ, Equiv.Perm (Fin n)))) ?_
    intro g₁ g₂ h
    cases g₁ with
    | inl k₁ =>
      cases g₂ with
      | inl k₂ => exact congr_arg ExtGen.inl (Sum.inl.inj h)
      | inr _ _ => cases h
      | univ _ _ => cases h
    | inr L₁ σ₁ =>
      cases g₂ with
      | inl _ => cases h
      | inr L₂ σ₂ =>
        rcases Sigma.mk.inj_iff.mp (Sum.inl.inj (Sum.inr.inj h)) with ⟨rfl, hσ⟩
        exact congr_arg (ExtGen.inr L₁) (eq_of_heq hσ)
      | univ _ _ => cases h
    | univ n₁ τ₁ =>
      cases g₂ with
      | inl _ => cases h
      | inr _ _ => cases h
      | univ n₂ τ₂ =>
        rcases Sigma.mk.inj_iff.mp (Sum.inr.inj (Sum.inr.inj h)) with ⟨rfl, hτ⟩
        exact congr_arg (ExtGen.univ n₁) (eq_of_heq hτ)
  have : Countable (FreeGroup (ExtGen K)) :=
    Function.Surjective.countable (f := FreeGroup.mk) Quot.exists_rep
  exact inferInstanceAs (Countable (Quotient _))

private theorem exists_finite_set_mem_closure_of {α : Type*} (w : FreeGroup α) :
    ∃ t : Set α, t.Finite ∧ w ∈ Subgroup.closure (FreeGroup.of '' t) := by
  induction w using FreeGroup.induction_on with
  | one => exact ⟨∅, Set.finite_empty, one_mem _⟩
  | of x => exact ⟨{x}, Set.finite_singleton x, Subgroup.subset_closure ⟨x, rfl, rfl⟩⟩
  | inv_of _ ih => rcases ih with ⟨t, ht, hw⟩; exact ⟨t, ht, inv_mem hw⟩
  | mul _ _ ih₁ ih₂ =>
    rcases ih₁ with ⟨t₁, ht₁, h₁⟩; rcases ih₂ with ⟨t₂, ht₂, h₂⟩
    exact ⟨t₁ ∪ t₂, ht₁.union ht₂,
      mul_mem (Subgroup.closure_mono (Set.image_mono Set.subset_union_left) h₁)
        (Subgroup.closure_mono (Set.image_mono Set.subset_union_right) h₂)⟩

/-- Local finiteness of `EquivariantLFExt K` for any locally finite group `K`. -/
instance instIsLocallyFinite {K : Type u} [Group K] [TauCeti.Group.IsLocallyFinite K] :
    TauCeti.Group.IsLocallyFinite (EquivariantLFExt K) :=
  ⟨fun S hS ↦ by
    have := hS.to_subtype
    have hsurj : ∀ x : S, ∃ u : FreeGroup (ExtGen K), mkHom K u = x.1 :=
      fun x ↦ QuotientGroup.mk'_surjective (extKer K) x.1
    choose w hw using hsurj
    choose t ht hwt using fun x : S ↦ exists_finite_set_mem_closure_of (w x)
    let G₀ : Set (ExtGen K) := ⋃ x : S, t x
    have := (Set.finite_iUnion ht).to_subtype
    let K_set : Set K := ⋃ g : G₀,
      match g.1 with | .inl k => ({k} : Set K) | .inr L _ => (L.1 : Set K) | .univ _ _ => ∅
    have hK_set : K_set.Finite := Set.finite_iUnion fun ⟨g, _⟩ ↦ by
      cases g with
      | inl k => exact Set.finite_singleton k
      | inr L _ => have := L.2; exact Set.toFinite _
      | univ _ _ => exact Set.finite_empty
    let M : Subgroup K := Subgroup.closure K_set
    have : Finite M := TauCeti.Group.IsLocallyFinite.finite_closure _ hK_set
    let N_set : Set ℕ := ⋃ g : G₀,
      match g.1 with | .univ n _ => ({n} : Set ℕ) | _ => ∅
    have hN_set : N_set.Finite := Set.finite_iUnion fun ⟨g, _⟩ ↦ by
      cases g with
      | inl _ => exact Set.finite_empty
      | inr _ _ => exact Set.finite_empty
      | univ n _ => exact Set.finite_singleton n
    have := hN_set.to_subtype
    let W : Subgroup (FreeGroup (ExtGen K)) := Subgroup.closure (FreeGroup.of '' G₀)
    have hw_mem : ∀ x : S, w x ∈ W := fun x ↦
      Subgroup.closure_mono (Set.image_mono (Set.subset_iUnion t x)) (hwt x)
    have heval_block : ∀ (s : SectionFamily K) (u : FreeGroup (ExtGen K)), u ∈ W →
        ((evalExtHom s u).1 : Equiv.Perm K) ∈ cosetBlockSubgroup M := fun s ↦ by
      have hle : W ≤ (cosetBlockSubgroup M).comap
          ((cosetPermSubgroup K).subtype.comp ((MonoidHom.fst _ _).comp (evalExtHom s))) := by
        refine (Subgroup.closure_le _).mpr ?_
        rintro _ ⟨g, hg, rfl⟩ z
        cases g with
        | inl k =>
          change k * z * z⁻¹ ∈ M; rw [mul_inv_cancel_right]
          exact Subgroup.subset_closure (Set.mem_iUnion.mpr ⟨⟨.inl k, hg⟩, rfl⟩)
        | inr L σ =>
          have := L.2
          exact Subgroup.subset_closure (Set.mem_iUnion.mpr
            ⟨⟨.inr L σ, hg⟩, sectionPermHom_mem_block L.1 (s L) σ z⟩)
        | univ _ _ => simp [evalExtHom, evalExtGen]
      exact fun u hu ↦ hle hu
    let auxSub := finMulSupportSubgroup (fun m : ℕ ↦ Equiv.Perm (Fin m))
    have heval_aux : ∀ (s : SectionFamily K) (n : ℕ), n ∉ N_set →
        ∀ u ∈ W, ((evalExtHom s u).2 : ∀ m : ℕ, Equiv.Perm (Fin m)) n = 1 := fun s n hn ↦ by
      have hle : W ≤ ((Pi.evalMonoidHom (fun m : ℕ ↦ Equiv.Perm (Fin m)) n).comp
          (auxSub.subtype.comp ((MonoidHom.snd _ _).comp (evalExtHom s)))).ker := by
        refine (Subgroup.closure_le _).mpr ?_
        rintro _ ⟨g, hg, rfl⟩
        cases g with
        | inl _ => rfl
        | inr _ _ => rfl
        | univ m τ =>
          change Pi.mulSingle (M := fun k : ℕ ↦ Equiv.Perm (Fin k)) m τ n = 1
          exact Pi.mulSingle_eq_of_ne (M := fun k : ℕ ↦ Equiv.Perm (Fin k))
            (fun h_eq ↦ hn (Set.mem_iUnion.mpr ⟨⟨.univ m τ, hg⟩, h_eq⟩)) τ
      exact fun u hu ↦ hle hu
    let toBlockHom : SectionFamily K → W →* cosetBlockSubgroup M := fun s ↦
      { toFun := fun u ↦ ⟨(evalExtHom s u.1).1.1, heval_block s u.1 u.2⟩
        map_one' := Subtype.ext (by simp), map_mul' := fun _ _ ↦ Subtype.ext (by simp [map_mul]) }
    let Θ₁ : W →* (SectionFamily K × RightCoset M → Equiv.Perm M) :=
      MonoidHom.pi fun p ↦ (Pi.evalMonoidHom (fun _ : RightCoset M ↦ Equiv.Perm M) p.2).comp
        ((cosetBlockRestrict M).comp (toBlockHom p.1))
    let Θ₂ : W →* (SectionFamily K → ∀ m : N_set, Equiv.Perm (Fin m.1)) :=
      MonoidHom.pi fun s ↦ MonoidHom.pi fun m ↦
        (Pi.evalMonoidHom (fun k : ℕ ↦ Equiv.Perm (Fin k)) m.1).comp
          (auxSub.subtype.comp ((MonoidHom.snd _ _).comp ((evalExtHom s).comp W.subtype)))
    let Θ := MonoidHom.prod Θ₁ Θ₂
    have hΘ_iff : ∀ u₁ u₂ : W, mkHom K u₁.1 = mkHom K u₂.1 ↔ Θ u₁ = Θ u₂ := fun u₁ u₂ ↦ by
      rw [mkHom_eq_iff]; refine ⟨fun h ↦ Prod.ext ?_ ?_, fun h s ↦ Prod.ext ?_ ?_⟩
      · refine funext fun p ↦ ?_
        have hp : toBlockHom p.1 u₁ = toBlockHom p.1 u₂ :=
          Subtype.ext (congr_arg (fun z : cosetPermSubgroup K ↦ z.1) (congr_arg Prod.fst (h p.1)))
        exact congr_fun (congr_arg (cosetBlockRestrict M) hp) p.2
      · exact funext fun s ↦ funext fun m ↦
          congr_fun (congr_arg Subtype.val (congr_arg Prod.snd (h s))) m.1
      · have h₁ : cosetBlockRestrict M (toBlockHom s u₁) =
            cosetBlockRestrict M (toBlockHom s u₂) :=
          funext fun q ↦ congr_fun (congr_arg Prod.fst h) (s, q)
        exact Subtype.ext (congr_arg (fun z : cosetBlockSubgroup M ↦ z.1)
          (cosetBlockRestrict_injective M h₁))
      · refine Subtype.ext (funext fun m ↦ ?_)
        by_cases hm : m ∈ N_set
        · exact congr_fun (congr_fun (congr_arg Prod.snd h) s) ⟨m, hm⟩
        · rw [heval_aux s m hm u₁.1 u₁.2, heval_aux s m hm u₂.1 u₂.2]
    let wW : S → W := fun x ↦ ⟨w x, hw_mem x⟩
    let W₀ : Subgroup W := Subgroup.closure (Set.range wW)
    have hS_eq : Subgroup.closure S = (W₀.map W.subtype).map (mkHom K) := by
      rw [MonoidHom.map_closure, MonoidHom.map_closure]; congr 1; ext y
      simp only [Set.mem_image, Set.mem_range, exists_exists_eq_and]
      refine ⟨fun hy ↦ ⟨⟨y, hy⟩, hw ⟨y, hy⟩⟩, ?_⟩
      rintro ⟨x, rfl⟩; have hwx : mkHom K (W.subtype (wW x)) = x.1 := hw x; rw [hwx]; exact x.2
    have hfin_target : Finite (Subgroup.closure (Θ '' Set.range wW)) :=
      TauCeti.Group.IsLocallyFinite.finite_closure _ ((Set.finite_range wW).image Θ)
    rw [← MonoidHom.map_closure Θ (Set.range wW)] at hfin_target
    have hmem_map : ∀ z : Subgroup.closure S, ∃ u : W₀, mkHom K u.1.1 = z.1 := fun z ↦ by
      have hz : z.1 ∈ (W₀.map W.subtype).map (mkHom K) := by rw [← hS_eq]; exact z.2
      rcases Subgroup.mem_map.mp hz with ⟨v, hv, hv_eq⟩
      rcases Subgroup.mem_map.mp hv with ⟨u, hu, rfl⟩; exact ⟨⟨u, hu⟩, hv_eq⟩
    choose liftW hliftW using hmem_map
    exact Finite.of_injective
      (fun z : Subgroup.closure S ↦
        (⟨Θ (liftW z).1, Subgroup.mem_map_of_mem Θ (liftW z).2⟩ : W₀.map Θ))
      fun z₁ z₂ hz ↦ Subtype.ext <| by
        rw [← hliftW z₁, ← hliftW z₂]
        exact (hΘ_iff (liftW z₁).1 (liftW z₂).1).mpr (Subtype.ext_iff.mp hz)⟩

private def permExtGen {K : Type u} [Group K] (α : MulAut K) : ExtGen K → ExtGen K
  | .inl k => .inl (α k)
  | .inr L σ =>
    have : Finite L.1 := L.2; let eL := autSubgroupEquiv α L.1
    .inr ⟨L.1.map α.toMonoidHom, Finite.of_equiv L.1 eL.toEquiv⟩
      (eL.toEquiv.symm.trans (σ.trans eL.toEquiv))
  | .univ n τ => .univ n τ

private theorem permExtGen_one {K : Type u} [Group K] (g : ExtGen K) :
    permExtGen (1 : MulAut K) g = g := by
  cases g with
  | inl _ => rfl
  | inr L σ =>
    have hid : L.1.map (1 : MulAut K).toMonoidHom = L.1 := Subgroup.map_id L.1
    refine extGen_inr_eq hid fun x ↦ ?_
    let z₁ : L.1 := (autSubgroupEquiv 1 L.1).toEquiv.symm x
    let z₂ : L.1 := ⟨x.1, Eq.mp (congr_arg (x.1 ∈ ·) hid) x.2⟩
    have hz : z₁ = z₂ := Subtype.ext rfl
    change (1 : MulAut K) (σ z₁).1 = (σ z₂).1; rw [hz]; rfl
  | univ _ _ => rfl

private theorem permExtGen_mul {K : Type u} [Group K] (α β : MulAut K) (g : ExtGen K) :
    permExtGen (α * β) g = permExtGen α (permExtGen β g) := by
  cases g with
  | inl _ => rfl
  | inr L σ =>
    have hmap : L.1.map (α * β).toMonoidHom = (L.1.map β.toMonoidHom).map α.toMonoidHom :=
      (Subgroup.map_map L.1 α.toMonoidHom β.toMonoidHom).symm
    refine extGen_inr_eq hmap fun x ↦ ?_
    let z₁ : L.1 := (autSubgroupEquiv (α * β) L.1).toEquiv.symm x
    let z₂ : L.1 := (autSubgroupEquiv β L.1).toEquiv.symm
      ((autSubgroupEquiv α (L.1.map β.toMonoidHom)).toEquiv.symm
        ⟨x.1, Eq.mp (congr_arg (x.1 ∈ ·) hmap) x.2⟩)
    have hz : z₁ = z₂ := Subtype.ext rfl
    change (α * β) (σ z₁).1 = α (β (σ z₂).1); rw [hz]; rfl
  | univ _ _ => rfl

private def pullbackSectionFamily {K : Type u} [Group K] (α : MulAut K)
    (s : SectionFamily K) : SectionFamily K := fun L ↦
  have : Finite L.1 := L.2
  pullbackRightCosetSection α L.1
    (s ⟨L.1.map α.toMonoidHom, Finite.of_equiv L.1 (autSubgroupEquiv α L.1).toEquiv⟩)

private theorem evalExtHom_map_permExtGen {K : Type u} [Group K] [TauCeti.Group.IsLocallyFinite K]
    (α : MulAut K) (s : SectionFamily K) :
    (evalExtHom s).comp (FreeGroup.map (permExtGen α)) =
      (MonoidHom.prodMap (cosetPermConjAut K α).toMonoidHom (MonoidHom.id AuxPermGroup)).comp
        (evalExtHom (pullbackSectionFamily α s)) := by
  refine FreeGroup.ext_hom _ _ fun g ↦ ?_
  cases g with
  | inl k => exact Prod.ext (cosetPermConjAut_leftReg α k).symm rfl
  | inr L σ =>
    have : Finite L.1 := L.2
    have : Finite (L.1.map α.toMonoidHom) := Finite.of_equiv L.1 (autSubgroupEquiv α L.1).toEquiv
    exact Prod.ext (cosetPermConjAut_sectionPermHom_pullback α L.1 _ σ).symm rfl
  | univ n τ => exact Prod.ext (map_one (cosetPermConjAut K α)).symm rfl

private def mapAutHomAux (K : Type u) [Group K] [TauCeti.Group.IsLocallyFinite K]
    (α : MulAut K) : EquivariantLFExt K →* EquivariantLFExt K :=
  QuotientGroup.map (extKer K) (extKer K) (FreeGroup.map (permExtGen α)) <|
    fun w hw ↦ Subgroup.mem_iInf.mpr fun s ↦ by
      have hw' : evalExtHom (pullbackSectionFamily α s) w = 1 :=
        Subgroup.mem_iInf.mp hw (pullbackSectionFamily α s)
      have heq := DFunLike.congr_fun (evalExtHom_map_permExtGen α s) w
      simp only [MonoidHom.coe_comp, Function.comp_apply] at heq
      rw [MonoidHom.mem_ker, heq, hw', map_one]

/-- Functorial automorphism extension `MulAut K →* MulAut (EquivariantLFExt K)`. -/
def mapAut (K : Type u) [Group K] [TauCeti.Group.IsLocallyFinite K] :
    MulAut K →* MulAut (EquivariantLFExt K) :=
  have h_id : mapAutHomAux K 1 = MonoidHom.id (EquivariantLFExt K) := by
    ext ⟨w⟩
    have hfg : FreeGroup.map (permExtGen (1 : MulAut K)) = MonoidHom.id _ := by
      ext g; simp [permExtGen_one]
    simp only [mapAutHomAux, hfg]; rfl
  have h_mul : ∀ α β : MulAut K,
      mapAutHomAux K (α * β) = (mapAutHomAux K α).comp (mapAutHomAux K β) := fun α β ↦ by
    ext ⟨w⟩
    have hfg : FreeGroup.map (permExtGen (α * β)) =
        (FreeGroup.map (permExtGen α)).comp (FreeGroup.map (permExtGen β)) := by
      ext g; simp [permExtGen_mul]
    simp only [mapAutHomAux, hfg]; rfl
  { toFun := fun α ↦ MonoidHom.toMulEquiv (mapAutHomAux K α) (mapAutHomAux K α⁻¹)
      (by rw [← h_mul, inv_mul_cancel, h_id])
      (by rw [← h_mul, mul_inv_cancel, h_id])
    map_one' := MulEquiv.ext fun z ↦ DFunLike.congr_fun h_id z
    map_mul' := fun α β ↦ MulEquiv.ext fun z ↦ DFunLike.congr_fun (h_mul α β) z }

/-- `mapAut K α` extends `α` along `inlHom K : K →* EquivariantLFExt K`. -/
@[simp, grind =] theorem mapAut_inlHom {K : Type u} [Group K] [TauCeti.Group.IsLocallyFinite K]
    (α : MulAut K) (k : K) : mapAut K α (inlHom K k) = inlHom K (α k) := by rfl

/-- `mapAut K : MulAut K →* MulAut (EquivariantLFExt K)` is injective. -/
theorem mapAut_injective (K : Type u) [Group K] [TauCeti.Group.IsLocallyFinite K] :
    Function.Injective (mapAut K) := fun α β h ↦ by
  ext k; apply inlHom_injective K; rw [← mapAut_inlHom, ← mapAut_inlHom, h]
end EquivariantLFExt
end EquivariantLFExt

/-! ### 3. Iterated Extension and Paolini–Shelah Theorem 4 -/

section PaoliniShelah
private structure LFGroupStage : Type (u + 1) where
  (carrier : Type u) (instGroup : Group carrier) (instLF : TauCeti.Group.IsLocallyFinite carrier)

private def iterStagePkg (G : Type u) [Group G] [TauCeti.Group.IsLocallyFinite G] :
    ℕ → LFGroupStage.{u}
  | 0 => ⟨G, inferInstance, inferInstance⟩
  | n + 1 => let P := iterStagePkg G n; let _ := P.instGroup; let _ := P.instLF
             ⟨EquivariantLFExt P.carrier, inferInstance, inferInstance⟩

private abbrev iterStage (G : Type u) [Group G] [TauCeti.Group.IsLocallyFinite G] (n : ℕ) :
    Type u := (iterStagePkg G n).carrier

private instance instGroupIterStage (G : Type u) [Group G] [TauCeti.Group.IsLocallyFinite G]
    (n : ℕ) : Group (iterStage G n) := (iterStagePkg G n).instGroup

private instance instLFIterStage (G : Type u) [Group G] [TauCeti.Group.IsLocallyFinite G]
    (n : ℕ) : TauCeti.Group.IsLocallyFinite (iterStage G n) := (iterStagePkg G n).instLF

private instance instCountableIterStage (G : Type u) [Group G] [Countable G]
    [TauCeti.Group.IsLocallyFinite G] : ∀ n : ℕ, Countable (iterStage G n)
  | 0 => inferInstanceAs (Countable G)
  | n + 1 => let _ := instCountableIterStage G n; EquivariantLFExt.instCountable

private def iterStep (G : Type u) [Group G] [TauCeti.Group.IsLocallyFinite G] (n : ℕ) :
    iterStage G n →* iterStage G (n + 1) := EquivariantLFExt.inlHom (iterStage G n)

private theorem iterStep_injective (G : Type u) [Group G] [TauCeti.Group.IsLocallyFinite G]
    (n : ℕ) : Function.Injective (iterStep G n) := EquivariantLFExt.inlHom_injective (iterStage G n)

private def iterAut {G : Type u} [Group G] [TauCeti.Group.IsLocallyFinite G]
    (α : MulAut G) : ∀ n : ℕ, MulAut (iterStage G n)
  | 0 => α
  | n + 1 => EquivariantLFExt.mapAut (iterStage G n) (iterAut α n)

private theorem iterAut_comm {G : Type u} [Group G] [TauCeti.Group.IsLocallyFinite G]
    (α : MulAut G) (n : ℕ) (x : iterStage G n) :
    iterAut α (n + 1) (iterStep G n x) = iterStep G n (iterAut α n x) :=
  EquivariantLFExt.mapAut_inlHom (iterAut α n) x

private theorem iterAut_one {G : Type u} [Group G] [TauCeti.Group.IsLocallyFinite G] :
    ∀ n : ℕ, iterAut (1 : MulAut G) n = 1
  | 0 => rfl
  | n + 1 => by dsimp only [iterAut]; rw [iterAut_one n]; exact map_one _

private theorem iterAut_mul {G : Type u} [Group G] [TauCeti.Group.IsLocallyFinite G]
    (α β : MulAut G) : ∀ n : ℕ, iterAut (α * β) n = iterAut α n * iterAut β n
  | 0 => rfl
  | n + 1 => by dsimp only [iterAut]; rw [iterAut_mul α β n]; exact map_mul _ _ _

private theorem iterLimit_isWeaklyHomogeneousForFinite (G : Type u) [Group G]
    [TauCeti.Group.IsLocallyFinite G] :
    IsWeaklyHomogeneousForFinite (SeqDirectLimit (iterStage G) (iterStep G)) := by
  apply IsWeaklyHomogeneousForFinite.of_universal_and_ultrahomogeneous
  · rw [isUniversalForFiniteGroups_iff]; intro F _ _
    obtain ⟨emb⟩ := (isUniversalForFiniteGroups_iff.mp
      (EquivariantLFExt.isUniversalForFiniteGroups (iterStage G 0))) F
    exact ⟨emb.trans (MulEmbedding.ofInjective
      (SeqDirectLimit.of (iterStage G) (iterStep G) 1)
      (SeqDirectLimit.of_injective (iterStep_injective G) 1))⟩
  · rw [isUltrahomogeneousForFinite_iff]; intro H₁ H₂ _ _ e
    obtain ⟨n, liftMap, hlift⟩ := SeqDirectLimit.exists_finset_of
      (G := iterStage G) (φ := iterStep G) (Sum.elim (fun x : H₁ ↦ x.1) (fun y : H₂ ↦ y.1))
    let ιn := SeqDirectLimit.of (iterStage G) (iterStep G) n
    let ιsucc : EquivariantLFExt (iterStage G n) →* SeqDirectLimit (iterStage G) (iterStep G) :=
      SeqDirectLimit.of (iterStage G) (iterStep G) (n + 1)
    have hιn : Function.Injective ιn := SeqDirectLimit.of_injective (iterStep_injective G) n
    let e₁ := comapMulEquivOfSubsetRange ιn hιn H₁ fun x ↦ ⟨liftMap (Sum.inl x), hlift (Sum.inl x)⟩
    let e₂ := comapMulEquivOfSubsetRange ιn hιn H₂ fun y ↦ ⟨liftMap (Sum.inr y), hlift (Sum.inr y)⟩
    have : Finite (H₁.comap ιn) := Finite.of_equiv H₁ e₁.symm.toEquiv
    have : Finite (H₂.comap ιn) := Finite.of_equiv H₂ e₂.symm.toEquiv
    obtain ⟨c, hc⟩ := EquivariantLFExt.exists_conj_inlHom_of_mulEquiv
      (H₁.comap ιn) (H₂.comap ιn) (e₁.trans (e.trans e₂.symm))
    refine ⟨ιsucc c, fun x ↦ ?_⟩; let a := e₁.symm x
    have htarget : (e₁.trans (e.trans e₂.symm)) a = e₂.symm (e x) := by simp [a]
    have hstage : c * EquivariantLFExt.inlHom (iterStage G n) a.1 * c⁻¹ =
        EquivariantLFExt.inlHom (iterStage G n) (e₂.symm (e x)).1 := by
      have h := hc a; rw [htarget] at h; exact h
    have hl : ιsucc (EquivariantLFExt.inlHom (iterStage G n) a.1) = x.1 :=
      (SeqDirectLimit.of_step_apply (G := iterStage G) (φ := iterStep G) n a.1).trans
        (congr_arg Subtype.val (e₁.apply_symm_apply x))
    have hr : ιsucc (EquivariantLFExt.inlHom (iterStage G n) (e₂.symm (e x)).1) = (e x).1 :=
      (SeqDirectLimit.of_step_apply (G := iterStage G) (φ := iterStep G) n (e₂.symm (e x)).1).trans
        (congr_arg Subtype.val (e₂.apply_symm_apply (e x)))
    have happ := congr_arg ιsucc hstage
    rw [map_mul, map_mul, map_inv, hl, hr] at happ; exact happ

namespace HallGroup
/-- **Paolini–Shelah automorphism extension theorem (embedding form)**: every countable locally
finite group `G` admits an injective group homomorphism `f : G →* HallGroup` and an injective group
homomorphism `ext : MulAut G →* MulAut HallGroup` such that `ext φ (f g) = f (φ g)`. -/
theorem exists_injective_monoidHom_aut_extension {G : Type*} [Group G] [Countable G]
    [TauCeti.Group.IsLocallyFinite G] :
    ∃ (f : G →* HallGroup) (ext : MulAut G →* MulAut HallGroup),
      Function.Injective f ∧ Function.Injective ext ∧
        ∀ (φ : MulAut G) (g : G), ext φ (f g) = f (φ g) := by
  let Limit := SeqDirectLimit (iterStage G) (iterStep G)
  obtain ⟨Ψ⟩ := nonempty_mulEquiv_of_isWeaklyHomogeneousForFinite
    (iterLimit_isWeaklyHomogeneousForFinite G)
  let j₀ : G →* Limit := SeqDirectLimit.of (iterStage G) (iterStep G) 0
  have hj₀ : Function.Injective j₀ := SeqDirectLimit.of_injective (iterStep_injective G) 0
  let f : G →* HallGroup := Ψ.toMonoidHom.comp j₀
  have hf : Function.Injective f := Ψ.injective.comp hj₀
  let limitAut : MulAut G →* MulAut Limit :=
    { toFun := fun α ↦ SeqDirectLimit.mapMulAut (iterStage G) (iterStep G) (iterAut α)
        (iterAut_comm α)
      map_one' := by
        ext z; obtain ⟨n, x, rfl⟩ := SeqDirectLimit.exists_of z
        rw [SeqDirectLimit.mapMulAut_of, iterAut_one]; rfl
      map_mul' := fun α β ↦ by
        ext z; obtain ⟨n, x, rfl⟩ := SeqDirectLimit.exists_of z
        rw [SeqDirectLimit.mapMulAut_of, iterAut_mul, MulAut.mul_apply, MulAut.mul_apply,
          SeqDirectLimit.mapMulAut_of, SeqDirectLimit.mapMulAut_of] }
  let conjΨ : MulAut Limit ≃* MulAut HallGroup := MulAut.congr Ψ
  let ext : MulAut G →* MulAut HallGroup := conjΨ.toMonoidHom.comp limitAut
  have hcompat : ∀ (φ : MulAut G) (g : G), ext φ (f g) = f (φ g) := fun φ g ↦ by
    change Ψ (limitAut φ (Ψ.symm (Ψ (j₀ g)))) = Ψ (j₀ (φ g))
    rw [Ψ.symm_apply_apply]
    exact congr_arg Ψ
      (SeqDirectLimit.mapMulAut_of (iterStage G) (iterStep G) (iterAut φ) (iterAut_comm φ) 0 g)
  have hext : Function.Injective ext := fun φ₁ φ₂ h ↦ by
    ext g; apply hf; rw [← hcompat φ₁ g, ← hcompat φ₂ g, h]
  exact ⟨f, ext, hf, hext, hcompat⟩

/-- **Paolini–Shelah automorphism extension theorem (subgroup form)**: every countable locally
finite group `G` is isomorphic to a subgroup `G' ≤ HallGroup` admitting an injective group
homomorphism `ext : MulAut G' →* MulAut HallGroup` extending all automorphisms of `G'`. -/
theorem exists_subgroup_mulEquiv_aut_extension {G : Type*} [Group G] [Countable G]
    [TauCeti.Group.IsLocallyFinite G] :
    ∃ (G' : Subgroup HallGroup) (_ : Nonempty (G ≃* G'))
      (ext : MulAut G' →* MulAut HallGroup),
      Function.Injective ext ∧ ∀ (φ : MulAut G') (x : G'), ext φ x.1 = (φ x).1 := by
  obtain ⟨f, ext₀, hf, hext₀, hcompat⟩ := exists_injective_monoidHom_aut_extension (G := G)
  let G' : Subgroup HallGroup := f.range; let e : G ≃* G' := mulEquivRange f hf
  let tr : MulAut G' ≃* MulAut G := MulAut.congr e.symm
  let ext : MulAut G' →* MulAut HallGroup := ext₀.comp tr.toMonoidHom
  refine ⟨G', ⟨e⟩, ext, hext₀.comp tr.injective, fun φ x ↦ ?_⟩
  let g : G := e.symm x
  have hxg : f g = x.1 := congr_arg Subtype.val (e.apply_symm_apply x)
  have h1 := hcompat (tr φ) g; rw [hxg] at h1
  have h2 : f (tr φ g) = (φ x).1 := by change (e (e.symm (φ (e g)))).1 = (φ x).1; simp [g]
  exact h1.trans h2

/-- Concrete non-vacuity and non-commutativity corollary: extending $\mathrm{Aut}(V_4) \cong S_3$ of
`Multiplicative (ZMod 2 × ZMod 2)` into `MulAut HallGroup` shows `MulAut HallGroup` is
non-commutative. -/
theorem not_isMulCommutative_mulAut : ¬ IsMulCommutative (MulAut HallGroup) := by
  intro hcomm
  let V := Multiplicative (ZMod 2 × ZMod 2)
  obtain ⟨_, ext, _, hext, _⟩ := exists_injective_monoidHom_aut_extension (G := V)
  have h2 : ∀ z : ZMod 2, z + z = 0 := fun z ↦ by rw [← two_mul]; exact zero_mul z
  let α : MulAut V :=
    { toFun := fun v ↦ .ofAdd ((Multiplicative.toAdd v).1 + (Multiplicative.toAdd v).2,
        (Multiplicative.toAdd v).2)
      invFun := fun v ↦ .ofAdd ((Multiplicative.toAdd v).1 + (Multiplicative.toAdd v).2,
        (Multiplicative.toAdd v).2)
      left_inv := fun v ↦ Multiplicative.toAdd.injective
        (Prod.ext (by dsimp; rw [add_assoc, h2, add_zero]) rfl)
      right_inv := fun v ↦ Multiplicative.toAdd.injective
        (Prod.ext (by dsimp; rw [add_assoc, h2, add_zero]) rfl)
      map_mul' := fun u v ↦ by
        obtain ⟨⟨a₁, b₁⟩, rfl⟩ := Multiplicative.ofAdd.surjective u
        obtain ⟨⟨a₂, b₂⟩, rfl⟩ := Multiplicative.ofAdd.surjective v
        rw [← ofAdd_add, ← ofAdd_add]; congr 1; ext
        · dsimp; ring
        · rfl }
  let β : MulAut V :=
    { toFun := fun v ↦ .ofAdd ((Multiplicative.toAdd v).1,
        (Multiplicative.toAdd v).1 + (Multiplicative.toAdd v).2)
      invFun := fun v ↦ .ofAdd ((Multiplicative.toAdd v).1,
        (Multiplicative.toAdd v).1 + (Multiplicative.toAdd v).2)
      left_inv := fun v ↦ Multiplicative.toAdd.injective
        (Prod.ext rfl (by dsimp; rw [← add_assoc, h2, zero_add]))
      right_inv := fun v ↦ Multiplicative.toAdd.injective
        (Prod.ext rfl (by dsimp; rw [← add_assoc, h2, zero_add]))
      map_mul' := fun u v ↦ by
        obtain ⟨⟨a₁, b₁⟩, rfl⟩ := Multiplicative.ofAdd.surjective u
        obtain ⟨⟨a₂, b₂⟩, rfl⟩ := Multiplicative.ofAdd.surjective v
        rw [← ofAdd_add, ← ofAdd_add]; congr 1; ext
        · rfl
        · dsimp; ring }
  have heq : α * β = β * α := hext (by
    rw [map_mul, map_mul, hcomm.is_comm.comm (ext α) (ext β)])
  have hat := congr_arg Multiplicative.toAdd
    (MulEquiv.congr_fun heq (Multiplicative.ofAdd ((1 : ZMod 2), (0 : ZMod 2))))
  have hcalc₁ : Multiplicative.toAdd
      ((α * β) (Multiplicative.ofAdd ((1 : ZMod 2), (0 : ZMod 2)))) = (0, 1) := by
    change ((1 : ZMod 2) + ((1 : ZMod 2) + 0), (1 : ZMod 2) + 0) = (0, 1); decide
  have hcalc₂ : Multiplicative.toAdd
      ((β * α) (Multiplicative.ofAdd ((1 : ZMod 2), (0 : ZMod 2)))) = (1, 1) := by
    change ((1 : ZMod 2) + 0, ((1 : ZMod 2) + 0) + 0) = (1, 1); decide
  rw [hcalc₁, hcalc₂] at hat
  exact (by decide : ((0 : ZMod 2), (1 : ZMod 2)) ≠ ((1 : ZMod 2), (1 : ZMod 2))) hat
end HallGroup
end PaoliniShelah
end Group
end PaperLib
