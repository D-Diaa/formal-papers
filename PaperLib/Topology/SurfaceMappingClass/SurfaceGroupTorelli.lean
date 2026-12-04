module

public import PaperLib.GroupTheory.Automorphism.Outer
public import PaperLib.Topology.SurfaceMappingClass.SymplecticGeneration
public import Mathlib.GroupTheory.Torsion
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import TauCeti.GroupTheory.SurfaceGroup.Basic

import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.Group
import TauCeti.GroupTheory.SurfaceGroup.LowGenus

/-!
# Surface-Group Capped Homology, Peripheral Outer Automorphisms, and Torelli Rigidity

Under standard Lean axioms, algebraic infrastructure on `TauCeti.SurfaceGroup.Orientable g r`
supporting Ivanov's
Torelli torsion-freeness theorem and its boundary-component sharpness:

1. **General `MonoidHom.torelliSubgroup` rigidity**: torsion-freeness criteria and finite-subgroup
   elimination (`isMulTorsionFree_torelliSubgroup_iff_forall_isOfFinOrder`,
   `eq_bot_of_finite_subgroup_torelliSubgroup`, `inf_torelliSubgroup_eq_bot_of_finite`,
   `injective_domRestrict_of_finite_of_isMulTorsionFree_torelliSubgroup`).
2. **Peripheral outer automorphisms & boundary permutations**: `peripheralSubgroup`,
   `peripheralSubgroupFamily`, `peripheralOuterSubgroup`, `not_isConj_peripheral_of_ne`,
   `orientedPeripheralOuterSubgroup`, and `boundaryPermHom`.
3. **Capped homology representation & capped Torelli subgroup**: `cappedHomologyHom`,
   `cappedHomologyEnd`, `cappedHomologyRep`, and `cappedTorelliSubgroup`.
4. **Base cases & genus-2 infinitude witness**: torsion-freeness of `cappedTorelliSubgroup` at
   `(0, 0)`, `(0, 1)`, and `(1, 0)` (where it is `⊥`), plus the injective separating-waist twist
   `genusTwoWaistHom r` proving `Infinite (cappedTorelliSubgroup 2 r)` for all `r : ℕ`.
5. **Sharpness at `(g, r) = (1, 2)`**: the order-`2` boundary-swapping involution
   `twoHoledTorusSwapOut : cappedTorelliSubgroup 1 2`, proving
   `¬ IsMulTorsionFree (cappedTorelliSubgroup 1 2)`.

## Main declarations

* `MonoidHom.isMulTorsionFree_torelliSubgroup_iff_forall_isOfFinOrder`,
  `MonoidHom.eq_bot_of_finite_subgroup_torelliSubgroup`,
  `MonoidHom.inf_torelliSubgroup_eq_bot_of_finite`,
  `MonoidHom.injective_domRestrict_of_finite_of_isMulTorsionFree_torelliSubgroup`
* `TauCeti.SurfaceGroup.Orientable.peripheralSubgroup`, `peripheralSubgroupFamily`,
  `peripheralOuterSubgroup`, `not_isConj_peripheral_of_ne`, `orientedPeripheralOuterSubgroup`,
  `orientedPeripheralOuterSubgroup_le_peripheralOuterSubgroup`, `boundaryPermHom`,
  `boundaryPermHom_spec`
* `TauCeti.SurfaceGroup.Orientable.cappedHomologyHom`, `cappedHomologyEnd`, `cappedHomologyRep`,
  `cappedTorelliSubgroup`
* `TauCeti.SurfaceGroup.Orientable.isMulTorsionFree_cappedTorelliSubgroup_zero_zero`,
  `isMulTorsionFree_cappedTorelliSubgroup_zero_one`, `cappedTorelliSubgroup_one_zero_eq_bot`,
  `isMulTorsionFree_cappedTorelliSubgroup_one_zero`, `genusTwoWaistAut`, `genusTwoWaistHom`,
  `infinite_cappedTorelliSubgroup_two`
* `TauCeti.SurfaceGroup.Orientable.twoHoledTorusSwapHom`, `twoHoledTorusSwapAut`,
  `twoHoledTorusSwapOut`, `orderOf_twoHoledTorusSwapOut`,
  `not_isMulTorsionFree_cappedTorelliSubgroup_one_two`
-/

@[expose] public section

/-! ### 1. General (under standard Lean axioms) `MonoidHom.torelliSubgroup` rigidity lemmas -/

namespace MonoidHom

section TorelliRigidity

variable {G H : Type*} [Group G] [Group H]

/-- `ρ.torelliSubgroup` is torsion-free iff every finite-order element in `ker ρ` is trivial. -/
theorem isMulTorsionFree_torelliSubgroup_iff_forall_isOfFinOrder (ρ : G →* H) :
    IsMulTorsionFree ρ.torelliSubgroup ↔ ∀ x : G, IsOfFinOrder x → ρ x = 1 → x = 1 := by
  rw [isMulTorsionFree_iff_not_isOfFinOrder]
  refine ⟨fun htf x hfin hρ ↦ ?_, fun h x hx1 hfin ↦
    hx1 (Subtype.ext (h x.1 (ρ.torelliSubgroup.subtype.isOfFinOrder hfin)
      (mem_torelliSubgroup_iff.mp x.2)))⟩
  by_contra hx1
  obtain ⟨n, hn, hpow⟩ := isOfFinOrder_iff_pow_eq_one.mp hfin
  exact htf (a := ⟨x, mem_torelliSubgroup_iff.mpr hρ⟩) (fun hsub ↦ hx1 (congrArg Subtype.val hsub))
    (isOfFinOrder_iff_pow_eq_one.mpr ⟨n, hn, Subtype.ext (by simpa using hpow)⟩)

/-- If `ρ.torelliSubgroup` is torsion-free, every finite subgroup `K ≤ ρ.torelliSubgroup` is
trivial. -/
theorem eq_bot_of_finite_subgroup_torelliSubgroup {ρ : G →* H}
    (htf : IsMulTorsionFree ρ.torelliSubgroup) (K : Subgroup ρ.torelliSubgroup) [Finite K] :
    K = ⊥ := by
  rw [Subgroup.eq_bot_iff_forall]; intro x hx; by_contra hx1
  exact isMulTorsionFree_iff_not_isOfFinOrder.mp htf hx1
    (K.subtype.isOfFinOrder (isOfFinOrder_of_finite (⟨x, hx⟩ : K)))

/-- If `ρ.torelliSubgroup` is torsion-free, every finite subgroup `K ≤ G` satisfies
`K ⊓ ρ.torelliSubgroup = ⊥`. -/
theorem inf_torelliSubgroup_eq_bot_of_finite {ρ : G →* H}
    (htf : IsMulTorsionFree ρ.torelliSubgroup) (K : Subgroup G) [Finite K] :
    K ⊓ ρ.torelliSubgroup = ⊥ := by
  rw [Subgroup.eq_bot_iff_forall]; intro x hx
  exact (isMulTorsionFree_torelliSubgroup_iff_forall_isOfFinOrder ρ).mp htf x
    (K.subtype.isOfFinOrder (isOfFinOrder_of_finite (⟨x, hx.1⟩ : K)))
    (mem_torelliSubgroup_iff.mp hx.2)

/-- If `ρ.torelliSubgroup` is torsion-free, `ρ` restricts injectively to every finite subgroup
`K ≤ G`. -/
theorem injective_domRestrict_of_finite_of_isMulTorsionFree_torelliSubgroup {ρ : G →* H}
    (htf : IsMulTorsionFree ρ.torelliSubgroup) (K : Subgroup G) [Finite K] :
    Function.Injective (ρ.domRestrict K) := by
  rw [injective_iff_map_eq_one]; intro x hx; apply Subtype.ext
  have hmem : (x : G) ∈ K ⊓ ρ.torelliSubgroup := ⟨x.2, mem_torelliSubgroup_iff.mpr hx⟩
  rw [inf_torelliSubgroup_eq_bot_of_finite htf K] at hmem; exact Subgroup.mem_bot.mp hmem

end TorelliRigidity

end MonoidHom

/-! ### 2. Peripheral outer automorphism subgroups & boundary permutations -/

namespace TauCeti.SurfaceGroup.Orientable

section PeripheralOuter

/-- The `j`-th peripheral cyclic subgroup `⟨p_j⟩ ≤ S⁺(g, r)`. -/
def peripheralSubgroup (g r : ℕ) (j : Fin r) : Subgroup (Orientable g r) :=
  Subgroup.zpowers (peripheral g r j)

/-- The family `{⟨p_j⟩ | j : Fin r}` of peripheral cyclic subgroups of `S⁺(g, r)`. -/
def peripheralSubgroupFamily (g r : ℕ) : Set (Subgroup (Orientable g r)) :=
  Set.range (peripheralSubgroup g r)

/-- The outer automorphism subgroup of `S⁺(g, r)` preserving `peripheralSubgroupFamily g r` up to
conjugacy. -/
def peripheralOuterSubgroup (g r : ℕ) : Subgroup (MulAut.OutAut (Orientable g r)) :=
  MulAut.OutAut.familyPreservingSubgroup (peripheralSubgroupFamily g r)

/-- Definitional formula for `peripheralOuterSubgroup`. -/
theorem peripheralOuterSubgroup_def (g r : ℕ) :
    peripheralOuterSubgroup g r =
      MulAut.OutAut.familyPreservingSubgroup (peripheralSubgroupFamily g r) := rfl

/-- Membership characterization for `peripheralOuterSubgroup g r`. -/
@[simp, grind =] theorem mem_peripheralOuterSubgroup_iff {g r : ℕ}
    {x : MulAut.OutAut (Orientable g r)} :
    x ∈ peripheralOuterSubgroup g r ↔
      x ∈ MulAut.OutAut.familyPreservingSubgroup (peripheralSubgroupFamily g r) := Iff.rfl

/-- An outer automorphism `outAutMk φ` lies in `peripheralOuterSubgroup g r` iff `φ` preserves the
peripheral subgroup family up to conjugacy. -/
@[grind =] theorem outAutMk_mem_peripheralOuterSubgroup_iff {g r : ℕ}
    (φ : MulAut (Orientable g r)) :
    MulAut.outAutMk (Orientable g r) φ ∈ peripheralOuterSubgroup g r ↔
      MulAut.PreservesFamilyUpToConj (peripheralSubgroupFamily g r) φ :=
  MulAut.OutAut.outAutMk_mem_familyPreservingSubgroup_iff (peripheralSubgroupFamily g r) φ

private lemma toAdd_list_prod {A : Type*} [AddCommMonoid A] (l : List (Multiplicative A)) :
    Multiplicative.toAdd l.prod = (l.map Multiplicative.toAdd).sum := by
  induction l with | nil => rfl | cons _ _ ih => simp [ih]

/-- Distinct peripheral generators `p_j` and `p_k` (`j ≠ k`) are never conjugate in `S⁺(g, r)`. -/
theorem not_isConj_peripheral_of_ne {g r : ℕ} {j k : Fin r} (hjk : j ≠ k) :
    ¬ IsConj (peripheral g r j) (peripheral g r k) := by
  let γ : Fin r → Multiplicative ℤ := fun l ↦
    if l = j then Multiplicative.ofAdd 1 else if l = k then Multiplicative.ofAdd (-1) else 1
  have hrel : orientableWord (fun _ : Fin g ↦ (1 : Multiplicative ℤ)) (fun _ ↦ 1) γ = 1 := by
    rw [orientableWord_def]
    have h1 : (List.ofFn fun _ : Fin g ↦ (1 : Multiplicative ℤ)⁻¹ * 1⁻¹ * 1 * 1).prod = 1 :=
      List.prod_eq_one fun x hx ↦ by rcases List.mem_ofFn.mp hx with ⟨_, rfl⟩; simp
    have h2 : (List.ofFn γ).prod = 1 := by
      apply Multiplicative.toAdd.injective
      rw [toAdd_list_prod, List.map_ofFn, List.sum_ofFn, toAdd_one]
      have hfn : (fun l : Fin r ↦ Multiplicative.toAdd (γ l)) =
          fun l ↦ (if l = j then (1 : ℤ) else 0) + (if l = k then -1 else 0) := by
        ext l; by_cases hlj : l = j
        · subst hlj; simp [γ, hjk]
        · by_cases hlk : l = k
          · subst hlk; simp [γ, hlj]
          · simp [γ, hlj, hlk]
      simp only [Function.comp_def, hfn, Finset.sum_add_distrib, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte, add_neg_cancel]
    rw [h1, h2, one_mul]
  let f : Orientable g r →* Multiplicative ℤ := Orientable.lift (fun _ ↦ 1) (fun _ ↦ 1) γ hrel
  rw [isConj_iff]; rintro ⟨u, hu⟩
  have hmap := congrArg f hu
  rw [map_mul, map_mul, map_inv, mul_comm (f u), mul_assoc, mul_inv_cancel, mul_one] at hmap
  simp only [f, lift_peripheral, γ, ↓reduceIte, hjk.symm] at hmap
  have h1 : (1 : ℤ) = -1 := congrArg Multiplicative.toAdd hmap; omega

/-- Subgroup of `MulAut (Orientable g r)` sending each peripheral generator `p_j` to a conjugate of
`p_{σ j}` for a boundary permutation `σ : Equiv.Perm (Fin r)`. -/
def orientedPeripheralAutSubgroup (g r : ℕ) : Subgroup (MulAut (Orientable g r)) where
  carrier := {φ | ∃ (σ : Equiv.Perm (Fin r)) (c : Fin r → Orientable g r),
    ∀ j : Fin r, φ (peripheral g r j) = c j * peripheral g r (σ j) * (c j)⁻¹}
  one_mem' := ⟨1, fun _ ↦ 1, fun j ↦ by simp⟩
  mul_mem' {φ ψ} hφ hψ := by
    rcases hφ with ⟨σ₁, c₁, hc₁⟩; rcases hψ with ⟨σ₂, c₂, hc₂⟩
    refine ⟨σ₁ * σ₂, fun j ↦ φ (c₂ j) * c₁ (σ₂ j), fun j ↦ ?_⟩
    rw [MulAut.mul_apply, hc₂ j, map_mul, map_mul, map_inv, hc₁ (σ₂ j), Equiv.Perm.mul_apply]
    group
  inv_mem' {φ} hφ := by
    rcases hφ with ⟨σ, c, hc⟩
    refine ⟨σ⁻¹, fun k ↦ φ⁻¹ (c (σ⁻¹ k))⁻¹, fun k ↦ φ.injective ?_⟩
    have hσ : σ (σ⁻¹ k) = k := by simp
    have hpk := hc (σ⁻¹ k); rw [hσ] at hpk
    simp only [MulAut.apply_inv_self, map_mul, map_inv, hpk]; group

/-- Membership characterization for `orientedPeripheralAutSubgroup g r`. -/
@[grind =] theorem mem_orientedPeripheralAutSubgroup_iff {g r : ℕ}
    {φ : MulAut (Orientable g r)} :
    φ ∈ orientedPeripheralAutSubgroup g r ↔
      ∃ (σ : Equiv.Perm (Fin r)) (c : Fin r → Orientable g r),
        ∀ j : Fin r, φ (peripheral g r j) = c j * peripheral g r (σ j) * (c j)⁻¹ := Iff.rfl

/-- Every automorphism in `orientedPeripheralAutSubgroup g r` preserves `peripheralSubgroupFamily`
up to conjugacy. -/
theorem orientedPeripheralAutSubgroup_le_familyPreservingSubgroup (g r : ℕ) :
    orientedPeripheralAutSubgroup g r ≤
      MulAut.familyPreservingSubgroup (peripheralSubgroupFamily g r) := by
  have half : ∀ ψ ∈ orientedPeripheralAutSubgroup g r,
      ∀ B ∈ peripheralSubgroupFamily g r, ∃ B' ∈ peripheralSubgroupFamily g r,
        ∃ u : Orientable g r, (B.map ψ.toMonoidHom).map (MulAut.conj u).toMonoidHom = B' := by
    rintro ψ ⟨σ, c, hc⟩ _ ⟨j, rfl⟩
    refine ⟨peripheralSubgroup g r (σ j), ⟨σ j, rfl⟩, (c j)⁻¹, ?_⟩
    simp only [peripheralSubgroup, MonoidHom.map_zpowers]
    congr 1; simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply, hc j]; group
  exact fun φ hφ ↦ ⟨half φ hφ, half φ⁻¹ ((orientedPeripheralAutSubgroup g r).inv_mem hφ)⟩

/-- The subgroup of `MulAut.OutAut (Orientable g r)` represented by automorphisms mapping each
peripheral generator `p_j` to a conjugate of `p_{σ j}` for some `σ : Equiv.Perm (Fin r)`. -/
def orientedPeripheralOuterSubgroup (g r : ℕ) : Subgroup (MulAut.OutAut (Orientable g r)) :=
  (orientedPeripheralAutSubgroup g r).map (MulAut.outAutMk (Orientable g r))

/-- Definitional formula for `orientedPeripheralOuterSubgroup`. -/
theorem orientedPeripheralOuterSubgroup_def (g r : ℕ) :
    orientedPeripheralOuterSubgroup g r =
      (orientedPeripheralAutSubgroup g r).map (MulAut.outAutMk (Orientable g r)) := rfl

/-- An outer automorphism `outAutMk φ` lies in `orientedPeripheralOuterSubgroup g r` iff `φ`
permutes the peripheral generators `peripheral g r j` up to conjugacy preserving orientation. -/
@[grind =] theorem outAutMk_mem_orientedPeripheralOuterSubgroup_iff {g r : ℕ}
    (φ : MulAut (Orientable g r)) :
    MulAut.outAutMk (Orientable g r) φ ∈ orientedPeripheralOuterSubgroup g r ↔
      ∃ (σ : Equiv.Perm (Fin r)) (c : Fin r → Orientable g r),
        ∀ j : Fin r, φ (peripheral g r j) = c j * peripheral g r (σ j) * (c j)⁻¹ := by
  refine ⟨?_, fun h ↦ ⟨φ, h, rfl⟩⟩
  rintro ⟨ψ, hψ, heq⟩; rcases QuotientGroup.eq.mp heq with ⟨u, hu⟩
  have hmem : ψ⁻¹ * φ ∈ orientedPeripheralAutSubgroup g r :=
    hu ▸ ⟨1, fun _ ↦ u, fun j ↦ by simp [MulAut.conj_apply]⟩
  have hprod := (orientedPeripheralAutSubgroup g r).mul_mem hψ hmem
  rwa [mul_inv_cancel_left, mem_orientedPeripheralAutSubgroup_iff] at hprod

/-- Every oriented peripheral outer class preserves `peripheralSubgroupFamily` up to conjugacy. -/
theorem orientedPeripheralOuterSubgroup_le_peripheralOuterSubgroup (g r : ℕ) :
    orientedPeripheralOuterSubgroup g r ≤ peripheralOuterSubgroup g r :=
  Subgroup.map_mono (orientedPeripheralAutSubgroup_le_familyPreservingSubgroup g r)

/-- Uniqueness of the boundary permutation `σ` induced by an oriented peripheral outer class. -/
theorem boundaryPerm_unique {g r : ℕ} {φ₁ φ₂ : MulAut (Orientable g r)}
    (heq : MulAut.outAutMk (Orientable g r) φ₁ = MulAut.outAutMk (Orientable g r) φ₂)
    {σ₁ σ₂ : Equiv.Perm (Fin r)} {c₁ c₂ : Fin r → Orientable g r}
    (h₁ : ∀ j, φ₁ (peripheral g r j) = c₁ j * peripheral g r (σ₁ j) * (c₁ j)⁻¹)
    (h₂ : ∀ j, φ₂ (peripheral g r j) = c₂ j * peripheral g r (σ₂ j) * (c₂ j)⁻¹) :
    σ₁ = σ₂ := by
  obtain ⟨u, hu⟩ := MulAut.outAutMk_eq_iff.mp heq
  ext j; by_contra hne
  have hconj : IsConj (peripheral g r (σ₁ j)) (peripheral g r (σ₂ j)) := by
    rw [isConj_iff]; refine ⟨(c₂ j)⁻¹ * u * c₁ j, ?_⟩
    have hphi := hu (peripheral g r j); rw [h₁ j, h₂ j] at hphi
    calc ((c₂ j)⁻¹ * u * c₁ j) * peripheral g r (σ₁ j) * ((c₂ j)⁻¹ * u * c₁ j)⁻¹
        = (c₂ j)⁻¹ * (u * (c₁ j * peripheral g r (σ₁ j) * (c₁ j)⁻¹) * u⁻¹) * c₂ j := by group
      _ = (c₂ j)⁻¹ * (c₂ j * peripheral g r (σ₂ j) * (c₂ j)⁻¹) * c₂ j := by rw [← hphi]
      _ = peripheral g r (σ₂ j) := by group
  exact not_isConj_peripheral_of_ne (fun h ↦ hne (congrArg Fin.val h)) hconj

/-- Existence of a representative-independent boundary permutation for every element of
`orientedPeripheralOuterSubgroup g r`. -/
theorem exists_boundaryPerm_of_mem {g r : ℕ} (x : orientedPeripheralOuterSubgroup g r) :
    ∃ σ : Equiv.Perm (Fin r), ∀ φ : MulAut (Orientable g r),
      MulAut.outAutMk (Orientable g r) φ = x.1 →
        ∃ c : Fin r → Orientable g r,
          ∀ j : Fin r, φ (peripheral g r j) = c j * peripheral g r (σ j) * (c j)⁻¹ := by
  obtain ⟨ψ, ⟨σ, c, hc⟩, hψx⟩ := x.2
  refine ⟨σ, fun φ hφ ↦ ?_⟩
  obtain ⟨u, hu⟩ := MulAut.outAutMk_eq_iff.mp (hψx.trans hφ.symm)
  exact ⟨fun j ↦ u * c j, fun j ↦ by rw [hu (peripheral g r j), hc j]; group⟩

/-- The canonical boundary-permutation homomorphism
`orientedPeripheralOuterSubgroup g r →* Equiv.Perm (Fin r)`. -/
noncomputable def boundaryPermHom (g r : ℕ) :
    orientedPeripheralOuterSubgroup g r →* Equiv.Perm (Fin r) where
  toFun x := Classical.choose (exists_boundaryPerm_of_mem x)
  map_one' := by
    have h1 : MulAut.outAutMk (Orientable g r) 1 =
        ((1 : orientedPeripheralOuterSubgroup g r) : _) := map_one _
    obtain ⟨_, hc⟩ := Classical.choose_spec (exists_boundaryPerm_of_mem (1 : _)) 1 h1
    exact boundaryPerm_unique rfl hc (c₂ := fun _ ↦ 1) (fun j ↦ by simp)
  map_mul' x y := by
    obtain ⟨φ, hφ⟩ := MulAut.outAutMk_surjective (Orientable g r) x.1
    obtain ⟨ψ, hψ⟩ := MulAut.outAutMk_surjective (Orientable g r) y.1
    obtain ⟨c₁, hc₁⟩ := Classical.choose_spec (exists_boundaryPerm_of_mem x) φ hφ
    obtain ⟨c₂, hc₂⟩ := Classical.choose_spec (exists_boundaryPerm_of_mem y) ψ hψ
    have hxy : MulAut.outAutMk (Orientable g r) (φ * ψ) = (x * y : _).1 := by
      rw [map_mul, hφ, hψ]; rfl
    obtain ⟨_, hc₁₂⟩ := Classical.choose_spec (exists_boundaryPerm_of_mem (x * y)) (φ * ψ) hxy
    refine boundaryPerm_unique rfl hc₁₂
      (c₂ := fun j ↦ φ (c₂ j) * c₁ (Classical.choose (exists_boundaryPerm_of_mem y) j))
      fun j ↦ ?_
    rw [MulAut.mul_apply, hc₂ j, map_mul, map_mul, map_inv, hc₁ _, Equiv.Perm.mul_apply]; group

/-- Characterization of `boundaryPermHom g r x` on any automorphism representative `φ` of `x`. -/
theorem boundaryPermHom_spec {g r : ℕ} (x : orientedPeripheralOuterSubgroup g r)
    {φ : MulAut (Orientable g r)} (hφ : MulAut.outAutMk (Orientable g r) φ = x.1) :
    ∃ c : Fin r → Orientable g r, ∀ j : Fin r,
      φ (peripheral g r j) = c j * peripheral g r (boundaryPermHom g r x j) * (c j)⁻¹ :=
  Classical.choose_spec (exists_boundaryPerm_of_mem x) φ hφ

/-- Evaluating `boundaryPermHom g r x` from an explicit conjugacy witness on a representative. -/
theorem boundaryPermHom_eq_of_conj {g r : ℕ} {x : orientedPeripheralOuterSubgroup g r}
    {φ : MulAut (Orientable g r)} (hφ : MulAut.outAutMk (Orientable g r) φ = x.1)
    {σ : Equiv.Perm (Fin r)} {c : Fin r → Orientable g r}
    (hc : ∀ j : Fin r, φ (peripheral g r j) = c j * peripheral g r (σ j) * (c j)⁻¹) :
    boundaryPermHom g r x = σ := by
  obtain ⟨_, hc'⟩ := boundaryPermHom_spec x hφ; exact boundaryPerm_unique rfl hc' hc

end PeripheralOuter

/-! ### 3. Canonical capped homology representation & capped Torelli subgroup -/

section CappedHomology

/-- The canonical capped first integral homology homomorphism
`S⁺(g, r) →* Multiplicative (Fin g ⊕ Fin g → ℤ)`, mapping `a i, b i` to standard basis vectors
and killing all peripheral generators `p_j`. -/
def cappedHomologyHom (g r : ℕ) :
    Orientable g r →* Multiplicative (Fin g ⊕ Fin g → ℤ) :=
  Orientable.lift (fun i ↦ Multiplicative.ofAdd (Pi.single (.inl i) 1))
    (fun i ↦ Multiplicative.ofAdd (Pi.single (.inr i) 1)) (fun _ ↦ 1) (by
      rw [orientableWord_def, List.prod_eq_one, List.prod_eq_one, one_mul]
      · rintro _ hx; rcases List.mem_ofFn.mp hx with ⟨_, rfl⟩; rfl
      · rintro _ hx; rcases List.mem_ofFn.mp hx with ⟨_, rfl⟩
        rw [mul_comm _ (Multiplicative.ofAdd _)⁻¹, mul_assoc, mul_assoc,
          ← mul_assoc _ (Multiplicative.ofAdd _), inv_mul_cancel, one_mul, inv_mul_cancel])

/-- `cappedHomologyHom g r` sends handle generator `a g r i` to the `i`-th left basis vector. -/
@[simp, grind =] theorem cappedHomologyHom_a (g r : ℕ) (i : Fin g) :
    cappedHomologyHom g r (a g r i) = Multiplicative.ofAdd (Pi.single (.inl i) 1) :=
  lift_a _ _ _ _ i

/-- `cappedHomologyHom g r` sends handle generator `b g r i` to the `i`-th right basis vector. -/
@[simp, grind =] theorem cappedHomologyHom_b (g r : ℕ) (i : Fin g) :
    cappedHomologyHom g r (b g r i) = Multiplicative.ofAdd (Pi.single (.inr i) 1) :=
  lift_b _ _ _ _ i

/-- `cappedHomologyHom g r` annihilates every peripheral generator `peripheral g r j`. -/
@[simp, grind =] theorem cappedHomologyHom_peripheral (g r : ℕ) (j : Fin r) :
    cappedHomologyHom g r (peripheral g r j) = 1 := lift_peripheral _ _ _ _ j

/-- `cappedHomologyHom g r` is invariant under conjugation. -/
@[simp, grind =] theorem cappedHomologyHom_conj (g r : ℕ) (u x : Orientable g r) :
    cappedHomologyHom g r (u * x * u⁻¹) = cappedHomologyHom g r x := by
  rw [map_mul, map_mul, map_inv, mul_comm (cappedHomologyHom g r u), mul_assoc,
    mul_inv_cancel, mul_one]

/-- The `ℤ`-linear endomorphism of `Fin g ⊕ Fin g → ℤ` induced on basis vectors by
`φ : MulAut (Orientable g r)`. -/
def cappedHomologyEnd (g r : ℕ) (φ : MulAut (Orientable g r)) :
    (Fin g ⊕ Fin g → ℤ) →ₗ[ℤ] (Fin g ⊕ Fin g → ℤ) where
  toFun v :=
    ∑ s : Fin g ⊕ Fin g,
      v s • Multiplicative.toAdd (cappedHomologyHom g r (φ (Sum.elim (a g r) (b g r) s)))
  map_add' _ _ := by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' _ _ := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_smul, Finset.smul_sum]

/-- Action of `cappedHomologyEnd g r φ` on the left basis vector `Pi.single (.inl i) 1`. -/
@[simp, grind =]
theorem cappedHomologyEnd_single_inl (g r : ℕ) (φ : MulAut (Orientable g r)) (i : Fin g) :
    cappedHomologyEnd g r φ (Pi.single (.inl i) 1) =
      Multiplicative.toAdd (cappedHomologyHom g r (φ (a g r i))) := by
  simp [cappedHomologyEnd, Pi.single_apply]

/-- Action of `cappedHomologyEnd g r φ` on the right basis vector `Pi.single (.inr i) 1`. -/
@[simp, grind =]
theorem cappedHomologyEnd_single_inr (g r : ℕ) (φ : MulAut (Orientable g r)) (i : Fin g) :
    cappedHomologyEnd g r φ (Pi.single (.inr i) 1) =
      Multiplicative.toAdd (cappedHomologyHom g r (φ (b g r i))) := by
  simp [cappedHomologyEnd, Pi.single_apply]

/-- For every peripheral-preserving automorphism `φ`, `cappedHomologyEnd g r φ` intertwines
`cappedHomologyHom g r` with `φ`. -/
theorem cappedHomologyEnd_apply_toAdd (g r : ℕ) {φ : MulAut (Orientable g r)}
    (hφ : φ ∈ MulAut.familyPreservingSubgroup (peripheralSubgroupFamily g r))
    (x : Orientable g r) :
    cappedHomologyEnd g r φ (Multiplicative.toAdd (cappedHomologyHom g r x)) =
      Multiplicative.toAdd (cappedHomologyHom g r (φ x)) := by
  let lhs : Orientable g r →* Multiplicative (Fin g ⊕ Fin g → ℤ) :=
    (cappedHomologyEnd g r φ).toAddMonoidHom.toMultiplicative.comp (cappedHomologyHom g r)
  let rhs : Orientable g r →* Multiplicative (Fin g ⊕ Fin g → ℤ) :=
    (cappedHomologyHom g r).comp φ.toMonoidHom
  have hhom : lhs = rhs := by
    refine Orientable.hom_ext (fun i ↦ ?_) (fun i ↦ ?_) (fun j ↦ ?_)
    · change Multiplicative.ofAdd (cappedHomologyEnd g r φ _) = cappedHomologyHom g r (φ (a g r i))
      rw [cappedHomologyHom_a, toAdd_ofAdd, cappedHomologyEnd_single_inl, ofAdd_toAdd]
    · change Multiplicative.ofAdd (cappedHomologyEnd g r φ _) = cappedHomologyHom g r (φ (b g r i))
      rw [cappedHomologyHom_b, toAdd_ofAdd, cappedHomologyEnd_single_inr, ofAdd_toAdd]
    · change Multiplicative.ofAdd (cappedHomologyEnd g r φ _) =
        cappedHomologyHom g r (φ (peripheral g r j))
      rw [cappedHomologyHom_peripheral, toAdd_one, map_zero, ofAdd_zero]
      rcases hφ.1 (peripheralSubgroup g r j) ⟨j, rfl⟩ with ⟨_, ⟨k, rfl⟩, u, hu⟩
      have hmem : u * φ (peripheral g r j) * u⁻¹ ∈ peripheralSubgroup g r k :=
        hu ▸ ⟨φ (peripheral g r j), ⟨peripheral g r j, Subgroup.mem_zpowers _, rfl⟩, rfl⟩
      rcases Subgroup.mem_zpowers_iff.mp hmem with ⟨n, hn⟩
      rw [← cappedHomologyHom_conj g r u, ← hn, map_zpow, cappedHomologyHom_peripheral, one_zpow]
  simpa [lhs, rhs] using congrArg Multiplicative.toAdd (DFunLike.congr_fun hhom x)

/-- The identity automorphism acts as `LinearMap.id` on capped homology. -/
@[simp] theorem cappedHomologyEnd_one (g r : ℕ) : cappedHomologyEnd g r 1 = LinearMap.id := by
  ext s t; rcases s with i | i <;> simp [Pi.single_apply]

/-- Inner automorphisms act trivially on capped homology. -/
@[simp] theorem cappedHomologyEnd_conj (g r : ℕ) (c : Orientable g r) :
    cappedHomologyEnd g r (MulAut.conj c) = LinearMap.id := by
  ext s t; rcases s with i | i <;> simp [MulAut.conj_apply, Pi.single_apply]

/-- Functoriality of `cappedHomologyEnd` when the left factor preserves peripherals. -/
theorem cappedHomologyEnd_mul (g r : ℕ) {φ ψ : MulAut (Orientable g r)}
    (hφ : φ ∈ MulAut.familyPreservingSubgroup (peripheralSubgroupFamily g r)) :
    cappedHomologyEnd g r (φ * ψ) = (cappedHomologyEnd g r φ).comp (cappedHomologyEnd g r ψ) := by
  ext s t; rcases s with i | i <;> simp [cappedHomologyEnd_apply_toAdd g r hφ]

/-- Matrix-valued capped homology representation on peripheral-preserving automorphisms. -/
def cappedHomologyAutRep (g r : ℕ) :
    MulAut.familyPreservingSubgroup (peripheralSubgroupFamily g r) →* GL (Fin g ⊕ Fin g) ℤ where
  toFun φ :=
    { val := LinearMap.toMatrix' (cappedHomologyEnd g r φ.1)
      inv := LinearMap.toMatrix' (cappedHomologyEnd g r φ.1⁻¹)
      val_inv := by
        rw [← LinearMap.toMatrix'_comp, ← cappedHomologyEnd_mul g r φ.2, mul_inv_cancel,
          cappedHomologyEnd_one, LinearMap.toMatrix'_id]
      inv_val := by
        rw [← LinearMap.toMatrix'_comp,
          ← cappedHomologyEnd_mul g r ((MulAut.familyPreservingSubgroup _).inv_mem φ.2),
          inv_mul_cancel, cappedHomologyEnd_one, LinearMap.toMatrix'_id] }
  map_one' := Units.ext <| by
    change LinearMap.toMatrix' (cappedHomologyEnd g r 1) = 1
    rw [cappedHomologyEnd_one, LinearMap.toMatrix'_id]
  map_mul' φ ψ := Units.ext <| by
    change LinearMap.toMatrix' (cappedHomologyEnd g r (φ.1 * ψ.1)) =
      LinearMap.toMatrix' (cappedHomologyEnd g r φ.1) *
        LinearMap.toMatrix' (cappedHomologyEnd g r ψ.1)
    rw [cappedHomologyEnd_mul g r φ.2, LinearMap.toMatrix'_comp]

/-- Projection from peripheral-preserving automorphisms onto `peripheralOuterSubgroup g r`. -/
def peripheralAutToOuter (g r : ℕ) :
    MulAut.familyPreservingSubgroup (peripheralSubgroupFamily g r) →*
      peripheralOuterSubgroup g r where
  toFun φ := ⟨MulAut.outAutMk (Orientable g r) φ.1, ⟨φ.1, φ.2, rfl⟩⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' φ ψ := Subtype.ext (map_mul _ φ.1 ψ.1)

/-- `peripheralAutToOuter g r` is surjective onto `peripheralOuterSubgroup g r`. -/
theorem peripheralAutToOuter_surjective (g r : ℕ) :
    Function.Surjective (peripheralAutToOuter g r) := by
  rintro ⟨_, φ, hφ, rfl⟩; exact ⟨⟨φ, hφ⟩, rfl⟩

/-- Every inner automorphism in `peripheralAutToOuter g r` acts trivially on capped homology. -/
theorem ker_peripheralAutToOuter_le_ker_cappedHomologyAutRep (g r : ℕ) :
    (peripheralAutToOuter g r).ker ≤ (cappedHomologyAutRep g r).ker := by
  intro φ hφ
  have hout : MulAut.outAutMk (Orientable g r) φ.1 = 1 := congrArg Subtype.val hφ
  rw [MulAut.outAutMk_apply, QuotientGroup.eq_one_iff, MulAut.mem_innerAut_iff] at hout
  rcases hout with ⟨c, hc⟩; refine Units.ext ?_
  change LinearMap.toMatrix' (cappedHomologyEnd g r φ.1) = 1
  rw [← hc, cappedHomologyEnd_conj, LinearMap.toMatrix'_id]

/-- The canonical capped first integral homology representation
`peripheralOuterSubgroup g r →* GL (Fin g ⊕ Fin g) ℤ`. -/
noncomputable def cappedHomologyRep (g r : ℕ) :
    peripheralOuterSubgroup g r →* GL (Fin g ⊕ Fin g) ℤ :=
  (QuotientGroup.lift (peripheralAutToOuter g r).ker (cappedHomologyAutRep g r)
    (ker_peripheralAutToOuter_le_ker_cappedHomologyAutRep g r)).comp
    (QuotientGroup.quotientKerEquivOfSurjective (peripheralAutToOuter g r)
      (peripheralAutToOuter_surjective g r)).symm.toMonoidHom

/-- Evaluation of `cappedHomologyRep g r` on an outer class `outAutMk _ φ`. -/
theorem cappedHomologyRep_outAutMk {g r : ℕ} {φ : MulAut (Orientable g r)}
    (hφ : MulAut.PreservesFamilyUpToConj (peripheralSubgroupFamily g r) φ) :
    ((cappedHomologyRep g r ⟨MulAut.outAutMk (Orientable g r) φ,
        (outAutMk_mem_peripheralOuterSubgroup_iff φ).mpr hφ⟩ : GL (Fin g ⊕ Fin g) ℤ) :
        Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) =
      LinearMap.toMatrix' (cappedHomologyEnd g r φ) := by
  let e := QuotientGroup.quotientKerEquivOfSurjective (peripheralAutToOuter g r)
    (peripheralAutToOuter_surjective g r)
  have he : e.symm (peripheralAutToOuter g r ⟨φ, hφ⟩) = QuotientGroup.mk ⟨φ, hφ⟩ :=
    e.symm_apply_apply (QuotientGroup.mk ⟨φ, hφ⟩)
  change ((QuotientGroup.lift (peripheralAutToOuter g r).ker (cappedHomologyAutRep g r)
    (ker_peripheralAutToOuter_le_ker_cappedHomologyAutRep g r)
    (e.symm (peripheralAutToOuter g r ⟨φ, hφ⟩)) : GL (Fin g ⊕ Fin g) ℤ) :
      Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) = _
  rw [he]; rfl

/-- The matrix action of `cappedHomologyRep g r x` agrees with `cappedHomologyEnd g r φ`. -/
theorem cappedHomologyRep_mulVec {g r : ℕ} (x : peripheralOuterSubgroup g r)
    {φ : MulAut (Orientable g r)} (hφ : MulAut.outAutMk (Orientable g r) φ = x.1)
    (v : Fin g ⊕ Fin g → ℤ) :
    ((cappedHomologyRep g r x : GL (Fin g ⊕ Fin g) ℤ) :
        Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ).mulVec v = cappedHomologyEnd g r φ v := by
  have hpres : MulAut.PreservesFamilyUpToConj (peripheralSubgroupFamily g r) φ :=
    (outAutMk_mem_peripheralOuterSubgroup_iff φ).mp (hφ ▸ x.2)
  have hx : x = ⟨MulAut.outAutMk (Orientable g r) φ,
      (outAutMk_mem_peripheralOuterSubgroup_iff φ).mpr hpres⟩ := Subtype.ext hφ.symm
  rw [hx, cappedHomologyRep_outAutMk hpres, LinearMap.toMatrix'_mulVec]

/-- The **capped Torelli subgroup** of `peripheralOuterSubgroup g r`, defined as the kernel of
`cappedHomologyRep g r`. -/
noncomputable def cappedTorelliSubgroup (g r : ℕ) : Subgroup (peripheralOuterSubgroup g r) :=
  (cappedHomologyRep g r).torelliSubgroup

/-- Definitional formula for `cappedTorelliSubgroup`. -/
theorem cappedTorelliSubgroup_def (g r : ℕ) :
    cappedTorelliSubgroup g r = (cappedHomologyRep g r).torelliSubgroup := rfl

/-- Membership characterization for `cappedTorelliSubgroup g r`. -/
@[simp, grind =] theorem mem_cappedTorelliSubgroup_iff {g r : ℕ}
    {x : peripheralOuterSubgroup g r} :
    x ∈ cappedTorelliSubgroup g r ↔ cappedHomologyRep g r x = 1 := Iff.rfl

/-- Characterization of `outAutMk _ φ ∈ cappedTorelliSubgroup g r` via `cappedHomologyEnd`. -/
theorem outAutMk_mem_cappedTorelliSubgroup_iff {g r : ℕ} {φ : MulAut (Orientable g r)}
    (hφ : MulAut.PreservesFamilyUpToConj (peripheralSubgroupFamily g r) φ) :
    (⟨MulAut.outAutMk (Orientable g r) φ,
        (outAutMk_mem_peripheralOuterSubgroup_iff φ).mpr hφ⟩ : peripheralOuterSubgroup g r) ∈
      cappedTorelliSubgroup g r ↔ cappedHomologyEnd g r φ = LinearMap.id := by
  rw [mem_cappedTorelliSubgroup_iff, ← Units.val_inj, Units.val_one,
    cappedHomologyRep_outAutMk hφ, ← LinearMap.toMatrix'_id]
  exact LinearMap.toMatrix'.injective.eq_iff

end CappedHomology

/-! ### 4. Base cases (under standard Lean axioms) & infinite genus-2 witness -/

section BaseCases

private lemma fin_two_cases (i : Fin 2) : i = 0 ∨ i = 1 := by fin_cases i <;> simp

private lemma isMulTorsionFree_of_subsingleton {G : Type*} [Group G] [Subsingleton G] :
    IsMulTorsionFree G :=
  isMulTorsionFree_iff_not_isOfFinOrder.mpr fun x hx _ ↦ hx (Subsingleton.elim x 1)

private lemma isMulTorsionFree_cappedTorelliSubgroup_of_subsingleton {g r : ℕ}
    [Subsingleton (Orientable g r)] : IsMulTorsionFree (cappedTorelliSubgroup g r) := by
  have : Subsingleton (MulAut (Orientable g r)) :=
    ⟨fun _ _ ↦ MulEquiv.ext fun _ ↦ Subsingleton.elim _ _⟩
  have : Subsingleton (MulAut.OutAut (Orientable g r)) := ⟨fun x y ↦ by
    obtain ⟨φ, rfl⟩ := QuotientGroup.mk_surjective x
    obtain ⟨ψ, rfl⟩ := QuotientGroup.mk_surjective y; rw [Subsingleton.elim φ ψ]⟩
  exact isMulTorsionFree_of_subsingleton

/-- Base case `(g, r) = (0, 0)` (sphere): `cappedTorelliSubgroup 0 0` is torsion-free. -/
theorem isMulTorsionFree_cappedTorelliSubgroup_zero_zero :
    IsMulTorsionFree (cappedTorelliSubgroup 0 0) :=
  isMulTorsionFree_cappedTorelliSubgroup_of_subsingleton

/-- Base case `(g, r) = (0, 1)` (disc): `cappedTorelliSubgroup 0 1` is torsion-free. -/
theorem isMulTorsionFree_cappedTorelliSubgroup_zero_one :
    IsMulTorsionFree (cappedTorelliSubgroup 0 1) :=
  isMulTorsionFree_cappedTorelliSubgroup_of_subsingleton

/-- Base case `(g, r) = (1, 0)` (closed torus): `cappedTorelliSubgroup 1 0 = ⊥`. -/
theorem cappedTorelliSubgroup_one_zero_eq_bot : cappedTorelliSubgroup 1 0 = ⊥ := by
  have hinj : Function.Injective (cappedHomologyHom 1 0) := by
    let proj : Multiplicative (Fin 1 ⊕ Fin 1 → ℤ) →* Multiplicative (Fin 2 → ℤ) :=
      AddMonoidHom.toMultiplicative
        { toFun := fun v k ↦ if k = 0 then v (.inl 0) else v (.inr 0)
          map_zero' := by ext k; by_cases hk : k = 0 <;> simp [hk]
          map_add' := fun v w ↦ by ext k; by_cases hk : k = 0 <;> simp [hk] }
    have hcomp : proj.comp (cappedHomologyHom 1 0) = torusEquiv.toMonoidHom := by
      refine Orientable.hom_ext (fun i ↦ ?_) (fun i ↦ ?_) (fun j ↦ j.elim0) <;>
        (obtain rfl : i = 0 := Subsingleton.elim i 0
         apply Multiplicative.toAdd.injective; ext k; fin_cases k <;> simp [proj])
    exact Function.Injective.of_comp (f := proj) <| by
      change Function.Injective (proj.comp (cappedHomologyHom 1 0))
      rw [hcomp]; exact torusEquiv.injective
  rw [Subgroup.eq_bot_iff_forall]; intro x hx
  obtain ⟨φ, hφ⟩ := MulAut.outAutMk_surjective (Orientable 1 0) x.1
  have hpres : MulAut.PreservesFamilyUpToConj (peripheralSubgroupFamily 1 0) φ :=
    (outAutMk_mem_peripheralOuterSubgroup_iff φ).mp (hφ ▸ x.2)
  have hx' : x = ⟨MulAut.outAutMk (Orientable 1 0) φ,
      (outAutMk_mem_peripheralOuterSubgroup_iff φ).mpr hpres⟩ := Subtype.ext hφ.symm
  rw [hx', outAutMk_mem_cappedTorelliSubgroup_iff hpres] at hx
  have hφ1 : φ = 1 := by
    ext u; apply hinj; apply Multiplicative.toAdd.injective
    have hact := cappedHomologyEnd_apply_toAdd 1 0 hpres u
    rw [hx, LinearMap.id_apply] at hact; exact hact.symm
  apply Subtype.ext; rw [← hφ, hφ1, map_one]; rfl

/-- Base case `(g, r) = (1, 0)` (closed torus): `cappedTorelliSubgroup 1 0` is torsion-free. -/
theorem isMulTorsionFree_cappedTorelliSubgroup_one_zero :
    IsMulTorsionFree (cappedTorelliSubgroup 1 0) := by
  have h1 : ∀ z : cappedTorelliSubgroup 1 0, z.1 = 1 := fun z ↦
    Subgroup.mem_bot.mp ((SetLike.ext_iff.mp cappedTorelliSubgroup_one_zero_eq_bot z.1).mp z.2)
  have : Subsingleton (cappedTorelliSubgroup 1 0) :=
    ⟨fun x y ↦ Subtype.ext ((h1 x).trans (h1 y).symm)⟩
  exact isMulTorsionFree_of_subsingleton

end BaseCases

section GenusTwoWaist

/-- The separating-waist commutator `δ = a₀⁻¹ * b₀⁻¹ * a₀ * b₀` in `S⁺(2, r)`. -/
def genusTwoWaistDelta (r : ℕ) : Orientable 2 r :=
  (a 2 r 0)⁻¹ * (b 2 r 0)⁻¹ * a 2 r 0 * b 2 r 0

/-- Conjugating `a₀, b₀` by `δ ^ n` fixes the commutator `[a₀, b₀] = δ`. -/
theorem conj_genusTwoWaistDelta_commutator (r : ℕ) (n : ℤ) :
    let δ := genusTwoWaistDelta r
    (δ ^ n * a 2 r 0 * δ ^ (-n))⁻¹ * (δ ^ n * b 2 r 0 * δ ^ (-n))⁻¹ *
      (δ ^ n * a 2 r 0 * δ ^ (-n)) * (δ ^ n * b 2 r 0 * δ ^ (-n)) = δ := by
  intro δ
  have hδ : (a 2 r 0)⁻¹ * (b 2 r 0)⁻¹ * a 2 r 0 * b 2 r 0 = δ := rfl
  calc (δ ^ n * a 2 r 0 * δ ^ (-n))⁻¹ * (δ ^ n * b 2 r 0 * δ ^ (-n))⁻¹ *
          (δ ^ n * a 2 r 0 * δ ^ (-n)) * (δ ^ n * b 2 r 0 * δ ^ (-n))
      = δ ^ n * ((a 2 r 0)⁻¹ * (b 2 r 0)⁻¹ * a 2 r 0 * b 2 r 0) * δ ^ (-n) := by group
    _ = δ ^ n * δ * δ ^ (-n) := by rw [hδ]
    _ = δ := by group

/-- Endomorphism of `S⁺(2, r)` induced by the `n`-th power of the separating-waist Dehn twist. -/
def genusTwoWaistEnd (r : ℕ) (n : ℤ) : Orientable 2 r →* Orientable 2 r :=
  Orientable.lift
    (fun i : Fin 2 ↦
      if i = 0 then (genusTwoWaistDelta r) ^ n * a 2 r 0 * (genusTwoWaistDelta r) ^ (-n)
      else a 2 r i)
    (fun i : Fin 2 ↦
      if i = 0 then (genusTwoWaistDelta r) ^ n * b 2 r 0 * (genusTwoWaistDelta r) ^ (-n)
      else b 2 r i)
    (peripheral 2 r) (by
      have hrel := orientableWord_a_b_peripheral 2 r
      rw [orientableWord_def, List.ofFn_succ, List.ofFn_succ, List.ofFn_zero] at hrel ⊢
      simp only [List.prod_cons, List.prod_nil, mul_one, Fin.succ_zero_eq_one, ↓reduceIte,
        (by decide : (1 : Fin 2) ≠ 0)] at hrel ⊢
      rw [conj_genusTwoWaistDelta_commutator r n]; exact hrel)

/-- Action of `genusTwoWaistEnd r n` on generator `a 2 r 0`. -/
@[simp, grind =] theorem genusTwoWaistEnd_a_zero (r : ℕ) (n : ℤ) : genusTwoWaistEnd r n (a 2 r 0) =
    (genusTwoWaistDelta r) ^ n * a 2 r 0 * (genusTwoWaistDelta r) ^ (-n) := by
  simp [genusTwoWaistEnd]

/-- Action of `genusTwoWaistEnd r n` on generator `b 2 r 0`. -/
@[simp, grind =] theorem genusTwoWaistEnd_b_zero (r : ℕ) (n : ℤ) : genusTwoWaistEnd r n (b 2 r 0) =
    (genusTwoWaistDelta r) ^ n * b 2 r 0 * (genusTwoWaistDelta r) ^ (-n) := by
  simp [genusTwoWaistEnd]

/-- `genusTwoWaistEnd r n` fixes generator `a 2 r 1`. -/
@[simp, grind =] theorem genusTwoWaistEnd_a_one (r : ℕ) (n : ℤ) :
    genusTwoWaistEnd r n (a 2 r 1) = a 2 r 1 := by simp [genusTwoWaistEnd]

/-- `genusTwoWaistEnd r n` fixes generator `b 2 r 1`. -/
@[simp, grind =] theorem genusTwoWaistEnd_b_one (r : ℕ) (n : ℤ) :
    genusTwoWaistEnd r n (b 2 r 1) = b 2 r 1 := by simp [genusTwoWaistEnd]

/-- `genusTwoWaistEnd r n` fixes every peripheral generator `peripheral 2 r j`. -/
@[simp, grind =] theorem genusTwoWaistEnd_peripheral (r : ℕ) (n : ℤ) (j : Fin r) :
    genusTwoWaistEnd r n (peripheral 2 r j) = peripheral 2 r j := by simp [genusTwoWaistEnd]

/-- `genusTwoWaistEnd r n` fixes the separating-waist commutator `genusTwoWaistDelta r`. -/
@[simp] theorem genusTwoWaistEnd_delta (r : ℕ) (n : ℤ) :
    genusTwoWaistEnd r n (genusTwoWaistDelta r) = genusTwoWaistDelta r := by
  rw [genusTwoWaistDelta, map_mul, map_mul, map_mul, map_inv, map_inv,
    genusTwoWaistEnd_a_zero, genusTwoWaistEnd_b_zero]
  exact conj_genusTwoWaistDelta_commutator r n

/-- The `0`-th separating-waist twist endomorphism is the identity. -/
theorem genusTwoWaistEnd_zero (r : ℕ) : genusTwoWaistEnd r 0 = MonoidHom.id _ := by
  refine Orientable.hom_ext (fun i ↦ ?_) (fun i ↦ ?_) (fun _ ↦ by simp) <;>
    (rcases fin_two_cases i with rfl | rfl <;> simp)

/-- Composition of separating-waist twist endomorphisms adds their exponents. -/
theorem genusTwoWaistEnd_comp (r : ℕ) (m n : ℤ) :
    (genusTwoWaistEnd r m).comp (genusTwoWaistEnd r n) = genusTwoWaistEnd r (m + n) := by
  refine Orientable.hom_ext (fun i ↦ ?_) (fun i ↦ ?_) (fun _ ↦ by simp)
  · rcases fin_two_cases i with rfl | rfl
    · simp only [MonoidHom.comp_apply, genusTwoWaistEnd_a_zero, map_mul, map_zpow,
        genusTwoWaistEnd_delta]; group
    · simp
  · rcases fin_two_cases i with rfl | rfl
    · simp only [MonoidHom.comp_apply, genusTwoWaistEnd_b_zero, map_mul, map_zpow,
        genusTwoWaistEnd_delta]; group
    · simp

/-- Automorphism of `S⁺(2, r)` implementing the `n`-th power of the separating-waist Dehn twist:
conjugating `(a₀, b₀)` by `δ ^ n` and fixing `(a₁, b₁)` and all `p_j`. -/
def genusTwoWaistAut (r : ℕ) (n : ℤ) : MulAut (Orientable 2 r) :=
  MonoidHom.toMulEquiv (genusTwoWaistEnd r n) (genusTwoWaistEnd r (-n))
    (by rw [genusTwoWaistEnd_comp, neg_add_cancel, genusTwoWaistEnd_zero])
    (by rw [genusTwoWaistEnd_comp, add_neg_cancel, genusTwoWaistEnd_zero])

/-- Evaluation of `genusTwoWaistAut r n` agrees with `genusTwoWaistEnd r n`. -/
@[simp, grind =] theorem genusTwoWaistAut_apply (r : ℕ) (n : ℤ) (x : Orientable 2 r) :
    genusTwoWaistAut r n x = genusTwoWaistEnd r n x := rfl

/-- `genusTwoWaistAut r n` preserves `peripheralSubgroupFamily 2 r` up to conjugacy. -/
theorem preservesFamilyUpToConj_genusTwoWaistAut (r : ℕ) (n : ℤ) :
    MulAut.PreservesFamilyUpToConj (peripheralSubgroupFamily 2 r) (genusTwoWaistAut r n) :=
  orientedPeripheralAutSubgroup_le_familyPreservingSubgroup 2 r ⟨1, fun _ ↦ 1, fun _ ↦ by simp⟩

/-- `genusTwoWaistAut r n` acts trivially on capped integral homology. -/
theorem cappedHomologyEnd_genusTwoWaistAut (r : ℕ) (n : ℤ) :
    cappedHomologyEnd 2 r (genusTwoWaistAut r n) = LinearMap.id := by
  ext s t; rcases s with i | i <;> rcases fin_two_cases i with rfl | rfl <;> simp

/-- Canonical separating-waist twist homomorphism
`Multiplicative ℤ →* cappedTorelliSubgroup 2 r`. -/
noncomputable def genusTwoWaistHom (r : ℕ) :
    Multiplicative ℤ →* cappedTorelliSubgroup 2 r where
  toFun z :=
    ⟨⟨MulAut.outAutMk (Orientable 2 r) (genusTwoWaistAut r (Multiplicative.toAdd z)),
      (outAutMk_mem_peripheralOuterSubgroup_iff _).mpr
        (preservesFamilyUpToConj_genusTwoWaistAut r _)⟩,
      (outAutMk_mem_cappedTorelliSubgroup_iff
        (preservesFamilyUpToConj_genusTwoWaistAut r _)).mpr
        (cappedHomologyEnd_genusTwoWaistAut r _)⟩
  map_one' := Subtype.ext <| Subtype.ext <| by
    change MulAut.outAutMk (Orientable 2 r) (genusTwoWaistAut r 0) = 1
    rw [show genusTwoWaistAut r 0 = 1 from
      MulEquiv.ext fun x ↦ DFunLike.congr_fun (genusTwoWaistEnd_zero r) x, map_one]
  map_mul' z₁ z₂ := Subtype.ext <| Subtype.ext <| by
    change MulAut.outAutMk (Orientable 2 r)
        (genusTwoWaistAut r (Multiplicative.toAdd z₁ + Multiplicative.toAdd z₂)) =
      MulAut.outAutMk (Orientable 2 r) (genusTwoWaistAut r (Multiplicative.toAdd z₁)) *
        MulAut.outAutMk (Orientable 2 r) (genusTwoWaistAut r (Multiplicative.toAdd z₂))
    rw [show genusTwoWaistAut r (Multiplicative.toAdd z₁ + Multiplicative.toAdd z₂) =
        genusTwoWaistAut r (Multiplicative.toAdd z₁) *
          genusTwoWaistAut r (Multiplicative.toAdd z₂) from
      MulEquiv.ext fun x ↦ (DFunLike.congr_fun (genusTwoWaistEnd_comp r _ _) x).symm, map_mul]

private def sl2U : Matrix.SpecialLinearGroup (Fin 2) ℤ :=
  ⟨Matrix.of fun i j : Fin 2 ↦ if i = 0 then 1 else if j = 0 then 0 else 1,
    by rw [Matrix.det_fin_two]; decide⟩

private def sl2V : Matrix.SpecialLinearGroup (Fin 2) ℤ :=
  ⟨Matrix.of fun i j : Fin 2 ↦ if j = 0 then 1 else if i = 0 then 0 else 1,
    by rw [Matrix.det_fin_two]; decide⟩

private def sl2WMat : Matrix (Fin 2) (Fin 2) ℤ :=
  Matrix.of fun i j : Fin 2 ↦
    if i = 0 then (if j = 0 then 3 else 1) else (if j = 0 then -1 else 0)

private lemma sl2W_val :
    ((sl2U⁻¹ * sl2V⁻¹ * sl2U * sl2V : Matrix.SpecialLinearGroup (Fin 2) ℤ) :
      Matrix (Fin 2) (Fin 2) ℤ) = sl2WMat := by
  simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_inv]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [sl2U, sl2V, sl2WMat, Matrix.adjugate_fin_two, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.vecHead, Matrix.vecTail]

private lemma sl2WMat_pow_ineq (k : ℕ) (hk : 1 ≤ k) :
    -(sl2WMat ^ k) 1 0 < (sl2WMat ^ k) 0 0 ∧ 1 ≤ -(sl2WMat ^ k) 1 0 := by
  induction k with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero => rw [pow_one]; simp [sl2WMat]
    | succ m' =>
      obtain ⟨hlt, hge⟩ := ih (Nat.succ_pos m'); rw [pow_succ']
      have h00 : (sl2WMat * sl2WMat ^ (m' + 1)) 0 0 =
          3 * (sl2WMat ^ (m' + 1)) 0 0 + (sl2WMat ^ (m' + 1)) 1 0 := by
        rw [Matrix.mul_apply, Fin.sum_univ_two]; simp [sl2WMat]
      have h10 : (sl2WMat * sl2WMat ^ (m' + 1)) 1 0 = -(sl2WMat ^ (m' + 1)) 0 0 := by
        rw [Matrix.mul_apply, Fin.sum_univ_two]; simp [sl2WMat]
      rw [h00, h10]; omega

private lemma sl2W_zpow_not_comm_sl2U {n : ℤ} (hn : n ≠ 0) :
    (sl2U⁻¹ * sl2V⁻¹ * sl2U * sl2V) ^ n * sl2U ≠
      sl2U * (sl2U⁻¹ * sl2V⁻¹ * sl2U * sl2V) ^ n := by
  set W := sl2U⁻¹ * sl2V⁻¹ * sl2U * sl2V
  have hnat : ∀ k : ℕ, 1 ≤ k → W ^ k * sl2U ≠ sl2U * W ^ k := fun k hk hcomm ↦ by
    have hmat : ((W ^ k * sl2U : Matrix.SpecialLinearGroup (Fin 2) ℤ) :
        Matrix (Fin 2) (Fin 2) ℤ) = ((sl2U * W ^ k : Matrix.SpecialLinearGroup (Fin 2) ℤ) :
        Matrix (Fin 2) (Fin 2) ℤ) := congrArg Subtype.val hcomm
    simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_pow] at hmat
    rw [show (W : Matrix (Fin 2) (Fin 2) ℤ) = sl2WMat from sl2W_val] at hmat
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℤ ↦ M 0 0) hmat
    simp only [Matrix.mul_apply, Fin.sum_univ_two, sl2U, Matrix.of_apply, ↓reduceIte,
      (by decide : (1 : Fin 2) ≠ 0), mul_one, mul_zero, one_mul, add_zero] at h00
    have hge := (sl2WMat_pow_ineq k hk).2; omega
  intro hcomm
  rcases Int.eq_nat_or_neg n with ⟨k, rfl | rfl⟩
  · exact hnat k (Nat.pos_of_ne_zero fun hk0 ↦ hn (by simp [hk0])) (by rwa [zpow_natCast] at hcomm)
  · rw [zpow_neg, zpow_natCast] at hcomm
    refine hnat k (Nat.pos_of_ne_zero fun hk0 ↦ hn (by simp [hk0])) ?_
    calc W ^ k * sl2U = W ^ k * (sl2U * (W ^ k)⁻¹) * W ^ k := by group
      _ = W ^ k * ((W ^ k)⁻¹ * sl2U) * W ^ k := by rw [← hcomm]
      _ = sl2U * W ^ k := by group

/-- The separating-waist twist homomorphism `genusTwoWaistHom r` is injective for every `r`. -/
theorem injective_genusTwoWaistHom (r : ℕ) : Function.Injective (genusTwoWaistHom r) := by
  rw [injective_iff_map_eq_one]; intro z hz
  have hout : MulAut.outAutMk (Orientable 2 r) (genusTwoWaistAut r (Multiplicative.toAdd z)) = 1 :=
    congrArg (fun t : cappedTorelliSubgroup 2 r ↦ t.1.1) hz
  rw [MulAut.outAutMk_apply, QuotientGroup.eq_one_iff, MulAut.mem_innerAut_iff] at hout
  rcases hout with ⟨c, hc⟩; set n : ℤ := Multiplicative.toAdd z
  have hn0 : n = 0 := by
    by_contra hn
    have hrel : orientableWord (fun i : Fin 2 ↦ if i = 0 then sl2U else sl2V)
        (fun i : Fin 2 ↦ if i = 0 then sl2V else sl2U)
        (fun _ : Fin r ↦ (1 : Matrix.SpecialLinearGroup (Fin 2) ℤ)) = 1 := by
      rw [orientableWord_def, List.ofFn_succ, List.ofFn_succ, List.ofFn_zero]
      have h2 : (List.ofFn fun _ : Fin r ↦ (1 : Matrix.SpecialLinearGroup (Fin 2) ℤ)).prod = 1 :=
        List.prod_eq_one fun x hx ↦ by rcases List.mem_ofFn.mp hx with ⟨_, rfl⟩; rfl
      rw [h2, mul_one]; simp only [List.prod_cons, List.prod_nil, mul_one, Fin.succ_zero_eq_one,
        ↓reduceIte, (by decide : (1 : Fin 2) ≠ 0)]; group
    let fold : Orientable 2 r →* Matrix.SpecialLinearGroup (Fin 2) ℤ :=
      Orientable.lift (fun i : Fin 2 ↦ if i = 0 then sl2U else sl2V)
        (fun i : Fin 2 ↦ if i = 0 then sl2V else sl2U) (fun _ ↦ 1) hrel
    have hfold_δ : fold (genusTwoWaistDelta r) = sl2U⁻¹ * sl2V⁻¹ * sl2U * sl2V := by
      simp [genusTwoWaistDelta, fold]
    have hCU : fold c * sl2U * (fold c)⁻¹ = sl2U := by
      simpa [MulAut.conj_apply, fold] using congrArg fold (DFunLike.congr_fun hc (b 2 r 1))
    have hWcomm : fold c * sl2U * (fold c)⁻¹ = (sl2U⁻¹ * sl2V⁻¹ * sl2U * sl2V) ^ n * sl2U *
        ((sl2U⁻¹ * sl2V⁻¹ * sl2U * sl2V) ^ n)⁻¹ := by
      simpa [MulAut.conj_apply, zpow_neg, fold, hfold_δ] using
        congrArg fold (DFunLike.congr_fun hc (a 2 r 0))
    rw [hCU] at hWcomm
    exact sl2W_zpow_not_comm_sl2U hn (mul_inv_eq_iff_eq_mul.mp hWcomm.symm)
  exact Multiplicative.toAdd.injective (hn0.trans toAdd_one.symm)

/-- For every `r : ℕ`, the genus-2 capped Torelli subgroup `cappedTorelliSubgroup 2 r` is
infinite. -/
theorem infinite_cappedTorelliSubgroup_two (r : ℕ) : Infinite (cappedTorelliSubgroup 2 r) :=
  Infinite.of_injective (genusTwoWaistHom r) (injective_genusTwoWaistHom r)

end GenusTwoWaist

/-! ### 5. Sharpness (under standard Lean axioms) counterexample at `(g, r) = (1, 2)` -/

section TwoHoledTorusSwap

/-- Defining relation identity `b * p₀ * p₁ = a⁻¹ * b * a` in `S⁺(1, 2)`. -/
theorem orientable_one_two_b_mul_peripherals :
    b 1 2 0 * peripheral 1 2 0 * peripheral 1 2 1 = (a 1 2 0)⁻¹ * b 1 2 0 * a 1 2 0 := by
  have hrel : (a 1 2 0)⁻¹ * (b 1 2 0)⁻¹ * a 1 2 0 * b 1 2 0 *
      (peripheral 1 2 0 * peripheral 1 2 1) = 1 := by
    have h := orientableWord_a_b_peripheral 1 2
    rw [orientableWord_def, List.ofFn_succ, List.ofFn_zero, List.ofFn_succ, List.ofFn_succ,
      List.ofFn_zero] at h
    simpa only [List.prod_cons, List.prod_nil, mul_one, Fin.succ_zero_eq_one] using h
  calc b 1 2 0 * peripheral 1 2 0 * peripheral 1 2 1
      = (a 1 2 0)⁻¹ * b 1 2 0 * a 1 2 0 * ((a 1 2 0)⁻¹ * (b 1 2 0)⁻¹ * a 1 2 0 * b 1 2 0 *
          (peripheral 1 2 0 * peripheral 1 2 1)) := by group
    _ = (a 1 2 0)⁻¹ * b 1 2 0 * a 1 2 0 := by rw [hrel, mul_one]

/-- Boundary-swapping endomorphism of `S⁺(1, 2)` sending `a ↦ a`, `b ↦ b * p₀`, `p₀ ↦ p₁`, and
`p₁ ↦ a⁻¹ * p₀ * a`. -/
def twoHoledTorusSwapHom : Orientable 1 2 →* Orientable 1 2 :=
  Orientable.lift (fun _ ↦ a 1 2 0) (fun _ ↦ b 1 2 0 * peripheral 1 2 0)
    (fun j ↦ if j = 0 then peripheral 1 2 1 else (a 1 2 0)⁻¹ * peripheral 1 2 0 * a 1 2 0) (by
      rw [orientableWord_def, List.ofFn_succ, List.ofFn_zero, List.ofFn_succ, List.ofFn_succ,
        List.ofFn_zero]
      simp only [List.prod_cons, List.prod_nil, mul_one, Fin.succ_zero_eq_one, ↓reduceIte,
        (by decide : (1 : Fin 2) ≠ 0)]
      set a₀ := a 1 2 0; set b₀ := b 1 2 0; set p₀ := peripheral 1 2 0; set p₁ := peripheral 1 2 1
      calc a₀⁻¹ * (b₀ * p₀)⁻¹ * a₀ * (b₀ * p₀) * (p₁ * (a₀⁻¹ * p₀ * a₀))
          = a₀⁻¹ * p₀⁻¹ * b₀⁻¹ * a₀ * (b₀ * p₀ * p₁) * a₀⁻¹ * p₀ * a₀ := by group
        _ = a₀⁻¹ * p₀⁻¹ * b₀⁻¹ * a₀ * (a₀⁻¹ * b₀ * a₀) * a₀⁻¹ * p₀ * a₀ := by
              rw [orientable_one_two_b_mul_peripherals]
        _ = 1 := by group)

/-- `twoHoledTorusSwapHom` fixes generator `a 1 2 i`. -/
@[simp, grind =] theorem twoHoledTorusSwapHom_a (i : Fin 1) :
    twoHoledTorusSwapHom (a 1 2 i) = a 1 2 0 := by simp [twoHoledTorusSwapHom]

/-- `twoHoledTorusSwapHom` sends generator `b 1 2 i` to `b 1 2 0 * peripheral 1 2 0`. -/
@[simp, grind =] theorem twoHoledTorusSwapHom_b (i : Fin 1) :
    twoHoledTorusSwapHom (b 1 2 i) = b 1 2 0 * peripheral 1 2 0 := by simp [twoHoledTorusSwapHom]

/-- `twoHoledTorusSwapHom` sends `peripheral 1 2 0` to `peripheral 1 2 1`. -/
@[simp, grind =] theorem twoHoledTorusSwapHom_peripheral_zero :
    twoHoledTorusSwapHom (peripheral 1 2 0) = peripheral 1 2 1 := by simp [twoHoledTorusSwapHom]

/-- `twoHoledTorusSwapHom` sends `peripheral 1 2 1` to `(a 1 2 0)⁻¹ * peripheral 1 2 0 * a 1 2 0`.
-/
@[simp, grind =] theorem twoHoledTorusSwapHom_peripheral_one :
    twoHoledTorusSwapHom (peripheral 1 2 1) = (a 1 2 0)⁻¹ * peripheral 1 2 0 * a 1 2 0 := by
  simp [twoHoledTorusSwapHom]

/-- The square of `twoHoledTorusSwapHom` is inner conjugation by `(a 1 2 0)⁻¹`. -/
theorem twoHoledTorusSwapHom_comp_self :
    twoHoledTorusSwapHom.comp twoHoledTorusSwapHom = (MulAut.conj ((a 1 2 0)⁻¹)).toMonoidHom := by
  refine Orientable.hom_ext (fun i ↦ ?_) (fun i ↦ ?_) (fun j ↦ ?_)
  · obtain rfl : i = 0 := Subsingleton.elim i 0
    simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply,
      twoHoledTorusSwapHom_a]; group
  · obtain rfl : i = 0 := Subsingleton.elim i 0
    simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply,
      twoHoledTorusSwapHom_b, map_mul, twoHoledTorusSwapHom_peripheral_zero, inv_inv]
    exact orientable_one_two_b_mul_peripherals
  · rcases fin_two_cases j with rfl | rfl <;> simp

/-- Explicit boundary-swapping automorphism of `S⁺(1, 2)` whose square is `MulAut.conj a⁻¹`. -/
def twoHoledTorusSwapAut : MulAut (Orientable 1 2) where
  toFun := twoHoledTorusSwapHom
  invFun x := a 1 2 0 * twoHoledTorusSwapHom x * (a 1 2 0)⁻¹
  left_inv x := by
    have hx := DFunLike.congr_fun twoHoledTorusSwapHom_comp_self x
    simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply, inv_inv] at hx
    dsimp only; rw [hx]; group
  right_inv x := by
    have hx := DFunLike.congr_fun twoHoledTorusSwapHom_comp_self x
    simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply, inv_inv] at hx
    rw [map_mul, map_mul, map_inv, twoHoledTorusSwapHom_a, hx]; group
  map_mul' := twoHoledTorusSwapHom.map_mul'

/-- Evaluation of `twoHoledTorusSwapAut` agrees with `twoHoledTorusSwapHom`. -/
@[simp, grind =] theorem twoHoledTorusSwapAut_apply (x : Orientable 1 2) :
    twoHoledTorusSwapAut x = twoHoledTorusSwapHom x := rfl

/-- `twoHoledTorusSwapAut` preserves `peripheralSubgroupFamily 1 2` up to conjugacy. -/
theorem preservesFamilyUpToConj_twoHoledTorusSwapAut :
    MulAut.PreservesFamilyUpToConj (peripheralSubgroupFamily 1 2) twoHoledTorusSwapAut :=
  orientedPeripheralAutSubgroup_le_familyPreservingSubgroup 1 2
    ⟨Equiv.swap 0 1, fun j ↦ if j = 0 then 1 else (a 1 2 0)⁻¹, fun j ↦ by
      rcases fin_two_cases j with rfl | rfl <;> simp⟩

/-- `twoHoledTorusSwapAut` acts trivially on capped integral homology. -/
theorem cappedHomologyEnd_twoHoledTorusSwapAut :
    cappedHomologyEnd 1 2 twoHoledTorusSwapAut = LinearMap.id := by
  ext s t; rcases s with i | i <;> obtain rfl : i = 0 := Subsingleton.elim i 0 <;> simp

/-- The boundary-swapping outer class `twoHoledTorusSwapOut` in `cappedTorelliSubgroup 1 2`. -/
noncomputable def twoHoledTorusSwapOut : cappedTorelliSubgroup 1 2 :=
  ⟨⟨MulAut.outAutMk (Orientable 1 2) twoHoledTorusSwapAut,
    (outAutMk_mem_peripheralOuterSubgroup_iff _).mpr preservesFamilyUpToConj_twoHoledTorusSwapAut⟩,
    (outAutMk_mem_cappedTorelliSubgroup_iff preservesFamilyUpToConj_twoHoledTorusSwapAut).mpr
      cappedHomologyEnd_twoHoledTorusSwapAut⟩

/-- `twoHoledTorusSwapOut` has square `1` in `cappedTorelliSubgroup 1 2`. -/
theorem twoHoledTorusSwapOut_sq : twoHoledTorusSwapOut ^ 2 = 1 := by
  apply Subtype.ext; apply Subtype.ext
  change (MulAut.outAutMk (Orientable 1 2) twoHoledTorusSwapAut) ^ 2 = 1
  rw [sq, ← map_mul, MulAut.outAutMk_apply, QuotientGroup.eq_one_iff, MulAut.mem_innerAut_iff]
  refine ⟨(a 1 2 0)⁻¹, MulEquiv.ext fun x ↦ ?_⟩
  simpa [MulAut.conj_apply] using (DFunLike.congr_fun twoHoledTorusSwapHom_comp_self x).symm

/-- `twoHoledTorusSwapOut` is nontrivial because it swaps non-conjugate peripheral generators. -/
theorem twoHoledTorusSwapOut_ne_one : twoHoledTorusSwapOut ≠ 1 := by
  intro h1
  have hout : MulAut.outAutMk (Orientable 1 2) twoHoledTorusSwapAut = 1 :=
    congrArg (fun t : cappedTorelliSubgroup 1 2 ↦ t.1.1) h1
  rw [MulAut.outAutMk_apply, QuotientGroup.eq_one_iff, MulAut.mem_innerAut_iff] at hout
  rcases hout with ⟨u, hu⟩
  exact not_isConj_peripheral_of_ne (by decide : (0 : Fin 2) ≠ 1)
    (isConj_iff.mpr ⟨u, by
      simpa [MulAut.conj_apply] using DFunLike.congr_fun hu (peripheral 1 2 0)⟩)

/-- `twoHoledTorusSwapOut` has exact multiplicative order `2` in `cappedTorelliSubgroup 1 2`. -/
theorem orderOf_twoHoledTorusSwapOut : orderOf twoHoledTorusSwapOut = 2 :=
  orderOf_eq_prime twoHoledTorusSwapOut_sq twoHoledTorusSwapOut_ne_one

/-- **Sharpness of `r ≤ 1` in Ivanov's Torelli torsion-freeness theorem**: at `(g, r) = (1, 2)`,
`cappedTorelliSubgroup 1 2` contains the order-`2` boundary-swapping involution
`twoHoledTorusSwapOut` and is therefore not torsion-free. -/
theorem not_isMulTorsionFree_cappedTorelliSubgroup_one_two :
    ¬ IsMulTorsionFree (cappedTorelliSubgroup 1 2) := fun htf ↦ by
  have hle := htf.orderOf_le_one twoHoledTorusSwapOut
  rw [orderOf_twoHoledTorusSwapOut] at hle; omega

end TwoHoledTorusSwap

end TauCeti.SurfaceGroup.Orientable
