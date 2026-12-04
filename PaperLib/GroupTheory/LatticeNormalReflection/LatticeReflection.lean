module

public import Mathlib.GroupTheory.Perm.Fin
public import Mathlib.GroupTheory.SpecificGroups.Quaternion
public import TauCeti.Algebra.Group.Subgroup.ModularLaw

import TauCeti.Algebra.Group.Subgroup.ZPowers

/-!
# Modular Lattice Elements, Permutable Subgroups, and Lattice Reflection of Dedekind Groups

This module develops Kurosh–Schmidt modular elements in general lattices, permutable (quasinormal)
and modular subgroups of groups, Dedekind and Hamiltonian groups, and reflection of subgroup-lattice
modularity and subgroup-normality across lattice homomorphisms and projectivities (subgroup-lattice
order isomorphisms):

- **Kurosh–Schmidt modular elements (`Order.IsModularElement`)**: elements $m \in L$ of a lattice
  satisfying both $(u \sqcup m) \sqcap v = u \sqcup (m \sqcap v)$ for $u \le v$ and
  $(u \sqcup m) \sqcap v = (u \sqcap v) \sqcup m$ for $m \le v$, together with boundary instances,
  characterization of modular lattices (`Order.isModularLattice_iff_forall_isModularElement`), and
  reflection and preservation along injective and surjective lattice homomorphisms and order
  isomorphisms.
- **Permutable subgroups (`Subgroup.IsPermutable`)**: subgroups $M \le G$ commuting setwise with
  every subgroup $H \le G$ ($MH = HM$), join-as-product characterization
  (`Subgroup.isPermutable_iff_forall_coe_sup_eq_mul`), lattice closure under $\bot$, $\top$, and
  $\sqcup$, functorial transport along surjective group homomorphisms and group isomorphisms, and
  the normal $\implies$ permutable $\implies$ modular subgroup hierarchy via Dedekind's modular law
  (`Subgroup.Normal.isPermutable`, `Subgroup.IsPermutable.isModularElement`,
  `Subgroup.Normal.isModularElement`).
- **Dedekind and Hamiltonian groups (`Group.IsDedekind`, `Group.IsHamiltonian`)**: equivalences
  characterizing Dedekind groups via normality of all subgroups, cyclic subgroups, elementwise
  power conjugation, normal closures, and normal cores (`Group.isDedekind_tfae`), subgroup-lattice
  modularity (`Group.IsDedekind.isModularLattice`), hereditary closure under subgroups, quotients,
  injective/surjective homomorphisms, and multiplicative equivalences, and lattice reflection of
  modularity and Dedekind structure along subgroup-lattice embeddings and projectivities
  (`Group.isModularLattice_subgroup_of_injective_latticeHom_of_isDedekind`,
  `Group.orderIso_normal_reflection_tfae`, `Group.isDedekind_iff_of_orderIso_normalClosure`,
  `Group.isDedekind_iff_of_orderIso_normalCore`).
- **Domain-authentic separation witnesses**: concrete positive and negative witnesses on
  `Multiplicative ℤ`, `QuaternionGroup 2`, `Equiv.Perm (Fin 3)`, and `DihedralGroup 4` separating
  abelian Dedekind groups, Hamiltonian groups, modular non-permutable subgroups, and non-modular
  subgroups.

## Main declarations

- `Order.IsModularElement`, `Order.isModularElement_iff`,
  `Order.isModularLattice_iff_forall_isModularElement`,
  `Order.IsModularElement.of_map_injective`, `Order.IsModularElement.map_of_surjective`,
  `Order.isModularElement_orderIso_iff`, `Order.isModularLattice_of_injective_latticeHom`,
  `Order.isModularLattice_of_surjective_latticeHom`, `Order.isModularLattice_congr`:
  Kurosh–Schmidt modular elements and lattice modularity reflection and preservation.
- `Subgroup.IsPermutable`, `Subgroup.isPermutable_iff`,
  `Subgroup.IsPermutable.coe_sup_eq_mul`, `Subgroup.IsPermutable.coe_sup_eq_mul_right`,
  `Subgroup.isPermutable_iff_forall_coe_sup_eq_mul`, `Subgroup.Normal.isPermutable`,
  `Subgroup.IsPermutable.sup`, `Subgroup.IsPermutable.map_of_surjective`,
  `Subgroup.isPermutable_comap_iff_of_surjective`, `Subgroup.isPermutable_map_mulEquiv_iff`,
  `Subgroup.IsPermutable.isModularElement`, `Subgroup.Normal.isModularElement`:
  permutable subgroups and the normal–permutable–modular subgroup hierarchy.
- `Group.IsDedekind`, `Group.IsHamiltonian`, `Group.isDedekind_iff`, `Group.isHamiltonian_iff`,
  `Group.isDedekind_iff_forall_zpowers_normal`, `Group.isDedekind_iff_forall_conj_mem_zpowers`,
  `Group.isDedekind_iff_forall_normalClosure_eq_self`,
  `Group.isDedekind_iff_forall_normalCore_eq_self`, `Group.isDedekind_tfae`,
  `Group.IsDedekind.isModularLattice`, `Group.IsDedekind.subgroup`, `Group.IsDedekind.quotient`,
  `Group.IsDedekind.of_injective`, `Group.IsDedekind.of_surjective`, `Group.isDedekind_congr`,
  `Group.isHamiltonian_congr`:
  Dedekind and Hamiltonian groups, equivalent characterizations, and hereditary/functorial closure.
- `Group.isModularLattice_subgroup_of_injective_latticeHom_of_isDedekind`,
  `Group.isModularLattice_subgroup_of_orderIso_of_isDedekind`,
  `Group.orderIso_normal_iff_normalClosure`, `Group.orderIso_normal_iff_normalCore`,
  `Group.orderIso_normalClosure_iff_normalCore`, `Group.orderIso_normal_reflection_tfae`,
  `Group.isDedekind_iff_of_orderIso_normal`, `Group.isDedekind_iff_of_orderIso_normalClosure`,
  `Group.isDedekind_iff_of_orderIso_normalCore`:
  reflection of subgroup-lattice modularity and Dedekind normality along lattice embeddings and
  projectivities.
-/

@[expose] public section

open scoped Pointwise

/-! ### 1. Kurosh–Schmidt Modular Elements in a General Lattice -/

namespace Order

section Basic

variable {α : Type*} [Lattice α]

/-- An element $m$ of a lattice $\alpha$ is a *Kurosh–Schmidt modular element* if for all
$u, v \in \alpha$,
1. $u \le v \implies (u \sqcup m) \sqcap v = u \sqcup (m \sqcap v)$, and
2. $m \le v \implies (u \sqcup m) \sqcap v = (u \sqcap v) \sqcup m$. -/
class IsModularElement (m : α) : Prop where
  /-- Left modular identity at $m$:
  $u \le v \implies (u \sqcup m) \sqcap v = u \sqcup (m \sqcap v)$. -/
  sup_inf_assoc_of_le : ∀ ⦃u v : α⦄, u ≤ v → (u ⊔ m) ⊓ v = u ⊔ (m ⊓ v)
  /-- Right modular identity at $m$:
  $m \le v \implies (u \sqcup m) \sqcap v = (u \sqcap v) \sqcup m$. -/
  inf_sup_assoc_of_le : ∀ ⦃u v : α⦄, m ≤ v → (u ⊔ m) ⊓ v = (u ⊓ v) ⊔ m

/-- Unfolding characterization of `Order.IsModularElement` via both Kurosh–Schmidt modular laws. -/
@[simp, grind =]
theorem isModularElement_iff {m : α} :
    IsModularElement m ↔
      (∀ ⦃u v : α⦄, u ≤ v → (u ⊔ m) ⊓ v = u ⊔ (m ⊓ v)) ∧
        (∀ ⦃u v : α⦄, m ≤ v → (u ⊔ m) ⊓ v = (u ⊓ v) ⊔ m) :=
  ⟨fun h ↦ ⟨h.sup_inf_assoc_of_le, h.inf_sup_assoc_of_le⟩, fun h ↦ ⟨h.1, h.2⟩⟩

/-- Symmetric left-join form of `IsModularElement.sup_inf_assoc_of_le`: if $m$ is modular and
$u \le v$, then $(m \sqcup u) \sqcap v = (m \sqcap v) \sqcup u$. -/
theorem IsModularElement.sup_inf_assoc_of_le_right {m : α} [hm : IsModularElement m]
    {u v : α} (huv : u ≤ v) :
    (m ⊔ u) ⊓ v = (m ⊓ v) ⊔ u := by
  rw [sup_comm m u, hm.sup_inf_assoc_of_le huv, sup_comm u (m ⊓ v)]

/-- Symmetric right-meet form of `IsModularElement.inf_sup_assoc_of_le`: if $m$ is modular and
$m \le v$, then $v \sqcap (u \sqcup m) = (v \sqcap u) \sqcup m$. -/
theorem IsModularElement.inf_sup_assoc_of_le_left {m : α} [hm : IsModularElement m]
    {u v : α} (hmv : m ≤ v) :
    v ⊓ (u ⊔ m) = (v ⊓ u) ⊔ m := by
  rw [inf_comm v (u ⊔ m), hm.inf_sup_assoc_of_le hmv, inf_comm u v]

/-- In a lattice with a bottom element, $\bot$ is a Kurosh–Schmidt modular element. -/
instance isModularElement_bot [OrderBot α] : IsModularElement (⊥ : α) where
  sup_inf_assoc_of_le _ _ huv := by simp [inf_eq_left.mpr huv]
  inf_sup_assoc_of_le _ _ _ := by simp

/-- In a lattice with a top element, $\top$ is a Kurosh–Schmidt modular element. -/
instance isModularElement_top [OrderTop α] : IsModularElement (⊤ : α) where
  sup_inf_assoc_of_le _ _ huv := by simp [sup_eq_right.mpr huv]
  inf_sup_assoc_of_le _ _ hmv := by simp [top_unique hmv]

/-- Every element of a modular lattice is a Kurosh–Schmidt modular element. -/
theorem IsModularElement.of_isModularLattice [IsModularLattice α] (m : α) :
    IsModularElement m where
  sup_inf_assoc_of_le _ _ huv := _root_.sup_inf_assoc_of_le m huv
  inf_sup_assoc_of_le u v hmv := by
    rw [inf_comm, ← _root_.inf_sup_assoc_of_le u hmv, inf_comm v u]

variable (α) in
/-- A lattice is modular if and only if every element is a Kurosh–Schmidt modular element. -/
theorem isModularLattice_iff_forall_isModularElement :
    IsModularLattice α ↔ ∀ m : α, IsModularElement m :=
  ⟨fun _ m ↦ IsModularElement.of_isModularLattice m,
    fun h ↦ ⟨fun m _ huv ↦ ((h m).sup_inf_assoc_of_le huv).le⟩⟩

end Basic

section LatticeMorphisms

variable {α β F : Type*} [Lattice α] [Lattice β]

/-- Injective lattice homomorphisms reflect Kurosh–Schmidt modular elements: if
$f : \alpha \to \beta$ is an injective lattice homomorphism and $f(m)$ is modular in $\beta$, then
$m$ is modular in $\alpha$. -/
theorem IsModularElement.of_map_injective [FunLike F α β] [LatticeHomClass F α β]
    {f : F} (hf : Function.Injective f) {m : α} (hm : IsModularElement (f m)) :
    IsModularElement m where
  sup_inf_assoc_of_le _ _ huv := hf <| by
    simpa only [map_inf, map_sup] using hm.sup_inf_assoc_of_le (OrderHomClass.mono f huv)
  inf_sup_assoc_of_le _ _ hmv := hf <| by
    simpa only [map_inf, map_sup] using hm.inf_sup_assoc_of_le (OrderHomClass.mono f hmv)

/-- Surjective lattice homomorphisms preserve Kurosh–Schmidt modular elements: if
$f : \alpha \to \beta$ is a surjective lattice homomorphism and $m$ is modular in $\alpha$, then
$f(m)$ is modular in $\beta$. -/
theorem IsModularElement.map_of_surjective [FunLike F α β] [LatticeHomClass F α β]
    {f : F} (hf : Function.Surjective f) {m : α} (hm : IsModularElement m) :
    IsModularElement (f m) where
  sup_inf_assoc_of_le u' v' huv := by
    obtain ⟨u, rfl⟩ := hf u'
    obtain ⟨v, rfl⟩ := hf v'
    have hfv : f (u ⊔ v) = f v := by rw [map_sup, sup_eq_right.mpr huv]
    calc (f u ⊔ f m) ⊓ f v
        = f ((u ⊔ m) ⊓ (u ⊔ v)) := by rw [map_inf, map_sup, hfv]
      _ = f (u ⊔ (m ⊓ (u ⊔ v))) := congrArg f (hm.sup_inf_assoc_of_le le_sup_left)
      _ = f u ⊔ (f m ⊓ f v) := by rw [map_sup, map_inf, hfv]
  inf_sup_assoc_of_le u' v' hmv := by
    obtain ⟨u, rfl⟩ := hf u'
    obtain ⟨v, rfl⟩ := hf v'
    have hfv : f (m ⊔ v) = f v := by rw [map_sup, sup_eq_right.mpr hmv]
    calc (f u ⊔ f m) ⊓ f v
        = f ((u ⊔ m) ⊓ (m ⊔ v)) := by rw [map_inf, map_sup, hfv]
      _ = f ((u ⊓ (m ⊔ v)) ⊔ m) := congrArg f (hm.inf_sup_assoc_of_le le_sup_left)
      _ = (f u ⊓ f v) ⊔ f m := by rw [map_sup, map_inf, hfv]

/-- Order isomorphisms between lattices preserve and reflect Kurosh–Schmidt modular elements. -/
@[grind =]
theorem isModularElement_orderIso_iff (e : α ≃o β) (m : α) :
    IsModularElement (e m) ↔ IsModularElement m :=
  ⟨IsModularElement.of_map_injective e.injective, IsModularElement.map_of_surjective e.surjective⟩

/-- Lattice modularity is reflected along any injective lattice homomorphism
$f : \alpha \to \beta$. -/
theorem isModularLattice_of_injective_latticeHom [FunLike F α β] [LatticeHomClass F α β]
    {f : F} (hf : Function.Injective f) [IsModularLattice β] :
    IsModularLattice α :=
  (isModularLattice_iff_forall_isModularElement α).mpr fun m ↦
    IsModularElement.of_map_injective hf (IsModularElement.of_isModularLattice (f m))

/-- Lattice modularity is preserved along any surjective lattice homomorphism
$f : \alpha \to \beta$. -/
theorem isModularLattice_of_surjective_latticeHom [FunLike F α β] [LatticeHomClass F α β]
    {f : F} (hf : Function.Surjective f) [IsModularLattice α] :
    IsModularLattice β :=
  (isModularLattice_iff_forall_isModularElement β).mpr fun b ↦ by
    obtain ⟨a, rfl⟩ := hf b
    exact IsModularElement.map_of_surjective hf (IsModularElement.of_isModularLattice a)

/-- Order-isomorphic lattices are simultaneously modular or non-modular. -/
theorem isModularLattice_congr (e : α ≃o β) :
    IsModularLattice α ↔ IsModularLattice β :=
  ⟨fun _ ↦ isModularLattice_of_surjective_latticeHom e.surjective,
    fun _ ↦ isModularLattice_of_injective_latticeHom e.injective⟩

end LatticeMorphisms

end Order

/-! ### 2. Permutable (Quasinormal) Subgroups and Modular Subgroups -/

namespace Subgroup

section IsPermutable

variable {G G' : Type*} [Group G] [Group G']

/-- A subgroup $M$ of a group $G$ is *permutable* (or *quasinormal*, Ore 1937) if $M$ commutes
setwise with every subgroup $H \le G$, i.e. $MH = HM$ as subsets of $G$. -/
class IsPermutable (M : Subgroup G) : Prop where
  /-- Setwise product commutativity $MH = HM$ with every subgroup $H \le G$. -/
  mul_comm_subgroup : ∀ H : Subgroup G, (M : Set G) * (H : Set G) = (H : Set G) * (M : Set G)

/-- Unfolding characterization of `Subgroup.IsPermutable`. -/
@[simp, grind =]
theorem isPermutable_iff {M : Subgroup G} :
    M.IsPermutable ↔
      ∀ H : Subgroup G, (M : Set G) * (H : Set G) = (H : Set G) * (M : Set G) :=
  ⟨fun h ↦ h.mul_comm_subgroup, fun h ↦ ⟨h⟩⟩

/-- If $M \le G$ is permutable, the carrier of the subgroup join $M \sqcup H$ equals the pointwise
product $MH$ for every $H \le G$. -/
theorem IsPermutable.coe_sup_eq_mul {M : Subgroup G} [hM : M.IsPermutable] (H : Subgroup G) :
    ((M ⊔ H : Subgroup G) : Set G) = (M : Set G) * (H : Set G) := by
  rw [sup_eq_closure_mul]
  refine Set.Subset.antisymm (fun x hx ↦ ?_) subset_closure
  induction hx using closure_induction'' with
  | mem _ hx => exact hx
  | inv_mem y hy =>
    have hinv : y⁻¹ ∈ ((M : Set G) * (H : Set G))⁻¹ := Set.inv_mem_inv.mpr hy
    rwa [mul_inv_rev, inv_coe_set, inv_coe_set, ← hM.mul_comm_subgroup H] at hinv
  | one => exact ⟨1, M.one_mem, 1, H.one_mem, mul_one 1⟩
  | mul u v _ _ ihu ihv =>
    have hmul : u * v ∈ ((M : Set G) * (H : Set G)) * ((M : Set G) * (H : Set G)) :=
      Set.mul_mem_mul ihu ihv
    rwa [mul_assoc, ← mul_assoc (H : Set G), ← hM.mul_comm_subgroup H, mul_assoc (M : Set G),
      coe_mul_coe, ← mul_assoc, coe_mul_coe] at hmul

/-- If $M \le G$ is permutable, the carrier of the subgroup join $H \sqcup M$ equals the pointwise
product $HM$ for every $H \le G$. -/
theorem IsPermutable.coe_sup_eq_mul_right {M : Subgroup G} [hM : M.IsPermutable]
    (H : Subgroup G) :
    ((H ⊔ M : Subgroup G) : Set G) = (H : Set G) * (M : Set G) := by
  rw [sup_comm, IsPermutable.coe_sup_eq_mul H, hM.mul_comm_subgroup H]

/-- Join-carrier characterization of permutability: a subgroup $M \le G$ is permutable if and only
if the carrier of $H \sqcup M$ equals the pointwise product $HM$ for every subgroup $H \le G$. -/
theorem isPermutable_iff_forall_coe_sup_eq_mul {M : Subgroup G} :
    M.IsPermutable ↔
      ∀ H : Subgroup G, ((H ⊔ M : Subgroup G) : Set G) = (H : Set G) * (M : Set G) := by
  refine ⟨fun _ H ↦ IsPermutable.coe_sup_eq_mul_right H, fun h ↦ ⟨fun H ↦ ?_⟩⟩
  calc (M : Set G) * (H : Set G)
      = (M : Set G)⁻¹ * (H : Set G)⁻¹ := by rw [inv_coe_set, inv_coe_set]
    _ = ((H : Set G) * (M : Set G))⁻¹ := (mul_inv_rev (H : Set G) (M : Set G)).symm
    _ = ((H ⊔ M : Subgroup G) : Set G)⁻¹ := by rw [← h H]
    _ = ((H ⊔ M : Subgroup G) : Set G) := inv_coe_set
    _ = (H : Set G) * (M : Set G) := h H

/-- Every normal subgroup of $G$ is permutable in $G$. -/
theorem Normal.isPermutable {N : Subgroup G} [N.Normal] : N.IsPermutable where
  mul_comm_subgroup H := (set_mul_normal_comm (H : Set G) N).symm

/-- The trivial subgroup $\bot$ is permutable in any group $G$. -/
instance isPermutable_bot : (⊥ : Subgroup G).IsPermutable :=
  Normal.isPermutable

/-- The whole group $\top$ is permutable in any group $G$. -/
instance isPermutable_top : (⊤ : Subgroup G).IsPermutable :=
  Normal.isPermutable

/-- The join $M_1 \sqcup M_2$ of two permutable subgroups is permutable. -/
instance IsPermutable.sup {M₁ M₂ : Subgroup G} [h₁ : M₁.IsPermutable] [h₂ : M₂.IsPermutable] :
    (M₁ ⊔ M₂).IsPermutable where
  mul_comm_subgroup H := by
    rw [IsPermutable.coe_sup_eq_mul M₂, mul_assoc, h₂.mul_comm_subgroup H, ← mul_assoc,
      h₁.mul_comm_subgroup H, mul_assoc]

/-- Surjective group homomorphisms map permutable subgroups to permutable subgroups. -/
theorem IsPermutable.map_of_surjective {M : Subgroup G} [hM : M.IsPermutable] {f : G →* G'}
    (hf : Function.Surjective f) : (M.map f).IsPermutable where
  mul_comm_subgroup H' := by
    have hcomap : (H'.comap f).map f = H' := map_comap_eq_self_of_surjective hf H'
    calc ((M.map f : Subgroup G') : Set G') * (H' : Set G')
        = (f '' (M : Set G)) * (f '' ((H'.comap f : Subgroup G) : Set G)) := by
            rw [← coe_map, ← coe_map, hcomap]
      _ = f '' ((M : Set G) * ((H'.comap f : Subgroup G) : Set G)) := (Set.image_mul f).symm
      _ = f '' (((H'.comap f : Subgroup G) : Set G) * (M : Set G)) := by
            rw [hM.mul_comm_subgroup (H'.comap f)]
      _ = (H' : Set G') * ((M.map f : Subgroup G') : Set G') := by
            rw [Set.image_mul f, ← coe_map, ← coe_map, hcomap]

/-- Along a surjective group homomorphism $f : G \to^* G'$, preimages of permutable subgroups are
permutable; conversely, if $M'.\mathrm{comap}\ f$ is permutable then $M'$ is permutable. -/
theorem isPermutable_comap_iff_of_surjective {f : G →* G'} (hf : Function.Surjective f)
    {M' : Subgroup G'} :
    (M'.comap f).IsPermutable ↔ M'.IsPermutable := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hmap := @IsPermutable.map_of_surjective G G' _ _ (M'.comap f) h f hf
    rwa [map_comap_eq_self_of_surjective hf M'] at hmap
  · rw [isPermutable_iff_forall_coe_sup_eq_mul] at h ⊢
    intro K
    refine Set.Subset.antisymm (fun x hx ↦ ?_)
      (mul_subset (le_sup_left : K ≤ K ⊔ M'.comap f) (le_sup_right : M'.comap f ≤ K ⊔ M'.comap f))
    have hfx : f x ∈ K.map f ⊔ M' := by
      have hle : (K ⊔ M'.comap f).map f ≤ K.map f ⊔ M' := by
        rw [map_sup]
        exact sup_le_sup_left (map_comap_le f M') _
      exact hle (mem_map_of_mem f hx)
    rw [← SetLike.mem_coe, h (K.map f)] at hfx
    rcases Set.mem_mul.mp hfx with ⟨_, ⟨k, hk, rfl⟩, m', hm', hmul⟩
    refine ⟨k, hk, k⁻¹ * x, ?_, mul_inv_cancel_left k x⟩
    change f (k⁻¹ * x) ∈ M'
    have hfeq : f (k⁻¹ * x) = m' := by
      rw [map_mul, map_inv, ← hmul, inv_mul_cancel_left]
    rwa [hfeq]

/-- Group isomorphisms preserve and reflect permutable subgroups. -/
@[grind =]
theorem isPermutable_map_mulEquiv_iff (e : G ≃* G') (M : Subgroup G) :
    (M.map (e : G →* G')).IsPermutable ↔ M.IsPermutable := by
  rw [map_equiv_eq_comap_symm, isPermutable_comap_iff_of_surjective e.symm.surjective]

/-- **Ore's theorem (permutable $\implies$ modular)**: every permutable subgroup $M \le G$ is a
Kurosh–Schmidt modular element of the subgroup lattice $\mathrm{Subgroup}\,G$. -/
theorem IsPermutable.isModularElement {M : Subgroup G} [M.IsPermutable] :
    Order.IsModularElement M where
  sup_inf_assoc_of_le U V hUV := by
    refine le_antisymm ?_ (le_inf (sup_le_sup_left inf_le_left U) (sup_le hUV inf_le_right))
    intro x hx
    rcases mem_inf.mp hx with ⟨hxUM, hxV⟩
    rw [← SetLike.mem_coe, IsPermutable.coe_sup_eq_mul_right U] at hxUM
    rcases Set.mem_mul.mp hxUM with ⟨u, hu, m, hm, rfl⟩
    have hmV : m ∈ V := by
      have huV : u⁻¹ ∈ V := V.inv_mem (hUV hu)
      simpa only [inv_mul_cancel_left] using V.mul_mem huV hxV
    exact mul_mem_sup hu ⟨hm, hmV⟩
  inf_sup_assoc_of_le U V hMV := by
    have hjoin : ((U ⊔ M : Subgroup G) : Set G) = (U : Set G) * (M : Set G) :=
      IsPermutable.coe_sup_eq_mul_right U
    have hded := Subgroup.inf_sup_assoc_of_le hjoin hMV
    rwa [inf_comm V U, inf_comm V (U ⊔ M), eq_comm] at hded

/-- Every normal subgroup $N \trianglelefteq G$ is a Kurosh–Schmidt modular element of
$\mathrm{Subgroup}\,G$. -/
theorem Normal.isModularElement {N : Subgroup G} [N.Normal] :
    Order.IsModularElement N :=
  let _ : N.IsPermutable := Normal.isPermutable
  IsPermutable.isModularElement

end IsPermutable

end Subgroup

/-! ### 3. Dedekind and Hamiltonian Groups and Subgroup-Lattice Reflection -/

namespace Group

/-- A group $G$ is a *Dedekind group* (Dedekind 1897) if every subgroup of $G$ is normal in $G$. -/
class IsDedekind (G : Type*) [Group G] : Prop where
  /-- Every subgroup $H \le G$ is normal in $G$. -/
  forall_normal : ∀ H : Subgroup G, H.Normal

/-- A group $G$ is *Hamiltonian* if $G$ is a non-abelian Dedekind group: every subgroup of $G$ is
normal and $G$ contains a pair of non-commuting elements. -/
class IsHamiltonian (G : Type*) [Group G] : Prop extends IsDedekind G where
  /-- Existence of two non-commuting elements in $G$. -/
  exists_not_commute : ∃ a b : G, ¬ Commute a b

section DedekindAndHamiltonian

variable {G G' : Type*} [Group G] [Group G']

/-- Unfolding characterization of `Group.IsDedekind`. -/
@[simp, grind =]
theorem isDedekind_iff :
    IsDedekind G ↔ ∀ H : Subgroup G, H.Normal :=
  ⟨fun h ↦ h.forall_normal, fun h ↦ ⟨h⟩⟩

/-- Unfolding characterization of `Group.IsHamiltonian` as `Group.IsDedekind` together with a pair
of non-commuting elements. -/
@[simp, grind =]
theorem isHamiltonian_iff :
    IsHamiltonian G ↔ IsDedekind G ∧ ∃ a b : G, ¬ Commute a b :=
  ⟨fun h ↦ ⟨h.toIsDedekind, h.exists_not_commute⟩, fun ⟨hD, hnc⟩ ↦ @IsHamiltonian.mk G _ hD hnc⟩

/-- Every subgroup of a Dedekind group is normal. -/
theorem IsDedekind.normal [IsDedekind G] (H : Subgroup G) : H.Normal :=
  IsDedekind.forall_normal H

/-- Every subgroup of a Dedekind group is permutable. -/
theorem IsDedekind.isPermutable [IsDedekind G] (H : Subgroup G) : H.IsPermutable :=
  let _ : H.Normal := IsDedekind.normal H
  Subgroup.Normal.isPermutable

/-- A group $G$ is Dedekind if and only if every cyclic subgroup $\langle x \rangle \le G$ is
normal. -/
theorem isDedekind_iff_forall_zpowers_normal :
    IsDedekind G ↔ ∀ x : G, (Subgroup.zpowers x).Normal := by
  refine ⟨fun h x ↦ h.normal (Subgroup.zpowers x), fun h ↦ ⟨fun H ↦ ⟨fun x hx g ↦ ?_⟩⟩⟩
  exact Subgroup.zpowers_le.mpr hx ((h x).conj_mem x (Subgroup.mem_zpowers x) g)

/-- A group $G$ is Dedekind if and only if every conjugate $g x g^{-1}$ belongs to the cyclic
subgroup $\langle x \rangle$ generated by $x$. -/
theorem isDedekind_iff_forall_conj_mem_zpowers :
    IsDedekind G ↔ ∀ x g : G, g * x * g⁻¹ ∈ Subgroup.zpowers x := by
  rw [isDedekind_iff_forall_zpowers_normal]
  refine ⟨fun h x g ↦ (h x).conj_mem x (Subgroup.mem_zpowers x) g,
    fun h x ↦ ⟨fun y hy g ↦ ?_⟩⟩
  obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hy
  have hpow : g * x ^ k * g⁻¹ = (g * x * g⁻¹) ^ k :=
    map_zpow (MulAut.conj g) x k
  rw [hpow]
  exact (Subgroup.zpowers x).zpow_mem (h x g) k

/-- A group $G$ is Dedekind if and only if every subgroup equals its normal closure in $G$. -/
theorem isDedekind_iff_forall_normalClosure_eq_self :
    IsDedekind G ↔ ∀ H : Subgroup G, Subgroup.normalClosure (H : Set G) = H := by
  refine ⟨fun h H ↦ ?_, fun h ↦ ⟨fun H ↦ ?_⟩⟩
  · have : H.Normal := h.normal H
    exact Subgroup.normalClosure_eq_self H
  · rw [← h H]
    infer_instance

/-- A group $G$ is Dedekind if and only if every subgroup equals its normal core in $G$. -/
theorem isDedekind_iff_forall_normalCore_eq_self :
    IsDedekind G ↔ ∀ H : Subgroup G, H.normalCore = H := by
  refine ⟨fun h H ↦ ?_, fun h ↦ ⟨fun H ↦ ?_⟩⟩
  · have : H.Normal := h.normal H
    exact H.normalCore_eq_self
  · rw [← h H]
    infer_instance

variable (G) in
/-- Six-way equivalence characterizing Dedekind groups via normality of all subgroups, cyclic
subgroups, elementwise power conjugation, normal closures, and normal cores. -/
theorem isDedekind_tfae :
    List.TFAE [
      IsDedekind G,
      ∀ H : Subgroup G, H.Normal,
      ∀ x : G, (Subgroup.zpowers x).Normal,
      ∀ x g : G, g * x * g⁻¹ ∈ Subgroup.zpowers x,
      ∀ H : Subgroup G, Subgroup.normalClosure (H : Set G) = H,
      ∀ H : Subgroup G, H.normalCore = H ] := by
  tfae_have 1 ↔ 2 := isDedekind_iff
  tfae_have 1 ↔ 3 := isDedekind_iff_forall_zpowers_normal
  tfae_have 1 ↔ 4 := isDedekind_iff_forall_conj_mem_zpowers
  tfae_have 1 ↔ 5 := isDedekind_iff_forall_normalClosure_eq_self
  tfae_have 1 ↔ 6 := isDedekind_iff_forall_normalCore_eq_self
  tfae_finish

/-- Every commutative group is a Dedekind group. -/
instance instIsDedekindOfCommGroup {A : Type*} [CommGroup A] : IsDedekind A where
  forall_normal _ := inferInstance

/-- No commutative group is Hamiltonian. -/
theorem not_isHamiltonian_of_commGroup {A : Type*} [CommGroup A] : ¬ IsHamiltonian A := fun h ↦ by
  obtain ⟨a, b, hab⟩ := h.exists_not_commute
  exact hab (Commute.all a b)

/-- The subgroup lattice of any Dedekind group is modular. -/
theorem IsDedekind.isModularLattice [IsDedekind G] : IsModularLattice (Subgroup G) :=
  (Order.isModularLattice_iff_forall_isModularElement (Subgroup G)).mpr fun H ↦
    let _ : H.Normal := IsDedekind.normal H
    Subgroup.Normal.isModularElement

/-- Dedekind groups are closed under passing to arbitrary subgroups $H \le G$. -/
theorem IsDedekind.subgroup [IsDedekind G] (H : Subgroup G) : IsDedekind H where
  forall_normal K :=
    have : (K.map H.subtype).Normal := IsDedekind.normal (K.map H.subtype)
    Subgroup.Normal.of_map_subtype this

/-- Dedekind groups are closed under quotients by normal subgroups. -/
theorem IsDedekind.quotient [IsDedekind G] (N : Subgroup G) [N.Normal] : IsDedekind (G ⧸ N) where
  forall_normal K :=
    have hN : (K.comap (QuotientGroup.mk' N)).Normal :=
      IsDedekind.normal (K.comap (QuotientGroup.mk' N))
    (Subgroup.normal_comap_iff_of_surjective (QuotientGroup.mk'_surjective N)).mp hN

/-- The Dedekind property is reflected along injective group homomorphisms. -/
theorem IsDedekind.of_injective {f : G →* G'} (hf : Function.Injective f) [IsDedekind G'] :
    IsDedekind G where
  forall_normal H := Subgroup.Normal.of_map_injective hf (IsDedekind.normal (H.map f))

/-- The Dedekind property is preserved along surjective group homomorphisms. -/
theorem IsDedekind.of_surjective {f : G →* G'} (hf : Function.Surjective f) [IsDedekind G] :
    IsDedekind G' where
  forall_normal H' :=
    (Subgroup.normal_comap_iff_of_surjective hf).mp (IsDedekind.normal (H'.comap f))

/-- Isomorphic groups are simultaneously Dedekind or non-Dedekind. -/
theorem isDedekind_congr (e : G ≃* G') :
    IsDedekind G ↔ IsDedekind G' :=
  ⟨fun _ ↦ IsDedekind.of_surjective (f := (e : G →* G')) e.surjective,
    fun _ ↦ IsDedekind.of_injective (f := (e : G →* G')) e.injective⟩

/-- Isomorphic groups are simultaneously Hamiltonian or non-Hamiltonian. -/
theorem isHamiltonian_congr (e : G ≃* G') :
    IsHamiltonian G ↔ IsHamiltonian G' := by
  simp only [isHamiltonian_iff, isDedekind_congr e]
  refine and_congr_right' ⟨?_, ?_⟩
  · rintro ⟨a, b, hab⟩
    refine ⟨e a, e b, fun hcomm ↦ hab ?_⟩
    rw [commute_iff_eq] at hcomm ⊢
    exact e.injective (by simpa only [map_mul] using hcomm)
  · rintro ⟨a', b', hab'⟩
    refine ⟨e.symm a', e.symm b', fun hcomm ↦ hab' ?_⟩
    rw [commute_iff_eq] at hcomm ⊢
    exact e.symm.injective (by simpa only [map_mul] using hcomm)

end DedekindAndHamiltonian

section LatticeReflection

variable {G G' F : Type*} [Group G] [Group G']

/-- **Normal-to-modular lattice reflection**: if $G'$ is a Dedekind group and there exists an
injective lattice homomorphism $f : \mathrm{Subgroup}\,G \to \mathrm{Subgroup}\,G'$, then the
subgroup lattice $\mathrm{Subgroup}\,G$ is modular. -/
theorem isModularLattice_subgroup_of_injective_latticeHom_of_isDedekind
    [FunLike F (Subgroup G) (Subgroup G')] [LatticeHomClass F (Subgroup G) (Subgroup G')]
    {f : F} (hf : Function.Injective f) [IsDedekind G'] :
    IsModularLattice (Subgroup G) :=
  let _ : IsModularLattice (Subgroup G') := IsDedekind.isModularLattice
  Order.isModularLattice_of_injective_latticeHom hf

/-- If $G'$ is a Dedekind group and $\mathrm{Subgroup}\,G \simeq_o \mathrm{Subgroup}\,G'$ is a
projectivity (subgroup-lattice order isomorphism), then $\mathrm{Subgroup}\,G$ is modular. -/
theorem isModularLattice_subgroup_of_orderIso_of_isDedekind
    (Φ : Subgroup G ≃o Subgroup G') [IsDedekind G'] :
    IsModularLattice (Subgroup G) :=
  isModularLattice_subgroup_of_injective_latticeHom_of_isDedekind Φ.injective

/-- A subgroup-lattice projectivity $\Phi : \mathrm{Subgroup}\,G \simeq_o \mathrm{Subgroup}\,G'$
preserves and reflects normality if and only if $\Phi$ intertwines normal closures on all subgroups
$H \le G$. -/
theorem orderIso_normal_iff_normalClosure (Φ : Subgroup G ≃o Subgroup G') :
    (∀ H : Subgroup G, H.Normal ↔ (Φ H).Normal) ↔
      (∀ H : Subgroup G,
        Φ (Subgroup.normalClosure (H : Set G)) =
          Subgroup.normalClosure ((Φ H : Subgroup G') : Set G')) := by
  refine ⟨fun h H ↦ ?_, fun h H ↦ ?_⟩
  · refine le_antisymm ?_ ?_
    · rw [← Φ.le_symm_apply]
      have : (Φ.symm (Subgroup.normalClosure ((Φ H : Subgroup G') : Set G'))).Normal := by
        rw [h, Φ.apply_symm_apply]
        infer_instance
      exact Subgroup.normalClosure_le_normal (Φ.le_symm_apply.mpr Subgroup.le_normalClosure)
    · have : (Φ (Subgroup.normalClosure (H : Set G))).Normal := (h _).mp inferInstance
      exact Subgroup.normalClosure_le_normal (Φ.monotone Subgroup.le_normalClosure)
  · refine ⟨fun _ ↦ ?_, fun _ ↦ ?_⟩
    · have heq : Φ H = Subgroup.normalClosure ((Φ H : Subgroup G') : Set G') := by
        rw [← h H, Subgroup.normalClosure_eq_self H]
      rw [heq]
      infer_instance
    · have heq : Subgroup.normalClosure (H : Set G) = H :=
        Φ.injective ((h H).trans (Subgroup.normalClosure_eq_self (Φ H)))
      rw [← heq]
      infer_instance

/-- A subgroup-lattice projectivity $\Phi : \mathrm{Subgroup}\,G \simeq_o \mathrm{Subgroup}\,G'$
preserves and reflects normality if and only if $\Phi$ intertwines normal cores on all subgroups
$H \le G$. -/
theorem orderIso_normal_iff_normalCore (Φ : Subgroup G ≃o Subgroup G') :
    (∀ H : Subgroup G, H.Normal ↔ (Φ H).Normal) ↔
      (∀ H : Subgroup G, Φ H.normalCore = (Φ H).normalCore) := by
  refine ⟨fun h H ↦ ?_, fun h H ↦ ?_⟩
  · refine le_antisymm ?_ ?_
    · have : (Φ H.normalCore).Normal := (h _).mp inferInstance
      exact Subgroup.normal_le_normalCore.mpr (Φ.monotone H.normalCore_le)
    · rw [← Φ.symm_apply_le]
      have : (Φ.symm (Φ H).normalCore).Normal := by
        rw [h, Φ.apply_symm_apply]
        infer_instance
      exact Subgroup.normal_le_normalCore.mpr (Φ.symm_apply_le.mpr (Φ H).normalCore_le)
  · refine ⟨fun _ ↦ ?_, fun _ ↦ ?_⟩
    · have heq : Φ H = (Φ H).normalCore := by
        rw [← h H, H.normalCore_eq_self]
      rw [heq]
      infer_instance
    · have heq : H.normalCore = H :=
        Φ.injective ((h H).trans (Φ H).normalCore_eq_self)
      rw [← heq]
      infer_instance

/-- A subgroup-lattice projectivity $\Phi : \mathrm{Subgroup}\,G \simeq_o \mathrm{Subgroup}\,G'$
intertwines normal closures if and only if it intertwines normal cores. -/
theorem orderIso_normalClosure_iff_normalCore (Φ : Subgroup G ≃o Subgroup G') :
    (∀ H : Subgroup G,
        Φ (Subgroup.normalClosure (H : Set G)) =
          Subgroup.normalClosure ((Φ H : Subgroup G') : Set G')) ↔
      (∀ H : Subgroup G, Φ H.normalCore = (Φ H).normalCore) :=
  (orderIso_normal_iff_normalClosure Φ).symm.trans (orderIso_normal_iff_normalCore Φ)

/-- Three-way equivalence for normality reflection along a subgroup-lattice projectivity
$\Phi : \mathrm{Subgroup}\,G \simeq_o \mathrm{Subgroup}\,G'$: preserving and reflecting normality is
equivalent to intertwining normal closures and to intertwining normal cores. -/
theorem orderIso_normal_reflection_tfae (Φ : Subgroup G ≃o Subgroup G') :
    List.TFAE [
      ∀ H : Subgroup G, H.Normal ↔ (Φ H).Normal,
      ∀ H : Subgroup G,
        Φ (Subgroup.normalClosure (H : Set G)) =
          Subgroup.normalClosure ((Φ H : Subgroup G') : Set G'),
      ∀ H : Subgroup G, Φ H.normalCore = (Φ H).normalCore ] := by
  tfae_have 1 ↔ 2 := orderIso_normal_iff_normalClosure Φ
  tfae_have 1 ↔ 3 := orderIso_normal_iff_normalCore Φ
  tfae_finish

/-- If a subgroup-lattice projectivity $\Phi : \mathrm{Subgroup}\,G \simeq_o \mathrm{Subgroup}\,G'$
preserves and reflects normality, then $G$ is Dedekind if and only if $G'$ is Dedekind. -/
theorem isDedekind_iff_of_orderIso_normal (Φ : Subgroup G ≃o Subgroup G')
    (hΦ : ∀ H : Subgroup G, H.Normal ↔ (Φ H).Normal) :
    IsDedekind G ↔ IsDedekind G' := by
  simp only [isDedekind_iff]
  refine ⟨fun h H' ↦ ?_, fun h H ↦ (hΦ H).mpr (h (Φ H))⟩
  have hN : (Φ (Φ.symm H')).Normal := (hΦ (Φ.symm H')).mp (h (Φ.symm H'))
  rwa [Φ.apply_symm_apply] at hN

/-- If a subgroup-lattice projectivity $\Phi : \mathrm{Subgroup}\,G \simeq_o \mathrm{Subgroup}\,G'$
intertwines normal closures, then $G$ is Dedekind if and only if $G'$ is Dedekind. -/
theorem isDedekind_iff_of_orderIso_normalClosure (Φ : Subgroup G ≃o Subgroup G')
    (hΦ : ∀ H : Subgroup G,
      Φ (Subgroup.normalClosure (H : Set G)) =
        Subgroup.normalClosure ((Φ H : Subgroup G') : Set G')) :
    IsDedekind G ↔ IsDedekind G' :=
  isDedekind_iff_of_orderIso_normal Φ ((orderIso_normal_iff_normalClosure Φ).mpr hΦ)

/-- If a subgroup-lattice projectivity $\Phi : \mathrm{Subgroup}\,G \simeq_o \mathrm{Subgroup}\,G'$
intertwines normal cores, then $G$ is Dedekind if and only if $G'$ is Dedekind. -/
theorem isDedekind_iff_of_orderIso_normalCore (Φ : Subgroup G ≃o Subgroup G')
    (hΦ : ∀ H : Subgroup G, Φ H.normalCore = (Φ H).normalCore) :
    IsDedekind G ↔ IsDedekind G' :=
  isDedekind_iff_of_orderIso_normal Φ ((orderIso_normal_iff_normalCore Φ).mpr hΦ)

end LatticeReflection

end Group

/-! ### 4. Domain-Authentic Non-Vacuity and Separation Witnesses -/

namespace Group

/-- `Multiplicative ℤ` is a nontrivial infinite abelian Dedekind group. -/
theorem isDedekind_multiplicative_int : IsDedekind (Multiplicative ℤ) :=
  inferInstance

/-- `Multiplicative ℤ` is not Hamiltonian because it is commutative. -/
theorem not_isHamiltonian_multiplicative_int : ¬ IsHamiltonian (Multiplicative ℤ) :=
  not_isHamiltonian_of_commGroup

/-- The quaternion group $Q_8$ (`QuaternionGroup 2`) of order $8$ is a Dedekind group: every
conjugate $g x g^{-1}$ is an integer power of $x$. -/
instance isDedekind_quaternionGroup_two : IsDedekind (QuaternionGroup 2) := by
  rw [isDedekind_iff_forall_conj_mem_zpowers]
  intro x g
  have hex : ∀ u v : QuaternionGroup 2, ∃ m : Fin 4, v * u * v⁻¹ = u ^ (m : ℕ) := by decide
  obtain ⟨m, hm⟩ := hex x g
  rw [hm]
  exact Subgroup.npow_mem_zpowers x m

/-- The quaternion group $Q_8$ (`QuaternionGroup 2`) of order $8$ is Hamiltonian (a non-abelian
Dedekind group). -/
instance isHamiltonian_quaternionGroup_two : IsHamiltonian (QuaternionGroup 2) where
  exists_not_commute := by
    refine ⟨QuaternionGroup.a 1, QuaternionGroup.xa 0, ?_⟩
    rw [commute_iff_eq]
    decide

end Group

namespace Subgroup

/-- In the symmetric group $S_3 = \mathrm{Perm}(\mathrm{Fin}\,3)$, the transposition subgroup
$\langle (0\ 1) \rangle$ is not permutable: its product with $\langle (1\ 2) \rangle$ has
cardinality $4$ and does not commute setwise. -/
theorem not_isPermutable_zpowers_swap_perm_fin_three :
    ¬ (zpowers (Equiv.swap (0 : Fin 3) 1)).IsPermutable := by
  intro h
  have hcomm := h.mul_comm_subgroup (zpowers (Equiv.swap (1 : Fin 3) 2))
  have hmem :
      Equiv.swap (0 : Fin 3) 1 * Equiv.swap (1 : Fin 3) 2 ∈
        ((zpowers (Equiv.swap (0 : Fin 3) 1) : Subgroup (Equiv.Perm (Fin 3))) :
          Set (Equiv.Perm (Fin 3))) *
        (zpowers (Equiv.swap (1 : Fin 3) 2) : Set (Equiv.Perm (Fin 3))) :=
    Set.mul_mem_mul (mem_zpowers _) (mem_zpowers _)
  rw [hcomm] at hmem
  rcases Set.mem_mul.mp hmem with ⟨a, ha, b, hb, hab⟩
  rcases (mem_zpowers_iff_of_sq_eq_one (by decide)).mp ha with rfl | rfl <;>
    rcases (mem_zpowers_iff_of_sq_eq_one (by decide)).mp hb with rfl | rfl <;>
    revert hab <;> decide

/-- In $S_3 = \mathrm{Perm}(\mathrm{Fin}\,3)$, the transposition subgroup $\langle (0\ 1) \rangle$
is not normal. -/
theorem not_normal_zpowers_swap_perm_fin_three :
    ¬ (zpowers (Equiv.swap (0 : Fin 3) 1)).Normal :=
  fun h ↦ not_isPermutable_zpowers_swap_perm_fin_three (@Normal.isPermutable _ _ _ h)

/-- In the dihedral group $D_8$ (`DihedralGroup 4`) of order $8$, the reflection subgroup
$M = \langle sr_0 \rangle$ is not a Kurosh–Schmidt modular element of $\mathrm{Subgroup}\,(D_8)$:
for $U = \langle sr_1 \rangle \le V = \langle sr_1, r_2 \rangle$, $(U \sqcup M) \sqcap V = V$
strictly contains $U \sqcup (M \sqcap V) = U$. -/
theorem not_isModularElement_zpowers_sr_zero_dihedralGroup_four :
    ¬ Order.IsModularElement (zpowers (DihedralGroup.sr 0 : DihedralGroup 4)) := by
  intro hmod
  let M : Subgroup (DihedralGroup 4) := zpowers (DihedralGroup.sr 0)
  let U : Subgroup (DihedralGroup 4) := zpowers (DihedralGroup.sr 1)
  let V : Subgroup (DihedralGroup 4) :=
    zpowers (DihedralGroup.sr 1) ⊔ zpowers (DihedralGroup.r 2)
  have heq : (U ⊔ M) ⊓ V = U ⊔ (M ⊓ V) := hmod.sup_inf_assoc_of_le le_sup_left
  have hr1 : (DihedralGroup.r 1 : DihedralGroup 4) ∈ U ⊔ M := by
    have h0 : (DihedralGroup.sr 0 : DihedralGroup 4) ∈ U ⊔ M := mem_sup_right (mem_zpowers _)
    have h1 : (DihedralGroup.sr 1 : DihedralGroup 4) ∈ U ⊔ M := mem_sup_left (mem_zpowers _)
    have hprod :
        (DihedralGroup.sr 0 : DihedralGroup 4) * DihedralGroup.sr 1 = DihedralGroup.r 1 := by
      decide
    exact hprod ▸ (U ⊔ M).mul_mem h0 h1
  have hr2_UM : (DihedralGroup.r 2 : DihedralGroup 4) ∈ U ⊔ M := by
    have hprod :
        (DihedralGroup.r 1 : DihedralGroup 4) * DihedralGroup.r 1 = DihedralGroup.r 2 := by
      decide
    exact hprod ▸ (U ⊔ M).mul_mem hr1 hr1
  have hr2_lhs : (DihedralGroup.r 2 : DihedralGroup 4) ∈ (U ⊔ M) ⊓ V :=
    ⟨hr2_UM, mem_sup_right (mem_zpowers _)⟩
  rw [heq] at hr2_lhs
  have hMV_le_U : M ⊓ V ≤ U := by
    rintro x ⟨hxM, hxV⟩
    rcases (mem_zpowers_iff_of_sq_eq_one (by decide)).mp hxM with rfl | rfl
    · exact U.one_mem
    · exfalso
      let φ : DihedralGroup 4 →* Multiplicative (ZMod 2) :=
        { toFun := fun
            | DihedralGroup.r i => Multiplicative.ofAdd (ZMod.castHom (by decide : 2 ∣ 4) _ i)
            | DihedralGroup.sr i =>
                Multiplicative.ofAdd (ZMod.castHom (by decide : 2 ∣ 4) _ (i - 1))
          map_one' := by decide
          map_mul' := by decide }
      have hV_ker : V ≤ φ.ker := by
        refine sup_le ?_ ?_ <;> rw [zpowers_le] <;> decide
      have h0 : (DihedralGroup.sr 0 : DihedralGroup 4) ∈ φ.ker := hV_ker hxV
      revert h0
      decide
  rw [sup_eq_left.mpr hMV_le_U] at hr2_lhs
  rcases (mem_zpowers_iff_of_sq_eq_one (by decide)).mp hr2_lhs with h | h <;>
    revert h <;> decide

/-- The subgroup lattice of `DihedralGroup 4` is not modular (it contains a pentagon $N_5$). -/
theorem not_isModularLattice_subgroup_dihedralGroup_four :
    ¬ IsModularLattice (Subgroup (DihedralGroup 4)) :=
  fun h ↦ not_isModularElement_zpowers_sr_zero_dihedralGroup_four
    (@Order.IsModularElement.of_isModularLattice _ _ h _)

end Subgroup

namespace Group

/-- The symmetric group $S_3 = \mathrm{Perm}(\mathrm{Fin}\,3)$ is not a Dedekind group. -/
theorem not_isDedekind_perm_fin_three :
    ¬ IsDedekind (Equiv.Perm (Fin 3)) :=
  fun h ↦ Subgroup.not_normal_zpowers_swap_perm_fin_three
    (@IsDedekind.normal _ _ h _)

/-- The dihedral group $D_8$ (`DihedralGroup 4`) is not a Dedekind group. -/
theorem not_isDedekind_dihedralGroup_four :
    ¬ IsDedekind (DihedralGroup 4) :=
  fun h ↦ Subgroup.not_isModularLattice_subgroup_dihedralGroup_four
    (@IsDedekind.isModularLattice _ _ h)

end Group
