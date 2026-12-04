module

public import Mathlib.CategoryTheory.Galois.ContAction
public import Mathlib.CategoryTheory.Galois.Examples
public import Mathlib.CategoryTheory.Galois.IsFundamentalgroup
public import Mathlib.GroupTheory.Index

import Mathlib.Topology.Algebra.ClopenNhdofOne

/-!
# Universe-Decoupled Profinite Continuous Actions, Coset Objects, and Open Subgroup Lifting

This module establishes the foundational layer for restricting finite continuous actions along
continuous homomorphisms between compact and profinite topological groups:

1. **Open subgroup pullback lifting (`ProfiniteGrp.*`)**:
   closed-embedding characterization of injectivity and pullback lifting of open and open normal
   subgroups along continuous homomorphisms from compact groups into profinite groups.
2. **Universe-decoupled fiber functor and connectedness (`ContAction.*`)**:
   the `FiberFunctor` instance on `forget₂ (ContAction FintypeCat.{u} G) FintypeCat.{u}` for
   decoupled universes `{G : Type u₁}` and `FintypeCat.{u}` (definitionally equal to the `TauCeti`
   instance at `u₁ = u`), together with the pretransitivity criterion for connectedness.
3. **Universe-polymorphic coset objects and fundamental group identification**:
   finite coset objects `ContAction.quotient.{u} U`, connectedness, Galois normality for open
   normal subgroups, orbit-stabilizer isomorphisms `ContAction.isoQuotientStabilizer`, and the
   universe-decoupled `IsFundamentalGroup` instance `ContAction.instIsFundamentalGroupForget₂`.

## Main declarations

- `ProfiniteGrp.isClosedEmbedding_iff_injective`,
  `ProfiniteGrp.exists_openSubgroup_comap_eq_of_injective`,
  `ProfiniteGrp.exists_openNormalSubgroup_comap_le_of_injective`,
  `ProfiniteGrp.injective_iff_forall_exists_openSubgroup_comap_eq`,
  `ProfiniteGrp.exists_openSubgroup_comap_eq_iff_ker_le`,
  `ProfiniteGrp.forall_exists_openSubgroup_comap_eq_iff_ker_le_iInf`
- `ContAction.instFiberFunctorForget₂FintypeCat`, `ContAction.instMulActionForget₂Obj`,
  `ContAction.isConnected_obj_of_isConnected`, `ContAction.isPretransitive_of_isConnected_univ`,
  `ContAction.isConnected_iff_isPretransitive`
- `ContAction.quotient`, `ContAction.quotientEquiv`, `ContAction.card_quotient`,
  `ContAction.quotientEquiv_smul`, `ContAction.quotientEquiv_symm_smul`,
  `ContAction.isConnected_quotient`, `ContAction.isGalois_quotient_of_normal`,
  `ContAction.isoQuotientStabilizer`, `ContAction.isoQuotientStabilizer_hom_equiv_apply`
- `ContAction.eq_one_of_forall_smul_eq_univ`, `ContAction.instIsFundamentalGroupForget₂`
-/

public section

universe u u₁ u₂ u₃

open CategoryTheory Limits PreGaloisCategory FintypeCatDiscrete

namespace ProfiniteGrp

section ClosedEmbedding
variable {G : Type u₁} {H : Type u₂} [Monoid G] [TopologicalSpace G] [CompactSpace G]
  [Monoid H] [TopologicalSpace H] [T2Space H]

/-- A continuous monoid homomorphism from a compact topological monoid into a Hausdorff topological
monoid is a closed embedding if and only if it is injective. -/
theorem isClosedEmbedding_iff_injective (φ : G →ₜ* H) :
    Topology.IsClosedEmbedding φ ↔ Function.Injective φ :=
  ⟨fun h ↦ h.injective, fun h ↦ φ.continuous.isClosedEmbedding h⟩

end ClosedEmbedding

section InjectiveLift
variable {G : Type u₁} {H : Type u₂} [Group G] [TopologicalSpace G] [CompactSpace G]
  [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [CompactSpace H] [T2Space H]
  [TotallyDisconnectedSpace H]

/-- Along an injective continuous group homomorphism `φ : G →ₜ* H` from a compact group into a
profinite group, every open subgroup `U` of `G` is the pullback `V.comap φ` of an open subgroup `V`
of `H`. -/
theorem exists_openSubgroup_comap_eq_of_injective {φ : G →ₜ* H} (hφ : Function.Injective φ)
    (U : OpenSubgroup G) :
    ∃ V : OpenSubgroup H, V.comap φ.toMonoidHom φ.continuous = U := by
  have hce : Topology.IsClosedEmbedding φ := φ.continuous.isClosedEmbedding hφ
  obtain ⟨W₀, hW₀open, hW₀pre⟩ := hce.isInducing.isOpen_iff.mp U.isOpen
  let W : Set H := W₀ ∩ (φ '' ((U : Set G)ᶜ))ᶜ
  have hWopen : IsOpen W :=
    hW₀open.inter (hce.isClosedMap _ U.isOpen.isClosed_compl).isOpen_compl
  have h1W : (1 : H) ∈ W := ⟨by simpa using (hW₀pre.symm ▸ U.one_mem : (1 : G) ∈ φ ⁻¹' W₀),
    fun ⟨g, hg, hg1⟩ ↦ hg (by simp [hφ (hg1.trans (map_one φ).symm)])⟩
  obtain ⟨N, hN⟩ := exist_openNormalSubgroup_sub_open_nhds_of_one hWopen h1W
  refine ⟨⟨U.toSubgroup.map φ.toMonoidHom ⊔ N.toSubgroup,
    Subgroup.isOpen_mono le_sup_right N.isOpen⟩, ?_⟩
  ext g
  simp only [OpenSubgroup.mem_comap]
  refine ⟨fun hg ↦ ?_, fun hg ↦ Subgroup.mem_sup_left (Subgroup.mem_map_of_mem φ.toMonoidHom hg)⟩
  rcases Subgroup.mem_sup_of_normal_right.mp hg with ⟨y, hy, z, hz, hyz⟩
  rcases Subgroup.mem_map.mp hy with ⟨u, hu, rfl⟩
  have hφgu : φ (u⁻¹ * g) = z := by
    have hyz' : φ u * z = φ g := hyz
    rw [map_mul, map_inv, ← hyz', inv_mul_cancel_left]
  have hmemW₀ : u⁻¹ * g ∈ φ ⁻¹' W₀ := by
    change φ (u⁻¹ * g) ∈ W₀
    rw [hφgu]
    exact (hN hz).1
  rw [hW₀pre] at hmemW₀
  simpa using U.mul_mem hu hmemW₀

/-- Along an injective continuous group homomorphism `φ : G →ₜ* H` from a compact group into a
profinite group, every open subgroup `U` of `G` contains the pullback of some open normal subgroup
of `H`. -/
theorem exists_openNormalSubgroup_comap_le_of_injective {φ : G →ₜ* H} (hφ : Function.Injective φ)
    (U : OpenSubgroup G) :
    ∃ N : OpenNormalSubgroup H, N.toOpenSubgroup.comap φ.toMonoidHom φ.continuous ≤ U := by
  obtain ⟨V, rfl⟩ := exists_openSubgroup_comap_eq_of_injective hφ U
  obtain ⟨N, hN⟩ := exist_openNormalSubgroup_sub_open_nhds_of_one V.isOpen V.one_mem
  exact ⟨N, fun _ hg ↦ hN hg⟩

end InjectiveLift

section InjectiveIff
variable {G : Type u₁} {H : Type u₂} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
  [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [CompactSpace H] [T2Space H]
  [TotallyDisconnectedSpace H]

/-- A continuous homomorphism `φ : G →ₜ* H` between profinite groups is injective if and only if
every open subgroup of `G` arises as the pullback of an open subgroup of `H`. -/
theorem injective_iff_forall_exists_openSubgroup_comap_eq (φ : G →ₜ* H) :
    Function.Injective φ ↔
      ∀ U : OpenSubgroup G, ∃ V : OpenSubgroup H, V.comap φ.toMonoidHom φ.continuous = U := by
  refine ⟨exists_openSubgroup_comap_eq_of_injective, fun h ↦ ?_⟩
  change Function.Injective φ.toMonoidHom
  rw [← φ.toMonoidHom.ker_eq_bot_iff, eq_bot_iff]
  intro g hg
  have hφg : φ g = 1 := MonoidHom.mem_ker.mp hg
  by_contra hg_ne
  obtain ⟨N, hN⟩ := exist_openNormalSubgroup_sub_open_nhds_of_one
    (isOpen_compl_singleton (x := g)) (Ne.symm hg_ne)
  obtain ⟨V, hV⟩ := h N.toOpenSubgroup
  have hgV : g ∈ V.comap φ.toMonoidHom φ.continuous := by
    change φ g ∈ V
    rw [hφg]
    exact V.one_mem
  rw [hV] at hgV
  exact hN hgV rfl

end InjectiveIff

section KerLift
variable {H : Type u₂} {L : Type u₃} [Group H] [TopologicalSpace H] [CompactSpace H]
  [Group L] [TopologicalSpace L] [IsTopologicalGroup L] [CompactSpace L] [T2Space L]
  [TotallyDisconnectedSpace L]

/-- Given a continuous group homomorphism `ψ : H →ₜ* L` from a compact group into a profinite
group, an open subgroup `U` of `H` is the pullback `W.comap ψ` of an open subgroup `W` of `L` if
and only if `ψ.toMonoidHom.ker ≤ U.toSubgroup`. -/
theorem exists_openSubgroup_comap_eq_iff_ker_le (ψ : H →ₜ* L) (U : OpenSubgroup H) :
    (∃ W : OpenSubgroup L, W.comap ψ.toMonoidHom ψ.continuous = U) ↔
      ψ.toMonoidHom.ker ≤ U.toSubgroup := by
  constructor
  · rintro ⟨W, rfl⟩ g hg
    have h1 : ψ g = 1 := MonoidHom.mem_ker.mp hg
    change ψ g ∈ W
    rw [h1]
    exact W.one_mem
  · intro hker
    let R : Subgroup L := ψ.toMonoidHom.range
    have : CompactSpace R := isCompact_iff_compactSpace.mp (isCompact_range ψ.continuous)
    let p : H →* R := ψ.toMonoidHom.rangeRestrict
    have hp_quot : Topology.IsQuotientMap p :=
      Topology.IsQuotientMap.of_surjective_continuous
        ψ.toMonoidHom.rangeRestrict_surjective (ψ.continuous.subtype_mk _)
    have hpre_im : p ⁻¹' (p '' (U : Set H)) = (U : Set H) := by
      ext h
      refine ⟨fun ⟨u, hu, hpu⟩ ↦ ?_, fun hh ↦ ⟨h, hh, rfl⟩⟩
      have hker_mem : u⁻¹ * h ∈ ψ.toMonoidHom.ker := by
        rw [MonoidHom.mem_ker, map_mul, map_inv, mul_eq_one_iff_inv_eq, inv_inv]
        exact congrArg Subtype.val hpu
      simpa using U.mul_mem hu (hker hker_mem)
    have hpU_open : IsOpen ((U.toSubgroup.map p : Subgroup R) : Set R) := by
      rw [← hp_quot.isOpen_preimage]
      change IsOpen (p ⁻¹' (p '' (U : Set H)))
      rw [hpre_im]
      exact U.isOpen
    let U_R : OpenSubgroup R := ⟨U.toSubgroup.map p, hpU_open⟩
    let ι : R →ₜ* L := ⟨R.subtype, continuous_subtype_val⟩
    have hι_inj : Function.Injective ι := Subtype.val_injective
    obtain ⟨W, hW⟩ := exists_openSubgroup_comap_eq_of_injective hι_inj U_R
    refine ⟨W, ?_⟩
    ext h
    have hmem : (ψ h ∈ W) ↔ p h ∈ U_R := by
      change p h ∈ W.comap ι.toMonoidHom ι.continuous ↔ p h ∈ U_R
      rw [hW]
    change ψ h ∈ W ↔ h ∈ U
    rw [hmem]
    change p h ∈ (p '' (U : Set H)) ↔ h ∈ (U : Set H)
    rw [← Set.mem_preimage, hpre_im]

/-- For a continuous group homomorphism `ψ : H →ₜ* L` from a compact group into a profinite group,
every open subgroup of `H` arises as the pullback of an open subgroup of `L` if and only if
`ψ.toMonoidHom.ker ≤ ⨅ U : OpenSubgroup H, U.toSubgroup`. -/
theorem forall_exists_openSubgroup_comap_eq_iff_ker_le_iInf (ψ : H →ₜ* L) :
    (∀ U : OpenSubgroup H, ∃ W : OpenSubgroup L, W.comap ψ.toMonoidHom ψ.continuous = U) ↔
      ψ.toMonoidHom.ker ≤ ⨅ U : OpenSubgroup H, U.toSubgroup := by
  simp_rw [exists_openSubgroup_comap_eq_iff_ker_le, le_iInf_iff]

end KerLift

end ProfiniteGrp

namespace ContAction

section FiberAndConnected
variable {G : Type u₁} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- The forgetful functor from `ContAction FintypeCat.{u} G` to `FintypeCat.{u}` is a fiber
functor for any topological group `G : Type u₁` and target universe `u`. -/
@[expose] noncomputable instance instFiberFunctorForget₂FintypeCat :
    FiberFunctor (forget₂ (ContAction FintypeCat.{u} G) FintypeCat.{u}) :=
  inferInstanceAs <|
    FiberFunctor ((Action.isContinuous FintypeCat.{u} G).ι ⋙ Action.forget FintypeCat.{u} G)

/-- `G` acts on the underlying finite set of an object of `ContAction FintypeCat.{u} G` via the
forgetful fiber functor. -/
instance instMulActionForget₂Obj (X : ContAction FintypeCat.{u} G) :
    MulAction G ((forget₂ (ContAction FintypeCat.{u} G) FintypeCat.{u}).obj X) :=
  inferInstanceAs (MulAction G X.obj.V)

/-- A connected object of `ContAction FintypeCat.{u} G` remains connected in the ambient category
`Action FintypeCat.{u} G`. -/
theorem isConnected_obj_of_isConnected (X : ContAction FintypeCat.{u} G) [IsConnected X] :
    IsConnected X.obj where
  notInitial := (not_initial_iff_fiber_nonempty (Action.forget FintypeCat.{u} G) X.obj).mpr
    (nonempty_fiber_of_isConnected (forget₂ (ContAction FintypeCat.{u} G) FintypeCat.{u}) X)
  noTrivialComponent Y i _ hY := by
    have hYc : Action.isContinuous FintypeCat.{u} G Y :=
      (Action.isContinuous FintypeCat.{u} G).prop_of_mono i X.property
    let j : (⟨Y, hYc⟩ : ContAction FintypeCat.{u} G) ⟶ X := ObjectProperty.homMk i
    have : Mono j := (Action.isContinuous FintypeCat.{u} G).ι.mono_of_mono_map ‹_›
    obtain ⟨y⟩ := (not_initial_iff_fiber_nonempty (Action.forget FintypeCat.{u} G) Y).mp hY
    have : IsIso j := IsConnected.noTrivialComponent _ j
      (not_initial_of_inhabited (forget₂ (ContAction FintypeCat.{u} G) FintypeCat.{u}) y)
    have : IsIso ((Action.isContinuous FintypeCat.{u} G).ι.map j) := inferInstance
    rwa [ObjectProperty.ι_map, ObjectProperty.homMk_hom] at this

/-- `G` acts pretransitively on any connected object of `ContAction FintypeCat.{u} G`. -/
theorem isPretransitive_of_isConnected_univ (X : ContAction FintypeCat.{u} G) [IsConnected X] :
    MulAction.IsPretransitive G X.obj.V := by
  have := isConnected_obj_of_isConnected X
  exact FintypeCat.Action.pretransitive_of_isConnected G X.obj

/-- An object `X` of `ContAction FintypeCat.{u} G` is connected if and only if its underlying
finite carrier is nonempty and `G` acts pretransitively on it. -/
theorem isConnected_iff_isPretransitive (X : ContAction FintypeCat.{u} G) :
    IsConnected X ↔ Nonempty X.obj.V ∧ MulAction.IsPretransitive G X.obj.V := by
  let F := forget₂ (ContAction FintypeCat.{u} G) FintypeCat.{u}
  refine ⟨fun _ ↦ ⟨nonempty_fiber_of_isConnected F X, isPretransitive_of_isConnected_univ X⟩, ?_⟩
  rintro ⟨⟨x₀⟩, htrans⟩
  refine ⟨not_initial_of_inhabited F x₀, fun Y i _ hY ↦ ?_⟩
  obtain ⟨y⟩ := (not_initial_iff_fiber_nonempty F Y).mp hY
  have : IsIso (F.map i) := by
    refine (ConcreteCategory.isIso_iff_bijective (F.map i)).mpr
      ⟨ConcreteCategory.injective_of_mono_of_preservesPullback (F.map i), fun x ↦ ?_⟩
    obtain ⟨g, hg⟩ := @MulAction.exists_smul_eq G X.obj.V _ htrans (F.map i y) x
    exact ⟨g • y, (ConcreteCategory.congr_hom (i.hom.comm g) y).trans hg⟩
  exact isIso_of_reflects_iso i F

end FiberAndConnected

section Quotient
variable {G : Type u₁} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]

private noncomputable def quotientCarrierEquiv (U : OpenSubgroup G) :
    ULift.{u} (Fin (Nat.card (G ⧸ U.toSubgroup))) ≃ G ⧸ U.toSubgroup :=
  Equiv.ulift.trans (Finite.equivFin (G ⧸ U.toSubgroup)).symm

@[instance_reducible]
private noncomputable def quotientMulAction (U : OpenSubgroup G) :
    MulAction G (ULift.{u} (Fin (Nat.card (G ⧸ U.toSubgroup)))) :=
  (quotientCarrierEquiv.{u} U).mulAction G

private noncomputable abbrev quotientAction (U : OpenSubgroup G) : Action FintypeCat.{u} G :=
  let _ := quotientMulAction.{u} U
  Action.FintypeCat.ofMulAction G ↧(ULift.{u} (Fin (Nat.card (G ⧸ U.toSubgroup))))

private theorem isContinuous_quotientAction (U : OpenSubgroup G) :
    Action.isContinuous FintypeCat.{u} G (quotientAction.{u} U) := by
  let S : G ⧸ U.toSubgroup → OpenSubgroup G := fun q ↦
    ⟨MulAction.stabilizer G q, stabilizer_isOpen G q⟩
  refine Action.trivialOnSet_le_isContinuous (OpenSubgroup.iInfOfFinite S) _ fun g hg ↦ ?_
  ext : 1
  refine FintypeCat.hom_ext _ _ fun (x : ULift.{u} (Fin (Nat.card (G ⧸ U.toSubgroup)))) ↦ ?_
  have hstab : g ∈ S (quotientCarrierEquiv.{u} U x) := OpenSubgroup.iInfOfFinite_le S _ hg
  change (quotientCarrierEquiv.{u} U).symm (g • quotientCarrierEquiv.{u} U x) = x
  rw [MulAction.mem_stabilizer_iff.mp hstab, Equiv.symm_apply_apply]

/-- For an open subgroup `U` of a compact topological group `G : Type u₁`, `ContAction.quotient U`
is the finite continuous `G`-set in `ContAction FintypeCat.{u} G` representing `G ⧸ U.toSubgroup`
via `ULift.{u} (Fin (Nat.card (G ⧸ U.toSubgroup)))`. -/
noncomputable def quotient (U : OpenSubgroup G) : ContAction FintypeCat.{u} G :=
  ⟨quotientAction.{u} U, isContinuous_quotientAction.{u} U⟩

/-- The `G`-equivariant bijection between the underlying carrier of `ContAction.quotient.{u} U`
and the left coset space `G ⧸ U.toSubgroup`. -/
noncomputable def quotientEquiv (U : OpenSubgroup G) :
    (quotient.{u} U).obj.V ≃ G ⧸ U.toSubgroup :=
  quotientCarrierEquiv.{u} U

/-- The cardinality of the underlying carrier of `ContAction.quotient.{u} U` equals the index of
`U` in `G`. -/
@[simp, grind =]
theorem card_quotient (U : OpenSubgroup G) :
    Nat.card (quotient.{u} U).obj.V = U.toSubgroup.index :=
  Nat.card_congr (quotientEquiv.{u} U)

/-- `quotientEquiv.{u} U` is `G`-equivariant. -/
@[simp, grind =]
theorem quotientEquiv_smul (U : OpenSubgroup G) (g : G) (x : (quotient.{u} U).obj.V) :
    quotientEquiv.{u} U (g • x) = g • quotientEquiv.{u} U x :=
  Equiv.apply_symm_apply (quotientCarrierEquiv.{u} U)
    (g • quotientCarrierEquiv.{u} U (x : ULift.{u} (Fin (Nat.card (G ⧸ U.toSubgroup)))))

/-- The inverse `(quotientEquiv.{u} U).symm` is `G`-equivariant. -/
@[simp, grind =]
theorem quotientEquiv_symm_smul (U : OpenSubgroup G) (g : G) (q : G ⧸ U.toSubgroup) :
    (quotientEquiv.{u} U).symm (g • q) = g • (quotientEquiv.{u} U).symm q := by
  apply (quotientEquiv.{u} U).injective
  simp

/-- The coset object `ContAction.quotient.{u} U` is connected in `ContAction FintypeCat.{u} G`
for every open subgroup `U` of a compact topological group `G`. -/
instance isConnected_quotient (U : OpenSubgroup G) :
    IsConnected (quotient.{u} U) := by
  rw [isConnected_iff_isPretransitive]
  refine ⟨⟨(quotientEquiv.{u} U).symm ((1 : G) : G ⧸ U.toSubgroup)⟩, ⟨fun x y ↦ ?_⟩⟩
  obtain ⟨g, hg⟩ := MulAction.exists_smul_eq G (quotientEquiv.{u} U x) (quotientEquiv.{u} U y)
  exact ⟨g, (quotientEquiv.{u} U).injective (by simpa using hg)⟩

/-- For an open normal subgroup `N` of a compact topological group `G`, the coset object
`ContAction.quotient.{u} N.toOpenSubgroup` is a Galois object of `ContAction FintypeCat.{u} G`. -/
instance isGalois_quotient_of_normal (N : OpenNormalSubgroup G) :
    IsGalois (quotient.{u} N.toOpenSubgroup) := by
  let F := forget₂ (ContAction FintypeCat.{u} G) FintypeCat.{u}
  rw [isGalois_iff_pretransitive F (quotient.{u} N.toOpenSubgroup)]
  refine ⟨fun x y ↦ ?_⟩
  let e := quotientEquiv.{u} N.toOpenSubgroup
  let r : G ⧸ N.toSubgroup := (e x)⁻¹ * e y
  let mkHom (c : G ⧸ N.toSubgroup) :
      quotient.{u} N.toOpenSubgroup ⟶ quotient.{u} N.toOpenSubgroup :=
    ObjectProperty.homMk
      { hom := FintypeCat.homMk fun z ↦ e.symm (e z * c)
        comm := fun g ↦ FintypeCat.hom_ext _ _ fun z ↦ e.injective <| by
          simp only [FintypeCat.comp_apply, Action.ρ_apply_eq_smul, FintypeCat.homMk_apply,
            Equiv.apply_symm_apply, quotientEquiv_smul, e]
          obtain ⟨s, hs⟩ := QuotientGroup.mk_surjective (quotientEquiv.{u} N.toOpenSubgroup z)
          obtain ⟨t, ht⟩ := QuotientGroup.mk_surjective c
          rw [← hs, ← ht]
          change ((g * s * t : G) : G ⧸ N.toSubgroup) = ((g * (s * t) : G) : G ⧸ N.toSubgroup)
          rw [mul_assoc] }
  have hcomp_id (c₁ c₂ : G ⧸ N.toSubgroup) (hc : c₁ * c₂ = 1) :
      mkHom c₁ ≫ mkHom c₂ = 𝟙 _ := by
    ext z
    change (F.map (mkHom c₁ ≫ mkHom c₂)) z = z
    rw [F.map_comp, FintypeCat.comp_apply]
    apply e.injective
    change e ((mkHom c₂).hom.hom ((mkHom c₁).hom.hom z)) = e z
    simp [mkHom, e, mul_assoc, hc]
  refine ⟨.of ⟨mkHom r, mkHom r⁻¹, hcomp_id r r⁻¹ (mul_inv_cancel r),
    hcomp_id r⁻¹ r (inv_mul_cancel r)⟩, e.injective ?_⟩
  change e ((mkHom r).hom.hom x) = e y
  simp [mkHom, e, r]

/-- Orbit-stabilizer isomorphism identifying a connected object `X : ContAction FintypeCat.{u} G`
pointed at `x : X.obj.V` with `ContAction.quotient.{u}` of the open stabilizer subgroup of `x`. -/
noncomputable def isoQuotientStabilizer (X : ContAction FintypeCat.{u} G) [IsConnected X]
    (x : X.obj.V) :
    X ≅ quotient.{u} ⟨MulAction.stabilizer G x,
      have : ContinuousSMul G X.obj.V := X.property
      stabilizer_isOpen G x⟩ :=
  let U : OpenSubgroup G := ⟨MulAction.stabilizer G x,
    have : ContinuousSMul G X.obj.V := X.property
    stabilizer_isOpen G x⟩
  let _ : MulAction.IsPretransitive G X.obj.V := isPretransitive_of_isConnected_univ X
  let eX : X.obj.V ≃ G ⧸ U.toSubgroup :=
    (Equiv.Set.univ X.obj.V).symm.trans <|
      (Set.equivOfEq (MulAction.orbit_eq_univ G x).symm).trans <|
        MulAction.orbitEquivQuotientStabilizer G x
  let e : X.obj.V ≃ (quotient.{u} U).obj.V := eX.trans (quotientEquiv.{u} U).symm
  ObjectProperty.isoMk _ (Action.mkIso (FintypeCat.equivEquivIso e) fun g ↦ by
    refine FintypeCat.hom_ext _ _ fun y ↦ (quotientEquiv.{u} U).injective ?_
    have hy : y ∈ MulAction.orbit G x := by
      rw [MulAction.orbit_eq_univ G x]
      trivial
    obtain ⟨τ, rfl⟩ := MulAction.mem_orbit_iff.mp hy
    have heX (a : G) : eX (a • x) = (a : G ⧸ U.toSubgroup) :=
      (MulAction.orbitEquivQuotientStabilizer G x).symm.injective <| Subtype.ext <| by
        simp only [eX, Equiv.trans_apply, Equiv.symm_apply_apply]
        rfl
    have hlhs : quotientEquiv.{u} U
        (((X.obj.ρ g).asHom ≫ (FintypeCat.equivEquivIso e).hom) (τ • x)) = eX ((g * τ) • x) := by
      change quotientEquiv.{u} U (e (g • τ • x)) = _
      simp [e, mul_smul]
    have hrhs : quotientEquiv.{u} U
        (((FintypeCat.equivEquivIso e).hom ≫ ((quotient.{u} U).obj.ρ g).asHom) (τ • x)) =
        g • eX (τ • x) := by
      change quotientEquiv.{u} U (g • e (τ • x)) = _
      rw [quotientEquiv_smul]
      simp [e]
    rw [hlhs, hrhs, heX (g * τ), heX τ]
    rfl)

/-- Under `quotientEquiv`, the orbit-stabilizer isomorphism `isoQuotientStabilizer X x` sends
`g • x` to the left coset `g • Stab_G(x)`. -/
@[simp]
theorem isoQuotientStabilizer_hom_equiv_apply (X : ContAction FintypeCat.{u} G) [IsConnected X]
    (x : X.obj.V) (g : G) :
    quotientEquiv.{u} ⟨MulAction.stabilizer G x,
      have : ContinuousSMul G X.obj.V := X.property
      stabilizer_isOpen G x⟩ ((isoQuotientStabilizer X x).hom.hom.hom (g • x)) =
      (g : G ⧸ MulAction.stabilizer G x) := by
  have : MulAction.IsPretransitive G X.obj.V := isPretransitive_of_isConnected_univ X
  have hval : quotientEquiv.{u} ⟨MulAction.stabilizer G x,
        have : ContinuousSMul G X.obj.V := X.property
        stabilizer_isOpen G x⟩ ((isoQuotientStabilizer X x).hom.hom.hom (g • x)) =
      MulAction.orbitEquivQuotientStabilizer G x ⟨g • x, ⟨g, rfl⟩⟩ := by
    dsimp [isoQuotientStabilizer]
    exact Equiv.apply_symm_apply _ _
  rw [hval]
  apply (MulAction.orbitEquivQuotientStabilizer G x).symm.injective
  rw [Equiv.symm_apply_apply]
  exact Subtype.ext rfl

end Quotient

section FundamentalGroup
variable {G : Type u₁} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [T2Space G] [TotallyDisconnectedSpace G]

/-- An element of a profinite group `G : Type u₁` that acts trivially on every object of
`ContAction FintypeCat.{u} G` is equal to `1`. -/
theorem eq_one_of_forall_smul_eq_univ (g : G)
    (h : ∀ (X : ContAction FintypeCat.{u} G) (x : X.obj.V), g • x = x) : g = 1 := by
  by_contra hg
  obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
    (isOpen_compl_singleton (x := g)) (Ne.symm hg)
  have h1 := congrArg (quotientEquiv.{u} N.toOpenSubgroup)
    (h (quotient.{u} N.toOpenSubgroup)
      ((quotientEquiv.{u} N.toOpenSubgroup).symm ((1 : G) : G ⧸ N.toSubgroup)))
  rw [quotientEquiv_smul, Equiv.apply_symm_apply] at h1
  have h1' : ((g * 1 : G) : G ⧸ N.toSubgroup) = ((1 : G) : G ⧸ N.toSubgroup) := h1
  rw [mul_one, QuotientGroup.eq] at h1'
  exact hN (show g ∈ N.toSubgroup by simpa using N.toSubgroup.inv_mem h1') rfl

/-- Universe-decoupled `IsFundamentalGroup` instance identifying a profinite group `G : Type u₁`
as a fundamental group of the forgetful fiber functor on `ContAction FintypeCat.{u} G`. -/
instance instIsFundamentalGroupForget₂ :
    IsFundamentalGroup (forget₂ (ContAction FintypeCat.{u} G) FintypeCat.{u}) G where
  naturality g _ _ f x := ConcreteCategory.congr_hom (f.hom.comm g) x
  transitive_of_isGalois X _ := isPretransitive_of_isConnected_univ X
  continuous_smul X := X.property
  non_trivial' g h := eq_one_of_forall_smul_eq_univ.{u} g h

end FundamentalGroup

end ContAction
